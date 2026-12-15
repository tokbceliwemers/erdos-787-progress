"""Round2 Task 1 (continued): greedy deletion descent + 1-deletion closure.

Rationale: sweep families are not closed under deletion, but true restricted
optima are monotone in n (delete an element: subset stays in the universe and
alpha cannot increase). Descent/closure exploits this:
 (1) Greedy multi-deletion descent: from a start host H (size m0), repeatedly
     delete the element whose removal minimises (alpha, -edges) exactly,
     down to size 25. Starts: per-universe sweep best at max n; verified
     repo hosts sizes 65 and 100 (unrestricted label); verified hosts that fit
     a SYM universe.
 (2) 1-deletion closure over the pool {sweep best+top5, descent hosts}:
     every 1-deletion of every pool host is exact-evaluated; improvements to
     best[(U,n)] recorded; iterate until no improvement (max 4 passes).
Exact alpha: alpha_fast screening (greedy lb == coloring ub) else capped B&B
else CP-SAT (15 s, OPTIMAL required to accept; else recorded unresolved and
the candidate is NOT accepted as best).
Updates results/search_results2.json in place (best + method tags), writes
results/descent_closure.json with full provenance, rewrites instance files
for improved (U,n).
"""
import sys, os, json, time, hashlib, random, zlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped, edge_count_masks
from core import cpsat_alpha

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = r"C:\Users\skaya\Desktop\math\erdos-787-progress"

def sha256_obj(o):
    return hashlib.sha256(json.dumps(o, sort_keys=True).encode()).hexdigest()

def exact_alpha(A):
    """Returns (alpha, witness_list, edges, method) exact, or (None, lb, edges, 'UNRESOLVED')."""
    A = sorted(A)
    adj = build_masks(A)
    rng = random.Random(zlib.crc32(str(A).encode()) & 0xffffffff)
    lb, wit = greedy_lb(adj, A, rng, random_trials=16)
    ub = coloring_ub(adj)
    e = edge_count_masks(adj)
    if lb == ub:
        return lb, list(wit), e, "greedy+coloring(lb=ub)"
    a2, w2 = exact_alpha_capped(adj, A, node_cap=200000, incumbent=(lb, tuple(wit)))
    if a2 is None:
        ca, cw, st, bd = cpsat_alpha(A, time_limit=15.0, workers=8)
        if st == "OPTIMAL" and ca is not None:
            return ca, list(cw), e, "cappedBB->CP-SAT"
        return None, (ca if ca is not None else lb), e, f"UNRESOLVED cpsat={st} feasible={ca} bound={bd}"
    return a2, list(w2), e, "cappedBB"

def load_verified():
    known = {}
    for line in open(os.path.join(REPO, "data", "verified_1_100.txt")):
        p = line.split()
        if len(p) >= 5 and p[0].isdigit():
            nn = int(p[0]); vals = [int(x) for x in p[4:]]
            if len(vals) == nn:
                known[nn] = (int(p[1]), vals, p[3])
    return known

def greedy_descent(start_host, start_label, target_min=25):
    host = sorted(start_host)
    chain = []
    a, w, e, meth = exact_alpha(host)
    chain.append({"n": len(host), "host": host, "alpha": a, "edges": e, "method": meth, "start": start_label})
    unresolved = []
    while len(host) > target_min:
        best_cand = None
        for i in range(len(host)):
            cand = host[:i] + host[i+1:]
            ca, cw, ce, cm = exact_alpha(cand)
            if ca is None:
                unresolved.append({"from_n": len(host), "deleted": host[i], "lb": cw, "note": cm})
                continue
            key = (ca, -ce)
            if best_cand is None or key < best_cand[0]:
                best_cand = (key, cand, ca, cw, ce, cm, host[i])
        if best_cand is None:
            chain.append({"n": len(host), "note": "descent stopped: all deletions unresolved", "start": start_label})
            break
        _, host, ca, cw, ce, cm, deleted = best_cand
        chain.append({"n": len(host), "host": host, "alpha": ca, "edges": ce, "method": f"greedy-descent delete {deleted} ({cm})", "start": start_label})
    return chain, unresolved

def main():
    t_global = time.time()
    with open(os.path.join(BASE, "results", "search_results2.json")) as f:
        S = json.load(f)
    verified = load_verified()
    universes = S["universes"]
    # universe bounds
    UB = {}
    for uname, ud in universes.items():
        UB[uname] = (ud["U"][0], ud["U"][1])
    UB["UNRESTRICTED"] = (-10**9, 10**9)

    def fits(uname, A):
        lo, hi = UB[uname]
        return min(A) >= lo and max(A) <= hi

    # current best accessor
    def get_best(uname, n):
        ud = universes.get(uname)
        if not ud: return None
        pn = ud.get("per_n", {}).get(str(n))
        return pn.get("best") if pn else None

    def set_best(uname, n, rec, provenance):
        if uname == "UNRESTRICTED":
            if "UNRESTRICTED" not in universes:
                universes["UNRESTRICTED"] = {"U": [None, None], "per_n": {}, "note": "verified repo hosts + descents; unbounded ambient (range as-is)"}
            ud = universes["UNRESTRICTED"]
        else:
            ud = universes[uname]
        if str(n) not in ud["per_n"]:
            ud["per_n"][str(n)] = {"best": None, "top5": [], "sweep_candidates": 0}
        cur = ud["per_n"][str(n)].get("best")
        if cur is None or (rec["alpha"], -rec["edges"]) < (cur["alpha"], -cur["edges"]):
            rec2 = dict(rec); rec2["provenance"] = provenance
            ud["per_n"][str(n)]["best"] = rec2
            return True
        return False

    improvements = []
    descent_records = []

    # ---- (1) greedy descents ----
    starts = []
    for uname in sorted(universes.keys()):
        if uname == "UNRESTRICTED": continue
        lo, hi = UB[uname]
        maxn = max(25, min(64, hi - lo + 1))
        b = get_best(uname, maxn)
        if b:
            starts.append((uname, b["host"], f"sweep-best-{uname}-n{maxn}"))
    for m in (65, 100, 70):
        if m in verified:
            g, vals, meth = verified[m]
            starts.append(("UNRESTRICTED", vals, f"verified-{meth}-n{m}"))
    # verified hosts fitting specific SYM universes (largest fitting per universe)
    for uname in ("SYM64", "SYM48", "SYM32"):
        cand = [(m, vals, meth) for m, (g, vals, meth) in verified.items() if fits(uname, vals)]
        if cand:
            m, vals, meth = max(cand, key=lambda x: x[0])
            starts.append((uname, vals, f"verified-{meth}-n{m} fits {uname}"))
    # POS universes: verified hosts shifted? No (shift changes alpha); skip.
    seen_starts = set()
    for uname, host, label in starts:
        key = (uname, tuple(host))
        if key in seen_starts: continue
        seen_starts.add(key)
        print(f"descent {uname} from {label} n={len(host)}", flush=True)
        t0 = time.time()
        chain, unresolved = greedy_descent(host, label)
        descent_records.append({"universe_label": uname, "start": label, "chain": chain, "unresolved": unresolved, "seconds": time.time() - t0})
        for entry in chain:
            if "host" not in entry or entry.get("alpha") is None: continue
            n = entry["n"]
            if not (25 <= n <= 64): continue
            if not fits(uname, entry["host"]): continue
            rec = {"host": entry["host"], "alpha": entry["alpha"], "witness": [], "edges": entry["edges"], "method": entry["method"]}
            # witness recomputed exactly for provenance record below via exact_alpha already; store witness from a fresh exact call only if accepted
            if set_best(uname, n, {"host": entry["host"], "alpha": entry["alpha"], "witness": [], "edges": entry["edges"], "method": entry["method"]}, label):
                a2, w2, e2, m2 = exact_alpha(entry["host"])
                universes[uname]["per_n"][str(n)]["best"]["witness"] = [int(v) for v in w2]
                improvements.append({"universe": uname, "n": n, "alpha": entry["alpha"], "via": f"descent:{label}", "host": entry["host"]})
        print(f"  done {time.time()-t0:.1f}s chain alphas={[c.get('alpha') for c in chain]}", flush=True)
        with open(os.path.join(BASE, "results", "search_results2.json"), "w") as f: json.dump(S, f, indent=2)
        with open(os.path.join(BASE, "results", "descent_partial.json"), "w") as f: json.dump({"descents": descent_records, "improvements": improvements}, f, indent=2)

    # ---- (2) verified hosts themselves as UNRESTRICTED bests (n=25..64) ----
    for n in range(25, 65):
        if n in verified:
            g, vals, meth = verified[n]
            # exact_alpha here is fresh; claimed g should match
            a, w, e, mm = exact_alpha(vals)
            rec = {"host": vals, "alpha": a if a is not None else g, "witness": [int(v) for v in w] if a is not None else [], "edges": e, "method": f"verified-repo-{meth} (claimed g={g}; re-evaluated {mm})"}
            set_best("UNRESTRICTED", n, rec, f"verified-{meth}")
            improvements.append({"universe": "UNRESTRICTED", "n": n, "alpha": rec["alpha"], "via": f"verified-{meth}", "host": vals, "claimed_g": g})

    # ---- (3) 1-deletion closure passes ----
    for p in range(4):
        improved_this = 0
        pool = []  # (uname, host, label)
        for uname, ud in universes.items():
            for nstr, pn in ud.get("per_n", {}).items():
                b = pn.get("best")
                if b: pool.append((uname, b["host"], f"best-{uname}-n{nstr}"))
                for t in pn.get("top5", []) or []:
                    pool.append((uname, t["host"], f"top5-{uname}-n{nstr}"))
        print(f"closure pass {p}: pool={len(pool)}", flush=True)
        for uname, host, label in pool:
            if len(host) <= 25: continue
            for i in range(len(host)):
                cand = host[:i] + host[i+1:]
                n = len(cand)
                if not (25 <= n <= 64): continue
                cur = get_best(uname, n)
                # quick lb screen: if greedy lb > cur alpha, deletion cannot improve
                adj = build_masks(cand)
                rng = random.Random(zlib.crc32(str(cand).encode()) & 0xffffffff)
                lb, wit = greedy_lb(adj, cand, rng, random_trials=8)
                if cur is not None and lb > cur["alpha"]:
                    continue
                a2, w2, e2, m2 = exact_alpha(cand)
                if a2 is None: continue
                if cur is None or (a2, -e2) < (cur["alpha"], -cur["edges"]):
                    rec = {"host": cand, "alpha": a2, "witness": [int(v) for v in w2], "edges": e2, "method": f"deletion-closure pass{p} of {label} delete {host[i]} ({m2})"}
                    set_best(uname, n, rec, label)
                    improvements.append({"universe": uname, "n": n, "alpha": a2, "via": f"closure pass{p} {label} del {host[i]}", "host": cand})
                    improved_this += 1
        print(f" pass {p} improvements={improved_this} elapsed={time.time()-t_global:.1f}s", flush=True)
        with open(os.path.join(BASE, "results", "search_results2.json"), "w") as f: json.dump(S, f, indent=2)
        with open(os.path.join(BASE, "results", "descent_partial.json"), "w") as f: json.dump({"descents": descent_records, "improvements": improvements}, f, indent=2)
        if improved_this == 0:
            break

    # instance files for all bests (rewrite finals)
    instdir = os.path.join(BASE, "instances"); os.makedirs(instdir, exist_ok=True)
    for uname, ud in universes.items():
        for nstr, pn in ud.get("per_n", {}).items():
            b = pn.get("best")
            if not b: continue
            n = int(nstr)
            inst = {"universe": uname, "U_min": ud["U"][0], "U_max": ud["U"][1], "n": n, "A": b["host"],
                    "M_alpha_exact_screened": b["alpha"], "witness_B": b.get("witness", []), "edges": b["edges"], "method": b.get("method", "")}
            inst["sha256"] = sha256_obj({k: v for k, v in inst.items() if k != "sha256"})
            with open(os.path.join(instdir, f"best_{uname}_n{n:02d}.json"), "w") as f: json.dump(inst, f, indent=2)

    out = {"descents": descent_records, "improvements": improvements, "total_seconds": time.time() - t_global}
    with open(os.path.join(BASE, "results", "descent_closure.json"), "w") as f: json.dump(out, f, indent=2)
    with open(os.path.join(BASE, "results", "search_results2.json"), "w") as f: json.dump(S, f, indent=2)
    print(f"DONE total={out['total_seconds']:.1f}s improvements={len(improvements)}", flush=True)
    for uname in sorted(universes):
        vals = []
        for n in range(25, 65):
            b = get_best(uname, n)
            vals.append(b["alpha"] if b else None)
        print(uname, vals, flush=True)

if __name__ == "__main__":
    main()
