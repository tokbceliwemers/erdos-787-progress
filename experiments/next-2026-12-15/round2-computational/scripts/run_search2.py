"""Round2 Track R2-E Task 1: larger structured extremal search.
Universes (exact definitions, never conflated):
  POS_N = [1..N], SYM_S = [-S..S], for N in {32,48,64,96,128}, S in {32,64}
  (SYM_S has width 2S+1). n = 25..64.
Method per (universe,n): deterministic structured sweep (families below).
Alpha evaluation is screened-exact (alpha_fast.py): greedy MIS lower bound +
complement-coloring upper bound for every candidate; lb=ub is exact; candidates
with lb>current-best are discarded (valid: alpha>=lb); remaining candidates get
capped exact B&B, with CP-SAT fallback on cap-exceed (unresolved recorded, never
counted as best). Champions are independently rechecked by CP-SAT in verify2.py.
Best by (alpha, -edges).
Families:
  interval (all placements), AP step 2,3,4 (all placements),
  core+shells+endpoint(s): POS [1..c]+{c+s i}+{L} (+{L2}); SYM [-c..c]+-shells,
    endpoint pair +-L / single +-L, hole +-d variants,
  two-block intervals, verified-host affine images (x -> 2x,3x and shifts into U)
    and 1-deletion subsets of verified hosts that fit in U (see descent separately
    for greedy multi-deletion).
Endpoint restriction POS: L ranges over ALL values > max(core) for POS64 and
over representable pair sums (plus maxcore+1..maxcore+8 window) for larger POS
universes to bound candidate counts; the restriction is logged per universe.
For SYM all L are swept.
Seeds: none (deterministic sweep). Timings logged. Partial results saved
after each universe.
"""
import sys, os, json, time, hashlib, itertools, random, zlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import exact_alpha_bb, edge_count, cpsat_alpha
from alpha_fast import build_masks, greedy_lb, coloring_ub, exact_alpha_capped, edge_count_masks

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO = r"C:\Users\skaya\Desktop\math\erdos-787-progress"

def sha256_obj(o):
    return hashlib.sha256(json.dumps(o, sort_keys=True).encode()).hexdigest()

def eval_host(A):
    a, w = exact_alpha_bb(A)
    return a, sorted(w), edge_count(A)

def load_verified():
    known = {}
    path = os.path.join(REPO, "data", "verified_1_100.txt")
    for line in open(path):
        p = line.split()
        if len(p) >= 5 and p[0].isdigit():
            nn = int(p[0]); gg = int(p[1])
            vals = [int(x) for x in p[4:]]
            if len(vals) == nn:
                known[nn] = (gg, vals, p[3])
    return known

VERIFIED = load_verified()

def bucket_add(cand, A, lo=25, hi=64):
    A = tuple(sorted(set(A)))
    if lo <= len(A) <= hi:
        cand.setdefault(len(A), set()).add(A)

def gen_pos(N):
    cand = {}
    # intervals + APs
    for n in range(25, min(64, N) + 1):
        for lo in range(1, N - n + 2):
            bucket_add(cand, list(range(lo, lo + n)))
        for step in (2, 3, 4):
            span = step * (n - 1)
            if span <= N - 1:
                for b in range(1, N - span + 1):
                    bucket_add(cand, [b + step * i for i in range(n)])
    # core + shells + endpoint(s)
    all_L = (N <= 64)
    for c in range(3, 45):
        for s in (1, 2, 3):
            for t in range(0, 22):
                core = list(range(1, c + 1)) + [c + s * i for i in range(1, t + 1)]
                if len(set(core)) != len(core):
                    continue
                mx = max(core)
                if mx > N:
                    continue
                bucket_add(cand, core)
                # endpoint candidates
                if all_L:
                    Ls = range(mx + 1, N + 1)
                else:
                    sums = sorted({core[i] + core[j] for i in range(len(core)) for j in range(i + 1, len(core)) if mx < core[i] + core[j] <= N})
                    Ls = sorted(set(sums) | set(range(mx + 1, min(N, mx + 8) + 1)))
                for L in Ls:
                    bucket_add(cand, core + [L])
                    # second endpoint L2 = L+2 (Track7 pattern) when representable-ish / small N
                    if N <= 64 and L + 2 <= N:
                        bucket_add(cand, core + [L, L + 2])
                # hole variant: remove one core point d (2..c), no endpoint and endpoint in sums
                if s == 2 and t >= 2:
                    for d in range(2, c + 1):
                        hc = [v for v in core if v != d]
                        bucket_add(cand, hc)
    # two-block [lo..lo+a-1] U [T..T+b-1]
    for a in range(8, 45):
        for b in range(5, 40):
            n = a + b
            if not (25 <= n <= 64):
                continue
            for T in range(a + 2, N - b + 2, 2):
                bucket_add(cand, list(range(1, a + 1)) + list(range(T, T + b)))
    # verified affine images fitting in POS_N: shift so min>=1 (all shifts), scale 2,3
    for m, (gg, vals, meth) in VERIFIED.items():
        if m < 25:
            continue
        for scale in (1, 2):
            vv = [scale * v for v in vals]
            lo = min(vv); hi = max(vv)
            if hi - lo + 1 > N:
                continue
            for shift in range(1 - lo, N - hi + 1):
                bucket_add(cand, [v + shift for v in vv])
                # 1-deletions at the extreme shifts only (min and max placement)
                if shift in (1 - lo, N - hi):
                    for i in range(len(vv)):
                        bucket_add(cand, [vv[j] + shift for j in range(len(vv)) if j != i])
    return {n: sorted(v) for n, v in cand.items()}

def gen_sym(S):
    cand = {}
    U = list(range(-S, S + 1))
    Nmax = 2 * S + 1
    for n in range(25, min(64, Nmax) + 1):
        for lo in range(-S, S - n + 2):
            bucket_add(cand, list(range(lo, lo + n)))
        for step in (2, 3, 4):
            span = step * (n - 1)
            if span <= 2 * S:
                for b in range(-S, S - span + 1):
                    bucket_add(cand, [b + step * i for i in range(n)])
    for c in range(2, 26):
        for s in (1, 2, 3):
            for t in range(0, 16):
                core = set(range(-c, c + 1))
                for i in range(1, t + 1):
                    v = c + s * i
                    core.add(v); core.add(-v)
                if max(core) > S:
                    continue
                core = sorted(core)
                bucket_add(cand, core)
                # holes +-d (no endpoint)
                for d in range(1, c + 1):
                    bucket_add(cand, [v for v in core if abs(v) != d])
                # endpoints: all L
                for L in range(max(core) + 1, S + 1):
                    bucket_add(cand, core + [L, -L])
                    bucket_add(cand, core + [L])
                    bucket_add(cand, core + [-L])
                # holes + endpoint pair for a few L near max (bounded blow-up)
                if s == 2:
                    for d in range(1, c + 1):
                        hc = [v for v in core if abs(v) != d]
                        for L in range(max(core) + 1, min(S, max(core) + 6) + 1):
                            bucket_add(cand, hc + [L, -L])
    # asymmetric core: interval core [lo..hi] containing 0-ish + shells both sides step2 + endpoint pair
    for c in range(4, 22):
        for off in (-3, -2, -1, 0, 1, 2, 3):
            base = list(range(-c + off, c + off + 1))
            if base[0] < -S or base[-1] > S:
                continue
            for t in range(0, 10):
                A = set(base)
                for i in range(1, t + 1):
                    A.add(c + off + 2 * i); A.add(-c + off - 2 * i)
                if max(A) > S or min(A) < -S:
                    continue
                bucket_add(cand, sorted(A))
                for L in range(max(A) + 1, S + 1, 2):
                    bucket_add(cand, sorted(A | {L, -L}))
    # verified affine images fitting in SYM_S: scale 1,2,3 and all shifts fitting
    for m, (gg, vals, meth) in VERIFIED.items():
        if m < 25:
            continue
        for scale in (1, 2, 3):
            vv = [scale * v for v in vals]
            lo = min(vv); hi = max(vv)
            if hi - lo > 2 * S:
                continue
            for shift in range(-S - lo, S - hi + 1):
                bucket_add(cand, [v + shift for v in vv])
                if shift in (-S - lo, S - hi, -lo):
                    for i in range(len(vv)):
                        bucket_add(cand, [vv[j] + shift for j in range(len(vv)) if j != i])
    return {n: sorted(v) for n, v in cand.items()}

def run_universe(uname, U, gen_fn):
    print(f"=== {uname} U=[{min(U)},{max(U)}] ===", flush=True)
    t0 = time.time()
    sweep = gen_fn()
    total = sum(len(v) for v in sweep.values())
    print(f" sweep candidates total={total} gen_time={time.time()-t0:.1f}s", flush=True)
    ures = {}
    instdir = os.path.join(BASE, "instances"); os.makedirs(instdir, exist_ok=True)
    for n in range(25, 65):
        if n > len(U):
            continue
        tn = time.time(); best = None
        cands = sweep.get(n, [])
        # --- screened exact evaluation ---
        # Pass 1 (all candidates): greedy MIS lower bound lb, complement-coloring
        # upper bound ub, edge count. lb==ub => alpha exact. Invalid candidates
        # (lb > current best alpha) are discarded exactly: alpha >= lb > best.
        tg = time.time()
        rows = []
        n_lb_eq_ub = 0
        for A in cands:
            A = list(A)
            adj = build_masks(A)
            rng = random.Random(zlib.crc32(str(A).encode()) & 0xffffffff)
            lb, wit = greedy_lb(adj, A, rng, random_trials=12)
            ub = coloring_ub(adj)
            e = edge_count_masks(adj)
            exact = (lb == ub)
            if exact:
                n_lb_eq_ub += 1
            rows.append({"host": A, "lb": lb, "ub": ub, "wit": list(wit), "edges": e,
                         "adj": adj, "exact_alpha": lb if exact else None})
        greedy_sec = time.time() - tg
        rows.sort(key=lambda r: (r["lb"], -r["edges"]))
        scored = []
        unresolved = []
        n_capped = 0; n_cpsat = 0; n_exact_evals = 0; discarded = 0
        for idx, r in enumerate(rows):
            if best is not None and r["lb"] > best["alpha"]:
                discarded = len(rows) - idx
                break
            alpha = r["exact_alpha"]; wit = r["wit"]; method = "structured-sweep greedy+coloring(lb=ub)"
            if alpha is None:
                n_capped += 1; n_exact_evals += 1
                a2, w2 = exact_alpha_capped(r["adj"], r["host"], node_cap=80000, incumbent=(r["lb"], tuple(r["wit"])))
                if a2 is None:
                    # fallback CP-SAT exact
                    n_cpsat += 1
                    ca, cw, st, bd = cpsat_alpha(r["host"], time_limit=15.0, workers=8)
                    if st == "OPTIMAL" and ca is not None:
                        alpha = ca; wit = list(cw); method = "structured-sweep cappedBB->CP-SAT"
                    elif ca is not None and best is not None and ca > best["alpha"]:
                        continue  # alpha >= ca > best: valid discard
                    else:
                        unresolved.append({"host": r["host"], "lb": r["lb"], "ub": r["ub"], "edges": r["edges"],
                                           "cpsat_feasible": ca, "cpsat_bound": bd, "cpsat_status": st})
                        continue
                else:
                    alpha = a2; wit = list(w2); method = "structured-sweep cappedBB"
            rec = {"host": r["host"], "alpha": int(alpha), "witness": [int(v) for v in wit],
                   "edges": int(r["edges"]), "method": method}
            scored.append(rec)
            if best is None or (alpha, -r["edges"]) < (best["alpha"], -best["edges"]):
                best = rec
        scored.sort(key=lambda r: (r["alpha"], -r["edges"]))
        top = scored[:5]
        ures[str(n)] = {"best": best, "top5": top, "sweep_candidates": len(cands),
                        "greedy_pass_sec": greedy_sec, "n_lb_eq_ub": n_lb_eq_ub,
                        "n_capped_exact_attempts": n_capped, "n_cpsat_fallbacks": n_cpsat,
                        "discarded_by_lb_break": discarded, "unresolved": unresolved[:10],
                        "n_unresolved": len(unresolved),
                        "elapsed_sec": time.time() - tn}
        if best:
            inst = {"universe": uname, "U_min": min(U), "U_max": max(U), "n": n, "A": best["host"],
                    "M_alpha_exact_BB": best["alpha"], "witness_B": best["witness"], "edges": best["edges"],
                    "method": best["method"]}
            inst["sha256"] = sha256_obj({k: v for k, v in inst.items() if k != "sha256"})
            with open(os.path.join(instdir, f"best_{uname}_n{n:02d}.json"), "w") as f:
                json.dump(inst, f, indent=2)
            print(f" {uname} n={n}: best M={best['alpha']} edges={best['edges']} cand={len(cands)} elapsed={time.time()-tn:.1f}s A={best['host']}", flush=True)
        else:
            print(f" {uname} n={n}: NO CANDIDATES", flush=True)
    return {"U": [min(U), max(U)], "per_n": ures, "sweep_seconds_gen": None, "candidates_total": total}

def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument("--universes", default="pos64,sym32,pos128,sym64,pos32,pos48,pos96")
    ap.add_argument("--out", default="search_results2.json")
    args = ap.parse_args()
    t_global = time.time()
    outpath = os.path.join(BASE, "results", args.out)
    results = {"universes": {}, "method": "structured sweep screened-exact (see run_search2.py docstring + alpha_fast.py)", "alpha_engine": "greedy MIS lb + complement-coloring ub (lb=ub exact); capped include/exclude B&B (alpha_fast.exact_alpha_capped); CP-SAT fallback (core.cpsat_alpha) on cap-exceed; independent CP-SAT recheck in verify2.py"}
    if os.path.exists(outpath):
        try:
            with open(outpath) as f: results = json.load(f)
        except Exception:
            pass
    defs = {
        "pos32": (list(range(1, 33)), lambda: gen_pos(32)),
        "pos48": (list(range(1, 49)), lambda: gen_pos(48)),
        "pos64": (list(range(1, 65)), lambda: gen_pos(64)),
        "pos96": (list(range(1, 97)), lambda: gen_pos(96)),
        "pos128": (list(range(1, 129)), lambda: gen_pos(128)),
        "sym16": (list(range(-16, 17)), lambda: gen_sym(16)),
        "sym24": (list(range(-24, 25)), lambda: gen_sym(24)),
        "sym32": (list(range(-32, 33)), lambda: gen_sym(32)),
        "sym48": (list(range(-48, 49)), lambda: gen_sym(48)),
        "sym64": (list(range(-64, 65)), lambda: gen_sym(64)),
    }
    for uname in args.universes.split(","):
        uname = uname.strip()
        if uname in results.get("universes", {}) and results["universes"][uname].get("per_n"):
            print(f"skip done {uname}", flush=True); continue
        t0 = time.time()
        U, gen_fn = defs[uname]
        ures = run_universe(uname.upper(), U, gen_fn)
        ures["elapsed_sec_total"] = time.time() - t0
        results.setdefault("universes", {})[uname.upper()] = ures
        with open(outpath, "w") as f: json.dump(results, f, indent=2)
        print(f" saved {uname} elapsed={time.time()-t0:.1f}s", flush=True)
    results["total_seconds"] = time.time() - t_global
    with open(outpath, "w") as f: json.dump(results, f, indent=2)
    print("TOTAL", results["total_seconds"], flush=True)

if __name__ == "__main__":
    main()
