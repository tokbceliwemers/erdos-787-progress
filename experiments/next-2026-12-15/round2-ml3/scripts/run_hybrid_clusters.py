"""Phase-1 hybrid toy: cluster/gap data and ML3 clause test [Numerical].

Toy parameters (Track2-style, distorted scaling, labelled): N=8000,
q=0.08 fixed backbone, shrink rho=3, Bw=150, seed 20261215.
lambda=log(2N)~9.68, A_toy=lambda^3~907, literal threshold N/(8A^2)<1:
literal retention comparison is vacuous at toy scale.  What is tested is
SCALING: which subset gives W_lb=Theta(N) (sparse spanning backbone)
vs decaying block contribution, cluster/gap profiles at several Gamma,
R, D_unif.  alpha values are rigorous LOWER bounds only (gap lemma /
residue classes / verified greedy), never upper bounds.
Definitional layers trimmed to realised integer-midpoint pool.
"""
import json, math, os, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from capacity_core import E_of_p, W_bracket, alpha_lb_fast, int_midpoint_pool

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, "..", "results"); os.makedirs(OUT, exist_ok=True)
SEED = 20261215

def clusters_at(F, Gamma):
    F = sorted(F); cl = []; cur = [F[0]]
    for a, b in zip(F[:-1], F[1:]):
        if b - a - 1 > Gamma:
            cl.append(cur); cur = [b]
        else:
            cur.append(b)
    cl.append(cur)
    stats = []
    for C in cl:
        stats.append({"n": len(C), "span": int(C[-1]-C[0]+1),
                      "density": len(C)/float(C[-1]-C[0]+1), "lo": int(C[0]), "hi": int(C[-1])})
    return stats

def residue_lb(X, Y):
    X = np.asarray(sorted(X)); Yset = set(int(y) for y in Y)
    best, how = 0, None
    for s in [2,3,4,6,8,12,16,24,32,48,64]:
        yres = {y % s for y in Yset}
        # classes mod 2s with residue mod s not in yres are independent
        cnts = {}
        for x in X.tolist():
            cnts[int(x % (2*s))] = cnts.get(int(x % (2*s)), 0) + 1
        for r, c in cnts.items():
            if (r % s) not in yres and c > best:
                best, how = c, f"residue_mod2s_s{s}_r{r}"
    return best, how

def gap_lb(X, Y):
    X = np.asarray(sorted(X)); Y = np.asarray(sorted(Y))
    edges = [int(X[0])-1] + [int(y) for y in Y] + [int(X[-1])+1]
    best, how = 0, None
    for a, b in zip(edges[:-1], edges[1:]):
        cnt = int(np.sum((X > a) & (X < b)))
        if cnt > best: best, how = cnt, f"gap_between({a},{b})"
    return best, how

def subset_unif_lb(F, S):
    F = sorted(F); idx = {v:i for i,v in enumerate(F)}
    S = [v for v in sorted(S) if v in idx]
    if len(S) < 2: return None
    p = np.zeros(len(F))
    for v in S: p[idx[v]] = 1.0/len(S)
    E = E_of_p(F, p)
    return {"m": len(S), "span": int(S[-1]-S[0]+1), "W_lb": 1.0/E,
            "D_cand": float(np.sum(p**2)/E)}

def main():
    N, q0, rho, Bw, max_i = 8000, 0.08, 3, 150, 5
    rng = np.random.default_rng(SEED)
    inR0 = rng.random(N+1) < q0; inR0[0] = False
    Rall = set(np.where(inR0)[0].tolist())
    layers_def = [(list(range(1, N+1)), set(range(1, N+1)), set())]
    for i in range(1, max_i+1):
        Ii = set(range(1+i*Bw, N-i*Bw+1)); Ri = Rall & Ii
        ell = int(N // (2*rho**i)); blocks = set()
        for c in (N//4, 3*N//4):
            lo = c - ell//2; blocks.update(range(lo, lo+ell))
        layers_def.append((sorted(blocks | Ri), blocks, Ri))
    lam = math.log(2*N); A = lam**3; thr = N/(8*A*A)
    real, recs = [], []
    for i, (Fdef, Bset, Rset) in enumerate(layers_def):
        if i == 0: Freal = Fdef
        else:
            pool = int_midpoint_pool(real[-1]); Freal = sorted(set(Fdef) & pool)
        real.append(Freal)
        F = Freal
        gaps = [b-a-1 for a,b in zip(F[:-1], F[1:])]
        rec = {"i": i, "n": len(F), "n_def": len(Fdef), "uncovered": len(Fdef)-len(F),
               "ratio_prev": (len(F)/len(real[-2])) if i>0 else None,
               "span": int(F[-1]-F[0]+1), "minF": int(F[0]), "maxF": int(F[-1]),
               "tail_left": int(F[0]-1), "tail_right": int(N-F[-1]),
               "maxgap": int(max(gaps)) if gaps else 0,
               "gap_mean": float(np.mean(gaps)) if gaps else 0.0,
               "gap_p50": float(np.median(gaps)) if gaps else 0.0,
               "gap_p90": float(np.percentile(gaps,90)) if gaps else 0.0,
               "gaps_gt": {str(g): int(sum(1 for x in gaps if x>g)) for g in [0,8,32,128,512]}}
        if len(F) >= 2:
            m = W_bracket(F, do_optimize=False)
            rec["basic"] = {"Rmax": m["Rmax_ordered"], "n2_over_R": len(F)**2/m["Rmax_ordered"],
                            "D_unif": m["D_uniform"], "Wlb_unif": m["W_lower_uniform(=1/E_unif)"],
                            "sumset": m["sumset_size_|F+F|"]}
            rec["backbone_unif"] = subset_unif_lb(F, Rset)
            rec["blocks_unif"] = subset_unif_lb(F, Bset)
            for G in [0,8,32,128,512]:
                cs = clusters_at(F, G)
                sizes = sorted([c["n"] for c in cs], reverse=True)
                rec[f"clusters_G{G}"] = {"k": len(cs), "max_n": sizes[0],
                    "top5_n": sizes[:5], "max_span": max(c["span"] for c in cs),
                    "max_density": max(c["density"] for c in cs),
                    "sum_spans": int(sum(c["span"] for c in cs))}
        recs.append(rec)
        print(f"i={i} n={len(F)} span={rec['span']} maxgap={rec['maxgap']} "
              f"R={rec.get('basic',{}).get('Rmax')} D_unif={rec.get('basic',{}).get('D_unif',0):.2f} "
              f"Wlb/N={rec.get('basic',{}).get('Wlb_unif',0)/N:.3f} "
              f"bbW/N={(rec.get('backbone_unif') or {}).get('W_lb',0)/N:.3f} "
              f"blkW/N={(rec.get('blocks_unif') or {}).get('W_lb',0)/N:.3f}")
    steps = []
    for i in range(len(real)-1):
        X, Y = real[i], real[i+1]
        glb, ghow = gap_lb(X, Y); rlb, rhow = residue_lb(X, Y)
        rec = {"step": i, "nX": len(X), "nY": len(Y), "ratio": len(Y)/len(X),
               "alpha_lb_gap": glb, "gap_how": ghow, "alpha_lb_residue": rlb, "residue_how": rhow}
        if len(X) <= 1500:
            sz, how, _ = alpha_lb_fast(X, Y, seed=SEED+i, n_trials=4)
            rec["alpha_lb_greedy"] = sz; rec["greedy_how"] = how
            rec["alpha_lb_rigorous"] = max(glb, rlb, sz)
        else:
            rec["alpha_lb_rigorous"] = max(glb, rlb)
        steps.append(rec); print("step", rec)
    out = {"N": N, "q_toy": q0, "rho": rho, "Bw": Bw, "seed": SEED,
           "lambda_toy": lam, "A_toy_C1": A, "thr_literal": thr,
           "caveat": "toy lambda~9.68: literal thr<1, scaling test only; alpha_lb lower bounds only",
           "layers": recs, "steps": steps}
    with open(os.path.join(OUT, "hybrid_clusters.json"), "w") as fh: json.dump(out, fh, indent=1)
    md = ["# Hybrid toy cluster/gap data (N=8000,q=0.08,rho=3,seed 20261215) [Numerical]",
          "", f"lambda={lam:.3f} A_toy={A:.1f} thr_literal={thr:.4f} (<1: literal comparison vacuous)",
          "", "| i | n | ratio | span | maxgap | R | n2/R | D_unif | Wlb_unif/N | bb_Wlb/N (span) | blk_Wlb/N | clusters G=32 (k,max_n) | clusters G=512 (k,max_n) |",
          "|---|---|---|---|---|---|---|---|---|---|---|---|---|"]
    for r in recs:
        b = r.get("basic", {}); bb = r.get("backbone_unif") or {}; bk = r.get("blocks_unif") or {}
        c32 = r.get("clusters_G32", {}); c512 = r.get("clusters_G512", {})
        md.append(f"| {r['i']} | {r['n']} | {r['ratio_prev']} | {r['span']} | {r['maxgap']} | {b.get('Rmax')} | {b.get('n2_over_R',0):.1f} | {b.get('D_unif',0):.2f} | {b.get('Wlb_unif',0)/N:.3f} | {bb.get('W_lb',0)/N:.3f} (span {bb.get('span')}) | {bk.get('W_lb',0)/N:.3f} | ({c32.get('k')},{c32.get('max_n')}) | ({c512.get('k')},{c512.get('max_n')}) |")
    md += ["", "Steps (alpha_lb rigorous lower bounds only):", ""]
    for s in steps: md.append(f"- step {s['step']}: nX={s['nX']} nY={s['nY']} ratio={s['ratio']:.3f} alpha_lb={s['alpha_lb_rigorous']} (gap {s['alpha_lb_gap']}, residue {s['alpha_lb_residue']})")
    with open(os.path.join(OUT, "hybrid_clusters.md"), "w") as fh: fh.write("\n".join(md)+"\n")
    print("\n".join(md))

if __name__ == "__main__": main()
