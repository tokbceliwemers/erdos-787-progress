import json, math, os
base = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "results")
main = json.load(open(os.path.join(base, "exact_mu.json")))
extra = json.load(open(os.path.join(base, "exact_extra.json")))
def show(r, src):
    N = r["|C|"]; B = r["B"]; P = r["|Mid*(C)|_distinct"]
    logN = math.log(N) if N > 1 else 0.0
    if r.get("mu_count") is not None:
        dens = r["mu_count"]/P
        print(f"{src} C={r['C_sides']} |C|={N} B={B} mu={r['mu_count']} dens={dens:.4f} dens*B={dens*B:.3f} dens*B/logN={dens*B/logN if logN else 0:.3f} (logN)/B={logN/B:.3f} alpha={r.get('verified_alpha_of_optimal_Y')}")
    else:
        ub = r.get("incumbent_upper_bound"); lb = r.get("solver_best_objective_bound")
        print(f"{src} C={r['C_sides']} |C|={N} B={B} mu_in_[{lb},{ub}] dens_in_[{(lb/P if lb else 0):.4f},{(ub/P if ub else 0):.4f}] status={r.get('solver_status')} alpha_inc={r.get('incumbent_alpha')}")
for r in main: show(r, "main")
print("---extra---")
for r in extra: show(r, "extra")
