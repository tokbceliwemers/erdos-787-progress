"""Print exact-mu table from results/exact_mu2.json (all methods per case)."""
import json, math, os
base=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
data=json.load(open(os.path.join(base,"results","exact_mu2.json")))
for r in sorted(data, key=lambda r:(r.get("N",0), r.get("B",0), r.get("method",""))):
    N,B=r.get("N"),r.get("B")
    print(f"N={N} B={B} method={r.get('method')} status={r.get('solver_status') or r.get('status_note')} "
          f"mu={r.get('mu_count')} dens={r.get('mu_density')} ub={r.get('incumbent_upper')} "
          f"bound={r.get('mip_dual_bound') or r.get('solver_bound') or r.get('master_lb_last_optimal')} "
          f"alpha={r.get('verified_alpha')} sec={r.get('seconds')}")
