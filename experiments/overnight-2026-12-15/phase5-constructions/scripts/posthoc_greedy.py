import json, os
here = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(here, "..", "results", "results.json")))
G = R["families"]["GREEDY_capacity_descent_small"]["trajectories"]["greedy_minW_among_alpha_lb_acceptable"]
for st in G["steps"]:
    print(f"step{st['step']} nX={st['nX']} alpha_lb_unif={st['alpha_lb_uniform']} eligible={st['eligible']} chosen={st['chosen']}")
    for k, v in sorted(st["candidates"].items(), key=lambda kv: kv[1]["W_upper_sumset"]):
        print(f"  {k:18s} a_lb={v['alpha_lb']:4d} Wlb_unif={v['W_lower_uniform']:8.1f} Wlb_best={v['W_lower_best']:8.1f} Wub={v['W_upper_sumset']:7.0f} D_unif={v['W_lower_uniform']/v['nY']:.2f}")
