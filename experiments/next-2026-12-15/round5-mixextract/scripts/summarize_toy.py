import json, os
base = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "results", "toy.json")
d = json.load(open(base))
lines = []
for c in d["configs"]:
    cfg = c["cfg"]
    lines.append(f"--- b={cfg['b']} L={cfg['L']} mode={cfg['mode']} n={c['metrics']['n']} "
                 f"D_unif={c['energy']['D_unif']:.2f} W_lb={c['energy']['W_lb_1_over_Eunif']:.0f} "
                 f"heur_min_rho={c['heuristic_min_rho']}")
    for name, st in c["covers"].items():
        lines.append(f"  {name:26s} cov={st['covered']} K={st['K']} r={st['r']} U={st['Usize']} rho={st['rho']}")
out = "\n".join(lines)
print(out)
with open(os.path.join(os.path.dirname(base), "summary_toy.txt"), "w") as f:
    f.write(out + "\n")
