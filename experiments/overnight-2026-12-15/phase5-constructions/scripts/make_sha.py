import hashlib, os
root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
files = ["CONSTRUCTIONS.md",
         "scripts/capacity_core.py", "scripts/run_experiments.py", "scripts/psi_check.py",
         "scripts/self_test.py", "scripts/posthoc_D.py", "scripts/posthoc_greedy.py",
         "results/results.json", "results/psi_brackets.json",
         "records/2026-12-15-phase5cap-hybridW-01.md",
         "records/2026-12-15-phase5cap-collapse-01.md",
         "records/2026-12-15-phase5cap-greedy2d-01.md"]
lines = []
for f in files:
    h = hashlib.sha256(open(os.path.join(root, f), "rb").read()).hexdigest()
    lines.append(f"{h}  {f}")
    print(lines[-1])
with open(os.path.join(root, "SHA256SUMS.txt"), "w") as fh:
    fh.write("\n".join(lines) + "\n")
print("wrote SHA256SUMS.txt")
