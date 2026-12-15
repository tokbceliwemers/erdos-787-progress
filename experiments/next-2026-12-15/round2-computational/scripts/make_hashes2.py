import os, hashlib
BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
lines = []
for root, dirs, files in os.walk(BASE):
    dirs[:] = [d for d in dirs if d != "__pycache__"]
    for fn in sorted(files):
        p = os.path.join(root, fn)
        rel = os.path.relpath(p, BASE).replace("\\", "/")
        if rel == "SHA256SUMS.txt":
            continue
        h = hashlib.sha256(open(p, "rb").read()).hexdigest()
        lines.append((rel, h))
lines.sort()
with open(os.path.join(BASE, "SHA256SUMS.txt"), "w") as f:
    for rel, h in lines:
        f.write(f"{h}  {rel}\n")
print(f"wrote SHA256SUMS.txt with {len(lines)} entries")
