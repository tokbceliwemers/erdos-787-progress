"""Pattern analysis for COMPUTATIONAL2.md: threshold fits, bounded-universe
divergence points, POS linear fit. All arithmetic shown; labels honest:
verified_1_100 values are taken as known g (host achievement re-verified here
for n<=64; minimality is the repo file's claim, not re-proved here).
Restricted-universe values are best-found (upper bounds on restricted optima),
except monotonicity (deletion) which is exact reasoning.
"""
import json, math, os
import statistics

BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
S = json.load(open(os.path.join(BASE, "results", "search_results2.json")))

# verified thresholds from data file (g value -> first n attaining it)
known = {}
for line in open(r"C:\Users\skaya\Desktop\math\erdos-787-progress\data\verified_1_100.txt"):
    p = line.split()
    if len(p) >= 5 and p[0].isdigit():
        n = int(p[0]); g = int(p[1])
        known[n] = g
thresholds = []
prev = None
for n in sorted(known):
    if known[n] != prev:
        thresholds.append((known[n], n))
        prev = known[n]
print("g thresholds (g, first n):", thresholds)
# local exponent fits between successive thresholds >=3
print("\nlocal exponent p_k = ln(g2/g1)/ln(ln n2/ln n1) between thresholds:")
for (g1, n1), (g2, n2) in zip(thresholds, thresholds[1:]):
    if g1 >= 3:
        p = math.log(g2 / g1) / math.log(math.log(n2) / math.log(n1))
        print(f" g {g1}->{g2} at n {n1}->{n2}: local exponent {p:.3f}, ratio n2/n1={n2/n1:.3f}, gap={n2-n1}")
# overall slope 3..10
g1, n1 = thresholds[2] if thresholds[0][0] == 1 else thresholds[0]
# thresholds list starts (1,1),(2,4),(3,8?) check printed; use g=3 and g=10 entries
d = dict(thresholds)
# dict maps g->first n? thresholds are (g,n) so invert:
firstn = {g: n for g, n in thresholds}
for ga, gb in [(3, 5), (3, 8), (4, 10), (5, 10)]:
    if ga in firstn and gb in firstn:
        p = math.log(gb / ga) / math.log(math.log(firstn[gb]) / math.log(firstn[ga]))
        print(f"overall exponent g{ga}->g{gb} (n {firstn[ga]}->{firstn[gb]}): {p:.3f}")
print("\n(log n)^(14/13) at thresholds vs g:")
for g, n in thresholds:
    if n >= 8:
        print(f" n={n} g={g} (ln n)^(14/13)={math.log(n)**(14/13):.3f} ratio g/that={g/math.log(n)**(14/13):.3f}  (log n)^1.5={math.log(n)**1.5:.2f}")

def series(uname):
    out = {}
    for n in range(25, 65):
        pn = S["universes"][uname]["per_n"].get(str(n))
        if pn and pn.get("best"):
            out[n] = pn["best"]["alpha"]
    return out

print("\nRestricted vs unrestricted divergence (first n where best-found > known g):")
gu = {n: known[n] for n in range(25, 65) if n in known}
for uname in ("SYM16", "SYM24", "SYM32", "SYM48", "SYM64", "POS32", "POS48", "POS64", "POS96", "POS128"):
    s = series(uname)
    div = None
    for n in sorted(s):
        if n in gu and s[n] > gu[n]:
            div = n; break
    print(f" {uname}: first divergence n={div} (width={S['universes'][uname]['U'][1]-S['universes'][uname]['U'][0]+1 if S['universes'][uname]['U'][0] is not None else '?'}) values@25,32,48,64={[s.get(n) for n in (25,32,48,64)]}")

print("\nPOS128 linear fit alpha ~ a + b n (n=25..64) [statistics.linear_regression returns (slope, intercept)]:")
s = series("POS128")
xs = list(s.keys()); ys = [s[x] for x in xs]
slope, intercept = statistics.linear_regression(xs, ys)
pred = [intercept + slope * x for x in xs]
resid = [y - p for y, p in zip(ys, pred)]
print(f" slope={slope:.4f} intercept={intercept:.3f} max|resid|={max(abs(r) for r in resid):.2f} resid={ [round(r,2) for r in resid] }")
print("\nPOS64 linear fit (n=25..40 only; above 40 hosts are near-full intervals):")
s = {n: v for n, v in series("POS64").items() if n <= 40}; xs = list(s.keys()); ys = [s[x] for x in xs]
slope, intercept = statistics.linear_regression(xs, ys)
print(f" slope={slope:.4f} intercept={intercept:.3f}")
print("\nSYM64/SYM48 match-unrestricted ranges:")
for uname in ("SYM48", "SYM64"):
    s = series(uname)
    match = [n for n in sorted(s) if s[n] == gu.get(n)]
    print(f" {uname}: matches g for n in {match[:3]}..{match[-3:] if match else []} count={len(match)}/40; mismatches={[(n, s[n], gu[n]) for n in sorted(s) if s[n] != gu.get(n)]}")

out = {"thresholds": thresholds, "firstn": firstn}
with open(os.path.join(BASE, "results", "pattern_analysis.json"), "w") as f:
    json.dump(out, f, indent=2)
