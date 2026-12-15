#!/usr/bin/env python3
"""Round 8 Track D: TC shortcut counterexample + sequential exposure + exponent audit.

Stdlib only, deterministic. Exact Fractions for all finite-model quantities;
floats only where a logarithm of an irrational/power is evaluated and labelled.
No Lean, no randomness, no seeds.
"""
import math
from fractions import Fraction
from itertools import product as iproduct

def ceil_log2_int(n):
    """Smallest p>=0 with 2**p >= n (n positive int)."""
    assert n >= 1
    if n == 1:
        return 0
    p = n.bit_length() - 1
    if (1 << p) == n:
        return p
    return p + 1

def even_at_least(p):
    return p if p % 2 == 0 else p + 1

def mu_moment(L, q):
    """E[g^q] for g: 1 w.p.1/L, L^2 w.p.(L-1)/L^3, 0 else. Exact Fraction."""
    return Fraction(1, L) + Fraction(L - 1, L**3) * Fraction(L ** (2 * q))

def phi_values(L):
    """Coordinate values in [L^3]: first L^2 ->1, next L-1 ->L^2, rest ->0."""
    vals = []
    for t in range(L**3):
        if t < L**2:
            vals.append(1)
        elif t < L**2 + (L - 1):
            vals.append(L * L)
        else:
            vals.append(0)
    return vals

print("=" * 78)
print("S1. Parametric TC-counterexample family: m=k-1, d=2k, L=k, B=L^2")
print("   f_i(x,y)=g(y_{i,x}), X_i=[H] (i in A), X_j0=[L^3]^(A x [H]), internal=1")
print("   p = least even with ((4B)^k)^3 <= 2^p (COVERAGE S1 cost condition).")
print("   NOTE: p=6k (B=1 quotient) does NOT satisfy this for B=k^2, k>=2:")
for k in range(2, 6):
    B = k * k
    lhs = (4 * B) ** (3 * k)
    print(f"    k={k}: (4B)^(3k) <= 2^(6k)? {lhs <= 2**(6*k)} "
          f"(log2 LHS={3*k*math.log2(4*B):.3f} > 6k={6*k})")
print()
print(" k | m | d | B | p_min | mu1 | mu2 (exact) | log2 mu_{2k} | pi=P(C>=delta)")
print("   |   |   |   |       |     |             |   (float)    | (exact)")
assert mu_moment(5, 1) == 1
for k in range(2, 17):
    L = k; m = k - 1; d = 2 * k; B = L * L
    p = even_at_least(ceil_log2_int((4 * B) ** (3 * k)))
    assert (4 * B) ** (3 * k) <= 2 ** p
    mu1 = mu_moment(L, 1); mu2 = mu_moment(L, 2); mu2k = mu_moment(L, 2 * k)
    assert mu1 == 1  # Row mean =1 >= 1-1/d
    pi = Fraction(1, L) + Fraction(L - 1, L**3)  # P(g>=delta), 0<delta<=1
    assert pi == Fraction(L*L + L - 1, L**3)
    # log J = m*(log pi + ell), ell = [2(L-1)/(L^2+L-1)]*log L  (exact coeff * logL)
    ell_coeff = Fraction(2 * (L - 1), L * L + L - 1)
    logJ = m * (math.log(float(pi)) + float(ell_coeff) * math.log(L))
    slack = Fraction(m, d) + Fraction(m, k) + 1  # m/d+m/k+1, bounded by 5/2
    if k <= 8 or k in (12, 16):
        print(f" {k:2d}|{m:3d}|{d:3d}|{B:3d}|{p:6d} | {mu1} | {mu2} | "
              f"{math.log2(float(mu2k)) if mu2k < 10**300 else float(mu2k.numerator.bit_length()) + math.log2(float(Fraction(mu2k.numerator, mu2k.denominator)) / 2**(mu2k.numerator.bit_length()-1)) - 1:12.2f} | {pi}")
        print(f"     logJ={logJ:.4f}  J=exp(logJ)={math.exp(logJ):.3e}  "
              f"logJ/(m/d+m/k+1)={logJ/float(slack):.3f}  (m/d+m/k+1)={float(slack):.3f}")
    # TC1+TC2 impossibility margin grows: logJ -> -infty like -(k-1)log k
    assert logJ < 0
print()
print("Claim check: mu_{2k} huge (marginal moment) but grid U uses distinct rows:")
print(" U_{r,s}=E_{x^r}[prod_distinct mu_{mult}^s]; all-distinct term=1;")
print(" collision prob <= C(r,2)/H; non-distinct factor <= B^{s(r-1)} <= B^{rs}.")
print(" Hence U_{r,s} <= 1 + C(r,2) B^{rs}/H.  H chosen after (k,d,p,B):")
for k in range(2, 9):
    L = k; d = 2 * k; B = L * L
    p = even_at_least(ceil_log2_int((4 * B) ** (3 * k)))
    # C2: r=2, s=d(p+1); G2k: r=2k, s=kp. Need C(r,2)B^{rs}/H <= 1.
    def log2_Hneed(r, s):
        return math.log2(math.comb(r, 2)) + r * s * math.log2(B)
    needC2 = log2_Hneed(2, d * (p + 1))
    needG = log2_Hneed(2 * k, k * p)
    Hlog2 = max(needC2, needG)
    print(f" k={k}: p={p}  log2 H_needed(C2)~{needC2:.1f}  (G2k)~{needG:.1f}  "
          f"=> choose integer H>2^{Hlog2:.0f} (finite); then U<=2<=thresholds")
    # exact C2 formula check at this H scale is symbolic: U_{2,s}=1-1/H+mu2^s/H
    mu2 = mu_moment(L, 2)
    assert mu2 <= B  # mu2 <= B^{2-1} * mu1 = B
print(" Exact U_{2,s} formula: U = (1-1/H)*1 + (1/H)*mu_2^s  (distinct vs collision).")

print()
print("=" * 78)
print("S2. Miniature brute-force enumeration (sanity, L=2, m=2, H=2; NOT L=k)")
print("    g on [8]: values [1,1,1,1,4,0,0,0]; Y in [8]^(2x2)=4096, W in [2]^2.")
L = 2; m = 2; H = 2
gvals = phi_values(L)
assert gvals.count(1) == 4 and gvals.count(4) == 1 and gvals.count(0) == 3
delta = Fraction(1, 2)
# Joint enumeration: index ycoord[(i,x)] in 0..7
coords = [(i, x) for i in range(m) for x in range(H)]
cntC = {}
cntProd = Fraction(0); cntJoint = {}
N = 0
gamma_vals = {0: {}, 1: {}}
for ytuple in iproduct(range(8), repeat=4):
    ymap = dict(zip(coords, ytuple))
    for w in iproduct(range(H), repeat=m):
        C = tuple(gvals[ymap[(i, w[i])]] for i in range(m))
        cntJoint[C] = cntJoint.get(C, 0) + 1
        pr = Fraction(1)
        for c in C: pr *= c
        cntProd += pr
        N += 1
        for i in range(m):
            cntC.setdefault(i, {})
            cntC[i][C[i]] = cntC[i].get(C[i], 0) + 1
    for i in range(m):
        gam = Fraction(sum(gvals[ymap[(i, x)]] for x in range(H)), H)
        gamma_vals[i][gam] = gamma_vals[i].get(gam, 0) + 1
Rmini = cntProd / N
print(f" joint outcomes N={N}; E[prod C_i] = {Rmini}  (assert =1)")
assert Rmini == 1
for i in range(m):
    dist = {v: Fraction(c, N) for v, c in sorted(cntC[i].items())}
    print(f" C_{i} dist {dist}; P(C>=1/2)={sum(p for v,p in dist.items() if v>=delta)}")
    assert dist.get(1, Fraction(0)) == Fraction(1, L)
    assert dist.get(4, Fraction(0)) == Fraction(1, 8)
    assert dist.get(0, Fraction(0)) == Fraction(3, 8)
# independence: joint prob factorises
for C, c in cntJoint.items():
    pj = Fraction(c, N)
    pf = Fraction(1)
    for i in range(m):
        pf *= Fraction(cntC[i][C[i]], N)
    assert pj == pf
print(" C_0,C_1 independent (joint=marginal product asserted for all support cells)")
for i in range(m):
    tot = sum(gamma_vals[i].values())
    dist = {v: Fraction(c, tot) for v, c in sorted(gamma_vals[i].items())}
    print(f" gamma_{i} (H=2 miniature) dist {dist}  mean={sum(v*p for v,p in dist.items())}")
# U_{2,2} brute for kernel i=0 on effective Y-block [8]^2 (other coords integrate out)
mu2 = mu_moment(L, 2)
Ubrute = Fraction(0); cnt = 0
Yblock = list(iproduct(range(8), repeat=H))  # (y_{0,0},y_{0,1})
for xa in iproduct(range(H), repeat=2):
    for yb in iproduct(Yblock, repeat=2):
        pr = Fraction(1)
        for a in range(2):
            for b in range(2):
                pr *= gvals[yb[b][xa[a]]]
        Ubrute += pr; cnt += 1
Ubrute /= cnt
Uformula = 1 - Fraction(1, H) + Fraction(mu2**2, H)
print(f" U_{{2,2}} brute={Ubrute}, formula 1-1/H+mu2^2/H={Uformula}")
assert Ubrute == Uformula
print(" U formula verified by enumeration.")

print()
print("=" * 78)
print("S3. Sequential exposure on miniature (uniform mu_A): mass = E_Y prod s_i")
print("    s_i=min(1,gamma_i/delta); Q-mass E prod r_i over joint (W,Y) must equal it.")
massY = Fraction(0); massQ = Fraction(0); totY = 0
for ytuple in iproduct(range(8), repeat=4):
    ymap = dict(zip(coords, ytuple))
    gam = [Fraction(sum(gvals[ymap[(i, x)]] for x in range(H)), H) for i in range(m)]
    sprod = Fraction(1)
    for i in range(m):
        sprod *= min(Fraction(1), gam[i] / delta)
    massY += sprod; totY += 1
    for w in iproduct(range(H), repeat=m):
        rprod = Fraction(1)
        for i in range(m):
            Ci = gvals[ymap[(i, w[i])]]
            rprod *= Fraction(Ci) / max(delta, gam[i])
        massQ += rprod
massY /= totY; massQ /= (totY * H**m)
print(f" E_Y prod s_i = {massY};  E_{{W,Y}} prod r_i = {massQ}")
assert massY == massQ
print(f" delta^m * mass = {delta**m * massY} <= R=1 (sequential bound, miniature)")

print()
print("=" * 78)
print("S4. Obstruction candidates that FAIL the actual grid tests (exact/log2)")
# (a) Singleton-A version of Task1 cross (X_i singleton): U_{r,s}=(mu_r)^s
k = 4; L = 4; d = 2 * k; B = L * L
p = even_at_least(ceil_log2_int((4 * B) ** (3 * k)))
mu2 = mu_moment(L, 2)
sC = d * (p + 1)
excessC2 = sC * math.log2(float(mu2)) - (p + 1)
print(f" singleton cross: k={k} L={L} p={p} mu2={float(mu2)} C2 log2 excess "
      f"= s*log2(mu2)-(p+1) = {excessC2:.1f} >0  => C2 FAILS")
assert excessC2 > 0
# (b) Diagonal (equality) internal kernel F=c*1_{x=y}, c=H(1-1/d): U lower bound
k = 4; d = 8; H = 8; c = Fraction(H * (d - 1), d)
B = c; p = even_at_least(ceil_log2_int((int(4 * B) if B.denominator == 1 else 10**6) ** 1)) if False else 58
# use p=58: ((4*7)^4)^3 = 28^12 <= 2^58 ?
assert (28 ** 12) <= 2 ** 58
r, s = 2 * k, k * p
log2LB = (1 - r - s) * math.log2(H) + r * s * math.log2(float(c))
print(f" equality internal: H={H} c={c} r={r} s={s} all-equal term log2={log2LB:.1f} "
      f"vs G2k threshold kp={k*p} => G2k FAILS by {log2LB-k*p:.1f} bits")
assert log2LB > k * p
# exact U_{2,2} for equality kernel, H=4, c=3 (illustration of formula)
H2 = 4; c2 = Fraction(3)
U22 = Fraction(0); cnt = 0
for xa in iproduct(range(H2), repeat=2):
    for yb in iproduct(range(H2), repeat=2):
        pr = Fraction(1)
        for a in range(2):
            for b in range(2):
                pr *= c2 if xa[a] == yb[b] else Fraction(0)
        U22 += pr; cnt += 1
print(f" equality U_{{2,2}} exact (H=4,c=3) = {U22/cnt} (=3^4/4^3=81/64? {Fraction(81,64)})")
assert U22 / cnt == Fraction(81, 64)
# (c) Abstract deterministic-W sequential mass pi^m (Row alone insufficient):
print(" deterministic-W + Task1 cross: per-step E[s]=pi, mass=pi^m (exact):")
for L in (2, 4, 8, 16):
    pi = Fraction(L*L + L - 1, L**3); mm = L - 1
    print(f"  L={L}: pi={pi} ~{float(pi):.4f}, log mass/m = log pi = {math.log(float(pi)):.3f} -> -inf in L (exp(-omega(m)) since m=L-1)")

print()
print(" Potts/SxS reward barrier (formula eval, COVERAGE S2.3 necessary term):")
H = 1024; kk = 8; pp = 192
alphaS = Fraction(1, H)
logtheta = (pp*kk*math.log(2) + (2*kk + pp*kk) * math.log(H)) / (2*kk*pp*kk)
theta = math.exp(logtheta)
for i_minus1 in (1, 3, 7):
    post = theta**i_minus1 / (theta**i_minus1 + H - 1)
    print(f"  H=1024,k=8,p=192: theta_max~{theta:.3f}, i-1={i_minus1}: "
          f"P(W_i=0|past all 0) <= {post:.2e} (past-only factor; future ignored)")
print(" (illustrative bound evaluation, not a self-consistent cost choice)")

print()
print("=" * 78)
print("S5. Exponent audit E(a) for d0=k^a (Fractions for rational a)")
print(" fresh: C2=3a+2, G2k=8, RowFrozen=4a, RowNew=3a")
print(" seeds_branch=a+fresh; radius=a+1; E=max(seeds)+radius")
def E_of(a, row):
    fresh = {"C2": 3*a+2, "G2k": Fraction(8), "Row": (4*a if row=="frozen" else 3*a)}
    seeds = {b: a+f for b, f in fresh.items()}
    Emax = max(seeds.values()) + (a+1)
    arg = max(seeds, key=lambda b: seeds[b])
    return fresh, seeds, Emax, arg
for a in [Fraction(0), Fraction(1,2), Fraction(1), Fraction(5,4), Fraction(3,2), Fraction(2), Fraction(5,2), Fraction(3)]:
    fr, se, Ef, argf = E_of(a, "frozen")
    _, _, En, argn = E_of(a, "new")
    print(f" a={str(a):>4}: fresh(C2={fr['C2']},G2k={fr['G2k']},RowF={fr['Row']}) "
          f"seeds={se} radius={a+1} E_frozen={Ef} (max {argf}) E_rerouted={En} (max {argn}) "
          f"2a+9={2*a+9} match_frozen={Ef==2*a+9}")
    if a <= 2:
        assert Ef == 2*a+9 and En == 2*a+9
    else:
        assert Ef == 6*a+1 and En == 5*a+3
print(" crossover at a=2 (all formulas =13); E=2a+9 exactly for a<=2 (G2k branch dominates).")
astar = 2/(2-math.log(2))
print(f" alpha*=2/(2-ln2)={astar:.10f} (float); WRONG mixed formula 2*alpha*+9={2*astar+9:.4f}")
print(f" correct: d0=alpha*k is a=1 (exponent) with coefficient alpha: E={E_of(Fraction(1),'frozen')[2]}")
# H-exponent ledger (a-independent)
Hexp = {"steps":1, "fresh_C2":6, "fresh_G2k":6, "fresh_Row":6,
        "seeds":1+6, "perstep_radius":1, "radius_total":1+1, "volume":7+2}
print(f" H-exponents {Hexp}; volume H^9 independent of a (log d0 = a log k = O(H) only).")
assert Hexp["volume"] == 9 and Hexp["seeds"] == 7 and Hexp["radius_total"] == 2
print()
print("ALL ASSERTIONS PASSED")
