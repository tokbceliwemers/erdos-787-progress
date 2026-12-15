#!/usr/bin/env python3
"""Round 6 Track R6-B: exact rational verification of the column-cover
counterexample to M''_{d>=k} at d=k, its threshold D_k, scaled-quotient
variant, and comparison families at d>=k.

Stdlib only (fractions, math). Deterministic. All claimed refutation
quantities are exact Fractions; float logs are used only for display /
large-exponent grid values, with the underlying moment inequalities
checked exactly.

Column-cover family (main counterexample):
  vertices 0..k-1, parameter d>=k (main case d=k), m=k-1.
  X_j = singleton for j<k-1;  X_{k-1} = [m] = {0,...,k-2} (blocks S_j={j}).
  Internal edges F_{jj'} = 1 (j<j'<k-1).
  Cross edges (j,k-1), j<k-1:  F(x,y) = phi_j(y), phi_j(y)=0 if y=j else v,
  q = 1/m,  v = (1-1/d)/(1-q).
For a kernel phi(y) (indep. of x): U_{r,s} = (E phi^r)^s exactly.
Row_d: E phi = 1-1/d.  C2_d equiv E phi^2 <= 2^{1/d}.
G2k equiv E phi^{2k} <= 2.
Z_{[k-1]} = 1,  Z_{[k]} = E_y prod_j phi_j(y) = 0 (blocks partition Y).
"""
from fractions import Fraction
from math import log, log2, comb

def log_frac(fr):
    """log of a positive Fraction via float of numerator/denominator logs."""
    return log(fr.numerator) - log(fr.denominator)

def stirling2(n, maxk):
    # S(n,t) for t=0..maxk, exact integers (DP)
    S = [0]*(maxk+1); S[0] = 1 if n == 0 else 0
    # standard recurrence
    dp = [0]*(maxk+1); dp[0] = 1
    for i in range(1, n+1):
        ndp = [0]*(maxk+1)
        for t in range(1, min(i, maxk)+1):
            ndp[t] = dp[t-1] + t*dp[t]
        dp = ndp
    return dp

print("="*78)
print("S1. COLUMN-COVER COUNTEREXAMPLE AT d=k  (exact Fraction checks)")
print("="*78)
for k in [4,5,6,8,10,16,32]:
    d = k; m = k-1; G = m
    q = Fraction(1, m)
    mu = Fraction(d-1, d)                      # 1-1/d
    v = mu/(1-q)                               # = (k-1)^2/(k(k-2)) at d=k
    # exact moments of phi
    E1 = (1-q)*v
    E2 = (1-q)*v*v
    E2k = (1-q)*v**(2*k)
    assert E1 == mu, (k, E1, mu)
    # C2 equiv: E phi^2 <= 2^{1/d}; we verify stronger E2 <= 1 (exact)
    c2_strong = (E2 <= 1)
    # exact 2^{1/d} comparison via raising to d: E2^d <= 2  (E2>=0)
    c2_exact = (E2**d <= 2)
    g2k = (E2k <= 2)
    # full enumeration of Z_[k]: Y=[m], prod_j phi_j(y)
    Zfull = Fraction(0)
    for y in range(m):
        prod = Fraction(1)
        for j in range(m):
            prod *= (Fraction(0) if y == j else v)
        Zfull += prod/m
    # truncated marginal density norm: B' = first k-2 cross edges
    mp = k-2
    Zp = Fraction(0); vals = []
    for y in range(m):
        prod = Fraction(1)
        for j in range(mp):
            prod *= (Fraction(0) if y == j else v)
        vals.append(prod); Zp += prod/m
    dvals = [t/Zp for t in vals]
    norm2 = sum(t*t for t in dvals)/m
    # Var(phi_j) and q_j=P(phi_j<1/2)
    varphi = E2 - E1*E1
    sumvar = m*varphi
    sumq = Fraction(1)  # each q_j=1/m since v>1/2>0
    print(f"k=d={k:2d} m={m:2d} v={v} (~{float(v):.6f})  Ephi={E1} "
          f"Ephi2={E2} (~{float(E2):.6f}) Ephi^{2*k}~{float(E2k):.6f}")
    print(f"   Row_d equality: {E1==mu} | C2: Ephi2<=1 {c2_strong}, Ephi2^d<=2 {c2_exact}"
          f" | G2k: Ephi^(2k)<=2 {g2k}")
    print(f"   Z_[k-1]=1  Z_[k]={Zfull}  ratio=0 | truncated ||d_{{k-1}}||_2^2={norm2}"
          f" (=k-1={k-1}? {norm2==k-1})")
    print(f"   sum Var(phi_j)={sumvar} (~{float(sumvar):.6f})  sum q_j={sumq}  "
          f"m/d={mp}/{k} boundary: q_j=1/{m}")
    assert Zfull == 0 and norm2 == k-1 and c2_exact and g2k
print("S1 PASS: ratio exactly 0 for all tested k>=4 at d=k; ||d||_2^2=k-1.")

print()
print("="*78)
print("S2. THRESHOLD D_k: max d>=k for which column-cover tests pass")
print("="*78)
print("conditions (exact in d, float logs):")
print(" (G) (1-1/d)^{2k} ((k-2)/(k-1))^{1-2k} <= 2")
print(" (C) (1-1/d)^2 (k-1)/(k-2) <= 2^{1/d}")
alpha_star = 2/(2-log(2))
print(f"asymptotic alpha* = 2/(2-ln2) = {alpha_star:.6f}")
for k in [4,6,8,12,16,24,32,64,128,256]:
    m = k-1
    def passes(d):
        mu = 1-1.0/d
        lG = 2*k*log(mu) + (1-2*k)*log((k-2)/(k-1))
        lC = 2*log(mu) + log((k-1)/(k-2)) - log(2)/d
        return (lG <= log(2)+1e-12) and (lC <= 1e-12), lG/log(2), lC
    # binary search max d in [k, 20k] (conditions monotone harder in d:
    # mu increasing => LHS moments increasing; 2^{1/d} decreasing)
    lo, hi = k, 20*k
    while lo < hi:
        mid = (lo+hi+1)//2
        if passes(mid)[0]: lo = mid
        else: hi = mid-1
    Dk = lo
    okG, ratioG, lC_at = passes(Dk)
    # G-only threshold (closed form): d <= 1/(1-theta), theta=[2*((k-2)/(k-1))^{2k-1}]^{1/2k}
    theta = (2*((k-2)/(k-1))**(2*k-1))**(1/(2*k))
    dG = 1/(1-theta) if theta < 1 else float('inf')
    print(f"k={k:3d}  D_k={Dk:4d}  D_k/k={Dk/k:.4f}  d_G2k~{dG:.2f} (d_G/k={dG/k:.4f})"
          f"  log2(G-moment at D_k)={ratioG:.4f} (<=1)")

print()
print("="*78)
print("S3. SCALED-QUOTIENT HOMOGENEOUS VARIANT (same v, G=k-1, d=k)")
print("="*78)
print("X_i=[G], F=v*1{x!=y}, v=(1-1/k)/(1-1/G). Z_m=(G)_m/G^m * v^{C(m,2)} (m<=G), 0 if m>G.")
for k in [4,5,6]:
    G = k-1; d = k
    v = Fraction(k-1, k)/Fraction(G-1, G)
    # Z by brute force over G^k assignments (small k only)
    import itertools
    def bruteZ(mm):
        tot = Fraction(0)
        for w in itertools.product(range(G), repeat=mm):
            p = Fraction(1)
            for i in range(mm):
                for j in range(i+1, mm):
                    p *= (v if w[i] != w[j] else Fraction(0))
            tot += p
        return tot/(G**mm)
    Zs = [bruteZ(mm) for mm in range(1, k+1)]
    formula = []
    for mm in range(1, k+1):
        if mm > G: formula.append(Fraction(0))
        else:
            fall = Fraction(1)
            for t in range(mm): fall *= Fraction(G-t, G)
            formula.append(fall * v**(mm*(mm-1)//2))
    print(f"k={k} G={G} v={v}  brute==formula: {Zs==formula}  Z_k={Zs[-1]} ratio_m=k-1: "
          f"{'0' if k-1==G else Zs[k-1]}")
    assert Zs == formula and Zs[-1] == 0
# G2k for scaled quotient via occupancy (distinct groups t among 2k rows), d=k, p=18k
print("G2k occupancy check (float logs): log2 U_{2k,kp} <= kp ?")
for k in [4,5,6,8,10,12]:
    G = k-1; p = 18*k; r = 2*k; s = k*p
    v = float(Fraction(k-1, k)/Fraction(G-1, G))
    S = stirling2(r, G)
    terms = []
    for t in range(1, G+1):
        if t == G: continue  # base (1-t/G)=0
        cnt = comb(G, t) * __import__('math').factorial(t) * S[t]  # assignments with given distinct set size t
        prob = cnt/(G**r)
        base = (v**r)*(1-t/G)
        if base > 0 and prob > 0:
            terms.append(log(prob) + s*log(base))
    mx = max(terms); lse = mx + log(sum(2.718281828459045**(x-mx) for x in terms))
    print(f" k={k:2d} G={G:2d} kp={s:4d} log2U~{lse/log(2):9.3f} <= kp={s} ? {lse <= s*log(2)}"
          f"  dominant t=1 term log2~{terms[0]/log(2):.3f}")

print()
print("="*78)
print("S4. COMPARISON FAMILIES AT d>=k (no violation; exact/formula ratios)")
print("="*78)
# (a) unscaled quotient G=d, B=1: ratio_m = 1-m/d
for (k,d) in [(4,4),(8,8),(8,16)]:
    ratios = [Fraction(d-m, d) for m in range(k)]
    loss = max((-log(float(r))/m if m>0 else 0) for m,r in zip(range(k), ratios))
    print(f"unscaled quotient d=k={k}: ratios={[str(r) for r in ratios]} max(-log ratio_m)/m={loss:.3f}")
    assert all(r > 0 for r in ratios)
# (b) tensor two-value R=1,D=d: F(x,y)=r(x), r in {1,1-1/d} halves. ratio_m=E r^m.
for (k,d) in [(4,4),(8,8),(8,16)]:
    r = Fraction(d-1, d)
    def Er(e): return (1 + r**e)/2
    ratios = [Er(m) for m in range(k)]
    norm20 = Er(2*(k-1))/Er(k-1)**2
    print(f"tensor R=1 d={d} k={k}: ratio_m={[str(x) for x in ratios]} ||d_0||_2^2(A=[k])={norm20} (~{float(norm20):.4f})")
# (c) left spike dominant term (M->inf): f=B_s w.p.1/M else c=1-1/d; ratio_m ~ c^m for the
#     bulk (exact factorised Z_m formula in PIVOT S5.1 with finite M=10^6, B_s=2)
for (k,d) in [(4,4),(8,8)]:
    M = 10**6; Bs = 2.0; c = 1-1/d
    def Zm(mm):
        z = 1.0
        for e in range(mm): z *= (Bs**e + (M-1)*(c**e))/M
        return z
    ratios = [Zm(m+1)/Zm(m) for m in range(k)]
    print(f"spike (M=1e6,Bs=2) d={d} k={k}: ratios~{[round(x,6) for x in ratios]} loss/step~{-log(ratios[-1])/(k-1) if ratios[-1]>0 else float('inf'):.4f}")

print()
print("="*78)
print("S5. GRID SEARCH over two-point column kernels at d=k (phi in {0,v})")
print("="*78)
print("phi_j zero-blocks of size q (disjoint in Y of size N=m*t); v=(1-1/d)/(1-q).")
print("ratio=(1-mq)_+ * v^m  (0 iff mq>=1). Tests: Ephi2<=2^{1/d}, Ephi^{2k}<=2.")
for k in [4,6,8]:
    d = k; m = k-1
    found = []
    for num in range(0, 41):
        q = Fraction(num, 40*m)  # q = (num/40)/m  -> mq=num/40
        if q >= 1: continue
        v = Fraction(d-1, d)/(1-q)
        E2 = (1-q)*v*v; E2k = (1-q)*v**(2*k)
        passes = (E2**d <= 2) and (E2k <= 2)
        cover = (m*q >= 1)
        if passes and cover: found.append((q, v))
    print(f"k={k}: passing+covering q values (num/40/m): "
          f"{[str(q) for q,v in found]}  first v={found[0][1] if found else None}")
    # also report qmax by G2k alone (no cover) for contrast
print()
print("S6. GRAM-DIAGONAL heterogeneous scaling (formula values, B/0 + partition)")
print("q_ch = (ln2)/(4k) (partition jk, passes C2/G2k at d=k with margin);")
print("sigma1(J_jk)^2 = q/(1-q);  D = E Gram_ij Gram_ik ~ B^2 (B/0 edges, M->inf).")
for k in [8,16]:
    qq = log(2)/(4*k); sig2 = qq/(1-qq)
    for B in [2,4,16,64]:
        prod = sig2*B*B
        print(f" k={k} B={B:2d}: sigma1^2*D ~ {prod:.4f}   ratio to (1/k^2+1/k) ~ {prod/(1/k*k*0+1/k):.1f} (grows as B^2)")
print()
print("ALL CORE CHECKS PASS (S1 exact, S3 exact brute for k<=6).")
