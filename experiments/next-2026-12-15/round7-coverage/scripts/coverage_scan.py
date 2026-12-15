#!/usr/bin/env python3
"""Round 7 Track R7-B: M''_{d>=alpha k} transfer-of-coverage counterexamples.

Stdlib only. Moments / Z-values / ratios are exact Fractions where stated.
Grid-moment values U_{r,s} for heterogeneous kernels are computed in
log-domain floats (logsumexp of positive terms) and labelled Numerical;
the single-kernel (column) equivalences Ephi^2<=2^{1/d}, Ephi^{2k}<=2 are
checked exactly.

Families:
 S1 soft/hard column cover phi in {eps,v}, disjoint blocks, Row equality.
 S2 scaled quotient G=k-1 (t=1 collapsed G2k term).
 S3 concentrate-then-kill: internal theta on S x S, cross bad only on S.
 S4 soft quotient B=1 (F=1 off first-coordinate equality, c0 on it).
 S5 Gram-diagonal scaling B0 x partition (formula values, exact).
 S6 ANOVA partial sums for the column-cover family.
 S7 constants eta(alpha), excess bound 1/e vs (ln2)/2.
"""
from fractions import Fraction
from math import log, log2, ceil, comb, lgamma, exp, inf

def log_frac(fr):
    if fr <= 0: return -inf
    return log(fr.numerator) - log(fr.denominator)

def logsumexp(xs):
    m = max(xs)
    if m == -inf: return -inf
    return m + log(sum(exp(x - m) for x in xs))

def logC(n, k):
    if k < 0 or k > n: return -inf
    return lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)

print("=" * 80)
print("S1. SOFT/HARD COLUMN COVER: phi=eps w.p. q, v w.p. 1-q, blocks disjoint")
print("Row equality v=(mu-q*eps)/(1-q), mu=1-1/d, q=c/m, m=k-1, c=mq<=1.")
print("Ratio R=(1-c)v^m + c*eps*v^(m-1)  [EXACT]. Tests exact:")
print("C2 iff (Ephi^2)^d<=2 ; G2k iff Ephi^(2k)<=2.")
print("=" * 80)
alpha_star = 2.0 / (2.0 - log(2.0))
print(f"alpha* = {alpha_star:.6f}")
for alpha_d in [2.0, 3.0]:
    eta = 1.0 - 1.0/alpha_d - log(2.0)/2.0
    print(f"alpha={alpha_d}: eta(alpha)=1-1/alpha-(ln2)/2 = {eta:.4f} "
          f"(asymptotic min soft ratio ~ sqrt(2)*eta = {2**0.5*eta:.4f})")
eps_grid = [Fraction(0), Fraction(1,32), Fraction(1,16), Fraction(1,8),
            Fraction(1,4), Fraction(3,8), Fraction(1,2)]
c_grid = [Fraction(1,2), Fraction(4,5), Fraction(9,10), Fraction(1)]
for k in [4, 8, 16, 32, 64]:
    m = k - 1
    for alpha_d in [1.6, 2.0, 3.0]:
        d = ceil(alpha_d * k)
        mu = Fraction(d - 1, d)
        best = None  # (ratio, eps, c, v, passC2, passG)
        hard = None
        for eps in eps_grid:
            for c in c_grid:
                q = c / m
                if q >= 1: continue
                v = (mu - q * eps) / (1 - q)
                if v <= 0: continue
                E2 = (1 - q) * v * v + q * eps * eps
                E2k = (1 - q) * v ** (2 * k) + q * eps ** (2 * k)
                passC2 = (E2 ** d <= 2)
                passG = (E2k <= 2)
                R = (1 - c) * v ** m + c * eps * v ** (m - 1)
                rec = (R, eps, c, v, passC2, passG, E2, E2k)
                if eps == 0 and c == 1:
                    hard = rec
                if passC2 and passG:
                    if best is None or R < best[0]:
                        best = rec
        R, eps, c, v, pC, pG, E2, E2k = hard
        print(f"k={k:2d} d={d:3d} (d/k={d/k:.3f}) HARD c=1,eps=0: v={float(v):.5f} "
              f"Ephi^(2k)={float(E2k):.4f} log2(E/2)={log2(float(E2k)/2) if E2k>0 else -999:+.4f} "
              f"passC2={pC} passG2k={pG} R=0")
        if best is not None:
            Rb, eb, cb, vb, _, _, E2b, E2kb = best
            loss = -log_frac(Rb) / m
            print(f"   min passing in grid: eps={eb} c={cb} v~{float(vb):.5f} "
                  f"R={Rb} (~{float(Rb):.5f}) loss/m={loss:.5f} "
                  f"Ephi2~{float(E2b):.4f} Ephi^(2k)~{float(E2kb):.4f}")
        else:
            print("   min passing in grid: NONE")

print()
print("=" * 80)
print("S2. SCALED QUOTIENT G=k-1, v=(1-1/d)/(1-1/G), homogeneous F=v*1{x!=y}")
print("Ratio at m=G is 0 (pigeonhole). G2k t=1 term: G^(1-2k)*(Ephi^(2k))^(kp),")
print("phi = v w.p. 1-1/G else 0. U>=t=1 term, so t1>2^(kp) => G2k FAILS [proof].")
print("p=18k. Ephi^(2k) EXACT; log2(t1) vs kp float [Numerical].")
print("=" * 80)
for k in [4, 6, 8, 12, 16, 32, 64]:
    G = k - 1; m = k - 1; p = 18 * k; s = k * p
    for alpha_d in [1.6, 2.0]:
        d = ceil(alpha_d * k)
        v = Fraction(d - 1, d) / Fraction(G - 1, G)
        E2k = Fraction(G - 1, G) * v ** (2 * k)
        log2t1 = (1 - 2 * k) * log2(G) + s * (log_frac(E2k) / log(2.0))
        print(f"k={k:2d} d={d:3d} v~{float(v):.5f} Ephi^(2k)~{float(E2k):.4f} "
              f"(<=2? {E2k<=2}) log2(t1)={log2t1:.2f} vs kp={s} "
              f"t1_excess={log2t1-s:+.2f} -> G2k {'FAILS (t1 term)' if log2t1>s else 't1 term ok (inconclusive)'}")

print()
print("=" * 80)
print("S3. CONCENTRATE-THEN-KILL (diluted bad rows)")
print("X_i: S subset fraction aS. Internal: theta on SxS else 1.")
print("Cross F_j(x,y)=phi_j(y) if x in S else 1; phi soft cover c=1, eps.")
print("Z_A, H_t, ratio R EXACT Fractions. U tests float logsumexp [Numerical].")
print("p = smallest even >= 3k*log2(4B), B=max(theta,v,1).")
print("=" * 80)
def U_internal_log(r, s, aS, theta_f):
    # E prod K(x_a,y_b), K=theta on SxS else 1; t=#rows in S, u=#cols in S: theta^(tu)
    if aS == 1.0:
        return r * s * log(theta_f) if theta_f > 0 else 0.0
    terms = []
    la = log(aS); l1a = log(1 - aS)
    for t in range(r + 1):
        lt = logC(r, t) + t * la + (r - t) * l1a
        for u in range(s + 1):
            terms.append(lt + logC(s, u) + u * la + (s - u) * l1a + t * u * log(theta_f))
    return logsumexp(terms)

def U_cross_log(r, s, aS, q_f, v_f, eps_f):
    # rows in S w.p. aS contribute phi(y_b), else 1: E = sum_t Bin(r,t)aS^t(1-aS)^(r-t)*(Ephi^t)^s
    terms = []
    for t in range(r + 1):
        if aS == 1.0 and t < r: continue
        if aS == 0.0 and t > 0: continue
        if aS >= 1.0: lp = 0.0
        elif aS <= 0.0: lp = 0.0
        else: lp = logC(r, t) + t * log(aS) + (r - t) * log(1 - aS)
        if t == 0:
            logE = 0.0
        else:
            Ept = (1 - q_f) * v_f ** t + q_f * eps_f ** t
            if Ept <= 0: continue
            logE = s * log(Ept)
        terms.append(lp + logE)
    return logsumexp(terms)

for k in [4, 8, 12]:
    m = k - 1; d = ceil(2.0 * k); mu = Fraction(d - 1, d)
    results = []
    for aS in [Fraction(1), Fraction(1,4), Fraction(1,16)]:
        for theta in [Fraction(1), Fraction(3,2), Fraction(2), Fraction(4)]:
            for eps in [Fraction(0), Fraction(1,4)]:
                c = Fraction(1); q = c / m
                v = (mu - q * eps) / (1 - q)
                if v <= 0: continue
                # exact Z_A and ratio
                ZA = Fraction(0); numer = Fraction(0)
                for t in range(m + 1):
                    wt = Fraction(comb(m, t)) * aS ** t * (1 - aS) ** (m - t) * theta ** (t * (t - 1) // 2)
                    ZA += wt
                    if t == 0:
                        Ht = Fraction(1)
                    else:
                        Ht = v ** (t - 1) * ((1 - t * q) * v + t * q * eps)
                    numer += wt * Ht
                R = numer / ZA if ZA > 0 else Fraction(0)
                mu_allbad = (aS ** m * theta ** (m * (m - 1) // 2)) / ZA if ZA > 0 else Fraction(0)
                # float tests
                B = max(float(theta), float(v), 1.0)
                p = int(ceil(3 * k * log2(4 * B)))
                if p % 2: p += 1
                p = max(p, 2)
                aSf = float(aS); thf = float(theta); vf = float(v); ef = float(eps); qf = float(q)
                # internal C2: U_{2,d(p+1)}<=2^(p+1); G2k: U_{2k,kp}<=2^(kp)
                l_int_C2 = U_internal_log(2, d * (p + 1), aSf, thf)
                l_int_G = U_internal_log(2 * k, k * p, aSf, thf)
                l_cro_C2 = U_cross_log(2, d * (p + 1), aSf, qf, vf, ef)
                l_cro_G = U_cross_log(2 * k, k * p, aSf, qf, vf, ef)
                passes = (l_int_C2 <= (p + 1) * log(2) + 1e-9 and l_int_G <= k * p * log(2) + 1e-9
                          and l_cro_C2 <= (p + 1) * log(2) + 1e-9 and l_cro_G <= k * p * log(2) + 1e-9)
                excess = max(l_int_C2 / log(2) - (p + 1), l_int_G / log(2) - k * p,
                             l_cro_C2 / log(2) - (p + 1), l_cro_G / log(2) - k * p)
                results.append((passes, R, aS, theta, eps, v, p, float(mu_allbad), excess))
    passing = [r for r in results if r[0]]
    print(f"k={k} d={d} m={m}: {len(passing)}/{len(results)} combos pass (float U)")
    if passing:
        passing.sort(key=lambda r: float(r[1]))
        for (ps, R, aS, th, ep, v, p, mab, ex) in passing[:4]:
            print(f"  PASS aS={float(aS):.4f} theta={th} eps={ep} p={p} "
                  f"R={float(R):.5f} (exact {R}) mu_A(allbad)~{mab:.2e} maxlog2excess={ex:+.2f}")
    # best failing with smallest ratio, for contrast
    failing = sorted([r for r in results if not r[0]], key=lambda r: float(r[1]))
    for (ps, R, aS, th, ep, v, p, mab, ex) in failing[:3]:
        print(f"  FAIL aS={float(aS):.4f} theta={th} eps={ep} p={p} "
              f"R={float(R):.5f} mu_A(allbad)~{mab:.2e} maxlog2excess={ex:+.2f}")
    # also: max mu_A(allbad) among passing (concentration achieved?)
    if passing:
        print(f"  max mu_A(all-bad) among passing = {max(r[7] for r in passing):.4e}")

print()
print("=" * 80)
print("S4. SOFT QUOTIENT B=1: F=1 if x1!=y1 else c0=1-G/d, G=k-1, d=2k")
print("Tests vacuous (0<=F<=1 => U<=1). Z_m EXACT via occupancy DP [Fractions].")
print("Pointwise theory: ratio_m >= 1-m/d (B<=1 union bound).")
print("=" * 80)
for k in [4, 8, 16]:
    G = k - 1; d = 2 * k
    c0 = Fraction(d - G, d)
    assert 0 < c0 < 1
    # DP over boxes: dp[balls][pairs]=count * c0^pairs (Fraction), boxes=G
    maxpairs = k * (k - 1) // 2
    def Zm(mm):
        dp = {(0, 0): Fraction(1)}
        for _box in range(G):
            ndp = {}
            for (used, pr), val in dp.items():
                for n in range(0, mm - used + 1):
                    key = (used + n, pr + n * (n - 1) // 2)
                    add = val * comb(mm - used, n) * c0 ** (n * (n - 1) // 2)
                    ndp[key] = ndp.get(key, Fraction(0)) + add
            dp = ndp
        tot = sum(val for (used, pr), val in dp.items() if used == mm)
        return tot / (G ** mm)
    Zs = [Fraction(1)] + [Zm(mm) for mm in range(1, k + 1)]
    ratios = [Zs[i + 1] / Zs[i] if Zs[i] > 0 else None for i in range(k)]
    ok = all(ratios[i] >= Fraction(d - i, d) for i in range(k))
    print(f"k={k} G={G} d={d} c0={c0} ratios={[str(r) for r in ratios]}")
    print(f"   ratio_m >= 1-m/d for all m? {ok}; min ratio={float(min(ratios)):.5f}; "
          f"Z_k={float(Zs[k]):.6f} Lambda_k~{-log_frac(Zs[k]):.4f} (k^2/d={k*k/d:.2f})")

print()
print("=" * 80)
print("S5. GRAM-DIAGONAL SCALING: sigma1(J_jk)^2 * E[Gram_ij*Gram_ik] ~ B^2/(8k-1)")
print("partition q=1/(8k) (jk), B/0 edges (ij,ik), M->inf. EXACT formula values.")
print("Also partition tests at d=2k: Eg^2<=2^(1/d), Eg^(2k)<=2 [EXACT].")
print("=" * 80)
for k in [8, 16, 32]:
    q = Fraction(1, 8 * k); d = 2 * k
    Eg2 = Fraction(1, 1) / (1 - q)
    Eg2k = (Fraction(8 * k, 8 * k - 1)) ** (2 * k - 1)
    print(f"k={k}: Eg^2={Eg2} passC2(Eg2^d<=2)={Eg2**d<=2}; Eg^(2k)={(8*k)/(8*k-1)}^(2k-1)~{float(Eg2k):.4f} passG={(Eg2k<=2)}")
    for Bb in [2, 4, 16, 64, 256, 1024]:
        val = Fraction(Bb * Bb, 8 * k - 1)
        print(f"   B={Bb:4d}: sigma1^2*D = B^2/(8k-1) = {float(val):.4f}  (exact {val})")

print()
print("=" * 80)
print("S5b. DETERMINISTIC MIXED B/0 x PARTITION (exact U=1, ||d_i||_2^2=2)")
print("Vertices i,j,k. X_i: half typeA, half typeB. Block B_k subset X_k, |B_k|/|X_k|=1/Bb.")
print("F_ij(x,y)=Bb*1_{y in S_j} (typeA x, |S_j|/|X_j|=1/Bb) else 1 (typeB).")
print("F_ik(x,z)=Bb*1_{z in B_k} (typeA) else 1.  F_jk(y,z)=g(z), g=0 on B_k, =Bb/(Bb-1) else.")
print("Row means =1 (typeA: Bb*(1/Bb)=1). U_{r,s}(F_ik)=[(1/2)+(1/2)(q*Bb)^s]^r=1 since q*Bb=1.")
print("sigma1(J_jk)^2=q/(1-q)=1/(Bb-1). Gram(i,i)=Bb (typeA) / 1 (typeB).")
print("E Gram_ij*Gram_ik=(Bb^2+1)/2; centered product=((Bb-1)/2)^2.")
print("d_i: typeB -> 1/Z=2, typeA -> 0 (F_ik supported where g=0); Z=1/2; ||d_i||_2^2=2 [EXACT].")
print("=" * 80)
for Bb in [8, 64, 512, 4096]:
    q = Fraction(1, Bb)
    sig2 = q / (1 - q)
    Eprod = Fraction(Bb * Bb + 1, 2)
    cent = Fraction((Bb - 1) ** 2, 4)
    print(f"B={Bb:5d}: sigma1^2*Eprod = {float(sig2*Eprod):.4f} (exact {sig2*Eprod}); "
          f"sigma1^2*centered = {float(sig2*cent):.4f} (exact {sig2*cent}); "
          f"||d_i||_2^2 = 2 exactly; Z_A=1/2, ratio Z_ijk/Z_ij = 1/2")

print()
print("=" * 80)
print("S6. ANOVA PARTIAL SUMS for column cover (c=1): R=sum_{t=0}^m S_t [EXACT]")
print("S_t=C(m,t)[(1-tq)(v-1)^t + tq(eps-1)(v-1)^(t-1)], q=1/m.")
print("=" * 80)
for k in [8, 16, 32]:
    m = k - 1
    for alpha_d in [1.6, 3.0]:
        d = ceil(alpha_d * k); mu = Fraction(d - 1, d)
        for eps in [Fraction(0), Fraction(1,4)]:
            q = Fraction(1, m)
            v = (mu - q * eps) / (1 - q)
            St = [Fraction(1)]
            for t in range(1, m + 1):
                St.append(comb(m, t) * ((1 - t * q) * (v - 1) ** t + t * q * (eps - 1) * (v - 1) ** (t - 1)))
            R = sum(St)
            Rform = eps * v ** (m - 1)  # c=1: (1-c)v^m + c*eps*v^(m-1)
            assert R == Rform, (k, d, eps, R, Rform)
            parts = {}
            sacc = Fraction(0)
            for t, val in enumerate(St):
                sacc += val
                if t in (1, 2, 3, 4, 6, 10):
                    parts[t] = sacc
            print(f"k={k:2d} d={d:2d} eps={eps}: R={float(R):.6f} "
                  + " ".join(f"P{t}={float(parts[t]):+.4f}" for t in sorted(parts))
                  + f"  S1={float(St[1]):+.4f} S2={float(St[2]):+.4f} S3={float(St[3]):+.4f} S4={float(St[4]):+.4f}")
            # tail after pair = R-P2, first omitted S3 share
            print(f"   tail beyond pair (R-P2)={float(R-parts[2]):+.5f}; S3/tail={float(St[3]/(R-parts[2])) if R!=parts[2] else 0:.3f}")

print()
print("=" * 80)
print("S7. CONSTANTS")
print("=" * 80)
print(f"alpha* (hard/G2k sharp) = 2/(2-ln2) = {alpha_star:.6f}, (ln2)/2={log(2)/2:.6f}")
print(f"1/e (excess bound via Holder, (gamma wedge 1) truncation) = {1/2.718281828459045:.6f}; "
      f"alpha1=e/(e-1)={2.718281828459045/1.718281828459045:.6f}")
for a in [1.6, 2.0, 3.0, 4.0]:
    print(f"alpha={a}: eta=1-1/alpha-(ln2)/2={1-1/a-log(2)/2:+.4f}")
print("ALL SECTIONS DONE")
