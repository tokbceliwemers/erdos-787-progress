"""Round3 R3-C numerical checks for collective pivot extremal families.
Pure python (stdlib only). Deterministic, no randomness except enumeration.
"""
import math
from itertools import product
from math import comb, log, exp

def logsumexp(vals):
    m = max(vals)
    return m + log(sum(exp(v-m) for v in vals))

print("=== 1. Rank-1 symmetric reused signs: F=1+s*delta*eps_i*eps_j ===")
print("Z = sum_m Bin(k,m)2^-k (1+s*delta)^Eq(m) (1-s*delta)^Ne(m)  [s=+1 symbol here as signparam]")
for a in (1.0, 1.5, 2.0):
    for k in (8, 16, 32, 64):
        delta = k**(-a/2)
        if delta >= 1: continue
        for sgn, name in ((+1, "+delta"), (-1, "-delta")):
            terms = []
            for m in range(k+1):
                eq = m*(m-1)//2 + (k-m)*(k-m-1)//2
                ne = m*(k-m)
                # log term: logC(k,m)-k log2 + eq*log(1+sgn*delta)+ne*log(1-sgn*delta)
                lt = log(comb(k,m)) - k*log(2) + eq*log(1+sgn*delta) + ne*log(1-sgn*delta)
                terms.append(lt)
            lz = logsumexp(terms)
            print(f"a={a} k={k:3d} delta={delta:.5f} {name}: logZ={lz: .4f}  "
                  f"k^2*delta^2={k*k*delta*delta:.3f} k^3*delta^3={k**3*delta**3:.3f} k*delta={k*delta:.3f}")

print()
print("=== 2. Collision kernel F=0 if x=y else M/(M-1), alphabet M ===")
print("Z = P(distinct)*b^C(k,2);  U_{2,s}=(1/M)*Gd^s+(1-1/M)*Go^s")
for (k, Mfac, a) in [(16, 2.88, 1.5), (32, 2.88, 1.5), (64, 2.88, 1.5)]:
    M = int(round(Mfac*k))
    b = M/(M-1)
    if M >= k:
        lp = sum(log(1-t/M) for t in range(k))
        lz = lp + comb(k,2)*log(b)
    else:
        lz = float("-inf")
    print(f"k={k} M={M} logZ={lz:.4f}  -k^3/(6M^2)={-k**3/(6*M*M):.4f}")
for a in (1.0, 1.5, 2.0):
    for k in (16, 32):
        d = k**a
        M = max(int(round(2.88*k)), int(round(1.45*d)))
        p = 6*k  # minimal hpL scale for B~1 (illustrative)
        s = int(round(d*(p+1)))
        Gd = M/(M-1); Go = M*(M-2)/(M-1)**2 if M > 2 else 0.0
        # log U_{2,s}
        t1 = -log(M) + s*log(Gd)
        t2 = log(1-1/M) + (s*log(Go) if Go > 0 else float("-inf"))
        lu = logsumexp([t1, t2])
        bound = (p+1)*log(2)
        b = M/(M-1)
        if M >= k:
            lz = sum(log(1-t/M) for t in range(k)) + comb(k,2)*log(b)
        else:
            lz = float("-inf")
        print(f"a={a} k={k} d={d:.1f} M={M} s={s} logU2s={lu:.2f} boundC2={bound:.2f} "
              f"passC2={lu<=bound} logZ={lz:.4f} k^3/M^2={k**3/M**2:.3f} k^2/d={k*k/d:.3f}")

print()
print("=== 3. Oriented reused rank-1: X_i={+-1}x{+-1}, F_ij=1-delta*u_i*v_j ===")
print("brute force over (u_i,v_i)^k; also insertion terms T_l/Z_A for last vertex")
for a in (1.5, 2.0):
    for k in (5, 6, 7, 8):
        delta = k**(-a/2)
        # tuples: for each i 4 states (u,v)
        states = [(1,1),(1,-1),(-1,1),(-1,-1)]
        Z = 0.0
        ZA = 0.0
        # T_l unnormalized for A=0..k-2, j0=k-1: sum over w_A, y
        Tl = [0.0]*(k-1)
        cnt = 0
        for tup in product(states, repeat=k):
            cnt += 1
            pr = 1.0
            for i in range(k):
                for j in range(i+1,k):
                    pr *= (1-delta*tup[i][0]*tup[j][1])
            Z += pr
            if True:
                prA = 1.0
                for i in range(k-1):
                    for j in range(i+1,k-1):
                        prA *= (1-delta*tup[i][0]*tup[j][1])
                ZA += prA  # summed over tup[k-1] too: factor 4, handled below
                y = tup[k-1]
                for l in range(k-1):
                    pref = 1.0
                    for i in range(l):
                        pref *= (1-delta*tup[i][0]*y[1])
                    Tl[l] += prA*pref*(-delta*tup[l][0]*y[1])
        Z /= cnt
        ZA /= cnt  # average over all k coords of internal product (last coord free: /4^1 extra? cnt includes it; prA indep of last, so ZA = E_A[prod]*1)
        Tl = [t/cnt for t in Tl]
        # Tl/Z_A : T_l as defined in two_sided (expectation over all coords incl last)
        rel = [t/ZA if ZA!=0 else float('nan') for t in Tl]
        print(f"a={a} k={k} delta={delta:.4f} Z={Z:.6f} logZ={log(Z) if Z>0 else float('-inf'):.4f} "
              f"Z_A={ZA:.6f} sumRel={sum(rel):.4f} max|rel|={max(abs(x) for x in rel):.4f} rel={['%.3f'%x for x in rel]}")

print()
print("=== 4. G2k check rank-1 symmetric: log U_{2k,kp} lower bound via collapsed rows ===")
print("U >= 2^{-(r-1)} * ((1+delta)^r+(1-delta)^r)/2 ^ s * (1/2)?? use exact collapsed contribution:")
print("contrib_all_equal_rows = 2^{-r} * (((1+delta)^r+(1-delta)^r)/2)^s * 2  (two row signs), log contrib vs kp*log2")
for a in (1.0, 1.5, 2.0):
    for k in (16, 64, 256):
        delta = k**(-a/2)
        r = 2*k; s = k*(6*k)  # p=6k illustrative (B~1)
        # log collapsed: -r*log2 + s*log(((1+d)^r+(1-d)^r)/2)   [all rows u=+1 prob 2^-r; same for -1 symmetric gives same avg]
        mx = r*log(1+delta); mn = r*log(1-delta) if delta < 1 else float("-inf")
        lse = logsumexp([mx, mn]) - log(2)
        lcoll = -r*log(2) + s*lse + log(2)  # two signs
        print(f"a={a} k={k} delta={delta:.6f} log_collapsed={lcoll:.1f} bound kp*log2={s*log(2):.1f} "
              f"ratio={lcoll/(s*log(2)):.3f}  (ratio>1 => G2k FAILS via collapsed rows alone)")
