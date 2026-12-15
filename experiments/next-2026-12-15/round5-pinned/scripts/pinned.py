"""Round5 R5-B numerics: averaged pinned ratio M''.

Stdlib only. Sections:
 1 Quotient-collision refutation (exact enumeration + exact test values).
 2 Spike / tensor analytic per-insertion losses.
 3 N2 concentrate-then-kill grid search (exact tests + exact ratio).
 4 N3 hierarchical two-coordinate concentrate-then-kill (exact).
 5 N4 Potts internal + bad-at-x0 cross (exact enumeration, exact UG via compositions).
 6 Gram-diagonal / variance tables (analytic on families).

Conventions: vertices 0..k-1, A=[m]={0..m-1}, insertion j0=m.
Row_d: min_x E_y F(x,y) >= 1-1/d.  C2_d: U_{2,d(p+1)} <= 2^{p+1}.
G2k: U_{2k,kp} <= 2^{kp}.  p = least even >=2 with ((4*Bbound)^k)^3 <= 2^p.
All logs natural unless stated. Losses: L_m = -log(ratio_m)/m (m>=1).
"""
import math
from itertools import product as iproduct

def logsumexp(vals):
    mx = max(vals)
    if mx == -math.inf: return mx
    return mx + math.log(sum(math.exp(v-mx) for v in vals))

def log_binom_pmf(n, q, t):
    if t < 0 or t > n: return -math.inf
    if q == 0: return 0.0 if t == 0 else -math.inf
    if q == 1: return 0.0 if t == n else -math.inf
    return (math.lgamma(n+1)-math.lgamma(t+1)-math.lgamma(n-t+1)
            + t*math.log(q) + (n-t)*math.log(1-q))

def min_p(k, Bbound):
    B = max(1.0, Bbound)
    need = 3*k*math.log2(4*B)
    p = int(math.ceil(need - 1e-12))
    p = max(p, 2)
    if p % 2: p += 1
    return p

def logU2_2type(alpha, Gss, Gsn, Gnn, s):
    # row types: bad (prob alpha), good (prob 1-alpha); Gram entries as given
    terms = []
    for w, G in ((alpha*alpha, Gss), (2*alpha*(1-alpha), Gsn), ((1-alpha)**2, Gnn)):
        if w == 0: continue
        if G < 0: raise ValueError("Gram negative")
        terms.append(math.log(w) + (s*math.log(G) if G > 0 else (-math.inf if s > 0 else 0.0)))
    return logsumexp(terms)

print("="*100)
print("SECTION 1: Quotient-collision family  F(x,y)=1_{x1 != y1}  on X=[d]x[T]")
print("Row_d mean = 1-1/d exactly. F in {0,1} => every grid moment U <= 1 (product in {0,1}),")
print("so C2_d (<=2^{p+1}) and G2k (<=2^{kp}) pass for every admissible p, for ALL d,k,T.")
print("Exact enumeration below verifies Z ratios; UG also computed exactly via occupancy formula.")
print()
for (d, Tsize, k) in [(2,1,3),(2,2,3),(2,3,3),(3,1,4),(3,2,4)]:
    states = [(a,t) for a in range(d) for t in range(Tsize)]
    M = len(states)
    def F(x, y): return 1.0 if x[0] != y[0] else 0.0
    # Z_m for m=0..k by enumeration over assignments to first m vertices
    Zs = []
    for m in range(k+1):
        tot = 0.0
        for w in iproduct(states, repeat=m):
            pr = 1.0
            for i in range(m):
                for j in range(i+1, m):
                    pr *= F(w[i], w[j])
            tot += pr
        Zs.append(tot/(M**m) if m > 0 else 1.0)
    ratios = [(Zs[m+1]/Zs[m] if Zs[m] > 0 else float('nan')) for m in range(k)]
    p = min_p(k, 1.0)
    s_c2 = d*(p+1)
    # U_{2,s}: Gram = (d-2)/d if first coords differ, 1-1/d if equal; P(equal)=1/d
    logU2 = logsumexp([math.log(1.0/d) + s_c2*math.log(1-1.0/d),
                       math.log(1-1.0/d) + (s_c2*math.log((d-2)/d) if d > 2 else -math.inf)])
    # U_{2k,kp} = E_{x^r}[(1-|S_x|/d)^s], r=2k, s=kp, S_x=set of first coords in x^r
    r, s_g = 2*k, k*p
    tot = 0.0
    for xs in iproduct(range(d), repeat=r):
        tset = len(set(xs))
        tot += (1 - tset/d)**s_g
    Ug = tot/(d**r)
    print(f"d={d} T={Tsize} k={k} |X|={M} p={p} (6k) Rowmean={1-1/d:.4f} (=1-1/d)")
    print(f"  Z_m m=0..{k}: {[round(z,6) for z in Zs]}")
    print(f"  ratios m->m+1: {[round(x,6) if x==x else 'nan' for x in ratios]}")
    print(f"  logU2_C2={logU2:.3f} <= (p+1)log2={(p+1)*math.log(2):.3f} : {logU2 <= (p+1)*math.log(2)}")
    print(f"  U_{{2k,kp}}={Ug:.6g} <= 1 <= 2^(kp)=2^{k*p} : {Ug <= 1.0}")
    if k == d+1:
        print(f"  *** m=d={d}: ratio = {ratios[d]}  => -log(ratio)/m = inf > any C. M'' REFUTED (literal, any T) ***")
print()
print("General quotient: k=d+1, any T>=1: Z_[d] = d!/d^d > 0, Z_[d+1]=0 (pigeonhole on coord 1).")
for d in (2,3,4,8,16,64):
    Zd = math.exp(math.lgamma(d+1)-d*math.log(d))
    print(f" d={d:2d} k={d+1:2d} Z_[d]=d!/d^d={Zd:.6g}  Z_[d+1]=0  ratio at m=d: 0")
print()
print("Boundary d>=k (quotient, T=1): Lambda_m = -log prod_{t<m}(1-t/d); ratio_m = 1-m/d.")
for (d, k) in [(8,8),(16,16),(64,64),(16,8),(64,16)]:
    lam = -sum(math.log(1-t/d) for t in range(k))
    maxloss = max(-math.log(1-m/d)/m for m in range(1,k))
    print(f" d={d} k={k} Lambda_k={lam:.4f} k^2/d={k*k/d:.4f} Lambda/(k^2/d)={lam/(k*k/d):.4f}"
          f"  max_m (-log ratio_m)/m = {maxloss:.4f}  (<=~2log2={2*math.log(2):.3f} by -log(1-u)<=2u for u<=1/2, log d<=m for m>=d/2)")
print()

print("="*100)
print("SECTION 2: Spike (left) and tensor two-value: analytic per-insertion losses")
print("Spike: F_ij(x,y)=f_i(x), f=Bv at x0 (prob alpha=1/M), else c=1-1/d. L=log Bv=1 (Bv=e).")
print(" Tests need logM >= kp (G2k) and >= d(p+1) (C2); take logM = kp*k? use logM=kp (PIVOT 5.1: kpL).")
print(" Z_m factor = exp(deg*L-logM) + (1-1/M)c^deg, deg=0..m-1; ratio_m = factor_deg=m.")
for (k, d) in [(16,2),(64,2),(64,8),(64,64),(128,128)]:
    L = 1.0; Bv = math.e
    p = min_p(k, Bv)
    logM = k*p*L
    alpha = math.exp(-logM)
    c = 1-1.0/d
    # test logs: E f^s
    def logEf(s):
        t1 = math.log(alpha) + s*L if alpha > 0 else -math.inf
        t2 = math.log1p(-alpha) + s*math.log(c)
        return logsumexp([t1,t2])
    logUC2 = 2*logEf(d*(p+1)); bC2 = (p+1)*math.log(2)
    logUG = 2*k*logEf(k*p); bG = k*p*math.log(2)
    losses = []
    for m in range(1, k):
        # log ratio_m = log( exp(m*L-logM) + (1-alpha) c^m )
        val = logsumexp([m*L-logM, math.log1p(-alpha)+m*math.log(c)])
        losses.append(-val/m)
    print(f" spike k={k} d={d} p={p} logM={logM:.0f} C2pass={logUC2<=bC2} (logU={logUC2:.2f}<={bC2:.2f})"
          f" G2kpass={logUG<=bG} (logU={logUG:.2f}<={bG:.2f}) max (-logR_m)/m = {max(losses):.5f} (~1/d={1/d:.5f})")
print()
print("Tensor: F_ij(x,y)=prod_t r(x_t), R=floor(k/2d), D=Rd, r in {1,1-1/D}.")
print(" ratio_m = [(1+(1-1/D)^m)/2]^R ; -log ratio_m = R*m/(2d) + O(R*m^2/D^2) (max near m=1, second order).")
for (k, d) in [(128,2),(64,8),(128,16),(64,64)]:
    Rr = max(1, k//(2*d)); Dd = Rr*d
    losses = []
    for m in range(1, k):
        qq = (1-1.0/Dd)**m
        losses.append(-Rr*math.log((1+qq)/2.0)/m)
    print(f" tensor k={k} d={d} R={Rr} D={Dd} max (-logR_m)/m = {max(losses):.6f}  (bound 1/(2d)={1/(2*d):.6f})")
print()

print("="*100)
print("SECTION 3: N2 concentrate-then-kill (internal 2-block reward; cross chunks cover Y)")
print("Internal (i,i' in A): F=theta if x,x' in S (prob alpha each coord) else 1.")
print("Cross (i,j0): F=0 if x in S and y in E_i (|E_i|/|Y|=q=1/m, disjoint); =1/(1-q) if x in S, y notin E_i; =1 else.")
print("Row_cross=1. H_t=(1-t/m)_+ * (1-1/m)^{-t}, t=#bad. ratio = sum_t mu_A(t) H_t, mu_A(t) ~ Bin(m,alpha)(t) theta^{C(t,2)}.")
print("Exact U2 (2-type Gram) and UG (binomial sums) for BOTH edge types; p minimal for B=max(theta,1/(1-q),1).")
best_pass = None; best_all = None
results3 = []
for k in (4,6,8):
    m = k-1; q = 1.0/m; v = 1.0/(1-q)
    for dpar in sorted(set([2, k, 2*k])):
        for alpha in (0.5, 0.25, 0.125, 0.0625):
            for theta in (1.05, 1.1, 1.2, 1.5, 2.0, 3.0, 4.0, 8.0):
                Bbound = max(theta, v, 1.0)
                p = min_p(k, Bbound)
                r_, s_g = 2*k, k*p
                s_c2 = dpar*(p+1)
                # internal tests
                Gss = alpha*theta*theta + (1-alpha); Gsn = alpha*theta + (1-alpha); Gnn = 1.0
                logU2i = logU2_2type(alpha, Gss, Gsn, Gnn, s_c2)
                terms = []
                for u in range(r_+1):
                    lu = log_binom_pmf(r_, alpha, u)
                    for vv in range(s_g+1):
                        terms.append(lu + log_binom_pmf(s_g, alpha, vv) + u*vv*math.log(theta))
                logUGi = logsumexp(terms)
                # cross tests: bad row type prob alpha; Gram_bb=(1-q)v^2 etc.
                logU2c = logU2_2type(alpha, (1-q)*v*v, (1-q)*v, 1.0, s_c2)
                terms = []
                for u in range(r_+1):
                    base = (1-q)*(v**u) + (q if u == 0 else 0.0)
                    terms.append(log_binom_pmf(r_, alpha, u) + (s_g*math.log(base) if base > 0 else -math.inf))
                logUGc = logsumexp(terms)
                pass_all = (logU2i <= (p+1)*math.log(2)) and (logUGi <= k*p*math.log(2)) \
                           and (logU2c <= (p+1)*math.log(2)) and (logUGc <= k*p*math.log(2))
                # ratio
                lw = [log_binom_pmf(m, alpha, t) + (t*(t-1)//2)*math.log(theta) for t in range(m+1)]
                lz = logsumexp(lw)
                ratio = 0.0
                for t in range(m+1):
                    Ht = max(0.0, 1-t*q) * (v**t)
                    ratio += math.exp(lw[t]-lz)*Ht
                loss = (-math.log(ratio)/m) if ratio > 0 else math.inf
                rec = (loss, pass_all, k, dpar, alpha, theta, p, ratio,
                       logUGi - k*p*math.log(2), logUGc - k*p*math.log(2))
                results3.append(rec)
                if best_all is None or loss > best_all[0]: best_all = rec
                if pass_all and (best_pass is None or loss > best_pass[0]): best_pass = rec
print(f"grid combos: {len(results3)}")
for name, rec in (("best PASSING all tests", best_pass), ("best overall (ignoring tests)", best_all)):
    if rec is None:
        print(f" {name}: NONE in grid"); continue
    loss, ps, k, dpar, alpha, theta, p, ratio, exGi, exGc = rec
    print(f" {name}: loss={loss:.5f} k={k} d={dpar} alpha={alpha} theta={theta} p={p} ratio={ratio:.6g}"
          f" excess logUG int={exGi:.2f} cross={exGc:.2f} (<=0 passes)")
npass = sum(1 for rec in results3 if rec[1])
print(f" passing combos: {npass}/{len(results3)}"
      + (f"; max loss among passing = {best_pass[0]:.5f} (M'' needs loss <= C absolute)" if best_pass else "; NO passing combos in grid"))
# show near-boundary: largest theta passing at each k,d,alpha=1/8
for k in (6,8):
    for dpar in (2,k):
        cand = [rec for rec in results3 if rec[1] and rec[2]==k and rec[3]==dpar]
        if cand:
            bb = max(cand, key=lambda z: z[0])
            print(f"  k={k} d={dpar}: max passing loss {bb[0]:.5f} at alpha={bb[4]} theta={bb[5]} ratio={bb[7]:.4g}")
        else:
            print(f"  k={k} d={dpar}: no passing combos in grid")
print()

print("="*100)
print("SECTION 4: N3 hierarchical two-coordinate concentrate-then-kill")
print("X = X^(1) x X^(2); internal F = F1*F2 (2-block rewards theta1,theta2, alphas).")
print("Cross bad iff BOTH coords in spike sets (prob alpha1*alpha2); chunks q=1/m as N2.")
print("Internal logU additive over coords (product kernel); cross as N2 with alpha12.")
best_pass = None; best_all = None; n3 = 0; npass3 = 0
for k in (5,6,7):
    m = k-1; q = 1.0/m; v = 1.0/(1-q)
    for dpar in sorted(set([k, 2*k])):
        for (a1, t1, a2, t2) in [(0.25,2,0.25,2),(0.125,3,0.125,3),(0.25,4,0.125,2),
                                (0.5,1.5,0.5,1.5),(0.125,4,0.25,3),(0.0625,8,0.25,2)]:
            n3 += 1
            Bbound = max(t1, t2, v, 1.0); p = min_p(k, Bbound)
            r_, s_g = 2*k, k*p; s_c2 = dpar*(p+1)
            def logU2_int(a_, th_):
                return logU2_2type(a_, a_*th_*th_+(1-a_), a_*th_+(1-a_), 1.0, s_c2)
            logU2i = logU2_int(a1,t1) + logU2_int(a2,t2)  # U2 of product = product of U2 (Gram factorizes)
            def logUG_int(a_, th_):
                terms = []
                for u in range(r_+1):
                    lu = log_binom_pmf(r_, a_, u)
                    for vv in range(s_g+1):
                        terms.append(lu + log_binom_pmf(s_g, a_, vv) + u*vv*math.log(th_))
                return logsumexp(terms)
            logUGi = logUG_int(a1,t1) + logUG_int(a2,t2)
            a12 = a1*a2
            logU2c = logU2_2type(a12, (1-q)*v*v, (1-q)*v, 1.0, s_c2)
            terms = []
            for u in range(r_+1):
                base = (1-q)*(v**u) + (q if u == 0 else 0.0)
                terms.append(log_binom_pmf(r_, a12, u) + (s_g*math.log(base) if base > 0 else -math.inf))
            logUGc = logsumexp(terms)
            pass_all = (logU2i <= (p+1)*math.log(2)) and (logUGi <= k*p*math.log(2)) \
                       and (logU2c <= (p+1)*math.log(2)) and (logUGc <= k*p*math.log(2))
            if pass_all: npass3 += 1
            # ratio by enumeration over 4 types per vertex
            types = [(0,0),(0,1),(1,0),(1,1)]
            probs = [(1-a1)*(1-a2), (1-a1)*a2, a1*(1-a2), a1*a2]
            num = 0.0; den = 0.0
            for w in iproduct(range(4), repeat=m):
                t1c = sum(1 for idx in w if types[idx][0]); t2c = sum(1 for idx in w if types[idx][1])
                t12 = sum(1 for idx in w if types[idx] == (1,1))
                wt = 1.0
                for idx in w: wt *= probs[idx]
                wt *= (t1**((t1c*(t1c-1))//2)) * (t2**((t2c*(t2c-1))//2))
                Ht = max(0.0, 1-t12*q) * (v**t12)
                den += wt; num += wt*Ht
            ratio = num/den if den > 0 else float('nan')
            loss = (-math.log(ratio)/m) if ratio > 0 else math.inf
            rec = (loss, pass_all, k, dpar, (a1,t1,a2,t2), p, ratio)
            if best_all is None or loss > best_all[0]: best_all = rec
            if pass_all and (best_pass is None or loss > best_pass[0]): best_pass = rec
print(f"combos {n3}, passing {npass3}")
for nm, rec in (("best passing", best_pass), ("best overall", best_all)):
    if rec: print(f" {nm}: loss={rec[0]:.5f} k={rec[2]} d={rec[3]} params={rec[4]} p={rec[5]} ratio={rec[6]:.6g}")
    else: print(f" {nm}: none")
print()

print("="*100)
print("SECTION 5: N4 Potts internal (theta on equality) + cross bad only at x0=0, chunks q=1/m")
k = 6; m = k-1; q = 1.0/m; v = 1.0/(1-q)
def compositions(total, parts):
    if parts == 1:
        yield (total,); return
    for first in range(total+1):
        for rest in compositions(total-first, parts-1):
            yield (first,) + rest
for Msize in (4,6,8):
    for theta in (1.5, 2.0, 4.0):
        Bbound = max(theta, v, 1.0); p = min_p(k, Bbound)
        r_, s_g = 2*k, k*p
        # ratio by enumeration
        num = 0.0; den = 0.0
        for w in iproduct(range(Msize), repeat=m):
            eq = sum(1 for i in range(m) for j in range(i+1,m) if w[i]==w[j])
            wt = theta**eq
            t0 = sum(1 for x in w if x == 0)
            Ht = max(0.0, 1-t0*q)*(v**t0)
            den += wt; num += wt*Ht
        ratio = num/den
        loss = -math.log(ratio)/m
        # internal UG via compositions of r_ into Msize bins
        terms = []
        logMfact = math.lgamma(r_+1)
        for comp in compositions(r_, Msize):
            lp = logMfact - sum(math.lgamma(c+1) for c in comp) - r_*math.log(Msize)
            h = sum(theta**c for c in comp)/Msize
            terms.append(lp + s_g*math.log(h))
        logUGi = logsumexp(terms)
        exG = logUGi - k*p*math.log(2)
        print(f" M={Msize} theta={theta} p={p} ratio={ratio:.6g} loss={loss:.5f}  logUGint excess={exG:.2f} (<=0 passes G2k)")
print(" (cross-edge tests for N4 are N2 formulas with alpha=1/M, q=1/m; internal U2 via Gram diag/off in text.)")
print()

print("="*100)
print("SECTION 6: Gram-diagonal LHS = sigma1(J_jk)^2 * E_x[Gram_ij(x,x) Gram_ik(x,x)]  (analytic per family)")
print(" Compare candidates C/k^2 (R4), C/d^2, C(1/d^2+1/k). Same-kernel triples.")
def show(name, lhs, k, d):
    print(f" {name:28s} LHS={lhs:.6g}  1/k^2={1/k**2:.3g} 1/d^2={1/d**2:.3g} 1/d^2+1/k={1/d**2+1/k:.3g}")
# spike: sigma1^2 = Var(f) ~ c^2*(1-c)^2? f: alpha=B^{-logM} negligible; take M huge: Var(f)->(1-c)^2 *? E f^2->c^2, (Ef)^2->c^2 => Var->0??")
# NOTE: spike f takes value c=1-1/d w.p.~1 and B w.p. alpha tiny: Var = alpha*B^2 + (1-alpha)c^2 - (alpha*B+(1-alpha)c)^2.
# With logM=kpL, alpha*B^2 = exp(2L-logM) negligible; Var ~ alpha(B-c)^2 + (1-alpha)*0 ... -> approx alpha*B^2 tiny.
# But sigma1(J) for J(x,y)=f(x)-1: operator norm^2 = Var(f) (since Jv=(f-1)Ev, ||Jv||^2/||v||^2 = Var(f) * (Ev)^2/||v||^2 <= Var(f)).
# Hmm earlier text claimed sigma1^2~1/d^2: that used E(f-1)^2 = alpha(B-1)^2+(1-alpha)(1/d)^2 ~ 1/d^2. Var(f)=E(f-Ef)^2 differs: Ef~c, so (f-Ef) at non-spike ~0.
# sigma1 uses J=F-1 (not centred in x): Jv=(f-1)Ev: norm = ||f-1||_2 *|Ev|/||v|| <= ||f-1||_2, equality for v=const: sigma1^2=E(f-1)^2 ~1/d^2. Correct as in R4 (J=F-1 uncentred operator).
for (k,d) in [(128,2),(64,8)]:
    sig2 = (1.0/d**2)  # alpha(B-1)^2 negligible at logM=kp
    EGG = 1.0  # E f^4 ~ c^4 ~ O(1); use 1 for scale
    show(f"spike k={k} d={d} (Ef^4~1)", sig2*EGG, k, d)
for (k,d) in [(128,2),(64,64)]:
    sig2 = (1.0/d)**2; EGG = (1-1.0/d)**2
    show(f"quotient k={k} d={d}", sig2*EGG, k, d)
for (k,d) in [(128,128),(128,16)]:
    qq = math.log(2)/(2*k)  # maximal q allowed by G2k approx (2k-1)q<=log2
    sig2 = qq/(1-qq); EGG = 1.0/(1-qq)**2
    show(f"partition q~log2/2k k={k} d={d}", sig2*EGG, k, d)
for (k,d) in [(128,2),(64,64)]:
    Rr = max(1,k//(2*d)); Dd = Rr*d
    # Var-like E(f-1)^2 for f=prod r_t: E f^2 -2Ef+1
    Ef = ((1+(1-1.0/Dd))/2.0)**Rr; Ef2 = ((1+(1-1.0/Dd)**2)/2.0)**Rr
    sig2 = max(Ef2-2*Ef+1, 0.0); Ef4 = ((1+(1-1.0/Dd)**4)/2.0)**Rr
    show(f"tensor k={k} d={d}", sig2*Ef4, k, d)
for (k,d,Msize) in [(64,16,60)]:
    b = Msize/(Msize-1.0); sig2 = (b/Msize)**2; EGG = (b*b*(1-1.0/Msize))**2
    show(f"scaled collision M={Msize}", sig2*EGG, k, d)
print(" random-sign/B0: sigma1^2 ~ 4*Var(entry)/M -> 0 as M->infty (tests force logM >> kp log B); LHS->0. Analytic, Sec.2 R4.")
print()
print("Variance sums under joint (W,Y): Var(C_i) per i:")
print(" quotient d=2: Var=(1/d)(1-1/d)=0.25 ; sum/m=0.25 vs candidate 1/d^2=0.25 (equal at d=2)")
for d in (2,4,16,64):
    print(f" quotient d={d}: Var_i={(1/d)*(1-1/d):.5f}  1/d^2={1/d**2:.5f}  ratio Var/(1/d^2)={d-1}")
print(" random-sign eps=1/2: Var_i=eps^2=0.25 for all d (candidate 1/d^2 -> 0: FALSE)")
print(" B/0 Bval=4: Var_i~Bval-1=3 (candidate FALSE); yet ratio->1 as M->infty (R4 Sec.2).")
print(" quotient at m=d: sum Var = d*(1/d)(1-1/d)=1-1/d = O(1) yet ratio=0: marginal Var cannot detect loss.")
print()
print("done")
