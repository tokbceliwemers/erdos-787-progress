"""Round4 R4-B numerics for averaged pinned Lemma M.
Stdlib + numpy. Deterministic seeds. All outputs in results/run_log.txt.

Sections:
 1 Analytic moment table (random-sign, B/0): EF^{2k}, tau^2 vs claimed 2^{1/k}-1.
 2 Random-sign matrix M=128: exact Row/Gram(U_{2,s})/EF^{2k}; MC U_{2k,kp} (p=2 scaled);
   MC of E_sigma U formula prod phi(m_c) for p=2 and for (k=2,p=18) regime.
 3 Tensor two-value family: exact ||d_0||_2^2, Row, log U_{2,s}, log U_{2k,kp}, Lambda.
 4 Small full-system enumerations: marginals, Var_joint, EF^{2k} under mu_A, ratios.
   (a) tensor R=3,D=6,k=5 ; (b) random-sign M=6,k=3,eps=0.9 ;
   (c) B/0 Bval=4,M=8,k=3 ; (d) two-value R=1,d=4,k=2 base case.
"""
import math, random
from math import log, exp, sqrt
from itertools import product as iproduct

rng = random.Random(20261215)

def phi_mc(M, r, s, eps, N, seed):
    rr = random.Random(seed)
    tot = 0.0; tot2 = 0.0
    for _ in range(N):
        xs = [rr.randrange(M) for _ in range(r)]
        ys = [rr.randrange(M) for _ in range(s)]
        from collections import Counter
        cx = Counter(xs); cy = Counter(ys)
        lam = 0.0
        for xv, mx in cx.items():
            for yv, my in cy.items():
                m = mx * my
                if m > 1:
                    ph = ((1+eps)**m + (1-eps)**m) / 2.0
                    lam += log(ph)
        v = exp(lam) if lam < 600 else float('inf')
        tot += v; tot2 += v*v
    mean = tot / N
    var = max(tot2 / N - mean*mean, 0.0)
    return mean, sqrt(var / N)

print("=== 1. Analytic moments: claimed EF^{2k}<=2, tau^2<=2^{1/k}-1 ===")
print("random-sign F=1+-eps: EF^{2k}=((1+eps)^{2k}+(1-eps)^{2k})/2, tau^2=eps^2")
for eps in (0.5, 0.9):
    for k in (2, 4, 8, 16, 32):
        ef = ((1+eps)**(2*k) + (1-eps)**(2*k)) / 2.0
        print(f" eps={eps} k={k:2d} EF^(2k)={ef:.4g}  tau2={eps*eps:.2f}  claim_tau2<={2**(1.0/k)-1:.4f}")
print("B/0 pattern F=Bval w.p.1/Bval else 0: EF^{2k}=Bval^{2k-1}, EF^2=Bval, tau^2=Bval-1 (approx, mean=1)")
for Bv in (4, 16):
    for k in (2, 4, 8):
        print(f" Bval={Bv} k={k} EF^(2k)={Bv**(2*k-1):.4g} tau2~{Bv-1}")
print()

print("=== 2. Random-sign matrix, M=128, seed=7 (scaled p=2 illustration; analytic M->inf in note) ===")
import numpy as np
M = 128; eps = 0.9
nrng = np.random.default_rng(7)
sigma = nrng.choice([-1.0, 1.0], size=(M, M))
F = 1.0 + eps * sigma
rowmean = F.mean(axis=1)
print(f" min rowmean={rowmean.min():.4f} max={rowmean.max():.4f} (Row_d needs >=1-1/d; d=2:0.5, d=4:0.75)")
frac_plus = float((sigma > 0).mean())
for k in (2, 3, 4):
    ef_direct = float((F**(2*k)).mean())
    ef_formula = frac_plus * (1+eps)**(2*k) + (1-frac_plus) * (1-eps)**(2*k)
    print(f" k={k} EF^(2k) direct={ef_direct:.4g} formula={ef_formula:.4g} frac_plus={frac_plus:.4f} claim<=2 fails={ef_direct>2}")
tau2_direct = float(((F-1)**2).mean())
print(f" tau^2 direct={tau2_direct:.4f} (eps^2={eps*eps}) vs 2^(1/k)-1: k=2:{2**0.5-1:.3f} k=8:{2**(1/8)-1:.3f}")
# Gram exact U_{2,s}
Gram = F @ F.T / M
for s in (3, 6, 12):
    u2s = float((Gram**s).mean())
    print(f" U_{{2,{s}}}={u2s:.4g}  (C2_scaled_p2 bound 2^(p+1)=8 for s=d(p+1),d=2,p=2 -> s=6)")
# MC U_{2k,kp} for k=2,p=2 (r=4,s=4): sample x^r, h=E_y prod_a F[x_a,y]
def mc_U(Fmat, k, p, N, seed):
    rr = random.Random(seed); Mm = Fmat.shape[0]; r = 2*k; s = k*p
    tot = 0.0; tot2 = 0.0
    rows = Fmat.tolist()
    for _ in range(N):
        xs = [rr.randrange(Mm) for _ in range(r)]
        h = 0.0
        for y in range(Mm):
            pr = 1.0
            for a in xs:
                pr *= rows[a][y]
            h += pr
        h /= Mm
        v = h**s
        tot += v; tot2 += v*v
    mean = tot/N; var = max(tot2/N-mean*mean, 0.0)
    return mean, sqrt(var/N)
mu_, se_ = mc_U(F, 2, 2, 6000, 11)
print(f" MC U_{{4,4}} (k=2,p=2) = {mu_:.3f} +- {se_:.3f}  bound 2^(kp)=16")
# E_sigma U via prod phi(m_c)
for (k, p, MM, N) in [(2, 2, 128, 20000), (2, 18, 128, 20000)]:
    r, s = 2*k, k*p
    mean, se = phi_mc(MM, r, s, eps, N, 13)
    print(f" E_sigma U_{{2k,kp}} k={k} p={p} r={r} s={s} M={MM}: MC={mean:.4g} +- {se:.3g}  bound 2^(kp)={2.0**(k*p):.4g}")
print(" note: for (k=2,p=18) C2 needs logM >~ s*log(1+eps^2), s=d(p+1); M=128 fails C2 there.")
print(" analytic formula E_sigma U_{2,s} ~ (1/M)(1+eps^2)^s + 1 (x=x' term):")
for (p, d) in [(18, 2), (18, 8)]:
    s = d*(p+1)
    need = s*log(1+eps*eps)-(p+1)*log(2)
    print(f"  p={p} d={d} s={s} required logM>{need:.1f} (M>e^{need:.0f}); at that M approx<=bound 2^(p+1)={2.0**(p+1):.4g}")
for MM in (10**9, 10**12):
    mean, se = phi_mc(MM, 4, 36, eps, 20000, 17)
    print(f" E_sigma U k=2 p=18 M={MM}: MC={mean:.4f} +- {se:.4f} bound={2.0**36:.4g}")
    s_ = 38
    val = (1.0/MM) * (1+eps*eps)**s_ + 1.0
    print(f"   approx E_sigma U_{{2,38}} (d=2,p=18) = {val:.4g} vs bound {2.0**19:.4g}")
print(" rare-event warning: at M=1e6 the x-pair-collision term alone contributes")
print("  approx (C(4,2)/M)*(1+eps^2)^36 =", 6/1e6*(1+eps*eps)**36, "to E_sigma U (still <<2^36);")
print("  plain MC with N=20000 misses it (prob ~6e-6/sample). Dominated convergence as M->inf (fixed k,p) in note.")
print()

print("=== 3. Tensor two-value family: F_ij(x,y)=prod_t r_t(x_t), r_t in {1,1-1/D}, X_i={0,1}^R ===")
print(" exact: Row min=(1-1/D)^R ; E_x F^s = [ (1+(1-1/D)^s)/2 ]^R ;")
print(" d_0 for A=[k]: ||d_0||_2^2 = prod_t  E[r^{2m}]/E[r^m]^2, m=k-1 ;")
print(" ratio_t = 2(1+q^2)/(1+q)^2, q=(1-1/D)^m.  logZ_[k]=R*sum_{deg=0}^{k-1} log((1+(1-1/D)^deg)/2)")
for (k, d) in [(16,2),(32,2),(64,2),(128,2),(64,8),(128,8),(64,16),(128,16),(64,64),(128,128)]:
    R = max(1, k // (2*d))
    D = R * d
    m = k - 1
    q = exp(m * log(1 - 1.0/D)) if D > 1 else 0.0
    ratio_t = 2*(1+q*q)/(1+q)**2
    log_d2 = R * log(ratio_t)
    rowmin = exp(R * log(1 - 1.0/D))
    # Lambda exact
    lz = 0.0
    for deg in range(k):
        qq = exp(deg * log(1 - 1.0/D)) if deg > 0 else 1.0
        lz += log((1+qq)/2.0)
    lz *= R
    # C2/G2k logs with p=6k (B=1)
    p = 6*k
    def logE(s):
        return R * log((1 + exp(s*log(1-1.0/D)))/2.0) if s*log(1-1.0/D) > -700 else R*log(0.5)
    logU_C2 = 2*logE(d*(p+1)); bound_C2 = (p+1)*log(2)
    logU_G = 2*k*logE(k*p); bound_G = k*p*log(2)
    print(f" k={k:3d} d={d:3d} R={R:3d} D={D:3d} ||d0||^2={exp(log_d2):.4g} log||d0||^2={log_d2:.3f} "
          f"Rowmin={rowmin:.4f}>=1-1/d={1-1/d:.4f}:{rowmin>=1-1/d} "
          f"Lambda={-lz:.3f} k^2/d={k*k/d:.1f} logUC2={logU_C2:.1f}<={bound_C2:.1f}:{logU_C2<=bound_C2} "
          f"logUG={logU_G:.1f}<={bound_G:.1f}:{logU_G<=bound_G}")
print()

print("=== 4a. Enumeration tensor R=3,D=6,k=5 (X_i={0,1}^3, |X|=8) ===")
R_, D_, kk = 3, 6, 5
states = list(iproduct([0,1], repeat=R_))
def r_of(x):  # x in {0,1}^R ; r_t = 1 if bit=1 else 1-1/D
    v = 1.0
    for b in x:
        v *= (1.0 if b == 1 else 1 - 1.0/D_)
    return v
rvals = {x: r_of(x) for x in states}
# pairProd over A: prod_{i<j} F(w_i,w_j), F(x,y)=r(x)
def Z_of(A):
    tot = 0.0; cnt = 0
    for w in iproduct(states, repeat=len(A)):
        pr = 1.0
        for ii in range(len(A)):
            for jj in range(ii+1, len(A)):
                pr *= rvals[w[ii]]
        tot += pr; cnt += 1
    return tot/cnt
ZA = Z_of(list(range(kk)))
m_ = kk - 1
# marginal d_0(x) prop to r(x)^{m} * (prod over other coords)
mean_rm = sum(rvals[x]**m_ for x in states)/len(states)
mean_r2m = sum(rvals[x]**(2*m_) for x in states)/len(states)
d2_formula = mean_r2m / mean_rm**2
# per-coordinate formula: [E_t r^{2m}/E_t r^m^2]^R
qt = (1-1.0/D_)**m_
ratio_t = 2*(1+qt*qt)/(1+qt)**2
print(f" Z_[5]={ZA:.6f} logZ={log(ZA):.4f} ||d0||^2 direct(E r^2m/E r^m ^2)={d2_formula:.6f} per-coord formula={ratio_t**R_:.6f}")
print(f" Row min over x of prod_t r_t = {(1-1.0/D_)**R_:.4f} (d=2 needs >=0.5)")

print()
print("=== 4b. Enumeration random-sign independent edges, M=12,k=3,eps=0.9, seed=3 (small-M illustration; tests need M large) ===")
rr = random.Random(3)
Mm = 12; eps2 = 0.9; kk = 3
Fedge = {}
for i in range(kk):
    for j in range(i+1, kk):
        Fedge[(i,j)] = [[1+eps2*(1 if rr.random()<0.5 else -1) for _ in range(Mm)] for _ in range(Mm)]
def pairprod(w, A):
    pr = 1.0
    for ii in A:
        for jj in A:
            if ii < jj:
                pr *= Fedge[(ii,jj)][w[ii]][w[jj]]
    return pr
def enum_Z(A):
    idx = list(A); tot=0.0; cnt=0
    for wv in iproduct(range(Mm), repeat=kk):
        w = list(wv); tot += pairprod(w, idx); cnt+=1
    return tot/cnt
Zfull = enum_Z(range(kk)); ZA2 = enum_Z([0,1])
print(f" Z_[3]={Zfull:.4f} Z_[2]={ZA2:.4f} ratio Z3/Z2={Zfull/ZA2:.4f}")
# marginals of mu_[3]
for i in range(kk):
    marg = [0.0]*Mm; tot=0.0
    for wv in iproduct(range(Mm), repeat=kk):
        pr = pairprod(list(wv), list(range(kk)))
        marg[wv[i]] += pr; tot += pr
    d = [Mm*x/tot for x in marg]  # density wrt uniform: sum d /M =1 -> E_unif d=1
    norm2 = sum(x*x for x in d)/Mm
    print(f" i={i} ||d_i||_2^2={norm2:.4f} ||d_i-1||_2^2={sum((x-1)**2 for x in d)/Mm:.4f} d={['%.3f'%x for x in d]}")
# joint Var and EF^{2k} for C_i=F_{i,2}(W_i,Y), W~mu_[2]
num_var=0.0; num_ef=0.0; num_e=0.0; totw=0.0
for wv in iproduct(range(Mm), repeat=3):
    w=list(wv); pw = pairprod(w,[0,1])
    # mu_[2] weight: pw / (Mm^2 * Z_[2]) summed over w2 uniform: use enumeration over w0,w1,y
    pass
# direct joint enumeration over (w0,w1,y) with weight pairprod_[2]/Z_[2]
s_e=0.0; s_e2=0.0; s_ef=0.0; s_pr=0.0; cnt=0
for w0 in range(Mm):
    for w1 in range(Mm):
        for y in range(Mm):
            wt = Fedge[(0,1)][w0][w1] / ZA2  # density factor; uniform over (w0,w1,y) then weight
            c0 = Fedge[(0,2)][w0][y]; c1 = Fedge[(1,2)][w1][y]
            s_e += wt*(c0+c1)/2; s_e2 += wt*((c0-1)**2+(c1-1)**2)/2
            s_ef += wt*(c0**6+c1**6)/2; s_pr += wt*c0*c1; cnt+=1
s_e/=cnt; s_e2/=cnt; s_ef/=cnt; s_pr/=cnt
# note wt already includes 1/Z; uniform average over cnt gives E_{mu_A x unif}
print(f" insertion 2->3: E C_i={s_e:.4f} E(C_i-1)^2={s_e2:.4f} E C_i^6={s_ef:.4f} E prod C_i={s_pr:.4f} (=ratio)")
print(f"  analytic random-sign: E(C-1)^2=eps^2={eps2*eps2}, E C^6=((1+eps)^6+(1-eps)^6)/2={((1+eps2)**6+(1-eps2)**6)/2:.3f}")

print()
print("=== 4c. Enumeration B/0 independent edges, Bval=4,M=32,k=3,seed=5 (small-M illustration; tests need M large) ===")
rr = random.Random(5); Mm=32; Bv=4; kk=3
Fedge={}
for i in range(kk):
    for j in range(i+1,kk):
        Fedge[(i,j)]=[[float(Bv if rr.random()<1.0/Bv else 0.0) for _ in range(Mm)] for _ in range(Mm)]
def pairprod2(w,A):
    pr=1.0
    for ii in A:
        for jj in A:
            if ii<jj: pr*=Fedge[(ii,jj)][w[ii]][w[jj]]
    return pr
def enum_Z2(A):
    tot=0.0; cnt=0
    for wv in iproduct(range(Mm),repeat=kk):
        tot+=pairprod2(list(wv),list(A)); cnt+=1
    return tot/cnt
Zfull=enum_Z2(range(kk)); ZA2=enum_Z2([0,1])
print(f" Z_[3]={Zfull:.4f} Z_[2]={ZA2:.4f} ratio={Zfull/ZA2 if ZA2>0 else float('nan'):.4f}")
for i in range(kk):
    marg=[0.0]*Mm; tot=0.0
    for wv in iproduct(range(Mm),repeat=kk):
        pr=pairprod2(list(wv),list(range(kk))); marg[wv[i]]+=pr; tot+=pr
    if tot==0:
        print(f" i={i} Z=0"); continue
    d=[Mm*x/tot for x in marg]
    print(f" i={i} ||d_i||_2^2={sum(x*x for x in d)/Mm:.4f} d={['%.2f'%x for x in d]}")
s_e2=0.0; s_ef=0.0; s_pr=0.0; cnt=0
if ZA2>0:
    for w0 in range(Mm):
        for w1 in range(Mm):
            for y in range(Mm):
                wt=Fedge[(0,1)][w0][w1]/ZA2
                c0=Fedge[(0,2)][w0][y]; c1=Fedge[(1,2)][w1][y]
                s_e2+=wt*((c0-1)**2+(c1-1)**2)/2; s_ef+=wt*(c0**6+c1**6)/2; s_pr+=wt*c0*c1; cnt+=1
    print(f" E(C-1)^2={s_e2/cnt:.3f} E C^6={s_ef/cnt:.3f} E prod={s_pr/cnt:.4f}  analytic: E(C-1)^2~Bval-1=3, E C^6=Bval^5=1024")

print()
print("=== 4d. Two-value R=1 base case |A|=2: ||d_i-1||_2 = 1/(2dZ) ===")
for d in (2,4,8,16):
    Z_ = 1 - 1.0/(2*d)
    val = 1.0/(2*d*Z_)
    print(f" d={d} ||d_i-1||_2={val:.4f}  sqrt(2/k) at k=d^4 (a=1/4): {sqrt(2.0)/d**2:.4f} ratio={val/(sqrt(2.0)/d**2):.2f}")
print("done")
