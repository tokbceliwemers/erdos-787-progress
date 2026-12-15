"""Track 3 numerics (HEURISTIC, float). 
Exp A: static D* counterexample scaling: interval I_m alone vs I_m + isolated point T=3m.
Exp B: hybrid toy (blocks+backbone) with/without one isolated endpoint point: D_cand jump?
Exp C: scaled-formula table for trim (a) and weighted-net (c) saturation (pure arithmetic).
Optimiser: multi-start SLSQP on E(p)=sum (p*p)^2 over simplex (float, heuristic).
W bracket from candidate p: [1/E(p), c^{-4}/E(p)] with c=min_F psi_p (Phase2 dual, float here).
D_cand = P2(p_cand)/E(p_cand) -- candidate value, NOT certified D*.
"""
import json, math
import numpy as np
from scipy.optimize import minimize

def conv(a, b):
    n = 1
    need = len(a) + len(b) - 1
    while n < need:
        n *= 2
    fa = np.fft.rfft(a, n); fb = np.fft.rfft(b, n)
    return np.fft.irfft(fa * fb, n)[:need]

class Prob:
    def __init__(self, pts):
        self.pts = np.array(sorted(set(int(x) for x in pts)), dtype=int)
        self.n = len(self.pts)
        self.lo = int(self.pts.min()); self.hi = int(self.pts.max())
        self.L = self.hi - self.lo + 1
        self.idx = self.pts - self.lo
    def full(self, p):
        a = np.zeros(self.L); a[self.idx] = p; return a
    def E_grad(self, p):
        a = self.full(p)
        q = conv(a, a)
        E = float(np.dot(q, q))
        c = conv(q, a[::-1])          # triple, t-index mapping in module docstring
        trip = c[self.L-1:self.L-1+self.L]
        grad = 4.0 * trip[self.idx]
        return E, grad, trip[self.idx]
    def psi_min(self, p):
        E, g, trip = self.E_grad(p)
        psi = trip / E
        return float(psi.min()), float(E)

def optimise(pts, starts):
    P = Prob(pts); n = P.n
    best = None
    for si, p0 in enumerate(starts):
        p0 = np.array(p0, dtype=float); p0 = np.clip(p0, 0, None); p0 /= p0.sum()
        def fg(p):
            E, g, _ = P.E_grad(p); return E, g
        res = minimize(fg, p0, jac=True, method="SLSQP",
                       bounds=[(0, None)]*n,
                       constraints=[{"type":"eq","fun":lambda p: p.sum()-1,
                                     "jac":lambda p: np.ones_like(p)}],
                       options={"maxiter":300, "ftol":1e-12})
        E, g, trip = P.E_grad(res.x)
        if best is None or E < best[0]:
            cmin, _ = P.psi_min(res.x)
            best = (E, res.x.copy(), cmin, res.success, res.message)
    E, p, cmin, ok, msg = best
    P2 = float(np.dot(p, p))
    # |F+F| exact (set)
    s = set()
    pl = P.pts.tolist()
    for x in pl:
        for y in pl:
            s.add(x+y)
    Wlo = 1.0/E
    Whi = min(float(len(s)), (cmin**-4)/E if cmin > 0 else float("inf"))
    return {"n": P.n, "E_cand": E, "P2_cand": P2, "D_cand": P2/E,
            "W_lo": Wlo, "W_hi_float": Whi, "Wlo_over_n": Wlo/P.n,
            "Whi_over_n": Whi/P.n, "psi_min_cand": cmin,
            "mass_last_pt": float(p[-1]), "p_max": float(p.max()),
            "opt_success": bool(ok), "sumset_size": len(s)}

def selftest():
    rng = np.random.default_rng(1)
    pts = [0,1,2,5,9]
    P = Prob(pts); p = rng.random(P.n); p/=p.sum()
    E,g,trip = P.E_grad(p)
    # brute
    Eb = 0.0; qb = {}
    for i,x in enumerate(P.pts):
        for j,y in enumerate(P.pts):
            qb[x+y]=qb.get(x+y,0)+p[i]*p[j]
    Eb = sum(v*v for v in qb.values())
    tb = []
    for t in P.pts:
        v=0.0
        for i,x in enumerate(P.pts):
            for j,y in enumerate(P.pts):
                for k,w in enumerate(P.pts):
                    if x+y-w==t: v+=p[i]*p[j]*p[k]
        tb.append(v)
    print("selftest E err", abs(E-Eb), "trip err", np.max(np.abs(trip-np.array(tb))))
    assert abs(E-Eb)<1e-9 and np.max(np.abs(trip-np.array(tb)))<1e-9

def expA():
    out=[]
    for m in [16,32,64,128,256]:
        starts=[np.ones(m)/m]
        r=optimise(list(range(m)), starts)
        r.update({"family":"interval","m":m}); out.append(r); print(r, flush=True)
        # interval + isolated point T=3m : start uniform, and mixture b=m^{-1/3} on point
        b=m**(-1/3)
        p_mix=np.full(m+1,(1-b)/m); p_mix[-1]=b
        starts2=[np.ones(m+1)/(m+1), p_mix]
        r2=optimise(list(range(m))+[3*m], starts2)
        r2.update({"family":"interval+isolated_T3m","m":m,"b_start":b}); out.append(r2); print(r2, flush=True)
    return out

def expB():
    rng=np.random.default_rng(20261215)
    N=1024; q=0.12; ell=170
    R=[x for x in range(N) if rng.random()<q]
    blocks=[]
    for c in (256,768):
        blocks += list(range(c-ell//2, c-ell//2+ell))
    base=sorted(set(blocks+R))
    out=[]
    starts=[np.ones(len(base))/len(base)]
    r=optimise(base, starts); r.update({"family":"hybrid_toy_base"}); out.append(r); print(r,flush=True)
    T=1023
    if T in base:
        T=next(x for x in range(N-1,-1,-1) if x not in base)
    pts2=sorted(set(base+[T]))
    b=0.05
    p_mix=np.full(len(pts2),(1-b)/len(pts2))
    # put b on T (last point after sorting? ensure index)
    idx=pts2.index(T); p_mix[:]= (1-b)/(len(pts2)-1); p_mix[idx]=b
    starts2=[np.ones(len(pts2))/len(pts2), p_mix]
    r2=optimise(pts2, starts2); r2.update({"family":"hybrid_toy_plus_isolated","T":T}); out.append(r2); print(r2,flush=True)
    return out

def expC():
    rows=[]
    for lam in [1e4,1e8,1e16,1e32]:
        A=lam**3; q=lam**-0.5
        h3=math.log(lam)/(4*math.log(3))   # Phase1 h (shrink3)
        h4=math.log(lam)/(4*math.log(4))   # shrink4 analogue q*4^i<=lam^{-1/4}
        # tau_i=A^i reaches qN: i = log(qN)/log A ; log N ~ lam (natural, N=e^lam/2 approx: log(qN)=lam-0.5 log lam)
        logqN = lam - 0.5*math.log(lam)
        i_tau = logqN/math.log(A)
        rows.append({"lambda":lam,"A":A,"q":q,"h_shrink3":h3,"h_shrink4":h4,
                     "i_tau_eq_qN":i_tau,"i_tau_over_h3":i_tau/h3,
                     "log_A_pow_h3_over_lam": h3*math.log(A)/lam,
                     "geom_mean_loss_internal_shrink3": math.exp(math.log(lam)/h3) if h3>0 else None,
                     "geom_mean_loss_internal_shrink4": math.exp(math.log(lam)/h4) if h4>0 else None})
    return rows

if __name__=="__main__":
    selftest()
    res={"expA_interval_plus_point":expA(), "expB_hybrid_toy":expB(), "expC_scaled_formulas":expC()}
    with open("results/numerics.json","w") as f: json.dump(res,f,indent=2)
    print("DONE")
