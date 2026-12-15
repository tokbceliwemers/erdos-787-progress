"""Exp B2 (heuristic candidate scaling): R = Bernoulli(q) backbone over [0,N),
T = N-1 endpoint removed from R. Candidate p_b = (1-b)*Unif(R) + b*delta_T.
Scan b grid, compute E, D=P2/E, psi_min over R+T via FFT convolutions (float).
Question: does E-optimal b stay >>1/|R| (i.e. b ~ N^{-1/3}) with D(p_b) >> D(p_0)?
"""
import json
import numpy as np

def conv(a,b):
    n=1; need=len(a)+len(b)-1
    while n<need: n*=2
    return np.fft.irfft(np.fft.rfft(a,n)*np.fft.rfft(b,n),n)[:need]

def eval_b(N,Rset,T,b):
    pts=np.array(sorted(Rset)); m=len(pts)
    idx=pts  # lo=0
    p=np.zeros(N); p[idx]=(1-b)/m; p[T]+=b
    q=conv(p,p); E=float(np.dot(q,q)); P2=float(np.dot(p,p))
    trip=conv(q,p[::-1])[N-1:N-1+N]
    psi_pts=trip[np.append(idx,T)]/E
    return E,P2,P2/E,float(psi_pts.min()),float(psi_pts[-1])

out=[]
for N,q in [(4096,0.08),(16384,0.05),(65536,0.03)]:
    rng=np.random.default_rng(7)
    Rset=[x for x in range(N) if rng.random()<q]
    T=N-1
    if T in Rset: Rset.remove(T)
    bs=np.concatenate([[0.0], np.logspace(-4, -0.3, 25)])
    rows=[]
    for b in bs:
        E,P2,D,cmin,psiT=eval_b(N,Rset,T,float(b))
        rows.append({"b":float(b),"E":E,"D_cand":D,"psi_min":cmin,"psi_T":psiT,"EN":E*N})
    best=min(rows,key=lambda r:r["E"])
    r0=rows[0]
    rec={"N":N,"q":q,"m_R":len(Rset),"b0_row":r0,"best_row":best,
         "N_pow_-1_3":N**(-1/3)}
    out.append(rec); print(json.dumps(rec,indent=1),flush=True)
with open("results/candidate_scaling.json","w") as f: json.dump(out,f,indent=2)
print("DONE")
