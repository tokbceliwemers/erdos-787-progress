"""Round5 R5-B corrected counterexample search (sections 3-5 replacement).

N2/N3 with chunk coverage rho=m*q in {0.3,0.9,1.0} (q=rho/m; full cover rho=1
fails cross G2k, see pinned.py Sec.3 grid: 0/288 passing at rho=1).
N4 Potts via set-partition sums for ratio + histogram sums for UG (any M).
Stdlib only. Exact test values (log-space) for both edge types.
Optimised: precomputed log-pmf arrays; fail-fast necessary-term checks.
"""
import math, sys
from itertools import product as iproduct

def logsumexp(vals):
    mx = max(vals)
    if mx == -math.inf: return mx
    return mx + math.log(sum(math.exp(v-mx) for v in vals))

def logpmf_array(n, q):
    if q == 0: return [0.0]+[-math.inf]*n
    if q == 1: return [-math.inf]*n+[0.0]
    lq = math.log(q); l1q = math.log(1-q); ln = math.lgamma(n+1)
    return [ln-math.lgamma(t+1)-math.lgamma(n-t+1)+t*lq+(n-t)*l1q for t in range(n+1)]

def min_p(k, Bbound):
    B = max(1.0, Bbound)
    p = int(math.ceil(3*k*math.log2(4*B) - 1e-12))
    p = max(p, 2)
    return p + (p % 2)

def logU2_2type(alpha, Gss, Gsn, Gnn, s):
    terms = []
    for w, G in ((alpha*alpha, Gss), (2*alpha*(1-alpha), Gsn), ((1-alpha)**2, Gnn)):
        if w == 0: continue
        terms.append(math.log(w) + (s*math.log(G) if G > 0 else -math.inf))
    return logsumexp(terms)

def logUG_block(r_, s_g, alpha, theta, bound):
    """Exact log U; early-exits with a LOWER bound > bound if necessary term exceeds."""
    # necessary term u=r, v=s
    nec = (r_*math.log(alpha) if alpha>0 else -math.inf) + (s_g*math.log(alpha) if alpha>0 else -math.inf) + r_*s_g*math.log(theta) if theta>0 else -math.inf
    # note alpha in (0,1) in grids
    if nec > bound: return nec  # lower bound on logU, already fails
    Lr = logpmf_array(r_, alpha); Ls = logpmf_array(s_g, alpha); lt = math.log(theta)
    terms = []
    for u in range(r_+1):
        lu = Lr[u]; base = u*lt
        for vv in range(s_g+1):
            terms.append(lu + Ls[vv] + base*vv)
    return logsumexp(terms)

def logUG_cross(r_, s_g, alpha, q, v, bound):
    Lr = logpmf_array(r_, alpha)
    terms = []
    for u in range(r_+1):
        base = (1-q)*(v**u) + (q if u == 0 else 0.0)
        if base <= 0: continue
        val = Lr[u] + s_g*math.log(base)
        if val > bound: return val  # single term lower-bounds logU>bound... (terms are summands in exp space; logsumexp >= max term)
        terms.append(val)
    return logsumexp(terms)

print("="*100, flush=True)
print("SEARCH A (N2 corrected): coverage rho=m*q; H_t=(1-tq)_+ v^t, v=1/(1-q)")
print("Full cover rho=1 gives H_m=0 but cross G2k term u=r >> bound unless alpha absurdly small.")
best_pass=None; best_all=None; npass=0; tot=0
for k in (4,6,8):
    m=k-1
    for dpar in sorted(set([2,k])):
        for rho in (0.3,0.9,1.0):
            q=rho/m; v=1.0/(1-q)
            for alpha in (0.5,0.25,0.125):
                Lm = logpmf_array(m, alpha)
                for theta in (1.05,1.2,1.5,2.0):
                    tot+=1
                    p=min_p(k,max(theta,v,1.0)); r_,s_g=2*k,k*p; s_c2=dpar*(p+1)
                    bC=(p+1)*math.log(2); bG=k*p*math.log(2)
                    logU2i=logU2_2type(alpha, alpha*theta*theta+(1-alpha), alpha*theta+(1-alpha), 1.0, s_c2)
                    logUGi=logUG_block(r_,s_g,alpha,theta,bG)
                    logU2c=logU2_2type(alpha,(1-q)*v*v,(1-q)*v,1.0,s_c2)
                    logUGc=logUG_cross(r_,s_g,alpha,q,v,bG)
                    ok=(logU2i<=bC and logUGi<=bG and logU2c<=bC and logUGc<=bG)
                    if ok: npass+=1
                    lw=[Lm[t]+(t*(t-1)//2)*math.log(theta) for t in range(m+1)]
                    lz=logsumexp(lw); ratio=0.0
                    for t in range(m+1):
                        ratio+=math.exp(lw[t]-lz)*(max(0.0,1-t*q)*(v**t))
                    loss=(-math.log(ratio)/m) if ratio>0 else math.inf
                    rec=(loss,ok,k,dpar,rho,alpha,theta,p,ratio,logUGi-bG,logUGc-bG)
                    if best_all is None or loss>best_all[0]: best_all=rec
                    if ok and (best_pass is None or loss>best_pass[0]): best_pass=rec
print(f"combos={tot} passing={npass}", flush=True)
for nm,rec in (("best passing",best_pass),("best overall",best_all)):
    if rec is None: print(nm,": none"); continue
    print(f" {nm}: loss={rec[0]:.5f} k={rec[2]} d={rec[3]} rho={rec[4]} alpha={rec[5]} theta={rec[6]} p={rec[7]} ratio={rec[8]:.6g} exUGint={rec[9]:.2f} exUGcross={rec[10]:.2f}")
for k in (8,16,64):
    m=k-1; p=min_p(k,2.0); r_,s_g=2*k,k*p; alpha=0.25
    maxlogtheta=((k*p*math.log(2))-(r_+s_g)*math.log(alpha))/(r_*s_g)
    need=math.log(1/alpha)/(m-1)
    print(f" k={k} alpha={alpha}: G2k(u=r,v=s) forces logtheta<={maxlogtheta:.5f}; S^m dominance needs logtheta>{need:.5f}; need/max={need/maxlogtheta:.2f} (>1 => impossible)")
print(flush=True)
print("="*100)
print("SEARCH B (N3 hierarchical corrected): two coords, bad iff both spike; rho in {0.9,1.0}")
best_pass=None; best_all=None; npass=0; tot=0
for k in (6,7):
    m=k-1
    for dpar in (k,):
        for rho in (0.9,1.0):
            q=rho/m; v=1.0/(1-q)
            for (a1,t1,a2,t2) in [(0.25,1.2,0.25,1.2),(0.5,1.05,0.5,1.05),(0.125,1.5,0.25,1.2)]:
                tot+=1; p=min_p(k,max(t1,t2,v,1.0)); r_,s_g=2*k,k*p; s_c2=dpar*(p+1)
                bC=(p+1)*math.log(2); bG=k*p*math.log(2)
                logU2i=logU2_2type(a1,a1*t1*t1+(1-a1),a1*t1+(1-a1),1.0,s_c2)+logU2_2type(a2,a2*t2*t2+(1-a2),a2*t2+(1-a2),1.0,s_c2)
                logUGi=logUG_block(r_,s_g,a1,t1,bG)+logUG_block(r_,s_g,a2,t2,bG)
                a12=a1*a2
                logU2c=logU2_2type(a12,(1-q)*v*v,(1-q)*v,1.0,s_c2)
                logUGc=logUG_cross(r_,s_g,a12,q,v,bG)
                # note: internal UG of product kernel = sum of logUGs ONLY if each term exact; fail-fast values are lower bounds -> ok=False safe direction when >bound
                ok=(logU2i<=bC and logUGi<=bG and logU2c<=bC and logUGc<=bG)
                if ok: npass+=1
                types=[(0,0),(0,1),(1,0),(1,1)]; probs=[(1-a1)*(1-a2),(1-a1)*a2,a1*(1-a2),a1*a2]
                num=0.0; den=0.0
                for w in iproduct(range(4),repeat=m):
                    t1c=sum(1 for idx in w if types[idx][0]); t2c=sum(1 for idx in w if types[idx][1])
                    t12=sum(1 for idx in w if types[idx]==(1,1))
                    wt=1.0
                    for idx in w: wt*=probs[idx]
                    wt*=(t1**((t1c*(t1c-1))//2))*(t2**((t2c*(t2c-1))//2))
                    den+=wt; num+=wt*(max(0.0,1-t12*q)*(v**t12))
                ratio=num/den; loss=-math.log(ratio)/m if ratio>0 else math.inf
                rec=(loss,ok,k,dpar,rho,(a1,t1,a2,t2),p,ratio)
                if best_all is None or loss>best_all[0]: best_all=rec
                if ok and (best_pass is None or loss>best_pass[0]): best_pass=rec
print(f"combos={tot} passing={npass}")
for nm,rec in (("best passing",best_pass),("best overall",best_all)):
    if rec: print(f" {nm}: loss={rec[0]:.5f} k={rec[2]} d={rec[3]} rho={rec[4]} params={rec[5]} p={rec[6]} ratio={rec[7]:.6g}")
    else: print(nm,": none")
print(flush=True)
print("="*100)
print("SEARCH C (N4 Potts via set partitions): internal theta on equality (M values), cross bad at x0, rho coverage")
print("Ratio via restricted-growth strings; UG internal via occupancy histograms (any M).")
def rgs(m):
    def rec(pos, cur, mx):
        if pos==m: yield list(cur); return
        for val in range(mx+2):
            cur.append(val)
            yield from rec(pos+1, cur, max(mx,val))
            cur.pop()
    yield from rec(0, [], -1)
def histograms(r_, M):
    # yield dict {j: n_j} for j>=1 with sum j*n_j <= r_, sum_{j>=1} n_j <= M ; n_0 determined
    def rec(j, remaining, chosen, used_bins):
        if j > r_:
            yield dict(chosen); return
        maxn = min(remaining//j, M-used_bins)
        for n_ in range(maxn+1):
            if n_: chosen[j]=n_
            yield from rec(j+1, remaining-j*n_, chosen, used_bins+n_)
            if n_: del chosen[j]
    yield from rec(1, r_, {}, 0)
k=6; m=k-1
parts_list=[]
for a in rgs(m):
    blocks={}
    for idx,val in enumerate(a): blocks.setdefault(val,[]).append(idx)
    bl=list(blocks.values()); nb=len(bl)
    eqpairs=sum(len(b)*(len(b)-1)//2 for b in bl)
    parts_list.append((bl,nb,eqpairs))
print(f" set partitions of m={m}: {len(parts_list)} (Bell)")
for rho in (0.9,1.0):
    q=rho/m; v=1.0/(1-q)
    for Msize in (16,64,256,1024):
        for theta in (1.1,1.3,1.5,2.0):
            p=min_p(k,max(theta,v,1.0)); r_,s_g=2*k,k*p; bG=k*p*math.log(2)
            num=0.0; den=0.0
            for bl,nb,eqpairs in parts_list:
                wt0=(theta**eqpairs)
                total_assign=1.0
                for i in range(nb): total_assign*=(Msize-i)
                den+=wt0*total_assign
                none_assign=1.0
                for i in range(nb): none_assign*=(Msize-1-i)
                num+=wt0*none_assign*1.0
                for b in bl:
                    t0=len(b); ba=1.0
                    for i in range(nb-1): ba*=(Msize-1-i)
                    num+=wt0*ba*(max(0.0,1-t0*q)*(v**t0))
            ratio=num/den; loss=-math.log(ratio)/m if ratio>0 else math.inf
            # UG internal: h=(1/M) sum_v theta^{c_v}; histogram prob
            terms=[]
            lf_r=math.lgamma(r_+1); lf_M=math.lgamma(Msize+1)
            for hist in histograms(r_, Msize):
                sbins=sum(hist.values()); balls=sum(j*n_ for j,n_ in hist.items())
                n0=Msize-sbins
                # prob: choose bins for each count: M!/(n0! prod n_j!) * r!/(prod (j!)^{n_j}) / M^r ; remaining balls must be 0 if balls<r? balls can be <r only if... actually sum j*n_j must = r exactly (all balls placed)
                if balls != r_: continue
                lp=lf_M-math.lgamma(n0+1)-sum(math.lgamma(n_+1) for n_ in hist.values())+lf_r-sum(n_*math.lgamma(j+1) for j,n_ in hist.items())-r_*math.log(Msize)
                h=(n0+sum(n_*(theta**j) for j,n_ in hist.items()))/Msize
                terms.append(lp+s_g*math.log(h))
            logUG=logsumexp(terms) if terms else -math.inf
            print(f" rho={rho} M={Msize} theta={theta} p={p} ratio={ratio:.6g} loss={loss:.5f} logUGint excess={logUG-bG:.2f} {'PASS-G2k' if logUG<=bG else 'fail-G2k'}", flush=True)
print()
print("done search")
