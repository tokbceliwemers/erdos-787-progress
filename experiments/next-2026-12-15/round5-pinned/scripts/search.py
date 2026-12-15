"""Round5 R5-B corrected counterexample search (sections 3-5 replacement).

N2/N3 with chunk coverage rho=m*q in {0.3,0.6,0.9} (q=rho/m; full cover rho=1
fails cross G2k, see pinned.py Sec.3 grid: 0/288 passing at rho=1).
N4 Potts via set-partition (restricted growth string) sums, M up to 1024.
Stdlib only. Exact test values (log-space) for both edge types.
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
    p = int(math.ceil(3*k*math.log2(4*B) - 1e-12))
    p = max(p, 2)
    return p + (p % 2)

def logU2_2type(alpha, Gss, Gsn, Gnn, s):
    terms = []
    for w, G in ((alpha*alpha, Gss), (2*alpha*(1-alpha), Gsn), ((1-alpha)**2, Gnn)):
        if w == 0: continue
        terms.append(math.log(w) + (s*math.log(G) if G > 0 else -math.inf))
    return logsumexp(terms)

def logUG_block(r_, s_g, alpha, theta):
    terms = []
    for u in range(r_+1):
        lu = log_binom_pmf(r_, alpha, u)
        for vv in range(s_g+1):
            terms.append(lu + log_binom_pmf(s_g, alpha, vv) + u*vv*math.log(theta))
    return logsumexp(terms)

def logUG_cross(r_, s_g, alpha, q, v):
    terms = []
    for u in range(r_+1):
        base = (1-q)*(v**u) + (q if u == 0 else 0.0)
        terms.append(log_binom_pmf(r_, alpha, u) + (s_g*math.log(base) if base > 0 else -math.inf))
    return logsumexp(terms)

print("="*100)
print("SEARCH A (N2 corrected): coverage rho=m*q in {0.3,0.6,0.9,1.0}; H_t=(1-tq)_+ v^t, v=1/(1-q)")
print("Full cover rho=1 gives H_m=0 but cross G2k term u=r: log ~ s[(log(1-q)+r log v)] >> kp log2 unless alpha absurdly small.")
best_pass=None; best_all=None; npass=0; tot=0; recs=[]
for k in (4,6,8):
    m=k-1
    for dpar in sorted(set([2,k,2*k])):
        for rho in (0.3,0.6,0.9,1.0):
            q=rho/m; v=1.0/(1-q)
            for alpha in (0.5,0.25,0.125):
                for theta in (1.02,1.05,1.1,1.2,1.5,2.0):
                    tot+=1
                    p=min_p(k,max(theta,v,1.0)); r_,s_g=2*k,k*p; s_c2=dpar*(p+1)
                    logU2i=logU2_2type(alpha, alpha*theta*theta+(1-alpha), alpha*theta+(1-alpha), 1.0, s_c2)
                    logUGi=logUG_block(r_,s_g,alpha,theta)
                    logU2c=logU2_2type(alpha,(1-q)*v*v,(1-q)*v,1.0,s_c2)
                    logUGc=logUG_cross(r_,s_g,alpha,q,v)
                    ok=(logU2i<=(p+1)*math.log(2) and logUGi<=k*p*math.log(2)
                        and logU2c<=(p+1)*math.log(2) and logUGc<=k*p*math.log(2))
                    if ok: npass+=1
                    lw=[log_binom_pmf(m,alpha,t)+(t*(t-1)//2)*math.log(theta) for t in range(m+1)]
                    lz=logsumexp(lw); ratio=0.0
                    for t in range(m+1):
                        ratio+=math.exp(lw[t]-lz)*(max(0.0,1-t*q)*(v**t))
                    loss=(-math.log(ratio)/m) if ratio>0 else math.inf
                    rec=(loss,ok,k,dpar,rho,alpha,theta,p,ratio,logUGi-k*p*math.log(2),logUGc-k*p*math.log(2))
                    recs.append(rec)
                    if best_all is None or loss>best_all[0]: best_all=rec
                    if ok and (best_pass is None or loss>best_pass[0]): best_pass=rec
print(f"combos={tot} passing={npass}")
for nm,rec in (("best passing",best_pass),("best overall",best_all)):
    if rec is None: print(nm,": none"); continue
    print(f" {nm}: loss={rec[0]:.5f} k={rec[2]} d={rec[3]} rho={rec[4]} alpha={rec[5]} theta={rec[6]} p={rec[7]} ratio={rec[8]:.6g} exUGint={rec[9]:.2f} exUGcross={rec[10]:.2f}")
# barrier illustration: maximal theta passing internal G2k (approx necessary term u=r,v=s) vs concentration need
for k in (8,16,64):
    m=k-1; p=min_p(k,2.0); r_,s_g=2*k,k*p
    for alpha in (0.25,):
        # necessary condition from u=r,v=s term alone: (r+s)log alpha + rs log theta <= kp log2
        maxlogtheta=((k*p*math.log(2))-(r_+s_g)*math.log(alpha))/(r_*s_g)
        # concentration term_m dominance needs approx (m-1)logtheta > log(1/alpha)
        need=math.log(1/alpha)/(m-1)
        print(f" k={k} alpha={alpha}: G2k(u=r,v=s) forces logtheta<={maxlogtheta:.5f}; S^m dominance needs logtheta>{need:.5f}; ratio need/max={need/maxlogtheta:.2f} (>1 => impossible)")
print()
print("="*100)
print("SEARCH B (N3 hierarchical corrected): two coords, bad iff both spike; rho in {0.6,0.9}")
best_pass=None; best_all=None; npass=0; tot=0
for k in (5,6,7):
    m=k-1
    for dpar in sorted(set([k,2*k])):
        for rho in (0.6,0.9):
            q=rho/m; v=1.0/(1-q)
            for (a1,t1,a2,t2) in [(0.25,1.1,0.25,1.1),(0.25,1.2,0.25,1.2),(0.5,1.05,0.5,1.05),(0.125,1.5,0.25,1.2),(0.25,2,0.125,1.1)]:
                tot+=1; p=min_p(k,max(t1,t2,v,1.0)); r_,s_g=2*k,k*p; s_c2=dpar*(p+1)
                logU2i=logU2_2type(a1,a1*t1*t1+(1-a1),a1*t1+(1-a1),1.0,s_c2)+logU2_2type(a2,a2*t2*t2+(1-a2),a2*t2+(1-a2),1.0,s_c2)
                logUGi=logUG_block(r_,s_g,a1,t1)+logUG_block(r_,s_g,a2,t2)
                a12=a1*a2
                logU2c=logU2_2type(a12,(1-q)*v*v,(1-q)*v,1.0,s_c2)
                logUGc=logUG_cross(r_,s_g,a12,q,v)
                ok=(logU2i<=(p+1)*math.log(2) and logUGi<=k*p*math.log(2) and logU2c<=(p+1)*math.log(2) and logUGc<=k*p*math.log(2))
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
print()
print("="*100)
print("SEARCH C (N4 Potts via set partitions): internal theta on equality (M values), cross bad at x0, rho coverage")
print("Ratio via restricted-growth strings (blocks = equality classes). UG internal via compositions of r=2k into M bins.")
def rgs(m):
    # generate restricted growth strings length m
    if m==0: yield []; return
    def rec(pos, cur, mx):
        if pos==m: yield list(cur); return
        for val in range(mx+2):
            if val>mx+1: break
            cur.append(val)
            yield from rec(pos+1, cur, max(mx,val))
            cur.pop()
    yield from rec(0, [], -1)
def compositions(total, parts):
    if parts==1: yield (total,); return
    for first in range(total+1):
        for rest in compositions(total-first, parts-1): yield (first,)+rest
k=6; m=k-1
parts_list=[]
for a in rgs(m):
    blocks={}
    for idx,val in enumerate(a): blocks.setdefault(val,[]).append(idx)
    bl=list(blocks.values()); nb=len(bl)
    eqpairs=sum(len(b)*(len(b)-1)//2 for b in bl)
    parts_list.append((bl,nb,eqpairs))
print(f" set partitions of m={m}: {len(parts_list)} (Bell)")
best=None
for rho in (0.6,0.9):
    q=rho/m; v=1.0/(1-q)
    for Msize in (16,64,256,1024):
        for theta in (1.1,1.3,1.5,2.0):
            p=min_p(k,max(theta,v,1.0)); r_,s_g=2*k,k*p
            # ratio: sum over partitions & injective assignments
            num=0.0; den=0.0
            for bl,nb,eqpairs in parts_list:
                wt0=(theta**eqpairs)
                # assignments: (M)_nb total; per specific block assigned 0: (M-1)_{nb-1}, t0=blocksize
                total_assign=1.0
                for i in range(nb): total_assign*=(Msize-i)
                den+=wt0*total_assign
                # none block =0: t0=0: (M-1)_nb assignments
                none_assign=1.0
                for i in range(nb): none_assign*=(Msize-1-i)
                num+=wt0*none_assign*(max(0.0,1.0)*(v**0))
                for b in bl:
                    t0=len(b)
                    ba=1.0
                    for i in range(nb-1): ba*=(Msize-1-i)
                    num+=wt0*ba*(max(0.0,1-t0*q)*(v**t0))
            ratio=num/den; loss=-math.log(ratio)/m
            # internal UG via compositions (only feasible for Msize<=64; for larger use dominant-term necessary condition + bound)
            if Msize<=64:
                terms=[]; lf=math.lgamma(r_+1)
                for comp in compositions(r_,Msize):
                    lp=lf-sum(math.lgamma(c+1) for c in comp)-r_*math.log(Msize)
                    h=sum(theta**c for c in comp)/Msize
                    terms.append(lp+s_g*math.log(h))
                exG=logsumexp(terms)-k*p*math.log(2)
                exstr=f"excess={exG:.2f}"
                okG = exG<=0
            else:
                # necessary term: all x^r,y^s equal to a common value: prob M^{1-r-s}, product theta^{rs}
                lterm=(1-r_-s_g)*math.log(Msize)+r_*s_g*math.log(theta)
                exG=lterm-k*p*math.log(2)
                exstr=f"necessary-term excess={exG:.2f}"
                okG = exG>0  # if necessary term exceeds bound, definitely fails; flagged below
            print(f" rho={rho} M={Msize} theta={theta} p={p} ratio={ratio:.6g} loss={loss:.5f} UGint {exstr}")
print()
print("done search")
