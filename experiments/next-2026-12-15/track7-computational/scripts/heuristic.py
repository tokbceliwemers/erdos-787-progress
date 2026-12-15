import sys, random, time, math
sys.path.insert(0, r"C:\Users\skaya\Desktop\math\erdos-787-progress\experiments\next-2026-12-15\track7-computational\scripts")
from core import exact_alpha_bb, edge_count

def score(A):
    a,w=exact_alpha_bb(A); return (a, -edge_count(A)), a, w

def anneal(U, n, seed=0, seconds=10.0, init=None, T0=30.0):
    rng=random.Random(seed); U=list(U); Uset=set(U); t0=time.time()
    if init is None: cur=sorted(rng.sample(U,n))
    else: cur=sorted(init)
    (ca,ne),alpha,w = score(cur); cur_scalar=alpha*1000+ne  # ne=-edges
    best=list(cur); best_alpha=alpha; best_edges=-ne; evals=1
    it=0
    while time.time()-t0 < seconds:
        it+=1; frac=(time.time()-t0)/seconds; T=T0*(1-frac)+0.5
        # move: swap 1 (sometimes 2)
        new=list(cur)
        swaps=1 if rng.random()>0.15 else 2
        for _ in range(swaps):
            out=rng.choice(new); inn=rng.choice([v for v in U if v not in new])
            new.remove(out); new.append(inn)
        new=sorted(new)
        (na,nee),nalpha,nw=score(new); evals+=1
        ns=nalpha*1000+nee
        if ns<=cur_scalar or rng.random()<math.exp(-(ns-cur_scalar)/max(T,1e-9)):
            cur=new; cur_scalar=ns; alpha=nalpha
            if nalpha<best_alpha or (nalpha==best_alpha and -nee>best_edges):
                best_alpha=nalpha; best_edges=-nee; best=list(new)
        if it%200==0 and best_alpha<=3: pass
    return {"host":best,"alpha":best_alpha,"edges":best_edges,"evals":evals,"seconds":time.time()-t0,"seed":seed}

def hillclimb_from(U,n,init,seed=0,seconds=10.0):
    return anneal(U,n,seed=seed,seconds=seconds,init=init,T0=5.0)

def centred_interval(n):
    # interval of length n centred near 0
    lo=-(n//2); return list(range(lo,lo+n))

def core_shell_sym(c, step, t, L):
    # [-c,c] plus +- (c+step), +- (c+2step)... t pairs, plus +-L if L not already
    A=set(range(-c,c+1))
    for i in range(1,t+1):
        v=c+i*step; A.add(v); A.add(-v)
    if L: A.add(L); A.add(-L)
    return sorted(A)

def core_shell_pos(c, step, t, L):
    A=set(range(1,c+1))
    for i in range(1,t+1): A.add(c+i*step)
    if L: A.add(L)
    return sorted(A)
