"""Round4 POS lower bound utilities.
Labels: A clique partition / independent witness verified by direct check is a
[RIGOROUS finite certificate]. CP-SAT OPTIMAL/INFEASIBLE on a named finite
host is [EXACT-finite]. Greedy colouring numbers are upper bounds on the
clique-cover number (hence on alpha) only after verification of the blocks.
"""
import random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from alpha_fast import build_masks, greedy_lb, coloring_ub
from poslib import is_independent, check_clique_blocks, exact_alpha, cpsat_exact

def dyadicJ(c, J):
    A = list(range(1, c+1)); levels=[list(range(1,c+1))]; Eprev=c
    for j in range(1,J+1):
        Ej=(2**j)*c; step=2**j
        Sj=[x for x in range(Eprev+1,Ej+1) if x%step==0]
        levels.append(Sj); A+=Sj; Eprev=Ej
    SJ=levels[J]; LJ=SJ[0]+SJ[-1] if SJ else None
    if LJ is not None and LJ not in A: A.append(LJ)
    return sorted(set(A)), levels, LJ

def dyadic_witness(c,J):
    A,levels,LJ=dyadicJ(c,J); SJ=levels[J]
    B0=[x for x in SJ if 2*x>LJ]; Y=[]
    if J>=2:
        for j in range(0,J-1):
            Ej=(2**j)*c if j>0 else c
            Y.append(Ej-2**j if j>0 else c-1)
        Ejm1=(2**(J-1))*c; Y.append(Ejm1-2**(J-1)); Y.append(Ejm1)
    elif J==1:
        Y=[c-1,c] if c%2==0 else [c]
    B=sorted(set(B0+Y+[LJ])); return A,B

def dyadic_partition_R3(c,J):
    A,levels,LJ=dyadicJ(c,J); blocks=[]
    for j in range(J):
        lev=levels[j]; mod=2**(j+1); classes={}
        for x in lev: classes.setdefault(x%mod,[]).append(x)
        for r in sorted(classes): blocks.append(classes[r])
    SJ=levels[J]; used=set()
    for x in SJ:
        if x in used: continue
        y=LJ-x
        if y in SJ and y!=x and y not in used:
            blocks.append(sorted([x,y])); used.add(x); used.add(y)
        else:
            blocks.append([x]); used.add(x)
    blocks.append([LJ]); return A,blocks

def compl_adj(adj):
    n=len(adj); full=(1<<n)-1
    return [full ^ adj[i] ^ (1<<i) for i in range(n)]

def greedy_clique_cover(A, trials=200, seed=1):
    """Partition into cliques of G_A by greedy colouring of complement graph.
    Returns (blocks, ok). ok verified by check_clique_blocks."""
    A=sorted(A); n=len(A); adj=build_masks(A); cadj=compl_adj(adj)
    rng=random.Random(seed+n*131+ (A[0] if A else 0)*7)
    best=None
    orders=[]
    # complement degree desc
    orders.append(sorted(range(n), key=lambda v:-cadj[v].bit_count()))
    orders.append(sorted(range(n), key=lambda v:cadj[v].bit_count()))
    orders.append(list(range(n))); orders.append(list(reversed(range(n))))
    # value-based orders: by level approx (log2 value), valuation
    def v2(x):
        c=0
        while x%2==0 and x>0: x//=2; c+=1
        return c
    orders.append(sorted(range(n), key=lambda v:(v2(A[v]), A[v])))
    orders.append(sorted(range(n), key=lambda v:(-v2(A[v]), A[v])))
    orders.append(sorted(range(n), key=lambda v:(A[v].bit_length(), A[v])))
    for t in range(trials):
        o=list(range(n)); rng.shuffle(o)
        # bias by complement degree
        o.sort(key=lambda v: cadj[v].bit_count()+rng.random()*n*0.3)
        orders.append(o)
    for order in orders:
        colour=[-1]*n; blocks=[]
        # DSATUR-like greedy in given order: smallest colour not used by complement-neighbours already coloured
        col_classes=[]
        for v in order:
            used=set()
            m=cadj[v]
            for cidx,cl in enumerate(col_classes):
                # if any complement-neighbour in class, colour forbidden
                pass
            # simpler: forbidden colours = colours of complement neighbours
            forb=set()
            mm=m
            while mm:
                lsb=mm&-mm; u=lsb.bit_length()-1; mm^=lsb
                if colour[u]>=0: forb.add(colour[u])
            c=0
            while c in forb: c+=1
            colour[v]=c
            while len(col_classes)<=c: col_classes.append([])
            col_classes[c].append(A[v])
        blocks=[sorted(b) for b in col_classes if b]
        if best is None or len(blocks)<len(best): best=blocks
    ok=check_clique_blocks(A,best)
    return best, ok

def greedy_maxclique_cover(A, trials=200, seed=2):
    """Repeatedly extract a large clique of G (greedy maximal clique in G)."""
    A=sorted(A); n=len(A); adj=build_masks(A); rng=random.Random(seed+n*17)
    best=None
    for trial in range(trials):
        remaining=set(range(n)); blocks=[]
        while remaining:
            # start vertex: smallest/largest/random among remaining
            if trial==0: v=min(remaining, key=lambda x:A[x])
            elif trial==1: v=max(remaining, key=lambda x:A[x])
            else: v=rng.choice(sorted(remaining))
            clique=[v]; cand=set(remaining)&set(i for i in range(n) if (adj[v]>>i)&1)
            cand={u for u in cand if u!=v}
            while cand:
                if trial%3==0:
                    u=max(cand, key=lambda x: len([w for w in cand if (adj[x]>>w)&1])-rng.random())
                elif trial%3==1:
                    u=min(cand, key=lambda x:A[x])
                else:
                    u=rng.choice(sorted(cand))
                clique.append(u)
                cand={w for w in cand if w!=u and ((adj[u]>>w)&1)}
            blocks.append(sorted(A[i] for i in clique))
            for i in clique: remaining.discard(i)
        if best is None or len(blocks)<len(best): best=blocks
        if trial==0 and best is not None and len(best)<=20: pass
    ok=check_clique_blocks(A,best)
    return best, ok

def cpsat_min_clique_cover(A, time_limit=30.0, workers=8, upper_hint=None):
    """Exact minimum clique cover = chromatic number of complement, via CP-SAT
    assignment to K colours decision. Try K increasing from lower bound."""
    from ortools.sat.python import cp_model
    A=sorted(A); n=len(A); adj=build_masks(A); cadj=compl_adj(adj)
    # lower bound on clique cover: size of max independent set lb (greedy) -> K>=alpha>=lb
    # caller supplies search over K
    results={}
    return results

def cpsat_clique_cover_decide(A, K, time_limit=30.0, workers=8):
    """Decide if complement is K-colourable (clique cover <=K). Returns status string."""
    from ortools.sat.python import cp_model
    A=sorted(A); n=len(A); adj=build_masks(A)
    m=cp_model.CpModel(); col=[m.NewIntVar(0,K-1,f"c{i}") for i in range(n)]
    S=set(A)
    for i in range(n):
        for j in range(i+1,n):
            if A[i]+A[j] not in S:  # complement edge -> different colours
                m.Add(col[i]!=col[j])
    # symmetry: fix first vertex colour 0 (vertex 0 = smallest)
    m.Add(col[0]==0)
    solver=cp_model.CpSolver(); solver.parameters.max_time_in_seconds=float(time_limit)
    solver.parameters.num_search_workers=int(workers)
    st=solver.Solve(m)
    names={cp_model.OPTIMAL:"OPTIMAL",cp_model.INFEASIBLE:"INFEASIBLE",cp_model.FEASIBLE:"FEASIBLE",cp_model.UNKNOWN:"UNKNOWN",cp_model.NOT_SOLVED:"NOT_SOLVED",cp_model.MODEL_INVALID:"MODEL_INVALID"}
    sname=names.get(st,str(st))
    blocks=None
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        groups={}
        for i in range(n): groups.setdefault(solver.Value(col[i]),[]).append(A[i])
        blocks=[sorted(v) for v in groups.values()]
    return sname, blocks

def cpsat_no_independent(A,k,time_limit=30.0,workers=8):
    """Decide existence of independent set size >=k. INFEASIBLE proves alpha<k."""
    from ortools.sat.python import cp_model
    A=sorted(A); n=len(A); S=set(A)
    m=cp_model.CpModel(); x=[m.NewBoolVar(f"x{i}") for i in range(n)]
    for i in range(n):
        for j in range(i+1,n):
            if A[i]+A[j] in S: m.Add(x[i]+x[j]<=1)
    m.Add(sum(x)>=k)
    solver=cp_model.CpSolver(); solver.parameters.max_time_in_seconds=float(time_limit)
    solver.parameters.num_search_workers=int(workers)
    st=solver.Solve(m)
    names={cp_model.OPTIMAL:"OPTIMAL/SAT",cp_model.INFEASIBLE:"INFEASIBLE",cp_model.FEASIBLE:"FEASIBLE/SAT",cp_model.UNKNOWN:"UNKNOWN",cp_model.NOT_SOLVED:"NOT_SOLVED"}
    return names.get(st,str(st))
