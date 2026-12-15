"""R7-D lib: greedy variants, graph stats, exact alpha (CP-SAT), bounds, bands, potentials.
Definitions in POTENTIAL2.md. Graph G_A: vertices A, edge x!=y iff x+y in A.
Alpha = M(A). Descending greedy k <= alpha; ascending/other orders also give independent sets.
"""
import math, random, bisect
from collections import defaultdict, Counter
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cell_lib import cells_and_fb, greedy_desc_set, dyadicJ, topdiff_from_S

def build_graph(A):
    A=sorted(set(int(x) for x in A)); Aset=set(A); idx={a:i for i,a in enumerate(A)}
    edges=[]
    adj=[set() for _ in A]
    for i,a in enumerate(A):
        for b in A[i+1:]:
            if a+b in Aset:
                j=idx[b]; edges.append((i,j)); adj[i].add(j); adj[j].add(i)
            # b increasing, a+b increasing: can break when > max? a+b>max and b grows => break
            if a+b> A[-1]: break
    return A,Aset,idx,edges,adj

def greedy_order(A, order):
    Aset=set(A); chosen=[]
    chosen_set=set()
    for x in order:
        ok=True
        for b in chosen:
            if (x+b) in Aset: ok=False; break
        if ok: chosen.append(x); chosen_set.add(x)
    return chosen

def greedy_asc(A): return greedy_order(A, sorted(A))
def greedy_desc(A): return greedy_order(A, sorted(A,reverse=True))

def greedy_by_key(A, keyfn):
    return greedy_order(A, sorted(A, key=keyfn))

def caro_wei(adj):
    return sum(1.0/(len(n)+1) for n in adj)

def turan_lb(n, m_edges):
    if n==0: return 0
    davg=2*m_edges/n
    return n/(davg+1)

def clique_cover_greedy(A, adj, rng=None, order=None):
    """Greedy clique partition: repeatedly grow maximal clique. Returns (num_blocks, blocks as value lists).
    Order vertices (default as given); take first uncovered, grow clique greedily."""
    n=len(A); uncovered=set(range(n)); blocks=[]
    verts=list(range(n)) if order is None else order[:]
    # process in given order for seeds, grow by neighbours in that order
    for v in verts:
        if v not in uncovered: continue
        clique=[v]; uncovered.remove(v)
        cand=[u for u in verts if u in uncovered and u in adj[v]]
        for u in cand:
            if u not in uncovered: continue
            if all(u in adj[w] for w in clique):
                clique.append(u); uncovered.remove(u)
        blocks.append(clique)
    return len(blocks), [[A[i] for i in b] for b in blocks]

def max_matching_greedy(adj):
    n=len(adj); used=[False]*n; pairs=[]
    for i in range(n):
        if used[i]: continue
        for j in adj[i]:
            if not used[j] and j>i:
                used[i]=used[j]=True; pairs.append((i,j)); break
    return pairs

def exact_alpha_cpsat(A, timelimit_sec=60, workers=8, hint_values=None, log=False):
    """Exact alpha via OR-Tools CP-SAT (max independent set). Returns dict, status string.
    status OPTIMAL/FEASIBLE/INFEASIBLE etc. If timeout with feasible, value is lower bound only."""
    from ortools.sat.python import cp_model
    A,Aset,idx,edges,adj=build_graph(A)
    n=len(A)
    model=cp_model.CpModel()
    x=[model.NewBoolVar(f"x{i}") for i in range(n)]
    for (i,j) in edges:
        model.Add(x[i]+x[j]<=1)
    if hint_values is not None:
        hs=set(hint_values)
        for i,a in enumerate(A): model.AddHint(x[i], 1 if a in hs else 0)
    model.Maximize(sum(x))
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=float(timelimit_sec)
    solver.parameters.num_search_workers=workers
    if log: solver.parameters.log_search_progress=True
    status=solver.Solve(model)
    st=solver.StatusName(status)
    val=None; witness=None
    if st in ("OPTIMAL","FEASIBLE"):
        val=int(round(solver.ObjectiveValue()))
        witness=[A[i] for i in range(n) if solver.Value(x[i])==1]
    bound=None
    try: bound=solver.BestObjectiveBound()
    except Exception: pass
    return {"status":st,"alpha":val,"bound":bound,"witness":witness,"n":n,"edges":len(edges)}

def verify_independent(A, B):
    Aset=set(A); B=list(B)
    assert len(set(B))==len(B) and all(b in Aset for b in B)
    for i,x in enumerate(B):
        for y in B[i+1:]:
            assert (x+y) not in Aset, (x,y,x+y)
    return True

def verify_clique_partition(A, blocks):
    Aset=set(A); flat=[v for b in blocks for v in b]
    assert sorted(flat)==sorted(set(A)), "partition mismatch"
    for b in blocks:
        for i,x in enumerate(b):
            for y in b[i+1:]:
                assert (x+y) in Aset, (x,y)
    return True

def bands(A):
    """Magnitude dyadic bands from max: T_j = A cap (L/2^j, L/2^{j-1}], j=1.. while >0."""
    A=sorted(A); L=A[-1]; out=[]; j=1
    while True:
        lo=L/(2**j); hi=L/(2**(j-1))
        elems=[a for a in A if lo<a<=hi]
        out.append({"j":j,"lo_excl":lo,"hi_incl":hi,"t":len(elems),"elems":elems})
        if lo<1 and j>60: break
        if lo<0.5: 
            # remaining elements <1 none; but j may need continue until lo< min? elems empty after min>lo? Actually band for j where lo<min(A) contains min in some band; after that empty. Stop when hi<min(A)
            if hi < A[0]: break
        j+=1
        if j>200: break
    # trim trailing empty
    while out and out[-1]["t"]==0: out.pop()
    return out

def succ_chain_depths(A):
    A,Aset,B,Bset,fb,c=cells_and_fb(A)
    depth={}
    # process descending? succ(a) > a, so compute in decreasing order
    for a in sorted(A, reverse=True):
        if a in Bset: depth[a]=0
        else: depth[a]=depth[a+B[fb[a]]]+1
    return {"depth":depth,"maxdepth":max(depth.values()) if depth else 0,
            "by_depth":dict(sorted(Counter(depth.values()).items()))}

def potentials(A, compute_diffs=True):
    """Candidate potentials computed for a host.
    Cells c_j with blockers b_j (descending greedy).
    Candidates (all sums over j):
      raw = sum c_j
      w_log      = sum c_j / log2(2+b_j)          [weight 1/log b]
      w_sqrtb    = sum c_j / sqrt(b_j)
      w_invb     = sum c_j / b_j
      w_rank     = sum c_j / j   (j 1-based math)
      w_logrank  = sum c_j / log2(1+j)
      entropy    = sum log2(1+c_j)
      distinct_targets = |{a+b_fb(a)}| over nonpicks
      diffs      = |{u-v>0: u,v in A}| distinct positive differences of A
      sum_sqrtc  = sum sqrt(c_j)
      weighted_by_depth? computed separately
    Also normalisations by C(k,2), k^2, k log k etc returned raw; caller ratios.
    """
    A,Aset,B,Bset,fb,c=cells_and_fb(A)
    k=len(B)
    def wsum(fn): return sum(cj*fn(j+1,B[j]) for j,cj in enumerate(c))
    targets=set()
    for a,f in fb.items(): targets.add(a+B[f])
    diffs=set()
    As=sorted(A)
    if compute_diffs:
        for i,u in enumerate(As):
            for v in As[:i]:
                diffs.add(u-v)
    ch=succ_chain_depths(A)
    # depth-weighted: sum over nonpicks of 1/(1+depth) ? and sum c_j * avg? compute per-element
    dw=0.0; dw2=0.0
    for a,f in fb.items():
        d=ch["depth"][a]
        dw+=1.0/(1+d); dw2+= (1.0/(1+d))
    out={
        "n":len(As),"k":k,"sumc":sum(c),"C_k_2":k*(k-1)//2,
        "w_logb": wsum(lambda j,b: 1.0/math.log2(2+b)),
        "w_sqrtb": wsum(lambda j,b: 1.0/math.sqrt(b)),
        "w_invb": wsum(lambda j,b: 1.0/b),
        "w_rank": wsum(lambda j,b: 1.0/j),
        "w_logrank": wsum(lambda j,b: 1.0/math.log2(1+j)),
        "w_sqrtrank": wsum(lambda j,b: 1.0/math.sqrt(j)),
        "w_rank2": wsum(lambda j,b: 1.0/(j*j)),
        "w_b_over_L": wsum(lambda j,b: b/As[-1]) if As else 0,
        "w_b_over_L_sq": wsum(lambda j,b: (b/As[-1])**2) if As else 0,
        "w_sqrt_b_over_L": wsum(lambda j,b: math.sqrt(b/As[-1])) if As else 0,
        "entropy_log1pc": sum(math.log2(1+cj) for cj in c),
        "sum_sqrtc": sum(math.sqrt(cj) for cj in c),
        "distinct_succ_targets": len(targets),
        "distinct_diffs_A": len(diffs),
        "max_c": max(c) if c else 0,
        "depth_weighted_elem": dw,
        "chain_by_depth": {str(kk):vv for kk,vv in ch["by_depth"].items()},
        "c":c,"B":B,
    }
    return out

def local_search_independent(A, adj, seconds_ignored=None, rng_seed=1, restarts=20):
    """Simple heuristic: random-order greedy + 1-swaps improvement. Returns best witness (values)."""
    rng=random.Random(rng_seed); A=list(A); n=len(A)
    best=[]
    for r in range(restarts):
        order=list(range(n)); 
        if r==0: order.sort(key=lambda i:A[i])
        elif r==1: order.sort(key=lambda i:-A[i])
        else: rng.shuffle(order)
        chosen=set(); 
        for i in order:
            if not (adj[i] & chosen): chosen.add(i)
        # local improvement: try add any, swap 1-for-2 etc simple iterations
        improved=True
        while improved:
            improved=False
            # addable?
            for i in range(n):
                if i not in chosen and not (adj[i]&chosen):
                    chosen.add(i); improved=True
            # swap: remove one chosen, add two outside not adjacent to rest
            outs=[i for i in range(n) if i not in chosen]
            for i in list(chosen):
                rest=chosen-{i}
                addable=[j for j in outs if not (adj[j]&rest)]
                # among addable need independent pair
                found=False
                for a_idx in range(len(addable)):
                    for b_idx in range(a_idx+1,len(addable)):
                        a=addable[a_idx]; b=addable[b_idx]
                        if b not in adj[a]:
                            chosen=rest|{a,b}; found=True; improved=True; break
                    if found: break
                if found: break
        if len(chosen)>len(best): best=sorted(chosen)
    return [A[i] for i in best]
