"""Track 7 core: exact definitions.

Sum form (repo WitnessesStandalone / data/n100_bound_table.md):
  M(A) = max |B|, B subset A, forall distinct x,y in B: x+y notin A.
  Conflict graph G_A: vertices A, edge x!=y iff x+y in A.  M(A)=alpha(G_A).

Midpoint/chain form (construction STATUS sec.1):
  G(X,Y) joins distinct x,x' in X iff (x+x')/2 in Y; a(X,Y)=alpha(G(X,Y)).
  Chain F0,...,F_{L-1},F_L=empty, F_{i+1} subset of distinct-pair midpoints of F_i,
  a_i=a(F_i,F_{i+1}), K=sum_{i<L} a_i, a_{L-1}=|F_{L-1}| (empty target).
NOTE: M(A)=alpha(G(A,A)) in *sum* form is NOT the same graph as alpha(G(A,A))
in midpoint form ((x+y)/2 in A). They are related by scaling A->2A in the
midpoint form: (x+y)/2 in A  <=>  x+y in 2A. We never conflate them.
"""
import itertools, time
from fractions import Fraction

def conflict_edges(A):
    A=list(A); S=set(A); edges=[]
    for i in range(len(A)):
        for j in range(i+1,len(A)):
            if A[i]+A[j] in S: edges.append((i,j))
    return edges

def adj_masks(A):
    A=list(A); S=set(A); n=len(A); adj=[0]*n
    for i in range(n):
        m=0
        ai=A[i]
        for j in range(n):
            if i!=j and ai+A[j] in S: m|=1<<j
        adj[i]=m
    return adj

def is_independent(A,B):
    S=set(A); B=list(B)
    return all(B[i]+B[j] not in S for i in range(len(B)) for j in range(i+1,len(B)))

# ---- exact max independent set by branch-and-bound on complement clique ----
def exact_alpha_bb(A):
    """Return (alpha, witness_tuple_values). Exact B&B (Tomita-style coloring
    bound on the complement graph = max clique there = max independent set here)."""
    A=sorted(A); n=len(A)
    if n==0: return 0, ()
    adj=adj_masks(A)
    full=(1<<n)-1
    # complement adjacency (excluding self)
    cadj=[full ^ adj[i] ^ (1<<i) for i in range(n)]
    best=[0]; best_set=[[]]
    # greedy initial clique in complement = independent set: greedy MIS
    # simple greedy by degree
    remaining=list(range(n)); greedy=[]
    rem_mask=full
    while rem_mask:
        # pick vertex, add, remove it and its conflict-neighbours
        v=(rem_mask & -rem_mask).bit_length()-1
        # find lowest set bit index properly
        v=0
        while not (rem_mask>>v)&1: v+=1
        greedy.append(v); rem_mask &= ~(1<<v); rem_mask &= ~adj[v]
    best[0]=len(greedy); best_set[0]=list(greedy)
    # MCQ expand with coloring of complement graph
    def color_sort(P):
        # P list of vertices; return vertices ordered by color number ascending, colors list
        verts=[]; colors=[]; uncolored=list(P); color=0
        while uncolored:
            color+=1; avail=list(uncolored); this=[]
            while avail:
                v=avail.pop(0); this.append(v); verts.append(v); colors.append(color)
                uncolored.remove(v)
                avail=[u for u in avail if not ((cadj[v]>>u)&1)]  # independent set in complement = clique in G
            # loop
        return verts, colors
    import sys
    sys.setrecursionlimit(10000)
    def expand(C, P):
        verts, colors = color_sort(P)
        for idx in range(len(verts)-1,-1,-1):
            v=verts[idx]
            if len(C)+colors[idx] <= best[0]: return
            newC=C+[v]
            newP=[u for u in verts[:idx] if (cadj[v]>>u)&1]
            # note: vertices before idx in verts order; standard MCQ uses P restricted; ok exactness via coloring bound may need care:
            # To be safe, newP from all verts except v intersect cadj[v], excluding already processed? Use verts[:idx] is standard.
            if newP:
                expand(newC,newP)
            else:
                if len(newC)>best[0]:
                    best[0]=len(newC); best_set[0]=list(newC)
            # remove v (continue loop handles via idx)
    expand([], list(range(n)))
    return best[0], tuple(A[i] for i in best_set[0])

def brute_alpha_by_combinations(A, k_guess=None):
    """Independent exact check: exhibit independent k-set and check NO independent
    (k+1)-subset by enumerating all (k+1)-subsets. Returns (alpha, witness).
    Independent of B&B/CP-SAT logic except the definition itself."""
    A=sorted(A); n=len(A); S=set(A)
    # find max by descending size from n down, but for our hosts alpha small:
    # Instead test sizes ascending with combinations; break at first size with none.
    # Efficient path: we expect alpha<=7 for candidates; search sizes 1,2,...
    # find largest feasible by checking s=1.. while exists.
    # Checking existence for each s via combinations is cheap for small alpha but
    # if alpha large (intervals) it explodes; caller should use only when alpha small or n<=20 capped.
    alpha=0; witness=()
    s=1
    while s<=n:
        found=None
        for B in itertools.combinations(A,s):
            if is_independent(A,B): found=B; break
        if found is None: break
        alpha=s; witness=found; s+=1
    return alpha, witness

def subsets_check_no_independent_of_size(A, s):
    """True iff no independent subset of size s (brute combinations)."""
    for B in itertools.combinations(sorted(A),s):
        if is_independent(A,B): return False, B
    return True, None

def cpsat_alpha(A, time_limit=30.0, workers=8):
    from ortools.sat.python import cp_model
    A=sorted(A); m=cp_model.CpModel(); x=[m.NewBoolVar(f"x{i}") for i in range(len(A))]
    for i,j in conflict_edges(A): m.Add(x[i]+x[j]<=1)
    m.Maximize(sum(x))
    solver=cp_model.CpSolver(); solver.parameters.max_time_in_seconds=float(time_limit)
    solver.parameters.num_search_workers=int(workers)
    status=solver.Solve(m)
    sname={cp_model.OPTIMAL:"OPTIMAL",cp_model.FEASIBLE:"FEASIBLE",cp_model.INFEASIBLE:"INFEASIBLE",cp_model.MODEL_INVALID:"MODEL_INVALID",cp_model.UNKNOWN:"NOT_SOLVED/UNKNOWN"}.get(status,str(status))
    if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        B=tuple(A[i] for i in range(len(A)) if solver.Value(x[i]))
        return int(round(solver.ObjectiveValue())), B, sname, float(solver.BestObjectiveBound()) if status==cp_model.FEASIBLE else int(round(solver.ObjectiveValue()))
    return None, (), sname, None

def edge_count(A): return len(conflict_edges(A))

def runs(A):
    A=sorted(A); out=[]
    if not A: return out
    s=p=A[0]
    for v in A[1:]:
        if v==p+1: p=v
        else: out.append((s,p)); s=p=v
    out.append((s,p)); return out

def structure_metrics(A):
    A=sorted(A); n=len(A); S=set(A)
    r=runs(A)
    sym_pairs=sum(1 for v in A if -v in S)
    # pair sums and energy
    sums=[]
    for i in range(n):
        for j in range(i,n): sums.append(A[i]+A[j])
    from collections import Counter
    c=Counter(sums); energy=sum(v*v for v in c.values())
    distinct_pair_sums=len(set(A[i]+A[j] for i in range(n) for j in range(i+1,n)))
    total_pairs=n*(n-1)//2
    # AP cover greedy for diffs 1,2,3: min number of APs (diff d, arbitrary terms in A) to partition? greedy longest runs in that residue-step
    def ap_runs(d):
        cnt=0; covered=set()
        for v in A:
            if v in covered: continue
            # extend both ways step d within A as a run
            lo=v
            while lo-d in S: lo-=d
            hi=v
            while hi+d in S: hi+=d
            if lo!=v: continue  # only start at run bottom
            cnt+=1; x=lo
            while x<=hi: covered.add(x); x+=d
        return cnt
    return {
        "n":n, "min":A[0] if A else None, "max":A[-1] if A else None,
        "diameter":(A[-1]-A[0]) if A else 0, "span_density": n/(A[-1]-A[0]+1) if A else 0,
        "num_runs_integer_intervals":len(r), "runs":r,
        "contains_zero":0 in S, "symmetric_fraction": sym_pairs/n if n else 0,
        "is_symmetric": all(-v in S for v in A),
        "edges":edge_count(A), "edge_density": edge_count(A)/total_pairs if total_pairs else 0,
        "distinct_pair_sums":distinct_pair_sums, "pair_sum_collision_frac": 1-distinct_pair_sums/total_pairs if total_pairs else 0,
        "additive_energy_ordered_incl_diag":energy,
        "energy_normalized_n3": energy/(n**3) if n else 0,
        "ap_runs_d1":ap_runs(1), "ap_runs_d2":ap_runs(2), "ap_runs_d3":ap_runs(3),
        "neg_count":sum(1 for v in A if v<0), "zero_count":1 if 0 in S else 0, "pos_count":sum(1 for v in A if v>0),
    }

def fourier_metrics(A, M=127):
    """Indicator of A in Z_M (M prime > range width ideally). Large spectrum dims."""
    import numpy as np
    A=list(A); n=len(A)
    f=np.zeros(M); 
    for v in A: f[v % M]+=1.0
    F=np.fft.fft(f)/n  # F[0]=1
    mags=np.abs(F)
    out={"M":M}
    for tau in (0.5,0.25,0.125,0.0625):
        out[f"D_tau{tau}"]=int(np.sum(mags>=tau))
    # energy share top-5 nonzero freqs (Parseval: sum |F|^2 = (1/n^2) sum |fhat|^2 ... use numpy fft unnormalized)
    Fu=np.fft.fft(f); powr=np.abs(Fu)**2; total=powr.sum()
    sp=sorted(powr[1:], reverse=True)
    out["top_nonzero_power_frac"]= float(sp[0]/total) if total else 0
    out["top5_nonzero_power_frac"]= float(sum(sp[:5])/total) if total else 0
    out["top10_nonzero_power_frac"]= float(sum(sp[:10])/total) if total else 0
    out["max_nonzero_mag_ratio"]= float(mags[1:].max()) if M>1 else 0
    return out

# ---- midpoint chain utilities (construction sec.1), exact Fractions ----
def midpoint_pool(X):
    X=list(X); pool=set()
    for i in range(len(X)):
        for j in range(i+1,len(X)):
            pool.add((Fraction(X[i])+Fraction(X[j]))/2)
    return sorted(pool)

def conflict_edges_mid(X,Y):
    Ys=set(Y); X=list(X); edges=[]
    for i in range(len(X)):
        for j in range(i+1,len(X)):
            if (Fraction(X[i])+Fraction(X[j]))/2 in Ys: edges.append((i,j))
    return edges

def exact_alpha_mid(X,Y):
    # reuse BB by mapping to indices: build graph directly
    X=list(X); n=len(X); Ys=set(Y)
    adj=[0]*n
    for i in range(n):
        for j in range(n):
            if i!=j and (Fraction(X[i])+Fraction(X[j]))/2 in Ys: adj[i]|=1<<j
    # brute subsets descending size (small n in chains; n<=24 but alpha search via BB generic)
    # Use generic exact MIS via recursion + bound popcount (adequate at these sizes/dense)
    best=[0]; bestset=[[]]
    # order by degree descending maybe
    def rec(cand_mask, chosen):
        if best[0] and len(chosen)+bin(cand_mask).count("1")<=best[0]: return
        if cand_mask==0:
            if len(chosen)>best[0]: best[0]=len(chosen); bestset[0]=list(chosen)
            return
        # pick vertex
        v=0
        while not (cand_mask>>v)&1: v+=1
        # branch include v
        rec(cand_mask & ~(1<<v) & ~adj[v], chosen+[v])
        # branch exclude v
        rec(cand_mask & ~(1<<v), chosen)
    rec((1<<n)-1, [])
    return best[0], tuple(X[i] for i in bestset[0])
