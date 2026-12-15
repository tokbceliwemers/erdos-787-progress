"""Layered cluster construction refuting the R5 OPEN STEP / (starstar).

Base: S = s-subset of (M0,2M0]; D = positive differences of S.
Level picks are chosen in decreasing scale intervals and processed descending.
Sequential construction (see CELLCHARGE.md):
  A_partial starts as S u D.  Picks_so_far = S.
  For each new pick p in descending order:
    - prune p if p is already in A_partial or p+v in A_partial for some earlier pick v;
    - its cell candidates are a=t-p for t in TargetPool with p<t<2p, excluding
      a in A_partial and a with a+v in A_partial for some earlier pick v;
    - add p and its candidates to A_partial / picks_so_far.
  Depth 1 (single extra pick): TargetPool=D, p in (0,M0/2), p notin D.
  Depth 1 multi: L picks in (0,M0/3], TargetPool=D for all.
  Depth 2: L1 picks in (M0/6,M0/3] with TargetPool=D, then L2 picks in
           (0,M0/6] with TargetPool = (all level-1 cell elements).
Verification is done independently by brute-force greedy in cell_lib.
"""
import bisect, random
from cell_lib import step_stats, cells_and_fb

def build_sequential(S, D, pick_levels, pools_per_level=None):
    """pick_levels: list of lists of pick values (each level descending overall).
    pools_per_level: list aligned with levels giving target-pool BST? pools are
    computed: level0 pool=D; level l pool = union of cell elements of level l-1.
    Returns (A, info) with valid picks/cells actually added (pruning applied)."""
    A_partial=set(S)|set(D)
    picks_so_far=sorted(S, reverse=True)
    valid=[]          # list of (pick, level_index, cell_list)
    level_cells=[]    # per level, list of cell lists
    pool=sorted(D)
    for li, picks in enumerate(pick_levels):
        this_level_cells=[]
        new_pool=[]
        for p in sorted(picks, reverse=True):
            if p in A_partial:
                continue
            if any((p+v) in A_partial for v in picks_so_far):
                continue
            # candidates from pool in (p,2p)
            lo=bisect.bisect_right(pool,p); hi=bisect.bisect_left(pool,2*p)
            cell=[]
            for t in pool[lo:hi]:
                a=t-p
                if a in A_partial: continue
                if any((a+v) in A_partial for v in picks_so_far): continue
                cell.append(a)
            # add pick+cell: note candidates were tested against A_partial BEFORE
            # adding current cell (same-layer / future hits impossible by size:
            # a+earlier_pick > earlier_pick > p > current cell elements, and > future maxima)
            A_partial.add(p); A_partial.update(cell)
            picks_so_far.append(p); picks_so_far.sort(reverse=True)
            valid.append((p,li,cell))
            this_level_cells.append((p,cell))
            new_pool.extend(cell)
        level_cells.append(this_level_cells)
        pool=sorted(set(new_pool)) if li+1 < len(pick_levels) else pool
        # for depth>=2, next pool is THIS level's cell union (computed above)
    return sorted(A_partial), {"valid":valid, "level_cells":level_cells}

def build_single(S,M0,p):
    S=sorted(set(S)); D=sorted({u-v for u in S for v in S if u>v})
    assert all(M0 < x <= 2*M0 for x in S)
    assert 0 < p < 2*p
    A,info=build_sequential(S,D,[[p]])
    return A, {"S":S,"D":D,"p":p}

def random_S(s,M0,rng):
    return sorted(rng.sample(range(M0+1,2*M0+1), s))

def random_picks(L,lo,hi,rng):
    """L distinct ints in (lo,hi]."""
    out=set()
    while len(out)<L:
        out.add(rng.randrange(lo+1,hi+1))
    return sorted(out)

def build_depth1_multi(s,L,M0,seed):
    rng=random.Random(seed)
    S=random_S(s,M0,rng)
    D=sorted({u-v for u in S for v in S if u>v})
    picks=random_picks(L,0,M0//3,rng)
    A,info=build_sequential(S,D,[picks])
    return A,{"S":S,"D":D,"picks_requested":picks,"seq":info,"M0":M0,"seed":seed}

def build_depth2(s,L1,L2,M0,seed):
    rng=random.Random(seed)
    S=random_S(s,M0,rng)
    D=sorted({u-v for u in S for v in S if u>v})
    p1=random_picks(L1,M0//6,M0//3,rng)
    p2=random_picks(L2,0,M0//6,rng)
    A,info=build_sequential(S,D,[p1,p2])
    return A,{"S":S,"D":D,"p1_requested":p1,"p2_requested":p2,"seq":info,"M0":M0,"seed":seed}

def verify_claimed(A, S, valid_picks_desc, level_cells_desc):
    """Independent brute check: picks are S+valid picks; each claimed cell = actual cell."""
    A2,Aset,B,Bset,fb,c=cells_and_fb(A)
    expected_picks=sorted(list(S)+list(valid_picks_desc), reverse=True)
    assert B==expected_picks, f"picks mismatch\n got {B[:20]}...\n exp {expected_picks[:20]}..."
    # actual cells by pick value
    from collections import defaultdict
    actual=defaultdict(list)
    for a,f in fb.items(): actual[B[f]].append(a)
    for p in S:
        # D elements assigned to S picks: not checked cell-by-cell here except total
        pass
    for p,cell in level_cells_desc:
        got=sorted(actual.get(p,[]))
        assert got==sorted(cell), f"cell mismatch for pick {p}: got {len(got)} claimed {len(cell)} diff sym {sorted(set(got)^set(cell))[:10]}"
    return {"picks_exact":True,"cells_checked":len(level_cells_desc)}
