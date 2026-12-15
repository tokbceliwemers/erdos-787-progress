"""Descending greedy picks B and U_i = #{z in A: b_i<z<2b_i}.
Check sum U_i vs k^2, and max U_i / i, on dyadic/interval/rho families.
Also assignment a -> (first blocker index, final chain pick index) collisions.
"""
import json,os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import dyadicJ
from search4 import layered
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_desc(A):
    A=sorted(A); S=set(A); B=[]; blocked=set()
    # process descending: pick if not adjacent to earlier pick
    for x in reversed(A):
        if any((x+b) in S for b in B):
            continue
        B.append(x)
    return B  # descending

def first_blocker(A,B,x):
    S=set(A)
    for b in B:  # B descending, first = largest >? adjacency check
        if b>x and (x+b) in S: return b
    return None

def analyze(A,label):
    B=greedy_desc(A); S=set(A); k=len(B)
    U=[sum(1 for z in A if b<z<2*b) for b in B]
    # chain assignment collisions
    from collections import Counter
    pairs=[]
    for a in A:
        if a in B: continue
        cur=a; first=None; steps=0
        while cur not in B and steps<10000:
            blk=first_blocker(A,B,cur)
            if blk is None: break
            if first is None: first=B.index(blk)
            cur=cur+blk; steps+=1
        pairs.append((first,B.index(cur) if cur in B else -1, steps))
    cnt=Counter((i,j) for i,j,_ in pairs)
    maxcoll=max(cnt.values()) if cnt else 0
    maxsteps=max((s for _,_,s in pairs),default=0)
    print(f"{label}: n={len(A)} k_greedy={k} sumU={sum(U)} k^2={k*k} sumU/k^2={sum(U)/k**2:.2f} maxU_i/(i)={max((u/(i+1) for i,u in enumerate(U)),default=0):.2f} maxchain={maxsteps} maxpaircoll={maxcoll} distinctpairs={len(cnt)} nonpicks={len(pairs)}")
    return {"label":label,"n":len(A),"k":k,"sumU":sum(U),"U":U[:20],"maxchain":maxsteps,"maxpaircoll":maxcoll}

def main():
    out=[]
    for (c,J) in [(40,3),(64,5),(32,8),(24,5)]:
        A,lv,LJ=dyadicJ(c,J); out.append(analyze(A,f"dyadic c{c} J{J}"))
    out.append(analyze(list(range(1,201)),"interval200"))
    A,info=layered(24,9,rho=1.8,sigma=2.0,endpoint_mode="top",seed=3); out.append(analyze(A,"rho1.8 n84"))
    A,info=layered(64,3,rho=2.0,sigma=2.0,endpoint_mode="top",seed=3); out.append(analyze(A,"dyadiclike c64J3"))
    # powers of two pairs example p=12 z huge
    p=12; z=10**7; A1=sorted([3**i for i in range(p)]+[z-3**i for i in range(p)]+[z]); out.append(analyze(A1,"pow3pairs p12"))
    json.dump(out,open(os.path.join(ROOT,"results","greedyU.json"),"w"),indent=1)

if __name__=="__main__": main()
