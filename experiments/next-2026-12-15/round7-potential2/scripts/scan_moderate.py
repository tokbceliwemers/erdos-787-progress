import sys, os, json, math, random, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from potential_lib import *
from layered import random_S, random_picks, build_sequential
from cell_lib import dyadicJ

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_sidon(s,M0,rng):
    cand=list(range(M0+1,2*M0+1)); rng.shuffle(cand)
    S=[]; diffs=set()
    for x in cand:
        if len(S)>=s: break
        nd=[abs(x-y) for y in S]
        if len(set(nd))<len(nd): continue
        if nd and set(nd)&diffs: continue
        if 0 in nd: continue
        S.append(x); diffs.update(nd)
    return sorted(S)

def ap_S(s,M0,step=1,offset=0):
    return [M0+1+offset+i*step for i in range(s) if M0+1+offset+i*step<=2*M0]

def build_candidate(S,M0,depth,L,rng):
    D=sorted({u-v for u in S for v in S if u>v})
    if depth==1:
        picks=[random_picks(L,0,M0//3,rng)]
    elif depth==2:
        picks=[random_picks(L,M0//6,M0//3,rng), random_picks(L,0,M0//6,rng)]
    else:
        picks=[random_picks(L,M0//6,M0//3,rng), random_picks(L,M0//12,M0//6,rng), random_picks(L,0,M0//12,rng)]
    A,info=build_sequential(S,D,picks)
    return A,info,D

def screen(name,A):
    A=sorted(set(A)); n=len(A)
    if n<20: return None
    A2,Aset,idx,edges,adj=build_graph(A)
    desc=greedy_desc(A); asc=greedy_asc(A); lb=max(len(desc),len(asc))
    ub1,_=clique_cover_greedy(A,adj,order=list(range(n-1,-1,-1)))
    ub2,_=clique_cover_greedy(A,adj,order=list(range(n)))
    ub=min(ub1,ub2)
    return {"name":name,"n":n,"maxA":A[-1],"k_desc":len(desc),"asc":len(asc),"lb":lb,"ub_greedy":ub,
            "ub_over_sqrt":ub/math.sqrt(n),"edges":len(edges)}

cands=[]
# dyadic reference screen
for c,J in [(24,5),(32,7),(40,9),(48,7)]:
    r=screen(f"dyadic_c{c}_J{J}",dyadicJ(c,J)); cands.append(r); print(r)

rng_master=random.Random(42)
results=[]
for s in [12,16,20,24,30]:
  for mult in [2,4,8,16,32]:
    M0=mult*s*s  # s^2 * mult ; also try linear below
    for depth in [1,2]:
      for Lfrac in [1.0]:
        L=int(s*Lfrac)
        for trial in range(2):
            rng=random.Random(10000*s+100*mult+10*depth+trial)
            S=random_S(s,M0,rng)
            A,info,D=build_candidate(S,M0,depth,L,rng)
            name=f"randS_s{s}_M0{mult}s2_d{depth}_t{trial}"
            r=screen(name,A)
            if r: r.update({"M0":M0,"s":s,"depth":depth,"|S|":len(S),"|D|":len(D)}); results.append(r)
  # linear M0
  for mult in [10,20,40]:
    M0=mult*s
    for depth in [1,2]:
        L=s; rng=random.Random(20000*s+mult+depth)
        S=random_S(s,M0,rng); A,info,D=build_candidate(S,M0,depth,L,rng)
        r=screen(f"randS_s{s}_M0{mult}s_d{depth}",A)
        if r: r.update({"M0":M0,"s":s,"depth":depth,"|S|":len(S),"|D|":len(D)}); results.append(r)
  # Sidon greedy
  for mult in [4,16,64]:
    M0=mult*s*s
    for depth in [1,2]:
        rng=random.Random(30000*s+mult+depth); S=greedy_sidon(s,M0,rng)
        if len(S)<max(4,s//2): continue
        A,info,D=build_candidate(S,M0,depth,s,rng)
        r=screen(f"sidonS_s{s}_M0{mult}s2_d{depth}",A)
        if r: r.update({"M0":M0,"s":len(S),"depth":depth,"|S|":len(S),"|D|":len(D)}); results.append(r)
  # AP S
  for step in [1,2,4]:
    M0=20*s*step
    for depth in [1,2]:
        rng=random.Random(40000*s+step+depth); S=ap_S(s,M0,step=step)
        A,info,D=build_candidate(S,M0,depth,s,rng)
        r=screen(f"APS_s{s}_step{step}_d{depth}",A)
        if r: r.update({"M0":M0,"s":len(S),"depth":depth,"|S|":len(S),"|D|":len(D)}); results.append(r)

results_sorted=sorted(results,key=lambda r:r["ub_over_sqrt"])
print("\nTOP by greedy UB/sqrt (n<=450):")
for r in [x for x in results_sorted if x["n"]<=450][:25]: print(r)
print("\nTOP overall:")
for r in results_sorted[:15]: print(r)
json.dump({"dyadic_ref":cands,"layered":results},open(os.path.join(ROOT,"results","scan_moderate_screen.json"),"w"),indent=1)
