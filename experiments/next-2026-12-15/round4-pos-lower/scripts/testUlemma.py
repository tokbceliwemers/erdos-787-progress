"""Test conjectured greedy lemma: for descending greedy picks b_i,
U_i = #{z in A: b_i<z<2b_i} <= 2i-2 (i 1-based), and blocker-injectivity on interval.
Search random + structured hosts for violations."""
import json,os,sys,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from poslib4 import dyadicJ
from search4 import layered
ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def greedy_desc(A):
    A=sorted(A); S=set(A); B=[]
    for x in reversed(A):
        if any((x+b) in S for b in B): continue
        B.append(x)
    return B

def first_blocker(A,B,x):
    S=set(A)
    for b in B:
        if b>x and (x+b) in S: return b
    return None

def check(A,label,violations):
    B=greedy_desc(A); S=set(A)
    for idx,b in enumerate(B):
        i=idx+1
        I=[z for z in A if b<z<2*b]
        U=len(I)
        if U>2*i-2:
            violations.append({"label":label,"i":i,"b":b,"U":U,"bound":2*i-2,"I":I,"B_before":B[:i]})
            print(f"VIOLATION {label} i={i} b={b} U={U} bound={2*i-2} I={I}")
        # blocker injectivity among non-picks in I
        seen={}
        for z in I:
            if z in B: continue
            p=first_blocker(A,B,z)
            if p in seen:
                # record (not necessarily violation of U bound)
                pass
            seen.setdefault(p,[]).append(z)
        multi={p:zs for p,zs in seen.items() if len(zs)>1}
        if multi:
            violations.append({"label":label,"type":"blocker-multi","i":i,"b":b,"multi":multi})
            # print(f"  multi {label} i={i} b={b} {multi}")
    return B

def main():
    violations=[]; rng=random.Random(7); tested=0
    hosts=[]
    for c,J in [(40,3),(64,5),(32,8),(256,5),(24,9)]:
        A,lv,LJ=dyadicJ(c,J); hosts.append((A,f"dyadic{c},{J}"))
    hosts.append((list(range(1,301)),"interval300"))
    for rho in [1.8,2.0,2.2]:
        A,info=layered(40,6,rho=rho,sigma=2.0,endpoint_mode="top",seed=2); hosts.append((A,f"layered rho{rho}"))
    # random subsets of [1..N]
    for trial in range(300):
        N=rng.choice([50,100,200,400]); dens=rng.choice([0.1,0.3,0.5,0.8])
        A=sorted(x for x in range(1,N+1) if rng.random()<dens)
        if len(A)>=10: hosts.append((A,f"rand{trial} N{N} d{dens}"))
    # random AP/layered-ish and intervals with endpoints
    for trial in range(200):
        c=rng.randint(10,80); t=rng.randint(5,80); L=rng.randint(c+t,4*(c+t))
        A=sorted(set(list(range(1,c+1))+[x for x in range(c+1,L) if rng.random()<0.5]+[L]))
        hosts.append((A,f"randcore{trial}"))
    for A,label in hosts:
        tested+=1; check(A,label,violations)
    print(f"tested={tested} violations={len(violations)}")
    for v in violations[:30]: print(v)
    json.dump({"tested":tested,"violations":violations[:100],"n_violations":len(violations)},
              open(os.path.join(ROOT,"results","testUlemma.json"),"w"),indent=1)

if __name__=="__main__": main()
