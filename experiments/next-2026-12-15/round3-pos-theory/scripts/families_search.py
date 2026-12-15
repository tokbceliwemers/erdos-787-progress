"""Search other positive families at n=100,200,400 (and 64 for sanity).
Screening: greedy LB + complement-colouring UB (valid bounds on M(A)).
Finalists exactified (EXACT only if lb=ub / cappedBB / CP-SAT OPTIMAL).
Heuristic M values in screening are LB only -- NOT claimed exact."""
import json, os, sys, time, random, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from poslib import lb_ub, exact_alpha

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def first_gt(c, residues, m):
    x = c+1
    while x % m not in residues:
        x += 1
    return x

def shell_seq(c, t, residues, m):
    out=[]; x=first_gt(c,set(residues),m)
    while len(out)<t:
        if x % m in residues: out.append(x)
        x+=1
    return out

# ---------- generators: each returns (A, params) with |A| intended = n ----------
def gen_multi_end_interval(n, t, k, final, estep=2, offset=0):
    c = n - t - k - (1 if final else 0)
    if c < 5 or t < 3 or k < 1: return None
    core=list(range(1,c+1)); f=c+1 if (c+1)%2==0 else c+2
    shell=[f+2*i for i in range(t)]; E=shell[-1]; L0=f+E+offset
    # k endpoints step estep centred at L0
    start = L0 - (estep*(k-1))//2
    if start % 2 == 1: start += 1
    ends=[start+estep*i for i in range(k)]
    A=core+shell+ends
    extra={}
    if final:
        Lam=ends[0]+ends[-1]
        if Lam in A: Lam+=2
        A.append(Lam); extra={"Lambda":Lam}
    A=sorted(set(A))
    if len(A)!=n: return None
    return A, {"family":"multi_end_interval","c":c,"t":t,"k":k,"final":final,"estep":estep,"E":E,"L0":L0,"ends":ends,**extra}

def gen_multi_end_blocks(n, t, b, final):
    c = n - t - b - (1 if final else 0)
    if c < 5 or t < b*2 or b<1: return None
    core=list(range(1,c+1)); f=c+1 if (c+1)%2==0 else c+2
    shell=[f+2*i for i in range(t)]
    ends=[]
    for bi in range(b):
        lo=bi*t//b; hi=(bi+1)*t//b-1
        ends.append(shell[lo]+shell[hi])
    A=core+shell+ends
    if final:
        Lam=ends[0]+ends[-1]
        if Lam in A: Lam+=2
        A.append(Lam)
    A=sorted(set(A))
    if len(A)!=n: return None
    return A, {"family":"multi_end_blocks","c":c,"t":t,"b":b,"final":final,"ends":ends}

def gen_dyadic(n, t1, t2, mode):
    # mode: 'L2only','L1L2','L1only'
    nend = 1 if mode in ("L2only","L1only") else 2
    c = n - t1 - t2 - nend
    if c < 5 or t1<3 or t2<3: return None
    core=list(range(1,c+1))
    f1=c+1 if (c+1)%2==0 else c+2
    s1=[f1+2*i for i in range(t1)]; E1=s1[-1]
    # multiples of 4 > E1
    x=E1+1
    while x%4!=0: x+=1
    s2=[x+4*i for i in range(t2)]; E2=s2[-1]
    ends=[]
    if mode in ("L1only","L1L2"): ends.append(s1[0]+s1[-1])
    if mode in ("L2only","L1L2"): ends.append(s2[0]+s2[-1])
    A=sorted(set(core+s1+s2+ends))
    if len(A)!=n: return None
    return A, {"family":"dyadic2","c":c,"t1":t1,"t2":t2,"mode":mode,"E1":E1,"E2":E2,"ends":ends}

def gen_dyadic3(n, t1,t2,t3):
    c=n-t1-t2-t3-3
    if c<5 or min(t1,t2,t3)<3: return None
    core=list(range(1,c+1))
    f=c+1 if (c+1)%2==0 else c+2
    s1=[f+2*i for i in range(t1)]
    x=s1[-1]+1
    while x%4: x+=1
    s2=[x+4*i for i in range(t2)]
    y=s2[-1]+1
    while y%8: y+=1
    s3=[y+8*i for i in range(t3)]
    ends=[s1[0]+s1[-1], s2[0]+s2[-1], s3[0]+s3[-1]]
    A=sorted(set(core+s1+s2+s3+ends))
    if len(A)!=n: return None
    return A, {"family":"dyadic3","c":c,"t1":t1,"t2":t2,"t3":t3,"ends":ends}

def gen_two_interval(n, w, gap, lmode):
    c=n-w-1
    if c<5 or w<3: return None
    core=list(range(1,c+1)); M=c+gap
    block=list(range(M,M+w))
    if lmode=="block_extremes": L=block[0]+block[-1]
    elif lmode=="core_block": L=c+block[-1]
    else: L=block[0]+block[-1]+2
    A=sorted(set(core+block+[L]))
    if len(A)!=n: return None
    return A, {"family":"two_interval","c":c,"w":w,"gap":gap,"M":M,"lmode":lmode,"L":L}

def gen_ap_mod(n, t, m, residues):
    c=n-t-1
    if c<5 or t<3: return None
    core=list(range(1,c+1))
    shell=shell_seq(c,t,residues,m)
    L=shell[0]+shell[-1]
    A=sorted(set(core+shell+[L]))
    if len(A)!=n: return None
    return A, {"family":"ap_mod","c":c,"t":t,"m":m,"residues":list(residues),"E":shell[-1],"L":L,"f_shell":shell[0]}

def gen_recursive2(n, t1, t2):
    # core POS(c1,t1) incl L1, then evens shell2 t2 above L1, endpoint L2
    c1=n-t1-t2-2
    if c1<5 or t1<3 or t2<3: return None
    core1=list(range(1,c1+1))
    f1=c1+1 if (c1+1)%2==0 else c1+2
    s1=[f1+2*i for i in range(t1)]; L1=f1+s1[-1]
    base=core1+s1+[L1]
    f2=L1+1 if (L1+1)%2==0 else L1+2
    s2=[f2+2*i for i in range(t2)]; L2=s2[0]+s2[-1]
    A=sorted(set(base+s2+[L2]))
    if len(A)!=n: return None
    return A, {"family":"recursive2","c1":c1,"t1":t1,"t2":t2,"L1":L1,"L2":L2}

def gen_shifted(n, t, shift):
    c=n-t-1
    if c<5 or t<3: return None
    core=list(range(shift,shift+c))
    top=core[-1]
    f=top+1 if (top+1)%2==0 else top+2
    shell=[f+2*i for i in range(t)]; L=shell[0]+shell[-1]
    A=sorted(set(core+shell+[L]))
    if len(A)!=n: return None
    return A, {"family":"shifted_core","shift":shift,"c":c,"t":t,"L":L}

def gen_huge_endpoints(n, t, k, spacing):
    c=n-t-k
    if c<5 or t<3 or k<1: return None
    core=list(range(1,c+1))
    f=c+1 if (c+1)%2==0 else c+2
    shell=[f+2*i for i in range(t)]; E=shell[-1]; L0=f+E
    ends=[L0+spacing*(i+1) for i in range(k)]
    A=sorted(set(core+shell+ends))
    if len(A)!=n: return None
    return A, {"family":"huge_endpoints","c":c,"t":t,"k":k,"spacing":spacing,"L0":L0,"ends":ends}

def candidate_params(n, rng):
    """Yield (gen_callable_result) for many parameter combos."""
    out=[]
    # deterministic grids
    for tf in [0.4,0.5,0.6]:
        t=int(n*tf*0.55)
        out.append(gen_multi_end_interval(n, t, max(1,int(t*0.25)), False))
        out.append(gen_multi_end_interval(n, t, max(1,int(t*0.5)), True))
        out.append(gen_multi_end_interval(n, t, max(1,int(t*0.5)), False, estep=4))
    for (m,res) in [(3,(0,)),(3,(0,1)),(4,(0,)),(4,(2,)),(4,(0,2)),(5,(0,)),(6,(0,)),(6,(2,)),(6,(0,3)),(8,(0,)),(8,(2,)),(8,(0,4)),(8,(2,6)),(8,(0,2,4,6))]:
        for tf in [0.25,0.33,0.45]:
            t=int(n*tf)
            # adjust: c=n-t-1 inside; shell density low => E large, fine
            out.append(gen_ap_mod(n,t,m,res))
    for mode in ["L2only","L1L2","L1only"]:
        for (a,b) in [(0.3,0.2),(0.35,0.3),(0.25,0.35),(0.4,0.15)]:
            out.append(gen_dyadic(n,int(n*a),int(n*b),mode))
    for (a,b,cc) in [(0.3,0.15,0.1),(0.25,0.2,0.15),(0.35,0.1,0.05)]:
        out.append(gen_dyadic3(n,int(n*a),int(n*b),int(n*cc)))
    for gap in [1,2,5,10,20]:
        for wf in [0.25,0.4]:
            out.append(gen_two_interval(n,int(n*wf),gap,"block_extremes"))
    for b in [2,3,4]:
        out.append(gen_multi_end_blocks(n,int(n*0.3),b,False))
        out.append(gen_multi_end_blocks(n,int(n*0.3),b,True))
    for shift in [2,3,5,10]:
        out.append(gen_shifted(n,int(n/3),shift))
    for spacing in [10,50,200]:
        out.append(gen_huge_endpoints(n,int(n/3),max(2,n//20),spacing))
    # random sampling
    for _ in range(120):
        kind=rng.randrange(8)
        try:
            if kind==0:
                t=rng.randint(n//6,n//2); k=rng.randint(1,t); fin=rng.random()<0.5
                out.append(gen_multi_end_interval(n,t,k,fin,estep=rng.choice([2,4,6]),offset=rng.choice([0,0,2,-2,4])))
            elif kind==1:
                m=rng.choice([3,4,5,6,8,10]); r=rng.randrange(m)
                res=tuple(sorted(rng.sample(range(m),rng.randint(1,max(1,m//2)))))
                out.append(gen_ap_mod(n,rng.randint(n//8,n//2),m,res))
            elif kind==2:
                out.append(gen_dyadic(n,rng.randint(n//8,n//3),rng.randint(n//10,n//3),rng.choice(["L2only","L1L2","L1only"])))
            elif kind==3:
                out.append(gen_two_interval(n,rng.randint(n//8,n//2),rng.randint(1,30),rng.choice(["block_extremes","core_block"])))
            elif kind==4:
                out.append(gen_recursive2(n,rng.randint(n//8,n//3),rng.randint(n//8,n//3)))
            elif kind==5:
                out.append(gen_dyadic3(n,rng.randint(n//10,n//3),rng.randint(n//12,n//4),rng.randint(n//15,n//4)))
            elif kind==6:
                out.append(gen_multi_end_blocks(n,rng.randint(n//6,n//2),rng.randint(2,6),rng.random()<0.5))
            else:
                out.append(gen_huge_endpoints(n,rng.randint(n//6,n//2),rng.randint(1,n//10),rng.choice([2,10,50,200,1000])))
        except Exception:
            pass
    return [x for x in out if x is not None]

def main():
    rng=random.Random(20261215)
    results=[]
    for n in [64,100,200,400]:
        t0=time.time(); cands=candidate_params(n,rng)
        scored=[]
        seen=set()
        for (A,p) in cands:
            key=tuple(A)
            if key in seen: continue
            seen.add(key)
            lb,wit,ub,adj=lb_ub(A,trials=10,seed=777+n)
            scored.append({"n":n,"params":p,"A":A,"lb_screen":lb,"ub_screen":ub})
        scored.sort(key=lambda d:(d["lb_screen"],d["ub_screen"]))
        print(f"\nn={n}: candidates={len(scored)} screen_time={time.time()-t0:.1f}s best_lb={scored[0]['lb_screen'] if scored else None}")
        for d in scored[:8]:
            print("  screen",d["lb_screen"],d["ub_screen"],d["params"].get("family"), {k:v for k,v in d["params"].items() if k not in ("family","ends")})
        # exactify finalists: best per family (by lb) + overall top 10
        finalists={}
        for d in scored[:10]: finalists[tuple(d["A"])]=d
        byfam={}
        for d in scored:
            f=d["params"]["family"]
            if f not in byfam: byfam[f]=d
        for d in byfam.values(): finalists[tuple(d["A"])]=d
        fin=[]
        for d in finalists.values():
            r=exact_alpha(d["A"],trials=20,node_cap=1200000,cpsat_time=25 if n<=200 else 40)
            rec={"n":n,"params":d["params"],"lb_screen":d["lb_screen"],"ub_screen":d["ub_screen"],
                 "exact_M":r["M"],"status":r["status"],"lb":r.get("lb"),"ub":r.get("ub"),
                 "witness":r.get("witness"),"A":d["A"]}
            fin.append(rec)
            print(f"  finalist {d['params'].get('family')}: exact_M={r['M']} status={r['status']} lb={r.get('lb')} ub={r.get('ub')}")
        results.append({"n":n,"num_screened":len(scored),
                        "screen_top":[{"lb":d["lb_screen"],"ub":d["ub_screen"],"params":d["params"]} for d in scored[:15]],
                        "finalists":fin,
                        "best_lb_screen":scored[0]["lb_screen"] if scored else None,
                        "time_s":round(time.time()-t0,1)})
        with open(os.path.join(ROOT,"results","families.json"),"w") as fh:
            json.dump(results,fh,indent=1)
    print("wrote results/families.json")

if __name__=="__main__":
    main()
