"""Round6 cell-charge library. Set-based greedy (no bitmask limit on values).

Definitions (1-based math indices in reports; Python lists 0-based):
 picks B=b_1>...>b_k descending greedy.
 fb(a)=smallest index j (largest b_j) with a+b_j in A, for non-pick a.
 C_j={a non-pick: fb(a)=j}, c_j=|C_j|.
 At step i -> i+1 (math i from 1..k-1), b=b_{i+1}:
  targets t=a+b for a in C_{i+1}; P=pick targets, N=non-pick targets.
  q_{i+1}=#{j<=i: b_j>=2b};  E_i=C(i,2)-sum_{j<=i}c_j.
  excess_open = |N| - q_{i+1} - E_i          (R5 section 5.5 OPEN STEP)
  slack_P     = (i-q_{i+1}) - |P|  (>=0)
  E_{i+1}     = E_i + i - c_{i+1} = slack_P - excess_open   (identity)
"""
import bisect, random
from collections import Counter, defaultdict

def greedy_desc_set(A):
    Aset=set(int(x) for x in A)
    B=[]
    for x in sorted(Aset, reverse=True):
        blocked=False
        for b in B:   # B all > x
            if (x+b) in Aset:
                blocked=True; break
        if not blocked:
            B.append(x)
    return B

def fb_index(Aset,B,a):
    """0-based index of first blocker, or None for picks / unblocked."""
    for j,b in enumerate(B):
        if b>a and (a+b) in Aset:
            return j
    return None

def cells_and_fb(A):
    A=sorted(set(int(x) for x in A)); Aset=set(A); B=greedy_desc_set(A); Bset=set(B)
    fb={}
    for a in A:
        if a not in Bset:
            f=fb_index(Aset,B,a)
            assert f is not None, f"nonpick {a} has no blocker"
            fb[a]=f
    c=[0]*len(B)
    for a,f in fb.items(): c[f]+=1
    return A,Aset,B,Bset,fb,c

def step_stats(A, detail=False):
    """Return dict with per-step rows for transitions i->i+1 (math)."""
    A,Aset,B,Bset,fb,c = cells_and_fb(A)
    k=len(B); n=len(A)
    cumc=[]; s=0
    for cj in c: s+=cj; cumc.append(s)
    rows=[]
    # targets per cell
    cell_elems=[[] for _ in range(k)]
    for a,f in fb.items(): cell_elems[f].append(a)
    for elems in cell_elems: elems.sort()
    for idx_next in range(1,k):  # 0-based index of i+1; math i = idx_next, i+1 = idx_next+1
        i_math=idx_next  # i in E_i
        b=B[idx_next]
        elems=cell_elems[idx_next]
        P=[]; N=[]; nt=[]
        for a in elems:
            t=a+b; nt.append(t)
            if t in Bset: P.append((a,t))
            else: N.append((a,t))
        q=sum(1 for j in range(idx_next) if B[j]>=2*b)
        E_i = i_math*(i_math-1)//2 - cumc[idx_next-1] if idx_next>=1 else 0
        E_next = (idx_next+1)*idx_next//2 - cumc[idx_next]
        excess_open=len(N)-q-E_i
        slack_P=(i_math-q)-len(P)
        row={
            "i": i_math, "step": f"{i_math}->{i_math+1}", "b_next": b,
            "c_next": c[idx_next], "P_size": len(P), "N_size": len(N),
            "q": q, "E_i": E_i, "E_next": E_next,
            "excess_open": excess_open, "slack_P": slack_P,
            "excess_starstar_step": c[idx_next]-(i_math+E_i),
            "cumc_before": cumc[idx_next-1], "cumc_after": cumc[idx_next],
            "bound_P": i_math-q,
        }
        # identity checks
        assert row["E_next"]==E_i+i_math-c[idx_next]
        assert row["E_next"]==slack_P-excess_open
        assert c[idx_next]==len(P)+len(N)
        if detail:
            row["P_a_t"]=P; row["N_a_t"]=N
            # grouping of N targets by fb(t)
            byf=defaultdict(list)
            for a,t in N: byf[fb[t]].append((a,t))
            row["N_by_fb"]={str(f+1): {"size":len(v), "blocker":B[f],
                "c_f":c[f], "targets":[t for _,t in v], "a_vals":[a for a,_ in v]} for f,v in sorted(byf.items())}
            row["distinct_fb_N"]=len(byf)
            byfinal=Counter()
            for a,t in N:
                cur=t
                while cur not in Bset:
                    cur=cur+B[fb[cur]]
                byfinal[B.index(cur)+1]+=1 if False else 0
            # final via index dict (faster)
            idx={bb:j+1 for j,bb in enumerate(B)}
            byfinal=Counter()
            for a,t in N:
                cur=t
                while cur not in Bset: cur=cur+B[fb[cur]]
                byfinal[idx[cur]]+=1
            row["N_by_final"]={str(kk):vv for kk,vv in sorted(byfinal.items())}
        rows.append(row)
    return {"A":A,"n":n,"B":B,"k":k,"c":c,"cumc":cumc,"fb":{str(a):f+1 for a,f in fb.items()},
            "rows":rows,
            "max_excess_open": max([r["excess_open"] for r in rows], default=None),
            "argmax_excess_open": (max(rows,key=lambda r:r["excess_open"]) if rows else None),
            "max_excess_starstar": max([r["excess_starstar_step"] for r in rows], default=None),
            "sumc": sum(c), "C_k_2": k*(k-1)//2,
            "E_final": k*(k-1)//2-sum(c)}

def dyadicJ(c,J):
    E=[c*(2**j) for j in range(J+1)]
    A=set(range(1,c+1)); levels=[]
    for j in range(1,J+1):
        Sj=[x for x in range(E[j-1]+1,E[j]+1) if x%(2**j)==0]
        levels.append(Sj); A.update(Sj)
    LJ=min(levels[-1])+max(levels[-1]) if J>=1 else c+1
    A.add(LJ)
    return sorted(A)

def cex_family(a,s=None,M=None):
    if s is None: s=a
    if M is None: M=10*a*a
    Low=[M+1+i for i in range(a)]
    High=[2*M-a*a+1+j*a for j in range(a)]
    D=sorted({h-l for h in High for l in Low})
    p0=(M+a)//2+1
    P2=[p0+t for t in range(s)]
    return sorted(set(Low)|set(High)|set(D)|set(P2))

def topdiff_from_S(S):
    S=sorted(set(S))
    D=sorted({u-v for u in S for v in S if u>v})
    return sorted(set(S)|set(D))

def sub_by_fb(A):
    A,Aset,B,Bset,fb,c=cells_and_fb(A)
    out=defaultdict(list)
    for a,f in fb.items(): out[f+1].append(a)
    return {k:sorted(v) for k,v in out.items()}, B, c
