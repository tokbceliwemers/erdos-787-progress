import sys, os, json, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cell_lib import step_stats, dyadicJ
from layered import random_S, build_sequential

def show(A,label):
    st=step_stats(A,detail=True)
    print(f"\n== {label} n={st['n']} k={st['k']} sumc={st['sumc']} Ck2={st['C_k_2']} E_final={st['E_final']}")
    rows=sorted(st["rows"],key=lambda r:-r["excess_open"])
    for r in rows[:5]:
        print(f" step {r['step']} b_next={r['b_next']} c_next={r['c_next']} P={r['P_size']} N={r['N_size']} q={r['q']} E_i={r['E_i']} excess_open={r['excess_open']} slack_P={r['slack_P']} E_next={r['E_next']} distinct_fb_N={r.get('distinct_fb_N')}")
        if r["N_size"] and r["N_size"]<=35:
            print("   N_by_fb:", r["N_by_fb"])
    return st

show(dyadicJ(64,5),"dyadic64,5")
# R5 phi example: step with b=504 in dyadic64,5
st=step_stats(dyadicJ(64,5),detail=True)
for r in st["rows"]:
    if r["b_next"]==504:
        print("\n--- dyadic64,5 b_next=504 row ---")
        print(json.dumps({kk:r[kk] for kk in ["i","step","c_next","P_size","N_size","q","E_i","excess_open","slack_P","E_next","distinct_fb_N"]},indent=1))
        print("N_by_fb",json.dumps(r["N_by_fb"],indent=1)[:4000])
        print("N_by_final",r["N_by_final"])

# layered single s=20 detail (smallest clean refutation in n<=400 range)
s=20; M0=s**6; rng=random.Random(1000+s); S=random_S(s,M0,rng)
D=sorted({u-v for u in S for v in S if u>v}); p=M0//3
while p in set(D): p+=1
A,info=build_sequential(S,D,[[p]])
st=show(A,f"layered single s=20 p={p}")
row=[r for r in st["rows"] if r["b_next"]==p][0]
print("refuting row:",{kk:row[kk] for kk in ["i","step","c_next","P_size","N_size","q","E_i","excess_open","slack_P","E_next"]})
print("N_by_fb sizes:",{k:v["size"] for k,v in row["N_by_fb"].items()})
json.dump({"A":A,"S":S,"D":D,"p":p,"s":s,"M0":M0,
           "row":{kk:row[kk] for kk in ["i","c_next","P_size","N_size","q","E_i","excess_open","slack_P","E_next"]},
           "N_by_fb_sizes":{k:v["size"] for k,v in row["N_by_fb"].items()}},
          open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),"instances","layered_single_s20.json"),"w"),indent=1)
print("saved instances/layered_single_s20.json")
