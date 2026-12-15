import sys, os, json
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from cell_lib import step_stats

ROOT=os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
d=json.load(open(os.path.join(ROOT,"instances","layered_single_s20.json")))
st=step_stats(d["A"],detail=True)
row=[r for r in st["rows"] if r["b_next"]==d["p"]][0]
print("step row",{kk:row[kk] for kk in ["i","c_next","P_size","N_size","q","E_i","excess_open","slack_P"]})
print("per-blocker f: m_f, c_f, c_f-m_f")
for f,v in row["N_by_fb"].items():
    print(f, v["size"], v["c_f"], v["c_f"]-v["size"], "blocker",v["blocker"])
print("distinct_fb",row["distinct_fb_N"],"sum(m_f-1)=",row["N_size"]-row["distinct_fb_N"])
print("c list (fb order):",st["c"])
print("B (S picks desc) first/last:",st["B"][:3],st["B"][-3:])
# dyadic f=18 detail already printed in inspect; recompute empty-in-cell
from cell_lib import dyadicJ
st2=step_stats(dyadicJ(64,5),detail=True)
r=[r for r in st2["rows"] if r["b_next"]==504][0]
print("\ndyadic504 row",{kk:r[kk] for kk in ["i","c_next","P_size","N_size","q","E_i","excess_open","slack_P"]})
for f,v in r["N_by_fb"].items():
    print("f",f,"m",v["size"],"c_f",v["c_f"],"c_f-m",v["c_f"]-v["size"])
