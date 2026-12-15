import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from greedy_potential import profile, dyadicJ
R4 = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "..", "round4-pos-lower")
hosts = {}
hosts["dyadic64,5"] = dyadicJ(64, 5)
hosts["dyadic40,3"] = dyadicJ(40, 3)
hosts["interval200"] = list(range(1, 201))
hill = json.load(open(os.path.normpath(os.path.join(R4, "instances", "hillU_ratio_host.json"))))
hosts["hillU"] = hill["A"]
for lab, A in hosts.items():
    p = profile(A)
    print("==", lab, "n", p["n"], "k", p["k"], "t1", p["t1_topband"])
    print(" i    b_i   U_i  R_i   S_i   P_i slack gap_i q_i  dP  4i")
    B,U,R,S,slack,gaps,q = p["B"],p["U"],p["R"],p["S"],p["slack"],p["gaps"],p["q_earlier_ge2"]
    for i in range(len(B)):
        im=i+1
        dP = (S[i]+R[i]-(S[i-1]+R[i-1])) if i>0 else 0
        g = gaps[i] if i < len(gaps) else -1
        print(f"{im:3d} {B[i]:6d} {U[i]:4d} {R[i]:4d} {S[i]:5d} {S[i]+R[i]:5d} {slack[i]:6d} {g:4d} {q[i]:3d} {dP:4d} {4*(im-1) if i>0 else 0:4d}")
    # transitions where dP > 4(i-1) i.e. per-step C=2 fails
    print(" per-step violations (dP > 4i_prev):")
    for i in range(1, len(B)):
        dP = (S[i]+R[i]-(S[i-1]+R[i-1]))
        if dP > 4*i:
            print(f"  i={i}->{i+1} dP={dP} bound={4*i} excess_step={dP-4*i} U={U[i]} gap={gaps[i-1]} slack_prev={slack[i-1]} slack={slack[i]} q={q[i]}")
