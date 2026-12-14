import sys, os, time, traceback
sys.path.insert(0, r'C:\Users\skaya\Desktop\temp\787-asymptotic-next\construction')
import experiments as E
OUT = r'C:\Users\skaya\Desktop\temp\787-asymptotic-next\construction\results'
configs = [
    ("X_solver_cantor_k11_Atgt80", {'N0': 0, 'seed': 12, 'rule': 'solver_greedy', 'pool': 'int',
                                    'max_steps': 3, 'alpha_trials': 15, 'targeted_trials': 1,
                                    'F0': 'cantor', 'F0kw': {'k': 11}, 'A_tgt': 80}),
    ("X_solver_randdens200k_p001_Atgt200", {'N0': 200000, 'seed': 12, 'rule': 'solver_greedy', 'pool': 'int',
                                            'max_steps': 3, 'alpha_trials': 15, 'targeted_trials': 1,
                                            'F0': 'random_density', 'F0kw': {'p': 0.01}, 'A_tgt': 200}),
    ("X_solver_interval8000_Atgt30_repeat", {'N0': 8000, 'seed': 11, 'rule': 'solver_greedy', 'pool': 'int',
                                             'max_steps': 4, 'alpha_trials': 25, 'targeted_trials': 2, 'A_tgt': 30}),
]
for name, cfg in configs:
    path = os.path.join(OUT, name + ".json")
    if os.path.exists(path):
        print("skip", name, flush=True); continue
    print("RUN", name, flush=True)
    t = time.time()
    try:
        res = E.run_chain(cfg); res["wall_seconds"] = time.time() - t
        E.save_run(res, OUT, name)
        print(" DONE", name, [(h.get("step"), h.get("n"), h.get("m_next"), h.get("alpha_lb")) for h in res["history"]], round(time.time()-t,1), flush=True)
    except Exception:
        traceback.print_exc()
        with open(os.path.join(OUT, name + ".ERROR.txt"), "w") as f:
            f.write(traceback.format_exc())
