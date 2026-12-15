import sys, time, json
sys.path.insert(0, r"scripts")
from chains2 import run_chain
S = json.load(open(r"results\search_results2.json"))
for uname, n in [("SYM64", 32), ("SYM64", 64)]:
    host = S['universes'][uname]['per_n'][str(n)]['best']['host']
    print(uname, n, host, flush=True)
    for strat in ['uniform', 'topm', 'greedy_hitting']:
        t0 = time.time()
        ch = run_chain(host, 'test', strat, seed=5, do_opt_ref=False)
        steps = [(s.get('a_i'), s.get('a_method'), s.get('terminal_cost')) for s in ch['steps']]
        print(strat, 'K', ch['K_including_terminal'], 'exact', ch['K_is_exact'], steps, round(time.time()-t0,1), 's', flush=True)
