import sys, os, json, time, traceback
_HERE = os.path.dirname(os.path.abspath(__file__))
if _HERE not in sys.path: sys.path.insert(0, _HERE)
import experiments as E

OUT = os.environ.get('CONSTRUCTION_RESULTS', os.path.join(_HERE, 'runs', 'suite-default'))

def configs(group):
    C = []
    if group in ("A", "all"):
        for N0 in [500, 2000, 8000, 32000]:
            C.append((f"A_uniform_interval_N{N0}", {
                'N0': N0, 'seed': 11, 'rule': 'uniform', 'pool': 'int',
                'max_steps': 25, 'alpha_trials': 20, 'targeted_trials': 1}))
    if group in ("B", "all"):
        base = {'N0': 8000, 'seed': 11, 'pool': 'int', 'max_steps': 25,
                'alpha_trials': 20, 'targeted_trials': 1}
        for name, extra in [
            ("uniform", {}),
            ("weighted_g1", {'rule': 'weighted', 'gamma': 1.0}),
            ("weighted_g2", {'rule': 'weighted', 'gamma': 2.0}),
            ("top", {'rule': 'top'}),
            ("block8", {'rule': 'block', 'block_B': 8}),
            ("block32", {'rule': 'block', 'block_B': 32}),
            ("block128", {'rule': 'block', 'block_B': 128}),
            ("periodic16", {'rule': 'periodic', 'period_S': 16}),
            ("periodic64", {'rule': 'periodic', 'period_S': 64}),
            ("periodic256", {'rule': 'periodic', 'period_S': 256}),
            ("periodic1024", {'rule': 'periodic', 'period_S': 1024}),
            ("nested", {'rule': 'nested'}),
            ("fullpool_uniform", {'rule': 'uniform', 'pool': 'full'}),
        ]:
            cfg = dict(base); cfg.update(extra)
            if 'rule' not in cfg:
                cfg['rule'] = 'uniform'
            C.append((f"B_{name}_N8000", cfg))
    if group in ("C", "all"):
        defs = [
            ("interval2000", {'N0': 2000, 'F0': 'interval'}),
            ("perblocks24x8_N6000", {'N0': 6000, 'F0': 'periodic_blocks', 'F0kw': {'period': 24, 'block': 8}}),
            ("perblocks96x32_N6000", {'N0': 6000, 'F0': 'periodic_blocks', 'F0kw': {'period': 96, 'block': 32}}),
            ("clusters40x50gap50", {'N0': 0, 'F0': 'clusters', 'F0kw': {'nclust': 40, 'L': 50, 'gap': 50}}),
            ("clusters100x10gap90", {'N0': 0, 'F0': 'clusters', 'F0kw': {'nclust': 100, 'L': 10, 'gap': 90}}),
            ("randdens_N20000p01", {'N0': 20000, 'F0': 'random_density', 'F0kw': {'p': 0.1}}),
            ("randdens_N200000p001", {'N0': 200000, 'F0': 'random_density', 'F0kw': {'p': 0.01}}),
            ("cantor_k11", {'N0': 0, 'F0': 'cantor', 'F0kw': {'k': 11}}),
            ("cantor_k8", {'N0': 0, 'F0': 'cantor', 'F0kw': {'k': 8}}),
        ]
        for name, extra in defs:
            cfg = {'seed': 12, 'rule': 'uniform', 'pool': 'int', 'max_steps': 20,
                   'alpha_trials': 20, 'targeted_trials': 1}
            cfg.update(extra)
            C.append((f"C_{name}", cfg))
    if group in ("D", "all"):
        C.append(("D_solver_N2000_Atgt30", {
            'N0': 2000, 'seed': 11, 'rule': 'solver_greedy', 'pool': 'int',
            'max_steps': 10, 'alpha_trials': 20, 'targeted_trials': 1, 'A_tgt': 30}))
        C.append(("D_solver_N8000_Atgt45", {
            'N0': 8000, 'seed': 11, 'rule': 'solver_greedy', 'pool': 'int',
            'max_steps': 10, 'alpha_trials': 20, 'targeted_trials': 1, 'A_tgt': 45}))
    if group in ("E", "all"):
        # clique-cover certified bounds, small N, several rules
        for rule, extra in [('uniform', {}), ('top', {}), ('weighted', {'gamma': 1.0}),
                            ('block', {'block_B': 32}), ('periodic', {'period_S': 64})]:
            cfg = {'N0': 2000, 'seed': 13, 'rule': rule, 'pool': 'int', 'max_steps': 4,
                   'alpha_trials': 20, 'targeted_trials': 1,
                   'clique_cover': True, 'clique_cover_max_n': 2500, 'clique_cover_attempts': 3}
            cfg.update(extra)
            C.append((f"E_cover_{rule}_N2000", cfg))
    return C

def main():
    group = sys.argv[1] if len(sys.argv) > 1 else "A"
    os.makedirs(OUT, exist_ok=True)
    only = sys.argv[2] if len(sys.argv) > 2 else None
    for name, cfg in configs(group):
        if only and only not in name:
            continue
        path = os.path.join(OUT, name + ".json")
        if os.path.exists(path):
            print("skip existing", name, flush=True); continue
        print("RUN", name, cfg, flush=True)
        t = time.time()
        try:
            res = E.run_chain(cfg)
            res["wall_seconds"] = time.time() - t
            E.save_run(res, OUT, name)
            summ = [(h.get("step"), h.get("n"), h.get("m_next"), h.get("alpha_lb"),
                     h.get("alpha_ub_cliquecover")) for h in res["history"]]
            print(" DONE", name, "n0=", res["n0"], summ, "sec", round(time.time()-t,1), flush=True)
        except Exception as ex:
            print(" FAIL", name, repr(ex), flush=True)
            traceback.print_exc()
            with open(os.path.join(OUT, name + ".ERROR.txt"), "w") as f:
                f.write(traceback.format_exc())

if __name__ == "__main__":
    main()
