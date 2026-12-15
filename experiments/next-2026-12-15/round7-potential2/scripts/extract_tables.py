import json
d=json.load(open('results/potentials_fit.json'))
for r in d:
    print(r['name'], 'succ/Ck2=%.3f'%(r['distinct_succ_over_Ck2'] or -1), 'diffs/Ck2=', (round(r['diffs_over_Ck2'],2) if r['diffs_over_Ck2'] else None), 'depthw/Ck2=%.3f'%r['depth_weighted_over_Ck2'], 'ent=%.1f'%r['entropy'], 'ent/(klogk)=%.3f'%r['entropy_over_klogk'], 'wrank=%.1f'%r['raw_values']['w_rank'], 'wrank2/Ck2=%.4f'%r['w_rank2_over_Ck2'])
