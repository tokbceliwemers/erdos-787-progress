import json, math
d=json.load(open('results/scan_moderate_screen.json'))['layered']
for r in sorted(d,key=lambda r:r['lb']/math.sqrt(r['n']))[:25]:
    print(r['name'], 'n=',r['n'], 'lb=',r['lb'], f"lb/sqrt={r['lb']/math.sqrt(r['n']):.3f}", 'ub=',r['ub_greedy'], f"ub/sqrt={r['ub_over_sqrt']:.3f}")
print('total',len(d))
print('n<=450 lb/sqrt<1.6:',sum(1 for r in d if r['n']<=450 and r['lb']/math.sqrt(r['n'])<1.6))
print('n<=450 lb/sqrt<2.0:',sum(1 for r in d if r['n']<=450 and r['lb']/math.sqrt(r['n'])<2.0))
print('min lb/sqrt overall',min(r['lb']/math.sqrt(r['n']) for r in d))
print('min lb/sqrt n>=150',min((r['lb']/math.sqrt(r['n']),r['name'],r['n'],r['lb']) for r in d if r['n']>=150))
