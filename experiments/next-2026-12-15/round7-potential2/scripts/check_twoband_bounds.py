import json
d=json.load(open('results/twoband_scan.json'))
for r in d:
    if r['name'] in ('two_fullX_Zrand20','two_fullX_Zrand50','two_fullX_Zrand100'):
        print(r)
