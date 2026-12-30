import json
from box import *
L=[json.loads(l) for l in open('../certificate/boxes.jsonl')][::97]
rng=np.random.default_rng(1)
for kind in('small','t','eps','large'):
    g=[b for b in L if b['kind']==kind] or [json.loads(l) for l in open('../certificate/boxes.jsonl') if '"%s"'%kind in l[:30]][:10]; g=[dict(b,rho=b['rho']/2) for b in g][:100]
    def pas(h): 
        with np.errstate(all='ignore'): r=certify(kind,h)
        a=np.ones(len(h),bool)
        for o in r.values(): a&=o
        return int(a.sum()),len(h),{k:int((~o).sum()) for k,o in r.items() if (~o).any()}
    print(kind,'orig',pas(g)); print('  p -> -p',pas([dict(b,p=[-x for x in b['p']]) for b in g])); print('  random p',pas([dict(b,p=list(rng.normal(size=3))) for b in g])); print('  perturbed v 0.05',pas([dict(b,v=[x+.05*rng.normal() for x in b['v']]) for b in g]))
