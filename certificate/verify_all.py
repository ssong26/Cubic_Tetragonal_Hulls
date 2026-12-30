"""python3 verify_all.py PART NPARTS   (or: python3 verify_all.py cover)
Verifies every box and, with `cover`, that the boxes cover (0,inf) minus {1} exactly (rational arithmetic)."""
import sys,json,time,os
from flint import fmpq
H=os.path.dirname(os.path.abspath(__file__)); Q=lambda x:fmpq(*float(x).as_integer_ratio()); R40=lambda x:fmpq(int(round(x*2**40)),2**40)
LO,HI,EP=fmpq(1,10000),fmpq(59,100000),fmpq(2,10000)
B=[json.loads(l) for l in open(H+'/boxes.jsonl')]
def wellformed(d): return sorted(d['perm'])==[0,1,2] and len(set(d['free']))==11 and all(f in range(20) for f in d['free']) and len(d['v'])==len(d['d'])==20
def interval(d):
    r=Q(d['rho'])
    if d['kind']=='eps': c=1+Q(d['e']); return c-r,c+r
    c=R40(d['t'] if d['kind']=='t' else d['s'])
    if d['kind']=='large':
        if not c-r>0: sys.exit('bad box')
        return 1/(c+r),1/(c-r)
    return c-r,c+r
if sys.argv[1]=='cover':
    I=sorted(interval(d) for d in B); ok=True
    ok&=not any(a<=1<=b for a,b in I)
    for a,b in ((LO,1-EP),(1+EP,1/HI)):
        cur=a
        for x,y in I:
            if x<=cur<y: cur=y
        ok&=cur>=b
    print('cover (0,inf)-{1}:',ok,'| boxes',len(B)); sys.exit(0 if ok else 1)
k,n=int(sys.argv[1]),int(sys.argv[2])
if not 0<=k<n: sys.exit('need 0<=PART<NPARTS')
import certi,sccert,endcert; from flint import ctx; ctx.prec=100; T=time.time(); bad=0; m=0
for d in B[k::n]:
    f={'t':lambda:certi.certify(d,d['t'],d['rho']),'eps':lambda:sccert.certify(d,d['e'],d['rho']),'small':lambda:endcert.certify(d,d['s'],d['rho'],'small'),'large':lambda:endcert.certify(d,d['s'],d['rho'],'large')}[d['kind']]
    try: ok,w=f() if wellformed(d) else (False,'data')
    except (ZeroDivisionError,ValueError,IndexError) as x: ok,w=False,repr(x)
    m+=1
    if not ok: bad+=1; print('FAIL',d['kind'],d.get('t',d.get('e',d.get('s'))),d['rho'],w,flush=True)
print('part',k,'boxes',m,'bad',bad,'sec',round(time.time()-T))
if k==0:
    S=json.load(open(H+'/special.json')); import sc0,sm0,chain; ctx.prec=100
    if not all(wellformed(x) for x in S.values()): sys.exit('bad data')
    r=chain.run(S['tinf'],[1e-5*j for j in range(1,61)])
    for name,res in (('0<eps<=2e-4',sc0.certify0(S['zero_pos'],1,2.0001e-4)),('-2e-4<=eps<0',sc0.certify0(S['zero_neg'],-1,2.0001e-4)),('0<t<=1e-4',sm0.certify_small(S['tzero'],1.0001e-4)),('t>=1/(6e-4)',(r[0] and Q(r[2])>=fmpq(6,10000),r[1]))):
        print(name,res); bad+=res[0] is not True
print('RESULT part',k,'of',n,'ok' if bad==0 else 'FAILED'); sys.exit(1 if bad else 0)
