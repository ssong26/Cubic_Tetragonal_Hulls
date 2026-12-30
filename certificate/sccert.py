from sc import *
from certi import psolve,mid,up,inner
fz=lambda x,b=40:arb(fmpq(int(round(x*2**b)),2**b))
def jac(v,cols,perm,cx,e):
    n=len(cols); V=[D(v[i],[arb(int(i==f)) for f in cols]) for i in range(20)]; E=eqs(V,perm,cx,e); return [x.v for x in E],arb_mat([x.g for x in E])
def certify(dat,e0,rho,vmid=None):
    """proves the claim for every eps in [e0-rho,e0+rho], eps != 0 (e0, rho floats = exact dyadics)"""
    perm=dat['perm']; free=dat['free']; e0=arb(e0); tau=arb(0,rho); e=e0+tau
    v0=[fz(x) if i not in free else arb(x) for i,x in enumerate(dat['v'])]; d=[fz(x) for x in dat['d']]
    c0=Ctx(e0); cb=Ctx(e)
    x0,J0=jac(v0,free,perm,c0,e0); Y=J0.inv(); Y=arb_mat([[mid(Y[i,j]) for j in range(11)] for i in range(11)])
    B=[v0[i]+tau*d[i] for i in range(20)]
    eD=D(e,[arb(1)]); Ed=eqs([D(B[i],[d[i]]) for i in range(20)],perm,Ctx(eD),eD)
    z=Y*arb_mat([[x0[k]] for k in range(11)])+Y*arb_mat([[Ed[k].g[0]] for k in range(11)])*tau
    r=(max(up(z[k,0]) for k in range(11))*2+arb(1e-18)).upper()
    V=B[:]
    for f in free: V[f]=B[f]+arb(0,r)
    _,Jb=jac(V,free,perm,cb,e); E=arb_mat([[arb(int(i==j)) for j in range(11)] for i in range(11)])-Y*Jb
    if not inner(z,E,r): return False,'krawczyk'
    G=lambda x,y,k:[bil(f,x,y) for f in cb.S[k]]
    E4=[[arb(int(i==j)) for j in I4] for i in I4]; y=V[0:4]; c1=[E4[i] for i in dat['c1']]
    cs=COL(V,perm); planes=[(cs[1][0],cs[2][0],perm[1],dat['c2']),(cs[3][0],cs[4][0],perm[2],dat['c3'])]
    rows=[G(b,y,perm[0]) for b in c1+[y]]
    for a,b,k,c in planes:
        e1,e2=E4[c[0]],E4[c[1]]; rows+=[G(a,a,k),G(a,b,k),G(b,b,k),G(e1,a,k),G(e2,a,k),G(e1,b,k),G(e2,b,k)]
    rows=[[x*(1/arb(max(1e-30,max(float(up(x)) for x in R)))) for x in R] for R in rows]
    # normalise the coefficient number dat['nz'] of the dual to dat['sg'] = +-1
    nz=dat['nz']; oth=[i for i in range(19) if i!=nz]; sg=arb(dat['sg'])
    s=psolve(arb_mat([[R[i] for i in oth] for R in rows]),arb_mat([[-R[nz]*sg] for R in rows]),18)
    if s is None: return False,'dual'
    sol=[None]*19; sol[nz]=sg
    for i,x in zip(oth,s): sol[i]=x
    form=lambda x,yy,k:sum((g*h for g,h in zip(G(x,yy,k),sol)),arb(0))     # f>=0 on wells, 0 on S
    pos=lambda vs,k:ldl_pos([[form(a,b,k) for b in vs] for a in vs])
    det=lambda vs:arb_mat([list(x) for x in vs]).det()
    if not abs(det(c1+[y]))>0: return False,'basis1'
    if not pos(c1,perm[0]): return False,'G1'
    for a,b,k,c in planes:
        if not abs(det([E4[c[0]],E4[c[1]],a,b]))>0: return False,'basis'
        if not pos([E4[c[0]],E4[c[1]]],k): return False,'Gj'
    # separation p.cof(A1'-Y')q>0 on both circles (A1'=(A1-1)/eps etc.)
    pv=[fz(x,12) for x in dat['p']]; qv=[fz(x,12) for x in dat['q']]
    X,C,W,_=cb.X[perm[0]]; w=bil(W,y,y)
    if not w>0: return False,'w'
    A=[[bil(X[a][b],y,y)/w for b in I3] for a in I3]; cA=cof(A)
    dot=lambda m:sum((pv[a]*m[a][b]*qv[b] for a in I3 for b in I3),arb(0)); dA=dot(cA)
    lev=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
    L=[[sum((pv[a]*qv[b]*A[i][k]*(lev(a,i,j)*lev(b,k,l)) for a in I3 for b in I3 for i in I3 for k in I3 if lev(a,i,j)*lev(b,k,l)),arb(0)) for l in I3] for j in I3]
    def sep(x,yv,k):
        X,C,W,_=cb.X[k]
        return dA*bil(W,x,yv)+sum((pv[a]*qv[b]*bil(C[a][b],x,yv)-L[a][b]*bil(X[a][b],x,yv) for a in I3 for b in I3),arb(0))
    for a,b,k,c in planes:
        if not ldl_pos([[sep(a,a,k),sep(a,b,k)],[sep(a,b,k),sep(b,b,k)]]): return False,'separation'
    # |F e_i|^2-1 = eps*(2F'_ii+eps|F'e_i|^2),  t^2-|F e_i|^2 = eps*(2+eps-2F'_ii-eps|F'e_i|^2), i=perm[0]
    F,_,_,_=moments(V,perm,cb); i=perm[0]; n2=sum((F[a][i]*F[a][i] for a in I3),arb(0)); g=2*F[i][i]+e*n2
    if not (abs(g)>0 and abs(2+e-g)>0): return False,'norm'
    return True,'ok'
