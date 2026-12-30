"""Boxes touching eps=0 (one side).  At eps=0, 18 of the 19 saturated features have an a-block common to the three wells;
being independent they span ALL triples of forms with common a-block (6+9+3=18).  If the planes S2,S3 meet {y0=0} in independent
directions d2,d3, put n=d2 x d3: the forms (n.a-c_k y0)^2 vanish on the support and lie in the span, and the dual is unique,
so G_k(0) has rank 1.  Hence every Schur complement S w.r.t. a positive pivot has S(0)=0; we prove side*S'>0 on the box."""
from sccert import *
def certify0(dat,side,rho):
    """all eps with 0<side*eps<=rho ; dat is centred at eps=0 """
    e0=arb(0); tau=(arb(0,rho/2)+arb(rho)/2)*side      # hull [0,rho]*side
    perm=dat['perm']; free=dat['free']; e=tau
    v0=[fz(x) if i not in free else arb(x) for i,x in enumerate(dat['v'])]; d=[fz(x) for x in dat['d']]
    x0,J0=jac(v0,free,perm,Ctx(e0),e0); Y=J0.inv(); Y=arb_mat([[mid(Y[i,j]) for j in range(11)] for i in range(11)])
    B=[v0[i]+tau*d[i] for i in range(20)]; eD=D(e,[arb(1)]); cD=Ctx(eD); cb=Ctx(e)
    Ed=eqs([D(B[i],[d[i]]) for i in range(20)],perm,cD,eD)
    z=Y*arb_mat([[x0[k]] for k in range(11)])+Y*arb_mat([[Ed[k].g[0]] for k in range(11)])*tau
    r=(max(up(z[k,0]) for k in range(11))*2+arb(1e-18)).upper(); V=B[:]
    for f in free: V[f]=B[f]+arb(0,r)
    _,Jb=jac(V,free,perm,cb,e); E=arb_mat([[arb(int(i==j)) for j in range(11)] for i in range(11)])-Y*Jb
    if not inner(z,E,r): return False,'krawczyk'
    # derivative of the branch: fixed components move with slope d, free ones by implicit differentiation
    Ed=eqs([D(V[i],[d[i] if i not in free else arb(0)]) for i in range(20)],perm,cD,eD)
    dv=psolve(Jb,arb_mat([[-x.g[0]] for x in Ed]),11)
    if dv is None: return False,'dv'
    g=d[:]
    for f,x in zip(free,dv): g[f]=x
    VD=[D(V[i],[g[i]]) for i in range(20)]; o=lambda i,j:D(arb(int(i==j)),[arb(0)])
    G=lambda x,y,k:[(lambda q:q if isinstance(q,D) else D(q,[arb(0)]))(bil(f,x,y)) if f else D(arb(0),[arb(0)]) for f in cD.S[k]]
    E4=[[o(i,j) for j in I4] for i in I4]; y=VD[0:4]; c1=[E4[i] for i in dat['c1']]; cs=COL(VD,perm)
    planes=[(cs[1][0],cs[2][0],perm[1],dat['c2']),(cs[3][0],cs[4][0],perm[2],dat['c3'])]; rows=[G(b,y,perm[0]) for b in c1+[y]]
    for a,b,k,c in planes:
        e1,e2=E4[c[0]],E4[c[1]]; rows+=[G(a,a,k),G(a,b,k),G(b,b,k),G(e1,a,k),G(e2,a,k),G(e1,b,k),G(e2,b,k)]
    rows=[[x*(1/arb(max(1e-30,max(float(up(x.v)) for x in R)))) for x in R] for R in rows]
    nz=dat['nz']; oth=[i for i in range(19) if i!=nz]; sg=arb(dat['sg'])
    A=arb_mat([[R[i].v for i in oth] for R in rows]); s=psolve(A,arb_mat([[-R[nz].v*sg] for R in rows]),18)
    if s is None: return False,'dual'
    ds=psolve(A,arb_mat([[-R[nz].g[0]*sg-sum((R[i].g[0]*x for i,x in zip(oth,s)),arb(0))] for R in rows]),18)
    sol=[None]*19; sol[nz]=D(sg,[arb(0)])
    for i,x,q in zip(oth,s,ds): sol[i]=D(x,[q])
    form=lambda x,yy,k:sum((p*h for p,h in zip(G(x,yy,k),sol)),D(arb(0),[arb(0)]))
    def schur(vs,k):           # vs[0]=pivot direction; Schur complement S(eps), S(0)=0; need side*S'>0 on the box
        M=[[form(a,b,k) for b in vs] for a in vs]; n=len(vs)
        if not M[0][0].v>0: return False
        iv=1/M[0][0].v; inv=D(iv,[-M[0][0].g[0]*iv*iv])
        return ldl_pos([[(M[i][j]-M[i][0]*M[0][j]*inv).g[0]*side for j in range(1,n)] for i in range(1,n)])
    if not schur(c1,perm[0]): return False,'G1'
    for a,b,k,c in planes:
        if not schur([E4[c[0]],E4[c[1]]],k): return False,'Gj'
    # exact degeneracy at eps=0: common a-block, y0-components not all zero, directions d2,d3 independent
    cz=Ctx(arb(0)).S
    blk=lambda k,r:sorted((i,j,str(c)) for i,j,c in cz[k][r] if i>0 and j>0 and c!=0)
    if not all(blk(0,r)==blk(1,r)==blk(2,r) for r in range(19) if r!=9): return False,'a-block'
    ds=[[a[i].v*b[0].v-b[i].v*a[0].v for i in (1,2,3)] for a,b,_,_ in planes]
    from cert import cross
    cr=cross(*ds)
    if not (abs(V[0])>0 and any(abs(x)>0 for x in cr)): return False,'degeneracy'
    if not all(abs(a[0].v)>0 or abs(b[0].v)>0 for a,b,_,_ in planes): return False,'y0'
    return rest(dat,VD,cs,planes,sol,form,cb,e,perm)
def rest(dat,VD,cs,planes,sol,form,cb,e,perm):
    det=lambda vs:arb_mat([[q.v for q in x] for x in vs]).det(); E4=[[D(arb(int(i==j)),[arb(0)]) for j in I4] for i in I4]
    if not abs(det([E4[i] for i in dat['c1']]+[VD[0:4]]))>0: return False,'basis1'
    for a,b,k,c in planes:
        vs=[E4[c[0]],E4[c[1]]]
        if not abs(det(vs+[a,b]))>0: return False,'basis'
    V=[x.v for x in VD]; y=V[:4]; pv=[fz(x,12) for x in dat['p']]; qv=[fz(x,12) for x in dat['q']]
    X,C,W,_=cb.X[perm[0]]; w=bil(W,y,y)
    if not w>0: return False,'w'
    A=[[bil(X[a][b],y,y)/w for b in I3] for a in I3]; dot=lambda m:sum((pv[a]*m[a][b]*qv[b] for a in I3 for b in I3),arb(0)); dA=dot(cof(A))
    lev=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
    L=[[sum((pv[a]*qv[b]*A[i][k]*(lev(a,i,j)*lev(b,k,l)) for a in I3 for b in I3 for i in I3 for k in I3 if lev(a,i,j)*lev(b,k,l)),arb(0)) for l in I3] for j in I3]
    def sep(x,yv,k):
        X,C,W,_=cb.X[k]
        return dA*bil(W,x,yv)+sum((pv[a]*qv[b]*bil(C[a][b],x,yv)-L[a][b]*bil(X[a][b],x,yv) for a in I3 for b in I3),arb(0))
    for a,b,k,c in planes:
        a=[q.v for q in a]; b=[q.v for q in b]
        if not ldl_pos([[sep(a,a,k),sep(a,b,k)],[sep(a,b,k),sep(b,b,k)]]): return False,'separation'
    F,_,_,_=moments(V,perm,cb); i=perm[0]; n2=sum((F[a][i]*F[a][i] for a in I3),arb(0)); g=2*F[i][i]+e*n2
    if not (abs(g)>0 and abs(2+e-g)>0): return False,'norm'
    return True,'ok'
