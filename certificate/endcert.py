"""Interval-in-t version of cert.py. Box t = t0+tau, |tau|<=rho; base path v(tau)=v0+tau*d (d = tangent).
Same mathematics as cert.py; every quantity is a D (value over the box + derivative enclosure in tau) is NOT used:
we use centred forms  g(tau) in g(0)+tau*g'(box)  through forward AD for the residual, and preconditioned linear solves."""
import json,sys
from flint import arb,arb_mat,fmpq,ctx
import cert
from cert import D,eqs,primal,polar,cof,ucol,ccol,ldl_pos,I3,I4
ctx.prec=100
def mid(x): return arb(x.mid())
from certi import up,usum,inner,psolve
class T(D): pass
def eqs_t(V,perm,t): return eqs(V,perm,t)
def certify(dat,t0,rho,mode='small',nosep=False):
    perm=dat['perm']; free=dat['free']; n=20
    dy=lambda x:arb(fmpq(int(round(x*2**50)),2**50))
    v0=[dy(x) for x in dat['v']]; d=[dy(x) for x in dat['d']]; t0=arb(fmpq(int(round(t0*2**40)),2**40)); tau=arb(0,rho)
    def jac(v,tt):
        V=[D(v[i],[arb(int(i==f)) for f in free]) for i in range(n)]; E=eqs(V,perm,tt); return [e.v for e in E],arb_mat([e.g for e in E])
    for _ in range(3):
        e,J=jac(v0,t0); dx=J.solve(arb_mat([[x] for x in e]))
        for k,f in enumerate(free): v0[f]=mid(v0[f]-dx[k,0])
    e0,J0=jac(v0,t0); Y=J0.inv(); Y=arb_mat([[mid(Y[i,j]) for j in range(11)] for i in range(11)])
    B=[v0[i]+tau*d[i] for i in range(n)]
    # residual along the base path: e(0)+tau*de/dtau(box);  t enters eqs through ucol/ccol -> pass t as D
    tb=D(t0+tau,[arb(1)]); VB=[D(B[i],[d[i]]) for i in range(n)]
    Ed=eqs(VB,perm,tb); z=Y*arb_mat([[e0[k]] for k in range(11)])+Y*arb_mat([[Ed[k].g[0]] for k in range(11)])*tau
    r=(max(up(z[k,0]) for k in range(11))*2+arb(1e-25)).upper()
    V=B[:]
    for f in free: V[f]=B[f]+arb(0,r)
    t=t0+tau; _,Jb=jac(V,t)
    E=arb_mat([[arb(int(i==j)) for j in range(11)] for i in range(11)])-Y*Jb
    if not inner(z,E,r): return False,'krawczyk'
    cols,F,C,w=primal(V,perm,t)
    def Grow(x,y,k):
        P=polar(x,y); u=ucol(k,t); c=ccol(k,t)
        return [P[a][b]*u[b] for a in I3 for b in I3]+[P[a][b]*c[b] for a in I3 for b in I3]+[-sum((x[i]*y[i] for i in I4),arb(0))]
    E4=[[arb(int(i==j)) for j in I4] for i in I4]; y=cols[0][0]; c1=[E4[i] for i in dat['c1']]
    rows=[Grow(b,y,perm[0]) for b in c1+[y]]
    planes=[(cols[1][0],cols[2][0],perm[1],dat['c2']),(cols[3][0],cols[4][0],perm[2],dat['c3'])]
    for a,b,k,c in planes:
        e1,e2=E4[c[0]],E4[c[1]]; rows+=[Grow(a,a,k),Grow(a,b,k),Grow(b,b,k),Grow(e1,a,k),Grow(e2,a,k),Grow(e1,b,k),Grow(e2,b,k)]
    # row scaling
    sc=[1/max(1e-30,max(float(up(x)) for x in r)) for r in rows]; rows=[[x*arb(s) for x in r] for r,s in zip(rows,sc)]
    s=psolve(arb_mat([r[:18] for r in rows]),arb_mat([[-r[18]] for r in rows]),18)
    if s is None: return False,'dual'
    sol=s+[arb(1)]
    form=lambda x,yy,k:sum((g*h for g,h in zip(Grow(x,yy,k),sol)),arb(0))
    pos=lambda vecs,k:ldl_pos([[-form(a,b,k) for b in vecs] for a in vecs])
    det=lambda vs:arb_mat([list(x) for x in vs]).det()
    if not abs(det(c1+[y]))>0: return False,'basis1'
    if not pos(c1,perm[0]): return False,'G1'
    dot4=lambda a,b:sum((p*q for p,q in zip(a,b)),arb(0))
    for a,b,k,c in planes:
        if not abs(det([E4[c[0]],E4[c[1]],a,b]))>0: return False,'basis'
        if not pos([E4[c[0]],E4[c[1]]],k): return False,'Gj'
    R1=[[a_/dot4(y,y) for a_ in r_] for r_ in polar(y,y)]; i=perm[0]; col=lambda M,j:[M[a][j] for a in I3]
    pv=[arb(fmpq(int(round(x*2**24)),2**24)) for x in dat['p']]; ka=[arb(fmpq(int(round(x*2**24)),2**24)) for x in dat['q']]
    d3=lambda p,q:p[0]*q[0]+p[1]*q[1]+p[2]*q[2]
    from cert import cross
    if mode=='small': XU,CU=ucol,ccol                  # X=R diag(t,1,1), cof X=R diag(1,t,t)
    else: XU,CU=ccol,ucol                              # s=1/t: X^=X/t=R diag(1,s,s), cof X^ = s R diag(s,1,1)
    A=[[R1[a][b]*XU(i,t)[b] for b in I3] for a in I3]
    def sep(x,yv,k):
        P=polar(x,yv); X=[[P[a][b]*XU(k,t)[b] for b in I3] for a in I3]; C=[[P[a][b]*CU(k,t)[b] for b in I3] for a in I3]; w=dot4(x,yv); r=arb(0)
        for j in I3:                                   # column j of cof(A-X) = cof A - mixed + cof X
            j1,j2=(j+1)%3,(j+2)%3; cA=[R1[a][j]*CU(i,t)[j]*w for a in I3]; cX=col(C,j)
            if mode=='small': mx=[g+h for g,h in zip(cross(col(A,j1),col(X,j2)),cross(col(X,j1),col(A,j2)))]; r=r+ka[j]*(d3(pv,cA)+d3(pv,cX)-d3(pv,mx))
            elif j==i: mx=[g+h for g,h in zip(cross(col(R1,j1),col(X,j2)),cross(col(X,j1),col(R1,j2)))]; r=r+ka[j]*(d3(pv,cA)+d3(pv,cX)-d3(pv,mx))   # divided by s
            else: mx=[g+h for g,h in zip(cross(col(A,j1),col(X,j2)),cross(col(X,j1),col(A,j2)))]; r=r+ka[j]*(t*(d3(pv,cA)+d3(pv,cX))-d3(pv,mx))       # q_j = s*ka_j, divided by s
        return r
    if not nosep:
      for a,b,k,c in planes:
        if not ldl_pos([[sep(a,a,k),sep(a,b,k)],[sep(a,b,k),sep(b,b,k)]]): return False,'separation'
    M=F if mode=='small' else C; nn=sum((M[a][i]*M[a][i] for a in I3),arb(0))
    if not (abs(nn-1)>0 and abs(nn-t*t)>0): return False,'norm'
    return True,'ok'
def dualcheck(V,t,dat,mode='large'):
    perm=dat['perm']
    cols,F,C,w=primal(V,perm,t)
    def Grow(x,y,k):
        P=polar(x,y); u=ucol(k,t); c=ccol(k,t)
        return [P[a][b]*u[b] for a in I3 for b in I3]+[P[a][b]*c[b] for a in I3 for b in I3]+[-sum((x[i]*y[i] for i in I4),arb(0))]
    E4=[[arb(int(i==j)) for j in I4] for i in I4]; y=cols[0][0]; c1=[E4[i] for i in dat['c1']]
    rows=[Grow(b,y,perm[0]) for b in c1+[y]]
    planes=[(cols[1][0],cols[2][0],perm[1],dat['c2']),(cols[3][0],cols[4][0],perm[2],dat['c3'])]
    for a,b,k,c in planes:
        e1,e2=E4[c[0]],E4[c[1]]; rows+=[Grow(a,a,k),Grow(a,b,k),Grow(b,b,k),Grow(e1,a,k),Grow(e2,a,k),Grow(e1,b,k),Grow(e2,b,k)]
    # row scaling
    sc=[1/max(1e-30,max(float(up(x)) for x in r)) for r in rows]; rows=[[x*arb(s) for x in r] for r,s in zip(rows,sc)]
    s=psolve(arb_mat([r[:18] for r in rows]),arb_mat([[-r[18]] for r in rows]),18)
    if s is None: return False,'dual'
    sol=s+[arb(1)]
    form=lambda x,yy,k:sum((g*h for g,h in zip(Grow(x,yy,k),sol)),arb(0))
    pos=lambda vecs,k:ldl_pos([[-form(a,b,k) for b in vecs] for a in vecs])
    det=lambda vs:arb_mat([list(x) for x in vs]).det()
    if not abs(det(c1+[y]))>0: return False,'basis1'
    if not pos(c1,perm[0]): return False,'G1'
    dot4=lambda a,b:sum((p*q for p,q in zip(a,b)),arb(0))
    for a,b,k,c in planes:
        if not abs(det([E4[c[0]],E4[c[1]],a,b]))>0: return False,'basis'
        if not pos([E4[c[0]],E4[c[1]]],k): return False,'Gj'
    i=perm[0]; M=C if mode=='large' else F; nn=sum((M[a][i]*M[a][i] for a in I3),arb(0))
    if not (abs(nn-1)>0 and abs(nn-t*t)>0): return False,'norm'
    return True,'ok'
