"""Interval-in-t version of cert.py. Box t = t0+tau, |tau|<=rho; base path v(tau)=v0+tau*d (d = tangent).
Same mathematics as cert.py; every quantity is a D (value over the box + derivative enclosure in tau) is NOT used:
we use centred forms  g(tau) in g(0)+tau*g'(box)  through forward AD for the residual, and preconditioned linear solves."""
import json,sys
from flint import arb,arb_mat,fmpq,ctx
import cert
from cert import D,eqs,primal,polar,cof,ucol,ccol,ldl_pos,I3,I4
ctx.prec=100
def mid(x): return arb(x.mid())
def up(x): return abs(x).upper()                        # exact arb, a true upper bound of |x| (no conversion to float)
def usum(L):                                            # upper bound of a sum of bounds, rounded up in ball arithmetic
    s=arb(0)
    for x in L: s=(s+x).upper()
    return s
def inner(z,E,r): return all(up(z[k,0])+usum(up(E[k,j]) for j in range(11))*r<r for k in range(11))   # certified comparison
def psolve(A,b,n):                       # rigorous: approximate inverse + Neumann (enclosure of A^{-1} b)
    Am=arb_mat([[mid(A[i,j]) for j in range(n)] for i in range(n)]); Y=Am.inv(); Y=arb_mat([[mid(Y[i,j]) for j in range(n)] for i in range(n)])
    E=arb_mat([[arb(int(i==j)) for j in range(n)] for i in range(n)])-Y*A
    nE=max(usum(up(E[i,j]) for j in range(n)) for i in range(n))
    if not nE<0.9: return None
    x0=Am.solve(arb_mat([[mid(b[i,0])] for i in range(n)])); x0=arb_mat([[mid(x0[i,0])] for i in range(n)])
    r=Y*(b-A*x0); m=(max(up(r[i,0]) for i in range(n))/(1-nE)).upper()
    # x-x0 = r + E(x-x0)
    return [x0[i,0]+r[i,0]+arb(0,(usum(up(E[i,j]) for j in range(n))*m).upper()) for i in range(n)]
class T(D): pass
def eqs_t(V,perm,t): return eqs(V,perm,t)
def certify(dat,t0,rho):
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
    pv=[arb(fmpq(int(round(x*4096)),4096)) for x in dat['p']]; qv=[arb(fmpq(int(round(x*4096)),4096)) for x in dat['q']]
    yy=dot4(y,y); PA=polar(y,y); uA=ucol(perm[0],t); A1=[[PA[a][b]*uA[b]/yy for b in I3] for a in I3]; cA=cof(A1)
    dot=lambda m:sum((pv[a]*m[a][b]*qv[b] for a in I3 for b in I3),arb(0))
    eps=lambda i,j,k:(i-j)*(j-k)*(k-i)//2
    # polar form of p.cof(X)q : sum eps_aij eps_bkl p_a q_b A_ik Y_jl
    L=[[sum((pv[a]*qv[b]*A1[i][k]*(eps(a,i,j)*eps(b,k,l)) for a in I3 for b in I3 for i in I3 for k in I3 if eps(a,i,j)*eps(b,k,l)),arb(0)) for l in I3] for j in I3]
    def sep(x,yv,k):
        P=polar(x,yv); u=ucol(k,t); c=ccol(k,t)
        return dot(cA)*dot4(x,yv)+dot([[P[a][b]*c[b] for b in I3] for a in I3])-sum((L[a][b]*P[a][b]*u[b] for a in I3 for b in I3),arb(0))
    for a,b,k,c in planes:
        if not ldl_pos([[sep(a,a,k),sep(a,b,k)],[sep(a,b,k),sep(b,b,k)]]): return False,'separation'
    nn=sum((F[a][perm[0]]*F[a][perm[0]] for a in I3),arb(0))
    if not (abs(nn-1)>0 and abs(nn-t*t)>0): return False,'norm'
    return True,'ok'
