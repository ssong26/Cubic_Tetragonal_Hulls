"""Rigorous (ball arithmetic, python-flint/arb) certificate that K^qc != K^pc for
K = U SO(3)U_i, U_1=diag(t,1,1), U_2=diag(1,t,1), U_3=diag(1,1,t), at a given rational t.
Input: json with floating v0 (y:4, Y2:4x2, Y3:4x2), perm, p,q.  Everything that matters is re-proved here.
 (1) Krawczyk: exact v near v0 with  sum P_i cof U_i = cof F, det F = t, total weight 1  => F in K^pc
 (2) polyaffine f(X)=A:X+B:cof X-c with G_i psd, ker G_1=span y, ker G_j=span Y_j  => any polyconvex measure of F lives on S
 (3) a.cof(A1-Y)b > 0 on both circles (2x2 quadratic forms positive definite)
 (4) F not in hull of wells 2,3 only, F != A1."""
import sys,json
from flint import arb,arb_mat,fmpq,ctx
ctx.prec=200
I4=range(4); I3=range(3)
def Mq():
    T=[]
    def e(s): return [(c,i,j) for c,i,j in s]
    return [[ [(1,0,0),(1,1,1),(-1,2,2),(-1,3,3)], [(2,1,2),(-2,0,3)], [(2,1,3),(2,0,2)] ],
            [ [(2,1,2),(2,0,3)], [(1,0,0),(-1,1,1),(1,2,2),(-1,3,3)], [(2,2,3),(-2,0,1)] ],
            [ [(2,1,3),(-2,0,2)], [(2,2,3),(2,0,1)], [(1,0,0),(-1,1,1),(-1,2,2),(1,3,3)] ]]
Q=Mq()
class D:                       # forward-mode AD over arb
    __slots__=('v','g')
    def __init__(s,v,g): s.v=v; s.g=g
    def __add__(a,b):
        if not isinstance(b,D): return D(a.v+b,a.g)
        return D(a.v+b.v,[x+y for x,y in zip(a.g,b.g)])
    __radd__=__add__
    def __neg__(a): return D(-a.v,[-x for x in a.g])
    def __sub__(a,b): return a+(-b)
    def __mul__(a,b):
        if not isinstance(b,D): return D(a.v*b,[x*b for x in a.g])
        return D(a.v*b.v,[a.v*y+b.v*x for x,y in zip(a.g,b.g)])
    __rmul__=__mul__
def polar(y,z):                # 3x3 bilinear R(y,z), R(y,y)=|y|^2 rotation
    return [[sum((c*(y[i]*z[j]+y[j]*z[i]) for c,i,j in Q[a][b]),0*y[0])*arb(fmpq(1,2)) for b in I3] for a in I3]
def cross(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def cof(F): return [cross(F[1],F[2]),cross(F[2],F[0]),cross(F[0],F[1])]
def ucol(k,t): return [t if j==k else arb(1) for j in I3]
def ccol(k,t): return [arb(1) if j==k else t for j in I3]
def primal(v,perm,t):
    cols=[(v[0:4],perm[0]),([v[4+2*r] for r in I4],perm[1]),([v[5+2*r] for r in I4],perm[1]),([v[12+2*r] for r in I4],perm[2]),([v[13+2*r] for r in I4],perm[2])]
    F=[[0*v[0] for _ in I3] for _ in I3]; C=[[0*v[0] for _ in I3] for _ in I3]; w=0*v[0]
    for y,k in cols:
        P=polar(y,y); u=ucol(k,t); c=ccol(k,t)
        for a in I3:
            for b in I3: F[a][b]=F[a][b]+P[a][b]*u[b]; C[a][b]=C[a][b]+P[a][b]*c[b]
        for x in y: w=w+x*x
    return cols,F,C,w
def eqs(v,perm,t):
    cols,F,C,w=primal(v,perm,t); cF=cof(F)
    d=F[0][0]*cF[0][0]+F[0][1]*cF[0][1]+F[0][2]*cF[0][2]
    return [cF[a][b]-C[a][b] for a in I3 for b in I3]+[d-t,w-arb(1)]
def ldl_pos(A):                # rigorous positive definiteness by Cholesky pivots
    n=len(A); A=[r[:] for r in A]
    for k in range(n):
        if not (A[k][k]>0): return False
        for i in range(k+1,n):
            m=A[i][k]/A[k][k]
            for j in range(k+1,n): A[i][j]=A[i][j]-m*A[k][j]
    return True
def certify(dat,t,verbose=False,rad=None):
    import numpy as np
    n=20; perm=dat['perm']; v0=[arb(fmpq(int(round(x*2**60)),2**60)) for x in dat['v']]; tm=arb(t.mid())
    free=dat['free']                      # 11 indices solved for; the other 9 are fixed dyadic numbers
    def jac(v,tt):
        V=[D(v[i],[arb(1) if (i==f) else arb(0) for f in free]) for i in range(n)]
        E=eqs(V,perm,tt); return [e.v for e in E],arb_mat([e.g for e in E])
    for _ in range(6):                    # Newton refinement (non-rigorous midpoints)
        e,J=jac(v0,tm); dx=J.solve(arb_mat([[x] for x in e]))
        for k,f in enumerate(free): v0[f]=arb((v0[f]-dx[k,0]).mid())
    e0,J0=jac(v0,tm); Y=J0.inv(); Y=arb_mat([[arb(Y[i,j].mid()) for j in range(11)] for i in range(11)])
    et,_=jac(v0,t); z=Y*arb_mat([[x] for x in et])
    r=max(float(abs(z[k,0]).upper()) for k in range(11))*2+2.0**-150
    V=[x for x in v0]
    for f in free: V[f]=v0[f]+arb(0,r)
    _,Jb=jac(V,t); 
    I=arb_mat([[arb(int(i==j)) for j in range(11)] for i in range(11)])
    Kr=-1*z+(I-Y*Jb)*arb_mat([[arb(0,r)] for _ in range(11)])
    if not all(float(abs(Kr[k,0]).upper())<r for k in range(11)): return False,'krawczyk'
    # exact solution v* in V (unique there)
    cols,F,C,w=primal(V,perm,t)
    # dual: unknown A(9),B(9),c with  y^T G_i(.)=0.  For symmetric G and plane Y: use conditions on basis completion.
    def Grow(x,y,k):                      # coefficients of x^T G_k y in (A,B,c)
        P=polar(x,y); u=ucol(k,t); c=ccol(k,t)
        return [P[a][b]*u[b] for a in I3 for b in I3]+[P[a][b]*c[b] for a in I3 for b in I3]+[-sum((x[i]*y[i] for i in I4),arb(0))]
    E4=[[arb(int(i==j)) for j in I4] for i in I4]
    rows=[]
    def comp(ys):                         # unit vectors completing ys to a basis: dat supplied
        return [E4[i] for i in range(4)]
    y=cols[0][0]; bas=[E4[i] for i in dat['c1']]+[y]
    rows+=[Grow(b,y,perm[0]) for b in bas]
    planes=[(cols[1][0],cols[2][0],perm[1],dat['c2']),(cols[3][0],cols[4][0],perm[2],dat['c3'])]
    for a,b,k,c in planes:
        e1,e2=E4[c[0]],E4[c[1]]
        rows+=[Grow(a,a,k),Grow(a,b,k),Grow(b,b,k),Grow(e1,a,k),Grow(e2,a,k),Grow(e1,b,k),Grow(e2,b,k)]
    Mx=arb_mat([[r[j] for j in range(18)] for r in rows]); rhs=arb_mat([[-r[18]] for r in rows])
    try: s=Mx.solve(rhs)                  # normalise c=1; proves the 18x18 system regular
    except ZeroDivisionError: return False,'dual singular'
    sol=[s[j,0] for j in range(18)]+[arb(1)]
    def form(x,yy,k): return sum((g*h for g,h in zip(Grow(x,yy,k),sol)),arb(0))
    def pos(vecs,k,sg): return ldl_pos([[sg*form(a,b,k) for b in vecs] for a in vecs])
    sg=-1                                 # f=<A,X>+<B,cof X>-1 <= 0 on K
    c1=[E4[i] for i in dat['c1']]
    # basis checks: determinants nonzero
    def detn(vs): return arb_mat([list(x) for x in vs]).det()
    if not (abs(detn(c1+[y]))>0): return False,'basis1'
    if not pos(c1,perm[0],sg): return False,'G1'
    for a,b,k,c in planes:
        if not (abs(detn([E4[c[0]],E4[c[1]],a,b]))>0): return False,'basis'
        if not pos([E4[c[0]],E4[c[1]]],k,sg): return False,'G%d'%k
        if not ldl_pos([[sum((x*x for x in a),arb(0)),sum((p*q for p,q in zip(a,b)),arb(0))],[sum((p*q for p,q in zip(a,b)),arb(0)),sum((x*x for x in b),arb(0))]]): return False,'plane'
    # (3) separation
    pv=[arb(fmpq(x)) if not isinstance(x,float) else arb(fmpq(int(round(x*4096)),4096)) for x in dat['p']]; qv=[arb(fmpq(int(round(x*4096)),4096)) for x in dat['q']]
    yy=sum((x*x for x in y),arb(0)); PA=polar(y,y); uA=ucol(perm[0],t); A1=[[PA[a][b]*uA[b]/yy for b in I3] for a in I3]; cA=cof(A1)
    dot=lambda m:sum((pv[a]*m[a][b]*qv[b] for a in I3 for b in I3),arb(0))
    # p.cof(A-Y)q = p.cofA q + p.cofY q - L:Y,  L from polarisation of cof
    L=[[arb(0)]*3 for _ in I3]
    for a in I3:
        for b in I3:
            Eab=[[arb(int((i,j)==(a,b))) for j in I3] for i in I3]
            S=[[A1[i][j]+Eab[i][j] for j in I3] for i in I3]; cS=cof(S); cE=cof(Eab)
            L[a][b]=dot([[cS[i][j]-cA[i][j]-cE[i][j] for j in I3] for i in I3])
    def sep(x,yv,k):
        P=polar(x,yv); u=ucol(k,t); c=ccol(k,t); ip=sum((g*h for g,h in zip(x,yv)),arb(0))
        return dot(cA)*ip+dot([[P[a][b]*c[b] for b in I3] for a in I3])-sum((L[a][b]*P[a][b]*u[b] for a in I3 for b in I3),arb(0))
    mg=[]
    for a,b,k,c in planes:
        m=[[sep(a,a,k),sep(a,b,k)],[sep(a,b,k),sep(b,b,k)]]
        if not ldl_pos(m): return False,'separation well %d'%k
        mg.append(m)
    # (4) wells perm[1],perm[2] share the axis e_{perm[0]}; hull elements have |F e|=1 there
    k=perm[0]; nn=sum((F[a][k]*F[a][k] for a in I3),arb(0))
    if not (abs(nn-1)>0): return False,'two-well'
    # F!=A1 : |F e_k| = t if F=A1
    if not (abs(nn-t*t)>0): return False,'one-well'
    if verbose:
        print(' F =',[[F[a][b].str(12) for b in I3] for a in I3]); print(' solution radius',r,' weight of atom',yy.str(10)); print(' |F e_k|^2',nn.str(10))
    return True,'ok'
