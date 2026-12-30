"""Uniform-in-eps certificate, t = 1+eps, spinors y=(y0, eps*a). Everything is polynomial in eps with the trivial
powers of eps removed, so eps=0 is an ordinary point. Data v = 20 numbers (scaled): y1, two columns for each other well."""
import json,sys
from fractions import Fraction as Fr
from flint import arb,arb_mat,fmpq,ctx
from cert import D,Q,cof,ldl_pos,I3,I4
ctx.prec=80
# ---- quadratic features: dict (i,j)->list of eps-coefficients, for well k ; moments X'=(X-w)/eps, C'=cof(X')
def add(d,ij,p,c):
    ij=tuple(sorted(ij)); L=d.setdefault(ij,[Fr(0)]*8); L[p]+=c
def deg(i,j): return (i>0)+(j>0)
def feats(k):
    X=[[{} for _ in I3] for _ in I3]; C=[[{} for _ in I3] for _ in I3]; W={}
    for i in I4: add(W,(i,i),2*(i>0),Fr(1))
    for a in I3:
        for b in I3:
            for c,i,j in Q[a][b]:
                add(X[a][b],(i,j),deg(i,j),Fr(c)); add(C[a][b],(i,j),deg(i,j),Fr(c))
                if b==k: add(X[a][b],(i,j),deg(i,j)+1,Fr(c))
                else: add(C[a][b],(i,j),deg(i,j)+1,Fr(c))
    def comb(*tt):
        r={}
        for s,f in tt:
            for ij,L in f.items():
                for p,c in enumerate(L):
                    if c: add(r,ij,p,s*c)
        return r
    def shift(f,m):
        r={}
        for ij,L in f.items():
            assert not any(L[:m]),(ij,L); 
            if any(L): r[ij]=L[m:]+[Fr(0)]*m
        return r
    X1=[[shift(comb((1,X[a][b]),(-int(a==b),W)),1) for b in I3] for a in I3]
    tr=comb(*[(1,X[a][a]) for a in I3])
    C1=[[shift(comb((1,C[a][b]),(1,X[b][a]),(-int(a==b),tr),(int(a==b),W)),2) for b in I3] for a in I3]
    T=shift(comb(*([(1,X1[a][a]) for a in I3]+[(-1,W)])),1)     # (tr X' - 1)/eps
    T=shift(comb(*([(1,T)]+[(1,C1[a][a]) for a in I3])),1)          # (T + tr C')/eps
    return X1,C1,W,T
FE=[feats(k) for k in I3]
# ---- 19-dim function space on the wells: saturate at eps=0
IDX=[(k,i,j) for k in I3 for i in I4 for j in range(i,4)]
def rowof(g): return [[ (g(k).get((i,j),[Fr(0)]*8)[p]) for p in range(8)] for k,i,j in IDX]
def saturate():
    R=[rowof(lambda k:FE[k][0][a][b]) for a in I3 for b in I3]+[rowof(lambda k:FE[k][1][a][b]) for a in I3 for b in I3]+[rowof(lambda k:FE[k][2])]
    o=[0]*19
    while True:
        # left null vector of R(0)
        A=[[x[0] for x in r]+[Fr(int(i==j)) for j in range(19)] for i,r in enumerate(R)]; n=len(IDX); piv=0
        for c in range(n):
            s=next((i for i in range(piv,19) if A[i][c]),None)
            if s is None: continue
            A[piv],A[s]=A[s],A[piv]
            for i in range(19):
                if i!=piv and A[i][c]: f=A[i][c]/A[piv][c]; A[i]=[x-f*y for x,y in zip(A[i],A[piv])]
            piv+=1
        if piv==19: return R,o
        nv=A[piv][n:]; m=min((i for i in range(19) if nv[i]),key=lambda i:o[i])
        new=[[sum((nv[i]*R[i][c][p] for i in range(19) if nv[i]),Fr(0)) for p in range(8)] for c in range(n)]
        assert all(x[0]==0 for x in new); R[m]=[x[1:]+[Fr(0)] for x in new]; o[m]+=1
        assert sum(o)<60
SAT,ORD=saturate()
def A_(x): return arb(fmpq(x.numerator,x.denominator))
def ev(L,e):
    r=arb(0)
    for c in reversed(L): r=r*e+A_(c)
    return r
class Ctx:                     # features evaluated at an eps ball
    def __init__(s,e):
        s.e=e; s.X=[]; s.C=[]
        g=lambda f:[(i,j,ev(L,e)) for (i,j),L in f.items()]
        for k in I3:
            X1,C1,W,T=FE[k]; s.X.append(([[g(X1[a][b]) for b in I3] for a in I3],[[g(C1[a][b]) for b in I3] for a in I3],g(W),g(T)))
        s.S=[[ [(i,j,ev(SAT[r][n],e)) for n,(kk,i,j) in enumerate(IDX) if kk==k and any(SAT[r][n])] for r in range(19)] for k in I3]
def bil(f,x,y): return sum((c*((x[i]*y[j]+x[j]*y[i])*arb(0.5)) for i,j,c in f),0*x[0])
COL=lambda v,perm:[(v[0:4],perm[0]),([v[4+2*r] for r in I4],perm[1]),([v[5+2*r] for r in I4],perm[1]),([v[12+2*r] for r in I4],perm[2]),([v[13+2*r] for r in I4],perm[2])]
def moments(v,perm,cx):
    z=0*v[0]; F=[[z]*3 for _ in I3]; C=[[z]*3 for _ in I3]; w=z; T=z
    for y,k in COL(v,perm):
        X,Cc,W,Tt=cx.X[k]; w=w+bil(W,y,y); T=T+bil(Tt,y,y)
        F=[[F[a][b]+bil(X[a][b],y,y) for b in I3] for a in I3]; C=[[C[a][b]+bil(Cc[a][b],y,y) for b in I3] for a in I3]
    return F,C,w,T
def eqs(v,perm,cx,e):          # det F = t <=> eps(T+det F')=0, given w=1 and cof F'=C'  (det(1+eps F')=1+eps tr F'+eps^2 tr cof F'+eps^3 det F')
    F,C,w,T=moments(v,perm,cx); cF=cof(F); d=F[0][0]*cF[0][0]+F[0][1]*cF[0][1]+F[0][2]*cF[0][2]
    return [cF[a][b]-C[a][b] for a in I3 for b in I3]+[T+d,w-arb(1)]
if __name__=='__main__': print('orders',ORD,'min',sum(ORD))
