"""t -> infinity: s=1/t in [0,rho].  X^=X/t=R diag(1 at own index, s elsewhere).  p=x+s b+s^2 e, q=e_i+k_j e_j+k_k e_k,
x=R1 e_i.  The form h=p.cof(A-Y)q on each circle is a polynomial H0+H1 s+H2 s^2+..., coefficients depending on the branch v(s).
H0=0 identically; H1(s=0)=0 by the structure lemma (own axis e_k on one circle, axis orthogonal to e_j on the other) and the
choice of b; hence g=h/s has g(0)=0, and chain.py proves g'>0 (positive definite) on [0,s_end]."""
from certi import *
from endcert import certify as gen
from cert import cross
Z0=lambda:D(arb(0),[arb(0)])
lift=lambda x:x if isinstance(x,D) else D(arb(x),[arb(0)])
def branch(dat,rho,side=1):
    perm=dat['perm']; free=dat['free']; n=20; dy=lambda x:arb(fmpq(int(round(x*2**50)),2**50))
    v0=[dy(x) for x in dat['v']]; d=[dy(x) for x in dat['d']]; tau=arb(rho)/2+arb(0,rho/2) if rho else arb(0)
    def jac(v,tt):
        V=[D(v[i],[arb(int(i==f)) for f in free]) for i in range(n)]; E=eqs(V,perm,tt); return [e.v for e in E],arb_mat([e.g for e in E])
    for _ in range(4):
        e,J=jac(v0,arb(0)); dx=J.solve(arb_mat([[x] for x in e]))
        for k,f in enumerate(free): v0[f]=mid(v0[f]-dx[k,0])
    e0,J0=jac(v0,arb(0)); Y=J0.inv(); Y=arb_mat([[mid(Y[i,j]) for j in range(11)] for i in range(11)])
    def enclose(tau):
        B=[v0[i]+tau*d[i] for i in range(n)]; tb=D(tau,[arb(1)]); Ed=eqs([D(B[i],[d[i]]) for i in range(n)],perm,tb)
        z=Y*arb_mat([[x] for x in e0])+Y*arb_mat([[x.g[0]] for x in Ed])*tau; r=(max(up(z[k,0]) for k in range(11))*2+arb(1e-24)).upper(); V=B[:]
        for f in free: V[f]=B[f]+arb(0,r)
        _,Jb=jac(V,tau); E=arb_mat([[arb(int(i==j)) for j in range(11)] for i in range(11)])-Y*Jb
        if not inner(z,E,r): return None
        Ed=eqs([D(V[i],[d[i] if i not in free else arb(0)]) for i in range(n)],perm,tb); dv=psolve(Jb,arb_mat([[-x.g[0]] for x in Ed]),11)
        if dv is None: return None
        g=d[:]
        for f,x in zip(free,dv): g[f]=x
        return [D(V[i],[g[i]]) for i in range(n)]
    return enclose(arb(0)),enclose(tau),tau
def pmul(a,b):
    r=[Z0() for _ in range(len(a)+len(b)-1)]
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]=r[i+j]+x*y
    return r
def padd(*L):
    r=[Z0() for _ in range(max(map(len,L)))]
    for l in L:
        for i,x in enumerate(l): r[i]=r[i]+x
    return r
def forms(VD,perm,q,b,e):
    """for each circle the 2x2 matrices of polynomials in s"""
    i=perm[0]; y=VD[:4]; dot4=lambda a,c:sum((p*r for p,r in zip(a,c)),Z0()); yy=dot4(y,y); iv=1/yy.v; inv=D(iv,[-yy.g[0]*iv*iv])
    R1=[[a*inv for a in r] for r in polar(y,y)]; o=lift(arb(1))
    XU=lambda k:[[o] if j==k else [Z0(),o] for j in I3]; CU=lambda k:[[Z0(),Z0(),o] if j==k else [Z0(),o] for j in I3]     # cof X^ = R diag(s^2 own, s)
    p=[[R1[a][i],lift(b[a]),lift(e[a])] for a in I3]
    def form(u,w,k):
        P=polar(u,w); ww=dot4(u,w); tot=[Z0()]
        A=[[pmul([R1[a][c]],XU(i)[c]) for c in I3] for a in I3]; X=[[pmul([P[a][c]],XU(k)[c]) for c in I3] for a in I3]
        for c in I3:
            c1,c2=(c+1)%3,(c+2)%3; col=[]
            for a in I3:
                a1,a2=(a+1)%3,(a+2)%3; m=lambda M,N,s:[s*x for x in pmul(M,N)]
                mix=padd(pmul(A[a1][c1],X[a2][c2]),[-x for x in pmul(A[a2][c1],X[a1][c2])],pmul(X[a1][c1],A[a2][c2]),[-x for x in pmul(X[a2][c1],A[a1][c2])])
                col.append(padd(pmul([R1[a][c]*ww],CU(i)[c]),pmul([P[a][c]],CU(k)[c]),[-x for x in mix]))
            tot=padd(tot,[lift(q[c])*x for x in padd(*[pmul(p[a],col[a]) for a in I3])])
        return tot
    C=[(VD[0:4],perm[0]),([VD[4+2*r] for r in I4],perm[1]),([VD[5+2*r] for r in I4],perm[1]),([VD[12+2*r] for r in I4],perm[2]),([VD[13+2*r] for r in I4],perm[2])]
    return [[[form(C[a][0],C[c][0],C[a][1]) for c in pr] for a in pr] for pr in ((1,2),(3,4))]
