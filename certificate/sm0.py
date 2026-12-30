"""t->0+: box 0<t<=rho.  X=R diag(t own,1,1).  p,q constant, q_{j0}=0.  Circle j0: form positive definite at once.
Circle k0 (R e_k0 = +-x at t=0): the form at t=0 is 2(p.x)(q_i+q_k0)c^2-type, vanishing exactly at y*=y1*(1 -+ e_j0)/sqrt2;
we use h(y*,.)(0)=0 and first derivatives."""
import sys; from big0 import *; import endcert,json
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return [a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0]
conj=lambda a:[a[0],-a[1],-a[2],-a[3]]
def fform(VD,perm,p,q,tD):
    i=perm[0]; y=VD[:4]; dot4=lambda a,c:sum((u*v for u,v in zip(a,c)),Z0()); yy=dot4(y,y); iv=1/yy.v; inv=D(iv,[-yy.g[0]*iv*iv]); R1=[[a*inv for a in r] for r in polar(y,y)]; o=lift(arb(1))
    XU=lambda k:[tD if j==k else o for j in I3]; CU=lambda k:[o if j==k else tD for j in I3]
    A=[[R1[a][b]*XU(i)[b] for b in I3] for a in I3]; col=lambda M,j:[M[a][j] for a in I3]
    def form(u,w,k):
        P=polar(u,w); ww=dot4(u,w); X=[[P[a][b]*XU(k)[b] for b in I3] for a in I3]; r=Z0()
        for j in I3:
            j1,j2=(j+1)%3,(j+2)%3; m1=cross(col(A,j1),col(X,j2)); m2=cross(col(X,j1),col(A,j2))
            for a in I3: r=r+(R1[a][j]*CU(i)[j]*ww+P[a][j]*CU(k)[j]-m1[a]-m2[a])*(p[a]*q[j])
        return r
    return form
def planes_(VD,perm): return {perm[1]:([VD[4+2*r] for r in I4],[VD[5+2*r] for r in I4]),perm[2]:([VD[12+2*r] for r in I4],[VD[13+2*r] for r in I4])}
def circ(a,b): 
    m=qmul(conj([x.v for x in a]),[x.v for x in b]); return m[1:]
def structure(V0,perm):
    i,j,k=perm; C0=planes_(V0,perm)
    for j0,k0 in ((j,k),(k,j)):
        nj,nk=circ(*C0[j0]),circ(*C0[k0]); a,b=[[x.v for x in z] for z in C0[j0]]; pe=[polar(a,a)[r][j0]+polar(b,b)[r][j0] for r in I3]
        if abs(nj[k0])>0 and abs(nk[k0])>0 and any(abs(x)>0 for x in pe): return j0,k0
    return None
def star(V0,perm,j0,k0):
    """real coefficients (al,be) with y*=al a+be b in the plane of circle k0; picks the sign for which y1(1+sg e_j0) lies in it"""
    a,b=[[x.v for x in z] for z in planes_(V0,perm)[k0]]; y=[x.v for x in V0[:4]]; res=[]
    for sg in (1,-1):
        g=[arb(1)]+[arb(sg) if r==j0 else arb(0) for r in I3]; ys=qmul(y,g)
        aa=sum((u*v for u,v in zip(a,a)),arb(0)); bb=sum((u*v for u,v in zip(b,b)),arb(0)); ab=sum((u*v for u,v in zip(a,b)),arb(0)); ay=sum((u*v for u,v in zip(a,ys)),arb(0)); by=sum((u*v for u,v in zip(b,ys)),arb(0)); de=aa*bb-ab*ab
        al,be=(ay*bb-by*ab)/de,(by*aa-ay*ab)/de; rr=[al*u+be*v-w for u,v,w in zip(a,b,ys)]; res.append((sg,al,be,all(x.contains(0) for x in rr)))
    return [r for r in res if r[3]]
def certify_small(dat,rho,verbose=False):
    perm=dat['perm']
    V0,V,tau=branch(dat,rho)
    if V0 is None or V is None: return False,'branch'
    ok,why=endcert.dualcheck([x.v for x in V],tau,dat,'small')      # same branch as the separation below
    if not ok: return False,why
    st=structure(V0,perm)
    if not st: return False,'structure'
    j0,k0=st; S=star(V0,perm,j0,k0)
    if len(S)!=1: return False,'star'     # one candidate always lies in the plane (Lemma 5.1(b)); the other is excluded rigorously, so S is the exact zero
    p=[fz(x) for x in dat['p0']]; q=[fz(x) for x in dat['q0']]; q[j0]=arb(0)
    f=fform(V,perm,p,q,D(tau,[arb(1)])); f0=fform(V0,perm,p,q,D(arb(0),[arb(1)])); C=planes_(V,perm); C0=planes_(V0,perm); a,b=C[j0]
    if not ldl_pos([[f(u,w,j0).v for w in (a,b)] for u in (a,b)]): return False,'sep j0'
    why='sep k0'
    for sg,al,be,_ in S:           # exactly one sign is left
        mk=lambda C:([al*u+be*v for u,v in zip(*C[k0])],[-be*u+al*v for u,v in zip(*C[k0])])
        z0,o0=mk(C0); z,o=mk(C)
        h0=[f0(z0,z0,k0).v,f0(z0,o0,k0).v]
        if not all(x.contains(0) for x in h0): continue
        hzz,hzo,hoo=f(z,z,k0),f(z,o,k0),f(o,o,k0)      # h_zz=t*zz', h_zo=t*zo'
        if verbose: print('  ',sg,[x.str(3) for x in h0],hoo.v.str(4),hzz.g[0].str(4),hzo.g[0].str(4))
        if hoo.v>0 and hoo.v*hzz.g[0]-tau*hzo.g[0]*hzo.g[0]>0: return True,'ok'
    return False,why
fz=lambda x,b=40:arb(fmpq(int(round(x*2**b)),2**b))
