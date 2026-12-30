"""Audit versions of the four end segments, on top of box.py (own formulas, float64 interval arithmetic)."""
import json
from box import *
S=json.load(open('../certificate/special.json')); one1=np.ones((1,1))
def J1(x): x=iv(x); return J(x,np.zeros((x.shape[0],1)+x.shape[1:]))
def seg(kind,dat,lo,hi):
    """branch over [lo,hi] with fixed components v+t d ; returns V as J (value, d/dt), t as J, own tight data"""
    ob=Sc() if kind=='eps' else Raw(); c=(lo+hi)/2; h=(hi-lo)/2*(1+1e-9); perm=np.array([dat['perm']]); free=np.array([dat['free']]); d=np.array([dat['d']]); v0=np.array([dat['v']])+c*d
    tau=IV(np.zeros(1),[h]); V,A,ok,r,v=branch(ob,v0,d,perm,free,np.array([c]),tau,False); assert ok.all(),'kraw'
    t=J(IV([c])+tau,one1); df=d.copy(); df[0,free[0]]=0
    Et=eqs(ob,J(V,df[:,None]),perm,t,False).g[:,0]; dv,o=solve_encl(A,-Et); assert o.all()
    m=df.copy(); R=np.zeros((1,20)); m[0,free[0]]=dv.m[0]; R[0,free[0]]=dv.r[0]
    return ob,J(V,IV(m,R)[:,None]),t,perm,free[0],dict(c=c,v=v,d=d,r=r)
def frob(M): return IV(M.m[None],M.r[None])
def rowJ(ob,x,y,k,t):
    if isinstance(ob,Sc): return ob.feats(x,y,k,t)
    X=ob.X(x,y,k,t); C=ob.C(x,y,k,t); return jstack([X[a,b] for a in range(3) for b in range(3)]+[C[a,b] for a in range(3) for b in range(3)]+[-ob.one(x,y)])
def dual(ob,V,t,perm,dat):
    q=quats(V); E=[J1(I4[i][None]) for i in range(4)]; R=lambda x,y,l:rowJ(ob,x,y,perm[:,l],t); c2,c3=dat['c2'],dat['c3']
    rows=[R(E[i],q[0],0) for i in range(4)]
    for a,b,l,c in((q[1],q[2],1,c2),(q[3],q[4],2,c3)): rows+=[R(E[i],a,l) for i in range(4)]+[R(E[c[0]],b,l),R(E[c[1]],b,l),R(b,b,l)]
    v=stack([r.v for r in rows],1); g=stack([r.g[:,0] for r in rows],1); s=1/v.mag().max(2)[:,:,None]; v=v*IV(s); g=g*IV(s)
    p=18 if isinstance(ob,Raw) else int(abs(np.linalg.svd(v.m[0])[2][-1]).argmax()); o=[i for i in range(19) if i!=p]
    x,k=solve_encl(v[:,:,o],-v[:,:,p]); assert k.all(),'dual'; y,k=solve_encl(v[:,:,o],-(g[:,:,p]+ein('nij,nj->ni',g[:,:,o],x))); assert k.all()
    m=np.zeros((2,1,19)); r=np.zeros((2,1,19)); m[0][:,o]=x.m; r[0][:,o]=x.r; m[1][:,o]=y.m; r[1][:,o]=y.r; m[0][:,p]=1
    sol=J(IV(m[0],r[0]),IV(m[1],r[1])[:,None]); G=[[[jein('ni,ni->n',R(E[i],E[j],l),sol) for j in range(4)] for i in range(4)] for l in range(3)]
    return q,G
def rank_ok(vs): return solve_encl(stack(vs,1),IV(np.ones((1,4))))[1].all()
def norm_ok(ob,V,perm,t,which):
    F,C,_,_=moments(ob,V,perm,t); Z=(C if which=='large' else F).v; i=perm[0,0]; n2=ein('na,na->n',Z[:,:,i],Z[:,:,i]); t=t.v
    if isinstance(ob,Sc): g=Z[:,i,i]*2.0+t*n2; return (~g.contains0()&~(2.0+t-g).contains0()).all()
    return (~(n2-1.0).contains0()&~(n2-t*t).contains0()).all()
def M2(f,W): return stack([stack([f(x,y) for y in W],1) for x in W],1)
def G_pos(q,G,dat):       # value test on the coordinate complements of the kernels
    ok=True
    for l,c,k in((0,dat['c1'],q[:1]),(1,dat['c2'],q[1:3]),(2,dat['c3'],q[3:])):
        ok&=pd(stack([stack([-G[l][i][j].v for j in c],1) for i in c],1))[0].all() and rank_ok([IV(I4[i][None]) for i in c]+[x.v for x in k])
    return bool(ok)
def eps_segment(dat,side):
    lo,hi=(0,2.0001e-4) if side>0 else (-2.0001e-4,0); ob,V,t,perm,_,_=seg('eps',dat,lo,hi); q,G=dual(ob,V,t,perm,dat); sg=np.sign(sum(G[0][i][i].v.m[0] for i in range(4))); mar=[]
    for l,c,k in((0,dat['c1'],q[:1]),(1,dat['c2'],q[1:3]),(2,dat['c3'],q[3:])):
        assert rank_ok([IV(I4[i][None]) for i in c]+[x.v for x in k])
        M=[[G[l][i][j]*float(sg) for j in c] for i in c]; w,U=np.linalg.eigh(np.array([[x.v.m[0] for x in r] for r in M])); T=U[:,::-1]; n=len(c)     # rotate so the pivot is the rank-one direction
        N=[[sum((M[a][b]*float(T[a,i]*T[b,j]) for a in range(n) for b in range(n)),J1(np.zeros(1))) for j in range(n)] for i in range(n)]; p=N[0][0]; assert p.v.lo()[0]>0; iw=p.v.inv(); inv=J(iw,(-(iw*iw))[:,None]*p.g)
        D=stack([stack([(N[i][j]-N[i][0]*N[0][j]*inv).g[:,0]*float(side) for j in range(1,n)],1) for i in range(1,n)],1); a,m=pd(D); assert a.all(),'schur %d'%l; mar.append(round(float(np.linalg.eigvalsh(D.m[0])[0]),4))
    # hypotheses of the exact rank-one argument at eps=0
    ob0,V0,t0,*_=seg('eps',dat,0,0); q0=[x.v for x in quats(V0)]; dd=[]
    for a,b in((q0[1],q0[2]),(q0[3],q0[4])): dd.append(a[:,1:]*b[:,:1]-b[:,1:]*a[:,:1]); assert (~a[:,0].contains0()|~b[:,0].contains0()).all()
    cr=ein('nij,nj->ni',ein('aij,na->nij',LC,dd[0]),dd[1]); assert (~cr.contains0()).any() and ~q0[0][:,0].contains0()
    # separation
    P=np.array([dat['p']]);Q=np.array([dat['q']]); i=perm[:,0]; A=ob.X(q[0],q[0],i,t).v*ob.one(q[0],q[0],t).v.inv()[:,None,None]; cA=cofm(A); e=t.v
    pq=lambda M:ein('nb,nb->n',ein('nab,na->nb',M,P),Q); mix=lambda A,B:cofm(A+B)-cofm(A)-cofm(B)
    # bilinear in the pair: evaluate mix by eps tensors
    mx=lambda B:pq(ein('nakl,bkl->nab',ein('najk,njl->nakl',ein('aij,nik->najk',LC,A),B),LC))
    ok=True
    for l,W in((1,q[1:3]),(2,q[3:])):
        W=[x.v for x in W]; k=perm[:,l]; ok&=pd(M2(lambda x,y:pq(cA)*ob.one(x,y,e)+pq(ob.C(x,y,k,e))-mx(ob.X(x,y,k,e)),W))[0].all()
    return bool(ok) and bool(norm_ok(ob,V,perm,t,'')),mar
X3=lambda a,b:jein('nib,ni->nb',jein('nab,na->nb' if 0 else 'naib,na->nib',np.broadcast_to(LC.transpose(0,2,1)*1.0,(1,3,3,3)).transpose(0,1,3,2) if 0 else np.broadcast_to(LC,(1,3,3,3)),a),b)
def cols(kind,ob,q1,x,y,i,k,t):
    """columns i,k,m of cof(A-Y) (divided by s for kind large), J arithmetic"""
    m=3-i-k; sg=float(LC[i,k,m]); W1=ob.one(q1,q1); iw=W1.v.inv(); inv=J(iw,(-(iw*iw))[:,None]*W1.g); mul=lambda s,v:jein('n,na->na',s,v)
    R1=qf(RT,q1,q1); a=[mul(inv,jstack([R1[r,c] for r in range(3)])) for c in (i,k,m)]; Y=qf(RT,x,y); u=[jstack([Y[r,c] for r in range(3)]) for c in (i,k,m)]; W=ob.one(x,y); (ai,ak,am),(yi,yk,ym)=a,u; tW=t*W; tt=t*t
    if kind=='small': return (mul(W,ai)-(X3(ak,ym)+mul(t,X3(yk,am)))*sg+mul(t,yi), mul(tW,ak)-(X3(am,yi)+mul(t,X3(ym,ai)))*sg+yk, mul(tW,am)-(mul(tt,X3(ai,yk))+X3(yi,ak))*sg+mul(t,ym)),ai
    return (mul(tW,ai)-(mul(t,X3(ak,ym))+X3(yk,am))*sg+yi, mul(tW,ak)-(mul(tt,X3(am,yi))+mul(t,X3(ym,ai)))*sg+mul(tt,yk), mul(tW,am)-(X3(ai,yk)+mul(tt,X3(yi,ak)))*sg+mul(t,ym)),ai
def hform(kind,ob,q1,x,y,i,k,t,p,q):       # p: function ai->J vector ; q: length-3 numbers in body order
    cs,ai=cols(kind,ob,q1,x,y,i,k,t); P=p(ai); r=None
    for z,c in zip((i,k,3-i-k),cs):
        w=jein('na,na->n',P,c)*float(q[z]); r=w if r is None else r+w
    return r
def structure(ob0,q0,perm):
    i,j,k=perm[0]; H=np.zeros((4,4,4))
    ax=lambda a,b:(a[:,:1]*b[:,1:]-b[:,:1]*a[:,1:]-ein('nib,ni->nb',ein('naib,na->nib',np.broadcast_to(LC,(1,3,3,3)),a[:,1:]),b[:,1:]))        # Im(conj(a) b)
    Q={j:(q0[1],q0[2]),k:(q0[3],q0[4])}
    for J0,K0 in((j,k),(k,j)):
        nj,nk=ax(*Q[J0]),ax(*Q[K0]); Pj=[qf(RT,x,x)[:,:,J0] for x in Q[J0]]; pe=Pj[0]+Pj[1]
        if ~nj[:,K0].contains0() and ~nk[:,K0].contains0() and (~pe.contains0()).any(): assert nj[:,J0].contains0() and nk[:,J0].contains0() and nk[:,i].contains0(); return J0,K0
    raise AssertionError('structure')
def zero_segment(dat,hi):
    ob,V,t,perm,_,_=seg('small',dat,0,hi); q,G=dual(ob,V,t,perm,dat); assert G_pos(q,G,dat),'G'; assert norm_ok(ob,V,perm,t,'small')
    ob0,V0,t0,*_=seg('small',dat,0,0); q0=[x.v for x in quats(V0)]; J0,K0=structure(ob0,q0,perm); i=perm[0,0]; w={perm[0,1]:q[1:3],perm[0,2]:q[3:]}; w0={perm[0,1]:q0[1:3],perm[0,2]:q0[3:]}
    P=J1(np.array([dat['p0']])); Q=list(dat['q0']); Q[J0]=0.; h=lambda x,y,k:hform('small',ob,q[0],x,y,i,k,t,lambda ai:P,Q)
    ok,m1=pd(M2(lambda x,y:h(x,y,J0).v,w[J0])); assert ok.all(),'sep j'
    a,b=w0[K0]; y=q0[0]; found=[]
    H=np.zeros((4,4))
    for sg in(1,-1):
        e=np.zeros(4); e[J0+1]=sg; y0,yv=y[:,:1],y[:,1:]; Lx=ein('nib,i->nb',ein('naib,na->nib',np.broadcast_to(LC,(1,3,3,3)),yv),e[1:])
        ys=concat([y0-ein('na,a->n',yv,e[1:])[:,None],yv+y0*IV(e[1:])+Lx],1)        # y(1+sg e_J0)
        g=lambda u,v:ein('ni,ni->n',u,v); aa,bb,ab,ay,by=g(a,a),g(b,b),g(a,b),g(a,ys),g(b,ys); de=(aa*bb-ab*ab).inv(); al,be=(ay*bb-by*ab)*de,(by*aa-ay*ab)*de; res=a*al[:,None]+b*be[:,None]-ys
        if res.contains0().all(): found.append((sg,al,be))
    assert len(found)==1,found; sg,al,be=found[0]; a,b=w[K0]; ex=lambda c:J(c,np.zeros((1,1))); z=jein('n,ni->ni',ex(al),a)+jein('n,ni->ni',ex(be),b); o=jein('n,ni->ni',ex(al),b)-jein('n,ni->ni',ex(be),a)
    zz,zo,oo=h(z,z,K0),h(z,o,K0),h(o,o,K0); D=oo.v*zz.g[:,0]-t.v*zo.g[:,0]*zo.g[:,0]
    return bool(oo.v.lo()[0]>0 and D.lo()[0]>0),dict(J0=int(J0),K0=int(K0),sg=sg,oo=(oo.v.m[0],oo.v.r[0]),zz1=(zz.g.m[0,0],zz.g.r[0,0]),zo1=(zo.g.m[0,0],zo.g.r[0,0]))
def ginf(ob,q1,x,y,i,k,t,b,e,Q):
    """g=h/s for p=x1+s b+s^2 e, q=Q constant (Q_i=1); all vanishing terms (x.a_k, x.(v x x)) removed by hand"""
    m=3-i-k; sg=float(LC[i,k,m]); W1=ob.one(q1,q1); iw=W1.v.inv(); inv=J(iw,(-(iw*iw))[:,None]*W1.g); mul=lambda s,v:jein('n,na->na',s,v); dot=lambda u,v:jein('na,na->n',u,v)
    R1=qf(RT,q1,q1); ai,ak,am=[mul(inv,jstack([R1[r,c] for r in range(3)])) for c in (i,k,m)]; Y=qf(RT,x,y); yi,yk,ym=[jstack([Y[r,c] for r in range(3)]) for c in (i,k,m)]; W=ob.one(x,y); tW=t*W; tt=t*t
    be=b+mul(t,e); p=ai+mul(t,be)
    ci=mul(tW,ai)-(mul(t,X3(ak,ym))+X3(yk,am))*sg+yi
    gk=dot(ai,yk-X3(am,yi)*sg)+dot(be,mul(W,ak)-(mul(t,X3(am,yi))+X3(ym,ai))*sg+mul(t,yk))
    gm=dot(ai,ym)-t*dot(ai,X3(yi,ak))*sg+dot(be,mul(tW,am)-(X3(ai,yk)+mul(tt,X3(yi,ak)))*sg+mul(t,ym))
    return dot(p,ci)+(t*gk)*float(Q[k])+gm*float(Q[m])
def inf_segment(dat,ends):
    ob,V0,t0,perm,free,nf=seg('large',dat,0,0); q0=quats(V0); J0,K0=structure(ob,[x.v for x in q0],perm); i=perm[0,0]; Q=dat['qq']; assert Q[i]==1
    w=lambda q:{perm[0,1]:q[1:3],perm[0,2]:q[3:]}; e=J1(np.array([dat['e']])); b0=np.array([dat['b']]); d0=np.array([dat['d0']],float)
    f=lambda x,y,k,b:ginf(ob,q0[0],x,y,i,k,t0,J1(b),e,Q).v; A0,A1=[[f(x,y,J0,b) for x in w(q0)[J0] for y in w(q0)[J0]] for b in (b0,b0+d0)]; n=max(range(4),key=lambda z:abs(A1[z].m-A0[z].m)[0]); lam=-A0[n]*(A1[n]-A0[n]).inv(); b=IV(b0)+lam[:,None]*IV(d0)
    r0=[f(x,y,k,b) for k in (J0,K0) for x in w(q0)[k] for y in w(q0)[k]]; assert all(z.contains0().all() for z in r0),'g(0)'
    # independent high-level reading of the lemma: all entries of g(0) vanish
    lead=max(float(abs(z.m[0])) for z in r0); prev=0.; last=nf; worst=9; done=0
    for s in ends:
        ob,V,t,perm,free,inf=seg('large',dat,prev,s); _,_,_,_,_,nx=seg('large',dat,s,s)
        path=lambda s_:inf['v']+(s_-inf['c'])*inf['d']
        for z,s_ in((last,prev),(nx,s)): assert (abs(z['v']-path(s_))[0,free]+z['r']+1e-14<inf['r']).all(),('junction',s)
        q,G=dual(ob,V,t,perm,dat); assert G_pos(q,G,dat),('G',s); assert norm_ok(ob,V,perm,t,'large'),'norm'
        for k in (J0,K0):
            D=M2(lambda x,y:IV(*(lambda g:(g.g.m[:,0],g.g.r[:,0]))(ginf(ob,q[0],x,y,i,k,t,J1(b),e,Q))),w(q)[k]); a,_=pd(D)
            if not a.all(): return False,'g not pd at',s,k,np.linalg.eigvalsh(D.m[0]),D.r.max()
            worst=min(worst,np.linalg.eigvalsh(D.m[0])[0])
        prev=s; last=nx; done=s
    return True,'up to s=',done,'max|g(0)|',lead,'min eig g mid',worst
if __name__=='__main__':
    import sys
    R=[eps_segment(S['zero_pos'],1),eps_segment(S['zero_neg'],-1),zero_segment(S['tzero'],1.0001e-4)]
    for name,r in zip(('0<eps<=2e-4','-2e-4<=eps<0','0<t<=1e-4'),R): print(name,r)
    # t large: stop at the first subdivision that succeeds
    L=[]
    for n in (60,120,240,600):
        L.append(inf_segment(S['tinf'],[6e-4*(j+1)/n for j in range(n)])); print('t large, pieces',n,L[-1])
        if L[-1][0] is True: break
    sys.exit(0 if all(r[0] is True for r in R) and any(r[0] is True for r in L) else 1)
