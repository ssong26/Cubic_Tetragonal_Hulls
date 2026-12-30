"""Audit recomputation of ALL boxes of certificate/boxes.jsonl with own formulas and own interval arithmetic.
kinds t, small, large in the original variables, kind eps in the scaled variables with closed-form features derived by hand:
 y=(y0,eps a), W=|y|^2, M=2y0[a]x+2eps(aa^T-|a|^2), X'=(X-1)/eps=M+R e_k e_k^T, C'=cof X'=4aa^T+M-(M_k-M_k^T)-M_kk 1, det condition: det F'=4 sum a_k^2."""
import sys,json,time,collections
from ivl import *
SLOT=np.array([[0,1,2,3],[4,6,8,10],[5,7,9,11],[12,14,16,18],[13,15,17,19]])    # quaternion columns inside v
I3=np.eye(3); I4=np.eye(4)
def qf(T,x,y): return jein('nabj,nj->nab',jein('nabij,ni->nabj',np.broadcast_to(T,(N_(x),)+T.shape),x),y)
def N_(x): return (x.v if isinstance(x,J) else x).shape[0]
def cofm(F):
    L=np.broadcast_to(LC,(N_(F),3,3,3)); A=jein('naij,nik->najk',L,F); A=jein('najk,njl->nakl',A,F)     # eps_aij F_ik F_jl
    return jein('nakl,nbkl->nab',A,L)*0.5
def diagsc(t,k,own):       # vector (N,3): own=True -> t at k, 1 elsewhere ; False -> 1 at k, t elsewhere
    e=I3[k]; e=e if own else 1-e; return jein('n,nb->nb',t-1.,e)+IV(np.ones_like(e)) if not isinstance(t,J) else jein('n,nb->nb',t+(-1.),e)+IV(np.ones_like(e))
WQ=I4
class Raw:                 # moments (weighted) of 1, X, cof X
    def one(s,x,y): return jein('ni,ni->n',x,y)
    def X(s,x,y,k,t): return jein('nab,nb->nab',qf(RT,x,y),diagsc(t,k,True))
    def C(s,x,y,k,t): return jein('nab,nb->nab',qf(RT,x,y),diagsc(t,k,False))
def split(x):
    if isinstance(x,J): return x[0],x[slice(1,4)]
    return x[:,0],x[:,1:4]
class Sc:                  # scaled, t=eps
    def _m(s,x,y,e):
        x0,a=split(x); y0,b=split(y); L=np.broadcast_to(LC,(N_(x),3,3,3))
        z=(jein('n,ni->ni',x0,b)+jein('n,ni->ni',y0,a)); cr=jein('naib,ni->nab',L,z)*1.0     # [a]x v = a x v : (ab) = LC[a,i,b] a_i ; 2y0a -> x0 b+y0 a
        S=jein('na,nb->nab',a,b); S=(S+jein('na,nb->nab',b,a))*0.5; d=jein('ni,ni->n',a,b)
        tr=jein('n,nab->nab',d,np.broadcast_to(I3,(N_(x),3,3))); M=cr+jein('n,nab->nab',e,S-tr)*2.0
        return x0,y0,a,b,M,S,d
    def one(s,x,y,e):
        x0,a=split(x); y0,b=split(y); return jein('n,n->n',x0,y0)+jein('n,n->n',jein('n,n->n',e,e),jein('ni,ni->n',a,b))
    def X(s,x,y,k,e):
        M=s._m(x,y,e)[4]; P=I3[k][:,:,None]*I3[k][:,None,:]; W=s.one(x,y,e)
        return M+jein('n,nab->nab',W,P)+jein('n,nab->nab',e,jein('nab,nb->nab',M,I3[k]))
    def C(s,x,y,k,e):
        *_,M,S,d=s._m(x,y,e); Mk=jein('nab,nb->nab',M,I3[k]); MkT=jein('nba,nb->nab',M,I3[k])
        # M_k^T entry (a,b)=M_ba delta_ak
        MkT=jein('nba,na->nab',M,I3[k]); mkk=jein('na,na->n',jein('nab,nb->na',M,I3[k]),I3[k])
        return S*4.0+M+(-Mk)+MkT+(-jein('n,nab->nab',mkk,np.broadcast_to(I3,(N_(x),3,3))))
    def ak2(s,x,y,k,e):
        _,a=split(x); _,b=split(y); return jein('n,n->n',jein('ni,ni->n',a,I3[k]),jein('ni,ni->n',b,I3[k]))*4.0
    # 19 features regular at eps=0, closed form
    def feats(s,x,y,k,e):
        x0,y0,a,b,M,S,d=s._m(x,y,e); X=s.X(x,y,k,e); C=s.C(x,y,k,e); dl=I3[k]; out=[X[...,i,i] if not isinstance(X,J) else X[i,i] for i in range(3)]+[C[...,i,i] if not isinstance(C,J) else C[i,i] for i in range(3)]+[s.ak2(x,y,k,e)]
        g=lambda Z,i,j:Z[i,j] if isinstance(Z,J) else Z[...,i,j]
        for i,j in ((0,1),(1,2),(2,0)):
            # (X'_ij+X'_ji)/eps = 4 a_i a_j + d_jk M_ij + d_ik M_ji
            out+=[g(X,i,j),g(C,i,j),g(C,j,i),g(S,i,j)*4.0+g(M,i,j)*IV(dl[:,j])+g(M,j,i)*IV(dl[:,i])]
        return jstack(out)
def quats(V): return [V[SLOT[l]] if isinstance(V,J) else V[:,SLOT[l]] for l in range(5)]
def moments(ob,V,perm,t):
    F=C=w=A=None
    for l,y in enumerate(quats(V)):
        k=perm[:,(0,1,1,2,2)[l]]; x=ob.X(y,y,k,t); c=ob.C(y,y,k,t); o=ob.one(y,y,t) if isinstance(ob,Sc) else ob.one(y,y)
        F=x if F is None else F+x; C=c if C is None else C+c; w=o if w is None else w+o
        if isinstance(ob,Sc): q=ob.ak2(y,y,k,t); A=q if A is None else A+q
    return F,C,w,A
def eqs(ob,V,perm,t,alt):
    F,C,w,A=moments(ob,V,perm,t); cF=cofm(F); n=N_(F); g=lambda Z,i,j:Z[i,j] if isinstance(Z,J) else Z[:,i,j]
    dt=None
    for b in range(3): z=g(F,0,b)*g(cF,0,b); dt=z if dt is None else dt+z
    if isinstance(ob,Sc): return jstack([g(cF,i,j)-g(C,i,j) for i in range(3) for j in range(3)]+[dt-A,w+(-1.0)])
    if alt:
        P=jein('nai,naj->nij',F,C); return jstack([g(P,i,j)-(t if i==j else IV(np.zeros(n))) for i in range(3) for j in range(3)]+[dt-t,w+(-1.0)])
    return jstack([g(cF,i,j)-g(C,i,j) for i in range(3) for j in range(3)]+[dt-t,w+(-1.0)])
def unit(free): N=len(free); U=np.zeros((N,11,20)); U[np.arange(N)[:,None],np.arange(11)[None],free]=1; return U
def branch(ob,v0,d,perm,free,t0,tau,alt):
    """Krawczyk along v0+(t-t0)d ; tau IV; returns V enclosure, Jacobian enclosure, ok"""
    N=len(v0); U=unit(free); v=v0.copy(); ar=np.arange(N)[:,None]
    for _ in range(4):
        E=eqs(ob,J(v,U),perm,J(IV(t0),np.zeros((N,11))),alt); dx=np.linalg.solve(E.g.m.transpose(0,2,1),E.v.m[...,None])[...,0]; v[ar,free]-=dx
    E=eqs(ob,J(v,U),perm,J(IV(t0),np.zeros((N,11))),alt); Y=np.linalg.inv(E.g.m.transpose(0,2,1)); e0=E.v
    B=IV(v)+tau[:,None]*IV(d); Ed=eqs(ob,J(B,d[:,None]),perm,J(IV(t0)+tau,np.ones((N,1))),alt)
    z=ein('nij,nj->ni',Y,e0)+ein('nij,nj->ni',Y,Ed.g[:,0])*tau[:,None]; r=z.mag().max(1)*2+1e-15
    V=IV(B.m,B.r.copy()+0); R=V.r.copy(); R[ar,free]+=r[:,None]*(1+GAM); V=IV(V.m,R)
    Jb=eqs(ob,J(V,U),perm,J(IV(t0)+tau,np.zeros((N,11))),alt).g; A=IV(Jb.m.transpose(0,2,1),Jb.r.transpose(0,2,1))
    K=IV(np.broadcast_to(np.eye(11),(N,11,11)))-ein('nij,njk->nik',Y,A)
    ok=((z.mag()+K.mag().sum(2)*r[:,None])*(1+1e-10)<r[:,None]).all(1); return V,A,ok,r,v
def rawrows(ob,x,y,k,t):
    X=ob.X(x,y,k,t); C=ob.C(x,y,k,t); o=ob.one(x,y); return concat([X_(X),X_(C),(-o)[:,None]],1)
def X_(M): return IV(M.m.reshape(len(M.m),9),M.r.reshape(len(M.m),9))
def certify(kind,B):
    N=len(B); G=lambda k:np.array([b[k] for b in B]); perm=G('perm'); free=G('free'); v0=np.round(G('v')*2**50)/2**50 if 0 else G('v').astype(float); d=G('d').astype(float); rho=G('rho')
    if kind=='eps': t0=G('e'); ob=Sc()
    else: t0=G('t' if kind=='t' else 's').astype(float); ob=Raw()
    tau=IV(np.zeros(N),rho*(1+1e-12)+1e-12); t=IV(t0)+tau; V,_,ok,r,_=branch(ob,v0,d,perm,free,t0,tau,kind=='t'); res={'kraw':ok}
    q=quats(V); ob.t=t; E=[IV(np.broadcast_to(I4[i],(N,4))) for i in range(4)]; ar=np.arange(N)
    row=(lambda x,y,k:ob.feats(x,y,k,t)) if kind=='eps' else (lambda x,y,k:rawrows(ob,x,y,k,t))
    pl=[(q[1],q[2],perm[:,1],G('c2')),(q[3],q[4],perm[:,2],G('c3'))]
    rows=[row(E[i],q[0],perm[:,0]) for i in range(4)]
    for a,b,k,c in pl: rows+=[row(E[i],a,k) for i in range(4)]+[row(IV(I4[c[:,0]]),b,k),row(IV(I4[c[:,1]]),b,k),row(b,b,k)]
    M=stack(rows,1); sc=1/np.maximum(M.mag().max(2),1e-30); M=M*IV(sc[:,:,None])
    if kind!='eps': A=M[:,:,:18]; s,o2=solve_encl(A,-M[:,:,18]); sol=concat([s,IV(np.ones((N,1)))],1)
    else:
        nz=[]; 
        _,_,Vh=np.linalg.svd(np.nan_to_num(M.m)); nul=Vh[:,-1]; p=abs(nul).argmax(1); oth=np.array([[i for i in range(19) if i!=z] for z in p]); arr=ar[:,None]
        A=IV(M.m[ar[:,None,None],np.arange(18)[None,:,None],oth[:,None,:]],M.r[ar[:,None,None],np.arange(18)[None,:,None],oth[:,None,:]]); rh=IV(M.m[ar,:,p],M.r[ar,:,p])
        s,o2=solve_encl(A,-rh); m=np.zeros((N,19)); R=np.zeros((N,19)); m[arr,oth]=s.m; R[arr,oth]=s.r; m[ar,p]=1; sol=IV(m,R)
    res['dual']=o2
    form=lambda x,y,k:ein('ni,ni->n',row(x,y,k),sol)
    def G4(k): return stack([stack([form(E[i],E[j],k) for j in range(4)],1) for i in range(4)],1)
    Gs=[G4(perm[:,l]) for l in range(3)]; ks=[(q[0],),(q[1],q[2]),(q[3],q[4])]
    sg=np.sign(sum(np.trace(g.m,axis1=1,axis2=2) for g in Gs)); res['sign']=(sg<0) if kind!='eps' else abs(sg)>0
    for l in range(3):
        g=Gs[l]*IV(sg[:,None,None]); mu=np.median(np.linalg.eigvalsh(np.nan_to_num(g.m)),axis=1)+np.trace(np.nan_to_num(g.m),axis1=1,axis2=2)/4; K=None
        for x in ks[l]:
            n2=(x.m**2).sum(1); z=ein('ni,nj->nij',x,x)*IV((mu/n2)[:,None,None]); K=z if K is None else K+z
        a,mar=pd(g+K)
        if not a.all():            # fall back: coordinate complement of the kernel
            c=[G('c1'),G('c2'),G('c3')][l]; f=ar[:,None,None]; sub=IV(g.m[f,c[:,:,None],c[:,None,:]],g.r[f,c[:,:,None],c[:,None,:]]); a2,_=pd(sub)
            X=[IV(I4[c[:,i]]) for i in range(c.shape[1])]+list(ks[l]); D=stack(X,1); _,o3=solve_encl(D,IV(np.ones((N,4)))); a=a|(a2&o3)
        res['G%d'%l]=a
    for l,(a,b,_,_) in enumerate(pl): W=[a,b]; res['pl%d'%l]=pd(stack([stack([ein('ni,ni->n',x,y) for y in W],1) for x in W],1))[0]
    # separation through 2x2 minors: M=P(A-Y)Q
    F,C,w,_=moments(ob,V,perm,t); i=perm[:,0]; p=G('p').astype(float); qv=G('q').astype(float)
    one=(lambda x,y:ob.one(x,y,t)) if kind=='eps' else ob.one; iw=one(q[0],q[0]).inv()
    if kind in('t','eps'):
        def frame(p): 
            u=np.linalg.svd(p[:,None,:])[2][:,1:]*np.sqrt(np.linalg.norm(p,axis=1))[:,None,None]; sg=np.sign(np.einsum('na,na->n',np.cross(u[:,0],u[:,1]),p)); u[:,1]*=sg[:,None]; return u
        P,Q=frame(p),frame(qv); cr=lambda u:stack([IV(u[:,0,(i+1)%3])*IV(u[:,1,(i+2)%3])-IV(u[:,0,(i+2)%3])*IV(u[:,1,(i+1)%3]) for i in range(3)],1); pe,qe=cr(P),cr(Q)
        pr=lambda X:ein('nib,njb->nij',ein('nia,nab->nib',P,X),Q); MA=pr(ob.X(q[0],q[0],i,t))*iw[:,None,None]; dA=MA[:,0,0]*MA[:,1,1]-MA[:,0,1]*MA[:,1,0]
        def sep(x,y,k):
            MY=pr(ob.X(x,y,k,t)); mix=MA[:,0,0]*MY[:,1,1]+MA[:,1,1]*MY[:,0,0]-MA[:,0,1]*MY[:,1,0]-MA[:,1,0]*MY[:,0,1]
            return dA*one(x,y)-mix+ein('na,na->n',pe,ein('nab,nb->na',ob.C(x,y,k,t),qe))
    else:
        R1=qf(RT,q[0],q[0])*iw[:,None,None]; h=lambda Z,k:IV(Z.m[ar,:,k],Z.r[ar,:,k]); X3=lambda a,b:stack([a[:,(i+1)%3]*b[:,(i+2)%3]-a[:,(i+2)%3]*b[:,(i+1)%3] for i in range(3)],1); dt=lambda c:ein('na,na->n',p,c)
        def sep(x,y,k):            # K the third index; sigma orientation of (i,k,m)
            m=3-i-k; sg=LC[i,k,m]; Y=qf(RT,x,y); W=one(x,y); ai,ak,am=h(R1,i),h(R1,k),h(R1,m); yi,yk,ym=h(Y,i),h(Y,k),h(Y,m); u=lambda a:a[:,None]; qi,qk,qm=[qv[ar,z] for z in (i,k,m)]
            S=u(IV(sg))
            if kind=='small':      # A=(t ai,ak,am), Y=(yi,t yk,ym) in the order (i,k,m)
                ci=u(W)*ai-S*(X3(ak,ym)+u(t)*X3(yk,am))+u(t)*yi            # sigma*(ak-t yk)x(am-ym)
                ck=u(t*W)*ak-S*(X3(am,yi)+u(t)*X3(ym,ai))+yk              # sigma*(am-ym)x(t ai-yi)
                cm=u(t*W)*am-S*(u(t*t)*X3(ai,yk)+X3(yi,ak))+u(t)*ym         # sigma*(t ai-yi)x(ak-t yk)
            else:                  # A=(ai,s ak,s am), Y=(s yi,yk,s ym);  q=(qi, s qk, s qm); everything divided by s
                ci=u(t*W)*ai-S*(u(t)*X3(ak,ym)+X3(yk,am))+yi                # sigma*(s ak-yk)x(am-ym)
                ck=u(t)*(u(W)*ak-S*(u(t)*X3(am,yi)+X3(ym,ai))+u(t)*yk)      # sigma*s(am-ym)x(ai-s yi)
                cm=u(t)*(u(W)*am)-S*(X3(ai,yk)+u(t*t)*X3(yi,ak))+u(t)*ym    # sigma*(ai-s yi)x(s ak-yk)
            return dt(ci)*IV(qi)+dt(ck)*IV(qk)+dt(cm)*IV(qm)
    for l,(a,b,k,_) in enumerate(pl): W=[a,b]; res['sep%d'%l],mm=pd(stack([stack([sep(x,y,k) for y in W],1) for x in W],1))
    Z=C if kind=='large' else F; col=IV(Z.m[ar,:,i],Z.r[ar,:,i]); n2=ein('na,na->n',col,col)
    if kind=='eps': g=IV(Z.m[ar,i,i],Z.r[ar,i,i])*2.0+t*n2; res['norm']=~g.contains0()&~(2.0+t-g).contains0()
    else: res['norm']=~(n2-1.0).contains0()&~(n2-t*t).contains0()
    return res
if __name__=='__main__':
    k,n=int(sys.argv[1]),int(sys.argv[2]); T=time.time(); by=collections.defaultdict(list)
    for j,l in enumerate(open(sys.argv[3])):
        if j%n==k: b=json.loads(l); by[b['kind']].append(b)
    def run(kind,L):
        out=[]; cnt=collections.Counter()
        for z in range(0,len(L),200):
            with np.errstate(all='ignore'): r=certify(kind,L[z:z+200])
            a=np.ones(len(L[z:z+200]),bool)
            for u,o in r.items(): a&=o; cnt[u]+=int((~o).sum())
            out+=[L[z+i] for i in np.where(~a)[0]]
        return out,{u:c for u,c in cnt.items() if c}
    left=0
    for kind,L in by.items():
        S=L; tot=0; hist=[]
        for lev in range(9):                 # failing boxes are halved: two sub-boxes whose union contains the box
            S,c=run(kind,S); hist.append(len(S))
            if lev==0: first=c
            if not S or lev==8: break
            T2=[]
            for b in S:
                h=b['rho']/2; key={'t':'t','eps':'e'}.get(kind,'s')
                for g in (-1,1):
                    n2=dict(b); n2[key]=b[key]+g*h; n2['rho']=h*(1+1e-6); n2['v']=[x+g*h*y for x,y in zip(b['v'],b['d'])]; T2.append(n2)
            S=T2
        print(kind,'boxes',len(L),'failing per halving level',hist,'first level',first,[(b.get('t',b.get('s',b.get('e'))),b['rho']) for b in S[:3]],round(time.time()-T),flush=True)
        left+=len(S)
    sys.exit(1 if left else 0)
