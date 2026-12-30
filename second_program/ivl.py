"""Vectorised midpoint-radius interval arithmetic in float64 (written for the audit; shares nothing with cert.py).
Every operation inflates the radius by GAM*(sum of absolute products), GAM=1e-14 >> n*2^-53 for all sizes used here."""
import numpy as np
GAM=1e-14
class IV:
    __array_priority__=100
    def __init__(s,m,r=None):
        s.m=np.asarray(m,float); s.r=np.zeros_like(s.m) if r is None else np.broadcast_to(np.asarray(r,float),s.m.shape)
    def __getitem__(s,k): return IV(s.m[k],s.r[k])
    @property
    def shape(s): return s.m.shape
    def mag(s): return (abs(s.m)+s.r)*(1+GAM)
    def lo(s): return s.m-s.r*(1+GAM)-GAM*abs(s.m)
    def hi(s): return s.m+s.r*(1+GAM)+GAM*abs(s.m)
    def __neg__(s): return IV(-s.m,s.r)
    def __add__(a,b):
        b=iv(b); m=a.m+b.m; return IV(m,(a.r+b.r)*(1+GAM)+GAM*abs(m)+1e-300)
    __radd__=__add__
    def __sub__(a,b): return a+(-iv(b))
    def __rsub__(a,b): return iv(b)+(-a)
    def __mul__(a,b):
        b=iv(b); m=a.m*b.m; return IV(m,(abs(a.m)*b.r+a.r*(abs(b.m)+b.r))*(1+GAM)+GAM*abs(m)+1e-300)
    __rmul__=__mul__
    def inv(a):
        lo=abs(a.m)-a.r*(1+GAM); bad=lo<=0; lo=np.where(bad,np.nan,lo); m=1/a.m
        return IV(m,(a.r/(lo*abs(a.m)))*(1+GAM)+GAM*abs(m))
    def contains0(a): return abs(a.m)<=a.r*(1+GAM)
def iv(x): return x if isinstance(x,IV) else IV(x)
def ein(sub,*ops):
    """einsum of intervals, two operands at a time only"""
    if len(ops)==1:
        a=iv(ops[0]); return IV(np.einsum(sub,a.m),np.einsum(sub,a.r)*(1+GAM)+GAM*np.einsum(sub,abs(a.m))+1e-300)
    a,b=map(iv,ops); A,B=abs(a.m),abs(b.m); m=np.einsum(sub,a.m,b.m)
    r=np.einsum(sub,A,b.r)+np.einsum(sub,a.r,B+b.r); return IV(m,r*(1+GAM)+GAM*np.einsum(sub,A,B)+1e-300)
def stack(L,axis=-1):
    L=[iv(x) for x in L]; sh=np.broadcast_shapes(*[x.shape for x in L]); return IV(np.stack([np.broadcast_to(x.m,sh) for x in L],axis),np.stack([np.broadcast_to(x.r,sh) for x in L],axis))
def concat(L,axis): L=[iv(x) for x in L]; return IV(np.concatenate([x.m for x in L],axis),np.concatenate([x.r for x in L],axis))
class J:      # value + K directional derivatives; g has the direction axis right after the batch axis
    __array_priority__=200
    def __init__(s,v,g): s.v=iv(v); s.g=iv(g)
    def __getitem__(s,k):
        k=k if isinstance(k,tuple) else (k,); return J(s.v[(slice(None),)+k],s.g[(slice(None),slice(None))+k])
    def __add__(a,b): return J(a.v+b.v,a.g+b.g) if isinstance(b,J) else J(a.v+b,a.g+IV(np.zeros(a.g.shape)))
    __radd__=__add__
    def __neg__(a): return J(-a.v,-a.g)
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,J):
            if np.isscalar(b): return J(a.v*b,a.g*b)
            b=iv(b); return J(a.v*b,a.g*b[:,None])
        return J(a.v*b.v,a.g*b.v[:,None]+a.v[:,None]*b.g)
    __rmul__=__mul__
def jein(sub,a,b):
    """sub like 'nij,njk->nik' (batch letter n first); works for J/J, J/IV, IV/IV"""
    if not isinstance(a,J) and not isinstance(b,J): return ein(sub,a,b)
    l,o=sub.split('->'); x,y=l.split(','); ins=lambda z:z[0]+'Z'+z[1:]
    av=a.v if isinstance(a,J) else iv(a); bv=b.v if isinstance(b,J) else iv(b); g=None
    if isinstance(a,J): g=ein(ins(x)+','+y+'->'+ins(o),a.g,bv)
    if isinstance(b,J): h=ein(x+','+ins(y)+'->'+ins(o),av,b.g); g=h if g is None else g+h
    return J(ein(sub,av,bv),g)
def jstack(L):
    if not any(isinstance(x,J) for x in L): return stack(L)
    j=next(x for x in L if isinstance(x,J)); K=j.g.shape[1]; L=[x if isinstance(x,J) else J(x,np.zeros((iv(x).shape[0],K)+iv(x).shape[1:])) for x in L]
    return J(stack([x.v for x in L]),stack([x.g for x in L]))
LC=np.zeros((3,3,3))
for a,b,c in ((0,1,2),(1,2,0),(2,0,1)): LC[a,b,c]=1; LC[a,c,b]=-1
def rotT():
    """T[a,b,i,j]: (y v y*)_a = sum T y_i y_j v_b, from the quaternion product"""
    H=np.zeros((4,4,4))   # (e_i e_j)=H[i,j,k]e_k
    H[0,0,0]=1
    for i in range(3): H[0,i+1,i+1]=H[i+1,0,i+1]=1; H[i+1,i+1,0]=-1
    for a in range(3):
        for b in range(3):
            for c in range(3): H[a+1,b+1,c+1]+=LC[a,b,c]
    cj=np.diag([1,-1,-1,-1]); T=np.einsum('ibm,mjk,jl->kbil',H,H,cj)[1:,1:]; return (T+T.transpose(0,1,3,2))/2
RT=rotT()
def solve_encl(A,b):
    """A (N,n,n) IV, b (N,n) IV -> enclosure of the solution set, ok flags; nan-safe"""
    N,n=b.shape; Am=A.m; ok=np.isfinite(Am).all((1,2)); Am=np.where(ok[:,None,None],Am,np.eye(n)); Y=np.linalg.inv(Am); x0=np.einsum('nij,nj->ni',Y,b.m)
    x0=x0+np.einsum('nij,nj->ni',Y,b.m-np.einsum('nij,nj->ni',Am,x0))
    E=IV(np.broadcast_to(np.eye(n),(N,n,n)))-ein('nij,njk->nik',Y,A); s=E.mag().sum(2)*(1+GAM); nE=s.max(1); ok&=nE<.95
    res=ein('nij,nj->ni',Y,b-ein('nij,nj->ni',A,x0)); m=res.mag().max(1)/np.where(ok,1-nE,np.nan)*(1+1e-10)
    return IV(x0,0)+res+IV(np.zeros((N,n)),s*m[:,None]*(1+1e-10)),ok
def pd(M):
    """positive definiteness of symmetric IV matrices (N,n,n) by verified Cholesky-type pivots, after midpoint preconditioning"""
    N,n=M.shape[:2]; ok=np.isfinite(M.m).all((1,2))&np.isfinite(M.r).all((1,2)); m=np.where(ok[:,None,None],M.m,np.eye(n)); w,Q=np.linalg.eigh((m+m.transpose(0,2,1))/2); ok&=w.min(1)>0
    S=Q/np.sqrt(np.where(w>0,w,1))[:,None,:]; B=ein('nij,njk->nik',S.transpose(0,2,1),ein('nij,njk->nik',M,S))
    d=B.m[:,range(n),range(n)]-B.r[:,range(n),range(n)]; off=B.mag().sum(2)-B.mag()[:,range(n),range(n)]
    dm=(d-off).min(1); return ok&(dm>1e-9),np.where(ok,dm,-1)     # Gershgorin; S regular because w>0 and Q numerically orthogonal
def sdet_pos(M): return pd(M)
