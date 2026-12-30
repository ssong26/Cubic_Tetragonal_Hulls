"""t in [1/s_end, inf): pieces 0=s_0<s_1<...  Fixed components v_fix(s)=v0+s d along the whole chain.
g=h/s satisfies g(0)=0; g'>0 on every piece, hence g(s)=int_0^s g' >0 for s>0."""
from big2 import *; from cert import *
def run(dat,ends,verbose=0):
    perm=dat['perm']; free=dat['free']; n=20; dy=lambda x:arb(fmpq(int(round(x*2**50)),2**50)); d=[dy(x) for x in dat['d']]
    V00,_,_=branch(dat,0.); vz=[dy(x) for x in dat['v']]              # fixed components of branch(): dy(v)
    def jac(v,tt):
        V=[D(v[i],[arb(int(i==f)) for f in free]) for i in range(n)]; E=eqs(V,perm,tt); return [e.v for e in E],arb_mat([e.g for e in E])
    def kraw(s0,rho,guess,slope):              # solution for s in s0+-rho : free = guess+(s-s0)slope +- r
        tau=arb(0,rho); s0=arb(s0); x=[vz[i]+s0*d[i] for i in range(n)]
        for k,f in enumerate(free): x[f]=mid(guess[k])
        for _ in range(4):
            e,J=jac(x,s0); dx=J.solve(arb_mat([[q] for q in e]))
            for k,f in enumerate(free): x[f]=mid(x[f]-dx[k,0])
        e0,J0=jac(x,s0); Y=J0.inv(); Y=arb_mat([[mid(Y[i,j]) for j in range(11)] for i in range(11)]); sl=d[:]
        for k,f in enumerate(free): sl[f]=mid(slope[k])
        B=[x[i]+tau*sl[i] for i in range(n)]; tb=D(s0+tau,[arb(1)]); Ed=eqs([D(B[i],[sl[i]]) for i in range(n)],perm,tb)
        z=Y*arb_mat([[q] for q in e0])+Y*arb_mat([[q.g[0]] for q in Ed])*tau; r=(max(up(z[k,0]) for k in range(11))*2+arb(1e-24)).upper(); V=B[:]
        for f in free: V[f]=B[f]+arb(0,r)
        _,Jb=jac(V,s0+tau); E=arb_mat([[arb(int(i==j)) for j in range(11)] for i in range(11)])-Y*Jb
        if not inner(z,E,r): return None
        Ed=eqs([D(V[i],[d[i] if i not in free else arb(0)]) for i in range(n)],perm,tb); dv=psolve(Jb,arb_mat([[-q.g[0]] for q in Ed]),11); g=d[:]
        for f,q in zip(free,dv): g[f]=q
        return x,sl,r,[D(V[i],[g[i]]) for i in range(n)]
    P0=kraw(0.,0.,[V00[f].v for f in free],[V00[f].g[0] for f in free]); V0=P0[3]
    # structure and b*
    i=perm[0]; st=None; from sm0 import structure,planes_
    st=structure(V0,perm)
    if not st: return False,'structure',0
    q=[fz(x) for x in dat['qq']]; e=[fz(x) for x in dat['e']]; b=[fz(x) for x in dat['b']]; d0=dat['d0']; idx=(perm[1],perm[2]).index(st[0])
    M0=forms(V0,perm,q,b,e); M1=forms(V0,perm,q,[x+arb(y) for x,y in zip(b,d0)],e); ent=max(((r,c) for r in (0,1) for c in (0,1)),key=lambda rc:up(M1[idx][rc[0]][rc[1]][1].v-M0[idx][rc[0]][rc[1]][1].v)); g=lambda M:M[idx][ent[0]][ent[1]][1].v; den=g(M1)-g(M0)
    if not abs(den)>0: return False,'den',0
    lam=-g(M0)/den; bs=[x+lam*y for x,y in zip(b,d0)]
    if not all(h[1].v.contains(0) for F in forms(V0,perm,q,bs,e) for r in F for h in r): return False,'H1(0)',0
    prev=0.; tight=P0; done=0.
    for s in ends:
        c=(prev+s)/2; rho=(s-prev)/2*(1+1e-9); K=kraw(c,rho,[tight[3][f].v+arb(c-prev)*tight[3][f].g[0] for f in free],[tight[3][f].g[0] for f in free])
        if K is None: return False,'krawczyk',done
        if not (arb(c)-arb(rho)<=arb(prev) and arb(c)+arb(rho)>=arb(s)): return False,'piece',done
        x,sl,r,V=K
        def inside(T,s1): return all(abs(T[3][f].v-(x[f]+(arb(s1)-arb(c))*sl[f]))<r for f in free)      # tight solution in the uniqueness tube
        tn=kraw(s,0.,[tight[3][f].v+arb(s-prev)*tight[3][f].g[0] for f in free],[tight[3][f].g[0] for f in free])
        if tn is None or not(inside(tight,prev) and inside(tn,s)): return False,'chain',done
        dd=dict(dat); dd['v']=None
        ok,why=endcert.dualcheck([q_.v for q_ in V],arb(c)+arb(0,rho),dat)
        if not ok: return False,why,done
        MM=forms(V,perm,q,bs,e); pt=arb(c)+arb(0,rho)
        def gp(h):                                   # g=h/s=sum_{m>=1} h_m s^(m-1);  g'(s) on the piece
            r=arb(0); pw=arb(1); pv=arb(0)
            for m in range(1,len(h)): r=r+h[m].g[0]*pw+(m-1)*h[m].v*pv; pv=pw; pw=pw*pt
            return r
        T=[[[gp(F[u][w]) for w in (0,1)] for u in (0,1)] for F in MM]
        if not all(ldl_pos(F) for F in T): return False,'separation',done
        prev=s; tight=tn; done=s
        if verbose: print(s,[[x_.str(3) for x_ in (F[0][0],F[0][1],F[1][1])] for F in T])
    return True,'ok',done
