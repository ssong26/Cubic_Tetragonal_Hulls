"""plain 40-digit point check of the hand formulas: p.cof(A-Y)q against ginf / hform / Sc closed forms, at random data"""
import mpmath as mp, random
from special import *
mp.mp.dps=40; random.seed(3); rq=lambda n:[random.gauss(0,1) for _ in range(n)]
def Rm(y):
    M=mp.matrix(3,3)
    for a in range(3):
        for b in range(3): M[a,b]=mp.fsum(float(RT[a,b,i,j])*mp.mpf(y[i])*mp.mpf(y[j]) for i in range(4) for j in range(4))
    return M
cof=lambda Z:mp.matrix(3,3)+mp.matrix([[Z[(a+1)%3,(b+1)%3]*Z[(a+2)%3,(b+2)%3]-Z[(a+1)%3,(b+2)%3]*Z[(a+2)%3,(b+1)%3] for b in range(3)] for a in range(3)])
dg=lambda k,o,r:mp.diag([o if j==k else r for j in range(3)]); w=0
for _ in range(40):
    i,k=random.sample(range(3),2); s=mp.mpf(random.uniform(.1,2)); y1,y=rq(4),rq(4); n1=mp.fsum(mp.mpf(c)**2 for c in y1); n=mp.fsum(mp.mpf(c)**2 for c in y); R1=Rm(y1)/n1; R=Rm(y)/n; b,e,Q=rq(3),rq(3),rq(3); Q[i]=1.
    Z=R1*dg(i,1,s)-R*dg(k,1,s); x=R1[:,i]; p=[x[a]+s*b[a]+s*s*e[a] for a in range(3)]; C=cof(Z); d=n*mp.fsum(p[a]*C[a,c]*Q[c] for a in range(3) for c in range(3))/s
    A=lambda v:J1(np.array([v])); t=J(IV([float(s)]),one1); g=ginf(Raw(),A(y1),A(y),A(y),i,k,t,A(b),A(e),Q); w=max(w,abs(float(d)-g.v.m[0])/(1+abs(float(d))))
    Z=R1*dg(i,s,1)-R*dg(k,s,1); C=cof(Z); d=n*mp.fsum(b[a]*C[a,c]*Q[c] for a in range(3) for c in range(3)); h=hform('small',Raw(),A(y1),A(y),A(y),i,k,t,lambda ai:A(b),Q); w=max(w,abs(float(d)-h.v.m[0])/(1+abs(float(d))))
    # scaled features
    ep=mp.mpf(random.uniform(-.5,.5)); ys=[y[0]]+[ep*c for c in y[1:]]; W=mp.fsum(mp.mpf(c)**2 for c in ys); Rr=Rm(ys)/W; X=(Rr*dg(k,1+ep,1)-mp.eye(3))/ep; CX=cof(X); ob=Sc(); K=np.array([k]); E_=IV([float(ep)]); v=IV(np.array([y])); XX=ob.X(v,v,K,E_).m[0]; CC=ob.C(v,v,K,E_).m[0]
    w=max([w]+[abs(float(W*X[a,c])-XX[a,c])/(1+abs(XX[a,c])) for a in range(3) for c in range(3)]+[abs(float(W*CX[a,c])-CC[a,c])/(1+abs(CC[a,c])) for a in range(3) for c in range(3)])
    tr=(mp.fsum(X[a,a] for a in range(3))-1+ep*mp.fsum(CX[a,a] for a in range(3)))/ep**2*W; w=max(w,abs(float(tr)+ob.ak2(v,v,K,E_).m[0]))
print('max relative discrepancy',w)
# rank of the 19 scaled features at eps=0
r=random.Random(1); rows=[]
for k in range(3):
    for _ in range(12): rows.append(Sc().feats(IV(np.array([rq(4)])),IV(np.array([rq(4)])),np.array([k]),IV([0.])).m[0])
print('singular values at eps=0 (first,last)',np.linalg.svd(np.array(rows))[1][[0,-1]],len(rows))
