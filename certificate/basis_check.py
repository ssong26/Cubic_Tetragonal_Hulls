"""Exact check of the formulas for X', cof X' and of the basis (4.4) of the paper (needs sympy)."""
import sympy as sp
e=sp.symbols('e'); y0,a1,a2,a3=sp.symbols('y0 a1:4'); a=sp.Matrix([a1,a2,a3]); n2=(a.T*a)[0]; W=y0**2+e**2*n2
c=sp.Matrix([[0,-a3,a2],[a3,0,-a1],[-a2,a1,0]]); I=sp.eye(3); Z=sp.zeros(3); P=(y0**2-e**2*n2)*I+2*e**2*a*a.T+2*e*y0*c; ex=lambda A:A.applyfunc(sp.expand)
def fe(k):
    E=sp.zeros(3); E[k,k]=1; X=P*(I+e*E); X1=ex((X-W*I)/e); cX=P*(I*(1+e)-e*E); C1=ex((cX-(X.trace()*I-X.T)+W*I)/e**2)
    M=2*y0*c+2*e*(a*a.T-n2*I); Mk=M*E
    assert ex(X1-(M+(W*I+e*M)*E))==Z and ex(C1-(4*a*a.T+M-(Mk-Mk.T)-Mk[k,k]*I))==Z
    assert sp.expand((X1.trace()-W)/e+C1.trace()+4*e*a[k]**2)==0
    return [W,X1[0,0],X1[1,1],X1[0,1],X1[0,2],X1[1,2]]+[sp.expand((X1[i,j]+X1[j,i])/e) for i,j in((0,1),(0,2),(1,2))]+[sp.expand((X1.trace()-W)/e)]+[C1[i,j] for i in range(3) for j in range(3) if (i,j)!=(2,2)]+[a[k]**2]
F=[fe(k) for k in range(3)]; v=(y0,a1,a2,a3); mons=list(dict.fromkeys(p*q for p in v for q in v))
R=[[sp.Poly(F[k][r].subs(e,0),*v).coeff_monomial(m) for k in range(3) for m in mons] for r in range(19)]
print('identities ok; rank at eps=0:',sp.Matrix(R).rank(),'; without a_k^2:',sp.Matrix(R[:-1]).rank())
aa=[i for i,m in enumerate(mons) if y0 not in m.free_symbols]; print('a-blocks common to the wells, except a_k^2:',all(R[r][i]==R[r][len(mons)+i]==R[r][2*len(mons)+i] for r in range(18) for i in aa))
