import sympy as sp, numpy as np, sys
sys.stdout.reconfigure(encoding="utf-8")
l,w=sp.symbols("lambda w"); a=[0,-12,30,5,-15,10,-20]; c=[12,66,15,40,5,30]; n=7
M=sp.zeros(n,n)
for i in range(n): M[i,i]=l+a[i]
for i in range(n-1): M[i,i+1]=w*c[i]; M[i+1,i]=w
d=sp.expand(M.det(method="berkowitz")); fl=sp.factor_list(d); print(fl)
for f,_ in fl[1]: print(sp.collect(sp.expand(f),w),"|| w=0:",sp.factor(f.subs(w,0)))
F=[f for f,_ in fl[1] if sp.degree(f,l)==3][0]
if sp.LC(F,l)<0: F=-F
def blk(i,j):
    p0,p1=sp.Integer(1),l+a[i-1]
    if j<i: return p0
    for k in range(i,j): p0,p1=p1,sp.expand((l+a[k])*p1-w**2*c[k-1]*p0)
    return p1
print("Res(F,R_2) =",sp.factor(sp.resultant(F,blk(2,7),l)),"| Res(F,L_6) =",sp.factor(sp.resultant(F,blk(1,6),l)),"| expected degree d(n-1) =",18)
order=sorted(range(7),key=lambda i:-a[i]); print("ranks of sites 1,5,6:",[order.index(i)+1 for i in (0,4,5)])
B=np.zeros((7,7))
for i in range(6): B[i,i+1]=B[i+1,i]=np.sqrt(c[i])
for W in (0.5,2.0):
    ev=np.linalg.eigvalsh(np.diag(a)+W*B); fF=sp.lambdify((l,w),F); print("w",W,"eigenvalues",np.round(ev,4),"on F:",[round(float(e),4) for e in ev if abs(fF(-e,W))<1e-6])
