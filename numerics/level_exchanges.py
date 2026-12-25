# Corrected small loops: approach each special point along a ray, circle with a radius well below the distance to all others.
import numpy as np, sympy as sp, sys
sys.stdout.reconfigure(encoding="utf-8")
a=np.array([0,-12,30,5,-15,10,-20.]); c=np.array([12,66,15,40,5,30.]); b=np.sqrt(c); n=7
H=lambda w: np.diag(a).astype(complex)+w*(np.diag(b,1)+np.diag(b,-1))
l,t=sp.symbols("l t"); F=l*(l-15)*(l+10)-15*t*(3*l+10); G=(l-12)*(l+30)*(l+5)*(l-20)-t*(123*l**2-850*l-22200)+2220*t**2
rt=lambda p:[complex(x) for x in sp.Poly(p,t).nroots(n=25)]
pts=[("branch F",u) for u in rt(sp.discriminant(F,l))]+[("branch G",u) for u in rt(sp.discriminant(G,l))]+[("meeting",u) for u in rt(sp.resultant(F,G,l))]
allw=[s*np.sqrt(u) for _,u in pts for s in (1,-1)]
def follow(path):
    E=np.linalg.eigvals(H(path[0])); L=[int(np.argmin(abs(a-e)))+1 for e in E]; Ecur=E.copy()
    for w0,w1 in zip(path[:-1],path[1:]):
        m=1
        while True:   # refine until matching is unambiguous
            X=Ecur.copy(); ok=True
            for w in np.linspace(w0,w1,m+1)[1:]:
                new=np.linalg.eigvals(H(w)); d=abs(X[:,None]-new[None]); j=d.argmin(1); s=np.sort(d,1)
                if len(set(j))<n or (s[:,0]>0.25*s[:,1]).any(): ok=False; break
                X=new[j]
            if ok: Ecur=X; break
            m*=2
            if m>4096: raise RuntimeError("step")
    e=[int(np.argmin(abs(E-x))) for x in Ecur]; return {L[i]:L[e[i]] for i in range(n)}
for name,u in pts:
    z=np.sqrt(u+0j); d=min(abs(z-x) for x in allw if abs(z-x)>1e-9); rad=0.3*d; dr=np.exp(1j*(np.angle(z)+0.6)); near=z-rad*dr
    th=np.angle(near); go=np.concatenate([0.02*np.exp(1j*np.linspace(0,th,60)),np.linspace(0.02*np.exp(1j*th),near,400)])
    p=follow(np.concatenate([go,z-rad*dr*np.exp(1j*np.linspace(0,2*np.pi,200)),go[::-1]]))
    E,V=np.linalg.eig(H(z)); i,j=min(((i,j) for i in range(n) for j in range(i)),key=lambda x:abs(E[x[0]]-E[x[1]]))
    print(f"{name:9s} w={z:.4f} moved:",{k:v for k,v in p.items() if k!=v} or "nothing",f"| states coincide: {abs(np.vdot(V[:,i],V[:,j])):.6f}")
def const(S):
    r=1.0
    for i in S:
        r*=np.prod(b[i-1:])/np.prod(b[:i-1])*np.prod([a[i-1]-a[k-1] for k in range(1,i)] or [1])/np.prod([a[i-1]-a[k-1] for k in range(i+1,n+1)] or [1])
    return abs(r)
print("closed formula: F",const([1,5,6]),"G",const([2,3,4,7]),"all",const(range(1,8)),"= prod b_k^(2k-n) =",np.prod([b[k-1]**(2*k-n) for k in range(1,n)]))
