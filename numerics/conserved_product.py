# Proposition 4: prod over the roots of F of v_n/v_1 = K_S, with sign, for the example and for Shapiro's endpoint family.
import mpmath as mp, sys
sys.stdout.reconfigure(encoding="utf-8"); mp.mp.dps=40
def K(a,b,S):
    n=len(a); r=mp.mpf(1)
    for i in S:
        for k in range(1,n):
            r=r*b[k-1] if k>=i else r/b[k-1]
        for k in range(1,n+1):
            if k<i: r*=a[i-1]-a[k-1]
            if k>i: r/=a[i-1]-a[k-1]
    return r
def ratio(a,b,E,w):          # v_n/v_1 by the recurrence (A+wB)v=Ev
    v=[mp.mpf(1),(E-a[0])/(w*b[0])]
    for k in range(1,len(a)-1): v.append(((E-a[k])*v[k]-w*b[k-1]*v[k-1])/(w*b[k]))
    return v[-1]
def test(name,a,b,S,coef):   # coef(w): coefficients of F in lambda, highest first
    for w in (mp.mpf("0.4"),mp.mpc(2,"-1.3")):
        p=mp.mpf(1)
        for m in mp.polyroots(coef(w),maxsteps=300,extraprec=200): p*=ratio(a,b,-m,w)
        print(name,"w =",mp.nstr(w,4),"product",mp.nstr(p,18),"| K_S",mp.nstr(K(a,b,S),18))
a=[0,-12,30,5,-15,10,-20]; b=[mp.sqrt(x) for x in (12,66,15,40,5,30)]
test("F",a,b,(1,5,6),lambda w:[1,-5,-150-45*w*w,-150*w*w]); test("G",a,b,(2,3,4,7),lambda w:[1,3,-730-123*w*w,3600+850*w*w,36000+22200*w*w+2220*w**4])
a=[mp.mpf(x) for x in (0,3,-2,5,7,1)]; ka=mp.mpf(1)/3; c=[ka*(a[k+1]-a[0])*(a[k]-a[5]) for k in range(5)]; b=[mp.sqrt(mp.mpc(x)) for x in c]
test("endpoint n=6",a,b,(1,6),lambda w:[1,a[0]+a[5],a[0]*a[5]+ka*(a[0]-a[5])**2*w*w])
