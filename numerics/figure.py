# Two stacked panels: energy levels, and the end-to-end amplitude ratio of each state, for the 7-site chain of Theorem 3.
import numpy as np, matplotlib, sys
matplotlib.use("Agg"); import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
ro=sys.argv[1]=="ro"; out=sys.argv[2]
T=dict(ro=dict(t1="Energia nivelurilor când crește cuplajul",t2="Cât de mult înclină fiecare stare spre un capăt",x="intensitatea cuplajului w",y1="energie",y2="amplitudine la dreapta / la stânga",
  f="grupul {1, 5, 6}",g="grupul {2, 3, 4, 7}",p="produsul pe grup: constant",site="poziția"),
 en=dict(t1="Energy levels against the coupling",t2="End-to-end amplitude ratio of each eigenstate",x="coupling w",y1="energy",y2="|v₇ / v₁|",
  f="label {1, 5, 6}",g="label {2, 3, 4, 7}",p="product over a label: constant",site="site"))["ro" if ro else "en"]
BL,OR,INK,SEC,GR="#257de0","#f47230","#191919","#666666","#e7e7e7"
a=np.array([0,-12,30,5,-15,10,-20.]); c=np.array([12,66,15,40,5,30.]); b=np.sqrt(c); S={0,4,5}
order=np.argsort(a)                       # real w>0: no level crossings, so the k-th level starts at site order[k]
w=np.linspace(0.02,3,500); E=np.zeros((len(w),7)); R=np.zeros((len(w),7))
for i,x in enumerate(w):
    e,V=np.linalg.eigh(np.diag(a)+x*(np.diag(b,1)+np.diag(b,-1))); E[i]=e
    off=[x*b[k] for k in range(6)]        # ratio by the recurrence, stable for tiny amplitudes
    R[i]=abs(V[6]/V[0]) if x>0.6 else [abs(np.prod([1])) for _ in e]
    if x<=0.6:
        import mpmath as mp; mp.mp.dps=40
        for j,ev in enumerate(e):
            M=lambda z:_chi(z,x)
            def L(z,m):
                p,q=mp.mpf(1),z-mp.mpf(a[0])
                for k in range(1,m): p,q=q,(z-mp.mpf(a[k]))*q-mp.mpf(x)**2*mp.mpf(c[k-1])*p
                return q
            z=mp.findroot(lambda s:L(s,7),mp.mpf(ev)); R[i,j]=abs(L(z,6)/(mp.mpf(x)**6*mp.sqrt(mp.fprod(map(mp.mpf,c)))))
fig,ax=plt.subplots(2,1,figsize=(6.4,8.2),dpi=170); fig.patch.set_facecolor("white")
plt.rcParams["font.family"]="DejaVu Sans"
for k in range(7):
    s=int(order[k]); col=BL if s in S else OR
    ax[0].plot(w,E[:,k],color=col,lw=2,solid_capstyle="round"); ax[1].plot(w,R[:,k],color=col,lw=1.4,alpha=.75)
    ax[0].annotate(f"{s+1}",(w[0],E[0,k]),xytext=(-9,0),textcoords="offset points",ha="right",va="center",fontsize=9,color=INK)
F=[k for k in range(7) if int(order[k]) in S]; G=[k for k in range(7) if k not in F]
ax[1].plot(w,R[:,F].prod(1),color=BL,lw=3.4); ax[1].plot(w,R[:,G].prod(1),color=OR,lw=3.4,ls=(0,(5,2.2)))
ax[1].set_yscale("log"); ax[1].set_ylim(1e-12,1e12); ax[1].annotate(T["p"],(2.98,.58),xytext=(0,-13),textcoords="offset points",ha="right",va="top",fontsize=9.5,color=INK,fontweight="bold",bbox=dict(fc="white",ec="none",pad=1.2,alpha=.85))
for A,t,y in ((ax[0],T["t1"],T["y1"]),(ax[1],T["t2"],T["y2"])):
    A.set_title(t,loc="left",fontsize=11.5,color=INK,fontweight="bold",pad=9); A.set_ylabel(y,color=SEC,fontsize=9.5); A.grid(True,color=GR,lw=.7); A.set_axisbelow(True)
    for s in A.spines.values(): s.set_visible(False)
    A.tick_params(colors=SEC,labelsize=9,length=0); A.set_xlim(0,3)
ax[0].tick_params(axis="y",pad=20); ax[1].set_xlabel(T["x"],color=SEC,fontsize=9.5)
ax[0].text(-0.012,1.0,T["site"],transform=ax[0].transAxes,ha="right",va="bottom",fontsize=8,color=SEC)
fig.legend(handles=[Line2D([],[],color=BL,lw=3,label=T["f"]),Line2D([],[],color=OR,lw=3,label=T["g"])],loc="lower center",ncol=2,frameon=False,fontsize=10,labelcolor=INK)
fig.tight_layout(rect=(0,.035,1,1),h_pad=2); fig.savefig(out)
