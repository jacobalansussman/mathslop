import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
ink='#132F48';teal='#01776E';orange='#B84812';gray='#536C82';pale='#E3EFF4'
plt.rcParams.update({'text.color':ink,'axes.labelcolor':ink,'axes.edgecolor':'#C6D4DC','axes.spines.top':False,'axes.spines.right':False,'xtick.color':gray,'ytick.color':gray,'font.size':9,'pdf.fonttype':42,'axes.titlepad':8})
def pair():
    f,ax=plt.subplots(1,2,figsize=(6.65,2.28),layout='constrained')
    for a in ax:
        a.grid(alpha=.4,color='#B9CCD2',lw=.55);a.set_axisbelow(True)
    return f,*ax
def save(f,s):f.savefig(s+'.pdf',bbox_inches='tight',pad_inches=.03);plt.close(f)
def title(a,s):a.set_title(s,fontsize=10,fontweight='bold',loc='left',color=ink)
from math import comb
from landscape import profile
f,a,b=pair()
r=np.linspace(0,1,501)
for ok,name,c in [(False,'Trapped',orange),(True,'Escape',teal)]:
    a.plot(r,[profile(x,2,ok) for x in r],c=c,lw=2.4,label=name)
    b.plot(r, (1+(np.minimum(0,r**4*(1-2*r**2)) if ok else r**4*(1-2*r**2)))**2,c=c,lw=2.1)
a.set(xlabel='Allowed radius',ylabel='Minimum loss',xlim=(0,1),ylim=(-.04,1.11),xticks=[0,.25,.5,.75,1])
b.set(xlabel='Bypass coordinate',ylabel='Minimum loss',xlim=(0,.79),ylim=(.85,1.1),xticks=[0,.2,.4,.6])
title(a,'Best point in a ball'); title(b,'Cost of reaching the known fit')
a.legend(loc='lower left',frameon=False,fontsize=8)
b.scatter([1/np.sqrt(3)],[784/729],color=orange,zorder=5,s=18)
b.text(.25,1.069,'784 / 729',color=orange,fontweight='bold',size=8)
b.text(.38,.967,'Escape',color=teal,fontweight='bold',size=8)
save(f,'radius')
f,a,b=pair()
ks=np.arange(3,11)
a.step(ks,ks-ks%2,where='mid',color=teal,lw=2.0);a.scatter(ks,ks-ks%2,color=teal,s=23)
a.set(xticks=ks,xlabel='Positions per row',ylabel='Required order',yticks=[2,4,6,8,10])
ns=np.arange(4,41)
for d,c in [(2,teal),(4,orange),(6,ink)]:
    b.semilogy(ns,[sum(comb(n,j) for j in range(2,d+1,2)) for n in ns],lw=2,label='Order '+str(d),color=c)
b.legend(frameon=False,fontsize=7,loc='upper left')
b.set(xlabel='Number of coordinates',ylabel='Probe count',xticks=[5,10,20,30,40])
title(a,'Symmetry removes odd orders');title(b,'Exact reconstruction budget')
save(f,'degree')
f,a,b=pair()
n=np.arange(1,21)
a.semilogy(n,2.**n,c=orange,lw=2.3);a.semilogy(n,n+1,c=teal,lw=2.3)
a.text(8,7e4,'One bit',color=orange,fontweight='bold',size=8)
a.text(10,3,'Values',color=teal,fontweight='bold',size=8)
a.set(xlabel='Hidden choices',ylabel='Queries',xticks=[1,5,10,15,20])
title(a,'Queries to identify or hit')
r=np.geomspace(.001, .5,200)
for k,c in [(3,teal),(4,orange),(6,ink)]:
    d=k-k%2
    b.loglog(r,2*r**(2*d)-r**(4*d),c=c,lw=2,label='Row size '+str(k))
b.set(xlabel='Allowed radius',ylabel='Loss decrease')
b.legend(loc='lower right',frameon=False,fontsize=7)
title(b,'Resolution near the origin')
save(f,'channels')
