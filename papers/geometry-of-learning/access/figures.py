import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.colors import LinearSegmentedColormap
from attention import train
from flow import scale,simulate
ink='#132F48';teal='#01776E';orange='#B84812';gray='#536C82';pale='#E3EFF4'
plt.rcParams.update({'text.color':ink,'axes.labelcolor':ink,'axes.edgecolor':'#C6D4DC','axes.spines.top':False,'axes.spines.right':False,'xtick.color':gray,'ytick.color':gray,'font.size':9,'pdf.fonttype':42,'axes.titlepad':8})
def pair():
    f,ax=plt.subplots(1,2,figsize=(6.65,2.28),layout='constrained')
    for a in ax:
        a.grid(alpha=.4,color='#B9CCD2',lw=.55);a.set_axisbelow(True)
    return f,*ax
def save(f,s):f.savefig(s+'.pdf',bbox_inches='tight',pad_inches=.03);plt.close(f)
def title(a,s):a.set_title(s,fontsize=10,fontweight='bold',loc='left',color=ink)
def label(a,x,y,s,c):a.text(x,y,s,fontsize=8,color=c,fontweight='bold')
f,a,b=pair()
q=np.arange(13);M=(255/256)**q
a.plot(q,-np.log2(M)+q*5,c=orange,lw=2.2);a.plot(q,-np.log2(M),c=teal,lw=2.2)
a.set(xlabel='Completed obligations',ylabel='Surprisal in bits',xticks=[0,3,6,9,12],ylim=(-3,63))
label(a,.1,45,'One proof',orange);label(a,5,5,'All valid proofs',teal)
title(a,'What one route misses')
q=np.arange(1,13)
b.semilogy(q,2.**(5*q),c=orange,lw=2.2); b.semilogy(q,2+0*q,c=teal,lw=2.2)
label(b,1,2e14,'Full histories',orange);label(b,3,35,'Peak live keys',teal)
b.set(xlabel='Number of obligations',ylabel='Count',xticks=[1,3,6,9,12],ylim=(.3,1e20),yticks=[1,1e6,1e12,1e18])
title(b,'What merging preserves')
save(f,'routes')
f,a,b=pair()
n=np.arange(2,15,2)
for ax,is_fast in [(a,False),(b,True)]:
    times=[];sc=[]
    for j in n:
        h=2.**(-int(j));paths=[[h*h,1.]] if is_fast else [[h,h]]
        sc.append(scale(paths));times.append(simulate(paths)*sc[-1])
    scale_fn=ax.plot if is_fast else ax.semilogy
    scale_fn(n,times,'o-',c=teal,lw=2,ms=4,label='Flow time')
    scale_fn(n,sc,'--',c=orange,lw=1.8,label='Scale S')
    title(ax,'Unequal start, linear time' if is_fast else 'Equal start, exponential time')
    ax.set(xlabel='Scale index n',ylabel='Time to halve residual',xticks=n)
    ax.legend(frameon=False,fontsize=8)
save(f,'scales')
f,a,b=pair()
x=np.arange(9)
for r,c in [(5,orange),(3,gray),(1,teal)]:
    a.plot(x,r*8-(r-1)*x,marker='o',ms=3.5,label='r = '+str(r),c=c,lw=1.8)
a.set(xlabel='Shared bits',ylabel='Worst-case cost in bits',ylim=(5,42))
a.legend(frameon=False,fontsize=8)
title(a,'Eight independent goals')
b.plot([0,1,3],[0,3,6],color=teal,lw=2)
b.scatter([0,1,2,3],[0,3,4,6],color=orange,s=26,zorder=3)
b.vlines(2,4,4.5,color=ink,ls='dotted')
b.set(xlabel='Rank budget',ylabel='Covered coordinates',xticks=range(4),ylim=(-.4,6.6))
title(b,'Mixing across independent copies')
label(b,.05,5.1,'Concave envelope',teal)
label(b,1.1,.65,'One-copy maximum',orange)
save(f,'memory')
bits,perm,tr,te,p,c,W,U,v=train()
V=np.exp(W-W.max(axis=1,keepdims=True));V/=V.sum(axis=1,keepdims=True)
fig,axs=plt.subplots(1,2,figsize=(6.45,2.62),layout='constrained')
for ax,T,t in zip(axs,[np.eye(12)[perm],V],['Required slot for each query','Learned attention weights']):
    ax.imshow(T,cmap=LinearSegmentedColormap.from_list('teals',['#F0F5F6',teal]),vmin=0,vmax=1)
    ax.set(xlabel='Goal slot',ylabel='Query index',xticks=[0,3,6,9,11],yticks=[0,3,6,9,11])
    title(ax,t)
save(fig,'routing')
