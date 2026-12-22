"""Recreate all four vector figures from model equations."""
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from scipy.linalg import expm
from models import deep,delay
from area import bound
ink='#122F46';teal='#027770';blue='#446696';orange='#B54816';gray='#516575'
plt.rcParams.update({'text.color':ink,'axes.labelcolor':ink,'axes.edgecolor':'#C6D4DC','axes.spines.top':False,'axes.spines.right':False,'xtick.color':gray,'ytick.color':gray,'font.size':9,'pdf.fonttype':42,'axes.titlepad':8})
def pair():
    f,ax=plt.subplots(1,2,figsize=(6.65,2.43),layout='constrained')
    for a in ax:
        a.grid(alpha=.38,color='#B9CCD2',lw=.6)
        a.set_axisbelow(True)
    return f,*ax
def save(f,s):f.savefig(s+'.pdf',bbox_inches='tight',pad_inches=.03);plt.close(f)
def title(a,s):a.set_title(s,fontsize=10,fontweight='bold',loc='left',color=ink)
def label(a,x,y,s,c):a.text(x,y,s,fontsize=8,color=c,fontweight='bold')
f,a,b=pair()
D=np.linspace(0,10,300);q=np.exp(-D)
a.plot(D,bound(D),color=teal,lw=2.3);a.set(xlabel='D, from the dual witness',ylabel='Fixed area / best area',ylim=(.7,6.1))
for x in (2,4,8):
    a.scatter([x],[bound(x)],s=18,c=orange,zorder=5);label(a,x-.69,bound(x)+.42,'%.2f'%bound(x),orange)
title(a,'Sharp maximum gain')
d=2;rho=np.exp(-d)
u=np.linspace(.00001,d,501)
x=rho*(1+u);y=rho*np.sqrt(np.expm1(2*u)-2*u-u*u)
b.plot([0,x[-1]],[0,y[-1]],ls='--',c=gray,lw=1.1)
b.plot(np.r_[0,rho,x],np.r_[0,0,y],c=teal,lw=2.3)
b.scatter([0,rho,x[-1]],[0,0,y[-1]],s=22,color=[ink,orange,ink],zorder=4)
b.annotate('',xy=(x[300],y[300]),xytext=(x[360],y[360]),arrowprops=dict(arrowstyle='-|>',lw=2.1,color=teal))
label(b,.287,.93,'Start',ink);label(b,.074,.064,'Switch',orange);label(b,.006,.122,'Fit',ink)
b.set(xlabel='Along the dual witness',ylabel='Transverse residual',xlim=(-.02,.46),ylim=(-.06,1.06))
title(b,'An optimal residual path, D = 2')
save(f,'frontier')
f,a,b=pair()
def figdiag(n,d):
    h=d/n
    x=np.exp(-2*h*np.arange(n+1))
    v=np.diff(np.r_[0,1/(x[1:]+x[:-1]),1/x[-1]])
    y=x*np.sqrt(v)
    R=v@x
    levels=np.geomspace(1,x[-1]**2*.0001,2000)[:,None]
    t=(np.maximum(0,np.log(x**2/levels))*v).sum(1)/2
    errors=(v*np.minimum(x**2,levels)).sum(1)
    return t/(R*R/2),errors, (y**2*np.exp(-2*t[:,None]*x[None,:]/R)).sum(1)
t,e,s=figdiag(8,3.)
a.plot(t,s,c=blue,lw=2,label='Best fixed for area');a.plot(t,e,c=teal,lw=2,label='Scheduled')
a.set(xscale='log',yscale='log',xlim=(.001,20),ylim=(1e-4,1.5),xlabel='Time / optimal fixed area',ylabel='Squared residual')
a.legend(frameon=False,fontsize=8,loc='lower left')
title(a,'Nine independent coordinates')
n=np.arange(1,101);h=4/n
from area import limit
r=(1+n*np.tanh(h))**2/(1+n*(np.tanh(h)+h/np.cosh(h)**2))
b.plot(n,[limit(z) for z in np.exp(-4)*(1+n*np.tanh(h))],c=orange,lw=1.8,label='Applicable bound')
b.scatter(n[:20],r[:20],c=teal,s=14,zorder=4,label='Achieved');b.plot(n[19:],r[19:],c=teal,lw=1.7)
b.set(xscale='log',xlabel='Number of intervals',ylabel='Area ratio',ylim=(1.85,3.55))
b.legend(frameon=False,fontsize=8,loc='lower right')
title(b,'Approaching sharpness, D = 4')
save(f,'diagonal')
f,a,b=pair()
D=np.diag([1.,4.,4.]);B=np.array([[0.,0.,1.],[0.,0.,-2.],[1.,-2.,0.]])
M=D+B;y=np.array([1.,1.,0])/np.sqrt(2.)
t=np.linspace(0,1,301)
r=np.array([expm(-s*M)@y for s in t])
cost=((y@np.linalg.solve(M,y))+(r*(r@(np.linalg.inv(D)-np.linalg.inv(M)))).sum(1))/2
a.plot(t,r[:,2],c=teal,lw=2);a.axhline(0,ls='--',lw=1,c=gray)
a.set(xlabel='Pulse duration',ylabel='Third residual coordinate')
title(a,'A new direction opens')
b.axhline(.3125,ls='--',color=blue,lw=1.5);b.plot(t,cost,lw=2,color=teal)
b.scatter([.5],[cost[150]],color=orange,s=24,zorder=3)
label(b,.23,.31268,'Optimal fixed',blue);label(b,.35,.30858,'0.30807',orange)
b.set(xlabel='Pulse duration',ylabel='Total squared-error area',ylim=(.3075,.3134))
title(b,'Switch once, then hold D')
save(f,'pulse')
f,a,b=pair()
for ax,plot,heading in [(a,lambda n:[deep(n,False),deep(n,True)],'Three trainable weights'),(b,lambda n:[delay(4,n),np.log(3)],'Matching four derivative orders')]:
    n=np.arange(2,17);v=np.array([plot(int(i)) for i in n])
    for i,c,tag in [(0,orange,'Slow start'),(1,teal,'Fast start')]:ax.semilogy(n,v[:,i],lw=2,c=c,label=tag)
    ax.set(xlabel='Scale index n',ylabel='Time to threshold',xticks=[2,6,10,14,16])
    ax.legend(loc='upper left',fontsize=8,frameon=False);title(ax,heading)
save(f,'delays')
