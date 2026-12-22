import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
ink='#132F48';teal='#01776E';orange='#B84812';gray='#536C82';pale='#E3EFF4'
plt.rcParams.update({'text.color':ink,'axes.labelcolor':ink,'axes.edgecolor':'#C6D4DC','axes.spines.top':False,'axes.spines.right':False,'xtick.color':gray,'ytick.color':gray,'font.size':9,'pdf.fonttype':42,'axes.titlepad':8})
def pair():
    f,ax=plt.subplots(1,2,figsize=(6.65,2.28),layout='constrained')
    for a in ax:
        a.grid(alpha=.4,color='#B9CCD2',lw=.55);a.set_axisbelow(True)
    return f,*ax
def save(f,s):f.savefig(s+'.pdf',bbox_inches='tight',pad_inches=.03);plt.close(f)
def title(a,s):a.set_title(s,fontsize=10,fontweight='bold',loc='left',color=ink)
import json
from math import comb
def read(name):
    with open(name+'.json') as f:return json.load(f)
f,a,b=pair()
x=np.arange(3,13)
a.plot(x,2*(x-x%2),label='Note 4',color=teal,marker='o',ms=4,lw=1.8)
a.plot(x,(3*x+1)//2,label='Least sufficient power',color=orange,marker='.',linestyle='--')
a.legend(fontsize=7,frameon=False,loc='upper left')
a.set(xlabel='Distinct coordinates per row',ylabel='Power',xticks=[3,5,7,9,11])
title(a,'Pair recovery from one response')
g=np.arange(3)
b.bar(g-.17,[1,2,3],.34,color=orange,label='Three coordinates')
b.bar(g+.17,[1,1,2],.34,color=teal,label='Four or more')
b.set(xticks=g,xticklabels=['Single','Pair','Triple'],ylabel='Streams required',yticks=[0,1,2,3],ylim=(0,3.6))
b.legend(loc='upper left',fontsize=7,frameon=False)
title(b,'Worst case for the original powers')
save(f,'threshold')
f,a,b=pair()
X=read('blocks')['ranks']
for group,axis,k in [(X[2:4],a,3),(X[4:6],b,4)]:
    for e,col,delta in zip(group,[orange,teal],[-.17,.17]):
        d=e['blocks']; lab='Power '+str(e['p'])
        xx=np.arange(k+1)+delta
        ratios=[r/n for l,m,n,r in d]
        axis.bar(xx,ratios,.34,color=col,label=lab)
        for x1,y,(l,m,n,r) in zip(xx,ratios,d):
            if r<n:axis.text(x1,y+.03,str(r)+'/'+str(n),color=ink,fontweight='bold',size=7,ha='center')
    axis.set(xticks=np.arange(k+1),xlabel='Shared coordinates',ylabel='Rank / columns',ylim=(0,1.33),yticks=[0,.5,1])
    axis.legend(loc='upper center',frameon=False,ncol=2,fontsize=7)
    title(axis,'Rows of size '+str(k))
save(f,'ranks')
f,a,b=pair()
samples=read('tangent')
for k,col in zip([3,4,5],[teal,orange,ink]):
    p=2*(k-k%2)
    den=sum((-1)**(k-h)*comb(k,h)*h**p for h in range(k+1))
    j=np.arange(1,23)
    alpha=2.**(-p*j)
    q=2**k*(36*k**(2*p)*alpha+2**(-80)/alpha)/den
    a.semilogy(j,q,lw=1.9,label='k = '+str(k),color=col)
    g=[r for r in samples if r['k']==k]
    lo,hi=g[0]['scale_exponents'][0],g[0]['scale_exponents'][-1]
    b.barh([k],[hi-lo+1],left=lo-.5,color=col,height=.48)
    b.text((lo+hi)/2,k,f'{lo} to {hi}',color='white',ha='center',va='center',size=8,fontweight='bold')
a.axhline(.5,color=gray,ls='--',lw=1)
a.set(ylabel='Error bound',xlabel='Scale exponent j',xticks=[1,5,10,15,20],yticks=[1e-9,1,1e9,1e18,1e27],ylim=(1e-12,1e30))
a.legend(fontsize=7,frameon=False,loc='upper left')
title(a,'Bias and noise at scale 2$^{-j}$')
b.set(xticks=[1,5,10,15,20],yticks=[3,4,5],xlabel='Scale exponent j',ylabel='Coordinates per row',xlim=(0,22))
title(b,'Certified rounding intervals')
save(f,'noise')
