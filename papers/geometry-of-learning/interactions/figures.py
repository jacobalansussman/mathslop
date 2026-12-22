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
def read(name):
    with open(name+'.json') as fp:return json.load(fp)
tests=read('laboratory')
fits=read('fit_checks')
sg=read('signs')['triples']
comp=read('merge')
ks=[a['k'] for a in tests]
f,a,b=pair()
q=np.array([r['n'] for r in sg])
a.loglog(q,[r['dense'] for r in sg],color=orange,lw=2,marker='.',label='All pairs')
a.loglog(q,[r['queries'] for r in sg],color=teal,lw=2,marker='.',label='Adaptive')
a.set(xlabel='Coordinates',ylabel='Score probes',xticks=[32,128,512,2048],xticklabels=['32','128','512','2048'])
a.legend(fontsize=8,loc='upper left',frameon=False)
title(a,'Eight hidden triples')
x=np.arange(49)
b.semilogy(x,2.**x,color=orange,lw=2,label='All prefixes')
b.semilogy(x,comp['grouped']['widths'],color=teal,lw=1.6,label='Merged states')
b.set(xlabel='Assigned coordinates',ylabel='Count',xticks=[0,12,24,36,48],yticks=[1,1e3,1e6,1e9,1e12,1e15])
b.legend(fontsize=8,loc='upper left',frameon=False)
title(b,'Sixteen hidden triples')
save(f,'compare')
f,a,b=pair()
for i,r in enumerate(tests):
    xs=np.arange(r['menu'])/(r['menu']-1)
    a.scatter(xs,[r['k']]*len(xs),s=15,color='#D0DDE3')
    a.scatter(xs[r['learned']],[r['k']]*len(r['learned']),s=18,color=teal)
a.set(xlabel='Amplitude shift',ylabel='Row size',yticks=ks,xticks=[0,.25,.5,.75,1])
title(a,'Measurements selected')
b.semilogy(ks,[x['normalized_gain'] for x in fits],color=teal,lw=2,marker='o',ms=4)
b.set(xlabel='Row size',ylabel='Worst-case gain',xticks=ks)
title(b,'After normalizing the readings')
save(f,'head')
f,a,b=pair()
for arr,c,lab in zip(comp['pair_widths'],[orange,teal],['Separated','Interleaved']):
    a.plot(np.arange(len(arr)),arr,c=c,marker='o',ms=3,lw=1.8,label=lab)
a.set(xlabel='Assigned coordinates',ylabel='Distinct states',xticks=[0,4,7,10,14])
a.legend(fontsize=8,loc='upper left',frameon=False)
title(a,'Seven pairs in two orders')
b.plot(np.arange(49),comp['grouped']['widths'],color=teal,lw=1.8)
b.set(xlabel='Assigned coordinates',ylabel='Distinct states',xticks=[0,12,24,36,48])
title(b,'Grouping by recovered support')
save(f,'states')
