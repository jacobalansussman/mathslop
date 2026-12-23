"""Generate the three figures from the accompanying test records."""
import json
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import FuncFormatter
ink='#172f48';teal='#08726a';orange='#b94916';gray='#536c82'
plt.rcParams.update({'text.color':ink,'axes.labelcolor':ink,'axes.edgecolor':'#c6d4dc',
 'axes.spines.top':False,'axes.spines.right':False,'xtick.color':gray,'ytick.color':gray,
 'font.size':9,'pdf.fonttype':42,'axes.titlepad':9})
def read(name):
    with open(name+'.json') as f:return json.load(f)
def fig(height=2.35):
    f,(a,b)=plt.subplots(1,2,figsize=(6.6,height),layout='constrained')
    for ax in (a,b):ax.set_axisbelow(True);ax.grid(alpha=.4,color='#b9ccd2',lw=.55,axis='y')
    return f,a,b
def title(a,s):a.set_title(s,fontsize=10,fontweight='bold',loc='left',color=ink)
def save(f,s):f.savefig(s+'.pdf',bbox_inches='tight',pad_inches=.03);plt.close(f)
f,a,b=fig(2.36)
dat=read('selectprobe')
levels=[dat['candidates'][i] for i in (0,1,3)]
u=np.arange(4,9)
for j,(r,c) in enumerate(zip(levels,[gray,orange,teal])):
    a.bar(u+(j-1)*.24,r['ranks'][1],width=.225,color=c,label='%d values'%len(r['alphabet']))
a.set_xticks(u);a.set_xlabel('Coordinates in the union');a.set_ylabel('Rank');a.legend(fontsize=7.6,frameon=False,loc='upper left')
title(a,'What the probe can see')
s=read('noisy');h=s['search']['calls']+[s['fit']['samples']]
b.bar(range(3),h,color=[teal,teal,orange],width=.62)
for j,v in enumerate(h):b.text(j,v+130,f'{v:,}',ha='center',fontsize=8)
b.set_xticks(range(3),['Variables','Pairs of\nvariables','Fit'])
b.set_ylim(0,6200);b.set_ylabel('Scalar readings');title(b,'Where the readings went')
save(f,'measure')
f,a,b=fig()
vals=read('collision')['collapse'][1:]
x=[d['step'] for d in vals];y=[d['threshold'] for d in vals]
a.semilogy(x,y,'o-',color=teal,ms=4);a.axhline(2**-26,color=orange,ls='--',label='Test noise budget')
a.set_xticks([1,2,4,6,8,10]);a.set_xlabel(r'Closeness index $j$');a.set_ylabel('Noise at ambiguity')
a.legend(fontsize=7,frameon=False);title(a,'When two probe values approach')
t=np.linspace(.78,1,401)
for i,j,c in [(6,8,gray),(8,10,teal)]:b.plot(t,t**(2*i)-t**(2*j),label=f'Powers {i} and {j}',color=c)
b.axvline(.8**.25,color=orange,ls='--',lw=1)
b.set_xlabel('Scale multiplier');b.set_ylabel('Output gap per unit signal')
b.legend(fontsize=7,frameon=False,loc='lower center')
title(b,'Selecting a second measurement')
save(f,'gaps')
f,a,b=fig()
trials=np.array(read('series')['trials'])
for j,p in enumerate([6,8,10]):
    r=trials[trials[:,0]==p]
    a.scatter(r[:,1],r[:,2],color=[gray,teal,orange][j],s=18,label=f'Power {p}')
a.set_yscale('log');a.set_xlabel('Readings per task');a.set_ylabel('Peak coefficient error')
a.legend(fontsize=7,loc="center left",frameon=False);title(a,'All 36 hidden tasks')
err=np.array([s[3]-s[2] for s in read('noisy')['effects']])*10**6
b.bar(np.arange(1,8),err,color=[teal if x>=0 else orange for x in err])
b.axhline(0,color=ink,lw=.6)
b.set_xlabel('Active pair in sorted order');b.set_xticks(np.arange(1,8))
b.set_ylabel('Error in millionths');title(b,'The seven recovered effects')
save(f,'errors')
