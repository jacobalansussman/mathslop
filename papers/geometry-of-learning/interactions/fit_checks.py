"""Fit each decoder and test exact dual certificates and every hit count."""
from learner import *
import json

def key(x):
    return str(x)
def tests():
    reports=[]
    for k in range(3,11):
        p=power(k); C=scale(k)
        head,dual,pivots=train(k)
        readings=[[C*(F(j*h,p)-F(k,2))**p for j in range(p+1)] for h in range(k+1)]
        for h,v in enumerate(readings):
            require(sum(a*v[j] for j,a in head.items())==(h==k))
        e=[sum(u*row[j] for u,row in zip(dual,readings)) for j in range(p+1)]
        require(max(map(abs,e))==1 and dual[-1]==sum(map(abs,head.values())))
        slack=dual[-1]*C*F(k,2)**p
        reports.append(dict(k=k,channels={str(j):key(a) for j,a in head.items()},
                            dual=list(map(key,dual)),pivots=pivots,noise_gain=key(dual[-1]),
                            normalized_gain=float(slack),normalized_threshold=float(1/(2*slack))))
    return reports
if __name__=='__main__':print(json.dumps(tests(),indent=2))
