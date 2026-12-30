"""Integer checks for the product lemma and a finite control on lost mass."""
from itertools import product
from fractions import Fraction
from math import isqrt, prod


def need(ok):
    if not ok:
        raise ArithmeticError("check failed")


def prime(x):
    return x >= 2 and all(x % p for p in range(2, isqrt(x)+1))


def G(e, x):
    return (x**e-1)//(x-1)


def valuation(a, p):
    j = 0
    while a % p == 0:
        j += 1
        a //= p
    return j


def search():
    # Keep the smallest product for each total valuation and supplier
    # count truncated at two. All available suppliers must have total
    # abundancy below two to use Section 5 in this minimum test.
    bases = [x for x in range(3, 5001, 2) if prime(x)]
    rows = []
    for d in (2, 4, 6, 8, 10, 14, 24):
        e = d+1
        outputs = {x:G(e,x) for x in bases}
        counts = [0]*5
        for y in bases:
            if e % y == 0:
                continue
            incidence = [(x, valuation(s,y)) for x,s in outputs.items() if s%y == 0]
            counts[0] += len(incidence)
            for x,m in incidence:
                if not prime(e):
                    need(x**(d-1)>y**m)
                if x % e == 1:
                    need(x**d>y**m)
            for internal in (True,False):
                usable = [(x,m) for x,m in incidence if not internal or x%e == 1]
                if not internal and prod(outputs[x] for x,m in usable)>2*prod(x for x,m in usable)**d:
                    counts[4]+=1
                    continue
                best = {(0,0):1}
                for x,m in usable:
                    for (a,k),b in list(best.items()):
                        key = (a+m,min(k+1,2))
                        if a+m<=d:
                            best[key] = min(b*x,best.get(key,b*x))
                if (d,2) not in best:
                    continue
                z = best[d,2]
                if not prime(e):
                    need(z**(d-1)>y**d)
                elif internal:
                    need(z**(4*d*d)>y**(4*d*d+1))
                else:
                    need((6*z)**(d*d)>y**(d*d+1))
                counts[1+int(internal)] += 1
                if internal and z<y*y:
                    counts[3] += 1
        rows.append((d,*counts))
    print("d, incidences, general splits, residue-restricted splits, restricted products below y², abundancy skips")
    for row in rows:
        print(row)
    need(sum(r[2] for r in rows)>0 and sum(r[3] for r in rows)>0)


def lifts():
    # The first test is a genuine multiplicity (1,3) pair. It is not a
    # counterexample candidate, since z exceeds y. The additional lifts
    # exercise the same binomial identity without primality of z.
    d,x,z,y = 4,61,34716761,131
    need(all(prime(t) and t%(d+1)==1 for t in (x,z,y)))
    need(valuation(G(d+1,x),y)==1 and valuation(G(d+1,z),y)==3)
    need((x*z-1)%y==0)
    need((x*z)**(4*d*d)>y**(4*d*d+1))
    num=0
    for d in (4,6,10,12,16):
        e=d+1
        for y in range(2*e+1,500,2*e):
            if not prime(y):
                continue
            for x in range(2,y):
                if G(e,x)%y:
                    continue
                r = pow(x,-1,y)
                # Find the unique lift in the inverse residue.
                options=[k for k in range(r,y*y,y) if pow(k,e,y*y)==1]
                need(len(options)==1)
                z=options[0]
                b,c=G(e,x)//y,(x*z-1)//y
                H=sum(i*x**(d-i) for i in range(1,d+1))
                need(G(e,z)%(y*y)==0 and (b+c*H)%y==0)
                num+=1
    print("Prime inverse example and lifted congruences",num)
    need(num>0)


def lost_mass():
    # Every substochastic 3x3 matrix with 0 diagonal and half-unit
    # entries. Reject any set that could remain closed forever.
    inds=range(3)
    sets=[{i for i in inds if m & (1<<i)} for m in range(1,8)]
    count=0
    for entries in product(range(3),repeat=6):
        it=iter(entries)
        A=[[next(it) if i!=j else 0 for j in inds] for i in inds]
        if any(sum(row)>2 for row in A):
            continue
        if any(all(sum(A[i][j] for j in S)==2 for i in S) for S in sets):
            continue
        count+=1
        R=[[int(i==j) for j in inds] for i in inds]
        for n in range(1,10):
            R=[[sum(R[i][k]*A[k][j] for k in inds) for j in inds] for i in inds]
            need(all(8*R[i][i]<=7*2**n for i in inds))
            if n>=3:
                need(all(8*sum(row)<=7*2**n for row in R))
    print("Substochastic controls without closed subsets",count)
    need(count>0)


def window_checks():
    # Arithmetic margins in the all-time argument on all d through 300.
    for d in range(2,301,2):
        e=d+1
        omega=sum(prime(t) and e%t==0 for t in range(2,e+1))
        M=e*omega
        L=M+3
        den=2*d**(2*L)
        need(L*(den-1)>=(M+2)*den)
        need(2*d**L>(d+2)**2)
        need(den>=max(d*d,d*(4*d*d+1),d**M))
        if prime(e) and e>3:
            need(((2*e)**2+3*(2*e)+1)**(4*d)
                 < (2*e+1)**3*(2*e)**(8*d))
    # Binary walks on a small layered graph. A transition advances the
    # level by one. No revisit of p occurs within L phases. Integer powers
    # are kept over a common denominator, even after losing probability.
    windows=0
    for L in range(2,10):
        # Target is one of two vertices in level zero, represented by 0.
        f=[int(x==0) for x in range(2*L)]
        history=[]
        for t in range(5*L):
            history.append(f)
            if len(history)>=L:
                for x in range(2*L):
                    need(sum(history[t-j][x]*2**j for j in range(L))<=2**t)
                    windows+=1
            f=[f[(x+2)%(2*L)] + (0 if x==1 else f[(x+2)%(2*L)^1])
               for x in range(2*L)]
    print("Window margins through d=300 and disjoint-visit checks",windows)


def renewal():
    # All eighth-unit distributions on {1,2,3,4,infinity}. Check the
    # swap inequality by an independent exact renewal recurrence.
    count=0
    for a in product(range(9),repeat=4):
        if sum(a)>8:
            continue
        u=[Fraction(1)]
        for t in range(1,25):
            u.append(sum(a[j-1]*u[t-j] for j in range(1,min(t,4)+1))/8)
            need((24-max(a))*u[-1]<=16)
            count+=1
    # Direct finite preimage verification including the infinite wait,
    # represented by n+1 since it already overshoots every partial sum.
    n=5
    pre={}
    for seq in product((1,2,3,n+1),repeat=n+1):
        t=0
        for j,v in enumerate(seq):
            t+=v
            if t>=n:
                break
        if t!=n or seq[j]==seq[j+1]:
            continue
        other=seq[:j]+(seq[j+1],seq[j])+seq[j+2:]
        need(all(sum(other[:i])!=n for i in range(1,n+1)))
        pre[other]=pre.get(other,0)+1
    need(max(pre.values())==2)
    print("Renewal inequalities and swap images",count,len(pre))


if __name__=="__main__":
    search()
    lifts()
    lost_mass()
    window_checks()
    renewal()
