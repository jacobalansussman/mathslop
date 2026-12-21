#!/usr/bin/env python3
"""Check the additional size lower bound from the truncated sieve integrals."""
from broaden import *
from pathlib import Path

def total(first,mass,zmax,extra=0,steps=600):
    # fixed upper endpoint 10^28, ensuring only one sieve dependency
    require(zmax<10**28 and zmax>T,'end')
    u0=2*10**13
    require(25*3*u0**2>zmax and u0<25*3*Y**2,'one level')
    # For t <= zmax, bound reciprocal mass of C_j through u(t)
    # by direct initial sums plus the uncorrected integral and endpoint.
    mtotal=0
    tops=[]
    for j,n in [(3,4),(5,2)]:
        # n is the number of allowed residue classes modulo m
        m=8-j
        x=low(T)
        k=K0*K[j]
        val=Q(0); worst=Q(0)
        end=high(zmax)
        step=up(end-x,steps)
        while x<end:
            y=min(x+step,end)
            v2=y-low(25*m)
            correction=Q(0)
            if v2>=2*low(Y):
                # All sources in progression m plus q and the exceptions.
                v=up(v2,2)
                base=Q(first[m]+extra,D)+Q(1,Y)
                if v>low(T):
                    require(v<low(25*3*Y**2),'no correction in auxiliary count')
                    a=low(T)+h(m)
                    b=v+h(m)
                    base+=K0*K[m]*((upper(a)-lower(b))/(delta-1)+upper(b)*U/b)
                den=v2+2*B[j]
                w=Q(den-2*low(Y)+10*U,den)
                correction=Q('1.005')*(j-1)*base*w*(1+199*w)/200
                worst=max(worst,correction)
            require(0<=correction<1,'loss')
            val+=ceilscale(k/(1-correction)/(delta-1)*(upper(x+h(j))-lower(y+h(j))))
            x=y
        # Integral of the subtracted term with the part above zmax added back.
        endlo=low(zmax)+h(j)
        val+=ceilscale(K[j]*Q(T,zmax)*upper(endlo)*U/endlo-cut(j))
        # Zero hits cost less than 1e-6 in each class.
        require(4*10**12<25*m*T,'zero hits')
        val+=D//10**6
        tops.append(show(ceilscale(worst)))
        mtotal+=n*val
    lower_mass=MINUS-Q(mass+extra+mtotal,D)
    return int(zmax*lower_mass),show(mtotal),tops

if __name__=='__main__':
    import sys
    if len(sys.argv)!=2:raise SystemExit('Usage: python3 total_count.py PATH_TO_LOG_DIRECTORY')
    d=Path(sys.argv[1])
    require('PASS: logs and finite comparisons only.' in (d/'broaden.log').read_text(),'run broaden first')
    s,m=totals(d/'squares.log',d/'progressions.log')
    zmax=12*10**26
    for extra in [0,D//1000]:
        count,integral,peaks=total(s,m,zmax,extra,100)
        print('allowance',show(extra),'endpoint logs',low(T),high(zmax))
        print('maximum relative losses',*peaks,'sum of six truncated bounds <=',integral)
        print('assigned primes above T >',count)
        require(count>10**25,'count')
        require(logs(10)[0]>2*D,'factorial digits')
    print('PASS: truncated count arithmetic only.')
