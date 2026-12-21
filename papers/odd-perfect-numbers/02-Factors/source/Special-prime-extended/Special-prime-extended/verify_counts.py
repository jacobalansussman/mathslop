"""Use exact fractions to check the final bounds and agreement between the two sieves."""
from fractions import Fraction as Q
from pathlib import Path
import re
import sys


def need(flag, message):
    if not flag:
        raise ArithmeticError(message)


def numbers(line):
    return list(map(int, re.findall(r'\d+',line)))


def verify(shortpath, longpath, boundpath):
    core=Path(boundpath).read_text()
    need('PASS: finite arithmetic only.' in core, 'analytic constant checks')
    need(Q(core.split('external > ')[1].split()[0])>Q('0.0272'), 'external reciprocal bound')
    short=Path(shortpath).read_text().splitlines()
    long=Path(longpath).read_text().splitlines()
    total,_,a,_,b,c=numbers(short[1])
    sm,scale=numbers(short[2])
    excess,scale2=numbers(short[3])
    t0,x,y,z=numbers(long[0])
    need(total==a+b+c and [a,b,c]==[x,y,z], 'first cutoff counts disagree')
    need(numbers(long[2])[1:]==[sm,excess], 'rounded sums disagree')
    need(scale==scale2==10**17 and t0==90000000000, 'first scale')
    need(excess==sm-total*(scale//t0),'first excess')
    T,x,y,z=numbers(long[1])
    val,credit,weighted,D=[numbers(t)[0] for t in long[3:7]]
    need(T==360000000000 and D==180000000000000000 and D%T==0,'second scale')
    need(credit==val-(x+y+z)*(D//T) and 0<weighted<=credit,'second excess')
    bound=Q(272,10000)
    A=(bound-Q(excess,scale))*t0
    M=(bound-Q(credit,D))*T
    W=(bound-Q(weighted,D))*T
    need(A>743329642,'short lower bound')
    print('90 billion overlap and both rounded sums agree.')
    print('total survivors =',x+y+z)
    print('distinct squares >',M,'and thus >',int(M))
    print('sum of half exponents >',W,'and thus >',int(W))
    print('log10 of special prime power >',16*int(W))


if __name__=='__main__':
    verify(*sys.argv[1:])
