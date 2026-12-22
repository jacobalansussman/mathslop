"""Small binary finite fields and the threshold representation in Note 4.
Only elementary field arithmetic is used. Rows are coefficient vectors.
"""
from finite import require


def remainder(n,d):
    while n and n.bit_length()>=d.bit_length():
        n ^= d << (n.bit_length()-d.bit_length())
    return n


class Field:
    def __init__(self,bits):
        require(bits>=1)
        self.q=1<<bits
        self.mod=next(c for c in range(self.q+1,2*self.q,2)
                      if all(remainder(c,d) for d in range(2,2**(bits//2+1))))
        self.inverse={x:next(y for y in range(1,self.q) if self.mul(x,y)==1)
                      for x in range(1,self.q)}

    def mul(self,a,b):
        x=0
        while b:
            if b&1:
                x ^= a
            a <<= 1
            b >>= 1
            if a & self.q:
                a ^= self.mod
        return x

    def dot(self,row,data):
        x=0
        for a,b in zip(row,data):
            x ^= self.mul(a,b)
        return x

    def rows(self,m,t=2):
        """m directions for t coefficient symbols, including infinity."""
        require(2<=t<=m<=self.q+1)
        result=[(0,)*(t-1)+(1,)]
        for x in range(m-1):
            v=[1]
            for j in range(t-1):
                v.append(self.mul(x,v[-1]))
            result.append(tuple(v))
        return result

    def hyperoval(self,m):
        """Any three rows determine three symbols in characteristic two."""
        require(4<=m<=self.q+2)
        return [(0,1,0)]+self.rows(m-1,3)

    def decode(self,rows,values):
        n=len(rows)
        require(all(len(r)==n for r in rows) and len(values)==n)
        mat=[list(row)+[val] for row,val in zip(rows,values)]
        for i in range(n):
            a=next(j for j in range(i,n) if mat[j][i])
            mat[a],mat[i]=mat[i],mat[a]
            inv=self.inverse[mat[i][i]]
            mat[i]=[self.mul(inv,x) for x in mat[i]]
            for j in range(n):
                if j!=i:
                    factor=mat[j][i]
                    mat[j]=[x^self.mul(factor,y) for x,y in zip(mat[j],mat[i])]
        return tuple(row[n] for row in mat)


def min_pair_block(m):
    require(m>=3)
    return 2*(m-2).bit_length()


def min_triple_block(m):
    require(m>=4)
    return 3*(m-3).bit_length()


def pentagon_encode(words):
    """Five 7-bit messages. Reserve bits 0 and 1 for the two incident edges."""
    require(len(words)==5 and all(0<=w<128 for w in words))
    common=tuple(((words[i]>>1)&1) ^ (words[(i+1)%5]&1) for i in range(5))
    private=tuple(w>>2 for w in words)
    return common,private


def pentagon_decode(i,common,local,previous,following):
    bit0=common[(i-1)%5]^((previous>>1)&1)
    bit1=common[i]^(following&1)
    return (local<<2)|(bit1<<1)|bit0
