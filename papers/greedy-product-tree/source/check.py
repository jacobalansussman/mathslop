#!/usr/bin/env python3
"""Numerical checks for the note on OEIS A372031.  Exact integer arithmetic.

usage: python3 check.py [number_of_tree_steps]
"""
import json, sys, time

OEIS = [1,2,3,6,4,12,5,30,7,28,8,96,9,45,10,300,11,77,13,364,14,112,15,1440,
        16,144,17,765,18,180,19,5700,20,220,21,1617,22,286,23,8372,24,336,25,
        2800,26,390,27,38880,29,464,31,4464,32,544,33,25245,34,612,35]

def val(x, p):
    c = 0
    while x % p == 0:
        x //= p; c += 1
    return c

def run(n):
    a = [None, 1, 2]                 # 1-indexed; a[2k+1]=L_k, a[2k+2]=L_k*a[k+1]
    used = {1, 2}
    low = 3                          # least unused integer
    primes = (2, 3, 5, 7, 11)
    S = {p: [0]*(2*n+3) for p in primes}
    S[2][2] = 1
    sumL = {p: 0 for p in primes}
    maxL = 0; total_skips = 0; nonempty = 0; max_skip = 0
    rows = []; marks = {10**i for i in range(1, 9)} | {n}
    for k in range(1, n+1):
        P = a[k+1]
        while low in used: low += 1
        x = low; skips = 0
        while True:
            if x not in used:
                if x*P not in used: break
                skips += 1
            x += 1
        L, R = x, x*P
        assert L <= 4*k+1                               # Lemma 2(i)
        a += [L, R]; used.add(L); used.add(R)
        maxL = max(maxL, L); total_skips += skips
        nonempty += skips > 0; max_skip = max(max_skip, skips)
        for p in primes:
            vL = val(L, p); sumL[p] += vL
            s = S[p]
            vP = s[k+1]-s[k]
            s[2*k+1] = s[2*k]+vL
            s[2*k+2] = s[2*k+1]+vL+vP                    # v_p(R)=v_p(L)+v_p(P)
            assert s[2*k+2] == s[k+1] + 2*sumL[p] + (p == 2)   # identity (2)
        if k in marks:
            while low in used: low += 1
            rows.append(dict(k=k, least_unused=low, max_left=maxL,
                max_left_over_k=round(maxL/k,5), total_skips=total_skips,
                steps_with_a_skip=nonempty, largest_skip=max_skip,
                mean_val_left={p: round(sumL[p]/k,5) for p in primes},
                small_right_children=sum(1 for i in range(1,k+1) if a[2*i+2] <= 4*k+1)))
    assert len(used) == len(a)-1                         # all terms distinct
    return a, rows

if __name__ == "__main__":
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
    t = time.time()
    a, rows = run(n)
    assert a[1:len(OEIS)+1] == OEIS, "mismatch with OEIS data"
    assert a[1:7] == [1,2,3,6,4,12]
    out = dict(steps=n, terms=2*n+2, matches_oeis_terms=len(OEIS), rows=rows)
    json.dump(out, open("results.json","w"), indent=1)
    print(json.dumps(out, indent=1)); print("seconds", round(time.time()-t,1))
