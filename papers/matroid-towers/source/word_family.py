#!/usr/bin/env python3
"""Generate a one-word instance from Section 5 (no membership oracle).
Example: python3 word_family.py example.json ab --relations aa bb
Presents an alphabet of one-letter generators; case indicates inversion.
"""
from argparse import ArgumentParser
from witness import audit, inv
from string import ascii_lowercase
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    p=ArgumentParser(description=__doc__)
    p.add_argument('out',help='output JSON')
    p.add_argument('word',help='nonempty word to test')
    p.add_argument('--relations',nargs='*',default=[],help='words to impose as identity')
    a=p.parse_args()
    letters=set((''.join(a.relations)+a.word).lower())
    if not a.word or not letters<set(ascii_lowercase):
        p.error('Use 1 to 25 ASCII letters as generators and a nonempty test word')
    t=next(x for x in ascii_lowercase if x not in letters)
    rel=[]
    for w in a.relations:
        if len(w)==1: rel.extend((w*2,w*3))
        elif w: rel.append(w)
    mark=a.word+t+inv(a.word)+inv(t)
    print('relations',rel,'marked commutator',mark)
    audit(tuple(rel+[mark]),a.out,exhaustive=False)
