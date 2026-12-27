"""Recenter an existing integer certificate at a rational visibility."""
from fractions import Fraction
from pathlib import Path
import struct
import sys
if __name__=='__main__':
    src,v,dst=sys.argv[1:]
    v=Fraction(v)
    if not 0<v<1 or v.denominator>10**7:raise ValueError('invalid test point')
    if Path(dst).exists():raise ValueError('choose a fresh output filename')
    Path(dst).write_bytes(struct.pack('<II',v.numerator,v.denominator)+Path(src).read_bytes()[8:])
