"""imports and the rounding helper used by chain.py"""
import sys; from big0 import *; import endcert,json
fz=lambda x,b=40:arb(fmpq(int(round(x*2**b)),2**b))
