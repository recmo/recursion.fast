"""Join the generated counts and kernel medians in the run directory."""
import csv
from pathlib import Path
import sys


def lines(name):
    return [line.split() for line in Path(name).read_text().splitlines()]


out = csv.writer(sys.stdout, lineterminator='\n')
out.writerow(('shape queries pi_bytes signed_file_bytes trace_bytes trace_blocks raw_cells '
              'release_kept release_typed bits release_terms active_state_words padded_state_words '
              'release_pages dense_lower_pages release_forward_ms release_transpose_ms '
              'pass1_typed pass1_terms pass1_dense_pages pass2_typed pass2_terms '
              'pass2_forward_ms pass2_transpose_ms aligned_words aligned_pages spare_words '
              'public_bytes extra_queries modeled_permutations native_prepare_ns').split())
base = {r[0].split('.')[0]:r[2:] for r in lines('bench')}
prep = {tuple(r[:3]):r[3] for r in lines('native')}
for a,b,c,t in zip(lines('allresults'), lines('packed'), lines('aligned'),
                   lines('dense2')[2::3], strict=True):
    assert a[0]==b[0]==c[0] and t[1]==c[2]
    h,x,y,_,_,mode = a[0].split('-')
    out.writerow(a+base[a[0]]+b[1:3]+[b[6]]+c[1:3]+t[2:]+c[5:]+
                 [prep[h,x,y] if mode=='2' else ''])
