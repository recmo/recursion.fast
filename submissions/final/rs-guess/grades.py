"""15/12/9 Merkle grades. The default package keeps its original wire format."""
from joint import paths, width

# sites, draws, baseAllow, paidLimit from TrialReader and JointBinding
LAYOUT = ((15204352,15,112020,4902385640642),
          (3801088,12,8120,5553547296460),
          (2752512,9,770,4780808441939))


def required_bits(a, q, ticket, r, bank):
    """Minimum short width, falling back to the separate 248-bit top band."""
    def ceil_log_ratio(x, y):
        return ((x-1)//y).bit_length()
    mean = ceil_log_ratio((1895 << 238)*((a+(1 << r))**q-a**q), bank*a**q)
    retro = ceil_log_ratio((((33 << 51)*ticket)+4440) << 139, 1895-bank)
    return min(248, max(mean, retro))


def schedule(bank):
    return tuple(tuple(required_bits(a,q,t,r,bank) for r in range((n-1).bit_length()))
                 for n,q,a,t in LAYOUT)


BITS = schedule(1841)
BYTES = tuple(tuple((b+7)//8 for b in row) for row in BITS)
BYTE_BITS = tuple(tuple(8*w for w in row) for row in BYTES)


def stage_native(dest):
    from stage_opening import edit
    edit(dest/'tree_shared.rs',
         ('i == 0 && left < 3', f'left < {[row.count(29) for row in BYTES]}[i]'),
         ('[6, 3, 2][i]', f'{[sum(w<=30 for w in row) for row in BYTES]}[i]'))


def stage_lean(dest):
    from stage_opening import edit
    edit(dest/'TrialReader.lean',
         ('l = .first ∧ r < 3', 'r < (match l with | .first => 7 | .middle => 4 | .last => 1)'),
         ('.first => 6 | .middle => 3 | .last => 2', '.first => 14 | .middle => 11 | .last => 8'))
    edit(dest/'JointBinding.lean',
         ('t = 0 ∧ height t - d < 3', 'height t - d < (if t = 0 then 7 else if t = 1 then 4 else 1)'),
         ('if t = 0 then 6 else if t = 1 then 3 else 2', 'if t = 0 then 14 else if t = 1 then 11 else 8'))
    edit(dest/'JointPrice.lean',
         ('k = 0 ∧ r < 3', 'r < ![7,4,1] k'),
         ('![6,3,2] k', '![14,11,8] k'),
         ("""  have h : r < 6 := by
    by_contra! h
    have h3 : ¬r < 3 := by omega
    have h2 : ¬r < 2 := by omega
    fin_cases k <;> simp [width,h3,h2,not_lt.mpr h] at short""",
          """  have h : r < 14 := by
    by_contra! h
    fin_cases k <;> simp [width, show ¬r < 7 by omega, show ¬r < 4 by omega,
      show ¬r < 1 by omega, show ¬r < 14 by omega, show ¬r < 11 by omega,
      show ¬r < 8 by omega] at short"""),
         ('fin_cases k <;> interval_cases r <;> decide',
          'revert short; fin_cases k <;> interval_cases r <;> decide'),
         ("""  by_cases a : r < 3 <;> by_cases b : r < 6 <;> by_cases c : r < 2 <;>
    cases l <;> simp [index,width,a,b,c]""", "  cases l <;> rfl"))


if __name__ == '__main__':
    counts = [paths(i,n,q,counts=True) for i,(n,q,_,_) in enumerate(LAYOUT)]
    def saving(rows):
        return sum(c*(8*width(i,r)-b) for i,row in enumerate(rows)
                   for r,(c,b) in enumerate(zip(counts[i],row,strict=True)))/8
    print('whole byte',float(saving(BYTE_BITS)))
    best = max((saving(schedule(b)),b) for b in range(1,1895))
    for b in dict.fromkeys((1841,1583,best[1])):
        print('bank',b,'retro',1895-b,'unrounded savings',float(saving(schedule(b))),schedule(b))
