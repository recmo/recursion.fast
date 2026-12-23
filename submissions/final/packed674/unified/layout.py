"""Price one transcript, counting query payloads and signature authentication."""
from dataclasses import dataclass
from math import ceil

# Operations are the Item4 events of the checked inner protocol.
def rounds(n, g):
    return [('E', n), ('G', g)]


def tree():
    return ([('K',4), ('G',5), ('D',16), ('E',8), ('G',1), ('E',21), ('G',3), ('D',4)]
            + 24 * (rounds(47,6) + 14 * rounds(2,2) + 11 * rounds(3,2) + rounds(3,2))
            + 8 * rounds(2,2) + [('E',64)])


def node():
    sponge = (12 * [('G',1)] + rounds(25,4) + [('D',6), ('E',1)]
              + 8 * (14 * rounds(2,2) + 11 * rounds(3,2) + rounds(3,2))
              + 7 * rounds(2,2) + [('E',1)] + 7 * rounds(2,2) + [('E',64)]
              + 17 * [('G',1)] + 12 * rounds(2,2) + [('E',6)])
    typed = (21 * [('G',1)] + 21 * rounds(2,2) + rounds(3,2) + 22 * rounds(2,2)
             + 3 * [('E',4)] + 3 * [('G',1)] + rounds(45,6))
    return sponge + typed


@dataclass(frozen=True)
class Plan:
    header: int
    width: int
    fold: int
    batch: int
    phases: tuple
    slices: int

    def items(self):
        return ([('cap',0), ('D',2*(14+self.fold)), ('E',2)]
                + [item for phase in self.phases for item in phase()]
                + [('B',0), ('G',self.batch), ('D',16*self.slices)]
                + self.fold * [('E',4), ('G',16), ('D',1)]
                + [('E',self.fold), ('B',0), ('cap',1), ('D',28), ('E',2),
                   ('pos',0), ('G',16), ('open',0)]
                + 5 * [('E',4), ('G',16), ('D',1)]
                + [('E',517), ('B',0), ('pos',1), ('open',1)] + 9 * rounds(2,2))

    def wire(self):
        lens = [7, 32+self.header]
        merkle = []
        ordered = lens.copy()
        pi = self.header
        buf = 0
        levels = [(27,22,8*self.width), (20,20,512)]
        for op, k in self.items():
            start = len(lens)
            if op in ('E','K'):
                size = k * (16 if op == 'E' else 8)
                pi += size
                buf += size
                continue
            if op == 'open':
                q, height, width = levels[k]
                path = (height-6)//2
                pi += q*(width+96*path)
                paths = q * ([width] + path*[128])
                merkle.extend(paths)
                ordered.extend(paths)
                continue
            if op == 'cap':
                assert buf == 0
                pi += 2048
                lens.extend([544]*4)
            elif op == 'D':
                lens.extend([32+buf]+[32]*(k-1))
            elif op == 'B':
                lens.append(32+buf)
            elif op in ('G','pos'):
                pi += 8
                lens.append(40+buf)
                if op == 'pos':
                    q, height, _ = levels[k]
                    lens.extend([32]*(ceil(q/(128//height))-1))
            else:
                raise ValueError(op)
            ordered.extend(lens[start:])
            buf = 0
        assert buf == 0 and not set(lens).intersection(merkle)
        assert sorted(ordered) == sorted(lens + merkle)
        return pi, ordered, len(merkle)

    def cost(self):
        pi, all_q, paths = self.wire()
        assert max(all_q) <= 1<<20 and len(all_q) <= 16384
        trace = sum(all_q) + 40*len(all_q)
        blocks = (trace+1)//136 + 1
        # The static WOTS schedule reserves three hashes per chain.
        auth = blocks + 133*3 + 32 + 16
        signed_words = 599 + ceil(pi/8) + sum(5+ceil(n/8) for n in all_q)
        return dict(pi=pi, queries=len(all_q), trace=trace, digest=blocks, auth=auth,
                    signed=pi+trace+4792, outer_words=9+2*signed_words,
                    largest=max(all_q), merkle=paths, chain=len(all_q)-paths)


NODE = Plan(840,98,7,17,(node,),1)
TREE = Plan(824,96,7,16,(tree,),1)
UNIFIED = Plan(952,194,8,17,(tree,node),2)

if __name__ == '__main__':
    for plan in [NODE,TREE,UNIFIED]:
        print(plan.width, plan.cost())
    # F is checked from the BEEP public header. The private circuit hashes A and B.
    assert UNIFIED.cost()["auth"] + 2 == 2501
    for plan, expected in [(NODE,(95800,886,158063)), (TREE,(129448,1226,216191))]:
        c = plan.cost()
        assert (c['pi'], c['queries'], c['trace']) == expected
