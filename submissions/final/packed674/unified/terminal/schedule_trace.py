"""Reconstruct the live packed proof byte count from verified trace answers.

This is a size check. It does not authenticate a signature or replay a proof.
"""
from pathlib import Path
import sys
from schedule import BASE, FRONT, FEES, Q, WIDTH, path_functions, threshold


def number(b):
    return int.from_bytes(b, 'little')


def entries(data):
    i = 0
    while i < len(data):
        n = number(data[i:i+8])
        assert i + n + 40 <= len(data)
        yield data[i+8:i+8+n], data[i+8+n:i+40+n]
        i += n+40


def check(pi, tr, front):
    fixed = front + FEES + sum(q*w for q,w in zip(Q, WIDTH))
    paths = []
    cursor = 0
    for i,(n,q,m,end) in enumerate(zip(BASE,Q,(139937,11748,1089),(7440,13080,19352))):
        end += front - 6224
        nonce = pi[end-8:end]
        bound = threshold(i, n, m, q)
        # Match the actual draw via its serialized nonce, grinding lane
        # and complete chained sequence, regardless of preceding phases.
        candidates = []
        for j in range(cursor, len(tr)):
            query, answer = tr[j]
            if len(query) != 40 or query[-8:] != nonce or number(answer[16:24]) >= bound:
                continue
            draws = []
            for t in range(1 + (q-4+5)//6):
                if t:
                    if j+t >= len(tr) or tr[j+t][0] != answer:
                        break
                    answer = tr[j+t][1]
                digits = answer if t else answer[:16]+answer[24:]
                draws.extend(number(digits[k:k+5])*n >> 40 for k in range(0,len(digits)-4,5))
            if len(draws) >= q:
                candidates.append((j,draws[:q]))
        assert len(candidates) == 1, (i,candidates)
        j,draws = candidates[0]
        cursor = j+1
        cost,heap = path_functions(i,n)
        assert heap(draws) == cost(draws)
        paths.append(cost(draws))
    print('fixed', fixed, 'paths', *paths, 'total', fixed+sum(paths), 'wire', len(pi))
    assert fixed + sum(paths) == len(pi)


if __name__ == '__main__':
    data = Path(sys.argv[1]).read_bytes()
    if len(sys.argv) == 2:
        n = number(data[:8])
        tr = list(entries(data[16+n:-4776]))
        assert len(tr) == number(data[8+n:16+n])
        check(data[8:8+n], tr, 6224)
    else:
        check(data, list(entries(Path(sys.argv[2]).read_bytes())), FRONT)
