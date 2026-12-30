"""Directed interval checks for the L0 sign tree in RadiusHinge.md."""
import ctypes
from pathlib import Path
import subprocess
import tempfile

import numpy as np


def verify(data, trial, quads):
    """Use the shared spectral price checker and a cached integer interval kernel."""
    with tempfile.TemporaryDirectory() as work:
        lib = Path(work)/"intervals.so"
        source = Path(__file__).with_suffix(".cpp")
        subprocess.run(["g++", "-std=c++17", "-O3", "-shared", "-fPIC",
                        "-fsanitize=undefined", "-fsanitize-undefined-trap-on-error",
                        str(source), "-o", str(lib)], check=True)
        native = ctypes.CDLL(str(lib)).validate
        native.argtypes = [ctypes.c_void_p, ctypes.c_int64, ctypes.POINTER(ctypes.c_int64)]
        native.restype = ctypes.c_int64
        check_tree(data, trial, quads, native)


def check_tree(data, trial, quads, native):
    leaves = total = cells = previous = 0

    def visit(node, cuts):
        nonlocal leaves, total, cells
        if len(node)==4:
            i,c,left,right = node
            assert 1<=i<=900 and 0<=c<=10**7
            visit(left,cuts+[(i,c,1)])
            visit(right,cuts+[(i,c,-1)])
            return
        dual,terms = node
        assert len(dual)==4+len(cuts) and min(dual)>=0 and len(cuts)<75
        values = [el,eh,len(cuts),*sum(map(list,cuts),[]),*dual,len(terms)]
        for term in terms:
            wt,t,coeffs,cb,ca,fee,_,d,scale,idx,flip,bonus = trial(term)
            assert bonus is None and np.all(idx<len(cuts)+2)
            values.extend([wt,t,cb,ca,fee,len(coeffs)])
            for c,e in coeffs:
                values.extend([c,e])
            ids = np.maximum(0,-d[:,0]//10-1)
            values.extend(np.column_stack([d,scale,idx,flip,quads[ids]]).ravel())
        assert all(isinstance(z,(int,np.integer)) for z in values)
        arr = np.array(values,dtype=np.int64)
        visits = ctypes.c_int64()
        error = native(arr.ctypes.data,len(arr),ctypes.byref(visits))
        assert not error,(eh,leaves,error)
        leaves += 1
        total += len(terms)
        cells += visits.value

    for el,eh,tree in data:
        assert previous==el and el<eh<=23
        visit(tree,[])
        previous = eh
        print(eh,leaves,total,cells,flush=True)
    assert previous==23 and total+984+41451+1251 < 65536
    print(70100,"marks",leaves,"leaves",total,"trials",cells,"intervals")
