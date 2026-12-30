"""Small exact checks for common block columns and simultaneous coverage."""
from fractions import Fraction
import unittest

import numpy as np
from radius_batch import BASE, LANES, PLACES, SHIFT
from radius_cover import cover_rows, cover_term
from radius_pipeline import Pipeline, P, U, Y, cell_constants, log_floor


class Packet(unittest.TestCase):
    def test_parallel_imports(self):
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from radius_build import closure
        with TemporaryDirectory() as work:
            folder = Path(work)
            (folder/"RadiusRoot.lean").write_text("import RadiusA\nimport RadiusB\n")
            (folder/"RadiusA.lean").write_text("import Mathlib\nimport RadiusB\n")
            shared = folder/"RadiusB.lean"
            shared.write_text("import Mathlib\n")
            (folder/"RadiusExtra.lean").write_text("import RadiusMissing\n")
            self.assertEqual(list(closure(folder,"RadiusRoot")),
                             ["RadiusB","RadiusA","RadiusRoot"])
            shared.write_text("import RadiusRoot\n")
            with self.assertRaises(ValueError):
                closure(folder,"RadiusRoot")

    def test_wide_columns(self):
        l,h = Y//40,Y//32
        for middle,k,m,n in ((False,24838,70000,12582912),(True,1556,6100,6029312)):
            wide = cell_constants(l,h,middle,True,m)
            coarse = cell_constants(l,h,middle,True)
            for side,z in enumerate((l,h)):
                self.assertEqual(wide[side][0],4*P*m*Y*(l+h-z)//(n*(l+h)**2)-P)
                self.assertEqual(wide[side][1],P*(m*z-k*Y)//(m*Y))
                self.assertLess(wide[side][2],coarse[side][2])
                self.assertLess(wide[side][3],coarse[side][3])
                self.assertEqual(wide[side][4:],coarse[side][4:])

    def test_partial_packet(self):
        packet = [(0,Y//64),(Y//8,Y//4),(Y-1,Y)]
        t = Pipeline(packet)
        for side,block in enumerate((t.left,t.right)):
            for n in (1,2,7,26):
                s,w = block.full(n)
                for k,p in enumerate(PLACES):
                    y = Fraction(packet[min(k,len(packet)-1)][side],Y)
                    def exact(i):
                        return ((1-y)**i,i*y*(1-y)**(i-1))
                    for j in (0,1):
                        seq = [exact(i)[j] for i in range(1,n+1)]
                        for cols,value in ((block.power(n),seq[-1]),(s,sum(seq)),
                                           (w,sum(i*x for i,x in enumerate(seq)))):
                            self.assertLessEqual(cols[2*j]//p%BASE,U*value)
                            self.assertGreaterEqual(cols[2*j+1]//p%BASE,U*value)
        with self.assertRaises(AssertionError):
            Pipeline(packet*LANES)

    def test_log_floor_powers(self):
        for k in range(40):
            self.assertEqual(log_floor(1<<k,1),k<<24)
            self.assertEqual(log_floor(1,1<<k),-(k<<24))

    def test_band_debit_removed(self):
        for middle in (False,True):
            packet = [(0,1),(0,Y//64),(Y//4,Y//2),(Y-1,Y)]
            current = Pipeline(packet,middle,True)
            old = Pipeline(packet,middle,False)
            for side in (0,1):
                prefix = current.constraints(side,2,4,[])
                previous = old.constraints(side,2,4,[])
                self.assertEqual(prefix[:3],previous[:3])
                for p,(l,h) in zip(PLACES,packet):
                    upper = cell_constants(l,h,middle)[side][3]
                    self.assertEqual(prefix[3]//p%BASE,SHIFT+2*current.step-upper)
                    self.assertEqual(prefix[3]//p%BASE,previous[3]//p%BASE+10)

    def test_bias_and_initial_cell(self):
        for middle,k,m in [(False,24838,67200),(True,1556,5880)]:
            for x in (1,2,Y//3,Y-1,Y):
                for a,b in [(k*Y,m*x),(m*x,k*Y)]:
                    self.assertEqual(log_floor(a<<64,b)-(64<<24),log_floor(a,b))
                left,right = cell_constants(0,x,middle)
                self.assertEqual(left[2:4],right[2:4])
                self.assertEqual(left[2],P*log_floor(k*Y,m*x)//(1<<24))
                self.assertEqual(left[3],-(P*log_floor(m,k*Y)//(1<<24)))

    def test_auxiliary_cover(self):
        # Distinct bits across the layer boundary and the high end of the mask.
        D = 10**14
        rows = [(0,D,i,0) for i in range(503) if i not in (374,375,502)]
        for i in (374,375,502):
            rows.extend([(0,D//2,i,0),(D//2,D,i,0)])
        expr,nodes = cover_rows(rows,503,D)
        self.assertEqual(nodes,3)
        mask = (1<<374) | (1<<375) | (1<<502)
        self.assertEqual(expr,f"(.fork {((1<<503)-1)^mask:#x} (.stop {mask:#x}) (.stop {mask:#x}))")
        with self.assertRaisesRegex(ValueError,"incomplete"):
            cover_rows(rows[:-1],503,D)

    def test_plain_leaves(self):
        from radius_plain import plain_leaves
        self.assertEqual([i for i,_ in plain_leaves(0,True)],[0,157,167,171])
        self.assertEqual([i for i,_ in plain_leaves(1,True)],[0,90,100,108,112,114,116])

    def test_packed_leaf_proof(self):
        from radius_packet_cert import sample
        from radius_scalar_cert import batch_sizes
        for layer,index in enumerate((2,7)):
            code = sample(layer,index)
            self.assertIn("tile.test_batch",code)
            self.assertIn("theorem full",code)
            self.assertIn(f"(Function.uncurry (verify {index}))",code)
            for wide in (False,True):
                self.assertTrue(all(1 <= n <= 32 for n in batch_sizes(layer,wide)))
        self.assertEqual(batch_sizes(0,True)[6],10)
        with self.assertRaises(ValueError):
            sample(2,7)

    def test_recovered_profile(self):
        import gzip
        import json
        from pathlib import Path
        from radius_profile import RECOVERED
        from radius_pair_cert import list_module
        from radius_scalar_cert import batch_sizes
        from radius_select import generate
        from radius_shortening import Generator

        def leaves(node):
            if len(node)==2:
                yield node[1]
            else:
                yield from leaves(node[2])
                yield from leaves(node[3])

        for layer,marks in enumerate((69000,6000)):
            path = Path(__file__).with_name(f"radius_recovered{layer}.jsonl.gz")
            with gzip.open(path) as stream:
                rows = [terms for _,_,tree in map(json.loads,stream) for terms in leaves(tree)]
            self.assertEqual(len(rows),len(batch_sizes(layer,RECOVERED)))
            self.assertEqual(sum(map(len,rows)),RECOVERED.trials[layer])
            self.assertEqual(sum(len(t[3]) for terms in rows for t in terms),
                             RECOVERED.groups[layer])
            self.assertEqual(Generator(layer,RECOVERED).m,marks)
            self.assertIn(f"degree {marks} sites",generate(module="RadiusLeafCheck",wide=RECOVERED))
            self.assertIn(f"≤ {RECOVERED.protocols[layer]} *",list_module(RECOVERED))
        self.assertEqual(sum(RECOVERED.protocols)+326,1309)

    def test_leaf_assignments(self):
        import json
        from pathlib import Path
        from tempfile import TemporaryDirectory
        from radius_cover import lean_masks
        from radius_pair_cert import list_module, main_module
        with TemporaryDirectory() as work:
            paths = [Path(work)/str(i) for i in range(2)]
            for layer,n in enumerate((172,117)):
                rows = [[0,Y,i,0] for i in range(n)]
                paths[layer].write_text(json.dumps([layer,n,rows]))
            code = lean_masks(paths[::-1],True)
            self.assertIn("covered frequencyTree = 2^172-1",code)
            self.assertIn("covered frequencyTree = 2^117-1",code)
            self.assertEqual(main_module(True,masks=True).count("paid_cells test"),2)
            from radius_scalar_cert import modules, chunk
            statement = list_module(True)
            self.assertEqual(statement.count("theorem list_probability"),2)
            self.assertIn("≤ 608 *",statement)
            self.assertIn("≤ 333 *",statement)
            self.assertNotIn("@",statement)
            both = main_module(True,scalar=True)
            self.assertNotIn("(test :",both)
            self.assertEqual(both.count(":= allCells"),2)
            parts = dict(modules(True,paths[::-1]))
            self.assertIn("theorem checked171",parts["RadiusScalar0Part168"])
            self.assertIn("theorem checked116",parts["RadiusScalar1Part116"])
            self.assertEqual(parts["RadiusScalarTables"].count("theorem allCells"),2)
            split = chunk(1,[7],{7:9})
            self.assertEqual(split.count("refine batch"),2)
            self.assertIn("drop 8",split)
            self.assertIn("quick_sound 7 selected7",split)
            with self.assertRaises(ValueError):
                chunk(1,[7],{7:9},0)
            with self.assertRaises(ValueError):
                lean_masks(paths,False)
            with self.assertRaises(ValueError):
                lean_masks(paths[:1]*2,True)
            with self.assertRaises(ValueError):
                lean_masks(paths[:1],True)

    def test_cover(self):
        # Leaf zero uses the root. Leaf one uses the uneven midpoint split.
        rows = np.array([[0,9,0,0],[0,4,1,0],[4,9,1,0]])
        self.assertEqual(cover_term(rows,2,9),("(.fork 0x1 (.stop 0x2) (.stop 0x2))",3))
        with self.assertRaisesRegex(ValueError,"incomplete"):
            cover_term(rows[:-1],2,9)
        with self.assertRaisesRegex(ValueError,"duplicate"):
            cover_term(np.vstack([rows,rows[0]]),2,9)
        with self.assertRaisesRegex(ValueError,"midpoint"):
            cover_term(np.array([[0,6,0,0],[6,9,0,0]]),1,9)

    def test_reuse_halves(self):
        from types import SimpleNamespace
        from radius_cover import reuse_halves

        # Removing the first packet makes the second necessary for [0,4],
        # even though its original request [4,8] can use the third packet.
        cells = [[(0,4)],[(0,2),(2,4),(4,8)],[(4,6),(6,8),(8,12),(12,16)]]
        packets = [(p,{(2,5)},{0}) for p in cells]
        original = [[(0,4),(4,8),(8,12),(12,16)]]
        leaves = [(SimpleNamespace(ranges=[(2,5)],squares=[0]),None)]
        selected,rows = reuse_halves(packets,original,leaves)
        self.assertEqual(selected[0],(cells[0],set(),set()))
        self.assertEqual(selected[1:],packets[1:])
        self.assertEqual([(l,h) for l,h,_,_ in rows],cells[1]+cells[2][-2:])
        cover_rows(rows,1,16)

        # A single half cannot replace its parent.
        cells[1].remove((2,4))
        selected,rows = reuse_halves(packets,original,leaves)
        self.assertIn((0,4,0,1),rows)
        self.assertEqual(selected[1][2],set())
        cover_rows(rows,1,16)
