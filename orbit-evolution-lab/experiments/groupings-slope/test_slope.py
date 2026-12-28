"""Differential tests with unrelated scanners and synthetic readers only."""
import ctypes as ct
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]))
sys.path.insert(0,str(HERE.parent/"groupings-expanded"))
sys.path.insert(0,str(HERE))
import expanded
import replay
import slope
from oel.grouping_product import product, certify
from oel.grouping_reader import normalize, Moore
from oel.grouping_search import observation
from oel.grouping_validation import INCREMENT


class WideTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        d = tempfile.TemporaryDirectory()
        cls.addClassCleanup(d.cleanup)
        for name, source in (("new","wide.cc"),("old","../groupings-expanded/fast.cc")):
            lib = str(Path(d.name)/(name+".so"))
            subprocess.run(["c++","-std=c++17","-fPIC","-O3","-shared",
                            "-I",str(HERE.parent/"groupings-expanded"),
                            str(HERE/source),"-o",lib],check=True)
            setattr(cls,name,ct.CDLL(lib))

    def test_beyond_ten_bits(self):
        obs = observation(INCREMENT)
        n = 1031
        # Recognize the single word of n ones. Even on unfinished inputs
        # the reader must remember how many more ones are still needed.
        steps = tuple((n+1,i+1) for i in range(n+1))+((n+1,n+1),)
        j = normalize(obs,Moore(0,steps,(0,)*n+(1,0)))
        self.assertGreater(j.states,1024)
        table = (ct.c_int*(3*j.states))(*(v for row,k in zip(j.step,j.label)
                                         for v in (*row,-1 if k is None else k)))
        g = product(INCREMENT,j,limit=100000)
        pick = slope.Node(self.new,INCREMENT,table,j.moves,1)
        self.assertEqual(pick.edges,g.edges)
        self.assertEqual(pick.size,len(g.step))
        self.assertEqual(pick.key[4],len(certify(INCREMENT,j,g.witnesses)[1]))
        for e in pick.edges:
            if pick.degree[e[0]] == 1:
                continue
            child,moves = pick.split(self.new,e)
            expected = normalize(obs,g.split(e))
            self.assertEqual(tuple(moves),expected.moves)
            self.assertEqual(slope.table_id(child),replay.fingerprint(expected))

    def test_increment(self):
        for policy in slope.BANDS:
            result = slope.solve(self.new,INCREMENT,policy,attempts=32,control=True)
            for i,row in enumerate(result["log"],1):
                if row[3]=="ok":
                    replay.replay(result,i)
        result["log"][0][5] = "corrupt"
        with self.assertRaises(ValueError):
            replay.replay(result,1)

    def test_previous_beam(self):
        old = expanded.run(self.old,INCREMENT,"directed",0,attempts=250)
        new = slope.solve(self.new,INCREMENT,"beam",attempts=250,control=True)
        self.assertEqual(len(old["log"]),len(new["log"]))
        for a,b in zip(old["log"],new["log"]):
            self.assertEqual(a[1], [b[0]] if b[0] else [])
            if b[0]:
                self.assertEqual(tuple(a[2]),tuple(b[1:3]))
            self.assertEqual(a[3],"admitted" if b[3]=="ok" else b[3])
            if b[3]=="ok":
                self.assertEqual(replay.fingerprint(expanded.unpack(a[6])),b[5])
                self.assertEqual(list(b[10:14]),[a[6][s] if s!="cycle" else list(a[6][s])
                                                  for s in ("rate","K","A","cycle")])


if __name__ == "__main__":
    unittest.main()
