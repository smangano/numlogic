import unittest
from itertools import product

from audit import check_reader, forward, start_labels
from crosscheck import possible, starts


class AuditTest(unittest.TestCase):
    def test_signed_digraphs(self):
        for mask in range(16):
            edges = [(u, v) for u in range(2) for v in range(2) if mask >> (2*u+v) & 1]
            for moves in product([-2, 0, 1], repeat=2):
                for n in range(4):
                    for word in product('GS', repeat=n):
                        self.assertEqual(forward(moves, edges, word), possible(moves, edges, word))

    def test_floors(self):
        for a, b, c, d in product(range(2), repeat=4):
            u, v = (1+2*a, 2+2*b), (1+2*c, 2+2*d)
            for floor in (0, 1, 2, 3, 50):
                args = ([u, u, u, v, v], [0, None, 1, None, 2], floor)
                self.assertEqual(start_labels(*args), starts(*args))

    def test_all_domain_open_and_start_only(self):
        # Vertex 1 is available at width one only. It can be visited later.
        g = dict(step=[(1, 2), (3, 4), (3, 4), (3, 4), (3, 4)],
                 label=[0, None, 1, None, 2], moves=[0, 1, -2],
                 edges=[(0, 0), (1, 0), (2, 1)])
        cases = [('GG', 1), ('G', 2), ('G', 1), ('SG', 2)]
        rows = [dict(word=w, min_width=m) for w,m in cases]
        self.assertEqual(check_reader(g, rows), ['all', 'domain', 'open', 'open'])
