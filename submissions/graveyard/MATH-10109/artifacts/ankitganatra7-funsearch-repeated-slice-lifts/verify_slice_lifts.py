"""Replay: python verify_slice_lifts.py [n8_size512.txt] (Python 3 + NumPy).

Fix a hyperplane slice A of the published FunSearch cap, using the seven
nonpivot coordinates as its chart. Put A in layer 0 and either A or -A
in layer 1. We upper-bound any cap in layer 2. Independent translations
of the first two layers only translate the allowed set in the third.

The verifier checks the source digest, cross-layer exclusions, and explicit
disjoint line/plane certificates. Randomness only selects certificate blocks.
A line contains at most two cap points, an affine plane at most four
(the latter is also verified by checking every five-element subset of F3^2).
"""
import hashlib
import json
import sys
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from urllib.request import urlopen

import numpy as np

SOURCE = "https://raw.githubusercontent.com/google-deepmind/funsearch/main/cap_set/n8_size512.txt"
DIGEST = "8d6df45c3039b6a7ee1aae7216b100c3f4c075179dc6471f4f51b968a26d8905"
POWERS = 3 ** np.arange(7)
VECTORS = (np.arange(2187)[:, None] // POWERS) % 3


def plane_bound():
    for subset in combinations(product(range(3), repeat=2), 5):
        assert any(((-a-c) % 3, (-b-d) % 3) in subset
                   for (a,b), (c,d) in combinations(subset, 2))


def third_point_table():
    table = np.zeros((2187, 2187), dtype=np.int16)
    for column, power in enumerate(POWERS):
        digit = VECTORS[:, column].astype(np.int16)
        table += ((-digit[:, None] - digit) % 3) * int(power)
    # Independent row-wise vector arithmetic checks all 2187^2 entries.
    for x, vector in enumerate(VECTORS):
        assert np.array_equal(table[x], ((-vector - VECTORS) % 3) @ POWERS)
    return table


def pack(allowed, table, trial=None):
    remaining = set(allowed)
    blocks = []
    if trial is not None:
        rng = np.random.default_rng(trial)
        for _ in range(10000):
            x,y,z = (allowed[int(i)] for i in rng.integers(len(allowed), size=3))
            if len({x,y,z,int(table[x,y])}) != 4:
                continue
            u,v,w = (int(table[a,b]) for a,b in ((x,y),(x,z),(y,z)))
            flat = {x,y,z,u,v,w,int(table[u,z]),int(table[v,y]),int(table[w,x])}
            part = remaining & flat
            if len(part) >= 7:
                blocks.append(((x,y,z), part))
                remaining -= part
    order = sorted(remaining)
    if trial is not None:
        rng.shuffle(order)
    for x in order:
        if x not in remaining:
            continue
        remaining.remove(x)
        for y in sorted(remaining):
            z = int(table[x,y])
            if z in remaining:
                blocks.append(((x,y), {x,y,z}))
                remaining.difference_update((y,z))
                break
    return blocks


def verify_blocks(allowed, blocks):
    used = set()
    saving = 0
    for basis, part in blocks:
        origin = VECTORS[basis[0]]
        directions = VECTORS[list(basis[1:])] - origin
        flat = {int(((origin + np.array(coeffs) @ directions) % 3) @ POWERS)
                for coeffs in product(range(3), repeat=len(directions))}
        assert len(flat) == 3 ** len(directions)
        assert part <= flat and part <= allowed and not (used & part)
        used.update(part)
        saving += len(part) - (2 if len(basis) == 2 else 4)
    return len(allowed) - saving


def run(raw):
    if not __debug__:
        raise RuntimeError("Run without -O so verification assertions are enabled.")
    assert hashlib.sha256(raw).hexdigest() == DIGEST
    points = np.array([json.loads(line) for line in raw.splitlines() if line.strip()])
    assert points.shape == (512,8) and np.issubdtype(points.dtype, np.integer)
    assert np.all((points >= 0) & (points < 3)) and len(np.unique(points, axis=0)) == 512
    ids8 = points @ (3 ** np.arange(8))
    thirds = ((-points[:,None] - points) % 3) @ (3 ** np.arange(8))
    assert not np.isin(thirds[np.triu_indices(512,1)], ids8).any()
    plane_bound()
    table = third_point_table()
    neg = ((-VECTORS) % 3) @ POWERS
    count = Counter()
    methods = Counter()
    upper = Counter()
    for pivot in range(8):
        chart = np.delete(points, pivot, axis=1) @ POWERS
        for tail in product(range(3), repeat=7-pivot):
            normal = [0]*pivot + [1] + list(tail)
            labels = points @ normal % 3
            for level in range(3):
                a = chart[labels == level]
                assert len(np.unique(a)) == len(a)
                for name, b in (("copy", a), ("reflected", neg[a])):
                    count[name] += 1
                    forbidden = np.zeros(2187, dtype=bool)
                    forbidden[table[np.ix_(a,b)]] = True
                    allowed = np.flatnonzero(~forbidden).tolist()
                    bound = len(allowed)
                    method = "cross_layer_exclusion"
                    if 2*len(a) + bound > 512:
                        method = "disjoint_lines"
                        bound = verify_blocks(set(allowed), pack(allowed, table))
                    if 2*len(a) + bound > 512:
                        method = "disjoint_planes_and_lines"
                        for trial in range(8):
                            bound = verify_blocks(set(allowed), pack(allowed, table, trial))
                            if 2*len(a) + bound <= 512:
                                break
                    total = 2*len(a) + bound
                    assert total <= 512, (normal,level,name,total)
                    upper[name] = max(upper[name], total)
                    methods[method] += 1
    assert count == {"copy":9840, "reflected":9840}
    return dict(problem_id="MATH-10109",contribution_type="dead_end",
                result="All tested two-layer templates have size at most 512.",
                scope="First two layers are translated copies of A and either A or -A for a single published hyperplane slice A; third layer arbitrary.",
                source=SOURCE,source_sha256=DIGEST,templates=dict(count),
                largest_certified_upper_bound=dict(upper),methods=dict(methods),
                reproduce="Install numpy, then run python verify_slice_lifts.py (optional positional path to the published n8_size512.txt).")


if __name__ == "__main__":
    data = Path(sys.argv[1]).read_bytes() if len(sys.argv)>1 else urlopen(SOURCE, timeout=30).read()
    print(json.dumps(run(data), indent=2))
