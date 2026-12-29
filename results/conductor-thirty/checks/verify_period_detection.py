#!/usr/bin/env python3
"""Certify the real Morse indices on the lower quartic fiber at conductor 30."""
if not __debug__:
    raise SystemExit("Replay requires assertions. Disable Python optimization.")

import hashlib
import json
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import ceil, factorial, floor
from pathlib import Path

from verify_critical_fibers import evaluate
from fractions import Fraction as Q


def pi_bounds():
    def atan_bounds(q):
        partial = sum(Q((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(16))
        return partial, partial + Q(1, 33*q**33)
    a, b = atan_bounds(5)
    c, d = atan_bounds(239)
    return 16*a-4*d, 16*b-4*c


TURN = 2**26
SCALE = 10**8
PRECISION = 10**12
BAND = (-1_308_593_600, -1_308_593_300)  # units of 1/SCALE
PI_LOW, PI_HIGH = pi_bounds()
PI_FIXED = floor(PI_LOW * PRECISION), ceil(PI_HIGH * PRECISION)


def ceil_div(x, d):
    return -(-x // d)


@lru_cache(maxsize=None)
def quarter_sine(i):
    """Enclose sine at i/TURN turns for 0 <= i <= TURN/4."""
    assert 0 <= i <= TURN // 4
    low = 2 * i * PI_FIXED[0] // TURN
    high = ceil_div(2 * i * PI_FIXED[1], TURN)
    term_low, term_high = low, high
    total_low, total_high = low, high
    for j in range(1, 11):
        denominator = PRECISION**2 * (2*j) * (2*j+1)
        term_low = term_low * low**2 // denominator
        term_high = ceil_div(term_high * high**2, denominator)
        if j % 2:
            total_low -= term_high
            total_high -= term_low
        else:
            total_low += term_low
            total_high += term_high
    # The first omitted term is negative and has magnitude < 1/PRECISION.
    return (total_low - 1) * SCALE // PRECISION, ceil_div(total_high * SCALE, PRECISION)


def sine_at(i):
    r = i % (TURN // 2)
    low, high = quarter_sine(min(r, TURN // 2 - r))
    if i % TURN < TURN // 2:
        return low, high
    return -high, -low


@lru_cache(maxsize=262144)
def sine_range(start, width):
    left, right = sine_at(start), sine_at(start + width)
    low, high = min(left[0], right[0]), max(left[1], right[1])
    if (TURN // 4 - start) % TURN <= width:
        high = SCALE
    if (3 * TURN // 4 - start) % TURN <= width:
        low = -SCALE
    return low, high


@lru_cache(maxsize=65536)
def tile_data(a, b, size):
    combined = sine_range(a+b, 2*size)
    gradients = []
    for start in (a, b):
        low, high = sine_range(start, size)
        gradients.append((low + combined[0], high + combined[1]))
    cosines = [sine_range(start + TURN//4, width)
               for start, width in ((a, size), (b, size), (a+b, 2*size))]
    energy = (2 * sum(c[0] for c in cosines), 2 * sum(c[1] for c in cosines))
    return gradients, [(a, a+size), (b, b+size), energy, *cosines]


def intersects(interval, other):
    return interval[0] <= other[1] and other[0] <= interval[1]


def components(tiles, size):
    """Enclose each group of adjacent retained phase squares in one box."""
    remaining = dict(tiles)
    steps = list(product((-size, 0, size), repeat=2))
    result = []
    while remaining:
        seed, envelope = remaining.popitem()
        stack = [seed]
        while stack:
            a, b = stack.pop()
            for da, db in steps:
                point = a+da, b+db
                box = remaining.pop(point, None)
                if box is not None:
                    envelope = [(min(l, x), max(h, y))
                                for (l, h), (x, y) in zip(envelope, box)]
                    stack.append(point)
        result.append(envelope)
    return result


def types(box):
    """Return the possible certifications (distinguished row, column type)."""
    result = set()
    for row in range(3):
        for label, ordinary, distinguished in [('regular', -78, 23), ('special', -90, 60)]:
            centers = [distinguished if i == row else ordinary for i in range(3)]
            if all((c-5)*SCALE//100 < low <= high < (c+5)*SCALE//100
                   for c, (low, high) in zip(centers, box[3:])):
                result.add((row, label))
    return result


def test_multisets(boxes):
    """Return (needs subdivision, at least one multiset passed the index test)."""
    labels = list(map(types, boxes))
    certified = False
    for indices in combinations_with_replacement(range(len(boxes)), 5):
        chosen = [boxes[i] for i in indices]
        a, b, e = [(sum(box[j][0] for box in chosen), sum(box[j][1] for box in chosen))
                   for j in range(3)]
        if not intersects(e, BAND):
            continue
        if any(ceil_div(low, TURN) > high // TURN for low, high in (a, b)):
            continue
        if not any(sum((r, 'regular') in labels[i] for i in indices) == 4 and
                   sum((r, 'special') in labels[i] for i in indices) == 1
                   for r in range(3)):
            return True, certified
        certified = True
    return False, certified


def halves(interval):
    low, high = interval
    mid = (low + high) // 2
    return (low, mid), (mid, high)


def cover():
    nodes, accepted = Counter(), Counter()

    def visit(u, v, size, tiles, depth):
        if 2*v[0] > u[1]:
            return
        nodes[depth] += 1
        hits = {}
        for a, b in tiles:
            (gu, gv), box = tile_data(a, b, size)
            if box[2][0] - 12*SCALE > BAND[1]:
                continue
            if intersects(gu, u) and intersects(gv, v):
                hits[a, b] = box
        if not hits:
            return
        split, certified = test_multisets(components(hits, size))
        if not split:
            if certified:
                accepted[depth] += 1
            return
        if depth >= 18:
            raise ArithmeticError(f"Unresolved gradient box at {u}, {v}")
        half = size // 2
        refined = [(a+da, b+db) for a, b in hits for da, db in product((0, half), repeat=2)]
        for child_u, child_v in product(halves(u), halves(v)):
            visit(child_u, child_v, half, refined, depth+1)

    width = TURN // 8
    visit((0, 2*SCALE), (0, 2*SCALE), width,
          list(product(range(0, TURN, width), repeat=2)), 0)
    return nodes, accepted


def verify():
    assert (PI_HIGH/2)**23 / factorial(23) < Fraction(1, PRECISION)
    quartic = [-1, 5, -2, -2, 1]
    left, right = Fraction(-1568114860, 10**9), Fraction(-1568114859, 10**9)
    assert evaluate(quartic, left) * evaluate(quartic, right) < 0
    value = lambda z: z*z + 8*z - 3
    assert -2 < left < right < 2 and BAND[0] < SCALE*value(left) < SCALE*value(right) < BAND[1]
    nodes, accepted = cover()
    assert sum(accepted.values()) > 0
    return {"source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
            "band_times_10_to_8": BAND, "gradient_boxes_by_depth": dict(sorted(nodes.items())),
            "morse_certified_leaves_by_depth": dict(sorted(accepted.items())),
            "unresolved_leaves": 0}


if __name__ == "__main__":
    report = json.dumps(verify(), indent=2) + "\n"
    print(report, end="")
