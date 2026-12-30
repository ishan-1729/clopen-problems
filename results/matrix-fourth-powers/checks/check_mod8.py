"""Exhaustive check in M_2(Z/8Z) using ordinary matrix multiplication, Python 3."""
from itertools import product


def square(x):
    a, b, c, d = x
    return ((a*a + b*c) % 8, (a*b + b*d) % 8,
            (c*a + d*c) % 8, (c*b + d*d) % 8)


def add(x, y):
    return tuple((a+b) % 8 for a, b in zip(x, y))


def main():
    ring = set(product(range(8), repeat=4))
    fourth = {square(square(x)) for x in ring}
    sums = {(0, 0, 0, 0)}
    for n in range(1, 6):
        sums = {add(x, y) for x in sums for y in fourth}
        if len(sums) != (134, 1493, 3376, 4088, 4096)[n-1]:
            raise AssertionError(f'Unexpected coverage at step {n}')
        print(f'{n} summands cover {len(sums)} of {len(ring)} matrices.')
        if n == 4:
            expected = {(a, b, c, 6-a) for a in (1, 5)
                        for b in (0, 4) for c in (0, 4)}
            if ring - sums != expected:
                raise AssertionError('Unexpected set of exceptions')
            print('Missing with four (row-major order):', sorted(ring - sums))
    if sums != ring:
        raise AssertionError('Incomplete coverage')


if __name__ == '__main__':
    main()
