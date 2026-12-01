"""Reproduce the four-proof calculation with Python's standard library."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import isqrt, prod


PROOFS = ("E", "E+", "G", "F")
EDGES = tuple(combinations(PROOFS, 2))
TRIANGLES = tuple(combinations(PROOFS, 3))
# Nikolaou, Table 1, in the order above. E' has the same normal form as E.
CLOSURE_SIZE = dict(zip(PROOFS, (13, 15, 17, 23)))
TERM_SIZE = dict(zip(PROOFS, (78, 121, 86, 94)))
# Appendix B, Dependency-Jaccard. Hundredths in combinations(PROOFS, 2) order.
PRINTED = dict(zip(EDGES, (25, 57, 67, 61, 69, 71)))


def recover_distances():
    intersections, dependency, size = {}, {}, {}
    for edge in EDGES:
        x, y = edge
        a, b = CLOSURE_SIZE[x], CLOSURE_SIZE[y]
        candidates = []
        for common in range(min(a, b) + 1):
            distance = 1 - Q(common, a + b - common)
            error = abs(distance - Q(PRINTED[edge], 100))
            assert error != Q(1, 200)  # No rounding tie affects the inference.
            if error < Q(1, 200):
                candidates.append((common, distance))
        assert len(candidates) == 1, (edge, candidates)
        intersections[edge], dependency[edge] = candidates[0]
        short, long = sorted((TERM_SIZE[x], TERM_SIZE[y]))
        size[edge] = 1 - Q(short, long)
    return intersections, dependency, size


def binary_rank(columns):
    """Rank over F2, with each column encoded by its nonzero bit positions."""
    pivots = {}
    for column in columns:
        while column:
            row = column.bit_length() - 1
            if row not in pivots:
                pivots[row] = column
                break
            column ^= pivots[row]
    return len(pivots)


def betti_one(edges):
    vertex_bit = {v: 1 << i for i, v in enumerate(PROOFS)}
    edge_bit = {edge: 1 << i for i, edge in enumerate(edges)}
    boundary_one = [vertex_bit[x] | vertex_bit[y] for x, y in edges]
    boundary_two = []
    for triangle in TRIANGLES:
        sides = tuple(combinations(triangle, 2))
        if all(side in edge_bit for side in sides):
            boundary_two.append(sum(edge_bit[side] for side in sides))
    return len(edges) - binary_rank(boundary_one) - binary_rank(boundary_two)


def samples(values):
    """Every breakpoint and one interior point of every interval in [0,1]."""
    endpoints = sorted({Q(0), Q(1), *values})
    return sorted(endpoints + [(a + b) / 2 for a, b in zip(endpoints, endpoints[1:])])


def weights_to_test(dependency, size):
    # Each edge score is size + weight * (dependency - size).
    slopes = {e: dependency[e] - size[e] for e in EDGES}
    crossings = set()
    for e, f in combinations(EDGES, 2):
        if slopes[e] != slopes[f]:
            weight = (size[f] - size[e]) / (slopes[e] - slopes[f])
            if 0 < weight < 1:
                crossings.add(weight)
    return samples(crossings)


def least_prime_factor(n):
    for divisor in range(2, isqrt(n) + 1):
        if n % divisor == 0:
            return divisor
    return n


def check_selector_steps():
    """Test the constructive step bound, certifying each least factor by division."""
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    checked = 0
    for length in range(5):
        for test in combinations(primes[:4], length):
            modulus = prod(test)  # Includes the empty input with modulus 1.
            for target in primes:
                if target in test:
                    continue
                smaller_product = prod(p for p in primes if p < target)
                multiplier = -pow(modulus * smaller_product, -1, target) % target
                step = smaller_product * multiplier
                candidate = 1 + step * modulus
                assert 1 <= step <= (target - 1) * smaller_product
                assert candidate % target == 0
                assert all(candidate % p for p in primes if p < target)
                checked += 1
    return checked


def witness_profiles():
    """Reconstruct the first- and second-step realizers of §§3 and 6.3."""
    test_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29)
    fermat_primes = (3, 5, 17, 257)  # 257 is outside every test set.
    euclid, goldbach, second = [], [], []
    for length in range(len(test_primes) + 1):
        for test in combinations(test_primes, length):
            modulus = prod(test)
            euclid.append(least_prime_factor(1 + modulus))
            second.append(least_prime_factor(1 + 2 * modulus))
            goldbach.append(next(p for p in fermat_primes if p not in test))
    return {"E": euclid, "E+": euclid, "F": euclid, "G": goldbach}, second


def disagreements(left, right):
    return sum(a != b for a, b in zip(left, right))


def check_witness_onsets(profiles, second, sides):
    """On the structural square, switch to step two on the first j inputs."""
    euclid = profiles["E"]
    for j in range(len(euclid) + 1):
        changed = dict(profiles, F=second[:j] + euclid[j:])
        counts = {(u, v): disagreements(changed[u], changed[v]) for u, v in sides}
        onset = max(860, j)  # Threshold in units of one disagreement.
        assert betti_one([e for e in sides if counts[e] < onset]) == 0
        assert betti_one([e for e in sides if counts[e] <= onset]) == 1


def latex_fraction(value):
    return rf"\frac{{{value.numerator}}}{{{value.denominator}}}"


def main():
    intersections, dependency, size = recover_distances()
    checked_steps = check_selector_steps()
    profiles, second = witness_profiles()
    panel_size = len(second)
    witness = {(x, y): Q(disagreements(profiles[x], profiles[y]), panel_size)
               for x, y in EDGES}
    mismatch = Q(860, 1024)
    assert all(witness[e] == (mismatch if "G" in e else 0) for e in EDGES)
    eg, ef = ("E", "G"), ("E", "F")
    assert dependency[eg] < dependency[ef] and size[eg] < size[ef]
    assert witness[eg] > witness[ef]
    sides = [e for e in EDGES if dependency[e] <= Q(7, 10) and size[e] <= Q(1, 3)]
    check_witness_onsets(profiles, second, sides)
    r_low, r_high = Q(20, 29), Q(22, 31)
    s_low, s_high = Q(35, 121), Q(43, 121)
    r_samples = samples(dependency.values())
    s_samples = samples(size.values())
    for r, s in product(r_samples, s_samples):
        edges = [e for e in EDGES if dependency[e] <= r and size[e] <= s]
        expected = int(r_low <= r < r_high and s_low <= s < s_high)
        assert betti_one(edges) == expected, (r, s, edges)
        for t in (0, mismatch / 2, mismatch, 1):
            filtered = [e for e in edges if witness[e] <= t]
            assert betti_one(filtered) == (expected if t >= mismatch else 0)

    weights = weights_to_test(dependency, size)
    for weight in weights:
        score = {e: weight * dependency[e] + (1 - weight) * size[e] for e in EDGES}
        for threshold in samples(score.values()):
            edges = [e for e in EDGES if score[e] <= threshold]
            assert betti_one(edges) == 0, (weight, threshold, edges)

    print("Closure intersections:", ", ".join(
        f"({x},{y})={intersections[x, y]}" for x, y in EDGES))
    print(f"H1 has rank 1 exactly on [{latex_fraction(r_low)}, {latex_fraction(r_high)}) x "
          f"[{latex_fraction(s_low)}, {latex_fraction(s_high)}). "
          f"Rank 0 elsewhere. Checked {len(r_samples) * len(s_samples)} threshold pairs.")
    print(f"Every nonnegative weighted mean has H1 rank 0 at all thresholds. "
          f"Checked {len(weights)} weight endpoints and interval representatives.")
    print(f"Default witnesses disagree on 860 of the 1024 test sets "
          f"for G versus each other proof. The loop survives exactly for witness "
          f"thresholds at least {latex_fraction(mismatch)} within the same rectangle.")
    print(f"Checked {checked_steps} bounded selector constructions and all "
          f"{panel_size + 1} witness onset counts max(860, j).")


if __name__ == "__main__":
    main()
