"""Exact, deterministic certificates for the comparison-based fair-division probe."""

from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations, pairwise, product
from math import gcd

CHORE3 = (
    (6, 15, 22, 26, 10, 7, 12, 19, 12),
    (6, 15, 23, 26, 10, 8, 11, 18, 12),
    (6, 16, 22, 27, 10, 7, 11, 18, 12),
)
GOOD3 = (
    (1, 16, 23, 26, 4, 10, 12, 19, 9),
    (1, 16, 22, 26, 4, 9, 13, 20, 9),
    (1, 15, 23, 25, 4, 10, 13, 20, 9),
)
A = (19, 40, 31, 37, 16, 37, 25, 40, 25, 31, 59)
B = (7, 15, 9, 13, 5, 13, 8, 15, 8, 9, 18)
CHORE4 = (A, A, B, B)
G = (1, 17, 3, 10, 1, 10, 7, 7, 7, 3, 18)
H = (1, 14, 5, 10, 1, 9, 6, 7, 7, 5, 19)
GOOD4 = (G, G, H, H)


@lru_cache(None)
def sums(row):
    result = [0]
    for cost in row:
        result += [x + cost for x in result]
    return tuple(result)


def submasks(mask):
    subset = mask
    yield subset
    while subset:
        subset = (subset - 1) & mask
        yield subset


def cover(tables, level):
    """Exhaust all splits as needed. Return a feasible labeled partition or None."""
    full = len(tables[0]) - 1

    @lru_cache(None)
    def visit(i, left):
        if i == len(tables) - 1:
            return (left,) if tables[i][left] <= level else None
        for bundle in submasks(left):
            if tables[i][bundle] <= level:
                rest = visit(i + 1, left ^ bundle)
                if rest is not None:
                    return (bundle,) + rest
        return None

    return visit(0, full)


def bottleneck(tables):
    """Minimize max_i tables[i][bundle_i], with an optimality and feasibility check."""
    levels = sorted(set().union(*tables))
    indices = {x: i for i, x in enumerate(levels)}
    ranks = [tuple(indices[x] for x in table) for table in tables]
    lo, hi = -1, len(levels) - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if cover(ranks, mid) is None:
            lo = mid
        else:
            hi = mid
    witness = cover(ranks, hi)
    assert witness is not None and cover(ranks, hi - 1) is None
    assert max(table[mask] for table, mask in zip(tables, witness)) == levels[hi]
    return levels[hi], witness


@lru_cache(None)
def mms(row, n, goods):
    costs = sums(row)
    scores = tuple(-v for v in costs) if goods else costs
    val, partition = bottleneck([scores] * n)
    return (-val if goods else val), partition


def approximation(row, mu, goods):
    if goods:
        # All MMS values in these certificates are positive. None denotes infinity.
        return tuple(max(Fraction(1), Fraction(mu, v)) if v else None for v in sums(row))
    return tuple(max(Fraction(1), Fraction(v, mu)) for v in sums(row))


def scores(profile, goods):
    shares = tuple(mms(row, len(profile), goods)[0] for row in profile)
    assert min(shares) > 0
    return shares, [approximation(row, mu, goods) for row, mu in zip(profile, shares)]


def replace_infinity(tables):
    # Use a sentinel strictly above all finite entries. Verify the optimum is finite.
    big = 1 + max(x for table in tables for x in table if x is not None)
    return [tuple(big if x is None else x for x in table) for table in tables], big


def family_opt(profiles, goods):
    """Compute each cardinal optimum and min_X max_J rho(X,J)/alpha*(J)."""
    norms, all_tables = [], []
    for profile in profiles:
        _, ratios = scores(profile, goods)
        finite, big = replace_infinity(ratios)
        alpha, witness = bottleneck(finite)
        assert alpha < big
        norms.append((alpha, witness))
        all_tables.append([[v / alpha if v is not None else None for v in row] for row in ratios])
    robust = []
    for agent_tables in zip(*all_tables):
        row = [None if None in values else max(values) for values in zip(*agent_tables)]
        robust.append(row)
    finite, big = replace_infinity(robust)
    optimum, witness = bottleneck(finite)
    assert optimum < big
    return norms, optimum, witness


def change(profile, agent, item, by):
    rows = list(profile)
    rows[agent] = tuple(x + by * (j == item) for j, x in enumerate(rows[agent]))
    return tuple(rows)


def refine(endpoints, scale):
    left, right = endpoints
    size = 1 << len(left[0])
    common = tuple(
        tuple(size * (a + b) + (1 << j) for j, (a, b) in enumerate(zip(v, w)))
        for v, w in zip(left, right)
    )
    return tuple(
        tuple(tuple(scale * a + b for a, b in zip(row, tie)) for row, tie in zip(profile, common))
        for profile in endpoints
    )


def order(row):
    return sorted(range(1 << len(row)), key=sums(row).__getitem__)


def strict_common_order(endpoints, profiles):
    count = 0
    for v, w, x, y in zip(*endpoints, *profiles):
        ranking = order(x)
        assert ranking == order(y)
        for s, t in pairwise(ranking):
            assert sums(x)[s] < sums(x)[t] and sums(y)[s] < sums(y)[t]
            assert sums(v)[s] <= sums(v)[t] and sums(w)[s] <= sums(w)[t]
        count += len(ranking)
    return count


def check_pair(name, base, goods, modifications, limit):
    n = len(base)
    endpoints = tuple(change(base, agent, item, -1 if goods else 1) for agent, item in modifications)
    base_shares, _ = scores(base, goods)
    base_opts, _, _ = family_opt((base,), goods)
    assert base_opts[0][0] == limit
    norms, gap, witness = family_opt(endpoints, goods)
    assert [alpha for alpha, _ in norms] == [1, 1] and gap == limit
    print(f"{name}: n={n}, m={len(base[0])}, allocations={n ** len(base[0])}")
    print(f"  base MMS={base_shares}, cardinal optimum={limit}")
    for j, ((alpha, allocation), profile) in enumerate(zip(norms, endpoints), 1):
        shares, _ = scores(profile, goods)
        print(f"  boundary {j}: MMS={shares}, alpha*={alpha}, optimum masks={allocation}")
    print(f"  boundary minimax={gap}, masks={witness}")
    profiles = refine(endpoints, 10**8)
    count = strict_common_order(endpoints, profiles)
    norms, value, witness = family_opt(profiles, goods)
    assert 1 < value <= limit and all(alpha > 1 for alpha, _ in norms)
    print(f"  common strict order: {count // n} subsets per agent")
    for j, ((alpha, allocation), profile) in enumerate(zip(norms, profiles), 1):
        shares, _ = scores(profile, goods)
        print(f"  finite {j}: MMS={shares}, alpha*={alpha}, optimum masks={allocation}")
    print(f"  finite minimax={value}, masks={witness}")
    return endpoints, profiles


def bit(mask, j):
    return (mask >> j) & 1


def soda_cell(endpoints, profiles):
    size = 1 << len(A)
    left, right = endpoints
    rows = tuple(
        tuple(size * (a + b) + (1 << j) for j, (a, b) in enumerate(zip(x, y)))
        for x, y in zip(left, right)
    )
    assert all(order(v) == order(w) for v, w in zip(rows, profiles[0]))
    fixed = (136, 7, 1296, 608)
    assert sum(fixed) == (1 << 11) - 1 and all(
        not (s & t) for i, s in enumerate(fixed) for t in fixed[:i]
    )
    benchmarks = []
    for row in rows:
        mu, _ = mms(row, 4, False)
        benchmarks.append(sums(row).index(mu))
    assert benchmarks[2:] == [76, 76]
    assert all(sums(rows[i])[fixed[i]] <= sums(rows[i])[benchmarks[i]] for i in (0, 1))
    assert sums(rows[3])[608] <= sums(rows[3])[1296]
    # (cheaper mask, dearer mask, integer multiplier).
    terms = (
        (18, 33, 12),
        (3, 12, 6),
        (129, 276, 5),
        (400, 73, 1),
        (386, 525, 12),
        (1297, 194, 18),
        (1584, 78, 8),
        (1824, 91, 4),
    )
    for x, y, k in terms:
        assert k > 0 and sums(rows[2])[x] < sums(rows[2])[y]
    for j in range(11):
        assert sum(k * (bit(y, j) - bit(x, j)) for x, y, k in terms) == 31 * bit(76, j) - 30 * bit(
            1296, j
        )
    print(f"SODA v2 full ranking class: benchmark masks={tuple(benchmarks)}")
    print(f"  universal allocation={fixed}, dual terms={len(terms)}, exact class distortion=31/30")


# The following finite polyhedral proof covers all real additive inputs at (3, 9).
NINE_ALL = (1 << 9) - 1
NINE_SUBSETS = tuple(submasks(NINE_ALL))
SPLITS = tuple(tuple(submasks(s)) for s in range(NINE_ALL + 1))
PARTITIONS = tuple(
    (a, b, NINE_ALL ^ a ^ b)
    for a in range(1, NINE_ALL)
    for b in SPLITS[NINE_ALL ^ a]
    if a < b < NINE_ALL ^ a ^ b
)
SUPPORTS = tuple(combinations(range(9), 3))
PREFIX_COUNTS = tuple(
    tuple((s & ((2 << j) - 1)).bit_count() for j in range(9)) for s in range(NINE_ALL + 1)
)
ALL_BUNDLES = (1 << (NINE_ALL + 1)) - 1


def flags(indices):
    result = 0
    for index in indices:
        result |= 1 << index
    return result


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def primitive(vector):
    factor = gcd(*vector)
    assert factor > 0
    return tuple(x // factor for x in vector)


@lru_cache(None)
def partition_vertices(partition):
    """Rays in nonnegative gap coordinates with three equally valued parts."""
    a, b, c = (PREFIX_COUNTS[s] for s in partition)
    d = [x - y for x, y in zip(a, b)]
    e = [y - z for y, z in zip(b, c)]
    found = set()
    for support in SUPPORTS:
        kernel = cross([d[i] for i in support], [e[i] for i in support])
        if max(kernel) <= 0:
            kernel = tuple(-x for x in kernel)
        if min(kernel) < 0 or max(kernel) == 0:
            continue
        if not sum(a[i] * x for i, x in zip(support, kernel)):
            continue
        vertex = [0] * 9
        for i, x in zip(support, kernel):
            vertex[i] = x
        found.add(primitive(vertex))
    return tuple(sorted(found))


@lru_cache(maxsize=4096)
def gap_sums(gaps):
    value = sum(gaps)
    row = []
    for gap in gaps:
        row.append(value)
        value -= gap
    # Avoid retaining every intermediate vertex in the global input-row cache.
    costs = [0]
    for value in row:
        costs += [x + value for x in costs]
    return costs


@lru_cache(None)
def two_parts(acceptable):
    """Bit s says s can be split into two universally acceptable bundles."""
    return flags(
        s
        for s in NINE_SUBSETS
        if any((acceptable >> b) & (acceptable >> (s ^ b)) & 1 for b in SPLITS[s])
    )


def common_allocation(acceptable):
    a, b, c = acceptable
    for x in NINE_SUBSETS:
        if bit(a, x):
            rest = NINE_ALL ^ x
            if any(bit(b, y) and bit(c, rest ^ y) for y in SPLITS[rest]):
                return True
    return False


class SmallItemBound:
    """A positive margin means a bundle violates the claimed approximation."""

    def __init__(self, goods, size=9):
        assert size in (8, 9)
        self.goods = goods
        self.size = size
        # Cache within this proof run, which fixes the sign, size and threshold.
        self.vertex_good = cache(self._vertex_good)
        self.vertices = cache(self._vertices)
        self.guaranteed = cache(self._guaranteed)
        self.p, self.q = (39, 40) if goods else (44, 43)
        if size == 8:
            self.p, self.q = 1, 1

    def margin(self, vertex, benchmark, bundle):
        cost = gap_sums(vertex)
        diff = self.q * cost[bundle] - self.p * cost[benchmark]
        return -diff if self.goods else diff

    def _vertex_good(self, vertex, benchmark):
        costs = gap_sums(vertex)
        target = self.p * costs[benchmark]
        if self.goods:
            return flags(s for s, v in enumerate(costs) if self.q * v >= target)
        return flags(s for s, v in enumerate(costs) if self.q * v <= target)

    def _vertices(self, partition, bad):
        """Closure vertices after imposing every listed *strict* bad inequality."""
        if not bad:
            base = partition_vertices(partition)
            # A ninth zero item pads an eight-item instance in the common ordering.
            return tuple(v for v in base if v[-1] == 0) if self.size == 8 else base
        old = self.vertices(partition, bad[:-1])
        ref = partition[0]
        slack = [self.margin(v, ref, bad[-1]) for v in old]
        if not any(x > 0 for x in slack):
            return ()
        if min(slack) >= 0:
            return old
        kept = {v for v, x in zip(old, slack) if x >= 0}
        active = [
            flags(j for j, x in enumerate(v) if x == 0)
            | flags(9 + j for j, h in enumerate(bad[:-1]) if self.margin(v, ref, h) == 0)
            for v in old
        ]
        for i, pos in enumerate(slack):
            if pos <= 0:
                continue
            for j, neg in enumerate(slack):
                if neg >= 0:
                    continue
                shared = active[i] & active[j]
                # The minimal common face is an edge iff it has no third vertex.
                if any(k not in (i, j) and face & shared == shared for k, face in enumerate(active)):
                    continue
                cut = primitive([pos * y - neg * x for x, y in zip(old[i], old[j])])
                kept.add(cut)
        # A centroid satisfies all strict cuts iff each cut is strict somewhere.
        if any(all(self.margin(v, ref, h) == 0 for v in kept) for h in bad[:-1]):
            return ()
        return tuple(sorted(kept))

    def _guaranteed(self, partition, bad):
        vertices = self.vertices(partition, bad)
        if not vertices:
            return None
        good = ALL_BUNDLES
        for vertex in vertices:
            good &= self.vertex_good(vertex, partition[0])
        return good

    def candidate_triples(self):
        parts = PARTITIONS
        if self.size == 8:
            # Attach the padding item to the block containing item one.
            parts = [p for p in parts if any(s & 257 == 257 for s in p)]
        good = {p: self.guaranteed(p, ()) for p in parts if self.vertices(p, ())}
        complements = {p: flags(NINE_ALL ^ x for x in p) for p in good}
        pairs = {p: two_parts(w) for p, w in good.items()}
        edges = {
            p: {
                q
                for q in good
                if p < q and not (pairs[p] & complements[q] or pairs[q] & complements[p])
            }
            for p in good
        }
        triangles = [
            (p, q, r) for p in good for q in sorted(edges[p]) for r in sorted(edges[p] & edges[q])
        ]
        return len(parts), len(good), sum(map(len, edges.values())), triangles

    def rule_out(self, partitions, bad):
        steps = 0
        while True:
            good = [self.guaranteed(p, cuts) for p, cuts in zip(partitions, bad)]
            if None in good or common_allocation(good):
                return steps
            # Where the other two have a guaranteed split, this agent must fail.
            choices = []
            for i, (p, cuts) in enumerate(zip(partitions, bad)):
                left, right = good[(i + 1) % 3], good[(i + 2) % 3]
                vertices = self.vertices(p, cuts)
                for x in NINE_SUBSETS:
                    rem = NINE_ALL ^ x
                    if x in cuts or not any(bit(left, y) and bit(right, rem ^ y) for y in SPLITS[rem]):
                        continue
                    margins = [self.margin(v, p[0], x) for v in vertices]
                    if min(margins) < 0:
                        # This ordering only chooses which necessary inequality to apply first.
                        priority = Fraction(sum(a > 0 for a in margins), len(vertices))
                        choices.append((priority, i, x))
            assert choices, ("unresolved case", partitions, bad)
            _, i, x = min(choices)
            bad[i] = tuple(sorted((*bad[i], x)))
            steps += 1

    def check(self):
        count, feasible, pairs, triples = self.candidate_triples()
        marked, extra, cuts = 0, 0, 0
        for partitions in triples:
            for mark in product(range(3), repeat=3):
                bad = [
                    tuple(
                        sorted(
                            x
                            for j, p in enumerate(partitions)
                            if j != i
                            for k, x in enumerate(p)
                            if k != mark[j]
                        )
                    )
                    for i in range(3)
                ]
                steps = self.rule_out(partitions, bad)
                marked += 1
                extra += steps > 0
                cuts += steps
        factor = Fraction(self.q, self.p) if self.goods else Fraction(self.p, self.q)
        print(
            f"All real (3,{self.size}) {'goods' if self.goods else 'chores'}: partitions={count}, "
            f"feasible={feasible}, pairs={pairs}, triples={len(triples)}"
        )
        print(
            f"  marked triples={marked}, needing further cuts={extra}, cuts={cuts}, "
            f"unresolved=0, exact distortion={factor}"
        )


def neighbor_grid():
    """Allow one independent +/-1 item change, or none, in each of the four rows."""
    families = []
    full = (1 << 11) - 1
    for base in (A, B):
        rows = [base] + [change((base,), 0, j, d)[0] for d in (-1, 1) for j in range(11)]
        bundles = []
        for row in rows:
            mu, _ = mms(row, 4, False)
            bundles.append([s for s, x in enumerate(sums(row)) if 30 * x <= 31 * mu])
        signatures = []
        for i, first in enumerate(bundles):
            for second in bundles[: i + 1]:
                # First type stores its attainable unions, second their complements.
                flip = full if base == B else 0
                possible = {flip ^ (s | t) for s in first for t in second if not s & t}
                signatures.append(flags(possible))
        families.append(signatures)
    left, right = families
    failures = sum(not (x & y) for x in left for y in right)
    assert not failures
    print(
        f"Four-agent +/-1 grid: labeled profiles={23**4}, symmetry classes={len(left) * len(right)}, "
        f"cardinal optima above 31/30={failures}"
    )


def two_agent_cut_check():
    """Test the logarithmic EF1 prefix procedure on every five-item ternary row pair."""
    m = 5
    full = (1 << m) - 1
    rows = list(product(range(3), repeat=m))
    worst_queries = 0
    for row in rows:
        a = sums(row)
        lo, hi, used = 0, m, 0
        while hi - lo > 1:
            mid = (lo + hi) // 2
            prefix = (1 << mid) - 1
            used += 1
            if a[full ^ prefix] <= a[prefix]:
                hi = mid
            else:
                lo = mid
        pivot = 1 << (hi - 1)
        left, right = pivot - 1, full ^ ((pivot << 1) - 1)
        if a[left] <= a[right]:
            left |= pivot
        else:
            right |= pivot
        for other in rows:
            b = sums(other)
            y = left if b[left] <= b[right] else right
            x = full ^ y
            for own, other_mask, table in ((x, y, a), (y, x, b)):
                if own:
                    best = min(table[own ^ (1 << j)] for j in range(m) if bit(own, j))
                    assert best <= table[other_mask] and 2 * best <= table[full]
        worst_queries = max(worst_queries, used + 2)
    assert worst_queries <= (m - 1).bit_length() + 2
    print(
        f"Two-agent EF1/PROP1: ternary five-item profiles={len(rows) ** 2}, "
        f"maximum comparisons={worst_queries}"
    )


def two_agent_mms_check():
    """Run ordinal cut-and-choose, including ties and zero benchmarks."""
    rows = list(product(range(3), repeat=5))
    full = (1 << 5) - 1
    for goods in (False, True):
        for cutter in rows:
            values = sums(cutter)
            ranks = {v: k for k, v in enumerate(sorted(set(values)))}
            # Rank pairs as the cutter would using only bundle comparisons.
            costs = [ranks[v] * (-1 if goods else 1) for v in values]
            first = min(range(full + 1), key=lambda s: max(costs[s], costs[full ^ s]))
            options = (first, full ^ first)
            for chooser in rows:
                choice = (max if goods else min)(options, key=sums(chooser).__getitem__)
                for row, mask in ((cutter, full ^ choice), (chooser, choice)):
                    share, _ = mms(row, 2, goods)
                    value = sums(row)[mask]
                    assert (value >= share) if goods else (value <= share)
    print(f"Two-agent MMS: ternary five-item profiles={len(rows) ** 2} per sign, all exact")


if __name__ == "__main__":
    check_pair("Three-agent chores", CHORE3, False, ((0, 1), (1, 0)), Fraction(44, 43))
    check_pair("Three-agent goods", GOOD3, True, ((0, 1), (1, 0)), Fraction(40, 39))
    check_pair("Four-agent goods", GOOD4, True, ((2, 1), (3, 1)), Fraction(21, 20))
    endpoints, profiles = check_pair(
        "Four-agent chores (v2)", CHORE4, False, ((3, 6), (2, 6)), Fraction(31, 30)
    )
    soda_cell(endpoints, profiles)
    neighbor_grid()
    SmallItemBound(False, size=8).check()
    SmallItemBound(True, size=8).check()
    SmallItemBound(False).check()
    SmallItemBound(True).check()
    two_agent_cut_check()
    two_agent_mms_check()
