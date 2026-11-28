"""Reconstruct the graphs and compute both catalog inequalities using Python integers."""
from functools import cache

EDGES = ((0,4), (0,5), (1,5), (1,6), (1,8), (2,6),
         (2,7), (2,8), (3,6), (3,7), (3,8), (4,7))


def vertices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def verify(copies):
    hub = 9 * copies
    n = hub + 4
    full = (1 << n) - 1
    adj = [0] * n

    def edge(a, b):
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    for i in range(copies):
        start = 9 * i
        for a, b in EDGES:
            edge(start + a, start + b)
        edge(hub, start)
    for offset in (0, 2, 3):
        edge(hub + 1, hub + offset)

    def neighbors(mask):
        result = 0
        for v in vertices(mask):
            result |= adj[v]
        return result

    def component(mask):
        reached = mask & -mask
        while new := (neighbors(reached) & mask & ~reached):
            reached |= new
        return reached

    assert component(full) == full

    @cache
    def matching(mask):
        if not mask:
            return 0
        first = component(mask)
        if first != mask:
            return matching(first) + matching(mask ^ first)
        x = max(vertices(mask), key=lambda v: (adj[v] & mask).bit_count())
        remainder = mask ^ (1 << x)
        return max([matching(remainder)] +
                   [1 + matching(remainder ^ (1 << y)) for y in vertices(adj[x] & remainder)])

    # Enumerate the four central vertices and all 512 choices in each branch.
    # Only the number of selected ports (capped at two) affects central domination.
    infinity = n + 1
    optimum = infinity
    for core in range(16):
        central = core << hub
        best = {0: 0}
        for i in range(copies):
            start = 9 * i
            branch = 511 << start
            costs = {}
            for choice in range(512):
                chosen = (choice << start) | central
                if all((adj[v] & chosen).bit_count() >= 2 for v in vertices(branch & ~chosen)):
                    port = choice & 1
                    costs[port] = min(costs.get(port, infinity), choice.bit_count())
            extended = {}
            for count, previous in best.items():
                for port, additional in costs.items():
                    new_count = min(2, count + port)
                    extended[new_count] = min(extended.get(new_count, infinity), previous + additional)
            best = extended
        for ports, cost in best.items():
            if all((adj[v] & central).bit_count() + (ports if v == hub else 0) >= 2
                   for v in vertices((15 << hub) & ~central)):
                optimum = min(optimum, cost + core.bit_count())

    degrees = [a.bit_count() for a in adj]
    minima = sum(1 << v for v, d in enumerate(degrees) if d == min(degrees))
    twos = sum(1 << v for v, d in enumerate(degrees) if d == 2)
    singles = sum((a & neighbors(minima)).bit_count() == 1 for a in adj)
    global_matching = matching(full)
    local_matching = matching(neighbors(twos))
    assert (optimum, global_matching, local_matching, minima.bit_count(), singles) == (
        5 * copies + 2, 4 * copies + 2, 0, 2, 3)
    right_e = global_matching + local_matching + minima.bit_count()
    right_f = global_matching + local_matching + singles
    print(f'{copies} branches, {n} vertices: gamma2={optimum}, matching={global_matching}, '
          f'neighborhood matching={local_matching}, bounds 392e={right_e} and 392f={right_f}.')
    return optimum > right_e, optimum > right_f


if __name__ == '__main__':
    assert verify(3) == (True, False)
    for count in (4, 5, 6, 7):
        assert verify(count) == (True, True)
