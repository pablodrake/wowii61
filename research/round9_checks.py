"""Certificates and finite checks for codex_round9.md (Python 3.10+)."""
import argparse
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from random import Random

import networkx as nx

from round8_checks import (
    allocation_graph, alpha, complete_layers, degs, delete, diam, dists,
    edges, forest_num, from_edges, induced, residue, stats, triangle_chain,
)
from inv import elim_seq


def independent_sets_of_size(graph, size):
    return [set(s) for s in combinations(range(len(graph)), size)
            if all(not graph[u] >> v & 1 for u, v in combinations(s, 2))]


def atlas_checks():
    tight_diam3 = Counter()
    omitted_cases = Counter()
    min_leaf_cases = Counter()
    blowup_bases = []
    for native in nx.graph_atlas_g():
        if len(native) < 2:
            continue
        graph = from_edges(len(native), native.edges)
        n = len(graph)
        diameter, a, r, f = stats(graph)
        if f != a + 1:
            continue
        if a >= 2:
            z = min(range(n), key=degs(graph).__getitem__)
            pendant = from_edges(n + 1, edges(graph) + [(z, n)])
            assert residue(degs(pendant)) <= a
            min_leaf_cases[a] += 1
        if diameter != 3:
            continue
        distances = [dists(graph, v) for v in range(n)]
        sets = independent_sets_of_size(graph, a)
        omitted_roots = set()
        for independent in sets:
            outside = set(range(n)) - independent
            independent_mask = sum(1 << v for v in independent)
            for v, w in combinations(outside, 2):
                assert (graph[v] & graph[w] & independent_mask).bit_count() >= (
                    1 if graph[v] >> w & 1 else 2)
            for u in independent:
                keep = [v for v in range(n) if v != u]
                h = induced(graph, keep)
                assert [dists(h, i) for i in range(n - 1)] == [
                    [distances[v][w] for w in keep] for v in keep]
            for x in outside:
                far = {v for v, d in enumerate(distances[x]) if d == 3}
                if not far:
                    continue
                assert far <= independent
                omitted_roots.add(x)
                for u, degree in enumerate(degs(graph)):
                    if degree != max(degs(graph)) or residue(degs(delete(graph, u))) != a:
                        continue
                    if u == x:
                        case = "x"
                    elif u in independent:
                        case = f"I{distances[x][u]}"
                    elif all(graph[q] == 1 << u for q in far):
                        case = "cut"
                    else:
                        case = "other"
                    omitted_cases[case] += 1
        if omitted_roots:
            assert r < a
            blowup_bases.append((graph, a))
        if r == a:
            tight_diam3[n] += 1
    print("Diameter-3 equality graphs by order:", dict(tight_diam3))
    print("Omitted endpoint + equality after max deletion, by case:", dict(omitted_cases))
    print("Gap-one atlas graphs with alpha >= 2, min-degree leaf test:", dict(min_leaf_cases))
    return blowup_bases


def clique_blowups(bases, widths):
    # A forest taking two vertices from a clique bag omits every neighboring
    # bag. The doubled positions are independent and the remaining forest
    # uses at most one vertex per available position.
    profiles = trials = 0
    largest_order = 0
    for graph, a in bases:
        vertices = set(range(len(graph)))
        bad_doubles = []
        for size in range(1, len(graph) + 1):
            for choice in combinations(vertices, size):
                if any(graph[u] >> v & 1 for u, v in combinations(choice, 2)):
                    continue
                forbidden = set(choice)
                for v in choice:
                    forbidden.update(w for w in vertices if graph[v] >> w & 1)
                if 2 * size + forest_num(induced(graph, vertices - forbidden)) > a + 1:
                    bad_doubles.append(set(choice))
        degrees = [list(v for v in vertices if graph[u] >> v & 1) for u in vertices]
        for size in range(1, len(graph) + 1):
            for support in combinations(vertices, size):
                if any(bad <= set(support) for bad in bad_doubles):
                    continue
                profiles += 1
                for assignment in product(widths, repeat=size):
                    weight = [1] * len(graph)
                    for v, width in zip(support, assignment):
                        weight[v] = width
                    seq = [weight[v] - 1 + sum(weight[w] for w in degrees[v])
                           for v in vertices for _ in range(weight[v])]
                    trials += 1
                    largest_order = max(largest_order, len(seq))
                    assert residue(seq) < a, (edges(graph), weight, a)
    print("Clique blowups (base graphs, supports, lists, max order):",
          len(bases), profiles, trials, largest_order)


def boundary_21():
    layers, edge_list = complete_layers((1, 1, 2, 25, 21, 25, 2, 1, 1))
    for near in (layers[3], layers[5]):
        for i in range(0, len(near), 5):
            edge_list.extend(combinations(near[i:i + 5], 2))
    return from_edges(79, edge_list), layers


def interval_bound(graph, layers, span):
    best = [0]
    for stop in range(1, len(layers) + 1):
        best.append(min(
            best[start] + residue(degs(induced(graph, sum(layers[start:stop], []))))
            for start in range(max(0, stop - span), stop)
        ))
    return best[-1]


def tilings():
    for graph, layers, expected in ((*allocation_graph(), 3), (*boundary_21(), 4)):
        center = sum(layers[2:7], [])
        left = sum(layers[:2], [])
        right = sum(layers[7:], [])
        center_graph = induced(graph, center)
        sequence = elim_seq(degs(center_graph))
        assert sequence.count(0) == expected
        assert residue(degs(induced(graph, left))) == 1
        assert residue(degs(induced(graph, right))) == 1
        assert residue(degs(graph)) <= interval_bound(graph, layers, 5) <= expected + 2
        print("Boundary (T, center R, partition R bound, positive layoffs):",
              len(layers[4]), expected, expected + 2,
              len(sequence) - expected)
    graph, _, _, _, parts = triangle_chain(4)
    assert all(residue(degs(induced(graph, part))) == 2 for part in parts)


def examples():
    # Equality after deleting a maximum-degree omitted endpoint of H.
    graph = from_edges(7, [(0, 1), (0, 3), (0, 4), (0, 5), (1, 2),
                          (1, 5), (1, 6), (2, 3), (3, 4), (3, 5)])
    assert stats(graph) == (3, 4, 3, 5)
    assert degs(graph)[3] == max(degs(graph))
    assert stats(delete(graph, 3)) == (3, 4, 4, 5)
    assert dists(graph, 3)[6] == 3
    assert {2, 4, 5, 6} in independent_sets_of_size(graph, 4)

    # A tight diameter-four graph can have a max-degree diametral endpoint.
    graph = from_edges(11, [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6),
                           (1, 10), (2, 4), (2, 5), (2, 7), (2, 10), (3, 4),
                           (3, 6), (3, 7), (3, 10), (5, 8), (6, 8), (7, 8),
                           (8, 9)])
    assert stats(graph) == (4, 6, 3, 7) and dists(graph, 4)[9] == 4
    assert degs(graph)[4] == max(degs(graph)) == 4
    assert stats(delete(graph, 4)) == (4, 5, 3, 7)

    # Extend the witness to diameter sixteen with three ordinary C4 strips.
    chain_edges = edges(graph)
    left = 9
    for start in (11, 16, 21):
        x, c, d, y, right = range(start, start + 5)
        chain_edges.extend([(left, x), (x, c), (x, d), (c, y), (d, y), (y, right)])
        left = right
    graph = from_edges(26, chain_edges)
    assert stats(graph) == (16, 15, 8, 19) and dists(graph, 4)[25] == 16
    assert degs(graph)[4] == max(degs(graph)) == 4
    assert stats(delete(graph, 4)) == (16, 14, 8, 19)

    # Two forced endpoints at distance three with no legal first leaf switch.
    graph = from_edges(5, [(0, 1), (0, 2), (1, 2), (0, 3), (1, 4)])
    assert stats(graph) == (3, 3, 3, 4)
    assert all({3, 4} <= choice for choice in independent_sets_of_size(graph, 3))

    # The two-center layoff identity and the matching-complement base case.
    for m in range(1, 41):
        n = 2 * m
        seq = [n - 1] + [n - 2] * (n - 1) + [1]
        assert residue(seq) == 2
    print("Fixed maximum-degree examples and pendant residue checks passed.")


def complementary_stars():
    tested = 0
    for count in range(2, 6):
        for widths in combinations_with_replacement(range(1, 6), count):
            blocks = []
            start = 0
            for width in widths:
                blocks.append(list(range(start, start + width)))
                start += width
            missing = {(block[0], v) for block in blocks for v in block[1:]}
            edge_list = set(combinations(range(start), 2)) - missing
            for block in blocks:
                if len(block) < 2:
                    continue
                c = block[0]
                for x in set(range(start)) - set(block):
                    switched = edge_list - {tuple(sorted((c, x)))}
                    switched.add((c, start))
                    assert residue(degs(from_edges(start + 1, switched))) <= 2
                    tested += 1
    print("Case 3 complementary-star switches:", tested)


def layered_alpha(widths, cliques, omit=-1):
    previous_used = previous_skipped = 0
    for i, (width, clique) in enumerate(zip(widths, cliques)):
        width -= i == omit
        weight = min(1, width) if clique else width
        previous_used, previous_skipped = (
            previous_skipped + weight, max(previous_used, previous_skipped))
    return max(previous_used, previous_skipped)


def layered_forest(widths, cliques):
    states = {(0, 0): 0}
    for i, width in enumerate([*widths, 0]):
        limit = min(2, width) if i < len(widths) and cliques[i] else width
        next_states = {}
        for (left, middle), score in states.items():
            for right in range(limit + 1):
                if middle >= 2 and (left + right > 1 or cliques[i - 1] and left + right):
                    continue
                key = (middle, right)
                next_states[key] = max(next_states.get(key, 0), score + right)
        states = next_states
    return max(states.values())


def long_endpoint_search(trials):
    rng = Random(615)
    for gap, diameter in ((2, 6), (3, 9), (4, 12), (5, 15), (5, 16)):
        count = 0
        n = diameter + 1
        endpoint_layers = (0, 1, n - 2, n - 1) if diameter == 16 else (0, n - 1)
        for _ in range(trials):
            widths = rng.choices(range(1, 11), [20, 12, 7, 5, 3, 2, 2, 1, 1, 1], k=n)
            cliques = [rng.randrange(2) for _ in widths]
            a = layered_alpha(widths, cliques)
            if all(layered_alpha(widths, cliques, end) != a for end in endpoint_layers):
                continue
            if layered_forest(widths, cliques) != a + gap:
                continue
            count += 1
            padded = [0, *widths, 0]
            degrees = [padded[i] + padded[i + 2] + cliques[i] * (width - 1)
                       for i, width in enumerate(widths) for _ in range(width)]
            assert residue(degrees) < a, (gap, widths, cliques, a)
        print("Long endpoint search (diameter, trials, omitted endpoint and exact gap):",
              diameter, trials, count)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--widths", type=int, nargs="+", default=[2, 3, 5])
    parser.add_argument("--long-trials", type=int, default=0)
    args = parser.parse_args()
    if min(args.widths) < 2:
        parser.error("all clique widths must be at least two")
    examples()
    complementary_stars()
    tilings()
    clique_blowups(atlas_checks(), args.widths)
    if args.long_trials:
        long_endpoint_search(args.long_trials)
