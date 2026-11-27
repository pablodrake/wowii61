"""Reproducible checks for codex_round10.md (Python 3.10+, NetworkX)."""
import argparse
from collections import Counter
from itertools import combinations, product
from random import Random

import networkx as nx

from round8_checks import alpha, complete_layers, degs, diam, dists, edges, forest_num
from round8_checks import from_edges, induced, residue, stats, triangle_chain
from round9_checks import independent_sets_of_size, interval_bound


def neighbors(graph, vertex):
    return {i for i in range(len(graph)) if graph[vertex] >> i & 1}


def pair_condition(graph, independent):
    outside = set(range(len(graph))) - independent
    for v, w in combinations(outside, 2):
        count = len(neighbors(graph, v) & neighbors(graph, w) & independent)
        if count < (1 if w in neighbors(graph, v) else 2):
            return False
    return True


def changed(graph, removed, added, omit=()):
    pairs = set(edges(graph))
    removed = {tuple(sorted(edge)) for edge in removed}
    added = {tuple(sorted(edge)) for edge in added}
    assert removed <= pairs and not pairs & added
    new = from_edges(len(graph), (pairs - removed) | added)
    assert degs(new) == degs(graph)
    return induced(new, set(range(len(graph))) - set(omit))


def atlas():
    return [from_edges(len(g), g.edges) for g in nx.graph_atlas_g() if len(g)]


def cut_check(graph, x, u, q, counts, examples):
    a = 4
    keep = sorted(set(range(len(graph))) - {u, q})
    k = induced(graph, keep)
    if stats(k)[1:] != (3, 3, 4):
        return
    counts["case 3 with exact K"] += 1
    max_sets = [{keep[i] for i in s} for s in independent_sets_of_size(k, 3)]
    s = neighbors(graph, u) - {q}
    x_set = set(keep) - s
    nx_set = neighbors(graph, x)
    counts["case 3 degree " + str(len(nx_set))] += 1
    assert x in x_set and nx_set <= set(keep)
    assert all(x in j or len(nx_set & s & j) >= 2 for j in max_sets)
    for w in sorted(x_set):
        supports = neighbors(graph, w)
        switch_r = set()
        forces = {}
        for v in sorted(supports):
            switched = changed(graph, [(u, q), (v, w)], [(q, v), (u, w)], [u])
            kept = sorted(set(range(len(graph))) - {u})
            r = residue(degs(switched))
            switch_r.add(r)
            assert residue(degs(graph)) <= r <= alpha(switched) <= a
            assert alpha(switched) == a - int(all(v in j for j in max_sets))
            assert all(q in {kept[i] for i in j} for j in
                       independent_sets_of_size(switched, alpha(switched))
                       if alpha(switched) == a)
            forces[v] = all(w in j for j in max_sets if v not in j)
            if not (supports & neighbors(graph, v)):
                counts["triangle-free witness edges"] += 1
                assert forces[v] and r < a
        assert len(switch_r) == 1
        if any(forces[c] and forces[d] and d not in neighbors(graph, c)
               for c, d in combinations(supports, 2)):
            counts["synchronized witness pairs"] += 1
            counts["synchronized root witnesses"] += int(w == x)
            assert max(switch_r) < a
        if w == x and len(nx_set) <= 3:
            counts["cut roots of degree at most 3"] += 1
            assert max(switch_r) < a
        if w == x and max(switch_r) == a:
            counts["cut roots where every root switch keeps residue 4"] += 1
            examples.setdefault("case 3 root switches keep 4", (graph, x, u, q))


def check_short(graph, counts, examples, roots=None):
    if diam(graph) != 3 or alpha(graph) != 4 or forest_num(graph) != 5:
        return
    all_sets = independent_sets_of_size(graph, 4)
    for j in all_sets:
        assert pair_condition(graph, j)
    r = residue(degs(graph))
    delta = max(degs(graph))
    for x in (range(len(graph)) if roots is None else roots):
        dist = dists(graph, x)
        far = {q for q, d in enumerate(dist) if d == 3}
        choices = [j for j in all_sets if x not in j]
        if not (far and choices):
            continue
        counts["pointed alpha=4, gap 1"] += 1
        assert r < 4
        assert all(far <= j for j in choices)
        for u, degree in enumerate(degs(graph)):
            if degree != delta:
                continue
            keep = sorted(set(range(len(graph))) - {u})
            h = induced(graph, keep)
            rh = residue(degs(h))
            survivors = [j for j in all_sets if u not in j]
            if u == x:
                counts["case 1 pointed choices"] += 1
                counts["case 1 first deletion keeps 4"] += int(rh == 4)
                for q in far:
                    for y in sorted(neighbors(graph, q)):
                        witnesses = neighbors(graph, x) - neighbors(graph, y)
                        assert witnesses
                        for w in sorted(witnesses):
                            t = changed(graph, [(x, w), (y, q)], [(x, q), (y, w)], [x])
                            at, rt, ft = stats(t)[1:]
                            assert at == 4 and r <= rt <= at and ft <= 6
                            h_without_edge = from_edges(len(graph), set(edges(graph)) -
                                                        {tuple(sorted((y, q)))})
                            bridge = dists(induced(h_without_edge, keep),
                                           keep.index(y))[keep.index(q)] == -1
                            if diam(h) <= 3 and diam(h) >= 0:
                                assert bridge == (len(neighbors(graph, q)) == 1)
                            if bridge:
                                assert ft <= 5
                            counts["case 1 checked switches"] += 1
                            if ft == 6:
                                examples.setdefault("case 1 forest gap grows", (graph, x, q, y, w, rh, rt))
                            if rh == 4 and rt == 4 and ft == 6:
                                counts["case 1 equality retained, switched gap 2"] += 1
                                examples.setdefault("case 1 switched gap 2", (graph, x, q, y, w))
            if rh == 4 and len(far) == 1:
                q = min(far)
                if neighbors(graph, q) == {u} and sum(d == 1 for d in degs(graph)) == 1:
                    cut_check(graph, x, u, q, counts, examples)
            if not any(u in j for j in choices):
                continue
            assert all(dists(h, i) == [dists(graph, v)[w] for w in keep]
                       for i, v in enumerate(keep))
            if not survivors or not 1 <= dist[u] <= 2:
                continue
            if any(not ({x} | far) <= j for j in survivors):
                counts["case 2 lacks forced endpoints after deletion"] += 1
                continue
            for j in choices:
                if u not in j:
                    continue
                k = min(len(j - alt) for alt in survivors)
                counts[f"case 2 forced after deletion R={rh} L{dist[u]} k={k}"] += 1
                assert k >= 2 + (dist[u] == 2)
                if k >= 3:
                    examples.setdefault("case 2 minimal exchange at least 3", (graph, x, u, sorted(j), k))
                for alt in survivors:
                    if len(j - alt) != 2 or j & alt != far:
                        continue
                    v, = j - alt - {u}
                    w, = alt - j - {x}
                    t = changed(graph, [(u, x), (v, w)], [(u, v), (x, w)], [u])
                    assert stats(t)[0:2] == (3, 4) and forest_num(t) == 5
                    assert alpha(induced(t, set(range(len(t))) - {keep.index(x)})) == 4
                    counts["case 2 shared set is all of L3"] += 1
                    examples.setdefault("case 2 common-set switch", (graph, x, u, v, w))


def fixed_short():
    g = [156, 96, 225, 161, 65, 14, 150, 77]
    assert stats(g) == (3, 4, 2, 5) and {1, 2, 3, 4} in independent_sets_of_size(g, 4)
    t = changed(g, [(0, 7), (5, 1)], [(0, 1), (5, 7)], [0])
    assert stats(t) == (3, 4, 3, 6)

    # Case 2 with the common set exactly the far layer, and positive original deficit.
    g = [1008, 1008, 832, 960, 3, 963, 175, 107, 559, 303]
    counts = Counter()
    check_short(g, counts, {})
    assert stats(g) == (3, 4, 2, 5)
    assert counts["case 2 shared set is all of L3"] == 2
    t = changed(g, [(0, 4), (1, 5)], [(0, 1), (4, 5)], [0])
    assert stats(t) == (3, 4, 2, 5)

    # Size-three exchange in L2. The exchange vertex here has degree below maximum.
    g = [432, 440, 184, 262, 391, 391, 128, 119, 59]
    i, j = {0, 1, 2, 6}, {3, 4, 5, 6}
    assert stats(g) == (3, 4, 3, 5) and dists(g, 3)[0] == 2
    assert independent_sets_of_size(g, 4) == [i, j]
    for a in range(1, 3):
        for b in range(3, 6):
            assert b in neighbors(g, a)
    print("Fixed short switch examples passed.")

def combinations_with_min_size(n, minimum):
    for size in range(minimum, n + 1):
        yield from combinations(range(n), size)


def short_search(graphs, trials):
    counts, examples = Counter(), {}
    seen = set()

    def consider(graph, roots=None):
        if tuple(graph) not in seen:
            seen.add(tuple(graph))
            check_short(graph, counts, examples, roots)

    for graph in graphs:
        consider(graph)
        n = len(graph)
        if diam(graph) < 0 or stats(graph)[1:] != (3, 3, 4):
            continue
        for support_mask in range(1, 1 << n):
            support = [v for v in range(n) if support_mask >> v & 1]
            if len(support) + 1 < max(degs(graph)):
                continue
            consider(from_edges(n + 2, edges(graph) + [(n, v) for v in support] + [(n, n + 1)]))
    for graph in graphs:
        n = len(graph)
        if diam(graph) < 0 or stats(graph)[1:] != (4, 4, 5):
            continue
        for support in combinations_with_min_size(n, max(degs(graph))):
            ext = from_edges(n + 1, edges(graph) + [(n, v) for v in support])
            if degs(ext)[n] == max(degs(ext)):
                consider(ext)
    rng = Random(610)
    for _ in range(trials):
        n = rng.randrange(7, 15)
        layers = [0, 3, 1, 1, rng.randrange(1, 4), 2]
        layers += rng.choices((1, 2), k=n - 6)
        independent = {1, 2, 3, 4}
        pairs = {(0, 2), (0, 3), (2, 5), (3, 5), (1, 5)}
        pairs.update((0, v) for v in range(1, n) if layers[v] == 1)
        density = rng.uniform(0.25, 0.95)
        for v, w in combinations(range(1, n), 2):
            if not ({v, w} <= independent) and abs(layers[v] - layers[w]) <= 1:
                if rng.random() < density:
                    pairs.add((v, w))
        graph = from_edges(n, pairs)
        if not pair_condition(graph, independent):
            continue
        consider(graph)
    print("Short search (planted trials, distinct exact inputs):", trials, len(seen))
    for key, value in sorted(counts.items()):
        print(" ", key, value)
    for key, value in examples.items():
        print(" ", key, value)


def joined_bags(bags):
    layers, pairs = complete_layers(tuple(map(len, bags)))
    for layer, bag in zip(layers, bags):
        pairs.extend((layer[v], layer[w]) for v, w in edges(bag))
    return from_edges(sum(map(len, bags)), pairs), layers


def bag_independent(bags, omit=-1):
    used, skipped = 0, 0
    for i, bag in enumerate(bags):
        width = alpha(bag) if i != omit else max(
            alpha(induced(bag, set(range(len(bag))) - {v})) for v in range(len(bag)))
        used, skipped = skipped + width, max(used, skipped)
    return max(used, skipped)


def bag_forest(bags):
    limits = [(alpha(bag), forest_num(bag)) for bag in bags]
    states = {(0, 0): 0}
    for i, (_, maximum) in enumerate([*limits, (0, 0)]):
        update = {}
        for (left, center), value in states.items():
            for right in range(maximum + 1):
                if left + right and center > limits[i - 1][0]:
                    continue
                if center > 1 and left + right > 1:
                    continue
                key = center, right
                update[key] = max(update.get(key, 0), value + right)
        states = update
    return max(states.values())


def four_layers(graphs):
    checked = Counter()
    for middle in graphs:
        c = alpha(middle)
        if c < 2 or forest_num(middle) > c + 1:
            continue
        forced = any(alpha(induced(middle, set(range(len(middle))) - {v})) < c
                     for v in range(len(middle)))
        has_deficit = residue(degs(middle)) < c
        for a, b, d in product(range(1, 5), repeat=3):
            bags = [[0] * a, from_edges(b, combinations(range(b), 2)),
                    middle, from_edges(d, combinations(range(d), 2))]
            graph, _ = joined_bags(bags)
            assert bag_independent(bags) == a + c
            assert bag_forest(bags) == a + c + 1
            if forced or has_deficit:
                assert residue(degs(graph)) <= a + c - 1
                checked["certified four bags"] += 1
            else:
                checked["other four bags"] += 1
            if not (forced or has_deficit) and residue(degs(graph)) >= a + c:
                checked["outside class without a saving"] += 1
                if checked["outside class without a saving"] == 1:
                    print("Four-bag limitation (a,b,d, middle, stats):",
                          a, b, d, middle, stats(graph))
    # One non-complete-multipartite middle of each type, plus arbitrary true twins in odd bags.
    for centers in (([0, 4, 2, 0], [6, 5, 3, 0]), ([2, 25, 24, 6, 6],)):
        # The middle of the second chain has residue deficit.
        bases = list(centers)
        bags = [[0]]
        for middle in bases:
            bags += [[2, 1], middle, [6, 5, 3], [0, 0]]
        graph, layers = joined_bags(bags)
        a = bag_independent(bags)
        t = len(bases)
        assert diam(graph) == 4*t and bag_forest(bags) == a + t
        assert interval_bound(graph, layers, 4) <= a - t
    old_module = (triangle_chain(1)[0], 0, 1)
    new_graph, new_layers = joined_bags([[0], [2, 1], [2, 1, 0, 0], [0], [0]])
    new_module = (new_graph, new_layers[0][0], new_layers[-1][0])
    for first, second in ((old_module, new_module), (new_module, old_module)):
        left, start, shared = first
        right, right_start, _ = second
        mapping = {v: len(left) + i for i, v in
                   enumerate(v for v in range(len(right)) if v != right_start)}
        mapping[right_start] = shared
        g = from_edges(len(left) + len(right) - 1,
                       edges(left) + [(mapping[v], mapping[w]) for v, w in edges(right)])
        distance, a, _, f = stats(g)
        depths = dists(g, start)
        layers = [[v for v, depth in enumerate(depths) if depth == i] for i in range(9)]
        assert (distance, f) == (8, a + 2)
        assert interval_bound(g, layers, 5) <= a - 2
    print("Four-layer counts:", dict(checked))


def long_search(graphs, trials):
    rng = Random(6110)
    small = [g for g in graphs if len(g) <= 4]
    for distance, q in ((6, 2), (9, 3), (12, 4), (15, 5), (16, 5)):
        accepted = 0
        fixture = [[0] for _ in range(distance + 1)]
        fixture[distance // 2] = [2, 1, 0]
        fixture[distance // 2 + 1] = [0, 0]
        fixture_graph, _ = joined_bags(fixture)
        assert stats(fixture_graph)[0] == distance
        assert alpha(fixture_graph) == bag_independent(fixture)
        assert forest_num(fixture_graph) == bag_forest(fixture)
        endpoint_layers = [0, distance] if distance < 16 else [0, 1, 15, 16]
        for _ in range(trials):
            bags = rng.choices(small, [10 if len(g) == 1 else 3 if len(g) == 2 else 1
                                      for g in small], k=distance + 1)
            a = bag_independent(bags)
            if all(bag_independent(bags, omit=k) != a for k in endpoint_layers):
                continue
            if bag_forest(bags) != a + q:
                continue
            g, _ = joined_bags(bags)
            assert diam(g) == distance
            accepted += 1
            assert residue(degs(g)) < a, (distance, q, bags)
        print("Arbitrary-bag join (diameter, trials, exact gap and omission):",
              distance, trials, accepted)


def endpoint_witnesses():
    # The first seed was found by planting partial joins. The second is from Round 9.
    seeds = (
        ([126, 797, 963, 483, 739, 921, 669, 1148, 1070, 1142, 2944, 1024], 0, 11),
        (from_edges(11, [(0, 4), (0, 5), (0, 6), (1, 4), (1, 5), (1, 6),
                         (1, 10), (2, 4), (2, 5), (2, 7), (2, 10), (3, 4),
                         (3, 6), (3, 7), (3, 10), (5, 8), (6, 8), (7, 8),
                         (8, 9)]), 4, 9),
    )
    for seed, u, end in seeds:
        pairs = edges(seed)
        for start in range(len(seed), len(seed) + 15, 5):
            l, c, d, r, right = range(start, start + 5)
            pairs.extend([(end, l), (l, c), (l, d), (c, r), (d, r), (r, right)])
            end = right
        g = from_edges(len(seed) + 15, pairs)
        before = stats(g)
        keep = sorted(set(range(len(g))) - {u})
        h = induced(g, keep)
        after = stats(h)
        assert before[0] == 16 and before[3] == before[1] + 4
        assert degs(g)[u] == max(degs(g)) and after[3] == before[3]
        assert after[1] == before[1] - 1 and after[0] in {15, 16}
        assert all(dists(h, i)[keep.index(end)] == 15
                   for i, v in enumerate(keep) if v in neighbors(g, u))
        assert alpha(induced(g, set(keep) - neighbors(g, u))) == after[1]
        dist = dists(g, u)
        penalties = []
        for i in range(4):
            left, right = 4 * i, 4 * i + 4
            opened = {v for v, depth in enumerate(dist) if left < depth < right}
            boundary = {v for v, depth in enumerate(dist) if depth in {left, right}}
            quota = alpha(induced(g, opened | boundary)) - len(boundary)
            penalties.append(alpha(induced(g, opened)) - quota)
        assert penalties == [1, 0, 0, 0]
        for r in (2, 3):
            assert sum(penalties[:r]) <= r - 1
            for v in keep:
                if dist[v] == 4 * r:
                    assert alpha(induced(g, set(keep) - {v})) < after[1]
        assert after[2] < after[1]
        print("Endpoint branch geometry (before, after):", before, after)


def path_masks():
    # Abstract path masks admitted by the packing argument on a 15-edge path.
    # They are necessary constraints, so these examples do not assert realizability.
    for length, omission in ((15, {0}), (16, {0}), (16, {0, 1})):
        positions = set(range(length + 1))
        packs = [set(p) for p in combinations(range(length + 1), 6)
                 if all(b - a >= 3 for a, b in zip(p, p[1:]))]
        masks = []
        for bits in range(1 << (length + 1)):
            if bits & (bits << 1):
                continue
            mask = {i for i in positions if bits >> i & 1}
            if not mask & omission and all(mask & p for p in packs):
                masks.append(mask)
        assert not set.intersection(*masks)
        if length == 16 and omission == {0}:
            # Includes the case of a maximum set using a neighbor of the deleted endpoint.
            assert any(1 in mask and 16 not in mask for mask in masks)
        print("Path masks (length, omissions, masks, individually forced):",
              length, sorted(omission), len(masks), [])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--short", type=int, default=30000)
    parser.add_argument("--long", type=int, default=4000)
    args = parser.parse_args()
    graphs = atlas()
    fixed_short()
    short_search(graphs, args.short)
    four_layers(graphs)
    path_masks()
    endpoint_witnesses()
    long_search(graphs, args.long)
