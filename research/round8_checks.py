"""Exact checks and seeded searches for codex_round8.md."""
import argparse
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parent / "claude"))
from inv import alpha, degs, delete, diam, dists, forest_num, from_edges, residue


def edges(g):
    return [(u, v) for u, v in combinations(range(len(g)), 2) if g[u] >> v & 1]


def induced(g, vertices):
    vertices = sorted(vertices)
    return from_edges(len(vertices), ((i, j) for i, j in combinations(range(len(vertices)), 2)
                                      if g[vertices[i]] >> vertices[j] & 1))


def stats(g):
    return diam(g), alpha(g), residue(degs(g)), forest_num(g)


def hall_closure(g, independent):
    cover = sorted(set(range(len(g))) - independent)
    mate = {}

    def augment(x, seen):
        for y in sorted(independent):
            if g[x] >> y & 1 and y not in seen:
                seen.add(y)
                if y not in mate or augment(mate[y], seen):
                    mate[y] = x
                    return True
        return False

    for x in cover:
        augment(x, set())
    x_mate = {x: y for y, x in mate.items()}
    x_seen = set(cover) - x_mate.keys()
    y_seen = set()
    pending = list(x_seen)
    while pending:
        x = pending.pop()
        for y in sorted(independent):
            if y == x_mate.get(x) or y in y_seen or not (g[x] >> y & 1):
                continue
            y_seen.add(y)
            z = mate[y]
            if z not in x_seen:
                x_seen.add(z)
                pending.append(z)
    return x_seen, y_seen


def triangle_chain(t):
    # Start with anchors, centers and the two common neighbors in every strip.
    anchors = set(range(t + 1))
    independent = set(anchors)
    hall_x, hall_y = set(), set()
    parts = []
    edge_list = []
    for i in range(t):
        x, c, d, y, z, w = range(t + 1 + 6 * i, t + 7 + 6 * i)
        independent.update((c, d))
        hall_x.update((z, w))
        hall_y.add(c)
        parts.append({i, x, c, d, y, z, w})
        edge_list.extend([(i, x), (x, c), (x, d), (y, c), (y, d), (y, i + 1),
                          (x, z), (x, w), (y, z), (y, w), (c, z), (c, w), (z, w)])
    return from_edges(7 * t + 1, edge_list), independent, hall_x, hall_y, parts


def check_triangle_chains():
    for t in range(1, 6):
        g, independent, xs, ys, parts = triangle_chain(t)
        assert len(independent) == 3 * t + 1
        assert hall_closure(g, independent) == (xs, ys)
        d = induced(g, xs | ys)
        assert sorted(degs(d)) == [2] * (3 * t)
        assert residue(degs(d)) == len(ys)
        assert all(stats(induced(g, part))[1:] == (3, 2, 4) for part in parts)
        assert diam(g) == 4 * t and residue(degs(g)) <= 2 * t + 1
        if t <= 3:
            assert alpha(g) == 3 * t + 1 and forest_num(g) == 4 * t + 1
        print("Triangle closures (t, R(G), R(D)):", t, residue(degs(g)), residue(degs(d)))


def check_portal_chain():
    for k in (2, 8, 20, 48):
        m = k + 2
        degrees = [m] * 2 + [m + 1] * (k - 2) + [m - 1] * ((m - 1) * k)
        assert sum(Fraction(1, d + 1) for d in degrees) > k - 1
        assert residue(degrees) == k
    print("Connected portal-clique Hall closures with deficit zero checked through 48 cliques.")


def allocation_graph():
    anchor = set(range(7))
    groups = list(combinations(range(7), 4))
    layers = [[] for _ in range(9)]
    layers[4] = sorted(anchor)
    next_vertex = 7
    edge_list = []
    for order in ((0, 1, 2, 3), (8, 7, 6, 5)):
        end, far, c, d = range(next_vertex, next_vertex + 4)
        next_vertex += 4
        layers[order[0]] = [end]
        layers[order[1]] = [far]
        layers[order[2]] = [c, d]
        edge_list.extend([(end, far), (far, c), (far, d)])
        for support in groups:
            group = list(range(next_vertex, next_vertex + 3))
            next_vertex += 3
            edge_list.extend(product(group, layers[order[3]]))
            edge_list.extend(product(group, (*support, c, d)))
            layers[order[3]].extend(group)
    return from_edges(next_vertex, edge_list), layers


def check_allocation():
    g, layers = allocation_graph()
    assert len(g) == 225
    assert dists(g, layers[0][0]) == [i for v in range(len(g))
                                     for i, layer in enumerate(layers) if v in layer]
    assert diam(g) == 8
    anchor = layers[4]
    groups = list(combinations(anchor, 4))
    # The independent-set quota in either side holds iff its anchor set hits
    # every group: a miss admits the outer endpoint, the group and all assigned anchors.
    for size in range(8):
        for left in combinations(anchor, size):
            right = set(anchor) - set(left)
            assert any(not (set(left) & set(s)) for s in groups) or any(
                not (right & set(s)) for s in groups)

    # For fixed selected anchors the sides are isomorphic. A forest in either
    # near bag uses at most two groups, because three groups give a triangle.
    for size in range(8):
        selected = set(anchor[:size])
        assert residue(degs(induced(g, set(sum(layers[:4], [])) | selected))) == 3
        maximum = 0
        for ids in [(), *combinations(range(len(groups)), 1),
                    *combinations(range(len(groups)), 2)]:
            for counts in product(range(1, 4), repeat=len(ids)):
                near = [v for i, count in zip(ids, counts) for v in layers[3][3*i:3*i+count]]
                for mask in range(16):
                    inner = layers[0] + layers[1] + layers[2]
                    keep = selected | set(near) | {v for i, v in enumerate(inner) if mask >> i & 1}
                    h = induced(g, keep)
                    # An undirected graph is a forest iff each component has
                    # one fewer edge than vertices.
                    remaining = set(range(len(h)))
                    components = 0
                    while remaining:
                        source = next(iter(remaining))
                        remaining.difference_update(v for v, dist in enumerate(dists(h, source))
                                                    if dist >= 0)
                        components += 1
                    if sum(degs(h)) == 2 * (len(h) - components):
                        maximum = max(maximum, len(keep) - size)
        assert size + 2 * maximum <= 15
        print("Boundary allocation (selected anchors, one-side forest maximum):", size, maximum)


def complete_layers(widths):
    layers = []
    offset = 0
    for width in widths:
        layers.append(list(range(offset, offset + width)))
        offset += width
    edge_list = [e for left, right in zip(layers, layers[1:]) for e in product(left, right)]
    return layers, edge_list


def check_single_anchor():
    layers, edge_list = complete_layers((1, 1, 2, 25, 21, 25, 2, 1, 1))
    for layer in (layers[3], layers[5]):
        for start in range(0, 25, 5):
            edge_list.extend(combinations(layer[start:start + 5], 2))
    g = from_edges(79, edge_list)
    assert diam(g) == 8
    for side in (layers[:4], layers[5:]):
        for q in layers[4]:
            b = induced(g, set(sum(side, [])) | {q})
            assert residue(degs(b)) == 6
    print("Single retained anchor (left part residue):",
          residue(degs(induced(g, set(sum(layers[:4], [])) | {layers[4][0]}))))


def check_connected_example():
    layers, edge_list = complete_layers((1, 1, 2, 3, 1, 3, 2, 1, 1))
    edge_list.append(tuple(layers[3][:2]))
    edge_list.extend(combinations(layers[5], 2))
    g = from_edges(15, edge_list)
    xs, ys = hall_closure(g, set(sum(layers[::2], [])))
    assert xs == set(layers[3] + layers[5])
    assert ys == set(sum(layers[2:7:2], []))
    assert stats(g) == (8, 7, 4, 9)
    assert stats(induced(g, xs | ys)) == (4, 5, 3, 7)


def graph_atlas_checks():
    from networkx import graph_atlas_g

    short = Counter()
    hall = Counter()
    for graph in graph_atlas_g():
        n = len(graph)
        if n < 2:
            continue
        g = from_edges(n, graph.edges)
        diameter = diam(g)
        if diameter < 0:
            continue
        a, r = alpha(g), residue(degs(g))
        if 2 * a < n:
            for choice in combinations(range(n), a):
                mask = sum(1 << v for v in choice)
                if any(g[y] & mask for y in choice):
                    continue
                xs, ys = hall_closure(g, set(choice))
                if len(xs) + len(ys) == n:
                    hall[n, a - r] += 1
                    break
        if r != a or forest_num(g) != a + 1:
            continue
        if not any(g[u] & g[v] for u, v in edges(g)):
            assert max(degs(g)) == n - 1 or (n == 4 and sorted(degs(g)) == [2] * 4)
        if diameter != 3:
            continue
        short[n, "graphs"] += 1
        for x in range(n):
            if max(dists(g, x)) == 3:
                short[n, "pointings"] += 1
                assert alpha(delete(g, x)) == a - 1
    print("Atlas Hall counts (order, deficit):", dict(sorted(hall.items())))
    print("Atlas short-arm counts:", dict(sorted(short.items())))


def connected_layered_checks():
    # Two tight four-windows sharing anchor 4. Each near bag has at most
    # five vertices, all joined to its own two middle vertices.
    arms = []
    for n in range(1, 6):
        near = list(range(5, 5 + n))
        possible = list(combinations(near, 2))
        for mask in range(1 << len(possible)):
            base = [(0, 1), (1, 2), (1, 3), *product((2, 3), near)]
            base.extend(e for j, e in enumerate(possible) if mask >> j & 1)
            for width in range(1, n + 1):
                g = from_edges(5 + n, [*base, *((4, v) for v in near[:width])])
                if alpha(g) == 4 and forest_num(g) == 5:
                    arms.append((g, width, forest_num(delete(g, 4))))
    counts = Counter()
    for left, _, f_left in arms:
        for right, width, f_right in arms:
            if width != len(right) - 5 or min(f_left, f_right) != 4:
                continue
            offsets = [4 if i == 4 else len(left) + i - (i > 4) for i in range(len(right))]
            g = from_edges(len(left) + len(right) - 1,
                           edges(left) + [(offsets[u], offsets[v]) for u, v in edges(right)])
            independent = {0, 2, 3, 4, offsets[0], offsets[2], offsets[3]}
            xs, ys = hall_closure(g, independent)
            if not any(v < len(left) for v in xs) or not any(v >= len(left) for v in xs):
                continue
            d = induced(g, xs | ys)
            if diam(d) < 0:
                continue
            assert diam(g) == 8
            counts[len(ys) - residue(degs(d))] += 1
    assert counts and min(counts) == 2
    print("Connected layered Hall closures (arm templates, deficits):",
          len(arms), dict(sorted(counts.items())))


def random_layered():
    rng = Random(21608)
    pool = {}
    for _ in range(100000):
        layers = [0, 1, 2, 2, 3, 4]
        independent = {0, 2, 3, 5}
        edge_list = {(0, 1), (1, 2), (1, 3), (2, 4), (3, 4), (4, 5)}
        for v in range(6, rng.randint(6, 12)):
            layer = rng.randrange(1, 4)
            layers.append(layer)
            if layer in (2, 3) and rng.random() < .45:
                independent.add(v)
        probability = rng.uniform(.35, 1)
        for u, v in combinations(range(len(layers)), 2):
            if v < 6 or abs(layers[u] - layers[v]) > 1 or u in independent and v in independent:
                continue
            if u == 0 or rng.random() < probability:
                edge_list.add((u, v))
        g = from_edges(len(layers), edge_list)
        if tuple(g) in pool:
            continue
        mask = sum(1 << v for v in independent)
        if any((g[u] & g[v] & mask).bit_count() < (1 if g[u] >> v & 1 else 2)
               for u, v in combinations(set(range(len(g))) - independent, 2)):
            continue
        if dists(g, 0) == layers and diam(g) == 4 and forest_num(g) == len(independent) + 1:
            pool[tuple(g)] = independent, forest_num(delete(g, 5)) == len(independent)
    arms = [(g, independent, extends) for g, (independent, extends) in pool.items()]
    counts = Counter()
    for _ in range(150000):
        left, i_left, extends_left = rng.choice(arms)
        right, i_right, extends_right = rng.choice(arms)
        if not (extends_left or extends_right):
            continue
        offsets = [5 if i == 5 else len(left) + i - (i > 5) for i in range(len(right))]
        g = from_edges(len(left) + len(right) - 1,
                       edges(left) + [(offsets[u], offsets[v]) for u, v in edges(right)])
        independent = i_left | {offsets[v] for v in i_right}
        xs, ys = hall_closure(g, independent)
        if not any(v < len(left) for v in xs) or not any(v >= len(left) for v in xs):
            continue
        d = induced(g, xs | ys)
        if diam(d) >= 0:
            counts[len(ys) - residue(degs(d))] += 1
    print("Random layered Hall closures (arm templates, deficits):",
          len(arms), dict(sorted(counts.items())))


def pointed_exhaustive(max_order):
    # x,q,c1,c2,y are root, opposite endpoint, common I-neighbors,
    # and the neighbor of q. All extra layer-3 vertices belong to I.
    required = {(0, 2), (0, 3), (2, 4), (3, 4), (1, 4)}
    labels = [(1, False), (1, True), (2, False), (2, True), (3, True)]
    for n in range(5, max_order + 1):
        tally = Counter()
        for extra in combinations_with_replacement(labels, n - 5):
            layers = [0, 3, 1, 1, 2] + [layer for layer, _ in extra]
            independent = {1, 2, 3} | {i for i, (_, inside) in enumerate(extra, 5) if inside}
            independent_mask = sum(1 << v for v in independent)
            cover = sorted(set(range(n)) - independent)
            mandatory = required | {(0, v) for v in range(5, n) if layers[v] == 1}
            cross = [(u, v) for u, v in combinations(range(n), 2)
                     if v >= 5 and (u, v) not in mandatory and abs(layers[u] - layers[v]) <= 1
                     and (u in independent) != (v in independent)]
            c_pairs = list(combinations(cover, 2))
            for mask in range(1 << len(cross)):
                g = from_edges(n, mandatory | {e for i, e in enumerate(cross) if mask >> i & 1})
                optional = []
                valid = True
                for u, v in c_pairs:
                    common = (g[u] & g[v] & independent_mask).bit_count()
                    fixed = bool(g[u] >> v & 1)
                    possible = v >= 5 and abs(layers[u] - layers[v]) <= 1
                    if common == 0 or (common == 1 and not (fixed or possible)):
                        valid = False
                        break
                    if common == 1:
                        g[u] |= 1 << v
                        g[v] |= 1 << u
                    elif not fixed and possible:
                        optional.append((u, v))
                if not valid:
                    continue
                for mask in range(1 << len(optional)):
                    h = g.copy()
                    for i, (u, v) in enumerate(optional):
                        if mask >> i & 1:
                            h[u] |= 1 << v
                            h[v] |= 1 << u
                    tally["pair condition"] += 1
                    a = len(independent)
                    if residue(degs(h)) != a or dists(h, 0) != layers or diam(h) != 3:
                        continue
                    if alpha(h) != a:
                        continue
                    gap = forest_num(h) - a
                    tally["forest gap", gap] += 1
                    assert gap != 1, (n, edges(h), independent)
        print("Exhaustive pointed H", n, dict(tally), flush=True)


def random_short(trials):
    rng = Random(6108)
    counts = Counter()
    for _ in range(trials):
        n = rng.randrange(5, 19)
        layers = [0, 3, 1, 2] + [rng.choices([1, 2, 3], [4, 4, 1])[0] for _ in range(n - 4)]
        independent = {1, 2} | {v for v in range(4, n)
                                if layers[v] == 3 or rng.random() < .46}
        if any(layers[v] == 1 for v in independent) and rng.random() < .5:
            independent = {v for v in independent if layers[v] != 1} | {2}
        p = rng.uniform(.35, .98)
        g = from_edges(n, ((u, v) for u, v in combinations(range(n), 2)
                           if abs(layers[u] - layers[v]) <= 1
                           and not (u in independent and v in independent)
                           and (u == 0 or rng.random() < p)))
        a = len(independent)
        if residue(degs(g)) != a:
            continue
        mask = sum(1 << v for v in independent)
        if any((g[u] & g[v] & mask).bit_count() < (1 if g[u] >> v & 1 else 2)
               for u, v in combinations(set(range(n)) - independent, 2)):
            continue
        if dists(g, 0) == layers and diam(g) == 3 and alpha(g) == a:
            gap = forest_num(g) - a
            counts[gap] += 1
            assert gap != 1, (n, edges(g), independent)
    print("Random planted H (forest gap, count):", dict(counts))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--pointed-order", type=int, default=8)
    parser.add_argument("--random", type=int, default=0)
    parser.add_argument("--layered-random", action="store_true")
    args = parser.parse_args()
    check_triangle_chains()
    check_portal_chain()
    check_allocation()
    check_single_anchor()
    check_connected_example()
    graph_atlas_checks()
    connected_layered_checks()
    pointed_exhaustive(args.pointed_order)
    if args.random:
        random_short(args.random)
    if args.layered_random:
        random_layered()
