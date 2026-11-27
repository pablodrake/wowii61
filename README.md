# WOWII Conjecture 61 in Lean

Written on the Wall II Conjecture 61 asks whether every finite connected simple
graph with at least two vertices satisfies
`R(G) + ceil(diam(G) / 3) ≤ f(G)`, where `R` is the Havel–Hakimi residue and
`f` is the maximum order of an induced forest.

[Formal Conjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture61/)

## Build

Install [Elan](https://github.com/leanprover/elan). The checked-in
`lean-toolchain` and `lake-manifest.json` pin Lean and Mathlib.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

Import `Wowii61` for the complete library. The audit checks each public project theorem against the standard Lean axiom allowlist.

## Formalized results

| Module | Results |
| --- | --- |
| `Packing` | Independent-set packing at arbitrary diameter and the stronger packing bound for graphs without an induced four-cycle. |
| `Residue` | Residue bounded by the independence number, monotonicity under maximum-degree deletion, the one-unit loss bound for arbitrary vertex deletion, degree-preserving switches, the arbitrary-layoff comparison, subadditivity over arbitrary induced vertex partitions, and the leaf-support lemma. Conjecture 61 for induced-four-cycle-free graphs and for diameters 1, 2, 3, 5, 6, and 9. |
| `Depth` | Havel–Hakimi depth bounded below by the depth guaranteed by any geodesic. Conjecture 61 under the feedback vertex set or minimum vertex cover bounds. |
| `DiamFour` | Conjecture 61 at diameter four. |
| `Tight` | At the tight forest bound for a length-`4t` geodesic, every maximum independent set contains each vertex in a distance layer numbered `4i` for `0 ≤ i ≤ t`. |
| `ForestParts` | Attainment of the forest number, combination across anticomplete vertex sets, and the one-unit loss bound under vertex deletion. |
| `PartialResults` | Conjecture 61 through diameter six and for connected acyclic graphs at arbitrary diameter. |

## Remaining formalization

The [research handoff](research/README.md) maps the written proofs, supporting
scripts and open cases. The arbitrary layoff comparison and induced
vertex-partition inequality are checked in Lean. The layoff comparison
formalizes the one-step form of
[Hiller's Corollary 3.1](https://arxiv.org/abs/2206.05820).

The universal bound `f ≥ R + floor(diam / 4) + 1` and the written extension
through diameter 15 still need formal proofs. Their next dependencies are the
forest and independence bounds over connected components and the general
switch arguments. Later reports give conditional cases and counterexamples to
proposed auxiliary lemmas.
