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
| `Residue` | Residue bounded by the independence number, monotonicity under maximum-degree deletion, the one-unit loss bound for arbitrary vertex deletion, degree-preserving switches, and subadditivity over disjoint unions. Conjecture 61 for induced-four-cycle-free graphs and for diameters 1, 2, 3, 5, 6, and 9. |
| `Depth` | Havel–Hakimi depth bounded below by the depth guaranteed by any geodesic. Conjecture 61 under the feedback vertex set or minimum vertex cover bounds. |
| `DiamFour` | Conjecture 61 at diameter four. |
| `Tight` | At the tight forest bound for a length-`4t` geodesic, every maximum independent set contains each vertex in a distance layer numbered `4i` for `0 ≤ i ≤ t`. |
| `PartialResults` | Conjecture 61 through diameter six and for connected acyclic graphs at arbitrary diameter. |

## Remaining formalization

The written research reports remain in the original workspace. The main
formalization dependencies are the residue comparison for an arbitrary
Havel–Hakimi layoff, residue subadditivity over induced vertex partitions, and
the general minimum-counterexample and switch arguments. The written universal
bound `f ≥ R + floor(diam / 4) + 1` and the written extension through diameter
15 still need to be checked in Lean. Later reports give additional conditional
cases and counterexamples to proposed auxiliary lemmas.
