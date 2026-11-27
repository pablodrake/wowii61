# WOWII Conjecture 61 in Lean

Written on the Wall II Conjecture 61 asks whether every finite connected simple
graph with at least two vertices satisfies
`R(G) + ceil(diam(G) / 3) ≤ f(G)`, where `R` is the Havel–Hakimi residue and
`f` is the maximum order of an induced forest.

[Formal Conjectures statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture61/)

## Full proofs

On 26 November 2026, Palomar registered two Lean proofs of the full
conjecture. Both use an induced matching along a diametral geodesic. The
proofs obtain the needed Havel–Hakimi residue bound in different ways.

- `josh-hurst` uses a bound by the larger independence number obtained
  after deleting either side of the induced matching. [Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000035&version=1) · [Formal Conjectures PR](https://github.com/google-deepmind/formal-conjectures/pull/8304)
- `Sann2810` re-pairs the marked matching in maximum-degree deletion order
  to bound the residue. [Written proof](https://github.com/Sann2810/wowii61-lean/blob/594ca9419e2b4293c2ce54ca7093e12550666527/PROOF.md) · [Palomar record](https://palomar-registry.org/entry?id=PALOMAR-2026-11-26-000036&version=1) · [Formal Conjectures PR](https://github.com/google-deepmind/formal-conjectures/pull/8310)

This repository collects a separate development of partial results and
supporting lemmas. The research notes record the state of that development
before the full proofs appeared.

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

## Research notes and contributions

The [research handoff](research/README.md) maps the written proofs, supporting
scripts and open cases. The arbitrary layoff comparison and induced
vertex-partition inequality are checked in Lean. The layoff comparison
formalizes the one-step form of
[Hiller's Corollary 3.1](https://arxiv.org/abs/2206.05820).

If you want to contribute here, the [research handoff](research/README.md)
indexes the residue lemmas, computational examples, and the earlier proof
routes. Proof reviews, corrections, and generalizations are welcome through
[GitHub issues](https://github.com/pablodrake/wowii61/issues).
