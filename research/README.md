# WOWII 61 research handoff

Palomar registered two full proofs on 26 November 2026. See the [current
status and proof links](../README.md#full-proofs). The cases and plans below
describe the state of this research project before those proofs appeared.

For every finite connected simple graph on at least two vertices, the target
is `R + ⌈d / 3⌉ ≤ f`, where `R` is the Havel–Hakimi residue, `d` is the diameter,
and `f` is the largest order of an induced forest. Write `α` for the
independence number. [Upstream Lean statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture61/)

## What you can build

The [Lean library](../README.md) proves the conjecture at diameters 1–6 and 9
and for several classes at arbitrary diameter. It also proves residue
subadditivity over arbitrary induced vertex partitions. The build and axiom
audit commands are in the main README.

The research notes below contain written arguments, reductions, and finite
checks. Review the proofs before treating their claims as established results.
The finite checks cover the instances described in the notes.

## Where to read

| Result or question | Starting point |
| --- | --- |
| Universal bound `f ≥ R + ⌊d / 4⌋ + 1` | [Core report, §4](codex_report.md#4-proof-of-the-general-bound) |
| Diameter 7 and the initial reduction for diameter 10 | [Diameter 7 report](codex_final.md) |
| Diameters 10–12 and the two possible profiles at diameter 16 | [Round 3](codex_round3.md) |
| Regular and bounded-degree graph classes | [Round 4, §4](codex_round4.md#4-direct-bounds-for-regular-and-2-connected-bounded-degree-graphs) |
| Diameter 13, extension through 15, and the distant forced pair lemma | [Round 5](codex_round5.md) |
| Diameter 16 with a matching into a maximum independent set | [Round 6](codex_round6.md) |
| Endpoint deletion, shorter separator arms, and examples invalidating stronger statements | [Round 7](codex_round7.md) and [Round 8](codex_round8.md) |
| Remaining diameter-16 branches and results on the diameter-three forced-endpoint question | [Round 9](codex_round9.md) and [Round 10](codex_round10.md) |

## Where the earlier approach stopped

At diameter 16, the written bounds force any counterexample to have
`f − R = 5`. The remaining profiles are `R = α, f = α + 5` and
`R = α − 1, f = α + 4`. In the latter profile, a maximum-degree endpoint
and the separator splits `(1,15)`, `(4,12)`, and `(13,3)` remain in general.
The unrestricted diameter-three forced-endpoint assertion would address the
two shorter-arm splits in that profile. See [Round 8](codex_round8.md) for the
precise assertion and [Round 10](codex_round10.md) for the subcubic case.

The universal quarter-diameter bound would give diameters 8 and 12 in Lean.
Formalizing the distant forced pair lemma from Round 5 would give a short proof
using the forced-layer theorem already in `Wowii61.Tight`. The written proofs
for diameters 7, 10, 11, and 13–15 have yet to be formalized in this library.
The full proofs use different arguments that apply at unbounded diameter.

## Reproducing the later computational checks

The Round 8–10 reports give the experiment commands and parameters. From
this directory, install NetworkX in a Python 3.10 environment and run the
corresponding `round*_checks.py` script. The [exact graph routines](claude/inv.py)
are included alongside the search scripts.
