module

public import Wowii61.Depth
public import Wowii61.DiamFour

@[expose] public section

namespace Wowii61

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- Conjecture 61 for all diameters at most six. -/
theorem conjecture61_of_diam_le_six [Nontrivial V] [DecidableRel G.Adj]
    (hG : G.Connected) (hd : G.diam ≤ 6) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  by_cases h4 : G.diam = 4
  · exact conjecture61_of_diam_four hG h4
  by_cases h0 : G.diam = 0
  · apply real_bound
    have h := forest_ge_indep_add_ceil_diam_div_four hG
    have hr := residue_le_indepNum G
    omega
  apply conjecture61_of_diam_mem hG
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Conjecture 61 for connected forests, with no diameter bound. -/
theorem conjecture61_of_acyclic [Nontrivial V] [DecidableRel G.Adj]
    (hG : G.Connected) (hf : G.IsAcyclic) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  classical
  apply conjecture61_of_fvs_le_diam_div_three hG
  have hacyclic : (G.induce (Finset.univ : Finset V)).IsAcyclic := by
    let e : G.induce (Finset.univ : Finset V) →g G := ⟨Subtype.val, fun h => h⟩
    apply hf.comap e
    exact Subtype.val_injective
  have hcard : Fintype.card V ≤ largestInducedForestSize G := by
    unfold largestInducedForestSize
    exact le_csSup ⟨Fintype.card V, fun _ ⟨T, _, ht⟩ => ht ▸ Finset.card_le_univ T⟩
      ⟨Finset.univ, hacyclic, Finset.card_univ⟩
  omega

end Wowii61

end
