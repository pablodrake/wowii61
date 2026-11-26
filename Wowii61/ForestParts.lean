module

public import Wowii61.Defs

@[expose] public section

namespace Wowii61

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
/-- A maximum induced forest in a finite graph is attained. -/
theorem exists_largestInducedForestSize (G : SimpleGraph V) :
    ∃ S : Finset V, (G.induce S).IsAcyclic ∧ S.card = largestInducedForestSize G := by
  classical
  unfold largestInducedForestSize
  let sizes : Set ℕ := {n | ∃ S : Finset V, (G.induce S).IsAcyclic ∧ S.card = n}
  change sSup sizes ∈ sizes
  apply Nat.sSup_mem
  · exact ⟨0, ∅, by
      intro x
      exact (Finset.notMem_empty x.val x.property).elim, rfl⟩
  · exact ⟨Fintype.card V, fun _ ⟨T, _, e⟩ => e ▸ Finset.card_le_univ T⟩

private theorem walk_support_in_closed_set {W : Type*} {H : SimpleGraph W} {x y : W}
    (p : H.Walk x y) (P : W → Prop)
    (hclosed : ∀ ⦃a b⦄, H.Adj a b → P a → P b) (hx : P x) :
    ∀ z ∈ p.support, P z := by
  induction p with
  | nil => simpa using hx
  | cons edge tail ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun e => e.symm ▸ hx) (ih (hclosed edge hx) z)

/-- The union of two induced forests with no edges between the vertex sets
also induces a forest. -/
theorem isAcyclic_induce_union_of_anticomplete {A B : Finset V}
    (hA : (G.induce A).IsAcyclic) (hB : (G.induce B).IsAcyclic)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    (G.induce (A ∪ B : Finset V)).IsAcyclic := by
  let U : Set V := (↑(A ∪ B) : Set V)
  intro x p hp
  let incl : G.induce U ↪g G := Embedding.induce U
  let q := p.map incl.toHom
  have hq : q.IsCycle := hp.map incl.injective
  have closed (S T : Finset V) (hcover : ∀ x : U, x.val ∈ S ∨ x.val ∈ T)
      (hzero : ∀ a ∈ S, ∀ b ∈ T, ¬G.Adj a b) (hx : x.val ∈ S)
      (hS : (G.induce S).IsAcyclic) : False := by
    have hs : ∀ y ∈ p.support, y.val ∈ S :=
      walk_support_in_closed_set p (fun z => z.val ∈ S)
        (fun {a b} ha hm => by
          rcases hcover b with h | h
          · exact h
          · exact (hzero _ hm _ h ha).elim) hx
    have hqs : ∀ y ∈ q.support, y ∈ (S : Set V) := by
      intro y hy
      change y ∈ (p.map (Embedding.induce U).toHom).support at hy
      rw [Walk.support_map] at hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact hs z hz
    exact hS (q.induce (S : Set V) hqs) (Walk.IsCycle.of_map
      (f := (Embedding.induce (G := G) (S : Set V)).toHom)
      (by
        rw [Walk.map_induce]
        exact hq))
  have huv (y : U) : y.val ∈ A ∨ y.val ∈ B := Finset.mem_union.mp y.property
  rcases huv x with ha | hb
  · exact closed A B huv hcross ha hA
  · exact closed B A (fun y => (huv y).symm)
      (fun _ hb _ ha e => hcross _ ha _ hb e.symm) hb hB

omit [Fintype V] in
private theorem lift_induced_forest (A : Finset V) {F : Finset A}
    (hf : ((G.induce A).induce F).IsAcyclic) :
    (G.induce (F.image Subtype.val)).IsAcyclic := by
  classical
  let U := F.image Subtype.val
  have hx (x : U) : ∃ a ∈ F, a.val = x.val := Finset.mem_image.mp x.property
  let e : G.induce U →g (G.induce A).induce F :=
    { toFun := fun x => ⟨Classical.choose (hx x), (Classical.choose_spec (hx x)).1⟩
      map_rel' := fun {x y} h => by
        change G.Adj (Classical.choose (hx x)).val (Classical.choose (hx y)).val
        rw [(Classical.choose_spec (hx x)).2, (Classical.choose_spec (hx y)).2]
        exact h }
  apply hf.comap e
  intro x y h
  apply Subtype.ext
  exact (Classical.choose_spec (hx x)).2.symm.trans
    ((congrArg (fun z : F => z.val.val) h).trans (Classical.choose_spec (hx y)).2)

/-- Maximum induced forests in disjoint anticomplete sets combine inside the
ambient graph. -/
theorem largestInducedForestSize_add_le_of_anticomplete {A B : Finset V}
    (hdisj : Disjoint A B) (hcross : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b) :
    largestInducedForestSize (G.induce A) + largestInducedForestSize (G.induce B) ≤
      largestInducedForestSize G := by
  classical
  obtain ⟨S, hs, hS⟩ := exists_largestInducedForestSize (G.induce A)
  obtain ⟨T, ht, hT⟩ := exists_largestInducedForestSize (G.induce B)
  let S' : Finset V := S.image Subtype.val
  let T' : Finset V := T.image Subtype.val
  have hsubS : S' ⊆ A := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
    exact a.property
  have hsubT : T' ⊆ B := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact b.property
  have hforest : (G.induce (S' ∪ T' : Finset V)).IsAcyclic :=
    isAcyclic_induce_union_of_anticomplete (lift_induced_forest A hs) (lift_induced_forest B ht)
      (fun a ha b hb => hcross a (hsubS ha) b (hsubT hb))
  have hcard : (S' ∪ T').card =
      largestInducedForestSize (G.induce A) + largestInducedForestSize (G.induce B) := by
    rw [Finset.card_union_of_disjoint (hdisj.mono hsubS hsubT)]
    simp only [S', T', Finset.card_image_of_injective _ Subtype.val_injective, hS, hT]
  rw [← hcard]
  unfold largestInducedForestSize
  let sizes : Set ℕ := {n | ∃ S : Finset V, (G.induce S).IsAcyclic ∧ S.card = n}
  change (S' ∪ T').card ≤ sSup sizes
  apply le_csSup _ (show (S' ∪ T').card ∈ sizes from ⟨S' ∪ T', hforest, rfl⟩)
  exact ⟨Fintype.card V, fun _ ⟨F, _, e⟩ => e ▸ Finset.card_le_univ F⟩

/-- Deleting a vertex reduces the maximum induced forest order by at most one. -/
theorem largestInducedForestSize_le_delete_add_one (v : V) :
    largestInducedForestSize G ≤ largestInducedForestSize (G.induce ({v}ᶜ : Set V)) + 1 := by
  classical
  obtain ⟨F, hF, hcard⟩ := exists_largestInducedForestSize G
  let H := G.induce ({v}ᶜ : Set V)
  let T : Finset ({v}ᶜ : Set V) := (F.erase v).subtype (fun x => x ∈ ({v}ᶜ : Set V))
  have hT (x : T) : x.val.val ∈ F := by
    have hx : x.val.val ∈ F.erase v := by
      simpa only [T, Finset.mem_subtype] using x.property
    exact Finset.mem_of_mem_erase hx
  let e : H.induce T →g G.induce F :=
    { toFun := fun x => ⟨x.val.val, hT x⟩
      map_rel' := fun h => h }
  have acyclic := hF.comap e (by
    intro x y h
    have hv : x.val.val = y.val.val := congrArg (fun z : F => z.val) h
    exact Subtype.ext (Subtype.ext hv))
  have hsize : T.card = (F.erase v).card := by
    rw [Finset.card_subtype]
    exact congrArg Finset.card (Finset.filter_true_of_mem fun x hx =>
      (Finset.mem_erase.mp hx).1)
  have hle : T.card ≤ largestInducedForestSize H := by
    unfold largestInducedForestSize
    exact le_csSup
      ⟨Fintype.card ({v}ᶜ : Set V), fun _ ⟨S, _, he⟩ => he ▸ Finset.card_le_univ S⟩
      ⟨T, acyclic, rfl⟩
  change largestInducedForestSize G ≤ largestInducedForestSize H + 1
  rw [← hcard]
  rw [hsize] at hle
  have hcardErase : F.card - 1 ≤ (F.erase v).card := Finset.pred_card_le_card_erase
  omega

end Wowii61

end
