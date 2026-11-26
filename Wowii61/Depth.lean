module

public import Wowii61.Residue

@[expose] public section

namespace Wowii61

open SimpleGraph

universe u

variable {α : Type u} {G : SimpleGraph α}

/-- Deleting one vertex lowers the residue by at most one. -/
theorem residue_delete_ge_sub_one [Fintype α] [DecidableEq α] [DecidableRel G.Adj] (v : α) :
    residue G - 1 ≤ residue (G.induce ({v}ᶜ : Set α)) :=
  Nat.sub_le_of_le_add (residue_delete_le_add_one G v)

theorem shortestWalk_dist {x y : α} (p : G.Walk x y) (hp : p.length = G.dist x y)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  have upper : ∀ (a k : ℕ), a + k ≤ p.length → G.dist (p.getVert a) (p.getVert (a + k)) ≤ k := by
    intro a k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hadj : G.Adj (p.getVert (a + k)) (p.getVert (a + k + 1)) :=
        p.adj_getVert_succ (by omega)
      have htri := hadj.reachable.dist_triangle_right (p.getVert a)
      rw [dist_eq_one_iff_adj.mpr hadj] at htri
      have := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  have hi := upper 0 i (by omega)
  have hmid := upper i (j - i) (by omega)
  have hj' := upper j (p.length - j) (by omega)
  simp only [Nat.zero_add, Walk.getVert_zero] at hi
  rw [Nat.add_sub_of_le hij] at hmid
  rw [Nat.add_sub_of_le hj, Walk.getVert_length] at hj'
  have h₁ := (p.drop i).reachable.dist_triangle_right x
  have h₂ := (p.drop j).reachable.dist_triangle_right (p.getVert i)
  omega

private noncomputable def shortestPathEmbedding {x y : α} (p : G.Walk x y)
    (hp : p.length = G.dist x y) : pathGraph (p.length+1) ↪g G where
  toFun i := p.getVert i
  inj' := by
    intro i j h
    dsimp only at h
    apply Fin.ext
    rcases le_total i.val j.val with hle | hle
    · have := shortestWalk_dist p hp _ _ hle (by have := j.isLt; omega)
      rw [h, dist_self] at this
      omega
    · have := shortestWalk_dist p hp _ _ hle (by have := i.isLt; omega)
      rw [h, dist_self] at this
      omega
  map_rel_iff' := by
    intro i j
    change G.Adj (p.getVert i) (p.getVert j) ↔ (pathGraph (p.length+1)).Adj i j
    rw [← dist_eq_one_iff_adj, pathGraph_adj]
    rcases le_total i.val j.val with h | h
    · rw [shortestWalk_dist p hp _ _ h (by have := j.isLt; omega)]
      omega
    · rw [dist_comm, shortestWalk_dist p hp _ _ h (by have := i.isLt; omega)]
      omega

private noncomputable def embeddingImageIso {β : Type*} [Fintype β]
    {H : SimpleGraph β} [DecidableEq α] (e : H ↪g G) :
    H ≃g G.induce (↑(Finset.univ.image e) : Set α) where
  toFun x := ⟨e x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  invFun y := Classical.choose (Finset.mem_image.mp y.property)
  left_inv x := e.injective (Classical.choose_spec
    (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))).2
  right_inv y := Subtype.ext (Classical.choose_spec (Finset.mem_image.mp y.property)).2
  map_rel_iff' := e.map_rel_iff

/-- A geodesic forces at least `⌊(2d + 1)/3⌋` positive Havel–Hakimi steps. -/
theorem residue_add_geodesic_depth_le_card [Fintype α] [DecidableEq α]
    [DecidableRel G.Adj] {x y : α} (p : G.Walk x y) (hp : p.length = G.dist x y) :
    residue G + (2 * p.length + 1) / 3 ≤ Fintype.card α := by
  classical
  by_cases h0 : p.length = 0
  · have h := residue_le_induce_add G (∅ : Finset α)
    simpa [h0, residue, residueAux] using h
  let e := shortestPathEmbedding p hp
  let S := Finset.univ.image e
  have hc : S.card = p.length + 1 := by
    simp [S, Finset.card_image_of_injective _ e.injective]
  have hsub := residue_le_induce_add G S
  rw [← residue_iso (embeddingImageIso e), hc] at hsub
  obtain ⟨a, ha⟩ : ∃ a, p.length = a + 1 := ⟨p.length - 1, by omega⟩
  have hpath : residue (pathGraph (a + 1 + 1)) + (2 * a + 3) / 3 ≤ a + 2 :=
    residue_path_add_depth_le a
  have hcard : a + 2 ≤ Fintype.card α := by
    have := hc ▸ Finset.card_le_univ S
    omega
  change residue G ≤ residue (pathGraph (p.length + 1)) +
    (Fintype.card α - (p.length + 1)) at hsub
  rw [ha] at hsub ⊢
  omega

/-- The geodesic depth bound in terms of the diameter. -/
theorem residue_add_diam_depth_le_card [Fintype α] [DecidableEq α]
    [DecidableRel G.Adj] (hG : G.Connected) :
    residue G + (2 * G.diam + 1) / 3 ≤ Fintype.card α := by
  haveI := hG.nonempty
  obtain ⟨x, y, hxy⟩ := G.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x y
  simpa only [hp, hxy] using residue_add_geodesic_depth_le_card p hp

private theorem largestInducedForestSize_le_card [Fintype α] [DecidableEq α] :
    largestInducedForestSize G ≤ Fintype.card α := by
  classical
  unfold largestInducedForestSize
  apply csSup_le
  · exact ⟨0, ∅, by
      intro x
      exact (Finset.notMem_empty x.val x.property).elim, rfl⟩
  rintro n ⟨S, _, rfl⟩
  exact Finset.card_le_univ S

/-- Conjecture 61 when the minimum feedback vertex set has size at most one
third of the diameter, rounded down. -/
theorem conjecture61_of_fvs_le_diam_div_three [Fintype α] [DecidableEq α] [Nontrivial α]
    [DecidableRel G.Adj] (hG : G.Connected)
    (hf : Fintype.card α - largestInducedForestSize G ≤ G.diam / 3) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  have hdepth := residue_add_diam_depth_le_card hG
  have hforest := largestInducedForestSize_le_card (G := G)
  apply real_bound
  omega

/-- The diameter bound also follows when a minimum vertex cover has the indicated size. -/
theorem conjecture61_of_vertex_cover_bound [Fintype α] [DecidableEq α] [Nontrivial α]
    [DecidableRel G.Adj] (hG : G.Connected)
    (hcover : Fintype.card α - G.indepNum ≤ G.diam / 3 + (G.diam + 3) / 4) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  have hdepth := residue_add_diam_depth_le_card hG
  have hpacking := forest_ge_indep_add_ceil_diam_div_four hG
  apply real_bound
  omega
private theorem card_le_forest [Fintype α] [DecidableEq α] {S : Finset α}
    (h : (G.induce S).IsAcyclic) : S.card ≤ largestInducedForestSize G := by
  unfold largestInducedForestSize
  exact le_csSup ⟨Fintype.card α, fun _ ⟨T, _, ht⟩ => ht ▸ Finset.card_le_univ T⟩ ⟨S, h, rfl⟩

private theorem forest_mono_embedding [Fintype α] [DecidableEq α] {β : Type*}
    [Fintype β] [DecidableEq β] {H : SimpleGraph β} (e : H ↪g G) :
    largestInducedForestSize H ≤ largestInducedForestSize G := by
  classical
  unfold largestInducedForestSize at ⊢
  apply csSup_le
  · exact ⟨0, ∅, by
      intro x
      exact (Finset.notMem_empty x.val x.property).elim, rfl⟩
  · intro n
    rintro ⟨S, hS, rfl⟩
    let T := S.image e
    have acyclic : (G.induce T).IsAcyclic := by
      have hx (x : T) : ∃ a ∈ S, e a = x.val := Finset.mem_image.mp x.property
      let f : G.induce T →g H.induce S :=
        { toFun := fun x => ⟨Classical.choose (hx x), (Classical.choose_spec (hx x)).1⟩
          map_rel' := fun {x y} h => e.map_rel_iff.mp (by
            change G.Adj (e (Classical.choose (hx x))) (e (Classical.choose (hx y)))
            rw [(Classical.choose_spec (hx x)).2, (Classical.choose_spec (hx y)).2]
            exact h) }
      apply hS.comap f
      intro x y he
      apply Subtype.ext
      exact (Classical.choose_spec (hx x)).2.symm.trans
        ((congrArg (fun z : S => e z.val) he).trans (Classical.choose_spec (hx y)).2)
    have hb := card_le_forest acyclic
    rw [Finset.card_image_of_injective _ e.injective] at hb
    exact hb

private theorem indep_image {β : Type*} {H : SimpleGraph β} (e : H ↪g G)
    [DecidableEq α] {I : Finset β} (hI : H.IsIndepSet I) :
    G.IsIndepSet (I.image e : Finset α) := by
  intro a ha b hb hn hadj
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  exact hI hx hy (fun he => hn (congrArg e he)) (e.map_rel_iff.mp hadj)

private theorem indep_mono_embedding [Fintype α] {β : Type*} [Fintype β]
    {H : SimpleGraph β} (e : H ↪g G) : H.indepNum ≤ G.indepNum := by
  classical
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  have hb := (indep_image e hI.isIndepSet).card_le_indepNum
  rwa [Finset.card_image_of_injective _ e.injective, hI.card_eq] at hb

/-- Two nonadjacent additions extend an independent set to a forest if they
have no common neighbor in the set. -/
theorem forest_add_two [Fintype α] [DecidableEq α] {I : Finset α}
    (hI : G.IsIndepSet I) {a b : α} (ha : a ∉ I) (hb : b ∉ I) (hne : a ≠ b)
    (hab : ¬ G.Adj a b) (hcommon : ∀ x ∈ I, G.Adj a x → ¬ G.Adj b x) :
    I.card+2 ≤ largestInducedForestSize G := by
  let S := insert a (insert b I)
  have hclass (x : S) : x.val = a ∨ x.val = b ∨ x.val ∈ I := by
    simpa only [S, Finset.mem_coe, Finset.mem_insert] using x.property
  have into {x y : S} (hx : x.val ∈ I) (e : (G.induce S).Adj x y) :
      y.val = a ∨ y.val = b := by
    rcases hclass y with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hI hx h (show G.Adj x.val y.val from e).ne e).elim
  have acyclic : (G.induce S).IsAcyclic := by
    intro x c hc
    have hlen := hc.three_le_length
    have hmem : ∃ y : S, y ∈ c.support ∧ y.val ∈ I := by
      rcases hclass x with hx | hx | hx
      · have e : G.Adj x.val (c.getVert 1).val := by
          simpa using c.adj_getVert_succ (i := 0) (by omega)
        rcases hclass (c.getVert 1) with h | h | h
        · exact (e.ne (hx.trans h.symm)).elim
        · exact (hab (hx ▸ h ▸ e)).elim
        · exact ⟨_, c.getVert_mem_support _, h⟩
      · have e : G.Adj x.val (c.getVert 1).val := by
          simpa using c.adj_getVert_succ (i := 0) (by omega)
        rcases hclass (c.getVert 1) with h | h | h
        · exact (hab (h ▸ hx ▸ e.symm)).elim
        · exact (e.ne (hx.trans h.symm)).elim
        · exact ⟨_, c.getVert_mem_support _, h⟩
      · exact ⟨x, c.start_mem_support, hx⟩
    obtain ⟨y, hy, hyI⟩ := hmem
    let q := c.rotate y hy
    have hq := hc.rotate hy
    have hl : 3 ≤ q.length := hq.three_le_length
    have h₁ : (G.induce S).Adj y (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) (by omega)
    have h₂ : (G.induce S).Adj y (q.getVert (q.length-1)) := by
      apply Adj.symm
      simpa [show q.length-1+1 = q.length by omega] using
        q.adj_getVert_succ (i := q.length-1) (by omega)
    have hne' : (q.getVert 1).val ≠ (q.getVert (q.length-1)).val := by
      intro h
      have := hq.getVert_injOn' (by change 1 ≤ q.length-1; omega)
        (by change q.length-1 ≤ q.length-1; omega) (Subtype.ext h)
      omega
    have e₁ : G.Adj (q.getVert 1).val y.val := h₁.symm
    have e₂ : G.Adj (q.getVert (q.length-1)).val y.val := h₂.symm
    rcases into hyI h₁ with h | h <;> rcases into hyI h₂ with h' | h'
    · exact hne' (h.trans h'.symm)
    · exact hcommon y.val hyI (h ▸ e₁) (h' ▸ e₂)
    · exact hcommon y.val hyI (h' ▸ e₂) (h ▸ e₁)
    · exact hne' (h.trans h'.symm)
  have hc := card_le_forest acyclic
  simpa only [S, Finset.card_insert_of_notMem
    (show a ∉ insert b I by simp [hne, ha]), Finset.card_insert_of_notMem hb,
    Nat.add_assoc] using hc

end Wowii61

end
