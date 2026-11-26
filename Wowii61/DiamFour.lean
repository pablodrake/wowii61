module

public import Wowii61.Residue

@[expose] public section

namespace Wowii61

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

private theorem card_le_forest' {β : Type*} [Fintype β] {H : SimpleGraph β}
    {S : Finset β} (h : (H.induce S).IsAcyclic) :
    S.card ≤ largestInducedForestSize H := by
  unfold largestInducedForestSize
  exact le_csSup ⟨Fintype.card β, fun _ ⟨T, _, ht⟩ => ht ▸ Finset.card_le_univ T⟩ ⟨S, h, rfl⟩

private theorem forest_mono_emb {β γ : Type*} [Fintype β] [Fintype γ] [DecidableEq γ]
    {H : SimpleGraph β} {K : SimpleGraph γ} (e : H ↪g K) :
    largestInducedForestSize H ≤ largestInducedForestSize K := by
  classical
  unfold largestInducedForestSize at ⊢
  apply csSup_le
  · exact ⟨0, ∅, fun x => (Finset.notMem_empty x.val x.property).elim, rfl⟩
  · intro n
    rintro ⟨S, hS, rfl⟩
    let T := S.image e
    have acyclic : (K.induce T).IsAcyclic := by
      have hx (x : T) : ∃ a ∈ S, e a = x.val := Finset.mem_image.mp x.property
      let f : K.induce T →g H.induce S :=
        { toFun := fun x => ⟨Classical.choose (hx x), (Classical.choose_spec (hx x)).1⟩
          map_rel' := fun {x y} h => e.map_rel_iff.mp (by
            change K.Adj (e (Classical.choose (hx x))) (e (Classical.choose (hx y)))
            rw [(Classical.choose_spec (hx x)).2, (Classical.choose_spec (hx y)).2]
            exact h) }
      apply hS.comap f
      intro x y he
      apply Subtype.ext
      exact (Classical.choose_spec (hx x)).2.symm.trans
        ((congrArg (fun z : S => e z.val) he).trans (Classical.choose_spec (hx y)).2)
    have hb := card_le_forest' acyclic
    rwa [Finset.card_image_of_injective _ e.injective] at hb

private theorem indep_mono_emb {β γ : Type*} [Fintype β] [Fintype γ]
    {H : SimpleGraph β} {K : SimpleGraph γ} (e : H ↪g K) :
    H.indepNum ≤ K.indepNum := by
  classical
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  have hI' : K.IsIndepSet (I.image e : Finset γ) := by
    intro a ha b hb hn hadj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    exact hI.isIndepSet hx hy (fun he => hn (congrArg e he)) (e.map_rel_iff.mp hadj)
  have hb := hI'.card_le_indepNum
  rwa [Finset.card_image_of_injective _ e.injective, hI.card_eq] at hb

private theorem forest_add_two' {β : Type*} [Fintype β] [DecidableEq β] {H : SimpleGraph β}
    {I : Finset β} (hI : H.IsIndepSet I) {a b : β} (ha : a ∉ I) (hb : b ∉ I) (hne : a ≠ b)
    (hab : ¬ H.Adj a b) (hcommon : ∀ x ∈ I, H.Adj a x → ¬ H.Adj b x) :
    I.card + 2 ≤ largestInducedForestSize H := by
  let S := insert a (insert b I)
  have hclass (x : S) : x.val = a ∨ x.val = b ∨ x.val ∈ I := by
    simpa only [S, Finset.mem_coe, Finset.mem_insert] using x.property
  have into {x y : S} (hx : x.val ∈ I) (e : (H.induce S).Adj x y) :
      y.val = a ∨ y.val = b := by
    rcases hclass y with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hI hx h (show H.Adj x.val y.val from e).ne e).elim
  have acyclic : (H.induce S).IsAcyclic := by
    intro x c hc
    have hlen := hc.three_le_length
    have hmem : ∃ y : S, y ∈ c.support ∧ y.val ∈ I := by
      rcases hclass x with hx | hx | hx
      · have e : H.Adj x.val (c.getVert 1).val := by
          simpa using c.adj_getVert_succ (i := 0) (by omega)
        rcases hclass (c.getVert 1) with h | h | h
        · exact (e.ne (hx.trans h.symm)).elim
        · exact (hab (hx ▸ h ▸ e)).elim
        · exact ⟨_, c.getVert_mem_support _, h⟩
      · have e : H.Adj x.val (c.getVert 1).val := by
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
    have h₁ : (H.induce S).Adj y (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) (by omega)
    have h₂ : (H.induce S).Adj y (q.getVert (q.length - 1)) := by
      apply Adj.symm
      simpa [show q.length - 1 + 1 = q.length by omega] using
        q.adj_getVert_succ (i := q.length - 1) (by omega)
    have hne' : (q.getVert 1).val ≠ (q.getVert (q.length - 1)).val := by
      intro h
      have := hq.getVert_injOn' (by change 1 ≤ q.length - 1; omega)
        (by change q.length - 1 ≤ q.length - 1; omega) (Subtype.ext h)
      omega
    have e₁ : H.Adj (q.getVert 1).val y.val := h₁.symm
    have e₂ : H.Adj (q.getVert (q.length - 1)).val y.val := h₂.symm
    rcases into hyI h₁ with h | h <;> rcases into hyI h₂ with h' | h'
    · exact hne' (h.trans h'.symm)
    · exact hcommon y.val hyI (h ▸ e₁) (h' ▸ e₂)
    · exact hcommon y.val hyI (h' ▸ e₂) (h ▸ e₁)
    · exact hne' (h.trans h'.symm)
  have hc := card_le_forest' acyclic
  simpa only [S, Finset.card_insert_of_notMem
    (show a ∉ insert b I by simp [hne, ha]), Finset.card_insert_of_notMem hb,
    Nat.add_assoc] using hc

private theorem shortestWalk_dist' {β : Type*} {H : SimpleGraph β} {x y : β}
    (p : H.Walk x y) (hp : p.length = H.dist x y)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ p.length) :
    H.dist (p.getVert i) (p.getVert j) = j - i := by
  have upper : ∀ (a k : ℕ), a + k ≤ p.length → H.dist (p.getVert a) (p.getVert (a + k)) ≤ k := by
    intro a k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hadj : H.Adj (p.getVert (a + k)) (p.getVert (a + k + 1)) :=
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

private theorem forced_endpoint_of_diam_four {β : Type*} [Fintype β] [DecidableEq β]
    {H : SimpleGraph β} {x y : β} (p : H.Walk x y) (hp : p.length = H.dist x y)
    (h4 : p.length = 4) (hf : largestInducedForestSize H ≤ H.indepNum + 1)
    {I : Finset β} (hI : H.IsNIndepSet H.indepNum I) : x ∈ I := by
  by_contra hx
  have hadj : H.Adj (p.getVert 3) (p.getVert 4) := p.adj_getVert_succ (by omega)
  have hb : ∃ j, (j = 3 ∨ j = 4) ∧ p.getVert j ∉ I := by
    by_cases h3 : p.getVert 3 ∈ I
    · exact ⟨4, Or.inr rfl, fun h4' => hI.isIndepSet h3 h4' hadj.ne hadj⟩
    · exact ⟨3, Or.inl rfl, h3⟩
  obtain ⟨j, hj, hjI⟩ := hb
  have hd : H.dist x (p.getVert j) = j := by
    have := shortestWalk_dist' p hp 0 j (by omega) (by omega)
    simpa using this
  have hne : x ≠ p.getVert j := by
    intro h; rw [← h, dist_self] at hd; omega
  have hna : ¬ H.Adj x (p.getVert j) := by
    intro h; rw [dist_eq_one_iff_adj.mpr h] at hd; omega
  have hcom : ∀ z ∈ I, H.Adj x z → ¬ H.Adj (p.getVert j) z := by
    intro z _ h1 h2
    have hle : H.dist x (p.getVert j) ≤ 2 := H.dist_le (.cons h1 (.cons h2.symm .nil))
    omega
  have h2 := forest_add_two' hI.isIndepSet hx hjI hne hna hcom
  rw [hI.card_eq] at h2
  omega

private theorem forest_delete_isolated_add_one {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (v : β) (hz : H.degree v = 0) :
    largestInducedForestSize (H.induce ({v}ᶜ : Set β)) + 1 ≤ largestInducedForestSize H := by
  classical
  have hne : ∀ x, ¬ H.Adj v x := fun x hx => by
    have hp : 0 < H.degree v := by
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨x, (H.mem_neighborFinset v x).mpr hx⟩
    omega
  unfold largestInducedForestSize
  have hne_set : {n | ∃ T : Finset ({v}ᶜ : Set β),
      ((H.induce ({v}ᶜ : Set β)).induce T).IsAcyclic ∧ T.card = n}.Nonempty :=
    ⟨0, ∅, fun x => (Finset.notMem_empty x.val x.property).elim, rfl⟩
  have hbdd : BddAbove {n | ∃ T : Finset ({v}ᶜ : Set β),
      ((H.induce ({v}ᶜ : Set β)).induce T).IsAcyclic ∧ T.card = n} :=
    ⟨Fintype.card ({v}ᶜ : Set β), fun _ ⟨T, _, ht⟩ => ht ▸ Finset.card_le_univ T⟩
  obtain ⟨T, hT, hcard⟩ := Nat.sSup_mem hne_set hbdd
  rw [← hcard]
  let S : Finset β := insert v (T.image Subtype.val)
  have hv_not : v ∉ T.image Subtype.val := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro x _ hx
    exact x.property hx
  have hS_acyc : (H.induce S).IsAcyclic := by
    intro x c hc
    have hnotv : ∀ y ∈ c.support, y.val ≠ v := by
      intro y hy heq
      let q := c.rotate y hy
      have hq := hc.rotate hy
      have hl : 3 ≤ q.length := hq.three_le_length
      have e : H.Adj y.val (q.getVert 1).val := by
        simpa using q.adj_getVert_succ (i := 0) (by omega)
      exact hne _ (heq ▸ e)
    have hmemT : ∀ y ∈ c.support, ∃ t ∈ T, t.val = y.val := by
      intro y hy
      have hys : y.val ∈ S := y.property
      simp only [S, Finset.mem_insert, Finset.mem_image] at hys
      rcases hys with hv | ⟨t, ht, htv⟩
      · exact (hnotv y hy hv).elim
      · exact ⟨t, ht, htv⟩
    let f : H.induce (T.image Subtype.val) →g (H.induce ({v}ᶜ : Set β)).induce T :=
      { toFun := fun y =>
          have hy : ∃ t ∈ T, t.val = y.val := Finset.mem_image.mp y.property
          ⟨Classical.choose hy, (Classical.choose_spec hy).1⟩
        map_rel' := fun {y z} h => by
          have hy : ∃ t ∈ T, t.val = y.val := Finset.mem_image.mp y.property
          have hz' : ∃ t ∈ T, t.val = z.val := Finset.mem_image.mp z.property
          change H.Adj (Classical.choose hy).val (Classical.choose hz').val
          rw [(Classical.choose_spec hy).2, (Classical.choose_spec hz').2]
          exact h }
    have hsub_acyc : (H.induce (T.image Subtype.val)).IsAcyclic := by
      apply hT.comap f
      intro y z he
      have hy : ∃ t ∈ T, t.val = y.val := Finset.mem_image.mp y.property
      have hz' : ∃ t ∈ T, t.val = z.val := Finset.mem_image.mp z.property
      apply Subtype.ext
      exact (Classical.choose_spec hy).2.symm.trans
        ((congrArg (fun w : T => w.val.val) he).trans (Classical.choose_spec hz').2)
    let g : H.induce (T.image Subtype.val) ↪g H.induce S :=
      { toFun := fun y => ⟨y.val, Finset.mem_insert_of_mem y.property⟩
        inj' := fun y z h => Subtype.ext (congrArg (fun w : S => w.val) h)
        map_rel_iff' := Iff.rfl }
    have hwalk : ∀ {a b : S} (w : (H.induce S).Walk a b),
        (∀ y ∈ w.support, y.val ∈ T.image Subtype.val) →
        ∃ (ha : a.val ∈ T.image Subtype.val) (hb : b.val ∈ T.image Subtype.val)
          (w' : (H.induce (T.image Subtype.val)).Walk ⟨a.val, ha⟩ ⟨b.val, hb⟩),
          w'.map g.toHom = w := by
      intro a b w
      induction w with
      | nil =>
        intro hw
        exact ⟨hw _ (by simp), hw _ (by simp), .nil, rfl⟩
      | @cons a b d h w ih =>
        intro hw
        have ha : a.val ∈ T.image Subtype.val := hw a (by simp)
        obtain ⟨hb, hd, w', hw'⟩ := ih (fun y hy => hw y (by simp [hy]))
        refine ⟨ha, hd, .cons (show (H.induce (T.image Subtype.val)).Adj ⟨a.val, ha⟩ ⟨b.val, hb⟩ from h) w', ?_⟩
        rw [Walk.map_cons, hw']
    obtain ⟨hxT, _, c', hc'⟩ := hwalk c (fun y hy => by
      obtain ⟨t, ht, htv⟩ := hmemT y hy
      exact Finset.mem_image.mpr ⟨t, ht, htv⟩)
    have hc'_cyc : c'.IsCycle := by
      rw [← hc'] at hc
      exact hc.of_map
    exact hsub_acyc c' hc'_cyc
  have hb := card_le_forest' hS_acyc
  rw [Finset.card_insert_of_notMem hv_not, Finset.card_image_of_injective _ Subtype.val_injective] at hb
  exact hb

private theorem residue_forest_delete_isolated_set {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj] (C : Finset β)
    (hiso : ∀ v : β, v ∉ C → H.degree v = 0) :
    residue H = residue (H.induce (C : Set β)) + (Fintype.card β - C.card) ∧
    largestInducedForestSize (H.induce (C : Set β)) + (Fintype.card β - C.card) ≤
      largestInducedForestSize H := by
  classical
  induction n : (Fintype.card β - C.card) generalizing β with
  | zero =>
    have hC : C = Finset.univ := Finset.eq_univ_of_card C (by
      have := Finset.card_le_univ C; omega)
    let e : H ≃g H.induce (C : Set β) :=
      { toFun := fun x => ⟨x, hC ▸ Finset.mem_univ x⟩
        invFun := Subtype.val
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    refine ⟨by rw [residue_iso e]; omega, ?_⟩
    have hf := forest_mono_emb e.symm.toEmbedding
    omega
  | succ k ih =>
    have hne : C ≠ Finset.univ := by
      intro h; rw [h, Finset.card_univ] at n; omega
    obtain ⟨v, hv⟩ : ∃ v : β, v ∉ C := by
      by_contra h
      push Not at h
      exact hne (Finset.eq_univ_iff_forall.mpr h)
    have hzv : H.degree v = 0 := hiso v hv
    let H' := H.induce ({v}ᶜ : Set β)
    let C' : Finset ({v}ᶜ : Set β) := C.subtype (fun x => x ≠ v)
    have hC'_card : C'.card = C.card := by
      apply Finset.card_bij (fun x _ => x.val)
      · intro x hx; exact (Finset.mem_subtype.mp hx)
      · intro x _ y _ h; exact Subtype.ext h
      · intro x hx
        have hxv : x ≠ v := fun h => hv (h ▸ hx)
        exact ⟨⟨x, hxv⟩, Finset.mem_subtype.mpr hx, rfl⟩
    have hcard_compl : Fintype.card ({v}ᶜ : Set β) = Fintype.card β - 1 := by
      have h1 : Fintype.card ({v}ᶜ : Set β) = (Finset.univ.erase v).card :=
        Fintype.card_of_subtype (Finset.univ.erase v) (by simp)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hC_le : C.card < Fintype.card β := by
      have := Finset.card_le_univ C; omega
    have hiso' : ∀ x : ({v}ᶜ : Set β), x ∉ C' → H'.degree x = 0 := by
      intro x hx
      have hxC : x.val ∉ C := fun h => hx (Finset.mem_subtype.mpr h)
      have hzx := hiso x.val hxC
      by_contra hpos
      rw [← card_neighborFinset_eq_degree] at hpos
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
      have hadj : H.Adj x.val y.val := (H'.mem_neighborFinset x y).mp hy
      have hp : 0 < H.degree x.val := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨y.val, (H.mem_neighborFinset x.val y.val).mpr hadj⟩
      omega
    have hrec := ih H' C' hiso' (by omega)
    let eC : H'.induce (C' : Set ({v}ᶜ : Set β)) ≃g H.induce (C : Set β) :=
      { toFun := fun x => ⟨x.val.val, Finset.mem_subtype.mp x.property⟩
        invFun := fun x => ⟨⟨x.val, fun h => hv (h ▸ x.property)⟩,
          Finset.mem_subtype.mpr x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hr1 := residue_delete_isolated H v hzv
    have hf1 := forest_delete_isolated_add_one H v hzv
    have hrC : residue (H'.induce (C' : Set ({v}ᶜ : Set β))) = residue (H.induce (C : Set β)) :=
      residue_iso eC
    have hfC : largestInducedForestSize (H.induce (C : Set β)) ≤
        largestInducedForestSize (H'.induce (C' : Set ({v}ᶜ : Set β))) :=
      forest_mono_emb eC.symm.toEmbedding
    dsimp [H'] at hrec hrC hfC
    omega

private theorem diam_four_core : ∀ (n : ℕ) {β : Type*} [Fintype β] [DecidableEq β]
    (H : SimpleGraph β) [DecidableRel H.Adj],
    Fintype.card β = n → H.Connected → H.diam = 4 →
    residue H + 2 ≤ largestInducedForestSize H := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β _ _ H _ hcard hH hd
    classical
    by_contra hlt
    push Not at hlt
    have : Nonempty β := hH.nonempty
    have hN : Nontrivial β := by
      obtain ⟨x, y, hxy⟩ := H.exists_dist_eq_diam
      refine ⟨x, y, fun h => ?_⟩
      rw [h, dist_self] at hxy
      omega
    have hr_le : residue H ≤ H.indepNum := residue_le_indepNum H
    have hf_ge : H.indepNum + 1 ≤ largestInducedForestSize H := by
      have h4 := forest_ge_indep_add_ceil_diam_div_four hH
      rw [hd] at h4
      exact h4
    have hreq : residue H = H.indepNum := by omega
    have hfeq : largestInducedForestSize H = H.indepNum + 1 := by omega
    obtain ⟨x, y, hxy⟩ := H.exists_dist_eq_diam
    obtain ⟨p, hp⟩ := hH.exists_walk_length_eq_dist x y
    have hplen : p.length = 4 := by omega
    have hforced_x : ∀ {I : Finset β}, H.IsNIndepSet H.indepNum I → x ∈ I :=
      fun hI => forced_endpoint_of_diam_four p hp hplen (by omega) hI
    have hforced_y : ∀ {I : Finset β}, H.IsNIndepSet H.indepNum I → y ∈ I := by
      intro I hI
      have hp' : p.reverse.length = H.dist y x := by rw [Walk.length_reverse, dist_comm, hp]
      exact forced_endpoint_of_diam_four p.reverse hp' (by simp [hplen]) (by omega) hI
    have hne_univ : (Finset.univ : Finset β).Nonempty := Finset.univ_nonempty
    obtain ⟨u, _, hmax⟩ := Finset.univ.exists_max_image (fun v => H.degree v) hne_univ
    have hu_pos : 0 < H.degree u := by
      have hadj : H.Adj (p.getVert 0) (p.getVert 1) := p.adj_getVert_succ (by omega)
      have hp0 : 0 < H.degree (p.getVert 0) := by
        rw [← card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨p.getVert 1, (H.mem_neighborFinset _ _).mpr hadj⟩
      have := hmax (p.getVert 0) (Finset.mem_univ _)
      omega
    let H' := H.induce ({u}ᶜ : Set β)
    have hr_del : residue H ≤ residue H' :=
      residue_le_delete_max H u hu_pos (fun v => hmax v (Finset.mem_univ v))
    have h_emb : H' ↪g H := Embedding.induce ({u}ᶜ : Set β)
    have hind_del : H'.indepNum ≤ H.indepNum := indep_mono_emb h_emb
    have hfor_del : largestInducedForestSize H' ≤ largestInducedForestSize H :=
      forest_mono_emb h_emb
    have hr'_le : residue H' ≤ H'.indepNum := residue_le_indepNum H'
    have h_eq' : H'.indepNum = H.indepNum := by omega
    have hr_eq' : residue H' = H.indepNum := by omega
    have hux : u ≠ x := by
      intro hux
      obtain ⟨I', hI'⟩ := H'.exists_isNIndepSet_indepNum
      let I := I'.image Subtype.val
      have hI_ind : H.IsIndepSet I := by
        intro a ha b hb hne hadj
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact hI'.isIndepSet ha' hb' (fun e => hne (congrArg Subtype.val e)) hadj
      have hI_card : I.card = H.indepNum := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hI'.card_eq, h_eq']
      have hxI := hforced_x ⟨hI_ind, hI_card⟩
      obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hxI
      exact a'.property (ha'.trans hux.symm)
    have huy : u ≠ y := by
      intro huy
      obtain ⟨I', hI'⟩ := H'.exists_isNIndepSet_indepNum
      let I := I'.image Subtype.val
      have hI_ind : H.IsIndepSet I := by
        intro a ha b hb hne hadj
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
        exact hI'.isIndepSet ha' hb' (fun e => hne (congrArg Subtype.val e)) hadj
      have hI_card : I.card = H.indepNum := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective, hI'.card_eq, h_eq']
      have hyI := hforced_y ⟨hI_ind, hI_card⟩
      obtain ⟨a', _, ha'⟩ := Finset.mem_image.mp hyI
      exact a'.property (ha'.trans huy.symm)
    have hno_two_edges : ∀ {a₁ b₁ a₂ b₂ : ({u}ᶜ : Set β)},
        H'.Adj a₁ b₁ → H'.Adj a₂ b₂ → ¬ H'.Reachable a₁ a₂ → False := by
      intro a₁ b₁ a₂ b₂ e₁ e₂ hnr
      obtain ⟨I', hI'⟩ := H'.exists_isNIndepSet_indepNum
      have ha : ∃ a, (a = a₁ ∨ a = b₁) ∧ a ∉ I' := by
        by_cases h1 : a₁ ∈ I'
        · exact ⟨b₁, Or.inr rfl, fun h2 => hI'.isIndepSet h1 h2 e₁.ne e₁⟩
        · exact ⟨a₁, Or.inl rfl, h1⟩
      have hb : ∃ b, (b = a₂ ∨ b = b₂) ∧ b ∉ I' := by
        by_cases h1 : a₂ ∈ I'
        · exact ⟨b₂, Or.inr rfl, fun h2 => hI'.isIndepSet h1 h2 e₂.ne e₂⟩
        · exact ⟨a₂, Or.inl rfl, h1⟩
      obtain ⟨a, hae, haI⟩ := ha
      obtain ⟨b, hbe, hbI⟩ := hb
      have hnr_ab : ¬ H'.Reachable a b := by
        intro hr
        apply hnr
        have h1 : H'.Reachable a₁ a := by
          rcases hae with rfl | rfl
          · exact Reachable.refl _
          · exact e₁.reachable
        have h2 : H'.Reachable b a₂ := by
          rcases hbe with rfl | rfl
          · exact Reachable.refl _
          · exact e₂.symm.reachable
        exact (h1.trans hr).trans h2
      have hne_ab : a ≠ b := fun h => hnr_ab (h ▸ Reachable.refl _)
      have hna_ab : ¬ H'.Adj a b := fun e => hnr_ab e.reachable
      have hcom_ab : ∀ z ∈ I', H'.Adj a z → ¬ H'.Adj b z := fun z _ h1 h2 =>
        hnr_ab (h1.reachable.trans h2.symm.reachable)
      have h2 := forest_add_two' hI'.isIndepSet haI hbI hne_ab hna_ab hcom_ab
      rw [hI'.card_eq, h_eq'] at h2
      omega
    let x' : ({u}ᶜ : Set β) := ⟨x, hux.symm⟩
    let y' : ({u}ᶜ : Set β) := ⟨y, huy.symm⟩
    by_cases hreach : H'.Reachable x' y'
    · -- Case A: x' and y' are in the same component of H'
      let C : Finset ({u}ᶜ : Set β) := Finset.univ.filter (fun z => H'.Reachable x' z)
      have hxC : x' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl _⟩
      have hyC : y' ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach⟩
      have hxy_ne : x' ≠ y' := by
        intro h
        have : x = y := congrArg Subtype.val h
        rw [this, dist_self] at hxy
        omega
      have hC_edge : ∃ a b : ({u}ᶜ : Set β), H'.Reachable x' a ∧ H'.Adj a b := by
        have step : ∀ {a b : ({u}ᶜ : Set β)}, H'.Walk a b → a ≠ b → ∃ c, H'.Adj a c := by
          intro a b w
          cases w with
          | nil => intro h; exact (h rfl).elim
          | cons e _ => intro _; exact ⟨_, e⟩
        obtain ⟨w⟩ := hreach
        obtain ⟨b, hb⟩ := step w hxy_ne
        exact ⟨x', b, Reachable.refl _, hb⟩
      obtain ⟨a₀, b₀, ha₀, he₀⟩ := hC_edge
      have hiso : ∀ z : ({u}ᶜ : Set β), z ∉ C → H'.degree z = 0 := by
        intro z hz
        by_contra hpos
        rw [← card_neighborFinset_eq_degree] at hpos
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpos)
        have hnr : ¬ H'.Reachable a₀ z := fun hr =>
          hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀.trans hr⟩)
        exact hno_two_edges he₀ ((H'.mem_neighborFinset z w).mp hw) hnr
      obtain ⟨hrC, hfC⟩ := residue_forest_delete_isolated_set H' C hiso
      let K := H'.induce (C : Set ({u}ᶜ : Set β))
      have : Nonempty (C : Set ({u}ᶜ : Set β)) := ⟨⟨x', hxC⟩⟩
      have hK_conn : K.Connected := by
        have lift : ∀ {a b : ({u}ᶜ : Set β)} (w : H'.Walk a b) (ha : a ∈ C),
            K.Reachable ⟨a, ha⟩ ⟨b, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans w.reachable⟩⟩ := by
          intro a b w
          induction w with
          | nil => intro ha; exact Reachable.refl _
          | @cons a b d e w ih =>
            intro ha
            have hb : b ∈ C := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans e.reachable⟩
            have hstep : K.Adj ⟨a, ha⟩ ⟨b, hb⟩ := e
            exact hstep.reachable.trans (ih hb)
        refine Connected.mk (fun a b => ?_)
        obtain ⟨wa⟩ := (Finset.mem_filter.mp a.property).2
        obtain ⟨wb⟩ := (Finset.mem_filter.mp b.property).2
        have ha : K.Reachable ⟨x', hxC⟩ a := lift wa hxC
        have hb : K.Reachable ⟨x', hxC⟩ b := lift wb hxC
        exact ha.symm.trans hb
      have hK_lt : largestInducedForestSize K < residue K + 2 := by dsimp [K]; omega
      have hK_card : Fintype.card (C : Set ({u}ᶜ : Set β)) < n := by
        have hC_card : Fintype.card (C : Set ({u}ᶜ : Set β)) = C.card :=
          Fintype.card_of_subtype C (fun _ => Iff.rfl)
        have h1 : C.card ≤ Fintype.card ({u}ᶜ : Set β) := Finset.card_le_univ C
        have h2 : Fintype.card ({u}ᶜ : Set β) = n - 1 := by
          have hc1 : Fintype.card ({u}ᶜ : Set β) = (Finset.univ.erase u).card :=
            Fintype.card_of_subtype (Finset.univ.erase u) (by simp)
          rw [hc1, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
        have h3 : 1 ≤ n := by
          rw [← hcard]; exact Fintype.card_pos_iff.mpr hH.nonempty
        omega
      have hK_dist : 4 ≤ K.dist ⟨x', hxC⟩ ⟨y', hyC⟩ := by
        obtain ⟨w, hw⟩ := hK_conn.exists_walk_length_eq_dist ⟨x', hxC⟩ ⟨y', hyC⟩
        let f : K →g H := ⟨fun z => z.val.val, fun h => h⟩
        have hle := H.dist_le (w.map f)
        rw [Walk.length_map, hw] at hle
        change H.dist x y ≤ K.dist ⟨x', hxC⟩ ⟨y', hyC⟩ at hle
        omega
      have hK_top : K.ediam ≠ ⊤ := by
        rw [ne_eq, SimpleGraph.ediam_eq_top]
        push Not
        refine ⟨(Fintype.card (C : Set ({u}ᶜ : Set β)) : ℕ∞), ENat.natCast_lt_top _, fun a b => ?_⟩
        obtain ⟨w⟩ := hK_conn a b
        exact (K.edist_le w.toPath.1).trans (by exact_mod_cast w.toPath.2.length_lt.le)
      have hK_diam : 4 ≤ K.diam := hK_dist.trans (K.dist_le_diam hK_top)
      by_cases hK4 : K.diam = 4
      · exact (not_lt_of_ge (ih _ hK_card K rfl hK_conn hK4)) hK_lt
      · have hK5 : 5 ≤ K.diam := by omega
        have hN' : Nontrivial (C : Set ({u}ᶜ : Set β)) :=
          ⟨⟨x', hxC⟩, ⟨y', hyC⟩, fun h => hxy_ne (congrArg Subtype.val h)⟩
        have h4 := forest_ge_indep_add_ceil_diam_div_four hK_conn
        have hrK := residue_le_indepNum K
        omega
    · -- Case B: x' and y' are NOT reachable in H'
      have hu_on : u = p.getVert 1 ∨ u = p.getVert 2 ∨ u = p.getVert 3 := by
        by_contra hnot
        push Not at hnot
        obtain ⟨h1, h2, h3⟩ := hnot
        have h0 : p.getVert 0 ≠ u := by simpa using hux.symm
        have h4' : p.getVert 4 ≠ u := by
          have : p.getVert 4 = y := by rw [← hplen]; exact p.getVert_length
          rw [this]; exact huy.symm
        have e01 : H'.Adj ⟨p.getVert 0, h0⟩ ⟨p.getVert 1, Ne.symm h1⟩ := p.adj_getVert_succ (by omega)
        have e12 : H'.Adj ⟨p.getVert 1, Ne.symm h1⟩ ⟨p.getVert 2, Ne.symm h2⟩ := p.adj_getVert_succ (by omega)
        have e23 : H'.Adj ⟨p.getVert 2, Ne.symm h2⟩ ⟨p.getVert 3, Ne.symm h3⟩ := p.adj_getVert_succ (by omega)
        have e34 : H'.Adj ⟨p.getVert 3, Ne.symm h3⟩ ⟨p.getVert 4, h4'⟩ := p.adj_getVert_succ (by omega)
        have hr : H'.Reachable ⟨p.getVert 0, h0⟩ ⟨p.getVert 4, h4'⟩ :=
          ((e01.reachable.trans e12.reachable).trans e23.reachable).trans e34.reachable
        have hx0 : (⟨p.getVert 0, h0⟩ : ({u}ᶜ : Set β)) = x' := Subtype.ext (by simp [x'])
        have hy4 : (⟨p.getVert 4, h4'⟩ : ({u}ᶜ : Set β)) = y' :=
          Subtype.ext (show p.getVert 4 = y from by rw [← hplen]; exact p.getVert_length)
        exact hreach (hx0 ▸ hy4 ▸ hr)
      have hu_ne2 : u ≠ p.getVert 2 := by
        intro hu2
        have h1ne : p.getVert 1 ≠ u := by
          intro h; have := shortestWalk_dist' p hp 1 2 (by omega) (by omega)
          rw [h, hu2, dist_self] at this; omega
        have h3ne : p.getVert 3 ≠ u := by
          intro h; have := shortestWalk_dist' p hp 2 3 (by omega) (by omega)
          rw [h, hu2, dist_self] at this; omega
        have e01 : H'.Adj x' ⟨p.getVert 1, h1ne⟩ := by
          change H.Adj x (p.getVert 1)
          simpa using p.adj_getVert_succ (i := 0) (by omega)
        have e34 : H'.Adj y' ⟨p.getVert 3, h3ne⟩ := by
          change H.Adj y (p.getVert 3)
          have := (p.adj_getVert_succ (i := 3) (by omega)).symm
          rwa [show (3 + 1 : ℕ) = p.length by omega, Walk.getVert_length] at this
        exact hno_two_edges e01 e34 hreach
      -- Helper for the leaf-switch contradiction when u = q.getVert 1 on a diametral 4-walk q
      have switch_contra : ∀ {a b : β} (q : H.Walk a b),
          q.length = H.dist a b → q.length = 4 →
          u = q.getVert 1 → (hua : u ≠ a) → (hub : u ≠ b) →
          (∀ {I : Finset β}, H.IsNIndepSet H.indepNum I → b ∈ I) →
          ¬ H'.Reachable ⟨a, hua.symm⟩ ⟨b, hub.symm⟩ →
          False := by
        intro a b q hq hq4 hu1 hua hub hfb hnr
        have h2ne : q.getVert 2 ≠ u := by
          intro h; have := shortestWalk_dist' q hq 1 2 (by omega) (by omega)
          rw [h, hu1, dist_self] at this; omega
        have h3ne : q.getVert 3 ≠ u := by
          intro h; have := shortestWalk_dist' q hq 1 3 (by omega) (by omega)
          rw [h, hu1, dist_self] at this; omega
        have e34 : H'.Adj ⟨b, hub.symm⟩ ⟨q.getVert 3, h3ne⟩ := by
          change H.Adj b (q.getVert 3)
          have := (q.adj_getVert_succ (i := 3) (by omega)).symm
          rwa [show (3 + 1 : ℕ) = q.length by omega, Walk.getVert_length] at this
        have ha_iso : ∀ z : ({u}ᶜ : Set β), ¬ H'.Adj ⟨a, hua.symm⟩ z := fun z hz =>
          hno_two_edges hz e34 hnr
        have hua_adj : H.Adj u a := by
          rw [hu1]; exact (by simpa using q.adj_getVert_succ (i := 0) (by omega) : H.Adj a (q.getVert 1)).symm
        have hbw_adj : H.Adj b (q.getVert 3) := e34
        have hab_dist : H.dist a b = 4 := by omega
        have hab_nadj : ¬ H.Adj a b := fun e => by rw [dist_eq_one_iff_adj.mpr e] at hab_dist; omega
        have huw_dist : H.dist u (q.getVert 3) = 2 := by
          rw [hu1]; exact shortestWalk_dist' q hq 1 3 (by omega) (by omega)
        have huw_nadj : ¬ H.Adj u (q.getVert 3) := fun e => by
          rw [dist_eq_one_iff_adj.mpr e] at huw_dist; omega
        have haw_dist : H.dist a (q.getVert 3) = 3 := by
          simpa using shortestWalk_dist' q hq 0 3 (by omega) (by omega)
        have haw_ne : a ≠ q.getVert 3 := fun h => by rw [← h, dist_self] at haw_dist; omega
        have hab_ne : a ≠ b := fun h => by rw [h, dist_self] at hab_dist; omega
        obtain ⟨J, hdeg, hadjJ⟩ := exists_degree_preserving_switch H hua_adj hbw_adj
          hab_nadj huw_nadj hub haw_ne hab_ne h3ne.symm
        let := Classical.decRel J.Adj
        have hrJ : residue J = residue H := residue_eq_of_degree_eq hdeg
        have hJu_pos : 0 < J.degree u := by rw [hdeg u]; exact hu_pos
        have hJu_max : ∀ v, J.degree v ≤ J.degree u := fun v => by
          rw [hdeg v, hdeg u]; exact hmax v (Finset.mem_univ v)
        let J' := J.induce ({u}ᶜ : Set β)
        have hrJ' : residue H ≤ J'.indepNum :=
          (hrJ.symm.le.trans (residue_le_delete_max J u hJu_pos hJu_max)).trans (residue_le_indepNum J')
        obtain ⟨K, hK⟩ := J'.exists_isNIndepSet_indepNum
        have hK_lt : K.card < H.indepNum := by
          by_cases hbK : (⟨b, hub.symm⟩ : ({u}ᶜ : Set β)) ∈ K
          · have haK : (⟨a, hua.symm⟩ : ({u}ᶜ : Set β)) ∉ K := by
              intro haK
              have eabJ : J'.Adj ⟨a, hua.symm⟩ ⟨b, hub.symm⟩ :=
                (hadjJ a b).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
              exact hK.isIndepSet haK hbK (fun h => hab_ne (congrArg Subtype.val h)) eabJ
            let K' : Finset β := insert a ((K.erase ⟨b, hub.symm⟩).image Subtype.val)
            have ha_not : a ∉ (K.erase ⟨b, hub.symm⟩).image Subtype.val := by
              simp only [Finset.mem_image, Finset.mem_erase, not_exists, not_and]
              intro z ⟨_, hzK⟩ hza
              have hzeq : z = ⟨a, hua.symm⟩ := Subtype.ext hza
              exact haK (hzeq ▸ hzK)
            have hK'_ind : H.IsIndepSet K' := by
              intro v₁ hv₁ v₂ hv₂ hne e
              change v₁ ∈ K' at hv₁
              change v₂ ∈ K' at hv₂
              simp only [K', Finset.mem_insert, Finset.mem_image, Finset.mem_erase] at hv₁ hv₂
              rcases hv₁ with rfl | ⟨z₁, ⟨hz₁b, hz₁K⟩, rfl⟩
              · rcases hv₂ with rfl | ⟨z₂, ⟨_, hz₂K⟩, rfl⟩
                · exact hne rfl
                · exact ha_iso z₂ e
              · rcases hv₂ with rfl | ⟨z₂, ⟨hz₂b, hz₂K⟩, rfl⟩
                · exact ha_iso z₁ e.symm
                · have eJ : J'.Adj z₁ z₂ := (hadjJ z₁.val z₂.val).mpr (Or.inl ⟨e, by
                    rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
                    · exact z₁.property h
                    · exact z₂.property h
                    · exact hz₁b (Subtype.ext h)
                    · exact hz₂b (Subtype.ext h)⟩)
                  exact hK.isIndepSet hz₁K hz₂K (fun h => hne (congrArg Subtype.val h)) eJ
            have hb_not : b ∉ K' := by
              simp only [K', Finset.mem_insert, Finset.mem_image, Finset.mem_erase, not_or, not_exists, not_and]
              exact ⟨hab_ne.symm, fun z ⟨hzb, _⟩ h => hzb (Subtype.ext h)⟩
            have hK'_card : K'.card = K.card := by
              rw [Finset.card_insert_of_notMem ha_not,
                Finset.card_image_of_injective _ Subtype.val_injective,
                Finset.card_erase_add_one hbK]
            have hle := hK'_ind.card_le_indepNum
            rw [hK'_card] at hle
            by_contra hge
            have heq : K'.card = H.indepNum := by omega
            exact hb_not (hfb ⟨hK'_ind, heq⟩)
          · let K' : Finset β := K.image Subtype.val
            have hK'_ind : H.IsIndepSet K' := by
              intro v₁ hv₁ v₂ hv₂ hne e
              change v₁ ∈ K' at hv₁
              change v₂ ∈ K' at hv₂
              obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hv₁
              obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hv₂
              have eJ : J'.Adj z₁ z₂ := (hadjJ z₁.val z₂.val).mpr (Or.inl ⟨e, by
                rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩)
                · exact z₁.property h
                · exact z₂.property h
                · have hzeq : z₁ = ⟨b, hub.symm⟩ := Subtype.ext h; exact hbK (hzeq ▸ hz₁)
                · have hzeq : z₂ = ⟨b, hub.symm⟩ := Subtype.ext h; exact hbK (hzeq ▸ hz₂)⟩)
              exact hK.isIndepSet hz₁ hz₂ (fun h => hne (congrArg Subtype.val h)) eJ
            have hb_not : b ∉ K' := by
              simp only [K', Finset.mem_image, not_exists, not_and]
              intro z hz hzb
              have hzeq : z = ⟨b, hub.symm⟩ := Subtype.ext hzb
              exact hbK (hzeq ▸ hz)
            have hK'_card : K'.card = K.card :=
              Finset.card_image_of_injective _ Subtype.val_injective
            have hle := hK'_ind.card_le_indepNum
            rw [hK'_card] at hle
            by_contra hge
            have heq : K'.card = H.indepNum := by omega
            exact hb_not (hfb ⟨hK'_ind, heq⟩)
        rw [hK.card_eq] at hK_lt
        omega
      rcases hu_on with hu1 | hu2 | hu3
      · exact switch_contra p hp hplen hu1 hux huy hforced_y hreach
      · exact hu_ne2 hu2
      · have hp' : p.reverse.length = H.dist y x := by rw [Walk.length_reverse, dist_comm, hp]
        have hu1' : u = p.reverse.getVert 1 := by
          rw [Walk.getVert_reverse]
          simpa [hplen] using hu3
        exact switch_contra p.reverse hp' (by simp [hplen]) hu1' huy hux hforced_x
          (fun hr => hreach hr.symm)

/-- Conjecture 61 for every connected graph of diameter 4. -/
theorem conjecture61_of_diam_four [Nontrivial α] [DecidableRel G.Adj]
    (hG : G.Connected) (hd : G.diam = 4) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  apply real_bound
  rw [hd]
  exact diam_four_core (Fintype.card α) G rfl hG hd

end Wowii61

end
