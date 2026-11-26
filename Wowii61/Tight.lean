module

public import Wowii61.Depth

@[expose] public section

namespace Wowii61

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- An independent set and a disjoint set of pairwise distant vertices induce a forest.
Reachability is needed because `dist` takes the value zero across components. -/
theorem forest_add_distant [DecidableRel G.Adj] {I S : Finset V}
    (hI : G.IsIndepSet I) (hdisj : Disjoint I S)
    (hfar : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 3 ≤ G.dist a b) :
    I.card + S.card ≤ largestInducedForestSize G := by
  classical
  let U := I ∪ S
  have classify (x : U) : x.val ∈ I ∨ x.val ∈ S :=
    Finset.mem_union.mp x.property
  have outside {x y : U} (hx : x.val ∈ I) (he : (G.induce U).Adj x y) :
      y.val ∈ S := by
    rcases classify y with hy | hy
    · exact (hI hx hy (show G.Adj x.val y.val from he).ne he).elim
    · exact hy
  have inside {x y : U} (hx : x.val ∈ S) (he : (G.induce U).Adj x y) :
      y.val ∈ I := by
    rcases classify y with hy | hy
    · exact hy
    · have h := hfar _ hx _ hy (show G.Adj x.val y.val from he).ne
      rw [dist_eq_one_iff_adj.mpr (show G.Adj x.val y.val from he)] at h
      omega
  have acyclic : (G.induce U).IsAcyclic := by
    intro x c hc
    have ⟨y, hy, hyI⟩ : ∃ y : U, y ∈ c.support ∧ y.val ∈ I := by
      rcases classify x with hx | hx
      · exact ⟨x, c.start_mem_support, hx⟩
      · have hl := hc.three_le_length
        have he : (G.induce U).Adj x (c.getVert 1) := by
          simpa using c.adj_getVert_succ (i := 0) (by omega)
        exact ⟨_, c.getVert_mem_support _, inside hx he⟩
    let q := c.rotate y hy
    have hq : q.IsCycle := hc.rotate hy
    have hl := hq.three_le_length
    have h₁ : (G.induce U).Adj y (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) (by omega)
    have h₂ : (G.induce U).Adj y (q.getVert (q.length - 1)) := by
      apply Adj.symm
      simpa [show q.length - 1 + 1 = q.length by omega] using
        q.adj_getVert_succ (i := q.length - 1) (by omega)
    have hne : (q.getVert 1).val ≠ (q.getVert (q.length - 1)).val := by
      intro e
      have := hq.getVert_injOn' (by change 1 ≤ q.length - 1; omega)
        (by change q.length - 1 ≤ q.length - 1; omega) (Subtype.ext e)
      omega
    have hf := hfar _ (outside hyI h₁) _ (outside hyI h₂) hne
    have hpath : G.dist (q.getVert 1).val (q.getVert (q.length - 1)).val ≤ 2 :=
      G.dist_le (.cons h₁.symm (.cons h₂ .nil))
    omega
  unfold largestInducedForestSize
  exact Finset.card_union_of_disjoint hdisj ▸ le_csSup
    ⟨Fintype.card V, fun _ ⟨T, _, ht⟩ => ht ▸ Finset.card_le_univ T⟩
    ⟨U, acyclic, rfl⟩

/-- If a length-`4t` geodesic attains the forest packing bound, every maximum
independent set contains each vertex in the distance layers numbered `4i` from
its initial endpoint, for `0 ≤ i ≤ t`. -/
theorem mem_indep_of_tight_geodesic_layer [DecidableRel G.Adj] (hG : G.Connected)
    {x y v : V} {t i : ℕ} (p : G.Walk x y) (hp : p.length = G.dist x y)
    (hlen : p.length = 4 * t) (_hi : i ≤ t) (hv : G.dist x v = 4 * i)
    (hf : largestInducedForestSize G ≤ G.indepNum + t)
    {I : Finset V} (hI : G.IsNIndepSet G.indepNum I) : v ∈ I := by
  classical
  by_contra hvI
  let start (j : Fin t) : ℕ := if (j : ℕ) < i then 4 * (j : ℕ) else 4 * (j : ℕ) + 3
  have hstart (j : Fin t) : start j < p.length := by
    have := j.isLt
    dsimp [start]
    split <;> omega
  have pick (j : Fin t) : ∃ k, start j ≤ k ∧ k ≤ start j + 1 ∧ p.getVert k ∉ I := by
    have he := p.adj_getVert_succ (hstart j)
    by_cases h : p.getVert (start j) ∈ I
    · exact ⟨_, by omega, le_rfl, fun h' => hI.isIndepSet h h' he.ne he⟩
    · exact ⟨_, le_rfl, by omega, h⟩
  choose k hklo hkhi hkI using pick
  have hklen (j : Fin t) : k j ≤ p.length := by
    have := hkhi j
    have := hstart j
    omega
  have hgap {a b : Fin t} (hab : a < b) : k a + 3 ≤ k b := by
    have ha := hkhi a
    have hb := hklo b
    change a.val < b.val at hab
    dsimp [start] at ha hb
    split at ha <;> split at hb <;> omega
  have hdist {a b : Fin t} (hab : a < b) : 3 ≤ G.dist (p.getVert (k a)) (p.getVert (k b)) := by
    have h := hgap hab
    rw [shortestWalk_dist p hp _ _ (by omega) (hklen b)]
    omega
  have hradial (j : Fin t) : G.dist x (p.getVert (k j)) = k j := by
    simpa using shortestWalk_dist p hp 0 (k j) (Nat.zero_le _) (hklen j)
  have hfar (j : Fin t) : 3 ≤ G.dist v (p.getVert (k j)) := by
    have h₁ := hG.dist_triangle (u := x) (v := v) (w := p.getVert (k j))
    have h₂ := hG.dist_triangle (u := x) (v := p.getVert (k j)) (w := v)
    rw [hv, hradial] at h₁ h₂
    rw [dist_comm (u := p.getVert (k j)) (v := v)] at h₂
    have ha := hkhi j
    have hb := hklo j
    dsimp [start] at ha hb
    split at ha <;> split at hb <;> omega
  have hinj : Function.Injective (fun j : Fin t => p.getVert (k j)) := by
    intro a b e
    change p.getVert (k a) = p.getVert (k b) at e
    rcases lt_trichotomy a b with h | h | h
    · have hd := hdist h
      rw [e, dist_self] at hd
      omega
    · exact h
    · have hd := hdist h
      rw [e, dist_self] at hd
      omega
  let T : Finset V := Finset.univ.image (fun j : Fin t => p.getVert (k j))
  have hT (w : V) : w ∈ T ↔ ∃ j : Fin t, p.getVert (k j) = w := by simp [T]
  have hvT : v ∉ T := by
    intro h
    obtain ⟨j, e⟩ := (hT v).mp h
    have hd := hfar j
    rw [e, dist_self] at hd
    omega
  have hc : T.card = t := by simp [T, Finset.card_image_of_injective _ hinj]
  have hdisj : Disjoint I (insert v T) := Finset.disjoint_left.mpr fun w hw hw' => by
    rcases Finset.mem_insert.mp hw' with rfl | h
    · exact hvI hw
    · obtain ⟨j, rfl⟩ := (hT w).mp h
      exact hkI j hw
  have hseparate (a b : V) (ha : a ∈ insert v T) (hb : b ∈ insert v T) (hne : a ≠ b) :
      3 ≤ G.dist a b := by
    by_cases hva : a = v
    · subst a
      obtain ⟨j, e⟩ := (hT b).mp ((Finset.mem_insert.mp hb).resolve_left (Ne.symm hne))
      rw [← e]
      exact hfar j
    by_cases hvb : b = v
    · subst b
      obtain ⟨j, e⟩ := (hT a).mp ((Finset.mem_insert.mp ha).resolve_left hne)
      rw [← e, dist_comm]
      exact hfar j
    obtain ⟨j, e⟩ := (hT a).mp ((Finset.mem_insert.mp ha).resolve_left hva)
    obtain ⟨l, e'⟩ := (hT b).mp ((Finset.mem_insert.mp hb).resolve_left hvb)
    rw [← e, ← e']
    rcases lt_trichotomy j l with h | rfl | h
    · exact hdist h
    · exact (hne (e.symm.trans e')).elim
    · rw [dist_comm]
      exact hdist h
  have hpack := forest_add_distant hI.isIndepSet hdisj (fun a ha b hb => hseparate a b ha hb)
  rw [Finset.card_insert_of_notMem hvT, hc, hI.card_eq] at hpack
  omega

/-- A maximum-degree vertex present in every maximum independent set forces a strict
gap between the residue and the independence number. -/
theorem residue_lt_indepNum_of_forced_max [DecidableRel G.Adj] (v : V)
    (hpositive : 0 < G.degree v) (hmax : ∀ w, G.degree w ≤ G.degree v)
    (hforced : ∀ I : Finset V, G.IsNIndepSet G.indepNum I → v ∈ I) :
    residue G < G.indepNum := by
  classical
  by_contra! h
  let H := G.induce ({v}ᶜ : Set V)
  have hdel : residue G ≤ residue H := residue_le_delete_max G v hpositive hmax
  have hres := residue_le_indepNum H
  obtain ⟨I, hI⟩ := H.exists_isNIndepSet_indepNum
  let J := I.map (Function.Embedding.subtype fun w => w ∈ ({v}ᶜ : Set V))
  have hJ : G.IsIndepSet (J : Set V) := by
    intro a ha b hb hn he
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
    exact hI.isIndepSet ha' hb' (fun e => hn (congrArg Subtype.val e)) he
  have hcard : J.card = H.indepNum := by simpa [J] using hI.card_eq
  have hle := hJ.card_le_indepNum
  have hmem := hforced J ⟨hJ, by omega⟩
  obtain ⟨w, _, hw⟩ := Finset.mem_map.mp hmem
  exact w.property (show w.val ∈ ({v} : Set V) from hw)

end Wowii61

end
