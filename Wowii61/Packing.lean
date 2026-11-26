module

public import Wowii61.Defs
public import Mathlib.Combinatorics.SimpleGraph.Diam

@[expose] public section

namespace Wowii61

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

omit [DecidableEq α] in
private theorem card_le_forest {s : Finset α} (hs : (G.induce s).IsAcyclic) :
    s.card ≤ largestInducedForestSize G := by
  unfold largestInducedForestSize
  have hb : BddAbove {n | ∃ t : Finset α, (G.induce t).IsAcyclic ∧ t.card = n} :=
    ⟨Fintype.card α, fun _ ⟨t, _, ht⟩ => ht ▸ Finset.card_le_univ t⟩
  exact le_csSup hb ⟨s, hs, rfl⟩

omit [Fintype α] [DecidableEq α] in
private theorem diametral_vertices (hG : G.Connected) :
    ∃ p : ℕ → α, (∀ i < G.diam, G.Adj (p i) (p (i + 1))) ∧
      (∀ i j : ℕ, i ≤ j → j ≤ G.diam → j - i ≤ G.dist (p i) (p j)) := by
  let : Nonempty α := hG.nonempty
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  obtain ⟨w, hw⟩ := hG.exists_walk_length_eq_dist u v
  rw [huv] at hw
  have adj : ∀ i < G.diam, G.Adj (w.getVert i) (w.getVert (i + 1)) :=
    fun i hi => w.adj_getVert_succ (hw ▸ hi)
  refine ⟨w.getVert, adj, ?_⟩
  have upper (i k : ℕ) (hk : i + k ≤ G.diam) :
      G.dist (w.getVert i) (w.getVert (i + k)) ≤ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      have ht := hG.dist_triangle (u := w.getVert i) (v := w.getVert (i + k))
        (w := w.getVert (i + k + 1))
      rw [dist_eq_one_iff_adj.mpr (adj _ (by omega))] at ht
      have := ih (by omega)
      rw [← Nat.add_assoc]
      omega
  intro i j hij hj
  have hi := upper 0 i (by omega)
  have he := upper j (G.diam - j) (by omega)
  simp only [Nat.zero_add, Walk.getVert_zero] at hi
  rw [show j + (G.diam - j) = w.length by omega, Walk.getVert_length] at he
  have h₁ := hG.dist_triangle (u := u) (v := w.getVert i) (w := v)
  have h₂ := hG.dist_triangle (u := w.getVert i) (v := w.getVert j) (w := v)
  omega

private theorem packing (hG : G.Connected) (k : ℕ)
    (hk : 3 ≤ k) (hC : k = 3 → C4Free G) :
    G.indepNum + (G.diam + (k - 1)) / k ≤ largestInducedForestSize G := by
  classical
  obtain ⟨p, hp, hdist⟩ := diametral_vertices hG
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let m := (G.diam + (k - 1)) / k
  have hblock (a : Fin m) : k * (a : ℕ) < G.diam := by
    have hmul := Nat.mul_le_mul_left k (show (a : ℕ) + 1 ≤ m from a.isLt)
    have hm : k * m ≤ G.diam + (k - 1) := by
      dsimp [m]
      rw [Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega
  have pick (a : Fin m) : ∃ i, k * (a : ℕ) ≤ i ∧ i ≤ k * (a : ℕ) + 1 ∧ p i ∉ I := by
    have e := hp _ (hblock a)
    by_cases h : p (k * (a : ℕ)) ∈ I
    · exact ⟨_, by omega, le_rfl, fun h' => hI.isIndepSet h h' e.ne e⟩
    · exact ⟨_, le_rfl, by omega, h⟩
  choose idx hlow hhigh hout using pick
  have hlen (a : Fin m) : idx a ≤ G.diam := by have := hblock a; have := hhigh a; omega
  have hgap {a b : Fin m} (hab : a < b) : idx a + (k - 1) ≤ idx b := by
    have := Nat.mul_le_mul_left k (show (a : ℕ) + 1 ≤ (b : ℕ) from hab)
    rw [Nat.mul_add, Nat.mul_one] at this
    have := hhigh a
    have := hlow b
    omega
  have hfar {a b : Fin m} (hab : a < b) : k - 1 ≤ G.dist (p (idx a)) (p (idx b)) := by
    have hg := hgap hab
    have hd := hdist _ _ (by omega : idx a ≤ idx b) (hlen b)
    omega
  have hinj : Function.Injective (fun a : Fin m => p (idx a)) := by
    intro a b he
    rcases lt_trichotomy a b with h | h | h
    · have := hfar h
      simp [he] at this
      omega
    · exact h
    · have := hfar h
      simp [← he] at this
      omega
  let S : Finset α := Finset.univ.image (fun a : Fin m => p (idx a))
  have hS (x : α) : x ∈ S ↔ ∃ a : Fin m, p (idx a) = x := by simp [S]
  have hdisj : Disjoint I S := Finset.disjoint_left.mpr fun x hx hy => by
    obtain ⟨a, rfl⟩ := (hS x).mp hy
    exact hout a hx
  have hind (a b : Fin m) : ¬G.Adj (p (idx a)) (p (idx b)) := by
    intro e
    rcases lt_trichotomy a b with h | rfl | h
    · have := hfar h
      rw [dist_eq_one_iff_adj.mpr e] at this
      omega
    · exact e.ne rfl
    · have := hfar h
      rw [dist_eq_one_iff_adj.mpr e.symm] at this
      omega
  let U := I ∪ S
  have classify (x : U) : (x : α) ∈ I ∨ ∃ a : Fin m, p (idx a) = (x : α) := by
    simpa only [U, Finset.mem_coe, Finset.mem_union, hS] using x.property
  have fromI {x y : U} (e : (G.induce U).Adj x y) (hx : (x : α) ∈ I) :
      ∃ a : Fin m, p (idx a) = (y : α) := by
    rcases classify y with hy | hy
    · exact (hI.isIndepSet hx hy (show G.Adj x.val y.val from e).ne e).elim
    · exact hy
  have fromS {x y : U} (e : (G.induce U).Adj x y) {a : Fin m}
      (hx : p (idx a) = (x : α)) : (y : α) ∈ I := by
    rcases classify y with hy | ⟨b, hb⟩
    · exact hy
    · exact (hind a b (hx.symm ▸ hb.symm ▸ e : G.Adj (p (idx a)) (p (idx b)))).elim
  have acyclic : (G.induce U).IsAcyclic := by
    intro v c hc
    let onCycle (a : ℕ) := ∃ (ha : a < m) (x : U), x ∈ c.support ∧ p (idx ⟨a, ha⟩) = x.val
    have existsOnCycle : ∃ a, onCycle a := by
      have hl := hc.three_le_length
      rcases classify v with hv | ⟨a, ha⟩
      · obtain ⟨a, ha⟩ := fromI (c.adj_getVert_succ (i := 0) (by omega))
          (by simpa using hv)
        exact ⟨a, a.isLt, c.getVert 1, c.getVert_mem_support _, ha⟩
      · exact ⟨a, a.isLt, v, c.start_mem_support, ha⟩
    obtain ⟨ha, x, hx, he⟩ := Nat.find_spec existsOnCycle
    let a : Fin m := ⟨Nat.find existsOnCycle, ha⟩
    change p (idx a) = x.val at he
    let q := c.rotate x hx
    have hq : q.IsCycle := hc.rotate hx
    have hl := hq.three_le_length
    have edge₁ : (G.induce U).Adj x (q.getVert 1) := by
      simpa using q.adj_getVert_succ (i := 0) (by omega)
    have edge₂ := q.adj_getVert_succ (i := 1) (by omega)
    have edge₃ : (G.induce U).Adj (q.getVert (q.length - 1)) x := by
      simpa [show q.length - 1 + 1 = q.length by omega] using
        q.adj_getVert_succ (i := q.length - 1) (by omega)
    have edge₄ : (G.induce U).Adj (q.getVert (q.length - 2)) (q.getVert (q.length - 1)) := by
      simpa only [show q.length - 2 + 1 = q.length - 1 by omega] using
        q.adj_getVert_succ (i := q.length - 2) (by omega)
    obtain ⟨b, hb⟩ := fromI edge₂ (fromS edge₁ he)
    obtain ⟨d, hd⟩ := fromI edge₄.symm (fromS edge₃.symm he)
    have later {j : ℕ} (hj : 0 < j) (hj' : j < q.length) {t : Fin m}
        (ht : p (idx t) = (q.getVert j).val) : a < t := by
      have ht₀ : onCycle t := ⟨t.isLt, q.getVert j,
        (c.mem_support_rotate_iff x hx).mp (q.getVert_mem_support _), ht⟩
      have hle : a ≤ t := Nat.find_min' existsOnCycle ht₀
      refine lt_of_le_of_ne hle fun eq => ?_
      subst t
      have hv : q.getVert j = q.getVert 0 := Subtype.ext (by simpa using ht.symm.trans he)
      have := hq.getVert_injOn' (by change j ≤ q.length - 1; omega)
        (by change 0 ≤ q.length - 1; omega) hv
      omega
    have hab := later (j := 2) (by omega) (by omega) hb
    have had := later (j := q.length - 2) (by omega) (by omega) hd
    have close {t : Fin m} {y : U} (ht : p (idx t) = y.val)
        {z : U} (e : (G.induce U).Adj x z) (e' : (G.induce U).Adj z y) :
        G.dist (p (idx a)) (p (idx t)) ≤ 2 := by
      rw [he, ht]
      exact G.dist_le (.cons e (.cons e' .nil))
    have cb := close hb edge₁ edge₂
    have cd := close hd edge₃.symm edge₄.symm
    have fb := hfar hab
    have hk₃ : k = 3 := by omega
    have ib := hgap hab
    have id := hgap had
    have db := hdist (idx a) (idx b) (by omega) (hlen b)
    have dd := hdist (idx a) (idx d) (by omega) (hlen d)
    have eqIdx : idx b = idx d := by omega
    have heq : b = d := hinj (congrArg p eqIdx)
    subst d
    have hne : (q.getVert 1).val ≠ (q.getVert (q.length - 1)).val := by
      intro hv
      have := hq.getVert_injOn' (by change 1 ≤ q.length - 1; omega)
        (by change q.length - 1 ≤ q.length - 1; omega) (Subtype.ext hv)
      omega
    have chord := hC hk₃ _ _ _ _
      (fun h => (ne_of_lt hab) (hinj (he.trans (h.trans hb.symm)))) hne
      edge₁ edge₂ (hb.symm.trans hd ▸ edge₄) edge₃
    rcases chord with e | e
    · exact hind a b (he.symm ▸ hb.symm ▸ e)
    · exact hI.isIndepSet (fromS edge₁ he) (fromS edge₃.symm he) hne e
  have hcard : S.card = m := by
    simp [S, Finset.card_image_of_injective _ hinj]
  have bound := card_le_forest acyclic
  rwa [show U.card = G.indepNum + m by
    rw [Finset.card_union_of_disjoint hdisj, hI.card_eq, hcard]] at bound

/-- Picking a vertex outside a maximum independent set in each fourth path edge
gives the induced-forest bound for arbitrary connected graphs. -/
theorem forest_ge_indep_add_ceil_diam_div_four [Nontrivial α] [DecidableRel G.Adj]
    (hG : G.Connected) :
    G.indepNum + (G.diam + 3) / 4 ≤ largestInducedForestSize G :=
  packing hG 4 (by decide) (fun h => by omega)

/-- Spacing the selected path vertices by at least two suffices when induced
four-cycles are forbidden. -/
theorem forest_ge_indep_add_ceil_diam_div_three_of_C4Free (hG : G.Connected) (hC : C4Free G) :
    G.indepNum + (G.diam + 2) / 3 ≤ largestInducedForestSize G :=
  packing hG 3 (by decide) (fun _ => hC)

end Wowii61

end
