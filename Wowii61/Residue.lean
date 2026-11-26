module

public import Wowii61.Packing
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Filter
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

@[expose] public section

namespace Wowii61

/-!
The residue comparison uses total excess above integer thresholds. For a multiset
of degrees with excess function `E`, decrementing the `k` largest entries changes
the excess at `t` to `max (E t - k) (E (t + 1))`. This computes two consecutive
reductions in either order and gives the comparisons needed when a unit transfer
changes the maximum degree.

Graphicality is preserved by moving an edge for a unit transfer, and by
degree-preserving switches for Havel?Hakimi. Deleting a maximum-degree vertex
in the original graph gives a degree multiset that majorizes the reduction.
-/

open SimpleGraph

private abbrev Seq := Multiset ℕ

private def sorted (s : Seq) : List ℕ := s.sort (· ≥ ·)

private theorem sorted_pairwise (s : Seq) : (sorted s).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _

@[simp] private theorem coe_sorted (s : Seq) : (↑(sorted s) : Seq) = s :=
  Multiset.sort_eq _ _

private theorem sorted_coe {l : List ℕ} (h : l.Pairwise (· ≥ ·)) :
    sorted (↑l : Seq) = l :=
  (Multiset.coe_eq_coe.mp (coe_sorted ↑l)).eq_of_pairwise' (sorted_pairwise _) h

/-- The total excess of the entries over the threshold `t`. -/
private def excess (s : Seq) (t : ℕ) : ℕ := (s.map (· - t)).sum

private def above (s : Seq) (t : ℕ) : ℕ := (s.filter (t < ·)).card

@[simp] private theorem excess_cons (a : ℕ) (s : Seq) (t : ℕ) :
    excess (a ::ₘ s) t = excess s t + (a - t) := by simp [excess, Nat.add_comm]

@[simp] private theorem above_cons (a : ℕ) (s : Seq) (t : ℕ) :
    above (a ::ₘ s) t = above s t + if t < a then 1 else 0 := by
  by_cases h : t < a <;> simp [above, h]

private theorem excess_succ (s : Seq) (t : ℕ) :
    excess s t = excess s (t + 1) + above s t := by
  induction s using Multiset.induction_on with
  | empty => simp [excess, above]
  | cons a s ih => simp only [excess_cons, above_cons]; split <;> omega

private theorem excess_zero_iff (s : Seq) (t : ℕ) :
    excess s t = 0 ↔ ∀ a ∈ s, a ≤ t := by
  induction s using Multiset.induction_on with
  | empty => simp [excess]
  | cons a s ih => simp [ih, or_imp, forall_and, and_comm, Nat.sub_eq_zero_iff_le]

private theorem above_eq_zero_iff (s : Seq) (t : ℕ) :
    above s t = 0 ↔ ∀ a ∈ s, a ≤ t := by
  simp [above, Multiset.filter_eq_nil]

private theorem above_count_succ (s : Seq) (t : ℕ) :
    above s t = above s (t + 1) + s.count (t + 1) := by
  induction s using Multiset.induction_on with
  | empty => simp [above]
  | cons a s ih =>
    simp only [above_cons, Multiset.count_cons]
    split <;> split <;> split <;> omega

private theorem card_above_zero (s : Seq) : s.card = above s 0 + s.count 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [above]
  | cons a s ih =>
    simp only [above_cons, Multiset.count_cons, Multiset.card_cons]
    split <;> split <;> omega

private theorem eq_of_excess {s q : Seq} (hc : s.card = q.card)
    (he : ∀ t, excess s t = excess q t) : s = q := by
  have ha (t : ℕ) : above s t = above q t := by
    have hs := excess_succ s t
    have hq := excess_succ q t
    rw [he t, he (t+1)] at hs
    omega
  apply Multiset.ext.mpr
  intro t
  cases t with
  | zero => have := card_above_zero s; have := card_above_zero q; have := ha 0; omega
  | succ t =>
    have := above_count_succ s t
    have := above_count_succ q t
    have := ha t
    have := ha (t+1)
    omega

private def rawReduce (k : ℕ) (l : List ℕ) : List ℕ :=
  (l.take k).map (· - 1) ++ l.drop k

private def reduce (k : ℕ) (s : Seq) : Seq := ↑(rawReduce k (sorted s))

@[simp] private theorem card_reduce (k : ℕ) (s : Seq) :
    (reduce k s).card = s.card := by
  unfold reduce rawReduce
  simp only [Multiset.coe_card, List.length_append, List.length_map, List.length_take,
    List.length_drop, ← Multiset.coe_card (sorted s), coe_sorted]
  omega

private theorem excess_rawReduce (l : List ℕ) (hs : l.Pairwise (· ≥ ·)) (k t : ℕ) :
    excess (↑(rawReduce k l)) t =
      max (excess (↑l) t - k) (excess (↑l) (t + 1)) := by
  induction l generalizing k with
  | nil => simp [rawReduce, excess]
  | cons a l ih =>
    cases k with
    | zero =>
      simp only [rawReduce, List.take_zero, List.map_nil, List.drop_zero, List.nil_append, Nat.sub_zero]
      have := excess_succ (↑(a :: l)) t
      omega
    | succ k =>
      change excess ((a - 1) ::ₘ (↑(rawReduce k l) : Seq)) t =
        max (excess (a ::ₘ (↑l : Seq)) t - (k + 1)) (excess (a ::ₘ (↑l : Seq)) (t + 1))
      simp only [excess_cons, ih (List.pairwise_cons.mp hs).2]
      by_cases ht : a ≤ t
      · have hz : ∀ b ∈ (↑l : Seq), b ≤ t :=
          fun b hb => ((List.pairwise_cons.mp hs).1 b hb).trans ht
        have h₁ := (excess_zero_iff _ _).mpr hz
        have h₂ := (excess_zero_iff _ (t+1)).mpr (fun b hb => (hz b hb).trans (by omega))
        omega
      · omega

private theorem excess_reduce (k : ℕ) (s : Seq) (t : ℕ) :
    excess (reduce k s) t = max (excess s t - k) (excess s (t + 1)) := by
  simpa only [reduce, coe_sorted] using excess_rawReduce (sorted s) (sorted_pairwise s) k t

private theorem excess_reduce_reduce (j k : ℕ) (s : Seq) (t : ℕ) :
    excess (reduce j (reduce k s)) t =
      max (max (excess s t - (j + k)) (excess s (t + 1) - min j k))
        (excess s (t + 2)) := by
  simp only [excess_reduce, Nat.add_assoc, show (1 : ℕ) + 1 = 2 by decide]
  omega

private theorem reduce_comm (j k : ℕ) (s : Seq) :
    reduce j (reduce k s) = reduce k (reduce j s) := by
  apply eq_of_excess (by simp)
  intro t
  simp [excess_reduce_reduce, Nat.add_comm, min_comm]

private theorem excess_reduce_le (k : ℕ) {s q : Seq}
    (h : ∀ t, excess s t ≤ excess q t) (t : ℕ) :
    excess (reduce k s) t ≤ excess (reduce k q) t := by
  rw [excess_reduce, excess_reduce]
  exact max_le_max (Nat.sub_le_sub_right (h t) _) (h (t+1))

private theorem excess_reduce_exact (k : ℕ) {s : Seq} (hk : k ≤ above s 0) :
    excess (reduce k s) 0 + k = excess s 0 := by
  rw [excess_reduce]
  have := excess_succ s 0
  omega

private theorem bound_reduce {k B : ℕ} {s : Seq} (h : ∀ a ∈ s, a ≤ B) :
    ∀ a ∈ reduce k s, a ≤ B := by
  apply (excess_zero_iff _ _).mp
  rw [excess_reduce, (excess_zero_iff _ _).mpr h,
    (excess_zero_iff _ (B+1)).mpr (fun a ha => (h a ha).trans (by omega))]
  simp

private theorem excess_cons_succ (a : ℕ) (s : Seq) (t : ℕ) :
    excess ((a + 1) ::ₘ s) t = excess (a ::ₘ s) t + if t ≤ a then 1 else 0 := by
  simp only [excess_cons]
  split <;> omega

private theorem bound_reduce_of_above {k B : ℕ} {s : Seq}
    (h : ∀ a ∈ s, a ≤ B + 1) (hk : above s B ≤ k) :
    ∀ a ∈ reduce k s, a ≤ B := by
  apply (excess_zero_iff _ _).mp
  rw [excess_reduce, (excess_zero_iff _ _).mpr h]
  have := excess_succ s B
  have := (excess_zero_iff _ _).mpr h
  omega

private def dominates (s q : Seq) : Prop :=
  s.card = q.card ∧ excess s 0 = excess q 0 ∧ ∀ t, excess q t ≤ excess s t

private theorem le_above_of_threshold {s : Seq} {t u : ℕ} (h : t ≤ u) :
    above s u ≤ above s t :=
  by
  apply Multiset.card_le_card
  exact Multiset.monotone_filter_right _ (fun _ h' => lt_of_le_of_lt h h')

private theorem split_max {a : ℕ} {s : Seq} (h : ∀ b ∈ s, b ≤ a) :
    sorted (a ::ₘ s) = a :: sorted s := by
  have hp : (a :: sorted s).Pairwise (· ≥ ·) := List.pairwise_cons.mpr
    ⟨fun b hb => h b (by rw [← coe_sorted s]; exact hb), sorted_pairwise _⟩
  simpa only [show (↑(a :: sorted s) : Seq) = a ::ₘ (↑(sorted s) : Seq) from rfl, coe_sorted]
    using sorted_coe hp

private theorem cons_erase {s : Seq} {a : ℕ} (h : a ∈ s) : a ::ₘ s.erase a = s :=
  Multiset.cons_erase h

private theorem reduce_cons_selected {k a : ℕ} {s : Seq} (h : ∀ b ∈ s, b ≤ a) :
    reduce (k+1) (a ::ₘ s) = (a-1) ::ₘ reduce k s := by
  rw [reduce, split_max h]
  rfl

private theorem reduce_cons_unselected {k a : ℕ} {s : Seq} (ha : 0 < a)
    (hk : k ≤ above s (a-1)) :
    reduce k (a ::ₘ s) = a ::ₘ reduce k s := by
  apply eq_of_excess (by simp)
  intro t
  simp only [excess_reduce, excess_cons]
  by_cases ht : a ≤ t
  · simp [Nat.sub_eq_zero_of_le ht, Nat.sub_eq_zero_of_le (by omega : a ≤ t+1)]
  · have h := hk.trans (le_above_of_threshold (s := s) (show t ≤ a-1 by omega))
    have := excess_succ s t
    omega

private def step (s : Seq) : Seq :=
  match sorted s with
  | [] => 0
  | a :: l => reduce a (↑l)

private theorem step_cons {a : ℕ} {s : Seq} (h : ∀ b ∈ s, b ≤ a) :
    step (a ::ₘ s) = reduce a s := by
  simp [step, split_max h]

private def seqResidue (s : Seq) : ℕ := residueAux (sorted s)

private theorem seqResidue_step {a : ℕ} {s : Seq} (ha : 0 < a) (h : ∀ b ∈ s, b ≤ a) :
    seqResidue (a ::ₘ s) = seqResidue (step (a ::ₘ s)) := by
  cases a with
  | zero => omega
  | succ a =>
    rw [step_cons h, seqResidue, split_max h, residueAux.eq_3 _ _ (by omega)]
    unfold seqResidue
    have he (l : List ℕ) : sorted (↑l : Seq) = l.mergeSort (· ≥ ·) :=
      ((Multiset.coe_eq_coe.mp (coe_sorted ↑l)).trans
        (List.mergeSort_perm l (· ≥ ·)).symm).eq_of_pairwise'
          (sorted_pairwise _) (List.pairwise_mergeSort' _ _)
    simp [havelHakimiStep, reduce, rawReduce, he]

private theorem seqResidue_le_card (s : Seq) : seqResidue s ≤ s.card := by
  have aux (l : List ℕ) : residueAux l ≤ l.length := by
    induction hl : l.length using Nat.strong_induction_on generalizing l with
    | ind n ih =>
      cases l with
      | nil => simp [residueAux]
      | cons a l =>
        cases a with
        | zero => simpa [residueAux, Nat.add_comm] using hl.le
        | succ a =>
          have hn : l.length < n := by simp only [List.length_cons] at hl; omega
          rw [residueAux.eq_3 _ _ (by omega)]
          have hr := ih _ (by rwa [havelHakimiStep_length_cons]) (havelHakimiStep ((a+1) :: l)) rfl
          rw [havelHakimiStep_length_cons] at hr
          exact hr.trans hn.le
  simpa only [seqResidue, ← Multiset.coe_card (sorted s), coe_sorted] using aux (sorted s)

private theorem seqResidue_of_zero {s : Seq} (h : excess s 0 = 0) :
    seqResidue s = s.card := by
  have hc : (sorted s).length = s.card := congrArg Multiset.card (coe_sorted s)
  cases he : sorted s with
  | nil => simp [seqResidue, he, residueAux] at *; omega
  | cons a l =>
    have hm : a ∈ s := by
      rw [← coe_sorted s, he]
      simp
    have haz := (excess_zero_iff _ _).mp h a hm
    have ha : a = 0 := by omega
    simp [seqResidue, he, ha, residueAux] at *
    omega

private theorem exists_max_cons {s : Seq} (h : s ≠ 0) :
    ∃ a r, s = a ::ₘ r ∧ ∀ b ∈ r, b ≤ a := by
  cases he : sorted s with
  | nil => exact (h ((coe_sorted s).symm.trans (congrArg (fun l : List ℕ => (↑l : Seq)) he))).elim
  | cons a l =>
    refine ⟨a, ↑l, ?_, ?_⟩
    · exact (coe_sorted s).symm.trans (congrArg (fun l : List ℕ => (↑l : Seq)) he)
    · have hp := sorted_pairwise s
      rw [he, List.pairwise_cons] at hp
      exact hp.1

private theorem count_pos_of_excess_gap {p q : Seq} {t : ℕ}
    (hc : p.card = q.card) (ht : excess p t = excess q t)
    (hu : excess q (t+1) < excess p (t+1))
    (hl : ∀ u, excess q u ≤ excess p u) : t ∈ p := by
  apply Multiset.count_pos.mp
  have h₁ := excess_succ p t
  have h₂ := excess_succ q t
  cases t with
  | zero =>
    have := card_above_zero p
    have := card_above_zero q
    omega
  | succ t =>
    have := excess_succ p t
    have := excess_succ q t
    have := above_count_succ p t
    have := above_count_succ q t
    have := hl t
    omega

private theorem count_pos_end_gap {p q : Seq} {t : ℕ}
    (ht : excess p (t+1) = excess q (t+1))
    (hl : excess q t < excess p t)
    (hu : excess q (t+2) ≤ excess p (t+2)) : t+1 ∈ p := by
  apply Multiset.count_pos.mp
  have := excess_succ p t
  have := excess_succ q t
  have := excess_succ p (t+1)
  have := excess_succ q (t+1)
  have := above_count_succ p t
  have := above_count_succ q t
  simp only [Nat.add_assoc, show (1 : ℕ) + 1 = 2 by decide] at *
  omega

private def squareSum (s : Seq) : ℕ := (s.map fun a => a*a).sum

/-- A strict majorization step can be factored through a balancing unit transfer.
The first interval of strict excess inequalities supplies the two entries. -/
private theorem transfer_dominates {p q : Seq} (hd : dominates p q) (hne : p ≠ q) :
    ∃ a b r, p = a ::ₘ b ::ₘ r ∧ b+2 ≤ a ∧
      dominates ((a-1) ::ₘ (b+1) ::ₘ r) q ∧
      squareSum ((a-1) ::ₘ (b+1) ::ₘ r) < squareSum p := by
  have e : ∃ t, excess q t < excess p t := by
    by_contra! h
    exact hne (eq_of_excess hd.1 fun t => le_antisymm (h t) (hd.2.2 t))
  let first := Nat.find e
  have hf : excess q first < excess p first := Nat.find_spec e
  have hfpos : first ≠ 0 := fun h => by rw [h, hd.2.1] at hf; omega
  let b := first-1
  have hb : b+1 = first := by dsimp [b]; omega
  have hbEq : excess p b = excess q b := by
    apply le_antisymm _ (hd.2.2 b)
    exact Nat.le_of_not_gt (Nat.find_min e (show b < first by omega))
  have hbMem : b ∈ p :=
    count_pos_of_excess_gap hd.1 hbEq (hb ▸ hf) hd.2.2
  have e' : ∃ a, first ≤ a ∧ excess p a = excess q a := by
    refine ⟨max first (max (excess p 0) (excess q 0)), le_max_left .., ?_⟩
    have bound (s : Seq) {a : ℕ} (ha : a ∈ s) : a ≤ excess s 0 := by
      rw [← cons_erase ha, excess_cons]
      omega
    have hp := (excess_zero_iff p (max first (max (excess p 0) (excess q 0)))).mpr fun a ha => (bound p ha).trans (by omega)
    have hq := (excess_zero_iff q (max first (max (excess p 0) (excess q 0)))).mpr fun a ha => (bound q ha).trans (by omega)
    exact hp.trans hq.symm
  let a := Nat.find e'
  have hs' : first ≤ a ∧ excess p a = excess q a := Nat.find_spec e'
  obtain ⟨ha, haEq⟩ := hs'
  have hfa : first < a := lt_of_le_of_ne ha (fun eq => (ne_of_gt hf) (eq ▸ haEq))
  have hgap (t : ℕ) (ht : first ≤ t) (hta : t < a) : excess q t < excess p t := by
    have := Nat.find_min e' hta
    have := hd.2.2 t
    omega
  have haMem : a ∈ p := by
    have haa : a-1+1 = a := by omega
    simpa only [haa, show a-1+2 = a+1 by omega] using
      count_pos_end_gap (t := a-1) (by rwa [haa]) (hgap _ (by omega) (by omega))
        (by convert hd.2.2 (a+1) using 2 <;> omega)
  have haRem : a ∈ p.erase b := by
    rw [← cons_erase hbMem] at haMem
    exact (Multiset.mem_cons.mp haMem).resolve_left (by omega)
  let r := (p.erase b).erase a
  have hp : p = a ::ₘ b ::ₘ r := by
    have e₁ : a ::ₘ r = p.erase b := cons_erase haRem
    rw [Multiset.cons_swap, e₁, cons_erase hbMem]
  refine ⟨a, b, r, hp, by omega, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hd.1, hp]; simp
  · rw [← hd.2.1, hp]; simp; omega
  · intro t
    have hqt := hd.2.2 t
    rw [hp] at hqt
    by_cases ht : first ≤ t ∧ t < a
    · have hh := hgap t ht.1 ht.2
      rw [hp] at hh
      simp only [excess_cons] at hh ⊢
      omega
    · simp only [excess_cons] at hqt ⊢
      omega
  · rw [hp]
    simp only [squareSum, Multiset.map_cons, Multiset.sum_cons]
    have he : a = (a-1)+1 := by omega
    have hs : (a-1)*(a-1) + (b+1)*(b+1) < a*a + b*b := by
      have hh : b < a-1 := by omega
      nlinarith
    omega

section Graphical

variable {V : Type*} [DecidableEq V]

private noncomputable def neighbors (H : SimpleGraph V) (S : Finset V) (x : V) : Finset V :=
  open Classical in S.filter (H.Adj x)

omit [DecidableEq V] in
private theorem mem_neighbors {H : SimpleGraph V} {S : Finset V} {x z : V} :
    z ∈ neighbors H S x ↔ z ∈ S ∧ H.Adj x z := by
  classical
  simp [neighbors]

private noncomputable def deg (H : SimpleGraph V) (S : Finset V) (x : V) : ℕ :=
  (neighbors H S x).card

private noncomputable def entries (H : SimpleGraph V) (S T : Finset V) : Seq :=
  T.val.map (deg H S)

omit [DecidableEq V] in
@[simp] private theorem card_entries (H : SimpleGraph V) (S T : Finset V) :
    (entries H S T).card = T.card := Multiset.card_map _ _

private theorem entries_erase (H : SimpleGraph V) (S T : Finset V) {x : V} (hx : x ∈ T) :
    entries H S T = deg H S x ::ₘ entries H S (T.erase x) := by
  conv_lhs => rw [← Finset.insert_erase hx]
  simp only [entries, Finset.insert_val_of_notMem (Finset.notMem_erase x T), Multiset.map_cons]

omit [DecidableEq V] in
private theorem mem_entries {H : SimpleGraph V} {S T : Finset V} {d : ℕ} :
    d ∈ entries H S T ↔ ∃ x ∈ T, deg H S x = d := Multiset.mem_map

omit [DecidableEq V] in
private theorem entries_congr {H J : SimpleGraph V} {S T : Finset V}
    (h : ∀ x ∈ T, deg H S x = deg J S x) : entries H S T = entries J S T :=
  Multiset.map_congr rfl h

omit [DecidableEq V] in
private theorem excess_entries (H : SimpleGraph V) (S T : Finset V) (t : ℕ) :
    excess (entries H S T) t = ∑ x ∈ T, (deg H S x - t) := by
  simp only [excess, entries, Multiset.map_map, Function.comp_def, Finset.sum_map_val]

omit [DecidableEq V] in
private theorem above_entries (H : SimpleGraph V) (S T : Finset V) (t : ℕ) :
    above (entries H S T) t = (T.filter fun x => t < deg H S x).card := by
  simp [above, entries, Multiset.filter_map, Finset.filter]

private theorem neighbors_erase (H : SimpleGraph V) (S : Finset V) (x v : V) :
    neighbors H (S.erase v) x = (neighbors H S x).erase v := by
  ext z
  simp only [mem_neighbors, Finset.mem_erase]
  tauto

private theorem move_witness {H : SimpleGraph V} {S : Finset V} {a b : V}
    (ha : a ∈ S) (hb : b ∈ S) (h : deg H S b ≤ deg H S a)
    (hs : deg H S b < deg H S a ∨
      ∃ v ∈ S, v ≠ a ∧ v ≠ b ∧ H.Adj b v ∧ ¬ H.Adj a v) :
    ∃ z ∈ S, z ≠ a ∧ z ≠ b ∧ H.Adj a z ∧ ¬ H.Adj b z := by
  classical
  let A := (neighbors H S a).erase b
  let B := (neighbors H S b).erase a
  have hdel : B.card = if H.Adj a b then deg H S b - 1 else deg H S b := by
    simp [B, deg, Finset.card_erase_eq_ite, mem_neighbors, ha, adj_comm (G := H) b a]
  have hdel' : A.card = if H.Adj a b then deg H S a - 1 else deg H S a := by
    simp [A, deg, Finset.card_erase_eq_ite, mem_neighbors, hb]
  have hcard : B.card ≤ A.card := by
    rw [hdel, hdel']
    split <;> omega
  have hn : ¬ A ⊆ B := by
    intro hsub
    have hab : B = A := (Finset.eq_of_subset_of_card_le hsub hcard).symm
    rcases hs with hlt | ⟨v, hv, hva, hvb, hbv, hav⟩
    · have hc := congrArg Finset.card hab
      rw [hdel, hdel'] at hc
      split at hc
      · rename_i hab
        have hpos : 0 < deg H S b :=
          Finset.card_pos.mpr ⟨a, mem_neighbors.mpr ⟨ha, hab.symm⟩⟩
        omega
      · omega
    · have hB : v ∈ B := Finset.mem_erase.mpr ⟨hva, mem_neighbors.mpr ⟨hv, hbv⟩⟩
      rw [hab] at hB
      exact hav (mem_neighbors.mp (Finset.mem_erase.mp hB).2).2
  obtain ⟨z, hz, hzB⟩ := Finset.not_subset.mp hn
  obtain ⟨hzb, hzA⟩ := Finset.mem_erase.mp hz
  obtain ⟨hzS, haz⟩ := mem_neighbors.mp hzA
  exact ⟨z, hzS, haz.ne.symm, hzb, haz,
    fun hbz => hzB (Finset.mem_erase.mpr ⟨haz.ne.symm, mem_neighbors.mpr ⟨hzS, hbz⟩⟩)⟩

private def move (H : SimpleGraph V) (a b z : V) : SimpleGraph V :=
  (H \ SimpleGraph.edge a z) ⊔ SimpleGraph.edge b z

omit [DecidableEq V] in
private theorem move_adj {H : SimpleGraph V} {a b z x y : V} :
    (move H a b z).Adj x y ↔
      (H.Adj x y ∧ ¬ ((x = a ∧ y = z ∨ x = z ∧ y = a) ∧ x ≠ y)) ∨
      ((x = b ∧ y = z ∨ x = z ∧ y = b) ∧ x ≠ y) := by
  simp only [move, sup_adj, sdiff_adj, edge_adj]

private theorem deg_move {H : SimpleGraph V} {S : Finset V} {a b z : V}
    (ha : a ∈ S) (hb : b ∈ S) (hz : z ∈ S) (hab : a ≠ b)
    (haz : H.Adj a z) (hbz : ¬ H.Adj b z) (hbz' : b ≠ z) (x : V) :
    deg (move H a b z) S x =
      if x = a then deg H S x - 1 else if x = b then deg H S x + 1 else deg H S x := by
  let J := move H a b z
  have hza : z ≠ a := haz.ne.symm
  have hzb : z ≠ b := hbz'.symm
  have hba : b ≠ a := hab.symm
  by_cases hxa : x = a
  · subst x
    have he : neighbors J S a = (neighbors H S a).erase z := by
      ext y
      by_cases hy : y = z <;> simp [J, mem_neighbors, move_adj, hab, haz.ne, hy]
    simp [J, deg, he, Finset.card_erase_of_mem (mem_neighbors.mpr ⟨hz, haz⟩)]
  · by_cases hxb : x = b
    · subst x
      have he : neighbors J S b = insert z (neighbors H S b) := by
        ext y
        by_cases hy : y = z
        · subst y; simp [J, mem_neighbors, move_adj, hz, hba, hbz']
        · simp [J, mem_neighbors, move_adj, hba, hbz', hy]
      have hn : z ∉ neighbors H S b := fun h => hbz (mem_neighbors.mp h).2
      simp [J, deg, he, hba, Finset.card_insert_of_notMem hn]
    · by_cases hxz : x = z
      · subst x
        have he : neighbors J S z = insert b ((neighbors H S z).erase a) := by
          ext y
          by_cases hy : y = b
          · subst y; simp [J, mem_neighbors, move_adj, hb, hza, hzb]
          · by_cases hya : y = a <;> simp [J, mem_neighbors, move_adj, hza, hzb, hy, hya, hab]
        have hma : a ∈ neighbors H S z := mem_neighbors.mpr ⟨ha, haz.symm⟩
        have hnb : b ∉ (neighbors H S z).erase a :=
          fun h => hbz ((mem_neighbors.mp (Finset.mem_of_mem_erase h)).2.symm)
        have hc := Finset.card_erase_add_one hma
        simp [J, deg, he, hza, hzb, Finset.card_insert_of_notMem hnb, hc]
      · have he : neighbors J S x = neighbors H S x := by
          ext y
          simp [J, mem_neighbors, move_adj, hxa, hxb, hxz]
        simp [J, deg, he, hxa, hxb]

private def Graphic (V : Type*) [DecidableEq V] (s : Seq) : Prop :=
  ∃ (H : SimpleGraph V) (S : Finset V), entries H S S = s

private theorem graphic_transfer {a b : ℕ} {r : Seq} (h : b+2 ≤ a)
    (hg : Graphic V (a ::ₘ b ::ₘ r)) : Graphic V ((a-1) ::ₘ (b+1) ::ₘ r) := by
  classical
  obtain ⟨H, S, he⟩ := hg
  obtain ⟨x, hx, hdx⟩ := mem_entries.mp (show a ∈ entries H S S by rw [he]; simp)
  have hr : entries H S (S.erase x) = b ::ₘ r := by
    simpa only [hdx, Multiset.cons_inj_right] using (entries_erase H S S hx).symm.trans he
  obtain ⟨y, hy, hdy⟩ := mem_entries.mp (show b ∈ entries H S (S.erase x) by rw [hr]; simp)
  obtain ⟨hne, hyS⟩ := Finset.mem_erase.mp hy
  obtain ⟨z, hz, hzx, hzy, hxz, hyz⟩ :=
    move_witness (H := H) (S := S) (a := x) (b := y)
      hx hyS (by omega) (Or.inl (by omega))
  let J := move H x y z
  have heq := deg_move hx hyS hz hne.symm hxz hyz hzy.symm
  refine ⟨J, S, ?_⟩
  rw [entries_erase J S S hx, entries_erase J S (S.erase x) hy]
  have htail : entries J S ((S.erase x).erase y) = r := by
    rw [entries_congr (J := H) (fun w hw => by
      change deg (move H x y z) S w = _
      rw [heq, ite_eq_right (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1,
        ite_eq_right (Finset.mem_erase.mp hw).1])]
    simpa only [hdy, Multiset.cons_inj_right] using (entries_erase H S _ hy).symm.trans hr
  rw [htail]
  change deg (move H x y z) S x ::ₘ deg (move H x y z) S y ::ₘ r = _
  simp [heq, hne, hdx, hdy]

private theorem delete_excess (H : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S)
    (t : ℕ) :
    excess (entries H (S.erase v) (S.erase v)) t +
      ((neighbors H S v).filter fun x => t < deg H S x).card =
      excess (entries H S (S.erase v)) t := by
  classical
  rw [excess_entries, excess_entries]
  have hf : (neighbors H S v).filter (fun x => t < deg H S x) =
      (S.erase v).filter (fun x => H.Adj v x ∧ t < deg H S x) := by
    ext x
    simp only [Finset.mem_filter, mem_neighbors, Finset.mem_erase]
    constructor
    · rintro ⟨⟨hx, hAdj⟩, hd⟩
      exact ⟨⟨hAdj.ne.symm, hx⟩, hAdj, hd⟩
    · rintro ⟨⟨_, hx⟩, hAdj, hd⟩
      exact ⟨⟨hx, hAdj⟩, hd⟩
  rw [hf, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have h := neighbors_erase H S x v
  have hdeg : deg H (S.erase v) x = if H.Adj v x then deg H S x - 1 else deg H S x := by
    unfold deg
    rw [h, Finset.card_erase_eq_ite]
    simp [mem_neighbors, adj_comm (G := H) x v, hv]
  rw [hdeg]
  by_cases hadj : H.Adj v x <;> by_cases ht : t < deg H S x <;> simp [hadj, ht] <;> omega

private theorem neighbors_subset_erase (H : SimpleGraph V) (S : Finset V) (v : V) :
    neighbors H S v ⊆ S.erase v :=
  fun _ hx => let ⟨hm, ha⟩ := mem_neighbors.mp hx; Finset.mem_erase.mpr ⟨ha.ne.symm, hm⟩

private theorem delete_dominates (H : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S) :
    dominates (entries H (S.erase v) (S.erase v))
      (reduce (deg H S v) (entries H S (S.erase v))) := by
  classical
  refine ⟨by simp, ?_, ?_⟩
  · have ha : deg H S v ≤ above (entries H S (S.erase v)) 0 := by
      rw [above_entries]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨_, hadj⟩ := mem_neighbors.mp hx
      exact Finset.mem_filter.mpr ⟨neighbors_subset_erase H S v hx,
        Finset.card_pos.mpr ⟨v, mem_neighbors.mpr ⟨hv, hadj.symm⟩⟩⟩
    have hdel := delete_excess H S hv 0
    have eq : (neighbors H S v).filter (fun x => 0 < deg H S x) = neighbors H S v := by
      apply Finset.filter_true_of_mem
      intro x hx
      exact Finset.card_pos.mpr ⟨v, mem_neighbors.mpr ⟨hv, (mem_neighbors.mp hx).2.symm⟩⟩
    rw [eq, ← deg] at hdel
    have := excess_reduce_exact _ ha
    omega
  · intro t
    rw [excess_reduce]
    have hdel := delete_excess H S hv t
    have h₁ := Finset.card_filter_le (s := neighbors H S v) (p := fun x => t < deg H S x)
    have h₂ : ((neighbors H S v).filter fun x => t < deg H S x).card ≤
        above (entries H S (S.erase v)) t := by
      rw [above_entries]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (neighbors_subset_erase H S v))
    have h₃ := excess_succ (entries H S (S.erase v)) t
    change _ ≤ deg H S v at h₁
    omega

/-- Switch edges until the neighbors of `v` form the prescribed set of highest-degree vertices. -/
private theorem top_neighbors (H : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S)
    (T : Finset V) (hT : T ⊆ S.erase v) (hcard : T.card = deg H S v)
    (hrank : ∀ y ∈ T, ∀ x ∈ S.erase v, x ∉ T → deg H S x ≤ deg H S y) :
    ∃ J : SimpleGraph V, (∀ x ∈ S, deg J S x = deg H S x) ∧ neighbors J S v = T := by
  classical
  let Candidate (n : ℕ) := ∃ J : SimpleGraph V,
    (∀ x ∈ S, deg J S x = deg H S x) ∧ (T \ neighbors J S v).card = n
  have ex : ∃ n, Candidate n := ⟨_, H, fun _ _ => rfl, rfl⟩
  obtain ⟨J, hd, hn⟩ := Nat.find_spec ex
  by_cases eq : neighbors J S v = T
  · exact ⟨J, hd, eq⟩
  have hc : (neighbors J S v).card = T.card := (hd v hv).trans hcard.symm
  have hns : ¬ T ⊆ neighbors J S v :=
    fun h => eq ((Finset.eq_of_subset_of_card_le h hc.le).symm)
  have hns' : ¬ neighbors J S v ⊆ T := fun h => eq (Finset.eq_of_subset_of_card_le h hc.ge)
  obtain ⟨y, hy, hyN⟩ := Finset.not_subset.mp hns
  obtain ⟨x, hxN, hxT⟩ := Finset.not_subset.mp hns'
  obtain ⟨hyv, hyS⟩ := Finset.mem_erase.mp (hT hy)
  obtain ⟨hxv, hxS⟩ := Finset.mem_erase.mp (neighbors_subset_erase J S v hxN)
  have hxy : x ≠ y := fun e => hxT (e ▸ hy)
  have hvx := (mem_neighbors.mp hxN).2
  have hvy : ¬ J.Adj v y := fun e => hyN (mem_neighbors.mpr ⟨hyS, e⟩)
  have hle : deg J S x ≤ deg J S y := by
    rw [hd x hxS, hd y hyS]
    exact hrank y hy x (neighbors_subset_erase J S v hxN) hxT
  obtain ⟨z, hz, hzy, hzx, hyz, hxz⟩ :=
    move_witness hyS hxS hle (Or.inr ⟨v, hv, hyv.symm, hxv.symm, hvx.symm, fun e => hvy e.symm⟩)
  have hzv : z ≠ v := fun e => hvy (e ▸ hyz.symm)
  let K := move J x y v
  let L := move K y x z
  have hKyz : K.Adj y z := by
    apply move_adj.mpr
    exact Or.inl ⟨hyz, by simp [hxy.symm, hyv]⟩
  have hKxz : ¬ K.Adj x z := by
    simp [K, move_adj, hxz, hxy, hxv]
  have hdegK := deg_move hxS hyS hv hxy hvx.symm (fun e => hvy e.symm) hyv
  have hdegL := deg_move hyS hxS hz hxy.symm hKyz hKxz hzx.symm
  have hDeg (w : V) (hw : w ∈ S) : deg L S w = deg H S w := by
    have hpos : 0 < deg J S x := Finset.card_pos.mpr ⟨v, mem_neighbors.mpr ⟨hv, hvx.symm⟩⟩
    rw [← hd w hw]
    change deg (move K y x z) S w = _
    rw [hdegL]
    change (if w = y then deg (move J x y v) S w - 1
      else if w = x then deg (move J x y v) S w + 1 else deg (move J x y v) S w) = _
    rw [hdegK]
    by_cases h₁ : w = x
    · subst w; simp [hxy]; omega
    · by_cases h₂ : w = y
      · subst w; simp [hxy.symm]
      · simp [h₁, h₂]
  have hGap : T \ neighbors L S v = (T \ neighbors J S v).erase y := by
    ext w
    simp only [Finset.mem_sdiff, Finset.mem_erase, mem_neighbors]
    have ew : L.Adj v w ↔ K.Adj v w := by
      simp [L, move_adj, hyv.symm, hxv.symm, hzv.symm]
    have ek : K.Adj v w ↔ (J.Adj v w ∧ w ≠ x) ∨ w = y := by
      rw [move_adj]
      by_cases hwx : w = x <;> by_cases hwy : w = y
      all_goals
        simp_all [eq_comm]
    rw [ew, ek]
    have hhx : w ∈ T → w ≠ x := fun hm e => hxT (e ▸ hm)
    have hhw : w ∈ T → w ∈ S := fun hm => Finset.mem_of_mem_erase (hT hm)
    tauto
  have hmem : y ∈ T \ neighbors J S v := Finset.mem_sdiff.mpr ⟨hy, hyN⟩
  have hlt := Finset.card_erase_add_one hmem
  have hmin := Nat.find_min' ex (show Candidate (T \ neighbors L S v).card from ⟨L, hDeg, rfl⟩)
  rw [hGap] at hmin
  omega

private theorem exists_top (H : SimpleGraph V) (S : Finset V) (v : V) :
    ∃ T ⊆ S.erase v, T.card = deg H S v ∧
      ∀ y ∈ T, ∀ x ∈ S.erase v, x ∉ T → deg H S x ≤ deg H S y := by
  classical
  let choices := (S.erase v).powersetCard (deg H S v)
  have hn : choices.Nonempty := ⟨neighbors H S v,
    Finset.mem_powersetCard.mpr ⟨neighbors_subset_erase H S v, rfl⟩⟩
  obtain ⟨T, hT, hmax⟩ := choices.exists_max_image (fun T => ∑ x ∈ T, deg H S x) hn
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T, hsub, hc, fun y hy x hx hxt => ?_⟩
  have hx' : x ∉ T.erase y := fun h => hxt (Finset.mem_of_mem_erase h)
  have hcard := Finset.card_erase_add_one hy
  have hin : insert x (T.erase y) ∈ choices := Finset.mem_powersetCard.mpr ⟨
    Finset.insert_subset_iff.mpr ⟨hx, (Finset.erase_subset _ _).trans hsub⟩,
    by rwa [Finset.card_insert_of_notMem hx', hcard]⟩
  have hl := hmax _ hin
  rw [Finset.sum_insert hx', ← Finset.sum_erase_add _ _ hy] at hl
  omega

private theorem delete_eq_reduce (H : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∈ S)
    (hrank : ∀ y ∈ neighbors H S v, ∀ x ∈ S.erase v, x ∉ neighbors H S v →
      deg H S x ≤ deg H S y) :
    entries H (S.erase v) (S.erase v) =
      reduce (deg H S v) (entries H S (S.erase v)) := by
  classical
  apply eq_of_excess (by simp)
  intro t
  have hdel := delete_excess H S hv t
  have es := excess_succ (entries H S (S.erase v)) t
  have hf :
      ((neighbors H S v).filter fun x => t < deg H S x).card =
        min (deg H S v) (above (entries H S (S.erase v)) t) := by
    rw [above_entries]
    by_cases h : ∀ y ∈ neighbors H S v, t < deg H S y
    · rw [Finset.filter_true_of_mem h, ← deg, min_eq_left]
      exact Finset.card_le_card fun x hx =>
        Finset.mem_filter.mpr ⟨neighbors_subset_erase H S v hx, h x hx⟩
    · push Not at h
      obtain ⟨y, hy, hdy⟩ := h
      have he : ((neighbors H S v).filter fun x => t < deg H S x) =
          (S.erase v).filter (fun x => t < deg H S x) := by
        apply Finset.Subset.antisymm (Finset.filter_subset_filter _ (neighbors_subset_erase H S v))
        intro x hx
        obtain ⟨hxs, hdx⟩ := Finset.mem_filter.mp hx
        refine Finset.mem_filter.mpr ⟨?_, hdx⟩
        by_contra hn
        exact (not_lt_of_ge ((hrank y hy x hxs hn).trans hdy)) hdx
      rw [he, min_eq_right]
      rw [← he]
      exact Finset.card_filter_le _ _
  rw [hf] at hdel
  rw [excess_reduce]
  omega

private theorem graphic_step {a : ℕ} {r : Seq}
    (hg : Graphic V (a ::ₘ r)) : Graphic V (reduce a r) ∧
      excess (reduce a r) 0 + 2*a = excess (a ::ₘ r) 0 := by
  classical
  obtain ⟨H, S, he⟩ := hg
  obtain ⟨v, hv, hd⟩ := mem_entries.mp (show a ∈ entries H S S by rw [he]; simp)
  have hr : entries H S (S.erase v) = r := by
    simpa only [hd, Multiset.cons_inj_right] using (entries_erase H S S hv).symm.trans he
  have hdom := delete_dominates H S hv
  rw [hd, hr] at hdom
  obtain ⟨T, ht, hc, hT⟩ := exists_top H S v
  obtain ⟨J, hj, hn⟩ := top_neighbors H S hv T ht hc hT
  have heq (x : V) (hx : x ∈ S.erase v) := hj x (Finset.mem_of_mem_erase hx)
  have hdj : deg J S v = a := (hj v hv).trans hd
  have hrj : entries J S (S.erase v) = r := (entries_congr heq).trans hr
  have hred := delete_eq_reduce J S hv (by
    rw [hn]
    intro y hy x hx hnx
    rw [heq x hx, heq y (ht hy)]
    exact hT y hy x hx hnx)
  rw [hdj, hrj] at hred
  refine ⟨⟨J, S.erase v, hred⟩, ?_⟩
  have hed := delete_excess H S hv 0
  have eq : (neighbors H S v).filter (fun x => 0 < deg H S x) = neighbors H S v := by
    apply Finset.filter_true_of_mem
    intro x hx
    exact Finset.card_pos.mpr ⟨v, mem_neighbors.mpr ⟨hv, (mem_neighbors.mp hx).2.symm⟩⟩
  rw [eq, ← deg, hr, hd, hdom.2.1] at hed
  simp only [excess_cons, Nat.sub_zero]
  omega

end Graphical

private def Raises (p q : Seq) : Prop :=
  ∃ a s, p = a ::ₘ s ∧ q = (a+1) ::ₘ s

private theorem raises_of_excess {p q : Seq} (hc : p.card = q.card) (a : ℕ)
    (h : ∀ t, excess q t = excess p t + if t ≤ a then 1 else 0) : Raises p q := by
  have hm : a ∈ p := by
    apply Multiset.count_pos.mp
    have hpa := excess_succ p a
    have hqa := excess_succ q a
    have ha := h a
    have ha' := h (a+1)
    cases a with
    | zero =>
      have := card_above_zero p
      have := card_above_zero q
      simp only [ite_eq_left le_rfl, ite_eq_right (show ¬ 0+1 ≤ 0 by omega), Nat.add_zero] at ha ha'
      omega
    | succ a =>
      have := excess_succ p a
      have := excess_succ q a
      have := above_count_succ p a
      have := above_count_succ q a
      have hh := h a
      simp only [ite_eq_left le_rfl, ite_eq_left (show a ≤ a+1 by omega),
        ite_eq_right (show ¬ a+1+1 ≤ a+1 by omega), Nat.add_zero] at ha ha' hh
      omega
  refine ⟨a, p.erase a, (cons_erase hm).symm, ?_⟩
  apply eq_of_excess (by
    have hc' := congrArg Multiset.card (cons_erase hm)
    simp only [Multiset.card_cons] at hc' ⊢
    omega)
  intro t
  rw [excess_cons_succ, cons_erase hm, h]

private theorem reduce_raise (k : ℕ) {p q : Seq} (hr : Raises p q) :
    reduce k p = reduce k q ∨ Raises (reduce k p) (reduce k q) := by
  obtain ⟨a, s, rfl, rfl⟩ := hr
  have hc : (reduce k (a ::ₘ s)).card = (reduce k ((a+1) ::ₘ s)).card := by simp
  have diff (t : ℕ) := excess_cons_succ a s t
  have eqHigh (t : ℕ) (h : a < t) :
      excess (reduce k ((a+1) ::ₘ s)) t = excess (reduce k (a ::ₘ s)) t := by
    rw [excess_reduce, excess_reduce, diff t, diff (t+1)]
    simp [not_le_of_gt h, show ¬ t+1 ≤ a by omega]
  have eqLow (t : ℕ) (h : t < a) :
      excess (reduce k ((a+1) ::ₘ s)) t = excess (reduce k (a ::ₘ s)) t + 1 := by
    rw [excess_reduce, excess_reduce, diff t, diff (t+1)]
    simp only [ite_eq_left h.le, ite_eq_left (show t+1 ≤ a by omega)]
    omega
  have mid : excess (reduce k ((a+1) ::ₘ s)) a = excess (reduce k (a ::ₘ s)) a ∨
      excess (reduce k ((a+1) ::ₘ s)) a = excess (reduce k (a ::ₘ s)) a + 1 := by
    rw [excess_reduce, excess_reduce, diff a, diff (a+1)]
    simp only [ite_eq_left le_rfl, ite_eq_right (show ¬ a+1 ≤ a by omega)]
    omega
  rcases mid with he | he
  · cases a with
    | zero =>
      left
      apply eq_of_excess hc
      intro t
      cases t with
      | zero => exact he.symm
      | succ t => exact (eqHigh _ (by omega)).symm
    | succ a =>
      right
      apply raises_of_excess hc a
      intro t
      rcases lt_trichotomy t (a+1) with ht | rfl | ht
      · simpa only [ite_eq_left (show t ≤ a by omega)] using eqLow t ht
      · simpa only [ite_eq_right (show ¬ a+1 ≤ a by omega), Nat.add_zero] using he
      · simpa only [ite_eq_right (show ¬ t ≤ a by omega), Nat.add_zero] using eqHigh t ht
  · right
    apply raises_of_excess hc a
    intro t
    rcases lt_trichotomy t a with ht | rfl | ht
    · simpa only [ite_eq_left ht.le] using eqLow t ht
    · simpa only [ite_eq_left le_rfl] using he
    · simpa only [ite_eq_right (not_le_of_gt ht), Nat.add_zero] using eqHigh t ht

private theorem excess_gap_reduce (s : Seq) {j k : ℕ} (hjk : j ≤ k) (t : ℕ) :
    excess (reduce j s) t ≤ excess (reduce k s) t + (k-j) := by
  rw [excess_reduce, excess_reduce]
  omega

private theorem reduced_selected {a k : ℕ} {r : Seq} (ha : 0 < a)
    (hB : ∀ b ∈ r, b ≤ a) (hk : above r (a-1) < k) :
    reduce k (a ::ₘ r) = (a-1) ::ₘ reduce (k-1) r ∧
      ∀ b ∈ reduce (k-1) r, b ≤ a-1 := by
  refine ⟨?_, ?_⟩
  · conv_lhs => rw [show k = (k-1)+1 by omega]
    exact reduce_cons_selected hB
  · apply bound_reduce_of_above
    · intro b hb; have := hB b hb; omega
    · omega

private theorem reduced_unselected {a k : ℕ} {r : Seq} (ha : 0 < a)
    (hB : ∀ b ∈ r, b ≤ a) (hk : k ≤ above r (a-1)) :
    reduce k (a ::ₘ r) = a ::ₘ reduce k r ∧ ∀ b ∈ reduce k r, b ≤ a :=
  ⟨reduce_cons_unselected ha hk, bound_reduce hB⟩

private theorem two_reductions_le {a k : ℕ} (ha : 0 < a) (hk : a < k) (s : Seq) (t : ℕ) :
    excess (reduce a (reduce (k-2) s)) t ≤
      excess (reduce (a-1) (reduce (k-1) s)) t := by
  rw [excess_reduce_reduce, excess_reduce_reduce]
  omega

private theorem raise_extra_reduce {a b k : ℕ} (ha : 0 < a) (hab : b+1 ≤ a) (hk : a < k)
    (s : Seq) (h : k-1 ≤ above ((b+1) ::ₘ s) (a-1)) (t : ℕ) :
    excess (reduce a ((b+1) ::ₘ s)) t ≤ excess (reduce (a-1) (b ::ₘ s)) t := by
  simp only [excess_reduce, excess_cons_succ]
  by_cases ht : t < b
  · have hb := le_above_of_threshold (s := (b+1) ::ₘ s) (show t ≤ a-1 by omega)
    have he : above ((b+1) ::ₘ s) t = above (b ::ₘ s) t := by
      simp [ht, show t < b+1 by omega]
    rw [he] at hb
    have := excess_succ (b ::ₘ s) t
    simp only [ite_eq_left ht.le, ite_eq_left (show t+1 ≤ b by omega)]
    omega
  · simp only [ite_eq_right (show ¬ t+1 ≤ b by omega), Nat.add_zero]
    by_cases htb : t ≤ b <;> simp [htb] <;> omega

/-- A two-unit difference carried by the reduction counts, possibly with a raised entry. -/
private inductive Paired : Seq → Seq → Prop
  | shared (k : ℕ) (s : Seq) (h : ∀ a ∈ s, a < k) :
      Paired (reduce k s) (reduce (k-2) s)
  | raised (k b : ℕ) (s : Seq) (h : ∀ a ∈ b ::ₘ s, a < k) :
      Paired (reduce k (b ::ₘ s)) (reduce (k-1) ((b+1) ::ₘ s))

/-- After the next elimination the two-unit discrepancy either persists, or the
larger elimination consumes it and leaves ordinary majorization. -/
private def Progress (p q : Seq) : Prop :=
  ∃ a b pr qr, p = a ::ₘ pr ∧ q = b ::ₘ qr ∧ (∀ z ∈ pr, z ≤ a) ∧ (∀ z ∈ qr, z ≤ b) ∧
    ((b = a ∧ (Paired (reduce a pr) (reduce b qr) ∨
        excess (reduce b qr) 0 ≤ excess (reduce a pr) 0 + 1)) ∨
     (b = a+1 ∧ ∀ t, excess (reduce b qr) t ≤ excess (reduce a pr) t))

private theorem paired_progress {p q : Seq} (hpair : Paired p q) (hpos : 0 < excess p 0) :
    Progress p q := by
  have oldBound {a k : ℕ} {s : Seq} (ha : ∀ z ∈ s, z ≤ a) (hk : a < k) (j : ℕ) :
      ∀ z ∈ reduce j s, z < k := fun z hz => lt_of_le_of_lt (bound_reduce ha z hz) hk
  have newBound {a k : ℕ} {s : Seq} (ha : 0 < a) (hB : ∀ z ∈ s, z ≤ a) (hk : a < k)
      (hc : above s (a-1) ≤ a-1) :
      ∀ z ∈ reduce (a-1) s, z < k-1 := by
    intro z hz
    by_cases he : a < k-1
    · exact lt_of_le_of_lt (bound_reduce hB z hz) he
    · have hL : ∀ w ∈ s, w ≤ (a-1)+1 := fun w hw => by have := hB w hw; omega
      have := bound_reduce_of_above hL hc z hz
      omega
  have headPos {s : Seq} {k a : ℕ} (hB : ∀ z ∈ s, z ≤ a)
      (hp : 0 < excess (reduce k s) 0) : 0 < a := by
    by_contra! hh
    have he := (excess_zero_iff _ 0).mpr (bound_reduce (k := k)
      (fun z hz => (hB z hz).trans hh))
    omega
  cases hpair with
  | shared k s bound =>
    have hn : s ≠ 0 := by
      intro he
      subst s
      rw [excess_reduce] at hpos
      simp [excess] at hpos
    obtain ⟨a, r, rfl, hB⟩ := exists_max_cons hn
    have ha := headPos (s := a ::ₘ r) (fun z hz => by
      rcases Multiset.mem_cons.mp hz with rfl | hm
      · exact le_rfl
      · exact hB z hm) hpos
    have hk := bound a (by simp)
    by_cases hq : above r (a-1) < k-2
    · obtain ⟨ep, hp⟩ := reduced_selected ha hB (show above r (a-1) < k by omega)
      obtain ⟨eq, hq'⟩ := reduced_selected ha hB hq
      refine ⟨a-1, a-1, _, _, ep, eq, hp, hq', Or.inl ⟨rfl, Or.inl ?_⟩⟩
      rw [reduce_comm (a-1) (k-1), reduce_comm (a-1) (k-2-1),
        show k-2-1 = k-1-2 by omega]
      apply Paired.shared
      by_cases hh : a < k-1
      · exact oldBound hB hh _
      · apply newBound ha hB hk
        omega
    · obtain ⟨eq, hq'⟩ := reduced_unselected ha hB (by omega : k-2 ≤ above r (a-1))
      by_cases hp : above r (a-1) < k
      · obtain ⟨ep, hp'⟩ := reduced_selected ha hB hp
        exact ⟨a-1, a, _, _, ep, eq, hp', hq', Or.inr ⟨by omega, two_reductions_le ha hk r⟩⟩
      · obtain ⟨ep, hp'⟩ := reduced_unselected ha hB (by omega : k ≤ above r (a-1))
        refine ⟨a, a, _, _, ep, eq, hp', hq', Or.inl ⟨rfl, Or.inl ?_⟩⟩
        rw [reduce_comm a k, reduce_comm a (k-2)]
        exact Paired.shared _ _ (oldBound hB hk _)
  | raised k b s bound =>
    have hbk := bound b (by simp)
    by_cases hmax : ∀ z ∈ s, z ≤ b
    · have hb := headPos (s := b ::ₘ s) (fun z hz => by
        rcases Multiset.mem_cons.mp hz with rfl | hm
        · exact le_rfl
        · exact hmax z hm) hpos
      have hnone : above s ((b+1)-1) = 0 := (above_eq_zero_iff _ _).mpr (by simpa using hmax)
      obtain ⟨eq, hq⟩ := reduced_selected (k := k-1) (a := b+1) (by omega)
        (fun z hz => (hmax z hz).trans (by omega)) (by omega : above s ((b+1)-1) < k-1)
      simp only [Nat.add_sub_cancel] at eq hq
      by_cases hs : above s (b-1) < k
      · obtain ⟨ep, hp⟩ := reduced_selected hb hmax hs
        refine ⟨b-1, b, _, _, ep, eq, hp, hq, Or.inr ⟨by omega, ?_⟩⟩
        simpa only [show k-1-1 = k-2 by omega] using two_reductions_le hb hbk s
      · obtain ⟨ep, hp⟩ := reduced_unselected hb hmax (by omega : k ≤ above s (b-1))
        refine ⟨b, b, _, _, ep, eq, hp, hq, Or.inl ⟨rfl, Or.inl ?_⟩⟩
        rw [reduce_comm b k, reduce_comm b (k-1-1), show k-1-1 = k-2 by omega]
        exact Paired.shared _ _ (oldBound hmax hbk _)
    · push Not at hmax
      obtain ⟨x, hx, hxb⟩ := hmax
      obtain ⟨a, r, rfl, hB⟩ := exists_max_cons (s := s) (fun e => by simp [e] at hx)
      have hba : b < a := hxb.trans_le (by
        rcases Multiset.mem_cons.mp hx with rfl | hm
        · exact le_rfl
        · exact hB x hm)
      have ha : 0 < a := by omega
      have hk : a < k := bound a (by simp)
      have hpB : ∀ z ∈ b ::ₘ r, z ≤ a := fun z hz => by
        rcases Multiset.mem_cons.mp hz with rfl | hm
        · omega
        · exact hB z hm
      have hqB : ∀ z ∈ (b+1) ::ₘ r, z ≤ a := fun z hz => by
        rcases Multiset.mem_cons.mp hz with rfl | hm
        · omega
        · exact hB z hm
      have hc : above (b ::ₘ r) (a-1) ≤ above ((b+1) ::ₘ r) (a-1) := by
        simp only [above_cons]; split <;> split <;> omega
      rw [Multiset.cons_swap b a, Multiset.cons_swap (b+1) a]
      by_cases hq : above ((b+1) ::ₘ r) (a-1) < k-1
      · obtain ⟨ep, hp⟩ := reduced_selected ha hpB
          (show above (b ::ₘ r) (a-1) < k by omega)
        obtain ⟨eq, hq'⟩ := reduced_selected ha hqB hq
        refine ⟨a-1, a-1, _, _, ep, eq, hp, hq', Or.inl ⟨rfl, ?_⟩⟩
        rw [reduce_comm (a-1) (k-1), reduce_comm (a-1) (k-1-1)]
        have hxBound : ∀ z ∈ reduce (a-1) (b ::ₘ r), z < k-1 := by
          by_cases hh : a < k-1
          · exact oldBound hpB hh _
          · apply newBound ha hpB hk
            omega
        rcases reduce_raise (a-1) (show Raises (b ::ₘ r) ((b+1) ::ₘ r) from ⟨b,r,rfl,rfl⟩)
          with he | ⟨c, w, ex, ey⟩
        · right
          rw [← he]
          have h := excess_gap_reduce (reduce (a-1) (b ::ₘ r))
            (show k-1-1 ≤ k-1 by omega) 0
          omega
        · left
          rw [ex, ey]
          exact Paired.raised (k-1) c w (ex ▸ hxBound)
      · obtain ⟨eq, hq'⟩ := reduced_unselected ha hqB
          (show k-1 ≤ above ((b+1) ::ₘ r) (a-1) by omega)
        by_cases hp : above (b ::ₘ r) (a-1) < k
        · obtain ⟨ep, hp'⟩ := reduced_selected ha hpB hp
          refine ⟨a-1, a, _, _, ep, eq, hp', hq', Or.inr ⟨by omega, ?_⟩⟩
          intro t
          rw [reduce_comm a (k-1), reduce_comm (a-1) (k-1)]
          exact excess_reduce_le _ (raise_extra_reduce ha (by omega) hk r (by omega)) t
        · obtain ⟨ep, hp'⟩ := reduced_unselected ha hpB
            (show k ≤ above (b ::ₘ r) (a-1) by omega)
          refine ⟨a, a, _, _, ep, eq, hp', hq', Or.inl ⟨rfl, ?_⟩⟩
          rw [reduce_comm a k, reduce_comm a (k-1)]
          have hxBound := oldBound hpB hk a
          rcases reduce_raise a (show Raises (b ::ₘ r) ((b+1) ::ₘ r) from ⟨b,r,rfl,rfl⟩)
            with he | ⟨c, w, ex, ey⟩
          · right
            rw [← he]
            have h := excess_gap_reduce (reduce a (b ::ₘ r)) (show k-1 ≤ k by omega) 0
            omega
          · left
            rw [ex, ey]
            exact Paired.raised k c w (ex ▸ hxBound)

section ResidueComparison

variable {V : Type*} [DecidableEq V]

private theorem paired_residue_le {n : ℕ}
    (shorter : ∀ {p q : Seq}, p.card < n → Graphic V p → Graphic V q →
      dominates p q → seqResidue q ≤ seqResidue p)
    {p q : Seq} (hlen : p.card < n) (hp : Graphic V p) (hq : Graphic V q)
    (hpair : Paired p q) (hc : p.card = q.card) (hgap : excess q 0 = excess p 0 + 2) :
    seqResidue q ≤ seqResidue p := by
  induction he : p.card using Nat.strong_induction_on generalizing p q with
  | ind m ih =>
    by_cases hz : excess p 0 = 0
    · rw [seqResidue_of_zero hz, hc]
      exact seqResidue_le_card q
    obtain ⟨a, b, r, s, ep, eq, hr, hs, hn⟩ := paired_progress hpair (by omega)
    subst p
    subst q
    have ha : 0 < a := by
      by_contra! h
      exact hz ((excess_zero_iff _ _).mpr fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact h
        · exact (hr x hx).trans h)
    have hb : 0 < b := by rcases hn with h | h <;> omega
    have gp := graphic_step hp
    have gq := graphic_step hq
    have hc' : (reduce a r).card = (reduce b s).card := by
      simp only [card_reduce, Multiset.card_cons] at hc ⊢
      omega
    have hlen' : (reduce a r).card < n := by simp only [card_reduce, Multiset.card_cons] at *; omega
    rw [seqResidue_step ha hr, seqResidue_step hb hs, step_cons hr, step_cons hs]
    rcases hn with ⟨hab, hn⟩ | ⟨hab, hn⟩
    · have hsums : excess (reduce b s) 0 = excess (reduce a r) 0 + 2 := by omega
      rcases hn with hn | hn
      · exact ih _ (by simp only [card_reduce, Multiset.card_cons] at *; omega)
          hlen' gp.1 gq.1 hn hc' hsums rfl
      · omega
    · exact shorter hlen' gp.1 gq.1 ⟨hc', by omega, hn⟩

private theorem elementary_residue_le {n a b : ℕ} {r : Seq}
    (shorter : ∀ {p q : Seq}, p.card < n → Graphic V p → Graphic V q →
      dominates p q → seqResidue q ≤ seqResidue p)
    (hc : (a ::ₘ b ::ₘ r).card = n) (hab : b+2 ≤ a)
    (hp : Graphic V (a ::ₘ b ::ₘ r)) :
    seqResidue ((a-1) ::ₘ (b+1) ::ₘ r) ≤ seqResidue (a ::ₘ b ::ₘ r) := by
  have hq := graphic_transfer hab hp
  have hsum : excess ((a-1) ::ₘ (b+1) ::ₘ r) 0 = excess (a ::ₘ b ::ₘ r) 0 := by
    simp only [excess_cons, Nat.sub_zero]
    omega
  by_cases hmax : ∀ z ∈ r, z < a
  · have hpr : ∀ z ∈ b ::ₘ r, z ≤ a := fun z hz => by
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · omega
      · exact (hmax z hz).le
    have hqr : ∀ z ∈ (b+1) ::ₘ r, z ≤ a-1 := fun z hz => by
      rcases Multiset.mem_cons.mp hz with rfl | hz
      · omega
      · have := hmax z hz; omega
    rw [seqResidue_step (by omega : 0 < a) hpr,
      seqResidue_step (by omega : 0 < a-1) hqr, step_cons hpr, step_cons hqr]
    have gp := graphic_step hp
    have gq := graphic_step hq
    exact paired_residue_le (n := n) shorter
      (by simp only [card_reduce, Multiset.card_cons] at *; omega) gp.1 gq.1
      (.raised a b r (fun z hz => by
        rcases Multiset.mem_cons.mp hz with rfl | hz
        · omega
        · exact hmax z hz)) (by simp) (by omega)
  · push Not at hmax
    obtain ⟨z, hz, hza⟩ := hmax
    obtain ⟨c, w, rfl, hB⟩ := exists_max_cons (s := r) (fun e => by simp [e] at hz)
    have hzC : z ≤ c := by
      rcases Multiset.mem_cons.mp hz with h | hz
      · rw [h]
      · exact hB z hz
    have hac : a ≤ c := hza.trans hzC
    have ea : a ::ₘ b ::ₘ c ::ₘ w = c ::ₘ a ::ₘ b ::ₘ w := by
      rw [Multiset.cons_swap b c, Multiset.cons_swap a c]
    have eb : (a-1) ::ₘ (b+1) ::ₘ c ::ₘ w = c ::ₘ (a-1) ::ₘ (b+1) ::ₘ w := by
      rw [Multiset.cons_swap (b+1) c, Multiset.cons_swap (a-1) c]
    rw [ea] at hp hc hsum ⊢
    rw [eb] at hq hsum ⊢
    have hpr : ∀ z ∈ a ::ₘ b ::ₘ w, z ≤ c := by
      intro x hx
      simp only [Multiset.mem_cons] at hx
      rcases hx with hx | hx | hx
      · rwa [hx]
      · omega
      · exact hB x hx
    have hqr : ∀ z ∈ (a-1) ::ₘ (b+1) ::ₘ w, z ≤ c := by
      intro x hx
      simp only [Multiset.mem_cons] at hx
      rcases hx with hx | hx | hx
      · omega
      · omega
      · exact hB x hx
    have hpos : 0 < c := by omega
    rw [seqResidue_step hpos hpr, seqResidue_step hpos hqr, step_cons hpr, step_cons hqr]
    have gp := graphic_step hp
    have gq := graphic_step hq
    refine shorter (by simp only [card_reduce, Multiset.card_cons] at *; omega)
      gp.1 gq.1 ⟨by simp, by omega, ?_⟩
    apply excess_reduce_le
    intro t
    simp only [excess_cons]
    omega

/-- Majorization preserves the residue of graphic sequences. Excess sums express
majorization by comparing how much degree lies above each integer threshold. -/
private theorem seqResidue_mono {p q : Seq}
    (hp : Graphic V p) (hq : Graphic V q) (hd : dominates p q) :
    seqResidue q ≤ seqResidue p := by
  induction hn : p.card using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    have shorter {p q : Seq} (hlen : p.card < n) (hp : Graphic V p) (hq : Graphic V q)
        (hd : dominates p q) : seqResidue q ≤ seqResidue p :=
      ih _ hlen hp hq hd rfl
    clear ih
    induction hm : squareSum p using Nat.strong_induction_on generalizing p with
    | ind m ih =>
      by_cases he : p = q
      · simp [he]
      obtain ⟨a, b, r, rfl, hab, hdom, hlt⟩ := transfer_dominates hd he
      have hg := graphic_transfer hab hp
      have hcard : ((a-1) ::ₘ (b+1) ::ₘ r).card = n := by simpa using hn
      exact (ih _ (hlt.trans_le hm.le) hg hdom hcard rfl).trans
        (elementary_residue_le shorter hn hab hp)

end ResidueComparison


section VertexDeletion

open SimpleGraph

variable {V : Type*} [DecidableEq V]

omit [DecidableEq V] in
private theorem deg_induce_eq (H : SimpleGraph V) (S : Finset V) (x : S)
    [Fintype ((H.induce (S : Set V)).neighborSet x)] :
    (H.induce (S : Set V)).degree x = deg H S x := by
  classical
  unfold deg
  rw [← card_neighborSet_eq_degree, ← Fintype.card_coe (neighbors H S x)]
  exact Fintype.card_congr
    { toFun := fun y => ⟨y.val.val, mem_neighbors.mpr ⟨y.val.property, y.property⟩⟩
      invFun := fun y => ⟨⟨y.val, (mem_neighbors.mp y.property).1⟩,
        (mem_neighbors.mp y.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem residue_induce_finset (H : SimpleGraph V) (S : Finset V) (s : Set V)
    [Fintype s] [DecidableRel (H.induce s).Adj] (hs : (S : Set V) = s) :
    residue (H.induce s) = seqResidue (entries H S S) := by
  subst s
  classical
  have he : Finset.univ.map (Function.Embedding.subtype (· ∈ (S : Set V))) = S := by
    ext x
    simp
  unfold residue seqResidue entries
  congr 2
  conv_rhs => rw [← congrArg Finset.val he, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl (fun x _ => deg_induce_eq H S x)

omit [DecidableEq V] in
private theorem deg_univ_eq [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    deg H Finset.univ x = H.degree x := by
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter]
  unfold deg
  exact congrArg Finset.card (by ext z; simp [mem_neighbors])

omit [DecidableEq V] in
private theorem residue_univ [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] :
    residue H = seqResidue (entries H Finset.univ Finset.univ) := by
  unfold residue seqResidue entries
  rw [show deg H Finset.univ = (fun x => H.degree x) from funext (deg_univ_eq H)]
  rfl

private theorem residue_induce_compl_singleton [Fintype V] (H : SimpleGraph V) (v : V)
    [DecidableRel (H.induce ({v}ᶜ : Set V)).Adj] :
    residue (H.induce ({v}ᶜ : Set V)) =
      seqResidue (entries H (Finset.univ.erase v) (Finset.univ.erase v)) := by
  classical
  have he : ((Finset.univ.erase v : Finset V) : Set V) = {v}ᶜ := by ext x; simp
  exact residue_induce_finset H (Finset.univ.erase v) _ he

/-- Residue depends only on the labeled degrees. -/
theorem residue_eq_of_degree_eq [Fintype V] {H J : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel J.Adj] (h : ∀ x, H.degree x = J.degree x) :
    residue H = residue J := by
  rw [residue_univ, residue_univ, entries_congr (J := J) (fun x _ => by
    rw [deg_univ_eq, deg_univ_eq, h])]

private theorem seqResidue_cons_zero (s : Seq) :
    seqResidue (0 ::ₘ s) = seqResidue s + 1 := by
  induction hc : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hz : excess s 0 = 0
    · rw [seqResidue_of_zero hz, seqResidue_of_zero (by simpa using hz)]
      simp
    obtain ⟨a, r, rfl, hmax⟩ := exists_max_cons (s := s) (by
      intro h
      exact hz (by simp [h, excess]))
    have ha : 0 < a := by
      by_contra! h
      apply hz
      exact (excess_zero_iff _ _).mpr fun x hx => by
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · exact h
        · exact (hmax x hx).trans h
    have hmax' : ∀ b ∈ 0 ::ₘ r, b ≤ a := fun b hb => by
      rcases Multiset.mem_cons.mp hb with rfl | hb
      · omega
      · exact hmax b hb
    rw [Multiset.cons_swap 0 a, seqResidue_step ha hmax', step_cons hmax',
      seqResidue_step ha hmax, step_cons hmax]
    have he : reduce a (0 ::ₘ r) = 0 ::ₘ reduce a r := by
      apply eq_of_excess (by simp)
      intro t
      simp [excess_reduce]
    rw [he]
    exact ih _ (by simp only [card_reduce, Multiset.card_cons] at *; omega) _ rfl

private theorem deg_after_erase (H : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S)
    (x : V) :
    deg H S x = deg H (S.erase v) x + (open Classical in if H.Adj v x then 1 else 0) := by
  classical
  unfold deg
  rw [neighbors_erase, Finset.card_erase_eq_ite]
  by_cases h : H.Adj v x
  · have hm := (mem_neighbors (H := H)).mpr ⟨hv, h.symm⟩
    have hp := Finset.card_pos.mpr ⟨v, hm⟩
    simp [hm, h]
    omega
  · simp [mem_neighbors, hv, adj_comm (G := H) x v, h]

private theorem delete_zero_entries (H : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∈ S) (hz : deg H S v = 0) :
    entries H S S = 0 ::ₘ entries H (S.erase v) (S.erase v) := by
  classical
  rw [entries_erase H S S hv, hz]
  congr 1
  exact Multiset.map_congr rfl fun x hx => by
    have h := deg_after_erase H S hv x
    have hn : ¬ H.Adj v x := fun e => by
      have hp : 0 < deg H S v :=
        Finset.card_pos.mpr ⟨x, mem_neighbors.mpr ⟨Finset.mem_of_mem_erase hx, e⟩⟩
      omega
    simpa [hn] using h

/-- Deleting an isolated vertex lowers the residue by one. -/
theorem residue_delete_isolated [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) [DecidableRel (H.induce ({v}ᶜ : Set V)).Adj] (hz : H.degree v = 0) :
    residue H = residue (H.induce ({v}ᶜ : Set V)) + 1 := by
  rw [residue_univ, residue_induce_compl_singleton]
  have hd : deg H Finset.univ v = 0 := by simpa only [deg_univ_eq] using hz
  rw [delete_zero_entries H Finset.univ (Finset.mem_univ v) hd, seqResidue_cons_zero]

private theorem seqResidue_delete_max_le (G : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∈ S) (hpos : 0 < deg G S v) (hmax : ∀ x ∈ S, deg G S x ≤ deg G S v) :
    seqResidue (entries G S S) ≤ seqResidue (entries G (S.erase v) (S.erase v)) := by
  have htail : ∀ d ∈ entries G S (S.erase v), d ≤ deg G S v := by
    intro d hd
    obtain ⟨x, hx, rfl⟩ := mem_entries.mp hd
    exact hmax x (Finset.mem_of_mem_erase hx)
  rw [entries_erase G S S hv, seqResidue_step hpos htail, step_cons htail]
  exact seqResidue_mono ⟨G, S.erase v, rfl⟩
    (graphic_step ⟨G, S, entries_erase G S S hv⟩).1 (delete_dominates G S hv)

/-- Deleting a maximum-degree vertex can only increase residue, except in an edgeless graph. -/
theorem residue_le_delete_max [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) [DecidableRel (H.induce ({v}ᶜ : Set V)).Adj] (hpos : 0 < H.degree v)
    (hmax : ∀ x, H.degree x ≤ H.degree v) :
    residue H ≤ residue (H.induce ({v}ᶜ : Set V)) := by
  rw [residue_univ, residue_induce_compl_singleton]
  let S : Finset V := Finset.univ
  have hv : v ∈ S := Finset.mem_univ _
  have hd : 0 < deg H S v := by simpa only [S, deg_univ_eq] using hpos
  exact seqResidue_delete_max_le H S hv hd (fun x _ => by
    simpa only [S, deg_univ_eq] using hmax x)

private def attach (H : SimpleGraph V) (v : V) (T : Finset V) : SimpleGraph V where
  Adj x y := (x ≠ v ∧ y ≠ v ∧ H.Adj x y) ∨
    (x = v ∧ y ≠ v ∧ y ∈ T) ∨ (y = v ∧ x ≠ v ∧ x ∈ T)
  symm := ⟨by intro x y; simp only [adj_comm (G := H) x y]; tauto⟩
  loopless := ⟨by intro x; simp; tauto⟩

private theorem attach_neighbors (H : SimpleGraph V) (S : Finset V) {v : V}
    {T : Finset V} (hT : T ⊆ S.erase v) :
    neighbors (attach H v T) S v = T := by
  ext x
  have h (hx : x ∈ T) := Finset.mem_erase.mp (hT hx)
  simp only [mem_neighbors, attach, ne_eq, not_true_eq_false, false_and, and_false,
    true_and, or_false, false_or]
  exact ⟨fun hx => hx.2.2, fun hx => ⟨(h hx).2, (h hx).1, hx⟩⟩

private theorem attach_base (H : SimpleGraph V) (S : Finset V) (v : V) (T : Finset V)
    {x : V} (hx : x ≠ v) :
    deg (attach H v T) (S.erase v) x = deg H (S.erase v) x := by
  unfold deg
  apply congrArg Finset.card
  ext y
  by_cases hy : y = v <;> simp [mem_neighbors, attach, hx, hy]

private theorem attach_degree (H : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∈ S) (T : Finset V) {x : V} (hx : x ≠ v) :
    deg (attach H v T) S x = deg H (S.erase v) x + if x ∈ T then 1 else 0 := by
  classical
  rw [deg_after_erase _ _ hv, attach_base _ _ _ _ hx]
  simp [attach, hx]

private theorem exists_ranked (H : SimpleGraph V) (S : Finset V) {k : ℕ} (hk : k ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ y ∈ T, ∀ x ∈ S, x ∉ T → deg H S x ≤ deg H S y := by
  classical
  let C := S.powersetCard k
  have hn : C.Nonempty := by simpa [C] using hk
  obtain ⟨T, hT, hmax⟩ := C.exists_max_image (fun T => ∑ x ∈ T, deg H S x) hn
  obtain ⟨hsub, hc⟩ := Finset.mem_powersetCard.mp hT
  refine ⟨T, hsub, hc, fun y hy x hx hxt => ?_⟩
  have hnot : x ∉ T.erase y := fun h => hxt (Finset.mem_of_mem_erase h)
  have hin : insert x (T.erase y) ∈ C := Finset.mem_powersetCard.mpr
    ⟨Finset.insert_subset_iff.mpr ⟨hx, (Finset.erase_subset _ _).trans hsub⟩,
      by rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hy, hc]⟩
  have hl := hmax _ hin
  rw [Finset.sum_insert hnot, ← Finset.sum_erase_add _ _ hy] at hl
  omega

private theorem attachment_excess (H J : SimpleGraph V) (S : Finset V) {v : V}
    (hv : v ∈ S) (T : Finset V) (he : ∀ x ∈ S.erase v,
      deg J S x = deg H (S.erase v) x + if x ∈ T then 1 else 0) (t : ℕ) :
    excess (entries J S S) t = (deg J S v - t) +
      excess (entries H (S.erase v) (S.erase v)) t +
      ((S.erase v).filter fun x => x ∈ T ∧ t ≤ deg H (S.erase v) x).card := by
  classical
  rw [entries_erase J S S hv, excess_cons, excess_entries, excess_entries,
    Finset.card_filter, Nat.add_assoc, ← Finset.sum_add_distrib, Nat.add_comm (∑ x ∈ S.erase v, _) _]
  congr 1
  apply Finset.sum_congr rfl
  intro x hx
  rw [he x hx]
  by_cases hm : x ∈ T <;> by_cases ht : t ≤ deg H (S.erase v) x <;> simp [hm, ht] <;> omega

private theorem attach_dominates (H : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S)
    {T : Finset V} (hT : T ⊆ S.erase v) (hc : T.card = deg H S v)
    (hr : ∀ y ∈ T, ∀ x ∈ S.erase v, x ∉ T → deg H (S.erase v) x ≤ deg H (S.erase v) y) :
    dominates (entries (attach H v T) S S) (entries H S S) := by
  classical
  have hdeg : deg (attach H v T) S v = deg H S v :=
    (congrArg Finset.card (attach_neighbors H S hT)).trans hc
  have aux (t : ℕ) : ((S.erase v).filter (fun x => x ∈ neighbors H S v ∧
      t ≤ deg H (S.erase v) x)).card ≤
      ((S.erase v).filter (fun x => x ∈ T ∧ t ≤ deg H (S.erase v) x)).card := by
    by_cases ht : ∀ y ∈ T, t ≤ deg H (S.erase v) y
    · have he : (S.erase v).filter (fun x => x ∈ T ∧ t ≤ deg H (S.erase v) x) = T := by
        ext x
        exact ⟨fun hx => (Finset.mem_filter.mp hx).2.1,
          fun hx => Finset.mem_filter.mpr ⟨hT hx, hx, ht x hx⟩⟩
      rw [he, hc]
      exact Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2.1
    · push Not at ht
      obtain ⟨y, hy, hdy⟩ := ht
      apply Finset.card_le_card
      intro x hx
      obtain ⟨hx, _, hd⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hx, by
        by_contra hn
        exact (not_le_of_gt hdy) (hd.trans (hr y hy x hx hn)), hd⟩
  have h₁ (t : ℕ) := attachment_excess H (attach H v T) S hv T
    (fun x hx => attach_degree H S hv T (Finset.ne_of_mem_erase hx)) t
  have h₂ (t : ℕ) := attachment_excess H H S hv (neighbors H S v) (fun x hx => by
    rw [deg_after_erase H S hv]
    simp [mem_neighbors, Finset.mem_of_mem_erase hx]) t
  refine ⟨by simp, ?_, fun t => by have := aux t; rw [h₁, h₂, hdeg]; omega⟩
  rw [h₁, h₂, hdeg]
  have eq (U : Finset V) (hU : U ⊆ S.erase v) :
      (S.erase v).filter (fun x => x ∈ U ∧ 0 ≤ deg H (S.erase v) x) = U := by
    ext x
    simp only [Finset.mem_filter, Nat.zero_le, and_true]
    exact ⟨And.right, fun h => ⟨hU h, h⟩⟩
  rw [eq T hT, eq _ (neighbors_subset_erase H S v), hc]
  rfl


private theorem seqResidue_delete_le_add_one (H : SimpleGraph V) (S : Finset V)
    {v : V} (hv : v ∈ S) :
    seqResidue (entries H S S) ≤ seqResidue (entries H (S.erase v) (S.erase v)) + 1 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing H S v with
  | ind n ih =>
    by_cases hk0 : deg H S v = 0
    · rw [delete_zero_entries H S hv hk0, seqResidue_cons_zero]
    let B := S.erase v
    let k := deg H S v
    have hk : k ≤ B.card := Finset.card_le_card (neighbors_subset_erase H S v)
    obtain ⟨T, hT, hc, hr⟩ := exists_ranked H B hk
    let J := attach H v T
    have hjv : deg J S v = k :=
      (congrArg Finset.card (attach_neighbors H S hT)).trans hc
    have hJ (x : V) (hx : x ∈ B) :
        deg J S x = deg H B x + (if x ∈ T then 1 else 0) :=
      attach_degree H S hv T (Finset.ne_of_mem_erase hx)
    have hbase : entries J B B = entries H B B :=
      entries_congr (fun x hx => attach_base H S v T (Finset.ne_of_mem_erase hx))
    apply (seqResidue_mono ⟨J, S, rfl⟩ ⟨H, S, rfl⟩
      (attach_dominates H S hv hT hc hr)).trans
    have hTn : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, ha, hmax⟩ := T.exists_max_image (deg H B) hTn
    have haB := hT ha
    have hav := Finset.ne_of_mem_erase haB
    have haS := Finset.mem_of_mem_erase haB
    let m := deg H B a
    have hm (x : V) (hx : x ∈ B) : deg H B x ≤ m := by
      by_cases ht : x ∈ T
      · exact hmax x ht
      · exact hr a ha x hx ht
    have hJa : deg J S a = m + 1 := by simpa [ha, m] using hJ a haB
    have hbound (x : V) (hx : x ∈ B) : deg J S x ≤ m + 1 := by
      have := hm x hx
      rw [hJ x hx]
      split <;> omega
    by_cases hkm : m + 1 ≤ k
    · have hb : ∀ b ∈ entries J S B, b ≤ deg J S v := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_entries.mp hb
        exact (hbound x hx).trans (hjv ▸ hkm)
      have hh := delete_eq_reduce J S hv (by
        change ∀ y ∈ neighbors J S v, ∀ x ∈ B, x ∉ neighbors J S v → _
        rw [show neighbors J S v = T from attach_neighbors H S hT]
        intro y hy x hx hxt
        rw [hJ x hx, hJ y (hT hy)]
        simp [hy, hxt]
        exact (hr y hy x hx hxt).trans (Nat.le_succ _))
      rw [entries_erase J S S hv, seqResidue_step (by omega : 0 < deg J S v) hb,
        step_cons hb, ← hh, hbase]
      exact Nat.le_succ _
    · obtain ⟨U, hU, hUc, hUr⟩ := exists_top H B a
      obtain ⟨K, hK, hKn⟩ := top_neighbors H B haB U hU hUc hUr
      let L := attach K v T
      have hLS : entries L S S = entries J S S := by
        apply entries_congr
        intro x hx
        by_cases hxv : x = v
        · subst x
          exact congrArg Finset.card
            ((attach_neighbors K S hT).trans (attach_neighbors H S hT).symm)
        · rw [attach_degree K S hv T hxv, hJ x (Finset.mem_erase.mpr ⟨hxv, hx⟩),
            hK x (Finset.mem_erase.mpr ⟨hxv, hx⟩)]
      have hB : ∀ b ∈ entries H B (B.erase a), b ≤ m := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_entries.mp hb
        exact hm x (Finset.mem_of_mem_erase hx)
      have hmpos : 0 < m := by omega
      have hKr : entries K (B.erase a) (B.erase a) =
          reduce m (entries H B (B.erase a)) := by
        have he := delete_eq_reduce K B haB (by
          rw [hKn]
          intro y hy x hx hxt
          rw [hK x (Finset.mem_of_mem_erase hx), hK y (Finset.mem_of_mem_erase (hU hy))]
          exact hUr y hy x hx hxt)
        rw [hK a haB, entries_congr (J := H)
          (fun x hx => hK x (Finset.mem_of_mem_erase hx))] at he
        exact he
      have he : entries L ((S.erase a).erase v) ((S.erase a).erase v) =
          entries K (B.erase a) (B.erase a) := by
        have hswap : (S.erase a).erase v = B.erase a := by
          ext x
          simp only [B, Finset.mem_erase]
          tauto
        rw [hswap]
        apply entries_congr
        intro x hx
        have hxv := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx : x ∈ B)
        unfold deg
        apply congrArg Finset.card
        ext y
        have hyv (hy : y ∈ B.erase a) := Finset.ne_of_mem_erase
          (Finset.mem_of_mem_erase hy : y ∈ S.erase v)
        simp only [mem_neighbors]
        constructor <;> rintro ⟨hy, hxy⟩ <;> exact ⟨hy, by simpa [L, attach, hxv, hyv hy] using hxy⟩
      have hrec := ih (S.erase a).card (hn ▸ Finset.card_erase_lt_of_mem haS)
        L (S.erase a) (Finset.mem_erase.mpr ⟨hav.symm, hv⟩) rfl
      rw [he, hKr, ← step_cons hB, ← seqResidue_step hmpos hB, ← entries_erase H B B haB] at hrec
      have hLa : deg L S a = m + 1 := by
        rw [attach_degree K S hv T hav, hK a haB]
        simp [ha, m]
      have htail : ∀ b ∈ entries L S (S.erase a), b ≤ deg L S a := by
        intro b hb
        obtain ⟨x, hx, rfl⟩ := mem_entries.mp hb
        have hxS := Finset.mem_of_mem_erase hx
        rw [hLa]
        by_cases hxv : x = v
        · subst x
          have eq : deg L S v = k :=
            (congrArg Finset.card (attach_neighbors K S hT)).trans hc
          omega
        · have hxB : x ∈ B := Finset.mem_erase.mpr ⟨hxv, hxS⟩
          rw [attach_degree K S hv T hxv, hK x hxB]
          have := hm x hxB
          split <;> omega
      have hdom := delete_dominates L S haS
      have hg : Graphic V (deg L S a ::ₘ entries L S (S.erase a)) :=
        ⟨L, S, entries_erase L S S haS⟩
      rw [← hLS, entries_erase L S S haS, seqResidue_step (by omega : 0 < deg L S a) htail,
        step_cons htail]
      exact (seqResidue_mono ⟨L, S.erase a, rfl⟩ (graphic_step hg).1 hdom).trans hrec

/-- The residue loses at most one under a single vertex deletion. -/
theorem residue_delete_le_add_one [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (v : V) [DecidableRel (H.induce ({v}ᶜ : Set V)).Adj] :
    residue H ≤ residue (H.induce ({v}ᶜ : Set V)) + 1 := by
  rw [residue_univ, residue_induce_compl_singleton]
  exact seqResidue_delete_le_add_one H Finset.univ (Finset.mem_univ v)



private theorem seqResidue_le_induce_add (H : SimpleGraph V) (S T : Finset V) (h : T ⊆ S) :
    seqResidue (entries H S S) ≤ seqResidue (entries H T T) + (S.card - T.card) := by
  classical
  induction n : S.card using Nat.strong_induction_on generalizing S with
  | ind k ih =>
    by_cases he : S = T
    · subst S
      simp
    obtain ⟨v, hv, hvT⟩ := Finset.not_subset.mp (fun ht => he (Finset.Subset.antisymm ht h))
    have hsub : T ⊆ S.erase v := fun x hx =>
      Finset.mem_erase.mpr ⟨fun e => hvT (e ▸ hx), h hx⟩
    have hr := ih _ (n ▸ Finset.card_erase_lt_of_mem hv) _ hsub rfl
    have hd := seqResidue_delete_le_add_one H S hv
    have hc := Finset.card_erase_add_one hv
    have ht := Finset.card_le_card hsub
    omega

/-- Passing to an induced subgraph cannot increase Havel–Hakimi depth. -/
theorem residue_le_induce_add [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (S : Finset V) [DecidableRel (H.induce (S : Set V)).Adj] :
    residue H ≤ residue (H.induce (S : Set V)) + (Fintype.card V - S.card) := by
  rw [residue_univ, residue_induce_finset H S _ rfl, ← Finset.card_univ]
  exact seqResidue_le_induce_add H Finset.univ S (Finset.subset_univ _)

omit [DecidableEq V] in
/-- Isomorphic finite graphs have the same residue. -/
theorem residue_iso [Fintype V] {W : Type*} [Fintype W] {H : SimpleGraph V}
    {J : SimpleGraph W} [DecidableRel H.Adj] [DecidableRel J.Adj] (e : H ≃g J) :
    residue H = residue J := by
  classical
  have he : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) := by
    ext x
    simp
  unfold residue
  congr 2
  conv_rhs => rw [← congrArg Finset.val he, Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => (e.degree_eq x).symm


private theorem entries_disjSum {W : Type*} [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W) (S : Finset V) (T : Finset W) :
    entries (G ⊕g H) (S.disjSum T) (S.disjSum T) = entries G S S + entries H T T := by
  have hl (v : V) : neighbors (G ⊕g H) (S.disjSum T) (Sum.inl v) =
      (neighbors G S v).map Function.Embedding.inl := by
    ext z
    cases z <;> simp [mem_neighbors]
  have hr (w : W) : neighbors (G ⊕g H) (S.disjSum T) (Sum.inr w) =
      (neighbors H T w).map Function.Embedding.inr := by
    ext z
    cases z <;> simp [mem_neighbors]
  have hdl (v : V) : deg (G ⊕g H) (S.disjSum T) (Sum.inl v) = deg G S v := by
    simp [deg, hl]
  have hdr (w : W) : deg (G ⊕g H) (S.disjSum T) (Sum.inr w) = deg H T w := by
    simp [deg, hr]
  simp only [entries, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add,
    Multiset.map_map, Function.comp_def, hdl, hdr]

private theorem graphic_add {p q : Seq} (hp : Graphic V p) (hq : Graphic V q) :
    Graphic (V ⊕ V) (p + q) := by
  obtain ⟨G, S, hS⟩ := hp
  obtain ⟨H, T, hT⟩ := hq
  exact ⟨G ⊕g H, S.disjSum T, by rw [entries_disjSum, hS, hT]⟩

private theorem excess_add (p q : Seq) (t : ℕ) :
    excess (p + q) t = excess p t + excess q t := by
  simp [excess]

private theorem seqResidue_add_le {p q : Seq} (hp : Graphic V p) (hq : Graphic V q) :
    seqResidue (p + q) ≤ seqResidue p + seqResidue q := by
  induction hn : p.card + q.card using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    have left {a : ℕ} {r s : Seq}
        (hr : Graphic V (a ::ₘ r)) (hs : Graphic V s)
        (hlen : (a ::ₘ r).card + s.card = n) (ha : 0 < a)
        (hb : ∀ b ∈ r + s, b ≤ a) :
        seqResidue ((a ::ₘ r) + s) ≤ seqResidue (a ::ₘ r) + seqResidue s := by
      have hbr : ∀ b ∈ r, b ≤ a := fun b h => hb b (Multiset.mem_add.mpr (Or.inl h))
      have hg := graphic_add hr hs
      rw [Multiset.cons_add] at hg ⊢
      have hstep := graphic_step hr
      have hall := graphic_step hg
      rw [seqResidue_step ha hb, step_cons hb, seqResidue_step ha hbr, step_cons hbr]
      have hm : dominates (reduce a r + s) (reduce a (r + s)) := by
        refine ⟨by simp, ?_, ?_⟩
        · simp only [excess_add, excess_cons, Nat.sub_zero] at *
          omega
        · intro t
          simp only [excess_add, excess_reduce]
          have := excess_succ s t
          omega
      have hrec := ih ((reduce a r).card + s.card)
        (by simp only [card_reduce, Multiset.card_cons] at *; omega)
        hstep.1 hs rfl
      exact (seqResidue_mono (graphic_add hstep.1 hs) hall.1 hm).trans hrec
    by_cases hz : excess (p + q) 0 = 0
    · rw [excess_add] at hz
      rw [seqResidue_of_zero (show excess (p + q) 0 = 0 by rw [excess_add]; omega),
        seqResidue_of_zero (show excess p 0 = 0 by omega),
        seqResidue_of_zero (show excess q 0 = 0 by omega), Multiset.card_add]
    obtain ⟨a, r, he, hb⟩ := exists_max_cons (s := p + q) (by
      intro h
      exact hz (by simp [h, excess]))
    have ha : 0 < a := by
      by_contra! h
      exact hz ((excess_zero_iff _ _).mpr fun b hm => by
        rw [he] at hm
        rcases Multiset.mem_cons.mp hm with rfl | hm
        · exact h
        · exact (hb b hm).trans h)
    have ham : a ∈ p + q := by rw [he]; simp
    rcases Multiset.mem_add.mp ham with hap | haq
    · obtain ⟨s, rfl⟩ : ∃ s, p = a ::ₘ s := ⟨p.erase a, (cons_erase hap).symm⟩
      have hrest : s + q = r := by
        simpa only [Multiset.cons_add, Multiset.cons_inj_right] using he
      exact left hp hq hn ha (hrest.symm ▸ hb)
    · obtain ⟨s, rfl⟩ : ∃ s, q = a ::ₘ s := ⟨q.erase a, (cons_erase haq).symm⟩
      have hrest : s + p = r := by
        simpa only [add_comm p, Multiset.cons_add, Multiset.cons_inj_right] using he
      have h := left hq hp (by omega) ha (hrest.symm ▸ hb)
      simpa only [add_comm (a ::ₘ s) p, Nat.add_comm (seqResidue (a ::ₘ s))] using h

omit [DecidableEq V] in
/-- The Havel–Hakimi residue of a disjoint union is subadditive. -/
theorem residue_disjSum_le [Fintype V] {W : Type*} [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G ⊕g H).Adj] :
    residue (G ⊕g H) ≤ residue G + residue H := by
  classical
  rw [residue_univ, residue_univ G, residue_univ H]
  have hU : (Finset.univ : Finset V).disjSum (Finset.univ : Finset W) = Finset.univ := by
    ext z
    cases z <;> simp
  rw [← hU, entries_disjSum]
  have hl : Graphic (V ⊕ W) (entries G Finset.univ Finset.univ) :=
    ⟨G ⊕g H, (Finset.univ : Finset V).disjSum (∅ : Finset W), by
      rw [entries_disjSum]; simp [entries]⟩
  have hr : Graphic (V ⊕ W) (entries H Finset.univ Finset.univ) :=
    ⟨G ⊕g H, (∅ : Finset V).disjSum (Finset.univ : Finset W), by
      rw [entries_disjSum]; simp [entries]⟩
  exact seqResidue_add_le hl hr

private theorem reduce_zero (s : Seq) : reduce 0 s = s := by
  simp [reduce, rawReduce]

private theorem reduce_cons_picked {a k : ℕ} {r : Seq}
    (_ha : 0 < a) (hk : above r a < k) :
    reduce k (a ::ₘ r) = (a - 1) ::ₘ reduce (k - 1) r := by
  apply eq_of_excess (by simp)
  intro t
  simp only [excess_reduce, excess_cons]
  by_cases h : t < a
  · omega
  · have hn := (le_above_of_threshold (s := r) (show a ≤ t by omega)).trans_lt hk
    have he := excess_succ r t
    omega

private theorem degreeOne_layoff_has_untouched_entry {a : ℕ} {r : Seq}
    (hg : Graphic V (a ::ₘ 1 ::ₘ r)) (ha : 1 < a)
    (hm : 0 < above r (a - 1)) (hb : ∀ d ∈ r, d ≤ a) :
    a ≤ above r 0 := by
  obtain ⟨G, S, hs⟩ := hg
  obtain ⟨v, hv, hdv⟩ := mem_entries.mp (show a ∈ entries G S S by rw [hs]; simp)
  have hvseq : entries G S (S.erase v) = 1 ::ₘ r := by
    simpa only [hdv, Multiset.cons_inj_right] using (entries_erase G S S hv).symm.trans hs
  obtain ⟨z, hz, hdz⟩ := mem_entries.mp (show 1 ∈ entries G S (S.erase v) by rw [hvseq]; simp)
  have hzS := Finset.mem_of_mem_erase hz
  have hr : entries G S ((S.erase v).erase z) = r := by
    simpa only [hdz, Multiset.cons_inj_right] using
      (entries_erase G S (S.erase v) hz).symm.trans hvseq
  obtain ⟨d, hd⟩ := Multiset.card_pos_iff_exists_mem.mp hm
  obtain ⟨hmem, hdlarge⟩ := Multiset.mem_filter.mp hd
  have hda : d = a := by have := hb d hmem; omega
  obtain ⟨w, hw, hdw⟩ := mem_entries.mp (show a ∈ entries G S ((S.erase v).erase z) by
    rwa [hr, ← hda])
  have hwv := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
  have hwS := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
  have hex : ∃ x ∈ S, deg G S x = a ∧ x ≠ z ∧ ¬G.Adj x z := by
    by_cases h : G.Adj v z
    · refine ⟨w, hwS, hdw, (Finset.mem_erase.mp hw).1, fun h' => ?_⟩
      have hle : ({v, w} : Finset V) ⊆ neighbors G S z := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_neighbors.mpr ⟨hv, h.symm⟩
        · exact mem_neighbors.mpr ⟨hwS, h'.symm⟩
      have hc := Finset.card_le_card hle
      change ({v, w} : Finset V).card ≤ deg G S z at hc
      simp [hwv.symm, hdz] at hc
    · exact ⟨v, hv, hdv, (Finset.mem_erase.mp hz).1.symm, h⟩
  obtain ⟨x, hx, hdx, hxz, hnot⟩ := hex
  let P := S.filter (fun u => 0 < deg G S u)
  have hxP : x ∈ P := Finset.mem_filter.mpr ⟨hx, by omega⟩
  have hzP : z ∈ P := Finset.mem_filter.mpr ⟨hzS, by omega⟩
  have hsub : neighbors G S x ⊆ (P.erase x).erase z := by
    intro y hy
    obtain ⟨hyS, e⟩ := mem_neighbors.mp hy
    refine Finset.mem_erase.mpr ⟨fun he => hnot (he ▸ e), ?_⟩
    exact Finset.mem_erase.mpr ⟨e.ne.symm, Finset.mem_filter.mpr ⟨hyS,
      Finset.card_pos.mpr ⟨x, mem_neighbors.mpr ⟨hx, e.symm⟩⟩⟩⟩
  have hcard := Finset.card_le_card hsub
  change deg G S x ≤ ((P.erase x).erase z).card at hcard
  rw [hdx, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxz.symm, hzP⟩),
    Finset.card_erase_of_mem hxP] at hcard
  have hc : P.card = above r 0 + 2 := by
    dsimp [P]
    rw [← above_entries, hs]
    simp only [above_cons, if_pos (by omega : 0 < a), if_pos (by decide : 0 < (1 : ℕ))]
  omega

private theorem seqResidue_layoff_one_le {s : Seq} (hg : Graphic V (1 ::ₘ s)) :
    seqResidue (reduce 1 s) ≤ seqResidue (1 ::ₘ s) := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases hs : ∀ b ∈ s, b ≤ 1
    · rw [seqResidue_step (by decide : 0 < (1 : ℕ)) hs, step_cons hs]
    push Not at hs
    obtain ⟨b, hb, hb'⟩ := hs
    have hne : s ≠ 0 := by intro e; simp [e] at hb
    obtain ⟨a, r, rfl, haMax⟩ := exists_max_cons hne
    have ha : 1 < a := by
      rcases Multiset.mem_cons.mp hb with rfl | hr
      · omega
      · have := haMax b hr; omega
    have h₀ : Graphic V (a ::ₘ 1 ::ₘ r) := by
      rwa [Multiset.cons_swap a 1]
    have hmax : ∀ d ∈ 1 ::ₘ r, d ≤ a := by
      intro d hd
      rcases Multiset.mem_cons.mp hd with rfl | hm
      · omega
      · exact haMax d hm
    have hmain := graphic_step h₀
    have hother := graphic_step hg
    rw [Multiset.cons_swap 1 a, seqResidue_step (show 0 < a by omega) hmax, step_cons hmax]
    have untouched (h : a ≤ above r 0) :
        seqResidue (reduce 1 (reduce a r)) ≤ seqResidue (reduce a (1 ::ₘ r)) := by
      have he : reduce a (1 ::ₘ r) = 1 ::ₘ reduce a r :=
        reduce_cons_unselected (by decide : 0 < (1 : ℕ)) h
      rw [he] at hmain ⊢
      exact ih (reduce a r).card (by simp only [card_reduce, Multiset.card_cons] at *; omega)
        hmain.1 rfl
    by_cases hmany : 0 < above r (a - 1)
    · have he : reduce 1 (a ::ₘ r) = a ::ₘ reduce 1 r :=
        reduce_cons_unselected (show 0 < a by omega) hmany
      rw [he, seqResidue_step (show 0 < a by omega) (bound_reduce haMax),
        step_cons (bound_reduce haMax), reduce_comm]
      exact untouched (degreeOne_layoff_has_untouched_entry h₀ ha hmany haMax)
    have hnone : ∀ d ∈ r, d ≤ a - 1 :=
      (above_eq_zero_iff _ _).mp (by omega)
    have he : reduce 1 (a ::ₘ r) = (a - 1) ::ₘ r :=
      reduce_cons_selected (k := 0) haMax |>.trans (by rw [reduce_zero])
    have hotherStep := graphic_step (he ▸ hother.1)
    rw [he, seqResidue_step (show 0 < a - 1 by omega) hnone, step_cons hnone]
    by_cases hpick : above r 1 < a
    · rw [reduce_cons_picked (by decide : 0 < (1 : ℕ)) hpick, Nat.sub_self, seqResidue_cons_zero]
      omega
    have hleave : a ≤ above r 0 := by
      have := le_above_of_threshold (s := r) (by decide : 0 ≤ 1)
      omega
    apply le_trans _ (untouched hleave)
    have hrn : r ≠ 0 := by
      intro e
      simp [e, above] at hpick
      omega
    obtain ⟨c, t, rfl, hc⟩ := exists_max_cons hrn
    have hcpos : 0 < c := by
      by_contra! h
      have hz : above (c ::ₘ t) 1 = 0 :=
        (above_eq_zero_iff _ _).mpr fun d hd => by
          rcases Multiset.mem_cons.mp hd with rfl | ht
          · omega
          · have := hc d ht; omega
      omega
    have heReduc : reduce 1 (c ::ₘ t) = (c - 1) ::ₘ t :=
      reduce_cons_selected (k := 0) hc |>.trans (by rw [reduce_zero])
    have hA := reduce_cons_unselected (a := 1) (by decide)
      (show a ≤ above (c ::ₘ t) (1 - 1) from hleave)
    rw [hA] at hmain
    have hAstep := graphic_step hmain.1
    have hp_q : excess (reduce (a - 1) (c ::ₘ t)) 0 =
        excess (reduce 1 (reduce a (c ::ₘ t))) 0 + 2 := by
      simp only [excess_cons, Nat.sub_zero] at *
      rw [he] at hother
      simp only [excess_cons, Nat.sub_zero] at hother
      omega
    have hpaired : Paired (reduce 1 (reduce a (c ::ₘ t))) (reduce (a - 1) (c ::ₘ t)) := by
      rw [reduce_comm 1 a, heReduc]
      have hde : c - 1 + 1 = c := by omega
      nth_rw 2 [← hde]
      apply Paired.raised
      intro d hd
      rcases Multiset.mem_cons.mp hd with rfl | hd
      · have := hnone c (by simp); omega
      · have := hnone d (by simp [hd]); omega
    exact paired_residue_le (n := (c ::ₘ t).card + 1)
      (fun _ hp hq hdom => seqResidue_mono hp hq hdom)
      (by simp) hAstep.1 hotherStep.1 hpaired (by simp) hp_q

private theorem reduce_full_prefix (k : ℕ) (p r : Seq) (hk : p.card ≤ k)
    (horder : ∀ x ∈ p, ∀ y ∈ r, y ≤ x) :
    reduce k (p + r) = p.map (· - 1) + reduce (k - p.card) r := by
  induction hn : p.card using Nat.strong_induction_on generalizing p k with
  | ind n ih =>
    by_cases hz : p = 0
    · subst p
      have hzero : n = 0 := by simpa using hn.symm
      simp [hzero]
    obtain ⟨a, s, rfl, hmax⟩ := exists_max_cons hz
    have htail : ∀ d ∈ s + r, d ≤ a := by
      intro d hd
      rcases Multiset.mem_add.mp hd with hs | hr
      · exact hmax d hs
      · exact horder a (by simp) d hr
    have hRec := ih s.card (by simp only [Multiset.card_cons] at hn; omega) (k - 1)
      s (by simp only [Multiset.card_cons] at hk; omega)
      (fun x hx => horder x (Multiset.mem_cons_of_mem hx)) rfl
    have hkpos : k = (k - 1) + 1 := by simp only [Multiset.card_cons] at hk; omega
    rw [Multiset.cons_add, hkpos, reduce_cons_selected htail]
    rw [← hkpos, hRec]
    simp only [Multiset.map_cons, Multiset.cons_add, Multiset.card_cons]
    have hn' : n = s.card + 1 := by simpa using hn.symm
    rw [hn', show k - 1 - s.card = k - (s.card + 1) by omega]

private theorem reduce_replicated_max (a n k : ℕ) (r : Seq) (hk : k ≤ n)
    (hmax : ∀ d ∈ r, d ≤ a) :
    reduce k (Multiset.replicate n a + r) =
      Multiset.replicate (n - k) a + Multiset.replicate k (a - 1) + r := by
  have hn : n = k + (n - k) := by omega
  conv_lhs => rw [hn, Multiset.replicate_add, add_assoc]
  rw [reduce_full_prefix k _ _ (by simp) (by
    intro x hx y hy
    rw [Multiset.eq_of_mem_replicate hx]
    rcases Multiset.mem_add.mp hy with h | h
    · rw [Multiset.eq_of_mem_replicate h]
    · exact hmax y h)]
  simp [Multiset.map_replicate, reduce_zero, add_comm,
    ← add_assoc]

private theorem above_reduce_le (k : ℕ) (r : Seq) (t : ℕ) :
    above (reduce k r) t ≤ above r t := by
  have h (l : List ℕ) (k : ℕ) :
      above (↑(rawReduce k l) : Seq) t ≤ above (↑l : Seq) t := by
    induction l generalizing k with
    | nil => simp [rawReduce]
    | cons d l ih =>
      cases k with
      | zero => exact le_rfl
      | succ k =>
        change above ((d - 1) ::ₘ (↑(rawReduce k l) : Seq)) t ≤ above (d ::ₘ ↑l) t
        have := ih k
        simp only [above_cons]
        split <;> split <;> omega
  simpa only [reduce, coe_sorted] using h (sorted r) k

private theorem reduce_lower_one (k : ℕ) (r : Seq) :
    reduce (k + 1) r = reduce k r ∨
      ∃ a s, 0 < a ∧ reduce (k + 1) r = (a - 1) ::ₘ s ∧ reduce k r = a ::ₘ s := by
  have aux (l : List ℕ) (k : ℕ) :
      (↑(rawReduce (k + 1) l) : Seq) = ↑(rawReduce k l) ∨
        ∃ a s, 0 < a ∧ (↑(rawReduce (k + 1) l) : Seq) = (a - 1) ::ₘ s ∧
          (↑(rawReduce k l) : Seq) = a ::ₘ s := by
    induction l generalizing k with
    | nil => simp [rawReduce]
    | cons d l ih =>
      cases k with
      | zero =>
        change ((d - 1) ::ₘ (↑l : Seq)) = d ::ₘ ↑l ∨
          ∃ a s, 0 < a ∧ (d - 1) ::ₘ (↑l : Seq) = (a - 1) ::ₘ s ∧
            d ::ₘ (↑l : Seq) = a ::ₘ s
        by_cases hd : 0 < d
        · exact Or.inr ⟨d, ↑l, hd, rfl, rfl⟩
        · have h : d = 0 := by omega
          left
          simp [h]
      | succ k =>
        change ((d - 1) ::ₘ (↑(rawReduce (k + 1) l) : Seq)) = (d - 1) ::ₘ ↑(rawReduce k l) ∨
          ∃ a s, 0 < a ∧ (d - 1) ::ₘ (↑(rawReduce (k + 1) l) : Seq) = (a - 1) ::ₘ s ∧
            (d - 1) ::ₘ (↑(rawReduce k l) : Seq) = a ::ₘ s
        rcases ih k with h | ⟨a, s, ha, h₁, h₂⟩
        · exact Or.inl (congrArg (Multiset.cons (d - 1)) h)
        · exact Or.inr ⟨a, (d - 1) ::ₘ s, ha, by rw [h₁, Multiset.cons_swap],
            by rw [h₂, Multiset.cons_swap]⟩
  exact aux (sorted r) k

private theorem above_add (p r : Seq) (t : ℕ) :
    above (p + r) t = above p t + above r t := by
  simp [above]

private theorem split_at_max {a : ℕ} {r : Seq} (h : ∀ d ∈ r, d ≤ a) (ha : 0 < a) :
    ∃ s, r = Multiset.replicate (above r (a - 1)) a + s ∧ ∀ d ∈ s, d ≤ a - 1 := by
  induction r using Multiset.induction_on with
  | empty => exact ⟨0, by simp [above], by simp⟩
  | cons d r ih =>
    obtain ⟨s, hr, hs⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    have hd := h d (Multiset.mem_cons_self _ _)
    by_cases he : d = a
    · subst d
      refine ⟨s, ?_, hs⟩
      rw [above_cons, if_pos (by omega), Multiset.replicate_succ, Multiset.cons_add]
      exact congrArg (Multiset.cons a) hr
    · refine ⟨d ::ₘ s, ?_, ?_⟩
      · rw [above_cons, if_neg (by omega), Nat.add_zero, Multiset.add_cons]
        exact congrArg (Multiset.cons d) hr
      · intro x hx
        rcases Multiset.mem_cons.mp hx with rfl | hx
        · omega
        · exact hs x hx

-- Removing the first, larger group decreases both levels simultaneously.
-- The same number of largest entries in the tail is reduced on each step.
private theorem seqResidue_two_levels (m l c cut : ℕ) (r : Seq)
    (hcut : cut ≤ l + c) (hcount : above r cut ≤ c + 1)
    (hmax : 0 < m → ∀ d ∈ r, d ≤ m + l + c - 1) :
    seqResidue (Multiset.replicate m (m + l + c) +
      Multiset.replicate l (m + l + c - 1) + r) =
      seqResidue (Multiset.replicate l (l + c - 1) + (reduce (c + 1))^[m] r) := by
  induction m generalizing r with
  | zero => simp
  | succ m ih =>
    let a := m.succ + l + c
    have ha : 0 < a := by dsimp [a]; omega
    let upper := Multiset.replicate m a + Multiset.replicate l (a - 1)
    have hbound : ∀ d ∈ upper + r, d ≤ a := by
      intro d hd
      rcases Multiset.mem_add.mp hd with hd | hd
      · rcases Multiset.mem_add.mp hd with e | e
        · rw [Multiset.eq_of_mem_replicate e]
        · rw [Multiset.eq_of_mem_replicate e]; omega
      · have := hmax (by omega) d hd
        change _ ≤ a - 1 at this
        omega
    have hprefix : ∀ x ∈ upper, ∀ y ∈ r, y ≤ x := by
      intro x hx y hy
      have hy' := hmax (by omega) y hy
      change _ ≤ a - 1 at hy'
      rcases Multiset.mem_add.mp hx with e | e
      · rw [Multiset.eq_of_mem_replicate e]; omega
      · rwa [Multiset.eq_of_mem_replicate e]
    have hcard : a - upper.card = c + 1 := by
      simp [upper, a]
      omega
    have hcard' : upper.card ≤ a := by simp [upper, a]; omega
    have he : Multiset.replicate m.succ a + Multiset.replicate l (a - 1) + r =
        a ::ₘ (upper + r) := by simp [upper, Multiset.replicate_succ, Multiset.cons_add]
    change seqResidue (Multiset.replicate m.succ a + Multiset.replicate l (a - 1) + r) = _
    rw [he, seqResidue_step ha hbound, step_cons hbound, reduce_full_prefix a upper r hcard' hprefix,
      hcard, Function.iterate_succ_apply]
    have hnewCount : above (reduce (c + 1) r) cut ≤ c + 1 :=
      (above_reduce_le _ _ _).trans hcount
    have hnewMax (hm : 0 < m) : ∀ d ∈ reduce (c + 1) r, d ≤ m + l + c - 1 := by
      apply bound_reduce_of_above
      · intro d hd
        have := hmax (by omega) d hd
        omega
      · exact (le_above_of_threshold (by omega : cut ≤ m + l + c - 1)).trans hcount
    have e₁ : a - 1 = m + l + c := by dsimp [a]; omega
    have e₂ : a - 1 - 1 = m + l + c - 1 := by omega
    simpa only [upper, Multiset.map_add, Multiset.map_replicate, e₁, e₂] using
      ih (reduce (c + 1) r) hnewCount hnewMax

private theorem reduce_iterate_comm (a b m : ℕ) (r : Seq) :
    (reduce a)^[m] (reduce b r) = reduce b ((reduce a)^[m] r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, reduce_comm a b]

private theorem bound_iterate_reduce (k m cut M : ℕ) (r : Seq)
    (hcut : cut + m ≤ M) (hcount : above r cut ≤ k) (hmax : ∀ d ∈ r, d ≤ M) :
    ∀ d ∈ (reduce k)^[m] r, d ≤ M - m := by
  induction m generalizing r M with
  | zero => simpa using hmax
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    have hcut' : cut + m ≤ M - 1 := by omega
    have hcnt := (above_reduce_le k r cut).trans hcount
    have hmax' : ∀ d ∈ reduce k r, d ≤ M - 1 :=
      bound_reduce_of_above (fun d hd => by have := hmax d hd; omega)
        ((le_above_of_threshold (by omega : cut ≤ M - 1)).trans hcount)
    exact fun d hd => (ih (M - 1) (reduce k r) hcut' hcnt hmax' d hd).trans (by omega)

private theorem layoff_many_maxima (m b c : ℕ) (s : Seq) (hm : 0 < m) (hb : 1 < b)
    (hcount : above s (b - 1) ≤ c) (hmax : ∀ d ∈ s, d ≤ m + b + c - 1) :
    seqResidue (reduce b (Multiset.replicate (m + b) (m + b + c) + s)) =
      seqResidue (reduce (b - 1)
        (Multiset.replicate (m + b - 1) (m + b + c - 1) + reduce c s)) := by
  let a := m + b + c
  have hle : ∀ d ∈ s, d ≤ a := fun d hd => (hmax d hd).trans (by omega)
  rw [reduce_replicated_max a (m + b) b s (by omega) hle]
  rw [show m + b - b = m by omega]
  rw [seqResidue_two_levels m b c (b - 1) s (by omega) (by omega) (fun _ => hmax)]
  have hlow : ∀ d ∈ reduce c s, d ≤ a - 2 :=
    bound_reduce_of_above (fun d hd => by have := hmax d hd; omega)
      ((le_above_of_threshold (by dsimp [a]; omega : b - 1 ≤ a - 2)).trans hcount)
  rw [reduce_replicated_max (a - 1) (m + b - 1) (b - 1) (reduce c s) (by omega)
    (fun d hd => (hlow d hd).trans (by omega))]
  rw [show m + b - 1 - (b - 1) = m by omega,
    show a - 1 - 1 = m + (b - 1) + c - 1 by dsimp [a]; omega,
    show a - 1 = m + (b - 1) + c by dsimp [a]; omega]
  have hnew : ∀ d ∈ reduce c s, d ≤ m + (b - 1) + c - 1 :=
    fun d hd => (hlow d hd).trans (by dsimp [a]; omega)
  have hc : above (reduce c s) (b - 1) ≤ c + 1 :=
    (above_reduce_le _ _ _).trans (by omega)
  rw [seqResidue_two_levels m (b - 1) c (b - 1) (reduce c s) (by omega) hc (fun _ => hnew)]
  let tail := (reduce (c + 1))^[m] s
  have htail : ∀ d ∈ tail, d ≤ b + c - 1 := by
    intro d hd
    have h := bound_iterate_reduce (c + 1) m (b - 1) (a - 1) s
      (by dsimp [a]; omega) (by omega) hmax d hd
    dsimp [a] at h
    omega
  have hfront : Multiset.replicate b (b + c - 1) + tail =
      (b + c - 1) ::ₘ (Multiset.replicate (b - 1) (b + c - 1) + tail) := by
    nth_rw 1 [show b = (b - 1) + 1 by omega]
    simp only [Multiset.replicate_succ, Multiset.cons_add]
  change seqResidue (Multiset.replicate b (b + c - 1) + tail) =
    seqResidue (Multiset.replicate (b - 1) (b - 1 + c - 1) + (reduce (c + 1))^[m] (reduce c s))
  have hmaxTail : ∀ d ∈ Multiset.replicate (b - 1) (b + c - 1) + tail, d ≤ b + c - 1 := by
    intro d hd
    rcases Multiset.mem_add.mp hd with hr | hr
    · rw [Multiset.eq_of_mem_replicate hr]
    · exact htail d hr
  rw [hfront, seqResidue_step (show 0 < b + c - 1 by omega) hmaxTail, step_cons hmaxTail,
    reduce_full_prefix _ _ _ (by simp; omega) (fun x hx y hy =>
      (Multiset.eq_of_mem_replicate hx).symm ▸ htail y hy)]
  simp only [Multiset.map_replicate, Multiset.card_replicate,
    show b + c - 1 - (b - 1) = c by omega,
    show b + c - 1 - 1 = b - 1 + c - 1 by omega, reduce_iterate_comm, tail]

private theorem above_replicate (n a t : ℕ) :
    above (Multiset.replicate n a) t = if t < a then n else 0 := by
  induction n with
  | zero => simp [above]
  | succ n ih => rw [Multiset.replicate_succ, above_cons, ih]; split <;> omega

private theorem seqResidue_layoff_le {b : ℕ} {s : Seq} (hg : Graphic V (b ::ₘ s)) :
    seqResidue (reduce b s) ≤ seqResidue (b ::ₘ s) := by
  induction hn : s.card using Nat.strong_induction_on generalizing b s with
  | ind n ih =>
    by_cases hzero : b = 0
    · subst b
      rw [reduce_zero, seqResidue_cons_zero]
      omega
    by_cases hone : b = 1
    · subst b
      exact seqResidue_layoff_one_le hg
    have hb : 1 < b := by omega
    by_cases hmax : ∀ d ∈ s, d ≤ b
    · rw [seqResidue_step (by omega : 0 < b) hmax, step_cons hmax]
    push Not at hmax
    obtain ⟨d, hd, hdb⟩ := hmax
    have hs : s ≠ 0 := by intro e; simp [e] at hd
    obtain ⟨a, r, rfl, haMax⟩ := exists_max_cons hs
    have hba : b < a := hdb.trans_le (by
      rcases Multiset.mem_cons.mp hd with rfl | h
      · rfl
      · exact haMax d h)
    have h₀ : Graphic V (a ::ₘ b ::ₘ r) := by rwa [Multiset.cons_swap a b]
    have ha : 0 < a := by omega
    have hmaxA : ∀ d ∈ b ::ₘ r, d ≤ a := by
      intro d hd
      rcases Multiset.mem_cons.mp hd with rfl | h
      · omega
      · exact haMax d h
    have hA := graphic_step h₀
    have hB := graphic_step hg
    rw [Multiset.cons_swap b a, seqResidue_step ha hmaxA, step_cons hmaxA]
    have followA {c : ℕ} {t : Seq} (he : reduce a (b ::ₘ r) = c ::ₘ t) :
        seqResidue (reduce c t) ≤ seqResidue (reduce a (b ::ₘ r)) := by
      have hg' := he ▸ hA.1
      have hc : t.card < n := by
        have he' := congrArg Multiset.card he
        simp only [card_reduce, Multiset.card_cons] at hn he'
        omega
      rw [he]
      exact ih t.card hc hg' rfl
    by_cases hBpick : above r (a - 1) < b
    · obtain ⟨eB, hBmax⟩ := reduced_selected ha haMax hBpick
      have hBs := graphic_step (eB ▸ hB.1)
      have ha' : 0 < a - 1 := by omega
      rw [eB, seqResidue_step ha' hBmax, step_cons hBmax]
      by_cases hApick : above r b < a
      · have eA := reduce_cons_picked (a := b) (by omega) hApick
        rw [reduce_comm]
        exact followA eA
      have hleave : a ≤ above r (b - 1) :=
        (show a ≤ above r b by omega).trans (le_above_of_threshold (by omega))
      have eA := reduce_cons_unselected (a := b) (by omega) hleave
      apply le_trans _ (followA eA)
      have hAs := graphic_step (eA ▸ hA.1)
      have hgap : excess (reduce (a - 1) (reduce (b - 1) r)) 0 =
          excess (reduce b (reduce a r)) 0 + 2 := by
        rw [eB] at hB
        rw [eA] at hA
        simp only [excess_cons, Nat.sub_zero] at *
        omega
      have hdifference : ∃ e t, 0 < e ∧ reduce b r = (e - 1) ::ₘ t ∧
          reduce (b - 1) r = e ::ₘ t := by
        have he := reduce_lower_one (b - 1) r
        rw [show b - 1 + 1 = b by omega] at he
        rcases he with he | he
        · have hpos : b ≤ above r 0 := by
            have hleave' : a ≤ above r 0 :=
              hleave.trans (le_above_of_threshold (Nat.zero_le (b - 1)))
            omega
          have hfirst := excess_reduce_exact b hpos
          have hsecond := excess_reduce_exact (b - 1) (s := r) (by omega : b - 1 ≤ above r 0)
          rw [he] at hfirst
          omega
        · exact he
      obtain ⟨e, t, he, ep, eq⟩ := hdifference
      have hp : ∀ d ∈ reduce b r, d ≤ a - 1 :=
        bound_reduce_of_above (fun d hd => (haMax d hd).trans (by omega)) (by omega)
      have hpaired : Paired (reduce b (reduce a r)) (reduce (a - 1) (reduce (b - 1) r)) := by
        rw [reduce_comm b a, ep, eq]
        have he' : e - 1 + 1 = e := by omega
        nth_rw 2 [← he']
        apply Paired.raised
        intro d hd
        have hm : d ∈ reduce b r := ep.symm ▸ hd
        have := hp d hm
        omega
      exact paired_residue_le (n := r.card + 1)
        (fun _ hp hq hdom => seqResidue_mono hp hq hdom)
        (by simp) hAs.1 hBs.1 hpaired (by simp) hgap
    have eB : reduce b (a ::ₘ r) = a ::ₘ reduce b r :=
      reduce_cons_unselected ha (by omega)
    by_cases hleave : a ≤ above r (b - 1)
    · have eA := reduce_cons_unselected (a := b) (by omega) hleave
      rw [eB, seqResidue_step ha (bound_reduce haMax), step_cons (bound_reduce haMax), reduce_comm]
      exact followA eA
    obtain ⟨tail, er, htail⟩ := split_at_max haMax ha
    let m := above r (a - 1) + 1 - b
    let c := a - (above r (a - 1) + 1)
    have hm : 0 < m := by dsimp [m]; omega
    have hcount := (le_above_of_threshold (s := r) (by omega : b - 1 ≤ a - 1))
    have heN : m + b = above r (a - 1) + 1 := by dsimp [m]; omega
    have haeq : a = m + b + c := by dsimp [c]; omega
    have er' : r = Multiset.replicate (m + b - 1) a + tail := by
      conv_lhs => rw [er]
      rw [heN, Nat.add_sub_cancel]
    have htCount : above tail (b - 1) ≤ c := by
      have he : above r (b - 1) = (m + b - 1) + above tail (b - 1) := by
        conv_lhs => rw [er']
        rw [above_add, above_replicate, if_pos (by omega)]
      dsimp [c]; omega
    have eA : reduce a (b ::ₘ r) =
        (b - 1) ::ₘ (Multiset.replicate (m + b - 1) (a - 1) + reduce c tail) := by
      rw [er', ← Multiset.add_cons,
        reduce_full_prefix a _ _ (by simp; omega) (by
          intro x hx y hy
          rw [Multiset.eq_of_mem_replicate hx]
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · omega
          · have := htail y hy; omega)]
      simp only [Multiset.map_replicate, Multiset.card_replicate]
      rw [show a - (m + b - 1) = c + 1 by omega,
        reduce_cons_picked (a := b) (by omega) (by
          have := le_above_of_threshold (s := tail) (by omega : b - 1 ≤ b)
          omega), Nat.add_sub_cancel, Multiset.add_cons]
    have eBhead : a ::ₘ r = Multiset.replicate (m + b) a + tail := by
      rw [er', ← Multiset.cons_add, ← Multiset.replicate_succ,
        show m + b - 1 + 1 = m + b by omega]
    have hcomp := layoff_many_maxima m b c tail hm hb htCount (by
      intro d hd
      have := htail d hd
      omega)
    rw [eBhead]
    have hcomp' : seqResidue (reduce b (Multiset.replicate (m + b) a + tail)) =
        seqResidue (reduce (b - 1)
          (Multiset.replicate (m + b - 1) (a - 1) + reduce c tail)) := by
      simpa only [← haeq] using hcomp
    exact hcomp'.le.trans (followA eA)

private theorem residueAux_layoff (k : ℕ) (s : Seq) :
    residueAux (havelHakimiStep (k :: sorted s)) = seqResidue (reduce k s) := by
  unfold seqResidue reduce
  have hsort (l : List ℕ) : sorted (↑l : Seq) = l.mergeSort (· ≥ ·) :=
    ((Multiset.coe_eq_coe.mp (coe_sorted ↑l)).trans
      (List.mergeSort_perm l (· ≥ ·)).symm).eq_of_pairwise'
        (sorted_pairwise _) (List.pairwise_mergeSort' _ _)
  simp [havelHakimiStep, rawReduce, hsort]

/-- An arbitrary Havel–Hakimi layoff cannot increase residue.
This is the one-step form of Hiller's Corollary 3.1. -/
theorem residue_layoff_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    residueAux (havelHakimiStep
      (G.degree v :: ((Finset.univ.erase v).val.map fun x => G.degree x).sort (· ≥ ·))) ≤
      residue G := by
  let S : Finset V := Finset.univ
  have he := entries_erase G S S (Finset.mem_univ v)
  rw [residue_univ, he, ← deg_univ_eq G v]
  have htail : ((Finset.univ.erase v).val.map fun x => G.degree x) = entries G S (S.erase v) :=
    Multiset.map_congr rfl fun x _ => (deg_univ_eq G x).symm
  rw [htail]
  change residueAux (havelHakimiStep (deg G S v :: sorted (entries G S (S.erase v)))) ≤ _
  rw [residueAux_layoff]
  exact seqResidue_layoff_le ⟨G, S, he⟩

private def replaceWithin (G H : SimpleGraph V) (A : Finset V) : SimpleGraph V where
  Adj x y := if x ∈ A ∧ y ∈ A then H.Adj x y else G.Adj x y
  symm := ⟨by
    intro x y h
    by_cases hxy : x ∈ A ∧ y ∈ A
    · simpa [hxy, hxy.1, hxy.2] using
        (show H.Adj y x from (show H.Adj x y by simpa [hxy] using h).symm)
    · have hyx : ¬ (y ∈ A ∧ x ∈ A) := fun h => hxy h.symm
      simpa [hyx] using (show G.Adj y x from (show G.Adj x y by simpa [hxy] using h).symm)⟩
  loopless := ⟨by intro x; simp⟩

private theorem deg_union_of_disjoint (G : SimpleGraph V) {A B : Finset V}
    (hAB : Disjoint A B) (x : V) : deg G (A ∪ B) x = deg G A x + deg G B x := by
  classical
  have hn : neighbors G (A ∪ B) x = neighbors G A x ∪ neighbors G B x := by
    ext y
    simp only [mem_neighbors, Finset.mem_union]
    tauto
  unfold deg
  rw [hn, Finset.card_union_of_disjoint]
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    Finset.disjoint_left.mp hAB (mem_neighbors.mp ha).1 (mem_neighbors.mp hb).1

private theorem deg_replaceWithin (G H : SimpleGraph V) {A B : Finset V}
    (hAB : Disjoint A B) (x : V) :
    deg (replaceWithin G H A) B x = deg G B x := by
  unfold deg
  congr 1
  ext y
  simp only [mem_neighbors, replaceWithin]
  by_cases hy : y ∈ B
  · have hyn : y ∉ A := fun h => Finset.disjoint_left.mp hAB h hy
    simp [hy, hyn]
  · simp [hy]

private theorem deg_replaceWithin_of_subset (G H : SimpleGraph V) {A B : Finset V}
    (hBA : B ⊆ A) (x : V) (hx : x ∈ A) :
    deg (replaceWithin G H A) B x = deg H B x := by
  unfold deg
  congr 1
  ext y
  simp only [mem_neighbors, replaceWithin]
  by_cases hy : y ∈ B
  · simp [hx, hy, hBA hy]
  · simp [hy]

private theorem deg_replaceWithin_of_notMem (G H : SimpleGraph V) (A B : Finset V)
    (x : V) (hx : x ∉ A) : deg (replaceWithin G H A) B x = deg G B x := by
  unfold deg
  congr 1
  ext y
  simp [mem_neighbors, replaceWithin, hx]

private theorem seqResidue_union_le
    (G : SimpleGraph V) (A B : Finset V) (hAB : Disjoint A B) :
    seqResidue (entries G (A ∪ B) (A ∪ B)) ≤
      seqResidue (entries G A A) + seqResidue (entries G B B) := by
  classical
  induction hn : (A ∪ B).card using Nat.strong_induction_on generalizing G A B with
  | ind n ih =>
    have card_parts := Finset.card_union_of_disjoint hAB
    have left (A B : Finset V) (hAB : Disjoint A B)
        (hn : (A ∪ B).card = n)
        (v : V) (hv : v ∈ A) (hpos : 0 < deg G (A ∪ B) v)
        (hmax : ∀ x ∈ A ∪ B, deg G (A ∪ B) x ≤ deg G (A ∪ B) v) :
        seqResidue (entries G (A ∪ B) (A ∪ B)) ≤
          seqResidue (entries G A A) + seqResidue (entries G B B) := by
      obtain ⟨T, hT, hc, htop⟩ := exists_top G A v
      obtain ⟨J, hdeg, hN⟩ := top_neighbors G A hv T hT hc htop
      let K := replaceWithin G J A
      have hK (w : V) : deg K (A ∪ B) w = deg G (A ∪ B) w := by
        by_cases hw : w ∈ A
        · rw [deg_union_of_disjoint K hAB, deg_union_of_disjoint G hAB,
            deg_replaceWithin_of_subset G J (Finset.Subset.refl A) w hw, hdeg w hw,
            deg_replaceWithin G J hAB w]
        · exact deg_replaceWithin_of_notMem G J A (A ∪ B) w hw
      have hmem : v ∈ A ∪ B := Finset.mem_union_left _ hv
      have hKv : 0 < deg K (A ∪ B) v := (hK v).symm ▸ hpos
      have hKm (w : V) (hw : w ∈ A ∪ B) : deg K (A ∪ B) w ≤ deg K (A ∪ B) v := by
        rw [hK, hK]
        exact hmax w hw
      have hstep := seqResidue_delete_max_le K (A ∪ B) hmem hKv hKm
      have hEq : entries K (A ∪ B) (A ∪ B) = entries G (A ∪ B) (A ∪ B) :=
        entries_congr fun w _ => hK w
      rw [hEq] at hstep
      have hnot : v ∉ B := fun h => Finset.disjoint_left.mp hAB hv h
      have herase : (A ∪ B).erase v = A.erase v ∪ B := by
        ext w
        simp only [Finset.mem_erase, Finset.mem_union]
        exact ⟨fun ⟨hne, h⟩ => h.imp (fun ha => ⟨hne, ha⟩) id,
          fun h => h.elim (fun ⟨hne, ha⟩ => ⟨hne, Or.inl ha⟩)
            (fun hb => ⟨fun e => hnot (e ▸ hb), Or.inr hb⟩)⟩
      rw [herase] at hstep
      have hsmall : (A.erase v ∪ B).card < n := by
        rw [← herase, ← hn]
        exact Finset.card_erase_lt_of_mem hmem
      have hdisj : Disjoint (A.erase v) B :=
        hAB.mono_left (Finset.erase_subset _ _)
      have hrec := ih _ hsmall K (A.erase v) B hdisj rfl
      have hrest : entries K B B = entries G B B :=
        entries_congr fun w _ => deg_replaceWithin G J hAB w
      have hpart : entries K (A.erase v) (A.erase v) = entries J (A.erase v) (A.erase v) :=
        entries_congr fun w hw =>
          deg_replaceWithin_of_subset G J (Finset.erase_subset _ _) w (Finset.mem_of_mem_erase hw)
      rw [hpart, hrest] at hrec
      have hJrank : ∀ y ∈ neighbors J A v, ∀ x ∈ A.erase v, x ∉ neighbors J A v →
          deg J A x ≤ deg J A y := by
        rw [hN]
        intro y hy x hx hxt
        rw [hdeg x (Finset.mem_of_mem_erase hx),
          hdeg y (Finset.mem_of_mem_erase (hT hy))]
        exact htop y hy x hx hxt
      have hred := delete_eq_reduce J A hv hJrank
      rw [hdeg v hv, entries_congr (fun w hw => hdeg w (Finset.mem_of_mem_erase hw))] at hred
      rw [hred] at hrec
      have hl := seqResidue_layoff_le (V := V) ⟨G, A, entries_erase G A A hv⟩
      rw [← entries_erase G A A hv] at hl
      exact hstep.trans (hrec.trans (Nat.add_le_add_right hl _))
    by_cases hz : ∀ v ∈ A ∪ B, deg G (A ∪ B) v = 0
    · have hzero (S : Finset V) (hS : S ⊆ A ∪ B) :
          seqResidue (entries G S S) = S.card := by
        rw [seqResidue_of_zero, card_entries]
        apply (excess_zero_iff _ _).mpr
        intro d hd
        obtain ⟨v, hv, rfl⟩ := mem_entries.mp hd
        have hneigh : neighbors G S v ⊆ neighbors G (A ∪ B) v := by
          intro w hw
          obtain ⟨hw, hw'⟩ := mem_neighbors.mp hw
          exact mem_neighbors.mpr ⟨hS hw, hw'⟩
        exact (Finset.card_le_card hneigh).trans (hz v (hS hv)).le
      rw [hzero _ (Finset.Subset.refl _), hzero A Finset.subset_union_left,
        hzero B Finset.subset_union_right, card_parts]
    push Not at hz
    obtain ⟨v₀, hv₀, hpos₀⟩ := hz
    obtain ⟨v, hv, hmax⟩ := (A ∪ B).exists_max_image (deg G (A ∪ B)) ⟨v₀, hv₀⟩
    have hpos : 0 < deg G (A ∪ B) v := (Nat.pos_of_ne_zero hpos₀).trans_le (hmax v₀ hv₀)
    rcases Finset.mem_union.mp hv with hv | hv
    · exact left A B hAB hn v hv hpos hmax
    · rw [Finset.union_comm A B, Nat.add_comm]
      exact left B A hAB.symm (by rwa [Finset.union_comm]) v hv
        (by rwa [Finset.union_comm]) (by simpa only [Finset.union_comm B A] using hmax)

/-- Binary vertex-partition subadditivity with arbitrary cross edges. -/
theorem residue_partition_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V)
    [DecidableRel (G.induce (A : Set V)).Adj] [DecidableRel (G.induce (B : Set V)).Adj]
    (hAB : Disjoint A B) (hcover : A ∪ B = Finset.univ) :
    residue G ≤ residue (G.induce (A : Set V)) + residue (G.induce (B : Set V)) := by
  rw [residue_univ, ← hcover, residue_induce_finset G A _ rfl, residue_induce_finset G B _ rfl]
  exact seqResidue_union_le G A B hAB

private theorem seqResidue_biUnion_le {ι : Type*}
    (G : SimpleGraph V) (parts : ι → Finset V)
    (indices : Finset ι)
    (hdisj : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → Disjoint (parts i) (parts j)) :
    seqResidue (entries G (indices.biUnion parts) (indices.biUnion parts)) ≤
      ∑ i ∈ indices, seqResidue (entries G (parts i) (parts i)) := by
  classical
  induction indices using Finset.induction_on with
  | empty => simp [entries, seqResidue, sorted, residueAux]
  | @insert i rest hi ih =>
    have hrest : ∀ j ∈ rest, ∀ k ∈ rest, j ≠ k → Disjoint (parts j) (parts k) :=
      fun j hj k hk => hdisj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)
    have hpart : Disjoint (parts i) (rest.biUnion parts) := by
      apply Finset.disjoint_left.mpr
      intro v hv hrest
      obtain ⟨j, hj, hvj⟩ := Finset.mem_biUnion.mp hrest
      exact Finset.disjoint_left.mp
        (hdisj i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
          (fun e => hi (e.symm ▸ hj))) hv hvj
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    exact (seqResidue_union_le G _ _ hpart).trans
      (Nat.add_le_add_left (ih hrest) _)

/-- Subadditivity of residue over any finite induced vertex partition. -/
theorem residue_finset_partition_le [Fintype V] {ι : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (parts : ι → Finset V) (indices : Finset ι)
    [∀ i, DecidableRel (G.induce (parts i : Set V)).Adj]
    (hdisj : ∀ i ∈ indices, ∀ j ∈ indices, i ≠ j → Disjoint (parts i) (parts j))
    (hcover : indices.biUnion parts = Finset.univ) :
    residue G ≤ ∑ i ∈ indices, residue (G.induce (parts i : Set V)) := by
  classical
  have he : (∑ i ∈ indices, residue (G.induce (parts i : Set V))) =
      ∑ i ∈ indices, seqResidue (entries G (parts i) (parts i)) :=
    Finset.sum_congr rfl fun i _ => residue_induce_finset G (parts i) _ rfl
  rw [he, residue_univ, ← hcover]
  exact seqResidue_biUnion_le G parts indices hdisj

private theorem replicate_bound {n a b : ℕ} (hab : a ≤ b) :
    ∀ x ∈ Multiset.replicate n a, x ≤ b := fun _ h => (Multiset.eq_of_mem_replicate h).le.trans hab

private theorem cons_bound {s : Seq} {a b : ℕ} (ha : a ≤ b) (hs : ∀ x ∈ s, x ≤ b) :
    ∀ x ∈ a ::ₘ s, x ≤ b := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hs x hx

private theorem residue_ones (b : ℕ) : seqResidue (Multiset.replicate (2*b) 1) = b := by
  induction b with
  | zero => simp [seqResidue, sorted, residueAux]
  | succ b ih =>
    rw [show 2*(b+1) = (2*b+1)+1 by omega, Multiset.replicate_succ,
      Multiset.replicate_succ]
    have hr := replicate_bound (n := 2*b) (le_refl (1 : ℕ))
    have hb := cons_bound (le_refl (1 : ℕ)) hr
    rw [seqResidue_step (by decide : 0 < 1) hb, step_cons hb,
      reduce_cons_selected (k := 0) hr, reduce_zero, seqResidue_cons_zero, ih]

/-- Deleting a vertex adjacent to a leaf cannot decrease the residue. -/
theorem residue_le_delete_leaf_support [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {v z : V} (hvz : G.Adj v z) (hz : G.degree z = 1)
    [DecidableRel (G.induce ({v}ᶜ : Set V)).Adj] :
    residue G ≤ residue (G.induce ({v}ᶜ : Set V)) := by
  classical
  let S : Finset V := Finset.univ
  let A : Finset V := {v, z}
  let B := (S.erase v).erase z
  have hva : v ∈ A := by simp [A]
  have hza : z ∈ A := by simp [A]
  have hN : neighbors G S z = {v} := by
    apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · simp [mem_neighbors, S, hvz.symm]
    · change deg G S z ≤ ({v} : Finset V).card
      simpa [S, deg_univ_eq, hz]
  have hzc : z ∈ S.erase v := by simp [S, hvz.ne.symm]
  have hzero : deg G (S.erase v) z = 0 := by
    simp [deg, neighbors_erase, hN]
  have hcov : A ∪ B = S := by
    ext x
    by_cases hx : x = v <;> by_cases hy : x = z <;> simp [A, B, S, hx, hy]
  have hdisj : Disjoint A B := by
    simp [Finset.disjoint_left, A, B]
  have hstep := seqResidue_union_le G A B hdisj
  rw [hcov] at hstep
  have hAv : deg G A v = 1 := by
    have he : neighbors G A v = {z} := by
      ext x
      by_cases hx : x = v
      · subst x; simp [A, mem_neighbors, hvz.ne]
      by_cases hzx : x = z
      · subst x; simp [A, mem_neighbors, hvz]
      simp [A, mem_neighbors, hx, hzx]
    simp [deg, he]
  have hAz : deg G A z = 1 := by
    have he : neighbors G A z = {v} := by
      ext x
      by_cases hx : x = v
      · subst x; simp [A, mem_neighbors, hvz.symm]
      by_cases hzx : x = z
      · subst x; simp [A, mem_neighbors, hvz.ne.symm]
      simp [A, mem_neighbors, hx, hzx]
    simp [deg, he]
  have hAe : entries G A A = (1 : ℕ) ::ₘ 1 ::ₘ 0 := by
    have herase : A.erase v = {z} := by simp [A, hvz.ne]
    rw [entries_erase G A A hva, hAv, herase]
    simp [entries, hAz]
  have hAr : seqResidue (entries G A A) = 1 := by
    rw [hAe]
    simpa [Multiset.replicate_succ] using residue_ones 1
  rw [residue_univ, residue_induce_compl_singleton,
    delete_zero_entries G (S.erase v) hzc hzero, seqResidue_cons_zero]
  change seqResidue (entries G S S) ≤ seqResidue (entries G B B) + 1
  simpa only [hAr, Nat.add_comm] using hstep

private def pathDegrees (a b : ℕ) : Seq :=
  Multiset.replicate a 2 + Multiset.replicate (2*b+2) 1

private theorem pathDegrees_cons (a b : ℕ) :
    pathDegrees (a+1) b = 2 ::ₘ pathDegrees a b := by
  unfold pathDegrees
  rw [show Multiset.replicate (a+1) (2 : ℕ) = 2 ::ₘ Multiset.replicate a 2 from
    Multiset.replicate_succ _ _, Multiset.cons_add]

private theorem pathDegrees_bound (a b : ℕ) : ∀ x ∈ pathDegrees a b, x ≤ 2 := by
  simp only [pathDegrees, Multiset.mem_add]
  intro x h
  rcases h with h | h <;> have := Multiset.eq_of_mem_replicate h <;> omega

private theorem pathDegrees_reduce (a b : ℕ) :
    seqResidue (pathDegrees (a+3) b) = seqResidue (pathDegrees a (b+1)) := by
  rw [show a+3 = ((a+1)+1)+1 by omega, pathDegrees_cons, pathDegrees_cons, pathDegrees_cons]
  have h := pathDegrees_bound a b
  have h' := cons_bound (le_refl (2 : ℕ)) h
  have hb := cons_bound (le_refl (2 : ℕ)) h'
  rw [seqResidue_step (by decide : 0 < 2) hb, step_cons hb,
    reduce_cons_selected (k := 1) h', reduce_cons_selected (k := 0) h, reduce_zero]
  change seqResidue (1 ::ₘ 1 ::ₘ pathDegrees a b) = _
  unfold pathDegrees
  congr 1
  rw [show 2*(b+1)+2 = (((2*b+1)+1)+1)+1 by omega, show 2*b+2 = (2*b+1)+1 by omega]
  simp only [Multiset.replicate_succ, Multiset.add_cons]

private theorem pathDegrees_depth (a b : ℕ) :
    seqResidue (pathDegrees a b) + (2*a+3)/3 ≤ a + b + 2 := by
  induction a using Nat.strong_induction_on generalizing b with
  | ind a ih =>
    by_cases ha : 3 ≤ a
    · obtain ⟨c, rfl⟩ : ∃ c, a = c+3 := ⟨a-3, by omega⟩
      rw [pathDegrees_reduce]
      have := ih c (by omega) (b+1)
      omega
    have hb : pathDegrees 0 b = 1 ::ₘ 1 ::ₘ Multiset.replicate (2*b) 1 := by
      simp [pathDegrees, show 2*b+2 = (2*b+1)+1 by omega, Multiset.replicate_succ]
    have h0 : seqResidue (pathDegrees 0 b) = b+1 := by
      simpa [pathDegrees, show 2*b+2 = 2*(b+1) by omega] using residue_ones (b+1)
    have hcases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · omega
    · rw [show (1 : ℕ) = 0+1 by rfl, pathDegrees_cons]
      rw [seqResidue_step (by decide : 0 < 2) (pathDegrees_bound 0 b),
        step_cons (pathDegrees_bound 0 b), hb,
        reduce_cons_selected (k := 1)
          (cons_bound (by decide : 1 ≤ 1) (replicate_bound (le_refl (1 : ℕ)))),
        reduce_cons_selected (k := 0) (replicate_bound (le_refl (1 : ℕ))), reduce_zero]
      simp only [Nat.reduceSub, seqResidue_cons_zero, residue_ones]
      omega
    · have h2 : pathDegrees 2 b = 2 ::ₘ 2 ::ₘ pathDegrees 0 b := by
        rw [show (2 : ℕ) = (0+1)+1 by rfl, pathDegrees_cons, pathDegrees_cons]
      rw [h2]
      have hl := cons_bound (le_refl (2 : ℕ)) (pathDegrees_bound 0 b)
      rw [seqResidue_step (by decide : 0 < 2) hl, step_cons hl,
        reduce_cons_selected (k := 1) (pathDegrees_bound 0 b), hb,
        reduce_cons_selected (k := 0)
          (cons_bound (le_refl (1 : ℕ)) (replicate_bound (le_refl (1 : ℕ)))),
        reduce_zero]
      change seqResidue (1 ::ₘ 0 ::ₘ 1 ::ₘ Multiset.replicate (2*b) 1) + _ ≤ _
      rw [Multiset.cons_swap, seqResidue_cons_zero, ← hb, h0]
      omega

private theorem path_degree (a : ℕ) (i : Fin (a+2)) :
    (SimpleGraph.pathGraph (a+2)).degree i =
      if i.val = 0 ∨ i.val + 1 = a+2 then 1 else 2 := by
  classical
  let L : Finset (Fin (a+2)) :=
    if h : 0 < i.val then {⟨i.val-1, by omega⟩} else ∅
  let R : Finset (Fin (a+2)) :=
    if h : i.val+1 < a+2 then {⟨i.val+1, h⟩} else ∅
  have hL (j : Fin (a+2)) : j ∈ L ↔ j.val+1 = i.val := by
    by_cases h : 0 < i.val
    · simp only [L, dite_eq_left h, Finset.mem_singleton, Fin.ext_iff]
      omega
    · simp only [L, dite_eq_right h, Finset.notMem_empty, false_iff]
      omega
  have hR (j : Fin (a+2)) : j ∈ R ↔ i.val+1 = j.val := by
    by_cases h : i.val+1 < a+2
    · simp [R, h, Fin.ext_iff, eq_comm]
    · simp only [R, dite_eq_right h, Finset.notMem_empty, false_iff]
      have := j.isLt
      omega
  have he : (pathGraph (a+2)).neighborFinset i = L ∪ R := by
    ext j
    rw [mem_neighborFinset, Finset.mem_union, hL, hR, pathGraph_adj]
    tauto
  have hd : Disjoint L R := Finset.disjoint_left.mpr fun j hj hj' => by
    have := (hL j).mp hj
    have := (hR j).mp hj'
    omega
  rw [← card_neighborFinset_eq_degree, he, Finset.card_union_of_disjoint hd]
  have hi := i.isLt
  by_cases h : 0 < i.val <;> by_cases h' : i.val+1 < a+2
  · rw [if_neg (by omega)]; simp [L, R, h, h']
  · rw [if_pos (by omega)]; simp [L, R, h, h']
  · rw [if_pos (by omega)]; simp [L, R, h, h']
  · omega

/-- A path with `a+1` edges has depth at least `(2*a+3)/3`. -/
theorem residue_path_add_depth_le (a : ℕ) :
    residue (SimpleGraph.pathGraph (a+2)) + (2*a+3)/3 ≤ a+2 := by
  classical
  let l : Fin (a+2) := ⟨0, by omega⟩
  let r : Fin (a+2) := ⟨a+1, by omega⟩
  let I := (Finset.univ.erase l).erase r
  have hlr : l ≠ r := by intro h; have := congrArg Fin.val h; dsimp [l, r] at this; omega
  have hl : l ∈ (Finset.univ : Finset (Fin (a+2))) := Finset.mem_univ _
  have hr : r ∈ Finset.univ.erase l := Finset.mem_erase.mpr ⟨hlr.symm, Finset.mem_univ _⟩
  have hc : I.card = a := by
    have h₁ := Finset.card_erase_add_one hl
    have h₂ := Finset.card_erase_add_one hr
    simp only [Finset.card_univ, Fintype.card_fin] at h₁
    dsimp [I]
    omega
  rw [residue_univ, entries_erase _ _ _ hl, entries_erase _ _ _ hr,
    deg_univ_eq, deg_univ_eq, path_degree, path_degree]
  have hin : entries (pathGraph (a+2)) Finset.univ I = Multiset.replicate a 2 := by
    unfold entries
    rw [Multiset.map_congr rfl (g := Function.const _ 2) (fun i hi => by
      rw [deg_univ_eq, path_degree, if_neg]
      · rfl
      · change i ∈ I at hi
        intro h
        obtain ⟨hir, hil⟩ := by simpa only [I, Finset.mem_erase, Finset.mem_univ, and_true] using hi
        rcases h with h | h
        · exact hil (Fin.ext h)
        · exact hir (Fin.ext (by dsimp [r]; omega))),
      Multiset.map_const, show I.val.card = a from hc]
  change seqResidue ((if _ then _ else _) ::ₘ (if _ then _ else _) ::ₘ
    entries (pathGraph (a+2)) Finset.univ I) + _ ≤ _
  rw [hin]
  have he : pathDegrees a 0 = 1 ::ₘ 1 ::ₘ Multiset.replicate a 2 := by
    unfold pathDegrees
    rw [show Multiset.replicate (2*0+2) (1 : ℕ) = 1 ::ₘ 1 ::ₘ 0 from rfl,
      Multiset.add_cons, Multiset.add_cons, Multiset.add_zero]
  simpa [l, r, he] using pathDegrees_depth a 0


/-- Switch edges `ux,yw` to `xy,uw`, preserving every vertex degree. -/
theorem exists_degree_preserving_switch [Fintype V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {u x y w : V} (hux : H.Adj u x) (hyw : H.Adj y w)
    (hxy : ¬H.Adj x y) (huw : ¬H.Adj u w) (huy : u ≠ y) (hxw : x ≠ w)
    (hxy' : x ≠ y) (huw' : u ≠ w) :
    ∃ J : SimpleGraph V, (letI := Classical.decRel J.Adj; ∀ a, J.degree a = H.degree a) ∧
      ∀ a b, J.Adj a b ↔
        (H.Adj a b ∧ ¬(a = u ∧ b = x ∨ a = x ∧ b = u ∨
          a = y ∧ b = w ∨ a = w ∧ b = y)) ∨
        (a = x ∧ b = y ∨ a = y ∧ b = x) ∨ (a = u ∧ b = w ∨ a = w ∧ b = u) := by
  classical
  let K := move H u y x
  let J := move K y u w
  have hK : K.Adj y w := move_adj.mpr (Or.inl ⟨hyw, by simp [huy.symm, hxw.symm, hxy'.symm]⟩)
  have hKw : ¬K.Adj u w := by simp [K, move_adj, huw, huy, hux.ne]
  refine ⟨J, ?_, fun a b => ?_⟩
  · intro a
    let S : Finset V := Finset.univ
    have h₁ := deg_move (S := S) (Finset.mem_univ u) (Finset.mem_univ y)
      (Finset.mem_univ x) huy hux (fun e => hxy e.symm) hxy'.symm a
    have h₂ := deg_move (S := S) (Finset.mem_univ y) (Finset.mem_univ u)
      (Finset.mem_univ w) huy.symm hK hKw huw' a
    change J.degree a = H.degree a
    rw [← deg_univ_eq, ← deg_univ_eq]
    change deg (move K y u w) S a = deg H S a
    rw [h₂]
    change (if a = y then deg (move H u y x) S a - 1
      else if a = u then deg (move H u y x) S a + 1 else deg (move H u y x) S a) = _
    rw [h₁]
    have hp : 0 < deg H S u := Finset.card_pos.mpr ⟨x, mem_neighbors.mpr ⟨Finset.mem_univ _, hux⟩⟩
    by_cases ha : a = u
    · subst a
      simp [huy]
      omega
    · by_cases hb : a = y
      · subst a
        simp [huy.symm]
      · simp [ha, hb]
  · have hne := hux.ne
    have hne' := hyw.ne
    simp only [J, K, move_adj]
    grind [SimpleGraph.Adj.ne]

end VertexDeletion

private theorem ceil_diam_div_three (d : ℕ) : ⌈(d : ℝ) / 3⌉ = ((d + 2) / 3 : ℕ) := by
  apply Int.ceil_eq_iff.mpr
  constructor
  · have h : 3 * ((d + 2) / 3) < d + 3 := by omega
    have hr : (3 : ℝ) * (((d + 2) / 3 : ℕ) : ℝ) < (d : ℝ) + 3 := by exact_mod_cast h
    simp only [Int.cast_natCast]
    linarith
  · have h : d ≤ 3 * ((d + 2) / 3) := by omega
    have hr : (d : ℝ) ≤ 3 * (((d + 2) / 3 : ℕ) : ℝ) := by exact_mod_cast h
    simp only [Int.cast_natCast]
    linarith

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

omit [DecidableEq α] in
theorem real_bound [DecidableRel G.Adj]
    (h : residue G + (G.diam + 2) / 3 ≤ largestInducedForestSize G) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  rw [ceil_diam_div_three, Int.cast_natCast]
  exact_mod_cast h

/-- Favaron–Mahéo–Saclé. Delete a maximum-degree vertex and compare the
resulting degree list with the Havel–Hakimi reduction by majorization. -/
theorem residue_le_indepNum (G : SimpleGraph α) [DecidableRel G.Adj] :
    residue G ≤ G.indepNum := by
  classical
  have aux (S : Finset α) : seqResidue (entries G S S) ≤ G.indepNum := by
    induction hn : S.card using Nat.strong_induction_on generalizing S with
    | ind n ih =>
      by_cases hS : S.Nonempty
      · obtain ⟨v, hv, hmax⟩ := S.exists_max_image (deg G S) hS
        by_cases hv0 : deg G S v = 0
        · apply (seqResidue_le_card _).trans
          rw [card_entries]
          apply IsIndepSet.card_le_indepNum
          intro x hx y hy _ hxy
          have hdeg := hmax x hx
          have hpos : 0 < deg G S x :=
            Finset.card_pos.mpr ⟨y, mem_neighbors.mpr ⟨hy, hxy⟩⟩
          omega
        · have he := entries_erase G S S hv
          have htail : ∀ b ∈ entries G S (S.erase v), b ≤ deg G S v := by
            rintro b hb
            obtain ⟨x, hx, rfl⟩ := mem_entries.mp hb
            exact hmax x (Finset.mem_of_mem_erase hx)
          have hg : Graphic α (deg G S v ::ₘ entries G S (S.erase v)) := ⟨G,S,he⟩
          have ha := (graphic_step hg).1
          have hd := delete_dominates G S hv
          have hlt : (S.erase v).card < n := hn ▸ Finset.card_erase_lt_of_mem hv
          rw [he, seqResidue_step (Nat.pos_of_ne_zero hv0) htail, step_cons htail]
          exact (seqResidue_mono ⟨G, S.erase v, rfl⟩ ha hd).trans (ih _ hlt _ rfl)
      · have he : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst S
        have h := seqResidue_le_card (entries G ∅ ∅)
        simp only [card_entries, Finset.card_empty] at h
        exact h.trans (Nat.zero_le _)
  have h : entries G Finset.univ Finset.univ = Finset.univ.val.map (fun v => G.degree v) := by
    unfold entries
    congr 1
    funext v
    unfold deg
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
    congr 1
    ext x
    simp [mem_neighbors]
  simpa only [residue, seqResidue, sorted, h] using aux Finset.univ

/-- Conjecture 61 for graphs without an induced four-cycle. -/
theorem conjecture61_of_C4Free [Nontrivial α] [DecidableRel G.Adj]
    (hG : G.Connected) (hC : C4Free G) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) :=
  real_bound ((Nat.add_le_add_right (residue_le_indepNum G) _).trans
    (forest_ge_indep_add_ceil_diam_div_three_of_C4Free hG hC))

/-- The fourth-edge packing bound implies Conjecture 61 at these diameters. -/
theorem conjecture61_of_diam_mem [Nontrivial α] [DecidableRel G.Adj]
    (hG : G.Connected) (hd : G.diam ∈ ({1, 2, 3, 5, 6, 9} : Finset ℕ)) :
    (residue G : ℝ) + ⌈(G.diam : ℝ) / 3⌉ ≤ (largestInducedForestSize G : ℝ) := by
  have h : (G.diam + 2) / 3 ≤ (G.diam + 3) / 4 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    omega
  exact real_bound ((Nat.add_le_add (residue_le_indepNum G) h).trans
    (forest_ge_indep_add_ceil_diam_div_four hG))

end Wowii61

end
