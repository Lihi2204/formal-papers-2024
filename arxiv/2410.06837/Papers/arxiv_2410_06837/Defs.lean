module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shunsuke Inenaga, "Faster and Simpler
   Online Computation of String Net Frequency", arXiv:2410.06837,
   https://arxiv.org/abs/2410.06837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.List.CommonPrefix
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Prod

import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Infix
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Online String Net Frequency

This module formalizes the foundational definitions from Section 2 (Preliminaries) of
Shunsuke Inenaga, *"Faster and Simpler Online Computation of String Net Frequency"*
(`arXiv:2410.06837`), together with their basic combinatorial API.

## Main definitions

* `occPositions`, `occ`: occurrence starting positions and occurrence count `occ_S(w)` of a
  substring `w` in `S`.
* `substrs`, `suffixes`, `nonemptySuffixes`: finite sets of substrings `Substr(S)` and suffixes
  `Suffix(S)`.
* `IsRepeat`, `leftExt`, `rightExt`, `IsLeftMaximal`, `IsRightMaximal`, `IsMaximalRepeat`,
  `maximalRepeats`: repeats, left/right extensions, and maximal repeats `M(S)`.
* `netOccPairs`, `netFreq`, `posNetFreq`: net-occurrence character pairs `Φ_S(w)`, net frequency
  `φ_S(w)`, and positive net-frequency pairs `NF^+(S)`.
* `EndsWithUniqueSentinel`: standing convention that `S` terminates with a unique end-marker `$`.
* `IsLeafNode`, `IsInternalBranchingNode`, `IsSuffixTreeNode`, `suffixTreeNodes`, `parentNode`,
  `IsEdge`, `outEdgeChar`, `locus`, `weinerLink`, `IsHardWeinerLink`, `IsSoftWeinerLink`,
  `weinerLinks`, `treeDepth`: the compacted suffix tree `STree(S)` and its hard/soft Weiner links.

## Main results

* `occ_cons`: prepending a character adds `1` to `occ S w` iff `w <+: a :: S`.
* `occ_reverse`, `netFreq_reverse`: reversal symmetry `φ_S(w) = φ_{S^R}(w^R)` (`main.tex:347`).
* `EndsWithUniqueSentinel.isRightMaximal_iff_two_le_card_rightExt`: under a unique end-marker,
  right-maximal repeats coincide with internal branching nodes of `STree(S)`.
* `isSuffixTreeNode_of_suffix`: suffix-link closure of `STree(S)` nodes.
* `locus_eq_some_iff`, `weinerLink_eq_some_iff`: canonical shortest-node characterization of
  `locus` and Weiner links `W_link_a(v)`.
-/

public section

namespace Papers.arxiv_2410_06837

universe u

section BasicList

variable {α : Type u}

/-- Substrings of `S` enumerated in nondecreasing length order. -/
@[expose] def substrsList (S : List α) : List (List α) :=
  (List.range (S.length + 1)).flatMap fun l =>
    (List.range (S.length + 1 - l)).map fun i => (S.drop i).take l

/-- Membership in `substrsList S` characterizes substrings (`w <:+: S`). -/
theorem mem_substrsList_iff {S w : List α} : w ∈ substrsList S ↔ w <:+: S := by
  simp only [substrsList, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨l, _, i, _, rfl⟩
    exact (List.take_prefix l (S.drop i)).isInfix.trans (List.drop_suffix i S).isInfix
  · rintro ⟨p, q, hpq⟩
    have hlen : p.length + w.length + q.length = S.length := by
      simpa only [List.length_append] using congrArg List.length hpq
    refine ⟨w.length, by omega, p.length, by omega, ?_⟩
    rw [← hpq, List.append_assoc, List.drop_left, List.take_left]

/-- Standing convention (`main.tex:431-432`, `main.tex:498`): `S` terminates with a unique
end-marker `sentinel` that does not occur anywhere earlier in `S`. -/
def EndsWithUniqueSentinel (sentinel : α) (S : List α) : Prop :=
  ∃ T : List α, S = T ++ [sentinel] ∧ sentinel ∉ T

/-- Characterization of `EndsWithUniqueSentinel`. -/
theorem endsWithUniqueSentinel_iff {sentinel : α} {S : List α} :
    EndsWithUniqueSentinel sentinel S ↔ ∃ T : List α, S = T ++ [sentinel] ∧ sentinel ∉ T :=
  Iff.rfl

/-- The one-character sentinel string `[sentinel]` satisfies `EndsWithUniqueSentinel`. -/
theorem endsWithUniqueSentinel_singleton (sentinel : α) :
    EndsWithUniqueSentinel sentinel [sentinel] :=
  ⟨[], rfl, List.not_mem_nil⟩

/-- Prepending any character `a ≠ sentinel` preserves `EndsWithUniqueSentinel`. -/
theorem EndsWithUniqueSentinel.cons {sentinel a : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (ha : a ≠ sentinel) :
    EndsWithUniqueSentinel sentinel (a :: S) := by
  obtain ⟨T, rfl, hT⟩ := hS
  exact ⟨a :: T, rfl, by simp only [List.mem_cons, not_or]; exact ⟨ha.symm, hT⟩⟩

/-- A string with a unique sentinel has length at least `1`. -/
theorem EndsWithUniqueSentinel.length_pos {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) : 0 < S.length := by
  obtain ⟨T, rfl, _⟩ := hS
  simp only [List.length_append, List.length_singleton]; omega

/-- A string with a unique sentinel is nonempty. -/
theorem EndsWithUniqueSentinel.ne_nil {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) : S ≠ [] :=
  List.ne_nil_of_length_pos hS.length_pos

/-- The sentinel occurs exclusively at the final position `S.length - 1`. -/
theorem EndsWithUniqueSentinel.getElem_eq_iff {sentinel : α} {S : List α}
    (hS : EndsWithUniqueSentinel sentinel S) {i : ℕ} (hi : i < S.length) :
    S[i] = sentinel ↔ i + 1 = S.length := by
  obtain ⟨T, rfl, hT⟩ := hS
  simp only [List.length_append, List.length_singleton] at hi ⊢
  by_cases hlt : i < T.length
  · rw [List.getElem_append_left hlt]
    constructor
    · intro hEq; exact absurd (hEq ▸ List.getElem_mem hlt) hT
    · intro; omega
  · have hiT : i = T.length := by omega
    subst hiT
    simp only [List.getElem_append_right (le_refl T.length), Nat.sub_self, List.getElem_singleton]

private theorem pairwise_lt_range (n : ℕ) : (List.range n).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.getElem_range]
  exact hij

private theorem pairwise_length_substrsList (S : List α) :
    (substrsList S).Pairwise (fun a b => a.length ≤ b.length) := by
  unfold substrsList
  have hrec : ∀ (L : List ℕ), L.Pairwise (· ≤ ·) → (∀ l ∈ L, l ≤ S.length) →
      (L.flatMap fun l => (List.range (S.length + 1 - l)).map fun i => (S.drop i).take l).Pairwise
        (fun a b => a.length ≤ b.length) := by
    intro L hpw hle
    induction L with
    | nil => simp
    | cons l ls ih =>
      simp only [List.flatMap_cons]
      rw [List.pairwise_append]
      refine ⟨?_, ih (List.pairwise_cons.mp hpw).2 (fun m hm => hle m (List.mem_cons_of_mem l hm)),
        ?_⟩
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem (R := fun _ _ => True) ?_
          (List.pairwise_of_forall fun _ _ => trivial)
        intro i j hi hj _
        rw [List.mem_range] at hi hj
        have hl : l ≤ S.length := hle l List.mem_cons_self
        rw [List.length_take, List.length_take, List.length_drop, List.length_drop,
          Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
      · intro a ha b hb
        simp only [List.mem_map, List.mem_range] at ha
        obtain ⟨i, hi, rfl⟩ := ha
        simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hb
        obtain ⟨m, hm, j, hj, rfl⟩ := hb
        have hlm : l ≤ m := (List.pairwise_cons.mp hpw).1 m hm
        have hl : l ≤ S.length := hle l List.mem_cons_self
        have hmle : m ≤ S.length := hle m (List.mem_cons_of_mem l hm)
        rw [List.length_take, List.length_take, List.length_drop, List.length_drop,
          Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
        exact hlm
  refine hrec (List.range (S.length + 1)) ?_ ?_
  · exact List.Pairwise.imp (fun h => Nat.le_of_lt h) (pairwise_lt_range (S.length + 1))
  · intro l hl; rw [List.mem_range] at hl; omega

private theorem find?_eq_some_of_pairwise {β : Type*} {L : List β} {R : β → β → Prop}
    {p : β → Bool} {u : β} (hpw : L.Pairwise R) (hfind : L.find? p = some u) :
    p u = true ∧ u ∈ L ∧ ∀ x ∈ L, p x = true → x = u ∨ R u x := by
  rw [List.find?_eq_some_iff_append] at hfind
  rcases hfind with ⟨hpu, xs, ys, hsplit, hnone⟩
  refine ⟨hpu, by rw [hsplit]; exact List.mem_append_right _ List.mem_cons_self, ?_⟩
  intro x hx hpx
  rw [hsplit, List.mem_append, List.mem_cons] at hx
  rcases hx with hxs | rfl | hys
  · have hfx := hnone x hxs
    rw [hpx] at hfx
    simp at hfx
  · exact Or.inl rfl
  · rw [hsplit, List.pairwise_append] at hpw
    exact Or.inr ((List.pairwise_cons.mp hpw.2.1).1 x hys)

private theorem find?_eq_some_of_unique_min {β : Type*} {L : List β} {R : β → β → Prop}
    {p : β → Bool} {u : β} (hpw : L.Pairwise R) (hpu : p u = true) (huL : u ∈ L)
    (hmin : ∀ x ∈ L, p x = true → ¬ R x u) : L.find? p = some u := by
  cases h : L.find? p with
  | none =>
    rw [List.find?_eq_none] at h
    exact absurd hpu (by simp [h u huL])
  | some v =>
    obtain ⟨hpv, hvL, hvmin⟩ := find?_eq_some_of_pairwise hpw h
    rcases hvmin u huL hpu with rfl | hvu
    · rfl
    · exact absurd hvu (hmin v hvL hpv)

private theorem prefix_of_prefix_of_length_le {u v w : List α}
    (hu : u <+: w) (hv : v <+: w) (hle : u.length ≤ v.length) : u <+: v := by
  have hu' := List.prefix_iff_eq_take.mp hu
  have hv' := List.prefix_iff_eq_take.mp hv
  rw [List.prefix_iff_eq_take, hv', List.take_take, Nat.min_eq_left hle]
  exact hu'

end BasicList

section DecidableCore

variable {α : Type u} [DecidableEq α]

/-! ### String occurrences, substrings, and suffixes -/

/-- The `Finset` of `0`-indexed starting positions `i < S.length` where `w` occurs as a prefix
of `S.drop i`. For nonempty `w` this matches `{i | S[i..i+|w|-1] = w}` verbatim, and for `w = []`
it counts all `S.length` suffix start positions (the leaves of `STree(S)`). -/
def occPositions (S w : List α) : Finset ℕ :=
  (Finset.range S.length).filter fun i => w <+: S.drop i

/-- Number of occurrences `occ_S(w)` of `w` in `S` (`main.tex:266`). -/
def occ (S w : List α) : ℕ :=
  (occPositions S w).card

/-- `occ S w` is the cardinality of `occPositions S w`. -/
theorem occ_eq_card (S w : List α) : occ S w = (occPositions S w).card := by rfl

/-- Membership in `occPositions S w`. -/
theorem mem_occPositions_iff {S w : List α} {i : ℕ} :
    i ∈ occPositions S w ↔ i < S.length ∧ w <+: S.drop i := by
  simp only [occPositions, Finset.mem_filter, Finset.mem_range]

/-- `occ S w` is positive iff `w` occurs at some position `i < S.length`. -/
theorem occ_pos_iff {S w : List α} :
    0 < occ S w ↔ ∃ i < S.length, w <+: S.drop i := by
  simp only [occ, Finset.card_pos, Finset.Nonempty, mem_occPositions_iff]

/-- Every occurrence of `w` in `S` makes `w` an infix (substring) of `S`. -/
theorem isInfix_of_occ_pos {S w : List α} (h : 0 < occ S w) : w <:+: S := by
  obtain ⟨i, _, hi⟩ := occ_pos_iff.mp h
  obtain ⟨t, ht⟩ := hi
  refine ⟨S.take i, t, ?_⟩
  rw [List.append_assoc, ht, List.take_append_drop]

/-- Every nonempty substring `w <:+: S` has at least one occurrence in `S`. -/
theorem occ_pos_of_isInfix {S w : List α} (hw : w ≠ []) (h : w <:+: S) : 0 < occ S w := by
  obtain ⟨p, q, hpq⟩ := h
  have hp : p.length < S.length := by
    have hlen : p.length + w.length + q.length = S.length := by
      simpa only [List.length_append] using congrArg List.length hpq
    have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
    omega
  refine occ_pos_iff.mpr ⟨p.length, hp, q, ?_⟩
  rw [← hpq, List.append_assoc, List.drop_left]

/-- For nonempty `w`, `0 < occ S w` iff `w <:+: S`. -/
theorem occ_pos_iff_isInfix {S w : List α} (hw : w ≠ []) :
    0 < occ S w ↔ w <:+: S :=
  ⟨isInfix_of_occ_pos, occ_pos_of_isInfix hw⟩

/-- `occ S []` equals `S.length`. -/
@[simp]
theorem occ_nil (S : List α) : occ S [] = S.length := by
  simp only [occ, occPositions, List.nil_prefix, Finset.filter_true, Finset.card_range]

/-- `occ [] w = 0`. -/
@[simp]
theorem occ_nil_left (w : List α) : occ ([] : List α) w = 0 := by
  simp only [occ, occPositions, List.length_nil, Finset.range_zero, Finset.filter_empty,
    Finset.card_empty]

/-- `occ S w ≤ S.length`. -/
theorem occ_le_length (S w : List α) : occ S w ≤ S.length := by
  calc occ S w = (occPositions S w).card := rfl
    _ ≤ (Finset.range S.length).card := Finset.card_filter_le _ _
    _ = S.length := Finset.card_range S.length

/-- Prefix monotonicity: if `u <+: v`, then `occ S v ≤ occ S u`. -/
theorem occ_le_of_prefix {S u v : List α} (h : u <+: v) : occ S v ≤ occ S u := by
  apply Finset.card_le_card
  intro i hi
  rw [mem_occPositions_iff] at hi ⊢
  exact ⟨hi.1, h.trans hi.2⟩

/-- Infix monotonicity: if `u <:+: v`, then `occ S v ≤ occ S u`. -/
theorem occ_le_of_infix {S u v : List α} (h : u <:+: v) : occ S v ≤ occ S u := by
  by_cases hu : u = []
  · subst hu; rw [occ_nil]; exact occ_le_length S v
  · obtain ⟨p, q, rfl⟩ := h
    have hupos : 0 < u.length := List.length_pos_of_ne_nil hu
    refine Finset.card_le_card_of_injOn (fun i => i + p.length) (fun i hi => ?_)
      (fun i _ j _ hij => by dsimp only at hij; omega)
    simp only [Finset.mem_coe, mem_occPositions_iff] at hi ⊢
    obtain ⟨_, r, hr⟩ := hi
    have hlen : (p ++ u ++ q).length + r.length = S.length - i := by
      simpa only [List.length_append, List.length_drop] using congrArg List.length hr
    have hlt : i + p.length < S.length := by
      simp only [List.length_append] at hlen; omega
    refine ⟨hlt, q ++ r, ?_⟩
    have hdrop : S.drop (i + p.length) = (S.drop i).drop p.length := by
      rw [List.drop_drop, Nat.add_comm]
    rw [hdrop, ← hr, List.append_assoc, List.append_assoc, List.drop_left]

/-- Occurrence count under prepending a character `a` to `S`. -/
theorem occ_cons (a : α) (S w : List α) :
    occ (a :: S) w = occ S w + if w <+: a :: S then 1 else 0 := by
  unfold occ occPositions
  have hsplit : ((Finset.range (a :: S).length).filter fun i => w <+: (a :: S).drop i).card =
      (((Finset.range (a :: S).length).filter fun i => w <+: (a :: S).drop i ∧ i = 0) ∪
       ((Finset.range (a :: S).length).filter fun i => w <+: (a :: S).drop i ∧ i ≠ 0)).card := by
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hsplit, Finset.card_union_of_disjoint]
  · have hzero : ((Finset.range (a :: S).length).filter fun i =>
        w <+: (a :: S).drop i ∧ i = 0).card = if w <+: a :: S then 1 else 0 := by
      split_ifs with hp
      · rw [Finset.card_eq_one]
        refine ⟨0, ?_⟩
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
        exact ⟨fun h => h.2.2, fun hi => ⟨by simp [hi], by simpa [hi] using hp, hi⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _ h
        exact hp (by simpa [h.2] using h.1)
    have hpos : ((Finset.range (a :: S).length).filter fun i =>
        w <+: (a :: S).drop i ∧ i ≠ 0).card =
        ((Finset.range S.length).filter fun i => w <+: S.drop i).card := by
      refine Finset.card_bij (fun i _ => i - 1) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range, List.length_cons] at hi ⊢
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.2.2
        exact ⟨by omega, by simpa using hi.2.1⟩
      · intro i hi j hj hij
        simp only [Finset.mem_filter] at hi hj
        omega
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        refine ⟨j + 1, ?_, Nat.add_sub_cancel j 1⟩
        simp only [Finset.mem_filter, Finset.mem_range, List.length_cons, ne_eq,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_true]
        exact ⟨by omega, by simpa using hj.2⟩
    rw [hzero, hpos, Nat.add_comm]
  · rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact h2.2 h1.2

/-- Occurrence count is nondecreasing when prepending a character. -/
theorem occ_le_occ_cons (a : α) (S w : List α) : occ S w ≤ occ (a :: S) w := by
  rw [occ_cons]; omega

/-- If `occ S w = 1`, then any two occurrence positions of `w` in `S` are equal. -/
theorem eq_of_occ_eq_one {S w : List α} (h1 : occ S w = 1) {i j : ℕ}
    (hi : i < S.length) (hwi : w <+: S.drop i) (hj : j < S.length) (hwj : w <+: S.drop j) :
    i = j := by
  have hcard : (occPositions S w).card = 1 := h1
  rw [Finset.card_eq_one] at hcard
  obtain ⟨k, hk⟩ := hcard
  have hi' : i ∈ ({k} : Finset ℕ) := hk ▸ mem_occPositions_iff.mpr ⟨hi, hwi⟩
  have hj' : j ∈ ({k} : Finset ℕ) := hk ▸ mem_occPositions_iff.mpr ⟨hj, hwj⟩
  simp only [Finset.mem_singleton] at hi' hj'
  exact hi'.trans hj'.symm

/-- Occurrence counts are invariant under string reversal: `occ_{S^R}(w^R) = occ_S(w)`. -/
theorem occ_reverse (S w : List α) : occ S.reverse w.reverse = occ S w := by
  by_cases hw : w = []
  · subst hw; simp only [List.reverse_nil, occ_nil, List.length_reverse]
  · have hwpos : 0 < w.length := List.length_pos_of_ne_nil hw
    unfold occ
    refine Finset.card_bij (fun i _ => S.length - (i + w.length)) ?_ ?_ ?_
    · intro i hi
      rw [mem_occPositions_iff] at hi ⊢
      obtain ⟨hlt, t, ht⟩ := hi
      have hlen : w.length + t.length = S.length - i := by
        simpa only [List.length_append, List.length_drop, List.length_reverse]
          using congrArg List.length ht
      have hrev : S = t.reverse ++ w ++ (S.reverse.take i).reverse := by
        have h1 : S.reverse = S.reverse.take i ++ (w.reverse ++ t) := by
          rw [ht, List.take_append_drop]
        have h2 := congrArg List.reverse h1
        simp only [List.reverse_reverse, List.reverse_append, List.append_assoc] at h2
        simpa only [List.append_assoc] using h2
      have htlen : t.reverse.length = S.length - (i + w.length) := by
        rw [List.length_reverse]; omega
      refine ⟨by omega, (S.reverse.take i).reverse, ?_⟩
      conv_rhs => rw [← htlen, hrev, List.append_assoc, List.drop_left]
    · intro i hi j hj hij
      rw [mem_occPositions_iff] at hi hj
      have hli := hi.2.length_le
      have hlj := hj.2.length_le
      rw [List.length_drop, List.length_reverse, List.length_reverse] at hli hlj
      omega
    · intro j hj
      rw [mem_occPositions_iff] at hj
      obtain ⟨hlt, t, ht⟩ := hj
      have hlen : w.length + t.length = S.length - j := by
        simpa only [List.length_append, List.length_drop] using congrArg List.length ht
      refine ⟨S.length - (j + w.length), ?_, by omega⟩
      rw [mem_occPositions_iff]
      have hrev : S.reverse = t.reverse ++ w.reverse ++ (S.take j).reverse := by
        have h1 : S = S.take j ++ (w ++ t) := by rw [ht, List.take_append_drop]
        have h2 := congrArg List.reverse h1
        simp only [List.reverse_append, List.append_assoc] at h2
        simpa only [List.append_assoc] using h2
      have htlen : t.reverse.length = S.length - (j + w.length) := by
        rw [List.length_reverse]; omega
      refine ⟨by rw [List.length_reverse]; omega, (S.take j).reverse, ?_⟩
      conv_rhs => rw [← htlen, hrev, List.append_assoc, List.drop_left]

/-- The finite set `Substr(S)` of all substrings of `S` (`main.tex:257`). -/
def substrs (S : List α) : Finset (List α) :=
  (substrsList S).toFinset

/-- Membership in `substrs S` is `w <:+: S`. -/
theorem mem_substrs_iff {S w : List α} : w ∈ substrs S ↔ w <:+: S := by
  rw [substrs, List.mem_toFinset, mem_substrsList_iff]

/-- The finite set `Suffix(S)` of all suffixes of `S` (`main.tex:257`). -/
def suffixes (S : List α) : Finset (List α) :=
  ((List.range (S.length + 1)).map fun i => S.drop i).toFinset

/-- Membership in `suffixes S` is `w <:+ S`. -/
theorem mem_suffixes_iff {S w : List α} : w ∈ suffixes S ↔ w <:+ S := by
  simp only [suffixes, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, _, rfl⟩; exact List.drop_suffix i S
  · rintro ⟨p, rfl⟩
    refine ⟨p.length, by rw [List.length_append]; omega, List.drop_left⟩

/-- The finite set of nonempty suffixes of `S` (the leaves of `STree(S)`). -/
def nonemptySuffixes (S : List α) : Finset (List α) :=
  ((List.range S.length).map fun i => S.drop i).toFinset

/-- Membership in `nonemptySuffixes S` is `w <:+ S ∧ w ≠ []`. -/
theorem mem_nonemptySuffixes_iff {S w : List α} :
    w ∈ nonemptySuffixes S ↔ w <:+ S ∧ w ≠ [] := by
  simp only [nonemptySuffixes, List.mem_toFinset, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨List.drop_suffix i S, by intro h; have := congrArg List.length h; simp at this; omega⟩
  · rintro ⟨⟨p, rfl⟩, hne⟩
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hne
    refine ⟨p.length, by rw [List.length_append]; omega, List.drop_left⟩

/-- There are exactly `S.length` nonempty suffixes of `S`. -/
theorem card_nonemptySuffixes (S : List α) : (nonemptySuffixes S).card = S.length := by
  have hnodup : ((List.range S.length).map fun i => S.drop i).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj hij
    rw [List.mem_range] at hi hj
    have hlen := congrArg List.length hij
    simp only [List.length_drop] at hlen
    omega
  rw [nonemptySuffixes, List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range]

/-! ### Repeats, maximal repeats, and string net frequency -/

/-- `w` is a repeat in `S` if `occ_S(w) ≥ 2` (`main.tex:268`). -/
def IsRepeat (S w : List α) : Prop :=
  2 ≤ occ S w

instance instDecidableIsRepeat (S w : List α) : Decidable (IsRepeat S w) :=
  inferInstanceAs (Decidable (2 ≤ occ S w))

/-- Characterization of `IsRepeat`. -/
theorem isRepeat_iff {S w : List α} : IsRepeat S w ↔ 2 ≤ occ S w := Iff.rfl

/-- Set of left-extensions `Σ^L_w` of `w` in `S` (`main.tex:299-300`). -/
def leftExt (S w : List α) : Finset α :=
  S.toFinset.filter fun a => 1 ≤ occ S (a :: w)

/-- Membership in `leftExt S w` is `1 ≤ occ S (a :: w)`. -/
theorem mem_leftExt_iff {S w : List α} {a : α} :
    a ∈ leftExt S w ↔ 1 ≤ occ S (a :: w) := by
  simp only [leftExt, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact (isInfix_of_occ_pos h).subset List.mem_cons_self

/-- Set of right-extensions `Σ^R_w` of `w` in `S` (`main.tex:301-303`). -/
def rightExt (S w : List α) : Finset α :=
  S.toFinset.filter fun b => 1 ≤ occ S (w ++ [b])

/-- Membership in `rightExt S w` is `1 ≤ occ S (w ++ [b])`. -/
theorem mem_rightExt_iff {S w : List α} {b : α} :
    b ∈ rightExt S w ↔ 1 ≤ occ S (w ++ [b]) := by
  simp only [rightExt, Finset.mem_filter, List.mem_toFinset, and_iff_right_iff_imp]
  intro h
  exact (isInfix_of_occ_pos h).subset (List.mem_append_right w (List.mem_singleton_self b))

/-- Distinct right-extensions of `w` occur at distinct starting positions, so
`(rightExt S w).card ≤ occ S w`. -/
theorem card_rightExt_le_occ (S w : List α) : (rightExt S w).card ≤ occ S w := by
  classical
  have hex : ∀ b ∈ rightExt S w, ∃ i < S.length, w ++ [b] <+: S.drop i := by
    intro b hb
    exact occ_pos_iff.mp (mem_rightExt_iff.mp hb)
  choose f hf using hex
  refine Finset.card_le_card_of_injOn (fun b => if hb : b ∈ rightExt S w then f b hb else 0)
    (fun b hb => ?_) (fun b₁ hb₁ b₂ hb₂ hEq => ?_)
  · simp only [Finset.mem_coe] at hb ⊢
    simp only [hb, ↓reduceDIte, mem_occPositions_iff]
    exact ⟨(hf b hb).1, (List.prefix_append w [b]).trans (hf b hb).2⟩
  · simp only [Finset.mem_coe] at hb₁ hb₂
    simp only [hb₁, hb₂, ↓reduceDIte] at hEq
    obtain ⟨_, t₁, ht₁⟩ := hf b₁ hb₁
    obtain ⟨_, t₂, ht₂⟩ := hf b₂ hb₂
    rw [← hEq] at ht₂
    have heq : (w ++ [b₁]) ++ t₁ = (w ++ [b₂]) ++ t₂ := ht₁.trans ht₂.symm
    simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append,
      List.nil_append, List.cons.injEq] at heq
    exact heq.1

/-- `w` is a left-maximal repeat in `S` (`main.tex:283-288`). -/
def IsLeftMaximal (S w : List α) : Prop :=
  IsRepeat S w ∧ (w <+: S ∨ 2 ≤ (leftExt S w).card)

/-- Characterization of `IsLeftMaximal`. -/
theorem isLeftMaximal_iff {S w : List α} :
    IsLeftMaximal S w ↔ IsRepeat S w ∧ (w <+: S ∨ 2 ≤ (leftExt S w).card) := Iff.rfl

instance instDecidableIsLeftMaximal (S w : List α) : Decidable (IsLeftMaximal S w) :=
  inferInstanceAs (Decidable (IsRepeat S w ∧ (w <+: S ∨ 2 ≤ (leftExt S w).card)))

/-- `w` is a right-maximal repeat in `S` (`main.tex:289-294`). -/
def IsRightMaximal (S w : List α) : Prop :=
  IsRepeat S w ∧ (w <:+ S ∨ 2 ≤ (rightExt S w).card)

/-- Characterization of `IsRightMaximal`. -/
theorem isRightMaximal_iff {S w : List α} :
    IsRightMaximal S w ↔ IsRepeat S w ∧ (w <:+ S ∨ 2 ≤ (rightExt S w).card) := Iff.rfl

instance instDecidableIsRightMaximal (S w : List α) : Decidable (IsRightMaximal S w) :=
  inferInstanceAs (Decidable (IsRepeat S w ∧ (w <:+ S ∨ 2 ≤ (rightExt S w).card)))

/-- `w` is a maximal repeat in `S` (`main.tex:305-307`). -/
def IsMaximalRepeat (S w : List α) : Prop :=
  IsLeftMaximal S w ∧ IsRightMaximal S w

/-- Characterization of `IsMaximalRepeat`. -/
theorem isMaximalRepeat_iff {S w : List α} :
    IsMaximalRepeat S w ↔ IsLeftMaximal S w ∧ IsRightMaximal S w := Iff.rfl

instance instDecidableIsMaximalRepeat (S w : List α) : Decidable (IsMaximalRepeat S w) :=
  inferInstanceAs (Decidable (IsLeftMaximal S w ∧ IsRightMaximal S w))

/-- The set `M(S)` of maximal repeats in `S` (`main.tex:307`). -/
def maximalRepeats (S : List α) : Finset (List α) :=
  (substrs S).filter (IsMaximalRepeat S)

/-- Membership in `maximalRepeats S` is `IsMaximalRepeat S w`. -/
theorem mem_maximalRepeats_iff {S w : List α} :
    w ∈ maximalRepeats S ↔ IsMaximalRepeat S w := by
  simp only [maximalRepeats, Finset.mem_filter, mem_substrs_iff, and_iff_right_iff_imp]
  intro h
  exact isInfix_of_occ_pos (by have := h.1.1; rw [isRepeat_iff] at this; omega)

/-- The set `Φ_S(w)` of net-occurrence character pairs `(α, β)` for a repeat `w` in `S`
(`main.tex:272`). Non-repeats have `Φ_S(w) = ∅`. -/
def netOccPairs (S w : List α) : Finset (α × α) :=
  (S.toFinset ×ˢ S.toFinset).filter fun p =>
    IsRepeat S w ∧ occ S (p.1 :: w ++ [p.2]) = 1 ∧ occ S (p.1 :: w) = 1 ∧ occ S (w ++ [p.2]) = 1

/-- Membership characterization for `netOccPairs S w` (`main.tex:272`). -/
theorem mem_netOccPairs_iff {S w : List α} {a b : α} :
    (a, b) ∈ netOccPairs S w ↔
      IsRepeat S w ∧ occ S (a :: w ++ [b]) = 1 ∧ occ S (a :: w) = 1 ∧ occ S (w ++ [b]) = 1 := by
  simp only [netOccPairs, Finset.mem_filter, Finset.mem_product, List.mem_toFinset,
    and_iff_right_iff_imp]
  rintro ⟨_, _, ha, hb⟩
  exact ⟨(isInfix_of_occ_pos (by omega : 0 < occ S (a :: w))).subset List.mem_cons_self,
    (isInfix_of_occ_pos (by omega : 0 < occ S (w ++ [b]))).subset
      (List.mem_append_right w (List.mem_singleton_self b))⟩

/-- The string net frequency `φ_S(w) = |Φ_S(w)|` (`main.tex:279`). -/
def netFreq (S w : List α) : ℕ :=
  (netOccPairs S w).card

/-- `netFreq S w` is the cardinality of `netOccPairs S w`. -/
theorem netFreq_eq_card (S w : List α) : netFreq S w = (netOccPairs S w).card := by rfl

/-- `netFreq S w = 0` when `w` is not a repeat. -/
theorem netFreq_eq_zero_of_not_isRepeat {S w : List α} (h : ¬ IsRepeat S w) :
    netFreq S w = 0 := by
  rw [netFreq, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  rintro ⟨a, b⟩ hab
  exact h (mem_netOccPairs_iff.mp hab).1

/-- Net frequency is invariant under string reversal: `φ_S(w) = φ_{S^R}(w^R)` (`main.tex:347`). -/
theorem netFreq_reverse (S w : List α) : netFreq S.reverse w.reverse = netFreq S w := by
  unfold netFreq
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    rw [mem_netOccPairs_iff] at hab ⊢
    rcases hab with ⟨hrep, hab, ha, hb⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isRepeat_iff, ← occ_reverse]; exact hrep
    · have hrev : (b :: w ++ [a]).reverse = a :: w.reverse ++ [b] := by
        simp only [List.cons_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append]
      rw [← occ_reverse, hrev]; exact hab
    · have hrev : (b :: w).reverse = w.reverse ++ [b] := List.reverse_cons
      rw [← occ_reverse, hrev]; exact hb
    · have hrev : (w ++ [a]).reverse = a :: w.reverse := by
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [← occ_reverse, hrev]; exact ha
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · rintro ⟨a, b⟩ hab
    refine ⟨(b, a), ?_, rfl⟩
    rw [mem_netOccPairs_iff] at hab ⊢
    rcases hab with ⟨hrep, hab, ha, hb⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [isRepeat_iff, occ_reverse]; exact hrep
    · have hrev : (a :: w ++ [b]).reverse = b :: w.reverse ++ [a] := by
        simp only [List.cons_append, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append]
      rw [← hrev, occ_reverse]; exact hab
    · have hrev : (w ++ [b]).reverse = b :: w.reverse := by
        simp only [List.reverse_append, List.reverse_singleton, List.singleton_append]
      rw [← hrev, occ_reverse]; exact hb
    · have hrev : (a :: w).reverse = w.reverse ++ [a] := List.reverse_cons
      rw [← hrev, occ_reverse]; exact ha

/-- The set `NF^+(S)` of maximal repeats paired with their positive net frequency
(`main.tex:332`). -/
def posNetFreq (S : List α) : Finset (List α × ℕ) :=
  ((maximalRepeats S).filter fun w => 1 ≤ netFreq S w).image fun w => (w, netFreq S w)

/-- Membership in `posNetFreq S`. -/
theorem mem_posNetFreq_iff {S : List α} {w : List α} {k : ℕ} :
    (w, k) ∈ posNetFreq S ↔ IsMaximalRepeat S w ∧ 1 ≤ netFreq S w ∧ k = netFreq S w := by
  simp only [posNetFreq, Finset.mem_image, Finset.mem_filter, mem_maximalRepeats_iff]
  constructor
  · rintro ⟨u, ⟨hm, hpos⟩, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact ⟨hm, hpos, rfl⟩
  · rintro ⟨hm, hpos, rfl⟩
    exact ⟨w, ⟨hm, hpos⟩, rfl⟩

/-! ### Unique sentinel consequences -/

/-- Every nonempty suffix of a sentinel-terminated string contains `sentinel` and therefore
occurs exactly once in `S`. -/
theorem EndsWithUniqueSentinel.occ_eq_one_of_suffix {sentinel : α} {S w : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (hsuf : w <:+ S) (hne : w ≠ []) :
    occ S w = 1 := by
  obtain ⟨T, rfl, hT⟩ := hS
  obtain ⟨p, hp⟩ := hsuf
  have hplen : p.length + w.length = T.length + 1 := by
    simpa only [List.length_append, List.length_singleton] using congrArg List.length hp
  have hwpos : 0 < w.length := List.length_pos_of_ne_nil hne
  have hsent_in_w : w[w.length - 1] = sentinel := by
    have hidx : (p ++ w)[T.length]'(by rw [hp, List.length_append, List.length_singleton]; omega) =
        sentinel := by
      simp only [hp, List.getElem_append_right (le_refl T.length), Nat.sub_self,
        List.getElem_singleton]
    rw [List.getElem_append_right (by omega : p.length ≤ T.length)] at hidx
    convert hidx using 2; omega
  rw [occ, Finset.card_eq_one]
  refine ⟨p.length, ?_⟩
  ext i
  simp only [mem_occPositions_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨hi, r, hr⟩
    have hlen : w.length + r.length = (T ++ [sentinel]).length - i := by
      simpa only [List.length_append, List.length_drop] using congrArg List.length hr
    have hidx_lt : i + (w.length - 1) < (T ++ [sentinel]).length := by
      simp only [List.length_append, List.length_singleton] at hlen ⊢; omega
    have hdrop_lt : w.length - 1 < ((T ++ [sentinel]).drop i).length := by
      rw [List.length_drop]; omega
    have hchar : (T ++ [sentinel])[i + (w.length - 1)] = sentinel := by
      have h1 : ((T ++ [sentinel]).drop i)[w.length - 1]'hdrop_lt = sentinel := by
        have hwr : (w ++ r)[w.length - 1]'(by rw [List.length_append]; omega) = sentinel := by
          rw [List.getElem_append_left (by omega)]; exact hsent_in_w
        simpa only [hr] using hwr
      simpa only [List.getElem_drop] using h1
    have hlast := (EndsWithUniqueSentinel.getElem_eq_iff ⟨T, rfl, hT⟩ hidx_lt).mp hchar
    simp only [List.length_append, List.length_singleton] at hlast
    omega
  · intro hi
    subst hi
    exact ⟨by rw [List.length_append, List.length_singleton]; omega, [],
      by rw [List.append_nil, ← hp, List.drop_left]⟩

/-- Under a unique sentinel, no nonempty suffix of `S` can be a repeat. -/
theorem EndsWithUniqueSentinel.not_isRepeat_of_suffix {sentinel : α} {S w : List α}
    (hS : EndsWithUniqueSentinel sentinel S) (hsuf : w <:+ S) (hne : w ≠ []) :
    ¬ IsRepeat S w := by
  rw [isRepeat_iff, hS.occ_eq_one_of_suffix hsuf hne]; omega

/-- Under a unique sentinel, `w` is a right-maximal repeat in `S` iff `w` has at least two
distinct right-extensions (`w` is an internal branching node of `STree(S)`). -/
theorem EndsWithUniqueSentinel.isRightMaximal_iff_two_le_card_rightExt {sentinel : α}
    {S w : List α} (hS : EndsWithUniqueSentinel sentinel S) :
    IsRightMaximal S w ↔ 2 ≤ (rightExt S w).card := by
  constructor
  · rintro ⟨hrep, hsuf | hcard⟩
    · by_cases hw : w = []
      · subst hw
        obtain ⟨T, rfl, hT⟩ := hS
        rw [isRepeat_iff, occ_nil, List.length_append, List.length_singleton] at hrep
        have hTne : T ≠ [] := by
          intro h0; subst h0; simp at hrep
        obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hTne
        have hcne : c ≠ sentinel := fun h => hT (h ▸ List.mem_cons_self)
        have hc : c ∈ rightExt ((c :: cs) ++ [sentinel]) [] := by
          rw [mem_rightExt_iff, List.nil_append]
          exact occ_pos_of_isInfix (List.cons_ne_nil _ _) ⟨[], cs ++ [sentinel], rfl⟩
        have hs : sentinel ∈ rightExt ((c :: cs) ++ [sentinel]) [] := by
          rw [mem_rightExt_iff, List.nil_append]
          exact occ_pos_of_isInfix (List.cons_ne_nil _ _) ⟨c :: cs, [], by simp⟩
        have hsub : ({c, sentinel} : Finset α) ⊆ rightExt ((c :: cs) ++ [sentinel]) [] := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have h2 : ({c, sentinel} : Finset α).card = 2 := Finset.card_pair hcne
        exact h2 ▸ Finset.card_le_card hsub
      · exact absurd hrep (hS.not_isRepeat_of_suffix hsuf hw)
    · exact hcard
  · intro hcard
    exact ⟨hcard.trans (card_rightExt_le_occ S w), Or.inr hcard⟩

/-! ### Abstract suffix tree `STree(S)` and Weiner links -/

/-- `w` is a leaf of `STree(S)` iff `w` is a nonempty suffix of `S`. -/
def IsLeafNode (S w : List α) : Prop :=
  w <:+ S ∧ w ≠ []

omit [DecidableEq α] in
/-- Characterization of `IsLeafNode`. -/
theorem isLeafNode_iff {S w : List α} : IsLeafNode S w ↔ w <:+ S ∧ w ≠ [] := Iff.rfl

instance instDecidableIsLeafNode (S w : List α) : Decidable (IsLeafNode S w) :=
  inferInstanceAs (Decidable (w <:+ S ∧ w ≠ []))

/-- `w` is an internal branching node of `STree(S)` iff `w` has at least two distinct
right-extensions in `S` (`main.tex:437, 485`). -/
def IsInternalBranchingNode (S w : List α) : Prop :=
  2 ≤ (rightExt S w).card

/-- Characterization of `IsInternalBranchingNode`. -/
theorem isInternalBranchingNode_iff {S w : List α} :
    IsInternalBranchingNode S w ↔ 2 ≤ (rightExt S w).card := Iff.rfl

instance instDecidableIsInternalBranchingNode (S w : List α) :
    Decidable (IsInternalBranchingNode S w) :=
  inferInstanceAs (Decidable (2 ≤ (rightExt S w).card))

/-- `w` is an explicit node of `STree(S)`: the root `[]`, an internal branching node, or a leaf. -/
def IsSuffixTreeNode (S w : List α) : Prop :=
  w = [] ∨ IsInternalBranchingNode S w ∨ IsLeafNode S w

/-- Characterization of `IsSuffixTreeNode`. -/
theorem isSuffixTreeNode_iff {S w : List α} :
    IsSuffixTreeNode S w ↔ w = [] ∨ IsInternalBranchingNode S w ∨ IsLeafNode S w := Iff.rfl

instance instDecidableIsSuffixTreeNode (S w : List α) : Decidable (IsSuffixTreeNode S w) :=
  inferInstanceAs (Decidable (w = [] ∨ IsInternalBranchingNode S w ∨ IsLeafNode S w))

/-- The root `[]` is always a node of `STree(S)`. -/
@[simp]
theorem isSuffixTreeNode_nil (S : List α) : IsSuffixTreeNode S [] := Or.inl rfl

/-- Under a unique sentinel, no leaf can also be an internal branching node. -/
theorem EndsWithUniqueSentinel.not_isInternalBranching_of_isLeaf {sentinel : α}
    {S w : List α} (hS : EndsWithUniqueSentinel sentinel S) (hleaf : IsLeafNode S w) :
    ¬ IsInternalBranchingNode S w := by
  intro hint
  have hrep : IsRepeat S w := hint.trans (card_rightExt_le_occ S w)
  exact hS.not_isRepeat_of_suffix hleaf.1 hleaf.2 hrep

/-- Every node of `STree(S)` is a substring of `S`. -/
theorem isInfix_of_isSuffixTreeNode {S w : List α} (h : IsSuffixTreeNode S w) : w <:+: S := by
  rcases h with rfl | hint | hleaf
  · exact List.nil_infix
  · exact isInfix_of_occ_pos (by have := hint.trans (card_rightExt_le_occ S w); omega)
  · exact hleaf.1.isInfix

/-- The finite set of all explicit nodes of `STree(S)`. -/
def suffixTreeNodes (S : List α) : Finset (List α) :=
  (substrs S).filter (IsSuffixTreeNode S)

/-- Membership in `suffixTreeNodes S` is `IsSuffixTreeNode S w`. -/
theorem mem_suffixTreeNodes_iff {S w : List α} :
    w ∈ suffixTreeNodes S ↔ IsSuffixTreeNode S w := by
  simp only [suffixTreeNodes, Finset.mem_filter, mem_substrs_iff, and_iff_right_iff_imp]
  exact isInfix_of_isSuffixTreeNode

/-- Suffix-link closure: every suffix of a node of `STree(S)` is again a node of `STree(S)`. -/
theorem isSuffixTreeNode_of_suffix {S u w : List α} (hw : IsSuffixTreeNode S w) (h : u <:+ w) :
    IsSuffixTreeNode S u := by
  by_cases hu : u = []
  · subst hu; exact isSuffixTreeNode_nil S
  · rcases hw with rfl | hint | hleaf
    · exact absurd (List.suffix_nil.mp h) hu
    · right; left
      refine hint.trans (Finset.card_le_card fun b hb => ?_)
      rw [mem_rightExt_iff] at hb ⊢
      have hinf : u ++ [b] <:+: w ++ [b] := by
        obtain ⟨p, rfl⟩ := h
        exact ⟨p, [], by simp [List.append_assoc]⟩
      exact hb.trans (occ_le_of_infix hinf)
    · right; right
      exact ⟨h.trans hleaf.1, hu⟩

/-- Suffix-link closure for `a :: v`: if `a :: v` is a node of `STree(S)`, then `v` is a node. -/
theorem isSuffixTreeNode_of_cons {S v : List α} {a : α} (h : IsSuffixTreeNode S (a :: v)) :
    IsSuffixTreeNode S v :=
  isSuffixTreeNode_of_suffix h (List.suffix_cons a v)

/-- The longest common prefix of two explicit nodes of `STree(S)` is again a node of `STree(S)`. -/
theorem isSuffixTreeNode_take_lcpLen {S y₁ y₂ : List α}
    (h₁ : IsSuffixTreeNode S y₁) (h₂ : IsSuffixTreeNode S y₂) :
    IsSuffixTreeNode S (y₁.take (List.lcpLen y₁ y₂)) := by
  set k := List.lcpLen y₁ y₂
  have hk₁ : k ≤ y₁.length := List.lcpLen_le_length_left y₁ y₂
  have hk₂ : k ≤ y₂.length := List.lcpLen_le_length_right y₁ y₂
  have htake : y₁.take k = y₂.take k := (List.le_lcpLen_iff.mp (le_refl k)).2.2
  by_cases h1 : k = y₁.length
  · rw [h1, List.take_length]; exact h₁
  · by_cases h2 : k = y₂.length
    · rw [htake, h2, List.take_length]; exact h₂
    · have hlt₁ : k < y₁.length := by omega
      have hlt₂ : k < y₂.length := by omega
      have hne : y₁[k] ≠ y₂[k] := by
        intro hEq
        have hsucc : k + 1 ≤ List.lcpLen y₁ y₂ := by
          rw [List.le_lcpLen_iff]
          refine ⟨by omega, by omega, ?_⟩
          rw [List.take_succ_eq_append_getElem hlt₁, List.take_succ_eq_append_getElem hlt₂,
            htake, hEq]
        omega
      right; left
      have hinf₁ : y₁.take k ++ [y₁[k]] <:+: S := by
        rw [← List.take_succ_eq_append_getElem hlt₁]
        exact (List.take_prefix (k + 1) y₁).isInfix.trans (isInfix_of_isSuffixTreeNode h₁)
      have hinf₂ : y₁.take k ++ [y₂[k]] <:+: S := by
        rw [htake, ← List.take_succ_eq_append_getElem hlt₂]
        exact (List.take_prefix (k + 1) y₂).isInfix.trans (isInfix_of_isSuffixTreeNode h₂)
      have hm₁ : y₁[k] ∈ rightExt S (y₁.take k) :=
        mem_rightExt_iff.mpr
          (occ_pos_of_isInfix (List.append_ne_nil_of_right_ne_nil _ (by simp)) hinf₁)
      have hm₂ : y₂[k] ∈ rightExt S (y₁.take k) :=
        mem_rightExt_iff.mpr
          (occ_pos_of_isInfix (List.append_ne_nil_of_right_ne_nil _ (by simp)) hinf₂)
      have hsub : ({y₁[k], y₂[k]} : Finset α) ⊆ rightExt S (y₁.take k) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [IsInternalBranchingNode, ← Finset.card_pair hne]
      exact Finset.card_le_card hsub

/-- Parent edge relation in `STree(S)`: `u` is the parent of `w` (`main.tex:442`). -/
def IsEdge (S u w : List α) : Prop :=
  IsSuffixTreeNode S u ∧ IsSuffixTreeNode S w ∧ u <+: w ∧ u ≠ w ∧
    ∀ x, IsSuffixTreeNode S x → u <+: x → x <+: w → x = u ∨ x = w

/-- Characterization of `IsEdge`. -/
theorem isEdge_iff {S u w : List α} :
    IsEdge S u w ↔ IsSuffixTreeNode S u ∧ IsSuffixTreeNode S w ∧ u <+: w ∧ u ≠ w ∧
      ∀ x, IsSuffixTreeNode S x → u <+: x → x <+: w → x = u ∨ x = w := Iff.rfl

/-- Computable parent function on `STree(S)`: returns the longest proper prefix of `w` that is
an explicit node of `STree(S)` (and `none` for `w = []`). -/
def parentNode (S w : List α) : Option (List α) :=
  ((List.range w.length).reverse.map fun l => w.take l).find? fun u =>
    decide (IsSuffixTreeNode S u)

/-- `parentNode S [] = none`. -/
@[simp]
theorem parentNode_nil (S : List α) : parentNode S [] = none := by
  simp only [parentNode, List.length_nil, List.range_zero, List.reverse_nil, List.map_nil,
    List.find?_nil]

/-- `parentNode S w = some u` characterizes the longest proper prefix node of `w`. -/
theorem parentNode_eq_some_iff {S w u : List α} :
    parentNode S w = some u ↔
      IsSuffixTreeNode S u ∧ u <+: w ∧ u ≠ w ∧
        ∀ x, IsSuffixTreeNode S x → u <+: x → x <+: w → x = u ∨ x = w := by
  set L := (List.range w.length).reverse.map fun l => w.take l
  have hpw : L.Pairwise (fun a b => b.length < a.length) := by
    rw [List.pairwise_map]
    have hrev : (List.range w.length).reverse.Pairwise (fun i j => j < i) := by
      rw [List.pairwise_reverse]; exact pairwise_lt_range w.length
    have hmem : ∀ i ∈ (List.range w.length).reverse, i < w.length := by
      intro i hi; rw [List.mem_reverse, List.mem_range] at hi; exact hi
    refine List.Pairwise.imp_of_mem ?_ hrev
    intro i j hi hj hji
    have hi' := hmem i hi
    have hj' := hmem j hj
    rw [List.length_take, List.length_take, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    exact hji
  have hmemL : ∀ z, z ∈ L ↔ z <+: w ∧ z ≠ w := by
    intro z
    simp only [L, List.mem_map, List.mem_reverse, List.mem_range]
    constructor
    · rintro ⟨l, hlt, rfl⟩
      exact ⟨List.take_prefix l w, fun h => by
        have := congrArg List.length h; rw [List.length_take] at this; omega⟩
    · rintro ⟨hpref, hne⟩
      have hlt : z.length < w.length := by
        have hle := hpref.length_le
        by_contra hge
        exact hne (hpref.eq_of_length (by omega))
      exact ⟨z.length, hlt, (List.prefix_iff_eq_take.mp hpref).symm⟩
  constructor
  · intro hfind
    obtain ⟨huDec, huL, hmin⟩ := find?_eq_some_of_pairwise hpw hfind
    have huNode : IsSuffixTreeNode S u := of_decide_eq_true huDec
    obtain ⟨huPref, huNe⟩ := (hmemL u).mp huL
    refine ⟨huNode, huPref, huNe, ?_⟩
    intro x hxNode hux hxw
    by_cases hxwEq : x = w
    · exact Or.inr hxwEq
    · have hxL : x ∈ L := (hmemL x).mpr ⟨hxw, hxwEq⟩
      rcases hmin x hxL (decide_eq_true hxNode) with rfl | hlt
      · exact Or.inl rfl
      · have hle := hux.length_le; omega
  · rintro ⟨huNode, huPref, huNe, hmax⟩
    refine find?_eq_some_of_unique_min hpw (decide_eq_true huNode) ((hmemL u).mpr ⟨huPref, huNe⟩) ?_
    intro x hxL hxDec hlt
    have hxNode : IsSuffixTreeNode S x := of_decide_eq_true hxDec
    obtain ⟨hxw, hxNe⟩ := (hmemL x).mp hxL
    have hux : u <+: x := prefix_of_prefix_of_length_le huPref hxw (Nat.le_of_lt hlt)
    rcases hmax x hxNode hux hxw with rfl | rfl
    · omega
    · exact hxNe rfl

/-- Every nonempty string has a `parentNode` (since `[]` is always a suffix tree node). -/
theorem parentNode_isSome_of_ne_nil {S w : List α} (hw : w ≠ []) :
    (parentNode S w).isSome := by
  unfold parentNode
  rw [List.find?_isSome]
  refine ⟨[], ?_, decide_eq_true (isSuffixTreeNode_nil S)⟩
  simp only [List.mem_map, List.mem_reverse, List.mem_range]
  exact ⟨0, List.length_pos_of_ne_nil hw, List.take_zero⟩

/-- `IsEdge S u w` iff `w` is a node of `STree(S)` whose `parentNode` is `some u`. -/
theorem isEdge_iff_parentNode {S u w : List α} :
    IsEdge S u w ↔ IsSuffixTreeNode S w ∧ parentNode S w = some u := by
  rw [IsEdge, parentNode_eq_some_iff]
  tauto

/-- `u` has an out-edge in `STree(S)` beginning with character `c` and leading to `w`. -/
def outEdgeChar (S u w : List α) (c : α) : Prop :=
  IsEdge S u w ∧ u ++ [c] <+: w

/-- Characterization of `outEdgeChar`. -/
theorem outEdgeChar_iff {S u w : List α} {c : α} :
    outEdgeChar S u w c ↔ IsEdge S u w ∧ u ++ [c] <+: w := Iff.rfl

/-- Out-edges from a node `u` have mutually distinct first characters (`main.tex:438`). -/
theorem eq_of_outEdgeChar {S u w₁ w₂ : List α} {c : α}
    (h₁ : outEdgeChar S u w₁ c) (h₂ : outEdgeChar S u w₂ c) : w₁ = w₂ := by
  have hz := isSuffixTreeNode_take_lcpLen h₁.1.2.1 h₂.1.2.1
  set z := w₁.take (List.lcpLen w₁ w₂)
  have hu₁ : u ++ [c] <+: w₁ := h₁.2
  have hu₂ : u ++ [c] <+: w₂ := h₂.2
  have hle : u.length + 1 ≤ List.lcpLen w₁ w₂ := by
    rw [List.le_lcpLen_iff]
    have hl₁ := hu₁.length_le
    have hl₂ := hu₂.length_le
    simp only [List.length_append, List.length_singleton] at hl₁ hl₂
    refine ⟨hl₁, hl₂, ?_⟩
    have ht₁ := List.prefix_iff_eq_take.mp hu₁
    have ht₂ := List.prefix_iff_eq_take.mp hu₂
    simp only [List.length_append, List.length_singleton] at ht₁ ht₂
    exact ht₁.symm.trans ht₂
  have huz : u <+: z :=
    prefix_of_prefix_of_length_le h₁.1.2.2.1 (List.take_prefix _ w₁) (by
      rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left w₁ w₂)]; omega)
  have hzw₁ : z <+: w₁ := List.take_prefix _ w₁
  have hzw₂ : z <+: w₂ := by
    have htake : w₁.take (List.lcpLen w₁ w₂) = w₂.take (List.lcpLen w₁ w₂) :=
      (List.le_lcpLen_iff.mp (le_refl _)).2.2
    rw [show z = w₂.take (List.lcpLen w₁ w₂) from htake]
    exact List.take_prefix _ w₂
  have hne_u : z ≠ u := by
    intro hEq
    have hlen := congrArg List.length hEq
    rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left w₁ w₂)] at hlen
    omega
  have hz₁ : z = w₁ := (h₁.1.2.2.2.2 z hz huz hzw₁).resolve_left hne_u
  have hz₂ : z = w₂ := (h₂.1.2.2.2.2 z hz huz hzw₂).resolve_left hne_u
  exact hz₁.symm.trans hz₂

/-- The locus of a string `x` in `STree(S)`: the unique shortest explicit node having `x` as a
prefix, or `none` if no node has `x` as a prefix. -/
def locus (S x : List α) : Option (List α) :=
  (substrsList S).find? fun w => decide (IsSuffixTreeNode S w ∧ x <+: w)

/-- `locus S x = some y` iff `y` is the unique shortest node of `STree(S)` with prefix `x`,
equivalently a prefix of every node of `STree(S)` having `x` as a prefix. -/
theorem locus_eq_some_iff {S x y : List α} :
    locus S x = some y ↔
      IsSuffixTreeNode S y ∧ x <+: y ∧ ∀ w, IsSuffixTreeNode S w → x <+: w → y <+: w := by
  have hpw := pairwise_length_substrsList S
  constructor
  · intro hfind
    obtain ⟨hyDec, _, hmin⟩ := find?_eq_some_of_pairwise hpw hfind
    obtain ⟨hyNode, hxy⟩ := of_decide_eq_true hyDec
    refine ⟨hyNode, hxy, ?_⟩
    intro w hwNode hxw
    have hzNode := isSuffixTreeNode_take_lcpLen hyNode hwNode
    set z := y.take (List.lcpLen y w)
    have hxz : x <+: z := by
      have hkx : x.length ≤ List.lcpLen y w := by
        rw [List.le_lcpLen_iff]
        exact ⟨hxy.length_le, hxw.length_le,
          (List.prefix_iff_eq_take.mp hxy).symm.trans (List.prefix_iff_eq_take.mp hxw)⟩
      exact prefix_of_prefix_of_length_le hxy (List.take_prefix _ y) (by
        rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left y w)]; exact hkx)
    have hzMem : z ∈ substrsList S := mem_substrsList_iff.mpr (isInfix_of_isSuffixTreeNode hzNode)
    have hzlen_ge : y.length ≤ z.length := by
      rcases hmin z hzMem (decide_eq_true ⟨hzNode, hxz⟩) with hEq | hle
      · rw [hEq]
      · exact hle
    have hk : y.length ≤ List.lcpLen y w := by
      rw [List.length_take, Nat.min_eq_left (List.lcpLen_le_length_left y w)] at hzlen_ge
      exact hzlen_ge
    have hkeq : List.lcpLen y w = y.length :=
      Nat.le_antisymm (List.lcpLen_le_length_left y w) hk
    have hyz : y = z := by simp only [z, hkeq, List.take_length]
    rw [hyz]
    have htake : y.take (List.lcpLen y w) = w.take (List.lcpLen y w) :=
      (List.le_lcpLen_iff.mp (le_refl _)).2.2
    simp only [z, htake]
    exact List.take_prefix _ w
  · rintro ⟨hyNode, hxy, hprefAll⟩
    have hyMem : y ∈ substrsList S := mem_substrsList_iff.mpr (isInfix_of_isSuffixTreeNode hyNode)
    cases h : locus S x with
    | none =>
      unfold locus at h
      rw [List.find?_eq_none] at h
      have hno := h y hyMem
      rw [decide_eq_true ⟨hyNode, hxy⟩] at hno
      simp at hno
    | some z =>
      obtain ⟨hzDec, _, hmin⟩ := find?_eq_some_of_pairwise hpw h
      obtain ⟨hzNode, hxz⟩ := of_decide_eq_true hzDec
      have hyz : y <+: z := hprefAll z hzNode hxz
      have hlen₁ : y.length ≤ z.length := hyz.length_le
      have hlen₂ : z.length ≤ y.length := by
        rcases hmin y hyMem (decide_eq_true ⟨hyNode, hxy⟩) with rfl | hle
        · exact le_rfl
        · exact hle
      rw [hyz.eq_of_length (Nat.le_antisymm hlen₁ hlen₂)]

/-- `locus S x = some x` iff `x` is already an explicit node of `STree(S)`. -/
theorem locus_eq_self_iff {S x : List α} :
    locus S x = some x ↔ IsSuffixTreeNode S x := by
  rw [locus_eq_some_iff]
  exact ⟨fun h => h.1, fun hx => ⟨hx, List.prefix_rfl, fun _ _ hxw => hxw⟩⟩

/-- For nonempty `x`, `locus S x` is defined iff `0 < occ S x` (equivalently `x <:+: S`). -/
theorem locus_isSome_iff_occ_pos {S x : List α} (hx : x ≠ []) :
    (locus S x).isSome ↔ 0 < occ S x := by
  constructor
  · intro h
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hyNode, hxy, _⟩ := locus_eq_some_iff.mp hy
    exact occ_pos_of_isInfix hx (hxy.isInfix.trans (isInfix_of_isSuffixTreeNode hyNode))
  · intro h
    obtain ⟨i, hi, hpre⟩ := occ_pos_iff.mp h
    have hleaf : IsSuffixTreeNode S (S.drop i) := by
      right; right
      refine ⟨List.drop_suffix i S, fun h0 => ?_⟩
      have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this
      omega
    unfold locus
    rw [List.find?_isSome]
    exact ⟨S.drop i, mem_substrsList_iff.mpr (isInfix_of_isSuffixTreeNode hleaf),
      decide_eq_true ⟨hleaf, hpre⟩⟩

/-- Every occurrence of `x` in `S` extends to an occurrence of `locus S x`, so
`occ S x = occ S y` whenever `locus S x = some y`. -/
theorem occ_eq_of_locus_eq_some {S x y : List α} (h : locus S x = some y) :
    occ S x = occ S y := by
  obtain ⟨_, hxy, hprefAll⟩ := locus_eq_some_iff.mp h
  apply Nat.le_antisymm _ (occ_le_of_prefix hxy)
  apply Finset.card_le_card
  intro i hi
  rw [mem_occPositions_iff] at hi ⊢
  have hleaf : IsSuffixTreeNode S (S.drop i) := by
    right; right
    refine ⟨List.drop_suffix i S, fun h0 => ?_⟩
    have := congrArg List.length h0; simp only [List.length_drop, List.length_nil] at this
    omega
  exact ⟨hi.1, hprefAll (S.drop i) hleaf hi.2⟩

/-- Weiner link `W_link_a(v)` in `STree(S)` (`main.tex:470-472`). -/
def weinerLink (S : List α) (a : α) (v : List α) : Option (List α) :=
  if IsSuffixTreeNode S v then locus S (a :: v) else none

/-- Characterization of `weinerLink S a v = some w`. -/
theorem weinerLink_eq_some_iff {S v w : List α} {a : α} :
    weinerLink S a v = some w ↔
      IsSuffixTreeNode S v ∧ IsSuffixTreeNode S w ∧ a :: v <+: w ∧
        ∀ x, IsSuffixTreeNode S x → a :: v <+: x → w <+: x := by
  unfold weinerLink
  split_ifs with hv
  · rw [locus_eq_some_iff]
    exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  · simp [hv]

/-- `weinerLink S a v` is defined iff `v` is a node of `STree(S)` and `0 < occ S (a :: v)`. -/
theorem weinerLink_isSome_iff {S v : List α} {a : α} :
    (weinerLink S a v).isSome ↔ IsSuffixTreeNode S v ∧ 0 < occ S (a :: v) := by
  unfold weinerLink
  split_ifs with hv
  · rw [locus_isSome_iff_occ_pos (List.cons_ne_nil a v)]
    exact ⟨fun h => ⟨hv, h⟩, fun h => h.2⟩
  · simp [hv]

/-- Hard Weiner link `W_link_a(v) = av` (`main.tex:474-475`). -/
def IsHardWeinerLink (S : List α) (a : α) (v w : List α) : Prop :=
  weinerLink S a v = some w ∧ w = a :: v

/-- `IsHardWeinerLink S a v (a :: v)` holds iff `a :: v` is a node of `STree(S)`. -/
theorem isHardWeinerLink_iff {S v : List α} {a : α} :
    IsHardWeinerLink S a v (a :: v) ↔ IsSuffixTreeNode S (a :: v) := by
  rw [IsHardWeinerLink, weinerLink_eq_some_iff]
  constructor
  · exact fun h => h.1.2.1
  · intro hav
    exact ⟨⟨isSuffixTreeNode_of_cons hav, hav, List.prefix_rfl, fun _ _ h => h⟩, rfl⟩

/-- Soft Weiner link `W_link_a(v) = avy` with `y ≠ []` (`main.tex:474-475`). -/
def IsSoftWeinerLink (S : List α) (a : α) (v w : List α) : Prop :=
  weinerLink S a v = some w ∧ w ≠ a :: v

/-- Characterization of `IsSoftWeinerLink`. -/
theorem isSoftWeinerLink_iff {S v w : List α} {a : α} :
    IsSoftWeinerLink S a v w ↔ weinerLink S a v = some w ∧ w ≠ a :: v := Iff.rfl

/-- Characterization of `IsHardWeinerLink` for general target `w`. -/
theorem isHardWeinerLink_eq_iff {S v w : List α} {a : α} :
    IsHardWeinerLink S a v w ↔ weinerLink S a v = some w ∧ w = a :: v := Iff.rfl

/-- A soft Weiner link `W_link_a(v) = w` decomposes as `w = a :: v ++ y` with `y ≠ []`. -/
theorem IsSoftWeinerLink.exists_suffix {S v w : List α} {a : α}
    (h : IsSoftWeinerLink S a v w) : ∃ y : List α, y ≠ [] ∧ w = a :: v ++ y := by
  obtain ⟨_, _, hpref, _⟩ := weinerLink_eq_some_iff.mp h.1
  obtain ⟨y, hy⟩ := hpref
  refine ⟨y, ?_, by simpa [List.cons_append] using hy.symm⟩
  intro hy0; subst hy0
  exact h.2 (by simpa using hy.symm)

/-- The finite set of all (hard and soft) Weiner links `(v, a)` in `STree(S)`. -/
def weinerLinks (S : List α) : Finset (List α × α) :=
  (suffixTreeNodes S ×ˢ S.toFinset).filter fun p => (weinerLink S p.2 p.1).isSome

/-- Membership in `weinerLinks S`. -/
theorem mem_weinerLinks_iff {S v : List α} {a : α} :
    (v, a) ∈ weinerLinks S ↔ IsSuffixTreeNode S v ∧ 0 < occ S (a :: v) := by
  simp only [weinerLinks, Finset.mem_filter, Finset.mem_product, mem_suffixTreeNodes_iff,
    List.mem_toFinset, weinerLink_isSome_iff]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨⟨h.1, (isInfix_of_occ_pos h.2).subset List.mem_cons_self⟩, h⟩

/-- Tree depth (edge distance from the root `[]`) of a node `w` in `STree(S)`. -/
def treeDepth (S w : List α) : ℕ :=
  ((suffixTreeNodes S).filter fun u => u <+: w ∧ u ≠ w).card

/-- `treeDepth S w` equals the number of proper prefix nodes of `w` in `STree(S)`. -/
theorem treeDepth_eq_card (S w : List α) :
    treeDepth S w = ((suffixTreeNodes S).filter fun u => u <+: w ∧ u ≠ w).card := by rfl

/-- The root `[]` has tree depth `0`. -/
@[simp]
theorem treeDepth_nil (S : List α) : treeDepth S [] = 0 := by
  simp only [treeDepth, List.prefix_nil, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _ h
  exact h.2 h.1

/-- Along any edge `u → w` of `STree(S)`, `treeDepth S w = treeDepth S u + 1`. -/
theorem treeDepth_eq_succ_of_isEdge {S u w : List α} (h : IsEdge S u w) :
    treeDepth S w = treeDepth S u + 1 := by
  unfold treeDepth
  have hinsert : (suffixTreeNodes S).filter (fun x => x <+: w ∧ x ≠ w) =
      insert u ((suffixTreeNodes S).filter fun x => x <+: u ∧ x ≠ u) := by
    ext x
    simp only [Finset.mem_filter, mem_suffixTreeNodes_iff, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxw, hxne⟩
      by_cases hxu : x = u
      · exact Or.inl hxu
      · right
        refine ⟨hx, ?_, hxu⟩
        by_contra hnot
        have hux : u <+: x := by
          have hl : u.length ≤ x.length := by
            by_contra hgt
            exact hnot (prefix_of_prefix_of_length_le hxw h.2.2.1 (by omega))
          exact prefix_of_prefix_of_length_le h.2.2.1 hxw hl
        rcases h.2.2.2.2 x hx hux hxw with rfl | rfl
        · exact hxu rfl
        · exact hxne rfl
    · rintro (rfl | ⟨hx, hxu, hxne⟩)
      · exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
      · refine ⟨hx, hxu.trans h.2.2.1, fun hxw => ?_⟩
        subst hxw
        have hl1 := hxu.length_le
        have hl2 := h.2.2.1.length_le
        exact h.2.2.2.1 (h.2.2.1.eq_of_length (Nat.le_antisymm hl2 hl1))
  rw [hinsert, Finset.card_insert_of_notMem]
  simp only [Finset.mem_filter, ne_eq, not_true_eq_false, and_false, not_false_eq_true]

/-- Suffix-link depth inequality: `treeDepth S (a :: v) ≤ treeDepth S v + 1`. -/
theorem treeDepth_cons_le_succ (S : List α) (a : α) (v : List α) :
    treeDepth S (a :: v) ≤ treeDepth S v + 1 := by
  unfold treeDepth
  set A := (suffixTreeNodes S).filter fun u => u <+: a :: v ∧ u ≠ a :: v
  have hle : A.card ≤ (A.erase []).card + 1 := by
    by_cases hmem : [] ∈ A
    · have := Finset.card_erase_add_one hmem; omega
    · rw [Finset.erase_eq_of_notMem hmem]; omega
  suffices hA₀ : (A.erase []).card ≤
      ((suffixTreeNodes S).filter fun u => u <+: v ∧ u ≠ v).card by omega
  refine Finset.card_le_card_of_injOn List.tail (fun u hu => ?_) (fun u₁ hu₁ u₂ hu₂ hEq => ?_)
  · simp only [A, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter,
      mem_suffixTreeNodes_iff] at hu ⊢
    obtain ⟨hne, huNode, hpref, huNe⟩ := hu
    obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
    rw [List.cons_prefix_cons] at hpref
    simp only [List.tail_cons]
    refine ⟨isSuffixTreeNode_of_cons huNode, hpref.2, fun hcs => ?_⟩
    exact huNe (by rw [hpref.1, hcs])
  · simp only [A, Finset.mem_coe, Finset.mem_erase, Finset.mem_filter] at hu₁ hu₂
    obtain ⟨c₁, cs₁, rfl⟩ := List.exists_cons_of_ne_nil hu₁.1
    obtain ⟨c₂, cs₂, rfl⟩ := List.exists_cons_of_ne_nil hu₂.1
    simp only [List.tail_cons] at hEq
    have hc₁ := (List.cons_prefix_cons.mp hu₁.2.2.1).1
    have hc₂ := (List.cons_prefix_cons.mp hu₂.2.2.1).1
    rw [hc₁, hc₂, hEq]

/-- Pure-list occurrence counter agreeing with `occ S w`, enabling fast kernel evaluation on
concrete strings without unfolding `Finset` quotients. -/
@[expose] def occList (S w : List α) : ℕ :=
  (List.range S.length).countP fun i => decide (w <+: S.drop i)

/-- `occ S w` equals the pure-list count `occList S w`. -/
theorem occ_eq_occList (S w : List α) : occ S w = occList S w := by
  unfold occ occPositions occList
  have hfilt : (Finset.range S.length).filter (fun i => w <+: S.drop i) =
      ((List.range S.length).filter fun i => decide (w <+: S.drop i)).toFinset := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset, List.mem_filter,
      List.mem_range, decide_eq_true_eq]
  rw [hfilt, List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]

/-- Pure-list enumeration of `Φ_S(w)` (deduplicated). -/
@[expose] def netOccPairsList (S w : List α) : List (α × α) :=
  let chars := S.dedup
  (chars.flatMap fun a => chars.map fun b => (a, b)).filter fun p =>
    decide (2 ≤ occList S w ∧ occList S (p.1 :: w ++ [p.2]) = 1 ∧
      occList S (p.1 :: w) = 1 ∧ occList S (w ++ [p.2]) = 1)

/-- `netOccPairs S w` equals `(netOccPairsList S w).toFinset`. -/
theorem netOccPairs_eq_toFinset (S w : List α) :
    netOccPairs S w = (netOccPairsList S w).toFinset := by
  ext ⟨a, b⟩
  simp only [mem_netOccPairs_iff, isRepeat_iff, netOccPairsList, List.mem_toFinset, List.mem_filter,
    List.mem_flatMap, List.mem_map, List.mem_dedup, decide_eq_true_eq, occ_eq_occList]
  constructor
  · rintro ⟨hrep, hab, ha, hb⟩
    refine ⟨?_, hrep, hab, ha, hb⟩
    have haMem : a ∈ S :=
      (isInfix_of_occ_pos (by rw [occ_eq_occList]; exact by omega : 0 < occ S (a :: w))).subset
        List.mem_cons_self
    have hbMem : b ∈ S :=
      (isInfix_of_occ_pos (by rw [occ_eq_occList]; exact by omega : 0 < occ S (w ++ [b]))).subset
        (List.mem_append_right w (List.mem_singleton_self b))
    exact ⟨a, haMem, b, hbMem, rfl⟩
  · exact fun h => h.2

/-- Pure-list net-frequency evaluator agreeing with `netFreq S w`. -/
@[expose] def netFreqList (S w : List α) : ℕ :=
  (netOccPairsList S w).length

/-- `netFreq S w` equals `netFreqList S w`. -/
theorem netFreq_eq_netFreqList (S w : List α) : netFreq S w = netFreqList S w := by
  rw [netFreq_eq_card, netOccPairs_eq_toFinset, netFreqList]
  apply List.toFinset_card_of_nodup
  apply List.Nodup.filter
  have hnd : S.dedup.Nodup := List.nodup_dedup S
  rw [List.nodup_flatMap]
  refine ⟨fun a _ => hnd.map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
  refine hnd.pairwise_of_forall_ne fun a₁ _ a₂ _ hne => ?_
  change List.Disjoint (S.dedup.map fun b => (a₁, b)) (S.dedup.map fun b => (a₂, b))
  rw [List.disjoint_left]
  intro p hp₁ hp₂
  simp only [List.mem_map] at hp₁ hp₂
  obtain ⟨b₁, _, rfl⟩ := hp₁
  obtain ⟨b₂, _, hEq⟩ := hp₂
  exact hne (Prod.mk.inj hEq).1.symm

/-- Pure-list evaluator for `posNetFreq S` (`NF^+(S)`), pre-filtering to repeats for fast
kernel reduction. -/
@[expose] def posNetFreqList (S : List α) : List (List α × ℕ) :=
  let reps := ((substrsList S).filter fun w => decide (2 ≤ occList S w)).dedup
  (reps.filter fun w => decide (1 ≤ netFreqList S w)).map fun w => (w, netFreqList S w)

/-- Membership characterization for `posNetFreqList S`. -/
theorem mem_posNetFreqList_iff {S : List α} {p : List α × ℕ} :
    p ∈ posNetFreqList S ↔
      p.1 <:+: S ∧ 2 ≤ occ S p.1 ∧ 1 ≤ netFreq S p.1 ∧ p.2 = netFreq S p.1 := by
  rcases p with ⟨w, k⟩
  simp only [posNetFreqList, List.mem_map, List.mem_filter, List.mem_dedup, mem_substrsList_iff,
    decide_eq_true_eq, ← occ_eq_occList, ← netFreq_eq_netFreqList, Prod.mk.injEq]
  constructor
  · rintro ⟨u, ⟨⟨hin, hrep⟩, hpos⟩, rfl, rfl⟩
    exact ⟨hin, hrep, hpos, rfl⟩
  · rintro ⟨hin, hrep, hpos, rfl⟩
    exact ⟨w, ⟨⟨hin, hrep⟩, hpos⟩, rfl, rfl⟩

end DecidableCore

end Papers.arxiv_2410_06837
