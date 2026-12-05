module

/- Source paper attribution (adapted work):
   Authors: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton.
   Title: "Metered Parking Functions", arXiv:2406.12941 (arXiv:2406.12941v1),
   https://arxiv.org/abs/2406.12941.
   Copyright (c) 2024 Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode;
   see Section 5 for the disclaimer of warranties, provided without warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.Rectangular
public import PaperLib.LinearAlgebra.TensorAlgebra.Shuffle

/-!
# Rectangular `(m, n)`-Parking Function Shuffles

This module formalizes disjoint-alphabet word shuffles, value-filtered subsequences `belowSubseq`
and `aboveSubseq`, and rectangular `(m, n)`-parking function shuffles `Sh_m(k - 1, n - k)` from
Section 4 of `arXiv:2406.12941v1`, proved under standard Lean axioms.

## Main declarations

* `belowSubseq`, `aboveSubseq`, `belowSubseq_succ`, `aboveSubseq_succ`, `belowTuple`, `aboveTuple`,
  `card_filter_belowTuple_le`, `card_filter_aboveTuple_le`.
* `IsParkingShuffle`, `parkingShuffles`, `isParkingShuffle_iff_subseq`,
  `mem_parkingShuffles_iff_subseq`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 4 (`\label{sec:t=m-2}`,
  lines 1308–1324): definition and subsequence characterization of `Sh_m(k - 1, n - k)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Disjoint-alphabet word shuffles and ordered value subsequences -/

section DisjointShuffle

private lemma mem_or_mem_of_mem_shuffleWords {α : Type*} {u v z : List α}
    (hz : z ∈ List.shuffleWords u v) {x : α} (hx : x ∈ z) : x ∈ u ∨ x ∈ v := by
  induction u generalizing v z with
  | nil => simp only [List.shuffleWords_nil_left, List.mem_singleton] at hz; exact Or.inr (hz ▸ hx)
  | cons a u ihu =>
    induction v generalizing z with
    | nil =>
      simp only [List.shuffleWords_nil_right, List.mem_singleton] at hz; exact Or.inl (hz ▸ hx)
    | cons b v ihv =>
      rw [List.shuffleWords_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ <;> rcases List.mem_cons.mp hx with rfl | hxw
      · exact Or.inl List.mem_cons_self
      · exact (ihu hw hxw).imp (List.mem_cons_of_mem a) id
      · exact Or.inr List.mem_cons_self
      · exact (ihv hw hxw).imp id (List.mem_cons_of_mem b)

private lemma filter_eq_left_of_mem_shuffleWords {α : Type*} {p : α → Bool} {u v z : List α}
    (hz : z ∈ List.shuffleWords u v) (hu : ∀ x ∈ u, p x = true) (hv : ∀ y ∈ v, p y = false) :
    z.filter p = u := by
  induction u generalizing v z with
  | nil =>
    simp only [List.shuffleWords_nil_left, List.mem_singleton] at hz; subst hz
    exact List.filter_eq_nil_iff.mpr fun y hy ↦ by simp [hv y hy]
  | cons a u ihu =>
    have ha : p a = true := hu a List.mem_cons_self
    have hu' : ∀ x ∈ u, p x = true := fun x hx ↦ hu x (List.mem_cons_of_mem a hx)
    induction v generalizing z with
    | nil =>
      simp only [List.shuffleWords_nil_right, List.mem_singleton] at hz; subst hz
      exact List.filter_eq_self.mpr hu
    | cons b v ihv =>
      have hb : p b = false := hv b List.mem_cons_self
      have hv' : ∀ y ∈ v, p y = false := fun y hy ↦ hv y (List.mem_cons_of_mem b hy)
      rw [List.shuffleWords_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · rw [List.filter_cons_of_pos ha, ihu hw hu' hv]
      · rw [List.filter_cons_of_neg (by simp [hb]), ihv hw hv']

private lemma filter_eq_right_of_mem_shuffleWords {α : Type*} {q : α → Bool} {u v z : List α}
    (hz : z ∈ List.shuffleWords u v) (hu : ∀ x ∈ u, q x = false) (hv : ∀ y ∈ v, q y = true) :
    z.filter q = v :=
  filter_eq_left_of_mem_shuffleWords ((List.shuffleWords_perm_comm u v).subset hz) hv hu

private lemma mem_shuffleWords_filter {α : Type*} (z : List α) (p : α → Bool) :
    z ∈ List.shuffleWords (z.filter p) (z.filter fun x ↦ !p x) := by
  induction z with
  | nil => simp
  | cons c w ih =>
    cases hc : p c
    · rw [List.filter_cons_of_neg (by simp [hc]), List.filter_cons_of_pos (by simp [hc])]
      cases hu : w.filter p with
      | nil => rw [hu, List.shuffleWords_nil_left, List.mem_singleton] at ih; rw [← ih]; simp
      | cons a u' =>
        rw [hu] at ih; rw [List.shuffleWords_cons_cons, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨w, ih, rfl⟩)
    · rw [List.filter_cons_of_pos hc, List.filter_cons_of_neg (by simp [hc])]
      cases hv : w.filter (fun x ↦ !p x) with
      | nil => rw [hv, List.shuffleWords_nil_right, List.mem_singleton] at ih; rw [← ih]; simp
      | cons b v' =>
        rw [hv] at ih; rw [List.shuffleWords_cons_cons, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨w, ih, rfl⟩)

private lemma card_succ_preimage {r : ℕ} (S : Finset (Fin (r + 1))) :
    S.card = (if (0 : Fin (r + 1)) ∈ S then 1 else 0) +
      (Finset.univ.filter fun j : Fin r ↦ j.succ ∈ S).card := by
  have hsub : S = (if (0 : Fin (r + 1)) ∈ S then {0} else ∅) ∪
      (Finset.univ.filter fun j : Fin r ↦ j.succ ∈ S).image Fin.succ := by
    ext i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> (by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0])
  have hdisj : Disjoint (if (0 : Fin (r + 1)) ∈ S then ({0} : Finset (Fin (r + 1))) else ∅)
      ((Finset.univ.filter fun j : Fin r ↦ j.succ ∈ S).image Fin.succ) := by
    by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0]
  conv_lhs => rw [hsub]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Fin.succ_injective r)]
  by_cases h0 : (0 : Fin (r + 1)) ∈ S <;> simp [h0]

/-- The ordered subsequence of entries in `w : Fin r → Fin n` with value `< k - 1`, viewed as a
list in `Fin (k - 1)` (one-indexed entries strictly below `k`). -/
def belowSubseq (k : ℕ) {r n : ℕ} (w : Fin r → Fin n) : List (Fin (k - 1)) :=
  (List.ofFn w).filterMap fun x ↦ if h : x.1 < k - 1 then some ⟨x.1, h⟩ else none

/-- Definitional unfolding of `belowSubseq`. -/
theorem belowSubseq_def (k : ℕ) {r n : ℕ} (w : Fin r → Fin n) :
    belowSubseq k w =
      (List.ofFn w).filterMap fun x ↦ if h : x.1 < k - 1 then some ⟨x.1, h⟩ else none := by rfl

/-- The ordered subsequence of entries in `w : Fin r → Fin n` with value `≥ k`, shifted down by `k`
into `Fin (n - k)` (one-indexed entries strictly above `k` shifted down by `k`). -/
def aboveSubseq (k : ℕ) {r n : ℕ} (w : Fin r → Fin n) : List (Fin (n - k)) :=
  (List.ofFn w).filterMap fun x ↦ if h : k ≤ x.1 then some ⟨x.1 - k, by omega⟩ else none

/-- Definitional unfolding of `aboveSubseq`. -/
theorem aboveSubseq_def (k : ℕ) {r n : ℕ} (w : Fin r → Fin n) :
    aboveSubseq k w =
      (List.ofFn w).filterMap fun x ↦ if h : k ≤ x.1 then some ⟨x.1 - k, by omega⟩ else none := by
  rfl

/-- Head-tail unfolding of `belowSubseq` on `Fin (r + 1) → Fin n`. -/
theorem belowSubseq_succ (k : ℕ) {r n : ℕ} (w : Fin (r + 1) → Fin n) :
    belowSubseq k w = if h : (w 0).1 < k - 1 then ⟨(w 0).1, h⟩ :: belowSubseq k (fun i ↦ w i.succ)
      else belowSubseq k (fun i ↦ w i.succ) := by
  rw [belowSubseq_def, belowSubseq_def, List.ofFn_succ]; by_cases h : (w 0).1 < k - 1 <;> simp [h]

/-- Head-tail unfolding of `aboveSubseq` on `Fin (r + 1) → Fin n`. -/
theorem aboveSubseq_succ (k : ℕ) {r n : ℕ} (w : Fin (r + 1) → Fin n) :
    aboveSubseq k w = if h : k ≤ (w 0).1 then ⟨(w 0).1 - k, by omega⟩ ::
      aboveSubseq k (fun i ↦ w i.succ) else aboveSubseq k (fun i ↦ w i.succ) := by
  rw [aboveSubseq_def, aboveSubseq_def, List.ofFn_succ]; by_cases h : k ≤ (w 0).1 <;> simp [h]

/-- Tuple view `Fin d → Fin (k - 1)` of `belowSubseq k w` when its length equals `d`. -/
def belowTuple {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n) (hd : (belowSubseq k w).length = d) :
    Fin d → Fin (k - 1) := fun i ↦ (belowSubseq k w)[i.1]'(hd ▸ i.2)

/-- Definitional unfolding of `belowTuple`. -/
theorem belowTuple_def {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n)
    (hd : (belowSubseq k w).length = d) :
    belowTuple k w hd = fun i ↦ (belowSubseq k w)[i.1]'(hd ▸ i.2) := by rfl

@[simp, grind =]
theorem belowTuple_apply {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n)
    (hd : (belowSubseq k w).length = d) (i : Fin d) :
    belowTuple k w hd i = (belowSubseq k w)[i.1]'(hd ▸ i.2) := by rfl

@[simp, grind =]
theorem ofFn_belowTuple {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n)
    (hd : (belowSubseq k w).length = d) :
    List.ofFn (belowTuple k w hd) = belowSubseq k w := by subst hd; exact List.ofFn_getElem

/-- Tuple view `Fin d → Fin (n - k)` of `aboveSubseq k w` when its length equals `d`. -/
def aboveTuple {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n) (hd : (aboveSubseq k w).length = d) :
    Fin d → Fin (n - k) := fun i ↦ (aboveSubseq k w)[i.1]'(hd ▸ i.2)

/-- Definitional unfolding of `aboveTuple`. -/
theorem aboveTuple_def {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n)
    (hd : (aboveSubseq k w).length = d) :
    aboveTuple k w hd = fun i ↦ (aboveSubseq k w)[i.1]'(hd ▸ i.2) := by rfl

@[simp, grind =]
theorem aboveTuple_apply {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n)
    (hd : (aboveSubseq k w).length = d) (i : Fin d) :
    aboveTuple k w hd i = (aboveSubseq k w)[i.1]'(hd ▸ i.2) := by rfl

@[simp, grind =]
theorem ofFn_aboveTuple {r n d : ℕ} (k : ℕ) (w : Fin r → Fin n)
    (hd : (aboveSubseq k w).length = d) :
    List.ofFn (aboveTuple k w hd) = aboveSubseq k w := by subst hd; exact List.ofFn_getElem

private lemma length_filter_ofFn {r : ℕ} {α : Type*} (u : Fin r → α) (p : α → Bool) :
    ((List.ofFn u).filter p).length = (Finset.univ.filter fun i : Fin r ↦ p (u i) = true).card := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, card_succ_preimage]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases hp : p (u 0)
    · rw [List.filter_cons_of_neg (by simp [hp]), ih (fun i ↦ u i.succ)]; simp
    · rw [List.filter_cons_of_pos hp, List.length_cons, ih (fun i ↦ u i.succ)]; simp [Nat.add_comm]

/-- The length of `belowSubseq k w` equals `# {i | (w i).1 < k - 1}`. -/
@[simp, grind =]
theorem length_belowSubseq (k : ℕ) {r n : ℕ} (w : Fin r → Fin n) :
    (belowSubseq k w).length = (Finset.univ.filter fun i : Fin r ↦ (w i).1 < k - 1).card := by
  induction r with
  | zero => simp [belowSubseq_def]
  | succ r ih =>
    rw [belowSubseq_succ, card_succ_preimage]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [ih, Nat.add_comm]

/-- The length of `aboveSubseq k w` equals `# {i | k ≤ (w i).1}`. -/
@[simp, grind =]
theorem length_aboveSubseq (k : ℕ) {r n : ℕ} (w : Fin r → Fin n) :
    (aboveSubseq k w).length = (Finset.univ.filter fun i : Fin r ↦ k ≤ (w i).1).card := by
  induction r with
  | zero => simp [aboveSubseq_def]
  | succ r ih =>
    rw [aboveSubseq_succ, card_succ_preimage]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [ih, Nat.add_comm]

private lemma map_emb_belowSubseq {r n k : ℕ} (hkn : k ≤ n) (w : Fin r → Fin n) :
    (belowSubseq k w).map (fun s : Fin (k - 1) ↦ (⟨s.1, by omega⟩ : Fin n)) =
      (List.ofFn w).filter fun x : Fin n ↦ decide (x.1 < k - 1) := by
  rw [belowSubseq_def]; generalize List.ofFn w = L
  induction L with
  | nil => rfl
  | cons x xs ih => by_cases h : x.1 < k - 1 <;> simp [h, ih]

private lemma map_emb_aboveSubseq {r n k : ℕ} (hkn : k ≤ n) (w : Fin r → Fin n) :
    (aboveSubseq k w).map (fun b : Fin (n - k) ↦ (⟨b.1 + k, by omega⟩ : Fin n)) =
      (List.ofFn w).filter fun x : Fin n ↦ decide (k ≤ x.1) := by
  rw [aboveSubseq_def]; generalize List.ofFn w = L
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : k ≤ x.1
    · simp only [List.filterMap_cons, h, ↓reduceDIte, List.map_cons, decide_true,
        List.filter_cons_of_pos, List.cons.injEq, ih, and_true]
      exact Fin.ext (Nat.sub_add_cancel h)
    · simp [h, ih]

/-- Threshold count preservation for `belowTuple`. -/
theorem card_filter_belowTuple_le {r n d k : ℕ} (w : Fin r → Fin n)
    (hd : (belowSubseq k w).length = d) (s : Fin (k - 1)) :
    (Finset.univ.filter fun t : Fin d ↦ belowTuple k w hd t ≤ s).card =
      (Finset.univ.filter fun i : Fin r ↦ (w i).1 ≤ s.1).card := by
  have hlen₁ := length_filter_ofFn (belowTuple k w hd) (fun y : Fin (k - 1) ↦ decide (y ≤ s))
  have hlen₂ := length_filter_ofFn w (fun x : Fin n ↦ decide (x.1 ≤ s.1))
  simp only [decide_eq_true_eq] at hlen₁ hlen₂
  rw [← hlen₁, ← hlen₂, ofFn_belowTuple, belowSubseq_def]; generalize List.ofFn w = L
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hlt : x.1 < k - 1
    · have heq : (⟨x.1, hlt⟩ : Fin (k - 1)) ≤ s ↔ x.1 ≤ s.1 := Fin.le_def
      by_cases hle : x.1 ≤ s.1 <;> simp [hlt, heq, hle, ih]
    · simp [hlt, show ¬ x.1 ≤ s.1 from fun hle ↦ hlt (lt_of_le_of_lt hle s.2), ih]

/-- Threshold count preservation for `aboveTuple`. -/
theorem card_filter_aboveTuple_le {r n d k : ℕ} (w : Fin r → Fin n)
    (hd : (aboveSubseq k w).length = d) (b : Fin (n - k)) :
    (Finset.univ.filter fun t : Fin d ↦ aboveTuple k w hd t ≤ b).card =
      (Finset.univ.filter fun i : Fin r ↦ k ≤ (w i).1 ∧ (w i).1 ≤ k + b.1).card := by
  have hlen₁ := length_filter_ofFn (aboveTuple k w hd) (fun y : Fin (n - k) ↦ decide (y ≤ b))
  have hlen₂ := length_filter_ofFn w (fun x : Fin n ↦ decide (k ≤ x.1 ∧ x.1 ≤ k + b.1))
  simp only [decide_eq_true_eq] at hlen₁ hlen₂
  rw [← hlen₁, ← hlen₂, ofFn_aboveTuple, aboveSubseq_def]; generalize List.ofFn w = L
  induction L with
  | nil => rfl
  | cons x xs ih =>
    by_cases hge : k ≤ x.1
    · have heq : (⟨x.1 - k, by omega⟩ : Fin (n - k)) ≤ b ↔ x.1 ≤ k + b.1 := by
        rw [Fin.le_def]; dsimp only; omega
      by_cases hle : x.1 ≤ k + b.1 <;> simp [hge, heq, hle, ih]
    · simp [hge, ih]

/-! ### Rectangular `(m, n)`-parking function shuffles (`Sh_m(k - 1, n - k)`) -/

/-- A sequence `w : Fin (m - 1) → Fin n` is an *`(m, n)`-parking function shuffle* at spot `k`
(`1 ≤ k ≤ n`, written `Sh_m(k - 1, n - k)` in the paper's one-indexed convention) if `1 ≤ m`,
`n + 1 ≤ m + k`, and `List.ofFn w` is a word shuffle of some
`α ∈ rectParkingFunctions (m + k - 1 - n) (k - 1)` (embedded into `Fin n` on `{0, …, k - 2}`) and
some `β ∈ parkingFunctions (n - k)` shifted up by `k` (embedded into `Fin n` on
`{k, …, n - 1}`). -/
def IsParkingShuffle (m n k : ℕ) (w : Fin (m - 1) → Fin n) : Prop :=
  1 ≤ m ∧ 1 ≤ k ∧ ∃ hkn : k ≤ n, n + 1 ≤ m + k ∧
    ∃ (α : Fin (m + k - 1 - n) → Fin (k - 1)) (β : Fin (n - k) → Fin (n - k)),
      IsRectParkingFunction α ∧ IsParkingFunction β ∧
      List.ofFn w ∈ List.shuffleWords
        (List.ofFn fun i ↦ (⟨(α i).1, by omega⟩ : Fin n))
        (List.ofFn fun i ↦ (⟨(β i).1 + k, by omega⟩ : Fin n))

/-- Definitional unfolding of `IsParkingShuffle`. -/
theorem isParkingShuffle_def (m n k : ℕ) (w : Fin (m - 1) → Fin n) :
    IsParkingShuffle m n k w = (1 ≤ m ∧ 1 ≤ k ∧ ∃ hkn : k ≤ n, n + 1 ≤ m + k ∧
      ∃ (α : Fin (m + k - 1 - n) → Fin (k - 1)) (β : Fin (n - k) → Fin (n - k)),
        IsRectParkingFunction α ∧ IsParkingFunction β ∧ List.ofFn w ∈ List.shuffleWords
          (List.ofFn fun i ↦ (⟨(α i).1, by omega⟩ : Fin n))
          (List.ofFn fun i ↦ (⟨(β i).1 + k, by omega⟩ : Fin n))) := by rfl

/-- Logical equivalence unfolding `IsParkingShuffle`. -/
theorem isParkingShuffle_iff {m n k : ℕ} {w : Fin (m - 1) → Fin n} :
    IsParkingShuffle m n k w ↔ 1 ≤ m ∧ 1 ≤ k ∧ ∃ hkn : k ≤ n, n + 1 ≤ m + k ∧
      ∃ (α : Fin (m + k - 1 - n) → Fin (k - 1)) (β : Fin (n - k) → Fin (n - k)),
        IsRectParkingFunction α ∧ IsParkingFunction β ∧ List.ofFn w ∈ List.shuffleWords
          (List.ofFn fun i ↦ (⟨(α i).1, by omega⟩ : Fin n))
          (List.ofFn fun i ↦ (⟨(β i).1 + k, by omega⟩ : Fin n)) := by rfl

/-- Uniqueness of the `< k - 1` shuffle factor: `belowSubseq k w = List.ofFn α`. -/
theorem belowSubseq_eq_ofFn_of_mem_shuffleWords {r n k d₁ d₂ : ℕ} (hkn : k ≤ n)
    {w : Fin r → Fin n} {α : Fin d₁ → Fin (k - 1)} {β : Fin d₂ → Fin (n - k)}
    (hshuf : List.ofFn w ∈ List.shuffleWords (List.ofFn fun i ↦ (⟨(α i).1, by omega⟩ : Fin n))
      (List.ofFn fun i ↦ (⟨(β i).1 + k, by omega⟩ : Fin n))) : belowSubseq k w = List.ofFn α := by
  let emb : Fin (k - 1) → Fin n := fun s ↦ ⟨s.1, by omega⟩
  apply (List.map_injective_iff (f := emb)).mpr fun s₁ s₂ h ↦
    Fin.ext (congrArg (Fin.val : Fin n → ℕ) h)
  rw [map_emb_belowSubseq hkn w, List.map_ofFn]
  refine filter_eq_left_of_mem_shuffleWords hshuf (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; simp [emb, (α i).2]
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; simp; omega

/-- Uniqueness of the `≥ k` shuffle factor: `aboveSubseq k w = List.ofFn β`. -/
theorem aboveSubseq_eq_ofFn_of_mem_shuffleWords {r n k d₁ d₂ : ℕ} (hkn : k ≤ n)
    {w : Fin r → Fin n} {α : Fin d₁ → Fin (k - 1)} {β : Fin d₂ → Fin (n - k)}
    (hshuf : List.ofFn w ∈ List.shuffleWords (List.ofFn fun i ↦ (⟨(α i).1, by omega⟩ : Fin n))
      (List.ofFn fun i ↦ (⟨(β i).1 + k, by omega⟩ : Fin n))) : aboveSubseq k w = List.ofFn β := by
  let emb : Fin (n - k) → Fin n := fun b ↦ ⟨b.1 + k, by omega⟩
  apply (List.map_injective_iff (f := emb)).mpr fun b₁ b₂ h ↦
    Fin.ext (Nat.add_right_cancel (congrArg (Fin.val : Fin n → ℕ) h))
  rw [map_emb_aboveSubseq hkn w, List.map_ofFn]
  refine filter_eq_right_of_mem_shuffleWords hshuf (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; have := (α i).2; simp; omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy; simp [emb]

/-- **Disjoint-alphabet subsequence characterization of `IsParkingShuffle`**. -/
theorem isParkingShuffle_iff_subseq {m n k : ℕ} {w : Fin (m - 1) → Fin n} :
    IsParkingShuffle m n k w ↔
      1 ≤ m ∧ 1 ≤ k ∧ k ≤ n ∧ n + 1 ≤ m + k ∧ (∀ i : Fin (m - 1), (w i).1 ≠ k - 1) ∧
        ∃ (h₁ : (belowSubseq k w).length = m + k - 1 - n)
          (h₂ : (aboveSubseq k w).length = n - k),
          IsRectParkingFunction (belowTuple k w h₁) ∧ IsParkingFunction (aboveTuple k w h₂) := by
  constructor
  · rintro ⟨hm, hk1, hkn, hsum, α, β, hα, hβ, hshuf⟩
    have hb_eq := belowSubseq_eq_ofFn_of_mem_shuffleWords hkn hshuf
    have ha_eq := aboveSubseq_eq_ofFn_of_mem_shuffleWords hkn hshuf
    have h₁ : (belowSubseq k w).length = m + k - 1 - n := by simp [hb_eq]
    have h₂ : (aboveSubseq k w).length = n - k := by simp [ha_eq]
    have hbt : belowTuple k w h₁ = α := List.ofFn_injective ((ofFn_belowTuple k w h₁).trans hb_eq)
    have hat : aboveTuple k w h₂ = β := List.ofFn_injective ((ofFn_aboveTuple k w h₂).trans ha_eq)
    refine ⟨hm, hk1, hkn, hsum, fun i ↦ ?_, h₁, h₂, hbt.symm ▸ hα, hat.symm ▸ hβ⟩
    rcases mem_or_mem_of_mem_shuffleWords hshuf (List.mem_ofFn.mpr ⟨i, rfl⟩) with hu | hv
    · obtain ⟨t, ht⟩ := List.mem_ofFn.mp hu
      have hlt := (α t).2; have hv_eq := congrArg Fin.val ht.symm; dsimp only at hv_eq; omega
    · obtain ⟨t, ht⟩ := List.mem_ofFn.mp hv
      have hv_eq := congrArg Fin.val ht.symm; dsimp only at hv_eq; omega
  · rintro ⟨hm, hk1, hkn, hsum, hne, h₁, h₂, hα, hβ⟩
    refine ⟨hm, hk1, hkn, hsum, belowTuple k w h₁, aboveTuple k w h₂, hα, hβ, ?_⟩
    let emb₁ : Fin (k - 1) → Fin n := fun s ↦ ⟨s.1, by omega⟩
    let emb₂ : Fin (n - k) → Fin n := fun b ↦ ⟨b.1 + k, by omega⟩
    have hu : (List.ofFn fun i ↦ emb₁ (belowTuple k w h₁ i)) =
        (List.ofFn w).filter fun x : Fin n ↦ decide (x.1 < k - 1) := by
      change List.ofFn (emb₁ ∘ belowTuple k w h₁) = _
      rw [← List.map_ofFn, ofFn_belowTuple, map_emb_belowSubseq hkn w]
    have hv : (List.ofFn fun i ↦ emb₂ (aboveTuple k w h₂ i)) =
        (List.ofFn w).filter fun x : Fin n ↦ !decide (x.1 < k - 1) := by
      change List.ofFn (emb₂ ∘ aboveTuple k w h₂) = _
      rw [← List.map_ofFn, ofFn_aboveTuple, map_emb_aboveSubseq hkn w]
      refine List.filter_congr fun x hx ↦ ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; have := hne i
      by_cases hlt : (w i).1 < k - 1
      exacts [by simp [hlt, show ¬ k ≤ (w i).1 by omega], by simp [hlt, show k ≤ (w i).1 by omega]]
    exact hu.symm ▸ hv.symm ▸
      mem_shuffleWords_filter (List.ofFn w) (fun x : Fin n ↦ decide (x.1 < k - 1))

/-- Linear-time decidability instance for `IsParkingShuffle` via unique subsequence
extraction. -/
instance instDecidableIsParkingShuffle (m n k : ℕ) (w : Fin (m - 1) → Fin n) :
    Decidable (IsParkingShuffle m n k w) :=
  decidable_of_iff
    (1 ≤ m ∧ 1 ≤ k ∧ k ≤ n ∧ n + 1 ≤ m + k ∧ (∀ i : Fin (m - 1), (w i).1 ≠ k - 1) ∧
      if h₁ : (belowSubseq k w).length = m + k - 1 - n then
        if h₂ : (aboveSubseq k w).length = n - k then
          IsRectParkingFunction (belowTuple k w h₁) ∧ IsParkingFunction (aboveTuple k w h₂)
        else False
      else False)
    (by
      rw [isParkingShuffle_iff_subseq]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      split_ifs with h₁ h₂
      · exact ⟨fun h ↦ ⟨h₁, h₂, h⟩, fun ⟨_, _, h⟩ ↦ h⟩
      · exact ⟨False.elim, fun ⟨_, h₂', _⟩ ↦ h₂ h₂'⟩
      · exact ⟨False.elim, fun ⟨h₁', _⟩ ↦ h₁ h₁'⟩)

/-- The finset `Sh_m(k - 1, n - k)` of all `(m, n)`-parking function shuffles at spot `k`. -/
def parkingShuffles (m n k : ℕ) : Finset (Fin (m - 1) → Fin n) :=
  Finset.univ.filter (IsParkingShuffle m n k)

/-- Definitional unfolding of `parkingShuffles`. -/
theorem parkingShuffles_def (m n k : ℕ) :
    parkingShuffles m n k = Finset.univ.filter (IsParkingShuffle m n k) := by rfl

/-- Membership characterization for `parkingShuffles`. -/
@[simp, grind =]
theorem mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n} :
    w ∈ parkingShuffles m n k ↔ IsParkingShuffle m n k w := by simp [parkingShuffles_def]

/-- Every `(m, n)`-parking function shuffle satisfies `m ≤ n`. -/
theorem le_of_isParkingShuffle {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : IsParkingShuffle m n k w) : m ≤ n := by
  obtain ⟨_, hk1, _, hsum, _, h₁, _, hα, _⟩ := isParkingShuffle_iff_subseq.mp hw
  have hle := le_of_isRectParkingFunction hα; omega

/-- When `n < m`, `parkingShuffles m n k` is empty. -/
theorem parkingShuffles_eq_empty_of_lt {m n k : ℕ} (h : n < m) :
    parkingShuffles m n k = ∅ := by
  ext w; simp only [mem_parkingShuffles, Finset.notMem_empty, iff_false]
  exact fun hw ↦ not_le_of_gt h (le_of_isParkingShuffle hw)

/-- If `w ∈ parkingShuffles m n k`, no entry of `w` has zero-indexed value `k - 1`. -/
theorem val_ne_of_mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) (i : Fin (m - 1)) : (w i).1 ≠ k - 1 :=
  (isParkingShuffle_iff_subseq.mp (mem_parkingShuffles.mp hw)).2.2.2.2.1 i

/-- If `w ∈ parkingShuffles m n k`, `# {i | (w i).1 < k - 1} = m + k - 1 - n`. -/
theorem card_filter_lt_of_mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) :
    (Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 < k - 1).card = m + k - 1 - n := by
  obtain ⟨_, _, _, _, _, h₁, _, _⟩ := isParkingShuffle_iff_subseq.mp (mem_parkingShuffles.mp hw)
  rwa [length_belowSubseq] at h₁

/-- If `w ∈ parkingShuffles m n k`, `# {i | k ≤ (w i).1} = n - k`. -/
theorem card_filter_ge_of_mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) :
    (Finset.univ.filter fun i : Fin (m - 1) ↦ k ≤ (w i).1).card = n - k := by
  obtain ⟨_, _, _, _, _, _, h₂, _⟩ := isParkingShuffle_iff_subseq.mp (mem_parkingShuffles.mp hw)
  rwa [length_aboveSubseq] at h₂

/-- Length of `belowSubseq k w` for `w ∈ parkingShuffles m n k`. -/
theorem length_belowSubseq_of_mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) : (belowSubseq k w).length = m + k - 1 - n :=
  (length_belowSubseq k w).trans (card_filter_lt_of_mem_parkingShuffles hw)

/-- Length of `aboveSubseq k w` for `w ∈ parkingShuffles m n k`. -/
theorem length_aboveSubseq_of_mem_parkingShuffles {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) : (aboveSubseq k w).length = n - k :=
  (length_aboveSubseq k w).trans (card_filter_ge_of_mem_parkingShuffles hw)

/-- For `w ∈ parkingShuffles m n k`, its `< k - 1` subsequence belongs to
`rectParkingFunctions (m + k - 1 - n) (k - 1)`. -/
theorem belowTuple_mem_rectParkingFunctions {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) :
    belowTuple k w (length_belowSubseq_of_mem_parkingShuffles hw) ∈
      rectParkingFunctions (m + k - 1 - n) (k - 1) :=
  mem_rectParkingFunctions.mpr
    (isParkingShuffle_iff_subseq.mp (mem_parkingShuffles.mp hw)).2.2.2.2.2.2.2.1

/-- For `w ∈ parkingShuffles m n k`, its `≥ k` shifted subsequence belongs to
`parkingFunctions (n - k)`. -/
theorem aboveTuple_mem_parkingFunctions {m n k : ℕ} {w : Fin (m - 1) → Fin n}
    (hw : w ∈ parkingShuffles m n k) :
    aboveTuple k w (length_aboveSubseq_of_mem_parkingShuffles hw) ∈ parkingFunctions (n - k) :=
  mem_parkingFunctions.mpr
    (isParkingShuffle_iff_subseq.mp (mem_parkingShuffles.mp hw)).2.2.2.2.2.2.2.2

/-- Finset-level subsequence characterization of membership in `parkingShuffles`. -/
theorem mem_parkingShuffles_iff_subseq {m n k : ℕ} {w : Fin (m - 1) → Fin n} :
    w ∈ parkingShuffles m n k ↔
      1 ≤ m ∧ 1 ≤ k ∧ k ≤ n ∧ n + 1 ≤ m + k ∧ (∀ i : Fin (m - 1), (w i).1 ≠ k - 1) ∧
        (Finset.univ.filter fun i : Fin (m - 1) ↦ (w i).1 < k - 1).card = m + k - 1 - n ∧
        (∃ α ∈ rectParkingFunctions (m + k - 1 - n) (k - 1), belowSubseq k w = List.ofFn α) ∧
        (∃ β ∈ parkingFunctions (n - k), aboveSubseq k w = List.ofFn β) := by
  rw [mem_parkingShuffles, isParkingShuffle_iff_subseq]
  refine ⟨fun ⟨hm, hk1, hkn, hsum, hne, h₁, h₂, hα, hβ⟩ ↦
    ⟨hm, hk1, hkn, hsum, hne, (length_belowSubseq k w).symm.trans h₁,
      ⟨belowTuple k w h₁, mem_rectParkingFunctions.mpr hα, (ofFn_belowTuple k w h₁).symm⟩,
      ⟨aboveTuple k w h₂, mem_parkingFunctions.mpr hβ, (ofFn_aboveTuple k w h₂).symm⟩⟩, ?_⟩
  rintro ⟨hm, hk1, hkn, hsum, hne, _, ⟨α, hα, hb_eq⟩, ⟨β, hβ, ha_eq⟩⟩
  have h₁ : (belowSubseq k w).length = m + k - 1 - n := by simp [hb_eq]
  have h₂ : (aboveSubseq k w).length = n - k := by simp [ha_eq]
  exact ⟨hm, hk1, hkn, hsum, hne, h₁, h₂,
    List.ofFn_injective ((ofFn_belowTuple k w h₁).trans hb_eq) ▸ mem_rectParkingFunctions.mp hα,
    List.ofFn_injective ((ofFn_aboveTuple k w h₂).trans ha_eq) ▸ mem_parkingFunctions.mp hβ⟩

end DisjointShuffle


end Papers.arxiv_2406_12941
