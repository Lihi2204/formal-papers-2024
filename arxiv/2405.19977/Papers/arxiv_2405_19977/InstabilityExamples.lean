module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Submodular.Greedy
public import Papers.arxiv_2405_19977.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instability of Known Algorithms (Appendix A)

This module formalizes Appendix A (`app:instability`, Examples `ex:covering` and `ex:exponential`)
of *Consistent Submodular Maximization* (`arXiv:2405.19977`):

1. **Example `ex:covering`**: A weighted covering instance on the `(i + 1) × (i + 1)` grid with
   rows `R_1, ..., R_i` and columns `C_1, ..., C_i` arriving in alternating order
   `C_1, R_1, C_2, R_2, ..., C_i, R_i`. For every small tie-breaking parameter `δ ∈ (0, 1/2)` and
   every prefix of length `t ≥ 2k`, both the unique optimal solution and the greedy algorithm
   (`Cslib.Algorithms.Lean.Submodular.submodularGreedy`) output the last `k` arrived rows when
   `t = 2ℓ` and the last `k` arrived columns when `t = 2ℓ - 1`, changing all `k` elements on every
   single insertion (`|S_{t+1} \ S_t| = k`).
2. **Example `ex:exponential`**: The exponentially growing additive function `f(S) = ∑_{t ∈ S} 2^t`
   where each new element strictly outweighs all prior elements combined.

## Main definitions

* `Papers.arxiv_2405_19977.coveringExWeight`, `Papers.arxiv_2405_19977.coveringExCover`,
  `Papers.arxiv_2405_19977.coveringExObj`, `Papers.arxiv_2405_19977.coveringExStream`:
  the alternating row/column weighted covering instance (`ex:covering`).
* `Papers.arxiv_2405_19977.coveringExTopRows`, `Papers.arxiv_2405_19977.coveringExTopCols`:
  the last `k` rows and last `k` columns.
* `Papers.arxiv_2405_19977.expExObj`: the exponential modular instance (`ex:exponential`).

## Main results

* `Papers.arxiv_2405_19977.coveringEx_unique_opt_even`,
  `Papers.arxiv_2405_19977.coveringEx_unique_opt_odd`: unique optimality of the last `k` rows
  (even prefixes) and last `k` columns (odd prefixes).
* `Papers.arxiv_2405_19977.coveringEx_greedy_even`,
  `Papers.arxiv_2405_19977.coveringEx_greedy_odd`: exact match with `submodularGreedy`.
* `Papers.arxiv_2405_19977.coveringEx_greedy_full_instability`: `|S_{t+1} \ S_t| = k` at every
  step `2k ≤ t < 2i`.
* `Papers.arxiv_2405_19977.expExObj_range_lt_singleton`: `f({0, ..., t - 1}) < f({t})`.
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Example `ex:covering`: full instability of optimal and greedy solutions -/

/-- Item weights in Example `ex:covering`: `w(0, 0) = 0`, `w(a, 0) = δ(2a + 1)` (`a ≠ 0`),
`w(0, b) = δ(2b)` (`b ≠ 0`), and `w(a, b) = 1` (`a, b ≠ 0`). -/
def coveringExWeight (i : ℕ) (δ : ℝ) (p : Fin (i + 1) × Fin (i + 1)) : ℝ :=
  if p.1.val = 0 ∧ p.2.val = 0 then 0
  else if p.2.val = 0 then δ * (2 * (p.1.val : ℝ) + 1)
  else if p.1.val = 0 then δ * (2 * (p.2.val : ℝ))
  else 1

/-- Coverage map for rows (`Sum.inr a`, representing `R_{a+1}`) and columns (`Sum.inl b`,
representing `C_{b+1}`). -/
def coveringExCover (i : ℕ) : Fin i ⊕ Fin i → Finset (Fin (i + 1) × Fin (i + 1))
  | Sum.inl b => Finset.univ.image (fun a : Fin (i + 1) ↦ (a, b.succ))
  | Sum.inr a => Finset.univ.image (fun b : Fin (i + 1) ↦ (a.succ, b))

/-- Weighted covering objective `f` for Example `ex:covering`. -/
def coveringExObj (i : ℕ) (δ : ℝ) : Finset (Fin i ⊕ Fin i) → ℝ :=
  weightedCoverage (coveringExCover i) (coveringExWeight i δ)

/-- Alternating stream `C_1, R_1, C_2, R_2, ..., C_i, R_i` of Example `ex:covering`. -/
def coveringExStream (i : ℕ) : List (Fin i ⊕ Fin i) :=
  (List.finRange i).flatMap (fun j ↦ [Sum.inl j, Sum.inr j])

/-- The last `k` rows `{R_{ℓ-k+1}, ..., R_ℓ}` (0-indexed `{ℓ - k, ..., ℓ - 1}`). -/
def coveringExTopRows (i k ℓ : ℕ) : Finset (Fin i ⊕ Fin i) :=
  (Finset.univ.filter (fun a : Fin i ↦ ℓ - k ≤ a.val ∧ a.val < ℓ)).image Sum.inr

/-- The last `k` columns `{C_{ℓ-k+1}, ..., C_ℓ}` (0-indexed `{ℓ - k, ..., ℓ - 1}`). -/
def coveringExTopCols (i k ℓ : ℕ) : Finset (Fin i ⊕ Fin i) :=
  (Finset.univ.filter (fun b : Fin i ↦ ℓ - k ≤ b.val ∧ b.val < ℓ)).image Sum.inl

section CoveringExProofs

private theorem coveringExWeight_nonneg {i : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (p : Fin (i + 1) × Fin (i + 1)) : 0 ≤ coveringExWeight i δ p := by
  unfold coveringExWeight
  split_ifs <;> positivity

/-- `coveringExObj` is normalized (`f ∅ = 0`). -/
@[simp] theorem coveringExObj_empty (i : ℕ) (δ : ℝ) : coveringExObj i δ ∅ = 0 :=
  weightedCoverage_empty (coveringExCover i) (coveringExWeight i δ)

/-- `coveringExObj` is monotone for `δ ≥ 0`. -/
theorem monotone_coveringExObj {i : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Monotone (coveringExObj i δ) :=
  monotone_weightedCoverage (coveringExCover i) (coveringExWeight_nonneg hδ)

/-- `coveringExObj` is submodular for `δ ≥ 0`. -/
theorem isSubmodular_coveringExObj {i : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    IsSubmodular (coveringExObj i δ) :=
  isSubmodular_weightedCoverage (coveringExCover i) (coveringExWeight_nonneg hδ)

private def rowsOf {i : ℕ} (S : Finset (Fin i ⊕ Fin i)) : Finset (Fin i) :=
  Finset.univ.filter (fun a ↦ Sum.inr a ∈ S)

private def colsOf {i : ℕ} (S : Finset (Fin i ⊕ Fin i)) : Finset (Fin i) :=
  Finset.univ.filter (fun b ↦ Sum.inl b ∈ S)

private theorem card_eq_rows_add_cols {i : ℕ} (S : Finset (Fin i ⊕ Fin i)) :
    S.card = (rowsOf S).card + (colsOf S).card := by
  have hpart : S = (rowsOf S).image Sum.inr ∪ (colsOf S).image Sum.inl := by
    ext x
    cases x with
    | inl b => simp [rowsOf, colsOf]
    | inr a => simp [rowsOf, colsOf]
  have hdisj : Disjoint ((rowsOf S).image Sum.inr) ((colsOf S).image Sum.inl) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  conv_lhs => rw [hpart]
  rw [Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inr_injective,
    Finset.card_image_of_injective _ Sum.inl_injective]

private theorem coveringExObj_eq {i : ℕ} (δ : ℝ) (S : Finset (Fin i ⊕ Fin i)) :
    coveringExObj i δ S =
      (((rowsOf S).card * i + (colsOf S).card * i - (rowsOf S).card * (colsOf S).card : ℕ) : ℝ) +
        (∑ a ∈ rowsOf S, δ * (2 * ((a.val : ℝ) + 1) + 1)) +
        (∑ b ∈ colsOf S, δ * (2 * ((b.val : ℝ) + 1))) := by
  let R := rowsOf S
  let C := colsOf S
  let rowEdge : Finset (Fin (i + 1) × Fin (i + 1)) := R.image (fun a ↦ (a.succ, 0))
  let colEdge : Finset (Fin (i + 1) × Fin (i + 1)) := C.image (fun b ↦ (0, b.succ))
  let interior : Finset (Fin (i + 1) × Fin (i + 1)) :=
    (Finset.univ.filter (fun p : Fin i × Fin i ↦ p.1 ∈ R ∨ p.2 ∈ C)).image
      (fun p ↦ (p.1.succ, p.2.succ))
  have hbi : S.biUnion (coveringExCover i) = rowEdge ∪ colEdge ∪ interior := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_union, rowEdge, colEdge, interior, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, R, C, rowsOf, colsOf]
    constructor
    · rintro ⟨s, hs, huv⟩
      cases s with
      | inl b =>
        simp only [coveringExCover, Finset.mem_image, Finset.mem_univ, true_and] at huv
        obtain ⟨a', hEq⟩ := huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        cases a' using Fin.cases with
        | zero => exact Or.inl (Or.inr ⟨b, hs, rfl⟩)
        | succ a => exact Or.inr ⟨(a, b), Or.inr hs, rfl⟩
      | inr a =>
        simp only [coveringExCover, Finset.mem_image, Finset.mem_univ, true_and] at huv
        obtain ⟨b', hEq⟩ := huv
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        cases b' using Fin.cases with
        | zero => exact Or.inl (Or.inl ⟨a, hs, rfl⟩)
        | succ b => exact Or.inr ⟨(a, b), Or.inl hs, rfl⟩
    · rintro ((⟨a, ha, hEq⟩ | ⟨b, hb, hEq⟩) | ⟨⟨a, b⟩, ha | hb, hEq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨Sum.inr a, ha, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨Sum.inl b, hb, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨Sum.inr a, ha, Finset.mem_image.mpr ⟨b.succ, Finset.mem_univ _, rfl⟩⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨Sum.inl b, hb, Finset.mem_image.mpr ⟨a.succ, Finset.mem_univ _, rfl⟩⟩
  have hdisj1 : Disjoint rowEdge colEdge := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hp2
    exact Fin.succ_ne_zero a (Prod.mk.inj hEq).1.symm
  have hdisj2 : Disjoint (rowEdge ∪ colEdge) interior := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨⟨a', b'⟩, _, rfl⟩ := Finset.mem_image.mp hp2
    rcases Finset.mem_union.mp hp1 with hp | hp
    · obtain ⟨a, _, hEq⟩ := Finset.mem_image.mp hp
      exact Fin.succ_ne_zero b' (Prod.mk.inj hEq).2.symm
    · obtain ⟨b, _, hEq⟩ := Finset.mem_image.mp hp
      exact Fin.succ_ne_zero a' (Prod.mk.inj hEq).1.symm
  have hsum_row : ∑ p ∈ rowEdge, coveringExWeight i δ p =
      ∑ a ∈ R, δ * (2 * ((a.val : ℝ) + 1) + 1) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [coveringExWeight]
    · intro a _ b _ hab
      exact Fin.succ_injective _ (Prod.mk.inj hab).1
  have hsum_col : ∑ p ∈ colEdge, coveringExWeight i δ p =
      ∑ b ∈ C, δ * (2 * ((b.val : ℝ) + 1)) := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp [coveringExWeight]
    · intro a _ b _ hab
      exact Fin.succ_injective _ (Prod.mk.inj hab).2
  have hsum_int : ∑ p ∈ interior, coveringExWeight i δ p =
      ((R.card * i + C.card * i - R.card * C.card : ℕ) : ℝ) := by
    rw [Finset.sum_image]
    · have h1 : ∀ p ∈ Finset.univ.filter (fun p : Fin i × Fin i ↦ p.1 ∈ R ∨ p.2 ∈ C),
          coveringExWeight i δ (p.1.succ, p.2.succ) = 1 := by
        intro p _
        simp [coveringExWeight]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter (fun p : Fin i × Fin i ↦ p.1 ∈ R ∨ p.2 ∈ C)).card =
          R.card * i + C.card * i - R.card * C.card := by
        set P := Finset.univ.filter (fun p : Fin i × Fin i ↦ p.1 ∈ R ∨ p.2 ∈ C)
        set Q := (Finset.univ \ R) ×ˢ (Finset.univ \ C)
        have hdisjPQ : Disjoint P Q := by
          rw [Finset.disjoint_left]
          intro ⟨a, b⟩ hP hQ
          simp only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_sdiff] at hP hQ
          tauto
        have hunionPQ : P ∪ Q = (Finset.univ : Finset (Fin i × Fin i)) := by
          ext ⟨a, b⟩
          simp only [P, Q, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_product, Finset.mem_sdiff, iff_true]
          tauto
        have hadd : P.card + Q.card = (Finset.univ : Finset (Fin i × Fin i)).card := by
          rw [← Finset.card_union_of_disjoint hdisjPQ, hunionPQ]
        rw [show Q.card = (Finset.univ \ R).card * (Finset.univ \ C).card from
            Finset.card_product _ _, Finset.card_sdiff, Finset.card_sdiff, Finset.inter_univ,
          Finset.inter_univ] at hadd
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hadd
        have hRle : R.card ≤ i := by
          simpa [Fintype.card_fin] using Finset.card_le_univ R
        have hCle : C.card ≤ i := by
          simpa [Fintype.card_fin] using Finset.card_le_univ C
        zify [hRle, hCle, show R.card * C.card ≤ R.card * i + C.card * i by nlinarith] at hadd ⊢
        linarith
      rw [hcard]
    · intro a _ b _ hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      exact Prod.ext (Fin.succ_injective _ h1) (Fin.succ_injective _ h2)
  simp only [coveringExObj, weightedCoverage, hbi, Finset.sum_union hdisj2,
    Finset.sum_union hdisj1, hsum_row, hsum_col, hsum_int]
  ring

private theorem marginalGain_coveringEx_row {i : ℕ} (δ : ℝ) (S : Finset (Fin i ⊕ Fin i))
    {a : Fin i} (ha : Sum.inr a ∉ S) :
    marginalGain (coveringExObj i δ) S (Sum.inr a) =
      ((i - (colsOf S).card : ℕ) : ℝ) + δ * (2 * ((a.val : ℝ) + 1) + 1) := by
  have hrows : rowsOf (insert (Sum.inr a) S) = insert a (rowsOf S) := by
    ext x; simp [rowsOf]
  have hcols : colsOf (insert (Sum.inr a) S) = colsOf S := by
    ext x; simp [colsOf]
  have ha_not : a ∉ rowsOf S := by simp [rowsOf, ha]
  have hCle : (colsOf S).card ≤ i := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (colsOf S)
  unfold marginalGain
  rw [coveringExObj_eq, coveringExObj_eq, hrows, hcols, Finset.card_insert_of_notMem ha_not,
    Finset.sum_insert ha_not]
  have hnat : ((rowsOf S).card + 1) * i + (colsOf S).card * i -
      ((rowsOf S).card + 1) * (colsOf S).card =
      ((rowsOf S).card * i + (colsOf S).card * i - (rowsOf S).card * (colsOf S).card) +
        (i - (colsOf S).card) := by
    zify [hCle, show (rowsOf S).card * (colsOf S).card ≤ (rowsOf S).card * i + (colsOf S).card * i
      by nlinarith, show ((rowsOf S).card + 1) * (colsOf S).card ≤
        ((rowsOf S).card + 1) * i + (colsOf S).card * i by nlinarith]
    ring
  rw [hnat, Nat.cast_add]
  ring

private theorem marginalGain_coveringEx_col {i : ℕ} (δ : ℝ) (S : Finset (Fin i ⊕ Fin i))
    {b : Fin i} (hb : Sum.inl b ∉ S) :
    marginalGain (coveringExObj i δ) S (Sum.inl b) =
      ((i - (rowsOf S).card : ℕ) : ℝ) + δ * (2 * ((b.val : ℝ) + 1)) := by
  have hrows : rowsOf (insert (Sum.inl b) S) = rowsOf S := by
    ext x; simp [rowsOf]
  have hcols : colsOf (insert (Sum.inl b) S) = insert b (colsOf S) := by
    ext x; simp [colsOf]
  have hb_not : b ∉ colsOf S := by simp [colsOf, hb]
  have hRle : (rowsOf S).card ≤ i := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (rowsOf S)
  unfold marginalGain
  rw [coveringExObj_eq, coveringExObj_eq, hrows, hcols, Finset.card_insert_of_notMem hb_not,
    Finset.sum_insert hb_not]
  have hnat : (rowsOf S).card * i + ((colsOf S).card + 1) * i -
      (rowsOf S).card * ((colsOf S).card + 1) =
      ((rowsOf S).card * i + (colsOf S).card * i - (rowsOf S).card * (colsOf S).card) +
        (i - (rowsOf S).card) := by
    zify [hRle, show (rowsOf S).card * (colsOf S).card ≤ (rowsOf S).card * i + (colsOf S).card * i
      by nlinarith, show (rowsOf S).card * ((colsOf S).card + 1) ≤
        (rowsOf S).card * i + ((colsOf S).card + 1) * i by nlinarith]
    ring
  rw [hnat, Nat.cast_add]
  ring

private theorem card_interval_fin {i : ℕ} {a b : ℕ} (hab : a ≤ b) (hbi : b ≤ i) :
    (Finset.univ.filter (fun x : Fin i ↦ a ≤ x.val ∧ x.val < b)).card = b - a := by
  have hbij : (Finset.univ.filter (fun x : Fin i ↦ a ≤ x.val ∧ x.val < b)) =
      (Finset.range (b - a)).attach.image
        (fun y ↦ ⟨a + y.1, by have := Finset.mem_range.mp y.2; omega⟩) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach]
    constructor
    · intro ⟨h1, h2⟩
      exact ⟨⟨x.val - a, Finset.mem_range.mpr (by omega)⟩, by apply Fin.ext; dsimp; omega⟩
    · rintro ⟨⟨v, hv⟩, rfl⟩
      have := Finset.mem_range.mp hv
      dsimp only
      exact ⟨by omega, by omega⟩
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    have : a + x.1 = a + y.1 := congrArg Fin.val hxy
    exact Subtype.ext (by omega)

private theorem sum_val_le_top_interval {i m ℓ : ℕ} (hmℓ : m ≤ ℓ) (hℓi : ℓ ≤ i)
    {T : Finset (Fin i)} (hcard : T.card = m) (hbound : ∀ x ∈ T, x.val < ℓ) :
    let top := Finset.univ.filter (fun x : Fin i ↦ ℓ - m ≤ x.val ∧ x.val < ℓ)
    ∑ x ∈ T, (x.val : ℝ) ≤ ∑ x ∈ top, (x.val : ℝ) ∧
      (T ≠ top → ∑ x ∈ T, (x.val : ℝ) < ∑ x ∈ top, (x.val : ℝ)) := by
  intro top
  have htop_card : top.card = m := by
    have h := card_interval_fin (i := i) (a := ℓ - m) (b := ℓ) (Nat.sub_le _ _) hℓi
    rwa [Nat.sub_sub_self hmℓ] at h
  have hT_split : ∑ x ∈ T, (x.val : ℝ) =
      ∑ x ∈ T ∩ top, (x.val : ℝ) + ∑ x ∈ T \ top, (x.val : ℝ) := by
    have hd : Disjoint (T ∩ top) (T \ top) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
    have hu : (T ∩ top) ∪ (T \ top) = T := by
      ext x; simp
    rw [← Finset.sum_union hd, hu]
  have htop_split : ∑ x ∈ top, (x.val : ℝ) =
      ∑ x ∈ T ∩ top, (x.val : ℝ) + ∑ x ∈ top \ T, (x.val : ℝ) := by
    have hd : Disjoint (T ∩ top) (top \ T) :=
      Finset.disjoint_left.mpr fun x h1 h2 ↦ (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
    have hu : (T ∩ top) ∪ (top \ T) = top := by
      ext x; simp; tauto
    rw [← Finset.sum_union hd, hu]
  have hcard_diff : (T \ top).card = (top \ T).card := by
    have h1 : (T ∩ top).card + (T \ top).card = T.card := Finset.card_inter_add_card_sdiff T top
    have h2 : (top ∩ T).card + (top \ T).card = top.card := Finset.card_inter_add_card_sdiff top T
    rw [Finset.inter_comm] at h2
    omega
  have hlt_elem : ∀ x ∈ T \ top, (x.val : ℝ) < ((ℓ - m : ℕ) : ℝ) := by
    intro x hx
    obtain ⟨hxT, hxnot⟩ := Finset.mem_sdiff.mp hx
    have hxl : x.val < ℓ := hbound x hxT
    have hnot : ¬ (ℓ - m ≤ x.val ∧ x.val < ℓ) := by
      simpa only [top, Finset.mem_filter, Finset.mem_univ, true_and] using hxnot
    exact_mod_cast (show x.val < ℓ - m by omega)
  have hge_elem : ∀ y ∈ top \ T, ((ℓ - m : ℕ) : ℝ) ≤ (y.val : ℝ) := by
    intro y hy
    have hytop := (Finset.mem_sdiff.mp hy).1
    have h1 : ℓ - m ≤ y.val := (Finset.mem_filter.mp hytop).2.1
    exact_mod_cast h1
  have hle_diff : ∑ x ∈ T \ top, (x.val : ℝ) ≤ ∑ y ∈ top \ T, (y.val : ℝ) := by
    calc
      ∑ x ∈ T \ top, (x.val : ℝ)
          ≤ ∑ _x ∈ T \ top, ((ℓ - m : ℕ) : ℝ) := Finset.sum_le_sum fun x hx ↦ (hlt_elem x hx).le
      _ = ∑ _y ∈ top \ T, ((ℓ - m : ℕ) : ℝ) := by simp [hcard_diff]
      _ ≤ ∑ y ∈ top \ T, (y.val : ℝ) := Finset.sum_le_sum hge_elem
  refine ⟨by linarith, fun hne ↦ ?_⟩
  have hnonempty : (T \ top).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
    exact hne (Finset.eq_of_subset_of_card_le hempty (by omega))
  have hlt_diff : ∑ x ∈ T \ top, (x.val : ℝ) < ∑ y ∈ top \ T, (y.val : ℝ) := by
    calc
      ∑ x ∈ T \ top, (x.val : ℝ)
          < ∑ _x ∈ T \ top, ((ℓ - m : ℕ) : ℝ) := Finset.sum_lt_sum_of_nonempty hnonempty hlt_elem
      _ = ∑ _y ∈ top \ T, ((ℓ - m : ℕ) : ℝ) := by simp [hcard_diff]
      _ ≤ ∑ y ∈ top \ T, (y.val : ℝ) := Finset.sum_le_sum hge_elem
  linarith

private theorem sum_interval_shift {i a b d : ℕ} (hab : a ≤ b) (hbd : b + d ≤ i) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin i ↦ a + d ≤ x.val ∧ x.val < b + d), (x.val : ℝ) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin i ↦ a ≤ x.val ∧ x.val < b), (x.val : ℝ)) +
        ((b - a : ℕ) : ℝ) * (d : ℝ) := by
  let S₁ := Finset.univ.filter (fun x : Fin i ↦ a ≤ x.val ∧ x.val < b)
  let S₂ := Finset.univ.filter (fun x : Fin i ↦ a + d ≤ x.val ∧ x.val < b + d)
  have hS₂ : S₂ = S₁.attach.image
      (fun x ↦ ⟨x.1.val + d, by have := (Finset.mem_filter.mp x.2).2.2; omega⟩) := by
    ext y
    simp only [S₂, S₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨⟨⟨y.val - d, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩⟩,
        by apply Fin.ext; dsimp; omega⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩
      have hx' := (Finset.mem_filter.mp hx).2
      dsimp only
      exact ⟨by omega, by omega⟩
  change ∑ x ∈ S₂, (x.val : ℝ) = (∑ x ∈ S₁, (x.val : ℝ)) + ((b - a : ℕ) : ℝ) * (d : ℝ)
  rw [hS₂, Finset.sum_image]
  · simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const, Finset.card_attach,
      nsmul_eq_mul]
    have hattach : ∑ x ∈ S₁.attach, (x.1.val : ℝ) = ∑ x ∈ S₁, (x.val : ℝ) :=
      Finset.sum_attach S₁ (fun x ↦ (x.val : ℝ))
    rw [hattach, card_interval_fin hab (by omega)]
  · intro x _ y _ hxy
    have : x.1.val + d = y.1.val + d := congrArg Fin.val hxy
    exact Subtype.ext (Fin.ext (by omega))

private theorem mem_coveringExStream_take_even {i ℓ : ℕ} (hℓi : ℓ ≤ i) (x : Fin i ⊕ Fin i) :
    x ∈ (coveringExStream i).take (2 * ℓ) ↔
      match x with
      | Sum.inl b => b.val < ℓ
      | Sum.inr a => a.val < ℓ := by
  have htake : (coveringExStream i).take (2 * ℓ) =
      ((List.finRange i).take ℓ).flatMap (fun j ↦ [Sum.inl j, Sum.inr j]) := by
    have hgen : ∀ (L : List (Fin i)) (m : ℕ),
        (L.flatMap (fun j ↦ [Sum.inl j, Sum.inr j])).take (2 * m) =
          (L.take m).flatMap (fun j ↦ [Sum.inl j, Sum.inr j]) := by
      intro L
      induction L with
      | nil => intro m; simp
      | cons hd tl ih =>
        intro m
        cases m with
        | zero => simp
        | succ m =>
          have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
          simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.take_succ_cons, h2]
          congr 2
          exact ih m
    exact hgen (List.finRange i) ℓ
  rw [htake, List.mem_flatMap]
  cases x with
  | inl b =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, Sum.inl.injEq, reduceCtorEq, or_false]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_iff_getElem] at hj
      obtain ⟨idx, hidx, rfl⟩ := hj
      have hlen : ((List.finRange i).take ℓ).length = ℓ := by simp [hℓi]
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      omega
    · intro hb
      refine ⟨b, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨b.val, by simp [hℓi, hb], by simp⟩
  | inr a =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, Sum.inr.injEq, false_or]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [List.mem_iff_getElem] at hj
      obtain ⟨idx, hidx, rfl⟩ := hj
      have hlen : ((List.finRange i).take ℓ).length = ℓ := by simp [hℓi]
      simp only [List.getElem_take, List.getElem_finRange, Fin.val_cast]
      omega
    · intro ha
      refine ⟨a, ?_, rfl⟩
      rw [List.mem_iff_getElem]
      exact ⟨a.val, by simp [hℓi, ha], by simp⟩

private theorem mem_coveringExStream_take_odd {i ℓ : ℕ} (hℓ1 : 1 ≤ ℓ) (hℓi : ℓ ≤ i)
    (x : Fin i ⊕ Fin i) :
    x ∈ (coveringExStream i).take (2 * ℓ - 1) ↔
      match x with
      | Sum.inl b => b.val < ℓ
      | Sum.inr a => a.val < ℓ - 1 := by
  have h2m : 2 * ℓ - 1 = 2 * (ℓ - 1) + 1 := by omega
  have hlt_len : 2 * (ℓ - 1) < (coveringExStream i).length := by
    have hlen : (coveringExStream i).length = 2 * i := by
      have hgen : ∀ L : List (Fin i),
          (L.flatMap (fun j ↦ [Sum.inl j, Sum.inr j])).length = 2 * L.length := by
        intro L; induction L with | nil => simp | cons _ tl ih => simp [ih]; omega
      simpa [coveringExStream] using hgen (List.finRange i)
    omega
  have hget : (coveringExStream i)[2 * (ℓ - 1)]'hlt_len = Sum.inl ⟨ℓ - 1, by omega⟩ := by
    have hgen : ∀ (L : List (Fin i)) (m : ℕ) (hm : m < L.length),
        (L.flatMap (fun j ↦ [Sum.inl j, Sum.inr j]))[2 * m]'(by
          have hl : (L.flatMap (fun j ↦ [Sum.inl j, Sum.inr j])).length = 2 * L.length := by
            clear hm; induction L with | nil => simp | cons _ tl ih => simp [ih]; omega
          omega) = Sum.inl (L[m]'hm) := by
      intro L
      induction L with
      | nil => intro m hm; simp at hm
      | cons hd tl ih =>
        intro m hm
        cases m with
        | zero => rfl
        | succ m =>
          have h2 : 2 * (m + 1) = (2 * m) + 2 := by omega
          simpa only [List.flatMap_cons, List.cons_append, List.nil_append, h2,
            List.getElem_cons_succ] using ih m (by simpa using hm)
    have h1 := hgen (List.finRange i) (ℓ - 1) (by simp; omega)
    simpa [coveringExStream, List.getElem_finRange] using h1
  rw [h2m, List.take_add_one, List.getElem?_eq_getElem hlt_len, Option.toList_some, hget,
    List.mem_append, List.mem_singleton, mem_coveringExStream_take_even (by omega)]
  cases x with
  | inl b =>
    simp only [Sum.inl.injEq]
    constructor
    · rintro (hb | rfl)
      · omega
      · dsimp only; omega
    · intro hb
      by_cases hEq : b.val = ℓ - 1
      · exact Or.inr (Fin.ext hEq)
      · exact Or.inl (by omega)
  | inr a =>
    simp

/-- **Appendix A (`ex:covering`), even prefix unique optimality**: At step `2ℓ` (`k ≤ ℓ ≤ i`),
with `0 < δ < 1/2`, the last `k` rows `coveringExTopRows i k ℓ` strictly uniquely maximize
`coveringExObj i δ` among all subsets of `V_{2ℓ}` of size at most `k`. -/
theorem coveringEx_unique_opt_even {i k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hℓi : ℓ ≤ i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    {S : Finset (Fin i ⊕ Fin i)} (hS_sub : S ⊆ ((coveringExStream i).take (2 * ℓ)).toFinset)
    (hS_card : S.card ≤ k) (hS_ne : S ≠ coveringExTopRows i k ℓ) :
    coveringExObj i δ S < coveringExObj i δ (coveringExTopRows i k ℓ) := by
  let topR := Finset.univ.filter (fun a : Fin i ↦ ℓ - k ≤ a.val ∧ a.val < ℓ)
  have htopR_card : topR.card = k := by
    have h := card_interval_fin (i := i) (a := ℓ - k) (b := ℓ) (Nat.sub_le _ _) hℓi
    rwa [Nat.sub_sub_self hkℓ] at h
  have hrows_top : rowsOf (coveringExTopRows i k ℓ) = topR := by
    ext a; simp [rowsOf, coveringExTopRows, topR]
  have hcols_top : colsOf (coveringExTopRows i k ℓ) = ∅ := by
    ext b; simp [colsOf, coveringExTopRows]
  have hR_bound : ∀ a ∈ rowsOf S, a.val < ℓ := by
    intro a ha
    have := List.mem_toFinset.mp (hS_sub (Finset.mem_filter.mp ha).2)
    exact (mem_coveringExStream_take_even hℓi (Sum.inr a)).mp this
  have hC_bound : ∀ b ∈ colsOf S, b.val < ℓ := by
    intro b hb
    have := List.mem_toFinset.mp (hS_sub (Finset.mem_filter.mp hb).2)
    exact (mem_coveringExStream_take_even hℓi (Sum.inl b)).mp this
  set r := (rowsOf S).card
  set c := (colsOf S).card
  have hrc_le : r + c ≤ k := by rw [← card_eq_rows_add_cols S]; exact hS_card
  have hobj_S := coveringExObj_eq δ S
  have hobj_top : coveringExObj i δ (coveringExTopRows i k ℓ) =
      ((k * i : ℕ) : ℝ) + ∑ a ∈ topR, δ * (2 * ((a.val : ℝ) + 1) + 1) := by
    rw [coveringExObj_eq, hrows_top, hcols_top, htopR_card]
    simp
  -- If `r + c < k`, add extra rows up to size `k` (or compare directly).
  -- In fact, compare unit weight + tie-break directly using `r + c ≤ k`!
  have hsum_R := sum_val_le_top_interval (i := i) (m := r) (ℓ := ℓ) (by omega) hℓi rfl hR_bound
  have hsum_C := sum_val_le_top_interval (i := i) (m := c) (ℓ := ℓ) (by omega) hℓi rfl hC_bound
  set top_r := Finset.univ.filter (fun a : Fin i ↦ ℓ - r ≤ a.val ∧ a.val < ℓ)
  set top_c := Finset.univ.filter (fun b : Fin i ↦ ℓ - c ≤ b.val ∧ b.val < ℓ)
  have hR_tb : ∑ a ∈ rowsOf S, δ * (2 * ((a.val : ℝ) + 1) + 1) =
      2 * δ * (∑ a ∈ rowsOf S, (a.val : ℝ)) + 3 * δ * (r : ℝ) := by
    have hcongr : ∀ a ∈ rowsOf S, δ * (2 * ((a.val : ℝ) + 1) + 1) =
        2 * δ * (a.val : ℝ) + 3 * δ := fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hC_tb : ∑ b ∈ colsOf S, δ * (2 * ((b.val : ℝ) + 1)) =
      2 * δ * (∑ b ∈ colsOf S, (b.val : ℝ)) + 2 * δ * (c : ℝ) := by
    have hcongr : ∀ b ∈ colsOf S, δ * (2 * ((b.val : ℝ) + 1)) =
        2 * δ * (b.val : ℝ) + 2 * δ := fun b _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have htop_tb : ∑ a ∈ topR, δ * (2 * ((a.val : ℝ) + 1) + 1) =
      2 * δ * (∑ a ∈ topR, (a.val : ℝ)) + 3 * δ * (k : ℝ) := by
    have hcongr : ∀ a ∈ topR, δ * (2 * ((a.val : ℝ) + 1) + 1) =
        2 * δ * (a.val : ℝ) + 3 * δ := fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      htopR_card, nsmul_eq_mul]
    ring
  -- Split `topR = top_r ∪ mid_c ∪ low_rest`.
  let mid_c := Finset.univ.filter (fun a : Fin i ↦ ℓ - (r + c) ≤ a.val ∧ a.val < ℓ - r)
  let low_rest := Finset.univ.filter (fun a : Fin i ↦ ℓ - k ≤ a.val ∧ a.val < ℓ - (r + c))
  have htopR_split : ∑ a ∈ topR, (a.val : ℝ) =
      (∑ a ∈ top_r, (a.val : ℝ)) + (∑ a ∈ mid_c, (a.val : ℝ)) + (∑ a ∈ low_rest, (a.val : ℝ)) := by
    have h1 : topR = top_r ∪ mid_c ∪ low_rest := by
      ext a
      simp only [topR, top_r, mid_c, low_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    have hd1 : Disjoint top_r mid_c := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [top_r, mid_c, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint (top_r ∪ mid_c) low_rest := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [top_r, mid_c, low_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2; omega
    rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
  have hshift_c : ∑ b ∈ top_c, (b.val : ℝ) =
      (∑ a ∈ mid_c, (a.val : ℝ)) + (c : ℝ) * (r : ℝ) := by
    have h := sum_interval_shift (i := i) (a := ℓ - (r + c)) (b := ℓ - r) (d := r)
      (by omega) (by omega)
    have ha_eq : ℓ - (r + c) + r = ℓ - c := by omega
    have hb_eq : ℓ - r + r = ℓ := by omega
    have hsub_eq : ℓ - r - (ℓ - (r + c)) = c := by omega
    simpa only [ha_eq, hb_eq, hsub_eq] using h
  have hlow_nonneg : 0 ≤ ∑ a ∈ low_rest, (a.val : ℝ) :=
    Finset.sum_nonneg fun a _ ↦ Nat.cast_nonneg _
  have hrc_unit : ((r * i + c * i - r * c : ℕ) : ℝ) =
      ((r + c : ℕ) : ℝ) * (i : ℝ) - (r : ℝ) * (c : ℝ) := by
    have hle : r * c ≤ r * i + c * i := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hcast_ki : ((k * i : ℕ) : ℝ) = (k : ℝ) * (i : ℝ) := Nat.cast_mul k i
  have hcast_rc : ((r + c : ℕ) : ℝ) = (r : ℝ) + (c : ℝ) := Nat.cast_add r c
  have h2δR : 2 * δ * ∑ a ∈ rowsOf S, (a.val : ℝ) ≤ 2 * δ * ∑ a ∈ top_r, (a.val : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_R.1 (by linarith)
  have h2δC : 2 * δ * ∑ b ∈ colsOf S, (b.val : ℝ) ≤ 2 * δ * ∑ b ∈ top_c, (b.val : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_C.1 (by linarith)
  have h2δ_low : 0 ≤ 2 * δ * ∑ a ∈ low_rest, (a.val : ℝ) :=
    mul_nonneg (by linarith) hlow_nonneg
  have hrc_nonneg : 0 ≤ (r : ℝ) * (c : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2δ_rc : 2 * δ * ((c : ℝ) * (r : ℝ)) ≤ (r : ℝ) * (c : ℝ) := by nlinarith
  rw [hobj_S, hobj_top, hR_tb, hC_tb, htop_tb, hrc_unit, hcast_ki, hcast_rc, htopR_split]
  by_cases hrc_eq : r + c = k
  · have hrc_real : (r : ℝ) + (c : ℝ) = (k : ℝ) := by exact_mod_cast hrc_eq
    by_cases hc0 : c = 0
    · have hrk : r = k := by omega
      have hC_empty : colsOf S = ∅ := Finset.card_eq_zero.mp hc0
      have hR_ne : rowsOf S ≠ topR := by
        intro hEq
        apply hS_ne
        ext x
        cases x with
        | inl b =>
          have hb : b ∉ colsOf S := by rw [hC_empty]; simp
          simp only [colsOf, Finset.mem_filter, Finset.mem_univ, true_and] at hb
          simp [coveringExTopRows, hb]
        | inr a =>
          have : a ∈ rowsOf S ↔ a ∈ topR := by rw [hEq]
          simpa [rowsOf, coveringExTopRows, topR] using this
      have htop_eq : top_r = topR := by simp only [top_r, topR, hrk]
      have hlt : ∑ x ∈ rowsOf S, (x.val : ℝ) < ∑ x ∈ top_r, (x.val : ℝ) :=
        hsum_R.2 (by rw [htop_eq]; exact hR_ne)
      have h2δ_lt : 2 * δ * ∑ x ∈ rowsOf S, (x.val : ℝ) < 2 * δ * ∑ x ∈ top_r, (x.val : ℝ) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hmid_zero : ∑ a ∈ mid_c, (a.val : ℝ) = 0 := by
        have hm0 : mid_c = ∅ := by
          ext a; simp only [mid_c, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; omega
        rw [hm0, Finset.sum_empty]
      have hc_real : (c : ℝ) = 0 := by exact_mod_cast hc0
      have hr_real : (r : ℝ) = (k : ℝ) := by exact_mod_cast hrk
      rw [hC_empty, Finset.sum_empty, hmid_zero, hc_real, hr_real]
      linarith
    · have hc_ge1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by omega)
      have hδc_pos : 0 < δ * (c : ℝ) := by nlinarith
      have h2δ_shift : 2 * δ * ∑ b ∈ top_c, (b.val : ℝ) =
          2 * δ * ∑ a ∈ mid_c, (a.val : ℝ) + 2 * δ * ((c : ℝ) * (r : ℝ)) := by
        rw [hshift_c]; ring
      rw [← hrc_real]
      linarith
  · have hgap_ge1 : (1 : ℝ) ≤ (k : ℝ) - ((r : ℝ) + (c : ℝ)) := by
      have : r + c + 1 ≤ k := by omega
      have : ((r + c + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
      push_cast at this
      linarith
    have hi_pos : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    have hgap_i : (1 : ℝ) ≤ ((k : ℝ) - ((r : ℝ) + (c : ℝ))) * (i : ℝ) := by nlinarith
    have hδ_gap : 0 ≤ δ * ((k : ℝ) - ((r : ℝ) + (c : ℝ))) := by nlinarith
    have hδc_nonneg : 0 ≤ δ * (c : ℝ) := mul_nonneg hδ0.le (Nat.cast_nonneg _)
    have h2δ_shift : 2 * δ * ∑ b ∈ top_c, (b.val : ℝ) =
        2 * δ * ∑ a ∈ mid_c, (a.val : ℝ) + 2 * δ * ((c : ℝ) * (r : ℝ)) := by
      rw [hshift_c]; ring
    linarith

/-- **Appendix A (`ex:covering`), odd prefix unique optimality**: At step `2ℓ - 1` (`k < ℓ ≤ i`),
with `0 < δ < 1/2`, the last `k` columns `coveringExTopCols i k ℓ` strictly uniquely maximize
`coveringExObj i δ` among all subsets of `V_{2ℓ-1}` of size at most `k`. -/
theorem coveringEx_unique_opt_odd {i k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k < ℓ) (hℓi : ℓ ≤ i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2)
    {S : Finset (Fin i ⊕ Fin i)} (hS_sub : S ⊆ ((coveringExStream i).take (2 * ℓ - 1)).toFinset)
    (hS_card : S.card ≤ k) (hS_ne : S ≠ coveringExTopCols i k ℓ) :
    coveringExObj i δ S < coveringExObj i δ (coveringExTopCols i k ℓ) := by
  let topC := Finset.univ.filter (fun b : Fin i ↦ ℓ - k ≤ b.val ∧ b.val < ℓ)
  have htopC_card : topC.card = k := by
    have h := card_interval_fin (i := i) (a := ℓ - k) (b := ℓ) (Nat.sub_le _ _) hℓi
    rwa [Nat.sub_sub_self (by omega)] at h
  have hrows_top : rowsOf (coveringExTopCols i k ℓ) = ∅ := by
    ext a; simp [rowsOf, coveringExTopCols]
  have hcols_top : colsOf (coveringExTopCols i k ℓ) = topC := by
    ext b; simp [colsOf, coveringExTopCols, topC]
  have hR_bound : ∀ a ∈ rowsOf S, a.val < ℓ - 1 := by
    intro a ha
    have := List.mem_toFinset.mp (hS_sub (Finset.mem_filter.mp ha).2)
    exact (mem_coveringExStream_take_odd (by omega) hℓi (Sum.inr a)).mp this
  have hC_bound : ∀ b ∈ colsOf S, b.val < ℓ := by
    intro b hb
    have := List.mem_toFinset.mp (hS_sub (Finset.mem_filter.mp hb).2)
    exact (mem_coveringExStream_take_odd (by omega) hℓi (Sum.inl b)).mp this
  set r := (rowsOf S).card
  set c := (colsOf S).card
  have hrc_le : r + c ≤ k := by rw [← card_eq_rows_add_cols S]; exact hS_card
  have hobj_S := coveringExObj_eq δ S
  have hobj_top : coveringExObj i δ (coveringExTopCols i k ℓ) =
      ((k * i : ℕ) : ℝ) + ∑ b ∈ topC, δ * (2 * ((b.val : ℝ) + 1)) := by
    rw [coveringExObj_eq, hrows_top, hcols_top, htopC_card]
    simp
  have hsum_R := sum_val_le_top_interval (i := i) (m := r) (ℓ := ℓ - 1) (by omega) (by omega) rfl
    hR_bound
  have hsum_C := sum_val_le_top_interval (i := i) (m := c) (ℓ := ℓ) (by omega) hℓi rfl hC_bound
  set top_r := Finset.univ.filter (fun a : Fin i ↦ ℓ - 1 - r ≤ a.val ∧ a.val < ℓ - 1)
  set top_c := Finset.univ.filter (fun b : Fin i ↦ ℓ - c ≤ b.val ∧ b.val < ℓ)
  have hR_tb : ∑ a ∈ rowsOf S, δ * (2 * ((a.val : ℝ) + 1) + 1) =
      2 * δ * (∑ a ∈ rowsOf S, (a.val : ℝ)) + 3 * δ * (r : ℝ) := by
    have hcongr : ∀ a ∈ rowsOf S, δ * (2 * ((a.val : ℝ) + 1) + 1) =
        2 * δ * (a.val : ℝ) + 3 * δ := fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have hC_tb : ∑ b ∈ colsOf S, δ * (2 * ((b.val : ℝ) + 1)) =
      2 * δ * (∑ b ∈ colsOf S, (b.val : ℝ)) + 2 * δ * (c : ℝ) := by
    have hcongr : ∀ b ∈ colsOf S, δ * (2 * ((b.val : ℝ) + 1)) =
        2 * δ * (b.val : ℝ) + 2 * δ := fun b _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      nsmul_eq_mul]
    ring
  have htop_tb : ∑ b ∈ topC, δ * (2 * ((b.val : ℝ) + 1)) =
      2 * δ * (∑ b ∈ topC, (b.val : ℝ)) + 2 * δ * (k : ℝ) := by
    have hcongr : ∀ b ∈ topC, δ * (2 * ((b.val : ℝ) + 1)) =
        2 * δ * (b.val : ℝ) + 2 * δ := fun b _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      htopC_card, nsmul_eq_mul]
    ring
  let mid_r := Finset.univ.filter (fun b : Fin i ↦ ℓ - (r + c) ≤ b.val ∧ b.val < ℓ - c)
  let low_rest := Finset.univ.filter (fun b : Fin i ↦ ℓ - k ≤ b.val ∧ b.val < ℓ - (r + c))
  have htopC_split : ∑ b ∈ topC, (b.val : ℝ) =
      (∑ b ∈ top_c, (b.val : ℝ)) + (∑ b ∈ mid_r, (b.val : ℝ)) + (∑ b ∈ low_rest, (b.val : ℝ)) := by
    have h1 : topC = top_c ∪ mid_r ∪ low_rest := by
      ext b
      simp only [topC, top_c, mid_r, low_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      omega
    have hd1 : Disjoint top_c mid_r := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [top_c, mid_r, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint (top_c ∪ mid_r) low_rest := by
      rw [Finset.disjoint_left]; intro b h1 h2
      simp only [top_c, mid_r, low_rest, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and] at h1 h2; omega
    rw [h1, Finset.sum_union hd2, Finset.sum_union hd1]
  have hshift_r : ∑ a ∈ top_r, (a.val : ℝ) + (r : ℝ) =
      (∑ b ∈ mid_r, (b.val : ℝ)) + (r : ℝ) * (c : ℝ) := by
    by_cases hc0 : c = 0
    · have h := sum_interval_shift (i := i) (a := ℓ - 1 - r) (b := ℓ - 1) (d := 1)
        (by omega) (by omega)
      have ha_eq : ℓ - 1 - r + 1 = ℓ - (r + c) := by omega
      have hb_eq : ℓ - 1 + 1 = ℓ - c := by omega
      have hsub_eq : ℓ - 1 - (ℓ - 1 - r) = r := by omega
      have h1 : ∑ b ∈ mid_r, (b.val : ℝ) = (∑ a ∈ top_r, (a.val : ℝ)) + (r : ℝ) := by
        simpa only [ha_eq, hb_eq, hsub_eq, Nat.cast_one, mul_one] using h
      rw [hc0]
      simp [h1]
    · have h := sum_interval_shift (i := i) (a := ℓ - (r + c)) (b := ℓ - c) (d := c - 1)
        (by omega) (by omega)
      have ha_eq : ℓ - (r + c) + (c - 1) = ℓ - 1 - r := by omega
      have hb_eq : ℓ - c + (c - 1) = ℓ - 1 := by omega
      have hsub_eq : ℓ - c - (ℓ - (r + c)) = r := by omega
      have hcast_c : ((c - 1 : ℕ) : ℝ) = (c : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h1 : ∑ a ∈ top_r, (a.val : ℝ) =
          (∑ b ∈ mid_r, (b.val : ℝ)) + (r : ℝ) * ((c : ℝ) - 1) := by
        simpa only [ha_eq, hb_eq, hsub_eq, hcast_c] using h
      linarith
  have hlow_nonneg : 0 ≤ ∑ b ∈ low_rest, (b.val : ℝ) :=
    Finset.sum_nonneg fun b _ ↦ Nat.cast_nonneg _
  have hrc_unit : ((r * i + c * i - r * c : ℕ) : ℝ) =
      ((r + c : ℕ) : ℝ) * (i : ℝ) - (r : ℝ) * (c : ℝ) := by
    have hle : r * c ≤ r * i + c * i := by nlinarith
    rw [Nat.cast_sub hle]
    push_cast
    ring
  have hcast_ki : ((k * i : ℕ) : ℝ) = (k : ℝ) * (i : ℝ) := Nat.cast_mul k i
  have hcast_rc : ((r + c : ℕ) : ℝ) = (r : ℝ) + (c : ℝ) := Nat.cast_add r c
  have h2δR : 2 * δ * ∑ a ∈ rowsOf S, (a.val : ℝ) ≤ 2 * δ * ∑ a ∈ top_r, (a.val : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_R.1 (by linarith)
  have h2δC : 2 * δ * ∑ b ∈ colsOf S, (b.val : ℝ) ≤ 2 * δ * ∑ b ∈ top_c, (b.val : ℝ) :=
    mul_le_mul_of_nonneg_left hsum_C.1 (by linarith)
  have h2δ_low : 0 ≤ 2 * δ * ∑ b ∈ low_rest, (b.val : ℝ) :=
    mul_nonneg (by linarith) hlow_nonneg
  have hrc_nonneg : 0 ≤ (r : ℝ) * (c : ℝ) := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h2δ_rc : 2 * δ * ((r : ℝ) * (c : ℝ)) ≤ (r : ℝ) * (c : ℝ) := by nlinarith
  have h2δ_shift : 2 * δ * ∑ a ∈ top_r, (a.val : ℝ) + 2 * δ * (r : ℝ) =
      2 * δ * ∑ b ∈ mid_r, (b.val : ℝ) + 2 * δ * ((r : ℝ) * (c : ℝ)) := by
    have := congrArg (fun x ↦ 2 * δ * x) hshift_r
    linarith
  rw [hobj_S, hobj_top, hR_tb, hC_tb, htop_tb, hrc_unit, hcast_ki, hcast_rc, htopC_split]
  by_cases hrc_eq : r + c = k
  · have hrc_real : (r : ℝ) + (c : ℝ) = (k : ℝ) := by exact_mod_cast hrc_eq
    by_cases hr0 : r = 0
    · have hck : c = k := by omega
      have hR_empty : rowsOf S = ∅ := Finset.card_eq_zero.mp hr0
      have hC_ne : colsOf S ≠ topC := by
        intro hEq
        apply hS_ne
        ext x
        cases x with
        | inl b =>
          have : b ∈ colsOf S ↔ b ∈ topC := by rw [hEq]
          simpa [colsOf, coveringExTopCols, topC] using this
        | inr a =>
          have ha : a ∉ rowsOf S := by rw [hR_empty]; simp
          simp only [rowsOf, Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp [coveringExTopCols, ha]
      have htop_eq : top_c = topC := by simp only [top_c, topC, hck]
      have hlt : ∑ x ∈ colsOf S, (x.val : ℝ) < ∑ x ∈ top_c, (x.val : ℝ) :=
        hsum_C.2 (by rw [htop_eq]; exact hC_ne)
      have h2δ_lt : 2 * δ * ∑ x ∈ colsOf S, (x.val : ℝ) < 2 * δ * ∑ x ∈ top_c, (x.val : ℝ) :=
        mul_lt_mul_of_pos_left hlt (by linarith)
      have hmid_zero : ∑ b ∈ mid_r, (b.val : ℝ) = 0 := by
        have hm0 : mid_r = ∅ := by
          ext b; simp only [mid_r, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; omega
        rw [hm0, Finset.sum_empty]
      have hr_real : (r : ℝ) = 0 := by exact_mod_cast hr0
      have hc_real : (c : ℝ) = (k : ℝ) := by exact_mod_cast hck
      rw [hR_empty, Finset.sum_empty, hmid_zero, hr_real, hc_real]
      linarith
    · have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
      have hδr_pos : 0 < δ * (r : ℝ) := by nlinarith
      rw [← hrc_real]
      linarith
  · have hgap_ge1 : (1 : ℝ) ≤ (k : ℝ) - ((r : ℝ) + (c : ℝ)) := by
      have : r + c + 1 ≤ k := by omega
      have : ((r + c + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr this
      push_cast at this
      linarith
    have hi_pos : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
    have hgap_i : (1 : ℝ) ≤ ((k : ℝ) - ((r : ℝ) + (c : ℝ))) * (i : ℝ) := by nlinarith
    have hδ_gap : 0 ≤ δ * ((k : ℝ) - ((r : ℝ) + (c : ℝ))) := by nlinarith
    have hδr_nonneg : 0 ≤ δ * (r : ℝ) := mul_nonneg hδ0.le (Nat.cast_nonneg _)
    linarith

private theorem scanCandidates_eq_of_strict_max {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (S : Finset α) {m : α} :
    ∀ (best : α) (cs : List α),
      (m = best ∨ m ∈ cs) →
      (∀ c ∈ best :: cs, c ≠ m → f (insert c S) < f (insert m S)) →
      (scanCandidates f S best (f (insert best S)) cs).1 = m := by
  intro best cs
  induction cs generalizing best with
  | nil =>
    intro hmem _
    rcases hmem with rfl | hnil
    · rfl
    · simp at hnil
  | cons c cs ih =>
    intro hmem hmax
    unfold scanCandidates
    dsimp only
    by_cases hlt : f (insert best S) < f (insert c S)
    · simp only [hlt, ↓reduceIte]
      apply ih c
      · rcases hmem with hmb | hmem'
        · subst hmb
          exfalso
          by_cases hcb : c = m
          · subst hcb; exact lt_irrefl _ hlt
          · exact lt_asymm hlt (hmax c (by simp) hcb)
        · rcases List.mem_cons.mp hmem' with rfl | htail
          · exact Or.inl rfl
          · exact Or.inr htail
      · intro x hx hxm
        exact hmax x (List.mem_cons_of_mem best hx) hxm
    · simp only [hlt, ↓reduceIte]
      apply ih best
      · rcases hmem with hmb | hmem'
        · exact Or.inl hmb
        · rcases List.mem_cons.mp hmem' with hmc | htail
          · subst hmc
            by_cases hcb : best = m
            · exact Or.inl hcb.symm
            · exact (hlt (hmax best (by simp) hcb)).elim
          · exact Or.inr htail
      · intro x hx hxm
        rcases List.mem_cons.mp hx with rfl | htail
        · exact hmax x (by simp) hxm
        · exact hmax x (List.mem_cons_of_mem best (List.mem_cons_of_mem c htail)) hxm

private theorem submodularGreedyStep_eq_of_strict_max {α : Type*} [DecidableEq α]
    (f : Finset α → ℝ) (u : List α) (S : Finset α) {m : α}
    (hm_u : m ∈ u) (hm_not : m ∉ S)
    (hmax : ∀ c ∈ u, c ∉ S → c ≠ m → f (insert c S) < f (insert m S)) :
    submodularGreedyStep f u S = insert m S := by
  unfold submodularGreedyStep
  have hm_filt : m ∈ u.filter (· ∉ S) := List.mem_filter.mpr ⟨hm_u, by simp [hm_not]⟩
  cases hfilt : u.filter (· ∉ S) with
  | nil =>
    rw [hfilt] at hm_filt
    simp at hm_filt
  | cons c₀ cs =>
    rw [hfilt] at hm_filt
    have hscan := scanCandidates_eq_of_strict_max f S c₀ cs (List.mem_cons.mp hm_filt)
      (fun c hc hcm ↦ by
        have hc_filt : c ∈ u.filter (· ∉ S) := hfilt ▸ hc
        obtain ⟨hc_u, hc_not⟩ := List.mem_filter.mp hc_filt
        exact hmax c hc_u (by simpa using hc_not) hcm)
    dsimp only
    rw [hscan]

/-- **Appendix A (`ex:covering`), greedy on even prefixes**: For `1 ≤ k ≤ ℓ ≤ i` and
`0 < δ < 1/2`, `submodularGreedy` outputs the last `k` rows `coveringExTopRows i k ℓ`. -/
theorem coveringEx_greedy_even {i k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hℓi : ℓ ≤ i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    submodularGreedy (coveringExObj i δ) ((coveringExStream i).take (2 * ℓ)) k =
      coveringExTopRows i k ℓ := by
  let u := @List.eraseDups (Fin i ⊕ Fin i) instBEqOfDecidableEq ((coveringExStream i).take (2 * ℓ))
  have hmem_u : ∀ x, x ∈ u ↔ match x with | Sum.inl b => b.val < ℓ | Sum.inr a => a.val < ℓ := by
    intro x
    rw [show x ∈ u ↔ x ∈ (coveringExStream i).take (2 * ℓ) from
      @List.mem_eraseDups _ instBEqOfDecidableEq _ _ _]
    exact mem_coveringExStream_take_even hℓi x
  have hloop : ∀ d m, d + m = k →
      submodularGreedyLoop (coveringExObj i δ) u d
        ((Finset.univ.filter (fun a : Fin i ↦ ℓ - m ≤ a.val ∧ a.val < ℓ)).image Sum.inr) =
      coveringExTopRows i k ℓ := by
    intro d
    induction d with
    | zero =>
      intro m hdm
      have hmk : m = k := by omega
      subst hmk
      rfl
    | succ d ih =>
      intro m hdm
      have hmlt : m < k := by omega
      let S : Finset (Fin i ⊕ Fin i) :=
        (Finset.univ.filter (fun a : Fin i ↦ ℓ - m ≤ a.val ∧ a.val < ℓ)).image Sum.inr
      let astar : Fin i := ⟨ℓ - m - 1, by omega⟩
      have hrowsS : rowsOf S = Finset.univ.filter (fun a : Fin i ↦ ℓ - m ≤ a.val ∧ a.val < ℓ) := by
        ext a; simp [rowsOf, S]
      have hcolsS : colsOf S = ∅ := by ext b; simp [colsOf, S]
      have hrS_card : (rowsOf S).card = m := by
        rw [hrowsS]
        have h := card_interval_fin (i := i) (a := ℓ - m) (b := ℓ) (Nat.sub_le _ _) hℓi
        rwa [Nat.sub_sub_self (by omega)] at h
      have hstep : submodularGreedyStep (coveringExObj i δ) u S = insert (Sum.inr astar) S := by
        apply submodularGreedyStep_eq_of_strict_max
        · exact (hmem_u (Sum.inr astar)).mpr (by simp [astar]; omega)
        · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Sum.inr.injEq, not_exists, not_and]
          intro a ha hEq
          have : a.val = astar.val := congrArg Fin.val hEq
          simp only [astar] at this
          omega
        · intro c hcu hcnot hcne
          have hmg_star : marginalGain (coveringExObj i δ) S (Sum.inr astar) =
              (i : ℝ) + δ * (2 * ((astar.val : ℝ) + 1) + 1) := by
            have := marginalGain_coveringEx_row δ S (a := astar) (by
              simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Sum.inr.injEq, not_exists, not_and]
              intro a ha hEq; have : a.val = astar.val := congrArg Fin.val hEq
              simp only [astar] at this; omega)
            simpa [hcolsS] using this
          cases c with
          | inr a =>
            have ha_lt : a.val < ℓ := (hmem_u (Sum.inr a)).mp hcu
            have ha_not_top : ¬ (ℓ - m ≤ a.val ∧ a.val < ℓ) := by
              intro h
              exact hcnot
                (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
            have ha_ne : a.val ≠ astar.val := fun h ↦ hcne (congrArg Sum.inr (Fin.ext h))
            have ha_lt_star : (a.val : ℝ) < (astar.val : ℝ) := by
              have : a.val < astar.val := by simp only [astar] at ha_ne ⊢; omega
              exact_mod_cast this
            have hmg_a := marginalGain_coveringEx_row δ S hcnot
            simp only [hcolsS, Finset.card_empty, Nat.sub_zero] at hmg_a
            unfold marginalGain at hmg_a hmg_star
            nlinarith
          | inl b =>
            have hb_lt : b.val < ℓ := (hmem_u (Sum.inl b)).mp hcu
            have hmg_b := marginalGain_coveringEx_col δ S hcnot
            rw [hrS_card] at hmg_b
            have hmg_b_cast : ((i - m : ℕ) : ℝ) = (i : ℝ) - (m : ℝ) :=
              Nat.cast_sub (by omega)
            rw [hmg_b_cast] at hmg_b
            have hble : (b.val : ℝ) ≤ (ℓ : ℝ) - 1 := by
              have : b.val + 1 ≤ ℓ := hb_lt
              have : ((b.val + 1 : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr this
              push_cast at this; linarith
            have hastar_eq : (astar.val : ℝ) = (ℓ : ℝ) - (m : ℝ) - 1 := by
              have : astar.val + m + 1 = ℓ := by simp only [astar]; omega
              have : ((astar.val + m + 1 : ℕ) : ℝ) = (ℓ : ℝ) := Nat.cast_inj.mpr this
              push_cast at this; linarith
            unfold marginalGain at hmg_b hmg_star
            nlinarith
      have hins_eq : insert (Sum.inr astar) S =
          (Finset.univ.filter (fun a : Fin i ↦ ℓ - (m + 1) ≤ a.val ∧ a.val < ℓ)).image Sum.inr := by
        ext x
        cases x with
        | inl b => simp [S]
        | inr a =>
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Sum.inr.injEq]
          constructor
          · rintro (rfl | ⟨a', ha', rfl⟩)
            · exact ⟨astar, by simp only [astar]; omega, rfl⟩
            · exact ⟨a', by omega, rfl⟩
          · rintro ⟨a', ha', rfl⟩
            by_cases hEq : a'.val = ℓ - m - 1
            · exact Or.inl (Fin.ext (by simp only [astar]; exact hEq))
            · exact Or.inr ⟨a', by omega, rfl⟩
      rw [submodularGreedyLoop, hstep, hins_eq]
      exact ih (m + 1) (by omega)
  have h0 := hloop k 0 (Nat.add_zero k)
  have hempty : (Finset.univ.filter (fun a : Fin i ↦ ℓ - 0 ≤ a.val ∧ a.val < ℓ)).image
      (Sum.inr : Fin i → Fin i ⊕ Fin i) = ∅ := by
    ext x; cases x <;> simp
  rw [hempty] at h0
  dsimp only [u] at h0
  unfold submodularGreedy
  exact h0

/-- **Appendix A (`ex:covering`), greedy on odd prefixes**: For `1 ≤ k < ℓ ≤ i` and
`0 < δ < 1/2`, `submodularGreedy` outputs the last `k` columns `coveringExTopCols i k ℓ`. -/
theorem coveringEx_greedy_odd {i k ℓ : ℕ} (hk : 1 ≤ k) (hkℓ : k < ℓ) (hℓi : ℓ ≤ i)
    {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    submodularGreedy (coveringExObj i δ) ((coveringExStream i).take (2 * ℓ - 1)) k =
      coveringExTopCols i k ℓ := by
  let u := @List.eraseDups (Fin i ⊕ Fin i) instBEqOfDecidableEq
    ((coveringExStream i).take (2 * ℓ - 1))
  have hmem_u : ∀ x, x ∈ u ↔
      match x with | Sum.inl b => b.val < ℓ | Sum.inr a => a.val < ℓ - 1 := by
    intro x
    rw [show x ∈ u ↔ x ∈ (coveringExStream i).take (2 * ℓ - 1) from
      @List.mem_eraseDups _ instBEqOfDecidableEq _ _ _]
    exact mem_coveringExStream_take_odd (by omega) hℓi x
  have hloop : ∀ d m, d + m = k →
      submodularGreedyLoop (coveringExObj i δ) u d
        ((Finset.univ.filter (fun b : Fin i ↦ ℓ - m ≤ b.val ∧ b.val < ℓ)).image Sum.inl) =
      coveringExTopCols i k ℓ := by
    intro d
    induction d with
    | zero =>
      intro m hdm
      have hmk : m = k := by omega
      subst hmk
      rfl
    | succ d ih =>
      intro m hdm
      have hmlt : m < k := by omega
      let S : Finset (Fin i ⊕ Fin i) :=
        (Finset.univ.filter (fun b : Fin i ↦ ℓ - m ≤ b.val ∧ b.val < ℓ)).image Sum.inl
      let bstar : Fin i := ⟨ℓ - m - 1, by omega⟩
      have hcolsS : colsOf S = Finset.univ.filter (fun b : Fin i ↦ ℓ - m ≤ b.val ∧ b.val < ℓ) := by
        ext b; simp [colsOf, S]
      have hrowsS : rowsOf S = ∅ := by ext a; simp [rowsOf, S]
      have hcS_card : (colsOf S).card = m := by
        rw [hcolsS]
        have h := card_interval_fin (i := i) (a := ℓ - m) (b := ℓ) (Nat.sub_le _ _) hℓi
        rwa [Nat.sub_sub_self (by omega)] at h
      have hstep : submodularGreedyStep (coveringExObj i δ) u S = insert (Sum.inl bstar) S := by
        apply submodularGreedyStep_eq_of_strict_max
        · exact (hmem_u (Sum.inl bstar)).mpr (by simp [bstar]; omega)
        · simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Sum.inl.injEq, not_exists, not_and]
          intro b hb hEq
          have : b.val = bstar.val := congrArg Fin.val hEq
          simp only [bstar] at this
          omega
        · intro c hcu hcnot hcne
          have hmg_star : marginalGain (coveringExObj i δ) S (Sum.inl bstar) =
              (i : ℝ) + δ * (2 * ((bstar.val : ℝ) + 1)) := by
            have := marginalGain_coveringEx_col δ S (b := bstar) (by
              simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                Sum.inl.injEq, not_exists, not_and]
              intro b hb hEq; have : b.val = bstar.val := congrArg Fin.val hEq
              simp only [bstar] at this; omega)
            simpa [hrowsS] using this
          cases c with
          | inl b =>
            have hb_lt : b.val < ℓ := (hmem_u (Sum.inl b)).mp hcu
            have hb_not_top : ¬ (ℓ - m ≤ b.val ∧ b.val < ℓ) := by
              intro h
              exact hcnot
                (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, rfl⟩)
            have hb_ne : b.val ≠ bstar.val := fun h ↦ hcne (congrArg Sum.inl (Fin.ext h))
            have hb_lt_star : (b.val : ℝ) < (bstar.val : ℝ) := by
              have : b.val < bstar.val := by simp only [bstar] at hb_ne ⊢; omega
              exact_mod_cast this
            have hmg_b := marginalGain_coveringEx_col δ S hcnot
            simp only [hrowsS, Finset.card_empty, Nat.sub_zero] at hmg_b
            unfold marginalGain at hmg_b hmg_star
            nlinarith
          | inr a =>
            have ha_lt : a.val < ℓ - 1 := (hmem_u (Sum.inr a)).mp hcu
            have hmg_a := marginalGain_coveringEx_row δ S hcnot
            rw [hcS_card] at hmg_a
            have hmg_a_cast : ((i - m : ℕ) : ℝ) = (i : ℝ) - (m : ℝ) :=
              Nat.cast_sub (by omega)
            rw [hmg_a_cast] at hmg_a
            have hale : (a.val : ℝ) ≤ (ℓ : ℝ) - 2 := by
              have : a.val + 2 ≤ ℓ := by omega
              have : ((a.val + 2 : ℕ) : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr this
              push_cast at this; linarith
            have hbstar_eq : (bstar.val : ℝ) = (ℓ : ℝ) - (m : ℝ) - 1 := by
              have : bstar.val + m + 1 = ℓ := by simp only [bstar]; omega
              have : ((bstar.val + m + 1 : ℕ) : ℝ) = (ℓ : ℝ) := Nat.cast_inj.mpr this
              push_cast at this; linarith
            unfold marginalGain at hmg_a hmg_star
            nlinarith
      have hins_eq : insert (Sum.inl bstar) S =
          (Finset.univ.filter (fun b : Fin i ↦ ℓ - (m + 1) ≤ b.val ∧ b.val < ℓ)).image Sum.inl := by
        ext x
        cases x with
        | inr a => simp [S]
        | inl b =>
          simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Sum.inl.injEq]
          constructor
          · rintro (rfl | ⟨b', hb', rfl⟩)
            · exact ⟨bstar, by simp only [bstar]; omega, rfl⟩
            · exact ⟨b', by omega, rfl⟩
          · rintro ⟨b', hb', rfl⟩
            by_cases hEq : b'.val = ℓ - m - 1
            · exact Or.inl (Fin.ext (by simp only [bstar]; exact hEq))
            · exact Or.inr ⟨b', by omega, rfl⟩
      rw [submodularGreedyLoop, hstep, hins_eq]
      exact ih (m + 1) (by omega)
  have h0 := hloop k 0 (Nat.add_zero k)
  have hempty : (Finset.univ.filter (fun b : Fin i ↦ ℓ - 0 ≤ b.val ∧ b.val < ℓ)).image
      (Sum.inl : Fin i → Fin i ⊕ Fin i) = ∅ := by
    ext x; cases x <;> simp
  rw [hempty] at h0
  dsimp only [u] at h0
  unfold submodularGreedy
  exact h0

/-- **Appendix A (`ex:covering`), full instability**: After `2k` insertions (`2k ≤ t < 2i`),
consecutive greedy (and unique optimal) solutions swap out all `k` elements at every single step:
`|S_{t+1} \ S_t| = k`. -/
theorem coveringEx_greedy_full_instability {i k t : ℕ} (hk : 1 ≤ k) (ht1 : 2 * k ≤ t)
    (ht2 : t < 2 * i) {δ : ℝ} (hδ0 : 0 < δ) (hδhalf : δ < 1 / 2) :
    (submodularGreedy (coveringExObj i δ) ((coveringExStream i).take (t + 1)) k \
      submodularGreedy (coveringExObj i δ) ((coveringExStream i).take t) k).card = k := by
  have hdisj_rc : ∀ ℓ₁ ℓ₂, Disjoint (coveringExTopRows i k ℓ₁) (coveringExTopCols i k ℓ₂) := by
    intro ℓ₁ ℓ₂
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    cases h
  rcases Nat.even_or_odd t with ⟨ℓ, rfl⟩ | ⟨ℓ, rfl⟩
  · -- `t = 2ℓ`, `t + 1 = 2(ℓ + 1) - 1`.
    have hev : ℓ + ℓ = 2 * ℓ := by omega
    have hodd : 2 * ℓ + 1 = 2 * (ℓ + 1) - 1 := by omega
    rw [hev, hodd, coveringEx_greedy_even hk (by omega) (by omega) hδ0 hδhalf,
      coveringEx_greedy_odd hk (by omega) (by omega) hδ0 hδhalf,
      Finset.sdiff_eq_self_of_disjoint (hdisj_rc ℓ (ℓ + 1)).symm]
    rw [coveringExTopCols, Finset.card_image_of_injective _ Sum.inl_injective]
    have h := card_interval_fin (i := i) (a := ℓ + 1 - k) (b := ℓ + 1) (Nat.sub_le _ _) (by omega)
    rwa [Nat.sub_sub_self (by omega)] at h
  · -- `t = 2ℓ + 1 = 2(ℓ + 1) - 1`, `t + 1 = 2(ℓ + 1)`.
    have hodd : 2 * ℓ + 1 = 2 * (ℓ + 1) - 1 := by omega
    have hev : 2 * ℓ + 1 + 1 = 2 * (ℓ + 1) := by omega
    rw [hev, hodd, coveringEx_greedy_even hk (by omega) (by omega) hδ0 hδhalf,
      coveringEx_greedy_odd hk (by omega) (by omega) hδ0 hδhalf,
      Finset.sdiff_eq_self_of_disjoint (hdisj_rc (ℓ + 1) (ℓ + 1))]
    rw [coveringExTopRows, Finset.card_image_of_injective _ Sum.inr_injective]
    have h := card_interval_fin (i := i) (a := ℓ + 1 - k) (b := ℓ + 1) (Nat.sub_le _ _) (by omega)
    rwa [Nat.sub_sub_self (by omega)] at h

end CoveringExProofs

/-! ## Example `ex:exponential`: exponentially growing additive instance -/

/-- Additive objective `f(S) = ∑_{t ∈ S} 2^t` from Example `ex:exponential`. -/
def expExObj : Finset ℕ → ℝ :=
  modularSum (fun t : ℕ ↦ (2 : ℝ) ^ t)

/-- `expExObj` is normalized (`f ∅ = 0`). -/
@[simp] theorem expExObj_empty : expExObj ∅ = 0 :=
  modularSum_empty _

/-- `expExObj` is monotone. -/
theorem monotone_expExObj : Monotone expExObj :=
  monotone_modularSum fun _ ↦ by positivity

/-- `expExObj` is submodular. -/
theorem isSubmodular_expExObj : IsSubmodular expExObj :=
  isSubmodular_modularSum _

/-- In Example `ex:exponential`, every arriving element `t` strictly outweighs the union of all
previously arrived elements `{0, ..., t - 1}`. -/
theorem expExObj_range_lt_singleton (t : ℕ) :
    expExObj (Finset.range t) < expExObj {t} := by
  have hsum : ∑ s ∈ Finset.range t, (2 : ℝ) ^ s = (2 : ℝ) ^ t - 1 := by
    induction t with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring
  simp only [expExObj, modularSum, Finset.sum_singleton, hsum]
  linarith

end Papers.arxiv_2405_19977
