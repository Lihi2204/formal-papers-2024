module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v1),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.Divergences

import PaperLib.Analysis.Matrix.LogMajorization
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Geometry.Riemannian.PositiveDefiniteGeometry
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Rpow

/-!
# Orthogonal Rearrangement Inequalities for Spectral Divergences

This module proves the orthogonal trace rearrangement inequality with its exact jump-alignment
equality characterization (`IsRearrangementAligned`), establishes the spectral rearrangement
inequality and exact equality characterization for all seven structured covariance divergences,
packages `SpectralDivergence` for every `DivergenceKind`, formalizes the Table 3 decomposition
(`rearrangeH1`, `rearrangeH2`, `rearrangeG1`, `rearrangeG2`, `rearrangeF`), and constructs explicit
$2 \times 2$ and $3 \times 3$ sharpness counterexamples. All results use standard Lean axioms only.

## Main declarations
- `Papers.arxiv_2405_20124.isRearrangementAligned_of_forall_eq_or_eq`,
  `Papers.arxiv_2405_20124.isRearrangementAligned_iff_of_le_two`,
  `Papers.arxiv_2405_20124.trace_orthogonal_diag_rearrangement`,
  `Papers.arxiv_2405_20124.commute_conj_diagonal_of_isRearrangementAligned`,
  `Papers.arxiv_2405_20124.rearrange_eq_imp_comm`,
  `Papers.arxiv_2405_20124.isRearrangementAligned_iff_eq_of_strictMono_right`:
  orthogonal trace rearrangement inequality and jump-alignment / commutativity / strict-monotonicity
  equality characterizations.
- `Papers.arxiv_2405_20124.rearrangeH1`, `Papers.arxiv_2405_20124.rearrangeH2`,
  `Papers.arxiv_2405_20124.rearrangeG1`, `Papers.arxiv_2405_20124.rearrangeG2`,
  `Papers.arxiv_2405_20124.rearrangeF`, `Papers.arxiv_2405_20124.genDiv_eq_rearrange_table`:
  Table 3 decomposition functions and scalar generator identity.
- `Papers.arxiv_2405_20124.prop_rearrange`,
  `Papers.arxiv_2405_20124.matrixDiv_rearrange_le`,
  `Papers.arxiv_2405_20124.matrixDiv_rearrange_eq_iff`,
  `Papers.arxiv_2405_20124.spectralDivergence_matrixDiv`:
  rearrangement inequality and exact equality characterization for all seven divergences,
  instantiating `SpectralDivergence`.
- `Papers.arxiv_2405_20124.counterexample_literal_rearrangement_fin_two`,
  `Papers.arxiv_2405_20124.counterexample_pairwise_rearrangement_fin_three`:
  explicit $2 \times 2$ and $3 \times 3$ counterexamples to un-repaired equality strengthenings.

## Source correspondence
- `Table 3` & `Equation (32)`:
  `rearrangeH1`, `rearrangeH2`, `rearrangeG1`, `rearrangeG2`, `rearrangeF`,
  `genDiv_eq_rearrange_table`.
- `Proposition 14`: `prop_rearrange`, `matrixDiv_rearrange_le`,
  `matrixDiv_rearrange_eq_iff`, `rearrange_eq_imp_comm`,
  `isRearrangementAligned_iff_eq_of_strictMono_right`, `spectralDivergence_matrixDiv`.

## Formalization Notes
- `Assumption 2(c)` and `Proposition 14`
  assert that equality in $D(V \mathrm{Diag}(x^\uparrow) V^\top, \mathrm{Diag}(y^\uparrow)) \ge
  D(\mathrm{Diag}(x^\uparrow), \mathrm{Diag}(y^\uparrow))$ holds if and only if
  $V \mathrm{Diag}(x^\uparrow) V^\top = \mathrm{Diag}(x^\uparrow)$. When $y^\uparrow$ has repeated
  entries (`counterexample_literal_rearrangement_fin_two`: $p = 2$, $x = (1, 2)$, $y = (1, 1)$,
  swap matrix $V$), equality holds for all seven divergences while
  $V \mathrm{Diag}(x) V^\top \ne \mathrm{Diag}(x)$. On the effective domain, equality holds if and
  only if `IsRearrangementAligned x y V`, which implies commutativity (`rearrange_eq_imp_comm`) and
  reduces to $V \mathrm{Diag}(x) V^\top = \mathrm{Diag}(x)$ whenever $y$ is strictly increasing
  (`isRearrangementAligned_iff_eq_of_strictMono_right`).
-/
public section
open Finset Filter Set Topology
open scoped BigOperators Matrix MatrixOrder
namespace Papers.arxiv_2405_20124
noncomputable section
attribute [local instance] Classical.propDecidable

/-! ### 1. Orthogonal Trace Rearrangement and Jump-Alignment Equality -/

lemma isRearrangementAligned_of_forall_eq_or_eq {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : ∀ i j : Fin p, V i j ≠ 0 → x i = x j ∨ y i = y j) :
    IsRearrangementAligned x y V := by
  intro i j hij a a' b b' ha hb hab
  rcases hV i j hij with hxij | hyij
  · right; rcases hab with ⟨_, _, hbj⟩ | ⟨hjb, _, _⟩
    · linarith [hx (Fin.le_def.mpr (show i.1 ≤ b.1 by omega)),
        hx (Fin.le_def.mpr (show b.1 ≤ b'.1 by omega)),
        hx (Fin.le_def.mpr (show b'.1 ≤ j.1 by omega))]
    · linarith [hx (Fin.le_def.mpr (show j.1 ≤ b.1 by omega)),
        hx (Fin.le_def.mpr (show b.1 ≤ b'.1 by omega)),
        hx (Fin.le_def.mpr (show b'.1 ≤ i.1 by omega))]
  · left; rcases hab with ⟨hia, _, _⟩ | ⟨_, _, hai⟩
    · linarith [hy (Fin.le_def.mpr (show i.1 ≤ a.1 by omega)),
        hy (Fin.le_def.mpr (show a.1 ≤ a'.1 by omega)),
        hy (Fin.le_def.mpr (show a'.1 ≤ j.1 by omega))]
    · linarith [hy (Fin.le_def.mpr (show j.1 ≤ a.1 by omega)),
        hy (Fin.le_def.mpr (show a.1 ≤ a'.1 by omega)),
        hy (Fin.le_def.mpr (show a'.1 ≤ i.1 by omega))]

lemma isRearrangementAligned_iff_of_le_two {p : ℕ} (hp : p ≤ 2) {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) (V : Matrix (Fin p) (Fin p) ℝ) :
    IsRearrangementAligned x y V ↔ ∀ i j : Fin p, V i j ≠ 0 → x i = x j ∨ y i = y j := by
  refine ⟨fun h i j hij ↦ ?_, isRearrangementAligned_of_forall_eq_or_eq hx hy⟩
  rcases eq_or_ne i j with rfl | hne
  · exact Or.inl rfl
  · have hp2 : p = 2 := by omega
    subst hp2
    have h01 : (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 0) := by omega
    let z₀ : Fin 2 := ⟨0, by omega⟩; let z₁ : Fin 2 := ⟨1, by omega⟩
    have hres := h i j hij z₀ z₁ z₀ z₁ rfl rfl
      (by dsimp [z₀, z₁]; rcases h01 with h1 | h1 <;> omega)
    rcases h01 with ⟨hi0, hj1⟩ | ⟨hi1, hj0⟩
    · rw [show i = z₀ from Fin.ext hi0, show j = z₁ from Fin.ext hj1]; exact hres.symm
    · rw [show i = z₁ from Fin.ext hi1, show j = z₀ from Fin.ext hj0]
      exact hres.elim (fun hy01 ↦ Or.inr hy01.symm) (fun hx01 ↦ Or.inl hx01.symm)

private lemma fin_succ_telescope {m : ℕ} (h : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    h i = h 0 + ∑ k : Fin m, if k.1 < i.1 then h k.succ - h k.castSucc else 0 := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [show h i.succ = h i.castSucc + (h i.succ - h i.castSucc) by ring]
    nth_rw 1 [ih]
    rw [← Finset.add_sum_erase Finset.univ
      (fun k : Fin m ↦ if k.1 < i.succ.1 then h k.succ - h k.castSucc else 0) (Finset.mem_univ i)]
    have hi : (if i.1 < i.succ.1 then h i.succ - h i.castSucc else 0) = h i.succ - h i.castSucc :=
      by simp
    have hrest : (∑ k : Fin m, if k.1 < i.castSucc.1 then h k.succ - h k.castSucc else 0) =
        ∑ k ∈ Finset.univ.erase i, if k.1 < i.succ.1 then h k.succ - h k.castSucc else 0 := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun k : Fin m ↦ if k.1 < i.castSucc.1 then h k.succ - h k.castSucc else 0)
        (Finset.mem_univ i), show (if i.1 < i.castSucc.1 then h i.succ - h i.castSucc else 0) = 0
          by simp, zero_add]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp only [show k.1 < i.castSucc.1 ↔ k.1 < i.succ.1 by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega]
    rw [hi, hrest]; ring

private lemma card_fin_gt {m : ℕ} (k : Fin m) :
    (Finset.univ.filter fun i : Fin (m + 1) ↦ k.1 < i.1).card = m - k.1 := by
  have hbij : (Finset.univ.filter fun i : Fin (m + 1) ↦ k.1 < i.1) =
      (Finset.univ : Finset (Fin (m - k.1))).image
        (fun r : Fin (m - k.1) ↦ ⟨k.1 + 1 + r.1, by omega⟩) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Fin.ext_iff]
    refine ⟨fun hi ↦ ⟨⟨i.1 - (k.1 + 1), by omega⟩, by simp only; omega⟩, fun ⟨r, hr⟩ ↦ by omega⟩
  rw [hbij, Finset.card_image_of_injective _ fun r₁ r₂ h ↦ ?_, Finset.card_fin]
  ext; have h1 := congrArg Fin.val h; simp only at h1; omega

private def rectSum {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin m) : ℝ :=
  ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ l.1 < j.1 then W i j else 0

private lemma sum_mul_mul_doublyStochastic_left_zero {m : ℕ} (f : Fin (m + 1) → ℝ)
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hcol : ∀ j, ∑ i, W i j = 1) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (∑ l : Fin m, if l.1 < j.1 then f l.succ - f l.castSucc else 0) * W i j) =
      ∑ l : Fin m, (f l.succ - f l.castSucc) * ((m : ℝ) - l.1) := by
  rw [Finset.sum_comm]
  have hswap : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
      (∑ l : Fin m, if l.1 < j.1 then f l.succ - f l.castSucc else 0) * W i j) =
      ∑ j : Fin (m + 1), ∑ l : Fin m, if l.1 < j.1 then f l.succ - f l.castSucc else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum, hcol j, mul_one]
  rw [hswap, Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_fin_gt l,
    Nat.cast_sub (by omega), mul_comm]

private lemma sum_mul_mul_doublyStochastic_eq {m : ℕ} (f g : Fin (m + 1) → ℝ)
    (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), g i * f j * W i j) =
      g 0 * f 0 * ((m : ℝ) + 1) +
        g 0 * (∑ l : Fin m, (f l.succ - f l.castSucc) * ((m : ℝ) - l.1)) +
        f 0 * (∑ k : Fin m, (g k.succ - g k.castSucc) * ((m : ℝ) - k.1)) +
        ∑ k : Fin m, ∑ l : Fin m,
          (g k.succ - g k.castSucc) * (f l.succ - f l.castSucc) * rectSum W k l := by
  let Δg : Fin m → ℝ := fun k ↦ g k.succ - g k.castSucc
  let Δf : Fin m → ℝ := fun l ↦ f l.succ - f l.castSucc
  have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), g 0 * f 0 * W i j) =
      g 0 * f 0 * ((m : ℝ) + 1) := by
    simp only [← Finset.mul_sum, hrow, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      g 0 * (∑ l : Fin m, if l.1 < j.1 then Δf l else 0) * W i j) =
      g 0 * (∑ l : Fin m, Δf l * ((m : ℝ) - l.1)) := by
    rw [← sum_mul_mul_doublyStochastic_left_zero f W hcol, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h3 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (∑ k : Fin m, if k.1 < i.1 then Δg k else 0) * f 0 * W i j) =
      f 0 * (∑ k : Fin m, Δg k * ((m : ℝ) - k.1)) := by
    rw [Finset.sum_comm, ← sum_mul_mul_doublyStochastic_left_zero g Wᵀ (fun i ↦ hrow i),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [Matrix.transpose]; ring
  have h4 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      (∑ k : Fin m, if k.1 < i.1 then Δg k else 0) *
      (∑ l : Fin m, if l.1 < j.1 then Δf l else 0) * W i j) =
      ∑ k : Fin m, ∑ l : Fin m, Δg k * Δf l * rectSum W k l := by
    have hexp : ∀ i j : Fin (m + 1),
        (∑ k : Fin m, if k.1 < i.1 then Δg k else 0) *
        (∑ l : Fin m, if l.1 < j.1 then Δf l else 0) * W i j =
        ∑ k : Fin m, ∑ l : Fin m,
          if k.1 < i.1 ∧ l.1 < j.1 then Δg k * Δf l * W i j else 0 := fun i j ↦ by
      rw [Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        by_cases hk : k.1 < i.1 <;> by_cases hl : l.1 < j.1 <;> simp [hk, hl, mul_assoc]
    simp_rw [hexp]; rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i k ↦ ∑ l : Fin m, if k.1 < i.1 ∧ l.1 < _ then Δg k * Δf l * W i _ else 0)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i l ↦ if k.1 < i.1 ∧ l.1 < _ then Δg k * Δf l * W i _ else 0)]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [rectSum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hsplit : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), g i * f j * W i j) =
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), g 0 * f 0 * W i j) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        g 0 * (∑ l : Fin m, if l.1 < j.1 then Δf l else 0) * W i j) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∑ k : Fin m, if k.1 < i.1 then Δg k else 0) * f 0 * W i j) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        (∑ k : Fin m, if k.1 < i.1 then Δg k else 0) *
        (∑ l : Fin m, if l.1 < j.1 then Δf l else 0) * W i j) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [fin_succ_telescope g i, fin_succ_telescope f j]; ring
  rw [hsplit, h1, h2, h3, h4]

private lemma rectSum_one_sub_of_le {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i, ∑ j, W i j = 1) {k l : Fin m} (hlk : l.1 ≤ k.1) :
    rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k l - rectSum W k l =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ j.1 ≤ l.1 then W i j else 0 := by
  have h1 : rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k l =
      ∑ i : Fin (m + 1), if k.1 < i.1 then (1 : ℝ) else 0 := by
    simp only [rectSum, Matrix.one_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hki : k.1 < i.1
    · simp only [hki, true_and, ↓reduceIte]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        show (if l.1 < i.1 then if i = i then (1 : ℝ) else 0 else 0) = 1 by
          simp [lt_of_le_of_lt hlk hki],
        Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.ne_of_mem_erase hx).symm], add_zero]
    · simp [hki]
  have h2 : (∑ i : Fin (m + 1), if k.1 < i.1 then (1 : ℝ) else 0) =
      rectSum W k l +
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ j.1 ≤ l.1 then W i j else 0 := by
    simp only [rectSum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hki : k.1 < i.1
    · simp only [hki, true_and, ↓reduceIte, ← hrow i]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm
      by_cases hlj : l.1 < j.1 <;> simp [hlj, show (j.1 ≤ l.1) ↔ ¬ (l.1 < j.1) by omega]
    · simp [hki]
  linarith

private lemma rectSum_transpose {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (k l : Fin m) :
    rectSum Wᵀ l k = rectSum W k l := by
  rw [rectSum, rectSum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.transpose_apply, and_comm]

private lemma rectSum_one_sub_eq {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1) (k l : Fin m) :
    rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k l - rectSum W k l =
      if l.1 ≤ k.1 then
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ j.1 ≤ l.1 then W i j else 0
      else
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.1 ≤ k.1 ∧ l.1 < j.1 then W i j else 0 := by
  split_ifs with hlk
  · exact rectSum_one_sub_of_le W hrow hlk
  · have h := rectSum_one_sub_of_le Wᵀ hcol (show k.1 ≤ l.1 by omega)
    rw [rectSum_transpose, show rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) l k =
      rectSum 1 k l by simpa only [Matrix.transpose_one] using rectSum_transpose 1 k l] at h
    rw [h, Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      simp only [Matrix.transpose_apply, and_comm]

private lemma sum_upperRight_eq_sum_lowerLeft {m : ℕ} (W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hrow : ∀ i, ∑ j, W i j = 1) (hcol : ∀ j, ∑ i, W i j = 1) (k : Fin m) :
    (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.1 ≤ k.1 ∧ k.1 < j.1 then W i j else 0) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ j.1 ≤ k.1 then W i j else 0 := by
  have h1 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ k.1 < j.1 then W i j else 0) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ j.1 ≤ k.1 then W i j else 0) =
      ∑ i : Fin (m + 1), if k.1 < i.1 then (1 : ℝ) else 0 := by
    simp only [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hki : k.1 < i.1
    · simp only [hki, true_and, ↓reduceIte, ← hrow i]; exact Finset.sum_congr rfl fun j _ ↦ by
        by_cases hkj : k.1 < j.1 <;> simp [hkj, show j.1 ≤ k.1 ↔ ¬ k.1 < j.1 by omega]
    · simp [hki]
  have h2 : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if k.1 < i.1 ∧ k.1 < j.1 then W i j else 0) +
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.1 ≤ k.1 ∧ k.1 < j.1 then W i j else 0) =
      ∑ j : Fin (m + 1), if k.1 < j.1 then (1 : ℝ) else 0 := by
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun i j ↦ if i.1 ≤ k.1 ∧ k.1 < j.1 then W i j else 0), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
    by_cases hkj : k.1 < j.1
    · simp only [hkj, and_true, ↓reduceIte, ← hcol j]; exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hki : k.1 < i.1 <;> simp [hki, show i.1 ≤ k.1 ↔ ¬ k.1 < i.1 by omega]
    · simp [hkj]
  linarith

/-- **Fundamental orthogonal trace rearrangement inequality and equality characterization**:
for non-decreasing `f, g : Fin p → ℝ` and an orthogonal matrix `V`,
`(V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace ≤ ∑ i, f i * g i`, with equality if and
only if `IsRearrangementAligned f g V`. -/
theorem trace_orthogonal_diag_rearrangement {p : ℕ} {f g : Fin p → ℝ}
    (hf : Monotone f) (hg : Monotone g) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace ≤ ∑ i : Fin p, f i * g i ∧
      ((V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace = ∑ i : Fin p, f i * g i ↔
        IsRearrangementAligned f g V) := by
  rcases p with _ | m
  · exact ⟨by simp, ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ by simp⟩⟩
  · have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hV
    have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin (m + 1)) ℝ).mp hV
    let W : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun i j ↦ V i j ^ 2
    have hWnn : ∀ i j, 0 ≤ W i j := fun i j ↦ sq_nonneg (V i j)
    have hWrow : ∀ i, ∑ j, W i j = 1 := fun i ↦ by
      simpa only [W, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq,
        Matrix.one_apply_eq] using congrFun (congrFun hVV i) i
    have hWcol : ∀ j, ∑ i, W i j = 1 := fun j ↦ by
      simpa only [W, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, ← sq,
        Matrix.one_apply_eq] using congrFun (congrFun hV'V j) j
    have hone_row : ∀ i : Fin (m + 1),
        ∑ j : Fin (m + 1), (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j = 1 :=
      fun _ ↦ by simp [Matrix.one_apply]
    have htrW : (V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), g i * f j * W i j := by
      rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.transpose_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, W, Matrix.of_apply]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have htr1 : (∑ i : Fin (m + 1), f i * g i) =
        ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          g i * f j * (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.one_apply, mul_comm]
    have hdiff : (∑ i : Fin (m + 1), f i * g i) -
        (V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace =
        ∑ k : Fin m, ∑ l : Fin m,
          (g k.succ - g k.castSucc) * (f l.succ - f l.castSucc) *
            (rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k l - rectSum W k l) := by
      rw [htrW, htr1, sum_mul_mul_doublyStochastic_eq f g 1 hone_row
          (fun _ ↦ by simp [Matrix.one_apply]),
        sum_mul_mul_doublyStochastic_eq f g W hWrow hWcol,
        show ∀ A B C S₁ S₂ : ℝ, (A + B + C + S₁) - (A + B + C + S₂) = S₁ - S₂ by intros; ring,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm_nn : ∀ k l : Fin m,
        0 ≤ (g k.succ - g k.castSucc) * (f l.succ - f l.castSucc) *
          (rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k l - rectSum W k l) := fun k l ↦ by
      refine mul_nonneg (mul_nonneg (sub_nonneg.mpr (hg (Fin.castSucc_le_succ k)))
        (sub_nonneg.mpr (hf (Fin.castSucc_le_succ l)))) ?_
      rw [rectSum_one_sub_eq W hWrow hWcol k l]
      split_ifs <;> exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> simp [hWnn i j]
    refine ⟨sub_nonneg.mp (hdiff ▸ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun l _ ↦ hterm_nn k l), ?_⟩
    rw [eq_comm, ← sub_eq_zero, hdiff,
      Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦ hterm_nn k l]
    simp only [Finset.mem_univ, forall_true_left]
    have hsum_zero_iff : ∀ P : Fin (m + 1) → Fin (m + 1) → Prop, [DecidableRel P] →
        ((∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if P i j then W i j else 0) = 0 ↔
          ∀ i j, P i j → V i j = 0) := fun P _ ↦ by
      rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by
        split_ifs <;> simp [hWnn]]
      refine ⟨fun h i j hij ↦ ?_, fun h i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        split_ifs with hp <;> simp [hp, W, h]⟩
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by split_ifs <;> simp [hWnn]).mp
        (h i (Finset.mem_univ i)) j (Finset.mem_univ j)
      simpa only [hij, ↓reduceIte, W, Matrix.of_apply, sq_eq_zero_iff] using hi
    have hterm_zero : ∀ k l : Fin m,
        (g k.succ - g k.castSucc) * (f l.succ - f l.castSucc) *
          (rectSum (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) k l - rectSum W k l) = 0 ↔
        (g k.castSucc = g k.succ ∨ f l.castSucc = f l.succ ∨
          (if l.1 ≤ k.1 then ∀ i j : Fin (m + 1), k.1 < i.1 → j.1 ≤ l.1 → V i j = 0
           else ∀ i j : Fin (m + 1), i.1 ≤ k.1 → l.1 < j.1 → V i j = 0)) := fun k l ↦ by
      rw [mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, eq_comm (a := g k.succ),
        eq_comm (a := f l.succ), rectSum_one_sub_eq W hWrow hWcol k l]
      rcases le_or_gt l.1 k.1 with hlk | hkl
      · simp only [hlk, ↓reduceIte,
          hsum_zero_iff fun i j ↦ k.1 < i.1 ∧ j.1 ≤ l.1, and_imp, or_assoc]
      · simp only [show ¬ (l.1 ≤ k.1) by omega, ↓reduceIte,
          hsum_zero_iff fun i j ↦ i.1 ≤ k.1 ∧ l.1 < j.1, and_imp, or_assoc]
    simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ hterm_nn _ l,
      Finset.mem_univ, forall_true_left, hterm_zero]
    refine ⟨fun h i j hij a a' b b' ha hb hab ↦ ?_, fun h k l ↦ ?_⟩
    · let ka : Fin m := ⟨a.1, by omega⟩; let lb : Fin m := ⟨b.1, by omega⟩
      rw [show a = ka.castSucc from Fin.ext rfl, show a' = ka.succ from Fin.ext ha,
        show b = lb.castSucc from Fin.ext rfl, show b' = lb.succ from Fin.ext hb]
      have hab' := h ka lb
      rcases hab with ⟨hia, hab_le, hbj⟩ | ⟨hjb, hba_le, hai⟩
      · rcases eq_or_lt_of_le hab_le with h_eq | h_lt
        · rw [show lb = ka from Fin.ext h_eq.symm] at hab' ⊢
          simp only [le_rfl, ↓reduceIte] at hab'
          rcases hab' with hya | hxb | hv
          · exact Or.inl hya
          · exact Or.inr hxb
          · have hup : ∀ i' j' : Fin (m + 1), i'.1 ≤ ka.1 ∧ ka.1 < j'.1 → V i' j' = 0 := by
              rw [← hsum_zero_iff (fun i' j' ↦ i'.1 ≤ ka.1 ∧ ka.1 < j'.1),
                sum_upperRight_eq_sum_lowerLeft W hWrow hWcol ka,
                hsum_zero_iff (fun i' j' ↦ ka.1 < i'.1 ∧ j'.1 ≤ ka.1)]
              exact fun i' j' hij' ↦ hv i' j' hij'.1 hij'.2
            exact absurd (hup i j ⟨hia, by simp only [ka]; omega⟩) hij
        · simp only [show ¬ (lb.1 ≤ ka.1) by simp only [ka, lb]; omega, ↓reduceIte] at hab'
          exact hab'.elim Or.inl fun h' ↦ h'.elim Or.inr fun hv ↦ absurd (hv i j hia hbj) hij
      · simp only [show lb.1 ≤ ka.1 from hba_le, ↓reduceIte] at hab'
        exact hab'.elim Or.inl fun h' ↦ h'.elim Or.inr fun hv ↦ absurd (hv i j hai hjb) hij
    · split_ifs with hlk
      · by_cases hv : ∀ i j : Fin (m + 1), k.1 < i.1 → j.1 ≤ l.1 → V i j = 0
        · exact Or.inr (Or.inr hv)
        · push Not at hv; obtain ⟨i, j, hki, hjl, hij⟩ := hv
          exact (h i j hij k.castSucc k.succ l.castSucc l.succ rfl rfl
            (Or.inr ⟨hjl, hlk, hki⟩)).elim Or.inl (Or.inr ∘ Or.inl)
      · by_cases hv : ∀ i j : Fin (m + 1), i.1 ≤ k.1 → l.1 < j.1 → V i j = 0
        · exact Or.inr (Or.inr hv)
        · push Not at hv; obtain ⟨i, j, hik, hlj, hij⟩ := hv
          have hkl' : k.castSucc.1 ≤ l.castSucc.1 := by
            simp only [Fin.val_castSucc]; omega
          exact (h i j hij k.castSucc k.succ l.castSucc l.succ rfl rfl
            (Or.inl ⟨hik, hkl', hlj⟩)).elim Or.inl (Or.inr ∘ Or.inl)

private lemma exists_jump_between {m : ℕ} {z : Fin (m + 1) → ℝ} (hz : Monotone z)
    {i j : Fin (m + 1)} (hlt : z i < z j) :
    ∃ a : Fin m, i.1 ≤ a.1 ∧ a.1 < j.1 ∧ z a.castSucc < z a.succ := by
  have hij : i.1 < j.1 := by by_contra! hji; exact not_le_of_gt hlt (hz (Fin.le_def.mpr hji))
  by_contra! hno
  have hle : ∀ d : ℕ, (hd : i.1 + d ≤ j.1) → z ⟨i.1 + d, by omega⟩ ≤ z i := by
    intro d
    induction d with
    | zero => exact fun _ ↦ le_rfl
    | succ d ih =>
      intro hd
      have hs : (⟨i.1 + d, by omega⟩ : Fin m).succ = ⟨i.1 + (d + 1), by omega⟩ :=
        Fin.ext (by simp [Nat.add_assoc])
      have hc : (⟨i.1 + d, by omega⟩ : Fin m).castSucc = ⟨i.1 + d, by omega⟩ := rfl
      have hstep := hno ⟨i.1 + d, by omega⟩ (by simp) (by simp; omega)
      rw [hs, hc] at hstep
      exact hstep.trans (ih (by omega))
  exact not_le_of_gt hlt
    ((show (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin (m + 1)) = j from Fin.ext (by simp; omega)) ▸
      hle (j.1 - i.1) (by omega))

/-- Jump-alignment forces `V * Matrix.diagonal x * Vᵀ` to commute with `Matrix.diagonal y`. -/
theorem commute_conj_diagonal_of_isRearrangementAligned {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (halign : IsRearrangementAligned x y V) :
    (V * Matrix.diagonal x * Vᵀ) * Matrix.diagonal y =
      Matrix.diagonal y * (V * Matrix.diagonal x * Vᵀ) := by
  rcases p with _ | m
  · ext i; exact Fin.elim0 i
  · have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hV
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := V * Matrix.diagonal x * Vᵀ
    have hM_entry : ∀ i j, M i j = ∑ r : Fin (m + 1), V i r * x r * V j r := fun i j ↦ by
      dsimp only [M]; rw [Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    have hMsym : ∀ i j, M i j = M j i := fun i j ↦ by
      rw [hM_entry, hM_entry]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hoff : ∀ i j : Fin (m + 1), i < j → y i < y j → M i j = 0 := fun i j hij hyij ↦ by
      obtain ⟨a, hia, haj, hya⟩ := exists_jump_between hy hyij
      have hconst : ∀ r : Fin (m + 1), V i r * x r * V j r = x a.castSucc * (V i r * V j r) :=
          fun r ↦ by
        rcases le_or_gt r.1 a.1 with hra | har
        · by_cases hjr : V j r = 0
          · simp [hjr]
          · have hfx : x r = x a.castSucc := by
              by_contra! hne
              obtain ⟨b, hrb, hba, hxb⟩ := exists_jump_between hx
                (lt_of_le_of_ne (hx (Fin.le_def.mpr hra)) hne)
              exact (halign j r hjr a.castSucc a.succ b.castSucc b.succ rfl rfl
                (Or.inr ⟨hrb, Nat.le_of_lt (by simpa only [Fin.val_castSucc] using hba), haj⟩)).elim
                hya.ne hxb.ne
            rw [hfx]; ring
        · by_cases hir : V i r = 0
          · simp [hir]
          · have hfx : x r = x a.castSucc := by
              by_contra! hne
              obtain ⟨b, hab, hbr, hxb⟩ := exists_jump_between hx
                (lt_of_le_of_ne (hx (Fin.le_def.mpr (by simp only [Fin.val_castSucc]; omega)))
                  hne.symm)
              exact (halign i r hir a.castSucc a.succ b.castSucc b.succ rfl rfl
                (Or.inl ⟨hia, by simpa only [Fin.val_castSucc] using hab, hbr⟩)).elim hya.ne hxb.ne
            rw [hfx]; ring
      rw [hM_entry]; simp_rw [hconst, ← Finset.mul_sum]
      have hVVij : (∑ r : Fin (m + 1), V i r * V j r) = 0 := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hij.ne] using
          congrFun (congrFun hVV i) j
      rw [hVVij, mul_zero]
    ext i j; change (M * Matrix.diagonal y) i j = (Matrix.diagonal y * M) i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases eq_or_lt_of_le (hy hij.le) with hy_eq | hy_lt
      · rw [hy_eq, mul_comm]
      · rw [hoff i j hij hy_lt, zero_mul, mul_zero]
    · rw [mul_comm]
    · rcases eq_or_lt_of_le (hy hji.le) with hy_eq | hy_lt
      · rw [hy_eq, mul_comm]
      · rw [hMsym i j, hoff j i hji hy_lt, zero_mul, mul_zero]

/-- Equality in the orthogonal trace rearrangement inequality forces `V * Matrix.diagonal x * Vᵀ`
to commute with `Matrix.diagonal y`. -/
theorem rearrange_eq_imp_comm {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) (halign : IsRearrangementAligned x y V) :
    Commute (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) :=
  commute_conj_diagonal_of_isRearrangementAligned hx hy hV halign

/-- When `y` has strictly increasing entries, `IsRearrangementAligned x y V` reduces to the
literal equality `V * Matrix.diagonal x * Vᵀ = Matrix.diagonal x`. -/
theorem isRearrangementAligned_iff_eq_of_strictMono_right {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : StrictMono y) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    IsRearrangementAligned x y V ↔ V * Matrix.diagonal x * Vᵀ = Matrix.diagonal x := by
  refine ⟨fun halign ↦ ?_, fun heq ↦ ?_⟩
  · rcases p with _ | m
    · ext i; exact Fin.elim0 i
    · have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin (m + 1)) ℝ).mp hV
      have hconst : ∀ r k : Fin (m + 1), V r k ≠ 0 → x k = x r := fun r k hrk ↦ by
        rcases lt_trichotomy (x r) (x k) with hlt | heq | hlt
        · obtain ⟨b, hrb, hbk, hxb⟩ := exists_jump_between hx hlt
          exact (halign r k hrk b.castSucc b.succ b.castSucc b.succ rfl rfl
            (Or.inl ⟨hrb, le_rfl, hbk⟩)).elim (fun hyb ↦ absurd hyb (hy Fin.castSucc_lt_succ).ne)
            (fun hxb' ↦ absurd hxb' hxb.ne)
        · exact heq.symm
        · obtain ⟨b, hkb, hbr, hxb⟩ := exists_jump_between hx hlt
          exact (halign r k hrk b.castSucc b.succ b.castSucc b.succ rfl rfl
            (Or.inr ⟨hkb, le_rfl, hbr⟩)).elim (fun hyb ↦ absurd hyb (hy Fin.castSucc_lt_succ).ne)
            (fun hxb' ↦ absurd hxb' hxb.ne)
      ext i j; rw [Matrix.mul_apply]
      have hterm : ∀ k : Fin (m + 1),
          (V * Matrix.diagonal x) i k * Vᵀ k j = x i * (V i k * V j k) := fun k ↦ by
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        by_cases hik : V i k = 0
        · simp [hik]
        · rw [hconst i k hik]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hij_sum : (∑ k : Fin (m + 1), V i k * V j k) =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j := by
        simpa only [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun hVV i) j
      rw [hij_sum]; by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  · rw [← (trace_orthogonal_diag_rearrangement hx hy.monotone hV).2, heq,
      Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]

private lemma isRearrangementAligned_iff_of_injOn {p : ℕ} {x y : Fin p → ℝ}
    {φ ψ : ℝ → ℝ} (hφ : ∀ i j, φ (x i) = φ (x j) → x i = x j)
    (hψ : ∀ i j, ψ (y i) = ψ (y j) → y i = y j) {V : Matrix (Fin p) (Fin p) ℝ} :
    IsRearrangementAligned (φ ∘ x) (ψ ∘ y) V ↔ IsRearrangementAligned x y V :=
  ⟨fun h i j hij a a' b b' ha hb hab ↦
    (h i j hij a a' b b' ha hb hab).elim (Or.inl ∘ hψ a a') (Or.inr ∘ hφ b b'),
   fun h i j hij a a' b b' ha hb hab ↦
    (h i j hij a a' b b' ha hb hab).elim (Or.inl ∘ congrArg ψ) (Or.inr ∘ congrArg φ)⟩

private lemma trace_antitone_diag_rearrangement {p : ℕ} {f g : Fin p → ℝ}
    (hf : Monotone f) (hg : Antitone g) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    ∑ i : Fin p, f i * g i ≤ (V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace ∧
      ((V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace = ∑ i : Fin p, f i * g i ↔
        IsRearrangementAligned f (fun i ↦ -g i) V) := by
  have hg' : Monotone (fun i ↦ -g i) := fun _ _ hij ↦ neg_le_neg (hg hij)
  obtain ⟨hle, heq⟩ := trace_orthogonal_diag_rearrangement hf hg' hV
  have htr_neg : (V * Matrix.diagonal f * Vᵀ * Matrix.diagonal (fun i ↦ -g i)).trace =
      -(V * Matrix.diagonal f * Vᵀ * Matrix.diagonal g).trace := by
    have hdiag : Matrix.diagonal (fun i ↦ -g i) = -Matrix.diagonal g := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_neg, Matrix.trace_neg]
  have hsum_neg : (∑ i : Fin p, f i * (-g i)) = -∑ i : Fin p, f i * g i := by
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [htr_neg, hsum_neg] at hle heq
  exact ⟨neg_le_neg_iff.mp hle, by rw [← neg_inj]; exact heq⟩

/-! ### 2. Table 3 Scalar Decomposition -/

/-- Univariate summand `h₁` from Table 3. -/
def rearrangeH1 (k : DivergenceKind) (t : ℝ) : ℝ :=
  match k with
  | .kl | .inverseStein => -(1 / 4 : ℝ)
  | .wasserstein => t
  | .fisherRao => 0
  | .symmStein => -(1 / 2 : ℝ)
  | .quadratic => t ^ 2
  | .weightedQuadratic => -2 * t

/-- Univariate summand `h₂` from Table 3. -/
def rearrangeH2 (k : DivergenceKind) (t : ℝ) : ℝ :=
  match k with
  | .kl | .inverseStein => -(1 / 4 : ℝ)
  | .wasserstein | .weightedQuadratic => t
  | .fisherRao => 0
  | .symmStein => -(1 / 2 : ℝ)
  | .quadratic => t ^ 2

/-- Inner spectral map `g₁` from Table 3. -/
def rearrangeG1 (k : DivergenceKind) (t : ℝ) : ℝ :=
  match k with | .weightedQuadratic => t ^ 2 | _ => t

/-- Outer congruence map `g₂` from Table 3. -/
def rearrangeG2 (k : DivergenceKind) (t : ℝ) : ℝ :=
  match k with | .wasserstein | .quadratic => t | _ => 1 / t

/-- Spectral trace function `f` from Table 3. -/
def rearrangeF (k : DivergenceKind) (t : ℝ) : ℝ :=
  match k with
  | .kl => (1 / 2 : ℝ) * (t - Real.log t)
  | .wasserstein => -2 * Real.sqrt t
  | .fisherRao => Real.log t ^ 2
  | .inverseStein => (1 / 2 : ℝ) * (1 / t + Real.log t)
  | .symmStein => (1 / 2 : ℝ) * (t + 1 / t)
  | .quadratic => -2 * t
  | .weightedQuadratic => t

/-- Scalar verification of Equation (32) and Table 3. -/
theorem genDiv_eq_rearrange_table (k : DivergenceKind) {a b : ℝ}
    (hdom : genDivDomain k a b) (hb : 0 < b) :
    genDiv k a b = ((rearrangeH1 k a + rearrangeH2 k b +
      rearrangeF k (rearrangeG1 k a * rearrangeG2 k (Real.sqrt b) ^ 2) : ℝ) : WithTop ℝ) := by
  have hsq : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  have hinv : (1 / Real.sqrt b) ^ 2 = b⁻¹ := by rw [div_pow, one_pow, hsq, one_div]
  cases k <;> simp only [genDivDomain_kl, genDivDomain_wasserstein, genDivDomain_fisherRao,
    genDivDomain_inverseStein, genDivDomain_symmStein, genDivDomain_quadratic,
    genDivDomain_weightedQuadratic] at hdom
  · rw [genDiv_kl hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hinv,
      ← div_eq_mul_inv]; ring
  · rw [genDiv_wasserstein hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hsq]; ring
  · rw [genDiv_fisherRao hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hinv,
      ← div_eq_mul_inv]; ring
  · rw [genDiv_inverseStein hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hinv,
      ← div_eq_mul_inv, one_div_div]
    rw [Real.log_div hdom.1.ne' hdom.2.ne', Real.log_div hdom.2.ne' hdom.1.ne']; ring
  · rw [genDiv_symmStein hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hinv,
      ← div_eq_mul_inv, one_div_div]; ring
  · rw [genDiv_quadratic hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hsq]; ring
  · rw [genDiv_weightedQuadratic hdom.1 hdom.2]; congr 1
    simp only [rearrangeH1, rearrangeH2, rearrangeG1, rearrangeG2, rearrangeF, hinv]
    field_simp [hb.ne']; ring

/-! ### 3. Spectral Rearrangement for All Seven Covariance Divergences -/

section DivergenceHelpers

private lemma inv_diagonal_pos {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) :=
  Matrix.inv_eq_right_inv <| Matrix.ext fun i j ↦ by
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hd i).ne']
    · simp [hij]

private lemma cfc_sqrt_diagonal_nonneg' {p : ℕ} {d : Fin p → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_rpow]
  simpa only [RCLike.ofReal_real_eq_id, Function.comp_def, id_eq, ← Real.sqrt_eq_rpow] using
    Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) hd (1 / 2 : ℝ)

private lemma posSemidef_conj_orth_iff {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).PosSemidef ↔ X.PosSemidef := by
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hcancel : Vᵀ * (V * X * Vᵀ) * V = X := by
      calc Vᵀ * (V * X * Vᵀ) * V = (Vᵀ * V) * X * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, hcancel]
      using h.mul_mul_conjTranspose_same Vᵀ
  · simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.mul_mul_conjTranspose_same V

private lemma posDef_conj_orth_iff {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).PosDef ↔ X.PosDef := by
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  have huV : IsUnit V := ⟨⟨V, Vᵀ, hVV, hV'V⟩, rfl⟩
  have huVt : IsUnit Vᵀ := ⟨⟨Vᵀ, V, hV'V, hVV⟩, rfl⟩
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit huV)
    have hcancel : Vᴴ * (V * X * Vᵀ) * V = X := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      calc Vᵀ * (V * X * Vᵀ) * V = (Vᵀ * V) * X * (Vᵀ * V) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [hV'V, Matrix.one_mul, Matrix.mul_one]
    rwa [hcancel] at h1
  · have h1 := h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit huVt)
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h1

private lemma matrixDivDomain_conj_left {p : ℕ} (k : DivergenceKind)
    (X Y : Matrix (Fin p) (Fin p) ℝ) {V : Matrix (Fin p) (Fin p) ℝ}
    (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    matrixDivDomain k (V * X * Vᵀ) Y ↔ matrixDivDomain k X Y := by
  cases k <;> simp only [matrixDivDomain_kl, matrixDivDomain_wasserstein,
    matrixDivDomain_fisherRao, matrixDivDomain_inverseStein, matrixDivDomain_symmStein,
    matrixDivDomain_quadratic, matrixDivDomain_weightedQuadratic]
  all_goals
    first
    | exact and_congr_left' (posDef_conj_orth_iff X hV)
    | exact and_congr_left' (posSemidef_conj_orth_iff X hV)

private lemma det_conj_orth {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).det = X.det := by
  have hVV : V.det * Vᵀ.det = 1 := by
    rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hVV, one_mul]

private lemma trace_conj_orth {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ).trace = X.trace := by
  rw [Matrix.trace_mul_cycle, (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV, Matrix.one_mul]

private lemma inv_conj_orth {p : ℕ} (X : Matrix (Fin p) (Fin p) ℝ)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (V * X * Vᵀ)⁻¹ = V * X⁻¹ * Vᵀ := by
  have hVi : V⁻¹ = Vᵀ := Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV)
  have hVti : (Vᵀ)⁻¹ = V :=
    Matrix.inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV)
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, hVi, hVti, Matrix.mul_assoc]

private lemma kl_trace_rearrange {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hy_pos : ∀ i, 0 < y i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    ((Matrix.diagonal y)⁻¹ * Matrix.diagonal x).trace ≤
      ((Matrix.diagonal y)⁻¹ * (V * Matrix.diagonal x * Vᵀ)).trace ∧
      (((Matrix.diagonal y)⁻¹ * (V * Matrix.diagonal x * Vᵀ)).trace =
        ((Matrix.diagonal y)⁻¹ * Matrix.diagonal x).trace ↔ IsRearrangementAligned x y V) := by
  obtain ⟨hle, heq⟩ := trace_antitone_diag_rearrangement hx
    (fun _ _ hij ↦ (inv_le_inv₀ (hy_pos _) (hy_pos _)).mpr (hy hij)) hV
  have hlhs : ((Matrix.diagonal y)⁻¹ * Matrix.diagonal x).trace = ∑ i, x i * (y i)⁻¹ := by
    rw [inv_diagonal_pos hy_pos, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hrhs : ((Matrix.diagonal y)⁻¹ * (V * Matrix.diagonal x * Vᵀ)).trace =
      (V * Matrix.diagonal x * Vᵀ * Matrix.diagonal (fun i ↦ (y i)⁻¹)).trace := by
    rw [Matrix.trace_mul_comm, inv_diagonal_pos hy_pos]
  rw [hlhs, hrhs]; exact ⟨hle, heq.trans (isRearrangementAligned_iff_of_injOn (φ := id)
    (ψ := fun t ↦ -t⁻¹) (fun _ _ h ↦ h) (fun _ _ h ↦ inv_inj.mp (neg_inj.mp h)))⟩

private lemma invStein_trace_rearrange {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hx_pos : ∀ i, 0 < x i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    ((Matrix.diagonal x)⁻¹ * Matrix.diagonal y).trace ≤
      ((V * Matrix.diagonal x * Vᵀ)⁻¹ * Matrix.diagonal y).trace ∧
      (((V * Matrix.diagonal x * Vᵀ)⁻¹ * Matrix.diagonal y).trace =
        ((Matrix.diagonal x)⁻¹ * Matrix.diagonal y).trace ↔ IsRearrangementAligned x y V) := by
  obtain ⟨hle, heq⟩ := trace_orthogonal_diag_rearrangement
    (fun _ _ hij ↦ neg_le_neg ((inv_le_inv₀ (hx_pos _) (hx_pos _)).mpr (hx hij))) hy hV
  have hlhs : ((Matrix.diagonal x)⁻¹ * Matrix.diagonal y).trace = ∑ i, (x i)⁻¹ * y i := by
    rw [inv_diagonal_pos hx_pos, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hdiag_neg : Matrix.diagonal (fun i ↦ -(x i)⁻¹) = -Matrix.diagonal (fun i ↦ (x i)⁻¹) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hrhs : (V * Matrix.diagonal (fun i ↦ -(x i)⁻¹) * Vᵀ * Matrix.diagonal y).trace =
      -((V * Matrix.diagonal x * Vᵀ)⁻¹ * Matrix.diagonal y).trace := by
    rw [inv_conj_orth _ hV, inv_diagonal_pos hx_pos, hdiag_neg, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg]
  have hsum : (∑ i, -(x i)⁻¹ * y i) = -∑ i, (x i)⁻¹ * y i := by
    simp_rw [neg_mul, Finset.sum_neg_distrib]
  rw [hrhs, hsum] at hle heq; rw [hlhs]
  exact ⟨neg_le_neg_iff.mp hle, (neg_inj.symm.trans heq).trans
    (isRearrangementAligned_iff_of_injOn (φ := fun t ↦ -t⁻¹) (ψ := id)
      (fun _ _ h ↦ inv_inj.mp (neg_inj.mp h)) (fun _ _ h ↦ h))⟩

private lemma wasserstein_trace_rearrange {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    (CFC.sqrt (CFC.sqrt (Matrix.diagonal y) * (V * Matrix.diagonal x * Vᵀ) *
        CFC.sqrt (Matrix.diagonal y))).trace ≤
      (CFC.sqrt (CFC.sqrt (Matrix.diagonal y) * Matrix.diagonal x *
        CFC.sqrt (Matrix.diagonal y))).trace ∧
      ((CFC.sqrt (CFC.sqrt (Matrix.diagonal y) * (V * Matrix.diagonal x * Vᵀ) *
          CFC.sqrt (Matrix.diagonal y))).trace =
        (CFC.sqrt (CFC.sqrt (Matrix.diagonal y) * Matrix.diagonal x *
          CFC.sqrt (Matrix.diagonal y))).trace ↔ IsRearrangementAligned x y V) := by
  let a : Fin p → ℝ := fun i ↦ Real.sqrt (x i); let b : Fin p → ℝ := fun i ↦ Real.sqrt (y i)
  have ha : Monotone a := fun _ _ hij ↦ Real.sqrt_le_sqrt (hx hij)
  have hb : Monotone b := fun _ _ hij ↦ Real.sqrt_le_sqrt (hy hij)
  let A := Matrix.diagonal a; let B := Matrix.diagonal b; let C := A * Vᵀ * B
  have hAA : A * A = Matrix.diagonal x := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; funext i; exact Real.mul_self_sqrt (hx0 i)
  have hsqrtY : CFC.sqrt (Matrix.diagonal y) = B := cfc_sqrt_diagonal_nonneg' hy0
  have hCtC : Cᵀ * C = CFC.sqrt (Matrix.diagonal y) * (V * Matrix.diagonal x * Vᵀ) *
      CFC.sqrt (Matrix.diagonal y) := by
    rw [hsqrtY]
    calc (A * Vᵀ * B)ᵀ * (A * Vᵀ * B) = Bᵀ * V * (Aᵀ * A) * Vᵀ * B := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = B * (V * Matrix.diagonal x * Vᵀ) * B := by
          rw [show Bᵀ = B from Matrix.diagonal_transpose b,
            show Aᵀ = A from Matrix.diagonal_transpose a, hAA]
          simp only [Matrix.mul_assoc]
  have hlhs : (CFC.sqrt (CFC.sqrt (Matrix.diagonal y) * (V * Matrix.diagonal x * Vᵀ) *
      CFC.sqrt (Matrix.diagonal y))).trace = Matrix.nuclearNorm C := by
    rw [← hCtC, ← Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self]
  have hrhs : (CFC.sqrt (CFC.sqrt (Matrix.diagonal y) * Matrix.diagonal x *
      CFC.sqrt (Matrix.diagonal y))).trace = ∑ i, a i * b i := by
    rw [hsqrtY, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      show (fun i ↦ b i * x i * b i) = fun i ↦ x i * y i from funext fun i ↦ by
        dsimp [b]; rw [mul_right_comm, Real.mul_self_sqrt (hy0 i), mul_comm],
      cfc_sqrt_diagonal_nonneg' (fun i ↦ mul_nonneg (hx0 i) (hy0 i)), Matrix.trace_diagonal]
    exact Finset.sum_congr rfl fun i _ ↦ Real.sqrt_mul (hx0 i) (y i)
  rw [hlhs, hrhs]
  obtain ⟨U, hU'U, hUmem⟩ := Matrix.exists_orthogonal_mem_traceMaximizerSet C
  have hU_orth : U ∈ Matrix.orthogonalGroup (Fin p) ℝ := ⟨hU'U, mul_eq_one_comm.mp hU'U⟩
  have hCU : (C * U).trace = Matrix.nuclearNorm C := (Matrix.mem_traceMaximizerSet_iff.mp hUmem).2
  have hquad_tr : ∀ W : Matrix (Fin p) (Fin p) ℝ,
      (W * A * Wᵀ * B).trace = ∑ j, ∑ i, a j * b i * W i j ^ 2 := fun W ↦ by
    rw [Matrix.trace, Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [A, B]; rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_diagonal, Matrix.transpose_apply]; ring
  have h2CU : 2 * (C * U).trace ≤ (U * A * Uᵀ * B).trace + (V * A * Vᵀ * B).trace := by
    have hCU_sum : 2 * (C * U).trace = ∑ j, ∑ i, a j * b i * (2 * (U i j * V i j)) := by
      rw [Matrix.trace, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        dsimp only [C, A, B]; rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
        ring
    rw [hCU_sum, hquad_tr U, hquad_tr V, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    nlinarith [mul_nonneg (Real.sqrt_nonneg (x j)) (Real.sqrt_nonneg (y i)),
      sq_nonneg (U i j - V i j)]
  obtain ⟨hU_rearr, _⟩ := trace_orthogonal_diag_rearrangement ha hb hU_orth
  obtain ⟨hV_rearr, hV_eq⟩ := trace_orthogonal_diag_rearrangement ha hb hV
  have hnuc_le : Matrix.nuclearNorm C ≤ ∑ i, a i * b i := by linarith
  have hinj_ab : IsRearrangementAligned a b V ↔ IsRearrangementAligned x y V :=
    isRearrangementAligned_iff_of_injOn (φ := Real.sqrt) (ψ := Real.sqrt)
      (fun i j h ↦ (Real.sqrt_inj (hx0 i) (hx0 j)).mp h)
      (fun i j h ↦ (Real.sqrt_inj (hy0 i) (hy0 j)).mp h)
  refine ⟨hnuc_le, ⟨fun heq ↦ hinj_ab.mp (hV_eq.mp (by linarith)), fun halign ↦ ?_⟩⟩
  have hV_tr_eq : (V * A * Vᵀ * B).trace = ∑ i, a i * b i := hV_eq.mpr (hinj_ab.mpr halign)
  have hCV_eq : (C * V).trace = (V * A * Vᵀ * B).trace := by
    dsimp only [C]; rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  open scoped Matrix.Norms.L2Operator in
  have hV_op : ‖V‖ ≤ 1 := by
    rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV, sub_self]
    exact Matrix.PosSemidef.zero
  have habs := Matrix.abs_trace_mul_le_nuclearNorm_of_opNorm_le_one (C := C) hV_op
  rw [hCV_eq, hV_tr_eq] at habs
  exact le_antisymm hnuc_le ((le_abs_self _).trans habs)

private lemma fisherRao_rearrange {p : ℕ} {x y : Fin p → ℝ}
    (hx : Monotone x) (hy : Monotone y) (hx_pos : ∀ i, 0 < x i) (hy_pos : ∀ i, 0 < y i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    Matrix.forstnerDistSq (Matrix.diagonal y) (Matrix.diagonal x) ≤
      Matrix.forstnerDistSq (Matrix.diagonal y) (V * Matrix.diagonal x * Vᵀ) ∧
      (Matrix.forstnerDistSq (Matrix.diagonal y) (V * Matrix.diagonal x * Vᵀ) =
        Matrix.forstnerDistSq (Matrix.diagonal y) (Matrix.diagonal x) ↔
        IsRearrangementAligned x y V) := by
  open scoped Matrix.Norms.L2Operator in
  let _ : NormedAlgebra ℝ (Matrix (Fin p) (Fin p) ℝ) := Matrix.l2OpNormedAlgebraReal
  have hVV : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hV
  have hV'V : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV
  let X := Matrix.diagonal x; let Y := Matrix.diagonal y; let M := V * X * Vᵀ
  have hX_pd : X.PosDef := Matrix.posDef_diagonal_iff.mpr hx_pos
  have hY_pd : Y.PosDef := Matrix.posDef_diagonal_iff.mpr hy_pos
  have hM_pd : M.PosDef := (posDef_conj_orth_iff X hV).mpr hX_pd
  let P : Matrix.PosDefMatrix (Fin p) := ⟨M, hM_pd⟩
  let Q : Matrix.PosDefMatrix (Fin p) := ⟨Y, hY_pd⟩
  let lx : Fin p → ℝ := fun i ↦ Real.log (x i); let ly : Fin p → ℝ := fun i ↦ Real.log (y i)
  have hlx : Monotone lx := fun _ _ hij ↦ Real.log_le_log (hx_pos _) (hx hij)
  have hly : Monotone ly := fun _ _ hij ↦ Real.log_le_log (hy_pos _) (hy hij)
  let L : Matrix (Fin p) (Fin p) ℝ := V * Matrix.diagonal lx * Vᵀ
  let Dq : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal ly
  have hDq_herm : Dq.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)
  have hL_herm : L.IsHermitian := by
    simpa only [L, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_mul_mul_conjTranspose V
        (Matrix.isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _))
  have hQ_exp : Q = Matrix.PosDefMatrix.expSymm Dq hDq_herm := by
    ext : 1; rw [Matrix.PosDefMatrix.coe_expSymm]; change Y = NormedSpace.exp Dq
    dsimp only [Dq, Y]; rw [Matrix.exp_diagonal, Pi.exp_def]; congr 1; funext i
    rw [← Real.exp_eq_exp_ℝ, Real.exp_log (hy_pos i)]
  have hP_exp : P = Matrix.PosDefMatrix.expSymm L hL_herm := by
    let u : (Matrix (Fin p) (Fin p) ℝ)ˣ := ⟨V, Vᵀ, hVV, hV'V⟩
    ext : 1; rw [Matrix.PosDefMatrix.coe_expSymm]
    have hLu : L = (u : Matrix (Fin p) (Fin p) ℝ) * Matrix.diagonal lx *
        (↑u⁻¹ : Matrix (Fin p) (Fin p) ℝ) := rfl
    rw [hLu, Matrix.exp_units_conj, Matrix.exp_diagonal, Pi.exp_def]
    change V * X * Vᵀ = V * Matrix.diagonal (fun i ↦ NormedSpace.exp (lx i)) * Vᵀ
    rw [show X = Matrix.diagonal (fun i ↦ NormedSpace.exp (lx i)) from by
      dsimp only [X]; congr 1; funext i; rw [← Real.exp_eq_exp_ℝ, Real.exp_log (hx_pos i)]]
  have hlogQ : Matrix.PosDefMatrix.logSymm Q = Dq := by
    rw [hQ_exp, Matrix.PosDefMatrix.logSymm_expSymm]
  have hlogP : Matrix.PosDefMatrix.logSymm P = L := by
    rw [hP_exp, Matrix.PosDefMatrix.logSymm_expSymm]
  have hforstner_eq_dist : ∀ (B : Matrix (Fin p) (Fin p) ℝ) (hB : B.PosDef),
      Matrix.forstnerDistSq Y B = dist Q ⟨B, hB⟩ ^ 2 := fun B hB ↦ by
    have hY_inv_sqrt : (CFC.sqrt Y)⁻¹ = Y ^ (-(1 / 2 : ℝ)) := by
      rw [cfc_sqrt_diagonal_nonneg' (fun i ↦ (hy_pos i).le),
        inv_diagonal_pos (fun i ↦ Real.sqrt_pos.mpr (hy_pos i)),
        show (Y : Matrix (Fin p) (Fin p) ℝ) ^ (-(1 / 2 : ℝ)) =
          Matrix.diagonal (fun i ↦ (y i) ^ (-(1 / 2 : ℝ))) by
          simpa [RCLike.ofReal_real_eq_id] using
            Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) (fun i ↦ (hy_pos i).le) (-(1 / 2 : ℝ))]
      congr 1; funext i; rw [Real.rpow_neg (hy_pos i).le, Real.sqrt_eq_rpow]
    have hmid : Matrix.forstnerMiddle Y B = Y ^ (-(1 / 2 : ℝ)) * B * Y ^ (-(1 / 2 : ℝ)) := by
      rw [Matrix.forstnerMiddle_def, hY_inv_sqrt]
    set Z := Matrix.forstnerMiddle Y B
    have hc_herm : (cfc Real.log Z).IsHermitian :=
      Matrix.isHermitian_iff_isSelfAdjoint.mpr (cfc_predicate Real.log Z)
    have hcfc_sq : (cfc Real.log Z)ᵀ * cfc Real.log Z = cfc (fun t : ℝ ↦ Real.log t ^ 2) Z := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hc_herm.eq,
        ← cfc_mul Real.log Real.log Z (Z.finite_real_spectrum.continuousOn _)
          (Z.finite_real_spectrum.continuousOn _)]
      exact cfc_congr fun t _ ↦ (sq (Real.log t)).symm
    rw [Matrix.forstnerDistSq_def, RCLike.re_to_real, Matrix.PosDefMatrix.dist_def,
      show (Q : Matrix (Fin p) (Fin p) ℝ) = Y from rfl, ← hmid, Matrix.PosDefMatrix.frobNorm_sq,
      Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, hcfc_sq]
  have hdiag_f : Matrix.forstnerDistSq Y X = ∑ i, (lx i - ly i) ^ 2 := by
    have h1 := matrixDiv_diagonal .fisherRao x y
    rw [matrixDiv_fisherRao hX_pd hY_pd,
      Finset.sum_congr rfl fun i _ ↦ genDiv_fisherRao (hx_pos i) (hy_pos i),
      ← WithTop.coe_sum, WithTop.coe_eq_coe] at h1
    exact h1.trans (Finset.sum_congr rfl fun i _ ↦ by
      dsimp [lx, ly]; rw [Real.log_div (hx_pos i).ne' (hy_pos i).ne'])
  have hfrob_L_Dq : Matrix.PosDefMatrix.frobNormSq (L - Dq) =
      (∑ i, lx i ^ 2) + (∑ i, ly i ^ 2) - 2 * (L * Dq).trace := by
    have hLt : Lᵀ = L := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hL_herm.eq
    have hLL : (L * L).trace = ∑ i, lx i ^ 2 := by
      dsimp only [L]
      calc (V * Matrix.diagonal lx * Vᵀ * (V * Matrix.diagonal lx * Vᵀ)).trace
          = (V * (Matrix.diagonal lx * (Vᵀ * V) * Matrix.diagonal lx) * Vᵀ).trace := by
            simp only [Matrix.mul_assoc]
        _ = (Matrix.diagonal lx * Matrix.diagonal lx).trace := by
            rw [hV'V, Matrix.mul_one, trace_conj_orth _ hV]
        _ = ∑ i, lx i ^ 2 := by
            rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
            exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    have hDD : (Dq * Dq).trace = ∑ i, ly i ^ 2 := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
    rw [Matrix.PosDefMatrix.frobNormSq_eq_trace_transpose_mul, Matrix.transpose_sub, hLt,
      Matrix.diagonal_transpose ly, show (L - Dq) * (L - Dq) = L * L - L * Dq - Dq * L + Dq * Dq by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul]; abel,
      Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Dq L, hLL, hDD]
    ring
  have hsum_sq_expand : (∑ i, (lx i - ly i) ^ 2) =
      (∑ i, lx i ^ 2) + (∑ i, ly i ^ 2) - 2 * ∑ i, lx i * ly i := by
    simp_rw [show ∀ i, (lx i - ly i) ^ 2 = lx i ^ 2 + ly i ^ 2 - 2 * (lx i * ly i) from
      fun _ ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hemi : Matrix.PosDefMatrix.frobNormSq (L - Dq) ≤ dist Q P ^ 2 := by
    rw [dist_comm, ← Matrix.PosDefMatrix.frobNorm_sq, ← hlogP, ← hlogQ]
    exact pow_le_pow_left₀ (Matrix.PosDefMatrix.frobNorm_nonneg _)
      (Matrix.PosDefMatrix.frobNorm_logSymm_sub_le_dist P Q) 2
  obtain ⟨htr_le, htr_eq⟩ := trace_orthogonal_diag_rearrangement hlx hly hV
  have hinj_log : IsRearrangementAligned lx ly V ↔ IsRearrangementAligned x y V :=
    isRearrangementAligned_iff_of_injOn (φ := Real.log) (ψ := Real.log)
      (fun i j h ↦ Real.log_injOn_pos (hx_pos i) (hx_pos j) h)
      (fun i j h ↦ Real.log_injOn_pos (hy_pos i) (hy_pos j) h)
  rw [hforstner_eq_dist M hM_pd, hdiag_f]
  refine ⟨by linarith, ⟨fun heq ↦ hinj_log.mp (htr_eq.mp (by linarith)), fun halign ↦ ?_⟩⟩
  have halign_log : IsRearrangementAligned lx ly V := hinj_log.mpr halign
  have hcomm : Commute L Dq := commute_conj_diagonal_of_isRearrangementAligned hlx hly hV halign_log
  have hc1 : Commute ((-(1 / 2 : ℝ)) • Dq) L := hcomm.symm.smul_left _
  have hc2 : Commute ((-(1 / 2 : ℝ)) • Dq + L) ((-(1 / 2 : ℝ)) • Dq) :=
    (Commute.refl _).add_left (hcomm.smul_right _)
  have hsum_L_Dq : (-(1 / 2 : ℝ)) • Dq + L + (-(1 / 2 : ℝ)) • Dq = L - Dq := by
    ext i j; simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]; ring
  have hP_val : (P : Matrix (Fin p) (Fin p) ℝ) = NormedSpace.exp L := by
    rw [hP_exp, Matrix.PosDefMatrix.coe_expSymm]
  have hdist_eq : dist Q P ^ 2 = Matrix.PosDefMatrix.frobNormSq (L - Dq) := by
    rw [Matrix.PosDefMatrix.dist_def, show (Q : Matrix (Fin p) (Fin p) ℝ) = Y from rfl,
      hY_pd.rpow_eq_exp_smul_cfc_log (-(1 / 2 : ℝ)), ← Matrix.PosDefMatrix.logSymm_def Q, hlogQ,
      hP_val, ← Matrix.exp_add_of_commute _ _ hc1, ← Matrix.exp_add_of_commute _ _ hc2, hsum_L_Dq,
      (hL_herm.sub hDq_herm).cfc_log_exp, Matrix.PosDefMatrix.frobNorm_sq]
  rw [hdist_eq, hfrob_L_Dq, htr_eq.mpr halign_log, hsum_sq_expand]

end DivergenceHelpers

/-- **Proposition 14**: for every `k : DivergenceKind`, non-decreasing
non-negative spectra `x, y : Fin p → ℝ`, and orthogonal matrix `V`,
`matrixDiv k (diagonal x) (diagonal y) ≤ matrixDiv k (V * diagonal x * Vᵀ) (diagonal y)`, and on
the effective domain equality holds if and only if `IsRearrangementAligned x y V`. -/
theorem prop_rearrange (k : DivergenceKind) {p : ℕ} (x y : Fin p → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) ≤
      matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ∧
    (matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ≠ ⊤ →
      (matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) =
        matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) ↔
        IsRearrangementAligned x y V)) := by
  let X := Matrix.diagonal x; let Y := Matrix.diagonal y; let M := V * X * Vᵀ
  by_cases hdom : matrixDivDomain k X Y
  · have hdomM : matrixDivDomain k M Y := (matrixDivDomain_conj_left k X Y hV).mpr hdom
    cases k <;> simp only [matrixDivDomain_kl, matrixDivDomain_wasserstein,
      matrixDivDomain_fisherRao, matrixDivDomain_inverseStein, matrixDivDomain_symmStein,
      matrixDivDomain_quadratic, matrixDivDomain_weightedQuadratic] at hdom hdomM
    · obtain ⟨hle, heq⟩ := kl_trace_rearrange hx hy (Matrix.posDef_diagonal_iff.mp hdom.2) hV
      rw [matrixDiv_kl hdom.1 hdom.2, matrixDiv_kl hdomM.1 hdomM.2, det_conj_orth X hV]
      exact ⟨WithTop.coe_le_coe.mpr (by linarith), fun _ ↦ WithTop.coe_eq_coe.trans
        ⟨fun h ↦ heq.mp (by linarith), fun h ↦ by rw [heq.mpr h]⟩⟩
    · obtain ⟨hle, heq⟩ := wasserstein_trace_rearrange hx hy hx0 hy0 hV
      rw [matrixDiv_wasserstein hdom.1 hdom.2, matrixDiv_wasserstein hdomM.1 hdomM.2,
        trace_conj_orth X hV]
      exact ⟨WithTop.coe_le_coe.mpr (by linarith), fun _ ↦ WithTop.coe_eq_coe.trans
        ⟨fun h ↦ heq.mp (by linarith), fun h ↦ by rw [heq.mpr h]⟩⟩
    · obtain ⟨hle, heq⟩ := fisherRao_rearrange hx hy (Matrix.posDef_diagonal_iff.mp hdom.1)
        (Matrix.posDef_diagonal_iff.mp hdom.2) hV
      rw [matrixDiv_fisherRao hdom.1 hdom.2, matrixDiv_fisherRao hdomM.1 hdomM.2]
      exact ⟨WithTop.coe_le_coe.mpr hle, fun _ ↦ WithTop.coe_eq_coe.trans heq⟩
    · obtain ⟨hle, heq⟩ := invStein_trace_rearrange hx hy (Matrix.posDef_diagonal_iff.mp hdom.1) hV
      rw [matrixDiv_inverseStein_of_posDef hdom.1 hdom.2,
        matrixDiv_inverseStein_of_posDef hdomM.1 hdomM.2, det_conj_orth X hV]
      exact ⟨WithTop.coe_le_coe.mpr (by linarith), fun _ ↦ WithTop.coe_eq_coe.trans
        ⟨fun h ↦ heq.mp (by linarith), fun h ↦ by rw [heq.mpr h]⟩⟩
    · obtain ⟨hle1, heq1⟩ := kl_trace_rearrange hx hy (Matrix.posDef_diagonal_iff.mp hdom.2) hV
      obtain ⟨hle2, heq2⟩ := invStein_trace_rearrange hx hy
        (Matrix.posDef_diagonal_iff.mp hdom.1) hV
      have hsplit : ∀ A : Matrix (Fin p) (Fin p) ℝ,
          (A * Y⁻¹ + Y * A⁻¹).trace = (Y⁻¹ * A).trace + (A⁻¹ * Y).trace := fun A ↦ by
        rw [Matrix.trace_add, Matrix.trace_mul_comm A Y⁻¹, Matrix.trace_mul_comm Y A⁻¹]
      rw [matrixDiv_symmStein hdom.1 hdom.2, matrixDiv_symmStein hdomM.1 hdomM.2,
        hsplit X, hsplit M]
      exact ⟨WithTop.coe_le_coe.mpr (by linarith), fun _ ↦ WithTop.coe_eq_coe.trans
        ⟨fun h ↦ heq1.mp (by linarith), fun h ↦ by rw [heq1.mpr h, heq2.mpr h]⟩⟩
    · obtain ⟨hle, heq⟩ := trace_orthogonal_diag_rearrangement hx hy hV
      have hquad : ∀ A : Matrix (Fin p) (Fin p) ℝ,
          ((A - Y) ^ 2).trace = (A ^ 2).trace - 2 * (A * Y).trace + (Y ^ 2).trace := fun A ↦ by
        rw [show (A - Y) ^ 2 = A ^ 2 - A * Y - Y * A + Y ^ 2 by
            simp only [sq, Matrix.mul_sub, Matrix.sub_mul]; abel,
          Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm Y A]; ring
      have hM2 : (M ^ 2).trace = (X ^ 2).trace := by
        have hsq : M ^ 2 = V * (X ^ 2) * Vᵀ := by
          dsimp only [M]; rw [sq, sq]
          calc (V * X * Vᵀ) * (V * X * Vᵀ)
              = V * (X * (Vᵀ * V) * X) * Vᵀ := by simp only [Matrix.mul_assoc]
            _ = V * (X * X) * Vᵀ := by
                rw [(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV, Matrix.mul_one]
        rw [hsq, trace_conj_orth _ hV]
      have hXY : (X * Y).trace = ∑ i, x i * y i := by
        rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      rw [matrixDiv_quadratic hdom.1 hdom.2, matrixDiv_quadratic hdomM.1 hdomM.2,
        hquad X, hquad M, hM2, hXY]
      exact ⟨WithTop.coe_le_coe.mpr (by linarith), fun _ ↦ WithTop.coe_eq_coe.trans
        ⟨fun h ↦ heq.mp (by linarith), fun h ↦ by rw [heq.mpr h]⟩⟩
    · have hy_pos : ∀ i, 0 < y i := Matrix.posDef_diagonal_iff.mp hdom.2
      obtain ⟨hle, heq⟩ := trace_antitone_diag_rearrangement
        (fun i _ hij ↦ pow_le_pow_left₀ (hx0 i) (hx hij) 2)
        (fun _ _ hij ↦ (inv_le_inv₀ (hy_pos _) (hy_pos _)).mpr (hy hij)) hV
      have hinj : IsRearrangementAligned (fun i ↦ x i ^ 2) (fun i ↦ -(y i)⁻¹) V ↔
          IsRearrangementAligned x y V :=
        isRearrangementAligned_iff_of_injOn (φ := fun t ↦ t ^ 2) (ψ := fun t ↦ -t⁻¹)
          (fun i j h ↦ (sq_eq_sq₀ (hx0 i) (hx0 j)).mp h)
          (fun _ _ h ↦ inv_inj.mp (neg_inj.mp h))
      have hYYi : Y * Y⁻¹ = 1 :=
        Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hdom.2.det_pos.ne')
      have hYiY : Y⁻¹ * Y = 1 :=
        Matrix.nonsing_inv_mul Y (isUnit_iff_ne_zero.mpr hdom.2.det_pos.ne')
      have hwquad : ∀ A : Matrix (Fin p) (Fin p) ℝ,
          ((A - Y) ^ 2 * Y⁻¹).trace = (A ^ 2 * Y⁻¹).trace - 2 * A.trace + Y.trace := fun A ↦ by
        have hYAYi : (Y * A * Y⁻¹).trace = A.trace := by
          rw [Matrix.trace_mul_cycle Y A Y⁻¹, hYiY, Matrix.one_mul]
        rw [show (A - Y) ^ 2 * Y⁻¹ = A ^ 2 * Y⁻¹ - A * (Y * Y⁻¹) - Y * A * Y⁻¹ + Y * (Y * Y⁻¹) by
            simp only [sq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel,
          hYYi, Matrix.mul_one, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
          Matrix.trace_sub, hYAYi]; ring
      have hM2_eq : M ^ 2 = V * Matrix.diagonal (fun i ↦ x i ^ 2) * Vᵀ := by
        dsimp only [M, X]; rw [sq]
        calc (V * Matrix.diagonal x * Vᵀ) * (V * Matrix.diagonal x * Vᵀ)
            = V * (Matrix.diagonal x * (Vᵀ * V) * Matrix.diagonal x) * Vᵀ := by
              simp only [Matrix.mul_assoc]
          _ = V * Matrix.diagonal (fun i ↦ x i ^ 2) * Vᵀ := by
              rw [(Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hV, Matrix.mul_one,
                Matrix.diagonal_mul_diagonal,
                show (fun i ↦ x i * x i) = fun i ↦ x i ^ 2 from funext fun i ↦ (sq (x i)).symm]
      have hX2Yi : (X ^ 2 * Y⁻¹).trace = ∑ i, x i ^ 2 * (y i)⁻¹ := by
        dsimp only [X, Y]
        rw [sq, Matrix.diagonal_mul_diagonal, inv_diagonal_pos hy_pos,
          Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [sq]
      rw [matrixDiv_weightedQuadratic hdom.1 hdom.2, matrixDiv_weightedQuadratic hdomM.1 hdomM.2,
        hwquad X, hwquad M, trace_conj_orth X hV, hM2_eq, hX2Yi, inv_diagonal_pos hy_pos]
      exact ⟨WithTop.coe_le_coe.mpr (by linarith), fun _ ↦ WithTop.coe_eq_coe.trans
        ⟨fun h ↦ hinj.mp (heq.mp (by linarith)), fun h ↦ by rw [heq.mpr (hinj.mpr h)]⟩⟩
  · have hdomM : ¬ matrixDivDomain k M Y := fun h ↦ hdom ((matrixDivDomain_conj_left k X Y hV).mp h)
    rw [(matrixDiv_eq_top_iff k X Y).mpr hdom, (matrixDiv_eq_top_iff k M Y).mpr hdomM]
    exact ⟨le_rfl, fun hfin ↦ False.elim (hfin rfl)⟩

/-- Rearrangement inequality projection of `prop_rearrange`. -/
theorem matrixDiv_rearrange_le (k : DivergenceKind) {p : ℕ} (x y : Fin p → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) ≤
      matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) :=
  (prop_rearrange k x y hx hy hx0 hy0 hV).1

/-- Rearrangement equality projection of `prop_rearrange`. -/
theorem matrixDiv_rearrange_eq_iff (k : DivergenceKind) {p : ℕ} (x y : Fin p → ℝ)
    (hx : Monotone x) (hy : Monotone y) (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i)
    {V : Matrix (Fin p) (Fin p) ℝ} (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hfin : matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ≠ ⊤) :
    matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) =
      matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) ↔ IsRearrangementAligned x y V :=
  (prop_rearrange k x y hx hy hx0 hy0 hV).2 hfin

/-- Every structured covariance divergence `matrixDiv k` with scalar generator `genDiv k`
satisfies all axioms of `SpectralDivergence`. -/
theorem spectralDivergence_matrixDiv (k : DivergenceKind) {p : ℕ} :
    SpectralDivergence (matrixDiv (p := p) k) (genDiv k) where
  nonneg _ _ hX hY := matrixDiv_nonneg k hX hY
  eq_zero_iff _ _ hX hY hfin := matrixDiv_eq_zero_iff k hX hY hfin
  orth_equiv X Y _ _ _ hV := matrixDiv_conj_orthogonal k X Y hV
  spectral x y _ _ := matrixDiv_diagonal k x y
  continuousOn_first _ hb := continuousOn_genDiv k hb
  rearrange_le x y hx hy hx0 hy0 _ hV := matrixDiv_rearrange_le k x y hx hy hx0 hy0 hV
  rearrange_eq_iff x y hx hy hx0 hy0 _ hV hfin :=
    matrixDiv_rearrange_eq_iff k x y hx hy hx0 hy0 hV hfin

/-! ### 4. Sharpness Counterexamples in Dimensions 2 and 3 -/

private lemma matrixDivDomain_of_posDef (k : DivergenceKind) {p : ℕ}
    {X Y : Matrix (Fin p) (Fin p) ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    matrixDivDomain k X Y := by
  cases k <;> simp only [matrixDivDomain_kl, matrixDivDomain_wasserstein,
    matrixDivDomain_fisherRao, matrixDivDomain_inverseStein, matrixDivDomain_symmStein,
    matrixDivDomain_quadratic, matrixDivDomain_weightedQuadratic]
  all_goals exact ⟨by first | exact hX | exact hX.posSemidef,
    by first | exact hY | exact hY.posSemidef⟩

/-- For every `k : DivergenceKind`, the un-repaired literal rearrangement equality claim
`LiteralRearrangementEquality (matrixDiv (p := 2) k)` is false: on `x = ![1, 2]`, `y = ![1, 1]`,
and the swap matrix `V`, equality holds while `diagonal x ≠ V * diagonal x * Vᵀ`. -/
theorem counterexample_literal_rearrangement_fin_two (k : DivergenceKind) :
    ¬ LiteralRearrangementEquality (matrixDiv (p := 2) k) := by
  intro hlit
  let x : Fin 2 → ℝ := ![1, 2]; let y : Fin 2 → ℝ := ![1, 1]
  let V : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hx : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hy : Monotone y := fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp [y]
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy0 : ∀ i, 0 ≤ y i := fun i ↦ by fin_cases i <;> norm_num [y]
  have hVV : V * Vᵀ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hV : V ∈ Matrix.orthogonalGroup (Fin 2) ℝ := ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_two], hVV⟩
  have hVy : V * Matrix.diagonal y * Vᵀ = Matrix.diagonal y := by
    rw [show Matrix.diagonal y = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [y],
      Matrix.mul_one, hVV]
  have heq : matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) =
      matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y) := by
    conv_lhs => rw [← hVy]
    exact matrixDiv_conj_orthogonal k (Matrix.diagonal x) (Matrix.diagonal y) hV
  have hdom : matrixDivDomain k (Matrix.diagonal x) (Matrix.diagonal y) := by
    have hx_pd : (Matrix.diagonal x).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [x]
    have hy_pd : (Matrix.diagonal y).PosDef :=
      Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num [y]
    exact matrixDivDomain_of_posDef k hx_pd hy_pd
  have hfin : matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ≠ ⊤ := by
    rw [heq]; exact (matrixDiv_ne_top_iff k _ _).mpr hdom
  have h00 := congrFun (congrFun ((hlit x y hx hy hx0 hy0 V hV hfin).mp heq) 0) 0
  simp only [x, V, Matrix.diagonal_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.transpose_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.reduceEq, ↓reduceIte] at h00
  norm_num at h00

/-- In dimension `p = 3`, `isRearrangementAligned_iff_of_le_two` is sharp: there exist strictly
positive monotone `x, y : Fin 3 → ℝ` and `V ∈ orthogonalGroup (Fin 3) ℝ` such that equality holds
for every `k : DivergenceKind` (`IsRearrangementAligned x y V`), yet `V 0 2 ≠ 0` while
`x 0 ≠ x 2` and `y 0 ≠ y 2`. -/
theorem counterexample_pairwise_rearrangement_fin_three :
    ∃ (x y : Fin 3 → ℝ) (V : Matrix (Fin 3) (Fin 3) ℝ),
      Monotone x ∧ Monotone y ∧ (∀ i, 0 < x i) ∧ (∀ i, 0 < y i) ∧
      V ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
      (∀ k : DivergenceKind,
        matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) =
          matrixDiv k (Matrix.diagonal x) (Matrix.diagonal y)) ∧
      ¬ (∀ i j : Fin 3, V i j ≠ 0 → x i = x j ∨ y i = y j) := by
  let x : Fin 3 → ℝ := ![1, 2, 2]; let y : Fin 3 → ℝ := ![1, 1, 2]
  let V : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![3 / 5, 0, 4 / 5], ![-4 / 5, 0, 3 / 5], ![0, 1, 0]]
  have hx : Monotone x := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [x] at hij ⊢
  have hy : Monotone y := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [y] at hij ⊢
  have hx_pos : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have hy_pos : ∀ i, 0 < y i := fun i ↦ by fin_cases i <;> norm_num [y]
  have hV : V ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    refine ⟨?_, ?_⟩ <;>
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [V, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
  have htr_eq : (V * Matrix.diagonal x * Vᵀ * Matrix.diagonal y).trace = ∑ i, x i * y i := by
    simp only [x, y, V, Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]; norm_num
  have halign : IsRearrangementAligned x y V :=
    (trace_orthogonal_diag_rearrangement hx hy hV).2.mp htr_eq
  refine ⟨x, y, V, hx, hy, hx_pos, hy_pos, hV, fun k ↦ ?_, fun hpair ↦ ?_⟩
  · have hdom : matrixDivDomain k (Matrix.diagonal x) (Matrix.diagonal y) := by
      have hx_pd := Matrix.posDef_diagonal_iff.mpr hx_pos
      have hy_pd := Matrix.posDef_diagonal_iff.mpr hy_pos
      exact matrixDivDomain_of_posDef k hx_pd hy_pd
    have hfin : matrixDiv k (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y) ≠ ⊤ :=
      (matrixDiv_ne_top_iff k _ _).mpr ((matrixDivDomain_conj_left k _ _ hV).mpr hdom)
    exact (matrixDiv_rearrange_eq_iff k x y hx hy (fun i ↦ (hx_pos i).le)
      (fun i ↦ (hy_pos i).le) hV hfin).mpr halign
  · have h02 := hpair 0 2 (by simp [V])
    simp [x, y] at h02

end

end Papers.arxiv_2405_20124
