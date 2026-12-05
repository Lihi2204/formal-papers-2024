module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Wen Chang, Yingzi XU, "Success
   probability of the $L_0$-regularized box-constrained Babai point and column permutation
   strategies", arXiv:2401.15815 (v1), https://arxiv.org/abs/2401.15815. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15815.Model
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Bounds.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Success Probabilities of the $L_0$-Regularized and Unregularized Babai Points

This module formalizes the closed-form success probabilities of the $L_0$-regularized
box-constrained Babai detector `x^{RB}` and the unregularized box-constrained Babai detector
`x^{BB}`, together with their asymptotic limits as diagonal entries `r_{kk} → 0^+` and
`r_{kk} → +∞`, from Section 3 of Chang and Xu (`arXiv:2401.15815v1`).

## Main declarations

* `gaussianReal_real_Iic`, `gaussianReal_real_Ici`, `gaussianReal_real_Ioc`,
  `gaussianReal_real_Ioo`, `gaussianReal_real_Icc`: tail and interval probabilities of
  `N(0, σ^2)` expressed via `TauCeti.Real.erf`.
* `alphaKj`, `jIndex`, `alphaKj_one_ge`, `alphaKj_strictAnti`, `jIndex_eq_sSup`,
  `alphaKj_ge_one_of_lt_jIndex`, `alphaKj_jIndex_le_one`, `alphaKj_lt_neg_one_of_gt_jIndex`:
  threshold parameters `\alpha_k^{(j)}`, cutoff index `j_k`, and monotonicity bounds.
* `rhoRB`, `rhoBB`, `successProbRB`, `successProbBB`, `rhoRB_zero_eq_rhoBB`: single-layer and
  joint success probability formulas for `x^{RB}` and `x^{BB}`.
* `babaiSignalLaw`, `babaiNoiseLaw`, `babaiJointLaw`, `babaiObs`, `babaiRB_successProb_eq`,
  `babaiBB_successProb_eq`: joint probability law of `(x^*, \tilde{y})` and exact success
  probability theorems proved by backward induction over coordinates.
* `tendsto_rhoRB_zero`, `tendsto_rhoRB_atTop`, `tendsto_rhoBB_zero`, `tendsto_rhoBB_atTop`:
  asymptotic limits of `\rho_k^{RB}` and `\rho_k^{BB}` as `r_{kk} → 0^+` and `r_{kk} → +∞`.

## Source correspondence

- `main.tex` (`arXiv:2401.15815v1`):
  - Section 3 (`\eqref{eq:prxla}`–`\eqref{eq:praxb}`): `gaussianReal_real_Iic`,
    `gaussianReal_real_Ici`, `gaussianReal_real_Ioc`, `gaussianReal_real_Ioo`,
    `gaussianReal_real_Icc`, `gaussianReal_real_Icc_eq_posPart_add`,
    `gaussianReal_real_Icc_eq_sub_posPart`.
  - Section 3 (`\eqref{eq:alphakj}`, Lemma `\label{le:akj}`, `\eqref{eq:j0}`–`\eqref{eq:akjl1}`):
    `alphaKj`, `jIndex`, `alphaKj_one_ge`, `alphaKj_strictAnti`, `jIndex_eq_sSup`,
    `neg_one_le_alphaKj_jIndex`, `alphaKj_ge_one_of_lt_jIndex`, `alphaKj_jIndex_le_one`,
    `alphaKj_lt_neg_one_of_gt_jIndex`.
  - Section 3 (Theorem `\label{th:babaisp}`, `\eqref{eq:bardef}`–`\eqref{eq:bbksp}`): `rhoRB`,
    `rhoBB`, `successProbRB`, `successProbBB`, `rhoRB_zero_eq_rhoBB`, `babaiSignalLaw`,
    `babaiNoiseLaw`, `babaiJointLaw`, `babaiObs`, `babaiRB_successProb_eq`,
    `babaiBB_successProb_eq`.
  - Section 3 (Corollary `\label{cor:rbarlimit}`): `tendsto_rhoRB_zero`, `tendsto_rhoRB_atTop`,
    `tendsto_rhoBB_zero`, `tendsto_rhoBB_atTop`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Matrix Topology

namespace Papers.arxiv_2401_15815

/-! ### 1. Gaussian `erf` tail and interval probabilities -/

private lemma gaussianReal_real_singleton_zero {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {a} = 0 := by
  have hv : (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) ≠ 0 := by simp [Subtype.ext_iff, pow_ne_zero 2 hσ.ne']
  have habs := gaussianReal_absolutelyContinuous 0 hv (by simp : volume ({a} : Set ℝ) = 0)
  simp [measureReal_def, habs]

private lemma gaussianReal_real_Ioc_zero {σ a : ℝ} (hσ : 0 < σ) (ha : 0 ≤ a) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioc 0 a) =
      (1 / 2) * TauCeti.Real.erf (a / (Real.sqrt 2 * σ)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg NNReal.toReal h)
  have hscale : 0 < Real.sqrt 2 * σ := by positivity
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ gaussianPDFReal_nonneg 0 v _),
    ← intervalIntegral.integral_of_le ha]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (fun x ↦ gaussianPDFReal 0 v x) hscale.ne' (a := 0) (b := a / (Real.sqrt 2 * σ))
  rw [mul_zero, mul_div_cancel₀ _ hscale.ne', smul_eq_mul] at hcomp
  have hcomp' : (∫ x in (0 : ℝ)..a, gaussianPDFReal 0 v x) =
      (Real.sqrt 2 * σ) *
        ∫ t in (0 : ℝ)..(a / (Real.sqrt 2 * σ)), gaussianPDFReal 0 v ((Real.sqrt 2 * σ) * t) := by
    rw [hcomp, mul_inv_cancel_left₀ hscale.ne']
  rw [hcomp', TauCeti.Real.erf_def]
  have hint :
      (∫ t in (0 : ℝ)..(a / (Real.sqrt 2 * σ)), gaussianPDFReal 0 v ((Real.sqrt 2 * σ) * t)) =
      ∫ t in (0 : ℝ)..(a / (Real.sqrt 2 * σ)),
        (Real.sqrt 2 * σ)⁻¹ * ((1 / 2) * (2 / Real.sqrt Real.pi * Real.exp (-t ^ 2))) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [gaussianPDFReal_def]
    have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hexp : -((Real.sqrt 2 * σ) * t - 0) ^ 2 / (2 * σ ^ 2) = -t ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
      field_simp [hσ.ne']; nlinarith
    have hv_val : (v : ℝ) = σ ^ 2 := rfl; dsimp only; rw [hv_val, hsqrt, hexp]
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos, Real.sqrt_ne_zero'.mpr two_pos, hσ.ne']
  rw [hint, intervalIntegral.integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private lemma gaussianReal_real_Iic_eq_Ici_neg (σ a : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic a) =
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici (-a)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : (gaussianReal 0 v).map (fun x : ℝ ↦ -x) = gaussianReal 0 v := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := v))
  conv_lhs => rw [← hmap, map_measureReal_apply measurable_neg measurableSet_Iic]
  exact congrArg (gaussianReal 0 v).real (Set.ext fun x ↦
    Set.mem_preimage.trans (Set.mem_Iic.trans ((neg_le (a := x) (b := a)).trans Set.mem_Ici.symm)))

private lemma gaussianReal_real_Iic_add_Ici {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic b) +
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici b) = 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hu : Set.Iic b ∪ Set.Ici b = Set.univ := by ext x; simp
  have hi : Set.Iic b ∩ Set.Ici b = {b} := by ext x; simp [le_antisymm_iff]
  have hadd := measureReal_union_add_inter (μ := gaussianReal 0 v)
    (s := Set.Iic b) (t := Set.Ici b) measurableSet_Ici
  rw [hu, hi, probReal_univ, gaussianReal_real_singleton_zero hσ b, add_zero] at hadd
  exact hadd.symm

private lemma gaussianReal_real_Iic_zero {σ : ℝ} (hσ : 0 < σ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic 0) = 1 / 2 := by
  have h := gaussianReal_real_Iic_add_Ici hσ 0
  have h0 : (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic 0) =
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici 0) := by
    simpa using gaussianReal_real_Iic_eq_Ici_neg σ 0
  linarith

/-- Lower-tail probability `Pr(X ≤ a)` for `X ~ N(0, σ^2)`. -/
theorem gaussianReal_real_Iic {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iic a) =
      (1 / 2) * (1 + TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change (gaussianReal 0 v).real (Set.Iic a) = _
  rcases le_or_gt 0 a with ha | ha
  · rw [← Set.Iic_union_Ioc_eq_Iic ha, measureReal_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc, gaussianReal_real_Iic_zero hσ, gaussianReal_real_Ioc_zero hσ ha]; ring
  · have hpos : 0 ≤ -a := by linarith
    have hsum : (gaussianReal 0 v).real (Set.Iic (-a)) + (gaussianReal 0 v).real (Set.Ici (-a)) =
        1 := gaussianReal_real_Iic_add_Ici hσ (-a)
    have hsym : (gaussianReal 0 v).real (Set.Iic a) = (gaussianReal 0 v).real (Set.Ici (-a)) :=
      gaussianReal_real_Iic_eq_Ici_neg σ a
    rw [← hsym, ← Set.Iic_union_Ioc_eq_Iic hpos, measureReal_union (Set.Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc, gaussianReal_real_Iic_zero hσ, gaussianReal_real_Ioc_zero hσ hpos,
      neg_div, TauCeti.Real.erf_neg] at hsum; linarith

/-- Strict lower-tail probability `Pr(X < a)` for `X ~ N(0, σ^2)`. -/
theorem gaussianReal_real_Iio {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Iio a) =
      (1 / 2) * (1 + TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change (gaussianReal 0 v).real (Set.Iio a) = _
  have h := measureReal_union (μ := gaussianReal 0 v) (s₁ := Set.Iio a) (s₂ := {a})
    (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton a)
  rw [Set.Iio_union_right, gaussianReal_real_singleton_zero hσ a, add_zero] at h
  rw [← h]; exact gaussianReal_real_Iic hσ a

/-- Upper-tail probability `Pr(X ≥ a)` for `X ~ N(0, σ^2)`. -/
theorem gaussianReal_real_Ici {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ici a) =
      (1 / 2) * (1 - TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change (gaussianReal 0 v).real (Set.Ici a) = _
  have h := MeasureTheory.probReal_compl_eq_one_sub (μ := gaussianReal 0 v) (s := Set.Iio a)
    measurableSet_Iio
  rw [Set.compl_Iio] at h; rw [h, gaussianReal_real_Iio hσ a]; ring

/-- Strict upper-tail probability `Pr(X > a)` for `X ~ N(0, σ^2)`. -/
theorem gaussianReal_real_Ioi {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioi a) =
      (1 / 2) * (1 - TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change (gaussianReal 0 v).real (Set.Ioi a) = _
  have h := MeasureTheory.probReal_compl_eq_one_sub (μ := gaussianReal 0 v) (s := Set.Iic a)
    measurableSet_Iic
  rw [Set.compl_Iic] at h; rw [h, gaussianReal_real_Iic hσ a]; ring

/-- Half-open interval probability `Pr(a < X ≤ b)` for `X ~ N(0, σ^2)` when `a ≤ b`. -/
theorem gaussianReal_real_Ioc {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioc a b) =
      (1 / 2) * (TauCeti.Real.erf (b / (Real.sqrt 2 * σ)) -
        TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change (gaussianReal 0 v).real (Set.Ioc a b) = _
  have h := measureReal_union (μ := gaussianReal 0 v) (s₁ := Set.Iic a) (s₂ := Set.Ioc a b)
    (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
  rw [Set.Iic_union_Ioc_eq_Iic hab, gaussianReal_real_Iic hσ a, gaussianReal_real_Iic hσ b] at h
  linarith

/-- Open interval probability `Pr(a < X < b)` for `X ~ N(0, σ^2)` when `a ≤ b`. -/
theorem gaussianReal_real_Ioo {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Ioo a b) =
      (1 / 2) * (TauCeti.Real.erf (b / (Real.sqrt 2 * σ)) -
        TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  · let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; change (gaussianReal 0 v).real (Set.Ioo a b) = _
    have h := measureReal_union (μ := gaussianReal 0 v) (s₁ := Set.Ioo a b) (s₂ := {b})
      (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton b)
    rw [Set.Ioo_union_right hlt, gaussianReal_real_singleton_zero hσ b, add_zero] at h
    rw [← h]; exact gaussianReal_real_Ioc hσ hab

/-- Closed interval probability `Pr(a ≤ X ≤ b)` for `X ~ N(0, σ^2)` when `a ≤ b`. -/
theorem gaussianReal_real_Icc {σ a b : ℝ} (hσ : 0 < σ) (hab : a ≤ b) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc a b) =
      (1 / 2) * (TauCeti.Real.erf (b / (Real.sqrt 2 * σ)) -
        TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hunion : ({a} : Set ℝ) ∪ Set.Ioc a b = Set.Icc a b := by
    ext x; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc, Set.mem_Icc]
    exact ⟨by rintro (rfl | ⟨h1, h2⟩); exacts [⟨le_rfl, hab⟩, ⟨h1.le, h2⟩],
      fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).imp (fun h ↦ h.symm) (fun h ↦ ⟨h, h2⟩)⟩
  have h := measureReal_union (μ := gaussianReal 0 v) (s₁ := {a}) (s₂ := Set.Ioc a b)
    (Set.disjoint_singleton_left.mpr (by simp)) measurableSet_Ioc
  rw [hunion, gaussianReal_real_singleton_zero hσ a, zero_add] at h
  convert gaussianReal_real_Ioc hσ hab using 2

/-- Positive-part closed-interval probability formula for `Pr(a ≤ X ≤ b)` valid for all
`a, b : ℝ`. -/
theorem gaussianReal_real_Icc_eq_posPart_add {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc a b) =
      (1 / 2) * (TauCeti.Real.erf ((max 0 (b - a) + a) / (Real.sqrt 2 * σ)) -
        TauCeti.Real.erf (a / (Real.sqrt 2 * σ))) := by
  rcases le_or_gt a b with hab | hba
  · rw [show max 0 (b - a) + a = b by rw [max_eq_right (sub_nonneg.mpr hab)]; ring,
      gaussianReal_real_Icc hσ hab]
  · simp [Set.Icc_eq_empty (not_le.mpr hba),
      show max 0 (b - a) + a = a by rw [max_eq_left (by linarith)]; ring]

/-- Complementary positive-part closed-interval probability formula for `Pr(a ≤ X ≤ b)` valid for
all `a, b : ℝ`. -/
theorem gaussianReal_real_Icc_eq_sub_posPart {σ : ℝ} (hσ : 0 < σ) (a b : ℝ) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real (Set.Icc a b) =
      (1 / 2) * (TauCeti.Real.erf (b / (Real.sqrt 2 * σ)) -
        TauCeti.Real.erf ((b - max 0 (b - a)) / (Real.sqrt 2 * σ))) := by
  rcases le_or_gt a b with hab | hba
  · rw [show b - max 0 (b - a) = a by rw [max_eq_right (sub_nonneg.mpr hab)]; ring,
      gaussianReal_real_Icc hσ hab]
  · simp [Set.Icc_eq_empty (not_le.mpr hba),
      show b - max 0 (b - a) = b by rw [max_eq_left (by linarith)]; ring]

/-! ### 2. Threshold parameters `alphaKj`, `jIndex`, and monotonicity bounds -/

/-- Threshold parameter `\alpha_k^{(j)} = \lambda / (r_{kk}^2 (2j - 1)) - (1 / 2) (2j - 1)`. -/
noncomputable def alphaKj (lam rkk : ℝ) (j : ℕ) : ℝ :=
  lam / (rkk ^ 2 * (2 * (j : ℝ) - 1)) - (1 / 2) * (2 * (j : ℝ) - 1)

/-- Definitional expansion of `alphaKj`. -/
theorem alphaKj_def (lam rkk : ℝ) (j : ℕ) :
    alphaKj lam rkk j = lam / (rkk ^ 2 * (2 * (j : ℝ) - 1)) - (1 / 2) * (2 * (j : ℝ) - 1) := by rfl

/-- Cutoff index `j_k = \min\{M, \lfloor (1 / 2)\sqrt{1 + 2\lambda / r_{kk}^2} \rfloor + 1\}`. -/
noncomputable def jIndex (M : ℕ) (lam rkk : ℝ) : ℕ :=
  min M (⌊(1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2)⌋₊ + 1)

/-- Definitional expansion of `jIndex`. -/
theorem jIndex_def (M : ℕ) (lam rkk : ℝ) :
    jIndex M lam rkk = min M (⌊(1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2)⌋₊ + 1) := by rfl

/-- When `1 ≤ M`, `1 ≤ jIndex M lam rkk`. -/
theorem one_le_jIndex {M : ℕ} (hM : 1 ≤ M) (lam rkk : ℝ) : 1 ≤ jIndex M lam rkk :=
  le_min hM (Nat.le_add_left 1 _)

/-- `jIndex M lam rkk ≤ M`. -/
theorem jIndex_le (M : ℕ) (lam rkk : ℝ) : jIndex M lam rkk ≤ M := min_le_left _ _

/-- For `M = 1`, `jIndex 1 lam rkk = 1`. -/
theorem jIndex_one (lam rkk : ℝ) : jIndex 1 lam rkk = 1 :=
  le_antisymm (jIndex_le 1 lam rkk) (one_le_jIndex le_rfl lam rkk)

/-- For `\lambda = 0` and `1 ≤ M`, `jIndex M 0 rkk = 1`. -/
theorem jIndex_zero_lam {M : ℕ} (hM : 1 ≤ M) (rkk : ℝ) : jIndex M 0 rkk = 1 := by
  rw [jIndex_def]
  have hfl : ⌊(1 / 2 : ℝ) * Real.sqrt (1 + 2 * 0 / rkk ^ 2)⌋₊ = 0 := by
    rw [mul_zero, zero_div, add_zero, Real.sqrt_one, mul_one]
    exact Nat.floor_eq_zero.mpr (by norm_num)
  rw [hfl, zero_add]; exact min_eq_right hM

/-- For `\lambda ≥ 0`, `\alpha_k^{(1)} ≥ -1 / 2`. -/
theorem alphaKj_one_ge {lam : ℝ} (hlam : 0 ≤ lam) (rkk : ℝ) : -1 / 2 ≤ alphaKj lam rkk 1 := by
  rw [alphaKj_def]; push_cast
  have hnonneg : 0 ≤ lam / (rkk ^ 2 * (2 * 1 - 1)) := by positivity
  linarith

/-- For `\lambda ≥ 0` and `r_{kk} > 0`, `j \mapsto \alpha_k^{(j)}` is strictly decreasing on
`j ≥ 1`. -/
theorem alphaKj_strictAnti {lam rkk : ℝ} (hlam : 0 ≤ lam) (hrkk : 0 < rkk) {j₁ j₂ : ℕ}
    (hj₁ : 1 ≤ j₁) (hlt : j₁ < j₂) : alphaKj lam rkk j₂ < alphaKj lam rkk j₁ := by
  rw [alphaKj_def, alphaKj_def]
  have hj₁r : (1 : ℝ) ≤ (j₁ : ℝ) := by exact_mod_cast hj₁
  have hjlt : (j₁ : ℝ) < (j₂ : ℝ) := by exact_mod_cast hlt
  have hu₁ : (0 : ℝ) < 2 * (j₁ : ℝ) - 1 := by linarith
  have hu₂ : 2 * (j₁ : ℝ) - 1 < 2 * (j₂ : ℝ) - 1 := by linarith
  have hdiv : lam / (rkk ^ 2 * (2 * (j₂ : ℝ) - 1)) ≤ lam / (rkk ^ 2 * (2 * (j₁ : ℝ) - 1)) :=
    div_le_div_of_nonneg_left hlam (mul_pos (sq_pos_of_pos hrkk) hu₁)
      (mul_le_mul_of_nonneg_left hu₂.le (sq_nonneg rkk))
  linarith

/-- Equivalence `-1 ≤ \alpha_k^{(j)}` iff
`j ≤ \lfloor (1 / 2)\sqrt{1 + 2\lambda / r_{kk}^2} \rfloor + 1` for `j ≥ 1`, `\lambda ≥ 0`,
and `r_{kk} > 0`. -/
theorem neg_one_le_alphaKj_iff {lam rkk : ℝ} (hlam : 0 ≤ lam) (hrkk : 0 < rkk) {j : ℕ}
    (hj : 1 ≤ j) :
    -1 ≤ alphaKj lam rkk j ↔ j ≤ ⌊(1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2)⌋₊ + 1 := by
  have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hu : (0 : ℝ) < 2 * (j : ℝ) - 1 := by linarith
  have hr2 : 0 < rkk ^ 2 := sq_pos_of_pos hrkk
  have hrad : 0 ≤ 1 + 2 * lam / rkk ^ 2 := by positivity
  have hhalf_nonneg : 0 ≤ (1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2) := by positivity
  rw [alphaKj_def]
  have h1 : -1 ≤ lam / (rkk ^ 2 * (2 * (j : ℝ) - 1)) - (1 / 2) * (2 * (j : ℝ) - 1) ↔
      ((2 * (j : ℝ) - 1) - 1) ^ 2 ≤ 1 + 2 * lam / rkk ^ 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (mul_pos hr2 hu), ← sub_le_iff_le_add', le_div_iff₀ hr2]
    have hmul : (-1 + (1 / 2) * (2 * (j : ℝ) - 1)) * (rkk ^ 2 * (2 * (j : ℝ) - 1)) * 2 =
        (((2 * (j : ℝ) - 1) - 1) ^ 2 - 1) * rkk ^ 2 := by ring
    constructor <;> intro h <;> linarith
  have h2 : ((2 * (j : ℝ) - 1) - 1) ^ 2 ≤ 1 + 2 * lam / rkk ^ 2 ↔
      (j : ℝ) ≤ (1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2) + 1 := by
    conv_lhs => rw [← Real.sq_sqrt hrad]
    rw [sq_le_sq, abs_of_nonneg (by linarith), abs_of_nonneg (Real.sqrt_nonneg _)]
    constructor <;> intro h <;> linarith
  have h3 : (j : ℝ) ≤ (1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2) + 1 ↔
      j ≤ ⌊(1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2)⌋₊ + 1 := by
    have hsub : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by simpa using Nat.cast_sub hj
    have hfl := Nat.le_floor_iff (n := j - 1) hhalf_nonneg
    rw [hsub] at hfl
    constructor
    · intro h
      have : j - 1 ≤ ⌊(1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2)⌋₊ := hfl.mpr (by linarith); omega
    · intro h; have hle' := hfl.mp (by omega); linarith
  exact h1.trans (h2.trans h3)

/-- Characterization `j_k = \sup\{1 \le j \le M : \alpha_k^{(j)} \ge -1\}`. -/
theorem jIndex_eq_sSup {M : ℕ} (hM : 1 ≤ M) {lam rkk : ℝ} (hlam : 0 ≤ lam) (hrkk : 0 < rkk) :
    jIndex M lam rkk = sSup {j : ℕ | 1 ≤ j ∧ j ≤ M ∧ -1 ≤ alphaKj lam rkk j} := by
  have hset :
      {j : ℕ | 1 ≤ j ∧ j ≤ M ∧ -1 ≤ alphaKj lam rkk j} = Set.Icc 1 (jIndex M lam rkk) := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hj1, hjM, hα⟩ ↦ ⟨hj1, le_min hjM ((neg_one_le_alphaKj_iff hlam hrkk hj1).mp hα)⟩,
      fun ⟨hj1, hjle⟩ ↦ ⟨hj1, hjle.trans (jIndex_le M lam rkk),
        (neg_one_le_alphaKj_iff hlam hrkk hj1).mpr (hjle.trans (min_le_right _ _))⟩⟩
  rw [hset]; have h1 : 1 ≤ jIndex M lam rkk := one_le_jIndex hM lam rkk
  exact le_antisymm (le_csSup bddAbove_Icc (Set.right_mem_Icc.mpr h1))
    (csSup_le (Set.nonempty_Icc.mpr h1) fun _ hx ↦ hx.2)

/-- At `j = j_k`, `\alpha_k^{(j_k)} \ge -1`. -/
theorem neg_one_le_alphaKj_jIndex {M : ℕ} (hM : 1 ≤ M) {lam rkk : ℝ} (hlam : 0 ≤ lam)
    (hrkk : 0 < rkk) : -1 ≤ alphaKj lam rkk (jIndex M lam rkk) :=
  (neg_one_le_alphaKj_iff hlam hrkk (one_le_jIndex hM lam rkk)).mpr (min_le_right _ _)

/-- For `j > j_k` with `j ≤ M`, `\alpha_k^{(j)} < -1`. -/
theorem alphaKj_lt_neg_one_of_gt_jIndex {M : ℕ} {lam rkk : ℝ} (hlam : 0 ≤ lam) (hrkk : 0 < rkk)
    {j : ℕ} (hgt : jIndex M lam rkk < j) (hjM : j ≤ M) : alphaKj lam rkk j < -1 := by
  by_contra hge; push Not at hge
  have hle := le_min hjM ((neg_one_le_alphaKj_iff hlam hrkk (by omega)).mp hge)
  rw [← jIndex_def] at hle; omega

/-- If `j_k \ge 2`, then `\alpha_k^{(j)} \ge 1` for all `1 \le j < j_k`. -/
theorem alphaKj_ge_one_of_lt_jIndex {M : ℕ} (hM : 2 ≤ M) {lam rkk : ℝ} (hlam : 0 ≤ lam)
    (hrkk : 0 < rkk) (hj0 : 2 ≤ jIndex M lam rkk) {j : ℕ} (hj1 : 1 ≤ j)
    (hjlt : j < jIndex M lam rkk) : 1 ≤ alphaKj lam rkk j := by
  set j₀ := jIndex M lam rkk
  have hj₀_ge : -1 ≤ alphaKj lam rkk j₀ := neg_one_le_alphaKj_jIndex (by omega : 1 ≤ M) hlam hrkk
  have hj₀r : (2 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj0
  have hd : (0 : ℝ) < 2 * (j₀ : ℝ) - 3 := by linarith
  have hcast : ((j₀ - 1 : ℕ) : ℝ) = (j₀ : ℝ) - 1 := by
    rw [Nat.cast_sub (show 1 ≤ j₀ by omega)]; push_cast; ring
  have hid : alphaKj lam rkk (j₀ - 1) =
      ((2 * (j₀ : ℝ) - 1) / (2 * (j₀ : ℝ) - 3)) * alphaKj lam rkk j₀ +
        (4 * (j₀ : ℝ) - 4) / (2 * (j₀ : ℝ) - 3) := by
    rw [alphaKj_def, alphaKj_def, hcast, show 2 * ((j₀ : ℝ) - 1) - 1 = 2 * (j₀ : ℝ) - 3 by ring]
    field_simp [hrkk.ne', show (2 * (j₀ : ℝ) - 1) ≠ 0 by linarith, hd.ne']; ring
  have hprev : 1 ≤ alphaKj lam rkk (j₀ - 1) := by
    have hmul := mul_le_mul_of_nonneg_left hj₀_ge
      (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * (j₀ : ℝ) - 1) hd.le)
    rw [hid]; have : ((2 * (j₀ : ℝ) - 1) / (2 * (j₀ : ℝ) - 3)) * (-1) +
        (4 * (j₀ : ℝ) - 4) / (2 * (j₀ : ℝ) - 3) = 1 := by field_simp [hd.ne']; ring
    linarith
  rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hjlt) with rfl | hlt'
  · exact hprev
  · exact hprev.trans (alphaKj_strictAnti hlam hrkk hj1 hlt').le

/-- If `j_k \le M - 1`, then `\alpha_k^{(j_k)} \le 1`. -/
theorem alphaKj_jIndex_le_one {M : ℕ} (hM : 2 ≤ M) {lam rkk : ℝ} (hlam : 0 ≤ lam)
    (hrkk : 0 < rkk) (hj0 : jIndex M lam rkk ≤ M - 1) :
    alphaKj lam rkk (jIndex M lam rkk) ≤ 1 := by
  set j₀ := jIndex M lam rkk
  have hj₀1 : 1 ≤ j₀ := one_le_jIndex (by omega : 1 ≤ M) lam rkk
  have hnext_lt : alphaKj lam rkk (j₀ + 1) < -1 :=
    alphaKj_lt_neg_one_of_gt_jIndex hlam hrkk (Nat.lt_succ_self j₀) (by omega)
  have hj₀r : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀1
  have hd : (0 : ℝ) < 2 * (j₀ : ℝ) - 1 := by linarith
  have hid : alphaKj lam rkk j₀ =
      ((2 * (j₀ : ℝ) + 1) / (2 * (j₀ : ℝ) - 1)) * alphaKj lam rkk (j₀ + 1) +
        (4 * (j₀ : ℝ)) / (2 * (j₀ : ℝ) - 1) := by
    rw [alphaKj_def, alphaKj_def]; push_cast
    rw [show 2 * ((j₀ : ℝ) + 1) - 1 = 2 * (j₀ : ℝ) + 1 by ring]
    field_simp [hrkk.ne', hd.ne', show (2 * (j₀ : ℝ) + 1) ≠ 0 by linarith]; ring
  have hmul := mul_le_mul_of_nonneg_left hnext_lt.le
    (div_nonneg (by linarith : (0 : ℝ) ≤ 2 * (j₀ : ℝ) + 1) hd.le)
  rw [hid]; have : ((2 * (j₀ : ℝ) + 1) / (2 * (j₀ : ℝ) - 1)) * (-1) +
      (4 * (j₀ : ℝ)) / (2 * (j₀ : ℝ) - 1) = 1 := by field_simp [hd.ne']; ring
  linarith

/-! ### 3. Closed-form success probabilities and Theorem 1 -/

/-- Single-layer success probability `\rho_k^{RB}` of the $L_0$-regularized Babai detector. -/
noncomputable def rhoRB (M : ℕ) (p lam σ rkk : ℝ) : ℝ :=
  let jk := jIndex M lam rkk
  let rbar := rkk / (Real.sqrt 2 * σ)
  let ak := alphaKj lam rkk jk
  p / (2 * (M : ℝ)) + ((M : ℝ) - (jk : ℝ)) * p / (M : ℝ) * TauCeti.Real.erf rbar -
    p / (2 * (M : ℝ)) * TauCeti.Real.erf (ak * rbar) +
    (1 - p) * TauCeti.Real.erf ((2 * (jk : ℝ) - 1 + ak) * rbar)

/-- Definitional expansion of `rhoRB`. -/
theorem rhoRB_def (M : ℕ) (p lam σ rkk : ℝ) :
    rhoRB M p lam σ rkk =
      p / (2 * (M : ℝ)) +
        ((M : ℝ) - (jIndex M lam rkk : ℝ)) * p / (M : ℝ) *
          TauCeti.Real.erf (rkk / (Real.sqrt 2 * σ)) -
        p / (2 * (M : ℝ)) *
          TauCeti.Real.erf (alphaKj lam rkk (jIndex M lam rkk) * (rkk / (Real.sqrt 2 * σ))) +
        (1 - p) * TauCeti.Real.erf ((2 * (jIndex M lam rkk : ℝ) - 1 +
          alphaKj lam rkk (jIndex M lam rkk)) * (rkk / (Real.sqrt 2 * σ))) := by rfl

/-- Single-layer success probability `\rho_k^{BB}` of the unregularized box-constrained Babai
detector. -/
noncomputable def rhoBB (M : ℕ) (p σ rkk : ℝ) : ℝ :=
  let rbar := rkk / (Real.sqrt 2 * σ)
  p / (2 * (M : ℝ)) + ((M : ℝ) - 1) * p / (M : ℝ) * TauCeti.Real.erf rbar +
    (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p) * TauCeti.Real.erf ((1 / 2) * rbar)

/-- Definitional expansion of `rhoBB`. -/
theorem rhoBB_def (M : ℕ) (p σ rkk : ℝ) :
    rhoBB M p σ rkk =
      p / (2 * (M : ℝ)) +
        ((M : ℝ) - 1) * p / (M : ℝ) * TauCeti.Real.erf (rkk / (Real.sqrt 2 * σ)) +
        (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p) *
          TauCeti.Real.erf ((1 / 2) * (rkk / (Real.sqrt 2 * σ))) := by rfl

/-- Joint success probability `P^{RB}(R) = \prod_{k=1}^n \rho_k^{RB}` of `x^{RB}`. -/
noncomputable def successProbRB {n : ℕ} (M : ℕ) (p lam σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ k : Fin n, rhoRB M p lam σ (R k k)

/-- Definitional expansion of `successProbRB`. -/
theorem successProbRB_def {n : ℕ} (M : ℕ) (p lam σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    successProbRB M p lam σ R = ∏ k : Fin n, rhoRB M p lam σ (R k k) := by rfl

/-- Joint success probability `P^{BB}(R) = \prod_{k=1}^n \rho_k^{BB}` of `x^{BB}`. -/
noncomputable def successProbBB {n : ℕ} (M : ℕ) (p σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ k : Fin n, rhoBB M p σ (R k k)

/-- Definitional expansion of `successProbBB`. -/
theorem successProbBB_def {n : ℕ} (M : ℕ) (p σ : ℝ) (R : Matrix (Fin n) (Fin n) ℝ) :
    successProbBB M p σ R = ∏ k : Fin n, rhoBB M p σ (R k k) := by rfl

/-- At `\lambda = 0` with `1 ≤ M`, `\rho_k^{RB}` reduces to `\rho_k^{BB}`. -/
theorem rhoRB_zero_eq_rhoBB {M : ℕ} (hM : 1 ≤ M) (p σ rkk : ℝ) :
    rhoRB M p 0 σ rkk = rhoBB M p σ rkk := by
  rw [rhoRB_def, rhoBB_def, jIndex_zero_lam hM rkk]
  have hα : alphaKj 0 rkk 1 = -1 / 2 := by rw [alphaKj_def]; push_cast; norm_num
  rw [hα]; push_cast
  have h1 : (-1 / 2 : ℝ) * (rkk / (Real.sqrt 2 * σ)) =
      -((1 / 2 : ℝ) * (rkk / (Real.sqrt 2 * σ))) := by ring
  have h2 : (2 * (1 : ℝ) - 1 + -1 / 2) * (rkk / (Real.sqrt 2 * σ)) =
      (1 / 2 : ℝ) * (rkk / (Real.sqrt 2 * σ)) := by ring
  rw [h1, h2, TauCeti.Real.erf_neg]; have hM0 : (M : ℝ) ≠ 0 := by positivity
  field_simp [hM0]; ring

/-- Independent product prior measure of `x^*` on `Fin n → ℤ`. -/
noncomputable def babaiSignalLaw (n M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) : Measure (Fin n → ℤ) :=
  Measure.pi (fun _ : Fin n ↦ constellationIntMeasure M p hM hp0 hpM)

/-- Definitional expansion of `babaiSignalLaw`. -/
theorem babaiSignalLaw_def (n M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) :
    babaiSignalLaw n M p hM hp0 hpM =
      Measure.pi (fun _ : Fin n ↦ constellationIntMeasure M p hM hp0 hpM) := by rfl

/-- Isotropic Gaussian noise measure `N(0, \sigma^2 I_n)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def babaiNoiseLaw (n : ℕ) (σ : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ))

/-- Definitional expansion of `babaiNoiseLaw`. -/
theorem babaiNoiseLaw_def (n : ℕ) (σ : ℝ) :
    babaiNoiseLaw n σ = multivariateGaussian 0 (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) := by rfl

/-- Joint probability measure of `(x^*, \tilde{v})`. -/
noncomputable def babaiJointLaw (n M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (σ : ℝ) :
    Measure ((Fin n → ℤ) × EuclideanSpace ℝ (Fin n)) :=
  (babaiSignalLaw n M p hM hp0 hpM).prod (babaiNoiseLaw n σ)

/-- Definitional expansion of `babaiJointLaw`. -/
theorem babaiJointLaw_def (n M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (σ : ℝ) :
    babaiJointLaw n M p hM hp0 hpM σ =
      (babaiSignalLaw n M p hM hp0 hpM).prod (babaiNoiseLaw n σ) := by rfl

/-- Reduced linear observation `\tilde{y} = R x^* + \tilde{v}`. -/
noncomputable def babaiObs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  R.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (ω.1 k : ℝ))) + ω.2

/-- Definitional expansion of `babaiObs`. -/
theorem babaiObs_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ)
    (ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n)) :
    babaiObs R ω = R.toEuclideanLin (WithLp.toLp 2 (fun k ↦ (ω.1 k : ℝ))) + ω.2 := by rfl

/-! #### Single-coordinate decision helper and event characterization -/

private noncomputable def coordBabaiRB (M : ℕ) (rkk lam c : ℝ) : ℤ :=
  let rx := roundConstellation M c
  let gk := (1 / 2) * rkk ^ 2 * (rx : ℝ) ^ 2 - rkk ^ 2 * (rx : ℝ) * c + lam
  if 0 ≤ gk then 0 else rx

private lemma coordBabaiRB_neg (M : ℕ) (rkk lam c : ℝ) :
    coordBabaiRB M rkk lam (-c) = -coordBabaiRB M rkk lam c := by
  dsimp only [coordBabaiRB]; rw [roundConstellation_neg]; push_cast
  have hgk : (1 / 2) * rkk ^ 2 * (-(roundConstellation M c : ℝ)) ^ 2 -
      rkk ^ 2 * (-(roundConstellation M c : ℝ)) * (-c) + lam =
      (1 / 2) * rkk ^ 2 * (roundConstellation M c : ℝ) ^ 2 -
        rkk ^ 2 * (roundConstellation M c : ℝ) * c + lam := by ring
  rw [hgk]; split_ifs <;> simp

private lemma coordBabaiRB_eq_odd_iff {M j : ℕ} (hj : 1 ≤ j) {rkk lam : ℝ}
    (hrkk : 0 < rkk) (c : ℝ) :
    coordBabaiRB M rkk lam c = 2 * (j : ℤ) - 1 ↔
      roundConstellation M c = 2 * (j : ℤ) - 1 ∧
        alphaKj lam rkk j < c - (2 * (j : ℝ) - 1) := by
  set z : ℤ := 2 * (j : ℤ) - 1
  have hz_pos : (0 : ℤ) < z := by omega
  have hz_ne : z ≠ 0 := hz_pos.ne'
  have hzr : (z : ℝ) = 2 * (j : ℝ) - 1 := by simp [z]
  have hzr_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz_pos
  dsimp only [coordBabaiRB]
  constructor
  · intro h; split_ifs at h with hgk
    · exact absurd h hz_ne.symm
    · have hgk_lt : (1 / 2) * rkk ^ 2 * (roundConstellation M c : ℝ) ^ 2 -
          rkk ^ 2 * (roundConstellation M c : ℝ) * c + lam < 0 := not_le.mp hgk
      rw [h, hzr] at hgk_lt; refine ⟨h, ?_⟩; rw [alphaKj_def]
      have hfac : 0 < rkk ^ 2 * (2 * (j : ℝ) - 1) := mul_pos (sq_pos_of_pos hrkk) (by linarith)
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hfac]; nlinarith
  · rintro ⟨hrx, hgt⟩
    rw [alphaKj_def] at hgt; rw [hrx]; dsimp only [z]; push_cast
    have hfac : 0 < rkk ^ 2 * (2 * (j : ℝ) - 1) := mul_pos (sq_pos_of_pos hrkk) (by linarith)
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hfac] at hgt
    have hgk_lt : (1 / 2) * rkk ^ 2 * (2 * (j : ℝ) - 1) ^ 2 -
        rkk ^ 2 * (2 * (j : ℝ) - 1) * c + lam < 0 := by nlinarith
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgk_lt)

private lemma exists_odd_cell_of_le_two_sub_two {c : ℝ} {J : ℕ}
    (hc1 : 1 / 2 < c) (hc2 : c ≤ 2 * (J : ℝ) - 2) :
    ∃ k : ℕ, 1 ≤ k ∧ k < J ∧ 2 * (k : ℝ) - 2 < c ∧ c ≤ 2 * (k : ℝ) := by
  have hceil_pos : 0 < ⌈c / 2⌉ := Int.ceil_pos.mpr (by linarith)
  have hceil_le : ⌈c / 2⌉ ≤ (J : ℤ) - 1 := Int.ceil_le.mpr (by push_cast; linarith)
  have hcast : (⌈c / 2⌉.toNat : ℝ) = (⌈c / 2⌉ : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hceil_pos.le
  refine ⟨⌈c / 2⌉.toNat, by omega, by omega, ?_, ?_⟩
  · rw [hcast]; linarith [Int.ceil_lt_add_one (c / 2)]
  · rw [hcast]; linarith [Int.le_ceil (c / 2)]

private lemma coordBabaiRB_eq_zero_of_nonneg {M : ℕ} (hM : 1 ≤ M) {rkk lam : ℝ} (hlam : 0 ≤ lam)
    (hrkk : 0 < rkk) {c : ℝ} (hc : 0 ≤ c) :
    coordBabaiRB M rkk lam c = 0 ↔
      c ≤ 2 * (jIndex M lam rkk : ℝ) - 1 + alphaKj lam rkk (jIndex M lam rkk) := by
  set j₀ := jIndex M lam rkk
  have hj₀1 : 1 ≤ j₀ := one_le_jIndex hM lam rkk
  have hj₀M : j₀ ≤ M := jIndex_le M lam rkk
  have hj₀_ge : -1 ≤ alphaKj lam rkk j₀ := neg_one_le_alphaKj_jIndex hM hlam hrkk
  have hB_ge : 1 / 2 ≤ 2 * (j₀ : ℝ) - 1 + alphaKj lam rkk j₀ := by
    rcases eq_or_lt_of_le hj₀1 with hj1 | hj2
    · rw [← hj1]; have := alphaKj_one_ge hlam rkk; push_cast; linarith
    · have : (2 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj2
      linarith
  have hcases :
      coordBabaiRB M rkk lam c = 0 ↔
        c ≤ 1 / 2 ∨ ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧
          roundConstellation M c = 2 * (j : ℤ) - 1 ∧
          c - (2 * (j : ℝ) - 1) ≤ alphaKj lam rkk j := by
    dsimp only [coordBabaiRB]
    by_cases hhalf : c ≤ 1 / 2
    · have hrx0 : roundConstellation M c = 0 :=
        (roundConstellation_eq_zero_iff hM c).mpr (by rw [abs_of_nonneg hc]; exact hhalf)
      have hgk0 : 0 ≤ (1 / 2) * rkk ^ 2 * (0 : ℝ) ^ 2 - rkk ^ 2 * (0 : ℝ) * c + lam := by
        simp [hlam]
      rw [hrx0]; push_cast
      split_ifs with hneg
      · exact iff_of_true rfl (Or.inl hhalf)
      · exact absurd hgk0 hneg
    · have hgt_half : 1 / 2 < c := not_le.mp hhalf
      have hex_j : ∃ j : ℕ, 1 ≤ j ∧ j ≤ M ∧ roundConstellation M c = 2 * (j : ℤ) - 1 := by
        have hpos : 0 < roundConstellation M c := by
          have hne0 : roundConstellation M c ≠ 0 := fun h0 ↦
            hhalf ((abs_of_nonneg hc).symm ▸ (roundConstellation_eq_zero_iff hM c).mp h0)
          rcases le_or_gt 0 (roundConstellation M c) with hge | hlt
          · omega
          · have hopt := (roundConstellation_optimal M c (zero_mem_constellation M)).1
            simp only [Int.cast_zero] at hopt
            have hrc_le : (roundConstellation M c : ℝ) ≤ -1 := by
              exact_mod_cast (by omega : roundConstellation M c ≤ -1)
            rw [abs_of_pos (by linarith : 0 < c - (roundConstellation M c : ℝ)),
              abs_of_pos (by linarith : 0 < c - 0)] at hopt; linarith
        have hmem := roundConstellation_mem_constellation M c
        rw [constellation_def, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_image] at hmem
        rcases hmem with h0 | ⟨k, hk, hkeq⟩ | ⟨k, hk, hkeq⟩
        · omega
        · refine ⟨k + 1, by omega, by have := Finset.mem_range.mp hk; omega, ?_⟩
          push_cast; linarith
        · have := Finset.mem_range.mp hk; omega
      obtain ⟨j, hj1, hjM, hrx⟩ := hex_j
      have hgk_iff :
          0 ≤ (1 / 2) * rkk ^ 2 * (roundConstellation M c : ℝ) ^ 2 -
            rkk ^ 2 * (roundConstellation M c : ℝ) * c + lam ↔
          c - (2 * (j : ℝ) - 1) ≤ alphaKj lam rkk j := by
        have hjr : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hfac : 0 < rkk ^ 2 * (2 * (j : ℝ) - 1) := mul_pos (sq_pos_of_pos hrkk) (by linarith)
        rw [hrx, alphaKj_def]; push_cast
        rw [le_sub_iff_add_le, le_div_iff₀ hfac]; constructor <;> intro h <;> nlinarith
      constructor
      · intro h0; split_ifs at h0 with hgk
        · exact Or.inr ⟨j, hj1, hjM, hrx, hgk_iff.mp hgk⟩
        · omega
      · rintro (hle | ⟨j', hj1', hjM', hrx', hle'⟩)
        · exact absurd hle hhalf
        · obtain rfl : j' = j := by omega
          exact ite_eq_left_iff.mpr fun hnot ↦ absurd (hgk_iff.mpr hle') hnot
  rw [hcases]
  rcases eq_or_lt_of_le (show 1 ≤ M from hM) with rfl | hM2
  · have hj₀_eq : j₀ = 1 := jIndex_one lam rkk
    rw [hj₀_eq]; push_cast; constructor
    · rintro (hle | ⟨j, hj1, hjM, hrx, hle⟩)
      · have := alphaKj_one_ge hlam rkk; linarith
      · obtain rfl : j = 1 := by omega
        push_cast at hle; linarith
    · intro hle; by_cases hhalf : c ≤ 1 / 2
      · exact Or.inl hhalf
      · refine Or.inr ⟨1, le_rfl, le_rfl,
          (roundConstellation_one_eq_one_iff c).mpr (not_le.mp hhalf), ?_⟩; push_cast; linarith
  · constructor
    · rintro (hle | ⟨j, hj1, hjM, hrx, hle⟩)
      · linarith
      · by_cases hj_le : j ≤ j₀
        · rcases eq_or_lt_of_le hj_le with rfl | hj_lt
          · linarith
          · have hα_ge : 1 ≤ alphaKj lam rkk j :=
              alphaKj_ge_one_of_lt_jIndex hM2 hlam hrkk (by omega) hj1 hj_lt
            have hub : c ≤ 2 * (j : ℝ) := by
              rcases eq_or_lt_of_le hj1 with rfl | hj2
              · simpa using ((roundConstellation_eq_one_iff hM2 c).mp hrx).2
              · exact ((roundConstellation_eq_odd_iff hj2 (by omega) c).mp hrx).2
            have hj_le_pred : (j : ℝ) ≤ (j₀ : ℝ) - 1 := by exact_mod_cast Nat.le_sub_one_of_lt hj_lt
            linarith
        · have hj_gt : j₀ < j := not_le.mp hj_le
          have hα_lt : alphaKj lam rkk j < -1 := alphaKj_lt_neg_one_of_gt_jIndex hlam hrkk hj_gt hjM
          have hlb : 2 * (j : ℝ) - 2 < c := by
            rcases eq_or_lt_of_le hjM with rfl | hj_top
            · exact (roundConstellation_eq_top_iff hM2 c).mp hrx
            · exact ((roundConstellation_eq_odd_iff (by omega) hj_top c).mp hrx).1
          linarith
    · intro hle; by_cases hhalf : c ≤ 1 / 2
      · exact Or.inl hhalf
      · refine Or.inr ?_; have hgt_half : 1 / 2 < c := not_le.mp hhalf
        rcases le_or_gt c (2 * (j₀ : ℝ) - 2) with hc_le | hc_gt
        · obtain ⟨k, hk1, hkj₀, hklb, hkub⟩ := exists_odd_cell_of_le_two_sub_two hgt_half hc_le
          have hα_ge : 1 ≤ alphaKj lam rkk k :=
            alphaKj_ge_one_of_lt_jIndex hM2 hlam hrkk (by omega) hk1 hkj₀
          refine ⟨k, hk1, hkj₀.le.trans hj₀M, ?_, by linarith⟩
          rcases eq_or_lt_of_le hk1 with rfl | hk2
          · exact (roundConstellation_eq_one_iff hM2 c).mpr ⟨hgt_half, by simpa using hkub⟩
          · exact (roundConstellation_eq_odd_iff hk2 (hkj₀.trans_le hj₀M) c).mpr ⟨hklb, hkub⟩
        · refine ⟨j₀, hj₀1, hj₀M, ?_, by linarith⟩
          rcases eq_or_lt_of_le hj₀M with hj₀_eqM | hj₀_ltM
          · rw [hj₀_eqM] at hc_gt ⊢; exact (roundConstellation_eq_top_iff hM2 c).mpr hc_gt
          · have hα_le : alphaKj lam rkk j₀ ≤ 1 := alphaKj_jIndex_le_one hM2 hlam hrkk (by omega)
            rcases eq_or_lt_of_le hj₀1 with hj₀_eq1 | hj₀2
            · rw [← hj₀_eq1] at hle hα_le ⊢
              exact (roundConstellation_eq_one_iff hM2 c).mpr
                ⟨hgt_half, by push_cast at hle hα_le ⊢; linarith⟩
            · exact (roundConstellation_eq_odd_iff hj₀2 hj₀_ltM c).mpr ⟨hc_gt, by linarith⟩

private lemma coordBabaiRB_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) {rkk lam : ℝ} (hlam : 0 ≤ lam)
    (hrkk : 0 < rkk) (c : ℝ) :
    coordBabaiRB M rkk lam c = 0 ↔
      |c| ≤ 2 * (jIndex M lam rkk : ℝ) - 1 + alphaKj lam rkk (jIndex M lam rkk) := by
  rcases le_or_gt 0 c with hc | hc
  · rw [abs_of_nonneg hc]; exact coordBabaiRB_eq_zero_of_nonneg hM hlam hrkk hc
  · rw [abs_of_neg hc, ← neg_eq_zero, ← coordBabaiRB_neg]
    exact coordBabaiRB_eq_zero_of_nonneg hM hlam hrkk (by linarith)

/-! #### Single-coordinate success probability calculation -/

private lemma gaussianReal_real_div_Ioi {σ rkk a : ℝ} (hσ : 0 < σ) (hrkk : 0 < rkk) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {v : ℝ | a < v / rkk} =
      (1 / 2) * (1 - TauCeti.Real.erf (a * (rkk / (Real.sqrt 2 * σ)))) := by
  have hset : {v : ℝ | a < v / rkk} = Set.Ioi (a * rkk) := by ext v; simp [lt_div_iff₀ hrkk]
  rw [hset, gaussianReal_real_Ioi hσ, show (a * rkk) / (Real.sqrt 2 * σ) =
    a * (rkk / (Real.sqrt 2 * σ)) by ring]

private lemma gaussianReal_real_div_Ioc {σ rkk a b : ℝ} (hσ : 0 < σ) (hrkk : 0 < rkk)
    (hab : a ≤ b) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {v : ℝ | a < v / rkk ∧ v / rkk ≤ b} =
      (1 / 2) * (TauCeti.Real.erf (b * (rkk / (Real.sqrt 2 * σ))) -
        TauCeti.Real.erf (a * (rkk / (Real.sqrt 2 * σ)))) := by
  have hset : {v : ℝ | a < v / rkk ∧ v / rkk ≤ b} = Set.Ioc (a * rkk) (b * rkk) := by
    ext v; simp [lt_div_iff₀ hrkk, div_le_iff₀ hrkk]
  rw [hset, gaussianReal_real_Ioc hσ (mul_le_mul_of_nonneg_right hab hrkk.le),
    show (a * rkk) / (Real.sqrt 2 * σ) = a * (rkk / (Real.sqrt 2 * σ)) by ring,
    show (b * rkk) / (Real.sqrt 2 * σ) = b * (rkk / (Real.sqrt 2 * σ)) by ring]

private lemma gaussianReal_real_div_abs_le {σ rkk b : ℝ} (hσ : 0 < σ) (hrkk : 0 < rkk)
    (hb : 0 ≤ b) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real {v : ℝ | |v / rkk| ≤ b} =
      TauCeti.Real.erf (b * (rkk / (Real.sqrt 2 * σ))) := by
  have hset : {v : ℝ | |v / rkk| ≤ b} = Set.Icc (-b * rkk) (b * rkk) := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le, le_div_iff₀ hrkk, div_le_iff₀ hrkk]
  rw [hset, gaussianReal_real_Icc hσ (by nlinarith),
    show (b * rkk) / (Real.sqrt 2 * σ) = b * (rkk / (Real.sqrt 2 * σ)) by ring,
    show (-b * rkk) / (Real.sqrt 2 * σ) = -(b * (rkk / (Real.sqrt 2 * σ))) by ring,
    TauCeti.Real.erf_neg]; ring

private lemma odd_branch_prob_eq {M : ℕ} (hM : 2 ≤ M) {lam rkk σ : ℝ} (hlam : 0 ≤ lam)
    (hrkk : 0 < rkk) (hσ : 0 < σ) :
    (∑ j ∈ Finset.Icc 1 M,
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
        {v : ℝ | coordBabaiRB M rkk lam ((2 * (j : ℝ) - 1) + v / rkk) = 2 * (j : ℤ) - 1}) =
      1 / 2 + ((M : ℝ) - (jIndex M lam rkk : ℝ)) * TauCeti.Real.erf (rkk / (Real.sqrt 2 * σ)) -
        (1 / 2) * TauCeti.Real.erf
          (alphaKj lam rkk (jIndex M lam rkk) * (rkk / (Real.sqrt 2 * σ))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩; let μV := gaussianReal 0 v
  set j₀ := jIndex M lam rkk; set γ := rkk / (Real.sqrt 2 * σ)
  have hj₀1 : 1 ≤ j₀ := one_le_jIndex (by omega : 1 ≤ M) lam rkk
  have hj₀M : j₀ ≤ M := jIndex_le M lam rkk
  have hj₀_ge : -1 ≤ alphaKj lam rkk j₀ := neg_one_le_alphaKj_jIndex (by omega : 1 ≤ M) hlam hrkk
  let term : ℕ → ℝ := fun j ↦
    if j < j₀ then 0
    else if j = j₀ then
      (if j = M then (1 / 2) * (1 - TauCeti.Real.erf (alphaKj lam rkk j * γ))
       else (1 / 2) * (TauCeti.Real.erf γ - TauCeti.Real.erf (alphaKj lam rkk j * γ)))
    else (if j = M then (1 / 2) * (1 + TauCeti.Real.erf γ) else TauCeti.Real.erf γ)
  have hterm_j : ∀ j ∈ Finset.Icc 1 M,
      μV.real {v : ℝ | coordBabaiRB M rkk lam ((2 * (j : ℝ) - 1) + v / rkk) = 2 * (j : ℤ) - 1} =
        term j := by
    intro j hj; obtain ⟨hj1, hjM⟩ := Finset.mem_Icc.mp hj; dsimp only [term]
    have hset : {v : ℝ | coordBabaiRB M rkk lam ((2 * (j : ℝ) - 1) + v / rkk) = 2 * (j : ℤ) - 1} =
        if j = 1 then {v : ℝ | max (-1 / 2) (alphaKj lam rkk 1) < v / rkk ∧ v / rkk ≤ 1}
        else if j = M then {v : ℝ | max (-1) (alphaKj lam rkk M) < v / rkk}
        else {v : ℝ | max (-1) (alphaKj lam rkk j) < v / rkk ∧ v / rkk ≤ 1} := by
      ext v; simp only [Set.mem_ofPred_eq]
      rw [coordBabaiRB_eq_odd_iff hj1 hrkk,
        show (2 * (j : ℝ) - 1) + v / rkk - (2 * (j : ℝ) - 1) = v / rkk by ring]
      split_ifs with hj_eq1 hj_eqM
      · subst hj_eq1; push_cast; norm_num; rw [roundConstellation_eq_one_iff hM]
        constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · subst hj_eqM; rw [roundConstellation_eq_top_iff hM]
        simp only [Set.mem_ofPred_eq, max_lt_iff]
        constructor <;> intro h <;> constructor <;> linarith
      · rw [roundConstellation_eq_odd_iff (by omega) (by omega)]
        simp only [Set.mem_ofPred_eq, max_lt_iff]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
    rw [hset]
    by_cases hlt : j < j₀
    · have hα_ge : 1 ≤ alphaKj lam rkk j :=
        alphaKj_ge_one_of_lt_jIndex hM hlam hrkk (by omega) hj1 hlt
      have hemp : (if j = 1 then {v : ℝ | max (-1 / 2) (alphaKj lam rkk 1) < v / rkk ∧ v / rkk ≤ 1}
          else if j = M then {v : ℝ | max (-1) (alphaKj lam rkk M) < v / rkk}
          else {v : ℝ | max (-1) (alphaKj lam rkk j) < v / rkk ∧ v / rkk ≤ 1}) = ∅ := by
        split_ifs with hj_eq1 hj_eqM
        · subst hj_eq1; ext v
          simp only [Set.mem_ofPred_eq, max_lt_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h1⟩, h2⟩; linarith
        · omega
        · ext v; simp only [Set.mem_ofPred_eq, max_lt_iff, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨_, h1⟩, h2⟩; linarith
      rw [hemp]; simp [hlt]
    · by_cases heq : j = j₀
      · rw [heq]; simp only [lt_irrefl, ↓reduceIte]
        by_cases hj_eqM : j₀ = M
        · have hM_ne1 : M ≠ 1 := by omega
          have hmax : max (-1) (alphaKj lam rkk M) = alphaKj lam rkk M := by
            rw [← hj_eqM]; exact max_eq_right hj₀_ge
          rw [hj_eqM]; simp only [hM_ne1, ↓reduceIte, hmax]; exact gaussianReal_real_div_Ioi hσ hrkk
        · have hα_le : alphaKj lam rkk j₀ ≤ 1 := alphaKj_jIndex_le_one hM hlam hrkk (by omega)
          by_cases hj_eq1 : j₀ = 1
          · have hmax : max (-1 / 2) (alphaKj lam rkk 1) = alphaKj lam rkk 1 :=
              max_eq_right (alphaKj_one_ge hlam rkk)
            rw [hj_eq1] at hj_eqM hα_le ⊢; simp only [hj_eqM, ↓reduceIte, hmax]
            dsimp only [μV]; rw [gaussianReal_real_div_Ioc hσ hrkk hα_le, one_mul]
          · have hmax : max (-1) (alphaKj lam rkk j₀) = alphaKj lam rkk j₀ := max_eq_right hj₀_ge
            simp only [hj_eq1, hj_eqM, ↓reduceIte, hmax]
            dsimp only [μV]; rw [gaussianReal_real_div_Ioc hσ hrkk hα_le, one_mul]
      · have hgt : j₀ < j := by omega
        have hj_ne1 : j ≠ 1 := by omega
        have hα_lt : alphaKj lam rkk j < -1 := alphaKj_lt_neg_one_of_gt_jIndex hlam hrkk hgt hjM
        have hmax : max (-1) (alphaKj lam rkk j) = -1 := max_eq_left hα_lt.le
        simp only [hlt, heq, hj_ne1, ↓reduceIte]
        split_ifs with hj_eqM
        · subst hj_eqM; simp only [hmax]
          rw [gaussianReal_real_div_Ioi hσ hrkk, neg_one_mul, TauCeti.Real.erf_neg]; ring
        · simp only [hmax]
          rw [gaussianReal_real_div_Ioc hσ hrkk (by norm_num), one_mul, neg_one_mul,
            TauCeti.Real.erf_neg]; ring
  rw [Finset.sum_congr rfl hterm_j]
  have hsplit1 : Finset.Icc 1 M = Finset.Ico 1 j₀ ∪ Finset.Icc j₀ M := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
  rw [hsplit1, Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_Ico, Finset.mem_Icc] at h1 h2; omega),
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_Ico.mp hj).2], zero_add]
  have hsplit2 : Finset.Icc j₀ M = insert j₀ (Finset.Ioc j₀ M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hsplit2, Finset.sum_insert (by simp)]
  by_cases hj₀_eqM : j₀ = M
  · have hemp : Finset.Ioc j₀ M = ∅ := by
      ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
    rw [hemp, Finset.sum_empty, add_zero]; simp only [lt_irrefl, ↓reduceIte, hj₀_eqM]; ring
  · have hsplit3 : Finset.Ioc j₀ M = Finset.Ioo j₀ M ∪ {M} := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_Ioo, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hsplit3, Finset.sum_union (by simp), Finset.sum_singleton]
    have hsum_mid :
        (∑ j ∈ Finset.Ioo j₀ M, term j) = ((M : ℝ) - (j₀ : ℝ) - 1) * TauCeti.Real.erf γ := by
      have hconst :
          (∑ j ∈ Finset.Ioo j₀ M, term j) = ∑ _j ∈ Finset.Ioo j₀ M, TauCeti.Real.erf γ := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Ioo.mp hj
        dsimp only [term]; simp [not_lt.mpr h1.le, h1.ne', h2.ne]
      rw [hconst, Finset.sum_const, Nat.card_Ioo, nsmul_eq_mul]
      have hcast : ((M - j₀ - 1 : ℕ) : ℝ) = (M : ℝ) - (j₀ : ℝ) - 1 := by
        have := Nat.cast_sub (R := ℝ) (show j₀ ≤ M by omega)
        have := Nat.cast_sub (R := ℝ) (show 1 ≤ M - j₀ by omega); push_cast at *; linarith
      rw [hcast]
    rw [hsum_mid]; simp only [lt_irrefl, hj₀_eqM, show ¬ M < j₀ by omega, Ne.symm hj₀_eqM,
      ↓reduceIte]; ring

private lemma measurable_roundConstellation (M : ℕ) : Measurable (roundConstellation M) := by
  have hceil : Measurable (fun x : ℝ ↦ ⌈x / 2⌉) :=
    (Monotone.measurable fun _ _ h ↦ Int.ceil_le_ceil h).comp (measurable_id.div_const 2)
  have hpos : Measurable (fun x : ℝ ↦
      if M = 0 then (0 : ℤ) else if x ≤ 1 / 2 then 0 else 2 * (min M ⌈x / 2⌉.toNat : ℤ) - 1) :=
    Measurable.ite (by by_cases hM0 : M = 0 <;> simp [hM0]) measurable_const
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
        ((measurable_from_top (f := fun z : ℤ ↦ 2 * (min M z.toNat : ℤ) - 1)).comp hceil))
  rw [funext fun x ↦ roundConstellation_def M x]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) hpos
    (measurable_from_top.comp (hpos.comp measurable_neg))

private lemma measurableSet_coordBabaiRB_eq_fst (M : ℕ) (rkk lam : ℝ) :
    MeasurableSet {q : ℤ × ℝ | coordBabaiRB M rkk lam ((q.1 : ℝ) + q.2 / rkk) = q.1} := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  have h1 : Measurable (fun q : ℤ × ℝ ↦ (q.1 : ℝ) + q.2 / rkk) :=
    (hcast.comp measurable_fst).add (measurable_snd.div_const rkk)
  have h2 : Measurable (fun q : ℤ × ℝ ↦ (roundConstellation M ((q.1 : ℝ) + q.2 / rkk) : ℝ)) :=
    hcast.comp ((measurable_roundConstellation M).comp h1)
  refine measurableSet_eq_fun ?_ measurable_fst
  simp only [coordBabaiRB]
  exact Measurable.ite (measurableSet_le measurable_const
    (((measurable_const.mul (h2.pow_const 2)).sub ((measurable_const.mul h2).mul h1)).add
      measurable_const)) measurable_const ((measurable_roundConstellation M).comp h1)

private lemma coordSuccessProb_eq_rhoRB {M : ℕ} (hM : 1 ≤ M) {p lam σ rkk : ℝ}
    (hp0 : 0 < p) (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hlam : 0 ≤ lam)
    (hσ : 0 < σ) (hrkk : 0 < rkk) :
    ((constellationIntMeasure M p hM hp0 hpM).prod
      (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).real
        {q : ℤ × ℝ | coordBabaiRB M rkk lam ((q.1 : ℝ) + q.2 / rkk) = q.1} =
      rhoRB M p lam σ rkk := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μX := constellationIntMeasure M p hM hp0 hpM; let μV := gaussianReal 0 v
  set S : Set (ℤ × ℝ) := {q : ℤ × ℝ | coordBabaiRB M rkk lam ((q.1 : ℝ) + q.2 / rkk) = q.1}
  have hS_meas : MeasurableSet S := measurableSet_coordBabaiRB_eq_fst M rkk lam
  change (μX.prod μV).real S = rhoRB M p lam σ rkk
  rw [measureReal_prod_eq_tsum_constellation hS_meas]
  set posSet := (Finset.range M).image (fun j : ℕ ↦ 2 * (j : ℤ) + 1)
  set negSet := (Finset.range M).image (fun j : ℕ ↦ -(2 * (j : ℤ) + 1))
  have hdisj_pn : Disjoint posSet negSet := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨j₂, _, h⟩ := Finset.mem_image.mp hz2; omega
  have hnot0 : (0 : ℤ) ∉ posSet ∪ negSet := by
    simp only [Finset.mem_union, posSet, negSet, Finset.mem_image]
    rintro (⟨j, _, h⟩ | ⟨j, _, h⟩) <;> omega
  rw [constellation_def, Finset.sum_insert hnot0, Finset.sum_union hdisj_pn,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ by exact_mod_cast (by linarith : (j₁ : ℤ) = (j₂ : ℤ))),
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ by exact_mod_cast (by linarith : (j₁ : ℤ) = (j₂ : ℤ)))]
  have hsym_v : ∀ z : ℤ, μV.real {v : ℝ | (-z, v) ∈ S} = μV.real {v : ℝ | (z, v) ∈ S} := fun z ↦ by
    have hmap : μV.map Neg.neg = μV := by simpa [μV] using gaussianReal_map_neg (μ := 0) (v := v)
    have hpre : Neg.neg ⁻¹' (Prod.mk z ⁻¹' S) = {v : ℝ | (-z, v) ∈ S} := by
      ext x; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Int.cast_neg]
      rw [show (-z : ℝ) + x / rkk = -((z : ℝ) + (-x) / rkk) by ring, coordBabaiRB_neg, neg_inj]
    rw [← hpre, ← map_measureReal_apply measurable_neg (hS_meas.preimage measurable_prodMk_left),
      hmap]; rfl
  have hmem_pos : ∀ j ∈ Finset.range M, 2 * (j : ℤ) + 1 ∈ constellation M := fun j hj ↦ by
    rw [constellation_def]; exact Finset.mem_insert_of_mem
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))
  have hsum_neg :
      (∑ j ∈ Finset.range M,
          μX.real {-(2 * (j : ℤ) + 1)} * μV.real {v : ℝ | (-(2 * (j : ℤ) + 1), v) ∈ S}) =
        ∑ j ∈ Finset.range M,
          μX.real {2 * (j : ℤ) + 1} * μV.real {v : ℝ | (2 * (j : ℤ) + 1, v) ∈ S} := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hmem_neg : -(2 * (j : ℤ) + 1) ∈ constellation M := by
      rw [constellation_def]; exact Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
    rw [constellationIntMeasure_real_singleton_of_mem hM hp0 hpM hmem_neg,
      constellationIntMeasure_real_singleton_of_mem hM hp0 hpM (hmem_pos j hj),
      constellationWeight_neg, hsym_v]
  have hw0 : μX.real {0} = 1 - p := by
    rw [constellationIntMeasure_real_singleton_of_mem hM hp0 hpM (zero_mem_constellation M),
      constellationWeight_zero]
  have hw_odd : ∀ j ∈ Finset.range M, μX.real {2 * (j : ℤ) + 1} = p / (2 * (M : ℝ)) := fun j hj ↦ by
    rw [constellationIntMeasure_real_singleton_of_mem hM hp0 hpM (hmem_pos j hj),
      constellationWeight_of_ne_zero M p (by omega)]
  rw [hsum_neg, hw0, Finset.sum_congr rfl fun j hj ↦ by rw [hw_odd j hj], ← Finset.mul_sum]
  set j₀ := jIndex M lam rkk; set γ := rkk / (Real.sqrt 2 * σ)
  have hB_nonneg : 0 ≤ 2 * (j₀ : ℝ) - 1 + alphaKj lam rkk j₀ := by
    have : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast one_le_jIndex hM lam rkk
    linarith [neg_one_le_alphaKj_jIndex hM hlam hrkk]
  have hp0_prob : μV.real {v : ℝ | ((0 : ℤ), v) ∈ S} =
      TauCeti.Real.erf ((2 * (j₀ : ℝ) - 1 + alphaKj lam rkk j₀) * γ) := by
    have hset : {v : ℝ | ((0 : ℤ), v) ∈ S} =
        {v : ℝ | |v / rkk| ≤ 2 * (j₀ : ℝ) - 1 + alphaKj lam rkk j₀} := by
      ext v; simp only [S, Set.mem_ofPred_eq, Int.cast_zero, zero_add]
      exact coordBabaiRB_eq_zero_iff hM hlam hrkk (v / rkk)
    rw [hset, gaussianReal_real_div_abs_le hσ hrkk hB_nonneg]
  have hreindex :
      (∑ j ∈ Finset.range M, μV.real {v : ℝ | (2 * (j : ℤ) + 1, v) ∈ S}) =
        ∑ j ∈ Finset.Icc 1 M,
          μV.real {v : ℝ |
            coordBabaiRB M rkk lam ((2 * (j : ℝ) - 1) + v / rkk) = 2 * (j : ℤ) - 1} := by
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; exact ⟨j - 1, by omega, by omega⟩)
      (fun j _ ↦ by simp only [S, Set.mem_ofPred_eq]; congr 2; ext v; push_cast; ring_nf)
  rw [hp0_prob, hreindex]
  rcases eq_or_lt_of_le hM with rfl | hM2
  · have hj₀_eq : j₀ = 1 := jIndex_one lam rkk
    dsimp only [j₀] at hj₀_eq ⊢
    rw [Finset.Icc_self, Finset.sum_singleton, hj₀_eq, rhoRB_def, hj₀_eq]; push_cast
    have hset1 :
        {v : ℝ | coordBabaiRB 1 rkk lam (1 + v / rkk) = 1} =
          {v : ℝ | alphaKj lam rkk 1 < v / rkk} := by
      ext v; change coordBabaiRB 1 rkk lam (1 + v / rkk) = 1 ↔ alphaKj lam rkk 1 < v / rkk
      have hiff := coordBabaiRB_eq_odd_iff (M := 1) (j := 1) (lam := lam) le_rfl hrkk (1 + v / rkk)
      push_cast at hiff; norm_num at hiff; rw [hiff, roundConstellation_one_eq_one_iff]
      have hα1 : -1 / 2 ≤ alphaKj lam rkk 1 := alphaKj_one_ge hlam rkk
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨by linarith, h⟩⟩
    rw [show (2 * (1 : ℝ) - 1 : ℝ) = 1 by norm_num, hset1, gaussianReal_real_div_Ioi hσ hrkk]
    dsimp only [γ]; ring
  · rw [odd_branch_prob_eq hM2 hlam hrkk hσ, rhoRB_def]
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    dsimp only [j₀, γ]; field_simp [hM0]; ring
where
  measureReal_prod_eq_tsum_constellation {M : ℕ} {p : ℝ} {hM : 1 ≤ M} {hp0 : 0 < p}
      {hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)}
      {μV : Measure ℝ} [IsProbabilityMeasure μV] {S : Set (ℤ × ℝ)} (hS : MeasurableSet S) :
      ((constellationIntMeasure M p hM hp0 hpM).prod μV).real S =
        ∑ z ∈ constellation M,
          (constellationIntMeasure M p hM hp0 hpM).real {z} * μV.real {v : ℝ | (z, v) ∈ S} := by
    set μX := constellationIntMeasure M p hM hp0 hpM
    rw [measureReal_def, Measure.prod_apply hS, lintegral_countable']
    have hsupp : ∀ z : ℤ, z ∉ constellation M → μX {z} = 0 := fun z hz ↦ by
      have h0 := constellationIntMeasure_real_singleton_of_notMem hM hp0 hpM hz
      rw [measureReal_def] at h0
      exact (@ENNReal.toReal_eq_zero_iff (μX {z})).mp h0 |>.resolve_right (measure_ne_top _ _)
    rw [tsum_eq_sum (s := constellation M) fun z hz ↦ by simp [hsupp z hz],
      ENNReal.toReal_sum fun z _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [ENNReal.toReal_mul, mul_comm, measureReal_def, measureReal_def]; rfl

/-! #### Product-measure decomposition and backward induction -/

private lemma babaiNoiseLaw_eq_map_pi (n : ℕ) (σ : ℝ) :
    babaiNoiseLaw n σ =
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map (WithLp.toLp 2) := by
  rw [babaiNoiseLaw_def]
  have hscale :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) (1 : Matrix (Fin n) (Fin n) ℝ)).map
          (fun z ↦ (0 : EuclideanSpace ℝ (Fin n)) + σ • z) := by
    rw [TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin n)) Matrix.PosSemidef.one 0 σ]; simp
  rw [hscale, TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (by fun_prop) (by fun_prop)]
  have h1 : gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ = (gaussianReal 0 1).map (fun x ↦ σ * x) := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]; rfl
  have hpi :
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) =
        (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map (fun x k ↦ σ * x k) := by
    rw [Measure.pi_map_pi (fun _ ↦ by fun_prop)]; congr 1; funext _; exact h1
  rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]; congr 1; funext x; ext k; simp

private lemma measure_pi_prod_pi {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    (μ : ∀ i, Measure (α i)) (ν : ∀ i, Measure (β i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi μ).prod (Measure.pi ν) =
      (Measure.pi fun i ↦ (μ i).prod (ν i)).map
        (fun f : ∀ i, α i × β i ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)) := by
  classical
  set φ : (∀ i, α i × β i) → (∀ i, α i) × (∀ i, β i) :=
    fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
  have hmeas : Measurable φ := by unfold φ; fun_prop
  symm; refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hB_eq : ∀ B : ∀ i, Set (β i), (∀ i, MeasurableSet (B i)) →
      (Measure.pi fun i ↦ (μ i).prod (ν i)) (φ ⁻¹' (s ×ˢ Set.univ.pi B)) =
        (Measure.pi μ) s * (Measure.pi ν) (Set.univ.pi B) := by
    intro B hBm; revert s hs
    refine MeasurableSpace.induction_on_inter
      (C := fun s _ ↦ (Measure.pi fun i ↦ (μ i).prod (ν i)) (φ ⁻¹' (s ×ˢ Set.univ.pi B)) =
        (Measure.pi μ) s * (Measure.pi ν) (Set.univ.pi B))
      (s := Set.univ.pi '' Set.univ.pi fun i ↦ {s | MeasurableSet s})
      (m := MeasurableSpace.pi) generateFrom_pi.symm ?_ ?_ ?_ ?_ ?_
    · rintro _ ⟨A₁, hA₁, rfl⟩ _ ⟨A₂, hA₂, rfl⟩ _
      exact ⟨fun i ↦ A₁ i ∩ A₂ i, fun i _ ↦ (hA₁ i trivial).inter (hA₂ i trivial),
        by ext y; simp [Set.mem_pi, forall_and]⟩
    · simp
    · rintro _ ⟨A, _, rfl⟩
      have hpre : φ ⁻¹' (Set.univ.pi A ×ˢ Set.univ.pi B) =
          Set.univ.pi (fun i ↦ A i ×ˢ B i) := by ext f; simp [φ, Set.mem_pi, forall_and]
      rw [hpre, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ Measure.prod_prod (A i) (B i)
    · intro s hs ih
      have hpre : φ ⁻¹' (sᶜ ×ˢ Set.univ.pi B) =
          (φ ⁻¹' (Set.univ ×ˢ Set.univ.pi B)) \ (φ ⁻¹' (s ×ˢ Set.univ.pi B)) := by
        ext f; simp; tauto
      have hsub : φ ⁻¹' (s ×ˢ Set.univ.pi B) ⊆ φ ⁻¹' (Set.univ ×ˢ Set.univ.pi B) :=
        Set.preimage_mono (Set.prod_mono_left (Set.subset_univ _))
      have huniv_eq : φ ⁻¹' (Set.univ ×ˢ Set.univ.pi B) =
          Set.univ.pi (fun i ↦ Set.univ ×ˢ B i) := by ext f; simp [φ, Set.mem_pi]
      rw [hpre, measure_sdiff hsub (hmeas (hs.prod (MeasurableSet.univ_pi hBm))).nullMeasurableSet
        (measure_ne_top _ _), ih, huniv_eq, Measure.pi_pi, Measure.pi_pi,
        measure_compl hs (measure_ne_top _ _), measure_univ,
        Finset.prod_congr rfl (fun i _ ↦ by rw [Measure.prod_prod, measure_univ, one_mul])]
      symm
      rw [ENNReal.sub_mul (fun _ _ ↦ ENNReal.prod_ne_top fun i _ ↦ measure_ne_top (ν i) (B i)),
        one_mul]
    · intro f hd hf ih
      have hpre : φ ⁻¹' ((⋃ n, f n) ×ˢ Set.univ.pi B) = ⋃ n, φ ⁻¹' (f n ×ˢ Set.univ.pi B) := by
        ext x; simp
      have hd' : Pairwise (Function.onFun Disjoint fun n ↦ φ ⁻¹' (f n ×ˢ Set.univ.pi B)) :=
        fun i j hij ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
          Set.disjoint_left.mp (hd hij) hx₁.1 hx₂.1
      rw [hpre, measure_iUnion hd' fun n ↦ hmeas ((hf n).prod (MeasurableSet.univ_pi hBm)),
        measure_iUnion hd hf, ← ENNReal.tsum_mul_right]; exact tsum_congr ih
  revert t ht
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦
      (Measure.pi fun i ↦ (μ i).prod (ν i)) (φ ⁻¹' (s ×ˢ t)) = (Measure.pi μ) s * (Measure.pi ν) t)
    (s := Set.univ.pi '' Set.univ.pi fun i ↦ {s | MeasurableSet s})
    (m := MeasurableSpace.pi) generateFrom_pi.symm ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ _
    exact ⟨fun i ↦ A i ∩ B i, fun i _ ↦ (hA i trivial).inter (hB i trivial),
      by ext y; simp [Set.mem_pi, forall_and]⟩
  · simp
  · rintro _ ⟨B, hB, rfl⟩; exact hB_eq B fun i ↦ hB i trivial
  · intro t ht ih
    have hpre : φ ⁻¹' (s ×ˢ tᶜ) = (φ ⁻¹' (s ×ˢ Set.univ)) \ (φ ⁻¹' (s ×ˢ t)) := by
      ext f; simp; tauto
    have hsub : φ ⁻¹' (s ×ˢ t) ⊆ φ ⁻¹' (s ×ˢ Set.univ) :=
      Set.preimage_mono (Set.prod_mono_right (Set.subset_univ _))
    have huniv_meas :
        (Measure.pi fun i ↦ (μ i).prod (ν i)) (φ ⁻¹' (s ×ˢ Set.univ)) = (Measure.pi μ) s := by
      have huniv_pi : (Set.univ : Set (∀ i, β i)) = Set.univ.pi fun _ ↦ Set.univ := by ext; simp
      rw [huniv_pi, hB_eq _ fun _ ↦ MeasurableSet.univ, ← huniv_pi, measure_univ, mul_one]
    rw [hpre, measure_sdiff hsub (hmeas (hs.prod ht)).nullMeasurableSet (measure_ne_top _ _),
      ih, huniv_meas, measure_compl ht (measure_ne_top _ _), measure_univ,
      ENNReal.mul_sub (fun _ _ ↦ measure_ne_top _ _), mul_one]
  · intro f hd hf ih
    have hpre : φ ⁻¹' (s ×ˢ ⋃ n, f n) = ⋃ n, φ ⁻¹' (s ×ˢ f n) := by ext x; simp
    have hd' : Pairwise (Function.onFun Disjoint fun n ↦ φ ⁻¹' (s ×ˢ f n)) :=
      fun i j hij ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        Set.disjoint_left.mp (hd hij) hx₁.2 hx₂.2
    rw [hpre, measure_iUnion hd' fun n ↦ hmeas (hs.prod (hf n)),
      measure_iUnion hd hf, ← ENNReal.tsum_mul_left]; exact tsum_congr ih

private lemma babaiJointLaw_eq_map_pi (n M : ℕ) (p : ℝ) (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (σ : ℝ) :
    babaiJointLaw n M p hM hp0 hpM σ =
      (Measure.pi fun _ : Fin n ↦
        (constellationIntMeasure M p hM hp0 hpM).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).map
          (fun f : Fin n → ℤ × ℝ ↦ (fun k ↦ (f k).1, WithLp.toLp 2 (fun k ↦ (f k).2))) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let μX := Measure.pi fun _ : Fin n ↦ constellationIntMeasure M p hM hp0 hpM
  let μV := Measure.pi fun _ : Fin n ↦ gaussianReal 0 v
  rw [babaiJointLaw_def, babaiSignalLaw_def, babaiNoiseLaw_eq_map_pi]
  change μX.prod (μV.map (WithLp.toLp 2)) = _
  rw [← Measure.map_id (μ := μX),
    Measure.map_prod_map μX μV measurable_id (WithLp.measurable_toLp 2 (Fin n → ℝ)),
    measure_pi_prod_pi (μ := fun _ : Fin n ↦ constellationIntMeasure M p hM hp0 hpM)
      (ν := fun _ : Fin n ↦ gaussianReal 0 v),
    Measure.map_map (by fun_prop) (by fun_prop)]; rfl

private lemma babaiCk_eq_of_upperTriangular {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (hRdiag : ∀ k, R k k ≠ 0)
    (ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n)) (lam : ℝ) (k : Fin n)
    (hind : ∀ j : Fin n, k < j → babaiRB M R (babaiObs R ω) lam j = ω.1 j) :
    babaiCk M R (babaiObs R ω) lam k = (ω.1 k : ℝ) + ω.2.ofLp k / R k k := by
  rw [babaiCk_def, Finset.sum_congr rfl fun j hj ↦ by rw [hind j (Finset.mem_filter.mp hj).2],
    babaiObs_def]
  have hobs : (R.toEuclideanLin (WithLp.toLp 2 (fun j ↦ (ω.1 j : ℝ))) + ω.2).ofLp k =
      R k k * (ω.1 k : ℝ) + (∑ j with k < j, R k j * (ω.1 j : ℝ)) + ω.2.ofLp k := by
    change (R.mulVec (fun j ↦ (ω.1 j : ℝ))) k + ω.2.ofLp k = _
    simp only [Matrix.mulVec, dotProduct]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]; congr 1; congr 1
    refine (Finset.sum_subset (fun j hj ↦ Finset.mem_erase.mpr
      ⟨(Finset.mem_filter.mp hj).2.ne', Finset.mem_univ j⟩) fun j hj hnot ↦ ?_).symm
    have hlt : j < k := lt_of_le_of_ne
      (not_lt.mp fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
      (Finset.mem_erase.mp hj).1
    rw [hR hlt, zero_mul]
  rw [hobs]; field_simp [hRdiag k]; ring

private lemma measurable_babaiRB {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    (k : Fin n) :
    Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦ babaiRB M R yTilde lam k) := by
  have hcast_meas : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  have hround_meas : Measurable (roundConstellation M) := measurable_roundConstellation M
  have haux : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d →
      Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦ babaiRB M R yTilde lam i) := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi
      have hind : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
          Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦
            R i j * (babaiRB M R yTilde lam j : ℝ)) := by
        intro j hj; have hlt := (Finset.mem_filter.mp hj).2; have := j.isLt
        exact measurable_const.mul (hcast_meas.comp (ih (n - 1 - j.val) (by omega) j rfl))
      have hck : Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦ babaiCk M R yTilde lam i) := by
        simp only [babaiCk_def]
        exact (((measurable_pi_apply i).comp (WithLp.measurable_ofLp 2 (Fin n → ℝ))).sub
          (Finset.measurable_sum _ hind)).div_const (R i i)
      have hrx : Measurable (fun yTilde : EuclideanSpace ℝ (Fin n) ↦
          (roundConstellation M (babaiCk M R yTilde lam i) : ℝ)) :=
        hcast_meas.comp (hround_meas.comp hck)
      rw [funext fun yTilde ↦ babaiRB_apply M R yTilde lam i]
      simp only [babaiGk_def]
      exact Measurable.ite (measurableSet_le measurable_const
        (((measurable_const.mul (hrx.pow_const 2)).sub ((measurable_const.mul hrx).mul hck)).add
          measurable_const)) measurable_const (hround_meas.comp hck)
  exact haux (n - 1 - k.val) k rfl

private noncomputable def piPairToBabai {n : ℕ} (f : Fin n → ℤ × ℝ) :
    (Fin n → ℤ) × EuclideanSpace ℝ (Fin n) :=
  (fun k ↦ (f k).1, WithLp.toLp 2 (fun k ↦ (f k).2))

private lemma measurable_piPairToBabai (n : ℕ) : Measurable (@piPairToBabai n) :=
  (Measurable.of_eval fun k ↦ measurable_fst.comp (measurable_pi_apply k)).prodMk
    ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp
      (Measurable.of_eval fun k ↦ measurable_snd.comp (measurable_pi_apply k)))

private lemma measurable_babaiObs {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    Measurable (babaiObs R) := by
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  refine ((WithLp.measurable_toLp 2 (Fin n → ℝ)).comp (Measurable.of_eval fun i ↦ ?_)).add
    measurable_snd
  change Measurable (fun ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n) ↦
    ∑ j : Fin n, R i j * (ω.1 j : ℝ))
  exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    (hcast.comp ((measurable_pi_apply j).comp measurable_fst))

private noncomputable def babaiSuffixEvent {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (m : ℕ) : Set (Fin n → ℤ × ℝ) :=
  {f : Fin n → ℤ × ℝ |
    ∀ k : Fin n, m ≤ k.val → babaiRB M R (babaiObs R (piPairToBabai f)) lam k = (f k).1}

private lemma measurableSet_babaiSuffixEvent {n : ℕ} (M : ℕ) (R : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (m : ℕ) : MeasurableSet (babaiSuffixEvent M R lam m) := by
  rw [show babaiSuffixEvent M R lam m = ⋂ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val),
    {f : Fin n → ℤ × ℝ | babaiRB M R (babaiObs R (piPairToBabai f)) lam k = (f k).1} by
      ext f; simp [babaiSuffixEvent]]
  refine Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_eq_fun
    ((measurable_babaiRB M R lam k).comp
      ((measurable_babaiObs R).comp (measurable_piPairToBabai n)))
    (measurable_fst.comp (measurable_pi_apply k))

private lemma babaiSuffixEvent_mem_congr {n : ℕ} (M : ℕ) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.IsUpperTriangular) (lam : ℝ) (m : ℕ) {f₁ f₂ : Fin n → ℤ × ℝ}
    (hf : ∀ k : Fin n, m ≤ k.val → f₁ k = f₂ k) :
    f₁ ∈ babaiSuffixEvent M R lam m ↔ f₂ ∈ babaiSuffixEvent M R lam m := by
  have hrb : ∀ d : ℕ, ∀ i : Fin n, n - 1 - i.val = d → m ≤ i.val →
      babaiRB M R (babaiObs R (piPairToBabai f₁)) lam i =
        babaiRB M R (babaiObs R (piPairToBabai f₂)) lam i := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hi hmi
      have hobs_i : (babaiObs R (piPairToBabai f₁)).ofLp i =
          (babaiObs R (piPairToBabai f₂)).ofLp i := by
        change (R.mulVec (fun j ↦ ((f₁ j).1 : ℝ))) i + (f₁ i).2 =
          (R.mulVec (fun j ↦ ((f₂ j).1 : ℝ))) i + (f₂ i).2
        simp only [Matrix.mulVec, dotProduct]; rw [hf i hmi]; congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hlt : j < i
        · simp [hR hlt]
        · rw [hf j (by have := Fin.le_def.mp (not_lt.mp hlt); omega)]
      have hck_i : babaiCk M R (babaiObs R (piPairToBabai f₁)) lam i =
          babaiCk M R (babaiObs R (piPairToBabai f₂)) lam i := by
        simp only [babaiCk_def, hobs_i]; congr 1; congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hlt := (Finset.mem_filter.mp hj).2; have := j.isLt; have := Fin.lt_def.mp hlt
        rw [ih (n - 1 - j.val) (by omega) j rfl (by omega)]
      rw [babaiRB_apply, babaiRB_apply, babaiGk_def, babaiGk_def, hck_i]
  simp only [babaiSuffixEvent, Set.mem_ofPred_eq]
  exact ⟨fun h k hk ↦ by rw [← hrb (n - 1 - k.val) k rfl hk, h k hk, hf k hk],
    fun h k hk ↦ by rw [hrb (n - 1 - k.val) k rfl hk, h k hk, ← hf k hk]⟩

private lemma babaiSuffixEvent_prob {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hlam : 0 ≤ lam)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (hRdiag : ∀ k, 0 < R k k)
    (d m : ℕ) (hd : n - m = d) (hm : m ≤ n) :
    (Measure.pi fun _ : Fin n ↦
      (constellationIntMeasure M p hM hp0 hpM).prod (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)).real
        (babaiSuffixEvent M R lam m) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ m ≤ k.val), rhoRB M p lam σ (R k k) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (Measure.pi fun _ : Fin n ↦
    (constellationIntMeasure M p hM hp0 hpM).prod (gaussianReal 0 v)).real
      (babaiSuffixEvent M R lam m) = _
  induction d generalizing n m with
  | zero =>
    obtain rfl : m = n := by omega
    rw [show babaiSuffixEvent M R lam m = Set.univ by
        ext f; simp only [babaiSuffixEvent, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; omega,
      show Finset.univ.filter (fun k : Fin m ↦ m ≤ k.val) = ∅ by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega,
      Finset.prod_empty]; exact probReal_univ
  | succ d ih =>
    have hm_lt : m < n := by omega
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    let k₀ : Fin (n' + 1) := ⟨m, hm_lt⟩
    rw [show Finset.univ.filter (fun k : Fin (n' + 1) ↦ m ≤ k.val) =
        insert k₀ (Finset.univ.filter (fun k : Fin (n' + 1) ↦ m + 1 ≤ k.val)) by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, k₀]; omega,
      Finset.prod_insert (by simp [k₀]), ← ih hR hRdiag (m + 1) (by omega) (by omega)]
    let μ₁D := (constellationIntMeasure M p hM hp0 hpM).prod (gaussianReal 0 v)
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n' + 1) ↦ ℤ × ℝ) k₀
    have hmp : MeasurePreserving e (Measure.pi fun _ ↦ μ₁D)
        (μ₁D.prod (Measure.pi fun _ : Fin n' ↦ μ₁D)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n' + 1) ↦ μ₁D) k₀
    let A₁ : Set (ℤ × ℝ) :=
      {q : ℤ × ℝ | coordBabaiRB M (R k₀ k₀) lam ((q.1 : ℝ) + q.2 / R k₀ k₀) = q.1}
    let A₂ : Set (Fin n' → ℤ × ℝ) := {g | e.symm (0, g) ∈ babaiSuffixEvent M R lam (m + 1)}
    have hA₁_meas : MeasurableSet A₁ := measurableSet_coordBabaiRB_eq_fst M (R k₀ k₀) lam
    have hA₂_meas : MeasurableSet A₂ :=
      (measurableSet_babaiSuffixEvent M R lam (m + 1)).preimage
        (e.symm.measurable.comp measurable_prodMk_left)
    have hsymm_eq : ∀ (q : ℤ × ℝ) (g : Fin n' → ℤ × ℝ) (k : Fin (n' + 1)),
        k ≠ k₀ → (e.symm (q, g)) k = (e.symm (0, g)) k := fun q g k hk ↦ by
      obtain ⟨i, rfl⟩ := @Fin.exists_succAbove_eq n' k k₀ hk
      change (e (e.symm (q, g))).2 i = (e (e.symm (0, g))).2 i; simp
    have hpre_eq : e ⁻¹' (A₁ ×ˢ A₂) = babaiSuffixEvent M R lam m := by
      ext f
      have hf_agree :
          ∀ k : Fin (n' + 1), m + 1 ≤ k.val → e.symm (0, (e f).2) k = f k := fun k hk ↦ by
        obtain ⟨i, rfl⟩ := @Fin.exists_succAbove_eq n' k k₀
          (fun h ↦ by rw [h] at hk; dsimp only [k₀] at hk; omega)
        change (e (e.symm (0, (e f).2))).2 i = (e f).2 i; simp
      have hcongr := babaiSuffixEvent_mem_congr M hR lam (m + 1) hf_agree
      simp only [Set.mem_preimage, Set.mem_prod, A₁, A₂, Set.mem_ofPred_eq]; rw [hcongr]
      change coordBabaiRB M (R k₀ k₀) lam (((f k₀).1 : ℝ) + (f k₀).2 / R k₀ k₀) = (f k₀).1 ∧
        (∀ k : Fin (n' + 1), m + 1 ≤ k.val →
          babaiRB M R (babaiObs R (piPairToBabai f)) lam k = (f k).1) ↔
        (∀ k : Fin (n' + 1), m ≤ k.val →
          babaiRB M R (babaiObs R (piPairToBabai f)) lam k = (f k).1)
      refine ⟨?_, fun hall ↦ ⟨?_, fun k hk ↦ hall k (by omega)⟩⟩
      · rintro ⟨hk₀, hrest⟩ k hk; rcases eq_or_lt_of_le hk with heq | hgt
        · obtain rfl : k = k₀ := Fin.ext heq.symm
          have hck := babaiCk_eq_of_upperTriangular M hR (fun j ↦ (hRdiag j).ne')
            (piPairToBabai f) lam k₀ (fun j hj ↦ hrest j (Fin.lt_def.mp hj))
          rw [babaiRB_apply]; dsimp only [coordBabaiRB] at hk₀ ⊢; rw [babaiGk_def, hck]; exact hk₀
        · exact hrest k hgt
      · have hck := babaiCk_eq_of_upperTriangular M hR (fun j ↦ (hRdiag j).ne')
          (piPairToBabai f) lam k₀
          (fun j hj ↦ hall j (by have := Fin.lt_def.mp hj; dsimp only [k₀] at this; omega))
        have hrb := hall k₀ le_rfl; rw [babaiRB_apply, babaiGk_def, hck] at hrb; exact hrb
    have hprod_eq : (Measure.pi fun _ : Fin (n' + 1) ↦ μ₁D).real (babaiSuffixEvent M R lam m) =
        μ₁D.real A₁ * (Measure.pi fun _ : Fin n' ↦ μ₁D).real A₂ := by
      rw [← hpre_eq, hmp.measureReal_preimage (hA₁_meas.prod hA₂_meas).nullMeasurableSet,
        measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def]
    have hA₂_prob : (Measure.pi fun _ : Fin n' ↦ μ₁D).real A₂ =
        (Measure.pi fun _ : Fin (n' + 1) ↦ μ₁D).real (babaiSuffixEvent M R lam (m + 1)) := by
      have huniv_pre : ⇑e.symm ⁻¹' babaiSuffixEvent M R lam (m + 1) = Set.univ ×ˢ A₂ := by
        ext ⟨q, g⟩; simp [A₂, babaiSuffixEvent_mem_congr M hR lam (m + 1)
          fun k hk ↦ hsymm_eq q g k (fun h ↦ by simp [h, k₀] at hk)]
      rw [show (Measure.pi fun _ : Fin n' ↦ μ₁D).real A₂ =
          (μ₁D.prod (Measure.pi fun _ : Fin n' ↦ μ₁D)).real (Set.univ ×ˢ A₂) by
            rw [measureReal_def, measureReal_def, Measure.prod_prod, measure_univ, one_mul],
        ← huniv_pre, hmp.symm.measureReal_preimage
          (measurableSet_babaiSuffixEvent M R lam (m + 1)).nullMeasurableSet]
    rw [hprod_eq, hA₂_prob, coordSuccessProb_eq_rhoRB hM hp0 hpM hlam hσ (hRdiag k₀)]

/-- Exact closed-form success probability `\Pr(x^{RB} = x^*) = \prod_{k=1}^n \rho_k^{RB}` of the
$L_0$-regularized box-constrained Babai detector for upper-triangular `R` with positive diagonal. -/
theorem babaiRB_successProb_eq {n M : ℕ} {p lam σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ) (hlam : 0 ≤ lam)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (hRdiag : ∀ k, 0 < R k k) :
    (babaiJointLaw n M p hM hp0 hpM σ).real {ω | babaiRB M R (babaiObs R ω) lam = ω.1} =
      successProbRB M p lam σ R := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hevent_meas : MeasurableSet {ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n) |
      babaiRB M R (babaiObs R ω) lam = ω.1} :=
    measurableSet_eq_fun
      (Measurable.of_eval fun k ↦ (measurable_babaiRB M R lam k).comp (measurable_babaiObs R))
      measurable_fst
  rw [babaiJointLaw_eq_map_pi]
  change ((Measure.pi fun _ : Fin n ↦
      (constellationIntMeasure M p hM hp0 hpM).prod (gaussianReal 0 v)).map piPairToBabai).real
    {ω | babaiRB M R (babaiObs R ω) lam = ω.1} = _
  rw [map_measureReal_apply (measurable_piPairToBabai n) hevent_meas,
    show piPairToBabai ⁻¹' {ω | babaiRB M R (babaiObs R ω) lam = ω.1} =
      babaiSuffixEvent M R lam 0 by
        ext f; simp only [Set.mem_preimage, Set.mem_ofPred_eq, babaiSuffixEvent, Nat.zero_le,
          forall_true_left, funext_iff, piPairToBabai],
    babaiSuffixEvent_prob hM hp0 hpM hσ hlam hR hRdiag n 0 (Nat.sub_zero n) (Nat.zero_le n),
    show Finset.univ.filter (fun k : Fin n ↦ 0 ≤ k.val) = Finset.univ by ext k; simp,
    successProbRB_def]

/-- Exact closed-form success probability `\Pr(x^{BB} = x^*) = \prod_{k=1}^n \rho_k^{BB}` of the
unregularized box-constrained Babai detector for upper-triangular `R` with positive diagonal. -/
theorem babaiBB_successProb_eq {n M : ℕ} {p σ : ℝ} (hM : 1 ≤ M) (hp0 : 0 < p)
    (hpM : p ≤ 2 * (M : ℝ) / (2 * (M : ℝ) + 1)) (hσ : 0 < σ)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsUpperTriangular) (hRdiag : ∀ k, 0 < R k k) :
    (babaiJointLaw n M p hM hp0 hpM σ).real {ω | babaiBB M R (babaiObs R ω) = ω.1} =
      successProbBB M p σ R := by
  have hev : {ω : (Fin n → ℤ) × EuclideanSpace ℝ (Fin n) | babaiBB M R (babaiObs R ω) = ω.1} =
      {ω | babaiRB M R (babaiObs R ω) 0 = ω.1} := by ext ω; simp [babaiRB_zero_eq_babaiBB]
  rw [hev, babaiRB_successProb_eq hM hp0 hpM hσ le_rfl hR hRdiag, successProbRB_def,
    successProbBB_def]
  exact Finset.prod_congr rfl fun k _ ↦ rhoRB_zero_eq_rhoBB hM p σ (R k k)

/-! ### 4. Asymptotic limits as `r_{kk} → 0^+` and `r_{kk} → +∞` (Corollary 1) -/

/-- As `r_{kk} → 0^+` with `\lambda > 0`, `\rho_k^{RB} → 1 - p`. -/
theorem tendsto_rhoRB_zero {M : ℕ} (hM : 1 ≤ M) (p : ℝ) {lam σ : ℝ} (hlam : 0 < lam)
    (hσ : 0 < σ) : Tendsto (fun rkk ↦ rhoRB M p lam σ rkk) (𝓝[>] 0) (𝓝 (1 - p)) := by
  have hscale : 0 < Real.sqrt 2 * σ := by positivity
  have hsq0 : Tendsto (fun rkk : ℝ ↦ rkk ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hsq : Tendsto (fun rkk : ℝ ↦ rkk ^ 2) (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨hsq0, by filter_upwards [self_mem_nhdsWithin] with rkk hrkk using sq_pos_of_pos hrkk⟩
  have hquot : Tendsto (fun rkk : ℝ ↦ 2 * lam / rkk ^ 2) (𝓝[>] 0) Filter.atTop :=
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < 2 * lam)
      (tendsto_inv_nhdsGT_zero.comp hsq)).congr
      fun rkk ↦ (div_eq_mul_inv (2 * lam) (rkk ^ 2)).symm
  have hsqrt :
      Tendsto (fun rkk : ℝ ↦ (1 / 2) * Real.sqrt (1 + 2 * lam / rkk ^ 2)) (𝓝[>] 0) Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      (Real.tendsto_sqrt_atTop.comp (Filter.tendsto_atTop_add_const_left (𝓝[>] 0) (1 : ℝ) hquot))
  have hj_ev : ∀ᶠ rkk in 𝓝[>] 0, jIndex M lam rkk = M := by
    filter_upwards [hsqrt.eventually_ge_atTop (M : ℝ)] with rkk hrkk
    rw [jIndex_def]; exact min_eq_left
      (le_trans (Nat.le_succ M)
        (Nat.add_le_add_right ((Nat.le_floor_iff (by positivity)).mpr hrkk) 1))
  have hM1 : (0 : ℝ) < 2 * (M : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    linarith
  have hrkk_zero : Tendsto (fun rkk : ℝ ↦ rkk) (𝓝[>] 0) (𝓝 0) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  set c₁ := lam / (Real.sqrt 2 * σ * (2 * (M : ℝ) - 1))
  set c₂ := (2 * (M : ℝ) - 1) / (2 * Real.sqrt 2 * σ)
  have hc₁ : 0 < c₁ := by positivity
  have herf1 : Tendsto (fun rkk : ℝ ↦ TauCeti.Real.erf (c₁ * rkk⁻¹ - c₂ * rkk)) (𝓝[>] 0) (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop hc₁ tendsto_inv_nhdsGT_zero) (hrkk_zero.const_mul c₂).neg)
  have herf2 : Tendsto (fun rkk : ℝ ↦ TauCeti.Real.erf (c₁ * rkk⁻¹ + c₂ * rkk)) (𝓝[>] 0) (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop hc₁ tendsto_inv_nhdsGT_zero) (hrkk_zero.const_mul c₂))
  have hlim : Tendsto (fun rkk : ℝ ↦
      p / (2 * (M : ℝ)) - p / (2 * (M : ℝ)) * TauCeti.Real.erf (c₁ * rkk⁻¹ - c₂ * rkk) +
        (1 - p) * TauCeti.Real.erf (c₁ * rkk⁻¹ + c₂ * rkk)) (𝓝[>] 0) (𝓝 (1 - p)) := by
    have h := ((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).sub
      (herf1.const_mul (p / (2 * (M : ℝ))))).add (herf2.const_mul (1 - p))
    convert h using 2; ring
  refine hlim.congr' ?_; filter_upwards [hj_ev, self_mem_nhdsWithin] with rkk hjk hrkk
  rw [rhoRB_def, hjk, alphaKj_def]
  have hid1 : (lam / (rkk ^ 2 * (2 * (M : ℝ) - 1)) - (1 / 2) * (2 * (M : ℝ) - 1)) *
      (rkk / (Real.sqrt 2 * σ)) = c₁ * rkk⁻¹ - c₂ * rkk := by
    dsimp only [c₁, c₂]; field_simp [hrkk.ne', hscale.ne', hM1.ne']
  have hid2 :
      (2 * (M : ℝ) - 1 + (lam / (rkk ^ 2 * (2 * (M : ℝ) - 1)) - (1 / 2) * (2 * (M : ℝ) - 1))) *
        (rkk / (Real.sqrt 2 * σ)) = c₁ * rkk⁻¹ + c₂ * rkk := by
    dsimp only [c₁, c₂]; field_simp [hrkk.ne', hscale.ne', hM1.ne']; ring
  rw [hid1, hid2]; ring

/-- As `r_{kk} → +∞` with `\lambda > 0`, `\rho_k^{RB} → 1`. -/
theorem tendsto_rhoRB_atTop {M : ℕ} (hM : 1 ≤ M) (p : ℝ) {lam σ : ℝ} (hlam : 0 < lam)
    (hσ : 0 < σ) : Tendsto (fun rkk ↦ rhoRB M p lam σ rkk) Filter.atTop (𝓝 1) := by
  have hscale : 0 < Real.sqrt 2 * σ := by positivity
  have hquot : Tendsto (fun rkk : ℝ ↦ 2 * lam / rkk ^ 2) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hj_ev : ∀ᶠ rkk in Filter.atTop, jIndex M lam rkk = 1 ∧ 2 * lam / rkk ^ 2 ≤ 1 / 2 := by
    filter_upwards [hquot.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with rkk hlt
    have hsqrt_lt : Real.sqrt (1 + 2 * lam / rkk ^ 2) < 2 := by
      calc Real.sqrt (1 + 2 * lam / rkk ^ 2) < Real.sqrt (2 ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity) (by linarith)
        _ = 2 := Real.sqrt_sq (by norm_num)
    refine ⟨?_, hlt.le⟩
    rw [jIndex_def, Nat.floor_eq_zero.mpr (by linarith), zero_add]; exact min_eq_right hM
  have hrbar : Tendsto (fun rkk : ℝ ↦ rkk / (Real.sqrt 2 * σ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hscale tendsto_id
  have herf_rbar : Tendsto (fun rkk : ℝ ↦ TauCeti.Real.erf (rkk / (Real.sqrt 2 * σ)))
      Filter.atTop (𝓝 1) := TauCeti.Real.tendsto_erf_atTop.comp hrbar
  have hneg_top : Tendsto (fun rkk : ℝ ↦ (alphaKj lam rkk 1) * (rkk / (Real.sqrt 2 * σ)))
      Filter.atTop Filter.atBot := by
    rw [Filter.tendsto_atBot]; intro B
    filter_upwards [hj_ev, hrbar.eventually_ge_atTop (max 0 (-4 * B))] with rkk ⟨_, hq⟩ hr
    have hα_le : alphaKj lam rkk 1 ≤ -1 / 4 := by
      rw [alphaKj_def]; push_cast
      have hdiv : lam / rkk ^ 2 ≤ 1 / 4 := by
        linarith [show 2 * (lam / rkk ^ 2) = 2 * lam / rkk ^ 2 by ring]
      ring_nf at *; linarith
    have := (le_max_left (0 : ℝ) (-4 * B)).trans hr
    have := (le_max_right (0 : ℝ) (-4 * B)).trans hr; nlinarith
  have hpos_top :
      Tendsto (fun rkk : ℝ ↦ (2 * (1 : ℝ) - 1 + alphaKj lam rkk 1) * (rkk / (Real.sqrt 2 * σ)))
        Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]; intro B
    filter_upwards [hrbar.eventually_ge_atTop (max 0 (2 * B))] with rkk hr
    have hα_ge : 1 / 2 ≤ 2 * (1 : ℝ) - 1 + alphaKj lam rkk 1 := by
      have := alphaKj_one_ge hlam.le rkk; linarith
    have := (le_max_left (0 : ℝ) (2 * B)).trans hr
    have := (le_max_right (0 : ℝ) (2 * B)).trans hr; nlinarith
  have herf_neg :
      Tendsto (fun rkk : ℝ ↦ TauCeti.Real.erf (alphaKj lam rkk 1 * (rkk / (Real.sqrt 2 * σ))))
        Filter.atTop (𝓝 (-1)) := TauCeti.Real.tendsto_erf_atBot.comp hneg_top
  have herf_pos : Tendsto (fun rkk : ℝ ↦
      TauCeti.Real.erf ((2 * (1 : ℝ) - 1 + alphaKj lam rkk 1) * (rkk / (Real.sqrt 2 * σ))))
      Filter.atTop (𝓝 1) := TauCeti.Real.tendsto_erf_atTop.comp hpos_top
  have hlim : Tendsto (fun rkk : ℝ ↦
      p / (2 * (M : ℝ)) + ((M : ℝ) - 1) * p / (M : ℝ) * TauCeti.Real.erf (rkk / (Real.sqrt 2 * σ)) -
        p / (2 * (M : ℝ)) * TauCeti.Real.erf (alphaKj lam rkk 1 * (rkk / (Real.sqrt 2 * σ))) +
        (1 - p) *
          TauCeti.Real.erf ((2 * (1 : ℝ) - 1 + alphaKj lam rkk 1) * (rkk / (Real.sqrt 2 * σ))))
      Filter.atTop (𝓝 1) := by
    have h := (((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).add
      (herf_rbar.const_mul (((M : ℝ) - 1) * p / (M : ℝ)))).sub
      (herf_neg.const_mul (p / (2 * (M : ℝ))))).add (herf_pos.const_mul (1 - p))
    convert h using 2
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    field_simp [hM0]; ring
  refine hlim.congr' ?_; filter_upwards [hj_ev] with rkk ⟨hjk, _⟩
  rw [rhoRB_def, hjk]; push_cast; rfl

/-- As `r_{kk} → 0^+`, `\rho_k^{BB} → p / (2M)`. -/
theorem tendsto_rhoBB_zero (M : ℕ) (p : ℝ) {σ : ℝ} (_hσ : 0 < σ) :
    Tendsto (fun rkk ↦ rhoBB M p σ rkk) (𝓝[>] 0) (𝓝 (p / (2 * (M : ℝ)))) := by
  have hrbar : Tendsto (fun rkk : ℝ ↦ rkk / (Real.sqrt 2 * σ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_id.tendsto 0).mono_left nhdsWithin_le_nhds).div_const (Real.sqrt 2 * σ)
  have h0 : Tendsto TauCeti.Real.erf (𝓝 0) (𝓝 0) := by
    simpa [TauCeti.Real.erf_zero] using TauCeti.Real.continuous_erf.tendsto 0
  have herf2 : Tendsto (fun rkk : ℝ ↦ TauCeti.Real.erf ((1 / 2) * (rkk / (Real.sqrt 2 * σ))))
      (𝓝[>] 0) (𝓝 0) := h0.comp (by convert hrbar.const_mul (1 / 2) using 2; ring)
  have hlim := ((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).add
    ((h0.comp hrbar).const_mul (((M : ℝ) - 1) * p / (M : ℝ)))).add
      (herf2.const_mul (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p))
  rwa [show p / (2 * (M : ℝ)) + ((M : ℝ) - 1) * p / (M : ℝ) * 0 +
    (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p) * 0 = p / (2 * (M : ℝ)) by ring] at hlim

/-- As `r_{kk} → +∞`, `\rho_k^{BB} → 1`. -/
theorem tendsto_rhoBB_atTop {M : ℕ} (hM : 1 ≤ M) (p : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun rkk ↦ rhoBB M p σ rkk) Filter.atTop (𝓝 1) := by
  have hrbar : Tendsto (fun rkk : ℝ ↦ rkk / (Real.sqrt 2 * σ)) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const (by positivity) tendsto_id
  have herf2 : Tendsto (fun rkk : ℝ ↦ TauCeti.Real.erf ((1 / 2) * (rkk / (Real.sqrt 2 * σ))))
      Filter.atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp (Filter.Tendsto.const_mul_atTop (by norm_num) hrbar)
  have hlim := ((tendsto_const_nhds (x := p / (2 * (M : ℝ)))).add
    ((TauCeti.Real.tendsto_erf_atTop.comp hrbar).const_mul (((M : ℝ) - 1) * p / (M : ℝ)))).add
      (herf2.const_mul (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p))
  rwa [show p / (2 * (M : ℝ)) + ((M : ℝ) - 1) * p / (M : ℝ) * 1 +
    (1 - (2 * (M : ℝ) - 1) / (2 * (M : ℝ)) * p) * 1 = 1 by
    have hM0 : (M : ℝ) ≠ 0 := by positivity
    field_simp [hM0]; ring] at hlim

end Papers.arxiv_2401_15815
