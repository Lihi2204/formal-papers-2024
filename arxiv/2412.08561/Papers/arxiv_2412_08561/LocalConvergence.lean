module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chengchang Liu, Luo Luo, John C. S. Lui, "An Enhanced Levenberg--Marquardt Method via Gram
Reduction", arXiv:2412.08561 (v1), https://arxiv.org/abs/2412.08561. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_08561.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_08561.PositiveSequences

/-!
# Local Superlinear Convergence of Gram-Reduced Levenberg--Marquardt

This module formalizes the local non-degeneracy analysis, invariant local neighborhood recursion,
and local superlinear convergence rates for the Gram-Reduced Levenberg--Marquardt (GRLM) method and
its `m = 1` standard regularized Levenberg--Marquardt specialization.

## Main declarations

- **Non-degenerate solutions**: `Papers.arxiv_2412_08561.IsNonDegenerateSolution`,
  `isNonDegenerateSolution_def`, `isNonDegenerateSolution_iff`,
  `IsNonDegenerateSolution.F_eq_zero`, `IsNonDegenerateSolution.mu_pos`,
  `IsNonDegenerateSolution.minSingularValue_eq`, `IsNonDegenerateSolution.dim_pos`,
  `IsNonDegenerateSolution.mu_le_L₁`.
- **Local non-degeneracy**: `Papers.arxiv_2412_08561.local_nondegenerate_of_le_radius`,
  `Papers.arxiv_2412_08561.local_nondegenerate`.
- **Local neighborhood and step recursion**: `Papers.arxiv_2412_08561.InLocalRegion`,
  `inLocalRegion_def`, `inLocalRegion_iff`, `inLocalRegion_iff_le_min`, `inLocalRegion_of_le_min`,
  `inLocalRegion_self`, `Papers.arxiv_2412_08561.localAlpha₁`, `localAlpha₁_def`,
  `localAlpha₁_nonneg`, `Papers.arxiv_2412_08561.localAlpha₂`, `localAlpha₂_def`,
  `localAlpha₂_nonneg`, `localAlpha₂_pos`, `Papers.arxiv_2412_08561.grlmStep_local_recursion`,
  `Papers.arxiv_2412_08561.grlmStep_local_recursion_split`,
  `Papers.arxiv_2412_08561.grlmStep_mem_localRegion`,
  `Papers.arxiv_2412_08561.grlmStep_local_recursion_of_le_min`,
  `Papers.arxiv_2412_08561.grlmStep_mem_localRegion_of_le_min`.
- **Local superlinear convergence**: `Papers.arxiv_2412_08561.grlmSeq_mem_localRegion`,
  `Papers.arxiv_2412_08561.grlmSeq_local_superlinear`,
  `Papers.arxiv_2412_08561.grlmStep_m_one_local_recursion`,
  `Papers.arxiv_2412_08561.standardLmSeq_local_linear_exp`,
  `Papers.arxiv_2412_08561.grlmSeq_m_one_local_linear_exp`,
  `Papers.arxiv_2412_08561.standardLmSeq_local_superlinear`.

## Source correspondence

Formalizes Section 4.2 (local convergence) and Appendices G–H of
`main.tex` and `appendix.tex`
(`arXiv:2412.08561v1`):
- Assumption 12 (`main.tex:500-513`): `IsNonDegenerateSolution`.
- Proposition 13 (`main.tex:515-520`): `local_nondegenerate_of_le_radius`,
  `local_nondegenerate`.
- Lemma 14 (`main.tex:523-540`, `appendix.tex:202-250`): `InLocalRegion`,
  `localAlpha₁`, `localAlpha₂`, `grlmStep_local_recursion`, `grlmStep_local_recursion_split`,
  `grlmStep_mem_localRegion`.
- Theorem 15 (`main.tex:544-556`, `appendix.tex:251-270`):
  `grlmSeq_mem_localRegion`, `grlmSeq_local_superlinear`.
- Remark 16 (`main.tex:558-564`): `grlmStep_m_one_local_recursion`,
  `standardLmSeq_local_linear_exp`, `grlmSeq_m_one_local_linear_exp`,
  `standardLmSeq_local_superlinear`.

## Formalization notes

1. In `main.tex` (Lemma 14, line 536) and
   `appendix.tex` (lines 238–240), the upper bound drops a factor of `2` on the
   `(G(z_t) - G(x_t))(x_t - x*)` discrepancy term and replaces `‖z_t - x_t‖` by `‖z_t - x*‖`
   without applying the triangle inequality `‖z_t - x_t‖ ≤ ‖z_t - x*‖ + ‖x_t - x*‖`, writing
   `α₁ ‖x_t - x*‖² + α₂ ‖x_t - x*‖^(3/2) + 2 α₁ ‖z_t - x*‖ ‖x_t - x*‖` instead of
   `α₁ ‖x_t - x*‖² + α₂ ‖x_t - x*‖^(3/2) + 4 α₁ ‖z_t - x_t‖ ‖x_t - x*‖` (and hence
   `5 α₁ ‖x_t - x*‖² + α₂ ‖x_t - x*‖^(3/2) + 4 α₁ ‖z_t - x*‖ ‖x_t - x*‖`). The invariance
   `x_{t+1} ∈ S` nevertheless still holds (`(5/18 + 1/4 + 4/18) = 3/4 ≤ 1`).
2. In `main.tex` (Theorem 15, line 553) and
   `appendix.tex` (line 267), the exponent places `π(t) = m ⌊t / m⌋` instead of `⌊t / m⌋` on
   `(1 + m / 2)` (inherited from Lemma 18). In addition, the intermediate proof
   step in `appendix.tex:261-263` cannot deduce `(1 / 2)(s_t^2 + s_t^(3/2)) + s_{π(t)} s_t` from
   Lemma 14 with `η = 2(α₁ + α₂²)`. Nevertheless, the statement's initial basin
   `‖x₀ - x*‖ ≤ 1 / (32 (α₁ + α₂²))` and prefactor `1 / (2 (α₁ + α₂²))` hold verbatim under the
   repaired exponent `(1 + m / 2)^(t / m)` via the tighter Gram lower bound `(15 / 16) μ² I ≤ G(z)`
   on that ball (`grlmSeq_local_superlinear` and `standardLmSeq_local_superlinear`). Counterexamples
   for the literal source forms live in `ErrataWitnesses.lean`.
-/

public section

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2412_08561

section NonDegenerate

variable {d : ℕ}

/-- A point `xStar` is a non-degenerate solution to `F(x) = 0` with smallest Jacobian singular
value `μ > 0` if `F xStar = 0`, `0 < μ`, and `minSingularValue (jacobian F xStar) = μ`. -/
@[expose] def IsNonDegenerateSolution
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (μ : ℝ) : Prop :=
  F xStar = 0 ∧ 0 < μ ∧ minSingularValue (jacobian F xStar) = μ

/-- Definitional unfolding of `IsNonDegenerateSolution`. -/
lemma isNonDegenerateSolution_def
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    IsNonDegenerateSolution F xStar μ =
      (F xStar = 0 ∧ 0 < μ ∧ minSingularValue (jacobian F xStar) = μ) := rfl

@[simp, grind =]
lemma isNonDegenerateSolution_iff
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar : EuclideanSpace ℝ (Fin d)) (μ : ℝ) :
    IsNonDegenerateSolution F xStar μ ↔
      F xStar = 0 ∧ 0 < μ ∧ minSingularValue (jacobian F xStar) = μ := Iff.rfl

namespace IsNonDegenerateSolution

variable {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {xStar : EuclideanSpace ℝ (Fin d)} {μ : ℝ}

/-- At a non-degenerate solution, `F xStar = 0`. -/
lemma F_eq_zero (h : IsNonDegenerateSolution F xStar μ) : F xStar = 0 := h.1

/-- The smallest singular value parameter `μ` is strictly positive. -/
lemma mu_pos (h : IsNonDegenerateSolution F xStar μ) : 0 < μ := h.2.1

/-- The Jacobian at `xStar` has smallest singular value `μ`. -/
lemma minSingularValue_eq (h : IsNonDegenerateSolution F xStar μ) :
    minSingularValue (jacobian F xStar) = μ := h.2.2

/-- Non-degeneracy forces the ambient dimension `d` to be strictly positive. -/
lemma dim_pos (h : IsNonDegenerateSolution F xStar μ) : 0 < d := by
  by_contra hd0
  have h0 : minSingularValue (jacobian F xStar) = 0 := by
    rw [minSingularValue_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt hd0]
  linarith [h.mu_pos, h.minSingularValue_eq]

/-- Under `HasBoundedLipJacobian F L₁ L₂`, `μ ≤ L₁` (and hence `0 < L₁`). -/
lemma mu_le_L₁ {L₁ L₂ : ℝ} (hsol : IsNonDegenerateSolution F xStar μ)
    (hF : HasBoundedLipJacobian F L₁ L₂) : μ ≤ L₁ := by
  calc
    μ = minSingularValue (jacobian F xStar) := hsol.minSingularValue_eq.symm
    _ ≤ ‖jacobian F xStar‖ := minSingularValue_le_opNorm _
    _ ≤ L₁ := hF.norm_jacobian_le xStar

end IsNonDegenerateSolution

/-- Local non-degeneracy on the product-form ball `2 * L₁ * L₂ * ‖x - xStar‖ ≤ μ ^ 2 / 2`
(valid for all `L₂ ≥ 0`, including `L₂ = 0`): `μ / √2 ≤ σ_min(J(x))` and
`(μ² / 2) • 1 ≤ G(x)`. -/
theorem local_nondegenerate_of_le_radius
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : 2 * L₁ * L₂ * ‖x - xStar‖ ≤ μ ^ 2 / 2) :
    μ / Real.sqrt 2 ≤ minSingularValue (jacobian F x) ∧
      (μ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix (jacobian F x) := by
  have hdiff : ‖gramMatrix (jacobian F x) - gramMatrix (jacobian F xStar)‖ ≤ μ ^ 2 / 2 := by
    calc
      ‖gramMatrix (jacobian F x) - gramMatrix (jacobian F xStar)‖
        ≤ 2 * L₁ * L₂ * ‖xStar - x‖ := hF.norm_gramMatrix_sub_le xStar x
      _ = 2 * L₁ * L₂ * ‖x - xStar‖ := by rw [norm_sub_rev]
      _ ≤ μ ^ 2 / 2 := hx
  exact minSingularValue_perturbation hsol.mu_pos hsol.minSingularValue_eq hdiff

/-- **Local Non-Degeneracy**: when `0 < L₂` and `‖x - xStar‖ ≤ μ² / (6 L₁ L₂)`,
`σ_min(J(x)) ≥ μ / √2` and `G(x) ⪰ (μ² / 2) I`. -/
theorem local_nondegenerate
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hL₂ : 0 < L₂) {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - xStar‖ ≤ μ ^ 2 / (6 * L₁ * L₂)) :
    μ / Real.sqrt 2 ≤ minSingularValue (jacobian F x) ∧
      (μ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix (jacobian F x) := by
  refine local_nondegenerate_of_le_radius hF hsol ?_
  have hL₁_pos : 0 < L₁ := hsol.mu_pos.trans_le (hsol.mu_le_L₁ hF)
  have h6pos : 0 < 6 * L₁ * L₂ := by positivity
  have hmul : 6 * L₁ * L₂ * ‖x - xStar‖ ≤ μ ^ 2 := by
    have := (le_div_iff₀ h6pos).mp hx
    linarith
  have hmul3 : 3 * (2 * L₁ * L₂ * ‖x - xStar‖) = 6 * L₁ * L₂ * ‖x - xStar‖ := by ring
  linarith [sq_nonneg μ]

end NonDegenerate

section LocalRecursion

variable {d : ℕ}

/-- Product-form local neighborhood `S` around `xStar`, defined
without division-by-zero truncation when `L₂ = 0`:
`18 * L₁ * L₂ * ‖x - xStar‖ ≤ μ²` and `64 * L₁² * c * ‖x - xStar‖ ≤ μ⁴`. -/
@[expose] def InLocalRegion (L₁ L₂ c μ : ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) : Prop :=
  18 * L₁ * L₂ * ‖x - xStar‖ ≤ μ ^ 2 ∧ 64 * L₁ ^ 2 * c * ‖x - xStar‖ ≤ μ ^ 4

/-- Definitional unfolding of `InLocalRegion`. -/
lemma inLocalRegion_def (L₁ L₂ c μ : ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    InLocalRegion L₁ L₂ c μ xStar x =
      (18 * L₁ * L₂ * ‖x - xStar‖ ≤ μ ^ 2 ∧ 64 * L₁ ^ 2 * c * ‖x - xStar‖ ≤ μ ^ 4) := rfl

@[simp, grind =]
lemma inLocalRegion_iff (L₁ L₂ c μ : ℝ) (xStar x : EuclideanSpace ℝ (Fin d)) :
    InLocalRegion L₁ L₂ c μ xStar x ↔
      18 * L₁ * L₂ * ‖x - xStar‖ ≤ μ ^ 2 ∧ 64 * L₁ ^ 2 * c * ‖x - xStar‖ ≤ μ ^ 4 := Iff.rfl

/-- When `0 < L₁`, `0 < L₂`, and `0 < c`, `InLocalRegion` coincides with
`‖x - xStar‖ ≤ min (μ² / (18 L₁ L₂)) (μ⁴ / (64 L₁² c))`. -/
lemma inLocalRegion_iff_le_min {L₁ L₂ c μ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hc : 0 < c)
    (xStar x : EuclideanSpace ℝ (Fin d)) :
    InLocalRegion L₁ L₂ c μ xStar x ↔
      ‖x - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)) := by
  rw [inLocalRegion_iff, le_min_iff, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Membership in the fractional `min (μ² / (18 L₁ L₂)) (μ⁴ / (64 L₁² c))` ball implies
`InLocalRegion` whenever `0 < L₁`, `0 < L₂`, and `0 < c`. -/
lemma inLocalRegion_of_le_min {L₁ L₂ c μ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hc : 0 < c)
    {xStar x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c))) :
    InLocalRegion L₁ L₂ c μ xStar x :=
  (inLocalRegion_iff_le_min hL₁ hL₂ hc xStar x).mpr hx

/-- The solution `xStar` always belongs to `InLocalRegion`. -/
lemma inLocalRegion_self (L₁ L₂ c μ : ℝ) (xStar : EuclideanSpace ℝ (Fin d)) :
    InLocalRegion L₁ L₂ c μ xStar xStar := by
  simp only [inLocalRegion_iff, sub_self, norm_zero, mul_zero]
  exact ⟨sq_nonneg μ, by positivity⟩

/-- Local quadratic-error coefficient `α₁ = L₁ * L₂ / μ²`. -/
@[expose] noncomputable def localAlpha₁ (L₁ L₂ μ : ℝ) : ℝ :=
  L₁ * L₂ / μ ^ 2

/-- Definitional unfolding of `localAlpha₁`. -/
lemma localAlpha₁_def (L₁ L₂ μ : ℝ) : localAlpha₁ L₁ L₂ μ = L₁ * L₂ / μ ^ 2 := rfl

/-- `localAlpha₁` is nonnegative whenever `0 ≤ L₁` and `0 ≤ L₂`. -/
lemma localAlpha₁_nonneg {L₁ L₂ : ℝ} (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (μ : ℝ) :
    0 ≤ localAlpha₁ L₁ L₂ μ := by
  rw [localAlpha₁_def]
  positivity

/-- Local sub-quadratic regularization coefficient `α₂ = 2 * L₁ * √c / μ²`. -/
@[expose] noncomputable def localAlpha₂ (L₁ c μ : ℝ) : ℝ :=
  2 * L₁ * Real.sqrt c / μ ^ 2

/-- Definitional unfolding of `localAlpha₂`. -/
lemma localAlpha₂_def (L₁ c μ : ℝ) : localAlpha₂ L₁ c μ = 2 * L₁ * Real.sqrt c / μ ^ 2 := rfl

/-- `localAlpha₂` is nonnegative whenever `0 ≤ L₁`. -/
lemma localAlpha₂_nonneg {L₁ : ℝ} (hL₁ : 0 ≤ L₁) (c μ : ℝ) :
    0 ≤ localAlpha₂ L₁ c μ := by
  rw [localAlpha₂_def]
  positivity

/-- `localAlpha₂` is strictly positive whenever `0 < L₁`, `0 < c`, and `μ ≠ 0`. -/
lemma localAlpha₂_pos {L₁ c μ : ℝ} (hL₁ : 0 < L₁) (hc : 0 < c) (hμ : μ ≠ 0) :
    0 < localAlpha₂ L₁ c μ := by
  rw [localAlpha₂_def]
  positivity

/-- General local GRLM step error bound given an arbitrary strictly positive Loewner lower bound
`γ • 1 ≤ G(z)` on the snapshot Gram matrix. -/
private lemma grlmStep_local_recursion_of_loewner
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c γ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) (hγ : 0 < γ) {z x : EuclideanSpace ℝ (Fin d)}
    (hGz : γ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix (jacobian F z)) :
    ‖grlmStep F c z x - xStar‖ ≤
      (1 / γ) *
        (L₁ * (L₂ / 2 * ‖x - xStar‖ ^ 2) + 2 * L₁ * L₂ * ‖z - x‖ * ‖x - xStar‖ +
          L₁ * Real.sqrt c * ‖x - xStar‖ ^ (3 / 2 : ℝ)) := by
  have hL₁ := hF.L₁_nonneg
  set lam := grlmReg F c x
  have hlam_nn : 0 ≤ lam := grlmReg_nonneg F c x
  set Gz := gramMatrix (jacobian F z)
  set M := Gz + lam • (1 : Matrix (Fin d) (Fin d) ℝ)
  have hM_unit : IsUnit M := isUnit_add_smul_one_of_loewner_ge hγ hlam_nn hGz
  have hM_inv : ‖M⁻¹‖ ≤ 1 / γ :=
    (norm_inv_add_smul_one_le_of_loewner_ge hγ hlam_nn hGz).trans_eq (one_div γ).symm
  have hlam_ub : lam ≤ L₁ * Real.sqrt c * Real.sqrt ‖x - xStar‖ := by
    have hlam_sq : lam ^ 2 = c * ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ :=
      grlmReg_sq F hc.le x
    have hJ_bound : ‖(jacobian F x)ᵀ‖ ≤ L₁ := by
      rw [norm_transpose_eq]
      exact hF.norm_jacobian_le x
    have hF_bound : ‖F x‖ ≤ L₁ * ‖x - xStar‖ := by
      have h1 := hF.norm_sub_le x xStar
      rwa [hsol.F_eq_zero, sub_zero] at h1
    have hgrad_bound : ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤ L₁ ^ 2 * ‖x - xStar‖ := by
      calc
        ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖
          ≤ ‖(jacobian F x)ᵀ‖ * ‖F x‖ := norm_toEuclideanLin_le _ _
        _ ≤ L₁ * (L₁ * ‖x - xStar‖) :=
          mul_le_mul hJ_bound hF_bound (norm_nonneg _) hL₁
        _ = L₁ ^ 2 * ‖x - xStar‖ := by ring
    have hsq_le : lam ^ 2 ≤ (L₁ * Real.sqrt c * Real.sqrt ‖x - xStar‖) ^ 2 := by
      rw [hlam_sq, mul_pow, mul_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (norm_nonneg _)]
      have h1 : c * ‖(jacobian F x)ᵀ.toEuclideanLin (F x)‖ ≤ c * (L₁ ^ 2 * ‖x - xStar‖) :=
        mul_le_mul_of_nonneg_left hgrad_bound hc.le
      linarith
    exact (sq_le_sq₀ hlam_nn (by positivity)).mp hsq_le
  have htay : ‖(jacobian F x).toEuclideanLin (x - xStar) - F x‖ ≤
      (L₂ / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 := hF.norm_sub_sub_jacobian_le xStar x
    rw [hsol.F_eq_zero, zero_sub, norm_sub_rev xStar x] at h1
    have heq : (jacobian F x).toEuclideanLin (x - xStar) - F x =
        -F x - (jacobian F x).toEuclideanLin (xStar - x) := by
      rw [show xStar - x = -(x - xStar) by abel, map_neg]
      abel
    rw [heq]
    exact h1
  have hstep_eq : grlmStep F c z x - xStar =
      M⁻¹.toEuclideanLin
        ((jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x) +
          (Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) +
          lam • (x - xStar)) := by
    have hgrlm : grlmStep F c z x - xStar =
        (x - xStar) - M⁻¹.toEuclideanLin ((jacobian F x)ᵀ.toEuclideanLin (F x)) := by
      rw [grlmStep_eq_sub]
      abel
    have hid : x - xStar = M⁻¹.toEuclideanLin (M.toEuclideanLin (x - xStar)) :=
      (toEuclideanLin_inv_mul_cancel hM_unit (x - xStar)).symm
    have hM_expand : M.toEuclideanLin (x - xStar) - (jacobian F x)ᵀ.toEuclideanLin (F x) =
        (jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x) +
          (Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) +
          lam • (x - xStar) := by
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin (x - xStar) = x - xStar := by
        rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_one]
        rfl
      have hG_expand : Gz.toEuclideanLin (x - xStar) =
          (gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) +
            (Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) := by
        rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply]
        abel
      have hgram_apply : (gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) =
          (jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar)) := by
        rw [gramMatrix_def, ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ),
          ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ),
          ← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_mul]
        rfl
      rw [show M = Gz + lam • (1 : Matrix (Fin d) (Fin d) ℝ) from rfl,
        map_add Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin,
        LinearMap.add_apply, LinearMap.smul_apply, h1, hG_expand, hgram_apply,
        map_sub ((jacobian F x)ᵀ.toEuclideanLin)]
      abel
    rw [hgrlm]
    conv_lhs => rw [hid]
    rw [← map_sub M⁻¹.toEuclideanLin, hM_expand]
  have h1 : ‖(jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x)‖ ≤
      L₁ * (L₂ / 2 * ‖x - xStar‖ ^ 2) := by
    calc
      ‖(jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x)‖
        ≤ ‖(jacobian F x)ᵀ‖ * ‖(jacobian F x).toEuclideanLin (x - xStar) - F x‖ :=
          norm_toEuclideanLin_le _ _
      _ ≤ L₁ * (L₂ / 2 * ‖x - xStar‖ ^ 2) := by
          refine mul_le_mul ?_ htay (norm_nonneg _) hL₁
          rw [norm_transpose_eq]
          exact hF.norm_jacobian_le x
  have h2 : ‖(Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar)‖ ≤
      2 * L₁ * L₂ * ‖z - x‖ * ‖x - xStar‖ := by
    calc
      ‖(Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar)‖
        ≤ ‖Gz - gramMatrix (jacobian F x)‖ * ‖x - xStar‖ := norm_toEuclideanLin_le _ _
      _ ≤ (2 * L₁ * L₂ * ‖x - z‖) * ‖x - xStar‖ := by
          gcongr
          exact hF.norm_gramMatrix_sub_le x z
      _ = 2 * L₁ * L₂ * ‖z - x‖ * ‖x - xStar‖ := by rw [norm_sub_rev]
  have h3 : ‖lam • (x - xStar)‖ ≤ L₁ * Real.sqrt c * ‖x - xStar‖ ^ (3 / 2 : ℝ) := by
    rw [norm_smul, Real.norm_of_nonneg hlam_nn]
    have hpow : Real.sqrt ‖x - xStar‖ * ‖x - xStar‖ = ‖x - xStar‖ ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one ‖x - xStar‖]
      rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]
      norm_num
    calc
      lam * ‖x - xStar‖ ≤ (L₁ * Real.sqrt c * Real.sqrt ‖x - xStar‖) * ‖x - xStar‖ :=
        mul_le_mul_of_nonneg_right hlam_ub (norm_nonneg _)
      _ = L₁ * Real.sqrt c * (Real.sqrt ‖x - xStar‖ * ‖x - xStar‖) := by ring
      _ = L₁ * Real.sqrt c * ‖x - xStar‖ ^ (3 / 2 : ℝ) := by rw [hpow]
  have hinner_sum :
      ‖(jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x) +
          (Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) +
          lam • (x - xStar)‖ ≤
        L₁ * (L₂ / 2 * ‖x - xStar‖ ^ 2) + 2 * L₁ * L₂ * ‖z - x‖ * ‖x - xStar‖ +
          L₁ * Real.sqrt c * ‖x - xStar‖ ^ (3 / 2 : ℝ) := by
    set u := (jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x)
    set v := (Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar)
    set w := lam • (x - xStar)
    have htri1 : ‖u + v + w‖ ≤ ‖u + v‖ + ‖w‖ := norm_add_le (u + v) w
    have htri2 : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
    linarith
  calc
    ‖grlmStep F c z x - xStar‖
      ≤ ‖M⁻¹‖ *
          ‖(jacobian F x)ᵀ.toEuclideanLin ((jacobian F x).toEuclideanLin (x - xStar) - F x) +
            (Gz - gramMatrix (jacobian F x)).toEuclideanLin (x - xStar) +
            lam • (x - xStar)‖ := by
        rw [hstep_eq]
        exact norm_toEuclideanLin_le _ _
    _ ≤ (1 / γ) *
          (L₁ * (L₂ / 2 * ‖x - xStar‖ ^ 2) + 2 * L₁ * L₂ * ‖z - x‖ * ‖x - xStar‖ +
            L₁ * Real.sqrt c * ‖x - xStar‖ ^ (3 / 2 : ℝ)) :=
        mul_le_mul hM_inv hinner_sum (norm_nonneg _) (by positivity)

/-- Local GRLM step recursion with factor `4 * α₁` on the snapshot displacement `‖z - x‖`:
`‖grlmStep F c z x - xStar‖ ≤ α₁ ‖x - xStar‖² + α₂ ‖x - xStar‖^(3/2) + 4 α₁ ‖z - x‖ ‖x - xStar‖`. -/
theorem grlmStep_local_recursion
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {z x : EuclideanSpace ℝ (Fin d)}
    (hz : InLocalRegion L₁ L₂ c μ xStar z) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ‖grlmStep F c z x - xStar‖ ≤
      α₁ * ‖x - xStar‖ ^ 2 + α₂ * ‖x - xStar‖ ^ (3 / 2 : ℝ) +
        4 * α₁ * ‖z - x‖ * ‖x - xStar‖ := by
  dsimp only
  have hμ := hsol.mu_pos
  have hz_rad : 2 * L₁ * L₂ * ‖z - xStar‖ ≤ μ ^ 2 / 2 := by
    have hz1 := (inLocalRegion_iff L₁ L₂ c μ xStar z).mp hz |>.1
    have hmul9 : 9 * (2 * L₁ * L₂ * ‖z - xStar‖) = 18 * L₁ * L₂ * ‖z - xStar‖ := by ring
    linarith [sq_nonneg μ]
  have hGz : (μ ^ 2 / 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix (jacobian F z) :=
    (local_nondegenerate_of_le_radius hF hsol hz_rad).2
  have hraw := grlmStep_local_recursion_of_loewner hF hsol hc (by positivity : 0 < μ ^ 2 / 2)
    hGz (x := x)
  refine hraw.trans_eq ?_
  rw [localAlpha₁_def, localAlpha₂_def]
  field_simp [hμ.ne']
  ring

/-- Triangle-inequality form of `grlmStep_local_recursion`:
`‖grlmStep F c z x - xStar‖ ≤`
`5 α₁ ‖x - xStar‖² + α₂ ‖x - xStar‖^(3/2) + 4 α₁ ‖z - xStar‖ ‖x - xStar‖`. -/
theorem grlmStep_local_recursion_split
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {z x : EuclideanSpace ℝ (Fin d)}
    (hz : InLocalRegion L₁ L₂ c μ xStar z) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ‖grlmStep F c z x - xStar‖ ≤
      5 * α₁ * ‖x - xStar‖ ^ 2 + α₂ * ‖x - xStar‖ ^ (3 / 2 : ℝ) +
        4 * α₁ * ‖z - xStar‖ * ‖x - xStar‖ := by
  dsimp only
  have hrec := grlmStep_local_recursion hF hsol hc (x := x) hz
  dsimp only at hrec
  have htri : ‖z - x‖ ≤ ‖z - xStar‖ + ‖x - xStar‖ := by
    have hsub : z - x = (z - xStar) - (x - xStar) := by abel
    rw [hsub]
    exact norm_sub_le _ _
  have hα₁ : 0 ≤ localAlpha₁ L₁ L₂ μ := localAlpha₁_nonneg hF.L₁_nonneg hF.L₂_nonneg μ
  have hmul : 4 * localAlpha₁ L₁ L₂ μ * ‖z - x‖ * ‖x - xStar‖ ≤
      4 * localAlpha₁ L₁ L₂ μ * (‖z - xStar‖ + ‖x - xStar‖) * ‖x - xStar‖ := by
    gcongr
  linarith

/-- Invariance and `3 / 4` contraction inside `InLocalRegion`:
if `x, z ∈ S`, then `‖grlmStep F c z x - xStar‖ ≤ (3 / 4) * ‖x - xStar‖` and
`grlmStep F c z x ∈ S`. -/
theorem grlmStep_mem_localRegion
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {z x : EuclideanSpace ℝ (Fin d)}
    (hx : InLocalRegion L₁ L₂ c μ xStar x) (hz : InLocalRegion L₁ L₂ c μ xStar z) :
    ‖grlmStep F c z x - xStar‖ ≤ (3 / 4 : ℝ) * ‖x - xStar‖ ∧
      InLocalRegion L₁ L₂ c μ xStar (grlmStep F c z x) := by
  have hμ := hsol.mu_pos
  have hL₁ := hF.L₁_nonneg
  have hL₂ := hF.L₂_nonneg
  have hrec := grlmStep_local_recursion_split hF hsol hc (x := x) hz
  dsimp only at hrec
  obtain ⟨hx1, hx2⟩ := (inLocalRegion_iff L₁ L₂ c μ xStar x).mp hx
  obtain ⟨hz1, _⟩ := (inLocalRegion_iff L₁ L₂ c μ xStar z).mp hz
  have hα₁_x : localAlpha₁ L₁ L₂ μ * ‖x - xStar‖ ≤ 1 / 18 := by
    rw [localAlpha₁_def, div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hμ) (by norm_num)]
    linarith
  have hα₁_z : localAlpha₁ L₁ L₂ μ * ‖z - xStar‖ ≤ 1 / 18 := by
    rw [localAlpha₁_def, div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos hμ) (by norm_num)]
    linarith
  have hα₂_x : localAlpha₂ L₁ c μ * Real.sqrt ‖x - xStar‖ ≤ 1 / 4 := by
    have hsq : (localAlpha₂ L₁ c μ * Real.sqrt ‖x - xStar‖) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      rw [mul_pow, localAlpha₂_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le,
        Real.sq_sqrt (norm_nonneg _), show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num,
        div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact (sq_le_sq₀ (mul_nonneg (localAlpha₂_nonneg hL₁ c μ) (Real.sqrt_nonneg _))
      (by norm_num)).mp hsq
  have hrpow : ‖x - xStar‖ ^ (3 / 2 : ℝ) = Real.sqrt ‖x - xStar‖ * ‖x - xStar‖ := by
    rw [Real.sqrt_eq_rpow]
    conv_rhs => rhs; rw [← Real.rpow_one ‖x - xStar‖]
    rw [← Real.rpow_add' (norm_nonneg _) (by norm_num)]
    norm_num
  have hcontract : ‖grlmStep F c z x - xStar‖ ≤ (3 / 4 : ℝ) * ‖x - xStar‖ := by
    rw [hrpow] at hrec
    have h1 : 5 * localAlpha₁ L₁ L₂ μ * ‖x - xStar‖ ^ 2 =
        (5 * (localAlpha₁ L₁ L₂ μ * ‖x - xStar‖)) * ‖x - xStar‖ := by ring
    have h2 : localAlpha₂ L₁ c μ * (Real.sqrt ‖x - xStar‖ * ‖x - xStar‖) =
        (localAlpha₂ L₁ c μ * Real.sqrt ‖x - xStar‖) * ‖x - xStar‖ := by ring
    have h3 : 4 * localAlpha₁ L₁ L₂ μ * ‖z - xStar‖ * ‖x - xStar‖ =
        (4 * (localAlpha₁ L₁ L₂ μ * ‖z - xStar‖)) * ‖x - xStar‖ := by ring
    have hsum : 5 * (localAlpha₁ L₁ L₂ μ * ‖x - xStar‖) +
        localAlpha₂ L₁ c μ * Real.sqrt ‖x - xStar‖ +
        4 * (localAlpha₁ L₁ L₂ μ * ‖z - xStar‖) ≤ 3 / 4 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (norm_nonneg (x - xStar))
    linarith
  refine ⟨hcontract, ?_⟩
  rw [inLocalRegion_iff]
  have hle_norm : ‖grlmStep F c z x - xStar‖ ≤ ‖x - xStar‖ := by
    linarith [norm_nonneg (x - xStar)]
  constructor
  · calc
      18 * L₁ * L₂ * ‖grlmStep F c z x - xStar‖
        ≤ 18 * L₁ * L₂ * ‖x - xStar‖ := mul_le_mul_of_nonneg_left hle_norm (by positivity)
      _ ≤ μ ^ 2 := hx1
  · calc
      64 * L₁ ^ 2 * c * ‖grlmStep F c z x - xStar‖
        ≤ 64 * L₁ ^ 2 * c * ‖x - xStar‖ := mul_le_mul_of_nonneg_left hle_norm (by positivity)
      _ ≤ μ ^ 4 := hx2

/-- Specialization of `grlmStep_local_recursion_split` to the fractional `min`-ball hypothesis
when `0 < L₂`. -/
theorem grlmStep_local_recursion_of_le_min
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hL₂ : 0 < L₂) (hc : 0 < c) {z x : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c))) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ‖grlmStep F c z x - xStar‖ ≤
      5 * α₁ * ‖x - xStar‖ ^ 2 + α₂ * ‖x - xStar‖ ^ (3 / 2 : ℝ) +
        4 * α₁ * ‖z - xStar‖ * ‖x - xStar‖ :=
  grlmStep_local_recursion_split hF hsol hc
    ((inLocalRegion_iff_le_min (hsol.mu_pos.trans_le (hsol.mu_le_L₁ hF)) hL₂ hc xStar z).mpr hz)

/-- Specialization of `grlmStep_mem_localRegion` to the fractional `min`-ball hypothesis when
`0 < L₂`. -/
theorem grlmStep_mem_localRegion_of_le_min
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hL₂ : 0 < L₂) (hc : 0 < c) {z x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c)))
    (hz : ‖z - xStar‖ ≤ min (μ ^ 2 / (18 * L₁ * L₂)) (μ ^ 4 / (64 * L₁ ^ 2 * c))) :
    ‖grlmStep F c z x - xStar‖ ≤ (3 / 4 : ℝ) * ‖x - xStar‖ ∧
      InLocalRegion L₁ L₂ c μ xStar (grlmStep F c z x) :=
  grlmStep_mem_localRegion hF hsol hc
    ((inLocalRegion_iff_le_min (hsol.mu_pos.trans_le (hsol.mu_le_L₁ hF)) hL₂ hc xStar x).mpr hx)
    ((inLocalRegion_iff_le_min (hsol.mu_pos.trans_le (hsol.mu_le_L₁ hF)) hL₂ hc xStar z).mpr hz)

end LocalRecursion

section LocalSuperlinear

variable {d : ℕ}

/-- Invariance of `InLocalRegion` along the entire GRLM trajectory whenever `x₀ ∈ S`. -/
theorem grlmSeq_mem_localRegion
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : InLocalRegion L₁ L₂ c μ xStar x₀)
    (m : ℕ) :
    ∀ t : ℕ, InLocalRegion L₁ L₂ c μ xStar (grlmSeq F x₀ c m t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      simpa [grlmSeq_zero] using hx₀
    | succ k =>
      have hk : InLocalRegion L₁ L₂ c μ xStar (grlmSeq F x₀ c m k) := ih k (Nat.lt_succ_self k)
      have hsnap : InLocalRegion L₁ L₂ c μ xStar (grlmSeq F x₀ c m (snapshotIdx m k)) :=
        ih (snapshotIdx m k) (Nat.lt_succ_of_le (snapshotIdx_le m k))
      rw [grlmSeq_succ]
      exact (grlmStep_mem_localRegion hF hsol hc hk hsnap).2

/-- Tighter Loewner lower bound `((15 / 16) * μ ^ 2) • 1 ≤ G(z)` whenever `z` lies in the ball
`2 * L₁ * L₂ * ‖z - xStar‖ ≤ μ ^ 2 / 16`. -/
private lemma gramMatrix_loewner_ge_fifteen_sixteenths
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : 2 * L₁ * L₂ * ‖z - xStar‖ ≤ μ ^ 2 / 16) :
    ((15 / 16 : ℝ) * μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ gramMatrix (jacobian F z) := by
  have hdiff_le : ‖gramMatrix (jacobian F z) - gramMatrix (jacobian F xStar)‖ ≤ μ ^ 2 / 16 := by
    have h := hF.norm_gramMatrix_sub_le xStar z
    rw [norm_sub_rev xStar z] at h
    exact h.trans hz
  have hHerm1 : (((15 / 16 : ℝ) * μ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  refine loewner_le_of_inner_le hHerm1 (isHermitian_gramMatrix _) fun v ↦ ?_
  have h1_v : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin v = v := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (𝕜 := ℝ), map_one]
    rfl
  have h1 : μ ^ 2 * ‖v‖ ^ 2 ≤ ⟪v, (gramMatrix (jacobian F xStar)).toEuclideanLin v⟫_ℝ := by
    have hlo := inner_le_of_loewner_le
      (minSingularValue_sq_smul_one_le_gramMatrix (jacobian F xStar)) v
    rw [hsol.minSingularValue_eq, map_smul, LinearMap.smul_apply, h1_v,
      inner_smul_right, real_inner_self_eq_norm_sq] at hlo
    exact hlo
  have hpert : |⟪v, (gramMatrix (jacobian F z) -
      gramMatrix (jacobian F xStar)).toEuclideanLin v⟫_ℝ| ≤ (μ ^ 2 / 16) * ‖v‖ ^ 2 := by
    calc
      |⟪v, (gramMatrix (jacobian F z) - gramMatrix (jacobian F xStar)).toEuclideanLin v⟫_ℝ|
        ≤ ‖v‖ * ‖(gramMatrix (jacobian F z) -
            gramMatrix (jacobian F xStar)).toEuclideanLin v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖gramMatrix (jacobian F z) - gramMatrix (jacobian F xStar)‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le _ v) (norm_nonneg v)
      _ = ‖gramMatrix (jacobian F z) - gramMatrix (jacobian F xStar)‖ * ‖v‖ ^ 2 := by ring
      _ ≤ (μ ^ 2 / 16) * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right hdiff_le (sq_nonneg _)
  have hdecomp : ⟪v, (gramMatrix (jacobian F z)).toEuclideanLin v⟫_ℝ =
      ⟪v, (gramMatrix (jacobian F xStar)).toEuclideanLin v⟫_ℝ +
        ⟪v, (gramMatrix (jacobian F z) -
          gramMatrix (jacobian F xStar)).toEuclideanLin v⟫_ℝ := by
    rw [map_sub Matrix.toEuclideanLin, LinearMap.sub_apply, inner_sub_right]
    ring
  have hlhs : ⟪v, (((15 / 16 : ℝ) * μ ^ 2) •
      (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin v⟫_ℝ =
      ((15 / 16 : ℝ) * μ ^ 2) * ‖v‖ ^ 2 := by
    rw [map_smul, LinearMap.smul_apply, h1_v, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hlhs, hdecomp]
  linarith [neg_le_of_abs_le hpert]

/-- **Local Superlinear Convergence of GRLM**: whenever `0 < m`, `0 < c`, and
`‖x₀ - xStar‖ ≤ 1 / (32 * (α₁ + α₂²))`, every GRLM iterate satisfies
`‖x_t - xStar‖ ≤ (1 / (2 * (α₁ + α₂²))) *`
`(1 / 2) ^ (2 * (1 + (1 + m / 2) ^ (t / m)) * (1 + (t % m) / 2))`. -/
theorem grlmSeq_local_superlinear
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    {m : ℕ} (hm : 0 < m) (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ‖x₀ - xStar‖ ≤
      1 / (32 * (localAlpha₁ L₁ L₂ μ + localAlpha₂ L₁ c μ ^ 2))) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ∀ t : ℕ,
      ‖grlmSeq F x₀ c m t - xStar‖ ≤
        (1 / (2 * (α₁ + α₂ ^ 2))) *
          (1 / 2 : ℝ) ^ (2 * (1 + (1 + (m : ℝ) / 2) ^ (t / m)) * (1 + ((t % m : ℕ) : ℝ) / 2)) := by
  dsimp only
  set α₁ := localAlpha₁ L₁ L₂ μ
  set α₂ := localAlpha₂ L₁ c μ
  set η := 2 * (α₁ + α₂ ^ 2)
  have hμ := hsol.mu_pos
  have hL₁_pos : 0 < L₁ := hμ.trans_le (hsol.mu_le_L₁ hF)
  have hα₁_nn : 0 ≤ α₁ := localAlpha₁_nonneg hF.L₁_nonneg hF.L₂_nonneg μ
  have hα₂_pos : 0 < α₂ := localAlpha₂_pos hL₁_pos hc hμ.ne'
  have hη_pos : 0 < η := by positivity
  let s : ℕ → ℝ := fun t ↦ η * ‖grlmSeq F x₀ c m t - xStar‖
  have hs_nn : ∀ t, 0 ≤ s t := fun t ↦ mul_nonneg hη_pos.le (norm_nonneg _)
  have hs0 : s 0 ≤ (1 / 2 : ℝ) ^ 4 := by
    dsimp [s]
    rw [grlmSeq_zero]
    have h1 : 32 * (α₁ + α₂ ^ 2) * ‖x₀ - xStar‖ ≤ 1 := (le_div_iff₀' (by positivity)).mp hx₀
    dsimp [η]
    linarith
  have hrec : ∀ t, s t ≤ (1 / 2 : ℝ) ^ 4 → s (m * (t / m)) ≤ (1 / 2 : ℝ) ^ 4 →
      s (t + 1) ≤ (4 / 3 : ℝ) * s t ^ 2 + (2 / 5 : ℝ) * (s t) ^ ((3 : ℝ) / 2) +
        (16 / 15 : ℝ) * s (m * (t / m)) * s t := by
    intro t _ hsnap_16
    set x := grlmSeq F x₀ c m t
    set z := grlmSeq F x₀ c m (snapshotIdx m t)
    set d_t := ‖x - xStar‖
    set d_z := ‖z - xStar‖
    have hs_t : s t = η * d_t := rfl
    have hs_z : s (m * (t / m)) = η * d_z := by
      dsimp [s, d_z, z]
      rw [snapshotIdx_def]
    have h2α₁ : 2 * α₁ ≤ η := by
      dsimp [η]
      linarith [sq_nonneg α₂]
    have hz_rad : 2 * L₁ * L₂ * d_z ≤ μ ^ 2 / 16 := by
      have hz_s : η * d_z ≤ 1 / 16 := by
        rw [hs_z] at hsnap_16
        linarith [show ((1 / 2 : ℝ) ^ 4) = 1 / 16 by norm_num]
      have h2α_dz : 2 * α₁ * d_z ≤ 1 / 16 :=
        (mul_le_mul_of_nonneg_right h2α₁ (norm_nonneg _)).trans hz_s
      have hmul : 2 * L₁ * L₂ * d_z = μ ^ 2 * (2 * α₁ * d_z) := by
        dsimp [α₁]
        rw [localAlpha₁_def]
        field_simp [hμ.ne']
      calc
        2 * L₁ * L₂ * d_z = μ ^ 2 * (2 * α₁ * d_z) := hmul
        _ ≤ μ ^ 2 * (1 / 16 : ℝ) := mul_le_mul_of_nonneg_left h2α_dz (sq_nonneg μ)
        _ = μ ^ 2 / 16 := by ring
    have hGz := gramMatrix_loewner_ge_fifteen_sixteenths hF hsol hz_rad
    have hraw := grlmStep_local_recursion_of_loewner hF hsol hc
      (by positivity : 0 < (15 / 16 : ℝ) * μ ^ 2) hGz (x := x)
    have htri : ‖z - x‖ ≤ d_z + d_t := by
      calc
        ‖z - x‖ = ‖(z - xStar) - (x - xStar)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ d_z + d_t := norm_sub_le (z - xStar) (x - xStar)
    have hstep : ‖grlmSeq F x₀ c m (t + 1) - xStar‖ ≤
        (8 / 3 : ℝ) * α₁ * d_t ^ 2 + (8 / 15 : ℝ) * α₂ * d_t ^ (3 / 2 : ℝ) +
          (32 / 15 : ℝ) * α₁ * d_z * d_t := by
      have hL₁_nn := hF.L₁_nonneg
      have hL₂_nn := hF.L₂_nonneg
      have hcomb :
          L₁ * (L₂ / 2 * d_t ^ 2) + 2 * L₁ * L₂ * ‖z - x‖ * d_t +
              L₁ * Real.sqrt c * d_t ^ (3 / 2 : ℝ) ≤
            L₁ * (L₂ / 2 * d_t ^ 2) + 2 * L₁ * L₂ * (d_z + d_t) * d_t +
              L₁ * Real.sqrt c * d_t ^ (3 / 2 : ℝ) := by
        have hmid : 2 * L₁ * L₂ * ‖z - x‖ * d_t ≤ 2 * L₁ * L₂ * (d_z + d_t) * d_t := by
          gcongr
        linarith
      have hstep1 : ‖grlmSeq F x₀ c m (t + 1) - xStar‖ ≤
          (1 / ((15 / 16 : ℝ) * μ ^ 2)) *
            (L₁ * (L₂ / 2 * d_t ^ 2) + 2 * L₁ * L₂ * (d_z + d_t) * d_t +
              L₁ * Real.sqrt c * d_t ^ (3 / 2 : ℝ)) := by
        rw [grlmSeq_succ]
        exact hraw.trans (mul_le_mul_of_nonneg_left hcomb (by positivity))
      refine hstep1.trans_eq ?_
      dsimp [α₁, α₂]
      rw [localAlpha₁_def, localAlpha₂_def]
      field_simp [hμ.ne']
      ring
    have hmul : s (t + 1) ≤
        (8 / 3 : ℝ) * α₁ * η * d_t ^ 2 + (8 / 15 : ℝ) * α₂ * η * d_t ^ (3 / 2 : ℝ) +
          (32 / 15 : ℝ) * α₁ * η * d_z * d_t := by
      dsimp [s]
      calc
        η * ‖grlmSeq F x₀ c m (t + 1) - xStar‖
          ≤ η * ((8 / 3 : ℝ) * α₁ * d_t ^ 2 + (8 / 15 : ℝ) * α₂ * d_t ^ (3 / 2 : ℝ) +
              (32 / 15 : ℝ) * α₁ * d_z * d_t) := mul_le_mul_of_nonneg_left hstep hη_pos.le
        _ = (8 / 3 : ℝ) * α₁ * η * d_t ^ 2 + (8 / 15 : ℝ) * α₂ * η * d_t ^ (3 / 2 : ℝ) +
              (32 / 15 : ℝ) * α₁ * η * d_z * d_t := by ring
    have ht1 : (8 / 3 : ℝ) * α₁ * η * d_t ^ 2 ≤ (4 / 3 : ℝ) * (s t) ^ 2 := by
      rw [hs_t, mul_pow]
      have hcoeff : (8 / 3 : ℝ) * α₁ * η ≤ (4 / 3 : ℝ) * η ^ 2 := by nlinarith
      calc
        (8 / 3 : ℝ) * α₁ * η * d_t ^ 2 ≤ ((4 / 3 : ℝ) * η ^ 2) * d_t ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg d_t)
        _ = (4 / 3 : ℝ) * (η ^ 2 * d_t ^ 2) := by ring
    have ht2 : (8 / 15 : ℝ) * α₂ * η * d_t ^ (3 / 2 : ℝ) ≤
        (2 / 5 : ℝ) * (s t) ^ ((3 : ℝ) / 2) := by
      rw [hs_t, Real.mul_rpow hη_pos.le (norm_nonneg _)]
      have h2α₂ : 2 * α₂ ^ 2 ≤ η := by
        dsimp [η]
        linarith
      have hrpow_η : η ^ ((3 : ℝ) / 2) = η * Real.sqrt η := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
          Real.rpow_add hη_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      have hsqrt2 : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]
        norm_num
      have hsqrt_η : Real.sqrt 2 * α₂ ≤ Real.sqrt η := by
        rw [Real.le_sqrt (by positivity) hη_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
        exact h2α₂
      have h43 : (4 / 3 : ℝ) * α₂ ≤ Real.sqrt η :=
        (mul_le_mul_of_nonneg_right hsqrt2 hα₂_pos.le).trans hsqrt_η
      have hcoeff : (8 / 15 : ℝ) * α₂ * η ≤ (2 / 5 : ℝ) * (η * Real.sqrt η) := by nlinarith
      rw [hrpow_η]
      calc
        (8 / 15 : ℝ) * α₂ * η * d_t ^ (3 / 2 : ℝ)
          ≤ ((2 / 5 : ℝ) * (η * Real.sqrt η)) * d_t ^ (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg _) _)
        _ = (2 / 5 : ℝ) * (η * Real.sqrt η * d_t ^ (3 / 2 : ℝ)) := by ring
    have ht3 : (32 / 15 : ℝ) * α₁ * η * d_z * d_t ≤ (16 / 15 : ℝ) * s (m * (t / m)) * s t := by
      rw [hs_z, hs_t]
      have hcoeff : (32 / 15 : ℝ) * α₁ * η ≤ (16 / 15 : ℝ) * (η * η) := by nlinarith
      calc
        (32 / 15 : ℝ) * α₁ * η * d_z * d_t = ((32 / 15 : ℝ) * α₁ * η) * (d_z * d_t) := by ring
        _ ≤ ((16 / 15 : ℝ) * (η * η)) * (d_z * d_t) :=
            mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (16 / 15 : ℝ) * (η * d_z) * (η * d_t) := by ring
    linarith only [hmul, ht1, ht2, ht3]
  intro t
  have hb := superlinear_seq_bound_of_weights hm (c₁ := 4 / 3) (c₂ := 2 / 5) (c₃ := 16 / 15)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs_nn hs0 hrec t
  dsimp [s] at hb
  calc
    ‖grlmSeq F x₀ c m t - xStar‖
      = (1 / η) * (η * ‖grlmSeq F x₀ c m t - xStar‖) := by
        field_simp [hη_pos.ne']
    _ ≤ (1 / (2 * (α₁ + α₂ ^ 2))) *
          (1 / 2 : ℝ) ^ (2 * (1 + (1 + (m : ℝ) / 2) ^ (t / m)) * (1 + ((t % m : ℕ) : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)

/-- At `m = 1` (`z = x`), the snapshot discrepancy `‖z - x‖` vanishes, so `grlmStep F c x x`
satisfies the pure two-term local recursion without any `4 α₁` error term. -/
theorem grlmStep_m_one_local_recursion
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {x : EuclideanSpace ℝ (Fin d)}
    (hx : InLocalRegion L₁ L₂ c μ xStar x) :
    ‖grlmStep F c x x - xStar‖ ≤
      localAlpha₁ L₁ L₂ μ * ‖x - xStar‖ ^ 2 +
        localAlpha₂ L₁ c μ * ‖x - xStar‖ ^ (3 / 2 : ℝ) := by
  have hrec := grlmStep_local_recursion hF hsol hc (x := x) hx
  dsimp only at hrec
  simpa using hrec

/-- **Local Convergence for Standard Regularized LM**:
under the initial condition `‖x₀ - xStar‖ ≤ 1 / (32 * (α₁ + α₂²))`, the standard
LM sequence (`m = 1`) satisfies
`‖x_t - xStar‖ ≤ (1 / (2 * (α₁ + α₂²))) * (1 / 2) ^ (4 * (1 + t / 2))`. -/
theorem standardLmSeq_local_linear_exp
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ‖x₀ - xStar‖ ≤
      1 / (32 * (localAlpha₁ L₁ L₂ μ + localAlpha₂ L₁ c μ ^ 2))) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ∀ t : ℕ,
      ‖standardLmSeq F x₀ c t - xStar‖ ≤
        (1 / (2 * (α₁ + α₂ ^ 2))) * (1 / 2 : ℝ) ^ (4 * (1 + (t : ℝ) / 2)) := by
  dsimp only
  set α₁ := localAlpha₁ L₁ L₂ μ
  set α₂ := localAlpha₂ L₁ c μ
  set η₀ := 2 * (α₁ + α₂ ^ 2)
  have hμ := hsol.mu_pos
  have hL₁_pos : 0 < L₁ := hμ.trans_le (hsol.mu_le_L₁ hF)
  have hα₁_nn : 0 ≤ α₁ := localAlpha₁_nonneg hF.L₁_nonneg hF.L₂_nonneg μ
  have hα₂_pos : 0 < α₂ := localAlpha₂_pos hL₁_pos hc hμ.ne'
  have hη₀_pos : 0 < η₀ := by positivity
  have hx₀_reg : InLocalRegion L₁ L₂ c μ xStar x₀ := by
    rw [inLocalRegion_iff]
    have hmul : 16 * η₀ * ‖x₀ - xStar‖ ≤ 1 := by
      have h1 : 32 * (α₁ + α₂ ^ 2) * ‖x₀ - xStar‖ ≤ 1 :=
        (le_div_iff₀' (by positivity)).mp hx₀
      linarith
    constructor
    · have h18 : 18 * α₁ ≤ 16 * η₀ := by
        dsimp [η₀]
        nlinarith [sq_nonneg α₂]
      calc
        18 * L₁ * L₂ * ‖x₀ - xStar‖ = μ ^ 2 * (18 * α₁ * ‖x₀ - xStar‖) := by
          dsimp [α₁]
          rw [localAlpha₁_def]
          field_simp [hμ.ne']
        _ ≤ μ ^ 2 * (16 * η₀ * ‖x₀ - xStar‖) := by gcongr
        _ ≤ μ ^ 2 * 1 := by gcongr
        _ = μ ^ 2 := mul_one _
    · have h16 : 16 * α₂ ^ 2 ≤ 16 * η₀ := by
        dsimp [η₀]
        linarith
      calc
        64 * L₁ ^ 2 * c * ‖x₀ - xStar‖ = μ ^ 4 * (16 * α₂ ^ 2 * ‖x₀ - xStar‖) := by
          dsimp [α₂]
          rw [localAlpha₂_def, div_pow, mul_pow, mul_pow, Real.sq_sqrt hc.le]
          field_simp [hμ.ne']
          ring
        _ ≤ μ ^ 4 * (16 * η₀ * ‖x₀ - xStar‖) := by gcongr
        _ ≤ μ ^ 4 * 1 := by gcongr
        _ = μ ^ 4 := mul_one _
  have hmem : ∀ t, InLocalRegion L₁ L₂ c μ xStar (standardLmSeq F x₀ c t) := by
    intro t
    rw [← grlmSeq_one_eq_standardLmSeq]
    exact grlmSeq_mem_localRegion hF hsol hc hx₀_reg 1 t
  let s : ℕ → ℝ := fun t ↦ η₀ * ‖standardLmSeq F x₀ c t - xStar‖
  have hs_bound : ∀ t, s t ≤ (1 / 2 : ℝ) ^ (4 * (1 + (t : ℝ) / 2)) := by
    intro t
    induction t with
    | zero =>
      dsimp [s]
      rw [standardLmSeq_zero]
      have h4 : (4 : ℝ) * (1 + ((0 : ℕ) : ℝ) / 2) = 4 := by norm_num
      have h16 : (1 / 2 : ℝ) ^ (4 : ℝ) = 1 / 16 := by norm_num
      rw [h4, h16]
      have h1 : 32 * (α₁ + α₂ ^ 2) * ‖x₀ - xStar‖ ≤ 1 :=
        (le_div_iff₀' (by positivity)).mp hx₀
      linarith
    | succ k ih =>
      have hk_reg := hmem k
      have hstep := grlmStep_m_one_local_recursion hF hsol hc hk_reg
      rw [← standardLmSeq_succ] at hstep
      set d_k := ‖standardLmSeq F x₀ c k - xStar‖
      have hs_k_nn : 0 ≤ s k := mul_nonneg hη₀_pos.le (norm_nonneg _)
      have hge4 : (4 : ℝ) ≤ 4 * (1 + (k : ℝ) / 2) := by
        have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        linarith
      have hsk_le : s k ≤ 1 / 16 := by
        have h16 : (1 / 2 : ℝ) ^ (4 * (1 + (k : ℝ) / 2)) ≤ (1 / 2 : ℝ) ^ (4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hge4
        have h16_eq : (1 / 2 : ℝ) ^ (4 : ℝ) = 1 / 16 := by norm_num
        exact ih.trans (h16.trans_eq h16_eq)
      have hsqrt_sk : Real.sqrt (s k) ≤ 1 / 4 := by
        calc
          Real.sqrt (s k) ≤ Real.sqrt (1 / 16) := Real.sqrt_le_sqrt hsk_le
          _ = 1 / 4 := by
            rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h1 : α₁ * η₀ * d_k ^ 2 ≤ (1 / 2 : ℝ) * s k ^ 2 := by
        change α₁ * η₀ * d_k ^ 2 ≤ (1 / 2 : ℝ) * (η₀ * d_k) ^ 2
        rw [mul_pow]
        have h2α : 2 * α₁ ≤ η₀ := by
          dsimp [η₀]
          linarith [sq_nonneg α₂]
        have hcoeff : α₁ * η₀ ≤ (1 / 2 : ℝ) * η₀ ^ 2 := by nlinarith
        calc
          α₁ * η₀ * d_k ^ 2 ≤ ((1 / 2 : ℝ) * η₀ ^ 2) * d_k ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg d_k)
          _ = (1 / 2 : ℝ) * (η₀ ^ 2 * d_k ^ 2) := by ring
      have h2 : α₂ * η₀ * d_k ^ (3 / 2 : ℝ) ≤
          (1 / Real.sqrt 2) * (s k) ^ ((3 : ℝ) / 2) := by
        change α₂ * η₀ * d_k ^ (3 / 2 : ℝ) ≤ (1 / Real.sqrt 2) * (η₀ * d_k) ^ ((3 : ℝ) / 2)
        rw [Real.mul_rpow hη₀_pos.le (norm_nonneg _)]
        have h2α2 : 2 * α₂ ^ 2 ≤ η₀ := by
          dsimp [η₀]
          linarith
        have hrpow_η : η₀ ^ ((3 : ℝ) / 2) = η₀ * Real.sqrt η₀ := by
          rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
            Real.rpow_add hη₀_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        have hsqrt_η : Real.sqrt 2 * α₂ ≤ Real.sqrt η₀ := by
          rw [Real.le_sqrt (by positivity) hη₀_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
          exact h2α2
        have hcoeff : α₂ * η₀ ≤ (1 / Real.sqrt 2) * (η₀ * Real.sqrt η₀) := by
          have hmul := mul_le_mul_of_nonneg_right hsqrt_η hη₀_pos.le
          have hdiv : α₂ * η₀ ≤ η₀ * Real.sqrt η₀ / Real.sqrt 2 := by
            rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
            linarith
          rwa [one_div_mul_eq_div]
        rw [hrpow_η]
        calc
          α₂ * η₀ * d_k ^ (3 / 2 : ℝ)
            ≤ ((1 / Real.sqrt 2) * (η₀ * Real.sqrt η₀)) * d_k ^ (3 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg (norm_nonneg _) _)
          _ = (1 / Real.sqrt 2) * (η₀ * Real.sqrt η₀ * d_k ^ (3 / 2 : ℝ)) := by ring
      have hrec_s :
          s (k + 1) ≤ (1 / 2 : ℝ) * s k ^ 2 + (1 / Real.sqrt 2) * (s k) ^ ((3 : ℝ) / 2) := by
        dsimp [s]
        calc
          η₀ * ‖standardLmSeq F x₀ c (k + 1) - xStar‖
            ≤ η₀ * (α₁ * d_k ^ 2 + α₂ * d_k ^ (3 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep hη₀_pos.le
          _ = α₁ * η₀ * d_k ^ 2 + α₂ * η₀ * d_k ^ (3 / 2 : ℝ) := by ring
          _ ≤ (1 / 2 : ℝ) * s k ^ 2 + (1 / Real.sqrt 2) * (s k) ^ ((3 : ℝ) / 2) :=
              add_le_add h1 h2
      have hrpow_32 : (s k) ^ ((3 : ℝ) / 2) = s k * Real.sqrt (s k) := by
        rw [show ((3 : ℝ) / 2) = 1 + (1 / 2 : ℝ) by norm_num,
          Real.rpow_add' hs_k_nn (by norm_num), Real.rpow_one, Real.sqrt_eq_rpow]
      have hsq_step : (1 / 2 : ℝ) * s k ^ 2 ≤ (1 / 32 : ℝ) * s k := by nlinarith
      have h32_step : (1 / Real.sqrt 2) * (s k) ^ ((3 : ℝ) / 2) ≤
          (1 / (4 * Real.sqrt 2)) * s k := by
        rw [hrpow_32]
        have hmul := mul_le_mul_of_nonneg_left hsqrt_sk hs_k_nn
        have hsqrt2_nn : 0 ≤ (1 / Real.sqrt 2 : ℝ) := by positivity
        calc
          (1 / Real.sqrt 2) * (s k * Real.sqrt (s k))
            ≤ (1 / Real.sqrt 2) * (s k * (1 / 4)) := mul_le_mul_of_nonneg_left hmul hsqrt2_nn
          _ = (1 / (4 * Real.sqrt 2)) * s k := by ring
      have hconst : (1 / 32 : ℝ) + 1 / (4 * Real.sqrt 2) ≤ 1 / 4 := by
        have hsqrt2_lb : (32 : ℝ) / 28 ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]
          norm_num
        have hinv : 1 / (4 * Real.sqrt 2) ≤ 7 / 32 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      have hstep_quarter : s (k + 1) ≤ (1 / 4 : ℝ) * s k := by
        have := mul_le_mul_of_nonneg_right hconst hs_k_nn
        linarith
      have hpow_step : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 * (1 + (k : ℝ) / 2)) =
          (1 / 2 : ℝ) ^ (4 * (1 + ((k + 1 : ℕ) : ℝ) / 2)) := by
        have hexp : 4 * (1 + ((k + 1 : ℕ) : ℝ) / 2) = 2 + 4 * (1 + (k : ℝ) / 2) := by
          push_cast
          ring
        rw [hexp, Real.rpow_add (by norm_num)]
        norm_num
      calc
        s (k + 1) ≤ (1 / 4 : ℝ) * s k := hstep_quarter
        _ ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (4 * (1 + (k : ℝ) / 2)) := by linarith
        _ = (1 / 2 : ℝ) ^ (4 * (1 + ((k + 1 : ℕ) : ℝ) / 2)) := hpow_step
  intro t
  have hb := hs_bound t
  dsimp [s] at hb
  calc
    ‖standardLmSeq F x₀ c t - xStar‖
      = (1 / η₀) * (η₀ * ‖standardLmSeq F x₀ c t - xStar‖) := by
        field_simp [hη₀_pos.ne']
    _ ≤ (1 / (2 * (α₁ + α₂ ^ 2))) * (1 / 2 : ℝ) ^ (4 * (1 + (t : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)

/-- `grlmSeq` at `m = 1` version of `standardLmSeq_local_linear_exp`. -/
theorem grlmSeq_m_one_local_linear_exp
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ‖x₀ - xStar‖ ≤
      1 / (32 * (localAlpha₁ L₁ L₂ μ + localAlpha₂ L₁ c μ ^ 2))) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ∀ t : ℕ,
      ‖grlmSeq F x₀ c 1 t - xStar‖ ≤
        (1 / (2 * (α₁ + α₂ ^ 2))) * (1 / 2 : ℝ) ^ (4 * (1 + (t : ℝ) / 2)) := by
  rw [grlmSeq_one_eq_standardLmSeq]
  exact standardLmSeq_local_linear_exp hF hsol hc hx₀

/-- Superlinear exponential decay `(1 / 2) ^ (2 * (1 + (3 / 2) ^ t))` for standard regularized LM
(`m = 1`) under `‖x₀ - xStar‖ ≤ 1 / (32 * (α₁ + α₂²))`. -/
theorem standardLmSeq_local_superlinear
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L₁ L₂ μ c : ℝ}
    {xStar : EuclideanSpace ℝ (Fin d)}
    (hF : HasBoundedLipJacobian F L₁ L₂) (hsol : IsNonDegenerateSolution F xStar μ)
    (hc : 0 < c) {x₀ : EuclideanSpace ℝ (Fin d)}
    (hx₀ : ‖x₀ - xStar‖ ≤
      1 / (32 * (localAlpha₁ L₁ L₂ μ + localAlpha₂ L₁ c μ ^ 2))) :
    let α₁ := localAlpha₁ L₁ L₂ μ
    let α₂ := localAlpha₂ L₁ c μ
    ∀ t : ℕ,
      ‖standardLmSeq F x₀ c t - xStar‖ ≤
        (1 / (2 * (α₁ + α₂ ^ 2))) * (1 / 2 : ℝ) ^ (2 * (1 + (3 / 2 : ℝ) ^ t)) := by
  intro α₁ α₂ t
  have h := grlmSeq_local_superlinear hF hsol Nat.one_pos hc hx₀ t
  rw [grlmSeq_one_eq_standardLmSeq] at h
  have hexp :
      2 * (1 + (1 + ((1 : ℕ) : ℝ) / 2) ^ (t / 1)) * (1 + ((t % 1 : ℕ) : ℝ) / 2) =
        2 * (1 + (3 / 2 : ℝ) ^ t) := by
    simp only [Nat.div_one, Nat.mod_one, Nat.cast_one, Nat.cast_zero, zero_div, add_zero, mul_one]
    norm_num
  rwa [hexp] at h

end LocalSuperlinear

end Papers.arxiv_2412_08561
