module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nikita Puchkin, Maxim Rakhuba, "Dimension-free Structured Covariance Estimation",
arXiv:2402.10032, https://arxiv.org/abs/2402.10032.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Moments.OrliczPsiNorm
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Quadratic-Form Exponential Moments and Explicit $\psi_2$ Sub-Gaussian Moment Bounds

This module formalizes the quadratic-form exponential-moment assumption and the explicit $\psi_2$
Orlicz sub-Gaussian concentration lemmas from Nikita Puchkin and Maxim Rakhuba,
*Dimension-free Structured Covariance Estimation* (`arXiv:2402.10032v1`):

1. **Quadratic-form exponential moments**: `ProbabilityTheory.HasQuadFormExpMoment`, expressing the
   local cumulant-generating-function bound
   $\log \mathbb{E}\exp(X^\top M X - \mathrm{Tr}(M \Sigma)) \le
   \omega^2 \|\Sigma^{1/2} M \Sigma^{1/2}\|_{\mathrm{Fr}}^2$
   whenever $\|\Sigma^{1/2} M \Sigma^{1/2}\|_{\mathrm{Fr}} \le 1 / \omega$, together with its
   integrability, log-MGF, and MGF projections, the whitening equivalence
   `ProbabilityTheory.hasQuadFormExpMoment_iff_standardized` for positive definite $\Sigma$, and a
   two-dimensional Rademacher non-vacuity witness.
2. **Directional $\psi_2$ Orlicz norm bound**: for standardized random vectors satisfying
   `HasQuadFormExpMoment Y 1 ω P` on a probability space, every linear projection $u^\top Y$ belongs
   to $L^{\psi_2}(P)$ with $\|u^\top Y\|_{\psi_2}^2 \le (1 + \omega) \|u\|_2^2 / \log 2$.
3. **Constant-free $\psi_2$ exponential moment bound**: for any centered random variable $\eta$ on a
   probability space with $\|\eta\|_{\psi_2} \le \sigma$, $\exp(\lambda \eta)$ is integrable and
   satisfies $\mathbb{E}[\exp(\lambda \eta)] \le \exp(\lambda^2 \sigma^2)$ for all
   $\lambda \in \mathbb{R}$.

## Main declarations

* `ProbabilityTheory.HasQuadFormExpMoment`, `ProbabilityTheory.hasQuadFormExpMoment_def`,
  `ProbabilityTheory.hasQuadFormExpMoment_iff`
* `ProbabilityTheory.HasQuadFormExpMoment.pos`,
  `ProbabilityTheory.HasQuadFormExpMoment.integrable_exp`,
  `ProbabilityTheory.HasQuadFormExpMoment.log_integral_exp_le`,
  `ProbabilityTheory.HasQuadFormExpMoment.integral_exp_le`
* `ProbabilityTheory.hasQuadFormExpMoment_iff_standardized`,
  `ProbabilityTheory.hasQuadFormExpMoment_two_rademacher`
* `ProbabilityTheory.HasQuadFormExpMoment.memOrliczPsi_two_dotProduct`,
  `ProbabilityTheory.HasQuadFormExpMoment.psiOrliczNorm_two_dotProduct_sq_le`
* `ProbabilityTheory.integrable_exp_mul_of_psiOrliczNorm_two_le`,
  `ProbabilityTheory.MemOrliczPsi.integrable_exp_mul`,
  `ProbabilityTheory.integral_exp_mul_le_of_psiOrliczNorm_two_le`

## Source correspondence

* `\label{as:orlicz}`:
  `ProbabilityTheory.HasQuadFormExpMoment`, `ProbabilityTheory.hasQuadFormExpMoment_def`,
  `ProbabilityTheory.hasQuadFormExpMoment_iff`, `ProbabilityTheory.HasQuadFormExpMoment.pos`,
  `ProbabilityTheory.HasQuadFormExpMoment.integrable_exp`,
  `ProbabilityTheory.HasQuadFormExpMoment.log_integral_exp_le`,
  `ProbabilityTheory.HasQuadFormExpMoment.integral_exp_le`,
  `ProbabilityTheory.hasQuadFormExpMoment_iff_standardized`.
* `\label{lem:psi_2_norm}`:
  `ProbabilityTheory.HasQuadFormExpMoment.memOrliczPsi_two_dotProduct`,
  `ProbabilityTheory.HasQuadFormExpMoment.psiOrliczNorm_two_dotProduct_sq_le`.
* `\label{lem:orlicz_exp_moment}`:
  `ProbabilityTheory.integrable_exp_mul_of_psiOrliczNorm_two_le`,
  `ProbabilityTheory.integral_exp_mul_le_of_psiOrliczNorm_two_le`.

## Formalization Notes

All formalized statements hold exactly as stated in `arXiv:2402.10032v1`. In the proof of
`\label{lem:orlicz_exp_moment}`, the intermediate step
evaluating $\prod_{j=1}^k \frac{j}{2j - 1} \le \frac{1}{3}$ for all $k \ge 2$ does not hold at
$k = 2$ (where the product equals $\frac{2}{3}$ and
$\frac{2 (2!)^2}{4!} (1 + 2 + \frac{1}{10}) = \frac{31}{30} > 1$). Splitting the fourth-moment
layer-cake integral at $\sigma^2 \log 2$ yields the sharper bound
$\mathbb{E}[\eta^4] \le \sigma^4 ((\log 2)^2 + 2 \log 2 + 2)$, for which
$\frac{31}{240} ((\log 2)^2 + 2 \log 2 + 2) < \frac{1}{2} = \frac{1}{2!}$, recovering the exact
bound $\mathbb{E}[\exp(\lambda \eta)] \le \exp(\lambda^2 \sigma^2)$ without modification.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal Topology

namespace Papers.arxiv_2402_10032

open Matrix

/-! ### 1. Quadratic-form exponential moments and whitening equivalence -/

section QuadFormExpMoment

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]

/-- Local sub-exponential moment condition on centered quadratic forms of a random vector
`X : Ω → d → ℝ` with scale matrix `S : Matrix d d ℝ` and parameter `ω > 0`: whenever
`‖CFC.sqrt S * M * CFC.sqrt S‖_F ≤ 1 / ω`, the shifted exponential quadratic form
`exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)` is `P`-integrable and its log-expectation is at most
`ω ^ 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖_F ^ 2`. -/
def HasQuadFormExpMoment (X : Ω → d → ℝ) (S : Matrix d d ℝ) (ω : ℝ) (P : Measure Ω) : Prop :=
  0 < ω ∧ ∀ (M : Matrix d d ℝ),
    (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω) →
      Integrable (fun ω' ↦ Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)) P ∧
        Real.log (∫ ω', Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P) ≤
          ω ^ 2 * (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ^ 2)

/-- Definitional expansion of `ProbabilityTheory.HasQuadFormExpMoment`. -/
lemma hasQuadFormExpMoment_def (X : Ω → d → ℝ) (S : Matrix d d ℝ) (ω : ℝ) (P : Measure Ω) :
    HasQuadFormExpMoment X S ω P =
      (0 < ω ∧ ∀ (M : Matrix d d ℝ),
        (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω) →
          Integrable (fun ω' ↦ Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)) P ∧
            Real.log (∫ ω', Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P) ≤
              ω ^ 2 * (open scoped Matrix.Norms.Frobenius in
                ‖CFC.sqrt S * M * CFC.sqrt S‖ ^ 2)) :=
  rfl

/-- Logical characterization of `ProbabilityTheory.HasQuadFormExpMoment`. -/
@[simp, grind =]
theorem hasQuadFormExpMoment_iff {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω : ℝ} {P : Measure Ω} :
    HasQuadFormExpMoment X S ω P ↔
      0 < ω ∧ ∀ (M : Matrix d d ℝ),
        (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω) →
          Integrable (fun ω' ↦ Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)) P ∧
            Real.log (∫ ω', Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P) ≤
              ω ^ 2 * (open scoped Matrix.Norms.Frobenius in
                ‖CFC.sqrt S * M * CFC.sqrt S‖ ^ 2) :=
  Iff.rfl

/-- Strict positivity `0 < ω` of the parameter in `HasQuadFormExpMoment X S ω P`. -/
theorem HasQuadFormExpMoment.pos {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω : ℝ} {P : Measure Ω}
    (h : HasQuadFormExpMoment X S ω P) : 0 < ω :=
  h.1

/-- Integrability of `exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)` under
`HasQuadFormExpMoment X S ω P` when `‖CFC.sqrt S * M * CFC.sqrt S‖_F ≤ 1 / ω`. -/
theorem HasQuadFormExpMoment.integrable_exp {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω : ℝ}
    {P : Measure Ω} (h : HasQuadFormExpMoment X S ω P) {M : Matrix d d ℝ}
    (hM : open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω) :
    Integrable (fun ω' ↦ Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)) P :=
  (h.2 M hM).1

/-- Upper bound on the log-expectation of `exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)` under
`HasQuadFormExpMoment X S ω P` when `‖CFC.sqrt S * M * CFC.sqrt S‖_F ≤ 1 / ω`. -/
theorem HasQuadFormExpMoment.log_integral_exp_le {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω : ℝ}
    {P : Measure Ω} (h : HasQuadFormExpMoment X S ω P) {M : Matrix d d ℝ}
    (hM : open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω) :
    Real.log (∫ ω', Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P) ≤
      ω ^ 2 * (open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ^ 2) :=
  (h.2 M hM).2

/-- Exponential-moment bound `∫ exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P ≤
exp (ω ^ 2 * ‖CFC.sqrt S * M * CFC.sqrt S‖_F ^ 2)` under `HasQuadFormExpMoment X S ω P`. -/
theorem HasQuadFormExpMoment.integral_exp_le {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω : ℝ}
    {P : Measure Ω} (h : HasQuadFormExpMoment X S ω P) {M : Matrix d d ℝ}
    (hM : open scoped Matrix.Norms.Frobenius in ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω) :
    ∫ ω', Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P ≤
      Real.exp (ω ^ 2 * (open scoped Matrix.Norms.Frobenius in
        ‖CFC.sqrt S * M * CFC.sqrt S‖ ^ 2)) := by
  have hnonneg : 0 ≤ ∫ ω', Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) ∂P :=
    integral_nonneg fun _ ↦ (Real.exp_pos _).le
  rcases eq_or_lt_of_le hnonneg with h0 | hpos
  · rw [← h0]; exact (Real.exp_pos _).le
  · exact (Real.log_le_iff_le_exp hpos).mp (h.log_integral_exp_le hM)

/-- Whitening equivalence for `HasQuadFormExpMoment`: for any positive definite covariance matrix
`S`, `X` satisfies `HasQuadFormExpMoment X S ω P` if and only if the standardized vector
`(CFC.sqrt S)⁻¹ *ᵥ X` satisfies `HasQuadFormExpMoment · 1 ω P`. -/
theorem hasQuadFormExpMoment_iff_standardized {X : Ω → d → ℝ} {S : Matrix d d ℝ} {ω : ℝ}
    {P : Measure Ω} (hS : S.PosDef) :
    HasQuadFormExpMoment X S ω P ↔
      HasQuadFormExpMoment (fun ω' ↦ (CFC.sqrt S)⁻¹ *ᵥ X ω') 1 ω P := by
  set R : Matrix d d ℝ := CFC.sqrt S
  have hRR : R * R = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hR_tr : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hR_psd.isHermitian.eq
  have hu : IsUnit R.det := isUnit_iff_ne_zero.mpr fun h0 ↦ by
    have hp := hS.det_pos; rw [← hRR, Matrix.det_mul, h0, mul_zero] at hp; exact lt_irrefl 0 hp
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hu
  have hinv_mul_R : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hu
  have hsymm_vec : ∀ y : d → ℝ, y ᵥ* R = R *ᵥ y := fun y ↦ by
    ext j; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.transpose_apply R i j, hR_tr, mul_comm]
  have hquad : ∀ (M : Matrix d d ℝ) (x : d → ℝ),
      (R⁻¹ *ᵥ x) ⬝ᵥ (R * M * R) *ᵥ (R⁻¹ *ᵥ x) = x ⬝ᵥ M *ᵥ x := fun M x ↦ by
    have hmul : (R * M * R) *ᵥ (R⁻¹ *ᵥ x) = R *ᵥ (M *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (R * M) R R⁻¹, hR_mul_inv, Matrix.mul_one,
        ← Matrix.mulVec_mulVec]
    rw [hmul, Matrix.dotProduct_mulVec, hsymm_vec, Matrix.mulVec_mulVec, hR_mul_inv,
      Matrix.one_mulVec]
  have htrace : ∀ M : Matrix d d ℝ, ((R * M * R) * 1).trace = (M * S).trace := fun M ↦ by
    rw [Matrix.mul_one, Matrix.mul_assoc R M R, Matrix.trace_mul_comm R (M * R),
      Matrix.mul_assoc M R R, hRR]
  refine ⟨fun ⟨hω, hX⟩ ↦ ⟨hω, fun V hV ↦ ?_⟩, fun ⟨hω, hY⟩ ↦ ⟨hω, fun M hM ↦ ?_⟩⟩
  · have hV' : ‖V‖ ≤ 1 / ω := by
      simpa only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one] using hV
    set M : Matrix d d ℝ := R⁻¹ * V * R⁻¹
    have hRM : R * M * R = V := by
      calc R * (R⁻¹ * V * R⁻¹) * R
          = ((R * R⁻¹) * V) * (R⁻¹ * R) := by simp only [Matrix.mul_assoc]
        _ = V := by rw [hR_mul_inv, hinv_mul_R, Matrix.one_mul, Matrix.mul_one]
    have hM_norm : ‖CFC.sqrt S * M * CFC.sqrt S‖ ≤ 1 / ω := by
      change ‖R * M * R‖ ≤ 1 / ω; simpa only [hRM] using hV'
    have hXM := hX M hM_norm
    have hfun : (fun ω' ↦ Real.exp ((R⁻¹ *ᵥ X ω') ⬝ᵥ V *ᵥ (R⁻¹ *ᵥ X ω') - (V * 1).trace)) =
        fun ω' ↦ Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace) := by
      ext ω'; rw [← hRM, hquad M (X ω'), htrace M]
    rw [hfun]
    refine ⟨hXM.1, hXM.2.trans_eq ?_⟩
    change ω ^ 2 * ‖R * M * R‖ ^ 2 = _
    simp only [hRM, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
  · set V : Matrix d d ℝ := R * M * R
    have hV : ‖CFC.sqrt (1 : Matrix d d ℝ) * V * CFC.sqrt 1‖ ≤ 1 / ω := by
      simpa only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one] using hM
    have hYV := hY V hV
    have hfun : (fun ω' ↦ Real.exp (X ω' ⬝ᵥ M *ᵥ X ω' - (M * S).trace)) =
        fun ω' ↦ Real.exp ((R⁻¹ *ᵥ X ω') ⬝ᵥ V *ᵥ (R⁻¹ *ᵥ X ω') - (V * 1).trace) := by
      ext ω'; rw [← hquad M (X ω'), ← htrace M]
    rw [hfun]
    refine ⟨hYV.1, hYV.2.trans_eq ?_⟩
    simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]

end QuadFormExpMoment

/-! ### 2. Directional $\psi_2$ Orlicz norm bound -/

section DirectionalPsiTwo

private lemma rankOne_quadForm_and_norm {d : Type*} [Fintype d] (u : d → ℝ) {s : ℝ} (hs : 0 < s) :
    let M : Matrix d d ℝ := Matrix.of fun i j ↦ u i * u j / s
    (∀ y : d → ℝ, y ⬝ᵥ M *ᵥ y = (u ⬝ᵥ y) ^ 2 / s) ∧
      M.trace = (u ⬝ᵥ u) / s ∧ ‖M‖ = (u ⬝ᵥ u) / s := by
  intro M
  have huu_nonneg : 0 ≤ u ⬝ᵥ u :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hquad : ∀ y : d → ℝ, y ⬝ᵥ M *ᵥ y = (u ⬝ᵥ y) ^ 2 / s := fun y ↦ by
    simp only [M, Matrix.mulVec, Matrix.of_apply, dotProduct]
    calc ∑ i, y i * ∑ j, u i * u j / s * y j
        = (∑ i, y i * u i) * (∑ j, u j * y j) / s := by
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          simp_rw [show ∀ j, y i * (u i * u j / s * y j) = (y i * u i * (u j * y j)) / s from
            fun j ↦ by ring, ← Finset.sum_div]
      _ = (∑ i, u i * y i) ^ 2 / s := by
          congr 1; rw [sq]; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm (y i) (u i)
  have htr : M.trace = (u ⬝ᵥ u) / s := by
    simp only [M, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, dotProduct, Finset.sum_div]
  have hnorm : ‖M‖ = (u ⬝ᵥ u) / s := by
    rw [Matrix.frobenius_norm_def]
    have hsum : ∑ i : d, ∑ j : d, ‖M i j‖ ^ (2 : ℝ) = ((u ⬝ᵥ u) / s) ^ 2 := by
      have hcell : ∀ i j : d, ‖M i j‖ ^ (2 : ℝ) = u i ^ 2 * u j ^ 2 / s ^ 2 := fun i j ↦ by
        rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
        dsimp only [M, Matrix.of_apply]; ring
      simp_rw [hcell, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [div_pow]; congr 1
      simp only [dotProduct, sq]
    rw [hsum, ← Real.sqrt_eq_rpow, Real.sqrt_sq (div_nonneg huu_nonneg hs.le)]
  exact ⟨hquad, htr, hnorm⟩

variable {Ω d : Type*} [MeasurableSpace Ω] [Fintype d] [DecidableEq d]

private lemma eOrliczPsiNorm_two_dotProduct_le {Y : Ω → d → ℝ} {ω : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : HasQuadFormExpMoment Y 1 ω P) (u : d → ℝ) :
    eOrliczPsiNorm 2 (fun ω' ↦ u ⬝ᵥ Y ω') P ≤
      ENNReal.ofReal (Real.sqrt ((1 + ω) * (u ⬝ᵥ u) / Real.log 2)) := by
  have hω : 0 < ω := hY.pos
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have huu_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  rcases eq_or_lt_of_le huu_nonneg with huu0 | huu_pos
  · have hu0 : ∀ i : d, u i = 0 := fun i ↦ by
      have hle : u i * u i ≤ u ⬝ᵥ u :=
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (u j)) (Finset.mem_univ i)
      exact mul_self_eq_zero.mp (le_antisymm (hle.trans huu0.symm.le) (mul_self_nonneg (u i)))
    have hfun : (fun ω' : Ω ↦ u ⬝ᵥ Y ω') = 0 := by
      ext ω'; simp [dotProduct, hu0]
    rw [hfun, eOrliczPsiNorm_zero zero_lt_two]
    exact zero_le
  · set s : ℝ := (1 + ω) * (u ⬝ᵥ u) / Real.log 2
    have hs_pos : 0 < s := div_pos (mul_pos (by linarith) huu_pos) hlog2
    set t : ℝ := Real.sqrt s
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hs_pos
    have htsq : t ^ 2 = s := Real.sq_sqrt hs_pos.le
    obtain ⟨hquad, htr, hnorm⟩ := rankOne_quadForm_and_norm u hs_pos
    set M : Matrix d d ℝ := Matrix.of fun i j ↦ u i * u j / s
    have hus_le : (u ⬝ᵥ u) / s ≤ 1 / ω := by
      rw [div_le_div_iff₀ hs_pos hω, one_mul]
      have h1 : Real.log 2 * (u ⬝ᵥ u) * ω ≤ (1 + ω) * (u ⬝ᵥ u) := by
        calc Real.log 2 * (u ⬝ᵥ u) * ω = (Real.log 2 * ω) * (u ⬝ᵥ u) := by ring
          _ ≤ (1 + ω) * (u ⬝ᵥ u) := mul_le_mul_of_nonneg_right (by nlinarith) huu_nonneg
      calc u ⬝ᵥ u * ω = Real.log 2 * (u ⬝ᵥ u) * ω / Real.log 2 := by
            field_simp [hlog2.ne']
        _ ≤ (1 + ω) * (u ⬝ᵥ u) / Real.log 2 := div_le_div_of_nonneg_right h1 hlog2.le
    have hM_frob : ‖CFC.sqrt (1 : Matrix d d ℝ) * M * CFC.sqrt 1‖ ≤ 1 / ω := by
      simpa only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, hnorm] using hus_le
    have hint_shift := hY.integrable_exp hM_frob
    have hexp_shift := hY.integral_exp_le hM_frob
    simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, hnorm, htr] at hint_shift hexp_shift
    have hexp_eq : ∀ ω' : Ω,
        Real.exp ((|u ⬝ᵥ Y ω'| / t) ^ (2 : ℝ)) =
          Real.exp (Y ω' ⬝ᵥ M *ᵥ Y ω' - (u ⬝ᵥ u) / s) * Real.exp ((u ⬝ᵥ u) / s) := fun ω' ↦ by
      rw [← Real.exp_add, sub_add_cancel, Real.rpow_two, div_pow, sq_abs, htsq, hquad (Y ω')]
    have hint_exp : Integrable (fun ω' ↦ Real.exp ((|u ⬝ᵥ Y ω'| / t) ^ (2 : ℝ))) P := by
      simp_rw [hexp_eq]; exact hint_shift.mul_const _
    have hint_psi : Integrable (fun ω' ↦ psiOrlicz 2 (|u ⬝ᵥ Y ω'| / t)) P := by
      simp_rw [psiOrlicz_def]; exact hint_exp.sub (integrable_const 1)
    have hexp_le_two : ∫ ω', Real.exp ((|u ⬝ᵥ Y ω'| / t) ^ (2 : ℝ)) ∂P ≤ 2 := by
      simp_rw [hexp_eq]
      rw [integral_mul_const]
      have hprod : Real.exp (ω ^ 2 * ((u ⬝ᵥ u) / s) ^ 2) * Real.exp ((u ⬝ᵥ u) / s) ≤ 2 := by
        rw [← Real.exp_add, ← Real.exp_log zero_lt_two]
        refine Real.exp_le_exp.mpr ?_
        have hωu : ω * ((u ⬝ᵥ u) / s) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left hus_le hω.le
          rwa [mul_one_div_cancel hω.ne'] at this
        have nonneg_us : 0 ≤ (u ⬝ᵥ u) / s := div_nonneg huu_nonneg hs_pos.le
        have hquad_le : ω ^ 2 * ((u ⬝ᵥ u) / s) ^ 2 + (u ⬝ᵥ u) / s ≤ (1 + ω) * ((u ⬝ᵥ u) / s) := by
          nlinarith [mul_nonneg hω.le nonneg_us]
        have hs_id : (1 + ω) * ((u ⬝ᵥ u) / s) = Real.log 2 := by
          dsimp only [s]
          field_simp [hlog2.ne', huu_pos.ne', (show (0 : ℝ) < 1 + ω by linarith).ne']
        linarith
      exact (mul_le_mul_of_nonneg_right hexp_shift (Real.exp_pos _).le).trans hprod
    have hmod_le_one : ∫⁻ ω', ENNReal.ofReal (psiOrlicz 2 (|u ⬝ᵥ Y ω'| / t)) ∂P ≤ 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_psi
        (ae_of_all _ fun ω' ↦ psiOrlicz_nonneg 2 (div_nonneg (abs_nonneg _) ht_pos.le))]
      have hint_eq : ∫ ω', psiOrlicz 2 (|u ⬝ᵥ Y ω'| / t) ∂P =
          (∫ ω', Real.exp ((|u ⬝ᵥ Y ω'| / t) ^ (2 : ℝ)) ∂P) - 1 := by
        simp_rw [psiOrlicz_def]
        rw [integral_sub hint_exp (integrable_const 1), integral_const, probReal_univ, one_smul]
      rw [← ENNReal.ofReal_one, hint_eq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    set tNN : ℝ≥0 := ⟨t, ht_pos.le⟩
    rw [eOrliczPsiNorm_def,
      show ENNReal.ofReal t = (tNN : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := tNN)]
    exact iInf₂_le_of_le tNN (NNReal.coe_pos.mpr ht_pos) (iInf_le _ hmod_le_one)

/-- If a random vector `Y : Ω → d → ℝ` on a probability space satisfies
`HasQuadFormExpMoment Y 1 ω P`, then every linear projection `ω' ↦ u ⬝ᵥ Y ω'` belongs to the
exponential Orlicz space `L^{ψ_2}(P)`. -/
theorem HasQuadFormExpMoment.memOrliczPsi_two_dotProduct {Y : Ω → d → ℝ} {ω : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : HasQuadFormExpMoment Y 1 ω P) (u : d → ℝ) :
    MemOrliczPsi 2 (fun ω' ↦ u ⬝ᵥ Y ω') P :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (eOrliczPsiNorm_two_dotProduct_le hY u)

/-- Explicit squared `ψ_2` Orlicz norm bound for linear projections under
`HasQuadFormExpMoment Y 1 ω P`:
`(psiOrliczNorm 2 (fun ω' ↦ u ⬝ᵥ Y ω') P) ^ 2 ≤ (1 + ω) * (u ⬝ᵥ u) / Real.log 2`. -/
theorem HasQuadFormExpMoment.psiOrliczNorm_two_dotProduct_sq_le {Y : Ω → d → ℝ} {ω : ℝ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hY : HasQuadFormExpMoment Y 1 ω P) (u : d → ℝ) :
    (psiOrliczNorm 2 (fun ω' ↦ u ⬝ᵥ Y ω') P) ^ 2 ≤ (1 + ω) * (u ⬝ᵥ u) / Real.log 2 := by
  have huu_nonneg : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
  have hrhs_nonneg : 0 ≤ (1 + ω) * (u ⬝ᵥ u) / Real.log 2 :=
    div_nonneg (mul_nonneg (by linarith [hY.pos]) huu_nonneg) (Real.log_pos one_lt_two).le
  have hle : psiOrliczNorm 2 (fun ω' ↦ u ⬝ᵥ Y ω') P ≤
      Real.sqrt ((1 + ω) * (u ⬝ᵥ u) / Real.log 2) :=
    ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg _) (eOrliczPsiNorm_two_dotProduct_le hY u)
  calc (psiOrliczNorm 2 (fun ω' ↦ u ⬝ᵥ Y ω') P) ^ 2
      ≤ (Real.sqrt ((1 + ω) * (u ⬝ᵥ u) / Real.log 2)) ^ 2 :=
        pow_le_pow_left₀ (psiOrliczNorm_nonneg 2 _ P) hle 2
    _ = (1 + ω) * (u ⬝ᵥ u) / Real.log 2 := Real.sq_sqrt hrhs_nonneg

end DirectionalPsiTwo

/-! ### 3. Explicit exponential moment bound for centered $\psi_2$ random variables -/

section OrliczExpMoment

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tail_sq_div_le {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P)
    (hσ : psiOrliczNorm 2 η P ≤ σ) (hσ_pos : 0 < σ) {u : ℝ} (hu : 0 < u) :
    P {ω | u ≤ (η ω / σ) ^ 2} ≤ ENNReal.ofReal (2 * Real.exp (-u)) := by
  set t : ℝ := σ * Real.sqrt u
  have ht_pos : 0 < t := mul_pos hσ_pos (Real.sqrt_pos.mpr hu)
  have hset : {ω | u ≤ (η ω / σ) ^ 2} = {ω | t ≤ |η ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq]
    rw [← Real.sqrt_le_sqrt_iff (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div,
      abs_of_pos hσ_pos, le_div_iff₀ hσ_pos, mul_comm]
  rw [hset, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases eq_or_lt_of_le (psiOrliczNorm_nonneg 2 η P) with hzero | hpos
  · rw [measureReal_abs_ge_eq_zero_of_psiOrliczNorm_eq_zero zero_lt_two hmeas hmem hzero.symm
      ht_pos]
    positivity
  · refine (measureReal_abs_ge_le_of_memOrliczPsi zero_lt_two hmeas hmem hpos ht_pos.le).trans ?_
    have hdiv : t / σ ≤ t / psiOrliczNorm 2 η P :=
      div_le_div_of_nonneg_left ht_pos.le hpos hσ
    have hpow : (t / σ) ^ (2 : ℝ) ≤ (t / psiOrliczNorm 2 η P) ^ (2 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg ht_pos.le hσ_pos.le) hdiv zero_le_two
    have hts : (t / σ) ^ (2 : ℝ) = u := by
      rw [Real.rpow_two, show t / σ = Real.sqrt u from mul_div_cancel_left₀ _ hσ_pos.ne',
        Real.sq_sqrt hu.le]
    rw [hts] at hpow
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hpow)) zero_le_two

private lemma lintegral_sq_div_pow_le {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P)
    (hσ : psiOrliczNorm 2 η P ≤ σ) (hσ_pos : 0 < σ) {k : ℕ} (hk : 1 ≤ k) :
    ∫⁻ ω, ENNReal.ofReal (((η ω / σ) ^ 2) ^ k) ∂P ≤ ENNReal.ofReal (2 * (k.factorial : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hZ_m : AEMeasurable (fun ω ↦ (η ω / σ) ^ 2) P :=
    (hmeas.aemeasurable.div_const σ).pow_const 2
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul P
    (ae_of_all _ fun ω ↦ sq_nonneg (η ω / σ)) hZ_m hk_pos
  simp_rw [Real.rpow_natCast] at hlayer
  rw [hlayer]
  have hbound : ∫⁻ u in Ioi (0 : ℝ),
      P {ω | u ≤ (η ω / σ) ^ 2} * ENNReal.ofReal (u ^ ((k : ℝ) - 1)) ≤
        ENNReal.ofReal (2 * Real.Gamma (k : ℝ)) := by
    refine (setLIntegral_mono' (g := fun u ↦
        ENNReal.ofReal (2 * Real.exp (-u)) * ENNReal.ofReal (u ^ ((k : ℝ) - 1)))
      measurableSet_Ioi fun u (hu : 0 < u) ↦
        mul_le_mul_of_nonneg_right (tail_sq_div_le hmeas hmem hσ hσ_pos hu) zero_le).trans_eq ?_
    simp_rw [← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * Real.exp _), mul_assoc]
    have hint_g : IntegrableOn (fun u ↦ 2 * (Real.exp (-u) * u ^ ((k : ℝ) - 1))) (Ioi 0) :=
      (Real.GammaIntegral_convergent hk_pos).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hint_g
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : 0 < u) ↦
        mul_nonneg zero_le_two (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))),
      integral_const_mul, ← Real.Gamma_eq_integral hk_pos]
  calc ENNReal.ofReal (k : ℝ) *
        ∫⁻ u in Ioi (0 : ℝ), P {ω | u ≤ (η ω / σ) ^ 2} * ENNReal.ofReal (u ^ ((k : ℝ) - 1))
      ≤ ENNReal.ofReal (k : ℝ) * ENNReal.ofReal (2 * Real.Gamma (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hbound zero_le
    _ = ENNReal.ofReal (2 * ((k : ℝ) * Real.Gamma (k : ℝ))) := by
        rw [← ENNReal.ofReal_mul hk_pos.le, mul_left_comm]
    _ = ENNReal.ofReal (2 * (k.factorial : ℝ)) := by
        rw [← Real.Gamma_add_one hk_pos.ne', Real.Gamma_nat_eq_factorial]

private lemma lintegral_sq_div_le {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P)
    (hσ : psiOrliczNorm 2 η P ≤ σ) (hσ_pos : 0 < σ) :
    ∫⁻ ω, ENNReal.ofReal ((η ω / σ) ^ 2) ∂P ≤ ENNReal.ofReal (1 + Real.log 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hZ_m : AEMeasurable (fun ω ↦ (η ω / σ) ^ 2) P :=
    (hmeas.aemeasurable.div_const σ).pow_const 2
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul P
    (ae_of_all _ fun ω ↦ sq_nonneg (η ω / σ)) hZ_m zero_lt_one
  simp only [Real.rpow_one, sub_self, Real.rpow_zero, ENNReal.ofReal_one, one_mul,
    mul_one] at hlayer
  rw [hlayer]
  have hunion : Ioi (0 : ℝ) = Ioc 0 (Real.log 2) ∪ Ioi (Real.log 2) :=
    (Ioc_union_Ioi_eq_Ioi hlog2.le).symm
  rw [hunion, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have h1 : ∫⁻ u in Ioc 0 (Real.log 2), P {ω | u ≤ (η ω / σ) ^ 2} ≤
      ENNReal.ofReal (Real.log 2) := by
    refine (setLIntegral_mono' measurableSet_Ioc fun u _ ↦
      (measure_mono (Set.subset_univ _)).trans_eq measure_univ).trans_eq ?_
    rw [setLIntegral_const, one_mul, Real.volume_Ioc, sub_zero]
  have h2 : ∫⁻ u in Ioi (Real.log 2), P {ω | u ≤ (η ω / σ) ^ 2} ≤ ENNReal.ofReal 1 := by
    refine (setLIntegral_mono' measurableSet_Ioi fun u (hu : Real.log 2 < u) ↦
      tail_sq_div_le hmeas hmem hσ hσ_pos (hlog2.trans hu)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_neg_Ioi _).const_mul 2)
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ _ ↦ by positivity),
      integral_const_mul, integral_exp_neg_Ioi, Real.exp_neg, Real.exp_log zero_lt_two]
    norm_num
  exact (add_le_add h1 h2).trans_eq (by
    rw [← ENNReal.ofReal_add hlog2.le zero_le_one, add_comm])

private lemma integral_mul_exp_neg_Ioi_nonneg {c : ℝ} (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x)) (Ioi c) ∧
      ∫ x in Ioi c, x * Real.exp (-x) = (c + 1) * Real.exp (-c) := by
  have hderiv : ∀ x ∈ Ici c,
      HasDerivAt (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) (x * Real.exp (-x)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -(t + 1)) (-1) x := ((hasDerivAt_id x).add_const 1).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    have hd := hd1.mul hd2
    have hval : (-1 : ℝ) * Real.exp (-x) + -(x + 1) * (Real.exp (-x) * (-1)) =
        x * Real.exp (-x) := by ring
    exact hval ▸ hd
  have hpos : ∀ x ∈ Ioi c, 0 ≤ x * Real.exp (-x) := fun x (hx : c < x) ↦
    mul_nonneg (hc.trans hx.le) (Real.exp_pos _).le
  have htend : Tendsto (fun t : ℝ ↦ -(t + 1) * Real.exp (-t)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have h3 := (h1.add h2).neg
    simp only [pow_one, add_zero, neg_zero] at h3
    exact h3.congr fun t ↦ by ring
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hderiv hpos htend, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]; ring

private lemma lintegral_sq_div_sq_le {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P)
    (hσ : psiOrliczNorm 2 η P ≤ σ) (hσ_pos : 0 < σ) :
    ∫⁻ ω, ENNReal.ofReal (((η ω / σ) ^ 2) ^ 2) ∂P ≤
      ENNReal.ofReal (Real.log 2 ^ 2 + 2 * Real.log 2 + 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hZ_m : AEMeasurable (fun ω ↦ (η ω / σ) ^ 2) P :=
    (hmeas.aemeasurable.div_const σ).pow_const 2
  have hlayer := lintegral_rpow_eq_lintegral_meas_le_mul P
    (ae_of_all _ fun ω ↦ sq_nonneg (η ω / σ)) hZ_m zero_lt_two
  have hrpow : ∀ u : ℝ, u ^ ((2 : ℝ) - 1) = u := fun u ↦ by norm_num
  simp_rw [Real.rpow_two, hrpow] at hlayer
  rw [hlayer]
  have hunion : Ioi (0 : ℝ) = Ioc 0 (Real.log 2) ∪ Ioi (Real.log 2) :=
    (Ioc_union_Ioi_eq_Ioi hlog2.le).symm
  rw [hunion, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same, mul_add]
  have h1 : ENNReal.ofReal 2 *
      ∫⁻ u in Ioc 0 (Real.log 2), P {ω | u ≤ (η ω / σ) ^ 2} * ENNReal.ofReal u ≤
        ENNReal.ofReal (Real.log 2 ^ 2) := by
    have hm : ∫⁻ u in Ioc 0 (Real.log 2), P {ω | u ≤ (η ω / σ) ^ 2} * ENNReal.ofReal u ≤
        ∫⁻ u in Ioc 0 (Real.log 2), ENNReal.ofReal u :=
      setLIntegral_mono' measurableSet_Ioc fun u _ ↦ by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          ((measure_mono (Set.subset_univ _)).trans_eq measure_univ) zero_le
    refine (mul_le_mul_of_nonneg_left hm zero_le).trans_eq ?_
    have hint_id : IntegrableOn (fun u : ℝ ↦ u) (Ioc 0 (Real.log 2)) :=
      continuous_id.integrableOn_Ioc
    rw [← ofReal_integral_eq_lintegral_ofReal hint_id
      ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hu.1.le),
      ← intervalIntegral.integral_of_le hlog2.le, integral_id, zero_pow two_ne_zero, sub_zero,
      ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero]
  obtain ⟨tail_int, hval_tail⟩ := integral_mul_exp_neg_Ioi_nonneg hlog2.le
  have h2 : ENNReal.ofReal 2 *
      ∫⁻ u in Ioi (Real.log 2), P {ω | u ≤ (η ω / σ) ^ 2} * ENNReal.ofReal u ≤
        ENNReal.ofReal (2 * Real.log 2 + 2) := by
    have hm : ∫⁻ u in Ioi (Real.log 2), P {ω | u ≤ (η ω / σ) ^ 2} * ENNReal.ofReal u ≤
        ∫⁻ u in Ioi (Real.log 2), ENNReal.ofReal (2 * (u * Real.exp (-u))) :=
      setLIntegral_mono' measurableSet_Ioi fun u (hu : Real.log 2 < u) ↦ by
        refine (mul_le_mul_of_nonneg_right (tail_sq_div_le hmeas hmem hσ hσ_pos (hlog2.trans hu))
          zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf
    refine (mul_le_mul_of_nonneg_left hm zero_le).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (tail_int.const_mul 2)
      ((ae_restrict_mem measurableSet_Ioi).mono fun u (hu : Real.log 2 < u) ↦
        mul_nonneg zero_le_two (mul_nonneg (hlog2.trans hu).le (Real.exp_pos _).le)),
      integral_const_mul, hval_tail, Real.exp_neg, Real.exp_log zero_lt_two,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1; ring
  exact (add_le_add h1 h2).trans_eq (by
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity), add_assoc])

private def expEvenCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 7 / 12
  | m + 2 =>
      1 / ((2 * (m + 2)).factorial : ℝ) +
        1 / (2 * ((2 * (m + 2) - 1).factorial : ℝ)) +
        1 / (2 * ((2 * (m + 2) + 1).factorial : ℝ))

private def expRemCoeff : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | m + 2 =>
      1 / ((2 * (m + 2)).factorial : ℝ) +
        1 / (2 * ((2 * (m + 2) - 1).factorial : ℝ))

private lemma expEvenCoeff_nonneg (k : ℕ) : 0 ≤ expEvenCoeff k := by
  rcases k with _ | _ | m
  · norm_num [expEvenCoeff]
  · norm_num [expEvenCoeff]
  · dsimp only [expEvenCoeff]; positivity

private lemma expRemCoeff_add_eq {N : ℕ} (hN : 1 ≤ N) :
    expRemCoeff N + 1 / (2 * ((2 * N + 1).factorial : ℝ)) = expEvenCoeff N := by
  rcases N with _ | _ | m
  · omega
  · norm_num [expRemCoeff, expEvenCoeff, Nat.factorial]
  · rfl

private lemma summable_expEvenCoeff_mul_pow (y : ℝ) :
    Summable (fun k : ℕ ↦ expEvenCoeff k * y ^ (2 * k)) := by
  have hy_even : ∀ k : ℕ, 0 ≤ y ^ (2 * k) := fun k ↦ by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg y) k
  have h_even : Summable (fun k : ℕ ↦ y ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
    have hsub := (NormedSpace.expSeries_div_summable |y|).comp_injective
      (mul_right_injective₀ (two_ne_zero : (2 : ℕ) ≠ 0))
    refine hsub.of_nonneg_of_le (fun k ↦ div_nonneg (hy_even k) (Nat.cast_nonneg _)) fun k ↦ ?_
    dsimp only [Function.comp_apply]
    rw [(even_two_mul k).pow_abs]
  have h_odd_prev : Summable (fun m : ℕ ↦
      y ^ (2 * (m + 2)) / (2 * ((2 * (m + 2) - 1).factorial : ℝ))) := by
    have hsub := ((NormedSpace.expSeries_div_summable |y|).comp_injective
      (fun a b (h : 2 * a + 3 = 2 * b + 3) ↦ by omega)).mul_left (|y| / 2)
    refine hsub.of_nonneg_of_le
      (fun m ↦ div_nonneg (hy_even (m + 2)) (by positivity)) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    have hidx : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
    have hexp : 2 * (m + 2) = (2 * m + 3) + 1 := by omega
    have hy : y ^ (2 * (m + 2)) = |y| ^ (2 * (m + 2)) :=
      ((even_two_mul (m + 2)).pow_abs y).symm
    rw [hidx, hy, hexp, pow_succ']
    exact le_of_eq (by ring)
  have h_odd_next : Summable (fun m : ℕ ↦
      y ^ (2 * (m + 2)) / (2 * ((2 * (m + 2) + 1).factorial : ℝ))) := by
    refine h_even.comp_injective (add_left_injective 2) |>.of_nonneg_of_le
      (fun m ↦ div_nonneg (hy_even (m + 2)) (by positivity)) fun m ↦ ?_
    dsimp only [Function.comp_apply]
    refine div_le_div_of_nonneg_left (hy_even (m + 2)) (by positivity) ?_
    have hle : (2 * (m + 2)).factorial ≤ 2 * (2 * (m + 2) + 1).factorial := by
      rw [Nat.factorial_succ]; nlinarith
    exact_mod_cast hle
  rw [← summable_nat_add_iff 2]
  refine ((h_even.comp_injective (add_left_injective 2)).add h_odd_prev |>.add h_odd_next).congr
    fun m ↦ ?_
  dsimp only [Function.comp_apply, expEvenCoeff]; ring

private lemma partial_exp_sub_le_even_sum (y : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    (∑ n ∈ Finset.range (2 * N + 1), y ^ n / (n.factorial : ℝ)) - y ≤
      (∑ k ∈ Finset.range N, expEvenCoeff k * y ^ (2 * k)) + expRemCoeff N * y ^ (2 * N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp [Finset.sum_range_succ, expEvenCoeff, expRemCoeff, Nat.factorial]
    ring_nf; rfl
  | succ N hN ih =>
    have hsum_step : ∑ n ∈ Finset.range (2 * (N + 1) + 1), y ^ n / (n.factorial : ℝ) =
        (∑ n ∈ Finset.range (2 * N + 1), y ^ n / (n.factorial : ℝ)) +
          y ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) +
          y ^ (2 * (N + 1)) / ((2 * (N + 1)).factorial : ℝ) := by
      have h1 : 2 * (N + 1) + 1 = (2 * N + 1 + 1) + 1 := by omega
      have h2 : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
      rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, h2]
    have hamgm : y ^ (2 * N + 1) ≤ (y ^ (2 * N) + y ^ (2 * (N + 1))) / 2 := by
      have hsq : 0 ≤ (y ^ N - y ^ (N + 1)) ^ 2 := sq_nonneg _
      have hp1 : (y ^ N) ^ 2 = y ^ (2 * N) := by rw [← pow_mul, mul_comm]
      have hp2 : (y ^ (N + 1)) ^ 2 = y ^ (2 * (N + 1)) := by rw [← pow_mul, mul_comm]
      have hp3 : y ^ N * y ^ (N + 1) = y ^ (2 * N + 1) := by rw [← pow_add]; congr 1; omega
      nlinarith
    have hfac_pos : (0 : ℝ) < ((2 * N + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hodd_bound : y ^ (2 * N + 1) / ((2 * N + 1).factorial : ℝ) ≤
        1 / (2 * ((2 * N + 1).factorial : ℝ)) * y ^ (2 * N) +
          1 / (2 * ((2 * N + 1).factorial : ℝ)) * y ^ (2 * (N + 1)) := by
      have := div_le_div_of_nonneg_right hamgm hfac_pos.le
      linarith [show (y ^ (2 * N) + y ^ (2 * (N + 1))) / 2 / ((2 * N + 1).factorial : ℝ) =
        1 / (2 * ((2 * N + 1).factorial : ℝ)) * y ^ (2 * N) +
          1 / (2 * ((2 * N + 1).factorial : ℝ)) * y ^ (2 * (N + 1)) by ring]
    have hrem_next : expRemCoeff (N + 1) =
        1 / ((2 * (N + 1)).factorial : ℝ) + 1 / (2 * ((2 * N + 1).factorial : ℝ)) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
      have hm1 : m + 1 + 1 = m + 2 := by omega
      have hm2 : 2 * (m + 2) - 1 = 2 * (m + 1) + 1 := by omega
      rw [hm1]; dsimp only [expRemCoeff]; rw [hm2]
    have hrhs_step : ∑ k ∈ Finset.range (N + 1), expEvenCoeff k * y ^ (2 * k) =
        (∑ k ∈ Finset.range N, expEvenCoeff k * y ^ (2 * k)) +
          (expRemCoeff N + 1 / (2 * ((2 * N + 1).factorial : ℝ))) * y ^ (2 * N) := by
      rw [Finset.sum_range_succ, expRemCoeff_add_eq hN]
    rw [hsum_step, hrhs_step, hrem_next, add_mul, add_mul]
    simp only [one_div_mul_eq_div] at hodd_bound ⊢
    linarith

private lemma exp_sub_le_tsum_even (y : ℝ) :
    Real.exp y - y ≤ ∑' k : ℕ, expEvenCoeff k * y ^ (2 * k) := by
  have hsum := summable_expEvenCoeff_mul_pow y
  have hbound : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.range (2 * N + 1), y ^ n / (n.factorial : ℝ)) - y ≤
        ∑' k : ℕ, expEvenCoeff k * y ^ (2 * k) := fun N hN ↦ by
    refine (partial_exp_sub_le_even_sum y hN).trans ?_
    have hle_coeff : expRemCoeff N * y ^ (2 * N) ≤ expEvenCoeff N * y ^ (2 * N) := by
      rw [← expRemCoeff_add_eq hN, add_mul]
      refine le_add_of_nonneg_right ?_
      have hy : 0 ≤ y ^ (2 * N) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg y) N
      positivity
    have hfin := hsum.sum_le_tsum (Finset.range (N + 1)) fun k _ ↦ by
      rw [pow_mul]; exact mul_nonneg (expEvenCoeff_nonneg k) (pow_nonneg (sq_nonneg y) k)
    rw [Finset.sum_range_succ] at hfin
    linarith
  have htend_idx : Tendsto (fun N : ℕ ↦ 2 * N + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have htend : Tendsto (fun N : ℕ ↦
      (∑ n ∈ Finset.range (2 * N + 1), y ^ n / (n.factorial : ℝ)) - y)
      atTop (𝓝 (Real.exp y - y)) := by
    have hexp : Real.exp y = NormedSpace.exp y := congr_fun Real.exp_eq_exp_ℝ y
    rw [hexp, NormedSpace.exp_eq_tsum_div]
    exact (((NormedSpace.expSeries_div_summable y).hasSum.tendsto_sum_nat.comp htend_idx).sub_const
      y)
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hbound⟩)

private lemma two_mul_add_two_mul_factorial_sq_le {k : ℕ} (hk : 3 ≤ k) :
    2 * (k + 2) * (k.factorial) ^ 2 ≤ (2 * k).factorial := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hmul := Nat.mul_le_mul_left ((2 * k + 2) * (2 * k + 1)) ih
    have hpoly : 2 * (k + 3) * (k + 1) ^ 2 ≤ (2 * k + 2) * (2 * k + 1) * (2 * (k + 2)) := by
      nlinarith
    calc 2 * (k + 1 + 2) * ((k + 1) * k.factorial) ^ 2
        = (2 * (k + 3) * (k + 1) ^ 2) * (k.factorial) ^ 2 := by ring
      _ ≤ ((2 * k + 2) * (2 * k + 1) * (2 * (k + 2))) * (k.factorial) ^ 2 :=
          Nat.mul_le_mul_right _ hpoly
      _ = (2 * k + 2) * (2 * k + 1) * (2 * (k + 2) * (k.factorial) ^ 2) := by ring
      _ ≤ (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := hmul
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

private lemma expEvenCoeff_mul_two_factorial_le (m : ℕ) :
    expEvenCoeff (m + 3) * (2 * ((m + 3).factorial : ℝ)) ≤ 1 / ((m + 3).factorial : ℝ) := by
  set k : ℕ := m + 3
  have hk3 : 3 ≤ k := by omega
  have hcoeff_eq : expEvenCoeff (m + 3) =
      (1 + (k : ℝ) + 1 / (2 * (2 * (k : ℝ) + 1))) / ((2 * k).factorial : ℝ) := by
    change expEvenCoeff ((m + 1) + 2) = _
    dsimp only [expEvenCoeff]
    have hfac1 : ((2 * k).factorial : ℝ) = (2 * (k : ℝ)) * ((2 * k - 1).factorial : ℝ) := by
      have hsub1 : (2 * k - 1) + 1 = 2 * k := by omega
      have hnat : (2 * k).factorial = (2 * k) * (2 * k - 1).factorial := by
        rw [← hsub1, Nat.factorial_succ, hsub1]
      exact_mod_cast hnat
    have hfac2 : ((2 * k + 1).factorial : ℝ) =
        (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hf0 : ((2 * k - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk_ne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    change 1 / ((2 * k).factorial : ℝ) + 1 / (2 * ((2 * k - 1).factorial : ℝ)) +
      1 / (2 * ((2 * k + 1).factorial : ℝ)) = _
    rw [hfac2, hfac1]
    field_simp [hf0, hk_ne, (show (k : ℝ) ≠ 0 by positivity)]
  have hnum_le : 1 + (k : ℝ) + 1 / (2 * (2 * (k : ℝ) + 1)) ≤ (k : ℝ) + 2 := by
    have : 1 / (2 * (2 * (k : ℝ) + 1)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith
  rw [hcoeff_eq]
  have h2k_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc (1 + (k : ℝ) + 1 / (2 * (2 * (k : ℝ) + 1))) / ((2 * k).factorial : ℝ) *
        (2 * (k.factorial : ℝ))
      ≤ ((k : ℝ) + 2) / ((2 * k).factorial : ℝ) * (2 * (k.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hnum_le h2k_pos.le) (by positivity)
    _ ≤ 1 / (k.factorial : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ h2k_pos hk_pos, one_mul]
        have hnat := two_mul_add_two_mul_factorial_sq_le hk3
        have hreal : (2 : ℝ) * ((k : ℝ) + 2) * (k.factorial : ℝ) ^ 2 ≤
            ((2 * k).factorial : ℝ) := by
          exact_mod_cast hnat
        linarith [show ((k : ℝ) + 2) * (2 * (k.factorial : ℝ)) * (k.factorial : ℝ) =
          2 * ((k : ℝ) + 2) * (k.factorial : ℝ) ^ 2 by ring]

private lemma lintegral_exp_sub_le_of_pos {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P)
    (hσ : psiOrliczNorm 2 η P ≤ σ) (hσ_pos : 0 < σ) (lam : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * η ω) - lam * η ω) ∂P ≤
      ENNReal.ofReal (Real.exp (lam ^ 2 * σ ^ 2)) := by
  have hpt : ∀ ω : Ω, ENNReal.ofReal (Real.exp (lam * η ω) - lam * η ω) ≤
      ∑' k : ℕ, ENNReal.ofReal (expEvenCoeff k * (lam * η ω) ^ (2 * k)) := fun ω ↦ by
    refine (ENNReal.ofReal_le_ofReal (exp_sub_le_tsum_even (lam * η ω))).trans_eq ?_
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ by
        rw [pow_mul]
        exact mul_nonneg (expEvenCoeff_nonneg k) (pow_nonneg (sq_nonneg _) k))
      (summable_expEvenCoeff_mul_pow (lam * η ω))
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun k ↦
    (((hmeas.aemeasurable.const_mul lam).pow_const (2 * k)).const_mul
      (expEvenCoeff k)).ennreal_ofReal]
  set r : ℝ := lam ^ 2 * σ ^ 2
  have hr : 0 ≤ r := by positivity
  have hterm : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (expEvenCoeff k * (lam * η ω) ^ (2 * k)) ∂P ≤
        ENNReal.ofReal (r ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rcases k with _ | k1
    · simp [expEvenCoeff]
    · have hsplit : ∀ ω : Ω,
          ENNReal.ofReal (expEvenCoeff (k1 + 1) * (lam * η ω) ^ (2 * (k1 + 1))) =
            ENNReal.ofReal (expEvenCoeff (k1 + 1) * r ^ (k1 + 1)) *
              ENNReal.ofReal (((η ω / σ) ^ 2) ^ (k1 + 1)) := fun ω ↦ by
        rw [← ENNReal.ofReal_mul (mul_nonneg (expEvenCoeff_nonneg _) (pow_nonneg hr _))]
        congr 1; rw [mul_assoc]; congr 1
        dsimp only [r]
        rw [← mul_pow, show lam ^ 2 * σ ^ 2 * (η ω / σ) ^ 2 = (lam * η ω) ^ 2 by
          field_simp [hσ_pos.ne'], ← pow_mul]
      simp_rw [hsplit]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rcases k1 with _ | k2
      · simp only [zero_add, pow_one]
        refine (mul_le_mul_of_nonneg_left (lintegral_sq_div_le hmeas hmem hσ hσ_pos)
          zero_le).trans ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (expEvenCoeff_nonneg 1) hr)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hc1 : expEvenCoeff 1 * (1 + Real.log 2) ≤ 1 := by
          dsimp only [expEvenCoeff]; linarith [Real.log_two_lt_d9]
        simp only [Nat.factorial_one, Nat.cast_one, div_one]
        nlinarith
      · rcases k2 with _ | m
        · refine (mul_le_mul_of_nonneg_left (lintegral_sq_div_sq_le hmeas hmem hσ hσ_pos)
            zero_le).trans ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (expEvenCoeff_nonneg 2) (pow_nonneg hr 2))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hc2 : expEvenCoeff 2 * (Real.log 2 ^ 2 + 2 * Real.log 2 + 2) ≤ 1 / 2 := by
            have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
            have hl1 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
            have he2 : expEvenCoeff 2 = 31 / 240 := by
              norm_num [expEvenCoeff, Nat.factorial]
            rw [he2]; nlinarith
          have hm2 := mul_le_mul_of_nonneg_left hc2 (sq_nonneg r)
          have hf2 : ((0 + 1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
          change expEvenCoeff 2 * r ^ 2 * (Real.log 2 ^ 2 + 2 * Real.log 2 + 2) ≤
            r ^ 2 / ((0 + 1 + 1 : ℕ).factorial : ℝ)
          rw [hf2]; linarith
        · refine (mul_le_mul_of_nonneg_left
            (lintegral_sq_div_pow_le hmeas hmem hσ hσ_pos (by omega)) zero_le).trans ?_
          rw [← ENNReal.ofReal_mul (mul_nonneg (expEvenCoeff_nonneg _) (pow_nonneg hr _))]
          refine ENNReal.ofReal_le_ofReal ?_
          have hcm := mul_le_mul_of_nonneg_left (expEvenCoeff_mul_two_factorial_le m)
            (pow_nonneg hr (m + 3))
          linarith [show r ^ (m + 3) * (expEvenCoeff (m + 3) * (2 * ((m + 3).factorial : ℝ))) =
            expEvenCoeff (m + 3) * r ^ (m + 3) * (2 * ((m + 3).factorial : ℝ)) by ring,
            show r ^ (m + 3) * (1 / ((m + 3).factorial : ℝ)) =
            r ^ (m + 3) / ((m + 3).factorial : ℝ) by ring]
  refine (tsum_le_tsum hterm).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
    (NormedSpace.expSeries_div_summable r),
    ← congr_fun NormedSpace.exp_eq_tsum_div r, ← Real.exp_eq_exp_ℝ]

/-- For any a.e.-strongly-measurable random variable `η` on a probability space `P` with
`MemOrliczPsi 2 η P` and `psiOrliczNorm 2 η P ≤ σ`, the exponential `ω ↦ exp (lam * η ω)` is
`P`-integrable for every `lam : ℝ`. -/
theorem integrable_exp_mul_of_psiOrliczNorm_two_le {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P)
    (hσ : psiOrliczNorm 2 η P ≤ σ) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * η ω)) P := by
  have hσ_nonneg : 0 ≤ σ := (psiOrliczNorm_nonneg 2 η P).trans hσ
  rcases eq_or_lt_of_le hσ_nonneg with hσ0 | hσ_pos
  · have hzero : eOrliczPsiNorm 2 η P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm (hσ.trans hσ0.symm.le) (psiOrliczNorm_nonneg 2 η P)) |>.resolve_right hmem
    have hae : η =ᵐ[P] 0 := (eOrliczPsiNorm_eq_zero_iff zero_lt_two hmeas).mp hzero
    refine (integrable_const (1 : ℝ)).congr ?_
    filter_upwards [hae] with ω hω
    simp [hω]
  · have hdiff_m : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * η ω) - lam * η ω) P :=
      (Real.continuous_exp.comp_aestronglyMeasurable (hmeas.const_mul lam)).sub
        (hmeas.const_mul lam)
    have hdiff_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (lam * η ω) - lam * η ω :=
      Filter.Eventually.of_forall fun ω ↦ by linarith [Real.add_one_le_exp (lam * η ω)]
    have hdiff_int : Integrable (fun ω ↦ Real.exp (lam * η ω) - lam * η ω) P := by
      refine ⟨hdiff_m, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal hdiff_nn]
      exact (lintegral_exp_sub_le_of_pos hmeas hmem hσ hσ_pos lam).trans_lt ENNReal.ofReal_lt_top
    have hlin_int : Integrable (fun ω ↦ lam * η ω) P :=
      (hmem.integrable zero_lt_two hmeas).const_mul lam
    exact (hdiff_int.add hlin_int).congr
      (Filter.Eventually.of_forall fun ω ↦ sub_add_cancel _ _)

/-- Every a.e.-strongly-measurable random variable in `L^{ψ_2}(P)` on a probability space has
finite exponential moments of all real orders `lam : ℝ`. -/
theorem MemOrliczPsi.integrable_exp_mul {η : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmeas : AEStronglyMeasurable η P) (hmem : MemOrliczPsi 2 η P) (lam : ℝ) :
    Integrable (fun ω ↦ Real.exp (lam * η ω)) P :=
  integrable_exp_mul_of_psiOrliczNorm_two_le hmeas hmem le_rfl lam

/-- Explicit sub-Gaussian moment-generating-function bound for centered `ψ_2` random variables: if
`η` is centered (`∫ ω, η ω ∂P = 0`) and satisfies `MemOrliczPsi 2 η P` with
`psiOrliczNorm 2 η P ≤ σ`, then `∫ ω, exp (lam * η ω) ∂P ≤ exp (lam ^ 2 * σ ^ 2)` for all
`lam : ℝ`. -/
theorem integral_exp_mul_le_of_psiOrliczNorm_two_le {η : Ω → ℝ} {σ : ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hmeas : AEStronglyMeasurable η P) (hmean : ∫ ω, η ω ∂P = 0)
    (hmem : MemOrliczPsi 2 η P) (hσ : psiOrliczNorm 2 η P ≤ σ) (lam : ℝ) :
    ∫ ω, Real.exp (lam * η ω) ∂P ≤ Real.exp (lam ^ 2 * σ ^ 2) := by
  have hσ_nonneg : 0 ≤ σ := (psiOrliczNorm_nonneg 2 η P).trans hσ
  rcases eq_or_lt_of_le hσ_nonneg with hσ0 | hσ_pos
  · have hzero : eOrliczPsiNorm 2 η P = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp
        (le_antisymm (hσ.trans hσ0.symm.le) (psiOrliczNorm_nonneg 2 η P)) |>.resolve_right hmem
    have hae : (fun ω ↦ Real.exp (lam * η ω)) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
      filter_upwards [(eOrliczPsiNorm_eq_zero_iff zero_lt_two hmeas).mp hzero] with ω hω
      simp [hω]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul, ← hσ0]
    simp
  · have hexp_int := integrable_exp_mul_of_psiOrliczNorm_two_le hmeas hmem hσ lam
    have hlin_int : Integrable (fun ω ↦ lam * η ω) P :=
      (hmem.integrable zero_lt_two hmeas).const_mul lam
    have hdiff_m : AEStronglyMeasurable (fun ω ↦ Real.exp (lam * η ω) - lam * η ω) P :=
      (hexp_int.sub hlin_int).aestronglyMeasurable
    have hdiff_nn : ∀ᵐ ω ∂P, 0 ≤ Real.exp (lam * η ω) - lam * η ω :=
      Filter.Eventually.of_forall fun ω ↦ by linarith [Real.add_one_le_exp (lam * η ω)]
    have hdiff_eq : ∫ ω, Real.exp (lam * η ω) ∂P =
        ∫ ω, (Real.exp (lam * η ω) - lam * η ω) ∂P := by
      rw [integral_sub hexp_int hlin_int, integral_const_mul, hmean, mul_zero, sub_zero]
    rw [hdiff_eq, integral_eq_lintegral_of_nonneg_ae hdiff_nn hdiff_m]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (lintegral_exp_sub_le_of_pos hmeas hmem hσ hσ_pos lam)

end OrliczExpMoment

/-! ### 4. Intended-domain non-vacuity witness -/

section NonVacuity

/-- Intended-domain non-vacuity witness: the two-dimensional independent Rademacher vector
`(z.1, z.2)` under `rademacherMeasure.prod rademacherMeasure` satisfies
`HasQuadFormExpMoment · 1 1 (rademacherMeasure.prod rademacherMeasure)`. -/
theorem hasQuadFormExpMoment_two_rademacher :
    HasQuadFormExpMoment
      (fun z : ℝ × ℝ ↦ (fun i : Fin 2 ↦ if i = 0 then z.1 else z.2))
      (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 (rademacherMeasure.prod rademacherMeasure) := by
  set P : Measure (ℝ × ℝ) := rademacherMeasure.prod rademacherMeasure
  set Y : ℝ × ℝ → Fin 2 → ℝ := fun z i ↦ if i = 0 then z.1 else z.2
  refine ⟨zero_lt_one, fun M _ ↦ ?_⟩
  have hcont : Continuous (fun z : ℝ × ℝ ↦ Real.exp (Y z ⬝ᵥ M *ᵥ Y z - (M * 1).trace)) := by
    refine Real.continuous_exp.comp (Continuous.sub ?_ continuous_const)
    simp only [Y, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero]
    fun_prop
  have hint : Integrable (fun z : ℝ × ℝ ↦ Real.exp (Y z ⬝ᵥ M *ᵥ Y z - (M * 1).trace)) P := by
    have hmeas : AEStronglyMeasurable
        (fun z : ℝ × ℝ ↦ Real.exp (Y z ⬝ᵥ M *ᵥ Y z - (M * 1).trace)) P :=
      hcont.aestronglyMeasurable
    have hsupp : ∀ᵐ z ∂P, |z.1| = 1 ∧ |z.2| = 1 := by
      have h1 : ∀ᵐ x ∂rademacherMeasure, |x| = 1 := by
        filter_upwards [ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
          (Measure.map_id (μ := rademacherMeasure))] with x hx
        rcases hx with rfl | rfl <;> norm_num
      exact (Measure.ae_prod_iff_ae_ae
        (measurableSet_eq_fun (measurable_fst.norm) measurable_const |>.inter
          (measurableSet_eq_fun (measurable_snd.norm) measurable_const))).mpr
        (h1.mono fun x hx ↦ h1.mono fun y hy ↦ ⟨hx, hy⟩)
    set a : ℝ := M 0 1 + M 1 0
    refine MemLp.integrable le_rfl (MemLp.of_bound hmeas (Real.exp |a|) ?_)
    filter_upwards [hsupp] with z ⟨hz1, hz2⟩
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hsq1 : z.1 ^ 2 = 1 := by rw [← sq_abs, hz1, one_pow]
    have hsq2 : z.2 ^ 2 = 1 := by rw [← sq_abs, hz2, one_pow]
    have hval : Y z ⬝ᵥ M *ᵥ Y z - (M * 1).trace = a * (z.1 * z.2) := by
      simp only [Y, a, Matrix.mulVec, dotProduct, Matrix.mul_one, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination M 0 0 * hsq1 + M 1 1 * hsq2
    rw [hval]
    refine (le_abs_self _).trans_eq ?_
    rw [abs_mul, abs_mul, hz1, hz2, mul_one, mul_one]
  refine ⟨hint, ?_⟩
  set a : ℝ := M 0 1 + M 1 0
  have hint_val : ∫ z, Real.exp (Y z ⬝ᵥ M *ᵥ Y z - (M * 1).trace) ∂P = Real.cosh a := by
    rw [MeasureTheory.integral_prod _ hint, Real.cosh_eq]
    simp_rw [integral_rademacherMeasure]
    have hcorn : ∀ s₁ s₂ : ℝ, s₁ ^ 2 = 1 → s₂ ^ 2 = 1 →
        Y (s₁, s₂) ⬝ᵥ M *ᵥ Y (s₁, s₂) - (M * 1).trace = a * (s₁ * s₂) := fun s₁ s₂ hs1 hs2 ↦ by
      simp only [Y, a, Matrix.mulVec, dotProduct, Matrix.mul_one, Matrix.trace, Matrix.diag_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
      linear_combination M 0 0 * hs1 + M 1 1 * hs2
    rw [hcorn (-1) (-1) (by norm_num) (by norm_num),
      hcorn (-1) 1 (by norm_num) (by norm_num),
      hcorn 1 (-1) (by norm_num) (by norm_num),
      hcorn 1 1 (by norm_num) (by norm_num)]
    simp only [smul_eq_mul]; ring_nf
  have hpos_int : 0 < ∫ z, Real.exp (Y z ⬝ᵥ M *ᵥ Y z - (M * 1).trace) ∂P := by
    rw [hint_val]; positivity
  rw [Real.log_le_iff_le_exp hpos_int, hint_val]
  refine (Real.cosh_le_exp_half_sq a).trans ?_
  simp only [CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one, one_pow]
  refine Real.exp_le_exp.mpr ?_
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity)]
  simp only [Fin.sum_univ_two, Fin.isValue, Real.rpow_two, Real.norm_eq_abs, sq_abs, a]
  nlinarith [sq_nonneg (M 0 1 - M 1 0), sq_nonneg (M 0 0), sq_nonneg (M 1 1)]

end NonVacuity

end Papers.arxiv_2402_10032
