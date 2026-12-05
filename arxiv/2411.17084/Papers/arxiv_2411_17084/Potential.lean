module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, Jeffrey S. Rosenthal, "Upper
   and lower bounds on the subgeometric convergence of adaptive Markov chain Monte Carlo",
   arXiv:2411.17084, https://arxiv.org/abs/2411.17084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive Random-Walk Metropolis: Subexponential Potentials and Smooth Power Witness

This module formalizes the potential regularity assumptions (Section 6, Assumption 11) and
normalized target measure `π(dx) = Z⁻¹ exp(-U(x)) dx` from Austin Brown and Jeffrey S.
Rosenthal, *Upper and lower bounds on the subgeometric convergence of adaptive Markov chain
Monte Carlo* (`arXiv:2411.17084`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_17084.potentialHessianMatrix`,
  `Papers.arxiv_2411_17084.potentialHessianFrobNorm`,
  `Papers.arxiv_2411_17084.IsSubexponentialPotential`: Hessian Frobenius regularity,
  radial gradient-cone alignment, and subexponential tail bounds for `U` with `m ∈ (0, 1)`.
* `Papers.arxiv_2411_17084.rwmTargetZ`, `Papers.arxiv_2411_17084.rwmTargetMeasure`: normalizing
  constant, probability measure verification, exponential moments, and compact sublevel balls.
* `Papers.arxiv_2411_17084.smoothPowerPotential`,
  `Papers.arxiv_2411_17084.isSubexponentialPotential_smoothPowerPotential`: canonical smooth
  subexponential power potential `(1 + ‖x‖²)^(m/2) - 1`.

## Source correspondence

* `subgeometric_adaptive_mcmc.tex`, Section 6 (lines 1072–1150).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Gradient InnerProductSpace

namespace Papers.arxiv_2411_17084

/-! ### 1. Potential Gradient, Hessian, Subexponential Regularity, and Smooth Power Witness -/

section PotentialRegularity

variable {d : ℕ}

/-- Coordinate Hessian matrix `(∇² U(x))_{i j} = ∂²U / ∂xᵢ∂xⱼ(x)` of a potential
`U : EuclideanSpace ℝ (Fin d) → ℝ` with respect to the standard orthonormal basis. -/
def potentialHessianMatrix (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    fderiv ℝ (fun y ↦ fderiv ℝ U y (EuclideanSpace.single j 1)) x (EuclideanSpace.single i 1)

/-- Definitional expansion of `potentialHessianMatrix`. -/
theorem potentialHessianMatrix_def (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    potentialHessianMatrix U x = Matrix.of fun i j ↦
      fderiv ℝ (fun y ↦ fderiv ℝ U y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := rfl

/-- Entrywise evaluation of `potentialHessianMatrix`. -/
@[simp, grind =]
theorem potentialHessianMatrix_apply (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    potentialHessianMatrix U x i j =
      fderiv ℝ (fun y ↦ fderiv ℝ U y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) := rfl

/-- Frobenius norm `‖∇² U(x)‖_F = √(∑ i, ∑ j, (∇² U(x))_{i j}²)` of the Hessian matrix. -/
def potentialHessianFrobNorm (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (potentialHessianMatrix U x i j) ^ 2)

/-- Definitional expansion of `potentialHessianFrobNorm`. -/
theorem potentialHessianFrobNorm_def (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    potentialHessianFrobNorm U x =
      Real.sqrt (∑ i : Fin d, ∑ j : Fin d, (potentialHessianMatrix U x i j) ^ 2) := rfl

/-- Nonnegativity of `potentialHessianFrobNorm`. -/
@[simp]
theorem potentialHessianFrobNorm_nonneg (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ potentialHessianFrobNorm U x :=
  Real.sqrt_nonneg _

/-- `potentialHessianFrobNorm` coincides with the Frobenius matrix norm
`‖potentialHessianMatrix U x‖`. -/
theorem potentialHessianFrobNorm_eq_norm (U : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    open scoped Matrix.Norms.Frobenius in
    potentialHessianFrobNorm U x = ‖potentialHessianMatrix U x‖ := by
  classical
  open scoped Matrix.Norms.Frobenius in
  rw [potentialHessianFrobNorm_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.norm_eq_abs, Real.rpow_two, sq_abs]

private lemma line_potential_deriv {U : EuclideanSpace ℝ (Fin d) → ℝ} (hU : ContDiff ℝ 2 U)
    (x h : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ U (x + s • h)) (⟪∇ U (x + t • h), h⟫_ℝ) t := by
  have hU1 : ContDiff ℝ 1 U := hU.of_le (by simp)
  have hdiff : DifferentiableAt ℝ U (x + t • h) :=
    (hU1.differentiable (by simp)).differentiableAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const h).const_add x
  rw [inner_gradient_left]
  exact hdiff.hasFDerivAt.comp_hasDerivAt t hline

private lemma hessian_bilin_eq_sum {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ (fderiv ℝ U) z)
    (h : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ U y h) z h =
      ∑ i : Fin d, ∑ j : Fin d, h i * h j * potentialHessianMatrix U z i j := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fderiv ℝ (fderiv ℝ U) z
  have hb' : h = ∑ i : Fin d, h i • EuclideanSpace.single i (1 : ℝ) := by
    have hb := (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr h
    simpa [EuclideanSpace.basisFun_apply] using hb.symm
  rw [TauCeti.fderiv_clm_apply_const_apply hz h h]
  change T h h = _
  calc
    T h h = T (∑ i : Fin d, h i • EuclideanSpace.single i (1 : ℝ)) h := by nth_rw 1 [hb']
    _ = ∑ i : Fin d, h i * T (EuclideanSpace.single i (1 : ℝ)) h := by
      simp only [map_sum, FunLike.coe_sum, Finset.sum_apply, map_smul, smul_apply, smul_eq_mul]
    _ = ∑ i : Fin d, ∑ j : Fin d, h i * h j * potentialHessianMatrix U z i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        h i * T (EuclideanSpace.single i (1 : ℝ)) h
          = h i * T (EuclideanSpace.single i (1 : ℝ))
              (∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ)) := by nth_rw 1 [← hb']
        _ = ∑ j : Fin d, h i * h j * potentialHessianMatrix U z i j := by
          simp only [map_sum, map_smul, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_assoc, potentialHessianMatrix_apply,
            TauCeti.fderiv_clm_apply_const_apply hz]

private lemma abs_hessian_bilin_le {U : EuclideanSpace ℝ (Fin d) → ℝ}
    {z : EuclideanSpace ℝ (Fin d)} (hz : DifferentiableAt ℝ (fderiv ℝ U) z)
    (h : EuclideanSpace ℝ (Fin d)) :
    |fderiv ℝ (fun y ↦ fderiv ℝ U y h) z h| ≤ potentialHessianFrobNorm U z * ‖h‖ ^ 2 := by
  rw [hessian_bilin_eq_sum hz h]
  let S : ℝ := ∑ i : Fin d, ∑ j : Fin d, (potentialHessianMatrix U z i j) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset (Fin d × Fin d)))
    (f := fun p ↦ h p.1 * h p.2) (g := fun p ↦ potentialHessianMatrix U z p.1 p.2)
  have hnorm_sq : ∑ i : Fin d, ∑ j : Fin d, (h i * h j) ^ 2 = (‖h‖ ^ 2) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, sq]
  have hsum1 : (∑ i : Fin d, ∑ j : Fin d, h i * h j * potentialHessianMatrix U z i j) ^ 2 ≤
      S * (‖h‖ ^ 2) ^ 2 := by
    have hcs' : (∑ i : Fin d, ∑ j : Fin d, h i * h j * potentialHessianMatrix U z i j) ^ 2 ≤
        (∑ i : Fin d, ∑ j : Fin d, (h i * h j) ^ 2) * S := by
      simpa [S, Fintype.sum_prod_type] using hcs
    rwa [hnorm_sq, mul_comm ((‖h‖ ^ 2) ^ 2)] at hcs'
  calc
    |∑ i : Fin d, ∑ j : Fin d, h i * h j * potentialHessianMatrix U z i j|
      ≤ Real.sqrt (S * (‖h‖ ^ 2) ^ 2) := Real.abs_le_sqrt hsum1
    _ = Real.sqrt S * Real.sqrt ((‖h‖ ^ 2) ^ 2) := Real.sqrt_mul hS_nn _
    _ = potentialHessianFrobNorm U z * ‖h‖ ^ 2 := by
      rw [Real.sqrt_sq (sq_nonneg _), potentialHessianFrobNorm_def]

/-- Second-order Taylor remainder bound for a `C²` potential `U` along a segment `[0, 1]`,
controlled by the Hessian Frobenius norm. -/
theorem taylor_potential_sub_linear_le {U : EuclideanSpace ℝ (Fin d) → ℝ}
    (hU : ContDiff ℝ 2 U) {x h : EuclideanSpace ℝ (Fin d)} {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, potentialHessianFrobNorm U (x + t • h) ≤ B) :
    |U (x + h) - U x - ⟪∇ U x, h⟫_ℝ| ≤ (1 / 2) * B * ‖h‖ ^ 2 := by
  let f : ℝ → ℝ := fun s ↦ U (x + s • h)
  have hcont_line : ContDiff ℝ 2 (fun s : ℝ ↦ x + s • h) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have hf2 : ContDiff ℝ 2 f := hU.comp hcont_line
  obtain ⟨t, ht, hlag⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := 1)
    (x₀ := 0) (n := 1) zero_ne_one hf2.contDiffOn
  have hderiv_f : ∀ s : ℝ, deriv f s = fderiv ℝ U (x + s • h) h := fun s ↦ by
    have hd := line_potential_deriv hU x h s
    simpa [f, inner_gradient_left] using hd.deriv
  have hlin : taylorWithinEval f 1 (uIcc 0 1) 0 1 = U x + ⟪∇ U x, h⟫_ℝ := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one,
      iteratedDerivWithin_zero, Nat.factorial_one, pow_one, smul_eq_mul]
    have hu : UniqueDiffWithinAt ℝ (uIcc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc
    have hd0 : HasDerivWithinAt f (deriv f 0) (uIcc 0 1) 0 :=
      ((hf2.differentiable (by simp)).differentiableAt.hasDerivAt).hasDerivWithinAt
    rw [iteratedDerivWithin_one, hd0.derivWithin hu, hderiv_f 0]
    simp [f]
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ U) (x + t • h) :=
    ((contDiff_succ_iff_fderiv (n := 1)).mp hU).2.2.differentiable (by simp) |>.differentiableAt
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const h).const_add x
  have hd2 : HasDerivAt (deriv f) (fderiv ℝ (fun y ↦ fderiv ℝ U y h) (x + t • h) h) t := by
    have hcomp := (hfderiv_diff.hasFDerivAt.comp_hasDerivAt t hline).clm_apply
      (hasDerivAt_const t h)
    have hcomp' : HasDerivAt (fun s ↦ fderiv ℝ U (x + s • h) h)
        (fderiv ℝ (fderiv ℝ U) (x + t • h) h h) t := by
      simpa only [Function.comp_apply, map_zero, add_zero] using hcomp
    have hderiv_eq : (fun s ↦ fderiv ℝ U (x + s • h) h) = deriv f :=
      funext fun s ↦ (hderiv_f s).symm
    rw [hderiv_eq] at hcomp'
    refine hcomp'.congr_deriv ?_
    exact (TauCeti.fderiv_clm_apply_const_apply hfderiv_diff h h).symm
  rw [hlin, show f 1 = U (x + h) by simp [f], iteratedDeriv_succ, iteratedDeriv_one,
    hd2.deriv] at hlag
  have hsub_eq : U (x + h) - U x - ⟪∇ U x, h⟫_ℝ = U (x + h) - (U x + ⟪∇ U x, h⟫_ℝ) := by ring
  rw [hsub_eq, hlag]
  have ht_icc : t ∈ Set.Icc (0 : ℝ) 1 := by
    rw [uIoo_of_le zero_le_one] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hnorm := abs_hessian_bilin_le hfderiv_diff h
  have hB' : potentialHessianFrobNorm U (x + t • h) ≤ B := hB t ht_icc
  rw [show (1 - (0 : ℝ)) ^ (1 + 1) = 1 by norm_num, mul_one,
    show (Nat.factorial (1 + 1) : ℝ) = 2 by norm_num [Nat.factorial], abs_div,
    abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc
    |fderiv ℝ (fun y ↦ fderiv ℝ U y h) (x + t • h) h| / 2
      ≤ (potentialHessianFrobNorm U (x + t • h) * ‖h‖ ^ 2) / 2 := by gcongr
    _ ≤ (B * ‖h‖ ^ 2) / 2 := by gcongr
    _ = (1 / 2) * B * ‖h‖ ^ 2 := by ring

/-- Regularity, growth, radial cone, and Hessian Frobenius tail bounds on a subexponential
potential `U : EuclideanSpace ℝ (Fin d) → ℝ` with exponent `m ∈ (0, 1)`. -/
structure IsSubexponentialPotential {d : ℕ} (U : EuclideanSpace ℝ (Fin d) → ℝ) (m : ℝ) :
    Prop where
  m_mem : m ∈ Set.Ioo (0 : ℝ) 1
  contDiff : ContDiff ℝ 2 U
  exists_min_zero : ∃ x_star : EuclideanSpace ℝ (Fin d), U x_star = 0 ∧ ∀ x, 0 ≤ U x
  exists_bounds : ∃ d₁ D₁ d₂ D₂ d₃ D₃ r R : ℝ,
    0 < d₁ ∧ 0 < D₁ ∧ 0 < d₂ ∧ 0 < D₂ ∧ 0 < d₃ ∧ 0 < D₃ ∧ 0 < r ∧ 0 < R ∧
    ∀ x : EuclideanSpace ℝ (Fin d), R ≤ ‖x‖ →
      (d₁ * ‖x‖ ^ m ≤ U x ∧ U x ≤ D₁ * ‖x‖ ^ m) ∧
      (d₂ * ‖x‖ ^ (m - 1) ≤ ‖∇ U x‖ ∧ ‖∇ U x‖ ≤ D₂ * ‖x‖ ^ (m - 1) ∧
        r ≤ ⟪‖∇ U x‖⁻¹ • ∇ U x, ‖x‖⁻¹ • x⟫_ℝ) ∧
      (d₃ * ‖x‖ ^ (m - 2) ≤ potentialHessianFrobNorm U x ∧
        potentialHessianFrobNorm U x ≤ D₃ * ‖x‖ ^ (m - 2))

/-- A subexponential potential `U` has globally bounded gradient and is therefore globally
Lipschitz. -/
theorem IsSubexponentialPotential.lipschitzWith {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ}
    (hU : IsSubexponentialPotential U m) : ∃ L : ℝ≥0, LipschitzWith L U := by
  obtain ⟨_, _, _, D₂, _, _, _, R, _, _, _, hD₂, _, _, _, hR, hb⟩ := hU.exists_bounds
  have hU1 : ContDiff ℝ 1 U := hU.contDiff.of_le (by simp)
  have hdiff : Differentiable ℝ U := hU1.differentiable (by simp)
  have hcont_fderiv : Continuous (fderiv ℝ U) := hU1.continuous_fderiv (by simp)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).bddAbove_image
    hcont_fderiv.norm.continuousOn
  let B : ℝ := max (max M₀ 0) (D₂ * R ^ (m - 1))
  have hB_nn : 0 ≤ B := le_trans (le_max_right M₀ 0) (le_max_left _ _)
  refine ⟨⟨B, hB_nn⟩, lipschitzWith_of_nnNorm_fderiv_le hdiff fun x ↦ ?_⟩
  change ‖fderiv ℝ U x‖ ≤ B
  by_cases hx : ‖x‖ ≤ R
  · have hmem : ‖fderiv ℝ U x‖ ∈ (fun y ↦ ‖fderiv ℝ U y‖) '' Metric.closedBall 0 R :=
      ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hx, rfl⟩
    exact (hM₀ hmem).trans ((le_max_left M₀ 0).trans (le_max_left _ _))
  · push Not at hx
    have hgrad := (hb x hx.le).2.1.2.1
    rw [← TauCeti.norm_gradient_eq_norm_fderiv]
    have hm1 : m - 1 ≤ 0 := (sub_neg.mpr hU.m_mem.2).le
    have hrpow : ‖x‖ ^ (m - 1) ≤ R ^ (m - 1) :=
      Real.rpow_le_rpow_of_nonpos hR hx.le hm1
    exact hgrad.trans ((mul_le_mul_of_nonneg_left hrpow hD₂.le).trans (le_max_right _ _))

private lemma integrable_exp_neg_mul_rpow_norm {d : ℕ} {c m : ℝ} (hc : 0 < c) (hm : 0 < m) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖x‖ ^ m)) volume := by
  by_cases hd : d = 0
  · subst hd
    have hmeas : Measurable (fun x : EuclideanSpace ℝ (Fin 0) ↦ Real.exp (-c * ‖x‖ ^ m)) := by
      fun_prop
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hle : ∀ x : EuclideanSpace ℝ (Fin 0), ENNReal.ofReal ‖Real.exp (-c * ‖x‖ ^ m)‖ ≤ 1 :=
      fun x ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, ENNReal.ofReal_le_one]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
          (Real.rpow_nonneg (norm_nonneg _) _))
    refine (lintegral_mono hle).trans_lt ?_
    simp [volume_euclideanSpace_eq_dirac]
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let c' : ℝ := c / (d : ℝ)
    have hc' : 0 < c' := div_pos hc hd_pos
    have h1d_oi : IntegrableOn (fun t : ℝ ↦ Real.exp (-c' * t ^ m)) (Set.Ioi 0) volume := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := m) (s := 0) (b := c')
        (by norm_num) hm hc'
    have h1d : Integrable (fun t : ℝ ↦ Real.exp (-c' * |t| ^ m)) volume := by
      rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union,
        integrableOn_Ici_iff_integrableOn_Ioi]
      refine ⟨?_, ?_⟩
      · rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
            (Homeomorph.neg ℝ).measurableEmbedding]
        simp only [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero]
        exact h1d_oi.congr_fun (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
      · exact h1d_oi.congr_fun (fun t ht ↦ by simp [abs_of_pos ht]) measurableSet_Ioi
    have hpi : Integrable (fun v : Fin d → ℝ ↦ ∏ i : Fin d, Real.exp (-c' * |v i| ^ m)) volume :=
      Integrable.fintype_prod (f := fun (_ : Fin d) (t : ℝ) ↦ Real.exp (-c' * |t| ^ m))
        (fun _ ↦ h1d)
    have heuc : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
        ∏ i : Fin d, Real.exp (-c' * |x i| ^ m)) volume := by
      have hmp := PiLp.volume_preserving_toLp (Fin d)
      rw [← hmp.integrable_comp_emb (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding]
      simpa [Function.comp_def] using hpi
    refine heuc.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le),
      ← Real.exp_sum, Real.exp_le_exp]
    have hsum_le : ∑ i : Fin d, |x i| ^ m ≤ (d : ℝ) * ‖x‖ ^ m := by
      calc
        ∑ i : Fin d, |x i| ^ m
          ≤ ∑ _i : Fin d, ‖x‖ ^ m := Finset.sum_le_sum fun i _ ↦ by
            have hle : |x i| ≤ ‖x‖ := by
              simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
            exact Real.rpow_le_rpow (abs_nonneg _) hle hm.le
        _ = (d : ℝ) * ‖x‖ ^ m := by simp
    calc
      -c * ‖x‖ ^ m = -c' * ((d : ℝ) * ‖x‖ ^ m) := by
        dsimp only [c']; field_simp [hd_pos.ne']
      _ ≤ -c' * ∑ i : Fin d, |x i| ^ m := mul_le_mul_of_nonpos_left hsum_le (neg_nonpos.mpr hc'.le)
      _ = ∑ i : Fin d, -c' * |x i| ^ m := by rw [Finset.mul_sum]

/-- For any `c > 0`, `x ↦ exp(-c * U x)` is Lebesgue-integrable on `EuclideanSpace ℝ (Fin d)`
under `IsSubexponentialPotential U m`. -/
theorem IsSubexponentialPotential.integrable_exp_neg_mul {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ}
    (hU : IsSubexponentialPotential U m) {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * U x)) volume := by
  obtain ⟨d₁, _, _, _, _, _, _, R, hd₁, _, _, _, _, _, _, hR, hb⟩ := hU.exists_bounds
  have hcont : Continuous U := hU.contDiff.continuous
  have hdom := integrable_exp_neg_mul_rpow_norm (d := d) (mul_pos hc hd₁) hU.m_mem.1
  let K : ℝ := Real.exp (c * d₁ * R ^ m)
  refine (hdom.const_mul K).mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  by_cases hx : R ≤ ‖x‖
  · have hUx := (hb x hx).1.1
    have hK1 : 1 ≤ K := Real.one_le_exp (by positivity)
    have hexp : Real.exp (-c * U x) ≤ Real.exp (-(c * d₁) * ‖x‖ ^ m) := by
      rw [Real.exp_le_exp]
      nlinarith only [hc, hUx]
    exact hexp.trans (le_mul_of_one_le_left (Real.exp_pos _).le hK1)
  · push Not at hx
    obtain ⟨_, _, hU_nn⟩ := hU.exists_min_zero
    have h1 : Real.exp (-c * U x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (hU_nn x))
    have h2 : 1 ≤ K * Real.exp (-(c * d₁) * ‖x‖ ^ m) := by
      dsimp only [K]
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hrpow : ‖x‖ ^ m ≤ R ^ m := Real.rpow_le_rpow (norm_nonneg _) hx.le hU.m_mem.1.le
      have hdiff : 0 ≤ c * d₁ * (R ^ m - ‖x‖ ^ m) :=
        mul_nonneg (mul_pos hc hd₁).le (sub_nonneg.mpr hrpow)
      linarith only [hdiff]
    exact h1.trans h2

/-- Normalizing constant `Z = ∫ x, exp (-U x) ∂volume` of the RWM target measure. -/
def rwmTargetZ (U : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-U x) ∂volume

/-- Definitional expansion of `rwmTargetZ`. -/
theorem rwmTargetZ_def (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    rwmTargetZ U = ∫ x : EuclideanSpace ℝ (Fin d), Real.exp (-U x) ∂volume := rfl

/-- Under `IsSubexponentialPotential`, the normalizing constant `Z` is strictly positive. -/
theorem IsSubexponentialPotential.rwmTargetZ_pos {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ}
    (hU : IsSubexponentialPotential U m) : 0 < rwmTargetZ U := by
  have hint := hU.integrable_exp_neg_mul zero_lt_one
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-U x)) :=
    Real.continuous_exp.comp (hU.contDiff.continuous.neg)
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
    (by simpa using hint)).mpr ?_
  have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-U x)) =
      Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- Target probability measure `π(dx) = Z⁻¹ exp(-U(x)) dx` associated with a potential `U`. -/
def rwmTargetMeasure (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (ENNReal.ofReal (rwmTargetZ U))⁻¹ •
    volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x))

/-- Definitional expansion of `rwmTargetMeasure`. -/
theorem rwmTargetMeasure_def (U : EuclideanSpace ℝ (Fin d) → ℝ) :
    rwmTargetMeasure U =
      (ENNReal.ofReal (rwmTargetZ U))⁻¹ •
        volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x)) := rfl

/-- Under `IsSubexponentialPotential`, `rwmTargetMeasure U` is a probability measure. -/
theorem IsSubexponentialPotential.isProbabilityMeasure_rwmTargetMeasure
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (hU : IsSubexponentialPotential U m) :
    IsProbabilityMeasure (rwmTargetMeasure U) := by
  refine ⟨?_⟩
  have hZpos : 0 < rwmTargetZ U := hU.rwmTargetZ_pos
  have hint := hU.integrable_exp_neg_mul zero_lt_one
  have hl :
      (volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp (-U x))) Set.univ =
        ENNReal.ofReal (rwmTargetZ U) := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    symm
    simpa [rwmTargetZ_def] using ofReal_integral_eq_lintegral_ofReal
      (by simpa using hint) (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [rwmTargetMeasure_def, smul_apply, smul_eq_mul, hl,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hZpos).ne' ENNReal.ofReal_ne_top]

/-- For `α < 1`, `x ↦ exp(α * U x)` is integrable with respect to `rwmTargetMeasure U`. -/
theorem IsSubexponentialPotential.integrable_exp_mul_rwmTargetMeasure
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (hU : IsSubexponentialPotential U m)
    {α : ℝ} (hα : α < 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (α * U x)) (rwmTargetMeasure U) := by
  have hZpos : 0 < rwmTargetZ U := hU.rwmTargetZ_pos
  have hcont : Continuous U := hU.contDiff.continuous
  have hint_vol :
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-(1 - α) * U x)) volume :=
    hU.integrable_exp_neg_mul (sub_pos.mpr hα)
  rw [rwmTargetMeasure_def]
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZpos).ne')
  rw [integrable_withDensity_iff (by fun_prop) (Filter.Eventually.of_forall fun _ ↦ by simp)]
  refine hint_vol.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ← Real.exp_add]
  congr 1
  ring

/-- Sublevel sets `{x | exp(α * U x) ≤ M}` for `α > 0` are contained in a closed ball and are
compact. -/
theorem IsSubexponentialPotential.exp_mul_sublevel_subset_closedBall
    {U : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (hU : IsSubexponentialPotential U m)
    {α : ℝ} (hα : 0 < α) (M : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      {x : EuclideanSpace ℝ (Fin d) | Real.exp (α * U x) ≤ M} ⊆ Metric.closedBall 0 B := by
  obtain ⟨d₁, _, _, _, _, _, _, R, hd₁, _, _, _, _, _, _, hR, hb⟩ := hU.exists_bounds
  let K : ℝ := max (Real.log (max M 1)) 1
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let B : ℝ := max R ((K / (α * d₁)) ^ m⁻¹)
  refine ⟨B, lt_of_lt_of_le hR (le_max_left _ _), fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hxB
  have hxR : R ≤ ‖x‖ := (le_max_left R _).trans hxB.le
  have hxK : (K / (α * d₁)) ^ m⁻¹ < ‖x‖ := lt_of_le_of_lt (le_max_right R _) hxB
  have hm_pos : 0 < m := hU.m_mem.1
  have hpow : K / (α * d₁) < ‖x‖ ^ m := by
    have h1 := Real.rpow_lt_rpow (by positivity) hxK hm_pos
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hm_pos.ne', Real.rpow_one] at h1
  have hUx := (hb x hxR).1.1
  have hlog : K < α * U x := by
    rw [div_lt_iff₀ (mul_pos hα hd₁)] at hpow
    calc
      K < ‖x‖ ^ m * (α * d₁) := hpow
      _ = α * (d₁ * ‖x‖ ^ m) := by ring
      _ ≤ α * U x := mul_le_mul_of_nonneg_left hUx hα.le
  have hexp_gt : max M 1 < Real.exp (α * U x) := by
    have hM1 : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    rw [← Real.exp_log hM1]
    exact Real.exp_lt_exp.mpr ((le_max_left _ 1).trans_lt hlog)
  exact not_le_of_gt ((le_max_left M 1).trans_lt hexp_gt) hx

/-- Canonical smooth subexponential potential `U(x) = (1 + ‖x‖²)^(m/2) - 1` (`m ∈ (0, 1)`). -/
def smoothPowerPotential (d : ℕ) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (m / 2) - 1

/-- Definitional expansion of `smoothPowerPotential`. -/
theorem smoothPowerPotential_def (d : ℕ) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    smoothPowerPotential d m x = (1 + ‖x‖ ^ 2) ^ (m / 2) - 1 := rfl

/-- `smoothPowerPotential d m 0 = 0`. -/
@[simp]
theorem smoothPowerPotential_zero (d : ℕ) (m : ℝ) : smoothPowerPotential d m 0 = 0 := by
  simp [smoothPowerPotential]

/-- `smoothPowerPotential d m x ≥ 0` whenever `0 ≤ m`. -/
theorem smoothPowerPotential_nonneg (d : ℕ) {m : ℝ} (hm : 0 ≤ m)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ smoothPowerPotential d m x := by
  rw [smoothPowerPotential_def, sub_nonneg]
  exact Real.one_le_rpow (by linarith [sq_nonneg ‖x‖]) (by positivity)

/-- `smoothPowerPotential d m` is `C^∞` on `EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_smoothPowerPotential (d : ℕ) (m : ℝ) :
    ContDiff ℝ ⊤ (smoothPowerPotential d m) := by
  have hsq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using
      contDiff_const.add (contDiff_id.inner ℝ contDiff_id)
  have hrpow : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖ ^ 2) ^ (m / 2)) := by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    change ContDiffAt ℝ ⊤ ((fun t : ℝ ↦ t ^ (m / 2)) ∘ fun y : EuclideanSpace ℝ (Fin d) ↦
      1 + ‖y‖ ^ 2) x
    exact (Real.contDiffAt_rpow_const_of_ne
      (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne').comp x hsq.contDiffAt
  exact hrpow.sub contDiff_const

private lemma hasGradientAt_smoothPowerPotential (d : ℕ) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (smoothPowerPotential d m)
      ((m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1)) • x) x := by
  have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
    have hg := (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x).hasFDerivAt
    simpa [sub_zero] using hg.const_add 1
  have hprof : HasDerivAt (fun t : ℝ ↦ t ^ (m / 2) - 1)
      ((m / 2) * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1)) (1 + ‖x‖ ^ 2) :=
    (Real.hasDerivAt_rpow_const
      (Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).sub_const 1
  rw [hasGradientAt_iff_hasFDerivAt]
  have hcomp := hprof.comp_hasFDerivAt x hbase
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
  rw [real_inner_smul_left]
  ring

private lemma gradient_smoothPowerPotential (d : ℕ) (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (smoothPowerPotential d m) x = (m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1)) • x :=
  (hasGradientAt_smoothPowerPotential d m x).gradient

private lemma hasFDerivAt_smoothPowerPotential_coeff (d : ℕ) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ m * (1 + ‖y‖ ^ 2) ^ (m / 2 - 1))
      ((m * (m - 2) * (1 + ‖x‖ ^ 2) ^ (m / 2 - 2)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
  have hbase : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖y‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) x) x := by
    have hg := (TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℝ (Fin d)) x).hasFDerivAt
    simpa [sub_zero] using hg.const_add 1
  have hprof : HasDerivAt (fun t : ℝ ↦ m * t ^ (m / 2 - 1))
      (m * ((m / 2 - 1) * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1 - 1))) (1 + ‖x‖ ^ 2) :=
    (Real.hasDerivAt_rpow_const
      (Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)).ne')).const_mul m
  have hcomp := hprof.comp_hasFDerivAt x hbase
  refine hcomp.congr_fderiv ?_
  ext v
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  have hexp : m / 2 - 1 - 1 = m / 2 - 2 := by ring
  rw [hexp]
  ring

private lemma potentialHessianMatrix_smoothPowerPotential (d : ℕ) (m : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    potentialHessianMatrix (smoothPowerPotential d m) x i j =
      m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * (if i = j then 1 else 0) +
        m * (m - 2) * (1 + ‖x‖ ^ 2) ^ (m / 2 - 2) * (x i * x j) := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (smoothPowerPotential d m) y (EuclideanSpace.single j 1)) =
      fun y ↦ m * (1 + ‖y‖ ^ 2) ^ (m / 2 - 1) * y j := by
    ext y
    rw [← inner_gradient_left, gradient_smoothPowerPotential, real_inner_smul_left]
    simp [PiLp.inner_apply, EuclideanSpace.single]
  rw [potentialHessianMatrix_apply, hfun]
  have hc := hasFDerivAt_smoothPowerPotential_coeff d m x
  have hy : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have hmul := hc.mul hy
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ m * (1 + ‖y‖ ^ 2) ^ (m / 2 - 1) * y j) =
      (fun y ↦ m * (1 + ‖y‖ ^ 2) ^ (m / 2 - 1)) * fun y ↦ y j from rfl, hmul.fderiv]
  simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.inner_apply, EuclideanSpace.single,
    PiLp.single_apply, RCLike.inner_apply, conj_trivial]
  simp only [ite_mul, one_mul, zero_mul]
  by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring

private lemma hessian_rankOne_frob_sq {d : ℕ} (a : ℝ) (u : Fin d → ℝ)
    (hu : ∑ i : Fin d, u i ^ 2 = 1) :
    ∑ i : Fin d, ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) + a * u i * u j) ^ 2 =
      (d : ℝ) - 1 + (1 + a) ^ 2 := by
  have hinner (i : Fin d) :
      ∑ j : Fin d, ((if i = j then (1 : ℝ) else 0) + a * u i * u j) ^ 2 =
        1 + (2 * a + a ^ 2) * u i ^ 2 := by
    have hsplit : ∀ j : Fin d,
        ((if i = j then (1 : ℝ) else 0) + a * u i * u j) ^ 2 =
          (if i = j then (1 : ℝ) else 0) +
            2 * a * u i * ((if i = j then (1 : ℝ) else 0) * u j) +
            (a ^ 2 * u i ^ 2) * u j ^ 2 := fun j ↦ by
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [hu]
    ring
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum, hu, mul_one]
  ring

private lemma smoothPowerPotential_grad_bounds {d : ℕ} {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : 1 ≤ ‖x‖) :
    (m * 2 ^ (m / 2 - 1) * ‖x‖ ^ (m - 1) ≤ ‖∇ (smoothPowerPotential d m) x‖ ∧
      ‖∇ (smoothPowerPotential d m) x‖ ≤ m * ‖x‖ ^ (m - 1)) ∧
    1 / 2 ≤ ⟪‖∇ (smoothPowerPotential d m) x‖⁻¹ • ∇ (smoothPowerPotential d m) x,
      ‖x‖⁻¹ • x⟫_ℝ := by
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have h1x2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith only []
  have h2x2 : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith only [hx1]
  have hm0 : 0 < m := hm.1
  have hm2_neg : m / 2 - 1 < 0 := by linarith only [hm.2]
  have hxsq_m2 : (‖x‖ ^ 2) ^ (m / 2 - 1) = ‖x‖ ^ (m - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hrpow1_hi : (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) ≤ ‖x‖ ^ (m - 2) := by
    rw [← hxsq_m2]; exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx_pos) h1x2 hm2_neg.le
  have hrpow1_lo : 2 ^ (m / 2 - 1) * ‖x‖ ^ (m - 2) ≤ (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) := by
    rw [← hxsq_m2, ← Real.mul_rpow (by norm_num) (sq_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2x2 hm2_neg.le
  have hgrad_norm : ‖∇ (smoothPowerPotential d m) x‖ =
      m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * ‖x‖ := by
    rw [gradient_smoothPowerPotential, norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
  have hx_mul : ‖x‖ ^ (m - 2) * ‖x‖ = ‖x‖ ^ (m - 1) := by
    nth_rw 2 [← Real.rpow_one ‖x‖]; rw [← Real.rpow_add hx_pos]; congr 1; ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hgrad_norm, ← hx_mul]
    calc
      m * 2 ^ (m / 2 - 1) * (‖x‖ ^ (m - 2) * ‖x‖)
        = m * (2 ^ (m / 2 - 1) * ‖x‖ ^ (m - 2)) * ‖x‖ := by ring
      _ ≤ m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * ‖x‖ := by gcongr
  · rw [hgrad_norm, ← hx_mul]
    calc
      m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * ‖x‖
        ≤ m * ‖x‖ ^ (m - 2) * ‖x‖ := by gcongr
      _ = m * (‖x‖ ^ (m - 2) * ‖x‖) := by ring
  · have hc_pos : 0 < m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) := by positivity
    have hunit : ‖∇ (smoothPowerPotential d m) x‖⁻¹ • ∇ (smoothPowerPotential d m) x =
        ‖x‖⁻¹ • x := by
      rw [hgrad_norm, gradient_smoothPowerPotential, smul_smul]
      congr 1; field_simp [hc_pos.ne', hx_pos.ne']
    rw [hunit, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le), inv_mul_cancel₀ hx_pos.ne', one_pow]
    norm_num

private lemma smoothPowerPotential_hess_bounds {d : ℕ} {m : ℝ} (hm : m ∈ Set.Ioo 0 1)
    {x : EuclideanSpace ℝ (Fin d)} (hx1 : 1 ≤ ‖x‖) (hx2 : 2 / (1 - m) ≤ ‖x‖ ^ 2) :
    m * 2 ^ (m / 2 - 1) * ((1 - m) / 4) * ‖x‖ ^ (m - 2) ≤
        potentialHessianFrobNorm (smoothPowerPotential d m) x ∧
      potentialHessianFrobNorm (smoothPowerPotential d m) x ≤
        m * Real.sqrt ((d : ℝ) + 9) * ‖x‖ ^ (m - 2) := by
  have hm0 : 0 < m := hm.1
  have hm1 : m < 1 := hm.2
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
  have h1x2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith only []
  have h2x2 : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith only [hx1]
  have hm2_neg : m / 2 - 1 < 0 := by linarith only [hm1]
  have hxsq_m2 : (‖x‖ ^ 2) ^ (m / 2 - 1) = ‖x‖ ^ (m - 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hrpow1_hi : (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) ≤ ‖x‖ ^ (m - 2) := by
    rw [← hxsq_m2]; exact Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hx_pos) h1x2 hm2_neg.le
  have hrpow1_lo : 2 ^ (m / 2 - 1) * ‖x‖ ^ (m - 2) ≤ (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) := by
    rw [← hxsq_m2, ← Real.mul_rpow (by norm_num) (sq_nonneg _)]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) h2x2 hm2_neg.le
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    subst hdz
    exact hx_ne (Subsingleton.elim x 0)
  have hd_ge_one : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
  let t : ℝ := ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2)
  let a : ℝ := (m - 2) * t
  let u : Fin d → ℝ := fun i ↦ x i / ‖x‖
  have hu : ∑ i : Fin d, u i ^ 2 = 1 := by
    simp_rw [u, div_pow, ← Finset.sum_div]
    have hns : ∑ i : Fin d, x i ^ 2 = ‖x‖ ^ 2 := by
      simpa [Real.norm_eq_abs] using (EuclideanSpace.norm_sq_eq x).symm
    rw [hns, div_self (sq_pos_of_pos hx_pos).ne']
  have hhess_entry (i j : Fin d) :
      potentialHessianMatrix (smoothPowerPotential d m) x i j =
        m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * ((if i = j then 1 else 0) + a * u i * u j) := by
    rw [potentialHessianMatrix_smoothPowerPotential]
    have hexp2 : (1 + ‖x‖ ^ 2) ^ (m / 2 - 2) =
        (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * (1 + ‖x‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; ring
    rw [hexp2]
    dsimp only [a, t, u]
    field_simp [hx_pos.ne', (by positivity : (1 + ‖x‖ ^ 2) ≠ 0)]
  have hfrob_eq :
      potentialHessianFrobNorm (smoothPowerPotential d m) x =
        m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * Real.sqrt ((d : ℝ) - 1 + (1 + a) ^ 2) := by
    rw [potentialHessianFrobNorm_def]
    simp_rw [hhess_entry, mul_pow, ← Finset.mul_sum]
    rw [hessian_rankOne_frob_sq a u hu, ← mul_pow,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have h1a_eq : 1 + a = (1 - (1 - m) * ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := by
    dsimp only [a, t]; field_simp [(by positivity : (1 + ‖x‖ ^ 2) ≠ 0)]; ring
  have h1a_neg : 1 + a ≤ -((1 - m) / 4) := by
    rw [h1a_eq, div_le_iff₀ (by positivity)]
    have h1m_x2 : 2 ≤ (1 - m) * ‖x‖ ^ 2 := by
      have h := (div_le_iff₀ h1m).mp hx2
      linarith only [h]
    nlinarith only [h1m, h1m_x2, h2x2, sq_nonneg ‖x‖]
  have hsq_lo : ((1 - m) / 4) ^ 2 ≤ (d : ℝ) - 1 + (1 + a) ^ 2 := by
    have h1a_sq : ((1 - m) / 4) ^ 2 ≤ (1 + a) ^ 2 := by nlinarith only [h1m, h1a_neg]
    linarith only [h1a_sq, hd_ge_one]
  have hsqrt_lo : (1 - m) / 4 ≤ Real.sqrt ((d : ℝ) - 1 + (1 + a) ^ 2) := by
    have := Real.sqrt_le_sqrt hsq_lo
    rwa [Real.sqrt_sq (by positivity)] at this
  have h1a_abs : |1 + a| ≤ 3 := by
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    have ht1 : t ≤ 1 := by
      dsimp only [t]; rw [div_le_one (by positivity)]; linarith only []
    have ha_lo : -2 ≤ a := by dsimp only [a]; nlinarith only [hm0, hm1, ht0, ht1]
    have ha_hi : a ≤ 0 := by dsimp only [a]; nlinarith only [hm0, hm1, ht0, ht1]
    rw [abs_le]; constructor <;> linarith only [ha_lo, ha_hi]
  have hsqrt_hi : Real.sqrt ((d : ℝ) - 1 + (1 + a) ^ 2) ≤ Real.sqrt ((d : ℝ) + 9) := by
    refine Real.sqrt_le_sqrt ?_
    have hsq9 : (1 + a) ^ 2 ≤ 9 := by
      have habs := abs_le.mp h1a_abs
      nlinarith only [habs.1, habs.2]
    linarith only [hsq9]
  refine ⟨?_, ?_⟩
  · rw [hfrob_eq]
    calc
      m * 2 ^ (m / 2 - 1) * ((1 - m) / 4) * ‖x‖ ^ (m - 2)
        = m * (2 ^ (m / 2 - 1) * ‖x‖ ^ (m - 2)) * ((1 - m) / 4) := by ring
      _ ≤ m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * Real.sqrt ((d : ℝ) - 1 + (1 + a) ^ 2) := by
        gcongr
  · rw [hfrob_eq]
    calc
      m * (1 + ‖x‖ ^ 2) ^ (m / 2 - 1) * Real.sqrt ((d : ℝ) - 1 + (1 + a) ^ 2)
        ≤ m * ‖x‖ ^ (m - 2) * Real.sqrt ((d : ℝ) + 9) := by gcongr
      _ = m * Real.sqrt ((d : ℝ) + 9) * ‖x‖ ^ (m - 2) := by ring

/-- `smoothPowerPotential d m` satisfies `IsSubexponentialPotential` for every `d : ℕ` and
`m ∈ Set.Ioo 0 1`. -/
theorem isSubexponentialPotential_smoothPowerPotential (d : ℕ) {m : ℝ} (hm : m ∈ Set.Ioo 0 1) :
    IsSubexponentialPotential (smoothPowerPotential d m) m := by
  refine ⟨hm, (contDiff_smoothPowerPotential d m).of_le le_top,
    ⟨0, smoothPowerPotential_zero d m, smoothPowerPotential_nonneg d hm.1.le⟩, ?_⟩
  have hm0 : 0 < m := hm.1
  have hm1 : m < 1 := hm.2
  have h1m : 0 < 1 - m := sub_pos.mpr hm1
  let R : ℝ := max (2 ^ (1 / m)) (Real.sqrt (2 / (1 - m)) + 1)
  have hR1 : 1 ≤ R :=
    le_trans (by linarith only [Real.sqrt_nonneg (2 / (1 - m))]) (le_max_right _ _)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  refine ⟨1 / 2, 2 ^ (m / 2), m * 2 ^ (m / 2 - 1), m,
    m * 2 ^ (m / 2 - 1) * ((1 - m) / 4), m * Real.sqrt ((d : ℝ) + 9), 1 / 2, R,
    by positivity, by positivity, by positivity, hm0, by positivity, by positivity,
    by positivity, hR_pos, fun x hx ↦ ?_⟩
  have hx1 : 1 ≤ ‖x‖ := hR1.trans hx
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one hx1
  have h1x2 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by linarith only []
  have h2x2 : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith only [hx1]
  have hxsq_m : (‖x‖ ^ 2) ^ (m / 2) = ‖x‖ ^ m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; ring
  have hpow_lo : ‖x‖ ^ m ≤ (1 + ‖x‖ ^ 2) ^ (m / 2) := by
    rw [← hxsq_m]; exact Real.rpow_le_rpow (sq_nonneg _) h1x2 (by positivity)
  have hpow_hi : (1 + ‖x‖ ^ 2) ^ (m / 2) ≤ 2 ^ (m / 2) * ‖x‖ ^ m := by
    rw [← hxsq_m, ← Real.mul_rpow (by norm_num) (sq_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) h2x2 (by positivity)
  have hxm_ge_2 : 2 ≤ ‖x‖ ^ m := by
    have h2 : (2 : ℝ) ^ (1 / m) ≤ ‖x‖ := (le_max_left _ _).trans hx
    have h2' := Real.rpow_le_rpow (by positivity) h2 hm0.le
    rwa [← Real.rpow_mul (by norm_num), one_div_mul_cancel hm0.ne', Real.rpow_one] at h2'
  have hx2_m : 2 / (1 - m) ≤ ‖x‖ ^ 2 := by
    have h2 : Real.sqrt (2 / (1 - m)) ≤ ‖x‖ := by
      have := (le_max_right (2 ^ (1 / m)) _).trans hx
      linarith only [this]
    have hsq := sq_le_sq' (by linarith only [Real.sqrt_nonneg (2 / (1 - m)), h2]) h2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hpot : 1 / 2 * ‖x‖ ^ m ≤ smoothPowerPotential d m x ∧
      smoothPowerPotential d m x ≤ 2 ^ (m / 2) * ‖x‖ ^ m := by
    rw [smoothPowerPotential_def]
    exact ⟨by linarith only [hpow_lo, hxm_ge_2], by linarith only [hpow_hi]⟩
  have hgb := smoothPowerPotential_grad_bounds hm hx1
  exact ⟨hpot, ⟨hgb.1.1, hgb.1.2, hgb.2⟩, smoothPowerPotential_hess_bounds hm hx1 hx2_m⟩

end PotentialRegularity

end Papers.arxiv_2411_17084
