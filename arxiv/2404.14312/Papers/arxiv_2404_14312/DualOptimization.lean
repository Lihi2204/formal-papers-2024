module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, M. Paul Laiu, Martin
   Frank, Cory D. Hauck, "Structure-preserving neural networks for the regularized entropy-based
   closure of the Boltzmann moment system", arXiv:2404.14312 (v1),
   https://arxiv.org/abs/2404.14312v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14312.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Strict

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Dual Optimization, Reduced Objectives, and Strong Duality

This module establishes the analytical foundations for the partially regularized Maxwell–Boltzmann
dual and reduced dual optimization problems under standard Lean axioms:

- Integrability, strict positivity, and differentiation under the integral sign for moment
  generating integrals `⟨exp(α · m)⟩` and `⟨exp(β · m_#)⟩`.
- Explicit gradients of `dualObj` and `reducedDualObj`, the reduced Hessian matrix
  `reducedHessian`, continuity and strict Fréchet differentiability of `psiMap`, and `C²`
  smoothness of `reducedDualObj`.
- Reduction of the zeroth Lagrange multiplier `α₀ = ϑ(α_#)` for normalized moments.
- Reformulation and strict convexity of `reducedDualObj` (both for `γ > 0` and for `γ = 0` under
  a.e. non-constancy of `β · m_#`) and of `dualObj`.
- Coercivity, existence and uniqueness of global minimizers `reducedDualMin` and `dualMin`,
  definitions of `reducedEntropy`, `partRegEntropy`, and `primalAnsatz`, weak and strong duality,
  and equivalence of the normalized dual and reduced dual minimization problems.

## Source correspondence

Corresponds to Section 3.2 (Definitions `def_entropy` and `def_reduced_values`, Lemmas
`lem_alpha_0`, `lem_reduced_dual_obj`, and `lem_reduced_dual_min`, and strong duality
`eq_entropy_phi_def`) and Appendix B.2–B.4 of `arXiv:2404.14312v1`.
-/

@[expose] public section

namespace Papers.arxiv_2404_14312

open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

section Helpers

private theorem exists_nonneg_norm_bound {V : Type*} {n : ℕ}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))} (hm_bdd : Bornology.IsBounded (Set.range m)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v, ‖m v‖ ≤ C := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hm_bdd
  exact ⟨max R 0, le_max_right _ _, fun v ↦ (hR (m v) ⟨v, rfl⟩).trans (le_max_left _ _)⟩

private theorem norm_le_add_one_of_mem_ball {E : Type*} [SeminormedAddCommGroup E]
    {x₀ x : E} (hx : x ∈ Metric.ball x₀ 1) : ‖x‖ ≤ ‖x₀‖ + 1 := by
  have hd : ‖x - x₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  have htri := norm_add_le (x - x₀) x₀
  simp only [sub_add_cancel] at htri
  linarith

private theorem hasFDerivAt_inner_right {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasFDerivAt (fun y ↦ ⟪y, c⟫) (InnerProductSpace.toDual ℝ E c) x := by
  convert (InnerProductSpace.toDual ℝ E c).hasFDerivAt (x := x) using 1
  ext y; simp [InnerProductSpace.toDual_apply_apply, real_inner_comm]

private theorem quad_sq_expand {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {c : ℝ} (hc : 0 < c) (x y : E) :
    (1 / (2 * c)) * ‖x + c • y‖ ^ 2 = (1 / (2 * c)) * ‖x‖ ^ 2 + ⟪y, x⟫ + (c / 2) * ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hc.le, inner_smul_right,
    real_inner_comm x y]
  field_simp [hc.ne']

private theorem strictConvexOn_const_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun x ↦ c * f x) :=
  ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ by
    have h := hf.2 (mem_univ x) (mem_univ y) hxy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    nlinarith⟩

private theorem strictConvexOn_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    StrictConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))
  have hid : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      inner_smul_left, inner_smul_right, mul_pow, mul_pow]
    simp only [RCLike.conj_to_real]
    have hb_eq : b = 1 - a := by linarith
    rw [hb_eq]; ring
  nlinarith [mul_pos (mul_pos ha hb) hsub]

private theorem eq_of_strictConvexOn_isMinOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : StrictConvexOn ℝ Set.univ f) {x y : E}
    (hx : IsMinOn f Set.univ x) (hy : IsMinOn f Set.univ y) : x = y := by
  by_contra hne
  have hlt := hf.2 (mem_univ x) (mem_univ y) hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hfx : f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hx (mem_univ _)
  have hxy : f x = f y := le_antisymm (hx (mem_univ y)) (hy (mem_univ x))
  linarith

end Helpers

variable {V : Type*} [MeasurableSpace V] {n : ℕ}

/-! ### Integrability, Positivity, and Moment-Generating Bounds -/

section IntegrabilityAndPositivity

private theorem measure_real_univ_pos (μ : Measure V) [IsFiniteMeasure μ] [NeZero μ] :
    0 < μ.real Set.univ := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (NeZero.ne μ))
    (measure_ne_top μ Set.univ)

private theorem measurable_frunc_comp {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) : Measurable (fun v ↦ frunc (m v)) :=
  (fruncCLM (n := n)).continuous.measurable.comp hm_meas

/-- The moment-generating integrand `v ↦ exp ⟪α, m v⟫` is integrable. -/
theorem integrable_exp_inner {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (α : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun v ↦ Real.exp ⟪α, m v⟫) μ := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hmeas : Measurable (fun v ↦ Real.exp ⟪α, m v⟫) :=
    Real.continuous_exp.measurable.comp ((innerSL ℝ α).continuous.measurable.comp hm_meas)
  refine (integrable_const (Real.exp (‖α‖ * C))).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((abs_real_inner_le_norm α (m v)).trans
    (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg α))))

/-- Lower bound for the full moment-generating integral from a uniform bound on `‖m‖`. -/
theorem exp_neg_mul_le_integral_exp_inner {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {C : ℝ} (hC : ∀ v, ‖m v‖ ≤ C) (α : EuclideanSpace ℝ (Fin (n + 1))) :
    Real.exp (-(‖α‖ * C)) * μ.real Set.univ ≤ ∫ v, Real.exp ⟪α, m v⟫ ∂μ := by
  have hle : ∀ v, Real.exp (-(‖α‖ * C)) ≤ Real.exp ⟪α, m v⟫ := fun v ↦
    Real.exp_le_exp.mpr <| by
      have habs : |⟪α, m v⟫| ≤ ‖α‖ * C :=
        (abs_real_inner_le_norm α (m v)).trans (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg α))
      linarith [neg_abs_le ⟪α, m v⟫]
  have hint := integral_mono (integrable_const (Real.exp (-(‖α‖ * C))))
    (integrable_exp_inner (μ := μ) hm_meas hm_bdd α) hle
  simpa [integral_const, smul_eq_mul, mul_comm] using hint

/-- The moment-generating integral `∫ exp ⟪α, m v⟫ dμ` is strictly positive. -/
theorem integral_exp_inner_pos {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (α : EuclideanSpace ℝ (Fin (n + 1))) :
    0 < ∫ v, Real.exp ⟪α, m v⟫ ∂μ := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) (measure_real_univ_pos μ))
    (exp_neg_mul_le_integral_exp_inner (μ := μ) hm_meas hm_bdd hC α)

/-- The fruncated moment-generating integrand `v ↦ exp ⟪β, frunc (m v)⟫` is integrable. -/
theorem integrable_exp_inner_frunc {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v ↦ Real.exp ⟪β, frunc (m v)⟫) μ := by
  have heq : (fun v ↦ Real.exp ⟪β, frunc (m v)⟫) = fun v ↦ Real.exp ⟪consVec 0 β, m v⟫ := by
    ext v; rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec, zero_mul, zero_add]
  rw [heq]
  exact integrable_exp_inner (μ := μ) hm_meas hm_bdd (consVec 0 β)

/-- Lower bound for the fruncated moment-generating integral from a uniform bound on `‖m‖`. -/
theorem exp_neg_mul_le_integral_exp_inner_frunc {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {C : ℝ} (hC : ∀ v, ‖m v‖ ≤ C) (β : EuclideanSpace ℝ (Fin n)) :
    Real.exp (-(‖β‖ * C)) * μ.real Set.univ ≤ ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ := by
  have heq : (fun v ↦ Real.exp ⟪β, frunc (m v)⟫) = fun v ↦ Real.exp ⟪consVec 0 β, m v⟫ := by
    ext v; rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec, zero_mul, zero_add]
  rw [heq, ← norm_consVec_zero_left β]
  exact exp_neg_mul_le_integral_exp_inner (μ := μ) hm_meas hm_bdd hC (consVec 0 β)

/-- The fruncated moment-generating integral `∫ exp ⟪β, frunc (m v)⟫ dμ` is strictly positive. -/
theorem integral_exp_inner_frunc_pos {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    0 < ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ := by
  have heq : (fun v ↦ Real.exp ⟪β, frunc (m v)⟫) = fun v ↦ Real.exp ⟪consVec 0 β, m v⟫ := by
    ext v; rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec, zero_mul, zero_add]
  rw [heq]
  exact integral_exp_inner_pos (μ := μ) hm_meas hm_bdd (consVec 0 β)

/-- The vector-valued integrand `v ↦ exp ⟪α, m v⟫ • m v` is integrable. -/
theorem integrable_exp_inner_smul {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (α : EuclideanSpace ℝ (Fin (n + 1))) :
    Integrable (fun v ↦ Real.exp ⟪α, m v⟫ • m v) μ := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hmeas : Measurable (fun v ↦ Real.exp ⟪α, m v⟫ • m v) :=
    (Real.continuous_exp.measurable.comp
      ((innerSL ℝ α).continuous.measurable.comp hm_meas)).smul hm_meas
  refine (integrable_const (Real.exp (‖α‖ * C) * C)).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((abs_real_inner_le_norm α (m v)).trans
      (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg α)))))
    (hC v) (norm_nonneg _) (Real.exp_pos _).le

/-- The fruncated vector integrand `v ↦ exp ⟪β, frunc (m v)⟫ • frunc (m v)` is integrable. -/
theorem integrable_exp_inner_frunc_smul {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ • frunc (m v)) μ := by
  have hcomp := (fruncCLM (n := n)).integrable_comp
    (integrable_exp_inner_smul (μ := μ) hm_meas hm_bdd (consVec 0 β))
  convert hcomp using 1
  ext v
  simp only [fruncCLM_apply, frunc_smul, inner_eq_head_add_frunc,
    consVec_zero, frunc_consVec, zero_mul, zero_add]

/-- The second-moment integrand `v ↦ exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j)`
is integrable. -/
theorem integrable_exp_inner_frunc_mul_coord {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    Integrable (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j)) μ := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hfm : Measurable (fun v ↦ frunc (m v)) := measurable_frunc_comp hm_meas
  have hmeas : Measurable
      (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j)) :=
    (Real.continuous_exp.measurable.comp ((innerSL ℝ β).continuous.measurable.comp hfm)).mul
      (((EuclideanSpace.proj i).continuous.measurable.comp hfm).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp hfm))
  refine (integrable_const (Real.exp (‖β‖ * C) * (C * C))).mono' hmeas.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hfv : ‖frunc (m v)‖ ≤ C := (norm_frunc_le (m v)).trans (hC v)
  refine mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((abs_real_inner_le_norm β (frunc (m v))).trans
      (mul_le_mul_of_nonneg_left hfv (norm_nonneg β)))))
    (mul_le_mul ((PiLp.norm_apply_le _ i).trans hfv) ((PiLp.norm_apply_le _ j).trans hfv)
      (norm_nonneg _) hC0) (by positivity) (Real.exp_pos _).le

end IntegrabilityAndPositivity

/-! ### Algebraic Identities for `thetaMap`, `psiMap`, and `reducedDualObj` -/

section AlgebraicIdentities

/-- Exponential evaluation of `thetaMap`: `exp (thetaMap β * m₀) = (m₀ * ∫ exp ⟪β, m_#⟫)⁻¹`. -/
theorem exp_thetaMap_mul {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (β : EuclideanSpace ℝ (Fin n)) :
    Real.exp (thetaMap μ m m₀ β * m₀) =
      (m₀ * ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ := by
  have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  rw [thetaMap_def]
  have harg : -(1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) * m₀ =
      -(Real.log (m₀ * ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) := by
    rw [Real.log_mul hm₀.ne' hZ.ne']; field_simp [hm₀.ne']
  rw [harg, Real.exp_neg, Real.exp_log (mul_pos hm₀ hZ)]

/-- Factorized exponential density at the reconstructed multiplier `[ϑ(β), βᵀ]ᵀ`. -/
theorem exp_inner_consVec_thetaMap {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (β : EuclideanSpace ℝ (Fin n)) (v : V) :
    Real.exp ⟪consVec (thetaMap μ m m₀ β) β, m v⟫ =
      (m₀ * ∫ v', Real.exp ⟪β, frunc (m v')⟫ ∂μ)⁻¹ * Real.exp ⟪β, frunc (m v)⟫ := by
  rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec, hm₀_eq v, Real.exp_add,
    exp_thetaMap_mul (μ := μ) hm_meas hm_bdd hm₀ β]

/-- Explicit normalized-moment formula for `psiMap`. -/
theorem psiMap_eq_inv_smul_integral_add {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    psiMap μ m m₀ γ β =
      (m₀ * ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ •
        (∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ) + γ • β := by
  rw [psiMap_def]; congr 1
  simp_rw [exp_inner_consVec_thetaMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq β, mul_smul]
  exact integral_smul _ _

/-- Closed-form reformulation of the reduced dual objective `reducedDualObj`. -/
theorem reducedDualObj_eq {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (w β : EuclideanSpace ℝ (Fin n)) :
    reducedDualObj μ m m₀ γ w β =
      1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) -
        ⟪β, w⟫ + (γ / 2) * ‖β‖ ^ 2 := by
  have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  rw [reducedDualObj_def, dualObj_def]
  have hint : (∫ v, Real.exp ⟪consVec (thetaMap μ m m₀ β) β, m v⟫ ∂μ) = 1 / m₀ := by
    simp_rw [exp_inner_consVec_thetaMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq β]
    rw [integral_const_mul]; field_simp [hm₀.ne', hZ.ne']
  rw [hint, inner_consVec, thetaMap_def, consVec_zero, frunc_consVec]; ring

/-- Excess of the full dual objective at `[a, βᵀ]ᵀ` over the reduced dual objective at `β`. -/
theorem dualObj_consVec_sub_reducedDualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) (a : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    dualObj μ m γ (consVec 1 w) (consVec a β) - reducedDualObj μ m m₀ γ w β =
      m₀⁻¹ * (Real.exp (m₀ * (a - thetaMap μ m m₀ β)) - 1 - m₀ * (a - thetaMap μ m m₀ β)) := by
  have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  have hint_a : (∫ v, Real.exp ⟪consVec a β, m v⟫ ∂μ) =
      m₀⁻¹ * Real.exp (m₀ * (a - thetaMap μ m m₀ β)) := by
    have hpt : (fun v ↦ Real.exp ⟪consVec a β, m v⟫) =
        fun v ↦ Real.exp (a * m₀) * Real.exp ⟪β, frunc (m v)⟫ := by
      ext v; rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec, hm₀_eq v, Real.exp_add]
    rw [hpt, integral_const_mul]
    have hmul : Real.exp (m₀ * (a - thetaMap μ m m₀ β)) =
        Real.exp (a * m₀) * (Real.exp (thetaMap μ m m₀ β * m₀))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add]; congr 1; ring
    rw [hmul, exp_thetaMap_mul (μ := μ) hm_meas hm_bdd hm₀ β, inv_inv]
    field_simp [hm₀.ne']
  have hint_th : (∫ v, Real.exp ⟪consVec (thetaMap μ m m₀ β) β, m v⟫ ∂μ) = m₀⁻¹ := by
    simp_rw [exp_inner_consVec_thetaMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq β]
    rw [integral_const_mul]; field_simp [hm₀.ne', hZ.ne']
  rw [reducedDualObj_def, dualObj_def, dualObj_def, hint_a, hint_th,
    inner_consVec, inner_consVec, consVec_zero, frunc_consVec, frunc_consVec]
  field_simp [hm₀.ne']; ring

/-- Scaling relation linking `dualObj` at `u` (`u₀ > 0`) to `dualObj` at `normalizeVec u`. -/
theorem dualObj_scaling {μ : Measure V}
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    (α : EuclideanSpace ℝ (Fin (n + 1))) :
    dualObj μ m γ u (α + consVec (Real.log (u 0) / m₀) 0) =
      u 0 * dualObj μ m γ (normalizeVec u) α - u 0 * (Real.log (u 0) / m₀) := by
  rw [dualObj_def, dualObj_def]
  have hint : (∫ v, Real.exp ⟪α + consVec (Real.log (u 0) / m₀) 0, m v⟫ ∂μ) =
      u 0 * ∫ v, Real.exp ⟪α, m v⟫ ∂μ := by
    have hpt : (fun v ↦ Real.exp ⟪α + consVec (Real.log (u 0) / m₀) 0, m v⟫) =
        fun v ↦ u 0 * Real.exp ⟪α, m v⟫ := by
      ext v
      rw [inner_add_left, inner_eq_head_add_frunc (consVec _ _), consVec_zero, frunc_consVec,
        inner_zero_left, add_zero, hm₀_eq v, div_mul_cancel₀ _ hm₀.ne', Real.exp_add,
        Real.exp_log hu, mul_comm]
    rw [hpt, integral_const_mul]
  have hinner : ⟪α + consVec (Real.log (u 0) / m₀) 0, u⟫ =
      u 0 * ⟪α, normalizeVec u⟫ + u 0 * (Real.log (u 0) / m₀) := by
    rw [inner_add_left, inner_eq_head_add_frunc (consVec _ _), consVec_zero, frunc_consVec,
      inner_zero_left, add_zero, normalizeVec_def, inner_smul_right]
    field_simp [hu.ne']
  have hfrunc : frunc (α + consVec (Real.log (u 0) / m₀) 0) = frunc α := by
    rw [frunc_add, frunc_consVec, add_zero]
  rw [hint, hinner, hfrunc, normalizeVec_zero_coord hu.ne']
  ring

end AlgebraicIdentities

/-! ### Differentiation Under the Integral Sign, Gradients, and Reduced Hessian -/

section Calculus

/-- Gradient of `α ↦ ∫ exp ⟪α, m v⟫ dμ` by differentiation under the integral sign. -/
theorem hasGradientAt_integral_exp {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (α : EuclideanSpace ℝ (Fin (n + 1))) :
    HasGradientAt (fun x ↦ ∫ v, Real.exp ⟪x, m v⟫ ∂μ)
      (∫ v, Real.exp ⟪α, m v⟫ • m v ∂μ) α := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  let F' : EuclideanSpace ℝ (Fin (n + 1)) → V →
      StrongDual ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    fun x v ↦ Real.exp ⟪x, m v⟫ • InnerProductSpace.toDual ℝ _ (m v)
  have hmeas_F' : AEStronglyMeasurable (F' α) μ := by
    have hcomp :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).continuous.measurable.comp
        ((Real.continuous_exp.measurable.comp
          ((innerSL ℝ α).continuous.measurable.comp hm_meas)).smul hm_meas)
    convert hcomp.aestronglyMeasurable using 1
    ext v; simp [F', map_smul]
  have hbound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball α 1,
      ‖F' x v‖ ≤ Real.exp ((‖α‖ + 1) * C) * C :=
    Eventually.of_forall fun v x hx ↦ by
      simp only [F', norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        LinearIsometryEquiv.norm_map]
      exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((abs_real_inner_le_norm x (m v)).trans
          (mul_le_mul (norm_le_add_one_of_mem_ball hx) (hC v) (norm_nonneg _) (by positivity)))))
        (hC v) (norm_nonneg _) (Real.exp_pos _).le
  have hdiff : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball α 1,
      HasFDerivAt (fun y ↦ Real.exp ⟪y, m v⟫) (F' x v) x :=
    Eventually.of_forall fun v x _ ↦ by
      convert (Real.hasDerivAt_exp ⟪x, m v⟫).comp_hasFDerivAt x (hasFDerivAt_inner_right (m v) x)
      rfl
  have hfd := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds α zero_lt_one)
    (Eventually.of_forall fun x ↦
      (integrable_exp_inner (μ := μ) hm_meas hm_bdd x).aestronglyMeasurable)
    (integrable_exp_inner (μ := μ) hm_meas hm_bdd α) hmeas_F' hbound (integrable_const _) hdiff
  rw [hasGradientAt_iff_hasFDerivAt]
  have hint_eq : (∫ v, F' α v ∂μ) =
      InnerProductSpace.toDual ℝ _ (∫ v, Real.exp ⟪α, m v⟫ • m v ∂μ) := by
    have hcomm := ContinuousLinearMap.integral_comp_comm
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1)))).toContinuousLinearMap
      (integrable_exp_inner_smul (μ := μ) hm_meas hm_bdd α)
    simpa [F', map_smul] using hcomm
  rwa [hint_eq] at hfd

/-- Gradient of the partially regularized dual objective `dualObj`. -/
theorem hasGradientAt_dualObj {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (γ : ℝ) (u α : EuclideanSpace ℝ (Fin (n + 1))) :
    HasGradientAt (dualObj μ m γ u)
      ((∫ v, Real.exp ⟪α, m v⟫ • m v ∂μ) - u + (u 0 * γ) • consVec 0 (frunc α)) α := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 := (hasGradientAt_integral_exp (μ := μ) hm_meas hm_bdd α).hasFDerivAt
  have h2 := hasFDerivAt_inner_right u α
  have h3 : HasFDerivAt (fun x ↦ (u 0 * γ / 2) * ‖frunc x‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ ((u 0 * γ) • consVec 0 (frunc α))) α := by
    have hsm : HasFDerivAt (fun x ↦ (u 0 * γ / 2) * ‖frunc x‖ ^ 2)
        ((u 0 * γ / 2) • (2 • (innerSL ℝ (frunc α)).comp (fruncCLM (n := n)))) α :=
      ((fruncCLM (n := n)).hasFDerivAt (x := α)).norm_sq.const_mul (u 0 * γ / 2)
    convert hsm using 1
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      innerSL_apply_apply, fruncCLM_apply, smul_eq_mul, inner_smul_left, RCLike.conj_to_real,
      inner_eq_head_add_frunc (consVec 0 _), consVec_zero, frunc_consVec, zero_mul, zero_add]
    ring
  have hsum := (h1.sub h2).add h3
  have hfun : dualObj μ m γ u =
      ((fun x ↦ ∫ v, Real.exp ⟪x, m v⟫ ∂μ) - fun x ↦ ⟪x, u⟫) +
        fun x ↦ (u 0 * γ / 2) * ‖frunc x‖ ^ 2 := by
    ext x; rfl
  rw [hfun]
  convert hsum using 1
  simp only [map_add, map_sub]

/-- Gradient of the fruncated moment-generating integral `β ↦ ∫ exp ⟪β, frunc (m v)⟫ dμ`. -/
theorem hasGradientAt_integral_exp_frunc {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun x ↦ ∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ)
      (∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ) β := by
  have hfull := hasGradientAt_integral_exp (μ := μ) hm_meas hm_bdd (consVec 0 β)
  let emb : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (consVecCLM (n := n)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin n)))
  have hcomp : HasFDerivAt ((fun y ↦ ∫ v, Real.exp ⟪y, m v⟫ ∂μ) ∘ consVec 0)
      ((InnerProductSpace.toDual ℝ _ (∫ v, Real.exp ⟪consVec 0 β, m v⟫ • m v ∂μ)).comp emb) β :=
    hfull.hasFDerivAt.comp β (emb.hasFDerivAt (x := β))
  rw [hasGradientAt_iff_hasFDerivAt]
  have hfun : (fun x ↦ ∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ) =
      (fun y ↦ ∫ v, Real.exp ⟪y, m v⟫ ∂μ) ∘ consVec 0 := by
    ext x; simp only [Function.comp_apply]
    congr 1; ext v
    rw [inner_eq_head_add_frunc, consVec_zero, frunc_consVec, zero_mul, zero_add]
  rw [hfun]
  convert hcomp using 1
  ext h
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, consVecCLM_apply,
    InnerProductSpace.toDual_apply_apply, emb]
  have hcomm := ContinuousLinearMap.integral_comp_comm
    (fruncCLM (n := n)) (integrable_exp_inner_smul (μ := μ) hm_meas hm_bdd (consVec 0 β))
  rw [inner_eq_head_add_frunc _ (consVec 0 h), consVec_zero, frunc_consVec, mul_zero, zero_add]
  have hfrunc_eq : frunc (∫ v, Real.exp ⟪consVec 0 β, m v⟫ • m v ∂μ) =
      ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ := by
    rw [← fruncCLM_apply, ← hcomm]
    congr 1; ext v
    simp only [fruncCLM_apply, frunc_smul, inner_eq_head_add_frunc, consVec_zero,
      frunc_consVec, zero_mul, zero_add]
  rw [hfrunc_eq]

/-- Gradient of the log-partition function `β ↦ log ∫ exp ⟪β, frunc (m v)⟫ dμ`. -/
theorem hasGradientAt_log_integral_exp_frunc {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun x ↦ Real.log (∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ))
      ((∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ •
        ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ) β := by
  have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  have h2 := (Real.hasDerivAt_log hZ.ne').comp_hasFDerivAt β
    (hasGradientAt_integral_exp_frunc (μ := μ) hm_meas hm_bdd β).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  convert h2
  rfl

/-- Gradient of the reduced dual objective `reducedDualObj`. -/
theorem hasGradientAt_reducedDualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (w β : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (reducedDualObj μ m m₀ γ w) (psiMap μ m m₀ γ β - w) β := by
  have hfun : reducedDualObj μ m m₀ γ w =
      fun x ↦ 1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ)) -
        ⟪x, w⟫ + (γ / 2) * ‖x‖ ^ 2 := by
    ext x; exact reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w x
  rw [hfun, hasGradientAt_iff_hasFDerivAt]
  have hlog := (hasGradientAt_log_integral_exp_frunc (μ := μ) hm_meas hm_bdd β).hasFDerivAt
  have h1 : HasFDerivAt
      (fun x ↦ 1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ)))
      ((1 / m₀) • ((∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ •
        InnerProductSpace.toDual ℝ _ (∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ))) β := by
    have ha := (hasFDerivAt_const (Real.log m₀) β).add hlog
    rw [zero_add] at ha
    have hb := (hasFDerivAt_const (1 / m₀) β).add (ha.const_mul (1 / m₀))
    rw [zero_add, map_smul] at hb
    convert hb
  have h2 := hasFDerivAt_inner_right w β
  have h3 : HasFDerivAt (fun x ↦ (γ / 2) * ‖x‖ ^ 2)
      (InnerProductSpace.toDual ℝ _ (γ • β)) β := by
    have hns := (hasStrictFDerivAt_norm_sq β).hasFDerivAt.const_mul (γ / 2)
    convert hns using 1
    ext h
    simp only [smul_apply, innerSL_apply_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, inner_smul_left, RCLike.conj_to_real]
    ring
  convert (h1.sub h2).add h3 using 1
  rw [psiMap_eq_inv_smul_integral_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ β, mul_inv]
  simp only [map_sub, map_add, map_smul, one_div, mul_smul]
  abel

/-- Explicit Hessian matrix of the reduced dual objective `reducedDualObj`. -/
noncomputable def reducedHessian (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (β : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  let Z := ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ
  let μm := Z⁻¹ • ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ
  Matrix.of (fun i j ↦
    m₀⁻¹ * (Z⁻¹ * (∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ) -
      μm i * μm j)) + γ • (1 : Matrix (Fin n) (Fin n) ℝ)

private theorem integrable_exp_frunc_smulRight {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun v ↦ (Real.exp ⟪β, frunc (m v)⟫ •
      InnerProductSpace.toDual ℝ _ (frunc (m v))).smulRight (frunc (m v))) μ := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hfm : Measurable (fun v ↦ frunc (m v)) := measurable_frunc_comp hm_meas
  have hcont : Continuous (fun p : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) ↦ p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).continuous₂
  have h1 : Measurable (fun v ↦ Real.exp ⟪β, frunc (m v)⟫ •
      InnerProductSpace.toDual ℝ _ (frunc (m v))) :=
    (Real.continuous_exp.measurable.comp ((innerSL ℝ β).continuous.measurable.comp hfm)).smul
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).continuous.measurable.comp hfm)
  refine (integrable_const (Real.exp (‖β‖ * C) * (C * C))).mono'
    (hcont.measurable.comp (h1.prodMk hfm)).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have hfv : ‖frunc (m v)‖ ≤ C := (norm_frunc_le (m v)).trans (hC v)
  simp only [ContinuousLinearMap.norm_smulRight_apply, norm_smul,
    Real.norm_of_nonneg (Real.exp_pos _).le, LinearIsometryEquiv.norm_map]
  rw [mul_assoc]
  exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
    ((abs_real_inner_le_norm β (frunc (m v))).trans
      (mul_le_mul_of_nonneg_left hfv (norm_nonneg β)))))
    (mul_le_mul hfv hfv (norm_nonneg _) hC0) (by positivity) (Real.exp_pos _).le

private theorem hasFDerivAt_integral_exp_frunc_smul {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (β : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun x ↦ ∫ v, Real.exp ⟪x, frunc (m v)⟫ • frunc (m v) ∂μ)
      (∫ v, (Real.exp ⟪β, frunc (m v)⟫ •
        InnerProductSpace.toDual ℝ _ (frunc (m v))).smulRight (frunc (m v)) ∂μ) β := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_bound hm_bdd
  let F' : EuclideanSpace ℝ (Fin n) → V →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun x v ↦ (Real.exp ⟪x, frunc (m v)⟫ •
      InnerProductSpace.toDual ℝ _ (frunc (m v))).smulRight (frunc (m v))
  have hbound : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball β 1,
      ‖F' x v‖ ≤ Real.exp ((‖β‖ + 1) * C) * (C * C) :=
    Eventually.of_forall fun v x hx ↦ by
      have hfv : ‖frunc (m v)‖ ≤ C := (norm_frunc_le (m v)).trans (hC v)
      simp only [F', ContinuousLinearMap.norm_smulRight_apply, norm_smul,
        Real.norm_of_nonneg (Real.exp_pos _).le, LinearIsometryEquiv.norm_map]
      rw [mul_assoc]
      exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((abs_real_inner_le_norm x (frunc (m v))).trans
          (mul_le_mul (norm_le_add_one_of_mem_ball hx) hfv (norm_nonneg _) (by positivity)))))
        (mul_le_mul hfv hfv (norm_nonneg _) hC0) (by positivity) (Real.exp_pos _).le
  have hdiff : ∀ᵐ v ∂μ, ∀ x ∈ Metric.ball β 1,
      HasFDerivAt (fun y ↦ Real.exp ⟪y, frunc (m v)⟫ • frunc (m v)) (F' x v) x :=
    Eventually.of_forall fun v x _ ↦ by
      have hexp := (Real.hasDerivAt_exp ⟪x, frunc (m v)⟫).comp_hasFDerivAt x
        (hasFDerivAt_inner_right (frunc (m v)) x)
      convert hexp.smul_const (frunc (m v))
      rfl
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (Metric.ball_mem_nhds β zero_lt_one)
    (Eventually.of_forall fun x ↦
      (integrable_exp_inner_frunc_smul (μ := μ) hm_meas hm_bdd x).aestronglyMeasurable)
    (integrable_exp_inner_frunc_smul (μ := μ) hm_meas hm_bdd β)
    (integrable_exp_frunc_smulRight (μ := μ) hm_meas hm_bdd β).aestronglyMeasurable
    hbound (integrable_const _) hdiff

/-- Fréchet derivative of `psiMap` equals `Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian ...)`. -/
theorem hasFDerivAt_psiMap {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (psiMap μ m m₀ γ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)) β := by
  have hpsi : psiMap μ m m₀ γ =
      (m₀⁻¹ • ((fun x ↦ (∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ)⁻¹) •
        fun x ↦ ∫ v, Real.exp ⟪x, frunc (m v)⟫ • frunc (m v) ∂μ)) + γ • id := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, Pi.smul_apply', id_eq]
    rw [psiMap_eq_inv_smul_integral_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ x, mul_inv, mul_smul]
  rw [hpsi]
  set Z : ℝ := ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ
  set M : EuclideanSpace ℝ (Fin n) := ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ
  have hZ : 0 < Z := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β
  have hZd := (hasGradientAt_integral_exp_frunc (μ := μ) hm_meas hm_bdd β).hasFDerivAt
  have hZinv : HasFDerivAt (fun x ↦ (∫ v, Real.exp ⟪x, frunc (m v)⟫ ∂μ)⁻¹)
      ((-(Z ^ 2)⁻¹) • InnerProductSpace.toDual ℝ _ M) β :=
    (hasDerivAt_inv hZ.ne').comp_hasFDerivAt β hZd
  have hMd := hasFDerivAt_integral_exp_frunc_smul (μ := μ) hm_meas hm_bdd β
  have htot := ((hZinv.smul hMd).const_smul m₀⁻¹).add ((hasFDerivAt_id β).const_smul γ)
  let Op : V → (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
    fun v ↦ (Real.exp ⟪β, frunc (m v)⟫ •
      InnerProductSpace.toDual ℝ _ (frunc (m v))).smulRight (frunc (m v))
  have hOp_int : Integrable Op μ := integrable_exp_frunc_smulRight (μ := μ) hm_meas hm_bdd β
  convert htot using 1
  ext h i
  have hlhs : (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β) h) i =
      ∑ j : Fin n, m₀⁻¹ * (Z⁻¹ *
        (∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ) -
        (Z⁻¹ • M) i * (Z⁻¹ • M) j) * h j + γ * h i := by
    rw [Matrix.ofLp_toEuclideanCLM, reducedHessian, Matrix.add_mulVec, Pi.add_apply,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]; rfl
  have hop_eval : ((∫ v, Op v ∂μ) h) i =
      ∑ j : Fin n, (∫ v, Real.exp ⟪β, frunc (m v)⟫ *
        (frunc (m v) i * frunc (m v) j) ∂μ) * h j := by
    let ev : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n)) h)
    have hcomm := ContinuousLinearMap.integral_comp_comm ev hOp_int
    change ev (∫ v, Op v ∂μ) = _
    rw [← hcomm]
    have hpt : (fun v ↦ ev (Op v)) =
        fun v ↦ ∑ j : Fin n,
          (Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j)) * h j := by
      ext v
      simp only [ev, Op, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        EuclideanSpace.proj, PiLp.proj_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, PiLp.smul_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpt, integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ ↦ integral_mul_const _ _
    · exact fun j _ ↦
        (integrable_exp_inner_frunc_mul_coord (μ := μ) hm_meas hm_bdd β i j).mul_const (h j)
  rw [hlhs]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, InnerProductSpace.toDual_apply_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hop_eval, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, mul_sub]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (m₀⁻¹ * (Z⁻¹ * _) - m₀⁻¹ * (Z⁻¹ * M i * (Z⁻¹ * M j))) * h j =
    m₀⁻¹ * (Z⁻¹ * (_ * h j) + -(Z ^ 2)⁻¹ * (h j * M j) * M i)
  field_simp [hZ.ne', hm₀.ne']; ring

/-- The reduced Hessian matrix depends continuously on `β`. -/
theorem continuous_reducedHessian {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (γ : ℝ) : Continuous (reducedHessian μ m m₀ γ) := by
  obtain ⟨C, hC0, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hZ_cont : Continuous (fun β ↦ ∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ) :=
    continuous_iff_continuousAt.mpr fun β ↦
      (hasGradientAt_integral_exp_frunc (μ := μ) hm_meas hm_bdd β).continuousAt
  have hM_cont : Continuous (fun β ↦ ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ) :=
    continuous_iff_continuousAt.mpr fun β ↦
      (hasFDerivAt_integral_exp_frunc_smul (μ := μ) hm_meas hm_bdd β).continuousAt
  have hZ_ne : ∀ β, (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ) ≠ 0 := fun β ↦
    (integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β).ne'
  have hμm_cont : Continuous (fun β ↦
      (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)⁻¹ •
        ∫ v, Real.exp ⟪β, frunc (m v)⟫ • frunc (m v) ∂μ) := (hZ_cont.inv₀ hZ_ne).smul hM_cont
  have hsec_cont : ∀ i j : Fin n, Continuous (fun β ↦
      ∫ v, Real.exp ⟪β, frunc (m v)⟫ * (frunc (m v) i * frunc (m v) j) ∂μ) := fun i j ↦
    continuous_iff_continuousAt.mpr fun β₀ ↦ continuousAt_of_dominated
      (bound := fun _ ↦ Real.exp ((‖β₀‖ + 1) * C) * (C * C))
      (Eventually.of_forall fun x ↦
        (integrable_exp_inner_frunc_mul_coord (μ := μ) hm_meas hm_bdd x i j).aestronglyMeasurable)
      (by
        filter_upwards [Metric.ball_mem_nhds β₀ zero_lt_one] with x hx
        refine Eventually.of_forall fun v ↦ ?_
        have hfv : ‖frunc (m v)‖ ≤ C := (norm_frunc_le (m v)).trans (hC v)
        rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans
          ((abs_real_inner_le_norm x (frunc (m v))).trans
            (mul_le_mul (norm_le_add_one_of_mem_ball hx) hfv (norm_nonneg _) (by positivity)))))
          (mul_le_mul ((PiLp.norm_apply_le _ i).trans hfv) ((PiLp.norm_apply_le _ j).trans hfv)
            (norm_nonneg _) hC0) (by positivity) (Real.exp_pos _).le)
      (integrable_const _)
      (Eventually.of_forall fun v ↦
        ((Real.continuous_exp.comp
          (by simpa [real_inner_comm] using (innerSL ℝ (frunc (m v))).continuous)).mul
          continuous_const).continuousAt)
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp only [reducedHessian, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply]
  exact (continuous_const.mul (((hZ_cont.inv₀ hZ_ne).mul (hsec_cont i j)).sub
    (((EuclideanSpace.proj i).continuous.comp hμm_cont).mul
      ((EuclideanSpace.proj j).continuous.comp hμm_cont)))).add continuous_const

private theorem continuous_toEuclideanCLM_comp {X : Type*} [TopologicalSpace X]
    {A : X → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) :
    Continuous (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) := by
  classical
  have hfun : (fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (A x)) =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        A x i j • Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.single i j (1 : ℝ)) := by
    funext x
    have hM : A x = ∑ i : Fin n, ∑ j : Fin n, A x i j • Matrix.single i j (1 : ℝ) := by
      ext i j; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hM]
    simp_rw [map_sum, map_smul]
  rw [hfun]
  exact continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hA)).smul continuous_const

/-- Strict Fréchet differentiability of `psiMap` at every `β`. -/
theorem hasStrictFDerivAt_psiMap {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (β : EuclideanSpace ℝ (Fin n)) :
    HasStrictFDerivAt (psiMap μ m m₀ γ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ β)) β :=
  hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall fun x ↦ hasFDerivAt_psiMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ x)
    (continuous_toEuclideanCLM_comp
      (continuous_reducedHessian (μ := μ) hm_meas hm_bdd γ)).continuousAt

/-- Twice continuous differentiability (`C²`) of `reducedDualObj`. -/
theorem contDiff_reducedDualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (reducedDualObj μ m m₀ γ w) := by
  have h1 : ContDiff ℝ 1 (psiMap μ m m₀ γ) := by
    rw [contDiff_one_iff_fderiv]
    refine ⟨fun x ↦ (hasFDerivAt_psiMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ x).differentiableAt,
      ?_⟩
    have hf : fderiv ℝ (psiMap μ m m₀ γ) =
        fun x ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (reducedHessian μ m m₀ γ x) := by
      ext1 x; exact (hasFDerivAt_psiMap (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ x).fderiv
    rw [hf]
    exact continuous_toEuclideanCLM_comp (continuous_reducedHessian (μ := μ) hm_meas hm_bdd γ)
  have hdiff : Differentiable ℝ (reducedDualObj μ m m₀ γ w) := fun x ↦
    (hasGradientAt_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w x).differentiableAt
  have hfderiv : fderiv ℝ (reducedDualObj μ m m₀ γ w) =
      fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap
        (psiMap μ m m₀ γ x - w) := by
    ext1 x
    exact (hasGradientAt_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w x).hasFDerivAt.fderiv
  have h2 : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (reducedDualObj μ m m₀ γ w) := by
    rw [contDiff_succ_iff_fderiv]
    refine ⟨hdiff, by simp, ?_⟩
    rw [hfderiv]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap.contDiff
      |>.comp (h1.sub contDiff_const)
  have h11 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
  rwa [h11] at h2

end Calculus

/-! ### Zeroth Multiplier Reduction (Normalized Dual First-Order Condition) -/

section MultiplierReduction

/-- For a normalized moment `u` with `u₀ = 1`, any minimizer `α` of `dualObj μ m γ u`
satisfies `α₀ = ϑ(α_#)`. -/
theorem dualMin_zero_eq_theta {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (γ : ℝ) {u α : EuclideanSpace ℝ (Fin (n + 1))}
    (hu : u 0 = 1) (hmin : IsMinOn (dualObj μ m γ u) Set.univ α) :
    α 0 = thetaMap μ m m₀ (frunc α) := by
  have hfd0 := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
    (hasGradientAt_dualObj (μ := μ) hm_meas hm_bdd γ u α).hasFDerivAt
  have hgrad0 : (∫ v, Real.exp ⟪α, m v⟫ • m v ∂μ) - u + (u 0 * γ) • consVec 0 (frunc α) = 0 :=
    (InnerProductSpace.toDual ℝ _).injective (by simpa using hfd0)
  have hcoord0 : ((∫ v, Real.exp ⟪α, m v⟫ • m v ∂μ) - u +
      (u 0 * γ) • consVec 0 (frunc α)) 0 = 0 := by rw [hgrad0]; rfl
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, consVec_zero, smul_eq_mul,
    mul_zero, add_zero, hu] at hcoord0
  have hint0 : (∫ v, Real.exp ⟪α, m v⟫ • m v ∂μ) 0 =
      Real.exp (α 0 * m₀) * (m₀ * ∫ v, Real.exp ⟪frunc α, frunc (m v)⟫ ∂μ) := by
    change momentVec μ m (fun v ↦ Real.exp ⟪α, m v⟫) 0 = _
    rw [momentVec_apply (integrable_exp_inner_smul (μ := μ) hm_meas hm_bdd α) 0]
    have hpt : (fun v ↦ Real.exp ⟪α, m v⟫ * m v 0) =
        fun v ↦ (Real.exp (α 0 * m₀) * m₀) * Real.exp ⟪frunc α, frunc (m v)⟫ := by
      ext v; rw [inner_eq_head_add_frunc, hm₀_eq v, Real.exp_add]; ring
    rw [hpt, integral_const_mul]; ring
  rw [hint0, sub_eq_zero] at hcoord0
  have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd (frunc α)
  have hlog := congrArg Real.log hcoord0
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hm₀ hZ).ne', Real.log_exp,
    Real.log_mul hm₀.ne' hZ.ne', Real.log_one] at hlog
  rw [thetaMap_def]; field_simp [hm₀.ne']; linarith

end MultiplierReduction

/-! ### Convexity and Strict Convexity of Reduced and Full Dual Objectives -/

section Convexity

/-- Convexity of the log-partition function `β ↦ log ∫ exp ⟪β, frunc (m v)⟫ dμ` via
Hölder's inequality. -/
theorem convexOn_log_integral_exp_frunc {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m)) :
    ConvexOn ℝ Set.univ (fun β ↦ Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hfm : Measurable (fun v ↦ frunc (m v)) := measurable_frunc_comp hm_meas
  refine ⟨convex_univ, fun β₁ _ β₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simp [hb1]
  rcases hb.eq_or_lt with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simp [ha1]
  have hpq : a⁻¹.HolderConjugate b⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨(one_lt_inv₀ ha_pos).mpr (by linarith), by simp [hab]⟩
  have hlp : ∀ (t : ℝ) (ht : 0 < t) (β : EuclideanSpace ℝ (Fin n)),
      MemLp (fun v ↦ Real.exp (t * ⟪β, frunc (m v)⟫)) (ENNReal.ofReal t⁻¹) μ := fun t ht β ↦ by
    have hm : AEStronglyMeasurable (fun v ↦ Real.exp (t * ⟪β, frunc (m v)⟫)) μ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((innerSL ℝ β).continuous.measurable.comp hfm))).aestronglyMeasurable
    refine MemLp.of_bound hm (Real.exp (t * (‖β‖ * C))) (Eventually.of_forall fun v ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((abs_real_inner_le_norm β (frunc (m v))).trans
        (mul_le_mul_of_nonneg_left ((norm_frunc_le (m v)).trans (hC v)) (norm_nonneg β)))) ht.le)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (hlp a ha_pos β₁) (hlp b hb_pos β₂)
  have hfg : (fun v ↦ Real.exp (a * ⟪β₁, frunc (m v)⟫) * Real.exp (b * ⟪β₂, frunc (m v)⟫)) =
      fun v ↦ Real.exp ⟪a • β₁ + b • β₂, frunc (m v)⟫ := by
    ext v; simp only [← Real.exp_add, inner_add_left, inner_smul_left, RCLike.conj_to_real]
  have hfp : (fun v ↦ Real.exp (a * ⟪β₁, frunc (m v)⟫) ^ a⁻¹) =
      fun v ↦ Real.exp ⟪β₁, frunc (m v)⟫ := by
    ext v; rw [← Real.exp_mul]; congr 1; field_simp [ha_pos.ne']
  have hgq : (fun v ↦ Real.exp (b * ⟪β₂, frunc (m v)⟫) ^ b⁻¹) =
      fun v ↦ Real.exp ⟪β₂, frunc (m v)⟫ := by
    ext v; rw [← Real.exp_mul]; congr 1; field_simp [hb_pos.ne']
  rw [hfg, hfp, hgq] at hholder
  simp only [one_div, inv_inv] at hholder
  have hZ1 := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β₁
  have hZ2 := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β₂
  have hZab := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd (a • β₁ + b • β₂)
  have hlog := Real.log_le_log hZab hholder
  rwa [Real.log_mul (Real.rpow_pos_of_pos hZ1 a).ne' (Real.rpow_pos_of_pos hZ2 b).ne',
    Real.log_rpow hZ1, Real.log_rpow hZ2] at hlog

/-- Strict convexity of `reducedDualObj` when `γ > 0`. -/
theorem strictConvexOn_reducedDualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (reducedDualObj μ m m₀ γ w) := by
  have hfun : reducedDualObj μ m m₀ γ w =
      (fun β ↦ 1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) -
        ⟪β, w⟫) + (fun β ↦ (γ / 2) * ‖β‖ ^ 2) := by
    ext β; exact reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β
  rw [hfun]
  have hlog_conv : ConvexOn ℝ Set.univ
      (fun β ↦ (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ))) :=
    ((convexOn_const (Real.log m₀) convex_univ).add
      (convexOn_log_integral_exp_frunc (μ := μ) hm_meas hm_bdd)).smul (by positivity)
  have hlin_conv : ConvexOn ℝ Set.univ (fun β ↦ -⟪β, w⟫) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]; linarith⟩
  have hpart_conv : ConvexOn ℝ Set.univ
      (fun β ↦ 1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) -
        ⟪β, w⟫) := by
    convert ((convexOn_const (1 / m₀) convex_univ).add hlog_conv).add hlin_conv using 1
  exact hpart_conv.add_strictConvexOn
    (strictConvexOn_const_mul strictConvexOn_norm_sq (by positivity))

/-- Strict convexity of `reducedDualObj` at `γ = 0` under a.e. non-constancy of
`v ↦ ⟪β, frunc (m v)⟫` for every nonzero `β`. -/
theorem strictConvexOn_reducedDualObj_zero {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    (hnc : ∀ β : EuclideanSpace ℝ (Fin n), β ≠ 0 → ∀ c : ℝ, ¬ (∀ᵐ v ∂μ, ⟪β, frunc (m v)⟫ = c))
    (w : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (reducedDualObj μ m m₀ 0 w) := by
  have hlog_strict : StrictConvexOn ℝ Set.univ
      (fun β ↦ Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    set Z₁ := ∫ v, Real.exp ⟪β₁, frunc (m v)⟫ ∂μ
    set Z₂ := ∫ v, Real.exp ⟪β₂, frunc (m v)⟫ ∂μ
    have hZ1 : 0 < Z₁ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β₁
    have hZ2 : 0 < Z₂ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd β₂
    let u : V → ℝ := fun v ↦ ⟪β₁, frunc (m v)⟫ - Real.log Z₁
    let w' : V → ℝ := fun v ↦ ⟪β₂, frunc (m v)⟫ - Real.log Z₂
    let d : V → ℝ := fun v ↦
      a * Real.exp (u v) + b * Real.exp (w' v) - Real.exp (a * u v + b * w' v)
    have hpt_nn : ∀ v, 0 ≤ d v := fun v ↦ by
      have hconv := strictConvexOn_exp.convexOn.2 (mem_univ (u v)) (mem_univ (w' v))
        ha.le hb.le hab
      simp only [smul_eq_mul] at hconv; linarith
    have hu_exp : (fun v ↦ Real.exp (u v)) = fun v ↦ Z₁⁻¹ * Real.exp ⟪β₁, frunc (m v)⟫ := by
      ext v; simp [u, Real.exp_sub, Real.exp_log hZ1, div_eq_inv_mul]
    have hw_exp : (fun v ↦ Real.exp (w' v)) = fun v ↦ Z₂⁻¹ * Real.exp ⟪β₂, frunc (m v)⟫ := by
      ext v; simp [w', Real.exp_sub, Real.exp_log hZ2, div_eq_inv_mul]
    have hab_exp : (fun v ↦ Real.exp (a * u v + b * w' v)) =
        fun v ↦ (Z₁ ^ a * Z₂ ^ b)⁻¹ * Real.exp ⟪a • β₁ + b • β₂, frunc (m v)⟫ := by
      ext v
      have hlin : a * u v + b * w' v =
          ⟪a • β₁ + b • β₂, frunc (m v)⟫ - (a * Real.log Z₁ + b * Real.log Z₂) := by
        simp only [u, w', inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
      rw [hlin, Real.exp_sub, Real.exp_add, mul_comm a, mul_comm b,
        ← Real.rpow_def_of_pos hZ1, ← Real.rpow_def_of_pos hZ2, div_eq_inv_mul]
    have h1 : Integrable (fun v ↦ a * Real.exp (u v)) μ := by
      convert ((integrable_exp_inner_frunc (μ := μ) hm_meas hm_bdd β₁).const_mul Z₁⁻¹).const_mul a
        using 1; ext v; rw [congrFun hu_exp v]
    have h2 : Integrable (fun v ↦ b * Real.exp (w' v)) μ := by
      convert ((integrable_exp_inner_frunc (μ := μ) hm_meas hm_bdd β₂).const_mul Z₂⁻¹).const_mul b
        using 1; ext v; rw [congrFun hw_exp v]
    have h3 : Integrable (fun v ↦ Real.exp (a * u v + b * w' v)) μ := by
      rw [hab_exp]
      exact (integrable_exp_inner_frunc (μ := μ) hm_meas hm_bdd (a • β₁ + b • β₂)).const_mul _
    have h12 : Integrable (fun v ↦ a * Real.exp (u v) + b * Real.exp (w' v)) μ := h1.add h2
    have hd_pos : 0 < ∫ v, d v ∂μ := by
      refine lt_of_le_of_ne (integral_nonneg hpt_nn) fun h0 ↦ ?_
      have hae0 : d =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hpt_nn (h12.sub h3)).mp h0.symm
      refine hnc (β₁ - β₂) (sub_ne_zero.mpr hne) (Real.log Z₁ - Real.log Z₂) ?_
      filter_upwards [hae0] with v hv
      by_contra hne_v
      have huv : u v ≠ w' v := fun heq ↦ hne_v <| by
        rw [inner_sub_left]; linarith [show ⟪β₁, frunc (m v)⟫ - Real.log Z₁ =
          ⟪β₂, frunc (m v)⟫ - Real.log Z₂ from heq]
      have hlt := strictConvexOn_exp.2 (mem_univ (u v)) (mem_univ (w' v)) huv ha hb hab
      simp only [smul_eq_mul] at hlt
      have hd0 : d v = 0 := hv
      linarith
    have hint_d : ∫ v, d v ∂μ =
        1 - (Z₁ ^ a * Z₂ ^ b)⁻¹ * ∫ v, Real.exp ⟪a • β₁ + b • β₂, frunc (m v)⟫ ∂μ := by
      change ∫ v, (a * Real.exp (u v) + b * Real.exp (w' v) -
        Real.exp (a * u v + b * w' v)) ∂μ = _
      rw [integral_sub h12 h3, integral_add h1 h2, integral_const_mul, integral_const_mul,
        hu_exp, hw_exp, hab_exp, integral_const_mul, integral_const_mul, integral_const_mul,
        inv_mul_cancel₀ hZ1.ne', inv_mul_cancel₀ hZ2.ne']
      linarith
    have hZprod : 0 < Z₁ ^ a * Z₂ ^ b :=
      mul_pos (Real.rpow_pos_of_pos hZ1 a) (Real.rpow_pos_of_pos hZ2 b)
    have hlt_int : ∫ v, Real.exp ⟪a • β₁ + b • β₂, frunc (m v)⟫ ∂μ < Z₁ ^ a * Z₂ ^ b := by
      have hlt1 := mul_lt_mul_of_pos_left (by linarith :
        (Z₁ ^ a * Z₂ ^ b)⁻¹ * ∫ v, Real.exp ⟪a • β₁ + b • β₂, frunc (m v)⟫ ∂μ < 1) hZprod
      rwa [← mul_assoc, mul_inv_cancel₀ hZprod.ne', one_mul, mul_one] at hlt1
    have hlog := Real.log_lt_log
      (integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd (a • β₁ + b • β₂)) hlt_int
    rwa [Real.log_mul (Real.rpow_pos_of_pos hZ1 a).ne' (Real.rpow_pos_of_pos hZ2 b).ne',
      Real.log_rpow hZ1, Real.log_rpow hZ2] at hlog
  have hfun : reducedDualObj μ m m₀ 0 w =
      (fun β ↦ (1 / m₀) * Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ)) +
        (fun β ↦ 1 / m₀ + (1 / m₀) * Real.log m₀ - ⟪β, w⟫) := by
    ext β; rw [reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq 0 w β]; simp; ring
  rw [hfun]
  have hlin_conv : ConvexOn ℝ Set.univ (fun β ↦ 1 / m₀ + (1 / m₀) * Real.log m₀ - ⟪β, w⟫) :=
    ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ by
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
      have hb_eq : b = 1 - a := by linarith
      rw [hb_eq]; linarith⟩
  exact (strictConvexOn_const_mul hlog_strict (by positivity)).add_convexOn hlin_conv

/-- Strict convexity of the full partially regularized dual objective `dualObj` when
`u₀ > 0` and `γ > 0`. -/
theorem strictConvexOn_dualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    StrictConvexOn ℝ Set.univ (dualObj μ m γ u) := by
  refine ⟨convex_univ, fun α₁ _ α₂ _ hne a b ha hb hab ↦ ?_⟩
  simp only [dualObj_def, smul_eq_mul]
  have hexp_le : ∫ v, Real.exp ⟪a • α₁ + b • α₂, m v⟫ ∂μ ≤
      a * ∫ v, Real.exp ⟪α₁, m v⟫ ∂μ + b * ∫ v, Real.exp ⟪α₂, m v⟫ ∂μ := by
    have hpt : ∀ v, Real.exp ⟪a • α₁ + b • α₂, m v⟫ ≤
        a * Real.exp ⟪α₁, m v⟫ + b * Real.exp ⟪α₂, m v⟫ := fun v ↦ by
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        RCLike.conj_to_real]
      simpa [smul_eq_mul] using strictConvexOn_exp.convexOn.2
        (mem_univ ⟪α₁, m v⟫) (mem_univ ⟪α₂, m v⟫) ha.le hb.le hab
    have h1 := (integrable_exp_inner (μ := μ) hm_meas hm_bdd α₁).const_mul a
    have h2 := (integrable_exp_inner (μ := μ) hm_meas hm_bdd α₂).const_mul b
    have hsum : Integrable (fun v ↦ a * Real.exp ⟪α₁, m v⟫ + b * Real.exp ⟪α₂, m v⟫) μ :=
      h1.add h2
    have hint := integral_mono (integrable_exp_inner (μ := μ) hm_meas hm_bdd _) hsum hpt
    rwa [integral_add h1 h2, integral_const_mul, integral_const_mul] at hint
  have hlin : ⟪a • α₁ + b • α₂, u⟫ = a * ⟪α₁, u⟫ + b * ⟪α₂, u⟫ := by
    rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  have hfr_comb : frunc (a • α₁ + b • α₂) = a • frunc α₁ + b • frunc α₂ := by
    rw [frunc_add, frunc_smul, frunc_smul]
  have hc_pos : 0 < u 0 * γ / 2 := by positivity
  by_cases hfr : frunc α₁ = frunc α₂
  · have h0_ne : α₁ 0 ≠ α₂ 0 := fun h0 ↦ hne <| by
      rw [← consVec_head_frunc α₁, ← consVec_head_frunc α₂, h0, hfr]
    have hfactor : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        ∫ v, Real.exp ⟪α, m v⟫ ∂μ =
          Real.exp (α 0 * m₀) * ∫ v, Real.exp ⟪frunc α, frunc (m v)⟫ ∂μ := fun α ↦ by
      have hpt : (fun v ↦ Real.exp ⟪α, m v⟫) =
          fun v ↦ Real.exp (α 0 * m₀) * Real.exp ⟪frunc α, frunc (m v)⟫ := by
        ext v; rw [inner_eq_head_add_frunc, hm₀_eq v, Real.exp_add]
      rw [hpt, integral_const_mul]
    have hfr_ab : frunc (a • α₁ + b • α₂) = frunc α₁ := by
      rw [hfr_comb, ← hfr, ← add_smul, hab, one_smul]
    have hZ := integral_exp_inner_frunc_pos (μ := μ) hm_meas hm_bdd (frunc α₁)
    have hexp_lt : ∫ v, Real.exp ⟪a • α₁ + b • α₂, m v⟫ ∂μ <
        a * ∫ v, Real.exp ⟪α₁, m v⟫ ∂μ + b * ∫ v, Real.exp ⟪α₂, m v⟫ ∂μ := by
      rw [hfactor (a • α₁ + b • α₂), hfactor α₁, hfactor α₂, hfr_ab, ← hfr]
      have h0_ab : (a • α₁ + b • α₂) 0 * m₀ = a * (α₁ 0 * m₀) + b * (α₂ 0 * m₀) := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [h0_ab]
      have hsc := strictConvexOn_exp.2 (mem_univ (α₁ 0 * m₀)) (mem_univ (α₂ 0 * m₀))
        (fun h ↦ h0_ne (mul_right_cancel₀ hm₀.ne' h)) ha hb hab
      simp only [smul_eq_mul] at hsc; nlinarith
    rw [hlin, hfr_ab, ← hfr]
    have hq_eq : a * (u 0 * γ / 2 * ‖frunc α₁‖ ^ 2) + b * (u 0 * γ / 2 * ‖frunc α₁‖ ^ 2) =
        u 0 * γ / 2 * ‖frunc α₁‖ ^ 2 := by
      rw [← add_mul, hab, one_mul]
    linarith
  · have hquad_lt : ‖frunc (a • α₁ + b • α₂)‖ ^ 2 <
        a * ‖frunc α₁‖ ^ 2 + b * ‖frunc α₂‖ ^ 2 := by
      rw [hfr_comb]
      simpa [smul_eq_mul] using strictConvexOn_norm_sq.2
        (mem_univ (frunc α₁)) (mem_univ (frunc α₂)) hfr ha hb hab
    rw [hlin]; nlinarith

end Convexity

/-! ### Existence and Uniqueness of Minimizers, Entropies, and Strong Duality -/

section MinimizersAndDuality

private theorem exists_radius_reducedDualObj_gt {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ R : ℝ, 0 < R ∧ ∀ β : EuclideanSpace ℝ (Fin n),
      R < ‖β‖ → reducedDualObj μ m m₀ γ w 0 < reducedDualObj μ m m₀ γ w β := by
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  have hμ_pos := measure_real_univ_pos μ
  set A : ℝ := 1 / m₀ + (1 / m₀) * (Real.log m₀ + Real.log (μ.real Set.univ))
  set B : ℝ := C / m₀ + ‖w‖
  set R : ℝ := max 1 ((2 / γ) * (B + |reducedDualObj μ m m₀ γ w 0 - A| + 1))
  refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun β hβ ↦ ?_⟩
  have hlog : -(‖β‖ * C) + Real.log (μ.real Set.univ) ≤
      Real.log (∫ v, Real.exp ⟪β, frunc (m v)⟫ ∂μ) := by
    have h := Real.log_le_log (mul_pos (Real.exp_pos _) hμ_pos)
      (exp_neg_mul_le_integral_exp_inner_frunc (μ := μ) hm_meas hm_bdd hC β)
    rwa [Real.log_mul (Real.exp_pos _).ne' hμ_pos.ne', Real.log_exp] at h
  have hinner : ⟪β, w⟫ ≤ ‖β‖ * ‖w‖ := (le_abs_self _).trans (abs_real_inner_le_norm β w)
  have hquad : A - B * ‖β‖ + (γ / 2) * ‖β‖ ^ 2 ≤ reducedDualObj μ m m₀ γ w β := by
    rw [reducedDualObj_eq (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β]
    have hmul := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ 1 / m₀)
    have halg : 1 / m₀ * (-(‖β‖ * C) + Real.log (μ.real Set.univ)) =
        -(C / m₀) * ‖β‖ + (1 / m₀) * Real.log (μ.real Set.univ) := by ring
    dsimp only [A, B]; nlinarith
  have hβ1 : 1 < ‖β‖ := lt_of_le_of_lt (le_max_left _ _) hβ
  have hβ2 : (2 / γ) * (B + |reducedDualObj μ m m₀ γ w 0 - A| + 1) < ‖β‖ :=
    lt_of_le_of_lt (le_max_right _ _) hβ
  have hγβ : B + |reducedDualObj μ m m₀ γ w 0 - A| + 1 < (γ / 2) * ‖β‖ := by
    have hmul := mul_lt_mul_of_pos_left hβ2 (by positivity : 0 < γ / 2)
    have hcancel : (γ / 2) * ((2 / γ) * (B + |reducedDualObj μ m m₀ γ w 0 - A| + 1)) =
        B + |reducedDualObj μ m m₀ γ w 0 - A| + 1 := by field_simp [hγ.ne']
    linarith
  have hpos : 0 < (γ / 2) * ‖β‖ - B := by
    linarith [abs_nonneg (reducedDualObj μ m m₀ γ w 0 - A)]
  have h1 : |reducedDualObj μ m m₀ γ w 0 - A| + 1 < ((γ / 2) * ‖β‖ - B) * ‖β‖ := by nlinarith
  linarith [le_abs_self (reducedDualObj μ m m₀ γ w 0 - A)]

/-- Existence and uniqueness of the global minimizer of `reducedDualObj` when `γ > 0`. -/
theorem existsUnique_isMinOn_reducedDualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    ∃! β, IsMinOn (reducedDualObj μ m m₀ γ w) Set.univ β := by
  obtain ⟨R, hR_pos, hR⟩ := exists_radius_reducedDualObj_gt (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w
  have hcont : Continuous (reducedDualObj μ m m₀ γ w) :=
    continuous_iff_continuousAt.mpr fun β ↦
      (hasGradientAt_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w β).continuousAt
  obtain ⟨β₀, _, hβ₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hcont.continuousOn
  have hmin : IsMinOn (reducedDualObj μ m m₀ γ w) Set.univ β₀ := fun β _ ↦ by
    by_cases hle : ‖β‖ ≤ R
    · exact hβ₀ (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
    · push Not at hle
      exact (hβ₀ (Metric.mem_closedBall_self hR_pos.le)).trans (hR β hle).le
  exact ⟨β₀, hmin, fun β hβ ↦ eq_of_strictConvexOn_isMinOn
    (strictConvexOn_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w) hβ hmin⟩

/-- Unique global minimizer of the reduced dual objective `reducedDualObj`. -/
noncomputable def reducedDualMin (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Classical.epsilon (fun β ↦ IsMinOn (reducedDualObj μ m m₀ γ w) Set.univ β)

/-- `reducedDualMin` attains the global minimum of `reducedDualObj`. -/
theorem reducedDualMin_spec {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (reducedDualObj μ m m₀ γ w) Set.univ (reducedDualMin μ m m₀ γ w) :=
  Classical.epsilon_spec
    (existsUnique_isMinOn_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).exists

/-- Any global minimizer of `reducedDualObj` equals `reducedDualMin`. -/
theorem reducedDualMin_unique {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w β : EuclideanSpace ℝ (Fin n))
    (hβ : IsMinOn (reducedDualObj μ m m₀ γ w) Set.univ β) :
    β = reducedDualMin μ m m₀ γ w :=
  eq_of_strictConvexOn_isMinOn
    (strictConvexOn_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w)
    hβ (reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w)

/-- First-order optimality of `reducedDualMin`: `ψ^γ(β_w^γ) = w`. -/
theorem psiMap_reducedDualMin {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) (w : EuclideanSpace ℝ (Fin n)) :
    psiMap μ m m₀ γ (reducedDualMin μ m m₀ γ w) = w := by
  have hfd0 := ((reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ w).isLocalMin
    Filter.univ_mem).hasFDerivAt_eq_zero
    (hasGradientAt_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ w _).hasFDerivAt
  exact sub_eq_zero.mp ((InnerProductSpace.toDual ℝ _).injective (by simpa using hfd0))

private theorem isMinOn_dualObj_normalized_consVec {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 = 1) :
    IsMinOn (dualObj μ m γ u) Set.univ
      (consVec (thetaMap μ m m₀ (reducedDualMin μ m m₀ γ (frunc u)))
        (reducedDualMin μ m m₀ γ (frunc u))) := by
  intro α _
  have hu_eq : u = consVec 1 (frunc u) := by conv_lhs => rw [← consVec_head_frunc u, hu]
  rw [hu_eq]
  simp only [frunc_consVec]
  rw [← reducedDualObj_def]
  have hβ_min : reducedDualObj μ m m₀ γ (frunc u) (reducedDualMin μ m m₀ γ (frunc u)) ≤
      reducedDualObj μ m m₀ γ (frunc u) (frunc α) :=
    reducedDualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ (frunc u) (mem_univ (frunc α))
  have hdiff := dualObj_consVec_sub_reducedDualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq γ
    (frunc u) (α 0) (frunc α)
  rw [consVec_head_frunc] at hdiff
  have hexp_nn : 0 ≤ Real.exp (m₀ * (α 0 - thetaMap μ m m₀ (frunc α))) - 1 -
      m₀ * (α 0 - thetaMap μ m m₀ (frunc α)) := by
    linarith [Real.add_one_le_exp (m₀ * (α 0 - thetaMap μ m m₀ (frunc α)))]
  have hmul : 0 ≤ m₀⁻¹ * (Real.exp (m₀ * (α 0 - thetaMap μ m m₀ (frunc α))) - 1 -
      m₀ * (α 0 - thetaMap μ m m₀ (frunc α))) := mul_nonneg (inv_nonneg.mpr hm₀.le) hexp_nn
  change _ ≤ _
  linarith

/-- Existence and uniqueness of the global minimizer of `dualObj` when `u₀ > 0` and `γ > 0`. -/
theorem existsUnique_isMinOn_dualObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    ∃! α, IsMinOn (dualObj μ m γ u) Set.univ α := by
  let βstar := reducedDualMin μ m m₀ γ (frunc (normalizeVec u))
  let αbar := consVec (thetaMap μ m m₀ βstar) βstar
  have hmin_bar : IsMinOn (dualObj μ m γ (normalizeVec u)) Set.univ αbar :=
    isMinOn_dualObj_normalized_consVec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ
      (normalizeVec_zero_coord hu.ne')
  let shift := consVec (Real.log (u 0) / m₀) (0 : EuclideanSpace ℝ (Fin n))
  have hmin : IsMinOn (dualObj μ m γ u) Set.univ (αbar + shift) := fun α _ ↦ by
    have h1 : dualObj μ m γ u (αbar + shift) =
        u 0 * dualObj μ m γ (normalizeVec u) αbar - u 0 * (Real.log (u 0) / m₀) :=
      dualObj_scaling (μ := μ) hm₀ hm₀_eq γ hu αbar
    have h2 : dualObj μ m γ u α =
        u 0 * dualObj μ m γ (normalizeVec u) (α - shift) - u 0 * (Real.log (u 0) / m₀) := by
      simpa [shift] using dualObj_scaling (μ := μ) hm₀ hm₀_eq γ hu (α - shift)
    have hbar : dualObj μ m γ (normalizeVec u) αbar ≤
        dualObj μ m γ (normalizeVec u) (α - shift) := hmin_bar (mem_univ (α - shift))
    have hmul := mul_le_mul_of_nonneg_left hbar hu.le
    change dualObj μ m γ u (αbar + shift) ≤ dualObj μ m γ u α
    linarith
  exact ⟨αbar + shift, hmin, fun α hα ↦ eq_of_strictConvexOn_isMinOn
    (strictConvexOn_dualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu) hα hmin⟩

/-- Unique global minimizer of the partially regularized dual objective `dualObj`. -/
noncomputable def dualMin (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  Classical.epsilon (fun α ↦ IsMinOn (dualObj μ m γ u) Set.univ α)

/-- `dualMin` attains the global minimum of `dualObj`. -/
theorem dualMin_spec {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    IsMinOn (dualObj μ m γ u) Set.univ (dualMin μ m γ u) :=
  Classical.epsilon_spec
    (existsUnique_isMinOn_dualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu).exists

/-- Any global minimizer of `dualObj` equals `dualMin`. -/
theorem dualMin_unique {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u α : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    (hα : IsMinOn (dualObj μ m γ u) Set.univ α) :
    α = dualMin μ m γ u :=
  eq_of_strictConvexOn_isMinOn
    (strictConvexOn_dualObj (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu)
    hα (dualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu)

/-- First-order optimality condition for `dualMin`. -/
theorem momentVec_exp_dualMin_add {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    momentVec μ m (fun v ↦ Real.exp ⟪dualMin μ m γ u, m v⟫) +
      (u 0 * γ) • consVec 0 (frunc (dualMin μ m γ u)) = u := by
  have hfd0 := ((dualMin_spec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu).isLocalMin
    Filter.univ_mem).hasFDerivAt_eq_zero
    (hasGradientAt_dualObj (μ := μ) hm_meas hm_bdd γ u (dualMin μ m γ u)).hasFDerivAt
  have hgrad0 : (∫ v, Real.exp ⟪dualMin μ m γ u, m v⟫ • m v ∂μ) - u +
      (u 0 * γ) • consVec 0 (frunc (dualMin μ m γ u)) = 0 :=
    (InnerProductSpace.toDual ℝ _).injective (by simpa using hfd0)
  rw [sub_add_eq_add_sub, sub_eq_zero] at hgrad0
  exact hgrad0

/-- Reduced partially regularized entropy
`\hat{h}^\gamma(w) = -\hat{\phi}^\gamma(\beta_w^\gamma; w)`. -/
noncomputable def reducedEntropy (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (m₀ γ : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -reducedDualObj μ m m₀ γ w (reducedDualMin μ m m₀ γ w)

/-- Partially regularized entropy `h^\gamma(u) = -\phi^\gamma(\alpha_u^\gamma; u)`. -/
noncomputable def partRegEntropy (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  -dualObj μ m γ u (dualMin μ m γ u)

/-- Primal optimal exponential ansatz
`\widetilde{f}_u^\gamma(v) = \exp(\alpha_u^\gamma \cdot m(v))`. -/
noncomputable def primalAnsatz (μ : Measure V)
    (m : V → EuclideanSpace ℝ (Fin (n + 1))) (γ : ℝ)
    (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) : ℝ :=
  Real.exp ⟪dualMin μ m γ u, m v⟫

theorem reducedEntropy_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (m₀ γ : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    reducedEntropy μ m m₀ γ w = -reducedDualObj μ m m₀ γ w (reducedDualMin μ m m₀ γ w) := rfl

theorem partRegEntropy_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    partRegEntropy μ m γ u = -dualObj μ m γ u (dualMin μ m γ u) := rfl

theorem primalAnsatz_def (μ : Measure V) (m : V → EuclideanSpace ℝ (Fin (n + 1)))
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) (v : V) :
    primalAnsatz μ m γ u v = Real.exp ⟪dualMin μ m γ u, m v⟫ := rfl

/-- The primal exponential ansatz is an admissible kinetic density. -/
theorem primalAnsatz_admissible {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    (γ : ℝ) (u : EuclideanSpace ℝ (Fin (n + 1))) :
    IsAdmissibleDensity μ m (primalAnsatz μ m γ u) := by
  set α := dualMin μ m γ u
  obtain ⟨C, _, hC⟩ := exists_nonneg_norm_bound hm_bdd
  refine ⟨fun _ ↦ (Real.exp_pos _).le, integrable_exp_inner_smul (μ := μ) hm_meas hm_bdd α, ?_⟩
  have hfun : (fun v ↦ mbEntropy (primalAnsatz μ m γ u v)) =
      fun v ↦ Real.exp ⟪α, m v⟫ * ⟪α, m v⟫ - Real.exp ⟪α, m v⟫ := by
    ext v; simp [primalAnsatz_def, mbEntropy_def, Real.log_exp, α]
  rw [hfun]
  have hmeas : Measurable (fun v ↦ Real.exp ⟪α, m v⟫ * ⟪α, m v⟫) :=
    (Real.continuous_exp.measurable.comp ((innerSL ℝ α).continuous.measurable.comp hm_meas)).mul
      ((innerSL ℝ α).continuous.measurable.comp hm_meas)
  have hprod : Integrable (fun v ↦ Real.exp ⟪α, m v⟫ * ⟪α, m v⟫) μ := by
    refine (integrable_const (Real.exp (‖α‖ * C) * (‖α‖ * C))).mono'
      hmeas.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    have habs : |⟪α, m v⟫| ≤ ‖α‖ * C :=
      (abs_real_inner_le_norm α (m v)).trans (mul_le_mul_of_nonneg_left (hC v) (norm_nonneg α))
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans habs)) habs (abs_nonneg _)
      (Real.exp_pos _).le
  exact hprod.sub (integrable_exp_inner (μ := μ) hm_meas hm_bdd α)

/-- The primal exponential ansatz preserves the zeroth moment `u₀`. -/
theorem momentVec_primalAnsatz_zero {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    momentVec μ m (primalAnsatz μ m γ u) 0 = u 0 := by
  have hfooc := momentVec_exp_dualMin_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  change momentVec μ m (primalAnsatz μ m γ u) + _ = u at hfooc
  have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x 0) hfooc
  simpa [PiLp.add_apply, PiLp.smul_apply, consVec_zero] using h0

private theorem inner_momentVec {μ : Measure V} {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    {g : V → ℝ} (hg : Integrable (fun v ↦ g v • m v) μ) (α : EuclideanSpace ℝ (Fin (n + 1))) :
    ∫ v, g v * ⟪α, m v⟫ ∂μ = ⟪α, momentVec μ m g⟫ := by
  have hcomm : ∫ v, (innerSL ℝ α) (g v • m v) ∂μ = (innerSL ℝ α) (momentVec μ m g) :=
    ContinuousLinearMap.integral_comp_comm (innerSL ℝ α) hg
  simpa only [innerSL_apply_apply, inner_smul_right] using hcomm

/-- Weak duality: for every admissible density `g` matching the zeroth moment `u₀` and every
multiplier `α`, `-dualObj μ m γ u α ≤ primalObj μ m γ u g`. -/
theorem primalObj_ge_neg_dualObj {μ : Measure V} [IsFiniteMeasure μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0)
    {g : V → ℝ} (hg : IsAdmissibleDensity μ m g) (h0 : momentVec μ m g 0 = u 0)
    (α : EuclideanSpace ℝ (Fin (n + 1))) :
    -dualObj μ m γ u α ≤ primalObj μ m γ u g := by
  have hint_g : Integrable (fun v ↦ g v * ⟪α, m v⟫) μ := by
    convert (innerSL ℝ α).integrable_comp hg.2.1 using 1; ext v; simp
  have hinner_int := inner_momentVec hg.2.1 α
  have hfy : ⟪α, momentVec μ m g⟫ ≤
      (∫ v, mbEntropy (g v) ∂μ) + (∫ v, Real.exp ⟪α, m v⟫ ∂μ) := by
    rw [← hinner_int, ← integral_add hg.2.2 (integrable_exp_inner (μ := μ) hm_meas hm_bdd α)]
    exact integral_mono hint_g (hg.2.2.add (integrable_exp_inner (μ := μ) hm_meas hm_bdd α))
      fun v ↦ mbEntropy_add_mbDual_ge (hg.1 v) ⟪α, m v⟫
  have hdiff : ⟪α, momentVec μ m g⟫ - ⟪α, u⟫ = ⟪frunc α, fruncMomentVec μ m g - frunc u⟫ := by
    rw [inner_eq_head_add_frunc α _, inner_eq_head_add_frunc α u, h0, frunc_momentVec hg.2.1,
      inner_sub_right]; ring
  have hc : 0 < u 0 * γ := mul_pos hu hγ
  have hsq : 0 ≤ (1 / (2 * (u 0 * γ))) *
      ‖fruncMomentVec μ m g - frunc u + (u 0 * γ) • frunc α‖ ^ 2 := by positivity
  have hexpand := quad_sq_expand hc (fruncMomentVec μ m g - frunc u) (frunc α)
  rw [primalObj_def, dualObj_def, show 1 / (2 * u 0 * γ) = 1 / (2 * (u 0 * γ)) by ring]
  linarith

/-- Strong duality attainment: `primalObj` evaluated at `primalAnsatz` equals `partRegEntropy`. -/
theorem primalObj_primalAnsatz_eq_partRegEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    primalObj μ m γ u (primalAnsatz μ m γ u) = partRegEntropy μ m γ u := by
  set α := dualMin μ m γ u; set g := primalAnsatz μ m γ u
  have hg := primalAnsatz_admissible (μ := μ) hm_meas hm_bdd γ u
  have h0 := momentVec_primalAnsatz_zero (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  have hfooc : momentVec μ m g + (u 0 * γ) • consVec 0 (frunc α) = u :=
    momentVec_exp_dualMin_add (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu
  have hinner_int := inner_momentVec hg.2.1 α
  have hfy_eq : (∫ v, mbEntropy (g v) ∂μ) + (∫ v, Real.exp ⟪α, m v⟫ ∂μ) =
      ⟪α, momentVec μ m g⟫ := by
    rw [← hinner_int, ← integral_add hg.2.2 (integrable_exp_inner (μ := μ) hm_meas hm_bdd α)]
    congr 1; ext v; exact mbEntropy_exp_add_mbDual ⟪α, m v⟫
  have hdiff : ⟪α, momentVec μ m g⟫ - ⟪α, u⟫ = ⟪frunc α, fruncMomentVec μ m g - frunc u⟫ := by
    rw [inner_eq_head_add_frunc α _, inner_eq_head_add_frunc α u, h0, frunc_momentVec hg.2.1,
      inner_sub_right]; ring
  have hfr_fooc : fruncMomentVec μ m g - frunc u + (u 0 * γ) • frunc α = 0 := by
    have hfr := congrArg frunc hfooc
    rw [frunc_add, frunc_smul, frunc_consVec, frunc_momentVec hg.2.1] at hfr
    simpa [sub_add_eq_add_sub, add_sub_assoc] using congrArg (fun v ↦ v - frunc u) hfr
  have hc : 0 < u 0 * γ := mul_pos hu hγ
  have hzero_sq : (1 / (2 * (u 0 * γ))) *
      ‖fruncMomentVec μ m g - frunc u + (u 0 * γ) • frunc α‖ ^ 2 = 0 := by
    rw [hfr_fooc, norm_zero, zero_pow two_ne_zero, mul_zero]
  have hexpand := quad_sq_expand hc (fruncMomentVec μ m g - frunc u) (frunc α)
  rw [partRegEntropy_def, primalObj_def, dualObj_def,
    show 1 / (2 * u 0 * γ) = 1 / (2 * (u 0 * γ)) by ring]
  linarith

/-- Strong duality: the partially regularized entropy `partRegEntropy` equals the infimum of the
primal objective over all admissible densities matching `u₀`. -/
theorem partRegEntropy_eq_sInf_primalObj {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : 0 < u 0) :
    partRegEntropy μ m γ u =
      sInf (primalObj μ m γ u ''
        {g | IsAdmissibleDensity μ m g ∧ momentVec μ m g 0 = u 0}) := by
  symm
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · exact ⟨primalAnsatz μ m γ u,
      ⟨primalAnsatz_admissible (μ := μ) hm_meas hm_bdd γ u,
        momentVec_primalAnsatz_zero (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu⟩,
      primalObj_primalAnsatz_eq_partRegEntropy (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu⟩
  · rintro _ ⟨g, ⟨hg, h0⟩, rfl⟩
    rw [partRegEntropy_def]
    exact primalObj_ge_neg_dualObj (μ := μ) hm_meas hm_bdd hγ hu hg h0 (dualMin μ m γ u)

end MinimizersAndDuality

/-! ### Equivalence of Normalized Dual and Reduced Dual Minimizers -/

section ReducedDualEquivalence

/-- For a normalized moment `u` (`u₀ = 1`) and `γ > 0`, the full dual minimizer is reconstructed
from the reduced dual minimizer by `[ϑ(β_{u_#}^γ), (β_{u_#}^γ)ᵀ]ᵀ`. -/
theorem dualMin_normalized_eq_consVec {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 = 1) :
    dualMin μ m γ u =
      consVec (thetaMap μ m m₀ (reducedDualMin μ m m₀ γ (frunc u)))
        (reducedDualMin μ m m₀ γ (frunc u)) :=
  (dualMin_unique (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ (by linarith)
    (isMinOn_dualObj_normalized_consVec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu)).symm

/-- For a normalized moment `u` (`u₀ = 1`) and `γ > 0`, the optimal values of the full and
reduced dual objectives coincide. -/
theorem dualObj_min_eq_reducedDualObj_min {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 = 1) :
    dualObj μ m γ u (dualMin μ m γ u) =
      reducedDualObj μ m m₀ γ (frunc u) (reducedDualMin μ m m₀ γ (frunc u)) := by
  rw [dualMin_normalized_eq_consVec (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu, reducedDualObj_def]
  conv_lhs => rw [← consVec_head_frunc u, hu]
  simp only [frunc_consVec]

/-- For a normalized moment `u` (`u₀ = 1`) and `γ > 0`, the partially regularized entropy equals
the reduced entropy. -/
theorem partRegEntropy_normalized_eq_reducedEntropy {μ : Measure V} [IsFiniteMeasure μ] [NeZero μ]
    {m : V → EuclideanSpace ℝ (Fin (n + 1))}
    (hm_meas : Measurable m) (hm_bdd : Bornology.IsBounded (Set.range m))
    {m₀ : ℝ} (hm₀ : 0 < m₀) (hm₀_eq : ∀ v, m v 0 = m₀)
    {γ : ℝ} (hγ : 0 < γ) {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u 0 = 1) :
    partRegEntropy μ m γ u = reducedEntropy μ m m₀ γ (frunc u) := by
  rw [partRegEntropy_def, reducedEntropy_def,
    dualObj_min_eq_reducedDualObj_min (μ := μ) hm_meas hm_bdd hm₀ hm₀_eq hγ hu]

end ReducedDualEquivalence

end Papers.arxiv_2404_14312
