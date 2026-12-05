module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Quadratic Stochastic Gradient Descent Definitions and Appendix Calculus

Core definitions for quadratic stochastic gradient descent (`sgdQuadLoss`, `sgdPopLoss`,
`sgdStepLoss`, `sgdQuadGrad`, `sgdIter`) and deterministic calculus, integrability, and
finite-dimensional minimizer existence lemmas from Section 2.2 and Appendix A (`\label{sgd_proof}`)
of Erhan Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field
Control*, `arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- **Quadratic SGD definitions**: `sgdQuadLoss`, `sgdQuadLoss_def`, `sgdQuadLoss_apply`,
  `sgdQuadLoss_nonneg`, `sgdPopLoss`, `sgdPopLoss_def`, `sgdPopLoss_nonneg`, `sgdStepLoss`,
  `sgdStepLoss_def`, `sgdQuadGrad`, `sgdQuadGrad_def`, `sgdQuadGrad_apply`, `sgdIter`,
  `sgdIter_def`, `sgdIter_zero`, `sgdIter_succ`.
- **Calculus and integrability**: `grad_sgdQuadLoss`, `sgd_hessian_quad_eq`,
  `sgdQuadLoss_sub_eq`, `sgdQuadLoss_convex_le`, `measurable_inner_const`,
  `integrable_sgdQuadLoss`, `integrable_inner_sq`, `integrable_sgdQuadGrad`,
  `sgdPopLoss_sub_eq`, `continuous_sgdPopLoss`.
- **Finite-dimensional minimization**: `finite_dim_quad_argmin_exists`, `sgdPopLoss_sub_min_eq`.

## Source correspondence

Corresponds to `decentralized_mean_field_JMLR_final.tex`:
- Section 2.2 (`\label{sgd}`): `sgdQuadLoss`, `sgdPopLoss`, `sgdStepLoss`, `sgdQuadGrad`,
  `sgdIter`.
- Appendix A (`\label{sgd_proof}`): `grad_sgdQuadLoss`, `sgd_hessian_quad_eq`,
  `sgdQuadLoss_sub_eq`, `sgdQuadLoss_convex_le`, `sgdPopLoss_sub_eq`, `continuous_sgdPopLoss`,
  `finite_dim_quad_argmin_exists`, `sgdPopLoss_sub_min_eq`.

## Formalization notes

None in this definitions and deterministic calculus module; see companion convergence modules and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory Set
open scoped InnerProductSpace

section QuadraticSGDDefs

variable {S Ω : Type*} {d : ℕ}

/-- Pointwise quadratic loss `g(s, v) = (⟪k s, v⟫_ℝ - h s) ^ 2` for linear regression. -/
def sgdQuadLoss (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (⟪k s, v⟫_ℝ - h s) ^ 2

/-- Definitional unfolding of `sgdQuadLoss`. -/
theorem sgdQuadLoss_def (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    sgdQuadLoss k h s v = (⟪k s, v⟫_ℝ - h s) ^ 2 := by rfl

/-- Evaluation lemma for `sgdQuadLoss`. -/
@[simp, grind =]
theorem sgdQuadLoss_apply (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    sgdQuadLoss k h s v = (⟪k s, v⟫_ℝ - h s) ^ 2 := by rfl

/-- Nonnegativity of `sgdQuadLoss`. -/
theorem sgdQuadLoss_nonneg (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sgdQuadLoss k h s v := by
  rw [sgdQuadLoss_apply]
  exact sq_nonneg _

/-- Population quadratic loss `G(v) = ∫ s, g(s, v) ∂π`. -/
def sgdPopLoss [MeasurableSpace S] (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ)
    (π : Measure S) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ s, sgdQuadLoss k h s v ∂π

/-- Definitional unfolding of `sgdPopLoss`. -/
theorem sgdPopLoss_def [MeasurableSpace S] (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ)
    (π : Measure S) (v : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss k h π v = ∫ s, sgdQuadLoss k h s v ∂π := by rfl

/-- Nonnegativity of `sgdPopLoss`. -/
theorem sgdPopLoss_nonneg [MeasurableSpace S] (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ)
    (π : Measure S) (v : EuclideanSpace ℝ (Fin d)) :
    0 ≤ sgdPopLoss k h π v := by
  rw [sgdPopLoss_def]
  exact integral_nonneg fun s ↦ sgdQuadLoss_nonneg k h s v

/-- Expected quadratic loss at time `t`: `G_t(v) = ∫ ω, g(S t ω, v) ∂P`. -/
def sgdStepLoss [MeasurableSpace Ω] (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ)
    (P : Measure Ω) (S_proc : ℕ → Ω → S) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ ω, sgdQuadLoss k h (S_proc t ω) v ∂P

/-- Definitional unfolding of `sgdStepLoss`. -/
theorem sgdStepLoss_def [MeasurableSpace Ω] (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ)
    (P : Measure Ω) (S_proc : ℕ → Ω → S) (t : ℕ) (v : EuclideanSpace ℝ (Fin d)) :
    sgdStepLoss k h P S_proc t v = ∫ ω, sgdQuadLoss k h (S_proc t ω) v ∂P := by rfl

/-- Gradient vector `∇_v g(s, v) = (2 * (⟪k s, v⟫_ℝ - h s)) • k s` of `sgdQuadLoss`. -/
def sgdQuadGrad (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (2 * (⟪k s, v⟫_ℝ - h s)) • k s

/-- Definitional unfolding of `sgdQuadGrad`. -/
theorem sgdQuadGrad_def (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    sgdQuadGrad k h s v = (2 * (⟪k s, v⟫_ℝ - h s)) • k s := by rfl

/-- Evaluation lemma for `sgdQuadGrad`. -/
@[simp, grind =]
theorem sgdQuadGrad_apply (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    sgdQuadGrad k h s v = (2 * (⟪k s, v⟫_ℝ - h s)) • k s := by rfl

/-- Stochastic gradient descent iterate sequence
`v_{t+1} = v_t - α_t • (2 * (⟪k (S_t), v_t⟫_ℝ - h (S_t)) • k (S_t))`. -/
def sgdIter (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (α : ℕ → ℝ)
    (S_proc : ℕ → Ω → S) (v₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, _ => v₀
  | t + 1, ω =>
    let v := sgdIter k h α S_proc v₀ t ω
    v - α t • ((2 * (⟪k (S_proc t ω), v⟫_ℝ - h (S_proc t ω))) • k (S_proc t ω))

/-- Definitional characterization of `sgdIter`. -/
theorem sgdIter_def (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (α : ℕ → ℝ)
    (S_proc : ℕ → Ω → S) (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    sgdIter k h α S_proc v₀ t ω =
      match t with
      | 0 => v₀
      | m + 1 =>
        let v := sgdIter k h α S_proc v₀ m ω
        v - α m • ((2 * (⟪k (S_proc m ω), v⟫_ℝ - h (S_proc m ω))) • k (S_proc m ω)) := by
  cases t <;> rfl

/-- Initial value of `sgdIter` at `t = 0`. -/
@[simp, grind =]
theorem sgdIter_zero (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (α : ℕ → ℝ)
    (S_proc : ℕ → Ω → S) (v₀ : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    sgdIter k h α S_proc v₀ 0 ω = v₀ := by rfl

/-- One-step recursion for `sgdIter`. -/
@[simp, grind =]
theorem sgdIter_succ (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (α : ℕ → ℝ)
    (S_proc : ℕ → Ω → S) (v₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    sgdIter k h α S_proc v₀ (t + 1) ω =
      sgdIter k h α S_proc v₀ t ω -
        α t • ((2 * (⟪k (S_proc t ω), sgdIter k h α S_proc v₀ t ω⟫_ℝ - h (S_proc t ω))) •
          k (S_proc t ω)) := by rfl

end QuadraticSGDDefs

section AppendixALemmas

variable {S : Type*} {d : ℕ}

/-- Exact Fréchet derivative of `v ↦ sgdQuadLoss k h s v` at `v`. -/
theorem grad_sgdQuadLoss (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (sgdQuadLoss k h s) (innerSL ℝ (sgdQuadGrad k h s v)) v := by
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪k s, w⟫_ℝ - h s)
      (innerSL ℝ (k s)) v :=
    ((innerSL ℝ (k s)).hasFDerivAt).sub_const (h s)
  have hsq := hlin.pow 2
  have hder : (2 • (⟪k s, v⟫_ℝ - h s) ^ (2 - 1)) • innerSL ℝ (k s) =
      innerSL ℝ (sgdQuadGrad k h s v) := by
    ext u
    simp [sgdQuadGrad_apply]
  rwa [hder] at hsq

/-- Exact second Fréchet derivative (Hessian) of `sgdQuadLoss` at `v`, realized as the derivative
of `sgdQuadGrad k h s`. -/
theorem sgd_hessian_quad_eq (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (v : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (sgdQuadGrad k h s)
      (ContinuousLinearMap.smulRight ((2 : ℝ) • innerSL ℝ (k s)) (k s)) v := by
  have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ 2 * (⟪k s, w⟫_ℝ - h s))
      ((2 : ℝ) • innerSL ℝ (k s)) v := by
    have hin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ⟪k s, w⟫_ℝ)
        (innerSL ℝ (k s)) v := (innerSL ℝ (k s)).hasFDerivAt
    simpa [smul_eq_mul] using (hin.sub_const (h s)).const_mul 2
  exact hlin.smul_const (k s)

/-- Exact quadratic Taylor identity for `sgdQuadLoss k h s`. -/
theorem sgdQuadLoss_sub_eq (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (u v : EuclideanSpace ℝ (Fin d)) :
    sgdQuadLoss k h s u - sgdQuadLoss k h s v =
      ⟪sgdQuadGrad k h s v, u - v⟫_ℝ + ⟪k s, u - v⟫_ℝ ^ 2 := by
  simp only [sgdQuadLoss_apply, sgdQuadGrad_apply, inner_smul_left, inner_sub_right,
    conj_trivial]
  ring

/-- Convexity lower bound `g(s, u) - g(s, v) ≥ ⟪∇ g(s, v), u - v⟫_ℝ`. -/
theorem sgdQuadLoss_convex_le (k : S → EuclideanSpace ℝ (Fin d)) (h : S → ℝ) (s : S)
    (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪sgdQuadGrad k h s v, u - v⟫_ℝ ≤ sgdQuadLoss k h s u - sgdQuadLoss k h s v := by
  rw [sgdQuadLoss_sub_eq]
  linarith [sq_nonneg ⟪k s, u - v⟫_ℝ]

/-- Measurability of `s ↦ ⟪k s, v⟫_ℝ` for a measurable feature map `k` into a second-countable
real inner product space. -/
theorem measurable_inner_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [MeasurableSpace S] {k : S → E} (hk : Measurable k) (v : E) :
    Measurable (fun s ↦ ⟪k s, v⟫_ℝ) :=
  (continuous_inner (𝕜 := ℝ)).measurable.comp (hk.prodMk measurable_const)

/-- Integrability of `s ↦ sgdQuadLoss k h s v` under a finite measure when `k` and `h` are
measurable and uniformly bounded. -/
theorem integrable_sgdQuadLoss [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ sgdQuadLoss k h s v) π := by
  have hm : Measurable (fun s ↦ sgdQuadLoss k h s v) :=
    (((measurable_inner_const hk_meas v).sub hh_meas).pow_const 2)
  refine Integrable.of_bound hm.aestronglyMeasurable ((max B_k 0 * ‖v‖ + max B_h 0) ^ 2) ?_
  refine Filter.Eventually.of_forall fun s ↦ ?_
  rw [Real.norm_of_nonneg (sgdQuadLoss_nonneg k h s v), sgdQuadLoss_apply,
    ← sq_abs (⟪k s, v⟫_ℝ - h s)]
  have h1 : |⟪k s, v⟫_ℝ - h s| ≤ max B_k 0 * ‖v‖ + max B_h 0 := by
    calc |⟪k s, v⟫_ℝ - h s| ≤ |⟪k s, v⟫_ℝ| + |h s| := abs_sub _ _
      _ ≤ ‖k s‖ * ‖v‖ + |h s| := add_le_add (abs_real_inner_le_norm _ _) le_rfl
      _ ≤ max B_k 0 * ‖v‖ + max B_h 0 := by
          gcongr
          · exact (hk_bdd s).trans (le_max_left _ _)
          · exact (hh_bdd s).trans (le_max_left _ _)
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Integrability of `s ↦ ⟪k s, u⟫_ℝ ^ 2` under a finite measure when `k` is measurable and
uniformly bounded. -/
theorem integrable_inner_sq [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {B_k : ℝ}
    (hk_meas : Measurable k) (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ ⟪k s, u⟫_ℝ ^ 2) π := by
  have hm : Measurable (fun s ↦ ⟪k s, u⟫_ℝ ^ 2) := (measurable_inner_const hk_meas u).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((max B_k 0 * ‖u‖) ^ 2)
    (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs ⟪k s, u⟫_ℝ]
  have h1 : |⟪k s, u⟫_ℝ| ≤ max B_k 0 * ‖u‖ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hk_bdd s).trans (le_max_left _ _)) (norm_nonneg _))
  exact pow_le_pow_left₀ (abs_nonneg _) h1 2

/-- Integrability of `s ↦ sgdQuadGrad k h s v` under a finite measure when `k` and `h` are
measurable and uniformly bounded. -/
theorem integrable_sgdQuadGrad [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (v : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun s ↦ sgdQuadGrad k h s v) π := by
  have hm : Measurable (fun s ↦ sgdQuadGrad k h s v) :=
    ((measurable_const.mul ((measurable_inner_const hk_meas v).sub hh_meas)).smul hk_meas)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (2 * (max B_k 0 * ‖v‖ + max B_h 0) * max B_k 0) (Filter.Eventually.of_forall fun s ↦ ?_)
  rw [sgdQuadGrad_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
  have h1 : |⟪k s, v⟫_ℝ - h s| ≤ max B_k 0 * ‖v‖ + max B_h 0 :=
    (abs_sub _ _).trans (add_le_add ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right ((hk_bdd s).trans (le_max_left _ _)) (norm_nonneg _)))
      ((hh_bdd s).trans (le_max_left _ _)))
  have h2 : ‖k s‖ ≤ max B_k 0 := (hk_bdd s).trans (le_max_left _ _)
  calc 2 * |⟪k s, v⟫_ℝ - h s| * ‖k s‖
      ≤ 2 * (max B_k 0 * ‖v‖ + max B_h 0) * ‖k s‖ := by gcongr
    _ ≤ 2 * (max B_k 0 * ‖v‖ + max B_h 0) * max B_k 0 := by gcongr

/-- Exact quadratic expansion of `sgdPopLoss k h π`. -/
theorem sgdPopLoss_sub_eq [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (u v : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss k h π u - sgdPopLoss k h π v =
      ⟪∫ s, sgdQuadGrad k h s v ∂π, u - v⟫_ℝ + ∫ s, ⟪k s, u - v⟫_ℝ ^ 2 ∂π := by
  have hgu := integrable_sgdQuadLoss π hk_meas hh_meas hk_bdd hh_bdd u
  have hgv := integrable_sgdQuadLoss π hk_meas hh_meas hk_bdd hh_bdd v
  have hgrad := integrable_sgdQuadGrad π hk_meas hh_meas hk_bdd hh_bdd v
  have hip : Integrable (fun s ↦ ⟪u - v, sgdQuadGrad k h s v⟫_ℝ) π :=
    (innerSL ℝ (u - v)).integrable_comp hgrad
  have hsq := integrable_inner_sq π hk_meas hk_bdd (u - v)
  rw [sgdPopLoss_def, sgdPopLoss_def, ← integral_sub hgu hgv]
  have hsub_fun : (fun s ↦ sgdQuadLoss k h s u - sgdQuadLoss k h s v) =
      fun s ↦ ⟪u - v, sgdQuadGrad k h s v⟫_ℝ + ⟪k s, u - v⟫_ℝ ^ 2 := by
    ext s; rw [sgdQuadLoss_sub_eq, real_inner_comm]
  rw [hsub_fun, integral_add hip hsq, integral_inner hgrad, real_inner_comm]

/-- Continuity of `sgdPopLoss k h π`. -/
theorem continuous_sgdPopLoss [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h) :
    Continuous (sgdPopLoss k h π) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  have hgrad := integrable_sgdQuadGrad π hk_meas hh_meas hk_bdd hh_bdd v
  let Gnorm : ℝ := ‖∫ s, sgdQuadGrad k h s v ∂π‖
  let M : ℝ := (max B_k 0) ^ 2 * (π.real Set.univ)
  have hM : 0 ≤ M := by positivity
  let δ : ℝ := min 1 (ε / (2 * (Gnorm + M + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ, fun {u} huv ↦ ?_⟩
  have huv_lt : ‖u - v‖ < δ := by simpa [dist_eq_norm] using huv
  have huv1 : ‖u - v‖ ≤ 1 := (huv_lt.trans_le (min_le_left _ _)).le
  have hsub := sgdPopLoss_sub_eq π hk_meas hh_meas hk_bdd hh_bdd u v
  have h1 : |⟪∫ s, sgdQuadGrad k h s v ∂π, u - v⟫_ℝ| ≤ Gnorm * ‖u - v‖ :=
    abs_real_inner_le_norm _ _
  have h2 : |∫ s, ⟪k s, u - v⟫_ℝ ^ 2 ∂π| ≤ M * ‖u - v‖ ^ 2 := by
    have hnn : 0 ≤ ∫ s, ⟪k s, u - v⟫_ℝ ^ 2 ∂π := integral_nonneg fun _ ↦ sq_nonneg _
    rw [abs_of_nonneg hnn]
    calc ∫ s, ⟪k s, u - v⟫_ℝ ^ 2 ∂π
        ≤ ∫ _ : S, (max B_k 0) ^ 2 * ‖u - v‖ ^ 2 ∂π := by
          refine integral_mono (integrable_inner_sq π hk_meas hk_bdd (u - v))
            (integrable_const _) fun s ↦ ?_
          have hb : |⟪k s, u - v⟫_ℝ| ≤ max B_k 0 * ‖u - v‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right ((hk_bdd s).trans (le_max_left _ _)) (norm_nonneg _))
          rw [← sq_abs ⟪k s, u - v⟫_ℝ, ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = M * ‖u - v‖ ^ 2 := by
          simp only [M, integral_const, smul_eq_mul]
          ring
  have hsq_le : ‖u - v‖ ^ 2 ≤ ‖u - v‖ := by nlinarith [norm_nonneg (u - v), huv1]
  have hpos : 0 < Gnorm + M + 1 := by positivity
  rw [Real.dist_eq, hsub]
  calc |⟪∫ s, sgdQuadGrad k h s v ∂π, u - v⟫_ℝ + ∫ s, ⟪k s, u - v⟫_ℝ ^ 2 ∂π|
      ≤ |⟪∫ s, sgdQuadGrad k h s v ∂π, u - v⟫_ℝ| + |∫ s, ⟪k s, u - v⟫_ℝ ^ 2 ∂π| := abs_add_le _ _
    _ ≤ Gnorm * ‖u - v‖ + M * ‖u - v‖ ^ 2 := add_le_add h1 h2
    _ ≤ (Gnorm + M + 1) * ‖u - v‖ := by nlinarith [norm_nonneg (u - v)]
    _ < (Gnorm + M + 1) * δ := mul_lt_mul_of_pos_left huv_lt hpos
    _ ≤ (Gnorm + M + 1) * (ε / (2 * (Gnorm + M + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) hpos.le
    _ = ε / 2 := by field_simp [hpos.ne']
    _ < ε := half_lt_self hε

/-- **Existence of a global minimizer for finite-dimensional quadratic population loss**
(without requiring positive definiteness of `∫ k kᵀ ∂π`). -/
theorem finite_dim_quad_argmin_exists [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h) :
    ∃ vStar : EuclideanSpace ℝ (Fin d),
      (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) ∧
        ∫ s, sgdQuadGrad k h s vStar ∂π = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let N : Submodule ℝ E :=
    { carrier := {u : E | ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π = 0}
      zero_mem' := by simp
      add_mem' := by
        intro u v hu hv
        have h1 := integrable_inner_sq π hk_meas hk_bdd u
        have h2 := integrable_inner_sq π hk_meas hk_bdd v
        have h1_ae : ∀ᵐ s ∂π, ⟪k s, u⟫_ℝ = 0 := by
          have hsq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h1).mp hu
          exact hsq.mono fun s hs ↦ sq_eq_zero_iff.mp hs
        have h2_ae : ∀ᵐ s ∂π, ⟪k s, v⟫_ℝ = 0 := by
          have hsq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h2).mp hv
          exact hsq.mono fun s hs ↦ sq_eq_zero_iff.mp hs
        refine integral_eq_zero_of_ae ?_
        filter_upwards [h1_ae, h2_ae] with s hs1 hs2
        simp [inner_add_right, hs1, hs2]
      smul_mem' := by
        intro c u hu
        simp only [Set.mem_ofPred_eq] at hu ⊢
        simp_rw [inner_smul_right, mul_pow, integral_const_mul, hu, mul_zero] }
  let K : Submodule ℝ E := Nᗮ
  have hG_inv : ∀ u : E, ∀ n ∈ N, sgdPopLoss k h π (u + n) = sgdPopLoss k h π u := by
    intro u n hn
    have hnae : ∀ᵐ s ∂π, ⟪k s, n⟫_ℝ = 0 := by
      have hsq := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (integrable_inner_sq π hk_meas hk_bdd n)).mp hn
      exact hsq.mono fun s hs ↦ sq_eq_zero_iff.mp hs
    refine integral_congr_ae ?_
    filter_upwards [hnae] with s hs
    simp [sgdQuadLoss_apply, inner_add_right, hs]
  have hmin_to_grad : ∀ vStar : E, (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) →
      ∫ s, sgdQuadGrad k h s vStar ∂π = 0 := by
    intro vStar hvStar
    set g := ∫ s, sgdQuadGrad k h s vStar ∂π
    by_contra hg0
    have h_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
    let M : ℝ := ∫ s, ⟪k s, g⟫_ℝ ^ 2 ∂π
    have hM : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
    let t : ℝ := - (‖g‖ ^ 2) / (2 * (M + 1))
    have hsub := sgdPopLoss_sub_eq π hk_meas hh_meas hk_bdd hh_bdd (vStar + t • g) vStar
    simp only [add_sub_cancel_left, inner_smul_right, mul_pow, integral_const_mul] at hsub
    rw [real_inner_self_eq_norm_sq g] at hsub
    have hlt : t * ‖g‖ ^ 2 + t ^ 2 * M < 0 := by
      have ht_neg : t < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hsq : t ^ 2 * M ≤ t ^ 2 * (M + 1) := by gcongr; linarith
      have hcalc : t * ‖g‖ ^ 2 + t ^ 2 * (M + 1) = - (‖g‖ ^ 2) ^ 2 / (4 * (M + 1)) := by
        dsimp [t]; field_simp; ring
      have hneg2 : - (‖g‖ ^ 2) ^ 2 / (4 * (M + 1)) < 0 :=
        div_neg_of_neg_of_pos (by linarith [sq_pos_of_pos h_pos]) (by linarith)
      linarith
    linarith [hvStar (vStar + t • g)]
  let S_K : Set E := (K : Set E) ∩ Metric.sphere (0 : E) 1
  by_cases hS_empty : S_K = ∅
  · refine ⟨0, fun v ↦ ?_, hmin_to_grad 0 fun v ↦ ?_⟩ <;>
    · have hvK : v ∈ N := by
        have hprojK : v - N.starProjection v ∈ K := Submodule.sub_starProjection_mem_orthogonal v
        have hzero : v - N.starProjection v = 0 := by
          by_contra hne
          have hmem : (‖v - N.starProjection v‖⁻¹ • (v - N.starProjection v)) ∈ S_K :=
            ⟨K.smul_mem _ hprojK, by simp [norm_smul, norm_ne_zero_iff.mpr hne]⟩
          rw [hS_empty] at hmem
          exact hmem
        rw [sub_eq_zero] at hzero
        rw [hzero]
        exact N.starProjection_apply_mem v
      have heq := hG_inv 0 v hvK
      rw [zero_add] at heq
      exact le_of_eq heq.symm
  · obtain ⟨u₀, hu₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
    have hS_closed : IsClosed S_K :=
      (K.isClosed_of_finiteDimensional).inter Metric.isClosed_sphere
    have hS_compact : IsCompact S_K :=
      (isCompact_closedBall (0 : E) 1).of_isClosed_subset hS_closed
        fun u hu ↦ by
          simp only [S_K, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right] at hu
          simp [Metric.mem_closedBall, dist_zero_right, hu.2]
    have hQ_cont : Continuous (fun u : E ↦ ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π) := by
      have heq : (fun u : E ↦ ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π) =
          fun u ↦ sgdPopLoss k (fun _ ↦ 0) π u := by
        ext u; simp [sgdPopLoss_def, sgdQuadLoss_apply]
      rw [heq]
      exact continuous_sgdPopLoss π hk_meas measurable_const hk_bdd
        (fun _ ↦ by norm_num : ∀ _ : S, |(0 : ℝ)| ≤ 0)
    obtain ⟨u_min, hu_min, hmin_on⟩ :=
      hS_compact.exists_isMinOn ⟨u₀, hu₀⟩ hQ_cont.continuousOn
    let lam : ℝ := ∫ s, ⟪k s, u_min⟫_ℝ ^ 2 ∂π
    have hlam_pos : 0 < lam := by
      refine lt_of_le_of_ne (integral_nonneg fun _ ↦ sq_nonneg _) fun h0 ↦ ?_
      have huN : u_min ∈ N := h0.symm
      have huK : u_min ∈ K := hu_min.1
      have h0_inner : ⟪u_min, u_min⟫_ℝ = 0 := (Submodule.mem_orthogonal' N u_min).mp huK u_min huN
      have h0eq : u_min = 0 := inner_self_eq_zero.mp h0_inner
      have hnorm1 : ‖u_min‖ = 1 := by
        simpa only [S_K, Set.mem_inter_iff, Metric.mem_sphere, dist_zero_right] using hu_min.2
      rw [h0eq, norm_zero] at hnorm1
      norm_num at hnorm1
    have hlam_le : ∀ u ∈ K, lam * ‖u‖ ^ 2 ≤ ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π := by
      intro u hu
      by_cases hu0 : u = 0
      · simp [hu0]
      · have hmem : (‖u‖⁻¹ • u) ∈ S_K :=
          ⟨K.smul_mem _ hu, by simp [norm_smul, norm_ne_zero_iff.mpr hu0]⟩
        have hle : lam ≤ ∫ s, ⟪k s, ‖u‖⁻¹ • u⟫_ℝ ^ 2 ∂π := hmin_on hmem
        simp only [inner_smul_right, mul_pow, integral_const_mul] at hle
        have hpos_norm : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu0)
        rw [inv_pow, inv_mul_eq_div, le_div_iff₀ hpos_norm] at hle
        exact hle
    have hG_coercive : ∀ u ∈ K, lam * ‖u‖ ^ 2 - 2 * ‖∫ s, sgdQuadGrad k h s 0 ∂π‖ * ‖u‖ +
        sgdPopLoss k h π 0 ≤ sgdPopLoss k h π u := by
      intro u hu
      have hsub := sgdPopLoss_sub_eq π hk_meas hh_meas hk_bdd hh_bdd u 0
      simp only [sub_zero] at hsub
      have hlin : - (‖∫ s, sgdQuadGrad k h s 0 ∂π‖ * ‖u‖) ≤
          ⟪∫ s, sgdQuadGrad k h s 0 ∂π, u⟫_ℝ := by
        have habs := abs_real_inner_le_norm (∫ s, sgdQuadGrad k h s 0 ∂π) u
        linarith [(abs_le.mp habs).1]
      have hq := hlam_le u hu
      have hnn : 0 ≤ ‖∫ s, sgdQuadGrad k h s 0 ∂π‖ * ‖u‖ :=
        mul_nonneg (norm_nonneg _) (norm_nonneg _)
      linarith
    let g0 : ℝ := ‖∫ s, sgdQuadGrad k h s 0 ∂π‖
    let R : ℝ := (2 * g0 + 1) / lam + 1
    have hR : 0 < R := by positivity
    have hball_compact : IsCompact ((K : Set E) ∩ Metric.closedBall 0 R) :=
      (isCompact_closedBall (0 : E) R).of_isClosed_subset
        (K.isClosed_of_finiteDimensional.inter Metric.isClosed_closedBall)
        Set.inter_subset_right
    have h0_mem : (0 : E) ∈ (K : Set E) ∩ Metric.closedBall 0 R :=
      ⟨K.zero_mem, Metric.mem_closedBall_self hR.le⟩
    obtain ⟨vStar, hvStar_mem, hvStar_min⟩ :=
      hball_compact.exists_isMinOn ⟨0, h0_mem⟩
        (continuous_sgdPopLoss π hk_meas hh_meas hk_bdd hh_bdd).continuousOn
    have hvStar_K : ∀ u ∈ K, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π u := by
      intro u hu
      by_cases hur : u ∈ Metric.closedBall (0 : E) R
      · exact hvStar_min ⟨hu, hur⟩
      · have hgt : R < ‖u‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hur
        have hcoer := hG_coercive u hu
        have h0_ge : sgdPopLoss k h π vStar ≤ sgdPopLoss k h π 0 := hvStar_min h0_mem
        have hquad : 0 ≤ lam * ‖u‖ ^ 2 - 2 * g0 * ‖u‖ := by
          have h1 : 2 * g0 / lam < R := by dsimp [R]; field_simp; linarith
          have h2 : 2 * g0 < lam * ‖u‖ := by
            calc 2 * g0 < lam * R := by
                  have := mul_lt_mul_of_pos_left h1 hlam_pos
                  field_simp at this ⊢; linarith
              _ < lam * ‖u‖ := mul_lt_mul_of_pos_left hgt hlam_pos
          nlinarith [norm_nonneg u]
        linarith
    have hvStar_all : ∀ v : E, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v := by
      intro v
      let u := v - N.starProjection v
      have huK : u ∈ K := Submodule.sub_starProjection_mem_orthogonal v
      have hnN : N.starProjection v ∈ N := N.starProjection_apply_mem v
      have heq : sgdPopLoss k h π v = sgdPopLoss k h π u := by
        have hv_eq : v = u + N.starProjection v := by simp [u]
        rw [hv_eq]
        exact hG_inv u (N.starProjection v) hnN
      rw [heq]
      exact hvStar_K u huK
    exact ⟨vStar, hvStar_all, hmin_to_grad vStar hvStar_all⟩

/-- Excess population loss identity relative to any global minimizer `vStar`:
`sgdPopLoss k h π v - sgdPopLoss k h π vStar = ∫ s, ⟪k s, v - vStar⟫_ℝ ^ 2 ∂π`. -/
theorem sgdPopLoss_sub_min_eq [MeasurableSpace S] (π : Measure S) [IsFiniteMeasure π]
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {vStar : EuclideanSpace ℝ (Fin d)} (hgrad0 : ∫ s, sgdQuadGrad k h s vStar ∂π = 0)
    (v : EuclideanSpace ℝ (Fin d)) :
    sgdPopLoss k h π v - sgdPopLoss k h π vStar = ∫ s, ⟪k s, v - vStar⟫_ℝ ^ 2 ∂π := by
  rw [sgdPopLoss_sub_eq π hk_meas hh_meas hk_bdd hh_bdd v vStar, hgrad0, inner_zero_left,
    zero_add]

end AppendixALemmas

end

end Papers.arxiv_2408_00991

end
