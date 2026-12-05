module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Chaudhary, Ujjwal Koley, Emil
   Wiedemann, "Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
   alignment system", arXiv:2412.09590, https://arxiv.org/abs/2412.09590, DOI:
   https://doi.org/10.1007/s00028-025-01150-1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.09590/README.md.
-/

public import Papers.arxiv_2412_09590.FractionalKernel
public import Papers.arxiv_2412_09590.PeriodicTorusKernel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Principal-Value Nonlocal Alignment Operator and Shear Eigenmode Calculus

This module develops the principal-value nonlocal alignment force
$$\mathrm{P.V.}\int_{\mathbb{T}^d} (\mathbf{U}(y) - \mathbf{U}(x)) \kappa_\lambda(x - y) r(y)\,dy$$
for $0 < \lambda < 1$, its symmetric-difference representation and uniform truncated-integral
convergence for $r \in C^1(\mathbb{T}^d)$ and $\mathbf{U} \in C^2(\mathbb{T}^d; \mathbb{R}^d)$,
its equality with the ordinary Lebesgue integral for $\lambda \in (0, 1/2)$, the quadratic
Lipschitz-kernel estimate for $C^1$ vector fields, and the exact Fourier shear-eigenmode eigenvalue
formula under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2412.09590».torusC2Bound`,
  `Papers.«arxiv-2412.09590».norm_add_sub_two_smul_le_of_isC2Torus`: second-order symmetric
  difference bound on $\mathbb{T}^d$.
- `Papers.«arxiv-2412.09590».alignmentForceSymIntegrand`,
  `Papers.«arxiv-2412.09590».alignmentForcePV`, `Papers.«arxiv-2412.09590».alignmentForceTrunc`:
  principal-value and $\delta$-truncated nonlocal alignment operators.
- `Papers.«arxiv-2412.09590».norm_alignmentForceTrunc_le`,
  `Papers.«arxiv-2412.09590».norm_alignmentForcePV_le`,
  `Papers.«arxiv-2412.09590».tendsto_alignmentForceTrunc_alignmentForcePV`,
  `Papers.«arxiv-2412.09590».alignmentForcePV_eq_integral_of_lt_half`: uniform bounds and
  principal-value convergence for all $\lambda \in (0, 1)$.
- `Papers.«arxiv-2412.09590».integral_norm_sub_sq_mul_periodicFracKernel_le`: quadratic
  Lipschitz-kernel bound for $C^1(\mathbb{T}^d)$ fields.
- `Papers.«arxiv-2412.09590».alignmentEigenvalue`,
  `Papers.«arxiv-2412.09590».alignmentEigenvalue_pos`,
  `Papers.«arxiv-2412.09590».alignmentForcePV_const_density_sin_mode`: exact positive alignment
  eigenvalue for sinusoidal shear modes.

## Source correspondence

- `arXiv:2412.09590` (`main.tex`), Section 1 (`\eqref{commutator}`),
  Section 2 (`\label{second result}`), and Section 4 (`\eqref{expression}`, `\eqref{today 001}`–
  `\eqref{today 003}`, `\eqref{today0001}`).
-/

public section

namespace Papers.arxiv_2412_09590

open Filter MeasureTheory Set Topology
open scoped ENNReal RealInnerProductSpace

/-! ### 0. Negation invariance of Haar measure on $\mathbb{T}^d$ -/

private lemma isNegInvariant_volume_periodicTorus (d : ℕ) :
    (volume : Measure (PeriodicTorus d)).IsNegInvariant := by
  refine ⟨?_⟩
  change Measure.map (fun z : PeriodicTorus d ↦ fun i ↦ -(z i))
      (Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi)))) =
    Measure.pi fun _ : Fin d ↦ (volume : Measure (AddCircle (2 * Real.pi)))
  rw [Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)]
  congr 1; funext i
  exact Measure.map_neg_eq_self (volume : Measure (AddCircle (2 * Real.pi)))

private lemma integral_neg_periodicTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : PeriodicTorus d → E) :
    ∫ z : PeriodicTorus d, f (-z) = ∫ z : PeriodicTorus d, f z := by
  have : (volume : Measure (PeriodicTorus d)).IsNegInvariant :=
    isNegInvariant_volume_periodicTorus d
  exact integral_neg_eq_self f volume

private lemma integral_sub_left_periodicTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : PeriodicTorus d → E) (x : PeriodicTorus d) :
    ∫ y : PeriodicTorus d, f (x - y) = ∫ z : PeriodicTorus d, f z := by
  have : (volume : Measure (PeriodicTorus d)).IsNegInvariant :=
    isNegInvariant_volume_periodicTorus d
  exact integral_sub_left_eq_self f volume x

private lemma integrable_comp_sub_left_periodicTorus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : PeriodicTorus d → E} (hf : Integrable f volume) (x : PeriodicTorus d) :
    Integrable (fun y : PeriodicTorus d ↦ f (x - y)) volume := by
  have : (volume : Measure (PeriodicTorus d)).IsNegInvariant :=
    isNegInvariant_volume_periodicTorus d
  exact hf.comp_sub_left x

/-! ### 1. Second-order symmetric difference estimate on $\mathbb{T}^d$ -/

/-- Sum of $C^1(\mathbb{T}^d)$ norms of all first partial derivatives of $u$. -/
noncomputable def torusC2Bound {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : PeriodicTorus d → E) : ℝ :=
  ∑ j : Fin d, torusC1Norm (torusPartDeriv j u)

lemma torusC2Bound_def {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : PeriodicTorus d → E) :
    torusC2Bound u = ∑ j : Fin d, torusC1Norm (torusPartDeriv j u) := by rfl

lemma torusC2Bound_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : PeriodicTorus d → E} (hu : IsC2Torus u) : 0 ≤ torusC2Bound u :=
  Finset.sum_nonneg fun j _ ↦ torusC1Norm_nonneg (hu.isC1Torus_torusPartDeriv j)

private lemma hasDerivAt_torusLift_line {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : PeriodicTorus d → E} (hu : IsC1Torus u)
    (p h : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ torusLift u (p + s • h))
      (∑ j : Fin d, h j • torusPartDeriv j u (torusQuot (p + t • h))) t := by
  have hline : HasDerivAt (fun s : ℝ ↦ p + s • h) h t := by
    simpa using (hasDerivAt_id t).smul_const h |>.const_add p
  have hcomp := (hu.differentiable_torusLift (p + t • h)).hasFDerivAt.comp_hasDerivAt t hline
  have hdecom : h = ∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  have heval : fderiv ℝ (torusLift u) (p + t • h) h =
      ∑ j : Fin d, h j • torusPartDeriv j u (torusQuot (p + t • h)) := by
    calc fderiv ℝ (torusLift u) (p + t • h) h
        = fderiv ℝ (torusLift u) (p + t • h)
            (∑ j : Fin d, h j • EuclideanSpace.single j (1 : ℝ)) := congrArg _ hdecom
      _ = ∑ j : Fin d, h j • fderiv ℝ (torusLift u) (p + t • h)
            (EuclideanSpace.single j (1 : ℝ)) := by simp [map_sum, map_smul]
      _ = ∑ j : Fin d, h j • torusPartDeriv j u (torusQuot (p + t • h)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hlift := congrFun (torusLift_torusPartDeriv j u) (p + t • h)
          simp only [torusLift_apply] at hlift
          rw [hlift]
  exact heval ▸ hcomp

/-- Second-order symmetric difference estimate
$\|u(x + z) + u(x - z) - 2 u(x)\| \le C_2(u) \|z_{\mathrm{rep}}\|^2$ for $C^2$ torus fields. -/
theorem norm_add_sub_two_smul_le_of_isC2Torus {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : PeriodicTorus d → E} (hu : IsC2Torus u) (x z : PeriodicTorus d) :
    ‖u (x + z) + u (x - z) - (2 : ℝ) • u x‖ ≤ torusC2Bound u * ‖torusCenteredRep z‖ ^ 2 := by
  set p := torusCenteredRep x
  set h := torusCenteredRep z
  let φ : ℝ → E := fun t ↦ torusLift u (p + t • h) - torusLift u (p + (t - 1) • h)
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      (∑ j : Fin d, h j • (torusPartDeriv j u (torusQuot (p + t • h)) -
        torusPartDeriv j u (torusQuot (p + (t - 1) • h)))) t := fun t ↦ by
    have h1 := hasDerivAt_torusLift_line hu.isC1Torus p h t
    have hsub : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ ↦ torusLift u (p + (s - 1) • h))
        (∑ j : Fin d, h j • torusPartDeriv j u (torusQuot (p + (t - 1) • h))) t := by
      simpa only [Function.comp_def, one_smul] using
        (hasDerivAt_torusLift_line hu.isC1Torus p h (t - 1)).scomp t hsub
    have h12 := h1.sub h2
    have hsum : (∑ j : Fin d, h j • torusPartDeriv j u (torusQuot (p + t • h))) -
        (∑ j : Fin d, h j • torusPartDeriv j u (torusQuot (p + (t - 1) • h))) =
        ∑ j : Fin d, h j • (torusPartDeriv j u (torusQuot (p + t • h)) -
          torusPartDeriv j u (torusQuot (p + (t - 1) • h))) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
    exact hsum ▸ h12
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv φ t‖ ≤ torusC2Bound u * ‖h‖ ^ 2 := fun t _ ↦ by
    rw [(hderiv t).deriv]
    calc ‖∑ j : Fin d, h j • (torusPartDeriv j u (torusQuot (p + t • h)) -
            torusPartDeriv j u (torusQuot (p + (t - 1) • h)))‖
        ≤ ∑ j : Fin d, ‖h j • (torusPartDeriv j u (torusQuot (p + t • h)) -
            torusPartDeriv j u (torusQuot (p + (t - 1) • h)))‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin d, ‖h‖ * (torusC1Norm (torusPartDeriv j u) * ‖h‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [norm_smul]
          refine mul_le_mul (PiLp.norm_apply_le h j) ?_ (norm_nonneg _) (norm_nonneg h)
          have hdiff : torusQuot (p + t • h) - torusQuot (p + (t - 1) • h) = z := by
            rw [← torusQuot_sub, show (p + t • h) - (p + (t - 1) • h) = h by
              rw [sub_smul, one_smul]; abel]
            exact torusQuot_torusCenteredRep z
          have hlip := norm_sub_le_of_isC1Torus (hu.isC1Torus_torusPartDeriv j)
            (torusQuot (p + t • h)) (torusQuot (p + (t - 1) • h))
          rwa [hdiff] at hlip
      _ = torusC2Bound u * ‖h‖ ^ 2 := by
          rw [torusC2Bound_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (hderiv t).differentiableAt) hbound (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hφ : φ 1 - φ 0 = u (x + z) + u (x - z) - (2 : ℝ) • u x := by
    have h1 : φ 1 = u (x + z) - u x := by
      simp only [φ, one_smul, sub_self, zero_smul, torusLift_apply, torusQuot_add, torusQuot_zero,
        add_zero, p, h, torusQuot_torusCenteredRep]
    have h0 : φ 0 = u x - u (x - z) := by
      simp only [φ, zero_smul, zero_sub, neg_smul, one_smul, torusLift_apply, torusQuot_add,
        torusQuot_zero, add_zero, torusQuot_neg, p, h, torusQuot_torusCenteredRep, ← sub_eq_add_neg]
    rw [h1, h0, two_smul]; abel
  simpa [hφ] using hmvt

/-! ### 2. Principal-value and truncated nonlocal alignment operators -/

/-- Symmetrized principal-value integrand
$\frac{1}{2} \kappa_\lambda(z) \big(r(x + z)(\mathbf{U}(x + z) - \mathbf{U}(x))
+ r(x - z)(\mathbf{U}(x - z) - \mathbf{U}(x))\big)$. -/
noncomputable def alignmentForceSymIntegrand {d : ℕ} (lam : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x z : PeriodicTorus d) : EuclideanSpace ℝ (Fin d) :=
  ((1 / 2 : ℝ) * periodicFracKernel lam z) •
    (r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x))

lemma alignmentForceSymIntegrand_def {d : ℕ} (lam : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x z : PeriodicTorus d) :
    alignmentForceSymIntegrand lam r U x z =
      ((1 / 2 : ℝ) * periodicFracKernel lam z) •
        (r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x)) := by rfl

/-- Principal-value nonlocal alignment force
$\mathrm{P.V.}\int_{\mathbb{T}^d} (\mathbf{U}(y) - \mathbf{U}(x)) \kappa_\lambda(x - y) r(y)\,dy$,
represented via its unconditionally integrable symmetric-difference integral on $\mathbb{T}^d$. -/
noncomputable def alignmentForcePV {d : ℕ} (lam : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) : EuclideanSpace ℝ (Fin d) :=
  ∫ z : PeriodicTorus d, alignmentForceSymIntegrand lam r U x z

lemma alignmentForcePV_def {d : ℕ} (lam : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) :
    alignmentForcePV lam r U x =
      ∫ z : PeriodicTorus d, alignmentForceSymIntegrand lam r U x z := by rfl

/-- $\delta$-truncated nonlocal alignment force
$\int_{\|(x - y)_{\mathrm{rep}}\| \ge \delta} (\mathbf{U}(y) - \mathbf{U}(x))
\kappa_\lambda(x - y) r(y)\,dy$. -/
noncomputable def alignmentForceTrunc {d : ℕ} (lam δ : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) : EuclideanSpace ℝ (Fin d) :=
  ∫ y in {y : PeriodicTorus d | δ ≤ ‖torusCenteredRep (x - y)‖},
    (periodicFracKernel lam (x - y) * r y) • (U y - U x)

lemma alignmentForceTrunc_def {d : ℕ} (lam δ : ℝ)
    (r : PeriodicTorus d → ℝ) (U : PeriodicTorus d → EuclideanSpace ℝ (Fin d))
    (x : PeriodicTorus d) :
    alignmentForceTrunc lam δ r U x =
      ∫ y in {y : PeriodicTorus d | δ ≤ ‖torusCenteredRep (x - y)‖},
        (periodicFracKernel lam (x - y) * r y) • (U y - U x) := by rfl

/-- Pointwise quadratic bound on the symmetrized principal-value integrand for
$r \in C^1(\mathbb{T}^d)$ and $\mathbf{U} \in C^2(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem norm_alignmentForceSymIntegrand_le {d : ℕ} {lam : ℝ}
    {r : PeriodicTorus d → ℝ} {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hr : IsC1Torus r) (hU : IsC2Torus U) (x z : PeriodicTorus d) :
    ‖alignmentForceSymIntegrand lam r U x z‖ ≤
      ((1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U) *
        (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) := by
  have hdecomp : r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x) =
      r x • (U (x + z) + U (x - z) - (2 : ℝ) • U x) +
      (r (x + z) - r x) • (U (x + z) - U x) +
      (r (x - z) - r x) • (U (x - z) - U x) := by
    rw [two_smul]; module
  have h1 : ‖r x • (U (x + z) + U (x - z) - (2 : ℝ) • U x)‖ ≤
      torusC1Norm r * (torusC2Bound U * ‖torusCenteredRep z‖ ^ 2) := by
    rw [norm_smul]
    exact mul_le_mul (norm_le_torusC1Norm hr x) (norm_add_sub_two_smul_le_of_isC2Torus hU x z)
      (norm_nonneg _) (torusC1Norm_nonneg hr)
  have h2 : ‖(r (x + z) - r x) • (U (x + z) - U x)‖ ≤
      torusC1Norm r * torusC1Norm U * ‖torusCenteredRep z‖ ^ 2 := by
    rw [norm_smul]
    have hrp := norm_sub_le_of_isC1Torus hr (x + z) x
    have hUp := norm_sub_le_of_isC1Torus hU.isC1Torus (x + z) x
    simp only [add_sub_cancel_left] at hrp hUp
    calc ‖r (x + z) - r x‖ * ‖U (x + z) - U x‖
        ≤ (torusC1Norm r * ‖torusCenteredRep z‖) * (torusC1Norm U * ‖torusCenteredRep z‖) :=
          mul_le_mul hrp hUp (norm_nonneg _) (mul_nonneg (torusC1Norm_nonneg hr) (norm_nonneg _))
      _ = torusC1Norm r * torusC1Norm U * ‖torusCenteredRep z‖ ^ 2 := by ring
  have h3 : ‖(r (x - z) - r x) • (U (x - z) - U x)‖ ≤
      torusC1Norm r * torusC1Norm U * ‖torusCenteredRep z‖ ^ 2 := by
    rw [norm_smul]
    have hrp := norm_sub_le_of_isC1Torus hr (x - z) x
    have hUp := norm_sub_le_of_isC1Torus hU.isC1Torus (x - z) x
    simp only [sub_sub_cancel_left, norm_torusCenteredRep_neg] at hrp hUp
    calc ‖r (x - z) - r x‖ * ‖U (x - z) - U x‖
        ≤ (torusC1Norm r * ‖torusCenteredRep z‖) * (torusC1Norm U * ‖torusCenteredRep z‖) :=
          mul_le_mul hrp hUp (norm_nonneg _) (mul_nonneg (torusC1Norm_nonneg hr) (norm_nonneg _))
      _ = torusC1Norm r * torusC1Norm U * ‖torusCenteredRep z‖ ^ 2 := by ring
  have hsum : ‖r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x)‖ ≤
      (torusC1Norm r * torusC2Bound U + 2 * (torusC1Norm r * torusC1Norm U)) *
        ‖torusCenteredRep z‖ ^ 2 := by
    rw [hdecomp]
    calc ‖r x • (U (x + z) + U (x - z) - (2 : ℝ) • U x) +
            (r (x + z) - r x) • (U (x + z) - U x) +
            (r (x - z) - r x) • (U (x - z) - U x)‖
        ≤ ‖r x • (U (x + z) + U (x - z) - (2 : ℝ) • U x) +
            (r (x + z) - r x) • (U (x + z) - U x)‖ +
            ‖(r (x - z) - r x) • (U (x - z) - U x)‖ := norm_add_le _ _
      _ ≤ ‖r x • (U (x + z) + U (x - z) - (2 : ℝ) • U x)‖ +
            ‖(r (x + z) - r x) • (U (x + z) - U x)‖ +
            ‖(r (x - z) - r x) • (U (x - z) - U x)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (torusC1Norm r * torusC2Bound U + 2 * (torusC1Norm r * torusC1Norm U)) *
            ‖torusCenteredRep z‖ ^ 2 := by linarith
  rw [alignmentForceSymIntegrand_def, norm_smul, Real.norm_of_nonneg
    (mul_nonneg (by positivity) (periodicFracKernel_nonneg lam z))]
  calc (1 / 2 : ℝ) * periodicFracKernel lam z *
        ‖r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x)‖
      ≤ (1 / 2 : ℝ) * periodicFracKernel lam z *
          ((torusC1Norm r * torusC2Bound U + 2 * (torusC1Norm r * torusC1Norm U)) *
            ‖torusCenteredRep z‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (by positivity) (periodicFracKernel_nonneg lam z))
    _ = ((1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U) *
          (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) := by ring

/-- Integrability of `alignmentForceSymIntegrand lam r U x` for $0 < \lambda < 1$,
$r \in C^1(\mathbb{T}^d)$, and $\mathbf{U} \in C^2(\mathbb{T}^d; \mathbb{R}^d)$. -/
theorem integrable_alignmentForceSymIntegrand {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {r : PeriodicTorus d → ℝ}
    {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hU : IsC2Torus U)
    (x : PeriodicTorus d) :
    Integrable (alignmentForceSymIntegrand lam r U x) volume := by
  have hmeas : AEStronglyMeasurable (alignmentForceSymIntegrand lam r U x) volume := by
    have h1 : Measurable (fun z : PeriodicTorus d ↦ (1 / 2 : ℝ) * periodicFracKernel lam z) :=
      measurable_const.mul (measurable_periodicFracKernel lam)
    have h2 : Continuous (fun z : PeriodicTorus d ↦
        r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x)) :=
      ((hr.continuous.comp (continuous_const.add continuous_id)).smul
        ((hU.isC1Torus.continuous.comp (continuous_const.add continuous_id)).sub
          continuous_const)).add
      ((hr.continuous.comp (continuous_const.sub continuous_id)).smul
        ((hU.isC1Torus.continuous.comp (continuous_const.sub continuous_id)).sub
          continuous_const))
    exact h1.aestronglyMeasurable.smul h2.aestronglyMeasurable
  exact ((integrable_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1).const_mul _).mono' hmeas
    (Eventually.of_forall fun z ↦ norm_alignmentForceSymIntegrand_le hr hU x z)

private lemma setIntegral_neg_invariant {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {s : Set (PeriodicTorus d)} (hs_meas : MeasurableSet s)
    (hs : ∀ z, -z ∈ s ↔ z ∈ s) (f : PeriodicTorus d → E) :
    ∫ z in s, f (-z) = ∫ z in s, f z := by
  have heq : (fun z : PeriodicTorus d ↦ s.indicator f (-z)) = s.indicator (fun z ↦ f (-z)) := by
    ext z; by_cases hz : z ∈ s <;> simp [indicator, hz, hs z]
  rw [← integral_indicator hs_meas, ← integral_indicator hs_meas, ← heq]
  exact integral_neg_periodicTorus (s.indicator f)

/-- Exact symmetrization identity relating `alignmentForceTrunc` to the symmetric-difference
truncated integral for every $\delta > 0$. -/
theorem alignmentForceTrunc_eq_setIntegral_sym {d : ℕ} {lam δ : ℝ} (hlam0 : 0 < lam) (hδ : 0 < δ)
    {r : PeriodicTorus d → ℝ} {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)}
    (hr : Continuous r) (hU : Continuous U) (x : PeriodicTorus d) :
    alignmentForceTrunc lam δ r U x =
      ∫ z in {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖},
        alignmentForceSymIntegrand lam r U x z := by
  set S : Set (PeriodicTorus d) := {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖}
  set Sx : Set (PeriodicTorus d) := {y : PeriodicTorus d | δ ≤ ‖torusCenteredRep (x - y)‖}
  have hS_meas : MeasurableSet S :=
    measurableSet_le measurable_const measurable_torusCenteredRep.norm
  have hSx_meas : MeasurableSet Sx :=
    measurableSet_le measurable_const
      (measurable_torusCenteredRep.comp (measurable_const.sub measurable_id)).norm
  obtain ⟨CK, hCK0, hCK⟩ := exists_periodicFracKernel_le_of_le_norm (d := d) hlam0 hδ
  obtain ⟨Cr, hCr⟩ := (isCompact_range hr.norm).bddAbove
  obtain ⟨CU, hCU⟩ := (isCompact_range hU.norm).bddAbove
  have hCr0 : 0 ≤ Cr := (norm_nonneg (r 0)).trans (hCr ⟨0, rfl⟩)
  have hCU0 : 0 ≤ CU := (norm_nonneg (U 0)).trans (hCU ⟨0, rfl⟩)
  let Fp : PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun z ↦
    (periodicFracKernel lam z * r (x + z)) • (U (x + z) - U x)
  let Fm : PeriodicTorus d → EuclideanSpace ℝ (Fin d) := fun z ↦
    (periodicFracKernel lam z * r (x - z)) • (U (x - z) - U x)
  have hFp_int : IntegrableOn Fp S volume := by
    have hmeas : AEStronglyMeasurable Fp (volume.restrict S) :=
      ((measurable_periodicFracKernel lam).mul
        (hr.comp (continuous_const.add continuous_id)).measurable).aestronglyMeasurable.smul
        ((hU.comp (continuous_const.add continuous_id)).sub continuous_const).aestronglyMeasurable
    refine (integrableOn_const (by simp : volume S < ⊤).ne (C := (CK * Cr) * (2 * CU))).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (periodicFracKernel_nonneg lam z)]
    have h1 : periodicFracKernel lam z * ‖r (x + z)‖ ≤ CK * Cr :=
      mul_le_mul (hCK z hz) (hCr ⟨x + z, rfl⟩) (norm_nonneg _) hCK0
    have h2 : ‖U (x + z) - U x‖ ≤ 2 * CU := by
      calc ‖U (x + z) - U x‖ ≤ ‖U (x + z)‖ + ‖U x‖ := norm_sub_le _ _
        _ ≤ CU + CU := add_le_add (hCU ⟨x + z, rfl⟩) (hCU ⟨x, rfl⟩)
        _ = 2 * CU := by ring
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCK0 hCr0)
  have hS_neg : ∀ z : PeriodicTorus d, -z ∈ S ↔ z ∈ S := fun z ↦ by
    simp [S, norm_torusCenteredRep_neg]
  have hFm_eq : ∀ z : PeriodicTorus d, Fm z = Fp (-z) := fun z ↦ by
    simp [Fm, Fp, periodicFracKernel_neg, sub_eq_add_neg]
  have hFm_int : IntegrableOn Fm S volume := by
    have hmeas : AEStronglyMeasurable Fm (volume.restrict S) :=
      ((measurable_periodicFracKernel lam).mul
        (hr.comp (continuous_const.sub continuous_id)).measurable).aestronglyMeasurable.smul
        ((hU.comp (continuous_const.sub continuous_id)).sub continuous_const).aestronglyMeasurable
    refine (integrableOn_const (by simp : volume S < ⊤).ne (C := (CK * Cr) * (2 * CU))).mono'
      hmeas ?_
    filter_upwards [ae_restrict_mem hS_meas] with z hz
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (periodicFracKernel_nonneg lam z)]
    have h1 : periodicFracKernel lam z * ‖r (x - z)‖ ≤ CK * Cr :=
      mul_le_mul (hCK z hz) (hCr ⟨x - z, rfl⟩) (norm_nonneg _) hCK0
    have h2 : ‖U (x - z) - U x‖ ≤ 2 * CU := by
      calc ‖U (x - z) - U x‖ ≤ ‖U (x - z)‖ + ‖U x‖ := norm_sub_le _ _
        _ ≤ CU + CU := add_le_add (hCU ⟨x - z, rfl⟩) (hCU ⟨x, rfl⟩)
        _ = 2 * CU := by ring
    exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCK0 hCr0)
  have hshift : alignmentForceTrunc lam δ r U x = ∫ z in S, Fm z := by
    rw [alignmentForceTrunc_def, ← integral_indicator hSx_meas, ← integral_indicator hS_meas]
    have hsub := integral_sub_left_periodicTorus
      (Sx.indicator fun y : PeriodicTorus d ↦ (periodicFracKernel lam (x - y) * r y) • (U y - U x))
      x
    rw [← hsub]
    congr 1; ext z
    by_cases hz : z ∈ S
    · have hxz : x - z ∈ Sx := by simpa [Sx, S, sub_sub_cancel] using hz
      simp [indicator, hz, hxz, Fm]
    · have hxz : x - z ∉ Sx := by simpa [Sx, S, sub_sub_cancel] using hz
      simp [indicator, hz, hxz]
  have hneg : ∫ z in S, Fm z = ∫ z in S, Fp z := by
    simp_rw [hFm_eq]; exact setIntegral_neg_invariant hS_meas hS_neg Fp
  have hsym : ∀ z : PeriodicTorus d,
      alignmentForceSymIntegrand lam r U x z = (1 / 2 : ℝ) • (Fp z + Fm z) := fun z ↦ by
    rw [alignmentForceSymIntegrand_def, smul_add]
    simp only [Fp, Fm, mul_smul, smul_add]
  simp_rw [hsym]
  rw [integral_smul, integral_add hFp_int hFm_int, hneg, hshift, hneg]
  rw [← two_smul ℝ, smul_smul]; norm_num

/-- Uniform bound on the $\delta$-truncated nonlocal alignment force independent of $\delta > 0$
and $x \in \mathbb{T}^d$ for $r \in C^1(\mathbb{T}^d)$ and $\mathbf{U} \in C^2(\mathbb{T}^d)$. -/
theorem norm_alignmentForceTrunc_le {d : ℕ} [NeZero d] {lam δ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (hδ : 0 < δ) {r : PeriodicTorus d → ℝ}
    {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hU : IsC2Torus U)
    (x : PeriodicTorus d) :
    ‖alignmentForceTrunc lam δ r U x‖ ≤
      ((1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U) *
        ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z := by
  rw [alignmentForceTrunc_eq_setIntegral_sym hlam0 hδ hr.continuous hU.isC1Torus.continuous x]
  set S : Set (PeriodicTorus d) := {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖}
  set C := (1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U
  have hint := integrable_alignmentForceSymIntegrand hlam0 hlam1 hr hU x
  have hkern := integrable_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
  calc ‖∫ z in S, alignmentForceSymIntegrand lam r U x z‖
      ≤ ∫ z in S, ‖alignmentForceSymIntegrand lam r U x z‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ z : PeriodicTorus d, ‖alignmentForceSymIntegrand lam r U x z‖ :=
        setIntegral_le_integral hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
    _ ≤ ∫ z : PeriodicTorus d, C * (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) :=
        integral_mono hint.norm (hkern.const_mul C) fun z ↦
          norm_alignmentForceSymIntegrand_le hr hU x z
    _ = C * ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z :=
        integral_const_mul _ _

/-- Uniform bound on the principal-value nonlocal alignment force for $r \in C^1(\mathbb{T}^d)$ and
$\mathbf{U} \in C^2(\mathbb{T}^d; \mathbb{R}^d)$ (`\eqref{today0001}`). -/
theorem norm_alignmentForcePV_le {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {r : PeriodicTorus d → ℝ}
    {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hU : IsC2Torus U)
    (x : PeriodicTorus d) :
    ‖alignmentForcePV lam r U x‖ ≤
      ((1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U) *
        ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z := by
  rw [alignmentForcePV_def]
  set C := (1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U
  have hint := integrable_alignmentForceSymIntegrand hlam0 hlam1 hr hU x
  have hkern := integrable_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
  calc ‖∫ z : PeriodicTorus d, alignmentForceSymIntegrand lam r U x z‖
      ≤ ∫ z : PeriodicTorus d, ‖alignmentForceSymIntegrand lam r U x z‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ z : PeriodicTorus d, C * (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) :=
        integral_mono hint.norm (hkern.const_mul C) fun z ↦
          norm_alignmentForceSymIntegrand_le hr hU x z
    _ = C * ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z :=
        integral_const_mul _ _

/-- Pointwise convergence of the $\delta$-truncated nonlocal alignment force to `alignmentForcePV`
as $\delta \to 0^+$ for all $0 < \lambda < 1$. -/
theorem tendsto_alignmentForceTrunc_alignmentForcePV {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {r : PeriodicTorus d → ℝ}
    {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hU : IsC2Torus U)
    (x : PeriodicTorus d) :
    Tendsto (fun δ : ℝ ↦ alignmentForceTrunc lam δ r U x) (𝓝[>] 0)
      (𝓝 (alignmentForcePV lam r U x)) := by
  have hint := integrable_alignmentForceSymIntegrand hlam0 hlam1 hr hU x
  have hms : ∀ δ : ℝ, MeasurableSet {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖} :=
    fun δ ↦ measurableSet_le measurable_const measurable_torusCenteredRep.norm
  have hcongr : (fun δ : ℝ ↦ alignmentForceTrunc lam δ r U x) =ᶠ[𝓝[>] 0]
      fun δ : ℝ ↦ ∫ z : PeriodicTorus d,
        {z : PeriodicTorus d | δ ≤ ‖torusCenteredRep z‖}.indicator
          (alignmentForceSymIntegrand lam r U x) z := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [alignmentForceTrunc_eq_setIntegral_sym hlam0 hδ hr.continuous hU.isC1Torus.continuous x,
      integral_indicator (hms δ)]
  rw [tendsto_congr' hcongr, alignmentForcePV_def]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z ↦ ‖alignmentForceSymIntegrand lam r U x z‖)
    (Eventually.of_forall fun δ ↦ hint.aestronglyMeasurable.indicator (hms δ))
    (Eventually.of_forall fun _ ↦ Eventually.of_forall fun z ↦ norm_indicator_le_norm_self _ z)
    hint.norm ?_
  have hae : ∀ᵐ z : PeriodicTorus d ∂volume, z ≠ 0 := by
    rw [ae_iff]
    simpa [Classical.not_not] using volume_singleton_periodicTorus_eq_zero (0 : PeriodicTorus d)
  filter_upwards [hae] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp hz))]
    with δ hδ
  simp [hδ.2.le]

/-- Continuity of `alignmentForcePV lam r U` on $\mathbb{T}^d$. -/
theorem continuous_alignmentForcePV {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {r : PeriodicTorus d → ℝ}
    {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hU : IsC2Torus U) :
    Continuous (alignmentForcePV lam r U) := by
  set C := (1 / 2 : ℝ) * torusC1Norm r * torusC2Bound U + torusC1Norm r * torusC1Norm U
  refine continuous_of_dominated
    (bound := fun z ↦ C * (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z))
    (fun x ↦ (integrable_alignmentForceSymIntegrand hlam0 hlam1 hr hU x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun z ↦ norm_alignmentForceSymIntegrand_le hr hU x z)
    ((integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1).const_mul C)
    (Eventually.of_forall fun z ↦ ?_)
  have h1 : Continuous (fun x : PeriodicTorus d ↦
      r (x + z) • (U (x + z) - U x) + r (x - z) • (U (x - z) - U x)) :=
    ((hr.continuous.comp (continuous_id.add continuous_const)).smul
      ((hU.isC1Torus.continuous.comp (continuous_id.add continuous_const)).sub
        hU.isC1Torus.continuous)).add
    ((hr.continuous.comp (continuous_id.sub continuous_const)).smul
      ((hU.isC1Torus.continuous.comp (continuous_id.sub continuous_const)).sub
        hU.isC1Torus.continuous))
  exact (continuous_const (y := (1 / 2 : ℝ) * periodicFracKernel lam z)).smul h1

/-- For $0 < \lambda < 1 / 2$, `alignmentForcePV` coincides with the ordinary Lebesgue integral
$\int_{\mathbb{T}^d} (\mathbf{U}(y) - \mathbf{U}(x)) \kappa_\lambda(x - y) r(y)\,dy$. -/
theorem alignmentForcePV_eq_integral_of_lt_half {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < 1 / 2) {r : PeriodicTorus d → ℝ}
    {U : PeriodicTorus d → EuclideanSpace ℝ (Fin d)} (hr : IsC1Torus r) (hU : IsC2Torus U)
    (x : PeriodicTorus d) :
    alignmentForcePV lam r U x =
      ∫ y : PeriodicTorus d, (periodicFracKernel lam (x - y) * r y) • (U y - U x) := by
  have hlam1 : lam < 1 := by linarith
  have hkern1 := integrable_norm_mul_periodicFracKernel_of_lt_half (d := d) hlam0 hlam
  let G : PeriodicTorus d → EuclideanSpace ℝ (Fin d) :=
    fun y ↦ (periodicFracKernel lam (x - y) * r y) • (U y - U x)
  have hG_int : Integrable G volume := by
    have hmeas : AEStronglyMeasurable G volume :=
      ((measurable_periodicFracKernel lam).comp (measurable_const.sub measurable_id) |>.mul
        hr.continuous.measurable).aestronglyMeasurable.smul
        (hU.isC1Torus.continuous.sub continuous_const).aestronglyMeasurable
    have hdom : Integrable (fun y : PeriodicTorus d ↦
        (torusC1Norm r * torusC1Norm U) *
          (‖torusCenteredRep (x - y)‖ * periodicFracKernel lam (x - y))) volume :=
      (integrable_comp_sub_left_periodicTorus hkern1 x).const_mul (torusC1Norm r * torusC1Norm U)
    refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, norm_mul, Real.norm_of_nonneg (periodicFracKernel_nonneg lam _)]
    have hUsub : ‖U y - U x‖ ≤ torusC1Norm U * ‖torusCenteredRep (x - y)‖ := by
      have hlip := norm_sub_le_of_isC1Torus hU.isC1Torus y x
      have hneg : ‖torusCenteredRep (y - x)‖ = ‖torusCenteredRep (x - y)‖ := by
        rw [← neg_sub x y, norm_torusCenteredRep_neg]
      rwa [hneg] at hlip
    calc periodicFracKernel lam (x - y) * ‖r y‖ * ‖U y - U x‖
        ≤ periodicFracKernel lam (x - y) * torusC1Norm r *
            (torusC1Norm U * ‖torusCenteredRep (x - y)‖) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (norm_le_torusC1Norm hr y)
            (periodicFracKernel_nonneg lam _)) hUsub (norm_nonneg _)
            (mul_nonneg (periodicFracKernel_nonneg lam _) (torusC1Norm_nonneg hr))
      _ = (torusC1Norm r * torusC1Norm U) *
            (‖torusCenteredRep (x - y)‖ * periodicFracKernel lam (x - y)) := by ring
  have hlim1 := tendsto_alignmentForceTrunc_alignmentForcePV hlam0 hlam1 hr hU x
  have hlim2 : Tendsto (fun δ : ℝ ↦ alignmentForceTrunc lam δ r U x) (𝓝[>] 0) (𝓝 (∫ y, G y)) := by
    have hms : ∀ δ : ℝ, MeasurableSet {y : PeriodicTorus d | δ ≤ ‖torusCenteredRep (x - y)‖} :=
      fun δ ↦ measurableSet_le measurable_const
        (measurable_torusCenteredRep.comp (measurable_const.sub measurable_id)).norm
    simp_rw [alignmentForceTrunc_def, ← integral_indicator (hms _)]
    refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖G y‖)
      (Eventually.of_forall fun δ ↦ hG_int.aestronglyMeasurable.indicator (hms δ))
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun y ↦ norm_indicator_le_norm_self G y)
      hG_int.norm ?_
    have hae : ∀ᵐ y : PeriodicTorus d ∂volume, y ≠ x := by
      rw [ae_iff]
      simpa [Classical.not_not] using volume_singleton_periodicTorus_eq_zero x
    filter_upwards [hae] with y hy
    refine tendsto_const_nhds.congr' ?_
    have hpos : 0 < ‖torusCenteredRep (x - y)‖ :=
      norm_pos_iff.mpr (mt torusCenteredRep_eq_zero_iff.mp (sub_ne_zero.mpr hy.symm))
    filter_upwards [Ioo_mem_nhdsGT hpos] with δ hδ
    simp [G, hδ.2.le]
  exact tendsto_nhds_unique hlim1 hlim2

/-! ### 3. Quadratic Lipschitz-kernel estimate for $C^1(\mathbb{T}^d)$ fields -/

/-- Integrability of $\|U(x) - U(y)\|^2 \kappa_\lambda(x - y)$ in $y \in \mathbb{T}^d$ for
$U \in C^1(\mathbb{T}^d)$ and $0 < \lambda < 1$. -/
theorem integrable_norm_sub_sq_mul_periodicFracKernel_of_isC1Torus {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : PeriodicTorus d → E} (hU : IsC1Torus U) (x : PeriodicTorus d) :
    Integrable (fun y : PeriodicTorus d ↦ ‖U x - U y‖ ^ 2 * periodicFracKernel lam (x - y))
      volume := by
  have hmeas : AEStronglyMeasurable
      (fun y : PeriodicTorus d ↦ ‖U x - U y‖ ^ 2 * periodicFracKernel lam (x - y)) volume :=
    (((continuous_const.sub hU.continuous).norm.pow 2).aestronglyMeasurable).mul
      ((measurable_periodicFracKernel lam).comp (measurable_const.sub measurable_id)
        |>.aestronglyMeasurable)
  have hdom : Integrable (fun y : PeriodicTorus d ↦
      torusC1Norm U ^ 2 * (‖torusCenteredRep (x - y)‖ ^ 2 * periodicFracKernel lam (x - y)))
      volume :=
    (integrable_comp_sub_left_periodicTorus
      (integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1) x).const_mul _
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (periodicFracKernel_nonneg lam _))]
  have hlip := norm_sub_le_of_isC1Torus hU x y
  calc ‖U x - U y‖ ^ 2 * periodicFracKernel lam (x - y)
      ≤ (torusC1Norm U * ‖torusCenteredRep (x - y)‖) ^ 2 * periodicFracKernel lam (x - y) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
          (periodicFracKernel_nonneg lam _)
    _ = torusC1Norm U ^ 2 * (‖torusCenteredRep (x - y)‖ ^ 2 * periodicFracKernel lam (x - y)) := by
        ring

/-- Uniform quadratic Lipschitz-kernel bound
$\int_{\mathbb{T}^d} \|U(x) - U(y)\|^2 \kappa_\lambda(x - y)\,dy \le
\|U\|_{C^1}^2 \int_{\mathbb{T}^d} \|z_{\mathrm{rep}}\|^2 \kappa_\lambda(z)\,dz$. -/
theorem integral_norm_sub_sq_mul_periodicFracKernel_le {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : PeriodicTorus d → E} (hU : IsC1Torus U) (x : PeriodicTorus d) :
    ∫ y : PeriodicTorus d, ‖U x - U y‖ ^ 2 * periodicFracKernel lam (x - y) ≤
      torusC1Norm U ^ 2 *
        ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z := by
  have hint := integrable_norm_sub_sq_mul_periodicFracKernel_of_isC1Torus hlam0 hlam1 hU x
  have hkern := integrable_norm_sq_mul_periodicFracKernel (d := d) hlam0 hlam1
  have hsub : ∫ y : PeriodicTorus d,
      ‖torusCenteredRep (x - y)‖ ^ 2 * periodicFracKernel lam (x - y) =
      ∫ z : PeriodicTorus d, ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z :=
    integral_sub_left_periodicTorus
      (fun z ↦ ‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) x
  rw [← hsub, ← integral_const_mul]
  refine integral_mono hint
    ((integrable_comp_sub_left_periodicTorus hkern x).const_mul _) fun y ↦ ?_
  have hlip := norm_sub_le_of_isC1Torus hU x y
  calc ‖U x - U y‖ ^ 2 * periodicFracKernel lam (x - y)
      ≤ (torusC1Norm U * ‖torusCenteredRep (x - y)‖) ^ 2 * periodicFracKernel lam (x - y) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hlip 2)
          (periodicFracKernel_nonneg lam _)
    _ = torusC1Norm U ^ 2 * (‖torusCenteredRep (x - y)‖ ^ 2 * periodicFracKernel lam (x - y)) := by
        ring

/-! ### 4. Sinusoidal shear-eigenmode eigenvalue and exact alignment evaluation -/

/-- Exact positive alignment eigenvalue
$c_\lambda := \int_{\mathbb{T}^d} (1 - \cos(z_{\mathrm{rep}, 0})) \kappa_\lambda(z)\,dz$
for first-coordinate Fourier modes on $\mathbb{T}^d$. -/
noncomputable def alignmentEigenvalue (d : ℕ) [NeZero d] (lam : ℝ) : ℝ :=
  ∫ z : PeriodicTorus d,
    (1 - Real.cos (torusCenteredRep z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)) *
      periodicFracKernel lam z

lemma alignmentEigenvalue_def (d : ℕ) [NeZero d] (lam : ℝ) :
    alignmentEigenvalue d lam =
      ∫ z : PeriodicTorus d,
        (1 - Real.cos (torusCenteredRep z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)) *
          periodicFracKernel lam z := by rfl

private lemma one_sub_cos_le_half_sq (θ : ℝ) : 1 - Real.cos θ ≤ (1 / 2 : ℝ) * θ ^ 2 := by
  have hcos : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have h2 := Real.cos_two_mul' (θ / 2)
    have hsq := Real.sin_sq_add_cos_sq (θ / 2)
    have hθ : 2 * (θ / 2) = θ := by ring
    rw [hθ] at h2; linarith
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := by
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1)
      (fun t _ ↦ Real.differentiable_sin t)
      (fun t _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one t)
      convex_univ (mem_univ (0 : ℝ)) (mem_univ (θ / 2))
    simpa [Real.sin_zero, Real.norm_eq_abs, abs_div] using hmvt
  have hsin2 : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    nlinarith [sq_abs (Real.sin (θ / 2)), sq_abs (θ / 2), abs_nonneg (Real.sin (θ / 2)),
      abs_nonneg (θ / 2)]
  nlinarith

private lemma exists_int_two_pi_eq_sub_of_coe_eq {a b : ℝ}
    (h : (a : AddCircle (2 * Real.pi)) = (b : AddCircle (2 * Real.pi))) :
    ∃ k : ℤ, a = b - (k : ℝ) * (2 * Real.pi) := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h
  rcases h with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have hk' : (k : ℝ) * (2 * Real.pi) = -a + b := by simpa [zsmul_eq_mul] using hk
  linarith

/-- Integrability of $(1 - \cos(z_{\mathrm{rep}, 0})) \kappa_\lambda(z)$ for $0 < \lambda < 1$. -/
theorem integrable_alignmentEigenvalue_integrand {d : ℕ} [NeZero d] {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    Integrable (fun z : PeriodicTorus d ↦
      (1 - Real.cos (torusCenteredRep z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)) *
        periodicFracKernel lam z) volume := by
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hmeas : AEStronglyMeasurable (fun z : PeriodicTorus d ↦
      (1 - Real.cos (torusCenteredRep z i0)) * periodicFracKernel lam z) volume :=
    ((measurable_const.sub (Real.continuous_cos.measurable.comp
      ((EuclideanSpace.proj i0).continuous.measurable.comp measurable_torusCenteredRep))).mul
      (measurable_periodicFracKernel lam)).aestronglyMeasurable
  refine ((integrable_norm_sq_mul_periodicFracKernel hlam0 hlam1).const_mul (1 / 2 : ℝ)).mono'
    hmeas (Eventually.of_forall fun z ↦ ?_)
  have hnn : 0 ≤ 1 - Real.cos (torusCenteredRep z i0) := sub_nonneg.mpr (Real.cos_le_one _)
  rw [Real.norm_of_nonneg (mul_nonneg hnn (periodicFracKernel_nonneg lam z))]
  have hcoord : (torusCenteredRep z i0) ^ 2 ≤ ‖torusCenteredRep z‖ ^ 2 := by
    have hle := PiLp.norm_apply_le (torusCenteredRep z) i0
    simpa [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc (1 - Real.cos (torusCenteredRep z i0)) * periodicFracKernel lam z
      ≤ ((1 / 2 : ℝ) * (torusCenteredRep z i0) ^ 2) * periodicFracKernel lam z :=
        mul_le_mul_of_nonneg_right (one_sub_cos_le_half_sq _) (periodicFracKernel_nonneg lam z)
    _ ≤ ((1 / 2 : ℝ) * ‖torusCenteredRep z‖ ^ 2) * periodicFracKernel lam z :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcoord (by positivity))
          (periodicFracKernel_nonneg lam z)
    _ = (1 / 2 : ℝ) * (‖torusCenteredRep z‖ ^ 2 * periodicFracKernel lam z) := by ring

/-- Strict positivity $c_\lambda > 0$ of the sinusoidal shear-mode alignment eigenvalue for all
$d \ge 1$ and $0 < \lambda < 1$. -/
theorem alignmentEigenvalue_pos {d : ℕ} [NeZero d] {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    0 < alignmentEigenvalue d lam := by
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  set f : PeriodicTorus d → ℝ :=
    fun z ↦ (1 - Real.cos (torusCenteredRep z i0)) * periodicFracKernel lam z
  have hf_int := integrable_alignmentEigenvalue_integrand (d := d) hlam0 hlam1
  have hf_nn : ∀ z : PeriodicTorus d, 0 ≤ f z := fun z ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (periodicFracKernel_nonneg lam z)
  have hne : ∫ z : PeriodicTorus d, f z ≠ 0 := by
    intro h0
    have hae : f =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hf_nn hf_int).mp h0
    let U : Set (PeriodicTorus d) :=
      {z : PeriodicTorus d | Real.cos (torusCenteredRep z i0) < 1 / 2}
    have hU_open : IsOpen U := by
      have hcont : Continuous (fun z : PeriodicTorus d ↦ Real.cos (torusCenteredRep z i0)) := by
        rw [← continuous_torusLift_iff]
        have hlift : torusLift (fun z : PeriodicTorus d ↦ Real.cos (torusCenteredRep z i0)) =
            fun y : EuclideanSpace ℝ (Fin d) ↦ Real.cos (y i0) := by
          ext y
          rw [torusLift_apply]
          have hcoe : ((torusCenteredRep (torusQuot y) i0 : ℝ) : AddCircle (2 * Real.pi)) =
              (y i0 : AddCircle (2 * Real.pi)) := by
            have := congrFun (torusQuot_torusCenteredRep (torusQuot y)) i0
            simpa only [torusQuot_apply] using this
          obtain ⟨k, hk⟩ := exists_int_two_pi_eq_sub_of_coe_eq hcoe
          rw [hk, Real.cos_sub_int_mul_two_pi]
        rw [hlift]
        exact Real.continuous_cos.comp (EuclideanSpace.proj i0).continuous
      exact isOpen_lt hcont continuous_const
    have hU_ne : U.Nonempty := by
      refine ⟨torusQuot (EuclideanSpace.single i0 Real.pi), ?_⟩
      have hval : Real.cos (torusCenteredRep (torusQuot (EuclideanSpace.single i0 Real.pi)) i0) =
          Real.cos Real.pi := by
        have hcoe : ((torusCenteredRep (torusQuot (EuclideanSpace.single i0 Real.pi)) i0 : ℝ) :
            AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
          have := congrFun
            (torusQuot_torusCenteredRep (torusQuot (EuclideanSpace.single i0 Real.pi))) i0
          simpa only [torusQuot_apply] using this.trans (by simp)
        obtain ⟨k, hk⟩ := exists_int_two_pi_eq_sub_of_coe_eq hcoe
        rw [hk, Real.cos_sub_int_mul_two_pi]
      change Real.cos (torusCenteredRep (torusQuot (EuclideanSpace.single i0 Real.pi)) i0) < 1 / 2
      rw [hval, Real.cos_pi]; norm_num
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hpos_on : ∀ z ∈ U, 0 < f z := fun z hz ↦ by
      have hz0 : z ≠ 0 := by
        intro h0z; subst h0z
        have : Real.cos (torusCenteredRep (0 : PeriodicTorus d) i0) = 1 := by simp
        linarith [show Real.cos (torusCenteredRep (0 : PeriodicTorus d) i0) < 1 / 2 from hz]
      exact mul_pos (by linarith [show Real.cos (torusCenteredRep z i0) < 1 / 2 from hz])
        (periodicFracKernel_pos_of_ne_zero hlam0 hz0)
    have hsub : U ⊆ {z : PeriodicTorus d | f z ≠ 0} := fun z hz ↦ (hpos_on z hz).ne'
    have hvol0 : volume {z : PeriodicTorus d | f z ≠ 0} = 0 := by
      simpa [EventuallyEq, ae_iff] using hae
    exact hU_pos.ne' (measure_mono_null hsub hvol0)
  exact lt_of_le_of_ne (integral_nonneg hf_nn) hne.symm

private lemma sin_torusCenteredRep_add {d : ℕ} [NeZero d] (x z : PeriodicTorus d) :
    Real.sin (torusCenteredRep (x + z) ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) =
      Real.sin (torusCenteredRep x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ +
        torusCenteredRep z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) := by
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hcoe : ((torusCenteredRep (x + z) i0 : ℝ) : AddCircle (2 * Real.pi)) =
      ((torusCenteredRep x i0 + torusCenteredRep z i0 : ℝ) : AddCircle (2 * Real.pi)) := by
    have h1 := congrFun (torusQuot_torusCenteredRep (x + z)) i0
    have h2 := congrFun (torusQuot_torusCenteredRep x) i0
    have h3 := congrFun (torusQuot_torusCenteredRep z) i0
    simp only [torusQuot_apply, Pi.add_apply] at h1 h2 h3
    rw [h1, QuotientAddGroup.mk_add, h2, h3]
  obtain ⟨k, hk⟩ := exists_int_two_pi_eq_sub_of_coe_eq hcoe
  rw [hk, Real.sin_sub_int_mul_two_pi]

private lemma sin_torusCenteredRep_sub {d : ℕ} [NeZero d] (x z : PeriodicTorus d) :
    Real.sin (torusCenteredRep (x - z) ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) =
      Real.sin (torusCenteredRep x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩ -
        torusCenteredRep z ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩) := by
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hcoe : ((torusCenteredRep (x - z) i0 : ℝ) : AddCircle (2 * Real.pi)) =
      ((torusCenteredRep x i0 - torusCenteredRep z i0 : ℝ) : AddCircle (2 * Real.pi)) := by
    have h1 := congrFun (torusQuot_torusCenteredRep (x - z)) i0
    have h2 := congrFun (torusQuot_torusCenteredRep x) i0
    have h3 := congrFun (torusQuot_torusCenteredRep z) i0
    simp only [torusQuot_apply, Pi.sub_apply] at h1 h2 h3
    rw [h1, QuotientAddGroup.mk_sub, h2, h3]
  obtain ⟨k, hk⟩ := exists_int_two_pi_eq_sub_of_coe_eq hcoe
  rw [hk, Real.sin_sub_int_mul_two_pi]

/-- Exact alignment force evaluation on a sinusoidal shear mode: for constant density $r \equiv r_0$
and $\mathbf{U}(x) = (a \sin(x_{\mathrm{rep}, 0}))\,\mathbf{w}$,
$$\mathrm{P.V.}\int_{\mathbb{T}^d} (\mathbf{U}(y) - \mathbf{U}(x)) \kappa_\lambda(x - y) r_0\,dy
= -(r_0 c_\lambda)\,\mathbf{U}(x).$$ -/
theorem alignmentForcePV_const_density_sin_mode {d : ℕ} [NeZero d] {lam : ℝ}
    (r₀ a : ℝ) (w : EuclideanSpace ℝ (Fin d)) (x : PeriodicTorus d) :
    alignmentForcePV lam (fun _ ↦ r₀)
      (fun y ↦ (a * Real.sin (torusCenteredRep y ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)) • w) x =
      -(r₀ * alignmentEigenvalue d lam) •
        ((a * Real.sin (torusCenteredRep x ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩)) • w) := by
  set i0 : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  rw [alignmentForcePV_def]
  have hpoint : ∀ z : PeriodicTorus d,
      alignmentForceSymIntegrand lam (fun _ ↦ r₀)
        (fun y ↦ (a * Real.sin (torusCenteredRep y i0)) • w) x z =
      ((1 - Real.cos (torusCenteredRep z i0)) * periodicFracKernel lam z) •
        (-(r₀ * (a * Real.sin (torusCenteredRep x i0))) • w) := fun z ↦ by
    rw [alignmentForceSymIntegrand_def, sin_torusCenteredRep_add, sin_torusCenteredRep_sub]
    have htrig : Real.sin (torusCenteredRep x i0 + torusCenteredRep z i0) +
        Real.sin (torusCenteredRep x i0 - torusCenteredRep z i0) -
        2 * Real.sin (torusCenteredRep x i0) =
        -2 * (1 - Real.cos (torusCenteredRep z i0)) * Real.sin (torusCenteredRep x i0) := by
      rw [Real.sin_add, Real.sin_sub]; ring
    rw [← sub_smul, ← sub_smul, smul_smul, smul_smul, ← add_smul, smul_smul, smul_smul]
    congr 1
    calc (1 / 2 : ℝ) * periodicFracKernel lam z *
          (r₀ * (a * Real.sin (torusCenteredRep x i0 + torusCenteredRep z i0) -
              a * Real.sin (torusCenteredRep x i0)) +
            r₀ * (a * Real.sin (torusCenteredRep x i0 - torusCenteredRep z i0) -
              a * Real.sin (torusCenteredRep x i0)))
        = (1 / 2 : ℝ) * periodicFracKernel lam z * (r₀ * a *
            (Real.sin (torusCenteredRep x i0 + torusCenteredRep z i0) +
              Real.sin (torusCenteredRep x i0 - torusCenteredRep z i0) -
              2 * Real.sin (torusCenteredRep x i0))) := by ring
      _ = (1 / 2 : ℝ) * periodicFracKernel lam z * (r₀ * a *
            (-2 * (1 - Real.cos (torusCenteredRep z i0)) * Real.sin (torusCenteredRep x i0))) := by
          rw [htrig]
      _ = (1 - Real.cos (torusCenteredRep z i0)) * periodicFracKernel lam z *
            -(r₀ * (a * Real.sin (torusCenteredRep x i0))) := by ring
  simp_rw [hpoint]
  rw [integral_smul_const, alignmentEigenvalue_def, smul_smul, smul_smul]
  congr 1; ring

end Papers.arxiv_2412_09590
