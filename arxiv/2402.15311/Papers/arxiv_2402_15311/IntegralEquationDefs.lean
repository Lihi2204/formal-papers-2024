module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_15311.RadialCalculus
public import Papers.arxiv_2402_15311.TorusLift

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlocal Kuramoto Integral Equation: Operators, Periodicity, and Picard Contraction

Formalizes the nonlocal sinusoidal spatial operator `nonlocalSinOp`, the time-integrated Picard
operator `nonlocalPicardMap`, the linear comparison operator `nonlocalLinearOp`, spatial
$C^1$ differentiation and Lipschitz bounds for `nonlocalSinOp`, periodicity and pseudo-periodicity
preservation (`lem:periodic`), and the Bielecki-weighted Banach contraction framework on
$[0, T] \times \mathbb{R}^d$ (`prop.existence`).

## Main declarations

- `nonlocalSinOp`, `nonlocalPicardMap`, `nonlocalLinearOp`: nonlocal sinusoidal operator
  $(\sigma_d \varepsilon^{d+2})^{-1} \int \sin(u(y) - u(x))\, K((y-x)/\varepsilon)\, dy$,
  Picard fixed-point operator, and weighted
  linear comparison operator.
- `abs_nonlocalSinOp_le`, `hasFDerivAt_nonlocalSinOp`, `fderiv_nonlocalSinOp`,
  `contDiff_one_nonlocalSinOp`, `norm_fderiv_nonlocalSinOp_le`, `abs_nonlocalSinOp_sub_le`,
  `norm_fderiv_nonlocalSinOp_sub_le`: boundedness, spatial $C^1$ differentiability, derivative
  bounds, and $C^0$/$C^1$ Lipschitz estimates for `nonlocalSinOp`.
- `isPeriodicTorus_nonlocalSinOp`, `isPseudoPeriodicWith_nonlocalPicardMap`: $2\pi$-periodicity of
  `nonlocalSinOp` and pseudo-periodicity preservation of `nonlocalPicardMap` (`lem:periodic`).
- `BieleckiPicardState`, `picardClampIcc`, `initPicardState`: complete Bielecki-weighted $C^1$
  trajectory space on $[0, T]$ (`prop.existence`).

## Source correspondence (`main_black.tex`)

- Lines 529--555:
  `nonlocalSinOp`, `nonlocalPicardMap`.
- Lines 594--610: `isPeriodicTorus_nonlocalSinOp`,
  `isPseudoPeriodicWith_nonlocalPicardMap`.
- Lines 613--703: `BieleckiPicardState`,
  `picardClampIcc`, `initPicardState`.
- Lines 720--723: `nonlocalLinearOp`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2402_15311

/-! ### Nonlocal sinusoidal, Picard, and linear comparison operators -/

/-- Nonlocal sinusoidal operator
$(\sigma_d \varepsilon^{d+2})^{-1}
  \int_{\mathbb{R}^d} \sin(u(y) - u(x))\, K((y - x)/\varepsilon)\, dy$
appearing on the right-hand side of the integral equation. -/
noncomputable def nonlocalSinOp (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (unitBallVolume d * ε ^ (d + 2))⁻¹ *
    ∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x))

/-- Definitional expansion of `nonlocalSinOp`. -/
theorem nonlocalSinOp_def (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalSinOp d K ε u x =
      (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) := rfl

@[simp, grind =]
theorem nonlocalSinOp_apply (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalSinOp d K ε u x =
      (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) := rfl

/-- Time-integrated Picard fixed-point operator
$F_{u_0}(u)(t, x) = u_0(x) + \int_0^t \mathcal{N}_\varepsilon(u(s))(x)\, ds$. -/
noncomputable def nonlocalPicardMap (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u₀ x + ∫ s in (0 : ℝ)..t, nonlocalSinOp d K ε (u s) x

/-- Definitional expansion of `nonlocalPicardMap`. -/
theorem nonlocalPicardMap_def (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPicardMap d K ε u₀ u t x =
      u₀ x + ∫ s in (0 : ℝ)..t, nonlocalSinOp d K ε (u s) x := rfl

@[simp, grind =]
theorem nonlocalPicardMap_apply (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPicardMap d K ε u₀ u t x =
      u₀ x + ∫ s in (0 : ℝ)..t, nonlocalSinOp d K ε (u s) x := rfl

/-- Value of `nonlocalPicardMap` at initial time $t = 0$. -/
theorem nonlocalPicardMap_zero (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalPicardMap d K ε u₀ u 0 x = u₀ x := by
  simp

/-- Weighted nonlocal linear difference operator
$\mathcal{L}_\psi f(x) = (\sigma_d \varepsilon^{d+2})^{-1}
  \int_{\mathbb{R}^d} \psi(x, y)(f(y) - f(x)) K((y - x)/\varepsilon)\, dy$
used in the comparison principle. -/
noncomputable def nonlocalLinearOp (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (unitBallVolume d * ε ^ (d + 2))⁻¹ *
    ∫ y, ψ x y * (f y - f x) * K (ε⁻¹ • (y - x))

/-- Definitional expansion of `nonlocalLinearOp`. -/
theorem nonlocalLinearOp_def (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalLinearOp d K ε ψ f x =
      (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ∫ y, ψ x y * (f y - f x) * K (ε⁻¹ • (y - x)) := rfl

@[simp, grind =]
theorem nonlocalLinearOp_apply (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    nonlocalLinearOp d K ε ψ f x =
      (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ∫ y, ψ x y * (f y - f x) * K (ε⁻¹ • (y - x)) := rfl

/-! ### Boundedness, spatial $C^1$ calculus, and Lipschitz estimates for `nonlocalSinOp` -/

section NonlocalOpCalculus

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma scaleFactor_pos (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < (unitBallVolume d * ε ^ (d + 2))⁻¹ :=
  inv_pos.mpr (mul_pos (unitBallVolume_pos d) (pow_pos hε (d + 2)))

private lemma scaleFactor_mul_eps_pow (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (unitBallVolume d * ε ^ (d + 2))⁻¹ * ε ^ d = (unitBallVolume d * ε ^ 2)⁻¹ := by
  have hvol : unitBallVolume d ≠ 0 := unitBallVolume_ne_zero d
  have hε0 : ε ≠ 0 := hε.ne'
  rw [pow_add]
  field_simp [hvol, hε0]

/-- Integrability of $y \mapsto \sin(u(y) - u(x))\, K(\varepsilon^{-1}(y - x))$ for any continuous
$u$ and interaction kernel $K$. -/
theorem integrable_sin_sub_mul_rescaled (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u)
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable
      (fun y ↦ Real.sin (u y - u x) * K (ε⁻¹ • (y - x))) MeasureTheory.volume := by
  have hK_res := hK.integrable_rescaled x hε
  refine hK_res.mono'
    (((Real.continuous_sin.comp (hu.sub continuous_const)).aestronglyMeasurable).mul
      hK_res.aestronglyMeasurable)
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
  exact mul_le_of_le_one_left (hK.nonneg _) (Real.abs_sin_le_one _)

/-- Uniform pointwise bound $|\mathcal{N}_\varepsilon(u)(x)| \le (\sigma_d \varepsilon^2)^{-1}$. -/
theorem abs_nonlocalSinOp_le (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u)
    (x : EuclideanSpace ℝ (Fin d)) :
    |nonlocalSinOp d K ε u x| ≤ (unitBallVolume d * ε ^ 2)⁻¹ := by
  have hsf := scaleFactor_pos d hε
  rw [nonlocalSinOp_apply, abs_mul, abs_of_pos hsf, ← Real.norm_eq_abs]
  have hint_le :
      ‖∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x))‖ ≤ ε ^ d := by
    calc
      ‖∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x))‖
        ≤ ∫ y, ‖Real.sin (u y - u x) * K (ε⁻¹ • (y - x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, K (ε⁻¹ • (y - x)) := by
          refine integral_mono (integrable_sin_sub_mul_rescaled hK hε hu x).norm
            (hK.integrable_rescaled x hε) fun y ↦ ?_
          dsimp only
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
          exact mul_le_of_le_one_left (hK.nonneg _) (Real.abs_sin_le_one _)
      _ = ε ^ d := hK.integral_rescaled x hε
  calc
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ‖∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x))‖
      ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ * ε ^ d :=
        mul_le_mul_of_nonneg_left hint_le hsf.le
    _ = (unitBallVolume d * ε ^ 2)⁻¹ := scaleFactor_mul_eps_pow d hε

/-- A pseudo-periodic $C^1$ function on $\mathbb{R}^d$ has globally bounded Fréchet derivative. -/
theorem bddAbove_norm_fderiv_of_isPseudoPeriodicWith {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hu_per : IsPseudoPeriodicWith u k) (hu_c1 : ContDiff ℝ 1 u) :
    ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖fderiv ℝ u x‖ ≤ C := by
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖fderiv ℝ u x‖ :=
    (hu_c1.continuous_fderiv one_ne_zero).norm
  rcases (isCompact_torusBox d).exists_isMaxOn (torusBox_nonempty d) hcont.continuousOn with
    ⟨x₀, _, hmax⟩
  refine ⟨‖fderiv ℝ u x₀‖, fun x ↦ ?_⟩
  rcases torusMod_sub_eq_period x with ⟨m, hm⟩
  have hx : x = torusMod x + periodShift m := by rw [← hm, add_sub_cancel]
  conv_lhs => rw [hx, hu_per.fderiv_periodic]
  exact hmax (torusMod_mem_torusBox x)

private noncomputable def sinDiffKernel {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sin (u p.2 - u p.1)

private noncomputable def scaledKernel {d : ℕ}
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (unitBallVolume d * ε ^ (d + 2))⁻¹ * K (ε⁻¹ • z)

private lemma contDiff_sinDiffKernel {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) : ContDiff ℝ 1 (sinDiffKernel u) :=
  Real.contDiff_sin.comp ((hu_c1.comp contDiff_snd).sub (hu_c1.comp contDiff_fst))

private lemma hasFDerivAt_sinDiffKernel_fst {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x' ↦ sinDiffKernel u (x', y))
      (Real.cos (u y - u x) • (-fderiv ℝ u x)) x := by
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  have hsub : HasFDerivAt (fun x' ↦ u y - u x') (-fderiv ℝ u x) x :=
    ((hasFDerivAt_const (u y) x).sub (hu_diff x).hasFDerivAt).congr_fderiv (zero_sub _)
  exact (Real.hasDerivAt_sin (u y - u x)).comp_hasFDerivAt x hsub

private lemma hasFDerivAt_sinDiffKernel_snd {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) (x y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y' ↦ sinDiffKernel u (x, y'))
      (Real.cos (u y - u x) • fderiv ℝ u y) y := by
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  have hsub : HasFDerivAt (fun y' ↦ u y' - u x) (fderiv ℝ u y) y :=
    ((hu_diff y).hasFDerivAt.sub (hasFDerivAt_const (u x) y)).congr_fderiv (sub_zero _)
  exact (Real.hasDerivAt_sin (u y - u x)).comp_hasFDerivAt y hsub

private lemma norm_fderiv_sinDiffKernel_le {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_c1 : ContDiff ℝ 1 u) {B : ℝ} (hB_nonneg : 0 ≤ B)
    (hB : ∀ z, ‖fderiv ℝ u z‖ ≤ B)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (sinDiffKernel u) p‖ ≤ 2 * B := by
  let E := EuclideanSpace ℝ (Fin d)
  have hu_diff : Differentiable ℝ u := hu_c1.differentiable one_ne_zero
  have hsub : HasFDerivAt (fun q : E × E ↦ u q.2 - u q.1)
      ((fderiv ℝ u p.2).comp (ContinuousLinearMap.snd ℝ E E) -
        (fderiv ℝ u p.1).comp (ContinuousLinearMap.fst ℝ E E)) p :=
    ((hu_diff p.2).hasFDerivAt.comp p hasFDerivAt_snd).sub
      ((hu_diff p.1).hasFDerivAt.comp p hasFDerivAt_fst)
  have htot : HasFDerivAt (sinDiffKernel u)
      (Real.cos (u p.2 - u p.1) •
        ((fderiv ℝ u p.2).comp (ContinuousLinearMap.snd ℝ E E) -
          (fderiv ℝ u p.1).comp (ContinuousLinearMap.fst ℝ E E))) p :=
    (Real.hasDerivAt_sin (u p.2 - u p.1)).comp_hasFDerivAt p hsub
  rw [htot.fderiv, norm_smul, Real.norm_eq_abs]
  calc
    |Real.cos (u p.2 - u p.1)| *
        ‖(fderiv ℝ u p.2).comp (ContinuousLinearMap.snd ℝ E E) -
          (fderiv ℝ u p.1).comp (ContinuousLinearMap.fst ℝ E E)‖
      ≤ 1 * (‖(fderiv ℝ u p.2).comp (ContinuousLinearMap.snd ℝ E E)‖ +
          ‖(fderiv ℝ u p.1).comp (ContinuousLinearMap.fst ℝ E E)‖) :=
        mul_le_mul (Real.abs_cos_le_one _) (norm_sub_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ 1 * (‖fderiv ℝ u p.2‖ * ‖ContinuousLinearMap.snd ℝ E E‖ +
          ‖fderiv ℝ u p.1‖ * ‖ContinuousLinearMap.fst ℝ E E‖) := by
        gcongr
        · exact ContinuousLinearMap.opNorm_comp_le _ _
        · exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (B * 1 + B * 1) := by
        have hsnd : ‖ContinuousLinearMap.snd ℝ E E‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
            by rw [one_mul]; exact norm_snd_le v
        have hfst : ‖ContinuousLinearMap.fst ℝ E E‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
            by rw [one_mul]; exact norm_fst_le v
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul (hB p.2) hsnd (norm_nonneg _) hB_nonneg)
            (mul_le_mul (hB p.1) hfst (norm_nonneg _) hB_nonneg))
          zero_le_one
    _ = 2 * B := by ring

private lemma integrable_scaledKernel (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε) :
    MeasureTheory.Integrable (scaledKernel K ε) MeasureTheory.volume :=
  (hK.integrable.comp_smul (inv_ne_zero hε.ne')).const_mul _

private lemma shiftedKernelIntegral_sinDiffKernel (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (ε : ℝ) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    shiftedKernelIntegral (sinDiffKernel u) (scaledKernel K ε) = nonlocalSinOp d K ε u := by
  ext x
  simp only [shiftedKernelIntegral_apply, nonlocalSinOp_apply, sinDiffKernel, scaledKernel]
  rw [← integral_const_mul]
  congr 1; ext y; ring

/-- Fréchet derivative of `nonlocalSinOp d K ε u` for a pseudo-periodic $C^1$ function $u$. -/
theorem hasFDerivAt_nonlocalSinOp (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu_per : IsPseudoPeriodicWith u k) (hu_c1 : ContDiff ℝ 1 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (nonlocalSinOp d K ε u)
      ((unitBallVolume d * ε ^ (d + 2))⁻¹ •
        ∫ y, K (ε⁻¹ • (y - x)) •
          (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x))) x := by
  rcases bddAbove_norm_fderiv_of_isPseudoPeriodicWith hu_per hu_c1 with ⟨B, hB⟩
  let B' := max B 0
  have hB' : ∀ z, ‖fderiv ℝ u z‖ ≤ B' := fun z ↦ (hB z).trans (le_max_left B 0)
  have hderiv := hasFDerivAt_shiftedKernelIntegral (contDiff_sinDiffKernel hu_c1)
    ⟨1, fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
    ⟨2 * B', norm_fderiv_sinDiffKernel_le hu_c1 (le_max_right B 0) hB'⟩
    (integrable_scaledKernel hK hε) x
  rw [shiftedKernelIntegral_sinDiffKernel] at hderiv
  refine hderiv.congr_fderiv ?_
  have hcongr :
      (fun y ↦ scaledKernel K ε (y - x) •
        (fderiv ℝ (fun x' ↦ sinDiffKernel u (x', y)) x +
          fderiv ℝ (fun y' ↦ sinDiffKernel u (x, y')) y)) =
      fun y ↦ (unitBallVolume d * ε ^ (d + 2))⁻¹ •
        (K (ε⁻¹ • (y - x)) •
          (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x))) := by
    ext y
    rw [(hasFDerivAt_sinDiffKernel_fst hu_c1 x y).fderiv,
      (hasFDerivAt_sinDiffKernel_snd hu_c1 x y).fderiv]
    dsimp only [scaledKernel]
    rw [mul_smul]
    congr 2
    rw [← smul_add, neg_add_eq_sub]
  rw [hcongr, integral_smul]

/-- Explicit formula for `fderiv ℝ (nonlocalSinOp d K ε u) x`. -/
theorem fderiv_nonlocalSinOp (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu_per : IsPseudoPeriodicWith u k) (hu_c1 : ContDiff ℝ 1 u)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (nonlocalSinOp d K ε u) x =
      (unitBallVolume d * ε ^ (d + 2))⁻¹ •
        ∫ y, K (ε⁻¹ • (y - x)) •
          (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)) :=
  (hasFDerivAt_nonlocalSinOp hK hε hu_per hu_c1 x).fderiv

/-- Spatial $C^1$ regularity of `nonlocalSinOp d K ε u` for pseudo-periodic $u \in C^1$. -/
theorem contDiff_one_nonlocalSinOp (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu_per : IsPseudoPeriodicWith u k) (hu_c1 : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (nonlocalSinOp d K ε u) := by
  rcases bddAbove_norm_fderiv_of_isPseudoPeriodicWith hu_per hu_c1 with ⟨B, hB⟩
  let B' := max B 0
  have hB' : ∀ z, ‖fderiv ℝ u z‖ ≤ B' := fun z ↦ (hB z).trans (le_max_left B 0)
  rw [← shiftedKernelIntegral_sinDiffKernel]
  exact contDiff_one_shiftedKernelIntegral (contDiff_sinDiffKernel hu_c1)
    ⟨1, fun p ↦ by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _⟩
    ⟨2 * B', norm_fderiv_sinDiffKernel_le hu_c1 (le_max_right B 0) hB'⟩
    (integrable_scaledKernel hK hε)

/-- Operator norm bound on `fderiv ℝ (nonlocalSinOp d K ε u) x` in terms of `‖fderiv ℝ u‖_∞`. -/
theorem norm_fderiv_nonlocalSinOp_le (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu_per : IsPseudoPeriodicWith u k) (hu_c1 : ContDiff ℝ 1 u)
    {B : ℝ} (_hB_nonneg : 0 ≤ B) (hB : ∀ z, ‖fderiv ℝ u z‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (nonlocalSinOp d K ε u) x‖ ≤ 2 * (unitBallVolume d * ε ^ 2)⁻¹ * B := by
  have hsf := scaleFactor_pos d hε
  rw [fderiv_nonlocalSinOp hK hε hu_per hu_c1 x, norm_smul, Real.norm_eq_abs, abs_of_pos hsf]
  have hint_dom : MeasureTheory.Integrable
      (fun y ↦ 2 * B * K (ε⁻¹ • (y - x))) MeasureTheory.volume :=
    (hK.integrable_rescaled x hε).const_mul (2 * B)
  have hint_norm :
      ‖∫ y, K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x))‖ ≤
        2 * B * ε ^ d := by
    calc
      ‖∫ y, K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x))‖
        ≤ ∫ y, ‖K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, 2 * B * K (ε⁻¹ • (y - x)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _),
            Real.norm_eq_abs]
          calc
            K (ε⁻¹ • (y - x)) * (|Real.cos (u y - u x)| * ‖fderiv ℝ u y - fderiv ℝ u x‖)
              ≤ K (ε⁻¹ • (y - x)) * (1 * (‖fderiv ℝ u y‖ + ‖fderiv ℝ u x‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul (Real.abs_cos_le_one _) (norm_sub_le _ _) (norm_nonneg _) zero_le_one)
                  (hK.nonneg _)
            _ ≤ K (ε⁻¹ • (y - x)) * (1 * (B + B)) := by
                refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg _)
                gcongr
                · exact hB y
                · exact hB x
            _ = 2 * B * K (ε⁻¹ • (y - x)) := by ring
      _ = 2 * B * ε ^ d := by
          rw [integral_const_mul, hK.integral_rescaled x hε]
  calc
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ‖∫ y, K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x))‖
      ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ * (2 * B * ε ^ d) :=
        mul_le_mul_of_nonneg_left hint_norm hsf.le
    _ = 2 * ((unitBallVolume d * ε ^ (d + 2))⁻¹ * ε ^ d) * B := by ring
    _ = 2 * (unitBallVolume d * ε ^ 2)⁻¹ * B := by rw [scaleFactor_mul_eps_pow d hε]

private lemma abs_sin_sub_le_abs (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Real.differentiableAt_sin)
    (fun z _ ↦ by rw [Real.deriv_sin, Real.norm_eq_abs]; exact Real.abs_cos_le_one z)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

private lemma abs_cos_sub_le_abs (a b : ℝ) : |Real.cos a - Real.cos b| ≤ |a - b| := by
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun _ _ ↦ Real.differentiableAt_cos)
    (fun z _ ↦ by
      rw [Real.deriv_cos, Real.norm_eq_abs, abs_neg]; exact Real.abs_sin_le_one z)
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using h

/-- Uniform $C^0$ Lipschitz bound for `nonlocalSinOp d K ε`. -/
theorem abs_nonlocalSinOp_sub_le (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} (hu : Continuous u) (hv : Continuous v)
    {M : ℝ} (_hM_nonneg : 0 ≤ M) (hM : ∀ z, |u z - v z| ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) :
    |nonlocalSinOp d K ε u x - nonlocalSinOp d K ε v x| ≤
      2 * (unitBallVolume d * ε ^ 2)⁻¹ * M := by
  have hsf := scaleFactor_pos d hε
  rw [nonlocalSinOp_apply, nonlocalSinOp_apply, ← mul_sub,
    ← integral_sub (integrable_sin_sub_mul_rescaled hK hε hu x)
      (integrable_sin_sub_mul_rescaled hK hε hv x),
    abs_mul, abs_of_pos hsf, ← Real.norm_eq_abs]
  have hint_dom : MeasureTheory.Integrable
      (fun y ↦ 2 * M * K (ε⁻¹ • (y - x))) MeasureTheory.volume :=
    (hK.integrable_rescaled x hε).const_mul (2 * M)
  have hint_le :
      ‖∫ y, (Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) -
        Real.sin (v y - v x) * K (ε⁻¹ • (y - x)))‖ ≤ 2 * M * ε ^ d := by
    calc
      ‖∫ y, (Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) -
          Real.sin (v y - v x) * K (ε⁻¹ • (y - x)))‖
        ≤ ∫ y, ‖Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) -
            Real.sin (v y - v x) * K (ε⁻¹ • (y - x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, 2 * M * K (ε⁻¹ • (y - x)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
          have hsin : |Real.sin (u y - u x) - Real.sin (v y - v x)| ≤ 2 * M := by
            calc
              |Real.sin (u y - u x) - Real.sin (v y - v x)|
                ≤ |(u y - u x) - (v y - v x)| := abs_sin_sub_le_abs _ _
              _ = |(u y - v y) - (u x - v x)| := by ring_nf
              _ ≤ |u y - v y| + |u x - v x| := abs_sub _ _
              _ ≤ M + M := add_le_add (hM y) (hM x)
              _ = 2 * M := by ring
          exact mul_le_mul_of_nonneg_right hsin (hK.nonneg _)
      _ = 2 * M * ε ^ d := by
          rw [integral_const_mul, hK.integral_rescaled x hε]
  calc
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ‖∫ y, (Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) -
          Real.sin (v y - v x) * K (ε⁻¹ • (y - x)))‖
      ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ * (2 * M * ε ^ d) :=
        mul_le_mul_of_nonneg_left hint_le hsf.le
    _ = 2 * (unitBallVolume d * ε ^ 2)⁻¹ * M := by
        rw [← scaleFactor_mul_eps_pow d hε]; ring

private lemma integrable_kernel_smul_cos_fderiv (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu_c1 : ContDiff ℝ 1 u)
    {B : ℝ} (_hB_nonneg : 0 ≤ B) (hB : ∀ z, ‖fderiv ℝ u z‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    MeasureTheory.Integrable
      (fun y ↦ K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)))
      MeasureTheory.volume := by
  have hmeas : AEStronglyMeasurable
      (fun y ↦ K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)))
      MeasureTheory.volume :=
    ((hK.measurable.comp ((measurable_id.sub measurable_const).const_smul
      ε⁻¹)).aestronglyMeasurable).smul
      (((Real.continuous_cos.comp ((hu_c1.continuous).sub continuous_const)).smul
        ((hu_c1.continuous_fderiv one_ne_zero).sub
          continuous_const)).aestronglyMeasurable)
  refine ((hK.integrable_rescaled x hε).const_mul (2 * B)).mono' hmeas
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _), Real.norm_eq_abs]
  calc
    K (ε⁻¹ • (y - x)) * (|Real.cos (u y - u x)| * ‖fderiv ℝ u y - fderiv ℝ u x‖)
      ≤ K (ε⁻¹ • (y - x)) * (1 * (‖fderiv ℝ u y‖ + ‖fderiv ℝ u x‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (Real.abs_cos_le_one _) (norm_sub_le _ _) (norm_nonneg _) zero_le_one)
          (hK.nonneg _)
    _ ≤ K (ε⁻¹ • (y - x)) * (1 * (B + B)) := by
        refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg _)
        gcongr
        · exact hB y
        · exact hB x
    _ = 2 * B * K (ε⁻¹ • (y - x)) := by ring

/-- Uniform $C^1$ difference bound for `nonlocalSinOp d K ε` on bounded-$C^1$ pseudo-periodic
functions. -/
theorem norm_fderiv_nonlocalSinOp_sub_le (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu_per : IsPseudoPeriodicWith u k) (hu_c1 : ContDiff ℝ 1 u)
    (hv_per : IsPseudoPeriodicWith v k) (hv_c1 : ContDiff ℝ 1 v)
    {M D B : ℝ} (_hM_nonneg : 0 ≤ M) (_hD_nonneg : 0 ≤ D) (hB_nonneg : 0 ≤ B)
    (hM : ∀ z, |u z - v z| ≤ M)
    (hD : ∀ z, ‖fderiv ℝ u z - fderiv ℝ v z‖ ≤ D)
    (hB : ∀ z, ‖fderiv ℝ v z‖ ≤ B)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (nonlocalSinOp d K ε u) x - fderiv ℝ (nonlocalSinOp d K ε v) x‖ ≤
      2 * (unitBallVolume d * ε ^ 2)⁻¹ * D +
        4 * (unitBallVolume d * ε ^ 2)⁻¹ * B * M := by
  have hsf := scaleFactor_pos d hε
  rw [fderiv_nonlocalSinOp hK hε hu_per hu_c1 x, fderiv_nonlocalSinOp hK hε hv_per hv_c1 x,
    ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hsf]
  rcases bddAbove_norm_fderiv_of_isPseudoPeriodicWith hu_per hu_c1 with ⟨Bu, hBu⟩
  have hint_u := integrable_kernel_smul_cos_fderiv hK hε hu_c1 (le_max_right Bu 0)
    (fun z ↦ (hBu z).trans (le_max_left Bu 0)) x
  have hint_v := integrable_kernel_smul_cos_fderiv hK hε hv_c1 hB_nonneg hB x
  rw [← integral_sub hint_u hint_v]
  have hint_dom : MeasureTheory.Integrable
      (fun y ↦ (2 * D + 4 * B * M) * K (ε⁻¹ • (y - x))) MeasureTheory.volume :=
    (hK.integrable_rescaled x hε).const_mul (2 * D + 4 * B * M)
  have hint_norm :
      ‖∫ y, (K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)) -
        K (ε⁻¹ • (y - x)) • (Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x)))‖ ≤
        (2 * D + 4 * B * M) * ε ^ d := by
    calc
      ‖∫ y, (K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)) -
          K (ε⁻¹ • (y - x)) • (Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x)))‖
        ≤ ∫ y, ‖K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)) -
            K (ε⁻¹ • (y - x)) • (Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y, (2 * D + 4 * B * M) * K (ε⁻¹ • (y - x)) := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_dom
            (Eventually.of_forall fun y ↦ ?_)
          dsimp only
          rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _)]
          have hsplit :
              Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x) -
                Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x) =
              Real.cos (u y - u x) • ((fderiv ℝ u y - fderiv ℝ v y) -
                  (fderiv ℝ u x - fderiv ℝ v x)) +
                (Real.cos (u y - u x) - Real.cos (v y - v x)) •
                  (fderiv ℝ v y - fderiv ℝ v x) := by
            module
          have hcos : |Real.cos (u y - u x) - Real.cos (v y - v x)| ≤ 2 * M := by
            calc
              |Real.cos (u y - u x) - Real.cos (v y - v x)|
                ≤ |(u y - u x) - (v y - v x)| := abs_cos_sub_le_abs _ _
              _ = |(u y - v y) - (u x - v x)| := by ring_nf
              _ ≤ |u y - v y| + |u x - v x| := abs_sub _ _
              _ ≤ M + M := add_le_add (hM y) (hM x)
              _ = 2 * M := by ring
          have hdiff_norm :
              ‖Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x) -
                Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x)‖ ≤
              2 * D + 4 * B * M := by
            rw [hsplit]
            calc
              ‖Real.cos (u y - u x) • ((fderiv ℝ u y - fderiv ℝ v y) -
                    (fderiv ℝ u x - fderiv ℝ v x)) +
                  (Real.cos (u y - u x) - Real.cos (v y - v x)) •
                    (fderiv ℝ v y - fderiv ℝ v x)‖
                ≤ ‖Real.cos (u y - u x) • ((fderiv ℝ u y - fderiv ℝ v y) -
                      (fderiv ℝ u x - fderiv ℝ v x))‖ +
                    ‖(Real.cos (u y - u x) - Real.cos (v y - v x)) •
                      (fderiv ℝ v y - fderiv ℝ v x)‖ := norm_add_le _ _
              _ = |Real.cos (u y - u x)| *
                    ‖(fderiv ℝ u y - fderiv ℝ v y) - (fderiv ℝ u x - fderiv ℝ v x)‖ +
                  |Real.cos (u y - u x) - Real.cos (v y - v x)| *
                    ‖fderiv ℝ v y - fderiv ℝ v x‖ := by
                  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
              _ ≤ 1 * (‖fderiv ℝ u y - fderiv ℝ v y‖ + ‖fderiv ℝ u x - fderiv ℝ v x‖) +
                    (2 * M) * (‖fderiv ℝ v y‖ + ‖fderiv ℝ v x‖) := by
                  gcongr
                  · exact Real.abs_cos_le_one _
                  · exact norm_sub_le _ _
                  · exact norm_sub_le _ _
              _ ≤ 1 * (D + D) + (2 * M) * (B + B) := by
                  gcongr
                  · exact hD y
                  · exact hD x
                  · exact hB y
                  · exact hB x
              _ = 2 * D + 4 * B * M := by ring
          calc
            K (ε⁻¹ • (y - x)) *
                ‖Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x) -
                  Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x)‖
              ≤ K (ε⁻¹ • (y - x)) * (2 * D + 4 * B * M) :=
                mul_le_mul_of_nonneg_left hdiff_norm (hK.nonneg _)
            _ = (2 * D + 4 * B * M) * K (ε⁻¹ • (y - x)) := by ring
      _ = (2 * D + 4 * B * M) * ε ^ d := by
          rw [integral_const_mul, hK.integral_rescaled x hε]
  calc
    (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ‖∫ y, (K (ε⁻¹ • (y - x)) • (Real.cos (u y - u x) • (fderiv ℝ u y - fderiv ℝ u x)) -
          K (ε⁻¹ • (y - x)) • (Real.cos (v y - v x) • (fderiv ℝ v y - fderiv ℝ v x)))‖
      ≤ (unitBallVolume d * ε ^ (d + 2))⁻¹ * ((2 * D + 4 * B * M) * ε ^ d) :=
        mul_le_mul_of_nonneg_left hint_norm hsf.le
    _ = (2 * D + 4 * B * M) * ((unitBallVolume d * ε ^ (d + 2))⁻¹ * ε ^ d) := by ring
    _ = 2 * (unitBallVolume d * ε ^ 2)⁻¹ * D + 4 * (unitBallVolume d * ε ^ 2)⁻¹ * B * M := by
        rw [scaleFactor_mul_eps_pow d hε]; ring

end NonlocalOpCalculus

/-! ### Periodicity and pseudo-periodicity preservation (`lem:periodic`) -/

section PeriodicityPreservation

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Lemma `lem:periodic` (spatial operator): if $u : \mathbb{R}^d \to \mathbb{R}$ is continuous and
pseudo-periodic, then $\mathcal{N}_\varepsilon(u)$ is $2\pi$-periodic on $\mathbb{T}^d$. -/
theorem isPeriodicTorus_nonlocalSinOp (_hK : IsInteractionKernel K) {ε : ℝ} (_hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (_hu_cont : Continuous u)
    (hu_per : IsPseudoPeriodic u) :
    IsPeriodicTorus (nonlocalSinOp d K ε u) := by
  rcases hu_per with ⟨k, hk⟩
  rw [isPeriodicTorus_iff]
  intro x ℓ
  have hint_eq :
      (∫ y, Real.sin (u y - u (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1)) *
        K (ε⁻¹ • (y - (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1)))) =
      ∫ y, Real.sin (u y - u x) * K (ε⁻¹ • (y - x)) := by
    rw [← integral_add_right_eq_self
      (fun y ↦ Real.sin (u y - u (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1)) *
        K (ε⁻¹ • (y - (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1))))
      ((2 * Real.pi) • EuclideanSpace.single ℓ 1)]
    congr 1; ext y
    have hshift : u (y + (2 * Real.pi) • EuclideanSpace.single ℓ 1) -
        u (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = u y - u x := by
      rw [hk y ℓ, hk x ℓ]; ring
    have hvec : (y + (2 * Real.pi) • EuclideanSpace.single ℓ 1) -
        (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = y - x :=
      add_sub_add_right_eq_sub y x _
    rw [hshift, hvec]
  simp only [nonlocalSinOp_apply, hint_eq]

/-- Lemma `lem:periodic` (Picard map): if $u_0$ has winding vector $k$ and $u(s, \cdot)$ is
jointly continuous on $[0, T] \times \mathbb{R}^d$ with spatial winding vector $k$ for all
$s \in [0, T]$, then $F_{u_0}(u)(t, \cdot)$ has winding vector $k$ for all $t \in [0, T]$. -/
theorem isPseudoPeriodicWith_nonlocalPicardMap (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {T : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : ∀ s ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u s) k)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ)) :
    ∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (nonlocalPicardMap d K ε u₀ u t) k := by
  intro t ht x ℓ
  simp only [nonlocalPicardMap_apply]
  have hint_eq :
      (∫ s in (0 : ℝ)..t,
        nonlocalSinOp d K ε (u s) (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1)) =
      ∫ s in (0 : ℝ)..t, nonlocalSinOp d K ε (u s) x := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hus_cont : Continuous (u s) :=
      hu_cont.comp_continuous (continuous_const.prodMk continuous_id)
        fun y ↦ ⟨hsT, trivial⟩
    have hper_s := isPeriodicTorus_nonlocalSinOp hK hε hus_cont (hu_per s hsT).isPseudoPeriodic
    simpa [isPeriodicTorus_iff] using hper_s x ℓ
  rw [hu₀_per x ℓ, hint_eq]; ring

end PeriodicityPreservation

/-! ### Bielecki-weighted Banach contraction space and global solution `integralSol` -/

section PicardBanach

/-- Complete trajectory space of spatially $C^1$ pseudo-periodic functions on
$[0, T] \times \mathbb{R}^d$ satisfying the a priori exponential bounds
$|u(t, x) - \sum_\ell k_\ell x_\ell| \le M_0 + A t$ and $\|D_x u(t, x)\| \le M_1 e^{2 A t}$,
equipped with Bielecki weight $e^{-L t}$. -/
structure BieleckiPicardState (d : ℕ) (k : Fin d → ℤ) (T M₀ M₁ A L : ℝ) where
  /-- Underlying time-space scalar field on $[0, T] \times \mathbb{R}^d$. -/
  toFun : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → ℝ
  /-- Spatial pseudo-periodicity with winding vector `k` at every time $t \in [0, T]$. -/
  pseudoPeriodic : ∀ t : Set.Icc (0 : ℝ) T, IsPseudoPeriodicWith (toFun t) k
  /-- Spatial $C^1$ regularity at every time $t \in [0, T]$. -/
  contDiff_space : ∀ t : Set.Icc (0 : ℝ) T, ContDiff ℝ 1 (toFun t)
  /-- Joint continuity in $(t, x) \in [0, T] \times \mathbb{R}^d$. -/
  continuous_uncurry : Continuous (Function.uncurry toFun)
  /-- Joint continuity of the spatial Fréchet derivative in $(t, x)$. -/
  continuous_fderiv :
    Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (toFun p.1) p.2)
  /-- Uniform bound on the periodic remainder $u(t, x) - \sum_\ell k_\ell x_\ell$. -/
  bound_sub_tilt : ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)),
    |toFun t x - linearTilt k x| ≤ M₀ + A * t.1
  /-- Uniform exponential bound on the spatial Fréchet derivative norm. -/
  bound_fderiv : ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)),
    ‖fderiv ℝ (toFun t) x‖ ≤ M₁ * Real.exp (2 * A * t.1)

namespace BieleckiPicardState

variable {d : ℕ} {k : Fin d → ℤ} {T M₀ M₁ A L : ℝ}

@[ext]
theorem ext {u v : BieleckiPicardState d k T M₀ M₁ A L}
    (h : ∀ t x, u.toFun t x = v.toFun t x) : u = v := by
  cases u; cases v; simp only [mk.injEq]; ext t x; exact h t x

/-- Spatial $L^\infty$ distance at time slice $t \in [0, T]$ between two Bielecki Picard states. -/
noncomputable def sliceValDist (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) : ℝ :=
  sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |u.toFun t x - v.toFun t x|)

/-- Spatial $C^1$ Fréchet-derivative distance at time slice $t \in [0, T]$ between two Bielecki
Picard states. -/
noncomputable def sliceDerivDist (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) : ℝ :=
  sSup (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
    ‖fderiv ℝ (u.toFun t) x - fderiv ℝ (v.toFun t) x‖)

/-- Exponentially time-weighted Bielecki slice distance $e^{-L t} (\|u(t) - v(t)\|_\infty +
\|D u(t) - D v(t)\|_\infty)$. -/
noncomputable def weightedSliceDist (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) : ℝ :=
  (sliceValDist u v t + sliceDerivDist u v t) * Real.exp (-L * t.1)

private lemma bddAbove_valDiff (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦ |u.toFun t x - v.toFun t x|) := by
  refine ⟨(M₀ + A * t.1) + (M₀ + A * t.1), ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  have hsub : u.toFun t x - v.toFun t x =
      (u.toFun t x - linearTilt k x) - (v.toFun t x - linearTilt k x) := by ring
  rw [hsub]
  exact (abs_sub _ _).trans (add_le_add (u.bound_sub_tilt t x) (v.bound_sub_tilt t x))

private lemma bddAbove_derivDiff (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) :
    BddAbove (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (u.toFun t) x - fderiv ℝ (v.toFun t) x‖) := by
  refine ⟨M₁ * Real.exp (2 * A * t.1) + M₁ * Real.exp (2 * A * t.1), ?_⟩
  rintro _ ⟨x, rfl⟩
  dsimp only
  exact (norm_sub_le _ _).trans (add_le_add (u.bound_fderiv t x) (v.bound_fderiv t x))

private lemma sliceValDist_nonneg (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) : 0 ≤ sliceValDist u v t :=
  le_csSup_of_le (bddAbove_valDiff u v t) ⟨0, rfl⟩ (abs_nonneg _)

private lemma sliceDerivDist_nonneg (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) : 0 ≤ sliceDerivDist u v t :=
  le_csSup_of_le (bddAbove_derivDiff u v t) ⟨0, rfl⟩ (norm_nonneg _)

private lemma le_sliceValDist (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    |u.toFun t x - v.toFun t x| ≤ sliceValDist u v t :=
  le_csSup (bddAbove_valDiff u v t) ⟨x, rfl⟩

private lemma le_sliceDerivDist (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (u.toFun t) x - fderiv ℝ (v.toFun t) x‖ ≤ sliceDerivDist u v t :=
  le_csSup (bddAbove_derivDiff u v t) ⟨x, rfl⟩

private lemma weightedSliceDist_nonneg (u v : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) : 0 ≤ weightedSliceDist u v t :=
  mul_nonneg (add_nonneg (sliceValDist_nonneg u v t) (sliceDerivDist_nonneg u v t))
    (Real.exp_nonneg _)

private lemma bddAbove_weightedSliceDist
    (u v : BieleckiPicardState d k T M₀ M₁ A L) :
    BddAbove (Set.range (weightedSliceDist u v)) := by
  let B := ((|M₀| + |A| * |T| + (|M₀| + |A| * |T|)) +
      (2 * |M₁| * Real.exp (2 * |A| * |T|))) * Real.exp (|L| * |T|)
  refine ⟨B, ?_⟩
  rintro _ ⟨t, rfl⟩
  have ht_abs : |t.1| ≤ |T| := by
    rw [abs_of_nonneg t.2.1, abs_of_nonneg (t.2.1.trans t.2.2)]
    exact t.2.2
  have hv_le : sliceValDist u v t ≤ |M₀| + |A| * |T| + (|M₀| + |A| * |T|) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hsub : u.toFun t x - v.toFun t x =
        (u.toFun t x - linearTilt k x) - (v.toFun t x - linearTilt k x) := by ring
    have h1 : M₀ + A * t.1 ≤ |M₀| + |A| * |T| := by
      have ha : A * t.1 ≤ |A| * |T| :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
      linarith [le_abs_self M₀]
    rw [hsub]
    exact (abs_sub _ _).trans (add_le_add ((u.bound_sub_tilt t x).trans h1)
      ((v.bound_sub_tilt t x).trans h1))
  have hd_le : sliceDerivDist u v t ≤ 2 * |M₁| * Real.exp (2 * |A| * |T|) := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨x, rfl⟩
    dsimp only
    have hexp : M₁ * Real.exp (2 * A * t.1) ≤ |M₁| * Real.exp (2 * |A| * |T|) := by
      have ha : 2 * A * t.1 ≤ 2 * |A| * |T| := by
        have h1 : A * t.1 ≤ |A| * |T| :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
        linarith
      exact mul_le_mul (le_abs_self M₁) (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) (abs_nonneg _)
    calc
      ‖fderiv ℝ (u.toFun t) x - fderiv ℝ (v.toFun t) x‖
        ≤ ‖fderiv ℝ (u.toFun t) x‖ + ‖fderiv ℝ (v.toFun t) x‖ := norm_sub_le _ _
      _ ≤ M₁ * Real.exp (2 * A * t.1) + M₁ * Real.exp (2 * A * t.1) :=
          add_le_add (u.bound_fderiv t x) (v.bound_fderiv t x)
      _ ≤ |M₁| * Real.exp (2 * |A| * |T|) + |M₁| * Real.exp (2 * |A| * |T|) :=
          add_le_add hexp hexp
      _ = 2 * |M₁| * Real.exp (2 * |A| * |T|) := by ring
  have hexp_L : Real.exp (-L * t.1) ≤ Real.exp (|L| * |T|) := by
    refine Real.exp_le_exp.mpr ?_
    have h1 : -L * t.1 ≤ |-L * t.1| := le_abs_self _
    rw [abs_mul, abs_neg] at h1
    exact h1.trans (mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
  exact mul_le_mul (add_le_add hv_le hd_le) hexp_L (Real.exp_nonneg _)
    (by positivity)

noncomputable instance instMetricSpace [Nonempty (Set.Icc (0 : ℝ) T)] :
    MetricSpace (BieleckiPicardState d k T M₀ M₁ A L) where
  dist u v := sSup (Set.range (weightedSliceDist u v))
  dist_self u := by
    refine le_antisymm (csSup_le (Set.range_nonempty _) ?_)
      (le_csSup_of_le (bddAbove_weightedSliceDist u u) ⟨Classical.arbitrary _, rfl⟩
        (weightedSliceDist_nonneg u u _))
    rintro _ ⟨t, rfl⟩
    have hv : sliceValDist u u t = 0 := by
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (sliceValDist_nonneg u u t)
      rintro _ ⟨x, rfl⟩; simp
    have hd : sliceDerivDist u u t = 0 := by
      refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (sliceDerivDist_nonneg u u t)
      rintro _ ⟨x, rfl⟩; simp
    simp [weightedSliceDist, hv, hd]
  dist_comm u v := by
    refine congrArg sSup ?_
    have hcomm : ∀ t : Set.Icc (0 : ℝ) T, weightedSliceDist u v t = weightedSliceDist v u t := by
      intro t
      have h1 : sliceValDist u v t = sliceValDist v u t := by
        simp only [sliceValDist]; congr 1; ext r; constructor <;> rintro ⟨x, rfl⟩ <;>
          exact ⟨x, abs_sub_comm _ _⟩
      have h2 : sliceDerivDist u v t = sliceDerivDist v u t := by
        simp only [sliceDerivDist]; congr 1; ext r; constructor <;> rintro ⟨x, rfl⟩ <;>
          exact ⟨x, norm_sub_rev _ _⟩
      simp only [weightedSliceDist, h1, h2]
    ext r; constructor
    · rintro ⟨t, rfl⟩; exact ⟨t, (hcomm t).symm⟩
    · rintro ⟨t, rfl⟩; exact ⟨t, hcomm t⟩
  dist_triangle u v w := by
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have hv : sliceValDist u w t ≤ sliceValDist u v t + sliceValDist v w t := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact (abs_sub_le _ (v.toFun t x) _).trans
        (add_le_add (le_sliceValDist u v t x) (le_sliceValDist v w t x))
    have hd : sliceDerivDist u w t ≤ sliceDerivDist u v t + sliceDerivDist v w t := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      exact (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (v.toFun t) x) _).trans
        (add_le_add (le_sliceDerivDist u v t x) (le_sliceDerivDist v w t x))
    calc
      weightedSliceDist u w t
        ≤ ((sliceValDist u v t + sliceValDist v w t) +
            (sliceDerivDist u v t + sliceDerivDist v w t)) * Real.exp (-L * t.1) :=
          mul_le_mul_of_nonneg_right (add_le_add hv hd) (Real.exp_nonneg _)
      _ = weightedSliceDist u v t + weightedSliceDist v w t := by
          simp only [weightedSliceDist]; ring
      _ ≤ sSup (Set.range (weightedSliceDist u v)) +
            sSup (Set.range (weightedSliceDist v w)) :=
          add_le_add (le_csSup (bddAbove_weightedSliceDist u v) ⟨t, rfl⟩)
            (le_csSup (bddAbove_weightedSliceDist v w) ⟨t, rfl⟩)
  eq_of_dist_eq_zero {u v} h := by
    ext t x
    have h0 : weightedSliceDist u v t ≤ 0 :=
      h ▸ le_csSup (bddAbove_weightedSliceDist u v) ⟨t, rfl⟩
    have hsum0 : sliceValDist u v t + sliceDerivDist u v t ≤ 0 :=
      nonpos_of_mul_nonpos_left h0 (Real.exp_pos _)
    have hval0 : sliceValDist u v t ≤ 0 := by linarith [sliceDerivDist_nonneg u v t]
    have habs : |u.toFun t x - v.toFun t x| ≤ 0 := (le_sliceValDist u v t x).trans hval0
    exact sub_eq_zero.mp (abs_nonpos_iff.mp habs)

private lemma dist_eq_sSup [Nonempty (Set.Icc (0 : ℝ) T)]
    (u v : BieleckiPicardState d k T M₀ M₁ A L) :
    dist u v = sSup (Set.range (weightedSliceDist u v)) := rfl

private lemma weightedSliceDist_le_dist [Nonempty (Set.Icc (0 : ℝ) T)]
    (u v : BieleckiPicardState d k T M₀ M₁ A L) (t : Set.Icc (0 : ℝ) T) :
    weightedSliceDist u v t ≤ dist u v := by
  rw [dist_eq_sSup]
  exact le_csSup (bddAbove_weightedSliceDist u v) ⟨t, rfl⟩

instance instCompleteSpace [Nonempty (Set.Icc (0 : ℝ) T)] :
    CompleteSpace (BieleckiPicardState d k T M₀ M₁ A L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  let c : ℝ := Real.exp (-|L| * |T|)
  have hc_pos : 0 < c := Real.exp_pos _
  have hc_le : ∀ t : Set.Icc (0 : ℝ) T, c ≤ Real.exp (-L * t.1) := fun t ↦ by
    refine Real.exp_le_exp.mpr ?_
    have ht_abs : |t.1| ≤ |T| := by
      rw [abs_of_nonneg t.2.1, abs_of_nonneg (t.2.1.trans t.2.2)]
      exact t.2.2
    have h1 : -|L| * |T| ≤ -|-L * t.1| := by
      rw [abs_mul, abs_neg]; nlinarith [abs_nonneg L]
    exact h1.trans (neg_abs_le (-L * t.1))
  have hu_unif_val : UniformCauchySeqOn
      (fun (n : ℕ) (p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d)) ↦ (u n).toFun p.1 p.2)
      atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu (ε * c) (mul_pos hε hc_pos) with ⟨N, hN⟩
    refine ⟨N, fun n hn m hm p _ ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 := (le_sliceValDist (u n) (u m) p.1 p.2).trans
      (le_add_of_nonneg_right (sliceDerivDist_nonneg (u n) (u m) p.1))
    have h2 : |((u n).toFun p.1 p.2 - (u m).toFun p.1 p.2)| * c ≤ dist (u n) (u m) :=
      (mul_le_mul h1 (hc_le p.1) (Real.exp_nonneg _)
        (add_nonneg (sliceValDist_nonneg _ _ _) (sliceDerivDist_nonneg _ _ _))).trans
        (weightedSliceDist_le_dist (u n) (u m) p.1)
    exact (lt_of_mul_lt_mul_right (h2.trans_lt (hN n hn m hm)) hc_pos.le)
  have hu_unif_fd : UniformCauchySeqOn
      (fun (n : ℕ) (p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d)) ↦
        fderiv ℝ ((u n).toFun p.1) p.2)
      atTop Set.univ := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    rcases Metric.cauchySeq_iff.mp hu (ε * c) (mul_pos hε hc_pos) with ⟨N, hN⟩
    refine ⟨N, fun n hn m hm p _ ↦ ?_⟩
    rw [dist_eq_norm]
    have h1 := (le_sliceDerivDist (u n) (u m) p.1 p.2).trans
      (le_add_of_nonneg_left (sliceValDist_nonneg (u n) (u m) p.1))
    have h2 : ‖fderiv ℝ ((u n).toFun p.1) p.2 - fderiv ℝ ((u m).toFun p.1) p.2‖ * c ≤
        dist (u n) (u m) :=
      (mul_le_mul h1 (hc_le p.1) (Real.exp_nonneg _)
        (add_nonneg (sliceValDist_nonneg _ _ _) (sliceDerivDist_nonneg _ _ _))).trans
        (weightedSliceDist_le_dist (u n) (u m) p.1)
    exact (lt_of_mul_lt_mul_right (h2.trans_lt (hN n hn m hm)) hc_pos.le)
  have hex_val : ∀ p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d),
      ∃ y : ℝ, Tendsto (fun n ↦ (u n).toFun p.1 p.2) atTop (𝓝 y) := fun p ↦
    cauchySeq_tendsto_of_complete (hu_unif_val.cauchy_map (Set.mem_univ p))
  have hex_fd : ∀ p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d),
      ∃ L' : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ,
        Tendsto (fun n ↦ fderiv ℝ ((u n).toFun p.1) p.2) atTop (𝓝 L') := fun p ↦
    cauchySeq_tendsto_of_complete (hu_unif_fd.cauchy_map (Set.mem_univ p))
  let uLim : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun t x ↦ (hex_val (t, x)).choose
  let dLim : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun p ↦ (hex_fd p).choose
  have htend_val : TendstoUniformlyOn
      (fun (n : ℕ) (p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d)) ↦ (u n).toFun p.1 p.2)
      (Function.uncurry uLim) atTop Set.univ :=
    hu_unif_val.tendstoUniformlyOn_of_tendsto fun p _ ↦ (hex_val p).choose_spec
  have htend_fd : TendstoUniformlyOn
      (fun (n : ℕ) (p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d)) ↦
        fderiv ℝ ((u n).toFun p.1) p.2)
      dLim atTop Set.univ :=
    hu_unif_fd.tendstoUniformlyOn_of_tendsto fun p _ ↦ (hex_fd p).choose_spec
  have hcont_uLim : Continuous (Function.uncurry uLim) :=
    continuousOn_univ.mp <| htend_val.continuousOn
      ((Eventually.of_forall fun n ↦ (u n).continuous_uncurry.continuousOn).frequently)
  have hcont_dLim : Continuous dLim :=
    continuousOn_univ.mp <| htend_fd.continuousOn
      ((Eventually.of_forall fun n ↦ (u n).continuous_fderiv.continuousOn).frequently)
  have hfd_eq : ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)),
      HasFDerivAt (uLim t) (dLim (t, x)) x := by
    intro t x
    refine hasFDerivAt_of_tendstoUniformly
      ((tendstoUniformlyOn_univ.mp htend_fd).comp fun y ↦ (t, y))
      (fun n y ↦ (((u n).contDiff_space t).differentiable one_ne_zero y).hasFDerivAt)
      (fun y ↦ (tendstoUniformlyOn_univ.mp htend_val).tendsto_at (t, y)) x
  have hper_uLim : ∀ t : Set.Icc (0 : ℝ) T, IsPseudoPeriodicWith (uLim t) k := by
    intro t x ℓ
    have h1 := (tendstoUniformlyOn_univ.mp htend_val).tendsto_at
      (t, x + (2 * Real.pi) • EuclideanSpace.single ℓ 1)
    have h2 := ((tendstoUniformlyOn_univ.mp htend_val).tendsto_at (t, x)).add_const
      (2 * Real.pi * (k ℓ : ℝ))
    have heq : (fun n ↦ (u n).toFun t (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1)) =
        fun n ↦ (u n).toFun t x + 2 * Real.pi * (k ℓ : ℝ) :=
      funext fun n ↦ (u n).pseudoPeriodic t x ℓ
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hc1_uLim : ∀ t : Set.Icc (0 : ℝ) T, ContDiff ℝ 1 (uLim t) := by
    intro t
    rw [contDiff_one_iff_hasFDerivAt]
    exact ⟨fun x ↦ dLim (t, x), hcont_dLim.comp (continuous_const.prodMk continuous_id),
      fun x ↦ hfd_eq t x⟩
  have hbnd_val : ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)),
      |uLim t x - linearTilt k x| ≤ M₀ + A * t.1 := by
    intro t x
    have htend : Tendsto (fun n ↦ |(u n).toFun t x - linearTilt k x|) atTop
        (𝓝 |uLim t x - linearTilt k x|) :=
      (((tendstoUniformlyOn_univ.mp htend_val).tendsto_at (t, x)).sub_const _).norm
    exact le_of_tendsto' htend fun n ↦ (u n).bound_sub_tilt t x
  have hbnd_fd : ∀ (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (uLim t) x‖ ≤ M₁ * Real.exp (2 * A * t.1) := by
    intro t x
    rw [(hfd_eq t x).fderiv]
    have htend : Tendsto (fun n ↦ ‖fderiv ℝ ((u n).toFun t) x‖) atTop (𝓝 ‖dLim (t, x)‖) :=
      ((tendstoUniformlyOn_univ.mp htend_fd).tendsto_at (t, x)).norm
    exact le_of_tendsto' htend fun n ↦ (u n).bound_fderiv t x
  have hcont_fdLim :
      Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (uLim p.1) p.2) := by
    have heq : (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (uLim p.1) p.2) = dLim := by
      ext p : 1; exact (hfd_eq p.1 p.2).fderiv
    rw [heq]; exact hcont_dLim
  let limState : BieleckiPicardState d k T M₀ M₁ A L :=
    ⟨uLim, hper_uLim, hc1_uLim, hcont_uLim, hcont_fdLim, hbnd_val, hbnd_fd⟩
  refine ⟨limState, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let W : ℝ := 2 * Real.exp (|L| * |T|)
  have hW_pos : 0 < W := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at htend_val htend_fd
  have hev₁ := htend_val (ε / (2 * W)) (by positivity)
  have hev₂ := htend_fd (ε / (2 * W)) (by positivity)
  rw [Filter.eventually_atTop] at hev₁ hev₂
  rcases hev₁ with ⟨N₁, hN₁⟩
  rcases hev₂ with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hle : dist (u n) limState ≤ ε / 2 := by
    rw [dist_eq_sSup]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    have hv : sliceValDist (u n) limState t ≤ ε / (2 * W) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have h := hN₁ n (le_trans (le_max_left _ _) hn) (t, x) trivial
      rw [Real.dist_eq, abs_sub_comm] at h
      exact h.le
    have hd : sliceDerivDist (u n) limState t ≤ ε / (2 * W) := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have h := hN₂ n (le_trans (le_max_right _ _) hn) (t, x) trivial
      rw [dist_eq_norm, norm_sub_rev] at h
      dsimp only [limState]
      rw [(hfd_eq t x).fderiv]
      exact h.le
    have hexp_L : Real.exp (-L * t.1) ≤ Real.exp (|L| * |T|) := by
      refine Real.exp_le_exp.mpr ?_
      have ht_abs : |t.1| ≤ |T| := by
        rw [abs_of_nonneg t.2.1, abs_of_nonneg (t.2.1.trans t.2.2)]
        exact t.2.2
      have h1 : -L * t.1 ≤ |-L * t.1| := le_abs_self _
      rw [abs_mul, abs_neg] at h1
      exact h1.trans (mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
    calc
      weightedSliceDist (u n) limState t
        ≤ (ε / (2 * W) + ε / (2 * W)) * Real.exp (|L| * |T|) :=
          mul_le_mul (add_le_add hv hd) hexp_L (Real.exp_nonneg _) (by positivity)
      _ = ε / 2 := by
          dsimp only [W]
          field_simp [hW_pos.ne']
          ring
  exact hle.trans_lt (half_lt_self hε)

end BieleckiPicardState

section PicardInit

variable {d : ℕ}

/-- Clamping of a real time parameter $s \in \mathbb{R}$ into $[0, T]$. -/
def picardClampIcc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) : Set.Icc (0 : ℝ) T :=
  ⟨max 0 (min T s), le_max_left _ _, max_le hT (min_le_left _ _)⟩

/-- Scalar value of `picardClampIcc` when $s \in [0, T]$. -/
theorem picardClampIcc_val_eq {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    (picardClampIcc hT s).1 = s := by
  simp only [picardClampIcc, min_eq_right hs.2, max_eq_right hs.1]

@[simp]
theorem picardClampIcc_eq {T : ℝ} (hT : 0 ≤ T) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    picardClampIcc hT s = ⟨s, hs⟩ :=
  Subtype.ext (picardClampIcc_val_eq hT hs)

@[continuity, fun_prop]
theorem continuous_picardClampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (picardClampIcc hT) :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

/-- Time-independent initial state $t \mapsto u_0$ in `BieleckiPicardState`. -/
noncomputable def initPicardState {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T M₀ M₁ A L : ℝ} (hA : 0 ≤ A) (hM₀ : ∀ x, |u₀ x - linearTilt k x| ≤ M₀)
    (hM₁_nonneg : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁) :
    BieleckiPicardState d k T M₀ M₁ A L where
  toFun _ x := u₀ x
  pseudoPeriodic _ := hu₀_per
  contDiff_space _ := hu₀_c1
  continuous_uncurry := hu₀_c1.continuous.comp continuous_snd
  continuous_fderiv := (hu₀_c1.continuous_fderiv one_ne_zero).comp continuous_snd
  bound_sub_tilt t x := (hM₀ x).trans (le_add_of_nonneg_right (mul_nonneg hA t.2.1))
  bound_fderiv t x := (hM₁ x).trans <|
    le_mul_of_one_le_right hM₁_nonneg (Real.one_le_exp (by nlinarith [t.2.1]))

lemma continuous_nonlocalSinOp_slice {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    {f : S → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous (Function.uncurry f)) :
    Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦ nonlocalSinOp d K ε (f p.1) p.2) := by
  have heq : (fun p : S × EuclideanSpace ℝ (Fin d) ↦ nonlocalSinOp d K ε (f p.1) p.2) =
      fun p ↦ (unitBallVolume d * ε ^ (d + 2))⁻¹ *
        ∫ z, Real.sin (f p.1 (p.2 + z) - f p.1 p.2) * K (ε⁻¹ • z) := by
    ext p
    rw [nonlocalSinOp_apply, ← integral_add_right_eq_self
      (fun y ↦ Real.sin (f p.1 y - f p.1 p.2) * K (ε⁻¹ • (y - p.2))) p.2]
    congr 2; ext z
    rw [add_sub_cancel_right, add_comm z p.2]
  rw [heq]
  refine continuous_const.mul ?_
  have hK_int : MeasureTheory.Integrable (fun z ↦ K (ε⁻¹ • z)) MeasureTheory.volume := by
    simpa only [sub_zero] using hK.integrable_rescaled 0 hε
  refine MeasureTheory.continuous_of_dominated
    (F := fun (p : S × EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) ↦
      Real.sin (f p.1 (p.2 + z) - f p.1 p.2) * K (ε⁻¹ • z))
    (bound := fun z ↦ K (ε⁻¹ • z)) ?_ ?_ hK_int ?_
  · intro p
    have hfp : Continuous (f p.1) := hf.comp (continuous_const.prodMk continuous_id)
    have hsin : Continuous (fun z ↦ Real.sin (f p.1 (p.2 + z) - f p.1 p.2)) :=
      Real.continuous_sin.comp
        ((hfp.comp (continuous_const.add continuous_id)).sub continuous_const)
    exact (hsin.aestronglyMeasurable).mul hK_int.aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK.nonneg _)]
    exact mul_le_of_le_one_left (hK.nonneg _) (Real.abs_sin_le_one _)
  · refine Eventually.of_forall fun z ↦ ?_
    have harg : Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦
        Real.sin (f p.1 (p.2 + z) - f p.1 p.2)) := by
      have hp1 : Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦ f p.1 (p.2 + z)) :=
        hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
      exact Real.continuous_sin.comp (hp1.sub hf)
    exact harg.mul continuous_const

lemma continuous_fderiv_nonlocalSinOp_slice {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    {f : S → EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} (hf_per : ∀ s : S, IsPseudoPeriodicWith (f s) k)
    (hf_c1 : ∀ s : S, ContDiff ℝ 1 (f s))
    (hf_cont : Continuous (Function.uncurry f))
    (hf_fd : Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (f p.1) p.2))
    (hf_bdd : ∃ B : ℝ, ∀ s x, ‖fderiv ℝ (f s) x‖ ≤ B) :
    Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (nonlocalSinOp d K ε (f p.1)) p.2) := by
  rcases hf_bdd with ⟨B, hB⟩
  have heq : (fun p : S × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (nonlocalSinOp d K ε (f p.1)) p.2) =
      fun p ↦ (unitBallVolume d * ε ^ (d + 2))⁻¹ •
        ∫ z, K (ε⁻¹ • z) • (Real.cos (f p.1 (p.2 + z) - f p.1 p.2) •
          (fderiv ℝ (f p.1) (p.2 + z) - fderiv ℝ (f p.1) p.2)) := by
    ext p
    rw [fderiv_nonlocalSinOp hK hε (hf_per p.1) (hf_c1 p.1) p.2]
    congr 2
    rw [← integral_add_right_eq_self
      (fun y ↦ K (ε⁻¹ • (y - p.2)) •
        (Real.cos (f p.1 y - f p.1 p.2) • (fderiv ℝ (f p.1) y - fderiv ℝ (f p.1) p.2))) p.2]
    congr 1; ext z
    rw [add_sub_cancel_right, add_comm z p.2]
  rw [heq]
  have hK_int : MeasureTheory.Integrable (fun z ↦ K (ε⁻¹ • z)) MeasureTheory.volume := by
    simpa only [sub_zero] using hK.integrable_rescaled 0 hε
  have hcont_int : Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦
      ∫ z, K (ε⁻¹ • z) • (Real.cos (f p.1 (p.2 + z) - f p.1 p.2) •
        (fderiv ℝ (f p.1) (p.2 + z) - fderiv ℝ (f p.1) p.2))) := by
    refine MeasureTheory.continuous_of_dominated
      (F := fun (p : S × EuclideanSpace ℝ (Fin d)) (z : EuclideanSpace ℝ (Fin d)) ↦
        K (ε⁻¹ • z) • (Real.cos (f p.1 (p.2 + z) - f p.1 p.2) •
          (fderiv ℝ (f p.1) (p.2 + z) - fderiv ℝ (f p.1) p.2)))
      (bound := fun z ↦ (2 * max B 0) * K (ε⁻¹ • z)) ?_ ?_ (hK_int.const_mul _) ?_
    · intro p
      have hfp : Continuous (f p.1) := (hf_c1 p.1).continuous
      have hfdp : Continuous (fderiv ℝ (f p.1)) := (hf_c1 p.1).continuous_fderiv one_ne_zero
      have harg : Continuous (fun z ↦ Real.cos (f p.1 (p.2 + z) - f p.1 p.2) •
          (fderiv ℝ (f p.1) (p.2 + z) - fderiv ℝ (f p.1) p.2)) :=
        (Real.continuous_cos.comp
          ((hfp.comp (continuous_const.add continuous_id)).sub continuous_const)).smul
          ((hfdp.comp (continuous_const.add continuous_id)).sub continuous_const)
      exact hK_int.aestronglyMeasurable.smul harg.aestronglyMeasurable
    · intro p
      refine Eventually.of_forall fun z ↦ ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hK.nonneg _), Real.norm_eq_abs]
      calc
        K (ε⁻¹ • z) * (|Real.cos (f p.1 (p.2 + z) - f p.1 p.2)| *
            ‖fderiv ℝ (f p.1) (p.2 + z) - fderiv ℝ (f p.1) p.2‖)
          ≤ K (ε⁻¹ • z) * (1 * (‖fderiv ℝ (f p.1) (p.2 + z)‖ + ‖fderiv ℝ (f p.1) p.2‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.abs_cos_le_one _) (norm_sub_le _ _) (norm_nonneg _) zero_le_one)
              (hK.nonneg _)
        _ ≤ K (ε⁻¹ • z) * (1 * (max B 0 + max B 0)) := by
            refine mul_le_mul_of_nonneg_left ?_ (hK.nonneg _)
            gcongr
            · exact (hB p.1 (p.2 + z)).trans (le_max_left B 0)
            · exact (hB p.1 p.2).trans (le_max_left B 0)
        _ = 2 * max B 0 * K (ε⁻¹ • z) := by ring
    · refine Eventually.of_forall fun z ↦ ?_
      have hcos : Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦
          Real.cos (f p.1 (p.2 + z) - f p.1 p.2)) :=
        Real.continuous_cos.comp
          ((hf_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hf_cont)
      have hfd : Continuous (fun p : S × EuclideanSpace ℝ (Fin d) ↦
          fderiv ℝ (f p.1) (p.2 + z) - fderiv ℝ (f p.1) p.2) :=
        (hf_fd.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hf_fd
      exact (hcos.smul hfd).const_smul (K (ε⁻¹ • z))
  exact hcont_int.const_smul ((unitBallVolume d * ε ^ (d + 2))⁻¹)

lemma continuous_intervalIntegral_slice {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 ≤ T)
    {G : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) → E} (hG_cont : Continuous G)
    {C : ℝ} (hC : ∀ p, ‖G p‖ ≤ C) :
    Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      ∫ s in (0 : ℝ)..p.1.1, G (picardClampIcc hT s, p.2)) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  rw [Metric.continuousAt_iff]
  intro η hη
  let C' : ℝ := max C 1
  have hC'_pos : 0 < C' := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hcomp_Icc : IsCompact (Set.univ : Set (Set.Icc (0 : ℝ) T)) :=
    (isCompact_iff_compactSpace.mp (isCompact_Icc (a := (0 : ℝ)) (b := T))).isCompact_univ
  have hcomp : IsCompact ((Set.univ : Set (Set.Icc (0 : ℝ) T)) ×ˢ
      Metric.closedBall p₀.2 1) :=
    hcomp_Icc.prod (isCompact_closedBall p₀.2 1)
  have huc : UniformContinuousOn G
      ((Set.univ : Set (Set.Icc (0 : ℝ) T)) ×ˢ Metric.closedBall p₀.2 1) :=
    hcomp.uniformContinuousOn_of_continuous hG_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  let η₁ : ℝ := η / (2 * (T + 1))
  have hη₁ : 0 < η₁ := by positivity
  rcases huc η₁ hη₁ with ⟨δ₁, hδ₁, huc_spec⟩
  let δ : ℝ := min (min δ₁ 1) (η / (2 * C'))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  have hp1 : dist p.1 p₀.1 < δ := (le_max_left _ _).trans_lt hp
  have hp2 : dist p.2 p₀.2 < δ := (le_max_right _ _).trans_lt hp
  have hp2_ball : p.2 ∈ Metric.closedBall p₀.2 1 :=
    Metric.mem_closedBall.mpr (hp2.le.trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hp₀2_ball : p₀.2 ∈ Metric.closedBall p₀.2 1 := Metric.mem_closedBall_self zero_le_one
  let g : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) → ℝ → E :=
    fun q s ↦ G (picardClampIcc hT s, q.2)
  have hg_cont : ∀ q, Continuous (g q) := fun q ↦
    hG_cont.comp ((continuous_picardClampIcc hT).prodMk continuous_const)
  have hg_int : ∀ q a b, IntervalIntegrable (g q) MeasureTheory.volume a b := fun q a b ↦
    (hg_cont q).intervalIntegrable a b
  have hsplit : (∫ s in (0 : ℝ)..p.1.1, g p s) - ∫ s in (0 : ℝ)..p₀.1.1, g p₀ s =
      ((∫ s in (0 : ℝ)..p₀.1.1, g p s) - ∫ s in (0 : ℝ)..p₀.1.1, g p₀ s) +
        ∫ s in p₀.1.1..p.1.1, g p s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_int p 0 p₀.1.1)
      (hg_int p p₀.1.1 p.1.1)]
    abel
  have hterm1 : ‖(∫ s in (0 : ℝ)..p₀.1.1, g p s) - ∫ s in (0 : ℝ)..p₀.1.1, g p₀ s‖ < η / 2 := by
    rw [← intervalIntegral.integral_sub (hg_int p 0 p₀.1.1) (hg_int p₀ 0 p₀.1.1)]
    have hnorm : ‖∫ s in (0 : ℝ)..p₀.1.1, (g p s - g p₀ s)‖ ≤ η₁ * |p₀.1.1 - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ ?_
      have hdist : dist (picardClampIcc hT s, p.2) (picardClampIcc hT s, p₀.2) < δ₁ := by
        have h1 : dist (picardClampIcc hT s, p.2) (picardClampIcc hT s, p₀.2) = dist p.2 p₀.2 := by
          simp [Prod.dist_eq]
        rw [h1]
        exact hp2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      rw [← dist_eq_norm]
      exact (huc_spec (picardClampIcc hT s, p.2) ⟨trivial, hp2_ball⟩
        (picardClampIcc hT s, p₀.2) ⟨trivial, hp₀2_ball⟩ hdist).le
    have hp₀_abs : |p₀.1.1 - 0| ≤ T := by
      rw [sub_zero, abs_of_nonneg p₀.1.2.1]; exact p₀.1.2.2
    calc
      ‖∫ s in (0 : ℝ)..p₀.1.1, (g p s - g p₀ s)‖ ≤ η₁ * |p₀.1.1 - 0| := hnorm
      _ ≤ η₁ * T := mul_le_mul_of_nonneg_left hp₀_abs hη₁.le
      _ < η₁ * (T + 1) := mul_lt_mul_of_pos_left (lt_add_one T) hη₁
      _ = η / 2 := by dsimp only [η₁]; field_simp [(by linarith : (0 : ℝ) < T + 1)]
  have hterm2 : ‖∫ s in p₀.1.1..p.1.1, g p s‖ < η / 2 := by
    have hnorm : ‖∫ s in p₀.1.1..p.1.1, g p s‖ ≤ C' * |p.1.1 - p₀.1.1| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦
        (hC _).trans (le_max_left C 1)
    have hdt : |p.1.1 - p₀.1.1| < η / (2 * C') := by
      simpa [Real.dist_eq, Subtype.dist_eq] using hp1.trans_le (min_le_right _ _)
    calc
      ‖∫ s in p₀.1.1..p.1.1, g p s‖ ≤ C' * |p.1.1 - p₀.1.1| := hnorm
      _ < C' * (η / (2 * C')) := mul_lt_mul_of_pos_left hdt hC'_pos
      _ = η / 2 := by field_simp [hC'_pos.ne']
  rw [dist_eq_norm]
  calc
    ‖(∫ s in (0 : ℝ)..p.1.1, g p s) - ∫ s in (0 : ℝ)..p₀.1.1, g p₀ s‖
      = ‖((∫ s in (0 : ℝ)..p₀.1.1, g p s) - ∫ s in (0 : ℝ)..p₀.1.1, g p₀ s) +
          ∫ s in p₀.1.1..p.1.1, g p s‖ := by rw [hsplit]
    _ ≤ ‖(∫ s in (0 : ℝ)..p₀.1.1, g p s) - ∫ s in (0 : ℝ)..p₀.1.1, g p₀ s‖ +
          ‖∫ s in p₀.1.1..p.1.1, g p s‖ := norm_add_le _ _
    _ < η / 2 + η / 2 := add_lt_add hterm1 hterm2
    _ = η := add_halves η

end PicardInit

end PicardBanach

end Papers.arxiv_2402_15311
