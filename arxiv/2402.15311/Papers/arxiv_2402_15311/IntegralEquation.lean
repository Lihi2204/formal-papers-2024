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

public import Papers.arxiv_2402_15311.IntegralEquationDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlocal Kuramoto Integral Equation: Existence, Comparison, and Lipschitz Bound

Formalizes the Banach fixed-point existence and uniqueness of global pseudo-periodic solutions
`integralSol` to the nonlocal Kuramoto integral equation (`prop.existence`), the nonlocal
periodic parabolic comparison principle
`nonlocal_comparison_principle_on_Icc` (`lem:max`), the uniform-in-$\varepsilon$ spatial
Lipschitz estimate `exists_uniform_lipschitz_integralSol` (`lem:lip`), and the $O(\varepsilon^{-1})$
time-Lipschitz bound (`abs_nonlocalSinOp_le_of_lipschitzWith`, `abs_integralSol_sub_le`).

## Main declarations

- `integralSol`: unique global $C([0, \infty); C^1(\mathbb{R}^d))$ pseudo-periodic solution of
  `\label{eq.integral}` / `\label{eq.fixedpoint}` constructed via Bielecki-weighted Picard
  iteration on $[0, T]$ and diagonal patching (`prop.existence`).
- `integralSol_zero`, `isPseudoPeriodicWith_integralSol`, `contDiff_integralSol`,
  `continuous_uncurry_integralSol`, `integralSol_eq_fixedPoint`, `hasDerivWithinAt_integralSol`,
  `hasDerivAt_integralSol`, `eq_integralSol_on_Icc`: regularity, equation satisfaction, and
  uniqueness on $[0, T]$ (`prop.existence`).
- `nonlocal_comparison_principle_on_Icc`: comparison principle for periodic sub- and supersolutions
  of $\partial_t v - \mathcal{L}_\Psi v \ge \partial_t w - \mathcal{L}_\Psi w$ (`lem:max`).
- `exists_uniform_lipschitz_integralSol`, `abs_nonlocalSinOp_le_of_lipschitzWith`,
  `abs_integralSol_sub_le`: $\varepsilon$-uniform spatial Lipschitz bound (`lem:lip`) and
  $O(\varepsilon^{-1})$ time-Lipschitz estimate.

## Source correspondence (`main_black.tex`)

- Lines 529--555, 613--703: `integralSol` and its existence/uniqueness properties.
- Lines 714--751: `nonlocal_comparison_principle_on_Icc`.
- Lines 759--833: `exists_uniform_lipschitz_integralSol`.
- Lines 1057--1066: `abs_nonlocalSinOp_le_of_lipschitzWith`, `abs_integralSol_sub_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set Topology
open scoped BigOperators ContDiff ENNReal Interval NNReal

namespace Papers.arxiv_2402_15311

/-! ### Picard fixed-point existence and uniqueness (`prop.existence`) -/

section PicardExistence

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

private lemma picard_M0_M1_exists {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀) :
    ∃ M₀ M₁ : ℝ, 0 ≤ M₀ ∧ 0 ≤ M₁ ∧
      (∀ x, |u₀ x - linearTilt k x| ≤ M₀) ∧ (∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁) := by
  rcases hu₀_per.sub_linearTilt_isPeriodicTorus.bdd_of_continuous
    (hu₀_c1.continuous.sub (continuous_linearTilt k)) with ⟨M₀, hM₀⟩
  rcases bddAbove_norm_fderiv_of_isPseudoPeriodicWith hu₀_per hu₀_c1 with ⟨M₁, hM₁⟩
  exact ⟨max M₀ 0, max M₁ 0, le_max_right _ _, le_max_right _ _,
    fun x ↦ (hM₀ x).trans (le_max_left _ _), fun x ↦ (hM₁ x).trans (le_max_left _ _)⟩

private noncomputable def picardStepFun (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) {k : Fin d → ℤ} {T M₀ M₁ A L : ℝ}
    (hT : 0 ≤ T) (u : BieleckiPicardState d k T M₀ M₁ A L)
    (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  u₀ x + ∫ s in (0 : ℝ)..t.1, nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x

private lemma picardStepFun_pseudoPeriodic (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) {T M₀ M₁ A L : ℝ} (hT : 0 ≤ T)
    (u : BieleckiPicardState d k T M₀ M₁ A L) (t : Set.Icc (0 : ℝ) T) :
    IsPseudoPeriodicWith (picardStepFun d K ε u₀ hT u t) k := by
  let uExt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ u.toFun (picardClampIcc hT s) y
  have hper : ∀ s ∈ Set.Icc 0 T, IsPseudoPeriodicWith (uExt s) k := fun s _ ↦ u.pseudoPeriodic _
  have hcont : ContinuousOn (Function.uncurry uExt) (Set.Icc 0 T ×ˢ Set.univ) :=
    (u.continuous_uncurry.comp ((continuous_picardClampIcc hT).comp continuous_fst |>.prodMk
      continuous_snd)).continuousOn
  exact isPseudoPeriodicWith_nonlocalPicardMap hK hε hu₀_per hper hcont t.1 t.2

private lemma picardStepFun_hasFDerivAt (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_c1 : ContDiff ℝ 1 u₀) {T M₀ M₁ A L : ℝ} (hT : 0 ≤ T)
    (u : BieleckiPicardState d k T M₀ M₁ A L) (t : Set.Icc (0 : ℝ) T)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (picardStepFun d K ε u₀ hT u t)
      (fderiv ℝ u₀ x + ∫ s in (0 : ℝ)..t.1,
        fderiv ℝ (nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s))) x) x := by
  have h0 : HasFDerivAt u₀ (fderiv ℝ u₀ x) x := (hu₀_c1.differentiable one_ne_zero x).hasFDerivAt
  let fInt : EuclideanSpace ℝ (Fin d) → ℝ → ℝ := fun y s ↦
    nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) y
  have hG_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      nonlocalSinOp d K ε (u.toFun p.1) p.2) :=
    continuous_nonlocalSinOp_slice hK hε u.continuous_uncurry
  have hF1 : ContinuousOn fInt.uncurry (Set.univ ×ˢ [[0, t.1]]) :=
    (hG_cont.comp ((continuous_picardClampIcc hT).comp continuous_snd |>.prodMk
      continuous_fst)).continuousOn
  have hF2 : ∀ s ∈ [[0, t.1]], DifferentiableOn ℝ (fun y ↦ fInt y s) Set.univ := fun s _ ↦
    ((contDiff_one_nonlocalSinOp hK hε (u.pseudoPeriodic _)
      (u.contDiff_space _)).differentiable one_ne_zero).differentiableOn
  have hF3_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      fderiv ℝ (nonlocalSinOp d K ε (u.toFun p.1)) p.2) :=
    continuous_fderiv_nonlocalSinOp_slice hK hε u.pseudoPeriodic u.contDiff_space
      u.continuous_uncurry u.continuous_fderiv
      ⟨|M₁| * Real.exp (2 * |A| * |T|), fun s z ↦ by
        have ht_abs : |s.1| ≤ |T| := by
          rw [abs_of_nonneg s.2.1, abs_of_nonneg (s.2.1.trans s.2.2)]; exact s.2.2
        have h1 : A * s.1 ≤ |A| * |T| :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
        exact (u.bound_fderiv s z).trans (mul_le_mul (le_abs_self M₁)
          (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (abs_nonneg _))⟩
  have hF3 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      fderiv ℝ (fun y ↦ fInt y p.2) p.1) (Set.univ ×ˢ [[0, t.1]]) :=
    (hF3_cont.comp ((continuous_picardClampIcc hT).comp continuous_snd |>.prodMk
      continuous_fst)).continuousOn
  have hint := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := MeasureTheory.volume) (f := fInt) (x₀ := x) Filter.univ_mem hF1 hF2 hF3
  exact h0.add hint

private lemma picardStepFun_bound_sub_tilt (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ} {M₀ : ℝ}
    (hM₀ : ∀ x, |u₀ x - linearTilt k x| ≤ M₀)
    {T M₀' M₁ A L : ℝ} (hT : 0 ≤ T) (hA : (unitBallVolume d * ε ^ 2)⁻¹ ≤ A)
    (hM₀_le : M₀ ≤ M₀')
    (u : BieleckiPicardState d k T M₀' M₁ A L)
    (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    |picardStepFun d K ε u₀ hT u t x - linearTilt k x| ≤ M₀' + A * t.1 := by
  have hsub : picardStepFun d K ε u₀ hT u t x - linearTilt k x =
      (u₀ x - linearTilt k x) + ∫ s in (0 : ℝ)..t.1,
        nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x := by
    dsimp only [picardStepFun]; ring
  rw [hsub]
  have hint_bnd :
      ‖∫ s in (0 : ℝ)..t.1, nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x‖ ≤
      (unitBallVolume d * ε ^ 2)⁻¹ * t.1 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t.1)
      (C := (unitBallVolume d * ε ^ 2)⁻¹)
      (f := fun s ↦ nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x) fun s _ ↦ by
        rw [Real.norm_eq_abs]
        exact abs_nonlocalSinOp_le hK hε (u.contDiff_space (picardClampIcc hT s)).continuous x
    simpa [abs_of_nonneg t.2.1] using h1
  calc
    |(u₀ x - linearTilt k x) + ∫ s in (0 : ℝ)..t.1,
        nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x|
      ≤ |u₀ x - linearTilt k x| + |∫ s in (0 : ℝ)..t.1,
          nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x| := abs_add_le _ _
    _ ≤ M₀ + (unitBallVolume d * ε ^ 2)⁻¹ * t.1 := by
        gcongr
        · exact hM₀ x
        · simpa [Real.norm_eq_abs] using hint_bnd
    _ ≤ M₀' + A * t.1 := by
        have ht0 : 0 ≤ t.1 := t.2.1
        gcongr

private lemma picardStepFun_bound_fderiv (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ} {M₁ : ℝ}
    (hu₀_c1 : ContDiff ℝ 1 u₀) (hM₁_nonneg : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁)
    {T M₀ M₁' A L : ℝ} (hT : 0 ≤ T) (hA : (unitBallVolume d * ε ^ 2)⁻¹ ≤ A)
    (_hA_pos : 0 < A) (hM₁_le : M₁ ≤ M₁')
    (u : BieleckiPicardState d k T M₀ M₁' A L)
    (t : Set.Icc (0 : ℝ) T) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (picardStepFun d K ε u₀ hT u t) x‖ ≤ M₁' * Real.exp (2 * A * t.1) := by
  have hM₁'_nonneg : 0 ≤ M₁' := hM₁_nonneg.trans hM₁_le
  rw [(picardStepFun_hasFDerivAt hK hε hu₀_c1 hT u t x).fderiv]
  let g : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := fun s ↦
    fderiv ℝ (nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s))) x
  have hcont_exp : Continuous (fun s : ℝ ↦ (2 * A) * (M₁' * Real.exp (2 * A * s))) :=
    continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)))
  have hint_bnd : ‖∫ s in (0 : ℝ)..t.1, g s‖ ≤
      ∫ s in (0 : ℝ)..t.1, (2 * A) * (M₁' * Real.exp (2 * A * s)) := by
    refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_
      (hcont_exp.intervalIntegrable 0 t.1)
    refine Eventually.of_forall fun s hs ↦ ?_
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
    let sIcc : Set.Icc (0 : ℝ) T := ⟨s, hs_mem⟩
    change ‖g s‖ ≤ 2 * A * (M₁' * Real.exp (2 * A * s))
    dsimp only [g]
    rw [picardClampIcc_eq hT hs_mem]
    have hle := norm_fderiv_nonlocalSinOp_le hK hε (u.pseudoPeriodic sIcc)
      (u.contDiff_space sIcc) (mul_nonneg hM₁'_nonneg (Real.exp_nonneg _))
      (u.bound_fderiv sIcc) x
    have hcoeff : 2 * (unitBallVolume d * ε ^ 2)⁻¹ ≤ 2 * A := by linarith
    exact hle.trans (mul_le_mul_of_nonneg_right hcoeff
      (mul_nonneg hM₁'_nonneg (Real.exp_nonneg _)))
  have hint_eval : (∫ s in (0 : ℝ)..t.1, (2 * A) * (M₁' * Real.exp (2 * A * s))) =
      M₁' * (Real.exp (2 * A * t.1) - 1) := by
    let F : ℝ → ℝ := fun s ↦ M₁' * Real.exp (2 * A * s)
    have hderiv : ∀ s ∈ [[0, t.1]], HasDerivAt F ((2 * A) * (M₁' * Real.exp (2 * A * s))) s := by
      intro s _
      have h1 : HasDerivAt (fun r : ℝ ↦ 2 * A * r) (2 * A) s := by
        simpa using (hasDerivAt_id s).const_mul (2 * A)
      have h2 := h1.exp.const_mul M₁'
      refine h2.congr_deriv ?_
      ring
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont_exp.intervalIntegrable 0 t.1)
    simpa [F, mul_zero, Real.exp_zero, mul_sub] using hint_eq
  calc
    ‖fderiv ℝ u₀ x + ∫ s in (0 : ℝ)..t.1, g s‖
      ≤ ‖fderiv ℝ u₀ x‖ + ‖∫ s in (0 : ℝ)..t.1, g s‖ := norm_add_le _ _
    _ ≤ M₁ + M₁' * (Real.exp (2 * A * t.1) - 1) := add_le_add (hM₁ x) (hint_bnd.trans_eq hint_eval)
    _ ≤ M₁' + M₁' * (Real.exp (2 * A * t.1) - 1) := add_le_add hM₁_le le_rfl
    _ = M₁' * Real.exp (2 * A * t.1) := by ring

private noncomputable def picardStep (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T M₀ M₁ A L : ℝ} (hT : 0 ≤ T) (hA : (unitBallVolume d * ε ^ 2)⁻¹ ≤ A) (hA_pos : 0 < A)
    (hM₀ : ∀ x, |u₀ x - linearTilt k x| ≤ M₀)
    (hM₁_nonneg : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁)
    (u : BieleckiPicardState d k T M₀ M₁ A L) :
    BieleckiPicardState d k T M₀ M₁ A L where
  toFun := picardStepFun d K ε u₀ hT u
  pseudoPeriodic := picardStepFun_pseudoPeriodic hK hε hu₀_per hT u
  contDiff_space t := by
    rw [contDiff_one_iff_hasFDerivAt]
    have hF3_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (nonlocalSinOp d K ε (u.toFun p.1)) p.2) :=
      continuous_fderiv_nonlocalSinOp_slice hK hε u.pseudoPeriodic u.contDiff_space
        u.continuous_uncurry u.continuous_fderiv
        ⟨|M₁| * Real.exp (2 * |A| * |T|), fun s z ↦ by
          have ht_abs : |s.1| ≤ |T| := by
            rw [abs_of_nonneg s.2.1, abs_of_nonneg (s.2.1.trans s.2.2)]; exact s.2.2
          have h1 : A * s.1 ≤ |A| * |T| :=
            (le_abs_self _).trans
              (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
          exact (u.bound_fderiv s z).trans (mul_le_mul (le_abs_self M₁)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (abs_nonneg _))⟩
    have hC_bnd : ∃ C : ℝ, ∀ p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (nonlocalSinOp d K ε (u.toFun p.1)) p.2‖ ≤ C :=
      ⟨2 * (unitBallVolume d * ε ^ 2)⁻¹ * (M₁ * Real.exp (2 * |A| * |T|)), fun p ↦ by
        have ht_abs : |p.1.1| ≤ |T| := by
          rw [abs_of_nonneg p.1.2.1, abs_of_nonneg (p.1.2.1.trans p.1.2.2)]; exact p.1.2.2
        have h1 : A * p.1.1 ≤ |A| * |T| :=
          (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
        have hB : ∀ z, ‖fderiv ℝ (u.toFun p.1) z‖ ≤ M₁ * Real.exp (2 * |A| * |T|) := fun z ↦
          (u.bound_fderiv p.1 z).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM₁_nonneg)
        exact norm_fderiv_nonlocalSinOp_le hK hε (u.pseudoPeriodic p.1) (u.contDiff_space p.1)
          (mul_nonneg hM₁_nonneg (Real.exp_nonneg _)) hB p.2⟩
    rcases hC_bnd with ⟨C, hC⟩
    have hcont_int := continuous_intervalIntegral_slice hT hF3_cont hC
    refine ⟨fun x ↦ fderiv ℝ u₀ x + ∫ s in (0 : ℝ)..t.1,
        fderiv ℝ (nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s))) x,
      (hu₀_c1.continuous_fderiv one_ne_zero).add
        (hcont_int.comp (continuous_const.prodMk continuous_id)),
      fun x ↦ picardStepFun_hasFDerivAt hK hε hu₀_c1 hT u t x⟩
  continuous_uncurry := by
    have hG_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        nonlocalSinOp d K ε (u.toFun p.1) p.2) :=
      continuous_nonlocalSinOp_slice hK hε u.continuous_uncurry
    have hcont_int := continuous_intervalIntegral_slice hT hG_cont
      (C := (unitBallVolume d * ε ^ 2)⁻¹) fun p ↦ by
        rw [Real.norm_eq_abs]; exact abs_nonlocalSinOp_le hK hε (u.contDiff_space _).continuous p.2
    exact (hu₀_c1.continuous.comp continuous_snd).add hcont_int
  continuous_fderiv := by
    have hF3_cont : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (nonlocalSinOp d K ε (u.toFun p.1)) p.2) :=
      continuous_fderiv_nonlocalSinOp_slice hK hε u.pseudoPeriodic u.contDiff_space
        u.continuous_uncurry u.continuous_fderiv
        ⟨M₁ * Real.exp (2 * |A| * |T|), fun s z ↦ by
          have ht_abs : |s.1| ≤ |T| := by
            rw [abs_of_nonneg s.2.1, abs_of_nonneg (s.2.1.trans s.2.2)]; exact s.2.2
          have h1 : A * s.1 ≤ |A| * |T| :=
            (le_abs_self _).trans
              (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
          exact (u.bound_fderiv s z).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM₁_nonneg)⟩
    have hC : ∀ p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (nonlocalSinOp d K ε (u.toFun p.1)) p.2‖ ≤
          2 * (unitBallVolume d * ε ^ 2)⁻¹ * (M₁ * Real.exp (2 * |A| * |T|)) := fun p ↦ by
      have ht_abs : |p.1.1| ≤ |T| := by
        rw [abs_of_nonneg p.1.2.1, abs_of_nonneg (p.1.2.1.trans p.1.2.2)]; exact p.1.2.2
      have h1 : A * p.1.1 ≤ |A| * |T| :=
        (le_abs_self _).trans
          (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
      have hB : ∀ z, ‖fderiv ℝ (u.toFun p.1) z‖ ≤ M₁ * Real.exp (2 * |A| * |T|) := fun z ↦
        (u.bound_fderiv p.1 z).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hM₁_nonneg)
      exact norm_fderiv_nonlocalSinOp_le hK hε (u.pseudoPeriodic p.1) (u.contDiff_space p.1)
        (mul_nonneg hM₁_nonneg (Real.exp_nonneg _)) hB p.2
    have hcont_int := continuous_intervalIntegral_slice hT hF3_cont hC
    have heq : (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (picardStepFun d K ε u₀ hT u p.1) p.2) =
        fun p ↦ fderiv ℝ u₀ p.2 + ∫ s in (0 : ℝ)..p.1.1,
          fderiv ℝ (nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s))) p.2 := by
      ext p : 1; exact (picardStepFun_hasFDerivAt hK hε hu₀_c1 hT u p.1 p.2).fderiv
    rw [heq]
    exact ((hu₀_c1.continuous_fderiv one_ne_zero).comp continuous_snd).add hcont_int
  bound_sub_tilt := picardStepFun_bound_sub_tilt hK hε hM₀ hT hA le_rfl u
  bound_fderiv := picardStepFun_bound_fderiv hK hε hu₀_c1 hM₁_nonneg hM₁ hT hA hA_pos le_rfl u

private lemma contractingWith_picardStep (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T M₀ M₁ A L : ℝ} (hT : 0 ≤ T) (hA : (unitBallVolume d * ε ^ 2)⁻¹ ≤ A) (hA_pos : 0 < A)
    (hM₀ : ∀ x, |u₀ x - linearTilt k x| ≤ M₀)
    (hM₁_nonneg : 0 ≤ M₁) (hM₁ : ∀ x, ‖fderiv ℝ u₀ x‖ ≤ M₁)
    (hL_pos : 0 < L)
    (hL_bound : 2 * (4 * (unitBallVolume d * ε ^ 2)⁻¹ * (1 + M₁ * Real.exp (2 * A * T))) ≤ L)
    (hT_ne : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩) :
    ContractingWith (1 / 2 : ℝ≥0)
      (picardStep hK hε hu₀_per hu₀_c1 hT hA hA_pos hM₀ hM₁_nonneg hM₁ (L := L)) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  let F := picardStep hK hε hu₀_per hu₀_c1 hT hA hA_pos hM₀ hM₁_nonneg hM₁ (L := L)
  change dist (F u) (F v) ≤ (1 / 2 : ℝ) * dist u v
  let Bmax : ℝ := M₁ * Real.exp (2 * A * T)
  have hBmax_nonneg : 0 ≤ Bmax := mul_nonneg hM₁_nonneg (Real.exp_nonneg _)
  let K0 : ℝ := 4 * (unitBallVolume d * ε ^ 2)⁻¹ * (1 + Bmax)
  have hweighted_le : ∀ (s : Set.Icc (0 : ℝ) T) (z : EuclideanSpace ℝ (Fin d)),
      |u.toFun s z - v.toFun s z| ≤ Real.exp (L * s.1) * dist u v ∧
      ‖fderiv ℝ (u.toFun s) z - fderiv ℝ (v.toFun s) z‖ ≤ Real.exp (L * s.1) * dist u v := by
    intro s z
    have hval_nonneg : 0 ≤ BieleckiPicardState.sliceValDist u v s := by
      refine le_csSup_of_le ?_ ⟨0, rfl⟩ (abs_nonneg _)
      refine ⟨(M₀ + A * s.1) + (M₀ + A * s.1), ?_⟩
      rintro _ ⟨w, rfl⟩; dsimp only
      have hsub : u.toFun s w - v.toFun s w =
          (u.toFun s w - linearTilt k w) - (v.toFun s w - linearTilt k w) := by ring
      rw [hsub]
      exact (abs_sub _ _).trans (add_le_add (u.bound_sub_tilt s w) (v.bound_sub_tilt s w))
    have hderiv_nonneg : 0 ≤ BieleckiPicardState.sliceDerivDist u v s := by
      refine le_csSup_of_le ?_ ⟨0, rfl⟩ (norm_nonneg _)
      refine ⟨M₁ * Real.exp (2 * A * s.1) + M₁ * Real.exp (2 * A * s.1), ?_⟩
      rintro _ ⟨w, rfl⟩; dsimp only
      exact (norm_sub_le _ _).trans (add_le_add (u.bound_fderiv s w) (v.bound_fderiv s w))
    have hval_z : |u.toFun s z - v.toFun s z| ≤ BieleckiPicardState.sliceValDist u v s := by
      refine le_csSup ?_ ⟨z, rfl⟩
      refine ⟨(M₀ + A * s.1) + (M₀ + A * s.1), ?_⟩
      rintro _ ⟨w, rfl⟩; dsimp only
      have hsub : u.toFun s w - v.toFun s w =
          (u.toFun s w - linearTilt k w) - (v.toFun s w - linearTilt k w) := by ring
      rw [hsub]
      exact (abs_sub _ _).trans (add_le_add (u.bound_sub_tilt s w) (v.bound_sub_tilt s w))
    have hderiv_z : ‖fderiv ℝ (u.toFun s) z - fderiv ℝ (v.toFun s) z‖ ≤
        BieleckiPicardState.sliceDerivDist u v s := by
      refine le_csSup ?_ ⟨z, rfl⟩
      refine ⟨M₁ * Real.exp (2 * A * s.1) + M₁ * Real.exp (2 * A * s.1), ?_⟩
      rintro _ ⟨w, rfl⟩; dsimp only
      exact (norm_sub_le _ _).trans (add_le_add (u.bound_fderiv s w) (v.bound_fderiv s w))
    have hdist_bnd : BieleckiPicardState.weightedSliceDist u v s ≤ dist u v := by
      change BieleckiPicardState.weightedSliceDist u v s ≤
        sSup (Set.range (BieleckiPicardState.weightedSliceDist u v))
      refine le_csSup ?_ ⟨s, rfl⟩
      refine ⟨((|M₀| + |A| * |T| + (|M₀| + |A| * |T|)) +
          (2 * |M₁| * Real.exp (2 * |A| * |T|))) * Real.exp (|L| * |T|), ?_⟩
      rintro _ ⟨t', rfl⟩
      have ht_abs : |t'.1| ≤ |T| := by
        rw [abs_of_nonneg t'.2.1, abs_of_nonneg (t'.2.1.trans t'.2.2)]; exact t'.2.2
      have hv_le : BieleckiPicardState.sliceValDist u v t' ≤
          |M₀| + |A| * |T| + (|M₀| + |A| * |T|) := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨w, rfl⟩; dsimp only
        have hsub : u.toFun t' w - v.toFun t' w =
            (u.toFun t' w - linearTilt k w) - (v.toFun t' w - linearTilt k w) := by ring
        have h1 : M₀ + A * t'.1 ≤ |M₀| + |A| * |T| := by
          have ha : A * t'.1 ≤ |A| * |T| := (le_abs_self _).trans
            (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
          linarith [le_abs_self M₀]
        rw [hsub]
        exact (abs_sub _ _).trans (add_le_add ((u.bound_sub_tilt t' w).trans h1)
          ((v.bound_sub_tilt t' w).trans h1))
      have hd_le : BieleckiPicardState.sliceDerivDist u v t' ≤
          2 * |M₁| * Real.exp (2 * |A| * |T|) := by
        refine csSup_le (Set.range_nonempty _) ?_
        rintro _ ⟨w, rfl⟩; dsimp only
        have hexp : M₁ * Real.exp (2 * A * t'.1) ≤ |M₁| * Real.exp (2 * |A| * |T|) := by
          have ha : 2 * A * t'.1 ≤ 2 * |A| * |T| := by
            have h1 : A * t'.1 ≤ |A| * |T| := (le_abs_self _).trans
              (by rw [abs_mul]; exact mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
            linarith
          exact mul_le_mul (le_abs_self M₁) (Real.exp_le_exp.mpr ha)
            (Real.exp_nonneg _) (abs_nonneg _)
        calc
          ‖fderiv ℝ (u.toFun t') w - fderiv ℝ (v.toFun t') w‖
            ≤ ‖fderiv ℝ (u.toFun t') w‖ + ‖fderiv ℝ (v.toFun t') w‖ := norm_sub_le _ _
          _ ≤ M₁ * Real.exp (2 * A * t'.1) + M₁ * Real.exp (2 * A * t'.1) :=
              add_le_add (u.bound_fderiv t' w) (v.bound_fderiv t' w)
          _ ≤ |M₁| * Real.exp (2 * |A| * |T|) + |M₁| * Real.exp (2 * |A| * |T|) :=
              add_le_add hexp hexp
          _ = 2 * |M₁| * Real.exp (2 * |A| * |T|) := by ring
      have hexp_L : Real.exp (-L * t'.1) ≤ Real.exp (|L| * |T|) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : -L * t'.1 ≤ |-L * t'.1| := le_abs_self _
        rw [abs_mul, abs_neg] at h1
        exact h1.trans (mul_le_mul (le_refl _) ht_abs (abs_nonneg _) (abs_nonneg _))
      exact mul_le_mul (add_le_add hv_le hd_le) hexp_L (Real.exp_nonneg _) (by positivity)
    change (BieleckiPicardState.sliceValDist u v s + BieleckiPicardState.sliceDerivDist u v s) *
      Real.exp (-L * s.1) ≤ dist u v at hdist_bnd
    rw [← le_div_iff₀ (Real.exp_pos _),
      div_eq_mul_inv, neg_mul, Real.exp_neg, inv_inv, mul_comm (dist u v)] at hdist_bnd
    exact ⟨(hval_z.trans (le_add_of_nonneg_right hderiv_nonneg)).trans hdist_bnd,
      (hderiv_z.trans (le_add_of_nonneg_left hval_nonneg)).trans hdist_bnd⟩
  have hslice : ∀ t : Set.Icc (0 : ℝ) T,
      BieleckiPicardState.weightedSliceDist (F u) (F v) t ≤ (1 / 2 : ℝ) * dist u v := by
    intro t
    have hcont_exp : Continuous (fun s : ℝ ↦ Real.exp (L * s)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hval : BieleckiPicardState.sliceValDist (F u) (F v) t ≤
        ∫ s in (0 : ℝ)..t.1, 2 * (unitBallVolume d * ε ^ 2)⁻¹ *
          Real.exp (L * s) * dist u v := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp only [F, picardStep, picardStepFun]
      have hsub : (u₀ x + ∫ s in (0 : ℝ)..t.1,
            nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x) -
          (u₀ x + ∫ s in (0 : ℝ)..t.1,
            nonlocalSinOp d K ε (v.toFun (picardClampIcc hT s)) x) =
          ∫ s in (0 : ℝ)..t.1,
            (nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x -
              nonlocalSinOp d K ε (v.toFun (picardClampIcc hT s)) x) := by
        have hIu : IntervalIntegrable (fun s ↦
            nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s)) x)
            MeasureTheory.volume 0 t.1 :=
          ((continuous_nonlocalSinOp_slice hK hε u.continuous_uncurry).comp
            ((continuous_picardClampIcc hT).prodMk continuous_const)).intervalIntegrable 0 t.1
        have hIv : IntervalIntegrable (fun s ↦
            nonlocalSinOp d K ε (v.toFun (picardClampIcc hT s)) x)
            MeasureTheory.volume 0 t.1 :=
          ((continuous_nonlocalSinOp_slice hK hε v.continuous_uncurry).comp
            ((continuous_picardClampIcc hT).prodMk continuous_const)).intervalIntegrable 0 t.1
        rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hIu hIv]
      rw [hsub, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_
        (((continuous_const.mul hcont_exp).mul continuous_const).intervalIntegrable 0 t.1)
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      let sIcc : Set.Icc (0 : ℝ) T := ⟨s, hs_mem⟩
      rw [picardClampIcc_eq hT hs_mem, Real.norm_eq_abs]
      have hle := abs_nonlocalSinOp_sub_le hK hε (u.contDiff_space sIcc).continuous
        (v.contDiff_space sIcc).continuous (mul_nonneg (Real.exp_nonneg _) dist_nonneg)
        (fun z ↦ (hweighted_le sIcc z).1) x
      exact hle.trans_eq (by ring)
    have hderiv : BieleckiPicardState.sliceDerivDist (F u) (F v) t ≤
        ∫ s in (0 : ℝ)..t.1, (2 * (unitBallVolume d * ε ^ 2)⁻¹ +
          4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) * Real.exp (L * s) * dist u v := by
      refine csSup_le (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      dsimp only [F, picardStep]
      rw [(picardStepFun_hasFDerivAt hK hε hu₀_c1 hT u t x).fderiv,
        (picardStepFun_hasFDerivAt hK hε hu₀_c1 hT v t x).fderiv, add_sub_add_left_eq_sub]
      have hIu : IntervalIntegrable (fun s ↦
          fderiv ℝ (nonlocalSinOp d K ε (u.toFun (picardClampIcc hT s))) x)
          MeasureTheory.volume 0 t.1 :=
        ((continuous_fderiv_nonlocalSinOp_slice hK hε u.pseudoPeriodic u.contDiff_space
          u.continuous_uncurry u.continuous_fderiv
          ⟨Bmax, fun s z ↦ (u.bound_fderiv s z).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left s.2.2 (by linarith))) hM₁_nonneg)⟩).comp
          ((continuous_picardClampIcc hT).prodMk continuous_const)).intervalIntegrable 0 t.1
      have hIv : IntervalIntegrable (fun s ↦
          fderiv ℝ (nonlocalSinOp d K ε (v.toFun (picardClampIcc hT s))) x)
          MeasureTheory.volume 0 t.1 :=
        ((continuous_fderiv_nonlocalSinOp_slice hK hε v.pseudoPeriodic v.contDiff_space
          v.continuous_uncurry v.continuous_fderiv
          ⟨Bmax, fun s z ↦ (v.bound_fderiv s z).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left s.2.2 (by linarith))) hM₁_nonneg)⟩).comp
          ((continuous_picardClampIcc hT).prodMk continuous_const)).intervalIntegrable 0 t.1
      rw [← intervalIntegral.integral_sub hIu hIv]
      refine intervalIntegral.norm_integral_le_of_norm_le t.2.1 ?_
        (((continuous_const.mul hcont_exp).mul continuous_const).intervalIntegrable 0 t.1)
      refine Eventually.of_forall fun s hs ↦ ?_
      have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      let sIcc : Set.Icc (0 : ℝ) T := ⟨s, hs_mem⟩
      rw [picardClampIcc_eq hT hs_mem]
      have hBv : ∀ z, ‖fderiv ℝ (v.toFun sIcc) z‖ ≤ Bmax := fun z ↦
        (v.bound_fderiv sIcc z).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left hs_mem.2 (by linarith))) hM₁_nonneg)
      have hsub_bnd := norm_fderiv_nonlocalSinOp_sub_le hK hε (u.pseudoPeriodic sIcc)
        (u.contDiff_space sIcc) (v.pseudoPeriodic sIcc) (v.contDiff_space sIcc)
        (mul_nonneg (Real.exp_nonneg _) dist_nonneg)
        (mul_nonneg (Real.exp_nonneg _) dist_nonneg) hBmax_nonneg
        (fun z ↦ (hweighted_le sIcc z).1) (fun z ↦ (hweighted_le sIcc z).2) hBv x
      refine hsub_bnd.trans_eq ?_; ring
    have hsum_int :
        BieleckiPicardState.sliceValDist (F u) (F v) t +
          BieleckiPicardState.sliceDerivDist (F u) (F v) t ≤
          K0 * dist u v * ((Real.exp (L * t.1) - 1) / L) := by
      have hval_eval : (∫ s in (0 : ℝ)..t.1, 2 * (unitBallVolume d * ε ^ 2)⁻¹ *
          Real.exp (L * s) * dist u v) =
          (2 * (unitBallVolume d * ε ^ 2)⁻¹ * dist u v) * ((Real.exp (L * t.1) - 1) / L) := by
        let G0 : ℝ → ℝ := fun s ↦
          (2 * (unitBallVolume d * ε ^ 2)⁻¹ * dist u v) * (Real.exp (L * s) / L)
        have hd : ∀ s ∈ [[0, t.1]], HasDerivAt G0
            (2 * (unitBallVolume d * ε ^ 2)⁻¹ * Real.exp (L * s) * dist u v) s := by
          intro s _
          have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (L * r)) (L * Real.exp (L * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp
          have h2 := (h1.div_const L).const_mul (2 * (unitBallVolume d * ε ^ 2)⁻¹ * dist u v)
          refine h2.congr_deriv ?_
          field_simp [hL_pos.ne']
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_const.mul hcont_exp).mul continuous_const).intervalIntegrable 0 t.1)
        rw [heq]; dsimp only [G0]; simp [mul_zero, Real.exp_zero]; ring
      have hderiv_eval : (∫ s in (0 : ℝ)..t.1,
          (2 * (unitBallVolume d * ε ^ 2)⁻¹ + 4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) *
            Real.exp (L * s) * dist u v) =
          ((2 * (unitBallVolume d * ε ^ 2)⁻¹ + 4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) *
            dist u v) * ((Real.exp (L * t.1) - 1) / L) := by
        let G1 : ℝ → ℝ := fun s ↦ ((2 * (unitBallVolume d * ε ^ 2)⁻¹ +
          4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) * dist u v) * (Real.exp (L * s) / L)
        have hd : ∀ s ∈ [[0, t.1]], HasDerivAt G1
            ((2 * (unitBallVolume d * ε ^ 2)⁻¹ + 4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) *
              Real.exp (L * s) * dist u v) s := by
          intro s _
          have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (L * r)) (L * Real.exp (L * s)) s := by
            simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp
          have h2 := (h1.div_const L).const_mul
            ((2 * (unitBallVolume d * ε ^ 2)⁻¹ +
              4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) * dist u v)
          refine h2.congr_deriv ?_
          field_simp [hL_pos.ne']
        have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (((continuous_const.mul hcont_exp).mul continuous_const).intervalIntegrable 0 t.1)
        rw [heq]; dsimp only [G1]; simp [mul_zero, Real.exp_zero]; ring
      calc
        BieleckiPicardState.sliceValDist (F u) (F v) t +
            BieleckiPicardState.sliceDerivDist (F u) (F v) t
          ≤ (2 * (unitBallVolume d * ε ^ 2)⁻¹ * dist u v) * ((Real.exp (L * t.1) - 1) / L) +
              ((2 * (unitBallVolume d * ε ^ 2)⁻¹ + 4 * (unitBallVolume d * ε ^ 2)⁻¹ * Bmax) *
                dist u v) * ((Real.exp (L * t.1) - 1) / L) :=
            add_le_add (hval.trans_eq hval_eval) (hderiv.trans_eq hderiv_eval)
        _ = (4 * (unitBallVolume d * ε ^ 2)⁻¹ * (1 + Bmax)) * dist u v *
              ((Real.exp (L * t.1) - 1) / L) := by ring
    calc
      BieleckiPicardState.weightedSliceDist (F u) (F v) t
        = (BieleckiPicardState.sliceValDist (F u) (F v) t +
            BieleckiPicardState.sliceDerivDist (F u) (F v) t) * Real.exp (-L * t.1) := rfl
      _ ≤ (K0 * dist u v * ((Real.exp (L * t.1) - 1) / L)) * Real.exp (-L * t.1) :=
          mul_le_mul_of_nonneg_right hsum_int (Real.exp_nonneg _)
      _ = (K0 / L) * (1 - Real.exp (-L * t.1)) * dist u v := by
          have hexp_mul : Real.exp (L * t.1) * Real.exp (-L * t.1) = 1 := by
            rw [← Real.exp_add]; simp
          have hexp_sub : (Real.exp (L * t.1) - 1) * Real.exp (-L * t.1) =
              1 - Real.exp (-L * t.1) := by
            rw [sub_mul, one_mul, hexp_mul]
          calc
            K0 * dist u v * ((Real.exp (L * t.1) - 1) / L) * Real.exp (-L * t.1)
              = K0 * dist u v * (((Real.exp (L * t.1) - 1) * Real.exp (-L * t.1)) / L) := by ring
            _ = K0 * dist u v * ((1 - Real.exp (-L * t.1)) / L) := by rw [hexp_sub]
            _ = (K0 / L) * (1 - Real.exp (-L * t.1)) * dist u v := by ring
      _ ≤ (1 / 2 : ℝ) * 1 * dist u v := by
          have hKL : K0 / L ≤ 1 / 2 := (div_le_div_iff₀ hL_pos zero_lt_two).mpr (by linarith)
          have h1e : 1 - Real.exp (-L * t.1) ≤ 1 := by linarith [Real.exp_pos (-L * t.1)]
          have h0e : 0 ≤ 1 - Real.exp (-L * t.1) := by
            have : -L * t.1 ≤ 0 := by nlinarith [hL_pos, t.2.1]
            linarith [Real.exp_le_one_iff.mpr this]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul hKL h1e h0e (by norm_num)) dist_nonneg
      _ = (1 / 2 : ℝ) * dist u v := by ring
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨t, rfl⟩; exact hslice t)

private lemma intervalIntegrable_nonlocalSinOp_Icc (hK : IsInteractionKernel K) {ε : ℝ}
    (hε : 0 < ε) {T a b : ℝ} (_hT : 0 ≤ T) (ha : a ∈ Set.Icc 0 T) (hb : b ∈ Set.Icc 0 T)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (x : EuclideanSpace ℝ (Fin d)) :
    IntervalIntegrable (fun s ↦ nonlocalSinOp d K ε (u s) x) MeasureTheory.volume a b := by
  let uI : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ u s.1 y
  have huI_cont : Continuous (Function.uncurry uI) :=
    hu_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, trivial⟩
  have hslice_full : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      nonlocalSinOp d K ε (uI p.1) p.2) :=
    continuous_nonlocalSinOp_slice hK hε huI_cont
  have hslice_cont : Continuous
      ((fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        nonlocalSinOp d K ε (uI p.1) p.2) ∘ fun s : Set.Icc (0 : ℝ) T ↦ (s, x)) :=
    @Continuous.comp _ _ _ _ _ _ _ _ hslice_full (continuous_id.prodMk continuous_const)
  have hcont_on : ContinuousOn (fun s ↦ nonlocalSinOp d K ε (u s) x) (Set.Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr hslice_cont
  exact (hcont_on.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma fixedPoint_unique_on_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ} {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : ∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k)
    (hv_per : ∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (v t) k)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_fp : ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = nonlocalPicardMap d K ε u₀ u t x)
    (hv_fp : ∀ t ∈ Set.Icc 0 T, ∀ x, v t x = nonlocalPicardMap d K ε u₀ v t x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x := by
  let C0 : ℝ := 2 * (unitBallVolume d * ε ^ 2)⁻¹
  let L : ℝ := 2 * C0
  have hC0_pos : 0 < C0 := mul_pos two_pos (inv_pos.mpr (mul_pos (unitBallVolume_pos d)
    (sq_pos_of_pos hε)))
  have hL_pos : 0 < L := mul_pos two_pos hC0_pos
  let f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p ↦ |u p.1 p.2 - v p.1 p.2| * Real.exp (-L * p.1)
  have hf_cont : ContinuousOn f (Set.Icc 0 T ×ˢ torusBox d) := by
    have hdiff : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2 - v p.1 p.2)
        (Set.Icc 0 T ×ˢ torusBox d) :=
      (hu_cont.sub hv_cont).mono (Set.prod_mono_right (Set.subset_univ _))
    have hexp : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ Real.exp (-L * p.1))
        (Set.Icc 0 T ×ˢ torusBox d) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn
    exact (hdiff.abs).mul hexp
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ torusBox d) :=
    isCompact_Icc.prod (isCompact_torusBox d)
  have hne : (Set.Icc (0 : ℝ) T ×ˢ torusBox d).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT⟩, fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  rcases hcomp.exists_isMaxOn hne hf_cont with ⟨p₀, hp₀, hp₀_max⟩
  let W : ℝ := f p₀
  have hW_nonneg : 0 ≤ W := by
    dsimp only [W, f]; exact mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)
  have hW_global : ∀ s ∈ Set.Icc 0 T, ∀ z : EuclideanSpace ℝ (Fin d),
      |u s z - v s z| ≤ W * Real.exp (L * s) := by
    intro s hs z
    have hper : IsPeriodicTorus (fun y ↦ u s y - v s y) :=
      (hu_per s hs).sub_isPeriodicTorus (hv_per s hs)
    have hmod_eq : |u s z - v s z| = |u s (torusMod z) - v s (torusMod z)| := by
      congr 1; exact (hper.apply_torusMod z).symm
    have hf_le : f (s, torusMod z) ≤ W :=
      hp₀_max ⟨hs, torusMod_mem_torusBox z⟩
    dsimp only [f] at hf_le
    rw [← le_div_iff₀ (Real.exp_pos _), div_eq_mul_inv, neg_mul, Real.exp_neg, inv_inv] at hf_le
    rwa [hmod_eq]
  have hhalf : W ≤ (1 / 2 : ℝ) * W := by
    rcases hp₀ with ⟨hp₀_t, _⟩
    have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
    have hIu := intervalIntegrable_nonlocalSinOp_Icc hK hε hT h0T hp₀_t hu_cont p₀.2
    have hIv := intervalIntegrable_nonlocalSinOp_Icc hK hε hT h0T hp₀_t hv_cont p₀.2
    have hdiff_eq : u p₀.1 p₀.2 - v p₀.1 p₀.2 =
        ∫ s in (0 : ℝ)..p₀.1,
          (nonlocalSinOp d K ε (u s) p₀.2 - nonlocalSinOp d K ε (v s) p₀.2) := by
      rw [hu_fp p₀.1 hp₀_t p₀.2, hv_fp p₀.1 hp₀_t p₀.2, nonlocalPicardMap_apply,
        nonlocalPicardMap_apply, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hIu hIv]
    have hcont_exp : Continuous (fun s : ℝ ↦ C0 * W * Real.exp (L * s)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have hint_le : |u p₀.1 p₀.2 - v p₀.1 p₀.2| ≤
        ∫ s in (0 : ℝ)..p₀.1, C0 * W * Real.exp (L * s) := by
      rw [hdiff_eq, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le hp₀_t.1 ?_
        (hcont_exp.intervalIntegrable 0 p₀.1)
      refine Eventually.of_forall fun s hs ↦ ?_
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans hp₀_t.2⟩
      have hus_cont : Continuous (u s) :=
        hu_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hsT, trivial⟩
      have hvs_cont : Continuous (v s) :=
        hv_cont.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨hsT, trivial⟩
      rw [Real.norm_eq_abs]
      have hsub := abs_nonlocalSinOp_sub_le hK hε hus_cont hvs_cont
        (mul_nonneg hW_nonneg (Real.exp_nonneg _)) (hW_global s hsT) p₀.2
      exact hsub.trans_eq (by dsimp only [C0]; ring)
    have hint_eval : (∫ s in (0 : ℝ)..p₀.1, C0 * W * Real.exp (L * s)) =
        (C0 / L) * W * (Real.exp (L * p₀.1) - 1) := by
      let G : ℝ → ℝ := fun s ↦ (C0 / L) * W * Real.exp (L * s)
      have hd : ∀ s ∈ [[0, p₀.1]], HasDerivAt G (C0 * W * Real.exp (L * s)) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (L * r)) (L * Real.exp (L * s)) s := by
          simpa [mul_comm] using ((hasDerivAt_id s).const_mul L).exp
        refine (h1.const_mul ((C0 / L) * W)).congr_deriv ?_
        field_simp [hL_pos.ne']
      have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont_exp.intervalIntegrable 0 p₀.1)
      rw [heq]; dsimp only [G]; simp [mul_zero, Real.exp_zero]; ring
    calc
      W = |u p₀.1 p₀.2 - v p₀.1 p₀.2| * Real.exp (-L * p₀.1) := rfl
      _ ≤ ((C0 / L) * W * (Real.exp (L * p₀.1) - 1)) * Real.exp (-L * p₀.1) :=
          mul_le_mul_of_nonneg_right (hint_le.trans_eq hint_eval) (Real.exp_nonneg _)
      _ = (C0 / L) * W * (1 - Real.exp (-L * p₀.1)) := by
          have hexp_mul : Real.exp (L * p₀.1) * Real.exp (-L * p₀.1) = 1 := by
            rw [← Real.exp_add]; simp
          have hexp_sub : (Real.exp (L * p₀.1) - 1) * Real.exp (-L * p₀.1) =
              1 - Real.exp (-L * p₀.1) := by
            rw [sub_mul, one_mul, hexp_mul]
          calc
            (C0 / L) * W * (Real.exp (L * p₀.1) - 1) * Real.exp (-L * p₀.1)
              = (C0 / L) * W * ((Real.exp (L * p₀.1) - 1) * Real.exp (-L * p₀.1)) := by ring
            _ = (C0 / L) * W * (1 - Real.exp (-L * p₀.1)) := by rw [hexp_sub]
      _ ≤ (1 / 2 : ℝ) * W * 1 := by
          have hCL : C0 / L = 1 / 2 := by dsimp only [L]; field_simp [hC0_pos.ne']
          have h1e : 1 - Real.exp (-L * p₀.1) ≤ 1 := by linarith [Real.exp_pos (-L * p₀.1)]
          rw [hCL]
          exact mul_le_mul_of_nonneg_left h1e (mul_nonneg (by norm_num) hW_nonneg)
      _ = (1 / 2 : ℝ) * W := by ring
  have hW_zero : W = 0 := by linarith
  intro t ht x
  have hle := hW_global t ht x
  rw [hW_zero, zero_mul] at hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

private lemma picard_fixedPoint_state_on_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ (M₀ M₁ A L : ℝ) (st : BieleckiPicardState d k T M₀ M₁ A L),
      (∀ t ∈ Set.Icc 0 T,
        IsPseudoPeriodicWith (fun x ↦ st.toFun (picardClampIcc hT t) x) k) ∧
      (∀ t ∈ Set.Icc 0 T,
        ContDiff ℝ 1 (fun x ↦ st.toFun (picardClampIcc hT t) x)) ∧
      ContinuousOn (Function.uncurry fun t x ↦ st.toFun (picardClampIcc hT t) x)
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x,
        st.toFun (picardClampIcc hT t) x =
          nonlocalPicardMap d K ε u₀ (fun s y ↦ st.toFun (picardClampIcc hT s) y) t x) := by
  let _inst : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT⟩⟩
  let A : ℝ := (unitBallVolume d * ε ^ 2)⁻¹
  have hA_pos : 0 < A := inv_pos.mpr (mul_pos (unitBallVolume_pos d) (sq_pos_of_pos hε))
  rcases picard_M0_M1_exists hu₀_per hu₀_c1 with ⟨M₀, M₁, _, hM₁_nn, hM₀, hM₁⟩
  let L : ℝ := 2 * (4 * A * (1 + M₁ * Real.exp (2 * A * T)))
  have hL_pos : 0 < L := by positivity
  let _instState : Nonempty (BieleckiPicardState d k T M₀ M₁ A L) :=
    ⟨initPicardState hu₀_per hu₀_c1 hA_pos.le hM₀ hM₁_nn hM₁⟩
  have hcontr := contractingWith_picardStep hK hε hu₀_per hu₀_c1 hT (le_refl A) hA_pos
    hM₀ hM₁_nn hM₁ hL_pos (le_refl L) ⟨⟨0, le_rfl, hT⟩⟩
  let st := hcontr.fixedPoint _
  have hfp : picardStep hK hε hu₀_per hu₀_c1 hT (le_refl A) hA_pos
      hM₀ hM₁_nn hM₁ (L := L) st = st := hcontr.fixedPoint_isFixedPt
  refine ⟨M₀, M₁, A, L, st,
    fun t _ ↦ st.pseudoPeriodic _, fun t _ ↦ st.contDiff_space _, ?_, ?_⟩
  · exact (st.continuous_uncurry.comp
      ((continuous_picardClampIcc hT).comp continuous_fst |>.prodMk continuous_snd)).continuousOn
  · intro t ht x
    have hst_eq := congr_fun (congr_fun (congr_arg BieleckiPicardState.toFun hfp) ⟨t, ht⟩) x
    dsimp only [picardStep, picardStepFun] at hst_eq
    change st.toFun (picardClampIcc hT t) x =
      u₀ x + ∫ s in (0 : ℝ)..t, nonlocalSinOp d K ε (fun y ↦ st.toFun (picardClampIcc hT s) y) x
    rw [picardClampIcc_eq hT ht]
    exact hst_eq.symm

private lemma picard_fixedPoint_exists_on_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (u t)) ∧
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, u t x = nonlocalPicardMap d K ε u₀ u t x) := by
  rcases picard_fixedPoint_state_on_Icc hK hε hu₀_per hu₀_c1 hT with
    ⟨_, _, _, _, st, hu_per, hu_c1, hu_cont, hu_fp⟩
  exact ⟨fun t x ↦ st.toFun (picardClampIcc hT t) x, hu_per, hu_c1, hu_cont, hu_fp⟩

/-- Existence and uniqueness on $[0, T]$ for the nonlocal Kuramoto Picard fixed-point equation. -/
theorem existsUnique_nonlocalPicard_on_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 ≤ T) :
    (∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k) ∧
      (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 1 (u t)) ∧
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, u t x = nonlocalPicardMap d K ε u₀ u t x)) ∧
    (∀ u v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u t) k) →
      (∀ t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (v t) k) →
      ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, u t x = nonlocalPicardMap d K ε u₀ u t x) →
      (∀ t ∈ Set.Icc 0 T, ∀ x, v t x = nonlocalPicardMap d K ε u₀ v t x) →
      ∀ t ∈ Set.Icc 0 T, ∀ x, u t x = v t x) :=
  ⟨picard_fixedPoint_exists_on_Icc hK hε hu₀_per hu₀_c1 hT,
    fun _ _ hu_per hv_per hu_cont hv_cont hu_fp hv_fp ↦
      fixedPoint_unique_on_Icc hK hε hT hu_per hv_per hu_cont hv_cont hu_fp hv_fp⟩

/-- Unique global solution $u^{I, \varepsilon} : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}$
of the nonlocal Kuramoto integral equation, extended by $u_0$ for $t < 0$. -/
noncomputable def integralSol (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if h : IsInteractionKernel K ∧ 0 < ε ∧ IsPseudoPeriodic u₀ ∧ ContDiff ℝ 1 u₀ ∧ 0 ≤ t then
    let hk := h.2.2.1.choose_spec
    let T : ℝ := max t 1
    let hT : 0 ≤ T := le_trans zero_le_one (le_max_right t 1)
    let uT := (existsUnique_nonlocalPicard_on_Icc h.1 h.2.1 hk h.2.2.2.1 hT).1.choose
    uT t x
  else u₀ x

private lemma integralSol_eq_chosen {ε : ℝ} (hK : IsInteractionKernel K) (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu₀_per : IsPseudoPeriodic u₀)
    (hu₀_c1 : ContDiff ℝ 1 u₀) {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    integralSol d K ε u₀ t x =
      (existsUnique_nonlocalPicard_on_Icc hK hε hu₀_per.choose_spec hu₀_c1
        (le_trans zero_le_one (le_max_right t 1))).1.choose t x := by
  classical
  have hcond : IsInteractionKernel K ∧ 0 < ε ∧ IsPseudoPeriodic u₀ ∧ ContDiff ℝ 1 u₀ ∧ 0 ≤ t :=
    ⟨hK, hε, hu₀_per, hu₀_c1, ht⟩
  unfold integralSol
  split_ifs
  rfl

private lemma integralSol_eq_any_on_Icc {ε : ℝ} (hK : IsInteractionKernel K) (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : ∀ s ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u s) k)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_fp : ∀ s ∈ Set.Icc 0 T, ∀ x, u s x = nonlocalPicardMap d K ε u₀ u s x)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin d)) :
    integralSol d K ε u₀ t x = u t x := by
  have hu₀_ex : IsPseudoPeriodic u₀ := hu₀_per.isPseudoPeriodic
  have hk_eq : hu₀_ex.choose = k := hu₀_ex.choose_spec.unique_winding hu₀_per
  let T' : ℝ := max t 1
  have hT' : 0 ≤ T' := le_trans zero_le_one (le_max_right t 1)
  have hex := existsUnique_nonlocalPicard_on_Icc hK hε hu₀_ex.choose_spec hu₀_c1 hT'
  rcases hex.1.choose_spec with ⟨hu'_per, _, hu'_cont, hu'_fp⟩
  have hsubT : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have hsubT' : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 T' := Set.Icc_subset_Icc_right (le_max_left t 1)
  have ht_self : t ∈ Set.Icc (0 : ℝ) t := ⟨ht.1, le_rfl⟩
  have huniq := (existsUnique_nonlocalPicard_on_Icc hK hε hu₀_per hu₀_c1 ht.1).2
    hex.1.choose u
    (fun s hs ↦ hk_eq ▸ hu'_per s (hsubT' hs))
    (fun s hs ↦ hu_per s (hsubT hs))
    (hu'_cont.mono (Set.prod_mono_left hsubT'))
    (hu_cont.mono (Set.prod_mono_left hsubT))
    (fun s hs y ↦ hu'_fp s (hsubT' hs) y)
    (fun s hs y ↦ hu_fp s (hsubT hs) y)
    t ht_self x
  rw [integralSol_eq_chosen hK hε hu₀_ex hu₀_c1 ht.1 x]
  exact huniq

/-- Initial condition $u^{I, \varepsilon}(0, x) = u_0(x)$. -/
@[simp]
theorem integralSol_zero (d : ℕ) (K : EuclideanSpace ℝ (Fin d) → ℝ) (ε : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    integralSol d K ε u₀ 0 x = u₀ x := by
  classical
  by_cases h : IsInteractionKernel K ∧ 0 < ε ∧ IsPseudoPeriodic u₀ ∧ ContDiff ℝ 1 u₀
  · rcases h with ⟨hK, hε, hu₀_per, hu₀_c1⟩
    rw [integralSol_eq_chosen hK hε hu₀_per hu₀_c1 le_rfl x]
    set hex := existsUnique_nonlocalPicard_on_Icc hK hε hu₀_per.choose_spec hu₀_c1
      (le_trans zero_le_one (le_max_right (0 : ℝ) 1))
    have h0 := hex.1.choose_spec.2.2.2 0 ⟨le_rfl, le_trans zero_le_one (le_max_right (0 : ℝ) 1)⟩ x
    rwa [nonlocalPicardMap_zero] at h0
  · unfold integralSol
    split_ifs with hfull
    · exact absurd ⟨hfull.1, hfull.2.1, hfull.2.2.1, hfull.2.2.2.1⟩ h
    · rfl

/-- Spatial pseudo-periodicity with time-independent winding vector $k$ for `integralSol`
(`prop.existence`). -/
theorem isPseudoPeriodicWith_integralSol (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {t : ℝ} (ht : 0 ≤ t) :
    IsPseudoPeriodicWith (integralSol d K ε u₀ t) k := by
  have hu₀_ex : IsPseudoPeriodic u₀ := hu₀_per.isPseudoPeriodic
  have hk_eq : hu₀_ex.choose = k := hu₀_ex.choose_spec.unique_winding hu₀_per
  have hex := existsUnique_nonlocalPicard_on_Icc hK hε hu₀_ex.choose_spec hu₀_c1
    (le_trans zero_le_one (le_max_right t 1))
  have heq : integralSol d K ε u₀ t = hex.1.choose t :=
    funext fun x ↦ integralSol_eq_chosen hK hε hu₀_ex hu₀_c1 ht x
  rw [heq, ← hk_eq]
  exact hex.1.choose_spec.1 t ⟨ht, le_max_left t 1⟩

/-- Spatial $C^1$ regularity of `integralSol d K ε u₀ t` for every $t \ge 0$ (`prop.existence`). -/
theorem contDiff_integralSol (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {t : ℝ} (ht : 0 ≤ t) :
    ContDiff ℝ 1 (integralSol d K ε u₀ t) := by
  have hu₀_ex : IsPseudoPeriodic u₀ := hu₀_per.isPseudoPeriodic
  have hex := existsUnique_nonlocalPicard_on_Icc hK hε hu₀_ex.choose_spec hu₀_c1
    (le_trans zero_le_one (le_max_right t 1))
  have heq : integralSol d K ε u₀ t = hex.1.choose t :=
    funext fun x ↦ integralSol_eq_chosen hK hε hu₀_ex hu₀_c1 ht x
  rw [heq]
  exact hex.1.choose_spec.2.1 t ⟨ht, le_max_left t 1⟩

/-- Joint continuity of `integralSol d K ε u₀` on $[0, \infty) \times \mathbb{R}^d$
(`prop.existence`). -/
theorem continuous_uncurry_integralSol (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀) :
    ContinuousOn (Function.uncurry (integralSol d K ε u₀)) (Set.Ici 0 ×ˢ Set.univ) := by
  intro p hp
  have hp0 : 0 ≤ p.1 := hp.1
  let T : ℝ := p.1 + 1
  have hT : 0 ≤ T := by linarith
  have hex := existsUnique_nonlocalPicard_on_Icc hK hε hu₀_per hu₀_c1 hT
  rcases hex.1.choose_spec with ⟨hu_per, _, hu_cont, hu_fp⟩
  have hnhds : Set.Iio T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 p :=
    (IsOpen.prod isOpen_Iio isOpen_univ).mem_nhds ⟨lt_add_one p.1, trivial⟩
  have hev : Function.uncurry (integralSol d K ε u₀) =ᶠ[𝓝[Set.Ici 0 ×ˢ Set.univ] p]
      Function.uncurry hex.1.choose := by
    rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    refine Filter.mem_of_superset hnhds fun q (hq : q ∈ Set.Iio T ×ˢ Set.univ)
        (hq_mem : q ∈ Set.Ici 0 ×ˢ Set.univ) ↦ ?_
    have hqIcc : q.1 ∈ Set.Icc 0 T := ⟨hq_mem.1, hq.1.le⟩
    exact integralSol_eq_any_on_Icc hK hε hu₀_per hu₀_c1 hu_per hu_cont hu_fp hqIcc q.2
  have hpIcc : p ∈ Set.Icc (0 : ℝ) T ×ˢ Set.univ := ⟨⟨hp0, (lt_add_one p.1).le⟩, trivial⟩
  have hmem_nhdsW : Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∈
      𝓝[Set.Ici 0 ×ˢ Set.univ] p :=
    mem_nhdsWithin.mpr ⟨Set.Iio T ×ˢ Set.univ, IsOpen.prod isOpen_Iio isOpen_univ,
      ⟨lt_add_one p.1, trivial⟩, fun _ ⟨hq, hq_mem⟩ ↦ ⟨⟨hq_mem.1, hq.1.le⟩, trivial⟩⟩
  have hcont_at : ContinuousWithinAt (Function.uncurry hex.1.choose) (Set.Ici 0 ×ˢ Set.univ) p :=
    (hu_cont p hpIcc).mono_of_mem_nhdsWithin hmem_nhdsW
  exact hcont_at.congr_of_eventuallyEq hev
    (integralSol_eq_any_on_Icc hK hε hu₀_per hu₀_c1 hu_per hu_cont hu_fp hpIcc.1 p.2)

/-- Joint continuity of the spatial Fréchet derivative $(t, x) \mapsto D_x u^{I, \varepsilon}(t, x)$
on $[0, T] \times \mathbb{R}^d$ (`prop.existence`). -/
theorem continuousOn_fderiv_integralSol_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderiv ℝ (integralSol d K ε u₀ p.1) p.2)
      (Set.Icc 0 T ×ˢ Set.univ) := by
  rcases picard_fixedPoint_state_on_Icc hK hε hu₀_per hu₀_c1 hT with
    ⟨_, _, _, _, st, hu_per, hu_c1, hu_cont, hu_fp⟩
  have hcont_clamp : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        fderiv ℝ (st.toFun (picardClampIcc hT p.1)) p.2)
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (st.continuous_fderiv.comp
      ((continuous_picardClampIcc hT).comp continuous_fst |>.prodMk continuous_snd)).continuousOn
  refine hcont_clamp.congr fun p hp ↦ ?_
  have hslice : integralSol d K ε u₀ p.1 = st.toFun (picardClampIcc hT p.1) :=
    funext fun y ↦ integralSol_eq_any_on_Icc hK hε hu₀_per hu₀_c1 hu_per hu_cont hu_fp hp.1 y
  rw [hslice]

/-- Fixed-point integral equation:
$u^{I, \varepsilon}(t, x) = u_0(x) + \int_0^t \mathcal{N}_\varepsilon(u^{I, \varepsilon}(s))(x)\,ds$
for all $t \ge 0$. -/
theorem integralSol_eq_fixedPoint (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    integralSol d K ε u₀ t x = nonlocalPicardMap d K ε u₀ (integralSol d K ε u₀) t x := by
  have hex := existsUnique_nonlocalPicard_on_Icc hK hε hu₀_per hu₀_c1 ht
  rcases hex.1.choose_spec with ⟨hu_per, _, hu_cont, hu_fp⟩
  have ht_mem : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  rw [integralSol_eq_any_on_Icc hK hε hu₀_per hu₀_c1 hu_per hu_cont hu_fp ht_mem x,
    hu_fp t ht_mem x, nonlocalPicardMap_apply, nonlocalPicardMap_apply]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  congr 1
  exact funext fun y ↦
    (integralSol_eq_any_on_Icc hK hε hu₀_per hu₀_c1 hu_per hu_cont hu_fp hs y).symm

/-- Continuity of $s \mapsto \mathcal{N}_\varepsilon(u^{I, \varepsilon}(s))(x)$ on $[0, T]$
(`prop.existence`). -/
theorem continuousOn_nonlocalSinOp_integralSol_Icc (hK : IsInteractionKernel K) {ε : ℝ}
    (hε : 0 < ε) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    (T : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun s ↦ nonlocalSinOp d K ε (integralSol d K ε u₀ s) x) (Set.Icc 0 T) := by
  have hu_cont := continuous_uncurry_integralSol hK hε hu₀_per hu₀_c1
  have hu_cont_Icc : ContinuousOn (Function.uncurry (integralSol d K ε u₀))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    hu_cont.mono (Set.prod_mono_left Set.Icc_subset_Ici_self)
  let uI : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun s y ↦ integralSol d K ε u₀ s.1 y
  have huI_cont : Continuous (Function.uncurry uI) :=
    hu_cont_Icc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, trivial⟩
  have hslice_full : Continuous (fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
      nonlocalSinOp d K ε (uI p.1) p.2) :=
    continuous_nonlocalSinOp_slice hK hε huI_cont
  have hslice_cont : Continuous
      ((fun p : Set.Icc (0 : ℝ) T × EuclideanSpace ℝ (Fin d) ↦
        nonlocalSinOp d K ε (uI p.1) p.2) ∘ fun s : Set.Icc (0 : ℝ) T ↦ (s, x)) :=
    @Continuous.comp _ _ _ _ _ _ _ _ hslice_full (continuous_id.prodMk continuous_const)
  exact continuousOn_iff_continuous_domRestrict.mpr hslice_cont

/-- Right/within-domain time derivative of `integralSol` on $[0, \infty)$. -/
theorem hasDerivWithinAt_integralSol (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {t : ℝ} (ht : 0 ≤ t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivWithinAt (fun s ↦ integralSol d K ε u₀ s x)
      (nonlocalSinOp d K ε (integralSol d K ε u₀ t) x) (Set.Ici 0) t := by
  have hcont_Ici : ContinuousOn (fun s ↦ nonlocalSinOp d K ε (integralSol d K ε u₀ s) x)
      (Set.Ici 0) := by
    intro r hr
    let Tr : ℝ := r + 1
    have hcont_r := continuousOn_nonlocalSinOp_integralSol_Icc hK hε hu₀_per hu₀_c1 Tr x r
      ⟨hr, (lt_add_one r).le⟩
    have hmem_nhdsW : Set.Icc (0 : ℝ) Tr ∈ 𝓝[Set.Ici 0] r :=
      mem_nhdsWithin.mpr ⟨Set.Iio Tr, isOpen_Iio, lt_add_one r,
        fun _ ⟨hs, hs_mem⟩ ↦ ⟨hs_mem, hs.le⟩⟩
    exact hcont_r.mono_of_mem_nhdsWithin hmem_nhdsW
  let gExt : ℝ → ℝ := fun s ↦ nonlocalSinOp d K ε (integralSol d K ε u₀ (max 0 s)) x
  have hgExt : Continuous gExt :=
    hcont_Ici.comp_continuous (continuous_const.max continuous_id) fun _ ↦ le_max_left 0 _
  have hftc : HasDerivWithinAt (fun u ↦ u₀ x + ∫ s in (0 : ℝ)..u, gExt s)
      (gExt t) (Set.Ici 0) t :=
    ((intervalIntegral.integral_hasDerivAt_right
      (hgExt.intervalIntegrable 0 t)
      (hgExt.stronglyMeasurableAtFilter _ _)
      hgExt.continuousAt).const_add (u₀ x)).hasDerivWithinAt
  have hgt : gExt t = nonlocalSinOp d K ε (integralSol d K ε u₀ t) x := by
    dsimp only [gExt]
    rw [max_eq_right ht]
  rw [hgt] at hftc
  refine hftc.congr_of_eventuallyEq ?_ ?_
  · rw [Filter.EventuallyEq, eventually_nhdsWithin_iff]
    refine Eventually.of_forall fun s (hs : 0 ≤ s) ↦ ?_
    rw [integralSol_eq_fixedPoint hK hε hu₀_per hu₀_c1 hs x, nonlocalPicardMap_apply]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hs] at hr
    dsimp only [gExt]
    rw [max_eq_right hr.1]
  · rw [integralSol_eq_fixedPoint hK hε hu₀_per hu₀_c1 ht x, nonlocalPicardMap_apply]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le ht] at hr
    dsimp only [gExt]
    rw [max_eq_right hr.1]

/-- Classical two-sided time derivative of `integralSol` for all $t > 0$. -/
theorem hasDerivAt_integralSol (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s ↦ integralSol d K ε u₀ s x)
      (nonlocalSinOp d K ε (integralSol d K ε u₀ t) x) t :=
  (hasDerivWithinAt_integralSol hK hε hu₀_per hu₀_c1 ht.le x).hasDerivAt
    (Filter.mem_of_superset (Ioi_mem_nhds ht) Set.Ioi_subset_Ici_self)

/-- Uniqueness on $[0, T]$: any jointly continuous pseudo-periodic solution of the Picard
fixed-point equation agrees with `integralSol` on
$[0, T] \times \mathbb{R}^d$ (`prop.existence`). -/
theorem eq_integralSol_on_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}
    (hu₀_per : IsPseudoPeriodicWith u₀ k) (hu₀_c1 : ContDiff ℝ 1 u₀)
    {T : ℝ} (_hT : 0 ≤ T) {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_per : ∀ _t ∈ Set.Icc 0 T, IsPseudoPeriodicWith (u _t) k)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_fp : ∀ _t ∈ Set.Icc 0 T, ∀ x, u _t x = nonlocalPicardMap d K ε u₀ u _t x) :
    ∀ _t ∈ Set.Icc 0 T, ∀ x, u _t x = integralSol d K ε u₀ _t x :=
  fun _t ht x ↦ (integralSol_eq_any_on_Icc hK hε hu₀_per hu₀_c1 hu_per hu_cont hu_fp ht x).symm

end PicardExistence

/-! ### Comparison principle (`lem:max`) -/

section ComparisonPrinciple

variable {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Nonlocal periodic parabolic comparison principle:
if $v - w$ is $2\pi$-periodic on $[0, T] \times \mathbb{R}^d$, $w(0, x) \le v(0, x)$, and
$\partial_t w - \mathcal{L}_\Psi w \le \partial_t v - \mathcal{L}_\Psi v$ on $(0, T] \times
\mathbb{R}^d$ with $\Psi > 0$, then $w(t, x) \le v(t, x)$ on $[0, T] \times \mathbb{R}^d$.
We perturb by $\eta t$ ($\eta > 0$) before minimizing on $[0, T] \times \Lambda_d$ so the strict
time-derivative sign holds even when $v - w$ is locally flat on $B_\varepsilon(x_0)$. -/
theorem nonlocal_comparison_principle_on_Icc (hK : IsInteractionKernel K) {ε : ℝ} (hε : 0 < ε)
    {T : ℝ} (hT : 0 ≤ T)
    (Ψ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hΨ_pos : ∀ t ∈ Set.Icc 0 T, ∀ x y, 0 < Ψ t x y)
    (hΨ_int : ∀ t ∈ Set.Icc 0 T, ∀ x (f : EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous f → IsPeriodicTorus f →
      MeasureTheory.Integrable (fun y ↦ Ψ t x y * (f y - f x) * K (ε⁻¹ • (y - x)))
        MeasureTheory.volume)
    {v w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (v t))
    (hw_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (w t))
    (h0 : ∀ x, w 0 x ≤ v 0 x)
    (vt wt : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hv_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ v s x) (vt t x) (Set.Icc 0 T) t)
    (hw_deriv : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      HasDerivWithinAt (fun s ↦ w s x) (wt t x) (Set.Icc 0 T) t)
    (hpde : ∀ t ∈ Set.Ioc 0 T, ∀ x,
      wt t x - nonlocalLinearOp d K ε (Ψ t) (w t) x ≤
      vt t x - nonlocalLinearOp d K ε (Ψ t) (v t) x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, w t x ≤ v t x := by
  have hvw_per : ∀ t ∈ Set.Icc 0 T, IsPeriodicTorus (fun x ↦ v t x - w t x) :=
    fun t ht ↦ (hv_per t ht).sub_isPeriodicTorus (hw_per t ht)
  intro t ht x
  suffices hη : ∀ η > 0, w t x ≤ v t x + η * t by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact (h0 x).trans (by linarith)
    · have h := hη (δ / t) (div_pos hδ ht_pos)
      rwa [div_mul_cancel₀ _ ht_pos.ne'] at h
  intro η hη
  let φ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦ v p.1 p.2 - w p.1 p.2 + η * p.1
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T ×ˢ torusBox d) :=
    ((hv_cont.sub hw_cont).mono (Set.prod_mono_right (Set.subset_univ _))).add
      (continuous_const.mul continuous_fst).continuousOn
  have hcomp : IsCompact (Set.Icc (0 : ℝ) T ×ˢ torusBox d) :=
    isCompact_Icc.prod (isCompact_torusBox d)
  have hne : (Set.Icc (0 : ℝ) T ×ˢ torusBox d).Nonempty :=
    ⟨(0, 0), ⟨le_rfl, hT⟩, fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩
  rcases hcomp.exists_isMinOn hne hφ_cont with ⟨⟨t₀, x₀⟩, ⟨ht₀_Icc, hx₀_box⟩, hmin⟩
  have ht₀_zero : t₀ = 0 := by
    by_contra ht₀_ne
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 (Ne.symm ht₀_ne)
    have ht₀_Ioc : t₀ ∈ Set.Ioc 0 T := ⟨ht₀_pos, ht₀_Icc.2⟩
    have hdiff_nonneg : ∀ y : EuclideanSpace ℝ (Fin d),
        0 ≤ (v t₀ y - w t₀ y) - (v t₀ x₀ - w t₀ x₀) := by
      intro y
      have hper_eq : v t₀ y - w t₀ y = v t₀ (torusMod y) - w t₀ (torusMod y) :=
        ((hvw_per t₀ ht₀_Icc).apply_torusMod y).symm
      have hmin_y : φ (t₀, x₀) ≤ φ (t₀, torusMod y) :=
        hmin ⟨ht₀_Icc, torusMod_mem_torusBox y⟩
      dsimp only [φ] at hmin_y
      linarith
    have hlin_nonneg :
        0 ≤ nonlocalLinearOp d K ε (Ψ t₀) (fun y ↦ v t₀ y - w t₀ y) x₀ := by
      rw [nonlocalLinearOp_apply]
      refine mul_nonneg (inv_nonneg.mpr (mul_nonneg (unitBallVolume_pos d).le
        (pow_nonneg hε.le _))) ?_
      refine MeasureTheory.integral_nonneg fun y ↦ ?_
      exact mul_nonneg (mul_nonneg (hΨ_pos t₀ ht₀_Icc x₀ y).le (hdiff_nonneg y)) (hK.nonneg _)
    have hv_cont_t₀ : Continuous (v t₀) :=
      hv_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht₀_Icc, trivial⟩
    have hw_cont_t₀ : Continuous (w t₀) :=
      hw_cont.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦ ⟨ht₀_Icc, trivial⟩
    have hv_int := hΨ_int t₀ ht₀_Icc x₀ (v t₀) hv_cont_t₀ (hv_per t₀ ht₀_Icc)
    have hw_int := hΨ_int t₀ ht₀_Icc x₀ (w t₀) hw_cont_t₀ (hw_per t₀ ht₀_Icc)
    have hlin_sub : nonlocalLinearOp d K ε (Ψ t₀) (fun y ↦ v t₀ y - w t₀ y) x₀ =
        nonlocalLinearOp d K ε (Ψ t₀) (v t₀) x₀ -
        nonlocalLinearOp d K ε (Ψ t₀) (w t₀) x₀ := by
      rw [nonlocalLinearOp_apply, nonlocalLinearOp_apply, nonlocalLinearOp_apply, ← mul_sub]
      congr 1
      rw [← MeasureTheory.integral_sub hv_int hw_int]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      ring
    have hφ_deriv : HasDerivWithinAt (fun s ↦ φ (s, x₀))
        (vt t₀ x₀ - wt t₀ x₀ + η) (Set.Icc 0 T) t₀ := by
      have hd := ((hv_deriv t₀ ht₀_Ioc x₀).sub (hw_deriv t₀ ht₀_Ioc x₀)).add
        ((hasDerivWithinAt_id t₀ (Set.Icc 0 T)).const_mul η)
      convert hd using 1
      · ext s; rfl
      · ring
    have hslope_tendsto : Tendsto (slope (fun s ↦ φ (s, x₀)) t₀)
        (𝓝[Set.Ico 0 t₀] t₀) (𝓝 (vt t₀ x₀ - wt t₀ x₀ + η)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hφ_deriv).mono_left
        (nhdsWithin_mono t₀ fun s (hs : s ∈ Set.Ico 0 t₀) ↦
          ⟨⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩, hs.2.ne⟩)
    have : (𝓝[Set.Ico 0 t₀] t₀).NeBot := by
      rw [nhdsWithin_neBot]
      intro U hU
      rcases Metric.mem_nhds_iff.mp hU with ⟨δ, hδ, hball⟩
      let s : ℝ := max 0 (t₀ - δ / 2)
      refine ⟨s, hball ?_, le_max_left 0 _, max_lt ht₀_pos (by linarith)⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor
      · have : t₀ - δ / 2 ≤ s := le_max_right _ _
        linarith
      · have : s < t₀ := max_lt ht₀_pos (by linarith)
        linarith
    have hderiv_nonpos : vt t₀ x₀ - wt t₀ x₀ + η ≤ 0 := by
      refine le_of_tendsto hslope_tendsto ?_
      rw [eventually_nhdsWithin_iff]
      refine Eventually.of_forall fun s (hs : s ∈ Set.Ico 0 t₀) ↦ ?_
      rw [slope_def_field]
      have hmin_s : φ (t₀, x₀) ≤ φ (s, x₀) :=
        hmin ⟨⟨hs.1, hs.2.le.trans ht₀_Icc.2⟩, hx₀_box⟩
      exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hmin_s) (sub_nonpos.mpr hs.2.le)
    have hlin_diff_nonneg :
        0 ≤ nonlocalLinearOp d K ε (Ψ t₀) (v t₀) x₀ -
          nonlocalLinearOp d K ε (Ψ t₀) (w t₀) x₀ :=
      hlin_sub ▸ hlin_nonneg
    have hpde_t₀ := hpde t₀ ht₀_Ioc x₀
    linarith
  subst ht₀_zero
  have hmin_tx : φ (0, x₀) ≤ φ (t, torusMod x) :=
    hmin ⟨ht, torusMod_mem_torusBox x⟩
  have hper_tx : v t x - w t x = v t (torusMod x) - w t (torusMod x) :=
    ((hvw_per t ht).apply_torusMod x).symm
  have h0_x₀ : 0 ≤ v 0 x₀ - w 0 x₀ := sub_nonneg.mpr (h0 x₀)
  dsimp only [φ] at hmin_tx
  linarith

end ComparisonPrinciple

end Papers.arxiv_2402_15311
