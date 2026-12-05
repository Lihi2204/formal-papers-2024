module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import PaperLib.Dynamics.Torus.KroneckerApprox
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_13429.PeriodicDefs

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parametric Dyson Regularity and Shift-Invariant Torus Integration

This module provides the analytical calculus prerequisites for the quasiperiodic torus theory in
Section 3.1 and Appendix A of Ahsan, Dankowicz, and Kuehn (`arXiv:2404.13429v1`) under standard
Lean axioms:

- `contDiff_dysonSeries_uncurry`, `contDiff_dysonSeriesLeft_uncurry`: joint `C¹` regularity of
  parametric Dyson series `TauCeti.dysonSeries` and `TauCeti.dysonSeriesLeft` on
  `(Fin m → ℝ) × ℝ`.
- `IsZPeriodic`, `torusBox`, `torusIntegral`: coordinatewise `ℤ^m`-periodicity and shift-invariant
  Bochner integration over `(0, 1]^m`.
- `eq_zero_of_torusIntegral_eq_zero`, `eq_zero_of_forall_torusIntegral_inner_eq_zero`: strict
  positivity and non-degeneracy of the `L²` torus pairing on continuous `ℤ^m`-periodic sections.
- `eq_apply_zero_of_nat_smul_eq_of_isNonResonantModZ`: Kronecker-density constancy of continuous
  `ℤ^m`-periodic functions invariant along non-resonant torus orbits.

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.1 (lines 676–706, 731–742, 790–794, 1006–1015) and Appendix A
  (lines 1190–1216) of `AhsanDankowiczKuehn.tex`.

## Formalization notes

None.
-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

/-! ### Part 1: Parametric Dyson Regularity -/

section DysonRegularity

variable {n m : ℕ}

private noncomputable def transposeCLE' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv

private theorem coe_transposeCLE' (A : Matrix (Fin n) (Fin n) ℝ) :
    transposeCLE' n A = Aᵀ := by rfl

private theorem smul_integral_zero_one_comp_mul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (g : ℝ → E) (t : ℝ) :
    t • (∫ u in (0 : ℝ)..1, g (t * u)) = ∫ s in (0 : ℝ)..t, g s := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [intervalIntegral.integral_comp_mul_left g ht, mul_zero, mul_one, smul_smul,
      mul_inv_cancel₀ ht, one_smul]

private theorem opNorm_smul_le {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B] (b : B) (L : E →L[ℝ] B) :
    ‖b • L‖ ≤ ‖b‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg b) (norm_nonneg L)) fun v ↦ ?_
  calc
    ‖(b • L) v‖ = ‖b * L v‖ := rfl
    _ ≤ ‖b‖ * ‖L v‖ := norm_mul_le _ _
    _ ≤ ‖b‖ * (‖L‖ * ‖v‖) := mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg b)
    _ = ‖b‖ * ‖L‖ * ‖v‖ := by ring

private theorem opNorm_opSMul_le {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedRing B] [NormedAlgebra ℝ B] (L : E →L[ℝ] B) (b : B) :
    ‖MulOpposite.op b • L‖ ≤ ‖L‖ * ‖b‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg L) (norm_nonneg b)) fun v ↦ ?_
  calc
    ‖(MulOpposite.op b • L) v‖ = ‖L v * b‖ := rfl
    _ ≤ ‖L v‖ * ‖b‖ := norm_mul_le _ _
    _ ≤ (‖L‖ * ‖v‖) * ‖b‖ := mul_le_mul_of_nonneg_right (L.le_opNorm v) (norm_nonneg b)
    _ = ‖L‖ * ‖b‖ * ‖v‖ := by ring

/-- Joint `C¹` regularity of `TauCeti.dysonSeries` in `(φ, t) : (Fin m → ℝ) × ℝ`. -/
theorem contDiff_dysonSeries_uncurry {B : Type*}
    [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {p : (Fin m → ℝ) → ℝ → B} (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    ContDiff ℝ 1 (fun z : (Fin m → ℝ) × ℝ ↦ TauCeti.dysonSeries (p z.1) z.2) := by
  let E := (Fin m → ℝ) × ℝ
  let P : E → B := Function.uncurry p
  let D : ℕ → E → B := fun k z ↦ TauCeti.dysonTerm (p z.1) k z.2
  let σ : ℝ → (E →L[ℝ] E) := fun u ↦
    (ContinuousLinearMap.fst ℝ (Fin m → ℝ) ℝ).prod (u • ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ)
  have hσ_apply : ∀ u (z : E), σ u z = (z.1, u * z.2) := fun _ _ ↦ rfl
  have hσ_norm : ∀ u ∈ Icc (0 : ℝ) 1, ‖σ u‖ ≤ 1 := fun u hu ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, hσ_apply, Prod.norm_def, Prod.norm_def, norm_mul, Real.norm_eq_abs,
      abs_of_nonneg hu.1]
    exact max_le (le_max_left _ _)
      ((mul_le_of_le_one_left (norm_nonneg v.2) hu.2).trans (le_max_right _ _))
  have hD_zero : D 0 = fun _ ↦ (1 : B) := funext fun z ↦ TauCeti.dysonTerm_zero (p z.1) z.2
  have hD_succ : ∀ k (z : E),
      D (k + 1) z = z.2 • ∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z) := fun k z ↦ by
    have h1 := TauCeti.dysonTerm_succ (p z.1) k z.2
    have h2 := smul_integral_zero_one_comp_mul (fun s ↦ D k (z.1, s) * p z.1 s) z.2
    simpa only [D, P, Function.uncurry, hσ_apply, mul_comm z.2] using h1.trans h2.symm
  have hD_smooth : ∀ k, ContDiff ℝ 1 (D k) := fun k ↦ by
    induction k with
    | zero => rw [hD_zero]; exact contDiff_const
    | succ k ih =>
      have hInt : ContDiff ℝ 1 (fun q : E × ℝ ↦ D k (σ q.2 q.1) * P (σ q.2 q.1)) := by
        have hmap : ContDiff ℝ 1 (fun q : E × ℝ ↦ (q.1.1, q.2 * q.1.2)) :=
          contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
        exact (ih.comp hmap).mul (hp.comp hmap)
      rw [funext (hD_succ k)]
      exact contDiff_snd.smul hInt.parametric_intervalIntegral
  have htsum_eq : ∀ z : E, (∑' k, D k z) = TauCeti.dysonSeries (p z.1) z.2 := fun z ↦ by
    have hpz : Continuous (p z.1) := hp.continuous.comp (continuous_const.prodMk continuous_id)
    exact (TauCeti.hasSum_dysonSeries hpz z.2).tsum_eq
  have hlocal : ∀ z₀ : E, ∃ U : Set E, IsOpen U ∧ z₀ ∈ U ∧
      (∀ z ∈ U, HasFDerivAt (fun w ↦ ∑' k, D k w) (∑' k, fderiv ℝ (D k) z) z) ∧
      ContinuousOn (fun z ↦ ∑' k, fderiv ℝ (D k) z) U := fun z₀ ↦ by
    let R : ℝ := |z₀.2| + 1
    have hR : 0 < R := by positivity
    let U : Set E := Metric.ball z₀.1 1 ×ˢ Metric.ball (0 : ℝ) R
    let Kset : Set E := Metric.closedBall z₀.1 1 ×ˢ Metric.closedBall (0 : ℝ) R
    have hU_open : IsOpen U := Metric.isOpen_ball.prod Metric.isOpen_ball
    have hU_pre : IsPreconnected U :=
      ((convex_ball z₀.1 1).prod (convex_ball (0 : ℝ) R)).isPreconnected
    have hz₀U : z₀ ∈ U := ⟨Metric.mem_ball_self zero_lt_one, by simp [R]⟩
    have hUK : U ⊆ Kset := prod_mono Metric.ball_subset_closedBall Metric.ball_subset_closedBall
    have hK_comp : IsCompact Kset :=
      (isCompact_closedBall z₀.1 1).prod (isCompact_closedBall (0 : ℝ) R)
    obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn hp.continuous.continuousOn
    obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn
      (hp.continuous_fderiv one_ne_zero).continuousOn
    let M : ℝ := max 1 (max M₁ M₂)
    let C₀ : ℝ := max ‖(1 : B)‖ 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hC₀_one : 1 ≤ C₀ := le_max_right _ _
    have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one hC₀_one
    have hP_le : ∀ z ∈ U, ‖P z‖ ≤ M := fun z hz ↦
      (hM₁ z (hUK hz)).trans ((le_max_left M₁ M₂).trans (le_max_right 1 _))
    have hdP_le : ∀ z ∈ U, ‖fderiv ℝ P z‖ ≤ M := fun z hz ↦
      (hM₂ z (hUK hz)).trans ((le_max_right M₁ M₂).trans (le_max_right 1 _))
    have hσ_mem : ∀ z ∈ U, ∀ u ∈ Icc (0 : ℝ) 1, σ u z ∈ U := fun z hz u hu ↦ by
      refine ⟨hz.1, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, hσ_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg hu.1]
      have hz2 : |z.2| < R := by simpa [Metric.mem_ball, dist_zero_right] using hz.2
      exact (mul_le_of_le_one_left (abs_nonneg z.2) hu.2).trans_lt hz2
    have hD_le : ∀ k, ∀ z ∈ U, ‖D k z‖ ≤ C₀ * (M * |z.2|) ^ k / k.factorial := by
      intro k
      induction k with
      | zero => intro z _; rw [hD_zero]; simp [C₀]
      | succ k ih =>
        intro z hz
        rw [hD_succ k z, norm_smul, Real.norm_eq_abs]
        have hint : ‖∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z)‖ ≤
            ∫ u in (0 : ℝ)..1, (C₀ * M * (M * |z.2|) ^ k / k.factorial) * u ^ k := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
            (Filter.Eventually.of_forall fun u hu ↦ ?_)
            (((continuous_pow k).const_mul _).intervalIntegrable _ _)
          have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
          calc
            ‖D k (σ u z) * P (σ u z)‖ ≤ ‖D k (σ u z)‖ * ‖P (σ u z)‖ := norm_mul_le _ _
            _ ≤ (C₀ * (M * |u * z.2|) ^ k / k.factorial) * M :=
                mul_le_mul (ih _ (hσ_mem z hz u hu')) (hP_le _ (hσ_mem z hz u hu'))
                  (norm_nonneg _) (by positivity)
            _ = (C₀ * M * (M * |z.2|) ^ k / k.factorial) * u ^ k := by
                rw [abs_mul, abs_of_nonneg hu'.1]; ring
        have hpow : ∫ u in (0 : ℝ)..1, u ^ k = (k + 1 : ℝ)⁻¹ := by
          rw [integral_pow]; simp
        rw [intervalIntegral.integral_const_mul, hpow] at hint
        calc
          |z.2| * ‖∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z)‖
              ≤ |z.2| * ((C₀ * M * (M * |z.2|) ^ k / k.factorial) * (k + 1 : ℝ)⁻¹) :=
                mul_le_mul_of_nonneg_left hint (abs_nonneg _)
          _ = C₀ * (M * |z.2|) ^ (k + 1) / (k + 1).factorial := by
                have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
                have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
                rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
                field_simp [hk1, hkf]
    let K : ℝ := (1 + R) * C₀ * M
    have hK_pos : 0 < K := by positivity
    have hdD_step : ∀ k, ∀ z ∈ U,
        ‖fderiv ℝ (D (k + 1)) z‖ ≤
          K * (M * |z.2|) ^ k / k.factorial +
            |z.2| * M * ∫ u in (0 : ℝ)..1, ‖fderiv ℝ (D k) (σ u z)‖ := by
      intro k z hz
      have hF_smooth : ContDiff ℝ 1
          (Function.uncurry fun (w : E) (u : ℝ) ↦ D k (σ u w) * P (σ u w)) := by
        have hmap : ContDiff ℝ 1 (fun q : E × ℝ ↦ (q.1.1, q.2 * q.1.2)) :=
          contDiff_fst.fst.prodMk (contDiff_snd.mul contDiff_fst.snd)
        exact ((hD_smooth k).comp hmap).mul (hp.comp hmap)
      have hIdiff : HasFDerivAt (fun w : E ↦ ∫ u in (0 : ℝ)..1, D k (σ u w) * P (σ u w))
          (∫ u in (0 : ℝ)..1, fderiv ℝ (fun w ↦ D k (σ u w) * P (σ u w)) z) z :=
        intervalIntegral.hasFDerivAt_integral_of_contDiffOn Filter.univ_mem hF_smooth.contDiffOn
      have hDdiff : HasFDerivAt (D (k + 1))
          (z.2 • (∫ u in (0 : ℝ)..1, fderiv ℝ (fun w ↦ D k (σ u w) * P (σ u w)) z) +
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).smulRight
              (∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z))) z := by
        rw [funext (hD_succ k)]
        exact (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).hasFDerivAt.smul hIdiff
      rw [hDdiff.fderiv]
      have hz2 : |z.2| ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
      have hInt1 : ‖∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z)‖ ≤
          C₀ * M * (M * |z.2|) ^ k / k.factorial := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const
          (C := C₀ * M * (M * |z.2|) ^ k / k.factorial) fun u hu ↦ ?_).trans (by simp)
        rw [uIoc_of_le zero_le_one] at hu
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        have hpow_le : (M * |u * z.2|) ^ k ≤ (M * |z.2|) ^ k := by
          rw [abs_mul, abs_of_nonneg hu'.1]
          exact pow_le_pow_left₀ (mul_nonneg hM_pos.le (mul_nonneg hu'.1 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hu'.2) hM_pos.le) k
        calc
          ‖D k (σ u z) * P (σ u z)‖ ≤ ‖D k (σ u z)‖ * ‖P (σ u z)‖ := norm_mul_le _ _
          _ ≤ (C₀ * (M * |u * z.2|) ^ k / k.factorial) * M :=
              mul_le_mul (hD_le k _ (hσ_mem z hz u hu')) (hP_le _ (hσ_mem z hz u hu'))
                (norm_nonneg _) (by positivity)
          _ ≤ (C₀ * (M * |z.2|) ^ k / k.factorial) * M := by gcongr
          _ = C₀ * M * (M * |z.2|) ^ k / k.factorial := by ring
      have hsnd : ‖(ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).smulRight
          (∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z))‖ ≤
          C₀ * M * (M * |z.2|) ^ k / k.factorial := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        calc
          ‖v.2 • ∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z)‖
              = |v.2| * ‖∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z)‖ := by
                rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖v‖ * (C₀ * M * (M * |z.2|) ^ k / k.factorial) :=
              mul_le_mul (le_max_right _ _) hInt1 (norm_nonneg _) (norm_nonneg v)
          _ = (C₀ * M * (M * |z.2|) ^ k / k.factorial) * ‖v‖ := mul_comm _ _
      have hdDk_cont : Continuous (fun u : ℝ ↦ ‖fderiv ℝ (D k) (σ u z)‖) := by
        have hmap : Continuous (fun u : ℝ ↦ σ u z) :=
          continuous_const.prodMk (continuous_id.mul continuous_const)
        exact (((hD_smooth k).continuous_fderiv one_ne_zero).comp hmap).norm
      have hInt2 : ‖∫ u in (0 : ℝ)..1, fderiv ℝ (fun w ↦ D k (σ u w) * P (σ u w)) z‖ ≤
          ∫ u in (0 : ℝ)..1,
            (C₀ * M * (M * |z.2|) ^ k / k.factorial + M * ‖fderiv ℝ (D k) (σ u z)‖) := by
        refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun u hu ↦ ?_)
          ((continuous_const.add (hdDk_cont.const_mul M)).intervalIntegrable _ _)
        have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
        have hd1 : DifferentiableAt ℝ (fun w ↦ D k (σ u w)) z :=
          ((hD_smooth k).differentiable one_ne_zero _).comp z (σ u).differentiableAt
        have hd2 : DifferentiableAt ℝ (fun w ↦ P (σ u w)) z :=
          (hp.differentiable one_ne_zero _).comp z (σ u).differentiableAt
        rw [fderiv_fun_mul' hd1 hd2]
        have hcomp1 : fderiv ℝ (fun w ↦ D k (σ u w)) z = (fderiv ℝ (D k) (σ u z)).comp (σ u) :=
          (((hD_smooth k).differentiable one_ne_zero _).hasFDerivAt.comp z (σ u).hasFDerivAt).fderiv
        have hcomp2 : fderiv ℝ (fun w ↦ P (σ u w)) z = (fderiv ℝ P (σ u z)).comp (σ u) :=
          ((hp.differentiable one_ne_zero _).hasFDerivAt.comp z (σ u).hasFDerivAt).fderiv
        have hpow_le : (M * |u * z.2|) ^ k ≤ (M * |z.2|) ^ k := by
          rw [abs_mul, abs_of_nonneg hu'.1]
          exact pow_le_pow_left₀ (mul_nonneg hM_pos.le (mul_nonneg hu'.1 (abs_nonneg _)))
            (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hu'.2) hM_pos.le) k
        have hterm1 : ‖D k (σ u z) • fderiv ℝ (fun w ↦ P (σ u w)) z‖ ≤
            C₀ * M * (M * |z.2|) ^ k / k.factorial := by
          rw [hcomp2]
          calc
            ‖D k (σ u z) • (fderiv ℝ P (σ u z)).comp (σ u)‖
                ≤ ‖D k (σ u z)‖ * ‖(fderiv ℝ P (σ u z)).comp (σ u)‖ := opNorm_smul_le _ _
            _ ≤ (C₀ * (M * |u * z.2|) ^ k / k.factorial) * M := by
                refine mul_le_mul (hD_le k _ (hσ_mem z hz u hu')) ?_ (norm_nonneg _) (by positivity)
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  ((mul_le_of_le_one_right (norm_nonneg _) (hσ_norm u hu')).trans
                    (hdP_le _ (hσ_mem z hz u hu')))
            _ ≤ (C₀ * (M * |z.2|) ^ k / k.factorial) * M := by gcongr
            _ = C₀ * M * (M * |z.2|) ^ k / k.factorial := by ring
        have hterm2 : ‖MulOpposite.op (P (σ u z)) • fderiv ℝ (fun w ↦ D k (σ u w)) z‖ ≤
            M * ‖fderiv ℝ (D k) (σ u z)‖ := by
          rw [hcomp1]
          calc
            ‖MulOpposite.op (P (σ u z)) • (fderiv ℝ (D k) (σ u z)).comp (σ u)‖
                ≤ ‖(fderiv ℝ (D k) (σ u z)).comp (σ u)‖ * ‖P (σ u z)‖ := opNorm_opSMul_le _ _
            _ ≤ ‖fderiv ℝ (D k) (σ u z)‖ * M := by
                refine mul_le_mul ?_ (hP_le _ (hσ_mem z hz u hu')) (norm_nonneg _) (norm_nonneg _)
                exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                  (mul_le_of_le_one_right (norm_nonneg _) (hσ_norm u hu'))
            _ = M * ‖fderiv ℝ (D k) (σ u z)‖ := mul_comm _ _
        exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hdDk_cont.const_mul M).intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_zero, one_smul,
        intervalIntegral.integral_const_mul] at hInt2
      calc
        ‖z.2 • (∫ u in (0 : ℝ)..1, fderiv ℝ (fun w ↦ D k (σ u w) * P (σ u w)) z) +
            (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ).smulRight
              (∫ u in (0 : ℝ)..1, D k (σ u z) * P (σ u z))‖
            ≤ |z.2| * ‖∫ u in (0 : ℝ)..1, fderiv ℝ (fun w ↦ D k (σ u w) * P (σ u w)) z‖ +
                C₀ * M * (M * |z.2|) ^ k / k.factorial := by
              refine (norm_add_le _ _).trans (add_le_add ?_ hsnd)
              rw [norm_smul, Real.norm_eq_abs]
        _ ≤ |z.2| * (C₀ * M * (M * |z.2|) ^ k / k.factorial +
              M * ∫ u in (0 : ℝ)..1, ‖fderiv ℝ (D k) (σ u z)‖) +
                C₀ * M * (M * |z.2|) ^ k / k.factorial := by gcongr
        _ = (1 + |z.2|) * C₀ * M * (M * |z.2|) ^ k / k.factorial +
              |z.2| * M * ∫ u in (0 : ℝ)..1, ‖fderiv ℝ (D k) (σ u z)‖ := by ring
        _ ≤ K * (M * |z.2|) ^ k / k.factorial +
              |z.2| * M * ∫ u in (0 : ℝ)..1, ‖fderiv ℝ (D k) (σ u z)‖ := by
              have hKR : (1 + |z.2|) * C₀ * M ≤ K := by dsimp [K]; gcongr
              gcongr
    have hdD_le : ∀ k, ∀ z ∈ U,
        ‖fderiv ℝ (D (k + 1)) z‖ ≤ (k + 1 : ℝ) * K * (M * |z.2|) ^ k / k.factorial := by
      intro k
      induction k with
      | zero =>
        intro z hz
        have hstep := hdD_step 0 z hz
        simp [hD_zero] at hstep
        simpa using hstep
      | succ k ih =>
        intro z hz
        have hstep := hdD_step (k + 1) z hz
        have hdDk_cont : Continuous (fun u : ℝ ↦ ‖fderiv ℝ (D (k + 1)) (σ u z)‖) := by
          have hmap : Continuous (fun u : ℝ ↦ σ u z) :=
            continuous_const.prodMk (continuous_id.mul continuous_const)
          exact (((hD_smooth (k + 1)).continuous_fderiv one_ne_zero).comp hmap).norm
        have hint : ∫ u in (0 : ℝ)..1, ‖fderiv ℝ (D (k + 1)) (σ u z)‖ ≤
            ∫ u in (0 : ℝ)..1, ((k + 1 : ℝ) * K * (M * |z.2|) ^ k / k.factorial) * u ^ k := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hdDk_cont.intervalIntegrable _ _)
            (((continuous_pow k).const_mul _).intervalIntegrable _ _) fun u hu ↦ ?_
          calc
            ‖fderiv ℝ (D (k + 1)) (σ u z)‖
                ≤ (k + 1 : ℝ) * K * (M * |u * z.2|) ^ k / k.factorial := ih _ (hσ_mem z hz u hu)
            _ = ((k + 1 : ℝ) * K * (M * |z.2|) ^ k / k.factorial) * u ^ k := by
                rw [abs_mul, abs_of_nonneg hu.1]; ring
        have hpow : ∫ u in (0 : ℝ)..1, u ^ k = (k + 1 : ℝ)⁻¹ := by
          rw [integral_pow]; simp
        rw [intervalIntegral.integral_const_mul, hpow] at hint
        calc
          ‖fderiv ℝ (D (k + 2)) z‖
              ≤ K * (M * |z.2|) ^ (k + 1) / (k + 1).factorial +
                  |z.2| * M * (((k + 1 : ℝ) * K * (M * |z.2|) ^ k / k.factorial) *
                    (k + 1 : ℝ)⁻¹) :=
                hstep.trans (by gcongr)
          _ = (((k + 1 : ℕ) : ℝ) + 1) * K * (M * |z.2|) ^ (k + 1) / (k + 1).factorial := by
                have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
                have hk0f : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
                rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
                field_simp [hk1, hk0f]
                ring
    let uBound : ℕ → ℝ := fun idx ↦
      match idx with
      | 0 => 0
      | k + 1 => K * (2 * (M * R)) ^ k / k.factorial
    have h_two_pow : ∀ k : ℕ, (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := fun k ↦ by
      induction k with
      | zero => norm_num
      | succ k ih =>
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        linarith
    have hu_le : ∀ idx, ∀ z ∈ U, ‖fderiv ℝ (D idx) z‖ ≤ uBound idx := by
      intro idx z hz
      cases idx with
      | zero => simp [hD_zero, uBound]
      | succ k =>
        have hz2 : |z.2| ≤ R := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz.2)
        refine (hdD_le k z hz).trans ?_
        dsimp [uBound]
        have hpow : (M * |z.2|) ^ k ≤ (M * R) ^ k :=
          pow_le_pow_left₀ (mul_nonneg hM_pos.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hz2 hM_pos.le) k
        calc
          (k + 1 : ℝ) * K * (M * |z.2|) ^ k / k.factorial
              ≤ (2 : ℝ) ^ k * K * (M * R) ^ k / k.factorial := by
                gcongr
                exact h_two_pow k
          _ = K * (2 * (M * R)) ^ k / k.factorial := by rw [mul_pow]; ring
    have hu_sum : Summable uBound := by
      rw [← summable_nat_add_iff 1]
      exact ((Real.summable_pow_div_factorial (2 * (M * R))).mul_left K).congr
        fun n ↦ (mul_div_assoc _ _ _).symm
    have hf0 : Summable (fun k ↦ D k z₀) := by
      have hpz₀ : Continuous (p z₀.1) := hp.continuous.comp (continuous_const.prodMk continuous_id)
      exact (TauCeti.hasSum_dysonSeries hpz₀ z₀.2).summable
    refine ⟨U, hU_open, hz₀U, fun z hz ↦ ?_, ?_⟩
    · exact hasFDerivAt_tsum_of_isPreconnected hu_sum hU_open hU_pre
        (fun k w _ ↦ ((hD_smooth k).differentiable one_ne_zero w).hasFDerivAt)
        hu_le hz₀U hf0 hz
    · exact continuousOn_tsum
        (fun k ↦ ((hD_smooth k).continuous_fderiv one_ne_zero).continuousOn) hu_sum hu_le
  rw [← funext htsum_eq]
  refine contDiff_one_iff_fderiv.mpr ⟨fun z ↦ ?_, continuous_iff_continuousAt.mpr fun z₀ ↦ ?_⟩
  · obtain ⟨U, _, hzU, hd, _⟩ := hlocal z
    exact (hd z hzU).differentiableAt
  · obtain ⟨U, hU_open, hz₀U, hd, hcont⟩ := hlocal z₀
    refine (hcont.continuousAt (hU_open.mem_nhds hz₀U)).congr ?_
    filter_upwards [hU_open.mem_nhds hz₀U] with z hz
    exact (hd z hz).fderiv.symm

/-- Joint `C¹` regularity of `TauCeti.dysonSeriesLeft` for square matrix families in
`(φ, t) : (Fin m → ℝ) × ℝ`. -/
theorem contDiff_dysonSeriesLeft_uncurry
    {p : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hp : ContDiff ℝ 1 (Function.uncurry p)) :
    ContDiff ℝ 1 (fun z : (Fin m → ℝ) × ℝ ↦ TauCeti.dysonSeriesLeft (p z.1) z.2) := by
  let q : (Fin m → ℝ) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun φ t ↦ transposeCLE' n (p φ t)
  have hq : ContDiff ℝ 1 (Function.uncurry q) :=
    (transposeCLE' n).contDiff.comp hp
  have hrep : ∀ z : (Fin m → ℝ) × ℝ,
      TauCeti.dysonSeriesLeft (p z.1) z.2 =
        transposeCLE' n (TauCeti.dysonSeries (q z.1) z.2) := fun ⟨φ, t⟩ ↦ by
    have hp_cont : Continuous (p φ) := hp.continuous.comp (continuous_const.prodMk continuous_id)
    have hq_cont : Continuous (q φ) := (transposeCLE' n).continuous.comp hp_cont
    have hderiv : ∀ s, HasDerivAt (fun u ↦ (TauCeti.dysonSeries (q φ) u)ᵀ)
        (p φ s * (TauCeti.dysonSeries (q φ) s)ᵀ) s := fun s ↦ by
      have hd := hasDerivAt_transpose_mat (TauCeti.hasDerivAt_dysonSeries hq_cont s)
      exact hd.congr_deriv (by rw [Matrix.transpose_mul]; rfl)
    have heq := TauCeti.eq_dysonSeriesLeft_mul hp_cont hderiv t
    rw [TauCeti.dysonSeries_zero, Matrix.transpose_one, mul_one] at heq
    exact heq.symm.trans (coe_transposeCLE' _).symm
  rw [funext hrep]
  exact (transposeCLE' n).contDiff.comp (contDiff_dysonSeries_uncurry hq)

end DysonRegularity

/-! ### Part 2: Torus Periodicity, Integration, and Kronecker-Density Constancy -/

/-- Coordinatewise `ℤ^m`-periodicity of a function on `Fin m → ℝ`. -/
@[expose] def IsZPeriodic {m : ℕ} {α : Type*} (g : (Fin m → ℝ) → α) : Prop :=
  ∀ (k : Fin m → ℤ) (φ : Fin m → ℝ), g (φ + fun i ↦ (k i : ℝ)) = g φ

/-- Fundamental half-open unit cube `(0, 1]^m` in `Fin m → ℝ`. -/
def torusBox (m : ℕ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1

/-- Bochner integral over the unit torus fundamental domain `(0, 1]^m`. -/
noncomputable def torusIntegral {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin m → ℝ) → E) : E :=
  ∫ φ in torusBox m, g φ

section TorusIntegral

variable {m : ℕ}

/-- Explicit definition of `IsZPeriodic`. -/
theorem isZPeriodic_def {α : Type*} {g : (Fin m → ℝ) → α} :
    IsZPeriodic g ↔ ∀ (k : Fin m → ℤ) (φ : Fin m → ℝ), g (φ + fun i ↦ (k i : ℝ)) = g φ := by rfl

/-- Explicit definition of `torusBox`. -/
theorem torusBox_def (m : ℕ) :
    torusBox m = Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1 := by rfl

/-- Explicit definition of `torusIntegral`. -/
theorem torusIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin m → ℝ) → E) :
    torusIntegral g = ∫ φ in torusBox m, g φ := by rfl

/-- Subtracting an integer vector preserves a `ℤ^m`-periodic function. -/
theorem IsZPeriodic.sub_int {α : Type*} {g : (Fin m → ℝ) → α} (hg : IsZPeriodic g)
    (k : Fin m → ℤ) (φ : Fin m → ℝ) :
    g (φ - fun i ↦ (k i : ℝ)) = g φ := by
  have h := hg (-k) φ
  convert h using 2
  ext i
  simp [sub_eq_add_neg]

/-- Measurability of `torusBox m`. -/
theorem measurableSet_torusBox (m : ℕ) : MeasurableSet (torusBox m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

/-- Total Lebesgue volume of `torusBox m` equals `1`. -/
@[simp] theorem volume_torusBox (m : ℕ) : volume (torusBox m) = 1 := by
  rw [torusBox_def, volume_pi_pi]
  simp [Real.volume_Ioc]

/-- Real Lebesgue volume of `torusBox m` equals `1`. -/
@[simp] theorem volume_real_torusBox (m : ℕ) : volume.real (torusBox m) = 1 := by
  simp [Measure.real]

/-- Every continuous function on `Fin m → ℝ` is integrable on `torusBox m`. -/
theorem integrableOn_torusBox {E : Type*} [NormedAddCommGroup E]
    {g : (Fin m → ℝ) → E} (hg : Continuous g) : IntegrableOn g (torusBox m) := by
  rw [torusBox_def]
  have hsub : (Set.pi Set.univ fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1) ⊆
      Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 :=
    fun φ hφ i hi ↦ Ioc_subset_Icc_self (hφ i hi)
  exact (hg.continuousOn.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
    hsub

/-- Linearity of `torusIntegral` over addition of continuous integrands. -/
theorem torusIntegral_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : (Fin m → ℝ) → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    torusIntegral (fun φ ↦ g₁ φ + g₂ φ) = torusIntegral g₁ + torusIntegral g₂ := by
  rw [torusIntegral_def, torusIntegral_def, torusIntegral_def]
  exact integral_add (integrableOn_torusBox hg₁) (integrableOn_torusBox hg₂)

/-- Linearity of `torusIntegral` over subtraction of continuous integrands. -/
theorem torusIntegral_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g₁ g₂ : (Fin m → ℝ) → E} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂) :
    torusIntegral (fun φ ↦ g₁ φ - g₂ φ) = torusIntegral g₁ - torusIntegral g₂ := by
  rw [torusIntegral_def, torusIntegral_def, torusIntegral_def]
  exact integral_sub (integrableOn_torusBox hg₁) (integrableOn_torusBox hg₂)

/-- Scalar-multiplication linearity of `torusIntegral`. -/
theorem torusIntegral_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : ℝ) (g : (Fin m → ℝ) → E) :
    torusIntegral (fun φ ↦ c • g φ) = c • torusIntegral g := by
  rw [torusIntegral_def, torusIntegral_def]
  exact integral_smul c g

/-- Integral of a constant over `(0, 1]^m` equals the constant. -/
@[simp] theorem torusIntegral_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (m : ℕ) (c : E) : torusIntegral (fun _ : Fin m → ℝ ↦ c) = c := by
  rw [torusIntegral_def, setIntegral_const, volume_real_torusBox, one_smul]

/-- For `m = 0`, `torusIntegral g` reduces to evaluation `g 0` at the unique point. -/
@[simp] theorem torusIntegral_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : (Fin 0 → ℝ) → E) : torusIntegral g = g 0 := by
  have heq : g = fun _ ↦ g 0 := funext fun φ ↦ congrArg g (Subsingleton.elim φ 0)
  rw [heq, torusIntegral_const]

/-- Fubini splitting of `torusIntegral` along the head coordinate `Fin.cons`. -/
theorem torusIntegral_succ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : (Fin (m + 1) → ℝ) → E} (hg : Continuous g) :
    torusIntegral g = ∫ s in (0 : ℝ)..1, torusIntegral (fun θ ↦ g (Fin.cons s θ)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0).symm
  have he_apply : ∀ p : ℝ × (Fin m → ℝ), e p = Fin.cons p.1 p.2 := fun p ↦ by
    ext j; refine Fin.cases ?_ ?_ j <;> simp [e]
  have hpre : e ⁻¹' torusBox (m + 1) = Set.Ioc (0 : ℝ) 1 ×ˢ torusBox m := by
    ext ⟨s, θ⟩
    simp only [mem_preimage, he_apply, torusBox_def, mem_univ_pi, Fin.forall_fin_succ,
      Fin.cons_zero, Fin.cons_succ, mem_prod]
  have hInt : IntegrableOn (g ∘ e) (Set.Ioc (0 : ℝ) 1 ×ˢ torusBox m) (volume.prod volume) := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mpr (integrableOn_torusBox hg)
  rw [torusIntegral_def, ← hmp.setIntegral_preimage_emb e.measurableEmbedding g (torusBox (m + 1)),
    hpre, MeasureTheory.setIntegral_prod (fun p ↦ g (e p)) hInt,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [torusIntegral_def]
  refine setIntegral_congr_fun (measurableSet_torusBox m) fun θ _ ↦ ?_
  simp [he_apply]

/-- Translation invariance of `torusIntegral` for continuous `ℤ^m`-periodic functions. -/
theorem torusIntegral_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : (Fin m → ℝ) → E} (hg_cont : Continuous g) (hg_per : IsZPeriodic g)
    (ψ : Fin m → ℝ) :
    torusIntegral (fun φ ↦ g (φ + ψ)) = torusIntegral g := by
  induction m with
  | zero =>
    simp only [torusIntegral_zero, zero_add, Subsingleton.elim ψ 0]
  | succ m ih =>
    have hshift_cont : Continuous (fun φ ↦ g (φ + ψ)) :=
      hg_cont.comp (continuous_id.add continuous_const)
    rw [torusIntegral_succ hshift_cont, torusIntegral_succ hg_cont]
    let H : ℝ → E := fun u ↦ torusIntegral (fun θ ↦ g (Fin.cons u θ))
    have hslice_cont : ∀ u : ℝ, Continuous (fun θ : Fin m → ℝ ↦ g (Fin.cons u θ)) := fun u ↦ by
      have hcons : Continuous (fun θ : Fin m → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) u θ) :=
        continuous_pi fun j ↦
          Fin.cases
            (motive := fun j ↦ Continuous fun θ : Fin m → ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) u θ j)
            continuous_const (fun i ↦ continuous_apply i) j
      exact hg_cont.comp hcons
    have hslice_per : ∀ u : ℝ, IsZPeriodic (fun θ : Fin m → ℝ ↦ g (Fin.cons u θ)) :=
      fun u k θ ↦ by
        have hcons : Fin.cons u (θ + fun i ↦ (k i : ℝ)) =
            Fin.cons u θ + fun j ↦ ((Fin.cons (α := fun _ ↦ ℤ) 0 k j : ℤ) : ℝ) := by
          ext j; refine Fin.cases ?_ ?_ j <;> simp
        dsimp
        rw [hcons, hg_per]
    have hH_per : Function.Periodic H 1 := fun u ↦ by
      dsimp [H]
      have h2 : ∀ θ : Fin m → ℝ, g (Fin.cons (u + 1) θ) = g (Fin.cons u θ) := fun θ ↦ by
        have h1 : g (Fin.cons (u + 1) θ) =
            g (Fin.cons u θ + fun j ↦ ((Fin.cons (α := fun _ ↦ ℤ) 1 (fun _ ↦ 0) j : ℤ) : ℝ)) :=
          congrArg g (by
            ext j
            refine Fin.cases ?_ ?_ j
            · simp [Pi.add_apply]
            · intro i; simp [Pi.add_apply])
        exact h1.trans (hg_per (Fin.cons (α := fun _ ↦ ℤ) 1 (fun _ ↦ 0)) (Fin.cons u θ))
      simp_rw [h2]
    have hinner : ∀ s : ℝ,
        torusIntegral (fun θ ↦ g (Fin.cons s θ + ψ)) = H (s + ψ 0) := fun s ↦ by
      have hcons : ∀ θ : Fin m → ℝ,
          Fin.cons s θ + ψ = Fin.cons (s + ψ 0) (θ + Fin.tail ψ) := fun θ ↦ by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.tail]
      simp_rw [hcons]
      exact ih (hslice_cont (s + ψ 0)) (hslice_per (s + ψ 0)) (Fin.tail ψ)
    simp_rw [hinner]
    rw [intervalIntegral.integral_comp_add_right H (ψ 0), zero_add,
      add_comm (1 : ℝ) (ψ 0), hH_per.intervalIntegral_add_eq (ψ 0) 0, zero_add]

/-- Subtraction invariance of `torusIntegral` for continuous `ℤ^m`-periodic functions. -/
theorem torusIntegral_sub_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {g : (Fin m → ℝ) → E} (hg_cont : Continuous g) (hg_per : IsZPeriodic g)
    (ψ : Fin m → ℝ) :
    torusIntegral (fun φ ↦ g (φ - ψ)) = torusIntegral g := by
  simpa [sub_eq_add_neg] using torusIntegral_add_right hg_cont hg_per (-ψ)

/-- A continuous nonnegative `ℤ^m`-periodic function with vanishing `torusIntegral` vanishes
identically on `Fin m → ℝ`. -/
theorem eq_zero_of_torusIntegral_eq_zero {g : (Fin m → ℝ) → ℝ} (hg_cont : Continuous g)
    (hg_per : IsZPeriodic g) (hg_nonneg : ∀ φ, 0 ≤ g φ) (hint : torusIntegral g = 0) :
    ∀ φ, g φ = 0 := by
  intro φ₀
  let c : Fin m → ℝ := fun _ ↦ (1 / 2 : ℝ)
  let g' : (Fin m → ℝ) → ℝ := fun φ ↦ g (φ + (φ₀ - c))
  have hg'_cont : Continuous g' := hg_cont.comp (continuous_id.add continuous_const)
  have hg'_nonneg : ∀ φ, 0 ≤ g' φ := fun φ ↦ hg_nonneg _
  have hg'_int : ∫ φ in torusBox m, g' φ = 0 := by
    rw [← torusIntegral_def, torusIntegral_add_right hg_cont hg_per (φ₀ - c), hint]
  have hae : g' =ᵐ[volume.restrict (torusBox m)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall hg'_nonneg) (integrableOn_torusBox hg'_cont)).mp hg'_int
  by_contra hne
  have hgc_eq : g' c = g φ₀ := congrArg g (by simp [c])
  have hpos : 0 < g' c := lt_of_le_of_ne (hg'_nonneg c) (Ne.symm (hgc_eq ▸ hne))
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg'_cont.continuousAt (g' c / 2)
    (half_pos hpos)
  let r : ℝ := min δ (1 / 4)
  have hr_pos : 0 < r := lt_min hδ_pos (by norm_num)
  have hball_sub : Metric.ball c r ⊆ torusBox m := fun φ hφ i _ ↦ by
    have hi : |φ i - (1 / 2 : ℝ)| < 1 / 4 := by
      have h1 : ‖φ - c‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hφ
      exact (norm_le_pi_norm (φ - c) i).trans_lt (h1.trans_le (min_le_right _ _))
    rw [abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hball_pos : ∀ φ ∈ Metric.ball c r, g' φ ≠ 0 := fun φ hφ h0 ↦ by
    have hd : dist φ c < δ := (Metric.mem_ball.mp hφ).trans_le (min_le_left _ _)
    have hlt := hδ hd
    rw [Real.dist_eq, h0, zero_sub, abs_neg, abs_of_pos hpos] at hlt
    linarith
  have hnull : volume (Metric.ball c r) = 0 := by
    have hzero : volume.restrict (torusBox m) {φ | g' φ ≠ 0} = 0 := ae_iff.mp hae
    rw [Measure.restrict_apply' (measurableSet_torusBox m)] at hzero
    refine measure_mono_null (fun φ hφ ↦ Set.mem_inter ?_ ?_) hzero
    · exact hball_pos φ hφ
    · exact hball_sub hφ
  rw [volume_pi_ball c hr_pos] at hnull
  have hpos_vol : ∏ _i : Fin m, volume (Metric.ball ((1 / 2 : ℝ)) r) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
    rw [Real.volume_ball]
    exact ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  exact hpos_vol hnull

/-- If a continuous `ℤ^m`-periodic vector field `w` pairs to `0` under `torusIntegral` against
every continuous `ℤ^m`-periodic test field `δ`, then `w = 0` everywhere. -/
theorem eq_zero_of_forall_torusIntegral_inner_eq_zero {n : ℕ}
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} (hw_cont : Continuous w) (hw_per : IsZPeriodic w)
    (hpair : ∀ δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n),
      Continuous δ → IsZPeriodic δ → torusIntegral (fun φ ↦ ⟪w φ, δ φ⟫) = 0) :
    ∀ φ, w φ = 0 := by
  have h0 := eq_zero_of_torusIntegral_eq_zero
    (continuous_inner.comp (hw_cont.prodMk hw_cont))
    (fun k φ ↦ by dsimp; rw [hw_per k φ])
    (fun φ ↦ real_inner_self_nonneg)
    (hpair w hw_cont hw_per)
  exact fun φ ↦ inner_self_eq_zero.mp (h0 φ)

/-- Kronecker-density constancy: if `g : (Fin m → ℝ) → E` is continuous and `ℤ^m`-periodic,
`ρ` is non-resonant modulo `ℤ^m`, and `g ((k : ℝ) • ρ) = g 0` for all `k : ℕ`, then `g` is
constant on `Fin m → ℝ`. -/
theorem eq_apply_zero_of_nat_smul_eq_of_isNonResonantModZ {E : Type*} [NormedAddCommGroup E]
    {g : (Fin m → ℝ) → E} {ρ : Fin m → ℝ} (hg_cont : Continuous g) (hg_per : IsZPeriodic g)
    (hρ : UnitAddTorus.IsNonResonantModZ ρ) (horb : ∀ k : ℕ, g ((k : ℝ) • ρ) = g 0)
    (φ : Fin m → ℝ) : g φ = g 0 := by
  refine eq_of_forall_dist_le fun ε hε ↦ le_of_lt ?_
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := φ)) ε hε
  obtain ⟨q, p, hqp⟩ := UnitAddTorus.exists_nat_abs_mul_sub_sub_lt_of_isNonResonantModZ hρ φ hδ_pos
  let ψ : Fin m → ℝ := (q : ℝ) • ρ - fun j ↦ (p j : ℝ)
  have hdist : dist ψ φ < δ := by
    rw [dist_eq_norm, pi_norm_lt_iff hδ_pos]
    intro j
    simpa [ψ, Real.norm_eq_abs, sub_sub] using hqp j
  have hψ : g ψ = g 0 := by
    dsimp [ψ]
    rw [hg_per.sub_int p ((q : ℝ) • ρ), horb q]
  simpa [hψ, dist_comm] using hδ hdist

end TorusIntegral

end Papers.arxiv_2404_13429
