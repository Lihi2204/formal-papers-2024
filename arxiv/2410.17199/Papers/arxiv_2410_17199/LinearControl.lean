module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v1),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2410_17199.Defs
public import TauCeti.Analysis.Normed.Operator.Exponential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Integral
import TauCeti.Analysis.ODE.Linear

/-!
# Linear Hopfield Dynamics, Spectral Non-Resonance, and Constant-Input Controllability

This file formalizes the linear-activation results of Tamekue, Chen, and Ching
(`arXiv:2410.17199v1`, Sections 2–3.1): the variation-of-constants formula for linear Hopfield
networks, smoothness of linear trajectories, the integral identity for `(exp (T • A) - 1) B u`,
spectral non-resonance equivalences, Moore–Penrose least-norm constant controls, the dissipativity
sufficient condition `‖W‖ < λ_min(D)`, and the `2 × 2` skew-oscillator counterexample comparing
constant and Gramian time-varying controls.

## Main declarations

* `Papers.arxiv_2410_17199.linearStateSol`: variation-of-constants trajectory for
  `x' = A x + B u`.
* `Papers.arxiv_2410_17199.linearNetwork_stateSol`,
  `Papers.arxiv_2410_17199.contDiff_linearNetwork_stateSol`: linear solution formula and `C^ω`
  (hence `C^∞`) smoothness (`cor:solution in the linear case`).
* `Papers.arxiv_2410_17199.exp_clm_intervalIntegral_eq_trick`,
  `Papers.arxiv_2410_17199.linearNetwork_a_priori_analysis`: integral identity (`eq:trick`) and
  a priori endpoint equation (`eq:a prior analysis`).
* `Papers.arxiv_2410_17199.spectralNonResonance_iff_isUnit_exp_sub_one_and`,
  `Papers.arxiv_2410_17199.spectralNonResonance_iff_isUnit_one_sub_exp_neg_and`:
  characterization of `SpectralNonResonance` via invertibility of `A` and `exp (T • A) - 1`.
* `Papers.arxiv_2410_17199.norm_pinv_le_of_inputOp_eq`,
  `Papers.arxiv_2410_17199.norm_pinv_eq_iff_of_inputOp_eq`: Moore–Penrose minimum-norm
  optimality.
* `Papers.arxiv_2410_17199.linearNetwork_stateSol_eq_iff`,
  `Papers.arxiv_2410_17199.linearNetwork_mem_cReachableSet_iff`,
  `Papers.arxiv_2410_17199.linearNetwork_leastNorm_control_solves_and_unique`: constant-control
  characterization (`pro:controllability in the linear case`) and solvability criterion
  (`cor:necessary and sufficient cond for solvability linear`).
* `Papers.arxiv_2410_17199.HopfieldNetwork.spectralNonResonance_of_norm_lt`: dissipativity
  spectral non-resonance criterion (`rmk:linear case`).
* `Papers.arxiv_2410_17199.aPrioriNetwork`,
  `Papers.arxiv_2410_17199.aPrioriNetwork_not_reachable_from_zero`,
  `Papers.arxiv_2410_17199.aPrioriGramianControl`,
  `Papers.arxiv_2410_17199.intervalIntegral_norm_sq_aPrioriGramianControl_target`: `2 × 2`
  oscillator counterexample (`rmk:a priori analysis`).

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v1`):
  * `\label{cor:solution in the linear case}`: `linearStateSol`, `linearNetwork_stateSol`,
    `contDiff_linearNetwork_stateSol`.
  * `\label{eq:trick}`, `\label{eq:a prior analysis}`: `exp_clm_intervalIntegral_eq_trick`,
    `linearNetwork_a_priori_analysis`.
  * `\label{rmk:a priori analysis}`: `aPrioriOscillatorMatrix`, `aPrioriNetwork`,
    `aPrioriNetwork_not_reachable_from_zero`, `aPrioriGramianControl`, `aPrioriGramianTraj`,
    `intervalIntegral_norm_sq_aPrioriGramianControl_target`.
  * `\label{pro:controllability in the linear case}`: `linearNetwork_stateSol_eq_iff`.
  * `\label{cor:necessary and sufficient cond for solvability linear}`:
    `linearNetwork_mem_cReachableSet_iff`, `linearNetwork_leastNorm_control_solves_and_unique`.
  * `\label{rmk:linear case}`: `HopfieldNetwork.dissipativityGap_mul_norm_le_systemMatrix`,
    `HopfieldNetwork.isUnit_systemMatrix_of_norm_lt`,
    `HopfieldNetwork.norm_exp_systemMatrix_lt_one`,
    `HopfieldNetwork.spectralNonResonance_of_norm_lt`.

## Formalization Notes

None for the results formalized in this file.
-/

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Pointwise

public section

namespace Papers.arxiv_2410_17199

section LinearSolutions

/-- Variation-of-constants trajectory `t ↦ exp (t A) x₀ + ∫₀ᵗ exp ((t - s) A) B u ds`
for the linear time-invariant ODE `x'(t) = A x(t) + B u`, `x(0) = x₀`. -/
noncomputable def linearStateSol {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) x₀ +
    ∫ s in (0 : ℝ)..t,
      (NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (inputOp B u)

theorem linearStateSol_def {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    linearStateSol A B x₀ u t =
      (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) x₀ +
        ∫ s in (0 : ℝ)..t,
          (NormedSpace.exp ((t - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (inputOp B u) := by
  rfl

theorem linearStateSol_eq_matrixExp {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    linearStateSol A B x₀ u t =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) x₀ +
        ∫ s in (0 : ℝ)..t,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • A)) (inputOp B u) := by
  simp only [linearStateSol_def, Matrix.toEuclideanCLM_exp_smul]

@[simp]
theorem linearStateSol_zero_time {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    linearStateSol A B x₀ u 0 = x₀ := by
  simp [linearStateSol_def]

@[simp]
theorem linearStateSol_zero_control {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    linearStateSol A B x₀ 0 t =
      (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) x₀ := by
  simp [linearStateSol_def]

/-- Change of variables `r = t - s` in the Duhamel integral of `linearStateSol`. -/
theorem linearStateSol_eq_add_forward_integral {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    linearStateSol A B x₀ u t =
      (NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) x₀ +
        ∫ r in (0 : ℝ)..t,
          (NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (inputOp B u) := by
  rw [linearStateSol_def]
  congr 1
  simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
    (fun r ↦ (NormedSpace.exp (r • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) (inputOp B u)) t

/-- Integral identity (`eq:trick`): `A ∫₀ᵀ exp ((T - s) A) v ds = (exp (T A) - 1) v`. -/
theorem exp_clm_intervalIntegral_eq_trick {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (∫ s in (0 : ℝ)..T,
          (NormedSpace.exp ((T - s) • Matrix.toEuclideanCLM (𝕜 := ℝ) A)) v) =
      (NormedSpace.exp (T • Matrix.toEuclideanCLM (𝕜 := ℝ) A) - 1) v := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have hsub :
      ∫ s in (0 : ℝ)..T, (NormedSpace.exp ((T - s) • L)) v =
        ∫ r in (0 : ℝ)..T, (NormedSpace.exp (r • L)) v := by
    simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := T)
      (fun r ↦ (NormedSpace.exp (r • L)) v) T
  have hint :
      IntervalIntegrable (fun r : ℝ ↦ (NormedSpace.exp (r • L)) v) volume 0 T :=
    ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const).intervalIntegrable 0 T
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A = L from rfl, hsub,
    ← ContinuousLinearMap.intervalIntegral_comp_comm L hint]
  have hcongr :
      (∫ r in (0 : ℝ)..T, L ((NormedSpace.exp (r • L)) v)) =
        ∫ r in (0 : ℝ)..T, (NormedSpace.exp (r • L)) (L v) := by
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    have hcomm : Commute L (NormedSpace.exp (r • L)) :=
      ((Commute.refl L).smul_right r).exp_right
    have hmul := congrArg
      (fun f : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦ f v) hcomm.eq
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using hmul
  rw [hcongr, ← ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral L T v]
  dsimp only [L]
  simp

/-- Matrix-exponential form of `exp_clm_intervalIntegral_eq_trick`. -/
theorem matrix_exp_intervalIntegral_eq_trick {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (T : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (∫ s in (0 : ℝ)..T,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((T - s) • A)) v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A) - 1) v := by
  simpa [Matrix.toEuclideanCLM_exp_smul, map_sub, map_one] using
    exp_clm_intervalIntegral_eq_trick A T v

theorem hasDerivAt_linearStateSol {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) :
    HasDerivAt (fun s ↦ linearStateSol A B x₀ u s)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A (linearStateSol A B x₀ u t) + inputOp B u) t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let v := inputOp B u
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have heq : (fun s ↦ linearStateSol A B x₀ u s) =
      fun s ↦ (NormedSpace.exp (s • L)) x₀ + ∫ r in (0 : ℝ)..s, (NormedSpace.exp (r • L)) v :=
    funext (linearStateSol_eq_add_forward_integral A B x₀ u)
  rw [heq]
  have hd1 : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp (s • L)) x₀)
      (L ((NormedSpace.exp (t • L)) x₀)) t := by
    simpa [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      (hasDerivAt_exp_smul_const' L t).clm_apply (hasDerivAt_const t x₀)
  have hcont : Continuous fun r : ℝ ↦ (NormedSpace.exp (r • L)) v :=
    (NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  have hd2 : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, (NormedSpace.exp (r • L)) v)
      ((NormedSpace.exp (t • L)) v) t :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  refine (hd1.add hd2).congr_deriv ?_
  have htrick := exp_clm_intervalIntegral_eq_trick A t v
  have hsub :
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • L)) v =
        ∫ r in (0 : ℝ)..t, (NormedSpace.exp (r • L)) v := by
    simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := t)
      (fun r ↦ (NormedSpace.exp (r • L)) v) t
  rw [hsub] at htrick
  have htrick' : (NormedSpace.exp (t • L)) v =
      L (∫ r in (0 : ℝ)..t, (NormedSpace.exp (r • L)) v) + v := by
    have hsum := congrArg (· + v) htrick.symm
    simpa [L, sub_apply, sub_add_cancel] using hsum
  rw [htrick', linearStateSol_eq_add_forward_integral]
  dsimp only [L, v]
  simp only [map_add]
  abel

/-- Solution representation in the linear case (`cor:solution in the linear case`):
for a linear Hopfield network, `stateSol` equals `linearStateSol` for all `t : ℝ`. -/
theorem linearNetwork_stateSol {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)
    (u : EuclideanSpace ℝ (Fin k)) (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    (linearNetwork decay hdecay W B hkd).stateSol u t x₀ =
      linearStateSol (linearNetwork decay hdecay W B hkd).systemMatrix B x₀ u t := by
  have hode : ∀ s : ℝ,
      HasDerivAt
        (fun r ↦ linearStateSol (linearNetwork decay hdecay W B hkd).systemMatrix B x₀ u r)
        ((linearNetwork decay hdecay W B hkd).controlledDrift u
          (linearStateSol (linearNetwork decay hdecay W B hkd).systemMatrix B x₀ u s)) s := by
    intro s
    have hd := hasDerivAt_linearStateSol
      (linearNetwork decay hdecay W B hkd).systemMatrix B x₀ u s
    simpa [HopfieldNetwork.controlledDrift_def, linearNetwork_drift, linearNetwork_B] using hd
  have huniq := TauCeti.eq_flowOfLipschitz
    ((linearNetwork decay hdecay W B hkd).lipschitzWith_controlledDrift_base u) hode t
  rw [HopfieldNetwork.stateSol_def]
  simpa [linearStateSol_zero_time] using huniq.symm

private lemma analyticOnNhd_oneSubExpNegDivSelf {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] : AnalyticOnNhd ℝ (oneSubExpNegDivSelf ℝ : A → A) Set.univ := by
  let c : ℕ → ℝ := fun n ↦ ((n + 1).factorial : ℝ)⁻¹
  let p := FormalMultilinearSeries.ofScalars A c
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1)))
  have htend : Tendsto (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) = fun n : ℕ ↦ ((n + 2 : ℝ))⁻¹ := by
      ext n
      have h1 : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
      simp only [c, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h1), abs_of_pos (inv_pos.mpr h2)]
      rw [Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hne : ((n + 1).factorial : ℝ) ≠ 0 := h1.ne'
      field_simp [hne]
      push_cast
      ring
    rw [heq]
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
    simpa [Nat.cast_add] using (Filter.tendsto_add_atTop_iff_nat 2).mpr hinv
  have hrad : p.radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto
      A c (Eventually.of_forall hc_ne) htend
  have hfps : HasFPowerSeriesOnBall p.sum p 0 ⊤ := by
    simpa [hrad] using p.hasFPowerSeriesOnBall (hrad ▸ WithTop.top_pos)
  have hsum_eq : (oneSubExpNegDivSelf ℝ : A → A) = fun a ↦ p.sum (-a) := by
    ext a
    rw [oneSubExpNegDivSelf_eq_tsum]
    have hs : p.sum (-a) = FormalMultilinearSeries.ofScalarsSum c (-a) := rfl
    rw [hs, FormalMultilinearSeries.ofScalars_sum_eq]
  rw [hsum_eq]
  intro a _
  have hpa : AnalyticAt ℝ p.sum (-a) := hfps.analyticAt_of_mem (by simp)
  exact hpa.comp analyticAt_id.neg

private lemma intervalIntegral_exp_smul_eq_smul_oneSubExpNegDivSelf {A : Type*} [NormedRing A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (a : A) (t : ℝ) :
    ∫ r in (0 : ℝ)..t, NormedSpace.exp (r • a) = t • oneSubExpNegDivSelf ℝ (-(t • a)) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hint := oneSubExpNegDivSelf_eq_integral_exp (-(t • a))
    rw [neg_neg] at hint
    have hcomp :
        ∫ s in (0 : ℝ)..1, NormedSpace.exp ((t * s) • a) =
          t⁻¹ • ∫ r in (t * 0)..(t * 1), NormedSpace.exp (r • a) :=
      intervalIntegral.integral_comp_mul_left (fun r ↦ NormedSpace.exp (r • a)) ht
    simp only [mul_zero, mul_one] at hcomp
    have hcongr :
        (∫ s in (0 : ℝ)..1, NormedSpace.exp (s • (t • a))) =
          ∫ s in (0 : ℝ)..1, NormedSpace.exp ((t * s) • a) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [smul_smul, mul_comm]
    rw [hint, hcongr, hcomp, smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- Real-analytic (`ContDiff ℝ ⊤`, hence `C^∞`) regularity of `linearStateSol`. -/
theorem contDiff_linearStateSol {d k : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin k) ℝ) (x₀ : EuclideanSpace ℝ (Fin d))
    (u : EuclideanSpace ℝ (Fin k)) :
    ContDiff ℝ ⊤ (fun t ↦ linearStateSol A B x₀ u t) := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let v := inputOp B u
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have heq : (fun t ↦ linearStateSol A B x₀ u t) =
      fun t ↦ (NormedSpace.exp (t • L)) x₀ + (t • oneSubExpNegDivSelf ℝ (-(t • L))) v := by
    funext t
    rw [linearStateSol_eq_add_forward_integral]
    congr 1
    have hint : IntervalIntegrable (fun r : ℝ ↦ NormedSpace.exp (r • L)) volume 0 t :=
      (NormedSpace.exp_continuous.comp
        (continuous_id.smul continuous_const)).intervalIntegrable 0 t
    have happ := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v) hint
    change (∫ r in (0 : ℝ)..t,
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v) (NormedSpace.exp (r • L))) =
      (t • oneSubExpNegDivSelf ℝ (-(t • L))) v
    rw [happ, intervalIntegral_exp_smul_eq_smul_oneSubExpNegDivSelf]
    rfl
  rw [heq]
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ (NormedSpace.exp (t • L)) x₀) :=
    ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ⊤)).comp
      (contDiff_id.smul contDiff_const)).clm_apply contDiff_const
  have hana : AnalyticOnNhd ℝ (fun t : ℝ ↦ -(t • L)) Set.univ := fun t _ ↦
    (analyticAt_id.smul analyticAt_const).neg
  have hcomp : AnalyticOnNhd ℝ (fun t : ℝ ↦ oneSubExpNegDivSelf ℝ (-(t • L))) Set.univ :=
    fun t _ ↦ AnalyticAt.comp (g := oneSubExpNegDivSelf ℝ) (f := fun s : ℝ ↦ -(s • L))
      (analyticOnNhd_oneSubExpNegDivSelf (-(t • L)) (mem_univ _)) (hana t (mem_univ _))
  have hsmul : ContDiff ℝ ⊤ (fun t : ℝ ↦ t • oneSubExpNegDivSelf ℝ (-(t • L))) :=
    contDiffOn_univ.mp (AnalyticOnNhd.contDiffOn_of_completeSpace fun t _ ↦
      analyticAt_id.smul (hcomp t (mem_univ _)))
  exact h1.add (hsmul.clm_apply contDiff_const)

/-- Smoothness of constant-input trajectories in the linear case
(`cor:solution in the linear case`). -/
theorem contDiff_linearNetwork_stateSol {d k : ℕ} (decay : Fin d → ℝ) (hdecay : ∀ i, 0 < decay i)
    (W : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin k) ℝ) (hkd : k ≤ d)
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ContDiff ℝ ⊤ (fun t ↦ (linearNetwork decay hdecay W B hkd).stateSol u t x₀) := by
  have heq : (fun t ↦ (linearNetwork decay hdecay W B hkd).stateSol u t x₀) =
      fun t ↦ linearStateSol (linearNetwork decay hdecay W B hkd).systemMatrix B x₀ u t :=
    funext fun t ↦ linearNetwork_stateSol decay hdecay W B hkd u t x₀
  rw [heq]
  exact contDiff_linearStateSol _ B x₀ u

/-- A priori algebraic endpoint identity (`eq:a prior analysis`) for linear networks. -/
theorem linearNetwork_a_priori_analysis {d k : ℕ} {decay : Fin d → ℝ}
    {hdecay : ∀ i, 0 < decay i} {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    {hkd : k ≤ d} {u : EuclideanSpace ℝ (Fin k)} {T : ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hsol : (linearNetwork decay hdecay W B hkd).stateSol u T x₀ = x₁) :
    Matrix.toEuclideanCLM (𝕜 := ℝ)
        (NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix) - 1)
        (inputOp B u) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (linearNetwork decay hdecay W B hkd).systemMatrix
        (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix)) x₀) := by
  let net := linearNetwork decay hdecay W B hkd
  have h1 : x₁ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • net.systemMatrix)) x₀ +
        ∫ s in (0 : ℝ)..T,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((T - s) • net.systemMatrix))
            (inputOp B u) := by
    rw [← hsol, linearNetwork_stateSol, linearStateSol_eq_matrixExp]
  have h2 :
      x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • net.systemMatrix)) x₀ =
        ∫ s in (0 : ℝ)..T,
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((T - s) • net.systemMatrix))
            (inputOp B u) :=
    sub_eq_of_eq_add' h1
  rw [h2, matrix_exp_intervalIntegral_eq_trick]

end LinearSolutions

section SpectralEquivalence

/-- Complex spectrum of `M` equals the operator spectrum of `Matrix.toEuclideanCLM (𝕜 := ℂ)`. -/
theorem complexSpectrum_eq_spectrum_toEuclideanCLM {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    complexSpectrum M =
      spectrum ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) (M.map (algebraMap ℝ ℂ))) := by
  rw [complexSpectrum_def]
  exact (AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
    (M.map (algebraMap ℝ ℂ))).symm

/-- Invertibility of `M` is equivalent to invertibility of `Matrix.toEuclideanCLM (𝕜 := ℝ) M`. -/
theorem isUnit_toEuclideanCLM_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (Matrix.toEuclideanCLM (𝕜 := ℝ) M) ↔ IsUnit M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).toRingHom⟩
  simpa using h.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)).symm.toRingHom

/-- Invertibility of a real square matrix is preserved by complexification. -/
theorem isUnit_map_complex_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    IsUnit (M.map (algebraMap ℝ ℂ)) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hdet : (M.map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ M.det :=
    (RingHom.map_det (algebraMap ℝ ℂ) M).symm
  rw [hdet]
  simp [isUnit_iff_ne_zero]

/-- Entrywise complexification commutes with `NormedSpace.exp (T • ·)`. -/
theorem map_complex_exp_smul {d : ℕ} (T : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    (NormedSpace.exp (T • M)).map (algebraMap ℝ ℂ) =
      NormedSpace.exp ((T : ℂ) • M.map (algebraMap ℝ ℂ)) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
  let f : Matrix (Fin d) (Fin d) ℝ →+* Matrix (Fin d) (Fin d) ℂ :=
    (algebraMap ℝ ℂ).mapMatrix
  have hf_cont : Continuous f := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have hmap := NormedSpace.map_exp f hf_cont (T • M)
  have harg : f (T • M) = (T : ℂ) • M.map (algebraMap ℝ ℂ) := by
    ext i j
    simp [f, Matrix.map_apply]
  simpa [f, harg] using hmap

/-- `SpectralNonResonance M T` implies `IsUnit M` (from `ℓ = 0`). -/
theorem SpectralNonResonance.isUnit {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    (h : SpectralNonResonance M T) : IsUnit M := by
  rw [SpectralNonResonance_def] at h
  have h0 := h 0
  simp only [Int.cast_zero, mul_zero, zero_div, complexSpectrum_def] at h0
  rw [spectrum.zero_notMem_iff] at h0
  exact (isUnit_map_complex_iff M).mp h0

private theorem spectralNonResonance_iff_isUnit_exp_sub_one {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) {T : ℝ} (hT : T ≠ 0) :
    SpectralNonResonance M T ↔ IsUnit (NormedSpace.exp (T • M) - 1) := by
  let Mℂ := M.map (algebraMap ℝ ℂ)
  let Lℂ := Matrix.toEuclideanCLM (𝕜 := ℂ) Mℂ
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℂ) := .restrictScalars ℚ ℂ _
  have h1 : IsUnit (NormedSpace.exp (T • M) - 1) ↔
      IsUnit (Matrix.toEuclideanCLM (𝕜 := ℂ)
        ((NormedSpace.exp (T • M) - 1).map (algebraMap ℝ ℂ))) := by
    rw [← isUnit_map_complex_iff (NormedSpace.exp (T • M) - 1)]
    refine ⟨fun h ↦ h.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).toRingHom,
      fun h ↦ by simpa using h.map (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)).symm.toRingHom⟩
  have hmap : Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((NormedSpace.exp (T • M) - 1).map (algebraMap ℝ ℂ)) =
      NormedSpace.exp ((T : ℂ) • Lℂ) - 1 := by
    have hsub : (NormedSpace.exp (T • M) - 1).map (algebraMap ℝ ℂ) =
        (NormedSpace.exp (T • M)).map (algebraMap ℝ ℂ) - 1 := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.map_apply, hij]
    rw [hsub, map_complex_exp_smul, map_sub, map_one]
    have hlin : Matrix.toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp ((T : ℂ) • Mℂ)) =
        NormedSpace.exp ((T : ℂ) • Lℂ) := by
      have hc : Continuous (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) :=
        Matrix.continuous_toEuclideanCLM
      have hm := NormedSpace.map_exp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) hc
        ((T : ℂ) • Mℂ)
      rw [hm]
      congr 1
      exact map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)) (T : ℂ) Mℂ
    rw [hlin]
  have hspec : (1 : ℂ) ∉ spectrum ℂ (NormedSpace.exp ((T : ℂ) • Lℂ)) ↔
      IsUnit (NormedSpace.exp ((T : ℂ) • Lℂ) - 1) := by
    rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, one_smul]
    have hneg : IsUnit (1 - NormedSpace.exp ((T : ℂ) • Lℂ)) ↔
        IsUnit (NormedSpace.exp ((T : ℂ) • Lℂ) - 1) := by
      rw [← neg_sub (NormedSpace.exp ((T : ℂ) • Lℂ)) 1]
      exact ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
    exact hneg
  rw [h1, hmap, ← hspec, ContinuousLinearMap.spectrum_exp ((T : ℂ) • Lℂ)]
  have hTℂ : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  let tU : ℂˣ := Units.mk0 (T : ℂ) hTℂ
  have hsmul : spectrum ℂ ((T : ℂ) • Lℂ) = (T : ℂ) • spectrum ℂ Lℂ := by
    change spectrum ℂ (tU • Lℂ) = (tU : ℂ) • spectrum ℂ Lℂ
    exact spectrum.unit_smul_eq_smul Lℂ tU
  rw [hsmul, SpectralNonResonance_def]
  simp only [Set.mem_image, Set.mem_smul_set, smul_eq_mul, not_exists, not_and]
  constructor
  · intro hnr x ⟨μ, hμ, hmul⟩ hexp
    rw [← hmul, ← Complex.exp_eq_exp_ℂ, Complex.exp_eq_one_iff] at hexp
    obtain ⟨ℓ, hℓ⟩ := hexp
    have hμeq : μ = Complex.I * (2 * Real.pi * (ℓ : ℂ) / (T : ℂ)) := by
      field_simp [hTℂ]
      rw [mul_comm μ (T : ℂ), hℓ]
      ring
    rw [← complexSpectrum_eq_spectrum_toEuclideanCLM M] at hμ
    exact hnr ℓ (hμeq ▸ hμ)
  · intro hnot ℓ hmem
    rw [complexSpectrum_eq_spectrum_toEuclideanCLM M] at hmem
    have hzero := hnot (Complex.I * (2 * Real.pi * (ℓ : ℂ)))
      ⟨Complex.I * (2 * Real.pi * (ℓ : ℂ) / (T : ℂ)), hmem, by
        field_simp [hTℂ]⟩
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_eq_one_iff] at hzero
    exact hzero ⟨ℓ, by ring⟩

/-- Spectral non-resonance is equivalent to invertibility of `M` and `exp (T • M) - 1`. -/
theorem spectralNonResonance_iff_isUnit_exp_sub_one_and {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) {T : ℝ} (hT : T ≠ 0) :
    SpectralNonResonance M T ↔ IsUnit M ∧ IsUnit (NormedSpace.exp (T • M) - 1) := by
  refine ⟨fun h ↦ ⟨h.isUnit, (spectralNonResonance_iff_isUnit_exp_sub_one M hT).mp h⟩,
    fun h ↦ (spectralNonResonance_iff_isUnit_exp_sub_one M hT).mpr h.2⟩

/-- Spectral non-resonance is equivalent to invertibility of `M` and `1 - exp (-(T • M))`. -/
theorem spectralNonResonance_iff_isUnit_one_sub_exp_neg_and {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) {T : ℝ} (hT : T ≠ 0) :
    SpectralNonResonance M T ↔ IsUnit M ∧ IsUnit (1 - NormedSpace.exp (-(T • M))) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
  rw [spectralNonResonance_iff_isUnit_exp_sub_one_and M hT]
  have hfac : NormedSpace.exp (T • M) - 1 =
      NormedSpace.exp (T • M) * (1 - NormedSpace.exp (-(T • M))) := by
    have hcomm : Commute (T • M) (-(T • M)) := (Commute.refl (T • M)).neg_right
    rw [mul_sub, mul_one, ← NormedSpace.exp_add_of_commute hcomm, add_neg_cancel,
      NormedSpace.exp_zero]
  rw [hfac, IsUnit.mul_iff]
  have hexp : IsUnit (NormedSpace.exp (T • M)) := NormedSpace.isUnit_exp (T • M)
  simp [hexp]

end SpectralEquivalence

section MoorePenroseControl

/-- Existence of a solution `inputOp B u = b` is equivalent to
`b ∈ LinearMap.range (inputOp B).toLinearMap`. -/
theorem exists_inputOp_eq_iff_mem_range {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    (∃ u : EuclideanSpace ℝ (Fin k), inputOp B u = b) ↔
      b ∈ LinearMap.range (inputOp B).toLinearMap :=
  Iff.symm LinearMap.mem_range

/-- Existence of `u` with `inputOp B u = b` is equivalent to `B * B† b = b`. -/
theorem exists_inputOp_eq_iff_pinv {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    (∃ u : EuclideanSpace ℝ (Fin k), inputOp B u = b) ↔
      inputOp B (WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)) = b := by
  have hinner := (Matrix.isMoorePenroseInverse_pinv B).isInnerInverse
  have hvec := hinner.exists_mulVec_eq_iff (b := b.ofLp)
  have hex : (∃ u : EuclideanSpace ℝ (Fin k), inputOp B u = b) ↔
      (∃ v : Fin k → ℝ, B *ᵥ v = b.ofLp) := by
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨u.ofLp, by simp⟩
    · rintro ⟨v, hv⟩
      refine ⟨WithLp.toLp 2 v, ?_⟩
      ext i
      simpa [inputOp_eq_toLp] using congrFun hv i
  rw [hex, hvec]
  constructor
  · intro h
    ext i
    simpa [inputOp_eq_toLp] using congrFun h i
  · intro h
    simpa [inputOp_eq_toLp] using congrArg WithLp.ofLp h

/-- Range membership characterization via the Moore–Penrose pseudoinverse `B.pinv`. -/
theorem mem_range_inputOp_iff_pinv {d k : ℕ} (B : Matrix (Fin d) (Fin k) ℝ)
    (b : EuclideanSpace ℝ (Fin d)) :
    b ∈ LinearMap.range (inputOp B).toLinearMap ↔
      inputOp B (WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)) = b := by
  rw [← exists_inputOp_eq_iff_mem_range, exists_inputOp_eq_iff_pinv]

private lemma norm_sq_eq_pinv_add_orth {d k : ℕ} {B : Matrix (Fin d) (Fin k) ℝ}
    {b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin k)} (hu : inputOp B u = b) :
    ‖u‖ ^ 2 =
      ‖WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖ ^ 2 +
        ‖u - WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖ ^ 2 := by
  let u₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)
  let P := Matrix.toEuclideanCLM (𝕜 := ℝ) (B.pinv * B)
  have hb : b.ofLp = B *ᵥ u.ofLp := by
    simpa [inputOp_eq_toLp] using (congrArg WithLp.ofLp hu).symm
  have hu₀ : u₀ = P u := by
    rw [← WithLp.toLp_ofLp (p := 2) (P u)]
    dsimp only [u₀, P]
    rw [Matrix.ofLp_toEuclideanCLM, hb, Matrix.mulVec_mulVec]
  have hidem : P (P u) = P u := by
    have hmul : (B.pinv * B) * (B.pinv * B) = B.pinv * B := by
      calc
        (B.pinv * B) * (B.pinv * B) = (B.pinv * B * B.pinv) * B := by simp [Matrix.mul_assoc]
        _ = B.pinv * B := by rw [Matrix.pinv_mul_self_mul_pinv]
    change (Matrix.toEuclideanCLM (𝕜 := ℝ) (B.pinv * B) *
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B.pinv * B)) u = _
    rw [← map_mul, hmul]
  have hsymm : ∀ x y : EuclideanSpace ℝ (Fin k), ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    intro x y
    have hherm : (B.pinv * B).IsHermitian := Matrix.isHermitian_pinv_mul B
    have hadj : P.adjoint = P := by
      dsimp [P]
      rw [Matrix.adjoint_toEuclideanCLM, hherm.eq]
    calc
      ⟪P x, y⟫_ℝ = ⟪x, P.adjoint y⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right P x y).symm
      _ = ⟪x, P y⟫_ℝ := by rw [hadj]
  have horth : ⟪u₀, u - u₀⟫_ℝ = 0 := by
    rw [hu₀, hsymm, map_sub, hidem, sub_self, inner_zero_right]
  have hadd : u = u₀ + (u - u₀) := (add_sub_cancel u₀ u).symm
  conv_lhs => rw [hadd]
  simpa only [← sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u₀ (u - u₀) horth

/-- Least-norm property of the Moore–Penrose solution `B† b`. -/
theorem norm_pinv_le_of_inputOp_eq {d k : ℕ} {B : Matrix (Fin d) (Fin k) ℝ}
    {b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin k)} (hu : inputOp B u = b) :
    ‖WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖ ≤ ‖u‖ := by
  have hsq := norm_sq_eq_pinv_add_orth hu
  have hle : ‖WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    linarith [sq_nonneg ‖u - WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle

/-- Uniqueness of the least-norm solution `B† b` among all solutions to `B u = b`. -/
theorem norm_pinv_eq_iff_of_inputOp_eq {d k : ℕ} {B : Matrix (Fin d) (Fin k) ℝ}
    {b : EuclideanSpace ℝ (Fin d)} {u : EuclideanSpace ℝ (Fin k)} (hu : inputOp B u = b) :
    ‖u‖ = ‖WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖ ↔ u = WithLp.toLp 2 (B.pinv *ᵥ b.ofLp) := by
  have hsq := norm_sq_eq_pinv_add_orth hu
  constructor
  · intro heq
    have hzero : ‖u - WithLp.toLp 2 (B.pinv *ᵥ b.ofLp)‖ ^ 2 = 0 := by
      rw [heq] at hsq
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hzero))
  · rintro rfl
    rfl

end MoorePenroseControl

section LinearControllability

/-- Constant-input controllability characterization in the linear case
(`pro:controllability in the linear case`). -/
theorem linearNetwork_stateSol_eq_iff {d k : ℕ} {decay : Fin d → ℝ}
    {hdecay : ∀ i, 0 < decay i} {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    {hkd : k ≤ d} {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin k)) :
    (linearNetwork decay hdecay W B hkd).stateSol u T x₀ = x₁ ↔
      inputOp B u =
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix) - 1)⁻¹ *
            (linearNetwork decay hdecay W B hkd).systemMatrix)
          (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ)
            (NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix)) x₀) := by
  let A := (linearNetwork decay hdecay W B hkd).systemMatrix
  let E := NormedSpace.exp (T • A) - 1
  obtain ⟨hA_unit, hE_unit⟩ :=
    (spectralNonResonance_iff_isUnit_exp_sub_one_and A hT.ne').mp hspec
  have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE_unit
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  constructor
  · intro hsol
    have hap := linearNetwork_a_priori_analysis hsol
    have hmul := congrArg (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) E⁻¹ z) hap
    have hleft :
        Matrix.toEuclideanCLM (𝕜 := ℝ) E⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) E (inputOp B u)) =
          inputOp B u := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) E⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) E)
        (inputOp B u) = _
      rw [← map_mul, Matrix.nonsing_inv_mul E hE_det, map_one, one_apply_eq_self]
    have hright :
        Matrix.toEuclideanCLM (𝕜 := ℝ) E⁻¹
            (Matrix.toEuclideanCLM (𝕜 := ℝ) A
              (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A)) x₀)) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (E⁻¹ * A)
            (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A)) x₀) := by
      rw [map_mul]
      rfl
    exact hleft.symm.trans (hmul.trans hright)
  · intro hu
    have hEap := congrArg (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) E z) hu
    have hright :
        Matrix.toEuclideanCLM (𝕜 := ℝ) E
            (Matrix.toEuclideanCLM (𝕜 := ℝ) (E⁻¹ * A)
              (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A)) x₀)) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) A
            (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A)) x₀) := by
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) E * Matrix.toEuclideanCLM (𝕜 := ℝ) (E⁻¹ * A)) _ = _
      rw [← map_mul, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv E hE_det, Matrix.one_mul]
    rw [hright] at hEap
    have hsol_exp :
        (linearNetwork decay hdecay W B hkd).stateSol u T x₀ =
          Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (T • A)) x₀ +
            ∫ s in (0 : ℝ)..T,
              Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((T - s) • A)) (inputOp B u) := by
      rw [linearNetwork_stateSol, linearStateSol_eq_matrixExp]
    have hAx :
        Matrix.toEuclideanCLM (𝕜 := ℝ) A ((linearNetwork decay hdecay W B hkd).stateSol u T x₀) =
          Matrix.toEuclideanCLM (𝕜 := ℝ) A x₁ := by
      rw [hsol_exp, map_add, matrix_exp_intervalIntegral_eq_trick A T (inputOp B u),
        hEap, map_sub]
      abel
    have hinv := congrArg (fun z ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ z) hAx
    have hcancel : ∀ y : EuclideanSpace ℝ (Fin d),
        Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) A y) = y := by
      intro y
      change (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ * Matrix.toEuclideanCLM (𝕜 := ℝ) A) y = y
      rw [← map_mul, Matrix.nonsing_inv_mul A hA_det, map_one, one_apply_eq_self]
    rw [hcancel, hcancel] at hinv
    exact hinv

/-- Necessary and sufficient condition for reachability under constant inputs in the linear case
(`cor:necessary and sufficient cond for solvability linear`). -/
theorem linearNetwork_mem_cReachableSet_iff {d k : ℕ} {decay : Fin d → ℝ}
    {hdecay : ∀ i, 0 < decay i} {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    {hkd : k ≤ d} {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    x₁ ∈ (linearNetwork decay hdecay W B hkd).cReachableSet T x₀ ↔
      Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix) - 1)⁻¹ *
            (linearNetwork decay hdecay W B hkd).systemMatrix)
          (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ)
            (NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix)) x₀) ∈
        LinearMap.range (inputOp B).toLinearMap := by
  rw [HopfieldNetwork.mem_cReachableSet_iff]
  simp_rw [linearNetwork_stateSol_eq_iff hT hspec x₀ x₁]
  exact exists_inputOp_eq_iff_mem_range B _

/-- Explicit Moore–Penrose least-norm constant control steering `x₀` to `x₁` in the linear case
(`cor:necessary and sufficient cond for solvability linear`). -/
theorem linearNetwork_leastNorm_control_solves_and_unique {d k : ℕ} {decay : Fin d → ℝ}
    {hdecay : ∀ i, 0 < decay i} {W : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin k) ℝ}
    {hkd : k ≤ d} {T : ℝ} (hT : 0 < T)
    (hspec : SpectralNonResonance (linearNetwork decay hdecay W B hkd).systemMatrix T)
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hrange :
      Matrix.toEuclideanCLM (𝕜 := ℝ)
          ((NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix) - 1)⁻¹ *
            (linearNetwork decay hdecay W B hkd).systemMatrix)
          (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ)
            (NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix)) x₀) ∈
        LinearMap.range (inputOp B).toLinearMap) :
    let rhs :=
      Matrix.toEuclideanCLM (𝕜 := ℝ)
        ((NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix) - 1)⁻¹ *
          (linearNetwork decay hdecay W B hkd).systemMatrix)
        (x₁ - Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.exp (T • (linearNetwork decay hdecay W B hkd).systemMatrix)) x₀)
    let u₀ : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (B.pinv *ᵥ rhs.ofLp)
    (linearNetwork decay hdecay W B hkd).stateSol u₀ T x₀ = x₁ ∧
      ∀ u : EuclideanSpace ℝ (Fin k),
        (linearNetwork decay hdecay W B hkd).stateSol u T x₀ = x₁ →
          ‖u₀‖ ≤ ‖u‖ ∧ (‖u‖ = ‖u₀‖ ↔ u = u₀) := by
  intro rhs u₀
  have hB : inputOp B u₀ = rhs := (mem_range_inputOp_iff_pinv B rhs).mp hrange
  refine ⟨(linearNetwork_stateSol_eq_iff hT hspec x₀ x₁ u₀).mpr hB, fun u hu ↦ ?_⟩
  have hBu : inputOp B u = rhs := (linearNetwork_stateSol_eq_iff hT hspec x₀ x₁ u).mp hu
  exact ⟨norm_pinv_le_of_inputOp_eq hBu, norm_pinv_eq_iff_of_inputOp_eq hBu⟩

end LinearControllability

section DissipativitySpectral

/-- Lower bound `|Ax| ≥ (λ_min(D) - ‖W‖) |x|` from `rmk:linear case`. -/
theorem HopfieldNetwork.dissipativityGap_mul_norm_le_systemMatrix {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (x : EuclideanSpace ℝ (Fin d)) :
    (net.lambdaMinD - ‖net.W‖) * ‖x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix x‖ := by
  have hD : net.lambdaMinD * ‖x‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x‖ := by
    refine (sq_le_sq₀ (mul_nonneg net.lambdaMinD_pos.le (norm_nonneg x)) (norm_nonneg _)).mp ?_
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi : net.lambdaMinD ≤ net.decay i := net.lambdaMinD_le i
    have hmul : net.lambdaMinD ^ 2 ≤ net.decay i ^ 2 :=
      pow_le_pow_left₀ net.lambdaMinD_pos.le hi 2
    have happ : (Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x) i = net.decay i * x i := by
      rw [Matrix.toEuclideanCLM_apply_apply]
      simp [HopfieldNetwork.decayMatrix_apply]
    rw [happ, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
  have htri : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix x‖ +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W x‖ := by
    have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x =
        Matrix.toEuclideanCLM (𝕜 := ℝ) net.W x -
          Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix x := by
      simp [HopfieldNetwork.systemMatrix_def, map_add, map_neg]
    calc
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.decayMatrix x‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W x -
            Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix x‖ := by rw [heq]
      _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W x‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix x‖ := norm_sub_le _ _
      _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix x‖ +
            ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W x‖ := add_comm _ _
  have hW : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) net.W x‖ ≤ ‖net.W‖ * ‖x‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    exact ContinuousLinearMap.le_opNorm _ x
  linarith

/-- Under `‖W‖ < λ_min(D)`, the system matrix `A = -D + W` is invertible (`rmk:linear case`). -/
theorem HopfieldNetwork.isUnit_systemMatrix_of_norm_lt {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD) :
    IsUnit net.systemMatrix := by
  rw [← isUnit_toEuclideanCLM_iff]
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix) := by
    intro x y hxy
    rw [← sub_eq_zero]
    have hzero : Matrix.toEuclideanCLM (𝕜 := ℝ) net.systemMatrix (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hbd := net.dissipativityGap_mul_norm_le_systemMatrix (x - y)
    rw [hzero, norm_zero] at hbd
    have hgap : 0 < net.lambdaMinD - ‖net.W‖ := sub_pos.mpr hW
    have hnorm : ‖x - y‖ ≤ 0 := nonpos_of_mul_nonpos_right hbd hgap
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Logarithmic-norm bound `μ₂(A) ≤ -(λ_min(D) - ‖W‖)`. -/
theorem HopfieldNetwork.lpLogNorm_systemMatrix_le {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) :
    net.systemMatrix.lpLogNorm 2 ≤ -(net.lambdaMinD - ‖net.W‖) := by
  rw [HopfieldNetwork.systemMatrix_def, HopfieldNetwork.decayMatrix_def]
  have hadd := Matrix.lpLogNorm_add_le 2 (-Matrix.diagonal net.decay) net.W
  have hdiag : (-Matrix.diagonal net.decay).lpLogNorm 2 = -net.lambdaMinD := by
    rw [Matrix.lpLogNorm_neg_diagonal]
    refine le_antisymm ?_ ?_
    · rw [Finset.sup'_le_iff]
      intro i _
      exact neg_le_neg (net.lambdaMinD_le i)
    · rw [HopfieldNetwork.lambdaMinD_def]
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty net.decay
      rw [hi]
      exact Finset.le_sup' (fun j ↦ -net.decay j) (Finset.mem_univ i)
  have hW : net.W.lpLogNorm 2 ≤ ‖net.W‖ := by
    rw [Matrix.lpLogNorm_def]
    exact (ContinuousLinearMap.logNorm_le_norm _).trans_eq
      (by rw [Matrix.norm_toLpCLM_two, Matrix.l2_opNorm_toEuclideanCLM])
  linarith

/-- Exponential decay bound `‖exp (T • A)‖ ≤ exp (-T * (λ_min(D) - ‖W‖))` for `0 ≤ T`. -/
theorem HopfieldNetwork.norm_exp_systemMatrix_le_exp_neg {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) {T : ℝ} (hT : 0 ≤ T) :
    ‖NormedSpace.exp (T • net.systemMatrix)‖ ≤ Real.exp (-T * (net.lambdaMinD - ‖net.W‖)) := by
  let A₂ := Matrix.toLpCLM (2 : ENNReal) net.systemMatrix
  let +nondep : NormedAlgebra ℚ (Matrix (Fin d) (Fin d) ℝ) := .restrictScalars ℚ ℝ _
  have hnorm : ‖NormedSpace.exp (T • net.systemMatrix)‖ = ‖NormedSpace.exp (T • A₂)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM, ← Matrix.norm_toLpCLM_two]
    have hc : Continuous (Matrix.toLpCLM (2 : ENNReal) :
        Matrix (Fin d) (Fin d) ℝ → WithLp 2 (Fin d → ℝ) →L[ℝ] WithLp 2 (Fin d → ℝ)) :=
      Matrix.continuous_toLpCLM (p := 2)
    have hmap : Matrix.toLpCLM 2 (NormedSpace.exp (T • net.systemMatrix)) =
        NormedSpace.exp (T • A₂) := by
      let hom : Matrix (Fin d) (Fin d) ℝ →+*
          (WithLp 2 (Fin d → ℝ) →L[ℝ] WithLp 2 (Fin d → ℝ)) :=
        { toFun := Matrix.toLpCLM 2
          map_one' := Matrix.toLpCLM_one 2
          map_mul' := Matrix.toLpCLM_mul 2
          map_zero' := Matrix.toLpCLM_zero 2
          map_add' := Matrix.toLpCLM_add 2 }
      simpa [hom, A₂, Matrix.toLpCLM_smul] using NormedSpace.map_exp hom hc (T • net.systemMatrix)
    rw [hmap]
  rw [hnorm, show T • A₂ = (T - 0) • A₂ by rw [sub_zero], ← ODE.l1LinearPropagator_const A₂ T 0]
  have hconst_meas : AEStronglyMeasurable (fun _ : ℝ ↦ A₂) (volume.restrict (Icc 0 T)) :=
    aestronglyMeasurable_const
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ ‖A₂‖) (Icc 0 T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have hbd := ODE.norm_l1LinearPropagator_le_exp_logNorm hT hconst_meas hconst_int
  refine hbd.trans (Real.exp_le_exp.mpr ?_)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hlog : A₂.logNorm ≤ -(net.lambdaMinD - ‖net.W‖) := by
    simpa [A₂, Matrix.lpLogNorm_def] using net.lpLogNorm_systemMatrix_le
  calc
    T * A₂.logNorm ≤ T * -(net.lambdaMinD - ‖net.W‖) := mul_le_mul_of_nonneg_left hlog hT
    _ = -T * (net.lambdaMinD - ‖net.W‖) := by ring

/-- Under `‖W‖ < λ_min(D)`, `‖exp (T • A)‖ < 1` for every `T > 0` (`rmk:linear case`). -/
theorem HopfieldNetwork.norm_exp_systemMatrix_lt_one {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD) {T : ℝ} (hT : 0 < T) :
    ‖NormedSpace.exp (T • net.systemMatrix)‖ < 1 := by
  refine (net.norm_exp_systemMatrix_le_exp_neg hT.le).trans_lt ?_
  rw [Real.exp_lt_one_iff]
  have hgap : 0 < net.lambdaMinD - ‖net.W‖ := sub_pos.mpr hW
  nlinarith

/-- Under `‖W‖ < λ_min(D)`, `exp (T • A) - 1` is invertible via Neumann series
(`rmk:linear case`). -/
theorem HopfieldNetwork.isUnit_exp_systemMatrix_sub_one {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD) {T : ℝ} (hT : 0 < T) :
    IsUnit (NormedSpace.exp (T • net.systemMatrix) - 1) := by
  have hlt := net.norm_exp_systemMatrix_lt_one hW hT
  have hu : IsUnit (1 - NormedSpace.exp (T • net.systemMatrix)) :=
    (Units.oneSub (NormedSpace.exp (T • net.systemMatrix)) hlt).isUnit
  rw [← neg_sub]
  exact hu.neg

/-- Under `‖W‖ < λ_min(D)`, `SpectralNonResonance net.systemMatrix T` holds for all `T > 0`
(`rmk:linear case`). -/
theorem HopfieldNetwork.spectralNonResonance_of_norm_lt {d k : ℕ} [NeZero d]
    (net : HopfieldNetwork d k) (hW : ‖net.W‖ < net.lambdaMinD) {T : ℝ} (hT : 0 < T) :
    SpectralNonResonance net.systemMatrix T :=
  (spectralNonResonance_iff_isUnit_exp_sub_one_and net.systemMatrix hT.ne').mpr
    ⟨net.isUnit_systemMatrix_of_norm_lt hW, net.isUnit_exp_systemMatrix_sub_one hW hT⟩

end DissipativitySpectral

section APrioriCounterexample

/-- Skew-symmetric `2 × 2` oscillator matrix `[[0, -ω], [ω, 0]]` (`rmk:a priori analysis`). -/
def aPrioriOscillatorMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -ω
    | 1, 0 => ω
    | 1, 1 => 0

theorem aPrioriOscillatorMatrix_def (ω : ℝ) :
    aPrioriOscillatorMatrix ω =
      Matrix.of fun | 0, 0 => 0 | 0, 1 => -ω | 1, 0 => ω | 1, 1 => 0 := by rfl

@[simp]
theorem aPrioriOscillatorMatrix_zero_zero (ω : ℝ) : aPrioriOscillatorMatrix ω 0 0 = 0 := by
  rw [aPrioriOscillatorMatrix_def]; rfl

@[simp]
theorem aPrioriOscillatorMatrix_zero_one (ω : ℝ) : aPrioriOscillatorMatrix ω 0 1 = -ω := by
  rw [aPrioriOscillatorMatrix_def]; rfl

@[simp]
theorem aPrioriOscillatorMatrix_one_zero (ω : ℝ) : aPrioriOscillatorMatrix ω 1 0 = ω := by
  rw [aPrioriOscillatorMatrix_def]; rfl

@[simp]
theorem aPrioriOscillatorMatrix_one_one (ω : ℝ) : aPrioriOscillatorMatrix ω 1 1 = 0 := by
  rw [aPrioriOscillatorMatrix_def]; rfl

theorem aPrioriOscillatorMatrix_eq_dampedOscillatorBlock (ω : ℝ) :
    aPrioriOscillatorMatrix ω = Matrix.dampedOscillatorBlock 0 (-ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem aPrioriOscillatorMatrix_transpose (ω : ℝ) :
    (aPrioriOscillatorMatrix ω)ᵀ = Matrix.dampedOscillatorBlock 0 ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Linear Hopfield network for `rmk:a priori analysis`: `d = k = 2`, `D = I`, `B = I`,
`W = I + aPrioriOscillatorMatrix ω`, so `systemMatrix = aPrioriOscillatorMatrix ω`. -/
def aPrioriNetwork (ω : ℝ) : HopfieldNetwork 2 2 :=
  linearNetwork (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
    (1 + aPrioriOscillatorMatrix ω) 1 le_rfl

theorem aPrioriNetwork_def (ω : ℝ) :
    aPrioriNetwork ω =
      linearNetwork (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one)
        (1 + aPrioriOscillatorMatrix ω) 1 le_rfl := by rfl

@[simp]
theorem aPrioriNetwork_systemMatrix (ω : ℝ) :
    (aPrioriNetwork ω).systemMatrix = aPrioriOscillatorMatrix ω := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aPrioriNetwork_def, HopfieldNetwork.systemMatrix_def]

@[simp]
theorem aPrioriNetwork_B (ω : ℝ) : (aPrioriNetwork ω).B = 1 := by
  rw [aPrioriNetwork_def, linearNetwork_B]

theorem exp_smul_aPrioriOscillatorMatrix (ω t : ℝ) :
    NormedSpace.exp (t • aPrioriOscillatorMatrix ω) = Matrix.planarRot (-ω * t) := by
  rw [aPrioriOscillatorMatrix_eq_dampedOscillatorBlock, Matrix.exp_smul_dampedOscillatorBlock]
  simp

theorem exp_smul_aPrioriOscillatorMatrix_transpose (ω t : ℝ) :
    NormedSpace.exp (t • (aPrioriOscillatorMatrix ω)ᵀ) = Matrix.planarRot (ω * t) := by
  rw [aPrioriOscillatorMatrix_transpose, Matrix.exp_smul_dampedOscillatorBlock]
  simp

/-- At `T = 2π / ω`, `exp (T • A_ω) = I` (`rmk:a priori analysis`). -/
theorem exp_period_aPrioriOscillatorMatrix {ω : ℝ} (hω : ω ≠ 0) :
    NormedSpace.exp ((2 * Real.pi / ω) • aPrioriOscillatorMatrix ω) = 1 := by
  rw [exp_smul_aPrioriOscillatorMatrix]
  have hang : -ω * (2 * Real.pi / ω) = -(2 * Real.pi) := by
    field_simp [hω]
  rw [hang]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `A_ω` is invertible whenever `ω ≠ 0`. -/
theorem isUnit_aPrioriOscillatorMatrix {ω : ℝ} (hω : ω ≠ 0) :
    IsUnit (aPrioriOscillatorMatrix ω) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hdet : (aPrioriOscillatorMatrix ω).det = ω ^ 2 := by
    rw [Matrix.det_fin_two]
    simp
    ring
  rw [hdet]
  exact (pow_ne_zero 2 hω).isUnit

/-- Resonance holds at `T = 2π / ω`: `¬ SpectralNonResonance A_ω (2π / ω)`. -/
theorem not_spectralNonResonance_aPrioriOscillatorMatrix {ω : ℝ} (hω : ω ≠ 0) :
    ¬ SpectralNonResonance (aPrioriOscillatorMatrix ω) (2 * Real.pi / ω) := by
  have hT : 2 * Real.pi / ω ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  rw [spectralNonResonance_iff_isUnit_exp_sub_one_and _ hT]
  rintro ⟨_, hsub⟩
  rw [exp_period_aPrioriOscillatorMatrix hω, sub_self] at hsub
  exact not_isUnit_zero hsub

/-- No constant control `u ∈ ℝ²` can steer `0` to `x₁ ≠ 0` at `T = 2π / ω`
(`rmk:a priori analysis`). -/
theorem aPrioriNetwork_not_reachable_from_zero {ω : ℝ} (hω : ω ≠ 0)
    {x₁ : EuclideanSpace ℝ (Fin 2)} (hx₁ : x₁ ≠ 0) (u : EuclideanSpace ℝ (Fin 2)) :
    (aPrioriNetwork ω).stateSol u (2 * Real.pi / ω) 0 ≠ x₁ := by
  intro hsol
  rw [aPrioriNetwork_def] at hsol
  have hap := linearNetwork_a_priori_analysis hsol
  rw [← aPrioriNetwork_def, aPrioriNetwork_systemMatrix, exp_period_aPrioriOscillatorMatrix hω,
    sub_self, map_zero, zero_apply, map_one, one_apply_eq_self, sub_zero] at hap
  have hinj :
      Function.Injective (Matrix.toEuclideanCLM (𝕜 := ℝ) (aPrioriOscillatorMatrix ω)) := by
    have hunit := (isUnit_toEuclideanCLM_iff (aPrioriOscillatorMatrix ω)).mpr
      (isUnit_aPrioriOscillatorMatrix hω)
    exact (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  have hx0 : x₁ = 0 := hinj (by rw [hap.symm, map_zero])
  exact hx₁ hx0

/-- Gramian minimal-energy time-varying control `u(t) = (1 / T) exp ((T - t) A_ωᵀ) x₁`
(`rmk:a priori analysis`). -/
noncomputable def aPrioriGramianControl (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 / (2 * Real.pi / ω)) •
    (Matrix.toEuclideanCLM (𝕜 := ℝ)
      (NormedSpace.exp (((2 * Real.pi / ω) - t) • (aPrioriOscillatorMatrix ω)ᵀ))) x₁

theorem aPrioriGramianControl_def (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    aPrioriGramianControl ω x₁ t =
      (1 / (2 * Real.pi / ω)) •
        (Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.exp (((2 * Real.pi / ω) - t) • (aPrioriOscillatorMatrix ω)ᵀ))) x₁ := by
  rfl

/-- State trajectory driven by `aPrioriGramianControl` from `x(0) = 0`. -/
noncomputable def aPrioriGramianTraj (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ∫ s in (0 : ℝ)..t,
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • aPrioriOscillatorMatrix ω)))
      (aPrioriGramianControl ω x₁ s)

theorem aPrioriGramianTraj_def (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    aPrioriGramianTraj ω x₁ t =
      ∫ s in (0 : ℝ)..t,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((t - s) • aPrioriOscillatorMatrix ω)))
          (aPrioriGramianControl ω x₁ s) := by
  rfl

@[simp]
theorem aPrioriGramianTraj_zero (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    aPrioriGramianTraj ω x₁ 0 = 0 := by
  simp [aPrioriGramianTraj_def]

private lemma continuous_aPrioriGramianControl (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (aPrioriGramianControl ω x₁) := by
  have heq : aPrioriGramianControl ω x₁ = fun t : ℝ ↦ (1 / (2 * Real.pi / ω)) •
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.planarRot (ω * ((2 * Real.pi / ω) - t)))) x₁ := by
    funext t
    rw [aPrioriGramianControl_def, exp_smul_aPrioriOscillatorMatrix_transpose]
  rw [heq]
  have h1 : Continuous fun t : ℝ ↦ Matrix.planarRot (ω * ((2 * Real.pi / ω) - t)) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.planarRot_zero_zero,
        Matrix.planarRot_zero_one, Matrix.planarRot_one_zero, Matrix.planarRot_one_one] <;>
      fun_prop
  exact ((Matrix.continuous_toEuclideanCLM (ι := Fin 2) (𝕜 := ℝ).comp h1).clm_apply
    continuous_const).const_smul (1 / (2 * Real.pi / ω))

/-- `aPrioriGramianTraj` solves `x'(t) = A_ω x(t) + B u(t)` everywhere on `ℝ`. -/
theorem hasDerivAt_aPrioriGramianTraj (ω : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (aPrioriGramianTraj ω x₁)
      ((aPrioriNetwork ω).drift (aPrioriGramianTraj ω x₁ t) +
        inputOp (aPrioriNetwork ω).B (aPrioriGramianControl ω x₁ t)) t := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (aPrioriOscillatorMatrix ω)
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    .restrictScalars ℚ ℝ _
  let g : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦
    (NormedSpace.exp ((-s) • L)) (aPrioriGramianControl ω x₁ s)
  have hg_cont : Continuous g :=
    ((NormedSpace.exp_continuous.comp (continuous_id.neg.smul continuous_const)).clm_apply
      (continuous_aPrioriGramianControl ω x₁))
  have heq : aPrioriGramianTraj ω x₁ =
      fun t ↦ (NormedSpace.exp (t • L)) (∫ s in (0 : ℝ)..t, g s) := by
    ext r
    rw [aPrioriGramianTraj_def]
    have hint : IntervalIntegrable g volume 0 r := hg_cont.intervalIntegrable 0 r
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm
      (NormedSpace.exp (r • L)) hint
    have hint_eq :
        (∫ s in (0 : ℝ)..r,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((r - s) • aPrioriOscillatorMatrix ω)))
            (aPrioriGramianControl ω x₁ s)) =
          ∫ s in (0 : ℝ)..r, (NormedSpace.exp (r • L)) (g s) := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [Matrix.toEuclideanCLM_exp_smul, ← ContinuousLinearMap.exp_add_smul_apply,
        sub_eq_add_neg]
    rw [hint_eq, hcomm]
  have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L))
      (L ∘L NormedSpace.exp (t • L)) t := by
    simpa [ContinuousLinearMap.mul_def] using hasDerivAt_exp_smul_const' L t
  have hd2 : HasDerivAt (fun s : ℝ ↦ ∫ r in (0 : ℝ)..s, g r) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      hg_cont.stronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
  have hderiv := hd1.clm_apply hd2
  rw [← heq] at hderiv
  refine hderiv.congr_deriv ?_
  have hcancel : (NormedSpace.exp (t • L)) (g t) = aPrioriGramianControl ω x₁ t := by
    dsimp [g]
    rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
      one_apply_eq_self]
  have hdrift : (aPrioriNetwork ω).drift (aPrioriGramianTraj ω x₁ t) =
      L (aPrioriGramianTraj ω x₁ t) := by
    rw [aPrioriNetwork_def, linearNetwork_drift, ← aPrioriNetwork_def,
      aPrioriNetwork_systemMatrix]
  have hB : inputOp (aPrioriNetwork ω).B (aPrioriGramianControl ω x₁ t) =
      aPrioriGramianControl ω x₁ t := by
    simp [aPrioriNetwork_B, inputOp_def]
  have hheq : (NormedSpace.exp (t • L)) (∫ r in (0 : ℝ)..t, g r) = aPrioriGramianTraj ω x₁ t :=
    (congrFun heq t).symm
  rw [hdrift, hB, hcancel, ContinuousLinearMap.comp_apply, hheq]

/-- Terminal condition `x(T) = x₁` at `T = 2π / ω` for `aPrioriGramianTraj`. -/
theorem aPrioriGramianTraj_period {ω : ℝ} (hω : ω ≠ 0) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    aPrioriGramianTraj ω x₁ (2 * Real.pi / ω) = x₁ := by
  let T := 2 * Real.pi / ω
  have hT : T ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hω
  rw [aPrioriGramianTraj_def]
  have hcongr :
      (∫ s in (0 : ℝ)..T,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((T - s) • aPrioriOscillatorMatrix ω)))
          (aPrioriGramianControl ω x₁ s)) =
      ∫ _s in (0 : ℝ)..T, (1 / T) • x₁ := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp [aPrioriGramianControl, T]
    rw [map_smul]
    congr 1
    change
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp ((T - s) • aPrioriOscillatorMatrix ω)) *
        Matrix.toEuclideanCLM (𝕜 := ℝ)
          (NormedSpace.exp ((T - s) • (aPrioriOscillatorMatrix ω)ᵀ))) x₁ = x₁
    rw [← map_mul, exp_smul_aPrioriOscillatorMatrix, exp_smul_aPrioriOscillatorMatrix_transpose,
      Matrix.planarRot_mul_planarRot, neg_mul, neg_add_cancel, Matrix.planarRot_zero, map_one,
      one_apply_eq_self]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_smul,
    one_div, mul_inv_cancel₀ hT, one_smul]

/-- Exact `L²`-energy of the Gramian control: `∫₀ᵀ ‖u(t)‖² dt = ‖x₁‖² / T`. -/
theorem intervalIntegral_norm_sq_aPrioriGramianControl {ω : ℝ} (hω : 0 < ω)
    (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi / ω), ‖aPrioriGramianControl ω x₁ t‖ ^ 2 =
      ‖x₁‖ ^ 2 / (2 * Real.pi / ω) := by
  let T := 2 * Real.pi / ω
  have hT_pos : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hω
  have hcongr :
      (∫ t in (0 : ℝ)..T, ‖aPrioriGramianControl ω x₁ t‖ ^ 2) =
        ∫ _t in (0 : ℝ)..T, (1 / T) ^ 2 * ‖x₁‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [aPrioriGramianControl, T]
    rw [norm_smul (1 / T : ℝ), Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hT_pos), mul_pow]
    congr 1
    rw [exp_smul_aPrioriOscillatorMatrix_transpose, Matrix.toEuclideanCLM_apply,
      Matrix.norm_planarRot_toEuclideanLin]
  rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  dsimp [T]
  field_simp [hω.ne', Real.pi_ne_zero]

/-- Full `rmk:a priori analysis` witness at `x₁ = (√(T / ω), 0)ᵀ`: no constant control reaches
`x₁` from `0`, while `aPrioriGramianControl` steers `0` to `x₁` with `L²`-energy `1 / ω`. -/
theorem intervalIntegral_norm_sq_aPrioriGramianControl_target {ω : ℝ} (hω : 0 < ω) :
    let T := 2 * Real.pi / ω
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![Real.sqrt (T / ω), 0]
    x₁ ≠ 0 ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), (aPrioriNetwork ω).stateSol u T 0 ≠ x₁) ∧
      aPrioriGramianTraj ω x₁ T = x₁ ∧
      ∫ t in (0 : ℝ)..T, ‖aPrioriGramianControl ω x₁ t‖ ^ 2 = 1 / ω := by
  intro T x₁
  have hT_pos : 0 < T := div_pos (mul_pos two_pos Real.pi_pos) hω
  have hx₁_ne : x₁ ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hzero
    simp only [x₁, Matrix.cons_val_zero, PiLp.zero_apply] at h0
    have hpos : 0 < Real.sqrt (T / ω) := Real.sqrt_pos.mpr (div_pos hT_pos hω)
    exact hpos.ne' h0
  have hx₁_norm : ‖x₁‖ ^ 2 = T / ω := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [x₁, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    exact Real.sq_sqrt (div_nonneg hT_pos.le hω.le)
  refine ⟨hx₁_ne, fun u ↦ aPrioriNetwork_not_reachable_from_zero hω.ne' hx₁_ne u,
    aPrioriGramianTraj_period hω.ne' x₁, ?_⟩
  rw [intervalIntegral_norm_sq_aPrioriGramianControl hω x₁, hx₁_norm]
  dsimp [T]
  field_simp [hω.ne', Real.pi_ne_zero]

end APrioriCounterexample

end Papers.arxiv_2410_17199
