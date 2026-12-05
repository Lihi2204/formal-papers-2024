module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.IsentropicWave

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Isentropic Gas Dynamics: Interaction Counterexamples and Residual Splitting

Explicit genuine-carrier counterexamples for boundary and large-amplitude wave interactions,
together with the exact least-squares wave speed, preconditioned jump residual, and strict
subadditivity of total residual under monotone simple-wave splitting from Section 9.1 of Manas
Bhatnagar and Robin Young, *Weak\* solutions III: A convergent front tracking scheme*
(`arXiv:2411.09086`), formalized on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms.

## Main declarations

* Interaction counterexamples: `isothermal_crossing_shock_strength_unchanged`,
  `monatomic_crossing_shocks_strength_strict_decrease`,
  `monatomic_merge_rarefaction_reflected_strength_const`.
* Least-squares speed and preconditioned jump residual: `IsentropicPressureLaw.impIntegral1`,
  `IsentropicPressureLaw.impIntegral2`, `IsentropicPressureLaw.residualBeta`,
  `IsentropicPressureLaw.leastSquaresSpeed`, `IsentropicPressureLaw.precondResidualVec`,
  `IsentropicPressureLaw.scalarResidual`, `IsentropicPressureLaw.precondJumpResidual`,
  `IsentropicPressureLaw.precondJumpResidual_leastSquaresSpeed`,
  `IsentropicPressureLaw.leastSquaresSpeed_minimizes_precondJumpResidual`.
* Monotone simple-wave residual splitting: `IsentropicPressureLaw.norm_precondResidualVec`,
  `IsentropicPressureLaw.residualBeta_pos_and_lt_one`,
  `IsentropicPressureLaw.sqrt_two_mul_scalarResidual_split_sub`,
  `IsentropicPressureLaw.abs_scalarResidual_add_lt`,
  `IsentropicPressureLaw.norm_precondResidualVec_add_lt`,
  `IsentropicPressureLaw.sum_norm_precondResidualVec_lt`,
  `IsentropicPressureLaw.sum_norm_precondJumpResidual_lt_of_isSimpleWave`.

## Source correspondence

* Boundary and large-amplitude counterexamples for pairwise wave interactions
  and strict decrease of total preconditioned least-squares residual under monotone simple-wave
  splitting.

## Formalization Notes

In `\label{lem:gdints}`, three boundary and large-amplitude interaction regimes require refined
hypotheses or conclusions relative to the informal summary (sharp repaired forms in
`IsentropicInteraction`):
1. For `isothermalPressureLaw` ($\gamma = 1$, $v(p) = 1/p$, $c(p) = p$, $c''(p) = 0$), a
   non-trivial forward simple wave ($p_l = 4$, $p_m = 1$) crossing a backward shock ($p_m = 1$,
   $p_r = 4$) keeps identical absolute strength (`isothermal_crossing_shock_strength_unchanged`).
2. For `gammaPressureLaw (5 / 3)` ($c''(p) < 0$), when a forward shock ($p_l = 32$, $p_m = 1$)
   crosses a strong backward shock ($p_m = 1$, $p_r = 10^5$), the outgoing backward shock has
   strictly smaller absolute strength (`monatomic_crossing_shocks_strength_strict_decrease`).
3. For `gammaPressureLaw (5 / 3)`, when a fixed forward shock ($p_1 = 32$, $p_2 = 1$) merges with a
   forward rarefaction exceeding shock cancellation ($p_3 = 243$ vs $p_3' = 1024$), the reflected
   backward strength is constant (`monatomic_merge_rarefaction_reflected_strength_const`).
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory intervalIntegral
open scoped Topology InnerProductSpace ContDiff

/-! ### Counterexamples for Boundary and Large-Amplitude Wave Interactions -/

/-- Counterexample 1 (isothermal gas $\gamma = 1$): `isothermalPressureLaw` satisfies all
standing $p$-system assumptions ($v > 0$, $v' < 0$, $v'' > 0$), yet when a non-trivial forward
simple wave ($p_l = 4$, $p_m = 1$) crosses a backward shock ($p_m = 1$, $p_r = 4$), the outgoing
forward simple wave has identical absolute strength
$|\zeta_{\mathrm{out}}| = |\zeta_{\mathrm{in}}|$. -/
theorem isothermal_crossing_shock_strength_unchanged :
    ∃ w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2),
      isothermalPressureLaw.IsSimpleWave 1 w_l w_m ∧
      isothermalPressureLaw.IsShockWave 0 w_m w_r ∧
      isothermalPressureLaw.IsShockWave 0 w_l w_mn ∧
      isothermalPressureLaw.IsSimpleWave 1 w_mn w_r ∧
      isothermalPressureLaw.waveStrength 1 w_l w_m ≠ 0 ∧
      |isothermalPressureLaw.waveStrength 1 w_mn w_r| =
        |isothermalPressureLaw.waveStrength 1 w_l w_m| := by
  let w_l := pairVec 4 (Real.log 4); let w_m := pairVec 1 0
  let w_r := pairVec 4 (-3 / 2); let w_mn := pairVec 16 (Real.log 4 - 3 / 2)
  have hphi1 : isothermalPressureLaw.shockVelJump 1 4 = 3 / 2 := by
    rw [IsentropicPressureLaw.shockVelJump_def, specVol_isothermalPressureLaw,
      specVol_isothermalPressureLaw, show ((4 : ℝ) - 1) * (1⁻¹ - 4⁻¹) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hphi2 : isothermalPressureLaw.shockVelJump 4 16 = 3 / 2 := by
    rw [IsentropicPressureLaw.shockVelJump_def, specVol_isothermalPressureLaw,
      specVol_isothermalPressureLaw, show ((16 : ℝ) - 4) * (4⁻¹ - 16⁻¹) = (3 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hlog16 : Real.log 16 = 2 * Real.log 4 := by
    rw [show (16 : ℝ) = 4 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  refine ⟨w_l, w_m, w_r, w_mn, ⟨by simp [w_l], by simp [w_m], by simp [w_l, w_m]⟩,
    ⟨by simp [w_m], by simp [w_r], by simp [w_m, w_r],
      by simp only [w_m, w_r, pairVec_zero, pairVec_one, aheadPressure_zero, behindPressure_zero,
        hphi1]; ring⟩,
    ⟨by simp [w_l], by simp [w_mn], by simp [w_l, w_mn]; norm_num,
      by simp only [w_l, w_mn, pairVec_zero, pairVec_one, aheadPressure_zero, behindPressure_zero,
        hphi2]; ring⟩,
    ⟨by simp [w_mn], by simp [w_r], by simp only [w_mn, w_r, pairVec_zero, pairVec_one,
      aheadPressure_one, behindPressure_one, riemannCoord_isothermalPressureLaw, hlog16]; ring⟩,
    ?_, ?_⟩
  · simp only [IsentropicPressureLaw.waveStrength_def, w_l, w_m, pairVec_zero, pairVec_one,
      aheadPressure_one, behindPressure_one, riemannCoord_isothermalPressureLaw, Real.log_one]
    linarith [Real.log_pos (by norm_num : (1 : ℝ) < 4)]
  · simp only [IsentropicPressureLaw.waveStrength_def, w_l, w_m, w_r, w_mn, pairVec_zero,
      pairVec_one, aheadPressure_one, behindPressure_one, riemannCoord_isothermalPressureLaw,
      Real.log_one, hlog16]; congr 1; ring

private lemma monatomic_eval (x : ℝ) (hx : 0 < x) :
    let P := gammaPressureLaw (5 / 3) (by norm_num)
    P.riemannCoord (x ^ (5 : ℕ)) = Real.sqrt 15 * x ∧
      P.specVol (x ^ (5 : ℕ)) = (x ^ (3 : ℕ))⁻¹ := by
  intro P
  have hcoeff : 2 * Real.sqrt (5 / 3) / (5 / 3 - 1) = Real.sqrt 15 := by
    have hsq : (3 * Real.sqrt (5 / 3)) ^ 2 = 15 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : (3 : ℝ) * Real.sqrt (5 / 3) = Real.sqrt 15 := by
      rw [← hsq, Real.sqrt_sq (by positivity)]
    linarith [show 2 * Real.sqrt (5 / 3) / ((5 : ℝ) / 3 - 1) = 3 * Real.sqrt (5 / 3) by ring]
  refine ⟨?_, ?_⟩
  · dsimp [P]; rw [riemannCoord_gammaPressureLaw_of_ne_one (by norm_num) (by norm_num), hcoeff,
      show ((5 / 3 : ℝ) - 1) / (2 * (5 / 3)) = 1 / 5 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  · dsimp [P]; rw [specVol_gammaPressureLaw, show (-1 : ℝ) / (5 / 3) = -3 / 5 by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      show ((5 : ℕ) : ℝ) * (-3 / 5) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hx.le, Real.rpow_natCast]

private lemma monatomic_shockVelJump_sq (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (gammaPressureLaw (5 / 3) (by norm_num)).shockVelJump (x ^ (5 : ℕ)) (y ^ (5 : ℕ)) =
      Real.sqrt ((y ^ (5 : ℕ) - x ^ (5 : ℕ)) * ((x ^ (3 : ℕ))⁻¹ - (y ^ (3 : ℕ))⁻¹)) := by
  rw [IsentropicPressureLaw.shockVelJump_def, (monatomic_eval x hx).2, (monatomic_eval y hy).2]

/-- Counterexample 2 (monatomic ideal gas $\gamma = 5/3$): even though `gammaPressureLaw (5/3)`
satisfies all standing $p$-system assumptions and $c''(p) < 0$ everywhere on $(0, \infty)$, when
a forward shock ($p_l = 32$, $p_m = 1$) crosses a strong backward shock ($p_m = 1$, $p_r = 10^5$),
the outgoing backward shock emerges with strictly smaller absolute strength
$|\zeta_-^{\mathrm{out}}| < |\zeta_-^{\mathrm{in}}|$. -/
theorem monatomic_crossing_shocks_strength_strict_decrease :
    let P := gammaPressureLaw (5 / 3) (by norm_num)
    ∃ w_l w_m w_r w_mn : EuclideanSpace ℝ (Fin 2),
      P.IsShockWave 1 w_l w_m ∧ P.IsShockWave 0 w_m w_r ∧
      P.IsShockWave 0 w_l w_mn ∧ P.IsShockWave 1 w_mn w_r ∧
      |P.waveStrength 0 w_l w_mn| < |P.waveStrength 0 w_m w_r| := by
  intro P
  let p_l : ℝ := (2 : ℝ) ^ (5 : ℕ); let p_m : ℝ := (1 : ℝ) ^ (5 : ℕ)
  let p_r : ℝ := (10 : ℝ) ^ (5 : ℕ); let p_star : ℝ := (223 / 15 : ℝ) ^ (5 : ℕ)
  have hpl_r : p_l < p_r := by norm_num [p_l, p_r]
  have hpr_star : p_r < p_star := by norm_num [p_r, p_star]
  have hphi_1_32_lt : P.shockVelJump p_m p_l < 521 / 100 := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 1 2 (by norm_num) (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi_1_105_lt : P.shockVelJump p_m p_r < 31607 / 100 := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 1 10 (by norm_num) (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi_1_105_gt : 31606 / 100 < P.shockVelJump p_m p_r := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 1 10 (by norm_num) (by norm_num)]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hphi_32_star_gt : 30091 / 100 < P.shockVelJump p_l p_star := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 2 (223 / 15) (by norm_num) (by norm_num)]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hphi_32_star_lt : P.shockVelJump p_l p_star < 30092 / 100 := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 2 (223 / 15) (by norm_num) (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi_105_star_gt : 2087 / 100 < P.shockVelJump p_r p_star := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 10 (223 / 15) (by norm_num) (by norm_num)]
    exact (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hsq15_lt : Real.sqrt 15 < 388 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  let Ψ : ℝ → ℝ := fun p ↦ P.shockVelJump p_l p + P.shockVelJump p_r p
  let rhs : ℝ := P.shockVelJump p_m p_l + P.shockVelJump p_m p_r
  have hsub : Icc p_r p_star ⊆ Ioi 0 :=
    fun _ hq ↦ (by norm_num [p_r] : (0 : ℝ) < p_r).trans_le hq.1
  have hΨ_cont : ContinuousOn Ψ (Icc p_r p_star) :=
    (((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub (P.contDiffOn_specVol.continuousOn.mono hsub))).sqrt).add
      (((continuousOn_id.sub continuousOn_const).mul
        (continuousOn_const.sub (P.contDiffOn_specVol.continuousOn.mono hsub))).sqrt)
  have hΨ_lt : Ψ p_r < rhs := by
    change P.shockVelJump p_l p_r + P.shockVelJump p_r p_r <
      P.shockVelJump p_m p_l + P.shockVelJump p_m p_r
    rw [P.shockVelJump_self]
    have hml : p_m < p_l := by norm_num [p_m, p_l]
    have hv_ml := P.strictAntiOn_specVol (by norm_num [p_m]) (by norm_num [p_l]) hml
    have hv_lr := P.strictAntiOn_specVol (by norm_num [p_l]) (by norm_num [p_r]) hpl_r
    have hlt : P.shockVelJump p_l p_r < P.shockVelJump p_m p_r := by
      rw [IsentropicPressureLaw.shockVelJump_def, IsentropicPressureLaw.shockVelJump_def]
      exact Real.sqrt_lt_sqrt (mul_nonneg (sub_nonneg.mpr hpl_r.le) (sub_nonneg.mpr hv_lr.le))
        (mul_lt_mul'' (by linarith) (by linarith) (sub_nonneg.mpr hpl_r.le)
          (sub_nonneg.mpr hv_lr.le))
    linarith [P.shockVelJump_pos (by norm_num [p_m]) hml]
  have hΨ_gt : rhs < Ψ p_star :=
    calc rhs = P.shockVelJump p_m p_l + P.shockVelJump p_m p_r := rfl
      _ < 521 / 100 + 31607 / 100 := add_lt_add hphi_1_32_lt hphi_1_105_lt
      _ < 30091 / 100 + 2087 / 100 := by norm_num
      _ < P.shockVelJump p_l p_star + P.shockVelJump p_r p_star :=
          add_lt_add hphi_32_star_gt hphi_105_star_gt
      _ = Ψ p_star := rfl
  obtain ⟨p_mn, hpmn_mem, hΨ_eq⟩ := intermediate_value_Icc hpr_star.le hΨ_cont ⟨hΨ_lt.le, hΨ_gt.le⟩
  have hpmn_gt : p_r < p_mn := lt_of_le_of_ne hpmn_mem.1 fun heq ↦
    (ne_of_lt hΨ_lt) (heq ▸ hΨ_eq)
  have hpmn_lt : p_mn < p_star := lt_of_le_of_ne hpmn_mem.2 fun heq ↦
    (ne_of_gt hΨ_gt) (heq ▸ hΨ_eq)
  let w_l := pairVec p_l (P.shockVelJump p_m p_l); let w_m := pairVec p_m 0
  let w_r := pairVec p_r (-P.shockVelJump p_m p_r)
  let w_mn := pairVec p_mn (P.shockVelJump p_m p_l - P.shockVelJump p_l p_mn)
  have hsh_in : P.IsShockWave 0 w_m w_r := ⟨by simp [w_m, p_m], by simp [w_r]; norm_num [p_r],
    by simp [w_m, w_r]; norm_num [p_m, p_r], by simp [w_m, w_r]⟩
  have hsh_out : P.IsShockWave 0 w_l w_mn := ⟨by simp [w_l]; norm_num [p_l],
    (by norm_num [p_r] : (0 : ℝ) < p_r).trans hpmn_gt, hpl_r.trans hpmn_gt,
    by simp only [w_l, w_mn, pairVec_zero, pairVec_one, aheadPressure_zero, behindPressure_zero]
       ring⟩
  refine ⟨w_l, w_m, w_r, w_mn,
    ⟨by simp [w_l]; norm_num [p_l], by simp [w_m, p_m], by simp [w_l, w_m]; norm_num [p_l, p_m],
      by simp [w_l, w_m]⟩, hsh_in, hsh_out,
    ⟨(by norm_num [p_r] : (0 : ℝ) < p_r).trans hpmn_gt, by simp [w_r]; norm_num [p_r], hpmn_gt,
      by simp only [w_mn, w_r, pairVec_zero, pairVec_one, aheadPressure_one, behindPressure_one]
         change P.shockVelJump p_l p_mn + P.shockVelJump p_r p_mn =
           P.shockVelJump p_m p_l + P.shockVelJump p_m p_r at hΨ_eq; linarith⟩, ?_⟩
  rw [P.waveStrength_of_isShockWave hsh_out, P.waveStrength_of_isShockWave hsh_in, abs_neg, abs_neg]
  simp only [w_l, w_m, w_r, w_mn, pairVec_zero, aheadPressure_zero, behindPressure_zero]
  rw [abs_of_pos (P.shockStrengthMag_pos (by norm_num [p_l]) (hpl_r.trans hpmn_gt)),
    abs_of_pos (P.shockStrengthMag_pos (by norm_num [p_m]) (by norm_num [p_m, p_r]))]
  refine (P.strictMonoOn_shockStrengthMag_right (by norm_num [p_l])
    (hpl_r.trans hpmn_gt).le (hpl_r.trans hpr_star).le hpmn_lt).trans ?_
  rw [IsentropicPressureLaw.shockStrengthMag_def, IsentropicPressureLaw.shockStrengthMag_def,
    (monatomic_eval 1 (by norm_num)).1, (monatomic_eval 2 (by norm_num)).1,
    (monatomic_eval 10 (by norm_num)).1, (monatomic_eval (223 / 15) (by norm_num)).1]
  have h1 : (gammaPressureLaw (5 / 3) _).shockVelJump p_l p_star < 30092 / 100 := hphi_32_star_lt
  have h2 : 31606 / 100 < (gammaPressureLaw (5 / 3) _).shockVelJump p_m p_r := hphi_1_105_gt
  ring_nf; linarith

/-- Counterexample 3 (monatomic ideal gas $\gamma = 5/3$): for a fixed forward shock ($p_1 = 32$,
$p_2 = 1$) merging with a forward rarefaction exceeding shock cancellation ($p_3 = 243 = 3^5$ vs
$p_3' = 1024 = 4^5$), the transmitted wave is a forward rarefaction and the reflected backward
compression strength is identical at both rarefaction strengths. -/
theorem monatomic_merge_rarefaction_reflected_strength_const :
    let P := gammaPressureLaw (5 / 3) (by norm_num)
    ∃ w₁ w₂ w₃ w₃' w_m : EuclideanSpace ℝ (Fin 2),
      P.IsShockWave 1 w₁ w₂ ∧
      P.IsSimpleWave 1 w₂ w₃ ∧ P.IsSimpleWave 1 w₂ w₃' ∧
      P.waveStrength 1 w₂ w₃ < P.waveStrength 1 w₂ w₃' ∧
      P.IsSimpleWave 0 w₁ w_m ∧
      P.IsSimpleWave 1 w_m w₃ ∧ P.IsSimpleWave 1 w_m w₃' ∧
      0 < P.waveStrength 1 w_m w₃ ∧ 0 < P.waveStrength 1 w_m w₃' ∧
      P.waveStrength 0 w₁ w_m < 0 := by
  intro P
  let p₁ : ℝ := (2 : ℝ) ^ (5 : ℕ); let p₂ : ℝ := (1 : ℝ) ^ (5 : ℕ)
  let p₃ : ℝ := (3 : ℝ) ^ (5 : ℕ); let p₃' : ℝ := (4 : ℝ) ^ (5 : ℕ)
  have hphi_lt : P.shockVelJump p₂ p₁ < 53 / 10 := by
    rw [show P = _ from rfl, monatomic_shockVelJump_sq 1 2 (by norm_num) (by norm_num)]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsq15_gt : 38 / 10 < Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  let z_target : ℝ := P.riemannCoord p₁ + 2⁻¹ * P.shockExcess p₂ p₁
  have hex_pos : 0 < P.shockExcess p₂ p₁ :=
    P.shockExcess_pos (by norm_num [p₂]) (by norm_num [p₁, p₂])
  have hz_lo : P.riemannCoord p₁ < z_target := by
    dsimp only [z_target]; linarith [show (0 : ℝ) < 2⁻¹ * P.shockExcess p₂ p₁ by positivity]
  have hz_hi : z_target < P.riemannCoord p₃ := by
    dsimp only [z_target]; rw [IsentropicPressureLaw.shockExcess_def]
    have hphi' : (gammaPressureLaw (5 / 3) _).shockVelJump p₂ p₁ < 53 / 10 := hphi_lt
    rw [(monatomic_eval 1 (by norm_num)).1, (monatomic_eval 2 (by norm_num)).1,
      (monatomic_eval 3 (by norm_num)).1]; ring_nf; linarith
  obtain ⟨p_m, hpm_mem, hz_pm⟩ := intermediate_value_Icc (by norm_num [p₁, p₃] : p₁ ≤ p₃)
    (P.continuousOn_riemannCoord.mono fun _ hq ↦ (by norm_num [p₁] : (0 : ℝ) < p₁).trans_le hq.1)
    ⟨hz_lo.le, hz_hi.le⟩
  have hpm_pos : 0 < p_m := (by norm_num [p₁] : (0 : ℝ) < p₁).trans_le hpm_mem.1
  let w₁ := pairVec p₁ 0; let w₂ := pairVec p₂ (-P.shockVelJump p₂ p₁)
  let w₃ := pairVec p₃ (-P.shockVelJump p₂ p₁ + (P.riemannCoord p₃ - P.riemannCoord p₂))
  let w₃' := pairVec p₃' (-P.shockVelJump p₂ p₁ + (P.riemannCoord p₃' - P.riemannCoord p₂))
  let w_m := pairVec p_m (P.riemannCoord p₁ - P.riemannCoord p_m)
  have h3_lt_3' : P.riemannCoord p₃ < P.riemannCoord p₃' :=
    P.strictMonoOn_riemannCoord (by norm_num [p₃]) (by norm_num [p₃']) (by norm_num [p₃, p₃'])
  have hpm_lt_3 : P.riemannCoord p_m < P.riemannCoord p₃ := hz_pm.symm ▸ hz_hi
  have h1_lt_pm : P.riemannCoord p₁ < P.riemannCoord p_m := hz_pm.symm ▸ hz_lo
  have hpm_eq : 2 * P.riemannCoord p_m =
      P.riemannCoord p₁ + P.riemannCoord p₂ + P.shockVelJump p₂ p₁ := by
    rw [hz_pm]; dsimp only [z_target]; rw [IsentropicPressureLaw.shockExcess_def]; ring
  have hs23 : P.IsSimpleWave 1 w₂ w₃ := ⟨by simp [w₂, p₂], by simp [w₃]; norm_num [p₃],
    by simp only [w₂, w₃, pairVec_zero, pairVec_one, aheadPressure_one, behindPressure_one]; ring⟩
  have hs23' : P.IsSimpleWave 1 w₂ w₃' := ⟨by simp [w₂, p₂], by simp [w₃']; norm_num [p₃'],
    by simp only [w₂, w₃', pairVec_zero, pairVec_one, aheadPressure_one, behindPressure_one]; ring⟩
  have hs1m : P.IsSimpleWave 0 w₁ w_m := ⟨by simp [w₁]; norm_num [p₁], hpm_pos,
    by simp only [w₁, w_m, pairVec_zero, pairVec_one, aheadPressure_zero, behindPressure_zero]
       ring⟩
  have hsm3 : P.IsSimpleWave 1 w_m w₃ := ⟨hpm_pos, by simp [w₃]; norm_num [p₃],
    by simp only [w_m, w₃, pairVec_zero, pairVec_one, aheadPressure_one, behindPressure_one]
       linarith⟩
  have hsm3' : P.IsSimpleWave 1 w_m w₃' := ⟨hpm_pos, by simp [w₃']; norm_num [p₃'],
    by simp only [w_m, w₃', pairVec_zero, pairVec_one, aheadPressure_one, behindPressure_one]
       linarith⟩
  refine ⟨w₁, w₂, w₃, w₃', w_m,
    ⟨by simp [w₁]; norm_num [p₁], by simp [w₂, p₂], by simp [w₁, w₂]; norm_num [p₁, p₂],
      by simp [w₁, w₂]⟩, hs23, hs23',
    by rw [P.waveStrength_of_isSimpleWave hs23, P.waveStrength_of_isSimpleWave hs23']
       simp only [w₂, w₃, w₃', pairVec_zero, aheadPressure_one, behindPressure_one]; linarith,
    hs1m, hsm3, hsm3',
    by rw [P.waveStrength_of_isSimpleWave hsm3]; simpa [w_m, w₃] using sub_pos.mpr hpm_lt_3,
    by rw [P.waveStrength_of_isSimpleWave hsm3']
       simpa [w_m, w₃'] using sub_pos.mpr (hpm_lt_3.trans h3_lt_3'),
    by rw [P.waveStrength_of_isSimpleWave hs1m]; simpa [w₁, w_m] using sub_neg.mpr h1_lt_pm⟩

/-! ### Least-Squares Wave Speed and Preconditioned Residual Splitting -/

namespace IsentropicPressureLaw

variable (P : IsentropicPressureLaw)

/-- First impedance integral $I_1(p_a, p_b) := \int_{p_a}^{p_b} \frac{dp}{c(p)}$. -/
@[expose] noncomputable def impIntegral1 (p_a p_b : ℝ) : ℝ := ∫ p in p_a..p_b, 1 / P.impedance p

theorem impIntegral1_def (p_a p_b : ℝ) :
    P.impIntegral1 p_a p_b = ∫ p in p_a..p_b, 1 / P.impedance p := by rfl

/-- Second impedance integral $I_2(p_a, p_b) := \int_{p_a}^{p_b} \frac{dp}{c(p)^2}$. -/
@[expose] noncomputable def impIntegral2 (p_a p_b : ℝ) : ℝ := ∫ p in p_a..p_b, 1 / P.impedance p ^ 2

theorem impIntegral2_def (p_a p_b : ℝ) :
    P.impIntegral2 p_a p_b = ∫ p in p_a..p_b, 1 / P.impedance p ^ 2 := by rfl

/-- Cauchy–Schwarz ratio $\beta(p_a, p_b) := I_1(p_a, p_b)^2 / ((p_b - p_a) I_2(p_a, p_b))$. -/
@[expose] noncomputable def residualBeta (p_a p_b : ℝ) : ℝ :=
  P.impIntegral1 p_a p_b ^ 2 / ((p_b - p_a) * P.impIntegral2 p_a p_b)

theorem residualBeta_def (p_a p_b : ℝ) :
    P.residualBeta p_a p_b =
      P.impIntegral1 p_a p_b ^ 2 / ((p_b - p_a) * P.impIntegral2 p_a p_b) := by rfl

/-- Least-squares jump speed $a_*(p_a, p_b) = \pm \frac{\beta + 1}{2 \langle 1/c \rangle}$
for a simple wave of family `k` between ahead pressure `p_a` and behind pressure `p_b`. -/
@[expose] noncomputable def leastSquaresSpeed (k : Fin 2) (p_a p_b : ℝ) : ℝ :=
  (if k = 0 then (-1 : ℝ) else 1) *
    ((P.residualBeta p_a p_b + 1) / (2 * (P.impIntegral1 p_a p_b / (p_b - p_a))))

theorem leastSquaresSpeed_def (k : Fin 2) (p_a p_b : ℝ) :
    P.leastSquaresSpeed k p_a p_b =
      (if k = 0 then (-1 : ℝ) else 1) *
        ((P.residualBeta p_a p_b + 1) / (2 * (P.impIntegral1 p_a p_b / (p_b - p_a)))) := by rfl

/-- Preconditioned vector residual $R_*(p_a, p_b) = \frac{p_b - p_a}{2}(\beta - 1)(\pm 1, -1)^\top$
for a simple wave of family `k` between ahead pressure `p_a` and behind pressure `p_b`. -/
@[expose] noncomputable def precondResidualVec (k : Fin 2) (p_a p_b : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((p_b - p_a) * (P.residualBeta p_a p_b - 1) / 2) • pairVec (if k = 0 then -1 else 1) (-1)

theorem precondResidualVec_def (k : Fin 2) (p_a p_b : ℝ) :
    P.precondResidualVec k p_a p_b =
      ((p_b - p_a) * (P.residualBeta p_a p_b - 1) / 2) •
        pairVec (if k = 0 then -1 else 1) (-1) := by rfl

/-- Signed scalar residual $r_*(p_a, p_b) := \frac{1}{\sqrt{2}}(p_b - p_a)(\beta(p_a, p_b) - 1)$. -/
@[expose] noncomputable def scalarResidual (p_a p_b : ℝ) : ℝ :=
  (1 / Real.sqrt 2) * ((p_b - p_a) * (P.residualBeta p_a p_b - 1))

theorem scalarResidual_def (p_a p_b : ℝ) :
    P.scalarResidual p_a p_b =
      (1 / Real.sqrt 2) * ((p_b - p_a) * (P.residualBeta p_a p_b - 1)) := by rfl

/-- Preconditioned Rankine–Hugoniot jump residual $A([f] - a [q])$ of `isentropicConservationLaw P`
across states `w_l, w_r` at candidate jump speed `a`, with diagonal preconditioner
$A = \mathrm{diag}(\langle 1/c \rangle / \langle 1/c^2 \rangle, 1)$. -/
@[expose] noncomputable def precondJumpResidual (w_l w_r : EuclideanSpace ℝ (Fin 2)) (a : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let raw := (isentropicConservationLaw P).flux w_r - (isentropicConservationLaw P).flux w_l -
    a • ((isentropicConservationLaw P).conserved w_r -
      (isentropicConservationLaw P).conserved w_l)
  pairVec ((P.impIntegral1 (w_l 0) (w_r 0) / P.impIntegral2 (w_l 0) (w_r 0)) * raw 0) (raw 1)

/-- Evaluation of `impIntegral1` as Riemann-coordinate difference $z(p_b) - z(p_a)$. -/
theorem impIntegral1_eq_riemannCoord_sub {p_a p_b : ℝ} (hpa : 0 < p_a) (hpb : 0 < p_b) :
    P.impIntegral1 p_a p_b = P.riemannCoord p_b - P.riemannCoord p_a :=
  (P.riemannCoord_sub_eq_integral hpa hpb).symm

/-- Evaluation of `impIntegral2` as specific-volume difference $v(p_a) - v(p_b)$. -/
theorem impIntegral2_eq_specVol_sub {p_a p_b : ℝ} (hpa : 0 < p_a) (hpb : 0 < p_b) :
    P.impIntegral2 p_a p_b = P.specVol p_a - P.specVol p_b :=
  (P.specVol_sub_eq_integral hpa hpb).symm

private lemma impIntegral1_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    P.impIntegral1 x y ≠ 0 := by
  rw [P.impIntegral1_eq_riemannCoord_sub hx hy]
  exact hxy.lt_or_gt.elim (fun h ↦ (sub_pos.mpr (P.strictMonoOn_riemannCoord hx hy h)).ne')
    (fun h ↦ (sub_neg.mpr (P.strictMonoOn_riemannCoord hy hx h)).ne)

private lemma impIntegral2_ne_zero {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    P.impIntegral2 x y ≠ 0 := by
  rw [P.impIntegral2_eq_specVol_sub hx hy]
  exact hxy.lt_or_gt.elim (fun h ↦ (sub_pos.mpr (P.strictAntiOn_specVol hx hy h)).ne')
    (fun h ↦ (sub_neg.mpr (P.strictAntiOn_specVol hy hx h)).ne)

/-- Symmetry $\beta(p_b, p_a) = \beta(p_a, p_b)$ on $(0, \infty)$. -/
theorem residualBeta_comm {p_a p_b : ℝ} (hpa : 0 < p_a) (hpb : 0 < p_b) :
    P.residualBeta p_b p_a = P.residualBeta p_a p_b := by
  rw [residualBeta, residualBeta, P.impIntegral1_eq_riemannCoord_sub hpb hpa,
    P.impIntegral1_eq_riemannCoord_sub hpa hpb, P.impIntegral2_eq_specVol_sub hpb hpa,
    P.impIntegral2_eq_specVol_sub hpa hpb]; congr 1 <;> ring

private lemma precondJumpResidual_of_isSimpleWave {k : Fin 2}
    {w_l w_r : EuclideanSpace ℝ (Fin 2)} (hs : P.IsSimpleWave k w_l w_r) (hne : w_l 0 ≠ w_r 0)
    (a : ℝ) :
    let s : ℝ := if k = 0 then -1 else 1
    P.precondJumpResidual w_l w_r a =
      pairVec ((w_r 0 - w_l 0) * s * P.residualBeta (w_l 0) (w_r 0) -
          a * P.impIntegral1 (w_l 0) (w_r 0))
        ((w_r 0 - w_l 0) - a * s * P.impIntegral1 (w_l 0) (w_r 0)) := by
  intro s; have hl := hs.1; have hr := hs.2.1; have hu := hs.2.2
  have hi2 := P.impIntegral2_ne_zero hl hr hne; have hdp := sub_ne_zero.mpr hne.symm
  have h1 := P.impIntegral1_eq_riemannCoord_sub hl hr
  have h2 := P.impIntegral2_eq_specVol_sub hl hr
  have hu_eq : w_r 1 - w_l 1 = s * P.impIntegral1 (w_l 0) (w_r 0) := by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, aheadPressure_zero,
      behindPressure_zero, aheadPressure_one, behindPressure_one, ↓reduceIte, one_ne_zero, s]
      at hu ⊢ <;> linarith
  have h2' : P.specVol (w_l 0) = P.specVol (w_r 0) + P.impIntegral2 (w_l 0) (w_r 0) := by linarith
  rw [PiLp.ext_iff]; intro i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, precondJumpResidual, residualBeta,
      flux_isentropicConservationLaw, conserved_isentropicConservationLaw, pairVec_zero,
      pairVec_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · rw [hu_eq, h2']; field_simp; ring
  · rw [hu_eq]; ring

/-- Across any non-trivial simple wave `P.IsSimpleWave k w_l w_r`, evaluating `precondJumpResidual`
at `leastSquaresSpeed` yields `(if k = 0 then 1 else -1) • precondResidualVec`. -/
theorem precondJumpResidual_leastSquaresSpeed {k : Fin 2} {w_l w_r : EuclideanSpace ℝ (Fin 2)}
    (hs : P.IsSimpleWave k w_l w_r) (hne : w_l 0 ≠ w_r 0) :
    P.precondJumpResidual w_l w_r
      (P.leastSquaresSpeed k (aheadPressure k w_l w_r) (behindPressure k w_l w_r)) =
      (if k = 0 then (1 : ℝ) else -1) •
        P.precondResidualVec k (aheadPressure k w_l w_r) (behindPressure k w_l w_r) := by
  have hl := hs.1; have hr := hs.2.1; have hi1 := P.impIntegral1_ne_zero hl hr hne
  have hdp := sub_ne_zero.mpr hne.symm; have hdpr := sub_ne_zero.mpr hne
  have h1s : P.impIntegral1 (w_r 0) (w_l 0) = -P.impIntegral1 (w_l 0) (w_r 0) := by
    rw [P.impIntegral1_eq_riemannCoord_sub hr hl, P.impIntegral1_eq_riemannCoord_sub hl hr]; ring
  rw [P.precondJumpResidual_of_isSimpleWave hs hne, PiLp.ext_iff]; intro i
  fin_cases k <;> fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, leastSquaresSpeed, precondResidualVec,
      aheadPressure_zero, behindPressure_zero, aheadPressure_one, behindPressure_one, pairVec_zero,
      pairVec_one, PiLp.smul_apply, smul_eq_mul, ↓reduceIte, one_ne_zero]
  · field_simp; ring
  · field_simp; ring
  · rw [P.residualBeta_comm hl hr, h1s]; field_simp; ring
  · rw [P.residualBeta_comm hl hr, h1s]; field_simp; ring

/-- Exact least-squares optimality: across any non-trivial simple wave `P.IsSimpleWave k w_l w_r`,
`leastSquaresSpeed` uniquely minimizes `‖P.precondJumpResidual w_l w_r a‖` over all `a : ℝ`, with
minimum Euclidean norm equal to `‖P.precondResidualVec k p_a p_b‖`. -/
theorem leastSquaresSpeed_minimizes_precondJumpResidual {k : Fin 2}
    {w_l w_r : EuclideanSpace ℝ (Fin 2)} (hs : P.IsSimpleWave k w_l w_r) (hne : w_l 0 ≠ w_r 0)
    (a : ℝ) :
    let aStar := P.leastSquaresSpeed k (aheadPressure k w_l w_r) (behindPressure k w_l w_r)
    ‖P.precondJumpResidual w_l w_r aStar‖ =
        ‖P.precondResidualVec k (aheadPressure k w_l w_r) (behindPressure k w_l w_r)‖ ∧
      ‖P.precondJumpResidual w_l w_r aStar‖ ≤ ‖P.precondJumpResidual w_l w_r a‖ ∧
      (‖P.precondJumpResidual w_l w_r a‖ = ‖P.precondJumpResidual w_l w_r aStar‖ ↔ a = aStar) := by
  intro aStar; have heq := P.precondJumpResidual_leastSquaresSpeed hs hne
  have hnorm_star : ‖P.precondJumpResidual w_l w_r aStar‖ =
      ‖P.precondResidualVec k (aheadPressure k w_l w_r) (behindPressure k w_l w_r)‖ := by
    change ‖P.precondJumpResidual w_l w_r (P.leastSquaresSpeed k _ _)‖ = _
    rw [heq, norm_smul]; fin_cases k <;> simp
  have hi1 := P.impIntegral1_ne_zero hs.1 hs.2.1 hne
  have hdiff : P.precondJumpResidual w_l w_r a - P.precondJumpResidual w_l w_r aStar =
      (-(a - aStar) * P.impIntegral1 (w_l 0) (w_r 0)) •
        pairVec 1 (if k = 0 then -1 else 1) := by
    rw [P.precondJumpResidual_of_isSimpleWave hs hne a,
      P.precondJumpResidual_of_isSimpleWave hs hne aStar, PiLp.ext_iff]
    intro i; fin_cases k <;> fin_cases i <;> simp [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
  have hortho : ⟪P.precondJumpResidual w_l w_r aStar,
      P.precondJumpResidual w_l w_r a - P.precondJumpResidual w_l w_r aStar⟫_ℝ = 0 := by
    rw [hdiff]; change ⟪P.precondJumpResidual w_l w_r (P.leastSquaresSpeed k _ _), _⟫_ℝ = 0
    rw [heq, precondResidualVec, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      inner_pairVec]; fin_cases k <;> simp
  have hsq_decomp : ‖P.precondJumpResidual w_l w_r a‖ ^ 2 -
      ‖P.precondJumpResidual w_l w_r aStar‖ ^ 2 =
      2 * P.impIntegral1 (w_l 0) (w_r 0) ^ 2 * (a - aStar) ^ 2 := by
    have hadd : P.precondJumpResidual w_l w_r a = P.precondJumpResidual w_l w_r aStar +
        (P.precondJumpResidual w_l w_r a - P.precondJumpResidual w_l w_r aStar) := by abel
    have hpyth : ‖P.precondJumpResidual w_l w_r a‖ ^ 2 =
        ‖P.precondJumpResidual w_l w_r aStar‖ ^ 2 +
          ‖P.precondJumpResidual w_l w_r a - P.precondJumpResidual w_l w_r aStar‖ ^ 2 := by
      nth_rw 1 [hadd]; rw [norm_add_sq_real, hortho]; ring
    rw [hpyth, hdiff, norm_smul, Real.norm_eq_abs, norm_pairVec, mul_pow, sq_abs]
    have hv : (1 : ℝ) ^ 2 + (if k = 0 then (-1 : ℝ) else 1) ^ 2 = 2 := by fin_cases k <;> norm_num
    rw [hv, Real.sq_sqrt zero_lt_two.le]; ring
  have hge : ‖P.precondJumpResidual w_l w_r aStar‖ ^ 2 ≤
      ‖P.precondJumpResidual w_l w_r a‖ ^ 2 := by
    nlinarith [hsq_decomp, sq_nonneg (P.impIntegral1 (w_l 0) (w_r 0) * (a - aStar))]
  have hle_norm : ‖P.precondJumpResidual w_l w_r aStar‖ ≤ ‖P.precondJumpResidual w_l w_r a‖ := by
    nlinarith [hge, norm_nonneg (P.precondJumpResidual w_l w_r aStar),
      norm_nonneg (P.precondJumpResidual w_l w_r a)]
  refine ⟨hnorm_star, hle_norm, ⟨fun heq_n ↦ ?_, fun h ↦ by rw [h]⟩⟩
  rw [heq_n, sub_self] at hsq_decomp
  have h0 : (a - aStar) ^ 2 = 0 := by
    nlinarith [hsq_decomp, sq_nonneg (a - aStar), mul_pos zero_lt_two (sq_pos_of_ne_zero hi1)]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- Euclidean norm of the preconditioned vector residual equals the absolute signed scalar
residual: $\|R_*(p_a, p_b)\| = |r_*(p_a, p_b)|$. -/
theorem norm_precondResidualVec (k : Fin 2) (p_a p_b : ℝ) :
    ‖P.precondResidualVec k p_a p_b‖ = |P.scalarResidual p_a p_b| := by
  rw [precondResidualVec, norm_smul, Real.norm_eq_abs, norm_pairVec, scalarResidual, abs_mul,
    abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)), abs_div,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hv : (if k = 0 then (-1 : ℝ) else 1) ^ 2 + (-1 : ℝ) ^ 2 = 2 := by fin_cases k <;> norm_num
  rw [hv]; have hne := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp; rw [Real.sq_sqrt zero_lt_two.le]

/-- Strict bounds $0 < \beta(p_a, p_b) < 1$ for any distinct positive pressures $p_a \ne p_b$. -/
theorem residualBeta_pos_and_lt_one {p_a p_b : ℝ}
    (hpa : 0 < p_a) (hpb : 0 < p_b) (hne : p_a ≠ p_b) :
    0 < P.residualBeta p_a p_b ∧ P.residualBeta p_a p_b < 1 := by
  rw [residualBeta, P.impIntegral1_eq_riemannCoord_sub hpa hpb,
    P.impIntegral2_eq_specVol_sub hpa hpb]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hden := mul_pos (sub_pos.mpr hlt) (sub_pos.mpr (P.strictAntiOn_specVol hpa hpb hlt))
    have hnum := sq_pos_of_ne_zero (sub_ne_zero.mpr (P.strictMonoOn_riemannCoord hpa hpb hlt).ne')
    exact ⟨div_pos hnum hden,
      (div_lt_one hden).mpr (P.sq_riemannCoord_sub_lt_mul_specVol_sub hpa hlt)⟩
  · have hden := mul_pos_of_neg_of_neg (sub_neg.mpr hgt)
      (sub_neg.mpr (P.strictAntiOn_specVol hpb hpa hgt))
    have hnum := sq_pos_of_ne_zero (sub_ne_zero.mpr (P.strictMonoOn_riemannCoord hpb hpa hgt).ne)
    have hsq := P.sq_riemannCoord_sub_lt_mul_specVol_sub hpb hgt
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by nlinarith)⟩

/-- Integral-ratio expression
$\sqrt{2}\,r_*(p_a, p_b) = I_1(p_a, p_b)^2 / I_2(p_a, p_b) + p_a - p_b$ for $p_a \ne p_b$. -/
theorem sqrt_two_mul_scalarResidual {p_a p_b : ℝ}
    (hpa : 0 < p_a) (hpb : 0 < p_b) (hne : p_a ≠ p_b) :
    Real.sqrt 2 * P.scalarResidual p_a p_b =
      P.impIntegral1 p_a p_b ^ 2 / P.impIntegral2 p_a p_b + p_a - p_b := by
  rw [scalarResidual, residualBeta]
  have hsq := (Real.sqrt_pos.mpr zero_lt_two).ne'; have hdp := sub_ne_zero.mpr hne.symm
  have hi2 := P.impIntegral2_ne_zero hpa hpb hne; field_simp; ring

/-- Exact algebraic splitting identity for the signed scalar residual:
$\sqrt{2}(r_*(p_a, p_m) + r_*(p_m, p_b) - r_*(p_a, p_b)) =
\frac{(I_1(p_a, p_m) I_2(p_m, p_b) - I_1(p_m, p_b) I_2(p_a, p_m))^2}
{I_2(p_a, p_m) I_2(p_m, p_b) (I_2(p_a, p_m) + I_2(p_m, p_b))}$. -/
theorem sqrt_two_mul_scalarResidual_split_sub {p_a p_m p_b : ℝ}
    (hpa : 0 < p_a) (hpm : 0 < p_m) (hpb : 0 < p_b)
    (ham : p_a ≠ p_m) (hmb : p_m ≠ p_b) (hab : p_a ≠ p_b) :
    Real.sqrt 2 * (P.scalarResidual p_a p_m + P.scalarResidual p_m p_b - P.scalarResidual p_a p_b) =
      (P.impIntegral1 p_a p_m * P.impIntegral2 p_m p_b -
          P.impIntegral1 p_m p_b * P.impIntegral2 p_a p_m) ^ 2 /
        (P.impIntegral2 p_a p_m * P.impIntegral2 p_m p_b *
          (P.impIntegral2 p_a p_m + P.impIntegral2 p_m p_b)) := by
  have h1 : P.impIntegral1 p_a p_b = P.impIntegral1 p_a p_m + P.impIntegral1 p_m p_b := by
    rw [P.impIntegral1_eq_riemannCoord_sub hpa hpb, P.impIntegral1_eq_riemannCoord_sub hpa hpm,
      P.impIntegral1_eq_riemannCoord_sub hpm hpb]; ring
  have h2 : P.impIntegral2 p_a p_b = P.impIntegral2 p_a p_m + P.impIntegral2 p_m p_b := by
    rw [P.impIntegral2_eq_specVol_sub hpa hpb, P.impIntegral2_eq_specVol_sub hpa hpm,
      P.impIntegral2_eq_specVol_sub hpm hpb]; ring
  have hi2_am := P.impIntegral2_ne_zero hpa hpm ham
  have hi2_mb := P.impIntegral2_ne_zero hpm hpb hmb
  have hi2_ab := h2 ▸ P.impIntegral2_ne_zero hpa hpb hab
  calc Real.sqrt 2 * (P.scalarResidual p_a p_m + P.scalarResidual p_m p_b -
          P.scalarResidual p_a p_b)
      = Real.sqrt 2 * P.scalarResidual p_a p_m + Real.sqrt 2 * P.scalarResidual p_m p_b -
          Real.sqrt 2 * P.scalarResidual p_a p_b := by ring
    _ = P.impIntegral1 p_a p_m ^ 2 / P.impIntegral2 p_a p_m +
          P.impIntegral1 p_m p_b ^ 2 / P.impIntegral2 p_m p_b -
          (P.impIntegral1 p_a p_m + P.impIntegral1 p_m p_b) ^ 2 /
            (P.impIntegral2 p_a p_m + P.impIntegral2 p_m p_b) := by
        rw [P.sqrt_two_mul_scalarResidual hpa hpm ham, P.sqrt_two_mul_scalarResidual hpm hpb hmb,
          P.sqrt_two_mul_scalarResidual hpa hpb hab, h1, h2]; ring
    _ = _ := by field_simp; ring

private lemma impIntegral_ratio_lt {p₁ p₂ p₃ : ℝ} (hp1 : 0 < p₁) (h12 : p₁ < p₂) (h23 : p₂ < p₃) :
    P.impIntegral1 p₁ p₂ * P.impIntegral2 p₂ p₃ < P.impIntegral1 p₂ p₃ * P.impIntegral2 p₁ p₂ := by
  have hp2 := hp1.trans h12; have hp3 := hp2.trans h23
  have hsub1 : Icc p₁ p₂ ⊆ Ioi 0 := fun _ hq ↦ hp1.trans_le hq.1
  have hsub2 : Icc p₂ p₃ ⊆ Ioi 0 := fun _ hq ↦ hp2.trans_le hq.1
  have hc1_1 := P.continuousOn_one_div_impedance hsub1
  have hc2_1 := P.continuousOn_one_div_sq_impedance hsub1
  have hc1_2 := P.continuousOn_one_div_impedance hsub2
  have hc2_2 := P.continuousOn_one_div_sq_impedance hsub2
  have hleft : P.impIntegral1 p₁ p₂ < P.impedance p₂ * P.impIntegral2 p₁ p₂ := by
    have hpos : 0 < ∫ q in p₁..p₂,
        (P.impedance p₂ * (1 / P.impedance q ^ 2) - 1 / P.impedance q) := by
      refine intervalIntegral.integral_pos h12 ((continuousOn_const.mul hc2_1).sub hc1_1)
        (fun _ hq ↦ ?_) ⟨p₁, left_mem_Icc.mpr h12.le, ?_⟩
      · have hq0 := hp1.trans hq.1; have hcq := P.impedance_pos hq0
        have hle := P.strictMonoOn_impedance.monotoneOn hq0 hp2 hq.2
        rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_div_iff₀ hcq (sq_pos_of_pos hcq)]
        nlinarith
      · have hcq := P.impedance_pos hp1; have hlt := P.strictMonoOn_impedance hp1 hp2 h12
        rw [sub_pos, ← mul_div_assoc, mul_one, div_lt_div_iff₀ hcq (sq_pos_of_pos hcq)]; nlinarith
    have hi1 : IntervalIntegrable _ volume p₁ p₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h12.le).mpr hc1_1.integrableOn_Icc
    have hi2 : IntervalIntegrable _ volume p₁ p₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h12.le).mpr hc2_1.integrableOn_Icc
    rw [integral_sub (hi2.const_mul _) hi1, intervalIntegral.integral_const_mul] at hpos
    exact sub_pos.mp hpos
  have hright : P.impedance p₂ * P.impIntegral2 p₂ p₃ < P.impIntegral1 p₂ p₃ := by
    have hpos : 0 < ∫ q in p₂..p₃,
        (1 / P.impedance q - P.impedance p₂ * (1 / P.impedance q ^ 2)) := by
      refine intervalIntegral.integral_pos h23 (hc1_2.sub (continuousOn_const.mul hc2_2))
        (fun _ hq ↦ ?_) ⟨p₃, right_mem_Icc.mpr h23.le, ?_⟩
      · have hq0 := hp2.trans hq.1; have hcq := P.impedance_pos hq0
        have hlt := P.strictMonoOn_impedance hp2 hq0 hq.1
        rw [sub_nonneg, ← mul_div_assoc, mul_one, div_le_div_iff₀ (sq_pos_of_pos hcq) hcq]
        nlinarith
      · have hcq := P.impedance_pos hp3; have hlt := P.strictMonoOn_impedance hp2 hp3 h23
        rw [sub_pos, ← mul_div_assoc, mul_one, div_lt_div_iff₀ (sq_pos_of_pos hcq) hcq]; nlinarith
    have hi1 : IntervalIntegrable _ volume p₂ p₃ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h23.le).mpr hc1_2.integrableOn_Icc
    have hi2 : IntervalIntegrable _ volume p₂ p₃ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h23.le).mpr hc2_2.integrableOn_Icc
    rw [integral_sub hi1 (hi2.const_mul _), intervalIntegral.integral_const_mul] at hpos
    exact sub_pos.mp hpos
  have hi2_12 : 0 < P.impIntegral2 p₁ p₂ :=
    (P.impIntegral2_eq_specVol_sub hp1 hp2).symm ▸ sub_pos.mpr (P.strictAntiOn_specVol hp1 hp2 h12)
  have hi2_23 : 0 < P.impIntegral2 p₂ p₃ :=
    (P.impIntegral2_eq_specVol_sub hp2 hp3).symm ▸ sub_pos.mpr (P.strictAntiOn_specVol hp2 hp3 h23)
  nlinarith [mul_lt_mul_of_pos_right hleft hi2_23, mul_lt_mul_of_pos_right hright hi2_12]

private lemma abs_scalarResidual_add_lt_of_lt {p_a p_m p_b : ℝ}
    (hpa : 0 < p_a) (hpm : 0 < p_m) (hpb : 0 < p_b) (ham : p_a < p_m) (hmb : p_m < p_b) :
    |P.scalarResidual p_a p_m + P.scalarResidual p_m p_b| < |P.scalarResidual p_a p_b| ∧
      |P.scalarResidual p_a p_m| + |P.scalarResidual p_m p_b| =
        |P.scalarResidual p_a p_m + P.scalarResidual p_m p_b| := by
  have hab := ham.trans hmb; have hsq2 := Real.sqrt_pos.mpr zero_lt_two
  have hsplit := P.sqrt_two_mul_scalarResidual_split_sub hpa hpm hpb ham.ne hmb.ne hab.ne
  have hi2_am : 0 < P.impIntegral2 p_a p_m :=
    (P.impIntegral2_eq_specVol_sub hpa hpm).symm ▸ sub_pos.mpr (P.strictAntiOn_specVol hpa hpm ham)
  have hi2_mb : 0 < P.impIntegral2 p_m p_b :=
    (P.impIntegral2_eq_specVol_sub hpm hpb).symm ▸ sub_pos.mpr (P.strictAntiOn_specVol hpm hpb hmb)
  have hnum_pos := sq_pos_of_ne_zero (sub_ne_zero.mpr (P.impIntegral_ratio_lt hpa ham hmb).ne)
  have hΔ_pos : 0 < P.scalarResidual p_a p_m + P.scalarResidual p_m p_b -
      P.scalarResidual p_a p_b := by
    have hpos := div_pos hnum_pos (mul_pos (mul_pos hi2_am hi2_mb) (add_pos hi2_am hi2_mb))
    rw [← hsplit] at hpos; nlinarith
  have hneg {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) : P.scalarResidual x y < 0 :=
    mul_neg_of_pos_of_neg (one_div_pos.mpr hsq2) (mul_neg_of_pos_of_neg (sub_pos.mpr hxy)
      (sub_neg.mpr (P.residualBeta_pos_and_lt_one hx hy hxy.ne).2))
  have h1 := hneg hpa hpm ham; have h2 := hneg hpm hpb hmb; have h3 := hneg hpa hpb hab
  rw [abs_of_neg (add_neg h1 h2), abs_of_neg h3, abs_of_neg h1, abs_of_neg h2]
  exact ⟨by linarith, by ring⟩

/-- Strict decrease of the absolute signed scalar residual under splitting a monotone simple wave
(either compression $p_a < p_m < p_b$ or rarefaction $p_b < p_m < p_a$). -/
theorem abs_scalarResidual_add_lt {p_a p_m p_b : ℝ} (hpa : 0 < p_a) (hpm : 0 < p_m) (hpb : 0 < p_b)
    (hmid : (p_a < p_m ∧ p_m < p_b) ∨ (p_b < p_m ∧ p_m < p_a)) :
    |P.scalarResidual p_a p_m + P.scalarResidual p_m p_b| < |P.scalarResidual p_a p_b| ∧
      |P.scalarResidual p_a p_m| + |P.scalarResidual p_m p_b| =
        |P.scalarResidual p_a p_m + P.scalarResidual p_m p_b| := by
  rcases hmid with ⟨ham, hmb⟩ | ⟨hbm, hma⟩
  · exact P.abs_scalarResidual_add_lt_of_lt hpa hpm hpb ham hmb
  · have hswap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
        P.scalarResidual x y = -P.scalarResidual y x := by
      rw [scalarResidual, scalarResidual, P.residualBeta_comm hx hy]; ring
    have ⟨h1, h2⟩ := P.abs_scalarResidual_add_lt_of_lt hpb hpm hpa hbm hma
    rw [hswap hpa hpm, hswap hpm hpb, hswap hpa hpb, abs_neg, abs_neg, abs_neg,
      show -P.scalarResidual p_m p_a + -P.scalarResidual p_b p_m =
        -(P.scalarResidual p_b p_m + P.scalarResidual p_m p_a) by ring, abs_neg]
    exact ⟨h1, by linarith⟩

/-- Strict decrease of total preconditioned vector residual norm under binary splitting of a
monotone simple wave. -/
theorem norm_precondResidualVec_add_lt (k : Fin 2) {p_a p_m p_b : ℝ}
    (hpa : 0 < p_a) (hpm : 0 < p_m) (hpb : 0 < p_b)
    (hmid : (p_a < p_m ∧ p_m < p_b) ∨ (p_b < p_m ∧ p_m < p_a)) :
    ‖P.precondResidualVec k p_a p_m‖ + ‖P.precondResidualVec k p_m p_b‖ <
      ‖P.precondResidualVec k p_a p_b‖ := by
  rw [P.norm_precondResidualVec, P.norm_precondResidualVec, P.norm_precondResidualVec]
  have h := P.abs_scalarResidual_add_lt hpa hpm hpb hmid; linarith [h.1, h.2]

/-- Inductive strict decrease of the total preconditioned residual norm under any strictly monotone
partition $p_0, p_1, \dots, p_{n+2}$ of a simple wave into $n + 2 \ge 2$ sub-waves. -/
theorem sum_norm_precondResidualVec_lt (k : Fin 2) :
    ∀ (n : ℕ) (p : Fin (n + 3) → ℝ), (∀ i, 0 < p i) →
      (StrictMono p ∨ StrictAnti p) →
      ∑ i : Fin (n + 2), ‖P.precondResidualVec k (p i.castSucc) (p i.succ)‖ <
        ‖P.precondResidualVec k (p 0) (p (Fin.last (n + 2)))‖
  | 0, p, hpos, hmon => by
    rw [Fin.sum_univ_two]
    exact P.norm_precondResidualVec_add_lt k (hpos 0) (hpos 1) (hpos 2)
      (hmon.elim (fun h ↦ Or.inl ⟨h (by decide), h (by decide)⟩)
        (fun h ↦ Or.inr ⟨h (by decide), h (by decide)⟩))
  | n + 1, p, hpos, hmon => by
    rw [Fin.sum_univ_castSucc]
    let q : Fin (n + 3) → ℝ := fun i ↦ p i.castSucc
    have ih := sum_norm_precondResidualVec_lt k n q (fun i ↦ hpos i.castSucc)
      (hmon.elim (fun h ↦ Or.inl fun _ _ hij ↦ h (Fin.castSucc_lt_castSucc_iff.mpr hij))
        (fun h ↦ Or.inr fun _ _ hij ↦ h (Fin.castSucc_lt_castSucc_iff.mpr hij)))
    have h0m : (0 : Fin (n + 4)) < (Fin.last (n + 2)).castSucc :=
      Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff])
    have hml : (Fin.last (n + 2)).castSucc < Fin.last (n + 3) := Fin.castSucc_lt_last _
    have hmid : (p 0 < p (Fin.last (n + 2)).castSucc ∧
        p (Fin.last (n + 2)).castSucc < p (Fin.last (n + 3))) ∨
        (p (Fin.last (n + 3)) < p (Fin.last (n + 2)).castSucc ∧
        p (Fin.last (n + 2)).castSucc < p 0) :=
      hmon.elim (fun h ↦ Or.inl ⟨h h0m, h hml⟩) (fun h ↦ Or.inr ⟨h hml, h h0m⟩)
    have hstep := P.norm_precondResidualVec_add_lt k (hpos 0)
      (hpos (Fin.last (n + 2)).castSucc) (hpos (Fin.last (n + 3))) hmid
    have hsum_eq : ∑ x : Fin (n + 2),
        ‖P.precondResidualVec k (p x.castSucc.castSucc) (p x.castSucc.succ)‖ =
        ∑ x : Fin (n + 2), ‖P.precondResidualVec k (q x.castSucc) (q x.succ)‖ :=
      Finset.sum_congr rfl fun x _ ↦ by
        have hx : x.castSucc.succ = x.succ.castSucc := by ext; simp
        dsimp only [q]; rw [hx]
    have hq0 : q 0 = p 0 := by simp [q]
    have hql : q (Fin.last (n + 2)) = p (Fin.last (n + 2)).castSucc := rfl
    have hlast : (Fin.last (n + 2)).succ = Fin.last (n + 3) := by ext; simp
    rw [hq0, hql] at ih
    exact (hsum_eq ▸ add_lt_add_of_lt_of_le ih le_rfl).trans (hlast.symm ▸ hstep)

/-- Splitting any monotone simple wave `(w 0, w (Fin.last (n + 2)))` into a chain of $n + 2 \ge 2$
simple waves `(w i.castSucc, w i.succ)` approximated at their least-squares speeds strictly
decreases the total Euclidean norm of `precondJumpResidual`. -/
theorem sum_norm_precondJumpResidual_lt_of_isSimpleWave (k : Fin 2) (n : ℕ)
    (w : Fin (n + 3) → EuclideanSpace ℝ (Fin 2))
    (hw : ∀ i : Fin (n + 2), P.IsSimpleWave k (w i.castSucc) (w i.succ))
    (hmon : StrictMono (fun i ↦ w i 0) ∨ StrictAnti (fun i ↦ w i 0)) :
    P.IsSimpleWave k (w 0) (w (Fin.last (n + 2))) ∧
      ∑ i : Fin (n + 2),
        ‖P.precondJumpResidual (w i.castSucc) (w i.succ)
          (P.leastSquaresSpeed k (aheadPressure k (w i.castSucc) (w i.succ))
            (behindPressure k (w i.castSucc) (w i.succ)))‖ <
        ‖P.precondJumpResidual (w 0) (w (Fin.last (n + 2)))
          (P.leastSquaresSpeed k (aheadPressure k (w 0) (w (Fin.last (n + 2))))
            (behindPressure k (w 0) (w (Fin.last (n + 2)))))‖ := by
  have hpos : ∀ i : Fin (n + 3), 0 < w i 0 := fun i ↦ by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact (hw 0).1
    · exact (hw j).2.1
  have hrinv : ∀ m : Fin (n + 3), P.riemannInv k (w m) = P.riemannInv k (w 0) := by
    intro m; induction m using Fin.induction with
    | zero => rfl
    | succ j ih =>
      exact (((P.isSimpleWave_iff_riemannInv_eq k _ _).mp (hw j)).2.2).trans ih
  have htot : P.IsSimpleWave k (w 0) (w (Fin.last (n + 2))) :=
    (P.isSimpleWave_iff_riemannInv_eq k _ _).mpr ⟨hpos 0, hpos _, hrinv _⟩
  have hne_step (i : Fin (n + 2)) : w i.castSucc 0 ≠ w i.succ 0 :=
    hmon.elim (fun h ↦ (h Fin.castSucc_lt_succ).ne) (fun h ↦ (h Fin.castSucc_lt_succ).ne')
  have h0_lt_last : (0 : Fin (n + 3)) < Fin.last (n + 2) :=
    Fin.pos_iff_ne_zero.mpr (by simp [Fin.ext_iff])
  have hne_tot : w 0 0 ≠ w (Fin.last (n + 2)) 0 :=
    hmon.elim (fun h ↦ (h h0_lt_last).ne) (fun h ↦ (h h0_lt_last).ne')
  refine ⟨htot, ?_⟩
  rw [(P.leastSquaresSpeed_minimizes_precondJumpResidual htot hne_tot 0).1]
  have hsum : ∑ i : Fin (n + 2),
      ‖P.precondJumpResidual (w i.castSucc) (w i.succ)
        (P.leastSquaresSpeed k (aheadPressure k (w i.castSucc) (w i.succ))
          (behindPressure k (w i.castSucc) (w i.succ)))‖ =
      ∑ i : Fin (n + 2),
        ‖P.precondResidualVec k (aheadPressure k (w i.castSucc) (w i.succ))
          (behindPressure k (w i.castSucc) (w i.succ))‖ :=
    Finset.sum_congr rfl fun i _ ↦
      (P.leastSquaresSpeed_minimizes_precondJumpResidual (hw i) (hne_step i) 0).1
  rw [hsum]
  fin_cases k
  · simpa using P.sum_norm_precondResidualVec_lt 0 n (fun i ↦ w i 0) hpos hmon
  · simp only [Fin.mk_one, Fin.isValue, aheadPressure_one, behindPressure_one]
    have hswap (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
        ‖P.precondResidualVec 1 y x‖ = ‖P.precondResidualVec 1 x y‖ := by
      rw [P.norm_precondResidualVec, P.norm_precondResidualVec, scalarResidual, scalarResidual,
        P.residualBeta_comm hy hx, ← abs_neg]; congr 1; ring
    have hsum' : ∑ i : Fin (n + 2), ‖P.precondResidualVec 1 (w i.succ 0) (w i.castSucc 0)‖ =
        ∑ i : Fin (n + 2), ‖P.precondResidualVec 1 (w i.castSucc 0) (w i.succ 0)‖ :=
      Finset.sum_congr rfl fun i _ ↦ hswap _ _ (hpos i.castSucc) (hpos i.succ)
    rw [hsum', hswap _ _ (hpos 0) (hpos _)]
    exact P.sum_norm_precondResidualVec_lt 1 n (fun i ↦ w i 0) hpos hmon

end IsentropicPressureLaw

end Papers.arxiv_2411_09086
