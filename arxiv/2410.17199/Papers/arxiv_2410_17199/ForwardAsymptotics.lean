module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cyprien Tamekue, Ruiqi Chen, ShiNung Ching,
   "On the control of recurrent neural networks using constant inputs", arXiv:2410.17199 (v2),
   https://arxiv.org/abs/2410.17199, DOI: https://doi.org/10.1109/TAC.2025.3615934. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2410_17199.Defs
public import Papers.arxiv_2410_17199.FlowEstimates
public import Papers.arxiv_2410_17199.SecondDerivFlow
public import Papers.arxiv_2410_17199.LinearControl
public import Papers.arxiv_2410_17199.Representations
public import Papers.arxiv_2410_17199.ForwardExpansion
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Small-Time Forward Asymptotics and Explicit Nominal-State Synthesis

Uniform small-time estimates for `oneSubExpNegDivSelf`, `fderiv ℝ (net.flow T) x₀`, and the
implicit forward synthesis operator `forwardSynthOp` (`rmk:on big O`), the small-time control
expansion (`pro:control synthesis in small time 1`), uniform explicit endpoint error bounds, and
repaired explicit synthesis theorems (`thm:endpoint error of the forward nominal-state synthesis
control` and `thm:forward explicit nominal-state synthesis step function`), proved under standard
Lean axioms.

## Source correspondence

* `tamekue2024control.tex` (`arXiv:2410.17199v2`):
  * `\label{pro:control synthesis in small time 1}` (L503–516):
    `isBigO_forwardVarphi_sub_oneSubExp`, `isBigO_forwardVarphi_sub_ringInverse`,
    `isBigO_id_sub_forwardSynthOp_comp_forwardVarphi`,
    `isBigO_id_sub_forwardSynthOp_comp_forwardVarphi_ringInverse`.
  * `\label{rmk:on big O}` (L518–524): `norm_forwardSynthOp_le`, `isBigO_norm_forwardSynthOp`.
  * `\label{thm:endpoint error of the forward nominal-state synthesis control}` (L530–544):
    `norm_stateSol_sub_target_le_of_forwardExplicitRhs`,
    `isBigO_inputOp_sub_forwardExplicitRhs`, `isBigO_stateSol_sub_target_of_forwardExplicitRhs`,
    `isBigO_sq_stateSol_sub_target_of_forwardExplicitRhs`.
  * `\label{thm:forward explicit nominal-state synthesis step function}` (L599–616):
    `forwardStepExplicitRhs`, `isBigO_stepStateSol_sub_target_of_forwardStepExplicitRhs`,
    `isBigO_sq_stepStateSol_sub_target_of_forwardStepExplicitRhs`.

## Formalization Notes

* In `\label{pro:control synthesis in small time 1}` (`\label{eq:A_T and varphi_u}`, L513), the
  paper writes `Dφ_T(x⁰)⁻¹ exp(-T U_T(x⁰)) + O(T²)`. Since `(Id - exp(-T U_T))⁻¹ (exp(T U_T) - Id)
  = exp(T U_T)`, the true leading term is `Dφ_T(x⁰)⁻¹ exp(T U_T(x⁰))` with `+T U_T(x⁰)`.
* In `\label{ss:spectral norm of varphi_u(T)}` (L1288–1290), the intermediate claims `κ_u(T) =
  O(T⁴)` and `η_u(T) = η(T) + O(T⁴)` fail at order `T³` in general; `\label{eq:expansion of
  varphi_u}` still holds at `O(T³)` since both `φ_u(T)` (`norm_forwardVarphi_le`) and the main
  operator difference `(Id - exp(-T U_T)) U_T⁻¹ Dφ_T(x⁰) - (exp(T U_T) - Id) U_T⁻¹` are `O(T³)`.
* In `\label{thm:endpoint error of the forward nominal-state synthesis control}` (L530–544) and
  `\label{thm:forward explicit nominal-state synthesis step function}` (L599–616), fixed
  `x¹ ≠ x⁰` makes `B u_tilde` scale as `T⁻¹` and gives `Θ(T)` error for nonlinear drifts; under
  bounded `‖B (u T)‖` for `\label{eq:equation for u general}` and `O(T)` (resp. `O(τ)`) target
  shifts `‖x₁ T - φ_T(x₀)‖ ≤ C T` (resp. `‖x₁ τ - φ_T(x₀)‖ ≤ C τ`) for
  `\label{eq:endpoints error forward nominal-state synthesis control}` and
  `\label{eq:endpoints error forward nominal-state synthesis step function}`, the endpoint error
  is `O(T³)` (hence `O(T²)`) and `O(τ³)` (hence `O(τ²)`), respectively. -/

open Asymptotics Filter MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.L2Operator

public section

namespace Papers.arxiv_2410_17199

section OneSubExpNegDivSelfBounds

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  exact (sq_lt_sq₀ (Real.exp_nonneg _) (by norm_num)).mp hsq

/-- Global first-order remainder bound `‖oneSubExpNegDivSelf ℝ Z - 1‖ ≤ (‖Z‖ / 2) * exp ‖Z‖`. -/
theorem norm_oneSubExpNegDivSelf_sub_one_le_mul_exp (Z : A) :
    ‖oneSubExpNegDivSelf ℝ Z - 1‖ ≤ (‖Z‖ / 2) * Real.exp ‖Z‖ := by
  rw [oneSubExpNegDivSelf_eq_tsum, (summable_oneSubExpNegDivSelf Z).tsum_eq_zero_add]
  simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul,
    add_sub_cancel_left]
  have hexp : HasSum (fun n : ℕ ↦ (‖Z‖ / 2) * (‖Z‖ ^ n / (n.factorial : ℝ)))
      ((‖Z‖ / 2) * Real.exp ‖Z‖) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖Z‖).mul_left (‖Z‖ / 2)
  refine tsum_of_norm_bounded hexp fun n ↦ ?_
  have hnat : 2 * n.factorial ≤ (n + 2).factorial := by
    calc
      2 * n.factorial = 2 * 1 * n.factorial := by ring
      _ ≤ (n + 2) * (n + 1) * n.factorial := by gcongr <;> omega
      _ = (n + 2).factorial := by rw [Nat.factorial_succ, Nat.factorial_succ]; ring
  have hfact : (2 : ℝ) * (n.factorial : ℝ) ≤ ((n + 2).factorial : ℝ) := by exact_mod_cast hnat
  have hinv : ((n + 2).factorial : ℝ)⁻¹ ≤ (2 * (n.factorial : ℝ))⁻¹ :=
    inv_anti₀ (by positivity) hfact
  have hpow : ‖(-Z) ^ (n + 1)‖ ≤ ‖Z‖ ^ (n + 1) :=
    (norm_pow_le' (-Z) (Nat.succ_pos n)).trans_eq (by rw [norm_neg])
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (a := ((n + 2).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  refine (mul_le_mul hinv hpow (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ']
  ring

/-- On `‖Z‖ ≤ 1 / 2`, `oneSubExpNegDivSelf ℝ Z` stays within `‖Z‖` of `1`. -/
theorem norm_oneSubExpNegDivSelf_sub_one_le {Z : A} (hZ : ‖Z‖ ≤ 1 / 2) :
    ‖oneSubExpNegDivSelf ℝ Z - 1‖ ≤ ‖Z‖ := by
  refine (norm_oneSubExpNegDivSelf_sub_one_le_mul_exp Z).trans ?_
  have hexp : Real.exp ‖Z‖ ≤ 2 := (Real.exp_le_exp.mpr hZ).trans exp_half_lt_two.le
  calc
    (‖Z‖ / 2) * Real.exp ‖Z‖ ≤ (‖Z‖ / 2) * 2 :=
      mul_le_mul_of_nonneg_left hexp (div_nonneg (norm_nonneg Z) zero_le_two)
    _ = ‖Z‖ := by ring

/-- On `‖Z‖ ≤ 1 / 2`, `oneSubExpNegDivSelf ℝ Z` is invertible in `A`. -/
theorem isUnit_oneSubExpNegDivSelf_of_norm_le_half {Z : A} (hZ : ‖Z‖ ≤ 1 / 2) :
    IsUnit (oneSubExpNegDivSelf ℝ Z) := by
  have hlt : ‖1 - oneSubExpNegDivSelf ℝ Z‖ < 1 := by
    rw [norm_sub_rev]
    exact (norm_oneSubExpNegDivSelf_sub_one_le hZ).trans_lt (by linarith)
  exact sub_sub_self 1 (oneSubExpNegDivSelf ℝ Z) ▸ (Units.oneSub _ hlt).isUnit

/-- On `‖Z‖ ≤ 1 / 2`, `‖Ring.inverse (oneSubExpNegDivSelf ℝ Z)‖ ≤ 2 * ‖(1 : A)‖`. -/
theorem norm_ringInverse_oneSubExpNegDivSelf_le_mul_norm_one {Z : A} (hZ : ‖Z‖ ≤ 1 / 2) :
    ‖Ring.inverse (oneSubExpNegDivSelf ℝ Z)‖ ≤ 2 * ‖(1 : A)‖ := by
  let x := oneSubExpNegDivSelf ℝ Z
  let t := 1 - x
  let y := Ring.inverse x
  have hx : IsUnit x := isUnit_oneSubExpNegDivSelf_of_norm_le_half hZ
  have hxy : x * y = 1 := Ring.mul_inverse_cancel x hx
  have hy_eq : y = 1 + t * y := by
    calc
      y = 1 * y := (one_mul y).symm
      _ = (x + t) * y := by simp [t]
      _ = x * y + t * y := add_mul x t y
      _ = 1 + t * y := by rw [hxy]
  have ht : ‖t‖ ≤ 1 / 2 := by
    simpa only [t, norm_sub_rev] using (norm_oneSubExpNegDivSelf_sub_one_le hZ).trans hZ
  have hnorm : ‖y‖ ≤ ‖(1 : A)‖ + (1 / 2 : ℝ) * ‖y‖ := by
    calc
      ‖y‖ = ‖1 + t * y‖ := by conv_lhs => rw [hy_eq]
      _ ≤ ‖(1 : A)‖ + ‖t * y‖ := norm_add_le _ _
      _ ≤ ‖(1 : A)‖ + ‖t‖ * ‖y‖ := add_le_add le_rfl (norm_mul_le t y)
      _ ≤ ‖(1 : A)‖ + (1 / 2 : ℝ) * ‖y‖ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right ht (norm_nonneg y))
  linarith

/-- On `‖Z‖ ≤ 1 / 2` with `‖(1 : A)‖ ≤ 1`, `‖Ring.inverse (oneSubExpNegDivSelf ℝ Z)‖ ≤ 2`. -/
theorem norm_ringInverse_oneSubExpNegDivSelf_le_of_norm_one_le {Z : A} (h1 : ‖(1 : A)‖ ≤ 1)
    (hZ : ‖Z‖ ≤ 1 / 2) :
    ‖Ring.inverse (oneSubExpNegDivSelf ℝ Z)‖ ≤ 2 :=
  (norm_ringInverse_oneSubExpNegDivSelf_le_mul_norm_one hZ).trans (by linarith)

/-- On `‖Z‖ ≤ 1 / 2` in a `NormOneClass` ring, `‖Ring.inverse (oneSubExpNegDivSelf ℝ Z)‖ ≤ 2`. -/
theorem norm_ringInverse_oneSubExpNegDivSelf_le [NormOneClass A] {Z : A} (hZ : ‖Z‖ ≤ 1 / 2) :
    ‖Ring.inverse (oneSubExpNegDivSelf ℝ Z)‖ ≤ 2 :=
  norm_ringInverse_oneSubExpNegDivSelf_le_of_norm_one_le (by simp) hZ

/-- Global quadratic remainder bound for `oneSubExpNegDivSelf ℝ Z` around `1 - (1 / 2) • Z`. -/
theorem norm_oneSubExpNegDivSelf_sub_one_add_half_le_mul_exp (Z : A) :
    ‖oneSubExpNegDivSelf ℝ Z - (1 - (1 / 2 : ℝ) • Z)‖ ≤ ‖Z‖ ^ 2 * Real.exp ‖Z‖ := by
  have hsum := summable_oneSubExpNegDivSelf (𝕂 := ℝ) Z
  rw [oneSubExpNegDivSelf_eq_tsum, ← hsum.sum_add_tsum_nat_add 2]
  have hhead : (∑ i ∈ Finset.range 2, ((i + 1).factorial⁻¹ : ℝ) • (-Z) ^ i) =
      1 - (1 / 2 : ℝ) • Z := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [zero_add, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, one_smul,
      Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, pow_one, smul_neg]
    rw [one_div, sub_eq_add_neg]
  rw [hhead, add_sub_cancel_left]
  have hexp : HasSum (fun n : ℕ ↦ ‖Z‖ ^ 2 * (‖Z‖ ^ n / (n.factorial : ℝ)))
      (‖Z‖ ^ 2 * Real.exp ‖Z‖) := by
    simpa [Real.exp_eq_exp_ℝ] using
      (NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) ‖Z‖).mul_left (‖Z‖ ^ 2)
  refine tsum_of_norm_bounded hexp fun n ↦ ?_
  have hfact : (n.factorial : ℝ) ≤ ((n + 2 + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (by omega)
  have hinv : ((n + 2 + 1).factorial : ℝ)⁻¹ ≤ (n.factorial : ℝ)⁻¹ :=
    inv_anti₀ (Nat.cast_pos.mpr n.factorial_pos) hfact
  have hpow : ‖(-Z) ^ (n + 2)‖ ≤ ‖Z‖ ^ (n + 2) :=
    (norm_pow_le' (-Z) (by omega)).trans_eq (by rw [norm_neg])
  rw [norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (a := ((n + 2 + 1).factorial : ℝ)) (Nat.cast_pos.mpr (Nat.factorial_pos _))]
  refine (mul_le_mul hinv hpow (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_add]
  ring

/-- Quadratic approximation on `‖Z‖ ≤ 1`:
`‖oneSubExpNegDivSelf ℝ Z - (1 - (1 / 2) • Z)‖ ≤ ‖Z‖ ^ 2 * Real.exp 1`. -/
theorem norm_oneSubExpNegDivSelf_sub_one_add_half_le {Z : A} (hZ : ‖Z‖ ≤ 1) :
    ‖oneSubExpNegDivSelf ℝ Z - (1 - (1 / 2 : ℝ) • Z)‖ ≤ ‖Z‖ ^ 2 * Real.exp 1 :=
  (norm_oneSubExpNegDivSelf_sub_one_add_half_le_mul_exp Z).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hZ) (sq_nonneg _))

/-- Quadratic approximation on `‖Z‖ ≤ 1` for `-Z`:
`‖oneSubExpNegDivSelf ℝ (-Z) - (1 + (1 / 2) • Z)‖ ≤ ‖Z‖ ^ 2 * Real.exp 1`. -/
theorem norm_oneSubExpNegDivSelf_neg_sub_one_add_half_le {Z : A} (hZ : ‖Z‖ ≤ 1) :
    ‖oneSubExpNegDivSelf ℝ (-Z) - (1 + (1 / 2 : ℝ) • Z)‖ ≤ ‖Z‖ ^ 2 * Real.exp 1 := by
  have h := norm_oneSubExpNegDivSelf_sub_one_add_half_le (Z := -Z) (by simpa using hZ)
  simpa [smul_neg, sub_neg_eq_add] using h

end OneSubExpNegDivSelfBounds

section FlowLinearizationAndSynthBounds

variable {d k : ℕ} (net : HopfieldNetwork d k)

/-- The origin is a fixed point of the autonomous flow `net.flow t 0 = 0`. -/
@[simp]
theorem HopfieldNetwork.flow_zero_point (t : ℝ) : net.flow t 0 = 0 := by
  rw [HopfieldNetwork.flow_def]
  exact (TauCeti.forall_flowOfLipschitz_eq_self_iff net.lipschitzWith_drift_base 0).mpr
    net.drift_zero t

/-- Global exponential bound `‖net.flow t x₀‖ ≤ exp (Λ * |t|) * ‖x₀‖`. -/
theorem HopfieldNetwork.norm_flow_le [NeZero d] (t : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖net.flow t x₀‖ ≤ Real.exp (net.driftLipschitzConst * |t|) * ‖x₀‖ := by
  have hlip := (TauCeti.lipschitzWith_flowOfLipschitz net.lipschitzWith_drift_base t).dist_le_mul
    x₀ 0
  have hK : ((‖net.decayMatrix‖ + ‖net.W‖).toNNReal : ℝ) = net.driftLipschitzConst := by
    rw [Real.coe_toNNReal _ (add_nonneg (norm_nonneg _) (norm_nonneg _)), net.norm_decayMatrix,
      HopfieldNetwork.driftLipschitzConst_def]
  rw [← HopfieldNetwork.flow_def, net.flow_zero_point, dist_zero_right, dist_zero_right,
    Real.coe_toNNReal _ (Real.exp_pos _).le, hK] at hlip
  exact hlip

/-- Exponential bound `‖net.flow T x₀‖ ≤ exp (Λ * T) * ‖x₀‖` for `0 ≤ T`. -/
theorem HopfieldNetwork.norm_flow_le_of_nonneg [NeZero d] {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖net.flow T x₀‖ ≤ Real.exp (net.driftLipschitzConst * T) * ‖x₀‖ := by
  simpa [abs_of_nonneg hT] using net.norm_flow_le T x₀

/-- Second-order linearization error for `fderiv ℝ (net.flow T) x₀` around
`Id + T • DN(φ_T(x₀))` (`0 ≤ T`). -/
theorem HopfieldNetwork.norm_fderiv_flow_sub_linear_le [NeZero d] {T : ℝ} (hT : 0 ≤ T)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (net.flow T) x₀ -
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
          T • fderiv ℝ net.drift (net.flow T x₀))‖ ≤
      (net.secondDerivBound * net.driftLipschitzConst *
          Real.exp (2 * net.driftLipschitzConst * T) * ‖x₀‖ +
        net.driftLipschitzConst ^ 2 * Real.exp (net.driftLipschitzConst * T)) * T ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ := net.driftLipschitzConst
  let Λ₁ := net.secondDerivBound
  let U := fderiv ℝ net.drift (net.flow T x₀)
  have hΛ : 0 ≤ Λ := net.driftLipschitzConst_pos.le
  have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
  have hcont_f : Continuous fun s : ℝ ↦
      (fderiv ℝ net.drift (net.flow s x₀)).comp (fderiv ℝ (net.flow s) x₀) :=
    (net.continuous_fderiv_drift.comp
      (net.flow.continuous continuous_id continuous_const)).clm_comp
      (net.continuous_fderiv_flow x₀)
  have hvar : ∀ t : ℝ, fderiv ℝ (net.flow t) x₀ = ContinuousLinearMap.id ℝ E +
      ∫ s in (0 : ℝ)..t, (fderiv ℝ net.drift (net.flow s x₀)).comp (fderiv ℝ (net.flow s) x₀) :=
    fun t ↦ by
      simpa only [← HopfieldNetwork.flow_def] using
        TauCeti.fderiv_flowOfLipschitz_eq_id_add_integral net.lipschitzWith_drift_base
          (net.contDiff_drift.of_le (by norm_num)) x₀ t
  have hTU : T • U = ∫ _s in (0 : ℝ)..T, U := by
    simp [intervalIntegral.integral_const]
  have hdiff_eq : fderiv ℝ (net.flow T) x₀ - (ContinuousLinearMap.id ℝ E + T • U) =
      ∫ s in (0 : ℝ)..T,
        ((fderiv ℝ net.drift (net.flow s x₀)).comp (fderiv ℝ (net.flow s) x₀) - U) := by
    rw [hvar T, hTU, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (hcont_f.intervalIntegrable 0 T) intervalIntegrable_const]
  let C : ℝ := (Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖x₀‖ + Λ ^ 2 * Real.exp (Λ * T)) * T
  have hint_bd : ∀ s ∈ uIoc (0 : ℝ) T,
      ‖(fderiv ℝ net.drift (net.flow s x₀)).comp (fderiv ℝ (net.flow s) x₀) - U‖ ≤ C := by
    intro s hs
    rw [uIoc_of_le hT] at hs
    have hs0 : 0 ≤ s := hs.1.le
    have hsT : s ≤ T := hs.2
    have hflow_diff : ‖net.flow T x₀ - net.flow s x₀‖ ≤ Λ * Real.exp (Λ * T) * ‖x₀‖ * T := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ net.hasDerivAt_flow x₀ r)
        ((net.lipschitzWith_drift_base.continuous.comp
          (net.flow.continuous continuous_id continuous_const)).intervalIntegrable s T)
      rw [← hftc]
      have hbd_r : ∀ r ∈ uIoc s T, ‖net.drift (net.flow r x₀)‖ ≤ Λ * Real.exp (Λ * T) * ‖x₀‖ := by
        intro r hr
        rw [uIoc_of_le hsT] at hr
        have hr0 : 0 ≤ r := hs0.trans hr.1.le
        have hlip := net.lipschitzWith_drift.dist_le_mul (net.flow r x₀) 0
        rw [net.drift_zero, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ hΛ] at hlip
        have hfl : ‖net.flow r x₀‖ ≤ Real.exp (Λ * T) * ‖x₀‖ :=
          (net.norm_flow_le_of_nonneg hr0 x₀).trans (mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hΛ)) (norm_nonneg _))
        exact hlip.trans ((mul_le_mul_of_nonneg_left hfl hΛ).trans_eq (by ring))
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd_r).trans ?_
      rw [abs_of_nonneg (sub_nonneg.mpr hsT)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hDN_diff : ‖fderiv ℝ net.drift (net.flow s x₀) - U‖ ≤
        Λ₁ * (Λ * Real.exp (Λ * T) * ‖x₀‖ * T) := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (fun z _ ↦ net.differentiable_fderiv_drift z)
        (fun z _ ↦ net.norm_fderiv_fderiv_drift_le z)
        convex_univ (mem_univ (net.flow T x₀)) (mem_univ (net.flow s x₀))
      exact hmv.trans (mul_le_mul_of_nonneg_left (by simpa only [norm_sub_rev] using hflow_diff)
        hΛ₁)
    have hDφ_s : ‖fderiv ℝ (net.flow s) x₀‖ ≤ Real.exp (Λ * T) := by
      simpa only [abs_of_nonneg hs0] using (net.norm_fderiv_flow_le s x₀).trans
        (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg hs0]; exact hsT) hΛ))
    have hDφ_diff : ‖fderiv ℝ (net.flow s) x₀ - ContinuousLinearMap.id ℝ E‖ ≤
        Λ * Real.exp (Λ * T) * T := by
      rw [hvar s, add_sub_cancel_left]
      have hbd_r : ∀ r ∈ uIoc (0 : ℝ) s,
          ‖(fderiv ℝ net.drift (net.flow r x₀)).comp (fderiv ℝ (net.flow r) x₀)‖ ≤
            Λ * Real.exp (Λ * T) := by
        intro r hr
        rw [uIoc_of_le hs0] at hr
        have hr0 : 0 ≤ r := hr.1.le
        have hrT : r ≤ T := hr.2.trans hsT
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul
          (net.norm_fderiv_drift_le _) ((net.norm_fderiv_flow_le r x₀).trans
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
              (by rw [abs_of_nonneg hr0]; exact hrT) hΛ)))
          (norm_nonneg _) hΛ)
      refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd_r).trans ?_
      rw [sub_zero, abs_of_nonneg hs0]
      exact mul_le_mul_of_nonneg_left hsT (by positivity)
    have hsplit : (fderiv ℝ net.drift (net.flow s x₀)).comp (fderiv ℝ (net.flow s) x₀) - U =
        (fderiv ℝ net.drift (net.flow s x₀) - U).comp (fderiv ℝ (net.flow s) x₀) +
          U.comp (fderiv ℝ (net.flow s) x₀ - ContinuousLinearMap.id ℝ E) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
        ContinuousLinearMap.comp_id]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖(fderiv ℝ net.drift (net.flow s x₀) - U).comp (fderiv ℝ (net.flow s) x₀)‖ ≤
        Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖x₀‖ * T := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul hDN_diff hDφ_s (norm_nonneg _) (by positivity)).trans_eq ?_
      rw [show 2 * Λ * T = Λ * T + Λ * T by ring, Real.exp_add]
      ring
    have h2 : ‖U.comp (fderiv ℝ (net.flow s) x₀ - ContinuousLinearMap.id ℝ E)‖ ≤
        Λ ^ 2 * Real.exp (Λ * T) * T := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul (net.norm_fderiv_drift_le _) hDφ_diff (norm_nonneg _) hΛ).trans_eq ?_
      ring
    exact (add_le_add h1 h2).trans_eq (by dsimp only [C]; ring)
  rw [hdiff_eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hint_bd).trans ?_
  rw [sub_zero, abs_of_nonneg hT]
  exact le_of_eq (by dsimp only [C]; ring)

/-- Core order-`T³` cancellation lemma between `(T • g(T U_T)) ∘ Dφ_T(x₀)` and `T • g(-T U_T)`. -/
theorem HopfieldNetwork.norm_oneSubExp_comp_fderiv_flow_sub_oneSubExp_neg_le [NeZero d]
    {T : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ min 1 (1 / (2 * net.driftLipschitzConst)))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    ‖(T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
          (fderiv ℝ (net.flow T) x₀) -
        T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀)))‖ ≤
      ((2 * net.secondDerivBound * net.driftLipschitzConst * ‖x₀‖ +
          6 * net.driftLipschitzConst ^ 2) * Real.exp 1) * T ^ 3 := by
  let E := EuclideanSpace ℝ (Fin d)
  let Λ := net.driftLipschitzConst
  let Λ₁ := net.secondDerivBound
  let U := fderiv ℝ net.drift (net.flow T x₀)
  let Z := T • U
  let Dφ := fderiv ℝ (net.flow T) x₀
  let gP := oneSubExpNegDivSelf ℝ Z
  let gM := oneSubExpNegDivSelf ℝ (-Z)
  have hΛ : 0 < Λ := net.driftLipschitzConst_pos
  have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
  have hT_le1 : T ≤ 1 := hT1.trans (min_le_left _ _)
  have hT_le_inv : T ≤ 1 / (2 * Λ) := hT1.trans (min_le_right _ _)
  have h2ΛT : 2 * Λ * T ≤ 1 := (le_div_iff₀' (by positivity)).mp hT_le_inv
  have hZ_le : ‖Z‖ ≤ Λ * T := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0]
    exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le _) hT0).trans_eq (mul_comm _ _)
  have hZ_half : ‖Z‖ ≤ 1 / 2 := hZ_le.trans (by linarith)
  have hZ_one : ‖Z‖ ≤ 1 := hZ_half.trans (by norm_num)
  have hDφ_le : ‖Dφ‖ ≤ 2 := by
    refine (net.norm_fderiv_flow_le T x₀).trans ?_
    rw [abs_of_nonneg hT0]
    exact (Real.exp_le_exp.mpr (by linarith)).trans exp_half_lt_two.le
  let rP := gP - (1 - (1 / 2 : ℝ) • Z)
  let rM := gM - (1 + (1 / 2 : ℝ) • Z)
  let Rφ := Dφ - (1 + Z)
  have hrP : ‖rP‖ ≤ Λ ^ 2 * Real.exp 1 * T ^ 2 := by
    refine (norm_oneSubExpNegDivSelf_sub_one_add_half_le hZ_one).trans ?_
    calc
      ‖Z‖ ^ 2 * Real.exp 1 ≤ (Λ * T) ^ 2 * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hZ_le 2) (Real.exp_pos 1).le
      _ = Λ ^ 2 * Real.exp 1 * T ^ 2 := by ring
  have hrM : ‖rM‖ ≤ Λ ^ 2 * Real.exp 1 * T ^ 2 := by
    refine (norm_oneSubExpNegDivSelf_neg_sub_one_add_half_le hZ_one).trans ?_
    calc
      ‖Z‖ ^ 2 * Real.exp 1 ≤ (Λ * T) ^ 2 * Real.exp 1 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hZ_le 2) (Real.exp_pos 1).le
      _ = Λ ^ 2 * Real.exp 1 * T ^ 2 := by ring
  have hRφ : ‖Rφ‖ ≤ ((Λ₁ * Λ * ‖x₀‖ + Λ ^ 2) * Real.exp 1) * T ^ 2 := by
    have hfl := net.norm_fderiv_flow_sub_linear_le hT0 x₀
    change ‖Rφ‖ ≤ (Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖x₀‖ + Λ ^ 2 * Real.exp (Λ * T)) * T ^ 2
      at hfl
    have he2 : Real.exp (2 * Λ * T) ≤ Real.exp 1 := Real.exp_le_exp.mpr h2ΛT
    have he1 : Real.exp (Λ * T) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith [hΛ.le])
    refine hfl.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg T))
    calc
      Λ₁ * Λ * Real.exp (2 * Λ * T) * ‖x₀‖ + Λ ^ 2 * Real.exp (Λ * T)
        ≤ Λ₁ * Λ * Real.exp 1 * ‖x₀‖ + Λ ^ 2 * Real.exp 1 := by gcongr
      _ = (Λ₁ * Λ * ‖x₀‖ + Λ ^ 2) * Real.exp 1 := by ring
  have hid_eq : gP * Dφ - gM =
      -(1 / 2 : ℝ) • (Z * Z) + (1 - (1 / 2 : ℝ) • Z) * Rφ + rP * Dφ - rM := by
    have hgP : gP = 1 - (1 / 2 : ℝ) • Z + rP := by simp [rP]
    have hgM : gM = 1 + (1 / 2 : ℝ) • Z + rM := by simp [rM]
    have hDφ_eq : Dφ = 1 + Z + Rφ := by simp [Rφ]
    calc
      gP * Dφ - gM = (1 - (1 / 2 : ℝ) • Z + rP) * (1 + Z + Rφ) - (1 + (1 / 2 : ℝ) • Z + rM) := by
        conv_lhs => rw [hgP, hDφ_eq, hgM]
      _ = (1 - (1 / 2 : ℝ) • Z) * (1 + Z) - (1 + (1 / 2 : ℝ) • Z) +
          (1 - (1 / 2 : ℝ) • Z) * Rφ + rP * (1 + Z + Rφ) - rM := by
        simp only [add_mul, mul_add]
        abel
      _ = -(1 / 2 : ℝ) • (Z * Z) + (1 - (1 / 2 : ℝ) • Z) * Rφ + rP * Dφ - rM := by
        rw [← hDφ_eq]
        have hcross : (1 - (1 / 2 : ℝ) • Z) * (1 + Z) - (1 + (1 / 2 : ℝ) • Z) =
            -(1 / 2 : ℝ) • (Z * Z) := by
          simp only [sub_mul, mul_add, one_mul, mul_one, smul_mul_assoc, neg_smul]
          module
        rw [hcross]
  have h1 : ‖-(1 / 2 : ℝ) • (Z * Z)‖ ≤ (1 / 2 : ℝ) * Λ ^ 2 * Real.exp 1 * T ^ 2 := by
    have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    calc
      ‖-(1 / 2 : ℝ) • (Z * Z)‖ = (1 / 2 : ℝ) * ‖Z * Z‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by norm_num)]
      _ ≤ (1 / 2 : ℝ) * (‖Z‖ * ‖Z‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le Z Z) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((Λ * T) * (Λ * T)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hZ_le hZ_le (norm_nonneg _) (by positivity))
          (by norm_num)
      _ = (1 / 2 : ℝ) * Λ ^ 2 * 1 * T ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * Λ ^ 2 * Real.exp 1 * T ^ 2 := by gcongr
  have hlin_norm : ‖1 - (1 / 2 : ℝ) • Z‖ ≤ 2 := by
    calc
      ‖1 - (1 / 2 : ℝ) • Z‖ ≤ ‖(1 : E →L[ℝ] E)‖ + ‖(1 / 2 : ℝ) • Z‖ := norm_sub_le _ _
      _ ≤ 1 + (1 / 2 : ℝ) * ‖Z‖ := by
        refine add_le_add (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)) ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      _ ≤ 1 + (1 / 2 : ℝ) * (1 / 2 : ℝ) := by linarith
      _ ≤ 2 := by norm_num
  have h2 : ‖(1 - (1 / 2 : ℝ) • Z) * Rφ‖ ≤
      2 * ((Λ₁ * Λ * ‖x₀‖ + Λ ^ 2) * Real.exp 1) * T ^ 2 :=
    (norm_mul_le _ _).trans
      ((mul_le_mul hlin_norm hRφ (norm_nonneg _) (by norm_num)).trans_eq (by ring))
  have h3 : ‖rP * Dφ‖ ≤ 2 * Λ ^ 2 * Real.exp 1 * T ^ 2 :=
    (norm_mul_le _ _).trans
      (((mul_le_mul hrP hDφ_le (norm_nonneg _) (by positivity))).trans_eq (by ring))
  have hdiff_mul : ‖gP * Dφ - gM‖ ≤
      ((2 * Λ₁ * Λ * ‖x₀‖ + 6 * Λ ^ 2) * Real.exp 1) * T ^ 2 := by
    rw [hid_eq]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add h1 h2)) h3)) hrM).trans ?_
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hcoef : (1 / 2 : ℝ) * Λ ^ 2 * Real.exp 1 +
        2 * ((Λ₁ * Λ * ‖x₀‖ + Λ ^ 2) * Real.exp 1) + 2 * Λ ^ 2 * Real.exp 1 +
        Λ ^ 2 * Real.exp 1 ≤ (2 * Λ₁ * Λ * ‖x₀‖ + 6 * Λ ^ 2) * Real.exp 1 := by
      nlinarith [sq_nonneg Λ]
    calc
      (1 / 2 : ℝ) * Λ ^ 2 * Real.exp 1 * T ^ 2 +
          2 * ((Λ₁ * Λ * ‖x₀‖ + Λ ^ 2) * Real.exp 1) * T ^ 2 +
          2 * Λ ^ 2 * Real.exp 1 * T ^ 2 + Λ ^ 2 * Real.exp 1 * T ^ 2
        = ((1 / 2 : ℝ) * Λ ^ 2 * Real.exp 1 + 2 * ((Λ₁ * Λ * ‖x₀‖ + Λ ^ 2) * Real.exp 1) +
            2 * Λ ^ 2 * Real.exp 1 + Λ ^ 2 * Real.exp 1) * T ^ 2 := by ring
      _ ≤ (2 * Λ₁ * Λ * ‖x₀‖ + 6 * Λ ^ 2) * Real.exp 1 * T ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg T)
  have hrew : (T • gP).comp Dφ - T • gM = T • (gP * Dφ - gM) := by
    rw [ContinuousLinearMap.smul_comp, smul_sub]
    rfl
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg hT0]
  exact (mul_le_mul_of_nonneg_left hdiff_mul hT0).trans_eq (by ring)

private lemma clm_mul_smul_oneSubExpNegDivSelf_neg (s : ℝ)
    (U : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    U * (s • oneSubExpNegDivSelf ℝ (-(s • U))) = NormedSpace.exp (s • U) - 1 := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have h := congrArg Neg.neg (mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-(s • U)))
  simp only [neg_mul, neg_neg, neg_sub] at h
  rw [← h, smul_mul_assoc, mul_smul_comm]

private lemma ringInverse_factor_mul_eq {A : Type*} [Ring A]
    {E₁ E₂ U G : A} (hE₁ : IsUnit E₁) (hG : IsUnit G) (hU : U * G = E₁)
    (hinvG : Ring.inverse G = E₂) :
    Ring.inverse E₁ * U = E₂ := by
  calc
    Ring.inverse E₁ * U = (Ring.inverse E₁ * U) * (G * Ring.inverse G) := by
      rw [Ring.mul_inverse_cancel G hG, mul_one]
    _ = (Ring.inverse E₁ * (U * G)) * Ring.inverse G := by simp only [mul_assoc]
    _ = (Ring.inverse E₁ * E₁) * Ring.inverse G := by rw [hU]
    _ = E₂ := by rw [Ring.inverse_mul_cancel E₁ hE₁, one_mul, hinvG]

private lemma ringInverse_smul_eq {d : ℕ} {T : ℝ} (hT : T ≠ 0)
    {g : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hg : IsUnit g) :
    IsUnit (T • g) ∧ Ring.inverse (T • g) = T⁻¹ • Ring.inverse g := by
  have hmul : (T • g) * (T⁻¹ • Ring.inverse g) = 1 := by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hT, Ring.mul_inverse_cancel g hg, one_smul]
  have hmul' : (T⁻¹ • Ring.inverse g) * (T • g) = 1 := by
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hT, Ring.inverse_mul_cancel g hg, one_smul]
  let u : (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))ˣ :=
    ⟨T • g, T⁻¹ • Ring.inverse g, hmul, hmul'⟩
  exact ⟨⟨u, rfl⟩, Ring.inverse_unit u⟩

/-- Simplifies `(1 - exp(-T U))⁻¹ ∘ U` to `T⁻¹ • (oneSubExpNegDivSelf ℝ (T • U))⁻¹` for
`0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.ringInverse_one_sub_exp_neg_comp_fderiv_drift [NeZero d] {T : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    (Ring.inverse (1 - NormedSpace.exp (-(T • fderiv ℝ net.drift y)))).comp
        (fderiv ℝ net.drift y) =
      T⁻¹ • Ring.inverse (oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift y)) := by
  let U := fderiv ℝ net.drift y
  let g := oneSubExpNegDivSelf ℝ (T • U)
  have hΛpos := net.driftLipschitzConst_pos
  have hg_norm : ‖T • U‖ ≤ 1 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
    have h2 : T * net.driftLipschitzConst ≤ 1 / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * net.driftLipschitzConst)).mp hT1
      linarith
    exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le y) hT0.le).trans h2
  have hg_unit : IsUnit g := isUnit_oneSubExpNegDivSelf_of_norm_le_half hg_norm
  obtain ⟨hTg_unit, hinv_Tg⟩ := ringInverse_smul_eq hT0.ne' hg_unit
  have hUg : U * (T • g) = 1 - NormedSpace.exp (-(T • U)) := by
    let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      .restrictScalars ℚ ℝ _
    rw [mul_smul_comm, ← smul_mul_assoc, mul_oneSubExpNegDivSelf]
  exact ringInverse_factor_mul_eq (net.isUnit_one_sub_exp_neg_fderiv_drift hT0.ne' hspec)
    hTg_unit hUg hinv_Tg

/-- Uniform small-time operator bound `‖A_{T, y}‖ ≤ 2 * exp (Λ * T) / T`
(`rmk:on big O`). -/
theorem HopfieldNetwork.norm_forwardSynthOp_le [NeZero d] {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst)) {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    ‖net.forwardSynthOp T y‖ ≤ 2 * Real.exp (net.driftLipschitzConst * T) / T := by
  have hinv : ‖Ring.inverse (oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift y))‖ ≤ 2 := by
    refine norm_ringInverse_oneSubExpNegDivSelf_le_of_norm_one_le
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)) ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
    have hΛpos := net.driftLipschitzConst_pos
    have h2 : T * net.driftLipschitzConst ≤ 1 / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * net.driftLipschitzConst)).mp hT1
      linarith
    exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le y) hT0.le).trans h2
  have hDψ : ‖fderiv ℝ (net.invFlow T) y‖ ≤ Real.exp (net.driftLipschitzConst * T) := by
    simpa only [abs_of_pos hT0] using net.norm_fderiv_invFlow_le T y
  rw [net.forwardSynthOp_def, net.ringInverse_one_sub_exp_neg_comp_fderiv_drift hT0 hT1 hspec]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT0)]
  calc
    ‖fderiv ℝ (net.invFlow T) y‖ *
        (T⁻¹ * ‖Ring.inverse (oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift y))‖)
      ≤ Real.exp (net.driftLipschitzConst * T) * (T⁻¹ * 2) :=
        mul_le_mul hDψ (mul_le_mul_of_nonneg_left hinv (inv_pos.mpr hT0).le)
          (by positivity) (Real.exp_pos _).le
    _ = 2 * Real.exp (net.driftLipschitzConst * T) / T := by ring

/-- Asymptotic order `‖A_T(x⁰)‖ = O(T⁻¹)` as `T → 0⁺` (`rmk:on big O`). -/
theorem HopfieldNetwork.isBigO_norm_forwardSynthOp (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (fun T ↦ ‖net.forwardSynthOp T (net.flow T x₀)‖) =O[𝓝[>] 0] (fun T ↦ T⁻¹) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    have h0 : net.forwardSynthOp T (net.flow T x₀) = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    simp
  · have : NeZero d := ⟨hd⟩
    have hΛpos := net.driftLipschitzConst_pos
    have hmem : Ioc 0 (1 / (2 * net.driftLipschitzConst)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (by positivity)
    refine Asymptotics.IsBigO.of_bound 4 ?_
    filter_upwards [hspec, eventually_mem_set.mpr hmem] with T hsp hT
    have hbd := net.norm_forwardSynthOp_le hT.1 hT.2 hsp
    have hexp : Real.exp (net.driftLipschitzConst * T) ≤ 2 := by
      have hhalf : net.driftLipschitzConst * T ≤ 1 / 2 := by
        have := (le_div_iff₀' (by positivity : 0 < 2 * net.driftLipschitzConst)).mp hT.2
        linarith
      exact (Real.exp_le_exp.mpr hhalf).trans exp_half_lt_two.le
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hT.1)]
    calc
      ‖net.forwardSynthOp T (net.flow T x₀)‖
        ≤ 2 * Real.exp (net.driftLipschitzConst * T) / T := hbd
      _ ≤ 2 * 2 / T := div_le_div_of_nonneg_right (by linarith) hT.1.le
      _ = 4 * T⁻¹ := by ring

/-- Simplifies `(exp(T U) - 1)⁻¹ ∘ U` to `T⁻¹ • (oneSubExpNegDivSelf ℝ (-(T • U)))⁻¹` for
`0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.ringInverse_exp_sub_one_comp_fderiv_drift [NeZero d] {T : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    (Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift y) - 1)).comp
        (fderiv ℝ net.drift y) =
      T⁻¹ • Ring.inverse (oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift y))) := by
  let U := fderiv ℝ net.drift y
  let g := oneSubExpNegDivSelf ℝ (-(T • U))
  have hΛpos := net.driftLipschitzConst_pos
  have hg_norm : ‖-(T • U)‖ ≤ 1 / 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
    have h2 : T * net.driftLipschitzConst ≤ 1 / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * net.driftLipschitzConst)).mp hT1
      linarith
    exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le y) hT0.le).trans h2
  have hg_unit : IsUnit g := isUnit_oneSubExpNegDivSelf_of_norm_le_half hg_norm
  obtain ⟨hTg_unit, hinv_Tg⟩ := ringInverse_smul_eq hT0.ne' hg_unit
  exact ringInverse_factor_mul_eq (net.isUnit_exp_fderiv_drift_sub_one hT0.ne' hspec)
    hTg_unit (clm_mul_smul_oneSubExpNegDivSelf_neg T U) hinv_Tg

/-- Uniform small-time operator bound `‖(exp(T U) - 1)⁻¹ ∘ U‖ ≤ 2 / T` for
`0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.norm_ringInverse_exp_sub_one_comp_fderiv_drift_le [NeZero d] {T : ℝ}
    (hT0 : 0 < T) (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    {y : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance (-net.decayMatrix + net.W * net.actDerivDiag y) T) :
    ‖(Ring.inverse (NormedSpace.exp (T • fderiv ℝ net.drift y) - 1)).comp
        (fderiv ℝ net.drift y)‖ ≤ 2 / T := by
  have hinv : ‖Ring.inverse (oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift y)))‖ ≤ 2 := by
    refine norm_ringInverse_oneSubExpNegDivSelf_le_of_norm_one_le
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)) ?_
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hT0]
    have hΛpos := net.driftLipschitzConst_pos
    have h2 : T * net.driftLipschitzConst ≤ 1 / 2 := by
      have := (le_div_iff₀' (by positivity : 0 < 2 * net.driftLipschitzConst)).mp hT1
      linarith
    exact (mul_le_mul_of_nonneg_left (net.norm_fderiv_drift_le y) hT0.le).trans h2
  rw [net.ringInverse_exp_sub_one_comp_fderiv_drift hT0 hT1 hspec, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hT0)]
  exact (mul_le_mul_of_nonneg_left hinv (inv_pos.mpr hT0).le).trans_eq (by ring)

/-- Uniform small-time bound `‖forwardExplicitRhs T x₀ x₁‖ ≤ (2 / T) * ‖x₁ - flow T x₀‖`
for `0 < T ≤ 1 / (2 * Λ)`. -/
theorem HopfieldNetwork.norm_forwardExplicitRhs_le [NeZero d] {T : ℝ} (hT0 : 0 < T)
    (hT1 : T ≤ 1 / (2 * net.driftLipschitzConst))
    {x₀ x₁ : EuclideanSpace ℝ (Fin d)}
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    ‖net.forwardExplicitRhs T x₀ x₁‖ ≤ 2 / T * ‖x₁ - net.flow T x₀‖ := by
  rw [net.forwardExplicitRhs_def]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (net.norm_ringInverse_exp_sub_one_comp_fderiv_drift_le hT0 hT1 hspec) (norm_nonneg _)))

end FlowLinearizationAndSynthBounds

section SmallTimeControlExpansion

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma clm_one_sub_exp_neg_comp_ringInverse_eq_oneSubExp
    {d : ℕ} (T : ℝ) (U : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hU : IsUnit U) :
    (1 - NormedSpace.exp (-(T • U))).comp (Ring.inverse U) =
      T • oneSubExpNegDivSelf ℝ (T • U) := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have hcomm : Commute (T • U) (oneSubExpNegDivSelf ℝ (T • U)) :=
    commute_oneSubExpNegDivSelf (T • U)
  have hfac : 1 - NormedSpace.exp (-(T • U)) = (T • oneSubExpNegDivSelf ℝ (T • U)) * U := by
    calc
      1 - NormedSpace.exp (-(T • U)) = (T • U) * oneSubExpNegDivSelf ℝ (T • U) :=
        (mul_oneSubExpNegDivSelf (T • U)).symm
      _ = oneSubExpNegDivSelf ℝ (T • U) * (T • U) := hcomm.eq
      _ = (T • oneSubExpNegDivSelf ℝ (T • U)) * U := by rw [smul_mul_assoc, mul_smul_comm]
  change (1 - NormedSpace.exp (-(T • U))) * Ring.inverse U = _
  rw [hfac, mul_assoc, Ring.mul_inverse_cancel U hU, mul_one]

private lemma clm_exp_sub_one_comp_ringInverse_eq_oneSubExp_neg
    {d : ℕ} (T : ℝ) (U : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hU : IsUnit U) :
    (NormedSpace.exp (T • U) - 1).comp (Ring.inverse U) =
      T • oneSubExpNegDivSelf ℝ (-(T • U)) := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    .restrictScalars ℚ ℝ _
  have hcomm : Commute (-(T • U)) (oneSubExpNegDivSelf ℝ (-(T • U))) :=
    commute_oneSubExpNegDivSelf (-(T • U))
  have hfac : NormedSpace.exp (T • U) - 1 = (T • oneSubExpNegDivSelf ℝ (-(T • U))) * U := by
    have h0 := congrArg Neg.neg (mul_oneSubExpNegDivSelf (𝕂 := ℝ) (-(T • U)))
    simp only [neg_neg, neg_sub] at h0
    rw [← h0, hcomm.eq, ← mul_neg, neg_neg, mul_smul_comm, ← smul_mul_assoc]
  change (NormedSpace.exp (T • U) - 1) * Ring.inverse U = _
  rw [hfac, mul_assoc, Ring.mul_inverse_cancel U hU, mul_one]

/-- Unconditional `oneSubExpNegDivSelf` small-time expansion of `φ_u(T)` at order `O(T³)`
(`pro:control synthesis in small time 1`, `eq:expansion of varphi_u`). -/
theorem HopfieldNetwork.isBigO_forwardVarphi_sub_oneSubExp (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    (fun T ↦ net.forwardVarphi u T x₀ -
        ((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
            (fderiv ℝ (net.flow T) x₀) -
          T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀))))) =O[𝓝[>] 0]
      (fun T ↦ T ^ 3) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    have h0 : net.forwardVarphi u T x₀ -
        ((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
            (fderiv ℝ (net.flow T) x₀) -
          T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀)))) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    simp
  · have : NeZero d := ⟨hd⟩
    let Λ := net.driftLipschitzConst
    let Λ₁ := net.secondDerivBound
    have hΛpos : 0 < Λ := net.driftLipschitzConst_pos
    have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
    let C₁ := Λ₁ * (Λ * ‖x₀‖ + 2 * ‖inputOp net.B u‖) * Real.exp (4 * Λ)
    let C₂ := (2 * Λ₁ * Λ * ‖x₀‖ + 6 * Λ ^ 2) * Real.exp 1
    have hmem : Ioc 0 (min 1 (1 / (2 * Λ))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min one_pos (by positivity))
    refine Asymptotics.IsBigO.of_bound (C₁ + C₂) ?_
    filter_upwards [eventually_mem_set.mpr hmem] with T hT
    have hT0 : 0 ≤ T := hT.1.le
    have hT1 : T ≤ 1 := hT.2.trans (min_le_left _ _)
    have hv : ‖net.forwardVarphi u T x₀‖ ≤ C₁ * T ^ 3 := by
      refine (net.norm_forwardVarphi_le u hT0 x₀).trans ?_
      have hexp : Real.exp (4 * Λ * T) ≤ Real.exp (4 * Λ) :=
        Real.exp_le_exp.mpr (by nlinarith [net.driftLipschitzConst_pos.le])
      refine (mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hΛ₁ (by positivity))
        (pow_nonneg hT0 3))).trans_eq (by dsimp only [C₁]; ring)
    have hlin := net.norm_oneSubExp_comp_fderiv_flow_sub_oneSubExp_neg_le hT0 hT.2 x₀
    change ‖_‖ ≤ C₂ * T ^ 3 at hlin
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT0 3)]
    calc
      ‖net.forwardVarphi u T x₀ - _‖
        ≤ ‖net.forwardVarphi u T x₀‖ + ‖_‖ := norm_sub_le _ _
      _ ≤ C₁ * T ^ 3 + C₂ * T ^ 3 := add_le_add hv hlin
      _ = (C₁ + C₂) * T ^ 3 := by ring

/-- Spectral `Ring.inverse` form of `\label{eq:expansion of varphi_u}`
(`pro:control synthesis in small time 1`, L507–508). -/
theorem HopfieldNetwork.isBigO_forwardVarphi_sub_ringInverse (u : EuclideanSpace ℝ (Fin k))
    (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (fun T ↦ net.forwardVarphi u T x₀ -
        (((1 - NormedSpace.exp (-(T • fderiv ℝ net.drift (net.flow T x₀)))).comp
            (Ring.inverse (fderiv ℝ net.drift (net.flow T x₀)))).comp
            (fderiv ℝ (net.flow T) x₀) -
          (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)) - 1).comp
            (Ring.inverse (fderiv ℝ net.drift (net.flow T x₀))))) =O[𝓝[>] 0]
      (fun T ↦ T ^ 3) := by
  refine (net.isBigO_forwardVarphi_sub_oneSubExp u x₀).congr' ?_ EventuallyEq.rfl
  filter_upwards [hspec] with T hsp
  have hU := net.isUnit_fderiv_drift_of_spectralNonResonance hsp
  rw [clm_one_sub_exp_neg_comp_ringInverse_eq_oneSubExp T _ hU,
    clm_exp_sub_one_comp_ringInverse_eq_oneSubExp_neg T _ hU]

private lemma forwardSynthOp_comp_oneSubExp_neg {d k : ℕ} (net : HopfieldNetwork d k)
    {T : ℝ} (hT : T ≠ 0) (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (net.forwardSynthOp T (net.flow T x₀)).comp
        (T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀)))) =
      (fderiv ℝ (net.invFlow T) (net.flow T x₀)).comp
        (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀))) := by
  let U := fderiv ℝ net.drift (net.flow T x₀)
  let E₁ := 1 - NormedSpace.exp (-(T • U))
  let E₂ := NormedSpace.exp (T • U) - 1
  have hE₁ : IsUnit E₁ := net.isUnit_one_sub_exp_neg_fderiv_drift hT hspec
  have hfac : E₁ * NormedSpace.exp (T • U) = E₂ := by
    let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      .restrictScalars ℚ ℝ _
    have hcomm : Commute (-(T • U)) (T • U) := (Commute.refl (T • U)).neg_left
    rw [sub_mul, one_mul, ← NormedSpace.exp_add_of_commute hcomm, neg_add_cancel,
      NormedSpace.exp_zero]
  rw [net.forwardSynthOp_def]
  change fderiv ℝ (net.invFlow T) (net.flow T x₀) *
      (Ring.inverse E₁ * U * (T • oneSubExpNegDivSelf ℝ (-(T • U)))) =
    fderiv ℝ (net.invFlow T) (net.flow T x₀) * NormedSpace.exp (T • U)
  rw [mul_assoc (Ring.inverse E₁), clm_mul_smul_oneSubExpNegDivSelf_neg T U,
    show NormedSpace.exp (T • U) - 1 = E₂ from rfl, ← hfac,
    ← mul_assoc (Ring.inverse E₁) E₁, Ring.inverse_mul_cancel E₁ hE₁, one_mul]

private lemma id_sub_forwardSynthOp_comp_eq {d k : ℕ} (net : HopfieldNetwork d k)
    {T : ℝ} (hT : T ≠ 0) (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi u T x₀)) -
        (fderiv ℝ (net.invFlow T) (net.flow T x₀)).comp
          (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀))) =
      -((net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi u T x₀ -
        ((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
            (fderiv ℝ (net.flow T) x₀) -
          T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀)))))) := by
  let U := fderiv ℝ net.drift (net.flow T x₀)
  let E₁ := 1 - NormedSpace.exp (-(T • U))
  let Dφ := fderiv ℝ (net.flow T) x₀
  let Dψ := fderiv ℝ (net.invFlow T) (net.flow T x₀)
  have h1 : (net.forwardSynthOp T (net.flow T x₀)).comp
      ((T • oneSubExpNegDivSelf ℝ (T • U)).comp Dφ) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      .restrictScalars ℚ ℝ _
    rw [net.forwardSynthOp_def]
    change Dψ * (Ring.inverse E₁ * U) * (T • oneSubExpNegDivSelf ℝ (T • U) * Dφ) = 1
    have hU : U * (T • oneSubExpNegDivSelf ℝ (T • U)) = E₁ := by
      rw [mul_smul_comm, ← smul_mul_assoc, mul_oneSubExpNegDivSelf]
    calc
      Dψ * (Ring.inverse E₁ * U) * (T • oneSubExpNegDivSelf ℝ (T • U) * Dφ)
        = Dψ * ((Ring.inverse E₁ * (U * (T • oneSubExpNegDivSelf ℝ (T • U)))) * Dφ) := by
          simp only [mul_assoc]
      _ = Dψ * (1 * Dφ) := by
          rw [hU, Ring.inverse_mul_cancel E₁ (net.isUnit_one_sub_exp_neg_fderiv_drift hT hspec)]
      _ = 1 := by
          change Dψ.comp Dφ = ContinuousLinearMap.id ℝ _
          exact net.fderiv_invFlow_comp_fderiv_flow T x₀
  have h2 := forwardSynthOp_comp_oneSubExp_neg net hT x₀ hspec
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub, h1, h2]
  abel

/-- Repaired `\label{eq:A_T and varphi_u}` (`pro:control synthesis in small time 1`, L513) with
positive exponent `+T U_T(x₀)`:
`Id - A_T(x₀) φ_u(T) = Dψ_T(φ_T(x₀)) exp(T U_T(x₀)) + O(T²)`. -/
theorem HopfieldNetwork.isBigO_id_sub_forwardSynthOp_comp_forwardVarphi
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (fun T ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi u T x₀)) -
        (fderiv ℝ (net.invFlow T) (net.flow T x₀)).comp
          (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)))) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2) := by
  have hA := net.isBigO_norm_forwardSynthOp x₀ hspec
  have hV := net.isBigO_forwardVarphi_sub_oneSubExp u x₀
  have hprod : (fun T ↦ ‖net.forwardSynthOp T (net.flow T x₀)‖ *
      ‖net.forwardVarphi u T x₀ -
        ((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
            (fderiv ℝ (net.flow T) x₀) -
          T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀))))‖) =O[𝓝[>] 0]
      (fun T ↦ T⁻¹ * T ^ 3) := hA.mul hV.norm_left
  have hpow : (fun T : ℝ ↦ T⁻¹ * T ^ 3) =ᶠ[𝓝[>] 0] (fun T : ℝ ↦ T ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    field_simp [hT.ne']
  have hmain := hprod.congr' EventuallyEq.rfl hpow
  refine Asymptotics.IsBigO.trans ?_ hmain
  refine Asymptotics.IsBigO.of_norm_eventuallyLE ?_
  filter_upwards [hspec, self_mem_nhdsWithin] with T hsp (hT : 0 < T)
  rw [id_sub_forwardSynthOp_comp_eq net hT.ne' u x₀ hsp, norm_neg]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- `Ring.inverse (fderiv ℝ (net.flow T) x₀)` form of repaired `\label{eq:A_T and varphi_u}`
(`pro:control synthesis in small time 1`, L513). -/
theorem HopfieldNetwork.isBigO_id_sub_forwardSynthOp_comp_forwardVarphi_ringInverse
    (u : EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (fun T ↦ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi u T x₀)) -
        (Ring.inverse (fderiv ℝ (net.flow T) x₀)).comp
          (NormedSpace.exp (T • fderiv ℝ net.drift (net.flow T x₀)))) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2) := by
  refine (net.isBigO_id_sub_forwardSynthOp_comp_forwardVarphi u x₀ hspec).congr'
    ?_ EventuallyEq.rfl
  exact Filter.Eventually.of_forall fun T ↦ by
    dsimp only
    rw [net.ringInverse_fderiv_flow T x₀]

end SmallTimeControlExpansion

section ForwardExplicitEndpointError

variable {d k : ℕ} (net : HopfieldNetwork d k)

private lemma oneSubExp_neg_apply_forwardExplicitRhs {d k : ℕ} (net : HopfieldNetwork d k)
    {T : ℝ} (hT : T ≠ 0) (x₀ x₁ : EuclideanSpace ℝ (Fin d))
    (hspec : SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T) :
    (T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀))))
        (net.forwardExplicitRhs T x₀ x₁) = x₁ - net.flow T x₀ := by
  let U := fderiv ℝ net.drift (net.flow T x₀)
  let gM := oneSubExpNegDivSelf ℝ (-(T • U))
  let E₂ := NormedSpace.exp (T • U) - 1
  have hU : IsUnit U := net.isUnit_fderiv_drift_of_spectralNonResonance hspec
  have hE₂ : IsUnit E₂ := net.isUnit_exp_fderiv_drift_sub_one hT hspec
  have hcommU : Commute U E₂ := by
    let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      .restrictScalars ℚ ℝ _
    exact (((Commute.refl U).smul_right T).exp_right).sub_right (Commute.one_right U)
  have hcomm_inv : U * Ring.inverse E₂ = Ring.inverse E₂ * U := by
    calc
      U * Ring.inverse E₂ = (Ring.inverse E₂ * E₂) * (U * Ring.inverse E₂) := by
        rw [Ring.inverse_mul_cancel E₂ hE₂, one_mul]
      _ = Ring.inverse E₂ * (E₂ * U) * Ring.inverse E₂ := by simp only [mul_assoc]
      _ = Ring.inverse E₂ * (U * E₂) * Ring.inverse E₂ := by rw [hcommU.eq]
      _ = Ring.inverse E₂ * U * (E₂ * Ring.inverse E₂) := by simp only [mul_assoc]
      _ = Ring.inverse E₂ * U := by rw [Ring.mul_inverse_cancel E₂ hE₂, mul_one]
  have hid : (T • gM) * (Ring.inverse E₂ * U) = 1 := by
    have hcomm_g : Commute (T • U) gM := by
      simpa only [neg_neg] using (commute_oneSubExpNegDivSelf (-(T • U))).neg_left
    have hTgU : (T • gM) * U = U * (T • gM) := by
      have hcommUg : U * gM = gM * U := by
        have h0 := hcomm_g.eq
        rw [smul_mul_assoc, mul_smul_comm] at h0
        exact smul_right_injective _ hT h0
      rw [smul_mul_assoc, mul_smul_comm, hcommUg]
    calc
      (T • gM) * (Ring.inverse E₂ * U) = (T • gM) * (U * Ring.inverse E₂) := by
        rw [hcomm_inv]
      _ = ((T • gM) * U) * Ring.inverse E₂ := by simp only [mul_assoc]
      _ = (U * (T • gM)) * Ring.inverse E₂ := by rw [hTgU]
      _ = E₂ * Ring.inverse E₂ := by rw [clm_mul_smul_oneSubExpNegDivSelf_neg T U]
      _ = 1 := Ring.mul_inverse_cancel E₂ hE₂
  rw [net.forwardExplicitRhs_def]
  change ((T • gM) * (Ring.inverse E₂ * U)) (x₁ - net.flow T x₀) = x₁ - net.flow T x₀
  rw [hid]
  rfl

/-- Uniform `K * T³` explicit endpoint error estimate for `forwardExplicitRhs` when
`‖x₀‖ ≤ R` and `‖x₁ - flow T x₀‖ ≤ C₀ * T`. -/
theorem HopfieldNetwork.norm_stateSol_sub_target_le_of_forwardExplicitRhs [NeZero d]
    {R C₀ : ℝ} (hR : 0 ≤ R) (hC₀ : 0 ≤ C₀) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {T : ℝ}, T ∈ Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) →
        ∀ {x₀ x₁ : EuclideanSpace ℝ (Fin d)}, ‖x₀‖ ≤ R → ‖x₁ - net.flow T x₀‖ ≤ C₀ * T →
          SpectralNonResonance
            (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T →
          ∀ {u : EuclideanSpace ℝ (Fin k)}, inputOp net.B u = net.forwardExplicitRhs T x₀ x₁ →
            ‖net.stateSol u T x₀ - x₁‖ ≤ K * T ^ 3 := by
  let Λ := net.driftLipschitzConst
  let Λ₁ := net.secondDerivBound
  have hΛpos : 0 < Λ := net.driftLipschitzConst_pos
  have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
  let C_lin := (2 * Λ₁ * Λ * R + 6 * Λ ^ 2) * Real.exp 1
  let C_var := Λ₁ * (Λ * R + 4 * C₀) * Real.exp 2
  refine ⟨(C_lin + C_var) * (2 * C₀), by positivity, ?_⟩
  intro T hT x₀ x₁ hx₀ hx₁ hspec u hu
  have hT0 : 0 < T := hT.1
  have hT_inv : T ≤ 1 / (2 * Λ) := hT.2.trans (min_le_right _ _)
  have hBu : ‖inputOp net.B u‖ ≤ 2 * C₀ := by
    rw [hu]
    refine (net.norm_forwardExplicitRhs_le hT0 hT_inv hspec).trans ?_
    refine (mul_le_mul_of_nonneg_left hx₁ (by positivity)).trans_eq ?_
    field_simp [hT0.ne']
  have hx₁_eq : x₁ = net.flow T x₀ +
      (T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀))))
        (inputOp net.B u) := by
    rw [hu, oneSubExp_neg_apply_forwardExplicitRhs net hT0.ne' x₀ x₁ hspec]
    abel
  have hexp := net.stateSol_forward_expansion_oneSubExpNegDivSelf u hT0.le x₀
  have hsub : net.stateSol u T x₀ - x₁ =
      ((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
          (fderiv ℝ (net.flow T) x₀) -
        T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀))))
        (inputOp net.B u) - net.forwardVarphi u T x₀ (inputOp net.B u) := by
    conv_lhs => rw [hexp, hx₁_eq]
    simp only [sub_apply]
    abel
  have hlin : ‖(T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
        (fderiv ℝ (net.flow T) x₀) -
      T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀)))‖ ≤ C_lin * T ^ 3 := by
    refine (net.norm_oneSubExp_comp_fderiv_flow_sub_oneSubExp_neg_le hT0.le hT.2 x₀).trans ?_
    dsimp only [C_lin]
    gcongr
  have hvar : ‖net.forwardVarphi u T x₀‖ ≤ C_var * T ^ 3 := by
    refine (net.norm_forwardVarphi_le u hT0.le x₀).trans ?_
    have hexp2 : Real.exp (4 * Λ * T) ≤ Real.exp 2 := by
      have h2ΛT : 2 * Λ * T ≤ 1 :=
        (le_div_iff₀' (by positivity : 0 < 2 * Λ)).mp hT_inv
      exact Real.exp_le_exp.mpr (by linarith)
    have hcoeff : Λ₁ * (Λ * ‖x₀‖ + 2 * ‖inputOp net.B u‖) ≤ Λ₁ * (Λ * R + 4 * C₀) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hx₀ hΛpos.le) (by linarith [hBu])) hΛ₁
    calc
      Λ₁ * (Λ * ‖x₀‖ + 2 * ‖inputOp net.B u‖) * T ^ 3 * Real.exp (4 * Λ * T)
        ≤ Λ₁ * (Λ * R + 4 * C₀) * T ^ 3 * Real.exp 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hT0.le 3)) hexp2
            (Real.exp_pos _).le (by positivity)
      _ = C_var * T ^ 3 := by dsimp only [C_var]; ring
  rw [hsub]
  refine (norm_sub_le _ _).trans ?_
  calc
    ‖((T • oneSubExpNegDivSelf ℝ (T • fderiv ℝ net.drift (net.flow T x₀))).comp
          (fderiv ℝ (net.flow T) x₀) -
        T • oneSubExpNegDivSelf ℝ (-(T • fderiv ℝ net.drift (net.flow T x₀))))
        (inputOp net.B u)‖ + ‖net.forwardVarphi u T x₀ (inputOp net.B u)‖
      ≤ ‖_‖ * ‖inputOp net.B u‖ + ‖net.forwardVarphi u T x₀‖ * ‖inputOp net.B u‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ (C_lin * T ^ 3) * (2 * C₀) + (C_var * T ^ 3) * (2 * C₀) :=
        add_le_add
          (mul_le_mul hlin hBu (norm_nonneg _) (by positivity))
          (mul_le_mul hvar hBu (norm_nonneg _) (by positivity))
    _ = ((C_lin + C_var) * (2 * C₀)) * T ^ 3 := by ring

/-- Repaired `\label{thm:endpoint error of the forward nominal-state synthesis control}`,
Part 1 (`\label{eq:equation for u general}`, L534): under bounded `‖B (u T)‖` and `x(T) = x₁(T)`,
`B u(T) - forwardExplicitRhs T x₀ (x₁ T) = O(T²)`. -/
theorem HopfieldNetwork.isBigO_inputOp_sub_forwardExplicitRhs
    (u : ℝ → EuclideanSpace ℝ (Fin k)) (x₀ : EuclideanSpace ℝ (Fin d))
    (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hsol : ∀ᶠ T in 𝓝[>] 0, net.stateSol (u T) T x₀ = x₁ T)
    (hbd : ∃ M, ∀ᶠ T in 𝓝[>] 0, ‖inputOp net.B (u T)‖ ≤ M) :
    (fun T ↦ inputOp net.B (u T) - net.forwardExplicitRhs T x₀ (x₁ T)) =O[𝓝[>] 0]
      (fun T ↦ T ^ 2) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    have h0 : inputOp net.B (u T) - net.forwardExplicitRhs T x₀ (x₁ T) = 0 :=
      Subsingleton.elim _ _
    rw [h0, norm_zero]
    simp
  · have : NeZero d := ⟨hd⟩
    obtain ⟨M₀, hM₀⟩ := hbd
    let M := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let Λ := net.driftLipschitzConst
    let Λ₁ := net.secondDerivBound
    have hΛpos : 0 < Λ := net.driftLipschitzConst_pos
    have hΛ₁ : 0 ≤ Λ₁ := net.secondDerivBound_nonneg
    let C_lin := (2 * Λ₁ * Λ * ‖x₀‖ + 6 * Λ ^ 2) * Real.exp 1
    let C_var := Λ₁ * (Λ * ‖x₀‖ + 2 * M) * Real.exp (4 * Λ)
    have hmem : Ioc 0 (min 1 (1 / (2 * Λ))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min one_pos (by positivity))
    refine Asymptotics.IsBigO.of_bound (16 * (C_var + C_lin) * M) ?_
    filter_upwards [hspec, hsol, hM₀, eventually_mem_set.mpr hmem] with T hsp hsl hMu hT
    have hT0 : 0 < T := hT.1
    have hT1 : T ≤ 1 := hT.2.trans (min_le_left _ _)
    have hT_inv : T ≤ 1 / (2 * Λ) := hT.2.trans (min_le_right _ _)
    have hMu' : ‖inputOp net.B (u T)‖ ≤ M := hMu.trans (le_max_left _ _)
    let U := fderiv ℝ net.drift (net.flow T x₀)
    let Dφ := fderiv ℝ (net.flow T) x₀
    let Dψ := fderiv ℝ (net.invFlow T) (net.flow T x₀)
    let E₁ := 1 - NormedSpace.exp (-(T • U))
    let E₂ := NormedSpace.exp (T • U) - 1
    have hA_exp : net.forwardSynthOp T (net.flow T x₀) (x₁ T - net.flow T x₀) =
        (Dψ.comp (NormedSpace.exp (T • U))) (net.forwardExplicitRhs T x₀ (x₁ T)) := by
      have hfac : E₁ * NormedSpace.exp (T • U) = E₂ := by
        let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
          .restrictScalars ℚ ℝ _
        have hcomm : Commute (-(T • U)) (T • U) := (Commute.refl (T • U)).neg_left
        rw [sub_mul, one_mul, ← NormedSpace.exp_add_of_commute hcomm, neg_add_cancel,
          NormedSpace.exp_zero]
      have hinvE : Ring.inverse E₁ = NormedSpace.exp (T • U) * Ring.inverse E₂ := by
        have hE₁ := net.isUnit_one_sub_exp_neg_fderiv_drift hT0.ne' hsp
        have hE₂ := net.isUnit_exp_fderiv_drift_sub_one hT0.ne' hsp
        calc
          Ring.inverse E₁ = Ring.inverse E₁ * (E₂ * Ring.inverse E₂) := by
            rw [Ring.mul_inverse_cancel E₂ hE₂, mul_one]
          _ = (Ring.inverse E₁ * (E₁ * NormedSpace.exp (T • U))) * Ring.inverse E₂ := by
            rw [hfac, mul_assoc]
          _ = NormedSpace.exp (T • U) * Ring.inverse E₂ := by
            rw [← mul_assoc (Ring.inverse E₁), Ring.inverse_mul_cancel E₁ hE₁, one_mul]
      rw [net.forwardSynthOp_def, net.forwardExplicitRhs_def]
      change (Dψ * (Ring.inverse E₁ * U)) (x₁ T - net.flow T x₀) =
        ((Dψ * NormedSpace.exp (T • U)) * (Ring.inverse E₂ * U)) (x₁ T - net.flow T x₀)
      rw [hinvE, mul_assoc (NormedSpace.exp (T • U)), mul_assoc Dψ]
    have hsyn := (net.stateSol_eq_iff_forward_synthesis hT0 hsp (u T)).mp hsl
    rw [hA_exp] at hsyn
    let invM := (NormedSpace.exp (-(T • U))).comp Dφ
    have hinvM_mul : invM.comp (Dψ.comp (NormedSpace.exp (T • U))) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
      let +nondep : NormedAlgebra ℚ (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
        .restrictScalars ℚ ℝ _
      have hcomm : Commute (-(T • U)) (T • U) := (Commute.refl (T • U)).neg_left
      change (NormedSpace.exp (-(T • U)) * Dφ) * (Dψ * NormedSpace.exp (T • U)) = 1
      have hD : Dφ * Dψ = 1 := net.fderiv_flow_comp_fderiv_invFlow T x₀
      calc
        NormedSpace.exp (-(T • U)) * Dφ * (Dψ * NormedSpace.exp (T • U))
          = NormedSpace.exp (-(T • U)) * (Dφ * Dψ) * NormedSpace.exp (T • U) := by
            simp only [mul_assoc]
        _ = NormedSpace.exp (-(T • U)) * NormedSpace.exp (T • U) := by rw [hD, mul_one]
        _ = 1 := by
            rw [← NormedSpace.exp_add_of_commute hcomm, neg_add_cancel, NormedSpace.exp_zero]
    have hexp_rhs : net.forwardExplicitRhs T x₀ (x₁ T) =
        invM ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi (u T) T x₀))
            (inputOp net.B (u T))) := by
      have h0 := congrArg invM hsyn
      rw [← ContinuousLinearMap.comp_apply invM (Dψ.comp (NormedSpace.exp (T • U))),
        hinvM_mul, ContinuousLinearMap.id_apply] at h0
      exact h0.symm
    have hdiff_eq : inputOp net.B (u T) - net.forwardExplicitRhs T x₀ (x₁ T) =
        invM ((Dψ.comp (NormedSpace.exp (T • U)) -
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
            (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi (u T) T x₀)))
              (inputOp net.B (u T))) := by
      rw [hexp_rhs]
      simp only [sub_apply, map_sub, ContinuousLinearMap.id_apply]
      rw [← ContinuousLinearMap.comp_apply invM (Dψ.comp (NormedSpace.exp (T • U))),
        hinvM_mul, ContinuousLinearMap.id_apply]
    have hinvM_le : ‖invM‖ ≤ 4 := by
      have hexpU : ‖NormedSpace.exp (-(T • U))‖ ≤ 2 := by
        rw [← neg_smul]
        refine (TauCeti.norm_exp_smul_le (ContinuousLinearMap.norm_id_le (𝕜 := ℝ)) U (-T)).trans
          ?_
        have hTU : ‖U‖ * ‖-T‖ ≤ 1 / 2 := by
          rw [Real.norm_eq_abs, abs_neg, abs_of_pos hT0]
          have h2 : Λ * T ≤ 1 / 2 := by
            have := (le_div_iff₀' (by positivity : 0 < 2 * Λ)).mp hT_inv
            linarith
          exact (mul_le_mul_of_nonneg_right (net.norm_fderiv_drift_le _) hT0.le).trans h2
        exact (Real.exp_le_exp.mpr hTU).trans exp_half_lt_two.le
      have hDφ_le : ‖Dφ‖ ≤ 2 := by
        refine (net.norm_fderiv_flow_le T x₀).trans ?_
        rw [abs_of_pos hT0]
        have h2 : Λ * T ≤ 1 / 2 := by
          have := (le_div_iff₀' (by positivity : 0 < 2 * Λ)).mp hT_inv
          linarith
        exact (Real.exp_le_exp.mpr h2).trans exp_half_lt_two.le
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        ((mul_le_mul hexpU hDφ_le (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
    have hA_le : ‖net.forwardSynthOp T (net.flow T x₀)‖ ≤ 4 / T := by
      refine (net.norm_forwardSynthOp_le hT0 hT_inv hsp).trans ?_
      have hexp : Real.exp (Λ * T) ≤ 2 := by
        have h2 : Λ * T ≤ 1 / 2 := by
          have := (le_div_iff₀' (by positivity : 0 < 2 * Λ)).mp hT_inv
          linarith
        exact (Real.exp_le_exp.mpr h2).trans exp_half_lt_two.le
      exact div_le_div_of_nonneg_right (by linarith) hT0.le
    have hV_le : ‖net.forwardVarphi (u T) T x₀‖ ≤ C_var * T ^ 3 := by
      refine (net.norm_forwardVarphi_le (u T) hT0.le x₀).trans ?_
      have hexp : Real.exp (4 * Λ * T) ≤ Real.exp (4 * Λ) :=
        Real.exp_le_exp.mpr (by nlinarith [net.driftLipschitzConst_pos.le])
      have hcoeff : Λ₁ * (Λ * ‖x₀‖ + 2 * ‖inputOp net.B (u T)‖) ≤ Λ₁ * (Λ * ‖x₀‖ + 2 * M) := by
        gcongr
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hT0.le 3)) hexp
        (Real.exp_pos _).le (by positivity)).trans_eq (by dsimp only [C_var]; ring)
    have hlin := net.norm_oneSubExp_comp_fderiv_flow_sub_oneSubExp_neg_le hT0.le hT.2 x₀
    change ‖_‖ ≤ C_lin * T ^ 3 at hlin
    have hrem : ‖Dψ.comp (NormedSpace.exp (T • U)) -
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
          (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi (u T) T x₀))‖ ≤
        4 * (C_var + C_lin) * T ^ 2 := by
      rw [norm_sub_rev, id_sub_forwardSynthOp_comp_eq net hT0.ne' (u T) x₀ hsp, norm_neg]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      have hsum : ‖net.forwardVarphi (u T) T x₀ -
          ((T • oneSubExpNegDivSelf ℝ (T • U)).comp Dφ -
            T • oneSubExpNegDivSelf ℝ (-(T • U)))‖ ≤ (C_var + C_lin) * T ^ 3 := by
        refine (norm_sub_le _ _).trans ?_
        exact (add_le_add hV_le hlin).trans_eq (by ring)
      calc
        ‖net.forwardSynthOp T (net.flow T x₀)‖ * ‖_‖
          ≤ (4 / T) * ((C_var + C_lin) * T ^ 3) :=
            mul_le_mul hA_le hsum (norm_nonneg _) (by positivity)
        _ = 4 * (C_var + C_lin) * T ^ 2 := by field_simp [hT0.ne']
    rw [hdiff_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg T)]
    calc
      ‖invM _‖ ≤ ‖invM‖ * ‖(Dψ.comp (NormedSpace.exp (T • U)) -
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
            (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi (u T) T x₀)))
          (inputOp net.B (u T))‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖invM‖ * (‖Dψ.comp (NormedSpace.exp (T • U)) -
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) -
              (net.forwardSynthOp T (net.flow T x₀)).comp (net.forwardVarphi (u T) T x₀))‖ *
            ‖inputOp net.B (u T)‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ 4 * ((4 * (C_var + C_lin) * T ^ 2) * M) :=
          mul_le_mul hinvM_le (mul_le_mul hrem hMu' (norm_nonneg _) (by positivity))
            (by positivity) (by norm_num)
      _ = 16 * (C_var + C_lin) * M * T ^ 2 := by ring

/-- Repaired `\label{thm:endpoint error of the forward nominal-state synthesis control}`,
Part 2 (`\label{eq:endpoints error forward nominal-state synthesis control}`, L542): sharp `O(T³)`
endpoint error under `O(T)` target shift `‖x₁ T - flow T x₀‖ ≤ C * T`. -/
theorem HopfieldNetwork.isBigO_stateSol_sub_target_of_forwardExplicitRhs
    (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hshift : ∃ C, ∀ᶠ T in 𝓝[>] 0, ‖x₁ T - net.flow T x₀‖ ≤ C * T)
    (hu : ∀ᶠ T in 𝓝[>] 0, inputOp net.B (u_tilde T) = net.forwardExplicitRhs T x₀ (x₁ T)) :
    (fun T ↦ net.stateSol (u_tilde T) T x₀ - x₁ T) =O[𝓝[>] 0] (fun T ↦ T ^ 3) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun T ↦ ?_)
    have h0 : net.stateSol (u_tilde T) T x₀ - x₁ T = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    simp
  · have : NeZero d := ⟨hd⟩
    obtain ⟨C₀, hC₀⟩ := hshift
    let C := max C₀ 0
    have hΛpos := net.driftLipschitzConst_pos
    obtain ⟨K, _, hK⟩ := net.norm_stateSol_sub_target_le_of_forwardExplicitRhs
      (norm_nonneg x₀) (le_max_right C₀ 0)
    have hmem : Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min one_pos (by positivity))
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hspec, hC₀, hu, eventually_mem_set.mpr hmem] with T hsp hsh hut hT
    have hsh' : ‖x₁ T - net.flow T x₀‖ ≤ C * T :=
      hsh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hT.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3)]
    exact hK hT (le_refl ‖x₀‖) hsh' hsp hut

/-- Repaired `\label{thm:endpoint error of the forward nominal-state synthesis control}`,
Part 2 (`\label{eq:endpoints error forward nominal-state synthesis control}`, L542): `O(T²)`
endpoint error order stated in the paper under `O(T)` target shift. -/
theorem HopfieldNetwork.isBigO_sq_stateSol_sub_target_of_forwardExplicitRhs
    (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ T in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) T)
    (hshift : ∃ C, ∀ᶠ T in 𝓝[>] 0, ‖x₁ T - net.flow T x₀‖ ≤ C * T)
    (hu : ∀ᶠ T in 𝓝[>] 0, inputOp net.B (u_tilde T) = net.forwardExplicitRhs T x₀ (x₁ T)) :
    (fun T ↦ net.stateSol (u_tilde T) T x₀ - x₁ T) =O[𝓝[>] 0] (fun T ↦ T ^ 2) := by
  refine
    (net.isBigO_stateSol_sub_target_of_forwardExplicitRhs x₀ x₁ u_tilde hspec hshift hu).trans
    (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)] with T hT
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hT.1.le 3),
    abs_of_nonneg (sq_nonneg T)]
  nlinarith [sq_nonneg T, hT.1, hT.2]

/-- Explicit small-time step-function forward synthesis right-hand side
`[exp (τ U_T(x₀)) - Id]⁻¹ U_T(x₀) (x₁ - φ_T(x₀))`
(`thm:forward explicit nominal-state synthesis step function`, L603). -/
noncomputable def HopfieldNetwork.forwardStepExplicitRhs (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((Ring.inverse (NormedSpace.exp (τ • fderiv ℝ net.drift (net.flow T x₀)) - 1)).comp
    (fderiv ℝ net.drift (net.flow T x₀))) (x₁ - net.flow T x₀)

theorem HopfieldNetwork.forwardStepExplicitRhs_def (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.forwardStepExplicitRhs τ T x₀ x₁ =
      ((Ring.inverse (NormedSpace.exp (τ • fderiv ℝ net.drift (net.flow T x₀)) - 1)).comp
        (fderiv ℝ net.drift (net.flow T x₀))) (x₁ - net.flow T x₀) := by rfl

/-- Step-control explicit RHS equals `forwardExplicitRhs τ (flow (T - τ) x₀) x₁`. -/
theorem HopfieldNetwork.forwardStepExplicitRhs_eq_forwardExplicitRhs_flow (τ T : ℝ)
    (x₀ x₁ : EuclideanSpace ℝ (Fin d)) :
    net.forwardStepExplicitRhs τ T x₀ x₁ =
      net.forwardExplicitRhs τ (net.flow (T - τ) x₀) x₁ := by
  have hfl : net.flow τ (net.flow (T - τ) x₀) = net.flow T x₀ := by
    rw [← net.flow_add, add_sub_cancel]
  rw [net.forwardStepExplicitRhs_def, net.forwardExplicitRhs_def, hfl]

/-- Repaired `\label{thm:forward explicit nominal-state synthesis step function}` (L599–616):
sharp `O(τ³)` endpoint error under `O(τ)` target shift `‖x₁ τ - flow T x₀‖ ≤ C * τ`. -/
theorem HopfieldNetwork.isBigO_stepStateSol_sub_target_of_forwardStepExplicitRhs
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ τ in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) τ)
    (hshift : ∃ C, ∀ᶠ τ in 𝓝[>] 0, ‖x₁ τ - net.flow T x₀‖ ≤ C * τ)
    (hu : ∀ᶠ τ in 𝓝[>] 0, inputOp net.B (u_tilde τ) = net.forwardStepExplicitRhs τ T x₀ (x₁ τ)) :
    (fun τ ↦ net.stepStateSol τ T x₀ (u_tilde τ) T - x₁ τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ 3) := by
  rcases eq_or_ne d 0 with rfl | hd
  · refine Asymptotics.IsBigO.of_bound 0 (Filter.Eventually.of_forall fun τ ↦ ?_)
    have h0 : net.stepStateSol τ T x₀ (u_tilde τ) T - x₁ τ = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    simp
  · have : NeZero d := ⟨hd⟩
    obtain ⟨C₀, hC₀⟩ := hshift
    let C := max C₀ 0
    let R := Real.exp (net.driftLipschitzConst * (|T| + 1)) * ‖x₀‖
    have hR : 0 ≤ R := by positivity
    have hΛpos := net.driftLipschitzConst_pos
    obtain ⟨K, _, hK⟩ :=
      net.norm_stateSol_sub_target_le_of_forwardExplicitRhs hR (le_max_right C₀ 0)
    have hmem :
        Ioc 0 (min T (min 1 (1 / (2 * net.driftLipschitzConst)))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min hT (lt_min one_pos (by positivity)))
    refine Asymptotics.IsBigO.of_bound K ?_
    filter_upwards [hspec, hC₀, hu, eventually_mem_set.mpr hmem] with τ hsp hsh hut hτ
    have hτT : τ ≤ T := hτ.2.trans (min_le_left _ _)
    have hτ_mem : τ ∈ Ioc 0 (min 1 (1 / (2 * net.driftLipschitzConst))) :=
      ⟨hτ.1, hτ.2.trans (min_le_right _ _)⟩
    have hfl : net.flow τ (net.flow (T - τ) x₀) = net.flow T x₀ := by
      rw [← net.flow_add, add_sub_cancel]
    have hx₀_bd : ‖net.flow (T - τ) x₀‖ ≤ R := by
      refine (net.norm_flow_le (T - τ) x₀).trans ?_
      have hτ1 : |T - τ| ≤ |T| + 1 := by
        have hτ_le1 : τ ≤ 1 := hτ_mem.2.trans (min_le_left _ _)
        calc
          |T - τ| ≤ |T| + |τ| := abs_sub T τ
          _ ≤ |T| + 1 := by rw [abs_of_pos hτ.1]; linarith
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ1 net.driftLipschitzConst_pos.le))
        (norm_nonneg _)
    have hsh' : ‖x₁ τ - net.flow τ (net.flow (T - τ) x₀)‖ ≤ C * τ := by
      rw [hfl]
      exact hsh.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 0) hτ.1.le)
    have hsp' : SpectralNonResonance
        (-net.decayMatrix + net.W * net.actDerivDiag (net.flow τ (net.flow (T - τ) x₀))) τ := by
      rwa [hfl]
    have hut' : inputOp net.B (u_tilde τ) =
        net.forwardExplicitRhs τ (net.flow (T - τ) x₀) (x₁ τ) := by
      rwa [← net.forwardStepExplicitRhs_eq_forwardExplicitRhs_flow τ T x₀ (x₁ τ)]
    rw [net.stepStateSol_final hτ.1 hτT x₀ (u_tilde τ), Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hτ.1.le 3)]
    exact hK hτ_mem hx₀_bd hsh' hsp' hut'

/-- Repaired `\label{thm:forward explicit nominal-state synthesis step function}` (L599–616):
`O(τ²)` endpoint error order (`\label{eq:endpoints error forward nominal-state synthesis step
function}`, L614) under `O(τ)` target shift. -/
theorem HopfieldNetwork.isBigO_sq_stepStateSol_sub_target_of_forwardStepExplicitRhs
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ τ in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) τ)
    (hshift : ∃ C, ∀ᶠ τ in 𝓝[>] 0, ‖x₁ τ - net.flow T x₀‖ ≤ C * τ)
    (hu : ∀ᶠ τ in 𝓝[>] 0, inputOp net.B (u_tilde τ) = net.forwardStepExplicitRhs τ T x₀ (x₁ τ)) :
    (fun τ ↦ net.stepStateSol τ T x₀ (u_tilde τ) T - x₁ τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) := by
  refine (net.isBigO_stepStateSol_sub_target_of_forwardStepExplicitRhs
    hT x₀ x₁ u_tilde hspec hshift hu).trans (Asymptotics.IsBigO.of_bound 1 ?_)
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT zero_lt_one)] with τ hτ
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hτ.1.le 3),
    abs_of_nonneg (sq_nonneg τ)]
  nlinarith [sq_nonneg τ, hτ.1, hτ.2]

/-- `PiecewiseControl` endpoint bridge for repaired
`\label{thm:forward explicit nominal-state synthesis step function}` on `[0, T]` (`0 < T`). -/
theorem HopfieldNetwork.exists_piecewiseControl_isBigO_sub_target_of_forwardStepExplicitRhs
    {T : ℝ} (hT : 0 < T) (x₀ : EuclideanSpace ℝ (Fin d)) (x₁ : ℝ → EuclideanSpace ℝ (Fin d))
    (u_tilde : ℝ → EuclideanSpace ℝ (Fin k))
    (hspec : ∀ᶠ τ in 𝓝[>] 0, SpectralNonResonance
      (-net.decayMatrix + net.W * net.actDerivDiag (net.flow T x₀)) τ)
    (hshift : ∃ C, ∀ᶠ τ in 𝓝[>] 0, ‖x₁ τ - net.flow T x₀‖ ≤ C * τ)
    (hu : ∀ᶠ τ in 𝓝[>] 0, inputOp net.B (u_tilde τ) = net.forwardStepExplicitRhs τ T x₀ (x₁ τ)) :
    (fun τ ↦ if hτ : 0 < τ ∧ τ ≤ T
        then net.piecewiseTerminalState (stepPiecewiseControl hτ.1.le hτ.2 (u_tilde τ)) x₀ - x₁ τ
        else 0) =O[𝓝[>] 0] (fun τ ↦ τ ^ 3) := by
  refine (net.isBigO_stepStateSol_sub_target_of_forwardStepExplicitRhs
    hT x₀ x₁ u_tilde hspec hshift hu).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_mem_set.mpr (Ioc_mem_nhdsGT hT)] with τ hτ
  simp only [hτ.1, hτ.2, and_self, ↓reduceDIte]
  rw [← net.stepStateSol_eq_piecewiseTerminalState hτ.1 hτ.2 x₀ (u_tilde τ)]

end ForwardExplicitEndpointError

end Papers.arxiv_2410_17199
