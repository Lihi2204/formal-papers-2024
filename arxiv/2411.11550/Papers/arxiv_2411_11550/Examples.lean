module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yevgeniia Yevgenieva, Alexander Zuyev,
   Peter Benner, "Stability and decay rate estimates for a nonlinear dispersed flow reactor
   model with boundary control", arXiv:2411.11550, https://arxiv.org/abs/2411.11550, DOI:
   https://doi.org/10.23919/ECC65951.2025.11187013. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11550.Stability

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Numerical Parameters, Explicit Steady States, and Errata Witnesses

This file formalizes the mathematical constructions and benchmark parameters of Section 5
(`preprint.tex`, `arXiv:2411.11550`), together with intended-domain
non-vacuity witnesses and genuine steady-state counterexamples documenting the two errata in the
proof of `Theorem \ref{th2}`:

* `dftrPeclet`, `dftrPeclet_eq_values`, `dftrTheoreticalDecayRate_eq_values`,
  `dftrNumericalValues_wellPosed_and_stable`: Péclet number `Pe = v l / D_ax` and exact
  instantiation of the simulation parameter set `\eqref{values}` (`Pe = 4`, `D_ax = 0.0025`,
  `λ_T = 0.0025`).
* `dftrInitialProfile`, `exists_mem_dftrH2Submodule_initialProfile`: quadratic initial perturbation
  profile `\eqref{initial}` satisfying the closed-loop Danckwerts boundary conditions and strictly
  positive on `[0, l]` (`α < 1`), lifting to `dftrH2Submodule` and `dftrDomain`.
* `dftrSteadyStateLinear`, `dftrSteadyStateLinear_pos`, `dftrSteadyStateLinear_isSteadyState`:
  explicit `n = 1` steady-state solution `\overline{C}_A(x)` (`C_5`, `C_6`) satisfying
  `IsSteadyState` and strict positivity on `[0, l]`.
* `exists_isSteadyState_half`: existence via Picard--Lindelöf of a positive `n = 1 / 2`
  steady-state solution `\overline{C}_A` of `\eqref{dftr-ss}` on `[0, 1 / 4]` with
  `5 / 2 ≤ \overline{C}_A(x) ≤ 6` and `3 / 2 ≤ \overline{u}`.
* `dftrSteadyState_isOriginalDFTRSol_zero`, `exists_nonzero_dftrClassicalSol_energy_decay`,
  `exists_nonzero_dftrMildSol_values`: joint intended-domain non-vacuity checks instantiating
  `IsOriginalDFTRSol`, `IsDFTRClassicalSol`, `dftrClassicalSol_energy_le` (with `0 < dftrEnergy`),
  and a nonzero mild solution on `dftrSteadyStateLinear` and `dftrInitialProfile`.
* `dftrReaction_mu_r_counterexample_linear_steadyState`,
  `dftrReaction_not_lipschitz_half_steadyState`: specializations of the Section 4.1 counterexamples
  to genuine positive steady states `IsSteadyState`.

## Source correspondence

* `preprint.tex` (`arXiv:2411.11550`, Section 5: `\eqref{values}`,
  `Pe = v l / D_ax`, `\eqref{initial}`, linear `n = 1` steady state `C_5, C_6`, and `\lambda_T`).

## Formalization Notes

See `README.md#formalization-notes` for the two counterexamples instantiated here on genuine
positive steady states `IsSteadyState`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.Semigroups
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_11550

/-! ### Simulation parameters `\eqref{values}` and Péclet number -/

/-- Dimensionless Péclet number `Pe = v l / D_ax` from Section 5 of `preprint.tex`. -/
def dftrPeclet (v l Dax : ℝ) : ℝ :=
  v * l / Dax

/-- Definitional formula for `dftrPeclet`. -/
theorem dftrPeclet_def (v l Dax : ℝ) : dftrPeclet v l Dax = v * l / Dax := (rfl)

/-- For the Section 5 parameter set `\eqref{values}` (`v = 0.01`, `l = 1`, `D_ax = 0.0025`),
the Péclet number equals `4`. -/
theorem dftrPeclet_eq_values : dftrPeclet 0.01 1 0.0025 = 4 := by
  rw [dftrPeclet_def]
  norm_num

/-- For the Section 5 parameter set `\eqref{values}` (`v = 0.01`, `D_ax = 0.0025`), the
theoretical decay-rate lower bound `\eqref{decay-rate_lambda}` equals `λ_T = 0.0025`. -/
theorem dftrTheoreticalDecayRate_eq_values :
    dftrTheoreticalDecayRate 0.01 0.0025 = 0.0025 := by
  rw [dftrTheoreticalDecayRate_def]
  norm_num

/-- Well-posedness and exponential stability (`Theorem \ref{th2}`, `Theorem \ref{th3}`,
`\eqref{decay-rate_lambda}`) specialized to the simulation parameters `\eqref{values}`
(`k = 0.001`, `v = 0.01`, `T = 400`, `l = 1`, `D_ax = 0.0025`, `Pe = 4`, `λ_T = 0.0025`). -/
theorem dftrNumericalValues_wellPosed_and_stable {α n M ρ₀ : ℝ} (hα : α ≤ 1 / 2) (hn : 0 ≤ n)
    (hM : 0 ≤ M) (hρ₀ : 0 < ρ₀) {Cbar : ℝ → ℝ} (hC : ContinuousOn Cbar (Set.Icc 0 1))
    (ξ₀ : dftrL2 1) :
    ∃ ξ : ℝ → dftrL2 1,
      IsDFTRMildSol (l := 1) (Dax := 0.0025) (v := 0.01) (α := α)
        zero_lt_one (by norm_num) (by norm_num) hα 0.001 n M hn Cbar hC 400 ξ₀ ξ ∧
      (∀ η : ℝ → dftrL2 1,
        IsDFTRMildSol (l := 1) (Dax := 0.0025) (v := 0.01) (α := α)
          zero_lt_one (by norm_num) (by norm_num) hα 0.001 n M hn Cbar hC 400 ξ₀ η →
          Set.EqOn η ξ (Set.Icc 0 400)) ∧
      (let γ : ℝ := 0.01 / (2 * 0.0025)
       let e := dftrL2EquivWeighted zero_le_one hρ₀ γ
       ∀ t ∈ Set.Icc (0 : ℝ) 400, ‖e (ξ t)‖ ≤ Real.exp (-0.0025 * t) * ‖e ξ₀‖) := by
  obtain ⟨ξ, hξ, huniq⟩ := existsUnique_dftrMildSol (l := 1) (Dax := 0.0025) (v := 0.01)
    (α := α) (k := 0.001) (n := n) (M := M) (T := 400)
    zero_lt_one (by norm_num) (by norm_num) hα (by norm_num) hn (by norm_num) hC ξ₀
  refine ⟨ξ, hξ, huniq, ?_⟩
  intro γ e t ht
  have hdec := (dftrMildSol_weighted_norm_le zero_lt_one (by norm_num) (by norm_num) hα hρ₀
    (by norm_num) hn hM (by norm_num) hξ t ht).2
  rwa [dftrTheoreticalDecayRate_eq_values] at hdec

/-! ### Closed-loop initial profile `\eqref{initial}` -/

/-- Explicit quadratic initial condition
`w₀(x) = -(x - l)^2 / 2 + l * (l * v * (1 - α) + 2 * D_ax) / (2 * v * (1 - α))`
from `\eqref{initial}` (`preprint.tex`, Section 5). -/
def dftrInitialProfile (l Dax v α x : ℝ) : ℝ :=
  -(x - l) ^ 2 / 2 + l * (l * v * (1 - α) + 2 * Dax) / (2 * v * (1 - α))

/-- Definitional formula for `dftrInitialProfile`. -/
theorem dftrInitialProfile_def (l Dax v α x : ℝ) :
    dftrInitialProfile l Dax v α x =
      -(x - l) ^ 2 / 2 + l * (l * v * (1 - α) + 2 * Dax) / (2 * v * (1 - α)) := (rfl)

/-- `dftrInitialProfile` is `C²` on all of `ℝ` (hence on `[0, l]`). -/
theorem dftrInitialProfile_contDiff (l Dax v α : ℝ) :
    ContDiff ℝ 2 (dftrInitialProfile l Dax v α) := by
  unfold dftrInitialProfile
  exact (((contDiff_id.sub contDiff_const).pow 2).neg.div_const 2).add contDiff_const

/-- Exact derivative `w₀'(x) = -(x - l)` of `dftrInitialProfile`. -/
theorem hasDerivAt_dftrInitialProfile (l Dax v α x : ℝ) :
    HasDerivAt (dftrInitialProfile l Dax v α) (-(x - l)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ y - l) 1 x := (hasDerivAt_id x).sub_const l
  have h2 : HasDerivAt (fun y : ℝ ↦ -(y - l) ^ 2 / 2 +
      l * (l * v * (1 - α) + 2 * Dax) / (2 * v * (1 - α))) (-(2 * (x - l) ^ 1 * 1) / 2) x := by
    exact (((h1.pow 2).neg).div_const 2).add_const _
  unfold dftrInitialProfile
  exact h2.congr_deriv (by ring)

/-- Endpoint value `w₀(0) = l * D_ax / (v * (1 - α))` when `v ≠ 0` and `α ≠ 1`. -/
theorem dftrInitialProfile_zero (l Dax : ℝ) {v α : ℝ} (hv : v ≠ 0) (hα : α ≠ 1) :
    dftrInitialProfile l Dax v α 0 = l * Dax / (v * (1 - α)) := by
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  rw [dftrInitialProfile_def]
  field_simp
  ring

/-- `dftrInitialProfile` satisfies the Danckwerts boundary conditions
`(1 - α) w₀(0) = (D_ax / v) w₀'(0)` and `w₀'(l) = 0` for `l > 0`, `v ≠ 0`, `α ≠ 1`. -/
theorem dftrInitialProfile_bc {l Dax v α : ℝ} (hl : 0 < l) (hv : v ≠ 0) (hα : α ≠ 1) :
    (1 - α) * dftrInitialProfile l Dax v α 0 =
        (Dax / v) * derivWithin (dftrInitialProfile l Dax v α) (Set.Icc 0 l) 0 ∧
      derivWithin (dftrInitialProfile l Dax v α) (Set.Icc 0 l) l = 0 := by
  have hd0 : derivWithin (dftrInitialProfile l Dax v α) (Set.Icc 0 l) 0 = l := by
    have h := (hasDerivAt_dftrInitialProfile l Dax v α 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hl 0 (left_mem_Icc.mpr hl.le))
    simpa only [zero_sub, neg_neg] using h
  have hdl : derivWithin (dftrInitialProfile l Dax v α) (Set.Icc 0 l) l = 0 := by
    have h := (hasDerivAt_dftrInitialProfile l Dax v α l).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hl l (right_mem_Icc.mpr hl.le))
    simpa only [sub_self, neg_zero] using h
  rw [hd0, hdl, dftrInitialProfile_zero l Dax hv hα]
  have h1 : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  refine ⟨?_, rfl⟩
  field_simp

/-- Strict positivity `w₀(x) > 0` on `[0, l]` when `l > 0`, `D_ax > 0`, `v > 0`, `α < 1`. -/
theorem dftrInitialProfile_pos {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax) (hv : 0 < v)
    (hα : α < 1) {x : ℝ} (hx : x ∈ Set.Icc 0 l) :
    0 < dftrInitialProfile l Dax v α x := by
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  have hsq : (x - l) ^ 2 ≤ l ^ 2 := by
    have hle : |x - l| ≤ l := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    calc (x - l) ^ 2 = |x - l| ^ 2 := (sq_abs _).symm
      _ ≤ l ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
  have h0_pos : 0 < dftrInitialProfile l Dax v α 0 := by
    rw [dftrInitialProfile_zero l Dax hv.ne' hα.ne]
    exact div_pos (mul_pos hl hDax) (mul_pos hv h1)
  have h0_le : dftrInitialProfile l Dax v α 0 ≤ dftrInitialProfile l Dax v α x := by
    rw [dftrInitialProfile_def, dftrInitialProfile_def]
    linarith
  exact lt_of_lt_of_le h0_pos h0_le

/-- Lifting `\eqref{initial}` into `dftrH2Submodule hl Dax v α` and `dftrDomain hl Dax v α`,
inhabiting the linear operator domain with a concrete non-zero smooth element. -/
theorem exists_mem_dftrH2Submodule_initialProfile {l Dax v α : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hα : α < 1) :
    ∃ ξ ∈ dftrH2Submodule hl Dax v α,
      TauCeti.Wkp.value 2 ξ ∈ dftrDomain hl Dax v α ∧
      dftrVal0 hl ξ = l * Dax / (v * (1 - α)) ∧
      0 < dftrVal0 hl ξ := by
  obtain ⟨hbc0, hbcl⟩ := dftrInitialProfile_bc hl hv.ne' hα.ne
  obtain ⟨ξ, hξ, _, _, _, hv0, -⟩ := exists_mem_dftrH2Submodule_of_contDiffOn hl
    (dftrInitialProfile_contDiff l Dax v α).contDiffOn hbc0 hbcl
  have hdom : TauCeti.Wkp.value 2 ξ ∈ dftrDomain hl Dax v α :=
    (mem_dftrDomain_iff hl Dax v α _).mpr ⟨ξ, (mem_dftrH2Submodule_iff hl Dax v α ξ).mp hξ, rfl⟩
  rw [dftrInitialProfile_zero l Dax hv.ne' hα.ne] at hv0
  have h1 : 0 < 1 - α := sub_pos.mpr hα
  exact ⟨ξ, hξ, hdom, hv0, by rw [hv0]; exact div_pos (mul_pos hl hDax) (mul_pos hv h1)⟩

/-! ### Explicit linear (`n = 1`) steady-state solution (`Section 5`) -/

/-- Explicit linear (`n = 1`) steady-state concentration profile
`\overline{C}_A(x) = C_5 e^{(v + q)/(2 D_ax) x} + C_6 e^{(v - q)/(2 D_ax) x}`
from Section 5 of `preprint.tex`, where `q = √(v² + 4 D_ax k)`. -/
def dftrSteadyStateLinear (l Dax v k ubar x : ℝ) : ℝ :=
  let q := Real.sqrt (v ^ 2 + 4 * Dax * k)
  let D₁ := (v + q) ^ 2 * Real.exp (q * l / Dax) - (v - q) ^ 2
  let D₂ := (v + q) ^ 2 - (v - q) ^ 2 * Real.exp (-(q * l / Dax))
  let C₅ := -ubar * (2 * v * (v - q)) / D₁
  let C₆ := ubar * (2 * v * (v + q)) / D₂
  C₅ * Real.exp ((v + q) / (2 * Dax) * x) + C₆ * Real.exp ((v - q) / (2 * Dax) * x)

/-- Definitional formula for `dftrSteadyStateLinear`. -/
theorem dftrSteadyStateLinear_def (l Dax v k ubar x : ℝ) :
    dftrSteadyStateLinear l Dax v k ubar x =
      (let q := Real.sqrt (v ^ 2 + 4 * Dax * k)
       let D₁ := (v + q) ^ 2 * Real.exp (q * l / Dax) - (v - q) ^ 2
       let D₂ := (v + q) ^ 2 - (v - q) ^ 2 * Real.exp (-(q * l / Dax))
       let C₅ := -ubar * (2 * v * (v - q)) / D₁
       let C₆ := ubar * (2 * v * (v + q)) / D₂
       C₅ * Real.exp ((v + q) / (2 * Dax) * x) + C₆ * Real.exp ((v - q) / (2 * Dax) * x)) :=
  (rfl)

private lemma dftrSteadyStateLinear_denoms {l Dax v k : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hk : 0 ≤ k) :
    let q := Real.sqrt (v ^ 2 + 4 * Dax * k)
    let D₁ := (v + q) ^ 2 * Real.exp (q * l / Dax) - (v - q) ^ 2
    let D₂ := (v + q) ^ 2 - (v - q) ^ 2 * Real.exp (-(q * l / Dax))
    v ≤ q ∧ q ^ 2 = v ^ 2 + 4 * Dax * k ∧ 0 < D₁ ∧
      D₂ = Real.exp (-(q * l / Dax)) * D₁ ∧ 0 < D₂ := by
  intro q D₁ D₂
  have hq2 : q ^ 2 = v ^ 2 + 4 * Dax * k := Real.sq_sqrt (by positivity)
  have hvq : v ≤ q := Real.le_sqrt_of_sq_le (by nlinarith)
  have hq_pos : 0 < q := lt_of_lt_of_le hv hvq
  have hexp_ge : 1 ≤ Real.exp (q * l / Dax) := Real.one_le_exp (by positivity)
  have hdiff_sq : (v + q) ^ 2 - (v - q) ^ 2 = 4 * v * q := by ring
  have hD₁ : 0 < D₁ := by
    have h1 : (v + q) ^ 2 ≤ (v + q) ^ 2 * Real.exp (q * l / Dax) :=
      le_mul_of_one_le_right (sq_nonneg _) hexp_ge
    nlinarith [mul_pos hv hq_pos]
  have hD₂_eq : D₂ = Real.exp (-(q * l / Dax)) * D₁ := by
    dsimp only [D₁, D₂]
    rw [mul_sub, ← mul_assoc, mul_comm (Real.exp (-(q * l / Dax))) ((v + q) ^ 2), mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    ring
  have hD₂ : 0 < D₂ := by
    rw [hD₂_eq]
    exact mul_pos (Real.exp_pos _) hD₁
  exact ⟨hvq, hq2, hD₁, hD₂_eq, hD₂⟩

/-- Strict positivity of `dftrSteadyStateLinear` everywhere on `ℝ` when `l > 0`, `D_ax > 0`,
`v > 0`, `k ≥ 0`, and `\overline{u} > 0`. -/
theorem dftrSteadyStateLinear_pos {l Dax v k ubar : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hk : 0 ≤ k) (hubar : 0 < ubar) (x : ℝ) :
    0 < dftrSteadyStateLinear l Dax v k ubar x := by
  rw [dftrSteadyStateLinear_def]
  dsimp only
  let q := Real.sqrt (v ^ 2 + 4 * Dax * k)
  let D₁ := (v + q) ^ 2 * Real.exp (q * l / Dax) - (v - q) ^ 2
  let D₂ := (v + q) ^ 2 - (v - q) ^ 2 * Real.exp (-(q * l / Dax))
  obtain ⟨hvq, _, hD₁, _, hD₂⟩ := dftrSteadyStateLinear_denoms hl hDax hv hk
  have hD₁' : 0 < D₁ := hD₁
  have hD₂' : 0 < D₂ := hD₂
  have hq_ge : v ≤ q := hvq
  have hC₅ : 0 ≤ -ubar * (2 * v * (v - q)) / D₁ := by
    refine div_nonneg ?_ hD₁'.le
    have hneg : 0 ≤ -(v - q) := by linarith
    have hprod : 0 ≤ ubar * (2 * v * -(v - q)) :=
      mul_nonneg hubar.le (mul_nonneg (by linarith) hneg)
    linarith
  have hC₆ : 0 < ubar * (2 * v * (v + q)) / D₂ :=
    div_pos (mul_pos hubar (mul_pos (mul_pos two_pos hv) (by linarith))) hD₂'
  have ht1 : 0 ≤ (-ubar * (2 * v * (v - q)) / D₁) * Real.exp ((v + q) / (2 * Dax) * x) :=
    mul_nonneg hC₅ (Real.exp_pos _).le
  have ht2 : 0 < (ubar * (2 * v * (v + q)) / D₂) * Real.exp ((v - q) / (2 * Dax) * x) :=
    mul_pos hC₆ (Real.exp_pos _)
  change 0 < (-ubar * (2 * v * (v - q)) / D₁) * Real.exp ((v + q) / (2 * Dax) * x) +
      (ubar * (2 * v * (v + q)) / D₂) * Real.exp ((v - q) / (2 * Dax) * x)
  linarith

/-- The explicit function `dftrSteadyStateLinear l Dax v k ubar` solves the steady-state BVP
`\eqref{dftr-ss}` (`IsSteadyState`) for `n = 1` whenever `l > 0`, `D_ax > 0`, `v > 0`, `k ≥ 0`,
and `0 ≤ \overline{u}`. -/
theorem dftrSteadyStateLinear_isSteadyState {l Dax v k ubar : ℝ} (hl : 0 < l) (hDax : 0 < Dax)
    (hv : 0 < v) (hk : 0 ≤ k) (hubar : 0 ≤ ubar) :
    IsSteadyState l Dax v k 1 ubar (dftrSteadyStateLinear l Dax v k ubar) := by
  let q := Real.sqrt (v ^ 2 + 4 * Dax * k)
  let D₁ := (v + q) ^ 2 * Real.exp (q * l / Dax) - (v - q) ^ 2
  let D₂ := (v + q) ^ 2 - (v - q) ^ 2 * Real.exp (-(q * l / Dax))
  let C₅ := -ubar * (2 * v * (v - q)) / D₁
  let C₆ := ubar * (2 * v * (v + q)) / D₂
  let r₁ := (v + q) / (2 * Dax)
  let r₂ := (v - q) / (2 * Dax)
  obtain ⟨hvq, hq2, hD₁, hD₂_eq, hD₂⟩ := dftrSteadyStateLinear_denoms hl hDax hv hk
  have hfun : dftrSteadyStateLinear l Dax v k ubar =
      fun x ↦ C₅ * Real.exp (r₁ * x) + C₆ * Real.exp (r₂ * x) := by
    ext x
    rfl
  have hcd : ContDiff ℝ 2 (dftrSteadyStateLinear l Dax v k ubar) := by
    rw [hfun]
    exact (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)).add
      (contDiff_const.mul ((contDiff_const.mul contDiff_id).exp))
  have hnn : ∀ x ∈ Set.Icc 0 l, 0 ≤ dftrSteadyStateLinear l Dax v k ubar x := fun x _ ↦ by
    rcases hubar.eq_or_lt with rfl | hub
    · rw [dftrSteadyStateLinear_def]
      simp
    · exact (dftrSteadyStateLinear_pos hl hDax hv hk hub x).le
  have hderiv1 : ∀ x : ℝ, HasDerivAt (dftrSteadyStateLinear l Dax v k ubar)
      (C₅ * r₁ * Real.exp (r₁ * x) + C₆ * r₂ * Real.exp (r₂ * x)) x := fun x ↦ by
    rw [hfun]
    have hd1 : HasDerivAt (fun y ↦ C₅ * Real.exp (r₁ * y)) (C₅ * (Real.exp (r₁ * x) * r₁)) x := by
      have ha : HasDerivAt (fun y ↦ r₁ * y) r₁ x := by
        simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' x).const_mul r₁
      exact ((Real.hasDerivAt_exp (r₁ * x)).comp x ha).const_mul C₅
    have hd2 : HasDerivAt (fun y ↦ C₆ * Real.exp (r₂ * y)) (C₆ * (Real.exp (r₂ * x) * r₂)) x := by
      have ha : HasDerivAt (fun y ↦ r₂ * y) r₂ x := by
        simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' x).const_mul r₂
      exact ((Real.hasDerivAt_exp (r₂ * x)).comp x ha).const_mul C₆
    convert hd1.add hd2 using 1
    ring
  have hderiv_eq : deriv (dftrSteadyStateLinear l Dax v k ubar) =
      fun x ↦ C₅ * r₁ * Real.exp (r₁ * x) + C₆ * r₂ * Real.exp (r₂ * x) :=
    funext fun x ↦ (hderiv1 x).deriv
  have hderiv2 : ∀ x : ℝ, HasDerivAt (deriv (dftrSteadyStateLinear l Dax v k ubar))
      (C₅ * r₁ ^ 2 * Real.exp (r₁ * x) + C₆ * r₂ ^ 2 * Real.exp (r₂ * x)) x := fun x ↦ by
    rw [hderiv_eq]
    have hd1 : HasDerivAt (fun y ↦ C₅ * r₁ * Real.exp (r₁ * y))
        (C₅ * r₁ * (Real.exp (r₁ * x) * r₁)) x := by
      have ha : HasDerivAt (fun y ↦ r₁ * y) r₁ x := by
        simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' x).const_mul r₁
      exact ((Real.hasDerivAt_exp (r₁ * x)).comp x ha).const_mul (C₅ * r₁)
    have hd2 : HasDerivAt (fun y ↦ C₆ * r₂ * Real.exp (r₂ * y))
        (C₆ * r₂ * (Real.exp (r₂ * x) * r₂)) x := by
      have ha : HasDerivAt (fun y ↦ r₂ * y) r₂ x := by
        simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' x).const_mul r₂
      exact ((Real.hasDerivAt_exp (r₂ * x)).comp x ha).const_mul (C₆ * r₂)
    convert hd1.add hd2 using 1
    ring
  have hode : ∀ x ∈ Set.Ioo 0 l,
      Dax * iteratedDeriv 2 (dftrSteadyStateLinear l Dax v k ubar) x =
        v * deriv (dftrSteadyStateLinear l Dax v k ubar) x +
          k * (dftrSteadyStateLinear l Dax v k ubar x) ^ (1 : ℝ) := by
    intro x _
    rw [iteratedDeriv_succ, iteratedDeriv_one, (hderiv2 x).deriv, (hderiv1 x).deriv,
      Real.rpow_one, hfun]
    have hr₁_eq : Dax * r₁ ^ 2 = v * r₁ + k := by
      dsimp only [r₁]
      field_simp
      linear_combination hq2
    have hr₂_eq : Dax * r₂ ^ 2 = v * r₂ + k := by
      dsimp only [r₂]
      field_simp
      linear_combination hq2
    calc Dax * (C₅ * r₁ ^ 2 * Real.exp (r₁ * x) + C₆ * r₂ ^ 2 * Real.exp (r₂ * x))
        = C₅ * (Dax * r₁ ^ 2) * Real.exp (r₁ * x) +
            C₆ * (Dax * r₂ ^ 2) * Real.exp (r₂ * x) := by ring
      _ = C₅ * (v * r₁ + k) * Real.exp (r₁ * x) +
            C₆ * (v * r₂ + k) * Real.exp (r₂ * x) := by rw [hr₁_eq, hr₂_eq]
      _ = v * (C₅ * r₁ * Real.exp (r₁ * x) + C₆ * r₂ * Real.exp (r₂ * x)) +
            k * (C₅ * Real.exp (r₁ * x) + C₆ * Real.exp (r₂ * x)) := by ring
  have hD₁_ne : D₁ ≠ 0 := hD₁.ne'
  have hD₂_eq' : D₂ = Real.exp (-(q * l / Dax)) * D₁ := hD₂_eq
  have hC₆_rewrite : C₆ = ubar * (2 * v * (v + q)) * Real.exp (q * l / Dax) / D₁ := by
    dsimp only [C₆]
    rw [hD₂_eq', Real.exp_neg]
    have hexp_ne : Real.exp (q * l / Dax) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hD₁_ne, hexp_ne]
  have hbc0 : dftrSteadyStateLinear l Dax v k ubar 0 =
      ubar + (Dax / v) * derivWithin (dftrSteadyStateLinear l Dax v k ubar) (Set.Icc 0 l) 0 := by
    have hd0 : derivWithin (dftrSteadyStateLinear l Dax v k ubar) (Set.Icc 0 l) 0 =
        C₅ * r₁ + C₆ * r₂ := by
      have h := (hderiv1 0).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hl 0 (left_mem_Icc.mpr hl.le))
      simpa only [mul_zero, Real.exp_zero, mul_one] using h
    have hval0 : dftrSteadyStateLinear l Dax v k ubar 0 = C₅ + C₆ := by
      rw [hfun]
      simp only [mul_zero, Real.exp_zero, mul_one]
    rw [hd0, hval0, hC₆_rewrite]
    dsimp only [C₅, r₁, r₂]
    field_simp [hv.ne', hDax.ne', hD₁_ne]
    dsimp only [D₁]
    ring
  have hbcl : derivWithin (dftrSteadyStateLinear l Dax v k ubar) (Set.Icc 0 l) l = 0 := by
    have hdl : derivWithin (dftrSteadyStateLinear l Dax v k ubar) (Set.Icc 0 l) l =
        C₅ * r₁ * Real.exp (r₁ * l) + C₆ * r₂ * Real.exp (r₂ * l) :=
      (hderiv1 l).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hl l (right_mem_Icc.mpr hl.le))
    rw [hdl, hC₆_rewrite]
    have hexp_mul : Real.exp (q * l / Dax) * Real.exp (r₂ * l) = Real.exp (r₁ * l) := by
      rw [← Real.exp_add]
      congr 1
      dsimp only [r₁, r₂]
      field_simp [hDax.ne']
      ring
    calc C₅ * r₁ * Real.exp (r₁ * l) +
          ubar * (2 * v * (v + q)) * Real.exp (q * l / Dax) / D₁ * r₂ * Real.exp (r₂ * l)
        = (C₅ * r₁ + ubar * (2 * v * (v + q)) / D₁ * r₂) * Real.exp (r₁ * l) := by
          rw [← hexp_mul]
          ring
      _ = 0 := by
          have hcoef : C₅ * r₁ + ubar * (2 * v * (v + q)) / D₁ * r₂ = 0 := by
            dsimp only [C₅, r₁, r₂]
            field_simp [hD₁_ne, hDax.ne']
            ring
          rw [hcoef, zero_mul]
  exact (isSteadyState_iff l Dax v k 1 ubar _).mpr ⟨hcd.contDiffOn, hnn, hode, hbc0, hbcl⟩

/-! ### Positive fractional-order (`n = 1 / 2`) steady-state witness via Picard--Lindelöf -/

private lemma abs_clamp16_sub_le (a b : ℝ) :
    |max 1 (min a 6) - max 1 (min b 6)| ≤ |a - b| := by
  have h1 : |min a 6 - min b 6| ≤ |a - b| := by
    wlog hab : a ≤ b generalizing a b
    · rw [abs_sub_comm (min a 6), abs_sub_comm a b]
      exact this b a (le_of_not_ge hab)
    rw [abs_sub_comm (min a 6), abs_sub_comm a b,
      abs_of_nonneg (sub_nonneg.mpr (min_le_min_right 6 hab)),
      abs_of_nonneg (sub_nonneg.mpr hab)]
    rcases min_cases b 6 with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases min_cases a 6 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  have h2 : ∀ u w : ℝ, |max 1 u - max 1 w| ≤ |u - w| := fun u w ↦ by
    wlog huw : u ≤ w generalizing u w
    · rw [abs_sub_comm (max 1 u), abs_sub_comm u w]
      exact this w u (le_of_not_ge huw)
    rw [abs_sub_comm (max 1 u), abs_sub_comm u w,
      abs_of_nonneg (sub_nonneg.mpr (max_le_max_left 1 huw)),
      abs_of_nonneg (sub_nonneg.mpr huw)]
    rcases max_cases (1 : ℝ) w with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases max_cases (1 : ℝ) u with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
  exact (h2 (min a 6) (min b 6)).trans h1

private lemma abs_sqrt_sub_le_of_one_le {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| := by
  have hsum : 2 ≤ Real.sqrt a + Real.sqrt b := by
    have h1 : 1 ≤ Real.sqrt a := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ha
    have h2 : 1 ≤ Real.sqrt b := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hb
    linarith
  have hprod : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul,
      show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
        Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring,
      Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  nlinarith [abs_nonneg (Real.sqrt a - Real.sqrt b)]

/-- Existence of a genuine positive `n = 1 / 2` steady-state solution `\overline{C}_A` of
`\eqref{dftr-ss}` on `[0, 1 / 4]` with `D_ax = v = k = 1`, `3 / 2 ≤ \overline{u}`, and
`5 / 2 ≤ \overline{C}_A(x) ≤ 6` for all `x ∈ [0, 1 / 4]`. -/
theorem exists_isSteadyState_half :
    ∃ (ubar : ℝ) (Cbar : ℝ → ℝ),
      3 / 2 ≤ ubar ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 5 / 2 ≤ Cbar x ∧ Cbar x ≤ 6) ∧
      IsSteadyState (1 / 4) 1 1 1 (1 / 2) ubar Cbar := by
  let F : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (-sat 2 p.2, -(sat 2 p.2 + Real.sqrt (max 1 (min p.1 6))))
  have hF_norm : ∀ p : ℝ × ℝ, ‖F p‖ ≤ (5 : ℝ≥0) := fun p ↦ by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, abs_neg]
      exact (abs_sat_le (by norm_num) p.2).trans (by norm_num)
    · rw [Real.norm_eq_abs, abs_neg]
      have hs : |sat 2 p.2| ≤ 2 := abs_sat_le (by norm_num) p.2
      have hsq : Real.sqrt (max 1 (min p.1 6)) ≤ 3 := by
        have hle : max 1 (min p.1 6) ≤ 9 := max_le (by norm_num) ((min_le_right _ _).trans
          (by norm_num))
        calc Real.sqrt (max 1 (min p.1 6)) ≤ Real.sqrt 9 := Real.sqrt_le_sqrt hle
          _ = 3 := by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have htr := abs_add_le (sat 2 p.2) (Real.sqrt (max 1 (min p.1 6)))
      rw [abs_of_nonneg (Real.sqrt_nonneg _)] at htr
      norm_num
      linarith
  have hF_lip : LipschitzOnWith 2 F (Metric.closedBall ((4, 0) : ℝ × ℝ) (2 : ℝ≥0)) := by
    refine LipschitzOnWith.of_dist_le_mul fun p _ q _ ↦ ?_
    rw [Prod.dist_eq, NNReal.coe_ofNat]
    refine max_le ?_ ?_
    · rw [Real.dist_eq, show -sat 2 p.2 - -sat 2 q.2 = -(sat 2 p.2 - sat 2 q.2) by ring, abs_neg]
      have h1 : |sat 2 p.2 - sat 2 q.2| ≤ dist p q :=
        (abs_sat_sub_sat_le 2 p.2 q.2).trans ((le_max_right (dist p.1 q.1) (dist p.2 q.2)))
      linarith [dist_nonneg (x := p) (y := q)]
    · rw [Real.dist_eq, show -(sat 2 p.2 + Real.sqrt (max 1 (min p.1 6))) -
          -(sat 2 q.2 + Real.sqrt (max 1 (min q.1 6))) =
        -(sat 2 p.2 - sat 2 q.2) - (Real.sqrt (max 1 (min p.1 6)) -
          Real.sqrt (max 1 (min q.1 6))) by ring]
      have htr := abs_sub (-(sat 2 p.2 - sat 2 q.2))
        (Real.sqrt (max 1 (min p.1 6)) - Real.sqrt (max 1 (min q.1 6)))
      rw [abs_neg] at htr
      have h1 : |sat 2 p.2 - sat 2 q.2| ≤ dist p q :=
        (abs_sat_sub_sat_le 2 p.2 q.2).trans (le_max_right (dist p.1 q.1) (dist p.2 q.2))
      have h2 : |Real.sqrt (max 1 (min p.1 6)) - Real.sqrt (max 1 (min q.1 6))| ≤ dist p q :=
        (abs_sqrt_sub_le_of_one_le (le_max_left _ _) (le_max_left _ _)).trans
          ((abs_clamp16_sub_le p.1 q.1).trans (le_max_left (dist p.1 q.1) (dist p.2 q.2)))
      linarith
  have hpl : IsPicardLindelof (fun _ ↦ F)
      (tmin := (0 : ℝ)) (tmax := (1 / 4 : ℝ)) ⟨0, ⟨le_rfl, by norm_num⟩⟩
      ((4, 0) : ℝ × ℝ) (2 : ℝ≥0) 0 5 2 := by
    refine IsPicardLindelof.of_time_independent (fun p _ ↦ hF_norm p) hF_lip ?_
    norm_num
  obtain ⟨α, hα0, hα_deriv⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_bound : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      |(α t).1 - 4| ≤ 5 / 4 ∧ |(α t).2| ≤ 5 / 4 := fun t ht ↦ by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := α) (f' := fun s ↦ F (α s)) (s := Set.Icc (0 : ℝ) (1 / 4)) (C := 5)
      hα_deriv (fun s _ ↦ hF_norm (α s)) (convex_Icc 0 (1 / 4))
      (left_mem_Icc.mpr (by norm_num)) ht
    rw [hα0, sub_zero, Real.norm_of_nonneg ht.1, Prod.norm_def] at hmvt
    have h1 : ‖(α t - (4, 0)).1‖ ≤ 5 * t := (le_max_left _ _).trans hmvt
    have h2 : ‖(α t - (4, 0)).2‖ ≤ 5 * t := (le_max_right _ _).trans hmvt
    simp only [Prod.fst_sub, Prod.snd_sub, sub_zero, Real.norm_eq_abs] at h1 h2
    exact ⟨by linarith [ht.2], by linarith [ht.2]⟩
  have hα_box : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      11 / 4 ≤ (α t).1 ∧ (α t).1 ≤ 21 / 4 ∧ |(α t).2| ≤ 2 := fun t ht ↦ by
    obtain ⟨h1, h2⟩ := hα_bound t ht
    rw [abs_le] at h1
    exact ⟨by linarith, by linarith, by linarith⟩
  have hF_exact : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 4),
      F (α t) = (-(α t).2, -((α t).2 + Real.sqrt (α t).1)) := fun t ht ↦ by
    obtain ⟨h1, h2, h3⟩ := hα_box t ht
    dsimp only [F]
    rw [sat_eq_self_of_abs_le h3, min_eq_left (by linarith), max_eq_right (by linarith)]
  let Cbar : ℝ → ℝ := fun x ↦ (α (1 / 4 - x)).1
  let Cbar' : ℝ → ℝ := fun x ↦ (α (1 / 4 - x)).2
  let ubar : ℝ := Cbar 0 - Cbar' 0
  have hmap : Set.MapsTo (fun x : ℝ ↦ 1 / 4 - x) (Set.Icc 0 (1 / 4)) (Set.Icc 0 (1 / 4)) :=
    fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hflip : ∀ x : ℝ, HasDerivWithinAt (fun y : ℝ ↦ 1 / 4 - y) (-1) (Set.Icc 0 (1 / 4)) x :=
    fun x ↦ ((hasDerivAt_const x (1 / 4 : ℝ)).sub (hasDerivAt_id x) |>.congr_deriv
      (by ring)).hasDerivWithinAt
  have hCbar_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivWithinAt Cbar (Cbar' x) (Set.Icc 0 (1 / 4)) x := fun x hx ↦ by
    have hfst : HasDerivWithinAt (fun t ↦ (α t).1) (-(α (1 / 4 - x)).2)
        (Set.Icc 0 (1 / 4)) (1 / 4 - x) := by
      have hd := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := α (1 / 4 - x))).comp_hasDerivWithinAt
        (1 / 4 - x) (hα_deriv (1 / 4 - x) (hmap hx))
      rw [hF_exact (1 / 4 - x) (hmap hx)] at hd
      exact hd
    have hcomp := hfst.comp x (hflip x) hmap
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hcomp
  have hCbar'_deriv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4),
      HasDerivWithinAt Cbar' (Cbar' x + Real.sqrt (Cbar x)) (Set.Icc 0 (1 / 4)) x := fun x hx ↦ by
    have hsnd : HasDerivWithinAt (fun t ↦ (α t).2)
        (-((α (1 / 4 - x)).2 + Real.sqrt (α (1 / 4 - x)).1))
        (Set.Icc 0 (1 / 4)) (1 / 4 - x) := by
      have hd := (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)
        (p := α (1 / 4 - x))).comp_hasDerivWithinAt
        (1 / 4 - x) (hα_deriv (1 / 4 - x) (hmap hx))
      rw [hF_exact (1 / 4 - x) (hmap hx)] at hd
      exact hd
    have hcomp := hsnd.comp x (hflip x) hmap
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hcomp
  have hud : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) (1 / 4)) := uniqueDiffOn_Icc (by norm_num)
  have hCbar_dw : Set.EqOn (derivWithin Cbar (Set.Icc 0 (1 / 4))) Cbar' (Set.Icc 0 (1 / 4)) :=
    fun x hx ↦ (hCbar_deriv x hx).derivWithin (hud x hx)
  have hCbar'_dw : Set.EqOn (derivWithin Cbar' (Set.Icc 0 (1 / 4)))
      (fun x ↦ Cbar' x + Real.sqrt (Cbar x)) (Set.Icc 0 (1 / 4)) :=
    fun x hx ↦ (hCbar'_deriv x hx).derivWithin (hud x hx)
  have hCbar_cont : ContinuousOn Cbar (Set.Icc 0 (1 / 4)) :=
    HasDerivWithinAt.continuousOn hCbar_deriv
  have hCbar'_cont : ContinuousOn Cbar' (Set.Icc 0 (1 / 4)) :=
    HasDerivWithinAt.continuousOn hCbar'_deriv
  have hCbar'_cd1 : ContDiffOn ℝ 1 Cbar' (Set.Icc 0 (1 / 4)) := by
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun x hx ↦ (hCbar'_deriv x hx).differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hCbar'_cont.add (Real.continuous_sqrt.comp_continuousOn hCbar_cont)).congr hCbar'_dw
  have hCbar_cd2 : ContDiffOn ℝ 2 Cbar (Set.Icc 0 (1 / 4)) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun x hx ↦ (hCbar_deriv x hx).differentiableWithinAt, by simp, ?_⟩
    exact hCbar'_cd1.congr hCbar_dw
  have hbounds : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 5 / 2 ≤ Cbar x ∧ Cbar x ≤ 6 := fun x hx ↦ by
    obtain ⟨h1, h2, _⟩ := hα_box (1 / 4 - x) (hmap hx)
    exact ⟨by linarith, by linarith⟩
  have hubar : 3 / 2 ≤ ubar := by
    obtain ⟨h1, h2⟩ := hα_bound (1 / 4) (right_mem_Icc.mpr (by norm_num))
    rw [abs_le] at h1 h2
    dsimp only [ubar, Cbar, Cbar']
    rw [sub_zero]
    linarith
  have hode : ∀ x ∈ Set.Ioo (0 : ℝ) (1 / 4),
      1 * iteratedDeriv 2 Cbar x = 1 * deriv Cbar x + 1 * (Cbar x) ^ (1 / 2 : ℝ) := fun x hx ↦ by
    have hd1 : HasDerivAt Cbar (Cbar' x) x :=
      (hCbar_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hd2 : HasDerivAt Cbar' (Cbar' x + Real.sqrt (Cbar x)) x :=
      (hCbar'_deriv x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    have hderiv_ev : deriv Cbar =ᶠ[𝓝 x] Cbar' := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact ((hCbar_deriv y (Ioo_subset_Icc_self hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_ev.deriv_eq, hd2.deriv, hd1.deriv,
      ← Real.sqrt_eq_rpow]
    ring
  have hbc0 : Cbar 0 = ubar + (1 / 1) * derivWithin Cbar (Set.Icc 0 (1 / 4)) 0 := by
    rw [hCbar_dw (left_mem_Icc.mpr (by norm_num))]
    dsimp only [ubar]
    ring
  have hbcl : derivWithin Cbar (Set.Icc 0 (1 / 4)) (1 / 4) = 0 := by
    rw [hCbar_dw (right_mem_Icc.mpr (by norm_num))]
    dsimp only [Cbar']
    rw [sub_self, hα0]
  exact ⟨ubar, Cbar, hubar, hbounds,
    (isSteadyState_iff (1 / 4) 1 1 1 (1 / 2) ubar Cbar).mpr
      ⟨hCbar_cd2, fun x hx ↦ by linarith [(hbounds x hx).1], hode, hbc0, hbcl⟩⟩

/-! ### Intended-domain joint non-vacuity and steady-state errata counterexamples -/

/-- **Joint intended-domain non-vacuity of the classical PDE and energy-decay framework**:
for every admissible linear parameter tuple (`l > 0`, `D_ax > 0`, `v > 0`, `k ≥ 0`, `ubar > 0`,
`T ≥ 0`, `α ≤ 1/2`, `ρ₀ > 0`), the explicit non-constant positive steady state
`dftrSteadyStateLinear l Dax v k ubar` simultaneously inhabits `IsSteadyState`,
`IsOriginalDFTRSol` (`\eqref{dftr}`), `IsDFTRClassicalSol` (`\eqref{dftr1}`), and all hypotheses
of `dftrClassicalSol_energy_le` (`\eqref{exp_st}`). -/
theorem dftrSteadyState_isOriginalDFTRSol_zero {l Dax v k ubar T α ρ₀ : ℝ} (hl : 0 < l)
    (hDax : 0 < Dax) (hv : 0 < v) (hk : 0 ≤ k) (hubar : 0 < ubar) (hT : 0 ≤ T)
    (hα : α ≤ 1 / 2) (hρ₀ : 0 < ρ₀) :
    let Cbar := dftrSteadyStateLinear l Dax v k ubar
    let w : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    IsSteadyState l Dax v k 1 ubar Cbar ∧
      IsOriginalDFTRSol l Dax v k 1 T (fun x t ↦ w x t + Cbar x)
        (fun t ↦ dftrFeedbackControl α w t + ubar) ∧
      IsDFTRClassicalSol l Dax v k 1 T Cbar w (dftrFeedbackControl α w) ∧
      (let γ : ℝ := v / (2 * Dax)
       ∀ t ∈ Set.Icc 0 T,
         dftrEnergy l ρ₀ γ w t ≤ Real.exp (-(v ^ 2 / (4 * Dax)) * t) * dftrEnergy l ρ₀ γ w 0) := by
  intro Cbar w
  have hss : IsSteadyState l Dax v k 1 ubar Cbar :=
    dftrSteadyStateLinear_isSteadyState hl hDax hv hk hubar.le
  have hcl : IsDFTRClassicalSol l Dax v k 1 T Cbar w (dftrFeedbackControl α w) := by
    rw [isDFTRClassicalSol_iff]
    refine ⟨fun _ _ ↦ contDiffOn_const, fun x _ t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 t := hasDerivAt_const t 0
      convert h0 using 1
      have hd1 : deriv (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := deriv_const x 0
      have hd2 : iteratedDeriv 2 (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        simp [deriv_const]
      rw [hd1, hd2, zero_add]
      ring
    · have hd0 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 l) 0 = 0 :=
        congrFun (derivWithin_const (Set.Icc 0 l) (0 : ℝ)) 0
      have hdl : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 l) l = 0 :=
        congrFun (derivWithin_const (Set.Icc 0 l) (0 : ℝ)) l
      dsimp only [w]
      rw [hd0, hdl, dftrFeedbackControl_apply]
      exact ⟨by ring, rfl⟩
  have horig : IsOriginalDFTRSol l Dax v k 1 T (fun x t ↦ w x t + Cbar x)
      (fun t ↦ dftrFeedbackControl α w t + ubar) :=
    (originalDFTRSol_iff_dftrClassicalSol hl hss w (dftrFeedbackControl α w)).mpr
      ⟨fun _ _ x hx ↦ by simpa only [w, zero_add] using hss.nonneg x hx, hcl⟩
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Icc 0 T) :=
    continuousOn_const
  have hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      Dax * iteratedDerivWithin 2 (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 -
        v * derivWithin (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 + k * (Cbar p.1) ^ (1 : ℝ) -
        k * (w p.1 p.2 + Cbar p.1) ^ (1 : ℝ)) (Set.Icc 0 l ×ˢ Set.Ioo 0 T) := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp ↦ ?_
    have hd1 : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 l) p.1 = 0 :=
      congrFun (derivWithin_const (Set.Icc 0 l) (0 : ℝ)) p.1
    have hd2 : iteratedDerivWithin 2 (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 l) p.1 = 0 := by
      rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      have hconst : derivWithin (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 l) = fun _ ↦ 0 :=
        derivWithin_const (Set.Icc 0 l) (0 : ℝ)
      rw [hconst]
      exact congrFun (derivWithin_const (Set.Icc 0 l) (0 : ℝ)) p.1
    dsimp only [w]
    rw [hd1, hd2, zero_add]
    ring
  have hdec := dftrClassicalSol_energy_le hl hDax hv hα hk zero_le_one hρ₀ hT hss.nonneg hcl
    hw_cont hwt_cont (fun _ _ x hx ↦ by simpa only [w, zero_add] using hss.nonneg x hx)
  exact ⟨hss, horig, hcl, fun t ht ↦ (hdec t ht).1⟩

/-- **Nonzero classical eigenmode non-vacuity of `IsOriginalDFTRSol`, `IsDFTRClassicalSol`, and
`dftrClassicalSol_energy_le`**: on `[0, π / 2]` with `D_ax = 1`, `v = 2`, `k = 1`, `n = 1`, `α = 0`,
`ubar = 1`, `ρ₀ = 1`, and `T = 1`, the explicit separated-variables classical solution
`w(x, t) = exp(-3 t) * exp(x) * (cos x + sin x)` satisfies `IsOriginalDFTRSol`,
`IsDFTRClassicalSol`, `0 < dftrEnergy (π / 2) 1 1 w 0`, and the exponential energy decay estimate
`\eqref{exp_st}` on `[0, 1]`. -/
theorem exists_nonzero_dftrClassicalSol_energy_decay :
    let l : ℝ := Real.pi / 2
    let Cbar := dftrSteadyStateLinear l 1 2 1 1
    let w : ℝ → ℝ → ℝ := fun x t ↦ Real.exp (-3 * t) * (Real.exp x * (Real.cos x + Real.sin x))
    IsSteadyState l 1 2 1 1 1 Cbar ∧
      IsOriginalDFTRSol l 1 2 1 1 1 (fun x t ↦ w x t + Cbar x)
        (fun t ↦ dftrFeedbackControl 0 w t + 1) ∧
      IsDFTRClassicalSol l 1 2 1 1 1 Cbar w (dftrFeedbackControl 0 w) ∧
      0 < dftrEnergy l 1 1 w 0 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        dftrEnergy l 1 1 w t ≤ Real.exp (-t) * dftrEnergy l 1 1 w 0 := by
  intro l Cbar w
  have hl : 0 < l := by dsimp only [l]; positivity
  have hss : IsSteadyState l 1 2 1 1 1 Cbar :=
    dftrSteadyStateLinear_isSteadyState hl zero_lt_one two_pos zero_le_one zero_le_one
  let f : ℝ → ℝ := fun x ↦ Real.exp x * (Real.cos x + Real.sin x)
  have hf_deriv1 : ∀ x : ℝ, HasDerivAt f (2 * Real.exp x * Real.cos x) x := fun x ↦ by
    have h1 := (Real.hasDerivAt_exp x).mul ((Real.hasDerivAt_cos x).add (Real.hasDerivAt_sin x))
    refine h1.congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hf_deriv_eq : deriv f = fun x ↦ 2 * Real.exp x * Real.cos x :=
    funext fun x ↦ (hf_deriv1 x).deriv
  have hf_deriv2 : ∀ x : ℝ, HasDerivAt (deriv f) (2 * Real.exp x * (Real.cos x - Real.sin x)) x :=
    fun x ↦ by
      rw [hf_deriv_eq]
      have h1 := ((Real.hasDerivAt_exp x).const_mul 2).mul (Real.hasDerivAt_cos x)
      refine h1.congr_deriv ?_
      ring
  have hf_cd : ContDiff ℝ 2 f :=
    Real.contDiff_exp.mul (Real.contDiff_cos.add Real.contDiff_sin)
  have hdw1 : ∀ s x, x ∈ Set.Icc 0 l →
      derivWithin (fun y ↦ w y s) (Set.Icc 0 l) x =
        Real.exp (-3 * s) * (2 * Real.exp x * Real.cos x) := fun s x hx ↦ by
    have hd : HasDerivAt (fun y ↦ w y s) (Real.exp (-3 * s) * (2 * Real.exp x * Real.cos x)) x :=
      (hf_deriv1 x).const_mul (Real.exp (-3 * s))
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hl x hx)
  have hdw2 : ∀ s x, x ∈ Set.Icc 0 l →
      iteratedDerivWithin 2 (fun y ↦ w y s) (Set.Icc 0 l) x =
        Real.exp (-3 * s) * (2 * Real.exp x * (Real.cos x - Real.sin x)) := fun s x hx ↦ by
    have hcd_s : ContDiff ℝ 2 (fun y ↦ w y s) := contDiff_const.mul hf_cd
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hl) hcd_s.contDiffAt hx,
      iteratedDeriv_succ, iteratedDeriv_one]
    have hderiv_s : deriv (fun y ↦ w y s) = fun y ↦ Real.exp (-3 * s) * deriv f y := by
      ext y
      exact ((hf_deriv1 y).const_mul (Real.exp (-3 * s))).deriv.trans (by rw [(hf_deriv1 y).deriv])
    rw [hderiv_s]
    exact ((hf_deriv2 x).const_mul (Real.exp (-3 * s))).deriv
  have hcl : IsDFTRClassicalSol l 1 2 1 1 1 Cbar w (dftrFeedbackControl 0 w) := by
    rw [isDFTRClassicalSol_iff]
    refine ⟨fun t _ ↦ (contDiff_const.mul hf_cd).contDiffOn, fun x _ t _ ↦ ?_, fun t _ ↦ ?_⟩
    · have ht : HasDerivAt (fun s ↦ w x s) (-3 * w x t) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ -3 * s) (-3) t := by
          simpa only [smul_eq_mul, mul_one] using (hasDerivAt_id' t).const_mul (-3 : ℝ)
        have hexp : HasDerivAt (fun s ↦ Real.exp (-3 * s) * f x)
            (Real.exp (-3 * t) * -3 * f x) t :=
          ((Real.hasDerivAt_exp (-3 * t)).comp t hlin).mul_const (f x)
        refine hexp.congr_deriv ?_
        dsimp only [w, f]
        ring
      refine ht.congr_deriv ?_
      have hd1 : deriv (fun y ↦ w y t) x = Real.exp (-3 * t) * (2 * Real.exp x * Real.cos x) :=
        ((hf_deriv1 x).const_mul (Real.exp (-3 * t))).deriv
      have hd2 : iteratedDeriv 2 (fun y ↦ w y t) x =
          Real.exp (-3 * t) * (2 * Real.exp x * (Real.cos x - Real.sin x)) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hderiv_t : deriv (fun y ↦ w y t) = fun y ↦ Real.exp (-3 * t) * deriv f y := by
          ext y
          exact ((hf_deriv1 y).const_mul (Real.exp (-3 * t))).deriv.trans
            (by rw [(hf_deriv1 y).deriv])
        rw [hderiv_t]
        exact ((hf_deriv2 x).const_mul (Real.exp (-3 * t))).deriv
      rw [hd1, hd2, Real.rpow_one, Real.rpow_one]
      dsimp only [w]
      ring
    · rw [hdw1 t 0 (left_mem_Icc.mpr hl.le), hdw1 t l (right_mem_Icc.mpr hl.le),
        dftrFeedbackControl_apply]
      dsimp only [w, l]
      rw [Real.exp_zero, Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two]
      exact ⟨by ring, by ring⟩
  have hf_ge_one : ∀ x ∈ Set.Icc 0 l, 1 ≤ Real.cos x + Real.sin x := fun x hx ↦ by
    have hcos : 0 ≤ Real.cos x :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
    have hx_le : x ≤ Real.pi := by
      have hx2 : x ≤ Real.pi / 2 := hx.2
      linarith [Real.pi_pos]
    have hsin : 0 ≤ Real.sin x := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 hx_le
    have hsq : 1 ≤ (Real.cos x + Real.sin x) ^ 2 := by
      have hpyth := Real.sin_sq_add_cos_sq x
      nlinarith [mul_nonneg hcos hsin]
    nlinarith [hcos, hsin]
  have hw_pos : ∀ t x, x ∈ Set.Icc 0 l → 0 < w x t := fun t x hx ↦
    mul_pos (Real.exp_pos _) (mul_pos (Real.exp_pos _) (by linarith [hf_ge_one x hx]))
  have hsum_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc 0 l, 0 ≤ w x t + Cbar x :=
    fun t _ x hx ↦ add_nonneg (hw_pos t x hx).le (hss.nonneg x hx)
  have horig : IsOriginalDFTRSol l 1 2 1 1 1 (fun x t ↦ w x t + Cbar x)
      (fun t ↦ dftrFeedbackControl 0 w t + 1) :=
    (originalDFTRSol_iff_dftrClassicalSol hl hss w (dftrFeedbackControl 0 w)).mpr
      ⟨hsum_nn, hcl⟩
  have hw_cont : ContinuousOn (Function.uncurry w) (Set.Icc 0 l ×ˢ Set.Icc 0 1) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
      ((Real.continuous_exp.comp continuous_fst).mul
        ((Real.continuous_cos.comp continuous_fst).add
          (Real.continuous_sin.comp continuous_fst)))).continuousOn
  have hwt_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      1 * iteratedDerivWithin 2 (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 -
        2 * derivWithin (fun y ↦ w y p.2) (Set.Icc 0 l) p.1 + 1 * (Cbar p.1) ^ (1 : ℝ) -
        1 * (w p.1 p.2 + Cbar p.1) ^ (1 : ℝ)) (Set.Icc 0 l ×ˢ Set.Ioo 0 1) := by
    have hbase : ContinuousOn (fun p : ℝ × ℝ ↦ -3 * w p.1 p.2) (Set.Icc 0 l ×ˢ Set.Ioo 0 1) :=
      continuousOn_const.mul (hw_cont.mono (prod_mono_right Ioo_subset_Icc_self))
    refine hbase.congr fun p hp ↦ ?_
    rw [hdw2 p.2 p.1 hp.1, hdw1 p.2 p.1 hp.1, Real.rpow_one, Real.rpow_one]
    dsimp only [w]
    ring
  have hdec := dftrClassicalSol_energy_le hl zero_lt_one two_pos (by norm_num : (0 : ℝ) ≤ 1 / 2)
    zero_le_one zero_le_one zero_lt_one zero_le_one hss.nonneg hcl hw_cont hwt_cont
    (fun t ht ↦ hsum_nn t (Ioo_subset_Icc_self ht))
  have hE0_pos : 0 < dftrEnergy l 1 1 w 0 := by
    rw [dftrEnergy_def]
    have hint_ge : (∫ x in (0 : ℝ)..l, (1 : ℝ)) ≤
        ∫ x in (0 : ℝ)..l, dftrWeight 1 1 x * w x 0 ^ 2 := by
      refine intervalIntegral.integral_mono_on hl.le intervalIntegrable_const
        (ContinuousOn.intervalIntegrable ?_) fun x hx ↦ ?_
      · rw [Set.uIcc_of_le hl.le]
        have hρ : ContinuousOn (dftrWeight 1 1) (Set.Icc 0 l) := by
          have hcont : Continuous (fun x : ℝ ↦ (1 : ℝ) * Real.exp (-1 * x)) :=
            continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
          exact hcont.continuousOn.congr fun x _ ↦ dftrWeight_def 1 1 x
        exact hρ.mul ((contDiff_const.mul hf_cd).continuous.continuousOn.pow 2)
      · rw [dftrWeight_def]
        dsimp only [w]
        rw [mul_zero, Real.exp_zero, one_mul, one_mul, mul_pow, sq (Real.exp x), ← mul_assoc,
          ← mul_assoc, ← Real.exp_add, show -1 * x + x = 0 by ring, Real.exp_zero, one_mul]
        have hexp1 : 1 ≤ Real.exp x := Real.one_le_exp hx.1
        have hsq1 : 1 ≤ (Real.cos x + Real.sin x) ^ 2 := by nlinarith [hf_ge_one x hx]
        nlinarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at hint_ge
    linarith
  refine ⟨hss, horig, hcl, hE0_pos, fun t ht ↦ ?_⟩
  have h1 := (hdec t ht).1
  norm_num at h1
  exact h1

/-- **Joint intended-domain non-vacuity with nonzero initial perturbation**: for the exact Section 5
simulation parameters `\eqref{values}` (`l = 1`, `D_ax = 0.0025`, `v = 0.01`, `k = 0.001`,
`T = 400`, `Pe = 4`), linear steady state `dftrSteadyStateLinear`, and quadratic initial profile
`\eqref{initial}`, there is a nonzero element `ξ₀ ∈ dftrDomain` with `0 < ‖e ξ₀‖` and a unique
mild solution `ξ` satisfying the exponential decay estimate with `λ_T = 0.0025`. -/
theorem exists_nonzero_dftrMildSol_values {α M ρ₀ : ℝ} (hα : α ≤ 1 / 2) (hM : 0 ≤ M)
    (hρ₀ : 0 < ρ₀) :
    let Cbar := dftrSteadyStateLinear 1 0.0025 0.01 0.001 1
    let hC : ContinuousOn Cbar (Set.Icc 0 1) :=
      (dftrSteadyStateLinear_isSteadyState zero_lt_one (by norm_num) (by norm_num)
        (by norm_num) zero_le_one).continuousOn
    ∃ ξ₀ : dftrL2 1, ξ₀ ∈ dftrDomain zero_lt_one 0.0025 0.01 α ∧ ξ₀ ≠ 0 ∧
      ∃ ξ : ℝ → dftrL2 1,
        IsDFTRMildSol (l := 1) (Dax := 0.0025) (v := 0.01) (α := α)
          zero_lt_one (by norm_num) (by norm_num) hα 0.001 1 M zero_le_one Cbar hC 400 ξ₀ ξ ∧
        (let γ : ℝ := 0.01 / (2 * 0.0025)
         let e := dftrL2EquivWeighted zero_le_one hρ₀ γ
         0 < ‖e ξ₀‖ ∧
           ∀ t ∈ Set.Icc (0 : ℝ) 400, ‖e (ξ t)‖ ≤ Real.exp (-0.0025 * t) * ‖e ξ₀‖) := by
  intro Cbar hC
  have hα1 : α < 1 := by linarith
  obtain ⟨ξh, _, hdom, _, hv0pos⟩ := exists_mem_dftrH2Submodule_initialProfile
    (l := 1) (Dax := 0.0025) (v := 0.01) (α := α) zero_lt_one (by norm_num) (by norm_num) hα1
  let ξ₀ : dftrL2 1 := TauCeti.Wkp.value 2 ξh
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h0
    have hzero_val : dftrVal0 zero_lt_one ξh = 0 := by
      have hrep : TauCeti.W1p.intervalRepresentativeL (p := 2) zero_lt_one
          (TauCeti.Wkp.firstOrder 1 ξh) = 0 := by
        rw [TauCeti.W1p.intervalRepresentativeL_eq_iff, TauCeti.Wkp.value_firstOrder]
        have hval0 : (TauCeti.Wkp.value 2 ξh : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] 0 := by
          change (ξ₀ : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo 0 1)] 0
          rw [h0]
          exact Lp.coeFn_zero ℝ 2 _
        filter_upwards [hval0] with x hx
        simpa using hx
      rw [dftrVal0_eq, hrep]
      rfl
    linarith
  obtain ⟨ξ, hξ, _, hdec⟩ := dftrNumericalValues_wellPosed_and_stable hα zero_le_one hM hρ₀ hC ξ₀
  refine ⟨ξ₀, hdom, hξ₀_ne, ξ, hξ, ?_⟩
  intro γ e
  have he_ne : e ξ₀ ≠ 0 := fun h ↦ hξ₀_ne (e.injective (by rwa [map_zero]))
  exact ⟨norm_pos_iff.mpr he_ne, hdec⟩

/-- **Steady-state Erratum 1 (`μ_r` bound in proof of `Theorem \ref{th2}`)**: on the explicit
positive `n = 1` steady state `Cbar := dftrSteadyStateLinear (1 / 4) 1 1 1 1` (`IsSteadyState`),
the paper's bound `μ_r = k * 1 * √l * (M + B)^0 = 1 / 2` strictly underestimates the actual
`L²`-Lipschitz ratio `1` of `dftrReaction`. -/
theorem dftrReaction_mu_r_counterexample_linear_steadyState :
    let Cbar := dftrSteadyStateLinear (1 / 4) 1 1 1 1
    let hss := dftrSteadyStateLinear_isSteadyState (by norm_num : (0 : ℝ) < 1 / 4)
      zero_lt_one zero_lt_one zero_le_one zero_le_one
    IsSteadyState (1 / 4) 1 1 1 1 1 Cbar ∧
      ∀ B : ℝ,
        let μ_r : ℝ := 1 * 1 * Real.sqrt (1 / 4) * (1 + B) ^ ((1 : ℝ) - 1)
        ∃ ξ₁ ξ₂ : dftrL2 (1 / 4),
          μ_r * ‖ξ₁ - ξ₂‖ <
            ‖dftrReaction (1 / 4) 1 1 1 zero_le_one Cbar hss.continuousOn ξ₁ -
              dftrReaction (1 / 4) 1 1 1 zero_le_one Cbar hss.continuousOn ξ₂‖ := by
  intro Cbar hss
  refine ⟨hss, fun B ↦ ?_⟩
  exact dftrReaction_mu_r_counterexample_of_nonneg (by norm_num) (by norm_num) zero_lt_one
    zero_lt_one hss.continuousOn hss.nonneg

/-- **Steady-state Erratum 2 (failure of global Lipschitz continuity for `0 < n < 1`)**: there
exists a genuine positive `n = 1 / 2` steady-state solution `Cbar` of `\eqref{dftr-ss}` on
`[0, 1 / 4]` with `3 / 2 ≤ ubar` and `5 / 2 ≤ Cbar ≤ 6` for which the saturated reaction operator
`r` with `M = 7 > 6 ≥ sup Cbar` fails to satisfy any global Lipschitz bound on `L²(0, 1 / 4)`. -/
theorem dftrReaction_not_lipschitz_half_steadyState :
    ∃ (ubar : ℝ) (Cbar : ℝ → ℝ) (hss : IsSteadyState (1 / 4) 1 1 1 (1 / 2) ubar Cbar),
      0 < ubar ∧
      (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 < Cbar x) ∧
      ¬ ∃ L : ℝ, ∀ ξ₁ ξ₂ : dftrL2 (1 / 4),
        ‖dftrReaction (1 / 4) 1 (1 / 2) 7 (by norm_num) Cbar hss.continuousOn ξ₁ -
            dftrReaction (1 / 4) 1 (1 / 2) 7 (by norm_num) Cbar hss.continuousOn ξ₂‖ ≤
          L * ‖ξ₁ - ξ₂‖ := by
  obtain ⟨ubar, Cbar, hubar, hbounds, hss⟩ := exists_isSteadyState_half
  refine ⟨ubar, Cbar, hss, by linarith, fun x hx ↦ by linarith [(hbounds x hx).1], ?_⟩
  exact dftrReaction_not_lipschitz_half (B := 6) (by norm_num) zero_lt_one (by norm_num)
    hss.continuousOn hss.nonneg (fun x hx ↦ (hbounds x hx).2)

end Papers.arxiv_2411_11550

end
