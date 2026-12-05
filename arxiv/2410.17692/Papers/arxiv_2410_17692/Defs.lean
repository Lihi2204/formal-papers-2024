module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edwin Fong, Andrew Yiu, "Asymptotics for
   parametric martingale posteriors", arXiv:2410.17692, https://arxiv.org/abs/2410.17692, DOI:
   https://doi.org/10.1093/biomet/asag007. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.StableSlutsky
public import PaperLib.Probability.CentralLimitTheorem.TailSumCLT
public import PaperLib.Probability.CentralLimitTheorem.UniformIntegrability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.PSeries

/-!
# Parametric Martingale Posteriors: Definitions, Assumptions, and Resampling Processes

This module defines the mathematical objects, regularity assumptions, recursive predictive
resampling dynamics, hybrid Gaussian-corrected posterior approximation, double-indexed
Bernstein–von Mises arrays, and multivariate/regression extensions from Edwin Fong and Andrew Yiu,
*"Asymptotics for parametric martingale posteriors"* (`arXiv:2410.17692v1`, Sections 2–5 and
Appendices B–G).

## Main declarations

* `UnivariateParametricModel`, `UnivariateParametricModel.naturalGrad`,
  `SatisfiesExistenceAssumption`: parametric density family `{p_θ : θ ∈ Θ}`, score function
  `s(θ, y)`, Fisher information `ℐ(θ)`, natural gradient `Z(θ, y) = ℐ(θ)⁻¹ s(θ, y)`, and
  regularity conditions (`\ref{as:existence}`).
* `RobbinsMonroSteps`, `invStep`, `tailInvSqSum`: Robbins–Monro step-size conditions
  (`\ref{eq:alpha}`) and the harmonic tail sum `r_N^2 = ∑_{i=N+1}^∞ i⁻²`.
* `PredictiveResamplingProcess`, `SatisfiesUIAssumption`, `SatisfiesFourthMomentPolyBound`,
  `approxPredVar`, `hybridPosteriorSample`: recursive stochastic-approximation predictive
  resampling (`\ref{eq:sgd}`), square natural-gradient uniform integrability (`\ref{as:UI}`),
  fourth-moment polynomial growth (`\ref{prop:Z4}`), asymptotic variance approximation
  `\widehat{V}_N^2` (`\ref{eq:pred_as_var}`), and Algorithm 1 (`\ref{alg:hybrid}`).
* `SatisfiesBvMAssumption`, `DoubleIndexedResamplingArray`: Bernstein–von Mises smoothness and
  uniform integrability assumptions (`\ref{as:bvm}`) and double-indexed resampling arrays
  `θ_{n, i}` (`Section \ref{sec:bvm}`).
* `MultivariateParametricModel`, `SatisfiesExistenceMv`, `SatisfiesUIMv`,
  `SatisfiesFourthMomentPolyBoundMv`, `SatisfiesBvMMv`, `MultivariateResamplingProcess`,
  `RegressionParametricModel`, `SatisfiesExistenceReg`, `SatisfiesUIReg`,
  `SatisfiesFourthMomentPolyBoundReg`, `SatisfiesBvMReg1`, `SatisfiesBvMReg2`: multivariate and
  fixed-design regression setups (`Section 5`, `Appendices F–G`).

## Source correspondence

* Section 2 (`\ref{as:existence}`, `\ref{eq:sgd}`, `\ref{eq:alpha}`):
  `UnivariateParametricModel`, `SatisfiesExistenceAssumption`, `RobbinsMonroSteps`,
  `PredictiveResamplingProcess`.
* Section 3 (`\ref{as:UI}`, `\ref{eq:Z}`, `\ref{prop:Z4}`, `\ref{eq:pred_as_var}`,
  `\ref{alg:hybrid}`): `SatisfiesUIAssumption`, `SatisfiesFourthMomentPolyBound`, `approxPredVar`,
  `hybridPosteriorSample`.
* Section 4 (`\ref{as:bvm}`, `Section \ref{sec:bvm}`): `SatisfiesBvMAssumption`,
  `DoubleIndexedResamplingArray`.
* Section 5 & Appendices F–G (`\ref{as:existence_mv}`, `\ref{as:UI_mv}`, `\ref{prop:Z4_mv}`,
  `\ref{as:bvm_mv}`, `\ref{as:existence_reg}`, `\ref{as:UI_reg}`, `\ref{corr:Z4_reg}`,
  `\ref{app:as:bvm_reg}`, `\ref{app:as:bvm_reg2}`): multivariate and regression structures.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2410_17692

/-! ### 1. Univariate Parametric Families and Regularity Assumptions -/

/-- A one-dimensional parametric family `{p_θ(y) : θ ∈ Θ}` on a measurable sample space `(𝒴, μ)`,
equipped with score function `s(θ, y) = ∂ log p_θ(y) / ∂θ` and Fisher information `ℐ(θ)`. -/
structure UnivariateParametricModel (𝒴 : Type*) [MeasurableSpace 𝒴] where
  /-- Parameter space `Θ ⊆ ℝ`. -/
  Θ : Set ℝ
  /-- Dominating reference measure `μ` on `𝒴` (e.g., Lebesgue or counting measure). -/
  μ : Measure 𝒴
  /-- Predictive density `p_θ(y)` with respect to `μ`. -/
  p : ℝ → 𝒴 → ℝ
  /-- Score function `s(θ, y) = ∂ log p_θ(y) / ∂θ`. -/
  s : ℝ → 𝒴 → ℝ
  /-- Fisher information `ℐ(θ) = E_θ[s(θ, Y)^2]`. -/
  fisherInfo : ℝ → ℝ
  /-- Measurability of `y ↦ p θ y`. -/
  measurable_p : ∀ θ, Measurable (p θ)
  /-- Joint measurability of `(θ, y) ↦ s θ y`. -/
  measurable_s_uncurry : Measurable (Function.uncurry s)
  /-- Measurability of `θ ↦ ℐ(θ)`. -/
  measurable_fisherInfo : Measurable fisherInfo
  /-- Nonnegativity of the predictive density for `θ ∈ Θ`. -/
  p_nonneg : ∀ θ ∈ Θ, ∀ y, 0 ≤ p θ y
  /-- Normalization `∫ y, p_θ(y) dμ(y) = 1` for `θ ∈ Θ`. -/
  integral_p_eq_one : ∀ θ ∈ Θ, ∫ y, p θ y ∂μ = 1

/-- Natural gradient / efficient influence function `Z(θ, y) = ℐ(θ)⁻¹ s(θ, y)` (`\ref{eq:Z}`). -/
noncomputable def UnivariateParametricModel.naturalGrad {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (θ : ℝ) (y : 𝒴) : ℝ :=
  (M.fisherInfo θ)⁻¹ * M.s θ y

@[simp]
lemma UnivariateParametricModel.naturalGrad_apply {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (θ : ℝ) (y : 𝒴) :
    M.naturalGrad θ y = (M.fisherInfo θ)⁻¹ * M.s θ y := rfl

lemma UnivariateParametricModel.measurable_s {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (θ : ℝ) : Measurable (M.s θ) :=
  M.measurable_s_uncurry.comp (measurable_const.prodMk measurable_id)

lemma UnivariateParametricModel.measurable_naturalGrad_uncurry {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) : Measurable (Function.uncurry M.naturalGrad) :=
  (M.measurable_fisherInfo.inv.comp measurable_fst).mul M.measurable_s_uncurry

lemma UnivariateParametricModel.measurable_naturalGrad {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (θ : ℝ) : Measurable (M.naturalGrad θ) :=
  measurable_const.mul (M.measurable_s θ)

/-- **Assumption 1 (`\ref{as:existence}`)**: for every `θ ∈ Θ`, the score function has mean zero
under `p_θ`, its second moment equals `ℐ(θ)`, `ℐ` is continuous at `θ`, and `ℐ(θ) > 0`. -/
structure SatisfiesExistenceAssumption {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) : Prop where
  /-- Integrability of `y ↦ s(θ, y) p_θ(y)`. -/
  integrable_score : ∀ θ ∈ M.Θ, Integrable (fun y ↦ M.s θ y * M.p θ y) M.μ
  /-- Zero mean score `E_θ[s(θ, Y)] = 0`. -/
  integral_score_eq_zero : ∀ θ ∈ M.Θ, ∫ y, M.s θ y * M.p θ y ∂M.μ = 0
  /-- Square-integrability of the score under `p_θ`. -/
  integrable_score_sq : ∀ θ ∈ M.Θ, Integrable (fun y ↦ M.s θ y ^ 2 * M.p θ y) M.μ
  /-- Fisher information identity `ℐ(θ) = E_θ[s(θ, Y)^2]`. -/
  fisherInfo_eq : ∀ θ ∈ M.Θ, M.fisherInfo θ = ∫ y, M.s θ y ^ 2 * M.p θ y ∂M.μ
  /-- Continuity of `ℐ` on `Θ`. -/
  continuousAt_fisherInfo : ∀ θ ∈ M.Θ, ContinuousAt M.fisherInfo θ
  /-- Strict positivity `ℐ(θ) > 0` on `Θ`. -/
  fisherInfo_pos : ∀ θ ∈ M.Θ, 0 < M.fisherInfo θ

lemma SatisfiesExistenceAssumption.continuousAt_inv_fisherInfo {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ : ℝ} (hθ : θ ∈ M.Θ) :
    ContinuousAt (fun t ↦ (M.fisherInfo t)⁻¹) θ :=
  (hEx.continuousAt_fisherInfo θ hθ).inv₀ (hEx.fisherInfo_pos θ hθ).ne'

lemma SatisfiesExistenceAssumption.integral_naturalGrad_eq_zero {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ : ℝ} (hθ : θ ∈ M.Θ) :
    ∫ y, M.naturalGrad θ y * M.p θ y ∂M.μ = 0 := by
  have heq : (fun y ↦ M.naturalGrad θ y * M.p θ y) =
      fun y ↦ (M.fisherInfo θ)⁻¹ * (M.s θ y * M.p θ y) := by
    ext y; simp [UnivariateParametricModel.naturalGrad, mul_assoc]
  rw [heq, integral_const_mul, hEx.integral_score_eq_zero θ hθ, mul_zero]

lemma SatisfiesExistenceAssumption.integral_naturalGrad_sq_eq_inv {𝒴 : Type*} [MeasurableSpace 𝒴]
    {M : UnivariateParametricModel 𝒴} (hEx : SatisfiesExistenceAssumption M)
    {θ : ℝ} (hθ : θ ∈ M.Θ) :
    ∫ y, M.naturalGrad θ y ^ 2 * M.p θ y ∂M.μ = (M.fisherInfo θ)⁻¹ := by
  have heq : (fun y ↦ M.naturalGrad θ y ^ 2 * M.p θ y) =
      fun y ↦ ((M.fisherInfo θ)⁻¹) ^ 2 * (M.s θ y ^ 2 * M.p θ y) := by
    ext y; simp [UnivariateParametricModel.naturalGrad]; ring
  rw [heq, integral_const_mul, ← hEx.fisherInfo_eq θ hθ]
  have hpos := (hEx.fisherInfo_pos θ hθ).ne'
  field_simp [hpos]

/-! ### 2. Robbins–Monro Step Sizes and Tail Sums -/

/-- Canonical step size `α_N = N⁻¹` from `\ref{eq:sgd}`. -/
noncomputable def invStep (N : ℕ) : ℝ := (N : ℝ)⁻¹

lemma invStep_def (N : ℕ) : invStep N = (N : ℝ)⁻¹ := rfl

/-- Canonical squared tail sum `r_N^2 = ∑_{i=N+1}^∞ i⁻²` from Theorem 1 (`\ref{th:pred_CLT}`) and
Theorem 2 (`\ref{th:bvm}`). -/
noncomputable def tailInvSqSum (N : ℕ) : ℝ := ∑' j : ℕ, ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2

lemma tailInvSqSum_def (N : ℕ) : tailInvSqSum N = ∑' j : ℕ, ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2 := rfl

/-- Robbins–Monro step-size condition (`\ref{eq:alpha}`): `α_N ≥ 0`, `∑_{N > n} α_N = ∞`, and
`∑_{N > n} α_N^2 < ∞`. -/
structure RobbinsMonroSteps (α : ℕ → ℝ) (n : ℕ) : Prop where
  /-- Nonnegativity of step sizes beyond `n`. -/
  nonneg : ∀ N > n, 0 ≤ α N
  /-- Divergence of the step-size sum `∑_{N > n} α_N = ∞`. -/
  not_summable : ¬Summable (fun k : ℕ ↦ α (n + 1 + k))
  /-- Square-summability `∑_{N > n} α_N^2 < ∞`. -/
  summable_sq : Summable (fun k : ℕ ↦ α (n + 1 + k) ^ 2)

/-- Tail sum of squared step sizes `∑_{i=N+1}^∞ α_i^2`. -/
noncomputable def tailStepSqSum (α : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, α (N + 1 + j) ^ 2

lemma tailStepSqSum_def (α : ℕ → ℝ) (N : ℕ) :
    tailStepSqSum α N = ∑' j : ℕ, α (N + 1 + j) ^ 2 := rfl

lemma tailStepSqSum_invStep (N : ℕ) : tailStepSqSum invStep N = tailInvSqSum N := rfl

private lemma hasSum_inv_sub_inv_succ (m : ℕ) (hm : 1 ≤ m) :
    HasSum (fun j : ℕ ↦ ((m + j : ℕ) : ℝ)⁻¹ - ((m + 1 + j : ℕ) : ℝ)⁻¹) (m : ℝ)⁻¹ := by
  have ht_add : Tendsto (fun k : ℕ ↦ m + k) atTop atTop :=
    (tendsto_add_atTop_nat m).congr fun k ↦ Nat.add_comm k m
  have hlim : Tendsto (fun k : ℕ ↦ (m : ℝ)⁻¹ - ((m + k : ℕ) : ℝ)⁻¹)
      atTop (𝓝 ((m : ℝ)⁻¹ - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht_add))
  rw [sub_zero] at hlim
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun j ↦ ?_) _).mpr ?_
  · have hmpos : (0 : ℝ) < ((m + j : ℕ) : ℝ) := by
      have : 1 ≤ m + j := by omega
      exact_mod_cast (by omega : 0 < m + j)
    have hle : ((m + 1 + j : ℕ) : ℝ)⁻¹ ≤ ((m + j : ℕ) : ℝ)⁻¹ :=
      inv_anti₀ hmpos (by exact_mod_cast (by omega : m + j ≤ m + 1 + j))
    linarith
  · refine hlim.congr fun k ↦ ?_
    induction k with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_range_succ, ← ih]
        have hcast : ((m + (k + 1) : ℕ) : ℝ) = ((m + 1 + k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m + (k + 1) = m + 1 + k)
        rw [hcast]; ring

lemma summable_tailInvSqSum (N : ℕ) : Summable (fun j : ℕ ↦ ((N + 1 + j : ℕ) : ℝ)⁻¹ ^ 2) := by
  have h1 : Summable (fun k : ℕ ↦ ((1 + 1 + k : ℕ) : ℝ)⁻¹ ^ 2) := by
    have htel := (hasSum_inv_sub_inv_succ 1 le_rfl).summable
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_) htel
    have ha : (0 : ℝ) < ((1 + k : ℕ) : ℝ) := by positivity
    have hb : (0 : ℝ) < ((1 + 1 + k : ℕ) : ℝ) := by positivity
    have hab : ((1 + k : ℕ) : ℝ) + 1 = ((1 + 1 + k : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + k + 1 = 1 + 1 + k)
    rw [inv_sub_inv ha.ne' hb.ne', ← hab, add_sub_cancel_left, one_div, inv_pow]
    have hmul : ((1 + k : ℕ) : ℝ) * (((1 + k : ℕ) : ℝ) + 1) ≤
        (((1 + k : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
    exact inv_anti₀ (by positivity) hmul
  have h0 : Summable (fun k : ℕ ↦ ((k : ℝ))⁻¹ ^ 2) := by
    rw [← summable_nat_add_iff 2]
    refine h1.congr fun k ↦ ?_
    have hcast : ((1 + 1 + k : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 + 1 + k = k + 2)
    rw [hcast]
  refine ((summable_nat_add_iff (N + 1)).mpr h0).congr fun j ↦ ?_
  have hcast : ((j + (N + 1) : ℕ) : ℝ) = ((N + 1 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : j + (N + 1) = N + 1 + j)
  rw [hcast]

lemma tailInvSqSum_pos (N : ℕ) : 0 < tailInvSqSum N := by
  refine (summable_tailInvSqSum N).tsum_pos (fun j ↦ by positivity) 0 ?_
  positivity

/-- Integral-test telescoping bounds `(N + 1)⁻¹ ≤ r_N^2 ≤ N⁻¹` for `1 ≤ N` (`Appendix B.3`,
line 1119, and `Appendix C`, line 1208). -/
lemma inv_succ_le_tailInvSqSum (N : ℕ) : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ tailInvSqSum N := by
  have htel := hasSum_inv_sub_inv_succ (N + 1) (by omega)
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) htel.summable (summable_tailInvSqSum N)
  have ha : (0 : ℝ) < ((N + 1 + j : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((N + 2 + j : ℕ) : ℝ) := by positivity
  have hab : ((N + 1 + j : ℕ) : ℝ) + 1 = ((N + 2 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N + 1 + j + 1 = N + 2 + j)
  rw [inv_sub_inv ha.ne' hb.ne', ← hab, add_sub_cancel_left, one_div, inv_pow]
  have hmul : ((N + 1 + j : ℕ) : ℝ) ^ 2 ≤
      ((N + 1 + j : ℕ) : ℝ) * (((N + 1 + j : ℕ) : ℝ) + 1) := by nlinarith
  exact inv_anti₀ (by positivity) hmul

lemma tailInvSqSum_le_inv {N : ℕ} (hN : 1 ≤ N) : tailInvSqSum N ≤ (N : ℝ)⁻¹ := by
  have htel := hasSum_inv_sub_inv_succ N hN
  rw [← htel.tsum_eq]
  refine Summable.tsum_le_tsum (fun j ↦ ?_) (summable_tailInvSqSum N) htel.summable
  have ha : (0 : ℝ) < ((N + j : ℕ) : ℝ) := by positivity
  have hb : (0 : ℝ) < ((N + 1 + j : ℕ) : ℝ) := by positivity
  have hab : ((N + j : ℕ) : ℝ) + 1 = ((N + 1 + j : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N + j + 1 = N + 1 + j)
  rw [inv_sub_inv ha.ne' hb.ne', ← hab, add_sub_cancel_left, one_div, inv_pow]
  have hmul : ((N + j : ℕ) : ℝ) * (((N + j : ℕ) : ℝ) + 1) ≤
      (((N + j : ℕ) : ℝ) + 1) ^ 2 := by nlinarith
  exact inv_anti₀ (by positivity) hmul

lemma tendsto_nat_mul_tailInvSqSum :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * tailInvSqSum N) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ ↦ (N : ℝ) / ((N : ℝ) + 1))
    (h := fun _ ↦ 1) ?_ tendsto_const_nhds ?_ ?_
  · have h1 : Tendsto (fun N : ℕ ↦ 1 - 1 / ((N : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [sub_zero] at h1
    refine h1.congr fun N ↦ ?_
    have hp : (N : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hp]; ring
  · filter_upwards [eventually_ge_atTop 1] with N _
    have hlow : ((N + 1 : ℕ) : ℝ)⁻¹ ≤ tailInvSqSum N := inv_succ_le_tailInvSqSum N
    have hcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by norm_cast
    rw [hcast] at hlow
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg N)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hup : tailInvSqSum N ≤ (N : ℝ)⁻¹ := tailInvSqSum_le_inv hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    calc (N : ℝ) * tailInvSqSum N ≤ (N : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hup hNpos.le
      _ = 1 := mul_inv_cancel₀ hNpos.ne'

lemma robbinsMonroSteps_invStep (n : ℕ) : RobbinsMonroSteps invStep n where
  nonneg N _ := inv_nonneg.mpr (Nat.cast_nonneg N)
  not_summable hsum := by
    have h1 : Summable (fun k : ℕ ↦ 1 / (k : ℝ)) :=
      (summable_nat_add_iff (n + 1)).mp (hsum.congr fun k ↦ by simp [invStep, one_div]; ring)
    exact Real.not_summable_one_div_natCast h1
  summable_sq := summable_tailInvSqSum n

/-! ### 3. Predictive Resampling Dynamics, Assumption 2, and Hybrid Approximation -/

/-- A predictive resampling stochastic process `(θ_N, Y_N)_{N > n}` starting from initial parameter
`θ_init ∈ Θ` at sample size `n`, following `\ref{eq:sgd}` with step sizes `α_N` and predictive
densities `p_{θ_{N-1}}`. -/
structure PredictiveResamplingProcess {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) {Ω : Type*} [MeasurableSpace Ω] where
  /-- Predictive resampling probability measure `P` (conditional on observed `Y_{1:n}`). -/
  P : Measure Ω
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- Filtration `ℱ_N = σ(Y_{n+1}, ..., Y_N)` (`ℱ_k = ℱ_n` for `k ≤ n`). -/
  ℱ : Filtration ℕ ‹MeasurableSpace Ω›
  /-- Number of observed samples `n`. -/
  n : ℕ
  /-- Initial parameter estimate `θ_n ∈ Θ`. -/
  θ_init : ℝ
  /-- Membership `θ_init ∈ Θ`. -/
  θ_init_mem : θ_init ∈ M.Θ
  /-- Learning-rate sequence `α_N` (`α_N = N⁻¹` in `\ref{eq:sgd}`). -/
  α : ℕ → ℝ
  /-- Robbins–Monro condition `\ref{eq:alpha}` on `α`. -/
  robbinsMonro : RobbinsMonroSteps α n
  /-- Imputed observation sequence `Y_N`. -/
  Y : ℕ → Ω → 𝒴
  /-- Parameter trajectory `θ_N`. -/
  θ : ℕ → Ω → ℝ
  /-- Adaptedness of `Y_N` to `ℱ_N`. -/
  stronglyMeasurable_Y : ∀ N, Measurable[ℱ N] (Y N)
  /-- Adaptedness of `θ_N` to `ℱ_N`. -/
  stronglyMeasurable_θ : ∀ N, StronglyMeasurable[ℱ N] (θ N)
  /-- Parameter trajectory stays in `Θ`. -/
  θ_mem : ∀ N ω, θ N ω ∈ M.Θ
  /-- Initial condition `θ_k = θ_n` for `k ≤ n`. -/
  θ_eq_init : ∀ k ≤ n, ∀ ω, θ k ω = θ_init
  /-- Recursive natural-gradient update `\ref{eq:sgd}` for `N > n`. -/
  update_eq : ∀ N > n, ∀ ω,
    θ N ω = θ (N - 1) ω + α N * M.naturalGrad (θ (N - 1) ω) (Y N ω)
  /-- Predictive resampling law `Y_{N+1} | ℱ_N ~ p_{θ_N} dμ` for `N ≥ n`: for every jointly
  measurable function `g : ℝ → 𝒴 → ℝ` that is `p_θ`-integrable for all `θ ∈ Θ`, `g(θ_N, Y_{N+1})`
  is `P`-integrable and its `ℱ_N`-conditional expectation equals
  `∫ y, g(θ_N, y) p_{θ_N}(y) dμ(y)`. -/
  condExp_predictive : ∀ N ≥ n, ∀ g : ℝ → 𝒴 → ℝ, Measurable (Function.uncurry g) →
    (∀ θ ∈ M.Θ, Integrable (fun y ↦ g θ y * M.p θ y) M.μ) →
    Integrable (fun ω ↦ g (θ N ω) (Y (N + 1) ω)) P ∧
      P[fun ω ↦ g (θ N ω) (Y (N + 1) ω) | ℱ N] =ᵐ[P]
        fun ω ↦ ∫ y, g (θ N ω) y * M.p (θ N ω) y ∂M.μ

attribute [instance] PredictiveResamplingProcess.isProbabilityMeasure

/-- The natural-gradient sequence `Z_N = ℐ(θ_{N-1})⁻¹ s(θ_{N-1}, Y_N)` (`\ref{eq:Z}`). -/
noncomputable def PredictiveResamplingProcess.naturalGradSeq {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) : ℝ :=
  M.naturalGrad (proc.θ (N - 1) ω) (proc.Y N ω)

lemma PredictiveResamplingProcess.naturalGradSeq_def {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    proc.naturalGradSeq N ω = M.naturalGrad (proc.θ (N - 1) ω) (proc.Y N ω) := rfl

/-- The martingale difference sequence `X_N = θ_N - θ_{N-1}` for `N > n` (and `0` for `N ≤ n`). -/
noncomputable def PredictiveResamplingProcess.diffSeq {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) : ℝ :=
  if proc.n < N then proc.θ N ω - proc.θ (N - 1) ω else 0

lemma PredictiveResamplingProcess.diffSeq_def {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    proc.diffSeq N ω = if proc.n < N then proc.θ N ω - proc.θ (N - 1) ω else 0 := rfl

/-- **Assumption 2 (`\ref{as:UI}`)**: `(Z_N^2)_{N > n}` is uniformly integrable under predictive
resampling starting from `θ_n`. -/
def SatisfiesUIAssumption {𝒴 Ω : Type*} [MeasurableSpace 𝒴] [MeasurableSpace Ω]
    {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) : Prop :=
  IsUnifIntegrable (fun k : ℕ ↦ fun ω ↦ proc.naturalGradSeq (proc.n + 1 + k) ω ^ 2)
    (fun _ ↦ proc.P)

/-- Fourth-moment polynomial growth condition of **Proposition 1 (`\ref{prop:Z4}`)**:
`E_θ[Z(θ, Y)^4] ≤ B + C θ^4` for all `θ ∈ Θ` with nonnegative constants `B, C`. -/
def SatisfiesFourthMomentPolyBound {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ θ ∈ M.Θ, Integrable (fun y ↦ M.naturalGrad θ y ^ 4 * M.p θ y) M.μ ∧
      ∫ y, M.naturalGrad θ y ^ 4 * M.p θ y ∂M.μ ≤ B + C * θ ^ 4

/-- Predictable tail quadratic variation `V_N^2 = ∑_{i=N+1}^∞ α_i^2 ℐ(θ_{i-1})⁻¹`
(`\ref{th:pred_CLT}`). -/
noncomputable def PredictiveResamplingProcess.predCondVar {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) : ℝ :=
  ∑' j : ℕ, proc.α (N + 1 + j) ^ 2 * (M.fisherInfo (proc.θ (N + j) ω))⁻¹

lemma PredictiveResamplingProcess.predCondVar_def {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) (ω : Ω) :
    proc.predCondVar N ω =
      ∑' j : ℕ, proc.α (N + 1 + j) ^ 2 * (M.fisherInfo (proc.θ (N + j) ω))⁻¹ := rfl

/-- Unconditional tail variance `s_N^2 = ∑_{i=N+1}^∞ α_i^2 E[ℐ(θ_{i-1})⁻¹]`
(`\ref{th:pred_CLT}`). -/
noncomputable def PredictiveResamplingProcess.predUncondVar {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) : ℝ :=
  ∑' j : ℕ, proc.α (N + 1 + j) ^ 2 * ∫ ω, (M.fisherInfo (proc.θ (N + j) ω))⁻¹ ∂proc.P

lemma PredictiveResamplingProcess.predUncondVar_def {𝒴 Ω : Type*}
    [MeasurableSpace 𝒴] [MeasurableSpace Ω] {M : UnivariateParametricModel 𝒴}
    (proc : PredictiveResamplingProcess M (Ω := Ω)) (N : ℕ) :
    proc.predUncondVar N =
      ∑' j : ℕ, proc.α (N + 1 + j) ^ 2 * ∫ ω, (M.fisherInfo (proc.θ (N + j) ω))⁻¹ ∂proc.P := rfl

/-- Asymptotic predictive variance estimator `\widehat{V}_N^2 = ℐ(θ_N)⁻¹ ∑_{i=N+1}^∞ α_i^2`
(`\ref{eq:pred_as_var}`; note that in the paper's index convention `\sum_{i=N}^\infty i^{-2}` vs
`\sum_{i=N+1}^\infty i^{-2}` are asymptotically equivalent; we use the exact remaining tail sum
`∑_{i=N+1}^∞ α_i^2` matching `V_N^2`). -/
noncomputable def approxPredVar {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (α : ℕ → ℝ) (θ_N : ℝ) (N : ℕ) : ℝ :=
  (M.fisherInfo θ_N)⁻¹ * tailStepSqSum α N

lemma approxPredVar_def {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (α : ℕ → ℝ) (θ_N : ℝ) (N : ℕ) :
    approxPredVar M α θ_N N = (M.fisherInfo θ_N)⁻¹ * tailStepSqSum α N := rfl

/-- **Algorithm 1 (`\ref{alg:hybrid}`)**: hybrid predictive resampling posterior draw
`\widehat{θ}_∞ = θ_N + \widehat{V}_N ε` given finite trajectory value `θ_N` and standard normal
innovation `ε ~ N(0, 1)`. -/
noncomputable def hybridPosteriorSample {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (α : ℕ → ℝ) (θ_N ε : ℝ) (N : ℕ) : ℝ :=
  θ_N + Real.sqrt (approxPredVar M α θ_N N) * ε

/-! ### 4. Bernstein–von Mises Assumptions and Double-Indexed Arrays -/

/-- **Assumption 3 (`\ref{as:bvm}`)**: `ℐ(θ)⁻¹` is continuously differentiable in a neighborhood of
`θ^*`, and the fourth-moment growth condition of Proposition 1 (`\ref{prop:Z4}`) holds. -/
def SatisfiesBvMAssumption {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) (θ_star : ℝ) : Prop :=
  (∃ r > 0, Metric.ball θ_star r ⊆ M.Θ ∧
    ContDiffOn ℝ 1 (fun θ ↦ (M.fisherInfo θ)⁻¹) (Metric.ball θ_star r)) ∧
  SatisfiesFourthMomentPolyBound M

/-- Double-indexed predictive resampling family (`Section \ref{sec:bvm}`, eqs. 470–473): for each
sample size `n ≥ 1`, a predictive resampling process `row n` starting at `θ_{n, 0} = θ_init n`
with step sizes `(n + i)⁻¹` (`i ≥ 1`), so `θ_{n, i} = θ_{n, i - 1} + (n + i)⁻¹ Z_{n, i}`. -/
structure DoubleIndexedResamplingArray {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : UnivariateParametricModel 𝒴) where
  /-- Row-dependent probability spaces `(Ω_n, ℱ_{n, ·}, P_n)`. -/
  Ω : ℕ → Type*
  /-- Measurable space structure on `Ω_n`. -/
  instMeas : ∀ n, MeasurableSpace (Ω n)
  /-- Initial estimator sequence `θ_n` at sample size `n`. -/
  θ_init : ℕ → ℝ
  /-- Predictive resampling process at sample size `n` starting from `θ_{n, 0} = θ_init n`. -/
  row : ∀ n, PredictiveResamplingProcess M (Ω := Ω n)
  /-- Row `n` starts at index `0` with initial parameter `θ_init n`. -/
  row_n_eq_zero : ∀ n, (row n).n = 0
  /-- Row `n` has initial value `θ_init n`. -/
  row_init_eq : ∀ n, (row n).θ_init = θ_init n
  /-- Row `n` uses step sizes `α_{n, i} = (n + i)⁻¹` for `i ≥ 1`. -/
  row_step_eq : ∀ n i, (row n).α i = ((n + i : ℕ) : ℝ)⁻¹

attribute [instance] DoubleIndexedResamplingArray.instMeas

/-! ### 5. Multivariate and Regression Parametric Models (`Section 5` & `Appendices F–G`) -/

/-- A `p`-dimensional parametric family `{p_θ(y) : θ ∈ Θ ⊆ ℝ^p}` with score vector
`s(θ, y) ∈ ℝ^p` and `p × p` Fisher information matrix `ℐ(θ)`. -/
structure MultivariateParametricModel (p : ℕ) (𝒴 : Type*) [MeasurableSpace 𝒴] where
  /-- Parameter space `Θ ⊆ EuclideanSpace ℝ (Fin p)`. -/
  Θ : Set (EuclideanSpace ℝ (Fin p))
  /-- Dominating reference measure `μ` on `𝒴`. -/
  μ : Measure 𝒴
  /-- Predictive density `p_θ(y)`. -/
  density : EuclideanSpace ℝ (Fin p) → 𝒴 → ℝ
  /-- Score vector `s(θ, y) = ∇_θ log p_θ(y)`. -/
  score : EuclideanSpace ℝ (Fin p) → 𝒴 → EuclideanSpace ℝ (Fin p)
  /-- `p × p` Fisher information matrix `ℐ(θ)`. -/
  fisherInfo : EuclideanSpace ℝ (Fin p) → Matrix (Fin p) (Fin p) ℝ
  /-- Measurability of `y ↦ p_θ(y)`. -/
  measurable_density : ∀ θ, Measurable (density θ)
  /-- Measurability of `y ↦ s(θ, y)`. -/
  measurable_score : ∀ θ, Measurable (score θ)
  /-- Nonnegativity of `p_θ(y)` on `Θ`. -/
  density_nonneg : ∀ θ ∈ Θ, ∀ y, 0 ≤ density θ y
  /-- Normalization `∫ y, p_θ(y) dμ(y) = 1` on `Θ`. -/
  integral_density_eq_one : ∀ θ ∈ Θ, ∫ y, density θ y ∂μ = 1

/-- Multivariate natural gradient `Z(θ, y) = ℐ(θ)⁻¹ s(θ, y) ∈ ℝ^p`. -/
noncomputable def MultivariateParametricModel.naturalGrad {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) :
    EuclideanSpace ℝ (Fin p) :=
  Matrix.toEuclideanLin (M.fisherInfo θ)⁻¹ (M.score θ y)

lemma MultivariateParametricModel.naturalGrad_def {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) (θ : EuclideanSpace ℝ (Fin p)) (y : 𝒴) :
    M.naturalGrad θ y = Matrix.toEuclideanLin (M.fisherInfo θ)⁻¹ (M.score θ y) := rfl

/-- **Assumption F.1 (`\ref{as:existence_mv}`)**: multivariate score mean zero, Fisher information
matrix identity `ℐ(θ) = E_θ[s(θ, Y) s(θ, Y)^T]`, continuity, and positive definiteness of `ℐ(θ)`. -/
structure SatisfiesExistenceMv {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) : Prop where
  /-- Coordinatewise score integrability. -/
  integrable_score : ∀ θ ∈ M.Θ, ∀ j : Fin p,
    Integrable (fun y ↦ M.score θ y j * M.density θ y) M.μ
  /-- Coordinatewise zero mean score `E_θ[s_j(θ, Y)] = 0`. -/
  integral_score_eq_zero : ∀ θ ∈ M.Θ, ∀ j : Fin p,
    ∫ y, M.score θ y j * M.density θ y ∂M.μ = 0
  /-- Entrywise square integrability of the outer product `s s^T`. -/
  integrable_score_outer : ∀ θ ∈ M.Θ, ∀ j k : Fin p,
    Integrable (fun y ↦ M.score θ y j * M.score θ y k * M.density θ y) M.μ
  /-- Fisher information matrix identity `ℐ(θ)_{jk} = E_θ[s_j(θ, Y) s_k(θ, Y)]`. -/
  fisherInfo_eq : ∀ θ ∈ M.Θ, ∀ j k : Fin p,
    M.fisherInfo θ j k = ∫ y, M.score θ y j * M.score θ y k * M.density θ y ∂M.μ
  /-- Entrywise continuity of `ℐ` on `Θ`. -/
  continuousAt_fisherInfo : ∀ θ ∈ M.Θ, ∀ j k : Fin p, ContinuousAt (fun t ↦ M.fisherInfo t j k) θ
  /-- Positive definiteness of `ℐ(θ)` on `Θ`. -/
  fisherInfo_posDef : ∀ θ ∈ M.Θ, (M.fisherInfo θ).PosDef

/-- Fourth-moment norm growth condition of **Proposition F.1 (`\ref{prop:Z4_mv}`)**:
`E_θ[‖Z(θ, Y)‖^4] ≤ B + C ‖θ‖^4`. -/
def SatisfiesFourthMomentPolyBoundMv {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) : Prop :=
  ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ θ ∈ M.Θ, Integrable (fun y ↦ ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y) M.μ ∧
      ∫ y, ‖M.naturalGrad θ y‖ ^ 4 * M.density θ y ∂M.μ ≤ B + C * ‖θ‖ ^ 4

/-- **Assumption F.3 (`\ref{as:bvm_mv}`)**: `θ ↦ ℐ(θ)⁻¹` is continuously differentiable in a
neighborhood of `θ^*`, and Proposition F.1 (`\ref{prop:Z4_mv}`) holds. -/
def SatisfiesBvMMv {p : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : MultivariateParametricModel p 𝒴) (θ_star : EuclideanSpace ℝ (Fin p)) : Prop :=
  (∃ r > 0, Metric.ball θ_star r ⊆ M.Θ ∧
    ∀ j k : Fin p, ContDiffOn ℝ 1 (fun θ ↦ (M.fisherInfo θ)⁻¹ j k) (Metric.ball θ_star r)) ∧
  SatisfiesFourthMomentPolyBoundMv M

/-- Fixed-design regression parametric family `{p_θ(y | x) : θ ∈ Θ ⊆ ℝ^p}` with covariates
`x ∈ ℝ^q`, score `s(θ, y; x)`, per-covariate Fisher information `ℐ(θ; x)`, and sample-size-`n`
preconditioner `\widehat{ℐ}_n(θ) = n⁻¹ ∑_{i=1}^n ℐ(θ; X_i)` (`Section 5.2` & `Appendix G`). -/
structure RegressionParametricModel (p q : ℕ) (𝒴 : Type*) [MeasurableSpace 𝒴] where
  /-- Parameter space `Θ ⊆ EuclideanSpace ℝ (Fin p)`. -/
  Θ : Set (EuclideanSpace ℝ (Fin p))
  /-- Dominating reference measure `μ` on `𝒴`. -/
  μ : Measure 𝒴
  /-- Fixed covariate sequence `(X_i)_{i ≥ 1}` (0-indexed: `X_seq i` is `X_{i+1}`). -/
  X_seq : ℕ → EuclideanSpace ℝ (Fin q)
  /-- Conditional predictive density `p_θ(y | x)`. -/
  density : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → 𝒴 → ℝ
  /-- Conditional score vector `s(θ, y; x) = ∇_θ log p_θ(y | x)`. -/
  score : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → 𝒴 → EuclideanSpace ℝ (Fin p)
  /-- Per-covariate Fisher information `ℐ(θ; x)`. -/
  fisherInfoAt : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q) → Matrix (Fin p) (Fin p) ℝ
  /-- Measurability of `y ↦ p_θ(y | x)`. -/
  measurable_density : ∀ θ x, Measurable (density θ x)
  /-- Measurability of `y ↦ s(θ, y; x)`. -/
  measurable_score : ∀ θ x, Measurable (score θ x)
  /-- Nonnegativity of `p_θ(y | x)` on `Θ`. -/
  density_nonneg : ∀ θ ∈ Θ, ∀ x y, 0 ≤ density θ x y
  /-- Normalization `∫ y, p_θ(y | x) dμ(y) = 1` on `Θ`. -/
  integral_density_eq_one : ∀ θ ∈ Θ, ∀ x, ∫ y, density θ x y ∂μ = 1

/-- Empirical average Fisher information `\widehat{ℐ}_n(θ) = n⁻¹ ∑_{i=1}^n ℐ(θ; X_i)`
(`\ref{as:existence_reg}`). -/
noncomputable def RegressionParametricModel.estFisherInfo {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : RegressionParametricModel p q 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M.fisherInfoAt θ (M.X_seq i)

lemma RegressionParametricModel.estFisherInfo_def {p q : ℕ} {𝒴 : Type*}
    [MeasurableSpace 𝒴] (M : RegressionParametricModel p q 𝒴) (n : ℕ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    M.estFisherInfo n θ = (n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, M.fisherInfoAt θ (M.X_seq i) := rfl

/-- **Assumption G.1 (`\ref{as:existence_reg}`)**: at sample size `n`, `s(θ, Y; x)` has conditional
mean zero for every `x`, `ℐ(θ; x) = E_θ[s s^T | x]`, and `\widehat{ℐ}_n(θ)` is continuous and
positive definite on `Θ`. -/
structure SatisfiesExistenceReg {p q : ℕ} {𝒴 : Type*} [MeasurableSpace 𝒴]
    (M : RegressionParametricModel p q 𝒴) (n : ℕ) : Prop where
  /-- Coordinatewise score integrability given `x`. -/
  integrable_score : ∀ θ ∈ M.Θ, ∀ x, ∀ j : Fin p,
    Integrable (fun y ↦ M.score θ x y j * M.density θ x y) M.μ
  /-- Zero conditional mean score `E_θ[s_j(θ, Y; x)] = 0`. -/
  integral_score_eq_zero : ∀ θ ∈ M.Θ, ∀ x, ∀ j : Fin p,
    ∫ y, M.score θ x y j * M.density θ x y ∂M.μ = 0
  /-- Entrywise square integrability given `x`. -/
  integrable_score_outer : ∀ θ ∈ M.Θ, ∀ x, ∀ j k : Fin p,
    Integrable (fun y ↦ M.score θ x y j * M.score θ x y k * M.density θ x y) M.μ
  /-- Per-covariate Fisher information identity `ℐ(θ; x)_{jk} = E_θ[s_j s_k | x]`. -/
  fisherInfoAt_eq : ∀ θ ∈ M.Θ, ∀ x, ∀ j k : Fin p,
    M.fisherInfoAt θ x j k = ∫ y, M.score θ x y j * M.score θ x y k * M.density θ x y ∂M.μ
  /-- Entrywise continuity of `\widehat{ℐ}_n` on `Θ`. -/
  continuousAt_estFisherInfo : ∀ θ ∈ M.Θ, ∀ j k : Fin p,
    ContinuousAt (fun t ↦ M.estFisherInfo n t j k) θ
  /-- Positive definiteness of `\widehat{ℐ}_n(θ)` on `Θ`. -/
  estFisherInfo_posDef : ∀ θ ∈ M.Θ, (M.estFisherInfo n θ).PosDef

end Papers.arxiv_2410_17692
