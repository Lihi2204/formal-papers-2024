module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thibaut Mastrolia, Tianrui Xu, "Clearing
   time randomization and transaction fees for auction market design", arXiv:2405.09764 (v1),
   https://arxiv.org/abs/2405.09764. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09764.ClearingPrice
public import Papers.arxiv_2405_09764.MarketModel
public import Papers.arxiv_2405_09764.CanonicalModel
public import Papers.arxiv_2405_09764.OptimalArrival

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilevel Auction Market Design: Clearing Time Randomization and Transaction Fees

Formalizes the exchange's bilevel mechanism-design framework combining randomized auction closing
times `τ^{cl}` and arrival-time-indexed transaction fee schedules `ξ(t)`.

## Main declarations

* **Fee schedules & clearing-time laws**: `zeroFee`, `linearFee`, `quadraticFee`,
  `deterministicClearingTime`, `bernoulliClearingTime`,
  `isProbabilityMeasure_bernoulliClearingTime`.
* **Strategic seller problem with fees & random horizon**: `feeStratPayoff`,
  `feeStratPayoff_eq_stratPayoff`, `feeStratPayoff_antitone_fee`, `feeStratArrivalValue`,
  `feeStratArrivalValue_bernoulliClearingTime`, `expectedFeeStratExecVol`,
  `satisfiesReservationConstraint`.
* **Discrete average fee & exchange objectives**: `discreteAvgFee`, `discreteAvgFee_nonneg`,
  `discreteAvgFee_le_of_le`, `traderFocusedValue`, `traderFocusedRiskAverseValue`,
  `revenueEfficiencyValue`, `revenueEfficiencyRiskAverseValue`,
  `revenueEfficiencyValue_eq_sub`, `marketQualityCost_eq_add_feeGain`.

## Source correspondence

Anchored to `main-final-arxiv.tex` (`arXiv:2405.09764v1`):
* Section 3.1 (`\label{sec;bilevel}`, `\eqref{Vfee}`, `\eqref{opt:neutral_mq}`,
  `\eqref{opt:rho_mq}`, `\eqref{opt:neutral_fee}`, `\eqref{opt:rho_fee}`): fee-modulated
  strategic objective, reservation constraint `(R)`, and exchange objectives.
* Section 3.2: zero-fee Bernoulli clearing-time randomization `bernoulliClearingTime`.
* Section 3.3 (`\eqref{opt:neutralmq}`, `\eqref{opt:rhomq}`): linear fee `ξ_ℓ(t) = a t`,
  quadratic fee `ξ_s(t) = a t^2`, and discretized average fee `discreteAvgFee`.
* Section 3.4 (`Remark \ref{rem:auctioncost}`, `\eqref{opt:neutralfee}`, `\eqref{opt:rhofee}`):
  decomposition of market quality cost into exchange value plus fee income.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09764

/-! ### Section 1: Transaction Fee Schedules and Random Clearing Times -/

section FeeAndClearingLaw

/-- Zero transaction fee schedule `ξ(t) = 0`. -/
def zeroFee : ℝ≥0 → ℝ := fun _ ↦ 0

@[simp] theorem zeroFee_apply (t : ℝ≥0) : zeroFee t = 0 := by rfl

/-- Linear arrival-time transaction fee schedule `ξ_ℓ(t) = a * t`. -/
def linearFee (a : ℝ) (t : ℝ≥0) : ℝ := a * (t : ℝ)

theorem linearFee_def (a : ℝ) (t : ℝ≥0) : linearFee a t = a * (t : ℝ) := by rfl

@[simp] theorem linearFee_zero_param (t : ℝ≥0) : linearFee 0 t = 0 := by
  simp [linearFee_def]

@[simp] theorem linearFee_zero_time (a : ℝ) : linearFee a 0 = 0 := by
  simp [linearFee_def]

theorem linearFee_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) : 0 ≤ linearFee a t :=
  mul_nonneg ha t.coe_nonneg

theorem linearFee_monotone {a : ℝ} (ha : 0 ≤ a) : Monotone (linearFee a) :=
  fun _ _ hst ↦ mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hst) ha

@[fun_prop] theorem continuous_linearFee (a : ℝ) : Continuous (linearFee a) :=
  continuous_const.mul NNReal.continuous_coe

/-- Quadratic arrival-time transaction fee schedule `ξ_s(t) = a * t^2`. -/
def quadraticFee (a : ℝ) (t : ℝ≥0) : ℝ := a * (t : ℝ) ^ 2

theorem quadraticFee_def (a : ℝ) (t : ℝ≥0) : quadraticFee a t = a * (t : ℝ) ^ 2 := by rfl

@[simp] theorem quadraticFee_zero_param (t : ℝ≥0) : quadraticFee 0 t = 0 := by
  simp [quadraticFee_def]

@[simp] theorem quadraticFee_zero_time (a : ℝ) : quadraticFee a 0 = 0 := by
  simp [quadraticFee_def]

theorem quadraticFee_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ≥0) : 0 ≤ quadraticFee a t :=
  mul_nonneg ha (sq_nonneg _)

theorem quadraticFee_monotone {a : ℝ} (ha : 0 ≤ a) : Monotone (quadraticFee a) := by
  intro s t hst
  have hle : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  exact mul_le_mul_of_nonneg_left
    (sq_le_sq.mpr (by rwa [abs_of_nonneg s.coe_nonneg, abs_of_nonneg t.coe_nonneg])) ha

@[fun_prop] theorem continuous_quadraticFee (a : ℝ) : Continuous (quadraticFee a) :=
  continuous_const.mul (NNReal.continuous_coe.pow 2)

/-- Deterministic auction clearing time concentrated at `T`. -/
def deterministicClearingTime (T : ℝ≥0) : Measure ℝ≥0 := Measure.dirac T

theorem deterministicClearingTime_def (T : ℝ≥0) :
    deterministicClearingTime T = Measure.dirac T := by rfl

instance isProbabilityMeasure_deterministicClearingTime (T : ℝ≥0) :
    IsProbabilityMeasure (deterministicClearingTime T) := by
  rw [deterministicClearingTime_def]
  infer_instance

/-- Two-point Bernoulli clearing-time distribution placing probability `p` on `τ₁` and `1 - p`
on `τ₂` (used in Sections 3.2–3.4 with `τ₁ = 9` and `τ₂ = 10`). -/
def bernoulliClearingTime (τ₁ τ₂ : ℝ≥0) (p : ℝ) : Measure ℝ≥0 :=
  ENNReal.ofReal p • Measure.dirac τ₁ + ENNReal.ofReal (1 - p) • Measure.dirac τ₂

theorem bernoulliClearingTime_def (τ₁ τ₂ : ℝ≥0) (p : ℝ) :
    bernoulliClearingTime τ₁ τ₂ p =
      ENNReal.ofReal p • Measure.dirac τ₁ + ENNReal.ofReal (1 - p) • Measure.dirac τ₂ := by
  rfl

/-- For `p ∈ [0, 1]`, `bernoulliClearingTime τ₁ τ₂ p` is a probability measure. -/
theorem isProbabilityMeasure_bernoulliClearingTime (τ₁ τ₂ : ℝ≥0) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliClearingTime τ₁ τ₂ p) := by
  refine ⟨?_⟩
  simp [bernoulliClearingTime_def, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]

/-- When `p = 0`, `bernoulliClearingTime τ₁ τ₂ 0` reduces to `deterministicClearingTime τ₂`. -/
@[simp] theorem bernoulliClearingTime_zero (τ₁ τ₂ : ℝ≥0) :
    bernoulliClearingTime τ₁ τ₂ 0 = deterministicClearingTime τ₂ := by
  simp [bernoulliClearingTime_def, deterministicClearingTime_def]

/-- When `p = 1`, `bernoulliClearingTime τ₁ τ₂ 1` reduces to `deterministicClearingTime τ₁`. -/
@[simp] theorem bernoulliClearingTime_one (τ₁ τ₂ : ℝ≥0) :
    bernoulliClearingTime τ₁ τ₂ 1 = deterministicClearingTime τ₁ := by
  simp [bernoulliClearingTime_def, deterministicClearingTime_def]

end FeeAndClearingLaw

/-! ### Section 2: Strategic Seller Payoff with Fees, Random Clearing, and Reservation Constraint -/

section StrategicFeeProblem

/-- Realized fee-adjusted payoff of a strategic seller arriving at time `τ` with ask `s` when
the auction clears at time `u` with `n` limit orders `p`, efficient price `xStar`, and fee
schedule `ξ`: `1_{τ ≤ u} * 1_{s ≤ P^{cl}_u} * K * (P^{cl}_u - s) * (P^{cl}_u - xStar - ξ(τ))`. -/
def feeStratPayoff (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar : ℝ)
    (ξ : ℝ≥0 → ℝ) (τ u : ℝ≥0) (s : ℝ) : ℝ :=
  if τ ≤ u then
    if s ≤ clearingPrice n p s then
      K * (clearingPrice n p s - s) * (clearingPrice n p s - xStar - ξ τ)
    else 0
  else 0

theorem feeStratPayoff_def (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar : ℝ)
    (ξ : ℝ≥0 → ℝ) (τ u : ℝ≥0) (s : ℝ) :
    feeStratPayoff K n p xStar ξ τ u s =
      if τ ≤ u then
        if s ≤ clearingPrice n p s then
          K * (clearingPrice n p s - s) * (clearingPrice n p s - xStar - ξ τ)
        else 0
      else 0 := by rfl

/-- When `τ ≤ u`, the fee-adjusted payoff equals the zero-fee payoff evaluated at the
fee-shifted benchmark price `xStar + ξ(τ)`. -/
theorem feeStratPayoff_eq_stratPayoff_of_le (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar : ℝ)
    (ξ : ℝ≥0 → ℝ) {τ u : ℝ≥0} (hτu : τ ≤ u) (s : ℝ) :
    feeStratPayoff K n p xStar ξ τ u s = stratPayoff K n p (xStar + ξ τ) s := by
  rw [feeStratPayoff_def, stratPayoff_def, ite_eq_left_of_eq_true _ _ (eq_true hτu)]
  split_ifs <;> ring

/-- If the strategic seller arrives strictly after the clearing time (`u < τ`), the payoff is
identically zero. -/
theorem feeStratPayoff_of_gt (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar : ℝ)
    (ξ : ℝ≥0 → ℝ) {τ u : ℝ≥0} (huτ : u < τ) (s : ℝ) :
    feeStratPayoff K n p xStar ξ τ u s = 0 := by
  rw [feeStratPayoff_def, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr huτ))]

/-- Under zero transaction fees and `τ ≤ u`, `feeStratPayoff` coincides with `stratPayoff`. -/
theorem feeStratPayoff_zeroFee_of_le (K : ℝ) (n : ℕ) (p : ℕ → ℝ) (xStar : ℝ)
    {τ u : ℝ≥0} (hτu : τ ≤ u) (s : ℝ) :
    feeStratPayoff K n p xStar zeroFee τ u s = stratPayoff K n p xStar s := by
  rw [feeStratPayoff_eq_stratPayoff_of_le K n p xStar zeroFee hτu s, zeroFee_apply, add_zero]

/-- Higher transaction fees pointwise reduce the strategic seller's realized payoff when `0 ≤ K`. -/
theorem feeStratPayoff_antitone_fee {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (p : ℕ → ℝ) (xStar : ℝ)
    {ξ₁ ξ₂ : ℝ≥0 → ℝ} (hξ : ξ₁ ≤ ξ₂) (τ u : ℝ≥0) (s : ℝ) :
    feeStratPayoff K n p xStar ξ₂ τ u s ≤ feeStratPayoff K n p xStar ξ₁ τ u s := by
  rw [feeStratPayoff_def, feeStratPayoff_def]
  split_ifs with hτu hs
  · have hvol : 0 ≤ K * (clearingPrice n p s - s) := mul_nonneg hK (sub_nonneg.mpr hs)
    exact mul_le_mul_of_nonneg_left (by linarith [hξ τ]) hvol
  · exact le_rfl
  · exact le_rfl

/-- Expected payoff `V^{fee}_{ξ, ν}(τ; μ)` of a strategic seller arriving at time `τ` with
strategy `μ : Ω → ℝ` under market measure `P` and independent clearing-time law `ν`. -/
def feeStratArrivalValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ≥0)
    (𝒜 : AuctionSpace Ω) (K : ℝ) (ξ : ℝ≥0 → ℝ) (τ : ℝ≥0) (μ : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    feeStratPayoff K (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (𝒜.PStar z.1) ξ τ z.2
      (μ z.1 + 𝒜.Z z.1) ∂(P.prod ν)

theorem feeStratArrivalValue_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (K : ℝ) (ξ : ℝ≥0 → ℝ) (τ : ℝ≥0) (μ : Ω → ℝ) :
    feeStratArrivalValue P ν 𝒜 K ξ τ μ =
      ∫ z : Ω × ℝ≥0,
        feeStratPayoff K (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (𝒜.PStar z.1) ξ τ z.2
          (μ z.1 + 𝒜.Z z.1) ∂(P.prod ν) := by rfl

private lemma aestronglyMeasurable_prod_dirac_right {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (u : ℝ≥0) {f : Ω × ℝ≥0 → ℝ}
    (hf : AEStronglyMeasurable (fun ω ↦ f (ω, u)) P) :
    AEStronglyMeasurable f (Measure.map (fun x : Ω ↦ (x, u)) P) := by
  have hm_map : Measurable (fun x : Ω ↦ (x, u)) := by fun_prop
  have hs : MeasurableSet {z : Ω × ℝ≥0 | z.2 ≠ u} :=
    (measurableSet_eq_fun measurable_snd measurable_const).compl
  have hpre : (fun x : Ω ↦ (x, u)) ⁻¹' {z : Ω × ℝ≥0 | z.2 ≠ u} = ∅ := by
    ext x; simp
  have h0 : Measure.map (fun x : Ω ↦ (x, u)) P {z : Ω × ℝ≥0 | z.2 ≠ u} = 0 := by
    rw [Measure.map_apply hm_map hs, hpre, measure_empty]
  have hf_map : AEStronglyMeasurable (fun ω ↦ f (ω, u))
      ((Measure.map (fun x : Ω ↦ (x, u)) P).map Prod.fst) := by
    rw [Measure.map_map measurable_fst hm_map]
    simpa [Function.comp_def] using hf
  have hae : ((fun ω ↦ f (ω, u)) ∘ Prod.fst) =ᵐ[Measure.map (fun x : Ω ↦ (x, u)) P] f := by
    refine Filter.Eventually.mono (ae_iff.mpr h0) fun z hz ↦ ?_
    exact congrArg f (Prod.ext rfl hz.symm)
  exact (hf_map.comp_aemeasurable measurable_fst.aemeasurable).congr hae

/-- Under a deterministic clearing time `T` with `τ ≤ T`, `feeStratArrivalValue` reduces to the
single-horizon expectation of `stratPayoff` with fee-shifted efficient price `P^* + ξ(τ)`. -/
theorem feeStratArrivalValue_deterministic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒜 : AuctionSpace Ω) (K : ℝ) (ξ : ℝ≥0 → ℝ) {τ T : ℝ≥0}
    (hτT : τ ≤ T) (μ : Ω → ℝ)
    (hint : Integrable (fun ω ↦
      stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω + ξ τ) (μ ω + 𝒜.Z ω)) P) :
    feeStratArrivalValue P (deterministicClearingTime T) 𝒜 K ξ τ μ =
      ∫ ω, stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω + ξ τ)
        (μ ω + 𝒜.Z ω) ∂P := by
  have hm : AEMeasurable (fun x : Ω ↦ (x, T)) P := (by fun_prop : Measurable _).aemeasurable
  have hfT : AEStronglyMeasurable (fun ω ↦
      feeStratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) ξ τ T (μ ω + 𝒜.Z ω)) P := by
    have heq : (fun ω ↦
        feeStratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) ξ τ T (μ ω + 𝒜.Z ω)) =
        fun ω ↦ stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω + ξ τ)
          (μ ω + 𝒜.Z ω) :=
      funext fun ω ↦ feeStratPayoff_eq_stratPayoff_of_le K _ _ _ ξ hτT _
    rw [heq]
    exact hint.aestronglyMeasurable
  rw [feeStratArrivalValue_def, deterministicClearingTime_def, Measure.prod_dirac,
    integral_map hm (aestronglyMeasurable_prod_dirac_right P T hfT)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  exact feeStratPayoff_eq_stratPayoff_of_le K _ _ _ ξ hτT _

/-- Under zero transaction fees and deterministic clearing time `T` (`τ ≤ T`),
`feeStratArrivalValue` coincides with the unregulated arrival value `stratArrivalValue`. -/
theorem feeStratArrivalValue_zeroFee_deterministic {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (𝒜 : AuctionSpace Ω) (K : ℝ) {τ T : ℝ≥0} (hτT : τ ≤ T)
    (μ : Ω → ℝ)
    (hint : Integrable (fun ω ↦
      stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) (μ ω + 𝒜.Z ω)) P) :
    feeStratArrivalValue P (deterministicClearingTime T) 𝒜 K zeroFee τ μ =
      stratArrivalValue P 𝒜 T K μ := by
  have hint' : Integrable (fun ω ↦
      stratPayoff K (𝒜.N T ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω + zeroFee τ)
        (μ ω + 𝒜.Z ω)) P := by
    simpa [zeroFee_apply] using hint
  rw [feeStratArrivalValue_deterministic P 𝒜 K zeroFee hτT μ hint', stratArrivalValue_def]
  simp [zeroFee_apply]

/-- Under a two-point Bernoulli clearing time `bernoulliClearingTime τ₁ τ₂ p` (`p ∈ [0, 1]`),
arriving after `τ₁` forfeits the early-closing branch `τ₁` and scales the expected payoff by
`1 - p`. -/
theorem feeStratArrivalValue_bernoulliClearingTime {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (𝒜 : AuctionSpace Ω) (K : ℝ) (ξ : ℝ≥0 → ℝ)
    (τ₁ τ₂ : ℝ≥0) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (τ : ℝ≥0) (μ : Ω → ℝ)
    (hint₁ : Integrable (fun ω ↦
      feeStratPayoff K (𝒜.N τ₁ ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) ξ τ τ₁
        (μ ω + 𝒜.Z ω)) P)
    (hint₂ : Integrable (fun ω ↦
      feeStratPayoff K (𝒜.N τ₂ ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) ξ τ τ₂
        (μ ω + 𝒜.Z ω)) P) :
    feeStratArrivalValue P (bernoulliClearingTime τ₁ τ₂ p) 𝒜 K ξ τ μ =
      if τ ≤ τ₁ then
        p * feeStratArrivalValue P (deterministicClearingTime τ₁) 𝒜 K ξ τ μ +
          (1 - p) * feeStratArrivalValue P (deterministicClearingTime τ₂) 𝒜 K ξ τ μ
      else if τ ≤ τ₂ then
        (1 - p) * feeStratArrivalValue P (deterministicClearingTime τ₂) 𝒜 K ξ τ μ
      else 0 := by
  let g : ℝ≥0 → Ω → ℝ := fun u ω ↦
    feeStratPayoff K (𝒜.N u ω) (fun i ↦ 𝒜.P i ω) (𝒜.PStar ω) ξ τ u (μ ω + 𝒜.Z ω)
  have hint₁' : Integrable (g τ₁) P := hint₁
  have hint₂' : Integrable (g τ₂) P := hint₂
  have hm₁ : AEMeasurable (fun x : Ω ↦ (x, τ₁)) P := (by fun_prop : Measurable _).aemeasurable
  have hm₂ : AEMeasurable (fun x : Ω ↦ (x, τ₂)) P := (by fun_prop : Measurable _).aemeasurable
  have hasm₁ := aestronglyMeasurable_prod_dirac_right P τ₁ (f := fun z : Ω × ℝ≥0 ↦ g z.2 z.1)
    hint₁'.aestronglyMeasurable
  have hasm₂ := aestronglyMeasurable_prod_dirac_right P τ₂ (f := fun z : Ω × ℝ≥0 ↦ g z.2 z.1)
    hint₂'.aestronglyMeasurable
  have hprod :
      P.prod (bernoulliClearingTime τ₁ τ₂ p) =
        ENNReal.ofReal p • (P.prod (Measure.dirac τ₁)) +
          ENNReal.ofReal (1 - p) • (P.prod (Measure.dirac τ₂)) := by
    rw [bernoulliClearingTime_def, Measure.prod_add, Measure.prod_smul_right,
      Measure.prod_smul_right]
  have hint_d1 : Integrable (fun z : Ω × ℝ≥0 ↦ g z.2 z.1) (P.prod (Measure.dirac τ₁)) := by
    rw [Measure.prod_dirac]
    exact (integrable_map_measure hasm₁ hm₁).2 hint₁'
  have hint_d2 : Integrable (fun z : Ω × ℝ≥0 ↦ g z.2 z.1) (P.prod (Measure.dirac τ₂)) := by
    rw [Measure.prod_dirac]
    exact (integrable_map_measure hasm₂ hm₂).2 hint₂'
  have hval :
      feeStratArrivalValue P (bernoulliClearingTime τ₁ τ₂ p) 𝒜 K ξ τ μ =
        p * (∫ ω, g τ₁ ω ∂P) + (1 - p) * (∫ ω, g τ₂ ω ∂P) := by
    rw [feeStratArrivalValue_def, hprod,
      integral_add_measure (hint_d1.smul_measure ENNReal.ofReal_ne_top)
        (hint_d2.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hp0,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hp1), smul_eq_mul, smul_eq_mul,
      Measure.prod_dirac, Measure.prod_dirac,
      integral_map hm₁ hasm₁, integral_map hm₂ hasm₂]
  have hd1_eq : feeStratArrivalValue P (deterministicClearingTime τ₁) 𝒜 K ξ τ μ =
      ∫ ω, g τ₁ ω ∂P := by
    rw [feeStratArrivalValue_def, deterministicClearingTime_def, Measure.prod_dirac,
      integral_map hm₁ hasm₁]
  have hd2_eq : feeStratArrivalValue P (deterministicClearingTime τ₂) 𝒜 K ξ τ μ =
      ∫ ω, g τ₂ ω ∂P := by
    rw [feeStratArrivalValue_def, deterministicClearingTime_def, Measure.prod_dirac,
      integral_map hm₂ hasm₂]
  rw [hval, hd1_eq, hd2_eq]
  split_ifs with h1 h2
  · rfl
  · have hg1 : g τ₁ = 0 := funext fun ω ↦ feeStratPayoff_of_gt K _ _ _ ξ (not_le.mp h1) _
    simp [hg1]
  · have hg1 : g τ₁ = 0 := funext fun ω ↦ feeStratPayoff_of_gt K _ _ _ ξ (not_le.mp h1) _
    have hg2 : g τ₂ = 0 := funext fun ω ↦ feeStratPayoff_of_gt K _ _ _ ξ (not_le.mp h2) _
    simp [hg1, hg2]

/-- Expected executed volume of the strategic seller arriving at `τHat` with strategy `μHat`. -/
def expectedFeeStratExecVol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ≥0)
    (𝒜 : AuctionSpace Ω) (K : ℝ) (τHat : ℝ≥0) (μHat : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    (if τHat ≤ z.2 then
      stratExecVol K (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1)
    else 0) ∂(P.prod ν)

/-- Reservation utility constraint `(R)` ensuring the strategic seller's expected net payoff in
the periodic auction is at least `(γ / 2)` times expected executed volume (so the periodic
auction remains competitive with the continuous limit order book). -/
def satisfiesReservationConstraint {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (K γ : ℝ) (ξ : ℝ≥0 → ℝ)
    (τHat : ℝ≥0) (μHat : Ω → ℝ) : Prop :=
  (γ / 2) * expectedFeeStratExecVol P ν 𝒜 K τHat μHat ≤
    feeStratArrivalValue P ν 𝒜 K ξ τHat μHat

/-- At zero bid-ask spread (`γ = 0`), the reservation utility constraint `(R)` reduces to
nonnegativity of the strategic seller's expected payoff. -/
theorem satisfiesReservationConstraint_zero_gamma_iff {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (K : ℝ) (ξ : ℝ≥0 → ℝ)
    (τHat : ℝ≥0) (μHat : Ω → ℝ) :
    satisfiesReservationConstraint P ν 𝒜 K 0 ξ τHat μHat ↔
      0 ≤ feeStratArrivalValue P ν 𝒜 K ξ τHat μHat := by
  simp [satisfiesReservationConstraint]

end StrategicFeeProblem

/-! ### Section 3: Discrete-Time Average Fee and Exchange Bilevel Objectives -/

section ExchangeObjectives

/-- Discrete-time average transaction fee paid by market-maker orders arriving in steps
`1, ..., m`: `(∑_{t=1}^m ξ(t) (N_t - N_{t-1})) / N_m` (Section 3.3). -/
def discreteAvgFee {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω)
    (ξ : ℝ≥0 → ℝ) (m : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range m,
    ξ ((t + 1 : ℕ) : ℝ≥0) * ((𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω : ℝ) - (𝒜.N (t : ℝ≥0) ω : ℝ))) /
      (𝒜.N (m : ℝ≥0) ω : ℝ)

theorem discreteAvgFee_def {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω)
    (ξ : ℝ≥0 → ℝ) (m : ℕ) (ω : Ω) :
    discreteAvgFee 𝒜 ξ m ω =
      (∑ t ∈ Finset.range m,
        ξ ((t + 1 : ℕ) : ℝ≥0) *
          ((𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω : ℝ) - (𝒜.N (t : ℝ≥0) ω : ℝ))) /
        (𝒜.N (m : ℝ≥0) ω : ℝ) := by rfl

/-- When the fee schedule is zero, the discrete average fee vanishes identically. -/
@[simp] theorem discreteAvgFee_zeroFee {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω)
    (m : ℕ) (ω : Ω) : discreteAvgFee 𝒜 zeroFee m ω = 0 := by
  simp [discreteAvgFee_def]

/-- Under a nonnegative fee schedule, `discreteAvgFee` is always nonnegative. -/
theorem discreteAvgFee_nonneg {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω)
    {ξ : ℝ≥0 → ℝ} (hξ : 0 ≤ ξ) (m : ℕ) (ω : Ω) :
    0 ≤ discreteAvgFee 𝒜 ξ m ω := by
  rw [discreteAvgFee_def]
  refine div_nonneg (Finset.sum_nonneg fun t _ ↦ ?_) (Nat.cast_nonneg _)
  have hmono : 𝒜.N (t : ℝ≥0) ω ≤ 𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω :=
    𝒜.monotone_N ω (Nat.cast_le.mpr (Nat.le_succ t))
  exact mul_nonneg (hξ _) (sub_nonneg.mpr (Nat.cast_le.mpr hmono))

/-- If `ξ(t + 1) ≤ M` for all `t < m`, then `discreteAvgFee` is bounded above by
`M * ((N_m - 1) / N_m) ≤ M`. -/
theorem discreteAvgFee_le_of_le {Ω : Type*} [MeasurableSpace Ω] (𝒜 : AuctionSpace Ω)
    {ξ : ℝ≥0 → ℝ} {M : ℝ} (hM_nonneg : 0 ≤ M) (m : ℕ)
    (hξM : ∀ t ∈ Finset.range m, ξ ((t + 1 : ℕ) : ℝ≥0) ≤ M) (ω : Ω) :
    discreteAvgFee 𝒜 ξ m ω ≤ M * (((𝒜.N (m : ℝ≥0) ω : ℝ) - 1) / (𝒜.N (m : ℝ≥0) ω : ℝ)) ∧
      discreteAvgFee 𝒜 ξ m ω ≤ M := by
  have hN_pos : (0 : ℝ) < (𝒜.N (m : ℝ≥0) ω : ℝ) := Nat.cast_pos.mpr (𝒜.N_pos _ ω)
  have hsum_le :
      (∑ t ∈ Finset.range m,
        ξ ((t + 1 : ℕ) : ℝ≥0) * ((𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω : ℝ) - (𝒜.N (t : ℝ≥0) ω : ℝ))) ≤
          M * ((𝒜.N (m : ℝ≥0) ω : ℝ) - 1) := by
    calc
      (∑ t ∈ Finset.range m,
        ξ ((t + 1 : ℕ) : ℝ≥0) * ((𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω : ℝ) - (𝒜.N (t : ℝ≥0) ω : ℝ)))
          ≤ ∑ t ∈ Finset.range m,
              M * ((𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω : ℝ) - (𝒜.N (t : ℝ≥0) ω : ℝ)) := by
            refine Finset.sum_le_sum fun t ht ↦ ?_
            have hmono : 𝒜.N (t : ℝ≥0) ω ≤ 𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω :=
              𝒜.monotone_N ω (Nat.cast_le.mpr (Nat.le_succ t))
            exact mul_le_mul_of_nonneg_right (hξM t ht) (sub_nonneg.mpr (Nat.cast_le.mpr hmono))
      _ = M * ∑ t ∈ Finset.range m,
            ((𝒜.N ((t + 1 : ℕ) : ℝ≥0) ω : ℝ) - (𝒜.N (t : ℝ≥0) ω : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = M * ((𝒜.N (m : ℝ≥0) ω : ℝ) - (𝒜.N (0 : ℝ≥0) ω : ℝ)) := by
          rw [Finset.sum_range_sub (fun t ↦ (𝒜.N (t : ℝ≥0) ω : ℝ)) m, Nat.cast_zero]
      _ = M * ((𝒜.N (m : ℝ≥0) ω : ℝ) - 1) := by simp
  have hbound1 :
      discreteAvgFee 𝒜 ξ m ω ≤ M * (((𝒜.N (m : ℝ≥0) ω : ℝ) - 1) / (𝒜.N (m : ℝ≥0) ω : ℝ)) := by
    rw [discreteAvgFee_def, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hN_pos.le
  have hfrac_le : ((𝒜.N (m : ℝ≥0) ω : ℝ) - 1) / (𝒜.N (m : ℝ≥0) ω : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr (by linarith)
  exact ⟨hbound1, hbound1.trans (mul_le_of_le_one_right hM_nonneg hfrac_le)⟩

/-- Trader-focused / total-spread objective (`\eqref{opt:neutral_mq}`):
`𝔼[(|P^{cl,\hat{\tau}}_{\tau^{cl}} - P^*| + avgFee)^2]`. -/
def traderFocusedValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ≥0)
    (𝒜 : AuctionSpace Ω) (avgFee : ℝ≥0 → Ω → ℝ) (μHat : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    (|clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1| +
      avgFee z.2 z.1) ^ 2 ∂(P.prod ν)

/-- Risk-averse trader-focused objective (`\eqref{opt:rho_mq}`):
`𝔼[exp(ρ (|P^{cl,\hat{\tau}}_{\tau^{cl}} - P^*| + avgFee))]`. -/
def traderFocusedRiskAverseValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (ρ : ℝ) (avgFee : ℝ≥0 → Ω → ℝ) (μHat : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    Real.exp (ρ *
      (|clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1| +
        avgFee z.2 z.1)) ∂(P.prod ν)

/-- Revenue-and-efficiency exchange objective (`\eqref{opt:neutral_fee}`):
`𝔼[|P^{cl,\hat{\tau}}_{\tau^{cl}} - P^*|^2 - avgFee]`. -/
def revenueEfficiencyValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ≥0)
    (𝒜 : AuctionSpace Ω) (avgFee : ℝ≥0 → Ω → ℝ) (μHat : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    ((clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1) ^ 2 -
      avgFee z.2 z.1) ∂(P.prod ν)

/-- Risk-averse revenue-and-efficiency objective (`\eqref{opt:rho_fee}`):
`𝔼[exp(ρ (|P^{cl,\hat{\tau}}_{\tau^{cl}} - P^*| - avgFee))]`. -/
def revenueEfficiencyRiskAverseValue {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (ρ : ℝ) (avgFee : ℝ≥0 → Ω → ℝ) (μHat : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    Real.exp (ρ *
      (|clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1| -
        avgFee z.2 z.1)) ∂(P.prod ν)

/-- Expected market quality cost `𝔼[|P^{cl,\hat{\tau}}_{\tau^{cl}} - P^*|^2]` across random
closing time `ν`. -/
def expectedMarketQualityCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ≥0)
    (𝒜 : AuctionSpace Ω) (μHat : Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0,
    (clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1) ^ 2
      ∂(P.prod ν)

/-- Expected fee income `𝔼[avgFee]` across random closing time `ν`. -/
def expectedFeeGain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ν : Measure ℝ≥0)
    (avgFee : ℝ≥0 → Ω → ℝ) : ℝ :=
  ∫ z : Ω × ℝ≥0, avgFee z.2 z.1 ∂(P.prod ν)

/-- `Remark \ref{rem:auctioncost}`: the exchange value function `revenueEfficiencyValue` equals
expected market quality cost minus expected fee gain, so market quality cost equals exchange
value plus fee gain. -/
theorem revenueEfficiencyValue_eq_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (avgFee : ℝ≥0 → Ω → ℝ) (μHat : Ω → ℝ)
    (hmq : Integrable (fun z : Ω × ℝ≥0 ↦
      (clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1) ^ 2)
        (P.prod ν))
    (hfee : Integrable (fun z : Ω × ℝ≥0 ↦ avgFee z.2 z.1) (P.prod ν)) :
    revenueEfficiencyValue P ν 𝒜 avgFee μHat =
      expectedMarketQualityCost P ν 𝒜 μHat - expectedFeeGain P ν avgFee :=
  integral_sub hmq hfee

/-- Equivalent additive decomposition from `Remark \ref{rem:auctioncost}`:
`Market quality cost = Exchange value + Fees' gain`. -/
theorem marketQualityCost_eq_add_feeGain {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (ν : Measure ℝ≥0) (𝒜 : AuctionSpace Ω) (avgFee : ℝ≥0 → Ω → ℝ) (μHat : Ω → ℝ)
    (hmq : Integrable (fun z : Ω × ℝ≥0 ↦
      (clearingPrice (𝒜.N z.2 z.1) (fun i ↦ 𝒜.P i z.1) (μHat z.1 + 𝒜.Z z.1) - 𝒜.PStar z.1) ^ 2)
        (P.prod ν))
    (hfee : Integrable (fun z : Ω × ℝ≥0 ↦ avgFee z.2 z.1) (P.prod ν)) :
    expectedMarketQualityCost P ν 𝒜 μHat =
      revenueEfficiencyValue P ν 𝒜 avgFee μHat + expectedFeeGain P ν avgFee := by
  linarith [revenueEfficiencyValue_eq_sub P ν 𝒜 avgFee μHat hmq hfee]

end ExchangeObjectives

end Papers.arxiv_2405_09764

end
