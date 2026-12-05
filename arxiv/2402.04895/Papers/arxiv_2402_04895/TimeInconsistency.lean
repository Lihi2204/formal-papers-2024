module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiao Wang, Chao Zhou, "Dynamic Coalition
   Portfolio Selection with Recursive Utility", arXiv:2402.04895 (v1),
   https://arxiv.org/abs/2402.04895. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2402.04895/README.md.
-/

public import Papers.arxiv_2402_04895.RecursiveUtility

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Time-Inconsistency of Pre-Committed CRRA Coalition Strategies (`Section 3`, `\label{sec:TI}`)

This module formalizes Section 3 (`\label{sec:TI}`) of Hanxiao Wang and Chao Zhou, *Dynamic
Coalition Portfolio Selection with Recursive Utility* (`arXiv:2402.04895v1`):

1. **CRRA coalition objective and auxiliary dynamic problem (`\label{cost-N=2}`)**:
   when $\alpha = 1 - \gamma$, `crraAuxiliaryObj` and `crraCoalitionObj` express the equal-weight
   coalition objective in closed exponential-integral form, agreeing with the conditional
   expectation of discounted CRRA utility (`crraAuxiliaryObj_eq_expectation`).
2. **Closed-form solution and uniqueness for the auxiliary Bernoulli ODE**:
   via the power substitution $z(s) = \theta^t(s)^{1/(1-\alpha)}$, `crraBernoulliSol` constructs
   the unique positive smooth solution of the Bernoulli ODE (`crraBernoulliSol_isSol`,
   `crraBernoulliSol_unique`), both for the literal drift parameter of Section 3
   (`\label{Pre-CRRA}`) and for the general risk-free rate drift
   $\alpha(\nu + (\mu-\nu)^2/(2(1-\alpha)\sigma^2))$.
3. **Pre-committed optimal strategy (`\label{Pre-CRRA}`, `\label{Pre-CRRA1}`) and DPP optimality**:
   `preCommittedPi` and `preCommittedC` define the pre-committed strategy $(\pi^{t,*}, c^{t,*})$
   for initial time $t$, proved admissible (`preCommitted_isAdmissible`) and optimal for the
   auxiliary problem (`preCommitted_maximizes_crraAuxiliaryObj`).
4. **Time-inconsistency theorem (`Section 3`)**:
   `preCommitted_consumption_ratio` and `preCommitted_time_inconsistent` prove that whenever two
   agents have distinct discount rates ($\rho_{i_0} \ne \rho_{j_0}$), the pre-committed
   consumption policy depends nontrivially on the initial commitment date $t$ and cannot be
   time-consistent across distinct commitment times $t_1 < t_2$.

## Main declarations

* `Papers.«arxiv-2402.04895».crraEffectiveDrift`,
  `Papers.«arxiv-2402.04895».crraWealthMomentFactor`,
  `Papers.«arxiv-2402.04895».crraAuxiliaryObj`,
  `Papers.«arxiv-2402.04895».crraCoalitionObj`,
  `Papers.«arxiv-2402.04895».crraAuxiliaryObj_eq_expectation`.
* `Papers.«arxiv-2402.04895».IsCrraBernoulliOdeSol`,
  `Papers.«arxiv-2402.04895».crraBernoulliSol`,
  `Papers.«arxiv-2402.04895».crraBernoulliSol_pos`,
  `Papers.«arxiv-2402.04895».crraBernoulliSol_isSol`,
  `Papers.«arxiv-2402.04895».crraBernoulliSol_unique`.
* `Papers.«arxiv-2402.04895».preCommittedPi`, `Papers.«arxiv-2402.04895».preCommittedC`,
  `Papers.«arxiv-2402.04895».preCommitted_isAdmissible`,
  `Papers.«arxiv-2402.04895».preCommitted_maximizes_crraAuxiliaryObj`.
* `Papers.«arxiv-2402.04895».preCommitted_consumption_ratio`,
  `Papers.«arxiv-2402.04895».preCommitted_time_inconsistent`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 3,
  `\label{sec:TI}`):
  * `\label{cost-N=2}`: `crraCoalitionObj`, `crraAuxiliaryObj`,
    `crraAuxiliaryObj_eq_expectation`.
  * `\label{Pre-CRRA}`, `\label{Pre-CRRA1}`: `IsCrraBernoulliOdeSol`, `crraBernoulliSol`,
    `preCommittedPi`, `preCommittedC`, `preCommitted_maximizes_crraAuxiliaryObj`.
  * Lines 621–631: `preCommitted_consumption_ratio`, `preCommitted_time_inconsistent`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-! ### 1. CRRA Coalition Objective and Dynamic Auxiliary Problem (`\label{cost-N=2}`) -/

/-- Horizon-masked instantaneous growth rate
`b_{π,c}(u) - ((1 - α) / 2) σ_π(u)^2` on `[0, T]`, zero outside `[0, T]`. -/
def crraEffectiveDrift {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (u : ℝ) : ℝ :=
  if u ∈ Icc (0 : ℝ) (mkt.T : ℝ) then
    portfolioDrift mkt π c u.toNNReal -
      ((1 - pref.alpha) / 2) * (portfolioVolatility mkt π u.toNNReal) ^ 2
  else 0

/-- Exponential moment growth factor `exp (α ∫_τ^s crraEffectiveDrift mkt pref π c u du)`
governing `𝔼_τ[(X(s) / x)^α]`. -/
def crraWealthMomentFactor {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (π c : Fin N → ℝ≥0 → ℝ) (τ s : ℝ) : ℝ :=
  Real.exp (pref.alpha * ∫ u in τ..s, crraEffectiveDrift mkt pref π c u)

/-- Auxiliary dynamic CRRA objective `J^{λ, t}(τ, x; π, c)` on `[τ, T]` with reference initial
time `t ≤ τ` (`Section 3`, `\label{cost-N=2}`):
`(x^α / (α N)) [ (∑_i e^{-α ρ_i (T - t)}) M(τ, T)
  + ∫_τ^T (∑_i e^{-α ρ_i (r - t)} c_i(r)^α) M(τ, r) dr ]`. -/
def crraAuxiliaryObj {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (t τ : ℝ≥0) (x : ℝ) (π c : Fin N → ℝ≥0 → ℝ) : ℝ :=
  (x ^ pref.alpha / (pref.alpha * (N : ℝ))) *
    ((∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) *
        crraWealthMomentFactor mkt pref π c (τ : ℝ) (mkt.T : ℝ) +
      ∫ r in (τ : ℝ)..(mkt.T : ℝ),
        (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
          (c i r.toNNReal) ^ pref.alpha) *
        crraWealthMomentFactor mkt pref π c (τ : ℝ) r)

/-- Equal-weight CRRA coalition objective `J^λ(t, x; π, c)` at initial time `t`
(`\label{cost-N=2}`). -/
def crraCoalitionObj {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (t : ℝ≥0) (x : ℝ) (π c : Fin N → ℝ≥0 → ℝ) : ℝ :=
  crraAuxiliaryObj mkt pref t t x π c

/-- Measurability and global uniform bound for `crraEffectiveDrift`. -/
private lemma measurable_and_bdd_crraEffectiveDrift {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) :
    Measurable (crraEffectiveDrift mkt pref π c) ∧
      ∃ K_e : ℝ, 0 ≤ K_e ∧ ∀ u : ℝ, |crraEffectiveDrift mkt pref π c u| ≤ K_e := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  let K_e : ℝ := K₀ + ((1 - pref.alpha) / 2) * K₀ ^ 2
  have hKe0 : 0 ≤ K_e := by
    have := pref.one_sub_alpha_pos.le
    positivity
  refine ⟨Measurable.ite measurableSet_Icc
    (((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable).sub
      (measurable_const.mul (((measurable_portfolioVolatility mkt hadm).comp
        continuous_real_toNNReal.measurable).pow_const 2)))
    measurable_const, K_e, hKe0, fun u ↦ ?_⟩
  dsimp only [crraEffectiveDrift]
  split_ifs with hu
  · have huT : u.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hu.2
    calc |portfolioDrift mkt π c u.toNNReal -
            ((1 - pref.alpha) / 2) * (portfolioVolatility mkt π u.toNNReal) ^ 2|
        ≤ |portfolioDrift mkt π c u.toNNReal| +
            |((1 - pref.alpha) / 2) * (portfolioVolatility mkt π u.toNNReal) ^ 2| :=
          abs_sub _ _
      _ = |portfolioDrift mkt π c u.toNNReal| +
            ((1 - pref.alpha) / 2) * (portfolioVolatility mkt π u.toNNReal) ^ 2 := by
          rw [abs_mul, abs_of_nonneg (div_nonneg pref.one_sub_alpha_pos.le zero_le_two),
            abs_of_nonneg (sq_nonneg (portfolioVolatility mkt π u.toNNReal))]
      _ ≤ K_e := by
          have hσ2 : (portfolioVolatility mkt π u.toNNReal) ^ 2 ≤ K₀ ^ 2 :=
            sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact (hK₀ u.toNNReal huT).2)
          have hmul : ((1 - pref.alpha) / 2) * (portfolioVolatility mkt π u.toNNReal) ^ 2 ≤
              ((1 - pref.alpha) / 2) * K₀ ^ 2 :=
            mul_le_mul_of_nonneg_left hσ2 (div_nonneg pref.one_sub_alpha_pos.le zero_le_two)
          dsimp only [K_e]
          linarith [(hK₀ u.toNNReal huT).1]
  · simpa using hKe0

/-- Regularity of `s ↦ crraWealthMomentFactor mkt pref π c τ s` on `[τ, T]`:
continuity, `AbsolutelyContinuousOnInterval`, and a.e. derivative. -/
private lemma crraWealthMomentFactor_ac_and_deriv {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) {τ : ℝ≥0} (hτT : τ ≤ mkt.T) :
    Continuous (fun s : ℝ ↦ crraWealthMomentFactor mkt pref π c (τ : ℝ) s) ∧
      AbsolutelyContinuousOnInterval
        (fun s : ℝ ↦ crraWealthMomentFactor mkt pref π c (τ : ℝ) s) (τ : ℝ) (mkt.T : ℝ) ∧
      ∀ᵐ s ∂volume.restrict (Icc (τ : ℝ) (mkt.T : ℝ)),
        HasDerivAt (fun u : ℝ ↦ crraWealthMomentFactor mkt pref π c (τ : ℝ) u)
          (pref.alpha * crraEffectiveDrift mkt pref π c s *
            crraWealthMomentFactor mkt pref π c (τ : ℝ) s) s := by
  obtain ⟨hg_meas, K_e, hKe0, hg_bdd⟩ :=
    measurable_and_bdd_crraEffectiveDrift mkt pref hadm
  have hg_int (a b : ℝ) :
      IntervalIntegrable (crraEffectiveDrift mkt pref π c) volume a b :=
    IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K_e))
      hg_meas.aestronglyMeasurable (.of_forall hg_bdd)
  have hprim_cont :
      Continuous (fun s : ℝ ↦ ∫ u in (τ : ℝ)..s, crraEffectiveDrift mkt pref π c u) := by
    rw [continuous_iff_continuousAt]
    intro r
    have hle_r : -(|r| + 1) ≤ |r| + 1 := by linarith [abs_nonneg r]
    have hint_on : IntegrableOn (crraEffectiveDrift mkt pref π c)
        (uIcc (-(|r| + 1)) (|r| + 1)) volume := by
      rw [Set.uIcc_of_le hle_r]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle_r).mp
        (hg_int (-(|r| + 1)) (|r| + 1))
    have h_ivl := intervalIntegral.continuousOn_primitive_interval hint_on
    rw [Set.uIcc_of_le hle_r] at h_ivl
    have hcat : ContinuousAt (fun z ↦
        (∫ u in (τ : ℝ)..(-(|r| + 1)), crraEffectiveDrift mkt pref π c u) +
          ∫ u in -(|r| + 1)..z, crraEffectiveDrift mkt pref π c u) r :=
      continuousAt_const.add (h_ivl.continuousAt
        (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
          (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])))
    refine hcat.congr (Filter.Eventually.mono
      (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
        (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])) fun z _ ↦ ?_)
    exact intervalIntegral.integral_add_adjacent_intervals
      (hg_int (τ : ℝ) (-(|r| + 1))) (hg_int (-(|r| + 1)) z)
  have hcont : Continuous (fun s : ℝ ↦ crraWealthMomentFactor mkt pref π c (τ : ℝ) s) :=
    Real.continuous_exp.comp (continuous_const.mul hprim_cont)
  have hτT_real : (τ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr hτT
  have hg_int_on : IntegrableOn (crraEffectiveDrift mkt pref π c)
      (Icc (τ : ℝ) (mkt.T : ℝ)) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτT_real).mp (hg_int (τ : ℝ) (mkt.T : ℝ))
  obtain ⟨hprim_ac, hprim_deriv⟩ :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun s : ℝ ↦ ∫ u in (τ : ℝ)..s, crraEffectiveDrift mkt pref π c u)
      hτT_real hg_int_on).mpr (fun r _ ↦ by
        rw [intervalIntegral.integral_same, zero_add])
  have hac : AbsolutelyContinuousOnInterval
      (fun s : ℝ ↦ crraWealthMomentFactor mkt pref π c (τ : ℝ) s) (τ : ℝ) (mkt.T : ℝ) := by
    have h2 := hprim_ac.comp_of_contDiffAt (φ := fun y ↦ Real.exp (pref.alpha * y))
      fun _ _ ↦ (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
    simpa only [Function.comp_def, crraWealthMomentFactor] using h2
  have hderiv : ∀ᵐ s ∂volume.restrict (Icc (τ : ℝ) (mkt.T : ℝ)),
      HasDerivAt (fun u : ℝ ↦ crraWealthMomentFactor mkt pref π c (τ : ℝ) u)
        (pref.alpha * crraEffectiveDrift mkt pref π c s *
          crraWealthMomentFactor mkt pref π c (τ : ℝ) s) s := by
    filter_upwards [hprim_deriv] with s hdr
    exact ((hdr.const_mul pref.alpha).exp).congr_deriv
      (by dsimp [crraWealthMomentFactor]; ring)
  exact ⟨hcont, hac, hderiv⟩

/-- Verification that `crraAuxiliaryObj mkt pref t τ x π c` equals the conditional expectation
formula `\label{cost-N=2}` on the wealth process `X` starting at `(τ, x)`. -/
theorem crraAuxiliaryObj_eq_expectation {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) {t τ : ℝ≥0} (hτT : τ ≤ mkt.T)
    {x : ℝ} (hx : 0 < x) :
    crraAuxiliaryObj mkt pref t τ x π c =
      (1 / (pref.alpha * (N : ℝ))) *
        ∫ ω,
          ((∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) *
              (wealthProcess hW mkt π c τ x mkt.T ω) ^ pref.alpha +
            ∫ r in (τ : ℝ)..(mkt.T : ℝ),
              ∑ i : Fin N,
                Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
                  (c i r.toNNReal *
                    wealthProcess hW mkt π c τ x r.toNNReal ω) ^ pref.alpha) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let pref' : CoalitionParams N := {
    gamma := 1 - pref.alpha
    gamma_pos := pref.one_sub_alpha_pos
    gamma_lt_one := sub_lt_self 1 pref.alpha_pos
    alpha := pref.alpha
    alpha_pos := pref.alpha_pos
    alpha_lt_one := pref.alpha_lt_one
    rho := pref.rho
  }
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  obtain ⟨B, hB0, hB⟩ := hadm.exists_uniform_bound
  obtain ⟨_, _, _, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm τ
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π τ
  let Hp : ℝ≥0 → Ω → ℝ := fun u ω ↦ pref.alpha * H u ω
  let B_p : ℝ := pref.alpha * (mkt.sigma * ((N : ℝ) * B))
  have hBp0 : 0 ≤ B_p := by
    have := pref.alpha_pos.le
    have := mkt.sigma_pos.le
    positivity
  have hHp_loc : LocallyBrownianIntegrable ℱ P Hp :=
    hH_bi.locallyBrownianIntegrable.const_mul pref.alpha
  have hHp_bdd : ∀ u ω, |Hp u ω| ≤ B_p := by
    intro u ω
    dsimp only [Hp, H, B_p]
    rw [shiftedVolatilityProcess_def, abs_mul, abs_of_pos pref.alpha_pos]
    refine mul_le_mul_of_nonneg_left ?_ pref.alpha_pos.le
    split_ifs with h
    · rw [portfolioVolatility_def, abs_mul, abs_of_pos mkt.sigma_pos]
      refine mul_le_mul_of_nonneg_left ?_ mkt.sigma_pos.le
      calc |∑ i : Fin N, π i u|
          ≤ ∑ i : Fin N, |π i u| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hB i u h.2).1]; exact (hB i u h.2).2.1
        _ = (N : ℝ) * B := by simp
    · simp only [abs_zero]
      exact mul_nonneg mkt.sigma_pos.le (mul_nonneg (Nat.cast_nonneg N) hB0)
  let Zp : ℝ≥0 → Ω → ℝ := hW.stochasticExp Hp
  have hZp_mart :=
    hW.martingale_stochasticExp_of_bdd hc hHp_loc.isStronglyPredictable hBp0 hHp_bdd
  have hZp_mean (u : ℝ≥0) : ∫ ω, Zp u ω ∂P = 1 := by
    have h0 : ∫ ω, Zp 0 ω ∂P = ∫ ω, Zp u ω ∂P := by
      have h' := hZp_mart.1.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ u) MeasurableSet.univ
      simp only [Measure.restrict_univ] at h'
      exact h'
    have hZp0 : Zp 0 =ᵐ[P] 1 := hW.stochasticExp_zero_time_ae_eq hc hHp_loc
    rw [integral_congr_ae hZp0] at h0
    simp only [Pi.one_apply, integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul] at h0
    exact h0.symm
  have hM_eq : ∀ s ∈ Icc (τ : ℝ) (mkt.T : ℝ),
      crraWealthMomentFactor mkt pref π c (τ : ℝ) s =
        Real.exp (pref.alpha * ∫ u in (τ : ℝ)..s,
          (portfolioDrift mkt π c u.toNNReal -
            ((1 - pref.alpha) / 2) * (portfolioVolatility mkt π u.toNNReal) ^ 2)) := by
    intro s hs
    unfold crraWealthMomentFactor
    congr 2
    refine intervalIntegral.integral_congr_ae (.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le hs.1] at hu
    have hu_mem : u ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨τ.coe_nonneg.trans hu.1.le, hu.2.trans hs.2⟩
    simp [crraEffectiveDrift, hu_mem]
  have hXr_moment : ∀ r ∈ Icc (τ : ℝ) (mkt.T : ℝ),
      (fun ω ↦ (wealthProcess hW mkt π c τ x r.toNNReal ω) ^ pref.alpha) =ᵐ[P]
        fun ω ↦ (x ^ pref.alpha * crraWealthMomentFactor mkt pref π c (τ : ℝ) r) *
          Zp r.toNNReal ω := by
    intro r hr
    have hr_mem : r.toNNReal ∈ Icc τ mkt.T :=
      ⟨by rw [← NNReal.coe_le_coe, Real.coe_toNNReal r (τ.coe_nonneg.trans hr.1)]; exact hr.1,
       Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
    filter_upwards [wealthProcess_rpow_eq_ae hW hc mkt pref' hadm hr_mem.1 hr_mem.2 hx] with ω hXr
    have hcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r (τ.coe_nonneg.trans hr.1)
    rw [hM_eq r hr]
    simpa [pref', Zp, Hp, H, hcoe] using hXr
  let cT_sum : ℝ := ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))
  have hXT_int : Integrable
      (fun ω ↦ cT_sum * (wealthProcess hW mkt π c τ x mkt.T ω) ^ pref.alpha) P := by
    refine ((hZp_mart.1.integrable mkt.T).const_mul
      (cT_sum * (x ^ pref.alpha *
        crraWealthMomentFactor mkt pref π c (τ : ℝ) (mkt.T : ℝ)))).congr ?_
    filter_upwards [hXr_moment (mkt.T : ℝ) ⟨NNReal.coe_le_coe.mpr hτT, le_rfl⟩] with ω hXT
    simp only [Real.toNNReal_coe] at hXT
    rw [hXT]
    ring
  have hXT_integral :
      (∫ ω, cT_sum * (wealthProcess hW mkt π c τ x mkt.T ω) ^ pref.alpha ∂P) =
        x ^ pref.alpha * (cT_sum * crraWealthMomentFactor mkt pref π c (τ : ℝ) (mkt.T : ℝ)) := by
    have hcongr :
        (fun ω ↦ cT_sum * (wealthProcess hW mkt π c τ x mkt.T ω) ^ pref.alpha) =ᵐ[P]
        fun ω ↦ (cT_sum * (x ^ pref.alpha *
          crraWealthMomentFactor mkt pref π c (τ : ℝ) (mkt.T : ℝ))) * Zp mkt.T ω := by
      filter_upwards [hXr_moment (mkt.T : ℝ) ⟨NNReal.coe_le_coe.mpr hτT, le_rfl⟩] with ω hXT
      simp only [Real.toNNReal_coe] at hXT
      rw [hXT]
      ring
    rw [integral_congr_ae hcongr, integral_const_mul, hZp_mean mkt.T]
    ring
  let w : ℝ → ℝ := (Icc (τ : ℝ) (mkt.T : ℝ)).indicator fun r ↦
    x ^ pref.alpha *
      (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
        (c i r.toNNReal) ^ pref.alpha) *
      crraWealthMomentFactor mkt pref π c (τ : ℝ) r
  obtain ⟨hM_cont, _, _⟩ := crraWealthMomentFactor_ac_and_deriv mkt pref hadm hτT
  have hw_meas : Measurable w := by
    refine (Measurable.indicator ?_ measurableSet_Icc)
    refine (measurable_const.mul ?_).mul hM_cont.measurable
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_id.sub measurable_const))).mul
      (((hadm.2 i).1.comp continuous_real_toNNReal.measurable).pow_const pref.alpha)
  obtain ⟨MM, hMM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont.continuousOn
  let R_max : ℝ := ∑ i : Fin N,
    Real.exp (|pref.alpha * pref.rho i| * ((mkt.T : ℝ) + (t : ℝ))) * B ^ pref.alpha
  let Cw : ℝ := x ^ pref.alpha * R_max * max MM 0
  have hR0 : 0 ≤ R_max := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hB0 _)
  have hCw0 : 0 ≤ Cw := mul_nonneg (mul_nonneg (Real.rpow_nonneg hx.le _) hR0) (le_max_right MM 0)
  have hw_bdd : ∀ r ∈ Icc (τ : ℝ) (mkt.T : ℝ), |w r| ≤ Cw := by
    intro r hr
    have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp only [w, Set.indicator_of_mem hr]
    dsimp only [Cw]
    unfold crraWealthMomentFactor
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _),
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((hadm.2 i).2.1 r.toNNReal hrT) _)),
      abs_of_nonneg (Real.exp_pos _).le]
    gcongr
    · refine Finset.sum_le_sum fun i _ ↦ ?_
      refine mul_le_mul ?_ (Real.rpow_le_rpow ((hadm.2 i).2.1 r.toNNReal hrT)
        (hB i r.toNNReal hrT).2.2.2 pref.alpha_pos.le)
        (Real.rpow_nonneg ((hadm.2 i).2.1 r.toNNReal hrT) _) (Real.exp_pos _).le
      refine Real.exp_le_exp.mpr ?_
      have habs_rt : |r - (t : ℝ)| ≤ (mkt.T : ℝ) + (t : ℝ) := by
        calc |r - (t : ℝ)| ≤ |r| + |(t : ℝ)| := abs_sub _ _
          _ = r + (t : ℝ) := by
              rw [abs_of_nonneg (τ.coe_nonneg.trans hr.1), abs_of_nonneg t.coe_nonneg]
          _ ≤ (mkt.T : ℝ) + (t : ℝ) := by linarith [hr.2]
      calc -pref.alpha * pref.rho i * (r - (t : ℝ))
          ≤ |-pref.alpha * pref.rho i * (r - (t : ℝ))| := le_abs_self _
        _ = |pref.alpha * pref.rho i| * |r - (t : ℝ)| := by
            rw [abs_mul, abs_mul, abs_neg, ← abs_mul]
        _ ≤ |pref.alpha * pref.rho i| * ((mkt.T : ℝ) + (t : ℝ)) :=
            mul_le_mul_of_nonneg_left habs_rt (abs_nonneg _)
    · exact ((le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMM r hr)).trans (le_max_left MM 0)
  have hH_loc := hH_bi.locallyBrownianIntegrable
  have hZH_mart := hW.martingale_stochasticExp_of_bdd hc hH_loc.isStronglyPredictable hK₀0
    (fun u ω ↦ by
      rw [shiftedVolatilityProcess_def]
      split_ifs with h
      · exact (hK₀ u h.2).2
      · simpa using hK₀0)
  obtain ⟨ZH_pred, hZH_pred, hind_ZH⟩ :=
    hZH_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hH_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  obtain ⟨Zp_pred, hZp_pred, hind_Zp⟩ :=
    hZp_mart.1.stronglyAdapted.exists_isStronglyPredictable_indist_of_ae_isLeftContinuous
      ((hW.ae_continuous_stochasticExp hc hHp_loc).mono fun _ hω ↦ hω.isLeftContinuous)
  let X_pred : ℝ → Ω → ℝ := fun r ω ↦
    x * Real.exp (∫ u in (0 : ℝ)..r, shiftedDriftRate mkt π c τ u.toNNReal) *
      ZH_pred r.toNNReal ω
  have hX_pred_meas : Measurable (Function.uncurry X_pred) := by
    have hdr_m : Measurable (fun r : ℝ ↦ shiftedDriftRate mkt π c τ r.toNNReal) :=
      Measurable.ite
        (((measurableSet_Ioi (a := τ)).inter (measurableSet_Iic (a := mkt.T))).preimage
          continuous_real_toNNReal.measurable)
        ((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable)
        measurable_const
    have hp_cont : Continuous
        (fun r : ℝ ↦ ∫ u in (0 : ℝ)..r, shiftedDriftRate mkt π c τ u.toNNReal) := by
      rw [continuous_iff_continuousAt]
      intro r
      have hle_r : -(|r| + 1) ≤ |r| + 1 := by linarith [abs_nonneg r]
      have hdr_int (a b : ℝ) :
          IntervalIntegrable (fun u : ℝ ↦ shiftedDriftRate mkt π c τ u.toNNReal) volume a b :=
        IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
          hdr_m.aestronglyMeasurable (.of_forall fun u ↦ by
            dsimp only
            rw [Real.norm_eq_abs, shiftedDriftRate_def]
            split_ifs with h
            · exact (hK₀ u.toNNReal h.2).1
            · simpa using hK₀0)
      have hint_on : IntegrableOn (fun u : ℝ ↦ shiftedDriftRate mkt π c τ u.toNNReal)
          (uIcc (-(|r| + 1)) (|r| + 1)) volume := by
        rw [Set.uIcc_of_le hle_r]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hle_r).mp
          (hdr_int (-(|r| + 1)) (|r| + 1))
      have h_ivl := intervalIntegral.continuousOn_primitive_interval hint_on
      rw [Set.uIcc_of_le hle_r] at h_ivl
      have hcat : ContinuousAt (fun z ↦
          (∫ u in (0 : ℝ)..(-(|r| + 1)), shiftedDriftRate mkt π c τ u.toNNReal) +
            ∫ u in -(|r| + 1)..z, shiftedDriftRate mkt π c τ u.toNNReal) r :=
        continuousAt_const.add (h_ivl.continuousAt
          (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
            (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])))
      refine hcat.congr (Filter.Eventually.mono
        (Icc_mem_nhds (a := -(|r| + 1)) (b := |r| + 1) (x := r)
          (by linarith [neg_abs_le r]) (by linarith [le_abs_self r])) fun z _ ↦ ?_)
      exact intervalIntegral.integral_add_adjacent_intervals
        (hdr_int 0 (-(|r| + 1))) (hdr_int (-(|r| + 1)) z)
    have hZH_m : Measurable (fun q : ℝ × Ω ↦ ZH_pred q.1.toNNReal q.2) :=
      (hZH_pred.mono ℱ.predictable_le_prod).measurable.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd)
    exact ((measurable_const.mul (Real.continuous_exp.measurable.comp
      (hp_cont.measurable.comp measurable_fst)))).mul hZH_m
  let μR : Measure ℝ := volume.restrict (Ioc (τ : ℝ) (mkt.T : ℝ))
  have hL_meas : Measurable (fun q : ℝ × Ω ↦
      ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (q.1 - (t : ℝ))) *
        (c i q.1.toNNReal * X_pred q.1 q.2) ^ pref.alpha) :=
    Finset.measurable_sum Finset.univ fun i _ ↦
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_fst.sub measurable_const))).mul
        ((((hadm.2 i).1.comp continuous_real_toNNReal.measurable).comp measurable_fst |>.mul
          hX_pred_meas).pow_const pref.alpha)
  have hR_meas : Measurable (fun q : ℝ × Ω ↦ w q.1 * Zp_pred q.1.toNNReal q.2) :=
    (hw_meas.comp measurable_fst).mul
      ((hZp_pred.mono ℱ.predictable_le_prod).measurable.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
  have h_pair : ∀ᵐ q : ℝ × Ω ∂μR.prod P,
      (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (q.1 - (t : ℝ))) *
        (c i q.1.toNNReal * X_pred q.1 q.2) ^ pref.alpha) =
      w q.1 * Zp_pred q.1.toNNReal q.2 := by
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hL_meas hR_meas)]
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine .of_forall fun r hr ↦ ?_
    have hr_mem : r ∈ Icc (τ : ℝ) (mkt.T : ℝ) := Ioc_subset_Icc_self hr
    have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    filter_upwards [hXr_moment r hr_mem, hind_ZH, hind_Zp] with ω hg hZH hZp
    have hX_eq : X_pred r ω = wealthProcess hW mkt π c τ x r.toNNReal ω := by
      dsimp only [X_pred]
      rw [wealthProcess_def, Real.coe_toNNReal r (τ.coe_nonneg.trans hr.1.le), hZH r.toNNReal]
    rw [hX_eq, hZp r.toNNReal]
    have hXpos : 0 < wealthProcess hW mkt π c τ x r.toNNReal ω :=
      wealthProcess_pos hW mkt π c τ hx r.toNNReal ω
    simp_rw [Real.mul_rpow ((hadm.2 _).2.1 r.toNNReal hrT) hXpos.le, hg]
    simp only [w, Set.indicator_of_mem hr_mem, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h_pair_swap : ∀ᵐ ω ∂P, ∀ᵐ r ∂μR,
      (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
        (c i r.toNNReal * X_pred r ω) ^ pref.alpha) =
      w r * Zp_pred r.toNNReal ω := by
    have h_pair_swap_aux : ∀ᵐ z ∂(P.prod μR),
        (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (z.2 - (t : ℝ))) *
          (c i z.2.toNNReal * X_pred z.2 z.1) ^ pref.alpha) =
        w z.2 * Zp_pred z.2.toNNReal z.1 :=
      Measure.measurePreserving_swap.quasiMeasurePreserving.ae h_pair
    exact (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hL_meas.comp measurable_swap) (hR_meas.comp measurable_swap))).mp
      h_pair_swap_aux
  have hτT_real : (τ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr hτT
  have hint_prod_ae : ∀ᵐ ω ∂P,
      (∫ r in (τ : ℝ)..(mkt.T : ℝ),
        ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
          (c i r.toNNReal * wealthProcess hW mkt π c τ x r.toNNReal ω) ^ pref.alpha) =
      ∫ r in (τ : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω := by
    filter_upwards [h_pair_swap, hind_ZH, hind_Zp] with ω hω hZH hZp
    rw [intervalIntegral.integral_of_le hτT_real, intervalIntegral.integral_of_le hτT_real]
    refine setIntegral_congr_ae measurableSet_Ioc
      (((ae_restrict_iff' measurableSet_Ioc).mp hω).mono fun r hr_eq hr ↦ ?_)
    have hX_eq : X_pred r ω = wealthProcess hW mkt π c τ x r.toNNReal ω := by
      dsimp only [X_pred]
      rw [wealthProcess_def, Real.coe_toNNReal r (τ.coe_nonneg.trans hr.1.le), hZH r.toNNReal]
    have hZp_r : Zp_pred r.toNNReal ω = Zp r.toNNReal ω := hZp r.toNNReal
    rw [← hX_eq, ← hZp_r]
    exact hr_eq hr
  have hZp_aem : AEStronglyMeasurable (fun q : ℝ × Ω ↦ Zp q.1.toNNReal q.2) (μR.prod P) :=
    ((hZp_pred.mono ℱ.predictable_le_prod).measurable.comp
      ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
        measurable_snd)).aestronglyMeasurable.congr
      ((Measure.quasiMeasurePreserving_snd.ae hind_Zp).mono fun q hq ↦ hq q.1.toNNReal)
  have hf_aem : AEStronglyMeasurable (fun q : ℝ × Ω ↦ w q.1 * Zp q.1.toNNReal q.2) (μR.prod P) :=
    (hw_meas.comp measurable_fst).aestronglyMeasurable.mul hZp_aem
  have hf_int : Integrable (fun q : ℝ × Ω ↦ w q.1 * Zp q.1.toNNReal q.2) (μR.prod P) := by
    rw [integrable_prod_iff hf_aem]
    refine ⟨?_, ?_⟩
    · rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun r _ ↦ (hZp_mart.1.integrable r.toNNReal).const_mul (w r)
    · have hdom_aem : AEStronglyMeasurable
          (fun r : ℝ ↦ ∫ ω, ‖w r * Zp r.toNNReal ω‖ ∂P) μR :=
        hf_aem.norm.integral_prod_right'
      refine Integrable.mono'
        (integrable_const (Cw * (1 + Real.exp (B_p ^ 2 * (mkt.T : ℝ))))) hdom_aem ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      refine .of_forall fun r hr ↦ ?_
      have hr_mem : r ∈ Icc (τ : ℝ) (mkt.T : ℝ) := Ioc_subset_Icc_self hr
      have hrT : (r.toNNReal : ℝ) ≤ (mkt.T : ℝ) := by
        rw [Real.coe_toNNReal r (τ.coe_nonneg.trans hr.1.le)]; exact hr.2
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      have h1 : (∫ ω, ‖w r * Zp r.toNNReal ω‖ ∂P) = |w r| * ∫ ω, |Zp r.toNNReal ω| ∂P := by
        simp_rw [Real.norm_eq_abs, abs_mul, integral_const_mul]
      rw [h1]
      have hsqP : Integrable (fun ω ↦ Zp r.toNNReal ω ^ 2) P := by
        refine ((hW.martingale_stochasticExp_of_bdd hc (hHp_loc.isStronglyPredictable.const_mul 2)
          (mul_nonneg zero_le_two hBp0) (fun u ω ↦ by
            rw [abs_mul, abs_of_pos zero_lt_two]
            exact mul_le_mul_of_nonneg_left (hHp_bdd u ω) zero_le_two)).1.integrable
          r.toNNReal |>.const_mul (Real.exp (B_p ^ 2 * (r.toNNReal : ℝ)))).mono'
          (AEStronglyMeasurable.pow
            (((hZp_mart.1.stronglyAdapted r.toNNReal).mono (ℱ.le r.toNNReal)).aestronglyMeasurable)
            2)
          ?_
        filter_upwards
          [((hW.stochasticExp_rpow_indist hc hHp_loc 2).ae_eq_eval r.toNNReal)] with ω h
        have hHp_meas : Measurable (fun u : ℝ≥0 ↦ Hp u ω) :=
          ((hHp_loc.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk (measurable_const (a := ω))))
        have hqv : itoQuadVar Hp r.toNNReal ω ≤ B_p ^ 2 * (r.toNNReal : ℝ) := by
          rw [itoQuadVar_apply]
          calc ∫ u in Set.Ioc 0 r.toNNReal, (Hp u ω) ^ 2 ∂nnvolume
              ≤ ∫ _ in Set.Ioc 0 r.toNNReal, B_p ^ 2 ∂nnvolume :=
                setIntegral_mono_on (g := fun _ : ℝ≥0 ↦ B_p ^ 2)
                  (((integrableOn_const (by simp) :
                      IntegrableOn (fun _ : ℝ≥0 ↦ B_p ^ 2) (Set.Ioc 0 r.toNNReal) nnvolume)).mono'
                    (hHp_meas.pow_const 2).aestronglyMeasurable
                    (.of_forall fun u ↦ by
                      rw [Real.norm_of_nonneg (sq_nonneg _)]
                      exact sq_le_sq.mpr ((hHp_bdd u ω).trans_eq (abs_of_nonneg hBp0).symm)))
                  (integrableOn_const (by simp)) measurableSet_Ioc
                  (fun u _ ↦ sq_le_sq.mpr ((hHp_bdd u ω).trans_eq (abs_of_nonneg hBp0).symm))
            _ = B_p ^ 2 * (r.toNNReal : ℝ) := by
                rw [setIntegral_const, Measure.real, nnvolume_apply, NNReal.image_coe_Ioc,
                  Real.volume_Ioc, NNReal.coe_zero, sub_zero,
                  ENNReal.toReal_ofReal r.toNNReal.coe_nonneg, smul_eq_mul, mul_comm]
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have heq2 : Zp r.toNNReal ω ^ 2 =
            hW.stochasticExp (fun s ω' ↦ 2 * Hp s ω') r.toNNReal ω *
              Real.exp (itoQuadVar Hp r.toNNReal ω) := by
          have h' : hW.stochasticExp (fun s ω' ↦ 2 * Hp s ω') r.toNNReal ω *
              Real.exp (2 * (2 - 1) / 2 * itoQuadVar Hp r.toNNReal ω) = Zp r.toNNReal ω ^ 2 := by
            simpa only [Pi.pow_apply, Real.rpow_two, Zp] using h.symm
          simpa [show (2 : ℝ) * (2 - 1) / 2 = 1 by norm_num] using h'.symm
        rw [heq2, mul_comm]
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hqv)
          (hW.stochasticExp_pos _ r.toNNReal ω).le
      have habs_le_sq (y : ℝ) : |y| ≤ 1 + y ^ 2 := by
        nlinarith [sq_nonneg (|y| - 1), sq_abs y]
      have h2 : ∫ ω, |Zp r.toNNReal ω| ∂P ≤ 1 + Real.exp (B_p ^ 2 * (mkt.T : ℝ)) := by
        calc ∫ ω, |Zp r.toNNReal ω| ∂P
            ≤ ∫ ω, (1 + Zp r.toNNReal ω ^ 2) ∂P :=
              integral_mono_ae (hZp_mart.1.integrable r.toNNReal).norm
                ((integrable_const 1).add hsqP) (.of_forall fun ω ↦ habs_le_sq _)
          _ = 1 + ∫ ω, Zp r.toNNReal ω ^ 2 ∂P := by
              rw [integral_add (integrable_const 1) hsqP, integral_const, Measure.real,
                measure_univ, ENNReal.toReal_one, one_smul]
          _ ≤ 1 + Real.exp (B_p ^ 2 * (mkt.T : ℝ)) := by
              gcongr
              exact (hZp_mart.2.2 r.toNNReal).trans
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrT (sq_nonneg B_p)))
      exact mul_le_mul (hw_bdd r hr_mem) h2 (integral_nonneg fun _ ↦ abs_nonneg _) hCw0
  have h_ivl_int : Integrable (fun ω ↦ ∫ r in (τ : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω) P := by
    have h_eq : (fun ω ↦ ∫ r in (τ : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω) =
        fun ω ↦ ∫ r, w r * Zp r.toNNReal ω ∂μR := by
      ext ω; exact intervalIntegral.integral_of_le hτT_real
    rw [h_eq]
    exact hf_int.integral_prod_right
  have h_fubini :
      (∫ ω, (∫ r in (τ : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω) ∂P) =
        ∫ r in (τ : ℝ)..(mkt.T : ℝ), w r := by
    have h_lhs : (∫ ω, (∫ r in (τ : ℝ)..(mkt.T : ℝ), w r * Zp r.toNNReal ω) ∂P) =
        ∫ ω, ∫ r, w r * Zp r.toNNReal ω ∂μR ∂P := by
      simp_rw [intervalIntegral.integral_of_le hτT_real]; rfl
    have h_fub1 : (∫ q, w q.1 * Zp q.1.toNNReal q.2 ∂(μR.prod P)) =
        ∫ ω, ∫ r, w r * Zp r.toNNReal ω ∂μR ∂P :=
      integral_prod_symm (fun q : ℝ × Ω ↦ w q.1 * Zp q.1.toNNReal q.2) hf_int
    have h_fub2 : (∫ q, w q.1 * Zp q.1.toNNReal q.2 ∂(μR.prod P)) =
        ∫ r, ∫ ω, w r * Zp r.toNNReal ω ∂P ∂μR :=
      integral_prod (fun q : ℝ × Ω ↦ w q.1 * Zp q.1.toNNReal q.2) hf_int
    rw [h_lhs, ← h_fub1, h_fub2, intervalIntegral.integral_of_le hτT_real]
    refine setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ ?_
    rw [integral_const_mul, hZp_mean r.toNNReal, mul_one]
  have hw_int_eq : (∫ r in (τ : ℝ)..(mkt.T : ℝ), w r) =
      x ^ pref.alpha *
        ∫ r in (τ : ℝ)..(mkt.T : ℝ),
          (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
            (c i r.toNNReal) ^ pref.alpha) *
          crraWealthMomentFactor mkt pref π c (τ : ℝ) r := by
    rw [intervalIntegral.integral_of_le hτT_real, intervalIntegral.integral_of_le hτT_real,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    simp only [w, Set.indicator_of_mem (Ioc_subset_Icc_self hr)]
    ring
  have h_run_int : Integrable
      (fun ω ↦ ∫ r in (τ : ℝ)..(mkt.T : ℝ),
        ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
          (c i r.toNNReal * wealthProcess hW mkt π c τ x r.toNNReal ω) ^ pref.alpha) P :=
    h_ivl_int.congr (hint_prod_ae.mono fun _ h ↦ h.symm)
  rw [integral_add hXT_int h_run_int, hXT_integral, integral_congr_ae hint_prod_ae,
    h_fubini, hw_int_eq]
  unfold crraAuxiliaryObj
  dsimp only [cT_sum]
  ring

/-! ### 2. Closed-Form Solution and Uniqueness for the Auxiliary Bernoulli ODE -/

/-- Literal drift coefficient `α (μ - ν)^2 / (2 (1 - α) σ^2)` printed in Section 3
(`\label{Pre-CRRA}`, line 613). -/
def crraBernoulliLitDrift {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N) : ℝ :=
  pref.alpha * (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2)

/-- Function-level unfolding of `crraBernoulliLitDrift`. -/
theorem crraBernoulliLitDrift_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N) :
    crraBernoulliLitDrift mkt pref =
      pref.alpha * (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2) := rfl

/-- General risk-free-adjusted drift coefficient `α (ν + (μ - ν)^2 / (2 (1 - α) σ^2))`
of the CRRA auxiliary HJB Bernoulli ODE. -/
def crraBernoulliHjbDrift {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N) : ℝ :=
  pref.alpha * (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2))

/-- Function-level unfolding of `crraBernoulliHjbDrift`. -/
theorem crraBernoulliHjbDrift_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N) :
    crraBernoulliHjbDrift mkt pref =
      pref.alpha * (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2)) := rfl

/-- Predicate characterizing a positive differentiable solution `θ^t : ℝ → ℝ` on `[t, T]` of the
CRRA auxiliary Bernoulli ODE (`Section 3`, lines 610–619) with linear rate `β`:
`θ'(s) + β θ(s) + (1 - α) N^{1/(α - 1)} (∑_i e^{α ρ_i (s - t) / (α - 1)}) θ(s)^{α/(α - 1)} = 0`,
`θ(T) = (1 / N) ∑_i e^{-α ρ_i (T - t)}`. -/
def IsCrraBernoulliOdeSol {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (β : ℝ) (t : ℝ≥0) (θ : ℝ → ℝ) : Prop :=
  ContinuousOn θ (Icc (t : ℝ) (mkt.T : ℝ)) ∧
    θ (mkt.T : ℝ) = (1 / (N : ℝ)) *
      ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) ∧
    (∀ s ∈ Icc (t : ℝ) (mkt.T : ℝ), 0 < θ s) ∧
    ∀ s ∈ Icc (t : ℝ) (mkt.T : ℝ),
      HasDerivAt θ
        (-(β * θ s +
          (1 - pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
            (∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1))) *
            (θ s) ^ (pref.alpha / (pref.alpha - 1)))) s

/-- Transformed linear auxiliary function `z^t(s)` solving
`z'(s) + (β / (1 - α)) z(s) + N^{1/(α - 1)} ∑_i e^{α ρ_i (s - t) / (α - 1)} = 0`
with `z^t(T) = ((1 / N) ∑_i e^{-α ρ_i (T - t)})^{1/(1 - α)}`. -/
def crraBernoulliLinearFactor {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (β : ℝ) (t : ℝ≥0) (s : ℝ) : ℝ :=
  let lam : ℝ := β / (1 - pref.alpha)
  let zT : ℝ := ((1 / (N : ℝ)) *
    ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) ^
      (1 / (1 - pref.alpha))
  Real.exp (lam * ((mkt.T : ℝ) - s)) * zT +
    ∫ r in s..(mkt.T : ℝ),
      Real.exp (lam * (r - s)) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
        ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1))

/-- Function-level unfolding of `crraBernoulliLinearFactor`. -/
theorem crraBernoulliLinearFactor_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (β : ℝ) (t : ℝ≥0) (s : ℝ) :
    crraBernoulliLinearFactor mkt pref β t s =
      let lam : ℝ := β / (1 - pref.alpha)
      let zT : ℝ := ((1 / (N : ℝ)) *
        ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) ^
          (1 / (1 - pref.alpha))
      Real.exp (lam * ((mkt.T : ℝ) - s)) * zT +
        ∫ r in s..(mkt.T : ℝ),
          Real.exp (lam * (r - s)) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
            ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1)) :=
  rfl

/-- Explicit closed-form solution `θ^t(s) = (z^t(s))^{1 - α}` of the CRRA auxiliary Bernoulli
ODE (`Section 3`, lines 610–619). -/
def crraBernoulliSol {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (β : ℝ) (t : ℝ≥0) (s : ℝ) : ℝ :=
  (crraBernoulliLinearFactor mkt pref β t s) ^ (1 - pref.alpha)

/-- Function-level unfolding of `crraBernoulliSol`. -/
theorem crraBernoulliSol_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (β : ℝ) (t : ℝ≥0) (s : ℝ) :
    crraBernoulliSol mkt pref β t s =
      (crraBernoulliLinearFactor mkt pref β t s) ^ (1 - pref.alpha) := rfl

/-- Strict positivity `0 < z^t(s)` on `[t, T]` when `0 < N`. -/
private lemma crraBernoulliLinearFactor_pos {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) (t : ℝ≥0) {s : ℝ} (hsT : s ≤ (mkt.T : ℝ)) :
    0 < crraBernoulliLinearFactor mkt pref β t s := by
  unfold crraBernoulliLinearFactor
  dsimp only
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsumT : 0 < ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) :=
    Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hzT : 0 < ((1 / (N : ℝ)) *
      ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) ^
        (1 / (1 - pref.alpha)) :=
    Real.rpow_pos_of_pos (mul_pos (one_div_pos.mpr hNpos) hsumT) _
  have hint_nonneg : 0 ≤ ∫ r in s..(mkt.T : ℝ),
      Real.exp (β / (1 - pref.alpha) * (r - s)) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
        ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1)) := by
    refine intervalIntegral.integral_nonneg hsT fun r _ ↦ ?_
    have h1 : 0 ≤ Real.exp (β / (1 - pref.alpha) * (r - s)) := (Real.exp_pos _).le
    have h2 : 0 ≤ (N : ℝ) ^ (1 / (pref.alpha - 1)) := Real.rpow_nonneg hNpos.le _
    have h3 : 0 ≤ ∑ i : Fin N,
        Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1)) :=
      Finset.sum_nonneg fun i _ ↦ (Real.exp_pos _).le
    positivity
  linarith [mul_pos (Real.exp_pos (β / (1 - pref.alpha) * ((mkt.T : ℝ) - s))) hzT]

/-- Continuity of `r ↦ ∑ i : Fin N, exp (α ρ_i (r - t) / (α - 1))`. -/
private lemma continuous_sum_exp_rho {N : ℕ} (pref : CoalitionParams N) (t : ℝ≥0) :
    Continuous (fun r : ℝ ↦ ∑ i : Fin N,
      Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1))) := by
  suffices h : ∀ S : Finset (Fin N), Continuous
      (fun r : ℝ ↦ ∑ i ∈ S,
        Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1))) from h Finset.univ
  intro S; induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i S' _ ih =>
      have heq_s : (fun r : ℝ ↦ ∑ k ∈ insert i S',
          Real.exp (pref.alpha * pref.rho k * (r - (t : ℝ)) / (pref.alpha - 1))) =
          fun r : ℝ ↦ Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1)) +
            ∑ k ∈ S', Real.exp (pref.alpha * pref.rho k * (r - (t : ℝ)) / (pref.alpha - 1)) := by
        ext r; exact Finset.sum_insert ‹_›
      rw [heq_s]
      exact (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).div_const _)).add ih

/-- Exact derivative of `crraBernoulliLinearFactor` on `ℝ`. -/
private lemma crraBernoulliLinearFactor_hasDerivAt {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) (t : ℝ≥0) (s : ℝ) :
    HasDerivAt (crraBernoulliLinearFactor mkt pref β t)
      (-((β / (1 - pref.alpha)) * crraBernoulliLinearFactor mkt pref β t s +
        (N : ℝ) ^ (1 / (pref.alpha - 1)) *
          ∑ i : Fin N,
            Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)))) s := by
  let lam : ℝ := β / (1 - pref.alpha)
  let zT : ℝ := ((1 / (N : ℝ)) *
    ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) ^
      (1 / (1 - pref.alpha))
  let g : ℝ → ℝ := fun r ↦
    Real.exp (lam * r) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
      ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1))
  have hg_cont : Continuous g :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).mul (continuous_sum_exp_rho pref t)
  have heq : crraBernoulliLinearFactor mkt pref β t =
      fun u ↦ Real.exp (-lam * u) *
        (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in u..(mkt.T : ℝ), g r) := by
    ext u
    unfold crraBernoulliLinearFactor
    dsimp only [lam, zT, g]
    have h1 : Real.exp (-lam * u) * (Real.exp (lam * (mkt.T : ℝ)) * zT) =
        Real.exp (lam * ((mkt.T : ℝ) - u)) * zT := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    have h2 : Real.exp (-lam * u) * (∫ r in u..(mkt.T : ℝ), g r) =
        ∫ r in u..(mkt.T : ℝ),
          Real.exp (lam * (r - u)) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
            ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (r - (t : ℝ)) / (pref.alpha - 1)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      dsimp only [g]
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add]
      congr 3
      ring
    rw [mul_add, h1, h2]
  rw [heq]
  have hd_exp : HasDerivAt (fun u ↦ Real.exp (-lam * u)) (-lam * Real.exp (-lam * s)) s := by
    simpa [mul_comm] using (((hasDerivAt_id s).const_mul (-lam)).exp)
  have hd_int : HasDerivAt (fun u ↦ ∫ r in u..(mkt.T : ℝ), g r) (-g s) s :=
    intervalIntegral.integral_hasDerivAt_left
      (hg_cont.intervalIntegrable s (mkt.T : ℝ))
      (hg_cont.stronglyMeasurableAtFilter volume (nhds s))
      hg_cont.continuousAt
  have hd_prod : HasDerivAt
      (fun u ↦ Real.exp (-lam * u) *
        (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in u..(mkt.T : ℝ), g r))
      (-lam * Real.exp (-lam * s) *
        (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in s..(mkt.T : ℝ), g r) +
        Real.exp (-lam * s) * -g s) s :=
    hd_exp.mul (hd_int.const_add (Real.exp (lam * (mkt.T : ℝ)) * zT))
  refine hd_prod.congr_deriv ?_
  have hval : crraBernoulliLinearFactor mkt pref β t s =
      Real.exp (-lam * s) * (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in s..(mkt.T : ℝ), g r) :=
    congrFun heq s
  have hcancel : Real.exp (-lam * s) * g s =
      (N : ℝ) ^ (1 / (pref.alpha - 1)) *
        ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) := by
    dsimp only [g]
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add,
      show -lam * s + lam * s = 0 by ring, Real.exp_zero, one_mul]
  calc -lam * Real.exp (-lam * s) *
          (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in s..(mkt.T : ℝ), g r) +
        Real.exp (-lam * s) * -g s
      = -(lam * (Real.exp (-lam * s) *
          (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in s..(mkt.T : ℝ), g r)) +
          Real.exp (-lam * s) * g s) := by ring
    _ = -(lam * ((fun u ↦ Real.exp (-lam * u) *
            (Real.exp (lam * (mkt.T : ℝ)) * zT + ∫ r in u..(mkt.T : ℝ), g r)) s) +
          (N : ℝ) ^ (1 / (pref.alpha - 1)) *
            ∑ i : Fin N,
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1))) := by
        dsimp only [lam]
        rw [hcancel]

/-- Positivity `0 < crraBernoulliSol mkt pref β t s` on `[t, T]` when `0 < N`. -/
theorem crraBernoulliSol_pos {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) (t : ℝ≥0) {s : ℝ} (hsT : s ≤ (mkt.T : ℝ)) :
    0 < crraBernoulliSol mkt pref β t s :=
  Real.rpow_pos_of_pos (crraBernoulliLinearFactor_pos hN mkt pref β t hsT) _

/-- `crraBernoulliSol mkt pref β t` is a positive smooth solution of `IsCrraBernoulliOdeSol`. -/
theorem crraBernoulliSol_isSol {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) (t : ℝ≥0) :
    IsCrraBernoulliOdeSol mkt pref β t (crraBernoulliSol mkt pref β t) := by
  have h1α : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
  have hα1 : pref.alpha - 1 ≠ 0 := sub_ne_zero.mpr pref.alpha_lt_one.ne
  refine ⟨?_, ?_, fun s hs ↦ crraBernoulliSol_pos hN mkt pref β t hs.2, fun s hs ↦ ?_⟩
  · have hlin_cont : Continuous (crraBernoulliLinearFactor mkt pref β t) :=
      Differentiable.continuous fun s ↦
        (crraBernoulliLinearFactor_hasDerivAt mkt pref β t s).differentiableAt
    exact (hlin_cont.rpow_const fun s ↦ by
      by_cases hsT : s ≤ (mkt.T : ℝ)
      · exact Or.inl (crraBernoulliLinearFactor_pos hN mkt pref β t hsT).ne'
      · exact Or.inr pref.one_sub_alpha_pos.le).continuousOn
  · unfold crraBernoulliSol crraBernoulliLinearFactor
    simp only [sub_self, mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsumT : 0 < ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ))) :=
      Finset.sum_pos (fun i _ ↦ Real.exp_pos _) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    rw [← Real.rpow_mul (mul_nonneg (one_div_nonneg.mpr hNpos.le) hsumT.le),
      one_div_mul_cancel h1α, Real.rpow_one]
  · let z : ℝ → ℝ := crraBernoulliLinearFactor mkt pref β t
    have hz_pos : 0 < z s := crraBernoulliLinearFactor_pos hN mkt pref β t hs.2
    have hdz := (crraBernoulliLinearFactor_hasDerivAt mkt pref β t s).rpow_const
      (p := 1 - pref.alpha) (Or.inl hz_pos.ne')
    refine hdz.congr_deriv ?_
    have hz_pow1 : z s ^ (1 - pref.alpha - 1) * z s = crraBernoulliSol mkt pref β t s := by
      unfold crraBernoulliSol
      rw [← Real.rpow_add_one hz_pos.ne', sub_add_cancel]
    have hz_pow2 : z s ^ (1 - pref.alpha - 1) =
        (crraBernoulliSol mkt pref β t s) ^ (pref.alpha / (pref.alpha - 1)) := by
      unfold crraBernoulliSol
      rw [← Real.rpow_mul hz_pos.le]
      congr 1
      field_simp
      ring
    set S_exp : ℝ :=
      ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1))
    dsimp only [z] at hz_pow1 hz_pow2 ⊢
    calc (-((β / (1 - pref.alpha)) * crraBernoulliLinearFactor mkt pref β t s +
            (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp)) *
          (1 - pref.alpha) * crraBernoulliLinearFactor mkt pref β t s ^ (1 - pref.alpha - 1)
        = -(β * (crraBernoulliLinearFactor mkt pref β t s ^ (1 - pref.alpha - 1) *
              crraBernoulliLinearFactor mkt pref β t s) +
            (1 - pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp *
              crraBernoulliLinearFactor mkt pref β t s ^ (1 - pref.alpha - 1)) := by
            field_simp
      _ = -(β * crraBernoulliSol mkt pref β t s +
            (1 - pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp *
              (crraBernoulliSol mkt pref β t s) ^ (pref.alpha / (pref.alpha - 1))) := by
            rw [hz_pow1, hz_pow2]

/-- Uniqueness of positive solutions to the CRRA auxiliary Bernoulli ODE on `[t, T]`. -/
theorem crraBernoulliSol_unique {N : ℕ} (_hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) {t : ℝ≥0} (htT : t ≤ mkt.T) {θ : ℝ → ℝ}
    (hθ : IsCrraBernoulliOdeSol mkt pref β t θ) :
    EqOn θ (crraBernoulliSol mkt pref β t) (Icc (t : ℝ) (mkt.T : ℝ)) := by
  have h1α : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
  have hα1 : pref.alpha - 1 ≠ 0 := sub_ne_zero.mpr pref.alpha_lt_one.ne
  let lam : ℝ := β / (1 - pref.alpha)
  let z : ℝ → ℝ := fun s ↦ (θ s) ^ (1 / (1 - pref.alpha))
  let z_star : ℝ → ℝ := crraBernoulliLinearFactor mkt pref β t
  let w : ℝ → ℝ := fun s ↦ Real.exp (lam * s) * (z s - z_star s)
  have hw_deriv : ∀ s ∈ Icc (t : ℝ) (mkt.T : ℝ), HasDerivAt w 0 s := by
    intro s hs_mem
    have hθs : 0 < θ s := hθ.2.2.1 s hs_mem
    set S_exp : ℝ :=
      ∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1))
    have hdz : HasDerivAt z
        (-((β / (1 - pref.alpha)) * z s + (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp)) s := by
      refine ((hθ.2.2.2 s hs_mem).rpow_const (p := 1 / (1 - pref.alpha))
        (Or.inl hθs.ne')).congr_deriv ?_
      have hpow1 : (θ s) ^ (1 / (1 - pref.alpha) - 1) * θ s = z s := by
        dsimp only [z]
        rw [← Real.rpow_add_one hθs.ne', sub_add_cancel]
      have hpow2 : (θ s) ^ (1 / (1 - pref.alpha) - 1) *
          (θ s) ^ (pref.alpha / (pref.alpha - 1)) = 1 := by
        rw [← Real.rpow_add hθs,
          show 1 / (1 - pref.alpha) - 1 + pref.alpha / (pref.alpha - 1) = 0 by
            field_simp; ring,
          Real.rpow_zero]
      dsimp only [z] at hpow1 ⊢
      calc (-(β * θ s +
              ((1 - pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp) *
                (θ s) ^ (pref.alpha / (pref.alpha - 1)))) *
            (1 / (1 - pref.alpha)) * (θ s) ^ (1 / (1 - pref.alpha) - 1)
          = -((β / (1 - pref.alpha)) * ((θ s) ^ (1 / (1 - pref.alpha) - 1) * θ s) +
              (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp *
                ((θ s) ^ (1 / (1 - pref.alpha) - 1) *
                  (θ s) ^ (pref.alpha / (pref.alpha - 1)))) := by
              field_simp
      _ = -((β / (1 - pref.alpha)) * (θ s) ^ (1 / (1 - pref.alpha)) +
            (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp) := by
              rw [hpow1, hpow2, mul_one]
    have hdzs : HasDerivAt z_star
        (-((β / (1 - pref.alpha)) * z_star s + (N : ℝ) ^ (1 / (pref.alpha - 1)) * S_exp)) s :=
      crraBernoulliLinearFactor_hasDerivAt mkt pref β t s
    have hdexp : HasDerivAt (fun u ↦ Real.exp (lam * u)) (lam * Real.exp (lam * s)) s := by
      simpa [mul_comm] using (((hasDerivAt_id s).const_mul lam).exp)
    refine (hdexp.mul (hdz.sub hdzs)).congr_deriv ?_
    dsimp only [lam]
    simp only [Pi.sub_apply]
    ring
  have hw_cont : ContinuousOn w (Icc (t : ℝ) (mkt.T : ℝ)) := fun s hs ↦
    (hw_deriv s hs).continuousAt.continuousWithinAt
  have hw_diff_int : DifferentiableOn ℝ w (interior (Icc (t : ℝ) (mkt.T : ℝ))) := fun s hs ↦
    (hw_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
  have hw_mono : MonotoneOn w (Icc (t : ℝ) (mkt.T : ℝ)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) hw_cont hw_diff_int
      (fun s hs ↦ by rw [(hw_deriv s (interior_subset hs)).deriv])
  have hw_anti : AntitoneOn w (Icc (t : ℝ) (mkt.T : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _) hw_cont hw_diff_int
      (fun s hs ↦ by rw [(hw_deriv s (interior_subset hs)).deriv])
  have hwT : w (mkt.T : ℝ) = 0 := by
    have hzsT : z_star (mkt.T : ℝ) =
        ((1 / (N : ℝ)) *
          ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) ^
            (1 / (1 - pref.alpha)) := by
      unfold z_star crraBernoulliLinearFactor
      simp only [sub_self, mul_zero, Real.exp_zero, one_mul,
        intervalIntegral.integral_same, add_zero]
    dsimp only [w, z]
    rw [hθ.2.1, hzsT, sub_self, mul_zero]
  intro s hs
  have htT_real : (t : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr htT
  have hw_eq : w s = w (mkt.T : ℝ) :=
    le_antisymm (hw_mono hs (right_mem_Icc.mpr htT_real) hs.2)
      (hw_anti hs (right_mem_Icc.mpr htT_real) hs.2)
  rw [hwT] at hw_eq
  have hdiff0 : z s - z_star s = 0 := (mul_eq_zero.mp hw_eq).resolve_left (Real.exp_pos _).ne'
  have hz_eq : z s = z_star s := sub_eq_zero.mp hdiff0
  have hθs : 0 ≤ θ s := (hθ.2.2.1 s hs).le
  calc θ s = (z s) ^ (1 - pref.alpha) := by
        dsimp only [z]
        rw [← Real.rpow_mul hθs, one_div_mul_cancel h1α, Real.rpow_one]
    _ = (z_star s) ^ (1 - pref.alpha) := by rw [hz_eq]
    _ = crraBernoulliSol mkt pref β t s := rfl

/-! ### 3. Pre-Committed Optimal Strategy (`\label{Pre-CRRA}`, `\label{Pre-CRRA1}`)
and DPP Optimality -/

/-- Equal-split pre-committed investment strategy (`\label{Pre-CRRA}`):
`π_i^{t,*}(s) = (μ - ν) / (N (1 - α) σ^2)`, summing to `(μ - ν) / ((1 - α) σ^2)`. -/
def preCommittedPi {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (_ : Fin N) (_ : ℝ≥0) : ℝ :=
  (mkt.mu - mkt.nu) / ((N : ℝ) * (1 - pref.alpha) * mkt.sigma ^ 2)

/-- Pre-committed optimal consumption strategy (`\label{Pre-CRRA1}`):
`c_i^{t,*}(s) = (N θ^t(s) / e^{-α ρ_i (s - t)})^{1 / (α - 1)}`. -/
def preCommittedC {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (β : ℝ) (t : ℝ≥0) (i : Fin N) (s : ℝ≥0) : ℝ :=
  (((N : ℝ) * crraBernoulliSol mkt pref β t (s : ℝ)) /
    Real.exp (-pref.alpha * pref.rho i * ((s : ℝ) - (t : ℝ)))) ^ (1 / (pref.alpha - 1))

/-- Sum of `preCommittedPi` equals the Merton CRRA portfolio weight `(μ - ν) / ((1 - α) σ^2)`
(`\label{Pre-CRRA}`). -/
theorem sum_preCommittedPi {N : ℕ} (hN : 0 < N) (mkt : MarketParams) (pref : CoalitionParams N)
    (s : ℝ≥0) :
    (∑ i : Fin N, preCommittedPi mkt pref i s) =
      (mkt.mu - mkt.nu) / ((1 - pref.alpha) * mkt.sigma ^ 2) := by
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  simp only [preCommittedPi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Admissibility of the pre-committed strategy `(π^{t,*}, c^{t,*})` in `(L₊^∞(0, T))^{2N}`. -/
theorem preCommitted_isAdmissible {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) (t : ℝ≥0) :
    IsAdmissibleStrategy N mkt.T (preCommittedPi mkt pref) (preCommittedC mkt pref β t) := by
  have hθ_cont : Continuous (crraBernoulliSol mkt pref β t) :=
    (Differentiable.continuous fun s ↦
      (crraBernoulliLinearFactor_hasDerivAt mkt pref β t s).differentiableAt).rpow_const
      fun s ↦ by
        by_cases hsT : s ≤ (mkt.T : ℝ)
        · exact Or.inl (crraBernoulliLinearFactor_pos hN mkt pref β t hsT).ne'
        · exact Or.inr pref.one_sub_alpha_pos.le
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · refine isAdmissibleControl_const mkt.T ?_
    exact div_nonneg mkt.excessReturn_pos.le
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) pref.one_sub_alpha_pos.le) (sq_nonneg mkt.sigma))
  · refine ⟨?_, fun s hs ↦ Real.rpow_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (crraBernoulliSol_pos hN mkt pref β t (NNReal.coe_le_coe.mpr hs)).le)
      (Real.exp_pos _).le) _, ?_⟩
    · exact (((measurable_const.mul hθ_cont.measurable).div
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id.sub measurable_const)))).pow_const _).comp
        measurable_subtype_coe
    · have hquot_cont : Continuous (fun s : ℝ ↦
          ((N : ℝ) * crraBernoulliSol mkt pref β t s) /
            Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ)))) :=
        (continuous_const.mul hθ_cont).div
          (Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const)))
          fun s ↦ (Real.exp_pos _).ne'
      have hc_contOn : ContinuousOn (fun s : ℝ ↦
          (((N : ℝ) * crraBernoulliSol mkt pref β t s) /
            Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ)))) ^ (1 / (pref.alpha - 1)))
          (Icc (0 : ℝ) (mkt.T : ℝ)) :=
        hquot_cont.continuousOn.rpow_const fun s hs ↦
          Or.inl (div_pos (mul_pos (Nat.cast_pos.mpr hN)
            (crraBernoulliSol_pos hN mkt pref β t hs.2)) (Real.exp_pos _)).ne'
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc_contOn
      refine ⟨max M 0, le_max_right M 0, fun s hs ↦ ?_⟩
      have hsI : (s : ℝ) ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs⟩
      exact (le_abs_self _).trans ((hM (s : ℝ) hsI).trans (le_max_left M 0))

/-- Exact value `(x^α / α) θ^t(τ)` achieved by `(π^{t,*}, c^{t,*})` and optimality upper bound
`J^{λ, t}(τ, x; π, c) ≤ J^{λ, t}(τ, x; π^{t,*}, c^{t,*})` over all admissible `(π, c)`
(`Section 3`, DPP optimality of `\label{Pre-CRRA}`–`\label{Pre-CRRA1}`). -/
theorem preCommitted_maximizes_crraAuxiliaryObj {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) {t τ : ℝ≥0} (htτ : t ≤ τ) (hτT : τ ≤ mkt.T)
    {x : ℝ} (hx : 0 < x) {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) :
    crraAuxiliaryObj mkt pref t τ x π c ≤
      crraAuxiliaryObj mkt pref t τ x (preCommittedPi mkt pref)
        (preCommittedC mkt pref (crraBernoulliHjbDrift mkt pref) t) ∧
    crraAuxiliaryObj mkt pref t τ x (preCommittedPi mkt pref)
      (preCommittedC mkt pref (crraBernoulliHjbDrift mkt pref) t) =
        (x ^ pref.alpha / pref.alpha) *
          crraBernoulliSol mkt pref (crraBernoulliHjbDrift mkt pref) t (τ : ℝ) := by
  let β : ℝ := crraBernoulliHjbDrift mkt pref
  let θ : ℝ → ℝ := crraBernoulliSol mkt pref β t
  have hθ_sol := crraBernoulliSol_isSol hN mkt pref β t
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hα_ne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
  have h1α : 0 < 1 - pref.alpha := pref.one_sub_alpha_pos
  have hα1 : pref.alpha - 1 ≠ 0 := sub_ne_zero.mpr pref.alpha_lt_one.ne
  have hτT_real : (τ : ℝ) ≤ (mkt.T : ℝ) := NNReal.coe_le_coe.mpr hτT
  have htτ_real : (t : ℝ) ≤ (τ : ℝ) := NNReal.coe_le_coe.mpr htτ
  have hsub_t : Icc (τ : ℝ) (mkt.T : ℝ) ⊆ Icc (t : ℝ) (mkt.T : ℝ) := Icc_subset_Icc_left htτ_real
  have h_dpp : ∀ (π₀ c₀ : Fin N → ℝ≥0 → ℝ) (hadm₀ : IsAdmissibleStrategy N mkt.T π₀ c₀),
      crraAuxiliaryObj mkt pref t τ x π₀ c₀ ≤ (x ^ pref.alpha / pref.alpha) * θ (τ : ℝ) ∧
      ((∀ s ∈ Icc (τ : ℝ) (mkt.T : ℝ),
          (∑ i : Fin N, π₀ i s.toNNReal) =
            (mkt.mu - mkt.nu) / ((1 - pref.alpha) * mkt.sigma ^ 2) ∧
          ∀ i : Fin N, c₀ i s.toNNReal = preCommittedC mkt pref β t i s.toNNReal) →
        crraAuxiliaryObj mkt pref t τ x π₀ c₀ = (x ^ pref.alpha / pref.alpha) * θ (τ : ℝ)) := by
    intro π₀ c₀ hadm₀
    let M : ℝ → ℝ := fun s ↦ crraWealthMomentFactor mkt pref π₀ c₀ (τ : ℝ) s
    let Φ : ℝ → ℝ := fun s ↦ (x ^ pref.alpha / pref.alpha) * θ s * M s
    let R : ℝ → ℝ := fun s ↦
      (x ^ pref.alpha / (pref.alpha * (N : ℝ))) *
        (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) *
          (c₀ i s.toNNReal) ^ pref.alpha) * M s
    obtain ⟨hM_cont, hM_ac, hM_deriv⟩ :=
      crraWealthMomentFactor_ac_and_deriv mkt pref hadm₀ hτT
    let θ' : ℝ → ℝ := fun s ↦ -(β * θ s +
      (1 - pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
        (∑ i : Fin N, Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1))) *
        (θ s) ^ (pref.alpha / (pref.alpha - 1)))
    have hθ_ac : AbsolutelyContinuousOnInterval θ (τ : ℝ) (mkt.T : ℝ) := by
      have hθ'_cont : ContinuousOn θ' (Icc (τ : ℝ) (mkt.T : ℝ)) := by
        have hθ_sub : ContinuousOn θ (Icc (τ : ℝ) (mkt.T : ℝ)) := hθ_sol.1.mono hsub_t
        have hsum_cont : ContinuousOn
            (fun s : ℝ ↦ ∑ i : Fin N,
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)))
            (Icc (τ : ℝ) (mkt.T : ℝ)) :=
          (continuous_sum_exp_rho pref t).continuousOn
        have hpow_cont : ContinuousOn (fun s : ℝ ↦ (θ s) ^ (pref.alpha / (pref.alpha - 1)))
            (Icc (τ : ℝ) (mkt.T : ℝ)) :=
          hθ_sub.rpow_const fun s hs ↦ Or.inl (hθ_sol.2.2.1 s (hsub_t hs)).ne'
        exact ((continuousOn_const.mul hθ_sub).add
          (((continuousOn_const.mul continuousOn_const).mul hsum_cont).mul hpow_cont)).neg
      obtain ⟨Cθ, hCθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ'_cont
      let Cθ_nn : ℝ≥0 := ⟨max Cθ 0, le_max_right Cθ 0⟩
      have hlip : LipschitzOnWith Cθ_nn θ (Icc (τ : ℝ) (mkt.T : ℝ)) :=
        Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc _ _)
          (fun s hs ↦ (hθ_sol.2.2.2 s (hsub_t hs)).hasDerivWithinAt)
          (fun s hs ↦ by
            change ‖θ' s‖ ≤ (Cθ_nn : ℝ)
            exact (hCθ s hs).trans (le_max_left Cθ 0))
      exact (by rwa [uIcc_of_le hτT_real] :
        LipschitzOnWith Cθ_nn θ (uIcc (τ : ℝ) (mkt.T : ℝ))).absolutelyContinuousOnInterval
    have hΦ_ac : AbsolutelyContinuousOnInterval Φ (τ : ℝ) (mkt.T : ℝ) :=
      ((LipschitzWith.const
        (x ^ pref.alpha / pref.alpha)).lipschitzOnWith.absolutelyContinuousOnInterval.mul
        hθ_ac).mul hM_ac
    let DΦ : ℝ → ℝ := fun s ↦
      (x ^ pref.alpha / pref.alpha) * M s *
        (θ' s + pref.alpha * θ s * crraEffectiveDrift mkt pref π₀ c₀ s)
    have hΦ_deriv : ∀ᵐ s ∂volume.restrict (Icc (τ : ℝ) (mkt.T : ℝ)), HasDerivAt Φ (DΦ s) s := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hM_deriv] with s hdM hs
      have hdθ := hθ_sol.2.2.2 s (hsub_t hs)
      have hprod := (((hasDerivAt_const s (x ^ pref.alpha / pref.alpha)).mul hdθ).mul (hdM hs))
      refine hprod.congr_deriv ?_
      dsimp only [Φ, DΦ, θ', θ, M]
      simp only [Pi.mul_apply]; ring
    have hpt_le : ∀ s ∈ Icc (τ : ℝ) (mkt.T : ℝ), DΦ s + R s ≤ 0 ∧
        (((∑ i : Fin N, π₀ i s.toNNReal) =
            (mkt.mu - mkt.nu) / ((1 - pref.alpha) * mkt.sigma ^ 2) ∧
          ∀ i : Fin N, c₀ i s.toNNReal = preCommittedC mkt pref β t i s.toNNReal) →
          DΦ s + R s = 0) := by
      intro s hs
      have hs0T : s ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨τ.coe_nonneg.trans hs.1, hs.2⟩
      have hsT : s.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hcoe : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s (τ.coe_nonneg.trans hs.1)
      have hθs : 0 < θ s := hθ_sol.2.2.1 s (hsub_t hs)
      have hMs : 0 < M s := Real.exp_pos _
      let Sπ : ℝ := ∑ i : Fin N, π₀ i s.toNNReal
      let Sc : ℝ := ∑ i : Fin N, c₀ i s.toNNReal
      have hdrift_eq : crraEffectiveDrift mkt pref π₀ c₀ s =
          (mkt.nu + (mkt.mu - mkt.nu) * Sπ -
            ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2) - Sc := by
        dsimp only [crraEffectiveDrift, Sπ, Sc]
        simp only [hs0T, ↓reduceIte, portfolioDrift_def, portfolioVolatility_def]; ring
      have hquad_diff :
          (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2)) -
            (mkt.nu + (mkt.mu - mkt.nu) * Sπ - ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2) =
          ((1 - pref.alpha) * mkt.sigma ^ 2 / 2) *
            (Sπ - (mkt.mu - mkt.nu) / ((1 - pref.alpha) * mkt.sigma ^ 2)) ^ 2 := by
        have hσ : mkt.sigma ≠ 0 := mkt.sigma_pos.ne'
        have h1αne : 1 - pref.alpha ≠ 0 := h1α.ne'
        field_simp; ring
      have hquad_le :
          mkt.nu + (mkt.mu - mkt.nu) * Sπ - ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2 ≤
            mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2) := by
        have hsq : 0 ≤ ((1 - pref.alpha) * mkt.sigma ^ 2 / 2) *
            (Sπ - (mkt.mu - mkt.nu) / ((1 - pref.alpha) * mkt.sigma ^ 2)) ^ 2 :=
          mul_nonneg (div_nonneg (mul_nonneg h1α.le (sq_nonneg _)) zero_le_two) (sq_nonneg _)
        linarith
      have hcons_term : ∀ i : Fin N,
          (Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) / ((N : ℝ) * pref.alpha)) *
              (c₀ i s.toNNReal) ^ pref.alpha -
            θ s * c₀ i s.toNNReal ≤
          ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
            Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
            (θ s) ^ (pref.alpha / (pref.alpha - 1)) ∧
          (c₀ i s.toNNReal = preCommittedC mkt pref β t i s.toNNReal →
            (Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) / ((N : ℝ) * pref.alpha)) *
                (c₀ i s.toNNReal) ^ pref.alpha -
              θ s * c₀ i s.toNNReal =
            ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
              (θ s) ^ (pref.alpha / (pref.alpha - 1))) := by
        intro i
        let a_i : ℝ := Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ)))
        let cS : ℝ := preCommittedC mkt pref β t i s.toNNReal
        let w_i : ℝ := c₀ i s.toNNReal
        have ha_pos : 0 < a_i := Real.exp_pos _
        have hcS_pos : 0 < cS := by
          dsimp only [cS, preCommittedC, a_i]; rw [hcoe]
          exact Real.rpow_pos_of_pos (div_pos (mul_pos hNpos hθs) ha_pos) (1 / (pref.alpha - 1))
        have hw_nonneg : 0 ≤ w_i := (hadm₀.2 i).2.1 s.toNNReal hsT
        have hcS_pow : cS ^ (pref.alpha - 1) = ((N : ℝ) * θ s) / a_i := by
          dsimp only [cS, preCommittedC, θ, a_i]
          rw [hcoe, ← Real.rpow_mul (div_nonneg (mul_nonneg hNpos.le hθs.le) ha_pos.le),
            one_div_mul_cancel hα1, Real.rpow_one]
        have hcS_rpow_α : a_i * cS ^ pref.alpha =
            (N : ℝ) ^ (pref.alpha / (pref.alpha - 1)) *
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
              (θ s) ^ (pref.alpha / (pref.alpha - 1)) := by
          have h1 : cS ^ pref.alpha =
              (((N : ℝ) * θ s) / a_i) ^ (pref.alpha / (pref.alpha - 1)) := by
            dsimp only [cS, preCommittedC, θ, a_i]
            rw [hcoe, ← Real.rpow_mul (div_nonneg (mul_nonneg hNpos.le hθs.le) ha_pos.le),
              one_div_mul_eq_div]
          rw [h1, Real.div_rpow (mul_nonneg hNpos.le hθs.le) ha_pos.le,
            Real.mul_rpow hNpos.le hθs.le]
          have ha_pow : a_i / a_i ^ (pref.alpha / (pref.alpha - 1)) =
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) := by
            dsimp only [a_i]; rw [← Real.exp_mul, ← Real.exp_sub]; congr 1; field_simp; ring
          calc a_i * ((N : ℝ) ^ (pref.alpha / (pref.alpha - 1)) *
                (θ s) ^ (pref.alpha / (pref.alpha - 1)) / a_i ^ (pref.alpha / (pref.alpha - 1)))
              = (N : ℝ) ^ (pref.alpha / (pref.alpha - 1)) *
                  (a_i / a_i ^ (pref.alpha / (pref.alpha - 1))) *
                  (θ s) ^ (pref.alpha / (pref.alpha - 1)) := by ring
            _ = _ := by rw [ha_pow]
        have hN_pow : (N : ℝ) ^ (pref.alpha / (pref.alpha - 1)) / (N : ℝ) =
            (N : ℝ) ^ (1 / (pref.alpha - 1)) := by
          have hN1 : (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          calc (N : ℝ) ^ (pref.alpha / (pref.alpha - 1)) / (N : ℝ)
              = (N : ℝ) ^ (pref.alpha / (pref.alpha - 1)) / (N : ℝ) ^ (1 : ℝ) := by rw [← hN1]
            _ = (N : ℝ) ^ (pref.alpha / (pref.alpha - 1) - 1) := (Real.rpow_sub hNpos _ _).symm
            _ = (N : ℝ) ^ (1 / (pref.alpha - 1)) := by congr 1; field_simp; ring
        have h_rhs_eq :
            ((1 - pref.alpha) / ((N : ℝ) * pref.alpha)) * (a_i * cS ^ pref.alpha) =
              ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
                Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
                (θ s) ^ (pref.alpha / (pref.alpha - 1)) := by
          rw [hcS_rpow_α, ← hN_pow]; field_simp
        have h_lhs_at_cS :
            (a_i / ((N : ℝ) * pref.alpha)) * cS ^ pref.alpha - θ s * cS =
              ((1 - pref.alpha) / ((N : ℝ) * pref.alpha)) * (a_i * cS ^ pref.alpha) := by
          have hcS_split : cS ^ pref.alpha = cS ^ (pref.alpha - 1) * cS := by
            rw [← Real.rpow_add_one hcS_pos.ne', sub_add_cancel]
          rw [hcS_split, hcS_pow]; field_simp
        refine ⟨?_, fun hwi ↦ by rw [hwi, h_lhs_at_cS, h_rhs_eq]⟩
        have h_tangent : w_i ^ pref.alpha ≤
            cS ^ pref.alpha + pref.alpha * cS ^ (pref.alpha - 1) * (w_i - cS) := by
          by_cases hw0 : w_i = 0
          · rw [hw0, Real.zero_rpow pref.alpha_pos.ne', zero_sub, mul_neg]
            have hcS_split : cS ^ pref.alpha = cS ^ (pref.alpha - 1) * cS := by
              rw [← Real.rpow_add_one hcS_pos.ne', sub_add_cancel]
            rw [hcS_split]
            nlinarith [pref.one_sub_alpha_pos,
              mul_pos (Real.rpow_pos_of_pos hcS_pos (pref.alpha - 1)) hcS_pos]
          · have hw_pos : 0 < w_i := lt_of_le_of_ne hw_nonneg (Ne.symm hw0)
            have h_geom := Real.geom_mean_le_arith_mean2_weighted
              pref.alpha_pos.le pref.one_sub_alpha_pos.le
              (div_nonneg hw_pos.le hcS_pos.le) zero_le_one (add_sub_cancel pref.alpha 1)
            rw [Real.one_rpow, mul_one, Real.div_rpow hw_pos.le hcS_pos.le] at h_geom
            have h_mul := mul_le_mul_of_nonneg_left h_geom
              (Real.rpow_pos_of_pos hcS_pos pref.alpha).le
            have hcS_mul_div : cS ^ pref.alpha * (w_i ^ pref.alpha / cS ^ pref.alpha) =
                w_i ^ pref.alpha :=
              mul_div_cancel₀ _ (Real.rpow_pos_of_pos hcS_pos pref.alpha).ne'
            have hcS_mul_lin : cS ^ pref.alpha * (pref.alpha * (w_i / cS) + (1 - pref.alpha)) =
                cS ^ pref.alpha + pref.alpha * cS ^ (pref.alpha - 1) * (w_i - cS) := by
              have hcS_split : cS ^ pref.alpha = cS ^ (pref.alpha - 1) * cS := by
                rw [← Real.rpow_add_one hcS_pos.ne', sub_add_cancel]
              rw [hcS_split]; field_simp; ring
            linarith
        have h_scaled := mul_le_mul_of_nonneg_left h_tangent
          (div_nonneg ha_pos.le (mul_nonneg hNpos.le pref.alpha_pos.le))
        have h_simp_rhs :
            (a_i / ((N : ℝ) * pref.alpha)) *
                (cS ^ pref.alpha + pref.alpha * cS ^ (pref.alpha - 1) * (w_i - cS)) -
              θ s * w_i =
            ((1 - pref.alpha) / ((N : ℝ) * pref.alpha)) * (a_i * cS ^ pref.alpha) := by
          have hcS_split : cS ^ pref.alpha = cS ^ (pref.alpha - 1) * cS := by
            rw [← Real.rpow_add_one hcS_pos.ne', sub_add_cancel]
          rw [hcS_split, hcS_pow]; field_simp; ring
        linarith [h_rhs_eq]
      have h_decomp : DΦ s + R s =
          (x ^ pref.alpha * M s) *
            (θ s * ((mkt.nu + (mkt.mu - mkt.nu) * Sπ -
                ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2) -
              (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2))) +
            ∑ i : Fin N,
              ((Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) / ((N : ℝ) * pref.alpha)) *
                (c₀ i s.toNNReal) ^ pref.alpha - θ s * c₀ i s.toNNReal -
              ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
                Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
                (θ s) ^ (pref.alpha / (pref.alpha - 1)))) := by
        dsimp only [DΦ, R, θ', β, crraBernoulliHjbDrift, Sc]; rw [hdrift_eq]
        have h_non_sum :
            (x ^ pref.alpha / pref.alpha) * M s *
              (-(pref.alpha *
                (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2))) * θ s +
                pref.alpha * θ s * (mkt.nu + (mkt.mu - mkt.nu) * Sπ -
                  ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2)) =
            (x ^ pref.alpha * M s) *
              (θ s * ((mkt.nu + (mkt.mu - mkt.nu) * Sπ -
                  ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2) -
                (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2)))) := by
          field_simp; ring
        have h_sum_part :
            (x ^ pref.alpha / pref.alpha) * M s *
              (-(((1 - pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
                ∑ i : Fin N,
                  Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1))) *
                (θ s) ^ (pref.alpha / (pref.alpha - 1))) -
                pref.alpha * θ s * ∑ i : Fin N, c₀ i s.toNNReal) +
            (x ^ pref.alpha / (pref.alpha * (N : ℝ)) *
              ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) *
                (c₀ i s.toNNReal) ^ pref.alpha) * M s =
            (x ^ pref.alpha * M s) *
              ∑ i : Fin N,
                ((Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) / ((N : ℝ) * pref.alpha)) *
                  (c₀ i s.toNNReal) ^ pref.alpha - θ s * c₀ i s.toNNReal -
                ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
                  Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
                  (θ s) ^ (pref.alpha / (pref.alpha - 1))) := by
          simp only [mul_sub, sub_mul, neg_mul, mul_neg, Finset.mul_sum, Finset.sum_mul]
          rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp; ring
        linear_combination h_non_sum + h_sum_part
      refine ⟨?_, ?_⟩
      · rw [h_decomp]
        refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.rpow_nonneg hx.le _) hMs.le) ?_
        have h1 : θ s * ((mkt.nu + (mkt.mu - mkt.nu) * Sπ -
              ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2) -
            (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2))) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hθs.le (sub_nonpos.mpr hquad_le)
        have h2 : ∑ i : Fin N,
            ((Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) / ((N : ℝ) * pref.alpha)) *
              (c₀ i s.toNNReal) ^ pref.alpha - θ s * c₀ i s.toNNReal -
            ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
              (θ s) ^ (pref.alpha / (pref.alpha - 1))) ≤ 0 :=
          Finset.sum_nonpos fun i _ ↦ sub_nonpos.mpr (hcons_term i).1
        linarith
      · rintro ⟨hSπ, hc₀⟩
        rw [h_decomp]
        have hquad0 :
            (mkt.nu + (mkt.mu - mkt.nu) * Sπ - ((1 - pref.alpha) / 2) * (mkt.sigma * Sπ) ^ 2) -
              (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * (1 - pref.alpha) * mkt.sigma ^ 2)) = 0 := by
          dsimp only [Sπ]; rw [hSπ]
          have hσ : mkt.sigma ≠ 0 := mkt.sigma_pos.ne'
          have h1αne : 1 - pref.alpha ≠ 0 := h1α.ne'
          field_simp; ring
        rw [hquad0, mul_zero, zero_add]
        have hsum0 : ∑ i : Fin N,
            ((Real.exp (-pref.alpha * pref.rho i * (s - (t : ℝ))) / ((N : ℝ) * pref.alpha)) *
              (c₀ i s.toNNReal) ^ pref.alpha - θ s * c₀ i s.toNNReal -
            ((1 - pref.alpha) / pref.alpha) * (N : ℝ) ^ (1 / (pref.alpha - 1)) *
              Real.exp (pref.alpha * pref.rho i * (s - (t : ℝ)) / (pref.alpha - 1)) *
              (θ s) ^ (pref.alpha / (pref.alpha - 1))) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ sub_eq_zero.mpr ((hcons_term i).2 (hc₀ i))
        rw [hsum0, mul_zero]
    have hΦ_ftc : ∫ s in (τ : ℝ)..(mkt.T : ℝ), DΦ s = Φ (mkt.T : ℝ) - Φ (τ : ℝ) := by
      rw [← hΦ_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hτT_real,
        intervalIntegral.integral_of_le hτT_real]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hΦ_deriv] with s hds hs
      exact (hds (Ioc_subset_Icc_self hs)).deriv.symm
    have hΦ_tau : Φ (τ : ℝ) = (x ^ pref.alpha / pref.alpha) * θ (τ : ℝ) := by
      dsimp only [Φ, M, crraWealthMomentFactor]
      simp only [intervalIntegral.integral_same, mul_zero, Real.exp_zero, mul_one]
    have hΦ_T : Φ (mkt.T : ℝ) =
        (x ^ pref.alpha / (pref.alpha * (N : ℝ))) *
          ((∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * ((mkt.T : ℝ) - (t : ℝ)))) *
            M (mkt.T : ℝ)) := by
      dsimp only [Φ, θ]; rw [hθ_sol.2.1]; ring
    have hR_int : IntervalIntegrable R volume (τ : ℝ) (mkt.T : ℝ) := by
      obtain ⟨B₀, hB₀0, hB₀⟩ := hadm₀.exists_uniform_bound
      obtain ⟨MM, hMM⟩ := isCompact_Icc.exists_bound_of_continuousOn hM_cont.continuousOn
      have hR_meas : Measurable R :=
        ((measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_id.sub measurable_const))).mul
            (((hadm₀.2 i).1.comp continuous_real_toNNReal.measurable).pow_const pref.alpha))).mul
          hM_cont.measurable)
      let CR : ℝ := (x ^ pref.alpha / (pref.alpha * (N : ℝ))) *
        (∑ i : Fin N, Real.exp (|pref.alpha * pref.rho i| * ((mkt.T : ℝ) + (t : ℝ))) *
          B₀ ^ pref.alpha) * max MM 0
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := CR))
        hR_meas.aestronglyMeasurable ((ae_restrict_mem measurableSet_uIoc).mono fun s hs ↦ ?_)
      rw [uIoc_of_le hτT_real] at hs
      have hsI : s ∈ Icc (τ : ℝ) (mkt.T : ℝ) := Ioc_subset_Icc_self hs
      have hsT : s.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hs.2
      dsimp only [R, CR, M, crraWealthMomentFactor]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg
          (div_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg pref.alpha_pos.le hNpos.le)),
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ((hadm₀.2 i).2.1 s.toNNReal hsT) _)),
        abs_of_nonneg (Real.exp_pos _).le]
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (div_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg pref.alpha_pos.le hNpos.le)))
        (((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hMM s hsI))).trans
          (le_max_left MM 0))
        (Real.exp_pos _).le
        (mul_nonneg (div_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg pref.alpha_pos.le hNpos.le))
          (Finset.sum_nonneg fun i _ ↦
            mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hB₀0 _)))
      refine mul_le_mul ?_
        (Real.rpow_le_rpow ((hadm₀.2 i).2.1 s.toNNReal hsT) (hB₀ i s.toNNReal hsT).2.2.2
          pref.alpha_pos.le)
        (Real.rpow_nonneg (hB₀ i s.toNNReal hsT).2.2.1 _) (Real.exp_pos _).le
      refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
      rw [abs_mul, abs_mul, abs_neg, ← abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (pref.alpha * pref.rho i))
      calc |s - (t : ℝ)| ≤ |s| + |(t : ℝ)| := abs_sub _ _
        _ = s + (t : ℝ) := by
            rw [abs_of_nonneg (τ.coe_nonneg.trans hs.1.le), abs_of_nonneg t.coe_nonneg]
        _ ≤ (mkt.T : ℝ) + (t : ℝ) := by linarith [hs.2]
    have hDΦ_int : IntervalIntegrable DΦ volume (τ : ℝ) (mkt.T : ℝ) := by
      have hsub_deriv := hΦ_ac.intervalIntegrable_deriv
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hτT_real] at hsub_deriv ⊢
      exact hsub_deriv.congr_fun_ae (hΦ_deriv.mono fun _ hds ↦ hds.deriv)
    have hobj_eq : crraAuxiliaryObj mkt pref t τ x π₀ c₀ -
        (x ^ pref.alpha / pref.alpha) * θ (τ : ℝ) = ∫ s in (τ : ℝ)..(mkt.T : ℝ), (DΦ s + R s) := by
      rw [intervalIntegral.integral_add hDΦ_int hR_int, hΦ_ftc, hΦ_T, hΦ_tau]
      unfold crraAuxiliaryObj; dsimp only [R, M]
      have hint_eq : (∫ r in (τ : ℝ)..(mkt.T : ℝ),
            (x ^ pref.alpha / (pref.alpha * (N : ℝ)) *
              ∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
                (c₀ i r.toNNReal) ^ pref.alpha) * crraWealthMomentFactor mkt pref π₀ c₀ (τ : ℝ) r) =
          (x ^ pref.alpha / (pref.alpha * (N : ℝ))) * ∫ r in (τ : ℝ)..(mkt.T : ℝ),
            (∑ i : Fin N, Real.exp (-pref.alpha * pref.rho i * (r - (t : ℝ))) *
              (c₀ i r.toNNReal) ^ pref.alpha) *
              crraWealthMomentFactor mkt pref π₀ c₀ (τ : ℝ) r := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr_ae (.of_forall fun r _ ↦ by ring)
      rw [hint_eq]; ring
    refine ⟨?_, fun hstar ↦ ?_⟩
    · rw [intervalIntegral.integral_of_le hτT_real] at hobj_eq
      have := setIntegral_nonpos (μ := volume) measurableSet_Ioc
        fun s hs ↦ (hpt_le s (Ioc_subset_Icc_self hs)).1
      linarith
    · rw [intervalIntegral.integral_of_le hτT_real] at hobj_eq
      have := setIntegral_eq_zero_of_forall_eq_zero (μ := volume) fun s hs ↦
        (hpt_le s (Ioc_subset_Icc_self hs)).2 (hstar s (Ioc_subset_Icc_self hs))
      linarith
  have hadm_star := preCommitted_isAdmissible hN mkt pref β t
  have hstar_eq : crraAuxiliaryObj mkt pref t τ x (preCommittedPi mkt pref)
      (preCommittedC mkt pref β t) = (x ^ pref.alpha / pref.alpha) * θ (τ : ℝ) :=
    (h_dpp _ _ hadm_star).2 fun s _ ↦ ⟨sum_preCommittedPi hN mkt pref s.toNNReal, fun _ ↦ rfl⟩
  exact ⟨(h_dpp π c hadm).1.trans_eq hstar_eq.symm, hstar_eq⟩

/-! ### 4. Time-Inconsistency Theorem (`Section 3`, lines 621–631) -/

/-- Exact ratio identity relating two agents' pre-committed consumption rates (`Section 3`,
line 626):
`c_{i₀}^{t,*}(s) = c_{j₀}^{t,*}(s) * exp (α (ρ_{j₀} - ρ_{i₀}) (s - t) / (1 - α))`. -/
theorem preCommitted_consumption_ratio {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) (t s : ℝ≥0) (hsT : s ≤ mkt.T) (i₀ j₀ : Fin N) :
    preCommittedC mkt pref β t i₀ s = preCommittedC mkt pref β t j₀ s *
      Real.exp (pref.alpha * (pref.rho j₀ - pref.rho i₀) * ((s : ℝ) - (t : ℝ)) /
        (1 - pref.alpha)) := by
  have hα1 : pref.alpha - 1 ≠ 0 := sub_ne_zero.mpr pref.alpha_lt_one.ne
  have hθs := crraBernoulliSol_pos hN mkt pref β t (NNReal.coe_le_coe.mpr hsT)
  have hnum : 0 ≤ (N : ℝ) * crraBernoulliSol mkt pref β t (s : ℝ) :=
    mul_nonneg (Nat.cast_nonneg N) hθs.le
  unfold preCommittedC
  rw [Real.div_rpow hnum (Real.exp_pos _).le, Real.div_rpow hnum (Real.exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  set A : ℝ := ((N : ℝ) * crraBernoulliSol mkt pref β t (s : ℝ)) ^ (1 / (pref.alpha - 1))
  rw [div_eq_mul_inv A (Real.exp _), div_eq_mul_inv A (Real.exp _), ← Real.exp_neg, ← Real.exp_neg,
    mul_assoc A, ← Real.exp_add]
  congr 2
  rw [show 1 - pref.alpha = -(pref.alpha - 1) by ring]; field_simp; ring

/-- **Time-Inconsistency Theorem (`Section 3`, lines 621–631)**:
Whenever two coalition members have distinct subjective discount rates (`ρ_{i₀} ≠ ρ_{j₀}`),
for any two commitment dates `t₁ < t₂ < T` and any evaluation date `s ∈ [t₂, T]`, the
pre-committed consumption vector `c^{t₁,*}(s)` cannot equal `c^{t₂,*}(s)` across all agents. -/
theorem preCommitted_time_inconsistent {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (β : ℝ) {i₀ j₀ : Fin N} (hρ : pref.rho i₀ ≠ pref.rho j₀)
    {t₁ t₂ s : ℝ≥0} (ht₁₂ : t₁ < t₂) (_ht₂s : t₂ ≤ s) (hsT : s ≤ mkt.T) :
    ¬ (∀ i : Fin N, preCommittedC mkt pref β t₁ i s = preCommittedC mkt pref β t₂ i s) := by
  intro heq
  have hi₀ := heq i₀; have hj₀ := heq j₀
  rw [preCommitted_consumption_ratio hN mkt pref β t₁ s hsT i₀ j₀,
    preCommitted_consumption_ratio hN mkt pref β t₂ s hsT i₀ j₀, hj₀] at hi₀
  have hcj₀_pos : 0 < preCommittedC mkt pref β t₂ j₀ s :=
    Real.rpow_pos_of_pos (div_pos (mul_pos (Nat.cast_pos.mpr hN)
      (crraBernoulliSol_pos hN mkt pref β t₂ (NNReal.coe_le_coe.mpr hsT))) (Real.exp_pos _)) _
  have harg_eq := Real.exp_injective (mul_left_cancel₀ hcj₀_pos.ne' hi₀)
  have h1α : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
  have hdiff_zero : pref.alpha * (pref.rho j₀ - pref.rho i₀) * ((t₂ : ℝ) - (t₁ : ℝ)) = 0 := by
    have hmul := congrArg (fun z ↦ z * (1 - pref.alpha)) harg_eq
    rw [div_mul_cancel₀ _ h1α, div_mul_cancel₀ _ h1α] at hmul; linarith
  rcases mul_eq_zero.mp hdiff_zero with h1 | ht_eq
  · rcases mul_eq_zero.mp h1 with hα0 | hρ_eq
    · exact pref.alpha_pos.ne' hα0
    · exact hρ (sub_eq_zero.mp hρ_eq).symm
  · exact (NNReal.coe_lt_coe.mpr ht₁₂).ne' (sub_eq_zero.mp ht_eq)

end Papers.arxiv_2402_04895
