module

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Probability.StochasticCalculus.StochasticExpSDE

/-!
# Dynamic Coalition Portfolio Selection Model, Recursive Utility Primitives, and Wealth Process

This module formalizes the foundational objects of Section 2 (`\label{sec:model}`) of Hanxiao Wang
and Chao Zhou, *Dynamic Coalition Portfolio Selection with Recursive Utility*
(`arXiv:2402.04895v1`):

1. **Market, preference, and control spaces**: continuous-time Black–Scholes financial market
   parameters (`MarketParams`: horizon $T > 0$, risk-free rate $\nu$, risky drift $\mu > \nu$,
   volatility $\sigma > 0$), coalition preference parameters (`CoalitionParams`: risk aversion
   $\gamma \in (0, 1)$, EIS parameter $\alpha \in (0, 1)$, and heterogeneous subjective discount
   rates $\rho : \mathrm{Fin}\,N \to \mathbb{R}$), and bounded measurable nonnegative closed-loop
   investment-consumption strategies `IsAdmissibleStrategy`.
2. **Epstein–Zin recursive utility primitives and Pareto optimality**: the Epstein–Zin aggregator
   `epsteinZinAggregator` ($g_i(q, y)$), power terminal utility `terminalUtility` ($h_i(x)$),
   Pareto efficiency predicate `IsParetoOptimal` (`Definition 2.2`), and weighted/equal-weight
   coalition scalarizations `coalitionScalarObj` (`\label{leader}`) and `equalWeightObj`
   (`\label{leader-1}`), linked directly to `Multiobjective.IsEfficient` and
   `Multiobjective.isEfficient_of_isMinOn_weightedObj`.
3. **Geometric Brownian motion coalition wealth process**: explicit representation `wealthProcess`
   via the Doléans–Dade stochastic exponential `hW.stochasticExp`, strict positivity
   `wealthProcess_pos`, initial value `wealthProcess_initial`, and fractional power identity
   `wealthProcess_rpow_eq_ae`.

## Main declarations

* `Papers.«arxiv-2402.04895».MarketParams`, `Papers.«arxiv-2402.04895».CoalitionParams`,
  `Papers.«arxiv-2402.04895».IsAdmissibleControl`,
  `Papers.«arxiv-2402.04895».IsAdmissibleStrategy`.
* `Papers.«arxiv-2402.04895».epsteinZinAggregator`, `Papers.«arxiv-2402.04895».terminalUtility`,
  `Papers.«arxiv-2402.04895».IsParetoOptimal`, `Papers.«arxiv-2402.04895».coalitionScalarObj`,
  `Papers.«arxiv-2402.04895».equalWeightObj`,
  `Papers.«arxiv-2402.04895».isParetoOptimal_of_isMaxOn_coalitionScalarObj`,
  `Papers.«arxiv-2402.04895».isParetoOptimal_of_isMaxOn_equalWeightObj`.
* `Papers.«arxiv-2402.04895».portfolioDrift`, `Papers.«arxiv-2402.04895».portfolioVolatility`,
  `Papers.«arxiv-2402.04895».shiftedDriftRate`,
  `Papers.«arxiv-2402.04895».shiftedVolatilityProcess`,
  `Papers.«arxiv-2402.04895».wealthProcess`, `Papers.«arxiv-2402.04895».wealthProcess_pos`,
  `Papers.«arxiv-2402.04895».wealthProcess_initial`,
  `Papers.«arxiv-2402.04895».wealthProcess_rpow_eq_ae`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 2,
  `\label{sec:model}`):
  * `\label{state}`: `portfolioDrift`, `portfolioVolatility`, `wealthProcess`.
  * `\label{utility}`, `\label{M-BSDE}`, `\label{ASAU}`: `epsteinZinAggregator`,
    `terminalUtility`, `epsteinZinAggregator_crra`.
  * `Definition 2.2`, `\label{leader}`, `\label{leader-1}`: `IsParetoOptimal`,
    `coalitionScalarObj`, `equalWeightObj`, `isParetoOptimal_of_isMaxOn_coalitionScalarObj`,
    `isParetoOptimal_of_isMaxOn_equalWeightObj`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-! ### 1. Market, Coalition Preference, and Admissible Strategy Spaces -/

/-- Financial market parameters `(T, ν, μ, σ)` on a finite horizon `[0, T]` with risk-free rate
`ν`, risky asset appreciation rate `μ > ν`, and volatility `σ > 0`. -/
@[ext]
structure MarketParams where
  /-- Terminal time horizon `T > 0`. -/
  T : ℝ≥0
  /-- Positivity of the time horizon. -/
  horizon_pos : (0 : ℝ≥0) < T
  /-- Risk-free interest rate `ν`. -/
  nu : ℝ
  /-- Risky asset appreciation rate `μ`. -/
  mu : ℝ
  /-- Excess return condition `μ > ν`. -/
  nu_lt_mu : nu < mu
  /-- Stock volatility `σ`. -/
  sigma : ℝ
  /-- Positivity of volatility `σ > 0`. -/
  sigma_pos : 0 < sigma

namespace MarketParams

/-- Coercion of the horizon `T : ℝ≥0` to `ℝ`, strictly positive. -/
theorem T_real_pos (mkt : MarketParams) : (0 : ℝ) < (mkt.T : ℝ) :=
  NNReal.coe_pos.mpr mkt.horizon_pos

/-- Excess return `μ - ν` is strictly positive. -/
theorem excessReturn_pos (mkt : MarketParams) : 0 < mkt.mu - mkt.nu :=
  sub_pos.mpr mkt.nu_lt_mu

/-- Sharpe ratio `(μ - ν) / σ` is strictly positive. -/
def sharpeRatio (mkt : MarketParams) : ℝ := (mkt.mu - mkt.nu) / mkt.sigma

/-- Positivity of the market Sharpe ratio. -/
theorem sharpeRatio_pos (mkt : MarketParams) : 0 < mkt.sharpeRatio :=
  div_pos mkt.excessReturn_pos mkt.sigma_pos

end MarketParams

/-- Heterogeneous coalition preference parameters `(γ, α, ρ)` for `N` agents: common risk
aversion `γ ∈ (0, 1)`, common EIS parameter `α ∈ (0, 1)` (with EIS `(1 - α)⁻¹ > 0`), and
agent-specific subjective discount rates `ρ : Fin N → ℝ`. -/
@[ext]
structure CoalitionParams (N : ℕ) where
  /-- Common relative risk aversion coefficient `γ ∈ (0, 1)`. -/
  gamma : ℝ
  /-- Lower bound `0 < γ`. -/
  gamma_pos : 0 < gamma
  /-- Upper bound `γ < 1`. -/
  gamma_lt_one : gamma < 1
  /-- Common intertemporal substitution parameter `α ∈ (0, 1)`. -/
  alpha : ℝ
  /-- Lower bound `0 < α`. -/
  alpha_pos : 0 < alpha
  /-- Upper bound `α < 1`. -/
  alpha_lt_one : alpha < 1
  /-- Agent-specific subjective discount rates `ρ_i`. -/
  rho : Fin N → ℝ

namespace CoalitionParams

variable {N : ℕ} (pref : CoalitionParams N)

/-- `0 < 1 - γ`. -/
theorem one_sub_gamma_pos : 0 < 1 - pref.gamma := sub_pos.mpr pref.gamma_lt_one

/-- `0 < 1 - α`. -/
theorem one_sub_alpha_pos : 0 < 1 - pref.alpha := sub_pos.mpr pref.alpha_lt_one

/-- Elasticity of intertemporal substitution `(1 - α)⁻¹ > 0`. -/
def eis : ℝ := (1 - pref.alpha)⁻¹

/-- Positivity of EIS. -/
theorem eis_pos : 0 < pref.eis := inv_pos.mpr pref.one_sub_alpha_pos

/-- Recursive consumption exponent `(1 - γ - α) / ((1 - α) * (1 - γ))` appearing in the
equilibrium consumption strategy. -/
def consumptionExp : ℝ :=
  (1 - pref.gamma - pref.alpha) / ((1 - pref.alpha) * (1 - pref.gamma))

/-- Function-level unfolding of `CoalitionParams.consumptionExp`. -/
theorem consumptionExp_def :
    pref.consumptionExp =
      (1 - pref.gamma - pref.alpha) / ((1 - pref.alpha) * (1 - pref.gamma)) := rfl

/-- Decomposition `consumptionExp = 1 - α * γ / ((1 - α) * (1 - γ))`. -/
theorem consumptionExp_eq_one_sub :
    pref.consumptionExp =
      1 - (pref.alpha * pref.gamma) / ((1 - pref.alpha) * (1 - pref.gamma)) := by
  have h1 : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
  have h2 : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
  unfold consumptionExp
  field_simp
  ring

/-- Strict upper bound `consumptionExp < 1` for all `α, γ ∈ (0, 1)`. -/
theorem consumptionExp_lt_one : pref.consumptionExp < 1 := by
  rw [pref.consumptionExp_eq_one_sub]
  have hnum : 0 < pref.alpha * pref.gamma := mul_pos pref.alpha_pos pref.gamma_pos
  have hden : 0 < (1 - pref.alpha) * (1 - pref.gamma) :=
    mul_pos pref.one_sub_alpha_pos pref.one_sub_gamma_pos
  linarith [div_pos hnum hden]

end CoalitionParams

/-- A single control path `φ : ℝ≥0 → ℝ` lies in `L₊^∞(0, T)` if it is Borel measurable,
nonnegative everywhere on `[0, T]`, and uniformly bounded by some `B ≥ 0` on `[0, T]`. -/
def IsAdmissibleControl (T : ℝ≥0) (φ : ℝ≥0 → ℝ) : Prop :=
  Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ T, φ s ≤ B

/-- Unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (T : ℝ≥0) (φ : ℝ≥0 → ℝ) :
    IsAdmissibleControl T φ =
      (Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ T, φ s ≤ B) := rfl

/-- Evaluation characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff (T : ℝ≥0) (φ : ℝ≥0 → ℝ) :
    IsAdmissibleControl T φ ↔
      Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ T, φ s ≤ B := Iff.rfl

/-- Constant nonnegative strategies belong to `L₊^∞(0, T)`. -/
theorem isAdmissibleControl_const (T : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    IsAdmissibleControl T (fun _ ↦ c) :=
  ⟨measurable_const, fun _ _ ↦ hc, c, hc, fun _ _ ↦ le_rfl⟩

/-- An `N`-agent investment-consumption strategy `(π, c)` is admissible (`(L₊^∞(0, T))^N ×
(L₊^∞(0, T))^N`) when every component `π i` and `c i` belongs to `L₊^∞(0, T)`. -/
def IsAdmissibleStrategy (N : ℕ) (T : ℝ≥0) (π c : Fin N → ℝ≥0 → ℝ) : Prop :=
  (∀ i, IsAdmissibleControl T (π i)) ∧ (∀ i, IsAdmissibleControl T (c i))

/-- Evaluation characterization of `IsAdmissibleStrategy`. -/
@[simp, grind =]
theorem isAdmissibleStrategy_iff (N : ℕ) (T : ℝ≥0) (π c : Fin N → ℝ≥0 → ℝ) :
    IsAdmissibleStrategy N T π c ↔
      (∀ i, IsAdmissibleControl T (π i)) ∧ (∀ i, IsAdmissibleControl T (c i)) := Iff.rfl

/-- Uniform bound across all `N` agents for an admissible strategy `(π, c)` on `[0, T]`. -/
theorem IsAdmissibleStrategy.exists_uniform_bound {N : ℕ} {T : ℝ≥0} {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N T π c) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin N, ∀ s ≤ T, 0 ≤ π i s ∧ π i s ≤ B ∧ 0 ≤ c i s ∧ c i s ≤ B := by
  classical
  choose Bπ hBπ0 hBπ using fun i ↦ (hadm.1 i).2.2
  choose Bc hBc0 hBc using fun i ↦ (hadm.2 i).2.2
  refine ⟨∑ i : Fin N, (Bπ i + Bc i), Finset.sum_nonneg fun i _ ↦ add_nonneg (hBπ0 i) (hBc0 i),
    fun i s hs ↦ ?_⟩
  have hle_sum : Bπ i + Bc i ≤ ∑ j : Fin N, (Bπ j + Bc j) :=
    Finset.single_le_sum (fun j _ ↦ add_nonneg (hBπ0 j) (hBc0 j)) (Finset.mem_univ i)
  refine ⟨(hadm.1 i).2.1 s hs, (hBπ i s hs).trans (by linarith [hBc0 i]),
    (hadm.2 i).2.1 s hs, (hBc i s hs).trans (by linarith [hBπ0 i])⟩

/-! ### 2. Epstein–Zin Recursive Utility Primitives and Pareto Optimality -/

/-- Epstein–Zin recursive utility aggregator (`\label{M-BSDE}`):
`g_i(q, y) = α⁻¹ ((1 - γ) y)^{1 - α / (1 - γ)} [q^α - ρ_i ((1 - γ) y)^{α / (1 - γ)}]`. -/
def epsteinZinAggregator (γ α ρ q y : ℝ) : ℝ :=
  α⁻¹ * ((1 - γ) * y) ^ (1 - α / (1 - γ)) * (q ^ α - ρ * ((1 - γ) * y) ^ (α / (1 - γ)))

/-- Function-level unfolding of `epsteinZinAggregator`. -/
theorem epsteinZinAggregator_def (γ α ρ q y : ℝ) :
    epsteinZinAggregator γ α ρ q y =
      α⁻¹ * ((1 - γ) * y) ^ (1 - α / (1 - γ)) * (q ^ α - ρ * ((1 - γ) * y) ^ (α / (1 - γ))) :=
  rfl

/-- Additively separable CRRA specialization `\label{ASAU}` when `α = 1 - γ`:
`g_i(q, y) = α⁻¹ (q^α - ρ_i (1 - γ) y)`. -/
theorem epsteinZinAggregator_crra {γ α ρ q y : ℝ} (hα : α = 1 - γ) (hγ : γ < 1) :
    epsteinZinAggregator γ α ρ q y = α⁻¹ * (q ^ α - ρ * ((1 - γ) * y)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hdiv : α / (1 - γ) = 1 := by rw [hα, div_self h1γ.ne']
  rw [epsteinZinAggregator_def, hdiv, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]

/-- Power terminal utility `h_i(x) = x^{1 - γ} / (1 - γ)` (`\label{M-BSDE}`). -/
def terminalUtility (γ x : ℝ) : ℝ := x ^ (1 - γ) / (1 - γ)

/-- Unfolding of `terminalUtility`. -/
theorem terminalUtility_def (γ x : ℝ) : terminalUtility γ x = x ^ (1 - γ) / (1 - γ) := rfl

/-- Pareto optimal investment-consumption strategy (`Definition 2.2`): `(π*, c*)` is admissible
and no admissible `(π, c)` satisfies `J_i(π, c) ≥ J_i(π*, c*)` for all `i` with strict inequality
for at least one `i`. -/
def IsParetoOptimal (N : ℕ) (T : ℝ≥0) (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (πStar cStar : Fin N → ℝ≥0 → ℝ) : Prop :=
  IsAdmissibleStrategy N T πStar cStar ∧
    ∀ π c, IsAdmissibleStrategy N T π c →
      (∀ i, J (πStar, cStar) i ≤ J (π, c) i) → ∀ i, J (π, c) i ≤ J (πStar, cStar) i

/-- Bridge identifying `IsParetoOptimal` with `Multiobjective.IsEfficient` on the negated
objective map `u ↦ fun i ↦ -J u i` over the admissible strategy set. -/
theorem isParetoOptimal_iff_isEfficient (N : ℕ) (T : ℝ≥0)
    (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (πStar cStar : Fin N → ℝ≥0 → ℝ) :
    IsParetoOptimal N T J πStar cStar ↔
      Multiobjective.IsEfficient
        {u : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) | IsAdmissibleStrategy N T u.1 u.2}
        (fun u i ↦ -J u i) (πStar, cStar) := by
  rw [Multiobjective.isEfficient_iff_forall_lt]
  unfold IsParetoOptimal
  simp only [mem_ofPred_eq, neg_le_neg_iff, neg_lt_neg_iff, not_lt, Prod.forall]

/-- Weighted coalition scalar objective `\label{leader}`: `J^λ(π, c) = ∑ i, λ i * J_i(π, c)`. -/
def coalitionScalarObj {N : ℕ} (lam : Fin N → ℝ)
    (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (u : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ)) : ℝ :=
  ∑ i : Fin N, lam i * J u i

/-- Equal-weight coalition scalar objective `\label{leader-1}`:
`J^(1/N)(π, c) = (1 / N) * ∑ i, J_i(π, c)`. -/
def equalWeightObj (N : ℕ) (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (u : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ)) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, J u i

/-- Function-level unfolding of `equalWeightObj`. -/
theorem equalWeightObj_def (N : ℕ) (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (u : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ)) :
    equalWeightObj N J u = (1 / (N : ℝ)) * ∑ i : Fin N, J u i := rfl

/-- Equal-weight objective agrees with `coalitionScalarObj` for uniform weights `λ i = 1 / N`. -/
theorem equalWeightObj_eq_coalitionScalarObj (N : ℕ)
    (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (u : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ)) :
    equalWeightObj N J u = coalitionScalarObj (fun _ ↦ 1 / (N : ℝ)) J u := by
  simp only [equalWeightObj, coalitionScalarObj, Finset.mul_sum]

/-- Any admissible strategy maximizing `coalitionScalarObj lam J` with strictly positive weights
`λ_i > 0` is Pareto optimal (`Section 2`, scalarization property). -/
theorem isParetoOptimal_of_isMaxOn_coalitionScalarObj {N : ℕ} {T : ℝ≥0} {lam : Fin N → ℝ}
    (hlam : ∀ i, 0 < lam i) {J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ}
    {πStar cStar : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N T πStar cStar)
    (hmax : IsMaxOn (coalitionScalarObj lam J)
      {u | IsAdmissibleStrategy N T u.1 u.2} (πStar, cStar)) :
    IsParetoOptimal N T J πStar cStar := by
  rw [isParetoOptimal_iff_isEfficient]
  refine Multiobjective.isEfficient_of_isMinOn_weightedObj hadm hlam fun u hu ↦ ?_
  have hle := hmax hu
  simp only [Multiobjective.weightedObj_apply, mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
  exact hle

/-- Any admissible strategy maximizing `equalWeightObj N J` (`N ≥ 1`) is Pareto optimal. -/
theorem isParetoOptimal_of_isMaxOn_equalWeightObj {N : ℕ} (hN : 0 < N) {T : ℝ≥0}
    {J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ}
    {πStar cStar : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N T πStar cStar)
    (hmax : IsMaxOn (equalWeightObj N J)
      {u | IsAdmissibleStrategy N T u.1 u.2} (πStar, cStar)) :
    IsParetoOptimal N T J πStar cStar := by
  refine isParetoOptimal_of_isMaxOn_coalitionScalarObj (lam := fun _ ↦ 1 / (N : ℝ))
    (fun _ ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)) hadm fun u hu ↦ ?_
  have hle := hmax hu
  simpa only [mem_ofPred_eq, ← equalWeightObj_eq_coalitionScalarObj] using hle

/-! ### 3. Coalition Wealth Process and Fractional Power Representation -/

/-- Instantaneous deterministic growth rate of coalition wealth:
`b_π(s) = ν + (μ - ν) ∑_i π_i(s) - ∑_i c_i(s)`. -/
def portfolioDrift {N : ℕ} (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s) - ∑ i : Fin N, c i s

/-- Function-level unfolding of `portfolioDrift`. -/
theorem portfolioDrift_def {N : ℕ} (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) :
    portfolioDrift mkt π c s =
      mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s) - ∑ i : Fin N, c i s := rfl

/-- Instantaneous coalition wealth volatility:
`σ_π(s) = σ ∑_i π_i(s)`. -/
def portfolioVolatility {N : ℕ} (mkt : MarketParams) (π : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  mkt.sigma * ∑ i : Fin N, π i s

/-- Function-level unfolding of `portfolioVolatility`. -/
theorem portfolioVolatility_def {N : ℕ} (mkt : MarketParams) (π : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) :
    portfolioVolatility mkt π s = mkt.sigma * ∑ i : Fin N, π i s := rfl

/-- Indicator-masked deterministic drift active on `(t₀, T]` for starting wealth evolution at
initial time `t₀`. -/
def shiftedDriftRate {N : ℕ} (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ)
    (t₀ s : ℝ≥0) : ℝ :=
  if t₀ < s ∧ s ≤ mkt.T then portfolioDrift mkt π c s else 0

/-- Function-level unfolding of `shiftedDriftRate`. -/
theorem shiftedDriftRate_def {N : ℕ} (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ)
    (t₀ s : ℝ≥0) :
    shiftedDriftRate mkt π c t₀ s =
      if t₀ < s ∧ s ≤ mkt.T then portfolioDrift mkt π c s else 0 := rfl

/-- Indicator-masked volatility integrand active on `(t₀, T]` for starting wealth evolution at
initial time `t₀`. -/
def shiftedVolatilityProcess {N : ℕ} {Ω : Type*} (mkt : MarketParams)
    (π : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (s : ℝ≥0) (_ : Ω) : ℝ :=
  if t₀ < s ∧ s ≤ mkt.T then portfolioVolatility mkt π s else 0

/-- Function-level unfolding of `shiftedVolatilityProcess`. -/
theorem shiftedVolatilityProcess_def {N : ℕ} {Ω : Type*} (mkt : MarketParams)
    (π : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (s : ℝ≥0) (ω : Ω) :
    shiftedVolatilityProcess mkt π t₀ s ω =
      if t₀ < s ∧ s ≤ mkt.T then portfolioVolatility mkt π s else 0 := rfl

/-- Measurability of `portfolioDrift` for admissible controls. -/
theorem measurable_portfolioDrift {N : ℕ} (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) :
    Measurable (portfolioDrift mkt π c) := by
  unfold portfolioDrift
  exact (measurable_const.add (measurable_const.mul
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hadm.1 i).1))).sub
    (Finset.measurable_sum Finset.univ fun i _ ↦ (hadm.2 i).1)

/-- Measurability of `portfolioVolatility` for admissible controls. -/
theorem measurable_portfolioVolatility {N : ℕ} (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) :
    Measurable (portfolioVolatility mkt π) := by
  unfold portfolioVolatility
  exact measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ (hadm.1 i).1)

/-- Uniform bound on `|portfolioDrift|` and `|portfolioVolatility|` on `[0, T]`. -/
theorem exists_bound_portfolio_coeffs {N : ℕ} (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ s ≤ mkt.T,
      |portfolioDrift mkt π c s| ≤ K ∧ |portfolioVolatility mkt π s| ≤ K := by
  obtain ⟨B, hB0, hB⟩ := hadm.exists_uniform_bound
  let K : ℝ := |mkt.nu| + (mkt.mu - mkt.nu) * ((N : ℝ) * B) + (N : ℝ) * B +
    mkt.sigma * ((N : ℝ) * B)
  have hK0 : 0 ≤ K := by
    have := mkt.excessReturn_pos.le
    have := mkt.sigma_pos.le
    positivity
  refine ⟨K, hK0, fun s hs ↦ ⟨?_, ?_⟩⟩
  · have hsumπ : |∑ i : Fin N, π i s| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, π i s|
          ≤ ∑ i : Fin N, |π i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hB i s hs).1]; exact (hB i s hs).2.1
        _ = (N : ℝ) * B := by simp
    have hsumc : |∑ i : Fin N, c i s| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, c i s|
          ≤ ∑ i : Fin N, |c i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hB i s hs).2.2.1]; exact (hB i s hs).2.2.2
        _ = (N : ℝ) * B := by simp
    unfold portfolioDrift
    calc |mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s) - ∑ i : Fin N, c i s|
        ≤ |mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s)| + |∑ i : Fin N, c i s| :=
          abs_sub _ _
      _ ≤ |mkt.nu| + |(mkt.mu - mkt.nu) * (∑ i : Fin N, π i s)| + |∑ i : Fin N, c i s| := by
          gcongr; exact abs_add_le _ _
      _ = |mkt.nu| + (mkt.mu - mkt.nu) * |∑ i : Fin N, π i s| + |∑ i : Fin N, c i s| := by
          rw [abs_mul, abs_of_pos mkt.excessReturn_pos]
      _ ≤ K := by
          dsimp only [K]
          nlinarith [mkt.excessReturn_pos, mkt.sigma_pos, mul_nonneg (Nat.cast_nonneg N) hB0]
  · have hsumπ : |∑ i : Fin N, π i s| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, π i s|
          ≤ ∑ i : Fin N, |π i s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hB i s hs).1]; exact (hB i s hs).2.1
        _ = (N : ℝ) * B := by simp
    unfold portfolioVolatility
    rw [abs_mul, abs_of_pos mkt.sigma_pos]
    dsimp only [K]
    nlinarith [abs_nonneg mkt.nu, mkt.excessReturn_pos, mkt.sigma_pos,
      mul_nonneg (Nat.cast_nonneg N) hB0]

/-- Strong predictability of any deterministic Borel-measurable process `fun s _ ↦ f s` on any
raw filtration `ℱ`. -/
theorem isStronglyPredictable_of_deterministic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsStronglyPredictable ℱ (fun s (_ : Ω) ↦ f s) :=
  (hf.comp ℱ.measurable_fst_predictable).stronglyMeasurable

/-- Strong predictability of `shiftedVolatilityProcess` on any raw filtration `ℱ`. -/
theorem isStronglyPredictable_shiftedVolatilityProcess {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (mkt : MarketParams)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (t₀ : ℝ≥0) :
    IsStronglyPredictable ℱ (shiftedVolatilityProcess mkt π t₀) :=
  isStronglyPredictable_of_deterministic ℱ
    (Measurable.ite ((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T)))
      (measurable_portfolioVolatility mkt hadm) measurable_const)

/-- Global uniform bound and Brownian integrability of `shiftedVolatilityProcess`. -/
theorem exists_bound_and_brownianIntegrable_shiftedVolatility {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c)
    (t₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ (s : ℝ≥0) (ω : Ω), |shiftedVolatilityProcess mkt π t₀ s ω| ≤ K) ∧
      BrownianIntegrable ℱ P (shiftedVolatilityProcess mkt π t₀) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_portfolio_coeffs mkt hadm
  have hpred := isStronglyPredictable_shiftedVolatilityProcess (Ω := Ω) ℱ mkt hadm t₀
  have hbdd : ∀ (s : ℝ≥0) (ω : Ω), |shiftedVolatilityProcess mkt π t₀ s ω| ≤ K := by
    intro s ω
    dsimp only [shiftedVolatilityProcess]
    split_ifs with h
    · exact (hK s h.2).2
    · simpa using hK0
  refine ⟨K, hK0, hbdd, hpred, fun T ↦ MemLp.of_bound
    (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable K
    (.of_forall fun p ↦ by simpa [Real.norm_eq_abs, Function.uncurry] using hbdd p.1 p.2)⟩

/-- Explicit geometric Brownian motion wealth process solving `\label{state}` from initial time
`t₀` and initial wealth `x`:
`X(s, ω) = x * exp (∫ r in 0..s, shiftedDriftRate mkt π c t₀ r) *
hW.stochasticExp (shiftedVolatilityProcess mkt π t₀) s ω`. -/
def wealthProcess {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (x : ℝ)
    (s : ℝ≥0) (ω : Ω) : ℝ :=
  x * Real.exp (∫ r in (0 : ℝ)..(s : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) *
    hW.stochasticExp (shiftedVolatilityProcess mkt π t₀) s ω

/-- Function-level unfolding of `wealthProcess`. -/
theorem wealthProcess_def {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (x : ℝ)
    (s : ℝ≥0) (ω : Ω) :
    wealthProcess hW mkt π c t₀ x s ω =
      x * Real.exp (∫ r in (0 : ℝ)..(s : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) *
        hW.stochasticExp (shiftedVolatilityProcess mkt π t₀) s ω := rfl

/-- Strict positivity `0 < X(s, ω)` for positive initial wealth `0 < x`. -/
theorem wealthProcess_pos {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) {x : ℝ} (hx : 0 < x)
    (s : ℝ≥0) (ω : Ω) :
    0 < wealthProcess hW mkt π c t₀ x s ω := by
  unfold wealthProcess
  exact mul_pos (mul_pos hx (Real.exp_pos _)) (hW.stochasticExp_pos _ s ω)

/-- Almost-sure initial condition `X(t₀, ω) = x`. -/
theorem wealthProcess_initial {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) (mkt : MarketParams)
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c) (t₀ : ℝ≥0) (x : ℝ) :
    ∀ᵐ ω ∂P, wealthProcess hW mkt π c t₀ x t₀ ω = x := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, _, _, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  have hH_zero : ∀ u ≤ t₀, ∀ ω, H u ω = 0 := fun u hu ω ↦ by
    simp [H, shiftedVolatilityProcess, not_lt.mpr hu]
  have h_ind_zero : (fun u ω ↦ if u ≤ t₀ then H u ω else 0) = (0 : ℝ≥0 → Ω → ℝ) := by
    ext u ω
    by_cases hu : u ≤ t₀ <;> simp [hu, hH_zero]
  have hI_eq := (hW.localItoIntegral_eq_itoIntegral_indist hc hH_bi).ae_eq_eval t₀
  have hI_stop := (hW.itoIntegral_indicator_Iic_indist hc hH_bi t₀).ae_eq_eval t₀
  have hI_zero := (hW.itoIntegral_zero_indist hc).ae_eq_eval t₀
  rw [h_ind_zero, min_self] at hI_stop
  have hQ0 : itoQuadVar H t₀ = fun _ ↦ 0 := by
    ext ω
    rw [itoQuadVar_apply]
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ ?_
    rw [hH_zero u hu.2 ω, sq, mul_zero]
  have hdrift0 : (∫ r in (0 : ℝ)..(t₀ : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) = 0 := by
    rw [intervalIntegral.integral_of_le t₀.coe_nonneg]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hle : r.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [shiftedDriftRate, not_lt.mpr hle]
  filter_upwards [hI_eq, hI_stop, hI_zero] with ω h1 h2 h3
  have hIω : hW.localItoIntegral H t₀ ω = 0 := by rw [h1, ← h2, h3]; rfl
  unfold wealthProcess
  rw [hdrift0, Real.exp_zero, mul_one, hW.stochasticExp_apply, hIω, hQ0]
  simp

/-- Helper identifying the interval integral of `shiftedDriftRate` on `[0, s]` (`t₀ ≤ s ≤ T`)
with `∫ r in t₀..s, portfolioDrift mkt π c r.toNNReal`. -/
theorem integral_shiftedDriftRate_eq {N : ℕ} (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) {t₀ s : ℝ≥0} (hts : t₀ ≤ s) (hsT : s ≤ mkt.T) :
    (∫ r in (0 : ℝ)..(s : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) =
      ∫ r in (t₀ : ℝ)..(s : ℝ), portfolioDrift mkt π c r.toNNReal := by
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  have hd_int (a b : ℝ) :
      IntervalIntegrable (fun r : ℝ ↦ shiftedDriftRate mkt π c t₀ r.toNNReal) volume a b := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
      ((Measurable.ite
        (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
          continuous_real_toNNReal.measurable)
        ((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable)
        measurable_const)).aestronglyMeasurable (.of_forall fun r ↦ ?_)
    dsimp only [shiftedDriftRate]
    split_ifs with h
    · exact (hK₀ r.toNNReal h.2).1
    · simpa using hK₀0
  have hzero : (∫ r in (0 : ℝ)..(t₀ : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) = 0 := by
    rw [intervalIntegral.integral_of_le t₀.coe_nonneg]
    refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
    have hle : r.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
    simp [shiftedDriftRate, not_lt.mpr hle]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hd_int 0 t₀) (hd_int t₀ s),
    hzero, zero_add]
  refine intervalIntegral.integral_congr_ae ?_
  refine .of_forall fun r hr ↦ ?_
  rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
  have hgt : t₀ < r.toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hr.1
  have hleT : r.toNNReal ≤ mkt.T :=
    Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr hsT))
  simp [shiftedDriftRate, hgt, hleT]

/-- Fractional power identity for `wealthProcess` (`0 < x`, `t₀ ≤ s ≤ T`):
`X(s)^{1 - γ} = x^{1 - γ} * exp ((1 - γ) ∫_{t₀}^s (b_π(r) - (γ / 2) σ_π(r)^2) dr) *
hW.stochasticExp ((1 - γ) • H) s` almost surely under `P`. -/
theorem wealthProcess_rpow_eq_ae {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) (pref : CoalitionParams N) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) {t₀ s : ℝ≥0} (hts : t₀ ≤ s) (hsT : s ≤ mkt.T)
    {x : ℝ} (hx : 0 < x) :
    (fun ω ↦ (wealthProcess hW mkt π c t₀ x s ω) ^ (1 - pref.gamma)) =ᵐ[P]
      fun ω ↦ x ^ (1 - pref.gamma) *
        Real.exp ((1 - pref.gamma) * ∫ r in (t₀ : ℝ)..(s : ℝ),
          (portfolioDrift mkt π c r.toNNReal -
            (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2)) *
        hW.stochasticExp (fun u ω' ↦ (1 - pref.gamma) * shiftedVolatilityProcess mkt π t₀ u ω')
          s ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨K, hK0, hH_bdd, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  let p : ℝ := 1 - pref.gamma
  have hb_int : IntervalIntegrable (fun r : ℝ ↦ portfolioDrift mkt π c r.toNNReal)
      volume (t₀ : ℝ) (s : ℝ) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
      ((measurable_portfolioDrift mkt hadm).comp
        continuous_real_toNNReal.measurable).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
    exact (hK₀ r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
      (hr.2.trans (NNReal.coe_le_coe.mpr hsT)))).1
  have hσ2_int : IntervalIntegrable (fun r : ℝ ↦ (portfolioVolatility mkt π r.toNNReal) ^ 2)
      volume (t₀ : ℝ) (s : ℝ) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀ ^ 2))
      (((measurable_portfolioVolatility mkt hadm).comp
        continuous_real_toNNReal.measurable).pow_const 2).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_uIoc).mono fun r hr ↦ ?_)
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
    dsimp only
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact (hK₀ r.toNNReal
      (Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr hsT)))).2)
  have hqv (ω : Ω) :
      itoQuadVar H s ω = ∫ r in (t₀ : ℝ)..(s : ℝ), (portfolioVolatility mkt π r.toNNReal) ^ 2 := by
    have hpull :
        itoQuadVar H s ω = ∫ r in (0 : ℝ)..(s : ℝ), (H r.toNNReal ω) ^ 2 := by
      rw [itoQuadVar_apply]
      symm
      rw [intervalIntegral.integral_of_le s.coe_nonneg,
        ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
        show (∫ r : ℝ, (Set.Ioc (0 : ℝ) (s : ℝ)).indicator (fun r ↦ (H r.toNNReal ω) ^ 2) r) =
          ∫ r in Set.Ici (0 : ℝ),
            (Set.Ioc (0 : ℝ) (s : ℝ)).indicator (fun r ↦ (H r.toNNReal ω) ^ 2) r by
          rw [← integral_indicator measurableSet_Ici]
          congr 1; ext r; by_cases hr : r ∈ Set.Ioc (0 : ℝ) (s : ℝ)
          · simp [hr, hr.1.le]
          · by_cases hr' : r ∈ Set.Ici (0 : ℝ) <;> simp [hr, hr'],
        ← map_coe_nnvolume,
        NNReal.isClosedEmbedding_coe.measurableEmbedding.integral_map]
      congr 1; ext u
      by_cases hu : u ∈ Set.Ioc 0 s
      · simp [hu, NNReal.coe_pos.mpr hu.1, NNReal.coe_le_coe.mpr hu.2, Real.toNNReal_coe]
      · simp only [Set.indicator_of_notMem hu]
        exact Set.indicator_of_notMem
          (fun (h : (u : ℝ) ∈ Set.Ioc (0 : ℝ) (s : ℝ)) ↦
            hu ⟨NNReal.coe_pos.mp h.1, NNReal.coe_le_coe.mp h.2⟩)
          (fun r : ℝ ↦ (H r.toNNReal ω) ^ 2)
    rw [hpull]
    have hH2_int (a b : ℝ) :
        IntervalIntegrable (fun r : ℝ ↦ (H r.toNNReal ω) ^ 2) volume a b := by
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K ^ 2))
        ((Measurable.ite
          (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
            continuous_real_toNNReal.measurable)
          ((measurable_portfolioVolatility mkt hadm).comp continuous_real_toNNReal.measurable)
          measurable_const).pow_const 2).aestronglyMeasurable (.of_forall fun r ↦ ?_)
      dsimp only
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hH_bdd r.toNNReal ω)
    have hzero : (∫ r in (0 : ℝ)..(t₀ : ℝ), (H r.toNNReal ω) ^ 2) = 0 := by
      rw [intervalIntegral.integral_of_le t₀.coe_nonneg]
      refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
      have hle : r.toNNReal ≤ t₀ := Real.toNNReal_le_iff_le_coe.mpr hr.2
      simp [H, shiftedVolatilityProcess, not_lt.mpr hle]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hH2_int 0 t₀) (hH2_int t₀ s),
      hzero, zero_add]
    refine intervalIntegral.integral_congr_ae ?_
    refine .of_forall fun r hr ↦ ?_
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
    have hgt : t₀ < r.toNNReal := (Real.lt_toNNReal_iff_coe_lt).mpr hr.1
    have hleT : r.toNNReal ≤ mkt.T :=
      Real.toNNReal_le_iff_le_coe.mpr (hr.2.trans (NNReal.coe_le_coe.mpr hsT))
    simp [H, shiftedVolatilityProcess, hgt, hleT]
  filter_upwards [(hW.stochasticExp_rpow_indist hc hH_bi.locallyBrownianIntegrable p).ae_eq_eval s]
    with ω hrpow
  unfold wealthProcess
  rw [integral_shiftedDriftRate_eq mkt hadm hts hsT,
    Real.mul_rpow (mul_nonneg hx.le (Real.exp_nonneg _)) (hW.stochasticExp_nonneg H s ω),
    Real.mul_rpow hx.le (Real.exp_nonneg _), ← Real.exp_mul, hrpow, hqv ω]
  let A : ℝ := ∫ r in (t₀ : ℝ)..(s : ℝ), portfolioDrift mkt π c r.toNNReal
  let B : ℝ := ∫ r in (t₀ : ℝ)..(s : ℝ), (portfolioVolatility mkt π r.toNNReal) ^ 2
  have hexp_alg :
      Real.exp (A * p) *
        (hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω * Real.exp ((p * (p - 1) / 2) * B)) =
      Real.exp (p * (A - (pref.gamma / 2) * B)) *
        hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω := by
    calc Real.exp (A * p) *
          (hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω * Real.exp ((p * (p - 1) / 2) * B))
        = (Real.exp (A * p) * Real.exp ((p * (p - 1) / 2) * B)) *
            hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω := by ring
      _ = Real.exp (A * p + (p * (p - 1) / 2) * B) *
            hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω := by rw [← Real.exp_add]
      _ = Real.exp (p * (A - (pref.gamma / 2) * B)) *
            hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω := by
          congr 2
          dsimp [p]
          ring
  have hint_lin :
      ∫ r in (t₀ : ℝ)..(s : ℝ),
        (portfolioDrift mkt π c r.toNNReal -
          (pref.gamma / 2) * (portfolioVolatility mkt π r.toNNReal) ^ 2) =
      A - (pref.gamma / 2) * B := by
    dsimp [A, B]
    rw [intervalIntegral.integral_sub hb_int (hσ2_int.const_mul (pref.gamma / 2)),
      intervalIntegral.integral_const_mul]
  rw [hint_lin]
  change x ^ p * Real.exp (A * p) *
      (hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω * Real.exp ((p * (p - 1) / 2) * B)) =
    x ^ p * Real.exp (p * (A - (pref.gamma / 2) * B)) *
      hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω
  calc x ^ p * Real.exp (A * p) *
        (hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω * Real.exp ((p * (p - 1) / 2) * B))
      = x ^ p * (Real.exp (A * p) *
          (hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω * Real.exp ((p * (p - 1) / 2) * B))) := by
        ring
    _ = x ^ p * (Real.exp (p * (A - (pref.gamma / 2) * B)) *
          hW.stochasticExp (fun u ω' ↦ p * H u ω') s ω) := by rw [hexp_alg]
    _ = _ := by ring

end Papers.arxiv_2402_04895
