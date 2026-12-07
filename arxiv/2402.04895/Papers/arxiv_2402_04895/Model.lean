module

public import PaperLib.Optimization.Multiobjective.Basic
public import PaperLib.Probability.StochasticCalculus.StochasticExpSDE

/-!
# Dynamic Coalition Portfolio Selection Model, Recursive Utility Primitives, and Wealth Process

This module formalizes the foundational objects of Section 2 of Hanxiao Wang
and Chao Zhou, *Dynamic Coalition Portfolio Selection with Recursive Utility*
(`arXiv:2402.04895v1`):

1. **Market, preference, and control spaces**: continuous-time Black–Scholes financial market
   parameters (`MarketParams`: horizon $T > 0$, risk-free rate $\nu$, risky drift $\mu > \nu$,
   volatility $\sigma > 0$), coalition preference parameters (`CoalitionParams`: risk aversion
   $\gamma \in (0, 1)$, EIS parameter $\alpha \in (0, 1)$, and heterogeneous subjective discount
   rates $\rho : \mathrm{Fin}\,N \to \mathbb{R}$), and essentially bounded Borel measurable
   investment-consumption strategies `IsAdmissibleStrategy` ($L_+^\infty(0, T)$).
2. **Epstein–Zin recursive utility primitives and Pareto optimality**: the Epstein–Zin aggregator
   `epsteinZinAggregator` ($g_i(q, y)$), power terminal utility `terminalUtility` ($h_i(x)$),
   Pareto efficiency predicate `IsParetoOptimal` (`Definition 2.2`), and weighted/equal-weight
   coalition scalarizations `coalitionScalarObj` (eq. (2.8)) and `equalWeightObj`
   (eq. (2.9)), linked directly to `Multiobjective.IsEfficient` and
   `Multiobjective.isEfficient_of_isMinOn_weightedObj`.
3. **Geometric Brownian motion coalition wealth process**: explicit representation `wealthProcess`
   via the Doléans–Dade stochastic exponential `hW.stochasticExp`, strict positivity
   `wealthProcess_pos`, initial value `wealthProcess_initial`, a.e.-strategy indistinguishability
   `wealthProcess_indist_of_ae_eq`, and fractional power identity `wealthProcess_rpow_eq_ae`.

## Main declarations

* `Papers.«arxiv-2402.04895».MarketParams`, `Papers.«arxiv-2402.04895».CoalitionParams`,
  `Papers.«arxiv-2402.04895».IsAdmissibleControl`,
  `Papers.«arxiv-2402.04895».IsAdmissibleStrategy`,
  `Papers.«arxiv-2402.04895».exists_pointwise_bdd_rep_of_isAdmissibleStrategy`.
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
  `Papers.«arxiv-2402.04895».wealthProcess_indist_of_ae_eq`,
  `Papers.«arxiv-2402.04895».wealthProcess_rpow_eq_ae`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 2):
  * eq. (2.1): `portfolioDrift`, `portfolioVolatility`, `wealthProcess`.
  * eq. (2.2), eq. (2.3), eq. (2.4): `epsteinZinAggregator`,
    `terminalUtility`, `epsteinZinAggregator_crra`.
  * `Definition 2.2`, eq. (2.8), eq. (2.9): `IsParetoOptimal`,
    `coalitionScalarObj`, `equalWeightObj`, `isParetoOptimal_of_isMaxOn_coalitionScalarObj`,
    `isParetoOptimal_of_isMaxOn_equalWeightObj`.
-/

public section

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

attribute [nolint defsWithUnderscore] MarketParams.T MarketParams.nu MarketParams.mu
  MarketParams.sigma

namespace MarketParams

/-- Coercion of the horizon `T : ℝ≥0` to `ℝ`, strictly positive. -/
theorem T_real_pos (mkt : MarketParams) : (0 : ℝ) < (mkt.T : ℝ) :=
  NNReal.coe_pos.mpr mkt.horizon_pos

/-- Excess return `μ - ν` is strictly positive. -/
theorem excessReturn_pos (mkt : MarketParams) : 0 < mkt.mu - mkt.nu :=
  sub_pos.mpr mkt.nu_lt_mu

/-- Sharpe ratio `(μ - ν) / σ` is strictly positive. -/
@[expose, nolint defsWithUnderscore] def sharpeRatio (mkt : MarketParams) : ℝ :=
  (mkt.mu - mkt.nu) / mkt.sigma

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

attribute [nolint defsWithUnderscore] CoalitionParams.gamma CoalitionParams.alpha
  CoalitionParams.rho

namespace CoalitionParams

variable {N : ℕ} (pref : CoalitionParams N)

/-- `0 < 1 - γ`. -/
theorem one_sub_gamma_pos : 0 < 1 - pref.gamma := sub_pos.mpr pref.gamma_lt_one

/-- `0 < 1 - α`. -/
theorem one_sub_alpha_pos : 0 < 1 - pref.alpha := sub_pos.mpr pref.alpha_lt_one

/-- Elasticity of intertemporal substitution `(1 - α)⁻¹ > 0`. -/
@[expose, nolint defsWithUnderscore] def eis : ℝ := (1 - pref.alpha)⁻¹

/-- Positivity of EIS. -/
theorem eis_pos : 0 < pref.eis := inv_pos.mpr pref.one_sub_alpha_pos

/-- Recursive consumption exponent `(1 - γ - α) / ((1 - α) * (1 - γ))` appearing in the
equilibrium consumption strategy. -/
@[expose, nolint defsWithUnderscore] def consumptionExp : ℝ :=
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
nonnegative everywhere on `[0, T]`, and essentially bounded with respect to Lebesgue measure on
`[0, T]`. -/
@[expose, nolint defsWithUnderscore] def IsAdmissibleControl (T : ℝ≥0) (φ : ℝ≥0 → ℝ) : Prop :=
  Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))), φ s.toNNReal ≤ B

/-- Unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (T : ℝ≥0) (φ : ℝ≥0 → ℝ) :
    IsAdmissibleControl T φ =
      (Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))), φ s.toNNReal ≤ B) :=
  rfl

/-- Evaluation characterization of `IsAdmissibleControl`. -/
@[grind =]
theorem isAdmissibleControl_iff (T : ℝ≥0) (φ : ℝ≥0 → ℝ) :
    IsAdmissibleControl T φ ↔
      Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧
        ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))), φ s.toNNReal ≤ B :=
  Iff.rfl

/-- `L₊^∞(0, T)` characterization of `IsAdmissibleControl` in terms of `MemLp · ⊤` on `[0, T]`. -/
theorem isAdmissibleControl_iff_memLp_top (T : ℝ≥0) (φ : ℝ≥0 → ℝ) :
    IsAdmissibleControl T φ ↔
      Measurable φ ∧ (∀ s ≤ T, 0 ≤ φ s) ∧
        MemLp (fun s : ℝ ↦ φ s.toNNReal) ⊤ (volume.restrict (Icc (0 : ℝ) (T : ℝ))) := by
  constructor
  · rintro ⟨hmeas, hnonneg, B, hB0, hB⟩
    refine ⟨hmeas, hnonneg, ?_⟩
    refine MemLp.of_bound (hmeas.comp continuous_real_toNNReal.measurable).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hB] with s hs hBs
    rw [Real.norm_of_nonneg (hnonneg s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hs.2))]
    exact hBs
  · rintro ⟨hmeas, hnonneg, hmem⟩
    refine ⟨hmeas, hnonneg, ?_⟩
    have hlt : eLpNormEssSup (fun s : ℝ ↦ φ s.toNNReal)
        (volume.restrict (Icc (0 : ℝ) (T : ℝ))) < ⊤ := by
      simpa [eLpNorm_exponent_top hmem.aestronglyMeasurable] using hmem.eLpNorm_lt_top
    obtain ⟨B, hB⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
    exact ⟨(B : ℝ), B.coe_nonneg, (eventually_map.mp hB).mono fun s hs ↦
      (le_abs_self _).trans (NNReal.coe_le_coe.mpr hs)⟩

/-- Constant nonnegative strategies belong to `L₊^∞(0, T)`. -/
theorem isAdmissibleControl_const (T : ℝ≥0) {c : ℝ} (hc : 0 ≤ c) :
    IsAdmissibleControl T (fun _ ↦ c) :=
  ⟨measurable_const, fun _ _ ↦ hc, c, hc, .of_forall fun _ ↦ le_rfl⟩

/-- An `N`-agent investment-consumption strategy `(π, c)` is admissible (`(L₊^∞(0, T))^N ×
(L₊^∞(0, T))^N`) when every component `π i` and `c i` belongs to `L₊^∞(0, T)`. -/
@[expose, nolint defsWithUnderscore] def IsAdmissibleStrategy (N : ℕ) (T : ℝ≥0)
    (π c : Fin N → ℝ≥0 → ℝ) : Prop :=
  (∀ i, IsAdmissibleControl T (π i)) ∧ (∀ i, IsAdmissibleControl T (c i))

/-- Evaluation characterization of `IsAdmissibleStrategy`. -/
@[grind =]
theorem isAdmissibleStrategy_iff (N : ℕ) (T : ℝ≥0) (π c : Fin N → ℝ≥0 → ℝ) :
    IsAdmissibleStrategy N T π c ↔
      (∀ i, IsAdmissibleControl T (π i)) ∧ (∀ i, IsAdmissibleControl T (c i)) := Iff.rfl

/-- Essential uniform bound across all `N` agents for an admissible strategy `(π, c)` on
`[0, T]`. -/
theorem IsAdmissibleStrategy.exists_uniform_bound {N : ℕ} {T : ℝ≥0} {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N T π c) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))), ∀ i : Fin N,
        0 ≤ π i s.toNNReal ∧ π i s.toNNReal ≤ B ∧
        0 ≤ c i s.toNNReal ∧ c i s.toNNReal ≤ B := by
  classical
  choose Bπ hBπ0 hBπ using fun i ↦ (hadm.1 i).2.2
  choose Bc hBc0 hBc using fun i ↦ (hadm.2 i).2.2
  refine ⟨∑ i : Fin N, (Bπ i + Bc i), Finset.sum_nonneg fun i _ ↦ add_nonneg (hBπ0 i) (hBc0 i), ?_⟩
  have hπ_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))),
      ∀ i : Fin N, π i s.toNNReal ≤ Bπ i := ae_all_iff.mpr hBπ
  have hc_ae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))),
      ∀ i : Fin N, c i s.toNNReal ≤ Bc i := ae_all_iff.mpr hBc
  filter_upwards [ae_restrict_mem measurableSet_Icc, hπ_ae, hc_ae] with s hs hπs hcs i
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  have hle_sum : Bπ i + Bc i ≤ ∑ j : Fin N, (Bπ j + Bc j) :=
    Finset.single_le_sum (fun j _ ↦ add_nonneg (hBπ0 j) (hBc0 j)) (Finset.mem_univ i)
  refine ⟨(hadm.1 i).2.1 s.toNNReal hsT, (hπs i).trans (by linarith [hBc0 i]),
    (hadm.2 i).2.1 s.toNNReal hsT, (hcs i).trans (by linarith [hBπ0 i])⟩

/-- Pointwise-bounded Borel representative `min (max (φ s) 0) B` on `[0, T]` (zero outside
`[0, T]`) of an essentially bounded nonnegative control `φ`. -/
@[expose, nolint defsWithUnderscore] def clampControl (T : ℝ≥0) (B : ℝ) (φ : ℝ≥0 → ℝ)
    (s : ℝ≥0) : ℝ :=
  if s ≤ T then min (max (φ s) 0) B else 0

/-- Every admissible strategy `(π, c) ∈ (L₊^∞(0, T))^{2N}` admits a Borel measurable, pointwise
uniformly bounded representative `(π', c')` on `[0, T]` agreeing with `(π, c)` Lebesgue-a.e. on
`[0, T]`. -/
theorem exists_pointwise_bdd_rep_of_isAdmissibleStrategy {N : ℕ} {T : ℝ≥0}
    {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N T π c) :
    ∃ (π' c' : Fin N → ℝ≥0 → ℝ) (B : ℝ), 0 ≤ B ∧
      IsAdmissibleStrategy N T π' c' ∧
      (∀ i : Fin N, ∀ s ≤ T, 0 ≤ π' i s ∧ π' i s ≤ B ∧ 0 ≤ c' i s ∧ c' i s ≤ B) ∧
      (∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))), ∀ i : Fin N,
        π' i s.toNNReal = π i s.toNNReal ∧ c' i s.toNNReal = c i s.toNNReal) := by
  obtain ⟨B, hB0, hB⟩ := hadm.exists_uniform_bound
  let π' : Fin N → ℝ≥0 → ℝ := fun i ↦ clampControl T B (π i)
  let c' : Fin N → ℝ≥0 → ℝ := fun i ↦ clampControl T B (c i)
  have hmeas_clamp : ∀ {φ : ℝ≥0 → ℝ}, Measurable φ → Measurable (clampControl T B φ) :=
    fun hφ ↦ Measurable.ite measurableSet_Iic ((hφ.max measurable_const).min measurable_const)
      measurable_const
  have hbdd_clamp : ∀ {φ : ℝ≥0 → ℝ} {s : ℝ≥0}, s ≤ T →
      0 ≤ clampControl T B φ s ∧ clampControl T B φ s ≤ B := by
    intro φ s hs
    simp only [clampControl, hs, ↓reduceIte]
    exact ⟨le_min (le_max_right _ _) hB0, min_le_right _ _⟩
  have hadm' : IsAdmissibleStrategy N T π' c' := by
    refine ⟨fun i ↦ ⟨hmeas_clamp (hadm.1 i).1, fun s hs ↦ (hbdd_clamp hs).1, B, hB0, ?_⟩,
      fun i ↦ ⟨hmeas_clamp (hadm.2 i).1, fun s hs ↦ (hbdd_clamp hs).1, B, hB0, ?_⟩⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hbdd_clamp (Real.toNNReal_le_iff_le_coe.mpr hs.2)).2
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (hbdd_clamp (Real.toNNReal_le_iff_le_coe.mpr hs.2)).2
  refine ⟨π', c', B, hB0, hadm', fun i s hs ↦
    ⟨(hbdd_clamp hs).1, (hbdd_clamp hs).2, (hbdd_clamp hs).1, (hbdd_clamp hs).2⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hB] with s hs hBs i
  have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
  simp only [π', c', clampControl, hsT, ↓reduceIte]
  rw [max_eq_left (hBs i).1, min_eq_left (hBs i).2.1,
    max_eq_left (hBs i).2.2.1, min_eq_left (hBs i).2.2.2]
  exact ⟨rfl, rfl⟩

/-! ### 2. Epstein–Zin Recursive Utility Primitives and Pareto Optimality -/

/-- Epstein–Zin recursive utility aggregator (eq. (2.3)):
`g_i(q, y) = α⁻¹ ((1 - γ) y)^{1 - α / (1 - γ)} [q^α - ρ_i ((1 - γ) y)^{α / (1 - γ)}]`. -/
@[expose, nolint defsWithUnderscore] def epsteinZinAggregator (γ α ρ q y : ℝ) : ℝ :=
  α⁻¹ * ((1 - γ) * y) ^ (1 - α / (1 - γ)) * (q ^ α - ρ * ((1 - γ) * y) ^ (α / (1 - γ)))

/-- Function-level unfolding of `epsteinZinAggregator`. -/
theorem epsteinZinAggregator_def (γ α ρ q y : ℝ) :
    epsteinZinAggregator γ α ρ q y =
      α⁻¹ * ((1 - γ) * y) ^ (1 - α / (1 - γ)) * (q ^ α - ρ * ((1 - γ) * y) ^ (α / (1 - γ))) :=
  rfl

/-- Additively separable CRRA specialization eq. (2.4) when `α = 1 - γ`:
`g_i(q, y) = α⁻¹ (q^α - ρ_i (1 - γ) y)`. -/
theorem epsteinZinAggregator_crra {γ α ρ q y : ℝ} (hα : α = 1 - γ) (hγ : γ < 1) :
    epsteinZinAggregator γ α ρ q y = α⁻¹ * (q ^ α - ρ * ((1 - γ) * y)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hdiv : α / (1 - γ) = 1 := by rw [hα, div_self h1γ.ne']
  rw [epsteinZinAggregator_def, hdiv, sub_self, Real.rpow_zero, mul_one, Real.rpow_one]

/-- Power terminal utility `h_i(x) = x^{1 - γ} / (1 - γ)` (eq. (2.3)). -/
@[expose] def terminalUtility (γ x : ℝ) : ℝ := x ^ (1 - γ) / (1 - γ)

/-- Unfolding of `terminalUtility`. -/
theorem terminalUtility_def (γ x : ℝ) : terminalUtility γ x = x ^ (1 - γ) / (1 - γ) := rfl

/-- Pareto optimal investment-consumption strategy (`Definition 2.2`): `(π*, c*)` is admissible
and no admissible `(π, c)` satisfies `J_i(π, c) ≥ J_i(π*, c*)` for all `i` with strict inequality
for at least one `i`. -/
@[expose, nolint defsWithUnderscore] def IsParetoOptimal (N : ℕ) (T : ℝ≥0)
    (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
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

/-- Weighted coalition scalar objective eq. (2.8): `J^λ(π, c) = ∑ i, λ i * J_i(π, c)`. -/
@[expose, nolint defsWithUnderscore] def coalitionScalarObj {N : ℕ} (lam : Fin N → ℝ)
    (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
    (u : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ)) : ℝ :=
  ∑ i : Fin N, lam i * J u i

/-- Equal-weight coalition scalar objective eq. (2.9):
`J^(1/N)(π, c) = (1 / N) * ∑ i, J_i(π, c)`. -/
@[expose, nolint defsWithUnderscore] def equalWeightObj (N : ℕ)
    (J : (Fin N → ℝ≥0 → ℝ) × (Fin N → ℝ≥0 → ℝ) → Fin N → ℝ)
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
@[expose, nolint defsWithUnderscore] def portfolioDrift {N : ℕ} (mkt : MarketParams)
    (π c : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s) - ∑ i : Fin N, c i s

/-- Function-level unfolding of `portfolioDrift`. -/
theorem portfolioDrift_def {N : ℕ} (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) :
    portfolioDrift mkt π c s =
      mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s) - ∑ i : Fin N, c i s := rfl

/-- Instantaneous coalition wealth volatility:
`σ_π(s) = σ ∑_i π_i(s)`. -/
@[expose, nolint defsWithUnderscore] def portfolioVolatility {N : ℕ} (mkt : MarketParams)
    (π : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  mkt.sigma * ∑ i : Fin N, π i s

/-- Function-level unfolding of `portfolioVolatility`. -/
theorem portfolioVolatility_def {N : ℕ} (mkt : MarketParams) (π : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) :
    portfolioVolatility mkt π s = mkt.sigma * ∑ i : Fin N, π i s := rfl

/-- Indicator-masked deterministic drift active on `(t₀, T]` for starting wealth evolution at
initial time `t₀`. -/
@[expose, nolint defsWithUnderscore] def shiftedDriftRate {N : ℕ} (mkt : MarketParams)
    (π c : Fin N → ℝ≥0 → ℝ) (t₀ s : ℝ≥0) : ℝ :=
  if t₀ < s ∧ s ≤ mkt.T then portfolioDrift mkt π c s else 0

/-- Function-level unfolding of `shiftedDriftRate`. -/
theorem shiftedDriftRate_def {N : ℕ} (mkt : MarketParams) (π c : Fin N → ℝ≥0 → ℝ)
    (t₀ s : ℝ≥0) :
    shiftedDriftRate mkt π c t₀ s =
      if t₀ < s ∧ s ≤ mkt.T then portfolioDrift mkt π c s else 0 := rfl

/-- Indicator-masked volatility integrand active on `(t₀, T]` for starting wealth evolution at
initial time `t₀`. -/
@[expose, nolint defsWithUnderscore] def shiftedVolatilityProcess {N : ℕ} {Ω : Type*}
    (mkt : MarketParams) (π : Fin N → ℝ≥0 → ℝ) (t₀ : ℝ≥0) (s : ℝ≥0) (_ : Ω) : ℝ :=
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

/-- Essential uniform bound on `|portfolioDrift|` and `|portfolioVolatility|` on `[0, T]`. -/
theorem exists_bound_portfolio_coeffs {N : ℕ} (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (mkt.T : ℝ))),
        |portfolioDrift mkt π c s.toNNReal| ≤ K ∧
        |portfolioVolatility mkt π s.toNNReal| ≤ K := by
  obtain ⟨B, hB0, hB⟩ := hadm.exists_uniform_bound
  let K : ℝ := |mkt.nu| + (mkt.mu - mkt.nu) * ((N : ℝ) * B) + (N : ℝ) * B +
    mkt.sigma * ((N : ℝ) * B)
  have hK0 : 0 ≤ K := by
    have := mkt.excessReturn_pos.le
    have := mkt.sigma_pos.le
    positivity
  refine ⟨K, hK0, hB.mono fun s hs ↦ ⟨?_, ?_⟩⟩
  · have hsumπ : |∑ i : Fin N, π i s.toNNReal| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, π i s.toNNReal|
          ≤ ∑ i : Fin N, |π i s.toNNReal| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hs i).1]; exact (hs i).2.1
        _ = (N : ℝ) * B := by simp
    have hsumc : |∑ i : Fin N, c i s.toNNReal| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, c i s.toNNReal|
          ≤ ∑ i : Fin N, |c i s.toNNReal| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hs i).2.2.1]; exact (hs i).2.2.2
        _ = (N : ℝ) * B := by simp
    unfold portfolioDrift
    calc |mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s.toNNReal) -
            ∑ i : Fin N, c i s.toNNReal|
        ≤ |mkt.nu + (mkt.mu - mkt.nu) * (∑ i : Fin N, π i s.toNNReal)| +
            |∑ i : Fin N, c i s.toNNReal| :=
          abs_sub _ _
      _ ≤ |mkt.nu| + |(mkt.mu - mkt.nu) * (∑ i : Fin N, π i s.toNNReal)| +
            |∑ i : Fin N, c i s.toNNReal| := by
          gcongr; exact abs_add_le _ _
      _ = |mkt.nu| + (mkt.mu - mkt.nu) * |∑ i : Fin N, π i s.toNNReal| +
            |∑ i : Fin N, c i s.toNNReal| := by
          rw [abs_mul, abs_of_pos mkt.excessReturn_pos]
      _ ≤ K := by
          dsimp only [K]
          nlinarith [mkt.excessReturn_pos, mkt.sigma_pos, mul_nonneg (Nat.cast_nonneg N) hB0]
  · have hsumπ : |∑ i : Fin N, π i s.toNNReal| ≤ (N : ℝ) * B := by
      calc |∑ i : Fin N, π i s.toNNReal|
          ≤ ∑ i : Fin N, |π i s.toNNReal| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : Fin N, B := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_of_nonneg (hs i).1]; exact (hs i).2.1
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

/-- Transfer a Lebesgue-a.e. property on `Icc (0 : ℝ) (T : ℝ)` to an `nnvolume`-a.e. property
on `Iic T`. -/
theorem ae_nnvolume_of_ae_restrict_Icc {T : ℝ≥0} {P : ℝ≥0 → Prop}
    (hP : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) (T : ℝ))), P r.toNNReal) :
    ∀ᵐ s ∂nnvolume, s ≤ T → P s := by
  let E : Set ℝ := {r : ℝ | r ∈ Icc (0 : ℝ) (T : ℝ) ∧ ¬P r.toNNReal}
  have hE_zero : volume E = 0 := by
    have hle : volume E ≤ (volume.restrict (Icc (0 : ℝ) (T : ℝ))) {r : ℝ | ¬P r.toNNReal} := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      exact measure_mono fun r hr ↦ ⟨hr.2, hr.1⟩
    exact le_zero_iff.mp (hle.trans (ae_iff.mp hP).le)
  let A : Set ℝ≥0 := {s : ℝ≥0 | s ≤ T ∧ ¬P s}
  have hA_zero : nnvolume A = 0 := by
    have himg : ((↑) : ℝ≥0 → ℝ) '' A ⊆ E := by
      rintro r ⟨s, hs, rfl⟩
      exact ⟨⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.1⟩, by simpa [Real.toNNReal_coe] using hs.2⟩
    have hmap : nnvolume A = (Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume) (((↑) : ℝ≥0 → ℝ) '' A) := by
      rw [NNReal.isClosedEmbedding_coe.measurableEmbedding.map_apply,
        Set.preimage_image_eq _ NNReal.coe_injective]
    rw [hmap, map_coe_nnvolume]
    exact le_zero_iff.mp ((Measure.restrict_le_self _).trans ((measure_mono himg).trans hE_zero.le))
  rw [ae_iff]
  have hsub : {s : ℝ≥0 | ¬(s ≤ T → P s)} ⊆ A := fun s hs ↦ by
    simpa only [Set.mem_ofPred_eq, not_imp, A] using hs
  exact measure_mono_null hsub hA_zero

/-- Global essential bound, quadratic variation bound, and Brownian integrability of
`shiftedVolatilityProcess`. -/
theorem exists_bound_and_brownianIntegrable_shiftedVolatility {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    (mkt : MarketParams) {π c : Fin N → ℝ≥0 → ℝ} (hadm : IsAdmissibleStrategy N mkt.T π c)
    (t₀ : ℝ≥0) :
    ∃ K : ℝ, 0 ≤ K ∧
      (∀ᵐ s ∂nnvolume, ∀ ω : Ω, |shiftedVolatilityProcess mkt π t₀ s ω| ≤ K) ∧
      (∀ (u : ℝ≥0) (ω : Ω),
        itoQuadVar (shiftedVolatilityProcess mkt π t₀) u ω ≤ K ^ 2 * (min u mkt.T : ℝ)) ∧
      BrownianIntegrable ℱ P (shiftedVolatilityProcess mkt π t₀) := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_portfolio_coeffs mkt hadm
  have hpred := isStronglyPredictable_shiftedVolatilityProcess (Ω := Ω) ℱ mkt hadm t₀
  have hae_nn : ∀ᵐ s ∂nnvolume, s ≤ mkt.T → |portfolioVolatility mkt π s| ≤ K :=
    ae_nnvolume_of_ae_restrict_Icc (hK.mono fun _ h ↦ h.2)
  have hbdd : ∀ᵐ s ∂nnvolume, ∀ ω : Ω, |shiftedVolatilityProcess mkt π t₀ s ω| ≤ K := by
    filter_upwards [hae_nn] with s hs ω
    dsimp only [shiftedVolatilityProcess]
    split_ifs with h
    · exact hs h.2
    · simpa using hK0
  have hbi : BrownianIntegrable ℱ P (shiftedVolatilityProcess mkt π t₀) := by
    refine ⟨hpred, fun T ↦ MemLp.of_bound
      (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable K ?_⟩
    rw [NNReal.comap_volume_restrict_Ioc T, ← nnvolume_def]
    have hae_res : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 T)),
        ∀ ω : Ω, |shiftedVolatilityProcess mkt π t₀ s ω| ≤ K :=
      ae_mono Measure.restrict_le_self hbdd
    refine (Measure.quasiMeasurePreserving_fst.ae hae_res).mono fun p hp ↦ ?_
    simpa [Real.norm_eq_abs, Function.uncurry] using hp p.2
  have hqv : ∀ (u : ℝ≥0) (ω : Ω),
      itoQuadVar (shiftedVolatilityProcess mkt π t₀) u ω ≤ K ^ 2 * (min u mkt.T : ℝ) := by
    intro u ω
    rw [itoQuadVar_apply]
    have hH_meas : Measurable (fun r : ℝ≥0 ↦ shiftedVolatilityProcess mkt π t₀ r ω) :=
      ((hpred.mono ℱ.predictable_le_prod).measurable.comp
        (measurable_id.prodMk (measurable_const (a := ω))))
    have hsplit : (∫ r in Set.Ioc 0 u, (shiftedVolatilityProcess mkt π t₀ r ω) ^ 2 ∂nnvolume) =
        ∫ r in Set.Ioc 0 (min u mkt.T),
          (shiftedVolatilityProcess mkt π t₀ r ω) ^ 2 ∂nnvolume := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; ext r
      by_cases hr1 : r ∈ Set.Ioc 0 u
      · by_cases hr2 : r ∈ Set.Ioc 0 (min u mkt.T)
        · simp [hr1, hr2]
        · have hrm : mkt.T < r := by
            simp only [Set.mem_Ioc, not_and, not_le] at hr1 hr2
            by_contra hle
            exact (not_le.mpr (hr2 hr1.1)) (le_min hr1.2 (not_lt.mp hle))
          simp [hr1, hr2, shiftedVolatilityProcess, not_le.mpr hrm]
      · have hr2 : r ∉ Set.Ioc 0 (min u mkt.T) :=
          fun h ↦ hr1 ⟨h.1, h.2.trans (min_le_left u mkt.T)⟩
        simp [hr1, hr2]
    rw [hsplit]
    have hae_le : ∀ᵐ r ∂(nnvolume.restrict (Set.Ioc 0 (min u mkt.T))),
        (shiftedVolatilityProcess mkt π t₀ r ω) ^ 2 ≤ K ^ 2 := by
      filter_upwards [ae_mono Measure.restrict_le_self hbdd] with r hr
      exact sq_le_sq.mpr (by rw [abs_of_nonneg hK0]; exact hr ω)
    have hint_f : IntegrableOn (fun r : ℝ≥0 ↦ (shiftedVolatilityProcess mkt π t₀ r ω) ^ 2)
        (Set.Ioc 0 (min u mkt.T)) nnvolume :=
      (integrableOn_const (by simp) :
        IntegrableOn (fun _ : ℝ≥0 ↦ K ^ 2) (Set.Ioc 0 (min u mkt.T)) nnvolume).mono'
        (hH_meas.pow_const 2).aestronglyMeasurable
        (hae_le.mono fun r hr ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hr)
    calc ∫ r in Set.Ioc 0 (min u mkt.T),
            (shiftedVolatilityProcess mkt π t₀ r ω) ^ 2 ∂nnvolume
        ≤ ∫ _ in Set.Ioc 0 (min u mkt.T), K ^ 2 ∂nnvolume :=
          integral_mono_ae hint_f (integrableOn_const (by simp)) hae_le
      _ = K ^ 2 * (min u mkt.T : ℝ) := by
          rw [setIntegral_const, Measure.real, nnvolume_apply, NNReal.image_coe_Ioc,
            Real.volume_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.toReal_ofReal (min u mkt.T).coe_nonneg, smul_eq_mul, mul_comm,
            NNReal.coe_min]
  exact ⟨K, hK0, hbdd, hqv, hbi⟩

/-- Explicit geometric Brownian motion wealth process solving eq. (2.1) from initial time
`t₀` and initial wealth `x`:
`X(s, ω) = x * exp (∫ r in 0..s, shiftedDriftRate mkt π c t₀ r) *
hW.stochasticExp (shiftedVolatilityProcess mkt π t₀) s ω`. -/
@[expose, nolint defsWithUnderscore] def wealthProcess {N : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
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
  obtain ⟨_, _, _, _, hH_bi⟩ :=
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
  have hK₀_all : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |portfolioDrift mkt π c r.toNNReal| ≤ K₀ ∧
      |portfolioVolatility mkt π r.toNNReal| ≤ K₀ :=
    (ae_restrict_iff' measurableSet_Icc).mp hK₀
  have hd_int (a b : ℝ) :
      IntervalIntegrable (fun r : ℝ ↦ shiftedDriftRate mkt π c t₀ r.toNNReal) volume a b := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
      ((Measurable.ite
        (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
          continuous_real_toNNReal.measurable)
        ((measurable_portfolioDrift mkt hadm).comp continuous_real_toNNReal.measurable)
        measurable_const)).aestronglyMeasurable
      (ae_restrict_of_ae (hK₀_all.mono fun r hr ↦ ?_))
    dsimp only [shiftedDriftRate]
    split_ifs with h
    · have hr0 : 0 ≤ r := by
        by_contra hlt
        have h0 : r.toNNReal = 0 := Real.toNNReal_of_nonpos (not_le.mp hlt).le
        exact not_lt.mpr (h0 ▸ (by positivity : (0 : ℝ≥0) ≤ t₀)) h.1
      exact (hr ⟨hr0, (Real.coe_toNNReal r hr0) ▸ NNReal.coe_le_coe.mpr h.2⟩).1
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

/-- If two admissible strategies `(π, c)` and `(π', c')` agree Lebesgue-a.e. on `[0, T]`, then
their coalition wealth processes starting from `(t₀, x)` are `P`-indistinguishable. -/
theorem wealthProcess_indist_of_ae_eq {N : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (mkt : MarketParams) {π c π' c' : Fin N → ℝ≥0 → ℝ}
    (hadm : IsAdmissibleStrategy N mkt.T π c) (hadm' : IsAdmissibleStrategy N mkt.T π' c')
    (hae : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (mkt.T : ℝ))), ∀ i : Fin N,
      π i s.toNNReal = π' i s.toNNReal ∧ c i s.toNNReal = c' i s.toNNReal)
    (t₀ : ℝ≥0) (x : ℝ) :
    wealthProcess hW mkt π c t₀ x ≡ᵐ[P] wealthProcess hW mkt π' c' t₀ x := by
  have hae_vol : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) → ∀ i : Fin N,
      π i r.toNNReal = π' i r.toNNReal ∧ c i r.toNNReal = c' i r.toNNReal :=
    (ae_restrict_iff' measurableSet_Icc).mp hae
  have hdrift_eq : ∀ s : ℝ≥0,
      (∫ r in (0 : ℝ)..(s : ℝ), shiftedDriftRate mkt π c t₀ r.toNNReal) =
        ∫ r in (0 : ℝ)..(s : ℝ), shiftedDriftRate mkt π' c' t₀ r.toNNReal := by
    intro s
    refine intervalIntegral.integral_congr_ae (hae_vol.mono fun r hr _ ↦ ?_)
    dsimp only [shiftedDriftRate]
    split_ifs with h
    · have hr0 : 0 ≤ r := by
        by_contra hlt
        have h0 : r.toNNReal = 0 := Real.toNNReal_of_nonpos (not_le.mp hlt).le
        exact not_lt.mpr (h0 ▸ (by positivity : (0 : ℝ≥0) ≤ t₀)) h.1
      have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) :=
        ⟨hr0, (Real.coe_toNNReal r hr0) ▸ NNReal.coe_le_coe.mpr h.2⟩
      have hri := hr hrI
      simp only [portfolioDrift]
      rw [Finset.sum_congr rfl fun i _ ↦ (hri i).1,
        Finset.sum_congr rfl fun i _ ↦ (hri i).2]
    · rfl
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  let H' : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π' t₀
  obtain ⟨_, _, _, _, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  have hH'_pred : IsStronglyPredictable ℱ H' :=
    isStronglyPredictable_shiftedVolatilityProcess (Ω := Ω) ℱ mkt hadm' t₀
  have hae_nn : ∀ᵐ u ∂nnvolume, u ≤ mkt.T → ∀ i : Fin N,
      π i u = π' i u ∧ c i u = c' i u := ae_nnvolume_of_ae_restrict_Icc hae
  have hH_ae : ∀ᵐ u ∂nnvolume, ∀ ω : Ω, H u ω = H' u ω := by
    filter_upwards [hae_nn] with u hu ω
    dsimp only [H, H', shiftedVolatilityProcess]
    split_ifs with h
    · simp only [portfolioVolatility]
      rw [Finset.sum_congr rfl fun i _ ↦ (hu h.2 i).1]
    · rfl
  have hQ_eq : ∀ (u : ℝ≥0) (ω : Ω), itoQuadVar H u ω = itoQuadVar H' u ω := by
    intro u ω
    rw [itoQuadVar_apply, itoQuadVar_apply]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    exact hH_ae.mono fun r hr _ ↦ by rw [hr ω]
  have hI_eq : hW.localItoIntegral H ≡ᵐ[P] hW.localItoIntegral H' :=
    hW.localItoIntegral_congr_indist hc hH_bi.locallyBrownianIntegrable hH'_pred fun T ↦
      .of_forall fun ω ↦ ae_mono Measure.restrict_le_self (hH_ae.mono fun u hu ↦ hu ω)
  filter_upwards [hI_eq] with ω hω s
  unfold wealthProcess
  rw [hdrift_eq s, hW.stochasticExp_apply, hW.stochasticExp_apply, hω s, hQ_eq s ω]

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
  obtain ⟨K, hK0, _, _, hH_bi⟩ :=
    exists_bound_and_brownianIntegrable_shiftedVolatility (ℱ := ℱ) (P := P) mkt hadm t₀
  obtain ⟨K₀, hK₀0, hK₀⟩ := exists_bound_portfolio_coeffs mkt hadm
  have hK₀_all : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
      |portfolioDrift mkt π c r.toNNReal| ≤ K₀ ∧
      |portfolioVolatility mkt π r.toNNReal| ≤ K₀ :=
    (ae_restrict_iff' measurableSet_Icc).mp hK₀
  let H : ℝ≥0 → Ω → ℝ := shiftedVolatilityProcess mkt π t₀
  let p : ℝ := 1 - pref.gamma
  have hb_int : IntervalIntegrable (fun r : ℝ ↦ portfolioDrift mkt π c r.toNNReal)
      volume (t₀ : ℝ) (s : ℝ) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀))
      ((measurable_portfolioDrift mkt hadm).comp
        continuous_real_toNNReal.measurable).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hK₀_all] with r hr hKr
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
    exact (hKr ⟨t₀.coe_nonneg.trans hr.1.le, hr.2.trans (NNReal.coe_le_coe.mpr hsT)⟩).1
  have hσ2_int : IntervalIntegrable (fun r : ℝ ↦ (portfolioVolatility mkt π r.toNNReal) ^ 2)
      volume (t₀ : ℝ) (s : ℝ) := by
    refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀ ^ 2))
      (((measurable_portfolioVolatility mkt hadm).comp
        continuous_real_toNNReal.measurable).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hK₀_all] with r hr hKr
    rw [uIoc_of_le (NNReal.coe_le_coe.mpr hts)] at hr
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg hK₀0]
      exact (hKr ⟨t₀.coe_nonneg.trans hr.1.le, hr.2.trans (NNReal.coe_le_coe.mpr hsT)⟩).2)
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
      refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := K₀ ^ 2))
        ((Measurable.ite
          (((measurableSet_Ioi (a := t₀)).inter (measurableSet_Iic (a := mkt.T))).preimage
            continuous_real_toNNReal.measurable)
          ((measurable_portfolioVolatility mkt hadm).comp continuous_real_toNNReal.measurable)
          measurable_const).pow_const 2).aestronglyMeasurable
        (ae_restrict_of_ae (hK₀_all.mono fun r hr ↦ ?_))
      dsimp only [H, shiftedVolatilityProcess]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      split_ifs with h
      · have hr0 : 0 ≤ r := by
          by_contra hlt
          have h0 : r.toNNReal = 0 := Real.toNNReal_of_nonpos (not_le.mp hlt).le
          exact not_lt.mpr (h0 ▸ (by positivity : (0 : ℝ≥0) ≤ t₀)) h.1
        have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) :=
          ⟨hr0, (Real.coe_toNNReal r hr0) ▸ NNReal.coe_le_coe.mpr h.2⟩
        exact sq_le_sq.mpr (by rw [abs_of_nonneg hK₀0]; exact (hr hrI).2)
      · rw [sq, mul_zero]; exact sq_nonneg K₀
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
