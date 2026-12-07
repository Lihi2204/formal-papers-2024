module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanxiao Wang, Chao Zhou, "Dynamic Coalition
   Portfolio Selection with Recursive Utility", arXiv:2402.04895 (v1),
   https://arxiv.org/abs/2402.04895. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2402_04895.TimeInconsistency
public import Papers.arxiv_2402_04895.HamiltonianVerification

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Qualitative Properties, Model Comparisons, and Concrete Regimes (`Section 5`)

This module formalizes Section 5 of Hanxiao Wang and Chao Zhou,
*Dynamic Coalition Portfolio Selection with Recursive Utility* (`arXiv:2402.04895v1`):

1. **Monotonicity of equilibrium consumption in discount rates (`Section 5.1`, `Proposition 5.1`,
   Proposition 5.1)**:
   `equilibrium_consumption_monotone`, `equilibrium_consumption_strict_monotone`, and
   `equilibrium_consumption_monotone_of_assumptionA1` show that for $\rho_{i_0} \le \rho_{j_0}$:
   - $\bar c_{i_0}(t) \ge \bar c_{j_0}(t)$ when $\gamma \in (0, 1 - \alpha]$ (strict on $[0, T)$
     when $\rho_{i_0} < \rho_{j_0}$ and $\gamma < 1 - \alpha$), and
   - $\bar c_{i_0}(t) \le \bar c_{j_0}(t)$ when $\gamma \in [1 - \alpha, 1)$ (strict on $[0, T)$
     when $\rho_{i_0} < \rho_{j_0}$ and $\gamma > 1 - \alpha$).
2. **Comparison with the one-agent model (Section 5.2, eqs. (5.1)–(5.2))**:
   `oneAgentParams`, `oneAgentLitOdeRhs` (literal printed eq. `(5.2)`), `oneAgentOdeRhs` (exact
   $N = 1$ reduction of `equilibriumOdeRhs`), `IsOneAgentOdeSol`, `oneAgentOptimalPi`,
   `oneAgentOptimalC`, `oneAgentOptimalC_eq_equilibriumConsPolicy`,
   `oneAgentOde_iff_equilibriumOde`, `exists_unique_isOneAgentOdeSol`,
   `oneAgent_consumption_monotone`, and
   `oneAgent_consumption_monotone_of_params` proving $c_{i_0}^*(t) \le c_{j_0}^*(t)$ for all
   $\gamma \in (0, 1)$ in the one-agent problem.
3. **Comparison with the CRRA model (Section 5.3, eq. (5.4))**:
   `crra_equilibrium_consumption_homogeneous` proving that when $\gamma = 1 - \alpha$,
   $\bar c_i(t) = (\sum_j \theta_j(t))^{1/(\alpha-1)}$ is independent of $i$,
   `recursive_equilibrium_consumption_heterogeneous` proving $\bar c_i(t) \ne \bar c_j(t)$ when
   $\gamma \ne 1 - \alpha$ and $\rho_i \ne \rho_j$, and marginal benefit partial derivatives
   `reducedGenerator_hasDerivAt_c`, `reducedHamiltonian_hasDerivAt_c`, and
   `reducedHamiltonian_hasDerivAt_c_crra` (lines 1038–1074).
4. **Concrete parameter regimes (`Section 5.4`, lines 1091–1143) and counterexamples**:
   `section5Regime1Market` / `section5Regime1Coalition` ($\gamma = 0.1 < 1 - \alpha = 0.7$) and
   `section5Regime2Market` / `section5Regime2Coalition` ($\gamma = 0.8 > 1 - \alpha = 0.75$),
   witnessing joint satisfiability of `SatisfiesAssumptionA1`, `Theorem 4.4`, `Theorem 4.5`,
   `Corollary 4.6`, and `Proposition 5.1`, together with compiling counterexamples for the four
   printed discrepancies in Sections 2, 3, 4.2/Appendix C, and 5.2 (see
   `README.md#formalization-notes`).

## Main declarations

* `Papers.«arxiv-2402.04895».equilibrium_consumption_monotone`,
  `Papers.«arxiv-2402.04895».equilibrium_consumption_strict_monotone`,
  `Papers.«arxiv-2402.04895».equilibrium_consumption_monotone_of_assumptionA1`.
* `Papers.«arxiv-2402.04895».oneAgentParams`, `Papers.«arxiv-2402.04895».oneAgentLitOdeRhs`,
  `Papers.«arxiv-2402.04895».oneAgentOdeRhs`, `Papers.«arxiv-2402.04895».IsOneAgentOdeSol`,
  `Papers.«arxiv-2402.04895».oneAgentOptimalPi`, `Papers.«arxiv-2402.04895».oneAgentOptimalC`,
  `Papers.«arxiv-2402.04895».oneAgentOptimalC_eq_equilibriumConsPolicy`,
  `Papers.«arxiv-2402.04895».oneAgentOde_iff_equilibriumOde`,
  `Papers.«arxiv-2402.04895».exists_unique_isOneAgentOdeSol`,
  `Papers.«arxiv-2402.04895».oneAgent_consumption_monotone`,
  `Papers.«arxiv-2402.04895».oneAgent_consumption_monotone_of_params`.
* `Papers.«arxiv-2402.04895».crra_equilibrium_consumption_homogeneous`,
  `Papers.«arxiv-2402.04895».recursive_equilibrium_consumption_heterogeneous`,
  `Papers.«arxiv-2402.04895».reducedGenerator_hasDerivAt_c`,
  `Papers.«arxiv-2402.04895».reducedHamiltonian_hasDerivAt_c`,
  `Papers.«arxiv-2402.04895».reducedHamiltonian_hasDerivAt_c_crra`.
* `Papers.«arxiv-2402.04895».section5Regime1Market`,
  `Papers.«arxiv-2402.04895».section5Regime1Coalition`,
  `Papers.«arxiv-2402.04895».section5Regime1_witness`,
  `Papers.«arxiv-2402.04895».section5Regime2Market`,
  `Papers.«arxiv-2402.04895».section5Regime2Coalition`,
  `Papers.«arxiv-2402.04895».section5Regime2_witness`,
  `Papers.«arxiv-2402.04895».errata_section2_asau_crra_exponent_counterexample`,
  `Papers.«arxiv-2402.04895».errata_section3_bernoulli_drift_counterexample`,
  `Papers.«arxiv-2402.04895».errata_section4_assumptionA1_lower_bound_counterexample`,
  `Papers.«arxiv-2402.04895».errata_section5_one_agent_ode_exponent_counterexample`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 5):
  * `Proposition 5.1`: `equilibrium_consumption_monotone`,
    `equilibrium_consumption_strict_monotone`, `equilibrium_consumption_monotone_of_assumptionA1`.
  * Section 5.2 (eq. (5.1), eq. (5.2)): `IsOneAgentOdeSol`, `oneAgentOptimalC`,
    `oneAgentOptimalC_eq_equilibriumConsPolicy`, `oneAgent_consumption_monotone`.
  * Section 5.3 (eq. (5.4), lines 1038–1074):
    `crra_equilibrium_consumption_homogeneous`, `recursive_equilibrium_consumption_heterogeneous`,
    `reducedHamiltonian_hasDerivAt_c`, `reducedHamiltonian_hasDerivAt_c_crra`.
  * Section 5.4 (lines 1091–1143): `section5Regime1_witness`, `section5Regime2_witness`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-! ### 1. Monotonicity of Equilibrium Consumption (`Section 5.1`, `Proposition 5.1`) -/

/-- **Monotonicity of equilibrium consumption (`Proposition 5.1`)**:
for any positive solution `θ` of eq. (4.11) on `[0, T]` and any `i₀, j₀` with
`ρ_{i₀} ≤ ρ_{j₀}`, for all `t ∈ [0, T]`:
- if `γ ≤ 1 - α`, then `c̄_{j₀}(t) ≤ c̄_{i₀}(t)`, and
- if `1 - α ≤ γ`, then `c̄_{i₀}(t) ≤ c̄_{j₀}(t)`. -/
theorem equilibrium_consumption_monotone {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ)
    {i₀ j₀ : Fin N} (hρ : pref.rho i₀ ≤ pref.rho j₀) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) (mkt.T : ℝ)) :
    (pref.gamma ≤ 1 - pref.alpha →
      equilibriumConsPolicy pref (θ t) j₀ ≤ equilibriumConsPolicy pref (θ t) i₀) ∧
    (1 - pref.alpha ≤ pref.gamma →
      equilibriumConsPolicy pref (θ t) i₀ ≤ equilibriumConsPolicy pref (θ t) j₀) := by
  have hθ_le : θ t j₀ ≤ θ t i₀ := equilibriumOde_antitone_rho hθ hρ ht
  have hθj_pos : 0 < θ t j₀ := hθ.2.2.1 t ht j₀
  have hS_pos : 0 < ∑ k : Fin N, θ t k :=
    Finset.sum_pos (fun k _ ↦ hθ.2.2.1 t ht k) ⟨i₀, Finset.mem_univ i₀⟩
  have hpref_nonneg : 0 ≤ (∑ k : Fin N, θ t k) ^ (1 / (pref.alpha - 1)) :=
    Real.rpow_nonneg hS_pos.le _
  have hden_pos : 0 < (1 - pref.alpha) * (1 - pref.gamma) :=
    mul_pos pref.one_sub_alpha_pos pref.one_sub_gamma_pos
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hexp_nonneg : 0 ≤ pref.consumptionExp := div_nonneg (by linarith) hden_pos.le
    rw [equilibriumConsPolicy_def, equilibriumConsPolicy_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hθj_pos.le hθ_le hexp_nonneg) hpref_nonneg
  · have hexp_nonpos : pref.consumptionExp ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hden_pos.le
    rw [equilibriumConsPolicy_def, equilibriumConsPolicy_def]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hθj_pos hθ_le hexp_nonpos) hpref_nonneg

/-- Strict monotonicity of equilibrium consumption on `[0, T)` when `ρ_{i₀} < ρ_{j₀}` and
`γ ≠ 1 - α`. -/
theorem equilibrium_consumption_strict_monotone {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ)
    {i₀ j₀ : Fin N} (hρ : pref.rho i₀ < pref.rho j₀) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t < (mkt.T : ℝ)) :
    (pref.gamma < 1 - pref.alpha →
      equilibriumConsPolicy pref (θ t) j₀ < equilibriumConsPolicy pref (θ t) i₀) ∧
    (1 - pref.alpha < pref.gamma →
      equilibriumConsPolicy pref (θ t) i₀ < equilibriumConsPolicy pref (θ t) j₀) := by
  have ht : t ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨ht0, htT.le⟩
  have hθ_lt : θ t j₀ < θ t i₀ := equilibriumOde_strict_antitone_rho hθ hρ ht0 htT
  have hθj_pos : 0 < θ t j₀ := hθ.2.2.1 t ht j₀
  have hS_pos : 0 < ∑ k : Fin N, θ t k :=
    Finset.sum_pos (fun k _ ↦ hθ.2.2.1 t ht k) ⟨i₀, Finset.mem_univ i₀⟩
  have hpref_pos : 0 < (∑ k : Fin N, θ t k) ^ (1 / (pref.alpha - 1)) :=
    Real.rpow_pos_of_pos hS_pos _
  have hden_pos : 0 < (1 - pref.alpha) * (1 - pref.gamma) :=
    mul_pos pref.one_sub_alpha_pos pref.one_sub_gamma_pos
  refine ⟨fun hγ ↦ ?_, fun hγ ↦ ?_⟩
  · have hexp_pos : 0 < pref.consumptionExp := div_pos (by linarith) hden_pos
    rw [equilibriumConsPolicy_def, equilibriumConsPolicy_def]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow hθj_pos.le hθ_lt hexp_pos) hpref_pos
  · have hexp_neg : pref.consumptionExp < 0 := div_neg_of_neg_of_pos (by linarith) hden_pos
    rw [equilibriumConsPolicy_def, equilibriumConsPolicy_def]
    exact mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg hθj_pos hθ_lt hexp_neg) hpref_pos

/-- **Proposition 5.1 under `(A1)`**: under `SatisfiesAssumptionA1`,
the unique positive solution `θ` of eq. (4.11) yields equilibrium consumption strategies
satisfying `c̄_{i₀}(t) ≥ c̄_{j₀}(t)` for `γ ∈ (0, 1 - α]` and `c̄_{i₀}(t) ≤ c̄_{j₀}(t)` for
`γ ∈ [1 - α, 1)` whenever `ρ_{i₀} ≤ ρ_{j₀}`. -/
theorem equilibrium_consumption_monotone_of_assumptionA1 {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (hA1 : SatisfiesAssumptionA1 mkt pref)
    {i₀ j₀ : Fin N} (hρ : pref.rho i₀ ≤ pref.rho j₀) :
    ∃ θ : ℝ → Fin N → ℝ,
      IsEquilibriumOdeSol mkt pref 0 θ ∧
      ∀ t ∈ Icc (0 : ℝ) (mkt.T : ℝ),
        (pref.gamma ≤ 1 - pref.alpha →
          equilibriumC mkt pref θ j₀ t.toNNReal ≤ equilibriumC mkt pref θ i₀ t.toNNReal) ∧
        (1 - pref.alpha ≤ pref.gamma →
          equilibriumC mkt pref θ i₀ t.toNNReal ≤ equilibriumC mkt pref θ j₀ t.toNNReal) := by
  obtain ⟨θ, hθ, _⟩ := equilibrium_ode_well_posedness hN mkt pref hA1
  refine ⟨θ, hθ, fun t ht ↦ ?_⟩
  have htT : t.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr ht.2
  have htcoe : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.1
  rw [equilibriumC_def, equilibriumC_def]
  simp only [htT, ↓reduceIte, htcoe]
  exact equilibrium_consumption_monotone mkt pref hθ hρ ht

/-! ### 2. Comparison with One-Agent Model (Section 5.2, eqs. (5.1)–(5.2)) -/

/-- One-agent coalition preference parameters (`N = 1`) with discount rate `ρ`. -/
@[expose, nolint defsWithUnderscore]
def oneAgentParams (γ α ρ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    CoalitionParams 1 where
  gamma := γ
  gamma_pos := hγ0
  gamma_lt_one := hγ1
  alpha := α
  alpha_pos := hα0
  alpha_lt_one := hα1
  rho := fun _ ↦ ρ

/-- Literal right-hand side printed in eq. (5.2) (lines 955–958) with exponent
`-α / ((1 - γ)(1 - α))`. -/
@[expose, nolint defsWithUnderscore]
def oneAgentLitOdeRhs (mkt : MarketParams) (γ α ρ y : ℝ) : ℝ :=
  -((1 - γ) * y * (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * γ * mkt.sigma ^ 2)) -
    (1 - γ) * ρ * α⁻¹ * y +
    (α⁻¹ - 1) * (1 - γ) * y ^ (-α / ((1 - γ) * (1 - α))))

/-- Exact right-hand side of the one-agent recursive HJB ODE (`Section 5.2`, `N = 1` specialization
of eq. (4.11)) with exponent `1 - α / ((1 - γ)(1 - α))`. -/
@[expose, nolint defsWithUnderscore]
def oneAgentOdeRhs (mkt : MarketParams) (γ α ρ y : ℝ) : ℝ :=
  -((1 - γ) * y * (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * γ * mkt.sigma ^ 2)) -
    (1 - γ) * ρ * α⁻¹ * y +
    (α⁻¹ - 1) * (1 - γ) * y ^ (1 - α / ((1 - γ) * (1 - α))))

/-- Positive differentiable solution predicate for the one-agent HJB ODE (`Section 5.2`,
`N = 1` reduction of eq. (4.11)) on `[0, T]` with `θ(T) = 1`. -/
@[expose, nolint defsWithUnderscore]
def IsOneAgentOdeSol (mkt : MarketParams) (γ α ρ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Icc (0 : ℝ) (mkt.T : ℝ)) ∧
    y (mkt.T : ℝ) = 1 ∧
    (∀ t ∈ Icc (0 : ℝ) (mkt.T : ℝ), 0 < y t) ∧
    ∀ t ∈ Icc (0 : ℝ) (mkt.T : ℝ), HasDerivAt y (oneAgentOdeRhs mkt γ α ρ (y t)) t

/-- One-agent optimal portfolio weight `π^*(t) = (μ - ν) / (γ σ^2)` (eq. (5.1), line 949). -/
@[expose, nolint defsWithUnderscore]
def oneAgentOptimalPi (mkt : MarketParams) (γ : ℝ) : ℝ :=
  (mkt.mu - mkt.nu) / (γ * mkt.sigma ^ 2)

/-- One-agent optimal consumption rate `c^*(t) = θ(t)^{-α / ((1 - α)(1 - γ))}`
(eq. (5.1), line 949). -/
@[expose, nolint defsWithUnderscore]
def oneAgentOptimalC (γ α y : ℝ) : ℝ :=
  y ^ (-α / ((1 - α) * (1 - γ)))

/-- Equivalence of one-agent consumption `oneAgentOptimalC` (eq. (5.1)) and `N = 1`
`equilibriumConsPolicy` (eq. (4.10)). -/
theorem oneAgentOptimalC_eq_equilibriumConsPolicy {γ α ρ y : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    oneAgentOptimalC γ α y =
      equilibriumConsPolicy (oneAgentParams γ α ρ hγ0 hγ1 hα0 hα1) (fun _ ↦ y) 0 := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  rw [equilibriumConsPolicy_def, CoalitionParams.consumptionExp_def]
  dsimp only [oneAgentOptimalC, oneAgentParams]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  rw [← Real.rpow_add hy]
  congr 1
  field_simp
  ring

/-- Exact algebraic identification of `oneAgentOdeRhs` with the `N = 1` specialization of
`equilibriumOdeRhs` (eq. (4.11)). -/
theorem oneAgentOdeRhs_eq_equilibriumOdeRhs (mkt : MarketParams) {γ α ρ y : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hy : 0 < y) :
    oneAgentOdeRhs mkt γ α ρ y =
      equilibriumOdeRhs mkt (oneAgentParams γ α ρ hγ0 hγ1 hα0 hα1) (fun _ ↦ y) 0 := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  have hαm1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα1.ne
  have h1γ : 1 - γ ≠ 0 := (sub_pos.mpr hγ1).ne'
  let pref := oneAgentParams γ α ρ hγ0 hγ1 hα0 hα1
  have hexp1 : 1 + (1 / (α - 1) + pref.consumptionExp) =
      1 - α / ((1 - γ) * (1 - α)) := by
    rw [CoalitionParams.consumptionExp_def]
    dsimp only [pref, oneAgentParams]
    field_simp
    ring
  have hexp2 : pref.consumptionExp + α / (α - 1) = 1 - α / ((1 - γ) * (1 - α)) := by
    rw [CoalitionParams.consumptionExp_def]
    dsimp only [pref, oneAgentParams]
    field_simp
    ring
  rw [equilibriumOdeRhs_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change oneAgentOdeRhs mkt γ α ρ y =
    -((1 - γ) * y *
        (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * γ * mkt.sigma ^ 2) -
          y ^ (1 / (α - 1)) * y ^ pref.consumptionExp) -
      (1 - γ) * ρ * α⁻¹ * y +
      α⁻¹ * (1 - γ) * y ^ pref.consumptionExp * y ^ (α / (α - 1)))
  have hmul1 : y * (y ^ (1 / (α - 1)) * y ^ pref.consumptionExp) =
      y ^ (1 - α / ((1 - γ) * (1 - α))) := by
    calc y * (y ^ (1 / (α - 1)) * y ^ pref.consumptionExp)
        = y ^ (1 : ℝ) * y ^ (1 / (α - 1) + pref.consumptionExp) := by
          rw [Real.rpow_one, Real.rpow_add hy]
      _ = y ^ (1 + (1 / (α - 1) + pref.consumptionExp)) := (Real.rpow_add hy _ _).symm
      _ = y ^ (1 - α / ((1 - γ) * (1 - α))) := by rw [hexp1]
  have hmul2 : y ^ pref.consumptionExp * y ^ (α / (α - 1)) =
      y ^ (1 - α / ((1 - γ) * (1 - α))) := by
    rw [← Real.rpow_add hy, hexp2]
  have hrewrite1 :
      (1 - γ) * y *
          (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * γ * mkt.sigma ^ 2) -
            y ^ (1 / (α - 1)) * y ^ pref.consumptionExp) =
        (1 - γ) * y * (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * γ * mkt.sigma ^ 2)) -
          (1 - γ) * (y * (y ^ (1 / (α - 1)) * y ^ pref.consumptionExp)) := by
    ring
  have hrewrite2 :
      α⁻¹ * (1 - γ) * y ^ pref.consumptionExp * y ^ (α / (α - 1)) =
        α⁻¹ * (1 - γ) * (y ^ pref.consumptionExp * y ^ (α / (α - 1))) := by
    ring
  rw [hrewrite1, hrewrite2, hmul1, hmul2]
  unfold oneAgentOdeRhs
  ring

/-- Equivalence between `IsOneAgentOdeSol` and the `N = 1` specialization of
`IsEquilibriumOdeSol`. -/
theorem oneAgentOde_iff_equilibriumOde (mkt : MarketParams) {γ α ρ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) (y : ℝ → ℝ) :
    IsOneAgentOdeSol mkt γ α ρ y ↔
      IsEquilibriumOdeSol mkt (oneAgentParams γ α ρ hγ0 hγ1 hα0 hα1) 0 (fun t _ ↦ y t) := by
  let pref := oneAgentParams γ α ρ hγ0 hγ1 hα0 hα1
  constructor
  · rintro ⟨hy_cont, hy_T, hy_pos, hy_deriv⟩
    refine ⟨(continuous_pi fun _ ↦ continuous_id).comp_continuousOn hy_cont,
      by ext i; exact hy_T, fun s hs _ ↦ hy_pos s hs, fun s hs ↦ ?_⟩
    have hd_pi : HasDerivAt (fun t (_ : Fin 1) ↦ y t)
        (fun _ ↦ oneAgentOdeRhs mkt γ α ρ (y s)) s :=
      (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)).hasFDerivAt
        |>.comp_hasDerivAt s (hy_deriv s hs)
    refine hd_pi.congr_deriv ?_
    ext i
    fin_cases i
    exact oneAgentOdeRhs_eq_equilibriumOdeRhs mkt hγ0 hγ1 hα0 hα1 (hy_pos s hs)
  · rintro ⟨hθ_cont, hθ_T, hθ_pos, hθ_deriv⟩
    refine ⟨((continuous_apply (0 : Fin 1)).comp_continuousOn hθ_cont),
      congr_fun hθ_T 0, fun s hs ↦ hθ_pos s hs 0, fun s hs ↦ ?_⟩
    have hd_coord : HasDerivAt y (equilibriumOdeRhs mkt pref (fun _ ↦ y s) 0) s :=
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0).hasFDerivAt
        |>.comp_hasDerivAt s (hθ_deriv s hs)
    refine hd_coord.congr_deriv ?_
    exact (oneAgentOdeRhs_eq_equilibriumOdeRhs mkt hγ0 hγ1 hα0 hα1 (hθ_pos s hs 0)).symm

/-- Global existence and uniqueness of a positive solution to `IsOneAgentOdeSol`. -/
theorem exists_unique_isOneAgentOdeSol (mkt : MarketParams) {γ α ρ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ y : ℝ → ℝ,
      IsOneAgentOdeSol mkt γ α ρ y ∧
      ∀ y' : ℝ → ℝ, IsOneAgentOdeSol mkt γ α ρ y' → EqOn y' y (Icc (0 : ℝ) (mkt.T : ℝ)) := by
  let pref := oneAgentParams γ α ρ hγ0 hγ1 hα0 hα1
  obtain ⟨θ, hθ, huniq⟩ := equilibrium_ode_well_posedness_general (by omega : 0 < 1) mkt pref
  let y : ℝ → ℝ := fun t ↦ θ t 0
  have hθ_eq : (fun t (_ : Fin 1) ↦ y t) = θ := by
    ext t i
    fin_cases i
    rfl
  have hy_sol : IsOneAgentOdeSol mkt γ α ρ y :=
    (oneAgentOde_iff_equilibriumOde mkt hγ0 hγ1 hα0 hα1 y).mpr (by rwa [hθ_eq])
  refine ⟨y, hy_sol, fun y' hy' s hs ↦ ?_⟩
  have hθ' := (oneAgentOde_iff_equilibriumOde mkt hγ0 hγ1 hα0 hα1 y').mp hy'
  exact congr_fun (huniq (fun t _ ↦ y' t) hθ' hs) 0

/-- Helper backward differential inequality on `[a, b]`. -/
private lemma backward_nonpos_of_deriv_ge {a b C : ℝ}
    {u : ℝ → ℝ} (hu_cont : ContinuousOn u (Icc a b))
    (hu_diff : DifferentiableOn ℝ u (Ioo a b))
    (hu_deriv : ∀ s ∈ Ioo a b, 0 ≤ u s → -(C * u s) ≤ deriv u s)
    (hu_b : u b ≤ 0) :
    ∀ s ∈ Icc a b, u s ≤ 0 := by
  intro s₀ hs₀
  by_contra hpos
  push Not at hpos
  have hs₀_lt_b : s₀ < b := lt_of_le_of_ne hs₀.2 fun heq ↦ by linarith [heq ▸ hpos]
  let Z : Set ℝ := {r ∈ Icc s₀ b | u r ≤ 0}
  have hZ_closed : IsClosed Z :=
    (hu_cont.mono (Icc_subset_Icc_left hs₀.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Iic
  have hZ_comp : IsCompact Z := isCompact_Icc.of_isClosed_subset hZ_closed fun _ h ↦ h.1
  have hZ_ne : Z.Nonempty := ⟨b, right_mem_Icc.mpr hs₀.2, hu_b⟩
  obtain ⟨τ, hτZ, hτ_min⟩ := hZ_comp.exists_isMinOn hZ_ne continuousOn_id
  have hτ_gt_s₀ : s₀ < τ := lt_of_le_of_ne hτZ.1.1 fun heq ↦ by linarith [heq ▸ hτZ.2]
  have hu_pos_on : ∀ r ∈ Ico s₀ τ, 0 < u r := by
    intro r hr
    by_contra hle
    push Not at hle
    exact not_lt.mpr (hτ_min ⟨⟨hr.1, hr.2.le.trans hτZ.1.2⟩, hle⟩) hr.2
  have hu_τ_zero : u τ = 0 := by
    refine le_antisymm hτZ.2 ?_
    have hlim : Tendsto u (nhdsWithin τ (Ico s₀ τ)) (nhds (u τ)) :=
      (hu_cont τ ⟨hs₀.1.trans hτZ.1.1, hτZ.1.2⟩).mono_left
        (nhdsWithin_mono τ fun r hr ↦ ⟨hs₀.1.trans hr.1, hr.2.le.trans hτZ.1.2⟩)
    have hnhds : (nhdsWithin τ (Ico s₀ τ)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by
        rw [closure_Ico hτ_gt_s₀.ne]
        exact right_mem_Icc.mpr hτ_gt_s₀.le)
    exact ge_of_tendsto (f := u) (b := (0 : ℝ)) hlim
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hu_pos_on r hr).le)
  let Φ : ℝ → ℝ := fun r ↦ Real.exp (C * r) * u r
  have hΦ_cont : ContinuousOn Φ (Icc s₀ τ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hu_cont.mono (Icc_subset_Icc hs₀.1 hτZ.1.2))
  have hΦ_diff : DifferentiableOn ℝ Φ (Ioo s₀ τ) :=
    ((Real.differentiable_exp.comp
      (differentiable_const C |>.mul differentiable_id)).differentiableOn).mul
      (hu_diff.mono (Ioo_subset_Ioo hs₀.1 hτZ.1.2))
  have hΦ_deriv_nonneg : ∀ r ∈ Ioo s₀ τ, 0 ≤ deriv Φ r := by
    intro r hr
    have hr_ioo : r ∈ Ioo a b := ⟨hs₀.1.trans_lt hr.1, hr.2.trans_le hτZ.1.2⟩
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (C * x)) (C * Real.exp (C * r)) r := by
      have h1 : HasDerivAt (fun x : ℝ ↦ C * x) C r := by
        simpa using (hasDerivAt_id r).const_mul C
      convert h1.exp using 1
      ring
    have hd_u : HasDerivAt u (deriv u r) r :=
      ((hu_diff r hr_ioo).differentiableAt (Ioo_mem_nhds hr_ioo.1 hr_ioo.2)).hasDerivAt
    have hd_Φ : HasDerivAt Φ (C * Real.exp (C * r) * u r + Real.exp (C * r) * deriv u r) r :=
      hd_exp.mul hd_u
    rw [hd_Φ.deriv]
    have h1 : 0 ≤ C * u r + deriv u r :=
      by linarith [hu_deriv r hr_ioo (hu_pos_on r ⟨hr.1.le, hr.2⟩).le]
    calc 0 ≤ Real.exp (C * r) * (C * u r + deriv u r) := mul_nonneg (Real.exp_pos _).le h1
      _ = C * Real.exp (C * r) * u r + Real.exp (C * r) * deriv u r := by ring
  have hΦ_mono : MonotoneOn Φ (Icc s₀ τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ τ) hΦ_cont ?_ ?_
    · rw [interior_Icc]
      exact hΦ_diff
    · intro r hr
      rw [interior_Icc] at hr
      exact hΦ_deriv_nonneg r hr
  have hΦ_le := hΦ_mono (left_mem_Icc.mpr hτ_gt_s₀.le) (right_mem_Icc.mpr hτ_gt_s₀.le) hτ_gt_s₀.le
  dsimp only [Φ] at hΦ_le
  rw [hu_τ_zero, mul_zero] at hΦ_le
  exact not_lt.mpr hΦ_le (mul_pos (Real.exp_pos _) hpos)

/-- **One-agent consumption monotonicity (`Section 5.2`, lines 963–966)**: in the one-agent
problem, for any `ρ₁ ≤ ρ₂` and ALL `γ ∈ (0, 1)`, the value functions satisfy `y₂(t) ≤ y₁(t)` and
the optimal consumption strategies satisfy `c₁^*(t) ≤ c₂^*(t)` for all `t ∈ [0, T]`, in contrast to
the multi-agent reversal when `γ ∈ (0, 1 - α)`. -/
theorem oneAgent_consumption_monotone (mkt : MarketParams) {γ α ρ₁ ρ₂ : ℝ}
    (_hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ₁ ≤ ρ₂)
    {y₁ y₂ : ℝ → ℝ} (hy₁ : IsOneAgentOdeSol mkt γ α ρ₁ y₁)
    (hy₂ : IsOneAgentOdeSol mkt γ α ρ₂ y₂) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (mkt.T : ℝ)) :
    y₂ t ≤ y₁ t ∧ oneAgentOptimalC γ α (y₁ t) ≤ oneAgentOptimalC γ α (y₂ t) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let p : ℝ := 1 - α / ((1 - γ) * (1 - α))
  have hp_lt_one : p < 1 := by
    dsimp only [p]
    linarith [div_pos hα0 (mul_pos h1γ h1α)]
  let q : ℝ := -α / ((1 - γ) * (1 - α))
  have hq_neg : q < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr hα0) (mul_pos h1γ h1α)
  have hy2_le_y1 : y₂ t ≤ y₁ t := by
    have htT : (0 : ℝ) ≤ (mkt.T : ℝ) := ht.1.trans ht.2
    obtain ⟨δ₁, hδ₁_pos, hδ₁_le⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr htT⟩ hy₁.1
    obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr htT⟩ hy₂.1
    let δ : ℝ := min (y₁ δ₁) (y₂ δ₂)
    have hδ_pos : 0 < δ := lt_min (hy₁.2.2.1 δ₁ hδ₁_pos) (hy₂.2.2.1 δ₂ hδ₂_pos)
    let a₀ : ℝ := (1 - γ) * (mkt.nu + (mkt.mu - mkt.nu) ^ 2 / (2 * γ * mkt.sigma ^ 2) - ρ₂ * α⁻¹)
    let c₀ : ℝ := (α⁻¹ - 1) * (1 - γ)
    have hc₀_nonneg : 0 ≤ c₀ :=
      mul_nonneg (sub_nonneg.mpr ((one_le_inv₀ hα0).mpr hα1.le)) h1γ.le
    let L : ℝ := |a₀| + c₀ * (|p| * δ ^ (p - 1))
    let u : ℝ → ℝ := fun r ↦ y₂ r - y₁ r
    have hu_deriv : ∀ r ∈ Icc (0 : ℝ) (mkt.T : ℝ),
        HasDerivAt u
          (-(a₀ * u r + (1 - γ) * (ρ₁ - ρ₂) * α⁻¹ * y₁ r + c₀ * ((y₂ r) ^ p - (y₁ r) ^ p))) r := by
      intro r hr
      refine ((hy₂.2.2.2 r hr).sub (hy₁.2.2.2 r hr)).congr_deriv ?_
      dsimp only [oneAgentOdeRhs, a₀, c₀, p, u]
      ring
    have hle0 := backward_nonpos_of_deriv_ge (C := L) (hy₂.1.sub hy₁.1)
      (fun r hr ↦ (hu_deriv r (Ioo_subset_Icc_self hr)).differentiableAt.differentiableWithinAt)
      (fun r hr hu_nonneg ↦ ?_)
      (by simp only [Pi.sub_apply, hy₁.2.1, hy₂.2.1, sub_self, le_refl]) t ht
    · have hle0' : y₂ t - y₁ t ≤ 0 := hle0
      linarith
    · have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := Ioo_subset_Icc_self hr
      have hu_nonneg' : 0 ≤ u r := hu_nonneg
      change -(L * u r) ≤ deriv u r
      rw [(hu_deriv r hrI).deriv]
      have hB_nonpos : (1 - γ) * (ρ₁ - ρ₂) * α⁻¹ * y₁ r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos h1γ.le (sub_nonpos.mpr hρ))
            (inv_nonneg.mpr hα0.le))
          (hy₁.2.2.1 r hrI).le
      have hA_le : a₀ * u r ≤ |a₀| * u r :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hu_nonneg'
      have hlip : |(y₂ r) ^ p - (y₁ r) ^ p| ≤ (|p| * δ ^ (p - 1)) * u r := by
        have hderiv : ∀ z ∈ Ici δ,
            HasDerivWithinAt (fun x : ℝ ↦ x ^ p) (p * z ^ (p - 1)) (Ici δ) z :=
          fun z hz ↦ (Real.hasDerivAt_rpow_const (Or.inl (hδ_pos.trans_le hz).ne')).hasDerivWithinAt
        have hbound : ∀ z ∈ Ici δ, ‖p * z ^ (p - 1)‖ ≤ |p| * δ ^ (p - 1) := by
          intro z hz
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (hδ_pos.trans_le hz).le _)]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos hδ_pos hz (by linarith : p - 1 ≤ 0)) (abs_nonneg p)
        have h1 := (convex_Ici δ).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
          ((min_le_left _ _).trans (hδ₁_le hrI)) ((min_le_right _ _).trans (hδ₂_le hrI))
        have h1' : |(y₂ r) ^ p - (y₁ r) ^ p| ≤ |p| * δ ^ (p - 1) * |u r| := h1
        rwa [abs_of_nonneg hu_nonneg'] at h1'
      have hC_le : c₀ * ((y₂ r) ^ p - (y₁ r) ^ p) ≤ c₀ * (|p| * δ ^ (p - 1)) * u r := by
        calc c₀ * ((y₂ r) ^ p - (y₁ r) ^ p)
            ≤ c₀ * |(y₂ r) ^ p - (y₁ r) ^ p| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hc₀_nonneg
          _ ≤ c₀ * ((|p| * δ ^ (p - 1)) * u r) := mul_le_mul_of_nonneg_left hlip hc₀_nonneg
          _ = c₀ * (|p| * δ ^ (p - 1)) * u r := by ring
      dsimp only [L]
      nlinarith
  refine ⟨hy2_le_y1, ?_⟩
  unfold oneAgentOptimalC
  have hexp_eq : -α / ((1 - α) * (1 - γ)) = q := by dsimp [q]; ring
  rw [hexp_eq]
  exact Real.rpow_le_rpow_of_nonpos (hy₂.2.2.1 t ht) hy2_le_y1 hq_neg.le

/-- **Existence-backed one-agent consumption monotonicity (`Section 5.2`, lines 963–966)**:
for any `ρ₁ ≤ ρ₂` and `γ ∈ (0, 1)`, the unique positive solutions `y₁, y₂` of the one-agent HJB ODE
satisfy `y₂(t) ≤ y₁(t)` and `c₁^*(t) ≤ c₂^*(t)` on `[0, T]`. -/
theorem oneAgent_consumption_monotone_of_params (mkt : MarketParams) {γ α ρ₁ ρ₂ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hρ : ρ₁ ≤ ρ₂) :
    ∃ y₁ y₂ : ℝ → ℝ,
      IsOneAgentOdeSol mkt γ α ρ₁ y₁ ∧ IsOneAgentOdeSol mkt γ α ρ₂ y₂ ∧
      ∀ t ∈ Icc (0 : ℝ) (mkt.T : ℝ),
        y₂ t ≤ y₁ t ∧ oneAgentOptimalC γ α (y₁ t) ≤ oneAgentOptimalC γ α (y₂ t) := by
  obtain ⟨y₁, hy₁, _⟩ := exists_unique_isOneAgentOdeSol mkt hγ0 hγ1 hα0 hα1 (ρ := ρ₁)
  obtain ⟨y₂, hy₂, _⟩ := exists_unique_isOneAgentOdeSol mkt hγ0 hγ1 hα0 hα1 (ρ := ρ₂)
  exact ⟨y₁, y₂, hy₁, hy₂,
    fun t ht ↦ oneAgent_consumption_monotone mkt hγ0 hγ1 hα0 hα1 hρ hy₁ hy₂ ht⟩

/-! ### 3. Comparison with CRRA Model (Section 5.3, eq. (5.4)) -/

/-- **CRRA equilibrium consumption homogeneity (`Section 5.3`, eq. (5.4), line 993)**:
when `γ = 1 - α`, `consumptionExp = 0`, so `equilibriumConsPolicy pref y i = (∑_j y_j)^{1/(α-1)}`
is completely independent of `i` (`c̄_i = c̄_j` for all `i, j : Fin N`). -/
theorem crra_equilibrium_consumption_homogeneous {N : ℕ} (pref : CoalitionParams N)
    (hcrra : pref.gamma = 1 - pref.alpha) (y : Fin N → ℝ) (i j : Fin N) :
    equilibriumConsPolicy pref y i = (∑ k : Fin N, y k) ^ (1 / (pref.alpha - 1)) ∧
      equilibriumConsPolicy pref y i = equilibriumConsPolicy pref y j := by
  have hexp : pref.consumptionExp = 0 := by
    rw [CoalitionParams.consumptionExp_def, hcrra]
    simp
  simp only [equilibriumConsPolicy_def, hexp, Real.rpow_zero, mul_one, and_self]

/-- **Recursive utility equilibrium consumption heterogeneity (`Section 5.3`, lines 1003–1008)**:
when `γ ≠ 1 - α` and `ρ_i ≠ ρ_j`, the equilibrium consumption rates satisfy `c̄_i(t) ≠ c̄_j(t)`
for every `t ∈ [0, T)`. -/
theorem recursive_equilibrium_consumption_heterogeneous {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ)
    (hnon_crra : pref.gamma ≠ 1 - pref.alpha) {i j : Fin N} (hρ : pref.rho i ≠ pref.rho j)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t < (mkt.T : ℝ)) :
    equilibriumConsPolicy pref (θ t) i ≠ equilibriumConsPolicy pref (θ t) j := by
  rcases lt_or_gt_of_ne hnon_crra with hlt | hgt
  · rcases lt_or_gt_of_ne hρ with hρ_lt | hρ_gt
    · exact ((equilibrium_consumption_strict_monotone mkt pref hθ hρ_lt ht0 htT).1 hlt).ne'
    · exact ((equilibrium_consumption_strict_monotone mkt pref hθ hρ_gt ht0 htT).1 hlt).ne
  · rcases lt_or_gt_of_ne hρ with hρ_lt | hρ_gt
    · exact ((equilibrium_consumption_strict_monotone mkt pref hθ hρ_lt ht0 htT).2 hgt).ne
    · exact ((equilibrium_consumption_strict_monotone mkt pref hθ hρ_gt ht0 htT).2 hgt).ne'

/-- Marginal benefit partial derivative of the coalition aggregator average
`∂_{c_i} [N⁻¹ ∑_k \tilde g_k(c_k, y_k)] = y_i^{1 - α / (1 - γ)} c_i^{α - 1} / N`
(`Section 5.3`, line 1038). -/
theorem reducedGenerator_hasDerivAt_c {N : ℕ} (pref : CoalitionParams N) (i : Fin N)
    {q y : ℝ} (hq : 0 < q) :
    HasDerivAt (fun c_i : ℝ ↦ (1 / (N : ℝ)) * reducedGenerator pref i c_i y)
      (y ^ (1 - pref.alpha / (1 - pref.gamma)) * q ^ (pref.alpha - 1) / (N : ℝ)) q := by
  have hd_pow : HasDerivAt (fun c_i : ℝ ↦ c_i ^ pref.alpha) (pref.alpha * q ^ (pref.alpha - 1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.ne')
  have hd_inner : HasDerivAt
      (fun c_i : ℝ ↦ (1 / (N : ℝ)) * (pref.alpha⁻¹ * y ^ (1 - pref.alpha / (1 - pref.gamma)) *
        (c_i ^ pref.alpha - pref.rho i * y ^ (pref.alpha / (1 - pref.gamma)))))
      ((1 / (N : ℝ)) * (pref.alpha⁻¹ * y ^ (1 - pref.alpha / (1 - pref.gamma)) *
        (pref.alpha * q ^ (pref.alpha - 1)))) q :=
    ((hd_pow.sub_const _).const_mul _).const_mul _
  have hαne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
  refine hd_inner.congr_deriv ?_
  field_simp

/-- Marginal benefit partial derivative of the reduced Hamiltonian (`Section 5.3`, lines 1046–1050):
`∂_{c_i} \mathbf{H}(y, v, π, c) = -v + y_i^{1 - α / (1 - γ)} c_i^{α - 1} / N`. -/
theorem reducedHamiltonian_hasDerivAt_c {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (y pi c : Fin N → ℝ) (i : Fin N) {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun c_i : ℝ ↦ reducedHamiltonian mkt pref y pi (Function.update c i c_i))
      (-((1 / (N : ℝ)) * ∑ j : Fin N, y j) +
        y i ^ (1 - pref.alpha / (1 - pref.gamma)) * q ^ (pref.alpha - 1) / (N : ℝ)) q := by
  let v : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, y j
  have hsum_c : ∀ c_i : ℝ,
      ∑ j : Fin N, Function.update c i c_i j = c_i + ∑ j ∈ Finset.univ.erase i, c j := by
    intro c_i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hsum_g : ∀ c_i : ℝ,
      (1 / (N : ℝ)) * ∑ j : Fin N, reducedGenerator pref j (Function.update c i c_i j) (y j) =
        (1 / (N : ℝ)) * reducedGenerator pref i c_i (y i) +
          (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, reducedGenerator pref j (c j) (y j) := by
    intro c_i
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_add]
    congr 2
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h_eq : (fun c_i : ℝ ↦ reducedHamiltonian mkt pref y pi (Function.update c i c_i)) =
      fun c_i : ℝ ↦
        (v * (mkt.nu + (mkt.mu - mkt.nu) * ∑ j : Fin N, pi j -
            ∑ j ∈ Finset.univ.erase i, c j) -
          (1 / 2) * pref.gamma * v * (mkt.sigma * ∑ j : Fin N, pi j) ^ 2 +
          (1 / (N : ℝ)) * ∑ j ∈ Finset.univ.erase i, reducedGenerator pref j (c j) (y j)) +
        (-v * c_i + (1 / (N : ℝ)) * reducedGenerator pref i c_i (y i)) := by
    ext c_i
    rw [reducedHamiltonian_def]
    dsimp only [v]
    rw [hsum_c c_i, hsum_g c_i]
    ring
  rw [h_eq]
  have hd_lin : HasDerivAt (fun c_i : ℝ ↦ -v * c_i) (-v) q := by
    simpa using (hasDerivAt_id q).const_mul (-v)
  have hd_gen := reducedGenerator_hasDerivAt_c pref i hq (y := y i)
  exact ((hd_lin.add hd_gen).const_add _).congr_deriv (by dsimp [v])

/-- CRRA specialization of `reducedHamiltonian_hasDerivAt_c` (`Section 5.3`, lines 1072–1074):
when `γ = 1 - α`, `∂_{c_i} \mathbf{H} = -v + c_i^{α - 1} / N` is independent of `y_i`. -/
theorem reducedHamiltonian_hasDerivAt_c_crra {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (hcrra : pref.gamma = 1 - pref.alpha) (y pi c : Fin N → ℝ) (i : Fin N)
    {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun c_i : ℝ ↦ reducedHamiltonian mkt pref y pi (Function.update c i c_i))
      (-((1 / (N : ℝ)) * ∑ j : Fin N, y j) + q ^ (pref.alpha - 1) / (N : ℝ)) q := by
  have hexp : 1 - pref.alpha / (1 - pref.gamma) = 0 := by
    rw [hcrra, sub_sub_cancel, div_self pref.alpha_pos.ne', sub_self]
  simpa [hexp] using reducedHamiltonian_hasDerivAt_c mkt pref y pi c i hq

/-! ### 4. Section 5.4 Parameter Regimes and Source Discrepancy Counterexamples -/

/-- Section 5.4 (Figure 1, lines 1095–1096) market parameters:
`T = 1`, `μ = 0.08`, `ν = 0.02`, `σ = 0.15`. -/
@[expose, nolint defsWithUnderscore]
def section5Regime1Market : MarketParams where
  T := 1
  horizon_pos := zero_lt_one
  nu := 2 / 100
  mu := 8 / 100
  nu_lt_mu := by norm_num
  sigma := 15 / 100
  sigma_pos := by norm_num

/-- Section 5.4 (Figure 1, lines 1095–1096) 2-agent coalition preferences:
`γ = 0.1`, `α = 0.3` (`γ ∈ (0, 1 - α)`), `ρ_1 = 0.01`, `ρ_2 = 0.2`. -/
@[expose, nolint defsWithUnderscore]
def section5Regime1Coalition : CoalitionParams 2 where
  gamma := 1 / 10
  gamma_pos := by norm_num
  gamma_lt_one := by norm_num
  alpha := 3 / 10
  alpha_pos := by norm_num
  alpha_lt_one := by norm_num
  rho := ![1 / 100, 2 / 10]

/-- Section 5.4 (Figure 2, lines 1109–1110) market parameters:
`T = 1`, `μ = 0.2`, `ν = 0.1`, `σ = 0.05`. -/
@[expose, nolint defsWithUnderscore]
def section5Regime2Market : MarketParams where
  T := 1
  horizon_pos := zero_lt_one
  nu := 1 / 10
  mu := 2 / 10
  nu_lt_mu := by norm_num
  sigma := 5 / 100
  sigma_pos := by norm_num

/-- Section 5.4 (Figure 2, lines 1109–1110) 2-agent coalition preferences:
`γ = 0.8`, `α = 0.25` (`γ ∈ (1 - α, 1)`), `ρ_1 = 0`, `ρ_2 = 0.18`. -/
@[expose, nolint defsWithUnderscore]
def section5Regime2Coalition : CoalitionParams 2 where
  gamma := 8 / 10
  gamma_pos := by norm_num
  gamma_lt_one := by norm_num
  alpha := 25 / 100
  alpha_pos := by norm_num
  alpha_lt_one := by norm_num
  rho := ![0, 18 / 100]

/-- **Intended-domain witness for Section 5.4 Regime 1 (Figure 1, `γ < 1 - α`)**:
`section5Regime1Market` and `section5Regime1Coalition` jointly satisfy the sharp threshold
`SatisfiesSharpA1` (with `σ²` in the denominator), admit a unique positive solution `θ` to
eq. (4.11), yield an EPICS `(π̄, c̄)` for any filtered pre-Brownian motion `hW` and `x₀ > 0`,
and satisfy strict consumption ordering `c̄_1(t) < c̄_0(t)` for all `t ∈ [0, 1)`. -/
theorem section5Regime1_witness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    SatisfiesSharpA1 section5Regime1Market section5Regime1Coalition ∧
      ∃ θ : ℝ → Fin 2 → ℝ,
        IsEquilibriumOdeSol section5Regime1Market section5Regime1Coalition 0 θ ∧
        IsEPICS hW section5Regime1Market section5Regime1Coalition x₀
          (equilibriumPi 2 section5Regime1Market section5Regime1Coalition)
          (equilibriumC section5Regime1Market section5Regime1Coalition θ) ∧
        ∀ t : ℝ, 0 ≤ t → t < 1 →
          equilibriumConsPolicy section5Regime1Coalition (θ t) 1 <
            equilibriumConsPolicy section5Regime1Coalition (θ t) 0 := by
  have hSharp : SatisfiesSharpA1 section5Regime1Market section5Regime1Coalition := by
    left
    intro i
    fin_cases i <;>
    · dsimp only [section5Regime1Market, section5Regime1Coalition]
      norm_num
  obtain ⟨θ, hθ, _⟩ :=
    equilibrium_ode_well_posedness_general (by omega)
      section5Regime1Market section5Regime1Coalition
  have hepics : IsEPICS hW section5Regime1Market section5Regime1Coalition x₀
      (equilibriumPi 2 section5Regime1Market section5Regime1Coalition)
      (equilibriumC section5Regime1Market section5Regime1Coalition θ) :=
    verification_theorem (by omega) hW
      section5Regime1Market section5Regime1Coalition hx₀ hθ
      (equilibriumStrategy_isAdmissible (by omega)
        section5Regime1Market section5Regime1Coalition hθ)
  refine ⟨hSharp, θ, hθ, hepics, fun t ht0 ht1 ↦ ?_⟩
  have hρ : section5Regime1Coalition.rho 0 < section5Regime1Coalition.rho 1 := by
    simp [section5Regime1Coalition]; norm_num
  have hγ : section5Regime1Coalition.gamma < 1 - section5Regime1Coalition.alpha := by
    simp [section5Regime1Coalition]; norm_num
  exact (equilibrium_consumption_strict_monotone section5Regime1Market section5Regime1Coalition
    hθ hρ ht0 (by simpa [section5Regime1Market] using ht1)).1 hγ

/-- **Intended-domain witness for Section 5.4 Regime 2 (Figure 2, `γ > 1 - α`)**:
`section5Regime2Market` and `section5Regime2Coalition` jointly satisfy `(A1)`, admit a unique
positive solution `θ` to eq. (4.11), yield an EPICS `(π̄, c̄)` for any filtered pre-Brownian
motion `hW` and `x₀ > 0`, and satisfy strict reversed consumption ordering `c̄_0(t) < c̄_1(t)` for
all `t ∈ [0, 1)`. -/
theorem section5Regime2_witness {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    SatisfiesAssumptionA1 section5Regime2Market section5Regime2Coalition ∧
      ∃ θ : ℝ → Fin 2 → ℝ,
        IsEquilibriumOdeSol section5Regime2Market section5Regime2Coalition 0 θ ∧
        IsEPICS hW section5Regime2Market section5Regime2Coalition x₀
          (equilibriumPi 2 section5Regime2Market section5Regime2Coalition)
          (equilibriumC section5Regime2Market section5Regime2Coalition θ) ∧
        ∀ t : ℝ, 0 ≤ t → t < 1 →
          equilibriumConsPolicy section5Regime2Coalition (θ t) 0 <
            equilibriumConsPolicy section5Regime2Coalition (θ t) 1 := by
  have hA1 : SatisfiesAssumptionA1 section5Regime2Market section5Regime2Coalition := by
    right
    simp [section5Regime2Coalition]
    norm_num
  obtain ⟨θ, hθ, hepics⟩ :=
    exists_epics_of_assumptionA1 (by omega) hW
      section5Regime2Market section5Regime2Coalition hA1 hx₀
  refine ⟨hA1, θ, hθ, hepics, fun t ht0 ht1 ↦ ?_⟩
  have hρ : section5Regime2Coalition.rho 0 < section5Regime2Coalition.rho 1 := by
    simp [section5Regime2Coalition]
  have hγ : 1 - section5Regime2Coalition.alpha < section5Regime2Coalition.gamma := by
    simp [section5Regime2Coalition]; norm_num
  exact (equilibrium_consumption_strict_monotone section5Regime2Market section5Regime2Coalition
    hθ hρ ht0 (by simpa [section5Regime2Market] using ht1)).2 hγ

/-- **Source erratum counterexample 1 (`Section 2`, eq. (2.5), line 481)**:
when `α = 1 - γ = 1/2`, `ρ_1 = 2`, `T = 1`, `ν = 0`, `μ = 1`, `σ = 1`, `x₀ = 1`, and
`(π, c) = (0, 0)` (so `X(s) ≡ 1`), the true CRRA BSDE solution (`recursiveUtility_crra_reduction`)
has initial value `Y_1(0) = α⁻¹ e^{-ρ_1 T} X(T)^α = 2 e^{-2}`, whereas the literal formula
eq. (2.5) with printed discount exponent `-α ρ_1 (T - s)` evaluates to
`α⁻¹ e^{-α ρ_1 T} = 2 e^{-1} ≠ 2 e^{-2}`. -/
theorem errata_section2_asau_crra_exponent_counterexample :
    let mkt : MarketParams := {
      T := 1, horizon_pos := zero_lt_one, nu := 0, mu := 1,
      nu_lt_mu := zero_lt_one, sigma := 1, sigma_pos := zero_lt_one
    }
    let pref : CoalitionParams 1 := oneAgentParams (1 / 2) (1 / 2) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let θ : ℝ → ℝ := fun s ↦ Real.exp (-2 * (1 - s))
    IsValueOdeSol mkt pref (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 θ ∧
      recursiveUtilityObj pref 0 1 θ = pref.alpha⁻¹ * Real.exp (-pref.rho 0 * (mkt.T : ℝ)) ∧
      recursiveUtilityObj pref 0 1 θ ≠
        pref.alpha⁻¹ * Real.exp (-pref.alpha * pref.rho 0 * (mkt.T : ℝ)) := by
  intro mkt pref θ
  have hsol : IsValueOdeSol mkt pref (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 0 θ := by
    have hθ_cont : Continuous θ :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
    have hderiv : ∀ r : ℝ, HasDerivAt θ
        (valueOdeRhs mkt pref (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 r (θ r)) r := by
      intro r
      have hd : HasDerivAt θ (2 * θ r) r := by
        have h1 : HasDerivAt (fun x : ℝ ↦ -2 * (1 - x)) 2 r := by
          simpa using ((hasDerivAt_id r).const_sub (1 : ℝ)).const_mul (-2 : ℝ)
        simpa [θ, mul_comm] using h1.exp
      refine hd.congr_deriv ?_
      rw [valueOdeRhs_def, valueOdeDrift_def, valueOdeConsCoeff_def,
        portfolioDrift_def, portfolioVolatility_def]
      dsimp only [mkt, pref, oneAgentParams]
      simp only [Finset.sum_const_zero, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      ring
    have hrhs_cont : Continuous (fun r ↦
        valueOdeRhs mkt pref (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 r (θ r)) := by
      have h_eq : (fun r ↦ valueOdeRhs mkt pref (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 r (θ r)) =
          fun r ↦ 2 * θ r := by
        ext r
        rw [valueOdeRhs_def, valueOdeDrift_def, valueOdeConsCoeff_def,
          portfolioDrift_def, portfolioVolatility_def]
        dsimp only [mkt, pref, oneAgentParams]
        simp only [Finset.sum_const_zero, mul_zero, add_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow]
        ring
      rw [h_eq]
      exact continuous_const.mul hθ_cont
    refine ⟨hθ_cont.continuousOn, by simp [θ, mkt], fun s _ ↦ Real.exp_pos _, fun s _ ↦ ?_⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hderiv r) (hrhs_cont.intervalIntegrable s (mkt.T : ℝ))
    have hθT : θ (mkt.T : ℝ) = 1 := by simp [θ, mkt]
    linarith [hftc, hθT]
  have hval : recursiveUtilityObj pref 0 1 θ =
      pref.alpha⁻¹ * Real.exp (-pref.rho 0 * (mkt.T : ℝ)) := by
    rw [recursiveUtilityObj_def]
    dsimp only [mkt, pref, oneAgentParams, θ]
    simp only [NNReal.coe_zero, Real.one_rpow, NNReal.coe_one, sub_zero]
    norm_num
    ring
  refine ⟨hsol, hval, ?_⟩
  rw [hval]
  dsimp only [mkt, pref, oneAgentParams]
  simp only [NNReal.coe_one, mul_one]
  intro heq
  have h1 : (2 : ℝ) ≠ 0 := by norm_num
  have hexp : Real.exp (-2) = Real.exp (-(1 / 2) * 2) :=
    mul_left_cancel₀ h1 (by simp [one_div] at heq)
  exact Real.exp_injective.ne (by norm_num) hexp

/-- **Source erratum counterexample 2 (`Section 3`, line 613)**: for `ν = 1`, `μ = 2`, `σ = 1`,
`T = 1`, `N = 1`, `γ = 1/2`, `α = 1/2`, `ρ = 0`, the literal Section 3 Bernoulli ODE drift
`β_lit = α (μ - ν)^2 / (2 (1 - α) σ^2)` omits the risk-free rate term `α ν`, so its unique
positive solution at `s = 0` strictly differs from the true CRRA value function given by
`β_HJB = α (ν + (μ - ν)^2 / (2 (1 - α) σ^2))`. -/
theorem errata_section3_bernoulli_drift_counterexample :
    let mkt : MarketParams := {
      T := 1, horizon_pos := zero_lt_one, nu := 1, mu := 2,
      nu_lt_mu := by norm_num, sigma := 1, sigma_pos := zero_lt_one
    }
    let pref : CoalitionParams 1 := oneAgentParams (1 / 2) (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    crraBernoulliSol mkt pref (crraBernoulliLitDrift mkt pref) 0 0 ≠
      crraBernoulliSol mkt pref (crraBernoulliHjbDrift mkt pref) 0 0 := by
  intro mkt pref h_eq
  have hpow : (crraBernoulliSol mkt pref (crraBernoulliLitDrift mkt pref) 0 0) ^
      (1 / (1 - pref.alpha)) =
      (crraBernoulliSol mkt pref (crraBernoulliHjbDrift mkt pref) 0 0) ^
        (1 / (1 - pref.alpha)) := by
    rw [h_eq]
  have hfac : crraBernoulliLinearFactor mkt pref (crraBernoulliLitDrift mkt pref) 0 0 =
      crraBernoulliLinearFactor mkt pref (crraBernoulliHjbDrift mkt pref) 0 0 := by
    have h1 : 0 ≤ crraBernoulliLinearFactor mkt pref (crraBernoulliLitDrift mkt pref) 0 0 := by
      rw [crraBernoulliLinearFactor_def, crraBernoulliLitDrift_def]
      dsimp only [mkt, pref, oneAgentParams]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, NNReal.coe_one,
        NNReal.coe_zero, sub_zero, mul_zero, one_div]
      norm_num
      linarith [Real.one_le_exp (zero_le_one : (0 : ℝ) ≤ 1)]
    have h2 : 0 ≤ crraBernoulliLinearFactor mkt pref (crraBernoulliHjbDrift mkt pref) 0 0 := by
      rw [crraBernoulliLinearFactor_def, crraBernoulliHjbDrift_def]
      dsimp only [mkt, pref, oneAgentParams]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, NNReal.coe_one,
        NNReal.coe_zero, sub_zero, mul_zero, one_div]
      norm_num
      linarith [Real.one_le_exp (zero_le_two : (0 : ℝ) ≤ 2)]
    rw [crraBernoulliSol_def, crraBernoulliSol_def] at hpow
    rw [← Real.rpow_mul h1, ← Real.rpow_mul h2] at hpow
    have hexp : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
    have hmul_eq : (1 - pref.alpha) * (1 / (1 - pref.alpha)) = 1 := mul_one_div_cancel hexp
    rw [hmul_eq, Real.rpow_one, Real.rpow_one] at hpow
    exact hpow
  rw [crraBernoulliLinearFactor_def, crraBernoulliLinearFactor_def,
    crraBernoulliLitDrift_def, crraBernoulliHjbDrift_def] at hfac
  dsimp only [mkt, pref, oneAgentParams] at hfac
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, NNReal.coe_one,
    NNReal.coe_zero, sub_zero, mul_zero, one_div] at hfac
  norm_num at hfac
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← one_add_one_eq_two, Real.exp_add]
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [he2] at hfac
  nlinarith

/-- **Source erratum counterexample 3 (`Section 4.2`, eq. (4.12) line 833 and
`Appendix C` line 1607)**: for `T = 1`, `ν = 0`, `μ = 2`, `σ = 2`, `N = 1`, `γ = 1/2`, `α = 1/2`,
`ρ_1 = 3/2`, the printed condition `(A1)` (`ρ_1 ≤ α ν + (μ - ν)^2 / (2 γ σ)`) holds
(`3/2 ≤ 2`), yet the unique positive solution `θ` of eq. (4.11) satisfies `θ'_1(1) = 1/2 > 0`
at `θ_1(1) = 1`, so `θ_1(t) < 1` for `t < 1` sufficiently close to `1`, disproving the Appendix C
line 1607 claim that eq. (4.12) implies `θ_i ≥ 1`. -/
theorem errata_section4_assumptionA1_lower_bound_counterexample :
    let mkt : MarketParams := {
      T := 1, horizon_pos := zero_lt_one, nu := 0, mu := 2,
      nu_lt_mu := by norm_num, sigma := 2, sigma_pos := by norm_num
    }
    let pref : CoalitionParams 1 := oneAgentParams (1 / 2) (1 / 2) (3 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    SatisfiesAssumptionA1 mkt pref ∧
      ∃ θ : ℝ → Fin 1 → ℝ,
        IsEquilibriumOdeSol mkt pref 0 θ ∧
        ∃ t ∈ Icc (0 : ℝ) (mkt.T : ℝ), θ t 0 < 1 := by
  intro mkt pref
  have hA1 : SatisfiesAssumptionA1 mkt pref := by
    left
    intro i
    fin_cases i
    dsimp only [mkt, pref, oneAgentParams]
    norm_num
  obtain ⟨θ, hθ, _⟩ := equilibrium_ode_well_posedness (by omega : 0 < 1) mkt pref hA1
  refine ⟨hA1, θ, hθ, ?_⟩
  have hd1 : HasDerivAt (fun r : ℝ ↦ θ r 0) (equilibriumOdeRhs mkt pref (θ 1) 0) 1 := by
    let proj0 := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1) (φ := fun _ ↦ ℝ) 0
    have hproj := proj0.hasFDerivAt.comp_hasDerivAt 1 (hθ.2.2.2 1 ⟨zero_le_one, by simp [mkt]⟩)
    simp only [mkt, proj0, ContinuousLinearMap.proj_apply] at hproj
    exact hproj
  have hrhs_pos : 0 < equilibriumOdeRhs mkt pref (θ 1) 0 := by
    have hθ1 : θ 1 = fun _ ↦ 1 := by simpa [mkt] using hθ.2.1
    rw [hθ1, equilibriumOdeRhs_def, CoalitionParams.consumptionExp_def]
    dsimp only [mkt, pref, oneAgentParams]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.one_rpow]
    norm_num
  have hlim : Tendsto (fun r : ℝ ↦ (θ r 0 - θ 1 0) / (r - 1))
      (nhdsWithin 1 (Ioo 0 1)) (nhds (equilibriumOdeRhs mkt pref (θ 1) 0)) := by
    have hd1' : Tendsto (fun r : ℝ ↦ slope (fun r ↦ θ r 0) 1 r)
        (nhdsWithin 1 {1}ᶜ) (nhds (equilibriumOdeRhs mkt pref (θ 1) 0)) :=
      hasDerivAt_iff_tendsto_slope.mp hd1
    have hd1'' : Tendsto (fun r : ℝ ↦ (θ r 0 - θ 1 0) / (r - 1))
        (nhdsWithin 1 {1}ᶜ) (nhds (equilibriumOdeRhs mkt pref (θ 1) 0)) := by
      convert hd1' using 2 with r
      rw [slope_def_field]
    exact hd1''.mono_left (nhdsWithin_mono 1 fun r (hr : r ∈ Ioo (0 : ℝ) 1) ↦ hr.2.ne)
  have hnhds : (nhdsWithin (1 : ℝ) (Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
      exact right_mem_Icc.mpr zero_le_one)
  obtain ⟨t, htI, ht_pos⟩ :=
    (@Filter.Eventually.exists _ _ _ hnhds
      (Eventually.and self_mem_nhdsWithin ((tendsto_order.mp hlim).1 0 hrhs_pos)))
  have hθ1_val : θ 1 0 = 1 := congr_fun hθ.2.1 0
  have hdiff_neg : θ t 0 - 1 < 0 := by
    have hmul : 0 < ((θ t 0 - θ 1 0) / (t - 1)) * (1 - t) :=
      mul_pos ht_pos (sub_pos.mpr htI.2)
    have ht_ne : t - 1 ≠ 0 := sub_ne_zero.mpr htI.2.ne
    have halg : ((θ t 0 - θ 1 0) / (t - 1)) * (1 - t) = -(θ t 0 - θ 1 0) := by
      field_simp
      ring
    rw [halg, hθ1_val] at hmul
    linarith
  exact ⟨t, ⟨htI.1.le, by simpa [mkt] using htI.2.le⟩, by linarith⟩

/-- **Source discrepancy counterexample 4 (`Section 5.2`, eq. `(5.2)`, line 958)**: for `T = 1`,
`ν = 0`, `μ = 1`, `σ = 1`, `γ = 1/2`, `α = 1/2`, `ρ = 0`, and `y = 2 > 0`, the literal exponent
`-α / ((1 - γ)(1 - α)) = -2` printed in eq. `(5.2)` gives `oneAgentLitOdeRhs = -9 / 8`, whereas
the exact `N = 1` specialization of `equilibriumOdeRhs` has exponent `1 - α / ((1 - γ)(1 - α)) = -1`
and evaluates to `-5 / 4 ≠ -9 / 8`. -/
theorem errata_section5_one_agent_ode_exponent_counterexample :
    let mkt : MarketParams := {
      T := 1, horizon_pos := zero_lt_one, nu := 0, mu := 1,
      nu_lt_mu := by norm_num, sigma := 1, sigma_pos := zero_lt_one
    }
    let pref : CoalitionParams 1 := oneAgentParams (1 / 2) (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    oneAgentLitOdeRhs mkt (1 / 2) (1 / 2) 0 2 = -(9 / 8) ∧
      equilibriumOdeRhs mkt pref (fun _ ↦ 2) 0 = -(5 / 4) ∧
      oneAgentLitOdeRhs mkt (1 / 2) (1 / 2) 0 2 ≠
        equilibriumOdeRhs mkt pref (fun _ ↦ 2) 0 := by
  intro mkt pref
  have hlit : oneAgentLitOdeRhs mkt (1 / 2) (1 / 2) 0 2 = -(9 / 8) := by
    dsimp only [oneAgentLitOdeRhs, mkt]
    have hexp : (-((1 : ℝ) / 2) / ((1 - 1 / 2) * (1 - 1 / 2))) = (-2 : ℝ) := by norm_num
    rw [hexp, show (2 : ℝ) ^ (-2 : ℝ) = (1 / 4 : ℝ) by norm_num]
    norm_num
  have htrue : equilibriumOdeRhs mkt pref (fun _ ↦ 2) 0 = -(5 / 4) := by
    rw [← oneAgentOdeRhs_eq_equilibriumOdeRhs mkt (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) zero_lt_two]
    dsimp only [oneAgentOdeRhs, mkt]
    have hexp : 1 - ((1 : ℝ) / 2) / ((1 - 1 / 2) * (1 - 1 / 2)) = (-1 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg_one]
    norm_num
  refine ⟨hlit, htrue, ?_⟩
  rw [hlit, htrue]
  norm_num

end Papers.arxiv_2402_04895
