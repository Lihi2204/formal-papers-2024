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

public import Papers.arxiv_2402_04895.Verification

import Mathlib.Analysis.MeanInequalities

/-!
# Reduced Hamiltonian Maximization and Verification Theorem (`Section 4.2`)

This module formalizes the reduced Hamiltonian and Verification Theorem of Section 4.2
(Section 4) and Appendix B of Hanxiao Wang and Chao Zhou, *Dynamic Coalition
Portfolio Selection with Recursive Utility* (`arXiv:2402.04895v1`):

1. **Reduced recursive utility generator and Hamiltonian (eq. (5.6))**:
   `reducedGenerator`, `reducedHamiltonian`, and the identity
   `reducedHamiltonian_eq_neg_sum_valueOdeRhs` relating $\mathbf{H}$ to the sum of single-strategy
   value-ODE right-hand sides (`Appendix B`, line 1417).
2. **Global concavity maximization (eq. (4.4), eq. (5.6))**:
   `reducedHamiltonian_le_at_equilibrium` proving via weighted AM–GM / Bernoulli concavity that
   $(\bar\pi, \bar c)$ globally maximizes $\mathbf{H}$ over nonnegative controls.
3. **Verification Theorem (`Theorem 4.4`) and Existence Corollary
   (`Corollary 4.6`)**:
   `verification_theorem` combining the $O(\varepsilon^2)$ spike expansion
   (`spike_valueOde_quadratic_expansion`) with `reducedHamiltonian_le_at_equilibrium` to establish
   `IsEPICS`, and `exists_epics_of_assumptionA1` (lines 851–854).

## Main declarations

* `Papers.«arxiv-2402.04895».reducedGenerator`, `Papers.«arxiv-2402.04895».reducedHamiltonian`,
  `Papers.«arxiv-2402.04895».reducedHamiltonian_def`,
  `Papers.«arxiv-2402.04895».reducedHamiltonian_eq_neg_sum_valueOdeRhs`,
  `Papers.«arxiv-2402.04895».reducedHamiltonian_le_at_equilibrium`.
* `Papers.«arxiv-2402.04895».verification_theorem`,
  `Papers.«arxiv-2402.04895».exists_epics_of_assumptionA1`.

## Source correspondence

* `ES-SP-arxiv.tex` (`arXiv:2402.04895v1`, Section 4.2 and
  Appendix B):
  * eq. (5.6), eq. (4.4), `Section 5.3` line 1028:
    `reducedGenerator`, `reducedHamiltonian`, `reducedHamiltonian_le_at_equilibrium`.
  * `Theorem 4.4`, Appendix B: `verification_theorem`.
  * `Corollary 4.6` (lines 851–854): `exists_epics_of_assumptionA1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2402_04895

/-- Reduced recursive utility generator `\tilde g_i(q, y) = α⁻¹ y^{1 - α / (1 - γ)}
(q^α - ρ_i y^{α / (1 - γ)})` (`Section 5.3`, line 1028). -/
@[expose, nolint defsWithUnderscore] def reducedGenerator {N : ℕ} (pref : CoalitionParams N)
    (i : Fin N) (q y : ℝ) : ℝ :=
  pref.alpha⁻¹ * y ^ (1 - pref.alpha / (1 - pref.gamma)) *
    (q ^ pref.alpha - pref.rho i * y ^ (pref.alpha / (1 - pref.gamma)))

/-- Reduced equilibrium Hamiltonian `\mathbf{H}(t, θ, v, π, c)` (eq. (5.6),
line 1019) with `v = N⁻¹ ∑_j y_j`. -/
@[expose, nolint defsWithUnderscore] def reducedHamiltonian {N : ℕ} (mkt : MarketParams)
    (pref : CoalitionParams N) (y pi c : Fin N → ℝ) : ℝ :=
  let v : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, y j
  v * (mkt.nu + (mkt.mu - mkt.nu) * ∑ j : Fin N, pi j - ∑ j : Fin N, c j) -
    (1 / 2) * pref.gamma * v * (mkt.sigma * ∑ j : Fin N, pi j) ^ 2 +
    (1 / (N : ℝ)) * ∑ i : Fin N, reducedGenerator pref i (c i) (y i)

/-- Function-level unfolding of `reducedHamiltonian`. -/
theorem reducedHamiltonian_def {N : ℕ} (mkt : MarketParams) (pref : CoalitionParams N)
    (y pi c : Fin N → ℝ) :
    reducedHamiltonian mkt pref y pi c =
      let v : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, y j
      v * (mkt.nu + (mkt.mu - mkt.nu) * ∑ j : Fin N, pi j - ∑ j : Fin N, c j) -
        (1 / 2) * pref.gamma * v * (mkt.sigma * ∑ j : Fin N, pi j) ^ 2 +
        (1 / (N : ℝ)) * ∑ i : Fin N, reducedGenerator pref i (c i) (y i) := rfl

/-- Identity connecting `reducedHamiltonian` to the sum of single-strategy value-ODE right-hand
sides (`Appendix B`, line 1417): when `y_i > 0` for all `i`,
`reducedHamiltonian mkt pref y (π s) (c s) =
-(N (1 - γ))⁻¹ ∑_i valueOdeRhs mkt pref π c i s (y i)`. -/
theorem reducedHamiltonian_eq_neg_sum_valueOdeRhs {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) (π c : Fin N → ℝ≥0 → ℝ) (s : ℝ≥0) {y : Fin N → ℝ}
    (hy : ∀ i : Fin N, 0 < y i) :
    reducedHamiltonian mkt pref y (fun i ↦ π i s) (fun i ↦ c i s) =
      -(1 / ((N : ℝ) * (1 - pref.gamma))) *
        ∑ i : Fin N, valueOdeRhs mkt pref π c i (s : ℝ) (y i) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1γ : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
  have hα : pref.alpha ≠ 0 := pref.alpha_pos.ne'
  have hs_nn : (s : ℝ).toNNReal = s := Real.toNNReal_coe
  have hterm : ∀ i : Fin N,
      -(1 / (1 - pref.gamma)) * valueOdeRhs mkt pref π c i (s : ℝ) (y i) =
        y i * (portfolioDrift mkt π c s - (pref.gamma / 2) * (portfolioVolatility mkt π s) ^ 2) +
          reducedGenerator pref i (c i s) (y i) := by
    intro i
    have hyi : 0 < y i := hy i
    have hexp : valueOdeExponent pref = 1 - pref.alpha / (1 - pref.gamma) :=
      valueOdeExponent_eq_one_sub pref
    have hpow_id :
        y i ^ (1 - pref.alpha / (1 - pref.gamma)) * y i ^ (pref.alpha / (1 - pref.gamma)) =
          y i := by
      rw [← Real.rpow_add hyi, sub_add_cancel, Real.rpow_one]
    unfold reducedGenerator
    rw [valueOdeRhs_def, valueOdeDrift_def, valueOdeConsCoeff_def, hs_nn, hexp]
    have h1 : -(1 / (1 - pref.gamma)) *
        -((1 - pref.gamma) *
            (portfolioDrift mkt π c s - pref.gamma / 2 * portfolioVolatility mkt π s ^ 2 -
              pref.rho i / pref.alpha) * y i +
          pref.alpha⁻¹ * (1 - pref.gamma) * c i s ^ pref.alpha *
            y i ^ (1 - pref.alpha / (1 - pref.gamma))) =
        y i * (portfolioDrift mkt π c s - pref.gamma / 2 * portfolioVolatility mkt π s ^ 2) -
          pref.alpha⁻¹ * pref.rho i * y i +
          pref.alpha⁻¹ * y i ^ (1 - pref.alpha / (1 - pref.gamma)) * c i s ^ pref.alpha := by
      field_simp
    rw [h1]
    linear_combination pref.alpha⁻¹ * pref.rho i * hpow_id
  have hsum : -(1 / ((N : ℝ) * (1 - pref.gamma))) *
      ∑ i : Fin N, valueOdeRhs mkt pref π c i (s : ℝ) (y i) =
      (1 / (N : ℝ)) *
        ∑ i : Fin N, (-(1 / (1 - pref.gamma)) * valueOdeRhs mkt pref π c i (s : ℝ) (y i)) := by
    rw [← Finset.mul_sum]
    field_simp
  rw [hsum]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [reducedHamiltonian_def, portfolioDrift_def, portfolioVolatility_def]
  dsimp only
  ring

/-- **Global concavity maximization of the reduced Hamiltonian (eq. (4.4),
eq. (5.6))**: for every positive `y`, any nonnegative `(π, c)` satisfies
`reducedHamiltonian mkt pref y π c ≤ reducedHamiltonian mkt pref y πBar cBar` whenever
`∑_j πBar_j = (μ - ν) / (γ σ^2)` and `cBar_i = equilibriumConsPolicy pref y i`. -/
theorem reducedHamiltonian_le_at_equilibrium {N : ℕ} (hN : 0 < N) (mkt : MarketParams)
    (pref : CoalitionParams N) {y pi c piBar cBar : Fin N → ℝ}
    (hy : ∀ i : Fin N, 0 < y i) (hc : ∀ i : Fin N, 0 ≤ c i)
    (hpiBar : ∑ j : Fin N, piBar j = (mkt.mu - mkt.nu) / (pref.gamma * mkt.sigma ^ 2))
    (hcBar : ∀ i : Fin N, cBar i = equilibriumConsPolicy pref y i) :
    reducedHamiltonian mkt pref y pi c ≤ reducedHamiltonian mkt pref y piBar cBar := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let v : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, y j
  have hv_pos : 0 < v :=
    mul_pos (one_div_pos.mpr hNpos) (Finset.sum_pos (fun j _ ↦ hy j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  let S : ℝ := ∑ j : Fin N, pi j
  let SBar : ℝ := ∑ j : Fin N, piBar j
  have hquad : v * ((mkt.mu - mkt.nu) * S - (1 / 2) * pref.gamma * (mkt.sigma * S) ^ 2) ≤
      v * ((mkt.mu - mkt.nu) * SBar - (1 / 2) * pref.gamma * (mkt.sigma * SBar) ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hv_pos.le
    have hγne : pref.gamma ≠ 0 := pref.gamma_pos.ne'
    have hσne : mkt.sigma ≠ 0 := mkt.sigma_pos.ne'
    have hdiff_id : ((mkt.mu - mkt.nu) * SBar - (1 / 2) * pref.gamma * (mkt.sigma * SBar) ^ 2) -
        ((mkt.mu - mkt.nu) * S - (1 / 2) * pref.gamma * (mkt.sigma * S) ^ 2) =
        (1 / 2) * pref.gamma * mkt.sigma ^ 2 * (S - SBar) ^ 2 := by
      dsimp only [SBar]
      rw [hpiBar]
      field_simp
      ring
    have hnonneg : 0 ≤ (1 / 2) * pref.gamma * mkt.sigma ^ 2 * (S - SBar) ^ 2 := by
      have := pref.gamma_pos.le
      positivity
    linarith
  have hcons_i : ∀ i : Fin N,
      -v * c i + (1 / (N : ℝ)) * reducedGenerator pref i (c i) (y i) ≤
        -v * cBar i + (1 / (N : ℝ)) * reducedGenerator pref i (cBar i) (y i) := by
    intro i
    have hyi : 0 < y i := hy i
    have hsum_pos : 0 < ∑ j : Fin N, y j :=
      Finset.sum_pos (fun j _ ↦ hy j) ⟨i, Finset.mem_univ i⟩
    have hcBar_pos : 0 < cBar i := by
      rw [hcBar i, equilibriumConsPolicy_def]
      exact mul_pos (Real.rpow_pos_of_pos hsum_pos _) (Real.rpow_pos_of_pos hyi _)
    let A : ℝ := (1 / (N : ℝ)) * y i ^ (1 - pref.alpha / (1 - pref.gamma))
    have hA_pos : 0 < A := mul_pos (one_div_pos.mpr hNpos) (Real.rpow_pos_of_pos hyi _)
    have hv_eq : v = A * (cBar i) ^ (pref.alpha - 1) := by
      dsimp only [A, v]
      rw [hcBar i, equilibriumConsPolicy_def,
        Real.mul_rpow (Real.rpow_nonneg hsum_pos.le _) (Real.rpow_nonneg hyi.le _),
        ← Real.rpow_mul hsum_pos.le, ← Real.rpow_mul hyi.le]
      have hexp1 : 1 / (pref.alpha - 1) * (pref.alpha - 1) = 1 :=
        one_div_mul_cancel (sub_ne_zero.mpr pref.alpha_lt_one.ne)
      have hexp2 : (1 - pref.alpha / (1 - pref.gamma)) +
          pref.consumptionExp * (pref.alpha - 1) = 0 := by
        have h1 : 1 - pref.alpha ≠ 0 := pref.one_sub_alpha_pos.ne'
        have h2 : 1 - pref.gamma ≠ 0 := pref.one_sub_gamma_pos.ne'
        rw [CoalitionParams.consumptionExp_def]
        field_simp
        ring
      rw [hexp1, Real.rpow_one]
      calc (1 / (N : ℝ)) * ∑ j : Fin N, y j
          = (1 / (N : ℝ)) * (∑ j : Fin N, y j) * 1 := by ring
        _ = (1 / (N : ℝ)) * (∑ j : Fin N, y j) *
              (y i ^ (1 - pref.alpha / (1 - pref.gamma)) *
                y i ^ (pref.consumptionExp * (pref.alpha - 1))) := by
              rw [← Real.rpow_add hyi, hexp2, Real.rpow_zero]
        _ = (1 / (N : ℝ)) * y i ^ (1 - pref.alpha / (1 - pref.gamma)) *
              ((∑ j : Fin N, y j) * y i ^ (pref.consumptionExp * (pref.alpha - 1))) := by ring
    let u : ℝ := c i / cBar i
    have hu_nonneg : 0 ≤ u := div_nonneg (hc i) hcBar_pos.le
    have hbernoulli : u ^ pref.alpha ≤ 1 + pref.alpha * (u - 1) := by
      rcases eq_or_lt_of_le hu_nonneg with hu0 | hupos
      · rw [← hu0, Real.zero_rpow pref.alpha_pos.ne']
        linarith [pref.alpha_lt_one]
      · have hgm := Real.geom_mean_le_arith_mean2_weighted pref.alpha_pos.le
          pref.one_sub_alpha_pos.le hupos.le zero_le_one (add_sub_cancel pref.alpha 1)
        rw [Real.one_rpow, mul_one, mul_one] at hgm
        linarith
    have hpow_bound : (c i) ^ pref.alpha ≤
        (cBar i) ^ pref.alpha + pref.alpha * (cBar i) ^ (pref.alpha - 1) * (c i - cBar i) := by
      have h1 : (c i) ^ pref.alpha = u ^ pref.alpha * (cBar i) ^ pref.alpha := by
        dsimp only [u]
        rw [← Real.mul_rpow hu_nonneg hcBar_pos.le, div_mul_cancel₀ _ hcBar_pos.ne']
      have h2 : (cBar i) ^ (pref.alpha - 1) * (cBar i) = (cBar i) ^ pref.alpha := by
        rw [← Real.rpow_add_one hcBar_pos.ne', sub_add_cancel]
      have h3 : (1 + pref.alpha * (u - 1)) * (cBar i) ^ pref.alpha =
          (cBar i) ^ pref.alpha + pref.alpha * (cBar i) ^ (pref.alpha - 1) * (c i - cBar i) := by
        have huc : u * cBar i = c i := div_mul_cancel₀ _ hcBar_pos.ne'
        calc (1 + pref.alpha * (u - 1)) * (cBar i) ^ pref.alpha
            = (cBar i) ^ pref.alpha + pref.alpha * ((u - 1) * (cBar i) ^ pref.alpha) := by ring
          _ = (cBar i) ^ pref.alpha +
                pref.alpha * ((u - 1) * ((cBar i) ^ (pref.alpha - 1) * cBar i)) := by rw [h2]
          _ = (cBar i) ^ pref.alpha +
                pref.alpha * (cBar i) ^ (pref.alpha - 1) * (u * cBar i - cBar i) := by ring
          _ = _ := by rw [huc]
      calc (c i) ^ pref.alpha = u ^ pref.alpha * (cBar i) ^ pref.alpha := h1
        _ ≤ (1 + pref.alpha * (u - 1)) * (cBar i) ^ pref.alpha :=
            mul_le_mul_of_nonneg_right hbernoulli (Real.rpow_nonneg hcBar_pos.le _)
        _ = _ := h3
    have hαne : pref.alpha ≠ 0 := pref.alpha_pos.ne'
    have hgen_diff : (1 / (N : ℝ)) * reducedGenerator pref i (c i) (y i) -
        (1 / (N : ℝ)) * reducedGenerator pref i (cBar i) (y i) =
        A * pref.alpha⁻¹ * ((c i) ^ pref.alpha - (cBar i) ^ pref.alpha) := by
      dsimp only [reducedGenerator, A]
      ring
    have hmul := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr hpow_bound)
      (mul_nonneg hA_pos.le (inv_nonneg.mpr pref.alpha_pos.le))
    have hcancel : A * pref.alpha⁻¹ * (pref.alpha * (cBar i) ^ (pref.alpha - 1) * (c i - cBar i)) =
        v * (c i - cBar i) := by
      rw [hv_eq]
      field_simp
    linarith [hgen_diff, hmul, hcancel]
  have hsum_cons : ∑ i : Fin N, (-v * c i + (1 / (N : ℝ)) * reducedGenerator pref i (c i) (y i)) ≤
      ∑ i : Fin N, (-v * cBar i + (1 / (N : ℝ)) * reducedGenerator pref i (cBar i) (y i)) :=
    Finset.sum_le_sum fun i _ ↦ hcons_i i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_cons
  unfold reducedHamiltonian
  dsimp only [v, S, SBar] at hquad hsum_cons ⊢
  linarith

/-- **Verification Theorem (`Theorem 4.4`)**: suppose the equilibrium ODE
eq. (4.11) admits a positive solution `θ` on `[0, T]` (`IsEquilibriumOdeSol mkt pref 0 θ`),
and let `(π̄, c̄)` be any associated equilibrium strategy (`IsEquilibriumStrategy mkt pref θ π̄ c̄`,
for instance `(equilibriumPi, equilibriumC mkt pref θ)`). Then `(π̄, c̄)` is an Equilibrium Pareto
Investment-Consumption Strategy (`IsEPICS`) of the coalition for every initial wealth `x₀ > 0`. -/
theorem verification_theorem {N : ℕ} (hN : 0 < N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    {x₀ : ℝ} (hx₀ : 0 < x₀) {θ : ℝ → Fin N → ℝ} (hθ : IsEquilibriumOdeSol mkt pref 0 θ)
    {πBar cBar : Fin N → ℝ≥0 → ℝ} (heq : IsEquilibriumStrategy mkt pref θ πBar cBar) :
    IsEPICS hW mkt pref x₀ πBar cBar := by
  classical
  refine ⟨heq.1, fun t ht ω π c hπc ↦ ?_⟩
  let x : ℝ := wealthProcess hW mkt πBar cBar 0 x₀ t ω
  have hx : 0 < x := wealthProcess_pos hW mkt πBar cBar 0 hx₀ t ω
  have hT_sub : (0 : ℝ) < (mkt.T : ℝ) - (t : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr ht)
  choose Ci hCi0 hCi using fun i : Fin N ↦
    spike_valueOde_quadratic_expansion mkt pref hθ heq hπc i
  let C_tot : ℝ := (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) * ∑ i : Fin N, Ci i
  have hCtot0 : 0 ≤ C_tot := by
    have hsumCi : 0 ≤ ∑ i : Fin N, Ci i := Finset.sum_nonneg fun i _ ↦ hCi0 i
    exact mul_nonneg (mul_nonneg (by positivity)
      (div_nonneg (Real.rpow_nonneg hx.le _) pref.one_sub_gamma_pos.le)) hsumCi
  have hθBar_sol : ∀ i : Fin N, IsValueOdeSol mkt pref πBar cBar i 0 (fun r ↦ θ r i) :=
    fun i ↦ hθ.isValueOdeSol mkt pref heq i
  have hev_upper : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (coalitionUtilityAt mkt pref t x (spikeStrategy πBar π (t : ℝ) ε)
          (spikeStrategy cBar c (t : ℝ) ε) -
        coalitionUtilityAt mkt pref t x πBar cBar) / ε ≤ C_tot * ε := by
    filter_upwards [Ioo_mem_nhdsGT hT_sub] with ε hε
    obtain ⟨hε0, hε_lt⟩ := hε
    have htεT : (t : ℝ) + ε ≤ (mkt.T : ℝ) := by linarith
    have hadm_sp := heq.1.spike hπc (t : ℝ) ε
    let θEps : Fin N → ℝ → ℝ := fun i ↦
      Classical.epsilon fun θ' : ℝ → ℝ ↦
        IsValueOdeSol mkt pref (spikeStrategy πBar π (t : ℝ) ε)
          (spikeStrategy cBar c (t : ℝ) ε) i 0 θ'
    have hθEps_sol : ∀ i : Fin N,
        IsValueOdeSol mkt pref (spikeStrategy πBar π (t : ℝ) ε)
          (spikeStrategy cBar c (t : ℝ) ε) i 0 (θEps i) := by
      intro i
      obtain ⟨_, _, _, _, hex⟩ := exists_unique_isValueOdeSol mkt pref hadm_sp i
      obtain ⟨θ₀, hθ₀, _, _⟩ := hex bot_le
      exact Classical.epsilon_spec ⟨θ₀, hθ₀⟩
    rw [coalitionUtilityAt_eq_of_isValueOdeSol mkt pref hadm_sp hθEps_sol ht.le x,
      coalitionUtilityAt_eq_of_isValueOdeSol mkt pref heq.1 hθBar_sol ht.le x]
    have hquot_id : ((1 / (N : ℝ)) * ∑ i : Fin N, recursiveUtilityObj pref t x (θEps i) -
        (1 / (N : ℝ)) * ∑ i : Fin N, recursiveUtilityObj pref t x (fun r ↦ θ r i)) / ε =
        (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
          ((∑ i : Fin N, (θEps i (t : ℝ) - θ (t : ℝ) i)) / ε) := by
      simp only [recursiveUtilityObj_def]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hsum : (∑ i : Fin N,
            (θEps i (t : ℝ) / (1 - pref.gamma) * x ^ (1 - pref.gamma) -
              θ (t : ℝ) i / (1 - pref.gamma) * x ^ (1 - pref.gamma))) =
          (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
            ∑ i : Fin N, (θEps i (t : ℝ) - θ (t : ℝ) i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      ring
    rw [hquot_id]
    have h_ham_nonpos : (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
        ((∑ i : Fin N, ∫ r in (t : ℝ)..((t : ℝ) + ε),
          (equilibriumOdeRhs mkt pref (θ r) i -
            valueOdeRhs mkt pref π c i r (θ r i))) / ε) ≤ 0 := by
      have h_integrand_nonpos : ∀ r ∈ Icc (t : ℝ) ((t : ℝ) + ε),
          ∑ i : Fin N, (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)) ≤
            0 := by
        intro r hr
        have hrI : r ∈ Icc (0 : ℝ) (mkt.T : ℝ) := ⟨t.coe_nonneg.trans hr.1, hr.2.trans htεT⟩
        have hrT : r.toNNReal ≤ mkt.T := Real.toNNReal_le_iff_le_coe.mpr hrI.2
        have hrcoe : (r.toNNReal : ℝ) = r := Real.coe_toNNReal r hrI.1
        have hmax := reducedHamiltonian_le_at_equilibrium hN mkt pref
          (y := θ r) (pi := fun j ↦ π j r.toNNReal) (c := fun j ↦ c j r.toNNReal)
          (piBar := fun j ↦ πBar j r.toNNReal) (cBar := fun j ↦ cBar j r.toNNReal)
          (hθ.2.2.1 r hrI) (fun j ↦ (hπc.2 j).2.1 r.toNNReal hrT)
          (heq.2.1 r.toNNReal hrT) (fun j ↦ by rw [heq.2.2 j r.toNNReal hrT, hrcoe])
        rw [reducedHamiltonian_eq_neg_sum_valueOdeRhs hN mkt pref π c r.toNNReal (hθ.2.2.1 r hrI),
          reducedHamiltonian_eq_neg_sum_valueOdeRhs hN mkt pref πBar cBar r.toNNReal
            (hθ.2.2.1 r hrI)] at hmax
        have hrhs_bar : ∀ j : Fin N,
            valueOdeRhs mkt pref πBar cBar j (r.toNNReal : ℝ) (θ r j) =
              equilibriumOdeRhs mkt pref (θ r) j := by
          rw [hrcoe]
          exact valueOdeRhs_eq_equilibriumOdeRhs_at mkt pref (hθ.2.2.1 r hrI)
            (heq.2.1 r.toNNReal hrT) (fun k ↦ by rw [heq.2.2 k r.toNNReal hrT, hrcoe])
        simp_rw [hrhs_bar] at hmax
        have hpos_fac : 0 < 1 / ((N : ℝ) * (1 - pref.gamma)) :=
          one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr hN) pref.one_sub_gamma_pos)
        rw [neg_mul, neg_mul, neg_le_neg_iff] at hmax
        have hsum_le := le_of_mul_le_mul_left hmax hpos_fac
        rw [hrcoe] at hsum_le
        rw [Finset.sum_sub_distrib]
        linarith
      have hsub_tT : Icc (t : ℝ) ((t : ℝ) + ε) ⊆ Icc (0 : ℝ) (mkt.T : ℝ) :=
        Icc_subset_Icc t.coe_nonneg htεT
      have hsub_uIoc : uIoc (t : ℝ) ((t : ℝ) + ε) ⊆ Icc (t : ℝ) ((t : ℝ) + ε) :=
        uIoc_subset_uIcc.trans (Set.uIcc_of_le (by linarith)).subset
      have hint_j : ∀ j : Fin N, IntervalIntegrable
          (fun r ↦ equilibriumOdeRhs mkt pref (θ r) j - valueOdeRhs mkt pref π c j r (θ r j))
          volume (t : ℝ) ((t : ℝ) + ε) := by
        intro j
        have heq_cont : ContinuousOn (fun r ↦ equilibriumOdeRhs mkt pref (θ r) j)
            (Icc (t : ℝ) ((t : ℝ) + ε)) := by
          have hθ_sub : ContinuousOn θ (Icc (t : ℝ) ((t : ℝ) + ε)) := hθ.1.mono hsub_tT
          have hθk : ∀ k : Fin N, ContinuousOn (fun r ↦ θ r k) (Icc (t : ℝ) ((t : ℝ) + ε)) :=
            fun k ↦ (continuous_apply k).comp_continuousOn hθ_sub
          have hθk_pow : ∀ k : Fin N, ContinuousOn (fun r ↦ (θ r k) ^ pref.consumptionExp)
              (Icc (t : ℝ) ((t : ℝ) + ε)) := fun k ↦
            (hθk k).rpow_const fun r hr ↦ Or.inl (hθ.2.2.1 r (hsub_tT hr) k).ne'
          have hsum_cont : ContinuousOn (fun r ↦ ∑ k : Fin N, θ r k)
              (Icc (t : ℝ) ((t : ℝ) + ε)) := by
            have h1 : ∀ s : Finset (Fin N),
                ContinuousOn (fun r ↦ ∑ k ∈ s, θ r k) (Icc (t : ℝ) ((t : ℝ) + ε)) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp [continuousOn_const]
              | insert a s ha ih =>
                  simp_rw [Finset.sum_insert ha]
                  exact (hθk a).add ih
            exact h1 Finset.univ
          have hsum_pos : ∀ r ∈ Icc (t : ℝ) ((t : ℝ) + ε), 0 < ∑ k : Fin N, θ r k :=
            fun r hr ↦ Finset.sum_pos (fun k _ ↦ hθ.2.2.1 r (hsub_tT hr) k)
              ⟨⟨0, hN⟩, Finset.mem_univ _⟩
          have hsumpow_cont : ContinuousOn (fun r ↦ ∑ k : Fin N, (θ r k) ^ pref.consumptionExp)
              (Icc (t : ℝ) ((t : ℝ) + ε)) := by
            have h1 : ∀ s : Finset (Fin N),
                ContinuousOn (fun r ↦ ∑ k ∈ s, (θ r k) ^ pref.consumptionExp)
                  (Icc (t : ℝ) ((t : ℝ) + ε)) := by
              intro s
              induction s using Finset.induction_on with
              | empty => simp [continuousOn_const]
              | insert a s ha ih =>
                  simp_rw [Finset.sum_insert ha]
                  exact (hθk_pow a).add ih
            exact h1 Finset.univ
          simp_rw [equilibriumOdeRhs_def]
          refine (((continuousOn_const.mul (hθk j)).mul
            (continuousOn_const.sub ((hsum_cont.rpow_const fun r hr ↦
              Or.inl (hsum_pos r hr).ne').mul hsumpow_cont))).sub
            (continuousOn_const.mul (hθk j))).add
            ((continuousOn_const.mul (hθk_pow j)).mul
              (hsum_cont.rpow_const fun r hr ↦ Or.inl (hsum_pos r hr).ne')) |>.neg
        have heq_int : IntervalIntegrable (fun r ↦ equilibriumOdeRhs mkt pref (θ r) j)
            volume (t : ℝ) ((t : ℝ) + ε) :=
          heq_cont.intervalIntegrable_of_Icc (by linarith)
        obtain ⟨Kd, Kc, hKd0, hKc0, hbnd_coeff⟩ := exists_bound_valueOdeCoeffs mkt pref hπc j
        have hbnd_ae : ∀ᵐ r : ℝ, r ∈ Icc (0 : ℝ) (mkt.T : ℝ) →
            |valueOdeDrift mkt pref π c j r.toNNReal| ≤ Kd ∧
            0 ≤ valueOdeConsCoeff pref c j r.toNNReal ∧
            valueOdeConsCoeff pref c j r.toNNReal ≤ Kc :=
          (ae_restrict_iff' measurableSet_Icc).mp hbnd_coeff
        let q : ℝ := valueOdeExponent pref
        let θj : ℝ → ℝ := fun r ↦ θ r j
        have hθj_cont : ContinuousOn θj (Icc (t : ℝ) ((t : ℝ) + ε)) :=
          ((continuous_apply j).comp_continuousOn hθ.1).mono hsub_tT
        obtain ⟨Mθ, hMθ⟩ := isCompact_Icc.exists_bound_of_continuousOn hθj_cont
        obtain ⟨ym, hym, hymin⟩ :=
          isCompact_Icc.exists_isMinOn ⟨(t : ℝ), ⟨le_rfl, by linarith⟩⟩ hθj_cont
        have hδm0 : 0 < θj ym := hθ.2.2.1 ym (hsub_tT hym) j
        have hθj_pow_cont : ContinuousOn (fun r ↦ (θj r) ^ q) (Icc (t : ℝ) ((t : ℝ) + ε)) :=
          hθj_cont.rpow_const fun r hr ↦ Or.inl (hθ.2.2.1 r (hsub_tT hr) j).ne'
        have ha_meas :=
          (measurable_valueOdeDrift mkt pref hπc j).comp continuous_real_toNNReal.measurable
        have hb_meas :=
          (measurable_valueOdeConsCoeff mkt pref hπc j).comp continuous_real_toNNReal.measurable
        have hval_int : IntervalIntegrable (fun r ↦ valueOdeRhs mkt pref π c j r (θj r))
            volume (t : ℝ) ((t : ℝ) + ε) := by
          refine IntervalIntegrable.mono_fun'
            (intervalIntegrable_const
              (c := Kd * max Mθ 0 + Kc * max ((max Mθ 0) ^ q) ((θj ym) ^ q)))
            (((ha_meas.aestronglyMeasurable.mul
              ((hθj_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc)).add
              (hb_meas.aestronglyMeasurable.mul
                ((hθj_pow_cont.mono hsub_uIoc).aestronglyMeasurable measurableSet_uIoc))).neg)
            ?_
          filter_upwards [ae_restrict_mem measurableSet_uIoc, ae_restrict_of_ae hbnd_ae]
            with r hr hr_bnd_imp
          rw [uIoc_of_le (by linarith)] at hr
          have hrI : r ∈ Icc (t : ℝ) ((t : ℝ) + ε) := ⟨hr.1.le, hr.2⟩
          have hr_bnd := hr_bnd_imp ⟨t.coe_nonneg.trans hr.1.le, hr.2.trans htεT⟩
          have hθpos : 0 < θj r := hδm0.trans_le (hymin hrI)
          have hpow_le : (θj r) ^ q ≤ max ((max Mθ 0) ^ q) ((θj ym) ^ q) := by
            by_cases hq0 : 0 ≤ q
            · have hleM : θj r ≤ max Mθ 0 :=
                (le_abs_self _).trans
                  ((Real.norm_eq_abs _).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0))
              exact (Real.rpow_le_rpow hθpos.le hleM hq0).trans (le_max_left _ _)
            · push Not at hq0
              exact (Real.rpow_le_rpow_of_nonpos hδm0 (hymin hrI) hq0.le).trans (le_max_right _ _)
          rw [valueOdeRhs_def, Real.norm_eq_abs, abs_neg]
          calc |valueOdeDrift mkt pref π c j r.toNNReal * θj r +
                valueOdeConsCoeff pref c j r.toNNReal * (θj r) ^ q|
              ≤ |valueOdeDrift mkt pref π c j r.toNNReal| * θj r +
                valueOdeConsCoeff pref c j r.toNNReal * (θj r) ^ q := by
                calc _ ≤ |valueOdeDrift mkt pref π c j r.toNNReal * θj r| +
                      |valueOdeConsCoeff pref c j r.toNNReal * (θj r) ^ q| := abs_add_le _ _
                  _ = _ := by
                      rw [abs_mul, abs_mul, abs_of_pos hθpos,
                        abs_of_nonneg hr_bnd.2.1,
                        abs_of_nonneg (Real.rpow_nonneg hθpos.le _)]
            _ ≤ Kd * max Mθ 0 + Kc * max ((max Mθ 0) ^ q) ((θj ym) ^ q) :=
                add_le_add
                  (mul_le_mul hr_bnd.1
                    ((le_abs_self _).trans
                      ((Real.norm_eq_abs _).symm ▸ (hMθ r hrI).trans (le_max_left Mθ 0)))
                    hθpos.le hKd0)
                  (mul_le_mul hr_bnd.2.2 hpow_le
                    (Real.rpow_nonneg hθpos.le _) hKc0)
        exact heq_int.sub hval_int
      have hsum_ivl : (∑ i : Fin N, ∫ r in (t : ℝ)..((t : ℝ) + ε),
          (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))) =
          ∫ r in (t : ℝ)..((t : ℝ) + ε),
            ∑ i : Fin N,
              (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)) := by
        have h1 : ∀ s : Finset (Fin N),
            (∑ i ∈ s, ∫ r in (t : ℝ)..((t : ℝ) + ε),
              (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))) =
              ∫ r in (t : ℝ)..((t : ℝ) + ε),
                ∑ i ∈ s,
                  (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              simp_rw [Finset.sum_insert ha]
              rw [ih, ← intervalIntegral.integral_add (hint_j a)]
              clear ha ih
              have hint_s : IntervalIntegrable
                  (fun r ↦ ∑ i ∈ s,
                    (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)))
                  volume (t : ℝ) ((t : ℝ) + ε) := by
                induction s using Finset.induction_on with
                | empty => simp
                | insert b s' hb ih' =>
                    simp_rw [Finset.sum_insert hb]
                    exact (hint_j b).add ih'
              exact hint_s
        exact h1 Finset.univ
      have hint_nonpos : (∫ r in (t : ℝ)..((t : ℝ) + ε),
          ∑ i : Fin N,
            (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))) ≤
          0 := by
        rw [← neg_nonneg, ← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_nonneg (by linarith) fun r hr ↦
          neg_nonneg.mpr (h_integrand_nonpos r hr)
      rw [hsum_ivl]
      have hfac_nonneg : 0 ≤ (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) :=
        mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hx.le _) pref.one_sub_gamma_pos.le)
      exact mul_nonpos_of_nonneg_of_nonpos hfac_nonneg
        (div_nonpos_of_nonpos_of_nonneg hint_nonpos hε0.le)
    have h_err_bound : (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
        ((∑ i : Fin N, ((θEps i (t : ℝ) - θ (t : ℝ) i) -
          ∫ r in (t : ℝ)..((t : ℝ) + ε),
            (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)))) / ε) ≤
        C_tot * ε := by
      have hsum_err : ∑ i : Fin N, ((θEps i (t : ℝ) - θ (t : ℝ) i) -
          ∫ r in (t : ℝ)..((t : ℝ) + ε),
            (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))) ≤
          (∑ i : Fin N, Ci i) * ε ^ 2 := by
        calc _ ≤ ∑ i : Fin N, |(θEps i (t : ℝ) - θ (t : ℝ) i) -
              ∫ r in (t : ℝ)..((t : ℝ) + ε),
                (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))| :=
              Finset.sum_le_sum fun i _ ↦ le_abs_self _
          _ ≤ ∑ i : Fin N, Ci i * ε ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ hCi i t ht hε0 htεT (hθEps_sol i)
          _ = (∑ i : Fin N, Ci i) * ε ^ 2 := by rw [Finset.sum_mul]
      have hdiv_err : (∑ i : Fin N, ((θEps i (t : ℝ) - θ (t : ℝ) i) -
          ∫ r in (t : ℝ)..((t : ℝ) + ε),
            (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i)))) / ε ≤
          (∑ i : Fin N, Ci i) * ε := by
        rw [div_le_iff₀ hε0]
        nlinarith [hsum_err]
      have hfac_nonneg : 0 ≤ (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) :=
        mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hx.le _) pref.one_sub_gamma_pos.le)
      calc _ ≤ (1 / (N : ℝ)) * (x ^ (1 - pref.gamma) / (1 - pref.gamma)) *
            ((∑ i : Fin N, Ci i) * ε) := mul_le_mul_of_nonneg_left hdiv_err hfac_nonneg
        _ = C_tot * ε := by dsimp [C_tot]; ring
    have hsplit_sum : (∑ i : Fin N, (θEps i (t : ℝ) - θ (t : ℝ) i)) =
        (∑ i : Fin N, ∫ r in (t : ℝ)..((t : ℝ) + ε),
          (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))) +
        ∑ i : Fin N, ((θEps i (t : ℝ) - θ (t : ℝ) i) -
          ∫ r in (t : ℝ)..((t : ℝ) + ε),
            (equilibriumOdeRhs mkt pref (θ r) i - valueOdeRhs mkt pref π c i r (θ r i))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsplit_sum, add_div, mul_add]
    linarith [h_ham_nonpos, h_err_bound]
  have hlim_rhs : Tendsto (fun ε : ℝ ↦ C_tot * ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ C_tot * ε) (𝓝 (0 : ℝ)) (𝓝 (C_tot * 0)) :=
      (tendsto_const_nhds (x := C_tot)).mul (tendsto_id (x := 𝓝 (0 : ℝ)))
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hbdd_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun ε : ℝ ↦
        (coalitionUtilityAt mkt pref t x (spikeStrategy πBar π (t : ℝ) ε)
            (spikeStrategy cBar c (t : ℝ) ε) -
          coalitionUtilityAt mkt pref t x πBar cBar) / ε) := by
    obtain ⟨B, _, hB_ev⟩ := spike_coalitionUtilityAt_quot_bdd mkt pref heq.1 hπc ht x
    exact ⟨-B, hB_ev.mono fun _ h ↦ neg_le_of_abs_le h⟩
  exact (Filter.limsup_le_limsup hev_upper hbdd_below.isCoboundedUnder_le
    hlim_rhs.isBoundedUnder_le).trans hlim_rhs.limsup_eq.le

/-- **Existence of Equilibrium Pareto Strategy (`Corollary 4.6`, lines 851–854)**: under
assumption `(A1)` (`SatisfiesAssumptionA1`), there exists a unique positive solution `θ` of the
equilibrium ODE eq. (4.11), and the explicit feedback strategy `(equilibriumPi,
equilibriumC mkt pref θ)` given by eq. (4.9) and eq. (4.10) is an Equilibrium Pareto
Investment-Consumption Strategy (`IsEPICS`) of the coalition. -/
theorem exists_epics_of_assumptionA1 {N : ℕ} (hN : 0 < N) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (mkt : MarketParams) (pref : CoalitionParams N)
    (hA1 : SatisfiesAssumptionA1 mkt pref) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    ∃ θ : ℝ → Fin N → ℝ,
      IsEquilibriumOdeSol mkt pref 0 θ ∧
      IsEPICS hW mkt pref x₀ (equilibriumPi N mkt pref) (equilibriumC mkt pref θ) := by
  obtain ⟨θ, hθ, _⟩ := equilibrium_ode_well_posedness hN mkt pref hA1
  exact ⟨θ, hθ, verification_theorem hN hW mkt pref hx₀ hθ
    (equilibriumStrategy_isAdmissible hN mkt pref hθ)⟩

end Papers.arxiv_2402_04895
