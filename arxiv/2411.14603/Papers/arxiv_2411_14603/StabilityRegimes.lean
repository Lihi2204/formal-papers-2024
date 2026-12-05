module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samantha J. Brozak, Sophia Peralta, Tin
   Phan, John D. Nagy, Yang Kuang, "Dynamics of an LPAA model for Tribolium Growth: Insights
   into Population Chaos", arXiv:2411.14603, https://arxiv.org/abs/2411.14603, DOI:
   https://doi.org/10.1137/24M1633881. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14603.GlobalStability

/-!
# Unified Stability Regimes and Empirical Parameter Dynamics for the LPAA Model

This module synthesizes the local and global stability theory, Perron–Frobenius spectral
thresholds, trajectory Jacobian cocycle Lyapunov bounds, and empirical *Tribolium confusum*
parameterizations across Sections 3–8 of Samantha J. Brozak, Sophia Peralta, Tin Phan, John D. Nagy,
and Yang Kuang, *Dynamics of an LPAA model for Tribolium growth: Insights into population chaos*
(`main.tex`).

1. **Threshold hierarchy and unified supercritical stability regimes**: automatic positivity of
   `c₁` and local-threshold containment `R₀ < lpaaLocalStabilityBound μa c₁ c₂` whenever
   `1 < R₀ < lpaaGlobalStabilityBound μa c₁ c₂`, unconditional local asymptotic stability on
   `Fin 4 → ℝ` whenever `1 < R₀ < lpaaGlobalStabilityBound`, global asymptotic stability on the
   positive interior `{x : Fin 4 → ℝ | ∀ i, 0 < x i}`, strictly negative finite-time cocycle
   Lyapunov bounds at `lpaaPositiveState`, and master regime summaries for both `0 < c₂` and
   `c₂ = 0`.
2. **Empirical Table 2 median *Tribolium confusum* parameterization**: the fitted median map
   `Papers.arxiv_2411_14603.lpaaFittedMedianStep` ($b = 6.4232$, $\mu_l = 0.6053$,
   $\mu_p = 2.64 \times 10^{-12}$, $\mu_a = 0.0358$, $c_1 = 0.0099$, $c_2 = 0.0028$), sharp net
   reproductive enclosure $70 < R_0 < 71$, compact absorbing box invariance, finite-time
   absorption, global orbit boundedness, supercritical instability of `lpaaExtinctionState`, and
   existence and uniqueness of a strictly positive equilibrium.
3. **Representative supercritical and subcritical biological parameter slices**: explicit
   verification along the experimental $\mu_l = 0.6053$, $\mu_p = 0$, $c_1 = 0.0099$,
   $c_2 = 0.0028$ *Tribolium* slice of both the supercritical global and local stability regime
   ($b = 3 / 2$, $\mu_a = 35 / 100$, $1 < R_0 < \mathrm{lpaaGlobalStabilityBound}$) and the
   subcritical extinction regime ($b = 1 / 2$, $\mu_a = 35 / 100$, $R_0 < 1$).

## Main declarations

- **Threshold bridge and unified stability regimes**:
  - `Papers.arxiv_2411_14603.pos_c₁_and_lt_lpaaLocalStabilityBound_of_lt_lpaaGlobalStabilityBound`.
  - `Papers.arxiv_2411_14603.isDiscreteLocallyAsymptoticallyStable_of_lt_lpaaGlobalStabilityBound`,
    `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState`,
    `isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState_zero_c₂`.
  - `Papers.arxiv_2411_14603.exists_neg_cocycle_lyapunov_bound_lpaaPositiveState`,
    `Papers.arxiv_2411_14603.lpaa_global_stability_regime_summary`,
    `Papers.arxiv_2411_14603.lpaa_global_stability_regime_summary_zero_c₂`.
- **Empirical Table 2 median *Tribolium confusum* parameterization**:
  - `Papers.arxiv_2411_14603.lpaaFittedMedianStep`,
    `Papers.arxiv_2411_14603.lpaaFittedMedianStep_def`,
    `Papers.arxiv_2411_14603.lpaaFittedMedianStep_apply`,
    `Papers.arxiv_2411_14603.lpaaFittedMedian_reproductionNumber_bounds`,
    `Papers.arxiv_2411_14603.mapsTo_lpaaFittedMedianStep_lpaaInvariantRegion`,
    `Papers.arxiv_2411_14603.iterate_lpaaFittedMedianStep_mem_lpaaInvariantRegion_of_three_le`,
    `Papers.arxiv_2411_14603.isBounded_range_iterate_lpaaFittedMedianStep`,
    `not_isDiscreteLyapunovStableIn_lpaaFittedMedianStep_lpaaExtinctionState`,
    `Papers.arxiv_2411_14603.existsUnique_pos_isFixedPt_lpaaFittedMedianStep`,
    `Papers.arxiv_2411_14603.lpaaFittedMedian_regime_summary`.
- **Supercritical and subcritical biological parameter slices**:
  - `Papers.arxiv_2411_14603.lpaaSupercriticalBio_reproductionNumber_bounds`,
    `Papers.arxiv_2411_14603.lpaaSupercriticalBio_invariant_and_bounded`,
    `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaSupercriticalBio`,
    `Papers.arxiv_2411_14603.lpaaSupercriticalBio_global_stability_regime`.
  - `Papers.arxiv_2411_14603.lpaaSubcriticalBio_reproductionNumber_lt_one`,
    `Papers.arxiv_2411_14603.isDiscreteLocallyAsymptoticallyStable_lpaaSubcriticalBio_extinction`,
    `isDiscreteGloballyAsymptoticallyStableIn_lpaaSubcriticalBio_extinction`,
    `Papers.arxiv_2411_14603.lpaaSubcriticalBio_extinction_regime_summary`.

## Source correspondence

Corresponds to `main.tex`:

- Section 3, Table 2: fitted median experimental *Tribolium confusum* LPAA parameters
  ($b = 6.4232$, $\mu_l = 0.6053$, $\mu_p = 2.64 \times 10^{-12}$, $\mu_a = 0.0358$,
  $c_1 = 0.0099$, $c_2 = 0.0028$):
  `Papers.arxiv_2411_14603.lpaaFittedMedianStep`,
  `Papers.arxiv_2411_14603.lpaaFittedMedian_reproductionNumber_bounds`,
  `Papers.arxiv_2411_14603.mapsTo_lpaaFittedMedianStep_lpaaInvariantRegion`,
  `Papers.arxiv_2411_14603.iterate_lpaaFittedMedianStep_mem_lpaaInvariantRegion_of_three_le`,
  `Papers.arxiv_2411_14603.isBounded_range_iterate_lpaaFittedMedianStep`,
  `Papers.arxiv_2411_14603.not_isDiscreteLyapunovStableIn_lpaaFittedMedianStep_lpaaExtinctionState`,
  `Papers.arxiv_2411_14603.existsUnique_pos_isFixedPt_lpaaFittedMedianStep`,
  `Papers.arxiv_2411_14603.lpaaFittedMedian_regime_summary`.
- Sections 4–8 & Figure 4: unified stability regime synthesis across
  `Papers.arxiv_2411_14603.lpaaGlobalStabilityBound` and
  `Papers.arxiv_2411_14603.lpaaLocalStabilityBound`
  (`1 < R₀ < lpaaGlobalStabilityBound < lpaaLocalStabilityBound`), full
  `Dynamics.IsDiscreteGloballyAsymptoticallyStableIn` both on
  `{x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}` and on the positive interior
  `{x : Fin 4 → ℝ | ∀ i, 0 < x i}` together with unconditional
  `Dynamics.IsDiscreteLocallyAsymptoticallyStable` on `Fin 4 → ℝ` and negative asymptotic Lyapunov
  exponent bound at `E*`, and representative biological parameter verifications across subcritical
  extinction ($R_0 < 1$) and supercritical global and local stability
  ($1 < R_0 < \mathrm{lpaaGlobalStabilityBound}$):
  `Papers.arxiv_2411_14603.pos_c₁_and_lt_lpaaLocalStabilityBound_of_lt_lpaaGlobalStabilityBound`,
  `Papers.arxiv_2411_14603.isDiscreteLocallyAsymptoticallyStable_of_lt_lpaaGlobalStabilityBound`,
  `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState`,
  `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState_zero_c₂`,
  `Papers.arxiv_2411_14603.exists_neg_cocycle_lyapunov_bound_lpaaPositiveState`,
  `Papers.arxiv_2411_14603.lpaa_global_stability_regime_summary`,
  `Papers.arxiv_2411_14603.lpaa_global_stability_regime_summary_zero_c₂`,
  `Papers.arxiv_2411_14603.lpaaSupercriticalBio_reproductionNumber_bounds`,
  `Papers.arxiv_2411_14603.lpaaSupercriticalBio_invariant_and_bounded`,
  `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaSupercriticalBio`,
  `Papers.arxiv_2411_14603.lpaaSupercriticalBio_global_stability_regime`,
  `Papers.arxiv_2411_14603.lpaaSubcriticalBio_reproductionNumber_lt_one`,
  `Papers.arxiv_2411_14603.isDiscreteLocallyAsymptoticallyStable_lpaaSubcriticalBio_extinction`,
  `Papers.arxiv_2411_14603.isDiscreteGloballyAsymptoticallyStableIn_lpaaSubcriticalBio_extinction`,
  `Papers.arxiv_2411_14603.lpaaSubcriticalBio_extinction_regime_summary`.
-/

@[expose] public section

open Dynamics Filter Function Matrix Set
open scoped Topology Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2411_14603

/-! ### 1. Threshold Bridge and Unified Supercritical Stability Regimes -/

section StabilityRegimeSynthesis

private lemma pos_subset_nonneg_ne_zero :
    {x : Fin 4 → ℝ | ∀ i, 0 < x i} ⊆ {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0} := by
  intro x hx
  refine ⟨fun i ↦ (hx i).le, fun h0 ↦ ?_⟩
  have hx0 : 0 < x 0 := hx 0
  rw [h0, Pi.zero_apply] at hx0
  exact lt_irrefl 0 hx0

/-- Whenever `0 < μa`, `μa < 1`, `0 < c₂`, `1 < R₀`, and `R₀ < lpaaGlobalStabilityBound μa c₁ c₂`,
the egg-cannibalism coefficient `c₁` is strictly positive and `R₀` lies strictly below
`lpaaLocalStabilityBound μa c₁ c₂`. -/
theorem pos_c₁_and_lt_lpaaLocalStabilityBound_of_lt_lpaaGlobalStabilityBound
    {R₀ μa c₁ c₂ : ℝ} (hμa₀ : 0 < μa) (hμa₁ : μa < 1) (hc₂ : 0 < c₂)
    (hgt : 1 < R₀) (hlt : R₀ < lpaaGlobalStabilityBound μa c₁ c₂) :
    0 < c₁ ∧ R₀ < lpaaLocalStabilityBound μa c₁ c₂ := by
  have hc₁ : 0 < c₁ :=
    pos_c₁_of_one_lt_lpaaGlobalStabilityBound hμa₀ hμa₁ hc₂ (hgt.trans hlt)
  exact ⟨hc₁, hlt.trans (lpaaGlobalStabilityBound_lt_local hμa₀ hμa₁ hc₁ hc₂)⟩

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa < 1`, `0 < c₂`,
`1 < lpaaReproductionNumber b μl μp μa`, and
`lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂`, the positive steady state
`lpaaPositiveState b μl μp μa c₁ c₂` is locally asymptotically stable on all of `Fin 4 → ℝ`. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_lt_lpaaGlobalStabilityBound
    {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂) :
    IsDiscreteLocallyAsymptoticallyStable (lpaaStep b μl μp μa c₁ c₂)
      (lpaaPositiveState b μl μp μa c₁ c₂) := by
  obtain ⟨hc₁, hlocal⟩ :=
    pos_c₁_and_lt_lpaaLocalStabilityBound_of_lt_lpaaGlobalStabilityBound
      hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt
  exact isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState
    hb hμl hμp hμa₀ hc₁ hc₂ hR₀_gt hlocal

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa < 1`, `0 < c₂`,
`1 < lpaaReproductionNumber b μl μp μa`, and
`lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂`, the positive steady state
`lpaaPositiveState b μl μp μa c₁ c₂` is globally asymptotically stable on the strictly positive
interior `{x : Fin 4 → ℝ | ∀ i, 0 < x i}`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState
    {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂) :
    IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ c₂)
      {x : Fin 4 → ℝ | ∀ i, 0 < x i}
      (lpaaPositiveState b μl μp μa c₁ c₂) :=
  (isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState
    hb hμl hμp hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt).mono pos_subset_nonneg_ne_zero

/-- In the absence of adult-on-callow cannibalism (`c₂ = 0`), whenever `0 < b`, `μl < 1`, `μp < 1`,
`0 < μa`, `μa < 1`, `0 < c₁`, and `1 < lpaaReproductionNumber b μl μp μa < Real.exp 1`, the
positive steady state `lpaaPositiveState b μl μp μa c₁ 0` is globally asymptotically stable on the
strictly positive interior `{x : Fin 4 → ℝ | ∀ i, 0 < x i}`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState_zero_c₂
    {b μl μp μa c₁ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₁ : 0 < c₁)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1) :
    IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ 0)
      {x : Fin 4 → ℝ | ∀ i, 0 < x i}
      (lpaaPositiveState b μl μp μa c₁ 0) :=
  (isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_zero_c₂
    hb hμl hμp hμa₀ hμa₁ hc₁ hR₀_gt hR₀_lt).mono pos_subset_nonneg_ne_zero

/-- Under `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `0 < c₁`, `0 < c₂`,
`1 < lpaaReproductionNumber b μl μp μa`, and
`lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂`, there exist a strictly
negative upper bound `lam < 0` and a time horizon `T ≥ 1` such that for every `t ≥ T`, the
finite-time Jacobian cocycle Lyapunov exponent at `lpaaPositiveState` satisfies
`(1 / t) * Real.log ‖lpaaJacobianCocycle ... t‖ ≤ lam`. -/
theorem exists_neg_cocycle_lyapunov_bound_lpaaPositiveState
    {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa : 0 < μa)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaLocalStabilityBound μa c₁ c₂) :
    ∃ lam < (0 : ℝ), ∃ T ≥ (1 : ℕ), ∀ t ≥ T,
      (1 / (t : ℝ)) *
        Real.log
          ‖lpaaJacobianCocycle b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂) t‖ ≤
        lam := by
  obtain ⟨lam, hlam, T, hT, hbound⟩ :=
    exists_neg_lyapunov_bound_lpaaPositiveState hb hμl hμp hμa hc₁ hc₂ hR₀_gt hR₀_lt
  refine ⟨lam, hlam, T, hT, fun t ht ↦ ?_⟩
  have hne := lpaaJacobianCocycle_lpaaPositiveState_ne_zero hb hμl hμp hμa hc₁ hc₂ hR₀_lt t
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (hT.trans ht)
  rw [← one_div_mul_sum_log_rescaledNormFactor_lpaaStep ht_pos hne]
  exact hbound t ht

/-- Unified supercritical global-stability regime summary for the 4-stage LPAA model (`0 < c₂`):
whenever `0 < b`, `μl < 1`, `μp < 1`, `0 < μa`, `μa < 1`, `0 < c₂`,
`1 < lpaaReproductionNumber b μl μp μa`, and
`lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂`, the extinction equilibrium
is Lyapunov unstable in the nonnegative orthant, `lpaaPositiveState` is the unique strictly
positive fixed point, `lpaaPositiveState` is unconditionally locally asymptotically stable on
`Fin 4 → ℝ` and globally asymptotically stable on `{x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}`, nonnegative
orbits converge to `lpaaPositiveState` if and only if they are nonzero, and the finite-time
Jacobian cocycle Lyapunov exponent at `lpaaPositiveState` is uniformly bounded above by a strictly
negative constant. -/
theorem lpaa_global_stability_regime_summary {b μl μp μa c₁ c₂ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₂ : 0 < c₂)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < lpaaGlobalStabilityBound μa c₁ c₂) :
    ¬ IsDiscreteLyapunovStableIn (lpaaStep b μl μp μa c₁ c₂)
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState ∧
      (∃! x : Fin 4 → ℝ,
        (∀ i, 0 < x i) ∧ Function.IsFixedPt (lpaaStep b μl μp μa c₁ c₂) x) ∧
      IsDiscreteLocallyAsymptoticallyStable (lpaaStep b μl μp μa c₁ c₂)
        (lpaaPositiveState b μl μp μa c₁ c₂) ∧
      IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ c₂)
        {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}
        (lpaaPositiveState b μl μp μa c₁ c₂) ∧
      (∀ x₀ : Fin 4 → ℝ, (∀ i, 0 ≤ x₀ i) →
        (Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ c₂)^[t] x₀) Filter.atTop
          (𝓝 (lpaaPositiveState b μl μp μa c₁ c₂)) ↔ x₀ ≠ 0)) ∧
      ∃ lam < (0 : ℝ), ∃ T ≥ (1 : ℕ), ∀ t ≥ T,
        (1 / (t : ℝ)) *
          Real.log
            ‖lpaaJacobianCocycle b μl μp μa c₁ c₂ (lpaaPositiveState b μl μp μa c₁ c₂) t‖ ≤
          lam := by
  obtain ⟨hc₁, hlocal⟩ :=
    pos_c₁_and_lt_lpaaLocalStabilityBound_of_lt_lpaaGlobalStabilityBound
      hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt
  exact ⟨not_isDiscreteLyapunovStableIn_lpaaExtinctionState
      c₁ c₂ hb hμl hμp hμa₀ hμa₁.le hR₀_gt,
    existsUnique_pos_isFixedPt_lpaaStep hb hμl hμp hμa₀ (add_pos hc₁ hc₂) hR₀_gt,
    isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState
      hb hμl hμp hμa₀ hc₁ hc₂ hR₀_gt hlocal,
    isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState
      hb hμl hμp hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt,
    fun _ hx₀ ↦ tendsto_iterate_lpaaStep_lpaaPositiveState_iff_ne_zero
      hb hμl hμp hμa₀ hμa₁ hc₂ hR₀_gt hR₀_lt hx₀,
    exists_neg_cocycle_lyapunov_bound_lpaaPositiveState
      hb hμl hμp hμa₀ hc₁ hc₂ hR₀_gt hlocal⟩

/-- Unified supercritical global-stability regime summary in the absence of adult-on-callow
cannibalism (`c₂ = 0`), where the analytical local and global stability thresholds coincide at
`1 < lpaaReproductionNumber b μl μp μa < Real.exp 1`. -/
theorem lpaa_global_stability_regime_summary_zero_c₂ {b μl μp μa c₁ : ℝ}
    (hb : 0 < b) (hμl : μl < 1) (hμp : μp < 1) (hμa₀ : 0 < μa) (hμa₁ : μa < 1)
    (hc₁ : 0 < c₁)
    (hR₀_gt : 1 < lpaaReproductionNumber b μl μp μa)
    (hR₀_lt : lpaaReproductionNumber b μl μp μa < Real.exp 1) :
    ¬ IsDiscreteLyapunovStableIn (lpaaStep b μl μp μa c₁ 0)
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState ∧
      (∃! x : Fin 4 → ℝ,
        (∀ i, 0 < x i) ∧ Function.IsFixedPt (lpaaStep b μl μp μa c₁ 0) x) ∧
      IsDiscreteLocallyAsymptoticallyStable (lpaaStep b μl μp μa c₁ 0)
        (lpaaPositiveState b μl μp μa c₁ 0) ∧
      IsDiscreteGloballyAsymptoticallyStableIn (lpaaStep b μl μp μa c₁ 0)
        {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}
        (lpaaPositiveState b μl μp μa c₁ 0) ∧
      (∀ x₀ : Fin 4 → ℝ, (∀ i, 0 ≤ x₀ i) →
        (Filter.Tendsto (fun t : ℕ ↦ (lpaaStep b μl μp μa c₁ 0)^[t] x₀) Filter.atTop
          (𝓝 (lpaaPositiveState b μl μp μa c₁ 0)) ↔ x₀ ≠ 0)) := by
  have hc : (0 : ℝ) < c₁ + 0 := by linarith
  exact ⟨not_isDiscreteLyapunovStableIn_lpaaExtinctionState
      c₁ 0 hb hμl hμp hμa₀ hμa₁.le hR₀_gt,
    existsUnique_pos_isFixedPt_lpaaStep hb hμl hμp hμa₀ hc hR₀_gt,
    isDiscreteLocallyAsymptoticallyStable_lpaaPositiveState_c₂_zero
      hb hμl hμp hμa₀ hμa₁.le hc₁ hR₀_gt hR₀_lt,
    isDiscreteGloballyAsymptoticallyStableIn_lpaaPositiveState_zero_c₂
      hb hμl hμp hμa₀ hμa₁ hc₁ hR₀_gt hR₀_lt,
    fun _ hx₀ ↦ tendsto_iterate_lpaaStep_lpaaPositiveState_zero_c₂_iff_ne_zero
      hb hμl hμp hμa₀ hμa₁ hc₁ hR₀_gt hR₀_lt hx₀⟩

end StabilityRegimeSynthesis

/-! ### 2. Fitted Experimental Median *Tribolium confusum* Parameterization -/

section EmpiricalMedianParameters

/-- One-step LPAA update map instantiated at the fitted experimental median *Tribolium confusum*
parameters ($b = 6.4232$, $\mu_l = 0.6053$, $\mu_p = 2.64 \times 10^{-12}$, $\mu_a = 0.0358$,
$c_1 = 0.0099$, $c_2 = 0.0028$). -/
noncomputable def lpaaFittedMedianStep : (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  lpaaStep (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000) (99 / 10000) (28 / 10000)

theorem lpaaFittedMedianStep_def :
    lpaaFittedMedianStep =
      lpaaStep (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
        (99 / 10000) (28 / 10000) :=
  rfl

@[simp, grind =]
theorem lpaaFittedMedianStep_apply (x : Fin 4 → ℝ) :
    lpaaFittedMedianStep x =
      lpaaStep (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
        (99 / 10000) (28 / 10000) x :=
  rfl

/-- At the fitted experimental median *Tribolium confusum* parameters, the net reproductive number
satisfies $70 < R_0 < 71$ ($R_0 \approx 70.8167$). -/
theorem lpaaFittedMedian_reproductionNumber_bounds :
    70 < lpaaReproductionNumber (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000) ∧
      lpaaReproductionNumber (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000) < 71 := by
  rw [lpaaReproductionNumber_def]
  norm_num

/-- Positive invariance of the compact absorbing box `lpaaInvariantRegion` for every nonnegative
slack `M ≥ 0` under the fitted experimental median map `lpaaFittedMedianStep`. -/
theorem mapsTo_lpaaFittedMedianStep_lpaaInvariantRegion {M : ℝ} (hM : 0 ≤ M) :
    Set.MapsTo lpaaFittedMedianStep
      (lpaaInvariantRegion (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
        (99 / 10000) M)
      (lpaaInvariantRegion (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
        (99 / 10000) M) := by
  rw [lpaaFittedMedianStep_def]
  exact mapsTo_lpaaInvariantRegion
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hM

/-- Every nonnegative trajectory of `lpaaFittedMedianStep` enters the compact absorbing box
`lpaaInvariantRegion` in at most three steps and remains inside for all `n ≥ 3`. -/
theorem iterate_lpaaFittedMedianStep_mem_lpaaInvariantRegion_of_three_le
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) {n : ℕ} (hn : 3 ≤ n) :
    lpaaFittedMedianStep^[n] x₀ ∈
      lpaaInvariantRegion (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
        (99 / 10000) (lpaaFittedMedianStep^[3] x₀ 3) := by
  rw [lpaaFittedMedianStep_def]
  exact iterate_mem_lpaaInvariantRegion_of_three_le
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx₀ hn

/-- Every nonnegative initial state has a globally bounded forward trajectory under the fitted
experimental median map `lpaaFittedMedianStep`. -/
theorem isBounded_range_iterate_lpaaFittedMedianStep
    {x₀ : Fin 4 → ℝ} (hx₀ : ∀ i, 0 ≤ x₀ i) :
    Bornology.IsBounded (Set.range fun n : ℕ ↦ lpaaFittedMedianStep^[n] x₀) := by
  rw [lpaaFittedMedianStep_def]
  exact isBounded_range_iterate_lpaaStep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hx₀

/-- Under the fitted experimental median map `lpaaFittedMedianStep`, the extinction steady state
`lpaaExtinctionState` is Lyapunov unstable relative to `{x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem not_isDiscreteLyapunovStableIn_lpaaFittedMedianStep_lpaaExtinctionState :
    ¬ IsDiscreteLyapunovStableIn lpaaFittedMedianStep
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState := by
  rw [lpaaFittedMedianStep_def]
  refine not_isDiscreteLyapunovStableIn_lpaaExtinctionState (99 / 10000) (28 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith [lpaaFittedMedian_reproductionNumber_bounds.1]

/-- The fitted experimental median map `lpaaFittedMedianStep` admits a unique strictly positive
steady state on `Fin 4 → ℝ`. -/
theorem existsUnique_pos_isFixedPt_lpaaFittedMedianStep :
    ∃! x : Fin 4 → ℝ, (∀ i, 0 < x i) ∧ Function.IsFixedPt lpaaFittedMedianStep x := by
  rw [lpaaFittedMedianStep_def]
  refine existsUnique_pos_isFixedPt_lpaaStep
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
  linarith [lpaaFittedMedian_reproductionNumber_bounds.1]

/-- Joint dynamical summary for the fitted experimental median *Tribolium confusum* LPAA model:
$70 < R_0 < 71$, compact absorbing invariance for every slack $M \ge 0$, global boundedness of all
nonnegative trajectories, supercritical instability of `lpaaExtinctionState` in the nonnegative
orthant, and existence and uniqueness of a strictly positive equilibrium. -/
theorem lpaaFittedMedian_regime_summary :
    (70 < lpaaReproductionNumber (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000) ∧
      lpaaReproductionNumber (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000) < 71) ∧
    (∀ M : ℝ, 0 ≤ M →
      IsCompact
        (lpaaInvariantRegion (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
          (99 / 10000) M) ∧
      Set.MapsTo lpaaFittedMedianStep
        (lpaaInvariantRegion (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
          (99 / 10000) M)
        (lpaaInvariantRegion (64232 / 10000) (6053 / 10000) (264 / 10 ^ 14) (358 / 10000)
          (99 / 10000) M)) ∧
    (∀ x₀ : Fin 4 → ℝ, (∀ i, 0 ≤ x₀ i) →
      Bornology.IsBounded (Set.range fun n : ℕ ↦ lpaaFittedMedianStep^[n] x₀)) ∧
    ¬ IsDiscreteLyapunovStableIn lpaaFittedMedianStep
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState ∧
    (∃! x : Fin 4 → ℝ, (∀ i, 0 < x i) ∧ Function.IsFixedPt lpaaFittedMedianStep x) :=
  ⟨lpaaFittedMedian_reproductionNumber_bounds,
    fun M hM ↦ ⟨isCompact_lpaaInvariantRegion _ _ _ _ _ M,
      mapsTo_lpaaFittedMedianStep_lpaaInvariantRegion hM⟩,
    fun _ hx₀ ↦ isBounded_range_iterate_lpaaFittedMedianStep hx₀,
    not_isDiscreteLyapunovStableIn_lpaaFittedMedianStep_lpaaExtinctionState,
    existsUnique_pos_isFixedPt_lpaaFittedMedianStep⟩

end EmpiricalMedianParameters

/-! ### 3. Supercritical and Subcritical Biological Parameter Regimes -/

section BiologicalStabilityRegimes

/-- Along the biological *Tribolium* parameter slice
`(b, μl, μp, μa, c₁, c₂) = (3 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`, the net
reproductive number $R_0 = 11841 / 7000$ satisfies
`1 < R₀ < lpaaGlobalStabilityBound (35 / 100) (99 / 10000) (28 / 10000)`. -/
theorem lpaaSupercriticalBio_reproductionNumber_bounds :
    1 < lpaaReproductionNumber (3 / 2) (6053 / 10000) 0 (35 / 100) ∧
      lpaaReproductionNumber (3 / 2) (6053 / 10000) 0 (35 / 100) <
        lpaaGlobalStabilityBound (35 / 100) (99 / 10000) (28 / 10000) := by
  have hR₀_eq : lpaaReproductionNumber (3 / 2) (6053 / 10000) 0 (35 / 100) = 11841 / 7000 := by
    rw [lpaaReproductionNumber_def]
    norm_num
  have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  rw [hR₀_eq, lpaaGlobalStabilityBound_def, lt_min_iff]
  refine ⟨by norm_num, by linarith, ?_⟩
  have h_second :
      Real.exp 1 * (99 / 10000) * (1 - 35 / 100) / ((28 / 10000) * (35 / 100)) =
        (1287 / 196) * Real.exp 1 := by
    ring
  rw [h_second]
  linarith

/-- Compact absorbing box invariance and global trajectory boundedness on the supercritical
biological *Tribolium* parameter tuple
`(b, μl, μp, μa, c₁, c₂) = (3 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`. -/
theorem lpaaSupercriticalBio_invariant_and_bounded :
    (∀ M : ℝ, 0 ≤ M →
      IsCompact (lpaaInvariantRegion (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) M) ∧
      Set.MapsTo (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
        (lpaaInvariantRegion (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) M)
        (lpaaInvariantRegion (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) M)) ∧
    (∀ x₀ : Fin 4 → ℝ, (∀ i, 0 ≤ x₀ i) →
      Bornology.IsBounded (Set.range fun n : ℕ ↦
        (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))^[n] x₀)) :=
  ⟨fun M hM ↦ ⟨isCompact_lpaaInvariantRegion _ _ _ _ _ M,
      mapsTo_lpaaInvariantRegion
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hM⟩,
    fun _ hx₀ ↦ isBounded_range_iterate_lpaaStep
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx₀⟩

/-- Global asymptotic stability on the positive interior `{x : Fin 4 → ℝ | ∀ i, 0 < x i}` for the
supercritical biological *Tribolium* parameter tuple
`(3 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaSupercriticalBio :
    IsDiscreteGloballyAsymptoticallyStableIn
      (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
      {x : Fin 4 → ℝ | ∀ i, 0 < x i}
      (lpaaPositiveState (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000)) :=
  isDiscreteGloballyAsymptoticallyStableIn_pos_lpaaPositiveState
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lpaaSupercriticalBio_reproductionNumber_bounds.1
    lpaaSupercriticalBio_reproductionNumber_bounds.2

/-- Full instantiation of `lpaa_global_stability_regime_summary` on the biological *Tribolium*
parameter tuple `(3 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`, jointly establishing
extinction instability, unique positive steady state, unconditional local asymptotic stability,
global asymptotic stability on `{x | (∀ i, 0 ≤ x i) ∧ x ≠ 0}`, exact `↔` basin characterization on
`{x | ∀ i, 0 ≤ x i}`, and strictly negative finite-time Lyapunov exponent upper bound at
`lpaaPositiveState`. -/
theorem lpaaSupercriticalBio_global_stability_regime :
    ¬ IsDiscreteLyapunovStableIn
        (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState ∧
      (∃! x : Fin 4 → ℝ,
        (∀ i, 0 < x i) ∧
          Function.IsFixedPt
            (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000)) x) ∧
      IsDiscreteLocallyAsymptoticallyStable
        (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
        (lpaaPositiveState (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000)) ∧
      IsDiscreteGloballyAsymptoticallyStableIn
        (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
        {x : Fin 4 → ℝ | (∀ i, 0 ≤ x i) ∧ x ≠ 0}
        (lpaaPositiveState (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000)) ∧
      (∀ x₀ : Fin 4 → ℝ, (∀ i, 0 ≤ x₀ i) →
        (Filter.Tendsto
          (fun t : ℕ ↦
            (lpaaStep (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))^[t] x₀)
          Filter.atTop
          (𝓝 (lpaaPositiveState (3 / 2) (6053 / 10000) 0 (35 / 100)
            (99 / 10000) (28 / 10000))) ↔ x₀ ≠ 0)) ∧
      ∃ lam < (0 : ℝ), ∃ T ≥ (1 : ℕ), ∀ t ≥ T,
        (1 / (t : ℝ)) *
          Real.log
            ‖lpaaJacobianCocycle (3 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000)
              (lpaaPositiveState (3 / 2) (6053 / 10000) 0 (35 / 100)
                (99 / 10000) (28 / 10000)) t‖ ≤
          lam :=
  lpaa_global_stability_regime_summary
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lpaaSupercriticalBio_reproductionNumber_bounds.1
    lpaaSupercriticalBio_reproductionNumber_bounds.2

/-- Along the subcritical biological *Tribolium* parameter slice
`(b, μl, μp, μa, c₁, c₂) = (1 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`, the net
reproductive number $R_0 = 3947 / 7000$ satisfies `R₀ < 1`. -/
theorem lpaaSubcriticalBio_reproductionNumber_lt_one :
    lpaaReproductionNumber (1 / 2) (6053 / 10000) 0 (35 / 100) < 1 := by
  rw [lpaaReproductionNumber_def]
  norm_num

/-- Local asymptotic stability of `lpaaExtinctionState` on `Fin 4 → ℝ` along the subcritical
biological *Tribolium* parameter tuple
`(1 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`. -/
theorem isDiscreteLocallyAsymptoticallyStable_lpaaSubcriticalBio_extinction :
    IsDiscreteLocallyAsymptoticallyStable
      (lpaaStep (1 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
      lpaaExtinctionState :=
  isDiscreteLocallyAsymptoticallyStable_lpaaExtinctionState (99 / 10000) (28 / 10000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lpaaSubcriticalBio_reproductionNumber_lt_one

/-- Global asymptotic stability of `lpaaExtinctionState` on the nonnegative orthant
`{x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}` along the subcritical biological *Tribolium* parameter tuple
`(1 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`. -/
theorem isDiscreteGloballyAsymptoticallyStableIn_lpaaSubcriticalBio_extinction :
    IsDiscreteGloballyAsymptoticallyStableIn
      (lpaaStep (1 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
      {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState :=
  isDiscreteGloballyAsymptoticallyStableIn_lpaaExtinctionState
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) lpaaSubcriticalBio_reproductionNumber_lt_one

/-- Joint subcritical extinction regime summary on the biological *Tribolium* parameter tuple
`(1 / 2, 6053 / 10000, 0, 35 / 100, 99 / 10000, 28 / 10000)`: `R₀ < 1`, uniqueness of `0` among
nonnegative fixed points, local asymptotic stability of `lpaaExtinctionState` on `Fin 4 → ℝ`, and
global asymptotic stability of `lpaaExtinctionState` on `{x : Fin 4 → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem lpaaSubcriticalBio_extinction_regime_summary :
    lpaaReproductionNumber (1 / 2) (6053 / 10000) 0 (35 / 100) < 1 ∧
      (∀ x : Fin 4 → ℝ, (∀ i, 0 ≤ x i) →
        (Function.IsFixedPt
          (lpaaStep (1 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000)) x ↔ x = 0)) ∧
      IsDiscreteLocallyAsymptoticallyStable
        (lpaaStep (1 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
        lpaaExtinctionState ∧
      IsDiscreteGloballyAsymptoticallyStableIn
        (lpaaStep (1 / 2) (6053 / 10000) 0 (35 / 100) (99 / 10000) (28 / 10000))
        {x : Fin 4 → ℝ | ∀ i, 0 ≤ x i} lpaaExtinctionState :=
  ⟨lpaaSubcriticalBio_reproductionNumber_lt_one,
    fun _ hx ↦ isFixedPt_lpaaStep_nonneg_iff_eq_zero
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      lpaaSubcriticalBio_reproductionNumber_lt_one.le hx,
    isDiscreteLocallyAsymptoticallyStable_lpaaSubcriticalBio_extinction,
    isDiscreteGloballyAsymptoticallyStableIn_lpaaSubcriticalBio_extinction⟩

end BiologicalStabilityRegimes

end Papers.arxiv_2411_14603
