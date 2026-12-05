module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05235.Model
public import Papers.arxiv_2411_05235.Deterministic
public import Papers.arxiv_2411_05235.StochasticInvariance
public import Papers.arxiv_2411_05235.StochasticExtinction
public import Papers.arxiv_2411_05235.StochasticPersistence
public import Papers.arxiv_2411_05235.Fractional

/-!
# Source Discrepancy Counterexamples and Joint Table-1 Non-Vacuity Witnesses (`arXiv:2411.05235v1`)

Provides compiling genuine-carrier counterexamples for the compiled mathematical discrepancies
documented in `README.md#formalization-notes` and joint non-vacuity instantiations of the
deterministic, stochastic, and Caputo fractional AMR regimes on the *Escherichia coli*–colistin
parameters from Table 1 (`main.tex:591-598`):

1. **Printed persistence-level sign reversal (`main.tex:367, 377`)**:
   `stochPersistenceLevelPrinted_neg` proves that for *every* positive biological parameter tuple
   with `1 < stochThreshold N μ γ β σ`, the verbatim printed formula
   `stochPersistenceLevelPrinted N μ γ β ε σ` is strictly negative (hence outside `(0, N)`), while
   `stochPersistenceLevel_erratum_table1` instantiates this on the Table 1 persistence tuple
   (`N = 10^6`, `μ = 1/10`, `γ = 0`, `β = 5e-7`, `ε = 1e-6`, `σ = 1e-7`) where the printed formula
   is negative and the repaired `stochPersistenceLevel` lies in `(0, N)`.
2. **Fractional `(0, K_0^f)` positive invariance counterexample (`main.tex:439-505`)**:
   `not_frac_invariance_fracThreshold_table1` proves that on the Table 1 / Fig. 2(c) persistence
   parameters (`N = 10^6`, `μ = 1/10`, `γ = 1/5`, `β = 5e-7`, `ε = 1e-6`, `α = 7/10`, `R₀ = 1`),
   `fracThreshold = 5/3 < 250000 = fracEndemicEquilibrium` (`R₀ ∈ (0, 5/3)`), no Caputo IVP
   solution stays in `(0, fracThreshold)`, and the unique global `(0, N)` trajectory strictly
   exceeds `fracThreshold` at some `t ≥ 0` while remaining in `(0, N)`.
3. **Deterministic endemic Lyapunov omitted denominator factor (`main.tex:202`)**:
   `detLyapunovOp_detEndemicLyapunov_ne_omitted_factor_table1` instantiates the denominator
   discrepancy on the Table 1 persistence parameters at `R = 1`.
4. **Joint non-vacuity witnesses (`main.tex:591-598`)**:
   * `table1_extinction_joint_witness`: jointly satisfies `det_invariance`,
     `det_asymptotic_stability_zero`, `det_extinction`, `stoch_invariance`,
     `stoch_asymptotic_stability`, `stoch_extinction`, `frac_invariance_fracThreshold`,
     `frac_asymptotic_stability_zero`, and `frac_extinction` on the Table 1 extinction parameters
     (`γ = 3/2`, `σ = 1e-7`, `α = 7/10`, `R₀_frac = 1/6`).
   * `table1_persistence_joint_witness`: jointly satisfies `det_invariance`,
     `det_asymptotic_stability_endemic`, `det_persistence`, `stoch_invariance`,
     `stoch_persistence`, `stoch_stationary_distribution`, `frac_invariance_Ioo_N`,
     `frac_asymptotic_stability_endemic`, and `frac_persistence_Ioo_N` on the Table 1 persistence
     parameters (`γ = 1/5`, `σ = 1e-7`, `α = 7/10`, `R₀ = 1`).
   * `frac_persistence_fracThreshold_joint_witness`: jointly satisfies the sharp `(0, K_0^f)`
     fractional persistence and invariance conditions (`frac_invariance_fracThreshold` and
     `frac_persistence`) on biological parameters `N = 10, μ = 1/10, γ = 1/5, β = 1/20, ε = 1/2,
     α = 7/10, R₀ = 1`.

## Main declarations

* `Papers.arxiv_2411_05235.stochPersistenceLevelPrinted_neg`
* `Papers.arxiv_2411_05235.stochPersistenceLevel_erratum_table1`
* `Papers.arxiv_2411_05235.not_frac_invariance_fracThreshold_table1`
* `Papers.arxiv_2411_05235.detLyapunovOp_detEndemicLyapunov_ne_omitted_factor_table1`
* `Papers.arxiv_2411_05235.table1_extinction_joint_witness`
* `Papers.arxiv_2411_05235.table1_persistence_joint_witness`
* `Papers.arxiv_2411_05235.frac_persistence_fracThreshold_joint_witness`
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_05235

/-! ### 1. Universal & Table-1 Disproof of the Printed Persistence Level (`main.tex:377`) -/

section PersistenceLevelErratum

/-- Universal disproof of the printed formula `stochPersistenceLevelPrinted` (`main.tex:377`): for
every parameter tuple with `0 < N`, `0 < μ`, `0 ≤ γ`, `0 ≤ ε`, `0 < σ`, and
`1 < stochThreshold N μ γ β σ`, the printed expression is strictly negative and therefore outside
`(0, N)`. -/
theorem stochPersistenceLevelPrinted_neg {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : 1 < stochThreshold N μ γ β σ) :
    stochPersistenceLevelPrinted N μ γ β ε σ < 0 ∧
      stochPersistenceLevelPrinted N μ γ β ε σ ∉ Ioo 0 N := by
  have hgm : 0 < γ + μ := by linarith
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hK' : γ + μ + (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 < β * N := by
    rw [stochThreshold_def] at hK
    have h2gm : 0 < 2 * (γ + μ) := by linarith
    have hmul : 1 * (2 * (γ + μ)) < (β * N / (γ + μ) - σ ^ 2 * N ^ 2 / (2 * (γ + μ))) *
        (2 * (γ + μ)) := by gcongr
    have hrew : (β * N / (γ + μ) - σ ^ 2 * N ^ 2 / (2 * (γ + μ))) * (2 * (γ + μ)) =
        2 * (β * N) - σ ^ 2 * N ^ 2 := by field_simp
    linarith
  have hβ : 0 < β := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 := by positivity
    exact pos_of_mul_pos_left (by linarith : 0 < β * N) hN.le
  let D : ℝ := β ^ 2 - 2 * σ ^ 2 * (γ + μ)
  have hD_gt : (β - σ ^ 2 * N) ^ 2 < D := by dsimp [D]; nlinarith
  have hD_pos : 0 < D := lt_of_le_of_lt (sq_nonneg _) hD_gt
  have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have hsqrt_gt : |β - σ ^ 2 * N| < Real.sqrt D := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
  have hnum_neg : σ ^ 2 * N - β - Real.sqrt D < 0 := by
    have hle : σ ^ 2 * N - β ≤ |β - σ ^ 2 * N| := (abs_sub_comm β _).symm ▸ le_abs_self _
    linarith
  have hden_pos : 0 < σ ^ 2 + ε * β + ε * Real.sqrt D := by positivity
  have hneg : stochPersistenceLevelPrinted N μ γ β ε σ < 0 := by
    rw [stochPersistenceLevelPrinted_def]
    exact div_neg_of_neg_of_pos hnum_neg hden_pos
  exact ⟨hneg, fun hm ↦ hneg.not_ge hm.1.le⟩

/-- Concrete Table 1 persistence witness (`N = 10^6`, `μ = 1/10`, `γ = 0`, `β = 5e-7`, `ε = 1e-6`,
`σ = 1e-7`, matching Table 1 and Fig. 5 in `main.tex:591-597, 694`): `1 < stochThreshold`, the
printed persistence level is strictly negative, and the repaired `stochPersistenceLevel` lies
strictly in `(0, N)`. -/
theorem stochPersistenceLevel_erratum_table1 :
    let N : ℝ := (10 : ℝ) ^ 6
    let μ : ℝ := 1 / 10
    let γ : ℝ := 0
    let β : ℝ := 5 * (10 : ℝ) ^ (-7 : ℤ)
    let ε : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let σ : ℝ := (10 : ℝ) ^ (-7 : ℤ)
    1 < stochThreshold N μ γ β σ ∧
      stochPersistenceLevelPrinted N μ γ β ε σ < 0 ∧
      stochPersistenceLevelPrinted N μ γ β ε σ ∉ Ioo 0 N ∧
      stochPersistenceLevel N μ γ β ε σ ∈ Ioo 0 N := by
  intro N μ γ β ε σ
  have hK : 1 < stochThreshold N μ γ β σ := by
    dsimp [N, μ, γ, β, σ]
    rw [stochThreshold_def]
    norm_num
  obtain ⟨hneg, hnot⟩ := stochPersistenceLevelPrinted_neg (ε := ε)
    (by dsimp [N]; positivity) (by dsimp [μ]; positivity) (by dsimp [γ]; norm_num)
    (by dsimp [ε]; positivity) (by dsimp [σ]; positivity) hK
  have hmem := stochPersistenceLevel_mem_Ioo (β := β) (ε := ε)
    (by dsimp [N]; positivity) (by dsimp [μ]; positivity) (by dsimp [γ]; norm_num)
    (by dsimp [ε]; positivity) (by dsimp [σ]; positivity) hK
  exact ⟨hK, hneg, hnot, hmem⟩

end PersistenceLevelErratum

/-! ### 2. Genuine-Trajectory Counterexample to Fractional Invariance on `(0, K_0^f)` -/

section FractionalInvarianceErratum

private lemma table1_persistence_params :
    (0 : ℝ) < (10 : ℝ) ^ 6 ∧
      (0 : ℝ) < 1 / 10 ∧
      (0 : ℝ) ≤ 1 / 5 ∧
      (0 : ℝ) ≤ 5 * (10 : ℝ) ^ (-7 : ℤ) ∧
      (0 : ℝ) ≤ (10 : ℝ) ^ (-6 : ℤ) ∧
      (1 : ℝ) ∈ Ioo (0 : ℝ) ((10 : ℝ) ^ 6) ∧
      (1 : ℝ) < detThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) ∧
      fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) = 5 / 3 ∧
      detEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-6 : ℤ)) = 250000 ∧
      fracEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-6 : ℤ)) = 250000 := by
  rw [detThreshold_def, fracThreshold_def, detEndemicEquilibrium_def, fracEndemicEquilibrium_def,
    mem_Ioo]
  norm_num

/-- Concrete genuine-trajectory counterexample to unconditional invariance of `(0, K_0^f)`
(`main.tex:439-441`) on the Table 1 / Fig. 2(c) & Fig. 4(b) persistence parameters (`N = 10^6`,
`μ = 1/10`, `γ = 1/5`, `β = 5e-7`, `ε = 1e-6`, `α = 7/10`, `R₀ = 1`): `fracThreshold = 5/3`,
`fracEndemicEquilibrium = 250000`, `R₀ = 1 ∈ (0, 5/3)`, no Caputo IVP solution remains in
`(0, 5/3)`, and the unique global `(0, N)` Caputo trajectory `R` strictly exceeds `5/3` at some
`t ≥ 0` while remaining in `(0, N)`. -/
theorem not_frac_invariance_fracThreshold_table1 :
    fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) = 5 / 3 ∧
      fracEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-6 : ℤ)) = 250000 ∧
      (1 : ℝ) ∈ Ioo 0 (fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))) ∧
      (¬ ∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP (7 / 10)
        (amrDrift ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
          ((10 : ℝ) ^ (-6 : ℤ))) 1 R ∧
        ∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 (fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
          (5 * (10 : ℝ) ^ (-7 : ℤ)))) ∧
      (∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP (7 / 10)
        (amrDrift ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
          ((10 : ℝ) ^ (-6 : ℤ))) 1 R ∧
        (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 ((10 : ℝ) ^ 6)) ∧
        (∃ t ∈ Ici (0 : ℝ), fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
          (5 * (10 : ℝ) ^ (-7 : ℤ)) < R t) ∧
        Tendsto R atTop (𝓝 (fracEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
          (5 * (10 : ℝ) ^ (-7 : ℤ)) ((10 : ℝ) ^ (-6 : ℤ))))) := by
  obtain ⟨hN, hμ, hγ, -, hε, hR₀_N, -, hK_eq, -, hξ_eq⟩ := table1_persistence_params
  have hR₀_K : (1 : ℝ) ∈ Ioo 0
      (fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))) := by
    rw [hK_eq]; exact ⟨by norm_num, by norm_num⟩
  have hα0 : (0 : ℝ) < 7 / 10 := by norm_num
  have hα1 : (7 / 10 : ℝ) ≤ 1 := by norm_num
  have hK_gt : (1 : ℝ) < fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
      (5 * (10 : ℝ) ^ (-7 : ℤ)) := by rw [hK_eq]; norm_num
  obtain ⟨R, hsol, hmem_N, _⟩ :=
    frac_invariance_Ioo_N (β := 5 * (10 : ℝ) ^ (-7 : ℤ)) hα0 hα1 hN hμ hγ hε hR₀_N
  obtain ⟨_, htend⟩ := frac_persistence_Ioo_N hα0 hα1 hN hμ hγ hε hK_gt hR₀_N hsol
  have hK_lt_ξ : fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) <
      fracEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-6 : ℤ)) := by rw [hK_eq, hξ_eq]; norm_num
  obtain ⟨t, ht_ge, ht_gt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend.eventually (Ioi_mem_nhds hK_lt_ξ))).exists
  refine ⟨hK_eq, hξ_eq, hR₀_K, ?_, ⟨R, hsol, hmem_N, ⟨t, ht_ge, ht_gt⟩, htend⟩⟩
  rintro ⟨R', hsol', hmem'⟩
  have htend' := (frac_persistence_Ioo_N hα0 hα1 hN hμ hγ hε hK_gt hR₀_N hsol').2
  obtain ⟨t', ht'_ge, ht'_gt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (htend'.eventually (Ioi_mem_nhds hK_lt_ξ))).exists
  linarith [(hmem' t' ht'_ge).2,
    show fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) < R' t'
      from ht'_gt]

end FractionalInvarianceErratum

/-! ### 3. Deterministic Endemic Lyapunov Omitted-Factor Witness (`main.tex:202`) -/

section DeterministicDisplayErratum

/-- Concrete Table 1 persistence instantiation of the algebraic discrepancy in `main.tex:202`:
at `N = 10^6`, `μ = 1/10`, `γ = 1/5`, `β = 5e-7`, `ε = 1e-6`, `R = 1`, `detLyapunovOp` is
strictly negative while omitting the positive denominator factor `(N - R)` produces a strictly
different numerical value. -/
theorem detLyapunovOp_detEndemicLyapunov_ne_omitted_factor_table1 :
    let ξ := detEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
      ((10 : ℝ) ^ (-6 : ℤ))
    1 < detThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) ∧
      (1 : ℝ) ∈ Ioo 0 ((10 : ℝ) ^ 6) ∧ (1 : ℝ) ≠ ξ ∧
      detLyapunovOp ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-6 : ℤ)) (detEndemicLyapunov ((10 : ℝ) ^ 6) ξ) 1 < 0 ∧
      detLyapunovOp ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-6 : ℤ)) (detEndemicLyapunov ((10 : ℝ) ^ 6) ξ) 1 ≠
        (5 * (10 : ℝ) ^ (-7 : ℤ) * ((((10 : ℝ) ^ 6) - 1) / (1 + (10 : ℝ) ^ (-6 : ℤ) * 1)) -
          (1 / 5 + 1 / 10)) *
          (-(((10 : ℝ) ^ 6) ^ 2 / 1) * ((ξ - 1) / (((10 : ℝ) ^ 6) - ξ))) := by
  intro ξ
  obtain ⟨hN, hμ, hγ, -, hε, hR, hK, -, hξ_eq, -⟩ := table1_persistence_params
  have hne : (1 : ℝ) ≠ ξ := by dsimp [ξ]; rw [hξ_eq]; norm_num
  have hneg := detLyapunovOp_detEndemicLyapunov_neg hN hμ hγ hε hK hR hne
  have hid := (detLyapunovOp_detEndemicLyapunov hN hμ hγ hε hK hR).1
  refine ⟨hK, hR, hne, hneg, ?_⟩
  dsimp only [ξ]
  rw [hid, hξ_eq]
  norm_num

end DeterministicDisplayErratum

/-! ### 4. Joint Non-Vacuity Witnesses on Table 1 *E. coli*–Colistin Parameters -/

section JointNonVacuity

/-- Joint non-vacuity witness for the Table 1 *E. coli*–colistin extinction regime
(`main.tex:591-598`, Fig. 1 with `γ = 3/2`, `σ = 1e-7`, `α = 7/10`, `R₀_frac = 1/6 ∈ (0, K_0^f)`):
all parameter constraints of `det_invariance`, `det_asymptotic_stability_zero`, `det_extinction`,
`stoch_invariance`, `stoch_asymptotic_stability`, `stoch_extinction` (including `σ^2 * N ≤ β`
and `stochThreshold < 1`), `frac_invariance_fracThreshold`, `frac_asymptotic_stability_zero`, and
`frac_extinction` hold simultaneously on concrete biological values. -/
theorem table1_extinction_joint_witness :
    let N : ℝ := (10 : ℝ) ^ 6
    let μ : ℝ := 1 / 10
    let γ : ℝ := 3 / 2
    let β : ℝ := 5 * (10 : ℝ) ^ (-7 : ℤ)
    let ε : ℝ := (10 : ℝ) ^ (-6 : ℤ)
    let σ : ℝ := (10 : ℝ) ^ (-7 : ℤ)
    let α : ℝ := 7 / 10
    let R₀_ds : ℝ := N - 1
    let R₀_f : ℝ := 1 / 6
    let b := amrDrift N μ γ β ε
    let vol := amrVolatility N ε σ
    (detThreshold N μ γ β < 1 ∧ stochThreshold N μ γ β σ < 1 ∧ fracThreshold N μ γ β < 1 ∧
      σ ^ 2 * N ≤ β) ∧
      (∃ R : ℝ → ℝ, SolvesODE b R₀_ds R ∧ (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 N) ∧
        ∀ y : ℝ → ℝ, SolvesODE b R₀_ds y → EqOn y R (Ici 0)) ∧
      IsODEAsymptoticallyStable b (Ico 0 N) 0 ∧
      (∀ R : ℝ → ℝ, SolvesODE b R₀_ds R → Tendsto R atTop (𝓝 0)) ∧
      ExistsSDESolutionOn b vol (Ioo 0 N) R₀_ds ∧
      IsSDEAsymptoticallyStableInProb.{0} b vol (Ico 0 N) 0 ∧
      (∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {W R : ℝ≥0 → Ω → ℝ},
        IsItoProcess ℱ W P R (fun t ω ↦ b (R t ω)) (fun t ω ↦ vol (R t ω)) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) → (∀ᵐ ω ∂P, R 0 ω = R₀_ds) →
        P {ω | Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0)} = 1) ∧
      (∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α b R₀_f R ∧
        (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 (fracThreshold N μ γ β))) ∧
      IsCaputoAsymptoticallyStable α b (Ico 0 N) 0 ∧
      (∀ R : ℝ → ℝ, ODE.SolvesCaputoIVP α b R₀_f R → Tendsto R atTop (𝓝 0)) := by
  intro N μ γ β ε σ α R₀_ds R₀_f b vol
  have hN : 0 < N := by dsimp [N]; norm_num
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hγ : 0 ≤ γ := by dsimp [γ]; norm_num
  have hβ : 0 < β := by dsimp [β]; norm_num
  have hε : 0 ≤ ε := by dsimp [ε]; norm_num
  have hσ : 0 < σ := by dsimp [σ]; norm_num
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α ≤ 1 := by dsimp [α]; norm_num
  have hKd : detThreshold N μ γ β < 1 := by dsimp [N, μ, γ, β]; rw [detThreshold_def]; norm_num
  have hKs : stochThreshold N μ γ β σ < 1 := by
    dsimp [N, μ, γ, β, σ]; rw [stochThreshold_def]; norm_num
  have hKf : fracThreshold N μ γ β < 1 := by dsimp [N, μ, γ, β]; rw [fracThreshold_def]; norm_num
  have hβσ : σ ^ 2 * N ≤ β := by dsimp [N, β, σ]; norm_num
  have hR₀_ds : R₀_ds ∈ Ioo 0 N := by dsimp [R₀_ds, N]; exact ⟨by norm_num, by norm_num⟩
  have hR₀_f : R₀_f ∈ Ioo 0 (fracThreshold N μ γ β) := by
    dsimp [R₀_f, N, μ, γ, β]; rw [fracThreshold_def]; exact ⟨by norm_num, by norm_num⟩
  have hξ_le : fracEndemicEquilibrium N μ γ β ε ≤ fracThreshold N μ γ β := by
    dsimp [N, μ, γ, β, ε]; rw [fracEndemicEquilibrium_def, fracThreshold_def]; norm_num
  have hdet_inv := det_invariance hN hμ hγ hβ.le hε hR₀_ds
  have hdet_stab := det_asymptotic_stability_zero (ε := ε) hN hμ hγ hβ.le hε hKd
  have hdet_ext := (det_extinction (ε := ε) hN hμ hγ hβ.le hε hKd R₀_ds hR₀_ds).2
  have hst_inv := (stoch_invariance.{0} (β := β) hN hμ hγ hε hσ hR₀_ds).1
  have hst_stab := stoch_asymptotic_stability.{0} (β := β) hN hμ hγ hε hσ hKs
  have hfr_inv := frac_invariance_fracThreshold (α := α) hα0 hα1 hN hμ hγ hβ hε hξ_le hR₀_f
  have hfr_stab := frac_asymptotic_stability_zero (ε := ε) hα0 hα1 hN hμ hγ hβ.le hε hKf
  refine ⟨⟨hKd, hKs, hKf, hβσ⟩, hdet_inv, hdet_stab, hdet_ext, hst_inv, hst_stab,
    fun {Ω mΩ ℱ P W R} hR hIoo h0 ↦
      ((stoch_extinction.{0} hN hμ hγ hε hσ hKs hβσ hR₀_ds).2 hR hIoo h0).2.2.2,
    ⟨hfr_inv.choose, hfr_inv.choose_spec.1, hfr_inv.choose_spec.2.1⟩, hfr_stab, fun R hsol ↦
      frac_extinction hα0 hα1 hN hμ hγ hβ hε hKf hR₀_f hsol⟩

/-- Joint non-vacuity witness for the Table 1 *E. coli*–colistin persistence and stationary regime
(`main.tex:591-598`, Fig. 2 & Fig. 5 with `γ = 1/5`, `σ = 1e-7`, `α = 7/10`, `R₀ = 1`): jointly
instantiates `det_invariance`, `det_asymptotic_stability_endemic`, `det_persistence`,
`stoch_invariance`, `stoch_persistence`, `stoch_stationary_distribution`, `frac_invariance_Ioo_N`,
`frac_asymptotic_stability_endemic`, and `frac_persistence_Ioo_N`. -/
theorem table1_persistence_joint_witness :
    let b := amrDrift ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
      ((10 : ℝ) ^ (-6 : ℤ))
    let vol := amrVolatility ((10 : ℝ) ^ 6) ((10 : ℝ) ^ (-6 : ℤ)) ((10 : ℝ) ^ (-7 : ℤ))
    (1 < detThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ)) ∧
      1 < stochThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
        ((10 : ℝ) ^ (-7 : ℤ)) ∧
      1 < fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))) ∧
      (∃ R : ℝ → ℝ, SolvesODE b 1 R ∧ (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 ((10 : ℝ) ^ 6))) ∧
      IsODEAsymptoticallyStable b (Ioo 0 ((10 : ℝ) ^ 6))
        (detEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
          ((10 : ℝ) ^ (-6 : ℤ))) ∧
      (∀ R : ℝ → ℝ, SolvesODE b 1 R →
        Tendsto R atTop (𝓝 (detEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
          (5 * (10 : ℝ) ^ (-7 : ℤ)) ((10 : ℝ) ^ (-6 : ℤ))))) ∧
      ExistsSDESolutionOn b vol (Ioo 0 ((10 : ℝ) ^ 6)) 1 ∧
      (stochPersistenceLevel ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
          ((10 : ℝ) ^ (-6 : ℤ)) ((10 : ℝ) ^ (-7 : ℤ)) ∈ Ioo 0 ((10 : ℝ) ^ 6) ∧
        ∀ {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
          {W R : ℝ≥0 → Ω → ℝ},
          IsItoProcess ℱ W P R (fun t ω ↦ b (R t ω)) (fun t ω ↦ vol (R t ω)) →
          (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 ((10 : ℝ) ^ 6)) → (∀ᵐ ω ∂P, R 0 ω = 1) →
          (∀ᵐ ω ∂P, ∀ T : ℝ≥0, ∃ t ≥ T, R t ω =
            stochPersistenceLevel ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
              ((10 : ℝ) ^ (-6 : ℤ)) ((10 : ℝ) ^ (-7 : ℤ)))) ∧
      (∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
        let _ : MeasurableSpace Ω := mΩ
        ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 mΩ)
          (W R : ℝ≥0 → Ω → ℝ) (κ : ℝ → Kernel ℝ ℝ) (μ_inf : Measure ℝ)
          (_ : IsProbabilityMeasure μ_inf),
          IsItoProcess ℱ W P R (fun t ω ↦ b (R t ω)) (fun t ω ↦ vol (R t ω)) ∧
          (∀ t : ℝ≥0, P.map (R t) = κ (t : ℝ) 1) ∧ IsMarkovSemigroup κ ∧
          μ_inf (Ioo 0 ((10 : ℝ) ^ 6))ᶜ = 0 ∧ (∀ t : ℝ, 0 ≤ t → (κ t).Invariant μ_inf) ∧
          Tendsto (fun t : ℝ≥0 ↦ tvDist (P.map (R t)) μ_inf) atTop (𝓝 0)) ∧
      (∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP (7 / 10) b 1 R ∧
        (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 ((10 : ℝ) ^ 6))) ∧
      IsCaputoAsymptoticallyStable (7 / 10) b (Ioo 0 ((10 : ℝ) ^ 6))
        (fracEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5) (5 * (10 : ℝ) ^ (-7 : ℤ))
          ((10 : ℝ) ^ (-6 : ℤ))) ∧
      (∀ R : ℝ → ℝ, ODE.SolvesCaputoIVP (7 / 10) b 1 R →
        Tendsto R atTop (𝓝 (fracEndemicEquilibrium ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
          (5 * (10 : ℝ) ^ (-7 : ℤ)) ((10 : ℝ) ^ (-6 : ℤ))))) := by
  intro b vol
  obtain ⟨hN, hμ, hγ, hβ0, hε, hR₀, hKd, hK_eq, -, -⟩ := table1_persistence_params
  have hσ : (0 : ℝ) < (10 : ℝ) ^ (-7 : ℤ) := by norm_num
  have hα0 : (0 : ℝ) < 7 / 10 := by norm_num
  have hα1 : (7 / 10 : ℝ) ≤ 1 := by norm_num
  have hKs : (1 : ℝ) < stochThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
      (5 * (10 : ℝ) ^ (-7 : ℤ)) ((10 : ℝ) ^ (-7 : ℤ)) := by
    rw [stochThreshold_def]; norm_num
  have hKf : (1 : ℝ) < fracThreshold ((10 : ℝ) ^ 6) (1 / 10) (1 / 5)
      (5 * (10 : ℝ) ^ (-7 : ℤ)) := by rw [hK_eq]; norm_num
  have hdet_inv := det_invariance hN hμ hγ hβ0 hε hR₀
  have hdet_stab := det_asymptotic_stability_endemic hN hμ hγ hε hKd
  have hdet_pers := (det_persistence hN hμ hγ hε hKd).2 1 hR₀
  have hst_inv := (stoch_invariance.{0} (β := 5 * (10 : ℝ) ^ (-7 : ℤ)) hN hμ hγ hε hσ hR₀).1
  obtain ⟨Ω, mΩ, P, hP, ℱ, W, R_erg, hcW, κ, μ_inf, hμ_inf, -, -, -, hito,
    hmap, hmk, hsupp, hinv, -, htv⟩ :=
    stoch_stationary_distribution hN hμ hγ hε hσ hKs hR₀
  have hfr_inv := frac_invariance_Ioo_N (β := 5 * (10 : ℝ) ^ (-7 : ℤ)) hα0 hα1 hN hμ hγ hε hR₀
  have hfr_stab := frac_asymptotic_stability_endemic hα0 hα1 hN hμ hγ hε hKf
  refine ⟨⟨hKd, hKs, hKf⟩, ⟨hdet_inv.choose, hdet_inv.choose_spec.1, hdet_inv.choose_spec.2.1⟩,
    hdet_stab, hdet_pers.2, hst_inv,
    ⟨(stoch_persistence.{0} hN hμ hγ hε hσ hKs hR₀).1,
      fun {Ω' mΩ' ℱ' P' W' R'} hR' hIoo' h0' ↦
        ((stoch_persistence.{0} hN hμ hγ hε hσ hKs hR₀).2.2
          hR' hIoo' h0').2.2.2.2.2.2.1⟩,
    ⟨Ω, mΩ, P, hP, ℱ, W, R_erg, κ, μ_inf, hμ_inf, hito, hmap, hmk, hsupp, hinv, htv⟩,
    ⟨hfr_inv.choose, hfr_inv.choose_spec.1, hfr_inv.choose_spec.2.1⟩, hfr_stab,
    fun R hsol ↦ (frac_persistence_Ioo_N hα0 hα1 hN hμ hγ hε hKf hR₀ hsol).2⟩

/-- Joint non-vacuity witness for the sharp `(0, K_0^f)` fractional persistence theorem
(`frac_invariance_fracThreshold` and `frac_persistence`, `main.tex:542-548`) on the biological
parameter tuple `N = 10`, `μ = 1/10`, `γ = 1/5`, `β = 1/20`, `ε = 1/2`, `α = 7/10`, `R₀ = 1`. -/
theorem frac_persistence_fracThreshold_joint_witness :
    let N : ℝ := 10
    let μ : ℝ := 1 / 10
    let γ : ℝ := 1 / 5
    let β : ℝ := 1 / 20
    let ε : ℝ := 1 / 2
    let α : ℝ := 7 / 10
    let R₀ : ℝ := 1
    let b := amrDrift N μ γ β ε
    1 < fracThreshold N μ γ β ∧
      (β * N - γ - μ) / (β * N) - β / (γ + μ) < ε ∧
      ε < 1 ∧
      R₀ ∈ Ioo 0 (fracThreshold N μ γ β) ∧
      fracEndemicEquilibrium N μ γ β ε ∈ Ioo 0 (fracThreshold N μ γ β) ∧
      (∃ R : ℝ → ℝ, ODE.SolvesCaputoIVP α b R₀ R ∧
        (∀ t ∈ Ici (0 : ℝ), R t ∈ Ioo 0 (fracThreshold N μ γ β))) ∧
      (∀ R : ℝ → ℝ, ODE.SolvesCaputoIVP α b R₀ R →
        Tendsto R atTop (𝓝 (fracEndemicEquilibrium N μ γ β ε))) := by
  intro N μ γ β ε α R₀ b
  have hα0 : 0 < α := by dsimp [α]; norm_num
  have hα1 : α ≤ 1 := by dsimp [α]; norm_num
  have hN : 0 < N := by dsimp [N]; norm_num
  have hμ : 0 < μ := by dsimp [μ]; norm_num
  have hγ : 0 ≤ γ := by dsimp [γ]; norm_num
  have hβ : 0 < β := by dsimp [β]; norm_num
  have hε0 : 0 ≤ ε := by dsimp [ε]; norm_num
  have hK : 1 < fracThreshold N μ γ β := by dsimp [N, μ, γ, β]; rw [fracThreshold_def]; norm_num
  have hε_gt : (β * N - γ - μ) / (β * N) - β / (γ + μ) < ε := by dsimp [N, μ, γ, β, ε]; norm_num
  have hε_lt : ε < 1 := by dsimp [ε]; norm_num
  have hR₀ : R₀ ∈ Ioo 0 (fracThreshold N μ γ β) := by
    dsimp [R₀, N, μ, γ, β]; rw [fracThreshold_def]; exact ⟨by norm_num, by norm_num⟩
  have hp := frac_persistence hα0 hα1 hN hμ hγ hβ hε0 hK hε_gt
  exact ⟨hK, hε_gt, hε_lt, hR₀, hp.1, (hp.2 R₀ hR₀).1, (hp.2 R₀ hR₀).2⟩

end JointNonVacuity

end Papers.arxiv_2411_05235

end
end
