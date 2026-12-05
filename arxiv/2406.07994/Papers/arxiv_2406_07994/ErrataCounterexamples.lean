module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Rodenkirchen, A. Hoyer, "An Extension of
   Greenwood's Formula to Variances", arXiv:2406.07994, https://arxiv.org/abs/2406.07994.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2406_07994.UncensoredAsymptotics

import PaperLib.Probability.CentralLimitTheorem.RandomWeightLyapunov
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Counterexamples to Inner Summand Covariance and Candidate Variance Formulas

Provides Lean 4 proofs on canonical survival, matrix, and Gaussian carriers refuting the first two
families of statement discrepancies in `KM_Var.tex`
(`arXiv:2406.07994`):

1. **Nonzero off-diagonal covariance of inner Greenwood summands**: proves that for `N = 2`
i.i.d. draws from `tsiatisIndepLaw` on
   `t = ![1, 2]` conditioned via `ProbabilityTheory.cond` on the positive-probability (`32 / 81`)
   event `{0 < n_0 - d_0 ∧ 0 < n_1 - d_1}` (`cov[D_0, D_1; P] = -3 / 128 ≠ 0` with zero totalized
   divisions anywhere on the support), for `N = 2` i.i.d. uncensored draws uniform on `{1, 2, 3}`
   conditioned on `{0 < n_0 - d_0 ∧ 0 < n_1 - d_1}` (probability `5 / 9`, `cov = -1 / 25 ≠ 0`),
   and asymptotically under the multivariate delta limit of `(N * D_j)` (`cov = 27 / 16 ≠ 0` on
   `tsiatisIndepLaw`), the cross-covariances do not vanish.
2. **Discrepancy of `\hat{R}(t)` (`\label{eq:hatR}`, §4.2 `\Gamma_{\hat{A}}`)**: computes the
exact probability limit functional
   `paperGreenwoodVarLimit` of `N^3 * paperGreenwoodVarEst`, proves strict mismatch against
   `trueGreenwoodAsympVar` on `tsiatisIndepLaw` (`1039 / 648 ≠ 485 / 5184`), under complete
   observation (`S * (1 - S) * (1 - 2S)^2` vs `paperGreenwoodVarLimit` including `S = 1/2` where
   true variance vanishes while the paper limit is `1/2`, and finite-sample checks), nonzero
   `gammaAAsymp` (`-192 / 11 ≠ 0`), and nonzero discrepancy in `C_hat_j` variance
   (`729 / 16 ≠ 3321 / 64`).

Refutations of the one-sided confidence-interval quantile and observed Fisher sign are
formalized in `ErrataConfidenceAndFisher.lean`.

## Main declarations

- `Papers.arxiv_2406_07994.twoGrid`, `Papers.arxiv_2406_07994.tsiatisProdMeasure`,
  `Papers.arxiv_2406_07994.tsiatisZ`, `Papers.arxiv_2406_07994.tsiatisΔ`,
  `Papers.arxiv_2406_07994.tsiatisModel_hypotheses`: canonical i.i.d. `tsiatisIndepLaw` setup.
- `Papers.arxiv_2406_07994.greenwoodSummand`,
  `Papers.arxiv_2406_07994.greenwoodSummandCovMatrix`: finite-sample summand and asymptotic
  covariance matrix of `(N * D_j)`.
- `Papers.arxiv_2406_07994.paperGreenwoodVarLimit`,
  `Papers.arxiv_2406_07994.gammaAAsymp`: asymptotic probability limit of
  `N^3 * paperGreenwoodVarEst` and asymptotic `2 * cov(2 * log S_hat, log W_hat)`.
- `Papers.arxiv_2406_07994.erratum_cov2_finite_tsiatis`,
  `Papers.arxiv_2406_07994.erratum_cov2_finite_uncensored`,
  `Papers.arxiv_2406_07994.erratum_cov2_asymptotic`: refutations of `\label{eq:cov2}` and
  `\label{eq:hatB2}`.
- `Papers.arxiv_2406_07994.aemeasurable_paperGreenwoodVarEst_grid`,
  `Papers.arxiv_2406_07994.tendsto_prob_mul_cube_paperGreenwoodVarEst`,
  `Papers.arxiv_2406_07994.erratum_hatR_tsiatis`,
  `Papers.arxiv_2406_07994.erratum_hatR_uncensored_half`,
  `Papers.arxiv_2406_07994.erratum_hatR_uncensored_finite`,
  `Papers.arxiv_2406_07994.erratum_hatCj_variance`,
  `erratum_gammaA_nonzero`: refutations of `\label{eq:hatR}`, and `\Gamma_{\hat{A}} = 0`.

## Source correspondence

- `KM_Var.tex` (`arXiv:2406.07994`):
  - Appendix 2, `\label{eq:cov2}` and Section 4.3, `\label{eq:hatB2}`.
  - Section 3, Section 4.2 (`\Gamma_{\hat{A}}`), and Section 4.4.

## Formalization Notes

All declarations in this module formalize compiled-source statement discrepancies documented in
`README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2406_07994

section SharedTsiatisGridHelpers

/-- Two-point event grid `![1, 2]` used across the `tsiatisIndepLaw` witness and counterexamples.
-/
def twoGrid : Fin 2 → ℝ := ![1, 2]

/-- Definitional expansion of `twoGrid`. -/
theorem twoGrid_def : twoGrid = ![1, 2] := by rfl

/-- Strict monotonicity of `twoGrid`. -/
theorem twoGrid_strictMono : StrictMono twoGrid := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [twoGrid_def]

/-- Every point of `twoGrid` lies at or below horizon `2`. -/
theorem twoGrid_le_two : ∀ j, twoGrid j ≤ 2 := fun j ↦ by
  fin_cases j <;> norm_num [twoGrid_def]

/-- Infinite product measure of i.i.d. draws from `tsiatisIndepLaw`. -/
noncomputable def tsiatisProdMeasure : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ tsiatisIndepLaw

/-- Definitional expansion of `tsiatisProdMeasure`. -/
theorem tsiatisProdMeasure_def :
    tsiatisProdMeasure = Measure.infinitePi fun _ : ℕ ↦ tsiatisIndepLaw := by rfl

/-- Probability measure instance proof for `tsiatisProdMeasure`. -/
theorem isProbabilityMeasure_tsiatisProdMeasure : IsProbabilityMeasure tsiatisProdMeasure := by
  rw [tsiatisProdMeasure_def]; infer_instance

/-- Censored observation time `min T_i C_i` for coordinate `i` under `tsiatisProdMeasure`. -/
def tsiatisZ (i : ℕ) (ω : ℕ → ℝ × ℝ) : ℝ := censoredTime Prod.fst Prod.snd (ω i)

/-- Definitional expansion of `tsiatisZ`. -/
theorem tsiatisZ_def (i : ℕ) (ω : ℕ → ℝ × ℝ) :
    tsiatisZ i ω = censoredTime Prod.fst Prod.snd (ω i) := by rfl

/-- Event indicator `decide (T_i ≤ C_i)` for coordinate `i` under `tsiatisProdMeasure`. -/
noncomputable def tsiatisΔ (i : ℕ) (ω : ℕ → ℝ × ℝ) : Bool :=
  eventIndicator Prod.fst Prod.snd (ω i)

/-- Definitional expansion of `tsiatisΔ`. -/
theorem tsiatisΔ_def (i : ℕ) (ω : ℕ → ℝ × ℝ) :
    tsiatisΔ i ω = eventIndicator Prod.fst Prod.snd (ω i) := by rfl

private lemma tsiatisIndepLaw_zero_sub_one' (x : ℝ) (hx : x = 1 ∨ x = 2) :
    (tsiatisIndepLaw : Measure (ℝ × ℝ)).real
      {p : ℝ × ℝ | min p.1 p.2 = x ∧ decide (p.1 ≤ p.2) = true} =
      if x = 1 then 1 / 3 else 2 / 9 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | min p.1 p.2 = x ∧ decide (p.1 ≤ p.2) = true}
  have hm : MeasurableSet S := by
    have heq : S = {p : ℝ × ℝ | min p.1 p.2 = x} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
      ext p; simp [S, decide_eq_true_eq]
    rw [heq]
    exact (measurableSet_eq.preimage (measurable_fst.min measurable_snd)).inter
      (measurableSet_le measurable_fst measurable_snd)
  change (tsiatisIndepLaw : Measure (ℝ × ℝ)).real S = if x = 1 then 1 / 3 else 2 / 9
  rw [measureReal_def, tsiatisIndepLaw_eq_sum]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  rcases hx with rfl | rfl
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∉ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∉ S := by simp [S]; norm_num
    have h31 : ((3 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∉ S := by simp [S]; norm_num
    have h33 : ((3 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    simp only [Set.indicator_of_mem h11, Set.indicator_of_mem h12, Set.indicator_of_mem h13,
      Set.indicator_of_notMem h21, Set.indicator_of_notMem h22, Set.indicator_of_notMem h23,
      Set.indicator_of_notMem h31, Set.indicator_of_notMem h32, Set.indicator_of_notMem h33,
      Pi.one_apply, mul_one, mul_zero, add_zero]
    norm_num [ENNReal.toReal_add]
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∉ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∈ S := by simp [S]; norm_num
    have h31 : ((3 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∉ S := by simp [S]; norm_num
    have h33 : ((3 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    simp only [Set.indicator_of_notMem h11, Set.indicator_of_notMem h12,
      Set.indicator_of_notMem h13, Set.indicator_of_notMem h21, Set.indicator_of_mem h22,
      Set.indicator_of_mem h23, Set.indicator_of_notMem h31, Set.indicator_of_notMem h32,
      Set.indicator_of_notMem h33, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    norm_num [ENNReal.toReal_add]

private lemma tsiatisIndepLaw_atRisk' (u : ℝ) (hu : u = 1 ∨ u = 2) :
    (tsiatisIndepLaw : Measure (ℝ × ℝ)).real {p : ℝ × ℝ | u ≤ min p.1 p.2} =
      if u = 1 then 1 else 4 / 9 := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | u ≤ min p.1 p.2}
  have hm : MeasurableSet S :=
    measurableSet_le measurable_const (measurable_fst.min measurable_snd)
  change (tsiatisIndepLaw : Measure (ℝ × ℝ)).real S = if u = 1 then 1 else 4 / 9
  rw [measureReal_def, tsiatisIndepLaw_eq_sum]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm, smul_eq_mul]
  rcases hu with rfl | rfl
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    have h31 : ((3 : ℝ), (1 : ℝ)) ∈ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h33 : ((3 : ℝ), (3 : ℝ)) ∈ S := by simp [S]
    simp only [Set.indicator_of_mem h11, Set.indicator_of_mem h12, Set.indicator_of_mem h13,
      Set.indicator_of_mem h21, Set.indicator_of_mem h22, Set.indicator_of_mem h23,
      Set.indicator_of_mem h31, Set.indicator_of_mem h32, Set.indicator_of_mem h33,
      Pi.one_apply, mul_one]
    norm_num [ENNReal.toReal_add]
  · have h11 : ((1 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h12 : ((1 : ℝ), (2 : ℝ)) ∉ S := by simp [S]
    have h13 : ((1 : ℝ), (3 : ℝ)) ∉ S := by simp [S]
    have h21 : ((2 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ S := by simp [S]
    have h23 : ((2 : ℝ), (3 : ℝ)) ∈ S := by simp [S]; norm_num
    have h31 : ((3 : ℝ), (1 : ℝ)) ∉ S := by simp [S]
    have h32 : ((3 : ℝ), (2 : ℝ)) ∈ S := by simp [S]; norm_num
    have h33 : ((3 : ℝ), (3 : ℝ)) ∈ S := by simp [S]; norm_num
    simp only [Set.indicator_of_notMem h11, Set.indicator_of_notMem h12,
      Set.indicator_of_notMem h13, Set.indicator_of_notMem h21, Set.indicator_of_mem h22,
      Set.indicator_of_mem h23, Set.indicator_of_notMem h31, Set.indicator_of_mem h32,
      Set.indicator_of_mem h33, Pi.one_apply, mul_one, mul_zero, add_zero, zero_add]
    norm_num [ENNReal.toReal_add]

/-- Exact survival-model verification for i.i.d. draws `(tsiatisZ i, tsiatisΔ i)` from
`tsiatisProdMeasure` on `twoGrid = ![1, 2]`: measurability, i.i.d. property, grid support up to
`2`, `atRiskProb = ![1, 4 / 9]`, and `eventProb = ![1 / 3, 2 / 9]`. -/
theorem tsiatisModel_hypotheses :
    Measurable (tsiatisZ 0) ∧ Measurable (tsiatisΔ 0) ∧
    iIndepFun (fun i ω ↦ (tsiatisZ i ω, tsiatisΔ i ω)) tsiatisProdMeasure ∧
    (∀ i, IdentDistrib (fun ω ↦ (tsiatisZ i ω, tsiatisΔ i ω))
      (fun ω ↦ (tsiatisZ 0 ω, tsiatisΔ 0 ω)) tsiatisProdMeasure tsiatisProdMeasure) ∧
    (∀ᵐ ω ∂tsiatisProdMeasure, tsiatisΔ 0 ω = true → tsiatisZ 0 ω ≤ 2 →
      tsiatisZ 0 ω ∈ Set.range twoGrid) ∧
    atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure = ![1, 4 / 9] ∧
    eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure = ![1 / 3, 2 / 9] := by
  have hZ0 : Measurable (tsiatisZ 0) :=
    (measurable_censoredTime measurable_fst measurable_snd).comp (measurable_pi_apply 0)
  have hΔ0 : Measurable (tsiatisΔ 0) :=
    (measurable_eventIndicator measurable_fst measurable_snd).comp (measurable_pi_apply 0)
  have hmap : ∀ i : ℕ, tsiatisProdMeasure.map (fun ω ↦ ω i) = tsiatisIndepLaw :=
    fun i ↦ Measure.infinitePi_map_eval (fun _ ↦ tsiatisIndepLaw) i
  have hobs : (fun i ω ↦ (tsiatisZ i ω, tsiatisΔ i ω)) =
      fun i ω ↦ censoredObs Prod.fst Prod.snd (ω i) := by
    ext i ω <;> simp [tsiatisZ, tsiatisΔ, censoredObs_apply]
  have hindep : iIndepFun (fun i ω ↦ (tsiatisZ i ω, tsiatisΔ i ω)) tsiatisProdMeasure := by
    rw [hobs]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ tsiatisIndepLaw)
      (X := fun _ p ↦ censoredObs Prod.fst Prod.snd p)
      (fun _ ↦ measurable_censoredObs measurable_fst measurable_snd)
  have hident : ∀ i, IdentDistrib (fun ω ↦ (tsiatisZ i ω, tsiatisΔ i ω))
      (fun ω ↦ (tsiatisZ 0 ω, tsiatisΔ 0 ω)) tsiatisProdMeasure tsiatisProdMeasure := fun i ↦ by
    have h0 : (fun ω ↦ (tsiatisZ 0 ω, tsiatisΔ 0 ω)) =
        fun ω ↦ censoredObs Prod.fst Prod.snd (ω 0) :=
      funext fun ω ↦ (censoredObs_apply Prod.fst Prod.snd (ω 0)).symm
    have hi : (fun ω ↦ (tsiatisZ i ω, tsiatisΔ i ω)) =
        fun ω ↦ censoredObs Prod.fst Prod.snd (ω i) :=
      funext fun ω ↦ (censoredObs_apply Prod.fst Prod.snd (ω i)).symm
    rw [h0, hi]
    refine ⟨(measurable_censoredObs measurable_fst measurable_snd).comp
        (measurable_pi_apply i) |>.aemeasurable,
      (measurable_censoredObs measurable_fst measurable_snd).comp
        (measurable_pi_apply 0) |>.aemeasurable, ?_⟩
    change tsiatisProdMeasure.map ((censoredObs Prod.fst Prod.snd) ∘ fun ω ↦ ω i) =
      tsiatisProdMeasure.map ((censoredObs Prod.fst Prod.snd) ∘ fun ω ↦ ω 0)
    rw [← AEMeasurable.map_map_of_aemeasurable
        (measurable_censoredObs measurable_fst measurable_snd).aemeasurable
        (measurable_pi_apply i).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable
        (measurable_censoredObs measurable_fst measurable_snd).aemeasurable
        (measurable_pi_apply 0).aemeasurable,
      hmap i, hmap 0]
  have hcov : ∀ᵐ ω ∂tsiatisProdMeasure, tsiatisΔ 0 ω = true → tsiatisZ 0 ω ≤ 2 →
      tsiatisZ 0 ω ∈ Set.range twoGrid := by
    have hnull0 := tsiatisLaws_compl_grid_eq_zero.1
    have hpre : tsiatisProdMeasure
        {ω | ¬ (tsiatisΔ 0 ω = true → tsiatisZ 0 ω ≤ 2 → tsiatisZ 0 ω ∈ Set.range twoGrid)} =
        0 := by
      refine measure_mono_null (t := (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹' ({1, 2, 3} ×ˢ {1, 2, 3})ᶜ)
        (fun ω hω ↦ ?_) ?_
      · simp only [Set.mem_ofPred_eq, not_imp] at hω
        obtain ⟨hδ, hZle, hnot⟩ := hω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_prod, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rintro ⟨(h1 | h1 | h1), (h2 | h2 | h2)⟩
        · exact hnot ⟨0, by simp [tsiatisZ, censoredTime_apply, h1, h2, twoGrid]⟩
        · exact hnot ⟨0, by simp [tsiatisZ, censoredTime_apply, h1, h2, twoGrid]⟩
        · exact hnot ⟨0, by simp [tsiatisZ, censoredTime_apply, h1, h2, twoGrid]⟩
        · simp [tsiatisΔ, eventIndicator_apply, h1, h2] at hδ
        · exact hnot ⟨1, by simp [tsiatisZ, censoredTime_apply, h1, h2, twoGrid]⟩
        · exact hnot ⟨1, by simp [tsiatisZ, censoredTime_apply, h1, h2, twoGrid]; norm_num⟩
        · norm_num [tsiatisΔ, eventIndicator_apply, h1, h2] at hδ
        · norm_num [tsiatisΔ, eventIndicator_apply, h1, h2] at hδ
        · norm_num [tsiatisZ, censoredTime_apply, h1, h2] at hZle
      · rw [← Measure.map_apply (measurable_pi_apply 0)
            (((Set.toFinite ({1, 2, 3} : Set ℝ)).measurableSet.prod
              (Set.toFinite ({1, 2, 3} : Set ℝ)).measurableSet).compl),
          hmap 0]
        exact hnull0
    exact ae_iff.mpr hpre
  have hy_vals : atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure = ![1, 4 / 9] := by
    ext j
    rw [atRiskProb_def]
    have hpre : {ω | twoGrid j ≤ tsiatisZ 0 ω} =
        (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹' {p : ℝ × ℝ | twoGrid j ≤ min p.1 p.2} := by
      ext ω; simp [tsiatisZ, censoredTime_apply]
    have hm_set : MeasurableSet {p : ℝ × ℝ | twoGrid j ≤ min p.1 p.2} :=
      measurableSet_le measurable_const (measurable_fst.min measurable_snd)
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hm_set, hmap 0]
    fin_cases j
    · simpa [twoGrid] using tsiatisIndepLaw_atRisk' 1 (Or.inl rfl)
    · simpa [twoGrid] using tsiatisIndepLaw_atRisk' 2 (Or.inr rfl)
  have hπ_vals :
      eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure = ![1 / 3, 2 / 9] := by
    ext j
    rw [eventProb_def]
    have hpre : {ω | tsiatisZ 0 ω = twoGrid j ∧ tsiatisΔ 0 ω = true} =
        (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹'
          {p : ℝ × ℝ | min p.1 p.2 = twoGrid j ∧ decide (p.1 ≤ p.2) = true} := by
      ext ω; simp [tsiatisZ, tsiatisΔ, censoredTime_apply, eventIndicator_apply]
    have hm_set :
        MeasurableSet {p : ℝ × ℝ | min p.1 p.2 = twoGrid j ∧ decide (p.1 ≤ p.2) = true} := by
      have heq : {p : ℝ × ℝ | min p.1 p.2 = twoGrid j ∧ decide (p.1 ≤ p.2) = true} =
          {p : ℝ × ℝ | min p.1 p.2 = twoGrid j} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
        ext p; simp [decide_eq_true_eq]
      rw [heq]
      exact (measurableSet_eq.preimage (measurable_fst.min measurable_snd)).inter
        (measurableSet_le measurable_fst measurable_snd)
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hm_set, hmap 0]
    fin_cases j
    · simpa [twoGrid] using tsiatisIndepLaw_zero_sub_one' 1 (Or.inl rfl)
    · simpa [twoGrid] using tsiatisIndepLaw_zero_sub_one' 2 (Or.inr rfl)
  exact ⟨hZ0, hΔ0, hindep, hident, hcov, hy_vals, hπ_vals⟩

end SharedTsiatisGridHelpers

local instance instIsProbabilityMeasureTsiatisProdMeasure :
    IsProbabilityMeasure tsiatisProdMeasure := isProbabilityMeasure_tsiatisProdMeasure

section Erratum1CovarianceOfSummands

/-- Finite-sample inner Greenwood summand `D(u) = d(u) / (Y(u) * (Y(u) - d(u)))`. -/
noncomputable def greenwoodSummand {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) : ℝ :=
  (eventCountAt t δ u : ℝ) /
    ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ)))

/-- Definitional expansion of `greenwoodSummand`. -/
theorem greenwoodSummand_def {ι : Type*} [Fintype ι]
    (t : ι → ℝ) (δ : ι → Bool) (u : ℝ) :
    greenwoodSummand t δ u = (eventCountAt t δ u : ℝ) /
      ((atRiskCount t u : ℝ) * ((atRiskCount t u : ℝ) - (eventCountAt t δ u : ℝ))) := by rfl

/-- Vector of scaled finite-sample summands `(N * D(t j))_{j : Fin k}` in
`EuclideanSpace ℝ (Fin k)`. -/
noncomputable def greenwoodSummandVec {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦
    (N : ℝ) * greenwoodSummand (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j)

theorem greenwoodSummandVec_apply {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) (N : ℕ) (ω : Ω) (j : Fin k) :
    greenwoodSummandVec t Z Δ N ω j =
      (N : ℝ) * greenwoodSummand (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) := by rfl

/-- Coordinate ratio map `v ↦ (π_j / (y_j * (y_j - π_j)))_{j : Fin k}` for Greenwood summands. -/
noncomputable def greenwoodSummandMap {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) :
    EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun j ↦ v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)))

theorem greenwoodSummandMap_apply {k : ℕ} (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) (j : Fin k) :
    greenwoodSummandMap v j =
      v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j))) := by rfl

/-- Exact Jacobian matrix of `greenwoodSummandMap` at `(y, π)`. -/
noncomputable def greenwoodSummandJacobian {k : ℕ} (y π : Fin k → ℝ) :
    Matrix (Fin k) (Fin k ⊕ Fin k) ℝ :=
  fun i s ↦ match s with
  | Sum.inl j => if i = j then 1 / y i ^ 2 - 1 / (y i - π i) ^ 2 else 0
  | Sum.inr j => if i = j then 1 / (y i - π i) ^ 2 else 0

theorem greenwoodSummandJacobian_inl {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    greenwoodSummandJacobian y π i (Sum.inl j) =
      if i = j then 1 / y i ^ 2 - 1 / (y i - π i) ^ 2 else 0 := by rfl

theorem greenwoodSummandJacobian_inr {k : ℕ} (y π : Fin k → ℝ) (i j : Fin k) :
    greenwoodSummandJacobian y π i (Sum.inr j) =
      if i = j then 1 / (y i - π i) ^ 2 else 0 := by rfl

/-- Exact asymptotic covariance matrix `J_D * survCovMatrix y π * J_Dᵀ` of `√N (N D - D_true)`. -/
noncomputable def greenwoodSummandCovMatrix {k : ℕ} (y π : Fin k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  greenwoodSummandJacobian y π * survCovMatrix y π * (greenwoodSummandJacobian y π).transpose

/-- Definitional expansion of `greenwoodSummandCovMatrix`. -/
theorem greenwoodSummandCovMatrix_def {k : ℕ} (y π : Fin k → ℝ) :
    greenwoodSummandCovMatrix y π =
      greenwoodSummandJacobian y π * survCovMatrix y π * (greenwoodSummandJacobian y π).transpose :=
  by rfl

private lemma measurable_greenwoodSummandMap {k : ℕ} :
    Measurable (greenwoodSummandMap (k := k)) := by
  have hcomp : (greenwoodSummandMap (k := k)) = WithLp.toLp 2 ∘
      fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
        fun j ↦ v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j))) := rfl
  rw [hcomp]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  have hproj : ∀ s : Fin k ⊕ Fin k,
      Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable
  exact (hproj (Sum.inr j)).div ((hproj (Sum.inl j)).mul ((hproj (Sum.inl j)).sub
    (hproj (Sum.inr j))))

private lemma greenwoodSummandVec_eq_map {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) {N : ℕ} (hN : 1 ≤ N) (ω : Ω) :
    greenwoodSummandVec t Z Δ N ω = greenwoodSummandMap (empiricalCountsVec t Z Δ N ω) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  ext j
  rw [greenwoodSummandVec_apply, greenwoodSummandMap_apply, greenwoodSummand_def,
    empiricalCountsVec_inl, empiricalCountsVec_inr, yHatAt_def, piHatAt_def, Fintype.card_fin]
  set d : ℝ := (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ)
  set y : ℝ := (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ)
  by_cases hy0 : y = 0
  · simp [hy0]
  · by_cases hyd : y - d = 0
    · have hdiv0 : y / (N : ℝ) - d / (N : ℝ) = 0 := by rw [← sub_div, hyd, zero_div]
      simp [hyd, hdiv0]
    · have hy' : y / (N : ℝ) ≠ 0 := div_ne_zero hy0 hNne
      have hyd' : y / (N : ℝ) - d / (N : ℝ) ≠ 0 := by
        rw [← sub_div]; exact div_ne_zero hyd hNne
      field_simp [hy0, hyd, hy', hyd', hNne]

private lemma hasFDerivAt_greenwoodSummandMap {k : ℕ} (y π : Fin k → ℝ)
    (hy : ∀ j, y j ≠ 0) (hysub : ∀ j, y j - π j ≠ 0) :
    HasFDerivAt greenwoodSummandMap
      (LinearMap.toContinuousLinearMap (greenwoodSummandJacobian y π).toEuclideanLin)
      (populationCountsVec y π) := by
  let p := populationCountsVec y π
  let projL (u : Fin k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl u)
  let projR (u : Fin k) : EuclideanSpace ℝ (Fin k ⊕ Fin k) →L[ℝ] ℝ :=
    EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr u)
  have hcoord : ∀ j : Fin k, HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
        v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j))))
      ((1 / y j ^ 2 - 1 / (y j - π j) ^ 2) • projL j + (1 / (y j - π j) ^ 2) • projR j) p := by
    intro j
    have hnum : HasFDerivAt (fun v ↦ v (Sum.inr j)) (projR j) p := (projR j).hasFDerivAt
    have hden1 : HasFDerivAt (fun v ↦ v (Sum.inl j)) (projL j) p := (projL j).hasFDerivAt
    have hden2 : HasFDerivAt (fun v ↦ v (Sum.inl j) - v (Sum.inr j)) (projL j - projR j) p :=
      (projL j).hasFDerivAt.sub (projR j).hasFDerivAt
    have hp_ne : p (Sum.inl j) * (p (Sum.inl j) - p (Sum.inr j)) ≠ 0 := by
      simp only [p, populationCountsVec_inl, populationCountsVec_inr]
      exact mul_ne_zero (hy j) (hysub j)
    have hmul := hnum.mul ((hasFDerivAt_inv hp_ne).comp p (hden1.mul hden2))
    have hdiv_eq : (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
          v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)))) =
        fun v ↦ v (Sum.inr j) * (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)))⁻¹ := by
      ext v; exact div_eq_mul_inv _ _
    rw [hdiv_eq]
    refine hmul.congr_fderiv ?_
    ext h
    simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, Pi.mul_apply, smul_eq_mul,
      EuclideanSpace.coe_proj, projL, projR, p, populationCountsVec_inl, populationCountsVec_inr]
    have hyj := hy j
    have hys := hysub j
    field_simp [hyj, hys]
    ring
  have hpi := hasFDerivAt_pi.mpr hcoord
  have htoLp := (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2
    (fun j ↦ p (Sum.inr j) / (p (Sum.inl j) * (p (Sum.inl j) - p (Sum.inr j))))).comp p hpi
  refine htoLp.congr_fderiv ?_
  ext h i
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  change (1 / y i ^ 2 - 1 / (y i - π i) ^ 2) * h (Sum.inl i) +
      (1 / (y i - π i) ^ 2) * h (Sum.inr i) =
    (∑ j : Fin k, greenwoodSummandJacobian y π i (Sum.inl j) * h (Sum.inl j)) +
      ∑ j : Fin k, greenwoodSummandJacobian y π i (Sum.inr j) * h (Sum.inr j)
  simp only [greenwoodSummandJacobian_inl, greenwoodSummandJacobian_inr, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma integrable_of_bound_const {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (f : α → ℝ) (hm : AEMeasurable f μ) (C : ℝ) (hb : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hm.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
    simpa [Real.norm_eq_abs] using hb x)

private def goodRiskSet : Set (Fin 2 → ℝ × ℝ) :=
  {ω | 0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 -
         eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
           (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1 ∧
       0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 -
         eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
           (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2}

private lemma measurable_atRiskCount_piFinTwo (u : ℝ) :
    Measurable fun ω : Fin 2 → ℝ × ℝ ↦
      atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u := by
  have heq : (fun ω : Fin 2 → ℝ × ℝ ↦
      atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u) =
      fun ω ↦ ∑ i : Fin 2, if u ≤ censoredTime Prod.fst Prod.snd (ω i) then 1 else 0 := by
    ext ω; rw [atRiskCount_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hiZ : Measurable fun ω : Fin 2 → ℝ × ℝ ↦ censoredTime Prod.fst Prod.snd (ω i) :=
    (measurable_censoredTime measurable_fst measurable_snd).comp (measurable_pi_apply i)
  exact measurable_const.ite (measurableSet_le measurable_const hiZ) measurable_const

private lemma measurable_eventCountAt_piFinTwo (u : ℝ) :
    Measurable fun ω : Fin 2 → ℝ × ℝ ↦
      eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u := by
  have heq : (fun ω : Fin 2 → ℝ × ℝ ↦
      eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u) =
      fun ω ↦ ∑ i : Fin 2, if censoredTime Prod.fst Prod.snd (ω i) = u ∧
        eventIndicator Prod.fst Prod.snd (ω i) = true then 1 else 0 := by
    ext ω; rw [eventCountAt_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hiZ : Measurable fun ω : Fin 2 → ℝ × ℝ ↦ censoredTime Prod.fst Prod.snd (ω i) :=
    (measurable_censoredTime measurable_fst measurable_snd).comp (measurable_pi_apply i)
  have hiΔ : Measurable fun ω : Fin 2 → ℝ × ℝ ↦ eventIndicator Prod.fst Prod.snd (ω i) :=
    (measurable_eventIndicator measurable_fst measurable_snd).comp (measurable_pi_apply i)
  exact measurable_const.ite ((measurableSet_eq.preimage hiZ).inter
    (measurableSet_eq.preimage hiΔ)) measurable_const

private lemma measurableSet_goodRiskSet : MeasurableSet goodRiskSet := by
  have hm (u : ℝ) : MeasurableSet {ω : Fin 2 → ℝ × ℝ |
      0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u -
        eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
          (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u} :=
    measurableSet_lt measurable_const
      ((measurable_atRiskCount_piFinTwo u).sub (measurable_eventCountAt_piFinTwo u))
  exact (hm 1).inter (hm 2)

private lemma measurable_greenwoodSummand_piFinTwo (u : ℝ) :
    Measurable fun ω : Fin 2 → ℝ × ℝ ↦
      greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u := by
  have hm_ev : Measurable fun ω : Fin 2 → ℝ × ℝ ↦
      (eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_eventCountAt_piFinTwo u)
  have hm_risk : Measurable fun ω : Fin 2 → ℝ × ℝ ↦
      (atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_atRiskCount_piFinTwo u)
  have heq : (fun ω : Fin 2 → ℝ × ℝ ↦
      greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u) =
      fun ω ↦ (eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
          (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u : ℝ) /
        ((atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u : ℝ) *
          ((atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u : ℝ) -
            (eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
              (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u : ℝ))) := by
    ext ω; rw [greenwoodSummand_def]
  rw [heq]
  exact hm_ev.div (hm_risk.mul (hm_risk.sub hm_ev))

private lemma greenwoodSummand_piFinTwo_bound (u : ℝ) (ω : Fin 2 → ℝ × ℝ) :
    |greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
      (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u| ≤ 2 := by
  rw [greenwoodSummand_def]
  have hd_le_y := eventCountAt_le_atRiskCount
    (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
    (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u
  have hy_le_2 : atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u ≤ 2 :=
    (atRiskCount_le_card _ u).trans_eq (Fintype.card_fin 2)
  generalize eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
    (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u = d at hd_le_y ⊢
  generalize atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) u = y at hd_le_y hy_le_2 ⊢
  have h1 : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  have h2 : y = 0 ∨ y = 1 ∨ y = 2 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;> first | omega | norm_num

private lemma indicator_goodRiskSet_apply {f : (Fin 2 → ℝ × ℝ) → ℝ} (p q : ℝ × ℝ) :
    goodRiskSet.indicator f ![p, q] =
      if 0 < ((if (1 : ℝ) ≤ min p.1 p.2 then 1 else 0) + if 1 ≤ min q.1 q.2 then 1 else 0) -
            ((if min p.1 p.2 = 1 ∧ p.1 ≤ p.2 then 1 else 0) +
              if min q.1 q.2 = 1 ∧ q.1 ≤ q.2 then 1 else 0) ∧
          0 < ((if (2 : ℝ) ≤ min p.1 p.2 then 1 else 0) + if 2 ≤ min q.1 q.2 then 1 else 0) -
            ((if min p.1 p.2 = 2 ∧ p.1 ≤ p.2 then 1 else 0) +
              if min q.1 q.2 = 2 ∧ q.1 ≤ q.2 then 1 else 0)
      then f ![p, q] else 0 := by
  have hmem : ![p, q] ∈ goodRiskSet ↔
      0 < ((if (1 : ℝ) ≤ min p.1 p.2 then 1 else 0) + if 1 ≤ min q.1 q.2 then 1 else 0) -
          ((if min p.1 p.2 = 1 ∧ p.1 ≤ p.2 then 1 else 0) +
            if min q.1 q.2 = 1 ∧ q.1 ≤ q.2 then 1 else 0) ∧
      0 < ((if (2 : ℝ) ≤ min p.1 p.2 then 1 else 0) + if 2 ≤ min q.1 q.2 then 1 else 0) -
          ((if min p.1 p.2 = 2 ∧ p.1 ≤ p.2 then 1 else 0) +
            if min q.1 q.2 = 2 ∧ q.1 ≤ q.2 then 1 else 0) := by
    simp only [goodRiskSet, Set.mem_ofPred_eq, atRiskCount_def, eventCountAt_def,
      Finset.card_filter, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      censoredTime_apply, eventIndicator_apply, decide_eq_true_eq]
    rfl
  by_cases h : ![p, q] ∈ goodRiskSet
  · rw [Set.indicator_of_mem h, ite_eq_left (hmem.mp h)]
  · rw [Set.indicator_of_notMem h, ite_eq_right (fun hc ↦ h (hmem.mpr hc))]

private lemma integral_cond_eq_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) (f : α → ℝ) :
    ∫ ω, f ω ∂μ[|s] = (∫ ω, s.indicator f ω ∂μ) / μ.real s := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hs,
    ENNReal.toReal_inv, measureReal_def, smul_eq_mul, inv_mul_eq_div]

private lemma measureReal_eq_integral_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s : Set α} (hs : MeasurableSet s) :
    μ.real s = ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := by
  rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_piFinTwo_eq {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    (f : (Fin 2 → ℝ × ℝ) → ℝ) (hm : Measurable f) (C : ℝ) (hb : ∀ ω, |f ω| ≤ C) :
    ∫ ω, f ω ∂(Measure.pi fun _ ↦ μ) = ∫ p, (∫ q, f ![p, q] ∂μ) ∂μ := by
  let e : (Fin 2 → ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := MeasurableEquiv.piFinTwo (fun _ ↦ ℝ × ℝ)
  have hmp : MeasurePreserving e (Measure.pi fun _ : Fin 2 ↦ μ) (μ.prod μ) := by
    simpa [e] using measurePreserving_piFinTwo (fun _ : Fin 2 ↦ μ)
  have heq : f = fun ω ↦ f (e.symm (e ω)) :=
    funext fun ω ↦ congrArg f (e.symm_apply_apply ω).symm
  have hf_int : Integrable (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (e.symm pq)) (μ.prod μ) :=
    integrable_of_bound_const _ (hm.comp e.symm.measurable).aemeasurable C
      fun pq ↦ hb (e.symm pq)
  conv_lhs => rw [heq]; dsimp only
  rw [hmp.integral_comp' (fun pq : (ℝ × ℝ) × (ℝ × ℝ) ↦ f (e.symm pq)),
    integral_prod _ hf_int]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun q ↦ ?_)
  have hsym : e.symm (p, q) = ![p, q] := by
    funext i; fin_cases i <;> rfl
  dsimp only
  rw [hsym]

private lemma tsiatisIndepLaw_eval_sum {f : ℝ × ℝ → ℝ} :
    ∫ p, f p ∂tsiatisIndepLaw =
      (f (1, 1) + f (1, 2) + f (1, 3) +
       f (2, 1) + f (2, 2) + f (2, 3) +
       f (3, 1) + f (3, 2) + f (3, 3)) / 9 := by
  rw [tsiatisIndepLaw_eq_sum]
  have hf_int : ∀ a : ℝ × ℝ, Integrable f ((9⁻¹ : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by norm_num)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  have hstep : ∀ (μ : Measure (ℝ × ℝ)) (a : ℝ × ℝ), Integrable f μ →
      Integrable f (μ + (9⁻¹ : ℝ≥0∞) • Measure.dirac a) ∧
      ∫ p, f p ∂(μ + (9⁻¹ : ℝ≥0∞) • Measure.dirac a) = (∫ p, f p ∂μ) + f a / 9 := by
    intro μ a hμ
    refine ⟨hμ.add_measure (hf_int a), ?_⟩
    rw [integral_add_measure hμ (hf_int a), integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, integral_dirac, smul_eq_mul]
    ring
  obtain ⟨h2, e2⟩ := hstep _ (1, 2) (hf_int (1, 1))
  obtain ⟨h3, e3⟩ := hstep _ (1, 3) h2
  obtain ⟨h4, e4⟩ := hstep _ (2, 1) h3
  obtain ⟨h5, e5⟩ := hstep _ (2, 2) h4
  obtain ⟨h6, e6⟩ := hstep _ (2, 3) h5
  obtain ⟨h7, e7⟩ := hstep _ (3, 1) h6
  obtain ⟨h8, e8⟩ := hstep _ (3, 2) h7
  obtain ⟨_, e9⟩ := hstep _ (3, 3) h8
  have e1 : ∫ p, f p ∂((9⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1)) = f (1, 1) / 9 := by
    rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, integral_dirac,
      smul_eq_mul]
    ring
  rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]
  ring

private lemma unifThreeLaw_eval_sum {f : ℝ × ℝ → ℝ} :
    ∫ p, f p ∂((3⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) +
      (3⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2) + (3⁻¹ : ℝ≥0∞) • Measure.dirac (3, 3)) =
      (f (1, 1) + f (2, 2) + f (3, 3)) / 3 := by
  have hf_int : ∀ a : ℝ × ℝ, Integrable f ((3⁻¹ : ℝ≥0∞) • Measure.dirac a) := fun a ↦
    (integrable_dirac (by norm_num)).smul_measure (ENNReal.inv_ne_top.mpr (by norm_num))
  rw [integral_add_measure ((hf_int _).add_measure (hf_int _)) (hf_int _),
    integral_add_measure (hf_int _) (hf_int _)]
  simp only [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    integral_dirac, smul_eq_mul]
  ring

private lemma greenwoodSummand_two_apply (u : ℝ) (p q : ℝ × ℝ) :
    greenwoodSummand (fun i : Fin 2 ↦ censoredTime Prod.fst Prod.snd (![p, q] i))
        (fun i : Fin 2 ↦ eventIndicator Prod.fst Prod.snd (![p, q] i)) u =
      ((if min p.1 p.2 = u ∧ p.1 ≤ p.2 then (1 : ℝ) else 0) +
          if min q.1 q.2 = u ∧ q.1 ≤ q.2 then 1 else 0) /
        (((if u ≤ min p.1 p.2 then (1 : ℝ) else 0) + if u ≤ min q.1 q.2 then 1 else 0) *
          (((if u ≤ min p.1 p.2 then (1 : ℝ) else 0) + if u ≤ min q.1 q.2 then 1 else 0) -
            ((if min p.1 p.2 = u ∧ p.1 ≤ p.2 then (1 : ℝ) else 0) +
              if min q.1 q.2 = u ∧ q.1 ≤ q.2 then 1 else 0))) := by
  have hEv : (eventCountAt (fun i : Fin 2 ↦ censoredTime Prod.fst Prod.snd (![p, q] i))
      (fun i : Fin 2 ↦ eventIndicator Prod.fst Prod.snd (![p, q] i)) u : ℝ) =
      (if min p.1 p.2 = u ∧ p.1 ≤ p.2 then (1 : ℝ) else 0) +
        if min q.1 q.2 = u ∧ q.1 ≤ q.2 then 1 else 0 := by
    rw [eventCountAt_def, Finset.card_filter, Fin.sum_univ_two]
    simp [censoredTime_apply, eventIndicator_apply, decide_eq_true_eq]
  have hRisk : (atRiskCount (fun i : Fin 2 ↦ censoredTime Prod.fst Prod.snd (![p, q] i)) u : ℝ) =
      (if u ≤ min p.1 p.2 then (1 : ℝ) else 0) + if u ≤ min q.1 q.2 then 1 else 0 := by
    rw [atRiskCount_def, Finset.card_filter, Fin.sum_univ_two]
    simp [censoredTime_apply]
  rw [greenwoodSummand_def, hEv, hRisk]

private noncomputable def finTwoSummand (u : ℝ) (ω : Fin 2 → ℝ × ℝ) : ℝ :=
  greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
    (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) u

private def hasPosResidualCounts (ω : Fin 2 → ℝ × ℝ) : Prop :=
  0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 ∧
  atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 -
    eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
      (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1 ≠ 0 ∧
  0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 ∧
  atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 -
    eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
      (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2 ≠ 0

private lemma finite_cond_cov_goodRiskSet {μ : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ]
    {m e0 e1 c : ℝ}
    (hmass : (∫ p, (∫ q, goodRiskSet.indicator (fun _ ↦ (1 : ℝ)) ![p, q] ∂μ) ∂μ) = m)
    (hm_pos : 0 < m)
    (he0 : (∫ p, (∫ q, goodRiskSet.indicator (finTwoSummand 1) ![p, q] ∂μ) ∂μ) / m = e0)
    (he1 : (∫ p, (∫ q, goodRiskSet.indicator (finTwoSummand 2) ![p, q] ∂μ) ∂μ) / m = e1)
    (he01 : (∫ p, (∫ q, goodRiskSet.indicator (fun ω ↦
        finTwoSummand 1 ω * finTwoSummand 2 ω) ![p, q] ∂μ) ∂μ) / m = 0)
    (hc : 0 - e0 * e1 = c) (hc_ne : c ≠ 0) :
    let P₀ : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ ↦ μ
    let P : Measure (Fin 2 → ℝ × ℝ) := P₀[|goodRiskSet]
    P₀.real goodRiskSet = m ∧ IsProbabilityMeasure P ∧
    (∀ ω ∈ goodRiskSet, hasPosResidualCounts ω) ∧ (∀ᵐ ω ∂P, ω ∈ goodRiskSet) ∧
    cov[finTwoSummand 1, finTwoSummand 2; P] = c ∧
    cov[finTwoSummand 1, finTwoSummand 2; P] ≠ 0 := by
  intro P₀ P
  let D₀ : (Fin 2 → ℝ × ℝ) → ℝ := finTwoSummand 1
  let D₁ : (Fin 2 → ℝ × ℝ) → ℝ := finTwoSummand 2
  have hP0 : IsProbabilityMeasure P₀ := by dsimp [P₀]; infer_instance
  have hS : MeasurableSet goodRiskSet := measurableSet_goodRiskSet
  have hm0 : Measurable D₀ := measurable_greenwoodSummand_piFinTwo 1
  have hm1 : Measurable D₁ := measurable_greenwoodSummand_piFinTwo 2
  have hmr : P₀.real goodRiskSet = m := by
    rw [measureReal_eq_integral_indicator_one hS,
      integral_piFinTwo_eq _ (measurable_const.indicator hS) 1 (fun ω ↦ by
        by_cases h : ω ∈ goodRiskSet
        · rw [Set.indicator_of_mem h]; norm_num
        · rw [Set.indicator_of_notMem h]; norm_num)]
    exact hmass
  have hS_ne0 : P₀ goodRiskSet ≠ 0 := fun h0 ↦ by
    have : P₀.real goodRiskSet = 0 := by simp [measureReal_def, h0]
    linarith
  have hP : IsProbabilityMeasure P := cond_isProbabilityMeasure hS_ne0
  have hLp0 : MemLp D₀ 2 P := MemLp.of_bound hm0.aestronglyMeasurable 2
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (greenwoodSummand_piFinTwo_bound 1 ω))
  have hLp1 : MemLp D₁ 2 P := MemLp.of_bound hm1.aestronglyMeasurable 2
    (ae_of_all _ fun ω ↦ (Real.norm_eq_abs _).trans_le (greenwoodSummand_piFinTwo_bound 2 ω))
  have hE0 : ∫ ω, D₀ ω ∂P = e0 := by
    rw [integral_cond_eq_div hS, hmr, integral_piFinTwo_eq _ (hm0.indicator hS) 2 (fun ω ↦ by
      by_cases h : ω ∈ goodRiskSet
      · rw [Set.indicator_of_mem h]; exact greenwoodSummand_piFinTwo_bound 1 ω
      · rw [Set.indicator_of_notMem h]; norm_num)]
    exact he0
  have hE1 : ∫ ω, D₁ ω ∂P = e1 := by
    rw [integral_cond_eq_div hS, hmr, integral_piFinTwo_eq _ (hm1.indicator hS) 2 (fun ω ↦ by
      by_cases h : ω ∈ goodRiskSet
      · rw [Set.indicator_of_mem h]; exact greenwoodSummand_piFinTwo_bound 2 ω
      · rw [Set.indicator_of_notMem h]; norm_num)]
    exact he1
  have hE01 : ∫ ω, (D₀ * D₁) ω ∂P = 0 := by
    rw [integral_cond_eq_div hS, hmr,
      integral_piFinTwo_eq _ ((hm0.mul hm1).indicator hS) 4 (fun ω ↦ by
        by_cases h : ω ∈ goodRiskSet
        · rw [Set.indicator_of_mem h, Pi.mul_apply, abs_mul]
          exact (mul_le_mul (greenwoodSummand_piFinTwo_bound 1 ω)
            (greenwoodSummand_piFinTwo_bound 2 ω) (abs_nonneg _) (by norm_num)).trans_eq
            (by norm_num)
        · rw [Set.indicator_of_notMem h]; norm_num)]
    exact he01
  have hcov : cov[D₀, D₁; P] = c := by rw [covariance_eq_sub hLp0 hLp1, hE01, hE0, hE1, hc]
  refine ⟨hmr, hP, fun _ ⟨h1, h2⟩ ↦ ?_, ae_cond_mem hS, hcov, hcov ▸ hc_ne⟩
  dsimp only [hasPosResidualCounts]
  omega

/-- Exact finite-sample covariance refutation of `\label{eq:cov2}` and `\label{eq:hatB2}` under
independent censoring (`tsiatisIndepLaw`, `N = 2` conditioned via `ProbabilityTheory.cond` on the
positive-probability (`32 / 81`) event `S` where both residual risk counts `n_0 - d_0` and
`n_1 - d_1` are strictly positive, so `0 < n_j` and `n_j - d_j ≠ 0` hold everywhere on `S`):
`cov[D_0, D_1; P₀[|S]] = -3 / 128 ≠ 0`. -/
theorem erratum_cov2_finite_tsiatis :
    let P₀ : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ ↦ tsiatisIndepLaw
    let S : Set (Fin 2 → ℝ × ℝ) :=
      {ω | 0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 -
             eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
               (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1 ∧
           0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 -
             eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
               (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2}
    let P : Measure (Fin 2 → ℝ × ℝ) := P₀[|S]
    let D₀ : (Fin 2 → ℝ × ℝ) → ℝ := fun ω ↦
      greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1
    let D₁ : (Fin 2 → ℝ × ℝ) → ℝ := fun ω ↦
      greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2
    P₀.real S = 32 / 81 ∧ IsProbabilityMeasure P ∧
    (∀ ω ∈ S,
      0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 ∧
      atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 -
        eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
          (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1 ≠ 0 ∧
      0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 ∧
      atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 -
        eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
          (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2 ≠ 0) ∧
    (∀ᵐ ω ∂P, ω ∈ S) ∧ cov[D₀, D₁; P] = -(3 / 128 : ℝ) ∧ cov[D₀, D₁; P] ≠ 0 := by
  refine finite_cond_cov_goodRiskSet (m := 32 / 81) (e0 := 3 / 16) (e1 := 1 / 8)
    (c := -(3 / 128 : ℝ)) ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num)
  · simp_rw [indicator_goodRiskSet_apply, tsiatisIndepLaw_eval_sum]; norm_num
  · simp_rw [indicator_goodRiskSet_apply, finTwoSummand, greenwoodSummand_two_apply,
      tsiatisIndepLaw_eval_sum]
    norm_num
  · simp_rw [indicator_goodRiskSet_apply, finTwoSummand, greenwoodSummand_two_apply,
      tsiatisIndepLaw_eval_sum]
    norm_num
  · simp_rw [indicator_goodRiskSet_apply, finTwoSummand, greenwoodSummand_two_apply,
      tsiatisIndepLaw_eval_sum]
    norm_num

/-- Exact finite-sample covariance refutation of `\label{eq:cov2}` under complete observation
(`N = 2` i.i.d. uniform uncensored draws on `{1, 2, 3}` conditioned via `ProbabilityTheory.cond` on
the positive-probability (`5 / 9`) event `S` where both `0 < n_0 - d_0` and `0 < n_1 - d_1` hold):
`cov[D_0, D_1; P₀[|S]] = -1 / 25 ≠ 0`. -/
theorem erratum_cov2_finite_uncensored :
    let μ : Measure (ℝ × ℝ) := (3⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) +
      (3⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2) + (3⁻¹ : ℝ≥0∞) • Measure.dirac (3, 3)
    let P₀ : Measure (Fin 2 → ℝ × ℝ) := Measure.pi fun _ ↦ μ
    let S : Set (Fin 2 → ℝ × ℝ) :=
      {ω | 0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 -
             eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
               (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1 ∧
           0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 -
             eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
               (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2}
    let P : Measure (Fin 2 → ℝ × ℝ) := P₀[|S]
    let D₀ : (Fin 2 → ℝ × ℝ) → ℝ := fun ω ↦
      greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1
    let D₁ : (Fin 2 → ℝ × ℝ) → ℝ := fun ω ↦
      greenwoodSummand (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
        (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2
    P₀.real S = 5 / 9 ∧ IsProbabilityMeasure P ∧
    (∀ ω ∈ S,
      0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 ∧
      atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 1 -
        eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
          (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 1 ≠ 0 ∧
      0 < atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 ∧
      atRiskCount (fun i ↦ censoredTime Prod.fst Prod.snd (ω i)) 2 -
        eventCountAt (fun i ↦ censoredTime Prod.fst Prod.snd (ω i))
          (fun i ↦ eventIndicator Prod.fst Prod.snd (ω i)) 2 ≠ 0) ∧
    (∀ᵐ ω ∂P, ω ∈ S) ∧ cov[D₀, D₁; P] = -(1 / 25 : ℝ) ∧ cov[D₀, D₁; P] ≠ 0 := by
  let μ : Measure (ℝ × ℝ) := (3⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) +
    (3⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2) + (3⁻¹ : ℝ≥0∞) • Measure.dirac (3, 3)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; dsimp [μ]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    rw [show (3⁻¹ : ℝ≥0∞) + 3⁻¹ + 3⁻¹ = 3⁻¹ * 3 by ring,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  refine finite_cond_cov_goodRiskSet (μ := μ) (m := 5 / 9) (e0 := 1 / 5) (e1 := 1 / 5)
    (c := -(1 / 25 : ℝ)) ?_ (by norm_num) ?_ ?_ ?_ (by norm_num) (by norm_num)
  · dsimp only [μ]; simp_rw [indicator_goodRiskSet_apply, unifThreeLaw_eval_sum]; norm_num
  · dsimp only [μ]
    simp_rw [indicator_goodRiskSet_apply, finTwoSummand, greenwoodSummand_two_apply,
      unifThreeLaw_eval_sum]
    norm_num
  · dsimp only [μ]
    simp_rw [indicator_goodRiskSet_apply, finTwoSummand, greenwoodSummand_two_apply,
      unifThreeLaw_eval_sum]
    norm_num
  · dsimp only [μ]
    simp_rw [indicator_goodRiskSet_apply, finTwoSummand, greenwoodSummand_two_apply,
      unifThreeLaw_eval_sum]
    norm_num

/-- Asymptotic joint CLT for the scaled inner Greenwood summands `(N * D_j)` and strict refutation
of `\label{eq:cov2}` / `\label{eq:hatB2}` (`cov = 0` asymptotically) on `tsiatisIndepLaw`:
`√N • (N D - D_true) → N(0, greenwoodSummandCovMatrix y π)` where the `(0, 1)` off-diagonal
asymptotic covariance equals `27 / 16 ≠ 0`. -/
theorem erratum_cov2_asymptotic :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    let Dtrue : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun j ↦ π j / (y j * (y j - π j))
    let sigmaD : Matrix (Fin 2) (Fin 2) ℝ := greenwoodSummandCovMatrix y π
    TendstoInDistribution
      (fun (N : ℕ) ω ↦ √(N : ℝ) • (greenwoodSummandVec twoGrid tsiatisZ tsiatisΔ N ω - Dtrue))
      atTop (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (fun _ ↦ tsiatisProdMeasure) (multivariateGaussian 0 sigmaD) ∧
    sigmaD 0 1 = 27 / 16 ∧ sigmaD 0 1 ≠ 0 := by
  obtain ⟨hZ0, hΔ0, hindep, hident, _, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π Dtrue sigmaD
  have hy_sub : ∀ j, 0 < y j - π j := by
    intro j; dsimp [y, π]; rw [hy_vals, hπ_vals]; fin_cases j <;> norm_num
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg twoGrid (tsiatisZ 0) (tsiatisΔ 0)
      tsiatisProdMeasure j))
  have hS : (survCovMatrix y π).PosSemidef := posSemidef_survCovMatrix twoGrid_strictMono hZ0 hΔ0
  have hemp := tendstoInDistribution_empiricalCounts twoGrid_strictMono hZ0 hΔ0 hindep hident
  have hmap_meas : ∀ N : ℕ,
      AEMeasurable (fun ω ↦ greenwoodSummandMap (empiricalCountsVec twoGrid tsiatisZ tsiatisΔ N ω))
        tsiatisProdMeasure := fun N ↦
    measurable_greenwoodSummandMap.comp_aemeasurable
      (aemeasurable_empiricalCountsVec twoGrid hident N)
  have hpop : greenwoodSummandMap (populationCountsVec y π) = Dtrue := by
    ext j
    rw [greenwoodSummandMap_apply, populationCountsVec_inl, populationCountsVec_inr]
  have hdelta := tendstoInDistribution_smul_sub_multivariateGaussian_toEuclideanLin
    (W := id) hS (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    hemp HasLaw.id hmap_meas
    (hasFDerivAt_greenwoodSummandMap y π (fun j ↦ (hy_pos j).ne') (fun j ↦ (hy_sub j).ne'))
    (HasLaw.id (μ := multivariateGaussian 0 (greenwoodSummandCovMatrix y π)))
  have hcongr_ev : ∀ᶠ N : ℕ in atTop,
      (fun ω ↦ √(N : ℝ) • (greenwoodSummandMap (empiricalCountsVec twoGrid tsiatisZ tsiatisΔ N ω) -
        greenwoodSummandMap (populationCountsVec y π))) =ᵐ[tsiatisProdMeasure]
      fun ω ↦ √(N : ℝ) • (greenwoodSummandVec twoGrid tsiatisZ tsiatisΔ N ω - Dtrue) := by
    refine eventually_atTop.mpr ⟨1, fun N hN ↦ .of_forall fun ω ↦ ?_⟩
    dsimp only
    rw [← greenwoodSummandVec_eq_map twoGrid tsiatisZ tsiatisΔ hN ω, hpop]
  have hrhs_meas : ∀ N : ℕ, AEMeasurable
      (fun ω ↦ √(N : ℝ) • (greenwoodSummandVec twoGrid tsiatisZ tsiatisΔ N ω - Dtrue))
      tsiatisProdMeasure := by
    intro N
    rcases eq_or_ne N 0 with rfl | hN0
    · simp only [Nat.cast_zero, Real.sqrt_zero, zero_smul]; exact aemeasurable_const
    · have heq :
          (fun ω ↦ √(N : ℝ) • (greenwoodSummandVec twoGrid tsiatisZ tsiatisΔ N ω - Dtrue)) =
          fun ω ↦ √(N : ℝ) •
            (greenwoodSummandMap (empiricalCountsVec twoGrid tsiatisZ tsiatisΔ N ω) - Dtrue) := by
        ext ω; rw [greenwoodSummandVec_eq_map twoGrid tsiatisZ tsiatisΔ (Nat.pos_of_ne_zero hN0) ω]
      rw [heq]
      exact (measurable_const_smul (√(N : ℝ))).comp_aemeasurable ((hmap_meas N).sub_const _)
  have hclt := hdelta.congr' hrhs_meas hcongr_ev .rfl
  have h01 : sigmaD 0 1 = 27 / 16 := by
    dsimp [sigmaD, y, π]
    rw [hy_vals, hπ_vals, greenwoodSummandCovMatrix_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      greenwoodSummandJacobian_inl, greenwoodSummandJacobian_inr, survCovMatrix_inl_inl,
      survCovMatrix_inl_inr, survCovMatrix_inr_inl, survCovMatrix_inr_inr]
    norm_num
  exact ⟨hclt, h01, by rw [h01]; norm_num⟩

end Erratum1CovarianceOfSummands

section Erratum2PaperVarianceAndSteps

/-- Exact probability limit functional of `(N : ℝ)^3 * paperGreenwoodVarEst` in the discrete
survival model: `S^4 * (4 * W^3 + ∑ j, π_j / (y_j * (y_j - π_j)^3))`. -/
noncomputable def paperGreenwoodVarLimit {k : ℕ} (y π : Fin k → ℝ) : ℝ :=
  trueSurvival y π ^ 4 *
    (4 * trueGreenwoodSum y π ^ 3 + ∑ j : Fin k, π j / (y j * (y j - π j) ^ 3))

/-- Definitional expansion of `paperGreenwoodVarLimit`. -/
theorem paperGreenwoodVarLimit_def {k : ℕ} (y π : Fin k → ℝ) :
    paperGreenwoodVarLimit y π =
      trueSurvival y π ^ 4 *
        (4 * trueGreenwoodSum y π ^ 3 + ∑ j : Fin k, π j / (y j * (y j - π j) ^ 3)) := by rfl

private noncomputable def paperGreenwoodVarLimitOfVec {k : ℕ}
    (v : EuclideanSpace ℝ (Fin k ⊕ Fin k)) : ℝ :=
  paperGreenwoodVarLimit (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))

private lemma measurable_paperGreenwoodVarLimitOfVec {k : ℕ} :
    Measurable (paperGreenwoodVarLimitOfVec (k := k)) := by
  have hproj : ∀ s : Fin k ⊕ Fin k,
      Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.measurable
  have hS : Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) := by
    simp_rw [trueSurvival_def]
    exact Finset.measurable_prod Finset.univ fun j _ ↦
      measurable_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)))
  have hW : Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueGreenwoodSum (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) := by
    simp_rw [trueGreenwoodSum_def]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      (hproj (Sum.inr j)).div
        ((hproj (Sum.inl j)).mul ((hproj (Sum.inl j)).sub (hproj (Sum.inr j))))
  have hC : Measurable (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      ∑ j : Fin k, v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)) ^ 3)) :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (hproj (Sum.inr j)).div
        ((hproj (Sum.inl j)).mul (((hproj (Sum.inl j)).sub (hproj (Sum.inr j))).pow_const 3))
  have heq : (paperGreenwoodVarLimitOfVec (k := k)) = fun v ↦
      (trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) ^ 4 *
        (4 * (trueGreenwoodSum (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) ^ 3 +
          ∑ j : Fin k,
            v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)) ^ 3)) := by
    ext v; rfl
  rw [heq]
  exact (hS.pow_const 4).mul ((measurable_const.mul (hW.pow_const 3)).add hC)

private lemma continuousAt_paperGreenwoodVarLimitOfVec {k : ℕ} {y π : Fin k → ℝ}
    (hy : ∀ j, y j ≠ 0) (hysub : ∀ j, y j - π j ≠ 0) :
    ContinuousAt (paperGreenwoodVarLimitOfVec (k := k)) (populationCountsVec y π) := by
  let p := populationCountsVec y π
  have hp_in : ∀ j, p (Sum.inl j) ≠ 0 := by
    intro j; simp only [p, populationCountsVec_inl]; exact hy j
  have hp_sub : ∀ j, p (Sum.inl j) - p (Sum.inr j) ≠ 0 := by
    intro j; simp only [p, populationCountsVec_inl, populationCountsVec_inr]; exact hysub j
  have hproj : ∀ s : Fin k ⊕ Fin k,
      ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦ v s) p :=
    fun s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).continuous.continuousAt
  have hS : ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) p := by
    simp_rw [trueSurvival_def]
    exact tendsto_finsetProd Finset.univ fun j _ ↦
      continuousAt_const.sub ((hproj (Sum.inr j)).div (hproj (Sum.inl j)) (hp_in j))
  have hW : ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      trueGreenwoodSum (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) p := by
    simp_rw [trueGreenwoodSum_def]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (hproj (Sum.inr j)).div ((hproj (Sum.inl j)).mul
        ((hproj (Sum.inl j)).sub (hproj (Sum.inr j)))) (mul_ne_zero (hp_in j) (hp_sub j))
  have hC : ContinuousAt (fun v : EuclideanSpace ℝ (Fin k ⊕ Fin k) ↦
      ∑ j : Fin k, v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)) ^ 3)) p := by
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      (hproj (Sum.inr j)).div ((hproj (Sum.inl j)).mul
        (((hproj (Sum.inl j)).sub (hproj (Sum.inr j))).pow 3))
        (mul_ne_zero (hp_in j) (pow_ne_zero 3 (hp_sub j)))
  have heq : (paperGreenwoodVarLimitOfVec (k := k)) = fun v ↦
      (trueSurvival (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) ^ 4 *
        (4 * (trueGreenwoodSum (fun j ↦ v (Sum.inl j)) (fun j ↦ v (Sum.inr j))) ^ 3 +
          ∑ j : Fin k, v (Sum.inr j) / (v (Sum.inl j) * (v (Sum.inl j) - v (Sum.inr j)) ^ 3)) := by
    ext v; rfl
  rw [heq]
  exact (hS.pow 4).mul ((continuousAt_const.mul (hW.pow 3)).add hC)

/-- Exact finite-sample plug-in identity for `paperGreenwoodVarEst`: on any sample of size
`N ≥ 1` whose uncensored events up to `x` lie on `Set.range t`,
`(N : ℝ)^3 * paperGreenwoodVarEst = paperGreenwoodVarLimit yHat piHat`. -/
theorem paperGreenwoodVarEst_mul_cube_eq_grid {Ω : Type*} {k : ℕ} (t : Fin k → ℝ)
    (hmono : StrictMono t) (Z : ℕ → Ω → ℝ) (Δ : ℕ → Ω → Bool) {x : ℝ} (hx : ∀ j, t j ≤ x)
    {N : ℕ} (hN : 1 ≤ N) {ω : Ω}
    (hcov : ∀ i : Fin N, Δ i ω = true → Z i ω ≤ x → Z i ω ∈ Set.range t) :
    (N : ℝ) ^ 3 * paperGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x =
      paperGreenwoodVarLimit
        (fun j ↦ yHatAt (fun i : Fin N ↦ Z i ω) (t j))
        (fun j ↦ piHatAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j)) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)
  rw [paperGreenwoodVarEst_eq_grid t hmono hx _ _ hcov, paperGreenwoodVarLimit_def,
    trueSurvival_def, trueGreenwoodSum_def]
  simp only [yHatAt_def, piHatAt_def, Fintype.card_fin]
  have hprod : (∏ j : Fin k, (1 - ((eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) / (N : ℝ)) /
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ)))) =
      ∏ j : Fin k, (1 - (eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
          (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ)) :=
    Finset.prod_congr rfl fun j _ ↦ by rw [div_div_div_cancel_right₀ hNne]
  have hW : (∑ j : Fin k, ((eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) / (N : ℝ)) /
        (((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ)) *
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ) -
            (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
              (N : ℝ)))) =
      (N : ℝ) * ∑ j : Fin k, (eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
        ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) *
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) -
            (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ))) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set d : ℝ := (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ)
    set yj : ℝ := (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ)
    by_cases hy0 : yj = 0
    · simp [hy0]
    · by_cases hyd : yj - d = 0
      · have hdiv0 : yj / (N : ℝ) - d / (N : ℝ) = 0 := by rw [← sub_div, hyd, zero_div]
        simp [hyd, hdiv0]
      · have hy' : yj / (N : ℝ) ≠ 0 := div_ne_zero hy0 hNne
        have hyd' : yj / (N : ℝ) - d / (N : ℝ) ≠ 0 := by
          rw [← sub_div]; exact div_ne_zero hyd hNne
        field_simp [hy0, hyd, hy', hyd', hNne]
  have hC : (∑ j : Fin k, ((eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) / (N : ℝ)) /
        (((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ)) *
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) / (N : ℝ) -
            (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
              (N : ℝ)) ^ 3)) =
      (N : ℝ) ^ 3 * ∑ j : Fin k, (eventCountAt (fun i : Fin N ↦ Z i ω)
        (fun i : Fin N ↦ Δ i ω) (t j) : ℝ) /
        ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) *
          ((atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ) -
            (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ)) ^ 3) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    set d : ℝ := (eventCountAt (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) (t j) : ℝ)
    set yj : ℝ := (atRiskCount (fun i : Fin N ↦ Z i ω) (t j) : ℝ)
    by_cases hy0 : yj = 0
    · simp [hy0]
    · by_cases hyd : yj - d = 0
      · have hdiv0 : yj / (N : ℝ) - d / (N : ℝ) = 0 := by rw [← sub_div, hyd, zero_div]
        simp [hyd, hdiv0]
      · have hy' : yj / (N : ℝ) ≠ 0 := div_ne_zero hy0 hNne
        have hyd' : yj / (N : ℝ) - d / (N : ℝ) ≠ 0 := by
          rw [← sub_div]; exact div_ne_zero hyd hNne
        field_simp [hy0, hyd, hy', hyd', hNne]
  rw [hprod, hW, hC]
  ring

/-- Almost-everywhere measurability of `paperGreenwoodVarEst` in the discrete survival model. -/
theorem aemeasurable_paperGreenwoodVarEst_grid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t) {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t) (N : ℕ) :
    AEMeasurable (fun ω ↦ paperGreenwoodVarEst
      (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x) P := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp_rw [paperGreenwoodVarEst_of_isEmpty]; exact aemeasurable_const
  · have hN1 : 1 ≤ N := Nat.pos_of_ne_zero hN0
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
    refine (((measurable_const (a := ((N : ℝ) ^ 3)⁻¹)).mul
      measurable_paperGreenwoodVarLimitOfVec).comp_aemeasurable
      (aemeasurable_empiricalCountsVec t hident N)).congr ?_
    filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
    have heq := paperGreenwoodVarEst_mul_cube_eq_grid t hmono Z Δ hx hN1 hω
    change ((N : ℝ) ^ 3)⁻¹ * paperGreenwoodVarLimit
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inl j))
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inr j)) =
      paperGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x
    simp_rw [empiricalCountsVec_inl, empiricalCountsVec_inr]
    rw [← heq, inv_mul_cancel_left₀ (pow_ne_zero 3 hNne)]

/-- Consistency in probability of `(N : ℝ)^3 * paperGreenwoodVarEst` toward the generally biased
limit `paperGreenwoodVarLimit y π` in the discrete survival model. -/
theorem tendsto_prob_mul_cube_paperGreenwoodVarEst {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {k : ℕ} {t : Fin k → ℝ} (hmono : StrictMono t)
    {Z : ℕ → Ω → ℝ} {Δ : ℕ → Ω → Bool}
    (hZ : Measurable (Z 0)) (hΔ : Measurable (Δ 0))
    (hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P)
    (hident : ∀ i, IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P)
    {x : ℝ} (hx : ∀ j, t j ≤ x)
    (hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ x → Z 0 ω ∈ Set.range t)
    (hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j) :
    let y := atRiskProb t (Z 0) P
    let π := eventProb t (Z 0) (Δ 0) P
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |(N : ℝ) ^ 3 * paperGreenwoodVarEst
        (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x - paperGreenwoodVarLimit y π|})
        atTop (𝓝 0) := by
  intro y π ε hε
  have hy_pos : ∀ j, 0 < y j := fun j ↦
    (hy_sub j).trans_le (sub_le_self _ (eventProb_nonneg t (Z 0) (Δ 0) P j))
  have hvec : ∀ δ : ℝ, 0 < δ → Tendsto (fun N : ℕ ↦
      P {ω | δ < dist (empiricalCountsVec t Z Δ N ω) (populationCountsVec y π)}) atTop (𝓝 0) :=
    fun δ hδ ↦ by
      simpa only [dist_eq_norm] using tendsto_prob_empiricalCounts hmono hZ hΔ hindep hident δ hδ
  have hprob := tendsto_prob_continuousAt hvec
    (continuousAt_paperGreenwoodVarLimitOfVec (fun j ↦ (hy_pos j).ne') (fun j ↦ (hy_sub j).ne'))
    ε hε
  refine hprob.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
  refine measure_congr ?_
  filter_upwards [ae_forall_grid_cov hZ hΔ hident hcov N] with ω hω
  have hval : paperGreenwoodVarLimitOfVec (empiricalCountsVec t Z Δ N ω) =
      (N : ℝ) ^ 3 * paperGreenwoodVarEst (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) x := by
    have heq := paperGreenwoodVarEst_mul_cube_eq_grid t hmono Z Δ hx hN hω
    change paperGreenwoodVarLimit
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inl j))
      (fun j ↦ empiricalCountsVec t Z Δ N ω (Sum.inr j)) = _
    simp_rw [empiricalCountsVec_inl, empiricalCountsVec_inr]
    exact heq.symm
  have hpop : paperGreenwoodVarLimitOfVec (populationCountsVec y π) =
      paperGreenwoodVarLimit y π := by
    dsimp only [paperGreenwoodVarLimitOfVec]
    simp only [populationCountsVec_inl, populationCountsVec_inr]
  simp only [Real.dist_eq, hval, hpop]

/-- Counterexample to Theorem 2 under independent right censoring on
`tsiatisIndepLaw`: `(N : ℝ)^3 * paperGreenwoodVarEst → 1039 / 648` in probability, whereas the true
asymptotic variance of `(N * √N) * (greenwoodVar - trueGreenwoodScale / N)` is `485 / 5184`
(`1039 / 648 ≠ 485 / 5184`). -/
theorem erratum_hatR_tsiatis :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    paperGreenwoodVarLimit y π = 1039 / 648 ∧
    trueGreenwoodAsympVar y π = 485 / 5184 ∧
    paperGreenwoodVarLimit y π ≠ trueGreenwoodAsympVar y π ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ tsiatisProdMeasure {ω | ε < |(N : ℝ) ^ 3 * paperGreenwoodVarEst
        (fun i : Fin N ↦ tsiatisZ i ω) (fun i : Fin N ↦ tsiatisΔ i ω) 2 -
        (1039 / 648 : ℝ)|}) atTop (𝓝 0) := by
  obtain ⟨hZ0, hΔ0, hindep, hident, hcov, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π
  have hy_sub : ∀ j, 0 < y j - π j := by
    intro j; dsimp [y, π]; rw [hy_vals, hπ_vals]; fin_cases j <;> norm_num
  have hpap : paperGreenwoodVarLimit y π = 1039 / 648 := by
    dsimp [y, π]
    rw [hy_vals, hπ_vals, paperGreenwoodVarLimit_def, trueSurvival_def, trueGreenwoodSum_def,
      Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num
  have htrue : trueGreenwoodAsympVar y π = 485 / 5184 := by
    dsimp [y, π]
    rw [hy_vals, hπ_vals, trueGreenwoodAsympVar_def]
    have hS : trueSurvival (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 1 / 3 := by
      rw [trueSurvival_def, Fin.prod_univ_two]
      change (1 - (1 / 3 : ℝ) / 1) * (1 - (2 / 9 : ℝ) / (4 / 9)) = 1 / 3; norm_num
    have hW : trueGreenwoodSum (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 11 / 4 := by
      rw [trueGreenwoodSum_def, Fin.sum_univ_two]
      change (1 / 3 : ℝ) / (1 * (1 - 1 / 3)) + (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) = 11 / 4
      norm_num
    have hG : trueGreenwoodScale (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 11 / 36 := by
      rw [trueGreenwoodScale_def, hS, hW]; norm_num
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      greenwoodScaleGrad_inl, greenwoodScaleGrad_inr, survCovMatrix_inl_inl,
      survCovMatrix_inl_inr, survCovMatrix_inr_inl, survCovMatrix_inr_inr, hS, hG]
    norm_num
  have hcons := tendsto_prob_mul_cube_paperGreenwoodVarEst twoGrid_strictMono hZ0 hΔ0 hindep hident
    twoGrid_le_two hcov hy_sub
  refine ⟨hpap, htrue, by rw [hpap, htrue]; norm_num, fun ε hε ↦ ?_⟩
  dsimp only [y, π] at hpap
  rw [← hpap]
  exact hcons ε hε

/-- Complete-observation counterexample to Theorem 2 at `S = 1/2`:
on i.i.d. uniform draws on `{1, 2}` at horizon `x = 1`, the true asymptotic variance
`S * (1 - S) * (1 - 2S)^2` vanishes (`0`), whereas `(N : ℝ)^3 * paperGreenwoodVarEst → 1 / 2 ≠ 0`
in probability. -/
theorem erratum_hatR_uncensored_half :
    let μ : Measure (ℝ × ℝ) := (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2)
    let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ ↦ μ
    let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ censoredTime Prod.fst Prod.snd (ω i)
    let Δ : ℕ → (ℕ → ℝ × ℝ) → Bool := fun i ω ↦ eventIndicator Prod.fst Prod.snd (ω i)
    let t : Fin 1 → ℝ := ![1]
    IsProbabilityMeasure P ∧
    trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) = 0 ∧
    paperGreenwoodVarLimit (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) = 1 / 2 ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun N : ℕ ↦ P {ω | ε < |(N : ℝ) ^ 3 * paperGreenwoodVarEst
        (fun i : Fin N ↦ Z i ω) (fun i : Fin N ↦ Δ i ω) 1 - (1 / 2 : ℝ)|}) atTop (𝓝 0) := by
  let μ : Measure (ℝ × ℝ) := (2⁻¹ : ℝ≥0∞) • Measure.dirac (1, 1) +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (2, 2)
  have hμ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    dsimp [μ]
    simp only [add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
      mul_one]
    have hsum : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 2⁻¹ * 2 := by ring
    rw [hsum, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi fun _ ↦ μ
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let Z : ℕ → (ℕ → ℝ × ℝ) → ℝ := fun i ω ↦ censoredTime Prod.fst Prod.snd (ω i)
  let Δ : ℕ → (ℕ → ℝ × ℝ) → Bool := fun i ω ↦ eventIndicator Prod.fst Prod.snd (ω i)
  let t : Fin 1 → ℝ := ![1]
  have hmono : StrictMono t := fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
  have hZ0 : Measurable (Z 0) :=
    (measurable_censoredTime measurable_fst measurable_snd).comp (measurable_pi_apply 0)
  have hΔ0 : Measurable (Δ 0) :=
    (measurable_eventIndicator measurable_fst measurable_snd).comp (measurable_pi_apply 0)
  have hmap : ∀ i : ℕ, P.map (fun ω ↦ ω i) = μ := fun i ↦ Measure.infinitePi_map_eval _ i
  have hobs : (fun i ω ↦ (Z i ω, Δ i ω)) = fun i ω ↦ censoredObs Prod.fst Prod.snd (ω i) := by
    ext i ω <;> simp [Z, Δ, censoredObs_apply]
  have hindep : iIndepFun (fun i ω ↦ (Z i ω, Δ i ω)) P := by
    rw [hobs]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ)
      (X := fun _ p ↦ censoredObs Prod.fst Prod.snd p)
      (fun _ ↦ measurable_censoredObs measurable_fst measurable_snd)
  have hident : ∀ i,
      IdentDistrib (fun ω ↦ (Z i ω, Δ i ω)) (fun ω ↦ (Z 0 ω, Δ 0 ω)) P P := fun i ↦ by
    have h0 : (fun ω ↦ (Z 0 ω, Δ 0 ω)) = fun ω ↦ censoredObs Prod.fst Prod.snd (ω 0) :=
      funext fun ω ↦ (censoredObs_apply Prod.fst Prod.snd (ω 0)).symm
    have hi : (fun ω ↦ (Z i ω, Δ i ω)) = fun ω ↦ censoredObs Prod.fst Prod.snd (ω i) :=
      funext fun ω ↦ (censoredObs_apply Prod.fst Prod.snd (ω i)).symm
    rw [h0, hi]
    refine ⟨(measurable_censoredObs measurable_fst measurable_snd).comp
        (measurable_pi_apply i) |>.aemeasurable,
      (measurable_censoredObs measurable_fst measurable_snd).comp
        (measurable_pi_apply 0) |>.aemeasurable, ?_⟩
    change P.map ((censoredObs Prod.fst Prod.snd) ∘ fun ω ↦ ω i) =
      P.map ((censoredObs Prod.fst Prod.snd) ∘ fun ω ↦ ω 0)
    rw [← AEMeasurable.map_map_of_aemeasurable
        (measurable_censoredObs measurable_fst measurable_snd).aemeasurable
        (measurable_pi_apply i).aemeasurable,
      ← AEMeasurable.map_map_of_aemeasurable
        (measurable_censoredObs measurable_fst measurable_snd).aemeasurable
        (measurable_pi_apply 0).aemeasurable,
      hmap i, hmap 0]
  have hcompl0 : μ ({(1, 1), (2, 2)} : Set (ℝ × ℝ))ᶜ = 0 := by
    have hm_s : MeasurableSet ({(1, 1), (2, 2)} : Set (ℝ × ℝ))ᶜ :=
      ((Set.toFinite ({(1, 1), (2, 2)} : Set (ℝ × ℝ))).measurableSet).compl
    have h1 : ((1 : ℝ), (1 : ℝ)) ∉ ({(1, 1), (2, 2)} : Set (ℝ × ℝ))ᶜ := by simp
    have h2 : ((2 : ℝ), (2 : ℝ)) ∉ ({(1, 1), (2, 2)} : Set (ℝ × ℝ))ᶜ := by simp
    dsimp [μ]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm_s, Set.indicator_of_notMem h1,
      Set.indicator_of_notMem h2, smul_eq_mul, mul_zero, add_zero]
  have hcov : ∀ᵐ ω ∂P, Δ 0 ω = true → Z 0 ω ≤ 1 → Z 0 ω ∈ Set.range t := by
    have hpre : P {ω | ¬ (Δ 0 ω = true → Z 0 ω ≤ 1 → Z 0 ω ∈ Set.range t)} = 0 := by
      refine measure_mono_null
        (t := (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹' ({(1, 1), (2, 2)} : Set (ℝ × ℝ))ᶜ)
        (fun ω hω ↦ ?_) ?_
      · simp only [Set.mem_ofPred_eq, not_imp] at hω
        obtain ⟨_, hZle, hnot⟩ := hω
        simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
        rintro (h11 | h22)
        · exact hnot ⟨0, by simp [Z, censoredTime_apply, h11, t]⟩
        · norm_num [Z, censoredTime_apply, h22] at hZle
      · rw [← Measure.map_apply (measurable_pi_apply 0)
            ((Set.toFinite ({(1, 1), (2, 2)} : Set (ℝ × ℝ))).measurableSet.compl),
          hmap 0]
        exact hcompl0
    exact ae_iff.mpr hpre
  have hy_val : atRiskProb t (Z 0) P = ![1] := by
    ext j
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    rw [atRiskProb_def]
    have hpre : {ω | t 0 ≤ Z 0 ω} =
        (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹' {p : ℝ × ℝ | 1 ≤ min p.1 p.2} := by
      ext ω; simp [Z, censoredTime_apply, t]
    have hm_set : MeasurableSet {p : ℝ × ℝ | 1 ≤ min p.1 p.2} :=
      measurableSet_le measurable_const (measurable_fst.min measurable_snd)
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hm_set, hmap 0, measureReal_def]
    dsimp [μ]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm_set, smul_eq_mul]
    have h11 : ((1 : ℝ), (1 : ℝ)) ∈ {p : ℝ × ℝ | (1 : ℝ) ≤ min p.1 p.2} := by norm_num
    have h22 : ((2 : ℝ), (2 : ℝ)) ∈ {p : ℝ × ℝ | (1 : ℝ) ≤ min p.1 p.2} := by norm_num
    simp only [Set.indicator_of_mem h11, Set.indicator_of_mem h22, Pi.one_apply, mul_one]
    have hsum : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 2⁻¹ * 2 := by ring
    rw [hsum, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), ENNReal.toReal_one]
  have hπ_val : eventProb t (Z 0) (Δ 0) P = ![1 / 2] := by
    ext j
    have hj0 : j = 0 := Fin.eq_zero j
    subst hj0
    rw [eventProb_def]
    have hpre : {ω | Z 0 ω = t 0 ∧ Δ 0 ω = true} =
        (fun ω : ℕ → ℝ × ℝ ↦ ω 0) ⁻¹'
          {p : ℝ × ℝ | min p.1 p.2 = 1 ∧ decide (p.1 ≤ p.2) = true} := by
      ext ω; simp [Z, Δ, censoredTime_apply, eventIndicator_apply, t]
    have hm_set : MeasurableSet {p : ℝ × ℝ | min p.1 p.2 = 1 ∧ decide (p.1 ≤ p.2) = true} := by
      have heq : {p : ℝ × ℝ | min p.1 p.2 = 1 ∧ decide (p.1 ≤ p.2) = true} =
          {p : ℝ × ℝ | min p.1 p.2 = 1} ∩ {p : ℝ × ℝ | p.1 ≤ p.2} := by
        ext p; simp [decide_eq_true_eq]
      rw [heq]
      exact (measurableSet_eq.preimage (measurable_fst.min measurable_snd)).inter
        (measurableSet_le measurable_fst measurable_snd)
    rw [hpre, ← map_measureReal_apply (measurable_pi_apply 0) hm_set, hmap 0, measureReal_def]
    dsimp [μ]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ hm_set, smul_eq_mul]
    have h11 : ((1 : ℝ), (1 : ℝ)) ∈
        {p : ℝ × ℝ | min p.1 p.2 = 1 ∧ decide (p.1 ≤ p.2) = true} := by norm_num
    have h22 : ((2 : ℝ), (2 : ℝ)) ∉
        {p : ℝ × ℝ | min p.1 p.2 = 1 ∧ decide (p.1 ≤ p.2) = true} := by norm_num
    simp only [Set.indicator_of_mem h11, Set.indicator_of_notMem h22, Pi.one_apply, mul_one,
      mul_zero, add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    norm_num
  have hy_sub : ∀ j, 0 < atRiskProb t (Z 0) P j - eventProb t (Z 0) (Δ 0) P j := by
    intro j; rw [hy_val, hπ_val]; fin_cases j; norm_num
  have htrue : trueGreenwoodAsympVar (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) = 0 := by
    rw [hy_val, hπ_val, trueGreenwoodAsympVar_def]
    have hS : trueSurvival (![1] : Fin 1 → ℝ) ![1 / 2] = 1 / 2 := by
      rw [trueSurvival_def, Fin.prod_univ_one]; change 1 - (1 / 2 : ℝ) / 1 = 1 / 2; norm_num
    have hW : trueGreenwoodSum (![1] : Fin 1 → ℝ) ![1 / 2] = 1 := by
      rw [trueGreenwoodSum_def, Fin.sum_univ_one]; change (1 / 2 : ℝ) / (1 * (1 - 1 / 2)) = 1
      norm_num
    have hG : trueGreenwoodScale (![1] : Fin 1 → ℝ) ![1 / 2] = 1 / 4 := by
      rw [trueGreenwoodScale_def, hS, hW]; norm_num
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
      greenwoodScaleGrad_inl, greenwoodScaleGrad_inr, survCovMatrix_inl_inl,
      survCovMatrix_inl_inr, survCovMatrix_inr_inl, survCovMatrix_inr_inr, hS, hG]
    norm_num
  have hpap : paperGreenwoodVarLimit (atRiskProb t (Z 0) P) (eventProb t (Z 0) (Δ 0) P) =
      1 / 2 := by
    rw [hy_val, hπ_val, paperGreenwoodVarLimit_def, trueSurvival_def, trueGreenwoodSum_def,
      Fin.prod_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    norm_num
  have hcons := tendsto_prob_mul_cube_paperGreenwoodVarEst hmono hZ0 hΔ0 hindep hident
    (fun j ↦ by fin_cases j; norm_num [t]) hcov hy_sub
  refine ⟨hP, htrue, hpap, fun ε hε ↦ ?_⟩
  simpa only [hpap] using hcons ε hε

/-- Finite-sample uncensored discrepancy refutation of Theorem 2:
for complete observation of `N = 2` subjects at `t = ![1, 2]` with horizon `x = 1`, `S_hat = 1/2`,
so `trueGreenwoodVarEst = 0` whereas `paperGreenwoodVarEst = 1/16 ≠ 0`. -/
theorem erratum_hatR_uncensored_finite :
    let t : Fin 2 → ℝ := ![1, 2]
    let δ : Fin 2 → Bool := fun _ ↦ true
    0 < kaplanMeier t δ 1 ∧
    trueGreenwoodVarEst t δ 1 = 0 ∧
    paperGreenwoodVarEst t δ 1 = 1 / 16 ∧
    paperGreenwoodVarEst t δ 1 ≠ trueGreenwoodVarEst t δ 1 := by
  let t : Fin 2 → ℝ := ![1, 2]
  let δ : Fin 2 → Bool := fun _ ↦ true
  have hkm : kaplanMeier t δ 1 = 1 / 2 := by
    rw [kaplanMeier_true_eq_card_div, Fintype.card_fin]
    have hcard : (Finset.univ.filter fun i : Fin 2 ↦ (1 : ℝ) < t i).card = 1 := by
      have heq : (Finset.univ.filter fun i : Fin 2 ↦ (1 : ℝ) < t i) = {1} := by
        ext i; fin_cases i <;> simp [t]
      rw [heq, Finset.card_singleton]
    rw [hcard]; norm_num
  have hpos : 0 < kaplanMeier t δ 1 := by rw [hkm]; norm_num
  have htrue : trueGreenwoodVarEst t δ 1 = 0 := by
    rw [trueGreenwoodVarEst_true_eq t hpos, hkm]; norm_num
  have hpap : paperGreenwoodVarEst t δ 1 = 1 / 16 := by
    rw [paperGreenwoodVarEst_eq]
    have hD : (eventTimeFinset t δ).filter (· ≤ (1 : ℝ)) = {1} := by
      ext u
      simp only [Finset.mem_filter, mem_eventTimeFinset_iff, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, _, rfl⟩, hle⟩
        fin_cases i
        · rfl
        · norm_num [t] at hle
      · rintro rfl
        exact ⟨⟨0, rfl, rfl⟩, le_rfl⟩
    have hd1 : eventCountAt t δ 1 = 1 := by
      rw [eventCountAt_true]
      have hf : (Finset.univ.filter fun i : Fin 2 ↦ t i = (1 : ℝ)) = {0} := by
        ext i; fin_cases i <;> simp [t]
      rw [hf, Finset.card_singleton]
    have hy1 : atRiskCount t 1 = 2 := by
      rw [atRiskCount_def]
      have hf : (Finset.univ.filter fun i : Fin 2 ↦ (1 : ℝ) ≤ t i) = Finset.univ := by
        ext i; fin_cases i <;> simp [t]
      rw [hf, Finset.card_univ, Fintype.card_fin]
    have hW : greenwoodInnerSum t δ 1 = 1 / 2 := by
      rw [greenwoodInnerSum_def, hD, Finset.sum_singleton, hd1, hy1]; norm_num
    have hC : greenwoodCubeInnerSum t δ 1 = 1 / 2 := by
      rw [greenwoodCubeInnerSum_def, hD, Finset.sum_singleton, hd1, hy1]; norm_num
    rw [hkm, hW, hC]; norm_num
  exact ⟨hpos, htrue, hpap, by rw [htrue, hpap]; norm_num⟩

/-- Refutation of Section 4.4: the source paper estimates
`N^3 * A.Var(D_j)` via `π_j / (y_j * (y_j - π_j)^3)`, which treats random at-risk counts `n_j` as
deterministic constants and differs from the exact multivariate-delta asymptotic variance
`(greenwoodSummandCovMatrix y π)_jj`. On `tsiatisIndepLaw` at `j = 1`, `729 / 16 ≠ 3321 / 64`. -/
theorem erratum_hatCj_variance :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    π 1 / (y 1 * (y 1 - π 1) ^ 3) = 729 / 16 ∧
    greenwoodSummandCovMatrix y π 1 1 = 3321 / 64 ∧
    π 1 / (y 1 * (y 1 - π 1) ^ 3) ≠ greenwoodSummandCovMatrix y π 1 1 := by
  obtain ⟨_, _, _, _, _, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π
  have h1 : π 1 / (y 1 * (y 1 - π 1) ^ 3) = 729 / 16 := by
    dsimp [y, π]; rw [hy_vals, hπ_vals]; norm_num
  have h2 : greenwoodSummandCovMatrix y π 1 1 = 3321 / 64 := by
    dsimp [y, π]; rw [hy_vals, hπ_vals, greenwoodSummandCovMatrix_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
      greenwoodSummandJacobian_inl, greenwoodSummandJacobian_inr, survCovMatrix_inl_inl,
      survCovMatrix_inl_inr, survCovMatrix_inr_inl, survCovMatrix_inr_inr]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- Exact multivariate-delta asymptotic covariance `2 * A.Cov(2 * log S_hat, log W_hat)` denoted
`\Gamma_{\hat{A}}` in Section 4.2. -/
noncomputable def gammaAAsymp {k : ℕ} (y π : Fin k → ℝ) : ℝ :=
  let W := trueGreenwoodSum y π
  let g1 : Fin k ⊕ Fin k → ℝ := Sum.elim (fun j ↦ 2 * π j / (y j * (y j - π j)))
    (fun j ↦ -2 / (y j - π j))
  let g2 : Fin k ⊕ Fin k → ℝ := Sum.elim (fun j ↦ (1 / y j ^ 2 - 1 / (y j - π j) ^ 2) / W)
    (fun j ↦ (1 / (y j - π j) ^ 2) / W)
  2 * (g1 ⬝ᵥ (survCovMatrix y π).mulVec g2)

/-- Refutation of Section 4.2 (`\Gamma_{\hat{A}} = 0`): on `tsiatisIndepLaw`, the asymptotic
covariance term `gammaAAsymp` equals `-192 / 11 ≠ 0`. -/
theorem erratum_gammaA_nonzero :
    let y : Fin 2 → ℝ := atRiskProb twoGrid (tsiatisZ 0) tsiatisProdMeasure
    let π : Fin 2 → ℝ := eventProb twoGrid (tsiatisZ 0) (tsiatisΔ 0) tsiatisProdMeasure
    gammaAAsymp y π = -(192 / 11 : ℝ) ∧ gammaAAsymp y π ≠ 0 := by
  obtain ⟨_, _, _, _, _, hy_vals, hπ_vals⟩ := tsiatisModel_hypotheses
  intro y π
  have hval : gammaAAsymp y π = -(192 / 11 : ℝ) := by
    dsimp [gammaAAsymp, y, π]
    rw [hy_vals, hπ_vals]
    have hW : trueGreenwoodSum (![1, 4 / 9] : Fin 2 → ℝ) ![1 / 3, 2 / 9] = 11 / 4 := by
      rw [trueGreenwoodSum_def, Fin.sum_univ_two]
      change (1 / 3 : ℝ) / (1 * (1 - 1 / 3)) + (2 / 9) / ((4 / 9) * (4 / 9 - 2 / 9)) = 11 / 4
      norm_num
    rw [hW]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two,
      Sum.elim_inl, Sum.elim_inr, survCovMatrix_inl_inl, survCovMatrix_inl_inr,
      survCovMatrix_inr_inl, survCovMatrix_inr_inr]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Erratum2PaperVarianceAndSteps

end Papers.arxiv_2406_07994
