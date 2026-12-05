module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiajie Zhang, Yun Hui Lin, Gerardo
   Berbeglia, "Approximate Resolution of Stochastic Choice-based Discrete Planning",
   arXiv:2409.12436, https://arxiv.org/abs/2409.12436. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Probability.Concentration.EmpiricalBernstein
public import PaperLib.Probability.MonteCarlo.SampleAverage
public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Data.Set.Card
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2409_12436.Defs
public import Papers.arxiv_2409_12436.Formulation

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SAA Solution Gap Estimation, Convergence, Bias, and Monotonicity

Formalization of Section 4 (*Estimation of solution gap*) of Jiajie Zhang, Yun Hui Lin, and
Gerardo Berbeglia, *Approximate Resolution of Stochastic Choice-based Discrete Planning*
(`arXiv:2409.12436`), proved under standard Lean axioms.

## Main declarations

- **SAA objective, value, and optimal sets**: `saaEmpObj`, `saaMaxVal`,
  `saaMaxVal_eq_neg_saaOptimalValue`, `dppOptSet`, `saaOptSet`, `exists_saaMaxVal_attained`,
  `measurable_saaMaxVal`, `measurableSet_saaOptSet_subset`.
- **Exponential convergence**: `sub_scenarioRevenue_mem_Icc`, `sub_scenarioRevenue_card_bounds`,
  `exists_positive_optimality_gap`, `kleywegt_saaOptSet_subset_exp_bound`,
  `tendsto_prob_saaOptSet_subset`.
- **Bias, replication estimators, and sample-size monotonicity**: `integrable_saaMaxVal`,
  `dppOptVal_le_integral_saaMaxVal`, `repMean`, `integral_repMean_eq`,
  `dppOptVal_le_integral_repMean`, `leaveOneOut_avg_identity`, `integral_saaMaxVal_succ_le`,
  `integral_saaMaxVal_succ_le_of_iid`, `repMeanVar`, `repMeanVar_eq_sum`,
  `integral_repMeanVar_eq_variance_div`.
- **Lower bound, validation variance, and relative gap**: `exactLowerBound`, `validationMean`,
  `bestValidationVal`, `integral_validationMean_le_dppOptVal`, `validationMeanVar`,
  `totalEstVariance`, `totalEstStdDev`, `relOptGap`, `relOptGapUpper`, `relOptGapUpper_eq_add`,
  `relOptGap_le_relOptGapUpper`, `convexOn_inv_Ioi`, `integral_relOptGap_nonneg_of_indep`,
  `twoOptionFairCoin_gap_estimation_check`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2409.12436`), Section 4
(`\label{sec:SAA}`, lines 592–646, Footnotes 2–5, and Eqs. `(36)`–`(43)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_12436

open MeasureTheory

/-! ### Optimal solution sets and SAA value function -/

section SAAOptimalSets

variable {𝒥 Ξ : Type*} [Fintype 𝒥]

/-- Empirical SAA objective `N⁻¹ * ∑ i : Fin N, Q(x, ξ i)` for sample `ξ : Fin N → Ξ`. -/
noncomputable def saaEmpObj {N : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) (x : 𝒥 → ℝ) : ℝ :=
  ProbabilityTheory.saaIndexedObjective (scenarioRevenue R U) ξ x
lemma saaEmpObj_def {N : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) :
    saaEmpObj R U ξ =
      fun x ↦ ProbabilityTheory.saaIndexedObjective (scenarioRevenue R U) ξ x := by rfl
@[simp, grind =] lemma saaEmpObj_apply {N : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) (x : 𝒥 → ℝ) :
    saaEmpObj R U ξ x = ProbabilityTheory.saaIndexedObjective (scenarioRevenue R U) ξ x := by rfl

/-- Explicit finite-average expansion of `saaEmpObj`. -/
theorem saaEmpObj_eq_sum {N : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) (x : 𝒥 → ℝ) :
    saaEmpObj R U ξ x = (N : ℝ)⁻¹ * ∑ i : Fin N, scenarioRevenue R U x (ξ i) := by
  simp [saaEmpObj_apply, ProbabilityTheory.saaIndexedObjective_apply]

/-- Bridge between `adppObj` at `choiceIndicator` and `saaEmpObj`. -/
theorem adppObj_choiceIndicator_eq_saaEmpObj {N : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ)
    (x : 𝒥 → ℝ) :
    adppObj (fun i j ↦ R j (ξ i)) (fun i j ↦ choiceIndicator (fun k ↦ U k (ξ i)) x j) =
      saaEmpObj R U ξ x := by
  rw [adppObj_choiceIndicator_eq_saaIndexedObjective, saaEmpObj_apply,
    ProbabilityTheory.saaIndexedObjective_apply, ProbabilityTheory.saaIndexedObjective_apply]
  simp only [scenarioRevenue_apply, id_eq]

/-- Sample Average Approximation optimal value `v_N = sup_{x ∈ Ω} saaEmpObj R U ξ x`. -/
noncomputable def saaMaxVal {N : ℕ} (Ω : Set (𝒥 → ℝ)) (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) : ℝ :=
  sSup (saaEmpObj R U ξ '' Ω)
lemma saaMaxVal_def {N : ℕ} (Ω : Set (𝒥 → ℝ)) (R U : 𝒥 → Ξ → ℝ) :
    (saaMaxVal Ω R U : (Fin N → Ξ) → ℝ) = fun ξ ↦ sSup (saaEmpObj R U ξ '' Ω) := by rfl
@[simp, grind =] lemma saaMaxVal_apply {N : ℕ} (Ω : Set (𝒥 → ℝ)) (R U : 𝒥 → Ξ → ℝ)
    (ξ : Fin N → Ξ) : saaMaxVal Ω R U ξ = sSup (saaEmpObj R U ξ '' Ω) := by rfl

/-- Negation duality bridging maximization `saaMaxVal` over a nonempty `Finset` `D` to
minimization `ProbabilityTheory.saaOptimalValue` of negated scenario revenue. -/
theorem saaMaxVal_eq_neg_saaOptimalValue {N : ℕ} (D : Finset (𝒥 → ℝ)) (hD : D.Nonempty)
    (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) :
    saaMaxVal (D : Set (𝒥 → ℝ)) R U ξ =
      -ProbabilityTheory.saaOptimalValue D hD (fun x s ↦ -scenarioRevenue R U x s) ξ := by
  rw [saaMaxVal_apply, ProbabilityTheory.saaOptimalValue_def]
  let f := ProbabilityTheory.saaIndexedObjective (fun x s ↦ -scenarioRevenue R U x s) ξ
  have hneg : ∀ x, f x = -saaEmpObj R U ξ x := fun x ↦ by
    simp [f, saaEmpObj_apply, ProbabilityTheory.saaIndexedObjective_apply, mul_neg]
  obtain ⟨x₀, hx₀D, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hD f
  have hup : ∀ v ∈ saaEmpObj R U ξ '' (D : Set (𝒥 → ℝ)), v ≤ saaEmpObj R U ξ x₀ := by
    rintro _ ⟨x, hx, rfl⟩
    have hle := Finset.inf'_le f (Finset.mem_coe.mp hx)
    rw [hx₀_eq, hneg x₀, hneg x] at hle; linarith
  rw [show -D.inf' hD f = saaEmpObj R U ξ x₀ by rw [hx₀_eq, hneg x₀, neg_neg]]
  exact le_antisymm (csSup_le ⟨_, x₀, Finset.mem_coe.mpr hx₀D, rfl⟩ hup)
    (le_csSup ⟨_, hup⟩ ⟨x₀, Finset.mem_coe.mpr hx₀D, rfl⟩)

/-- Every feasible decision `x ∈ Ω` in a binary decision space is bounded above by `saaMaxVal`. -/
theorem le_saaMaxVal {N : ℕ} {Ω : Set (𝒥 → ℝ)} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ)
    (hΩ_bin : ∀ y ∈ Ω, Optimization.IsBinaryVec y) {x : 𝒥 → ℝ} (hx : x ∈ Ω) :
    saaEmpObj R U ξ x ≤ saaMaxVal Ω R U ξ :=
  le_csSup ((finite_isBinaryVec.subset hΩ_bin).image (saaEmpObj R U ξ)).bddAbove ⟨x, hx, rfl⟩

/-- Every feasible decision `x ∈ Ω` in a binary decision space is bounded above by `dppOptVal`. -/
theorem le_dppOptVal [MeasurableSpace Ξ] {Ω : Set (𝒥 → ℝ)} (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ)
    (hΩ_bin : ∀ y ∈ Ω, Optimization.IsBinaryVec y) {x : 𝒥 → ℝ} (hx : x ∈ Ω) :
    dppObjective ℙ R U x ≤ dppOptVal Ω ℙ R U := by
  rw [dppOptVal_def]
  exact le_csSup ((finite_isBinaryVec.subset hΩ_bin).image _).bddAbove ⟨x, hx, rfl⟩

/-- Set `{x ∈ Ω : dppObjective ℙ R U x = dppOptVal Ω ℙ R U}` of true optimal solutions. -/
def dppOptSet [MeasurableSpace Ξ] (Ω : Set (𝒥 → ℝ)) (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ) :
    Set (𝒥 → ℝ) := {x ∈ Ω | dppObjective ℙ R U x = dppOptVal Ω ℙ R U}
lemma dppOptSet_def [MeasurableSpace Ξ] (Ω : Set (𝒥 → ℝ)) (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ) :
    dppOptSet Ω ℙ R U = {x ∈ Ω | dppObjective ℙ R U x = dppOptVal Ω ℙ R U} := by rfl
@[simp, grind =] lemma mem_dppOptSet_iff [MeasurableSpace Ξ] {Ω : Set (𝒥 → ℝ)} {ℙ : Measure Ξ}
    {R U : 𝒥 → Ξ → ℝ} {x : 𝒥 → ℝ} :
    x ∈ dppOptSet Ω ℙ R U ↔ x ∈ Ω ∧ dppObjective ℙ R U x = dppOptVal Ω ℙ R U := by rfl

/-- Set `{x ∈ Ω : saaEmpObj R U ξ x = saaMaxVal Ω R U ξ}` of empirical SAA optimal solutions. -/
def saaOptSet {N : ℕ} (Ω : Set (𝒥 → ℝ)) (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) : Set (𝒥 → ℝ) :=
  {x ∈ Ω | saaEmpObj R U ξ x = saaMaxVal Ω R U ξ}
lemma saaOptSet_def {N : ℕ} (Ω : Set (𝒥 → ℝ)) (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ) :
    saaOptSet Ω R U ξ = {x ∈ Ω | saaEmpObj R U ξ x = saaMaxVal Ω R U ξ} := by rfl
@[simp, grind =] lemma mem_saaOptSet_iff {N : ℕ} {Ω : Set (𝒥 → ℝ)} {R U : 𝒥 → Ξ → ℝ}
    {ξ : Fin N → Ξ} {x : 𝒥 → ℝ} :
    x ∈ saaOptSet Ω R U ξ ↔ x ∈ Ω ∧ saaEmpObj R U ξ x = saaMaxVal Ω R U ξ := by rfl

/-- Any nonempty binary decision space `Ω` attains `saaMaxVal`, so `saaOptSet` is nonempty. -/
theorem exists_saaMaxVal_attained {N : ℕ} {Ω : Set (𝒥 → ℝ)} (R U : 𝒥 → Ξ → ℝ) (ξ : Fin N → Ξ)
    (hΩ_ne : Ω.Nonempty) (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x) :
    ∃ x ∈ saaOptSet Ω R U ξ, saaEmpObj R U ξ x = saaMaxVal Ω R U ξ := by
  obtain ⟨x, hxΩ, hxeq⟩ := Set.Nonempty.csSup_mem (hΩ_ne.image (saaEmpObj R U ξ))
    ((finite_isBinaryVec.subset hΩ_bin).image (saaEmpObj R U ξ))
  exact ⟨x, mem_saaOptSet_iff.mpr ⟨hxΩ, hxeq⟩, hxeq⟩

/-- Measurability of `saaEmpObj R U · x` on the product sample space `Fin N → Ξ`. -/
theorem measurable_saaEmpObj [MeasurableSpace Ξ] {N : ℕ} {R U : 𝒥 → Ξ → ℝ}
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j)) (x : 𝒥 → ℝ) :
    Measurable (fun ξ : Fin N → Ξ ↦ saaEmpObj R U ξ x) := by
  rw [funext fun ξ ↦ saaEmpObj_eq_sum R U ξ x]
  exact (Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_scenarioRevenue hR_meas hU_meas x).comp (measurable_pi_apply i)).const_mul _

/-- Measurability of `saaMaxVal Ω R U` on `Fin N → Ξ` for nonempty binary `Ω`. -/
theorem measurable_saaMaxVal [MeasurableSpace Ξ] {N : ℕ} {Ω : Set (𝒥 → ℝ)} {R U : 𝒥 → Ξ → ℝ}
    (hΩ_ne : Ω.Nonempty) (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j)) :
    Measurable (saaMaxVal Ω R U : (Fin N → Ξ) → ℝ) := by
  classical
  have hinf : ∀ (S : Finset (𝒥 → ℝ)) (hS : S.Nonempty),
      Measurable (fun ξ : Fin N → Ξ ↦ S.inf' hS (fun x ↦ -saaEmpObj R U ξ x)) := fun S hS ↦ by
    induction hS using Finset.Nonempty.cons_induction with
    | singleton x =>
      simp only [Finset.inf'_singleton]; exact (measurable_saaEmpObj hR_meas hU_meas x).neg
    | cons x _ _ hs ih =>
      simp only [Finset.inf'_cons hs]; exact (measurable_saaEmpObj hR_meas hU_meas x).neg.min ih
  have hΩ_fin : Ω.Finite := finite_isBinaryVec.subset hΩ_bin
  let D := hΩ_fin.toFinset
  have hD : D.Nonempty := hΩ_fin.toFinset_nonempty.mpr hΩ_ne
  suffices (saaMaxVal Ω R U : (Fin N → Ξ) → ℝ) =
      fun ξ ↦ -D.inf' hD (fun x ↦ -saaEmpObj R U ξ x) by rw [this]; exact (hinf D hD).neg
  ext ξ; rw [← hΩ_fin.coe_toFinset, saaMaxVal_eq_neg_saaOptimalValue D hD R U ξ,
    ProbabilityTheory.saaOptimalValue_def]
  congr 2; ext x; simp [saaEmpObj_apply, ProbabilityTheory.saaIndexedObjective_apply, mul_neg]

/-- Measurability of `{ω | saaOptSet Ω R U (fun i ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U}` for measurable
scenarios `ξ : Fin N → Ω_prob → Ξ` and nonempty binary `Ω`. -/
theorem measurableSet_saaOptSet_subset {Ω_prob : Type*} [MeasurableSpace Ξ]
    [MeasurableSpace Ω_prob] {N : ℕ} {Ω : Set (𝒥 → ℝ)} {ℙ : Measure Ξ} {R U : 𝒥 → Ξ → ℝ}
    {ξ : Fin N → Ω_prob → Ξ} (hΩ_ne : Ω.Nonempty)
    (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hξ_meas : ∀ i : Fin N, Measurable (ξ i)) :
    MeasurableSet {ω | saaOptSet Ω R U (fun i ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U} := by
  classical
  have hS_fin : (Ω \ dppOptSet Ω ℙ R U).Finite :=
    (finite_isBinaryVec.subset hΩ_bin).subset Set.sdiff_subset
  have htuple : Measurable (fun ω (i : Fin N) ↦ ξ i ω) := measurable_pi_iff.mpr hξ_meas
  suffices {ω | saaOptSet Ω R U (fun i ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U} =
      ⋂ x ∈ hS_fin.toFinset,
        {ω | saaEmpObj R U (fun i ↦ ξ i ω) x ≠ saaMaxVal Ω R U (fun i ↦ ξ i ω)} by
    rw [this]; exact Finset.measurableSet_biInter _ fun x _ ↦
      (measurableSet_eq_fun ((measurable_saaEmpObj hR_meas hU_meas x).comp htuple)
        ((measurable_saaMaxVal hΩ_ne hΩ_bin hR_meas hU_meas).comp htuple)).compl
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, hS_fin.mem_toFinset]
  exact ⟨fun hsub x hx hx_eq ↦ hx.2 (hsub (mem_saaOptSet_iff.mpr ⟨hx.1, hx_eq⟩)),
    fun hne x hx_saa ↦ by
      by_contra hnot; exact hne x ⟨(mem_saaOptSet_iff.mp hx_saa).1, hnot⟩ hx_saa.2⟩

end SAAOptimalSets

/-! ### Kleywegt–Shapiro–Homem-de-Mello exponential convergence -/

section ExponentialConvergence

variable {𝒥 Ξ Ω_prob : Type*} [Fintype 𝒥]

private lemma integrable_comp_scenarioRevenue [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsFiniteMeasure μ] {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ}
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    {ζ : Ω_prob → Ξ} (hζ : Measurable ζ) (x : 𝒥 → ℝ) :
    Integrable (fun ω ↦ scenarioRevenue R U x (ζ ω)) μ := by
  have : IsFiniteMeasure (μ.map ζ) := Measure.isFiniteMeasure_map μ ζ
  exact (integrable_scenarioRevenue hR_meas hU_meas hR_bdd x).comp_measurable hζ

/-- Bounded-difference range for `Q(g(x), s) - Q(x, s)` when `offerSet x` and `offerSet (g x)`
are nonempty and rewards lie in `[R_underbar, R_bar]`. -/
theorem sub_scenarioRevenue_mem_Icc {R U : 𝒥 → Ξ → ℝ} {g : (𝒥 → ℝ) → (𝒥 → ℝ)} {x : 𝒥 → ℝ}
    {s : Ξ} {R_underbar R_bar : ℝ} (hx : (offerSet x).Nonempty) (hgx : (offerSet (g x)).Nonempty)
    (hR : ∀ j : 𝒥, R_underbar ≤ R j s ∧ R j s ≤ R_bar) :
    R_underbar - R_bar ≤ scenarioRevenue R U (g x) s - scenarioRevenue R U x s ∧
      scenarioRevenue R U (g x) s - scenarioRevenue R U x s ≤ R_bar - R_underbar := by
  have h1 := scenarioRevenue_mem_Icc (U := U) hx hR
  have h2 := scenarioRevenue_mem_Icc (U := U) hgx hR
  exact ⟨by linarith, by linarith⟩

/-- Cardinality-scaled boundedness for `Q(g(x), s) - Q(x, s)` when `R_underbar ≤ 0 ≤ R_bar` and
`R j s ∈ [R_underbar, R_bar]`. -/
theorem sub_scenarioRevenue_card_bounds {R U : 𝒥 → Ξ → ℝ} {g : (𝒥 → ℝ) → (𝒥 → ℝ)} {x : 𝒥 → ℝ}
    {s : Ξ} {R_underbar R_bar : ℝ} (hR : ∀ j : 𝒥, R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hlo : R_underbar ≤ 0) (hhi : 0 ≤ R_bar) :
    (R_underbar - R_bar) * (Fintype.card 𝒥 : ℝ) ≤
        scenarioRevenue R U (g x) s - scenarioRevenue R U x s ∧
      scenarioRevenue R U (g x) s - scenarioRevenue R U x s ≤
        (R_bar - R_underbar) * (Fintype.card 𝒥 : ℝ) := by
  have h1 := scenarioRevenue_card_bounds (U := U) (x := x) hR hlo hhi
  have h2 := scenarioRevenue_card_bounds (U := U) (x := g x) hR hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Whenever `Ω \ dppOptSet Ω ℙ R U` is nonempty, there exists a strictly positive uniform
optimality gap `δ > 0` separating all suboptimal binary decisions from `dppOptVal`. -/
theorem exists_positive_optimality_gap [MeasurableSpace Ξ] {Ω : Set (𝒥 → ℝ)} (ℙ : Measure Ξ)
    (R U : 𝒥 → Ξ → ℝ) (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hSub : (Ω \ dppOptSet Ω ℙ R U).Nonempty) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω \ dppOptSet Ω ℙ R U, dppObjective ℙ R U x + δ ≤ dppOptVal Ω ℙ R U := by
  classical
  have hS_fin : (Ω \ dppOptSet Ω ℙ R U).Finite :=
    (finite_isBinaryVec.subset hΩ_bin).subset Set.sdiff_subset
  have hF : hS_fin.toFinset.Nonempty := hS_fin.toFinset_nonempty.mpr hSub
  refine ⟨hS_fin.toFinset.inf' hF (fun x ↦ dppOptVal Ω ℙ R U - dppObjective ℙ R U x),
    (Finset.lt_inf'_iff hF).mpr fun x hxF ↦ ?_, fun x hx ↦ ?_⟩
  · have hx := hS_fin.mem_toFinset.mp hxF
    exact sub_pos.mpr (lt_of_le_of_ne (le_dppOptVal ℙ R U hΩ_bin hx.1)
      fun heq ↦ hx.2 (mem_dppOptSet_iff.mpr ⟨hx.1, heq⟩))
  · linarith [Finset.inf'_le (fun y ↦ dppOptVal Ω ℙ R U - dppObjective ℙ R U y)
      (hS_fin.mem_toFinset.mpr hx)]

/-- Finite-sample exponential tail bound for `¬ (saaOptSet ... ⊆ dppOptSet ...)` under i.i.d.
bounded-reward scenarios, proved via Hoeffding's sub-Gaussian MGF lemma. -/
theorem kleywegt_saaOptSet_subset_exp_bound [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {Ω : Set (𝒥 → ℝ)}
    {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar δ : ℝ} {N : ℕ} {ξ : Fin N → Ω_prob → Ξ}
    (hΩ_ne : Ω.Nonempty) (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hR_lt : R_underbar < R_bar) (hN : 1 ≤ N) (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ : ∀ i : Fin N, Measurable (ξ i) ∧ μ.map (ξ i) = ℙ) (hδ_pos : 0 < δ)
    (hδ_gap : ∀ x ∈ Ω \ dppOptSet Ω ℙ R U, dppObjective ℙ R U x + δ ≤ dppOptVal Ω ℙ R U) :
    μ.real {ω | ¬ (saaOptSet Ω R U (fun i ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U)} ≤
      ((Ω \ dppOptSet Ω ℙ R U).ncard : ℝ) *
        Real.exp (-(N : ℝ) * δ ^ 2 / (2 * (R_bar - R_underbar) ^ 2)) := by
  classical
  have hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x := fun x hx ↦ (hΩ x hx).1
  obtain ⟨xStar, hxStar_mem, hxStar_opt⟩ := exists_dppOptVal_attained ℙ R U hΩ_ne hΩ_bin
  have hmean_rev : ∀ (y : 𝒥 → ℝ) (i : Fin N),
      ∫ ω, scenarioRevenue R U y (ξ i ω) ∂μ = dppObjective ℙ R U y := fun y i ↦ by
    rw [dppObjective_apply, ← (hξ i).2, integral_map (hξ i).1.aemeasurable
      (measurable_scenarioRevenue hR_meas hU_meas y).aestronglyMeasurable]
  have hint_rev : ∀ (y : 𝒥 → ℝ) (i : Fin N),
      Integrable (fun ω ↦ scenarioRevenue R U y (ξ i ω)) μ :=
    fun y i ↦ integrable_comp_scenarioRevenue hR_meas hU_meas hR_bdd (hξ i).1 y
  have hS_fin : (Ω \ dppOptSet Ω ℙ R U).Finite :=
    (finite_isBinaryVec.subset hΩ_bin).subset Set.sdiff_subset
  let F_sub := hS_fin.toFinset
  let a : ℝ := R_underbar - R_bar
  let b : ℝ := R_bar - R_underbar
  let c : NNReal := (‖b - a‖₊ / 2) ^ 2
  have hc_coe : (c : ℝ) = (R_bar - R_underbar) ^ 2 := by
    have hba : b - a = 2 * (R_bar - R_underbar) := by dsimp [a, b]; ring
    calc (c : ℝ) = ((‖b - a‖ : ℝ) / 2) ^ 2 := by exact_mod_cast rfl
      _ = ((2 * (R_bar - R_underbar)) / 2) ^ 2 := by
          rw [hba, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      _ = (R_bar - R_underbar) ^ 2 := by ring
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hN
  let Z : (𝒥 → ℝ) → Fin N → Ω_prob → ℝ :=
    fun x i ω ↦ scenarioRevenue R U x (ξ i ω) - scenarioRevenue R U xStar (ξ i ω)
  let X : (𝒥 → ℝ) → Fin N → Ω_prob → ℝ := fun x i ω ↦ Z x i ω - ∫ ω', Z x i ω' ∂μ
  have hinc : {ω | ¬ (saaOptSet Ω R U (fun i ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U)} ⊆
      ⋃ x ∈ F_sub, {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, X x i ω} := by
    intro ω hnot; simp only [Set.mem_ofPred_eq, Set.not_subset] at hnot
    rcases hnot with ⟨x, hx_saa_mem, hx_not_dpp⟩
    have hx_saa := mem_saaOptSet_iff.mp hx_saa_mem
    have hx_sub : x ∈ Ω \ dppOptSet Ω ℙ R U := ⟨hx_saa.1, hx_not_dpp⟩
    refine Set.mem_biUnion (hS_fin.mem_toFinset.mpr hx_sub) ?_
    have hle_max : saaEmpObj R U (fun i ↦ ξ i ω) xStar ≤ saaEmpObj R U (fun i ↦ ξ i ω) x :=
      hx_saa.2.symm ▸ le_saaMaxVal R U (fun i ↦ ξ i ω) hΩ_bin hxStar_mem
    rw [saaEmpObj_eq_sum, saaEmpObj_eq_sum] at hle_max
    have hsum_nonneg : 0 ≤ ∑ i : Fin N, Z x i ω := by
      have hsum_le := le_of_mul_le_mul_left hle_max (inv_pos.mpr hN_pos)
      rw [show (∑ i : Fin N, Z x i ω) = (∑ i : Fin N, scenarioRevenue R U x (ξ i ω)) -
          ∑ i : Fin N, scenarioRevenue R U xStar (ξ i ω) from Finset.sum_sub_distrib _ _]
      linarith
    have hmean_Z : ∀ i : Fin N, ∫ ω', Z x i ω' ∂μ ≤ -δ := fun i ↦ by
      have hint_sub := integral_sub (hint_rev x i) (hint_rev xStar i)
      dsimp only [Z]; rw [hint_sub, hmean_rev x i, hmean_rev xStar i, hxStar_opt]
      linarith [hδ_gap x hx_sub]
    have hsum_mean : ∑ i : Fin N, (∫ ω', Z x i ω' ∂μ) ≤ -((N : ℝ) * δ) :=
      (Finset.sum_le_sum fun i _ ↦ hmean_Z i).trans_eq (by simp)
    have hsum_X : ∑ i : Fin N, X x i ω =
        (∑ i : Fin N, Z x i ω) - ∑ i : Fin N, (∫ ω', Z x i ω' ∂μ) := Finset.sum_sub_distrib _ _
    change (N : ℝ) * δ ≤ ∑ i : Fin N, X x i ω; linarith
  have hterm : ∀ x ∈ F_sub, μ.real {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, X x i ω} ≤
      Real.exp (-(N : ℝ) * δ ^ 2 / (2 * (R_bar - R_underbar) ^ 2)) := fun x hxF ↦ by
    have hx_sub := hS_fin.mem_toFinset.mp hxF
    have hX_indep : ProbabilityTheory.iIndepFun (X x) μ := h_indep.comp
      (fun i s ↦ (scenarioRevenue R U x s - scenarioRevenue R U xStar s) - ∫ ω', Z x i ω' ∂μ)
      fun i ↦ ((measurable_scenarioRevenue hR_meas hU_meas x).sub
        (measurable_scenarioRevenue hR_meas hU_meas xStar)).sub_const _
    have hX_subG : ∀ i ∈ (Finset.univ : Finset (Fin N)),
        ProbabilityTheory.HasSubgaussianMGF (X x i) c μ := fun i _ ↦ by
      have hZ_meas : Measurable (Z x i) := ((measurable_scenarioRevenue hR_meas hU_meas x).sub
        (measurable_scenarioRevenue hR_meas hU_meas xStar)).comp (hξ i).1
      refine ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hZ_meas.aemeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hb1 := scenarioRevenue_mem_Icc (U := U) (hΩ x hx_sub.1).2 (fun j ↦ hR_bdd j (ξ i ω))
      have hb2 := scenarioRevenue_mem_Icc (U := U) (hΩ xStar hxStar_mem).2
        (fun j ↦ hR_bdd j (ξ i ω))
      exact ⟨by dsimp [Z, a]; linarith, by dsimp [Z, b]; linarith⟩
    refine (ProbabilityTheory.HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      hX_indep hX_subG (mul_nonneg hN_pos.le hδ_pos.le)).trans_eq (congrArg Real.exp ?_)
    have hsum_c : (∑ _i ∈ (Finset.univ : Finset (Fin N)), c : NNReal) = (N : NNReal) * c := by
      simp
    push_cast [hsum_c, hc_coe]
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hR_ne : (R_bar - R_underbar) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.mpr hR_lt).ne'
    field_simp [hN_ne, hR_ne]
  calc μ.real {ω | ¬ (saaOptSet Ω R U (fun i ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U)}
      ≤ ∑ x ∈ F_sub, μ.real {ω | (N : ℝ) * δ ≤ ∑ i : Fin N, X x i ω} :=
        (measureReal_mono hinc (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le F_sub _)
    _ ≤ ∑ _x ∈ F_sub, Real.exp (-(N : ℝ) * δ ^ 2 / (2 * (R_bar - R_underbar) ^ 2)) :=
        Finset.sum_le_sum hterm
    _ = ((Ω \ dppOptSet Ω ℙ R U).ncard : ℝ) *
          Real.exp (-(N : ℝ) * δ ^ 2 / (2 * (R_bar - R_underbar) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; congr 1
        exact_mod_cast (Set.ncard_eq_toFinset_card _ hS_fin).symm

/-- Along an i.i.d. sequence `ξ : ℕ → Ω_prob → Ξ`, the failure probability tends to `0` and the
inclusion probability `μ.real {ω | saaOptSet ... ⊆ dppOptSet ...}` tends to `1` as `N → ∞`. -/
theorem tendsto_prob_saaOptSet_subset [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {Ω : Set (𝒥 → ℝ)}
    {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ} {ξ : ℕ → Ω_prob → Ξ}
    (hΩ_ne : Ω.Nonempty) (hΩ : ∀ x ∈ Ω, Optimization.IsBinaryVec x ∧ (offerSet x).Nonempty)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hR_lt : R_underbar < R_bar) (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ : ∀ n : ℕ, Measurable (ξ n) ∧ μ.map (ξ n) = ℙ) :
    Filter.Tendsto
        (fun N : ℕ ↦ μ.real {ω | ¬ (saaOptSet Ω R U (fun i : Fin N ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U)})
        Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun N : ℕ ↦ μ.real {ω | saaOptSet Ω R U (fun i : Fin N ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U})
        Filter.atTop (nhds 1) := by
  have hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x := fun x hx ↦ (hΩ x hx).1
  obtain ⟨δ, hδ_pos, hδ_gap⟩ : ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Ω \ dppOptSet Ω ℙ R U, dppObjective ℙ R U x + δ ≤ dppOptVal Ω ℙ R U := by
    by_cases hSub : (Ω \ dppOptSet Ω ℙ R U).Nonempty
    · exact exists_positive_optimality_gap ℙ R U hΩ_bin hSub
    · rw [Set.not_nonempty_iff_eq_empty] at hSub
      exact ⟨1, zero_lt_one, fun x hx ↦ False.elim (Set.notMem_empty x (hSub ▸ hx))⟩
  let rate : ℝ := δ ^ 2 / (2 * (R_bar - R_underbar) ^ 2)
  have hrate_pos : 0 < rate := by have := sub_pos.mpr hR_lt; positivity
  have hexp_zero : Filter.Tendsto
      (fun N : ℕ ↦ ((Ω \ dppOptSet Ω ℙ R U).ncard : ℝ) *
        Real.exp (-(N : ℝ) * δ ^ 2 / (2 * (R_bar - R_underbar) ^ 2)))
      Filter.atTop (nhds 0) := by
    have hmul0 := (Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
      ((Filter.Tendsto.const_mul_atTop hrate_pos Filter.tendsto_id).comp
        tendsto_natCast_atTop_atTop))).const_mul ((Ω \ dppOptSet Ω ℙ R U).ncard : ℝ)
    rw [mul_zero] at hmul0
    exact hmul0.congr fun N ↦
      congrArg _ (congrArg Real.exp (by simp only [Function.comp_apply, id_eq, rate]; ring))
  have hfail : Filter.Tendsto
      (fun N : ℕ ↦ μ.real {ω | ¬ (saaOptSet Ω R U (fun i : Fin N ↦ ξ i ω) ⊆ dppOptSet Ω ℙ R U)})
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_zero
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    exact kleywegt_saaOptSet_subset_exp_bound hΩ_ne hΩ hR_meas hU_meas hR_bdd hR_lt hN
      (h_indep.precomp Fin.val_injective) (fun i ↦ hξ i) hδ_pos hδ_gap
  refine ⟨hfail, ?_⟩
  have hlim := (tendsto_const_nhds (x := (1 : ℝ))).sub hfail; rw [sub_zero] at hlim
  refine hlim.congr fun N ↦ ?_
  have hcompl := probReal_compl_eq_one_sub (μ := μ)
    (measurableSet_saaOptSet_subset (ℙ := ℙ) hΩ_ne hΩ_bin hR_meas hU_meas
      fun i : Fin N ↦ (hξ i).1)
  rw [Set.compl_ofPred] at hcompl; linarith

end ExponentialConvergence

/-! ### Positive bias, unbiased replication mean/variance, and sample-size monotonicity -/

section BiasReplicationAndMonotonicity

variable {𝒥 Ξ Ω_prob : Type*} [Fintype 𝒥]

/-- Integrability of `ω ↦ saaMaxVal Ω R U (fun i ↦ ξ i ω)` on any finite measure space under
measurable bounded rewards and nonempty binary `Ω`. -/
theorem integrable_saaMaxVal [MeasurableSpace Ξ] [MeasurableSpace Ω_prob] {μ : Measure Ω_prob}
    [IsFiniteMeasure μ] {N : ℕ} {Ω : Set (𝒥 → ℝ)} {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ}
    {ξ : Fin N → Ω_prob → Ξ} (hΩ_ne : Ω.Nonempty)
    (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hξ_meas : ∀ i : Fin N, Measurable (ξ i)) :
    Integrable (fun ω ↦ saaMaxVal Ω R U (fun i ↦ ξ i ω)) μ := by
  classical
  have hΩ_fin : Ω.Finite := finite_isBinaryVec.subset hΩ_bin
  let D := hΩ_fin.toFinset
  have hD : D.Nonempty := hΩ_fin.toFinset_nonempty.mpr hΩ_ne
  suffices (fun ω ↦ saaMaxVal Ω R U (fun i ↦ ξ i ω)) = fun ω ↦
      -ProbabilityTheory.saaOptimalValue D hD (fun x s ↦ -scenarioRevenue R U x s)
        (fun i ↦ ξ i ω) by
    rw [this]; exact (ProbabilityTheory.integrable_saaOptimalValue hD fun x _ i ↦
      (integrable_comp_scenarioRevenue hR_meas hU_meas hR_bdd (hξ_meas i) x).neg).neg
  ext ω; rw [← hΩ_fin.coe_toFinset, saaMaxVal_eq_neg_saaOptimalValue D hD R U (fun i ↦ ξ i ω)]

/-- Positive expected bias `dppOptVal ≤ 𝔼[saaMaxVal]` for `1 ≤ N` with scenarios of law `ℙ`. -/
theorem dppOptVal_le_integral_saaMaxVal [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {N : ℕ} {Ω : Set (𝒥 → ℝ)}
    {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ} {ξ : Fin N → Ω_prob → Ξ}
    (hN : 1 ≤ N) (hΩ_ne : Ω.Nonempty) (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hξ : ∀ i : Fin N, Measurable (ξ i) ∧ μ.map (ξ i) = ℙ) :
    dppOptVal Ω ℙ R U ≤ ∫ ω, saaMaxVal Ω R U (fun i ↦ ξ i ω) ∂μ := by
  obtain ⟨xBar, hxBar_mem, hxBar_opt⟩ := exists_dppOptVal_attained ℙ R U hΩ_ne hΩ_bin
  have : Nonempty (Fin N) := ⟨⟨0, Nat.lt_of_succ_le hN⟩⟩
  have hint_i : ∀ i : Fin N, Integrable (fun ω ↦ scenarioRevenue R U xBar (ξ i ω)) μ :=
    fun i ↦ integrable_comp_scenarioRevenue hR_meas hU_meas hR_bdd (hξ i).1 xBar
  have hmean_i : ∀ i : Fin N,
      ∫ ω, scenarioRevenue R U xBar (ξ i ω) ∂μ = dppObjective ℙ R U xBar := fun i ↦ by
    rw [dppObjective_apply, ← (hξ i).2, integral_map (hξ i).1.aemeasurable
      (measurable_scenarioRevenue hR_meas hU_meas xBar).aestronglyMeasurable]
  rw [← hxBar_opt, ← ProbabilityTheory.integral_saaIndexedObjective_eq hint_i hmean_i]
  exact integral_mono (ProbabilityTheory.integrable_saaIndexedObjective hint_i)
    (integrable_saaMaxVal hΩ_ne hΩ_bin hR_meas hU_meas hR_bdd fun i ↦ (hξ i).1)
    fun ω ↦ le_saaMaxVal R U (fun i ↦ ξ i ω) hΩ_bin hxBar_mem

/-- Replication mean estimator `M⁻¹ * ∑ m : Fin M, v m` across `M` SAA replications. -/
noncomputable def repMean {M : ℕ} (v : Fin M → ℝ) : ℝ := ProbabilityTheory.sampleMean v
lemma repMean_def {M : ℕ} :
    (repMean : (Fin M → ℝ) → ℝ) = fun v ↦ ProbabilityTheory.sampleMean v := by rfl
@[simp, grind =] lemma repMean_apply {M : ℕ} (v : Fin M → ℝ) :
    repMean v = ProbabilityTheory.sampleMean v := by rfl

/-- Finite-sum representation `M⁻¹ * ∑ m : Fin M, v m` of `repMean`. -/
theorem repMean_eq_sum {M : ℕ} (v : Fin M → ℝ) :
    repMean v = (M : ℝ)⁻¹ * ∑ m : Fin M, v m := by
  simp [repMean_apply, ProbabilityTheory.sampleMean_apply, div_eq_inv_mul]

/-- Unbiasedness of `repMean` for `M ≥ 1` (`[NeZero M]`) and common-mean replications `V`. -/
theorem integral_repMean_eq [MeasurableSpace Ω_prob] {μ : Measure Ω_prob} {M : ℕ} [NeZero M]
    {V : Fin M → Ω_prob → ℝ} (hint : ∀ m : Fin M, Integrable (V m) μ)
    (hmean : ∀ m : Fin M, ∫ ω, V m ω ∂μ = ∫ ω, V 0 ω ∂μ) :
    ∫ ω, repMean (fun m ↦ V m ω) ∂μ = ∫ ω, V 0 ω ∂μ := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [funext fun ω ↦ repMean_eq_sum (fun m ↦ V m ω), integral_const_mul,
    integral_finsetSum Finset.univ fun m _ ↦ hint m, Finset.sum_congr rfl fun m _ ↦ hmean m,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    inv_mul_cancel_left₀ hM_ne]

/-- Statistical upper-bound inequality `dppOptVal ≤ 𝔼[repMean]` across identically distributed SAA
replications. -/
theorem dppOptVal_le_integral_repMean [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {M N : ℕ} [NeZero M]
    {Ω : Set (𝒥 → ℝ)} {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ}
    {ξ : Fin M → Fin N → Ω_prob → Ξ} (hN : 1 ≤ N) (hΩ_ne : Ω.Nonempty)
    (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hξ_meas : ∀ (m : Fin M) (i : Fin N), Measurable (ξ m i))
    (hξ_0 : ∀ i : Fin N, μ.map (ξ 0 i) = ℙ)
    (h_ident : ∀ m : Fin M,
      ProbabilityTheory.IdentDistrib (fun ω i ↦ ξ m i ω) (fun ω i ↦ ξ 0 i ω) μ μ) :
    dppOptVal Ω ℙ R U ≤ ∫ ω, repMean (fun m ↦ saaMaxVal Ω R U (fun i ↦ ξ m i ω)) ∂μ := by
  have hmeas_max := measurable_saaMaxVal (N := N) hΩ_ne hΩ_bin hR_meas hU_meas
  rw [integral_repMean_eq (fun m ↦ integrable_saaMaxVal hΩ_ne hΩ_bin hR_meas hU_meas hR_bdd
    fun i ↦ hξ_meas m i) (fun m ↦ ((h_ident m).comp hmeas_max).integral_eq)]
  exact dppOptVal_le_integral_saaMaxVal hN hΩ_ne hΩ_bin hR_meas hU_meas hR_bdd
    fun i ↦ ⟨hξ_meas 0 i, hξ_0 i⟩

/-- Leave-one-out algebraic identity expressing an `(N + 1)`-sample average as the average of its
`N + 1` leave-one-out `N`-sample averages for `1 ≤ N`. -/
theorem leaveOneOut_avg_identity {N : ℕ} (hN : 1 ≤ N) (f : Fin (N + 1) → ℝ) :
    ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ k : Fin (N + 1), f k =
      ((N + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (N + 1), (N : ℝ)⁻¹ * ∑ j : Fin N, f (i.succAbove j) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_succ_le hN))
  have hdouble : ∑ i : Fin (N + 1), ∑ j : Fin N, f (i.succAbove j) =
      (N : ℝ) * ∑ k : Fin (N + 1), f k := by
    calc ∑ i : Fin (N + 1), ∑ j : Fin N, f (i.succAbove j)
        = ∑ i : Fin (N + 1), ((∑ k : Fin (N + 1), f k) - f i) :=
          Finset.sum_congr rfl fun i _ ↦ by linarith [Fin.sum_univ_succAbove f i]
      _ = (N : ℝ) * ∑ k : Fin (N + 1), f k := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]; push_cast; ring
  rw [← Finset.mul_sum, hdouble, inv_mul_cancel_left₀ hN_ne]

/-- Under i.i.d. scenarios `ξ : Fin (N + 1) → Ω_prob → Ξ` with common marginal `ℙ`, every
leave-one-out `N`-tuple has the same joint distribution as the prefix `N`-tuple. -/
theorem identDistrib_succAbove_castSucc_of_iIndepFun [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} {ℙ : Measure Ξ} {N : ℕ}
    {ξ : Fin (N + 1) → Ω_prob → Ξ} (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ : ∀ k : Fin (N + 1), Measurable (ξ k) ∧ μ.map (ξ k) = ℙ) (i : Fin (N + 1)) :
    ProbabilityTheory.IdentDistrib (fun ω (j : Fin N) ↦ ξ (i.succAbove j) ω)
      (fun ω (j : Fin N) ↦ ξ j.castSucc ω) μ μ := by
  refine ⟨(measurable_pi_iff.mpr fun j : Fin N ↦ (hξ (i.succAbove j)).1).aemeasurable,
    (measurable_pi_iff.mpr fun j : Fin N ↦ (hξ j.castSucc).1).aemeasurable, ?_⟩
  have h1 := (h_indep.precomp Fin.succAbove_right_injective).map_fun_eq_pi_map
    (fun j : Fin N ↦ (hξ (i.succAbove j)).1.aemeasurable)
  have h2 := (h_indep.precomp (Fin.castSucc_injective N)).map_fun_eq_pi_map
    (fun j : Fin N ↦ (hξ j.castSucc).1.aemeasurable)
  exact (h1.trans (congrArg Measure.pi (funext fun j : Fin N ↦ (hξ (i.succAbove j)).2))).trans
    (h2.trans (congrArg Measure.pi (funext fun j : Fin N ↦ (hξ j.castSucc).2))).symm

/-- Sample-size monotonicity `𝔼[v_{N+1}] ≤ 𝔼[v_N]` under leave-one-out exchangeability. -/
theorem integral_saaMaxVal_succ_le [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsFiniteMeasure μ] {N : ℕ} {Ω : Set (𝒥 → ℝ)} {R U : 𝒥 → Ξ → ℝ}
    {R_underbar R_bar : ℝ} {ξ : Fin (N + 1) → Ω_prob → Ξ} (hN : 1 ≤ N) (hΩ_ne : Ω.Nonempty)
    (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hξ_meas : ∀ k : Fin (N + 1), Measurable (ξ k))
    (h_exch : ∀ i : Fin (N + 1),
      ProbabilityTheory.IdentDistrib (fun ω (j : Fin N) ↦ ξ (i.succAbove j) ω)
        (fun ω (j : Fin N) ↦ ξ j.castSucc ω) μ μ) :
    ∫ ω, saaMaxVal Ω R U (fun k : Fin (N + 1) ↦ ξ k ω) ∂μ ≤
      ∫ ω, saaMaxVal Ω R U (fun j : Fin N ↦ ξ j.castSucc ω) ∂μ := by
  have hint_sub : ∀ i : Fin (N + 1),
      Integrable (fun ω ↦ saaMaxVal Ω R U (fun j : Fin N ↦ ξ (i.succAbove j) ω)) μ := fun i ↦
    integrable_saaMaxVal hΩ_ne hΩ_bin hR_meas hU_meas hR_bdd fun j ↦ hξ_meas (i.succAbove j)
  have hmeas_max := measurable_saaMaxVal (N := N) hΩ_ne hΩ_bin hR_meas hU_meas
  refine (integral_mono (integrable_saaMaxVal hΩ_ne hΩ_bin hR_meas hU_meas hR_bdd hξ_meas)
    ((integrable_finsetSum Finset.univ fun i _ ↦ hint_sub i).const_mul (((N + 1 : ℕ) : ℝ)⁻¹))
    fun ω ↦ csSup_le (hΩ_ne.image _) ?_).trans_eq ?_
  · rintro _ ⟨x, hxΩ, rfl⟩
    rw [saaEmpObj_eq_sum, leaveOneOut_avg_identity hN (fun k ↦ scenarioRevenue R U x (ξ k ω))]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    rw [← saaEmpObj_eq_sum]; exact le_saaMaxVal R U _ hΩ_bin hxΩ
  · rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_sub i]
    refine (congrArg _ (Finset.sum_congr rfl fun i _ ↦
      ((h_exch i).comp hmeas_max).integral_eq)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      inv_mul_cancel_left₀ (by positivity)]; rfl

/-- Direct i.i.d. specialization of `integral_saaMaxVal_succ_le`. -/
theorem integral_saaMaxVal_succ_le_of_iid [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {N : ℕ} {Ω : Set (𝒥 → ℝ)}
    {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ} {ξ : Fin (N + 1) → Ω_prob → Ξ}
    (hN : 1 ≤ N) (hΩ_ne : Ω.Nonempty) (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (h_indep : ProbabilityTheory.iIndepFun ξ μ)
    (hξ : ∀ k : Fin (N + 1), Measurable (ξ k) ∧ μ.map (ξ k) = ℙ) :
    ∫ ω, saaMaxVal Ω R U (fun k : Fin (N + 1) ↦ ξ k ω) ∂μ ≤
      ∫ ω, saaMaxVal Ω R U (fun j : Fin N ↦ ξ j.castSucc ω) ∂μ :=
  integral_saaMaxVal_succ_le hN hΩ_ne hΩ_bin hR_meas hU_meas hR_bdd (fun k ↦ (hξ k).1)
    (identDistrib_succAbove_castSucc_of_iIndepFun h_indep hξ)

/-- Estimated variance of the replication mean `repMean`. -/
noncomputable def repMeanVar {M : ℕ} (v : Fin M → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance v / (M : ℝ)
lemma repMeanVar_def {M : ℕ} :
    (repMeanVar : (Fin M → ℝ) → ℝ) =
      fun v ↦ ProbabilityTheory.unbiasedSampleVariance v / (M : ℝ) := by rfl
@[simp, grind =] lemma repMeanVar_apply {M : ℕ} (v : Fin M → ℝ) :
    repMeanVar v = ProbabilityTheory.unbiasedSampleVariance v / (M : ℝ) := by rfl

/-- Explicit sum representation `(M * (M - 1))⁻¹ * ∑ m, (v m - repMean v) ^ 2` of `repMeanVar`. -/
theorem repMeanVar_eq_sum {M : ℕ} (v : Fin M → ℝ) :
    repMeanVar v = ((M : ℝ) * ((M : ℝ) - 1))⁻¹ * ∑ m : Fin M, (v m - repMean v) ^ 2 := by
  rw [repMeanVar_apply, ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin, div_div,
    mul_comm ((M : ℝ) - 1) (M : ℝ), div_eq_inv_mul]; simp only [repMean_apply]

/-- Nonnegativity of `repMeanVar`. -/
theorem repMeanVar_nonneg {M : ℕ} (v : Fin M → ℝ) : 0 ≤ repMeanVar v :=
  div_nonneg (ProbabilityTheory.unbiasedSampleVariance_nonneg v) (Nat.cast_nonneg M)

/-- Unbiasedness of `repMeanVar`: for `2 ≤ M` and i.i.d. `L²(μ)` replications `V`,
`𝔼[repMeanVar V] = Var(V 0) / M`. -/
theorem integral_repMeanVar_eq_variance_div [MeasurableSpace Ω_prob] {μ : Measure Ω_prob}
    [IsProbabilityMeasure μ] {M : ℕ} [NeZero M] (hM : 2 ≤ M) {V : Fin M → Ω_prob → ℝ}
    (h_indep : ProbabilityTheory.iIndepFun V μ)
    (h_ident : ∀ m : Fin M, ProbabilityTheory.IdentDistrib (V m) (V 0) μ μ)
    (hL2 : MemLp (V 0) 2 μ) :
    ∫ ω, repMeanVar (fun m ↦ V m ω) ∂μ = ProbabilityTheory.variance (V 0) μ / (M : ℝ) := by
  simp only [repMeanVar_apply]
  rw [integral_div, ProbabilityTheory.integral_unbiasedSampleVariance_eq_variance
    (by simpa using hM) 0 h_indep h_ident hL2]

end BiasReplicationAndMonotonicity

/-! ### Lower bound, validation variance, total variance, and relative gap estimators -/

section LowerBoundAndRelativeGap

variable {𝒥 Ξ Ω_prob : Type*} [Fintype 𝒥]

/-- Exact candidate lower bound `sup_{m : Fin M} dppObjective ℙ R U (cand m)`. -/
noncomputable def exactLowerBound [MeasurableSpace Ξ] {M : ℕ} (ℙ : Measure Ξ)
    (R U : 𝒥 → Ξ → ℝ) (cand : Fin M → 𝒥 → ℝ) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ dppObjective ℙ R U (cand m))
lemma exactLowerBound_def [MeasurableSpace Ξ] {M : ℕ} (ℙ : Measure Ξ) (R U : 𝒥 → Ξ → ℝ) :
    (exactLowerBound ℙ R U : (Fin M → 𝒥 → ℝ) → ℝ) =
      fun cand ↦ sSup (Set.range fun m : Fin M ↦ dppObjective ℙ R U (cand m)) := by rfl
@[simp, grind =] lemma exactLowerBound_apply [MeasurableSpace Ξ] {M : ℕ} (ℙ : Measure Ξ)
    (R U : 𝒥 → Ξ → ℝ) (cand : Fin M → 𝒥 → ℝ) :
    exactLowerBound ℙ R U cand =
      sSup (Set.range fun m : Fin M ↦ dppObjective ℙ R U (cand m)) := by rfl

/-- Deterministic lower-bound inequality `exactLowerBound ℙ R U cand ≤ dppOptVal Ω ℙ R U` for
`1 ≤ M` feasible binary candidates `cand m ∈ Ω`. -/
theorem exactLowerBound_le_dppOptVal [MeasurableSpace Ξ] {M : ℕ} {Ω : Set (𝒥 → ℝ)}
    {ℙ : Measure Ξ} {R U : 𝒥 → Ξ → ℝ} {cand : Fin M → 𝒥 → ℝ} (hM : 1 ≤ M)
    (hΩ_bin : ∀ x ∈ Ω, Optimization.IsBinaryVec x) (hcand : ∀ m : Fin M, cand m ∈ Ω) :
    exactLowerBound ℙ R U cand ≤ dppOptVal Ω ℙ R U := by
  refine csSup_le ⟨_, (⟨0, Nat.lt_of_succ_le hM⟩ : Fin M), rfl⟩ ?_
  rintro _ ⟨m, rfl⟩; exact le_dppOptVal ℙ R U hΩ_bin (hcand m)

/-- Out-of-sample validation mean `(N')⁻¹ * ∑ k : Fin N', Q(x, ξ' k)` on sample `ξ'`. -/
noncomputable def validationMean {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ) (x : 𝒥 → ℝ) : ℝ :=
  saaEmpObj R U ξ' x
lemma validationMean_def {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ) :
    validationMean R U ξ' = fun x ↦ saaEmpObj R U ξ' x := by rfl
@[simp, grind =] lemma validationMean_apply {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ)
    (x : 𝒥 → ℝ) : validationMean R U ξ' x = saaEmpObj R U ξ' x := by rfl

/-- Best estimated validation lower bound `sup_{m : Fin M} validationMean R U ξ' (cand m)`. -/
noncomputable def bestValidationVal {M N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ)
    (cand : Fin M → 𝒥 → ℝ) : ℝ :=
  sSup (Set.range fun m : Fin M ↦ validationMean R U ξ' (cand m))
lemma bestValidationVal_def {M N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ) :
    (bestValidationVal R U ξ' : (Fin M → 𝒥 → ℝ) → ℝ) =
      fun cand ↦ sSup (Set.range fun m : Fin M ↦ validationMean R U ξ' (cand m)) := by rfl
@[simp, grind =] lemma bestValidationVal_apply {M N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ)
    (cand : Fin M → 𝒥 → ℝ) : bestValidationVal R U ξ' cand =
      sSup (Set.range fun m : Fin M ↦ validationMean R U ξ' (cand m)) := by rfl

/-- Attainment of `bestValidationVal` by a best candidate `cand m*` when `1 ≤ M`. -/
theorem exists_bestValidationVal_attained {M N' : ℕ} (hM : 1 ≤ M) (R U : 𝒥 → Ξ → ℝ)
    (ξ' : Fin N' → Ξ) (cand : Fin M → 𝒥 → ℝ) :
    ∃ m : Fin M, validationMean R U ξ' (cand m) = bestValidationVal R U ξ' cand := by
  have : Nonempty (Fin M) := ⟨⟨0, Nat.lt_of_succ_le hM⟩⟩
  exact Set.Nonempty.csSup_mem
    (Set.range_nonempty (fun m : Fin M ↦ validationMean R U ξ' (cand m))) (Set.finite_range _)

/-- Unbiasedness of `validationMean` at any fixed decision `x` for `1 ≤ N'`. -/
theorem integral_validationMean_eq [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {N' : ℕ}
    {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ} {ξ' : Fin N' → Ω_prob → Ξ} (hN' : 1 ≤ N')
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hξ' : ∀ k : Fin N', Measurable (ξ' k) ∧ μ.map (ξ' k) = ℙ) (x : 𝒥 → ℝ) :
    ∫ ω, validationMean R U (fun k ↦ ξ' k ω) x ∂μ = dppObjective ℙ R U x := by
  have : Nonempty (Fin N') := ⟨⟨0, Nat.lt_of_succ_le hN'⟩⟩
  simp only [validationMean_apply, saaEmpObj_apply]
  refine ProbabilityTheory.integral_saaIndexedObjective_eq
    (fun k ↦ integrable_comp_scenarioRevenue hR_meas hU_meas hR_bdd (hξ' k).1 x) fun k ↦ ?_
  rw [dppObjective_apply, ← (hξ' k).2, integral_map (hξ' k).1.aemeasurable
    (measurable_scenarioRevenue hR_meas hU_meas x).aestronglyMeasurable]

/-- Statistical lower-bound property for fixed `x ∈ Ω` and `1 ≤ N'`:
`𝔼[validationMean R U ξ' x] = dppObjective ℙ R U x ≤ dppOptVal Ω ℙ R U`. -/
theorem integral_validationMean_le_dppOptVal [MeasurableSpace Ξ] [MeasurableSpace Ω_prob]
    {μ : Measure Ω_prob} [IsProbabilityMeasure μ] {ℙ : Measure Ξ} {N' : ℕ} {Ω : Set (𝒥 → ℝ)}
    {R U : 𝒥 → Ξ → ℝ} {R_underbar R_bar : ℝ} {ξ' : Fin N' → Ω_prob → Ξ} (hN' : 1 ≤ N')
    (hΩ_bin : ∀ y ∈ Ω, Optimization.IsBinaryVec y) {x : 𝒥 → ℝ} (hx : x ∈ Ω)
    (hR_meas : ∀ j : 𝒥, Measurable (R j)) (hU_meas : ∀ j : 𝒥, Measurable (U j))
    (hR_bdd : ∀ (j : 𝒥) (s : Ξ), R_underbar ≤ R j s ∧ R j s ≤ R_bar)
    (hξ' : ∀ k : Fin N', Measurable (ξ' k) ∧ μ.map (ξ' k) = ℙ) :
    ∫ ω, validationMean R U (fun k ↦ ξ' k ω) x ∂μ = dppObjective ℙ R U x ∧
      ∫ ω, validationMean R U (fun k ↦ ξ' k ω) x ∂μ ≤ dppOptVal Ω ℙ R U :=
  let heq := integral_validationMean_eq hN' hR_meas hU_meas hR_bdd hξ' x
  ⟨heq, heq.trans_le (le_dppOptVal ℙ R U hΩ_bin hx)⟩

/-- Estimated variance of the out-of-sample validation mean `validationMean`. -/
noncomputable def validationMeanVar {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ)
    (x : 𝒥 → ℝ) : ℝ :=
  ProbabilityTheory.unbiasedSampleVariance (fun k ↦ scenarioRevenue R U x (ξ' k)) / (N' : ℝ)
lemma validationMeanVar_def {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ) :
    validationMeanVar R U ξ' = fun x ↦
      ProbabilityTheory.unbiasedSampleVariance (fun k ↦ scenarioRevenue R U x (ξ' k)) /
        (N' : ℝ) := by rfl
@[simp, grind =] lemma validationMeanVar_apply {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ)
    (x : 𝒥 → ℝ) : validationMeanVar R U ξ' x =
      ProbabilityTheory.unbiasedSampleVariance (fun k ↦ scenarioRevenue R U x (ξ' k)) /
        (N' : ℝ) := by rfl

/-- Explicit sum representation of `validationMeanVar`. -/
theorem validationMeanVar_eq_sum {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ) (x : 𝒥 → ℝ) :
    validationMeanVar R U ξ' x = ((N' : ℝ) * ((N' : ℝ) - 1))⁻¹ *
      ∑ k : Fin N', (scenarioRevenue R U x (ξ' k) - validationMean R U ξ' x) ^ 2 := by
  have hmean : ProbabilityTheory.sampleMean (fun k : Fin N' ↦ scenarioRevenue R U x (ξ' k)) =
      validationMean R U ξ' x := by
    simp [ProbabilityTheory.sampleMean_apply, validationMean_apply,
      ProbabilityTheory.saaIndexedObjective_apply, div_eq_inv_mul]
  rw [validationMeanVar_apply, ProbabilityTheory.unbiasedSampleVariance_def, Fintype.card_fin,
    hmean, div_div, mul_comm ((N' : ℝ) - 1) (N' : ℝ), div_eq_inv_mul]

/-- Nonnegativity of `validationMeanVar`. -/
theorem validationMeanVar_nonneg {N' : ℕ} (R U : 𝒥 → Ξ → ℝ) (ξ' : Fin N' → Ξ) (x : 𝒥 → ℝ) :
    0 ≤ validationMeanVar R U ξ' x :=
  div_nonneg (ProbabilityTheory.unbiasedSampleVariance_nonneg _) (Nat.cast_nonneg N')

/-- Total estimated variance `sSqBar + sSqHat` combining replication and validation variances. -/
def totalEstVariance (sSqBar sSqHat : ℝ) : ℝ := sSqBar + sSqHat
lemma totalEstVariance_def (sSqBar : ℝ) :
    totalEstVariance sSqBar = fun sSqHat ↦ sSqBar + sSqHat := by rfl
@[simp, grind =] lemma totalEstVariance_apply (sSqBar sSqHat : ℝ) :
    totalEstVariance sSqBar sSqHat = sSqBar + sSqHat := by rfl

/-- Nonnegativity of `totalEstVariance` when both component variance estimates are nonnegative. -/
theorem totalEstVariance_nonneg {sSqBar sSqHat : ℝ} (h1 : 0 ≤ sSqBar) (h2 : 0 ≤ sSqHat) :
    0 ≤ totalEstVariance sSqBar sSqHat := add_nonneg h1 h2

/-- Total estimated standard deviation `√(totalEstVariance sSqBar sSqHat)`. -/
noncomputable def totalEstStdDev (sSqBar sSqHat : ℝ) : ℝ := √(totalEstVariance sSqBar sSqHat)
lemma totalEstStdDev_def (sSqBar : ℝ) :
    totalEstStdDev sSqBar = fun sSqHat ↦ √(totalEstVariance sSqBar sSqHat) := by rfl
@[simp, grind =] lemma totalEstStdDev_apply (sSqBar sSqHat : ℝ) :
    totalEstStdDev sSqBar sSqHat = √(totalEstVariance sSqBar sSqHat) := by rfl

/-- Nonnegativity of `totalEstStdDev`. -/
theorem totalEstStdDev_nonneg (sSqBar sSqHat : ℝ) : 0 ≤ totalEstStdDev sSqBar sSqHat :=
  Real.sqrt_nonneg _

/-- Relative optimality gap estimator `(vBar - vHat) / vHat * 100` in percent. -/
noncomputable def relOptGap (vBar vHat : ℝ) : ℝ := (vBar - vHat) / vHat * 100
lemma relOptGap_def (vBar : ℝ) : relOptGap vBar = fun vHat ↦ (vBar - vHat) / vHat * 100 := by rfl
@[simp, grind =] lemma relOptGap_apply (vBar vHat : ℝ) :
    relOptGap vBar vHat = (vBar - vHat) / vHat * 100 := by rfl

/-- Unilateral `α`-confidence upper bound on the relative optimality gap in percent. -/
noncomputable def relOptGapUpper (vBar vHat σ α : ℝ) : ℝ :=
  (vBar - vHat + ProbabilityTheory.stdNormalUpperQuantile (1 - α) * σ) / vHat * 100
lemma relOptGapUpper_def (vBar vHat σ : ℝ) :
    relOptGapUpper vBar vHat σ = fun α ↦
      (vBar - vHat + ProbabilityTheory.stdNormalUpperQuantile (1 - α) * σ) / vHat * 100 := by rfl
@[simp, grind =] lemma relOptGapUpper_apply (vBar vHat σ α : ℝ) :
    relOptGapUpper vBar vHat σ α =
      (vBar - vHat + ProbabilityTheory.stdNormalUpperQuantile (1 - α) * σ) / vHat * 100 := by rfl

/-- Additive decomposition of `relOptGapUpper` into `relOptGap` plus the quantile margin. -/
theorem relOptGapUpper_eq_add (vBar vHat σ α : ℝ) :
    relOptGapUpper vBar vHat σ α = relOptGap vBar vHat +
      ProbabilityTheory.stdNormalUpperQuantile (1 - α) * σ / vHat * 100 := by
  rw [relOptGapUpper_apply, relOptGap_apply, add_div, add_mul]

/-- Monotonicity `relOptGap ≤ relOptGapUpper` for `0 < vHat`, `0 ≤ σ`, and `α ∈ [1/2, 1)`. -/
theorem relOptGap_le_relOptGapUpper (vBar : ℝ) {vHat σ α : ℝ} (hvHat : 0 < vHat) (hσ : 0 ≤ σ)
    (hα_lo : 1 / 2 ≤ α) (hα_hi : α < 1) :
    relOptGap vBar vHat ≤ relOptGapUpper vBar vHat σ α := by
  rw [relOptGapUpper_eq_add]
  have hz_nn : 0 ≤ ProbabilityTheory.stdNormalUpperQuantile (1 - α) := by
    rw [ProbabilityTheory.stdNormalUpperQuantile_apply, sub_sub_cancel]
    rcases lt_or_eq_of_le hα_lo with hgt | rfl
    · rw [← ProbabilityTheory.stdNormalQuantile_one_half]
      exact (ProbabilityTheory.strictMonoOn_stdNormalQuantile
        ⟨by norm_num, by norm_num⟩ ⟨by linarith, hα_hi⟩ hgt).le
    · rw [ProbabilityTheory.stdNormalQuantile_one_half]
  linarith [mul_nonneg (div_nonneg (mul_nonneg hz_nn hσ) hvHat.le) (by norm_num : (0 : ℝ) ≤ 100)]

/-- Convexity of `t ↦ t⁻¹` on `Set.Ioi 0`. -/
theorem convexOn_inv_Ioi : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t : ℝ ↦ t⁻¹) := by
  simpa [zpow_neg_one] using
    (strictConvexOn_zpow (m := (-1 : ℤ)) (by decide) (by decide)).convexOn

/-- Nonnegative expected relative optimality gap via Jensen's inequality on `t ↦ t⁻¹` when `vBar`
and `vHat` are independent integrable random variables with `c ≤ vHat` a.s. (`c > 0`) and
`𝔼[vHat] ≤ 𝔼[vBar]`. -/
theorem integral_relOptGap_nonneg_of_indep [MeasurableSpace Ω_prob] {μ : Measure Ω_prob}
    [IsProbabilityMeasure μ] {vBar vHat : Ω_prob → ℝ} {c : ℝ}
    (h_indep : ProbabilityTheory.IndepFun vBar vHat μ)
    (hvBar_int : Integrable vBar μ) (hvHat_int : Integrable vHat μ)
    (hc : 0 < c) (hvHat_ge : ∀ᵐ ω ∂μ, c ≤ vHat ω)
    (hle : ∫ ω, vHat ω ∂μ ≤ ∫ ω, vBar ω ∂μ) :
    0 ≤ ∫ ω, relOptGap (vBar ω) (vHat ω) ∂μ := by
  have hvHat_inv_int : Integrable (fun ω ↦ (vHat ω)⁻¹) μ := Integrable.of_bound
    (measurable_inv.comp_aemeasurable hvHat_int.aemeasurable).aestronglyMeasurable c⁻¹
    (hvHat_ge.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hc hω))]
      exact inv_anti₀ hc hω)
  have hjensen : (∫ ω, vHat ω ∂μ)⁻¹ ≤ ∫ ω, (vHat ω)⁻¹ ∂μ :=
    (convexOn_inv_Ioi.subset (Set.Ici_subset_Ioi.mpr hc) (convex_Ici c)).map_integral_le
      (continuousOn_inv₀.mono fun _ ht ↦ (lt_of_lt_of_le hc ht).ne')
      isClosed_Ici hvHat_ge hvHat_int hvHat_inv_int
  have hint_pos : 0 < ∫ ω, vHat ω ∂μ :=
    lt_of_lt_of_le hc (Convex.integral_mem (convex_Ici c) isClosed_Ici hvHat_ge hvHat_int)
  have hindep_inv : ProbabilityTheory.IndepFun vBar (fun ω ↦ (vHat ω)⁻¹) μ :=
    h_indep.comp measurable_id measurable_inv
  have hone_le : 1 ≤ ∫ ω, vBar ω * (vHat ω)⁻¹ ∂μ := by
    rw [hindep_inv.integral_fun_mul_eq_mul_integral hvBar_int.aestronglyMeasurable
      hvHat_inv_int.aestronglyMeasurable]
    exact ((mul_inv_cancel₀ hint_pos.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right hle (inv_pos.mpr hint_pos).le)).trans
      (mul_le_mul_of_nonneg_left hjensen (hint_pos.trans_le hle).le)
  have hmul_int : Integrable (fun ω ↦ vBar ω * (vHat ω)⁻¹) μ :=
    hindep_inv.integrable_mul hvBar_int hvHat_inv_int
  have hae_eq : (fun ω ↦ relOptGap (vBar ω) (vHat ω)) =ᵐ[μ]
      fun ω ↦ (vBar ω * (vHat ω)⁻¹ - 1) * 100 := by
    filter_upwards [hvHat_ge] with ω hω
    rw [relOptGap_apply, sub_div, div_self (lt_of_lt_of_le hc hω).ne', div_eq_mul_inv]
  rw [integral_congr_ae hae_eq, integral_mul_const, integral_sub hmul_int (integrable_const 1),
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  exact mul_nonneg (sub_nonneg.mpr hone_le) (by norm_num)

end LowerBoundAndRelativeGap

/-! ### Non-vacuity check on a 2-option decision problem under fair-coin scenarios -/

section NonVacuityCheck

/-- Concrete probability check on the 2-option single-selection decision space
`Ω = {![1, 0], ![0, 1]}` under two independent fair-coin scenarios on `Bool × Bool`:
`dppOptVal = 2 < 5 / 2 = 𝔼[v_2] < 3 = 𝔼[v_1]` and `25 = relOptGap ≤ relOptGapUpper`. -/
theorem twoOptionFairCoin_gap_estimation_check :
    let Ω := polyhedralBinarySet (Fin.elim0 : Fin 0 → Fin 2 → ℝ) Fin.elim0
      (fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ)) (fun _ ↦ 1)
    let R : Fin 2 → Bool → ℝ := fun j b ↦ if (j = 0) = b then 3 else 1
    let U : Fin 2 → Bool → ℝ := fun _ _ ↦ 1
    let pHalf : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let ℙ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false pHalf
    let μ : Measure (Bool × Bool) := ℙ.prod ℙ
    let ξ : Fin 2 → Bool × Bool → Bool := ![Prod.fst, Prod.snd]
    dppOptVal Ω ℙ R U = 2 ∧
      (∫ ω, saaMaxVal Ω R U (fun i : Fin 2 ↦ ξ i ω) ∂μ) = 5 / 2 ∧
      (∫ ω, saaMaxVal Ω R U (fun j : Fin 1 ↦ ξ j.castSucc ω) ∂μ) = 3 ∧
      dppOptVal Ω ℙ R U < ∫ ω, saaMaxVal Ω R U (fun i : Fin 2 ↦ ξ i ω) ∂μ ∧
      (∫ ω, saaMaxVal Ω R U (fun i : Fin 2 ↦ ξ i ω) ∂μ) ≤
        ∫ ω, saaMaxVal Ω R U (fun j : Fin 1 ↦ ξ j.castSucc ω) ∂μ ∧
      relOptGap (5 / 2) 2 = 25 ∧
      relOptGap (5 / 2) 2 ≤ relOptGapUpper (5 / 2) 2 (1 / 2) (19 / 20) := by
  intro Ω R U pHalf ℙ μ ξ
  let x0 : Fin 2 → ℝ := ![1, 0]; let x1 : Fin 2 → ℝ := ![0, 1]
  have hΩ_eq : Ω = {x0, x1} := by
    ext x; simp only [Ω, mem_polyhedralBinarySet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hx_bin, _, hx_eq⟩ ↦ ?_, ?_⟩
    · have hsum := hx_eq 0; simp only [one_mul, Fin.sum_univ_two] at hsum
      rcases Optimization.isBinary_iff (x 0) |>.mp (hx_bin 0) with h0 | h0 <;>
        rcases Optimization.isBinary_iff (x 1) |>.mp (hx_bin 1) with h1 | h1
      · linarith
      · right; ext j; fin_cases j <;> simp [x1, h0, h1]
      · left; ext j; fin_cases j <;> simp [x0, h0, h1]
      · linarith
    · rintro (rfl | rfl) <;>
      exact ⟨fun j ↦ by fin_cases j <;> simp [x0, x1, Optimization.isBinary_iff],
        fun i ↦ i.elim0, fun _ ↦ by simp [x0, x1, Fin.sum_univ_two]⟩
  have hrev0 : ∀ b : Bool, scenarioRevenue R U x0 b = if b then 3 else 1 := fun b ↦ by
    have hu : IsUniqueUtilityMaximizer (fun k ↦ U k b) (offerSet x0) 0 :=
      isUniqueUtilityMaximizer_iff.mpr
        ⟨by simp [x0], fun k _ _ ↦ by fin_cases k <;> simp_all [x0]⟩
    rw [scenarioRevenue_eq_of_unique hu]; cases b <;> simp [R]
  have hrev1 : ∀ b : Bool, scenarioRevenue R U x1 b = if b then 1 else 3 := fun b ↦ by
    have hu : IsUniqueUtilityMaximizer (fun k ↦ U k b) (offerSet x1) 1 :=
      isUniqueUtilityMaximizer_iff.mpr
        ⟨by simp [x1], fun k _ _ ↦ by fin_cases k <;> simp_all [x1]⟩
    rw [scenarioRevenue_eq_of_unique hu]; cases b <;> simp [R]
  have hdppOpt : dppOptVal Ω ℙ R U = 2 := by
    have hd0 : dppObjective ℙ R U x0 = 2 := by
      rw [dppObjective_apply, ProbabilityTheory.integral_bernoulliMeasure]
      rw [hrev0 true, hrev0 false]; simp [pHalf]; norm_num
    have hd1 : dppObjective ℙ R U x1 = 2 := by
      rw [dppObjective_apply, ProbabilityTheory.integral_bernoulliMeasure]
      rw [hrev1 true, hrev1 false]; simp [pHalf]; norm_num
    rw [dppOptVal_def, hΩ_eq, Set.image_pair, csSup_pair, hd0, hd1, max_self]
  have hv2_val : ∀ ω : Bool × Bool,
      saaMaxVal Ω R U (fun i : Fin 2 ↦ ξ i ω) = if ω.1 = ω.2 then 3 else 2 := by
    rintro ⟨b1, b2⟩
    rw [saaMaxVal_apply, hΩ_eq, Set.image_pair, csSup_pair, saaEmpObj_eq_sum, saaEmpObj_eq_sum,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one, hrev0, hrev1]
    cases b1 <;> cases b2 <;> norm_num
  have hv1_val : ∀ ω : Bool × Bool, saaMaxVal Ω R U (fun j : Fin 1 ↦ ξ j.castSucc ω) = 3 := by
    rintro ⟨b1, _⟩
    rw [saaMaxVal_apply, hΩ_eq, Set.image_pair, csSup_pair, saaEmpObj_eq_sum, saaEmpObj_eq_sum,
      Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [ξ, Fin.castSucc_zero, Matrix.cons_val_zero, hrev0, hrev1]; cases b1 <;> norm_num
  have hint2 : ∫ ω, saaMaxVal Ω R U (fun i : Fin 2 ↦ ξ i ω) ∂μ = 5 / 2 := by
    simp only [hv2_val]; rw [integral_prod _ Integrable.of_finite]
    dsimp only [ℙ]; simp only [ProbabilityTheory.integral_bernoulliMeasure, pHalf]; norm_num
  have hint1 : ∫ ω, saaMaxVal Ω R U (fun j : Fin 1 ↦ ξ j.castSucc ω) ∂μ = 3 := by
    simp only [hv1_val, integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine ⟨hdppOpt, hint2, hint1, by linarith, by linarith, by rw [relOptGap_apply]; norm_num,
    relOptGap_le_relOptGapUpper (5 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end NonVacuityCheck

end Papers.arxiv_2409_12436
