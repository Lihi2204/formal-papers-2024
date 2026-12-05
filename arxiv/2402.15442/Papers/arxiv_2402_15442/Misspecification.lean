module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cholaquidis, Emilien Joly,
   Leonardo Moreno, "GROS: A General Robust Aggregation Strategy", arXiv:2402.15442,
   https://arxiv.org/abs/2402.15442. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15442.Concentration

import Mathlib.Probability.Moments.SubGaussian

/-!
# General Robust Aggregation Strategy (GROS): Model Misspecification and Sample-Restricted Algorithm

This module formalizes Section 2.1 and Section 3 of
*GROS: A General Robust Aggregation Strategy* in Lean with standard axioms, building on
`Papers.arxiv-2402.15442.Core` and `Papers.arxiv-2402.15442.Concentration`:

- **Section 2.1 — Misspecified target space $\tilde{\mathcal{M}}$**: restricted GROS depth
  `grosRestrictedDepth`, restricted minimizers `IsGrosRestrictedMinimizer`, measurable restricted
  selection over finite/compact subsets, the misspecification stability lemma (`lem:missesp`, both
  in exact closed-set `≤ 2 * t + ε` form and with strict counterexamples for `< 2 * t + ε`), and
  its i.i.d. probabilistic sub-Gaussian deviation corollary.
- **Section 3 — Sample-restricted practical GROS (`\eqref{eq:def_jstar}`)**: discrete candidate
  index `grosSampleIndex` and value `grosSampleEstimator` minimizing `grosDepth μ_grp (μ_grp j)`
  over `j : Fin K`, attainment and permutation equivariance for every nonempty `Fin K` without
  compactness or properness of `M`, the `3 * t` deterministic majority lemma
  (`lem:binomial_practical`), and the `6 * √(𝔼 d²(μ₁, μ))` sub-Gaussian concentration theorem
  (`eq:practical_concentration`).

## Main declarations

- `Papers.arxiv_2402_15442.IsGrosRestrictedMinimizer`,
  `Papers.arxiv_2402_15442.exists_isGrosRestrictedMinimizer_of_isCompact`,
  `Papers.arxiv_2402_15442.dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer`,
  `Papers.arxiv_2402_15442.not_dist_lt_two_mul_add_infDist_counterexample`,
  `Papers.arxiv_2402_15442.gros_concentration_misspecified_unbalanced`,
  `Papers.arxiv_2402_15442.gros_concentration_misspecified`: restricted GROS minimization over a
  misspecified set `M_tilde : Set M`, sharp `≤ 2 * t + ε` stability bound, counterexample showing
  strict `< 2 * t + ε` fails on `ℝ` (Erratum 3), and probabilistic concentration corollaries.
- `Papers.arxiv_2402_15442.IsGrosSampleMinimizer`,
  `Papers.arxiv_2402_15442.grosSampleIndex`,
  `Papers.arxiv_2402_15442.grosSampleMinIndex`,
  `Papers.arxiv_2402_15442.grosSampleEstimator`,
  `Papers.arxiv_2402_15442.exists_isGrosSampleMinimizer`,
  `Papers.arxiv_2402_15442.exists_measurable_isGrosSampleEstimator`,
  `Papers.arxiv_2402_15442.dist_le_three_mul_of_isGrosSampleMinimizer`,
  `Papers.arxiv_2402_15442.exists_isGrosSampleMinimizer_dist_eq_three_mul`,
  `Papers.arxiv_2402_15442.gros_practical_concentration_unbalanced`,
  `Papers.arxiv_2402_15442.gros_practical_concentration_theoretical`: practical sample-restricted
  GROS estimator (`j*`), unconditional attainment, measurable lowest-index selector, `3 * t`
  robustness lemma with sharpness witness, and `6 * √(...)` sub-Gaussian concentration bounds.

## Source correspondence

From `manuscript.tex` (Section 2.1, lines 211–233, and Section 3,
lines 238–266):

- Restricted minimization over `M_tilde` (lines 213–216): `IsGrosRestrictedMinimizer`,
  `exists_isGrosRestrictedMinimizer_of_isCompact`.
- Misspecification lemma (`\label{lem:missesp}`, lines 218–226):
  `dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer`, `dist_eq_infDist_of_t_zero`,
  `not_dist_lt_two_mul_add_infDist_counterexample`.
- Misspecification concentration corollary (lines 228–233):
  `gros_concentration_misspecified_unbalanced`, `gros_concentration_misspecified`.
- Sample-restricted index optimization (`\eqref{eq:def_jstar}`, lines 240–244):
  `IsGrosSampleMinimizer`, `grosSampleIndex`, `grosSampleMinIndex`, `grosSampleEstimator`,
  `exists_isGrosSampleMinimizer`, `exists_measurable_isGrosSampleEstimator`.
- Practical majority lemma (`\label{lem:binomial_practical}`, lines 248–255):
  `dist_le_three_mul_of_isGrosSampleMinimizer`,
  `half_succ_le_card_gt_of_lt_dist_isGrosSampleMinimizer`,
  `exists_isGrosSampleMinimizer_dist_eq_three_mul`.
- Practical concentration theorem (`\eqref{eq:practical_concentration}`, lines 260–265):
  `measureReal_gt_three_mul_le_exp_ceil_of_isGrosSampleMinimizer`,
  `gros_practical_concentration_unbalanced`, `gros_practical_concentration_theoretical`.

## Formalization Notes

3. **Strict inequality in the misspecification lemma (Section 2.1)**:
   The proof derives `d(\tilde{\mu}, \eta) ≤ 2t + \epsilon + \delta` for every `\delta > 0` and
   concludes strict inequality `d(\tilde{\mu}, \eta) < 2t + \epsilon`. For `K = 3`,
   `\mu_1 = \mu_2 = 0`, `\mu_3 = 2`, `\eta = 0`, `t = 0`, and
   `\tilde{\mathcal{M}} = [1, 2]`, we have `\epsilon = d(\eta, \tilde{\mathcal{M}}) = 1 > 0` and
   unique restricted minimizer `\tilde{\mu} = 1`, giving `d(\tilde{\mu}, \eta) = 1 = 2t + \epsilon`
   (refuting strict `<` in `not_dist_lt_two_mul_add_infDist_counterexample`). The sharp inequality
   is `d(\tilde{\mu}, \eta) ≤ 2t + \epsilon`
   (`dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer`).
4. **Notation in the misspecification corollary and proof of Lemma 4 (Section 2.1, Corollary after
   Lemma 3, and Section 3, proof of `\label{lem:binomial_practical}`)**: In the misspecification
   corollary, the target parameter is denoted `\mu` in the setup (`\mu_1, \dots, \mu_K` estimators
   of `\mu`) and `\eta` in the distance `\epsilon = d(\eta, \tilde{\mathcal{M}})` and bound
   `d(\tilde{\mu}, \eta)`. In the proof of Lemma 4, line 254 writes "|I_0| at least K / 2" where
   the definition of `j^*` gives `|I_0| > K / 2` (needed for `|I| + |I_0| > K` when `K` is even);
   our formalization uses the exact `K / 2 < I_0.card` condition from `\eqref{eq:def_jstar}`.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_15442

/-! ### 1. Misspecified Target Set `M_tilde` (Section 2.1) -/

section Misspecification

/-- Restricted GROS minimizer predicate over a subset `M_tilde : Set M` (`\tilde{\mathcal{M}}`):
`μ_tilde ∈ M_tilde` and `grosDepth μ_grp μ_tilde ≤ grosDepth μ_grp ν` for all `ν ∈ M_tilde`. -/
def IsGrosRestrictedMinimizer {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (M_tilde : Set M) (μ_tilde : M) : Prop :=
  μ_tilde ∈ M_tilde ∧ ∀ ν ∈ M_tilde, grosDepth μ_grp μ_tilde ≤ grosDepth μ_grp ν

lemma isGrosRestrictedMinimizer_def {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (M_tilde : Set M) (μ_tilde : M) :
    IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde =
      (μ_tilde ∈ M_tilde ∧ ∀ ν ∈ M_tilde, grosDepth μ_grp μ_tilde ≤ grosDepth μ_grp ν) := rfl

@[simp, grind =]
lemma isGrosRestrictedMinimizer_iff {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (M_tilde : Set M) (μ_tilde : M) :
    IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde ↔
      μ_tilde ∈ M_tilde ∧ ∀ ν ∈ M_tilde, grosDepth μ_grp μ_tilde ≤ grosDepth μ_grp ν := Iff.rfl

/-- Restricted minimizers over `Set.univ` coincide with unrestricted GROS minimizers. -/
lemma isGrosRestrictedMinimizer_univ_iff {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (μ_star : M) :
    IsGrosRestrictedMinimizer μ_grp Set.univ μ_star ↔ IsGrosMinimizer μ_grp μ_star := by
  rw [isGrosRestrictedMinimizer_iff, isGrosMinimizer_iff]
  exact ⟨fun h ν ↦ h.2 ν (Set.mem_univ ν), fun h ↦ ⟨Set.mem_univ μ_star, fun ν _ ↦ h ν⟩⟩

/-- **Attainment on nonempty compact misspecified subsets** (in particular, finite subsets or
compact submodels inside any pseudometric space `M`). -/
theorem exists_isGrosRestrictedMinimizer_of_isCompact {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] (μ_grp : Fin K → M) {M_tilde : Set M}
    (hne : M_tilde.Nonempty) (hcpt : IsCompact M_tilde) :
    ∃ μ_tilde : M, IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde := by
  obtain ⟨μ_tilde, hmem, hmin⟩ := hcpt.exists_isMinOn hne (continuous_grosDepth μ_grp).continuousOn
  exact ⟨μ_tilde, hmem, fun ν hν ↦ hmin hν⟩

/-- **Sharp deterministic misspecification lemma (`lem:missesp`, repaired `≤` bound)**: if
`M_tilde` is nonempty and more than `K / 2` group estimators lie within `t` of `η : M`, then every
restricted GROS minimizer `μ_tilde ∈ M_tilde` satisfies
`dist μ_tilde η ≤ 2 * t + Metric.infDist η M_tilde`. -/
theorem dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} {M_tilde : Set M} {μ_tilde η : M} {t : ℝ}
    (hne : M_tilde.Nonempty)
    (hmin : IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde)
    {I : Finset (Fin K)} (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, dist (μ_grp j) η ≤ t) :
    dist μ_tilde η ≤ 2 * t + Metric.infDist η M_tilde := by
  have hle_delta : ∀ δ > 0, dist μ_tilde η ≤ 2 * t + Metric.infDist η M_tilde + δ := by
    intro δ hδ
    have hlt : Metric.infDist η M_tilde < Metric.infDist η M_tilde + δ := lt_add_of_pos_right _ hδ
    obtain ⟨η_δ, hη_mem, hη_dist⟩ := (Metric.infDist_lt_iff hne).mp hlt
    have hdepth_ηδ : grosDepth μ_grp η_δ ≤ t + Metric.infDist η M_tilde + δ := by
      rw [grosDepth_le_iff]
      refine ⟨I, hI, fun j hj ↦ ?_⟩
      calc
        dist (μ_grp j) η_δ ≤ dist (μ_grp j) η + dist η η_δ := dist_triangle _ _ _
        _ ≤ t + (Metric.infDist η M_tilde + δ) := add_le_add (ht j hj) hη_dist.le
        _ = t + Metric.infDist η M_tilde + δ := by ring
    have hdepth_tilde : grosDepth μ_grp μ_tilde ≤ t + Metric.infDist η M_tilde + δ :=
      (hmin.2 η_δ hη_mem).trans hdepth_ηδ
    obtain ⟨I₀, hI₀, hle₀⟩ := (grosDepth_le_iff μ_grp μ_tilde _).mp hdepth_tilde
    have hunion : (I ∪ I₀).card ≤ K := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ I₀)
    have hinter_pos : 0 < (I ∩ I₀).card := by
      have hcard := Finset.card_union_add_card_inter I I₀; omega
    obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hinter_pos
    rcases Finset.mem_inter.mp hj₀ with ⟨hj₀I, hj₀I₀⟩
    calc
      dist μ_tilde η ≤ dist μ_tilde (μ_grp j₀) + dist (μ_grp j₀) η := dist_triangle _ _ _
      _ = dist (μ_grp j₀) μ_tilde + dist (μ_grp j₀) η := by rw [dist_comm μ_tilde (μ_grp j₀)]
      _ ≤ (t + Metric.infDist η M_tilde + δ) + t := add_le_add (hle₀ j₀ hj₀I₀) (ht j₀ hj₀I)
      _ = 2 * t + Metric.infDist η M_tilde + δ := by ring
  refine le_of_forall_pos_le_add fun δ hδ ↦ hle_delta δ hδ

/-- Exact identity `dist μ_tilde η = Metric.infDist η M_tilde` when `> K / 2` group estimators
equal `η`. -/
lemma dist_eq_infDist_of_t_zero {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} {M_tilde : Set M} {μ_tilde η : M}
    (hne : M_tilde.Nonempty) (hmin : IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde)
    {I : Finset (Fin K)} (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, μ_grp j = η) :
    dist μ_tilde η = Metric.infDist η M_tilde := by
  have hle : dist μ_tilde η ≤ Metric.infDist η M_tilde := by
    have h := dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer (t := 0) hne hmin hI
      (fun j hj ↦ by rw [ht j hj, dist_self])
    linarith
  have hge : Metric.infDist η M_tilde ≤ dist μ_tilde η := by
    rw [dist_comm]
    exact Metric.infDist_le_dist_of_mem hmin.1
  exact le_antisymm hle hge

/-- **Counterexample to strict `< 2 * t + ε` in Lemma 3 (`\label{lem:missesp}`, Erratum 3)**:
in `ℝ` with `K = 3`, `μ_grp = ![0, 0, 2]`, `M_tilde = Set.Icc (1 : ℝ) 2`, `η = 0`, and `t = 0`,
all standing hypotheses hold (`ε = infDist 0 M_tilde = 1 > 0`, `I = {0, 1}` has `|I| > K / 2`),
and `μ_tilde = 1` is the unique restricted GROS minimizer, yet `dist μ_tilde η = 1 = 2 * t + ε`
so `dist μ_tilde η < 2 * t + ε` is false. -/
theorem not_dist_lt_two_mul_add_infDist_counterexample :
    let M_tilde : Set ℝ := Set.Icc 1 2
    let μ_grp : Fin 3 → ℝ := ![0, 0, 2]
    let η : ℝ := 0
    let μ_tilde : ℝ := 1
    let t : ℝ := 0
    let ε : ℝ := Metric.infDist η M_tilde
    M_tilde.Nonempty ∧
      0 < ε ∧
      IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde ∧
      (∀ ν, IsGrosRestrictedMinimizer μ_grp M_tilde ν → ν = μ_tilde) ∧
      ∃ I : Finset (Fin 3), 3 / 2 < I.card ∧ (∀ j ∈ I, dist (μ_grp j) η ≤ t) ∧
        ¬ dist μ_tilde η < 2 * t + ε := by
  let M_tilde : Set ℝ := Set.Icc (1 : ℝ) 2
  let μ_grp : Fin 3 → ℝ := ![0, 0, 2]
  let η : ℝ := 0
  let μ_tilde : ℝ := 1
  have hne : M_tilde.Nonempty := ⟨1, by norm_num, by norm_num⟩
  have hε_eq : Metric.infDist η M_tilde = 1 := by
    refine le_antisymm ?_ ?_
    · rw [← show dist η 1 = 1 by simp [η, Real.dist_eq]]
      exact Metric.infDist_le_dist_of_mem ⟨by norm_num, by norm_num⟩
    · refine (Metric.le_infDist hne).mpr fun x hx ↦ ?_
      rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (by linarith [hx.1])]
      exact hx.1
  have hdepth_formula : ∀ ν ∈ M_tilde, grosDepth μ_grp ν = ν := fun ν hν ↦ by
    have hν1 : 1 ≤ ν := hν.1
    have hν2 : ν ≤ 2 := hν.2
    refine le_antisymm ?_ ?_
    · rw [grosDepth_le_iff]
      refine ⟨{0, 1}, by decide, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · simp [μ_grp, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ ν)]
      · rw [Finset.mem_singleton.mp hj1]
        simp [μ_grp, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ ν)]
    · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp ν
      have hcard : 2 ≤ I.card := by omega
      have hex01 : (0 : Fin 3) ∈ I ∨ (1 : Fin 3) ∈ I := by
        by_contra hnot; push Not at hnot
        have hsub : I ⊆ {2} := fun j hj ↦ by
          fin_cases j
          · exact (hnot.1 hj).elim
          · exact (hnot.2 hj).elim
          · simp
        have hc := Finset.card_le_card hsub; simp at hc; omega
      rcases hex01 with h0 | h1
      · simpa [μ_grp, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ ν)] using hle 0 h0
      · simpa [μ_grp, Real.dist_eq, abs_of_nonneg (by linarith : 0 ≤ ν)] using hle 1 h1
  have hmin : IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun ν hν ↦ ?_⟩
    rw [hdepth_formula μ_tilde ⟨by norm_num, by norm_num⟩, hdepth_formula ν hν]
    exact hν.1
  have huniq : ∀ ν, IsGrosRestrictedMinimizer μ_grp M_tilde ν → ν = μ_tilde := by
    intro ν hν
    have hle := hν.2 μ_tilde ⟨by norm_num, by norm_num⟩
    rw [hdepth_formula ν hν.1, hdepth_formula μ_tilde ⟨by norm_num, by norm_num⟩] at hle
    exact le_antisymm hle hν.1.1
  refine ⟨hne, by rw [hε_eq]; norm_num, hmin, huniq, {0, 1}, by decide, fun j hj ↦ ?_, ?_⟩
  · rcases Finset.mem_insert.mp hj with rfl | hj1
    · simp
    · rw [Finset.mem_singleton.mp hj1]; simp
  · rw [hε_eq]; simp

/-- Contrapositive exceedance counting form of
`dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer`. -/
theorem half_succ_le_card_gt_of_lt_dist_isGrosRestrictedMinimizer {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} {M_tilde : Set M} {μ_tilde η : M} {t : ℝ}
    (hne : M_tilde.Nonempty)
    (hmin : IsGrosRestrictedMinimizer μ_grp M_tilde μ_tilde)
    (hgt : 2 * t + Metric.infDist η M_tilde < dist μ_tilde η) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) η).card := by
  have hgood_le : (Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) η ≤ t).card ≤ K / 2 := by
    by_contra hmaj; push Not at hmaj
    have hle := dist_le_two_mul_add_infDist_of_isGrosRestrictedMinimizer hne hmin hmaj
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    linarith
  have hcompl :
      (Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) η ≤ t).card +
        (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) η).card = K := by
    have hnot : (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) η) =
        Finset.univ.filter fun j : Fin K ↦ ¬ dist (μ_grp j) η ≤ t := by ext j; simp [not_le]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun j : Fin K ↦ dist (μ_grp j) η ≤ t)
  omega

/-- **Unbalanced misspecification concentration inequality**: handles possibly random misspecified
sets `M_tilde : Ω → Set M` with deterministic approximation radius `ε ≥ infDist η (M_tilde ω)`. -/
theorem gros_concentration_misspecified_unbalanced {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {M_tilde : Ω → Set M}
    {η : M} {μ_tilde : Ω → M} {ε δ : ℝ}
    (hne : ∀ ω, (M_tilde ω).Nonempty)
    (hmin : ∀ ω, IsGrosRestrictedMinimizer (fun j ↦ μ_grp j ω) (M_tilde ω) (μ_tilde ω))
    (hε : ∀ ω, Metric.infDist η (M_tilde ω) ≤ ε)
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) η ^ 2) P)
    (hδ : 0 < δ) (hK : 8 * Real.log (δ⁻¹) ≤ (K : ℝ)) :
    P.real {ω |
      4 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ ∫ ω', dist (μ_grp j ω') η ^ 2 ∂P) + ε < dist (μ_tilde ω) η} ≤ δ := by
  let v : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') η ^ 2 ∂P
  let t : ℝ := 2 * Real.sqrt v
  have hdist_meas : Measurable (fun x : M ↦ dist x η) :=
    (continuous_id.dist continuous_const).measurable
  let g : M → ℝ := fun x ↦ if t < dist x η then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hdist_meas measurableSet_Ioi) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (μ_grp j ω)
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas j)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int : ∀ j, ∫ ω, Z j ω ∂P ≤ 1 / 4 := fun j ↦ by
    have hint_eq : ∫ ω, Z j ω ∂P = P.real {ω | t < dist (μ_grp j ω) η} := by
      have hset_eq : Z j = {ω | t < dist (μ_grp j ω) η}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hnull : NullMeasurableSet {ω | t < dist (μ_grp j ω) η} P :=
        (hMeas j).nullMeasurable (hdist_meas measurableSet_Ioi)
      rw [hset_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    rw [hint_eq]
    have hv_j : ∫ ω, dist (μ_grp j ω) η ^ 2 ∂P ≤ v :=
      Finset.le_sup' (fun i ↦ ∫ ω', dist (μ_grp i ω') η ^ 2 ∂P) (Finset.mem_univ j)
    have hint_nonneg : 0 ≤ ∫ ω, dist (μ_grp j ω) η ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hv_nonneg : 0 ≤ v := hint_nonneg.trans hv_j
    rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
    · have hint_zero : ∫ ω, dist (μ_grp j ω) η ^ 2 ∂P = 0 :=
        le_antisymm (hv0 ▸ hv_j) hint_nonneg
      have hae_zero : (fun ω ↦ dist (μ_grp j ω) η ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) (hInt j)).mp hint_zero
      have hnull : P {ω | t < dist (μ_grp j ω) η} = 0 := by
        refine measure_mono_null_ae ?_ (ae_iff.mp hae_zero)
        filter_upwards [hae_zero] with ω hω hlt
        simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
        have ht_eq : t = 0 := by simp [t, ← hv0]
        simp [ht_eq, hω] at hlt
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; norm_num
    · have hsub : {ω | t < dist (μ_grp j ω) η} ⊆ {ω | 4 * v ≤ dist (μ_grp j ω) η ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
        have hsq : t ^ 2 < dist (μ_grp j ω) η ^ 2 := by nlinarith
        have h4v : t ^ 2 = 4 * v := by
          dsimp only [t]
          calc (2 * Real.sqrt v) ^ 2 = 4 * Real.sqrt v ^ 2 := by ring
          _ = 4 * v := by rw [Real.sq_sqrt hv_pos.le]
        linarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun _ ↦ sq_nonneg _) (hInt j) (4 * v)
      have hle : (4 * v) * P.real {ω | t < dist (μ_grp j ω) η} ≤ v := by
        calc
          (4 * v) * P.real {ω | t < dist (μ_grp j ω) η} ≤
              (4 * v) * P.real {ω | 4 * v ≤ dist (μ_grp j ω) η ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (by positivity)
          _ ≤ ∫ ω, dist (μ_grp j ω) η ^ 2 ∂P := hmarkov
          _ ≤ v := hv_j
      nlinarith
  let W : Fin K → Ω → ℝ := fun j ω ↦ Z j ω - P[Z j]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[Z j]) (Z j ω)) P
    exact hZ_indep.comp (fun j (x : ℝ) ↦ x - P[Z j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ_meas j) (hZ_Icc j)
  let gap : ℝ := (K : ℝ) / 4
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hgap_nonneg : 0 ≤ gap := by dsimp only [gap]; positivity
  have hsub : {ω | 4 * Real.sqrt v + ε < dist (μ_tilde ω) η} ⊆
      {ω | gap ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hgt : 2 * t + Metric.infDist η (M_tilde ω) < dist (μ_tilde ω) η := by
      have h2t : 2 * t = 4 * Real.sqrt v := by dsimp only [t]; ring
      linarith [hε ω]
    have hcard_nat := half_succ_le_card_gt_of_lt_dist_isGrosRestrictedMinimizer (hne ω) (hmin ω) hgt
    have hcard : (K : ℝ) / 2 ≤
        ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) η).card : ℝ) := by
      have hnat : (K : ℝ) ≤ 2 * (((K + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : K ≤ 2 * ((K + 1) / 2))
      have hc : (((K + 1) / 2 : ℕ) : ℝ) ≤
          ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) η).card : ℝ) := by
        exact_mod_cast hcard_nat
      linarith
    have hsumZ : ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) η).card : ℝ) =
        ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z, g]; split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[Z j] ≤ (K : ℝ) * (1 / 4) :=
      (Finset.sum_le_sum fun j _ ↦ hZ_int j).trans (by simp)
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, Z j ω - ∑ j : Fin K, P[Z j] := by
      simp only [W, Finset.sum_sub_distrib]
    dsimp only [gap]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG hgap_nonneg
  have hexp_eq : -gap ^ 2 /
      (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) = -(K : ℝ) / 8 := by
    have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]; norm_num
    rw [NNReal.coe_sum]; simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    dsimp only [gap]; field_simp [hK_pos.ne']; ring
  rw [hexp_eq] at hhoeff
  have hle_log : -(K : ℝ) / 8 ≤ Real.log δ := by rw [Real.log_inv] at hK; linarith
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    (hhoeff.trans ((Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log hδ)))

/-- **Misspecification concentration corollary (Section 2.1, balanced i.i.d. group estimators)**:
matches the corollary following Lemma 3, allowing `M_tilde` to be random
with `∀ ω, Metric.infDist η (M_tilde ω) ≤ ε`. -/
theorem gros_concentration_misspecified {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒳 M : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ}
    {X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → 𝒳}
    {est : (Fin ℓ → 𝒳) → M} {M_tilde : Ω → Set M} {η : M} {μ_tilde : Ω → M} {ε : ℝ}
    (hne : ∀ ω, (M_tilde ω).Nonempty)
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosRestrictedMinimizer (fun j ↦ est (sampleBlock (fun i ↦ X i ω) j)) (M_tilde ω)
        (μ_tilde ω))
    (hε : ∀ ω, Metric.infDist η (M_tilde ω) ≤ ε)
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hest : Measurable est)
    (hInt₀ : Integrable (fun ω ↦
      dist (est (sampleBlock (fun i ↦ X i ω)
        ⟨0, Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))⟩)) η ^ 2) P) :
    let hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    P.real {ω |
      4 * Real.sqrt (∫ ω',
        dist (est (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩)) η ^ 2 ∂P) + ε <
        dist (μ_tilde ω) η} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  let j₀ : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨0, hK_pos⟩
  let μ_grp : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) → Ω → M :=
    fun j ω ↦ est (sampleBlock (fun i ↦ X i ω) j)
  have hIndep_grp : iIndepFun μ_grp P := iIndepFun_blockEstimator hIndep hMeas hest
  have hIdent_grp : ∀ j, IdentDistrib (μ_grp j) (μ_grp j₀) P P :=
    fun j ↦ identDistrib_blockEstimator hIndep hIdent hMeas hest j j₀
  have hMeas_grp : ∀ j, AEMeasurable (μ_grp j) P :=
    fun j ↦ (hIdent_grp j).aemeasurable_fst
  have hphi_meas : Measurable (fun x : M ↦ dist x η ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  have hIdent_sq : ∀ j,
      IdentDistrib (fun ω ↦ dist (μ_grp j ω) η ^ 2) (fun ω ↦ dist (μ_grp j₀ ω) η ^ 2) P P :=
    fun j ↦ (hIdent_grp j).comp hphi_meas
  have hInt_grp : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) η ^ 2) P :=
    fun j ↦ (hIdent_sq j).symm.integrable_snd hInt₀
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') η ^ 2 ∂P) =
        ∫ ω', dist (μ_grp j₀ ω') η ^ 2 ∂P := by
    refine le_antisymm ?_
      (Finset.le_sup' (fun j ↦ ∫ ω', dist (μ_grp j ω') η ^ 2 ∂P) (Finset.mem_univ j₀))
    rw [Finset.sup'_le_iff]
    exact fun j _ ↦ (hIdent_sq j).integral_eq.le
  have hbound := gros_concentration_misspecified_unbalanced hne hmin hε hIndep_grp hMeas_grp
    hInt_grp hδ.1 (Nat.le_ceil _)
  rwa [hsup_eq] at hbound

end Misspecification

/-! ### 2. Computational Aspects: Sample-Restricted GROS Estimator (Section 3) -/

section SampleRestricted

/-- Sample-restricted GROS minimizer predicate (`\eqref{eq:def_jstar}`): `j_star : Fin K` minimizes
`j ↦ grosDepth μ_grp (μ_grp j)` over `Fin K`. -/
def IsGrosSampleMinimizer {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (j_star : Fin K) : Prop :=
  ∀ j : Fin K, grosDepth μ_grp (μ_grp j_star) ≤ grosDepth μ_grp (μ_grp j)

lemma isGrosSampleMinimizer_def {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (j_star : Fin K) :
    IsGrosSampleMinimizer μ_grp j_star =
      (∀ j : Fin K, grosDepth μ_grp (μ_grp j_star) ≤ grosDepth μ_grp (μ_grp j)) := rfl

@[simp, grind =]
lemma isGrosSampleMinimizer_iff {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (j_star : Fin K) :
    IsGrosSampleMinimizer μ_grp j_star ↔
      ∀ j : Fin K, grosDepth μ_grp (μ_grp j_star) ≤ grosDepth μ_grp (μ_grp j) := Iff.rfl

/-- Agreement between `IsGrosSampleMinimizer` and `IsGrosRestrictedMinimizer` on `Set.range μ_grp`.
-/
theorem isGrosSampleMinimizer_iff_isGrosRestrictedMinimizer_range {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (j_star : Fin K) :
    IsGrosSampleMinimizer μ_grp j_star ↔
      IsGrosRestrictedMinimizer μ_grp (Set.range μ_grp) (μ_grp j_star) := by
  constructor
  · intro h
    refine ⟨⟨j_star, rfl⟩, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact h j
  · intro h j
    exact h.2 (μ_grp j) ⟨j, rfl⟩

/-- Unconditional existence of a sample-restricted GROS minimizer `j* : Fin K` on *any*
pseudometric space (no compactness or properness needed). -/
theorem exists_isGrosSampleMinimizer {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : ∃ j_star : Fin K, IsGrosSampleMinimizer μ_grp j_star := by
  obtain ⟨j_star, -, hmin⟩ :=
    Finset.univ.exists_min_image (fun j : Fin K ↦ grosDepth μ_grp (μ_grp j)) Finset.univ_nonempty
  exact ⟨j_star, fun j ↦ hmin j (Finset.mem_univ j)⟩

/-- Canonical choice of sample-restricted minimizer index `j* : Fin K` (`\eqref{eq:def_jstar}`). -/
noncomputable def grosSampleIndex {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : Fin K :=
  (exists_isGrosSampleMinimizer μ_grp).choose

theorem isGrosSampleMinimizer_grosSampleIndex {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : IsGrosSampleMinimizer μ_grp (grosSampleIndex μ_grp) :=
  (exists_isGrosSampleMinimizer μ_grp).choose_spec

/-- Canonical sample-restricted GROS estimator `μ_{j*} = μ_grp (grosSampleIndex μ_grp)`. -/
noncomputable def grosSampleEstimator {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : M :=
  μ_grp (grosSampleIndex μ_grp)

@[simp, grind =]
lemma grosSampleEstimator_apply {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : grosSampleEstimator μ_grp = μ_grp (grosSampleIndex μ_grp) := rfl

lemma grosSampleEstimator_mem_range {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : grosSampleEstimator μ_grp ∈ Set.range μ_grp :=
  ⟨grosSampleIndex μ_grp, rfl⟩

/-- Permutation invariance of the sample-restricted depth minimization predicate. -/
theorem isGrosSampleMinimizer_comp_perm {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (σ : Equiv.Perm (Fin K)) (j_star : Fin K) :
    IsGrosSampleMinimizer (μ_grp ∘ σ) j_star ↔ IsGrosSampleMinimizer μ_grp (σ j_star) := by
  simp only [isGrosSampleMinimizer_iff, Function.comp_apply, grosDepth_comp_perm]
  exact ⟨fun h j ↦ by simpa using h (σ.symm j), fun h j ↦ h (σ j)⟩

/-- Continuity of `μ_grp ↦ grosDepth μ_grp (μ_grp j)` on `Fin K → M`. -/
lemma continuous_grosDepth_at_coord {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (j : Fin K) : Continuous (fun μ_grp : Fin K → M ↦ grosDepth μ_grp (μ_grp j)) :=
  continuous_uncurry_grosDepth.comp (Continuous.prodMk continuous_id (continuous_apply j))

/-- Measurability-friendly deterministic argmin index map
`μ_grp ↦ argmin_j grosDepth μ_grp (μ_grp j)` selected by lowest index in `Fin K`. -/
noncomputable def grosSampleMinIndex {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : Fin K := by
  classical
  let d : Fin K → ℝ := fun j ↦ grosDepth μ_grp (μ_grp j)
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hne : (Finset.univ.filter fun j : Fin K ↦ d j = m).Nonempty := by
    obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty d
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.symm⟩⟩
  exact (Finset.univ.filter fun j : Fin K ↦ d j = m).min' hne

theorem isGrosSampleMinimizer_grosSampleMinIndex {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] (μ_grp : Fin K → M) :
    IsGrosSampleMinimizer μ_grp (grosSampleMinIndex μ_grp) := by
  classical
  dsimp only [grosSampleMinIndex]
  set d : Fin K → ℝ := fun j ↦ grosDepth μ_grp (μ_grp j)
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty d
  have hne : (Finset.univ.filter fun j : Fin K ↦ d j = m).Nonempty := by
    obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty d
    exact ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀.symm⟩⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun j : Fin K ↦ d j = m) hne
  have hm_eq : d ((Finset.univ.filter fun j : Fin K ↦ d j = m).min' hne) = m :=
    (Finset.mem_filter.mp hmem).2
  intro j
  change d _ ≤ d j
  rw [hm_eq]
  exact Finset.inf'_le d (Finset.mem_univ j)

private lemma measurable_finset_sup' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have h_eq : (fun x ↦ (insert a t).sup' hs (fun i ↦ f i x)) =
          fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.sup'_insert ht _
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

private lemma measurable_finset_inf' {α ι : Type*} [MeasurableSpace α] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun x ↦ s.inf' hs (fun i ↦ f i x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · have h_eq : (fun x ↦ (insert a t).inf' hs (fun i ↦ f i x)) =
          fun x ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
        ext x; exact Finset.inf'_insert ht _
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simpa using hf a (Finset.mem_singleton_self a)

theorem measurable_grosDepth_at_coord {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M] [SecondCountableTopology M] {K : ℕ} [NeZero K] (j : Fin K) :
    Measurable (fun μ_grp : Fin K → M ↦ grosDepth μ_grp (μ_grp j)) := by
  have hcoord : ∀ i : Fin K, Measurable (fun μ_grp : Fin K → M ↦ dist (μ_grp i) (μ_grp j)) :=
    fun i ↦ measurable_dist.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  simp_rw [grosDepth_apply]
  refine measurable_finset_inf' (by simpa using grosSubsetFamily_nonempty K) fun I _ ↦ ?_
  exact measurable_finset_sup' (nonempty_of_mem_grosSubsetFamily I.2) fun i _ ↦ hcoord i

/-- **Deterministic measurable selector for the sample-restricted GROS estimator**: selecting the
least index `j : Fin K` minimizing `grosDepth μ_grp (μ_grp j)` yields a Borel measurable map
`T : (Fin K → M) → M` without requiring `[ProperSpace M]` (assuming `[SecondCountableTopology M]`
so pairwise `dist : M × M → ℝ` is jointly Borel measurable). -/
theorem exists_measurable_isGrosSampleEstimator (M : Type*) [PseudoMetricSpace M]
    [MeasurableSpace M] [OpensMeasurableSpace M] [SecondCountableTopology M]
    (K : ℕ) [NeZero K] :
    ∃ (idx : (Fin K → M) → Fin K) (T : (Fin K → M) → M),
      Measurable idx ∧ Measurable T ∧
      (∀ μ_grp, IsGrosSampleMinimizer μ_grp (idx μ_grp)) ∧
      (∀ μ_grp, T μ_grp = μ_grp (idx μ_grp)) := by
  let idx : (Fin K → M) → Fin K := grosSampleMinIndex
  let T : (Fin K → M) → M := fun μ_grp ↦ μ_grp (idx μ_grp)
  have hidx_pre : ∀ j₀ : Fin K, MeasurableSet (idx ⁻¹' {j₀}) := fun j₀ ↦ by
    have hpre : idx ⁻¹' {j₀} =
        ((⋂ j : Fin K,
            {μ_grp : Fin K → M | grosDepth μ_grp (μ_grp j₀) ≤ grosDepth μ_grp (μ_grp j)}) ∩
          ⋂ j : Fin K, ⋂ (_ : j < j₀),
            {μ_grp : Fin K → M | grosDepth μ_grp (μ_grp j₀) < grosDepth μ_grp (μ_grp j)}) := by
      ext μ_grp
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq]
      classical
      let d : Fin K → ℝ := fun j ↦ grosDepth μ_grp (μ_grp j)
      let m : ℝ := Finset.univ.inf' Finset.univ_nonempty d
      let S : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ d j = m
      have hne : S.Nonempty := by
        obtain ⟨j₁, -, hj₁⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty d
        exact ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ j₁, hj₁.symm⟩⟩
      change S.min' hne = j₀ ↔ (∀ j : Fin K, d j₀ ≤ d j) ∧ ∀ j < j₀, d j₀ < d j
      constructor
      · intro hmin_eq
        subst hmin_eq
        have hmin_mem : S.min' hne ∈ S := Finset.min'_mem S hne
        have hdj0 : d (S.min' hne) = m := (Finset.mem_filter.mp hmin_mem).2
        refine ⟨fun j ↦ hdj0 ▸ Finset.inf'_le d (Finset.mem_univ j), fun j hj ↦ ?_⟩
        have hj_not : j ∉ S := fun hmem ↦ (Finset.min'_le S j hmem).not_gt hj
        have hne_m : d j ≠ m := fun heq ↦ hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq⟩)
        have hge : m ≤ d j := Finset.inf'_le d (Finset.mem_univ j)
        rw [hdj0]
        exact lt_of_le_of_ne hge hne_m.symm
      · rintro ⟨hle, hlt⟩
        have hdj0 : d j₀ = m :=
          le_antisymm (Finset.le_inf' Finset.univ_nonempty d fun j _ ↦ hle j)
            (Finset.inf'_le d (Finset.mem_univ j₀))
        have hj₀_mem : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hdj0⟩
        refine le_antisymm (Finset.min'_le S j₀ hj₀_mem) (Finset.le_min' S hne j₀ fun j hj ↦ ?_)
        by_contra hlt_j; push Not at hlt_j
        have hstrict := hlt j hlt_j
        have hdj : d j = m := (Finset.mem_filter.mp hj).2
        linarith
    rw [hpre]
    refine MeasurableSet.inter (MeasurableSet.iInter fun j ↦ ?_)
      (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦ ?_)
    · exact measurableSet_le (measurable_grosDepth_at_coord j₀) (measurable_grosDepth_at_coord j)
    · exact measurableSet_lt (measurable_grosDepth_at_coord j₀) (measurable_grosDepth_at_coord j)
  have hidx_meas : Measurable idx := fun s _ ↦ by
    have hs_eq : idx ⁻¹' s = ⋃ j₀ ∈ s, idx ⁻¹' {j₀} := by
      ext μ_grp; simp
    rw [hs_eq]
    exact MeasurableSet.iUnion fun j₀ ↦ MeasurableSet.iUnion fun _ ↦ hidx_pre j₀
  have hT_meas : Measurable T := fun s hs ↦ by
    have hs_eq : T ⁻¹' s = ⋃ j₀ : Fin K, (idx ⁻¹' {j₀} ∩ (Function.eval j₀ ⁻¹' s)) := by
      ext μ_grp
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff,
        Function.eval]
      exact ⟨fun h ↦ ⟨idx μ_grp, rfl, h⟩, fun ⟨j₀, hj₀, hmem⟩ ↦ by simpa [T, hj₀] using hmem⟩
    rw [hs_eq]
    exact MeasurableSet.iUnion fun j₀ ↦
      (hidx_pre j₀).inter ((measurable_pi_apply j₀) hs)
  exact ⟨idx, T, hidx_meas, hT_meas, isGrosSampleMinimizer_grosSampleMinIndex, fun _ ↦ rfl⟩

/-- **Deterministic practical majority lemma**: if more than
`K / 2` group estimators lie within distance `t` of `μ`, then every sample-restricted GROS
minimizer `j_star` satisfies `dist (μ_grp j_star) μ ≤ 3 * t`. -/
theorem dist_le_three_mul_of_isGrosSampleMinimizer {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} {j_star : Fin K} {μ : M} {t : ℝ}
    {I : Finset (Fin K)} (hmin : IsGrosSampleMinimizer μ_grp j_star) (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, dist (μ_grp j) μ ≤ t) :
    dist (μ_grp j_star) μ ≤ 3 * t := by
  obtain ⟨j₁, hj₁I⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have hdepth_j1 : grosDepth μ_grp (μ_grp j₁) ≤ 2 * t := by
    rw [grosDepth_le_iff]
    refine ⟨I, hI, fun i hi ↦ ?_⟩
    calc
      dist (μ_grp i) (μ_grp j₁) ≤ dist (μ_grp i) μ + dist μ (μ_grp j₁) := dist_triangle _ _ _
      _ = dist (μ_grp i) μ + dist (μ_grp j₁) μ := by rw [dist_comm μ (μ_grp j₁)]
      _ ≤ t + t := add_le_add (ht i hi) (ht j₁ hj₁I)
      _ = 2 * t := by ring
  have hdepth_star : grosDepth μ_grp (μ_grp j_star) ≤ 2 * t := (hmin j₁).trans hdepth_j1
  obtain ⟨I₀, hI₀, hle₀⟩ := (grosDepth_le_iff μ_grp (μ_grp j_star) (2 * t)).mp hdepth_star
  have hunion : (I ∪ I₀).card ≤ K := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ I₀)
  have hinter_pos : 0 < (I ∩ I₀).card := by
    have hcard := Finset.card_union_add_card_inter I I₀; omega
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hinter_pos
  rcases Finset.mem_inter.mp hj₀ with ⟨hj₀I, hj₀I₀⟩
  calc
    dist (μ_grp j_star) μ ≤ dist (μ_grp j_star) (μ_grp j₀) + dist (μ_grp j₀) μ :=
      dist_triangle _ _ _
    _ = dist (μ_grp j₀) (μ_grp j_star) + dist (μ_grp j₀) μ := by
      rw [dist_comm (μ_grp j_star) (μ_grp j₀)]
    _ ≤ 2 * t + t := add_le_add (hle₀ j₀ hj₀I₀) (ht j₀ hj₀I)
    _ = 3 * t := by ring

/-- Contrapositive exceedance counting form of `dist_le_three_mul_of_isGrosSampleMinimizer`. -/
theorem half_succ_le_card_gt_of_lt_dist_isGrosSampleMinimizer {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} {j_star : Fin K} {μ : M} {t : ℝ}
    (hmin : IsGrosSampleMinimizer μ_grp j_star) (hgt : 3 * t < dist (μ_grp j_star) μ) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) μ).card := by
  have hgood_le : (Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) μ ≤ t).card ≤ K / 2 := by
    by_contra hmaj; push Not at hmaj
    have := dist_le_three_mul_of_isGrosSampleMinimizer hmin hmaj
      (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    linarith
  have hcompl :
      (Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) μ ≤ t).card +
        (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) μ).card = K := by
    have hnot : (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) μ) =
        Finset.univ.filter fun j : Fin K ↦ ¬ dist (μ_grp j) μ ≤ t := by ext j; simp [not_le]
    rw [hnot]
    simpa [Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
        (p := fun j : Fin K ↦ dist (μ_grp j) μ ≤ t)
  omega

/-- Sharpness of the factor `3`: on `ℝ` with `K = 3`, `μ_grp = ![-1, 1, 3]`, `μ = 0`, `t = 1`,
`j_star = 2` is a sample-restricted GROS minimizer with `dist (μ_grp j_star) μ = 3 = 3 * t`. -/
theorem exists_isGrosSampleMinimizer_dist_eq_three_mul :
    ∃ (μ_grp : Fin 3 → ℝ) (j_star : Fin 3) (I : Finset (Fin 3)),
      IsGrosSampleMinimizer μ_grp j_star ∧ 3 / 2 < I.card ∧
      (∀ j ∈ I, dist (μ_grp j) 0 ≤ 1) ∧ dist (μ_grp j_star) 0 = 3 := by
  let μ_grp : Fin 3 → ℝ := ![-1, 1, 3]
  have hdepth_ge_two : ∀ ν ∈ ({-1, 1, 3} : Set ℝ), 2 ≤ grosDepth μ_grp ν := fun ν hν ↦ by
    obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp ν
    have hcard : 2 ≤ I.card := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
    have hdist_diff : ∀ a b : Fin 3, a ≠ b → 2 ≤ dist (μ_grp a) (μ_grp b) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [μ_grp, Real.dist_eq] at hab ⊢ <;> norm_num
    by_cases h1 : μ_grp i₁ = ν
    · have h2 : μ_grp i₂ ≠ ν := by
        intro h2
        have hinj : Function.Injective μ_grp := by
          intro x y hxy; fin_cases x <;> fin_cases y <;> simp [μ_grp] at hxy ⊢ <;> norm_num at hxy
        exact hne (hinj (h1.trans h2.symm))
      calc
        (2 : ℝ) ≤ dist (μ_grp i₂) (μ_grp i₁) := hdist_diff i₂ i₁ hne.symm
        _ = dist (μ_grp i₂) ν := by rw [h1]
        _ ≤ grosDepth μ_grp ν := hle i₂ hi₂
    · have h2 : ∃ j : Fin 3, μ_grp j = ν := by
        rcases hν with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      obtain ⟨j, rfl⟩ := h2
      have hne_idx : i₁ ≠ j := fun heq ↦ h1 (congrArg μ_grp heq)
      exact (hdist_diff i₁ j hne_idx).trans (hle i₁ hi₁)
  have hdepth_2 : grosDepth μ_grp (μ_grp 2) = 2 := by
    refine le_antisymm ?_ (hdepth_ge_two (μ_grp 2) (by simp [μ_grp]))
    rw [grosDepth_le_iff]
    refine ⟨{1, 2}, by decide, fun j hj ↦ ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj2
    · simp [μ_grp, Real.dist_eq]; norm_num
    · rw [Finset.mem_singleton.mp hj2]; simp [μ_grp]
  have hmin : IsGrosSampleMinimizer μ_grp 2 := fun j ↦ by
    rw [hdepth_2]
    exact hdepth_ge_two (μ_grp j) (by fin_cases j <;> simp [μ_grp])
  refine ⟨μ_grp, 2, {0, 1}, hmin, by decide, fun j hj ↦ ?_, by simp [μ_grp]⟩
  rcases Finset.mem_insert.mp hj with rfl | hj1
  · simp [μ_grp]
  · rw [Finset.mem_singleton.mp hj1]; simp [μ_grp]

/-- **Hoeffding tail bound for sample-restricted GROS (`3 * t` radius)**. -/
theorem measureReal_gt_three_mul_le_exp_ceil_of_isGrosSampleMinimizer
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {j_star : Ω → Fin K} {t p : ℝ}
    (hmin : ∀ ω, IsGrosSampleMinimizer (fun j ↦ μ_grp j ω) (j_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ p)
    (hp_le : (K : ℝ) * p ≤ (((K + 1) / 2 : ℕ) : ℝ)) :
    P.real {ω | 3 * t < dist (μ_grp (j_star ω) ω) μ} ≤
      Real.exp (-2 * ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 / (K : ℝ)) := by
  have hdist_meas : Measurable (fun x : M ↦ dist x μ) :=
    (continuous_id.dist continuous_const).measurable
  let g : M → ℝ := fun x ↦ if t < dist x μ then 1 else 0
  have hg_meas : Measurable g :=
    Measurable.ite (hdist_meas measurableSet_Ioi) measurable_const measurable_const
  let Z : Fin K → Ω → ℝ := fun j ω ↦ g (μ_grp j ω)
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ hg_meas.comp_aemeasurable (hMeas j)
  have hZ_indep : iIndepFun Z P := hIndep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hZ_Icc : ∀ j, ∀ᵐ ω ∂P, Z j ω ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
    ae_of_all P fun ω ↦ by dsimp only [Z, g]; split_ifs <;> norm_num
  have hZ_int : ∀ j, ∫ ω, Z j ω ∂P ≤ p := fun j ↦ by
    have hint_eq : ∫ ω, Z j ω ∂P = P.real {ω | t < dist (μ_grp j ω) μ} := by
      have hset_eq : Z j = {ω | t < dist (μ_grp j ω) μ}.indicator (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp only [Z, g, Set.indicator_apply, Set.mem_ofPred_eq]
      have hnull : NullMeasurableSet {ω | t < dist (μ_grp j ω) μ} P :=
        (hMeas j).nullMeasurable (hdist_meas measurableSet_Ioi)
      rw [hset_eq, integral_indicator₀ hnull, setIntegral_const, smul_eq_mul, mul_one]
    exact hint_eq.symm ▸ hp j
  let W : Fin K → Ω → ℝ := fun j ω ↦ Z j ω - P[Z j]
  have hW_indep : iIndepFun W P := by
    change iIndepFun (fun j ω ↦ (fun x : ℝ ↦ x - P[Z j]) (Z j ω)) P
    exact hZ_indep.comp (fun j (x : ℝ) ↦ x - P[Z j]) (fun _ ↦ measurable_id.sub measurable_const)
  have hW_subG : ∀ j ∈ (Finset.univ : Finset (Fin K)),
      HasSubgaussianMGF (W j) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) P := fun j _ ↦
    hasSubgaussianMGF_of_mem_Icc (hZ_meas j) (hZ_Icc j)
  let ε : ℝ := (((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * p
  have hε_nonneg : 0 ≤ ε := sub_nonneg.mpr hp_le
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsub : {ω | 3 * t < dist (μ_grp (j_star ω) ω) μ} ⊆ {ω | ε ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : (((K + 1) / 2 : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) μ).card : ℝ) := by
      exact_mod_cast half_succ_le_card_gt_of_lt_dist_isGrosSampleMinimizer (hmin ω) hω
    have hsumZ : ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) μ).card : ℝ) =
        ∑ j : Fin K, Z j ω := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [Z, g]; split_ifs <;> simp
    have hsum_int : ∑ j : Fin K, P[Z j] ≤ (K : ℝ) * p :=
      (Finset.sum_le_sum fun j _ ↦ hZ_int j).trans (by simp)
    have hsumW : ∑ j : Fin K, W j ω = ∑ j : Fin K, Z j ω - ∑ j : Fin K, P[Z j] := by
      simp only [W, Finset.sum_sub_distrib]
    dsimp only [ε]; linarith
  have hhoeff := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hW_indep (s := Finset.univ)
    (c := fun _ ↦ ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2)) hW_subG hε_nonneg
  have hexp_eq : -ε ^ 2 /
      (2 * ((∑ _j : Fin K, ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ≥0) : ℝ)) =
      -2 * ε ^ 2 / (K : ℝ) := by
    have hconst : (((‖(1 : ℝ) - 0‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = 1 / 4 := by
      simp only [sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one,
        NNReal.coe_ofNat]; norm_num
    rw [NNReal.coe_sum]; simp_rw [hconst, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hK_pos.ne']; ring
  rw [hexp_eq] at hhoeff
  exact (measureReal_mono hsub (measure_ne_top P _)).trans hhoeff

/-- Unbalanced sub-Gaussian deviation inequality for sample-restricted GROS
(`6 * √(max_j 𝔼 d²)`). -/
theorem gros_practical_concentration_unbalanced
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → Ω → M} {μ : M} {j_star : Ω → Fin K} {δ : ℝ}
    (hmin : ∀ ω, IsGrosSampleMinimizer (fun j ↦ μ_grp j ω) (j_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P)
    (hδ : 0 < δ) (hK : 8 * Real.log (δ⁻¹) ≤ (K : ℝ)) :
    P.real {ω |
      6 * Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
        fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) < dist (μ_grp (j_star ω) ω) μ} ≤ δ := by
  let v : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P
  let t : ℝ := 2 * Real.sqrt v
  have hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ 1 / 4 := fun j ↦ by
    have hv_j : ∫ ω, dist (μ_grp j ω) μ ^ 2 ∂P ≤ v :=
      Finset.le_sup' (fun i ↦ ∫ ω', dist (μ_grp i ω') μ ^ 2 ∂P) (Finset.mem_univ j)
    have hint_nonneg : 0 ≤ ∫ ω, dist (μ_grp j ω) μ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hv_nonneg : 0 ≤ v := hint_nonneg.trans hv_j
    rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
    · have hint_zero : ∫ ω, dist (μ_grp j ω) μ ^ 2 ∂P = 0 :=
        le_antisymm (hv0 ▸ hv_j) hint_nonneg
      have hae_zero : (fun ω ↦ dist (μ_grp j ω) μ ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) (hInt j)).mp hint_zero
      have hnull : P {ω | t < dist (μ_grp j ω) μ} = 0 := by
        refine measure_mono_null_ae ?_ (ae_iff.mp hae_zero)
        filter_upwards [hae_zero] with ω hω hlt
        simp only [Pi.zero_apply, sq_eq_zero_iff] at hω
        have ht_eq : t = 0 := by simp [t, ← hv0]
        simp [ht_eq, hω] at hlt
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; norm_num
    · have hsub : {ω | t < dist (μ_grp j ω) μ} ⊆ {ω | 4 * v ≤ dist (μ_grp j ω) μ ^ 2} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have ht_nn : 0 ≤ t := by dsimp only [t]; positivity
        have hsq : t ^ 2 < dist (μ_grp j ω) μ ^ 2 := by nlinarith
        have h4v : t ^ 2 = 4 * v := by
          dsimp only [t]
          calc (2 * Real.sqrt v) ^ 2 = 4 * Real.sqrt v ^ 2 := by ring
          _ = 4 * v := by rw [Real.sq_sqrt hv_pos.le]
        linarith
      have hmarkov := mul_meas_ge_le_integral_of_nonneg
        (ae_of_all P fun _ ↦ sq_nonneg _) (hInt j) (4 * v)
      have hle : (4 * v) * P.real {ω | t < dist (μ_grp j ω) μ} ≤ v := by
        calc
          (4 * v) * P.real {ω | t < dist (μ_grp j ω) μ} ≤
              (4 * v) * P.real {ω | 4 * v ≤ dist (μ_grp j ω) μ ^ 2} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (by positivity)
          _ ≤ ∫ ω, dist (μ_grp j ω) μ ^ 2 ∂P := hmarkov
          _ ≤ v := hv_j
      nlinarith
  have h3t : 6 * Real.sqrt v = 3 * t := by dsimp only [t]; ring
  rw [h3t]
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hhalf_le_ceil : (K : ℝ) / 2 ≤ (((K + 1) / 2 : ℕ) : ℝ) := by
    have hnat : (K : ℝ) ≤ 2 * (((K + 1) / 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K ≤ 2 * ((K + 1) / 2))
    linarith
  have hceil := measureReal_gt_three_mul_le_exp_ceil_of_isGrosSampleMinimizer hmin hIndep hMeas hp
    (by nlinarith)
  refine hceil.trans ?_
  have hsub_ge : (K : ℝ) * (1 / 2 - (1 / 4 : ℝ)) ≤
      (((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * (1 / 4) := by linarith
  have hsub_nonneg : 0 ≤ (K : ℝ) * (1 / 2 - (1 / 4 : ℝ)) := by positivity
  have hsq : ((K : ℝ) * (1 / 2 - (1 / 4 : ℝ))) ^ 2 ≤
      ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * (1 / 4)) ^ 2 := by nlinarith
  have hdiv : -2 * ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * (1 / 4)) ^ 2 / (K : ℝ) ≤
      -(K : ℝ) / 8 := by
    have h1 : -2 * ((((K + 1) / 2 : ℕ) : ℝ) - (K : ℝ) * (1 / 4)) ^ 2 / (K : ℝ) ≤
        -2 * ((K : ℝ) * (1 / 2 - (1 / 4 : ℝ))) ^ 2 / (K : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hK_pos.le
    refine h1.trans_eq ?_
    field_simp [hK_pos.ne']; ring
  have hle_log : -(K : ℝ) / 8 ≤ Real.log δ := by rw [Real.log_inv] at hK; linarith
  exact (Real.exp_le_exp.mpr (hdiv.trans hle_log)).trans_eq (Real.exp_log hδ)

/-- **Practical sub-Gaussian concentration theorem (`\eqref{eq:practical_concentration}`)**:
under the sample-splitting hypotheses of Theorem 1, the sample-restricted GROS estimator `μ_{j*}`
satisfies `ℙ(dist (μ_{j*}, μ) > 6 √(𝔼[d(μ₁, μ)²])) ≤ δ`. -/
theorem gros_practical_concentration_theoretical
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {𝒳 M : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    {δ : ℝ} (hδ : δ ∈ Set.Ioo 0 1) {ℓ : ℕ}
    {X : Fin (Nat.ceil (8 * Real.log (δ⁻¹)) * ℓ) → Ω → 𝒳}
    {est : (Fin ℓ → 𝒳) → M} {μ : M}
    {j_star : Ω → Fin (Nat.ceil (8 * Real.log (δ⁻¹)))}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hest : Measurable est)
    (hInt₀ : Integrable (fun ω ↦
      dist (est (sampleBlock (fun i ↦ X i ω)
        ⟨0, Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))⟩)) μ ^ 2) P)
    (hmin : ∀ ω,
      let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) :=
        ⟨(Nat.ceil_pos.mpr
          (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))).ne'⟩
      IsGrosSampleMinimizer (fun j ↦ est (sampleBlock (fun i ↦ X i ω) j)) (j_star ω)) :
    let hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
      Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
    P.real {ω |
      6 * Real.sqrt (∫ ω',
        dist (est (sampleBlock (fun i ↦ X i ω') ⟨0, hK_pos⟩)) μ ^ 2 ∂P) <
        dist (est (sampleBlock (fun i ↦ X i ω) (j_star ω))) μ} ≤ δ := by
  have hK_pos : 0 < Nat.ceil (8 * Real.log (δ⁻¹)) :=
    Nat.ceil_pos.mpr (mul_pos (by norm_num) (Real.log_pos (one_lt_inv₀ hδ.1 |>.mpr hδ.2)))
  let _ : NeZero (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨hK_pos.ne'⟩
  let j₀ : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) := ⟨0, hK_pos⟩
  let μ_grp : Fin (Nat.ceil (8 * Real.log (δ⁻¹))) → Ω → M :=
    fun j ω ↦ est (sampleBlock (fun i ↦ X i ω) j)
  have hIndep_grp : iIndepFun μ_grp P := iIndepFun_blockEstimator hIndep hMeas hest
  have hIdent_grp : ∀ j, IdentDistrib (μ_grp j) (μ_grp j₀) P P :=
    fun j ↦ identDistrib_blockEstimator hIndep hIdent hMeas hest j j₀
  have hMeas_grp : ∀ j, AEMeasurable (μ_grp j) P :=
    fun j ↦ (hIdent_grp j).aemeasurable_fst
  have hphi_meas : Measurable (fun x : M ↦ dist x μ ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  have hIdent_sq : ∀ j,
      IdentDistrib (fun ω ↦ dist (μ_grp j ω) μ ^ 2) (fun ω ↦ dist (μ_grp j₀ ω) μ ^ 2) P P :=
    fun j ↦ (hIdent_grp j).comp hphi_meas
  have hInt_grp : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P :=
    fun j ↦ (hIdent_sq j).symm.integrable_snd hInt₀
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) =
        ∫ ω', dist (μ_grp j₀ ω') μ ^ 2 ∂P := by
    refine le_antisymm ?_
      (Finset.le_sup' (fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) (Finset.mem_univ j₀))
    rw [Finset.sup'_le_iff]
    exact fun j _ ↦ (hIdent_sq j).integral_eq.le
  have hbound := gros_practical_concentration_unbalanced hmin hIndep_grp hMeas_grp hInt_grp hδ.1
    (Nat.le_ceil _)
  rwa [hsup_eq] at hbound

end SampleRestricted

end Papers.arxiv_2402_15442
