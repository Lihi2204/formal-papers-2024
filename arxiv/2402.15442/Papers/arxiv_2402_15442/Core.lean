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

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Probability.Notation
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# General Robust Aggregation Strategy (GROS): Core Depth, Attainment, and Breakdown Point

This module formalizes the foundational metric-space aggregation theory of the General Robust
Aggregation Strategy (GROS) in Lean with standard axioms, covering the `K`-group majority depth
functional, its exact-cardinality and order-statistic characterizations, attainment of minimizers
and Borel measurable selection on proper spaces, a complete separable metric non-attainment
counterexample, the deterministic majority-intersection lemma, and Donoho's finite-sample
replacement breakdown point on partitioned datasets. Concentration bounds and the quantile
generalization (`μ_q^*`) live in `Papers/arxiv_2402_15442/Concentration.lean` and
`Papers/arxiv_2402_15442/Quantile.lean`.

## Main declarations

- `Papers.arxiv_2402_15442.grosSubsetFamily`,
  `Papers.arxiv_2402_15442.grosExactSubsetFamily`,
  `Papers.arxiv_2402_15442.grosDepth`,
  `Papers.arxiv_2402_15442.grosDepth_eq_exactSubset_inf'`,
  `Papers.arxiv_2402_15442.grosDepth_eq_orderStatistic`: majority subset families, the GROS
  depth functional over `[PseudoMetricSpace M]`, exact `(⌊K / 2⌋ + 1)`-subset reduction, and
  `(⌊K / 2⌋ + 1)`-nearest-neighbor order-statistic identity.
- `Papers.arxiv_2402_15442.IsGrosMinimizer`,
  `Papers.arxiv_2402_15442.grosEstimator`,
  `Papers.arxiv_2402_15442.exists_isGrosMinimizer_of_properSpace`,
  `Papers.arxiv_2402_15442.exists_measurable_isGrosMinimizer`,
  `Papers.arxiv_2402_15442.PolishNoMinimizerCarrier`,
  `Papers.arxiv_2402_15442.exists_polishSpace_not_exists_isGrosMinimizer`: GROS minimizer
  predicate, canonical selector, attainment on proper pseudometric spaces, Borel measurable
  selector on proper metric spaces, and closed-subspace `ℓ²(ℕ)` counterexample to unqualified
  Polish attainment.
- `Papers.arxiv_2402_15442.dist_le_two_mul_of_isGrosMinimizer`,
  `Papers.arxiv_2402_15442.half_succ_le_card_gt_of_lt_dist_isGrosMinimizer`: deterministic
  majority lemma and exceedance counting contrapositive.
- `Papers.arxiv_2402_15442.corruptedSampleCount`,
  `Papers.arxiv_2402_15442.IsBreakdownSafe`,
  `Papers.arxiv_2402_15442.donohoMaxSafeCount`,
  `Papers.arxiv_2402_15442.donohoMaxSafePoint`,
  `Papers.arxiv_2402_15442.donohoMinCorruptCount`,
  `Papers.arxiv_2402_15442.donohoMinCorruptPoint`,
  `Papers.arxiv_2402_15442.blockPartitionEstimator`,
  `Papers.arxiv_2402_15442.isBreakdownSafe_blockPartitionEstimator`,
  `Papers.arxiv_2402_15442.not_isBreakdownSafe_blockSampleMean_half_succ`,
  `Papers.arxiv_2402_15442.donohoMinCorruptPoint_blockSampleMean`,
  `Papers.arxiv_2402_15442.donohoMaxSafePoint_blockSampleMean`: Donoho finite-sample breakdown
  point under both the minimum-corrupting-replacements convention (`⌈K / 2⌉ / n`) and the literal
  maximum-safe-replacements convention (`⌊(K - 1) / 2⌋ / n`), with exact evaluation on real block
  sample means.

## Source correspondence

From `manuscript.tex` (Section 2, lines 130–182):

- Equation `(eq:def)` and nearest-neighbor depth discussion (lines 133–145): `grosSubsetFamily`,
  `grosExactSubsetFamily`, `grosDepth`, `grosDepth_eq_exactSubset_inf'`,
  `grosDepth_eq_orderStatistic`, `IsGrosMinimizer`, `grosEstimator`,
  `exists_isGrosMinimizer_of_properSpace`, `exists_measurable_isGrosMinimizer`.
- Finite-sample breakdown point definition and `⌈K / 2⌉ / n` analysis (lines 154–166):
  `corruptedSampleCount`, `IsBreakdownSafe`, `donohoMaxSafeCount`, `donohoMaxSafePoint`,
  `donohoMinCorruptCount`, `donohoMinCorruptPoint`, `sampleBlock`, `blockPartitionEstimator`,
  `isBreakdownSafe_blockPartitionEstimator`, `not_isBreakdownSafe_blockSampleMean_half_succ`,
  `donohoMinCorruptPoint_blockSampleMean`, `donohoMaxSafePoint_blockSampleMean`.
- Deterministic majority argument (`\label{lem:binomial_argument}`, lines 176–180):
  `dist_le_two_mul_of_isGrosMinimizer`, `half_succ_le_card_gt_of_lt_dist_isGrosMinimizer`.

## Formalization Notes

1. **Attainment on general Polish metric spaces (Section 2, line 144)**: The text states that
   completeness and separability of the metric space guarantee nonemptiness of the set of GROS
   minimizers. In infinite-dimensional or non-locally-compact Polish metric spaces, closed balls
   need not be compact and `grosDepth` need not attain its infimum; this is refuted by
   `exists_polishSpace_not_exists_isGrosMinimizer` on a closed subspace of `lp (fun _ : ℕ ↦ ℝ) 2`,
   while `exists_isGrosMinimizer_of_properSpace` proves attainment under `[ProperSpace M]`.
2. **Maximum-safe vs. minimum-corrupting convention in Donoho's breakdown point (Section 2,
   Definition 1 and line 165)**: Definition 1 writes `p* = max {p ≥ 0 : ∀ y ∈ X_p, θ_n(y) is
   bounded}`, whereas line 165 states the breakdown point `⌈K / 2⌉ / n`. Under `p = ⌈K / 2⌉`
   replacements, corrupting one observation in each of `⌈K / 2⌉` blocks already leaves at most
   `⌊K / 2⌋` clean blocks and drives `grosEstimator` unboundedly on `ℝ`
   (`not_isBreakdownSafe_blockSampleMean_half_succ`), so `⌈K / 2⌉ / n` is the Donoho–Huber
   *minimum-corrupting* breakdown point (`donohoMinCorruptPoint_blockSampleMean`), while the
   literal maximum-safe fraction of Definition 1 equals `⌊(K - 1) / 2⌋ / n`
   (`donohoMaxSafePoint_blockSampleMean`).
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_15442

/-! ### 1. GROS Depth, Exact-Cardinality Reduction, and Order-Statistic Identity -/

section GrosDepth

variable {M : Type*} [PseudoMetricSpace M]

/-- The family of strict-majority index subsets `{I ⊆ Fin K | K / 2 < |I|}` used in the definition
of the GROS depth functional. -/
def grosSubsetFamily (K : ℕ) : Finset (Finset (Fin K)) :=
  Finset.univ.powerset.filter fun I ↦ K / 2 < I.card

lemma grosSubsetFamily_def (K : ℕ) :
    grosSubsetFamily K = Finset.univ.powerset.filter fun I ↦ K / 2 < I.card := rfl

@[simp, grind =]
lemma mem_grosSubsetFamily {K : ℕ} {I : Finset (Fin K)} :
    I ∈ grosSubsetFamily K ↔ K / 2 < I.card := by simp [grosSubsetFamily]

lemma univ_mem_grosSubsetFamily (K : ℕ) [NeZero K] :
    (Finset.univ : Finset (Fin K)) ∈ grosSubsetFamily K := by
  rw [mem_grosSubsetFamily, Finset.card_univ, Fintype.card_fin]
  have := NeZero.pos K; omega

lemma grosSubsetFamily_nonempty (K : ℕ) [NeZero K] : (grosSubsetFamily K).Nonempty :=
  ⟨Finset.univ, univ_mem_grosSubsetFamily K⟩

lemma nonempty_of_mem_grosSubsetFamily {K : ℕ} {I : Finset (Fin K)}
    (hI : I ∈ grosSubsetFamily K) : I.Nonempty := by
  rw [mem_grosSubsetFamily] at hI; exact Finset.card_pos.mp (by omega)

/-- The family of minimal majority subsets of exact cardinality `K / 2 + 1`. -/
def grosExactSubsetFamily (K : ℕ) : Finset (Finset (Fin K)) :=
  (Finset.univ : Finset (Fin K)).powersetCard (K / 2 + 1)

lemma grosExactSubsetFamily_def (K : ℕ) :
    grosExactSubsetFamily K = (Finset.univ : Finset (Fin K)).powersetCard (K / 2 + 1) := rfl

@[simp, grind =]
lemma mem_grosExactSubsetFamily {K : ℕ} {I : Finset (Fin K)} :
    I ∈ grosExactSubsetFamily K ↔ I.card = K / 2 + 1 := by simp [grosExactSubsetFamily]

lemma grosExactSubsetFamily_nonempty (K : ℕ) [NeZero K] :
    (grosExactSubsetFamily K).Nonempty := by
  rw [grosExactSubsetFamily, Finset.powersetCard_nonempty, Finset.card_univ, Fintype.card_fin]
  have := NeZero.pos K; omega

lemma nonempty_of_mem_grosExactSubsetFamily {K : ℕ} {I : Finset (Fin K)}
    (hI : I ∈ grosExactSubsetFamily K) : I.Nonempty := by
  rw [mem_grosExactSubsetFamily] at hI; exact Finset.card_pos.mp (by omega)

/-- The **GROS depth functional** of a candidate point `ν : M` with respect to `K` group
estimators `μ_grp : Fin K → M`, defined as
`min_{I : K / 2 < |I|} max_{j ∈ I} dist (μ_grp j) ν`. -/
noncomputable def grosDepth {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) : ℝ :=
  (grosSubsetFamily K).attach.inf' (by simpa using grosSubsetFamily_nonempty K) fun I ↦
    I.1.sup' (nonempty_of_mem_grosSubsetFamily I.2) fun j ↦ dist (μ_grp j) ν

lemma grosDepth_def {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    grosDepth μ_grp ν =
      (grosSubsetFamily K).attach.inf' (by simpa using grosSubsetFamily_nonempty K) fun I ↦
        I.1.sup' (nonempty_of_mem_grosSubsetFamily I.2) fun j ↦ dist (μ_grp j) ν := rfl

@[simp, grind =]
lemma grosDepth_apply {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    grosDepth μ_grp ν =
      (grosSubsetFamily K).attach.inf' (by simpa using grosSubsetFamily_nonempty K) fun I ↦
        I.1.sup' (nonempty_of_mem_grosSubsetFamily I.2) fun j ↦ dist (μ_grp j) ν := rfl

/-- Sublevel characterization of `grosDepth`: `grosDepth μ_grp ν ≤ t` holds if and only if at
least `⌊K / 2⌋ + 1` group estimators lie within distance `t` of `ν`. -/
theorem grosDepth_le_iff {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) (t : ℝ) :
    grosDepth μ_grp ν ≤ t ↔
      ∃ I : Finset (Fin K), K / 2 < I.card ∧ ∀ j ∈ I, dist (μ_grp j) ν ≤ t := by
  rw [grosDepth_def, Finset.inf'_le_iff]
  constructor
  · rintro ⟨⟨I, hI⟩, -, hle⟩
    rw [Finset.sup'_le_iff] at hle
    exact ⟨I, mem_grosSubsetFamily.mp hI, hle⟩
  · rintro ⟨I, hI, hle⟩
    refine ⟨⟨I, mem_grosSubsetFamily.mpr hI⟩, Finset.mem_attach _ _, ?_⟩
    rwa [Finset.sup'_le_iff]

/-- Every upper bound `t` on `grosDepth μ_grp ν` is nonnegative. -/
theorem grosDepth_le_iff_nonneg {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) (t : ℝ) :
    grosDepth μ_grp ν ≤ t ↔
      0 ≤ t ∧ ∃ I : Finset (Fin K), K / 2 < I.card ∧ ∀ j ∈ I, dist (μ_grp j) ν ≤ t := by
  rw [grosDepth_le_iff]
  refine ⟨fun ⟨I, hI, hle⟩ ↦ ?_, fun h ↦ h.2⟩
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  exact ⟨dist_nonneg.trans (hle j₀ hj₀), I, hI, hle⟩

/-- Nonnegativity of `grosDepth`. -/
theorem grosDepth_nonneg {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    0 ≤ grosDepth μ_grp ν :=
  ((grosDepth_le_iff_nonneg μ_grp ν (grosDepth μ_grp ν)).mp le_rfl).1

/-- Attainment of the outer subset minimum defining `grosDepth`. -/
theorem exists_finset_of_grosDepth {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    ∃ I : Finset (Fin K), K / 2 < I.card ∧ ∀ j ∈ I, dist (μ_grp j) ν ≤ grosDepth μ_grp ν :=
  (grosDepth_le_iff μ_grp ν (grosDepth μ_grp ν)).mp le_rfl

/-- Exact-cardinality reduction of `grosDepth`: minimizing over `K / 2 < |I|` agrees with
minimizing over subsets of exact cardinality `K / 2 + 1`. -/
theorem grosDepth_eq_exactSubset_inf' {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    grosDepth μ_grp ν =
      (grosExactSubsetFamily K).attach.inf'
        (by simpa using grosExactSubsetFamily_nonempty K) fun I ↦
          I.1.sup' (nonempty_of_mem_grosExactSubsetFamily I.2) fun j ↦ dist (μ_grp j) ν := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [grosDepth_le_iff, Finset.inf'_le_iff]
  constructor
  · rintro ⟨I, hI, hle⟩
    obtain ⟨J, hJI, hJcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hI)
    refine ⟨⟨J, mem_grosExactSubsetFamily.mpr hJcard⟩, Finset.mem_attach _ _, ?_⟩
    rw [Finset.sup'_le_iff]
    exact fun j hj ↦ hle j (hJI hj)
  · rintro ⟨⟨J, hJ⟩, -, hle⟩
    rw [Finset.sup'_le_iff] at hle
    have hJcard : J.card = K / 2 + 1 := mem_grosExactSubsetFamily.mp hJ
    exact ⟨J, by omega, hle⟩

/-- **Order-statistic (`(⌊K / 2⌋ + 1)`-nearest-neighbor) identity**: `grosDepth μ_grp ν` equals
the `(K / 2)`-th `0`-indexed order statistic of `j ↦ dist (μ_grp j) ν`. -/
theorem grosDepth_eq_orderStatistic {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    grosDepth μ_grp ν =
      TauCeti.orderStatistic ⟨K / 2, Nat.div_lt_self (NeZero.pos K) (by decide)⟩
        (fun j ↦ dist (μ_grp j) ν) := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [grosDepth_le_iff, TauCeti.orderStatistic_le_iff]
  constructor
  · rintro ⟨I, hI, hle⟩
    exact lt_of_lt_of_le hI <| Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle j hj⟩
  · intro hcard
    exact ⟨Finset.univ.filter fun j ↦ dist (μ_grp j) ν ≤ t, hcard,
      fun j hj ↦ (Finset.mem_filter.mp hj).2⟩

/-- Permutation invariance of `grosDepth`. -/
theorem grosDepth_comp_perm {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (σ : Equiv.Perm (Fin K))
    (ν : M) :
    grosDepth (μ_grp ∘ σ) ν = grosDepth μ_grp ν := by
  rw [grosDepth_eq_orderStatistic, grosDepth_eq_orderStatistic]
  exact TauCeti.orderStatistic_comp_perm _ (fun j ↦ dist (μ_grp j) ν) σ

/-- Constant-tuple evaluation of `grosDepth`. -/
theorem grosDepth_const {K : ℕ} [NeZero K] (c ν : M) :
    grosDepth (fun _ : Fin K ↦ c) ν = dist c ν := by
  rw [grosDepth_eq_orderStatistic, TauCeti.orderStatistic_def]

/-- `1`-Lipschitz bound for `grosDepth` in the candidate variable `ν`. -/
theorem abs_grosDepth_sub_le {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν₁ ν₂ : M) :
    |grosDepth μ_grp ν₁ - grosDepth μ_grp ν₂| ≤ dist ν₁ ν₂ := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp ν₂
    have hbound : grosDepth μ_grp ν₁ ≤ grosDepth μ_grp ν₂ + dist ν₁ ν₂ := by
      rw [grosDepth_le_iff]
      refine ⟨I, hI, fun j hj ↦ ?_⟩
      calc
        dist (μ_grp j) ν₁ ≤ dist (μ_grp j) ν₂ + dist ν₂ ν₁ := dist_triangle _ _ _
        _ ≤ grosDepth μ_grp ν₂ + dist ν₁ ν₂ := by rw [dist_comm ν₂ ν₁]; linarith [hle j hj]
    linarith
  · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp ν₁
    have hbound : grosDepth μ_grp ν₂ ≤ grosDepth μ_grp ν₁ + dist ν₁ ν₂ := by
      rw [grosDepth_le_iff]
      refine ⟨I, hI, fun j hj ↦ ?_⟩
      calc
        dist (μ_grp j) ν₂ ≤ dist (μ_grp j) ν₁ + dist ν₁ ν₂ := dist_triangle _ _ _
        _ ≤ grosDepth μ_grp ν₁ + dist ν₁ ν₂ := by linarith [hle j hj]
    linarith

/-- `grosDepth μ_grp` is `1`-Lipschitz on `M`. -/
theorem lipschitzWith_one_grosDepth {K : ℕ} [NeZero K] (μ_grp : Fin K → M) :
    LipschitzWith 1 (grosDepth μ_grp) :=
  LipschitzWith.mk_one fun ν₁ ν₂ ↦ by simpa [Real.dist_eq] using abs_grosDepth_sub_le μ_grp ν₁ ν₂

/-- Joint perturbation bound for `grosDepth` in `(μ_grp, ν)`. -/
theorem abs_grosDepth_sub_grosDepth_le {K : ℕ} [NeZero K] (μ₁ μ₂ : Fin K → M) (ν₁ ν₂ : M) :
    |grosDepth μ₁ ν₁ - grosDepth μ₂ ν₂| ≤ dist μ₁ μ₂ + dist ν₁ ν₂ := by
  have hgrp : |grosDepth μ₁ ν₁ - grosDepth μ₂ ν₁| ≤ dist μ₁ μ₂ := by
    rw [abs_sub_le_iff]
    constructor
    · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ₂ ν₁
      have hbound : grosDepth μ₁ ν₁ ≤ grosDepth μ₂ ν₁ + dist μ₁ μ₂ := by
        rw [grosDepth_le_iff]
        refine ⟨I, hI, fun j hj ↦ ?_⟩
        calc
          dist (μ₁ j) ν₁ ≤ dist (μ₁ j) (μ₂ j) + dist (μ₂ j) ν₁ := dist_triangle _ _ _
          _ ≤ dist μ₁ μ₂ + grosDepth μ₂ ν₁ := add_le_add (dist_le_pi_dist μ₁ μ₂ j) (hle j hj)
          _ = grosDepth μ₂ ν₁ + dist μ₁ μ₂ := add_comm _ _
      linarith
    · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ₁ ν₁
      have hbound : grosDepth μ₂ ν₁ ≤ grosDepth μ₁ ν₁ + dist μ₁ μ₂ := by
        rw [grosDepth_le_iff]
        refine ⟨I, hI, fun j hj ↦ ?_⟩
        calc
          dist (μ₂ j) ν₁ ≤ dist (μ₂ j) (μ₁ j) + dist (μ₁ j) ν₁ := dist_triangle _ _ _
          _ ≤ dist μ₁ μ₂ + grosDepth μ₁ ν₁ := by
            rw [dist_comm (μ₂ j) (μ₁ j)]
            exact add_le_add (dist_le_pi_dist μ₁ μ₂ j) (hle j hj)
          _ = grosDepth μ₁ ν₁ + dist μ₁ μ₂ := add_comm _ _
      linarith
  calc
    |grosDepth μ₁ ν₁ - grosDepth μ₂ ν₂| ≤
        |grosDepth μ₁ ν₁ - grosDepth μ₂ ν₁| + |grosDepth μ₂ ν₁ - grosDepth μ₂ ν₂| :=
      abs_sub_le _ _ _
    _ ≤ dist μ₁ μ₂ + dist ν₁ ν₂ := add_le_add hgrp (abs_grosDepth_sub_le μ₂ ν₁ ν₂)

/-- Continuity of `ν ↦ grosDepth μ_grp ν`. -/
@[fun_prop]
theorem continuous_grosDepth {K : ℕ} [NeZero K] (μ_grp : Fin K → M) :
    Continuous (grosDepth μ_grp) :=
  (lipschitzWith_one_grosDepth μ_grp).continuous

/-- Joint continuity of `(μ_grp, ν) ↦ grosDepth μ_grp ν` on `(Fin K → M) × M`. -/
@[fun_prop]
theorem continuous_uncurry_grosDepth {K : ℕ} [NeZero K] :
    Continuous (Function.uncurry (grosDepth (M := M) (K := K))) := by
  rw [Metric.continuous_iff]
  intro ⟨μ₁, ν₁⟩ ε hε
  refine ⟨ε / 2, half_pos hε, fun ⟨μ₂, ν₂⟩ hdist ↦ ?_⟩
  have h1 : dist μ₂ μ₁ < ε / 2 := (le_max_left _ _).trans_lt hdist
  have h2 : dist ν₂ ν₁ < ε / 2 := (le_max_right _ _).trans_lt hdist
  have hbound := abs_grosDepth_sub_grosDepth_le μ₂ μ₁ ν₂ ν₁
  rw [Real.dist_eq]
  change |grosDepth μ₂ ν₂ - grosDepth μ₁ ν₁| < ε
  linarith

end GrosDepth

/-! ### 2. GROS Minimizers, Proper-Space Attainment, Selection, and Polish Counterexample -/

section MinimizersAndPolish

/-- Predicate asserting that `μ_star : M` is a global minimizer of `grosDepth μ_grp` on `M`. -/
def IsGrosMinimizer {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (μ_star : M) : Prop :=
  IsMinOn (grosDepth μ_grp) Set.univ μ_star

lemma isGrosMinimizer_def {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (μ_star : M) :
    IsGrosMinimizer μ_grp μ_star = IsMinOn (grosDepth μ_grp) Set.univ μ_star := rfl

@[simp, grind =]
lemma isGrosMinimizer_iff {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (μ_star : M) :
    IsGrosMinimizer μ_grp μ_star ↔ ∀ ν : M, grosDepth μ_grp μ_star ≤ grosDepth μ_grp ν :=
  isMinOn_univ_iff

/-- Canonical selector for the GROS estimator on a nonempty pseudometric space. -/
noncomputable def grosEstimator {M : Type*} [PseudoMetricSpace M] [Nonempty M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) : M := by
  classical
  exact if h : ∃ μ_star : M, IsGrosMinimizer μ_grp μ_star then h.choose else Classical.arbitrary M

lemma grosEstimator_def {M : Type*} [PseudoMetricSpace M] [Nonempty M] {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) :
    grosEstimator μ_grp =
      let _ := Classical.propDecidable (∃ μ_star : M, IsGrosMinimizer μ_grp μ_star)
      if h : ∃ μ_star : M, IsGrosMinimizer μ_grp μ_star then h.choose
      else Classical.arbitrary M := rfl

/-- Whenever `grosDepth μ_grp` attains its minimum on `M`, `grosEstimator μ_grp` is a GROS
minimizer. -/
theorem isGrosMinimizer_grosEstimator_of_exists {M : Type*} [PseudoMetricSpace M] [Nonempty M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} (h : ∃ μ_star : M, IsGrosMinimizer μ_grp μ_star) :
    IsGrosMinimizer μ_grp (grosEstimator μ_grp) := by
  classical
  have hdef : grosEstimator μ_grp =
      if h' : ∃ μ_star : M, IsGrosMinimizer μ_grp μ_star then h'.choose
      else Classical.arbitrary M := by
    rw [grosEstimator_def]
  rw [hdef]
  split_ifs
  exact Exists.choose_spec _

/-- **Attainment of GROS minimizers on proper pseudometric spaces**: if `[ProperSpace M]` (and
`0 < K` via `[NeZero K]`), then `grosDepth μ_grp` attains its global minimum on `M`. -/
theorem exists_isGrosMinimizer_of_properSpace {M : Type*} [PseudoMetricSpace M] [ProperSpace M]
    {K : ℕ} [NeZero K] (μ_grp : Fin K → M) :
    ∃ μ_star : M, IsGrosMinimizer μ_grp μ_star := by
  let x₀ : M := μ_grp ⟨0, NeZero.pos K⟩
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ dist (μ_grp j) x₀
  let R : ℝ := grosDepth μ_grp x₀ + D
  have hD_nonneg : 0 ≤ D :=
    dist_nonneg.trans
      (Finset.le_sup' (fun j ↦ dist (μ_grp j) x₀) (Finset.mem_univ ⟨0, NeZero.pos K⟩))
  have hx₀_mem : x₀ ∈ closedBall x₀ R :=
    mem_closedBall_self (add_nonneg (grosDepth_nonneg μ_grp x₀) hD_nonneg)
  obtain ⟨μ_star, -, hmin_ball⟩ :=
    (isCompact_closedBall x₀ R).exists_isMinOn ⟨x₀, hx₀_mem⟩
      (continuous_grosDepth μ_grp).continuousOn
  refine ⟨μ_star, (isGrosMinimizer_iff μ_grp μ_star).mpr fun ν ↦ ?_⟩
  by_cases hν : ν ∈ closedBall x₀ R
  · exact hmin_ball hν
  · rw [mem_closedBall, not_le] at hν
    have hx₀_le : grosDepth μ_grp μ_star ≤ grosDepth μ_grp x₀ := hmin_ball hx₀_mem
    obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp ν
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hdj : dist (μ_grp j) x₀ ≤ D :=
      Finset.le_sup' (fun i ↦ dist (μ_grp i) x₀) (Finset.mem_univ j)
    have htri : dist ν x₀ ≤ dist (μ_grp j) ν + dist (μ_grp j) x₀ := by
      rw [dist_comm (μ_grp j) ν]; exact dist_triangle ν (μ_grp j) x₀
    have hj_le := hle j hj
    exact hx₀_le.trans (by linarith)

/-- On any proper nonempty pseudometric space, `grosEstimator μ_grp` is a GROS minimizer. -/
theorem isGrosMinimizer_grosEstimator {M : Type*} [PseudoMetricSpace M] [ProperSpace M]
    [Nonempty M] {K : ℕ} [NeZero K] (μ_grp : Fin K → M) :
    IsGrosMinimizer μ_grp (grosEstimator μ_grp) :=
  isGrosMinimizer_grosEstimator_of_exists (exists_isGrosMinimizer_of_properSpace μ_grp)

/-- **Borel measurable selector of GROS minimizers on proper metric spaces**. -/
theorem exists_measurable_isGrosMinimizer (M : Type*) [MetricSpace M] [ProperSpace M]
    [MeasurableSpace M] [BorelSpace M] (K : ℕ) [NeZero K] :
    ∃ T : (Fin K → M) → M, Measurable T ∧ ∀ μ_grp, IsGrosMinimizer μ_grp (T μ_grp) := by
  have : SecondCountableTopology M := inferInstance
  have : CompleteSpace M := inferInstance
  have : PolishSpace M := ⟨⟩
  have : LocallyCompactSpace M := inferInstance
  have : SigmaCompactSpace M := inferInstance
  exact Continuous.exists_measurable_isMinOn
    (F := grosDepth (M := M) (K := K))
    continuous_uncurry_grosDepth
    exists_isGrosMinimizer_of_properSpace

/-- In `ℝ`, for `K = 2` and `μ_grp = ![a, b]`, the unique GROS minimizer is `(a + b) / 2`. -/
theorem isGrosMinimizer_fin_two_real_iff (a b μ_star : ℝ) :
    IsGrosMinimizer ![a, b] μ_star ↔ μ_star = (a + b) / 2 := by
  have hdepth : ∀ ν : ℝ, grosDepth ![a, b] ν = max |a - ν| |b - ν| := fun ν ↦ by
    refine eq_of_forall_ge_iff fun t ↦ ?_
    rw [grosDepth_le_iff, max_le_iff]
    constructor
    · rintro ⟨I, hI, hle⟩
      have hcard : I.card ≤ 2 := by simpa [Fintype.card_fin] using Finset.card_le_univ I
      have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simp; omega)
      subst hI_univ
      exact ⟨by simpa [Real.dist_eq] using hle 0 (Finset.mem_univ 0),
        by simpa [Real.dist_eq] using hle 1 (Finset.mem_univ 1)⟩
    · rintro ⟨ha, hb⟩
      refine ⟨Finset.univ, by decide, fun j _ ↦ ?_⟩
      fin_cases j <;> simpa [Real.dist_eq]
  rw [isGrosMinimizer_iff]
  simp_rw [hdepth]
  have hmid : max |a - (a + b) / 2| |b - (a + b) / 2| = |a - b| / 2 := by
    have h1 : a - (a + b) / 2 = (a - b) / 2 := by ring
    have h2 : b - (a + b) / 2 = -(a - b) / 2 := by ring
    have habs1 : |(a - b) / 2| = |a - b| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have habs2 : |-(a - b) / 2| = |a - b| / 2 := by rw [neg_div, abs_neg, habs1]
    rw [h1, h2, habs1, habs2, max_self]
  constructor
  · intro h
    have hle := h ((a + b) / 2)
    rw [hmid] at hle
    have ha : |a - μ_star| ≤ |a - b| / 2 := (le_max_left _ _).trans hle
    have hb : |b - μ_star| ≤ |a - b| / 2 := (le_max_right _ _).trans hle
    rw [abs_le] at ha hb
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at ha hb; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at ha hb; linarith
  · rintro rfl ν
    rw [hmid]
    have htri : |a - b| ≤ |a - ν| + |b - ν| := by
      calc
        |a - b| = |(a - ν) - (b - ν)| := by ring_nf
        _ ≤ |a - ν| + |b - ν| := abs_sub _ _
    have hmax1 : |a - ν| ≤ max |a - ν| |b - ν| := le_max_left _ _
    have hmax2 : |b - ν| ≤ max |a - ν| |b - ν| := le_max_right _ _
    linarith

/-- Explicit evaluation of `grosEstimator ![a, b]` on `ℝ`. -/
theorem grosEstimator_fin_two_real (a b : ℝ) :
    grosEstimator ![a, b] = (a + b) / 2 :=
  (isGrosMinimizer_fin_two_real_iff a b (grosEstimator ![a, b])).mp
    (isGrosMinimizer_grosEstimator ![a, b])

/-- Anchor vector `2 • e₀` in `lp (fun _ : ℕ ↦ ℝ) 2` for the Polish non-attainment example. -/
noncomputable def polishAnchorPos : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (2 : ℝ)

/-- Anchor vector `-2 • e₀` in `lp (fun _ : ℕ ↦ ℝ) 2` for the Polish non-attainment example. -/
noncomputable def polishAnchorNeg : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (-2 : ℝ)

/-- Anchor vector `6 • e₀` in `lp (fun _ : ℕ ↦ ℝ) 2` for the Polish non-attainment example. -/
noncomputable def polishAnchorFar : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (6 : ℝ)

/-- Orthogonal sequence `(1 + 1 / (m + 1)) • e_{m + 1}` in `lp (fun _ : ℕ ↦ ℝ) 2`. -/
noncomputable def polishEscapeSeq (m : ℕ) : lp (fun _ : ℕ ↦ ℝ) 2 :=
  lp.single 2 (m + 1) (1 + 1 / ((m : ℝ) + 1))

/-- Underlying closed subset of `ℓ²(ℕ)` (`lp (fun _ : ℕ ↦ ℝ) 2`) used to witness non-attainment of
GROS minimizers on non-locally-compact Polish metric spaces. -/
noncomputable def polishNoMinimizerSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {polishAnchorPos, polishAnchorNeg, polishAnchorFar} ∪ Set.range polishEscapeSeq

/-- Closedness-preserving subtype carrier in `lp (fun _ : ℕ ↦ ℝ) 2` whose induced metric is
complete, separable, and Polish, yet admits `3`-group configurations with no GROS minimizer. -/
abbrev PolishNoMinimizerCarrier : Type := ↥polishNoMinimizerSet

private lemma norm_sub_single_same (i : ℕ) (a b : ℝ) :
    ‖(lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 i b‖ = |a - b| := by
  have hsub :
      (lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 i b =
        ∑ k ∈ ({i} : Finset ℕ), lp.single (E := fun _ : ℕ ↦ ℝ) 2 k (a - b) := by
    rw [Finset.sum_singleton, lp.single_sub]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) hp (fun _ ↦ a - b) ({i} : Finset ℕ)
  rw [← hsub] at hpow
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htoReal, Real.rpow_two, Finset.sum_singleton, Real.rpow_two, Real.norm_eq_abs] at hpow
  have heq : ‖(lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 i b‖ ^ 2 = |a - b| ^ 2 := by
    linarith [hpow]
  nlinarith [norm_nonneg ((lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 i b),
    abs_nonneg (a - b)]

private lemma norm_sub_single_ne {i j : ℕ} (hij : i ≠ j) (a b : ℝ) :
    ‖(lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 j b‖ =
      Real.sqrt (a ^ 2 + b ^ 2) := by
  have hsum :
      (lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 j b =
        ∑ k ∈ ({i, j} : Finset ℕ),
          lp.single 2 k (if k = i then a else -b) := by
    rw [Finset.sum_pair hij]
    ext k
    simp only [lp.coeFn_single, lp.coeFn_add, Pi.add_apply, Pi.single_apply, sub_eq_add_neg]
    by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all [hij.symm]
  have hp : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hpow := lp.norm_sum_single (E := fun _ : ℕ ↦ ℝ) hp
    (fun k ↦ if k = i then a else -b) ({i, j} : Finset ℕ)
  rw [← hsum] at hpow
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htoReal, Real.rpow_two, Finset.sum_pair hij] at hpow
  have hite_i : (if i = i then a else -b) = a := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hite_j : (if j = i then a else -b) = -b :=
    ite_eq_right_iff.mpr fun hji ↦ (hij hji.symm).elim
  rw [hite_i, hite_j, Real.norm_eq_abs, Real.norm_eq_abs] at hpow
  have hpow' : ‖(lp.single 2 i a : lp (fun _ : ℕ ↦ ℝ) 2) - lp.single 2 j b‖ ^ 2 =
      a ^ 2 + b ^ 2 := by
    have hsq : |a| ^ (2 : ℝ) + |-b| ^ (2 : ℝ) = a ^ 2 + b ^ 2 := by simp [sq_abs]
    linarith [hpow]
  rw [← Real.sqrt_sq (norm_nonneg _), hpow']

private lemma dist_ge_one_of_mem_polishNoMinimizerSet {x y : lp (fun _ : ℕ ↦ ℝ) 2}
    (hx : x ∈ polishNoMinimizerSet) (hy : y ∈ polishNoMinimizerSet) (hxy : x ≠ y) :
    1 ≤ dist x y := by
  rw [polishNoMinimizerSet, Set.mem_union] at hx hy
  rw [dist_eq_norm]
  rcases hx with (rfl | rfl | rfl) | ⟨m, rfl⟩ <;>
    rcases hy with (rfl | rfl | rfl) | ⟨n, rfl⟩
  · exact (hxy rfl).elim
  · rw [polishAnchorPos, polishAnchorNeg, norm_sub_single_same]; norm_num
  · rw [polishAnchorPos, polishAnchorFar, norm_sub_single_same]; norm_num
  · rw [polishAnchorPos, polishEscapeSeq, norm_sub_single_ne (by omega)]
    exact Real.le_sqrt_of_sq_le (by
      have hsq : (0 : ℝ) ≤ (1 + 1 / ((n : ℝ) + 1)) ^ 2 := sq_nonneg _; linarith)
  · rw [polishAnchorNeg, polishAnchorPos, norm_sub_single_same]; norm_num
  · exact (hxy rfl).elim
  · rw [polishAnchorNeg, polishAnchorFar, norm_sub_single_same]; norm_num
  · rw [polishAnchorNeg, polishEscapeSeq, norm_sub_single_ne (by omega)]
    exact Real.le_sqrt_of_sq_le (by
      have hsq : (0 : ℝ) ≤ (1 + 1 / ((n : ℝ) + 1)) ^ 2 := sq_nonneg _; linarith)
  · rw [polishAnchorFar, polishAnchorPos, norm_sub_single_same]; norm_num
  · rw [polishAnchorFar, polishAnchorNeg, norm_sub_single_same]; norm_num
  · exact (hxy rfl).elim
  · rw [polishAnchorFar, polishEscapeSeq, norm_sub_single_ne (by omega)]
    exact Real.le_sqrt_of_sq_le (by
      have hsq : (0 : ℝ) ≤ (1 + 1 / ((n : ℝ) + 1)) ^ 2 := sq_nonneg _; linarith)
  · rw [polishEscapeSeq, polishAnchorPos, norm_sub_single_ne (by omega)]
    exact Real.le_sqrt_of_sq_le (by
      have hsq : (0 : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) ^ 2 := sq_nonneg _; linarith)
  · rw [polishEscapeSeq, polishAnchorNeg, norm_sub_single_ne (by omega)]
    exact Real.le_sqrt_of_sq_le (by
      have hsq : (0 : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) ^ 2 := sq_nonneg _; linarith)
  · rw [polishEscapeSeq, polishAnchorFar, norm_sub_single_ne (by omega)]
    exact Real.le_sqrt_of_sq_le (by
      have hsq : (0 : ℝ) ≤ (1 + 1 / ((m : ℝ) + 1)) ^ 2 := sq_nonneg _; linarith)
  · by_cases hmn : m = n
    · subst hmn; exact (hxy rfl).elim
    · rw [polishEscapeSeq, polishEscapeSeq, norm_sub_single_ne (by omega)]
      have hm1 : 1 ≤ 1 + 1 / ((m : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
      have hn1 : 1 ≤ 1 + 1 / ((n : ℝ) + 1) := le_add_of_nonneg_right (by positivity)
      exact Real.le_sqrt_of_sq_le (by nlinarith)

private lemma isClosed_polishNoMinimizerSet : IsClosed polishNoMinimizerSet := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (1 / 2) (by norm_num)
  have hconst : ∀ k ≥ N, u k = u N := fun k hk ↦ by
    by_contra hne
    have hge := dist_ge_one_of_mem_polishNoMinimizerSet (hu k) (hu N) hne
    have hlt := hN k hk N le_rfl
    linarith
  have heq : x = u N := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ (hconst k hk).symm⟩))
  rw [heq]
  exact hu N

instance instCompleteSpacePolishNoMinimizerCarrier : CompleteSpace PolishNoMinimizerCarrier :=
  isClosed_polishNoMinimizerSet.completeSpace_coe

instance instSeparableSpacePolishNoMinimizerCarrier : SeparableSpace PolishNoMinimizerCarrier := by
  have hcount : polishNoMinimizerSet.Countable := by
    rw [polishNoMinimizerSet]
    exact (((Set.countable_singleton _).insert _).insert _).union (Set.countable_range _)
  have : Countable PolishNoMinimizerCarrier := hcount.to_subtype
  infer_instance

instance instPolishSpacePolishNoMinimizerCarrier : PolishSpace PolishNoMinimizerCarrier :=
  inferInstance

/-- **Polish non-attainment counterexample (Erratum 1)**: `PolishNoMinimizerCarrier` is a
nonempty complete separable metric space (`MetricSpace`, `CompleteSpace`, `SeparableSpace`,
`PolishSpace`) admitting `3` distinct points `μ_grp : Fin 3 → PolishNoMinimizerCarrier` with no
GROS minimizer. -/
theorem exists_polishSpace_not_exists_isGrosMinimizer :
    Nonempty PolishNoMinimizerCarrier ∧
      CompleteSpace PolishNoMinimizerCarrier ∧
      SeparableSpace PolishNoMinimizerCarrier ∧
      PolishSpace PolishNoMinimizerCarrier ∧
      ∃ μ_grp : Fin 3 → PolishNoMinimizerCarrier,
        Function.Injective μ_grp ∧ ¬ ∃ μ_star : PolishNoMinimizerCarrier,
          IsGrosMinimizer μ_grp μ_star := by
  let aPos : PolishNoMinimizerCarrier :=
    ⟨polishAnchorPos, by rw [polishNoMinimizerSet]; exact Or.inl (by simp)⟩
  let aNeg : PolishNoMinimizerCarrier :=
    ⟨polishAnchorNeg, by rw [polishNoMinimizerSet]; exact Or.inl (by simp)⟩
  let aFar : PolishNoMinimizerCarrier :=
    ⟨polishAnchorFar, by rw [polishNoMinimizerSet]; exact Or.inl (by simp)⟩
  let w : ℕ → PolishNoMinimizerCarrier := fun m ↦
    ⟨polishEscapeSeq m, by rw [polishNoMinimizerSet]; exact Or.inr ⟨m, rfl⟩⟩
  let μ_grp : Fin 3 → PolishNoMinimizerCarrier := ![aPos, aNeg, aFar]
  have hinj : Function.Injective μ_grp := by
    intro i j hij
    have hval := congrArg (fun z : PolishNoMinimizerCarrier ↦ (z.1 : ℕ → ℝ) 0) hij
    fin_cases i <;> fin_cases j <;>
      simp [μ_grp, aPos, aNeg, aFar, polishAnchorPos, polishAnchorNeg, polishAnchorFar]
        at hval ⊢ <;>
      norm_num at hval
  have hdepth_w : ∀ m : ℕ,
      grosDepth μ_grp (w m) = Real.sqrt (4 + (1 + 1 / ((m : ℝ) + 1)) ^ 2) := fun m ↦ by
    have hd0 : dist (μ_grp 0) (w m) = Real.sqrt (4 + (1 + 1 / ((m : ℝ) + 1)) ^ 2) := by
      change dist polishAnchorPos (polishEscapeSeq m) = _
      rw [dist_eq_norm, polishAnchorPos, polishEscapeSeq, norm_sub_single_ne (by omega)]
      ring_nf
    have hd1 : dist (μ_grp 1) (w m) = Real.sqrt (4 + (1 + 1 / ((m : ℝ) + 1)) ^ 2) := by
      change dist polishAnchorNeg (polishEscapeSeq m) = _
      rw [dist_eq_norm, polishAnchorNeg, polishEscapeSeq, norm_sub_single_ne (by omega)]
      ring_nf
    refine le_antisymm ?_ ?_
    · rw [grosDepth_le_iff]
      refine ⟨{0, 1}, by decide, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj1
      · exact hd0.le
      · rw [Finset.mem_singleton.mp hj1]; exact hd1.le
    · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp (w m)
      by_cases h0 : (0 : Fin 3) ∈ I
      · exact hd0.symm.le.trans (hle 0 h0)
      · have h1 : (1 : Fin 3) ∈ I := by
          by_contra h1
          have hsub : I ⊆ {2} := fun j hj ↦ by
            fin_cases j
            · exact (h0 hj).elim
            · exact (h1 hj).elim
            · simp
          have hcard := Finset.card_le_card hsub; simp at hcard; omega
        exact hd1.symm.le.trans (hle 1 h1)
  have hdepth_anchor : ∀ ν : PolishNoMinimizerCarrier,
      ν = aPos ∨ ν = aNeg ∨ ν = aFar → 4 ≤ grosDepth μ_grp ν := by
    intro ν hν
    obtain ⟨I, hI, hle⟩ := exists_finset_of_grosDepth μ_grp ν
    have hcard : 2 ≤ I.card := by omega
    rcases hν with rfl | rfl | rfl
    · have hex : ∃ j ∈ I, j ≠ (0 : Fin 3) := by
        by_contra hall; push Not at hall
        have hc := Finset.card_le_card (fun j hj ↦ Finset.mem_singleton.mpr (hall j hj))
        simp at hc; omega
      obtain ⟨j, hjI, hj0⟩ := hex
      have hdj : 4 ≤ dist (μ_grp j) aPos := by
        fin_cases j
        · exact (hj0 rfl).elim
        · change 4 ≤ dist polishAnchorNeg polishAnchorPos
          rw [dist_eq_norm, polishAnchorNeg, polishAnchorPos, norm_sub_single_same]; norm_num
        · change 4 ≤ dist polishAnchorFar polishAnchorPos
          rw [dist_eq_norm, polishAnchorFar, polishAnchorPos, norm_sub_single_same]; norm_num
      exact hdj.trans (hle j hjI)
    · have hex : ∃ j ∈ I, j ≠ (1 : Fin 3) := by
        by_contra hall; push Not at hall
        have hc := Finset.card_le_card (fun j hj ↦ Finset.mem_singleton.mpr (hall j hj))
        simp at hc; omega
      obtain ⟨j, hjI, hj1⟩ := hex
      have hdj : 4 ≤ dist (μ_grp j) aNeg := by
        fin_cases j
        · change 4 ≤ dist polishAnchorPos polishAnchorNeg
          rw [dist_eq_norm, polishAnchorPos, polishAnchorNeg, norm_sub_single_same]; norm_num
        · exact (hj1 rfl).elim
        · change 4 ≤ dist polishAnchorFar polishAnchorNeg
          rw [dist_eq_norm, polishAnchorFar, polishAnchorNeg, norm_sub_single_same]; norm_num
      exact hdj.trans (hle j hjI)
    · have hex : ∃ j ∈ I, j ≠ (2 : Fin 3) := by
        by_contra hall; push Not at hall
        have hc := Finset.card_le_card (fun j hj ↦ Finset.mem_singleton.mpr (hall j hj))
        simp at hc; omega
      obtain ⟨j, hjI, hj2⟩ := hex
      have hdj : 4 ≤ dist (μ_grp j) aFar := by
        fin_cases j
        · change 4 ≤ dist polishAnchorPos polishAnchorFar
          rw [dist_eq_norm, polishAnchorPos, polishAnchorFar, norm_sub_single_same]; norm_num
        · change 4 ≤ dist polishAnchorNeg polishAnchorFar
          rw [dist_eq_norm, polishAnchorNeg, polishAnchorFar, norm_sub_single_same]; norm_num
        · exact (hj2 rfl).elim
      exact hdj.trans (hle j hjI)
  refine ⟨⟨aPos⟩, inferInstance, inferInstance, inferInstance, μ_grp, hinj, ?_⟩
  rintro ⟨μ_star, hmin⟩
  rw [isGrosMinimizer_iff] at hmin
  have hmem : (μ_star : lp (fun _ : ℕ ↦ ℝ) 2) ∈
      {polishAnchorPos, polishAnchorNeg, polishAnchorFar} ∪ Set.range polishEscapeSeq := μ_star.2
  have hlt0 : Real.sqrt (4 + (1 + 1 / ((0 : ℝ) + 1)) ^ 2) < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rcases hmem with (hpos | hneg | hfar) | ⟨m, hm⟩
  · have hge := hdepth_anchor μ_star (Or.inl (Subtype.ext hpos))
    have hle := hmin (w 0); rw [hdepth_w 0] at hle; linarith
  · have hge := hdepth_anchor μ_star (Or.inr (Or.inl (Subtype.ext hneg)))
    have hle := hmin (w 0); rw [hdepth_w 0] at hle; linarith
  · have hge := hdepth_anchor μ_star (Or.inr (Or.inr (Subtype.ext hfar)))
    have hle := hmin (w 0); rw [hdepth_w 0] at hle; linarith
  · have hμ_eq : μ_star = w m := Subtype.ext hm.symm
    subst hμ_eq
    have hle := hmin (w (m + 1))
    rw [hdepth_w m, hdepth_w (m + 1)] at hle
    have hdiv : 1 / (((m + 1 : ℕ) : ℝ) + 1) < 1 / ((m : ℝ) + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast; linarith
    have hpos1 : 0 < 1 + 1 / (((m + 1 : ℕ) : ℝ) + 1) := by positivity
    have hsq : (1 + 1 / (((m + 1 : ℕ) : ℝ) + 1)) ^ 2 < (1 + 1 / ((m : ℝ) + 1)) ^ 2 := by
      nlinarith
    have hlt := Real.sqrt_lt_sqrt (by positivity) (by linarith :
      4 + (1 + 1 / (((m + 1 : ℕ) : ℝ) + 1)) ^ 2 < 4 + (1 + 1 / ((m : ℝ) + 1)) ^ 2)
    linarith

end MinimizersAndPolish

/-! ### 4. Deterministic Majority Lemma -/

section DeterministicMajority

/-- **Deterministic majority lemma for GROS**: in any pseudometric space `M`, if strictly more
than `K / 2` group estimators lie within distance `t` of `η`, then every global GROS minimizer
`μ_star` satisfies `dist μ_star η ≤ 2 * t`. -/
theorem dist_le_two_mul_of_isGrosMinimizer {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K]
    {μ_grp : Fin K → M} {μ_star η : M} {t : ℝ} {I : Finset (Fin K)}
    (hmin : IsGrosMinimizer μ_grp μ_star) (hI : K / 2 < I.card)
    (ht : ∀ j ∈ I, dist (μ_grp j) η ≤ t) :
    dist μ_star η ≤ 2 * t := by
  have hη : grosDepth μ_grp η ≤ t := (grosDepth_le_iff μ_grp η t).mpr ⟨I, hI, ht⟩
  have hstar : grosDepth μ_grp μ_star ≤ t := ((isGrosMinimizer_iff μ_grp μ_star).mp hmin η).trans hη
  obtain ⟨I₀, hI₀, ht₀⟩ := (grosDepth_le_iff μ_grp μ_star t).mp hstar
  have hunion : (I ∪ I₀).card ≤ K := by simpa [Fintype.card_fin] using Finset.card_le_univ (I ∪ I₀)
  have hinter_pos : 0 < (I ∩ I₀).card := by
    have hcard := Finset.card_union_add_card_inter I I₀; omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hinter_pos
  rcases Finset.mem_inter.mp hj with ⟨hjI, hjI₀⟩
  calc
    dist μ_star η ≤ dist μ_star (μ_grp j) + dist (μ_grp j) η := dist_triangle _ _ _
    _ = dist (μ_grp j) μ_star + dist (μ_grp j) η := by rw [dist_comm μ_star (μ_grp j)]
    _ ≤ t + t := add_le_add (ht₀ j hjI₀) (ht j hjI)
    _ = 2 * t := by ring

/-- Contrapositive exceedance counting form of `dist_le_two_mul_of_isGrosMinimizer`. -/
theorem half_succ_le_card_gt_of_lt_dist_isGrosMinimizer {M : Type*} [PseudoMetricSpace M]
    {K : ℕ} [NeZero K] {μ_grp : Fin K → M} {μ_star η : M} {t : ℝ}
    (hmin : IsGrosMinimizer μ_grp μ_star) (hgt : 2 * t < dist μ_star η) :
    (K + 1) / 2 ≤ (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) η).card := by
  have hgood_le : (Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) η ≤ t).card ≤ K / 2 := by
    by_contra hmaj; push Not at hmaj
    have := dist_le_two_mul_of_isGrosMinimizer hmin hmaj (fun j hj ↦ (Finset.mem_filter.mp hj).2)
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

end DeterministicMajority

/-! ### 5. Donoho Finite-Sample Breakdown Point on Partitioned Samples -/

section BreakdownPoint

/-- Number of replaced sample coordinates between two indexed datasets `x y : Fin n → 𝒳`. -/
def corruptedSampleCount {𝒳 : Type*} [DecidableEq 𝒳] {n : ℕ} (x y : Fin n → 𝒳) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ y i ≠ x i).card

lemma corruptedSampleCount_def {𝒳 : Type*} [DecidableEq 𝒳] {n : ℕ} (x y : Fin n → 𝒳) :
    corruptedSampleCount x y = (Finset.univ.filter fun i : Fin n ↦ y i ≠ x i).card := rfl

/-- Donoho's non-breakdown predicate at dataset `x : Fin n → 𝒳` under at most `p` coordinate
replacements, with respect to a boundary/forbidden set `B : Set Θ` (take `B = ∅` when `∂Θ = ∅`). -/
def IsBreakdownSafe {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) (p : ℕ) : Prop := by
  classical
  exact Bornology.IsBounded
      {θ_hat y | (y : Fin n → 𝒳) (_ : (Finset.univ.filter fun i ↦ y i ≠ x i).card ≤ p)} ∧
    (B.Nonempty → ∃ ε > 0, ∀ y : Fin n → 𝒳,
      (Finset.univ.filter fun i ↦ y i ≠ x i).card ≤ p → ∀ b ∈ B, ε ≤ dist (θ_hat y) b)

@[simp, grind =]
lemma isBreakdownSafe_empty_iff {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (x : Fin n → 𝒳) (p : ℕ) :
    IsBreakdownSafe θ_hat ∅ x p ↔
      let _ := Classical.typeDecidableEq 𝒳
      Bornology.IsBounded
        {θ_hat y | (y : Fin n → 𝒳) (_ : (Finset.univ.filter fun i ↦ y i ≠ x i).card ≤ p)} := by
  classical
  simp [IsBreakdownSafe]

theorem IsBreakdownSafe.mono {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    {θ_hat : (Fin n → 𝒳) → Θ} {B : Set Θ} {x : Fin n → 𝒳} {p q : ℕ}
    (hpq : p ≤ q) (hq : IsBreakdownSafe θ_hat B x q) : IsBreakdownSafe θ_hat B x p := by
  classical
  rcases hq with ⟨hbdd, hB⟩
  refine ⟨hbdd.subset ?_, fun hne ↦ ?_⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy.trans hpq, rfl⟩
  · obtain ⟨ε, hε, hsep⟩ := hB hne
    exact ⟨ε, hε, fun y hy b hb ↦ hsep y (hy.trans hpq) b hb⟩

/-- Literal maximum-safe replacement count `p* = sup {p ≤ n | IsBreakdownSafe θ_hat B x p}` from
Definition 1. -/
noncomputable def donohoMaxSafeCount {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) : ℕ :=
  let _ := Classical.decPred fun p ↦ IsBreakdownSafe θ_hat B x p
  ((Finset.range (n + 1)).filter fun p ↦ IsBreakdownSafe θ_hat B x p).sup id

lemma donohoMaxSafeCount_def {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) :
    donohoMaxSafeCount θ_hat B x =
      let _ := Classical.decPred fun p ↦ IsBreakdownSafe θ_hat B x p
      ((Finset.range (n + 1)).filter fun p ↦ IsBreakdownSafe θ_hat B x p).sup id := rfl

/-- Literal maximum-safe finite-sample breakdown point `p* / n` from Definition 1. -/
noncomputable def donohoMaxSafePoint {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) : ℝ :=
  (donohoMaxSafeCount θ_hat B x : ℝ) / (n : ℝ)

lemma donohoMaxSafePoint_def {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) :
    donohoMaxSafePoint θ_hat B x = (donohoMaxSafeCount θ_hat B x : ℝ) / (n : ℝ) := rfl

/-- Minimum-corrupting replacement count `min {m ≤ n | ¬ IsBreakdownSafe θ_hat B x m}`. -/
noncomputable def donohoMinCorruptCount {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) : ℕ :=
  sInf {m : ℕ | m ≤ n ∧ ¬ IsBreakdownSafe θ_hat B x m}

lemma donohoMinCorruptCount_def {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) :
    donohoMinCorruptCount θ_hat B x =
      sInf {m : ℕ | m ≤ n ∧ ¬ IsBreakdownSafe θ_hat B x m} := rfl

/-- Minimum-corrupting finite-sample breakdown point `donohoMinCorruptCount / n`. -/
noncomputable def donohoMinCorruptPoint {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) : ℝ :=
  (donohoMinCorruptCount θ_hat B x : ℝ) / (n : ℝ)

lemma donohoMinCorruptPoint_def {𝒳 Θ : Type*} [PseudoMetricSpace Θ] {n : ℕ}
    (θ_hat : (Fin n → 𝒳) → Θ) (B : Set Θ) (x : Fin n → 𝒳) :
    donohoMinCorruptPoint θ_hat B x = (donohoMinCorruptCount θ_hat B x : ℝ) / (n : ℝ) := rfl

/-- The `j`-th disjoint block of size `ℓ` extracted from `x : Fin (K * ℓ) → 𝒳`. -/
def sampleBlock {𝒳 : Type*} {K ℓ : ℕ} (x : Fin (K * ℓ) → 𝒳) (j : Fin K) : Fin ℓ → 𝒳 :=
  fun r ↦ x (finProdFinEquiv (j, r))

@[simp, grind =]
lemma sampleBlock_apply {𝒳 : Type*} {K ℓ : ℕ} (x : Fin (K * ℓ) → 𝒳) (j : Fin K) (r : Fin ℓ) :
    sampleBlock x j r = x (finProdFinEquiv (j, r)) := rfl

/-- Partitioned GROS estimator combining a base estimator `est : (Fin ℓ → 𝒳) → M` across `K`
disjoint blocks of `x : Fin (K * ℓ) → 𝒳`. -/
noncomputable def blockPartitionEstimator {𝒳 M : Type*} [PseudoMetricSpace M] [Nonempty M]
    {K ℓ : ℕ} [NeZero K] (est : (Fin ℓ → 𝒳) → M) (x : Fin (K * ℓ) → 𝒳) : M :=
  grosEstimator (fun j ↦ est (sampleBlock x j))

@[simp, grind =]
lemma blockPartitionEstimator_apply {𝒳 M : Type*} [PseudoMetricSpace M] [Nonempty M]
    {K ℓ : ℕ} [NeZero K] (est : (Fin ℓ → 𝒳) → M) (x : Fin (K * ℓ) → 𝒳) :
    blockPartitionEstimator est x = grosEstimator (fun j ↦ est (sampleBlock x j)) := rfl

/-- Deterministic corruption stability on partitioned samples for fewer than `(K + 1) / 2`
corrupted sample points. -/
theorem dist_le_two_mul_sup_of_corrupted_lt_half_succ {𝒳 M : Type*} [PseudoMetricSpace M]
    {K ℓ : ℕ} [NeZero K] (est : (Fin ℓ → 𝒳) → M) (x y : Fin (K * ℓ) → 𝒳) {μ_star : M} (η : M)
    (hmin : IsGrosMinimizer (fun j ↦ est (sampleBlock y j)) μ_star)
    (hcorr :
      let _ := Classical.typeDecidableEq 𝒳
      (Finset.univ.filter fun i : Fin (K * ℓ) ↦ y i ≠ x i).card < (K + 1) / 2) :
    dist μ_star η ≤
      2 * Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin K ↦ dist (est (sampleBlock x j)) η) := by
  classical
  let touchedBlocks : Finset (Fin K) :=
    (Finset.univ.filter fun i ↦ y i ≠ x i).image fun i ↦ (finProdFinEquiv.symm i).1
  have htouched_card : touchedBlocks.card < (K + 1) / 2 :=
    (Finset.card_image_le).trans_lt hcorr
  let cleanBlocks : Finset (Fin K) := Finset.univ \ touchedBlocks
  have hclean_card : K / 2 < cleanBlocks.card := by
    have hcard : cleanBlocks.card + touchedBlocks.card = K := by
      simpa [cleanBlocks, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ touchedBlocks)
    omega
  have hclean_eq : ∀ j ∈ cleanBlocks, sampleBlock y j = sampleBlock x j := by
    intro j hj
    ext r
    by_contra hne
    exact (Finset.mem_sdiff.mp hj).2 <|
      Finset.mem_image.mpr ⟨finProdFinEquiv (j, r),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, by simp⟩
  refine dist_le_two_mul_of_isGrosMinimizer hmin hclean_card fun j hj ↦ ?_
  rw [hclean_eq j hj]
  exact Finset.le_sup' (fun i : Fin K ↦ dist (est (sampleBlock x i)) η) (Finset.mem_univ j)

/-- **Universal breakdown safety below `⌈K / 2⌉`**: on any proper nonempty pseudometric space `M`
without boundary, `blockPartitionEstimator est` is breakdown-safe for every `p < (K + 1) / 2`. -/
theorem isBreakdownSafe_blockPartitionEstimator {𝒳 M : Type*} [PseudoMetricSpace M]
    [ProperSpace M] [Nonempty M] {K ℓ : ℕ} [NeZero K] (est : (Fin ℓ → 𝒳) → M)
    (x : Fin (K * ℓ) → 𝒳) {p : ℕ} (hp : p < (K + 1) / 2) :
    IsBreakdownSafe (blockPartitionEstimator est) ∅ x p := by
  classical
  rw [isBreakdownSafe_empty_iff]
  let η : M := est (sampleBlock x ⟨0, NeZero.pos K⟩)
  let R : ℝ :=
    2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ dist (est (sampleBlock x j)) η)
  refine (Metric.isBounded_closedBall (x := η) (r := R)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_closedBall, blockPartitionEstimator_apply]
  exact dist_le_two_mul_sup_of_corrupted_lt_half_succ est x y η
    (isGrosMinimizer_grosEstimator _) (hy.trans_lt hp)

/-- **Sharpness at `m = (K + 1) / 2 = ⌈K / 2⌉` on real block sample means**: for `K, ℓ ≥ 1`,
corrupting `(K + 1) / 2` sample coordinates drives `blockPartitionEstimator sampleMean` outside
every closed ball in `ℝ`. -/
theorem not_isBreakdownSafe_blockSampleMean_half_succ {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    (x : Fin (K * ℓ) → ℝ) :
    ¬ IsBreakdownSafe (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ))
        ∅ x ((K + 1) / 2) := by
  classical
  rw [isBreakdownSafe_empty_iff, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  push Not
  intro R
  let m : ℕ := (K + 1) / 2
  have hm_le_K : m ≤ K := by have := NeZero.pos K; omega
  have hℓ_pos : 0 < ℓ := NeZero.pos ℓ
  let X_bound : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty fun j : Fin K ↦
      |ProbabilityTheory.sampleMean (sampleBlock x j)|
  let targetMean : ℝ := 2 * max R 0 + 2 * X_bound + 4
  let y : Fin (K * ℓ) → ℝ := fun i ↦
    let p := finProdFinEquiv.symm i
    if (p.1 : ℕ) < m ∧ (p.2 : ℕ) = 0 then
      x i + (ℓ : ℝ) * (targetMean - ProbabilityTheory.sampleMean (sampleBlock x p.1))
    else x i
  have hy_card : (Finset.univ.filter fun i : Fin (K * ℓ) ↦ y i ≠ x i).card ≤ m := by
    let modSet : Finset (Fin (K * ℓ)) :=
      ((Finset.univ : Finset (Fin K)).filter fun j : Fin K ↦ (j : ℕ) < m).image fun j ↦
        finProdFinEquiv (j, ⟨0, hℓ_pos⟩)
    have hsub : (Finset.univ.filter fun i : Fin (K * ℓ) ↦ y i ≠ x i) ⊆ modSet := by
      intro i hi
      have hne : y i ≠ x i := (Finset.mem_filter.mp hi).2
      dsimp only [y] at hne
      split_ifs at hne with hcond
      · rcases hcond with ⟨hj_lt, hr0⟩
        refine Finset.mem_image.mpr ⟨(finProdFinEquiv.symm i).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_lt⟩, ?_⟩
        have hr_eq : (finProdFinEquiv.symm i).2 = ⟨0, hℓ_pos⟩ := Fin.ext hr0
        rw [← hr_eq, Prod.eta, Equiv.apply_symm_apply]
      · exact absurd rfl hne
    have hbij :
        ((Finset.univ : Finset (Fin K)).filter fun j : Fin K ↦ (j : ℕ) < m).card = m := by
      refine Finset.card_bij (fun (j : Fin K) _ ↦ (j : ℕ))
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
        (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_) |>.trans (Finset.card_range m)
      have hk_lt : k < m := Finset.mem_range.mp hk
      exact ⟨⟨k, hk_lt.trans_le hm_le_K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hbij.le)
  have hblock_corrupt : ∀ j : Fin K, (j : ℕ) < m →
      ProbabilityTheory.sampleMean (sampleBlock y j) = targetMean := by
    intro j hj
    have hsum : ∑ r : Fin ℓ, sampleBlock y j r =
        (∑ r : Fin ℓ, sampleBlock x j r) +
          (ℓ : ℝ) * (targetMean - ProbabilityTheory.sampleMean (sampleBlock x j)) := by
      have hpt : ∀ r : Fin ℓ, sampleBlock y j r =
          sampleBlock x j r +
            if r = ⟨0, hℓ_pos⟩ then
              (ℓ : ℝ) * (targetMean - ProbabilityTheory.sampleMean (sampleBlock x j))
            else 0 := by
        intro r
        simp only [sampleBlock_apply, y, Equiv.symm_apply_apply]
        split_ifs with h1 h2 h3
        · rfl
        · exact absurd (Fin.ext h1.2) h2
        · exact absurd ⟨hj, congrArg Fin.val h3⟩ h1
        · ring
      simp_rw [hpt, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_ite_eq' (Finset.univ : Finset (Fin ℓ)) ⟨0, hℓ_pos⟩]
      simp [Finset.mem_univ]
    have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne ℓ)
    rw [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, hsum,
      ProbabilityTheory.sampleMean_apply, Fintype.card_fin]
    field_simp [hℓ_ne]; ring
  have hblock_clean : ∀ j : Fin K, ¬ (j : ℕ) < m →
      sampleBlock y j = sampleBlock x j := fun j hj ↦ by
    ext r; simp only [sampleBlock_apply, y, Equiv.symm_apply_apply]
    exact ite_eq_right_iff.mpr fun h ↦ (hj h.1).elim
  let μ_y : Fin K → ℝ := fun j ↦ ProbabilityTheory.sampleMean (sampleBlock y j)
  let μ_star : ℝ := blockPartitionEstimator ProbabilityTheory.sampleMean y
  have hX_nonneg : 0 ≤ X_bound :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun j : Fin K ↦ |ProbabilityTheory.sampleMean (sampleBlock x j)|)
        (Finset.mem_univ ⟨0, NeZero.pos K⟩))
  have hdepth_cand : grosDepth μ_y (targetMean / 2) ≤ targetMean / 2 + X_bound := by
    rw [grosDepth_le_iff]
    refine ⟨Finset.univ, by have := NeZero.pos K; simp; omega, fun j _ ↦ ?_⟩
    rw [Real.dist_eq]
    by_cases hj : (j : ℕ) < m
    · have hval : μ_y j = targetMean := hblock_corrupt j hj
      have hpos : 0 ≤ targetMean / 2 := by positivity
      rw [hval, abs_le]; constructor <;> linarith
    · have hval : μ_y j = ProbabilityTheory.sampleMean (sampleBlock x j) := by
        dsimp only [μ_y]; rw [hblock_clean j hj]
      have hjX : |ProbabilityTheory.sampleMean (sampleBlock x j)| ≤ X_bound :=
        Finset.le_sup' (fun i : Fin K ↦ |ProbabilityTheory.sampleMean (sampleBlock x i)|)
          (Finset.mem_univ j)
      rw [abs_le] at hjX
      rw [hval, abs_le]
      have hpos : 0 ≤ targetMean / 2 := by positivity
      constructor <;> linarith
  obtain ⟨I₀, hI₀, hle₀⟩ := exists_finset_of_grosDepth μ_y μ_star
  have hex_corrupt : ∃ j ∈ I₀, (j : ℕ) < m := by
    by_contra hall; push Not at hall
    let cleanSet : Finset (Fin K) := Finset.univ.filter fun j : Fin K ↦ m ≤ (j : ℕ)
    have hsub : I₀ ⊆ cleanSet := fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hall j hj⟩
    have hclean_card : cleanSet.card = K - m := by
      have hcompl :
          (Finset.univ.filter fun j : Fin K ↦ (j : ℕ) < m).card + cleanSet.card = K := by
        have heq : cleanSet = Finset.univ.filter fun j : Fin K ↦ ¬ (j : ℕ) < m := by
          ext j; simp [cleanSet, not_lt]
        rw [heq]
        simpa [Fintype.card_fin] using
          Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K)))
            (p := fun j : Fin K ↦ (j : ℕ) < m)
      have hlt_card : (Finset.univ.filter fun j : Fin K ↦ (j : ℕ) < m).card = m := by
        refine Finset.card_bij (fun (j : Fin K) _ ↦ (j : ℕ))
          (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
          (fun _ _ _ _ h ↦ Fin.ext h) (fun k hk ↦ ?_) |>.trans (Finset.card_range m)
        have hk_lt : k < m := Finset.mem_range.mp hk
        exact ⟨⟨k, hk_lt.trans_le hm_le_K⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk_lt⟩, rfl⟩
      omega
    have := (Finset.card_le_card hsub).trans_eq hclean_card
    omega
  obtain ⟨j₀, hj₀I, hj₀_lt⟩ := hex_corrupt
  have hdist_j₀ : |targetMean - μ_star| ≤ grosDepth μ_y μ_star := by
    have h := hle₀ j₀ hj₀I
    rwa [Real.dist_eq, show μ_y j₀ = targetMean from hblock_corrupt j₀ hj₀_lt] at h
  have hmin : IsGrosMinimizer μ_y μ_star := by
    change IsGrosMinimizer μ_y (blockPartitionEstimator ProbabilityTheory.sampleMean y)
    rw [blockPartitionEstimator_apply]
    exact isGrosMinimizer_grosEstimator μ_y
  have hstar_le : grosDepth μ_y μ_star ≤ targetMean / 2 + X_bound :=
    ((isGrosMinimizer_iff μ_y μ_star).mp hmin (targetMean / 2)).trans hdepth_cand
  have habs_le : |targetMean - μ_star| ≤ targetMean / 2 + X_bound := hdist_j₀.trans hstar_le
  have hμ_ge : targetMean / 2 - X_bound ≤ μ_star := by rw [abs_le] at habs_le; linarith
  intro hsub_ball
  have hmem : μ_star ∈ closedBall (0 : ℝ) R := hsub_ball ⟨y, hy_card, rfl⟩
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
  have hR_le : R ≤ max R 0 := le_max_left R 0
  have htarget_def : targetMean = 2 * max R 0 + 2 * X_bound + 4 := rfl
  linarith

/-- Exact minimum-corrupting replacement count `(K + 1) / 2` (`= ⌈K / 2⌉`) for real block sample
means combined by GROS. -/
theorem donohoMinCorruptCount_blockSampleMean {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    (x : Fin (K * ℓ) → ℝ) :
    donohoMinCorruptCount
        (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x =
      (K + 1) / 2 := by
  have hm_le_n : (K + 1) / 2 ≤ K * ℓ := by
    have hK := NeZero.pos K; have hℓ := NeZero.pos ℓ
    exact (show (K + 1) / 2 ≤ K by omega).trans (Nat.le_mul_of_pos_right K hℓ)
  have hmem : (K + 1) / 2 ∈
      {m : ℕ | m ≤ K * ℓ ∧
        ¬ IsBreakdownSafe
          (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x m} :=
    ⟨hm_le_n, not_isBreakdownSafe_blockSampleMean_half_succ x⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨(K + 1) / 2, hmem⟩ fun m hm ↦ ?_
  by_contra hlt; push Not at hlt
  exact hm.2 (isBreakdownSafe_blockPartitionEstimator ProbabilityTheory.sampleMean x hlt)

/-- **Exact Donoho–Huber minimum-corrupting breakdown point `⌈K / 2⌉ / n`**: equals
`((K + 1) / 2 : ℝ) / (K * ℓ)`. -/
theorem donohoMinCorruptPoint_blockSampleMean {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    (x : Fin (K * ℓ) → ℝ) :
    donohoMinCorruptPoint
        (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x =
      (((K + 1) / 2 : ℕ) : ℝ) / ((K * ℓ : ℕ) : ℝ) := by
  rw [donohoMinCorruptPoint_def, donohoMinCorruptCount_blockSampleMean]

/-- Exact literal maximum-safe replacement count `(K - 1) / 2` from Definition 1 for real block
sample means combined by GROS. -/
theorem donohoMaxSafeCount_blockSampleMean {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    (x : Fin (K * ℓ) → ℝ) :
    donohoMaxSafeCount
        (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x =
      (K - 1) / 2 := by
  classical
  rw [donohoMaxSafeCount_def]
  have hK := NeZero.pos K; have hℓ := NeZero.pos ℓ
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp ↦ ?_
    rcases Finset.mem_filter.mp hp with ⟨-, hsafe⟩
    by_contra hgt; push Not at hgt
    have hp_val : id p = p := rfl
    rw [hp_val] at hgt
    exact not_isBreakdownSafe_blockSampleMean_half_succ x (hsafe.mono (by omega))
  · have hp_lt_m : (K - 1) / 2 < (K + 1) / 2 := by omega
    have hp_le_n : (K - 1) / 2 ≤ K * ℓ :=
      (show (K - 1) / 2 ≤ K by omega).trans (Nat.le_mul_of_pos_right K hℓ)
    have hmem : (K - 1) / 2 ∈
        (Finset.range (K * ℓ + 1)).filter fun p ↦
          IsBreakdownSafe
            (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x p :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        isBreakdownSafe_blockPartitionEstimator ProbabilityTheory.sampleMean x hp_lt_m⟩
    exact Finset.le_sup (f := id) hmem

/-- **Exact literal Definition 1 maximum-safe breakdown point `⌊(K - 1) / 2⌋ / n` (Erratum 2)**,
differing from `⌈K / 2⌉ / n` by `1 / n`. -/
theorem donohoMaxSafePoint_blockSampleMean {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    (x : Fin (K * ℓ) → ℝ) :
    donohoMaxSafePoint
        (blockPartitionEstimator (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x =
      (((K - 1) / 2 : ℕ) : ℝ) / ((K * ℓ : ℕ) : ℝ) := by
  rw [donohoMaxSafePoint_def, donohoMaxSafeCount_blockSampleMean]

end BreakdownPoint

end Papers.arxiv_2402_15442
