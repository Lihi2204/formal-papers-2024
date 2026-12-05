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

public import Papers.arxiv_2402_15442.Core
public import Papers.arxiv_2402_15442.Concentration

import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# General Robust Aggregation Strategy (GROS): Quantile Generalization (`μ_q^*`)

This module formalizes the quantile generalization `μ_q^*` of the General Robust Aggregation
Strategy (Remark in Section 2, lines 146–152 of `manuscript.tex`)
in Lean with standard axioms:

- **Quantile depth, order-statistic identity, and `q = 1 / 2` specialization**:
  `grosQuantileSubsetFamily`, `grosQuantileDepth`, `grosQuantileDepth_eq_orderStatistic`,
  `grosQuantileDepth_one_half`, `IsGrosQuantileMinimizer`, `isGrosQuantileMinimizer_one_half_iff`,
  `exists_isGrosQuantileMinimizer_of_properSpace`, and `grosQuantileEstimator`.
- **Refutation of the `q = 1` endpoint**: `grosQuantileSubsetFamily_one_eq_empty` and
  `not_exists_subset_card_gt_mul_one` prove that `{I ⊆ Fin K | K * 1 < |I|}` is empty for every
  `K`.
- **Deterministic majority lemma, finite-sample breakdown point, and counterexample for
  `q ∈ [1/2, 1)`**: `dist_le_two_mul_of_isGrosQuantileMinimizer`,
  `isBreakdownSafe_quantileBlockPartitionEstimator`,
  `not_isBreakdownSafe_quantileBlockSampleMean_threshold`,
  `donohoMinCorruptCount_quantileBlockSampleMean`,
  `donohoMinCorruptPoint_quantileBlockSampleMean`, and
  `not_donohoMinCorruptPoint_quantile_eq_half_ceil` (showing the breakdown point equals
  `⌈K * (1 - q)⌉ / n` rather than `⌈K / 2⌉ / n`).
- **Quantile Hoeffding and sub-Gaussian concentration + fixed-`K` counterexample**:
  `measureReal_gt_two_mul_le_exp_of_isGrosQuantileMinimizer`,
  `measureReal_gt_two_mul_le_exp_of_lt_one_sub`,
  `grosQuantile_concentration_unbalanced`, `grosQuantile_concentration_theoretical`, and
  `not_grosQuantile_concentration_fixed_K` (refuting concentration at the `q = 1 / 2` sample-group
  count `K = ⌈8 log(δ⁻¹)⌉` when `q = 60 / 61`).

## Main declarations

- `Papers.arxiv_2402_15442.grosQuantileSubsetFamily`,
  `Papers.arxiv_2402_15442.grosQuantileDepth`,
  `Papers.arxiv_2402_15442.grosQuantileDepth_eq_orderStatistic`,
  `Papers.arxiv_2402_15442.IsGrosQuantileMinimizer`,
  `Papers.arxiv_2402_15442.grosQuantileEstimator`: quantile depth functional, order-statistic
  characterization, and minimizer selector.
- `Papers.arxiv_2402_15442.grosQuantileSubsetFamily_one_eq_empty`,
  `Papers.arxiv_2402_15442.not_exists_subset_card_gt_mul_one`: refutation of `q = 1` feasibility.
- `Papers.arxiv_2402_15442.quantileBlockPartitionEstimator`,
  `Papers.arxiv_2402_15442.isBreakdownSafe_quantileBlockPartitionEstimator`,
  `Papers.arxiv_2402_15442.not_isBreakdownSafe_quantileBlockSampleMean_threshold`,
  `Papers.arxiv_2402_15442.donohoMinCorruptPoint_quantileBlockSampleMean`,
  `Papers.arxiv_2402_15442.not_donohoMinCorruptPoint_quantile_eq_half_ceil`: exact finite-sample
  breakdown point `(K - ⌊K * q⌋) / n` and refutation of `⌈K / 2⌉ / n` for `q = 3 / 4`.
- `Papers.arxiv_2402_15442.measureReal_gt_two_mul_le_exp_of_isGrosQuantileMinimizer`,
  `Papers.arxiv_2402_15442.measureReal_gt_two_mul_le_exp_of_lt_one_sub`,
  `Papers.arxiv_2402_15442.grosQuantile_concentration_unbalanced`,
  `Papers.arxiv_2402_15442.grosQuantile_concentration_theoretical`,
  `Papers.arxiv_2402_15442.not_grosQuantile_concentration_fixed_K`: quantile Hoeffding and
  sub-Gaussian concentration bounds for `K ≥ 2 log(δ⁻¹) / (1 - q)²`, alongside a fixed-`K`
  counterexample at `q = 60 / 61`, `K = ⌈8 log(δ⁻¹)⌉ = 61`.

## Source correspondence

From `manuscript.tex` (Section 2, Remark lines 146–152):

- Quantile depth and minimizer definition (lines 147–150): `grosQuantileSubsetFamily`,
  `grosQuantileDepth`, `grosQuantileDepth_eq_orderStatistic`, `grosQuantileDepth_one_half`,
  `IsGrosQuantileMinimizer`, `isGrosQuantileMinimizer_one_half_iff`, `grosQuantileEstimator`.
- Endpoint `q = 1` refutation (line 147): `grosQuantileSubsetFamily_one_eq_empty`,
  `not_exists_subset_card_gt_mul_one`.
- Quantile majority, breakdown point, and concentration analysis (line 151):
  `dist_le_two_mul_of_isGrosQuantileMinimizer`, `donohoMinCorruptPoint_quantileBlockSampleMean`,
  `not_donohoMinCorruptPoint_quantile_eq_half_ceil`,
  `measureReal_gt_two_mul_le_exp_of_isGrosQuantileMinimizer`,
  `grosQuantile_concentration_unbalanced`, `grosQuantile_concentration_theoretical`,
  `not_grosQuantile_concentration_fixed_K`.
-/

@[expose] public section

open MeasureTheory Metric ProbabilityTheory Real Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_15442

/-! ### 1. Quantile GROS Depth, `q = 1` Refutation, Order-Statistic Identity, and Attainment -/

section QuantileGros

variable {M : Type*} [PseudoMetricSpace M]

/-- The family of `q`-quantile subsets `{I ⊆ Fin K | K * q < |I|}`. -/
noncomputable def grosQuantileSubsetFamily (K : ℕ) (q : ℝ) : Finset (Finset (Fin K)) :=
  Finset.univ.powerset.filter fun I ↦ (K : ℝ) * q < (I.card : ℝ)

lemma grosQuantileSubsetFamily_def (K : ℕ) (q : ℝ) :
    grosQuantileSubsetFamily K q =
      Finset.univ.powerset.filter fun I ↦ (K : ℝ) * q < (I.card : ℝ) := rfl

@[simp, grind =]
lemma mem_grosQuantileSubsetFamily {K : ℕ} {q : ℝ} {I : Finset (Fin K)} :
    I ∈ grosQuantileSubsetFamily K q ↔ (K : ℝ) * q < (I.card : ℝ) := by
  simp [grosQuantileSubsetFamily]

/-- **Refutation of `q = 1` feasibility**: for every `K : ℕ`, no subset `I ⊆ Fin K` satisfies
`(K : ℝ) * 1 < (I.card : ℝ)`. -/
theorem not_exists_subset_card_gt_mul_one (K : ℕ) :
    ¬ ∃ I : Finset (Fin K), (K : ℝ) * 1 < (I.card : ℝ) := by
  rintro ⟨I, hI⟩
  have hle : (I.card : ℝ) ≤ (K : ℝ) :=
    Nat.cast_le.mpr (by simpa [Fintype.card_fin] using Finset.card_le_univ I)
  linarith

/-- **Refutation of `q = 1` in Remark (lines 147–150)**: `grosQuantileSubsetFamily K 1` is empty
for every `K : ℕ`. -/
@[simp, grind =]
theorem grosQuantileSubsetFamily_one_eq_empty (K : ℕ) :
    grosQuantileSubsetFamily K 1 = ∅ := by
  ext I
  simp only [mem_grosQuantileSubsetFamily, mul_one, Finset.notMem_empty, iff_false, not_lt]
  exact Nat.cast_le.mpr (by simpa [Fintype.card_fin] using Finset.card_le_univ I)

lemma univ_mem_grosQuantileSubsetFamily (K : ℕ) [NeZero K] {q : ℝ} (hq : q < 1) :
    (Finset.univ : Finset (Fin K)) ∈ grosQuantileSubsetFamily K q := by
  rw [mem_grosQuantileSubsetFamily, Finset.card_univ, Fintype.card_fin]
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  nlinarith

lemma grosQuantileSubsetFamily_nonempty (K : ℕ) [NeZero K] {q : ℝ} (hq : q < 1) :
    (grosQuantileSubsetFamily K q).Nonempty :=
  ⟨Finset.univ, univ_mem_grosQuantileSubsetFamily K hq⟩

lemma nonempty_of_mem_grosQuantileSubsetFamily {K : ℕ} {q : ℝ} (hq₀ : 0 ≤ q)
    {I : Finset (Fin K)} (hI : I ∈ grosQuantileSubsetFamily K q) : I.Nonempty := by
  rw [mem_grosQuantileSubsetFamily] at hI
  have hpos : (0 : ℝ) < (I.card : ℝ) := lt_of_le_of_lt (by positivity) hI
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

/-- At `q = 1 / 2`, `grosQuantileSubsetFamily K (1 / 2)` coincides with `grosSubsetFamily K`. -/
theorem grosQuantileSubsetFamily_one_half (K : ℕ) :
    grosQuantileSubsetFamily K (1 / 2) = grosSubsetFamily K := by
  ext I
  rw [mem_grosQuantileSubsetFamily, mem_grosSubsetFamily]
  constructor
  · intro h
    have hnat : K < 2 * I.card := by exact_mod_cast (by linarith : (K : ℝ) < 2 * (I.card : ℝ))
    omega
  · intro h
    have h2 : (K : ℝ) < 2 * (I.card : ℝ) := by exact_mod_cast (by omega : K < 2 * I.card)
    linarith

/-- Strict upper bound `⌊K * q⌋ < K` for `0 ≤ q < 1` and `0 < K`. -/
theorem floor_mul_lt_of_lt_one {K : ℕ} [NeZero K] {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) :
    Nat.floor ((K : ℝ) * q) < K := by
  rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) hq₀)]
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  nlinarith

/-- The **quantile GROS depth functional** for `q ∈ [0, 1)`, minimizing
`max_{j ∈ I} dist (μ_grp j) ν` over subsets `I ⊆ Fin K` with `(K : ℝ) * q < I.card`. -/
noncomputable def grosQuantileDepth {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν : M) : ℝ :=
  (grosQuantileSubsetFamily K q).attach.inf'
    (by simpa using grosQuantileSubsetFamily_nonempty K hq) fun I ↦
      I.1.sup' (nonempty_of_mem_grosQuantileSubsetFamily hq₀ I.2) fun j ↦ dist (μ_grp j) ν

lemma grosQuantileDepth_def {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν : M) :
    grosQuantileDepth q hq₀ hq μ_grp ν =
      (grosQuantileSubsetFamily K q).attach.inf'
        (by simpa using grosQuantileSubsetFamily_nonempty K hq) fun I ↦
          I.1.sup' (nonempty_of_mem_grosQuantileSubsetFamily hq₀ I.2)
            fun j ↦ dist (μ_grp j) ν := rfl

/-- Sublevel characterization of `grosQuantileDepth`. -/
theorem grosQuantileDepth_le_iff {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν : M) (t : ℝ) :
    grosQuantileDepth q hq₀ hq μ_grp ν ≤ t ↔
      ∃ I : Finset (Fin K), (K : ℝ) * q < (I.card : ℝ) ∧ ∀ j ∈ I, dist (μ_grp j) ν ≤ t := by
  rw [grosQuantileDepth_def, Finset.inf'_le_iff]
  constructor
  · rintro ⟨⟨I, hI⟩, -, hle⟩
    rw [Finset.sup'_le_iff] at hle
    exact ⟨I, mem_grosQuantileSubsetFamily.mp hI, hle⟩
  · rintro ⟨I, hI, hle⟩
    refine ⟨⟨I, mem_grosQuantileSubsetFamily.mpr hI⟩, Finset.mem_attach _ _, ?_⟩
    rwa [Finset.sup'_le_iff]

/-- Every upper bound `t` on `grosQuantileDepth q hq₀ hq μ_grp ν` is nonnegative. -/
theorem grosQuantileDepth_le_iff_nonneg {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν : M) (t : ℝ) :
    grosQuantileDepth q hq₀ hq μ_grp ν ≤ t ↔
      0 ≤ t ∧ ∃ I : Finset (Fin K), (K : ℝ) * q < (I.card : ℝ) ∧
        ∀ j ∈ I, dist (μ_grp j) ν ≤ t := by
  rw [grosQuantileDepth_le_iff]
  refine ⟨fun ⟨I, hI, hle⟩ ↦ ?_, fun h ↦ h.2⟩
  obtain ⟨j₀, hj₀⟩ := nonempty_of_mem_grosQuantileSubsetFamily hq₀
    (mem_grosQuantileSubsetFamily.mpr hI)
  exact ⟨dist_nonneg.trans (hle j₀ hj₀), I, hI, hle⟩

/-- Nonnegativity of `grosQuantileDepth`. -/
theorem grosQuantileDepth_nonneg {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν : M) :
    0 ≤ grosQuantileDepth q hq₀ hq μ_grp ν :=
  ((grosQuantileDepth_le_iff_nonneg q hq₀ hq μ_grp ν
    (grosQuantileDepth q hq₀ hq μ_grp ν)).mp le_rfl).1

/-- Attainment of the outer subset minimum defining `grosQuantileDepth`. -/
theorem exists_finset_of_grosQuantileDepth {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν : M) :
    ∃ I : Finset (Fin K), (K : ℝ) * q < (I.card : ℝ) ∧
      ∀ j ∈ I, dist (μ_grp j) ν ≤ grosQuantileDepth q hq₀ hq μ_grp ν :=
  (grosQuantileDepth_le_iff q hq₀ hq μ_grp ν (grosQuantileDepth q hq₀ hq μ_grp ν)).mp le_rfl

/-- **Quantile order-statistic identity**: for `0 ≤ q < 1`, `grosQuantileDepth q hq₀ hq μ_grp ν`
equals the `⌊K * q⌋`-th `0`-indexed order statistic of `j ↦ dist (μ_grp j) ν`. -/
theorem grosQuantileDepth_eq_orderStatistic {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q)
    (hq : q < 1) (μ_grp : Fin K → M) (ν : M) :
    grosQuantileDepth q hq₀ hq μ_grp ν =
      TauCeti.orderStatistic ⟨Nat.floor ((K : ℝ) * q), floor_mul_lt_of_lt_one hq₀ hq⟩
        (fun j ↦ dist (μ_grp j) ν) := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [grosQuantileDepth_le_iff, TauCeti.orderStatistic_le_iff]
  constructor
  · rintro ⟨I, hI, hle⟩
    have hfl : Nat.floor ((K : ℝ) * q) < I.card :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) hq₀)).mpr hI
    exact lt_of_lt_of_le hfl <| Finset.card_le_card fun j hj ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle j hj⟩
  · intro hcard
    have hI : (K : ℝ) * q < ((Finset.univ.filter fun j ↦ dist (μ_grp j) ν ≤ t).card : ℝ) :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) hq₀)).mp hcard
    exact ⟨Finset.univ.filter fun j ↦ dist (μ_grp j) ν ≤ t, hI,
      fun j hj ↦ (Finset.mem_filter.mp hj).2⟩

/-- At `q = 1 / 2`, `grosQuantileDepth` equals `grosDepth`. -/
theorem grosQuantileDepth_one_half {K : ℕ} [NeZero K] (μ_grp : Fin K → M) (ν : M) :
    grosQuantileDepth (1 / 2) (by norm_num) (by norm_num) μ_grp ν = grosDepth μ_grp ν := by
  refine eq_of_forall_ge_iff fun t ↦ ?_
  rw [grosQuantileDepth_le_iff, grosDepth_le_iff]
  refine exists_congr fun I ↦ and_congr_left fun _ ↦ ?_
  rw [← mem_grosQuantileSubsetFamily, grosQuantileSubsetFamily_one_half, mem_grosSubsetFamily]

/-- `1`-Lipschitz bound for `grosQuantileDepth` in the candidate variable `ν`. -/
theorem abs_grosQuantileDepth_sub_le {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (ν₁ ν₂ : M) :
    |grosQuantileDepth q hq₀ hq μ_grp ν₁ - grosQuantileDepth q hq₀ hq μ_grp ν₂| ≤ dist ν₁ ν₂ := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosQuantileDepth q hq₀ hq μ_grp ν₂
    have hbound : grosQuantileDepth q hq₀ hq μ_grp ν₁ ≤
        grosQuantileDepth q hq₀ hq μ_grp ν₂ + dist ν₁ ν₂ := by
      rw [grosQuantileDepth_le_iff]
      refine ⟨I, hI, fun j hj ↦ ?_⟩
      calc
        dist (μ_grp j) ν₁ ≤ dist (μ_grp j) ν₂ + dist ν₂ ν₁ := dist_triangle _ _ _
        _ ≤ grosQuantileDepth q hq₀ hq μ_grp ν₂ + dist ν₁ ν₂ := by
          rw [dist_comm ν₂ ν₁]; linarith [hle j hj]
    linarith
  · obtain ⟨I, hI, hle⟩ := exists_finset_of_grosQuantileDepth q hq₀ hq μ_grp ν₁
    have hbound : grosQuantileDepth q hq₀ hq μ_grp ν₂ ≤
        grosQuantileDepth q hq₀ hq μ_grp ν₁ + dist ν₁ ν₂ := by
      rw [grosQuantileDepth_le_iff]
      refine ⟨I, hI, fun j hj ↦ ?_⟩
      calc
        dist (μ_grp j) ν₂ ≤ dist (μ_grp j) ν₁ + dist ν₁ ν₂ := dist_triangle _ _ _
        _ ≤ grosQuantileDepth q hq₀ hq μ_grp ν₁ + dist ν₁ ν₂ := by linarith [hle j hj]
    linarith

/-- `grosQuantileDepth q hq₀ hq μ_grp` is `1`-Lipschitz on `M`. -/
theorem lipschitzWith_one_grosQuantileDepth {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) :
    LipschitzWith 1 (grosQuantileDepth q hq₀ hq μ_grp) :=
  LipschitzWith.mk_one fun ν₁ ν₂ ↦ by
    simpa [Real.dist_eq] using abs_grosQuantileDepth_sub_le q hq₀ hq μ_grp ν₁ ν₂

/-- Continuity of `ν ↦ grosQuantileDepth q hq₀ hq μ_grp ν`. -/
@[fun_prop]
theorem continuous_grosQuantileDepth {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) :
    Continuous (grosQuantileDepth q hq₀ hq μ_grp) :=
  (lipschitzWith_one_grosQuantileDepth q hq₀ hq μ_grp).continuous

/-- Predicate asserting that `μ_star` minimizes `grosQuantileDepth q hq₀ hq μ_grp` over `M`. -/
def IsGrosQuantileMinimizer {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (μ_star : M) : Prop :=
  IsMinOn (grosQuantileDepth q hq₀ hq μ_grp) Set.univ μ_star

lemma isGrosQuantileMinimizer_def {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (μ_star : M) :
    IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star =
      IsMinOn (grosQuantileDepth q hq₀ hq μ_grp) Set.univ μ_star := rfl

@[simp, grind =]
lemma isGrosQuantileMinimizer_iff {K : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (μ_grp : Fin K → M) (μ_star : M) :
    IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star ↔
      ∀ ν : M, grosQuantileDepth q hq₀ hq μ_grp μ_star ≤ grosQuantileDepth q hq₀ hq μ_grp ν :=
  isMinOn_univ_iff

/-- Equivalence between `IsGrosMinimizer` and `IsGrosQuantileMinimizer` at `q = 1 / 2`. -/
theorem isGrosQuantileMinimizer_one_half_iff {K : ℕ} [NeZero K]
    (μ_grp : Fin K → M) (μ_star : M) :
    IsGrosQuantileMinimizer (1 / 2) (by norm_num) (by norm_num) μ_grp μ_star ↔
      IsGrosMinimizer μ_grp μ_star := by
  simp_rw [isGrosQuantileMinimizer_iff, isGrosMinimizer_iff, grosQuantileDepth_one_half]

/-- Attainment of `q`-quantile GROS minimizers on proper pseudometric spaces. -/
theorem exists_isGrosQuantileMinimizer_of_properSpace [ProperSpace M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (μ_grp : Fin K → M) :
    ∃ μ_star : M, IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star := by
  let x₀ : M := μ_grp ⟨0, NeZero.pos K⟩
  let D : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ dist (μ_grp j) x₀
  let R : ℝ := grosQuantileDepth q hq₀ hq μ_grp x₀ + D
  have hD_nonneg : 0 ≤ D :=
    dist_nonneg.trans
      (Finset.le_sup' (fun j ↦ dist (μ_grp j) x₀) (Finset.mem_univ ⟨0, NeZero.pos K⟩))
  have hx₀_mem : x₀ ∈ closedBall x₀ R :=
    mem_closedBall_self (add_nonneg (grosQuantileDepth_nonneg q hq₀ hq μ_grp x₀) hD_nonneg)
  obtain ⟨μ_star, -, hmin_ball⟩ :=
    (isCompact_closedBall x₀ R).exists_isMinOn ⟨x₀, hx₀_mem⟩
      (continuous_grosQuantileDepth q hq₀ hq μ_grp).continuousOn
  refine ⟨μ_star, (isGrosQuantileMinimizer_iff q hq₀ hq μ_grp μ_star).mpr fun ν ↦ ?_⟩
  by_cases hν : ν ∈ closedBall x₀ R
  · exact hmin_ball hν
  · rw [mem_closedBall, not_le] at hν
    have hx₀_le : grosQuantileDepth q hq₀ hq μ_grp μ_star ≤
        grosQuantileDepth q hq₀ hq μ_grp x₀ := hmin_ball hx₀_mem
    obtain ⟨I, hI, hle⟩ := exists_finset_of_grosQuantileDepth q hq₀ hq μ_grp ν
    obtain ⟨j, hj⟩ := nonempty_of_mem_grosQuantileSubsetFamily hq₀
      (mem_grosQuantileSubsetFamily.mpr hI)
    have hdj : dist (μ_grp j) x₀ ≤ D :=
      Finset.le_sup' (fun i ↦ dist (μ_grp i) x₀) (Finset.mem_univ j)
    have htri : dist ν x₀ ≤ dist (μ_grp j) ν + dist (μ_grp j) x₀ := by
      rw [dist_comm (μ_grp j) ν]; exact dist_triangle ν (μ_grp j) x₀
    have hj_le := hle j hj
    exact hx₀_le.trans (by linarith)

/-- Canonical selector for the `q`-quantile GROS estimator on a nonempty pseudometric space. -/
noncomputable def grosQuantileEstimator [Nonempty M] {K : ℕ} [NeZero K]
    (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1) (μ_grp : Fin K → M) : M := by
  classical
  exact if h : ∃ μ_star : M, IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star then h.choose
    else Classical.arbitrary M

lemma grosQuantileEstimator_def [Nonempty M] {K : ℕ} [NeZero K]
    (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1) (μ_grp : Fin K → M) :
    grosQuantileEstimator q hq₀ hq μ_grp =
      let _ := Classical.propDecidable
        (∃ μ_star : M, IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star)
      if h : ∃ μ_star : M, IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star then h.choose
      else Classical.arbitrary M := rfl

/-- Whenever `grosQuantileDepth q hq₀ hq μ_grp` attains its minimum on `M`,
`grosQuantileEstimator q hq₀ hq μ_grp` is a `q`-quantile GROS minimizer. -/
theorem isGrosQuantileMinimizer_grosQuantileEstimator_of_exists [Nonempty M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) {μ_grp : Fin K → M}
    (h : ∃ μ_star : M, IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star) :
    IsGrosQuantileMinimizer q hq₀ hq μ_grp (grosQuantileEstimator q hq₀ hq μ_grp) := by
  classical
  have hdef : grosQuantileEstimator q hq₀ hq μ_grp =
      if h' : ∃ μ_star : M, IsGrosQuantileMinimizer q hq₀ hq μ_grp μ_star then h'.choose
      else Classical.arbitrary M := by
    rw [grosQuantileEstimator_def]
  rw [hdef]
  split_ifs
  exact Exists.choose_spec _

/-- On any proper nonempty pseudometric space, `grosQuantileEstimator q hq₀ hq μ_grp` is a
`q`-quantile GROS minimizer. -/
theorem isGrosQuantileMinimizer_grosQuantileEstimator [ProperSpace M] [Nonempty M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (μ_grp : Fin K → M) :
    IsGrosQuantileMinimizer q hq₀ hq μ_grp (grosQuantileEstimator q hq₀ hq μ_grp) :=
  isGrosQuantileMinimizer_grosQuantileEstimator_of_exists hq₀ hq
    (exists_isGrosQuantileMinimizer_of_properSpace hq₀ hq μ_grp)

/-- Deterministic quantile majority lemma: for `1 / 2 ≤ q < 1`, if strictly more than `K * q`
group estimators lie within distance `t` of `η`, then every `q`-quantile GROS minimizer lies
within distance `2 * t` of `η`. -/
theorem dist_le_two_mul_of_isGrosQuantileMinimizer {K : ℕ} [NeZero K] {q : ℝ}
    (hq_half : 1 / 2 ≤ q) (hq : q < 1) {μ_grp : Fin K → M} {μ_star η : M} {t : ℝ}
    {I : Finset (Fin K)}
    (hmin : IsGrosQuantileMinimizer q (by linarith) hq μ_grp μ_star)
    (hI : (K : ℝ) * q < (I.card : ℝ)) (ht : ∀ j ∈ I, dist (μ_grp j) η ≤ t) :
    dist μ_star η ≤ 2 * t := by
  have hη : grosQuantileDepth q (by linarith) hq μ_grp η ≤ t :=
    (grosQuantileDepth_le_iff q (by linarith) hq μ_grp η t).mpr ⟨I, hI, ht⟩
  have hstar : grosQuantileDepth q (by linarith) hq μ_grp μ_star ≤ t :=
    ((isGrosQuantileMinimizer_iff q (by linarith) hq μ_grp μ_star).mp hmin η).trans hη
  obtain ⟨I₀, hI₀, ht₀⟩ :=
    (grosQuantileDepth_le_iff q (by linarith) hq μ_grp μ_star t).mp hstar
  have hK_nonneg : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
  have hsum_nat : K < I.card + I₀.card := by
    exact_mod_cast (by nlinarith : (K : ℝ) < I.card + I₀.card)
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

end QuantileGros

/-! ### 2. Donoho Finite-Sample Breakdown Point for Quantile GROS (`q ∈ [1/2, 1)`) -/

section QuantileBreakdown

/-- Partitioned `q`-quantile GROS estimator combining a base estimator `est : (Fin ℓ → 𝒳) → M`
across `K` disjoint blocks of `x : Fin (K * ℓ) → 𝒳`. -/
noncomputable def quantileBlockPartitionEstimator {𝒳 M : Type*} [PseudoMetricSpace M]
    [Nonempty M] {K ℓ : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (est : (Fin ℓ → 𝒳) → M) (x : Fin (K * ℓ) → 𝒳) : M :=
  grosQuantileEstimator q hq₀ hq (fun j ↦ est (sampleBlock x j))

@[simp, grind =]
lemma quantileBlockPartitionEstimator_apply {𝒳 M : Type*} [PseudoMetricSpace M]
    [Nonempty M] {K ℓ : ℕ} [NeZero K] (q : ℝ) (hq₀ : 0 ≤ q) (hq : q < 1)
    (est : (Fin ℓ → 𝒳) → M) (x : Fin (K * ℓ) → 𝒳) :
    quantileBlockPartitionEstimator q hq₀ hq est x =
      grosQuantileEstimator q hq₀ hq (fun j ↦ est (sampleBlock x j)) := rfl

/-- Deterministic corruption stability on partitioned samples for fewer than
`K - ⌊K * q⌋` corrupted sample points. -/
theorem dist_le_two_mul_sup_of_corrupted_lt_sub_floor {𝒳 M : Type*} [PseudoMetricSpace M]
    {K ℓ : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    (est : (Fin ℓ → 𝒳) → M) (x y : Fin (K * ℓ) → 𝒳) {μ_star : M} (η : M)
    (hmin : IsGrosQuantileMinimizer q (by linarith) hq (fun j ↦ est (sampleBlock y j)) μ_star)
    (hcorr :
      let _ := Classical.typeDecidableEq 𝒳
      (Finset.univ.filter fun i : Fin (K * ℓ) ↦ y i ≠ x i).card <
        K - Nat.floor ((K : ℝ) * q)) :
    dist μ_star η ≤
      2 * Finset.univ.sup' Finset.univ_nonempty
        (fun j : Fin K ↦ dist (est (sampleBlock x j)) η) := by
  classical
  have hq₀ : 0 ≤ q := by linarith
  let touchedBlocks : Finset (Fin K) :=
    (Finset.univ.filter fun i ↦ y i ≠ x i).image fun i ↦ (finProdFinEquiv.symm i).1
  have htouched_card : touchedBlocks.card < K - Nat.floor ((K : ℝ) * q) :=
    (Finset.card_image_le).trans_lt hcorr
  let cleanBlocks : Finset (Fin K) := Finset.univ \ touchedBlocks
  have hclean_gt : Nat.floor ((K : ℝ) * q) < cleanBlocks.card := by
    have hcard : cleanBlocks.card + touchedBlocks.card = K := by
      simpa [cleanBlocks, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ touchedBlocks)
    omega
  have hclean_card : (K : ℝ) * q < (cleanBlocks.card : ℝ) :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) hq₀)).mp hclean_gt
  have hclean_eq : ∀ j ∈ cleanBlocks, sampleBlock y j = sampleBlock x j := by
    intro j hj
    ext r
    by_contra hne
    exact (Finset.mem_sdiff.mp hj).2 <|
      Finset.mem_image.mpr ⟨finProdFinEquiv (j, r),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩, by simp⟩
  refine dist_le_two_mul_of_isGrosQuantileMinimizer hq_half hq hmin hclean_card fun j hj ↦ ?_
  rw [hclean_eq j hj]
  exact Finset.le_sup' (fun i : Fin K ↦ dist (est (sampleBlock x i)) η) (Finset.mem_univ j)

/-- **Quantile breakdown safety below `K - ⌊K * q⌋`**: for `1 / 2 ≤ q < 1` on any proper nonempty
pseudometric space `M` without boundary, `quantileBlockPartitionEstimator` is breakdown-safe for
every `p < K - Nat.floor ((K : ℝ) * q)`. -/
theorem isBreakdownSafe_quantileBlockPartitionEstimator {𝒳 M : Type*} [PseudoMetricSpace M]
    [ProperSpace M] [Nonempty M] {K ℓ : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    (est : (Fin ℓ → 𝒳) → M) (x : Fin (K * ℓ) → 𝒳) {p : ℕ}
    (hp : p < K - Nat.floor ((K : ℝ) * q)) :
    IsBreakdownSafe (quantileBlockPartitionEstimator q (by linarith) hq est) ∅ x p := by
  classical
  rw [isBreakdownSafe_empty_iff]
  let η : M := est (sampleBlock x ⟨0, NeZero.pos K⟩)
  let R : ℝ :=
    2 * Finset.univ.sup' Finset.univ_nonempty (fun j : Fin K ↦ dist (est (sampleBlock x j)) η)
  refine (Metric.isBounded_closedBall (x := η) (r := R)).subset ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_closedBall, quantileBlockPartitionEstimator_apply]
  exact dist_le_two_mul_sup_of_corrupted_lt_sub_floor hq_half hq est x y η
    (isGrosQuantileMinimizer_grosQuantileEstimator (by linarith) hq _) (hy.trans_lt hp)

/-- **Sharpness at `m = K - ⌊K * q⌋` on real block sample means**: for `0 ≤ q < 1` and
`K, ℓ ≥ 1`, corrupting `K - Nat.floor ((K : ℝ) * q)` sample coordinates drives
`quantileBlockPartitionEstimator q hq₀ hq sampleMean` outside every closed ball in `ℝ`. -/
theorem not_isBreakdownSafe_quantileBlockSampleMean_threshold {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    {q : ℝ} (hq₀ : 0 ≤ q) (hq : q < 1) (x : Fin (K * ℓ) → ℝ) :
    ¬ IsBreakdownSafe
        (quantileBlockPartitionEstimator q hq₀ hq
          (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ))
        ∅ x (K - Nat.floor ((K : ℝ) * q)) := by
  classical
  rw [isBreakdownSafe_empty_iff, Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
  push Not
  intro R
  let m : ℕ := K - Nat.floor ((K : ℝ) * q)
  have hfl_lt : Nat.floor ((K : ℝ) * q) < K := floor_mul_lt_of_lt_one hq₀ hq
  have hm_le_K : m ≤ K := Nat.sub_le K _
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
  let μ_star : ℝ :=
    quantileBlockPartitionEstimator q hq₀ hq ProbabilityTheory.sampleMean y
  have hX_nonneg : 0 ≤ X_bound :=
    (abs_nonneg _).trans
      (Finset.le_sup' (fun j : Fin K ↦ |ProbabilityTheory.sampleMean (sampleBlock x j)|)
        (Finset.mem_univ ⟨0, NeZero.pos K⟩))
  have hdepth_cand :
      grosQuantileDepth q hq₀ hq μ_y (targetMean / 2) ≤ targetMean / 2 + X_bound := by
    rw [grosQuantileDepth_le_iff]
    refine ⟨Finset.univ, ?_, fun j _ ↦ ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
      nlinarith
    · rw [Real.dist_eq]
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
  obtain ⟨I₀, hI₀, hle₀⟩ := exists_finset_of_grosQuantileDepth q hq₀ hq μ_y μ_star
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
    have hI₀_gt : Nat.floor ((K : ℝ) * q) < I₀.card :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) hq₀)).mpr hI₀
    have hle_clean := (Finset.card_le_card hsub).trans_eq hclean_card
    dsimp only [m] at hle_clean
    omega
  obtain ⟨j₀, hj₀I, hj₀_lt⟩ := hex_corrupt
  have hdist_j₀ : |targetMean - μ_star| ≤ grosQuantileDepth q hq₀ hq μ_y μ_star := by
    have h := hle₀ j₀ hj₀I
    rwa [Real.dist_eq, show μ_y j₀ = targetMean from hblock_corrupt j₀ hj₀_lt] at h
  have hmin : IsGrosQuantileMinimizer q hq₀ hq μ_y μ_star := by
    change IsGrosQuantileMinimizer q hq₀ hq μ_y
      (quantileBlockPartitionEstimator q hq₀ hq ProbabilityTheory.sampleMean y)
    rw [quantileBlockPartitionEstimator_apply]
    exact isGrosQuantileMinimizer_grosQuantileEstimator hq₀ hq μ_y
  have hstar_le : grosQuantileDepth q hq₀ hq μ_y μ_star ≤ targetMean / 2 + X_bound :=
    ((isGrosQuantileMinimizer_iff q hq₀ hq μ_y μ_star).mp hmin (targetMean / 2)).trans
      hdepth_cand
  have habs_le : |targetMean - μ_star| ≤ targetMean / 2 + X_bound := hdist_j₀.trans hstar_le
  have hμ_ge : targetMean / 2 - X_bound ≤ μ_star := by rw [abs_le] at habs_le; linarith
  intro hsub_ball
  have hmem : μ_star ∈ closedBall (0 : ℝ) R := hsub_ball ⟨y, hy_card, rfl⟩
  rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem
  have hR_le : R ≤ max R 0 := le_max_left R 0
  have htarget_def : targetMean = 2 * max R 0 + 2 * X_bound + 4 := rfl
  linarith

/-- Exact minimum-corrupting replacement count `K - Nat.floor ((K : ℝ) * q)` (`= ⌈K * (1 - q)⌉`)
for real block sample means combined by `q`-quantile GROS (`1 / 2 ≤ q < 1`). -/
theorem donohoMinCorruptCount_quantileBlockSampleMean {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1) (x : Fin (K * ℓ) → ℝ) :
    donohoMinCorruptCount
        (quantileBlockPartitionEstimator q (by linarith) hq
          (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x =
      K - Nat.floor ((K : ℝ) * q) := by
  have hm_le_n : K - Nat.floor ((K : ℝ) * q) ≤ K * ℓ :=
    (Nat.sub_le K _).trans (Nat.le_mul_of_pos_right K (NeZero.pos ℓ))
  have hmem : K - Nat.floor ((K : ℝ) * q) ∈
      {m : ℕ | m ≤ K * ℓ ∧
        ¬ IsBreakdownSafe
          (quantileBlockPartitionEstimator q (by linarith) hq
            (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x m} :=
    ⟨hm_le_n, not_isBreakdownSafe_quantileBlockSampleMean_threshold (by linarith) hq x⟩
  refine le_antisymm (Nat.sInf_le hmem) ?_
  refine le_csInf ⟨K - Nat.floor ((K : ℝ) * q), hmem⟩ fun m hm ↦ ?_
  by_contra hlt; push Not at hlt
  exact hm.2 (isBreakdownSafe_quantileBlockPartitionEstimator hq_half hq
    ProbabilityTheory.sampleMean x hlt)

/-- **Exact Donoho–Huber minimum-corrupting breakdown point `(K - ⌊K * q⌋) / n`
(`= ⌈K * (1 - q)⌉ / n`)** for `1 / 2 ≤ q < 1` on real block sample means. -/
theorem donohoMinCorruptPoint_quantileBlockSampleMean {K ℓ : ℕ} [NeZero K] [NeZero ℓ]
    {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1) (x : Fin (K * ℓ) → ℝ) :
    donohoMinCorruptPoint
        (quantileBlockPartitionEstimator q (by linarith) hq
          (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x =
      ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) / ((K * ℓ : ℕ) : ℝ) := by
  rw [donohoMinCorruptPoint_def, donohoMinCorruptCount_quantileBlockSampleMean hq_half hq]

/-- **Counterexample refuting `⌈K / 2⌉ / n` breakdown point for `q ∈ (1/2, 1)` (Remark line 151)**:
for `K = 4`, `ℓ = 1`, `n = 4`, and `q = 3 / 4 ∈ [1 / 2, 1)`, the Donoho minimum-corrupting
breakdown point of `q`-quantile GROS equals `1 / 4`, whereas `⌈K / 2⌉ / n = 2 / 4 = 1 / 2`. -/
theorem not_donohoMinCorruptPoint_quantile_eq_half_ceil :
    let K : ℕ := 4
    let ℓ : ℕ := 1
    let q : ℝ := 3 / 4
    let x : Fin (K * ℓ) → ℝ := fun _ ↦ 0
    donohoMinCorruptPoint
        (quantileBlockPartitionEstimator q (by norm_num) (by norm_num)
          (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x = 1 / 4 ∧
      donohoMinCorruptPoint
          (quantileBlockPartitionEstimator q (by norm_num) (by norm_num)
            (ProbabilityTheory.sampleMean : (Fin ℓ → ℝ) → ℝ)) ∅ x ≠
        (((K + 1) / 2 : ℕ) : ℝ) / ((K * ℓ : ℕ) : ℝ) := by
  let K : ℕ := 4
  let ℓ : ℕ := 1
  let q : ℝ := 3 / 4
  let x : Fin (K * ℓ) → ℝ := fun _ ↦ 0
  have hpt := donohoMinCorruptPoint_quantileBlockSampleMean
    (K := K) (ℓ := ℓ) (q := q) (by norm_num) (by norm_num) x
  have hfl : Nat.floor ((K : ℝ) * q) = 3 := by
    have h4q : (K : ℝ) * q = ((3 : ℕ) : ℝ) := by dsimp only [K, q]; norm_num
    rw [h4q, Nat.floor_natCast]
  rw [hfl] at hpt
  have hval : ((K - 3 : ℕ) : ℝ) / ((K * ℓ : ℕ) : ℝ) = 1 / 4 := by
    dsimp only [K, ℓ]; norm_num
  have hhalf : (((K + 1) / 2 : ℕ) : ℝ) / ((K * ℓ : ℕ) : ℝ) = 1 / 2 := by
    dsimp only [K, ℓ]; norm_num
  refine ⟨hpt.trans hval, ?_⟩
  rw [hpt.trans hval, hhalf]
  norm_num

end QuantileBreakdown

/-! ### 3. Quantile Hoeffding and Sub-Gaussian Concentration + Fixed-`K` Counterexample -/

section QuantileConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- Contrapositive exceedance counting form of `dist_le_two_mul_of_isGrosQuantileMinimizer`:
if `1 / 2 ≤ q < 1` and `2 * t < dist μ_star η`, then at least `K - ⌊K * q⌋` group estimators
exceed distance `t` from `η`. -/
theorem half_succ_quantile_le_card_gt_of_lt_dist_isGrosQuantileMinimizer
    {M : Type*} [PseudoMetricSpace M] {K : ℕ} [NeZero K] {q : ℝ}
    (hq_half : 1 / 2 ≤ q) (hq : q < 1) {μ_grp : Fin K → M} {μ_star η : M} {t : ℝ}
    (hmin : IsGrosQuantileMinimizer q (by linarith) hq μ_grp μ_star)
    (hgt : 2 * t < dist μ_star η) :
    K - Nat.floor ((K : ℝ) * q) ≤
      (Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j) η).card := by
  have hq₀ : 0 ≤ q := by linarith
  have hgood_le :
      (Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) η ≤ t).card ≤
        Nat.floor ((K : ℝ) * q) := by
    by_contra hmaj; push Not at hmaj
    have hcard : (K : ℝ) * q <
        ((Finset.univ.filter fun j : Fin K ↦ dist (μ_grp j) η ≤ t).card : ℝ) :=
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg K) hq₀)).mp hmaj
    have := dist_le_two_mul_of_isGrosQuantileMinimizer hq_half hq hmin hcard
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

/-- **Quantile binomial / Hoeffding concentration bound for `q ∈ [1 / 2, 1)`**: if
`P(dist (μ_grp j) μ > t) ≤ p` independently for `j ∈ Fin K` with
`K * p ≤ K - ⌊K * q⌋`, then
`P(dist (μ_star) μ > 2 * t) ≤ exp (-2 * ((K - ⌊K * q⌋) - K * p)² / K)`. -/
theorem measureReal_gt_two_mul_le_exp_of_isGrosQuantileMinimizer [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {t p : ℝ}
    (hmin : ∀ ω, IsGrosQuantileMinimizer q (by linarith) hq (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ p)
    (hp_le : (K : ℝ) * p ≤ ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ)) :
    P.real {ω | 2 * t < dist (μ_star ω) μ} ≤
      Real.exp (-2 * (((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 / (K : ℝ)) := by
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
  let ε : ℝ := ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) - (K : ℝ) * p
  have hε_nonneg : 0 ≤ ε := sub_nonneg.mpr hp_le
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsub : {ω | 2 * t < dist (μ_star ω) μ} ⊆ {ω | ε ≤ ∑ j : Fin K, W j ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hcard : ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) ≤
        ((Finset.univ.filter fun j : Fin K ↦ t < dist (μ_grp j ω) μ).card : ℝ) := by
      exact_mod_cast half_succ_quantile_le_card_gt_of_lt_dist_isGrosQuantileMinimizer
        hq_half hq (hmin ω) hω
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

/-- Dimension-free quantile Hoeffding corollary for `p ≤ 1 - q`. -/
theorem measureReal_gt_two_mul_le_exp_of_lt_one_sub [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {t p : ℝ}
    (hmin : ∀ ω, IsGrosQuantileMinimizer q (by linarith) hq (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ p)
    (hp_le : p ≤ 1 - q) :
    P.real {ω | 2 * t < dist (μ_star ω) μ} ≤
      Real.exp (-2 * (K : ℝ) * (1 - q - p) ^ 2) := by
  have hq₀ : 0 ≤ q := by linarith
  have hfl_le_K : Nat.floor ((K : ℝ) * q) ≤ K := (floor_mul_lt_of_lt_one hq₀ hq).le
  have hfl_real : (Nat.floor ((K : ℝ) * q) : ℝ) ≤ (K : ℝ) * q :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) hq₀)
  have hcast_sub : ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) =
      (K : ℝ) - (Nat.floor ((K : ℝ) * q) : ℝ) := Nat.cast_sub hfl_le_K
  have hone_sub_le : (K : ℝ) * (1 - q) ≤ ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) := by
    rw [hcast_sub]; linarith
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hKp_le : (K : ℝ) * p ≤ ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) :=
    (mul_le_mul_of_nonneg_left hp_le hK_pos.le).trans hone_sub_le
  have hhoeff := measureReal_gt_two_mul_le_exp_of_isGrosQuantileMinimizer
    hq_half hq hmin hIndep hMeas hp hKp_le
  refine hhoeff.trans (Real.exp_le_exp.mpr ?_)
  have hsub_ge : (K : ℝ) * (1 - q - p) ≤
      ((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) - (K : ℝ) * p := by linarith
  have hsub_nonneg : 0 ≤ (K : ℝ) * (1 - q - p) := mul_nonneg hK_pos.le (by linarith)
  have hsq : ((K : ℝ) * (1 - q - p)) ^ 2 ≤
      (((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 := by nlinarith
  have hdiv : -2 * (((K - Nat.floor ((K : ℝ) * q) : ℕ) : ℝ) - (K : ℝ) * p) ^ 2 / (K : ℝ) ≤
      -2 * ((K : ℝ) * (1 - q - p)) ^ 2 / (K : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) hK_pos.le
  refine hdiv.trans_eq ?_
  field_simp [hK_pos.ne']

private lemma measureReal_dist_gt_sqrt_div_le_half_one_sub [IsFiniteMeasure P]
    {M : Type*} [PseudoMetricSpace M] {Y : Ω → M} {μ : M} {q v : ℝ} (hq : q < 1)
    (hInt : Integrable (fun ω ↦ dist (Y ω) μ ^ 2) P)
    (hv : ∫ ω, dist (Y ω) μ ^ 2 ∂P ≤ v) :
    P.real {ω | Real.sqrt (2 / (1 - q)) * Real.sqrt v < dist (Y ω) μ} ≤ (1 - q) / 2 := by
  have hint_nonneg : 0 ≤ ∫ ω, dist (Y ω) μ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nonneg : 0 ≤ v := hint_nonneg.trans hv
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq
  rcases eq_or_lt_of_le hv_nonneg with rfl | hv_pos
  · have hint_zero : ∫ ω, dist (Y ω) μ ^ 2 ∂P = 0 := le_antisymm hv hint_nonneg
    have hae_zero : (fun ω ↦ dist (Y ω) μ ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) hInt).mp hint_zero
    have hnull : P {ω | Real.sqrt (2 / (1 - q)) * Real.sqrt 0 < dist (Y ω) μ} = 0 := by
      refine measure_mono_null_ae ?_ (ae_iff.mp hae_zero)
      filter_upwards [hae_zero] with ω hω hlt
      simp only [Pi.zero_apply, sq_eq_zero_iff] at hω; simp [hω] at hlt
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; positivity
  · let t : ℝ := Real.sqrt (2 / (1 - q)) * Real.sqrt v
    have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity
    have ht_sq : t ^ 2 = (2 / (1 - q)) * v := by
      dsimp only [t]
      calc
        (Real.sqrt (2 / (1 - q)) * Real.sqrt v) ^ 2 =
            Real.sqrt (2 / (1 - q)) ^ 2 * Real.sqrt v ^ 2 := by ring
        _ = (2 / (1 - q)) * v := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt hv_pos.le]
    have hsub : {ω | t < dist (Y ω) μ} ⊆ {ω | (2 / (1 - q)) * v ≤ dist (Y ω) μ ^ 2} :=
      fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        have hsq : t ^ 2 < dist (Y ω) μ ^ 2 := by nlinarith
        linarith [ht_sq]
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (ae_of_all P fun _ ↦ sq_nonneg _) hInt ((2 / (1 - q)) * v)
    have hle : ((2 / (1 - q)) * v) * P.real {ω | t < dist (Y ω) μ} ≤ v := by
      calc
        ((2 / (1 - q)) * v) * P.real {ω | t < dist (Y ω) μ} ≤
            ((2 / (1 - q)) * v) * P.real {ω | (2 / (1 - q)) * v ≤ dist (Y ω) μ ^ 2} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _)) (by positivity)
        _ ≤ ∫ ω, dist (Y ω) μ ^ 2 ∂P := hmarkov
        _ ≤ v := hv
    have hscale : 0 < (1 - q) / (2 * v) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hle hscale.le
    have h1q_ne : 1 - q ≠ 0 := h1q_pos.ne'
    have hv_ne : v ≠ 0 := hv_pos.ne'
    have hlhs : ((1 - q) / (2 * v)) * (((2 / (1 - q)) * v) * P.real {ω | t < dist (Y ω) μ}) =
        P.real {ω | t < dist (Y ω) μ} := by
      field_simp [h1q_ne, hv_ne]
    have hrhs : ((1 - q) / (2 * v)) * v = (1 - q) / 2 := by
      field_simp [hv_ne]
    linarith

/-- **Sub-Gaussian concentration for general independent group estimators (`q ∈ [1 / 2, 1)`)**:
for `K ≥ 2 * Real.log (δ⁻¹) / (1 - q) ^ 2`, the `q`-quantile GROS minimizer satisfies
`P.real {ω | 2 * Real.sqrt (2 / (1 - q)) * Real.sqrt v < dist (μ_star ω) μ} ≤ δ`. -/
theorem grosQuantile_concentration_unbalanced [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {δ : ℝ}
    (hmin : ∀ ω, IsGrosQuantileMinimizer q (by linarith) hq (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hMeas : ∀ j, AEMeasurable (μ_grp j) P)
    (hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P)
    (hδ : 0 < δ) (hK : 2 * Real.log (δ⁻¹) / (1 - q) ^ 2 ≤ (K : ℝ)) :
    P.real {ω |
      2 * Real.sqrt (2 / (1 - q)) *
        Real.sqrt (Finset.univ.sup' Finset.univ_nonempty
          fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) < dist (μ_star ω) μ} ≤ δ := by
  let v : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P
  let t : ℝ := Real.sqrt (2 / (1 - q)) * Real.sqrt v
  have hp : ∀ j, P.real {ω | t < dist (μ_grp j ω) μ} ≤ (1 - q) / 2 := fun j ↦
    measureReal_dist_gt_sqrt_div_le_half_one_sub hq (hInt j)
      (Finset.le_sup' (fun i ↦ ∫ ω', dist (μ_grp i ω') μ ^ 2 ∂P) (Finset.mem_univ j))
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq
  have h2t : 2 * Real.sqrt (2 / (1 - q)) * Real.sqrt v = 2 * t := by dsimp only [t]; ring
  rw [h2t]
  have hhoeff := measureReal_gt_two_mul_le_exp_of_lt_one_sub
    hq_half hq hmin hIndep hMeas hp (by linarith)
  refine hhoeff.trans ?_
  have hexp_simp : -2 * (K : ℝ) * (1 - q - (1 - q) / 2) ^ 2 = -(K : ℝ) * (1 - q) ^ 2 / 2 := by
    ring
  rw [hexp_simp]
  have h1q_sq_pos : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1q_pos
  have hK_mul : 2 * Real.log (δ⁻¹) ≤ (K : ℝ) * (1 - q) ^ 2 :=
    (div_le_iff₀ h1q_sq_pos).mp hK
  have hle_log : -(K : ℝ) * (1 - q) ^ 2 / 2 ≤ Real.log δ := by
    rw [Real.log_inv] at hK_mul; linarith
  exact (Real.exp_le_exp.mpr hle_log).trans_eq (Real.exp_log hδ)

/-- Balanced sub-Gaussian concentration for identically distributed group estimators
(`q ∈ [1 / 2, 1)`). -/
theorem grosQuantile_concentration_iid_estimators [IsProbabilityMeasure P]
    {M : Type*} [PseudoMetricSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {K : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    {μ_grp : Fin K → Ω → M} {μ : M} {μ_star : Ω → M} {δ : ℝ}
    (j₀ : Fin K)
    (hmin : ∀ ω, IsGrosQuantileMinimizer q (by linarith) hq (fun j ↦ μ_grp j ω) (μ_star ω))
    (hIndep : iIndepFun μ_grp P)
    (hIdent : ∀ j, IdentDistrib (μ_grp j) (μ_grp j₀) P P)
    (hInt₀ : Integrable (fun ω ↦ dist (μ_grp j₀ ω) μ ^ 2) P)
    (hδ : 0 < δ) (hK : 2 * Real.log (δ⁻¹) / (1 - q) ^ 2 ≤ (K : ℝ)) :
    P.real {ω | 2 * Real.sqrt (2 / (1 - q)) *
      Real.sqrt (∫ ω', dist (μ_grp j₀ ω') μ ^ 2 ∂P) < dist (μ_star ω) μ} ≤ δ := by
  have hphi_meas : Measurable (fun x : M ↦ dist x μ ^ 2) :=
    ((continuous_id.dist continuous_const).pow 2).measurable
  have hIdent_sq : ∀ j,
      IdentDistrib (fun ω ↦ dist (μ_grp j ω) μ ^ 2) (fun ω ↦ dist (μ_grp j₀ ω) μ ^ 2) P P :=
    fun j ↦ (hIdent j).comp hphi_meas
  have hInt : ∀ j, Integrable (fun ω ↦ dist (μ_grp j ω) μ ^ 2) P :=
    fun j ↦ (hIdent_sq j).symm.integrable_snd hInt₀
  have hMeas : ∀ j, AEMeasurable (μ_grp j) P := fun j ↦ (hIdent j).aemeasurable_fst
  have hsup_eq :
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) =
        ∫ ω', dist (μ_grp j₀ ω') μ ^ 2 ∂P := by
    refine le_antisymm ?_
      (Finset.le_sup' (fun j ↦ ∫ ω', dist (μ_grp j ω') μ ^ 2 ∂P) (Finset.mem_univ j₀))
    rw [Finset.sup'_le_iff]
    exact fun j _ ↦ (hIdent_sq j).integral_eq.le
  rw [← hsup_eq]
  exact grosQuantile_concentration_unbalanced hq_half hq hmin hIndep hMeas hInt hδ hK

/-- **Theoretical sub-Gaussian concentration bound for `q`-quantile GROS on an i.i.d. sample
split (`1 / 2 ≤ q < 1`)**: for `K ≥ 2 * Real.log (δ⁻¹) / (1 - q) ^ 2` blocks of size `ℓ`,
`P.real {ω | 2 * Real.sqrt (2 / (1 - q)) * Real.sqrt v < dist (μ_star ω) μ} ≤ δ`. -/
theorem grosQuantile_concentration_theoretical [IsProbabilityMeasure P]
    {𝒳 M : Type*} [MeasurableSpace 𝒳] [PseudoMetricSpace M] [MeasurableSpace M]
    [OpensMeasurableSpace M]
    {K ℓ : ℕ} [NeZero K] {q : ℝ} (hq_half : 1 / 2 ≤ q) (hq : q < 1)
    {X : Fin (K * ℓ) → Ω → 𝒳} {est : (Fin ℓ → 𝒳) → M} {μ : M} {μ_star : Ω → M} {δ : ℝ}
    (hIndep : iIndepFun X P)
    (hIdent : ∀ i i', IdentDistrib (X i) (X i') P P)
    (hMeas : ∀ i, AEMeasurable (X i) P)
    (hest : Measurable est)
    (hInt₀ : Integrable (fun ω ↦
      dist (est (sampleBlock (fun i ↦ X i ω) ⟨0, NeZero.pos K⟩)) μ ^ 2) P)
    (hmin : ∀ ω, IsGrosQuantileMinimizer q (by linarith) hq
      (fun j ↦ est (sampleBlock (fun i ↦ X i ω) j)) (μ_star ω))
    (hδ : 0 < δ) (hK : 2 * Real.log (δ⁻¹) / (1 - q) ^ 2 ≤ (K : ℝ)) :
    P.real {ω |
      2 * Real.sqrt (2 / (1 - q)) *
        Real.sqrt (∫ ω',
          dist (est (sampleBlock (fun i ↦ X i ω') ⟨0, NeZero.pos K⟩)) μ ^ 2 ∂P) <
        dist (μ_star ω) μ} ≤ δ := by
  let j₀ : Fin K := ⟨0, NeZero.pos K⟩
  exact grosQuantile_concentration_iid_estimators hq_half hq j₀ hmin
    (iIndepFun_blockEstimator hIndep hMeas hest)
    (fun j ↦ identDistrib_blockEstimator hIndep hIdent hMeas hest j j₀)
    hInt₀ hδ hK

private lemma exp_pos_ge_of_sum_taylor {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x ^ k / (Nat.factorial k : ℝ) ≤ Real.exp x :=
  Real.sum_le_exp_of_nonneg hx n

/-- **Counterexample refuting fixed-`K` concentration for `q ∈ (1 / 2, 1)` (Remark line 151)**:
for `q = 60 / 61 ∈ (1 / 2, 1)`, `K = 61`, `δ = Real.exp (-61 / 8) ∈ (0, 1)` (so
`K = ⌈8 log(δ⁻¹)⌉`), and i.i.d. two-point mean-`0`, variance-`1` variables taking value `9`
with probability `1 / 82` and `-1 / 9` with probability `81 / 82`, every `q`-quantile minimizer
exceeds `4 * √1` from `0` with probability `1 - (81 / 82) ^ 61 > δ`. -/
theorem not_grosQuantile_concentration_fixed_K :
    let q : ℝ := 60 / 61
    let K : ℕ := 61
    let δ : ℝ := Real.exp (-61 / 8)
    let p : unitInterval := ⟨1 / 82, by norm_num, by norm_num⟩
    let P : Measure (Fin K → ℕ) := Measure.pi fun _ : Fin K ↦ Ber((1 : ℕ), 0, p)
    let f : ℕ → ℝ := fun b ↦ if b = 1 then (9 : ℝ) else (-1 / 9 : ℝ)
    let X : Fin K → (Fin K → ℕ) → ℝ := fun j ω ↦ f (ω j)
    let μ_star : (Fin K → ℕ) → ℝ :=
      fun ω ↦ grosQuantileEstimator q (by norm_num) (by norm_num) (fun j ↦ X j ω)
    q ∈ Set.Ioo (1 / 2 : ℝ) 1 ∧
      δ ∈ Set.Ioo 0 1 ∧
      Nat.ceil (8 * Real.log (δ⁻¹)) = K ∧
      IsProbabilityMeasure P ∧
      iIndepFun X P ∧
      (∀ i i', IdentDistrib (X i) (X i') P P) ∧
      (∀ i, ∫ ω, X i ω ∂P = 0) ∧
      (∀ i, ∫ ω, (X i ω - 0) ^ 2 ∂P = 1) ∧
      (∀ ω, IsGrosQuantileMinimizer q (by norm_num) (by norm_num)
        (fun j ↦ X j ω) (μ_star ω)) ∧
      δ < P.real {ω | 4 * Real.sqrt 1 < dist (μ_star ω) 0} := by
  let q : ℝ := 60 / 61
  let K : ℕ := 61
  let δ : ℝ := Real.exp (-61 / 8)
  let p : unitInterval := ⟨1 / 82, by norm_num, by norm_num⟩
  let P : Measure (Fin K → ℕ) := Measure.pi fun _ : Fin K ↦ Ber((1 : ℕ), 0, p)
  let f : ℕ → ℝ := fun b ↦ if b = 1 then (9 : ℝ) else (-1 / 9 : ℝ)
  let X : Fin K → (Fin K → ℕ) → ℝ := fun j ω ↦ f (ω j)
  let μ_star : (Fin K → ℕ) → ℝ :=
    fun ω ↦ grosQuantileEstimator q (by norm_num) (by norm_num) (fun j ↦ X j ω)
  have hq_mem : q ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
    ⟨by dsimp only [q]; norm_num, by dsimp only [q]; norm_num⟩
  have hδ : δ ∈ Set.Ioo 0 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  have hceil : Nat.ceil (8 * Real.log (δ⁻¹)) = K := by
    have hlog : 8 * Real.log (δ⁻¹) = (61 : ℝ) := by
      dsimp only [δ]
      rw [← Real.exp_neg, Real.log_exp]; norm_num
    rw [hlog]; norm_num
  have hP : IsProbabilityMeasure P := inferInstance
  have hindep_nat : iIndepFun (fun (j : Fin K) (ω : Fin K → ℕ) ↦ ω j) P :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hindep : iIndepFun X P :=
    hindep_nat.comp (fun _ ↦ f) (fun _ ↦ Measurable.of_discrete)
  have hlaw_nat : ∀ j : Fin K, HasLaw (fun ω : Fin K → ℕ ↦ ω j) Ber((1 : ℕ), 0, p) P :=
    fun j ↦ (measurePreserving_eval (fun _ : Fin K ↦ Ber((1 : ℕ), 0, p)) j).hasLaw
  have hident : ∀ i i' : Fin K, IdentDistrib (X i) (X i') P P := fun i i' ↦
    ((hlaw_nat i).identDistrib (hlaw_nat i')).comp (Measurable.of_discrete : Measurable f)
  have hP_eq_0 : ∀ j : Fin K, P.real {ω | ω j = 0} = 81 / 82 := fun j ↦ by
    rw [show ({ω : Fin K → ℕ | ω j = 0} : Set (Fin K → ℕ)) = (fun ω ↦ ω j) ⁻¹' {0} from rfl,
      ← map_measureReal_apply (measurable_pi_apply j) MeasurableSet.of_discrete,
      (hlaw_nat j).map_eq]
    rw [bernoulliMeasure_real_apply_of_notMem_of_mem p MeasurableSet.of_discrete
      (by simp) (by simp)]
    norm_num
  have hint_g : ∀ (g : ℕ → ℝ) (j : Fin K),
      ∫ ω, g (ω j) ∂P = (1 / 82 : ℝ) * g 1 + (81 / 82 : ℝ) * g 0 := fun g j ↦ by
    have hlaw_int : ∫ ω, g (ω j) ∂P = ∫ b, g b ∂Ber((1 : ℕ), 0, p) := by
      rw [← integral_map (measurable_pi_apply j).aemeasurable
        (Measurable.of_discrete : Measurable g).aestronglyMeasurable, (hlaw_nat j).map_eq]
    rw [hlaw_int, integral_bernoulliMeasure]
    simp only [smul_eq_mul]; ring
  have hmean : ∀ j : Fin K, ∫ ω, X j ω ∂P = 0 := fun j ↦ by
    change ∫ ω, f (ω j) ∂P = 0
    rw [hint_g f j]
    simp [f]; norm_num
  have hvar : ∀ j : Fin K, ∫ ω, (X j ω - 0) ^ 2 ∂P = 1 := fun j ↦ by
    change ∫ ω, (f (ω j) - 0) ^ 2 ∂P = 1
    rw [hint_g (fun b ↦ (f b - 0) ^ 2) j]
    simp [f]; norm_num
  have hmin_all : ∀ ω, IsGrosQuantileMinimizer q (by norm_num) (by norm_num)
      (fun j ↦ X j ω) (μ_star ω) := fun ω ↦
    isGrosQuantileMinimizer_grosQuantileEstimator (by norm_num) (by norm_num) _
  let Good : Set (Fin K → ℕ) :=
    {ω : Fin K → ℕ | (∀ j, ω j = 0 ∨ ω j = 1) ∧ ∃ j₀, ω j₀ = 1}
  let AllZero : Set (Fin K → ℕ) :=
    {ω : Fin K → ℕ | ∀ j, ω j = 0}
  let Valid : Set (Fin K → ℕ) :=
    {ω : Fin K → ℕ | ∀ j, ω j = 0 ∨ ω j = 1}
  have hGood_sub : Good ⊆ {ω : Fin K → ℕ | 4 * Real.sqrt 1 < dist (μ_star ω) 0} := by
    intro ω ⟨h01, j₀, hj₀⟩
    simp only [Set.mem_ofPred_eq]
    let μ_grp : Fin K → ℝ := fun j ↦ X j ω
    have hdepth_cand : grosQuantileDepth q (by norm_num) (by norm_num) μ_grp (40 / 9 : ℝ) ≤
        41 / 9 := by
      rw [grosQuantileDepth_le_iff]
      refine ⟨Finset.univ, ?_, fun j _ ↦ ?_⟩
      · rw [Finset.card_univ, Fintype.card_fin]
        dsimp only [K, q]; norm_num
      · rw [Real.dist_eq]
        dsimp only [μ_grp, X, f]
        rcases h01 j with h0 | h1
        · rw [h0]; norm_num
        · rw [h1]; norm_num
    have hdepth_star :
        grosQuantileDepth q (by norm_num) (by norm_num) μ_grp (μ_star ω) ≤ 41 / 9 :=
      ((isGrosQuantileMinimizer_iff q (by norm_num) (by norm_num) μ_grp (μ_star ω)).mp
        (hmin_all ω) (40 / 9 : ℝ)).trans hdepth_cand
    obtain ⟨I, hI, hle⟩ :=
      (grosQuantileDepth_le_iff q (by norm_num) (by norm_num) μ_grp (μ_star ω) (41 / 9)).mp
        hdepth_star
    have hI_gt : 60 < I.card := by
      have hreal : (60 : ℝ) < (I.card : ℝ) := by
        have hKq : (K : ℝ) * q = 60 := by dsimp only [K, q]; norm_num
        linarith
      exact_mod_cast hreal
    have hI_le : I.card ≤ 61 := by
      simpa [Fintype.card_fin, K] using Finset.card_le_univ I
    have hI_univ : I = Finset.univ := Finset.eq_univ_of_card I (by simp [K]; omega)
    subst hI_univ
    have hj₀_dist : |9 - μ_star ω| ≤ 41 / 9 := by
      have h := hle j₀ (Finset.mem_univ j₀)
      have hval : μ_grp j₀ = 9 := by simp [μ_grp, X, f, hj₀]
      rwa [Real.dist_eq, hval] at h
    rw [abs_le] at hj₀_dist
    rw [Real.dist_eq, sub_zero, Real.sqrt_one, mul_one]
    have hlt4 : (4 : ℝ) < μ_star ω := by linarith
    exact hlt4.trans_le (le_abs_self _)
  have hae_valid : ∀ᵐ ω ∂P, ω ∈ Valid := by
    change ∀ᵐ ω ∂P, ∀ j, ω j = 0 ∨ ω j = 1
    rw [ae_all_iff]
    intro j
    rw [(hlaw_nat j).ae_iff (Measurable.of_discrete : Measurable fun n : ℕ ↦ n = 0 ∨ n = 1),
      ae_iff]
    exact bernoulliMeasure_apply_of_notMem_of_notMem (x := (1 : ℕ)) (y := (0 : ℕ)) p
      MeasurableSet.of_discrete (by simp) (by simp)
  have hValid_meas : MeasurableSet Valid := by
    rw [show Valid = ⋂ j : Fin K, (Function.eval j) ⁻¹' {n : ℕ | n = 0 ∨ n = 1} by
      ext ω; simp [Valid]]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) MeasurableSet.of_discrete
  have hValid_prob : P.real Valid = 1 := by
    have hcomp : P Validᶜ = 0 := ae_iff.mp hae_valid
    have huniv : P Valid + P Validᶜ = P Set.univ := measure_add_measure_compl hValid_meas
    rw [hcomp, add_zero, IsProbabilityMeasure.measure_univ] at huniv
    rw [measureReal_def, huniv, ENNReal.toReal_one]
  have hValid_eq : Valid = Good ∪ AllZero := by
    ext ω
    simp only [Valid, Good, AllZero, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h01
      by_cases hex : ∃ j₀, ω j₀ = 1
      · exact Or.inl ⟨h01, hex⟩
      · push Not at hex
        refine Or.inr fun j ↦ ?_
        rcases h01 j with h0 | h1
        · exact h0
        · exact absurd h1 (hex j)
    · rintro (⟨h01, _⟩ | hall0) j
      · exact h01 j
      · exact Or.inl (hall0 j)
  have hdisj : Disjoint Good AllZero := by
    rw [Set.disjoint_left]
    rintro ω ⟨_, j₀, hj₀⟩ hall0
    have h0 := hall0 j₀
    omega
  have hAllZero_meas : MeasurableSet AllZero := by
    rw [show AllZero = ⋂ j : Fin K, (Function.eval j) ⁻¹' {0} by ext ω; simp [AllZero]]
    exact MeasurableSet.iInter fun j ↦ (measurable_pi_apply j) MeasurableSet.of_discrete
  have hAllZero_prob : P.real AllZero = (81 / 82 : ℝ) ^ 61 := by
    let E : Fin K → Set (Fin K → ℕ) := fun j ↦ (Function.eval j) ⁻¹' {0}
    have hE_meas : ∀ j, MeasurableSet (E j) := fun j ↦
      (measurable_pi_apply j) MeasurableSet.of_discrete
    have hE_indep : iIndepSet E P :=
      (iIndepSet_iff_meas_biInter hE_meas).mpr fun t ↦
        (iIndepFun_pi (μ := fun _ : Fin K ↦ Ber((1 : ℕ), 0, p))
          (fun _ ↦ aemeasurable_id)).meas_biInter (S := t)
          fun j _ ↦ ⟨{0}, MeasurableSet.of_discrete, rfl⟩
    have hinter_eq : AllZero = ⋂ j ∈ (Finset.univ : Finset (Fin K)), E j := by
      ext ω; simp [AllZero, E]
    have hmeas_inter : P (⋂ j ∈ (Finset.univ : Finset (Fin K)), E j) = ∏ j : Fin K, P (E j) :=
      hE_indep.meas_biInter Finset.univ
    rw [hinter_eq, measureReal_def, hmeas_inter, ENNReal.toReal_prod]
    have hterm : ∀ j : Fin K, (P (E j)).toReal = (81 / 82 : ℝ) := fun j ↦ by
      rw [← measureReal_def]
      exact hP_eq_0 j
    simp_rw [hterm, Finset.prod_const, Finset.card_fin]
    dsimp only [K]
  have hGood_prob : P.real Good = 1 - (81 / 82 : ℝ) ^ 61 := by
    have hunion := measureReal_union (μ := P) hdisj hAllZero_meas
      (measure_ne_top P _) (measure_ne_top P _)
    rw [← hValid_eq, hValid_prob, hAllZero_prob] at hunion
    linarith
  have hterm_gt : δ < 1 - (81 / 82 : ℝ) ^ 61 := by
    have hexp_ge : (145 / 128 : ℝ) ≤ Real.exp (1 / 8) := by
      have hsum := exp_pos_ge_of_sum_taylor (by norm_num : (0 : ℝ) ≤ 1 / 8) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      linarith [show (1 / 8 : ℝ) ^ 0 / ↑(Nat.factorial 0) + (1 / 8 : ℝ) ^ 1 / ↑(Nat.factorial 1) +
        (1 / 8 : ℝ) ^ 2 / ↑(Nat.factorial 2) = 145 / 128 by norm_num]
    have hpow : (145 / 128 : ℝ) ^ 61 ≤ Real.exp (61 / 8) := by
      have h1 : (Real.exp (1 / 8)) ^ 61 = Real.exp (61 / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← h1]
      exact pow_le_pow_left₀ (by norm_num) hexp_ge 61
    have hδ_le : δ ≤ (128 / 145 : ℝ) ^ 61 := by
      have hpos : (0 : ℝ) < (145 / 128 : ℝ) ^ 61 := by positivity
      dsimp only [δ]
      rw [show (-61 / 8 : ℝ) = -(61 / 8) by ring, Real.exp_neg,
        show (128 / 145 : ℝ) ^ 61 = ((145 / 128 : ℝ) ^ 61)⁻¹ by norm_num]
      exact inv_anti₀ hpos hpow
    have hrat : ((128 / 145 : ℝ) ^ 61) < 1 - (81 / 82 : ℝ) ^ 61 := by norm_num
    exact hδ_le.trans_lt hrat
  have hfinal : δ < P.real {ω | 4 * Real.sqrt 1 < dist (μ_star ω) 0} :=
    hterm_gt.trans_le (hGood_prob ▸ measureReal_mono hGood_sub (measure_ne_top P _))
  exact ⟨hq_mem, hδ, hceil, hP, hindep, hident, hmean, hvar, hmin_all, hfinal⟩

end QuantileConcentration

end Papers.arxiv_2402_15442
