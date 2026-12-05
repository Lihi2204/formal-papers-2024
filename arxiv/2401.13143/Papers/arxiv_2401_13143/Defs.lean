module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Roman Vershynin, "Are most Boolean functions determined by low frequencies?", arXiv:2401.13143,
https://arxiv.org/abs/2401.13143 (2024-01-23). Original paper copyright (c) 2024 Roman
Vershynin, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Marginals, Non-Uniqueness, and Low-Frequency Equivalence on the Boolean Cube

Formalization of Section 1 of Roman Vershynin,
"Are most Boolean functions determined by low frequencies?" (`arXiv:2401.13143`):

1. **Section 1.1 — Marginals and non-uniqueness of Boolean distributions and random vectors**:
   uniform distributions on nonempty subsets (`BooleanCube.uniformFinsetPMF`), coordinate
   marginals of probability mass functions (`BooleanCube.marginalPMF`), agreement of marginals up
   to dimension $d$ (`BooleanCube.SameMarginalsUpTo`, `BooleanCube.SameLawMarginalsUpTo`),
   non-uniqueness predicates (`BooleanCube.IsNonUniqueDist`, `BooleanCube.IsNonUniqueSubset`,
   `BooleanCube.IsNonUniqueRV`), pushforward uniqueness transfer
   (`BooleanCube.not_isNonUniqueRV_general`), equivalence between the random-vector and PMF
   notions (`BooleanCube.isNonUniqueRV_iff_isNonUniqueDist`), and the diagonal uniqueness example
   for $2$-dimensional marginals (`BooleanCube.measure_map_eq_of_sameLawMarginalsUpTo_two`,
   `BooleanCube.not_isNonUniqueRV_of_ae_coord_eq`, `BooleanCube.not_isNonUniqueDist_of_coord_eq`).
2. **Section 1.2 — Rademacher/Walsh frequencies, functional marginals, and equivalence**:
   Rademacher coordinate characters (`BooleanCube.rademacher`), functional marginal agreement
   (`BooleanCube.SameFunMarginalsUpTo`), low-frequency Fourier agreement
   (`BooleanCube.SameFreqUpTo`), functional non-uniqueness (`BooleanCube.IsNonUniqueBoolFun`),
   the full equivalence between functional marginals and Walsh–Fourier frequencies up to degree $d$
   (`BooleanCube.sameFunMarginalsUpTo_iff_sameFreqUpTo`), the subset-to-$\{\pm 1\}$-function
   equivalence (`BooleanCube.subsetEquivBoolValuedFun`), and the implication from functional
   non-uniqueness to distributional non-uniqueness
   (`BooleanCube.isNonUniqueDist_of_isNonUniqueBoolFun`,
   `BooleanCube.isNonUniqueSubset_of_isNonUniqueBoolFun`).

## Main declarations

- `BooleanCube.uniformFinsetPMF`, `BooleanCube.marginalPMF`, `BooleanCube.SameMarginalsUpTo`,
  `BooleanCube.IsNonUniqueDist`, `BooleanCube.IsNonUniqueSubset`,
  `BooleanCube.not_isNonUniqueSubset_empty`.
- `BooleanCube.SameLawMarginalsUpTo`, `BooleanCube.IsNonUniqueRV`,
  `BooleanCube.not_isNonUniqueRV_general`, `BooleanCube.isNonUniqueRV_iff_isNonUniqueDist`.
- `BooleanCube.measure_map_eq_of_sameLawMarginalsUpTo_two`,
  `BooleanCube.not_isNonUniqueRV_of_ae_coord_eq`, `BooleanCube.not_isNonUniqueDist_of_coord_eq`.
- `BooleanCube.rademacher`, `BooleanCube.rademacher_eq_walshChar_singleton`,
  `BooleanCube.prod_rademacher_eq_walshChar`, `BooleanCube.SameFunMarginalsUpTo`,
  `BooleanCube.SameFreqUpTo`, `BooleanCube.IsNonUniqueBoolFun`,
  `BooleanCube.sameFunMarginalsUpTo_iff_sameFreqUpTo`.
- `BooleanCube.subsetEquivBoolValuedFun`, `BooleanCube.isNonUniqueDist_of_isNonUniqueBoolFun`,
  `BooleanCube.isNonUniqueSubset_of_isNonUniqueBoolFun`.

## Source correspondence

All references are to `nonuniqueness-final.tex` (Section 1):
- Section 1.1 (`Uniqueness of Boolean data`, lines 122–153):
  - Marginal distributions and non-uniqueness: `BooleanCube.uniformFinsetPMF`,
    `BooleanCube.marginalPMF`, `BooleanCube.SameMarginalsUpTo`, `BooleanCube.IsNonUniqueDist`,
    `BooleanCube.IsNonUniqueSubset`, `BooleanCube.SameLawMarginalsUpTo`,
    `BooleanCube.IsNonUniqueRV`, `BooleanCube.not_isNonUniqueRV_general`,
    `BooleanCube.isNonUniqueRV_iff_isNonUniqueDist`.
  - Example `\label{ex: unique}` (lines 134–136):
    `BooleanCube.measure_map_eq_of_sameLawMarginalsUpTo_two`,
    `BooleanCube.not_isNonUniqueRV_of_ae_coord_eq`, `BooleanCube.not_isNonUniqueDist_of_coord_eq`.
- Section 1.2 (`Uniqueness of Boolean functions`, lines 154–213):
  - Rademacher and Walsh functions `\label{eq: Walsh}` (lines 166–180):
    `BooleanCube.rademacher`, `BooleanCube.rademacher_eq_walshChar_singleton`,
    `BooleanCube.prod_rademacher_eq_walshChar` (reusing `BooleanFunction.walshChar`,
    `BooleanFunction.fourierCoeff`, and `BooleanFunction.cubeInner`).
  - Functional marginals, frequencies, and equivalence (lines 156–209):
    `BooleanCube.SameFunMarginalsUpTo`, `BooleanCube.SameFreqUpTo`,
    `BooleanCube.IsNonUniqueBoolFun`, `BooleanCube.sameFunMarginalsUpTo_iff_sameFreqUpTo`,
    `BooleanCube.subsetEquivBoolValuedFun`, `BooleanCube.isNonUniqueDist_of_isNonUniqueBoolFun`,
    `BooleanCube.isNonUniqueSubset_of_isNonUniqueBoolFun`.

## Formalization Notes

Minor display typo in `nonuniqueness-final.tex` (Section 1.2,
line 206): the general fiber-indicator product prints `((1 + \tau_d r_{i_1})/d)` instead of
`((1 + \tau_d r_{i_d})/2)`; `BooleanCube.sameFunMarginalsUpTo_iff_sameFreqUpTo` formalizes the
exact product $\prod_{j \in J} (1 + \sigma(\tau_j) r_j) / 2$.
-/

@[expose] public section

noncomputable section

namespace BooleanCube

open MeasureTheory
open scoped BigOperators ENNReal

/-! ### Uniform Distributions, Marginals, and Non-Uniqueness of Boolean Distributions -/

section Distributions

/-- Uniform probability mass function on a nonempty finite set $S$. -/
def uniformFinsetPMF {α : Type*} (S : Finset α) (hS : S.Nonempty) : PMF α :=
  PMF.ofFinset ((S : Set α).indicator fun _ ↦ (S.card : ℝ≥0∞)⁻¹) S
    (by
      rw [Finset.sum_congr rfl fun θ hθ ↦ Set.indicator_of_mem hθ _, Finset.sum_const,
        nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
        (ENNReal.natCast_ne_top _))
    (fun θ hθ ↦ Set.indicator_of_notMem hθ _)

/-- Definitional unfolding of `BooleanCube.uniformFinsetPMF`. -/
lemma uniformFinsetPMF_def {α : Type*} (S : Finset α) (hS : S.Nonempty) :
    uniformFinsetPMF S hS =
      PMF.ofFinset ((S : Set α).indicator fun _ ↦ (S.card : ℝ≥0∞)⁻¹) S
        (by
          rw [Finset.sum_congr rfl fun θ hθ ↦ Set.indicator_of_mem hθ _, Finset.sum_const,
            nsmul_eq_mul]
          exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hS.card_ne_zero)
            (ENNReal.natCast_ne_top _))
        (fun θ hθ ↦ Set.indicator_of_notMem hθ _) :=
  rfl

/-- Evaluation of `BooleanCube.uniformFinsetPMF` on an element inside $S$. -/
lemma uniformFinsetPMF_apply_of_mem {α : Type*} {S : Finset α} {hS : S.Nonempty} {θ : α}
    (hθ : θ ∈ S) : uniformFinsetPMF S hS θ = (S.card : ℝ≥0∞)⁻¹ := by
  rw [uniformFinsetPMF_def, PMF.ofFinset_apply, Set.indicator_of_mem hθ]

/-- Evaluation of `BooleanCube.uniformFinsetPMF` on an element outside $S$. -/
lemma uniformFinsetPMF_apply_of_notMem {α : Type*} {S : Finset α} {hS : S.Nonempty} {θ : α}
    (hθ : θ ∉ S) : uniformFinsetPMF S hS θ = 0 := by
  rw [uniformFinsetPMF_def, PMF.ofFinset_apply, Set.indicator_of_notMem hθ]

/-- Evaluation of `BooleanCube.uniformFinsetPMF` at any point. -/
@[simp, grind =]
lemma uniformFinsetPMF_apply {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (θ : α) : uniformFinsetPMF S hS θ = if θ ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hθ : θ ∈ S
  · simp [uniformFinsetPMF_apply_of_mem hθ, hθ]
  · simp [uniformFinsetPMF_apply_of_notMem hθ, hθ]

/-- Support of `BooleanCube.uniformFinsetPMF S hS` equals $S$. -/
@[simp]
lemma support_uniformFinsetPMF {α : Type*} (S : Finset α) (hS : S.Nonempty) :
    (uniformFinsetPMF S hS).support = S := by
  ext θ
  rw [PMF.mem_support_iff, Finset.mem_coe]
  by_cases hθ : θ ∈ S
  · simp [uniformFinsetPMF_apply_of_mem hθ, hθ]
  · simp [uniformFinsetPMF_apply_of_notMem hθ, hθ]

/-- Real-valued point mass of `BooleanCube.uniformFinsetPMF S hS`. -/
lemma uniformFinsetPMF_toReal_apply {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty)
    (θ : α) : (uniformFinsetPMF S hS θ).toReal = if θ ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  by_cases hθ : θ ∈ S
  · simp [hθ, ENNReal.toReal_inv]
  · simp [hθ]

/-- The $J$-coordinate marginal of a probability mass function $\mu$ on $\{0, 1\}^p$. -/
def marginalPMF {p : ℕ} (J : Finset (Fin p)) (μ : PMF (Fin p → Bool)) : PMF (J → Bool) :=
  μ.map J.restrict

/-- Definitional unfolding of `BooleanCube.marginalPMF`. -/
lemma marginalPMF_def {p : ℕ} (J : Finset (Fin p)) (μ : PMF (Fin p → Bool)) :
    marginalPMF J μ = μ.map J.restrict :=
  rfl

/-- Evaluation of `BooleanCube.marginalPMF J μ` at $\tau : J \to \mathrm{Bool}$ as a fiber sum. -/
@[simp, grind =]
lemma marginalPMF_apply {p : ℕ} (J : Finset (Fin p)) (μ : PMF (Fin p → Bool)) (τ : J → Bool) :
    marginalPMF J μ τ =
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), μ θ := by
  classical
  rw [marginalPMF_def, PMF.map_apply, tsum_fintype, Finset.sum_filter]
  refine Finset.sum_congr rfl fun θ _ ↦ ?_
  by_cases h : J.restrict θ = τ
  · simp [h]
  · simp [h, Ne.symm h]

/-- The measure associated to `BooleanCube.marginalPMF J μ` is the pushforward of `μ.toMeasure`
along `J.restrict`. -/
lemma toMeasure_marginalPMF {p : ℕ} (J : Finset (Fin p)) (μ : PMF (Fin p → Bool)) :
    (marginalPMF J μ).toMeasure = μ.toMeasure.map J.restrict := by
  rw [marginalPMF_def]
  exact (PMF.toMeasure_map J.restrict μ
    (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)).symm

/-- Predicate asserting that two PMFs $\mu, \nu$ on $\{0, 1\}^p$ have identical marginals on all
coordinate subsets $J$ of cardinality at most $d$. -/
def SameMarginalsUpTo {p : ℕ} (d : ℕ) (μ ν : PMF (Fin p → Bool)) : Prop :=
  ∀ J : Finset (Fin p), J.card ≤ d → marginalPMF J μ = marginalPMF J ν

/-- Definitional unfolding of `BooleanCube.SameMarginalsUpTo`. -/
lemma sameMarginalsUpTo_def {p : ℕ} (d : ℕ) (μ ν : PMF (Fin p → Bool)) :
    SameMarginalsUpTo d μ ν =
      (∀ J : Finset (Fin p), J.card ≤ d → marginalPMF J μ = marginalPMF J ν) :=
  rfl

/-- Characterization of `BooleanCube.SameMarginalsUpTo`. -/
@[simp, grind =]
lemma sameMarginalsUpTo_iff {p : ℕ} {d : ℕ} {μ ν : PMF (Fin p → Bool)} :
    SameMarginalsUpTo d μ ν ↔
      ∀ J : Finset (Fin p), J.card ≤ d → marginalPMF J μ = marginalPMF J ν :=
  Iff.rfl

/-- Predicate asserting that a PMF $\mu$ on $\{0, 1\}^p$ is non-unique with respect to marginals
up to dimension $d$: there exists $\nu$ with the same marginals up to dimension $d$ and
$\nu(\theta) \ne \mu(\theta)$ for every $\theta \in \{0, 1\}^p$. -/
def IsNonUniqueDist {p : ℕ} (d : ℕ) (μ : PMF (Fin p → Bool)) : Prop :=
  ∃ ν : PMF (Fin p → Bool), SameMarginalsUpTo d μ ν ∧ ∀ θ : Fin p → Bool, ν θ ≠ μ θ

/-- Definitional unfolding of `BooleanCube.IsNonUniqueDist`. -/
lemma isNonUniqueDist_def {p : ℕ} (d : ℕ) (μ : PMF (Fin p → Bool)) :
    IsNonUniqueDist d μ =
      (∃ ν : PMF (Fin p → Bool), SameMarginalsUpTo d μ ν ∧ ∀ θ : Fin p → Bool, ν θ ≠ μ θ) :=
  rfl

/-- Characterization of `BooleanCube.IsNonUniqueDist`. -/
lemma isNonUniqueDist_iff {p : ℕ} {d : ℕ} {μ : PMF (Fin p → Bool)} :
    IsNonUniqueDist d μ ↔
      ∃ ν : PMF (Fin p → Bool), SameMarginalsUpTo d μ ν ∧ ∀ θ : Fin p → Bool, ν θ ≠ μ θ :=
  Iff.rfl

/-- Predicate asserting that a finite subset $S \subseteq \{0, 1\}^p$ is nonempty and its uniform
distribution is non-unique with respect to marginals up to dimension $d$. -/
def IsNonUniqueSubset {p : ℕ} (d : ℕ) (S : Finset (Fin p → Bool)) : Prop :=
  ∃ hS : S.Nonempty, IsNonUniqueDist d (uniformFinsetPMF S hS)

/-- Definitional unfolding of `BooleanCube.IsNonUniqueSubset`. -/
lemma isNonUniqueSubset_def {p : ℕ} (d : ℕ) (S : Finset (Fin p → Bool)) :
    IsNonUniqueSubset d S = (∃ hS : S.Nonempty, IsNonUniqueDist d (uniformFinsetPMF S hS)) :=
  rfl

/-- Characterization of `BooleanCube.IsNonUniqueSubset`. -/
@[simp, grind =]
lemma isNonUniqueSubset_iff {p : ℕ} {d : ℕ} {S : Finset (Fin p → Bool)} :
    IsNonUniqueSubset d S ↔ ∃ hS : S.Nonempty, IsNonUniqueDist d (uniformFinsetPMF S hS) :=
  Iff.rfl

/-- The empty subset is never non-unique because it carries no uniform probability distribution. -/
lemma not_isNonUniqueSubset_empty {p : ℕ} (d : ℕ) :
    ¬ IsNonUniqueSubset d (∅ : Finset (Fin p → Bool)) := by
  simp

end Distributions

/-! ### Random-Vector Marginals, Non-Uniqueness, and Diagonal Uniqueness Example -/

section RandomVectors

/-- Predicate asserting that random vectors $X$ and $Y$ in $\{0, 1\}^p$ have the same
$J$-coordinate marginal laws for every $J \subseteq \mathrm{Fin}\,p$ with $|J| \le d$. -/
def SameLawMarginalsUpTo {Ω Ω' : Type*} {p : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (d : ℕ) (μ : Measure Ω) (X : Ω → (Fin p → Bool))
    (μ' : Measure Ω') (Y : Ω' → (Fin p → Bool)) : Prop :=
  ∀ J : Finset (Fin p), J.card ≤ d →
    Measure.map (fun ω ↦ J.restrict (X ω)) μ = Measure.map (fun ω' ↦ J.restrict (Y ω')) μ'

/-- Definitional unfolding of `BooleanCube.SameLawMarginalsUpTo`. -/
lemma sameLawMarginalsUpTo_def {Ω Ω' : Type*} {p : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (d : ℕ) (μ : Measure Ω) (X : Ω → (Fin p → Bool))
    (μ' : Measure Ω') (Y : Ω' → (Fin p → Bool)) :
    SameLawMarginalsUpTo d μ X μ' Y =
      (∀ J : Finset (Fin p), J.card ≤ d →
        Measure.map (fun ω ↦ J.restrict (X ω)) μ =
          Measure.map (fun ω' ↦ J.restrict (Y ω')) μ') :=
  rfl

/-- Characterization of `BooleanCube.SameLawMarginalsUpTo`. -/
@[simp, grind =]
lemma sameLawMarginalsUpTo_iff {Ω Ω' : Type*} {p d : ℕ} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {X : Ω → (Fin p → Bool)} {μ' : Measure Ω'} {Y : Ω' → (Fin p → Bool)} :
    SameLawMarginalsUpTo d μ X μ' Y ↔
      ∀ J : Finset (Fin p), J.card ≤ d →
        Measure.map (fun ω ↦ J.restrict (X ω)) μ =
          Measure.map (fun ω' ↦ J.restrict (Y ω')) μ' :=
  Iff.rfl

/-- Predicate asserting that a random vector $X : \Omega \to \{0, 1\}^p$ under $\mu$ is
non-unique with respect to marginals up to dimension $d$. -/
def IsNonUniqueRV {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    (d : ℕ) (μ : Measure Ω) (X : Ω → (Fin p → Bool)) : Prop :=
  ∃ (μ' : Measure (Fin p → Bool)) (_ : IsProbabilityMeasure μ'),
    SameLawMarginalsUpTo d μ X μ' id ∧ ∀ θ : Fin p → Bool, μ' {θ} ≠ μ (X ⁻¹' {θ})

/-- Definitional unfolding of `BooleanCube.IsNonUniqueRV`. -/
lemma isNonUniqueRV_def {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    (d : ℕ) (μ : Measure Ω) (X : Ω → (Fin p → Bool)) :
    IsNonUniqueRV d μ X =
      (∃ (μ' : Measure (Fin p → Bool)) (_ : IsProbabilityMeasure μ'),
        SameLawMarginalsUpTo d μ X μ' id ∧ ∀ θ : Fin p → Bool, μ' {θ} ≠ μ (X ⁻¹' {θ})) :=
  rfl

/-- Characterization of `BooleanCube.IsNonUniqueRV`. -/
lemma isNonUniqueRV_iff {Ω : Type*} {p d : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → (Fin p → Bool)} :
    IsNonUniqueRV d μ X ↔
      ∃ (μ' : Measure (Fin p → Bool)) (_ : IsProbabilityMeasure μ'),
        SameLawMarginalsUpTo d μ X μ' id ∧ ∀ θ : Fin p → Bool, μ' {θ} ≠ μ (X ⁻¹' {θ}) :=
  Iff.rfl

private lemma measurable_restrict {p : ℕ} (J : Finset (Fin p)) :
    Measurable (J.restrict : (Fin p → Bool) → (J → Bool)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply j.1

private lemma map_restrict_map {Ω : Type*} {p : ℕ} [MeasurableSpace Ω]
    {μ : Measure Ω} {J : Finset (Fin p)} {X : Ω → (Fin p → Bool)} (hX : Measurable X) :
    Measure.map J.restrict (Measure.map X μ) = Measure.map (fun ω ↦ J.restrict (X ω)) μ :=
  Measure.map_map (measurable_restrict J) hX

/-- Uniqueness of $X$ against laws on $\{0, 1\}^p$ transfers via pushforward to any measurable
random vector $Y$ on an arbitrary probability space $(\Omega', \mu')$. -/
theorem not_isNonUniqueRV_general {Ω Ω' : Type*} {p d : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : Ω → (Fin p → Bool)} {Y : Ω' → (Fin p → Bool)}
    (huniq : ¬ IsNonUniqueRV d μ X) (hY : Measurable Y)
    (hmarg : SameLawMarginalsUpTo d μ X μ' Y) :
    ∃ θ : Fin p → Bool, μ' (Y ⁻¹' {θ}) = μ (X ⁻¹' {θ}) := by
  by_contra! hne
  apply huniq
  refine ⟨Measure.map Y μ', inferInstance, fun J hJ ↦ ?_, fun θ ↦ ?_⟩
  · rw [hmarg J hJ, ← map_restrict_map hY]
    rfl
  · rw [Measure.map_apply hY (measurableSet_singleton θ)]
    exact hne θ

/-- Random-vector non-uniqueness of a measurable vector $X : \Omega \to \{0, 1\}^p$ is equivalent
to distributional non-uniqueness of its law `(Measure.map X μ).toPMF`. -/
theorem isNonUniqueRV_iff_isNonUniqueDist {Ω : Type*} {p d : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → (Fin p → Bool)} (hX : Measurable X) :
    IsNonUniqueRV d μ X ↔ IsNonUniqueDist d (Measure.map X μ).toPMF := by
  constructor
  · rintro ⟨μ', hμ', hmarg, hne⟩
    refine ⟨μ'.toPMF, fun J hJ ↦ ?_, fun θ ↦ ?_⟩
    · rw [← PMF.toMeasure_inj, toMeasure_marginalPMF, toMeasure_marginalPMF,
        Measure.toPMF_toMeasure, Measure.toPMF_toMeasure, map_restrict_map hX]
      exact hmarg J hJ
    · rw [Measure.toPMF_apply, Measure.toPMF_apply,
        Measure.map_apply hX (measurableSet_singleton θ)]
      exact hne θ
  · rintro ⟨ν, hmarg, hne⟩
    refine ⟨ν.toMeasure, inferInstance, fun J hJ ↦ ?_, fun θ ↦ ?_⟩
    · have hm := congr_arg PMF.toMeasure (hmarg J hJ)
      rw [toMeasure_marginalPMF, toMeasure_marginalPMF, Measure.toPMF_toMeasure,
        map_restrict_map hX] at hm
      exact hm
    · rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton θ),
        ← Measure.map_apply hX (measurableSet_singleton θ), ← Measure.toPMF_apply]
      exact hne θ

/-- **Diagonal uniqueness law**: for measurable random vectors $X : \Omega \to \{0, 1\}^p$
and $Y : \Omega' \to \{0, 1\}^p$ on probability spaces $(\Omega, \mu)$ and $(\Omega', \mu')$,
if $X_i = X_j$ $\mu$-almost surely for all $i, j \in \mathrm{Fin}\,p$ and $X, Y$ have the same
marginals up to dimension $2$, then $Y$ and $X$ have the same distribution. -/
theorem measure_map_eq_of_sameLawMarginalsUpTo_two {Ω Ω' : Type*} {p : ℕ}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : Ω → (Fin p → Bool)} {Y : Ω' → (Fin p → Bool)}
    (hX : Measurable X) (hY : Measurable Y)
    (hdiag : ∀ i j : Fin p, ∀ᵐ ω ∂μ, X ω i = X ω j)
    (hmarg : SameLawMarginalsUpTo 2 μ X μ' Y) :
    Measure.map Y μ' = Measure.map X μ := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · refine Measure.ext fun s _ ↦ ?_
    have hs : s = ∅ ∨ s = Set.univ := by
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · exact Or.inl rfl
      · refine Or.inr (Set.eq_univ_of_forall fun y ↦ ?_)
        rwa [Subsingleton.elim y x]
    rcases hs with rfl | rfl <;> simp
  · have hdiagY : ∀ i j : Fin p, ∀ᵐ ω' ∂μ', Y ω' i = Y ω' j := fun i j ↦ by
      classical
      let J : Finset (Fin p) := {i, j}
      have hJ : J.card ≤ 2 := Finset.card_le_two
      let A : Set (J → Bool) := {τ | τ ⟨i, by simp [J]⟩ = τ ⟨j, by simp [J]⟩}
      have hAX : (Measure.map (fun ω ↦ J.restrict (X ω)) μ) A = 1 := by
        rw [← map_restrict_map hX, Measure.map_apply (measurable_restrict J) .of_discrete,
          Measure.map_apply hX (measurableSet_preimage (measurable_restrict J) .of_discrete)]
        exact (ae_iff_prob_eq_one (Measurable.of_discrete.comp hX)).mp (hdiag i j)
      have hAY : (Measure.map (fun ω' ↦ J.restrict (Y ω')) μ') A = 1 := by
        rw [← hmarg J hJ, hAX]
      rw [← map_restrict_map hY, Measure.map_apply (measurable_restrict J) .of_discrete,
        Measure.map_apply hY (measurableSet_preimage (measurable_restrict J) .of_discrete)] at hAY
      exact (ae_iff_prob_eq_one (Measurable.of_discrete.comp hY)).mpr hAY
    have haeX : ∀ᵐ ω ∂μ, ∀ i j : Fin p, X ω i = X ω j := ae_all_iff.mpr fun i ↦
      ae_all_iff.mpr fun j ↦ hdiag i j
    have haeY : ∀ᵐ ω' ∂μ', ∀ i j : Fin p, Y ω' i = Y ω' j := ae_all_iff.mpr fun i ↦
      ae_all_iff.mpr fun j ↦ hdiagY i j
    let i₀ : Fin p := ⟨0, hp⟩
    let J₀ : Finset (Fin p) := {i₀}
    have hJ₀ : J₀.card ≤ 2 := by simp [J₀]
    rw [← (Measure.map Y μ').toPMF_toMeasure, ← (Measure.map X μ).toPMF_toMeasure]
    congr 1
    ext θ
    rw [Measure.toPMF_apply, Measure.toPMF_apply,
      Measure.map_apply hY (measurableSet_singleton θ),
      Measure.map_apply hX (measurableSet_singleton θ)]
    by_cases hconst : ∀ i : Fin p, θ i = θ i₀
    · have hθ : θ = fun _ ↦ θ i₀ := funext hconst
      have heqX : μ {ω | X ω = θ} = μ {ω | X ω i₀ = θ i₀} := by
        refine measure_congr ?_
        filter_upwards [haeX] with ω hω
        refine ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ ?_⟩
        rw [hθ, hω i i₀, h]
      have heqY : μ' {ω' | Y ω' = θ} = μ' {ω' | Y ω' i₀ = θ i₀} := by
        refine measure_congr ?_
        filter_upwards [haeY] with ω' hω'
        refine ⟨fun h ↦ by rw [h], fun h ↦ funext fun i ↦ ?_⟩
        rw [hθ, hω' i i₀, h]
      have h1 := congr_arg (fun m : Measure (J₀ → Bool) ↦ m {fun _ ↦ θ i₀}) (hmarg J₀ hJ₀)
      rw [← map_restrict_map hX, ← map_restrict_map hY,
        Measure.map_apply (measurable_restrict J₀) (measurableSet_singleton _),
        Measure.map_apply (measurable_restrict J₀) (measurableSet_singleton _),
        Measure.map_apply hX (measurableSet_preimage (measurable_restrict J₀)
          (measurableSet_singleton _)),
        Measure.map_apply hY (measurableSet_preimage (measurable_restrict J₀)
          (measurableSet_singleton _))] at h1
      have hpreX : (fun ω ↦ J₀.restrict (X ω)) ⁻¹' {fun _ ↦ θ i₀} = {ω | X ω i₀ = θ i₀} := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
        refine ⟨fun h ↦ h ⟨i₀, Finset.mem_singleton_self i₀⟩, fun h ⟨j, hj⟩ ↦ ?_⟩
        cases Finset.mem_singleton.mp hj
        exact h
      have hpreY : (fun ω' ↦ J₀.restrict (Y ω')) ⁻¹' {fun _ ↦ θ i₀} = {ω' | Y ω' i₀ = θ i₀} := by
        ext ω'
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
        refine ⟨fun h ↦ h ⟨i₀, Finset.mem_singleton_self i₀⟩, fun h ⟨j, hj⟩ ↦ ?_⟩
        cases Finset.mem_singleton.mp hj
        exact h
      change μ (X ⁻¹' (J₀.restrict ⁻¹' {fun _ ↦ θ i₀})) =
        μ' (Y ⁻¹' (J₀.restrict ⁻¹' {fun _ ↦ θ i₀})) at h1
      change (X ⁻¹' (J₀.restrict ⁻¹' {fun _ ↦ θ i₀})) = {ω | X ω i₀ = θ i₀} at hpreX
      change (Y ⁻¹' (J₀.restrict ⁻¹' {fun _ ↦ θ i₀})) = {ω' | Y ω' i₀ = θ i₀} at hpreY
      rw [hpreX, hpreY] at h1
      change μ' {ω' | Y ω' = θ} = μ {ω | X ω = θ}
      rw [heqY, heqX, h1]
    · push Not at hconst
      obtain ⟨j, hj⟩ := hconst
      have hzeroX : μ (X ⁻¹' {θ}) = 0 := by
        refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp haeX)
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω
        simp only [Set.mem_ofPred_eq, not_forall]
        exact ⟨j, i₀, fun h ↦ hj (by rw [← hω, h])⟩
      have hzeroY : μ' (Y ⁻¹' {θ}) = 0 := by
        refine measure_mono_null (fun ω' hω' ↦ ?_) (ae_iff.mp haeY)
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω'
        simp only [Set.mem_ofPred_eq, not_forall]
        exact ⟨j, i₀, fun h ↦ hj (by rw [← hω', h])⟩
      rw [hzeroY, hzeroX]

/-- **Diagonal uniqueness (random-vector form)**: for a measurable random vector
$X : \Omega \to \{0, 1\}^p$ on a probability space $(\Omega, \mu)$, if $X_i = X_j$ $\mu$-almost
surely for all $i, j$, then $X$ is unique with respect to marginals up to dimension $2$. -/
theorem not_isNonUniqueRV_of_ae_coord_eq {Ω : Type*} {p : ℕ}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → (Fin p → Bool)} (hX : Measurable X)
    (hdiag : ∀ i j : Fin p, ∀ᵐ ω ∂μ, X ω i = X ω j) :
    ¬ IsNonUniqueRV 2 μ X := by
  rintro ⟨μ', hμ', hmarg, hne⟩
  have hlaw := measure_map_eq_of_sameLawMarginalsUpTo_two hX measurable_id hdiag hmarg
  rw [Measure.map_id] at hlaw
  let θ₀ : Fin p → Bool := fun _ ↦ false
  have hsing := congr_arg (fun m : Measure (Fin p → Bool) ↦ m {θ₀}) hlaw
  rw [Measure.map_apply hX (measurableSet_singleton θ₀)] at hsing
  exact hne θ₀ hsing

/-- **Diagonal uniqueness (distribution form)**: if a PMF $\mu$ on $\{0, 1\}^p$ is supported on
the diagonal $\{\theta \mid \forall i\, j,\, \theta_i = \theta_j\}$, then $\mu$ is unique with
respect to marginals up to dimension $2$. -/
theorem not_isNonUniqueDist_of_coord_eq {p : ℕ} {μ : PMF (Fin p → Bool)}
    (hdiag : ∀ θ ∈ μ.support, ∀ i j : Fin p, θ i = θ j) :
    ¬ IsNonUniqueDist 2 μ := by
  have hμ : (Measure.map (id : (Fin p → Bool) → _) μ.toMeasure).toPMF = μ := by
    ext θ
    rw [Measure.toPMF_apply, Measure.map_id,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [← hμ, ← isNonUniqueRV_iff_isNonUniqueDist measurable_id]
  refine not_isNonUniqueRV_of_ae_coord_eq measurable_id fun i j ↦ ?_
  rw [ae_iff, PMF.toMeasure_apply_eq_zero_iff _ (MeasurableSet.of_discrete)]
  exact Set.disjoint_left.mpr fun θ hθ hne ↦ hne (hdiag θ hθ i j)

end RandomVectors

/-! ### Rademacher/Walsh Frequencies, Functional Marginals, and Equivalence -/

section Frequencies

local notation "σ" => CommunicationComplexity.boolSign

private lemma sum_instFintypeBoolCube_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → Bool) → ℝ) :
    @Finset.sum (ι → Bool) ℝ _ (@Finset.univ (ι → Bool) BooleanFunction.instFintypeBoolCube) g =
      @Finset.sum (ι → Bool) ℝ _ (@Finset.univ (ι → Bool) Pi.instFintype) g := by
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp [@Finset.mem_univ _ BooleanFunction.instFintypeBoolCube, @Finset.mem_univ _ Pi.instFintype]

/-- The $j$-th Rademacher function $r_j(\theta) := \sigma(\theta_j) \in \{1, -1\}$ on the
Boolean cube. -/
def rademacher {p : ℕ} (j : Fin p) (θ : Fin p → Bool) : ℝ :=
  σ (θ j)

/-- Definitional unfolding of `BooleanCube.rademacher`. -/
lemma rademacher_def {p : ℕ} (j : Fin p) (θ : Fin p → Bool) :
    rademacher j θ = σ (θ j) :=
  rfl

/-- Evaluation of `BooleanCube.rademacher`. -/
@[simp, grind =]
lemma rademacher_apply {p : ℕ} (j : Fin p) (θ : Fin p → Bool) :
    rademacher j θ = σ (θ j) :=
  rfl

/-- Each Rademacher function equals the singleton Walsh character
`BooleanFunction.walshChar {j}`. -/
lemma rademacher_eq_walshChar_singleton {p : ℕ} (j : Fin p) (θ : Fin p → Bool) :
    rademacher j θ = BooleanFunction.walshChar {j} θ := by
  simp [BooleanFunction.walshChar_singleton]

/-- Product of Rademacher functions over $J$ equals `BooleanFunction.walshChar J`. -/
lemma prod_rademacher_eq_walshChar {p : ℕ} (J : Finset (Fin p)) (θ : Fin p → Bool) :
    (∏ j ∈ J, rademacher j θ) = BooleanFunction.walshChar J θ := by
  rw [BooleanFunction.walshChar_def]
  rfl

/-- Predicate asserting that $f, f' : \{0, 1\}^p \to \mathbb{R}$ have identical fiber sums on all
coordinate cylinders $J.\mathrm{restrict}\,\theta = \tau$ with $|J| \le d$. -/
def SameFunMarginalsUpTo {p : ℕ} (d : ℕ) (f f' : (Fin p → Bool) → ℝ) : Prop :=
  ∀ (J : Finset (Fin p)) (τ : J → Bool), J.card ≤ d →
    (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), f θ) =
      ∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), f' θ

/-- Definitional unfolding of `BooleanCube.SameFunMarginalsUpTo`. -/
lemma sameFunMarginalsUpTo_def {p : ℕ} (d : ℕ) (f f' : (Fin p → Bool) → ℝ) :
    SameFunMarginalsUpTo d f f' =
      (∀ (J : Finset (Fin p)) (τ : J → Bool), J.card ≤ d →
        (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), f θ) =
          ∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), f' θ) :=
  rfl

/-- Characterization of `BooleanCube.SameFunMarginalsUpTo`. -/
@[simp, grind =]
lemma sameFunMarginalsUpTo_iff {p d : ℕ} {f f' : (Fin p → Bool) → ℝ} :
    SameFunMarginalsUpTo d f f' ↔
      ∀ (J : Finset (Fin p)) (τ : J → Bool), J.card ≤ d →
        (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), f θ) =
          ∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), f' θ :=
  Iff.rfl

/-- Predicate asserting that $f, f' : \{0, 1\}^p \to \mathbb{R}$ have identical Walsh–Fourier
coefficients $\widehat{f}(J) = \widehat{f'}(J)$ for all $|J| \le d$. -/
def SameFreqUpTo {p : ℕ} (d : ℕ) (f f' : (Fin p → Bool) → ℝ) : Prop :=
  ∀ J : Finset (Fin p), J.card ≤ d →
    BooleanFunction.fourierCoeff f J = BooleanFunction.fourierCoeff f' J

/-- Definitional unfolding of `BooleanCube.SameFreqUpTo`. -/
lemma sameFreqUpTo_def {p : ℕ} (d : ℕ) (f f' : (Fin p → Bool) → ℝ) :
    SameFreqUpTo d f f' =
      (∀ J : Finset (Fin p), J.card ≤ d →
        BooleanFunction.fourierCoeff f J = BooleanFunction.fourierCoeff f' J) :=
  rfl

/-- Characterization of `BooleanCube.SameFreqUpTo`. -/
@[simp, grind =]
lemma sameFreqUpTo_iff {p d : ℕ} {f f' : (Fin p → Bool) → ℝ} :
    SameFreqUpTo d f f' ↔
      ∀ J : Finset (Fin p), J.card ≤ d →
        BooleanFunction.fourierCoeff f J = BooleanFunction.fourierCoeff f' J :=
  Iff.rfl

/-- Predicate asserting that $f : \{0, 1\}^p \to \mathbb{R}$ is functionally non-unique up to
frequency dimension $d$: there exists $f' : \{0, 1\}^p \to (-1, 1)$ having the same Walsh–Fourier
coefficients as $f$ for all $|J| \le d$. -/
def IsNonUniqueBoolFun {p : ℕ} (d : ℕ) (f : (Fin p → Bool) → ℝ) : Prop :=
  ∃ f' : (Fin p → Bool) → ℝ, (∀ θ, f' θ ∈ Set.Ioo (-1 : ℝ) 1) ∧ SameFreqUpTo d f f'

/-- Definitional unfolding of `BooleanCube.IsNonUniqueBoolFun`. -/
lemma isNonUniqueBoolFun_def {p : ℕ} (d : ℕ) (f : (Fin p → Bool) → ℝ) :
    IsNonUniqueBoolFun d f =
      (∃ f' : (Fin p → Bool) → ℝ, (∀ θ, f' θ ∈ Set.Ioo (-1 : ℝ) 1) ∧ SameFreqUpTo d f f') :=
  rfl

/-- Characterization of `BooleanCube.IsNonUniqueBoolFun`. -/
@[simp, grind =]
lemma isNonUniqueBoolFun_iff {p d : ℕ} {f : (Fin p → Bool) → ℝ} :
    IsNonUniqueBoolFun d f ↔
      ∃ f' : (Fin p → Bool) → ℝ, (∀ θ, f' θ ∈ Set.Ioo (-1 : ℝ) 1) ∧ SameFreqUpTo d f f' :=
  Iff.rfl

private lemma prod_hasFourierDegreeLE_one {ι α : Type*} [Fintype ι]
    (s : Finset α) (g : α → (ι → Bool) → ℝ)
    (hg : ∀ a ∈ s, BooleanFunction.HasFourierDegreeLE 1 (g a)) :
    BooleanFunction.HasFourierDegreeLE s.card (fun θ ↦ ∏ a ∈ s, g a θ) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simpa only [Finset.card_empty, Finset.prod_empty] using
      BooleanFunction.hasFourierDegreeLE_const 0 1
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_comm]
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private lemma fiberIndicator_eq_prod {p : ℕ} (J : Finset (Fin p)) (τ : J → Bool)
    (θ : Fin p → Bool) :
    (if J.restrict θ = τ then (1 : ℝ) else 0) =
      ∏ j : J, (1 + σ (τ j) * BooleanFunction.walshChar {j.1} θ) / 2 := by
  by_cases h : J.restrict θ = τ
  · simp only [h, ↓reduceIte]
    symm
    refine Finset.prod_eq_one fun j _ ↦ ?_
    have hj : θ j.1 = τ j := congr_fun h j
    rw [BooleanFunction.walshChar_singleton, hj, CommunicationComplexity.boolSign_mul_self]
    norm_num
  · simp only [h, ↓reduceIte]
    symm
    have hex : ∃ j : J, θ j.1 ≠ τ j := by
      by_contra! hall
      exact h (funext hall)
    obtain ⟨j, hj⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [BooleanFunction.walshChar_singleton]
    cases hθj : θ j.1 <;> cases hτj : τ j <;>
      first
      | exact absurd (hθj.trans hτj.symm) hj
      | norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]

/-- **Equivalence between functional marginals and low-degree Walsh–Fourier frequencies**:
two functions $f, f' : \{0, 1\}^p \to \mathbb{R}$ have the same marginals up to dimension $d$
if and only if they have the same Walsh–Fourier coefficients up to degree $d$. -/
theorem sameFunMarginalsUpTo_iff_sameFreqUpTo {p d : ℕ} (f f' : (Fin p → Bool) → ℝ) :
    SameFunMarginalsUpTo d f f' ↔ SameFreqUpTo d f f' := by
  constructor
  · intro hmarg J hJ
    rw [BooleanFunction.fourierCoeff_def, BooleanFunction.fourierCoeff_def,
      BooleanFunction.cubeInner_def, BooleanFunction.cubeInner_def,
      BooleanFunction.cubeExpect_def, BooleanFunction.cubeExpect_def,
      sum_instFintypeBoolCube_eq, sum_instFintypeBoolCube_eq]
    congr 1
    let w : (J → Bool) → ℝ := fun τ ↦ ∏ j : J, σ (τ j)
    have hwalsh : ∀ θ : Fin p → Bool, BooleanFunction.walshChar J θ = w (J.restrict θ) := fun θ ↦ by
      rw [BooleanFunction.walshChar_def]
      exact (Finset.prod_coe_sort J fun j ↦ σ (θ j)).symm
    have hdecomp : ∀ g : (Fin p → Bool) → ℝ,
        (∑ θ : Fin p → Bool, g θ * BooleanFunction.walshChar J θ) =
          ∑ τ : J → Bool,
            (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), g θ) * w τ := by
      intro g
      simp_rw [hwalsh]
      rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin p → Bool)) J.restrict
        (fun θ ↦ g θ * w (J.restrict θ))]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      rw [(Finset.mem_filter.mp hθ).2]
    rw [hdecomp f, hdecomp f']
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [hmarg J τ hJ]
  · intro hfreq J τ hJ
    let χ : (Fin p → Bool) → ℝ := fun θ ↦ if J.restrict θ = τ then 1 else 0
    have hsum_eq : ∀ g : (Fin p → Bool) → ℝ,
        (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), g θ) =
          (2 : ℝ) ^ p * BooleanFunction.cubeInner g χ := fun g ↦ by
      rw [BooleanFunction.cubeInner_def, BooleanFunction.cubeExpect_def, Fintype.card_fin,
        sum_instFintypeBoolCube_eq, mul_div_cancel₀ _ (by positivity)]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      dsimp [χ]
      split_ifs <;> ring
    have hdeg_fac : ∀ j : J, BooleanFunction.HasFourierDegreeLE 1
        (fun θ ↦ (1 + σ (τ j) * BooleanFunction.walshChar {j.1} θ) / 2) := fun j ↦ by
      have hconst := (BooleanFunction.hasFourierDegreeLE_const (ι := Fin p) 1 1).smul (1 / 2 : ℝ)
      have hlin := (BooleanFunction.hasFourierDegreeLE_walshChar (ι := Fin p) (d := 1)
        (S := {j.1}) (by simp)).smul (σ (τ j) / 2)
      have hsum := hconst.add hlin
      convert hsum using 1
      ext θ
      ring
    have hdegχ : BooleanFunction.HasFourierDegreeLE d χ := by
      have hprod := prod_hasFourierDegreeLE_one Finset.univ
        (fun (j : J) θ ↦ (1 + σ (τ j) * BooleanFunction.walshChar {j.1} θ) / 2)
        fun j _ ↦ hdeg_fac j
      rw [Finset.card_univ, Fintype.card_coe] at hprod
      have heq : χ = fun θ ↦ ∏ j : J, (1 + σ (τ j) * BooleanFunction.walshChar {j.1} θ) / 2 :=
        funext fun θ ↦ fiberIndicator_eq_prod J τ θ
      rw [← heq] at hprod
      exact hprod.mono hJ
    rw [hsum_eq f, hsum_eq f', BooleanFunction.plancherel f χ, BooleanFunction.plancherel f' χ]
    congr 1
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hS : S.card ≤ d
    · rw [hfreq S hS]
    · rw [hdegχ S (lt_of_not_ge hS), mul_zero, mul_zero]

/-- Canonical equivalence between subsets $S \subseteq \{0, 1\}^p$ and $\pm 1$-valued Boolean
functions `BooleanFunction.IsBoolValued`, sending $S$ to `fun θ ↦ if θ ∈ S then 1 else -1`. -/
def subsetEquivBoolValuedFun (p : ℕ) :
    Finset (Fin p → Bool) ≃ {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f} where
  toFun S := ⟨fun θ ↦ if θ ∈ S then 1 else -1, fun θ ↦ by dsimp only; split_ifs <;> simp⟩
  invFun f := Finset.univ.filter (fun θ : Fin p → Bool ↦ f.1 θ = 1)
  left_inv S := by
    ext θ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp [h]; norm_num
  right_inv f := by
    ext θ
    dsimp only
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h
    · exact h.symm
    · exact (f.2 θ).elim (fun h1 ↦ absurd h1 h) fun hm1 ↦ hm1.symm

/-- Definitional unfolding of `BooleanCube.subsetEquivBoolValuedFun`. -/
lemma subsetEquivBoolValuedFun_def (p : ℕ) :
    subsetEquivBoolValuedFun p =
      { toFun := fun S ↦
          ⟨fun θ ↦ if θ ∈ S then 1 else -1, fun θ ↦ by dsimp only; split_ifs <;> simp⟩
        invFun := fun f ↦ Finset.univ.filter (fun θ : Fin p → Bool ↦ f.1 θ = 1)
        left_inv := fun S ↦ by
          ext θ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h <;> [simp [h]; (simp [h]; norm_num)]
        right_inv := fun f ↦ by
          ext θ
          dsimp only
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with h
          · exact h.symm
          · exact (f.2 θ).elim (fun h1 ↦ absurd h1 h) fun hm1 ↦ hm1.symm } :=
  rfl

/-- Forward application of `BooleanCube.subsetEquivBoolValuedFun`. -/
@[simp, grind =]
lemma subsetEquivBoolValuedFun_apply (p : ℕ) (S : Finset (Fin p → Bool)) (θ : Fin p → Bool) :
    (subsetEquivBoolValuedFun p S).1 θ = if θ ∈ S then 1 else -1 :=
  rfl

/-- Inverse application of `BooleanCube.subsetEquivBoolValuedFun`. -/
@[simp, grind =]
lemma subsetEquivBoolValuedFun_symm_apply (p : ℕ)
    (f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f}) :
    (subsetEquivBoolValuedFun p).symm f =
      Finset.univ.filter (fun θ : Fin p → Bool ↦ f.1 θ = 1) :=
  rfl

/-- Membership in `(subsetEquivBoolValuedFun p).symm f` holds iff `f.1 θ = 1`. -/
lemma mem_subsetEquivBoolValuedFun_symm_iff (p : ℕ)
    (f : {f : (Fin p → Bool) → ℝ // BooleanFunction.IsBoolValued f}) (θ : Fin p → Bool) :
    θ ∈ (subsetEquivBoolValuedFun p).symm f ↔ f.1 θ = 1 := by
  simp

/-- **From functional non-uniqueness to distributional non-uniqueness**: if $S \subseteq \{0, 1\}^p$
is nonempty and its $\pm 1$-indicator $f(\theta) = \mathbf{1}_{\theta \in S} -
\mathbf{1}_{\theta \notin S}$ admits $f' : \{0, 1\}^p \to (-1, 1)$ with the same frequencies up to
dimension $d$, then $\nu(\theta) = (f'(\theta) + 1) / (2 |S|)$ has the same marginals up to
dimension $d$ as `uniformFinsetPMF S hS` and satisfies $0 < \nu(\theta) < |S|^{-1}$ everywhere. -/
theorem isNonUniqueDist_of_isNonUniqueBoolFun {p d : ℕ} {S : Finset (Fin p → Bool)}
    (hS : S.Nonempty)
    (hf : IsNonUniqueBoolFun d (fun θ ↦ if θ ∈ S then (1 : ℝ) else -1)) :
    ∃ ν : PMF (Fin p → Bool), SameMarginalsUpTo d (uniformFinsetPMF S hS) ν ∧
      (∀ θ, 0 < (ν θ).toReal ∧ (ν θ).toReal < (S.card : ℝ)⁻¹) ∧
      ∀ θ, ν θ ≠ uniformFinsetPMF S hS θ := by
  obtain ⟨f', hf'_range, hf'_freq⟩ := hf
  let f : (Fin p → Bool) → ℝ := fun θ ↦ if θ ∈ S then 1 else -1
  have hf'_marg : SameFunMarginalsUpTo d f f' :=
    (sameFunMarginalsUpTo_iff_sameFreqUpTo f f').mpr hf'_freq
  have hc_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
  let w : (Fin p → Bool) → ℝ := fun θ ↦ (f' θ + 1) / (2 * (S.card : ℝ))
  have hw_bounds : ∀ θ, 0 < w θ ∧ w θ < (S.card : ℝ)⁻¹ := fun θ ↦ by
    obtain ⟨hgt, hlt⟩ := hf'_range θ
    constructor
    · exact div_pos (by linarith) (by positivity)
    · rw [← one_div, div_lt_div_iff₀ (by positivity) hc_pos]
      nlinarith
  have hw_nonneg : ∀ θ, 0 ≤ w θ := fun θ ↦ (hw_bounds θ).1.le
  have hfreq_empty : BooleanFunction.fourierCoeff f ∅ = BooleanFunction.fourierCoeff f' ∅ :=
    hf'_freq ∅ (Nat.zero_le d)
  have hsum_f_eq : ∑ θ : Fin p → Bool, f θ = ∑ θ : Fin p → Bool, f' θ := by
    simp only [BooleanFunction.fourierCoeff_empty, BooleanFunction.cubeExpect_def,
      Fintype.card_fin, sum_instFintypeBoolCube_eq] at hfreq_empty
    exact (div_left_inj₀ (by positivity : (2 : ℝ) ^ p ≠ 0)).mp hfreq_empty
  have hsum_f_plus : ∑ θ : Fin p → Bool, (f θ + 1) / 2 = S.card := by
    have hpt : ∀ θ : Fin p → Bool, (f θ + 1) / 2 = if θ ∈ S then (1 : ℝ) else 0 := fun θ ↦ by
      dsimp [f]
      split_ifs <;> norm_num
    simp_rw [hpt, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hw_sum : ∑ θ : Fin p → Bool, w θ = 1 := by
    calc
      ∑ θ : Fin p → Bool, (f' θ + 1) / (2 * (S.card : ℝ))
          = ((∑ θ : Fin p → Bool, f' θ) + ∑ _ : Fin p → Bool, (1 : ℝ)) / (2 * (S.card : ℝ)) := by
            rw [← Finset.sum_div, Finset.sum_add_distrib]
      _ = ((∑ θ : Fin p → Bool, f θ) + ∑ _ : Fin p → Bool, (1 : ℝ)) / (2 * (S.card : ℝ)) := by
            rw [hsum_f_eq]
      _ = (∑ θ : Fin p → Bool, (f θ + 1) / 2) / (S.card : ℝ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_div, div_div, mul_comm (2 : ℝ) _, ← div_div]
      _ = (S.card : ℝ) / (S.card : ℝ) := by rw [hsum_f_plus]
      _ = 1 := div_self hc_pos.ne'
  have hsum_enn : ∑ θ : Fin p → Bool, ENNReal.ofReal (w θ) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun θ _ ↦ hw_nonneg θ), hw_sum, ENNReal.ofReal_one]
  let ν : PMF (Fin p → Bool) := PMF.ofFintype (fun θ ↦ ENNReal.ofReal (w θ)) hsum_enn
  have hν_toReal : ∀ θ, (ν θ).toReal = w θ := fun θ ↦ by
    simp only [ν, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg θ)]
  refine ⟨ν, fun J hJ ↦ ?_, fun θ ↦ by rw [hν_toReal θ]; exact hw_bounds θ, fun θ hEq ↦ ?_⟩
  · ext τ
    rw [marginalPMF_apply, marginalPMF_apply]
    have hlhs : (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ),
        uniformFinsetPMF S hS θ) =
        ENNReal.ofReal (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ),
          (f θ + 1) / (2 * (S.card : ℝ))) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ by
        dsimp [f]; split_ifs <;> positivity]
      refine Finset.sum_congr rfl fun θ _ ↦ ?_
      rw [uniformFinsetPMF_apply]
      dsimp [f]
      by_cases hθ : θ ∈ S
      · have hsimp : ((1 : ℝ) + 1) / (2 * (S.card : ℝ)) = (S.card : ℝ)⁻¹ := by
          field_simp [hc_pos.ne']
          ring
        simp only [hθ, ↓reduceIte, hsimp, ENNReal.ofReal_inv_of_pos hc_pos, ENNReal.ofReal_natCast]
      · simp [hθ]
    have hrhs : (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ), ν θ) =
        ENNReal.ofReal (∑ θ ∈ Finset.univ.filter (fun θ : Fin p → Bool ↦ J.restrict θ = τ),
          w θ) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun θ _ ↦ hw_nonneg θ]
      rfl
    rw [hlhs, hrhs]
    congr 1
    simp_rw [w, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [hf'_marg J τ hJ]
  · have htr := congr_arg ENNReal.toReal hEq
    rw [hν_toReal θ, uniformFinsetPMF_toReal_apply] at htr
    obtain ⟨hpos, hlt⟩ := hw_bounds θ
    split_ifs at htr <;> linarith

/-- Corollary: if the $\pm 1$-indicator of a nonempty subset $S \subseteq \{0, 1\}^p$ is
functionally non-unique up to dimension $d$, then $S$ is non-unique as a subset distribution. -/
theorem isNonUniqueSubset_of_isNonUniqueBoolFun {p d : ℕ} {S : Finset (Fin p → Bool)}
    (hS : S.Nonempty)
    (hf : IsNonUniqueBoolFun d (fun θ ↦ if θ ∈ S then (1 : ℝ) else -1)) :
    IsNonUniqueSubset d S :=
  let ⟨ν, hmarg, _, hne⟩ := isNonUniqueDist_of_isNonUniqueBoolFun hS hf
  ⟨hS, ν, hmarg, hne⟩

end Frequencies

/-! ### Sharpness and Non-Vacuity Witnesses on `Fin 2 → Bool` -/

section Witnesses

private def diagPairFinTwo : Finset (Fin 2 → Bool) :=
  {fun _ ↦ false, fun _ ↦ true}

private lemma diagPairFinTwo_nonempty : diagPairFinTwo.Nonempty :=
  ⟨fun _ ↦ false, Finset.mem_insert_self _ _⟩

private lemma mem_diagPairFinTwo_iff (θ : Fin 2 → Bool) :
    θ ∈ diagPairFinTwo ↔ θ 0 = θ 1 := by
  simp only [diagPairFinTwo, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (rfl | rfl) <;> rfl
  · intro h
    cases h0 : θ 0
    · left; ext i; fin_cases i <;> [exact h0; exact h.symm.trans h0]
    · right; ext i; fin_cases i <;> [exact h0; exact h.symm.trans h0]

/-- Non-vacuity and sharpness witness on `Fin 2 → Bool`: the diagonal pair
$\{(\mathrm{false}, \mathrm{false}), (\mathrm{true}, \mathrm{true})\}$ is non-unique for
$1$-dimensional marginals (`IsNonUniqueSubset 1`) yet unique for $2$-dimensional marginals
(`¬ IsNonUniqueDist 2`). -/
theorem exists_nonUnique_dim_one_and_unique_dim_two_fin_two :
    ∃ (S : Finset (Fin 2 → Bool)) (hS : S.Nonempty),
      IsNonUniqueSubset 1 S ∧ ¬ IsNonUniqueDist 2 (uniformFinsetPMF S hS) := by
  refine ⟨diagPairFinTwo, diagPairFinTwo_nonempty, ?_, ?_⟩
  · refine isNonUniqueSubset_of_isNonUniqueBoolFun diagPairFinTwo_nonempty ⟨0, fun _ ↦ ?_, ?_⟩
    · simp
    · intro J hJ
      rw [BooleanFunction.fourierCoeff_zero]
      have hind : (fun θ : Fin 2 → Bool ↦ if θ ∈ diagPairFinTwo then (1 : ℝ) else -1) =
          BooleanFunction.walshChar Finset.univ := funext fun θ ↦ by
        rw [BooleanFunction.walshChar_def, Fin.prod_univ_two]
        simp only [mem_diagPairFinTwo_iff]
        cases θ 0 <;> cases θ 1 <;>
          norm_num [CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true]
      rw [hind, BooleanFunction.fourierCoeff_walshChar]
      have hne : (Finset.univ : Finset (Fin 2)) ≠ J := fun h ↦ by
        have hcard := congr_arg Finset.card h
        simp at hcard
        omega
      simp [hne]
  · refine not_isNonUniqueDist_of_coord_eq fun θ hθ i j ↦ ?_
    rw [support_uniformFinsetPMF, Finset.mem_coe, mem_diagPairFinTwo_iff] at hθ
    fin_cases i <;> fin_cases j <;> first | rfl | exact hθ | exact hθ.symm

end Witnesses

end BooleanCube
