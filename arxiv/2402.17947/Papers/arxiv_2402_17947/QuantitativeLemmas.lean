module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo Firmino, Laurentiu Leustean,
   "Quantitative asymptotic regularity of the VAM iteration with error terms for m-accretive
   operators in Banach spaces", arXiv:2402.17947, https://arxiv.org/abs/2402.17947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuantitativeRates.XuLemma
public import PaperLib.Geometry.Metric.FirmlyNonexpansive

import PaperLib.Analysis.QuantitativeRates.SabachShtern

/-!
# Quantitative Notions, Sequence Lemmas, and Parameter-Sequence Hypotheses

This module formalizes under standard Lean axioms the quantitative convergence, divergence, and
asymptotic-regularity notions together with the real-sequence lemmas and quantitative
parameter-sequence hypotheses for the viscosity approximation method with error terms (VAMe) in
Paulo Firmino and Lauren\c{t}iu Leu\c{s}tean, *Quantitative asymptotic regularity of the VAM
iteration with error terms for $m$-accretive operators in Banach spaces* (`arXiv:2402.17947`).

Core rate primitives (`IsCauchyModulus`, `IsRateOfConvergence`, `IsSeriesCauchyModulus`,
`IsRateOfDivergence`, `IsAsymptoticallyRegular`, `IsRateOfAsymptoticRegularity`,
`isRateOfConvergence_xu_add`, `sabachShtern_le`, `Metric.IsMapAsymptoticallyRegular`, and
`Metric.IsFamilyAsymptoticallyRegular`) are reused directly from `PaperLib`.

## Main declarations

- Qualitative-to-quantitative equivalences:
  `cauchySeq_iff_exists_isCauchyModulus`, `tendsto_iff_exists_isRateOfConvergence`,
  `summable_iff_exists_isSeriesCauchyModulus`,
  `tendsto_sum_atTop_iff_exists_isRateOfDivergence`,
  `tendsto_sum_range_succ_atTop_iff_exists_isRateOfDivergence`,
  `not_summable_iff_exists_isRateOfDivergence`.
- Quantitative map and family asymptotic regularity:
  `IsRateOfMapAsymptoticRegularity`, `IsRateOfFamilyAsymptoticRegularity`,
  `isMapAsymptoticallyRegular_of_isRateOfMapAsymptoticRegularity`,
  `isFamilyAsymptoticallyRegular_of_isRateOfFamilyAsymptoticRegularity`,
  `isRateOfAsymptoticRegularity_subtype_iff`, `isRateOfAsymptoticRegularity_norm_iff`,
  and related subtype/norm compatibility characterizations.
- Real-sequence lemmas:
  `sub_two_le_of_isRateOfDivergence`, `int_sub_two_le_of_isRateOfDivergence`,
  `isCauchyModulus_nat_linearComb`, `isSeriesCauchyModulus_nat_linearComb`,
  `isRateOfConvergence_xu_additive`, `sabach_shtern_bound`,
  `isRateOfConvergence_of_le_div_add`.
- Quantitative parameter-sequence hypotheses and implications:
  `IsH1Alpha`, `IsH2Alpha`, `IsH3Alpha`, `IsH1Lambda`, `IsH1StarLambda`, `IsH2Lambda`,
  `IsH3Lambda`, `IsH1Error`, `IsH2Error`, `IsH3Error`, `isH3Error_iff_sum_range_le`,
  `isH3Error_iff_sum_range_succ_le`, `IsH1Error.isH2Error`, `IsH1Error.isH3Error`,
  `IsH2Lambda.isH1Lambda`, `IsH2Lambda.isH1StarLambda`,
  `isH1Lambda_and_isH1StarLambda_of_isH2Lambda_isH3Lambda`, `pos_ciInf_iff_exists_pos_le`,
  and joint consistency witnesses.

## Source correspondence

- Section 3, qualitative-quantitative equivalences (`main.tex`, lines 202--210):
  `cauchySeq_iff_exists_isCauchyModulus`, `tendsto_iff_exists_isRateOfConvergence`,
  `summable_iff_exists_isSeriesCauchyModulus`,
  `tendsto_sum_atTop_iff_exists_isRateOfDivergence`,
  `not_summable_iff_exists_isRateOfDivergence`.
- Section 3, quantitative asymptotic regularity (`main.tex`, lines 212--221):
  `IsRateOfAsymptoticRegularity` (from `PaperLib`), `IsRateOfMapAsymptoticRegularity`,
  `IsRateOfFamilyAsymptoticRegularity`, and subtype compatibility lemmas.
- Lemma 3.1 (`\label{thetngeqn-2}`, `main.tex`, lines 225--235):
  `sub_two_le_of_isRateOfDivergence`, `int_sub_two_le_of_isRateOfDivergence`.
- Lemma 3.2 (`\label{cauchy-modulus-linear-comb}`, `main.tex`, lines 237--248):
  `isCauchyModulus_nat_linearComb`, `isSeriesCauchyModulus_nat_linearComb`.
- Proposition 3.3 (`\label{quant-lem-Xu02-bn-0}`, `main.tex`, lines 255--268):
  `isRateOfConvergence_xu_additive`.
- Lemma 3.4 (`\label{lem:sabach-shtern-v2}`, `main.tex`, lines 273--284):
  `sabach_shtern_bound`.
- Subsection 4.1, quantitative hypotheses (`main.tex`, lines 401--417):
  `IsH1Alpha`, `IsH2Alpha`, `IsH3Alpha`, `IsH1Lambda`, `IsH1StarLambda`, `IsH2Lambda`,
  `IsH3Lambda`, `IsH1Error`, `IsH2Error`, `IsH3Error`.
- Lemma 4.3(ii) (`\label{honeen-htwoen-hthreen}`, `main.tex`, lines 430--445):
  `IsH1Error.isH2Error`, `IsH1Error.isH3Error`.
- Lemma 4.4 (`\label{htwolambda+hthreelambda-implies-honelambda}`, `main.tex`, lines 448--463):
  `IsH2Lambda.isH1Lambda`, `IsH2Lambda.isH1StarLambda`,
  `isH1Lambda_and_isH1StarLambda_of_isH2Lambda_isH3Lambda`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2402_17947

/-! ### 1. Qualitative-iff-Quantitative Characterizations -/

section QualitativeQuantitative

/-- A sequence in a pseudometric space is Cauchy if and only if it admits a Cauchy modulus. -/
theorem cauchySeq_iff_exists_isCauchyModulus {X : Type*} [PseudoMetricSpace X] {a : ℕ → X} :
    CauchySeq a ↔ ∃ φ : ℕ → ℕ, IsCauchyModulus a φ := by
  refine ⟨fun ha ↦ ?_, fun ⟨φ, hφ⟩ ↦ cauchySeq_of_isCauchyModulus hφ⟩
  rw [Metric.cauchySeq_iff] at ha
  choose φ hφ using fun k : ℕ ↦ ha (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨φ, ?_⟩
  rw [isCauchyModulus_iff]
  exact fun k n p hn ↦ (hφ k (n + p) (hn.trans (Nat.le_add_right n p)) n hn).le

/-- A sequence in a pseudometric space converges to `l` if and only if it admits a rate of
convergence towards `l`. -/
theorem tendsto_iff_exists_isRateOfConvergence {X : Type*} [PseudoMetricSpace X] {a : ℕ → X}
    {l : X} :
    Filter.Tendsto a Filter.atTop (nhds l) ↔ ∃ φ : ℕ → ℕ, IsRateOfConvergence a l φ := by
  refine ⟨fun ha ↦ ?_, fun ⟨φ, hφ⟩ ↦ tendsto_of_isRateOfConvergence hφ⟩
  rw [Metric.tendsto_atTop] at ha
  choose φ hφ using fun k : ℕ ↦ ha (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨φ, ?_⟩
  rw [isRateOfConvergence_iff]
  exact fun k n hn ↦ (hφ k n hn).le

/-- A series of nonnegative real numbers is summable if and only if it admits a series Cauchy
modulus. -/
theorem summable_iff_exists_isSeriesCauchyModulus {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    Summable b ↔ ∃ φ : ℕ → ℕ, IsSeriesCauchyModulus b φ := by
  refine ⟨fun hsum ↦ ?_, fun ⟨φ, hφ⟩ ↦ summable_of_isSeriesCauchyModulus hb hφ⟩
  have htend :
      Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), b i) Filter.atTop
        (nhds (∑' n, b n)) :=
    hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  obtain ⟨φ, hφ⟩ := cauchySeq_iff_exists_isCauchyModulus.mp htend.cauchySeq
  exact ⟨φ, isSeriesCauchyModulus_def b φ ▸ hφ⟩

/-- For a nonnegative sequence `b`, the partial sums `∑ i ∈ Finset.range n, b i` tend to `+∞` if
and only if `∑ b_n` admits a rate of divergence. -/
theorem tendsto_sum_atTop_iff_exists_isRateOfDivergence {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range n, b i) Filter.atTop Filter.atTop ↔
      ∃ θ : ℕ → ℕ, IsRateOfDivergence b θ := by
  refine ⟨fun hdiv ↦ ?_, fun ⟨θ, hθ⟩ ↦ tendsto_sum_atTop_of_isRateOfDivergence hb hθ⟩
  rw [Filter.tendsto_atTop_atTop] at hdiv
  choose θ hθ using fun n : ℕ ↦ hdiv (n : ℝ)
  refine ⟨θ, ?_⟩
  rw [isRateOfDivergence_iff]
  exact fun n ↦ hθ n (θ n + 1) (Nat.le_succ (θ n))

/-- Inclusive-prefix variant: for `b_n ≥ 0`, the partial sums `∑ i ∈ Finset.range (n + 1), b i`
tend to `+∞` if and only if `∑ b_n` admits a rate of divergence. -/
theorem tendsto_sum_range_succ_atTop_iff_exists_isRateOfDivergence {b : ℕ → ℝ}
    (hb : ∀ n, 0 ≤ b n) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ Finset.range (n + 1), b i) Filter.atTop Filter.atTop ↔
      ∃ θ : ℕ → ℕ, IsRateOfDivergence b θ := by
  refine ⟨fun hdiv ↦ ?_, fun ⟨θ, hθ⟩ ↦ ?_⟩
  · rw [Filter.tendsto_atTop_atTop] at hdiv
    choose θ hθ using fun n : ℕ ↦ hdiv (n : ℝ)
    refine ⟨θ, ?_⟩
    rw [isRateOfDivergence_iff]
    exact fun n ↦ hθ n (θ n) le_rfl
  · exact (tendsto_sum_atTop_of_isRateOfDivergence hb hθ).comp (Filter.tendsto_add_atTop_nat 1)

/-- A series of nonnegative real numbers fails to be summable if and only if it admits a rate of
divergence. -/
theorem not_summable_iff_exists_isRateOfDivergence {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    ¬ Summable b ↔ ∃ θ : ℕ → ℕ, IsRateOfDivergence b θ := by
  refine ⟨fun hnsum ↦ ?_, fun ⟨θ, hθ⟩ hsum ↦ ?_⟩
  · have hunbdd : ∀ n : ℕ, ∃ m : ℕ, (n : ℝ) < ∑ i ∈ Finset.range m, b i := by
      intro n
      by_contra! hle
      exact hnsum (summable_of_sum_range_le hb hle)
    choose θ hθ using hunbdd
    refine ⟨θ, ?_⟩
    rw [isRateOfDivergence_iff]
    intro n
    have hsub : ∑ i ∈ Finset.range (θ n), b i ≤ ∑ i ∈ Finset.range (θ n + 1), b i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ _)) fun i _ _ ↦ hb i
    exact (hθ n).le.trans hsub
  · exact not_tendsto_atTop_of_tendsto_nhds hsum.hasSum.tendsto_sum_nat
      (tendsto_sum_atTop_of_isRateOfDivergence hb hθ)

end QualitativeQuantitative

/-! ### 2. Quantitative Map and Family Asymptotic Regularity -/

section AsymptoticRegularity

/-- A mapping `Φ : ℕ → ℕ` is a *rate of `T`-asymptotic regularity* of a sequence `y : ℕ → X` in a
pseudometric space if `Φ` is a rate of convergence of `(dist (y n) (T (y n)))` towards `0`. -/
def IsRateOfMapAsymptoticRegularity {X : Type*} [PseudoMetricSpace X] (T : X → X) (y : ℕ → X)
    (Φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (y n) (T (y n))) 0 Φ

/-- Definitional equality for `IsRateOfMapAsymptoticRegularity`. -/
theorem isRateOfMapAsymptoticRegularity_def {X : Type*} [PseudoMetricSpace X] (T : X → X)
    (y : ℕ → X) (Φ : ℕ → ℕ) :
    IsRateOfMapAsymptoticRegularity T y Φ =
      IsRateOfConvergence (fun n ↦ dist (y n) (T (y n))) 0 Φ :=
  rfl

@[simp, grind =]
theorem isRateOfMapAsymptoticRegularity_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {y : ℕ → X} {Φ : ℕ → ℕ} :
    IsRateOfMapAsymptoticRegularity T y Φ ↔
      ∀ k n : ℕ, Φ k ≤ n → dist (y n) (T (y n)) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfMapAsymptoticRegularity, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]

/-- Any sequence admitting a rate of `T`-asymptotic regularity is `T`-asymptotically regular. -/
theorem isMapAsymptoticallyRegular_of_isRateOfMapAsymptoticRegularity {X : Type*}
    [PseudoMetricSpace X] {T : X → X} {y : ℕ → X} {Φ : ℕ → ℕ}
    (hΦ : IsRateOfMapAsymptoticRegularity T y Φ) :
    Metric.IsMapAsymptoticallyRegular T y := by
  rw [Metric.isMapAsymptoticallyRegular_iff]
  exact tendsto_of_isRateOfConvergence hΦ

/-- Qualitative-iff-quantitative characterization of `T`-asymptotic regularity. -/
theorem isMapAsymptoticallyRegular_iff_exists_rate {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {y : ℕ → X} :
    Metric.IsMapAsymptoticallyRegular T y ↔
      ∃ Φ : ℕ → ℕ, IsRateOfMapAsymptoticRegularity T y Φ := by
  rw [Metric.isMapAsymptoticallyRegular_iff]
  exact tendsto_iff_exists_isRateOfConvergence

/-- A mapping `Φ : ℕ → ℕ` is a *rate of `(T_n)`-asymptotic regularity* of a sequence `y : ℕ → X`
with respect to a countable family `T : ℕ → X → X` if `Φ` is a rate of convergence of
`(dist (y n) (T n (y n)))` towards `0`. -/
def IsRateOfFamilyAsymptoticRegularity {X : Type*} [PseudoMetricSpace X] (T : ℕ → X → X)
    (y : ℕ → X) (Φ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ dist (y n) (T n (y n))) 0 Φ

/-- Definitional equality for `IsRateOfFamilyAsymptoticRegularity`. -/
theorem isRateOfFamilyAsymptoticRegularity_def {X : Type*} [PseudoMetricSpace X] (T : ℕ → X → X)
    (y : ℕ → X) (Φ : ℕ → ℕ) :
    IsRateOfFamilyAsymptoticRegularity T y Φ =
      IsRateOfConvergence (fun n ↦ dist (y n) (T n (y n))) 0 Φ :=
  rfl

@[simp, grind =]
theorem isRateOfFamilyAsymptoticRegularity_iff {X : Type*} [PseudoMetricSpace X] {T : ℕ → X → X}
    {y : ℕ → X} {Φ : ℕ → ℕ} :
    IsRateOfFamilyAsymptoticRegularity T y Φ ↔
      ∀ k n : ℕ, Φ k ≤ n → dist (y n) (T n (y n)) ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsRateOfFamilyAsymptoticRegularity, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg dist_nonneg]

/-- For a constant family `fun _ ↦ T`, `(T_n)`-asymptotic regularity rates coincide with
`T`-asymptotic regularity rates. -/
theorem isRateOfFamilyAsymptoticRegularity_const_iff {X : Type*} [PseudoMetricSpace X] {T : X → X}
    {y : ℕ → X} {Φ : ℕ → ℕ} :
    IsRateOfFamilyAsymptoticRegularity (fun _ ↦ T) y Φ ↔
      IsRateOfMapAsymptoticRegularity T y Φ :=
  Iff.rfl

/-- Any sequence admitting a rate of `(T_n)`-asymptotic regularity is `(T_n)`-asymptotically
regular. -/
theorem isFamilyAsymptoticallyRegular_of_isRateOfFamilyAsymptoticRegularity {X : Type*}
    [PseudoMetricSpace X] {T : ℕ → X → X} {y : ℕ → X} {Φ : ℕ → ℕ}
    (hΦ : IsRateOfFamilyAsymptoticRegularity T y Φ) :
    Metric.IsFamilyAsymptoticallyRegular T y := by
  rw [Metric.isFamilyAsymptoticallyRegular_iff]
  exact tendsto_of_isRateOfConvergence hΦ

/-- Qualitative-iff-quantitative characterization of `(T_n)`-asymptotic regularity. -/
theorem isFamilyAsymptoticallyRegular_iff_exists_rate {X : Type*} [PseudoMetricSpace X]
    {T : ℕ → X → X} {y : ℕ → X} :
    Metric.IsFamilyAsymptoticallyRegular T y ↔
      ∃ Φ : ℕ → ℕ, IsRateOfFamilyAsymptoticRegularity T y Φ := by
  rw [Metric.isFamilyAsymptoticallyRegular_iff]
  exact tendsto_iff_exists_isRateOfConvergence

/-- Qualitative-iff-quantitative characterization of asymptotic regularity. -/
theorem isAsymptoticallyRegular_iff_exists_rate {X : Type*} [PseudoMetricSpace X] {y : ℕ → X} :
    IsAsymptoticallyRegular y ↔ ∃ Φ : ℕ → ℕ, IsRateOfAsymptoticRegularity y Φ := by
  rw [isAsymptoticallyRegular_iff]
  exact tendsto_iff_exists_isRateOfConvergence

/-!
#### Subtype and Normed-Space Compatibility

For any subset `C : Set X` of a pseudometric space `X`, `C` carries the induced
`PseudoMetricSpace C` instance with `dist u v = dist (u : X) (v : X)`. Accordingly, rates of
asymptotic regularity, `T`-asymptotic regularity for `T : C → C`, and `(T_n)`-asymptotic regularity
for `(T_n : C → C)_{n ∈ ℕ}` coincide definitionally with the ambient statements when `T` or `T_n`
leave `C` invariant.
-/

/-- Subtype compatibility for `IsRateOfAsymptoticRegularity`: distances on `C : Set X` agree
definitionally with ambient distances on `X`. -/
theorem isRateOfAsymptoticRegularity_subtype_iff {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {y : ℕ → C} {Φ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularity y Φ ↔
      IsRateOfAsymptoticRegularity (fun n ↦ (y n : X)) Φ := by
  simp only [isRateOfAsymptoticRegularity_iff, Subtype.dist_eq]

/-- Subtype compatibility for `IsRateOfMapAsymptoticRegularity` under an invariant subset
`Set.MapsTo T C C`. -/
theorem isRateOfMapAsymptoticRegularity_subtype_iff {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → X} (hT : Set.MapsTo T C C) {y : ℕ → C} {Φ : ℕ → ℕ} :
    IsRateOfMapAsymptoticRegularity (hT.restrict T C C) y Φ ↔
      IsRateOfMapAsymptoticRegularity T (fun n ↦ (y n : X)) Φ := by
  simp only [isRateOfMapAsymptoticRegularity_iff, Subtype.dist_eq]
  rfl

/-- Subtype compatibility for `IsRateOfFamilyAsymptoticRegularity` under a family of `C`-invariant
maps. -/
theorem isRateOfFamilyAsymptoticRegularity_subtype_iff {X : Type*} [PseudoMetricSpace X]
    {C : Set X} {T : ℕ → X → X} (hT : ∀ n, Set.MapsTo (T n) C C) {y : ℕ → C} {Φ : ℕ → ℕ} :
    IsRateOfFamilyAsymptoticRegularity (fun n ↦ (hT n).restrict (T n) C C) y Φ ↔
      IsRateOfFamilyAsymptoticRegularity T (fun n ↦ (y n : X)) Φ := by
  simp only [isRateOfFamilyAsymptoticRegularity_iff, Subtype.dist_eq]
  rfl

/-- Norm characterization of `IsRateOfAsymptoticRegularity` in a seminormed additive group. -/
theorem isRateOfAsymptoticRegularity_norm_iff {X : Type*} [SeminormedAddCommGroup X] {y : ℕ → X}
    {Φ : ℕ → ℕ} :
    IsRateOfAsymptoticRegularity y Φ ↔
      ∀ k n : ℕ, Φ k ≤ n → ‖y n - y (n + 1)‖ ≤ 1 / ((k : ℝ) + 1) := by
  simp only [isRateOfAsymptoticRegularity_iff, dist_eq_norm]

/-- Norm characterization of `IsRateOfMapAsymptoticRegularity` in a seminormed additive group. -/
theorem isRateOfMapAsymptoticRegularity_norm_iff {X : Type*} [SeminormedAddCommGroup X]
    {T : X → X} {y : ℕ → X} {Φ : ℕ → ℕ} :
    IsRateOfMapAsymptoticRegularity T y Φ ↔
      ∀ k n : ℕ, Φ k ≤ n → ‖y n - T (y n)‖ ≤ 1 / ((k : ℝ) + 1) := by
  simp only [isRateOfMapAsymptoticRegularity_iff, dist_eq_norm]

/-- Norm characterization of `IsRateOfFamilyAsymptoticRegularity` in a seminormed additive
group. -/
theorem isRateOfFamilyAsymptoticRegularity_norm_iff {X : Type*} [SeminormedAddCommGroup X]
    {T : ℕ → X → X} {y : ℕ → X} {Φ : ℕ → ℕ} :
    IsRateOfFamilyAsymptoticRegularity T y Φ ↔
      ∀ k n : ℕ, Φ k ≤ n → ‖y n - T n (y n)‖ ≤ 1 / ((k : ℝ) + 1) := by
  simp only [isRateOfFamilyAsymptoticRegularity_iff, dist_eq_norm]

end AsymptoticRegularity

/-! ### 3. Useful Lemmas on Sequences of Real Numbers -/

section SequenceLemmas

/-- If `(b_n)` is a sequence in `[0, 1]` and `θ` is a rate of divergence for `∑ b_n`, then
`n - 2 ≤ θ n` for every `n ∈ ℕ`. -/
theorem sub_two_le_of_isRateOfDivergence {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence b θ) (n : ℕ) :
    n - 2 ≤ θ n :=
  (Nat.sub_le_sub_left (by decide : 1 ≤ 2) n).trans (hθ.sub_one_le hb n)

/-- Integer-cast form of the lower bound on a rate of divergence `θ` of a sequence in `[0, 1]`,
avoiding natural-number truncated subtraction: `(n : ℤ) - 2 ≤ (θ n : ℤ)` for all `n ∈ ℕ`. -/
theorem int_sub_two_le_of_isRateOfDivergence {b : ℕ → ℝ} (hb : ∀ n, b n ∈ Set.Icc (0 : ℝ) 1)
    {θ : ℕ → ℕ} (hθ : IsRateOfDivergence b θ) (n : ℕ) :
    (n : ℤ) - 2 ≤ (θ n : ℤ) := by
  have h := hθ.sub_one_le hb n
  omega

private lemma nat_mul_cauchy_term_le {a : ℕ → ℝ} (p : ℕ) {φ : ℕ → ℕ} (hφ : IsCauchyModulus a φ)
    {k n m : ℕ} (hn : φ (2 * p * (k + 1) - 1) ≤ n) :
    (p : ℝ) * |a (n + m) - a n| ≤ 1 / (2 * ((k : ℝ) + 1)) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp
    have hpos_idx : 1 ≤ 2 * p * (k + 1) := by
      have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      nlinarith
    have ha_le : |a (n + m) - a n| ≤ 1 / (((2 * p * (k + 1) - 1 : ℕ) : ℝ) + 1) := by
      have h := (isCauchyModulus_iff.mp hφ) (2 * p * (k + 1) - 1) n m hn
      rwa [Real.dist_eq] at h
    have hden : ((2 * p * (k + 1) - 1 : ℕ) : ℝ) + 1 = 2 * (p : ℝ) * ((k : ℝ) + 1) := by
      have hnat : (2 * p * (k + 1) - 1) + 1 = 2 * p * (k + 1) := Nat.sub_add_cancel hpos_idx
      have hcast : (((2 * p * (k + 1) - 1) + 1 : ℕ) : ℝ) = ((2 * p * (k + 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      push_cast at hcast ⊢
      exact hcast
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp)
    calc (p : ℝ) * |a (n + m) - a n|
        ≤ (p : ℝ) * (1 / (((2 * p * (k + 1) - 1 : ℕ) : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left ha_le hp_pos.le
      _ = (p : ℝ) * (1 / (2 * (p : ℝ) * ((k : ℝ) + 1))) := by rw [hden]
      _ = 1 / (2 * ((k : ℝ) + 1)) := by field_simp

/-- If `a` is Cauchy with modulus `φ₁` and `b` is Cauchy with modulus `φ₂`, then for any
`p, q ∈ ℕ`, the linear combination `c_n = p a_n + q b_n` is Cauchy with modulus
`k ↦ max (φ₁ (2 * p * (k + 1) - 1)) (φ₂ (2 * q * (k + 1) - 1))`. This holds for arbitrary real
sequences `a, b` (generalizing the nonnegative-sequence case) and all `p, q ∈ ℕ` including `0`. -/
theorem isCauchyModulus_nat_linearComb {a b : ℕ → ℝ} (p q : ℕ) {φ₁ φ₂ : ℕ → ℕ}
    (hφ₁ : IsCauchyModulus a φ₁) (hφ₂ : IsCauchyModulus b φ₂) :
    IsCauchyModulus (fun n ↦ (p : ℝ) * a n + (q : ℝ) * b n)
      (fun k ↦ max (φ₁ (2 * p * (k + 1) - 1)) (φ₂ (2 * q * (k + 1) - 1))) := by
  rw [isCauchyModulus_iff]
  intro k n m hn
  have hn₁ : φ₁ (2 * p * (k + 1) - 1) ≤ n := (le_max_left _ _).trans hn
  have hn₂ : φ₂ (2 * q * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hn
  rw [Real.dist_eq]
  calc |(p : ℝ) * a (n + m) + (q : ℝ) * b (n + m) - ((p : ℝ) * a n + (q : ℝ) * b n)|
      = |(p : ℝ) * (a (n + m) - a n) + (q : ℝ) * (b (n + m) - b n)| := by ring_nf
    _ ≤ |(p : ℝ) * (a (n + m) - a n)| + |(q : ℝ) * (b (n + m) - b n)| := abs_add_le _ _
    _ = (p : ℝ) * |a (n + m) - a n| + (q : ℝ) * |b (n + m) - b n| := by
        rw [abs_mul (p : ℝ), abs_mul (q : ℝ),
          abs_of_nonneg (a := (p : ℝ)) (Nat.cast_nonneg p),
          abs_of_nonneg (a := (q : ℝ)) (Nat.cast_nonneg q)]
    _ ≤ 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) :=
        add_le_add (nat_mul_cauchy_term_le p hφ₁ hn₁) (nat_mul_cauchy_term_le q hφ₂ hn₂)
    _ = 1 / ((k : ℝ) + 1) := by field_simp; ring

/-- Series Cauchy modulus counterpart of `isCauchyModulus_nat_linearComb` for natural-number linear
combinations `c_n = p a_n + q b_n` (`p, q ∈ ℕ`). -/
theorem isSeriesCauchyModulus_nat_linearComb {a b : ℕ → ℝ} (p q : ℕ) {φ₁ φ₂ : ℕ → ℕ}
    (hφ₁ : IsSeriesCauchyModulus a φ₁) (hφ₂ : IsSeriesCauchyModulus b φ₂) :
    IsSeriesCauchyModulus (fun n ↦ (p : ℝ) * a n + (q : ℝ) * b n)
      (fun k ↦ max (φ₁ (2 * p * (k + 1) - 1)) (φ₂ (2 * q * (k + 1) - 1))) := by
  have hsum : (fun n ↦ ∑ i ∈ Finset.range (n + 1), ((p : ℝ) * a i + (q : ℝ) * b i)) =
      fun n ↦ (p : ℝ) * (∑ i ∈ Finset.range (n + 1), a i) +
        (q : ℝ) * (∑ i ∈ Finset.range (n + 1), b i) := by
    ext n
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [isSeriesCauchyModulus_def, hsum]
  exact isCauchyModulus_nat_linearComb p q
    (isSeriesCauchyModulus_def a φ₁ ▸ hφ₁) (isSeriesCauchyModulus_def b φ₂ ▸ hφ₂)

/-- Quantitative additive contraction-perturbation lemma: if `a_n ∈ [0, 1]`, `c_n ≥ 0`,
`0 ≤ s_n ≤ L` (`L ∈ ℕ*`), `∑ a_n` diverges with rate `θ`, `∑ c_n` converges with series Cauchy
modulus `χ`, and `s_{n+1} ≤ (1 - a_n) s_n + c_n` for all `n ∈ ℕ`, then `s_n → 0` with rate of
convergence `Σ(k) = θ(χ(2k + 1) + 1 + ⌈ln(2L(k + 1))⌉) + 1`. -/
theorem isRateOfConvergence_xu_additive {a c s : ℕ → ℝ} {θ χ : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc₀ : ∀ n, 0 ≤ c n)
    (hs₀ : ∀ n, 0 ≤ s n) (hsL : ∀ n, s n ≤ (L : ℝ))
    (hθ : IsRateOfDivergence a θ) (hχ : IsSeriesCauchyModulus c χ)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + c n) :
    IsRateOfConvergence s 0
      (fun k ↦ θ (χ (2 * k + 1) + 1 +
        Nat.ceil (Real.log (2 * (L : ℝ) * ((k : ℝ) + 1)))) + 1) :=
  isRateOfConvergence_xu_add hL ha hc₀ hs₀ hsL hθ hχ hrec

/-- Sabach--Shtern recurrence upper bound: for `L > 0`, `J ≥ N ≥ 2`, `γ ∈ (0, 1]`, `c_n ≤ L`,
`s_0 ≤ L`, and `a_n = N / (γ(n + J))`, if `s_{n+1} ≤ (1 - γ a_{n+1}) s_n + (a_n - a_{n+1}) c_n`
for every `n ∈ ℕ`, then `s_n ≤ J L / (γ(n + J))` for all `n ∈ ℕ` (holding without needing
`0 ≤ s_n`). -/
theorem sabach_shtern_bound {s c : ℕ → ℝ} {L γ : ℝ} {J N : ℕ}
    (hL : 0 < L) (hN : 2 ≤ N) (hJN : N ≤ J) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hc : ∀ n, c n ≤ L) (hs₀ : s 0 ≤ L)
    (hrec :
      let a : ℕ → ℝ := fun n ↦ (N : ℝ) / (γ * ((n : ℝ) + (J : ℝ)))
      ∀ n, s (n + 1) ≤ (1 - γ * a (n + 1)) * s n + (a n - a (n + 1)) * c n) :
    ∀ n : ℕ, s n ≤ (J : ℝ) * L / (γ * ((n : ℝ) + (J : ℝ))) :=
  sabachShtern_le hL hN hJN hγ.1 hγ.2 hc hs₀ hrec

/-- Linear rate of convergence from a `C / (n + J)` decay bound: if `0 ≤ s_n ≤ C / (n + J)` for
all `n ∈ ℕ` with `J ≥ 1` and `C ≤ M` (`M : ℕ`), then `s_n → 0` with linear rate
`k ↦ M * (k + 1) - J`. -/
theorem isRateOfConvergence_of_le_div_add {s : ℕ → ℝ} {C : ℝ} {M J : ℕ} (hJ : 1 ≤ J)
    (hs₀ : ∀ n, 0 ≤ s n) (hs : ∀ n, s n ≤ C / ((n : ℝ) + (J : ℝ))) (hCM : C ≤ (M : ℝ)) :
    IsRateOfConvergence s 0 (fun k ↦ M * (k + 1) - J) := by
  rw [isRateOfConvergence_iff]
  intro k n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  have hnJ_nat : M * (k + 1) ≤ n + J := Nat.sub_le_iff_le_add.mp hn
  have hnJ_pos : (0 : ℝ) < (n : ℝ) + (J : ℝ) := by
    have hJpos : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hmul_le : C * ((k : ℝ) + 1) ≤ (n : ℝ) + (J : ℝ) := by
    have hcast : (M : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) + (J : ℝ) := by exact_mod_cast hnJ_nat
    exact (mul_le_mul_of_nonneg_right hCM hk1_pos.le).trans hcast
  exact (hs n).trans ((div_le_div_iff₀ hnJ_pos hk1_pos).mpr (by linarith))

end SequenceLemmas

/-! ### 4. Quantitative Parameter-Sequence Hypotheses and Implications -/

section ParameterHypotheses

/-- Quantitative parameter hypothesis `(H1α_n)`: `∑_{n=0}^∞ α_n = ∞` with rate of divergence
`σ₁`. -/
def IsH1Alpha (αSeq : ℕ → ℝ) (σ₁ : ℕ → ℕ) : Prop :=
  IsRateOfDivergence αSeq σ₁

/-- Definitional equality for `IsH1Alpha`. -/
theorem isH1Alpha_def (αSeq : ℕ → ℝ) (σ₁ : ℕ → ℕ) :
    IsH1Alpha αSeq σ₁ = IsRateOfDivergence αSeq σ₁ :=
  rfl

@[simp, grind =]
theorem isH1Alpha_iff {αSeq : ℕ → ℝ} {σ₁ : ℕ → ℕ} :
    IsH1Alpha αSeq σ₁ ↔ ∀ n : ℕ, (n : ℝ) ≤ ∑ i ∈ Finset.range (σ₁ n + 1), αSeq i :=
  isRateOfDivergence_iff

/-- Qualitative-iff-quantitative bridge for `(H1α_n)` when `α_n ≥ 0`. -/
theorem not_summable_iff_exists_isH1Alpha {αSeq : ℕ → ℝ} (hα : ∀ n, 0 ≤ αSeq n) :
    ¬ Summable αSeq ↔ ∃ σ₁ : ℕ → ℕ, IsH1Alpha αSeq σ₁ :=
  not_summable_iff_exists_isRateOfDivergence hα

/-- Quantitative parameter hypothesis `(H2α_n)`: `∑_{n=0}^∞ |α_n - α_{n+1}| < ∞` with series
Cauchy modulus `σ₂`. -/
def IsH2Alpha (αSeq : ℕ → ℝ) (σ₂ : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun n ↦ |αSeq n - αSeq (n + 1)|) σ₂

/-- Definitional equality for `IsH2Alpha`. -/
theorem isH2Alpha_def (αSeq : ℕ → ℝ) (σ₂ : ℕ → ℕ) :
    IsH2Alpha αSeq σ₂ = IsSeriesCauchyModulus (fun n ↦ |αSeq n - αSeq (n + 1)|) σ₂ :=
  rfl

@[simp, grind =]
theorem isH2Alpha_iff {αSeq : ℕ → ℝ} {σ₂ : ℕ → ℕ} :
    IsH2Alpha αSeq σ₂ ↔
      ∀ k n p : ℕ, σ₂ k ≤ n →
        |(∑ i ∈ Finset.range (n + p + 1), |αSeq i - αSeq (i + 1)|) -
          (∑ i ∈ Finset.range (n + 1), |αSeq i - αSeq (i + 1)|)| ≤ 1 / ((k : ℝ) + 1) :=
  isSeriesCauchyModulus_iff

/-- Block-sum bound from `IsH2Alpha`: `∑_{i=n+1}^{n+p} |α_i - α_{i+1}| ≤ 1 / (k + 1)` whenever
`σ₂ k ≤ n`. -/
theorem IsH2Alpha.sum_Icc_le {αSeq : ℕ → ℝ} {σ₂ : ℕ → ℕ} (h : IsH2Alpha αSeq σ₂) {k n : ℕ}
    (hn : σ₂ k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), |αSeq i - αSeq (i + 1)| ≤ 1 / ((k : ℝ) + 1) :=
  sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) h hn p

/-- Qualitative-iff-quantitative bridge for `(H2α_n)`. -/
theorem summable_abs_sub_iff_exists_isH2Alpha {αSeq : ℕ → ℝ} :
    Summable (fun n ↦ |αSeq n - αSeq (n + 1)|) ↔ ∃ σ₂ : ℕ → ℕ, IsH2Alpha αSeq σ₂ :=
  summable_iff_exists_isSeriesCauchyModulus fun _ ↦ abs_nonneg _

/-- Quantitative parameter hypothesis `(H3α_n)`: `lim_{n → ∞} α_n = 0` with rate of convergence
`σ₃`. -/
def IsH3Alpha (αSeq : ℕ → ℝ) (σ₃ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence αSeq 0 σ₃

/-- Definitional equality for `IsH3Alpha`. -/
theorem isH3Alpha_def (αSeq : ℕ → ℝ) (σ₃ : ℕ → ℕ) :
    IsH3Alpha αSeq σ₃ = IsRateOfConvergence αSeq 0 σ₃ :=
  rfl

@[simp, grind =]
theorem isH3Alpha_iff {αSeq : ℕ → ℝ} {σ₃ : ℕ → ℕ} :
    IsH3Alpha αSeq σ₃ ↔ ∀ k n : ℕ, σ₃ k ≤ n → |αSeq n| ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsH3Alpha, isRateOfConvergence_iff, Real.dist_eq, sub_zero]

/-- Qualitative-iff-quantitative bridge for `(H3α_n)`. -/
theorem tendsto_zero_iff_exists_isH3Alpha {αSeq : ℕ → ℝ} :
    Filter.Tendsto αSeq Filter.atTop (nhds 0) ↔ ∃ σ₃ : ℕ → ℕ, IsH3Alpha αSeq σ₃ :=
  tendsto_iff_exists_isRateOfConvergence

/-- Quantitative parameter hypothesis `(H1λ_n)` (for positive step sizes `λ_n > 0`):
`∑_{n=0}^∞ |1 - λ_{n+1} / λ_n| < ∞` with series Cauchy modulus `γ₁`. -/
def IsH1Lambda (lamSeq : ℕ → ℝ) (γ₁ : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) γ₁

/-- Definitional equality for `IsH1Lambda`. -/
theorem isH1Lambda_def (lamSeq : ℕ → ℝ) (γ₁ : ℕ → ℕ) :
    IsH1Lambda lamSeq γ₁ = IsSeriesCauchyModulus (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) γ₁ :=
  rfl

@[simp, grind =]
theorem isH1Lambda_iff {lamSeq : ℕ → ℝ} {γ₁ : ℕ → ℕ} :
    IsH1Lambda lamSeq γ₁ ↔
      ∀ k n p : ℕ, γ₁ k ≤ n →
        |(∑ i ∈ Finset.range (n + p + 1), |1 - lamSeq (i + 1) / lamSeq i|) -
          (∑ i ∈ Finset.range (n + 1), |1 - lamSeq (i + 1) / lamSeq i|)| ≤
          1 / ((k : ℝ) + 1) :=
  isSeriesCauchyModulus_iff

/-- Block-sum bound from `IsH1Lambda`. -/
theorem IsH1Lambda.sum_Icc_le {lamSeq : ℕ → ℝ} {γ₁ : ℕ → ℕ} (h : IsH1Lambda lamSeq γ₁) {k n : ℕ}
    (hn : γ₁ k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), |1 - lamSeq (i + 1) / lamSeq i| ≤ 1 / ((k : ℝ) + 1) :=
  sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) h hn p

/-- Qualitative-iff-quantitative bridge for `(H1λ_n)`. -/
theorem summable_ratio_succ_iff_exists_isH1Lambda {lamSeq : ℕ → ℝ} :
    Summable (fun n ↦ |1 - lamSeq (n + 1) / lamSeq n|) ↔ ∃ γ₁ : ℕ → ℕ, IsH1Lambda lamSeq γ₁ :=
  summable_iff_exists_isSeriesCauchyModulus fun _ ↦ abs_nonneg _

/-- Quantitative parameter hypothesis `(H1λ_n^*)` (for positive step sizes `λ_n > 0`):
`∑_{n=0}^∞ |1 - λ_n / λ_{n+1}| < ∞` with series Cauchy modulus `γ₁Star`. -/
def IsH1StarLambda (lamSeq : ℕ → ℝ) (γ₁Star : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) γ₁Star

/-- Definitional equality for `IsH1StarLambda`. -/
theorem isH1StarLambda_def (lamSeq : ℕ → ℝ) (γ₁Star : ℕ → ℕ) :
    IsH1StarLambda lamSeq γ₁Star =
      IsSeriesCauchyModulus (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) γ₁Star :=
  rfl

@[simp, grind =]
theorem isH1StarLambda_iff {lamSeq : ℕ → ℝ} {γ₁Star : ℕ → ℕ} :
    IsH1StarLambda lamSeq γ₁Star ↔
      ∀ k n p : ℕ, γ₁Star k ≤ n →
        |(∑ i ∈ Finset.range (n + p + 1), |1 - lamSeq i / lamSeq (i + 1)|) -
          (∑ i ∈ Finset.range (n + 1), |1 - lamSeq i / lamSeq (i + 1)|)| ≤
          1 / ((k : ℝ) + 1) :=
  isSeriesCauchyModulus_iff

/-- Block-sum bound from `IsH1StarLambda`. -/
theorem IsH1StarLambda.sum_Icc_le {lamSeq : ℕ → ℝ} {γ₁Star : ℕ → ℕ}
    (h : IsH1StarLambda lamSeq γ₁Star) {k n : ℕ} (hn : γ₁Star k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), |1 - lamSeq i / lamSeq (i + 1)| ≤ 1 / ((k : ℝ) + 1) :=
  sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) h hn p

/-- Qualitative-iff-quantitative bridge for `(H1λ_n^*)`. -/
theorem summable_ratio_pred_iff_exists_isH1StarLambda {lamSeq : ℕ → ℝ} :
    Summable (fun n ↦ |1 - lamSeq n / lamSeq (n + 1)|) ↔
      ∃ γ₁Star : ℕ → ℕ, IsH1StarLambda lamSeq γ₁Star :=
  summable_iff_exists_isSeriesCauchyModulus fun _ ↦ abs_nonneg _

/-- Quantitative parameter hypothesis `(H2λ_n)`: `Λ ∈ ℕ*` and `NΛ ∈ ℕ` satisfy
`λ_n ≥ 1 / Λ` for all `n ≥ NΛ`. -/
def IsH2Lambda (lamSeq : ℕ → ℝ) (Λ NΛ : ℕ) : Prop :=
  1 ≤ Λ ∧ ∀ n : ℕ, NΛ ≤ n → 1 / (Λ : ℝ) ≤ lamSeq n

/-- Definitional equality for `IsH2Lambda`. -/
theorem isH2Lambda_def (lamSeq : ℕ → ℝ) (Λ NΛ : ℕ) :
    IsH2Lambda lamSeq Λ NΛ = (1 ≤ Λ ∧ ∀ n : ℕ, NΛ ≤ n → 1 / (Λ : ℝ) ≤ lamSeq n) :=
  rfl

@[simp, grind =]
theorem isH2Lambda_iff {lamSeq : ℕ → ℝ} {Λ NΛ : ℕ} :
    IsH2Lambda lamSeq Λ NΛ ↔ 1 ≤ Λ ∧ ∀ n : ℕ, NΛ ≤ n → 1 / (Λ : ℝ) ≤ lamSeq n :=
  Iff.rfl

/-- Under `IsH2Lambda lamSeq Λ NΛ`, every index `n ≥ NΛ` satisfies `0 < lamSeq n`. -/
theorem IsH2Lambda.pos_of_le {lamSeq : ℕ → ℝ} {Λ NΛ : ℕ} (h : IsH2Lambda lamSeq Λ NΛ) {n : ℕ}
    (hn : NΛ ≤ n) : 0 < lamSeq n := by
  have hΛ : (0 : ℝ) < 1 / (Λ : ℝ) := by
    have : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast h.1
    positivity
  exact hΛ.trans_le (h.2 n hn)

/-- Quantitative parameter hypothesis `(H3λ_n)`: `∑_{n=0}^∞ |λ_n - λ_{n+1}| < ∞` with series
Cauchy modulus `γ₃`. -/
def IsH3Lambda (lamSeq : ℕ → ℝ) (γ₃ : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun n ↦ |lamSeq n - lamSeq (n + 1)|) γ₃

/-- Definitional equality for `IsH3Lambda`. -/
theorem isH3Lambda_def (lamSeq : ℕ → ℝ) (γ₃ : ℕ → ℕ) :
    IsH3Lambda lamSeq γ₃ = IsSeriesCauchyModulus (fun n ↦ |lamSeq n - lamSeq (n + 1)|) γ₃ :=
  rfl

@[simp, grind =]
theorem isH3Lambda_iff {lamSeq : ℕ → ℝ} {γ₃ : ℕ → ℕ} :
    IsH3Lambda lamSeq γ₃ ↔
      ∀ k n p : ℕ, γ₃ k ≤ n →
        |(∑ i ∈ Finset.range (n + p + 1), |lamSeq i - lamSeq (i + 1)|) -
          (∑ i ∈ Finset.range (n + 1), |lamSeq i - lamSeq (i + 1)|)| ≤
          1 / ((k : ℝ) + 1) :=
  isSeriesCauchyModulus_iff

/-- Block-sum bound from `IsH3Lambda`. -/
theorem IsH3Lambda.sum_Icc_le {lamSeq : ℕ → ℝ} {γ₃ : ℕ → ℕ} (h : IsH3Lambda lamSeq γ₃) {k n : ℕ}
    (hn : γ₃ k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), |lamSeq i - lamSeq (i + 1)| ≤ 1 / ((k : ℝ) + 1) :=
  sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ abs_nonneg _) h hn p

/-- Qualitative-iff-quantitative bridge for `(H3λ_n)`. -/
theorem summable_abs_sub_iff_exists_isH3Lambda {lamSeq : ℕ → ℝ} :
    Summable (fun n ↦ |lamSeq n - lamSeq (n + 1)|) ↔ ∃ γ₃ : ℕ → ℕ, IsH3Lambda lamSeq γ₃ :=
  summable_iff_exists_isSeriesCauchyModulus fun _ ↦ abs_nonneg _

/-- Quantitative parameter hypothesis `(H1e_n)`: `∑_{n=0}^∞ ‖e_n‖ < ∞` with series Cauchy modulus
`θ₁`. -/
def IsH1Error {X : Type*} [SeminormedAddCommGroup X] (eSeq : ℕ → X) (θ₁ : ℕ → ℕ) : Prop :=
  IsSeriesCauchyModulus (fun n ↦ ‖eSeq n‖) θ₁

/-- Definitional equality for `IsH1Error`. -/
theorem isH1Error_def {X : Type*} [SeminormedAddCommGroup X] (eSeq : ℕ → X) (θ₁ : ℕ → ℕ) :
    IsH1Error eSeq θ₁ = IsSeriesCauchyModulus (fun n ↦ ‖eSeq n‖) θ₁ :=
  rfl

@[simp, grind =]
theorem isH1Error_iff {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {θ₁ : ℕ → ℕ} :
    IsH1Error eSeq θ₁ ↔
      ∀ k n p : ℕ, θ₁ k ≤ n →
        |∑ i ∈ Finset.range (n + p + 1), ‖eSeq i‖ -
          ∑ i ∈ Finset.range (n + 1), ‖eSeq i‖| ≤ 1 / ((k : ℝ) + 1) :=
  isSeriesCauchyModulus_iff

/-- Block-sum bound from `IsH1Error`. -/
theorem IsH1Error.sum_Icc_le {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {θ₁ : ℕ → ℕ}
    (h : IsH1Error eSeq θ₁) {k n : ℕ} (hn : θ₁ k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p), ‖eSeq i‖ ≤ 1 / ((k : ℝ) + 1) :=
  sum_Icc_le_of_isSeriesCauchyModulus (fun _ ↦ norm_nonneg _) h hn p

/-- Summability of norms from `IsH1Error`. -/
theorem IsH1Error.summable {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {θ₁ : ℕ → ℕ}
    (h : IsH1Error eSeq θ₁) : Summable (fun n ↦ ‖eSeq n‖) :=
  summable_of_isSeriesCauchyModulus (fun _ ↦ norm_nonneg _) h

/-- Qualitative-iff-quantitative bridge for `(H1e_n)`. -/
theorem summable_norm_iff_exists_isH1Error {X : Type*} [SeminormedAddCommGroup X]
    {eSeq : ℕ → X} :
    Summable (fun n ↦ ‖eSeq n‖) ↔ ∃ θ₁ : ℕ → ℕ, IsH1Error eSeq θ₁ :=
  summable_iff_exists_isSeriesCauchyModulus fun _ ↦ norm_nonneg _

/-- Quantitative parameter hypothesis `(H2e_n)`: `lim_{n → ∞} ‖e_n‖ = 0` with rate of convergence
`θ₂`. -/
def IsH2Error {X : Type*} [SeminormedAddCommGroup X] (eSeq : ℕ → X) (θ₂ : ℕ → ℕ) : Prop :=
  IsRateOfConvergence (fun n ↦ ‖eSeq n‖) 0 θ₂

/-- Definitional equality for `IsH2Error`. -/
theorem isH2Error_def {X : Type*} [SeminormedAddCommGroup X] (eSeq : ℕ → X) (θ₂ : ℕ → ℕ) :
    IsH2Error eSeq θ₂ = IsRateOfConvergence (fun n ↦ ‖eSeq n‖) 0 θ₂ :=
  rfl

@[simp, grind =]
theorem isH2Error_iff {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {θ₂ : ℕ → ℕ} :
    IsH2Error eSeq θ₂ ↔ ∀ k n : ℕ, θ₂ k ≤ n → ‖eSeq n‖ ≤ 1 / ((k : ℝ) + 1) := by
  simp only [IsH2Error, isRateOfConvergence_iff, Real.dist_eq, sub_zero,
    abs_of_nonneg (norm_nonneg _)]

/-- Qualitative-iff-quantitative bridge for `(H2e_n)`. -/
theorem tendsto_norm_zero_iff_exists_isH2Error {X : Type*} [SeminormedAddCommGroup X]
    {eSeq : ℕ → X} :
    Filter.Tendsto (fun n ↦ ‖eSeq n‖) Filter.atTop (nhds 0) ↔
      ∃ θ₂ : ℕ → ℕ, IsH2Error eSeq θ₂ :=
  tendsto_iff_exists_isRateOfConvergence

/-- Quantitative parameter hypothesis `(H3e_n)`: `E ∈ ℕ*` is an upper bound on the convergent
error-norm series `∑_{n=0}^∞ ‖e_n‖`. -/
def IsH3Error {X : Type*} [SeminormedAddCommGroup X] (eSeq : ℕ → X) (E : ℕ) : Prop :=
  1 ≤ E ∧ Summable (fun n ↦ ‖eSeq n‖) ∧ (∑' n, ‖eSeq n‖) ≤ (E : ℝ)

/-- Definitional equality for `IsH3Error`. -/
theorem isH3Error_def {X : Type*} [SeminormedAddCommGroup X] (eSeq : ℕ → X) (E : ℕ) :
    IsH3Error eSeq E = (1 ≤ E ∧ Summable (fun n ↦ ‖eSeq n‖) ∧ (∑' n, ‖eSeq n‖) ≤ (E : ℝ)) :=
  rfl

@[simp, grind =]
theorem isH3Error_iff {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {E : ℕ} :
    IsH3Error eSeq E ↔ 1 ≤ E ∧ Summable (fun n ↦ ‖eSeq n‖) ∧ (∑' n, ‖eSeq n‖) ≤ (E : ℝ) :=
  Iff.rfl

/-- Characterization of `IsH3Error` via uniform bounds on all finite prefix sums
`∑ i ∈ Finset.range n, ‖eSeq i‖ ≤ E`. -/
theorem isH3Error_iff_sum_range_le {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X}
    {E : ℕ} :
    IsH3Error eSeq E ↔ 1 ≤ E ∧ ∀ n : ℕ, ∑ i ∈ Finset.range n, ‖eSeq i‖ ≤ (E : ℝ) := by
  refine ⟨fun ⟨hE, hsum, htsum⟩ ↦ ⟨hE, fun n ↦
    (hsum.sum_le_tsum (Finset.range n) fun _ _ ↦ norm_nonneg _).trans htsum⟩, ?_⟩
  rintro ⟨hE, hle⟩
  have hsum : Summable (fun n ↦ ‖eSeq n‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hle
  exact ⟨hE, hsum, le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hle)⟩

/-- Characterization of `IsH3Error` via inclusive partial sums
`∑ i ∈ Finset.range (m + 1), ‖eSeq i‖ ≤ E`. -/
theorem isH3Error_iff_sum_range_succ_le {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X}
    {E : ℕ} :
    IsH3Error eSeq E ↔ 1 ≤ E ∧ ∀ m : ℕ, ∑ i ∈ Finset.range (m + 1), ‖eSeq i‖ ≤ (E : ℝ) := by
  rw [isH3Error_iff_sum_range_le]
  refine ⟨fun ⟨hE, hle⟩ ↦ ⟨hE, fun m ↦ hle (m + 1)⟩, fun ⟨hE, hle⟩ ↦ ⟨hE, ?_⟩⟩
  rintro (_ | m)
  · simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_nonneg]
  · exact hle m

/-- If `(H1e_n)` holds with series Cauchy modulus `θ₁`, then `(H2e_n)` holds with rate
`k ↦ θ₁ k + 1`. -/
theorem IsH1Error.isH2Error {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {θ₁ : ℕ → ℕ}
    (h : IsH1Error eSeq θ₁) :
    IsH2Error eSeq (fun k ↦ θ₁ k + 1) := by
  rw [isH2Error_iff]
  intro k n hn
  have hsub : θ₁ k ≤ n - 1 := by omega
  have htail := h.sum_Icc_le hsub 1
  have hn_eq : n - 1 + 1 = n := by omega
  simpa only [hn_eq, Finset.Icc_self, Finset.sum_singleton] using htail

/-- If `(H1e_n)` holds with series Cauchy modulus `θ₁`, then `(H3e_n)` holds with bound
`E = ⌈∑_{i=0}^{θ₁(0)} ‖e_i‖⌉ + 1`. -/
theorem IsH1Error.isH3Error {X : Type*} [SeminormedAddCommGroup X] {eSeq : ℕ → X} {θ₁ : ℕ → ℕ}
    (h : IsH1Error eSeq θ₁) :
    IsH3Error eSeq (Nat.ceil (∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖) + 1) := by
  rw [isH3Error_iff_sum_range_succ_le]
  refine ⟨Nat.le_add_left 1 _, fun m ↦ ?_⟩
  set S₀ : ℝ := ∑ i ∈ Finset.range (θ₁ 0 + 1), ‖eSeq i‖
  have hceil : S₀ + 1 ≤ ((Nat.ceil S₀ + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil S₀]
  rcases le_or_gt m (θ₁ 0) with hm | hm
  · have hsub : ∑ i ∈ Finset.range (m + 1), ‖eSeq i‖ ≤ S₀ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.add_le_add_right hm 1))
        fun _ _ _ ↦ norm_nonneg _
    linarith
  · obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hm.le
    have hsplit : ∑ i ∈ Finset.range (m + 1), ‖eSeq i‖ =
        S₀ + ∑ i ∈ Finset.Icc (θ₁ 0 + 1) (θ₁ 0 + p), ‖eSeq i‖ := by
      have hm1 : m + 1 = θ₁ 0 + p + 1 := by omega
      rw [hm1, ← Finset.sum_range_add_sum_Ico (fun i ↦ ‖eSeq i‖)
        (by omega : θ₁ 0 + 1 ≤ θ₁ 0 + p + 1)]
      rfl
    have htail := h.sum_Icc_le (k := 0) (n := θ₁ 0) le_rfl p
    norm_num at htail
    linarith

private lemma sum_range_succ_sub_eq_sum_Icc_of_nonneg {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (n p : ℕ) :
    |∑ i ∈ Finset.range (n + p + 1), a i - ∑ i ∈ Finset.range (n + 1), a i| =
      ∑ i ∈ Finset.Icc (n + 1) (n + p), a i := by
  have hsplit : ∑ i ∈ Finset.range (n + p + 1), a i =
      ∑ i ∈ Finset.range (n + 1), a i + ∑ i ∈ Finset.Icc (n + 1) (n + p), a i :=
    (Finset.sum_range_add_sum_Ico a (by omega : n + 1 ≤ n + p + 1)).symm
  rw [hsplit, add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ ha i)]

private lemma lambda_mul_cauchy_tail_le {lamSeq : ℕ → ℝ} {γ₃ : ℕ → ℕ} (Λ : ℕ) (hΛ : 1 ≤ Λ)
    (h3 : IsH3Lambda lamSeq γ₃) {k n : ℕ} (hn : γ₃ (Λ * (k + 1) - 1) ≤ n) (p : ℕ) :
    (Λ : ℝ) * ∑ i ∈ Finset.Icc (n + 1) (n + p), |lamSeq i - lamSeq (i + 1)| ≤
      1 / ((k : ℝ) + 1) := by
  have hpos_idx : 1 ≤ Λ * (k + 1) := Nat.mul_pos hΛ (Nat.succ_pos k)
  have htail := h3.sum_Icc_le hn p
  have hden : (((Λ * (k + 1) - 1 : ℕ) : ℝ) + 1) = (Λ : ℝ) * ((k : ℝ) + 1) := by
    have hnat : (Λ * (k + 1) - 1) + 1 = Λ * (k + 1) := Nat.sub_add_cancel hpos_idx
    have hcast : (((Λ * (k + 1) - 1) + 1 : ℕ) : ℝ) = ((Λ * (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast ⊢
    exact hcast
  have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛ
  calc (Λ : ℝ) * ∑ i ∈ Finset.Icc (n + 1) (n + p), |lamSeq i - lamSeq (i + 1)|
      ≤ (Λ : ℝ) * (1 / (((Λ * (k + 1) - 1 : ℕ) : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left htail hΛ_pos.le
    _ = (Λ : ℝ) * (1 / ((Λ : ℝ) * ((k : ℝ) + 1))) := by rw [hden]
    _ = 1 / ((k : ℝ) + 1) := by field_simp

/-- If `(H2λ_n)` holds with `(Λ, NΛ)` and `(H3λ_n)` holds with modulus `γ₃`, then `(H1λ_n)` holds
with modulus `k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))`. -/
theorem IsH2Lambda.isH1Lambda {lamSeq : ℕ → ℝ} {Λ NΛ : ℕ} {γ₃ : ℕ → ℕ}
    (h2 : IsH2Lambda lamSeq Λ NΛ) (h3 : IsH3Lambda lamSeq γ₃) :
    IsH1Lambda lamSeq (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))) := by
  rw [isH1Lambda_iff]
  intro k n p hn
  have hNΛ : NΛ ≤ n := (le_max_left _ _).trans hn
  have hγ₃ : γ₃ (Λ * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hn
  rw [sum_range_succ_sub_eq_sum_Icc_of_nonneg (fun _ ↦ abs_nonneg _)]
  have hterm : ∀ i ∈ Finset.Icc (n + 1) (n + p),
      |1 - lamSeq (i + 1) / lamSeq i| ≤ (Λ : ℝ) * |lamSeq i - lamSeq (i + 1)| := by
    intro i hi
    have hi_ge : NΛ ≤ i := by
      rw [Finset.mem_Icc] at hi
      omega
    have hlam_pos : 0 < lamSeq i := h2.pos_of_le hi_ge
    have hlam_ge : 1 / (Λ : ℝ) ≤ lamSeq i := h2.2 i hi_ge
    have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast h2.1
    have hinv_le : (lamSeq i)⁻¹ ≤ (Λ : ℝ) :=
      (inv_le_comm₀ hlam_pos hΛ_pos).mpr (by simpa only [one_div] using hlam_ge)
    have hrewrite :
        |1 - lamSeq (i + 1) / lamSeq i| = (lamSeq i)⁻¹ * |lamSeq i - lamSeq (i + 1)| := by
      have hsub : 1 - lamSeq (i + 1) / lamSeq i = (lamSeq i - lamSeq (i + 1)) / lamSeq i := by
        field_simp
      rw [hsub, abs_div, abs_of_pos hlam_pos, div_eq_inv_mul]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  calc ∑ i ∈ Finset.Icc (n + 1) (n + p), |1 - lamSeq (i + 1) / lamSeq i|
      ≤ ∑ i ∈ Finset.Icc (n + 1) (n + p), (Λ : ℝ) * |lamSeq i - lamSeq (i + 1)| :=
        Finset.sum_le_sum hterm
    _ = (Λ : ℝ) * ∑ i ∈ Finset.Icc (n + 1) (n + p), |lamSeq i - lamSeq (i + 1)| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / ((k : ℝ) + 1) := lambda_mul_cauchy_tail_le Λ h2.1 h3 hγ₃ p

/-- If `(H2λ_n)` holds with `(Λ, NΛ)` and `(H3λ_n)` holds with modulus `γ₃`, then `(H1λ_n^*)` holds
with the same modulus `k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))`. -/
theorem IsH2Lambda.isH1StarLambda {lamSeq : ℕ → ℝ} {Λ NΛ : ℕ} {γ₃ : ℕ → ℕ}
    (h2 : IsH2Lambda lamSeq Λ NΛ) (h3 : IsH3Lambda lamSeq γ₃) :
    IsH1StarLambda lamSeq (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))) := by
  rw [isH1StarLambda_iff]
  intro k n p hn
  have hNΛ : NΛ ≤ n := (le_max_left _ _).trans hn
  have hγ₃ : γ₃ (Λ * (k + 1) - 1) ≤ n := (le_max_right _ _).trans hn
  rw [sum_range_succ_sub_eq_sum_Icc_of_nonneg (fun _ ↦ abs_nonneg _)]
  have hterm : ∀ i ∈ Finset.Icc (n + 1) (n + p),
      |1 - lamSeq i / lamSeq (i + 1)| ≤ (Λ : ℝ) * |lamSeq i - lamSeq (i + 1)| := by
    intro i hi
    have hi1_ge : NΛ ≤ i + 1 := by
      rw [Finset.mem_Icc] at hi
      omega
    have hlam_pos : 0 < lamSeq (i + 1) := h2.pos_of_le hi1_ge
    have hlam_ge : 1 / (Λ : ℝ) ≤ lamSeq (i + 1) := h2.2 (i + 1) hi1_ge
    have hΛ_pos : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast h2.1
    have hinv_le : (lamSeq (i + 1))⁻¹ ≤ (Λ : ℝ) :=
      (inv_le_comm₀ hlam_pos hΛ_pos).mpr (by simpa only [one_div] using hlam_ge)
    have hrewrite :
        |1 - lamSeq i / lamSeq (i + 1)| = (lamSeq (i + 1))⁻¹ * |lamSeq i - lamSeq (i + 1)| := by
      have hsub : 1 - lamSeq i / lamSeq (i + 1) = (lamSeq (i + 1) - lamSeq i) / lamSeq (i + 1) := by
        field_simp
      rw [hsub, abs_div, abs_of_pos hlam_pos, abs_sub_comm, div_eq_inv_mul]
    rw [hrewrite]
    exact mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)
  calc ∑ i ∈ Finset.Icc (n + 1) (n + p), |1 - lamSeq i / lamSeq (i + 1)|
      ≤ ∑ i ∈ Finset.Icc (n + 1) (n + p), (Λ : ℝ) * |lamSeq i - lamSeq (i + 1)| :=
        Finset.sum_le_sum hterm
    _ = (Λ : ℝ) * ∑ i ∈ Finset.Icc (n + 1) (n + p), |lamSeq i - lamSeq (i + 1)| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 1 / ((k : ℝ) + 1) := lambda_mul_cauchy_tail_le Λ h2.1 h3 hγ₃ p

/-- Combined statement that `(H2λ_n)` and `(H3λ_n)` jointly imply both `(H1λ_n)` and `(H1λ_n^*)`
with the shared modulus `k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))`. -/
theorem isH1Lambda_and_isH1StarLambda_of_isH2Lambda_isH3Lambda {lamSeq : ℕ → ℝ} {Λ NΛ : ℕ}
    {γ₃ : ℕ → ℕ} (h2 : IsH2Lambda lamSeq Λ NΛ) (h3 : IsH3Lambda lamSeq γ₃) :
    IsH1Lambda lamSeq (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))) ∧
      IsH1StarLambda lamSeq (fun k ↦ max NΛ (γ₃ (Λ * (k + 1) - 1))) :=
  ⟨h2.isH1Lambda h3, h2.isH1StarLambda h3⟩

/-- For a positive sequence `lamSeq : ℕ → ℝ`, `0 < ⨅ n : ℕ, lamSeq n` holds if and only if there
exists `Λ ∈ ℕ*` such that `IsH2Lambda lamSeq Λ 0` (`λ_n ≥ 1 / Λ` for all `n ∈ ℕ`). -/
theorem pos_ciInf_iff_exists_pos_le {lamSeq : ℕ → ℝ} (hlam : ∀ n, 0 < lamSeq n) :
    0 < (⨅ n : ℕ, lamSeq n) ↔ ∃ Λ : ℕ, IsH2Lambda lamSeq Λ 0 := by
  refine ⟨fun hinf ↦ ?_, fun ⟨Λ, hΛ⟩ ↦ ?_⟩
  · have hbdd : BddBelow (Set.range lamSeq) := ⟨0, by rintro _ ⟨n, rfl⟩; exact (hlam n).le⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hinf
    refine ⟨k + 1, Nat.le_add_left 1 k, fun n _ ↦ ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    exact hk.le.trans (ciInf_le hbdd n)
  · have hΛ_pos : (0 : ℝ) < 1 / (Λ : ℝ) := by
      have : (0 : ℝ) < (Λ : ℝ) := by exact_mod_cast hΛ.1
      positivity
    exact hΛ_pos.trans_le (le_ciInf fun n ↦ hΛ.2 n (Nat.zero_le n))

end ParameterHypotheses

/-! ### 5. Joint Consistency Witness for Parameter-Sequence Hypotheses -/

section Witnesses

private lemma sum_Icc_telescoping_inv_le {k n : ℕ} (hn : k ≤ n) (p : ℕ) :
    ∑ i ∈ Finset.Icc (n + 1) (n + p),
        |(1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)| ≤
      1 / ((k : ℝ) + 1) := by
  rcases eq_or_ne p 0 with rfl | hp
  · have hemp : Finset.Icc (n + 1) n = ∅ := Finset.Icc_eq_empty_of_lt (Nat.lt_succ_self n)
    rw [add_zero, hemp, Finset.sum_empty]
    positivity
  · have hnonneg : ∀ i : ℕ,
        0 ≤ (1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1) := fun i ↦ by
      refine sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) ?_)
      push_cast
      linarith
    have hsimp_abs : ∑ i ∈ Finset.Icc (n + 1) (n + p),
          |(1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)| =
        ∑ i ∈ Finset.Icc (n + 1) (n + p),
          ((1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hnonneg i)
    have htel_eq : ∀ r : ℕ, 1 ≤ r →
        ∑ i ∈ Finset.Icc (n + 1) (n + r),
          ((1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) =
        1 / (((n + 1 : ℕ) : ℝ) + 1) - 1 / (((n + r + 1 : ℕ) : ℝ) + 1) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => simp only [Finset.Icc_self, Finset.sum_singleton]
      | succ r hr ihr =>
        have hins : Finset.Icc (n + 1) (n + (r + 1)) =
            insert (n + r + 1) (Finset.Icc (n + 1) (n + r)) := by
          ext j
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihr]
        push_cast
        ring
    have htel_le :
        ∑ i ∈ Finset.Icc (n + 1) (n + p),
          ((1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)) ≤
        1 / (((n + 1 : ℕ) : ℝ) + 1) := by
      rw [htel_eq p (Nat.pos_of_ne_zero hp)]
      have hpos : (0 : ℝ) ≤ 1 / (((n + p + 1 : ℕ) : ℝ) + 1) := by positivity
      linarith
    rw [hsimp_abs]
    refine htel_le.trans (one_div_le_one_div_of_le (by positivity) ?_)
    have hkn : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast
    linarith

/-- Non-vacuity and joint consistency witness: the concrete parameter sequences
`α_n = 1 / (n + 1)` in `[0, 1]` and `λ_n = 1 + 1 / (n + 1)` in `(0, ∞)` together with any
exponentially decaying normed-space error sequence `(1 / 2)^{n+1} • v` (`‖v‖ ≤ 1`) simultaneously
inhabit all ten quantitative hypotheses `(H1α_n)`--`(H3α_n)`, `(H1λ_n)`, `(H1λ_n^*)`,
`(H2λ_n)`--`(H3λ_n)`, and `(H1e_n)`--`(H3e_n)`. -/
theorem parameter_hypotheses_joint_witness {X : Type*} [SeminormedAddCommGroup X]
    [Module ℝ X] [IsBoundedSMul ℝ X] {v : X} (hv : ‖v‖ ≤ 1) :
    let αSeq : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let lamSeq : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
    let eSeq : ℕ → X := fun n ↦ ((1 / 2 : ℝ) ^ (n + 1)) • v
    (∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ n, 0 < lamSeq n) ∧
      IsH1Alpha αSeq (fun n ↦ 4 ^ n - 1) ∧
      IsH2Alpha αSeq id ∧
      IsH3Alpha αSeq id ∧
      IsH2Lambda lamSeq 1 0 ∧
      IsH3Lambda lamSeq id ∧
      IsH1Lambda lamSeq id ∧
      IsH1StarLambda lamSeq id ∧
      (∃ θ₁ θ₂ : ℕ → ℕ, ∃ E : ℕ,
        IsH1Error eSeq θ₁ ∧ IsH2Error eSeq θ₂ ∧ IsH3Error eSeq E) := by
  intro αSeq lamSeq eSeq
  have hα_mem : ∀ n, αSeq n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [αSeq]; positivity,
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  have hlam_pos : ∀ n, 0 < lamSeq n := fun n ↦ by dsimp [lamSeq]; positivity
  have hα2 : IsH2Alpha αSeq id := by
    rw [isH2Alpha_iff]
    intro k n p hn
    rw [sum_range_succ_sub_eq_sum_Icc_of_nonneg (fun _ ↦ abs_nonneg _)]
    exact sum_Icc_telescoping_inv_le hn p
  have hlam2 : IsH2Lambda lamSeq 1 0 :=
    ⟨le_rfl, fun n _ ↦ by
      dsimp [lamSeq]
      have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
      linarith [show (1 : ℝ) / (1 : ℝ) = 1 by norm_num]⟩
  have hlam3 : IsH3Lambda lamSeq id := by
    rw [isH3Lambda_iff]
    intro k n p hn
    rw [sum_range_succ_sub_eq_sum_Icc_of_nonneg (fun _ ↦ abs_nonneg _)]
    have heq : ∑ i ∈ Finset.Icc (n + 1) (n + p), |lamSeq i - lamSeq (i + 1)| =
        ∑ i ∈ Finset.Icc (n + 1) (n + p),
          |(1 : ℝ) / ((i : ℝ) + 1) - 1 / (((i + 1 : ℕ) : ℝ) + 1)| := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [lamSeq]
      congr 1
      ring
    rw [heq]
    exact sum_Icc_telescoping_inv_le hn p
  have h1_eq : (fun k : ℕ ↦ max 0 (id (1 * (k + 1) - 1))) = id := by
    ext k
    simp only [one_mul, Nat.add_sub_cancel, id_eq, Nat.zero_max]
  have hlam1 : IsH1Lambda lamSeq id := h1_eq ▸ hlam2.isH1Lambda hlam3
  have hlam1s : IsH1StarLambda lamSeq id := h1_eq ▸ hlam2.isH1StarLambda hlam3
  have hsum_e : Summable (fun n ↦ ‖eSeq n‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((summable_geometric_two.comp_injective (add_left_injective 1)))
    dsimp [eSeq]
    calc ‖((1 / 2 : ℝ) ^ (n + 1)) • v‖
        ≤ ‖(1 / 2 : ℝ) ^ (n + 1)‖ * ‖v‖ := norm_smul_le _ _
      _ ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 := by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _
  obtain ⟨θ₁, hθ₁⟩ := summable_norm_iff_exists_isH1Error.mp hsum_e
  exact ⟨hα_mem, hlam_pos, isRateOfDivergence_harmonic_pow_four, hα2,
    isRateOfConvergence_inv_succ, hlam2, hlam3, hlam1, hlam1s,
    ⟨θ₁, _, _, hθ₁, hθ₁.isH2Error, hθ₁.isH3Error⟩⟩

end Witnesses

end Papers.arxiv_2402_17947
