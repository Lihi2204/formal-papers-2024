module

/- Source paper attribution (adapted work):
   Adapted from: Marcello Basili and Luca Pratelli, "A new approach for Imprecise
   Probabilities", arXiv:2402.02556 (v1), https://arxiv.org/abs/2402.02556.
   Copyright (c) 2024 Marcello Basili, Luca Pratelli. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied. -/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2402_02556.ZIntervalProbability

/-!
# Interval Distribution Functions, Stochastic Dominance, and Pushforward Laws

This module formalizes Section 6 of Marcello Basili and Luca Pratelli,
*"A new approach for Imprecise Probabilities"* (`arXiv:2402.02556v1`), in Lean with standard
axioms: interval cumulative distribution functions $F_Q$ and $F_{\mathcal{Z}}$, discrete and
continuous block-structured distribution examples, interval stochastic dominance (for real-valued
random variables and random vectors), and the pushforward law $\mu = X(Q)$.

## Main declarations

- **Interval distribution functions**: `intervalCdf`, `zIntervalCdf`, `intervalCdf_fst_mono`,
  `intervalCdf_length_antitone`, `intervalCdf_coe_subset_Icc`.
- **Discrete and continuous block-structured examples**: `measurable_of_eqOn_block`,
  `measureReal_le_of_eqOn_block`, `zIntervalCdf_eq_of_eqOn_block`,
  `zIntervalCdf_snd_of_block_image_Ioc`, `zIntervalCdf_snd_of_mem_Ioc_eq_one_sub`,
  `zIntervalCdf_snd_of_mem_Ioc_eq_one_sub_add`, `unitIocProb`, `unitIocBlock`,
  `unitIocProb_zIntervalCdf_snd_quarter_eq`, `unitIocProb_unshifted_snd_quarter_ne`,
  `unitIocProb_zIntervalCdf_snd_not_monotone`, `unitIocProb_zIntervalCdf_snd_not_antitone`,
  `zIntervalCdf_eq_at_grid_succ_of_block`, `zIntervalCdf_fst_le_and_length_le_of_block`,
  `zIntervalCdf_length_lt_of_mem_Ioo_of_block`.
- **Interval stochastic dominance**: `IntervalStochDominates`, `intervalStochDominates_refl`,
  `intervalStochDominates_trans`, `intervalStochDominates_compl_iff`,
  `intervalStochDominates_zCompl_of_le`,
  `umbrella_classicalStochDominates_not_intervalStochDominates`, `example20_intervalStochDominates`,
  `IntervalVectorStochDominates`, `intervalVectorStochDominates_unit_iff`.
- **Pushforward interval laws**: `mapIntervalProb`, `isIntervalProbMeasure_mapIntervalProb`,
  `leftMeasure_mapIntervalProb`, `intervalCdf_eq_mapIntervalProb`, `mapIntervalProb_zCompl_eq`,
  `mapIntervalProb_zCompl_eq_of_preimage`, `mapIntervalProb_zCompl_eq_intervalProbOfWeakCompl`,
  `umbrella_mapIntervalProb_length_and_literal_sum_eq_zero`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.02556v1`):

- Section 6, Eq. (25) (lines 608–619): `intervalCdf`, `zIntervalCdf`,
  `intervalCdf_fst_mono`, `intervalCdf_length_antitone`, `intervalCdf_coe_subset_Icc`.
- Section 6, Example 20 (lines 620–650): `zIntervalCdf_eq_of_eqOn_block`,
  `measureReal_le_of_eqOn_block`, `zIntervalCdf_snd_of_block_image_Ioc`,
  `zIntervalCdf_snd_of_mem_Ioc_eq_one_sub`, `zIntervalCdf_snd_of_mem_Ioc_eq_one_sub_add`,
  `unitIocProb`, `unitIocProb_zIntervalCdf_snd_not_monotone`,
  `unitIocProb_zIntervalCdf_snd_not_antitone`, `zIntervalCdf_eq_at_grid_succ_of_block`,
  `zIntervalCdf_fst_le_and_length_le_of_block`, `zIntervalCdf_length_lt_of_mem_Ioo_of_block`.
- Section 6, Definition 21 & Eq. (26) (lines 652–663): `IntervalStochDominates`,
  `intervalStochDominates_refl`, `intervalStochDominates_trans`,
  `intervalStochDominates_compl_iff`, `umbrella_classicalStochDominates_not_intervalStochDominates`,
  `example20_intervalStochDominates`, `IntervalVectorStochDominates`,
  `intervalVectorStochDominates_unit_iff`.
- Section 6, pushforward law $\mu = X(Q)$ (lines 665–682): `mapIntervalProb`,
  `isIntervalProbMeasure_mapIntervalProb`, `leftMeasure_mapIntervalProb`,
  `intervalCdf_eq_mapIntervalProb`, `mapIntervalProb_zCompl_eq`,
  `mapIntervalProb_zCompl_eq_of_preimage`, `mapIntervalProb_zCompl_eq_intervalProbOfWeakCompl`,
  `umbrella_mapIntervalProb_length_and_literal_sum_eq_zero`.

## Formalization Notes

Two statement discrepancies in Section 6 of `arXiv:2402.02556v1` are formalized together with
explicit counterexamples and sharp repaired formulas:

1. In Example 20 (`main.tex` line 631), the right endpoint of $G_{\mathcal{Z}}(t)$ for a
   continuous random variable $Y$ with $Y(Z_i) = (t_{i-1}, t_i]$ is written as
   $P(Y \le t) + \sum_{i : t_i > t} P(Z_i)$ instead of
   $P(Y \le t) + \sum_{i : t_{i-1} \ge t} P(Z_i)$ (`zIntervalCdf_snd_of_block_image_Ioc`).
   On `unitIocProb` with 2-block partition at $1 / 2$ and $t = 1 / 4$, the repaired right
   endpoint is $3 / 4$ (`unitIocProb_zIntervalCdf_snd_quarter_eq`), whereas the unshifted filter
   `1 / 4 < t_i` yields $5 / 4$ (`unitIocProb_unshifted_snd_quarter_ne`).
2. In the pushforward formulas (`main.tex` lines 674 and 680), the uncertainty summands are
   written as $P(X^{-1}(H) \cap Z_n)$ over $\{n : X^{-1}(H) \cap Z_n = \emptyset\}$ and
   $\mu(H \cap K_n)$ over $\{n : H \cap K_n = \emptyset\}$, both of which vanish identically,
   instead of $P(Z_n)$ (`mapIntervalProb_zCompl_eq`) and $\mu(K_n)$
   (`mapIntervalProb_zCompl_eq_of_preimage`, under the preimage-disjointness compatibility
   $H \cap K_n = \emptyset \iff X^{-1}(H) \cap Z_n = \emptyset$ which holds automatically when
   $X$ is surjective). On `UmbrellaSpace`, `umbrella_mapIntervalProb_length_and_literal_sum_eq_zero`
   exhibits width $1 / 2$ alongside vanishing literal sums.
-/

public section

namespace Papers.arxiv_2402_02556

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Interval distribution functions -/

section IntervalCdf

variable {Ω : Type*}

/-- The interval distribution function $F_Q(t) = Q(\{ \omega \mid X(\omega) \le t \})$ of a
real-valued function $X$ with respect to an interval set function $Q$. -/
def intervalCdf (Q : Set Ω → NonemptyInterval ℝ) (X : Ω → ℝ) (t : ℝ) : NonemptyInterval ℝ :=
  Q {ω | X ω ≤ t}

theorem intervalCdf_def (Q : Set Ω → NonemptyInterval ℝ) (X : Ω → ℝ) (t : ℝ) :
    intervalCdf Q X t = Q {ω | X ω ≤ t} := by rfl

@[simp]
theorem intervalCdf_apply (Q : Set Ω → NonemptyInterval ℝ) (X : Ω → ℝ) (t : ℝ) :
    intervalCdf Q X t = Q {ω | X ω ≤ t} := by rfl

section MeasurableCdf

variable [MeasurableSpace Ω]

/-- The $\mathcal{Z}$-complementation interval distribution function $F_{\mathcal{Z}}(t)$ of
$X$ associated with a measure $P$ and family $\mathcal{Z}$. -/
noncomputable def zIntervalCdf (P : Measure Ω) (mathcalZ : Set (Set Ω)) (X : Ω → ℝ)
    (t : ℝ) : NonemptyInterval ℝ :=
  intervalCdf (intervalProbOfWeakCompl P (zCompl mathcalZ)) X t

theorem zIntervalCdf_def (P : Measure Ω) (mathcalZ : Set (Set Ω)) (X : Ω → ℝ) (t : ℝ) :
    zIntervalCdf P mathcalZ X t =
      intervalCdf (intervalProbOfWeakCompl P (zCompl mathcalZ)) X t := by rfl

@[simp, grind =]
theorem zIntervalCdf_fst (P : Measure Ω) (mathcalZ : Set (Set Ω)) (X : Ω → ℝ) (t : ℝ) :
    (zIntervalCdf P mathcalZ X t).fst = P.real {ω | X ω ≤ t} := by
  rw [zIntervalCdf_def, intervalCdf_apply, intervalProbOfWeakCompl_fst]

@[simp, grind =]
theorem zIntervalCdf_snd (P : Measure Ω) (mathcalZ : Set (Set Ω)) (X : Ω → ℝ) (t : ℝ) :
    (zIntervalCdf P mathcalZ X t).snd =
      P.real {ω | X ω ≤ t} + P.real (uncertainSet (zCompl mathcalZ) {ω | X ω ≤ t}) := by
  rw [zIntervalCdf_def, intervalCdf_apply, intervalProbOfWeakCompl_snd]

@[simp, grind =]
theorem zIntervalCdf_length (P : Measure Ω) (mathcalZ : Set (Set Ω)) (X : Ω → ℝ) (t : ℝ) :
    (zIntervalCdf P mathcalZ X t).length =
      P.real (uncertainSet (zCompl mathcalZ) {ω | X ω ≤ t}) := by
  rw [zIntervalCdf_def, intervalCdf_apply, intervalProbOfWeakCompl_length]

/-- For an interval probability measure $Q$ and measurable $X$, the left endpoint
$t \mapsto (F_Q(t))_l$ is monotone. -/
theorem intervalCdf_fst_mono {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    {X : Ω → ℝ} (hX : Measurable X) :
    Monotone fun t ↦ (intervalCdf Q X t).fst := by
  intro s t hst
  dsimp only
  have hs : MeasurableSet {ω | X ω ≤ s} := hX measurableSet_Iic
  have ht : MeasurableSet {ω | X ω ≤ t} := hX measurableSet_Iic
  rw [intervalCdf_apply, intervalCdf_apply, ← hQ.leftMeasure_real hs, ← hQ.leftMeasure_real ht]
  exact measureReal_mono fun ω (hω : X ω ≤ s) ↦ hω.trans hst

/-- For an interval probability measure $Q$ and measurable $X$, the interval width
$t \mapsto |F_Q(t)|$ is antitone. -/
theorem intervalCdf_length_antitone {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    {X : Ω → ℝ} (hX : Measurable X) :
    Antitone fun t ↦ (intervalCdf Q X t).length := by
  intro s t hst
  dsimp only
  rw [intervalCdf_apply, intervalCdf_apply]
  exact hQ.length_antitone (hX measurableSet_Iic) (hX measurableSet_Iic)
    fun ω (hω : X ω ≤ s) ↦ hω.trans hst

/-- For an interval probability measure $Q$ and measurable $X$, every value $F_Q(t)$ is a
subinterval of $[0, 1]$. -/
theorem intervalCdf_coe_subset_Icc {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    (intervalCdf Q X t : Set ℝ) ⊆ Set.Icc 0 1 := by
  rw [intervalCdf_apply]
  exact hQ.coe_subset_Icc (hX measurableSet_Iic)

/-- For any finite measure $P$ and family $\mathcal{Z}$, the left endpoint of
`zIntervalCdf P mathcalZ X` is monotone. -/
theorem zIntervalCdf_fst_mono (P : Measure Ω) [IsFiniteMeasure P] (mathcalZ : Set (Set Ω))
    (X : Ω → ℝ) : Monotone fun t ↦ (zIntervalCdf P mathcalZ X t).fst := by
  intro s t hst
  dsimp only
  rw [zIntervalCdf_fst, zIntervalCdf_fst]
  exact measureReal_mono fun ω (hω : X ω ≤ s) ↦ hω.trans hst

/-- For any finite measure $P$ and family $\mathcal{Z}$, the width of `zIntervalCdf P mathcalZ X`
is antitone. -/
theorem zIntervalCdf_length_antitone (P : Measure Ω) [IsFiniteMeasure P] (mathcalZ : Set (Set Ω))
    (X : Ω → ℝ) : Antitone fun t ↦ (zIntervalCdf P mathcalZ X t).length := by
  intro s t hst
  dsimp only
  rw [zIntervalCdf_length, zIntervalCdf_length]
  exact measureReal_mono
    ((isWeakComplementation_zCompl_top mathcalZ).uncertainSet_antitone
      BooleanSubalgebra.mem_top BooleanSubalgebra.mem_top
      fun ω (hω : X ω ≤ s) ↦ hω.trans hst)

/-- For a probability measure $P$, arbitrary family $\mathcal{Z}$, and measurable $X$,
`zIntervalCdf P mathcalZ X t` is contained in $[0, 1]$. -/
theorem zIntervalCdf_coe_subset_Icc (P : Measure Ω) [IsProbabilityMeasure P]
    (mathcalZ : Set (Set Ω)) {X : Ω → ℝ} (hX : Measurable X) (t : ℝ) :
    (zIntervalCdf P mathcalZ X t : Set ℝ) ⊆ Set.Icc 0 1 := by
  refine Set.Icc_subset_Icc ?_ ?_
  · rw [zIntervalCdf_fst]; exact measureReal_nonneg
  · rw [zIntervalCdf_snd]
    have hU : P.real (uncertainSet (zCompl mathcalZ) {ω | X ω ≤ t}) ≤
        P.real {ω | X ω ≤ t}ᶜ :=
      measureReal_mono (uncertainSet_subset_compl _ _)
    have hm : MeasurableSet {ω | X ω ≤ t} := hX measurableSet_Iic
    linarith [measureReal_add_measureReal_compl (μ := P) hm, probReal_univ (μ := P)]

end MeasurableCdf

end IntervalCdf

/-! ### 2. Discrete and continuous block-structured distribution functions -/

section Example20Discrete

private lemma pairwiseDisjoint_range_of_indexedPartition {Ω ι : Type*} {Z : ι → Set Ω}
    (hZ : IndexedPartition Z) : (Set.range Z).PairwiseDisjoint id := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact hZ.disjoint fun h ↦ hij (congrArg Z h)

/-- For a function $X$ taking constant value $v_i$ on each block $Z_i$ of an indexed partition
$Z$, the sublevel set $\{ \omega \mid X(\omega) \le t \}$ is the union of blocks with $v_i \le t$.
-/
theorem preimage_Iic_eq_biUnion_of_eqOn_block {Ω : Type*} {M : ℕ} {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) {v : Fin (M + 1) → ℝ} {X : Ω → ℝ}
    (hXv : ∀ i, ∀ ω ∈ Z i, X ω = v i) (t : ℝ) :
    {ω | X ω ≤ t} = ⋃ i ∈ Finset.univ.filter (fun i ↦ v i ≤ t), Z i := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun hω ↦ ⟨hZ.index ω, hXv _ _ (hZ.mem_index ω) ▸ hω, hZ.mem_index ω⟩,
    fun ⟨i, hvi, hωi⟩ ↦ (hXv i ω hωi).symm ▸ hvi⟩

/-- A function $X$ that is constant on every block of a finite measurable partition $Z$ is
automatically measurable. -/
theorem measurable_of_eqOn_block {Ω : Type*} [MeasurableSpace Ω] {M : ℕ}
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ i, MeasurableSet (Z i))
    {v : Fin (M + 1) → ℝ} {X : Ω → ℝ} (hXv : ∀ i, ∀ ω ∈ Z i, X ω = v i) :
    Measurable X := by
  classical
  intro s _
  have heq : X ⁻¹' s = ⋃ i ∈ Finset.univ.filter (fun i ↦ v i ∈ s), Z i := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hω ↦ ⟨hZ.index ω, hXv _ _ (hZ.mem_index ω) ▸ hω, hZ.mem_index ω⟩,
      fun ⟨i, hvi, hωi⟩ ↦ (hXv i ω hωi).symm ▸ hvi⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ hmZ i

/-- Sum formula $P(X \le t) = \sum_{i : v_i \le t} P(Z_i)$ for a block-constant random variable. -/
theorem measureReal_le_of_eqOn_block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {M : ℕ} {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    (hmZ : ∀ i, MeasurableSet (Z i)) {v : Fin (M + 1) → ℝ} {X : Ω → ℝ}
    (hXv : ∀ i, ∀ ω ∈ Z i, X ω = v i) (t : ℝ) :
    P.real {ω | X ω ≤ t} = ∑ i ∈ Finset.univ.filter (fun i ↦ v i ≤ t), P.real (Z i) := by
  classical
  rw [preimage_Iic_eq_biUnion_of_eqOn_block hZ hXv t]
  exact measureReal_biUnion_finset (fun i _ j _ hij ↦ hZ.disjoint hij) fun i _ ↦ hmZ i

/-- For a block-constant random variable $X$ on a finite measurable partition $Z$, the
$\mathcal{Z}$-interval distribution function is $[P(X \le t), 1]$. -/
theorem zIntervalCdf_eq_of_eqOn_block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : ℕ} {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    (hmZ : ∀ i, MeasurableSet (Z i)) {v : Fin (M + 1) → ℝ} {X : Ω → ℝ}
    (hXv : ∀ i, ∀ ω ∈ Z i, X ω = v i) (t : ℝ) :
    zIntervalCdf P (Set.range Z) X t =
      ⟨(P.real {ω | X ω ≤ t}, 1),
        (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le⟩ := by
  classical
  let S : Set (Set Ω) := Z '' {i : Fin (M + 1) | v i ≤ t}
  have hS_sub : S ⊆ Set.range Z := Set.image_subset_range _ _
  have hEq : {ω | X ω ≤ t} = ⋃₀ S := by
    rw [preimage_Iic_eq_biUnion_of_eqOn_block hZ hXv t]
    ext ω
    simp [S]
  have hmeas : MeasurableSet (⋃₀ S) :=
    hEq ▸ (measurable_of_eqOn_block hZ hmZ hXv) measurableSet_Iic
  rw [zIntervalCdf_def, intervalCdf_apply, hEq]
  exact intervalProbOfWeakCompl_zCompl_sUnion P (pairwiseDisjoint_range_of_indexedPartition hZ)
    hS_sub hmeas

end Example20Discrete

section Example20Continuous

/-- Exact characterization of when a sublevel set $\{ \omega \mid Y(\omega) \le t \}$ misses
block $Z_i$ under the image assumption $Y(Z_i) = (b_i, b_{i+1}]$. -/
theorem preimage_Iic_inter_block_eq_empty_iff {Ω : Type*} {M : ℕ} {b : Fin (M + 2) → ℝ}
    (hb : StrictMono b) {Z : Fin (M + 1) → Set Ω} {Y : Ω → ℝ}
    (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (t : ℝ) (i : Fin (M + 1)) :
    {ω | Y ω ≤ t} ∩ Z i = ∅ ↔ t ≤ b i.castSucc := by
  constructor
  · intro hdisj
    by_contra hlt
    push Not at hlt
    let y : ℝ := min t (b i.succ)
    have hy_mem : y ∈ Set.Ioc (b i.castSucc) (b i.succ) :=
      ⟨lt_min hlt (hb (Fin.castSucc_lt_succ (i := i))), min_le_right _ _⟩
    rw [← hY_img i] at hy_mem
    rcases hy_mem with ⟨ω, hωZ, hYω⟩
    have hle : Y ω ≤ t := hYω ▸ min_le_left t (b i.succ)
    exact Set.notMem_empty ω (hdisj ▸ ⟨hle, hωZ⟩)
  · intro hle
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hYt hωZ
    have hmem : Y ω ∈ Set.Ioc (b i.castSucc) (b i.succ) := hY_img i ▸ ⟨ω, hωZ, rfl⟩
    exact (hmem.1.trans_le hYt).not_ge hle

/-- Repaired global right-endpoint formula for a continuous block-surjective random variable
$Y$ with $Y(Z_i) = (b_i, b_{i+1}]$: the uncertainty sum runs over $t \le b_i$. -/
theorem zIntervalCdf_snd_of_block_image_Ioc {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ i, MeasurableSet (Z i))
    {Y : Ω → ℝ} (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (t : ℝ) :
    (zIntervalCdf P (Set.range Z) Y t).snd =
      P.real {ω | Y ω ≤ t} +
        ∑ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ t ≤ b i.castSucc), P.real (Z i) := by
  classical
  rw [zIntervalCdf_snd, uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
  have hEq : (⋃ (i : Fin (M + 1)) (_ : {ω | Y ω ≤ t} ∩ Z i = ∅), Z i) =
      ⋃ i ∈ Finset.univ.filter (fun i : Fin (M + 1) ↦ t ≤ b i.castSucc), Z i := by
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and,
      preimage_Iic_inter_block_eq_empty_iff hb hY_img t]
  rw [hEq, measureReal_biUnion_finset (fun i _ j _ hij ↦ hZ.disjoint hij) fun i _ ↦ hmZ i]

/-- Uniqueness of the grid index $i$ with $t \in (b_i, b_{i+1}]$ when $b$ is strictly increasing. -/
theorem eq_of_mem_Ioc_grid {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {i j : Fin (M + 1)} {t : ℝ}
    (hi : t ∈ Set.Ioc (b i.castSucc) (b i.succ))
    (hj : t ∈ Set.Ioc (b j.castSucc) (b j.succ)) : i = j := by
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have hle : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    linarith [hi.2, hj.1, hb.monotone hle]
  · have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hgt
    linarith [hj.2, hi.1, hb.monotone hle]

/-- Existence and uniqueness of the grid index $i$ with $t \in (b_i, b_{i+1}]$ for every
$t \in (b_0, b_{M+1}]$. -/
theorem existsUnique_of_mem_Ioc_grid {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {t : ℝ} (ht : t ∈ Set.Ioc (b 0) (b (Fin.last (M + 1)))) :
    ∃! i : Fin (M + 1), t ∈ Set.Ioc (b i.castSucc) (b i.succ) := by
  classical
  let S : Finset (Fin (M + 1)) := Finset.univ.filter (fun k : Fin (M + 1) ↦ b k.castSucc < t)
  have h0S : (0 : Fin (M + 1)) ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using ht.1⟩
  let i : Fin (M + 1) := S.max' ⟨0, h0S⟩
  have hi_mem : i ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hi_lo : b i.castSucc < t := (Finset.mem_filter.mp hi_mem).2
  have hi_hi : t ≤ b i.succ := by
    by_cases hlast : i.1 = M
    · have hisucc : i.succ = Fin.last (M + 1) := Fin.ext (by simp [hlast])
      exact hisucc ▸ ht.2
    · have hltM : i.1 < M := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) hlast
      let j : Fin (M + 1) := ⟨i.1 + 1, by omega⟩
      have hij : i < j := Fin.lt_def.mpr (by simp [j])
      have hj_not : j ∉ S := fun hjS ↦
        hij.not_ge (Finset.le_max' S j hjS)
      have hj_eq : j.castSucc = i.succ := Fin.ext (by simp [j])
      have hnot_lt : ¬ b j.castSucc < t := by
        intro hlt
        exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      exact hj_eq ▸ le_of_not_gt hnot_lt
  exact ⟨i, ⟨hi_lo, hi_hi⟩, fun j hj ↦ eq_of_mem_Ioc_grid hb hj ⟨hi_lo, hi_hi⟩⟩

private lemma filter_le_castSucc_eq_Ioi {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {i : Fin (M + 1)} {t : ℝ} (ht : t ∈ Set.Ioc (b i.castSucc) (b i.succ)) :
    Finset.univ.filter (fun j : Fin (M + 1) ↦ t ≤ b j.castSucc) =
      Finset.univ.filter (fun j : Fin (M + 1) ↦ i < j) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hle
    by_contra hnot
    push Not at hnot
    have hcast : j.castSucc ≤ i.castSucc := Fin.castSucc_le_castSucc_iff.mpr hnot
    linarith [ht.1, hb.monotone hcast]
  · intro hlt
    have hsc : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
    exact ht.2.trans (hb.monotone hsc)

private lemma preimage_Iic_grid_succ_eq_biUnion {Ω : Type*} {M : ℕ} {b : Fin (M + 2) → ℝ}
    (hb : StrictMono b) {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    {Y : Ω → ℝ} (hY_img : ∀ k : Fin (M + 1), Y '' (Z k) = Set.Ioc (b k.castSucc) (b k.succ))
    (i : Fin (M + 1)) :
    {ω | Y ω ≤ b i.succ} = ⋃ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ i), Z j := by
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hYω
    refine ⟨hZ.index ω, ?_, hZ.mem_index ω⟩
    by_contra hnot
    push Not at hnot
    have hmem : Y ω ∈ Set.Ioc (b (hZ.index ω).castSucc) (b (hZ.index ω).succ) :=
      hY_img _ ▸ ⟨ω, hZ.mem_index ω, rfl⟩
    have hsc : i.succ ≤ (hZ.index ω).castSucc := Fin.succ_le_castSucc_iff.mpr hnot
    linarith [hmem.1, hb.monotone hsc]
  · rintro ⟨j, hji, hωj⟩
    have hmem : Y ω ∈ Set.Ioc (b j.castSucc) (b j.succ) := hY_img j ▸ ⟨ω, hωj, rfl⟩
    exact hmem.2.trans (hb.monotone (Fin.succ_le_succ_iff.mpr hji))

private lemma measureReal_grid_succ_add_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ k, MeasurableSet (Z k))
    {Y : Ω → ℝ} (hY_img : ∀ k : Fin (M + 1), Y '' (Z k) = Set.Ioc (b k.castSucc) (b k.succ))
    (i : Fin (M + 1)) :
    P.real {ω | Y ω ≤ b i.succ} +
        ∑ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ i < j), P.real (Z j) = 1 := by
  rw [preimage_Iic_grid_succ_eq_biUnion hb hZ hY_img i,
    measureReal_biUnion_finset (fun j _ k _ hjk ↦ hZ.disjoint hjk) fun j _ ↦ hmZ j]
  have hpart : Disjoint (Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ i))
      (Finset.univ.filter (fun j : Fin (M + 1) ↦ i < j)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact h1.not_gt h2
  have hunion : Finset.univ.filter (fun j : Fin (M + 1) ↦ j ≤ i) ∪
      Finset.univ.filter (fun j : Fin (M + 1) ↦ i < j) = Finset.univ := by
    ext j
    simp [le_or_gt]
  rw [← Finset.sum_union hpart, hunion,
    ← measureReal_iUnion_fintype hZ.disjoint hmZ, hZ.iUnion, probReal_univ]

/-- Exact interior right-endpoint formula
$G_{\mathcal{Z}}(t)_r = 1 - G(t_*) + G(t)$ when $t \in (b_i, b_{i+1}]$ and $t_* = b_{i+1}$. -/
theorem zIntervalCdf_snd_of_mem_Ioc_eq_one_sub_add {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ k, MeasurableSet (Z k))
    {Y : Ω → ℝ} (hY_img : ∀ k : Fin (M + 1), Y '' (Z k) = Set.Ioc (b k.castSucc) (b k.succ))
    {i : Fin (M + 1)} {t : ℝ} (ht : t ∈ Set.Ioc (b i.castSucc) (b i.succ)) :
    (zIntervalCdf P (Set.range Z) Y t).snd =
      1 - P.real {ω | Y ω ≤ b i.succ} + P.real {ω | Y ω ≤ t} := by
  rw [zIntervalCdf_snd_of_block_image_Ioc P hb hZ hmZ hY_img t,
    filter_le_castSucc_eq_Ioi hb ht]
  linarith [measureReal_grid_succ_add_tail P hb hZ hmZ hY_img i]

/-- Exact interior right-endpoint formula
$G_{\mathcal{Z}}(t)_r = 1 - P(t < Y \le t_*)$ when $t \in (b_i, b_{i+1}]$ and $t_* = b_{i+1}$. -/
theorem zIntervalCdf_snd_of_mem_Ioc_eq_one_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ k, MeasurableSet (Z k))
    {Y : Ω → ℝ} (hY_meas : Measurable Y)
    (hY_img : ∀ k : Fin (M + 1), Y '' (Z k) = Set.Ioc (b k.castSucc) (b k.succ))
    {i : Fin (M + 1)} {t : ℝ} (ht : t ∈ Set.Ioc (b i.castSucc) (b i.succ)) :
    (zIntervalCdf P (Set.range Z) Y t).snd = 1 - P.real {ω | t < Y ω ∧ Y ω ≤ b i.succ} := by
  have hsplit : {ω | Y ω ≤ b i.succ} =
      {ω | Y ω ≤ t} ∪ {ω | t < Y ω ∧ Y ω ≤ b i.succ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union]
    constructor
    · intro hle
      rcases le_or_gt (Y ω) t with htω | htω
      · exact Or.inl htω
      · exact Or.inr ⟨htω, hle⟩
    · rintro (hle | ⟨_, hle⟩)
      · exact hle.trans ht.2
      · exact hle
  have hdisj : Disjoint {ω | Y ω ≤ t} {ω | t < Y ω ∧ Y ω ≤ b i.succ} :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.1.not_ge h1
  have hmeas_Ioc : MeasurableSet {ω | t < Y ω ∧ Y ω ≤ b i.succ} :=
    (hY_meas measurableSet_Ioc : MeasurableSet (Y ⁻¹' Set.Ioc t (b i.succ)))
  have hP_eq : P.real {ω | Y ω ≤ b i.succ} =
      P.real {ω | Y ω ≤ t} + P.real {ω | t < Y ω ∧ Y ω ≤ b i.succ} := by
    rw [hsplit, measureReal_union hdisj hmeas_Ioc]
  rw [zIntervalCdf_snd_of_mem_Ioc_eq_one_sub_add P hb hZ hmZ hY_img ht, hP_eq]
  ring

end Example20Continuous

section Example20Lebesgue

/-- The Lebesgue probability measure on `Set.Ioc (0 : ℝ) 1`, defined as the comap along
`Subtype.val` of `Measure.restrict volume (Set.Ioc (0 : ℝ) 1)`. -/
noncomputable def unitIocProb : Measure (Set.Ioc (0 : ℝ) 1) :=
  Measure.comap Subtype.val (Measure.restrict volume (Set.Ioc (0 : ℝ) 1))

theorem unitIocProb_def :
    unitIocProb = Measure.comap Subtype.val (Measure.restrict volume (Set.Ioc (0 : ℝ) 1)) := by
  rfl

/-- Evaluation of `unitIocProb` on any subset `S` via the Lebesgue measure of `Subtype.val '' S`.
-/
theorem unitIocProb_apply (S : Set (Set.Ioc (0 : ℝ) 1)) :
    unitIocProb S = volume (Subtype.val '' S) := by
  rw [unitIocProb_def, comap_subtype_coe_apply measurableSet_Ioc,
    Measure.restrict_apply' measurableSet_Ioc, Set.inter_eq_left.mpr (Subtype.coe_image_subset _ _)]

/-- Real-valued measure of any subset `S` under `unitIocProb`. -/
theorem unitIocProb_real (S : Set (Set.Ioc (0 : ℝ) 1)) :
    unitIocProb.real S = volume.real (Subtype.val '' S) := by
  rw [measureReal_def, unitIocProb_apply, measureReal_def]

instance instIsProbabilityMeasureUnitIocProb : IsProbabilityMeasure unitIocProb := by
  refine ⟨?_⟩
  rw [unitIocProb_apply, Set.image_univ, Subtype.range_coe_subtype]
  change volume (Set.Ioc (0 : ℝ) 1) = 1
  simp [Real.volume_Ioc]

/-- Pushing `unitIocProb` forward along `Subtype.val` recovers
`Measure.restrict volume (Set.Ioc (0 : ℝ) 1)`. -/
theorem map_subtypeVal_unitIocProb :
    Measure.map Subtype.val unitIocProb = Measure.restrict volume (Set.Ioc (0 : ℝ) 1) := by
  rw [unitIocProb_def, map_comap_subtype_coe measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.inter_self]

/-- Two-block partition of `Set.Ioc (0 : ℝ) 1` split at `1 / 2`. -/
def unitIocBlock : Fin 2 → Set (Set.Ioc (0 : ℝ) 1) :=
  ![{x | x.1 ≤ 1 / 2}, {x | 1 / 2 < x.1}]

theorem unitIocBlock_def :
    unitIocBlock = ![{x : Set.Ioc (0 : ℝ) 1 | x.1 ≤ 1 / 2}, {x | 1 / 2 < x.1}] := by rfl

@[simp]
theorem unitIocBlock_zero : unitIocBlock 0 = {x : Set.Ioc (0 : ℝ) 1 | x.1 ≤ 1 / 2} := by rfl

@[simp]
theorem unitIocBlock_one : unitIocBlock 1 = {x : Set.Ioc (0 : ℝ) 1 | 1 / 2 < x.1} := by rfl

/-- Three-point grid `![0, 1 / 2, 1]` corresponding to `unitIocBlock`. -/
noncomputable def unitIocGrid : Fin 3 → ℝ := ![0, 1 / 2, 1]

theorem unitIocGrid_def : unitIocGrid = ![0, 1 / 2, 1] := by rfl

@[simp] theorem unitIocGrid_zero : unitIocGrid 0 = 0 := by rfl
@[simp] theorem unitIocGrid_one : unitIocGrid 1 = 1 / 2 := by rfl
@[simp] theorem unitIocGrid_two : unitIocGrid 2 = 1 := by rfl

/-- `unitIocBlock` forms an indexed partition of `Set.Ioc (0 : ℝ) 1`. -/
noncomputable def unitIocBlockIndexedPartition : IndexedPartition unitIocBlock where
  eq_of_mem {x i j} hxi hxj := by
    fin_cases i <;> fin_cases j <;> simp [unitIocBlock_def] at hxi hxj ⊢ <;> linarith
  some := ![⟨1 / 2, by norm_num⟩, ⟨1, by norm_num⟩]
  some_mem i := by fin_cases i <;> simp [unitIocBlock_def]; norm_num
  index x := if x.1 ≤ 1 / 2 then 0 else 1
  mem_index x := by
    split_ifs with hx
    · exact hx
    · exact lt_of_not_ge hx

/-- Every block of `unitIocBlock` is measurable in `Set.Ioc (0 : ℝ) 1`. -/
theorem measurableSet_unitIocBlock (i : Fin 2) : MeasurableSet (unitIocBlock i) := by
  fin_cases i
  · exact measurable_subtype_coe measurableSet_Iic
  · exact measurable_subtype_coe measurableSet_Ioi

/-- `unitIocGrid` is strictly increasing. -/
theorem strictMono_unitIocGrid : StrictMono unitIocGrid := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [unitIocGrid_def] at hij ⊢
  norm_num

/-- Each block of `unitIocBlock` maps surjectively via `Subtype.val` onto the corresponding
half-open subinterval `(unitIocGrid i.castSucc, unitIocGrid i.succ]`. -/
theorem image_unitIocBlock_eq_Ioc (i : Fin 2) :
    Subtype.val '' (unitIocBlock i) = Set.Ioc (unitIocGrid i.castSucc) (unitIocGrid i.succ) := by
  fin_cases i
  · change Subtype.val '' unitIocBlock 0 =
      Set.Ioc (unitIocGrid (0 : Fin 2).castSucc) (unitIocGrid (0 : Fin 2).succ)
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one, unitIocGrid_zero, unitIocGrid_one,
      unitIocBlock_zero]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Ioc]
    exact ⟨fun ⟨a, ha, ha_le, hay⟩ ↦ hay ▸ ⟨ha.1, ha_le⟩,
      fun ⟨hy0, hy_half⟩ ↦ ⟨y, ⟨hy0, by linarith⟩, hy_half, rfl⟩⟩
  · change Subtype.val '' unitIocBlock 1 =
      Set.Ioc (unitIocGrid (1 : Fin 2).castSucc) (unitIocGrid (1 : Fin 2).succ)
    have h1s : (1 : Fin 2).succ = 2 := rfl
    rw [Fin.castSucc_one, h1s, unitIocGrid_one, unitIocGrid_two, unitIocBlock_one]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Ioc]
    exact ⟨fun ⟨a, ha, ha_gt, hay⟩ ↦ hay ▸ ⟨ha_gt, ha.2⟩,
      fun ⟨hy_half, hy1⟩ ↦ ⟨y, ⟨by linarith, hy1⟩, hy_half, rfl⟩⟩

private lemma unitIocProb_real_preimage_Iic {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    unitIocProb.real {x : Set.Ioc (0 : ℝ) 1 | x.1 ≤ t} = t := by
  have himg : Subtype.val '' {x : Set.Ioc (0 : ℝ) 1 | x.1 ≤ t} = Set.Ioc 0 t := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, Set.mem_Ioc]
    exact ⟨fun ⟨a, ha, hat, hay⟩ ↦ hay ▸ ⟨ha.1, hat⟩,
      fun ⟨hy0, hyt⟩ ↦ ⟨y, ⟨hy0, hyt.trans ht1⟩, hyt, rfl⟩⟩
  rw [unitIocProb_real, himg, Real.volume_real_Ioc_of_le ht0, sub_zero]

/-- Measure of block `0` of `unitIocBlock` under `unitIocProb`. -/
theorem unitIocProb_real_block_zero : unitIocProb.real (unitIocBlock 0) = 1 / 2 := by
  rw [unitIocProb_real, image_unitIocBlock_eq_Ioc 0, Fin.castSucc_zero, Fin.succ_zero_eq_one,
    unitIocGrid_zero, unitIocGrid_one, Real.volume_real_Ioc_of_le (by norm_num), sub_zero]

/-- Measure of block `1` of `unitIocBlock` under `unitIocProb`. -/
theorem unitIocProb_real_block_one : unitIocProb.real (unitIocBlock 1) = 1 / 2 := by
  have h1s : (1 : Fin 2).succ = 2 := rfl
  rw [unitIocProb_real, image_unitIocBlock_eq_Ioc 1, Fin.castSucc_one, h1s,
    unitIocGrid_one, unitIocGrid_two, Real.volume_real_Ioc_of_le (by norm_num)]
  norm_num

private lemma unitIocProb_zIntervalCdf_snd_eval {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val t).snd =
      t + ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ t ≤ unitIocGrid i.castSucc),
        unitIocProb.real (unitIocBlock i) := by
  rw [zIntervalCdf_snd_of_block_image_Ioc unitIocProb strictMono_unitIocGrid
      unitIocBlockIndexedPartition measurableSet_unitIocBlock image_unitIocBlock_eq_Ioc t,
    unitIocProb_real_preimage_Iic ht0 ht1]

/-- At `t = 1 / 4`, the right endpoint of `zIntervalCdf unitIocProb (Set.range unitIocBlock)
Subtype.val` equals `3 / 4`. -/
theorem unitIocProb_zIntervalCdf_snd_quarter_eq :
    (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val (1 / 4)).snd = 3 / 4 := by
  rw [unitIocProb_zIntervalCdf_snd_eval (by norm_num) (by norm_num), Finset.sum_filter,
    Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, unitIocGrid_zero, unitIocGrid_one,
    unitIocProb_real_block_zero, unitIocProb_real_block_one]
  split_ifs <;> linarith

/-- Counterexample to the unshifted filter `t < unitIocGrid i.succ` at `t = 1 / 4`: the unshifted
formula evaluates to `5 / 4 ≠ 3 / 4`. -/
theorem unitIocProb_unshifted_snd_quarter_ne :
    unitIocProb.real {x : Set.Ioc (0 : ℝ) 1 | Subtype.val x ≤ 1 / 4} +
        ∑ i ∈ Finset.univ.filter (fun i : Fin 2 ↦ 1 / 4 < unitIocGrid i.succ),
          unitIocProb.real (unitIocBlock i) = 5 / 4 ∧
      (5 / 4 : ℝ) ≠
        (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val (1 / 4)).snd := by
  have h1s : (1 : Fin 2).succ = 2 := rfl
  rw [unitIocProb_real_preimage_Iic (by norm_num) (by norm_num), Finset.sum_filter,
    Fin.sum_univ_two, Fin.succ_zero_eq_one, h1s, unitIocGrid_one, unitIocGrid_two,
    unitIocProb_real_block_zero, unitIocProb_real_block_one,
    unitIocProb_zIntervalCdf_snd_quarter_eq]
  refine ⟨?_, by norm_num⟩
  split_ifs <;> linarith

/-- At `t = 1 / 2`, the right endpoint of `zIntervalCdf unitIocProb (Set.range unitIocBlock)
Subtype.val` equals `1`. -/
theorem unitIocProb_zIntervalCdf_snd_half_eq :
    (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val (1 / 2)).snd = 1 := by
  rw [unitIocProb_zIntervalCdf_snd_eval (by norm_num) (by norm_num), Finset.sum_filter,
    Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, unitIocGrid_zero, unitIocGrid_one,
    unitIocProb_real_block_zero, unitIocProb_real_block_one]
  split_ifs <;> linarith

/-- At `t = 3 / 4`, the right endpoint of `zIntervalCdf unitIocProb (Set.range unitIocBlock)
Subtype.val` equals `3 / 4`. -/
theorem unitIocProb_zIntervalCdf_snd_three_quarters_eq :
    (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val (3 / 4)).snd = 3 / 4 := by
  rw [unitIocProb_zIntervalCdf_snd_eval (by norm_num) (by norm_num), Finset.sum_filter,
    Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one, unitIocGrid_zero, unitIocGrid_one,
    unitIocProb_real_block_zero, unitIocProb_real_block_one]
  split_ifs <;> linarith

/-- The right endpoint `t ↦ (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val t).snd`
is not monotone. -/
theorem unitIocProb_zIntervalCdf_snd_not_monotone :
    ¬ Monotone (fun t ↦ (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val t).snd) := by
  intro hmono
  have hle := hmono (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4)
  dsimp only at hle
  rw [unitIocProb_zIntervalCdf_snd_half_eq, unitIocProb_zIntervalCdf_snd_three_quarters_eq] at hle
  norm_num at hle

/-- The right endpoint `t ↦ (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val t).snd`
is not antitone. -/
theorem unitIocProb_zIntervalCdf_snd_not_antitone :
    ¬ Antitone (fun t ↦ (zIntervalCdf unitIocProb (Set.range unitIocBlock) Subtype.val t).snd) := by
  intro hanti
  have hle := hanti (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
  dsimp only at hle
  rw [unitIocProb_zIntervalCdf_snd_quarter_eq, unitIocProb_zIntervalCdf_snd_half_eq] at hle
  norm_num at hle

end Example20Lebesgue

section Example20Comparison

/-- When `X` takes value `b i.succ` on `Z i` and `Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ)`,
pointwise inequality `Y ω ≤ X ω` holds everywhere on `Ω`. -/
theorem le_of_eqOn_block_of_block_image_Ioc {Ω : Type*} {M : ℕ} {b : Fin (M + 2) → ℝ}
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) {X Y : Ω → ℝ}
    (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (hXv : ∀ i : Fin (M + 1), ∀ ω ∈ Z i, X ω = b i.succ) (ω : Ω) :
    Y ω ≤ X ω := by
  have hmem : Y ω ∈ Set.Ioc (b (hZ.index ω).castSucc) (b (hZ.index ω).succ) :=
    hY_img _ ▸ ⟨ω, hZ.mem_index ω, rfl⟩
  rw [hXv _ _ (hZ.mem_index ω)]
  exact hmem.2

/-- At every grid threshold `b j`, the discrete block-constant variable `X` and the continuous
block-surjective variable `Y` induce the exact same `zIntervalCdf`. -/
theorem zIntervalCdf_eq_at_grid_of_block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b) {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) {X Y : Ω → ℝ}
    (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (hXv : ∀ i : Fin (M + 1), ∀ ω ∈ Z i, X ω = b i.succ) (j : Fin (M + 2)) :
    zIntervalCdf P (Set.range Z) X (b j) = zIntervalCdf P (Set.range Z) Y (b j) := by
  have hset : {ω | X ω ≤ b j} = {ω | Y ω ≤ b j} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    let k := hZ.index ω
    have hY_mem : Y ω ∈ Set.Ioc (b k.castSucc) (b k.succ) := hY_img k ▸ ⟨ω, hZ.mem_index ω, rfl⟩
    have hX_eq : X ω = b k.succ := hXv k ω (hZ.mem_index ω)
    constructor
    · intro hX
      rw [hX_eq] at hX
      exact hY_mem.2.trans hX
    · intro hY
      rw [hX_eq]
      have hlt : b k.castSucc < b j := hY_mem.1.trans_le hY
      have hkj : k.castSucc < j := hb.lt_iff_lt.mp hlt
      exact hb.monotone (Fin.le_def.mpr (Nat.succ_le_of_lt hkj))
  rw [zIntervalCdf_def, zIntervalCdf_def, intervalCdf_apply, intervalCdf_apply, hset]

/-- At every block upper endpoint `b i.succ`, the discrete block-constant variable `X` and the
continuous block-surjective variable `Y` have identical `zIntervalCdf`. -/
theorem zIntervalCdf_eq_at_grid_succ_of_block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b) {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) {X Y : Ω → ℝ}
    (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (hXv : ∀ i : Fin (M + 1), ∀ ω ∈ Z i, X ω = b i.succ) (i : Fin (M + 1)) :
    zIntervalCdf P (Set.range Z) X (b i.succ) = zIntervalCdf P (Set.range Z) Y (b i.succ) :=
  zIntervalCdf_eq_at_grid_of_block P hb hZ hY_img hXv i.succ

/-- For every `t : ℝ`, `X` has left endpoint at most that of `Y` and width at least that of `Y`.
-/
theorem zIntervalCdf_fst_le_and_length_le_of_block {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} {Z : Fin (M + 1) → Set Ω}
    (hZ : IndexedPartition Z) {X Y : Ω → ℝ}
    (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (hXv : ∀ i : Fin (M + 1), ∀ ω ∈ Z i, X ω = b i.succ) (t : ℝ) :
    (zIntervalCdf P (Set.range Z) X t).fst ≤ (zIntervalCdf P (Set.range Z) Y t).fst ∧
      (zIntervalCdf P (Set.range Z) Y t).length ≤ (zIntervalCdf P (Set.range Z) X t).length := by
  have hsub : {ω | X ω ≤ t} ⊆ {ω | Y ω ≤ t} := fun ω hω ↦
    (le_of_eqOn_block_of_block_image_Ioc hZ hY_img hXv ω).trans hω
  rw [zIntervalCdf_fst, zIntervalCdf_fst, zIntervalCdf_length, zIntervalCdf_length]
  exact ⟨measureReal_mono hsub,
    measureReal_mono ((isWeakComplementation_zCompl_top (Set.range Z)).uncertainSet_antitone
      BooleanSubalgebra.mem_top BooleanSubalgebra.mem_top hsub)⟩

/-- Strict width inequality `(zIntervalCdf P (Set.range Z) Y t).length <
(zIntervalCdf P (Set.range Z) X t).length` whenever `t ∈ (b i.castSucc, b i.succ)` and
`P {ω | t < Y ω ∧ Y ω ≤ b i.succ} ≠ 0`. -/
theorem zIntervalCdf_length_lt_of_mem_Ioo_of_block {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ k, MeasurableSet (Z k))
    {X Y : Ω → ℝ} (hY_img : ∀ k : Fin (M + 1), Y '' (Z k) = Set.Ioc (b k.castSucc) (b k.succ))
    (hXv : ∀ k : Fin (M + 1), ∀ ω ∈ Z k, X ω = b k.succ)
    {i : Fin (M + 1)} {t : ℝ} (ht : t ∈ Set.Ioo (b i.castSucc) (b i.succ))
    (hP_ne : P {ω | t < Y ω ∧ Y ω ≤ b i.succ} ≠ 0) :
    (zIntervalCdf P (Set.range Z) Y t).length < (zIntervalCdf P (Set.range Z) X t).length := by
  classical
  have hsub_Zi : {ω | t < Y ω ∧ Y ω ≤ b i.succ} ⊆ Z i := by
    intro ω ⟨htY, hYi⟩
    rcases lt_trichotomy (hZ.index ω) i with hlt | heq | hgt
    · have hmem : Y ω ∈ Set.Ioc (b (hZ.index ω).castSucc) (b (hZ.index ω).succ) :=
        hY_img _ ▸ ⟨ω, hZ.mem_index ω, rfl⟩
      have hle : (hZ.index ω).succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      exfalso
      linarith [hmem.2, ht.1, htY, hb.monotone hle]
    · exact heq ▸ hZ.mem_index ω
    · have hmem : Y ω ∈ Set.Ioc (b (hZ.index ω).castSucc) (b (hZ.index ω).succ) :=
        hY_img _ ▸ ⟨ω, hZ.mem_index ω, rfl⟩
      have hle : i.succ ≤ (hZ.index ω).castSucc := Fin.succ_le_castSucc_iff.mpr hgt
      exfalso
      linarith [hmem.1, hYi, hb.monotone hle]
  have hPZi_pos : 0 < P.real (Z i) := by
    have hPZi_ne : P (Z i) ≠ 0 := fun h0 ↦ hP_ne (measure_mono_null hsub_Zi h0)
    exact lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hPZi_ne).symm
  have hUX : uncertainSet (zCompl (Set.range Z)) {ω | X ω ≤ t} =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ i ≤ j), Z j := by
    rw [uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hdisj, hωj⟩
      refine ⟨j, ?_, hωj⟩
      by_contra hlt
      push Not at hlt
      have hle : j.succ ≤ i.castSucc := Fin.succ_le_castSucc_iff.mpr hlt
      have hx_le : X (hZ.some j) ≤ t := by
        rw [hXv j _ (hZ.some_mem j)]
        exact (hb.monotone hle).trans ht.1.le
      exact Set.notMem_empty (hZ.some j) (hdisj ▸ ⟨hx_le, hZ.some_mem j⟩)
    · rintro ⟨j, hij, hωj⟩
      refine ⟨j, ?_, hωj⟩
      ext x
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hxt hxj
      rw [hXv j x hxj] at hxt
      linarith [ht.2, hb.monotone (Fin.succ_le_succ_iff.mpr hij)]
  have hUY : uncertainSet (zCompl (Set.range Z)) {ω | Y ω ≤ t} =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin (M + 1) ↦ i < j), Z j := by
    rw [uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
    have hEq_filter := Finset.ext_iff.mp (filter_le_castSucc_eq_Ioi hb ⟨ht.1, ht.2.le⟩)
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ,
      true_and, preimage_Iic_inter_block_eq_empty_iff hb hY_img t]
    constructor
    · rintro ⟨j, hjt, hωj⟩
      exact ⟨j, by simpa using (hEq_filter j).mp (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt⟩),
        hωj⟩
    · rintro ⟨j, hij, hωj⟩
      exact ⟨j, by simpa using (hEq_filter j).mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩),
        hωj⟩
  have hsplit_filter : Finset.univ.filter (fun j : Fin (M + 1) ↦ i ≤ j) =
      insert i (Finset.univ.filter (fun j : Fin (M + 1) ↦ i < j)) := by
    ext j
    simp [le_iff_eq_or_lt, eq_comm]
  rw [zIntervalCdf_length, zIntervalCdf_length, hUX, hUY,
    measureReal_biUnion_finset (fun j _ k _ hjk ↦ hZ.disjoint hjk) (fun j _ ↦ hmZ j),
    measureReal_biUnion_finset (fun j _ k _ hjk ↦ hZ.disjoint hjk) (fun j _ ↦ hmZ j),
    hsplit_filter, Finset.sum_insert (by simp)]
  linarith

/-- Strict left-endpoint inequality `(zIntervalCdf P (Set.range Z) X t).fst <
(zIntervalCdf P (Set.range Z) Y t).fst` whenever `t ∈ (b i.castSucc, b i.succ)` and
`P {ω | b i.castSucc < Y ω ∧ Y ω ≤ t} ≠ 0`. -/
theorem zIntervalCdf_fst_lt_of_mem_Ioo_of_block {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] {M : ℕ} {b : Fin (M + 2) → ℝ} (hb : StrictMono b)
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ k, MeasurableSet (Z k))
    {X Y : Ω → ℝ}
    (hY_img : ∀ k : Fin (M + 1), Y '' (Z k) = Set.Ioc (b k.castSucc) (b k.succ))
    (hXv : ∀ k : Fin (M + 1), ∀ ω ∈ Z k, X ω = b k.succ)
    {i : Fin (M + 1)} {t : ℝ} (ht : t ∈ Set.Ioo (b i.castSucc) (b i.succ))
    (hP_ne : P {ω | b i.castSucc < Y ω ∧ Y ω ≤ t} ≠ 0) :
    (zIntervalCdf P (Set.range Z) X t).fst < (zIntervalCdf P (Set.range Z) Y t).fst := by
  have hsubX : {ω | X ω ≤ t} ⊆ {ω | Y ω ≤ t} := fun ω hω ↦
    (le_of_eqOn_block_of_block_image_Ioc hZ hY_img hXv ω).trans hω
  have hsub_diff : {ω | b i.castSucc < Y ω ∧ Y ω ≤ t} ⊆ {ω | Y ω ≤ t} \ {ω | X ω ≤ t} := by
    intro ω ⟨hgt, hle⟩
    refine ⟨hle, fun hX ↦ ?_⟩
    rcases lt_or_ge (hZ.index ω) i with hlt | hge
    · have hmem : Y ω ∈ Set.Ioc (b (hZ.index ω).castSucc) (b (hZ.index ω).succ) :=
        hY_img _ ▸ ⟨ω, hZ.mem_index ω, rfl⟩
      linarith [hmem.2, hgt, hb.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
    · change X ω ≤ t at hX
      rw [hXv _ _ (hZ.mem_index ω)] at hX
      linarith [ht.2, hX, hb.monotone (Fin.succ_le_succ_iff.mpr hge)]
  have hX_meas : MeasurableSet {ω | X ω ≤ t} :=
    (measurable_of_eqOn_block hZ hmZ hXv) measurableSet_Iic
  have hdiff_pos : 0 < P.real ({ω | Y ω ≤ t} \ {ω | X ω ≤ t}) := by
    have hne : P ({ω | Y ω ≤ t} \ {ω | X ω ≤ t}) ≠ 0 :=
      fun h0 ↦ hP_ne (measure_mono_null hsub_diff h0)
    exact lt_of_le_of_ne measureReal_nonneg ((measureReal_ne_zero_iff).mpr hne).symm
  rw [zIntervalCdf_fst, zIntervalCdf_fst,
    ← measureReal_inter_add_sdiff hX_meas (s := {ω | Y ω ≤ t}),
    Set.inter_eq_right.mpr hsubX]
  linarith

end Example20Comparison

/-! ### 3. Interval stochastic dominance -/

section IntervalStochasticDominance

variable {Ω : Type*}

/-- Interval stochastic dominance: $X$ stochastically dominates $Y$ with respect to $Q$ when
$Q_l(X \le t) \le Q_l(Y \le t)$ and $|Q(Y \le t)| \le |Q(X \le t)|$ for every $t \in \mathbb{R}$.
-/
def IntervalStochDominates (Q : Set Ω → NonemptyInterval ℝ) (X Y : Ω → ℝ) : Prop :=
  ∀ t : ℝ, (Q {ω | X ω ≤ t}).fst ≤ (Q {ω | Y ω ≤ t}).fst ∧
    (Q {ω | Y ω ≤ t}).length ≤ (Q {ω | X ω ≤ t}).length

theorem intervalStochDominates_def (Q : Set Ω → NonemptyInterval ℝ) (X Y : Ω → ℝ) :
    IntervalStochDominates Q X Y =
      (∀ t : ℝ, (Q {ω | X ω ≤ t}).fst ≤ (Q {ω | Y ω ≤ t}).fst ∧
        (Q {ω | Y ω ≤ t}).length ≤ (Q {ω | X ω ≤ t}).length) := by rfl

@[simp, grind =]
theorem intervalStochDominates_iff {Q : Set Ω → NonemptyInterval ℝ} {X Y : Ω → ℝ} :
    IntervalStochDominates Q X Y ↔
      ∀ t : ℝ, (Q {ω | X ω ≤ t}).fst ≤ (Q {ω | Y ω ≤ t}).fst ∧
        (Q {ω | Y ω ≤ t}).length ≤ (Q {ω | X ω ≤ t}).length := by rfl

/-- Interval stochastic dominance is reflexive. -/
theorem intervalStochDominates_refl (Q : Set Ω → NonemptyInterval ℝ) (X : Ω → ℝ) :
    IntervalStochDominates Q X X :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Interval stochastic dominance is transitive. -/
theorem intervalStochDominates_trans {Q : Set Ω → NonemptyInterval ℝ} {X Y Z : Ω → ℝ}
    (hXY : IntervalStochDominates Q X Y) (hYZ : IntervalStochDominates Q Y Z) :
    IntervalStochDominates Q X Z := fun t ↦
  ⟨(hXY t).1.trans (hYZ t).1, (hYZ t).2.trans (hXY t).2⟩

section DominanceReductions

variable [MeasurableSpace Ω]

/-- Under classical set complementation, interval stochastic dominance reduces to classical
first-order stochastic dominance $P(X \le t) \le P(Y \le t)$ for all $t \in \mathbb{R}$. -/
theorem intervalStochDominates_compl_iff (P : Measure Ω) (X Y : Ω → ℝ) :
    IntervalStochDominates (intervalProbOfWeakCompl P compl) X Y ↔
      ∀ t : ℝ, P.real {ω | X ω ≤ t} ≤ P.real {ω | Y ω ≤ t} := by
  simp [intervalStochDominates_iff]

/-- If $Q$ is an interval probability measure and $X, Y$ are measurable with $Y \le X$ pointwise,
then $X$ interval-stochastically dominates $Y$ with respect to $Q$. -/
theorem intervalStochDominates_of_le_isIntervalProbMeasure
    {Q : Set Ω → NonemptyInterval ℝ} (hQ : IsIntervalProbMeasure Q)
    {X Y : Ω → ℝ} (hX : Measurable X) (hY : Measurable Y) (hYX : ∀ ω, Y ω ≤ X ω) :
    IntervalStochDominates Q X Y := by
  intro t
  have hsub : {ω | X ω ≤ t} ⊆ {ω | Y ω ≤ t} := fun ω hω ↦ (hYX ω).trans hω
  have hXm : MeasurableSet {ω | X ω ≤ t} := hX measurableSet_Iic
  have hYm : MeasurableSet {ω | Y ω ≤ t} := hY measurableSet_Iic
  rw [← hQ.leftMeasure_real hXm, ← hQ.leftMeasure_real hYm]
  exact ⟨measureReal_mono hsub, hQ.length_antitone hXm hYm hsub⟩

/-- For any finite measure $P$ and family $\mathcal{Z}$, pointwise $Y \le X$ implies interval
stochastic dominance with respect to $P_{\psi_{\mathcal{Z}}}$. -/
theorem intervalStochDominates_zCompl_of_le (P : Measure Ω) [IsFiniteMeasure P]
    (mathcalZ : Set (Set Ω)) {X Y : Ω → ℝ} (hYX : ∀ ω, Y ω ≤ X ω) :
    IntervalStochDominates (intervalProbOfWeakCompl P (zCompl mathcalZ)) X Y := by
  intro t
  have hsub : {ω | X ω ≤ t} ⊆ {ω | Y ω ≤ t} := fun ω hω ↦ (hYX ω).trans hω
  rw [intervalProbOfWeakCompl_fst, intervalProbOfWeakCompl_fst,
    intervalProbOfWeakCompl_length, intervalProbOfWeakCompl_length]
  exact ⟨measureReal_mono hsub,
    measureReal_mono ((isWeakComplementation_zCompl_top mathcalZ).uncertainSet_antitone
      BooleanSubalgebra.mem_top BooleanSubalgebra.mem_top hsub)⟩

/-- Pointwise $Y \le X$ implies classical stochastic dominance with respect to `P` and `compl`.
-/
theorem intervalStochDominates_compl_of_le (P : Measure Ω) [IsFiniteMeasure P]
    {X Y : Ω → ℝ} (hYX : ∀ ω, Y ω ≤ X ω) :
    IntervalStochDominates (intervalProbOfWeakCompl P compl) X Y := by
  rw [intervalStochDominates_compl_iff]
  exact fun t ↦ measureReal_mono fun ω hω ↦ (hYX ω).trans hω

/-- In the block-structured setting of Example 20, the discrete upper envelope $X$
interval-stochastically dominates the continuous random variable $Y$ with respect to
$P_{\psi_{\mathcal{Z}}}$. -/
theorem example20_intervalStochDominates (P : Measure Ω) [IsFiniteMeasure P] {M : ℕ}
    {b : Fin (M + 2) → ℝ} {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z)
    {X Y : Ω → ℝ} (hY_img : ∀ i : Fin (M + 1), Y '' (Z i) = Set.Ioc (b i.castSucc) (b i.succ))
    (hXv : ∀ i : Fin (M + 1), ∀ ω ∈ Z i, X ω = b i.succ) :
    IntervalStochDominates (intervalProbOfWeakCompl P (zCompl (Set.range Z))) X Y :=
  intervalStochDominates_zCompl_of_le P (Set.range Z)
    (le_of_eqOn_block_of_block_image_Ioc hZ hY_img hXv)

end DominanceReductions

section UmbrellaDominanceSeparation

/-- On `UmbrellaSpace`, pointwise `Y ≤ X` never fails `IntervalStochDominates` under
`zCompl umbrellaPartition`, because interval widths are always antitone under set inclusion. -/
theorem not_exists_le_not_intervalStochDominates_umbrella :
    ¬ ∃ X Y : UmbrellaSpace → ℝ, (∀ ω, Y ω ≤ X ω) ∧
      ¬ IntervalStochDominates
          (intervalProbOfWeakCompl umbrellaUniformProb (zCompl umbrellaPartition)) X Y := by
  rintro ⟨X, Y, hYX, hnot⟩
  exact hnot (intervalStochDominates_zCompl_of_le umbrellaUniformProb umbrellaPartition hYX)

/-- Classical stochastic dominance on `UmbrellaSpace` does not imply interval stochastic dominance
with respect to `zCompl umbrellaPartition`: there exist `X Y : UmbrellaSpace → ℝ` such that `X`
strictly classically dominates `Y` (`IntervalStochDominates (P_compl) X Y` with strict inequality
at `t = 1`), yet `¬ IntervalStochDominates (P_{zCompl}) X Y` because `{Y ≤ 0} = umbrellaZ0` has
width `1 / 2` while `{X ≤ 0}` meets both blocks and has width `0`. -/
theorem umbrella_classicalStochDominates_not_intervalStochDominates :
    let X : UmbrellaSpace → ℝ := fun ω ↦
      @ite ℝ (ω = (false, true) ∨ ω = (true, true)) (Classical.propDecidable _) 0 2
    let Y : UmbrellaSpace → ℝ := fun ω ↦
      @ite ℝ (ω ∈ umbrellaZ0) (Classical.propDecidable _) 0 1
    IntervalStochDominates (intervalProbOfWeakCompl umbrellaUniformProb compl) X Y ∧
      (umbrellaUniformProb.real {ω | X ω ≤ 1} < umbrellaUniformProb.real {ω | Y ω ≤ 1}) ∧
      ¬ IntervalStochDominates
          (intervalProbOfWeakCompl umbrellaUniformProb (zCompl umbrellaPartition)) X Y := by
  intro X Y
  have hX_zero : {ω | X ω ≤ 0} = ({(false, true), (true, true)} : Set UmbrellaSpace) := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X]
  have hX_one : {ω | X ω ≤ 1} = ({(false, true), (true, true)} : Set UmbrellaSpace) := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X]
  have hY_zero : {ω | Y ω ≤ 0} = umbrellaZ0 := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [Y, umbrellaZ0_def]
  have hY_one : {ω | Y ω ≤ 1} = Set.univ := by
    ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [Y, umbrellaZ0_def]
  have hPX_pair :
      umbrellaUniformProb.real ({(false, true), (true, true)} : Set UmbrellaSpace) = 1 / 2 := by
    have hdisj : Disjoint ({(false, true)} : Set UmbrellaSpace) {(true, true)} := by simp
    have hpair : ({(false, true), (true, true)} : Set UmbrellaSpace) =
        {(false, true)} ∪ {(true, true)} := by ext x; simp [or_comm]
    rw [hpair, measureReal_union hdisj .of_discrete, umbrellaUniformProb_real_singleton,
      umbrellaUniformProb_real_singleton]
    norm_num
  have hclass : ∀ t : ℝ,
      umbrellaUniformProb.real {ω | X ω ≤ t} ≤ umbrellaUniformProb.real {ω | Y ω ≤ t} := by
    intro t
    rcases lt_or_ge t 0 with ht0 | ht0
    · have hXe : {ω | X ω ≤ t} = ∅ := by
        ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X] <;> linarith
      rw [hXe, measureReal_empty]
      exact measureReal_nonneg
    · rcases lt_or_ge t 1 with ht1 | ht1
      · have hXt : {ω | X ω ≤ t} = ({(false, true), (true, true)} : Set UmbrellaSpace) := by
          ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [X] <;> linarith
        have hYt : {ω | Y ω ≤ t} = umbrellaZ0 := by
          ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [Y, umbrellaZ0_def] <;> linarith
        rw [hXt, hYt, hPX_pair, umbrellaUniformProb_real_umbrellaZ0]
      · have hYt : {ω | Y ω ≤ t} = Set.univ := by
          ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [Y, umbrellaZ0_def] <;> linarith
        rw [hYt, probReal_univ]
        exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  refine ⟨(intervalStochDominates_compl_iff umbrellaUniformProb X Y).mpr hclass, ?_, fun hdom ↦ ?_⟩
  · rw [hX_one, hY_one, hPX_pair, probReal_univ]
    norm_num
  · have hlen := (hdom 0).2
    rw [intervalProbOfWeakCompl_length, intervalProbOfWeakCompl_length, hX_zero, hY_zero,
      uncertainSet_umbrella_pair_tt, measureReal_empty] at hlen
    have hUY : uncertainSet (zCompl umbrellaPartition) umbrellaZ0 = umbrellaZ1 := by
      rw [uncertainSet_def, umbrellaPartition_def, ← umbrellaBlock_zero,
        zCompl_range_apply umbrellaBlockIndexedPartition 0, Set.sdiff_empty]
      ext ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [umbrellaZ0_def, umbrellaZ1_def]
    rw [hUY, umbrellaUniformProb_real_umbrellaZ1] at hlen
    norm_num at hlen

end UmbrellaDominanceSeparation

section VectorStochasticDominance

/-- Interval stochastic dominance for random vectors $X, Y : \Omega \to (\iota \to \mathbb{R})$
with componentwise ordering $X(\omega) \le t$. -/
def IntervalVectorStochDominates {ι : Type*} (Q : Set Ω → NonemptyInterval ℝ)
    (X Y : Ω → ι → ℝ) : Prop :=
  ∀ t : ι → ℝ, (Q {ω | X ω ≤ t}).fst ≤ (Q {ω | Y ω ≤ t}).fst ∧
    (Q {ω | Y ω ≤ t}).length ≤ (Q {ω | X ω ≤ t}).length

theorem intervalVectorStochDominates_def {ι : Type*} (Q : Set Ω → NonemptyInterval ℝ)
    (X Y : Ω → ι → ℝ) :
    IntervalVectorStochDominates Q X Y =
      (∀ t : ι → ℝ, (Q {ω | X ω ≤ t}).fst ≤ (Q {ω | Y ω ≤ t}).fst ∧
        (Q {ω | Y ω ≤ t}).length ≤ (Q {ω | X ω ≤ t}).length) := by rfl

@[simp, grind =]
theorem intervalVectorStochDominates_iff {ι : Type*} {Q : Set Ω → NonemptyInterval ℝ}
    {X Y : Ω → ι → ℝ} :
    IntervalVectorStochDominates Q X Y ↔
      ∀ t : ι → ℝ, (Q {ω | X ω ≤ t}).fst ≤ (Q {ω | Y ω ≤ t}).fst ∧
        (Q {ω | Y ω ≤ t}).length ≤ (Q {ω | X ω ≤ t}).length := by rfl

/-- Vector interval stochastic dominance is reflexive. -/
theorem intervalVectorStochDominates_refl {ι : Type*} (Q : Set Ω → NonemptyInterval ℝ)
    (X : Ω → ι → ℝ) : IntervalVectorStochDominates Q X X :=
  fun _ ↦ ⟨le_rfl, le_rfl⟩

/-- Vector interval stochastic dominance is transitive. -/
theorem intervalVectorStochDominates_trans {ι : Type*} {Q : Set Ω → NonemptyInterval ℝ}
    {X Y Z : Ω → ι → ℝ} (hXY : IntervalVectorStochDominates Q X Y)
    (hYZ : IntervalVectorStochDominates Q Y Z) : IntervalVectorStochDominates Q X Z :=
  fun t ↦ ⟨(hXY t).1.trans (hYZ t).1, (hYZ t).2.trans (hXY t).2⟩

/-- Over `ι = Unit`, vector interval stochastic dominance is equivalent to scalar interval
stochastic dominance. -/
theorem intervalVectorStochDominates_unit_iff (Q : Set Ω → NonemptyInterval ℝ)
    (X Y : Ω → Unit → ℝ) :
    IntervalVectorStochDominates Q X Y ↔
      IntervalStochDominates Q (fun ω ↦ X ω ()) (fun ω ↦ Y ω ()) := by
  constructor
  · intro h t
    have hsetX : {ω | X ω ≤ fun _ ↦ t} = {ω | X ω () ≤ t} := by
      ext ω; exact ⟨fun hω ↦ hω (), fun hω _ ↦ hω⟩
    have hsetY : {ω | Y ω ≤ fun _ ↦ t} = {ω | Y ω () ≤ t} := by
      ext ω; exact ⟨fun hω ↦ hω (), fun hω _ ↦ hω⟩
    simpa only [hsetX, hsetY] using h (fun _ ↦ t)
  · intro h t
    have hsetX : {ω | X ω ≤ t} = {ω | X ω () ≤ t ()} := by
      ext ω; exact ⟨fun hω ↦ hω (), fun hω _ ↦ hω⟩
    have hsetY : {ω | Y ω ≤ t} = {ω | Y ω () ≤ t ()} := by
      ext ω; exact ⟨fun hω ↦ hω (), fun hω _ ↦ hω⟩
    simpa only [hsetX, hsetY] using h (t ())

/-- Scalar functions embedded into `Unit → ℝ` satisfy `IntervalVectorStochDominates` iff they
satisfy `IntervalStochDominates`. -/
theorem intervalVectorStochDominates_const_unit_iff (Q : Set Ω → NonemptyInterval ℝ)
    (X Y : Ω → ℝ) :
    IntervalVectorStochDominates (ι := Unit) Q (fun ω _ ↦ X ω) (fun ω _ ↦ Y ω) ↔
      IntervalStochDominates Q X Y :=
  intervalVectorStochDominates_unit_iff Q (fun ω _ ↦ X ω) (fun ω _ ↦ Y ω)

end VectorStochasticDominance

end IntervalStochasticDominance

/-! ### 4. Pushforward interval law of a random variable -/

section PushforwardIntervalProb

variable {Ω : Type*}

/-- The pushforward interval law $\mu = X(Q)$ defined on subsets $H \subseteq E$ by
$(X(Q))(H) = Q(X^{-1}(H))$. -/
def mapIntervalProb {E : Type*} (X : Ω → E) (Q : Set Ω → NonemptyInterval ℝ)
    (H : Set E) : NonemptyInterval ℝ :=
  Q (X ⁻¹' H)

theorem mapIntervalProb_def {E : Type*} (X : Ω → E) (Q : Set Ω → NonemptyInterval ℝ)
    (H : Set E) : mapIntervalProb X Q H = Q (X ⁻¹' H) := by rfl

@[simp]
theorem mapIntervalProb_apply {E : Type*} (X : Ω → E) (Q : Set Ω → NonemptyInterval ℝ)
    (H : Set E) : mapIntervalProb X Q H = Q (X ⁻¹' H) := by rfl

/-- Pushing forward along the identity map leaves an interval set function unchanged. -/
theorem mapIntervalProb_id (Q : Set Ω → NonemptyInterval ℝ) :
    mapIntervalProb id Q = Q := by
  ext1 H; simp

/-- Functoriality of `mapIntervalProb` under composition. -/
theorem mapIntervalProb_comp {E F : Type*} (g : E → F) (f : Ω → E)
    (Q : Set Ω → NonemptyInterval ℝ) :
    mapIntervalProb (g ∘ f) Q = mapIntervalProb g (mapIntervalProb f Q) := by
  ext1 H; simp [Set.preimage_comp]

/-- The interval distribution function `intervalCdf Q X t` equals the pushforward law
`mapIntervalProb X Q (Set.Iic t)`. -/
theorem intervalCdf_eq_mapIntervalProb (Q : Set Ω → NonemptyInterval ℝ) (X : Ω → ℝ) (t : ℝ) :
    intervalCdf Q X t = mapIntervalProb X Q (Set.Iic t) := by
  rw [intervalCdf_apply, mapIntervalProb_apply]; rfl

/-- When `X : Ω → E` is surjective and `Z_n = X ⁻¹' K_n`, disjointness `H ∩ K_n = ∅` is
equivalent to `X ⁻¹' H ∩ Z_n = ∅`. -/
theorem preimage_inter_eq_empty_iff_of_surjective {E : Type*} {X : Ω → E}
    (hX_surj : Function.Surjective X) (H K : Set E) {Z : Set Ω} (hZK : Z = X ⁻¹' K) :
    H ∩ K = ∅ ↔ X ⁻¹' H ∩ Z = ∅ := by
  subst hZK
  rw [← Set.preimage_inter]
  constructor
  · intro h
    rw [h, Set.preimage_empty]
  · intro h
    ext y
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hy
    obtain ⟨ω, rfl⟩ := hX_surj y
    exact Set.notMem_empty ω (h ▸ hy)

section MeasurablePushforward

variable [MeasurableSpace Ω]

/-- If $Q$ is an interval probability measure on $\Omega$ and $X : \Omega \to E$ is measurable,
then the pushforward $X(Q)$ is an interval probability measure on $E$. -/
theorem isIntervalProbMeasure_mapIntervalProb {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) :
    IsIntervalProbMeasure (mapIntervalProb X Q) := by
  refine isIntervalProbMeasure_iff.mpr ⟨fun H hH ↦ hQ.1 (hX hH), ?_, fun H K hH hK hHK ↦ ?_⟩
  · refine ⟨Measure.map X hQ.leftMeasure, inferInstance, fun H hH ↦ ?_⟩
    rw [mapIntervalProb_apply, map_measureReal_apply hX hH, hQ.leftMeasure_real (hX hH)]
  · rw [mapIntervalProb_apply, mapIntervalProb_apply]
    exact hQ.length_antitone (hX hH) (hX hK) (Set.preimage_mono hHK)

/-- The canonical left-endpoint probability measure of `mapIntervalProb X Q` equals the
pushforward measure `Measure.map X hQ.leftMeasure`. -/
theorem leftMeasure_mapIntervalProb {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {Q : Set Ω → NonemptyInterval ℝ}
    (hQ : IsIntervalProbMeasure Q) :
    (isIntervalProbMeasure_mapIntervalProb hX hQ).leftMeasure = Measure.map X hQ.leftMeasure := by
  refine IsIntervalProbMeasure.leftMeasure_eq_of_real _ fun H hH ↦ ?_
  rw [mapIntervalProb_apply, map_measureReal_apply hX hH, hQ.leftMeasure_real (hX hH)]

/-- Repaired pushforward formula under $\mathcal{Z}$-complementation:
$(X(P_{\psi_{\mathcal{Z}}}))(H) = \big[\mu(H), \mu(H) + \sum_{n : X^{-1}(H) \cap Z_n = \emptyset}
P(Z_n)\big]$, where $\mu = \mathrm{map}\,X\,P$. -/
theorem mapIntervalProb_zCompl_eq (P : Measure Ω) [IsFiniteMeasure P] {M : ℕ}
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) (hmZ : ∀ n, MeasurableSet (Z n))
    {E : Type*} [MeasurableSpace E] {X : Ω → E} (hX : Measurable X)
    {H : Set E} (hH : MeasurableSet H) :
    mapIntervalProb X (intervalProbOfWeakCompl P (zCompl (Set.range Z))) H =
      ⟨((Measure.map X P).real H,
          (Measure.map X P).real H +
            ∑ n ∈ Finset.univ.filter (fun n ↦ X ⁻¹' H ∩ Z n = ∅), P.real (Z n)),
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)⟩ := by
  classical
  have hU : uncertainSet (zCompl (Set.range Z)) (X ⁻¹' H) =
      ⋃ n ∈ Finset.univ.filter (fun n ↦ X ⁻¹' H ∩ Z n = ∅), Z n := by
    rw [uncertainSet_zCompl_range_eq_biUnion_disjoint hZ]
    ext ω
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  ext : 1
  refine Prod.ext ?_ ?_
  · rw [mapIntervalProb_apply, intervalProbOfWeakCompl_fst, map_measureReal_apply hX hH]
  · change (intervalProbOfWeakCompl P (zCompl (Set.range Z)) (X ⁻¹' H)).snd =
      (Measure.map X P).real H +
        ∑ n ∈ Finset.univ.filter (fun n ↦ X ⁻¹' H ∩ Z n = ∅), P.real (Z n)
    rw [intervalProbOfWeakCompl_snd, map_measureReal_apply hX hH, hU,
      measureReal_biUnion_finset (fun i _ j _ hij ↦ hZ.disjoint hij) fun i _ ↦ hmZ i]

/-- Repaired pushforward formula when each partition block has the form $Z_n = X^{-1}(K_n)$ and
satisfies $H \cap K_n = \emptyset \iff X^{-1}(H) \cap Z_n = \emptyset$:
$(X(P_{\psi_{\mathcal{Z}}}))(H) = \big[\mu(H), \mu(H) + \sum_{n : H \cap K_n = \emptyset}
\mu(K_n)\big]$. -/
theorem mapIntervalProb_zCompl_eq_of_preimage (P : Measure Ω) [IsFiniteMeasure P] {M : ℕ}
    {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {K : Fin (M + 1) → Set E}
    (hmK : ∀ n, MeasurableSet (K n)) (hZK : ∀ n, Z n = X ⁻¹' (K n))
    {H : Set E} (hH : MeasurableSet H)
    (hdisj : ∀ n, H ∩ K n = ∅ ↔ X ⁻¹' H ∩ Z n = ∅) :
    mapIntervalProb X (intervalProbOfWeakCompl P (zCompl (Set.range Z))) H =
      ⟨((Measure.map X P).real H,
          (Measure.map X P).real H +
            ∑ n ∈ Finset.univ.filter (fun n ↦ H ∩ K n = ∅), (Measure.map X P).real (K n)),
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)⟩ := by
  classical
  have hmZ : ∀ n, MeasurableSet (Z n) := fun n ↦ hZK n ▸ hX (hmK n)
  rw [mapIntervalProb_zCompl_eq P hZ hmZ hX hH]
  have hfilter : Finset.univ.filter (fun n ↦ X ⁻¹' H ∩ Z n = ∅) =
      Finset.univ.filter (fun n ↦ H ∩ K n = ∅) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hdisj n).symm
  ext : 1
  refine Prod.ext rfl ?_
  change (Measure.map X P).real H +
      ∑ n ∈ Finset.univ.filter (fun n ↦ X ⁻¹' H ∩ Z n = ∅), P.real (Z n) =
    (Measure.map X P).real H +
      ∑ n ∈ Finset.univ.filter (fun n ↦ H ∩ K n = ∅), (Measure.map X P).real (K n)
  rw [hfilter]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [map_measureReal_apply hX (hmK n), ← hZK n]

/-- Surjective specialization of `mapIntervalProb_zCompl_eq_of_preimage`, where
$H \cap K_n = \emptyset \iff X^{-1}(H) \cap Z_n = \emptyset$ holds automatically. -/
theorem mapIntervalProb_zCompl_eq_of_preimage_surjective (P : Measure Ω) [IsFiniteMeasure P]
    {M : ℕ} {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) (hX_surj : Function.Surjective X)
    {K : Fin (M + 1) → Set E} (hmK : ∀ n, MeasurableSet (K n))
    (hZK : ∀ n, Z n = X ⁻¹' (K n)) {H : Set E} (hH : MeasurableSet H) :
    mapIntervalProb X (intervalProbOfWeakCompl P (zCompl (Set.range Z))) H =
      ⟨((Measure.map X P).real H,
          (Measure.map X P).real H +
            ∑ n ∈ Finset.univ.filter (fun n ↦ H ∩ K n = ∅), (Measure.map X P).real (K n)),
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)⟩ :=
  mapIntervalProb_zCompl_eq_of_preimage P hZ hX hmK hZK hH
    fun n ↦ preimage_inter_eq_empty_iff_of_surjective hX_surj H (K n) (hZK n)

/-- When `K` is also a measurable indexed partition of `E`, the pushforward of
$P_{\psi_{\mathcal{Z}}}$ agrees with `(Measure.map X P)_{\psi_{\mathcal{K}}}`. -/
theorem mapIntervalProb_zCompl_eq_intervalProbOfWeakCompl (P : Measure Ω) [IsFiniteMeasure P]
    {M : ℕ} {Z : Fin (M + 1) → Set Ω} (hZ : IndexedPartition Z) {E : Type*} [MeasurableSpace E]
    {X : Ω → E} (hX : Measurable X) {K : Fin (M + 1) → Set E} (hK : IndexedPartition K)
    (hmK : ∀ n, MeasurableSet (K n)) (hZK : ∀ n, Z n = X ⁻¹' (K n))
    {H : Set E} (hH : MeasurableSet H)
    (hdisj : ∀ n, H ∩ K n = ∅ ↔ X ⁻¹' H ∩ Z n = ∅) :
    mapIntervalProb X (intervalProbOfWeakCompl P (zCompl (Set.range Z))) H =
      intervalProbOfWeakCompl (Measure.map X P) (zCompl (Set.range K)) H := by
  classical
  rw [mapIntervalProb_zCompl_eq_of_preimage P hZ hX hmK hZK hH hdisj]
  have hUK : uncertainSet (zCompl (Set.range K)) H =
      ⋃ n ∈ Finset.univ.filter (fun n ↦ H ∩ K n = ∅), K n := by
    rw [uncertainSet_zCompl_range_eq_biUnion_disjoint hK]
    ext y
    simp only [Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ, true_and]
  ext : 1
  refine Prod.ext (intervalProbOfWeakCompl_fst (Measure.map X P) _ H).symm ?_
  change (Measure.map X P).real H +
      ∑ n ∈ Finset.univ.filter (fun n ↦ H ∩ K n = ∅), (Measure.map X P).real (K n) =
    (intervalProbOfWeakCompl (Measure.map X P) (zCompl (Set.range K)) H).snd
  rw [intervalProbOfWeakCompl_snd, hUK,
    measureReal_biUnion_finset (fun i _ j _ hij ↦ hK.disjoint hij) fun i _ ↦ hmK i]

end MeasurablePushforward

/-- Counterexample on `UmbrellaSpace` (with `X := id`, `P := umbrellaUniformProb`,
`Z := umbrellaBlock`, `K := umbrellaBlock`, `H := {(false, true)}`) showing that the pushforward
interval has width `1 / 2`, whereas both literal summands
`P(X⁻¹(H) ∩ Z_n)` and `μ(H ∩ K_n)` vanish identically. -/
theorem umbrella_mapIntervalProb_length_and_literal_sum_eq_zero :
    let H : Set UmbrellaSpace := {(false, true)}
    let Q := intervalProbOfWeakCompl umbrellaUniformProb (zCompl umbrellaPartition)
    (mapIntervalProb id Q H).length = 1 / 2 ∧
      (∑ n ∈ Finset.univ.filter (fun n ↦ id ⁻¹' H ∩ umbrellaBlock n = ∅),
        umbrellaUniformProb.real (id ⁻¹' H ∩ umbrellaBlock n)) = 0 ∧
      (∑ n ∈ Finset.univ.filter (fun n ↦ H ∩ umbrellaBlock n = ∅),
        (Measure.map id umbrellaUniformProb).real (H ∩ umbrellaBlock n)) = 0 := by
  intro H Q
  refine ⟨?_, ?_, ?_⟩
  · rw [mapIntervalProb_apply, Set.preimage_id]
    dsimp only [Q]
    rw [intervalProbOfWeakCompl_length, uncertainSet_umbrella_false_true,
      umbrellaUniformProb_real_umbrellaZ1]
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [(Finset.mem_filter.mp hn).2, measureReal_empty]
  · refine Finset.sum_eq_zero fun n hn ↦ ?_
    rw [(Finset.mem_filter.mp hn).2, measureReal_empty]

end PushforwardIntervalProb

end Papers.arxiv_2402_02556
