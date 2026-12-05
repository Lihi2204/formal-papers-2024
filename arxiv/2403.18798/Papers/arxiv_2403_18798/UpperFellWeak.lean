module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Weak convergence of
   probability measures on hyperspaces with the upper Fell-topology", arXiv:2403.18798,
   https://arxiv.org/abs/2403.18798. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Hyperspace.UpperFell
public import Papers.arxiv_2403_18798.TopsoeWeak

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Weak Convergence of Probability Measures on Hyperspaces with the Upper Fell Topology

This module formalizes Section 2 of Dietmar Ferger's paper *Weak convergence of probability
measures on hyperspaces with the upper Fell-topology*, establishing equivalent characterizations
and topological properties of weak convergence in Topsøe's weak topology on Borel probability
measures over the hyperspace `(ChabautyCloseds E, upperFellTopology E)` under standard Lean
axioms:

1. **Compact-hit and closed-hit characterizations** (`prop_fc_iff`, `corollary_hitF_forward`,
   `corollary_hitF_converse`): characterization of upper Fell weak convergence via `limsup`
   inequalities on arbitrary intersections of compact hit sets, and extension to closed hit sets
   under asymptotic compact-boundedness (`IsAsymptoticallyCompactBounded`) and compact-boundedness
   (`IsCompactBounded`).
2. **Finite non-empty compact-hit and continuity-set theorem** (`theorem_thm1`): equivalence of
   upper Fell weak convergence with `limsup` bounds over finite collections of non-empty compact
   hit sets, and further restriction to those whose Chabauty–Fell boundaries are `P₀`-null.
3. **Comparison with Fell weak convergence, domination, and non-Hausdorff compactness**
   (`prop_p1`, `lemma_allconverge_top`, `lemma_allconverge_dominates`,
   `corollary_properties_compact`, `corollary_properties_not_t2`,
   `corollary_properties_not_metrizable`, `corollary_p1_converse_false`): every net converges
   weakly in the upper Fell topology to the Dirac measure at `⊤` and to every measure dominating a
   limit; consequently the upper Fell weak topology is compact, non-Hausdorff, and non-metrizable
   whenever `E` is nonempty, and upper Fell weak convergence does not entail Fell weak convergence.
4. **Sufficient conditions for Fell weak convergence** (`theorem_thm2`): recovery of full
   Chabauty–Fell weak convergence from upper Fell weak convergence when mass concentrates on
   non-empty subsets of compact sets and the limit is supported on subsingletons.

## Main declarations

- `Papers.«arxiv-2403.18798».TendstoWeaklyUpperFell`, `tendstoWeaklyUpperFell_def`,
  `tendstoWeaklyUpperFell_iff_forall_isClosed_upperFell`,
  `tendstoWeaklyUpperFell_iff_forall_isOpen_upperFell`
- `Papers.«arxiv-2403.18798».prop_fc_iff`
- `Papers.«arxiv-2403.18798».IsAsymptoticallyCompactBounded`,
  `isAsymptoticallyCompactBounded_def`
- `Papers.«arxiv-2403.18798».IsCompactBounded`, `isCompactBounded_def`
- `Papers.«arxiv-2403.18798».corollary_hitF_forward`,
  `Papers.«arxiv-2403.18798».corollary_hitF_converse`
- `Papers.«arxiv-2403.18798».theorem_thm1`
- `Papers.«arxiv-2403.18798».prop_p1`
- `Papers.«arxiv-2403.18798».Dominates`, `dominates_def`
- `Papers.«arxiv-2403.18798».diracProbabilityMeasure`, `diracProbabilityMeasure_def`,
  `diracProbabilityMeasure_apply_of_mem`, `diracProbabilityMeasure_apply_of_notMem`
- `Papers.«arxiv-2403.18798».lemma_allconverge_top`,
  `Papers.«arxiv-2403.18798».lemma_allconverge_dominates`
- `Papers.«arxiv-2403.18798».corollary_properties_compact`,
  `Papers.«arxiv-2403.18798».corollary_properties_not_t2`,
  `Papers.«arxiv-2403.18798».corollary_properties_not_metrizable`
- `Papers.«arxiv-2403.18798».corollary_p1_converse_false`
- `Papers.«arxiv-2403.18798».theorem_thm2`

## Source correspondence

- Section 2 (`Proposition 1` / `\label{fc}`, `eq. (8)`): `TendstoWeaklyUpperFell`,
  `tendstoWeaklyUpperFell_iff_forall_isClosed_upperFell`, `prop_fc_iff`.
- Section 2 (`eq. (9)`, `eq. (10)`, `Corollary 1` / `\label{hitF}`, `eq. (11)`):
  `IsAsymptoticallyCompactBounded`, `IsCompactBounded`, `corollary_hitF_forward`,
  `corollary_hitF_converse`.
- Section 2 (`Theorem 1` / `\label{thm1}`, `eq. (14)`): `theorem_thm1`.
- Section 2 (`Proposition 2` / `\label{p1}`): `prop_p1`.
- Section 2 (`Lemma 1` / `\label{allconverge}`): `Dominates`, `lemma_allconverge_top`,
  `lemma_allconverge_dominates`.
- Section 2 (`Corollary 2` / `\label{properties}`): `corollary_properties_compact`,
  `corollary_properties_not_t2`, `corollary_properties_not_metrizable`.
- Section 2 (`Corollary 3`): `corollary_p1_converse_false`.
- Section 2 (`Theorem 2` / `\label{thm2}`, `eqs. (15)–(16)`): `theorem_thm2`.
-/

namespace Papers.arxiv_2403_18798

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### Auxiliary measure and filter lemmas -/

section Helpers

private lemma subst_probMeasure_apply {α : Type*} {m₁ m₂ : MeasurableSpace α} (hm : m₁ = m₂)
    (P : @ProbabilityMeasure α m₁) (S : Set α) :
    ((hm ▸ P : @ProbabilityMeasure α m₂) S : ℝ) = (P S : ℝ) := by
  subst hm
  rfl

private lemma transport_upperFellProb_apply {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    (((TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P :
      @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
        (@borel (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E))) S : ℝ) = (P S : ℝ) :=
  subst_probMeasure_apply (TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) P S

private lemma prob_apply_bddBelow_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    BddBelow (Set.range fun α ↦ (P α S : ℝ)) :=
  ⟨0, by rintro _ ⟨α, rfl⟩; exact NNReal.coe_nonneg _⟩

private lemma prob_apply_bddAbove_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    BddAbove (Set.range fun α ↦ (P α S : ℝ)) := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  exact ⟨1, by rintro _ ⟨α, rfl⟩; exact_mod_cast (P α).apply_le_one S⟩

private lemma prob_apply_isBoundedUnder_ge_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    l.IsBoundedUnder (· ≥ ·) (fun α ↦ (P α S : ℝ)) :=
  (prob_apply_bddBelow_fell P S).isBoundedUnder_of_range

private lemma prob_apply_isCoboundedUnder_ge_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot] (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    l.IsCoboundedUnder (· ≥ ·) (fun α ↦ (P α S : ℝ)) :=
  (prob_apply_bddAbove_fell P S).isBoundedUnder_of_range.isCoboundedUnder_ge

private lemma prob_apply_isBoundedUnder_le_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    l.IsBoundedUnder (· ≤ ·) (fun α ↦ (P α S : ℝ)) :=
  (prob_apply_bddAbove_fell P S).isBoundedUnder_of_range

private lemma prob_apply_isCoboundedUnder_le_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot] (S : Set (TopologicalSpace.ChabautyCloseds E)) :
    l.IsCoboundedUnder (· ≤ ·) (fun α ↦ (P α S : ℝ)) :=
  (prob_apply_bddBelow_fell P S).isBoundedUnder_of_range.isCoboundedUnder_le

private lemma prob_add_isBoundedUnder_le_fell {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) (A B : Set (TopologicalSpace.ChabautyCloseds E)) :
    l.IsBoundedUnder (· ≤ ·) (fun α ↦ (P α A : ℝ) + (P α B : ℝ)) := by
  refine ⟨(2 : ℝ), Filter.Eventually.of_forall (f := l) fun α ↦ ?_⟩
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have hA : (P α A : ℝ) ≤ 1 := by exact_mod_cast (P α).apply_le_one A
  have hB : (P α B : ℝ) ≤ 1 := by exact_mod_cast (P α).apply_le_one B
  exact (add_le_add hA hB).trans (by norm_num)

private lemma prob_mono_real_fell {E : Type*} [TopologicalSpace E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    {A B : Set (TopologicalSpace.ChabautyCloseds E)} (hAB : A ⊆ B) :
    (P A : ℝ) ≤ (P B : ℝ) := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 : (P : Measure (TopologicalSpace.ChabautyCloseds E)) A ≤
      (P : Measure (TopologicalSpace.ChabautyCloseds E)) B :=
    MeasureTheory.measure_mono hAB
  have h2 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal,
    ENNReal.coe_toReal] at h2
  exact h2

private lemma prob_union_le_real_fell {E : Type*} [TopologicalSpace E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (A B : Set (TopologicalSpace.ChabautyCloseds E)) :
    (P (A ∪ B) : ℝ) ≤ (P A : ℝ) + (P B : ℝ) := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 : (P : Measure (TopologicalSpace.ChabautyCloseds E)) (A ∪ B) ≤
      (P : Measure (TopologicalSpace.ChabautyCloseds E)) A +
        (P : Measure (TopologicalSpace.ChabautyCloseds E)) B :=
    MeasureTheory.measure_union_le A B
  have h2 := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) h1
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.coe_toReal] at h2
  exact h2

private lemma prob_compl_real_fell {E : Type*} [TopologicalSpace E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    {S : Set (TopologicalSpace.ChabautyCloseds E)} (hS : MeasurableSet[borel _] S) :
    (P Sᶜ : ℝ) = 1 - (P S : ℝ) := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have hcoe : ∀ A : Set (TopologicalSpace.ChabautyCloseds E),
      ((P : Measure (TopologicalSpace.ChabautyCloseds E)) A).toReal = (P A : ℝ) := fun A ↦ by
    rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal]
  have h1 : (P : Measure (TopologicalSpace.ChabautyCloseds E)) Sᶜ =
      1 - (P : Measure (TopologicalSpace.ChabautyCloseds E)) S :=
    MeasureTheory.prob_compl_eq_one_sub hS
  have h2 : ((P : Measure (TopologicalSpace.ChabautyCloseds E)) Sᶜ).toReal =
      (1 - (P : Measure (TopologicalSpace.ChabautyCloseds E)) S).toReal :=
    congr_arg ENNReal.toReal h1
  rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    hcoe Sᶜ, hcoe S] at h2
  exact h2

private lemma prob_univ_real_fell {E : Type*} [TopologicalSpace E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    (P Set.univ : ℝ) = 1 := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 : ((P : Measure (TopologicalSpace.ChabautyCloseds E)) Set.univ).toReal = 1 := by
    rw [MeasureTheory.measure_univ, ENNReal.toReal_one]
  rwa [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] at h1

private lemma prob_empty_real_fell {E : Type*} [TopologicalSpace E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    (P (∅ : Set (TopologicalSpace.ChabautyCloseds E)) : ℝ) = 0 := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 : ((P : Measure (TopologicalSpace.ChabautyCloseds E)) ∅).toReal = 0 := by
    rw [MeasureTheory.measure_empty, ENNReal.toReal_zero]
  rwa [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] at h1

private lemma tendsto_prob_iInter_antitone {E : Type*} [TopologicalSpace E]
    (P : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    {F : ℕ → Set (TopologicalSpace.ChabautyCloseds E)}
    (hF_meas : ∀ k, MeasurableSet[borel _] (F k)) (hant : Antitone F) :
    Filter.Tendsto (fun k ↦ (P (F k) : ℝ)) Filter.atTop (𝓝 (P (⋂ k, F k) : ℝ)) := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 := MeasureTheory.tendsto_measure_iInter_atTop
    (μ := (P : Measure (TopologicalSpace.ChabautyCloseds E)))
    (fun k ↦ (hF_meas k).nullMeasurableSet) hant ⟨0, measure_ne_top _ _⟩
  have hcont : ContinuousAt ENNReal.toReal
      ((P : Measure (TopologicalSpace.ChabautyCloseds E)) (⋂ k, F k)) :=
    ENNReal.continuousAt_toReal (measure_ne_top _ _)
  have h2 := hcont.tendsto.comp h1
  have hfun : (ENNReal.toReal ∘ (⇑(P : Measure (TopologicalSpace.ChabautyCloseds E)) ∘ F)) =
      fun k ↦ (P (F k) : ℝ) := by
    ext k
    simp only [Function.comp_def, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
      ENNReal.coe_toReal]
  rw [hfun, ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] at h2
  exact h2

private lemma setOf_subset_eq_compl_chabautyHit {E : Type*} [TopologicalSpace E] (K : Set E) :
    {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} =
      (TopologicalSpace.ChabautyCloseds.chabautyHit Kᶜ)ᶜ := by
  ext F
  simp [Set.disjoint_compl_right_iff_subset]

private lemma measurableSet_setOf_subset_of_isClosed {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsClosed K) :
    MeasurableSet[borel _] {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
  rw [setOf_subset_eq_compl_chabautyHit]
  exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit hK.isOpen_compl).measurableSet.compl

private lemma limsup_compl_le_iff_le_liminf {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot] {S : Set (TopologicalSpace.ChabautyCloseds E)}
    (hS : MeasurableSet[borel _] S) (ε : ℝ) :
    Filter.limsup (fun α ↦ (P α Sᶜ : ℝ)) l ≤ ε ↔
      1 - ε ≤ Filter.liminf (fun α ↦ (P α S : ℝ)) l := by
  have hfun : (fun α ↦ (P α Sᶜ : ℝ)) = fun α ↦ 1 - (P α S : ℝ) := by
    ext α; exact prob_compl_real_fell (P α) hS
  rw [hfun, limsup_const_sub l (fun α ↦ (P α S : ℝ)) 1
    (prob_apply_isCoboundedUnder_ge_fell P l S) (prob_apply_isBoundedUnder_ge_fell P l S)]
  constructor <;> intro h <;> linarith

end Helpers

/-! ### Section 2 (`Proposition 1` / `\label{fc}`, `eq. (8)`): Weak convergence in `τ_{uF}` -/

section UpperFellWeakConvergence

/-- Weak convergence `P_α →_w P₀` on `(ChabautyCloseds E, upperFellTopology E)`, defined by
transporting Fell-Borel probability measures along `borel_fell_eq_borel_upperFell E` into Topsøe's
weak topology on `upperFellTopology E`. -/
def TendstoWeaklyUpperFell {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι)
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) : Prop :=
  @TendstoWeakly (TopologicalSpace.ChabautyCloseds E) ι
    (TopologicalSpace.ChabautyCloseds.upperFellTopology E)
    (fun α ↦ (TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P α) l
    ((TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P₀)

/-- Definitional unfolding of `TendstoWeaklyUpperFell`. -/
theorem tendstoWeaklyUpperFell_def {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι)
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    TendstoWeaklyUpperFell P l P₀ =
      @TendstoWeakly (TopologicalSpace.ChabautyCloseds E) ι
        (TopologicalSpace.ChabautyCloseds.upperFellTopology E)
        (fun α ↦ (TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P α) l
        ((TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P₀) := by
  unfold TendstoWeaklyUpperFell
  rfl

/-- Closed-set `limsup` characterization of `TendstoWeaklyUpperFell`. -/
theorem tendstoWeaklyUpperFell_iff_forall_isClosed_upperFell {E ι : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    TendstoWeaklyUpperFell P l P₀ ↔
      ∀ F : Set (TopologicalSpace.ChabautyCloseds E),
        IsClosed[TopologicalSpace.ChabautyCloseds.upperFellTopology E] F →
          Filter.limsup (fun α ↦ (P α F : ℝ)) l ≤ (P₀ F : ℝ) := by
  rw [tendstoWeaklyUpperFell_def,
    @tendstoWeakly_iff_forall_isClosed_limsup_le (TopologicalSpace.ChabautyCloseds E) ι
      (TopologicalSpace.ChabautyCloseds.upperFellTopology E)]
  simp only [transport_upperFellProb_apply]

/-- Open-set `liminf` characterization of `TendstoWeaklyUpperFell`. -/
theorem tendstoWeaklyUpperFell_iff_forall_isOpen_upperFell {E ι : Type*} [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    TendstoWeaklyUpperFell P l P₀ ↔
      ∀ O : Set (TopologicalSpace.ChabautyCloseds E),
        IsOpen[TopologicalSpace.ChabautyCloseds.upperFellTopology E] O →
          (P₀ O : ℝ) ≤ Filter.liminf (fun α ↦ (P α O : ℝ)) l := by
  rw [tendstoWeaklyUpperFell_def,
    @tendstoWeakly_iff_forall_isOpen_le_liminf (TopologicalSpace.ChabautyCloseds E) ι
      (TopologicalSpace.ChabautyCloseds.upperFellTopology E)]
  simp only [transport_upperFellProb_apply]

/-- **Proposition 1** (`\label{fc}`, `eq. (8)`): `P_α →_w P₀` in `upperFellTopology E` if and
only if `limsup_α P_α(⋂_{K ∈ 𝒦} H(K)) ≤ P₀(⋂_{K ∈ 𝒦} H(K))` for every family `𝒦` of compact
subsets of `E`. -/
theorem prop_fc_iff {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    TendstoWeaklyUpperFell P l P₀ ↔
      ∀ 𝒦 : Set (Set E), (∀ K ∈ 𝒦, IsCompact K) →
        Filter.limsup
          (fun α ↦ (P α (⋂ K ∈ 𝒦, TopologicalSpace.ChabautyCloseds.chabautyHit K) : ℝ)) l ≤
          (P₀ (⋂ K ∈ 𝒦, TopologicalSpace.ChabautyCloseds.chabautyHit K) : ℝ) := by
  rw [tendstoWeaklyUpperFell_iff_forall_isClosed_upperFell]
  refine ⟨fun h 𝒦 h𝒦 ↦ h _
      (TopologicalSpace.ChabautyCloseds.isClosed_upperFell_iff.mpr ⟨𝒦, h𝒦, rfl⟩),
    fun h F hF ↦ ?_⟩
  obtain ⟨𝒦, h𝒦, rfl⟩ := TopologicalSpace.ChabautyCloseds.isClosed_upperFell_iff.mp hF
  exact h 𝒦 h𝒦

end UpperFellWeakConvergence

/-! ### Section 2 (`eqs. (9)–(11)`, `Corollary 1` / `\label{hitF}`): Compact-boundedness -/

section CompactBoundedness

/-- **Asymptotic compact-boundedness** (`eq. (9)`): for every `ε > 0`, there is a compact set
`K ⊆ E` with `liminf_α P_α({F | F ⊆ K}) ≥ 1 - ε`. -/
def IsAsymptoticallyCompactBounded {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
    1 - ε ≤ Filter.liminf
      (fun α ↦ (P α {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} : ℝ)) l

/-- Definitional unfolding of `IsAsymptoticallyCompactBounded`. -/
theorem isAsymptoticallyCompactBounded_def {E ι : Type*} [TopologicalSpace E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) :
    IsAsymptoticallyCompactBounded P l =
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        1 - ε ≤ Filter.liminf
          (fun α ↦ (P α {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} : ℝ)) l := by
  unfold IsAsymptoticallyCompactBounded
  rfl

/-- **Compact-boundedness** (`eq. (10)`): for every `ε > 0`, there is a compact set `K ⊆ E` with
`P₀({F | F ⊆ K}) ≥ 1 - ε`. -/
def IsCompactBounded {E : Type*} [TopologicalSpace E]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
    1 - ε ≤ (P₀ {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} : ℝ)

/-- Definitional unfolding of `IsCompactBounded`. -/
theorem isCompactBounded_def {E : Type*} [TopologicalSpace E]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    IsCompactBounded P₀ =
      ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
        1 - ε ≤ (P₀ {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K} : ℝ) := by
  unfold IsCompactBounded
  rfl

/-- **Corollary 1 (forward direction)** (`\label{hitF}`, `eq. (11)`): if `P_α →_w P₀` in
`upperFellTopology E` and `(P_α)` is asymptotically compact-bounded, then
`limsup_α P_α(⋂_{F ∈ ℱ} H(F)) ≤ P₀(⋂_{F ∈ ℱ} H(F))` for every family `ℱ` of closed sets. -/
theorem corollary_hitF_forward {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (hconv : TendstoWeaklyUpperFell P l P₀)
    (hacb : IsAsymptoticallyCompactBounded P l)
    (ℱ : Set (Set E)) (hℱ : ∀ F ∈ ℱ, IsClosed F) :
    Filter.limsup
      (fun α ↦ (P α (⋂ F ∈ ℱ, TopologicalSpace.ChabautyCloseds.chabautyHit F) : ℝ)) l ≤
      (P₀ (⋂ F ∈ ℱ, TopologicalSpace.ChabautyCloseds.chabautyHit F) : ℝ) := by
  let hitAll : Set (TopologicalSpace.ChabautyCloseds E) :=
    ⋂ F ∈ ℱ, TopologicalSpace.ChabautyCloseds.chabautyHit F
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨K, hK, hK_liminf⟩ := hacb ε hε
  let boundedSet : Set (TopologicalSpace.ChabautyCloseds E) :=
    {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K}
  let hitInter : Set (TopologicalSpace.ChabautyCloseds E) :=
    ⋂ F ∈ ℱ, TopologicalSpace.ChabautyCloseds.chabautyHit (F ∩ K)
  have hsub : hitAll ⊆ hitInter ∪ boundedSetᶜ := by
    intro G hGA
    by_cases hGB : G ∈ boundedSet
    · left
      refine Set.mem_iInter₂.mpr fun F hF ↦ ?_
      obtain ⟨y, hyG, hyF⟩ := Set.mem_iInter₂.mp hGA F hF
      exact ⟨y, hyG, hyF, hGB hyG⟩
    · right
      exact hGB
  have hpt : ∀ α, (P α hitAll : ℝ) ≤ (P α hitInter : ℝ) + (P α boundedSetᶜ : ℝ) := fun α ↦
    (prob_mono_real_fell (P α) hsub).trans (prob_union_le_real_fell (P α) hitInter boundedSetᶜ)
  have hlim1 : Filter.limsup (fun α ↦ (P α hitAll : ℝ)) l ≤
      Filter.limsup (fun α ↦ (P α hitInter : ℝ)) l +
        Filter.limsup (fun α ↦ (P α boundedSetᶜ : ℝ)) l := by
    refine (Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)
      (prob_apply_isCoboundedUnder_le_fell P l hitAll)
      (prob_add_isBoundedUnder_le_fell P l hitInter boundedSetᶜ)).trans ?_
    exact limsup_add_le
      (prob_apply_isBoundedUnder_ge_fell P l hitInter)
      (prob_apply_isBoundedUnder_le_fell P l hitInter)
      (prob_apply_isCoboundedUnder_le_fell P l boundedSetᶜ)
      (prob_apply_isBoundedUnder_le_fell P l boundedSetᶜ)
  have hlim_AK : Filter.limsup (fun α ↦ (P α hitInter : ℝ)) l ≤ (P₀ hitAll : ℝ) := by
    let 𝒦 : Set (Set E) := (fun F ↦ F ∩ K) '' ℱ
    have h𝒦_comp : ∀ C ∈ 𝒦, IsCompact C := by
      rintro _ ⟨F, hF, rfl⟩
      exact hK.inter_left (hℱ F hF)
    have h𝒦_eq : (⋂ C ∈ 𝒦, TopologicalSpace.ChabautyCloseds.chabautyHit C) = hitInter := by
      simp only [𝒦, Set.biInter_image, hitInter]
    have hfc := (prop_fc_iff P l P₀).mp hconv 𝒦 h𝒦_comp
    rw [h𝒦_eq] at hfc
    have hAK_sub : hitInter ⊆ hitAll := Set.iInter₂_mono fun F _ ↦
      TopologicalSpace.ChabautyCloseds.chabautyHit_mono Set.inter_subset_left
    exact hfc.trans (prob_mono_real_fell P₀ hAK_sub)
  have hlim_Bc : Filter.limsup (fun α ↦ (P α boundedSetᶜ : ℝ)) l ≤ ε :=
    (limsup_compl_le_iff_le_liminf P l
      (measurableSet_setOf_subset_of_isClosed hK.isClosed) ε).mpr hK_liminf
  linarith

/-- **Corollary 1 (converse direction)** (`\label{hitF}`, `eq. (11)`): if `P₀` is compact-bounded
and `limsup_α P_α(⋂_{F ∈ ℱ} H(F)) ≤ P₀(⋂_{F ∈ ℱ} H(F))` holds for every family `ℱ` of closed
sets, then `P_α →_w P₀` in `upperFellTopology E` and `(P_α)` is asymptotically compact-bounded. -/
theorem corollary_hitF_converse {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (hcb : IsCompactBounded P₀)
    (hF : ∀ ℱ : Set (Set E), (∀ F ∈ ℱ, IsClosed F) →
      Filter.limsup
        (fun α ↦ (P α (⋂ F ∈ ℱ, TopologicalSpace.ChabautyCloseds.chabautyHit F) : ℝ)) l ≤
        (P₀ (⋂ F ∈ ℱ, TopologicalSpace.ChabautyCloseds.chabautyHit F) : ℝ)) :
    TendstoWeaklyUpperFell P l P₀ ∧ IsAsymptoticallyCompactBounded P l := by
  refine ⟨(prop_fc_iff P l P₀).mpr fun 𝒦 h𝒦 ↦ hF 𝒦 fun K hK ↦ (h𝒦 K hK).isClosed, ?_⟩
  obtain ⟨m, hm_top, hm_proper⟩ := exists_properSpace_metric E
  cases hm_top
  intro ε hε
  obtain ⟨K, hK, hK_prob⟩ := hcb ε hε
  refine ⟨closedNeighborhood 1 K, isCompact_closedNeighborhood hK 1, ?_⟩
  have hKr_closed : IsClosed (closedNeighborhood 1 K) :=
    (isCompact_closedNeighborhood hK 1).isClosed
  rw [← limsup_compl_le_iff_le_liminf P l (measurableSet_setOf_subset_of_isClosed hKr_closed) ε]
  have hcompl_Kr :
      {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ closedNeighborhood 1 K}ᶜ =
        TopologicalSpace.ChabautyCloseds.chabautyHit (closedNeighborhood 1 K)ᶜ := by
    rw [setOf_subset_eq_compl_chabautyHit, compl_compl]
  have hcompl_K :
      {F : TopologicalSpace.ChabautyCloseds E | (F : Set E) ⊆ K}ᶜ =
        TopologicalSpace.ChabautyCloseds.chabautyHit Kᶜ := by
    rw [setOf_subset_eq_compl_chabautyHit, compl_compl]
  have hsub1 : (closedNeighborhood 1 K)ᶜ ⊆ (openNeighborhood 1 K)ᶜ :=
    Set.compl_subset_compl.mpr (by
      rw [closedNeighborhood_def, openNeighborhood_def]
      exact Metric.thickening_subset_cthickening 1 K)
  have hsub2 : (openNeighborhood 1 K)ᶜ ⊆ Kᶜ :=
    Set.compl_subset_compl.mpr (by
      rw [openNeighborhood_def]
      exact Metric.self_subset_thickening zero_lt_one K)
  have hopen_closed : IsClosed (openNeighborhood 1 K)ᶜ := by
    rw [openNeighborhood_def]
    exact Metric.isOpen_thickening.isClosed_compl
  have hstep1 :
      Filter.limsup
        (fun α ↦ (P α {F : TopologicalSpace.ChabautyCloseds E |
          (F : Set E) ⊆ closedNeighborhood 1 K}ᶜ : ℝ)) l ≤
      Filter.limsup
        (fun α ↦ (P α (TopologicalSpace.ChabautyCloseds.chabautyHit (openNeighborhood 1 K)ᶜ) : ℝ))
        l := by
    rw [hcompl_Kr]
    refine Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun α ↦
        prob_mono_real_fell (P α) (TopologicalSpace.ChabautyCloseds.chabautyHit_mono hsub1))
      (prob_apply_isCoboundedUnder_le_fell P l _)
      (prob_apply_isBoundedUnder_le_fell P l _)
  have hstep2 :
      Filter.limsup
        (fun α ↦ (P α (TopologicalSpace.ChabautyCloseds.chabautyHit (openNeighborhood 1 K)ᶜ) : ℝ))
        l ≤
      (P₀ (TopologicalSpace.ChabautyCloseds.chabautyHit (openNeighborhood 1 K)ᶜ) : ℝ) := by
    have hsing := hF {(openNeighborhood 1 K)ᶜ} (by
      rintro F rfl
      exact hopen_closed)
    have heq_sing :
        (⋂ F ∈ ({(openNeighborhood 1 K)ᶜ} : Set (Set E)),
          TopologicalSpace.ChabautyCloseds.chabautyHit F) =
        TopologicalSpace.ChabautyCloseds.chabautyHit (openNeighborhood 1 K)ᶜ := by
      ext G; simp
    rw [heq_sing] at hsing
    exact hsing
  have hstep3 :
      (P₀ (TopologicalSpace.ChabautyCloseds.chabautyHit (openNeighborhood 1 K)ᶜ) : ℝ) ≤ ε := by
    have hle := prob_mono_real_fell P₀ (TopologicalSpace.ChabautyCloseds.chabautyHit_mono hsub2)
    rw [← hcompl_K, prob_compl_real_fell P₀
      (measurableSet_setOf_subset_of_isClosed hK.isClosed)] at hle
    linarith
  exact hstep1.trans (hstep2.trans hstep3)

end CompactBoundedness

/-! ### Section 2 (`Theorem 1` / `\label{thm1}`, `eq. (14)`): Finite compact hit characterization -/

section FiniteCompactHit

private lemma exists_countable_compact_basis_upperFell (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] :
    ∃ 𝒦₀ : Set (Set E), 𝒦₀.Countable ∧ (∀ K ∈ 𝒦₀, IsCompact K) ∧
      ∀ O : Set (TopologicalSpace.ChabautyCloseds E),
        IsOpen[TopologicalSpace.ChabautyCloseds.upperFellTopology E] O →
          O = ⋃ K ∈ {K ∈ 𝒦₀ | TopologicalSpace.ChabautyCloseds.chabautyMiss K ⊆ O},
            TopologicalSpace.ChabautyCloseds.chabautyMiss K := by
  obtain ⟨B, hB_count, -, hB_basis⟩ := TopologicalSpace.exists_countable_basis E
  let B₀ : Set (Set E) := {V ∈ B | IsCompact (closure V)}
  have hB₀_count : B₀.Countable := hB_count.mono (Set.sep_subset _ _)
  have hB₀_basis : TopologicalSpace.IsTopologicalBasis B₀ := by
    refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
      (fun _ hV ↦ hB_basis.isOpen hV.1) fun y U hyU hU ↦ ?_
    obtain ⟨O, hOopen, hyO, hclO, hKO⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton hU (Set.singleton_subset_iff.mpr hyU)
    obtain ⟨V, hVB, hyV, hVO⟩ := hB_basis.mem_nhds_iff.mp (hOopen.mem_nhds (hyO rfl))
    have hclV : closure V ⊆ closure O := closure_mono hVO
    exact ⟨V, ⟨hVB, hKO.of_isClosed_subset isClosed_closure hclV⟩,
      hyV, subset_closure.trans (hclV.trans hclO)⟩
  let finSub : Set (Set (Set E)) := {F | F.Finite ∧ F ⊆ B₀}
  have hfinSub_count : finSub.Countable := Set.countable_ofPred_finite_subset hB₀_count
  let 𝒦₀ : Set (Set E) := (fun F : Set (Set E) ↦ ⋃ V ∈ F, closure V) '' finSub
  refine ⟨𝒦₀, hfinSub_count.image _, ?_, fun O hO ↦ ?_⟩
  · rintro _ ⟨F, ⟨hFfin, hFB₀⟩, rfl⟩
    exact hFfin.isCompact_biUnion fun V hV ↦ (hFB₀ hV).2
  · refine Set.Subset.antisymm (fun F hFO ↦ ?_) (Set.iUnion₂_subset fun _ hK ↦ hK.2)
    have hbasis := @TopologicalSpace.ChabautyCloseds.isTopologicalBasis_upperFellSubbasis E _
    obtain ⟨S, hS_sub, hFO_mem, hSO⟩ :=
      (@TopologicalSpace.IsTopologicalBasis.mem_nhds_iff _
        (TopologicalSpace.ChabautyCloseds.upperFellTopology E) _ _ _ hbasis).mp
        (@IsOpen.mem_nhds _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E) _ _ hO hFO)
    obtain ⟨K, hK, rfl⟩ := TopologicalSpace.ChabautyCloseds.mem_upperFellSubbasis.mp hS_sub
    have hsub : K ⊆ (F : Set E)ᶜ := Set.disjoint_left.mp hFO_mem.symm
    have hcover : ∀ y : K, ∃ V ∈ B₀, (y : E) ∈ V ∧ closure V ⊆ (F : Set E)ᶜ := by
      intro ⟨y, hyK⟩
      obtain ⟨W, hWopen, hyW, hclW, -⟩ := exists_open_between_and_isCompact_closure
        isCompact_singleton F.isClosed.isOpen_compl (Set.singleton_subset_iff.mpr (hsub hyK))
      obtain ⟨V, hVB₀, hyV, hVW⟩ := hB₀_basis.mem_nhds_iff.mp (hWopen.mem_nhds (hyW rfl))
      exact ⟨V, hVB₀, hyV, (closure_mono hVW).trans hclW⟩
    choose V hVB₀ hyV hclV using hcover
    obtain ⟨t, ht_sub⟩ := hK.elim_finite_subcover V (fun y ↦ hB₀_basis.isOpen (hVB₀ y))
      (fun z hzK ↦ Set.mem_iUnion.mpr ⟨⟨z, hzK⟩, hyV ⟨z, hzK⟩⟩)
    let F₀ : Set (Set E) := V '' (t : Set K)
    have hF₀_mem : F₀ ∈ finSub := ⟨t.finite_toSet.image V, by rintro _ ⟨y, -, rfl⟩; exact hVB₀ y⟩
    let K' : Set E := ⋃ U' ∈ F₀, closure U'
    have hKK' : K ⊆ K' := fun z hzK ↦ by
      obtain ⟨y, hyt, hzV⟩ := Set.mem_iUnion₂.mp (ht_sub hzK)
      exact Set.mem_biUnion ⟨y, hyt, rfl⟩ (subset_closure hzV)
    have hFK' : F ∈ TopologicalSpace.ChabautyCloseds.chabautyMiss K' := by
      rw [TopologicalSpace.ChabautyCloseds.mem_chabautyMiss, Set.disjoint_right]
      intro z hzK' hzF
      obtain ⟨_, ⟨y, -, rfl⟩, hzcl⟩ := Set.mem_iUnion₂.mp hzK'
      exact hclV y hzcl hzF
    exact Set.mem_iUnion₂.mpr ⟨K', ⟨⟨F₀, hF₀_mem, rfl⟩,
      (TopologicalSpace.ChabautyCloseds.chabautyMiss_anti hKK').trans hSO⟩, hFK'⟩

private noncomputable def antitoneRadiiAux
    (pick : ∀ b : ℝ, 0 < b → ℝ) (hpick_pos : ∀ b hb, 0 < pick b hb) : ℕ → {x : ℝ // 0 < x}
  | 0 => ⟨pick 1 zero_lt_one, hpick_pos 1 zero_lt_one⟩
  | j + 1 =>
    let prev := antitoneRadiiAux pick hpick_pos j
    let b := min prev.1 (1 / ((j : ℝ) + 2))
    have hb : 0 < b := lt_min prev.2 (by positivity)
    ⟨pick b hb, hpick_pos b hb⟩

private lemma exists_antitone_nullFrontier_radii {E : Type*} [MetricSpace E] [ProperSpace E]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    {m : ℕ} {K : Fin m → Set E} (hK : ∀ i, IsCompact (K i)) :
    ∃ r : ℕ → ℝ, (∀ j, 0 < r j) ∧ (∀ j, r j < 1 / (j + 1 : ℝ)) ∧ Antitone r ∧
      ∀ j i, r j ∈ nullFrontierRadiusSet P₀ (K i) := by
  have hex : ∀ b : ℝ, 0 < b → ∃ t ∈ Set.Ioo (0 : ℝ) b,
      ∀ i, t ∈ nullFrontierRadiusSet P₀ (K i) := by
    intro b hb
    have hcount : (⋃ i : Fin m, (Set.Ioi (0 : ℝ) \ nullFrontierRadiusSet P₀ (K i))).Countable :=
      Set.countable_iUnion fun i ↦ countable_Ioi_diff_nullFrontierRadiusSet P₀ (hK i)
    have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) b).Countable := by
      intro hc
      have hint : interior (⋃₀ ((fun t : ℝ ↦ ({t} : Set ℝ)) '' Set.Ioo 0 b)) = ∅ :=
        interior_sUnion_eq_empty_of_isClosed
          (by rintro _ ⟨t, _, rfl⟩; exact isClosed_singleton)
          (hc.image _)
          (by rintro _ ⟨t, _, rfl⟩
              exact isClosed_singleton.isNowhereDense_iff.mpr (interior_singleton t))
      have hunion_eq : ⋃₀ ((fun t : ℝ ↦ ({t} : Set ℝ)) '' Set.Ioo 0 b) = Set.Ioo 0 b := by
        ext t; simp
      rw [hunion_eq, interior_Ioo] at hint
      exact (Set.nonempty_Ioo.mpr hb).ne_empty hint
    have hnot_sub : ¬ (Set.Ioo (0 : ℝ) b ⊆
        ⋃ i : Fin m, (Set.Ioi (0 : ℝ) \ nullFrontierRadiusSet P₀ (K i))) :=
      fun hsub ↦ hIoo_uncount (hcount.mono hsub)
    obtain ⟨t, htI, ht_not⟩ := Set.not_subset.mp hnot_sub
    refine ⟨t, htI, fun i ↦ ?_⟩
    by_contra hni
    exact ht_not (Set.mem_iUnion.mpr ⟨i, htI.1, hni⟩)
  choose pick hpick_mem hpick_rad using hex
  let rAux := antitoneRadiiAux pick fun b hb ↦ (hpick_mem b hb).1
  let r : ℕ → ℝ := fun j ↦ (rAux j).1
  have hr_pos : ∀ j, 0 < r j := fun j ↦ (rAux j).2
  have hr_lt : ∀ j, r j < 1 / (j + 1 : ℝ) := by
    intro j
    cases j with
    | zero =>
      simpa [r, rAux, antitoneRadiiAux] using (hpick_mem 1 zero_lt_one).2
    | succ j =>
      have h : r (j + 1) < min (r j) (1 / ((j : ℝ) + 2)) := by
        dsimp only [r, rAux, antitoneRadiiAux]
        exact (hpick_mem _ _).2
      have hmin : min (r j) (1 / ((j : ℝ) + 2)) ≤ 1 / (((j + 1 : ℕ) : ℝ) + 1) := by
        push_cast
        exact (min_le_right _ _).trans (by ring_nf; rfl)
      exact h.trans_le hmin
  have hr_step : ∀ j, r (j + 1) ≤ r j := by
    intro j
    have h : r (j + 1) < min (r j) (1 / ((j : ℝ) + 2)) := by
      dsimp only [r, rAux, antitoneRadiiAux]
      exact (hpick_mem _ _).2
    exact (h.trans_le (min_le_left _ _)).le
  have hr_rad : ∀ j i, r j ∈ nullFrontierRadiusSet P₀ (K i) := by
    intro j i
    cases j with
    | zero =>
      dsimp only [r, rAux, antitoneRadiiAux]
      exact hpick_rad 1 zero_lt_one i
    | succ j =>
      dsimp only [r, rAux, antitoneRadiiAux]
      exact hpick_rad _ _ i
  exact ⟨r, hr_pos, hr_lt, antitone_nat_of_succ_le hr_step, hr_rad⟩

private lemma iInter_closedNeighborhood_eq_of_tendsto_zero {E : Type*} [PseudoMetricSpace E]
    {K : Set E} (hK : IsClosed K) (hKne : K.Nonempty) {r : ℕ → ℝ}
    (hr_pos : ∀ j, 0 < r j) (hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 0)) :
    (⋂ j : ℕ, closedNeighborhood (r j) K) = K := by
  refine Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.subset_iInter fun j ↦ by
      rw [closedNeighborhood_def]
      exact Metric.self_subset_cthickening K)
  have hle : Metric.infDist x K ≤ 0 :=
    ge_of_tendsto' hr_tendsto fun j ↦
      (mem_closedNeighborhood_iff_infDist_le hKne (hr_pos j).le).mp (Set.mem_iInter.mp hx j)
  exact (hK.mem_iff_infDist_zero hKne).mpr (le_antisymm hle Metric.infDist_nonneg)

/-- **Theorem 1** (`\label{thm1}`, `eq. (14)`): for Borel probability measures on
`ChabautyCloseds E` over a locally compact, second-countable Hausdorff space `E`, the following are
equivalent:
- `(i)` `P_α →_w P₀` in `upperFellTopology E`;
- `(ii)` `limsup_α P_α(⋂_{i < m} H(K_i)) ≤ P₀(⋂_{i < m} H(K_i))` for all finite collections of
  non-empty compact sets `K_i ⊆ E`;
- `(iii)` the same inequality restricted to collections with `P₀(∂_F H(K_i)) = 0` for all `i`. -/
theorem theorem_thm1 {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    (TendstoWeaklyUpperFell P l P₀ ↔
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) ∧
    ((∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) ↔
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        (∀ i, P₀ (frontier (TopologicalSpace.ChabautyCloseds.chabautyHit (K i))) = 0) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) := by
  have h12 : TendstoWeaklyUpperFell P l P₀ →
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) := by
    intro hconv m K hK _
    have hfc := (prop_fc_iff P l P₀).mp hconv (Set.range K) (by rintro _ ⟨i, rfl⟩; exact hK i)
    simpa only [Set.biInter_range] using hfc
  have h21 :
      (∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) →
      TendstoWeaklyUpperFell P l P₀ := by
    intro hfin
    rw [tendstoWeaklyUpperFell_iff_forall_isClosed_upperFell]
    intro Fclosed hFclosed
    by_cases hF_empty : Fclosed = ∅
    · subst hF_empty
      simp only [prob_empty_real_fell, Filter.limsup_const, le_refl]
    · by_cases hF_univ : Fclosed = Set.univ
      · subst hF_univ
        simp only [prob_univ_real_fell, Filter.limsup_const, le_refl]
      · obtain ⟨𝒦₀, h𝒦₀_count, h𝒦₀_comp, h𝒦₀_basis⟩ :=
          exists_countable_compact_basis_upperFell E
        let 𝒮 : Set (Set E) :=
          {K ∈ 𝒦₀ | TopologicalSpace.ChabautyCloseds.chabautyMiss K ⊆ Fclosedᶜ}
        have h𝒮_count : 𝒮.Countable := h𝒦₀_count.mono (Set.sep_subset _ _)
        have hFc_open : IsOpen[TopologicalSpace.ChabautyCloseds.upperFellTopology E] Fclosedᶜ :=
          (@isOpen_compl_iff _ Fclosed (TopologicalSpace.ChabautyCloseds.upperFellTopology E)).mpr
            hFclosed
        have hFc_eq : Fclosedᶜ = ⋃ K ∈ 𝒮, TopologicalSpace.ChabautyCloseds.chabautyMiss K :=
          h𝒦₀_basis Fclosedᶜ hFc_open
        have h𝒮_ne : 𝒮.Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          rw [hemp, Set.biUnion_empty, compl_empty_iff] at hFc_eq
          exact hF_univ hFc_eq
        obtain ⟨K, hK_range⟩ := h𝒮_count.exists_eq_range h𝒮_ne
        have hK_mem : ∀ n, K n ∈ 𝒮 := fun n ↦ hK_range ▸ Set.mem_range_self n
        have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ h𝒦₀_comp (K n) (hK_mem n).1
        have hK_ne : ∀ n, (K n).Nonempty := fun n ↦ by
          rcases (K n).eq_empty_or_nonempty with hemp | hne
          · exfalso
            have hsub := (hK_mem n).2
            rw [hemp, TopologicalSpace.ChabautyCloseds.chabautyMiss_empty,
              Set.univ_subset_iff] at hsub
            apply hF_empty
            ext x
            have hx : x ∈ Fclosedᶜ := by rw [hsub]; exact Set.mem_univ x
            simpa using hx
          · exact hne
        have hF_eq : Fclosed = ⋂ n : ℕ, TopologicalSpace.ChabautyCloseds.chabautyHit (K n) := by
          calc
            Fclosed = (Fclosedᶜ)ᶜ := (compl_compl Fclosed).symm
            _ = (⋃ K' ∈ 𝒮, TopologicalSpace.ChabautyCloseds.chabautyMiss K')ᶜ := by rw [hFc_eq]
            _ = (⋃ n : ℕ, TopologicalSpace.ChabautyCloseds.chabautyMiss (K n))ᶜ := by
                rw [hK_range, Set.biUnion_range]
            _ = ⋂ n : ℕ, (TopologicalSpace.ChabautyCloseds.chabautyMiss (K n))ᶜ :=
                Set.compl_iUnion _
            _ = ⋂ n : ℕ, TopologicalSpace.ChabautyCloseds.chabautyHit (K n) := by
                simp only [TopologicalSpace.ChabautyCloseds.compl_chabautyMiss]
        let Fk : ℕ → Set (TopologicalSpace.ChabautyCloseds E) := fun k ↦
          ⋂ i : Fin (k + 1), TopologicalSpace.ChabautyCloseds.chabautyHit (K i.1)
        have hFk_ant : Antitone Fk := fun k₁ k₂ hk F hF ↦
          Set.mem_iInter.mpr fun (i : Fin (k₁ + 1)) ↦
            Set.mem_iInter.mp hF ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.add_le_add_right hk 1)⟩
        have hFk_iInter : (⋂ k : ℕ, Fk k) = Fclosed := by
          rw [hF_eq]
          ext F
          simp only [Fk, Set.mem_iInter]
          exact ⟨fun h n ↦ h n ⟨n, Nat.lt_succ_self n⟩, fun h k i ↦ h i.1⟩
        have hFk_meas : ∀ k, MeasurableSet[borel _] (Fk k) := by
          intro k
          let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
          have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
          exact (isClosed_iInter fun (i : Fin (k + 1)) ↦
            TopologicalSpace.ChabautyCloseds.isClosed_chabautyHit (hK_comp i.1)).measurableSet
        have htendsto := tendsto_prob_iInter_antitone P₀ hFk_meas hFk_ant
        rw [hFk_iInter] at htendsto
        refine ge_of_tendsto' htendsto fun k ↦ ?_
        have hsub_k : Fclosed ⊆ Fk k := hFk_iInter ▸ Set.iInter_subset Fk k
        exact (Filter.limsup_le_limsup
          (Filter.Eventually.of_forall fun α ↦ prob_mono_real_fell (P α) hsub_k)
          (prob_apply_isCoboundedUnder_le_fell P l Fclosed)
          (prob_apply_isBoundedUnder_le_fell P l (Fk k))).trans
          (hfin (k + 1) (fun i : Fin (k + 1) ↦ K i.1)
            (fun i ↦ hK_comp i.1) (fun i ↦ hK_ne i.1))
  have h23 :
      (∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) →
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        (∀ i, P₀ (frontier (TopologicalSpace.ChabautyCloseds.chabautyHit (K i))) = 0) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) :=
    fun h m K hK hKne _ ↦ h m K hK hKne
  have h32 :
      (∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        (∀ i, P₀ (frontier (TopologicalSpace.ChabautyCloseds.chabautyHit (K i))) = 0) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) →
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        Filter.limsup
          (fun α ↦ (P α (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)) l ≤
          (P₀ (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) := by
    intro hnull m K hK hKne
    obtain ⟨m_metric, hm_top, hm_proper⟩ := exists_properSpace_metric E
    cases hm_top
    obtain ⟨r, hr_pos, hr_lt, hr_ant, hr_rad⟩ := exists_antitone_nullFrontier_radii P₀ hK
    have hr_tendsto : Filter.Tendsto r Filter.atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun j ↦ (hr_pos j).le) (fun j ↦ (hr_lt j).le)
    let C : Fin m → ℕ → Set E := fun i j ↦ closedNeighborhood (r j) (K i)
    have hC_comp : ∀ i j, IsCompact (C i j) := fun i j ↦
      isCompact_closedNeighborhood (hK i) (r j)
    have hKC_sub : ∀ i j, K i ⊆ C i j := fun i j ↦ by
      dsimp only [C]
      rw [closedNeighborhood_def]
      exact Metric.self_subset_cthickening (K i)
    have hC_ne : ∀ i j, (C i j).Nonempty := fun i j ↦ (hKne i).mono (hKC_sub i j)
    have hC_ant : ∀ i, Antitone (C i) := fun i j₁ j₂ hj ↦ by
      dsimp only [C]
      rw [closedNeighborhood_def, closedNeighborhood_def]
      exact Metric.cthickening_mono (hr_ant hj) (K i)
    let Ek : ℕ → Set (TopologicalSpace.ChabautyCloseds E) := fun j ↦
      ⋂ i : Fin m, TopologicalSpace.ChabautyCloseds.chabautyHit (C i j)
    have hEk_ant : Antitone Ek := fun j₁ j₂ hj ↦
      Set.iInter_mono fun i ↦ TopologicalSpace.ChabautyCloseds.chabautyHit_mono (hC_ant i hj)
    have hEk_meas : ∀ j, MeasurableSet[borel _] (Ek j) := by
      intro j
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
      exact (isClosed_iInter fun i ↦
        TopologicalSpace.ChabautyCloseds.isClosed_chabautyHit (hC_comp i j)).measurableSet
    have hEk_iInter :
        (⋂ j : ℕ, Ek j) = ⋂ i : Fin m, TopologicalSpace.ChabautyCloseds.chabautyHit (K i) := by
      calc
        (⋂ j : ℕ, Ek j) =
            ⋂ i : Fin m, ⋂ j : ℕ, TopologicalSpace.ChabautyCloseds.chabautyHit (C i j) :=
          Set.iInter_comm _
        _ = ⋂ i : Fin m, TopologicalSpace.ChabautyCloseds.chabautyHit (⋂ j : ℕ, C i j) := by
          refine Set.iInter_congr fun i ↦ ?_
          exact TopologicalSpace.ChabautyCloseds.iInter_chabautyHit_of_antitone_isCompact
            (hC_comp i) (hC_ant i)
        _ = ⋂ i : Fin m, TopologicalSpace.ChabautyCloseds.chabautyHit (K i) := by
          refine Set.iInter_congr fun i ↦ congr_arg _ ?_
          exact iInter_closedNeighborhood_eq_of_tendsto_zero
            (hK i).isClosed (hKne i) hr_pos hr_tendsto
    have htendsto := tendsto_prob_iInter_antitone P₀ hEk_meas hEk_ant
    rw [hEk_iInter] at htendsto
    refine ge_of_tendsto' htendsto fun j ↦ ?_
    have hsub_j :
        (⋂ i : Fin m, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) ⊆ Ek j :=
      Set.iInter_mono fun i ↦ TopologicalSpace.ChabautyCloseds.chabautyHit_mono (hKC_sub i j)
    refine (Filter.limsup_le_limsup
      (Filter.Eventually.of_forall fun α ↦ prob_mono_real_fell (P α) hsub_j)
      (prob_apply_isCoboundedUnder_le_fell P l _)
      (prob_apply_isBoundedUnder_le_fell P l (Ek j))).trans ?_
    exact hnull m (fun i ↦ C i j) (fun i ↦ hC_comp i j) (fun i ↦ hC_ne i j)
      (fun i ↦ (mem_nullFrontierRadiusSet.mp (hr_rad j i)).2)
  exact ⟨⟨h12, h21⟩, ⟨h23, h32⟩⟩

end FiniteCompactHit

/-! ### Section 2 (`Proposition 2`, `Lemma 1`, `Corollaries 2–3`): Domination & topology -/

section DominationAndTopology

/-- **Proposition 2** (`\label{p1}`): weak convergence in the Chabauty–Fell topology implies
weak convergence in the upper Fell topology. -/
theorem prop_p1 {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι)
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (hconv : TendstoWeakly P l P₀) :
    TendstoWeaklyUpperFell P l P₀ := by
  rw [tendstoWeakly_def, topsoeWeakTopology_def, nhds_iInf, tendsto_iInf] at hconv
  have huf :
      @Filter.Tendsto ι
        (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
          (@borel (TopologicalSpace.ChabautyCloseds E)
            (TopologicalSpace.ChabautyCloseds.upperFellTopology E)))
        (fun α ↦ (TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P α) l
        (@nhds _
          (⨅ O : {O : Set (TopologicalSpace.ChabautyCloseds E) //
              IsOpen[TopologicalSpace.ChabautyCloseds.upperFellTopology E] O},
            TopologicalSpace.induced
              (fun Q : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
                  (@borel (TopologicalSpace.ChabautyCloseds E)
                    (TopologicalSpace.ChabautyCloseds.upperFellTopology E)) ↦
                (Q O.1 : ℝ))
              (Topology.upper ℝ))
          ((TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E) ▸ P₀)) := by
    rw [nhds_iInf, tendsto_iInf]
    rintro ⟨O, hO⟩
    have hO' : IsOpen O :=
      TopologicalSpace.ChabautyCloseds.fellTopology_le_upperFellTopology E O hO
    have h := hconv ⟨O, hO'⟩
    rw [@nhds_induced _ _ (Topology.upper ℝ), tendsto_comap_iff] at h
    rw [@nhds_induced _ _ (Topology.upper ℝ), tendsto_comap_iff]
    simpa only [Function.comp_def, transport_upperFellProb_apply] using h
  rw [tendstoWeaklyUpperFell_def,
    @tendstoWeakly_def _ _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E),
    topsoeWeakTopology_def]
  exact huf

/-- **Domination** of Borel probability measures on `ChabautyCloseds E`: `Q` dominates `P` if
`P(⋂_{i < m} H(K_i)) ≤ Q(⋂_{i < m} H(K_i))` for all finite collections of non-empty compact
subsets `K_i ⊆ E`. -/
def Dominates {E : Type*} [TopologicalSpace E]
    (P Q : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) : Prop :=
  ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
    (P (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) ≤
      (Q (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ)

/-- Definitional unfolding of `Dominates`. -/
theorem dominates_def {E : Type*} [TopologicalSpace E]
    (P Q : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :
    Dominates P Q =
      ∀ (m : ℕ) (K : Fin m → Set E), (∀ i, IsCompact (K i)) → (∀ i, (K i).Nonempty) →
        (P (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) ≤
          (Q (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) : ℝ) := by
  unfold Dominates
  rfl

/-- Dirac Borel probability measure at a closed subset `F : ChabautyCloseds E`. -/
noncomputable def diracProbabilityMeasure {E : Type*} [TopologicalSpace E]
    (F : TopologicalSpace.ChabautyCloseds E) :
    @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _) :=
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  ⟨MeasureTheory.Measure.dirac F, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩

/-- Definitional unfolding of `diracProbabilityMeasure`. -/
theorem diracProbabilityMeasure_def {E : Type*} [TopologicalSpace E]
    (F : TopologicalSpace.ChabautyCloseds E) :
    diracProbabilityMeasure F =
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      ⟨MeasureTheory.Measure.dirac F, MeasureTheory.Measure.dirac.isProbabilityMeasure⟩ := by
  unfold diracProbabilityMeasure
  rfl

/-- Real-valued evaluation of `diracProbabilityMeasure F` at a Borel set containing `F`. -/
@[simp, grind =]
theorem diracProbabilityMeasure_apply_of_mem {E : Type*} [TopologicalSpace E]
    (F : TopologicalSpace.ChabautyCloseds E) {S : Set (TopologicalSpace.ChabautyCloseds E)}
    (hS : MeasurableSet[borel _] S) (hFS : F ∈ S) :
    (diracProbabilityMeasure F S : ℝ) = 1 := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 : ((diracProbabilityMeasure F : Measure (TopologicalSpace.ChabautyCloseds E)) S) = 1 := by
    change (MeasureTheory.Measure.dirac F) S = 1
    rw [MeasureTheory.Measure.dirac_apply' F hS, Set.indicator_of_mem hFS]
    rfl
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h1
  exact_mod_cast h1

/-- Real-valued evaluation of `diracProbabilityMeasure F` at a Borel set not containing `F`. -/
@[simp, grind =]
theorem diracProbabilityMeasure_apply_of_notMem {E : Type*} [TopologicalSpace E]
    (F : TopologicalSpace.ChabautyCloseds E) {S : Set (TopologicalSpace.ChabautyCloseds E)}
    (hS : MeasurableSet[borel _] S) (hFS : F ∉ S) :
    (diracProbabilityMeasure F S : ℝ) = 0 := by
  let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
  have h1 : ((diracProbabilityMeasure F : Measure (TopologicalSpace.ChabautyCloseds E)) S) = 0 := by
    change (MeasureTheory.Measure.dirac F) S = 0
    rw [MeasureTheory.Measure.dirac_apply' F hS, Set.indicator_of_notMem hFS]
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at h1
  exact_mod_cast h1

/-- **Lemma 1 (first part)** (`\label{allconverge}`): every nontrivial filter of Borel
probability measures on `ChabautyCloseds E` converges weakly in `upperFellTopology E` to the
Dirac measure at `⊤` (`E`). -/
theorem lemma_allconverge_top {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot] :
    TendstoWeaklyUpperFell P l (diracProbabilityMeasure ⊤) := by
  refine ((theorem_thm1 P l (diracProbabilityMeasure ⊤)).1).mpr fun m K hK hKne ↦ ?_
  have hmeas : MeasurableSet[borel _]
      (⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i)) := by
    let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
    have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
    exact (isClosed_iInter fun i ↦
      TopologicalSpace.ChabautyCloseds.isClosed_chabautyHit (hK i)).measurableSet
  have htop_mem :
      (⊤ : TopologicalSpace.ChabautyCloseds E) ∈
        ⋂ i, TopologicalSpace.ChabautyCloseds.chabautyHit (K i) := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    obtain ⟨x, hxK⟩ := hKne i
    exact ⟨x, TopologicalSpace.ChabautyCloseds.mem_top x, hxK⟩
  rw [diracProbabilityMeasure_apply_of_mem _ hmeas htop_mem]
  exact Filter.limsup_le_of_le (prob_apply_isCoboundedUnder_le_fell P l _)
    (Filter.Eventually.of_forall fun α ↦ by
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      exact_mod_cast (P α).apply_le_one _)

/-- **Lemma 1 (second part)** (`\label{allconverge}`): if `P_α →_w P₀` in `upperFellTopology E`
and `Q` dominates `P₀`, then `P_α →_w Q` in `upperFellTopology E`. -/
theorem lemma_allconverge_dominates {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι) [l.NeBot]
    {P₀ Q : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)}
    (hconv : TendstoWeaklyUpperFell P l P₀) (hdom : Dominates P₀ Q) :
    TendstoWeaklyUpperFell P l Q := by
  refine ((theorem_thm1 P l Q).1).mpr fun m K hK hKne ↦ ?_
  exact (((theorem_thm1 P l P₀).1).mp hconv m K hK hKne).trans (hdom m K hK hKne)

private def probMeasureCastHomeomorph {X : Type*} {m₁ m₂ : MeasurableSpace X} (hm : m₁ = m₂)
    (t : TopologicalSpace (@ProbabilityMeasure X m₂)) :
    @Homeomorph (@ProbabilityMeasure X m₁) (@ProbabilityMeasure X m₂) (hm ▸ t) t := by
  subst hm
  exact Homeomorph.refl _

private lemma probMeasureCastHomeomorph_symm_cast {X : Type*} {m₁ m₂ : MeasurableSpace X}
    (hm : m₁ = m₂) (t : TopologicalSpace (@ProbabilityMeasure X m₂))
    (P : @ProbabilityMeasure X m₁) :
    (@Homeomorph.symm _ _ (hm ▸ t) t (probMeasureCastHomeomorph hm t)) (hm ▸ P) = P := by
  subst hm
  rfl

/-- **Corollary 2 (compactness)** (`\label{properties}`): the space of Borel probability
measures on `(ChabautyCloseds E, upperFellTopology E)` endowed with Topsøe's weak topology is
compact. -/
theorem corollary_properties_compact (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E] :
    @CompactSpace
      (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
        (@borel (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E)))
      (@topsoeWeakTopology (TopologicalSpace.ChabautyCloseds E)
        (TopologicalSpace.ChabautyCloseds.upperFellTopology E)) := by
  let hm := TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E
  let t₂ := @topsoeWeakTopology (TopologicalSpace.ChabautyCloseds E)
    (TopologicalSpace.ChabautyCloseds.upperFellTopology E)
  let _ : TopologicalSpace (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :=
    hm ▸ t₂
  have hcomp :
      CompactSpace (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) := by
    refine CompactSpace.mk (isCompact_iff_ultrafilter_le_nhds.mpr ?_)
    intro 𝒰 _
    refine ⟨diracProbabilityMeasure ⊤, Set.mem_univ _, ?_⟩
    have hconv := lemma_allconverge_top
      (id : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _) → _) 𝒰.toFilter
    rw [tendstoWeaklyUpperFell_def,
      @tendstoWeakly_def _ _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E)] at hconv
    have hconv' := ((probMeasureCastHomeomorph hm t₂).symm.continuous.tendsto _).comp hconv
    have hconv'' : Filter.Tendsto (fun x ↦ x) 𝒰.toFilter (𝓝 (diracProbabilityMeasure ⊤)) := by
      simpa only [Function.comp_def, id_eq, probMeasureCastHomeomorph_symm_cast] using hconv'
    exact Filter.tendsto_id'.mp hconv''
  exact (probMeasureCastHomeomorph hm t₂).compactSpace

/-- **Corollary 2 (failure of Hausdorff separation)** (`\label{properties}`): whenever `E` is
nonempty, Topsøe's weak topology on Borel probability measures over
`(ChabautyCloseds E, upperFellTopology E)` is not `T2Space`. -/
theorem corollary_properties_not_t2 (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E] [Nonempty E] :
    ¬ @T2Space
      (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
        (@borel (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E)))
      (@topsoeWeakTopology (TopologicalSpace.ChabautyCloseds E)
        (TopologicalSpace.ChabautyCloseds.upperFellTopology E)) := by
  let hm := TopologicalSpace.ChabautyCloseds.borel_fell_eq_borel_upperFell E
  let t₂ := @topsoeWeakTopology (TopologicalSpace.ChabautyCloseds E)
    (TopologicalSpace.ChabautyCloseds.upperFellTopology E)
  let _ : TopologicalSpace (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :=
    hm ▸ t₂
  intro ht2_uF
  have _ : T2Space (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)) :=
    (probMeasureCastHomeomorph hm t₂).symm.t2Space
  let P : ℕ → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _) :=
    fun _ ↦ diracProbabilityMeasure ⊥
  have hconv_bot : TendstoWeaklyUpperFell P Filter.atTop (diracProbabilityMeasure ⊥) := by
    rw [tendstoWeaklyUpperFell_def,
      @tendstoWeakly_def _ _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E)]
    exact tendsto_const_nhds
  have hconv_top : TendstoWeaklyUpperFell P Filter.atTop (diracProbabilityMeasure ⊤) :=
    lemma_allconverge_top P Filter.atTop
  rw [tendstoWeaklyUpperFell_def,
    @tendstoWeakly_def _ _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E)]
    at hconv_bot hconv_top
  have hconv_bot' := ((probMeasureCastHomeomorph hm t₂).symm.continuous.tendsto _).comp hconv_bot
  have hconv_top' := ((probMeasureCastHomeomorph hm t₂).symm.continuous.tendsto _).comp hconv_top
  simp only [Function.comp_def, probMeasureCastHomeomorph_symm_cast] at hconv_bot' hconv_top'
  have heq : (diracProbabilityMeasure (⊥ : TopologicalSpace.ChabautyCloseds E)) =
      diracProbabilityMeasure ⊤ :=
    tendsto_nhds_unique hconv_bot' hconv_top'
  have hsing_meas : MeasurableSet[borel _] ({(⊥ : TopologicalSpace.ChabautyCloseds E)}) := by
    let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
    have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
    exact measurableSet_singleton _
  have hbot_mem : (⊥ : TopologicalSpace.ChabautyCloseds E) ∈
      ({(⊥ : TopologicalSpace.ChabautyCloseds E)} : Set (TopologicalSpace.ChabautyCloseds E)) :=
    Set.mem_singleton _
  have htop_notMem : (⊤ : TopologicalSpace.ChabautyCloseds E) ∉
      ({(⊥ : TopologicalSpace.ChabautyCloseds E)} : Set (TopologicalSpace.ChabautyCloseds E)) :=
    Set.mem_singleton_iff.not.mpr top_ne_bot
  have heval : (diracProbabilityMeasure (⊥ : TopologicalSpace.ChabautyCloseds E) {⊥} : ℝ) =
      (diracProbabilityMeasure (⊤ : TopologicalSpace.ChabautyCloseds E) {⊥} : ℝ) := by
    rw [heq]
  rw [diracProbabilityMeasure_apply_of_mem _ hsing_meas hbot_mem,
    diracProbabilityMeasure_apply_of_notMem _ hsing_meas htop_notMem] at heval
  exact one_ne_zero heval

/-- **Corollary 2 (non-metrizability)** (`\label{properties}`): whenever `E` is nonempty,
Topsøe's weak topology on Borel probability measures over
`(ChabautyCloseds E, upperFellTopology E)` is not metrizable. -/
theorem corollary_properties_not_metrizable (E : Type*) [TopologicalSpace E]
    [LocallyCompactSpace E] [SecondCountableTopology E] [T2Space E] [Nonempty E] :
    ¬ @TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
        (@borel (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E)))
      (@topsoeWeakTopology (TopologicalSpace.ChabautyCloseds E)
        (TopologicalSpace.ChabautyCloseds.upperFellTopology E)) := by
  intro hmet
  let _ : TopologicalSpace
      (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
        (@borel (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E))) :=
    @topsoeWeakTopology (TopologicalSpace.ChabautyCloseds E)
      (TopologicalSpace.ChabautyCloseds.upperFellTopology E)
  have _ : TopologicalSpace.MetrizableSpace
      (@ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E)
        (@borel (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E))) := hmet
  exact corollary_properties_not_t2 E inferInstance

/-- **Corollary 3**: whenever `E` is nonempty, the converse of Proposition 2 fails—there exist a
sequence `(P_n)` and a probability measure `P₀` with `P_n →_w P₀` in `upperFellTopology E` but
`¬ (P_n →_w P₀)` in the Chabauty–Fell topology. -/
theorem corollary_p1_converse_false (E : Type*) [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E] [Nonempty E] :
    ∃ (P : ℕ → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
      (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _)),
      TendstoWeaklyUpperFell P Filter.atTop P₀ ∧ ¬ TendstoWeakly P Filter.atTop P₀ := by
  refine ⟨fun _ ↦ diracProbabilityMeasure ⊥, diracProbabilityMeasure ⊤,
    lemma_allconverge_top _ Filter.atTop, fun hconv ↦ ?_⟩
  let O : Set (TopologicalSpace.ChabautyCloseds E) :=
    TopologicalSpace.ChabautyCloseds.chabautyHit Set.univ
  have hO_open : IsOpen O := TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit isOpen_univ
  have hO_meas : MeasurableSet[borel _] O := by
    let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
    have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
    exact hO_open.measurableSet
  have hlim := (tendstoWeakly_iff_forall_isOpen_le_liminf _ Filter.atTop _).mp hconv O hO_open
  have htop_mem : (⊤ : TopologicalSpace.ChabautyCloseds E) ∈ O := by
    obtain ⟨x⟩ := ‹Nonempty E›
    exact ⟨x, TopologicalSpace.ChabautyCloseds.mem_top x, trivial⟩
  have hbot_notMem : (⊥ : TopologicalSpace.ChabautyCloseds E) ∉ O := by
    rintro ⟨x, hx, -⟩
    exact TopologicalSpace.ChabautyCloseds.notMem_bot x hx
  rw [diracProbabilityMeasure_apply_of_mem _ hO_meas htop_mem] at hlim
  simp only [diracProbabilityMeasure_apply_of_notMem _ hO_meas hbot_notMem,
    Filter.liminf_const] at hlim
  linarith

end DominationAndTopology

/-! ### Section 2 (`Theorem 2` / `\label{thm2}`, `eqs. (15)–(16)`): Reversal to Fell topology -/

section FellReversal

/-- **Theorem 2** (`\label{thm2}`, `eqs. (15)–(16)`): if `P_α →_w P₀` in `upperFellTopology E`,
for every `ε > 0` there is a compact set `K ⊆ E` with
`liminf_α P_α({F | ∅ ≠ F ⊆ K}) ≥ 1 - ε`, and `P₀` is concentrated on the subsingleton locus
`{F | (F : Set E).Subsingleton}`, then `P_α →_w P₀` in the full Chabauty–Fell topology. -/
theorem theorem_thm2 {E ι : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    [SecondCountableTopology E] [T2Space E]
    (P : ι → @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (l : Filter ι)
    (P₀ : @ProbabilityMeasure (TopologicalSpace.ChabautyCloseds E) (borel _))
    (hconv : TendstoWeaklyUpperFell P l P₀)
    (htight : ∀ ε : ℝ, 0 < ε → ∃ K : Set E, IsCompact K ∧
      1 - ε ≤ Filter.liminf
        (fun α ↦ (P α {F : TopologicalSpace.ChabautyCloseds E |
          ((F : Set E)).Nonempty ∧ (F : Set E) ⊆ K} : ℝ)) l)
    (hsub : P₀ {F : TopologicalSpace.ChabautyCloseds E | (F : Set E).Subsingleton} = 1) :
    TendstoWeakly P l P₀ := by
  by_cases hl : l = ⊥
  · subst hl
    rw [tendstoWeakly_def]
    exact Filter.tendsto_bot
  · have _ : l.NeBot := ⟨hl⟩
    rw [tendstoWeakly_iff_forall_isClosed_limsup_le]
    intro Fclosed hFclosed
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK, hK_liminf⟩ := htight ε hε
    let Bset : Set (TopologicalSpace.ChabautyCloseds E) :=
      {F : TopologicalSpace.ChabautyCloseds E | ((F : Set E)).Nonempty ∧ (F : Set E) ⊆ K}
    have hB_eq : Bset =
        TopologicalSpace.ChabautyCloseds.chabautyHit Set.univ ∩
          (TopologicalSpace.ChabautyCloseds.chabautyHit Kᶜ)ᶜ := by
      ext F
      simp only [Bset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
        TopologicalSpace.ChabautyCloseds.mem_chabautyHit, Set.inter_univ,
        Set.nonempty_iff_ne_empty, ← Set.disjoint_iff_inter_eq_empty,
        Set.disjoint_compl_right_iff_subset, not_not]
    have hB_meas : MeasurableSet[borel _] Bset := by
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
      rw [hB_eq]
      exact (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit isOpen_univ).measurableSet.inter
        (TopologicalSpace.ChabautyCloseds.isOpen_chabautyHit
          hK.isClosed.isOpen_compl).measurableSet.compl
    let Cset : Set (TopologicalSpace.ChabautyCloseds E) := Fclosed ∩ Bset
    have hF_sub : Fclosed ⊆ Cset ∪ Bsetᶜ := fun F hFF ↦ by
      by_cases hFB : F ∈ Bset
      · exact Or.inl ⟨hFF, hFB⟩
      · exact Or.inr hFB
    have hstep1 : Filter.limsup (fun α ↦ (P α Fclosed : ℝ)) l ≤
        Filter.limsup (fun α ↦ (P α Cset : ℝ)) l + ε := by
      have hpt : ∀ α, (P α Fclosed : ℝ) ≤ (P α Cset : ℝ) + (P α Bsetᶜ : ℝ) := fun α ↦
        (prob_mono_real_fell (P α) hF_sub).trans (prob_union_le_real_fell (P α) Cset Bsetᶜ)
      have hsum : Filter.limsup (fun α ↦ (P α Fclosed : ℝ)) l ≤
          Filter.limsup (fun α ↦ (P α Cset : ℝ)) l +
            Filter.limsup (fun α ↦ (P α Bsetᶜ : ℝ)) l := by
        refine (Filter.limsup_le_limsup (Filter.Eventually.of_forall hpt)
          (prob_apply_isCoboundedUnder_le_fell P l Fclosed)
          (prob_add_isBoundedUnder_le_fell P l Cset Bsetᶜ)).trans ?_
        exact limsup_add_le
          (prob_apply_isBoundedUnder_ge_fell P l Cset)
          (prob_apply_isBoundedUnder_le_fell P l Cset)
          (prob_apply_isCoboundedUnder_le_fell P l Bsetᶜ)
          (prob_apply_isBoundedUnder_le_fell P l Bsetᶜ)
      have hBc : Filter.limsup (fun α ↦ (P α Bsetᶜ : ℝ)) l ≤ ε :=
        (limsup_compl_le_iff_le_liminf P l hB_meas ε).mpr hK_liminf
      linarith
    let cl_uF_C : Set (TopologicalSpace.ChabautyCloseds E) :=
      @closure (TopologicalSpace.ChabautyCloseds E)
        (TopologicalSpace.ChabautyCloseds.upperFellTopology E) Cset
    let cl_F_C : Set (TopologicalSpace.ChabautyCloseds E) := closure Cset
    let Fsub : Set (TopologicalSpace.ChabautyCloseds E) :=
      {F : TopologicalSpace.ChabautyCloseds E | (F : Set E).Subsingleton}
    have hkey : cl_uF_C ⊆ cl_F_C ∪ Fsubᶜ := by
      intro F hF
      by_cases hF01 : F ∈ Fsub
      · left
        have hclust : @ClusterPt (TopologicalSpace.ChabautyCloseds E)
            (TopologicalSpace.ChabautyCloseds.upperFellTopology E) F (Filter.principal Cset) :=
          (@mem_closure_iff_clusterPt _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E)
            F Cset).mp hF
        let l' : Filter (TopologicalSpace.ChabautyCloseds E) :=
          @nhds _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E) F ⊓
            Filter.principal Cset
        have _ : l'.NeBot := hclust
        have hl'_uF : Filter.Tendsto id l'
            (@nhds _ (TopologicalSpace.ChabautyCloseds.upperFellTopology E) F) :=
          inf_le_left
        have hl'_C : ∀ᶠ G in l', G ∈ Cset :=
          (inf_le_right : l' ≤ Filter.principal Cset) (Filter.mem_principal_self Cset)
        have hl'_F : Filter.Tendsto id l' (𝓝 F) := by
          rcases (F : Set E).eq_empty_or_nonempty with hemp | ⟨x, hxF⟩
          · have hF_bot : F = (⊥ : TopologicalSpace.ChabautyCloseds E) :=
              SetLike.coe_injective hemp
            subst hF_bot
            exact TopologicalSpace.ChabautyCloseds.tendsto_bot_iff_tendsto_upperFell.mpr hl'_uF
          · have hF_sing_set : (F : Set E) = {x} :=
              Set.Subset.antisymm (fun y hyF ↦ Set.mem_singleton_iff.mpr (hF01 hyF hxF))
                (Set.singleton_subset_iff.mpr hxF)
            have hF_sing : F = TopologicalSpace.ChabautyCloseds.singleton x :=
              SetLike.coe_injective hF_sing_set
            subst hF_sing
            refine TopologicalSpace.ChabautyCloseds.tendsto_singleton_of_tendsto_upperFell hK
              hl'_uF ?_ ?_
            · filter_upwards [hl'_C] with G hGC
              exact hGC.2.1
            · filter_upwards [hl'_C] with G hGC
              exact hGC.2.2
        exact ClusterPt.mem_closure (Filter.NeBot.mono ‹l'.NeBot› (le_inf hl'_F
          (Filter.le_principal_iff.mpr hl'_C)))
      · right
        exact hF01
    have hstep2 : Filter.limsup (fun α ↦ (P α Cset : ℝ)) l ≤ (P₀ cl_uF_C : ℝ) := by
      have hsub_uF : Cset ⊆ cl_uF_C :=
        @subset_closure (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E) Cset
      have hclosed_uF : IsClosed[TopologicalSpace.ChabautyCloseds.upperFellTopology E] cl_uF_C :=
        @isClosed_closure (TopologicalSpace.ChabautyCloseds E)
          (TopologicalSpace.ChabautyCloseds.upperFellTopology E) Cset
      exact (Filter.limsup_le_limsup
        (Filter.Eventually.of_forall fun α ↦ prob_mono_real_fell (P α) hsub_uF)
        (prob_apply_isCoboundedUnder_le_fell P l Cset)
        (prob_apply_isBoundedUnder_le_fell P l cl_uF_C)).trans
        ((tendstoWeaklyUpperFell_iff_forall_isClosed_upperFell P l P₀).mp hconv cl_uF_C hclosed_uF)
    have hFsub_meas : MeasurableSet[borel _] Fsub := by
      let _ : MeasurableSpace (TopologicalSpace.ChabautyCloseds E) := borel _
      have _ : OpensMeasurableSpace (TopologicalSpace.ChabautyCloseds E) := ⟨fun _ h ↦ h⟩
      exact TopologicalSpace.ChabautyCloseds.isClosed_subsingleton.measurableSet
    have hstep3 : (P₀ cl_uF_C : ℝ) ≤ (P₀ Fclosed : ℝ) := by
      have h1 : (P₀ cl_uF_C : ℝ) ≤ (P₀ cl_F_C : ℝ) + (P₀ Fsubᶜ : ℝ) :=
        (prob_mono_real_fell P₀ hkey).trans (prob_union_le_real_fell P₀ cl_F_C Fsubᶜ)
      have h2 : (P₀ Fsubᶜ : ℝ) = 0 := by
        rw [prob_compl_real_fell P₀ hFsub_meas, hsub, NNReal.coe_one, sub_self]
      have h3 : cl_F_C ⊆ Fclosed := hFclosed.closure_subset_iff.mpr Set.inter_subset_left
      have h4 : (P₀ cl_F_C : ℝ) ≤ (P₀ Fclosed : ℝ) := prob_mono_real_fell P₀ h3
      linarith
    linarith

end FellReversal

end

end Papers.arxiv_2403_18798
