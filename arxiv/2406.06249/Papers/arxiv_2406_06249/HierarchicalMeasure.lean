module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v2, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Papers.arxiv_2406_06249.TopDown

import Mathlib.Probability.BorelCantelli
import TauCeti.Probability.Independence.Map

/-!
# Bernoulli and Hierarchical Measures on Dyadic Cubes

This module constructs the inhomogeneous Bernoulli measure `bernoulliHierMeasure rho` and the
hierarchical measure `hierMeasure rho` on `Set (HierCube d)` as the pushforward under `maxBlocks`,
proves existence and uniqueness from finite-inclusion cylinder probabilities, establishes that
`hierMeasure rho` is the unique solution to the top-down equations whenever `rho` is summable along
ancestor rays, and proves collapse to `Measure.dirac ∅` (which fails the top-down equations) when
ancestor summability fails.

## Main declarations

* `Papers.arxiv_2406_06249.bernoulliHierMeasure`,
  `Papers.arxiv_2406_06249.bernoulliHierMeasure_subset_finset_inter_disjoint`,
  `Papers.arxiv_2406_06249.bernoulliHierMeasure_disjoint`,
  `Papers.arxiv_2406_06249.bernoulliHierMeasure_mem_singleton`: inhomogeneous Bernoulli product
  measure on cube configurations.
* `Papers.arxiv_2406_06249.hierMeasure`,
  `Papers.arxiv_2406_06249.hierMeasure_ae_isNonOverlap`,
  `Papers.arxiv_2406_06249.hierMeasure_subset_finset`,
  `Papers.arxiv_2406_06249.hierMeasure_existsUnique`: construction, cylinder law, and uniqueness
  of the hierarchical measure.
* `Papers.arxiv_2406_06249.isTopDownMeasure_hierMeasure`,
  `Papers.arxiv_2406_06249.hierMeasure_disjoint_blocksAboveSet`,
  `Papers.arxiv_2406_06249.eq_hierMeasure_of_isTopDownMeasure`,
  `Papers.arxiv_2406_06249.isTopDownMeasure_iff_eq_hierMeasure`,
  `Papers.arxiv_2406_06249.existsUnique_isTopDownMeasure`: equivalence and uniqueness of
  top-down solutions under ancestor summability.
* `Papers.arxiv_2406_06249.hierMeasure_eq_dirac_empty_of_not_summable`,
  `Papers.arxiv_2406_06249.not_isTopDownMeasure_dirac_empty`,
  `Papers.arxiv_2406_06249.not_isTopDownMeasure_hierMeasure_of_not_summable`: collapse of the
  hierarchical measure when ancestor summability fails.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Section 3.1 (`\label{lem:hierarchical}`,
`\eqref{eq:hiero-subsets}`, and the non-summable collapse remark).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

section BernoulliAndHierarchical

private lemma unitInterval_toNNReal_eq_zero_iff (x : unitInterval) : toNNReal x = 0 ↔ x = 0 :=
  ⟨fun h ↦ by ext; simpa [unitInterval.coe_toNNReal] using congrArg ((↑) : ℝ≥0 → ℝ) h,
    fun h ↦ by simp [h]⟩

/-- The inhomogeneous Bernoulli measure on `Set (HierCube d)` with marginal probabilities `rho`. -/
noncomputable def bernoulliHierMeasure {d : ℕ} (rho : HierCube d → unitInterval) :
    Measure (Set (HierCube d)) :=
  (bernoulliProdMeasure rho).map (trueSetMeasurableEquiv (HierCube d))

/-- Definitional expansion of `bernoulliHierMeasure`. -/
theorem bernoulliHierMeasure_def {d : ℕ} (rho : HierCube d → unitInterval) :
    bernoulliHierMeasure rho =
      (bernoulliProdMeasure rho).map (trueSetMeasurableEquiv (HierCube d)) := by
  rw [bernoulliHierMeasure]

/-- `bernoulliHierMeasure rho` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliHierMeasure {d : ℕ} (rho : HierCube d → unitInterval) :
    IsProbabilityMeasure (bernoulliHierMeasure rho) := by
  rw [bernoulliHierMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (trueSetMeasurableEquiv (HierCube d)).measurable.aemeasurable).2 inferInstance

/-- Factorization of two-sided cylinders `{ω | ↑ℬ ⊆ ω ∧ Disjoint ω T}` under
`bernoulliHierMeasure rho` whenever `Disjoint ↑ℬ T`. -/
theorem bernoulliHierMeasure_subset_finset_inter_disjoint {d : ℕ}
    (rho : HierCube d → unitInterval) (ℬ : Finset (HierCube d)) {T : Set (HierCube d)}
    (hdisj : Disjoint (ℬ : Set (HierCube d)) T) :
    bernoulliHierMeasure rho {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω T} =
      (∏ B ∈ ℬ, (toNNReal (rho B) : ℝ≥0∞)) *
        ∏' B : T, (toNNReal (σ (rho B.1)) : ℝ≥0∞) := by
  classical
  let t : HierCube d → Set Bool := fun B ↦ if B ∈ ℬ then {true} else {false}
  have hpre : (trueSetMeasurableEquiv (HierCube d)) ⁻¹'
      {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω T} =
      ((ℬ : Set (HierCube d)) ∪ T).pi t := by
    ext x; simp only [Set.mem_preimage, Set.mem_ofPred_eq, trueSetMeasurableEquiv_apply,
      Set.subset_def, Finset.mem_coe, Set.disjoint_left, Set.mem_pi, Set.mem_union, t]
    constructor
    · rintro ⟨h1, h2⟩ B (hB | hT)
      · simp [hB, h1 B hB]
      · simp [Finset.mem_coe.not.1 (Set.disjoint_right.1 hdisj hT),
          Bool.eq_false_iff.2 fun ht ↦ h2 ht hT]
    · intro h; refine ⟨fun B hB ↦ by simpa [hB] using h B (Or.inl hB), fun B hBx hBT ↦ ?_⟩
      have hBnot : B ∉ ℬ := Finset.mem_coe.not.1 (Set.disjoint_right.1 hdisj hBT)
      have hfalse := h B (Or.inr hBT)
      simp only [hBnot, ↓reduceIte, Set.mem_singleton_iff] at hfalse
      exact Bool.false_ne_true (hfalse.symm.trans hBx)
  have hm_ev : MeasurableSet {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω T} :=
    (measurableSet_subset_finset ℬ).inter (measurableSet_disjoint_of_countable T T.to_countable)
  rw [bernoulliHierMeasure_def, Measure.map_apply (trueSetMeasurableEquiv _).measurable hm_ev,
    hpre, bernoulliProdMeasure_def,
    Measure.infinitePi_pi_of_countable _ (Set.to_countable _) (fun _ _ ↦ MeasurableSet.of_discrete),
    ennreal_tprod_union_of_disjoint (φ := fun B ↦ (bernoulliMeasure true false (rho B)) (t B))
      (fun _ ↦ prob_le_one) hdisj]
  congr 1
  · rw [Finset.tprod_subtype' ℬ (fun B ↦ (bernoulliMeasure true false (rho B)) (t B))]
    exact Finset.prod_congr rfl fun B hB ↦ by simp [t, hB]
  · exact tprod_congr fun B ↦ by
      simp [t, Finset.mem_coe.not.1 (Set.disjoint_right.1 hdisj B.2)]

/-- Disjointness probability under `bernoulliHierMeasure rho` for any `T : Set (HierCube d)`. -/
theorem bernoulliHierMeasure_disjoint {d : ℕ} (rho : HierCube d → unitInterval)
    (T : Set (HierCube d)) :
    bernoulliHierMeasure rho {ω | Disjoint ω T} = ∏' B : T, (toNNReal (σ (rho B.1)) : ℝ≥0∞) := by
  simpa using bernoulliHierMeasure_subset_finset_inter_disjoint rho ∅ (by simp)

/-- Single-block marginal probability under `bernoulliHierMeasure rho`. -/
theorem bernoulliHierMeasure_mem_singleton {d : ℕ}
    (rho : HierCube d → unitInterval) (B : HierCube d) :
    bernoulliHierMeasure rho {ω | B ∈ ω} = (toNNReal (rho B) : ℝ≥0∞) := by
  simpa using bernoulliHierMeasure_subset_finset_inter_disjoint rho {B}
    (by simp : Disjoint (({B} : Finset (HierCube d)) : Set (HierCube d)) ∅)

private lemma bernoulliHierMeasure_mem_inter_sdiff_singleton {d : ℕ}
    (rho : HierCube d → unitInterval) (B : HierCube d)
    {E : Set (Set (HierCube d))} (hE : MeasurableSet E) :
    bernoulliHierMeasure rho {ω | B ∈ ω ∧ ω \ {B} ∈ E} =
      (toNNReal (rho B) : ℝ≥0∞) * bernoulliHierMeasure rho {ω | ω \ {B} ∈ E} := by
  classical
  let U : Set (HierCube d) := {B}; let V : Set (HierCube d) := Uᶜ
  let X : Set (HierCube d) → Bool := fun ω ↦ if B ∈ ω then true else false
  let Y : Set (HierCube d) → Set (HierCube d) := fun ω ↦ ω \ {B}
  let fX : (U → Bool) → Bool := fun z ↦ z ⟨B, rfl⟩
  let fY : (V → Bool) → Set (HierCube d) := fun z ↦ {B' | ∃ h : B' ∈ V, z ⟨B', h⟩ = true}
  have hmfY : Measurable fY := Measurable.of_mem fun B' ↦ by
    by_cases hB' : B' = B
    · subst hB'; rw [show (fun z ↦ B' ∈ fY z) = fun _ ↦ False by ext z; simp [fY, V, U]]
      exact measurable_const
    · rw [show (fun z ↦ B' ∈ fY z) = fun z ↦ z ⟨B', hB'⟩ = true by ext z; simp [fY, V, U, hB']]
      exact (Measurable.of_discrete (f := (· = true))).comp (measurable_pi_apply _)
  have hind_comp : IndepFun (X ∘ trueSetMeasurableEquiv (HierCube d))
      (Y ∘ trueSetMeasurableEquiv (HierCube d)) (bernoulliProdMeasure rho) := by
    rw [show (X ∘ trueSetMeasurableEquiv (HierCube d)) = fX ∘ U.domRestrict by
        ext ω; cases h : ω B <;> simp [X, fX, U, trueSetMeasurableEquiv_apply, h],
      show (Y ∘ trueSetMeasurableEquiv (HierCube d)) = fY ∘ V.domRestrict by
        ext ω B'; simp [Y, fY, V, U, trueSetMeasurableEquiv_apply, and_comm]]
    exact (indepFun_domRestrict_bernoulliProdMeasure rho
      (disjoint_compl_right : Disjoint U Uᶜ)).comp (measurable_pi_apply _) hmfY
  have hind_hier : IndepFun X Y (bernoulliHierMeasure rho) := by
    rw [bernoulliHierMeasure_def]
    exact (indepFun_map_iff_comp (trueSetMeasurableEquiv _).measurable.aemeasurable
      (Measurable.ite (measurableSet_mem B) measurable_const measurable_const).aemeasurable
      (measurable_sdiff_singleton B).aemeasurable).2 hind_comp
  have hm := hind_hier.measure_inter_preimage_eq_mul {true} E MeasurableSet.of_discrete hE
  rwa [show X ⁻¹' {true} ∩ Y ⁻¹' E = {ω | B ∈ ω ∧ ω \ {B} ∈ E} by ext ω; simp [X, Y],
    show X ⁻¹' {true} = {ω | B ∈ ω} by ext ω; simp [X], bernoulliHierMeasure_mem_singleton] at hm

/-- The hierarchical measure `hierMeasure rho` on `Set (HierCube d)`, constructed as the
pushforward of `bernoulliHierMeasure rho` under `maxBlocks`. -/
noncomputable def hierMeasure {d : ℕ} [NeZero d] (rho : HierCube d → unitInterval) :
    Measure (Set (HierCube d)) := (bernoulliHierMeasure rho).map maxBlocks

/-- Definitional expansion of `hierMeasure`. -/
theorem hierMeasure_def {d : ℕ} [NeZero d] (rho : HierCube d → unitInterval) :
    hierMeasure rho = (bernoulliHierMeasure rho).map maxBlocks := by rw [hierMeasure]

/-- `hierMeasure rho` is a probability measure. -/
instance instIsProbabilityMeasureHierMeasure {d : ℕ} [NeZero d]
    (rho : HierCube d → unitInterval) : IsProbabilityMeasure (hierMeasure rho) := by
  rw [hierMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_maxBlocks.aemeasurable).2 inferInstance

/-- `hierMeasure rho` is supported on non-overlapping configurations. -/
theorem hierMeasure_ae_isNonOverlap {d : ℕ} [NeZero d] (rho : HierCube d → unitInterval) :
    hierMeasure rho {ω | IsNonOverlap ω} = 1 := by
  rw [hierMeasure_def, Measure.map_apply measurable_maxBlocks (measurableSet_isNonOverlap d),
    show maxBlocks ⁻¹' {ω : Set (HierCube d) | IsNonOverlap ω} = Set.univ by
      ext ω; simp [isNonOverlap_maxBlocks], measure_univ]

/-- Finite-inclusion cylinder formula for `hierMeasure rho`. -/
theorem hierMeasure_subset_finset {d : ℕ} [NeZero d] (rho : HierCube d → unitInterval)
    (ℬ : Finset (HierCube d)) :
    hierMeasure rho {ω | (ℬ : Set (HierCube d)) ⊆ ω} =
      if IsNonOverlap (ℬ : Set (HierCube d)) then
        (∏ B ∈ ℬ, (toNNReal (rho B) : ℝ≥0∞)) *
          ∏' B' : blocksStrictAboveSet (ℬ : Set (HierCube d)),
            (toNNReal (σ (rho B'.1)) : ℝ≥0∞)
      else 0 := by
  rw [hierMeasure_def, Measure.map_apply measurable_maxBlocks (measurableSet_subset_finset ℬ),
    show maxBlocks ⁻¹' {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω} =
      {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (blocksStrictAboveSet (ℬ : Set _))} by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_def, mem_maxBlocks,
        Set.disjoint_left, mem_blocksStrictAboveSet]
      refine ⟨fun h ↦ ⟨fun B hB ↦ (h B hB).1, fun C hCω ⟨B, hB, hBC⟩ ↦
        hBC.ne' ((h B hB).2 C hCω hBC.le)⟩, fun ⟨h1, h2⟩ B hB ↦ ⟨h1 B hB, fun C hCω hBC ↦ ?_⟩⟩
      by_contra hne; exact h2 hCω ⟨B, hB, lt_of_le_of_ne hBC (Ne.symm hne)⟩]
  split_ifs with hno
  · exact bernoulliHierMeasure_subset_finset_inter_disjoint rho ℬ
      (isNonOverlap_iff_disjoint_blocksStrictAboveSet.1 hno)
  · rw [show {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω ∧
        Disjoint ω (blocksStrictAboveSet (ℬ : Set (HierCube d)))} = ∅ by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact fun hsub hd ↦
        hno (isNonOverlap_iff_disjoint_blocksStrictAboveSet.2 (hd.mono_left hsub)),
      measure_empty]

/-- Existence and uniqueness of `hierMeasure rho` from its finite-inclusion cylinder law. -/
theorem hierMeasure_existsUnique {d : ℕ} [NeZero d] (rho : HierCube d → unitInterval) :
    ∃! P : Measure (Set (HierCube d)), IsProbabilityMeasure P ∧ ∀ ℬ : Finset (HierCube d),
      P {ω | (ℬ : Set (HierCube d)) ⊆ ω} = if IsNonOverlap (ℬ : Set (HierCube d)) then
        (∏ B ∈ ℬ, (toNNReal (rho B) : ℝ≥0∞)) *
          ∏' B' : blocksStrictAboveSet (ℬ : Set (HierCube d)), (toNNReal (σ (rho B'.1)) : ℝ≥0∞)
      else 0 := by
  refine ⟨hierMeasure rho, ⟨instIsProbabilityMeasureHierMeasure rho,
    hierMeasure_subset_finset rho⟩, fun P ⟨hprob, hP⟩ ↦ ?_⟩
  have := hprob
  exact measure_ext_of_subset_finset fun ℬ ↦ (hP ℬ).trans (hierMeasure_subset_finset rho ℬ).symm

/-- When `rho` is summable along all ancestor rays, `hierMeasure rho` satisfies the top-down
equations. -/
theorem isTopDownMeasure_hierMeasure {d : ℕ} [NeZero d] {rho : HierCube d → unitInterval}
    (hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ))) :
    IsTopDownMeasure rho (hierMeasure rho) := by
  rw [isTopDownMeasure_def]
  refine ⟨instIsProbabilityMeasureHierMeasure rho, fun B A hA ↦ ?_⟩
  have hm_lhs : MeasurableSet {ω : Set (HierCube d) | B ∈ ω ∧ ω \ blocksBelow B ∈ A} :=
    (measurableSet_mem B).inter (hA.preimage (measurable_sdiff_blocksBelow B))
  have hm_rhs : MeasurableSet
      {ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A} :=
    (measurableSet_disjoint_blocksStrictAbove B).inter
      (hA.preimage (measurable_sdiff_blocksBelow B))
  rw [hierMeasure_def, Measure.map_apply measurable_maxBlocks hm_lhs,
    Measure.map_apply measurable_maxBlocks hm_rhs]
  let E : Set (Set (HierCube d)) :=
    {S | Disjoint S (blocksStrictAbove B) ∧ maxBlocks S \ blocksBelow B ∈ A}
  have hmE : MeasurableSet E := (measurableSet_disjoint_blocksStrictAbove B).inter
    (hA.preimage ((measurable_sdiff_blocksBelow B).comp measurable_maxBlocks))
  rw [show maxBlocks ⁻¹' {ω : Set (HierCube d) | B ∈ ω ∧ ω \ blocksBelow B ∈ A} =
      {ω | B ∈ ω ∧ ω \ {B} ∈ E} by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, E]; constructor
      · rintro ⟨hBmax, hAω⟩; rw [mem_maxBlocks] at hBmax
        refine ⟨hBmax.1, Set.disjoint_left.2 fun C hCdiff hCA ↦ (mem_blocksStrictAbove.1 hCA).ne'
            (hBmax.2 C hCdiff.1 (mem_blocksStrictAbove.1 hCA).le), ?_⟩
        rwa [maxBlocks_sdiff_singleton_sdiff_blocksBelow]
      · rintro ⟨hBω, hd, hAω⟩; rw [maxBlocks_sdiff_singleton_sdiff_blocksBelow] at hAω
        refine ⟨mem_maxBlocks.2 ⟨hBω, fun C hCω hBC ↦ ?_⟩, hAω⟩
        by_contra hne
        exact Set.disjoint_left.1 hd ⟨hCω, fun h ↦ hne h⟩
          (mem_blocksStrictAbove.2 (lt_of_le_of_ne hBC (Ne.symm hne))),
    bernoulliHierMeasure_mem_inter_sdiff_singleton rho B hmE,
    show {ω : Set (HierCube d) | ω \ {B} ∈ E} =
      {ω | Disjoint ω (blocksStrictAbove B) ∧ maxBlocks ω \ blocksBelow B ∈ A} by
      ext ω; simp only [Set.mem_ofPred_eq, E, maxBlocks_sdiff_singleton_sdiff_blocksBelow]
      exact and_congr_left fun _ ↦ ⟨fun hd ↦ Set.disjoint_left.2 fun C hCω hCA ↦
        Set.disjoint_left.1 hd ⟨hCω, fun hCB ↦ (mem_blocksStrictAbove.1 (hCB ▸ hCA)).ne rfl⟩ hCA,
        fun hd ↦ hd.mono_left Set.sdiff_subset⟩]; congr 1
  have hinf_null : bernoulliHierMeasure rho {ω | (ω ∩ blocksStrictAbove B).Infinite} = 0 := by
    let s : blocksStrictAbove B → Set (Set (HierCube d)) := fun B' ↦ {ω | B'.1 ∈ ω}
    let f : blocksStrictAbove B → blocksAbove B :=
      fun B' ↦ ⟨B'.1, mem_blocksAbove.2 (mem_blocksStrictAbove.1 B'.2).le⟩
    have hinj : Function.Injective f := fun a b h ↦
      Subtype.ext (by simpa [f] using congrArg Subtype.val h)
    have hsum_top : (∑' B' : blocksStrictAbove B, bernoulliHierMeasure rho (s B')) ≠ ∞ := by
      simp_rw [show ∀ B' : blocksStrictAbove B,
          bernoulliHierMeasure rho (s B') = ENNReal.ofReal (rho B'.1 : ℝ) from fun B' ↦ by
        simp [s, bernoulliHierMeasure_mem_singleton, ← unitInterval.coe_toNNReal]]
      exact ((hrho B).comp_injective hinj).tsum_ofReal_ne_top
    have hae := ae_finite_setOfPred_mem hsum_top; rw [ae_iff] at hae
    refine measure_mono_null (show {ω : Set (HierCube d) | (ω ∩ blocksStrictAbove B).Infinite} ⊆
        {a | ¬{i | a ∈ s i}.Finite} from fun ω hω hfin ↦ hω ?_) hae
    rw [show ω ∩ blocksStrictAbove B = Subtype.val '' {B' : blocksStrictAbove B | ω ∈ s B'} by
      ext C; simp [s, and_comm]]
    exact hfin.image Subtype.val
  exact measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ by
    rw [Set.mem_symmDiff] at hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq,
      disjoint_maxBlocks_blocksStrictAbove_iff] at hω; tauto) hinf_null)).symm

/-- Ancestor void probability formula for `hierMeasure rho` when `rho` is summable along rays. -/
theorem hierMeasure_disjoint_blocksAboveSet {d : ℕ} [NeZero d] {rho : HierCube d → unitInterval}
    (hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ)))
    (ℬ : Finset (HierCube d)) :
    hierMeasure rho {ω | Disjoint ω (blocksAboveSet (ℬ : Set (HierCube d)))} =
      ∏' B' : blocksAboveSet (ℬ : Set (HierCube d)), (toNNReal (σ (rho B'.1)) : ℝ≥0∞) :=
  (isTopDownMeasure_hierMeasure hrho).measure_disjoint_blocksAboveSet ℬ

/-- Uniqueness of solutions to the top-down equations: every `P` satisfying `IsTopDownMeasure rho P`
coincides with `hierMeasure rho`. -/
theorem eq_hierMeasure_of_isTopDownMeasure {d : ℕ} [NeZero d] {rho : HierCube d → unitInterval}
    {P : Measure (Set (HierCube d))} (hP : IsTopDownMeasure rho P) :
    P = hierMeasure rho := by
  classical
  have := hP.isProbabilityMeasure
  have hind : ∀ (ℬ 𝒞 : Finset (HierCube d)), IsNonOverlap (ℬ : Set (HierCube d)) →
      Disjoint (𝒞 : Set (HierCube d)) (blocksBelowSet (ℬ : Set (HierCube d))) →
      P {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧
          Disjoint ω (blocksStrictAboveSet (𝒞 : Set (HierCube d)))} =
        (∏ B ∈ ℬ, (toNNReal (rho B) : ℝ≥0∞)) *
          P {ω | Disjoint ω (blocksStrictAboveSet ((ℬ ∪ 𝒞 : Finset _) : Set (HierCube d)))} := by
    intro ℬ; induction ℬ using Finset.induction with
    | empty => intro 𝒞 _ _; simp [blocksStrictAboveSet_def]
    | @insert B ℬ hB ih =>
      intro 𝒞 hno hdisj
      rw [Finset.coe_insert, isNonOverlap_insert_of_notMem (by exact_mod_cast hB)] at hno
      have hdisj_C_B : Disjoint (𝒞 : Set (HierCube d)) (blocksBelow B) :=
        hdisj.mono_right fun C hC ↦
          mem_blocksBelowSet.2 ⟨B, Finset.mem_insert_self B ℬ, mem_blocksBelow.1 hC⟩
      have hdisj_SA_B : Disjoint (blocksStrictAboveSet (𝒞 : Set (HierCube d))) (blocksBelow B) :=
        Set.disjoint_left.2 fun X hX hXB ↦ by
          obtain ⟨C, hC, hCX⟩ := mem_blocksStrictAboveSet.1 hX
          exact Set.disjoint_left.1 hdisj_C_B hC
            (mem_blocksBelow.2 (hCX.le.trans (mem_blocksBelow.1 hXB)))
      have hdisj_ℬ_B : Disjoint (ℬ : Set (HierCube d)) (blocksBelow B) :=
        Set.disjoint_left.2 fun B' hB' hB'B ↦ Set.disjoint_left.1 hno.2 hB'
          (mem_intersectBlocks.2 fun hd ↦ B'.toSet_nonempty.ne_empty
            (hd.eq_bot_of_le (le_iff_toSet_subset.1 (mem_blocksBelow.1 hB'B))))
      have hdisj_next : Disjoint ((insert B 𝒞 : Finset (HierCube d)) : Set (HierCube d))
          (blocksBelowSet (ℬ : Set (HierCube d))) := Set.disjoint_left.2 fun X hX hXℬ ↦ by
        obtain ⟨B', hB'ℬ, hXB'⟩ := mem_blocksBelowSet.1 hXℬ
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hX) with rfl | hX𝒞
        · exact Set.disjoint_left.1 hno.2 hB'ℬ (mem_intersectBlocks.2 fun hd ↦
            X.toSet_nonempty.ne_empty (hd.symm.eq_bot_of_le (le_iff_toSet_subset.1 hXB')))
        · exact Set.disjoint_left.1 hdisj hX𝒞
            (mem_blocksBelowSet.2 ⟨B', Finset.mem_insert_of_mem hB'ℬ, hXB'⟩)
      let A : Set (Set (HierCube d)) :=
        {S | (ℬ : Set (HierCube d)) ⊆ S ∧ Disjoint S (blocksStrictAboveSet (𝒞 : Set (HierCube d)))}
      have hA : MeasurableSet A :=
        (measurableSet_subset_finset ℬ).inter (measurableSet_disjoint_blocksStrictAboveSet _)
      rw [show {ω : Set (HierCube d) | ((insert B ℬ : Finset _) : Set _) ⊆ ω ∧
          Disjoint ω (blocksStrictAboveSet (𝒞 : Set _))} = {ω | B ∈ ω ∧ ω \ blocksBelow B ∈ A} by
          ext ω; simp only [Finset.coe_insert, Set.insert_subset_iff, Set.mem_ofPred_eq, A]
          exact ⟨fun ⟨⟨hBω, hℬsub⟩, hd⟩ ↦ ⟨hBω, fun B' hB' ↦ ⟨hℬsub hB', fun hB'B ↦
              Set.disjoint_left.1 hdisj_ℬ_B hB' hB'B⟩, hd.mono_left Set.sdiff_subset⟩,
            fun ⟨hBω, hℬsub, hd⟩ ↦ ⟨⟨hBω, hℬsub.trans Set.sdiff_subset⟩,
              Set.disjoint_left.2 fun X hXω hX𝒞 ↦ Set.disjoint_left.1 hd
                ⟨hXω, fun hXB ↦ Set.disjoint_left.1 hdisj_SA_B hX𝒞 hXB⟩ hX𝒞⟩⟩,
        hP.topDown B hA,
        show {ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A} =
          {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω
            (blocksStrictAboveSet ((insert B 𝒞 : Finset _) : Set _))} by
          ext ω; simp only [Set.mem_ofPred_eq, A, Finset.coe_insert]; constructor
          · rintro ⟨hdB, hℬsub, hd𝒞⟩
            refine ⟨hℬsub.trans Set.sdiff_subset, Set.disjoint_left.2 fun X hXω hXins ↦ ?_⟩
            obtain ⟨C, hC, hCX⟩ := mem_blocksStrictAboveSet.1 hXins
            rcases Set.mem_insert_iff.1 hC with rfl | hC𝒞
            · exact Set.disjoint_left.1 hdB hXω (mem_blocksStrictAbove.2 hCX)
            · exact Set.disjoint_left.1 hd𝒞 ⟨hXω, fun hXB ↦
                Set.disjoint_left.1 hdisj_SA_B (mem_blocksStrictAboveSet.2 ⟨C, hC𝒞, hCX⟩) hXB⟩
                (mem_blocksStrictAboveSet.2 ⟨C, hC𝒞, hCX⟩)
          · rintro ⟨hℬsub, hdins⟩
            refine ⟨Set.disjoint_left.2 fun X hXω hXB ↦ Set.disjoint_left.1 hdins hXω
                (mem_blocksStrictAboveSet.2 ⟨B, Set.mem_insert _ _, mem_blocksStrictAbove.1 hXB⟩),
              fun B' hB' ↦ ⟨hℬsub hB', fun hB'B ↦ Set.disjoint_left.1 hdisj_ℬ_B hB' hB'B⟩,
              Set.disjoint_left.2 fun X hXdiff hX𝒞 ↦ by
                obtain ⟨C, hC𝒞, hCX⟩ := mem_blocksStrictAboveSet.1 hX𝒞
                exact Set.disjoint_left.1 hdins hXdiff.1
                  (mem_blocksStrictAboveSet.2 ⟨C, Set.mem_insert_of_mem _ hC𝒞, hCX⟩)⟩,
        ih (insert B 𝒞) hno.1 hdisj_next, ← mul_assoc, Finset.prod_insert hB,
        show ℬ ∪ insert B 𝒞 = insert B ℬ ∪ 𝒞 by ext C; simp]
  refine measure_ext_of_subset_finset fun ℬ ↦ ?_; rw [hierMeasure_subset_finset]
  split_ifs with hno
  · have hind0 := hind ℬ ∅ hno (by rw [Finset.coe_empty]; exact empty_disjoint _)
    have heq_sa : blocksStrictAboveSet (ℬ : Set (HierCube d)) =
        blocksAboveSet ((ℬ.image HierCube.parent : Finset (HierCube d)) : Set (HierCube d)) := by
      ext C; simp only [mem_blocksStrictAboveSet, mem_blocksAboveSet,
        Finset.mem_coe, Finset.mem_image]
      exact ⟨fun ⟨B, hB, hBC⟩ ↦ ⟨B.parent, ⟨B, hB, rfl⟩, HierCube.parent_le_of_lt hBC⟩,
        fun ⟨_, ⟨B, hB, rfl⟩, hPC⟩ ↦ ⟨B, hB, lt_of_lt_of_le B.lt_parent hPC⟩⟩
    rw [show {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω ∧
          Disjoint ω (blocksStrictAboveSet ((∅ : Finset (HierCube d)) : Set (HierCube d)))} =
          {ω | (ℬ : Set (HierCube d)) ⊆ ω} by ext ω; simp [blocksStrictAboveSet_def],
      Finset.union_empty, heq_sa,
      hP.measure_disjoint_blocksAboveSet (ℬ.image HierCube.parent)] at hind0
    rw [hind0, tprod_congr_set_coe (fun B ↦ (toNNReal (σ (rho B)) : ℝ≥0∞)) heq_sa.symm]
  · exact measure_mono_null (show {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω} ⊆
      {ω | ¬IsNonOverlap ω} from fun ω hω hnoω ↦ hno (isNonOverlap_subset hω hnoω)) (by
        rw [show {ω : Set (HierCube d) | ¬IsNonOverlap ω} = {ω | IsNonOverlap ω}ᶜ from rfl,
          measure_compl (measurableSet_isNonOverlap d) (measure_ne_top P _),
          measure_univ, hP.ae_isNonOverlap, tsub_self])

/-- Under ancestor summability of `rho`, a measure satisfies the top-down equations if and only if
it coincides with `hierMeasure rho`. -/
theorem isTopDownMeasure_iff_eq_hierMeasure {d : ℕ} [NeZero d]
    {rho : HierCube d → unitInterval}
    (hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ)))
    {P : Measure (Set (HierCube d))} :
    IsTopDownMeasure rho P ↔ P = hierMeasure rho :=
  ⟨eq_hierMeasure_of_isTopDownMeasure, fun h ↦ h ▸ isTopDownMeasure_hierMeasure hrho⟩

/-- Under ancestor summability of `rho`, there is a unique solution to the top-down equations. -/
theorem existsUnique_isTopDownMeasure {d : ℕ} [NeZero d] {rho : HierCube d → unitInterval}
    (hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ))) :
    ∃! P : Measure (Set (HierCube d)), IsTopDownMeasure rho P :=
  ⟨hierMeasure rho, isTopDownMeasure_hierMeasure hrho,
    fun _ hP ↦ eq_hierMeasure_of_isTopDownMeasure hP⟩

/-- When ancestor summability fails at any cube `B`, `hierMeasure rho` collapses to
`Measure.dirac ∅`. -/
theorem hierMeasure_eq_dirac_empty_of_not_summable {d : ℕ} [NeZero d]
    {rho : HierCube d → unitInterval} {B : HierCube d}
    (hns : ¬Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ))) :
    hierMeasure rho = Measure.dirac ∅ := by
  have hae_empty : ∀ᵐ ω ∂(bernoulliHierMeasure rho), maxBlocks ω = ∅ := by
    rw [ae_iff]
    have hsub : {ω : Set (HierCube d) | ¬maxBlocks ω = ∅} ⊆
        ⋃ C : HierCube d, {ω | C ∈ maxBlocks ω} := fun ω hω ↦ by
      obtain ⟨C, hC⟩ := Set.nonempty_iff_ne_empty.2 hω; exact Set.mem_iUnion.2 ⟨C, hC⟩
    refine measure_mono_null hsub (measure_iUnion_null fun C ↦ ?_)
    have hnsC : ¬Summable (fun B' : blocksStrictAbove C ↦ (rho B'.1 : ℝ)) := fun hsum ↦ by
      have hsum_aboveC : Summable (fun B' : blocksAbove C ↦ (rho B'.1 : ℝ)) := by
        change Summable ((fun B' : HierCube d ↦ (rho B' : ℝ)) ∘ Subtype.val)
        rw [summable_subtype_iff_indicator,
          show blocksAbove C = {C} ∪ blocksStrictAbove C by ext D; simp [le_iff_eq_or_lt, eq_comm],
          Set.indicator_union_of_disjoint
            (Set.disjoint_singleton_left.2 fun h ↦ (mem_blocksStrictAbove.1 h).ne rfl)]
        exact (summable_subtype_iff_indicator.1
          ((Set.finite_singleton C).summable (fun B' : HierCube d ↦ (rho B' : ℝ)))).add
          (summable_subtype_iff_indicator.1 hsum)
      apply hns; change Summable ((fun B' : HierCube d ↦ (rho B' : ℝ)) ∘ Subtype.val)
      rw [summable_subtype_iff_indicator,
        show blocksAbove B = (blocksAbove B \ blocksAbove C) ∪ (blocksAbove B ∩ blocksAbove C) by
          ext D; simp only [mem_union, mem_sdiff, mem_inter_iff]; tauto,
        Set.indicator_union_of_disjoint
          (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)]
      exact (summable_subtype_iff_indicator.1
        ((blocksAbove_symmDiff_finite B C).summable (fun B' : HierCube d ↦ (rho B' : ℝ)))).add
        (summable_subtype_iff_indicator.1
          (hsum_aboveC.comp_injective (Set.inclusion_injective Set.inter_subset_right)))
    let e := blocksStrictAboveEquivNat C
    let s : ℕ → Set (Set (HierCube d)) := fun n ↦ {ω | (e.symm n : HierCube d) ∈ ω}
    have hsm : ∀ n, MeasurableSet (s n) := fun n ↦ measurableSet_mem _
    have hindep : iIndepSet s (bernoulliHierMeasure rho) :=
      (iIndepSet_iff_meas_biInter hsm).2 fun S ↦ by
        let g : ℕ → HierCube d := fun n ↦ (e.symm n : HierCube d)
        have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
        rw [show (⋂ n ∈ S, s n) = {ω | ((S.image g : Finset _) : Set _) ⊆ ω ∧ Disjoint ω ∅} by
            ext ω; simp [s, g, Set.subset_def],
          bernoulliHierMeasure_subset_finset_inter_disjoint rho (S.image g) (disjoint_empty _)]
        simp only [tprod_empty, mul_one, Finset.prod_image (fun x _ y _ h ↦ hg h)]
        exact Finset.prod_congr rfl fun n _ ↦ by
          have hs1 : s n = {ω : Set (HierCube d) | g n ∈ ω} := rfl
          rw [hs1, bernoulliHierMeasure_mem_singleton]
    have hdiv : (∑' n : ℕ, bernoulliHierMeasure rho (s n)) = ∞ := by
      simp_rw [show ∀ n : ℕ, bernoulliHierMeasure rho (s n) =
        (toNNReal (rho (e.symm n : HierCube d)) : ℝ≥0∞) from fun n ↦
        bernoulliHierMeasure_mem_singleton rho _]
      by_contra hne
      have hreal : Summable (fun n : ℕ ↦ (rho (e.symm n : HierCube d) : ℝ)) := by
        simpa [unitInterval.coe_toNNReal] using
          NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hne)
      exact hnsC (e.symm.summable_iff.1 hreal)
    have hdisj_lim : Disjoint {ω : Set (HierCube d) | C ∈ maxBlocks ω}
        (Filter.limsup s Filter.atTop) := Set.disjoint_left.2 fun ω hCmax hlim ↦ by
      obtain ⟨n, _, hn⟩ := (Filter.frequently_atTop.1
        (Filter.mem_limsup_iff_frequently_mem.1 hlim)) 0
      have hC' : C < (e.symm n : HierCube d) := mem_blocksStrictAbove.1 (e.symm n).2
      exact hC'.ne' ((mem_maxBlocks.1 hCmax).2 _ hn hC'.le)
    have hp : bernoulliHierMeasure rho ({ω | C ∈ maxBlocks ω} ∪ Filter.limsup s Filter.atTop) ≤ 1 :=
      prob_le_one
    rw [measure_union hdisj_lim (MeasurableSet.measurableSet_limsup hsm),
      measure_limsup_eq_one hsm hindep hdiv] at hp
    exact le_antisymm ((ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1
      (by simpa [zero_add] using hp)) zero_le
  rw [hierMeasure_def, Measure.map_congr hae_empty, Measure.map_const, measure_univ, one_smul]

/-- `Measure.dirac ∅` never satisfies the top-down equations whenever some `rho B ≠ 0`. -/
theorem not_isTopDownMeasure_dirac_empty {d : ℕ} [NeZero d]
    {rho : HierCube d → unitInterval} (hne : ∃ B : HierCube d, rho B ≠ 0) :
    ¬IsTopDownMeasure rho (Measure.dirac ∅) := by
  intro hTD; obtain ⟨B, hB⟩ := hne; have htd := hTD.topDown B MeasurableSet.univ
  have hm1 : MeasurableSet
      {ω : Set (HierCube d) | B ∈ ω ∧ ω \ blocksBelow B ∈ (Set.univ : Set _)} :=
    (measurableSet_mem B).inter MeasurableSet.univ
  have hm2 : MeasurableSet {ω : Set (HierCube d) |
      Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ (Set.univ : Set _)} :=
    (measurableSet_disjoint_blocksStrictAbove B).inter MeasurableSet.univ
  rw [Measure.dirac_apply' _ hm1, Measure.dirac_apply' _ hm2,
    show ({ω : Set (HierCube d) | B ∈ ω ∧ ω \ blocksBelow B ∈ (Set.univ : Set _)}).indicator
      (1 : Set (HierCube d) → ℝ≥0∞) ∅ = 0 by simp,
    show ({ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B) ∧
      ω \ blocksBelow B ∈ (Set.univ : Set _)}).indicator
      (1 : Set (HierCube d) → ℝ≥0∞) ∅ = 1 by simp, mul_one] at htd
  exact hB ((unitInterval_toNNReal_eq_zero_iff (rho B)).1 (ENNReal.coe_eq_zero.1 htd.symm))

/-- When ancestor summability fails at any cube `B`, `hierMeasure rho` fails the top-down
equations. -/
theorem not_isTopDownMeasure_hierMeasure_of_not_summable {d : ℕ} [NeZero d]
    {rho : HierCube d → unitInterval} {B : HierCube d}
    (hns : ¬Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ))) :
    ¬IsTopDownMeasure rho (hierMeasure rho) :=
  fun hTD ↦ hns (hTD.summable_blocksAbove B)

end BernoulliAndHierarchical

end Papers.arxiv_2406_06249
