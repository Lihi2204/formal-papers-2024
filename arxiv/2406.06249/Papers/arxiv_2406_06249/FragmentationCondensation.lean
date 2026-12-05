module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabine Jansen, Jan Philipp Neumann,
   "Hierarchical Cubes: Gibbs Measures and Decay of Correlations", arXiv:2406.06249,
   https://arxiv.org/abs/2406.06249v1, DOI: https://doi.org/10.1007/s10955-024-03375-9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2406_06249.TruncatedGibbsConvergence

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Fragmentation, Condensation, and Weak Convergence on Hierarchical Cubes

This module formalizes the remaining phase-transition and finite-volume convergence results of
Section 2.2 and Section 3.2 under standard Lean axioms: the fragmentation set `fragBlocks z`
(`𝕍(z)`), Proposition `prop:fragmentation` and its homogeneous Corollary `cor:fragmentation-hom`,
the finite-volume Gibbs measures `finiteVolGibbsMeasure z Λ` (`P_Λ`),
Proposition `prop:condensation` along exhausting cube sequences, the `Measure.dirac ∅` remark under
condensation, and weak convergence of both truncated and finite-volume Gibbs measures on
the product topology.

## Main declarations

* `Papers.arxiv_2406_06249.fragBlocks`,
  `Papers.arxiv_2406_06249.not_satisfiesFragCond_iff_fragBlocks_nonempty`,
  `Papers.arxiv_2406_06249.fragBlocks_infinite_of_nonempty`: the infinite fragmentation set
  `𝕍(z)`.
* `Papers.arxiv_2406_06249.truncGibbsMeasure_exists_below_eq_mul`,
  `Papers.arxiv_2406_06249.tendsto_truncGibbsMeasure_fragBlocks`,
  `Papers.arxiv_2406_06249.fragmentation_of_not_satisfiesFragCond`,
  `Papers.arxiv_2406_06249.fragmentation_of_isHomogeneous`: subcube-event factorization,
  Proposition `prop:fragmentation`, and Corollary `cor:fragmentation-hom`.
* `Papers.arxiv_2406_06249.finiteVolGibbsMeasure`,
  `Papers.arxiv_2406_06249.isGibbsMeasure_finiteVolGibbsMeasure`,
  `Papers.arxiv_2406_06249.gibbsMeasures_restrictActivity`,
  `Papers.arxiv_2406_06249.condensation_of_not_satisfiesCondCond`,
  `Papers.arxiv_2406_06249.isGibbsMeasure_dirac_empty_iff`: finite-volume Gibbs measures,
  Proposition `prop:condensation`, and empty-configuration non-Gibbsianity under condensation.
* `Papers.arxiv_2406_06249.tendsto_finiteVolGibbsMeasure_subset_finset`,
  `Papers.arxiv_2406_06249.tendsto_integral_continuousMap_of_tendsto_subset_finset`,
  `Papers.arxiv_2406_06249.tendsto_truncGibbsMeasure_integral_continuousMap`,
  `Papers.arxiv_2406_06249.tendsto_finiteVolGibbsMeasure_integral_continuousMap`: weak
  convergence on `HierCube d → Bool` with the product topology.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v1`), Sections 2.2 (`\label{prop:fragmentation}`, and the
`dirac ∅` remark) and 3.2
(weak-convergence remarks and proofs of Propositions `\ref{prop:fragmentation}` and
`\ref{prop:condensation}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

section FragBlocks

variable {d : ℕ} [NeZero d]

/-- The fragmentation block set `𝕍(z)`: cubes `Λ` with infinite partition function whose bare
activity is summable over `finitePFBlocks z Λ`. -/
def fragBlocks (z : HierCube d → ℝ≥0) : Set (HierCube d) :=
  {Λ | partitionFn z Λ = ⊤ ∧ ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) < ⊤}

theorem fragBlocks_def (z : HierCube d → ℝ≥0) :
    fragBlocks z =
      {Λ | partitionFn z Λ = ⊤ ∧ ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) < ⊤} := by
  rw [fragBlocks]

@[simp, grind =] theorem mem_fragBlocks {z : HierCube d → ℝ≥0} {Λ : HierCube d} :
    Λ ∈ fragBlocks z ↔
      partitionFn z Λ = ⊤ ∧ ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) < ⊤ := Iff.rfl

/-- Product characterization of `fragBlocks z`. -/
theorem mem_fragBlocks_iff_tprod_lt_top {z : HierCube d → ℝ≥0} {Λ : HierCube d} :
    Λ ∈ fragBlocks z ↔
      partitionFn z Λ = ⊤ ∧ ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) < ⊤ := by
  rw [mem_fragBlocks]; refine and_congr_right fun htop ↦ ?_
  have heqv := partitionFn_eq_tprod_iff_of_eq_top htop
  rw [htop, eq_comm] at heqv
  constructor
  · intro hlt
    exact lt_top_iff_ne_top.2 fun hprod ↦ hlt.ne (heqv.1 hprod)
  · intro hlt
    exact lt_top_iff_ne_top.2 fun hsum ↦ hlt.ne (heqv.2 hsum)

/-- Failure of `SatisfiesFragCond z` is equivalent to nonemptiness of `fragBlocks z`. -/
theorem not_satisfiesFragCond_iff_fragBlocks_nonempty (z : HierCube d → ℝ≥0) :
    ¬SatisfiesFragCond z ↔ (fragBlocks z).Nonempty := by
  rw [satisfiesFragCond_def]; push Not
  refine exists_congr fun Λ ↦ and_congr_right fun _ ↦ lt_top_iff_ne_top.symm

/-- `finitePFBlocks z B ⊆ finitePFBlocks z Λ` whenever `B ≤ Λ`. -/
theorem finitePFBlocks_subset_of_le (z : HierCube d → ℝ≥0) {B Λ : HierCube d} (hB : B ≤ Λ) :
    finitePFBlocks z B ⊆ finitePFBlocks z Λ := fun _ hC ↦
  mem_finitePFBlocks.2 ⟨(mem_finitePFBlocks.1 hC).1.trans hB, (mem_finitePFBlocks.1 hC).2⟩

/-- Every subcube `B ≤ Λ` of `Λ ∈ fragBlocks z` with `partitionFn z B = ⊤` also belongs to
`fragBlocks z`. -/
theorem mem_fragBlocks_of_le_of_eq_top {z : HierCube d → ℝ≥0} {Λ B : HierCube d}
    (hΛ : Λ ∈ fragBlocks z) (hB : B ≤ Λ) (htop : partitionFn z B = ⊤) : B ∈ fragBlocks z := by
  refine mem_fragBlocks.2 ⟨htop, ?_⟩
  have hle : ∑' C : finitePFBlocks z B, (z C.1 : ℝ≥0∞) ≤
      ∑' C : finitePFBlocks z Λ, (z C.1 : ℝ≥0∞) :=
    tsum_comp_le_tsum_of_injective (Set.inclusion_injective (finitePFBlocks_subset_of_le z hB))
      fun C : finitePFBlocks z Λ ↦ (z C.1 : ℝ≥0∞)
  exact hle.trans_lt (mem_fragBlocks.1 hΛ).2

/-- Inside `Λ ∈ fragBlocks z`,
`blocksBelow Λ ∩ fragBlocks z = blocksBelow Λ \ finitePFBlocks z Λ`. -/
theorem blocksBelow_inter_fragBlocks_eq {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (hΛ : Λ ∈ fragBlocks z) :
    blocksBelow Λ ∩ fragBlocks z = blocksBelow Λ \ finitePFBlocks z Λ := by
  ext B; simp only [Set.mem_inter_iff, mem_blocksBelow, Set.mem_sdiff, mem_finitePFBlocks]
  refine ⟨fun ⟨hBΛ, hBV⟩ ↦ ⟨hBΛ, fun ⟨_, hfin⟩ ↦ hfin.ne (mem_fragBlocks.1 hBV).1⟩,
    fun ⟨hBΛ, hnot⟩ ↦ ⟨hBΛ, mem_fragBlocks_of_le_of_eq_top hΛ hBΛ ?_⟩⟩
  by_contra hne
  exact hnot ⟨hBΛ, lt_top_iff_ne_top.2 hne⟩

/-- Inside `Λ ∈ fragBlocks z`, `blocksBelow Λ \ fragBlocks z = finitePFBlocks z Λ`. -/
theorem blocksBelow_sdiff_fragBlocks_eq {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (hΛ : Λ ∈ fragBlocks z) :
    blocksBelow Λ \ fragBlocks z = finitePFBlocks z Λ := by
  ext B; simp only [Set.mem_sdiff, mem_blocksBelow, mem_fragBlocks, not_and, not_lt,
    mem_finitePFBlocks]
  refine ⟨fun ⟨hBΛ, hnot⟩ ↦ ?_, fun ⟨hBΛ, hfin⟩ ↦ ⟨hBΛ, fun htop ↦ absurd htop hfin.ne⟩⟩
  refine ⟨hBΛ, ?_⟩
  by_contra hge
  have htop : partitionFn z B = ⊤ := top_unique (not_lt.1 hge)
  have hBV := mem_fragBlocks_of_le_of_eq_top hΛ hBΛ htop
  exact (mem_fragBlocks.1 hBV).2.not_ge (hnot htop)

private lemma exists_child_partitionFn_eq_top {z : HierCube d → ℝ≥0} {B : HierCube d}
    (htop : partitionFn z B = ⊤) : ∃ C ∈ B.children, partitionFn z C = ⊤ := by
  have hrec := partitionFn_recurrence z B
  rw [htop, eq_comm, ENNReal.add_eq_top] at hrec
  have hprod : ∏ C ∈ B.children, partitionFn z C = ⊤ := hrec.resolve_left ENNReal.coe_ne_top
  by_contra hall; push Not at hall
  exact (ENNReal.prod_ne_top hall) hprod

/-- Any cube `Λ` with `partitionFn z Λ = ⊤` contains infinitely many subcubes with infinite
partition function. -/
theorem infinite_blocksBelow_partitionFn_eq_top {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (htop : partitionFn z Λ = ⊤) :
    {B : HierCube d | B ≤ Λ ∧ partitionFn z B = ⊤}.Infinite := by
  have hstep : ∀ B : {B : HierCube d // B ≤ Λ ∧ partitionFn z B = ⊤},
      ∃ C : {C : HierCube d // C ≤ Λ ∧ partitionFn z C = ⊤}, C.1.scale = B.1.scale - 1 := by
    intro B
    obtain ⟨C, hCmem, hCtop⟩ := exists_child_partitionFn_eq_top B.2.2
    have hCB : C ≤ B.1 := (HierCube.mem_children.1 hCmem) ▸ C.le_parent
    have hp := congrArg HierCube.scale (HierCube.mem_children.1 hCmem)
    simp only [HierCube.parent_scale] at hp
    have hCs : C.scale = B.1.scale - 1 := by omega
    exact ⟨⟨C, hCB.trans B.2.1, hCtop⟩, hCs⟩
  let seq : ℕ → {B : HierCube d // B ≤ Λ ∧ partitionFn z B = ⊤} :=
    Nat.rec ⟨Λ, le_rfl, htop⟩ fun _ B ↦ Classical.choose (hstep B)
  have hscale : ∀ n : ℕ, (seq n).1.scale = Λ.scale - n := fun n ↦ by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hs := Classical.choose_spec (hstep (seq n))
      change (Classical.choose (hstep (seq n))).1.scale = Λ.scale - ((n + 1 : ℕ) : ℤ)
      rw [hs, ih]; push_cast; ring
  have hinj : Function.Injective (fun n : ℕ ↦ (seq n).1) := fun m n hmn ↦ by
    have hs := congrArg HierCube.scale hmn
    rw [hscale m, hscale n] at hs
    omega
  exact Set.infinite_of_injective_forall_mem hinj fun n ↦ (seq n).2

/-- Inside `Λ ∈ fragBlocks z`, `blocksBelow Λ ∩ fragBlocks z` is infinite. -/
theorem blocksBelow_inter_fragBlocks_infinite {z : HierCube d → ℝ≥0} {Λ : HierCube d}
    (hΛ : Λ ∈ fragBlocks z) : (blocksBelow Λ ∩ fragBlocks z).Infinite := by
  refine (infinite_blocksBelow_partitionFn_eq_top (mem_fragBlocks.1 hΛ).1).mono fun B hB ↦ ?_
  exact ⟨mem_blocksBelow.2 hB.1, mem_fragBlocks_of_le_of_eq_top hΛ hB.1 hB.2⟩

/-- Whenever `fragBlocks z` is nonempty, it is infinite. -/
theorem fragBlocks_infinite_of_nonempty {z : HierCube d → ℝ≥0} (hne : (fragBlocks z).Nonempty) :
    (fragBlocks z).Infinite := by
  obtain ⟨Λ, hΛ⟩ := hne
  exact (blocksBelow_inter_fragBlocks_infinite hΛ).mono Set.inter_subset_right

/-- If every cube has infinite partition function, then `fragBlocks z = Set.univ`. -/
theorem fragBlocks_eq_univ_of_forall_partitionFn_eq_top {z : HierCube d → ℝ≥0}
    (hall : ∀ Λ : HierCube d, partitionFn z Λ = ⊤) : fragBlocks z = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun Λ ↦ mem_fragBlocks.2 ⟨hall Λ, ?_⟩
  have hemp : finitePFBlocks z Λ = ∅ := Set.eq_empty_iff_forall_notMem.2 fun B hB ↦
    (mem_finitePFBlocks.1 hB).2.ne (hall B)
  rw [hemp]; simp

end FragBlocks

section Fragmentation

variable {d : ℕ} [NeZero d]

private lemma topDownProb_restrictTrunc_eq_of_le (z : HierCube d → ℝ≥0) {B Λ C : HierCube d}
    (n : ℤ) (hB : B ≤ Λ) (hC : C ≤ B) :
    topDownProb (restrictTruncActivity z Λ n) C = topDownProb (restrictTruncActivity z B n) C := by
  rw [restrictTruncActivity_eq_restrict_trunc, restrictTruncActivity_eq_restrict_trunc,
    topDownProb_restrict_of_le (truncActivity z n) (hC.trans hB),
    topDownProb_restrict_of_le (truncActivity z n) hC]

private lemma bernoulliHierMeasure_restrictTrunc_not_subset_blocksBelow (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (n : ℤ) :
    bernoulliHierMeasure (topDownProb (restrictTruncActivity z Λ n))
      {ω | ¬ω ⊆ blocksBelow Λ} = 0 := by
  have hsub : {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow Λ} ⊆
      ⋃ C : {C : HierCube d // ¬C ≤ Λ}, {ω | C.1 ∈ ω} := fun ω hω ↦ by
    obtain ⟨C, hCω, hCB⟩ := Set.not_subset.1 hω
    exact Set.mem_iUnion.2 ⟨⟨C, fun hle ↦ hCB (mem_blocksBelow.2 hle)⟩, hCω⟩
  refine measure_mono_null hsub (measure_iUnion_null fun C ↦ ?_)
  have h0 : topDownProb (restrictTruncActivity z Λ n) C.1 = 0 := Subtype.ext <| by
    simp [coe_topDownProb,
      effActivity_eq_zero_of_z_eq_zero (restrictTruncActivity_of_not_le z n C.2)]
  rw [bernoulliHierMeasure_mem_singleton, h0]; simp

private lemma truncGibbsMeasure_not_subset_blocksBelow (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (n : ℤ) :
    truncGibbsMeasure z Λ n {ω | ¬ω ⊆ blocksBelow Λ} = 0 := by
  have hm : MeasurableSet {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow Λ} :=
    ((measurableSet_disjoint_of_countable (blocksBelow Λ)ᶜ (Set.to_countable _)).compl.congr
      (by ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
        Set.disjoint_compl_right_iff_subset]))
  rw [truncGibbsMeasure_def, hierMeasure_def, Measure.map_apply measurable_maxBlocks hm]
  exact measure_mono_null
    (show maxBlocks ⁻¹' {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow Λ} ⊆
        {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow Λ} from
      fun ω hω hsub ↦ hω ((maxBlocks_subset ω).trans hsub))
    (bernoulliHierMeasure_restrictTrunc_not_subset_blocksBelow z Λ n)

private lemma truncGibbsMeasure_disjoint_blocksStrictAbove_inter (z : HierCube d → ℝ≥0)
    {B Λ : HierCube d} (n : ℤ) :
    truncGibbsMeasure z Λ n {ω | Disjoint ω (blocksStrictAbove B ∩ blocksBelow Λ)} =
      ∏' D : ↑(blocksStrictAbove B ∩ blocksBelow Λ),
        (toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D.1)) : ℝ≥0∞) := by
  let U : Set (HierCube d) := blocksStrictAbove B ∩ blocksBelow Λ
  let rho := topDownProb (restrictTruncActivity z Λ n)
  have hmU : MeasurableSet {ω : Set (HierCube d) | Disjoint ω U} :=
    measurableSet_disjoint_of_countable U U.to_countable
  have hcongr : truncGibbsMeasure z Λ n {ω | Disjoint ω U} =
      bernoulliHierMeasure rho {ω | Disjoint ω U} := by
    rw [truncGibbsMeasure_def, hierMeasure_def, Measure.map_apply measurable_maxBlocks hmU]
    refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ ?_)
      (bernoulliHierMeasure_restrictTrunc_not_subset_blocksBelow z Λ n)))
    intro hsub
    have heqv : maxBlocks ω ∈ {S | Disjoint S U} ↔ ω ∈ {S | Disjoint S U} := by
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hd ↦ Set.disjoint_left.2 fun C hCω hCU ↦ ?_,
        fun hd ↦ hd.mono_left (maxBlocks_subset ω)⟩
      have hbdd : ∃ N : ℤ, ∀ D ∈ ω, D.scale ≤ N :=
        ⟨Λ.scale, fun D hDω ↦ scale_le_of_le (mem_blocksBelow.1 (hsub hDω))⟩
      obtain ⟨M, hMmax, hCM⟩ := exists_mem_maxBlocks_le_of_bddAbove hbdd C hCω
      have hMΛ : M ≤ Λ := mem_blocksBelow.1 (hsub (maxBlocks_subset ω hMmax))
      exact Set.disjoint_left.1 hd hMmax
        ⟨mem_blocksStrictAbove.2 (lt_of_lt_of_le (mem_blocksStrictAbove.1 hCU.1) hCM),
          mem_blocksBelow.2 hMΛ⟩
    rw [Set.mem_symmDiff, Set.mem_preimage] at hω
    tauto
  rw [hcongr, bernoulliHierMeasure_disjoint]

/-- Factorization identity for subcube occurrence events below `B ≤ Λ` (`eq. (1054)` in
`subsec:proofs-cond-frag`). -/
theorem truncGibbsMeasure_exists_below_eq_mul (z : HierCube d → ℝ≥0) {B Λ : HierCube d}
    (n : ℤ) (hB : B ≤ Λ) (X : Set (HierCube d)) :
    truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω ∩ X, B' ≤ B} =
      truncGibbsMeasure z Λ n {ω | Disjoint ω (blocksStrictAbove B ∩ blocksBelow Λ)} *
        truncGibbsMeasure z B n {ω | ∃ B' ∈ ω ∩ X, B' ≤ B} := by
  let U : Set (HierCube d) := blocksStrictAbove B ∩ blocksBelow Λ
  let V : Set (HierCube d) := blocksBelow B
  let E : Set (Set (HierCube d)) := {ω | ∃ B' ∈ ω ∩ X, B' ≤ B}
  have hE_eq : E = {ω : Set (HierCube d) | Disjoint ω (V ∩ X)}ᶜ := by
    ext ω; simp only [E, V, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.disjoint_left,
      Set.mem_inter_iff, mem_blocksBelow, not_forall, not_not]
    exact ⟨fun ⟨B', ⟨h1, h2⟩, h3⟩ ↦ ⟨B', h1, ⟨h3, h2⟩⟩,
      fun ⟨B', h1, h3, h2⟩ ↦ ⟨B', ⟨h1, h2⟩, h3⟩⟩
  have hmE : MeasurableSet E :=
    hE_eq ▸ (measurableSet_disjoint_of_countable (V ∩ X) (V ∩ X).to_countable).compl
  let rhoΛ := topDownProb (restrictTruncActivity z Λ n)
  let rhoB := topDownProb (restrictTruncActivity z B n)
  let e := trueSetMeasurableEquiv (HierCube d)
  let E₁ : Set (U → Bool) := {y | ∀ D : U, y D = false}
  let f₂ : (V → Bool) → Set (HierCube d) := fun y ↦ {C | ∃ h : C ∈ V, y ⟨C, h⟩ = true}
  have hmf₂ : Measurable f₂ := Measurable.of_mem fun C ↦ by
    by_cases hC : C ∈ V
    · rw [show (fun y : V → Bool ↦ C ∈ f₂ y) = fun y ↦ y ⟨C, hC⟩ = true by
        ext y; simp [f₂, hC]]
      exact (Measurable.of_discrete (f := (· = true))).comp (measurable_pi_apply _)
    · rw [show (fun y : V → Bool ↦ C ∈ f₂ y) = fun _ ↦ False by ext y; simp [f₂, hC]]
      exact measurable_const
  let E₂ : Set (V → Bool) := (maxBlocks ∘ f₂) ⁻¹' E
  have hmE₁ : MeasurableSet E₁ := by
    rw [show E₁ = ⋂ D : U, {y : U → Bool | y D = false} by ext y; simp [E₁]]
    exact MeasurableSet.iInter fun D ↦ (MeasurableSet.of_discrete (s := {false})).preimage
      (measurable_pi_apply D)
  have hmE₂ : MeasurableSet E₂ := hmE.preimage (measurable_maxBlocks.comp hmf₂)
  have hUV : Disjoint U V :=
    (disjoint_blocksStrictAbove_blocksBelow B).mono_left Set.inter_subset_left
  have hpreΛ : truncGibbsMeasure z Λ n E = bernoulliProdMeasure rhoΛ
      (U.domRestrict ⁻¹' E₁ ∩ V.domRestrict ⁻¹' E₂) := by
    rw [truncGibbsMeasure_def, hierMeasure_def, Measure.map_apply measurable_maxBlocks hmE,
      bernoulliHierMeasure_def,
      Measure.map_apply e.measurable (hmE.preimage measurable_maxBlocks)]
    have hm_nsubΛ : MeasurableSet {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow Λ} :=
      (measurableSet_disjoint_of_countable (blocksBelow Λ)ᶜ (Set.to_countable _)).compl.congr
        (by ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
          Set.disjoint_compl_right_iff_subset])
    have hnull : bernoulliProdMeasure rhoΛ (e ⁻¹' {ω | ¬ω ⊆ blocksBelow Λ}) = 0 := by
      rw [← Measure.map_apply e.measurable hm_nsubΛ, ← bernoulliHierMeasure_def]
      exact bernoulliHierMeasure_restrictTrunc_not_subset_blocksBelow z Λ n
    refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun x hx ↦ ?_) hnull))
    intro hsub
    have heqv_sets : (e x ∈ {S | maxBlocks S ∈ E}) ↔
        (U.domRestrict x ∈ E₁ ∧ V.domRestrict x ∈ E₂) := by
      let ω := e x
      have hω_sub : ω ⊆ blocksBelow Λ := hsub
      have hE₁_iff : U.domRestrict x ∈ E₁ ↔ Disjoint ω U := by
        simp only [E₁, Set.mem_ofPred_eq, Set.domRestrict_apply, Set.disjoint_left, ω, e,
          trueSetMeasurableEquiv_apply, mem_ofPred_eq]
        exact ⟨fun h D hDx hDU ↦ Bool.false_ne_true ((h ⟨D, hDU⟩).symm.trans hDx),
          fun h ⟨D, hDU⟩ ↦ Bool.eq_false_iff.2 fun hDx ↦ h hDx hDU⟩
      have hf₂_eq : f₂ (V.domRestrict x) = ω ∩ V := by
        ext C; simp only [f₂, Set.mem_ofPred_eq, Set.domRestrict_apply, Set.mem_inter_iff, ω, e,
          trueSetMeasurableEquiv_apply]
        exact ⟨fun ⟨hCV, hCx⟩ ↦ ⟨hCx, hCV⟩, fun ⟨hCx, hCV⟩ ↦ ⟨hCV, hCx⟩⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₂, Function.comp_def, hf₂_eq, hE₁_iff]
      change maxBlocks ω ∈ E ↔ Disjoint ω U ∧ maxBlocks (ω ∩ V) ∈ E
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · rintro ⟨B', ⟨hB'max, hB'X⟩, hB'B⟩
        refine ⟨Set.disjoint_left.2 fun D hDω hDU ↦ ?_,
          ⟨B', ⟨mem_maxBlocks.2 ⟨⟨(maxBlocks_subset ω hB'max), mem_blocksBelow.2 hB'B⟩,
            fun C ⟨hCω, _⟩ hB'C ↦ (mem_maxBlocks.1 hB'max).2 C hCω hB'C⟩, hB'X⟩, hB'B⟩⟩
        exact (hB'B.trans_lt (mem_blocksStrictAbove.1 hDU.1)).ne'
          ((mem_maxBlocks.1 hB'max).2 D hDω (hB'B.trans (mem_blocksStrictAbove.1 hDU.1).le))
      · rintro ⟨hdU, B', ⟨hB'max, hB'X⟩, hB'B⟩
        have hB'ω := (mem_maxBlocks.1 hB'max).1.1
        refine ⟨B', ⟨mem_maxBlocks.2 ⟨hB'ω, fun D hDω hB'D ↦ ?_⟩, hB'X⟩, hB'B⟩
        have hDΛ : D ≤ Λ := mem_blocksBelow.1 (hω_sub hDω)
        rcases comparable_of_le (show B' ≤ B from hB'B) (show B' ≤ D from hB'D) with hBD | hDB
        · by_cases hlt : B < D
          · exact False.elim (Set.disjoint_left.1 hdU hDω
              ⟨mem_blocksStrictAbove.2 hlt, mem_blocksBelow.2 hDΛ⟩)
          · have hDB' : D ≤ B := ((lt_or_eq_of_le hBD).resolve_left hlt).symm.le
            exact (mem_maxBlocks.1 hB'max).2 D ⟨hDω, mem_blocksBelow.2 hDB'⟩ hB'D
        · exact (mem_maxBlocks.1 hB'max).2 D ⟨hDω, mem_blocksBelow.2 hDB⟩ hB'D
    rw [Set.mem_symmDiff, Set.mem_preimage, Set.mem_preimage, Set.mem_inter_iff] at hx
    tauto
  have hpreB : truncGibbsMeasure z B n E = bernoulliProdMeasure rhoB (V.domRestrict ⁻¹' E₂) := by
    rw [truncGibbsMeasure_def, hierMeasure_def, Measure.map_apply measurable_maxBlocks hmE,
      bernoulliHierMeasure_def,
      Measure.map_apply e.measurable (hmE.preimage measurable_maxBlocks)]
    have hm_nsubB : MeasurableSet {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow B} :=
      (measurableSet_disjoint_of_countable (blocksBelow B)ᶜ (Set.to_countable _)).compl.congr
        (by ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq,
          Set.disjoint_compl_right_iff_subset])
    have hnull : bernoulliProdMeasure rhoB (e ⁻¹' {ω | ¬ω ⊆ blocksBelow B}) = 0 := by
      rw [← Measure.map_apply e.measurable hm_nsubB, ← bernoulliHierMeasure_def]
      exact bernoulliHierMeasure_restrictTrunc_not_subset_blocksBelow z B n
    refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun x hx ↦ ?_) hnull))
    intro hsub
    have heqv_sets : (e x ∈ {S | maxBlocks S ∈ E}) ↔ V.domRestrict x ∈ E₂ := by
      have hf₂_eq : f₂ (V.domRestrict x) = e x ∩ V := by
        ext C; simp only [f₂, Set.mem_ofPred_eq, Set.domRestrict_apply, Set.mem_inter_iff, e,
          trueSetMeasurableEquiv_apply]
        exact ⟨fun ⟨hCV, hCx⟩ ↦ ⟨hCx, hCV⟩, fun ⟨hCx, hCV⟩ ↦ ⟨hCV, hCx⟩⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, E₂, Function.comp_def, hf₂_eq]
      change maxBlocks (e x) ∈ E ↔ maxBlocks (e x ∩ V) ∈ E
      rw [Set.inter_eq_left.2 hsub]
    rw [Set.mem_symmDiff, Set.mem_preimage, Set.mem_preimage] at hx
    tauto
  have hU_eq : truncGibbsMeasure z Λ n {ω | Disjoint ω U} =
      bernoulliProdMeasure rhoΛ (U.domRestrict ⁻¹' E₁) := by
    have hmU : MeasurableSet {ω : Set (HierCube d) | Disjoint ω U} :=
      measurableSet_disjoint_of_countable U U.to_countable
    rw [truncGibbsMeasure_disjoint_blocksStrictAbove_inter z n, ← bernoulliHierMeasure_disjoint,
      bernoulliHierMeasure_def, Measure.map_apply e.measurable hmU]
    congr 1; ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.disjoint_left, e,
      trueSetMeasurableEquiv_apply, E₁, Set.domRestrict_apply]
    exact ⟨fun h ⟨D, hDU⟩ ↦ Bool.eq_false_iff.2 fun hDx ↦ h hDx hDU,
      fun h D hDx hDU ↦ Bool.false_ne_true ((h ⟨D, hDU⟩).symm.trans hDx)⟩
  have hind := (indepFun_domRestrict_bernoulliProdMeasure rhoΛ hUV).measure_inter_preimage_eq_mul
    E₁ E₂ hmE₁ hmE₂
  have hmV : Measurable (V.domRestrict : (HierCube d → Bool) → V → Bool) :=
    measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
  have hV_eq : bernoulliProdMeasure rhoΛ (V.domRestrict ⁻¹' E₂) =
      bernoulliProdMeasure rhoB (V.domRestrict ⁻¹' E₂) := by
    rw [← Measure.map_apply hmV hmE₂, ← Measure.map_apply hmV hmE₂,
      map_domRestrict_bernoulliProdMeasure rhoΛ V, map_domRestrict_bernoulliProdMeasure rhoB V,
      show (fun i : V ↦ rhoΛ i.1) = (fun i : V ↦ rhoB i.1) from funext fun i ↦
        topDownProb_restrictTrunc_eq_of_le z n hB (mem_blocksBelow.1 i.2)]
  rw [hpreΛ, hind, hV_eq, ← hU_eq, ← hpreB]

private lemma tendsto_truncGibbsMeasure_disjoint_blocksStrictAbove_inter_one (z : HierCube d → ℝ≥0)
    {B Λ : HierCube d} (htop : partitionFn z B = ⊤) :
    Tendsto
      (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | Disjoint ω (blocksStrictAbove B ∩ blocksBelow Λ)})
      atTop (𝓝 1) := by
  let U : Set (HierCube d) := blocksStrictAbove B ∩ blocksBelow Λ
  have hU_fin : U.Finite :=
    (blocksAbove_inter_blocksBelow_finite B Λ).subset fun D ⟨h1, h2⟩ ↦
      ⟨mem_blocksAbove.2 (mem_blocksStrictAbove.1 h1).le, h2⟩
  let F : Finset (HierCube d) := hU_fin.toFinset
  have hcoe : (F : Set (HierCube d)) = U := hU_fin.coe_toFinset
  have hprod_eq (n : ℤ) :
      truncGibbsMeasure z Λ n {ω | Disjoint ω (blocksStrictAbove B ∩ blocksBelow Λ)} =
        ((∏ D ∈ F, toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D)) : ℝ≥0) : ℝ≥0∞) := by
    rw [truncGibbsMeasure_disjoint_blocksStrictAbove_inter z n]
    change (∏' D : U,
        (toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D.1)) : ℝ≥0∞)) = _
    rw [← hcoe, Finset.tprod_subtype' F
        (fun D ↦ (toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D)) : ℝ≥0∞))]
    push_cast; rfl
  simp_rw [hprod_eq]
  have hcont_toNN : Continuous unitInterval.toNNReal :=
    continuous_induced_rng.2 continuous_subtype_val
  have hlim_nn : Tendsto (fun n : ℤ ↦
        ∏ D ∈ F, toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D)))
      atTop (𝓝 1) := by
    classical
    have aux : ∀ s : Finset (HierCube d), (∀ D ∈ s, D ∈ F) →
        Tendsto (fun n : ℤ ↦ ∏ D ∈ s, toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D)))
          atTop (𝓝 1) := fun s hs ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert D s hD ih =>
        simp_rw [Finset.prod_insert hD]
        have hDF : D ∈ U := hU_fin.mem_toFinset.1 (hs D (Finset.mem_insert_self D s))
        have htopD : partitionFn z D = ⊤ :=
          top_unique (htop ▸ partitionFn_mono_cube z (mem_blocksStrictAbove.1 hDF.1).le)
        have heff0 : effActivity (restrictActivity z Λ) D = 0 := by
          rw [effActivity_restrict_of_le z (mem_blocksBelow.1 hDF.2)]
          exact effActivity_eq_zero_of_partitionFn_eq_top htopD
        have hrho0 : topDownProb (restrictActivity z Λ) D = 0 :=
          Subtype.ext (by simp [coe_topDownProb, heff0])
        have hfac : Tendsto (fun n : ℤ ↦
            toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D))) atTop (𝓝 1) := by
          have ht := ((hcont_toNN.comp continuous_symm).tendsto _).comp
            (tendsto_restrictTrunc_topDownProb z Λ D)
          dsimp only [Function.comp_def] at ht
          rwa [hrho0, unitInterval.symm_zero, toNNReal_one] at ht
        simpa only [one_mul] using hfac.mul (ih fun C hC ↦ hs C (Finset.mem_insert_of_mem hC))
    exact aux F fun _ h ↦ h
  exact (ENNReal.continuous_coe.tendsto 1).comp hlim_nn

private lemma truncGibbsMeasure_compl_exists_below (z : HierCube d → ℝ≥0) (B : HierCube d)
    (n : ℤ) :
    truncGibbsMeasure z B n {ω | ∃ B' ∈ ω, B' ≤ B} =
      1 - truncGibbsMeasure z B n {(∅ : Set (HierCube d))} := by
  have hm_ev : MeasurableSet {ω : Set (HierCube d) | ∃ B' ∈ ω, B' ≤ B} := by
    rw [show {ω : Set (HierCube d) | ∃ B' ∈ ω, B' ≤ B} = {ω | Disjoint ω (blocksBelow B)}ᶜ by
      ext ω; simp [Set.disjoint_left]]
    exact (measurableSet_disjoint_of_countable _ (Set.to_countable _)).compl
  have heq : truncGibbsMeasure z B n {ω | ∃ B' ∈ ω, B' ≤ B}ᶜ =
      truncGibbsMeasure z B n {(∅ : Set (HierCube d))} := by
    refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ ?_)
      (truncGibbsMeasure_not_subset_blocksBelow z B n)))
    intro hsub
    have heqv : (ω ∈ ({ω : Set (HierCube d) | ∃ B' ∈ ω, B' ≤ B}ᶜ : Set _)) ↔ ω = ∅ := by
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, not_and]
      exact ⟨fun h ↦ Set.eq_empty_iff_forall_notMem.2 fun C hC ↦
          h C hC (mem_blocksBelow.1 (hsub hC)),
        fun h C hC _ ↦ by rw [h] at hC; exact hC⟩
    rw [Set.mem_symmDiff, Set.mem_singleton_iff] at hω
    tauto
  conv_lhs => rw [← compl_compl {ω : Set (HierCube d) | ∃ B' ∈ ω, B' ≤ B}]
  rw [measure_compl hm_ev.compl (measure_ne_top _ _), measure_univ, heq]

private lemma hierMeasure_restrict_mem_eq_zero_of_partitionFn_eq_top {z : HierCube d → ℝ≥0}
    (Λ : HierCube d) {B : HierCube d} (htop : partitionFn z B = ⊤) :
    hierMeasure (topDownProb (restrictActivity z Λ)) {ω | B ∈ ω} = 0 := by
  have heff : effActivity (restrictActivity z Λ) B = 0 := by
    by_cases hBΛ : B ≤ Λ
    · rw [effActivity_restrict_of_le z hBΛ, effActivity_eq_zero_of_partitionFn_eq_top htop]
    · exact effActivity_restrict_of_not_le z hBΛ
  have hrho : topDownProb (restrictActivity z Λ) B = 0 :=
    Subtype.ext <| by simp [coe_topDownProb, heff]
  have hmem := hierMeasure_subset_finset (topDownProb (restrictActivity z Λ)) {B}
  have hno : IsNonOverlap (({B} : Finset (HierCube d)) : Set (HierCube d)) := by
    simpa using isNonOverlap_singleton B
  rw [show {ω : Set (HierCube d) | (({B} : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω} =
      {ω | B ∈ ω} by ext; simp, ite_eq_left_iff.2 fun h ↦ absurd hno h,
    Finset.prod_singleton, hrho] at hmem
  simpa using hmem

/-- Explicit `fragBlocks z` form of Proposition `prop:fragmentation` in `ℝ≥0∞`. -/
theorem tendsto_truncGibbsMeasure_fragBlocks {z : HierCube d → ℝ≥0} {Λ B : HierCube d}
    (hB : B ∈ fragBlocks z) (hBΛ : B ≤ Λ) :
    Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω, B' ≤ B}) atTop (𝓝 1) ∧
      Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B})
        atTop (𝓝 1) ∧
      Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | B ∈ ω}) atTop (𝓝 0) ∧
      (Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω \ fragBlocks z, B' ≤ B})
        atTop (𝓝 (1 - (∏' C : blocksBelow B, (1 + (effActivity z C.1 : ℝ≥0∞)))⁻¹)) ∧
        1 - (∏' C : blocksBelow B, (1 + (effActivity z C.1 : ℝ≥0∞)))⁻¹ < 1) := by
  have hfac : Tendsto
      (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | Disjoint ω (blocksStrictAbove B ∩ blocksBelow Λ)})
      atTop (𝓝 1) :=
    tendsto_truncGibbsMeasure_disjoint_blocksStrictAbove_inter_one z (mem_fragBlocks.1 hB).1
  have h1B : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z B n {ω | ∃ B' ∈ ω, B' ≤ B})
      atTop (𝓝 1) := by
    simp_rw [truncGibbsMeasure_compl_exists_below]
    have hemp : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z B n {(∅ : Set (HierCube d))})
        atTop (𝓝 0) := by
      have h := tendsto_truncGibbsMeasure_empty z B
      rwa [(mem_fragBlocks.1 hB).1, ENNReal.inv_top] at h
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hemp (Or.inl ENNReal.one_ne_top)
  have h1 : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω, B' ≤ B})
      atTop (𝓝 1) := by
    have hmul := ENNReal.Tendsto.mul hfac (Or.inl one_ne_zero) h1B (Or.inl one_ne_zero)
    rw [mul_one] at hmul
    refine hmul.congr fun n ↦ ?_
    have heq := truncGibbsMeasure_exists_below_eq_mul z n hBΛ Set.univ
    simpa using heq.symm
  have h2B : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z B n {ω | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B})
      atTop (𝓝 1) := by
    have hcongr (n : ℤ) : truncGibbsMeasure z B n {ω | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B} =
        1 - truncGibbsMeasure z B n {ω | ω ⊆ finitePFBlocks z B} := by
      have hm_ev : MeasurableSet {ω : Set (HierCube d) | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B} := by
        rw [show {ω : Set (HierCube d) | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B} =
            {ω | Disjoint ω (blocksBelow B ∩ fragBlocks z)}ᶜ by
          ext ω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.disjoint_left,
            Set.mem_inter_iff, mem_blocksBelow, not_forall, not_not]
          exact ⟨fun ⟨B', h1', h2'⟩ ↦ ⟨B', h1'.1, h2', h1'.2⟩,
            fun ⟨B', h1', h2', h3'⟩ ↦ ⟨B', ⟨h1', h3'⟩, h2'⟩⟩]
        exact (measurableSet_disjoint_of_countable _ (Set.to_countable _)).compl
      have heq_c : truncGibbsMeasure z B n {ω | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B}ᶜ =
          truncGibbsMeasure z B n {ω | ω ⊆ finitePFBlocks z B} := by
        refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ ?_)
          (truncGibbsMeasure_not_subset_blocksBelow z B n)))
        intro hsub
        have hsdiff := blocksBelow_sdiff_fragBlocks_eq hB
        have heqv : (ω ∈ ({ω : Set (HierCube d) | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B}ᶜ : Set _)) ↔
            ω ⊆ finitePFBlocks z B := by
          simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_inter_iff, not_exists, not_and]
          constructor
          · intro h C hCω
            have hC_diff : C ∈ blocksBelow B \ fragBlocks z :=
              ⟨hsub hCω, fun hCF ↦ h C ⟨hCω, hCF⟩ (mem_blocksBelow.1 (hsub hCω))⟩
            rwa [hsdiff] at hC_diff
          · intro hsubF C ⟨hCω, hCF⟩ _
            have hCD := hsubF hCω
            rw [← hsdiff] at hCD
            exact hCD.2 hCF
        rw [Set.mem_symmDiff, Set.mem_ofPred_eq] at hω
        tauto
      conv_lhs => rw [← compl_compl {ω : Set (HierCube d) | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B}]
      rw [measure_compl hm_ev.compl (measure_ne_top _ _), measure_univ, heq_c]
    simp_rw [hcongr]
    have h0 := tendsto_truncGibbsMeasure_subset_finitePFBlocks (mem_fragBlocks.1 hB).1
      (mem_fragBlocks.1 hB).2
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
  have h2 : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω ∩ fragBlocks z, B' ≤ B})
      atTop (𝓝 1) := by
    have hmul := ENNReal.Tendsto.mul hfac (Or.inl one_ne_zero) h2B (Or.inl one_ne_zero)
    rw [mul_one] at hmul
    exact hmul.congr fun n ↦ (truncGibbsMeasure_exists_below_eq_mul z n hBΛ (fragBlocks z)).symm
  have h3 : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | B ∈ ω}) atTop (𝓝 0) := by
    have hm := tendsto_truncGibbsMeasure_subset_finset z Λ {B}
    simp only [Finset.coe_singleton, Set.singleton_subset_iff] at hm
    rwa [hierMeasure_restrict_mem_eq_zero_of_partitionFn_eq_top Λ (mem_fragBlocks.1 hB).1] at hm
  let P : ℝ≥0∞ := ∏' C : blocksBelow B, (1 + (effActivity z C.1 : ℝ≥0∞))
  have hP_lt : P < ⊤ := (mem_fragBlocks_iff_tprod_lt_top.1 hB).2
  have hP_ge : 1 ≤ P := one_le_tprod fun _ ↦ le_self_add
  have hP_inv_pos : 0 < P⁻¹ := ENNReal.inv_pos.2 hP_lt.ne
  have h4_lt : 1 - P⁻¹ < 1 := ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hP_inv_pos.ne'
  have h4B : Tendsto
      (fun n : ℤ ↦ truncGibbsMeasure z B n {ω | ∃ B' ∈ ω \ fragBlocks z, B' ≤ B})
      atTop (𝓝 (1 - P⁻¹)) := by
    have hcongr (n : ℤ) : truncGibbsMeasure z B n {ω | ∃ B' ∈ ω \ fragBlocks z, B' ≤ B} =
        1 - truncGibbsMeasure z B n {ω | Disjoint ω (finitePFBlocks z B)} := by
      have hm_disj : MeasurableSet {ω : Set (HierCube d) | Disjoint ω (finitePFBlocks z B)} :=
        measurableSet_disjoint_of_countable _ (Set.to_countable _)
      have heq_ev : {ω : Set (HierCube d) | ∃ B' ∈ ω \ fragBlocks z, B' ≤ B} =
          {ω | Disjoint ω (finitePFBlocks z B)}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.disjoint_left, Set.mem_sdiff,
          ← blocksBelow_sdiff_fragBlocks_eq hB, mem_blocksBelow]
        exact ⟨fun ⟨B', ⟨h1', h2'⟩, h3'⟩ ↦ fun h ↦ h h1' ⟨h3', h2'⟩,
          fun h ↦ by push Not at h; obtain ⟨B', h1', h3', h2'⟩ := h; exact ⟨B', ⟨h1', h2'⟩, h3'⟩⟩
      rw [heq_ev, measure_compl hm_disj (measure_ne_top _ _), measure_univ]
    simp_rw [hcongr]
    exact ENNReal.Tendsto.sub tendsto_const_nhds
      (tendsto_truncGibbsMeasure_disjoint_finitePFBlocks z B) (Or.inl ENNReal.one_ne_top)
  have h4 : Tendsto
      (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω \ fragBlocks z, B' ≤ B})
      atTop (𝓝 (1 - P⁻¹)) := by
    have hmul := ENNReal.Tendsto.mul hfac (Or.inl one_ne_zero) h4B (Or.inr ENNReal.one_ne_top)
    rw [one_mul] at hmul
    exact hmul.congr fun n ↦
      (truncGibbsMeasure_exists_below_eq_mul z n hBΛ (fragBlocks z)ᶜ).symm
  exact ⟨h1, h2, h3, h4, h4_lt⟩

/-- Proposition 2.4 (`prop:fragmentation`): when `z` fails `SatisfiesFragCond z`, there exists an
infinite set `V : Set (HierCube d)` (`fragBlocks z`) exhibiting fragmentation inside every `B ≤ Λ`
with `B, Λ ∈ V`. -/
theorem fragmentation_of_not_satisfiesFragCond {z : HierCube d → ℝ≥0} (h : ¬SatisfiesFragCond z) :
    ∃ V : Set (HierCube d), V.Infinite ∧ ∀ Λ ∈ V, ∀ B ∈ V, B ≤ Λ →
      Tendsto (fun n : ℤ ↦ (truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω, B' ≤ B}).toReal)
          atTop (𝓝 1) ∧
        Tendsto (fun n : ℤ ↦ (truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω ∩ V, B' ≤ B}).toReal)
          atTop (𝓝 1) ∧
        Tendsto (fun n : ℤ ↦ (truncGibbsMeasure z Λ n {ω | B ∈ ω}).toReal) atTop (𝓝 0) ∧
        ∃ L : ℝ, L < 1 ∧
          Tendsto (fun n : ℤ ↦ (truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω \ V, B' ≤ B}).toReal)
            atTop (𝓝 L) := by
  refine ⟨fragBlocks z,
    fragBlocks_infinite_of_nonempty ((not_satisfiesFragCond_iff_fragBlocks_nonempty z).1 h),
    fun Λ _ B hB hBΛ ↦ ?_⟩
  obtain ⟨h1, h2, h3, h4, h4_lt⟩ := tendsto_truncGibbsMeasure_fragBlocks hB hBΛ
  refine ⟨?_, ?_, ?_,
    (1 - (∏' C : blocksBelow B, (1 + (effActivity z C.1 : ℝ≥0∞)))⁻¹).toReal,
    ENNReal.toReal_strict_mono ENNReal.one_ne_top h4_lt |>.trans_eq ENNReal.toReal_one, ?_⟩
  · simpa only [ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.one_ne_top).2 h1
  · simpa only [ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.one_ne_top).2 h2
  · simpa only [ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top).2 h3
  · exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _)
      (tsub_le_self.trans_lt ENNReal.one_lt_top).ne).2 h4

/-- Corollary 2.5 (`cor:fragmentation-hom`): if `z` is homogeneous and
`∑_{j ≥ 0} 2^{d j} z_{-j} = ∞`, then fragmentation holds for every `Λ` and every `B ≤ Λ`. -/
theorem fragmentation_of_isHomogeneous {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (hns : ¬Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (Λ : HierCube d) {B : HierCube d} (hBΛ : B ≤ Λ) :
    Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | B ∈ ω}) atTop (𝓝 0) ∧
      Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω, B' ≤ B}) atTop (𝓝 1) := by
  have hall : ∀ C : HierCube d, partitionFn z C = ⊤ := fun C ↦
    top_unique (not_lt.1 ((partitionFn_lt_top_iff_summable z C).not.2
      ((summable_blocksBelow_iff_of_isHomogeneous hz C).not.2 hns)))
  have huniv := fragBlocks_eq_univ_of_forall_partitionFn_eq_top hall
  have hB : B ∈ fragBlocks z := huniv ▸ Set.mem_univ B
  obtain ⟨h1, _, h3, _⟩ := tendsto_truncGibbsMeasure_fragBlocks hB hBΛ
  exact ⟨h3, h1⟩

/-- Real-valued version of Corollary 2.5 (`cor:fragmentation-hom`). -/
theorem fragmentation_toReal_of_isHomogeneous {z : HierCube d → ℝ≥0} (hz : IsHomogeneous z)
    (hns : ¬Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (Λ : HierCube d) {B : HierCube d} (hBΛ : B ≤ Λ) :
    Tendsto (fun n : ℤ ↦ (truncGibbsMeasure z Λ n {ω | B ∈ ω}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun n : ℤ ↦ (truncGibbsMeasure z Λ n {ω | ∃ B' ∈ ω, B' ≤ B}).toReal)
        atTop (𝓝 1) := by
  obtain ⟨h3, h1⟩ := fragmentation_of_isHomogeneous hz hns Λ hBΛ
  exact ⟨by simpa only [ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top).2 h3,
    by simpa only [ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.one_ne_top).2 h1⟩

end Fragmentation

section FiniteVolumeAndCondensation

variable {d : ℕ} [NeZero d]

/-- The finite-volume hierarchical Gibbs measure
`P_Λ = hierMeasure (topDownProb (restrictActivity z Λ))`. -/
noncomputable def finiteVolGibbsMeasure (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    Measure (Set (HierCube d)) :=
  hierMeasure (topDownProb (restrictActivity z Λ))

theorem finiteVolGibbsMeasure_def (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    finiteVolGibbsMeasure z Λ = hierMeasure (topDownProb (restrictActivity z Λ)) := by
  rw [finiteVolGibbsMeasure]

instance instIsProbabilityMeasureFiniteVolGibbsMeasure (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    IsProbabilityMeasure (finiteVolGibbsMeasure z Λ) := by
  rw [finiteVolGibbsMeasure_def]; infer_instance

private lemma partitionFn_restrict_of_disjoint (z : HierCube d → ℝ≥0) {Λ C : HierCube d}
    (hdisj : Disjoint C.toSet Λ.toSet) :
    partitionFn (restrictActivity z Λ) C = 1 :=
  partitionFn_eq_one_of_forall_eq_zero _ _ fun B hBC ↦
    restrictActivity_of_not_le z fun hBΛ ↦
      B.toSet_nonempty.ne_empty ((hdisj.mono (le_iff_toSet_subset.1 hBC)
        (le_iff_toSet_subset.1 hBΛ)).eq_bot_of_le Subset.rfl)

private lemma partitionFn_restrict_of_le_right (z : HierCube d → ℝ≥0) {Λ C : HierCube d}
    (hΛ : Λ ≤ C) :
    partitionFn (restrictActivity z Λ) C = partitionFn z Λ := by
  classical
  refine le_antisymm ?_ (partitionFn_restrict_of_le z le_rfl ▸
    partitionFn_mono_cube (restrictActivity z Λ) hΛ)
  rw [partitionFn_def, partitionFn_def, tsum_eq_iSup_sum]
  refine iSup_le fun T ↦ ?_
  let f : {ℬ : Finset (HierCube d) // (ℬ : Set (HierCube d)) ⊆ blocksBelow C ∧
        IsNonOverlap (ℬ : Set (HierCube d))} →
      {ℬ : Finset (HierCube d) // (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ ∧
        IsNonOverlap (ℬ : Set (HierCube d))} :=
    fun ℬ ↦ if h : (ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ then ⟨ℬ.1, h, ℬ.2.2⟩
      else ⟨∅, by simp, by simpa using isNonOverlap_empty d⟩
  let T' := (T.filter fun ℬ ↦ (ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ).image f
  have hsum_le : ∑ ℬ ∈ T, ∏ B ∈ ℬ.1, (restrictActivity z Λ B : ℝ≥0∞) ≤
      ∑ ℬ' ∈ T', ∏ B ∈ ℬ'.1, (z B : ℝ≥0∞) := by
    have hsplit : ∑ ℬ ∈ T, ∏ B ∈ ℬ.1, (restrictActivity z Λ B : ℝ≥0∞) =
        ∑ ℬ ∈ T.filter (fun ℬ ↦ (ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ),
          ∏ B ∈ ℬ.1, (z B : ℝ≥0∞) := by
      rw [← Finset.sum_filter_add_sum_filter_not T
        (fun ℬ ↦ (ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ)]
      have h0 : ∑ ℬ ∈ T.filter (fun ℬ ↦ ¬(ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ),
          ∏ B ∈ ℬ.1, (restrictActivity z Λ B : ℝ≥0∞) = 0 :=
        Finset.sum_eq_zero fun ℬ hℬ ↦ by
          obtain ⟨B, hB, hBnot⟩ := Set.not_subset.1 (Finset.mem_filter.1 hℬ).2
          exact Finset.prod_eq_zero (Finset.mem_coe.1 hB)
            (by simp [restrictActivity_of_not_le z (mem_blocksBelow.not.1 hBnot)])
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun ℬ hℬ ↦ Finset.prod_congr rfl fun B hB ↦ ?_
      rw [restrictActivity_of_le z (mem_blocksBelow.1 ((Finset.mem_filter.1 hℬ).2 hB))]
    rw [hsplit]
    have hinj : Set.InjOn f
        (T.filter fun ℬ ↦ (ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ :
          Set {ℬ : Finset (HierCube d) // (ℬ : Set (HierCube d)) ⊆ blocksBelow C ∧
            IsNonOverlap (ℬ : Set (HierCube d))}) :=
      fun ℬ₁ h₁ ℬ₂ h₂ heq ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at h₁ h₂
        have h1eq : f ℬ₁ = ⟨ℬ₁.1, h₁.2, ℬ₁.2.2⟩ := dite_eq_left h₁.2
        have h2eq : f ℬ₂ = ⟨ℬ₂.1, h₂.2, ℬ₂.2.2⟩ := dite_eq_left h₂.2
        rw [h1eq, h2eq] at heq
        exact Subtype.ext (congrArg
          (fun x : {ℬ : Finset (HierCube d) // (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ ∧
            IsNonOverlap (ℬ : Set (HierCube d))} ↦ x.1) heq)
    have heq_T' : ∑ ℬ' ∈ T', ∏ B ∈ ℬ'.1, (z B : ℝ≥0∞) =
        ∑ ℬ ∈ T.filter (fun ℬ ↦ (ℬ.1 : Set (HierCube d)) ⊆ blocksBelow Λ),
          ∏ B ∈ (f ℬ).1, (z B : ℝ≥0∞) :=
      Finset.sum_image hinj
    rw [heq_T']
    refine le_of_eq (Finset.sum_congr rfl fun ℬ hℬ ↦ ?_)
    have hsub := (Finset.mem_filter.1 hℬ).2
    dsimp only [f]; rw [dite_eq_left hsub]
  exact hsum_le.trans (sum_le_tsum T')

/-- Upward restriction preserves `SatisfiesFragCond z`. -/
theorem satisfiesFragCond_restrictActivity_of_satisfiesFragCond {z : HierCube d → ℝ≥0}
    (h₁ : SatisfiesFragCond z) (Λ : HierCube d) : SatisfiesFragCond (restrictActivity z Λ) := by
  rw [satisfiesFragCond_def]; intro C htop
  rcases le_or_disjoint C Λ with hCL | hΛC | hdisj
  · have htop' : partitionFn z C = ⊤ := by
      rwa [partitionFn_restrict_of_le z hCL] at htop
    have hF : finitePFBlocks z C ⊆ finitePFBlocks (restrictActivity z Λ) C := fun B hB ↦ by
      rw [mem_finitePFBlocks] at hB ⊢
      exact ⟨hB.1, (partitionFn_restrict_of_le z (hB.1.trans hCL)) ▸ hB.2⟩
    have hsum := (satisfiesFragCond_def _).1 h₁ C htop'
    have hle : ∑' B : finitePFBlocks z C, (z B.1 : ℝ≥0∞) ≤
        ∑' B : finitePFBlocks (restrictActivity z Λ) C, (restrictActivity z Λ B.1 : ℝ≥0∞) := by
      have hcongr : ∑' B : finitePFBlocks z C, (z B.1 : ℝ≥0∞) =
          ∑' B : finitePFBlocks z C, (restrictActivity z Λ B.1 : ℝ≥0∞) :=
        tsum_congr fun B ↦ by
          rw [restrictActivity_of_le z ((mem_finitePFBlocks.1 B.2).1.trans hCL)]
      rw [hcongr]
      exact tsum_comp_le_tsum_of_injective (Set.inclusion_injective hF)
        fun B : finitePFBlocks (restrictActivity z Λ) C ↦ (restrictActivity z Λ B.1 : ℝ≥0∞)
    exact top_unique (hsum ▸ hle)
  · have htop' : partitionFn z Λ = ⊤ := by
      rwa [partitionFn_restrict_of_le_right z hΛC] at htop
    have hF : finitePFBlocks z Λ ⊆ finitePFBlocks (restrictActivity z Λ) C := fun B hB ↦ by
      rw [mem_finitePFBlocks] at hB ⊢
      exact ⟨hB.1.trans hΛC, (partitionFn_restrict_of_le z hB.1) ▸ hB.2⟩
    have hsum := (satisfiesFragCond_def _).1 h₁ Λ htop'
    have hle : ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) ≤
        ∑' B : finitePFBlocks (restrictActivity z Λ) C, (restrictActivity z Λ B.1 : ℝ≥0∞) := by
      have hcongr : ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) =
          ∑' B : finitePFBlocks z Λ, (restrictActivity z Λ B.1 : ℝ≥0∞) :=
        tsum_congr fun B ↦ by rw [restrictActivity_of_le z (mem_finitePFBlocks.1 B.2).1]
      rw [hcongr]
      exact tsum_comp_le_tsum_of_injective (Set.inclusion_injective hF)
        fun B : finitePFBlocks (restrictActivity z Λ) C ↦ (restrictActivity z Λ B.1 : ℝ≥0∞)
    exact top_unique (hsum ▸ hle)
  · rw [partitionFn_restrict_of_disjoint z hdisj] at htop
    exact absurd htop ENNReal.one_ne_top

/-- Under `SatisfiesFragCond z`, `finiteVolGibbsMeasure z Λ` is a GNZ Gibbs measure for
`restrictActivity z Λ`. -/
theorem isGibbsMeasure_finiteVolGibbsMeasure {z : HierCube d → ℝ≥0} (h₁ : SatisfiesFragCond z)
    (Λ : HierCube d) :
    IsGibbsMeasure (restrictActivity z Λ) (finiteVolGibbsMeasure z Λ) :=
  finiteVolGibbsMeasure_def z Λ ▸
    isGibbsMeasure_hierMeasure_topDownProb
      (satisfiesFragCond_restrictActivity_of_satisfiesFragCond h₁ Λ)
      (satisfiesCondCond_restrictActivity z Λ)

/-- Under `SatisfiesFragCond z`, `finiteVolGibbsMeasure z Λ` is the unique GNZ Gibbs measure for
`restrictActivity z Λ`. -/
theorem gibbsMeasures_restrictActivity {z : HierCube d → ℝ≥0} (h₁ : SatisfiesFragCond z)
    (Λ : HierCube d) :
    gibbsMeasures (restrictActivity z Λ) = {finiteVolGibbsMeasure z Λ} :=
  finiteVolGibbsMeasure_def z Λ ▸
    gibbsMeasures_eq_singleton (satisfiesFragCond_restrictActivity_of_satisfiesFragCond h₁ Λ)
      (satisfiesCondCond_restrictActivity z Λ)

/-- Explicit formula `eq. (1064)` for single-block probabilities under
`finiteVolGibbsMeasure z Λ`. -/
theorem finiteVolGibbsMeasure_mem (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    finiteVolGibbsMeasure z Λ {ω | B ∈ ω} =
      if B ≤ Λ then
        (effActivity z B : ℝ≥0∞) /
          ∏' C : ↑(blocksAbove B ∩ blocksBelow Λ), (1 + (effActivity z C.1 : ℝ≥0∞))
      else 0 := by
  have hsub : {ω : Set (HierCube d) | B ∈ ω} =
      {ω | (({B} : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω} := by ext; simp
  have hno : IsNonOverlap (({B} : Finset (HierCube d)) : Set (HierCube d)) := by
    simpa using isNonOverlap_singleton B
  rw [finiteVolGibbsMeasure_def, hsub, hierMeasure_subset_finset,
    ite_eq_left_iff.2 fun h ↦ absurd hno h, Finset.prod_singleton]
  have hset : blocksStrictAboveSet (({B} : Finset (HierCube d)) : Set (HierCube d)) =
      blocksStrictAbove B := by ext; simp [blocksStrictAboveSet_def]
  rw [hset]
  by_cases hBΛ : B ≤ Λ
  · simp only [hBΛ, ↓reduceIte]
    rw [topDownProb_restrict_of_le z hBΛ, toNNReal_topDownProb,
      ENNReal.coe_div (by positivity), ENNReal.coe_add, ENNReal.coe_one]
    have hsplit_SA : blocksStrictAbove B =
        (blocksStrictAbove B ∩ blocksBelow Λ) ∪ (blocksStrictAbove B \ blocksBelow Λ) := by
      ext C; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hdisj_SA : Disjoint (blocksStrictAbove B ∩ blocksBelow Λ)
        (blocksStrictAbove B \ blocksBelow Λ) :=
      disjoint_sdiff_self_right.mono_left Set.inter_subset_right
    have hphi1 : ∀ C : HierCube d,
        (toNNReal (σ (topDownProb (restrictActivity z Λ) C)) : ℝ≥0∞) ≤ 1 := fun C ↦
      ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (σ (topDownProb (restrictActivity z Λ) C)).2.2)
    rw [tprod_congr_set_coe (fun C ↦ (toNNReal (σ (topDownProb (restrictActivity z Λ) C)) : ℝ≥0∞))
        hsplit_SA,
      ennreal_tprod_union_of_disjoint hphi1 hdisj_SA,
      show (fun C : ↑(blocksStrictAbove B \ blocksBelow Λ) ↦
          (toNNReal (σ (topDownProb (restrictActivity z Λ) C.1)) : ℝ≥0∞)) = fun _ ↦ 1 from
        funext fun C ↦ by
          rw [topDownProb_restrict_of_not_le z (mem_blocksBelow.not.1 C.2.2)]; simp,
      tprod_one, mul_one,
      show (fun C : ↑(blocksStrictAbove B ∩ blocksBelow Λ) ↦
          (toNNReal (σ (topDownProb (restrictActivity z Λ) C.1)) : ℝ≥0∞)) =
        fun C : ↑(blocksStrictAbove B ∩ blocksBelow Λ) ↦ (1 + (effActivity z C.1 : ℝ≥0∞))⁻¹ from
        funext fun C ↦ by
          rw [topDownProb_restrict_of_le z (mem_blocksBelow.1 C.2.2),
            coe_toNNReal_symm_topDownProb],
      ← ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add]
    have hsplit_A : blocksAbove B ∩ blocksBelow Λ =
        ({B} : Set (HierCube d)) ∪ (blocksStrictAbove B ∩ blocksBelow Λ) := by
      ext C; simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_inter_iff, mem_blocksAbove,
        mem_blocksStrictAbove, mem_blocksBelow]
      exact ⟨fun ⟨hBC, hCΛ⟩ ↦ (eq_or_lt_of_le hBC).elim (fun h ↦ Or.inl h.symm)
          (fun h ↦ Or.inr ⟨h, hCΛ⟩),
        fun h ↦ h.elim (fun h ↦ ⟨h ▸ le_rfl, h ▸ hBΛ⟩) (fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩)⟩
    have hdisj_A : Disjoint ({B} : Set (HierCube d)) (blocksStrictAbove B ∩ blocksBelow Λ) :=
      Set.disjoint_singleton_left.2 fun h ↦ (mem_blocksStrictAbove.1 h.1).ne rfl
    rw [tprod_congr_set_coe (fun C ↦ 1 + (effActivity z C : ℝ≥0∞)) hsplit_A,
      ennreal_tprod_union_of_disjoint_of_one_le (f := fun C ↦ 1 + (effActivity z C : ℝ≥0∞))
        (fun _ ↦ le_self_add) hdisj_A,
      ← Finset.coe_singleton, Finset.tprod_subtype' ({B} : Finset (HierCube d))
        (fun C ↦ 1 + (effActivity z C : ℝ≥0∞)), Finset.prod_singleton]
    have h1_pos : (1 : ℝ≥0∞) + (effActivity z B : ℝ≥0∞) ≠ 0 := by positivity
    have h1_top : (1 : ℝ≥0∞) + (effActivity z B : ℝ≥0∞) ≠ ⊤ :=
      ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩
    have h2_pos : ∏' C : ↑(blocksStrictAbove B ∩ blocksBelow Λ),
        (1 + (effActivity z C.1 : ℝ≥0∞)) ≠ 0 :=
      (zero_lt_one.trans_le (one_le_tprod fun _ ↦ le_self_add)).ne'
    have h2_top : ∏' C : ↑(blocksStrictAbove B ∩ blocksBelow Λ),
        (1 + (effActivity z C.1 : ℝ≥0∞)) ≠ ⊤ := by
      have hfin : (blocksStrictAbove B ∩ blocksBelow Λ).Finite :=
        (blocksAbove_inter_blocksBelow_finite B Λ).subset fun _ ⟨h1, h2⟩ ↦
          ⟨mem_blocksAbove.2 (mem_blocksStrictAbove.1 h1).le, h2⟩
      rw [← hfin.coe_toFinset,
        Finset.tprod_subtype' hfin.toFinset (fun C ↦ 1 + (effActivity z C : ℝ≥0∞))]
      exact ENNReal.prod_ne_top fun _ _ ↦
        ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.coe_ne_top⟩
    rw [div_eq_mul_inv, div_eq_mul_inv, ENNReal.mul_inv (Or.inl h1_pos) (Or.inl h1_top), mul_assoc]
  · simp only [hBΛ, ↓reduceIte]
    rw [topDownProb_restrict_of_not_le z hBΛ]; simp

/-- Explicit formula `eq. (1068)` for ancestor occurrence under `finiteVolGibbsMeasure z Λ`. -/
theorem finiteVolGibbsMeasure_not_disjoint_blocksAbove (z : HierCube d → ℝ≥0) (Λ B : HierCube d) :
    finiteVolGibbsMeasure z Λ {ω | ∃ B' ∈ ω, B ≤ B'} =
      1 - (∏' C : ↑(blocksAbove B ∩ blocksBelow Λ), (1 + (effActivity z C.1 : ℝ≥0∞)))⁻¹ := by
  have hm_disj : MeasurableSet {ω : Set (HierCube d) | Disjoint ω (blocksAbove B)} :=
    measurableSet_disjoint_of_countable _ (Set.to_countable _)
  have heq_compl : {ω : Set (HierCube d) | ∃ B' ∈ ω, B ≤ B'} =
      {ω | Disjoint ω (blocksAbove B)}ᶜ := by
    ext ω; simp [Set.disjoint_left]
  have hrho : ∀ C : HierCube d,
      Summable (fun C' : blocksAbove C ↦ (topDownProb (restrictActivity z Λ) C'.1 : ℝ)) :=
    fun C ↦ (summable_blocksAbove_topDownProb_iff_effActivity _ C).2
      ((satisfiesCondCond_def _).1 (satisfiesCondCond_restrictActivity z Λ) C)
  have hdisj : finiteVolGibbsMeasure z Λ {ω | Disjoint ω (blocksAbove B)} =
      (∏' C : ↑(blocksAbove B ∩ blocksBelow Λ), (1 + (effActivity z C.1 : ℝ≥0∞)))⁻¹ := by
    rw [finiteVolGibbsMeasure_def, show {ω : Set (HierCube d) | Disjoint ω (blocksAbove B)} =
        {ω | Disjoint ω (blocksAboveSet (({B} : Finset (HierCube d)) : Set (HierCube d)))} by
      ext; simp [blocksAboveSet_def], hierMeasure_disjoint_blocksAboveSet hrho {B}]
    have hset : blocksAboveSet (({B} : Finset (HierCube d)) : Set (HierCube d)) =
        blocksAbove B := by
      ext; simp [blocksAboveSet_def]
    rw [tprod_congr_set_coe (fun C ↦ (toNNReal (σ (topDownProb (restrictActivity z Λ) C)) : ℝ≥0∞))
      hset]
    have hsplit : blocksAbove B =
        (blocksAbove B ∩ blocksBelow Λ) ∪ (blocksAbove B \ blocksBelow Λ) := by
      ext C; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
    have hphi1 : ∀ C : HierCube d,
        (toNNReal (σ (topDownProb (restrictActivity z Λ) C)) : ℝ≥0∞) ≤ 1 := fun C ↦
      ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (σ (topDownProb (restrictActivity z Λ) C)).2.2)
    rw [tprod_congr_set_coe (fun C ↦ (toNNReal (σ (topDownProb (restrictActivity z Λ) C)) : ℝ≥0∞))
        hsplit,
      ennreal_tprod_union_of_disjoint hphi1
        (disjoint_sdiff_self_right.mono_left Set.inter_subset_right),
      show (fun C : ↑(blocksAbove B \ blocksBelow Λ) ↦
          (toNNReal (σ (topDownProb (restrictActivity z Λ) C.1)) : ℝ≥0∞)) = fun _ ↦ 1 from
        funext fun C ↦ by
          rw [topDownProb_restrict_of_not_le z (mem_blocksBelow.not.1 C.2.2)]; simp,
      tprod_one, mul_one,
      show (fun C : ↑(blocksAbove B ∩ blocksBelow Λ) ↦
          (toNNReal (σ (topDownProb (restrictActivity z Λ) C.1)) : ℝ≥0∞)) =
        fun C : ↑(blocksAbove B ∩ blocksBelow Λ) ↦ (1 + (effActivity z C.1 : ℝ≥0∞))⁻¹ from
        funext fun C ↦ by
          rw [topDownProb_restrict_of_le z (mem_blocksBelow.1 C.2.2),
            coe_toNNReal_symm_topDownProb],
      ← ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add]
  rw [heq_compl, measure_compl hm_disj (measure_ne_top _ _), measure_univ, hdisj]

/-- Proposition 2.6 (`prop:condensation`): if `z` satisfies `SatisfiesFragCond z` but fails
`SatisfiesCondCond z`, then `finiteVolGibbsMeasure z (Λ k)` is the unique Gibbs measure for
`restrictActivity z (Λ k)` and, along any exhausting sequence `Λ`, mass escapes to arbitrarily large
ancestors (`P_{Λ_k}(B ∈ ω) → 0` and `P_{Λ_k}(∃ B' ≥ B, B' ∈ ω) → 1`). -/
theorem condensation_of_not_satisfiesCondCond {z : HierCube d → ℝ≥0} (h₁ : SatisfiesFragCond z)
    (h₂ : ¬SatisfiesCondCond z) {Λ : ℕ → HierCube d} (hΛ : IsExhaustingCubeSeq Λ)
    (B : HierCube d) :
    (∀ k : ℕ, gibbsMeasures (restrictActivity z (Λ k)) = {finiteVolGibbsMeasure z (Λ k)}) ∧
      Tendsto (fun k : ℕ ↦ finiteVolGibbsMeasure z (Λ k) {ω | B ∈ ω}) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ finiteVolGibbsMeasure z (Λ k) {ω | ∃ B' ∈ ω, B ≤ B'}) atTop (𝓝 1) := by
  have hnsB : ¬Summable (fun C : blocksAbove B ↦ effActivity z C.1) := by
    intro hs; apply h₂; rw [satisfiesCondCond_def]; intro C
    exact (summable_blocksAbove_effActivity_iff_cube z C B).2 hs
  have htprod_top : ∏' C : blocksAbove B, (1 + (effActivity z C.1 : ℝ≥0∞)) = ⊤ :=
    top_unique (not_lt.1 ((ennreal_tprod_one_add_coe_lt_top_iff_summable _).not.2 hnsB))
  let P : ℕ → ℝ≥0∞ := fun k ↦
    ∏' C : ↑(blocksAbove B ∩ blocksBelow (Λ k)), (1 + (effActivity z C.1 : ℝ≥0∞))
  have hP_mono : Monotone P := fun k₁ k₂ hk ↦ by
    have hsub : blocksAbove B ∩ blocksBelow (Λ k₁) ⊆ blocksAbove B ∩ blocksBelow (Λ k₂) :=
      fun C ⟨h1, h2⟩ ↦
        ⟨h1, mem_blocksBelow.2
          ((mem_blocksBelow.1 h2).trans (((isExhaustingCubeSeq_def Λ).1 hΛ).1 hk))⟩
    exact (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
      (Set.inclusion hsub) (Set.inclusion_injective hsub)
      (fun _ _ ↦ le_self_add) (fun _ ↦ le_rfl) (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)
  have hP_sup : ⨆ k : ℕ, P k = ⊤ := by
    refine top_unique (htprod_top ▸ ?_)
    rw [ennreal_tprod_eq_iSup_prod fun _ ↦ le_self_add]
    refine iSup_le fun F ↦ ?_
    obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset F).2 fun C _ ↦ hΛ.eventually_le C.1).exists
    let emb : F → ↑(blocksAbove B ∩ blocksBelow (Λ k)) := fun C ↦
      ⟨C.1.1, C.1.2, mem_blocksBelow.2 (hk C.1 C.2)⟩
    have hinj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (Subtype.ext
        (congrArg (fun x : ↑(blocksAbove B ∩ blocksBelow (Λ k)) ↦ x.1) h))
    have hfin_prod : ∏ C ∈ F, (1 + (effActivity z C.1 : ℝ≥0∞)) =
        ∏ C ∈ F.attach.image emb, (1 + (effActivity z C.1 : ℝ≥0∞)) := by
      rw [Finset.prod_image (fun x _ y _ h ↦ hinj h)]
      simp only [emb]
      rw [Finset.prod_attach F (fun C : blocksAbove B ↦ 1 + (effActivity z C.1 : ℝ≥0∞))]
    rw [hfin_prod]
    exact (ennreal_prod_le_tprod (fun _ ↦ le_self_add) (F.attach.image emb)).trans (le_iSup P k)
  have hP_tend : Tendsto P atTop (𝓝 ⊤) := hP_sup ▸ tendsto_atTop_iSup hP_mono
  have hPinv_tend : Tendsto (fun k : ℕ ↦ (P k)⁻¹) atTop (𝓝 0) := by
    have h := (continuous_inv.tendsto _).comp hP_tend
    rwa [ENNReal.inv_top] at h
  have h1 : Tendsto (fun k : ℕ ↦ finiteVolGibbsMeasure z (Λ k) {ω | B ∈ ω}) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ (effActivity z B : ℝ≥0∞) * (P k)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hPinv_tend (Or.inr ENNReal.coe_ne_top)
    refine hmul.congr' ?_
    filter_upwards [hΛ.eventually_le B] with k hk
    dsimp only [P]
    rw [finiteVolGibbsMeasure_mem z (Λ k) B]
    simp only [hk, ↓reduceIte, div_eq_mul_inv]
  have h2 : Tendsto (fun k : ℕ ↦ finiteVolGibbsMeasure z (Λ k) {ω | ∃ B' ∈ ω, B ≤ B'})
      atTop (𝓝 1) := by
    simp_rw [finiteVolGibbsMeasure_not_disjoint_blocksAbove]
    simpa only [tsub_zero] using
      ENNReal.Tendsto.sub tendsto_const_nhds hPinv_tend (Or.inl ENNReal.one_ne_top)
  exact ⟨fun k ↦ gibbsMeasures_restrictActivity h₁ (Λ k), h1, h2⟩

/-- Real-valued version of Proposition 2.6 (`prop:condensation`). -/
theorem condensation_toReal_of_not_satisfiesCondCond {z : HierCube d → ℝ≥0}
    (h₁ : SatisfiesFragCond z) (h₂ : ¬SatisfiesCondCond z) {Λ : ℕ → HierCube d}
    (hΛ : IsExhaustingCubeSeq Λ) (B : HierCube d) :
    (∀ k : ℕ, gibbsMeasures (restrictActivity z (Λ k)) = {finiteVolGibbsMeasure z (Λ k)}) ∧
      Tendsto (fun k : ℕ ↦ (finiteVolGibbsMeasure z (Λ k) {ω | B ∈ ω}).toReal) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ (finiteVolGibbsMeasure z (Λ k) {ω | ∃ B' ∈ ω, B ≤ B'}).toReal)
        atTop (𝓝 1) := by
  obtain ⟨hG, h1, h2⟩ := condensation_of_not_satisfiesCondCond h₁ h₂ hΛ B
  exact ⟨hG,
    by simpa only [ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top).2 h1,
    by simpa only [ENNReal.toReal_one] using
      (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.one_ne_top).2 h2⟩

omit [NeZero d] in
/-- Remark (`eq. (460)`): `Measure.dirac ∅` is a GNZ Gibbs measure for `z` iff `z = 0`. -/
theorem isGibbsMeasure_dirac_empty_iff (z : HierCube d → ℝ≥0) :
    IsGibbsMeasure z (Measure.dirac (∅ : Set (HierCube d))) ↔ z = 0 := by
  constructor
  · intro hG; ext B
    have hgnz := (isGibbsMeasure_iff_gnz.1 hG).2 B MeasurableSet.univ
    have hm1 : MeasurableSet
        {ω : Set (HierCube d) | B ∈ ω ∧ ω \ {B} ∈ (Set.univ : Set (Set (HierCube d)))} :=
      (measurableSet_mem B).inter MeasurableSet.univ
    have hm2 : MeasurableSet
        {ω : Set (HierCube d) | Disjoint ω (intersectBlocks B) ∧
          ω \ {B} ∈ (Set.univ : Set (Set (HierCube d)))} :=
      (measurableSet_disjoint_intersectBlocks B).inter MeasurableSet.univ
    rw [Measure.dirac_apply' _ hm1, Measure.dirac_apply' _ hm2,
      show ({ω : Set (HierCube d) | B ∈ ω ∧ ω \ {B} ∈ (Set.univ : Set _)}).indicator
        (1 : Set (HierCube d) → ℝ≥0∞) ∅ = 0 by simp,
      show ({ω : Set (HierCube d) | Disjoint ω (intersectBlocks B) ∧
        ω \ {B} ∈ (Set.univ : Set _)}).indicator
        (1 : Set (HierCube d) → ℝ≥0∞) ∅ = 1 by simp, mul_one] at hgnz
    simpa using ENNReal.coe_eq_zero.1 hgnz.symm
  · rintro rfl; rw [isGibbsMeasure_iff_gnz]
    refine ⟨inferInstance, fun B A hA ↦ ?_⟩
    have hm1 : MeasurableSet {ω : Set (HierCube d) | B ∈ ω ∧ ω \ {B} ∈ A} :=
      (measurableSet_mem B).inter (hA.preimage (measurable_sdiff_singleton B))
    rw [Measure.dirac_apply' _ hm1,
      show ({ω : Set (HierCube d) | B ∈ ω ∧ ω \ {B} ∈ A}).indicator
        (1 : Set (HierCube d) → ℝ≥0∞) ∅ = 0 by simp,
      Pi.zero_apply, ENNReal.coe_zero, zero_mul]

/-- Whenever `z` fails `SatisfiesCondCond z`, `Measure.dirac ∅` is not a Gibbs measure for `z`. -/
theorem not_isGibbsMeasure_dirac_empty_of_not_satisfiesCondCond {z : HierCube d → ℝ≥0}
    (h₂ : ¬SatisfiesCondCond z) :
    ¬IsGibbsMeasure z (Measure.dirac (∅ : Set (HierCube d))) := by
  rw [isGibbsMeasure_dirac_empty_iff]; rintro rfl; apply h₂
  rw [satisfiesCondCond_def]
  intro B
  rw [show (fun B' : blocksAbove B ↦ effActivity (0 : HierCube d → ℝ≥0) B'.1) = fun _ ↦ 0 from
    funext fun B' ↦ effActivity_eq_zero_of_z_eq_zero rfl]
  exact summable_zero

end FiniteVolumeAndCondensation

section WeakConvergence

variable {d : ℕ} [NeZero d]

/-- Exhausting finite-volume convergence of finite-inclusion cylinder probabilities
(Remark after Proposition 2.6). -/
theorem tendsto_finiteVolGibbsMeasure_subset_finset (z : HierCube d → ℝ≥0)
    {Λ : ℕ → HierCube d} (hΛ : IsExhaustingCubeSeq Λ) (ℬ : Finset (HierCube d)) :
    Tendsto (fun k : ℕ ↦ finiteVolGibbsMeasure z (Λ k) {ω | (ℬ : Set (HierCube d)) ⊆ ω})
      atTop (𝓝 (hierMeasure (topDownProb z) {ω | (ℬ : Set (HierCube d)) ⊆ ω})) := by
  classical
  simp_rw [finiteVolGibbsMeasure_def, hierMeasure_subset_finset]
  split_ifs with hno
  · let S : Set (HierCube d) := blocksStrictAboveSet (ℬ : Set (HierCube d))
    let g : ℕ → S → ℝ≥0∞ :=
      fun k C ↦ 1 + (effActivity (restrictActivity z (Λ k)) C.1 : ℝ≥0∞)
    let g_lim : S → ℝ≥0∞ := fun C ↦ 1 + (effActivity z C.1 : ℝ≥0∞)
    let P : ℕ → ℝ≥0∞ := fun k ↦ ∏' C : S, g k C
    have hP_mono : Monotone P := fun k₁ k₂ hk ↦ by
      refine ennreal_tprod_le_tprod (fun C ↦ ?_) (Or.inl fun _ ↦ le_self_add)
      dsimp only [g]
      by_cases hC : C.1 ≤ Λ k₁
      · rw [effActivity_restrict_of_le z hC,
          effActivity_restrict_of_le z (hC.trans (((isExhaustingCubeSeq_def Λ).1 hΛ).1 hk))]
      · rw [effActivity_restrict_of_not_le z hC]; simp
    have hP_sup : ⨆ k : ℕ, P k = ∏' C : S, g_lim C := by
      refine le_antisymm (iSup_le fun k ↦ ennreal_tprod_le_tprod (fun C ↦ ?_)
          (Or.inl fun _ ↦ le_self_add)) ?_
      · dsimp only [g, g_lim]
        by_cases hC : C.1 ≤ Λ k
        · rw [effActivity_restrict_of_le z hC]
        · rw [effActivity_restrict_of_not_le z hC]; simp
      · rw [ennreal_tprod_eq_iSup_prod fun _ ↦ le_self_add]
        refine iSup_le fun F ↦ ?_
        obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset F).2 fun C _ ↦ hΛ.eventually_le C.1).exists
        have hF_eq : ∏ C ∈ F, g_lim C = ∏ C ∈ F, g k C :=
          Finset.prod_congr rfl fun C hC ↦ by
            dsimp only [g, g_lim]; rw [effActivity_restrict_of_le z (hk C hC)]
        rw [hF_eq]
        exact (ennreal_prod_le_tprod (fun _ ↦ le_self_add) F).trans (le_iSup P k)
    have hP_tend : Tendsto P atTop (𝓝 (∏' C : S, g_lim C)) := hP_sup ▸ tendsto_atTop_iSup hP_mono
    have hPinv_tend : Tendsto (fun k : ℕ ↦ (P k)⁻¹) atTop (𝓝 (∏' C : S, g_lim C)⁻¹) :=
      (continuous_inv.tendsto _).comp hP_tend
    let c : ℝ≥0∞ := ∏ B ∈ ℬ, (toNNReal (topDownProb z B) : ℝ≥0∞)
    have hc_ne_top : c ≠ ⊤ := ENNReal.prod_ne_top fun _ _ ↦ ENNReal.coe_ne_top
    have hmul : Tendsto (fun k : ℕ ↦ c * (P k)⁻¹) atTop (𝓝 (c * (∏' C : S, g_lim C)⁻¹)) :=
      ENNReal.Tendsto.const_mul hPinv_tend (Or.inr hc_ne_top)
    have h_eq (k : ℕ) :
        (∏' C : S, (toNNReal (σ (topDownProb (restrictActivity z (Λ k)) C.1)) : ℝ≥0∞)) =
          (P k)⁻¹ := by
      rw [show (fun C : S ↦
            (toNNReal (σ (topDownProb (restrictActivity z (Λ k)) C.1)) : ℝ≥0∞)) =
          fun C : S ↦ (g k C)⁻¹ from funext fun C ↦
            coe_toNNReal_symm_topDownProb (restrictActivity z (Λ k)) C.1,
        ← ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add]
    have h_lim_eq : (∏' C : S, (toNNReal (σ (topDownProb z C.1)) : ℝ≥0∞)) =
        (∏' C : S, g_lim C)⁻¹ := by
      rw [show (fun C : S ↦ (toNNReal (σ (topDownProb z C.1)) : ℝ≥0∞)) =
          fun C : S ↦ (g_lim C)⁻¹ from funext fun C ↦ coe_toNNReal_symm_topDownProb z C.1,
        ← ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add]
    change Tendsto (fun k : ℕ ↦
        (∏ B ∈ ℬ, (toNNReal (topDownProb (restrictActivity z (Λ k)) B) : ℝ≥0∞)) *
          ∏' C : S, (toNNReal (σ (topDownProb (restrictActivity z (Λ k)) C.1)) : ℝ≥0∞))
      atTop (𝓝 (c * ∏' C : S, (toNNReal (σ (topDownProb z C.1)) : ℝ≥0∞)))
    rw [h_lim_eq]
    refine hmul.congr' ?_
    filter_upwards [(Filter.eventually_all_finset ℬ).2 fun B _ ↦ hΛ.eventually_le B] with k hk
    rw [h_eq k]
    congr 1
    exact Finset.prod_congr rfl fun B hB ↦ by rw [topDownProb_restrict_of_le z (hk B hB)]
  · exact tendsto_const_nhds

omit [NeZero d] in
/-- Inclusion-exclusion extension: convergence on finite-inclusion cylinders `{ω | ↑ℬ ⊆ ω}`
implies convergence on two-sided finite cylinders `{ω | ↑ℬ ⊆ ω ∧ Disjoint ω ↑S}`. -/
theorem tendsto_subset_inter_disjoint_finset_of_tendsto_subset {ι : Type*} {l : Filter ι}
    {P : ι → Measure (Set (HierCube d))} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Measure (Set (HierCube d))} [IsProbabilityMeasure Q]
    (hsub : ∀ ℬ : Finset (HierCube d),
      Tendsto (fun i ↦ P i {ω | (ℬ : Set (HierCube d)) ⊆ ω}) l
        (𝓝 (Q {ω | (ℬ : Set (HierCube d)) ⊆ ω})))
    (ℬ S : Finset (HierCube d)) :
    Tendsto
      (fun i ↦ P i {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (S : Set (HierCube d))}) l
      (𝓝 (Q {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (S : Set (HierCube d))})) := by
  classical
  induction S using Finset.induction generalizing ℬ with
  | empty => simpa using hsub ℬ
  | @insert C S hC ih =>
    have hdecomp (μ : Measure (Set (HierCube d))) [IsProbabilityMeasure μ] :
        (μ {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω ((insert C S : Finset _) : Set _)}).toReal =
          (μ {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)}).toReal -
            (μ {ω | ((insert C ℬ : Finset _) : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)}).toReal := by
      have hunion : {ω : Set (HierCube d) | (ℬ : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)} =
          {ω | ((insert C ℬ : Finset _) : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)} ∪
          {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω ((insert C S : Finset _) : Set _)} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Finset.coe_insert,
          Set.insert_subset_iff, Set.disjoint_insert_right]
        exact ⟨fun ⟨h1, h2⟩ ↦ if hCω : C ∈ ω then Or.inl ⟨⟨hCω, h1⟩, h2⟩ else Or.inr ⟨h1, hCω, h2⟩,
          fun h ↦ h.elim (fun ⟨⟨_, h1⟩, h2⟩ ↦ ⟨h1, h2⟩) (fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩)⟩
      have hdisj : Disjoint
          {ω : Set (HierCube d) | ((insert C ℬ : Finset _) : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)}
          {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω ((insert C S : Finset _) : Set _)} :=
        Set.disjoint_left.2 fun ω h1 h2 ↦
          Set.disjoint_right.1 h2.2 (Finset.mem_insert_self C S) (h1.1 (Finset.mem_insert_self C ℬ))
      have hm2 : MeasurableSet
          {ω : Set (HierCube d) | (ℬ : Set _) ⊆ ω ∧
            Disjoint ω ((insert C S : Finset _) : Set _)} :=
        (measurableSet_subset_finset ℬ).inter
          (measurableSet_disjoint_of_countable _ (Set.to_countable _))
      have hadd := congrArg ENNReal.toReal (measure_union (μ := μ) hdisj hm2)
      rw [← hunion, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hadd
      linarith
    rw [← ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)]
    simp_rw [hdecomp]
    exact ((ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).2
      (ih ℬ)).sub ((ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).2
      (ih (insert C ℬ)))

private lemma exists_finset_dist_lt_of_continuousMap {d : ℕ}
    (f : C(HierCube d → Bool, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset (HierCube d), ∀ x y : HierCube d → Bool,
      (∀ B ∈ s, x B = y B) → |f x - f y| < ε := by
  classical
  have hopen : ∀ x : HierCube d → Bool, ∃ s : Finset (HierCube d),
      {y : HierCube d → Bool | ∀ B ∈ s, y B = x B} ⊆ f ⁻¹' Metric.ball (f x) (ε / 2) ∧
        IsOpen {y : HierCube d → Bool | ∀ B ∈ s, y B = x B} := by
    intro x
    have hpre : IsOpen (f ⁻¹' Metric.ball (f x) (ε / 2)) :=
      Metric.isOpen_ball.preimage f.continuous
    obtain ⟨s₀, u, hu, hs₀sub⟩ := isOpen_pi_iff.1 hpre x (Metric.mem_ball_self (by positivity))
    refine ⟨s₀, fun y hy ↦ ?_, ?_⟩
    · exact hs₀sub fun B hB ↦ by
        rw [hy B (Finset.mem_coe.1 hB)]
        exact (hu B (Finset.mem_coe.1 hB)).2
    · have heq : {y : HierCube d → Bool | ∀ B ∈ s₀, y B = x B} =
          (s₀ : Set (HierCube d)).pi (fun B ↦ {x B}) := by
        ext y; simp [Set.pi]
      rw [heq]
      exact isOpen_set_pi s₀.finite_toSet fun B _ ↦ isOpen_discrete _
  let sChoice : (HierCube d → Bool) → Finset (HierCube d) := fun x ↦ (hopen x).choose
  let U : (HierCube d → Bool) → Set (HierCube d → Bool) :=
    fun x ↦ {y | ∀ B ∈ sChoice x, y B = x B}
  have hcov : (Set.univ : Set (HierCube d → Bool)) ⊆ ⋃ x, U x :=
    fun y _ ↦ Set.mem_iUnion.2 ⟨y, fun B _ ↦ rfl⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U (fun x ↦ (hopen x).choose_spec.2) hcov
  refine ⟨t.biUnion sChoice, fun y z hyz ↦ ?_⟩
  obtain ⟨x, hx_mem, hyU⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  have hx_mem' : x ∈ t := hx_mem
  have hy_ball : dist (f y) (f x) < ε / 2 :=
    Metric.mem_ball.1 ((hopen x).choose_spec.1 hyU)
  have hzU : z ∈ U x := fun B hB ↦ by
    have hBs : B ∈ t.biUnion sChoice := Finset.mem_biUnion.2 ⟨x, hx_mem', hB⟩
    rw [← hyz B hBs]
    exact hyU B hB
  have hz_ball : dist (f z) (f x) < ε / 2 :=
    Metric.mem_ball.1 ((hopen x).choose_spec.1 hzU)
  rw [← Real.dist_eq]
  exact (dist_triangle_right (f y) (f z) (f x)).trans_lt (by linarith)

private def cylExtend {d : ℕ} (s : Finset (HierCube d)) (v : s → Bool) : HierCube d → Bool :=
  fun B ↦ if h : B ∈ s then v ⟨B, h⟩ else false

private def cylSet {d : ℕ} (s : Finset (HierCube d)) (v : s → Bool) :
    Set (HierCube d → Bool) :=
  {x | ∀ B : s, x B.1 = v B}

private def posFinset {d : ℕ} (s : Finset (HierCube d)) (v : s → Bool) :
    Finset (HierCube d) := by
  classical exact s.filter fun B ↦ ∃ h : B ∈ s, v ⟨B, h⟩ = true

private def negFinset {d : ℕ} (s : Finset (HierCube d)) (v : s → Bool) :
    Finset (HierCube d) := by
  classical exact s.filter fun B ↦ ∃ h : B ∈ s, v ⟨B, h⟩ = false

private lemma measurableSet_cylSet {d : ℕ} (s : Finset (HierCube d)) (v : s → Bool) :
    MeasurableSet (cylSet s v) := by
  have heq : cylSet s v = ⋂ B : s, (fun x : HierCube d → Bool ↦ x B.1) ⁻¹' {v B} := by
    ext x; simp [cylSet]
  rw [heq]
  exact MeasurableSet.iInter fun B : s ↦
    (MeasurableSet.of_discrete (s := {v B})).preimage (measurable_pi_apply B.1)

private lemma preimage_cylSet_eq {d : ℕ} (s : Finset (HierCube d)) (v : s → Bool) :
    (trueSetMeasurableEquiv (HierCube d)).symm ⁻¹' cylSet s v =
      {ω : Set (HierCube d) | (posFinset s v : Set (HierCube d)) ⊆ ω ∧
        Disjoint ω (negFinset s v : Set (HierCube d))} := by
  classical
  ext ω
  simp only [Set.mem_preimage, cylSet, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe,
    posFinset, negFinset, Finset.mem_filter, Set.disjoint_left]
  constructor
  · intro h
    refine ⟨fun B ⟨hBs, _, hv⟩ ↦ ?_, fun B hBω ⟨hBs, _, hv⟩ ↦ ?_⟩
    · rw [← trueSetMeasurableEquiv_symm_apply_eq_true, h ⟨B, hBs⟩, hv]
    · have htrue : (trueSetMeasurableEquiv (HierCube d)).symm ω B = true :=
        (trueSetMeasurableEquiv_symm_apply_eq_true _ _ _).2 hBω
      rw [h ⟨B, hBs⟩, hv] at htrue
      exact Bool.false_ne_true htrue
  · intro ⟨hpos, hneg⟩ ⟨B, hB⟩
    cases hv : v ⟨B, hB⟩
    · exact Bool.eq_false_iff.2 fun htrue ↦
        hneg ((trueSetMeasurableEquiv_symm_apply_eq_true _ _ _).1 htrue) ⟨hB, hB, hv⟩
    · exact (trueSetMeasurableEquiv_symm_apply_eq_true _ _ _).2 (hpos B ⟨hB, hB, hv⟩)

private noncomputable def cylApprox {d : ℕ} (f : C(HierCube d → Bool, ℝ))
    (s : Finset (HierCube d)) (x : HierCube d → Bool) : ℝ :=
  ∑ v : s → Bool, (cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) x

private lemma cylApprox_eq {d : ℕ} (f : C(HierCube d → Bool, ℝ))
    (s : Finset (HierCube d)) (x : HierCube d → Bool) :
    cylApprox f s x = f (cylExtend s fun B ↦ x B.1) := by
  classical
  let v₀ : s → Bool := fun B ↦ x B.1
  have hv₀ : x ∈ cylSet s v₀ := fun _ ↦ rfl
  have hzero : ∀ v : s → Bool, v ≠ v₀ →
      (cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) x = 0 := fun v hne ↦ by
    rw [Set.indicator_of_notMem]
    intro hx; apply hne; ext B; exact (hx B).symm
  dsimp only [cylApprox]
  rw [Finset.sum_eq_single v₀ (fun v _ hne ↦ hzero v hne) (fun h ↦ absurd (Finset.mem_univ v₀) h),
    Set.indicator_of_mem hv₀]

private lemma stronglyMeasurable_cylApprox {d : ℕ} (f : C(HierCube d → Bool, ℝ))
    (s : Finset (HierCube d)) : StronglyMeasurable (cylApprox f s) := by
  classical
  change StronglyMeasurable fun x ↦
    ∑ v : s → Bool, (cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) x
  rw [show (fun x ↦ ∑ v : s → Bool, (cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) x) =
      ∑ v : s → Bool, (cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) by
    ext x; simp]
  exact Finset.stronglyMeasurable_sum Finset.univ fun v _ ↦
    stronglyMeasurable_const.indicator (measurableSet_cylSet s v)

private lemma stronglyMeasurable_and_bounded_continuousMap {d : ℕ}
    (f : C(HierCube d → Bool, ℝ)) :
    StronglyMeasurable (f : (HierCube d → Bool) → ℝ) ∧
      ∃ M : ℝ, ∀ x : HierCube d → Bool, ‖f x‖ ≤ M := by
  choose s hs using fun n : ℕ ↦
    exists_finset_dist_lt_of_continuousMap f (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))
  have htend : ∀ x : HierCube d → Bool,
      Tendsto (fun n : ℕ ↦ cylApprox f (s n) x) atTop (𝓝 (f x)) := fun x ↦ by
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm, cylApprox_eq]
    have hlt := hs n x (cylExtend (s n) fun B ↦ x B.1) fun B hB ↦ by simp [cylExtend, hB]
    have hinv : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (N + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    exact hlt.trans (hinv.trans_lt hN)
  have hsm : StronglyMeasurable (f : (HierCube d → Bool) → ℝ) :=
    stronglyMeasurable_of_tendsto atTop (fun n ↦ stronglyMeasurable_cylApprox f (s n))
      (tendsto_pi_nhds.2 htend)
  have hc : IsCompact (Set.range fun x : HierCube d → Bool ↦ ‖f x‖) :=
    isCompact_range f.continuous.norm
  obtain ⟨M, hM⟩ := hc.bddAbove
  exact ⟨hsm, M, fun x ↦ hM ⟨x, rfl⟩⟩

omit [NeZero d] in
/-- Weak convergence of probability measures on `Set (HierCube d)` with respect to
continuous observables on `{0, 1}^{HierCube d}` equipped with the product topology, deduced from
convergence of all finite-inclusion cylinder probabilities. -/
theorem tendsto_integral_continuousMap_of_tendsto_subset_finset {ι : Type*} {l : Filter ι}
    {P : ι → Measure (Set (HierCube d))} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Measure (Set (HierCube d))} [IsProbabilityMeasure Q]
    (hsub : ∀ ℬ : Finset (HierCube d),
      Tendsto (fun i ↦ P i {ω | (ℬ : Set (HierCube d)) ⊆ ω}) l
        (𝓝 (Q {ω | (ℬ : Set (HierCube d)) ⊆ ω})))
    (f : C(HierCube d → Bool, ℝ)) :
    Tendsto
      (fun i ↦ ∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω) ∂(P i)) l
      (𝓝 (∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω) ∂Q)) := by
  classical
  let e := trueSetMeasurableEquiv (HierCube d)
  obtain ⟨hf_sm, M, hM⟩ := stronglyMeasurable_and_bounded_continuousMap f
  have hf_int (μ : Measure (Set (HierCube d))) [IsProbabilityMeasure μ] :
      Integrable (fun ω ↦ f (e.symm ω)) μ :=
    Integrable.of_bound (hf_sm.comp_measurable e.symm.measurable).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ hM (e.symm ω))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨s, hs⟩ := exists_finset_dist_lt_of_continuousMap f (by positivity : 0 < ε / 4)
  let G : Measure (Set (HierCube d)) → ℝ := fun μ ↦ ∫ ω, cylApprox f s (e.symm ω) ∂μ
  let F : Measure (Set (HierCube d)) → ℝ := fun μ ↦ ∫ ω, f (e.symm ω) ∂μ
  have hg_int (μ : Measure (Set (HierCube d))) [IsProbabilityMeasure μ] :
      Integrable (fun ω ↦ cylApprox f s (e.symm ω)) μ :=
    Integrable.of_bound
      ((stronglyMeasurable_cylApprox f s).comp_measurable e.symm.measurable).aestronglyMeasurable M
      (Eventually.of_forall fun ω ↦ by rw [cylApprox_eq]; exact hM _)
  have happrox (μ : Measure (Set (HierCube d))) [IsProbabilityMeasure μ] :
      |F μ - G μ| ≤ ε / 4 := by
    change |∫ ω, f (e.symm ω) ∂μ - ∫ ω, cylApprox f s (e.symm ω) ∂μ| ≤ ε / 4
    rw [← integral_sub (hf_int μ) (hg_int μ)]
    refine abs_integral_le_integral_abs.trans ?_
    calc ∫ ω, |f (e.symm ω) - cylApprox f s (e.symm ω)| ∂μ
        ≤ ∫ _ω, ε / 4 ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
            (integrable_const _) (Eventually.of_forall fun ω ↦ ?_)
          dsimp only; rw [cylApprox_eq]
          exact (hs (e.symm ω) (cylExtend s fun B ↦ e.symm ω B.1) fun B hB ↦ by
            simp [cylExtend, hB]).le
      _ = ε / 4 := by simp [measureReal_def]
  have hG_eq (μ : Measure (Set (HierCube d))) [IsProbabilityMeasure μ] :
      G μ = ∑ v : s → Bool,
        (μ {ω | (posFinset s v : Set (HierCube d)) ⊆ ω ∧
          Disjoint ω (negFinset s v : Set (HierCube d))}).toReal * f (cylExtend s v) := by
    dsimp only [G, cylApprox]
    have hterm_int : ∀ v : s → Bool,
        Integrable (fun ω ↦ (cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) (e.symm ω)) μ :=
      fun v ↦ (integrable_const _).indicator
        ((measurableSet_cylSet s v).preimage e.symm.measurable)
    rw [MeasureTheory.integral_finsetSum Finset.univ fun v _ ↦ hterm_int v]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hpre_m : MeasurableSet (e.symm ⁻¹' cylSet s v) :=
      (measurableSet_cylSet s v).preimage e.symm.measurable
    change ∫ ω, (e.symm ⁻¹' cylSet s v).indicator (fun _ ↦ f (cylExtend s v)) ω ∂μ = _
    rw [integral_indicator_const _ hpre_m, preimage_cylSet_eq s v, smul_eq_mul, measureReal_def]
  have hG_tend : Tendsto (fun i ↦ G (P i)) l (𝓝 (G Q)) := by
    simp_rw [hG_eq]
    refine tendsto_finsetSum Finset.univ fun v _ ↦
      ((ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).2
        (tendsto_subset_inter_disjoint_finset_of_tendsto_subset hsub
          (posFinset s v) (negFinset s v))).mul_const (f (cylExtend s v))
  filter_upwards [Metric.tendsto_nhds.1 hG_tend (ε / 4) (by positivity)] with i hi
  rw [Real.dist_eq] at hi ⊢
  have h1 : |F (P i) - G (P i)| ≤ ε / 4 := happrox (P i)
  have h2 : |G Q - F Q| ≤ ε / 4 := abs_sub_comm (F Q) (G Q) ▸ happrox Q
  calc |F (P i) - F Q|
      = |(F (P i) - G (P i)) + ((G (P i) - G Q) + (G Q - F Q))| := by ring_nf
    _ ≤ |F (P i) - G (P i)| + |(G (P i) - G Q) + (G Q - F Q)| := abs_add_le _ _
    _ ≤ |F (P i) - G (P i)| + (|G (P i) - G Q| + |G Q - F Q|) :=
        add_le_add le_rfl (abs_add_le _ _)
    _ < ε / 4 + (ε / 4 + ε / 4) := by linarith
    _ < ε := by linarith

omit [NeZero d] in
/-- Pushforward formulation of `tendsto_integral_continuousMap_of_tendsto_subset_finset` as
weak convergence on `(HierCube d → Bool)` with the product topology. -/
theorem tendsto_map_integral_continuousMap_of_tendsto_subset_finset {ι : Type*} {l : Filter ι}
    {P : ι → Measure (Set (HierCube d))} [∀ i, IsProbabilityMeasure (P i)]
    {Q : Measure (Set (HierCube d))} [IsProbabilityMeasure Q]
    (hsub : ∀ ℬ : Finset (HierCube d),
      Tendsto (fun i ↦ P i {ω | (ℬ : Set (HierCube d)) ⊆ ω}) l
        (𝓝 (Q {ω | (ℬ : Set (HierCube d)) ⊆ ω})))
    (f : C(HierCube d → Bool, ℝ)) :
    Tendsto
      (fun i ↦ ∫ x, f x ∂((P i).map (trueSetMeasurableEquiv (HierCube d)).symm)) l
      (𝓝 (∫ x, f x ∂(Q.map (trueSetMeasurableEquiv (HierCube d)).symm))) := by
  have hf_sm := (stronglyMeasurable_and_bounded_continuousMap f).1
  have heq (μ : Measure (Set (HierCube d))) :
      ∫ x, f x ∂(μ.map (trueSetMeasurableEquiv (HierCube d)).symm) =
        ∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω) ∂μ :=
    integral_map (trueSetMeasurableEquiv (HierCube d)).symm.measurable.aemeasurable
      hf_sm.aestronglyMeasurable
  simp_rw [heq]
  exact tendsto_integral_continuousMap_of_tendsto_subset_finset hsub f

/-- Remark after Lemma `lem:convergence-void-weak`: the truncated finite-volume Gibbs measures
`truncGibbsMeasure z Λ n` always converge weakly on `HierCube d → Bool` to
`hierMeasure (topDownProb (restrictActivity z Λ))` as `n → ∞`. -/
theorem tendsto_truncGibbsMeasure_integral_continuousMap (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (f : C(HierCube d → Bool, ℝ)) :
    Tendsto
      (fun n : ℤ ↦
        ∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω) ∂(truncGibbsMeasure z Λ n))
      atTop
      (𝓝 (∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω)
        ∂(hierMeasure (topDownProb (restrictActivity z Λ))))) :=
  tendsto_integral_continuousMap_of_tendsto_subset_finset
    (tendsto_truncGibbsMeasure_subset_finset z Λ) f

/-- Pushforward weak convergence of `truncGibbsMeasure z Λ n` on `HierCube d → Bool`. -/
theorem tendsto_map_truncGibbsMeasure_integral_continuousMap (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (f : C(HierCube d → Bool, ℝ)) :
    Tendsto
      (fun n : ℤ ↦
        ∫ x, f x ∂((truncGibbsMeasure z Λ n).map (trueSetMeasurableEquiv (HierCube d)).symm))
      atTop
      (𝓝 (∫ x, f x ∂((hierMeasure (topDownProb (restrictActivity z Λ))).map
        (trueSetMeasurableEquiv (HierCube d)).symm))) :=
  tendsto_map_integral_continuousMap_of_tendsto_subset_finset
    (tendsto_truncGibbsMeasure_subset_finset z Λ) f

/-- Remark after Proposition `prop:condensation`: along any exhausting sequence `Λ`,
`finiteVolGibbsMeasure z (Λ k)` converges weakly on `HierCube d → Bool` to
`hierMeasure (topDownProb z)`. -/
theorem tendsto_finiteVolGibbsMeasure_integral_continuousMap (z : HierCube d → ℝ≥0)
    {Λ : ℕ → HierCube d} (hΛ : IsExhaustingCubeSeq Λ) (f : C(HierCube d → Bool, ℝ)) :
    Tendsto
      (fun k : ℕ ↦
        ∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω) ∂(finiteVolGibbsMeasure z (Λ k)))
      atTop
      (𝓝 (∫ ω, f ((trueSetMeasurableEquiv (HierCube d)).symm ω)
        ∂(hierMeasure (topDownProb z)))) :=
  tendsto_integral_continuousMap_of_tendsto_subset_finset
    (tendsto_finiteVolGibbsMeasure_subset_finset z hΛ) f

/-- When `z` fails `SatisfiesCondCond z`, `finiteVolGibbsMeasure z (Λ k)` is the unique
finite-volume Gibbs measure for `restrictActivity z (Λ k)` (via `SatisfiesFragCond z`) and
converges weakly to `Measure.dirac ∅` (`main.tex` line 460 & line 1077). -/
theorem tendsto_finiteVolGibbsMeasure_integral_continuousMap_dirac_empty
    {z : HierCube d → ℝ≥0} (h₁ : SatisfiesFragCond z) (h₂ : ¬SatisfiesCondCond z)
    {Λ : ℕ → HierCube d} (hΛ : IsExhaustingCubeSeq Λ) (f : C(HierCube d → Bool, ℝ)) :
    (∀ k : ℕ, gibbsMeasures (restrictActivity z (Λ k)) = {finiteVolGibbsMeasure z (Λ k)}) ∧
      Tendsto
        (fun k : ℕ ↦ ∫ ω,
          f ((trueSetMeasurableEquiv (HierCube d)).symm ω) ∂(finiteVolGibbsMeasure z (Λ k)))
        atTop (𝓝 (f ((trueSetMeasurableEquiv (HierCube d)).symm ∅))) := by
  have hns : ∃ B : HierCube d, ¬Summable (fun B' : blocksAbove B ↦ (topDownProb z B'.1 : ℝ)) := by
    by_contra hall; push Not at hall; apply h₂; rw [satisfiesCondCond_def]; intro B
    exact (summable_blocksAbove_topDownProb_iff_effActivity z B).1 (hall B)
  obtain ⟨B, hB⟩ := hns
  have hdirac : hierMeasure (topDownProb z) = Measure.dirac ∅ :=
    hierMeasure_eq_dirac_empty_of_not_summable hB
  have hweak := tendsto_finiteVolGibbsMeasure_integral_continuousMap z hΛ f
  rw [hdirac, integral_dirac] at hweak
  exact ⟨fun k ↦ gibbsMeasures_restrictActivity h₁ (Λ k), hweak⟩

end WeakConvergence

end Papers.arxiv_2406_06249
