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

public import Papers.arxiv_2406_06249.Existence

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Truncated Finite-Volume Gibbs Measures and Downward-Cutoff Convergence

This module formalizes the two-sidedly truncated finite-volume Gibbs measures
`truncGibbsMeasure z Λ n` on hierarchical dyadic cubes, their explicit point-mass distribution on
configurations in `blocksBelow Λ`, and the downward-cutoff convergence lemmas (`n → ∞`) for void
probabilities, finite-inclusion cylinders, and `finitePFBlocks z Λ` void and complement events,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_06249.satisfiesCondCond_restrictActivity`,
  `Papers.arxiv_2406_06249.truncGibbsMeasure`,
  `Papers.arxiv_2406_06249.isGibbsMeasure_truncGibbsMeasure`,
  `Papers.arxiv_2406_06249.gibbsMeasures_restrictTruncActivity`,
  `Papers.arxiv_2406_06249.truncGibbsMeasure_singleton_finset`,
  `Papers.arxiv_2406_06249.truncGibbsMeasure_singleton_set`: two-sidedly truncated Gibbs measure
  and its explicit finite-volume point-mass distribution.
* `Papers.arxiv_2406_06249.tendsto_truncGibbsMeasure_empty`,
  `Papers.arxiv_2406_06249.tendsto_truncGibbsMeasure_subset_finset`,
  `Papers.arxiv_2406_06249.tendsto_truncGibbsMeasure_disjoint_finitePFBlocks`,
  `Papers.arxiv_2406_06249.tendsto_truncGibbsMeasure_subset_finitePFBlocks`: void, cylinder,
  and `finitePFBlocks` convergence as the downward scale cutoff `n → ∞`.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v2`), Sections 2.2 (truncated point-mass formula) and 3.2
(`\label{lem:convergence-void-weak}` and `\label{lem:convergence-F-void}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

section TruncatedGibbsMeasure

variable {d : ℕ} [NeZero d]

/-- Upward-restricted activities always satisfy the condensation condition. -/
theorem satisfiesCondCond_restrictActivity (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    SatisfiesCondCond (restrictActivity z Λ) := by
  rw [satisfiesCondCond_def]; intro B
  rw [summable_blocksAbove_effActivity_iff_cube _ B Λ.parent,
    show (fun B' : blocksAbove Λ.parent ↦ effActivity (restrictActivity z Λ) B'.1) = fun _ ↦ 0 from
      funext fun B' ↦ effActivity_restrict_of_not_le z
        (not_le_of_gt (lt_of_lt_of_le Λ.lt_parent (mem_blocksAbove.1 B'.2)))]
  exact summable_zero

/-- The Gibbs measure for the two-sidedly truncated activity `restrictTruncActivity z Λ n`. -/
noncomputable def truncGibbsMeasure (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ) :
    Measure (Set (HierCube d)) :=
  hierMeasure (topDownProb (restrictTruncActivity z Λ n))

/-- Definitional expansion of `truncGibbsMeasure`. -/
theorem truncGibbsMeasure_def (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ) :
    truncGibbsMeasure z Λ n = hierMeasure (topDownProb (restrictTruncActivity z Λ n)) := by
  rw [truncGibbsMeasure]

/-- `truncGibbsMeasure z Λ n` is a probability measure. -/
instance instIsProbabilityMeasureTruncGibbsMeasure (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) : IsProbabilityMeasure (truncGibbsMeasure z Λ n) := by
  rw [truncGibbsMeasure_def]; infer_instance

/-- `truncGibbsMeasure z Λ n` is a GNZ Gibbs measure for `restrictTruncActivity z Λ n`. -/
theorem isGibbsMeasure_truncGibbsMeasure (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ) :
    IsGibbsMeasure (restrictTruncActivity z Λ n) (truncGibbsMeasure z Λ n) := by
  rw [truncGibbsMeasure_def]
  refine isGibbsMeasure_hierMeasure_topDownProb
    ((satisfiesFragCond_def _).2 fun C htop ↦
      absurd htop (partitionFn_restrictTrunc_lt_top z Λ C n).ne) ?_
  rw [restrictTruncActivity_eq_restrict_trunc]
  exact satisfiesCondCond_restrictActivity (truncActivity z n) Λ

/-- `truncGibbsMeasure z Λ n` is the unique GNZ Gibbs measure for `restrictTruncActivity z Λ n`. -/
theorem gibbsMeasures_restrictTruncActivity (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ) :
    gibbsMeasures (restrictTruncActivity z Λ n) = {truncGibbsMeasure z Λ n} := by
  rw [truncGibbsMeasure_def]
  refine gibbsMeasures_eq_singleton
    ((satisfiesFragCond_def _).2 fun C htop ↦
      absurd htop (partitionFn_restrictTrunc_lt_top z Λ C n).ne) ?_
  rw [restrictTruncActivity_eq_restrict_trunc]
  exact satisfiesCondCond_restrictActivity (truncActivity z n) Λ

omit [NeZero d] in
private lemma measurableSet_singleton_set (S : Set (HierCube d)) :
    MeasurableSet ({S} : Set (Set (HierCube d))) := by
  rw [show ({S} : Set (Set (HierCube d))) =
      {ω | Disjoint ω Sᶜ} ∩ ⋂ B ∈ S, {ω | B ∈ ω} by
    ext ω; simp only [mem_singleton_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      Set.disjoint_compl_right_iff_subset]
    exact ⟨by rintro rfl; exact ⟨Subset.rfl, fun _ h ↦ h⟩,
      fun ⟨h1, h2⟩ ↦ Subset.antisymm h1 fun B hB ↦ h2 B hB⟩]
  exact (measurableSet_disjoint_of_countable _ (Set.to_countable _)).inter
    (MeasurableSet.biInter (Set.to_countable _) fun B _ ↦ measurableSet_mem B)

private lemma truncGibbsMeasure_not_subset_truncBlocksBelow (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (n : ℤ) :
    truncGibbsMeasure z Λ n {ω | ¬ω ⊆ (truncBlocksBelow Λ (-n) : Set (HierCube d))} = 0 := by
  have hsub : {ω : Set (HierCube d) | ¬ω ⊆ (truncBlocksBelow Λ (-n) : Set (HierCube d))} ⊆
      ⋃ B : {B : HierCube d // B ∉ truncBlocksBelow Λ (-n)}, {ω | B.1 ∈ ω} := fun ω hω ↦ by
    obtain ⟨B, hBω, hBT⟩ := Set.not_subset.1 hω
    exact Set.mem_iUnion.2 ⟨⟨B, hBT⟩, hBω⟩
  refine measure_mono_null hsub (measure_iUnion_null fun B ↦ le_antisymm ?_ zero_le)
  refine ((isGibbsMeasure_truncGibbsMeasure z Λ n).measure_mem_le B.1).trans ?_
  have hnot : ¬(B.1 ≤ Λ ∧ -n ≤ B.1.scale) := by simpa only [mem_truncBlocksBelow] using B.2
  simp [restrictTruncActivity_def, hnot]

/-- Explicit point-mass formula for `truncGibbsMeasure z Λ n` on finite configurations in `Λ`. -/
theorem truncGibbsMeasure_singleton_finset (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ)
    {ℬ : Finset (HierCube d)} (hℬ : (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ) :
    truncGibbsMeasure z Λ n {(ℬ : Set (HierCube d))} =
      if IsNonOverlap (ℬ : Set (HierCube d)) then
        (∏ B ∈ ℬ, (truncActivity z n B : ℝ≥0∞)) / partitionFn (truncActivity z n) Λ
      else 0 := by
  have hG := isGibbsMeasure_truncGibbsMeasure z Λ n
  have hm_emp : MeasurableSet ({(∅ : Set (HierCube d))} : Set (Set (HierCube d))) :=
    measurableSet_singleton_set ∅
  have h0 := hG.measure_disjoint_intersectBlocks_eq Λ hm_emp
  have h_emp_lhs : {ω : Set (HierCube d) |
      Disjoint ω (intersectBlocks Λ) ∧ ω \ blocksBelow Λ ∈ ({(∅ : Set _)} : Set _)} =
      {(∅ : Set (HierCube d))} := by
    ext ω; simp only [mem_ofPred_eq, mem_singleton_iff, Set.sdiff_eq_empty]
    refine ⟨fun ⟨hd, hsub⟩ ↦ Subset.antisymm (fun C hC ↦ False.elim <|
      Set.disjoint_left.1 hd hC (by
        rw [intersectBlocks_eq_union_above_below]; exact Or.inr (hsub hC))) (empty_subset _),
      by rintro rfl; simp⟩
  have h_emp_rhs : truncGibbsMeasure z Λ n
      {ω | Disjoint ω (blocksStrictAbove Λ) ∧ ω \ blocksBelow Λ ∈ ({(∅ : Set _)} : Set _)} = 1 := by
    refine le_antisymm prob_le_one ?_
    have hfull : truncGibbsMeasure z Λ n
        {ω | ω ⊆ (truncBlocksBelow Λ (-n) : Set (HierCube d))} = 1 :=
      (prob_compl_eq_zero_iff (by
        rw [show {ω : Set (HierCube d) | ω ⊆ (truncBlocksBelow Λ (-n) : Set _)} =
            {ω | Disjoint ω (truncBlocksBelow Λ (-n) : Set _)ᶜ} by
          ext ω; simp [Set.disjoint_compl_right_iff_subset]]
        exact measurableSet_disjoint_of_countable _ (Set.to_countable _))).1
        (truncGibbsMeasure_not_subset_truncBlocksBelow z Λ n)
    rw [← hfull]; refine measure_mono fun ω hω ↦ ?_
    have hsub : ω ⊆ blocksBelow Λ := fun C hC ↦
      mem_blocksBelow.2 (mem_truncBlocksBelow.1 (hω hC)).1
    exact ⟨(disjoint_blocksStrictAbove_blocksBelow Λ).symm.mono_left hsub,
      Set.sdiff_eq_empty.2 hsub⟩
  rw [h_emp_lhs, h_emp_rhs, mul_one, restrictTruncActivity_eq_restrict_trunc,
    partitionFn_restrict_of_le (truncActivity z n) le_rfl] at h0
  have hgnz := hG.gnz_finset ℬ hm_emp
  have hlhs : {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω ∧
      ω \ (ℬ : Set (HierCube d)) ∈ ({(∅ : Set _)} : Set _)} = {(ℬ : Set (HierCube d))} := by
    ext ω; simp only [mem_ofPred_eq, mem_singleton_iff, Set.sdiff_eq_empty]
    exact ⟨fun ⟨h1, h2⟩ ↦ Subset.antisymm h2 h1, by rintro rfl; exact ⟨Subset.rfl, Subset.rfl⟩⟩
  have hrhs : {ω : Set (HierCube d) | Disjoint ω (intersectBlocksSet (ℬ : Set (HierCube d))) ∧
      ω \ (ℬ : Set (HierCube d)) ∈ ({(∅ : Set _)} : Set _)} = {(∅ : Set (HierCube d))} := by
    ext ω; simp only [mem_ofPred_eq, mem_singleton_iff, Set.sdiff_eq_empty]
    refine ⟨fun ⟨hd, hsub⟩ ↦ Subset.antisymm (fun C hC ↦ False.elim <|
      Set.disjoint_left.1 hd hC (mem_intersectBlocksSet.2
        ⟨C, hsub hC, fun h ↦ C.toSet_nonempty.ne_empty (disjoint_self.1 h)⟩)) (empty_subset _),
      by rintro rfl; simp⟩
  rw [hlhs, hrhs, h0] at hgnz; rw [hgnz]
  split_ifs with hno
  · rw [div_eq_mul_inv]; congr 1; refine Finset.prod_congr rfl fun B hB ↦ ?_
    rw [restrictTruncActivity_eq_restrict_trunc,
      restrictActivity_of_le _ (mem_blocksBelow.1 (hℬ hB))]
  · simp

/-- Explicit point-mass formula for `truncGibbsMeasure z Λ n` on non-overlapping cube
configurations contained in `blocksBelow Λ`. -/
theorem truncGibbsMeasure_singleton_set_of_isNonOverlap (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) {S : Set (HierCube d)} (hS : S ⊆ blocksBelow Λ) (hno : IsNonOverlap S) :
    truncGibbsMeasure z Λ n {S} =
      (∏' B : S, (truncActivity z n B.1 : ℝ≥0∞)) / partitionFn (truncActivity z n) Λ := by
  classical
  by_cases hfin : S.Finite
  · let ℬ := hfin.toFinset
    have hcoe : (ℬ : Set (HierCube d)) = S := hfin.coe_toFinset
    have heq := truncGibbsMeasure_singleton_finset z Λ n (hcoe.symm ▸ hS)
    have hno' : IsNonOverlap (ℬ : Set (HierCube d)) := hcoe ▸ hno
    rw [← hcoe, heq, ite_eq_left_iff.2 fun h ↦ absurd hno' h]
    congr 1
    exact (Finset.tprod_subtype' ℬ fun B ↦ (truncActivity z n B : ℝ≥0∞)).symm
  · have hex : ∃ B₀ ∈ S, B₀.scale < -n := by
      by_contra hall; push Not at hall
      exact hfin ((truncBlocksBelow Λ (-n)).finite_toSet.subset fun B hB ↦
        mem_truncBlocksBelow.2 ⟨mem_blocksBelow.1 (hS hB), hall B hB⟩)
    obtain ⟨B₀, hB₀, hlt⟩ := hex
    have hlhs : truncGibbsMeasure z Λ n {S} = 0 :=
      le_antisymm (((measure_mono fun ω (hω : ω ∈ ({S} : Set _)) ↦ by
        rw [mem_singleton_iff] at hω; exact hω ▸ hB₀).trans
        ((isGibbsMeasure_truncGibbsMeasure z Λ n).measure_mem_le B₀)).trans_eq
        (by simp [restrictTruncActivity_of_lt z Λ hlt])) zero_le
    have htprod : (∏' B : S, (truncActivity z n B.1 : ℝ≥0∞)) = 0 := by
      refine HasProd.tprod_eq (tendsto_const_nhds.congr' ?_)
      filter_upwards [Filter.eventually_ge_atTop ({⟨B₀, hB₀⟩} : Finset S)] with s hs
      exact (Finset.prod_eq_zero (hs (Finset.mem_singleton_self _))
        (by simp [truncActivity_of_lt z hlt])).symm
    rw [hlhs, htprod, ENNReal.zero_div]

/-- Vanishing point-mass formula for `truncGibbsMeasure z Λ n` on overlapping configurations
contained in `blocksBelow Λ`. -/
theorem truncGibbsMeasure_singleton_set_of_not_isNonOverlap (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) {S : Set (HierCube d)} (hS : S ⊆ blocksBelow Λ) (hno : ¬IsNonOverlap S) :
    truncGibbsMeasure z Λ n {S} = 0 := by
  classical
  by_cases hfin : S.Finite
  · let ℬ := hfin.toFinset
    have hcoe : (ℬ : Set (HierCube d)) = S := hfin.coe_toFinset
    have heq := truncGibbsMeasure_singleton_finset z Λ n (hcoe.symm ▸ hS)
    have hno' : ¬IsNonOverlap (ℬ : Set (HierCube d)) := hcoe ▸ hno
    rw [← hcoe, heq, ite_eq_right_iff.2 fun h ↦ absurd h hno']
  · have hex : ∃ B₀ ∈ S, B₀.scale < -n := by
      by_contra hall; push Not at hall
      exact hfin ((truncBlocksBelow Λ (-n)).finite_toSet.subset fun B hB ↦
        mem_truncBlocksBelow.2 ⟨mem_blocksBelow.1 (hS hB), hall B hB⟩)
    obtain ⟨B₀, hB₀, hlt⟩ := hex
    exact le_antisymm (((measure_mono fun ω (hω : ω ∈ ({S} : Set _)) ↦ by
      rw [mem_singleton_iff] at hω; exact hω ▸ hB₀).trans
      ((isGibbsMeasure_truncGibbsMeasure z Λ n).measure_mem_le B₀)).trans_eq
      (by simp [restrictTruncActivity_of_lt z Λ hlt])) zero_le

/-- Explicit point-mass formula for `truncGibbsMeasure z Λ n` on arbitrary cube configurations
contained in `blocksBelow Λ`. -/
theorem truncGibbsMeasure_singleton_set (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ)
    {S : Set (HierCube d)} [Decidable (IsNonOverlap S)] (hS : S ⊆ blocksBelow Λ) :
    truncGibbsMeasure z Λ n {S} =
      if IsNonOverlap S then
        (∏' B : S, (truncActivity z n B.1 : ℝ≥0∞)) / partitionFn (truncActivity z n) Λ
      else 0 := by
  split_ifs with hno
  · exact truncGibbsMeasure_singleton_set_of_isNonOverlap z Λ n hS hno
  · exact truncGibbsMeasure_singleton_set_of_not_isNonOverlap z Λ n hS hno

end TruncatedGibbsMeasure

section TruncationConvergence

variable {d : ℕ} [NeZero d]

/-- As `n → ∞`, the void probability `truncGibbsMeasure z Λ n {∅}` converges to
`(partitionFn z Λ)⁻¹`. -/
theorem tendsto_truncGibbsMeasure_empty (z : HierCube d → ℝ≥0) (Λ : HierCube d) :
    Filter.Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {(∅ : Set (HierCube d))})
      Filter.atTop (nhds (partitionFn z Λ)⁻¹) := by
  have heq : (fun n : ℤ ↦ truncGibbsMeasure z Λ n {(∅ : Set (HierCube d))}) =
      fun n : ℤ ↦ (partitionFn (truncActivity z n) Λ)⁻¹ := funext fun n ↦ by
    simpa [isNonOverlap_empty, div_eq_mul_inv] using
      truncGibbsMeasure_singleton_finset z Λ n (ℬ := ∅) (by simp)
  rw [heq]
  exact (continuous_inv.tendsto _).comp (partitionFn_trunc_tendsto z Λ)

private lemma tendsto_finset_prod_nnreal {ι α : Type*} (l : Filter ι) (s : Finset α)
    (f : α → ι → ℝ≥0) {g : α → ℝ≥0} (hf : ∀ a ∈ s, Tendsto (f a) l (𝓝 (g a))) :
    Tendsto (fun i ↦ ∏ a ∈ s, f a i) l (𝓝 (∏ a ∈ s, g a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- As `n → ∞`, every finite-inclusion cylinder probability under `truncGibbsMeasure z Λ n`
converges to the corresponding cylinder probability under
`hierMeasure (topDownProb (restrictActivity z Λ))`. -/
theorem tendsto_truncGibbsMeasure_subset_finset (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (ℬ : Finset (HierCube d)) :
    Filter.Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | (ℬ : Set (HierCube d)) ⊆ ω})
      Filter.atTop
      (nhds (hierMeasure (topDownProb (restrictActivity z Λ))
        {ω | (ℬ : Set (HierCube d)) ⊆ ω})) := by
  classical
  simp_rw [truncGibbsMeasure_def, hierMeasure_subset_finset]
  split_ifs with hno
  · let S := blocksStrictAboveSet (ℬ : Set (HierCube d))
    have hSfin : (S ∩ blocksBelow Λ).Finite := by
      refine (ℬ.finite_toSet.biUnion fun B _ ↦
        blocksAbove_inter_blocksBelow_finite B Λ).subset fun D ⟨hDS, hDΛ⟩ ↦ ?_
      obtain ⟨B, hB, hBD⟩ := mem_blocksStrictAboveSet.1 hDS
      exact Set.mem_biUnion hB ⟨mem_blocksAbove.2 hBD.le, hDΛ⟩
    let F := hSfin.toFinset
    have hsplit (rho : HierCube d → unitInterval) (hrho : ∀ D, ¬D ≤ Λ → rho D = 0) :
        (∏ B ∈ ℬ, (toNNReal (rho B) : ℝ≥0∞)) *
          (∏' B' : blocksStrictAboveSet (ℬ : Set (HierCube d)),
            (toNNReal (σ (rho B'.1)) : ℝ≥0∞)) =
        ((∏ B ∈ ℬ, toNNReal (rho B)) * ∏ D ∈ F, toNNReal (σ (rho D)) : ℝ≥0) := by
      have hunion : S = (F : Set (HierCube d)) ∪ (S \ blocksBelow Λ) := by
        ext D; simp only [F, Finite.coe_toFinset, mem_union, mem_inter_iff, Set.mem_sdiff]; tauto
      have hdisj : Disjoint (F : Set (HierCube d)) (S \ blocksBelow Λ) :=
        Set.disjoint_left.2 fun D hDF hDs ↦ hDs.2 (hSfin.mem_toFinset.1 hDF).2
      rw [show (∏' B' : blocksStrictAboveSet (ℬ : Set (HierCube d)),
            (toNNReal (σ (rho B'.1)) : ℝ≥0∞)) = ∏' B' : S, (toNNReal (σ (rho B'.1)) : ℝ≥0∞)
          from rfl,
        tprod_congr_set_coe (fun D ↦ (toNNReal (σ (rho D)) : ℝ≥0∞)) hunion,
        ennreal_tprod_union_of_disjoint_of_le_one
          (f := fun D ↦ (toNNReal (σ (rho D)) : ℝ≥0∞))
          (fun D ↦ ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1
            ((unitInterval.coe_toNNReal _).symm ▸ unitInterval.le_one (σ (rho D))))) hdisj,
        show (fun D : ↑(S \ blocksBelow Λ) ↦ (toNNReal (σ (rho D.1)) : ℝ≥0∞)) = fun _ ↦ 1 from
          funext fun D ↦ by rw [hrho D.1 (mem_blocksBelow.not.1 D.2.2)]; simp,
        tprod_one, mul_one, Finset.tprod_subtype' F fun D ↦ (toNNReal (σ (rho D)) : ℝ≥0∞)]
      push_cast; rfl
    have heq_n (n : ℤ) := hsplit (topDownProb (restrictTruncActivity z Λ n)) fun D hD ↦ by
      rw [restrictTruncActivity_eq_restrict_trunc]; exact topDownProb_restrict_of_not_le _ hD
    have heq_lim := hsplit (topDownProb (restrictActivity z Λ)) fun D hD ↦
      topDownProb_restrict_of_not_le z hD
    simp_rw [heq_n]
    rw [heq_lim]
    have hcont_toNN : Continuous unitInterval.toNNReal :=
      continuous_induced_rng.2 continuous_subtype_val
    have h1 : Tendsto (fun n : ℤ ↦ ∏ B ∈ ℬ, toNNReal (topDownProb (restrictTruncActivity z Λ n) B))
        atTop (𝓝 (∏ B ∈ ℬ, toNNReal (topDownProb (restrictActivity z Λ) B))) :=
      tendsto_finset_prod_nnreal atTop ℬ _ fun B _ ↦
        (hcont_toNN.tendsto _).comp (tendsto_restrictTrunc_topDownProb z Λ B)
    have h2 : Tendsto
        (fun n : ℤ ↦ ∏ D ∈ F, toNNReal (σ (topDownProb (restrictTruncActivity z Λ n) D)))
        atTop (𝓝 (∏ D ∈ F, toNNReal (σ (topDownProb (restrictActivity z Λ) D)))) :=
      tendsto_finset_prod_nnreal atTop F _ fun D _ ↦
        ((hcont_toNN.comp continuous_symm).tendsto _).comp (tendsto_restrictTrunc_topDownProb z Λ D)
    exact (ENNReal.continuous_coe.tendsto _).comp (h1.mul h2)
  · exact tendsto_const_nhds

private lemma tendsto_truncGibbsMeasure_subset_inter_disjoint_finset (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (ℬ S : Finset (HierCube d)) :
    Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n
        {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (S : Set (HierCube d))})
      atTop
      (𝓝 (hierMeasure (topDownProb (restrictActivity z Λ))
        {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (S : Set (HierCube d))})) := by
  classical
  induction S using Finset.induction generalizing ℬ with
  | empty => simpa using tendsto_truncGibbsMeasure_subset_finset z Λ ℬ
  | @insert C S hC ih =>
    have hdecomp (μ : Measure (Set (HierCube d))) [IsProbabilityMeasure μ] :
        (μ {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω ((insert C S : Finset _) : Set _)}).toReal =
          (μ {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)}).toReal -
            (μ {ω | ((insert C ℬ : Finset _) : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)}).toReal := by
      have hunion : {ω : Set (HierCube d) | (ℬ : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)} =
          {ω | ((insert C ℬ : Finset _) : Set _) ⊆ ω ∧ Disjoint ω (S : Set _)} ∪
          {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω ((insert C S : Finset _) : Set _)} := by
        ext ω; simp only [mem_ofPred_eq, mem_union, Finset.coe_insert, Set.insert_subset_iff,
          Set.disjoint_insert_right]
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

private lemma truncGibbsMeasure_subset_set (z : HierCube d → ℝ≥0) (Λ : HierCube d) (n : ℤ)
    (S : Set (HierCube d)) :
    truncGibbsMeasure z Λ n {ω | ω ⊆ S} =
      partitionFn (S.indicator (truncActivity z n)) Λ / partitionFn (truncActivity z n) Λ := by
  classical
  let T := truncBlocksBelow Λ (-n)
  let P := truncGibbsMeasure z Λ n
  have hmT : MeasurableSet {ω : Set (HierCube d) | ω ⊆ (T : Set (HierCube d))} := by
    rw [show {ω : Set (HierCube d) | ω ⊆ (T : Set _)} = {ω | Disjoint ω (T : Set _)ᶜ} by
      ext ω; simp [Set.disjoint_compl_right_iff_subset]]
    exact measurableSet_disjoint_of_countable _ (Set.to_countable _)
  have hdiff0 : P ({ω | ω ⊆ S} \ {ω | ω ⊆ (T : Set _)}) = 0 :=
    measure_mono_null (fun _ h ↦ h.2) (truncGibbsMeasure_not_subset_truncBlocksBelow z Λ n)
  have heq_inter : P {ω | ω ⊆ S} = P ({ω | ω ⊆ S} ∩ {ω | ω ⊆ (T : Set _)}) := by
    have h := measure_inter_add_sdiff (μ := P) {ω | ω ⊆ S} hmT
    rw [hdiff0, add_zero] at h; exact h.symm
  let F : Finset (Finset (HierCube d)) := T.powerset.filter fun ℬ ↦ (ℬ : Set (HierCube d)) ⊆ S
  have hunion : {ω : Set (HierCube d) | ω ⊆ S} ∩ {ω | ω ⊆ (T : Set _)} =
      ⋃ ℬ ∈ F, {(ℬ : Set (HierCube d))} := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, F, Finset.mem_filter,
      Finset.mem_powerset, mem_singleton_iff]
    refine ⟨fun ⟨hS, hT⟩ ↦ ?_, fun ⟨ℬ, ⟨hBT, hBS⟩, hω⟩ ↦
      ⟨hω ▸ hBS, hω ▸ fun B hB ↦ Finset.mem_coe.2 (hBT hB)⟩⟩
    have hfin : ω.Finite := T.finite_toSet.subset hT
    exact ⟨hfin.toFinset, ⟨fun B hB ↦ hT (hfin.mem_toFinset.1 hB),
      fun B hB ↦ hS (hfin.mem_toFinset.1 hB)⟩, hfin.coe_toFinset.symm⟩
  have hpair : (F : Set (Finset (HierCube d))).PairwiseDisjoint
      (fun ℬ ↦ ({(ℬ : Set (HierCube d))} : Set (Set (HierCube d)))) :=
    fun ℬ₁ _ ℬ₂ _ hne ↦ Set.disjoint_singleton.2 (Finset.coe_injective.ne hne)
  rw [show truncGibbsMeasure z Λ n {ω | ω ⊆ S} = P {ω | ω ⊆ S} from rfl, heq_inter, hunion,
    measure_biUnion_finset hpair fun ℬ _ ↦ measurableSet_singleton_set _]
  have hterm : ∀ ℬ ∈ F, P {(ℬ : Set (HierCube d))} =
      (if IsNonOverlap (ℬ : Set (HierCube d)) then
        ∏ B ∈ ℬ, (truncActivity z n B : ℝ≥0∞) else 0) * (partitionFn (truncActivity z n) Λ)⁻¹ := by
    intro ℬ hℬ
    have hsub : (ℬ : Set (HierCube d)) ⊆ blocksBelow Λ := fun B hB ↦
      mem_blocksBelow.2 (mem_truncBlocksBelow.1 ((Finset.mem_powerset.1
        (Finset.mem_filter.1 hℬ).1) hB)).1
    rw [show P {(ℬ : Set _)} = truncGibbsMeasure z Λ n {(ℬ : Set _)} from rfl,
      truncGibbsMeasure_singleton_finset z Λ n hsub]
    split_ifs <;> simp [div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, div_eq_mul_inv]
  congr 1
  rw [partitionFn_eq_sum_truncBlocksBelow (S.indicator (truncActivity z n)) Λ n
    fun B _ hlt ↦ by simp [truncActivity_of_lt z hlt]]
  let SubT := {ℬ : Finset (HierCube d) // ℬ ⊆ T ∧ IsNonOverlap (ℬ : Set (HierCube d))}
  have : Finite SubT := Finite.of_injective (fun x : SubT ↦ (⟨x.1, Finset.mem_powerset.2 x.2.1⟩ :
    T.powerset)) fun _ _ h ↦ Subtype.ext (congrArg (fun y : T.powerset ↦ y.1) h)
  let _ : Fintype SubT := Fintype.ofFinite SubT
  rw [tsum_fintype]
  have hsum_pow : (∑ ℬ : SubT, ∏ B ∈ ℬ.1, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞)) =
      ∑ ℬ ∈ T.powerset, if IsNonOverlap (ℬ : Set (HierCube d)) then
        ∏ B ∈ ℬ, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞) else 0 := by
    let s1 : Finset (Finset (HierCube d)) :=
      T.powerset.filter fun ℬ ↦ IsNonOverlap (ℬ : Set (HierCube d))
    have hbij : (∑ ℬ : SubT, ∏ B ∈ ℬ.1, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞)) =
        ∑ ℬ ∈ s1, ∏ B ∈ ℬ, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞) :=
      Finset.sum_bij (fun ℬ _ ↦ ℬ.1)
        (fun ℬ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ℬ.2.1, ℬ.2.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun ℬ hℬ ↦ ⟨⟨ℬ, Finset.mem_powerset.1 (Finset.mem_filter.1 hℬ).1,
          (Finset.mem_filter.1 hℬ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, Finset.sum_filter]
  have hsum_split :
      (∑ ℬ ∈ T.powerset, if IsNonOverlap (ℬ : Set (HierCube d)) then
        ∏ B ∈ ℬ, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞) else 0) =
      ∑ ℬ ∈ F, if IsNonOverlap (ℬ : Set (HierCube d)) then
        ∏ B ∈ ℬ, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞) else 0 := by
    have hF_sub : F ⊆ T.powerset := Finset.filter_subset _ _
    rw [← Finset.sum_sdiff hF_sub]
    have hzero : ∑ ℬ ∈ T.powerset \ F, (if IsNonOverlap (ℬ : Set (HierCube d)) then
        ∏ B ∈ ℬ, ((S.indicator (truncActivity z n) B : ℝ≥0) : ℝ≥0∞) else 0) = 0 := by
      refine Finset.sum_eq_zero fun ℬ hℬ ↦ ?_
      obtain ⟨hBT, hnot⟩ := Finset.mem_sdiff.1 hℬ
      simp only [F, Finset.mem_filter, not_and] at hnot
      obtain ⟨B, hBℬ, hBS⟩ := Set.not_subset.1 (hnot hBT)
      split_ifs
      · exact Finset.prod_eq_zero (Finset.mem_coe.1 hBℬ) (by simp [Set.indicator_of_notMem hBS])
      · rfl
    rw [hzero, zero_add]
  rw [hsum_pow, hsum_split]
  refine Finset.sum_congr rfl fun ℬ hℬ ↦ ?_
  have hsub : (ℬ : Set (HierCube d)) ⊆ S := (Finset.mem_filter.1 hℬ).2
  by_cases hno : IsNonOverlap (ℬ : Set (HierCube d))
  · simp only [hno, ↓reduceIte]
    exact Finset.prod_congr rfl fun B hB ↦ by simp [Set.indicator_of_mem (hsub hB)]
  · simp [hno]

private lemma bernoulliHierMeasure_restrict_not_subset_blocksBelow (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) :
    bernoulliHierMeasure (topDownProb (restrictActivity z Λ))
      {ω | ¬ω ⊆ blocksBelow Λ} = 0 := by
  have hsub : {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow Λ} ⊆
      ⋃ B : {B : HierCube d // ¬B ≤ Λ}, {ω | B.1 ∈ ω} := fun ω hω ↦ by
    obtain ⟨B, hBω, hBB⟩ := Set.not_subset.1 hω
    exact Set.mem_iUnion.2 ⟨⟨B, fun hle ↦ hBB (mem_blocksBelow.2 hle)⟩, hBω⟩
  refine measure_mono_null hsub (measure_iUnion_null fun B ↦ ?_)
  rw [bernoulliHierMeasure_mem_singleton, topDownProb_restrict_of_not_le z B.2]; simp

private lemma hierMeasure_restrict_disjoint_of_upper (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    {U : Set (HierCube d)} (hU_sub : U ⊆ blocksBelow Λ)
    (hU_up : ∀ ⦃C M : HierCube d⦄, C ∈ U → M ≤ Λ → C ≤ M → M ∈ U) :
    hierMeasure (topDownProb (restrictActivity z Λ)) {ω | Disjoint ω U} =
      (∏' B : U, (1 + (effActivity z B.1 : ℝ≥0∞)))⁻¹ := by
  let rho := topDownProb (restrictActivity z Λ)
  have hm_disj : MeasurableSet {ω : Set (HierCube d) | Disjoint ω U} :=
    measurableSet_disjoint_of_countable U U.to_countable
  have hcongr : hierMeasure rho {ω | Disjoint ω U} =
      bernoulliHierMeasure rho {ω | Disjoint ω U} := by
    rw [hierMeasure_def, Measure.map_apply measurable_maxBlocks hm_disj]
    refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ ?_)
      (bernoulliHierMeasure_restrict_not_subset_blocksBelow z Λ)))
    intro hsub
    have heqv : maxBlocks ω ∈ {S | Disjoint S U} ↔ ω ∈ {S | Disjoint S U} := by
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun hd ↦ Set.disjoint_left.2 fun C hCω hCU ↦ ?_,
        fun hd ↦ hd.mono_left (maxBlocks_subset ω)⟩
      have hbdd : ∃ N : ℤ, ∀ D ∈ ω, D.scale ≤ N :=
        ⟨Λ.scale, fun D hDω ↦ scale_le_of_le (mem_blocksBelow.1 (hsub hDω))⟩
      obtain ⟨M, hMmax, hCM⟩ := exists_mem_maxBlocks_le_of_bddAbove hbdd C hCω
      have hMΛ : M ≤ Λ := mem_blocksBelow.1 (hsub (maxBlocks_subset ω hMmax))
      exact Set.disjoint_left.1 hd hMmax (hU_up hCU hMΛ hCM)
    rw [Set.mem_symmDiff, Set.mem_preimage] at hω
    tauto
  rw [hcongr, bernoulliHierMeasure_disjoint]
  have hterm : ∀ B : U,
      (toNNReal (σ (rho B.1)) : ℝ≥0∞) = (1 + (effActivity z B.1 : ℝ≥0∞))⁻¹ := fun B ↦ by
    dsimp only [rho]
    rw [topDownProb_restrict_of_le z (mem_blocksBelow.1 (hU_sub B.2)),
      coe_toNNReal_symm_topDownProb]
  rw [tprod_congr hterm]
  exact (ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add).symm

private lemma hierMeasure_restrict_disjoint_blocksBelow_eq (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) :
    hierMeasure (topDownProb (restrictActivity z Λ)) {ω | Disjoint ω (blocksBelow Λ)} =
      (∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)))⁻¹ :=
  hierMeasure_restrict_disjoint_of_upper z Λ Subset.rfl fun _ _ _ hMΛ _ ↦ mem_blocksBelow.2 hMΛ

private lemma hierMeasure_restrict_mem_eq_zero_of_eq_top {z : HierCube d → ℝ≥0}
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

private lemma tprod_finitePFBlocks_trunc_le_tprod_blocksBelow (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) (n : ℤ) :
    ∏' B : finitePFBlocks z Λ,
        (1 + (effActivity (truncActivity z n) B.1 : ℝ≥0∞)) ≤
      ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) := by
  let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity (truncActivity z n) B : ℝ≥0∞)
  have hf1 : ∀ B, 1 ≤ f B := fun _ ↦ le_self_add
  rw [tprod_congr_set_coe f (finitePFBlocks_eq_biUnion_maxFinitePFBlocks z Λ),
    ennreal_tprod_biUnion_of_one_le (f := f) hf1
      (pairwiseDisjoint_blocksBelow_maxFinitePFBlocks z Λ),
    tprod_blocksBelow_eq_tprod_maxFinitePFBlocks z Λ]
  refine ennreal_tprod_le_tprod (fun M ↦ ?_) (Or.inl fun _ ↦ one_le_tprod fun _ ↦ le_self_add)
  rw [← partitionFn_trunc_eq_tprod z M.1 n]
  exact partitionFn_mono_activity M.1 fun B _ ↦ truncActivity_le z n B

private lemma effActivity_sdiff_finitePFBlocks_le (z : HierCube d → ℝ≥0) (Λ : HierCube d)
    (n : ℤ) {B : HierCube d} (hB : B ∈ blocksBelow Λ \ finitePFBlocks z Λ) :
    effActivity (truncActivity z n) B ≤
      effActivity ((finitePFBlocks z Λ)ᶜ.indicator (truncActivity z n)) B := by
  let u := truncActivity z n
  let z' := (finitePFBlocks z Λ)ᶜ.indicator u
  change effActivity u B ≤ effActivity z' B
  have hBc : B ∈ (finitePFBlocks z Λ)ᶜ := hB.2
  have hz'_eq : z' B = u B := Set.indicator_of_mem hBc u
  have hz'_le : ∀ C, z' C ≤ u C := fun C ↦ by
    by_cases hC : C ∈ (finitePFBlocks z Λ)ᶜ <;> simp [z', hC]
  have hprod_le : ∏ C ∈ B.children, partitionFn z' C ≤ ∏ C ∈ B.children, partitionFn u C :=
    Finset.prod_le_prod fun C _ ↦ partitionFn_mono_activity C fun D _ ↦ hz'_le D
  rw [← ENNReal.coe_le_coe, coe_effActivity, coe_effActivity, hz'_eq]
  exact ENNReal.div_le_div le_rfl hprod_le

/-- First part of Lemma 3.7 (`lem:convergence-F-void`): as `n → ∞`, the probability that
`ω` avoids `finitePFBlocks z Λ` under `truncGibbsMeasure z Λ n` converges to
`(∏_{B ≤ Λ} (1 + effActivity z B))⁻¹`. -/
theorem tendsto_truncGibbsMeasure_disjoint_finitePFBlocks (z : HierCube d → ℝ≥0)
    (Λ : HierCube d) :
    Filter.Tendsto
      (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | Disjoint ω (finitePFBlocks z Λ)})
      Filter.atTop
      (nhds (∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)))⁻¹) := by
  classical
  let L : ℝ≥0∞ := (∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)))⁻¹
  have hlow : ∀ n : ℤ, L ≤ truncGibbsMeasure z Λ n {ω | Disjoint ω (finitePFBlocks z Λ)} := by
    intro n
    have hset : {ω : Set (HierCube d) | Disjoint ω (finitePFBlocks z Λ)} =
        {ω | ω ⊆ (finitePFBlocks z Λ)ᶜ} := by
      ext ω; exact ⟨fun h _ hx hF ↦ Set.disjoint_left.1 h hx hF,
        fun h ↦ Set.disjoint_left.2 fun _ hx hF ↦ h hx hF⟩
    rw [hset, truncGibbsMeasure_subset_set]
    let u := truncActivity z n
    let z' := (finitePFBlocks z Λ)ᶜ.indicator u
    let fu : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity u B : ℝ≥0∞)
    let fz' : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z' B : ℝ≥0∞)
    let P_in : ℝ≥0∞ := ∏' B : finitePFBlocks z Λ, fu B.1
    let P_out : ℝ≥0∞ := ∏' B : ↑(blocksBelow Λ \ finitePFBlocks z Λ), fu B.1
    have hunion : blocksBelow Λ = finitePFBlocks z Λ ∪ (blocksBelow Λ \ finitePFBlocks z Λ) :=
      (Set.union_sdiff_cancel (finitePFBlocks_subset_blocksBelow z Λ)).symm
    have hdenom : partitionFn u Λ = P_in * P_out := by
      rw [partitionFn_trunc_eq_tprod]
      exact (tprod_congr_set_coe fu hunion).trans
        (ennreal_tprod_union_of_disjoint_of_one_le (f := fu) (fun _ ↦ le_self_add)
          disjoint_sdiff_self_right)
    have hnum : P_out ≤ partitionFn z' Λ := by
      have hz'_trunc : z' = truncActivity ((finitePFBlocks z Λ)ᶜ.indicator z) n :=
        (truncActivity_indicator (finitePFBlocks z Λ)ᶜ z n).symm
      rw [hz'_trunc, partitionFn_trunc_eq_tprod, ← hz'_trunc,
        tprod_congr_set_coe fz' hunion,
        ennreal_tprod_union_of_disjoint_of_one_le (f := fz') (fun _ ↦ le_self_add)
          disjoint_sdiff_self_right]
      refine le_mul_of_one_le_of_le (one_le_tprod fun _ ↦ le_self_add) ?_
      exact ennreal_tprod_le_tprod (fun B ↦ by
        dsimp only [fu, fz']; gcongr; exact effActivity_sdiff_finitePFBlocks_le z Λ n B.2)
        (Or.inl fun _ ↦ le_self_add)
    have hP_in_pos : P_in ≠ 0 := (zero_lt_one.trans_le (one_le_tprod fun _ ↦ le_self_add)).ne'
    have hP_out_pos : P_out ≠ 0 := (zero_lt_one.trans_le (one_le_tprod fun _ ↦ le_self_add)).ne'
    have hP_out_top : P_out ≠ ⊤ := fun htop ↦ by
      have hdt : partitionFn u Λ = ⊤ := by rw [hdenom, htop, ENNReal.mul_top hP_in_pos]
      exact (partitionFn_trunc_lt_top z Λ n).ne hdt
    have hP_in_le : P_in ≤ ∏' B : blocksBelow Λ, (1 + (effActivity z B.1 : ℝ≥0∞)) :=
      tprod_finitePFBlocks_trunc_le_tprod_blocksBelow z Λ n
    have hL_le : L ≤ P_in⁻¹ := ENNReal.inv_le_inv.2 hP_in_le
    refine hL_le.trans ?_
    calc P_in⁻¹ = (P_in⁻¹ * P_out⁻¹) * P_out := by
          rw [mul_assoc, ENNReal.inv_mul_cancel hP_out_pos hP_out_top, mul_one]
      _ = P_out / (P_in * P_out) := by
          rw [mul_comm, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hP_in_pos) (Or.inr hP_out_pos)]
      _ ≤ partitionFn z' Λ / partitionFn u Λ := by
          rw [hdenom]; exact ENNReal.div_le_div_right hnum _
  let f : HierCube d → ℝ≥0∞ := fun B ↦ 1 + (effActivity z B : ℝ≥0∞)
  have hf1 : ∀ B, 1 ≤ f B := fun _ ↦ le_self_add
  let Pm : ℕ → ℝ≥0∞ := fun m ↦ ∏ B ∈ truncBlocksBelow Λ (-(m : ℤ)), f B
  have hPm_tend : Tendsto Pm atTop (𝓝 (∏' B : blocksBelow Λ, f B.1)) := by
    have hmono : Monotone Pm := fun m₁ m₂ hmn ↦
      Finset.prod_le_prod_of_subset_of_one_le
        (fun B hB ↦ mem_truncBlocksBelow.2 ⟨(mem_truncBlocksBelow.1 hB).1,
          by have := (mem_truncBlocksBelow.1 hB).2; omega⟩)
        fun B _ _ ↦ hf1 B
    have hsup : ⨆ m : ℕ, Pm m = ∏' B : blocksBelow Λ, f B.1 := by
      refine le_antisymm (iSup_le fun m ↦ ?_) ?_
      · dsimp only [Pm]
        rw [← Finset.tprod_subtype' (truncBlocksBelow Λ (-(m : ℤ))) f]
        have hsub : (truncBlocksBelow Λ (-(m : ℤ)) : Set (HierCube d)) ⊆ blocksBelow Λ :=
          fun B hB ↦ mem_blocksBelow.2 (mem_truncBlocksBelow.1 hB).1
        exact (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
          (Set.inclusion hsub) (Set.inclusion_injective hsub) (fun _ _ ↦ le_self_add)
          (fun _ ↦ le_rfl) (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)
      · refine le_of_tendsto (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).hasProd
          (Eventually.of_forall fun F ↦ ?_)
        let m : ℕ := F.sup fun B ↦ (-B.1.scale).toNat
        have hF_sub : F.image Subtype.val ⊆ truncBlocksBelow Λ (-(m : ℤ)) := fun B hB ↦ by
          rcases Finset.mem_image.1 hB with ⟨x, hxF, rfl⟩
          have hxm := Finset.le_sup (f := fun y : blocksBelow Λ ↦ (-y.1.scale).toNat) hxF
          exact mem_truncBlocksBelow.2 ⟨mem_blocksBelow.1 x.2, by omega⟩
        have hprod_le : ∏ B ∈ F, f B.1 ≤ Pm m := by
          have hinj : Set.InjOn (Subtype.val : blocksBelow Λ → HierCube d) (F : Set _) :=
            Subtype.val_injective.injOn
          rw [← Finset.prod_image (fun x hx y hy h ↦ hinj hx hy h)]
          exact Finset.prod_le_prod_of_subset_of_one_le hF_sub fun _ _ _ ↦ le_self_add
        exact hprod_le.trans (le_iSup Pm m)
    rw [← hsup]; exact tendsto_atTop_iSup hmono
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦ ha.trans_le (hlow n), ?_⟩
  intro b hb
  have hinv_tend : Tendsto (fun m : ℕ ↦ (Pm m)⁻¹) atTop (𝓝 L) :=
    (continuous_inv.tendsto _).comp hPm_tend
  obtain ⟨m, hm⟩ := (hinv_tend.eventually (gt_mem_nhds hb)).exists
  let T := truncBlocksBelow Λ (-(m : ℤ))
  let T_inf := T.filter fun B ↦ B ∉ finitePFBlocks z Λ
  have hT_lim : Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | Disjoint ω (T : Set _)})
      atTop (𝓝 (Pm m)⁻¹) := by
    have hEq := tendsto_truncGibbsMeasure_subset_inter_disjoint_finset z Λ ∅ T
    simp only [Finset.coe_empty, Set.empty_subset, true_and] at hEq
    have hH : hierMeasure (topDownProb (restrictActivity z Λ))
        {ω | Disjoint ω (T : Set (HierCube d))} = (Pm m)⁻¹ := by
      rw [hierMeasure_restrict_disjoint_of_upper z Λ
        (fun B hB ↦ mem_blocksBelow.2 (mem_truncBlocksBelow.1 hB).1)
        (fun C M hCT hMΛ hCM ↦ mem_truncBlocksBelow.2 ⟨hMΛ, by
          have hCm := (mem_truncBlocksBelow.1 hCT).2
          have hcs := scale_le_of_le hCM
          omega⟩),
        Finset.tprod_subtype' T f]
    rwa [hH] at hEq
  have hinf_lim :
      Tendsto (fun n : ℤ ↦ ∑ B ∈ T_inf, truncGibbsMeasure z Λ n {ω | B ∈ ω}) atTop (𝓝 0) := by
    have haux : ∀ s : Finset (HierCube d), (∀ B ∈ s, B ∈ T_inf) →
        Tendsto (fun n : ℤ ↦ ∑ B ∈ s, truncGibbsMeasure z Λ n {ω | B ∈ ω}) atTop (𝓝 0) :=
      fun s hs ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert B s hB ih =>
          simp_rw [Finset.sum_insert hB]
          have hBmem := hs B (Finset.mem_insert_self B s)
          have hB_not : B ∉ finitePFBlocks z Λ := (Finset.mem_filter.1 hBmem).2
          have hB_le : B ≤ Λ := (mem_truncBlocksBelow.1 (Finset.mem_filter.1 hBmem).1).1
          have htop : partitionFn z B = ⊤ :=
            top_unique (not_lt.1 fun hlt ↦ hB_not (mem_finitePFBlocks.2 ⟨hB_le, hlt⟩))
          have hlim := tendsto_truncGibbsMeasure_subset_finset z Λ {B}
          simp only [Finset.coe_singleton, Set.singleton_subset_iff] at hlim
          rw [hierMeasure_restrict_mem_eq_zero_of_eq_top Λ htop] at hlim
          simpa only [zero_add] using hlim.add (ih fun C hC ↦ hs C (Finset.mem_insert_of_mem hC))
    exact haux T_inf fun _ h ↦ h
  have hsum_tend :
      Tendsto (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | Disjoint ω (T : Set _)} +
        ∑ B ∈ T_inf, truncGibbsMeasure z Λ n {ω | B ∈ ω}) atTop (𝓝 (Pm m)⁻¹) := by
    simpa only [add_zero] using hT_lim.add hinf_lim
  filter_upwards [hsum_tend.eventually (gt_mem_nhds hm)] with n hn
  have hsub_ev : {ω : Set (HierCube d) | Disjoint ω (finitePFBlocks z Λ)} ⊆
      {ω | Disjoint ω (T : Set (HierCube d))} ∪ ⋃ B ∈ T_inf, {ω | B ∈ ω} := fun ω hω ↦ by
    by_cases hT : Disjoint ω (T : Set (HierCube d))
    · exact Or.inl hT
    · rw [Set.disjoint_left] at hT; push Not at hT; obtain ⟨B, hBω, hBT⟩ := hT
      have hBn : B ∉ finitePFBlocks z Λ := fun hBF ↦ Set.disjoint_left.1 hω hBω hBF
      exact Or.inr (Set.mem_iUnion₂.2 ⟨B, Finset.mem_filter.2 ⟨hBT, hBn⟩, hBω⟩)
  have hbound : truncGibbsMeasure z Λ n {ω | Disjoint ω (finitePFBlocks z Λ)} ≤
      truncGibbsMeasure z Λ n {ω | Disjoint ω (T : Set (HierCube d))} +
        ∑ B ∈ T_inf, truncGibbsMeasure z Λ n {ω | B ∈ ω} :=
    (measure_mono hsub_ev).trans ((measure_union_le _ _).trans
      (add_le_add le_rfl (measure_biUnion_finset_le T_inf _)))
  exact hbound.trans_lt hn

/-- Second part of Lemma 3.7 (`lem:convergence-F-void`): when `partitionFn z Λ = ⊤` and the bare
activity is summable on `finitePFBlocks z Λ`, the probability that `ω ⊆ finitePFBlocks z Λ`
vanishes as `n → ∞`. -/
theorem tendsto_truncGibbsMeasure_subset_finitePFBlocks {z : HierCube d → ℝ≥0}
    {Λ : HierCube d} (htop : partitionFn z Λ = ⊤)
    (hsum : ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) < ⊤) :
    Filter.Tendsto
      (fun n : ℤ ↦ truncGibbsMeasure z Λ n {ω | ω ⊆ finitePFBlocks z Λ})
      Filter.atTop (nhds 0) := by
  have hs : Summable (fun B : finitePFBlocks z Λ ↦ z B.1) :=
    ENNReal.tsum_coe_ne_top_iff_summable.1 hsum.ne
  let C : ℝ≥0∞ := ∏' B : finitePFBlocks z Λ, (1 + (z B.1 : ℝ≥0∞))
  have hC_lt : C < ⊤ := (ennreal_tprod_one_add_coe_lt_top_iff_summable _).2 hs
  have hnum_le : ∀ n : ℤ,
      partitionFn ((finitePFBlocks z Λ).indicator (truncActivity z n)) Λ ≤ C := fun n ↦ by
    refine (partitionFn_mono_activity (z₂ := (finitePFBlocks z Λ).indicator z) Λ fun B _ ↦ ?_).trans
      ((partitionFn_le_tprod_one_add ((finitePFBlocks z Λ).indicator z) Λ).trans_eq ?_)
    · by_cases hB : B ∈ finitePFBlocks z Λ <;> simp [hB, truncActivity_le]
    · have hunion := (Set.union_sdiff_cancel (finitePFBlocks_subset_blocksBelow z Λ)).symm
      let g : HierCube d → ℝ≥0∞ :=
        fun B ↦ 1 + (((finitePFBlocks z Λ).indicator z B : ℝ≥0) : ℝ≥0∞)
      rw [tprod_congr_set_coe g hunion,
        ennreal_tprod_union_of_disjoint_of_one_le (f := g) (fun _ ↦ le_self_add)
          disjoint_sdiff_self_right,
        show (fun B : ↑(blocksBelow Λ \ finitePFBlocks z Λ) ↦ g B.1) = fun _ ↦ 1 from
          funext fun B ↦ by simp [g, B.2.2],
        tprod_one, mul_one]
      exact tprod_congr fun B ↦ by simp [g, B.2]
  have hinv_lim : Tendsto (fun n : ℤ ↦ (partitionFn (truncActivity z n) Λ)⁻¹)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
    have h := (continuous_inv.tendsto _).comp (partitionFn_trunc_tendsto z Λ)
    rwa [htop, ENNReal.inv_top] at h
  have hC_lim : Tendsto (fun n : ℤ ↦ C * (partitionFn (truncActivity z n) Λ)⁻¹)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hinv_lim (Or.inr hC_lt.ne)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hC_lim
    (fun _ ↦ zero_le) fun n ↦ ?_
  rw [truncGibbsMeasure_subset_set, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hnum_le n) zero_le

end TruncationConvergence

end Papers.arxiv_2406_06249
