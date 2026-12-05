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

public import Papers.arxiv_2406_06249.EffectiveActivity
public import Papers.arxiv_2406_06249.HierarchicalMeasure

import Mathlib.Probability.BorelCantelli
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Existence, Uniqueness, and Pairwise Factorization of Gibbs Measures on Hierarchical Cubes

This module establishes the complete characterization of existence and uniqueness of
infinite-volume Georgii–Nguyen–Zessin (GNZ) Gibbs measures on hierarchical dyadic cubes under
standard Lean axioms. Every Gibbs measure satisfies the top-down equations with inclusion
parameters `topDownProb z` and therefore coincides with the hierarchical measure
`hierMeasure (topDownProb z)`. Conversely, `hierMeasure (topDownProb z)` is a Gibbs measure if and
only if the fragmentation condition `SatisfiesFragCond z` and the condensation condition
`SatisfiesCondCond z` hold simultaneously. For homogeneous activities, these conditions reduce to
scale-indexed summability of `2 ^ (d * j) * z_{-j}` and `effActivity z_j`. We also define the
ancestor-product correlation factor `corrFactor z` and prove the exact two-cube occurrence
factorization for all Gibbs measures.

## Main declarations

* `Papers.arxiv_2406_06249.IsExhaustingCubeSeq`,
  `Papers.arxiv_2406_06249.isExhaustingCubeSeq_originCube`,
  `Papers.arxiv_2406_06249.IsExhaustingCubeSeq.eventually_le`: exhausting cube sequences.
* `Papers.arxiv_2406_06249.IsGibbsMeasure.measure_disjoint_blocksStrictAbove_inter_finite`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.measure_disjoint_intersectBlocks_eq`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.isTopDownMeasure`, and
  `IsGibbsMeasure.measure_disjoint_blocksStrictAbove_inter_infinite_of_eq_top`:
  reduction from GNZ Gibbs measures to the top-down equations via partition-function identities.
* `Papers.arxiv_2406_06249.isGibbsMeasure_hierMeasure_iff`,
  `Papers.arxiv_2406_06249.topDownProb_eq_z_mul_tprod_iff_partitionFn_eq_tprod`: characterization
  of Gibbsian hierarchical measures and product representations of partition functions.
* `Papers.arxiv_2406_06249.SatisfiesFragCond`, `Papers.arxiv_2406_06249.SatisfiesCondCond`,
  `Papers.arxiv_2406_06249.gibbsMeasures_nonempty_iff`,
  `Papers.arxiv_2406_06249.existsUnique_isGibbsMeasure`,
  `Papers.arxiv_2406_06249.gibbsMeasures_nonempty_iff_of_isHomogeneous`,
  `Papers.arxiv_2406_06249.existsUnique_isGibbsMeasure_of_isHomogeneous`: general and homogeneous
  existence and uniqueness theorems, together with infinite-partition-function characterizations.
* `Papers.arxiv_2406_06249.corrFactor`,
  `Papers.arxiv_2406_06249.tendsto_corrFactor_exhausting`,
  `Papers.arxiv_2406_06249.IsGibbsMeasure.measure_pair_subset`: ancestor correlation factor and
  exact two-cube correlation factorization.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249v1`), Sections 2.1 (`\label{thm:existence-hom}`, and
infinite-partition-function remarks), 3.1 (`\label{lem:topdown}`,
`\eqref{eq:h1}`, `\eqref{eq:h2}`, and the
proof of `\ref{thm:existence}`), and 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open Filter MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal Topology

section ExhaustingCubes

variable {d : ℕ} [NeZero d]

/-- A sequence of hierarchical dyadic cubes is exhausting if it is monotone under inclusion and
its realizations cover the nonnegative orthant `[0, ∞)^d`. -/
def IsExhaustingCubeSeq (Λ : ℕ → HierCube d) : Prop :=
  Monotone Λ ∧ (⋃ n : ℕ, (Λ n).toSet) = nonnegOrthant d

/-- Definitional expansion of `IsExhaustingCubeSeq`. -/
theorem isExhaustingCubeSeq_def (Λ : ℕ → HierCube d) :
    IsExhaustingCubeSeq Λ ↔ Monotone Λ ∧ (⋃ n : ℕ, (Λ n).toSet) = nonnegOrthant d := Iff.rfl

/-- The sequence of origin cubes `[0, 2 ^ n)^d` is an exhausting cube sequence. -/
theorem isExhaustingCubeSeq_originCube :
    IsExhaustingCubeSeq (fun n : ℕ ↦ originCube d (n : ℤ)) :=
  ⟨fun _ _ hmn ↦ le_iff_scale_div.2 ⟨by simp [hmn], fun _ ↦ by simp⟩, iUnion_originCube_toSet d⟩

/-- Every fixed hierarchical dyadic cube is eventually contained in any exhausting sequence. -/
theorem IsExhaustingCubeSeq.eventually_le {Λ : ℕ → HierCube d} (hΛ : IsExhaustingCubeSeq Λ)
    (B : HierCube d) : ∀ᶠ n in Filter.atTop, B ≤ Λ n := by
  obtain ⟨x, hx⟩ := B.toSet_nonempty
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let y : Fin d → ℝ := fun _ ↦ ((B.coord i₀ : ℝ) + 1) * 2 ^ B.scale
  have hx_orth : x ∈ nonnegOrthant d := B.toSet_subset_nonnegOrthant hx
  have hy_orth : y ∈ nonnegOrthant d := (mem_nonnegOrthant d y).2 fun _ ↦ by positivity
  have hy_not : y ∉ B.toSet := fun hyB ↦ lt_irrefl (y i₀) (HierCube.mem_toSet.1 hyB i₀).2
  rw [← hΛ.2, mem_iUnion] at hx_orth hy_orth
  obtain ⟨n₁, hn₁⟩ := hx_orth; obtain ⟨n₂, hn₂⟩ := hy_orth
  filter_upwards [eventually_ge_atTop (max n₁ n₂)] with n hn
  have hyΛ : y ∈ (Λ n).toSet := le_iff_toSet_subset.1 (hΛ.1 ((le_max_right n₁ n₂).trans hn)) hn₂
  exact (not_disjoint_iff_comparable.1 (Set.not_disjoint_iff.2
    ⟨x, hx, le_iff_toSet_subset.1 (hΛ.1 ((le_max_left n₁ n₂).trans hn)) hn₁⟩)).resolve_right
    fun hle ↦ hy_not (le_iff_toSet_subset.1 hle hyΛ)

end ExhaustingCubes

section TopDownFromGibbs

variable {d : ℕ} [NeZero d]

private lemma intersectBlocks_eq_strictAbove_union_below (B : HierCube d) :
    intersectBlocks B = blocksStrictAbove B ∪ blocksBelow B := by
  rw [intersectBlocks_eq_union_above_below]; ext C
  simp only [mem_union, mem_blocksAbove, mem_blocksStrictAbove, mem_blocksBelow]
  exact ⟨fun h ↦ h.elim (fun hBC ↦ if hCB : C = B then Or.inr hCB.le
      else Or.inl (lt_of_le_of_ne hBC (Ne.symm hCB))) Or.inr,
    fun h ↦ h.elim (fun hBC ↦ Or.inl hBC.le) Or.inr⟩

private lemma intersectBlocksSet_subset_of_subset_blocksBelow {S : Set (HierCube d)}
    {B : HierCube d} (hS : S ⊆ blocksBelow B) :
    intersectBlocksSet S ⊆ intersectBlocks B := fun _ hC ↦ by
  obtain ⟨D, hDS, hCD⟩ := mem_intersectBlocksSet.1 hC
  exact mem_intersectBlocks.2 fun hd ↦
    hCD (hd.mono_right (le_iff_toSet_subset.1 (mem_blocksBelow.1 (hS hDS))))

omit [NeZero d] in
private lemma measurableSet_inter_finite (T : Set (HierCube d)) :
    MeasurableSet {ω : Set (HierCube d) | (ω ∩ T).Finite} := by
  let SubFin := {s : Finset (HierCube d) // (s : Set (HierCube d)) ⊆ T}
  have heq : {ω : Set (HierCube d) | (ω ∩ T).Finite} =
      ⋃ s : SubFin, {ω | (s.1 : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (T \ (s.1 : Set _))} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun hfin ↦ ⟨⟨hfin.toFinset, fun _ hx ↦ (hfin.mem_toFinset.1 hx).2⟩,
      fun _ hx ↦ (hfin.mem_toFinset.1 hx).1,
      Set.disjoint_left.2 fun _ hxω ⟨hxT, hxnot⟩ ↦ hxnot (hfin.mem_toFinset.2 ⟨hxω, hxT⟩)⟩, ?_⟩
    rintro ⟨s, hsub, hdisj⟩
    have h_eq : ω ∩ T = (s.1 : Set (HierCube d)) := Subset.antisymm
      (fun x ⟨hxω, hxT⟩ ↦ by by_contra hxs; exact Set.disjoint_left.1 hdisj hxω ⟨hxT, hxs⟩)
      (Set.subset_inter hsub s.2)
    exact h_eq ▸ s.1.finite_toSet
  rw [heq]
  exact MeasurableSet.iUnion fun s ↦ (measurableSet_subset_finset s.1).inter
    (measurableSet_disjoint_of_countable _ (Set.to_countable _))

omit [NeZero d] in
private lemma measure_inter_infinite_eq_zero {P : Measure (Set (HierCube d))}
    {T : Set (HierCube d)} (hsum : (∑' B : T, P {ω | B.1 ∈ ω}) ≠ ⊤) :
    P {ω | (ω ∩ T).Infinite} = 0 := by
  let s : T → Set (Set (HierCube d)) := fun B ↦ {ω | B.1 ∈ ω}
  have hae := ae_finite_setOfPred_mem (μ := P) (s := s) hsum; rw [ae_iff] at hae
  refine measure_mono_null (show {ω : Set (HierCube d) | (ω ∩ T).Infinite} ⊆
      {a | ¬{i | a ∈ s i}.Finite} from fun ω hω hfin ↦ hω ?_) hae
  rw [show ω ∩ T = Subtype.val '' {B : T | ω ∈ s B} by ext C; simp [s, and_comm]]
  exact hfin.image Subtype.val

/-- For a Gibbs measure `P`, the joint probability that `ω` avoids `blocksStrictAbove B`, meets
`blocksBelow B` finitely, and satisfies `ω \ blocksBelow B ∈ A` equals `partitionFn z B` times the
probability that `ω` avoids `intersectBlocks B` and satisfies `ω \ blocksBelow B ∈ A`. -/
theorem IsGibbsMeasure.measure_disjoint_blocksStrictAbove_inter_finite {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (B : HierCube d)
    {A : Set (Set (HierCube d))} (hA : MeasurableSet A) :
    P {ω | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Finite ∧ ω \ blocksBelow B ∈ A} =
      partitionFn z B * P {ω | Disjoint ω (intersectBlocks B) ∧ ω \ blocksBelow B ∈ A} := by
  classical
  let SubFin := {ℬ : Finset (HierCube d) // (ℬ : Set (HierCube d)) ⊆ blocksBelow B}
  let A' : Set (Set (HierCube d)) :=
    {S | Disjoint S (intersectBlocks B) ∧ S \ blocksBelow B ∈ A}
  have hA' : MeasurableSet A' :=
    (measurableSet_disjoint_intersectBlocks B).inter (hA.preimage (measurable_sdiff_blocksBelow B))
  let E (ℬ : SubFin) : Set (Set (HierCube d)) :=
    {ω | (ℬ.1 : Set (HierCube d)) ⊆ ω ∧ ω \ (ℬ.1 : Set (HierCube d)) ∈ A'}
  have hsdiff (ℬ : SubFin) (ω : Set (HierCube d)) :
      (ω \ (ℬ.1 : Set (HierCube d))) \ blocksBelow B = ω \ blocksBelow B := by
    ext C; simp only [Set.mem_sdiff]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun hC ↦ h2 (ℬ.2 hC)⟩, h2⟩⟩
  have hE_char (ℬ : SubFin) (ω : Set (HierCube d)) :
      ω ∈ E ℬ ↔ Disjoint ω (blocksStrictAbove B) ∧
        ω ∩ blocksBelow B = (ℬ.1 : Set (HierCube d)) ∧ ω \ blocksBelow B ∈ A := by
    simp only [E, A', Set.mem_ofPred_eq, intersectBlocks_eq_strictAbove_union_below B,
      Set.disjoint_union_right, hsdiff ℬ ω]
    refine ⟨fun ⟨hsub, ⟨hdSA, hdB⟩, hωA⟩ ↦
      ⟨Set.disjoint_left.2 fun C hCω hCSA ↦ Set.disjoint_left.1 hdSA
          ⟨hCω, fun hCℬ ↦ Set.disjoint_left.1
            (disjoint_blocksStrictAbove_blocksBelow B) hCSA (ℬ.2 hCℬ)⟩ hCSA,
        Subset.antisymm (fun C ⟨hCω, hCB⟩ ↦ by
          by_contra hCℬ; exact Set.disjoint_left.1 hdB ⟨hCω, hCℬ⟩ hCB)
          (Set.subset_inter hsub ℬ.2), hωA⟩,
      fun ⟨hdSA, hinter, hωA⟩ ↦ ⟨hinter ▸ Set.inter_subset_left, ⟨hdSA.mono_left Set.sdiff_subset,
        Set.disjoint_left.2 fun C ⟨hCω, hCℬ⟩ hCB ↦ hCℬ (hinter ▸ ⟨hCω, hCB⟩)⟩, hωA⟩⟩
  have hunion : {ω | Disjoint ω (blocksStrictAbove B) ∧
      (ω ∩ blocksBelow B).Finite ∧ ω \ blocksBelow B ∈ A} = ⋃ ℬ : SubFin, E ℬ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, hE_char]
    exact ⟨fun ⟨hd, hfin, hωA⟩ ↦ ⟨⟨hfin.toFinset, fun _ hx ↦ (hfin.mem_toFinset.1 hx).2⟩,
      hd, by ext C; simp, hωA⟩, fun ⟨ℬ, hd, hinter, hωA⟩ ↦ ⟨hd, hinter ▸ ℬ.1.finite_toSet, hωA⟩⟩
  have hpair : Pairwise (fun ℬ₁ ℬ₂ : SubFin ↦ Disjoint (E ℬ₁) (E ℬ₂)) :=
    fun ℬ₁ ℬ₂ hne ↦ Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne <| Subtype.ext <| Finset.coe_injective <|
      ((hE_char ℬ₁ ω).1 h₁).2.1.symm.trans ((hE_char ℬ₂ ω).1 h₂).2.1
  have hrhs_ev (ℬ : SubFin) :
      {ω : Set (HierCube d) | Disjoint ω (intersectBlocksSet (ℬ.1 : Set (HierCube d))) ∧
        ω \ (ℬ.1 : Set (HierCube d)) ∈ A'} =
      {ω | Disjoint ω (intersectBlocks B) ∧ ω \ blocksBelow B ∈ A} := by
    ext ω; simp only [A', Set.mem_ofPred_eq, hsdiff ℬ ω]
    refine ⟨fun ⟨hdI, hd_diff, hωA⟩ ↦ ?_, fun ⟨hdB, hωA⟩ ↦
      ⟨hdB.mono_right (intersectBlocksSet_subset_of_subset_blocksBelow ℬ.2),
        hdB.mono_left Set.sdiff_subset, hωA⟩⟩
    have hd_ℬ : Disjoint ω (ℬ.1 : Set (HierCube d)) := Set.disjoint_left.2 fun C hCω hCℬ ↦
      Set.disjoint_left.1 hdI hCω (mem_intersectBlocksSet.2
        ⟨C, hCℬ, fun h ↦ C.toSet_nonempty.ne_empty (disjoint_self.1 h)⟩)
    exact ⟨hd_ℬ.sdiff_eq_left ▸ hd_diff, hωA⟩
  rw [hunion, measure_iUnion hpair fun ℬ ↦
    (measurableSet_subset_finset ℬ.1).inter (hA'.preimage (measurable_sdiff_finset ℬ.1))]
  simp_rw [E, hP.gnz_finset _ hA', hrhs_ev, ENNReal.tsum_mul_right]
  congr 1; rw [partitionFn_def]
  let Cfg := {ℬ : Finset (HierCube d) //
    (ℬ : Set (HierCube d)) ⊆ blocksBelow B ∧ IsNonOverlap (ℬ : Set (HierCube d))}
  let emb : Cfg → SubFin := fun ℬ ↦ ⟨ℬ.1, ℬ.2.1⟩
  have hinj : Function.Injective emb := fun _ _ h ↦ Subtype.ext (congrArg (fun x : SubFin ↦ x.1) h)
  let g : SubFin → ℝ≥0∞ :=
    fun ℬ ↦ if IsNonOverlap (ℬ.1 : Set (HierCube d)) then ∏ C ∈ ℬ.1, (z C : ℝ≥0∞) else 0
  change ∑' ℬ : SubFin, g ℬ = _
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range emb) (f := g) fun ℬ hmem ↦ by
    by_contra hnot
    exact hmem (ite_eq_right_iff.2 fun h ↦ absurd ⟨⟨ℬ.1, ℬ.2, h⟩, rfl⟩ hnot)]
  refine ((Equiv.ofBijective _ ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h),
    Set.rangeFactorization_surjective⟩).tsum_eq (fun x : Set.range emb ↦ g x.1)).symm.trans ?_
  exact tsum_congr fun ℬ ↦ ite_eq_left_iff.2 fun h ↦ absurd ℬ.2.2 h

/-- Partition-function division identity for the event that `ω` avoids `intersectBlocks B`
under a GNZ Gibbs measure. -/
theorem IsGibbsMeasure.measure_disjoint_intersectBlocks_eq {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (B : HierCube d)
    {A : Set (Set (HierCube d))} (hA : MeasurableSet A) :
    P {ω | Disjoint ω (intersectBlocks B) ∧ ω \ blocksBelow B ∈ A} =
      (partitionFn z B)⁻¹ * P {ω | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A} := by
  have := hP.isProbabilityMeasure
  have hfin_eq := hP.measure_disjoint_blocksStrictAbove_inter_finite B hA
  by_cases htop : partitionFn z B = ⊤
  · rw [htop, ENNReal.inv_top, zero_mul]
    by_contra hne
    exact measure_ne_top P _ (hfin_eq.trans (htop ▸ ENNReal.top_mul hne))
  · have hsum_z := (partitionFn_ne_top_iff_summable z B).1 htop
    have hinf0 : P {ω | (ω ∩ blocksBelow B).Infinite} = 0 :=
      measure_inter_infinite_eq_zero <| ne_top_of_le_ne_top
        (ENNReal.tsum_coe_ne_top_iff_summable.2 hsum_z)
        (tsum_le_tsum (fun B' : blocksBelow B ↦ hP.measure_mem_le B'.1))
    have heq_P : P {ω | Disjoint ω (blocksStrictAbove B) ∧ ω \ blocksBelow B ∈ A} =
        P {ω | Disjoint ω (blocksStrictAbove B) ∧
          (ω ∩ blocksBelow B).Finite ∧ ω \ blocksBelow B ∈ A} :=
      measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ by
        rw [Set.mem_symmDiff] at hω; simp only [Set.mem_ofPred_eq] at hω ⊢; tauto) hinf0))
    rw [heq_P, hfin_eq, ← mul_assoc, ENNReal.inv_mul_cancel (partitionFn_ne_zero z B) htop, one_mul]

/-- Every GNZ Gibbs measure satisfies the top-down equations with parameter `topDownProb z`. -/
theorem IsGibbsMeasure.isTopDownMeasure {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hP : IsGibbsMeasure z P) : IsTopDownMeasure (topDownProb z) P := by
  rw [isTopDownMeasure_def]; refine ⟨hP.isProbabilityMeasure, fun B A hA ↦ ?_⟩
  have hsdiff (ω : Set (HierCube d)) : (ω \ {B}) \ blocksBelow B = ω \ blocksBelow B := by
    ext C; simp only [Set.mem_sdiff, mem_singleton_iff, mem_blocksBelow]
    exact ⟨fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, fun h ↦ h2 (h ▸ le_rfl)⟩, h2⟩⟩
  have hgnz := (isGibbsMeasure_iff_gnz.1 hP).2 B (hA.preimage (measurable_sdiff_blocksBelow B))
  simp only [Set.mem_preimage, hsdiff] at hgnz
  rw [hgnz, hP.measure_disjoint_intersectBlocks_eq B hA, ← mul_assoc, ← div_eq_mul_inv,
    coe_toNNReal_topDownProb_eq_div_partitionFn]

/-- When `partitionFn z B = ⊤`, a Gibbs configuration avoiding `blocksStrictAbove B` almost surely
contains infinitely many subcubes of `B`. -/
theorem IsGibbsMeasure.measure_disjoint_blocksStrictAbove_inter_infinite_of_eq_top
    {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P)
    {B : HierCube d} (htop : partitionFn z B = ⊤) :
    P {ω | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Infinite} =
      P {ω | Disjoint ω (blocksStrictAbove B)} := by
  have h0_inter : P {ω | Disjoint ω (intersectBlocks B) ∧ ω \ blocksBelow B ∈ Set.univ} = 0 := by
    rw [hP.measure_disjoint_intersectBlocks_eq B MeasurableSet.univ, htop, ENNReal.inv_top,
      zero_mul]
  have h0_fin : P {ω | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Finite} = 0 := by
    have hf := hP.measure_disjoint_blocksStrictAbove_inter_finite B MeasurableSet.univ
    rw [h0_inter, mul_zero] at hf; simpa only [mem_univ, and_true] using hf
  have hdisj : Disjoint
      {ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Finite}
      {ω | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Infinite} :=
    Set.disjoint_left.2 fun _ h₁ h₂ ↦ h₂.2 h₁.2
  have hunion : {ω : Set (HierCube d) | Disjoint ω (blocksStrictAbove B)} =
      {ω | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Finite} ∪
      {ω | Disjoint ω (blocksStrictAbove B) ∧ (ω ∩ blocksBelow B).Infinite} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.Infinite]; tauto
  rw [hunion, measure_union hdisj
    ((measurableSet_disjoint_blocksStrictAbove B).inter (measurableSet_inter_finite _).compl),
    h0_fin, zero_add]

end TopDownFromGibbs

section GibbsHierarchicalEquivalence

variable {d : ℕ} [NeZero d]

private lemma ennreal_tprod_le_one {α : Type*} {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) :
    ∏' a, f a ≤ 1 := (ENNReal.multipliable_of_le_one hf).hasProd.le_one hf

private lemma disjoint_maxBlocks_intersectBlocks_iff (ω : Set (HierCube d)) (B : HierCube d) :
    Disjoint (maxBlocks ω) (intersectBlocks B) ↔
      Disjoint ω (intersectBlocks B) ∨ (ω ∩ blocksStrictAbove B).Infinite := by
  classical
  constructor
  · intro hdisj
    by_cases hfin : (ω ∩ blocksStrictAbove B).Finite
    · left; rw [Set.disjoint_left]; intro C hCω hCI
      obtain ⟨M₀, _, hmax⟩ := Finset.exists_max_image (insert B hfin.toFinset) HierCube.scale
        ⟨B, Finset.mem_insert_self B _⟩
      have hbdd : ∃ N : ℤ, ∀ D ∈ {D ∈ ω | C ≤ D}, D.scale ≤ N := ⟨M₀.scale, fun D ⟨hDω, hCD⟩ ↦ by
        have hDI : D ∈ intersectBlocks B := mem_intersectBlocks.2 fun hd ↦
          (mem_intersectBlocks.1 hCI) (hd.mono_left (le_iff_toSet_subset.1 hCD))
        rw [intersectBlocks_eq_strictAbove_union_below, mem_union] at hDI
        rcases hDI with hDSA | hDB
        · exact hmax D (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 ⟨hDω, hDSA⟩))
        · exact (scale_le_of_le (mem_blocksBelow.1 hDB)).trans
            (hmax B (Finset.mem_insert_self B _))⟩
      obtain ⟨M, hMmax, hCM⟩ := exists_mem_maxBlocks_le_of_bddAbove hbdd C ⟨hCω, le_rfl⟩
      rw [mem_maxBlocks] at hMmax
      exact Set.disjoint_left.1 hdisj
        (mem_maxBlocks.2 ⟨hMmax.1.1, fun D hDω hMD ↦ hMmax.2 D ⟨hDω, hCM.trans hMD⟩ hMD⟩)
        (mem_intersectBlocks.2 fun hd ↦
          (mem_intersectBlocks.1 hCI) (hd.mono_left (le_iff_toSet_subset.1 hCM)))
    · exact Or.inr hfin
  · rintro (hdisj | hinf)
    · exact hdisj.mono_left (maxBlocks_subset ω)
    · rw [Set.disjoint_left]; intro M hM hMI; apply hinf
      refine (blocksAbove_inter_blocksBelow_finite B M).subset fun C ⟨hCω, hCB⟩ ↦
        ⟨mem_blocksAbove.2 (mem_blocksStrictAbove.1 hCB).le, mem_blocksBelow.2 ?_⟩
      rw [intersectBlocks_eq_union_above_below, mem_union] at hMI
      rcases hMI with hBM | hMB
      · rcases comparable_of_le (mem_blocksStrictAbove.1 hCB).le (mem_blocksAbove.1 hBM) with h | h
        · exact h
        · exact ((mem_maxBlocks.1 hM).2 C hCω h).le
      · exact ((mem_maxBlocks.1 hM).2 C hCω
          ((mem_blocksBelow.1 hMB).trans (mem_blocksStrictAbove.1 hCB).le)).le

private lemma hierMeasure_subset_inter_disjoint_intersectBlocks
    {rho : HierCube d → unitInterval}
    (hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ)))
    (ℬ : Finset (HierCube d)) (B : HierCube d)
    (hno : IsNonOverlap (ℬ : Set (HierCube d)))
    (hdisj : Disjoint (ℬ : Set (HierCube d)) (intersectBlocks B)) :
    hierMeasure rho {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} =
      (∏ C ∈ ℬ, (toNNReal (rho C) : ℝ≥0∞)) *
        ∏' D : ↑(blocksStrictAboveSet (ℬ : Set (HierCube d)) ∪ intersectBlocks B),
          (toNNReal (σ (rho D.1)) : ℝ≥0∞) := by
  have hm_ev : MeasurableSet
      {ω : Set (HierCube d) | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} :=
    (measurableSet_subset_finset ℬ).inter (measurableSet_disjoint_intersectBlocks B)
  rw [hierMeasure_def, Measure.map_apply measurable_maxBlocks hm_ev]
  have hinf_null : bernoulliHierMeasure rho {ω | (ω ∩ blocksStrictAbove B).Infinite} = 0 := by
    let f : blocksStrictAbove B → blocksAbove B :=
      fun B' ↦ ⟨B'.1, mem_blocksAbove.2 (mem_blocksStrictAbove.1 B'.2).le⟩
    have hinj : Function.Injective f := fun _ _ h ↦
      Subtype.ext (congrArg (fun x : blocksAbove B ↦ x.1) h)
    refine measure_inter_infinite_eq_zero ?_
    simp_rw [bernoulliHierMeasure_mem_singleton, ← ENNReal.ofReal_coe_nnreal,
      unitInterval.coe_toNNReal]
    exact ((hrho B).comp_injective hinj).tsum_ofReal_ne_top
  have hcongr : bernoulliHierMeasure rho
      (maxBlocks ⁻¹' {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (intersectBlocks B)}) =
      bernoulliHierMeasure rho {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧
        Disjoint ω (blocksStrictAboveSet (ℬ : Set (HierCube d)) ∪ intersectBlocks B)} := by
    refine measure_congr (measure_symmDiff_eq_zero_iff.1 (measure_mono_null (fun ω hω ↦ ?_)
      hinf_null))
    rw [Set.mem_symmDiff] at hω
    have hmax_sub : (ℬ : Set (HierCube d)) ⊆ maxBlocks ω ↔
        (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (blocksStrictAboveSet (ℬ : Set _)) := by
      simp only [Set.subset_def, mem_maxBlocks, Set.disjoint_left, mem_blocksStrictAboveSet]
      refine ⟨fun h ↦ ⟨fun C hC ↦ (h C hC).1, fun D hDω ⟨C, hC, hCD⟩ ↦
        hCD.ne' ((h C hC).2 D hDω hCD.le)⟩, fun ⟨h₁, h₂⟩ C hC ↦ ⟨h₁ C hC, fun D hDω hCD ↦ ?_⟩⟩
      by_contra hne; exact h₂ hDω ⟨C, hC, lt_of_le_of_ne hCD (Ne.symm hne)⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmax_sub,
      disjoint_maxBlocks_intersectBlocks_iff, Set.disjoint_union_right] at hω ⊢
    tauto
  rw [hcongr]
  exact bernoulliHierMeasure_subset_finset_inter_disjoint rho ℬ
    (Set.disjoint_union_right.2
      ⟨isNonOverlap_iff_disjoint_blocksStrictAboveSet.1 hno, hdisj⟩)

/-- Under ancestor summability of `rho`, `hierMeasure rho` is a GNZ Gibbs measure for `z` if and
only if `rho B = z B * ∏_{B' ≤ B} (1 - rho B')` holds at every cube `B`. -/
theorem isGibbsMeasure_hierMeasure_iff {z : HierCube d → ℝ≥0} {rho : HierCube d → unitInterval}
    (hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (rho B'.1 : ℝ))) :
    IsGibbsMeasure z (hierMeasure rho) ↔
      ∀ B : HierCube d, (unitInterval.toNNReal (rho B) : ℝ≥0∞) =
        (z B : ℝ≥0∞) * ∏' B' : blocksBelow B,
          (unitInterval.toNNReal (unitInterval.symm (rho B'.1)) : ℝ≥0∞) := by
  classical
  let H := hierMeasure rho
  let φ : HierCube d → ℝ≥0∞ := fun D ↦ (toNNReal (σ (rho D)) : ℝ≥0∞)
  have hφ1 : ∀ D, φ D ≤ 1 := fun D ↦ ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (σ (rho D)).2.2)
  have hTD : IsTopDownMeasure rho H := isTopDownMeasure_hierMeasure hrho
  have hcyl (B : HierCube d) (ℬ : Finset (HierCube d)) (hB : B ∉ ℬ) :
      H {ω | ((insert B ℬ : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω} =
        if IsNonOverlap ((insert B ℬ : Finset (HierCube d)) : Set (HierCube d)) then
          (toNNReal (rho B) : ℝ≥0∞) * ((∏ C ∈ ℬ, (toNNReal (rho C) : ℝ≥0∞)) *
            ∏' D : blocksStrictAboveSet ((insert B ℬ : Finset _) : Set _), φ D.1)
        else 0 := by
    rw [hierMeasure_subset_finset]; split_ifs with hno
    · rw [Finset.prod_insert hB, mul_assoc]
    · rfl
  have hcyl_rhs (B : HierCube d) (ℬ : Finset (HierCube d)) (hB : B ∉ ℬ) :
      (z B : ℝ≥0∞) * H {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} =
        if IsNonOverlap ((insert B ℬ : Finset (HierCube d)) : Set (HierCube d)) then
          ((z B : ℝ≥0∞) * ∏' D : blocksBelow B, φ D.1) *
            ((∏ C ∈ ℬ, (toNNReal (rho C) : ℝ≥0∞)) *
              ∏' D : blocksStrictAboveSet ((insert B ℬ : Finset _) : Set _), φ D.1)
        else 0 := by
    have hno_iff : IsNonOverlap ((insert B ℬ : Finset (HierCube d)) : Set (HierCube d)) ↔
        IsNonOverlap (ℬ : Set (HierCube d)) ∧
          Disjoint (ℬ : Set (HierCube d)) (intersectBlocks B) := by
      rw [Finset.coe_insert, isNonOverlap_insert_of_notMem (by exact_mod_cast hB)]
    split_ifs with hno
    · obtain ⟨hnoℬ, hdisj⟩ := hno_iff.1 hno
      rw [hierMeasure_subset_inter_disjoint_intersectBlocks hrho ℬ B hnoℬ hdisj]
      let S₁ := blocksStrictAboveSet ((insert B ℬ : Finset (HierCube d)) : Set (HierCube d))
      let S₂ := blocksStrictAboveSet (ℬ : Set (HierCube d)) ∪ intersectBlocks B
      have hdisj_S₁ : Disjoint (blocksBelow B) S₁ := Set.disjoint_right.2 fun D hDS₁ hDB ↦ by
        obtain ⟨C, hC, hCD⟩ := mem_blocksStrictAboveSet.1 hDS₁
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hC) with rfl | hCℬ
        · exact not_lt_of_ge (mem_blocksBelow.1 hDB) hCD
        · exact Set.disjoint_left.1 hdisj hCℬ (mem_intersectBlocks.2 <|
            not_disjoint_iff_comparable.2 (Or.inl (hCD.le.trans (mem_blocksBelow.1 hDB))))
      have hS₂_eq : S₂ = blocksBelow B ∪ S₁ := by
        ext D; simp only [S₂, S₁, Finset.coe_insert, mem_union, mem_blocksStrictAboveSet,
          Set.mem_insert_iff, intersectBlocks_eq_strictAbove_union_below, mem_blocksStrictAbove,
          mem_blocksBelow]
        exact ⟨fun h ↦ h.elim (fun ⟨C, hCℬ, hCD⟩ ↦ Or.inr ⟨C, Or.inr hCℬ, hCD⟩)
            (fun h' ↦ h'.elim (fun hBD ↦ Or.inr ⟨B, Or.inl rfl, hBD⟩) Or.inl),
          fun h ↦ h.elim (Or.inr ∘ Or.inr) fun ⟨C, hc, hCD⟩ ↦
            hc.elim (fun hCB ↦ Or.inr (Or.inl (hCB ▸ hCD))) (fun hCℬ ↦ Or.inl ⟨C, hCℬ, hCD⟩)⟩
      rw [tprod_congr_set_coe φ hS₂_eq, ennreal_tprod_union_of_disjoint hφ1 hdisj_S₁]; ring
    · rw [hno_iff, not_and_or] at hno; rcases hno with hnot_no | hnot_disj
      · have h0 : H {ω | (ℬ : Set (HierCube d)) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} = 0 := by
          refine measure_mono_null (show {ω : Set (HierCube d) |
            (ℬ : Set _) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} ⊆ {ω | (ℬ : Set _) ⊆ ω} from
              fun _ h ↦ h.1) ?_
          have hm := hierMeasure_subset_finset rho ℬ
          rwa [ite_eq_right_iff.2 fun h ↦ absurd h hnot_no] at hm
        rw [h0, mul_zero]
      · rw [show {ω : Set (HierCube d) | (ℬ : Set _) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} = ∅ by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
          exact fun hsub hd ↦ hnot_disj (hd.mono_left hsub), measure_empty, mul_zero]
  constructor
  · intro hG
    have hgnz := (isGibbsMeasure_iff_gnz.1 hG).2
    let P_above (C : HierCube d) : ℝ≥0∞ := ∏' D : blocksAbove C, φ D.1
    have hstep (C : HierCube d) (hP : P_above C.parent ≠ 0) :
        (toNNReal (rho C) : ℝ≥0∞) = (z C : ℝ≥0∞) * ∏' D : blocksBelow C, φ D.1 ∧
          P_above C ≠ 0 := by
      let E₀ : Finset (HierCube d) := ∅
      have h1 := hcyl C E₀ (Finset.notMem_empty C)
      have h2 := hcyl_rhs C E₀ (Finset.notMem_empty C)
      have heq_sa : blocksStrictAboveSet ((insert C E₀ : Finset (HierCube d)) : Set (HierCube d)) =
          blocksAbove C.parent := by
        rw [← blocksStrictAbove_eq_blocksAbove_parent]; ext D; simp [E₀, blocksStrictAboveSet_def]
      have hnoC : IsNonOverlap ((insert C E₀ : Finset (HierCube d)) : Set (HierCube d)) := by
        simpa [E₀] using isNonOverlap_singleton C
      simp only [hnoC, ↓reduceIte, E₀, Finset.prod_empty, one_mul] at h1 h2
      rw [tprod_congr_set_coe φ heq_sa] at h1 h2
      have hgnzC := hgnz C MeasurableSet.univ
      rw [show {ω : Set (HierCube d) | C ∈ ω ∧ ω \ {C} ∈ Set.univ} =
          {ω | ((insert C (∅ : Finset (HierCube d)) : Finset _) : Set _) ⊆ ω} by ext; simp,
        show {ω : Set (HierCube d) | Disjoint ω (intersectBlocks C) ∧ ω \ {C} ∈ Set.univ} =
          {ω | ((∅ : Finset (HierCube d)) : Set _) ⊆ ω ∧ Disjoint ω (intersectBlocks C)} by
          ext; simp] at hgnzC
      have hbase : (toNNReal (rho C) : ℝ≥0∞) * P_above C.parent =
          ((z C : ℝ≥0∞) * ∏' D : blocksBelow C, φ D.1) * P_above C.parent :=
        h1.symm.trans (hgnzC.trans h2)
      have hP_top : P_above C.parent ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top (ennreal_tprod_le_one fun D ↦ hφ1 D.1)
      have heqC : (toNNReal (rho C) : ℝ≥0∞) = (z C : ℝ≥0∞) * ∏' D : blocksBelow C, φ D.1 :=
        (ENNReal.mul_left_inj hP hP_top).1 (by simpa only [mul_comm] using hbase)
      have hsing : (∏' D : ({C} : Set (HierCube d)), φ D.1) = φ C := by
        rw [← Finset.coe_singleton, Finset.tprod_subtype' ({C} : Finset _) φ, Finset.prod_singleton]
      have hφC_ne : φ C ≠ 0 := fun hφ0 ↦ by
        have hσ0 : σ (rho C) = 0 := by
          ext; simpa [unitInterval.coe_toNNReal] using
            congrArg ((↑) : ℝ≥0 → ℝ) (ENNReal.coe_eq_zero.1 hφ0)
        have hrho1 : rho C = 1 := by simpa using congrArg σ hσ0
        have hbelow_split : blocksBelow C = ({C} : Set (HierCube d)) ∪ blocksStrictBelow C := by
          ext D; simp [le_iff_eq_or_lt]
        have h0 : (∏' D : blocksBelow C, φ D.1) = 0 := by
          rw [tprod_congr_set_coe φ hbelow_split, ennreal_tprod_union_of_disjoint hφ1
            (Set.disjoint_singleton_left.2 fun h ↦ (mem_blocksStrictBelow.1 h).ne rfl),
            hsing, hφ0, zero_mul]
        rw [hrho1, h0, mul_zero] at heqC; norm_num at heqC
      have habove_split : blocksAbove C = ({C} : Set (HierCube d)) ∪ blocksAbove C.parent := by
        rw [← blocksStrictAbove_eq_blocksAbove_parent]; ext D; simp [le_iff_eq_or_lt, eq_comm]
      refine ⟨heqC, ?_⟩
      dsimp only [P_above]
      rw [tprod_congr_set_coe φ habove_split, ennreal_tprod_union_of_disjoint hφ1
        (by rw [← blocksStrictAbove_eq_blocksAbove_parent]
            exact Set.disjoint_singleton_left.2 fun h ↦ (mem_blocksStrictAbove.1 h).ne rfl), hsing]
      exact mul_ne_zero hφC_ne hP
    have hind : ∀ (N : ℕ) (C : HierCube d), P_above (C.iterParent N) ≠ 0 → P_above C ≠ 0 := by
      intro N; induction N with
      | zero => intro C h0; simpa using h0
      | succ N ih =>
        intro C hN1; rw [add_comm, HierCube.iterParent_add, HierCube.iterParent_one] at hN1
        exact (hstep C (ih C.parent hN1)).2
    intro B
    have hex : ∃ N : ℕ, P_above (B.parent.iterParent N) ≠ 0 := by
      by_contra hnone; push Not at hnone
      have hunion_sub : {ω : Set (HierCube d) | IsNonOverlap ω} ⊆
          ⋃ N : ℕ, {ω | Disjoint ω (blocksAbove (B.parent.iterParent N))} := fun ω hω ↦ by
        by_cases hd0 : Disjoint ω (blocksAbove B.parent)
        · exact Set.mem_iUnion.2 ⟨0, by simpa using hd0⟩
        · rw [Set.disjoint_left] at hd0; push Not at hd0; obtain ⟨C, hCω, hCB⟩ := hd0
          refine Set.mem_iUnion.2 ⟨(C.scale - B.parent.scale).toNat + 1,
            Set.disjoint_left.2 fun D hDω hDA ↦ ?_⟩
          have hCD : C < D := lt_of_le_of_lt
            (HierCube.iterParent_eq_of_le (mem_blocksAbove.1 hCB)).symm.le
            (lt_of_lt_of_le (by rw [HierCube.iterParent_add, HierCube.iterParent_one]
                                exact HierCube.lt_parent _) (mem_blocksAbove.1 hDA))
          exact C.toSet_nonempty.ne_empty
            ((isNonOverlap_iff.1 hω C hCω D hDω hCD.ne).eq_bot_of_le (le_iff_toSet_subset.1 hCD.le))
      have h1 : (1 : ℝ≥0∞) ≤ 0 := by
        rw [← hierMeasure_ae_isNonOverlap rho]
        exact (measure_mono hunion_sub).trans <| (measure_iUnion_null fun N ↦ by
          rw [hTD.measure_disjoint_blocksAbove (B.parent.iterParent N)]; exact hnone N).le
      exact zero_lt_one.not_ge h1
    obtain ⟨N, hN⟩ := hex
    exact (hstep B (hind N B.parent hN)).1
  · intro heq
    rw [isGibbsMeasure_iff_gnz]
    refine ⟨instIsProbabilityMeasureHierMeasure rho, fun B A hA ↦ ?_⟩
    let μ₁ := (H.restrict {ω | B ∈ ω}).map (· \ {B})
    let μ₂ := (z B : ℝ≥0∞) • ((H.restrict {ω | Disjoint ω (intersectBlocks B)}).map (· \ {B}))
    have hμ₁_fin : IsFiniteMeasure μ₁ :=
      ⟨by simp [μ₁, Measure.map_apply (measurable_sdiff_singleton B) MeasurableSet.univ,
        measure_lt_top H]⟩
    have hμ_eq : μ₁ = μ₂ := by
      refine measure_ext_of_subset_finset fun ℬ ↦ ?_
      have hm := measurableSet_subset_finset ℬ
      have hm_pre := hm.preimage (measurable_sdiff_singleton B)
      rw [Measure.map_apply (measurable_sdiff_singleton B) hm, Measure.restrict_apply hm_pre,
        smul_apply, smul_eq_mul, Measure.map_apply (measurable_sdiff_singleton B) hm,
        Measure.restrict_apply hm_pre]
      by_cases hB : B ∈ ℬ
      · have hemp : (fun S : Set (HierCube d) ↦ S \ {B}) ⁻¹' {S | (ℬ : Set _) ⊆ S} = ∅ := by
          ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact fun hsub ↦ (hsub (Finset.mem_coe.2 hB)).2 rfl
        simp [hemp]
      · have hlhs : (fun S : Set (HierCube d) ↦ S \ {B}) ⁻¹' {S | (ℬ : Set _) ⊆ S} ∩
            {ω | B ∈ ω} = {ω | ((insert B ℬ : Finset _) : Set _) ⊆ ω} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq,
            Finset.coe_insert, Set.insert_subset_iff]
          exact ⟨fun ⟨hsub, hBω⟩ ↦ ⟨hBω, hsub.trans Set.sdiff_subset⟩,
            fun ⟨hBω, hsub⟩ ↦ ⟨fun C hC ↦ ⟨hsub hC, fun hCB ↦ hB (hCB ▸ hC)⟩, hBω⟩⟩
        have hrhs : (fun S : Set (HierCube d) ↦ S \ {B}) ⁻¹' {S | (ℬ : Set _) ⊆ S} ∩
            {ω | Disjoint ω (intersectBlocks B)} =
            {ω | (ℬ : Set _) ⊆ ω ∧ Disjoint ω (intersectBlocks B)} := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
          refine ⟨fun ⟨hsub, hd⟩ ↦ ⟨hsub.trans Set.sdiff_subset, hd⟩, fun ⟨hsub, hd⟩ ↦ ⟨?_, hd⟩⟩
          intro C hC; refine ⟨hsub hC, fun hCB ↦ Set.disjoint_left.1 hd (hCB ▸ hsub hC) ?_⟩
          exact mem_intersectBlocks.2 fun h ↦ B.toSet_nonempty.ne_empty (disjoint_self.1 h)
        rw [hlhs, hrhs, hcyl B ℬ hB, hcyl_rhs B ℬ hB, heq B]
    have hA_pre := hA.preimage (measurable_sdiff_singleton B)
    have heval := congrArg (fun μ : Measure (Set (HierCube d)) ↦ μ A) hμ_eq
    dsimp only [μ₁, μ₂] at heval
    rw [Measure.map_apply (measurable_sdiff_singleton B) hA, Measure.restrict_apply hA_pre,
      smul_apply, smul_eq_mul, Measure.map_apply (measurable_sdiff_singleton B) hA,
      Measure.restrict_apply hA_pre,
      show (fun S ↦ S \ {B}) ⁻¹' A ∩ {ω | B ∈ ω} = {ω | B ∈ ω ∧ ω \ {B} ∈ A} by
        ext; simp [and_comm],
      show (fun S ↦ S \ {B}) ⁻¹' A ∩ {ω | Disjoint ω (intersectBlocks B)} =
        {ω | Disjoint ω (intersectBlocks B) ∧ ω \ {B} ∈ A} by ext; simp [and_comm]] at heval
    exact heval

/-- `topDownProb z` satisfies `topDownProb z B = z B * ∏_{B' ≤ B} (1 - topDownProb z B')` for all
`B` if and only if `partitionFn z B = ∏_{B' ≤ B} (1 + effActivity z B')` holds for all `B`. -/
theorem topDownProb_eq_z_mul_tprod_iff_partitionFn_eq_tprod (z : HierCube d → ℝ≥0) :
    (∀ B : HierCube d, (unitInterval.toNNReal (topDownProb z B) : ℝ≥0∞) =
      (z B : ℝ≥0∞) * ∏' B' : blocksBelow B,
        (unitInterval.toNNReal (unitInterval.symm (topDownProb z B'.1)) : ℝ≥0∞)) ↔
      ∀ B : HierCube d,
        partitionFn z B = ∏' B' : blocksBelow B, (1 + (effActivity z B'.1 : ℝ≥0∞)) := by
  refine ⟨fun h Λ ↦ ?_, fun h B ↦ ?_⟩
  · let zΛ := restrictActivity z Λ
    have hzΛ_eq : ∀ B : HierCube d, (toNNReal (topDownProb zΛ B) : ℝ≥0∞) =
        (zΛ B : ℝ≥0∞) * ∏' B' : blocksBelow B, (toNNReal (σ (topDownProb zΛ B'.1)) : ℝ≥0∞) := by
      intro B; dsimp only [zΛ]; by_cases hBΛ : B ≤ Λ
      · rw [topDownProb_restrict_of_le z hBΛ, restrictActivity_of_le z hBΛ, h B]
        congr 1; exact tprod_congr fun B' ↦ by
          rw [topDownProb_restrict_of_le z ((mem_blocksBelow.1 B'.2).trans hBΛ)]
      · rw [topDownProb_restrict_of_not_le z hBΛ, restrictActivity_of_not_le z hBΛ]; simp
    have hrhoΛ :
        ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (topDownProb zΛ B'.1 : ℝ)) := by
      intro B; rw [summable_blocksAbove_topDownProb_iff_effActivity,
        summable_blocksAbove_effActivity_iff_cube zΛ B Λ.parent]
      have h0 : (fun B' : blocksAbove Λ.parent ↦ effActivity zΛ B'.1) = fun _ ↦ 0 :=
        funext fun B' ↦ effActivity_restrict_of_not_le z
          (not_le_of_gt (lt_of_lt_of_le Λ.lt_parent (mem_blocksAbove.1 B'.2)))
      rw [h0]; exact summable_zero
    have hGΛ : IsGibbsMeasure zΛ (hierMeasure (topDownProb zΛ)) :=
      (isGibbsMeasure_hierMeasure_iff hrhoΛ).2 hzΛ_eq
    have hTDΛ : IsTopDownMeasure (topDownProb zΛ) (hierMeasure (topDownProb zΛ)) :=
      isTopDownMeasure_hierMeasure hrhoΛ
    have heq_h1 := hGΛ.measure_disjoint_intersectBlocks_eq Λ MeasurableSet.univ
    simp only [mem_univ, and_true] at heq_h1
    have hSA1 : hierMeasure (topDownProb zΛ) {ω | Disjoint ω (blocksStrictAbove Λ)} = 1 := by
      rw [blocksStrictAbove_eq_blocksAbove_parent, hTDΛ.measure_disjoint_blocksAbove Λ.parent,
        show (fun B' : blocksAbove Λ.parent ↦ (toNNReal (σ (topDownProb zΛ B'.1)) : ℝ≥0∞)) =
          fun _ ↦ 1 from funext fun B' ↦ by
            rw [topDownProb_restrict_of_not_le z
              (not_le_of_gt (lt_of_lt_of_le Λ.lt_parent (mem_blocksAbove.1 B'.2)))]; simp,
        tprod_one]
    have hinter_eq : hierMeasure (topDownProb zΛ) {ω | Disjoint ω (intersectBlocks Λ)} =
        (∏' B' : blocksBelow Λ, (1 + (effActivity z B'.1 : ℝ≥0∞)))⁻¹ := by
      have h0 := hierMeasure_subset_inter_disjoint_intersectBlocks hrhoΛ ∅ Λ
        (by simpa using isNonOverlap_empty d) (by simp)
      simp only [Finset.prod_empty, one_mul] at h0
      have hsub_emp : {ω : Set (HierCube d) | Disjoint ω (intersectBlocks Λ)} =
          {ω | ((∅ : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω ∧
            Disjoint ω (intersectBlocks Λ)} := by ext; simp
      have heq_emp : blocksStrictAboveSet ((∅ : Finset (HierCube d)) : Set (HierCube d)) ∪
          intersectBlocks Λ = blocksStrictAbove Λ ∪ blocksBelow Λ := by
        rw [Finset.coe_empty,
          show blocksStrictAboveSet (∅ : Set (HierCube d)) = ∅ by simp [blocksStrictAboveSet_def],
          empty_union, intersectBlocks_eq_strictAbove_union_below]
      rw [hsub_emp, h0, tprod_congr_set_coe (fun D ↦ (toNNReal (σ (topDownProb zΛ D)) : ℝ≥0∞))
        heq_emp,
        ennreal_tprod_union_of_disjoint
          (φ := fun D ↦ (toNNReal (σ (topDownProb zΛ D)) : ℝ≥0∞))
          (fun D ↦ ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1
            ((unitInterval.coe_toNNReal _).symm ▸ unitInterval.le_one _)))
          (disjoint_blocksStrictAbove_blocksBelow Λ),
        show (fun B' : blocksStrictAbove Λ ↦ (toNNReal (σ (topDownProb zΛ B'.1)) : ℝ≥0∞)) =
          fun _ ↦ 1 from funext fun B' ↦ by
            rw [topDownProb_restrict_of_not_le z (not_le_of_gt (mem_blocksStrictAbove.1 B'.2))]
            simp,
        tprod_one, one_mul,
        show (fun B' : blocksBelow Λ ↦ (toNNReal (σ (topDownProb zΛ B'.1)) : ℝ≥0∞)) =
          fun B' ↦ (toNNReal (σ (topDownProb z B'.1)) : ℝ≥0∞) from funext fun B' ↦ by
            rw [topDownProb_restrict_of_le z (mem_blocksBelow.1 B'.2)]]
      exact tprod_blocksBelow_symm_topDownProb z Λ
    rw [hSA1, mul_one, partitionFn_restrict_of_le z le_rfl, hinter_eq] at heq_h1
    simpa only [inv_inv] using congrArg Inv.inv heq_h1.symm
  · rw [coe_toNNReal_topDownProb_eq_div_partitionFn, div_eq_mul_inv, h B,
      tprod_blocksBelow_symm_topDownProb]

end GibbsHierarchicalEquivalence

section ExistenceAndUniqueness

variable {d : ℕ} [NeZero d]

/-- The fragmentation condition on an activity `z`: every cube `Λ` with infinite partition function
has infinite bare-activity sum over its subcubes with finite partition function. -/
def SatisfiesFragCond (z : HierCube d → ℝ≥0) : Prop :=
  ∀ Λ : HierCube d, partitionFn z Λ = ⊤ → ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) = ⊤

/-- The condensation condition on an activity `z`: the effective activity `effActivity z` is
summable along `blocksAbove B` for every cube `B`. -/
def SatisfiesCondCond (z : HierCube d → ℝ≥0) : Prop :=
  ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ effActivity z B'.1)

/-- Definitional expansion of `SatisfiesFragCond`. -/
theorem satisfiesFragCond_def (z : HierCube d → ℝ≥0) :
    SatisfiesFragCond z ↔
      ∀ Λ : HierCube d, partitionFn z Λ = ⊤ → ∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) = ⊤ :=
  Iff.rfl

/-- Definitional expansion of `SatisfiesCondCond`. -/
theorem satisfiesCondCond_def (z : HierCube d → ℝ≥0) :
    SatisfiesCondCond z ↔
      ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ effActivity z B'.1) :=
  Iff.rfl

/-- No activity can simultaneously violate both `SatisfiesFragCond` and `SatisfiesCondCond`. -/
theorem satisfiesFragCond_or_satisfiesCondCond (z : HierCube d → ℝ≥0) :
    SatisfiesFragCond z ∨ SatisfiesCondCond z := by
  by_cases hex : ∃ Λ : HierCube d, partitionFn z Λ = ⊤
  · obtain ⟨Λ, htop⟩ := hex
    exact Or.inr fun B ↦ summable_blocksAbove_effActivity_of_partitionFn_eq_top htop B
  · exact Or.inl fun Λ htop ↦ absurd ⟨Λ, htop⟩ hex

/-- When `SatisfiesFragCond z` and `SatisfiesCondCond z` hold, `hierMeasure (topDownProb z)` is a
GNZ Gibbs measure for `z`. -/
theorem isGibbsMeasure_hierMeasure_topDownProb {z : HierCube d → ℝ≥0}
    (h₁ : SatisfiesFragCond z) (h₂ : SatisfiesCondCond z) :
    IsGibbsMeasure z (hierMeasure (topDownProb z)) := by
  have hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (topDownProb z B'.1 : ℝ)) :=
    fun B ↦ (summable_blocksAbove_topDownProb_iff_effActivity z B).2 (h₂ B)
  rw [isGibbsMeasure_hierMeasure_iff hrho, topDownProb_eq_z_mul_tprod_iff_partitionFn_eq_tprod]
  exact fun Λ ↦ (partitionFn_eq_tprod_iff z Λ).2 (h₁ Λ)

/-- Every GNZ Gibbs measure for `z` coincides with `hierMeasure (topDownProb z)`. -/
theorem IsGibbsMeasure.eq_hierMeasure {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hP : IsGibbsMeasure z P) : P = hierMeasure (topDownProb z) :=
  eq_hierMeasure_of_isTopDownMeasure hP.isTopDownMeasure

/-- Existence of a GNZ Gibbs measure for `z` implies `SatisfiesCondCond z`. -/
theorem IsGibbsMeasure.satisfiesCondCond {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hP : IsGibbsMeasure z P) : SatisfiesCondCond z :=
  fun B ↦ (summable_blocksAbove_topDownProb_iff_effActivity z B).1
    (hP.isTopDownMeasure.summable_blocksAbove B)

/-- Existence of a GNZ Gibbs measure for `z` implies `SatisfiesFragCond z`. -/
theorem IsGibbsMeasure.satisfiesFragCond {z : HierCube d → ℝ≥0} {P : Measure (Set (HierCube d))}
    (hP : IsGibbsMeasure z P) : SatisfiesFragCond z := by
  have hH : IsGibbsMeasure z (hierMeasure (topDownProb z)) := hP.eq_hierMeasure ▸ hP
  have hrho : ∀ B : HierCube d, Summable (fun B' : blocksAbove B ↦ (topDownProb z B'.1 : ℝ)) :=
    fun B ↦ hP.isTopDownMeasure.summable_blocksAbove B
  rw [isGibbsMeasure_hierMeasure_iff hrho,
    topDownProb_eq_z_mul_tprod_iff_partitionFn_eq_tprod] at hH
  exact fun Λ ↦ (partitionFn_eq_tprod_iff z Λ).1 (hH Λ)

/-- Necessary and sufficient conditions for the existence of a GNZ Gibbs measure for `z`. -/
theorem gibbsMeasures_nonempty_iff (z : HierCube d → ℝ≥0) :
    (gibbsMeasures z).Nonempty ↔ SatisfiesFragCond z ∧ SatisfiesCondCond z :=
  ⟨fun ⟨_, hP⟩ ↦ ⟨(mem_gibbsMeasures.1 hP).satisfiesFragCond,
      (mem_gibbsMeasures.1 hP).satisfiesCondCond⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨hierMeasure (topDownProb z),
      mem_gibbsMeasures.2 (isGibbsMeasure_hierMeasure_topDownProb h₁ h₂)⟩⟩

/-- At most one GNZ Gibbs measure exists for any activity `z`. -/
theorem gibbsMeasures_subsingleton (z : HierCube d → ℝ≥0) : (gibbsMeasures z).Subsingleton :=
  fun _ hP₁ _ hP₂ ↦
    (mem_gibbsMeasures.1 hP₁).eq_hierMeasure.trans (mem_gibbsMeasures.1 hP₂).eq_hierMeasure.symm

/-- When `SatisfiesFragCond z` and `SatisfiesCondCond z` hold, `gibbsMeasures z` is the singleton
`{hierMeasure (topDownProb z)}`. -/
theorem gibbsMeasures_eq_singleton {z : HierCube d → ℝ≥0}
    (h₁ : SatisfiesFragCond z) (h₂ : SatisfiesCondCond z) :
    gibbsMeasures z = {hierMeasure (topDownProb z)} :=
  Set.ext fun _ ↦ ⟨fun hP ↦ (mem_gibbsMeasures.1 hP).eq_hierMeasure,
    fun h ↦ h.symm ▸ mem_gibbsMeasures.2 (isGibbsMeasure_hierMeasure_topDownProb h₁ h₂)⟩

/-- Existence and uniqueness of the GNZ Gibbs measure under `SatisfiesFragCond z` and
`SatisfiesCondCond z`. -/
theorem existsUnique_isGibbsMeasure {z : HierCube d → ℝ≥0}
    (h₁ : SatisfiesFragCond z) (h₂ : SatisfiesCondCond z) :
    ∃! P, P ∈ gibbsMeasures z :=
  ⟨hierMeasure (topDownProb z), mem_gibbsMeasures.2 (isGibbsMeasure_hierMeasure_topDownProb h₁ h₂),
    fun _ hP ↦ (mem_gibbsMeasures.1 hP).eq_hierMeasure⟩

/-- Necessary and sufficient scale-indexed summability conditions for the existence of a Gibbs
measure when the activity `z` is homogeneous. -/
theorem gibbsMeasures_nonempty_iff_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z) :
    (gibbsMeasures z).Nonempty ↔
      Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))) ∧
        Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ))) := by
  rw [gibbsMeasures_nonempty_iff]
  have hcond : SatisfiesCondCond z ↔
      Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ))) :=
    ⟨fun h ↦ (summable_blocksAbove_effActivity_iff_of_isHomogeneous hz (unitCube d)).1
        (h (unitCube d)),
      fun h B ↦ (summable_blocksAbove_effActivity_iff_of_isHomogeneous hz B).2 h⟩
  rw [hcond]; refine and_congr_left fun _ ↦ ⟨fun hfrag ↦ ?_, fun hsum Λ htop ↦ ?_⟩
  · by_contra hnsum
    have hall_top : ∀ B : HierCube d, partitionFn z B = ⊤ := fun B ↦ top_unique <| not_lt.1 <| by
      rwa [partitionFn_lt_top_iff_summable, summable_blocksBelow_iff_of_isHomogeneous hz B]
    have hemp : finitePFBlocks z (unitCube d) = ∅ := by ext B; simp [hall_top B]
    have h0 := hfrag (unitCube d) (hall_top (unitCube d))
    rw [tsum_congr_set_coe (fun B ↦ (z B : ℝ≥0∞)) hemp, tsum_empty] at h0
    exact ENNReal.zero_ne_top h0
  · exact absurd htop ((partitionFn_ne_top_iff_summable z Λ).2
      ((summable_blocksBelow_iff_of_isHomogeneous hz Λ).2 hsum))

/-- Existence and uniqueness of the GNZ Gibbs measure for a homogeneous activity under the two
scale-indexed summability conditions. -/
theorem existsUnique_isGibbsMeasure_of_isHomogeneous {z : HierCube d → ℝ≥0}
    (hz : IsHomogeneous z)
    (h₁ : Summable (fun j : ℕ ↦ (2 : ℝ≥0) ^ (d * j) * z (originCube d (-(j : ℤ)))))
    (h₂ : Summable (fun j : ℕ ↦ effActivity z (originCube d (j : ℤ)))) :
    ∃! P, P ∈ gibbsMeasures z := by
  obtain ⟨hf, hc⟩ := (gibbsMeasures_nonempty_iff z).1
    ((gibbsMeasures_nonempty_iff_of_isHomogeneous hz).2 ⟨h₁, h₂⟩)
  exact existsUnique_isGibbsMeasure hf hc

/-- For a cube `Λ` with `partitionFn z Λ = ⊤`, the bare activity diverges on `finitePFBlocks z Λ`
if and only if `Λ` contains a sequence of pairwise disjoint subcubes with finite partition functions
whose infinite product diverges. -/
theorem tsum_finitePFBlocks_eq_top_iff_exists_disjoint_seq {z : HierCube d → ℝ≥0}
    {Λ : HierCube d} (htop : partitionFn z Λ = ⊤) :
    (∑' B : finitePFBlocks z Λ, (z B.1 : ℝ≥0∞) = ⊤) ↔
      ∃ S : ℕ → HierCube d, (∀ j, S j ≤ Λ) ∧
        Pairwise (fun i j ↦ Disjoint (S i).toSet (S j).toSet) ∧
        (∀ j, partitionFn z (S j) < ⊤) ∧ ∏' j : ℕ, partitionFn z (S j) = ⊤ := by
  constructor
  · intro htsum
    have hprod_max : ∏' M : maxFinitePFBlocks z Λ, partitionFn z M.1 = ⊤ := by
      rw [← tprod_blocksBelow_eq_tprod_maxFinitePFBlocks]
      exact ((partitionFn_eq_tprod_iff_of_eq_top htop).2 htsum).symm.trans htop
    have hinf : Infinite (maxFinitePFBlocks z Λ) := by
      rw [← not_finite_iff_infinite]; intro hfin
      let _ : Fintype (maxFinitePFBlocks z Λ) := Fintype.ofFinite _
      rw [tprod_fintype] at hprod_max
      exact (ENNReal.prod_ne_top fun M _ ↦
        (mem_finitePFBlocks.1 (mem_maxFinitePFBlocks.1 M.2).1).2.ne) hprod_max
    obtain ⟨f_inj, hf_inj⟩ := exists_injective_nat (maxFinitePFBlocks z Λ)
    obtain ⟨e⟩ := Function.Embedding.antisymm
      (Infinite.natEmbedding (maxFinitePFBlocks z Λ)) ⟨f_inj, hf_inj⟩
    refine ⟨fun j ↦ (e j).1, fun j ↦ (mem_finitePFBlocks.1 (mem_maxFinitePFBlocks.1 (e j).2).1).1,
      fun i j hij ↦ ?_, fun j ↦ (mem_finitePFBlocks.1 (mem_maxFinitePFBlocks.1 (e j).2).1).2, ?_⟩
    · have hno := isNonOverlap_maxBlocks (finitePFBlocks z Λ)
      exact (isNonOverlap_iff.1 hno) (e i).1 (maxFinitePFBlocks_def z Λ ▸ (e i).2)
        (e j).1 (maxFinitePFBlocks_def z Λ ▸ (e j).2)
        fun h ↦ hij (e.injective (Subtype.ext h))
    · rw [← hprod_max]; exact e.tprod_eq fun M : maxFinitePFBlocks z Λ ↦ partitionFn z M.1
  · rintro ⟨S, hSΛ, hdisj, hfin, hprod⟩
    let U : Set (HierCube d) := ⋃ j ∈ (Set.univ : Set ℕ), blocksBelow (S j)
    have hU_sub : U ⊆ finitePFBlocks z Λ := fun B hB ↦ by
      obtain ⟨j, _, hBS⟩ := Set.mem_iUnion₂.1 hB
      exact mem_finitePFBlocks.2 ⟨(mem_blocksBelow.1 hBS).trans (hSΛ j),
        (partitionFn_mono_cube z (mem_blocksBelow.1 hBS)).trans_lt (hfin j)⟩
    have hU_disj : (Set.univ : Set ℕ).PairwiseDisjoint (fun j ↦ blocksBelow (S j)) :=
      fun i _ j _ hij ↦ Set.disjoint_left.2 fun B hBi hBj ↦ B.toSet_nonempty.ne_empty <|
        disjoint_self.1 <| (hdisj hij).mono (le_iff_toSet_subset.1 (mem_blocksBelow.1 hBi))
          (le_iff_toSet_subset.1 (mem_blocksBelow.1 hBj))
    have hprod_univ : ∏' j : (Set.univ : Set ℕ), partitionFn z (S j.1) = ⊤ := by
      rw [← hprod]; exact (Equiv.Set.univ ℕ).tprod_eq (fun j : ℕ ↦ partitionFn z (S j))
    have htop_prod : ∏' B : finitePFBlocks z Λ, (1 + (z B.1 : ℝ≥0∞)) = ⊤ := top_le_iff.1 <| by
      calc (⊤ : ℝ≥0∞) = ∏' j : (Set.univ : Set ℕ), partitionFn z (S j.1) := hprod_univ.symm
        _ ≤ ∏' j : (Set.univ : Set ℕ), ∏' B : blocksBelow (S j.1), (1 + (z B.1 : ℝ≥0∞)) :=
            ennreal_tprod_le_tprod (fun j ↦ partitionFn_le_tprod_one_add z (S j.1))
              (Or.inl fun j ↦ one_le_partitionFn z (S j.1))
        _ = ∏' B : U, (1 + (z B.1 : ℝ≥0∞)) :=
            (ennreal_tprod_biUnion_of_one_le (f := fun B : HierCube d ↦ 1 + (z B : ℝ≥0∞))
              (fun _ ↦ le_self_add) hU_disj).symm
        _ ≤ ∏' B : finitePFBlocks z Λ, (1 + (z B.1 : ℝ≥0∞)) :=
            (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
              (Set.inclusion hU_sub) (Set.inclusion_injective hU_sub)
              (fun _ _ ↦ le_self_add) (fun _ ↦ le_rfl)
              (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)
    exact not_ne_iff.1 (mt ENNReal.tsum_coe_ne_top_iff_summable.1 fun hs ↦
      ((ennreal_tprod_one_add_coe_lt_top_iff_summable _).2 hs).ne htop_prod)

private lemma measure_disjoint_blocksStrictAbove_eq_one_of_eq_top {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) {Λ : HierCube d}
    (htop : partitionFn z Λ = ⊤) :
    P {ω | Disjoint ω (blocksStrictAbove Λ)} = 1 := by
  rw [blocksStrictAbove_eq_blocksAbove_parent, hP.isTopDownMeasure.measure_disjoint_blocksAbove,
    show (fun B' : blocksAbove Λ.parent ↦ (toNNReal (σ (topDownProb z B'.1)) : ℝ≥0∞)) =
      fun _ ↦ 1 from funext fun B' ↦ by
        rw [coe_toNNReal_symm_topDownProb,
          effActivity_eq_zero_of_lt_partitionFn_eq_top
            (lt_of_lt_of_le Λ.lt_parent (mem_blocksAbove.1 B'.2)) htop,
          ENNReal.coe_zero, add_zero, inv_one],
    tprod_one]

/-- Under a Gibbs measure `P`, `partitionFn z Λ = ⊤` holds if and only if `ω` almost surely
contains infinitely many subcubes of `Λ`. -/
theorem IsGibbsMeasure.partitionFn_eq_top_iff_infinite_blocksBelow_one {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (Λ : HierCube d) :
    partitionFn z Λ = ⊤ ↔ P {ω | (ω ∩ blocksBelow Λ).Infinite} = 1 := by
  have := hP.isProbabilityMeasure
  refine ⟨fun htop ↦ le_antisymm prob_le_one ?_, fun h1 ↦ ?_⟩
  · rw [← measure_disjoint_blocksStrictAbove_eq_one_of_eq_top hP htop,
      ← hP.measure_disjoint_blocksStrictAbove_inter_infinite_of_eq_top htop]
    exact measure_mono fun _ h ↦ h.2
  · by_contra hne
    have h0 : P {ω | (ω ∩ blocksBelow Λ).Infinite} = 0 :=
      measure_inter_infinite_eq_zero <| ne_top_of_le_ne_top
        (ENNReal.tsum_coe_ne_top_iff_summable.2 ((partitionFn_ne_top_iff_summable z Λ).1 hne))
        (tsum_le_tsum (fun B' : blocksBelow Λ ↦ hP.measure_mem_le B'.1))
    exact zero_ne_one (h0.symm.trans h1)

/-- Under a Gibbs measure `P`, `partitionFn z Λ = ⊤` holds if and only if
`P {ω | (ω ∩ blocksBelow Λ).Finite} < 1`. -/
theorem IsGibbsMeasure.partitionFn_eq_top_iff_finite_blocksBelow_lt_one {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (Λ : HierCube d) :
    partitionFn z Λ = ⊤ ↔ P {ω | (ω ∩ blocksBelow Λ).Finite} < 1 := by
  have := hP.isProbabilityMeasure
  have hc := measure_compl (μ := P) (measurableSet_inter_finite (blocksBelow Λ))
    (measure_ne_top P _)
  rw [measure_univ] at hc
  change P {ω | (ω ∩ blocksBelow Λ).Infinite} = 1 - P {ω | (ω ∩ blocksBelow Λ).Finite} at hc
  constructor
  · intro htop
    have h1 := (hP.partitionFn_eq_top_iff_infinite_blocksBelow_one Λ).1 htop
    by_contra hge
    have hf1 : P {ω | (ω ∩ blocksBelow Λ).Finite} = 1 := le_antisymm prob_le_one (not_lt.1 hge)
    rw [hf1, tsub_self] at hc; exact zero_ne_one (hc.symm.trans h1)
  · intro hlt
    by_contra hne
    have h0 : P {ω | (ω ∩ blocksBelow Λ).Infinite} = 0 :=
      measure_inter_infinite_eq_zero <| ne_top_of_le_ne_top
        (ENNReal.tsum_coe_ne_top_iff_summable.2 ((partitionFn_ne_top_iff_summable z Λ).1 hne))
        (tsum_le_tsum (fun B' : blocksBelow Λ ↦ hP.measure_mem_le B'.1))
    have hc' := measure_compl (μ := P) (measurableSet_inter_finite (blocksBelow Λ)).compl
      (measure_ne_top P _)
    rw [compl_compl, measure_univ,
      show {ω : Set (HierCube d) | (ω ∩ blocksBelow Λ).Finite}ᶜ =
        {ω | (ω ∩ blocksBelow Λ).Infinite} from rfl, h0, tsub_zero] at hc'
    exact hlt.ne hc'

/-- Under a Gibbs measure `P`, `partitionFn z Λ = ⊤` holds if and only if the void probability
`P {ω | Disjoint ω (blocksBelow Λ)}` vanishes. -/
theorem IsGibbsMeasure.partitionFn_eq_top_iff_disjoint_blocksBelow_zero {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) (Λ : HierCube d) :
    partitionFn z Λ = ⊤ ↔ P {ω | Disjoint ω (blocksBelow Λ)} = 0 := by
  have := hP.isProbabilityMeasure
  refine ⟨fun htop ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 := (hP.partitionFn_eq_top_iff_infinite_blocksBelow_one Λ).1 htop
    have hc := measure_compl (μ := P) (measurableSet_inter_finite (blocksBelow Λ)).compl
      (measure_ne_top P _)
    rw [compl_compl, measure_univ,
      show {ω : Set (HierCube d) | (ω ∩ blocksBelow Λ).Finite}ᶜ =
        {ω | (ω ∩ blocksBelow Λ).Infinite} from rfl, h1, tsub_self] at hc
    exact measure_mono_null (fun ω hω ↦ by simp [hω.inter_eq]) hc
  · by_contra hne
    have hSA_pos : P {ω | Disjoint ω (blocksStrictAbove Λ)} ≠ 0 := by
      rw [blocksStrictAbove_eq_blocksAbove_parent,
        hP.isTopDownMeasure.measure_disjoint_blocksAbove]
      simp_rw [coe_toNNReal_symm_topDownProb]
      rw [← ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add]
      exact mt ENNReal.inv_eq_zero.1
        ((ennreal_tprod_one_add_coe_lt_top_iff_summable _).2 (hP.satisfiesCondCond Λ.parent)).ne
    have hI_pos : P {ω | Disjoint ω (intersectBlocks Λ)} ≠ 0 := by
      have heq := hP.measure_disjoint_intersectBlocks_eq Λ MeasurableSet.univ
      simp only [mem_univ, and_true] at heq; rw [heq]
      exact mul_ne_zero (ENNReal.inv_ne_zero.2 hne) hSA_pos
    exact hI_pos (measure_mono_null (fun ω hω ↦ hω.mono_right (by
      rw [intersectBlocks_eq_union_above_below]; exact Set.subset_union_right)) h0)

end ExistenceAndUniqueness

section PairCorrelation

variable {d : ℕ} [NeZero d]

/-- Decidable non-overlap predicate on a pair `{B, B'}` of cubes in positive dimension. -/
instance instDecidableIsNonOverlapPair (B B' : HierCube d) :
    Decidable (IsNonOverlap ({B, B'} : Set (HierCube d))) :=
  decidable_of_iff (B = B' ∨ ¬(B ≤ B' ∨ B' ≤ B)) (by
    rw [isNonOverlap_pair, ← not_disjoint_iff_comparable, not_not])

/-- The ancestor-product correlation factor `R(B) = (∏_{B' ≥ B} (1 + effActivity z B')) - 1`. -/
noncomputable def corrFactor (z : HierCube d → ℝ≥0) (B : HierCube d) : ℝ≥0∞ :=
  (∏' B' : blocksAbove B, (1 + (effActivity z B'.1 : ℝ≥0∞))) - 1

/-- Definitional expansion of `corrFactor`. -/
theorem corrFactor_def (z : HierCube d → ℝ≥0) (B : HierCube d) :
    corrFactor z B = (∏' B' : blocksAbove B, (1 + (effActivity z B'.1 : ℝ≥0∞))) - 1 := by
  rw [corrFactor]

/-- Adding `1` to `corrFactor z B` recovers the ancestor product over `blocksAbove B`. -/
theorem one_add_corrFactor (z : HierCube d → ℝ≥0) (B : HierCube d) :
    1 + corrFactor z B = ∏' B' : blocksAbove B, (1 + (effActivity z B'.1 : ℝ≥0∞)) := by
  rw [corrFactor_def]; exact add_tsub_cancel_of_le (one_le_tprod fun _ ↦ le_self_add)

/-- Under `SatisfiesCondCond z`, `corrFactor z B` is finite for every cube `B`. -/
theorem corrFactor_lt_top_of_satisfiesCondCond {z : HierCube d → ℝ≥0}
    (h₂ : SatisfiesCondCond z) (B : HierCube d) : corrFactor z B < ⊤ := by
  rw [corrFactor_def]
  exact tsub_le_self.trans_lt ((ennreal_tprod_one_add_coe_lt_top_iff_summable _).2 (h₂ B))

/-- `corrFactor z` is antitone with respect to cube inclusion. -/
theorem corrFactor_antitone (z : HierCube d → ℝ≥0) : Antitone (corrFactor z) := by
  intro B₁ B₂ hle
  rw [corrFactor_def, corrFactor_def]
  have hsub : blocksAbove B₂ ⊆ blocksAbove B₁ :=
    fun _ h ↦ mem_blocksAbove.2 (hle.trans (mem_blocksAbove.1 h))
  refine tsub_le_tsub_right ?_ 1
  exact (ennreal_multipliable_of_one_le fun _ ↦ le_self_add).tprod_le_tprod_of_inj
    (Set.inclusion hsub) (Set.inclusion_injective hsub)
    (fun _ _ ↦ le_self_add) (fun _ ↦ le_rfl)
    (ennreal_multipliable_of_one_le fun _ ↦ le_self_add)

/-- Under `SatisfiesCondCond z`, `corrFactor z (Λ n)` converges to `0` along any exhausting cube
sequence `Λ`. -/
theorem tendsto_corrFactor_exhausting {z : HierCube d → ℝ≥0} (h₂ : SatisfiesCondCond z)
    {Λ : ℕ → HierCube d} (hΛ : IsExhaustingCubeSeq Λ) :
    Filter.Tendsto (fun n : ℕ ↦ corrFactor z (Λ n)) Filter.atTop (nhds 0) := by
  let B₀ := Λ 0
  have htail_tendsto :
      Tendsto (fun n : ℕ ↦ ∑' B' : blocksAbove (Λ n), (effActivity z B'.1 : ℝ≥0∞))
        atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun _ h ↦ absurd h not_lt_zero, fun ε hε ↦ ?_⟩
    obtain ⟨F, hF⟩ := ((tendsto_order.1 (ENNReal.tendsto_tsum_compl_atTop_zero
      (ENNReal.tsum_coe_ne_top_iff_summable.2 (h₂ B₀)))).2 ε hε).exists
    have hev : ∀ᶠ n in atTop, ∀ x ∈ F, x.1.parent ≤ Λ n :=
      (Filter.eventually_all_finset F).2 fun x _ ↦ hΛ.eventually_le x.1.parent
    filter_upwards [hev] with n hn
    have hB₀n : B₀ ≤ Λ n := hΛ.1 (Nat.zero_le n)
    let emb : blocksAbove (Λ n) → {x : blocksAbove B₀ // x ∉ F} := fun B' ↦
      ⟨⟨B'.1, mem_blocksAbove.2 (hB₀n.trans (mem_blocksAbove.1 B'.2))⟩,
        fun hxF ↦ not_lt_of_ge (mem_blocksAbove.1 B'.2)
          (lt_of_lt_of_le B'.1.lt_parent (hn _ hxF))⟩
    have hinj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun y : {x : blocksAbove B₀ // x ∉ F} ↦ y.1.1) h)
    exact (tsum_comp_le_tsum_of_injective hinj
      fun y : {x : blocksAbove B₀ // x ∉ F} ↦ (effActivity z y.1.1 : ℝ≥0∞)).trans_lt hF
  have h1_ne_top : 1 + corrFactor z B₀ ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (corrFactor_lt_top_of_satisfiesCondCond h₂ B₀).ne⟩
  have hprod_tendsto :
      Tendsto (fun n : ℕ ↦ (1 + corrFactor z B₀) *
          ∑' B' : blocksAbove (Λ n), (effActivity z B'.1 : ℝ≥0∞))
        atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul htail_tendsto (Or.inr h1_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hprod_tendsto
    (fun _ ↦ zero_le) fun n ↦ ?_
  calc corrFactor z (Λ n)
      ≤ (1 + corrFactor z (Λ n)) *
          ∑' B' : blocksAbove (Λ n), (effActivity z B'.1 : ℝ≥0∞) := by
        rw [one_add_corrFactor]; conv_lhs => rw [corrFactor_def]
        exact tprod_one_add_sub_one_le _
    _ ≤ (1 + corrFactor z B₀) *
          ∑' B' : blocksAbove (Λ n), (effActivity z B'.1 : ℝ≥0∞) := by
        gcongr; exact corrFactor_antitone z (hΛ.1 (Nat.zero_le n))

private lemma hierMeasure_mem_eq {rho : HierCube d → unitInterval} (C : HierCube d) :
    hierMeasure rho {ω | C ∈ ω} =
      (toNNReal (rho C) : ℝ≥0∞) * ∏' D : blocksStrictAbove C, (toNNReal (σ (rho D.1)) : ℝ≥0∞) := by
  have hsub : {ω : Set (HierCube d) | C ∈ ω} =
      {ω | (({C} : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω} := by ext; simp
  have hno : IsNonOverlap (({C} : Finset (HierCube d)) : Set (HierCube d)) := by
    simpa using isNonOverlap_singleton C
  rw [hsub, hierMeasure_subset_finset, ite_eq_left_iff.2 fun h ↦ absurd hno h,
    Finset.prod_singleton]
  congr 1; exact tprod_congr_set_coe (fun D ↦ (toNNReal (σ (rho D)) : ℝ≥0∞))
    (by ext D; simp [blocksStrictAboveSet_def])

/-- Explicit two-cube occurrence factorization for any GNZ Gibbs measure `P` and distinct cubes
`B ≠ B'`. -/
theorem IsGibbsMeasure.measure_pair_subset {z : HierCube d → ℝ≥0}
    {P : Measure (Set (HierCube d))} (hP : IsGibbsMeasure z P) {B B' : HierCube d}
    (hne : B ≠ B') :
    P {ω | ({B, B'} : Set (HierCube d)) ⊆ ω} =
      if IsNonOverlap ({B, B'} : Set (HierCube d)) then
        P {ω | B ∈ ω} * P {ω | B' ∈ ω} * (1 + corrFactor z (strictJoinCube B B'))
      else 0 := by
  classical
  have h₂ : SatisfiesCondCond z := hP.satisfiesCondCond
  rw [hP.eq_hierMeasure]
  have hpair_coe : (({B, B'} : Finset (HierCube d)) : Set (HierCube d)) = {B, B'} := by simp
  have hpair_eq := hierMeasure_subset_finset (topDownProb z) ({B, B'} : Finset (HierCube d))
  rw [show {ω : Set (HierCube d) | ({B, B'} : Set (HierCube d)) ⊆ ω} =
    {ω | (({B, B'} : Finset (HierCube d)) : Set (HierCube d)) ⊆ ω} by rw [hpair_coe], hpair_eq]
  split_ifs with hno₁ hno₂ hno₂
  · let φ : HierCube d → ℝ≥0∞ := fun C ↦ (toNNReal (σ (topDownProb z C)) : ℝ≥0∞)
    have hφ1 : ∀ C, φ C ≤ 1 :=
      fun C ↦ ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (σ (topDownProb z C)).2.2)
    let J := strictJoinCube B B'
    have hinter : blocksStrictAbove B ∩ blocksStrictAbove B' = blocksAbove J :=
      blocksStrictAbove_inter B B'
    have hsub1 : blocksAbove J ⊆ blocksStrictAbove B := hinter ▸ Set.inter_subset_left
    have hsub2 : blocksAbove J ⊆ blocksStrictAbove B' := hinter ▸ Set.inter_subset_right
    have hA1 : blocksStrictAbove B = (blocksStrictAbove B \ blocksAbove J) ∪ blocksAbove J :=
      (Set.sdiff_union_of_subset hsub1).symm
    have hA2 : blocksStrictAbove B' = (blocksStrictAbove B' \ blocksAbove J) ∪ blocksAbove J :=
      (Set.sdiff_union_of_subset hsub2).symm
    have hA12 : blocksStrictAboveSet (({B, B'} : Finset (HierCube d)) : Set (HierCube d)) =
        (blocksStrictAbove B \ blocksAbove J) ∪
          ((blocksStrictAbove B' \ blocksAbove J) ∪ blocksAbove J) := by
      rw [hpair_coe, ← hA2]
      ext C; simp only [blocksStrictAboveSet_def, mem_insert_iff, mem_singleton_iff, mem_iUnion,
        exists_prop, mem_union, Set.mem_sdiff]
      exact ⟨fun ⟨D, hD, hDC⟩ ↦ hD.elim
          (fun hDB ↦ if hCJ : C ∈ blocksAbove J then Or.inr (hsub2 hCJ)
            else Or.inl ⟨hDB ▸ hDC, hCJ⟩)
          (fun hDB' ↦ Or.inr (hDB' ▸ hDC)),
        fun h ↦ h.elim (fun ⟨hBC, _⟩ ↦ ⟨B, Or.inl rfl, hBC⟩)
          (fun hB'C ↦ ⟨B', Or.inr rfl, hB'C⟩)⟩
    have hd_cross : Disjoint (blocksStrictAbove B \ blocksAbove J) (blocksStrictAbove B') :=
      Set.disjoint_left.2 fun C ⟨hBC, hCJ⟩ hB'C ↦ hCJ (hinter ▸ ⟨hBC, hB'C⟩)
    have hPJ_inv : (∏' C : blocksAbove J, φ C.1) * (1 + corrFactor z J) = 1 := by
      have h1_ne_zero : 1 + corrFactor z J ≠ 0 := by positivity
      have h1_ne_top : 1 + corrFactor z J ≠ ⊤ :=
        ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, (corrFactor_lt_top_of_satisfiesCondCond h₂ J).ne⟩
      have hPJ_eq : (∏' C : blocksAbove J, φ C.1) = (1 + corrFactor z J)⁻¹ := by
        simp_rw [φ, coe_toNNReal_symm_topDownProb, one_add_corrFactor]
        exact (ennreal_tprod_inv_of_one_le fun _ ↦ le_self_add).symm
      rw [hPJ_eq, ENNReal.inv_mul_cancel h1_ne_zero h1_ne_top]
    rw [Finset.prod_pair hne, hierMeasure_mem_eq B, hierMeasure_mem_eq B']
    change (toNNReal (topDownProb z B) : ℝ≥0∞) * (toNNReal (topDownProb z B') : ℝ≥0∞) *
        (∏' C : blocksStrictAboveSet (({B, B'} : Finset _) : Set _), φ C.1) =
      ((toNNReal (topDownProb z B) : ℝ≥0∞) * ∏' C : blocksStrictAbove B, φ C.1) *
        ((toNNReal (topDownProb z B') : ℝ≥0∞) * ∏' C : blocksStrictAbove B', φ C.1) *
        (1 + corrFactor z J)
    rw [tprod_congr_set_coe φ hA12,
      ennreal_tprod_union_of_disjoint hφ1 (by rwa [← hA2]),
      ennreal_tprod_union_of_disjoint hφ1 disjoint_sdiff_self_left,
      tprod_congr_set_coe φ hA1, ennreal_tprod_union_of_disjoint hφ1 disjoint_sdiff_self_left,
      tprod_congr_set_coe φ hA2, ennreal_tprod_union_of_disjoint hφ1 disjoint_sdiff_self_left]
    calc (toNNReal (topDownProb z B) : ℝ≥0∞) * (toNNReal (topDownProb z B') : ℝ≥0∞) *
          ((∏' a : ↑(blocksStrictAbove B \ blocksAbove J), φ a.1) *
            ((∏' a : ↑(blocksStrictAbove B' \ blocksAbove J), φ a.1) *
              ∏' a : blocksAbove J, φ a.1))
        = (toNNReal (topDownProb z B) : ℝ≥0∞) * (toNNReal (topDownProb z B') : ℝ≥0∞) *
          ((∏' a : ↑(blocksStrictAbove B \ blocksAbove J), φ a.1) *
            ((∏' a : ↑(blocksStrictAbove B' \ blocksAbove J), φ a.1) *
              ∏' a : blocksAbove J, φ a.1)) *
          ((∏' a : blocksAbove J, φ a.1) * (1 + corrFactor z J)) := by
            rw [hPJ_inv, mul_one]
      _ = _ := by ring
  · exact absurd (hpair_coe ▸ hno₁) hno₂
  · exact absurd (hpair_coe.symm ▸ hno₂) hno₁
  · rfl

end PairCorrelation

end Papers.arxiv_2406_06249
