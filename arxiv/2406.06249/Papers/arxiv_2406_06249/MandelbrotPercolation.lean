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

public import Papers.arxiv_2406_06249.HierarchicalMeasure

/-!
# Mandelbrot Fractal Percolation and Non-Gibbsianity

This module constructs Mandelbrot fractal percolation on hierarchical dyadic cubes in `[0, 1)^d`,
identifies its distribution `mandelbrotMeasure d p` with the hierarchical measure truncated outside
`unitCube d`, proves that `mandelbrotMeasure d p` is not a GNZ Gibbs measure for any activity when
`p > 0`, and records the degenerate `p = 0` case `Measure.dirac ∅ ∈ gibbsMeasures 0`.

## Main declarations

* `Papers.arxiv_2406_06249.mandelbrotStepBlocks`,
  `Papers.arxiv_2406_06249.mandelbrotBlocks`,
  `Papers.arxiv_2406_06249.mandelbrotBlocks_eq_maxBlocks`,
  `Papers.arxiv_2406_06249.measurable_mandelbrotBlocks`: iterative and limiting Mandelbrot
  percolation block projections.
* `Papers.arxiv_2406_06249.mandelbrotMeasure`,
  `Papers.arxiv_2406_06249.mandelbrotMeasure_eq_hierMeasure`: the Mandelbrot percolation measure
  and its identification with a truncated hierarchical measure.
* `Papers.arxiv_2406_06249.not_isGibbsMeasure_mandelbrotMeasure`,
  `Papers.arxiv_2406_06249.mandelbrotMeasure_notMem_gibbsMeasures`: non-Gibbsianity for
  `p > 0`.
* `Papers.arxiv_2406_06249.mandelbrotMeasure_zero`,
  `Papers.arxiv_2406_06249.isGibbsMeasure_zero_mandelbrotMeasure_zero`: degenerate `p = 0`
  behavior.

## Source correspondence

Formalizes Sabine Jansen and Jan Philipp Neumann, *Hierarchical cubes: Gibbs measures and decay
of correlations* (`arXiv:2406.06249`), Section 2.1 (`\label{prop:mandelbrot}` and the `p = 0`
remark) and Section 3.1 (the hierarchical-measure identification remark).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_06249

open MeasureTheory ProbabilityTheory Set unitInterval
open scoped ENNReal NNReal

section MandelbrotPercolation

/-- The `n`-step stopped configuration map for Mandelbrot fractal percolation in `[0, 1)^d`. -/
def mandelbrotStepBlocks (d : ℕ) [NeZero d] (n : ℕ) (ω : Set (HierCube d)) : Set (HierCube d) :=
  {B | B ≤ unitCube d ∧ -(n : ℤ) ≤ B.scale ∧ B ∈ ω ∧ ∀ B', B < B' → B' ≤ unitCube d → B' ∉ ω}

/-- Definitional expansion of `mandelbrotStepBlocks`. -/
theorem mandelbrotStepBlocks_def (d : ℕ) [NeZero d] (n : ℕ) (ω : Set (HierCube d)) :
    mandelbrotStepBlocks d n ω = {B | B ≤ unitCube d ∧ -(n : ℤ) ≤ B.scale ∧ B ∈ ω ∧
      ∀ B', B < B' → B' ≤ unitCube d → B' ∉ ω} := by rw [mandelbrotStepBlocks]

/-- Membership characterization for `mandelbrotStepBlocks`. -/
@[simp, grind =] theorem mem_mandelbrotStepBlocks {d : ℕ} [NeZero d] {n : ℕ}
    {ω : Set (HierCube d)} {B : HierCube d} :
    B ∈ mandelbrotStepBlocks d n ω ↔ B ≤ unitCube d ∧ -(n : ℤ) ≤ B.scale ∧ B ∈ ω ∧
      ∀ B', B < B' → B' ≤ unitCube d → B' ∉ ω := by rw [mandelbrotStepBlocks_def]; rfl

/-- The limiting Mandelbrot percolation configuration map `⋃ n : ℕ, mandelbrotStepBlocks d n ω`. -/
def mandelbrotBlocks (d : ℕ) [NeZero d] (ω : Set (HierCube d)) : Set (HierCube d) :=
  ⋃ n : ℕ, mandelbrotStepBlocks d n ω

/-- Definitional expansion of `mandelbrotBlocks`. -/
theorem mandelbrotBlocks_def (d : ℕ) [NeZero d] (ω : Set (HierCube d)) :
    mandelbrotBlocks d ω = ⋃ n : ℕ, mandelbrotStepBlocks d n ω := by rw [mandelbrotBlocks]

/-- Membership characterization for `mandelbrotBlocks`. -/
@[simp, grind =] theorem mem_mandelbrotBlocks {d : ℕ} [NeZero d] {ω : Set (HierCube d)}
    {B : HierCube d} :
    B ∈ mandelbrotBlocks d ω ↔
      B ≤ unitCube d ∧ B ∈ ω ∧ ∀ B', B < B' → B' ≤ unitCube d → B' ∉ ω := by
  simp only [mandelbrotBlocks_def, Set.mem_iUnion, mem_mandelbrotStepBlocks]
  exact ⟨fun ⟨_, h1, _, h3, h4⟩ ↦ ⟨h1, h3, h4⟩,
    fun ⟨h1, h3, h4⟩ ↦ ⟨(-B.scale).toNat, h1, by omega, h3, h4⟩⟩

/-- The Mandelbrot block projection coincides with `maxBlocks (ω ∩ blocksBelow (unitCube d))`. -/
theorem mandelbrotBlocks_eq_maxBlocks (d : ℕ) [NeZero d] (ω : Set (HierCube d)) :
    mandelbrotBlocks d ω = maxBlocks (ω ∩ blocksBelow (unitCube d)) := by
  ext B; simp only [mem_mandelbrotBlocks, mem_maxBlocks, Set.mem_inter_iff, mem_blocksBelow]
  refine ⟨fun ⟨hBu, hBω, hmax⟩ ↦ ⟨⟨hBω, hBu⟩, fun B' ⟨hB'ω, hB'u⟩ hBB' ↦ by
      by_contra hne; exact hmax B' (lt_of_le_of_ne hBB' (Ne.symm hne)) hB'u hB'ω⟩,
    fun ⟨⟨hBω, hBu⟩, hmax⟩ ↦ ⟨hBu, hBω, fun B' hBB' hB'u hB'ω ↦
      hBB'.ne' (hmax B' ⟨hB'ω, hB'u⟩ hBB'.le)⟩⟩

/-- `mandelbrotBlocks d` is measurable on `Set (HierCube d)`. -/
theorem measurable_mandelbrotBlocks (d : ℕ) [NeZero d] : Measurable (mandelbrotBlocks d) := by
  rw [show mandelbrotBlocks d = fun ω ↦ maxBlocks (ω ∩ blocksBelow (unitCube d)) from
    funext (mandelbrotBlocks_eq_maxBlocks d)]
  exact measurable_maxBlocks.comp (measurable_id.inter measurable_const)

/-- The Mandelbrot fractal percolation law `mandelbrotMeasure d p` on `Set (HierCube d)`. -/
noncomputable def mandelbrotMeasure (d : ℕ) [NeZero d] (p : unitInterval) :
    Measure (Set (HierCube d)) := (bernoulliHierMeasure (fun _ ↦ p)).map (mandelbrotBlocks d)

/-- Definitional expansion of `mandelbrotMeasure`. -/
theorem mandelbrotMeasure_def (d : ℕ) [NeZero d] (p : unitInterval) :
    mandelbrotMeasure d p = (bernoulliHierMeasure (fun _ ↦ p)).map (mandelbrotBlocks d) := by
  rw [mandelbrotMeasure]

/-- `mandelbrotMeasure d p` is a probability measure. -/
instance instIsProbabilityMeasureMandelbrotMeasure (d : ℕ) [NeZero d] (p : unitInterval) :
    IsProbabilityMeasure (mandelbrotMeasure d p) := by
  rw [mandelbrotMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_mandelbrotBlocks d).aemeasurable).2
    inferInstance

/-- Mandelbrot fractal percolation `mandelbrotMeasure d p` equals the hierarchical measure with
activities truncated outside `[0, 1)^d`. -/
theorem mandelbrotMeasure_eq_hierMeasure (d : ℕ) [NeZero d] (p : unitInterval) :
    mandelbrotMeasure d p = hierMeasure (fun B ↦ if B ≤ unitCube d then p else 0) := by
  let rho₀ : HierCube d → unitInterval := fun B ↦ if B ≤ unitCube d then p else 0
  let restrictU : Set (HierCube d) → Set (HierCube d) := fun ω ↦ ω ∩ blocksBelow (unitCube d)
  have hmU : Measurable restrictU := measurable_id.inter measurable_const
  have hmap_inter :
      (bernoulliHierMeasure (fun _ ↦ p)).map restrictU = bernoulliHierMeasure rho₀ := by
    refine measure_ext_of_subset_finset fun ℬ ↦ ?_
    rw [Measure.map_apply hmU (measurableSet_subset_finset ℬ)]
    have h2 := bernoulliHierMeasure_subset_finset_inter_disjoint rho₀ ℬ (disjoint_empty _)
    simp only [disjoint_empty, and_true, tprod_empty, mul_one] at h2; rw [h2]
    by_cases hsub : ∀ B ∈ ℬ, B ≤ unitCube d
    · rw [show restrictU ⁻¹' {ω | (ℬ : Set (HierCube d)) ⊆ ω} = {ω | (ℬ : Set _) ⊆ ω} by
          ext ω; simp only [restrictU, Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_inter_iff]
          exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun B hB ↦ mem_blocksBelow.2 (hsub B hB)⟩⟩,
        show (bernoulliHierMeasure (fun _ : HierCube d ↦ p)) {ω | (ℬ : Set _) ⊆ ω} =
          ∏ B ∈ ℬ, (toNNReal p : ℝ≥0∞) by
          simpa using bernoulliHierMeasure_subset_finset_inter_disjoint
            (fun _ : HierCube d ↦ p) ℬ (disjoint_empty _)]
      exact Finset.prod_congr rfl fun B hB ↦ by simp [rho₀, hsub B hB]
    · push Not at hsub; obtain ⟨B₀, hB₀, hB₀not⟩ := hsub
      rw [show restrictU ⁻¹' {ω | (ℬ : Set (HierCube d)) ⊆ ω} = ∅ by
        ext ω; simp only [restrictU, Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_inter_iff,
          Set.mem_empty_iff_false, iff_false]
        exact fun ⟨_, hsub'⟩ ↦ hB₀not (mem_blocksBelow.1 (hsub' hB₀)), measure_empty, eq_comm]
      exact Finset.prod_eq_zero hB₀ (by simp [rho₀, hB₀not])
  rw [mandelbrotMeasure_def, show mandelbrotBlocks d = maxBlocks ∘ restrictU from
    funext (mandelbrotBlocks_eq_maxBlocks d), ← Measure.map_map measurable_maxBlocks hmU,
    hmap_inter, hierMeasure_def]

/-- For every `p > 0`, Mandelbrot fractal percolation is not a GNZ Gibbs measure for any
activity `z`. -/
theorem not_isGibbsMeasure_mandelbrotMeasure {d : ℕ} [NeZero d] {p : unitInterval}
    (hp : 0 < (p : ℝ)) :
    ¬∃ (z : HierCube d → ℝ≥0), IsGibbsMeasure z (mandelbrotMeasure d p) := by
  rintro ⟨z, hz⟩
  let rho₀ : HierCube d → unitInterval := fun B ↦ if B ≤ unitCube d then p else 0
  have hgnz := (isGibbsMeasure_iff_gnz.1 hz).2 (unitCube d) MeasurableSet.univ
  rw [show {ω : Set (HierCube d) | unitCube d ∈ ω ∧ ω \ {unitCube d} ∈ (Set.univ : Set _)} =
      {ω | unitCube d ∈ ω} by ext; simp,
    show {ω : Set (HierCube d) | Disjoint ω (intersectBlocks (unitCube d)) ∧
      ω \ {unitCube d} ∈ (Set.univ : Set _)} =
      {ω | Disjoint ω (intersectBlocks (unitCube d))} by ext; simp] at hgnz
  have hlhs_val : mandelbrotMeasure d p {ω | unitCube d ∈ ω} = (toNNReal p : ℝ≥0∞) := by
    rw [show {ω : Set (HierCube d) | unitCube d ∈ ω} =
        {ω | (({unitCube d} : Finset (HierCube d)) : Set _) ⊆ ω} by ext; simp,
      mandelbrotMeasure_eq_hierMeasure, hierMeasure_subset_finset]
    have hno : IsNonOverlap (({unitCube d} : Finset (HierCube d)) : Set (HierCube d)) := by
      rw [Finset.coe_singleton]; exact isNonOverlap_singleton _
    simp only [hno, ↓reduceIte, Finset.prod_singleton, rho₀, le_rfl,
      show ∏' B' : blocksStrictAboveSet (({unitCube d} : Finset (HierCube d)) : Set _),
          (toNNReal (σ (rho₀ B'.1)) : ℝ≥0∞) = 1 by
        simp_rw [show ∀ B' : blocksStrictAboveSet (({unitCube d} : Finset _) : Set _),
            (toNNReal (σ (rho₀ B'.1)) : ℝ≥0∞) = 1 from fun ⟨B', hB'⟩ ↦ by
          simp only [Finset.coe_singleton, mem_blocksStrictAboveSet, Set.mem_singleton_iff,
            exists_eq_left] at hB'; simp [rho₀, not_le_of_gt hB'], tprod_one], mul_one]
  have hrhs_zero : mandelbrotMeasure d p {ω | Disjoint ω (intersectBlocks (unitCube d))} = 0 := by
    refine measure_mono_null (show
        {ω : Set (HierCube d) | Disjoint ω (intersectBlocks (unitCube d))} ⊆
        {ω | Disjoint ω (blocksBelow (unitCube d))} from fun _ hω ↦ hω.mono_right fun C hC ↦
      mem_intersectBlocks.2 fun hd ↦ C.toSet_nonempty.ne_empty
        (hd.eq_bot_of_le (le_iff_toSet_subset.1 (mem_blocksBelow.1 hC)))) ?_
    rw [mandelbrotMeasure_eq_hierMeasure, hierMeasure_def, Measure.map_apply measurable_maxBlocks
      (measurableSet_disjoint_of_countable _ (Set.to_countable _))]
    have hae_sub : ∀ᵐ ω ∂(bernoulliHierMeasure rho₀), ω ⊆ blocksBelow (unitCube d) := by
      rw [ae_iff]; let out : Set (HierCube d) := (blocksBelow (unitCube d))ᶜ
      have hsub_compl : {ω : Set (HierCube d) | ¬ω ⊆ blocksBelow (unitCube d)} ⊆
          ⋃ B ∈ out, {ω | B ∈ ω} := fun ω hω ↦ by
        obtain ⟨B, hBω, hBnot⟩ := Set.not_subset.1 hω; exact Set.mem_biUnion (x := B) hBnot hBω
      refine measure_mono_null hsub_compl ((measure_biUnion_null_iff out.to_countable).2
        fun B hB ↦ by have hnot : ¬(B ≤ unitCube d) := mem_blocksBelow.not.1 hB
                      simpa [rho₀, hnot] using bernoulliHierMeasure_mem_singleton rho₀ B)
    have hnull_sing : bernoulliHierMeasure rho₀ {∅} = 0 := by
      have hbound : ∀ m : ℕ,
          bernoulliHierMeasure rho₀ {∅} ≤ (toNNReal (σ p) : ℝ≥0∞) ^ m := fun m ↦ by
        let s : Finset (HierCube d) := (Finset.range m).image fun k : ℕ ↦ originCube d (-(k : ℤ))
        have hs_card : s.card = m := by
          rw [Finset.card_image_of_injective, Finset.card_range]
          intro j k hjk; have := congrArg HierCube.scale hjk
          simp only [originCube_scale] at this; omega
        calc bernoulliHierMeasure rho₀ {∅}
            ≤ bernoulliHierMeasure rho₀ {ω | Disjoint ω (s : Set (HierCube d))} :=
              measure_mono (by rintro _ rfl; simp)
          _ = ∏' B : (s : Set (HierCube d)), (toNNReal (σ (rho₀ B.1)) : ℝ≥0∞) :=
              bernoulliHierMeasure_disjoint rho₀ s
          _ = ∏ B ∈ s, (toNNReal (σ (rho₀ B)) : ℝ≥0∞) :=
              Finset.tprod_subtype' s fun B ↦ (toNNReal (σ (rho₀ B)) : ℝ≥0∞)
          _ = ∏ _ ∈ s, (toNNReal (σ p) : ℝ≥0∞) := Finset.prod_congr rfl fun B hB ↦ by
              obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hB
              have hle : originCube d (-(k : ℤ)) ≤ unitCube d := by rw [le_iff_scale_div]; simp
              simp [rho₀, hle]
          _ = (toNNReal (σ p) : ℝ≥0∞) ^ m := by rw [Finset.prod_const, hs_card]
      exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by
        rw [← ENNReal.coe_one, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
          unitInterval.coe_toNNReal, unitInterval.coe_symm_eq, NNReal.coe_one]; linarith)) hbound)
        zero_le
    refine measure_mono_null_ae ?_ hnull_sing
    filter_upwards [hae_sub] with ω hsub hdisj
    rw [Set.mem_singleton_iff]; ext B; simp only [Set.mem_empty_iff_false, iff_false]; intro hBω
    obtain ⟨M, hMmax, _⟩ := exists_mem_maxBlocks_le_of_bddAbove ⟨0, fun C hC ↦ by
      simpa [unitCube_scale] using scale_le_of_le (mem_blocksBelow.1 (hsub hC))⟩ B hBω
    exact Set.disjoint_left.1 hdisj hMmax (hsub (maxBlocks_subset ω hMmax))
  rw [hlhs_val, hrhs_zero, mul_zero] at hgnz
  exact (show (0 : ℝ≥0∞) < (toNNReal p : ℝ≥0∞) by
    rw [← ENNReal.coe_zero, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      unitInterval.coe_toNNReal, NNReal.coe_zero]; exact hp).ne hgnz.symm

/-- For every `p > 0` and every activity `z`, `mandelbrotMeasure d p ∉ gibbsMeasures z`. -/
theorem mandelbrotMeasure_notMem_gibbsMeasures {d : ℕ} [NeZero d] {p : unitInterval}
    (hp : 0 < (p : ℝ)) (z : HierCube d → ℝ≥0) :
    mandelbrotMeasure d p ∉ gibbsMeasures z := fun hz ↦
  not_isGibbsMeasure_mandelbrotMeasure hp ⟨z, mem_gibbsMeasures.1 hz⟩

/-- At `p = 0`, Mandelbrot fractal percolation degenerates to `Measure.dirac ∅`. -/
theorem mandelbrotMeasure_zero (d : ℕ) [NeZero d] : mandelbrotMeasure d 0 = Measure.dirac ∅ := by
  rw [mandelbrotMeasure_eq_hierMeasure, show (fun B : HierCube d ↦
      if B ≤ unitCube d then (0 : unitInterval) else 0) = 0 by ext B; split_ifs <;> rfl,
    hierMeasure_def, bernoulliHierMeasure_def, bernoulliProdMeasure_zero,
    Measure.map_dirac' (trueSetMeasurableEquiv (HierCube d)).measurable,
    show trueSetMeasurableEquiv (HierCube d) (fun _ ↦ false) = ∅ by ext; simp,
    Measure.map_dirac' measurable_maxBlocks,
    show maxBlocks (∅ : Set (HierCube d)) = ∅ by ext; simp]

/-- At `p = 0`, Mandelbrot fractal percolation is trivially a GNZ Gibbs measure with `z = 0`. -/
theorem isGibbsMeasure_zero_mandelbrotMeasure_zero (d : ℕ) [NeZero d] :
    IsGibbsMeasure 0 (mandelbrotMeasure d 0) := by
  rw [mandelbrotMeasure_zero, isGibbsMeasure_iff_gnz]
  refine ⟨inferInstance, fun B A hA ↦ ?_⟩
  have hm : MeasurableSet {ω : Set (HierCube d) | B ∈ ω ∧ ω \ {B} ∈ A} :=
    (measurableSet_mem B).inter (hA.preimage (measurable_sdiff_singleton B))
  rw [Measure.dirac_apply' _ hm,
    show ({ω : Set (HierCube d) | B ∈ ω ∧ ω \ {B} ∈ A}).indicator
      (1 : Set (HierCube d) → ℝ≥0∞) ∅ = 0 by simp]; simp

end MandelbrotPercolation

end Papers.arxiv_2406_06249
