module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gui-Qiang G. Chen, Christopher Irving,
   Monica Torres, "Extended Divergence-Measure Fields, \\ the Gauss-Green Formula\\ and Cauchy
   Fluxes", arXiv:2410.09214, https://arxiv.org/abs/2410.09214. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09214.CauchyFluxCubeSlices

/-!
# Hyperplane Integrability and Two-Sided Cube Localization of Cauchy Fluxes

This module formalizes Lemmas 7.14 and 7.15 (`\label{lem:hyperplane_integrable}` and
`\label{cor:cube_localisation2}`) of Gui-Qiang G. Chen, Christopher Irving, and Monica Torres,
*Extended Divergence-Measure Fields, the Gauss-Green Formula and Cauchy Fluxes*
(`arXiv:2410.09214v1`), building on `CauchyFluxCubeSlices` under standard Lean axioms.

## Main declarations & source correspondence

- **Hyperplane flux integrability and global two-sided identity** (Lemma 7.14,
  `\label{lem:hyperplane_integrable}`, `\label{eq:hyperplane_twosided}`,
  `\label{eq:hyperplane_flux_map}`, `\label{eq:hyperplane_integral_bound}`, lines 3254–3335):
  `badHyperplaneSetK`, `measurableSet_badHyperplaneSetK`, `volume_badHyperplaneSetK`,
  `badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK`,
  `extendedCauchyFluxMeasure_coordHalfSpacePos_eq_neg`,
  `extendedCauchyFluxMeasure_coordHalfSpacePos_apply_eq_neg`,
  `hyperplaneFluxMap`, `measurable_hyperplaneFluxMap`, `integrable_hyperplaneFluxMap`,
  `integral_abs_hyperplaneFluxMap_le`, `integral_abs_hyperplaneFluxMap_le_real`,
  `abs_integral_hyperplaneFluxMap_le_real`, `aestronglyMeasurable_extendedCauchyFluxMeasure_pos`,
  `integrable_extendedCauchyFluxMeasure_pos`, `integral_abs_extendedCauchyFluxMeasure_pos_le`.
- **Two-sided cube face localization** (Lemma 7.15, `\label{cor:cube_localisation2}`,
  `\label{eq:cube_faces2}`, lines 3338–3361):
  `cauchyFluxMeasure_openCube_eq_sum_pos_faces`, `cauchyFluxMeasure_openCube_eq_neg_complement`,
  `cauchyFlux_openCube_eq_sum_pos_faces`, `cauchyFlux_openCube_eq_neg_complement`,
  `ae_translate_cauchyFlux_openCube_eq_sum_pos_faces`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_09214

open Filter Function MeasureTheory MeasureTheory.Measure Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology MeasureTheory

local notation "Euc" => EuclideanSpace ℝ
local notation "SignM" n => SignedMeasure (EuclideanSpace ℝ (Fin n))

section Helpers

variable {n : ℕ}

private lemma signedMeasure_apply_eq_inter_of_conc {τ : SignM n} {E S : Set (Euc (Fin n))}
    (hE : MeasurableSet E) (hτ : IsConcentratedOn τ E) (hS : MeasurableSet S) :
    τ S = τ (S ∩ E) := by
  have h0 : τ (S \ E) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hE.compl).mp (isConcentratedOn_iff.mp hτ) (S \ E)
      (fun _ hx ↦ hx.2) (hS.diff hE)
  conv_lhs => rw [← Set.inter_union_sdiff S E]
  rw [τ.of_union (disjoint_sdiff_self_right.mono_left Set.inter_subset_right) (hS.inter hE)
    (hS.diff hE), h0, add_zero]

end Helpers

/-! ### 2. Lemma 7.14: Global two-sided identity and integrability on hyperplanes -/

section HyperplaneIntegrability

variable {n : ℕ}

private def IsGoodRationalShift (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (x₀ : Euc (Fin n)) : Prop :=
  ∀ (q₁ q₂ : Fin n → ℚ),
    (∀ i : Fin n, x₀ i + (q₁ i : ℝ) ∉ badHyperplaneSetMu Ω μ i ∧
      x₀ i + (q₂ i : ℝ) ∉ badHyperplaneSetMu Ω μ i) ∧
    (∀ i : Fin n, x₀ i + (q₁ i : ℝ) ∉ badHyperplaneSetSigma σ i ∧
      x₀ i + (q₂ i : ℝ) ∉ badHyperplaneSetSigma σ i) ∧
    HasNullCubeTwoSkeleton Ω μ (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))

private lemma exists_goodRationalShift {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (σ : SignM n)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω) :
    ∃ x₀ : Euc (Fin n), IsGoodRationalShift Ω σ μ x₀ := by
  have hae : ∀ᵐ x : Euc (Fin n) ∂volume, IsGoodRationalShift Ω σ μ x := by
    unfold IsGoodRationalShift; rw [ae_all_iff]; intro q₁
    rw [ae_all_iff]; intro q₂
    have hskel := ae_translate_hasNullCubeTwoSkeleton hΩ hμΩ
      (fun i ↦ (q₁ i : ℝ)) (fun i ↦ (q₂ i : ℝ))
    have hsig : ∀ᵐ x : Euc (Fin n) ∂volume, ∀ i : Fin n,
        x i + (q₁ i : ℝ) ∉ badHyperplaneSetSigma σ i ∧
        x i + (q₂ i : ℝ) ∉ badHyperplaneSetSigma σ i := by
      rw [ae_all_iff]; intro i
      have hN := volume_badHyperplaneSetSigma σ i
      exact (ae_iff.mpr (by
          simpa only [not_not] using volume_preimage_proj_add_eq_zero i (q₁ i : ℝ) hN)).and
        (ae_iff.mpr (by
          simpa only [not_not] using volume_preimage_proj_add_eq_zero i (q₂ i : ℝ) hN))
    filter_upwards [hskel, hsig] with x ⟨hmu, hsk⟩ hsg
    exact ⟨hmu, hsg, hsk⟩
  exact hae.exists

private noncomputable def chosenGoodRationalShift (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) : Euc (Fin n) := by
  classical
  exact if h : ∃ x₀ : Euc (Fin n), IsGoodRationalShift Ω σ μ x₀ then h.choose else 0

private lemma isGoodRationalShift_chosen {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (σ : SignM n)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω) :
    IsGoodRationalShift Ω σ μ (chosenGoodRationalShift Ω σ μ) := by
  classical
  have hex := exists_goodRationalShift hΩ σ hμΩ
  unfold chosenGoodRationalShift
  rw [dite_eq_left hex]
  exact hex.choose_spec

/-- Canonical Borel null exceptional parameter set $\mathcal{K}_j \subseteq \mathbb{R}$ of
Lemma 7.14 (`\label{lem:hyperplane_integrable}`), containing
$\mathcal{N}_{j,\mu} \cup \mathcal{M}_{j,\sigma}$ together with `cubeFluxBadSet` for all
compactly contained cubes in a good shifted rational cube basis of `Ω`. -/
noncomputable def badHyperplaneSetK (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (j : Fin n) : Set ℝ :=
  toMeasurable volume (badHyperplaneSetMu Ω μ j ∪ badHyperplaneSetSigma σ j) ∪
    ⋃ (q₁ : Fin n → ℚ) (q₂ : Fin n → ℚ) (_ : ∀ i, q₁ i < q₂ i)
      (_ : IsCompactlyContained
        (openCube (fun i ↦ chosenGoodRationalShift Ω σ μ i + (q₁ i : ℝ))
          (fun i ↦ chosenGoodRationalShift Ω σ μ i + (q₂ i : ℝ))) Ω),
      cubeFluxBadSet Ω σ μ
        (fun i ↦ chosenGoodRationalShift Ω σ μ i + (q₁ i : ℝ))
        (fun i ↦ chosenGoodRationalShift Ω σ μ i + (q₂ i : ℝ)) j

/-- `badHyperplaneSetK Ω σ μ j` is Borel measurable. -/
theorem measurableSet_badHyperplaneSetK (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (j : Fin n) :
    MeasurableSet (badHyperplaneSetK Ω σ μ j) := by
  unfold badHyperplaneSetK
  exact (measurableSet_toMeasurable _ _).union
    (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦
        measurableSet_cubeFluxBadSet _ _ _ _ _ _)

/-- $\mathcal{N}_{j,\mu} \cup \mathcal{M}_{j,\sigma} \subseteq \mathcal{K}_j$. -/
theorem badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK (Ω : Set (Euc (Fin n)))
    (σ : SignM n) (μ : Measure (Euc (Fin n))) (j : Fin n) :
    badHyperplaneSetMu Ω μ j ∪ badHyperplaneSetSigma σ j ⊆ badHyperplaneSetK Ω σ μ j := by
  unfold badHyperplaneSetK
  exact (subset_toMeasurable _ _).trans subset_union_left

/-- `badHyperplaneSetK Ω σ μ j` has Lebesgue measure zero. -/
theorem volume_badHyperplaneSetK {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω) (σ : SignM n)
    {μ : Measure (Euc (Fin n))} [IsFiniteMeasure μ] (hμΩ : IsMeasureConcentratedOn μ Ω)
    (j : Fin n) :
    volume (badHyperplaneSetK Ω σ μ j) = 0 := by
  have hshift := isGoodRationalShift_chosen hΩ σ hμΩ
  unfold badHyperplaneSetK
  refine measure_union_null
    ((measure_toMeasurable _).trans (measure_union_null
      (volume_badHyperplaneSetMu hΩ hμΩ j)
      (volume_badHyperplaneSetSigma σ j))) ?_
  refine measure_iUnion_null fun q₁ ↦ measure_iUnion_null fun q₂ ↦
    measure_iUnion_null fun _ ↦ measure_iUnion_null fun _ ↦ ?_
  exact volume_cubeFluxBadSet hΩ σ hμΩ (hshift q₁ q₂).1 j

private def shiftedRatCubeFamily (Ω : Set (Euc (Fin n))) (x₀ : Euc (Fin n)) :
    Set (Set (Euc (Fin n))) :=
  {A | (∃ (q₁ q₂ : Fin n → ℚ), (∀ i, q₁ i < q₂ i) ∧
      IsCompactlyContained (openCube (fun i ↦ x₀ i + (q₁ i : ℝ))
        (fun i ↦ x₀ i + (q₂ i : ℝ))) Ω ∧
      A = openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))) ∨
    (MeasurableSet A ∧ Disjoint A Ω)}

private lemma isPiSystem_shiftedRatCubeFamily (Ω : Set (Euc (Fin n))) (x₀ : Euc (Fin n)) :
    IsPiSystem (shiftedRatCubeFamily Ω x₀) := by
  rintro A (⟨q₁, q₂, hq, hQΩ, rfl⟩ | ⟨hAm, hAd⟩) B (⟨r₁, r₂, hr, hRΩ, rfl⟩ | ⟨hBm, hBd⟩) hne
  · let c₁ : Fin n → ℚ := fun i ↦ max (q₁ i) (r₁ i)
    let c₂ : Fin n → ℚ := fun i ↦ min (q₂ i) (r₂ i)
    obtain ⟨y, hyQ, hyR⟩ := hne
    have hc : ∀ i, c₁ i < c₂ i := fun i ↦ by
      have h1 := mem_openCube.mp hyQ i; have h2 := mem_openCube.mp hyR i
      have h1a : (q₁ i : ℝ) < y i - x₀ i := by linarith [h1.1]
      have h1b : y i - x₀ i < (q₂ i : ℝ) := by linarith [h1.2]
      have h2a : (r₁ i : ℝ) < y i - x₀ i := by linarith [h2.1]
      have h2b : y i - x₀ i < (r₂ i : ℝ) := by linarith [h2.2]
      have hlt : max (q₁ i : ℝ) (r₁ i : ℝ) < min (q₂ i : ℝ) (r₂ i : ℝ) :=
        lt_min (max_lt (h1a.trans h1b) (h2a.trans h1b))
          (max_lt (h1a.trans h2b) (h2a.trans h2b))
      exact_mod_cast hlt
    have hinter : openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) ∩
        openCube (fun i ↦ x₀ i + (r₁ i : ℝ)) (fun i ↦ x₀ i + (r₂ i : ℝ)) =
        openCube (fun i ↦ x₀ i + (c₁ i : ℝ)) (fun i ↦ x₀ i + (c₂ i : ℝ)) := by
      ext z; simp only [mem_inter_iff, mem_openCube, mem_Ioo, c₁, c₂, Rat.cast_max, Rat.cast_min]
      constructor
      · rintro ⟨hz1, hz2⟩ i
        have hmax : max (q₁ i : ℝ) (r₁ i : ℝ) < z i - x₀ i :=
          max_lt (by linarith [(hz1 i).1]) (by linarith [(hz2 i).1])
        have hmin : z i - x₀ i < min (q₂ i : ℝ) (r₂ i : ℝ) :=
          lt_min (by linarith [(hz1 i).2]) (by linarith [(hz2 i).2])
        exact ⟨by linarith, by linarith⟩
      · intro hz
        refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩⟩
        · linarith [(hz i).1, le_max_left (q₁ i : ℝ) (r₁ i : ℝ)]
        · linarith [(hz i).2, min_le_left (q₂ i : ℝ) (r₂ i : ℝ)]
        · linarith [(hz i).1, le_max_right (q₁ i : ℝ) (r₁ i : ℝ)]
        · linarith [(hz i).2, min_le_right (q₂ i : ℝ) (r₂ i : ℝ)]
    refine Or.inl ⟨c₁, c₂, hc, ?_, hinter⟩
    exact hQΩ.mono_left (hinter ▸ inter_subset_left)
  · exact Or.inr ⟨(measurableSet_openCube _ _).inter hBm,
      hBd.mono_left inter_subset_right⟩
  · exact Or.inr ⟨hAm.inter (measurableSet_openCube _ _),
      hAd.mono_left inter_subset_left⟩
  · exact Or.inr ⟨hAm.inter hBm, hAd.mono_left inter_subset_left⟩

private lemma generateFrom_shiftedRatCubeFamily {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (x₀ : Euc (Fin n)) :
    MeasurableSpace.generateFrom (shiftedRatCubeFamily Ω x₀) =
      (inferInstance : MeasurableSpace (Euc (Fin n))) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro A (⟨_, _, _, _, rfl⟩ | ⟨hAm, _⟩)
    · exact measurableSet_openCube _ _
    · exact hAm
  · rw [BorelSpace.measurable_eq (α := Euc (Fin n))]
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    have hsplit : U = (U ∩ Ω) ∪ (U \ Ω) := (Set.inter_union_sdiff U Ω).symm
    rw [hsplit]
    have h1 : MeasurableSet[MeasurableSpace.generateFrom (shiftedRatCubeFamily Ω x₀)] (U ∩ Ω) := by
      rw [open_eq_iUnion_shifted_rat_openCube_closedCube_subset x₀ (hU.inter hΩ)]
      refine MeasurableSet.iUnion fun q₁ ↦ MeasurableSet.iUnion fun q₂ ↦
        MeasurableSet.iUnion fun hq ↦ MeasurableSet.iUnion fun hcl ↦ ?_
      have hab : ∀ i, x₀ i + (q₁ i : ℝ) < x₀ i + (q₂ i : ℝ) :=
        fun i ↦ by linarith [Rat.cast_lt (K := ℝ).mpr (hq i)]
      have hQΩ : IsCompactlyContained
          (openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))) Ω :=
        isCompactlyContained_iff.mpr ⟨(closure_openCube hab).symm ▸ isCompact_closedCube _ _,
          (closure_openCube hab).symm ▸ hcl.trans inter_subset_right⟩
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨q₁, q₂, hq, hQΩ, rfl⟩)
    have h2 : MeasurableSet[MeasurableSpace.generateFrom (shiftedRatCubeFamily Ω x₀)] (U \ Ω) :=
      MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨hU.measurableSet.diff hΩ.measurableSet, disjoint_sdiff_self_left⟩)
    exact h1.union h2

private lemma exists_exhausting_shiftedRatCubeFamily {Ω : Set (Euc (Fin n))} (hΩ : IsOpen Ω)
    (x₀ : Euc (Fin n)) :
    ∃ B : ℕ → Set (Euc (Fin n)),
      (∀ k, B k ∈ shiftedRatCubeFamily Ω x₀) ∧ Ω ⊆ ⋃ k, B k := by
  let 𝒬 : Set (Set (Euc (Fin n))) :=
    {A | ∃ (q₁ q₂ : Fin n → ℚ), (∀ i, q₁ i < q₂ i) ∧
      IsCompactlyContained (openCube (fun i ↦ x₀ i + (q₁ i : ℝ))
        (fun i ↦ x₀ i + (q₂ i : ℝ))) Ω ∧
      A = openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))}
  have h𝒬_cnt : 𝒬.Countable := by
    let f : (Fin n → ℚ) × (Fin n → ℚ) → Set (Euc (Fin n)) :=
      fun p ↦ openCube (fun i ↦ x₀ i + (p.1 i : ℝ)) (fun i ↦ x₀ i + (p.2 i : ℝ))
    refine (Set.countable_range f).mono ?_
    rintro A ⟨q₁, q₂, _, _, rfl⟩
    exact ⟨(q₁, q₂), rfl⟩
  have hΩ_sub : Ω ⊆ ⋃₀ 𝒬 := by
    intro y hy
    have hy' := (open_eq_iUnion_shifted_rat_openCube_closedCube_subset x₀ hΩ ▸ hy)
    simp only [mem_iUnion] at hy'
    obtain ⟨q₁, q₂, hq, hcl, hyQ⟩ := hy'
    have hab : ∀ i, x₀ i + (q₁ i : ℝ) < x₀ i + (q₂ i : ℝ) :=
      fun i ↦ by linarith [Rat.cast_lt (K := ℝ).mpr (hq i)]
    have hQΩ : IsCompactlyContained
        (openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))) Ω :=
      isCompactlyContained_iff.mpr ⟨(closure_openCube hab).symm ▸ isCompact_closedCube _ _,
        (closure_openCube hab).symm ▸ hcl⟩
    exact ⟨_, ⟨q₁, q₂, hq, hQΩ, rfl⟩, hyQ⟩
  rcases 𝒬.eq_empty_or_nonempty with hemp | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ Or.inr ⟨MeasurableSet.empty, empty_disjoint _⟩, ?_⟩
    rw [hemp, sUnion_empty] at hΩ_sub
    exact hΩ_sub.trans (empty_subset _)
  · obtain ⟨B, hB⟩ := h𝒬_cnt.exists_eq_range hne
    refine ⟨B, fun k ↦ ?_, ?_⟩
    · have hk : B k ∈ 𝒬 := hB ▸ mem_range_self k
      exact Or.inl hk
    · rw [hB, sUnion_range] at hΩ_sub
      exact hΩ_sub

/-- **Measure-level global two-sided hyperplane identity** (Lemma 7.14,
`\label{eq:hyperplane_twosided}`): for every $t \notin \mathcal{K}_j$,
$\mathcal{F}_{H_{j,+}^t} = -\mathcal{F}_{H_{j,-}^t}$ as signed measures. -/
theorem extendedCauchyFluxMeasure_coordHalfSpacePos_eq_neg {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) {t : ℝ}
    (ht : t ∉ badHyperplaneSetK Ω σ μ j) :
    extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) =
      - extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  let x₀ := chosenGoodRationalShift Ω σ μ
  have hshift := isGoodRationalShift_chosen hΩ σ hℱ.isMeasureConcentratedOn_mu
  have hconc_pos : IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)) Ω :=
    (isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpacePos Ω ℱ j t).mono inter_subset_left
  have hconc_neg : IsConcentratedOn (-extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t)) Ω :=
    ((isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpaceNeg Ω ℱ j t).mono
      inter_subset_left).neg
  refine signedMeasure_eq_of_eq_on_piSystem_concentrated
    (isPiSystem_shiftedRatCubeFamily Ω x₀)
    (generateFrom_shiftedRatCubeFamily hΩ x₀)
    hconc_pos hconc_neg (exists_exhausting_shiftedRatCubeFamily hΩ x₀) ?_
  rintro A (⟨q₁, q₂, hq, hQΩ, rfl⟩ | ⟨hAm, hAd⟩)
  · have hab : ∀ i, x₀ i + (q₁ i : ℝ) < x₀ i + (q₂ i : ℝ) :=
      fun i ↦ by linarith [Rat.cast_lt (K := ℝ).mpr (hq i)]
    have ht_Q : t ∉ cubeFluxBadSet Ω σ μ
        (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) j := fun hmem ↦ by
      apply ht; unfold badHyperplaneSetK
      exact Or.inr (mem_iUnion.mpr ⟨q₁, mem_iUnion.mpr ⟨q₂, mem_iUnion.mpr ⟨hq,
        mem_iUnion.mpr ⟨hQΩ, hmem⟩⟩⟩⟩)
    have h2s := extendedCauchyFluxMeasure_openCube_pos_eq_neg hℱ hab hQΩ (hshift q₁ q₂).1
      (hshift q₁ q₂).2.2 j ht_Q
    have hQm := measurableSet_openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))
    have hH := measurableSet_coordHyperplane j t
    rw [signedMeasure_apply_eq_inter_of_conc hH
        ((isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpacePos Ω ℱ j t).mono
          inter_subset_right) hQm,
      _root_.neg_apply,
      signedMeasure_apply_eq_inter_of_conc hH
        ((isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpaceNeg Ω ℱ j t).mono
          inter_subset_right) hQm]
    exact h2s
  · have hpos0 : extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) A = 0 :=
      (VectorMeasure.variation_apply_eq_zero hΩ.measurableSet.compl).mp
        (isConcentratedOn_iff.mp hconc_pos) A hAd.subset_compl_right hAm
    have hneg0 : (-extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t)) A = 0 :=
      (VectorMeasure.variation_apply_eq_zero hΩ.measurableSet.compl).mp
        (isConcentratedOn_iff.mp hconc_neg) A hAd.subset_compl_right hAm
    rw [hpos0, hneg0]

/-- **Set-level global two-sided hyperplane identity** (Lemma 7.14,
`\label{eq:hyperplane_twosided}`): for every $t \notin \mathcal{K}_j$ and every set $S$,
$\mathcal{F}_{H_{j,+}^t}(S \cap \partial H_{j,+}^t) =
-\mathcal{F}_{H_{j,-}^t}(S \cap \partial H_{j,-}^t)$. -/
theorem extendedCauchyFluxMeasure_coordHalfSpacePos_apply_eq_neg {Ω S : Set (Euc (Fin n))}
    {σ : SignM n} {μ : Measure (Euc (Fin n))}
    {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) {t : ℝ}
    (ht : t ∉ badHyperplaneSetK Ω σ μ j) :
    extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (S ∩ coordHyperplane j t) =
      - extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg j t) (S ∩ coordHyperplane j t) := by
  rw [extendedCauchyFluxMeasure_coordHalfSpacePos_eq_neg hℱ j ht, _root_.neg_apply]

/-- Zeroed hyperplane flux slice function (`\label{eq:hyperplane_flux_map}`):
`t ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (S ∩ coordHyperplane j t)` outside
`badHyperplaneSetK Ω σ μ j`, and `0` on `badHyperplaneSetK Ω σ μ j`. -/
noncomputable def hyperplaneFluxMap (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (S : Set (Euc (Fin n))) (t : ℝ) : ℝ := by
  classical
  exact if t ∈ badHyperplaneSetK Ω σ μ j then 0 else
    extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (S ∩ coordHyperplane j t)

theorem hyperplaneFluxMap_def (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (S : Set (Euc (Fin n))) (t : ℝ) :
    hyperplaneFluxMap Ω σ μ ℱ j S t = (by
      classical
      exact if t ∈ badHyperplaneSetK Ω σ μ j then 0 else
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (S ∩ coordHyperplane j t)) := (rfl)

@[simp] theorem hyperplaneFluxMap_of_mem {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    {j : Fin n} {t : ℝ} (ht : t ∈ badHyperplaneSetK Ω σ μ j) :
    hyperplaneFluxMap Ω σ μ ℱ j S t = 0 := by
  classical
  rw [hyperplaneFluxMap_def, ite_eq_left ht]

@[simp] theorem hyperplaneFluxMap_of_notMem {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    {j : Fin n} {t : ℝ} (ht : t ∉ badHyperplaneSetK Ω σ μ j) :
    hyperplaneFluxMap Ω σ μ ℱ j S t =
      extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t) (S ∩ coordHyperplane j t) := by
  classical
  rw [hyperplaneFluxMap_def, ite_eq_right ht]

@[simp] theorem hyperplaneFluxMap_empty (Ω : Set (Euc (Fin n))) (σ : SignM n)
    (μ : Measure (Euc (Fin n))) (ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ)
    (j : Fin n) (t : ℝ) :
    hyperplaneFluxMap Ω σ μ ℱ j ∅ t = 0 := by
  classical
  rw [hyperplaneFluxMap_def]; split_ifs <;> simp

private lemma signedMeasure_union_add_inter (τ : SignM n) {A B : Set (Euc (Fin n))}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    τ (A ∪ B) = τ A + τ B - τ (A ∩ B) := by
  have h1 : A ∪ B = (A \ B) ∪ B := (Set.sdiff_union_self).symm
  have h2 : A = (A \ B) ∪ (A ∩ B) := (Set.sdiff_union_inter A B).symm
  have hd1 : Disjoint (A \ B) B := disjoint_sdiff_self_left
  have hd2 : Disjoint (A \ B) (A ∩ B) := disjoint_sdiff_self_left.mono_right inter_subset_right
  have hu := τ.of_union hd1 (hA.diff hB) hB
  have ha := τ.of_union hd2 (hA.diff hB) (hA.inter hB)
  rw [← h1] at hu; rw [← h2] at ha
  linarith

private lemma measurable_hyperplaneFluxMap_mem_family {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) {A : Set (Euc (Fin n))}
    (hA : A ∈ shiftedRatCubeFamily Ω (chosenGoodRationalShift Ω σ μ)) :
    Measurable (hyperplaneFluxMap Ω σ μ ℱ j A) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  let x₀ := chosenGoodRationalShift Ω σ μ
  have hshift := isGoodRationalShift_chosen hΩ σ hℱ.isMeasureConcentratedOn_mu
  rcases hA with ⟨q₁, q₂, hq, hQΩ, rfl⟩ | ⟨hAm, hAd⟩
  · have hab : ∀ i, x₀ i + (q₁ i : ℝ) < x₀ i + (q₂ i : ℝ) :=
      fun i ↦ by linarith [Rat.cast_lt (K := ℝ).mpr (hq i)]
    have hsub : cubeFluxBadSet Ω σ μ (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) j ⊆
        badHyperplaneSetK Ω σ μ j := fun t ht ↦ by
      unfold badHyperplaneSetK
      exact Or.inr (mem_iUnion.mpr ⟨q₁, mem_iUnion.mpr ⟨q₂, mem_iUnion.mpr ⟨hq,
        mem_iUnion.mpr ⟨hQΩ, ht⟩⟩⟩⟩)
    have hcont := (continuousOn_extendedCauchyFluxMeasure_openCube hℱ hab hQΩ (hshift q₁ q₂).1
      (hshift q₁ q₂).2.2 j).mono (compl_subset_compl.mpr hsub)
    have heq : hyperplaneFluxMap Ω σ μ ℱ j
          (openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ))) =
        (badHyperplaneSetK Ω σ μ j)ᶜ.indicator (fun t ↦
          extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
            (openCube (fun i ↦ x₀ i + (q₁ i : ℝ)) (fun i ↦ x₀ i + (q₂ i : ℝ)) ∩
              coordHyperplane j t)) := by
      ext t; by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
      · simp [ht]
      · simp [ht]
    rw [heq]
    exact measurable_indicator_of_continuousOn (measurableSet_badHyperplaneSetK Ω σ μ j) hcont
  · have heq : hyperplaneFluxMap Ω σ μ ℱ j A = fun _ ↦ 0 := by
      ext t; by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
      · simp [ht]
      · rw [hyperplaneFluxMap_of_notMem ht]
        have hconc : IsConcentratedOn (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)) Ω :=
          (isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpacePos Ω ℱ j t).mono
            inter_subset_left
        exact (VectorMeasure.variation_apply_eq_zero hΩ.measurableSet.compl).mp
          (isConcentratedOn_iff.mp hconc) (A ∩ coordHyperplane j t)
          (inter_subset_left.trans hAd.subset_compl_right)
          (hAm.inter (measurableSet_coordHyperplane j t))
    rw [heq]; exact measurable_const

private lemma measurable_hyperplaneFluxMap_finset_biUnion {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) :
    ∀ (m : ℕ) (s : Finset (Set (Euc (Fin n)))), s.card ≤ m →
      (∀ A ∈ s, A ∈ shiftedRatCubeFamily Ω (chosenGoodRationalShift Ω σ μ)) →
      Measurable (hyperplaneFluxMap Ω σ μ ℱ j (⋃ A ∈ s, A)) := by
  classical
  let x₀ := chosenGoodRationalShift Ω σ μ
  have hpi := isPiSystem_shiftedRatCubeFamily Ω x₀
  have hm_fam : ∀ A ∈ shiftedRatCubeFamily Ω x₀, MeasurableSet A := by
    rintro A (⟨_, _, _, _, rfl⟩ | ⟨hAm, _⟩)
    · exact measurableSet_openCube _ _
    · exact hAm
  have hemp_meas : Measurable (hyperplaneFluxMap Ω σ μ ℱ j ∅) := by
    have h0 : hyperplaneFluxMap Ω σ μ ℱ j ∅ = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [h0]; exact measurable_const
  intro m
  induction m with
  | zero =>
    intro s hcard _
    have hs : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    subst hs; simpa using hemp_meas
  | succ m ih =>
    intro s hcard hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨A, hAs⟩
    · simpa using hemp_meas
    · let s' := s.erase A
      have hs'_card : s'.card ≤ m := by
        have hlt : s'.card < s.card := Finset.card_erase_lt_of_mem hAs
        omega
      have hs'_mem : ∀ B ∈ s', B ∈ shiftedRatCubeFamily Ω x₀ :=
        fun B hB ↦ hs B (Finset.mem_of_mem_erase hB)
      let U := ⋃ B ∈ s', B
      have hU_m : MeasurableSet U :=
        Finset.measurableSet_biUnion s' fun B hB ↦ hm_fam B (hs'_mem B hB)
      have hA_m : MeasurableSet A := hm_fam A (hs A hAs)
      have hU_meas : Measurable (hyperplaneFluxMap Ω σ μ ℱ j U) := ih s' hs'_card hs'_mem
      have hA_meas : Measurable (hyperplaneFluxMap Ω σ μ ℱ j A) :=
        measurable_hyperplaneFluxMap_mem_family hℱ j (hs A hAs)
      let sInt : Finset (Set (Euc (Fin n))) :=
        (s'.image fun B ↦ A ∩ B).filter Set.Nonempty
      have hsInt_card : sInt.card ≤ m :=
        (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans hs'_card)
      have hsInt_mem : ∀ C ∈ sInt, C ∈ shiftedRatCubeFamily Ω x₀ := by
        intro C hC
        obtain ⟨hC_im, hC_ne⟩ := Finset.mem_filter.mp hC
        obtain ⟨B, hBs', rfl⟩ := Finset.mem_image.mp hC_im
        exact hpi A (hs A hAs) B (hs'_mem B hBs') hC_ne
      have hInt_eq : A ∩ U = ⋃ C ∈ sInt, C := by
        ext x; simp only [U, sInt, mem_inter_iff, mem_iUnion, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hxA, B, hBs', hxB⟩
          exact ⟨A ∩ B, ⟨⟨B, hBs', rfl⟩, ⟨x, hxA, hxB⟩⟩, hxA, hxB⟩
        · rintro ⟨C, ⟨⟨B, hBs', rfl⟩, _⟩, hxA, hxB⟩
          exact ⟨hxA, B, hBs', hxB⟩
      have hInt_meas : Measurable (hyperplaneFluxMap Ω σ μ ℱ j (A ∩ U)) :=
        hInt_eq ▸ ih sInt hsInt_card hsInt_mem
      have hunion_eq : (⋃ B ∈ s, B) = A ∪ U := by
        ext x; simp only [U, s', mem_iUnion, mem_union, Finset.mem_erase]
        constructor
        · rintro ⟨B, hBs, hxB⟩
          by_cases hBA : B = A
          · exact Or.inl (hBA ▸ hxB)
          · exact Or.inr ⟨B, ⟨hBA, hBs⟩, hxB⟩
        · rintro (hxA | ⟨B, ⟨_, hBs⟩, hxB⟩)
          · exact ⟨A, hAs, hxA⟩
          · exact ⟨B, hBs, hxB⟩
      have hfun_eq : hyperplaneFluxMap Ω σ μ ℱ j (⋃ B ∈ s, B) =
          fun t ↦ hyperplaneFluxMap Ω σ μ ℱ j A t + hyperplaneFluxMap Ω σ μ ℱ j U t -
            hyperplaneFluxMap Ω σ μ ℱ j (A ∩ U) t := by
        ext t; rw [hunion_eq]
        by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
        · simp [ht]
        · simp only [hyperplaneFluxMap_of_notMem ht]
          have hH := measurableSet_coordHyperplane j t
          have h1 : (A ∪ U) ∩ coordHyperplane j t =
              (A ∩ coordHyperplane j t) ∪ (U ∩ coordHyperplane j t) :=
            Set.union_inter_distrib_right _ _ _
          have h2 : (A ∩ U) ∩ coordHyperplane j t =
              (A ∩ coordHyperplane j t) ∩ (U ∩ coordHyperplane j t) := by
            ext x; simp only [mem_inter_iff]; tauto
          rw [h1, h2]
          exact signedMeasure_union_add_inter _ (hA_m.inter hH) (hU_m.inter hH)
      rw [hfun_eq]
      exact (hA_meas.add hU_meas).sub hInt_meas

/-- **Borel measurability of `hyperplaneFluxMap Ω σ μ ℱ j S`** for every Borel set `S`
(Lemma 7.14). -/
theorem measurable_hyperplaneFluxMap {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    Measurable (hyperplaneFluxMap Ω σ μ ℱ j S) := by
  let _ := hℱ.isFiniteMeasure_mu; have hΩ := hℱ.isOpen_domain
  let x₀ := chosenGoodRationalShift Ω σ μ
  have hemp_meas : Measurable (hyperplaneFluxMap Ω σ μ ℱ j ∅) := by
    have h0 : hyperplaneFluxMap Ω σ μ ℱ j ∅ = fun _ ↦ 0 := funext fun _ ↦ by simp
    rw [h0]; exact measurable_const
  have huniv_meas : Measurable (hyperplaneFluxMap Ω σ μ ℱ j Set.univ) := by
    obtain ⟨B, hB_fam, hΩ_cov⟩ := exists_exhausting_shiftedRatCubeFamily hΩ x₀
    have hBm (k : ℕ) : MeasurableSet (B k) := by
      rcases hB_fam k with ⟨_, _, _, _, hBk⟩ | ⟨hm, _⟩
      · rw [hBk]; exact measurableSet_openCube _ _
      · exact hm
    let U : ℕ → Set (Euc (Fin n)) := fun m ↦ ⋃ k ∈ Finset.range (m + 1), B k
    have hU_meas (m : ℕ) : Measurable (hyperplaneFluxMap Ω σ μ ℱ j (U m)) := by
      classical
      have hU_eq : U m = ⋃ A ∈ (Finset.range (m + 1)).image B, A := by
        ext x; simp [U]
      rw [hU_eq]
      exact measurable_hyperplaneFluxMap_finset_biUnion hℱ j _ _ le_rfl (fun A hA ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hA; exact hB_fam k)
    refine measurable_of_tendsto_metrizable hU_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
    by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
    · simp [ht]
    · simp only [hyperplaneFluxMap_of_notMem ht]
      let τ := extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
      let W : ℕ → Set (Euc (Fin n)) := fun m ↦ U m ∩ coordHyperplane j t
      have hW_mono : Monotone W := fun m₁ m₂ hle x ⟨hxU, hxH⟩ ↦ by
        refine ⟨?_, hxH⟩
        simp only [U, mem_iUnion, Finset.mem_range] at hxU ⊢
        obtain ⟨k, hk, hxk⟩ := hxU
        exact ⟨k, lt_of_lt_of_le hk (Nat.add_le_add_right hle 1), hxk⟩
      have hW_m (m : ℕ) : MeasurableSet (W m) :=
        (Finset.measurableSet_biUnion _ fun k _ ↦ hBm k).inter (measurableSet_coordHyperplane j t)
      have hD_m (m : ℕ) : MeasurableSet (disjointed W m) := MeasurableSet.disjointed hW_m m
      have hsum_D (m : ℕ) : ∑ k ∈ Finset.range (m + 1), τ (disjointed W k) = τ (W m) := by
        rw [← τ.of_biUnion_finset (fun a _ b _ hab ↦ disjoint_disjointed W hab)
          (fun k _ ↦ hD_m k), biUnion_range_succ_disjointed, hW_mono.partialSups_eq]
      have htend_D := (τ.m_iUnion hD_m (disjoint_disjointed W)).tendsto_sum_nat
      rw [iUnion_disjointed] at htend_D
      have htend : Tendsto (fun m ↦ τ (W m)) atTop (𝓝 (τ (⋃ m, W m))) := by
        have hcomp := htend_D.comp (tendsto_add_atTop_nat 1)
        exact hcomp.congr fun m ↦ hsum_D m
      have hiUnion_eq : (⋃ m, W m) = (⋃ k, B k) ∩ coordHyperplane j t := by
        ext x; simp only [W, U, mem_iUnion, mem_inter_iff, Finset.mem_range]
        exact ⟨fun ⟨m, ⟨k, _, hxk⟩, hxH⟩ ↦ ⟨⟨k, hxk⟩, hxH⟩,
          fun ⟨⟨k, hxk⟩, hxH⟩ ↦ ⟨k, ⟨k, Nat.lt_succ_self k, hxk⟩, hxH⟩⟩
      have hconc : IsConcentratedOn τ (⋃ k, B k) :=
        ((isConcentratedOn_extendedCauchyFluxMeasure_coordHalfSpacePos Ω ℱ j t).mono
          inter_subset_left).mono hΩ_cov
      have heq_univ : τ ((⋃ k, B k) ∩ coordHyperplane j t) =
          τ (Set.univ ∩ coordHyperplane j t) := by
        rw [Set.univ_inter, Set.inter_comm]
        exact (signedMeasure_apply_eq_inter_of_conc (MeasurableSet.iUnion hBm) hconc
          (measurableSet_coordHyperplane j t)).symm
      simpa [W, τ, hiUnion_eq, heq_univ] using htend
  refine MeasurableSpace.induction_on_inter
    (generateFrom_shiftedRatCubeFamily hΩ x₀).symm
    (isPiSystem_shiftedRatCubeFamily Ω x₀)
    hemp_meas
    (fun A hA ↦ measurable_hyperplaneFluxMap_mem_family hℱ j hA)
    (fun A hAm hA_meas ↦ ?_)
    (fun f hdisj hfm hf_meas ↦ ?_)
    S hS
  · have hcompl : hyperplaneFluxMap Ω σ μ ℱ j Aᶜ =
        fun t ↦ hyperplaneFluxMap Ω σ μ ℱ j Set.univ t - hyperplaneFluxMap Ω σ μ ℱ j A t := by
      ext t; by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
      · simp [ht]
      · simp only [hyperplaneFluxMap_of_notMem ht]
        have hH := measurableSet_coordHyperplane j t
        have hpart : Set.univ ∩ coordHyperplane j t =
            (A ∩ coordHyperplane j t) ∪ (Aᶜ ∩ coordHyperplane j t) := by
          ext x; by_cases hx : x ∈ A <;> simp [hx]
        have hd : Disjoint (A ∩ coordHyperplane j t) (Aᶜ ∩ coordHyperplane j t) :=
          disjoint_compl_right.mono inter_subset_left inter_subset_left
        rw [hpart, (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)).of_union hd
          (hAm.inter hH) (hAm.compl.inter hH)]
        ring
    rw [hcompl]; exact huniv_meas.sub hA_meas
  · have hpart_meas (N : ℕ) :
        Measurable (fun t ↦ ∑ k ∈ Finset.range N, hyperplaneFluxMap Ω σ μ ℱ j (f k) t) :=
      Finset.measurable_sum _ fun k _ ↦ hf_meas k
    refine measurable_of_tendsto_metrizable hpart_meas (tendsto_pi_nhds.mpr fun t ↦ ?_)
    by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
    · simp [ht]
    · simp only [hyperplaneFluxMap_of_notMem ht]
      have hH := measurableSet_coordHyperplane j t
      have hiU : (⋃ k, f k) ∩ coordHyperplane j t = ⋃ k, (f k ∩ coordHyperplane j t) :=
        Set.iUnion_inter _ _
      have hd : Pairwise (Disjoint on fun k ↦ f k ∩ coordHyperplane j t) :=
        hdisj.mono fun _ _ h ↦ h.mono inter_subset_left inter_subset_left
      rw [hiU]
      exact ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)).m_iUnion
        (fun k ↦ (hfm k).inter hH) hd).tendsto_sum_nat

/-- Pointwise domination of `|hyperplaneFluxMap Ω σ μ ℱ j S t|` by
`(hyperplaneCollarLimit Ω μ j t S).toReal`. -/
theorem abs_hyperplaneFluxMap_le {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (t : ℝ) :
    |hyperplaneFluxMap Ω σ μ ℱ j S t| ≤ (hyperplaneCollarLimit Ω μ j t S).toReal := by
  by_cases ht : t ∈ badHyperplaneSetK Ω σ μ j
  · simp [ht, ENNReal.toReal_nonneg]
  · rw [hyperplaneFluxMap_of_notMem ht]
    have ht_mu : t ∉ badHyperplaneSetMu Ω μ j :=
      fun h ↦ ht (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ j (Or.inl h))
    let _ := (tendstoWeakStarOn_coordHalfSpacePos_of_notMem ht_mu).isFiniteMeasure
    exact (abs_extendedCauchyFluxMeasure_coordHalfSpacePos_le hℱ ht_mu).trans
      (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left))

/-- **Integrability of `hyperplaneFluxMap Ω σ μ ℱ j S`** for every Borel set `S`
(Lemma 7.14, `\label{lem:hyperplane_integrable}`). -/
theorem integrable_hyperplaneFluxMap {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    Integrable (hyperplaneFluxMap Ω σ μ ℱ j S) volume := by
  let _ := hℱ.isFiniteMeasure_mu
  refine (integrable_hyperplaneCollarLimit_toReal hℱ.isOpen_domain
    hℱ.isMeasureConcentratedOn_mu j hS).mono'
    (measurable_hyperplaneFluxMap hℱ j hS).aestronglyMeasurable
    (ae_of_all _ fun t ↦ by simpa [Real.norm_eq_abs] using abs_hyperplaneFluxMap_le hℱ j t)

/-- **Integral bound for `hyperplaneFluxMap`** (Lemma 7.14, `\label{eq:hyperplane_integral_bound}`):
$\int_{\mathbb{R}} |\mathcal{F}_{H_{j,+}^t}(S \cap \partial H_{j,+}^t)|\,\mathrm{d}t \le
(\mu S).\mathrm{toReal}$. -/
theorem integral_abs_hyperplaneFluxMap_le {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    ∫ t : ℝ, |hyperplaneFluxMap Ω σ μ ℱ j S t| ∂volume ≤ (μ S).toReal := by
  let _ := hℱ.isFiniteMeasure_mu
  exact (integral_mono (integrable_hyperplaneFluxMap hℱ j hS).abs
    (integrable_hyperplaneCollarLimit_toReal hℱ.isOpen_domain hℱ.isMeasureConcentratedOn_mu j hS)
    (fun t ↦ abs_hyperplaneFluxMap_le hℱ j t)).trans
    (integral_hyperplaneCollarLimit_toReal_le hℱ.isOpen_domain hℱ.isMeasureConcentratedOn_mu j hS)

/-- `Measure.real` form of `\eqref{eq:hyperplane_integral_bound}`. -/
theorem integral_abs_hyperplaneFluxMap_le_real {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    ∫ t : ℝ, |hyperplaneFluxMap Ω σ μ ℱ j S t| ∂volume ≤ μ.real S :=
  integral_abs_hyperplaneFluxMap_le hℱ j hS

/-- Signed integral bound $|\int_{\mathbb{R}} \mathcal{F}_{H_{j,+}^t}(S \cap \partial H_{j,+}^t)\,
\mathrm{d}t| \le \mu.\mathrm{real}\, S$. -/
theorem abs_integral_hyperplaneFluxMap_le_real {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    |∫ t : ℝ, hyperplaneFluxMap Ω σ μ ℱ j S t ∂volume| ≤ μ.real S :=
  (abs_integral_le_integral_abs).trans (integral_abs_hyperplaneFluxMap_le_real hℱ j hS)

/-- A.e. equality between `hyperplaneFluxMap` and the unzeroed hyperplane flux slice map. -/
theorem hyperplaneFluxMap_ae_eq {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) :
    hyperplaneFluxMap Ω σ μ ℱ j S =ᵐ[volume]
      fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (S ∩ coordHyperplane j t) := by
  let _ := hℱ.isFiniteMeasure_mu
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (volume_badHyperplaneSetK hℱ.isOpen_domain σ hℱ.isMeasureConcentratedOn_mu j)] with t ht
  exact hyperplaneFluxMap_of_notMem ht

/-- Strong a.e. measurability of the unzeroed hyperplane flux slice map. -/
theorem aestronglyMeasurable_extendedCauchyFluxMeasure_pos {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (S ∩ coordHyperplane j t))
      volume :=
  (measurable_hyperplaneFluxMap hℱ j hS).aestronglyMeasurable.congr (hyperplaneFluxMap_ae_eq hℱ j)

/-- Integrability of the unzeroed hyperplane flux slice map. -/
theorem integrable_extendedCauchyFluxMeasure_pos {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    Integrable
      (fun t : ℝ ↦ extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (S ∩ coordHyperplane j t))
      volume :=
  (integrable_hyperplaneFluxMap hℱ j hS).congr (hyperplaneFluxMap_ae_eq hℱ j)

/-- Integral bound `\eqref{eq:hyperplane_integral_bound}` for the unzeroed hyperplane flux slice
map. -/
theorem integral_abs_extendedCauchyFluxMeasure_pos_le {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) (j : Fin n) (hS : MeasurableSet S) :
    ∫ t : ℝ, |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
      (S ∩ coordHyperplane j t)| ∂volume ≤ (μ S).toReal := by
  have hcongr : (fun t : ℝ ↦ |hyperplaneFluxMap Ω σ μ ℱ j S t|) =ᵐ[volume]
      fun t : ℝ ↦ |extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos j t)
        (S ∩ coordHyperplane j t)| :=
    (hyperplaneFluxMap_ae_eq hℱ j).mono fun _ h ↦ congrArg abs h
  rw [← integral_congr_ae hcongr]
  exact integral_abs_hyperplaneFluxMap_le hℱ j hS

end HyperplaneIntegrability

/-! ### 3. Lemma 7.15: Two-sided cube face localization -/

section TwoSidedCubeLocalization

variable {n : ℕ}

private lemma goodHyperplaneMu_of_goodHyperplaneK {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {a b : Fin n → ℝ}
    (hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i) :
    ∀ i : Fin n, a i ∉ badHyperplaneSetMu Ω μ i ∧ b i ∉ badHyperplaneSetMu Ω μ i :=
  fun i ↦ ⟨fun h ↦ (hgoodK i).1
      (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ i (Or.inl h)),
    fun h ↦ (hgoodK i).2
      (badHyperplaneSetMu_union_sigma_subset_badHyperplaneSetK Ω σ μ i (Or.inl h))⟩

/-- **Measure-level two-sided cube face localization**
(Lemma 7.15, `\label{cor:cube_localisation2}`, `\label{eq:cube_faces2}`): expressing
`cauchyFluxMeasure Ω ℱ (openCube a b)` purely in terms of upper half-space fluxes
`coordHalfSpacePos`. -/
theorem cauchyFluxMeasure_openCube_eq_sum_pos_faces {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    cauchyFluxMeasure Ω ℱ (openCube a b) = ∑ i : Fin n,
      ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i))).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (a i)) -
        (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i))).restrict
          (frontier (openCube a b) ∩ coordHyperplane i (b i))) := by
  have hgood := goodHyperplaneMu_of_goodHyperplaneK hgoodK
  rw [cauchyFluxMeasure_openCube_eq_sum_faces hℱ hab hQΩ hgood hskel]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2s := extendedCauchyFluxMeasure_coordHalfSpacePos_eq_neg hℱ i (hgoodK i).2
  have hneg : extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (b i)) =
      - extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i)) := by
    rw [h2s, neg_neg]
  rw [hneg, VectorMeasure.restrict_neg, sub_eq_add_neg]

/-- **Measure-level antisymmetry between interior and exterior cube fluxes** (Lemma 7.15,
`\label{eq:cube_faces2}`): `cauchyFluxMeasure Ω ℱ Q = - complementCauchyFluxMeasure Ω ℱ Q`. -/
theorem cauchyFluxMeasure_openCube_eq_neg_complement {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) :
    cauchyFluxMeasure Ω ℱ (openCube a b) = - complementCauchyFluxMeasure Ω ℱ (openCube a b) := by
  have hgood := goodHyperplaneMu_of_goodHyperplaneK hgoodK
  rw [cauchyFluxMeasure_openCube_eq_sum_pos_faces hℱ hab hQΩ hgoodK hskel,
    complementCauchyFluxMeasure_openCube_eq_sum_faces hℱ hab hQΩ hgood hskel,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2s := extendedCauchyFluxMeasure_coordHalfSpacePos_eq_neg hℱ i (hgoodK i).1
  have hneg : extendedCauchyFluxMeasure Ω ℱ (coordHalfSpaceNeg i (a i)) =
      - extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i)) := by
    rw [h2s, neg_neg]
  rw [hneg, VectorMeasure.restrict_neg]
  abel

/-- **Set-level two-sided cube face localization** (Lemma 7.15, `\label{cor:cube_localisation2}`,
`\label{eq:cube_faces2}`). -/
theorem cauchyFlux_openCube_eq_sum_pos_faces {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (hS : MeasurableSet S)
    (hSQ : S ⊆ frontier (openCube a b)) :
    ℱ (openCube a b) S = ∑ i : Fin n,
      (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (a i)) (S ∩ coordHyperplane i (a i)) -
        extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (b i))
          (S ∩ coordHyperplane i (b i))) := by
  have hgood := goodHyperplaneMu_of_goodHyperplaneK hgoodK
  rw [cauchyFlux_openCube_eq_sum_faces hℱ hab hQΩ hgood hskel hS hSQ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h2s := extendedCauchyFluxMeasure_coordHalfSpacePos_apply_eq_neg (S := S) hℱ i (hgoodK i).2
  linarith

/-- **Set-level antisymmetry between interior and exterior cube fluxes** (Lemma 7.15,
`\label{eq:cube_faces2}`). -/
theorem cauchyFlux_openCube_eq_neg_complement {Ω S : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i)
    (hQΩ : IsCompactlyContained (openCube a b) Ω)
    (hgoodK : ∀ i : Fin n, a i ∉ badHyperplaneSetK Ω σ μ i ∧ b i ∉ badHyperplaneSetK Ω σ μ i)
    (hskel : HasNullCubeTwoSkeleton Ω μ a b) (hS : MeasurableSet S)
    (hSQ : S ⊆ frontier (openCube a b)) :
    ℱ (openCube a b) S = - complementCauchyFluxMeasure Ω ℱ (openCube a b) S := by
  let _ := hℱ.isFiniteMeasure_mu
  have hgood := goodHyperplaneMu_of_goodHyperplaneK hgoodK
  have hQ_ad := strongAdaptedOpenClass_subset_adaptedOpenClass Ω μ
    (openCube_mem_strongAdaptedOpenClass hℱ.isOpen_domain hQΩ hgood)
  rw [← cauchyFluxMeasure_apply hℱ hQ_ad hS hSQ,
    cauchyFluxMeasure_openCube_eq_neg_complement hℱ hab hQΩ hgoodK hskel,
    _root_.neg_apply]

/-- **Almost-everywhere translate corollary** (Lemma 7.15, `\label{cor:cube_localisation2}`):
for any cube $Q(a,b)$ and $\mathcal{L}^n$-a.e. $x \in \mathbb{R}^n$, the translated cube $x + Q$
avoids `badHyperplaneSetK` on all faces, satisfies `HasNullCubeTwoSkeleton`, and whenever
$x + Q \Subset \Omega$ satisfies `\eqref{eq:cube_faces2}` at both measure and Borel-set level. -/
theorem ae_translate_cauchyFlux_openCube_eq_sum_pos_faces {Ω : Set (Euc (Fin n))} {σ : SignM n}
    {μ : Measure (Euc (Fin n))} {ℱ : Set (Euc (Fin n)) → Set (Euc (Fin n)) → ℝ}
    (hℱ : IsCauchyFlux Ω σ μ ℱ) {a b : Fin n → ℝ} (hab : ∀ i : Fin n, a i < b i) :
    ∀ᵐ x : Euc (Fin n) ∂volume,
      let ax := fun i : Fin n ↦ x i + a i
      let bx := fun i : Fin n ↦ x i + b i
      (∀ i : Fin n, ax i ∉ badHyperplaneSetK Ω σ μ i ∧ bx i ∉ badHyperplaneSetK Ω σ μ i) ∧
      HasNullCubeTwoSkeleton Ω μ ax bx ∧
      (IsCompactlyContained (openCube ax bx) Ω →
        cauchyFluxMeasure Ω ℱ (openCube ax bx) = ∑ i : Fin n,
          ((extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (ax i))).restrict
              (frontier (openCube ax bx) ∩ coordHyperplane i (ax i)) -
            (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (bx i))).restrict
              (frontier (openCube ax bx) ∩ coordHyperplane i (bx i))) ∧
        cauchyFluxMeasure Ω ℱ (openCube ax bx) =
          - complementCauchyFluxMeasure Ω ℱ (openCube ax bx) ∧
        ∀ S, MeasurableSet S → S ⊆ frontier (openCube ax bx) →
          ℱ (openCube ax bx) S = ∑ i : Fin n,
            (extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (ax i))
                (S ∩ coordHyperplane i (ax i)) -
              extendedCauchyFluxMeasure Ω ℱ (coordHalfSpacePos i (bx i))
                (S ∩ coordHyperplane i (bx i))) ∧
          ℱ (openCube ax bx) S = - complementCauchyFluxMeasure Ω ℱ (openCube ax bx) S) := by
  let _ := hℱ.isFiniteMeasure_mu
  have hae_K : ∀ᵐ x : Euc (Fin n) ∂volume, ∀ i : Fin n,
      x i + a i ∉ badHyperplaneSetK Ω σ μ i ∧ x i + b i ∉ badHyperplaneSetK Ω σ μ i := by
    rw [ae_all_iff]; intro i
    have hK := volume_badHyperplaneSetK hℱ.isOpen_domain σ hℱ.isMeasureConcentratedOn_mu i
    exact (ae_iff.mpr (by
        simpa only [not_not] using volume_preimage_proj_add_eq_zero i (a i) hK)).and
      (ae_iff.mpr (by
        simpa only [not_not] using volume_preimage_proj_add_eq_zero i (b i) hK))
  filter_upwards [hae_K,
    ae_translate_hasNullCubeTwoSkeleton hℱ.isOpen_domain hℱ.isMeasureConcentratedOn_mu a b]
    with x hxK ⟨_, hskel⟩
  refine ⟨hxK, hskel, fun hQΩ ↦ ?_⟩
  have habx : ∀ i : Fin n, x i + a i < x i + b i := fun i ↦ by linarith [hab i]
  exact ⟨cauchyFluxMeasure_openCube_eq_sum_pos_faces hℱ habx hQΩ hxK hskel,
    cauchyFluxMeasure_openCube_eq_neg_complement hℱ habx hQΩ hxK hskel,
    fun S hS hSQ ↦ ⟨cauchyFlux_openCube_eq_sum_pos_faces hℱ habx hQΩ hxK hskel hS hSQ,
      cauchyFlux_openCube_eq_neg_complement hℱ habx hQΩ hxK hskel hS hSQ⟩⟩

end TwoSidedCubeLocalization

end Papers.arxiv_2410_09214
