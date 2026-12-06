module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Branislav Novotný, Jaroslav
   Šupina, "Local and global properties of spaces of minimal usco maps", arXiv:2408.07409v1,
   https://arxiv.org/abs/2408.07409, DOI: https://doi.org/10.1016/j.jmaa.2025.129472. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Compactness.SigmaCompact
public import Papers.arxiv_2408_07409.ArzelaAscoli
public import Papers.arxiv_2408_07409.DenseSelection

import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.Separation.Regular

/-!
# Local and Global Compactness Criteria for Spaces of Minimal USCO Maps

This module develops the topological decomposition lemma for spaces covered by a compact set and a
discrete set, introduces the closed subspace `D_2(X, Y)` of minimal USCO
maps with image of cardinality at most `2`, formalizes local `σ`-compactness
(`IsLocallySigmaCompact`), proves the local and global `σ`-compactness discreteness lemmas for
`D_2(X, Y)` (Lemma 3.5 and Lemma 3.6), and establishes the compactness
characterization of `MU(X, Y)`.

## Main declarations

- `Papers.arxiv_2408_07409.exists_isCompact_isOpen_superset_of_union_discrete`: compact clopen
  superset decomposition for `X = K ∪ D` with `K` compact and `D` discrete.
- `Papers.arxiv_2408_07409.twoValuedMinimalUscoSet`,
  `Papers.arxiv_2408_07409.TwoValuedMinimalUscoSpace`,
  `Papers.arxiv_2408_07409.isClosed_twoValuedMinimalUscoSet`,
  `Papers.arxiv_2408_07409.isClosedEmbedding_constTwoValuedMinimalUsco`: the closed subspace
  `D_2(X, Y) ⊆ MU(X, Y)`.
- `Papers.arxiv_2408_07409.IsLocallySigmaCompact`,
  `Papers.arxiv_2408_07409.IsClosed.isLocallySigmaCompact`: local `σ`-compactness and hereditary
  closed-subspace inheritance.
- `Papers.arxiv_2408_07409.
    exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued`,
  `Papers.arxiv_2408_07409.
    discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology`:
  local `σ`-compactness of `D_2(X, Y)` forces `X` to split into a compact open set and a discrete
  complement, and forces `X` to be discrete when `Y` is non-discrete.
- `Papers.arxiv_2408_07409.discreteTopology_of_sigmaCompactSpace_twoValued`: `σ`-compactness of
  `D_2(X, Y)` forces `X` to be discrete.
- `Papers.arxiv_2408_07409.compactSpace_minimalUscoSpace_tfae`: equivalence between compactness
  of `MU(X, Y)`, compactness of `D_2(X, Y)`, and compactness of `Y` with discreteness of `X`.

## Source correspondence

- `main.tex` (`arXiv:2408.07409v1`), Section 3:
  - Lines 207--213: `exists_isCompact_isOpen_superset_of_union_discrete`.
  - Lines 234--245 (`D_2(X, Y)` and Lemma 3.4): `twoValuedMinimalUscoSet`,
    `TwoValuedMinimalUscoSpace`, `isClosed_twoValuedMinimalUscoSet`.
  - Lines 251--287 (Lemma 3.5 and embedded Claim):
    `exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued`,
    `discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology`.
  - Lines 291--302: `discreteTopology_of_sigmaCompactSpace_twoValued`.
  - Lines 306--321: `compactSpace_minimalUscoSpace_tfae`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07409

open Set Filter Topology TopologicalSpace
open scoped Uniformity

/-! ### Compact-plus-discrete clopen decomposition -/

section UsefulDecomposition

/-- If a locally compact Hausdorff space `X` is the union of a compact set `K` and a discrete
subset `D`, then there exists a compact open superset `K' ⊇ K` whose complement `(K'ᶜ : Set X)` is
discrete. -/
theorem exists_isCompact_isOpen_superset_of_union_discrete {X : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] {K D : Set X} (hK : IsCompact K)
    (hD : DiscreteTopology D) (hKD : (Set.univ : Set X) = K ∪ D) :
    ∃ K' : Set X, IsCompact K' ∧ IsOpen K' ∧ K ⊆ K' ∧ DiscreteTopology (K'ᶜ : Set X) := by
  obtain ⟨U, hUo, hKU, hclU⟩ := exists_isOpen_superset_isCompact_closure hK
  have hcl_eq : closure U = U := by
    refine Subset.antisymm (fun x hxcl ↦ ?_) subset_closure
    by_contra hxU
    have hxK : x ∉ K := fun hxK ↦ hxU (hKU hxK)
    have hxD : x ∈ D := (hKD ▸ mem_univ x : x ∈ K ∪ D).resolve_left hxK
    obtain ⟨V, hVo, hVD⟩ := discreteTopology_subtype_iff'.mp hD x hxD
    have hVKc : V ∩ Kᶜ = {x} := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_singleton_iff]
      refine ⟨fun ⟨hzV, hzK⟩ ↦ ?_, ?_⟩
      · have hzD : z ∈ D := (hKD ▸ mem_univ z : z ∈ K ∪ D).resolve_left hzK
        exact mem_singleton_iff.mp (hVD ▸ ⟨hzV, hzD⟩)
      · rintro rfl
        have hzVD : z ∈ V ∩ D := by
          rw [hVD]
          exact mem_singleton z
        exact ⟨hzVD.1, hxK⟩
    have hsing_open : IsOpen ({x} : Set X) := by
      rw [← hVKc]
      exact hVo.inter hK.isClosed.isOpen_compl
    obtain ⟨y, hy, hyU⟩ := mem_closure_iff.mp hxcl {x} hsing_open (mem_singleton x)
    exact hxU ((mem_singleton_iff.mp hy) ▸ hyU)
  have hUcD : (Uᶜ : Set X) ⊆ D := fun x hxU ↦
    (hKD ▸ mem_univ x : x ∈ K ∪ D).resolve_left fun hxK ↦ hxU (hKU hxK)
  have hUc_disc : DiscreteTopology (Uᶜ : Set X) :=
    (Topology.IsEmbedding.inclusion hUcD).discreteTopology
  exact ⟨U, hcl_eq ▸ hclU, hUo, hKU, hUc_disc⟩

end UsefulDecomposition

/-! ### The closed subspace `D_2(X, Y)` of at-most-two-valued minimal USCO maps
-/

section TwoValuedSpace

/-- The subset `D_2(X, Y)` of `MU(X, Y)` consisting of minimal USCO maps whose total image
`⋃ x : X, F x` has cardinality at most `2`. -/
def twoValuedMinimalUscoSet (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Set (MinimalUscoSpace X Y) :=
  {F | (⋃ x : X, F x).encard ≤ 2}

theorem twoValuedMinimalUscoSet_def (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    twoValuedMinimalUscoSet X Y = {F | (⋃ x : X, F x).encard ≤ 2} := by
  rfl

@[simp, grind =]
theorem mem_twoValuedMinimalUscoSet {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {F : MinimalUscoSpace X Y} :
    F ∈ twoValuedMinimalUscoSet X Y ↔ (⋃ x : X, F x).encard ≤ 2 := by
  rfl

/-- Any minimal USCO map taking all values inside a two-element set `{a, b}` belongs to
`D_2(X, Y)`. -/
theorem mem_twoValuedMinimalUscoSet_of_subset_pair {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : MinimalUscoSpace X Y} {a b : Y} (hsub : ∀ x : X, F x ⊆ {a, b}) :
    F ∈ twoValuedMinimalUscoSet X Y := by
  rw [mem_twoValuedMinimalUscoSet]
  have hunion : (⋃ x : X, F x) ⊆ {a, b} := iUnion_subset hsub
  calc
    (⋃ x : X, F x).encard ≤ ({a, b} : Set Y).encard := Set.encard_le_encard hunion
    _ ≤ ({b} : Set Y).encard + 1 := Set.encard_insert_le {b} a
    _ = 2 := by rw [Set.encard_singleton]; rfl

/-- Every constant minimal USCO map `c_a` belongs to `D_2(X, Y)`. -/
theorem constMinimalUsco_mem_twoValuedMinimalUscoSet (X : Type*) {Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (a : Y) :
    constMinimalUsco X a ∈ twoValuedMinimalUscoSet X Y :=
  mem_twoValuedMinimalUscoSet_of_subset_pair (a := a) (b := a) fun x ↦ by
    simp [constMinimalUsco_apply]

/-- Every canonical two-point minimal USCO map `F_U^{a, b}` belongs to `D_2(X, Y)`. -/
theorem twoPointMinimalUsco_mem_twoValuedMinimalUscoSet {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {U : Set X} (hU : IsOpen U) (a b : Y) :
    MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco U a b)
      (isMinimalUsco_twoPointMinimalUsco hU a b) ∈ twoValuedMinimalUscoSet X Y :=
  mem_twoValuedMinimalUscoSet_of_subset_pair fun x ↦ by
    simpa [MinimalUscoSpace.ofMinimalUsco_apply] using twoPointMinimalUsco_subset_pair U a b x

/-- Failure of membership in `D_2(X, Y)` is witnessed by three pairwise distinct values in the
total image `⋃ x : X, F x`. -/
theorem notMem_twoValuedMinimalUscoSet_iff {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {F : MinimalUscoSpace X Y} :
    F ∉ twoValuedMinimalUscoSet X Y ↔
      ∃ a b c : Y,
        a ∈ (⋃ x : X, F x) ∧ b ∈ (⋃ x : X, F x) ∧ c ∈ (⋃ x : X, F x) ∧
        a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [mem_twoValuedMinimalUscoSet, not_le]
  let S : Set Y := ⋃ x : X, F x
  constructor
  · intro hlt
    have h0 : S.encard ≠ 0 := by
      intro h0
      rw [h0] at hlt
      exact not_lt_of_ge (by simp) hlt
    obtain ⟨a, ha⟩ := Set.nonempty_of_encard_ne_zero h0
    have h1 : 1 < (S \ {a}).encard := by
      have hins : (insert a (S \ {a})).encard = (S \ {a}).encard + 1 :=
        Set.encard_insert_of_notMem fun h ↦ h.2 rfl
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem ha] at hins
      rw [hins] at hlt
      have htwo : (2 : ℕ∞) = 1 + 1 := rfl
      rw [htwo] at hlt
      exact lt_of_not_ge fun hle ↦ not_lt_of_ge (add_le_add_left hle 1) hlt
    obtain ⟨b, hb_diff⟩ := Set.nonempty_of_encard_ne_zero (by
      intro h0'
      rw [h0'] at h1
      exact not_lt_of_ge (by simp) h1)
    have h2 : 0 < ((S \ {a}) \ {b}).encard := by
      have hins : (insert b ((S \ {a}) \ {b})).encard = ((S \ {a}) \ {b}).encard + 1 :=
        Set.encard_insert_of_notMem fun h ↦ h.2 rfl
      rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hb_diff] at hins
      rw [hins] at h1
      have hone : (1 : ℕ∞) = 0 + 1 := rfl
      rw [hone] at h1
      exact lt_of_not_ge fun hle ↦ not_lt_of_ge (add_le_add_left hle 1) h1
    obtain ⟨c, hc_diff⟩ := Set.nonempty_of_encard_ne_zero (ne_of_gt h2)
    refine ⟨a, b, c, ha, hb_diff.1, hc_diff.1.1, ?_, ?_, ?_⟩
    · exact Ne.symm (mem_singleton_iff.not.mp hb_diff.2)
    · exact Ne.symm (mem_singleton_iff.not.mp hc_diff.1.2)
    · exact Ne.symm (mem_singleton_iff.not.mp hc_diff.2)
  · rintro ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩
    have hsub : ({a, b, c} : Set Y) ⊆ S := by
      intro y hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h3 : ({a, b, c} : Set Y).encard = 3 :=
      Set.encard_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    calc
      (2 : ℕ∞) < 3 := by decide
      _ = ({a, b, c} : Set Y).encard := h3.symm
      _ ≤ S.encard := Set.encard_le_encard hsub

/-- The subspace `D_2(X, Y)` of `MU(X, Y)` consisting of minimal USCO maps with image of
cardinality at most `2`, equipped with the subspace uniformity and topology. -/
abbrev TwoValuedMinimalUscoSpace (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y] :
    Type _ :=
  ↥(twoValuedMinimalUscoSet X Y)

/-- When `Y` is a metric space, `D_2(X, Y)` is closed in `MU(X, Y)`. -/
theorem isClosed_twoValuedMinimalUscoSet (X Y : Type*) [TopologicalSpace X] [MetricSpace Y] :
    IsClosed (twoValuedMinimalUscoSet X Y) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro F hF
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := notMem_twoValuedMinimalUscoSet_iff.mp hF
  obtain ⟨xa, hxa⟩ := mem_iUnion.mp ha
  obtain ⟨xb, hxb⟩ := mem_iUnion.mp hb
  obtain ⟨xc, hxc⟩ := mem_iUnion.mp hc
  let K : Set X := {xa, xb, xc}
  have hK : IsCompact K := ((isCompact_singleton.insert xb).insert xa)
  let d₀ : ℝ := min (dist a b) (min (dist a c) (dist b c))
  have hd₀ : 0 < d₀ :=
    lt_min (dist_pos.mpr hab) (lt_min (dist_pos.mpr hac) (dist_pos.mpr hbc))
  let ε : ℝ := d₀ / 3
  have hε : 0 < ε := by positivity
  have hball : F.ball K ε ∈ 𝓝 F :=
    (MinimalUscoSpace.hasBasis_nhds F).mem_of_mem (i := (K, ε)) ⟨hK, hε⟩
  refine Filter.mem_of_superset hball fun G hGF ↦ ?_
  rw [MinimalUscoSpace.mem_ball] at hGF
  have hfin : ∀ x : X, Metric.hausdorffEDist (F x) (G x) ≠ ⊤ := fun x ↦
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (F.nonempty x) (G.nonempty x) (F.isCompact x).isBounded (G.isCompact x).isBounded
  obtain ⟨a', ha'G, hda⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hxa (hGF xa (mem_insert xa _)) (hfin xa)
  obtain ⟨b', hb'G, hdb⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hxb
      (hGF xb (mem_insert_of_mem xa (mem_insert xb _))) (hfin xb)
  obtain ⟨c', hc'G, hdc⟩ :=
    Metric.exists_dist_lt_of_hausdorffDist_lt hxc
      (hGF xc (mem_insert_of_mem xa (mem_insert_of_mem xb (mem_singleton xc)))) (hfin xc)
  have hda' : dist a a' < d₀ / 3 := hda
  have hdb' : dist b b' < d₀ / 3 := hdb
  have hdc' : dist c c' < d₀ / 3 := hdc
  have hd₀_ab : d₀ ≤ dist a b := min_le_left _ _
  have hd₀_ac : d₀ ≤ dist a c := (min_le_right _ _).trans (min_le_left _ _)
  have hd₀_bc : d₀ ≤ dist b c := (min_le_right _ _).trans (min_le_right _ _)
  have hab' : a' ≠ b' := by
    rintro rfl
    have htri : dist a b ≤ dist a a' + dist a' b := dist_triangle a a' b
    rw [dist_comm a' b] at htri
    linarith
  have hac' : a' ≠ c' := by
    rintro rfl
    have htri : dist a c ≤ dist a a' + dist a' c := dist_triangle a a' c
    rw [dist_comm a' c] at htri
    linarith
  have hbc' : b' ≠ c' := by
    rintro rfl
    have htri : dist b c ≤ dist b b' + dist b' c := dist_triangle b b' c
    rw [dist_comm b' c] at htri
    linarith
  exact notMem_twoValuedMinimalUscoSet_iff.mpr
    ⟨a', b', c', mem_iUnion.mpr ⟨xa, ha'G⟩, mem_iUnion.mpr ⟨xb, hb'G⟩, mem_iUnion.mpr ⟨xc, hc'G⟩,
      hab', hac', hbc'⟩

/-- The constant-map embedding `a ↦ c_a` from `Y` into `D_2(X, Y)`. -/
def constTwoValuedMinimalUsco (X : Type*) {Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (a : Y) : TwoValuedMinimalUscoSpace X Y :=
  ⟨constMinimalUsco X a, constMinimalUsco_mem_twoValuedMinimalUscoSet X a⟩

/-- On a nonempty space `X`, `a ↦ c_a` embeds `Y` as a closed subspace of `D_2(X, Y)`. -/
theorem isClosedEmbedding_constTwoValuedMinimalUsco (X : Type*) {Y : Type*} [Nonempty X]
    [TopologicalSpace X] [MetricSpace Y] :
    Topology.IsClosedEmbedding
      (constTwoValuedMinimalUsco X : Y → TwoValuedMinimalUscoSpace X Y) := by
  have hemb_comp : Topology.IsEmbedding
      ((Subtype.val : TwoValuedMinimalUscoSpace X Y → MinimalUscoSpace X Y) ∘
        constTwoValuedMinimalUsco X) :=
    (isClosedEmbedding_constMinimalUsco X).isEmbedding
  have hemb : Topology.IsEmbedding
      (constTwoValuedMinimalUsco X : Y → TwoValuedMinimalUscoSpace X Y) :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hemb_comp
  refine ⟨hemb, ?_⟩
  have hrange : Set.range (constTwoValuedMinimalUsco X : Y → TwoValuedMinimalUscoSpace X Y) =
      Subtype.val ⁻¹' Set.range (constMinimalUsco X : Y → MinimalUscoSpace X Y) := by
    ext F
    simp [constTwoValuedMinimalUsco, Subtype.ext_iff]
  rw [hrange]
  exact (isClosedEmbedding_constMinimalUsco X).isClosed_range.preimage continuous_subtype_val

end TwoValuedSpace

/-! ### Local `σ`-compactness (`IsLocallySigmaCompact`) -/

section LocallySigmaCompact

/-- A topological space `Z` is locally `σ`-compact if every point `z : Z` admits a `σ`-compact
neighborhood `U ∈ 𝓝 z`. -/
def IsLocallySigmaCompact (Z : Type*) [TopologicalSpace Z] : Prop :=
  ∀ z : Z, ∃ U ∈ 𝓝 z, IsSigmaCompact U

theorem isLocallySigmaCompact_def (Z : Type*) [TopologicalSpace Z] :
    IsLocallySigmaCompact Z = ∀ z : Z, ∃ U ∈ 𝓝 z, IsSigmaCompact U := by
  rfl

@[simp, grind =]
theorem isLocallySigmaCompact_iff {Z : Type*} [TopologicalSpace Z] :
    IsLocallySigmaCompact Z ↔ ∀ z : Z, ∃ U ∈ 𝓝 z, IsSigmaCompact U := by
  rfl

/-- In a regular locally `σ`-compact space `Z`, every neighborhood `V` of a point `z` contains a
closed `σ`-compact neighborhood `C ∈ 𝓝 z`. -/
theorem IsLocallySigmaCompact.exists_mem_nhds_isClosed_isSigmaCompact {Z : Type*}
    [TopologicalSpace Z] [RegularSpace Z] (hZ : IsLocallySigmaCompact Z) {z : Z}
    {V : Set Z} (hV : V ∈ 𝓝 z) :
    ∃ C ∈ 𝓝 z, IsClosed C ∧ C ⊆ V ∧ IsSigmaCompact C := by
  obtain ⟨U, hU_nhds, hU_sigma⟩ := hZ z
  obtain ⟨C, hC_nhds, hC_closed, hCUV⟩ :=
    exists_mem_nhds_isClosed_subset (Filter.inter_mem hU_nhds hV)
  exact ⟨C, hC_nhds, hC_closed, hCUV.trans inter_subset_right,
    hU_sigma.of_isClosed_subset hC_closed (hCUV.trans inter_subset_left)⟩

/-- Local `σ`-compactness is inherited along closed embeddings into regular spaces. -/
theorem Topology.IsClosedEmbedding.isLocallySigmaCompact {W Z : Type*} [TopologicalSpace W]
    [TopologicalSpace Z] [RegularSpace Z] {e : W → Z} (he : Topology.IsClosedEmbedding e)
    (hZ : IsLocallySigmaCompact Z) :
    IsLocallySigmaCompact W := by
  intro w
  obtain ⟨C, hC_nhds, hC_closed, -, hC_sigma⟩ :=
    hZ.exists_mem_nhds_isClosed_isSigmaCompact (V := Set.univ) Filter.univ_mem
  refine ⟨e ⁻¹' C, he.continuous.continuousAt hC_nhds, ?_⟩
  rw [he.isEmbedding.isSigmaCompact_iff, Set.image_preimage_eq_inter_range]
  exact hC_sigma.of_isClosed_subset (hC_closed.inter he.isClosed_range) inter_subset_left

/-- Every closed subset of a regular locally `σ`-compact space is locally `σ`-compact. -/
theorem IsClosed.isLocallySigmaCompact {Z : Type*} [TopologicalSpace Z] [RegularSpace Z]
    {s : Set Z} (hs : IsClosed s) (hZ : IsLocallySigmaCompact Z) :
    IsLocallySigmaCompact s :=
  Topology.IsClosedEmbedding.isLocallySigmaCompact hs.isClosedEmbedding_subtypeVal hZ

end LocallySigmaCompact

/-! ### Discreteness from `σ`-compactness -/

section DiscretenessLemmas

private lemma exists_finset_open_dense_diam_lt_single {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] (G : MinimalUscoSpace X Y) {K W : Set X} (hK : IsCompact K) (hW : IsOpen W)
    (hWK : W ⊆ interior K) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒱 : Finset (Set X), (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ W) ∧
      W ⊆ closure (⋃ V ∈ 𝒱, V) ∧
      ∀ V ∈ 𝒱, HasBoundedDiamLt (⋃ z ∈ V, G z) r := by
  classical
  have hGK : IsCompact (⋃ x ∈ K, G x) := G.isUsco.isCompact_biUnion hK
  obtain ⟨s, hs, hcov⟩ := Metric.totallyBounded_iff.mp hGK.totallyBounded (r / 4) (by positivity)
  let V_of : Y → Set X := fun y ↦ W ∩ {z : X | G z ⊆ Metric.ball y (r / 3)}
  have hV_open : ∀ y : Y, IsOpen (V_of y) := fun y ↦ by
    refine hW.inter ?_
    rw [isOpen_iff_forall_mem_open]
    intro z hz
    obtain ⟨U, hU, hzU, hGU⟩ :=
      upperHemicontinuous_iff_exists_isOpen.mp G.isUsco.upperHemicontinuous
        z (Metric.ball y (r / 3)) Metric.isOpen_ball hz
    exact ⟨U, fun w hw ↦ iUnion₂_subset_iff.mp hGU w hw, hU, hzU⟩
  let 𝒱 : Finset (Set X) := hs.toFinset.image V_of
  refine ⟨𝒱, ?_, ?_, ?_⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨y, -, rfl⟩
    exact ⟨hV_open y, inter_subset_left⟩
  · intro x hxW
    rw [mem_closure_iff]
    intro O hO hxO
    obtain ⟨z₀, hz₀G⟩ := G.nonempty x
    have hz₀GK : z₀ ∈ ⋃ z ∈ K, G z := mem_biUnion (interior_subset (hWK hxW)) hz₀G
    obtain ⟨y, hys, hz₀y⟩ := mem_iUnion₂.mp (hcov hz₀GK)
    obtain ⟨O', hO', ⟨x', hx'O'⟩, hO'sub, hGO'⟩ :=
      G.isMinimalUsco.exists_isOpen_subset_of_inter_nonempty (hO.inter hW)
        (Metric.isOpen_ball (x := y) (ε := r / 3))
        ⟨x, ⟨hxO, hxW⟩, z₀, hz₀G,
          Metric.mem_ball.mpr (lt_trans (Metric.mem_ball.mp hz₀y) (by linarith))⟩
    refine ⟨x', (hO'sub hx'O').1, ?_⟩
    refine mem_biUnion (Finset.mem_image_of_mem V_of (hs.mem_toFinset.mpr hys)) ?_
    exact ⟨(hO'sub hx'O').2, hGO' x' hx'O'⟩
  · intro V hV
    rcases Finset.mem_image.mp hV with ⟨y, -, rfl⟩
    refine hasBoundedDiamLt_of_forall_dist_le (r := 2 * (r / 3)) (by positivity) (by linarith) ?_
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨z₁, hz₁, hy₁G⟩ := mem_iUnion₂.mp hy₁
    obtain ⟨z₂, hz₂, hy₂G⟩ := mem_iUnion₂.mp hy₂
    have hd₁ : dist y₁ y < r / 3 := Metric.mem_ball.mp (hz₁.2 hy₁G)
    have hd₂ : dist y₂ y < r / 3 := Metric.mem_ball.mp (hz₂.2 hy₂G)
    calc
      dist y₁ y₂ ≤ dist y₁ y + dist y y₂ := dist_triangle y₁ y y₂
      _ = dist y₁ y + dist y₂ y := by rw [dist_comm y y₂]
      _ ≤ r / 3 + r / 3 := add_le_add hd₁.le hd₂.le
      _ = 2 * (r / 3) := by ring

private lemma isDenselyEquicontinuousAt_finset {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] (t : Finset (MinimalUscoSpace X Y)) (x : X) {K : Set X} (hK : IsCompact K)
    (hxK : x ∈ interior K) {r : ℝ} (hr : 0 < r) :
    ∃ 𝒰 : Finset (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U ⊆ interior K) ∧
      x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
      ∀ G ∈ t, ∀ U ∈ 𝒰, HasBoundedDiamLt (⋃ z ∈ U, G z) r := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨{interior K}, ?_, ?_, fun _ hG ↦ False.elim (by simp at hG)⟩
    · intro U hU
      rw [Finset.mem_singleton] at hU
      subst hU
      exact ⟨isOpen_interior, Subset.rfl⟩
    · simp only [Finset.mem_singleton, iUnion_iUnion_eq_left]
      exact interior_mono subset_closure (by simpa only [interior_interior] using hxK)
  | @insert G s _ ih =>
    obtain ⟨𝒰₀, h𝒰₀_open, hxint₀, hdiam₀⟩ := ih
    have hV_ex : ∀ U : 𝒰₀, ∃ 𝒱 : Finset (Set X),
        (∀ V ∈ 𝒱, IsOpen V ∧ V ⊆ U.1) ∧ U.1 ⊆ closure (⋃ V ∈ 𝒱, V) ∧
        ∀ V ∈ 𝒱, HasBoundedDiamLt (⋃ z ∈ V, G z) r :=
      fun U ↦ exists_finset_open_dense_diam_lt_single G hK (h𝒰₀_open U.1 U.2).1
        (h𝒰₀_open U.1 U.2).2 hr
    choose 𝒱 h𝒱_open h𝒱_dense h𝒱_diam using hV_ex
    let 𝒰 : Finset (Set X) := 𝒰₀.attach.biUnion 𝒱
    refine ⟨𝒰, ?_, ?_, ?_⟩
    · intro V hV
      rcases Finset.mem_biUnion.mp hV with ⟨U, -, hV𝒱⟩
      exact ⟨(h𝒱_open U V hV𝒱).1, (h𝒱_open U V hV𝒱).2.trans (h𝒰₀_open U.1 U.2).2⟩
    · refine interior_mono (closure_minimal ?_ isClosed_closure) hxint₀
      refine iUnion₂_subset fun U hU ↦ (h𝒱_dense ⟨U, hU⟩).trans (closure_mono ?_)
      refine iUnion₂_subset fun V hV ↦
        subset_biUnion_of_mem (s := (𝒰 : Set (Set X))) (u := id) ?_
      exact Finset.mem_biUnion.mpr ⟨⟨U, hU⟩, Finset.mem_attach _ _, hV⟩
    · intro F hF V hV
      rcases Finset.mem_biUnion.mp hV with ⟨U, -, hV𝒱⟩
      rcases Finset.mem_insert.mp hF with rfl | hFs
      · exact h𝒱_diam U V hV𝒱
      · exact (hdiam₀ F hFs U.1 U.2).mono
          (biUnion_mono (h𝒱_open U V hV𝒱).2 fun _ _ ↦ Subset.rfl)

private lemma isDenselyEquicontinuous_of_isCompact {X Y : Type*} [TopologicalSpace X]
    [LocallyCompactSpace X] [MetricSpace Y] {𝓕 : Set (MinimalUscoSpace X Y)}
    (h𝓕 : IsCompact 𝓕) :
    MinimalUscoSpace.IsDenselyEquicontinuous 𝓕 := by
  classical
  rw [MinimalUscoSpace.isDenselyEquicontinuous_iff]
  intro x
  rw [MinimalUscoSpace.isDenselyEquicontinuousAt_iff]
  intro ε hε
  obtain ⟨K, hK, hxK⟩ := exists_compact_mem_nhds x
  have hxintK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hxK
  have hent : {p : MinimalUscoSpace X Y × MinimalUscoSpace X Y |
      ∀ z ∈ K, Metric.hausdorffDist (p.1 z) (p.2 z) < ε / 4} ∈
      𝓤 (MinimalUscoSpace X Y) :=
    MinimalUscoSpace.hasBasis_uniformity.mem_of_mem (i := (K, ε / 4)) ⟨hK, by positivity⟩
  obtain ⟨t, -, htfin, hcov⟩ := totallyBounded_iff_subset.mp h𝓕.totallyBounded _ hent
  obtain ⟨𝒰, h𝒰open, hxint, hdiam⟩ :=
    isDenselyEquicontinuousAt_finset htfin.toFinset x hK hxintK (r := ε / 4) (by positivity)
  refine ⟨𝒰, fun U hU ↦ (h𝒰open U hU).1, hxint, fun F hF U hU ↦ ?_⟩
  obtain ⟨G, hGt, hFG⟩ := mem_iUnion₂.mp (hcov hF)
  have hGdiam := hdiam G (htfin.mem_toFinset.mpr hGt) U hU
  refine hasBoundedDiamLt_of_forall_dist_le (r := 3 * (ε / 4)) (by positivity) (by linarith) ?_
  intro y₁ hy₁ y₂ hy₂
  obtain ⟨z₁, hz₁U, hy₁F⟩ := mem_iUnion₂.mp hy₁
  obtain ⟨z₂, hz₂U, hy₂F⟩ := mem_iUnion₂.mp hy₂
  have hz₁K : z₁ ∈ K := interior_subset ((h𝒰open U hU).2 hz₁U)
  have hz₂K : z₂ ∈ K := interior_subset ((h𝒰open U hU).2 hz₂U)
  have hfin₁ : Metric.hausdorffEDist (F z₁) (G z₁) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (F.nonempty z₁) (G.nonempty z₁) (F.isCompact z₁).isBounded (G.isCompact z₁).isBounded
  have hfin₂ : Metric.hausdorffEDist (F z₂) (G z₂) ≠ ⊤ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
      (F.nonempty z₂) (G.nonempty z₂) (F.isCompact z₂).isBounded (G.isCompact z₂).isBounded
  obtain ⟨w₁, hw₁G, hdw₁⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy₁F (hFG z₁ hz₁K) hfin₁
  obtain ⟨w₂, hw₂G, hdw₂⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy₂F (hFG z₂ hz₂K) hfin₂
  have hw₁₂ : dist w₁ w₂ < ε / 4 :=
    hGdiam.dist_lt (mem_biUnion hz₁U hw₁G) (mem_biUnion hz₂U hw₂G)
  calc
    dist y₁ y₂ ≤ dist y₁ w₁ + dist w₁ w₂ + dist w₂ y₂ := dist_triangle4 y₁ w₁ w₂ y₂
    _ = dist y₁ w₁ + dist w₁ w₂ + dist y₂ w₂ := by rw [dist_comm w₂ y₂]
    _ ≤ ε / 4 + ε / 4 + ε / 4 := add_le_add (add_le_add hdw₁.le hw₁₂.le) hdw₂.le
    _ = 3 * (ε / 4) := by ring

private def GoodOpenFamily {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    (𝓕 : ℕ → Set (MinimalUscoSpace X Y)) (x : X) (ε : ℝ) (n : ℕ)
    (O : Set X) (𝒰 : Finset (Set X)) : Prop :=
  (∀ U ∈ 𝒰, IsOpen U) ∧
  x ∈ interior (closure (⋃ U ∈ 𝒰, U)) ∧
  (∀ U ∈ 𝒰, x ∈ closure U ∧ U ⊆ O) ∧
  ∀ F ∈ 𝓕 n, ∀ U ∈ 𝒰, HasBoundedDiamLt (⋃ z ∈ U, F z) ε

private structure IndState {X : Type*} [TopologicalSpace X] (x : X) (O₀ : Set X) where
  O : Set X
  hO_open : IsOpen O
  hxO : x ∈ O
  hOO₀ : O ⊆ O₀

private structure IndStep {X : Type*} [TopologicalSpace X] (x : X) (O₀ : Set X) where
  U : Set X
  V : Set X
  W : Set X
  y : X
  z : X
  hU_open : IsOpen U
  hV_open : IsOpen V
  hW_open : IsOpen W
  hyU : y ∈ U
  hzU : z ∈ U
  hyV : y ∈ V
  hzW : z ∈ W
  hVU : V ⊆ U
  hWU : W ⊆ U
  hdisjVW : Disjoint V W
  next : IndState x O₀

private lemma isOpen_singleton_of_sigmaCompact_twoPoint_cover {X Y : Type*}
    [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [MetricSpace Y]
    {𝓕 : ℕ → Set (MinimalUscoSpace X Y)} (h𝓕 : ∀ n, IsCompact (𝓕 n))
    {a b : Y} (hab : a ≠ b) {O₀ : Set X} (hO₀ : IsOpen O₀)
    (hcov : ∀ (V : Set X) (hV : IsOpen V), (closure O₀)ᶜ ⊆ V →
      MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco V a b)
        (isMinimalUsco_twoPointMinimalUsco hV a b) ∈ ⋃ n, 𝓕 n)
    {x : X} (hxO₀ : x ∈ O₀) :
    IsOpen ({x} : Set X) := by
  let ε : ℝ := dist a b / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hab)
  have hclaim : ∃ (n : ℕ) (O : Set X) (𝒰 : Finset (Set X)),
      IsOpen O ∧ x ∈ O ∧ O ⊆ O₀ ∧ GoodOpenFamily 𝓕 x ε n O 𝒰 ∧ ∀ U ∈ 𝒰, U.Finite := by
    by_contra! hnot
    have hex_step : ∀ (n : ℕ) (st : IndState x O₀),
        ∃ sp : IndStep x O₀,
          sp.U ⊆ st.O ∧
          sp.next.O = st.O ∩ (closure sp.V)ᶜ ∩ (closure sp.W)ᶜ ∧
          ∀ F ∈ 𝓕 n, HasBoundedDiamLt (⋃ w ∈ sp.U, F w) ε := by
      intro n st
      have hdeq : MinimalUscoSpace.IsDenselyEquicontinuousAt (𝓕 n) x :=
        MinimalUscoSpace.isDenselyEquicontinuous_iff.mp
          (isDenselyEquicontinuous_of_isCompact (h𝓕 n)) x
      obtain ⟨𝒰, h𝒰o, hxint, h𝒰cl, h𝒰diam⟩ :=
        MinimalUscoSpace.isDenselyEquicontinuousAt_iff_forall_isOpen_nhds.mp hdeq
          ε hε st.O st.hO_open st.hxO
      have hgood : GoodOpenFamily 𝓕 x ε n st.O 𝒰 := ⟨h𝒰o, hxint, h𝒰cl, h𝒰diam⟩
      obtain ⟨U, hU𝒰, hUinf⟩ := hnot n st.O 𝒰 st.hO_open st.hxO st.hOO₀ hgood
      have hUdiff_inf : (U \ {x}).Infinite := hUinf.sdiff (finite_singleton x)
      obtain ⟨y, hy_diff, z, hz_diff, hyz⟩ := hUdiff_inf.nontrivial
      have hyU : y ∈ U := hy_diff.1
      have hzU : z ∈ U := hz_diff.1
      have hyx : y ≠ x := mem_singleton_iff.not.mp hy_diff.2
      have hzx : z ≠ x := mem_singleton_iff.not.mp hz_diff.2
      obtain ⟨V₁, W₁, hV₁, hW₁, hyV₁, hzW₁, hdisj₁⟩ := t2_separation hyz
      obtain ⟨V₂, N₁, hV₂, hN₁, hyV₂, hxN₁, hdisj₂⟩ := t2_separation hyx
      obtain ⟨W₂, N₂, hW₂, hN₂, hzW₂, hxN₂, hdisj₃⟩ := t2_separation hzx
      let V : Set X := U ∩ V₁ ∩ V₂
      let W : Set X := U ∩ W₁ ∩ W₂
      have hVo : IsOpen V := ((h𝒰o U hU𝒰).inter hV₁).inter hV₂
      have hWo : IsOpen W := ((h𝒰o U hU𝒰).inter hW₁).inter hW₂
      have hyV : y ∈ V := ⟨⟨hyU, hyV₁⟩, hyV₂⟩
      have hzW : z ∈ W := ⟨⟨hzU, hzW₁⟩, hzW₂⟩
      have hVU : V ⊆ U := inter_subset_left.trans inter_subset_left
      have hWU : W ⊆ U := inter_subset_left.trans inter_subset_left
      have hdisjVW : Disjoint V W :=
        hdisj₁.mono (inter_subset_left.trans inter_subset_right)
          (inter_subset_left.trans inter_subset_right)
      have hxclV : x ∉ closure V := fun hxcl ↦ by
        obtain ⟨w, hwN₁, hwV⟩ := mem_closure_iff.mp hxcl N₁ hN₁ hxN₁
        exact disjoint_left.mp hdisj₂ hwV.2 hwN₁
      have hxclW : x ∉ closure W := fun hxcl ↦ by
        obtain ⟨w, hwN₂, hwW⟩ := mem_closure_iff.mp hxcl N₂ hN₂ hxN₂
        exact disjoint_left.mp hdisj₃ hwW.2 hwN₂
      let O' : Set X := st.O ∩ (closure V)ᶜ ∩ (closure W)ᶜ
      have hO'o : IsOpen O' :=
        (st.hO_open.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl
      have hxO' : x ∈ O' := ⟨⟨st.hxO, hxclV⟩, hxclW⟩
      have hO'O₀ : O' ⊆ O₀ := (inter_subset_left.trans inter_subset_left).trans st.hOO₀
      refine ⟨⟨U, V, W, y, z, h𝒰o U hU𝒰, hVo, hWo, hyU, hzU, hyV, hzW, hVU, hWU, hdisjVW,
        ⟨O', hO'o, hxO', hO'O₀⟩⟩, (h𝒰cl U hU𝒰).2, rfl, fun F hF ↦ h𝒰diam F hF U hU𝒰⟩
    choose step hstep_U hstep_O hstep_diam using hex_step
    let st_seq : ℕ → IndState x O₀ :=
      Nat.rec ⟨O₀, hO₀, hxO₀, Subset.rfl⟩ fun n st ↦ (step n st).next
    let sp_seq : ℕ → IndStep x O₀ := fun n ↦ step n (st_seq n)
    have hO_anti : ∀ {m n : ℕ}, m ≤ n → (st_seq n).O ⊆ (st_seq m).O := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | @step k _ ih =>
        have hstep_sub : (st_seq (k + 1)).O ⊆ (st_seq k).O := by
          change (step k (st_seq k)).next.O ⊆ (st_seq k).O
          rw [hstep_O k (st_seq k)]
          exact inter_subset_left.trans inter_subset_left
        exact hstep_sub.trans ih
    have hdisj_VW : ∀ m n : ℕ, Disjoint (sp_seq m).V (sp_seq n).W := by
      intro m n
      rcases lt_trichotomy m n with hmn | rfl | hnm
      · have hsub : (sp_seq n).W ⊆ (closure (sp_seq m).V)ᶜ := by
          calc
            (sp_seq n).W ⊆ (sp_seq n).U := (sp_seq n).hWU
            _ ⊆ (st_seq n).O := hstep_U n (st_seq n)
            _ ⊆ (st_seq (m + 1)).O := hO_anti (Nat.succ_le_of_lt hmn)
            _ = (st_seq m).O ∩ (closure (sp_seq m).V)ᶜ ∩ (closure (sp_seq m).W)ᶜ :=
              hstep_O m (st_seq m)
            _ ⊆ (closure (sp_seq m).V)ᶜ := inter_subset_left.trans inter_subset_right
        exact disjoint_left.mpr fun w hwV hwW ↦ hsub hwW (subset_closure hwV)
      · exact (sp_seq m).hdisjVW
      · have hsub : (sp_seq m).V ⊆ (closure (sp_seq n).W)ᶜ := by
          calc
            (sp_seq m).V ⊆ (sp_seq m).U := (sp_seq m).hVU
            _ ⊆ (st_seq m).O := hstep_U m (st_seq m)
            _ ⊆ (st_seq (n + 1)).O := hO_anti (Nat.succ_le_of_lt hnm)
            _ = (st_seq n).O ∩ (closure (sp_seq n).V)ᶜ ∩ (closure (sp_seq n).W)ᶜ :=
              hstep_O n (st_seq n)
            _ ⊆ (closure (sp_seq n).W)ᶜ := inter_subset_right
        exact disjoint_left.mpr fun w hwV hwW ↦ hsub hwV (subset_closure hwW)
    let V_all : Set X := (closure O₀)ᶜ ∪ ⋃ n : ℕ, (sp_seq n).V
    have hV_all_open : IsOpen V_all :=
      isClosed_closure.isOpen_compl.union (isOpen_iUnion fun n ↦ (sp_seq n).hV_open)
    let FV : MinimalUscoSpace X Y :=
      MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco V_all a b)
        (isMinimalUsco_twoPointMinimalUsco hV_all_open a b)
    obtain ⟨n, hnFV⟩ := mem_iUnion.mp (hcov V_all hV_all_open subset_union_left)
    have hyn_mem : (sp_seq n).y ∈ V_all :=
      Or.inr (mem_iUnion.mpr ⟨n, (sp_seq n).hyV⟩)
    have hzn_not_cl : (sp_seq n).z ∉ closure V_all := by
      intro hzcl
      obtain ⟨w, hwW, hwV_all⟩ :=
        mem_closure_iff.mp hzcl (sp_seq n).W (sp_seq n).hW_open (sp_seq n).hzW
      rcases hwV_all with hwO₀c | hwUnion
      · apply hwO₀c
        apply subset_closure
        exact (st_seq n).hOO₀ (hstep_U n (st_seq n) ((sp_seq n).hWU hwW))
      · obtain ⟨m, hwVm⟩ := mem_iUnion.mp hwUnion
        exact disjoint_left.mp (hdisj_VW m n) hwVm hwW
    have ha_mem : a ∈ ⋃ w ∈ (sp_seq n).U, FV w := by
      refine mem_biUnion (sp_seq n).hyU ?_
      rw [MinimalUscoSpace.ofMinimalUsco_apply,
        twoPointMinimalUsco_of_mem a b hV_all_open hyn_mem]
      exact mem_singleton a
    have hb_mem : b ∈ ⋃ w ∈ (sp_seq n).U, FV w := by
      refine mem_biUnion (sp_seq n).hzU ?_
      rw [MinimalUscoSpace.ofMinimalUsco_apply,
        twoPointMinimalUsco_of_notMem_closure a b hzn_not_cl]
      exact mem_singleton b
    have hdist_lt : dist a b < dist a b / 2 :=
      (hstep_diam n (st_seq n) FV hnFV).dist_lt ha_mem hb_mem
    linarith [dist_pos.mpr hab]
  obtain ⟨n, O, 𝒰, -, -, -, ⟨-, hxint, -, -⟩, hfin⟩ := hclaim
  let S : Set X := ⋃ U ∈ 𝒰, U
  have hS_fin : S.Finite := 𝒰.finite_toSet.biUnion hfin
  have hxS : x ∈ interior S := by
    rwa [hS_fin.isClosed.closure_eq] at hxint
  have hdiff_fin : (interior S \ {x}).Finite := (hS_fin.subset interior_subset).sdiff
  have hsing_eq : interior S ∩ (interior S \ {x})ᶜ = {x} := by
    ext w
    simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, mem_singleton_iff, not_and, not_not]
    exact ⟨fun ⟨hwI, hw⟩ ↦ hw hwI, fun hwx ↦ ⟨hwx ▸ hxS, fun _ ↦ hwx⟩⟩
  rw [← hsing_eq]
  exact isOpen_interior.inter hdiff_fin.isClosed.isOpen_compl

private lemma exists_compact_nhds_sigmaCompact_cover {X Y : Type*} [TopologicalSpace X]
    [MetricSpace Y] (hloc : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y)) (a : Y) :
    ∃ (K : Set X) (η : ℝ) (𝓕 : ℕ → Set (MinimalUscoSpace X Y)),
      IsCompact K ∧ 0 < η ∧ (∀ n, IsCompact (𝓕 n)) ∧
      ⋃ n, 𝓕 n = closure ((constMinimalUsco X a).ball K η) ∩ twoValuedMinimalUscoSet X Y := by
  obtain ⟨C, hC_nhds, hC_closed, -, hC_sigma⟩ :=
    hloc.exists_mem_nhds_isClosed_isSigmaCompact (z := constTwoValuedMinimalUsco X a)
      (V := Set.univ) Filter.univ_mem
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hC_nhds
  obtain ⟨W, hW_nhds, hWC⟩ := hC_nhds
  obtain ⟨⟨K, η₀⟩, ⟨hK, hη₀⟩, hballW⟩ :=
    (MinimalUscoSpace.hasBasis_nhds (constMinimalUsco X a)).mem_iff.mp hW_nhds
  let η : ℝ := η₀ / 2
  have hη : 0 < η := half_pos hη₀
  have hcl_sub_ball :
      closure ((constMinimalUsco X a).ball K η) ⊆ (constMinimalUsco X a).ball K η₀ := by
    intro G hG
    rw [MinimalUscoSpace.mem_ball]
    intro x hxK
    have hGx_nhds : G.ball ({x} : Set X) η ∈ 𝓝 G :=
      (MinimalUscoSpace.hasBasis_nhds G).mem_of_mem (i := ({x}, η)) ⟨isCompact_singleton, hη⟩
    obtain ⟨H, hHG, hHca⟩ :=
      mem_closure_iff_nhds.mp hG (G.ball ({x} : Set X) η) hGx_nhds
    rw [MinimalUscoSpace.mem_ball] at hHG hHca
    have h1 : Metric.hausdorffDist (constMinimalUsco X a x) (H x) < η := hHca x hxK
    have h2 : Metric.hausdorffDist (H x) (G x) < η := by
      rw [Metric.hausdorffDist_comm]
      exact hHG x (mem_singleton x)
    have hfin : Metric.hausdorffEDist (constMinimalUsco X a x) (H x) ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
        ((constMinimalUsco X a).nonempty x) (H.nonempty x)
        ((constMinimalUsco X a).isCompact x).isBounded (H.isCompact x).isBounded
    calc
      Metric.hausdorffDist (constMinimalUsco X a x) (G x) ≤
          Metric.hausdorffDist (constMinimalUsco X a x) (H x) +
            Metric.hausdorffDist (H x) (G x) :=
        Metric.hausdorffDist_triangle hfin
      _ < η + η := add_lt_add h1 h2
      _ = η₀ := add_halves η₀
  let B : Set (MinimalUscoSpace X Y) :=
    closure ((constMinimalUsco X a).ball K η) ∩ twoValuedMinimalUscoSet X Y
  have hB_closed : IsClosed B := isClosed_closure.inter (isClosed_twoValuedMinimalUscoSet X Y)
  have hB_sub_C : B ⊆ Subtype.val '' C := by
    intro G ⟨hGcl, hGD₂⟩
    have hGW : G ∈ W := hballW (hcl_sub_ball hGcl)
    exact ⟨⟨G, hGD₂⟩, hWC hGW, rfl⟩
  have hC_img_sigma : IsSigmaCompact ((Subtype.val : TwoValuedMinimalUscoSpace X Y →
      MinimalUscoSpace X Y) '' C) :=
    hC_sigma.image continuous_subtype_val
  obtain ⟨𝓕, h𝓕_comp, h𝓕_union⟩ := hC_img_sigma.of_isClosed_subset hB_closed hB_sub_C
  exact ⟨K, η, 𝓕, hK, hη, h𝓕_comp, h𝓕_union⟩

/-- If `D_2(X, Y)` is locally `σ`-compact (for locally compact Hausdorff `X` and nontrivial metric
`Y`), then there exists a compact open subset `K' ⊆ X` whose complement `(K'ᶜ : Set X)` is
discrete. -/
theorem exists_isCompact_isOpen_discrete_compl_of_isLocallySigmaCompact_twoValued
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y]
    (hloc : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y)) :
    ∃ K' : Set X, IsCompact K' ∧ IsOpen K' ∧ DiscreteTopology (K'ᶜ : Set X) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  obtain ⟨K, η, 𝓕, hK, hη, h𝓕, h𝓕_union⟩ := exists_compact_nhds_sigmaCompact_cover hloc a
  have hKc_disc : DiscreteTopology (Kᶜ : Set X) := by
    rw [discreteTopology_subtype_iff']
    intro x hxKc
    obtain ⟨O₀, hO₀, hxO₀, hclO₀, -⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hK.isClosed.isOpen_compl
        (singleton_subset_iff.mpr hxKc)
    have hsing : IsOpen ({x} : Set X) := by
      refine isOpen_singleton_of_sigmaCompact_twoPoint_cover h𝓕 hab hO₀ ?_
        (singleton_subset_iff.mp hxO₀)
      intro V hV hO₀V
      rw [h𝓕_union]
      refine ⟨subset_closure ?_, twoPointMinimalUsco_mem_twoValuedMinimalUscoSet hV a b⟩
      rw [MinimalUscoSpace.mem_ball]
      intro z hzK
      have hzV : z ∈ V := hO₀V fun hzcl ↦ hclO₀ hzcl hzK
      rw [MinimalUscoSpace.ofMinimalUsco_apply, twoPointMinimalUsco_of_mem a b hV hzV,
        constMinimalUsco_apply]
      simpa [Metric.hausdorffDist] using hη
    exact ⟨{x}, hsing, inter_eq_left.mpr (singleton_subset_iff.mpr hxKc)⟩
  obtain ⟨K', hK'c, hK'o, -, hK'compl⟩ :=
    exists_isCompact_isOpen_superset_of_union_discrete hK hKc_disc (union_compl_self K).symm
  exact ⟨K', hK'c, hK'o, hK'compl⟩

/-- If `D_2(X, Y)` is locally `σ`-compact and `Y` is non-discrete, then `X` is discrete. -/
theorem discreteTopology_of_isLocallySigmaCompact_twoValued_of_not_discreteTopology
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y]
    (hloc : IsLocallySigmaCompact (TwoValuedMinimalUscoSpace X Y))
    (hY : ¬ DiscreteTopology Y) :
    DiscreteTopology X := by
  rw [discreteTopology_iff_isOpen_singleton] at hY ⊢
  push Not at hY
  obtain ⟨a, ha_not_open⟩ := hY
  obtain ⟨K, η, 𝓕, -, hη, h𝓕, h𝓕_union⟩ := exists_compact_nhds_sigmaCompact_cover hloc a
  have hb_ex : ∃ b : Y, b ≠ a ∧ dist a b < η := by
    by_contra! hno
    have hsub : Metric.ball a η ⊆ ({a} : Set Y) := fun y hy ↦ by
      by_contra hya
      exact not_lt_of_ge (hno y hya) (Metric.mem_ball'.mp hy)
    have hsing : ({a} : Set Y) = Metric.ball a η :=
      Subset.antisymm (singleton_subset_iff.mpr (Metric.mem_ball_self hη)) hsub
    exact ha_not_open (hsing ▸ Metric.isOpen_ball)
  obtain ⟨b, hba, hab_lt⟩ := hb_ex
  intro x
  refine isOpen_singleton_of_sigmaCompact_twoPoint_cover h𝓕 hba.symm isOpen_univ ?_ (mem_univ x)
  intro V hV _
  rw [h𝓕_union]
  refine ⟨subset_closure ?_, twoPointMinimalUsco_mem_twoValuedMinimalUscoSet hV a b⟩
  rw [MinimalUscoSpace.mem_ball]
  intro z _
  let F : MinimalUscoSpace X Y :=
    MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco V a b)
      (isMinimalUsco_twoPointMinimalUsco hV a b)
  have hle : Metric.hausdorffDist (constMinimalUsco X a z) (F z) ≤ dist a b := by
    refine Metric.hausdorffDist_le_of_infDist dist_nonneg (fun w hw ↦ ?_) (fun y hy ↦ ?_)
    · rw [constMinimalUsco_apply] at hw
      rw [mem_singleton_iff.mp hw]
      obtain ⟨y₀, hy₀⟩ := F.nonempty z
      have hy₀' : y₀ ∈ twoPointMinimalUsco V a b z := by
        simpa [F, MinimalUscoSpace.ofMinimalUsco_apply] using hy₀
      have hy₀_pair : y₀ ∈ ({a, b} : Set Y) :=
        twoPointMinimalUsco_subset_pair V a b z hy₀'
      calc
        Metric.infDist a (F z) ≤ dist a y₀ := Metric.infDist_le_dist_of_mem hy₀
        _ ≤ dist a b := by
          rcases hy₀_pair with rfl | rfl
          · rw [dist_self]
            exact dist_nonneg
          · exact le_rfl
    · have hy' : y ∈ twoPointMinimalUsco V a b z := by
        simpa [F, MinimalUscoSpace.ofMinimalUsco_apply] using hy
      have hy_pair : y ∈ ({a, b} : Set Y) :=
        twoPointMinimalUsco_subset_pair V a b z hy'
      rw [constMinimalUsco_apply]
      rcases hy_pair with rfl | rfl
      · simp
      · exact (Metric.infDist_le_dist_of_mem (mem_singleton a)).trans_eq (dist_comm y a)
  exact lt_of_le_of_lt hle hab_lt

/-- If `D_2(X, Y)` is `σ`-compact (for locally compact Hausdorff `X` and nontrivial metric `Y`),
then `X` is discrete. -/
theorem discreteTopology_of_sigmaCompactSpace_twoValued
    (X Y : Type*) [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [MetricSpace Y] [Nontrivial Y]
    [SigmaCompactSpace (TwoValuedMinimalUscoSpace X Y)] :
    DiscreteTopology X := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  obtain ⟨𝒦, h𝒦_comp, h𝒦_union⟩ :=
    SigmaCompactSpace.exists_compact_covering (X := TwoValuedMinimalUscoSpace X Y)
  let 𝓕 : ℕ → Set (MinimalUscoSpace X Y) := fun n ↦ Subtype.val '' 𝒦 n
  have h𝓕_comp : ∀ n, IsCompact (𝓕 n) := fun n ↦ (h𝒦_comp n).image continuous_subtype_val
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  refine isOpen_singleton_of_sigmaCompact_twoPoint_cover h𝓕_comp hab isOpen_univ ?_ (mem_univ x)
  intro V hV _
  let F : MinimalUscoSpace X Y :=
    MinimalUscoSpace.ofMinimalUsco (twoPointMinimalUsco V a b)
      (isMinimalUsco_twoPointMinimalUsco hV a b)
  have hFD₂ : F ∈ twoValuedMinimalUscoSet X Y :=
    twoPointMinimalUsco_mem_twoValuedMinimalUscoSet hV a b
  have hmem_univ : (⟨F, hFD₂⟩ : TwoValuedMinimalUscoSpace X Y) ∈ ⋃ n, 𝒦 n := by
    rw [h𝒦_union]
    exact mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.mp hmem_univ
  exact mem_iUnion.mpr ⟨n, ⟨F, hFD₂⟩, hn, rfl⟩

end DiscretenessLemmas

/-! ### Characterization of compactness of `MU(X, Y)` -/

section CompactnessTFAE

/-- For a nonempty locally compact Hausdorff space `X` and a nontrivial metric space `Y`, the
following are equivalent:
1. `MU(X, Y)` is compact;
2. `D_2(X, Y)` is compact;
3. `Y` is compact and `X` is discrete. -/
theorem compactSpace_minimalUscoSpace_tfae (X Y : Type*) [Nonempty X] [TopologicalSpace X]
    [LocallyCompactSpace X] [T2Space X] [MetricSpace Y] [Nontrivial Y] :
    List.TFAE
      [CompactSpace (MinimalUscoSpace X Y),
       CompactSpace (TwoValuedMinimalUscoSpace X Y),
       CompactSpace Y ∧ DiscreteTopology X] := by
  tfae_have 1 → 2 := fun _ ↦
    isCompact_iff_compactSpace.mp (isClosed_twoValuedMinimalUscoSet X Y).isCompact
  tfae_have 2 → 3 := fun _ ↦
    ⟨(isClosedEmbedding_constTwoValuedMinimalUsco X (Y := Y)).compactSpace,
     discreteTopology_of_sigmaCompactSpace_twoValued X Y⟩
  tfae_have 3 → 1 := fun ⟨_, _⟩ ↦
    (discreteUniformEquiv X Y).toHomeomorph.symm.compactSpace
  tfae_finish

end CompactnessTFAE

attribute [nolint defsWithUnderscore] twoValuedMinimalUscoSet TwoValuedMinimalUscoSpace
  constTwoValuedMinimalUsco IsLocallySigmaCompact

end Papers.arxiv_2408_07409
