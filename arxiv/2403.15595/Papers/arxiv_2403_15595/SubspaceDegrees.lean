module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.Defs

/-!
# Open-Subspace Connectivity Degrees, Indecomposability, and Witnesses

Transfers `IsContinuum`, connected-component counts, interiors, and connectivity degrees
`IsDegQ1`–`IsDegQ7` and `IsDegQo` between a space and open subspaces, characterizes
indecomposable continua as non-decomposable continua, and provides positive and negative
witnesses on `unitInterval`.

## Main declarations

- **Open-subspace transfer**: `isContinuum_image_val_iff`, `isContinuum_preimage_val_iff`,
  `enatCard_connectedComponents_image_val`, `enatCard_connectedComponents_preimage_val`,
  `image_val_interior_eq`, `mem_interior_iff_val_mem_interior_image`,
  `isDegQ1_subtype_iff_of_isOpen`, `isDegQ2_subtype_iff`, `isDegQ3_subtype_iff_of_isOpen`,
  `isDegQo_subtype_iff_of_isOpen`, `isDegQ4_subtype_iff_of_isOpen`,
  `isDegQ5_subtype_iff_of_isOpen`, `isDegQ6_subtype_iff_of_isOpen`, `isDegQ7_subtype_iff`.
- **Indecomposability & witnesses**: `isIndecomposableSpace_iff_not_isDecomposableSpace`,
  `IsDecomposableSpace.nontrivial`, `singleton_mem_meagerCompacts`,
  `zero_mem_ccHyperspace_one_unitInterval`, `half_notMem_ncHyperspace_one_unitInterval`,
  `isMutuallyAposyndetic_unitInterval`, `isIrreducibleBetween_unitInterval`,
  `isDecomposableSpace_unitInterval`.

## Source correspondence

- `arXiv:2403.15595v1`: foundational equivalences and open-complement bridges used across
  Sections 3–5 (`main.tex` L345–1072).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

/-! ### Part 1: Open-Subspace Transfer and Ambient Characterizations -/

section OpenSubspaceBridge
section SubtypeHelpers
variable {X : Type*} {n : ℕ} {S : Set X}

private lemma preimage_val_finite_ncard {B : Set X} (h1 : B.Nonempty) (h2 : B.Finite)
    (hBS : B ⊆ S) (h3 : B.ncard ≤ n) :
    ((Subtype.val : S → X) ⁻¹' B).Nonempty ∧ ((Subtype.val : S → X) ⁻¹' B).Finite ∧
      ((Subtype.val : S → X) ⁻¹' B).ncard ≤ n := by
  have hval : Subtype.val '' ((Subtype.val : S → X) ⁻¹' B) = B := by
    rw [Subtype.image_preimage_coe, inter_eq_right.mpr hBS]
  refine ⟨let ⟨b, hb⟩ := h1; ⟨⟨b, hBS hb⟩, hb⟩, h2.preimage Subtype.val_injective.injOn, ?_⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, hval]; exact h3

private lemma val_img_inter {A B : Set S} (h : (A ∩ B).Nonempty) :
    (((Subtype.val : S → X) '' A) ∩ (Subtype.val '' B)).Nonempty :=
  let ⟨x, ha, hb⟩ := h; ⟨x.1, ⟨x, ha, rfl⟩, ⟨x, hb, rfl⟩⟩

private lemma val_pre_inter {A B : Set X} (hA : A ⊆ S) (h : (A ∩ B).Nonempty) :
    (((Subtype.val : S → X) ⁻¹' A) ∩ (Subtype.val ⁻¹' B)).Nonempty :=
  let ⟨x, ha, hb⟩ := h; ⟨⟨x, hA ha⟩, ha, hb⟩

private lemma val_img_inter_pre {D : Set S} {U : Set X}
    (h : (D ∩ (Subtype.val : S → X) ⁻¹' U).Nonempty) :
    (((Subtype.val : S → X) '' D) ∩ U).Nonempty := let ⟨x, hd, hu⟩ := h; ⟨x.1, ⟨x, hd, rfl⟩, hu⟩

private lemma val_pre_inter_img {D : Set X} {U : Set S}
    (h : (D ∩ (Subtype.val : S → X) '' U).Nonempty) :
    (((Subtype.val : S → X) ⁻¹' D) ∩ U).Nonempty :=
  let ⟨_, hd, x, hu, hEq⟩ := h; ⟨x, mem_preimage.mpr (hEq.symm ▸ hd), hu⟩
end SubtypeHelpers

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

private lemma isCompact_preimage_val_iff {S D : Set X} (hDS : D ⊆ S) :
    IsCompact ((Subtype.val : S → X) ⁻¹' D) ↔ IsCompact D := by
  rw [Topology.IsInducing.subtypeVal.isCompact_iff, Subtype.image_preimage_coe,
    inter_eq_right.mpr hDS]

private lemma val_pre_open {S U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) (hUS : U ⊆ S) :
    IsOpen ((Subtype.val : S → X) ⁻¹' U) ∧ ((Subtype.val : S → X) ⁻¹' U).Nonempty :=
  ⟨hUo.preimage continuous_subtype_val, let ⟨u, hu⟩ := hUne; ⟨⟨u, hUS hu⟩, hu⟩⟩

private lemma val_img_open {S : Set X} (hS : IsOpen S) {U : Set S} (hUo : IsOpen U)
    (hUne : U.Nonempty) : IsOpen ((Subtype.val : S → X) '' U) ∧
      ((Subtype.val : S → X) '' U).Nonempty ∧ (Subtype.val : S → X) '' U ⊆ S :=
  ⟨hS.isOpenMap_subtype_val _ hUo, hUne.image _, Subtype.coe_image_subset S U⟩

/-- A subset `D` of `S` is a continuum in `S` iff its image is a continuum in `X`. -/
theorem isContinuum_image_val_iff {S : Set X} {D : Set S} :
    IsContinuum ((Subtype.val : S → X) '' D) ↔ IsContinuum D := by
  simp only [isContinuum_iff, IsConnected, image_nonempty,
    ← Topology.IsInducing.subtypeVal.isCompact_iff,
    Topology.IsInducing.subtypeVal.isPreconnected_image]

/-- A subset `K ⊆ S` is a continuum in `X` iff its preimage in `S` is a continuum in `S`. -/
theorem isContinuum_preimage_val_iff {S K : Set X} (hKS : K ⊆ S) :
    IsContinuum ((Subtype.val : S → X) ⁻¹' K) ↔ IsContinuum K := by
  rw [← isContinuum_image_val_iff, Subtype.image_preimage_coe, inter_eq_right.mpr hKS]

/-- Pushing forward a subset `D ⊆ S` to `X` preserves its number of connected components. -/
theorem enatCard_connectedComponents_image_val {S : Set X} (D : Set S) :
    ENat.card (ConnectedComponents ((Subtype.val : S → X) '' D)) =
      ENat.card (ConnectedComponents D) := by
  refine le_antisymm (enatCard_connectedComponents_image_le continuous_subtype_val.continuousOn) ?_
  let f : ((Subtype.val : S → X) '' D) → D := fun x ↦
    ⟨⟨x.1, by rcases x.2 with ⟨y, -, hy⟩; exact hy ▸ y.2⟩, by
      rcases x.2 with ⟨y, hyD, hyx⟩; have hEq : (⟨x.1, hyx ▸ y.2⟩ : S) = y := Subtype.ext hyx.symm
      rwa [hEq]⟩
  have hf_cont : Continuous f := (continuous_subtype_val.subtype_mk _).subtype_mk _
  refine ENat.card_le_card_of_injective
    (Function.injective_surjInv (f := hf_cont.connectedComponentsMap) fun c ↦ ?_)
  obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe c
  exact ⟨ConnectedComponents.mk ⟨y.1, ⟨y, hy, rfl⟩⟩, rfl⟩

/-- Pulling back `K ⊆ S` to `S` preserves its number of connected components. -/
theorem enatCard_connectedComponents_preimage_val {S K : Set X} (hKS : K ⊆ S) :
    ENat.card (ConnectedComponents ((Subtype.val : S → X) ⁻¹' K)) =
      ENat.card (ConnectedComponents K) := by
  rw [← enatCard_connectedComponents_image_val, Subtype.image_preimage_coe, inter_eq_right.mpr hKS]

/-- For an open subspace `S ⊆ X`, the interior in `S` pushes forward to the ambient interior. -/
theorem image_val_interior_eq {S : Set X} (hS : IsOpen S) (D : Set S) :
    (Subtype.val : S → X) '' interior D = interior ((Subtype.val : S → X) '' D) := by
  refine Subset.antisymm
    (interior_maximal (image_mono interior_subset) (hS.isOpenMap_subtype_val _ isOpen_interior))
    fun y hy ↦ ?_
  obtain ⟨x, -, rfl⟩ := interior_subset hy
  exact ⟨x, mem_interior.mpr ⟨Subtype.val ⁻¹' interior (Subtype.val '' D), fun z hz ↦
    Subtype.val_injective.mem_set_image.mp (interior_subset hz),
    isOpen_interior.preimage continuous_subtype_val, hy⟩, rfl⟩

/-- Pointwise interior transfer for an open subspace `S ⊆ X`. -/
theorem mem_interior_iff_val_mem_interior_image {S : Set X} (hS : IsOpen S) {D : Set S} {x : S} :
    x ∈ interior D ↔ (x : X) ∈ interior ((Subtype.val : S → X) '' D) := by
  rw [← image_val_interior_eq hS, Subtype.val_injective.mem_set_image]

/-- Preimage interior transfer for `K ⊆ S` inside an open subspace `S ⊆ X`. -/
theorem mem_interior_preimage_val_iff {S K : Set X} (hS : IsOpen S) (hKS : K ⊆ S) {x : S} :
    x ∈ interior ((Subtype.val : S → X) ⁻¹' K) ↔ (x : X) ∈ interior K := by
  rw [mem_interior_iff_val_mem_interior_image hS, Subtype.image_preimage_coe,
    inter_eq_right.mpr hKS]

/-- Ambient characterization of `IsDegQ1` on an open subspace `S ⊆ X`. -/
theorem isDegQ1_subtype_iff_of_isOpen {S : Set X} (hS : IsOpen S) :
    IsDegQ1 S n ↔ ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ S ∧ B.ncard ≤ n ∧
      ∀ x ∈ S, ∃ D : Set X, IsContinuum D ∧ D ⊆ S ∧ x ∈ interior D ∧ (B ∩ D).Nonempty := by
  rw [isDegQ1_iff]
  exact ⟨fun ⟨B, h1, h2, h3, hB⟩ ↦ ⟨Subtype.val '' B, h1.image _, h2.image _,
      Subtype.coe_image_subset S B, (Set.ncard_image_le h2).trans h3, fun x hxS ↦
        let ⟨D, hD, hx, hBD⟩ := hB ⟨x, hxS⟩
        ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD, Subtype.coe_image_subset S D,
          (mem_interior_iff_val_mem_interior_image hS).mp hx, val_img_inter hBD⟩⟩,
    fun ⟨B, h1, h2, hBS, h3, hB⟩ ↦ let ⟨p1, p2, p3⟩ := preimage_val_finite_ncard h1 h2 hBS h3
      ⟨Subtype.val ⁻¹' B, p1, p2, p3, fun x ↦ let ⟨D, hD, hDS, hx, hBD⟩ := hB x.1 x.2
        ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDS).mpr hD,
          (mem_interior_preimage_val_iff hS hDS).mpr hx, val_pre_inter hBS hBD⟩⟩⟩

/-- Ambient characterization of `IsDegQ2` on any subspace `S ⊆ X`. -/
theorem isDegQ2_subtype_iff {S : Set X} :
    IsDegQ2 S n ↔ ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ S ∧ B.ncard ≤ n ∧
      ∀ x ∈ S, ∃ D : Set X, IsContinuum D ∧ D ⊆ S ∧ x ∈ D ∧ (B ∩ D).Nonempty := by
  rw [isDegQ2_iff]
  exact ⟨fun ⟨B, h1, h2, h3, hB⟩ ↦ ⟨Subtype.val '' B, h1.image _, h2.image _,
      Subtype.coe_image_subset S B, (Set.ncard_image_le h2).trans h3, fun x hxS ↦
        let ⟨D, hD, hx, hBD⟩ := hB ⟨x, hxS⟩
        ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD, Subtype.coe_image_subset S D,
          ⟨⟨x, hxS⟩, hx, rfl⟩, val_img_inter hBD⟩⟩,
    fun ⟨B, h1, h2, hBS, h3, hB⟩ ↦ let ⟨p1, p2, p3⟩ := preimage_val_finite_ncard h1 h2 hBS h3
      ⟨Subtype.val ⁻¹' B, p1, p2, p3, fun x ↦ let ⟨D, hD, hDS, hx, hBD⟩ := hB x.1 x.2
        ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDS).mpr hD, hx,
          val_pre_inter hBS hBD⟩⟩⟩

/-- Ambient characterization of `IsDegQ3` on an open subspace `S ⊆ X`. -/
theorem isDegQ3_subtype_iff_of_isOpen {S : Set X} (hS : IsOpen S) :
    IsDegQ3 S n ↔ S.Nonempty ∧ ∀ x ∈ S, ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ S ∧
      B.ncard ≤ n ∧ x ∈ B ∧ ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ S →
        ∃ D : Set X, IsContinuum D ∧ D ⊆ S ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
  rw [isDegQ3_iff]
  exact ⟨fun ⟨hSne, hQ3⟩ ↦ ⟨nonempty_coe_sort.mp hSne, fun x hxS ↦
      let ⟨B, h1, h2, h3, hxB, hB⟩ := hQ3 ⟨x, hxS⟩
      ⟨Subtype.val '' B, h1.image _, h2.image _, Subtype.coe_image_subset S B,
        (Set.ncard_image_le h2).trans h3, ⟨⟨x, hxS⟩, hxB, rfl⟩, fun U hUo hUne hUS ↦
          let ⟨hPo, hPne⟩ := val_pre_open hUo hUne hUS
          let ⟨D, hD, hBD, hDU⟩ := hB (Subtype.val ⁻¹' U) hPo hPne
          ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD, Subtype.coe_image_subset S D,
            val_img_inter hBD, val_img_inter_pre hDU⟩⟩⟩,
    fun ⟨hSne, hQ3⟩ ↦ ⟨hSne.to_subtype, fun x ↦
      let ⟨B, h1, h2, hBS, h3, hxB, hB⟩ := hQ3 x.1 x.2
      let ⟨p1, p2, p3⟩ := preimage_val_finite_ncard h1 h2 hBS h3
      ⟨Subtype.val ⁻¹' B, p1, p2, p3, hxB, fun U hUo hUne ↦
        let ⟨hIo, hIne, hIS⟩ := val_img_open hS hUo hUne
        let ⟨D, hD, hDS, hBD, hDU⟩ := hB (Subtype.val '' U) hIo hIne hIS
        ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDS).mpr hD,
          val_pre_inter hBS hBD, val_pre_inter_img hDU⟩⟩⟩⟩

/-- Ambient characterization of `IsDegQo` on an open subspace `S ⊆ X`. -/
theorem isDegQo_subtype_iff_of_isOpen {S : Set X} (hS : IsOpen S) :
    IsDegQo S n ↔ ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ S ∧ B.ncard ≤ n ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ S →
        ∃ D : Set X, IsContinuum D ∧ D ⊆ S ∧
          (B ∩ interior D).Nonempty ∧ (interior D ∩ U).Nonempty := by
  rw [isDegQo_iff]
  exact ⟨fun ⟨B, h1, h2, h3, hB⟩ ↦ ⟨Subtype.val '' B, h1.image _, h2.image _,
      Subtype.coe_image_subset S B, (Set.ncard_image_le h2).trans h3, fun U hUo hUne hUS ↦
        let ⟨hPo, hPne⟩ := val_pre_open hUo hUne hUS
        let ⟨D, hD, hBD, hDU⟩ := hB (Subtype.val ⁻¹' U) hPo hPne
        ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD, Subtype.coe_image_subset S D,
          image_val_interior_eq hS D ▸ val_img_inter hBD,
          image_val_interior_eq hS D ▸ val_img_inter_pre hDU⟩⟩,
    fun ⟨B, h1, h2, hBS, h3, hB⟩ ↦ let ⟨p1, p2, p3⟩ := preimage_val_finite_ncard h1 h2 hBS h3
      ⟨Subtype.val ⁻¹' B, p1, p2, p3, fun U hUo hUne ↦
        let ⟨hIo, hIne, hIS⟩ := val_img_open hS hUo hUne
        let ⟨D, hD, hDS, ⟨b, hbB, hb_i⟩, ⟨_, hy_i, z, hzU, hzy⟩⟩ :=
          hB (Subtype.val '' U) hIo hIne hIS
        ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDS).mpr hD,
          ⟨⟨b, hBS hbB⟩, hbB, (mem_interior_preimage_val_iff hS hDS).mpr hb_i⟩,
          ⟨z, (mem_interior_preimage_val_iff hS hDS).mpr (hzy.symm ▸ hy_i), hzU⟩⟩⟩⟩

/-- Ambient characterization of `IsDegQ4` on an open subspace `S ⊆ X`. -/
theorem isDegQ4_subtype_iff_of_isOpen {S : Set X} (hS : IsOpen S) :
    IsDegQ4 S n ↔ ∃ B : Set X, B.Nonempty ∧ B.Finite ∧ B ⊆ S ∧ B.ncard ≤ n ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → U ⊆ S →
        ∃ D : Set X, IsContinuum D ∧ D ⊆ S ∧ (B ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
  rw [isDegQ4_iff]
  exact ⟨fun ⟨B, h1, h2, h3, hB⟩ ↦ ⟨Subtype.val '' B, h1.image _, h2.image _,
      Subtype.coe_image_subset S B, (Set.ncard_image_le h2).trans h3, fun U hUo hUne hUS ↦
        let ⟨hPo, hPne⟩ := val_pre_open hUo hUne hUS
        let ⟨D, hD, hBD, hDU⟩ := hB (Subtype.val ⁻¹' U) hPo hPne
        ⟨Subtype.val '' D, isContinuum_image_val_iff.mpr hD, Subtype.coe_image_subset S D,
          val_img_inter hBD, val_img_inter_pre hDU⟩⟩,
    fun ⟨B, h1, h2, hBS, h3, hB⟩ ↦ let ⟨p1, p2, p3⟩ := preimage_val_finite_ncard h1 h2 hBS h3
      ⟨Subtype.val ⁻¹' B, p1, p2, p3, fun U hUo hUne ↦
        let ⟨hIo, hIne, hIS⟩ := val_img_open hS hUo hUne
        let ⟨D, hD, hDS, hBD, hDU⟩ := hB (Subtype.val '' U) hIo hIne hIS
        ⟨Subtype.val ⁻¹' D, (isContinuum_preimage_val_iff hDS).mpr hD,
          val_pre_inter hBS hBD, val_pre_inter_img hDU⟩⟩⟩

/-- Ambient characterization of `IsDegQ5` on an open subspace `S ⊆ X`. -/
theorem isDegQ5_subtype_iff_of_isOpen {S : Set X} (hS : IsOpen S) :
    IsDegQ5 S n ↔ S.Nonempty ∧ ∀ 𝒰 : Set (Set X), 𝒰.Finite →
      (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty ∧ U ⊆ S) → ∃ D : Set X, D.Nonempty ∧ IsCompact D ∧ D ⊆ S ∧
        ENat.card (ConnectedComponents D) ≤ n ∧ ∀ U ∈ 𝒰, (D ∩ U).Nonempty := by
  rw [isDegQ5_iff]
  exact ⟨fun ⟨hSne, hQ5⟩ ↦ ⟨nonempty_coe_sort.mp hSne, fun 𝒰 h𝒰_fin h𝒰 ↦
      let ⟨D, h1, h2, h3, h4⟩ := hQ5 ((fun U ↦ (Subtype.val : S → X) ⁻¹' U) '' 𝒰) (h𝒰_fin.image _)
        (by rintro _ ⟨U, hU, rfl⟩; exact val_pre_open (h𝒰 U hU).1 (h𝒰 U hU).2.1 (h𝒰 U hU).2.2)
      ⟨Subtype.val '' D, h1.image _, Topology.IsInducing.subtypeVal.isCompact_iff.mp h2,
        Subtype.coe_image_subset S D, (enatCard_connectedComponents_image_val D).trans_le h3,
        fun U hU ↦ val_img_inter_pre (h4 (Subtype.val ⁻¹' U) ⟨U, hU, rfl⟩)⟩⟩,
    fun ⟨hSne, hQ5⟩ ↦ ⟨hSne.to_subtype, fun 𝒰 h𝒰_fin h𝒰 ↦
      let ⟨D, h1, h2, hDS, h3, h4⟩ := hQ5 ((fun U ↦ (Subtype.val : S → X) '' U) '' 𝒰)
        (h𝒰_fin.image _) (by rintro _ ⟨U, hU, rfl⟩; exact val_img_open hS (h𝒰 U hU).1 (h𝒰 U hU).2)
      ⟨Subtype.val ⁻¹' D, let ⟨d, hdD⟩ := h1; ⟨⟨d, hDS hdD⟩, hdD⟩,
        (isCompact_preimage_val_iff hDS).mpr h2,
        (enatCard_connectedComponents_preimage_val hDS).trans_le h3,
        fun U hU ↦ val_pre_inter_img (h4 (Subtype.val '' U) ⟨U, hU, rfl⟩)⟩⟩⟩

/-- Ambient characterization of `IsDegQ6` on an open subspace `S ⊆ X`. -/
theorem isDegQ6_subtype_iff_of_isOpen {S : Set X} (hS : IsOpen S) :
    IsDegQ6 S n ↔ S.Nonempty ∧ ∀ U : Fin (n + 1) → Set X,
      (∀ i, IsOpen (U i) ∧ (U i).Nonempty ∧ U i ⊆ S) → ∃ D : Set X, D.Nonempty ∧ IsCompact D ∧
        D ⊆ S ∧ ENat.card (ConnectedComponents D) ≤ n ∧ ∀ i, (D ∩ U i).Nonempty := by
  rw [isDegQ6_iff]
  exact ⟨fun ⟨hSne, hQ6⟩ ↦ ⟨nonempty_coe_sort.mp hSne, fun U hU ↦
      let ⟨D, h1, h2, h3, h4⟩ := hQ6 (fun i ↦ (Subtype.val : S → X) ⁻¹' U i)
        fun i ↦ val_pre_open (hU i).1 (hU i).2.1 (hU i).2.2
      ⟨Subtype.val '' D, h1.image _, Topology.IsInducing.subtypeVal.isCompact_iff.mp h2,
        Subtype.coe_image_subset S D, (enatCard_connectedComponents_image_val D).trans_le h3,
        fun i ↦ val_img_inter_pre (h4 i)⟩⟩,
    fun ⟨hSne, hQ6⟩ ↦ ⟨hSne.to_subtype, fun U hU ↦
      let ⟨D, h1, h2, hDS, h3, h4⟩ := hQ6 (fun i ↦ (Subtype.val : S → X) '' U i)
        fun i ↦ val_img_open hS (hU i).1 (hU i).2
      ⟨Subtype.val ⁻¹' D, let ⟨d, hdD⟩ := h1; ⟨⟨d, hDS hdD⟩, hdD⟩,
        (isCompact_preimage_val_iff hDS).mpr h2,
        (enatCard_connectedComponents_preimage_val hDS).trans_le h3,
        fun i ↦ val_pre_inter_img (h4 i)⟩⟩⟩

/-- Ambient characterization of `IsDegQ7` on any subspace `S ⊆ X`. -/
theorem isDegQ7_subtype_iff {S : Set X} :
    IsDegQ7 S n ↔ S.Nonempty ∧ ENat.card (ConnectedComponents S) ≤ n := by
  rw [isDegQ7_iff, nonempty_coe_sort]
end OpenSubspaceBridge

/-! ### Part 2: Indecomposability vs Decomposability and `unitInterval` Witnesses -/

section DecomposabilityAndWitnesses
variable {X : Type*} [TopologicalSpace X]

/-- Every decomposable space is nontrivial. -/
lemma IsDecomposableSpace.nontrivial (h : IsDecomposableSpace X) : Nontrivial X := by
  obtain ⟨A, B, hA, -, hA_ne, hB_ne, hAB⟩ := isDecomposableSpace_iff.mp h
  obtain ⟨a, ha⟩ := hA.nonempty
  obtain ⟨b, hbB⟩ := nonempty_compl.mpr hB_ne
  have hbA : b ∈ A := (hAB.symm ▸ mem_univ b).resolve_right hbB
  obtain ⟨c, hcA⟩ := nonempty_compl.mpr hA_ne
  exact ⟨⟨a, c, fun hac ↦ hcA (hac ▸ ha)⟩⟩

private lemma isContinuum_union_clopen_compl_interior [CompactSpace X] [ConnectedSpace X]
    [T2Space X] {K : Set X} (hK : IsContinuum K) (hU_ne : (interior K).Nonempty)
    {S : Set ↥((interior K)ᶜ)} (hS : IsClopen S) :
    IsContinuum (K ∪ (Subtype.val : ↥((interior K)ᶜ) → X) '' S) := by
  let E : Set X := (Subtype.val : ↥((interior K)ᶜ) → X) '' S
  have hUc : IsClosed ((interior K)ᶜ) := isOpen_interior.isClosed_compl
  have hEc : IsClosed E := hUc.isClosedEmbedding_subtypeVal.isClosedMap _ hS.isClosed
  refine ⟨hK.nonempty.mono subset_union_left, hK.isCompact.union hEc.isCompact,
    hK.nonempty.mono subset_union_left, fun O₁ O₂ hO₁ hO₂ hcov h₁ h₂ ↦ by_contra fun h_empty ↦ ?_⟩
  have hdisjO : (K ∪ E) ∩ (O₁ ∩ O₂) = ∅ := not_nonempty_iff_eq_empty.mp h_empty
  have haux : ∀ (P Q : Set X), IsOpen P → IsOpen Q → K ⊆ P → K ∪ E ⊆ P ∪ Q →
      (K ∪ E) ∩ (P ∩ Q) = ∅ → ((K ∪ E) ∩ Q).Nonempty → False := by
    intro P Q hP hQ hKP hcov' hdisj' ⟨z, hzKE, hzQ⟩
    obtain ⟨z', hz'S, rfl⟩ := hzKE.resolve_left fun hzK ↦
      Set.eq_empty_iff_forall_notMem.mp hdisj' z ⟨Or.inl hzK, hKP hzK, hzQ⟩
    have hcomp_sub : connectedComponentIn (interior K)ᶜ z'.1 ⊆ E := fun w hw ↦ by
      rw [connectedComponentIn_eq_image z'.2] at hw; obtain ⟨w', hw', rfl⟩ := hw
      exact ⟨w', isPreconnected_connectedComponent.subset_left_of_subset_union hS.isOpen
        hS.compl.isOpen disjoint_compl_right (fun _ _ ↦ em _)
        ⟨z', mem_connectedComponent, hz'S⟩ hw', rfl⟩
    have hcomp_disj : connectedComponentIn (interior K)ᶜ z'.1 ∩ (P ∩ Q) = ∅ :=
      eq_empty_of_subset (inter_subset_inter_left _ (hcomp_sub.trans subset_union_right)) hdisj'
    have hcomp_Q : connectedComponentIn (interior K)ᶜ z'.1 ⊆ Q :=
      (isPreconnected_iff_subset_of_disjoint.mp isPreconnected_connectedComponentIn P Q hP hQ
        (hcomp_sub.trans (subset_union_right.trans hcov')) hcomp_disj).resolve_left fun hP' ↦
        Set.eq_empty_iff_forall_notMem.mp hcomp_disj z'.1
          ⟨mem_connectedComponentIn z'.2, hP' (mem_connectedComponentIn z'.2), hzQ⟩
    obtain ⟨w, hw_comp, hw_fr⟩ := exists_mem_connectedComponentIn_inter_frontier hUc
      (fun h ↦ let ⟨u, hu⟩ := hU_ne; (Set.ext_iff.mp h u).mpr (mem_univ u) hu) z'.2
    rw [frontier_compl] at hw_fr
    have hwK : w ∈ K :=
      hK.isClosed.closure_subset_iff.mpr interior_subset (frontier_subset_closure hw_fr)
    exact Set.eq_empty_iff_forall_notMem.mp hdisj' w ⟨Or.inl hwK, hKP hwK, hcomp_Q hw_comp⟩
  rcases isPreconnected_iff_subset_of_disjoint.mp hK.isPreconnected O₁ O₂ hO₁ hO₂
      (subset_union_left.trans hcov)
      (eq_empty_of_subset (inter_subset_inter_left _ subset_union_left) hdisjO) with hKO₁ | hKO₂
  · exact haux O₁ O₂ hO₁ hO₂ hKO₁ hcov hdisjO h₂
  · exact haux O₂ O₁ hO₂ hO₁ hKO₂ (union_comm O₁ O₂ ▸ hcov) (inter_comm O₁ O₂ ▸ hdisjO) h₁

/-- A compact connected Hausdorff space is indecomposable if and only if it is not decomposable. -/
theorem isIndecomposableSpace_iff_not_isDecomposableSpace [CompactSpace X] [ConnectedSpace X]
    [T2Space X] : IsIndecomposableSpace X ↔ ¬ IsDecomposableSpace X := by
  rw [isIndecomposableSpace_iff, isDecomposableSpace_iff]
  refine ⟨fun ⟨_, _, hind⟩ ⟨A, B, hA, hB, hA_ne, hB_ne, hAB⟩ ↦ ?_, fun hnot ↦
    ⟨inferInstance, inferInstance, fun K hK hK_ne ↦ by_contra fun hint_ne ↦ hnot ?_⟩⟩
  · obtain ⟨x, hxB⟩ := nonempty_compl.mpr hB_ne
    have hx_int : x ∈ interior A := interior_maximal
      (fun y hyB ↦ (hAB.symm ▸ mem_univ y).resolve_right hyB) hB.isClosed.isOpen_compl hxB
    rw [hind A hA hA_ne] at hx_int; exact hx_int
  · obtain ⟨u, hu_int⟩ := nonempty_iff_ne_empty.mpr hint_ne
    obtain ⟨x₀, hx₀K⟩ := nonempty_compl.mpr hK_ne
    have hUc : IsClosed ((interior K)ᶜ) := isOpen_interior.isClosed_compl
    have hx₀Uc : x₀ ∈ (interior K)ᶜ := fun h ↦ hx₀K (interior_subset h)
    have hCc : IsClosed (connectedComponentIn ((interior K)ᶜ) x₀) := by
      rw [connectedComponentIn_eq_image hx₀Uc]
      exact hUc.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
    by_cases hCK : connectedComponentIn ((interior K)ᶜ) x₀ ∪ K = univ
    · exact ⟨K, connectedComponentIn ((interior K)ᶜ) x₀, hK,
        ⟨⟨x₀, mem_connectedComponentIn hx₀Uc⟩, hCc.isCompact,
          isConnected_connectedComponentIn_iff.mpr hx₀Uc⟩, hK_ne,
        fun hC_u ↦ (connectedComponentIn_subset (interior K)ᶜ x₀) (hC_u.symm ▸ mem_univ u) hu_int,
        union_comm _ K ▸ hCK⟩
    · obtain ⟨y, hyCK⟩ := nonempty_compl.mpr hCK
      have hyUc : y ∈ (interior K)ᶜ := fun h ↦ hyCK (Or.inr (interior_subset h))
      have : CompactSpace ↥((interior K)ᶜ) := isCompact_iff_compactSpace.mp hUc.isCompact
      have hcomp_ne : connectedComponent (⟨x₀, hx₀Uc⟩ : ↥((interior K)ᶜ)) ≠
          connectedComponent (⟨y, hyUc⟩ : ↥((interior K)ᶜ)) := fun hEq ↦ hyCK <| Or.inl <| by
        rw [connectedComponentIn_eq_image hx₀Uc]
        exact ⟨⟨y, hyUc⟩, hEq ▸ mem_connectedComponent, rfl⟩
      obtain ⟨A₀, B₀, hA₀, hB₀, hdisj, hunion, hx₀A₀, hyB₀⟩ :=
        exists_isClopen_bipartition_of_connectedComponent_ne hcomp_ne
      refine ⟨K ∪ Subtype.val '' A₀, K ∪ Subtype.val '' B₀,
        isContinuum_union_clopen_compl_interior hK ⟨u, hu_int⟩ hA₀,
        isContinuum_union_clopen_compl_interior hK ⟨u, hu_int⟩ hB₀, ?_, ?_, ?_⟩
      · intro hEq
        refine (hEq ▸ mem_univ y).elim (fun hy ↦ hyCK (Or.inr hy)) fun ⟨z, hzA₀, hzy⟩ ↦ ?_
        have hz_eq : z = ⟨y, hyUc⟩ := Subtype.ext hzy
        exact disjoint_left.mp hdisj hzA₀ (hz_eq ▸ hyB₀ mem_connectedComponent)
      · intro hEq
        refine (hEq ▸ mem_univ x₀).elim hx₀K fun ⟨z, hzB₀, hzx₀⟩ ↦ ?_
        have hz_eq : z = ⟨x₀, hx₀Uc⟩ := Subtype.ext hzx₀
        exact disjoint_left.mp hdisj (hx₀A₀ mem_connectedComponent) (hz_eq ▸ hzB₀)
      · refine eq_univ_of_forall fun z ↦ ?_
        by_cases hz : z ∈ interior K
        · exact Or.inl (Or.inl (interior_subset hz))
        · exact ((Set.ext_iff.mp hunion ⟨z, hz⟩).mpr (mem_univ _)).imp
            (fun hzA ↦ Or.inr ⟨⟨z, hz⟩, hzA, rfl⟩) (fun hzB ↦ Or.inr ⟨⟨z, hz⟩, hzB, rfl⟩)

private lemma isContinuum_Icc_unitInterval {a b : unitInterval} (h : a ≤ b) :
    IsContinuum (Icc a b) := ⟨nonempty_Icc.mpr h, isCompact_Icc, isConnected_Icc h⟩

/-- In any nontrivial connected $T_1$ space, every singleton belongs to `meagerCompacts X`. -/
theorem singleton_mem_meagerCompacts [ConnectedSpace X] [T1Space X] [Nontrivial X] (x : X) :
    ({x} : NonemptyCompacts X) ∈ meagerCompacts X := by
  rw [mem_meagerCompacts_iff, eq_empty_iff_forall_notMem]
  intro y hy; obtain rfl : y = x := interior_subset hy
  have hopen : IsOpen ({y} : Set X) :=
    interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset (singleton_subset_iff.mpr hy))
  have huniv : ({y} : Set X) = univ := IsClopen.eq_univ ⟨isClosed_singleton, hopen⟩ ⟨y, rfl⟩
  obtain ⟨a, b, hab⟩ := exists_pair_ne X
  exact hab ((mem_singleton_iff.mp (huniv ▸ mem_univ a)).trans
    (mem_singleton_iff.mp (huniv ▸ mem_univ b)).symm)

/-- Positive witness: `{0}` lies in `meagerCompacts unitInterval`. -/
theorem zero_mem_meagerCompacts_unitInterval :
    ({(0 : unitInterval)} : NonemptyCompacts unitInterval) ∈ meagerCompacts unitInterval :=
  singleton_mem_meagerCompacts 0

/-- Negative witness: `⊤` does not lie in `meagerCompacts unitInterval`. -/
theorem top_notMem_meagerCompacts_unitInterval :
    (⊤ : NonemptyCompacts unitInterval) ∉ meagerCompacts unitInterval := by
  simp [NonemptyCompacts.coe_top]

/-- Positive witness: `⊤` lies in `compactsLeComponents unitInterval 1`. -/
theorem top_mem_compactsLeComponents_unitInterval :
    (⊤ : NonemptyCompacts unitInterval) ∈ compactsLeComponents unitInterval 1 := by
  rw [← subcontinuaHyperspace_eq_compactsLeComponents_one, mem_subcontinuaHyperspace_iff,
    NonemptyCompacts.coe_top]
  exact isConnected_univ

/-- Positive nontrivial witness: `{0}` lies in `ccHyperspace unitInterval 1`. -/
theorem zero_mem_ccHyperspace_one_unitInterval :
    ({(0 : unitInterval)} : NonemptyCompacts unitInterval) ∈ ccHyperspace unitInterval 1 := by
  refine mem_ccHyperspace_iff.mpr
    (Or.inr ((isDegQ1_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl).mpr ?_))
  refine ⟨{1}, singleton_nonempty 1, finite_singleton 1,
    singleton_subset_iff.mpr one_ne_zero, (ncard_singleton 1).le, fun x hx0 ↦ ?_⟩
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_le_of_ne x.2.1 (Ne.symm fun h ↦ hx0 (Subtype.ext h))
  let y : unitInterval := ⟨(x : ℝ) / 2, by linarith, by linarith [x.2.2]⟩
  have hy_pos : (0 : unitInterval) < y := show (0 : ℝ) < (x : ℝ) / 2 by linarith
  refine ⟨Icc y 1, isContinuum_Icc_unitInterval unitInterval.le_one',
    fun t ht h0 ↦ hy_pos.not_ge (h0 ▸ ht.1),
    mem_interior.mpr ⟨Ioi y, fun t ht ↦ ⟨le_of_lt ht, unitInterval.le_one'⟩, isOpen_Ioi,
      show (x : ℝ) / 2 < (x : ℝ) by linarith⟩, ⟨1, rfl, unitInterval.le_one', le_rfl⟩⟩

/-- Negative witness: `{1/2}` does not lie in `ncHyperspace unitInterval 1`. -/
theorem half_notMem_ncHyperspace_one_unitInterval :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ({half} : NonemptyCompacts unitInterval) ∉ ncHyperspace unitInterval 1 := by
  intro half hmem
  have hcut : (univ : Set unitInterval).IsCutPoint half :=
    (Set.isCutPoint_univ_unitInterval_iff half).mpr
      ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩
  rw [mem_ncHyperspace_iff, Nat.cast_one, enatCard_connectedComponents_le_one_iff_isPreconnected]
    at hmem
  exact hcut.2.2 (by simpa [compl_eq_univ_sdiff] using hmem)

/-- Positive witness: `unitInterval` is mutually aposyndetic (and hence aposyndetic). -/
theorem isMutuallyAposyndetic_unitInterval : IsMutuallyAposyndetic unitInterval := by
  have hlt : ∀ p q : unitInterval, p < q → ∃ A B : Set unitInterval,
      IsContinuum A ∧ IsContinuum B ∧ p ∈ interior A ∧ q ∈ interior B ∧ Disjoint A B := by
    intro p q hpq; have hpq' : (p : ℝ) < (q : ℝ) := hpq
    let m₁ : unitInterval := ⟨(2 * (p : ℝ) + (q : ℝ)) / 3,
      by linarith [p.2.1, q.2.1], by linarith [p.2.2, q.2.2]⟩
    let m₂ : unitInterval := ⟨((p : ℝ) + 2 * (q : ℝ)) / 3,
      by linarith [p.2.1, q.2.1], by linarith [p.2.2, q.2.2]⟩
    refine ⟨Icc 0 m₁, Icc m₂ 1, isContinuum_Icc_unitInterval unitInterval.nonneg',
      isContinuum_Icc_unitInterval unitInterval.le_one',
      mem_interior.mpr ⟨Iio m₁, fun t ht ↦ ⟨unitInterval.nonneg', le_of_lt ht⟩, isOpen_Iio,
        show (p : ℝ) < (2 * (p : ℝ) + (q : ℝ)) / 3 by linarith⟩,
      mem_interior.mpr ⟨Ioi m₂, fun t ht ↦ ⟨le_of_lt ht, unitInterval.le_one'⟩, isOpen_Ioi,
        show ((p : ℝ) + 2 * (q : ℝ)) / 3 < (q : ℝ) by linarith⟩,
      disjoint_left.mpr fun t ht₁ ht₂ ↦
        (show (2 * (p : ℝ) + (q : ℝ)) / 3 < ((p : ℝ) + 2 * (q : ℝ)) / 3 by linarith).not_ge
          (ht₂.1.trans ht₁.2)⟩
  rw [isMutuallyAposyndetic_iff]
  intro p q hpq
  exact (lt_or_gt_of_ne hpq).elim (hlt p q) fun h ↦
    let ⟨B, A, hB, hA, hqB, hpA, hBA⟩ := hlt q p h; ⟨A, B, hA, hB, hpA, hqB, hBA.symm⟩

/-- Positive witness: `unitInterval` is aposyndetic. -/
theorem isAposyndetic_unitInterval : IsAposyndetic unitInterval :=
  isMutuallyAposyndetic_unitInterval.isAposyndetic

/-- Positive witness: `unitInterval` is irreducible between `0` and `1`. -/
theorem isIrreducibleBetween_unitInterval : IsIrreducibleBetween unitInterval 0 1 :=
  isIrreducibleBetween_iff.mpr fun _ hK h0 h1 ↦ eq_univ_of_forall fun _ ↦
    hK.isPreconnected.ordConnected.out h0 h1 ⟨unitInterval.nonneg', unitInterval.le_one'⟩

/-- Positive witness: `unitInterval` is an irreducible continuum. -/
theorem isIrreducibleContinuum_unitInterval : IsIrreducibleContinuum unitInterval :=
  isIrreducibleContinuum_iff.mpr ⟨0, 1, isIrreducibleBetween_unitInterval⟩

/-- Positive witness: `unitInterval` is continuumwise connected. -/
theorem isContinuumwiseConnected_unitInterval : IsContinuumwiseConnected unitInterval :=
  isContinuumwiseConnected_iff.mpr fun x y ↦ ⟨univ, isContinuum_univ, mem_univ x, mem_univ y⟩

/-- Positive witness: `unitInterval` is decomposable (and hence not indecomposable). -/
theorem isDecomposableSpace_unitInterval : IsDecomposableSpace unitInterval := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rw [isDecomposableSpace_iff]
  refine ⟨Icc 0 half, Icc half 1, isContinuum_Icc_unitInterval unitInterval.nonneg',
    isContinuum_Icc_unitInterval unitInterval.le_one',
    fun h ↦ by have : (1 : ℝ) ≤ 1 / 2 := (h ▸ mem_univ (1 : unitInterval)).2; norm_num at this,
    fun h ↦ by have : (1 / 2 : ℝ) ≤ 0 := (h ▸ mem_univ (0 : unitInterval)).1; norm_num at this,
    eq_univ_of_forall fun t ↦ (le_total t half).imp
      (fun h ↦ ⟨unitInterval.nonneg', h⟩) (fun h ↦ ⟨h, unitInterval.le_one'⟩)⟩
end DecomposabilityAndWitnesses

end Papers.arxiv_2403_15595
