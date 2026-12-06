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

public import PaperLib.Topology.Connected.Continuum
public import Papers.arxiv_2403_15595.SubspaceDegrees

/-!
# Preservation of Non-$n$-Cut Hyperspaces Under Continuous, Open, and Monotone Maps

Formalizes preservation of non-$n$-cut hyperspaces under continuous, open, and monotone
surjections from `arXiv:2403.15595v1` (Mauricio Chacón-Tirado and César Piceno,
"Connectivity degrees of complements of closed sets in continua"), working under the standard Lean
axioms.

## Main declarations

- **Compact preimages**: `preimageNonemptyCompacts`, `coe_preimageNonemptyCompacts`,
  `preimageNonemptyCompacts_eq_univ_iff`, `image_coe_compl_preimageNonemptyCompacts`.
- **Quasi-openness & continuous surjections**: `casiApertura`, `ontomap_cc`, `ontomap_nwc`,
  `ontomap_nb`, `ontomap_nbStar`, `ontomap_shore`, `ontomap_nsc`, `ontomap_nc`,
  `ontomapimplication`, and `weaker` (open continuous surjections and `nboHyperspace`).
- **Monotone & monotone open surjections**: `mono_cc`, `mono_nwc`, `mono_nc`, `mono`,
  `monopen_nb`, `monopen_nbo`, `monopen_nbStar`, `monopen_shore`, `monopen_nsc`, and `monopen`.

## Source correspondence

- `arXiv:2403.15595v1`: Lemma 4.1, Propositions 4.2, 4.4, 4.5, and Proposition 4.7.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace

/-! ### Part 1: Compact Preimages Under Continuous Surjections -/

section PreimageNonemptyCompacts

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]

/-- Preimage of a nonempty compact subset under a continuous surjection from a compact space to a
Hausdorff space. -/
def preimageNonemptyCompacts {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    (A : NonemptyCompacts Y) : NonemptyCompacts X where
  carrier := f ⁻¹' (A : Set Y)
  isCompact' := (A.isCompact.isClosed.preimage hf).isCompact
  nonempty' := A.nonempty.preimage hsurj

@[simp, grind =] lemma coe_preimageNonemptyCompacts {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) (A : NonemptyCompacts Y) :
    (preimageNonemptyCompacts hf hsurj A : Set X) = f ⁻¹' (A : Set Y) := by rfl

/-- The preimage of a nonempty compact set under a continuous surjection is all of `X` iff the set
itself is all of `Y`. -/
lemma preimageNonemptyCompacts_eq_univ_iff {f : X → Y} {hf : Continuous f}
    {hsurj : Surjective f} {A : NonemptyCompacts Y} :
    (preimageNonemptyCompacts hf hsurj A : Set X) = univ ↔ (A : Set Y) = univ := by
  rw [coe_preimageNonemptyCompacts, Set.preimage_eq_univ_iff, hsurj.range_eq, univ_subset_iff]

/-- The image of the complement of `preimageNonemptyCompacts hf hsurj A` equals the complement of
`A`. -/
lemma image_coe_compl_preimageNonemptyCompacts {f : X → Y} {hf : Continuous f}
    {hsurj : Surjective f} {A : NonemptyCompacts Y} :
    f '' (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ = (A : Set Y)ᶜ := by
  rw [coe_preimageNonemptyCompacts, ← preimage_compl, hsurj.image_preimage]

private lemma compl_coe_preimageNonemptyCompacts {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) (A : NonemptyCompacts Y) :
    (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ = f ⁻¹' (A : Set Y)ᶜ := by
  rw [coe_preimageNonemptyCompacts, preimage_compl]

private lemma isOpen_compl_coe_preimageNonemptyCompacts {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) (A : NonemptyCompacts Y) :
    IsOpen (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ := by
  rw [compl_coe_preimageNonemptyCompacts]; exact A.isCompact.isClosed.isOpen_compl.preimage hf

private lemma image_subset_compl_of_subset {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {S : Set X}
    (hS : S ⊆ (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ) : f '' S ⊆ (A : Set Y)ᶜ := by
  rw [compl_coe_preimageNonemptyCompacts] at hS; exact image_subset_iff.mpr hS

private lemma preimage_subset_compl_of_subset {f : X → Y} (hf : Continuous f)
    (hsurj : Surjective f) {A : NonemptyCompacts Y} {U : Set Y} (hU : U ⊆ (A : Set Y)ᶜ) :
    f ⁻¹' U ⊆ (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ := by
  rw [compl_coe_preimageNonemptyCompacts]; exact preimage_mono hU

private lemma compl_nonempty_of_preimage {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} (h : (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ.Nonempty) :
    ((A : Set Y)ᶜ).Nonempty := by
  rw [← image_coe_compl_preimageNonemptyCompacts (hf := hf) (hsurj := hsurj)]; exact h.image f

private lemma preimage_compl_nonempty {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} (h : ((A : Set Y)ᶜ).Nonempty) :
    (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ.Nonempty := by
  rw [compl_coe_preimageNonemptyCompacts]; exact h.preimage hsurj

private lemma preimage_open_compl {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {U : Set Y} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hUS : U ⊆ (A : Set Y)ᶜ) :
    IsOpen (f ⁻¹' U) ∧ (f ⁻¹' U).Nonempty ∧
      f ⁻¹' U ⊆ (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ :=
  ⟨hUo.preimage hf, hUne.preimage hsurj, preimage_subset_compl_of_subset hf hsurj hUS⟩

private lemma open_image_compl {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    (hopen : IsOpenMap f) {A : NonemptyCompacts Y} {V : Set X} (hVo : IsOpen V)
    (hVne : V.Nonempty) (hVS : V ⊆ (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ) :
    IsOpen (f '' V) ∧ (f '' V).Nonempty ∧ f '' V ⊆ (A : Set Y)ᶜ :=
  ⟨hopen V hVo, hVne.image f, image_subset_compl_of_subset hf hsurj hVS⟩

end PreimageNonemptyCompacts

section MapHelpers

private lemma image_inter_image_nonempty {α β : Type*} {f : α → β} {B D : Set α}
    (h : (B ∩ D).Nonempty) : (f '' B ∩ f '' D).Nonempty :=
  let ⟨b, hbB, hbD⟩ := h; ⟨f b, ⟨b, hbB, rfl⟩, ⟨b, hbD, rfl⟩⟩

private lemma image_inter_of_inter_preimage {α β : Type*} {f : α → β} {D : Set α} {U : Set β}
    (h : (D ∩ f ⁻¹' U).Nonempty) : (f '' D ∩ U).Nonempty :=
  let ⟨u, huD, huU⟩ := h; ⟨f u, ⟨u, huD, rfl⟩, huU⟩

private lemma preimage_inter_of_inter_image {α β : Type*} {f : α → β} {D : Set β} {V : Set α}
    (h : (D ∩ f '' V).Nonempty) : (f ⁻¹' D ∩ V).Nonempty := by
  obtain ⟨_, hyD, v, hvV, rfl⟩ := h; exact ⟨v, hyD, hvV⟩

private lemma preimage_inter_of_surjInv {α β : Type*} {f : α → β} (hsurj : Surjective f)
    {B D : Set β} (h : (B ∩ D).Nonempty) : (Function.surjInv hsurj '' B ∩ f ⁻¹' D).Nonempty :=
  let ⟨b, hbB, hbD⟩ := h
  ⟨Function.surjInv hsurj b, ⟨b, hbB, rfl⟩,
    by rw [mem_preimage, Function.surjInv_eq hsurj]; exact hbD⟩

private lemma enatCard_connectedComponents_eq_of_eq {Z : Type*} [TopologicalSpace Z]
    {s t : Set Z} (hst : s = t) :
    ENat.card (ConnectedComponents s) = ENat.card (ConnectedComponents t) := by subst hst; rfl

end MapHelpers

/-! ### Part 2: Quasi-Openness, Onto Maps, and Open Maps -/

section ContinuousAndOpenMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]

/-- If `f : X → Y` is a continuous surjection from a compact space to a Hausdorff space and
`f ⁻¹' {y} ⊆ interior D`, then `y ∈ interior (f '' D)`. -/
lemma casiApertura {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {y : Y} {D : Set X} (hsub : f ⁻¹' {y} ⊆ interior D) : y ∈ interior (f '' D) := by
  refine mem_interior.mpr ⟨(f '' (interior D)ᶜ)ᶜ, fun z hz ↦ ?_,
    (hf.isClosedMap _ isOpen_interior.isClosed_compl).isOpen_compl, ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj z
    exact ⟨x, interior_subset (by_contra fun hx ↦ hz ⟨x, hx, rfl⟩), rfl⟩
  · rintro ⟨x, hx, hfx⟩; exact hx (hsub hfx)

private lemma push_finite_witness {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} {B : Set X} (hBne : B.Nonempty) (hBfin : B.Finite)
    (hBS : B ⊆ (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ) (hBcard : B.ncard ≤ n) :
    (f '' B).Nonempty ∧ (f '' B).Finite ∧ f '' B ⊆ (A : Set Y)ᶜ ∧ (f '' B).ncard ≤ n :=
  ⟨hBne.image f, hBfin.image f, image_subset_compl_of_subset hf hsurj hBS,
    (Set.ncard_image_le hBfin).trans hBcard⟩

/-- Forward preservation of `ccHyperspace` under continuous surjections. -/
theorem ontomap_cc {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ ccHyperspace X n → A ∈ ccHyperspace Y n := fun h ↦ by
  refine mem_ccHyperspace_iff.mpr
    ((mem_ccHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQ1 ↦ ?_)
  rw [isDegQ1_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)] at hQ1
  rw [isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl]
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQ1
  obtain ⟨h1, h2, h3, h4⟩ := push_finite_witness hf hsurj hBne hBfin hBS hBcard
  refine ⟨f '' B, h1, h2, h3, h4, fun y hy ↦ ?_⟩
  choose! D hD_cont hD_sub hx_int hD_hit using fun x (hfx : f x = y) ↦
    hB x (by rw [compl_coe_preimageNonemptyCompacts, mem_preimage, hfx]; exact hy)
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ :=
    (isClosed_singleton.preimage hf).isCompact.elim_finite_subcover_image
      (fun x _ ↦ isOpen_interior) fun x hx ↦ mem_iUnion₂_of_mem hx (hx_int x hx)
  obtain ⟨x₀, hx₀⟩ := hsurj y
  obtain ⟨x₁, hx₁t, _⟩ := mem_iUnion₂.mp (ht_cov hx₀)
  let K : Set X := ⋃ x ∈ t, D x
  have hy_mem : y ∈ f '' K :=
    ⟨x₁, mem_biUnion hx₁t (interior_subset (hx_int x₁ (ht_sub hx₁t))), ht_sub hx₁t⟩
  have hfK_pre : IsPreconnected (f '' K) := by
    rw [image_iUnion₂, ← sUnion_image]
    refine isPreconnected_sUnion y _ ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩; exact ⟨x, interior_subset (hx_int x (ht_sub hx)), ht_sub hx⟩
    · rintro _ ⟨x, hx, rfl⟩; exact ((hD_cont x (ht_sub hx)).image hf.continuousOn).isPreconnected
  obtain ⟨b, hbB, hbD⟩ := hD_hit x₁ (ht_sub hx₁t)
  exact ⟨f '' K, ⟨⟨y, hy_mem⟩,
      (ht_fin.isCompact_biUnion fun x hx ↦ (hD_cont x (ht_sub hx)).isCompact).image hf,
      ⟨y, hy_mem⟩, hfK_pre⟩,
    image_subset_compl_of_subset hf hsurj (iUnion₂_subset fun x hx ↦ hD_sub x (ht_sub hx)),
    casiApertura hf hsurj
      (ht_cov.trans <| iUnion₂_subset fun x hx ↦ interior_mono (subset_biUnion_of_mem hx)),
    ⟨f b, ⟨b, hbB, rfl⟩, ⟨b, mem_biUnion hx₁t hbD, rfl⟩⟩⟩

/-- Forward preservation of `nwcHyperspace` under continuous surjections. -/
theorem ontomap_nwc {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ nwcHyperspace X n → A ∈ nwcHyperspace Y n := fun h ↦ by
  refine mem_nwcHyperspace_iff.mpr
    ((mem_nwcHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQ2 ↦ ?_)
  rw [isDegQ2_subtype_iff] at hQ2 ⊢
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQ2
  obtain ⟨h1, h2, h3, h4⟩ := push_finite_witness hf hsurj hBne hBfin hBS hBcard
  refine ⟨f '' B, h1, h2, h3, h4, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨D, hD, hDS, hxD, hBD⟩ := hB x (by rw [compl_coe_preimageNonemptyCompacts]; exact hy)
  exact ⟨f '' D, hD.image hf.continuousOn, image_subset_compl_of_subset hf hsurj hDS,
    ⟨x, hxD, rfl⟩, image_inter_image_nonempty hBD⟩

/-- Forward preservation of `nbHyperspace` under continuous surjections. -/
theorem ontomap_nb {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ nbHyperspace X n → A ∈ nbHyperspace Y n := fun h ↦ by
  refine mem_nbHyperspace_iff.mpr
    ((mem_nbHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQ3 ↦ ?_)
  rw [isDegQ3_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)] at hQ3
  rw [isDegQ3_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl]
  obtain ⟨hSne, hQ3⟩ := hQ3
  refine ⟨compl_nonempty_of_preimage hf hsurj hSne, fun y hy ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hxB, hB⟩ :=
    hQ3 x (by rw [compl_coe_preimageNonemptyCompacts]; exact hy)
  obtain ⟨h1, h2, h3, h4⟩ := push_finite_witness hf hsurj hBne hBfin hBS hBcard
  refine ⟨f '' B, h1, h2, h3, h4, ⟨x, hxB, rfl⟩, fun U hUo hUne hUS ↦ ?_⟩
  have hP := preimage_open_compl hf hsurj hUo hUne hUS
  obtain ⟨D, hD, hDS, hBD, hDU⟩ := hB (f ⁻¹' U) hP.1 hP.2.1 hP.2.2
  exact ⟨f '' D, hD.image hf.continuousOn, image_subset_compl_of_subset hf hsurj hDS,
    image_inter_image_nonempty hBD, image_inter_of_inter_preimage hDU⟩

/-- Forward preservation of `nbStarHyperspace` under continuous surjections. -/
theorem ontomap_nbStar {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ nbStarHyperspace X n → A ∈ nbStarHyperspace Y n :=
  fun h ↦ by
  refine mem_nbStarHyperspace_iff.mpr
    ((mem_nbStarHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQ4 ↦ ?_)
  rw [isDegQ4_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)] at hQ4
  rw [isDegQ4_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl]
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQ4
  obtain ⟨h1, h2, h3, h4⟩ := push_finite_witness hf hsurj hBne hBfin hBS hBcard
  refine ⟨f '' B, h1, h2, h3, h4, fun U hUo hUne hUS ↦ ?_⟩
  have hP := preimage_open_compl hf hsurj hUo hUne hUS
  obtain ⟨D, hD, hDS, hBD, hDU⟩ := hB (f ⁻¹' U) hP.1 hP.2.1 hP.2.2
  exact ⟨f '' D, hD.image hf.continuousOn, image_subset_compl_of_subset hf hsurj hDS,
    image_inter_image_nonempty hBD, image_inter_of_inter_preimage hDU⟩

/-- Forward preservation of `shoreHyperspace` under continuous surjections. -/
theorem ontomap_shore {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ shoreHyperspace X n → A ∈ shoreHyperspace Y n :=
  fun h ↦ by
  refine mem_shoreHyperspace_iff.mpr
    ((mem_shoreHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQ5 ↦ ?_)
  rw [isDegQ5_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)] at hQ5
  rw [isDegQ5_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl]
  obtain ⟨hSne, hQ5⟩ := hQ5
  refine ⟨compl_nonempty_of_preimage hf hsurj hSne, fun 𝒰 h𝒰_fin h𝒰 ↦ ?_⟩
  obtain ⟨D, hDne, hDcpt, hDS, hDcard, hDhit⟩ := hQ5 ((fun U ↦ f ⁻¹' U) '' 𝒰) (h𝒰_fin.image _)
    (forall_mem_image.mpr fun U hU ↦ preimage_open_compl hf hsurj
      (h𝒰 U hU).1 (h𝒰 U hU).2.1 (h𝒰 U hU).2.2)
  exact ⟨f '' D, hDne.image f, hDcpt.image hf, image_subset_compl_of_subset hf hsurj hDS,
    (enatCard_connectedComponents_image_le hf.continuousOn).trans hDcard,
    fun U hU ↦ image_inter_of_inter_preimage (hDhit (f ⁻¹' U) ⟨U, hU, rfl⟩)⟩

/-- Forward preservation of `nscHyperspace` under continuous surjections. -/
theorem ontomap_nsc {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ nscHyperspace X n → A ∈ nscHyperspace Y n := fun h ↦ by
  refine mem_nscHyperspace_iff.mpr
    ((mem_nscHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQ6 ↦ ?_)
  rw [isDegQ6_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)] at hQ6
  rw [isDegQ6_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl]
  obtain ⟨hSne, hQ6⟩ := hQ6
  refine ⟨compl_nonempty_of_preimage hf hsurj hSne, fun U hU ↦ ?_⟩
  obtain ⟨D, hDne, hDcpt, hDS, hDcard, hDhit⟩ := hQ6 (fun i ↦ f ⁻¹' U i) fun i ↦
    preimage_open_compl hf hsurj (hU i).1 (hU i).2.1 (hU i).2.2
  exact ⟨f '' D, hDne.image f, hDcpt.image hf, image_subset_compl_of_subset hf hsurj hDS,
    (enatCard_connectedComponents_image_le hf.continuousOn).trans hDcard,
    fun i ↦ image_inter_of_inter_preimage (hDhit i)⟩

/-- Forward preservation of `ncHyperspace` under continuous surjections. -/
theorem ontomap_nc {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ ncHyperspace X n → A ∈ ncHyperspace Y n := by
  rw [mem_ncHyperspace_iff, mem_ncHyperspace_iff]
  exact fun h ↦ (enatCard_connectedComponents_eq_of_eq
    image_coe_compl_preimageNonemptyCompacts.symm).trans_le
    ((enatCard_connectedComponents_image_le hf.continuousOn).trans h)

/-- Combined preservation of the seven non-cut hyperspaces under continuous surjections. -/
theorem ontomapimplication {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    (preimageNonemptyCompacts hf hsurj A ∈ ccHyperspace X n → A ∈ ccHyperspace Y n) ∧
    (preimageNonemptyCompacts hf hsurj A ∈ nwcHyperspace X n → A ∈ nwcHyperspace Y n) ∧
    (preimageNonemptyCompacts hf hsurj A ∈ nbHyperspace X n → A ∈ nbHyperspace Y n) ∧
    (preimageNonemptyCompacts hf hsurj A ∈ nbStarHyperspace X n → A ∈ nbStarHyperspace Y n) ∧
    (preimageNonemptyCompacts hf hsurj A ∈ shoreHyperspace X n → A ∈ shoreHyperspace Y n) ∧
    (preimageNonemptyCompacts hf hsurj A ∈ nscHyperspace X n → A ∈ nscHyperspace Y n) ∧
    (preimageNonemptyCompacts hf hsurj A ∈ ncHyperspace X n → A ∈ ncHyperspace Y n) :=
  ⟨ontomap_cc hf hsurj, ontomap_nwc hf hsurj, ontomap_nb hf hsurj, ontomap_nbStar hf hsurj,
    ontomap_shore hf hsurj, ontomap_nsc hf hsurj, ontomap_nc hf hsurj⟩

/-- Forward preservation of `nboHyperspace` under open continuous surjections. -/
theorem weaker {f : X → Y} (hf : Continuous f) (hsurj : Surjective f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    preimageNonemptyCompacts hf hsurj A ∈ nboHyperspace X n → A ∈ nboHyperspace Y n := fun h ↦ by
  refine mem_nboHyperspace_iff.mpr
    ((mem_nboHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mp fun hQo ↦ ?_)
  rw [isDegQo_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)] at hQo
  rw [isDegQo_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl]
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQo
  obtain ⟨h1, h2, h3, h4⟩ := push_finite_witness hf hsurj hBne hBfin hBS hBcard
  refine ⟨f '' B, h1, h2, h3, h4, fun U hUo hUne hUS ↦ ?_⟩
  have hP := preimage_open_compl hf hsurj hUo hUne hUS
  obtain ⟨D, hD, hDS, ⟨b, hbB, hb_int⟩, ⟨u, hu_int, huU⟩⟩ := hB (f ⁻¹' U) hP.1 hP.2.1 hP.2.2
  have h_int_sub : f '' interior D ⊆ interior (f '' D) :=
    interior_maximal (image_mono interior_subset) (hopen _ isOpen_interior)
  exact ⟨f '' D, hD.image hf.continuousOn, image_subset_compl_of_subset hf hsurj hDS,
    ⟨f b, ⟨b, hbB, rfl⟩, h_int_sub ⟨b, hb_int, rfl⟩⟩,
    ⟨f u, h_int_sub ⟨u, hu_int, rfl⟩, huU⟩⟩

end ContinuousAndOpenMaps

/-! ### Part 3: Monotone and Open Monotone Surjections -/

section MonotoneAndOpenMaps

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space Y]

private lemma isContinuum_preimage_of_isMonotoneSurjection {f : X → Y}
    (hf : IsMonotoneSurjection f) {D : Set Y} (hD : IsContinuum D) : IsContinuum (f ⁻¹' D) :=
  ⟨hD.nonempty.preimage hf.surjective, (hD.isCompact.isClosed.preimage hf.continuous).isCompact,
    isConnected_preimage_of_isMonotoneSurjection hf
      hf.isClosedMonotoneSurjection_of_compact_t2.isClosedMap hD.isConnected⟩

private lemma pull_finite_witness {f : X → Y} (hf : Continuous f) (hsurj : Surjective f)
    {A : NonemptyCompacts Y} {n : ℕ} {B : Set Y} (hBne : B.Nonempty) (hBfin : B.Finite)
    (hBS : B ⊆ (A : Set Y)ᶜ) (hBcard : B.ncard ≤ n) :
    let B' := Function.surjInv hsurj '' B
    B'.Nonempty ∧ B'.Finite ∧ B' ⊆ (preimageNonemptyCompacts hf hsurj A : Set X)ᶜ ∧
      B'.ncard ≤ n :=
  ⟨hBne.image _, hBfin.image _, fun _ ⟨b, hbB, hbx⟩ ↦ by
      rw [compl_coe_preimageNonemptyCompacts, mem_preimage, ← hbx, Function.surjInv_eq hsurj]
      exact hBS hbB,
    (Set.ncard_image_le hBfin).trans hBcard⟩

/-- Backward preservation of `ccHyperspace` under monotone surjections. -/
theorem mono_cc {f : X → Y} (hf : IsMonotoneSurjection f) {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ ccHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ ccHyperspace X n := fun h ↦ by
  refine mem_ccHyperspace_iff.mpr
    ((mem_ccHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQ1 ↦ ?_)
  rw [isDegQ1_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl] at hQ1
  rw [isDegQ1_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)]
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQ1
  obtain ⟨h1, h2, h3, h4⟩ := pull_finite_witness hf.continuous hf.surjective hBne hBfin hBS hBcard
  refine ⟨_, h1, h2, h3, h4, fun x hx ↦ ?_⟩
  obtain ⟨D, hD, hDS, hfx_int, hBD⟩ :=
    hB (f x) (by rw [compl_coe_preimageNonemptyCompacts] at hx; exact hx)
  exact ⟨f ⁻¹' D, isContinuum_preimage_of_isMonotoneSurjection hf hD,
    preimage_subset_compl_of_subset hf.continuous hf.surjective hDS,
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hf.continuous)
      hfx_int, preimage_inter_of_surjInv hf.surjective hBD⟩

/-- Backward preservation of `nwcHyperspace` under monotone surjections. -/
theorem mono_nwc {f : X → Y} (hf : IsMonotoneSurjection f) {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ nwcHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nwcHyperspace X n := fun h ↦ by
  refine mem_nwcHyperspace_iff.mpr
    ((mem_nwcHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQ2 ↦ ?_)
  rw [isDegQ2_subtype_iff] at hQ2 ⊢
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQ2
  obtain ⟨h1, h2, h3, h4⟩ := pull_finite_witness hf.continuous hf.surjective hBne hBfin hBS hBcard
  refine ⟨_, h1, h2, h3, h4, fun x hx ↦ ?_⟩
  obtain ⟨D, hD, hDS, hfxD, hBD⟩ :=
    hB (f x) (by rw [compl_coe_preimageNonemptyCompacts] at hx; exact hx)
  exact ⟨f ⁻¹' D, isContinuum_preimage_of_isMonotoneSurjection hf hD,
    preimage_subset_compl_of_subset hf.continuous hf.surjective hDS, hfxD,
    preimage_inter_of_surjInv hf.surjective hBD⟩

/-- Backward preservation of `ncHyperspace` under monotone surjections. -/
theorem mono_nc {f : X → Y} (hf : IsMonotoneSurjection f) {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ ncHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ ncHyperspace X n := by
  rw [mem_ncHyperspace_iff, mem_ncHyperspace_iff]
  exact fun h ↦ (enatCard_connectedComponents_eq_of_eq
    (compl_coe_preimageNonemptyCompacts hf.continuous hf.surjective A)).trans_le
    ((enatCard_connectedComponents_preimage_le_of_isClosedMonotoneSurjection
      hf.isClosedMonotoneSurjection_of_compact_t2 (A : Set Y)ᶜ).trans h)

/-- Backward preservation of `ccHyperspace`, `nwcHyperspace`, and `ncHyperspace` under monotone
surjections. -/
theorem mono {f : X → Y} (hf : IsMonotoneSurjection f) {A : NonemptyCompacts Y} {n : ℕ} :
    (A ∈ ccHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ ccHyperspace X n) ∧
    (A ∈ nwcHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nwcHyperspace X n) ∧
    (A ∈ ncHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ ncHyperspace X n) :=
  ⟨mono_cc hf, mono_nwc hf, mono_nc hf⟩

/-- Backward preservation of `nbHyperspace` under open monotone surjections. -/
theorem monopen_nb {f : X → Y} (hf : IsMonotoneSurjection f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ nbHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nbHyperspace X n := fun h ↦ by
  refine mem_nbHyperspace_iff.mpr
    ((mem_nbHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQ3 ↦ ?_)
  rw [isDegQ3_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl] at hQ3
  rw [isDegQ3_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)]
  obtain ⟨hSne, hQ3⟩ := hQ3
  refine ⟨preimage_compl_nonempty hf.continuous hf.surjective hSne, fun x hx ↦ ?_⟩
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hfxB, hB⟩ :=
    hQ3 (f x) (by rw [compl_coe_preimageNonemptyCompacts] at hx; exact hx)
  classical
  let g : Y → X := fun b ↦ if b = f x then x else Function.surjInv hf.surjective b
  have hfg : ∀ b : Y, f (g b) = b := fun b ↦ by
    dsimp only [g]; split_ifs with hb <;> first | exact hb.symm | exact Function.surjInv_eq _ b
  refine ⟨g '' B, hBne.image g, hBfin.image g, fun _ ⟨b, hbB, hbz⟩ ↦ ?_,
    (Set.ncard_image_le hBfin).trans hBcard, ⟨f x, hfxB, by simp [g]⟩,
    fun V hVo hVne hVS ↦ ?_⟩
  · rw [compl_coe_preimageNonemptyCompacts, mem_preimage, ← hbz, hfg]; exact hBS hbB
  · have hI := open_image_compl hf.continuous hf.surjective hopen hVo hVne hVS
    obtain ⟨D, hD, hDS, ⟨b, hbB, hbD⟩, hDV⟩ := hB (f '' V) hI.1 hI.2.1 hI.2.2
    exact ⟨f ⁻¹' D, isContinuum_preimage_of_isMonotoneSurjection hf hD,
      preimage_subset_compl_of_subset hf.continuous hf.surjective hDS,
      ⟨g b, ⟨b, hbB, rfl⟩, by rw [mem_preimage, hfg]; exact hbD⟩,
      preimage_inter_of_inter_image hDV⟩

/-- Backward preservation of `nboHyperspace` under open monotone surjections. -/
theorem monopen_nbo {f : X → Y} (hf : IsMonotoneSurjection f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ nboHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nboHyperspace X n := fun h ↦ by
  refine mem_nboHyperspace_iff.mpr
    ((mem_nboHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQo ↦ ?_)
  rw [isDegQo_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl] at hQo
  rw [isDegQo_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)]
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQo
  obtain ⟨h1, h2, h3, h4⟩ := pull_finite_witness hf.continuous hf.surjective hBne hBfin hBS hBcard
  refine ⟨_, h1, h2, h3, h4, fun V hVo hVne hVS ↦ ?_⟩
  have hI := open_image_compl hf.continuous hf.surjective hopen hVo hVne hVS
  obtain ⟨D, hD, hDS, ⟨b, hbB, hb_int⟩, ⟨_, hy_int, v, hvV, rfl⟩⟩ :=
    hB (f '' V) hI.1 hI.2.1 hI.2.2
  have h_int : f ⁻¹' interior D ⊆ interior (f ⁻¹' D) :=
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hf.continuous)
  exact ⟨f ⁻¹' D, isContinuum_preimage_of_isMonotoneSurjection hf hD,
    preimage_subset_compl_of_subset hf.continuous hf.surjective hDS,
    ⟨Function.surjInv hf.surjective b, ⟨b, hbB, rfl⟩, h_int <| by
      rw [mem_preimage, Function.surjInv_eq hf.surjective]; exact hb_int⟩,
    ⟨v, h_int hy_int, hvV⟩⟩

/-- Backward preservation of `nbStarHyperspace` under open monotone surjections. -/
theorem monopen_nbStar {f : X → Y} (hf : IsMonotoneSurjection f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ nbStarHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nbStarHyperspace X n := fun h ↦ by
  refine mem_nbStarHyperspace_iff.mpr
    ((mem_nbStarHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQ4 ↦ ?_)
  rw [isDegQ4_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl] at hQ4
  rw [isDegQ4_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)]
  obtain ⟨B, hBne, hBfin, hBS, hBcard, hB⟩ := hQ4
  obtain ⟨h1, h2, h3, h4⟩ := pull_finite_witness hf.continuous hf.surjective hBne hBfin hBS hBcard
  refine ⟨_, h1, h2, h3, h4, fun V hVo hVne hVS ↦ ?_⟩
  have hI := open_image_compl hf.continuous hf.surjective hopen hVo hVne hVS
  obtain ⟨D, hD, hDS, hBD, hDV⟩ := hB (f '' V) hI.1 hI.2.1 hI.2.2
  exact ⟨f ⁻¹' D, isContinuum_preimage_of_isMonotoneSurjection hf hD,
    preimage_subset_compl_of_subset hf.continuous hf.surjective hDS,
    preimage_inter_of_surjInv hf.surjective hBD, preimage_inter_of_inter_image hDV⟩

/-- Backward preservation of `shoreHyperspace` under open monotone surjections. -/
theorem monopen_shore {f : X → Y} (hf : IsMonotoneSurjection f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ shoreHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ shoreHyperspace X n := fun h ↦ by
  refine mem_shoreHyperspace_iff.mpr
    ((mem_shoreHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQ5 ↦ ?_)
  rw [isDegQ5_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl] at hQ5
  rw [isDegQ5_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)]
  obtain ⟨hSne, hQ5⟩ := hQ5
  refine ⟨preimage_compl_nonempty hf.continuous hf.surjective hSne, fun 𝒰 h𝒰_fin h𝒰 ↦ ?_⟩
  obtain ⟨D, hDne, hDcpt, hDS, hDcard, hDhit⟩ := hQ5 ((fun V ↦ f '' V) '' 𝒰) (h𝒰_fin.image _)
    (forall_mem_image.mpr fun V hV ↦ open_image_compl hf.continuous hf.surjective hopen
      (h𝒰 V hV).1 (h𝒰 V hV).2.1 (h𝒰 V hV).2.2)
  exact ⟨f ⁻¹' D, hDne.preimage hf.surjective,
    (hDcpt.isClosed.preimage hf.continuous).isCompact,
    preimage_subset_compl_of_subset hf.continuous hf.surjective hDS,
    (enatCard_connectedComponents_preimage_le_of_isClosedMonotoneSurjection
      hf.isClosedMonotoneSurjection_of_compact_t2 D).trans hDcard,
    fun V hV ↦ preimage_inter_of_inter_image (hDhit (f '' V) ⟨V, hV, rfl⟩)⟩

/-- Backward preservation of `nscHyperspace` under open monotone surjections. -/
theorem monopen_nsc {f : X → Y} (hf : IsMonotoneSurjection f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    A ∈ nscHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nscHyperspace X n := fun h ↦ by
  refine mem_nscHyperspace_iff.mpr
    ((mem_nscHyperspace_iff.mp h).imp preimageNonemptyCompacts_eq_univ_iff.mpr fun hQ6 ↦ ?_)
  rw [isDegQ6_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl] at hQ6
  rw [isDegQ6_subtype_iff_of_isOpen (isOpen_compl_coe_preimageNonemptyCompacts _ _ _)]
  obtain ⟨hSne, hQ6⟩ := hQ6
  refine ⟨preimage_compl_nonempty hf.continuous hf.surjective hSne, fun V hV ↦ ?_⟩
  obtain ⟨D, hDne, hDcpt, hDS, hDcard, hDhit⟩ := hQ6 (fun i ↦ f '' V i) fun i ↦
    open_image_compl hf.continuous hf.surjective hopen (hV i).1 (hV i).2.1 (hV i).2.2
  exact ⟨f ⁻¹' D, hDne.preimage hf.surjective,
    (hDcpt.isClosed.preimage hf.continuous).isCompact,
    preimage_subset_compl_of_subset hf.continuous hf.surjective hDS,
    (enatCard_connectedComponents_preimage_le_of_isClosedMonotoneSurjection
      hf.isClosedMonotoneSurjection_of_compact_t2 D).trans hDcard,
    fun i ↦ preimage_inter_of_inter_image (hDhit i)⟩

/-- Backward preservation of `nbHyperspace`, `nboHyperspace`, `nbStarHyperspace`,
`shoreHyperspace`, and `nscHyperspace` under open monotone surjections. -/
theorem monopen {f : X → Y} (hf : IsMonotoneSurjection f) (hopen : IsOpenMap f)
    {A : NonemptyCompacts Y} {n : ℕ} :
    (A ∈ nbHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nbHyperspace X n) ∧
    (A ∈ nboHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nboHyperspace X n) ∧
    (A ∈ nbStarHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nbStarHyperspace X n) ∧
    (A ∈ shoreHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ shoreHyperspace X n) ∧
    (A ∈ nscHyperspace Y n →
      preimageNonemptyCompacts hf.continuous hf.surjective A ∈ nscHyperspace X n) :=
  ⟨monopen_nb hf hopen, monopen_nbo hf hopen, monopen_nbStar hf hopen,
    monopen_shore hf hopen, monopen_nsc hf hopen⟩

end MonotoneAndOpenMaps

end Papers.arxiv_2403_15595
