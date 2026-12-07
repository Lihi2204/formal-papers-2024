module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/abs/2406.01773. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.ActiveRegionsAndBifurcations

import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Sheet Birth-Death Bifurcations

Codimension-1 sheet-crossing bifurcations for concurrent normals of a convex polytope from
Sections 1–2 (`\label{SecDefPrelim}` and `\label{SectionMorseTheor}`, lines 196–232 and
308–317) of Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and
Euclidean distance degree* (`arXiv:2406.01773v2`), formalized under standard Lean axioms:

- **Codimension-1 sheet crossing (`\label{PropBirthDeath}` & `\label{PropBifurc}`)**:
  `IsSingleSheetPoint P F H y₀`, unique inward unit normal
  `existsUnique_inwardUnitNormal_of_isFacet` and hyperplane characterization
  `mem_facet_iff_inner_eq_zero_of_inwardUnitNormal` of a facet `F` inside `H`, and the general
  transversal crossing theorem `birthDeath_across_single_sheet` showing that crossing the sheet
  hyperplane changes `normalCount` by `2` (passing through `normalCount P y₀` in steps of `1`)
  and shifts `criticalCountOfIndex` by `1` at `morseIndexOfFace n H` and `morseIndexOfFace n F`,
  together with 3D blue-sheet (`birthDeath_blue_sheet`), 3D red-sheet (`birthDeath_red_sheet`),
  and a non-vacuous 3D tetrahedron witness (`tetrahedron_isSingleSheetPoint_witness`).

## Main declarations

- `Papers.arxiv_2406_01773.inner_sub_pos_of_mem_intrinsicInterior_of_inwardNormal`,
  `Papers.arxiv_2406_01773.IsSingleSheetPoint`,
  `Papers.arxiv_2406_01773.existsUnique_inwardUnitNormal_of_isFacet`,
  `Papers.arxiv_2406_01773.mem_facet_iff_inner_eq_zero_of_inwardUnitNormal`
- `Papers.arxiv_2406_01773.birthDeath_across_single_sheet`,
  `Papers.arxiv_2406_01773.birthDeath_blue_sheet`,
  `Papers.arxiv_2406_01773.birthDeath_red_sheet`,
  `Papers.arxiv_2406_01773.tetrahedron_isSingleSheetPoint_witness`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Lines 196–232: `IsSingleSheetPoint`,
  `existsUnique_inwardUnitNormal_of_isFacet`, `birthDeath_across_single_sheet`,
  `birthDeath_blue_sheet`, `birthDeath_red_sheet`, `tetrahedron_isSingleSheetPoint_witness`.
- Lines 308–317: `birthDeath_across_single_sheet`,
  `birthDeath_blue_sheet`, `birthDeath_red_sheet`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_01773

section SharedHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma starProjection_mem' (U : Submodule ℝ E) [U.HasOrthogonalProjection] (v : E) :
    U.starProjection v ∈ U := by
  rw [Submodule.starProjection_apply]; exact Submodule.coe_mem _

private lemma faceOrthProj_add_smul [FiniteDimensional ℝ E] {F : Set E} (hF : F.Nonempty)
    {y₀ z₀ : E} (hz₀ : z₀ ∈ F) (hproj : faceOrthProj F y₀ = z₀) (w : E) (t : ℝ) :
    faceOrthProj F (y₀ + t • w) = z₀ + t • (vectorSpan ℝ F).starProjection w := by
  rw [faceOrthProj_eq_add_starProjection hF (subset_affineSpan ℝ F hz₀)]
  have h0 : (vectorSpan ℝ F).starProjection (y₀ - z₀) = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff]
    exact hproj ▸ sub_faceOrthProj_mem_orthogonal_vectorSpan hF y₀
  rw [show y₀ + t • w - z₀ = (y₀ - z₀) + t • w by abel, map_add, map_smul, h0, zero_add]

private lemma inner_lt_of_notMem_supportFaceSet {P F : Set E} {u x₀ s : E}
    (hF : F = Convex.supportFaceSet P u) (hx₀ : x₀ ∈ F) (hsP : s ∈ P) (hsnotF : s ∉ F) :
    ⟪s, u⟫ < ⟪x₀, u⟫ := by
  refine lt_of_le_of_ne ((hF ▸ hx₀).2 s hsP) fun heq ↦ hsnotF ?_
  rw [hF]
  exact ⟨hsP, fun y hyP ↦ heq.symm ▸ (hF ▸ hx₀).2 y hyP⟩

private lemma mem_intrinsicInterior_innerNormalCone_iff [FiniteDimensional ℝ E]
    {P F : Set E} (hP : Convex.IsPolytope P) (hFace : Convex.IsFace P F) (hFne : F.Nonempty)
    {v : E} :
    v ∈ intrinsicInterior ℝ (innerNormalCone P F) ↔ F = Convex.supportFaceSet P (-v) := by
  let φ : E ≃ᴬ[ℝ] E := (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv.toContinuousAffineEquiv
  have himg (T : Set E) : φ '' T = -T := by ext x; simp [φ]
  have hneg : intrinsicInterior ℝ (-Convex.normalCone P F) =
      -intrinsicInterior ℝ (Convex.normalCone P F) := by
    rw [← himg (Convex.normalCone P F), ContinuousAffineEquiv.intrinsicInterior_image, himg]
  rw [innerNormalCone_def, hneg, Set.mem_neg]
  exact hP.mem_intrinsicInterior_normalCone_iff hFace hFne

private lemma eventually_add_smul_mem_intrinsicInterior {C : Set E} {z₀ v : E}
    (hz₀ : z₀ ∈ intrinsicInterior ℝ C) (hv : v ∈ (affineSpan ℝ C).direction) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + t • v ∈ intrinsicInterior ℝ C := by
  obtain ⟨y₀, hy₀, hyeq⟩ := mem_intrinsicInterior.mp hz₀
  let f : ℝ → affineSpan ℝ C := fun t ↦ ⟨z₀ + t • v, by
    rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction ((affineSpan ℝ C).direction.smul_mem t hv)
      (subset_affineSpan ℝ C (intrinsicInterior_subset hz₀))⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk (continuous_const.add (continuous_id.smul continuous_const)) _
  have hev : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), f t ∈ interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) :=
    (hf_cont.continuousAt (x := (0 : ℝ))).eventually
      ((Subtype.ext (by simp [f, hyeq]) : f 0 = y₀) ▸ isOpen_interior.mem_nhds hy₀)
  filter_upwards [hev] with t ht
  exact mem_intrinsicInterior.mpr ⟨f t, ht, rfl⟩

private lemma mem_direction_innerNormalCone [FiniteDimensional ℝ E] {P F : Set E}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFace P F) (hFne : F.Nonempty) {u : E}
    (hu : u ∈ (vectorSpan ℝ F)ᗮ) : u ∈ (affineSpan ℝ (innerNormalCone P F)).direction := by
  rw [← hP.vectorSpan_normalCone_eq_orthogonal_vectorSpan hF hFne, vectorSpan_def] at hu
  rw [direction_affineSpan, innerNormalCone_def, vectorSpan_def]
  refine Submodule.span_mono ?_ hu
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨-b, Set.neg_mem_neg.mpr hb, -a, Set.neg_mem_neg.mpr ha, by simp [vsub_eq_sub]; abel⟩

private lemma eventually_mem_activeRegion_iff_of_notMem_frontier'
    {P F : Set E} {y : E} (hnot : y ∉ frontier (activeRegion P F)) :
    ∀ᶠ y' in 𝓝 y, (y' ∈ activeRegion P F ↔ y ∈ activeRegion P F) := by
  by_cases hy : y ∈ activeRegion P F
  · have hy_int : y ∈ interior (activeRegion P F) := by
      by_contra hni; exact hnot ⟨subset_closure hy, hni⟩
    filter_upwards [isOpen_interior.mem_nhds hy_int] with y' hy'
    exact iff_of_true (interior_subset hy') hy
  · have hy_ncl : y ∈ (closure (activeRegion P F))ᶜ := fun hcl ↦
      hnot ⟨hcl, fun hint ↦ hy (interior_subset hint)⟩
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy_ncl] with y' hy'
    exact iff_of_false (fun h ↦ hy' (subset_closure h)) hy

end SharedHelpers

section SheetBirthDeath

section FacetInwardNormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Strict positivity on `intrinsicInterior ℝ H` for an inward unit normal of a facet `F` of a
convex set `H`. -/
theorem inner_sub_pos_of_mem_intrinsicInterior_of_inwardNormal {H F : Set E}
    (_hHF : Convex.IsFacet H F) {u : E} (hu_span : u ∈ vectorSpan ℝ H) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z₀ ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z₀, u⟫) {z₀ x : E} (hz₀ : z₀ ∈ F)
    (hx : x ∈ intrinsicInterior ℝ H) :
    0 < ⟪x - z₀, u⟫ := by
  refine lt_of_le_of_ne (hu_nn z₀ hz₀ x (intrinsicInterior_subset hx)) fun heq ↦ ?_
  have hu_dir : -u ∈ (affineSpan ℝ H).direction := by
    rw [direction_affineSpan]; exact (vectorSpan ℝ H).neg_mem hu_span
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx hu_dir).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  have hnonneg := hu_nn z₀ hz₀ _ hε_mem
  have hval : ⟪x + ε • (-u) - z₀, u⟫ = ⟪x - z₀, u⟫ - ε * ⟪u, u⟫ := by
    rw [show x + ε • (-u) - z₀ = (x - z₀) - ε • u by module, inner_sub_left, real_inner_smul_left]
  rw [hval, ← heq, zero_sub, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one] at hnonneg
  linarith

variable [FiniteDimensional ℝ E]

/-- Predicate for a clean **single-sheet point** `y₀ ∈ interior P` associated to an incident pair
`(F, H)` of proper faces of `P` with `Convex.IsFacet H F`: `y₀` lies on the sheet separating `F`
and `H` (with coincident orthogonal projections in `intrinsicInterior ℝ F` and normal direction in
`intrinsicInterior ℝ (innerNormalCone P H)`) and avoids the active-region frontiers of all other
proper faces `K ∉ {F, H}`. -/
def IsSingleSheetPoint (P F H : Set E) (y₀ : E) : Prop :=
  F ∈ properFaces P ∧ H ∈ properFaces P ∧ Convex.IsFacet H F ∧
    y₀ ∈ interior P ∧ faceOrthProj H y₀ = faceOrthProj F y₀ ∧
    faceOrthProj F y₀ ∈ intrinsicInterior ℝ F ∧
    y₀ - faceOrthProj H y₀ ∈ intrinsicInterior ℝ (innerNormalCone P H) ∧
    ∀ K ∈ properFaces P, K ≠ F → K ≠ H → y₀ ∉ frontier (activeRegion P K)

/-- Definitional unfolding of `IsSingleSheetPoint`. -/
theorem isSingleSheetPoint_def (P F H : Set E) (y₀ : E) :
    IsSingleSheetPoint P F H y₀ ↔
      F ∈ properFaces P ∧ H ∈ properFaces P ∧ Convex.IsFacet H F ∧
        y₀ ∈ interior P ∧ faceOrthProj H y₀ = faceOrthProj F y₀ ∧
        faceOrthProj F y₀ ∈ intrinsicInterior ℝ F ∧
        y₀ - faceOrthProj H y₀ ∈ intrinsicInterior ℝ (innerNormalCone P H) ∧
        ∀ K ∈ properFaces P, K ≠ F → K ≠ H → y₀ ∉ frontier (activeRegion P K) := by
  rfl

/-- Characterization of `IsSingleSheetPoint`. -/
@[simp, grind =]
theorem isSingleSheetPoint_iff {P F H : Set E} {y₀ : E} :
    IsSingleSheetPoint P F H y₀ ↔
      F ∈ properFaces P ∧ H ∈ properFaces P ∧ Convex.IsFacet H F ∧
        y₀ ∈ interior P ∧ faceOrthProj H y₀ = faceOrthProj F y₀ ∧
        faceOrthProj F y₀ ∈ intrinsicInterior ℝ F ∧
        y₀ - faceOrthProj H y₀ ∈ intrinsicInterior ℝ (innerNormalCone P H) ∧
        ∀ K ∈ properFaces P, K ≠ F → K ≠ H → y₀ ∉ frontier (activeRegion P K) :=
  Iff.rfl

private lemma finrank_inf_orthogonal_eq_one {F H : Set E} (hFH : F ⊆ H)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ H)) :
    Module.finrank ℝ (↥(vectorSpan ℝ H ⊓ (vectorSpan ℝ F)ᗮ)) = 1 := by
  let A := vectorSpan ℝ F; let B := vectorSpan ℝ H
  have hAB : A ≤ B := vectorSpan_mono ℝ hFH
  have hsup : A ⊔ (B ⊓ Aᗮ) = B := by
    refine le_antisymm (sup_le hAB inf_le_left) fun v hv ↦ ?_
    have hv_eq := Submodule.starProjection_add_starProjection_orthogonal (K := A) v
    have hqB : Aᗮ.starProjection v ∈ B := by
      have hsub := B.sub_mem hv (hAB (starProjection_mem' A v))
      rwa [show Aᗮ.starProjection v = v - A.starProjection v from eq_sub_of_add_eq' hv_eq]
    rw [← hv_eq]
    exact Submodule.add_mem_sup (starProjection_mem' A v)
      (Submodule.mem_inf.mpr ⟨hqB, starProjection_mem' Aᗮ v⟩)
  have hinf : A ⊓ (B ⊓ Aᗮ) = ⊥ := by
    rw [eq_bot_iff]; intro v ⟨hvA, hvB⟩; rw [Submodule.mem_bot]
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal A v).mp
      (Submodule.mem_inf.mp hvB).2 v hvA)
  have hdim' := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ Aᗮ)
  rw [hsup, hinf, finrank_bot, add_zero] at hdim'
  dsimp only [A, B] at hdim'; omega

private lemma span_singleton_eq_inf_orth {F H : Set E} (hFH : F ⊆ H)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ H))
    {u : E} (hu_span : u ∈ vectorSpan ℝ H) (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_ne : u ≠ 0) :
    Submodule.span ℝ {u} = vectorSpan ℝ H ⊓ (vectorSpan ℝ F)ᗮ :=
  Submodule.eq_of_le_of_finrank_eq
    (Submodule.span_le.mpr (singleton_subset_iff.mpr ⟨hu_span, hu_orth⟩))
    (by rw [finrank_span_singleton hu_ne, finrank_inf_orthogonal_eq_one hFH hdim])

omit [FiniteDimensional ℝ E] in
private lemma linear_eq_zero_on_vectorSpan_face {H F : Set E} (hF : Convex.IsFace H F)
    (l : E →L[ℝ] ℝ) (hl : F = {x | x ∈ H ∧ ∀ y ∈ H, l y ≤ l x})
    {v : E} (hv : v ∈ vectorSpan ℝ F) :
    l v = 0 := by
  rw [vectorSpan_def] at hv
  refine Submodule.span_induction (p := fun w _ ↦ l w = 0) ?_ (map_zero l)
    (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by rw [map_smul, ha, smul_zero]) hv
  rintro _ ⟨a, haF, b, hbF, rfl⟩; dsimp only; rw [vsub_eq_sub, map_sub]
  linarith [(hl ▸ haF).2 b (hF.subset hbF), (hl ▸ hbF).2 a (hF.subset haF)]

/-- **Unique inward unit normal of a facet inside a convex set**: for any convex set `H` and
facet `F` (`Convex.IsFacet H F`), there is a unique unit vector
`u ∈ vectorSpan ℝ H ∩ (vectorSpan ℝ F)ᗮ` such that `⟪x - z₀, u⟫ ≥ 0` for all `z₀ ∈ F` and
`x ∈ H`. -/
theorem existsUnique_inwardUnitNormal_of_isFacet {H F : Set E} (hH : Convex ℝ H)
    (hHF : Convex.IsFacet H F) :
    ∃! u : E, u ∈ vectorSpan ℝ H ∧ u ∈ (vectorSpan ℝ F)ᗮ ∧ ‖u‖ = 1 ∧
      ∀ z₀ ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z₀, u⟫ := by
  classical
  obtain ⟨z₁, hz₁F⟩ := hHF.nonempty
  obtain ⟨l, hl⟩ := hHF.isFace ⟨z₁, hz₁F⟩
  let r : E := (InnerProductSpace.toDual ℝ E).symm l
  have hr_apply (w : E) : ⟪w, r⟫ = l w := by
    rw [real_inner_comm]; exact InnerProductSpace.toDual_symm_apply
  let B := vectorSpan ℝ H
  let u₀ : E := -(B.starProjection r)
  have hu₀_span : u₀ ∈ B := B.neg_mem (starProjection_mem' B r)
  have hu₀_orth : u₀ ∈ (vectorSpan ℝ F)ᗮ := fun w hw ↦ by
    have h1 : ⟪w, r⟫ = 0 := by
      rw [hr_apply]; exact linear_eq_zero_on_vectorSpan_face hHF.isFace l hl hw
    have h2 : ⟪r - B.starProjection r, w⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero r w (vectorSpan_mono ℝ hHF.isFace.subset hw)
    rw [real_inner_comm, inner_sub_right] at h2
    change ⟪w, -(B.starProjection r)⟫ = 0
    rw [inner_neg_right]; linarith
  have hu₀_inner (z₀ : E) (hz₀ : z₀ ∈ F) (x : E) (hx : x ∈ H) : ⟪x - z₀, u₀⟫ = l z₀ - l x := by
    have horth : ⟪r - B.starProjection r, x - z₀⟫ = 0 :=
      Submodule.starProjection_inner_eq_zero r _
        (vsub_mem_vectorSpan ℝ hx (hHF.isFace.subset hz₀))
    rw [real_inner_comm, inner_sub_right] at horth
    change ⟪x - z₀, -(B.starProjection r)⟫ = l z₀ - l x
    rw [inner_neg_right, show ⟪x - z₀, B.starProjection r⟫ = ⟪x - z₀, r⟫ by linarith,
      inner_sub_left, hr_apply, hr_apply, neg_sub]
  have hu₀_ne : u₀ ≠ 0 := by
    have hex : ∃ x₁ ∈ H, x₁ ∉ F := by
      by_contra hall; push Not at hall
      exact hHF.ne (Subset.antisymm hHF.isFace.subset hall)
    obtain ⟨x₁, hx₁H, hx₁nF⟩ := hex
    have hlt : l x₁ < l z₁ := lt_of_le_of_ne ((hl ▸ hz₁F).2 x₁ hx₁H) fun heq ↦
      hx₁nF (hl ▸ ⟨hx₁H, fun y hyH ↦ heq.symm ▸ (hl ▸ hz₁F).2 y hyH⟩)
    intro h0
    have hval := hu₀_inner z₁ hz₁F x₁ hx₁H
    rw [h0, inner_zero_right] at hval; linarith
  have hnorm_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let u : E := ‖u₀‖⁻¹ • u₀
  have hu_span : u ∈ B := B.smul_mem _ hu₀_span
  have hu_orth : u ∈ (vectorSpan ℝ F)ᗮ := (vectorSpan ℝ F)ᗮ.smul_mem _ hu₀_orth
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hu_nn : ∀ z₀ ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z₀, u⟫ := fun z₀ hz₀ x hx ↦ by
    rw [real_inner_smul_right, hu₀_inner z₀ hz₀ x hx]
    exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (sub_nonneg.mpr ((hl ▸ hz₀).2 x hx))
  refine ⟨u, ⟨hu_span, hu_orth, hu_norm, hu_nn⟩, ?_⟩
  rintro v ⟨hv_span, hv_orth, hv_norm, hv_nn⟩
  have hspanL := span_singleton_eq_inf_orth hHF.isFace.subset hHF.finrank_vectorSpan hu_span
    hu_orth (fun h ↦ by simp [h] at hu_norm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    (hspanL.symm ▸ Submodule.mem_inf.mpr ⟨hv_span, hv_orth⟩)
  have hc_abs : |c| = 1 := by
    have hnv : ‖v‖ = |c| * ‖u‖ := by rw [← hc, norm_smul, Real.norm_eq_abs]
    rw [hv_norm, hu_norm, mul_one] at hnv; exact hnv.symm
  obtain ⟨p₀, hp₀⟩ := Set.Nonempty.intrinsicInterior hH (hHF.nonempty.mono hHF.isFace.subset)
  have hpos_u :=
    inner_sub_pos_of_mem_intrinsicInterior_of_inwardNormal hHF hu_span hu_norm hu_nn hz₁F hp₀
  have hnn_v := hv_nn z₁ hz₁F p₀ (intrinsicInterior_subset hp₀)
  rw [← hc, real_inner_smul_right] at hnn_v
  have hc_one : c = 1 := by rwa [abs_of_nonneg (by nlinarith)] at hc_abs
  rw [← hc, hc_one, one_smul]

/-- A point `x ∈ H` belongs to the facet `F` iff its inner product with the inward unit normal `u`
vanishes relative to `z₀ ∈ F`. -/
theorem mem_facet_iff_inner_eq_zero_of_inwardUnitNormal {H F : Set E} (_hH : Convex ℝ H)
    (hHF : Convex.IsFacet H F) {u : E} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (_hu_nn : ∀ z₀ ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z₀, u⟫) {z₀ : E} (hz₀ : z₀ ∈ F)
    {x : E} (hxH : x ∈ H) :
    x ∈ F ↔ ⟪x - z₀, u⟫ = 0 := by
  refine ⟨fun hxF ↦ (Submodule.mem_orthogonal (vectorSpan ℝ F) u).mp hu_orth _
    (vsub_mem_vectorSpan ℝ hxF hz₀), fun h0 ↦ ?_⟩
  let A := vectorSpan ℝ F; let B := vectorSpan ℝ H; let p := A.starProjection (x - z₀)
  have hspanL := span_singleton_eq_inf_orth hHF.isFace.subset hHF.finrank_vectorSpan hu_span
    hu_orth (fun h ↦ by simp [h] at hu_norm)
  have hdiffL : (x - z₀) - p ∈ Submodule.span ℝ {u} := by
    rw [hspanL]
    exact Submodule.mem_inf.mpr ⟨B.sub_mem (vsub_mem_vectorSpan ℝ hxH (hHF.isFace.subset hz₀))
      (vectorSpan_mono ℝ hHF.isFace.subset (starProjection_mem' A _)),
      Submodule.sub_starProjection_mem_orthogonal (x - z₀)⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiffL
  have hp_orth : ⟪p, u⟫ = 0 :=
    (Submodule.mem_orthogonal A u).mp hu_orth p (starProjection_mem' A _)
  have hc0 : c = 0 := by
    have hinner : ⟪(x - z₀) - p, u⟫ = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [inner_sub_left, h0, hp_orth, sub_zero] at hinner; exact hinner.symm
  have hxz_A : x - z₀ ∈ A := by
    rw [sub_eq_zero.mp (by rw [← hc, hc0, zero_smul] : (x - z₀) - p = 0)]
    exact starProjection_mem' A _
  obtain ⟨l, hl⟩ := hHF.isFace ⟨z₀, hz₀⟩
  have hl_const := linear_eq_zero_on_vectorSpan_face hHF.isFace l hl hxz_A
  rw [map_sub, sub_eq_zero] at hl_const
  exact hl ▸ ⟨hxH, fun y hyH ↦ hl_const ▸ (hl ▸ hz₀).2 y hyH⟩

end FacetInwardNormal

section SheetCrossing

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma starProjection_mem_subspace_decomposition {F H : Set E} (hFH : F ⊆ H)
    {u w : E} (hu_span : u ∈ vectorSpan ℝ H) (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ)
    (hu_norm : ‖u‖ = 1)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ H)) :
    (vectorSpan ℝ H).starProjection w - (vectorSpan ℝ F).starProjection w = ⟪w, u⟫ • u := by
  let A := vectorSpan ℝ F; let B := vectorSpan ℝ H
  have hAB : A ≤ B := vectorSpan_mono ℝ hFH
  have hspanL := span_singleton_eq_inf_orth hFH hdim hu_span hu_orth
    (fun h ↦ by simp [h] at hu_norm)
  have hdiffL : B.starProjection w - A.starProjection w ∈ Submodule.span ℝ {u} := by
    rw [hspanL]
    refine Submodule.mem_inf.mpr ⟨B.sub_mem (starProjection_mem' B w)
      (hAB (starProjection_mem' A w)), ?_⟩
    rw [← DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hAB) w]
    exact Submodule.sub_starProjection_mem_orthogonal (B.starProjection w)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hdiffL
  have hc_eq : c = ⟪w, u⟫ := by
    have hinner : ⟪B.starProjection w - A.starProjection w, u⟫ = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    have h1 : ⟪B.starProjection w, u⟫ = ⟪w, u⟫ := by
      have h0 := Submodule.starProjection_inner_eq_zero (K := B) w u hu_span
      rw [inner_sub_left] at h0; linarith
    have h2 : ⟪A.starProjection w, u⟫ = 0 :=
      (Submodule.mem_orthogonal A u).mp hu_orth _ (starProjection_mem' A w)
    rw [inner_sub_left, h1, h2, sub_zero] at hinner; exact hinner.symm
  rw [← hc, hc_eq]

private lemma inner_sub_proj_F_of_mem_H {P F H : Set E} {y₀ z₀ u w x : E}
    (hFH : F ⊆ H) (hFne : F.Nonempty) (hz₀F : z₀ ∈ F)
    (hproj : faceOrthProj F y₀ = z₀) (hyz_H : y₀ - z₀ ∈ innerNormalCone P H)
    (hu_span : u ∈ vectorSpan ℝ H) (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hdim : Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ H))
    (hxH : x ∈ H) (t : ℝ) :
    ⟪x - z₀, (y₀ + t • w) - faceOrthProj F (y₀ + t • w)⟫ = t * ⟪w, u⟫ * ⟪x - z₀, u⟫ := by
  have hdecomp :=
    starProjection_mem_subspace_decomposition hFH (w := w) hu_span hu_orth hu_norm hdim
  have hdiff : (y₀ + t • w) - faceOrthProj F (y₀ + t • w) =
      (y₀ - z₀) + t • (w - (vectorSpan ℝ F).starProjection w) := by
    rw [faceOrthProj_add_smul hFne hz₀F hproj w t]; module
  have h1 : ⟪x - z₀, y₀ - z₀⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ H) _).mp
      (innerNormalCone_subset_orthogonal_vectorSpan P H hyz_H) _
      (vsub_mem_vectorSpan ℝ hxH (hFH hz₀F))
  have h2 : ⟪x - z₀, w - (vectorSpan ℝ H).starProjection w⟫ = 0 := by
    rw [real_inner_comm]
    exact Submodule.starProjection_inner_eq_zero w (x - z₀)
      (vsub_mem_vectorSpan ℝ hxH (hFH hz₀F))
  have h3 : w - (vectorSpan ℝ F).starProjection w =
      (w - (vectorSpan ℝ H).starProjection w) + ⟪w, u⟫ • u := by
    rw [← hdecomp]; abel
  rw [hdiff, inner_add_right, h1, zero_add, real_inner_smul_right, h3, inner_add_right, h2,
    zero_add, real_inner_smul_right, mul_assoc]

private lemma singleSheetPoint_near_F_pos {P F H : Set E} {y₀ : E} (hP : Convex.IsPolytope P)
    (hy₀ : IsSingleSheetPoint P F H y₀) {u : E} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫) {w : E} (hw : 0 < ⟪w, u⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), y₀ + t • w ∈ interior (activeRegion P F) := by
  classical
  obtain ⟨hF, hH, hHF, hy₀int, hz_eq, hz_riF, hyz_riH, _⟩ := hy₀
  obtain ⟨hFface, hFne, _⟩ := mem_properFaces_iff.mp hF
  obtain ⟨hHface, hHne, _⟩ := mem_properFaces_iff.mp hH
  let z₀ := faceOrthProj F y₀
  have hz₀F : z₀ ∈ F := intrinsicInterior_subset hz_riF
  have hz₀_H : faceOrthProj H y₀ = z₀ := hz_eq
  have hsuppH : H = Convex.supportFaceSet P (z₀ - y₀) := by
    have := (mem_intrinsicInterior_innerNormalCone_iff hP hHface hHne).mp (hz₀_H ▸ hyz_riH)
    simpa [neg_sub] using this
  let pF := (vectorSpan ℝ F).starProjection w
  have hpF_dir : pF ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]; exact starProjection_mem' (vectorSpan ℝ F) w
  have hev_proj : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      faceOrthProj F (y₀ + t • w) ∈ intrinsicInterior ℝ F := by
    simp_rw [fun t : ℝ ↦ faceOrthProj_add_smul hFne hz₀F rfl w t]
    exact (eventually_add_smul_mem_intrinsicInterior hz_riF hpF_dir).filter_mono
      nhdsWithin_le_nhds
  have hSfin := hP.extremePoints_finite
  let S := hSfin.toFinset
  have hev_out : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      ∀ s ∈ S, s ∉ H → 0 < ⟪s - z₀, (y₀ + t • w) - faceOrthProj F (y₀ + t • w)⟫ := by
    refine (Filter.eventually_all_finset S).mpr fun s hs ↦ ?_
    by_cases hsH : s ∈ H
    · exact Filter.Eventually.of_forall fun _ hnot ↦ False.elim (hnot hsH)
    · have hsP : s ∈ P := extremePoints_subset (hSfin.mem_toFinset.mp hs)
      have hpos : 0 < ⟪s - z₀, y₀ - z₀⟫ := by
        have hlt := inner_lt_of_notMem_supportFaceSet hsuppH (hHF.isFace.subset hz₀F) hsP hsH
        rw [inner_sub_left, ← neg_sub z₀ y₀, inner_neg_right, inner_neg_right]; linarith
      have hform (t : ℝ) :
          (y₀ + t • w) - faceOrthProj F (y₀ + t • w) = (y₀ - z₀) + t • (w - pF) := by
        rw [faceOrthProj_add_smul hFne hz₀F rfl w t]; module
      have hcont : Continuous fun t : ℝ ↦ ⟪s - z₀, (y₀ - z₀) + t • (w - pF)⟫ :=
        continuous_const.inner (continuous_const.add (continuous_id.smul continuous_const))
      filter_upwards [continuousAt_const.eventually_lt (hcont.continuousAt (x := (0 : ℝ)))
        (by simpa using hpos)] with t ht _
      simpa [hform t] using ht
  have hev_intP : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y₀ + t • w ∈ interior P :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (by simpa using isOpen_interior.mem_nhds hy₀int)
  filter_upwards [hev_proj, hev_out.filter_mono nhdsWithin_le_nhds,
    hev_intP.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hproj h_out htP ht_pos
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  have hsuppF : F = Convex.supportFaceSet P (faceOrthProj F (y₀ + t • w) - (y₀ + t • w)) := by
    let zt := faceOrthProj F (y₀ + t • w)
    let ut := (y₀ + t • w) - zt
    rw [show faceOrthProj F (y₀ + t • w) - (y₀ + t • w) = -ut by dsimp [ut, zt]; abel]
    have hut_orth : ut ∈ (vectorSpan ℝ F)ᗮ := sub_faceOrthProj_mem_orthogonal_vectorSpan hFne _
    have hztF : zt ∈ F := intrinsicInterior_subset hproj
    have hut_const (x : E) (hxF : x ∈ F) : ⟪x - zt, ut⟫ = 0 :=
      (Submodule.mem_orthogonal (vectorSpan ℝ F) ut).mp hut_orth _
        (vsub_mem_vectorSpan ℝ hxF hztF)
    have hut_pos_S (s : E) (hsS : s ∈ S) (hsF : s ∉ F) : 0 < ⟪s - zt, ut⟫ := by
      have hshift : ⟪s - zt, ut⟫ = ⟪s - z₀, ut⟫ := by
        have hzt_z₀ : zt - z₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hztF hz₀F
        rw [show s - zt = (s - z₀) - (zt - z₀) by abel, inner_sub_left,
          (Submodule.mem_orthogonal (vectorSpan ℝ F) ut).mp hut_orth _ hzt_z₀, sub_zero]
      rw [hshift]
      by_cases hsH : s ∈ H
      · rw [inner_sub_proj_F_of_mem_H hHF.isFace.subset hFne hz₀F rfl
          (hz₀_H ▸ intrinsicInterior_subset hyz_riH) hu_span hu_orth hu_norm
          hHF.finrank_vectorSpan hsH t]
        have hu_pos : 0 < ⟪s - z₀, u⟫ := lt_of_le_of_ne (hu_nn z₀ hz₀F s hsH) fun heq ↦
          hsF ((mem_facet_iff_inner_eq_zero_of_inwardUnitNormal (hHface.convex hP.convex) hHF
            hu_span hu_orth hu_norm hu_nn hz₀F hsH).mpr heq.symm)
        positivity
      · exact h_out s hsS hsH
    have hinner_P (p : E) (hpP : p ∈ P) :
        0 ≤ ⟪p - zt, ut⟫ ∧ (p ∉ F → 0 < ⟪p - zt, ut⟫) := by
      rw [hP.convexHull_extremePoints, ← hSfin.coe_toFinset, Finset.mem_convexHull'] at hpP
      obtain ⟨c, hc_nn, hc_sum, rfl⟩ := hpP
      have hdiff : ∑ s ∈ S, c s • s - zt = ∑ s ∈ S, c s • (s - zt) := by
        nth_rw 1 [show zt = ∑ s ∈ S, c s • zt by rw [← Finset.sum_smul, hc_sum, one_smul]]
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun s _ ↦ (smul_sub (c s) s zt).symm
      have hexpr : ⟪∑ s ∈ S, c s • s - zt, ut⟫ = ∑ s ∈ S, c s * ⟪s - zt, ut⟫ := by
        rw [hdiff, sum_inner]; simp_rw [real_inner_smul_left]
      have hterm_nn (s : E) (hsS : s ∈ S) : 0 ≤ c s * ⟪s - zt, ut⟫ := by
        refine mul_nonneg (hc_nn s hsS) ?_
        by_cases hsF : s ∈ F
        · exact (hut_const s hsF).ge
        · exact (hut_pos_S s hsS hsF).le
      refine ⟨hexpr ▸ Finset.sum_nonneg hterm_nn, fun hpF ↦ ?_⟩
      let T := S.filter (fun s ↦ 0 < c s)
      have hc0 (s : E) (hsS : s ∈ S) (hsT : s ∉ T) : c s = 0 := by
        simp only [T, Finset.mem_filter, not_and, not_lt] at hsT
        exact le_antisymm (hsT hsS) (hc_nn s hsS)
      have hsumT_one : ∑ s ∈ T, c s = 1 :=
        hc_sum ▸ Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsT ↦ hc0 s hsS hsT
      have hsumT_smul : ∑ s ∈ T, c s • s = ∑ s ∈ S, c s • s :=
        Finset.sum_subset (Finset.filter_subset _ S) fun s hsS hsT ↦ by
          rw [hc0 s hsS hsT, zero_smul]
      obtain ⟨s₀, hs₀T, hs₀F⟩ : ∃ s₀ ∈ T, s₀ ∉ F := by
        by_contra hall; push Not at hall; apply hpF; rw [← hsumT_smul]
        exact (hFface.convex hP.convex).sum_mem
          (fun s hsT ↦ hc_nn s (Finset.filter_subset _ S hsT)) hsumT_one (fun s hsT ↦ hall s hsT)
      have hs₀S : s₀ ∈ S := Finset.filter_subset _ S hs₀T
      exact hexpr ▸ Finset.sum_pos' hterm_nn ⟨s₀, hs₀S,
        mul_pos (Finset.mem_filter.mp hs₀T).2 (hut_pos_S s₀ hs₀S hs₀F)⟩
    refine Subset.antisymm (fun x hxF ↦ ⟨hFface.subset hxF, fun p hpP ↦ ?_⟩) fun p hp_supp ↦ ?_
    · have h0 := hut_const x hxF; have hnn := (hinner_P p hpP).1
      rw [inner_sub_left] at h0 hnn; rw [inner_neg_right, inner_neg_right]; linarith
    · by_contra hpF
      have hle : ⟪zt, -ut⟫ ≤ ⟪p, -ut⟫ := hp_supp.2 zt (hFface.subset hztF)
      have hlt := (hinner_P p hp_supp.1).2 hpF
      rw [inner_sub_left] at hlt; rw [inner_neg_right, inner_neg_right] at hle; linarith
  have hut_ri : (y₀ + t • w) - faceOrthProj F (y₀ + t • w) ∈
      intrinsicInterior ℝ (innerNormalCone P F) := by
    rw [mem_intrinsicInterior_innerNormalCone_iff hP hFface hFne]
    simpa [neg_sub] using hsuppF
  rw [(interior_activeRegion_eq hP hF).1]
  exact ⟨⟨_, hut_ri, _, hproj, sub_add_cancel _ _⟩, htP⟩

private lemma singleSheetPoint_near_H_pos {P F H : Set E} {y₀ : E} (hP : Convex.IsPolytope P)
    (hy₀ : IsSingleSheetPoint P F H y₀) {u : E} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫) {w : E} (hw : 0 < ⟪w, u⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), y₀ + t • w ∈ interior (activeRegion P H) := by
  obtain ⟨_, hH, hHF, hy₀int, hz_eq, hz_riF, hyz_riH, _⟩ := hy₀
  obtain ⟨hHface, hHne, -⟩ := mem_properFaces_iff.mp hH
  let z₀ := faceOrthProj F y₀
  have hz₀F : z₀ ∈ F := intrinsicInterior_subset hz_riF
  have hz₀_H : faceOrthProj H y₀ = z₀ := hz_eq
  let pF := (vectorSpan ℝ F).starProjection w
  let pH := (vectorSpan ℝ H).starProjection w
  have hdecomp : pH - pF = ⟪w, u⟫ • u :=
    starProjection_mem_subspace_decomposition hHF.isFace.subset hu_span hu_orth hu_norm
      hHF.finrank_vectorSpan
  have hev_cone : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (y₀ + t • w) - faceOrthProj H (y₀ + t • w) ∈
        intrinsicInterior ℝ (innerNormalCone P H) := by
    have hform (t : ℝ) :
        (y₀ + t • w) - faceOrthProj H (y₀ + t • w) = (y₀ - z₀) + t • (w - pH) := by
      rw [faceOrthProj_add_smul hHne (hHF.isFace.subset hz₀F) hz₀_H w t]; module
    simp_rw [hform]
    have hdir := mem_direction_innerNormalCone hP hHface hHne
      (Submodule.sub_starProjection_mem_orthogonal w)
    exact (eventually_add_smul_mem_intrinsicInterior (hz₀_H ▸ hyz_riH) hdir).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨q₀, hq₀⟩ := Set.Nonempty.intrinsicInterior (hHface.convex hP.convex) hHne
  have hq₀H : q₀ ∈ H := intrinsicInterior_subset hq₀
  let v₀ := (vectorSpan ℝ F).starProjection (q₀ - z₀)
  have hq₀_proj : (vectorSpan ℝ H).starProjection (q₀ - z₀) = q₀ - z₀ :=
    Submodule.starProjection_eq_self_iff.mpr (vsub_mem_vectorSpan ℝ hq₀H (hHF.isFace.subset hz₀F))
  have hq₀_decomp : (q₀ - z₀) - v₀ = ⟪q₀ - z₀, u⟫ • u := by
    dsimp only [v₀]; nth_rw 1 [← hq₀_proj]
    exact starProjection_mem_subspace_decomposition hHF.isFace.subset hu_span hu_orth hu_norm
      hHF.finrank_vectorSpan
  have hα_pos : 0 < ⟪q₀ - z₀, u⟫ :=
    inner_sub_pos_of_mem_intrinsicInterior_of_inwardNormal hHF hu_span hu_norm hu_nn hz₀F hq₀
  let α := ⟪q₀ - z₀, u⟫
  let c := ⟪w, u⟫
  let ξ : E := pF - (c * α⁻¹) • v₀
  have hξ_dir : ξ ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    exact (vectorSpan ℝ F).sub_mem (starProjection_mem' _ _)
      ((vectorSpan ℝ F).smul_mem _ (starProjection_mem' _ _))
  have hev_F : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), z₀ + (t * (1 - t * c * α⁻¹)⁻¹) • ξ ∈ F := by
    have hinv : ContinuousAt (fun t : ℝ ↦ (1 - t * c * α⁻¹)⁻¹) 0 :=
      (continuousAt_const.sub ((continuousAt_id.mul continuousAt_const).mul
        continuousAt_const)).inv₀ (by norm_num)
    have hmul : ContinuousAt (fun t : ℝ ↦ t * (1 - t * c * α⁻¹)⁻¹) 0 :=
      continuousAt_id.mul hinv
    have hs_tend : Tendsto (fun t : ℝ ↦ t * (1 - t * c * α⁻¹)⁻¹) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hmul.tendsto
    exact hs_tend.eventually
      (TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz_riF hξ_dir)
  have hev_lt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * c * α⁻¹ < 1 :=
    nhdsWithin_le_nhds <|
      ((continuous_id.mul continuous_const).mul continuous_const).continuousAt.eventually_lt
        continuousAt_const (by simp)
  have hev_intP : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y₀ + t • w ∈ interior P :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (by simpa using isOpen_interior.mem_nhds hy₀int)
  filter_upwards [hev_cone, hev_F.filter_mono nhdsWithin_le_nhds,
    hev_intP.filter_mono nhdsWithin_le_nhds, hev_lt,
    self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t hcone hztF htP hlam_lt ht_pos
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  let lam : ℝ := t * c * α⁻¹
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have h1lam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt
  let zt : E := z₀ + (t * (1 - lam)⁻¹) • ξ
  have hproj_eq : faceOrthProj H (y₀ + t • w) = (1 - lam) • zt + lam • q₀ := by
    rw [faceOrthProj_add_smul hHne (hHF.isFace.subset hz₀F) hz₀_H w t]
    change z₀ + t • pH = (1 - lam) • zt + lam • q₀
    have hpH_eq : pH = pF + c • u := by rw [← hdecomp]; abel
    have hu_eq : u = α⁻¹ • ((q₀ - z₀) - v₀) := by
      rw [hq₀_decomp, smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    have hsmul_ξ : (1 - lam) • (t * (1 - lam)⁻¹) • ξ = t • ξ := by
      rw [smul_smul, show (1 - lam) * (t * (1 - lam)⁻¹) = t by field_simp [h1lam_pos.ne']]
    rw [hpH_eq, hu_eq]
    calc z₀ + t • (pF + c • α⁻¹ • ((q₀ - z₀) - v₀))
        = (1 - lam) • z₀ + t • ξ + lam • q₀ := by
          dsimp [ξ, lam]; simp only [smul_add, smul_sub, smul_smul, mul_assoc]; module
      _ = (1 - lam) • z₀ + (1 - lam) • (t * (1 - lam)⁻¹) • ξ + lam • q₀ := by rw [hsmul_ξ]
      _ = (1 - lam) • zt + lam • q₀ := by dsimp [zt]; rw [smul_add]
  have hproj_riH : faceOrthProj H (y₀ + t • w) ∈ intrinsicInterior ℝ H := by
    rw [hproj_eq]
    have hcv := hHface.convex hP.convex
    exact hcv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
      hq₀ (subset_intrinsicClosure (hHF.isFace.subset hztF))
      ⟨lam, 1 - lam, hlam_pos, h1lam_pos, add_sub_cancel lam 1, add_comm _ _⟩
  rw [(interior_activeRegion_eq hP hH).1]
  exact ⟨⟨_, hcone, _, hproj_riH, sub_add_cancel _ _⟩, htP⟩

private lemma singleSheetPoint_notMem_neg {P F H : Set E} {y₀ : E} (hP : Convex.IsPolytope P)
    (hy₀ : IsSingleSheetPoint P F H y₀) {u : E} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫) {w : E} (hw : ⟪w, u⟫ < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      y₀ + t • w ∉ closure (activeRegion P F) ∧ y₀ + t • w ∉ closure (activeRegion P H) := by
  obtain ⟨hF, hH, hHF, _, hz_eq, hz_riF, hyz_riH, _⟩ := hy₀
  obtain ⟨hFface, hFne, -⟩ := mem_properFaces_iff.mp hF
  obtain ⟨hHface, hHne, -⟩ := mem_properFaces_iff.mp hH
  let z₀ := faceOrthProj F y₀
  have hz₀F : z₀ ∈ F := intrinsicInterior_subset hz_riF
  have hz₀_H : faceOrthProj H y₀ = z₀ := hz_eq
  obtain ⟨q₀, hq₀⟩ := Set.Nonempty.intrinsicInterior (hHface.convex hP.convex) hHne
  have hq₀H : q₀ ∈ H := intrinsicInterior_subset hq₀
  have hα_pos : 0 < ⟪q₀ - z₀, u⟫ :=
    inner_sub_pos_of_mem_intrinsicInterior_of_inwardNormal hHF hu_span hu_norm hu_nn hz₀F hq₀
  have hcl_sub (K : Set E) (hK : Convex.IsFace P K) :
      closure (activeRegion P K) ⊆ activeRegionHull P K := by
    have hsub : activeRegion P K ⊆ activeRegionHull P K := by
      rw [activeRegion_eq_activeRegionHull_inter_interior]; exact inter_subset_left
    exact (closure_mono hsub).trans
      (isClosed_activeRegionHull P (hK.isCompact hP.isCompact)).closure_eq.le
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht_pos
  replace ht_pos : 0 < t := mem_Ioi.mp ht_pos
  constructor
  · intro hcl
    obtain ⟨hproj, hcone⟩ := mem_activeRegionHull_iff_faceOrthProj.mp (hcl_sub F hFface hcl)
    rw [projectsTo_def] at hproj
    let zt := faceOrthProj F (y₀ + t • w)
    let ut := (y₀ + t • w) - zt
    have hut_orth : ut ∈ (vectorSpan ℝ F)ᗮ := sub_faceOrthProj_mem_orthogonal_vectorSpan hFne _
    have hval : ⟪q₀ - zt, ut⟫ = t * ⟪w, u⟫ * ⟪q₀ - z₀, u⟫ := by
      have hzt_z₀ : zt - z₀ ∈ vectorSpan ℝ F := vsub_mem_vectorSpan ℝ hproj hz₀F
      rw [show q₀ - zt = (q₀ - z₀) - (zt - z₀) by abel, inner_sub_left,
        (Submodule.mem_orthogonal (vectorSpan ℝ F) ut).mp hut_orth _ hzt_z₀, sub_zero]
      exact inner_sub_proj_F_of_mem_H hHF.isFace.subset hFne hz₀F rfl
        (hz₀_H ▸ intrinsicInterior_subset hyz_riH) hu_span hu_orth hu_norm
        hHF.finrank_vectorSpan hq₀H t
    have hnn : 0 ≤ ⟪q₀ - zt, ut⟫ :=
      (mem_innerNormalCone_iff hFface.subset).mp hcone zt hproj q₀ (hHface.subset hq₀H)
    have hneg : t * ⟪w, u⟫ * ⟪q₀ - z₀, u⟫ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg ht_pos hw) hα_pos
    linarith
  · intro hcl
    obtain ⟨hproj, -⟩ := mem_activeRegionHull_iff_faceOrthProj.mp (hcl_sub H hHface hcl)
    rw [projectsTo_def, faceOrthProj_add_smul hHne (hHF.isFace.subset hz₀F) hz₀_H w t] at hproj
    have hnn : 0 ≤ ⟪(z₀ + t • (vectorSpan ℝ H).starProjection w) - z₀, u⟫ :=
      hu_nn z₀ hz₀F _ hproj
    have hpu : ⟪(vectorSpan ℝ H).starProjection w, u⟫ = ⟪w, u⟫ := by
      have horth := Submodule.starProjection_inner_eq_zero (K := vectorSpan ℝ H) w u hu_span
      rw [inner_sub_left] at horth; linarith
    rw [add_sub_cancel_left, real_inner_smul_left, hpu] at hnn
    nlinarith

end

/-- **Codimension-1 sheet-crossing birth-death**
(`\label{PropBirthDeath}` & `\label{PropBifurc}`):
crossing a clean single-sheet point `y₀ ∈ interior P` separating incident faces `F` and `H`
(`Convex.IsFacet H F`) along any vector `w` with `0 < ⟪w, u⟫` yields generic nearby points
`y' = y₀ + t • w` and `y'' = y₀ - t • w` in `interior P \ bifurcationSet P` whose normal counts
satisfy `normalCount P y' = normalCount P y₀ + 1`, `normalCount P y'' + 1 = normalCount P y₀`, and
`normalCount P y' = normalCount P y'' + 2`, while `criticalCountOfIndex` jumps by `1` at
`morseIndexOfFace n H` and `morseIndexOfFace n F = morseIndexOfFace n H + 1`. -/
theorem birthDeath_across_single_sheet {n : ℕ}
    {P F H : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : IsSingleSheetPoint P F H y₀)
    {u : EuclideanSpace ℝ (Fin n)} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, u⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      let y' := y₀ + t • w
      let y'' := y₀ - t • w
      y' ∈ interior P \ bifurcationSet P ∧
      y'' ∈ interior P \ bifurcationSet P ∧
      morseIndexOfFace n F = morseIndexOfFace n H + 1 ∧
      normalCount P y' = normalCount P y₀ + 1 ∧
      normalCount P y'' + 1 = normalCount P y₀ ∧
      normalCount P y' = normalCount P y'' + 2 ∧
      criticalCountOfIndex P y' (morseIndexOfFace n H) =
        criticalCountOfIndex P y'' (morseIndexOfFace n H) + 1 ∧
      criticalCountOfIndex P y' (morseIndexOfFace n F) =
        criticalCountOfIndex P y'' (morseIndexOfFace n F) + 1 ∧
      (∀ k, k ≠ morseIndexOfFace n H → k ≠ morseIndexOfFace n F →
        criticalCountOfIndex P y' k = criticalCountOfIndex P y'' k) := by
  classical
  obtain ⟨hF, hH, hHF, hy₀int, hz_eq, hz_riF, hyz_riH, hy₀_other⟩ := hy₀
  obtain ⟨hFface, -, hFneP⟩ := mem_properFaces_iff.mp hF
  have hFneH : F ≠ H := hHF.ne
  have hmorse : morseIndexOfFace n F = morseIndexOfFace n H + 1 := by
    have hdimH_lt : Module.finrank ℝ (vectorSpan ℝ H) < n := by
      refine lt_of_le_of_ne ((Submodule.finrank_le _).trans_eq finrank_euclideanSpace_fin)
        fun heq ↦ ?_
      have htop : vectorSpan ℝ H = ⊤ :=
        Submodule.eq_top_of_finrank_eq (heq.trans finrank_euclideanSpace_fin.symm)
      have horth :=
        innerNormalCone_subset_orthogonal_vectorSpan P H (intrinsicInterior_subset hyz_riH)
      rw [htop, Submodule.top_orthogonal_eq_bot, SetLike.mem_coe, Submodule.mem_bot,
        sub_eq_zero, hz_eq] at horth
      exact hFneP (face_eq_of_mem_intrinsicInterior hFface (intrinsicInterior_subset hz_riF)
        (interior_subset_intrinsicInterior (horth ▸ hy₀int)))
    have hfac := hHF.finrank_vectorSpan
    rw [morseIndexOfFace_def, morseIndexOfFace_def]; omega
  let 𝒜₀ : Set (Set (EuclideanSpace ℝ (Fin n))) :=
    {K ∈ properFaces P | K ≠ F ∧ K ≠ H ∧ y₀ ∈ activeRegion P K}
  have h𝒜₀_fin : 𝒜₀.Finite := (finite_properFaces hP).subset fun _ h ↦ h.1
  have hF_not_𝒜₀ : F ∉ 𝒜₀ := fun h ↦ h.2.1 rfl
  have hH_not_𝒜₀ : H ∉ 𝒜₀ := fun h ↦ h.2.2.1 rfl
  let z₀ := faceOrthProj F y₀
  have hz₀F : z₀ ∈ F := intrinsicInterior_subset hz_riF
  have hz₀_nb : z₀ ∈ normalBases P y₀ := by
    rw [mem_normalBases_iff, isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
      hFface hFneP hy₀int hz_riF]
    exact innerNormalCone_antitone P hHF.isFace.subset (hz_eq ▸ intrinsicInterior_subset hyz_riH)
  have hbij_y₀ : Set.BijOn (Convex.minimalFace P) (normalBases P y₀) (insert F 𝒜₀) := by
    refine ⟨fun z hz ↦ ?_, injOn_minimalFace_normalBases hP, ?_⟩
    · have hz_nb : IsNormalBase P y₀ z := mem_normalBases_iff.mp hz
      have hzP : z ∈ P :=
        hP.isCompact.isClosed.closure_eq ▸ ((isNormalBase_def P y₀ z).mp hz_nb).1.1
      have hK := mapsTo_minimalFace_normalBases hP hy₀int hz
      obtain ⟨hKface, -, hKneP⟩ := mem_properFaces_iff.mp hK
      have hri := Convex.mem_intrinsicInterior_minimalFace hP hzP
      have hcone := (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
        hKface hKneP hy₀int hri).mp hz_nb
      have hyK : y₀ ∈ activeRegion P (Convex.minimalFace P z) :=
        mem_activeRegion_iff.mpr ⟨hy₀int, z, intrinsicInterior_subset hri, hcone⟩
      by_cases hKF : Convex.minimalFace P z = F
      · exact hKF ▸ mem_insert F 𝒜₀
      · have hKH : Convex.minimalFace P z ≠ H := by
          intro heq
          have hz_eq' : z = z₀ :=
            (eq_faceOrthProj_of_mem_innerNormalCone (heq ▸ intrinsicInterior_subset hri)
              (heq ▸ hcone)).trans hz_eq
          exact hFneH (face_eq_of_mem_intrinsicInterior hHF.isFace hz₀F (hz_eq' ▸ heq ▸ hri))
        exact mem_insert_of_mem F ⟨hK, hKF, hKH, hyK⟩
    · rintro K (rfl | ⟨hK, hKF, hKH, hyK⟩)
      · exact ⟨z₀, hz₀_nb,
          ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hFface
            (hFface.subset hz₀F)).mpr hz_riF).symm⟩
      · have hyK_int : y₀ ∈ interior (activeRegion P K) := by
          by_contra hni; exact hy₀_other K hK hKF hKH ⟨subset_closure hyK, hni⟩
        rw [← (interior_activeRegion_eq hP hK).2] at hyK_int
        obtain ⟨-, z, hz_ri, hb⟩ := mem_activeRegionIntrinsic_iff.mp (interior_subset hyK_int)
        obtain ⟨hKface, -, -⟩ := mem_properFaces_iff.mp hK
        exact ⟨z, mem_normalBases_iff.mpr hb,
          ((Convex.eq_minimalFace_iff_mem_intrinsicInterior hP hKface
            (hKface.subset (intrinsicInterior_subset hz_ri))).mpr hz_ri).symm⟩
  have hnc_y₀ : normalCount P y₀ = 𝒜₀.ncard + 1 := by
    rw [normalCount_def, hbij_y₀.ncard_eq, Set.ncard_insert_of_notMem hF_not_𝒜₀ h𝒜₀_fin]
  have hy₀_copy : IsSingleSheetPoint P F H y₀ :=
    ⟨hF, hH, hHF, hy₀int, hz_eq, hz_riF, hyz_riH, hy₀_other⟩
  have hev_F_pos := singleSheetPoint_near_F_pos hP hy₀_copy hu_span hu_orth hu_norm hu_nn hw
  have hev_H_pos := singleSheetPoint_near_H_pos hP hy₀_copy hu_span hu_orth hu_norm hu_nn hw
  have hev_neg := singleSheetPoint_notMem_neg hP hy₀_copy hu_span hu_orth hu_norm hu_nn
    (show ⟪-w, u⟫ < 0 by rw [inner_neg_left]; linarith)
  have hev_intP_neg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), y₀ - t • w ∈ interior P :=
    nhdsWithin_le_nhds <|
      (continuous_const.sub (continuous_id.smul continuous_const)).continuousAt.eventually
        (by simpa using isOpen_interior.mem_nhds hy₀int)
  let PfFin := (finite_properFaces hP).toFinset
  have hev_other : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), ∀ K ∈ PfFin, K ≠ F → K ≠ H →
      y₀ + t • w ∉ frontier (activeRegion P K) ∧ y₀ - t • w ∉ frontier (activeRegion P K) ∧
      (y₀ + t • w ∈ activeRegion P K ↔ y₀ ∈ activeRegion P K) ∧
      (y₀ - t • w ∈ activeRegion P K ↔ y₀ ∈ activeRegion P K) := by
    rw [Filter.eventually_all_finset]
    intro K hK
    by_cases hKF : K = F
    · exact Filter.Eventually.of_forall fun _ hne _ ↦ False.elim (hne hKF)
    · by_cases hKH : K = H
      · exact Filter.Eventually.of_forall fun _ _ hne ↦ False.elim (hne hKH)
      · have hnot := hy₀_other K ((finite_properFaces hP).mem_toFinset.mp hK) hKF hKH
        have hev_y : ∀ᶠ y in 𝓝 y₀,
            y ∉ frontier (activeRegion P K) ∧ (y ∈ activeRegion P K ↔ y₀ ∈ activeRegion P K) :=
          Filter.Eventually.and (isClosed_frontier.isOpen_compl.mem_nhds hnot)
            (eventually_mem_activeRegion_iff_of_notMem_frontier' hnot)
        have ht_side (v : EuclideanSpace ℝ (Fin n)) : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
            y₀ + t • v ∉ frontier (activeRegion P K) ∧
            (y₀ + t • v ∈ activeRegion P K ↔ y₀ ∈ activeRegion P K) := by
          refine nhdsWithin_le_nhds ?_
          have hc : ContinuousAt (fun t : ℝ ↦ y₀ + t • v) 0 :=
            (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
          exact (by simpa only [zero_smul, add_zero] using hc.tendsto :
            Tendsto (fun t : ℝ ↦ y₀ + t • v) (𝓝 0) (𝓝 y₀)).eventually hev_y
        filter_upwards [ht_side w, ht_side (-w)] with t ht1 ht2 _ _
        rw [show y₀ - t • w = y₀ + t • (-w) by module]
        exact ⟨ht1.1, ht2.1, ht1.2, ht2.2⟩
  filter_upwards [hev_F_pos, hev_H_pos, hev_neg, hev_intP_neg, hev_other] with
      t htF htH htneg htPneg htother
  have ht_pos_F : y₀ + t • w ∈ activeRegion P F := interior_subset htF
  have ht_pos_H : y₀ + t • w ∈ activeRegion P H := interior_subset htH
  have ht_pos_intP : y₀ + t • w ∈ interior P := (mem_activeRegion_iff.mp ht_pos_F).1
  rw [show y₀ + t • (-w) = y₀ - t • w by rw [smul_neg, sub_eq_add_neg]] at htneg
  have ht_pos_nbif : y₀ + t • w ∉ bifurcationSet P := by
    rw [mem_bifurcationSet_iff]; rintro ⟨K, hK, hfr⟩
    by_cases hKF : K = F
    · exact hfr.2 (hKF ▸ htF)
    · by_cases hKH : K = H
      · exact hfr.2 (hKH ▸ htH)
      · exact (htother K ((finite_properFaces hP).mem_toFinset.mpr hK) hKF hKH).1 hfr
  have ht_neg_nbif : y₀ - t • w ∉ bifurcationSet P := by
    rw [mem_bifurcationSet_iff]; rintro ⟨K, hK, hfr⟩
    by_cases hKF : K = F
    · exact htneg.1 (frontier_subset_closure (hKF ▸ hfr))
    · by_cases hKH : K = H
      · exact htneg.2 (frontier_subset_closure (hKH ▸ hfr))
      · exact (htother K ((finite_properFaces hP).mem_toFinset.mpr hK) hKF hKH).2.1 hfr
  have hS_pos : {K ∈ properFaces P | y₀ + t • w ∈ activeRegion P K} = insert F (insert H 𝒜₀) := by
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨hK, hyK⟩
      by_cases hKF : K = F
      · exact Or.inl hKF
      · by_cases hKH : K = H
        · exact Or.inr (Or.inl hKH)
        · exact Or.inr (Or.inr ⟨hK, hKF, hKH,
            (htother K ((finite_properFaces hP).mem_toFinset.mpr hK) hKF hKH).2.2.1.mp hyK⟩)
    · rintro (rfl | rfl | ⟨hK, hKF, hKH, hyK⟩)
      exacts [⟨hF, ht_pos_F⟩, ⟨hH, ht_pos_H⟩,
        ⟨hK, (htother K ((finite_properFaces hP).mem_toFinset.mpr hK) hKF hKH).2.2.1.mpr hyK⟩]
  have hS_neg : {K ∈ properFaces P | y₀ - t • w ∈ activeRegion P K} = 𝒜₀ := by
    ext K; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨hK, hyK⟩ ↦ ?_, fun ⟨hK, hKF, hKH, hyK⟩ ↦
      ⟨hK, (htother K ((finite_properFaces hP).mem_toFinset.mpr hK) hKF hKH).2.2.2.mpr hyK⟩⟩
    have hKF : K ≠ F := fun h ↦ htneg.1 (subset_closure (h ▸ hyK))
    have hKH : K ≠ H := fun h ↦ htneg.2 (subset_closure (h ▸ hyK))
    exact ⟨hK, hKF, hKH,
      (htother K ((finite_properFaces hP).mem_toFinset.mpr hK) hKF hKH).2.2.2.mp hyK⟩
  have hpos_mem : y₀ + t • w ∈ interior P \ bifurcationSet P := ⟨ht_pos_intP, ht_pos_nbif⟩
  have hneg_mem : y₀ - t • w ∈ interior P \ bifurcationSet P := ⟨htPneg, ht_neg_nbif⟩
  have hnc_pos : normalCount P (y₀ + t • w) = 𝒜₀.ncard + 2 := by
    rw [normalCount_eq_ncard_active_properFaces hP hpos_mem, hS_pos,
      Set.ncard_insert_of_notMem (by simp [hFneH, hF_not_𝒜₀]) (h𝒜₀_fin.insert H),
      Set.ncard_insert_of_notMem hH_not_𝒜₀ h𝒜₀_fin]
  have hnc_neg : normalCount P (y₀ - t • w) = 𝒜₀.ncard := by
    rw [normalCount_eq_ncard_active_properFaces hP hneg_mem, hS_neg]
  let 𝒜k (k : ℕ) := {K ∈ 𝒜₀ | morseIndexOfFace n K = k}
  have hcrit_pos (k : ℕ) :
      {K ∈ properFaces P | y₀ + t • w ∈ activeRegion P K ∧ morseIndexOfFace n K = k} =
        {K ∈ insert F (insert H 𝒜₀) | morseIndexOfFace n K = k} := by
    ext K; have h := Set.ext_iff.mp hS_pos K; simp only [Set.mem_ofPred_eq] at h ⊢; tauto
  have hcrit_H : {K ∈ insert F (insert H 𝒜₀) | morseIndexOfFace n K = morseIndexOfFace n H} =
      insert H (𝒜k (morseIndexOfFace n H)) := by
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, 𝒜k]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | hm, hid⟩ <;> [omega; exact Or.inl rfl; exact Or.inr ⟨hm, hid⟩]
    · rintro (rfl | ⟨hm, hid⟩) <;>
        [exact ⟨Or.inr (Or.inl rfl), rfl⟩; exact ⟨Or.inr (Or.inr hm), hid⟩]
  have hcrit_F : {K ∈ insert F (insert H 𝒜₀) | morseIndexOfFace n K = morseIndexOfFace n F} =
      insert F (𝒜k (morseIndexOfFace n F)) := by
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, 𝒜k]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | hm, hid⟩ <;> [exact Or.inl rfl; omega; exact Or.inr ⟨hm, hid⟩]
    · rintro (rfl | ⟨hm, hid⟩) <;> [exact ⟨Or.inl rfl, rfl⟩; exact ⟨Or.inr (Or.inr hm), hid⟩]
  have hcrit_other (k : ℕ) (hkH : k ≠ morseIndexOfFace n H) (hkF : k ≠ morseIndexOfFace n F) :
      {K ∈ insert F (insert H 𝒜₀) | morseIndexOfFace n K = k} = 𝒜k k := by
    ext K; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, 𝒜k]
    refine ⟨?_, fun ⟨hm, hid⟩ ↦ ⟨Or.inr (Or.inr hm), hid⟩⟩
    rintro ⟨rfl | rfl | hm, hid⟩ <;>
      [exact False.elim (hkF hid.symm); exact False.elim (hkH hid.symm); exact ⟨hm, hid⟩]
  have hcrit_neg (k : ℕ) :
      {K ∈ properFaces P | y₀ - t • w ∈ activeRegion P K ∧ morseIndexOfFace n K = k} =
        𝒜k k := by
    ext K; have h := Set.ext_iff.mp hS_neg K; simp only [Set.mem_ofPred_eq, 𝒜k] at h ⊢; tauto
  refine ⟨hpos_mem, hneg_mem, hmorse, by omega, by omega, by omega, ?_, ?_, ?_⟩
  · rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hpos_mem (morseIndexOfFace n H),
      criticalCountOfIndex_eq_ncard_active_properFaces hP hneg_mem (morseIndexOfFace n H),
      hcrit_pos, hcrit_H, hcrit_neg]
    exact Set.ncard_insert_of_notMem (fun h ↦ hH_not_𝒜₀ h.1) (h𝒜₀_fin.subset fun _ h ↦ h.1)
  · rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hpos_mem (morseIndexOfFace n F),
      criticalCountOfIndex_eq_ncard_active_properFaces hP hneg_mem (morseIndexOfFace n F),
      hcrit_pos, hcrit_F, hcrit_neg]
    exact Set.ncard_insert_of_notMem (fun h ↦ hF_not_𝒜₀ h.1) (h𝒜₀_fin.subset fun _ h ↦ h.1)
  · intro k hkH hkF
    rw [criticalCountOfIndex_eq_ncard_active_properFaces hP hpos_mem k,
      criticalCountOfIndex_eq_ncard_active_properFaces hP hneg_mem k,
      hcrit_pos k, hcrit_other k hkH hkF, hcrit_neg k]

/-- **3D blue-sheet bifurcation (`\label{PropBirthDeath}` & `\label{PropBifurc}`)**: crossing a
blue sheet (`dim H = 2`, `dim F = 1`) creates/annihilates one local minimum (`index = 0`) and one
index-1 saddle (`index = 1`) while leaving maxima (`index = 2`) unchanged. -/
theorem birthDeath_blue_sheet
    {P F H : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : IsSingleSheetPoint P F H y₀)
    (hHdim : Module.finrank ℝ (vectorSpan ℝ H) = 2)
    {u : EuclideanSpace ℝ (Fin 3)} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 < ⟪w, u⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      let y' := y₀ + t • w
      let y'' := y₀ - t • w
      y' ∈ interior P \ bifurcationSet P ∧
      y'' ∈ interior P \ bifurcationSet P ∧
      normalCount P y' = normalCount P y'' + 2 ∧
      criticalCountOfIndex P y' 0 = criticalCountOfIndex P y'' 0 + 1 ∧
      criticalCountOfIndex P y' 1 = criticalCountOfIndex P y'' 1 + 1 ∧
      criticalCountOfIndex P y' 2 = criticalCountOfIndex P y'' 2 := by
  have hIdxH : morseIndexOfFace 3 H = 0 := by rw [morseIndexOfFace_def, hHdim]
  have hIdxF : morseIndexOfFace 3 F = 1 := by
    have hfac := hy₀.2.2.1.finrank_vectorSpan
    rw [morseIndexOfFace_def]; omega
  filter_upwards [birthDeath_across_single_sheet hP hy₀ hu_span hu_orth hu_norm hu_nn hw] with
    t ht
  rw [hIdxH, hIdxF] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2 2 (by decide) (by decide)⟩

/-- **3D red-sheet bifurcation (`\label{PropBirthDeath}` & `\label{PropBifurc}`)**: crossing a
red sheet (`dim H = 1`, `dim F = 0`) creates/annihilates one index-1 saddle (`index = 1`) and one
local maximum (`index = 2`) while leaving minima (`index = 0`) unchanged. -/
theorem birthDeath_red_sheet
    {P F H : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin 3)} (hy₀ : IsSingleSheetPoint P F H y₀)
    (hHdim : Module.finrank ℝ (vectorSpan ℝ H) = 1)
    {u : EuclideanSpace ℝ (Fin 3)} (hu_span : u ∈ vectorSpan ℝ H)
    (hu_orth : u ∈ (vectorSpan ℝ F)ᗮ) (hu_norm : ‖u‖ = 1)
    (hu_nn : ∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : 0 < ⟪w, u⟫) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      let y' := y₀ + t • w
      let y'' := y₀ - t • w
      y' ∈ interior P \ bifurcationSet P ∧
      y'' ∈ interior P \ bifurcationSet P ∧
      normalCount P y' = normalCount P y'' + 2 ∧
      criticalCountOfIndex P y' 1 = criticalCountOfIndex P y'' 1 + 1 ∧
      criticalCountOfIndex P y' 2 = criticalCountOfIndex P y'' 2 + 1 ∧
      criticalCountOfIndex P y' 0 = criticalCountOfIndex P y'' 0 := by
  have hIdxH : morseIndexOfFace 3 H = 1 := by rw [morseIndexOfFace_def, hHdim]
  have hIdxF : morseIndexOfFace 3 F = 2 := by
    have hfac := hy₀.2.2.1.finrank_vectorSpan
    rw [morseIndexOfFace_def]; omega
  filter_upwards [birthDeath_across_single_sheet hP hy₀ hu_span hu_orth hu_norm hu_nn hw] with
    t ht
  rw [hIdxH, hIdxF] at ht
  exact ⟨ht.1, ht.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.2 0 (by decide) (by decide)⟩

private def intToEuc3 (q : Fin 3 → ℤ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun k ↦ (q k : ℝ))

private lemma intToEuc3_add (a b : Fin 3 → ℤ) :
    intToEuc3 a + intToEuc3 b = intToEuc3 (a + b) := by ext k; simp [intToEuc3]

private lemma intToEuc3_sub (a b : Fin 3 → ℤ) :
    intToEuc3 a - intToEuc3 b = intToEuc3 (a - b) := by ext k; simp [intToEuc3]

private lemma intToEuc3_smul (r : ℤ) (a : Fin 3 → ℤ) :
    (r : ℝ) • intToEuc3 a = intToEuc3 (r • a) := by ext k; simp [intToEuc3]

private lemma intToEuc3_sum_smul (w : Fin 4 → ℤ) (q : Fin 4 → Fin 3 → ℤ) :
    ∑ k : Fin 4, (w k : ℝ) • intToEuc3 (q k) = intToEuc3 (∑ k : Fin 4, w k • q k) := by
  simp only [Fin.sum_univ_four, intToEuc3_smul, intToEuc3_add]

private lemma intToEuc3_inner (a b : Fin 3 → ℤ) :
    ⟪intToEuc3 a, intToEuc3 b⟫ = ((dotProduct a b : ℤ) : ℝ) := by
  rw [PiLp.inner_apply]
  simp only [intToEuc3, dotProduct, RCLike.inner_apply, conj_trivial, Int.cast_sum, Int.cast_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

private def tetVertZ : Fin 4 → Fin 3 → ℤ :=
  ![ ![0, 0, 0], ![1, 1, 0], ![0, 2, 0], ![-1, 1, 1] ]

private def tetY₀4Z : Fin 3 → ℤ := ![0, 4, 1]

private def tetCoord2Z (i : Fin 4) (x : Fin 3 → ℤ) : ℤ :=
  match i with
  | 0 => 2 - x 0 - x 1 - 2 * x 2
  | 1 => 2 * (x 0 + x 2)
  | 2 => x 1 - x 0 - 2 * x 2
  | 3 => 2 * x 2

private def tetDenZ (J : Finset (Fin 4)) : ℤ :=
  if J = {0} ∨ J = {1} ∨ J = {2} ∨ J = {3} then 1
  else if J = {0, 1} ∨ J = {1, 2} then 2
  else if J = {1, 3} then 20
  else if J = {0, 2, 3} then 16
  else 12

private def tetWeightZ (J : Finset (Fin 4)) : Fin 4 → ℤ :=
  if J = {0} then ![1, 0, 0, 0]
  else if J = {1} then ![0, 1, 0, 0]
  else if J = {2} then ![0, 0, 1, 0]
  else if J = {3} then ![0, 0, 0, 1]
  else if J = {0, 1} then ![1, 1, 0, 0]
  else if J = {0, 3} then ![7, 0, 0, 5]
  else if J = {1, 2} then ![0, 1, 1, 0]
  else if J = {1, 3} then ![0, 11, 0, 9]
  else if J = {2, 3} then ![0, 0, 7, 5]
  else if J = {0, 1, 3} then ![1, 6, 0, 5]
  else if J = {0, 2, 3} then ![7, 0, 7, 2]
  else ![0, 6, 1, 5]

private def tetV : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 1, 0],
    WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![-1, 1, 1]]

private def tetP : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (Set.range tetV)
private def tetH : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ {tetV 0, tetV 1, tetV 2}
private def tetF : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ {tetV 0, tetV 2}
private noncomputable def tetY₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1 / 4]
private def tetU : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]

private noncomputable def tetC (i : Fin 4) : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] ℝ :=
  { toFun := fun x ↦ match i with
      | 0 => (2 - x 0 - x 1 - 2 * x 2) / 2
      | 1 => x 0 + x 2
      | 2 => (x 1 - x 0 - 2 * x 2) / 2
      | 3 => x 2
    linear :=
      { toFun := fun x ↦ match i with
          | 0 => (-x 0 - x 1 - 2 * x 2) / 2
          | 1 => x 0 + x 2
          | 2 => (x 1 - x 0 - 2 * x 2) / 2
          | 3 => x 2
        map_add' := fun x y ↦ by fin_cases i <;> simp <;> ring
        map_smul' := fun r x ↦ by fin_cases i <;> simp <;> ring }
    map_vadd' := fun p w ↦ by fin_cases i <;> simp <;> ring }

private lemma tetV_eq_int (i : Fin 4) : tetV i = intToEuc3 (tetVertZ i) := by
  ext k; fin_cases i <;> fin_cases k <;> simp [tetV, intToEuc3, tetVertZ]

private lemma tetY₀_smul4 : (4 : ℝ) • tetY₀ = intToEuc3 tetY₀4Z := by
  ext k; fin_cases k <;> simp [tetY₀, intToEuc3, tetY₀4Z]

private lemma tetC_cont (i : Fin 4) : Continuous (tetC i) := by
  fin_cases i <;> dsimp [tetC] <;> fun_prop

private lemma tetC_int (i : Fin 4) (q : Fin 3 → ℤ) :
    2 * tetC i (intToEuc3 q) = (tetCoord2Z i q : ℝ) := by
  fin_cases i <;> simp [tetC, intToEuc3, tetCoord2Z] <;> ring

private lemma tetC_sum (x : EuclideanSpace ℝ (Fin 3)) : ∑ i : Fin 4, tetC i x = 1 := by
  rw [Fin.sum_univ_four]; dsimp [tetC]; ring

private lemma tetC_repr (x : EuclideanSpace ℝ (Fin 3)) : ∑ i : Fin 4, tetC i x • tetV i = x := by
  rw [Fin.sum_univ_four]; ext k; (fin_cases k <;> simp [tetC, tetV]); ring

private lemma tetC_kronecker (i j : Fin 4) : tetC i (tetV j) = if i = j then 1 else 0 := by
  have hZ : ∀ i j : Fin 4, tetCoord2Z i (tetVertZ j) = if i = j then 2 else 0 := by decide
  have h2 : 2 * tetC i (tetV j) = if i = j then 2 else 0 := by
    rw [tetV_eq_int j, tetC_int, hZ]; split_ifs <;> norm_num
  split_ifs at h2 ⊢ <;> linarith

private lemma tet_mem_face (J : Finset (Fin 4)) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ convexHull ℝ (tetV '' (J : Set (Fin 4))) ↔
      (∀ i, 0 ≤ tetC i x) ∧ (∀ i ∉ J, tetC i x = 0) := by
  refine ⟨fun hx ↦ ⟨fun i ↦ convexHull_min ?_ ((convex_Ici 0).affine_preimage (tetC i)) hx,
      fun i hiJ ↦ convexHull_min ?_ ((convex_singleton 0).affine_preimage (tetC i)) hx⟩,
    fun ⟨hnn, heq⟩ ↦ ?_⟩
  · rintro _ ⟨j, _, rfl⟩; change 0 ≤ tetC i (tetV j); rw [tetC_kronecker]; split_ifs <;> norm_num
  · rintro _ ⟨j, hjJ, rfl⟩; change tetC i (tetV j) = 0
    rw [tetC_kronecker i j]; split_ifs with hij
    exacts [absurd (hij.symm ▸ hjJ) hiJ, rfl]
  · rw [← tetC_repr x]
    have hsumJ : ∑ i ∈ J, tetC i x = 1 := by
      rw [← tetC_sum x]
      exact Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ heq i hiJ
    rw [← Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ by rw [heq i hiJ, zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hnn i) hsumJ
      fun i hiJ ↦ subset_convexHull ℝ _ ⟨i, hiJ, rfl⟩

private lemma tet_mem_P (x : EuclideanSpace ℝ (Fin 3)) : x ∈ tetP ↔ ∀ i, 0 ≤ tetC i x := by
  have hP_eq : tetP = convexHull ℝ (tetV '' ((Finset.univ : Finset (Fin 4)) : Set (Fin 4))) := by
    simp [tetP, Set.image_univ]
  rw [hP_eq, tet_mem_face]; simp

private lemma tet_aff_ind : AffineIndependent ℝ tetV := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ tetV 0, Fintype.linearIndependent_iff]
  intro g hg i
  have huniv : (Finset.univ : Finset {x : Fin 4 // x ≠ 0}) =
      {⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton] at hg
  have hx (k : Fin 3) := congrArg (· k) hg
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  simp [tetV] at h0 h1 h2
  have : i = ⟨1, by decide⟩ ∨ i = ⟨2, by decide⟩ ∨ i = ⟨3, by decide⟩ := by revert i; decide
  rcases this with rfl | rfl | rfl <;> linarith

private lemma tet_isPolytope : Convex.IsPolytope tetP :=
  ⟨Finset.univ.image tetV, by simp [tetP]⟩

private lemma tet_ri_of_pos (J : Finset (Fin 4)) {z : EuclideanSpace ℝ (Fin 3)}
    (hzpos : ∀ i ∈ J, 0 < tetC i z) (hzeq : ∀ i ∉ J, tetC i z = 0) :
    z ∈ intrinsicInterior ℝ (convexHull ℝ (tetV '' (J : Set (Fin 4)))) := by
  let K := convexHull ℝ (tetV '' (J : Set (Fin 4)))
  rw [TauCeti.mem_intrinsicInterior_iff_eventually]
  refine ⟨subset_affineSpan ℝ K ((tet_mem_face J z).mpr
    ⟨fun i ↦ if hi : i ∈ J then (hzpos i hi).le else (hzeq i hi).ge, hzeq⟩), ?_⟩
  have hev : ∀ᶠ x in 𝓝 z, ∀ i ∈ J, 0 < tetC i x :=
    (Filter.eventually_all_finset J).mpr fun i hi ↦
      (tetC_cont i).continuousAt.eventually (isOpen_Ioi.mem_nhds (hzpos i hi))
  filter_upwards [hev] with x hxpos hxA
  have hx_eq (i : Fin 4) (hiJ : i ∉ J) : tetC i x = 0 := by
    have hzero : ∀ y ∈ tetV '' (J : Set (Fin 4)), tetC i y = (0 : ℝ) := by
      rintro _ ⟨j, hjJ, rfl⟩
      rw [tetC_kronecker i j,
        ite_eq_right_iff.mpr fun (hij : i = j) ↦ False.elim (hiJ (hij.symm ▸ hjJ))]
    exact AffineMap.eqOn_affineSpan (f := tetC i) (g := AffineMap.const ℝ _ 0) hzero
      (by rwa [affineSpan_convexHull] at hxA)
  exact (tet_mem_face J x).mpr
    ⟨fun i ↦ if hi : i ∈ J then (hxpos i hi).le else (hx_eq i hi).ge, hx_eq⟩

private lemma tet_dZ_smul_eq (dZ : ℤ) (hdZ : 0 < dZ) (wZ : Fin 4 → ℤ) :
    (dZ : ℝ) • (∑ k : Fin 4, ((wZ k : ℝ) / (dZ : ℝ)) • tetV k) =
      intToEuc3 (∑ k : Fin 4, wZ k • tetVertZ k) := by
  rw [Finset.smul_sum]
  have hdR_pos : (0 : ℝ) < (dZ : ℝ) := Int.cast_pos.mpr hdZ
  simp_rw [smul_smul, mul_div_cancel₀ _ hdR_pos.ne', tetV_eq_int]
  exact intToEuc3_sum_smul wZ tetVertZ

private lemma tet_face_of_Z (J : Finset (Fin 4)) (hJne : J.Nonempty) (hJneU : J ≠ Finset.univ)
    (dZ : ℤ) (hdZ : 0 < dZ) (wZ : Fin 4 → ℤ) (hwnn : ∀ i, 0 ≤ wZ i)
    (hw2 : ∀ i ∉ J, wZ i = 0) (hw3 : ∑ i : Fin 4, wZ i = dZ)
    (dirZ : Fin 3 → ℤ) (dirDen : ℤ) (hdir_pos : 0 < dirDen)
    (h0Z : ∀ i ∈ J, dotProduct (dZ • tetVertZ i - ∑ k, wZ k • tetVertZ k) dirZ = 0)
    (hposZ : ∀ j ∉ J, 0 < dotProduct (dZ • tetVertZ j - ∑ k, wZ k • tetVertZ k) dirZ) :
    let K := convexHull ℝ (tetV '' (J : Set (Fin 4)))
    let z := ∑ k : Fin 4, ((wZ k : ℝ) / (dZ : ℝ)) • tetV k
    K ∈ properFaces tetP ∧
      ((1 : ℝ) / (dirDen : ℝ)) • intToEuc3 dirZ ∈ intrinsicInterior ℝ (innerNormalCone tetP K) ∧
      ((∀ i ∈ J, 0 < wZ i) → z ∈ intrinsicInterior ℝ K) := by
  let dR : ℝ := (dZ : ℝ)
  have hdR_pos : 0 < dR := Int.cast_pos.mpr hdZ
  have hdirR_pos : (0 : ℝ) < (dirDen : ℝ) := Int.cast_pos.mpr hdir_pos
  let zZ : Fin 3 → ℤ := ∑ k : Fin 4, wZ k • tetVertZ k
  let wR : Fin 4 → ℝ := fun k ↦ (wZ k : ℝ) / dR
  let z : EuclideanSpace ℝ (Fin 3) := ∑ k : Fin 4, wR k • tetV k
  let d : EuclideanSpace ℝ (Fin 3) := ((1 : ℝ) / (dirDen : ℝ)) • intToEuc3 dirZ
  have hdz_int : dR • z = intToEuc3 zZ := tet_dZ_smul_eq dZ hdZ wZ
  have hw_sum : wR 0 + wR 1 + wR 2 + wR 3 = 1 := by
    rw [← Fin.sum_univ_four]
    have hsumZ : (∑ k : Fin 4, (wZ k : ℝ)) = dR := by dsimp [dR]; exact_mod_cast hw3
    simp only [wR, ← Finset.sum_div, hsumZ, div_self hdR_pos.ne']
  have hcz (i : Fin 4) : tetC i z = wR i := by
    have hz_eq : z = wR 0 • tetV 0 + wR 1 • tetV 1 + wR 2 • tetV 2 + wR 3 • tetV 3 := by
      dsimp [z]; rw [Fin.sum_univ_four]
    rw [hz_eq]; fin_cases i <;> dsimp [tetC, tetV] <;> simp <;> linarith
  have hznn (i : Fin 4) : 0 ≤ tetC i z := by
    rw [hcz i]; exact div_nonneg (by exact_mod_cast hwnn i) hdR_pos.le
  have hzeq (i : Fin 4) (hi : i ∉ J) : tetC i z = 0 := by
    rw [hcz i]; dsimp [wR]; rw [hw2 i hi, Int.cast_zero, zero_div]
  have hscale (i : Fin 4) :
      dR * (dirDen : ℝ) * ⟪tetV i - z, d⟫ =
        ((dotProduct (dZ • tetVertZ i - zZ) dirZ : ℤ) : ℝ) := by
    have hs1 : dR • (tetV i - z) = intToEuc3 (dZ • tetVertZ i - zZ) := by
      rw [smul_sub, hdz_int, tetV_eq_int i, intToEuc3_smul, intToEuc3_sub]
    have hs2 : (dirDen : ℝ) • d = intToEuc3 dirZ := by
      dsimp [d]; rw [smul_smul, one_div, mul_inv_cancel₀ hdirR_pos.ne', one_smul]
    have hlhs : ⟪dR • (tetV i - z), (dirDen : ℝ) • d⟫ =
        dR * (dirDen : ℝ) * ⟪tetV i - z, d⟫ := by
      rw [real_inner_smul_left (tetV i - z) ((dirDen : ℝ) • d) dR,
        real_inner_smul_right (tetV i - z) d (dirDen : ℝ)]; ring
    rw [← hlhs, hs1, hs2, intToEuc3_inner]
  have h0 (i : Fin 4) (hi : i ∈ J) : ⟪tetV i - z, d⟫ = 0 := by
    have hs := hscale i
    rw [show ((dotProduct (dZ • tetVertZ i - zZ) dirZ : ℤ) : ℝ) = 0 by exact_mod_cast h0Z i hi]
      at hs
    exact (mul_eq_zero.mp hs).resolve_left (by positivity)
  have hpos (j : Fin 4) (hj : j ∉ J) : 0 < ⟪tetV j - z, d⟫ := by
    have hs := hscale j
    have hp : (0 : ℝ) < ((dotProduct (dZ • tetVertZ j - zZ) dirZ : ℤ) : ℝ) := by
      exact_mod_cast hposZ j hj
    exact pos_of_mul_pos_right (hs ▸ hp) (by positivity)
  let K := convexHull ℝ (tetV '' (J : Set (Fin 4)))
  have hinner_u (u' : EuclideanSpace ℝ (Fin 3)) :
      ⟪u' - z, d⟫ = ∑ i : Fin 4, tetC i u' * ⟪tetV i - z, d⟫ := by
    have hdiff : u' - z = ∑ i : Fin 4, tetC i u' • (tetV i - z) := by
      nth_rw 1 [← tetC_repr u']
      nth_rw 1 [show z = (∑ i : Fin 4, tetC i u') • z by rw [tetC_sum, one_smul]]
      rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
    rw [hdiff, sum_inner]; simp_rw [real_inner_smul_left]
  have hKsupp : K = Convex.supportFaceSet tetP (-d) := by
    ext x; rw [Convex.mem_supportFaceSet_iff, tet_mem_P, tet_mem_face]
    refine ⟨fun ⟨hxnn, hxeq⟩ ↦ ⟨hxnn, fun p hp ↦ ?_⟩, fun ⟨hxnn, hmax⟩ ↦ ⟨hxnn, fun j hjJ ↦ ?_⟩⟩
    · rw [tet_mem_P] at hp
      have hsum_x : ⟪x - z, d⟫ = 0 := by
        rw [hinner_u x]; refine Finset.sum_eq_zero fun i _ ↦ ?_
        by_cases hi : i ∈ J
        · rw [h0 i hi, mul_zero]
        · rw [hxeq i hi, zero_mul]
      have hnn : 0 ≤ ⟪p - z, d⟫ := by
        rw [hinner_u p]; refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i) ?_
        by_cases hi : i ∈ J; exacts [(h0 i hi).ge, (hpos i hi).le]
      rw [inner_sub_left] at hsum_x hnn; rw [inner_neg_right, inner_neg_right]; linarith
    · by_contra hj0
      have hle : ⟪z, -d⟫ ≤ ⟪x, -d⟫ := hmax z ((tet_mem_P z).mpr hznn)
      have hsum_pos : 0 < ⟪x - z, d⟫ := by
        rw [hinner_u x]
        refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hxnn i) ?_)
          ⟨j, Finset.mem_univ j, mul_pos (lt_of_le_of_ne (hxnn j) (Ne.symm hj0)) (hpos j hjJ)⟩
        by_cases hi : i ∈ J; exacts [(h0 i hi).ge, (hpos i hi).le]
      rw [inner_sub_left] at hsum_pos; rw [inner_neg_right, inner_neg_right] at hle; linarith
  have hKface : Convex.IsFace tetP K := hKsupp ▸ Convex.isFace_supportFaceSet tetP (-d)
  let ⟨j₀, hj₀⟩ := hJne
  have hKne : K.Nonempty := ⟨tetV j₀, subset_convexHull ℝ _ ⟨j₀, hj₀, rfl⟩⟩
  have hKneP : K ≠ tetP := by
    intro heq
    obtain ⟨j, hj⟩ : ∃ j : Fin 4, j ∉ J := by simpa [Finset.eq_univ_iff_forall] using hJneU
    have hvK : tetV j ∈ K := heq.symm ▸ subset_convexHull ℝ _ ⟨j, rfl⟩
    have hzero := ((tet_mem_face J (tetV j)).mp hvK).2 j hj
    simp only [tetC_kronecker, ↓reduceIte] at hzero; norm_num at hzero
  refine ⟨mem_properFaces_iff.mpr ⟨hKface, hKne, hKneP⟩,
    (mem_intrinsicInterior_innerNormalCone_iff tet_isPolytope hKface hKne).mpr hKsupp,
    fun hwpos ↦ tet_ri_of_pos J (fun i hi ↦ ?_) hzeq⟩
  rw [hcz i]; exact div_pos (Int.cast_pos.mpr (hwpos i hi)) hdR_pos

private lemma tet_fin4_mem_J (J : Finset (Fin 4)) (h1 : J.Nonempty) (h2 : J ≠ Finset.univ)
    (h3 : J ≠ {0, 2}) (h4 : J ≠ {0, 1, 2}) :
    J ∈ ({{0}, {1}, {2}, {3}, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
      {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
  revert J h1 h2 h3 h4; decide

/-- Concrete non-vacuous 3D tetrahedron witness for `IsSingleSheetPoint` and
`birthDeath_blue_sheet` on the tetrahedron with vertices
`v₀ = (0, 0, 0)`, `v₁ = (1, 1, 0)`, `v₂ = (0, 2, 0)`, `v₃ = (-1, 1, 1)` at `y₀ = (0, 1, 1/4)`,
separating the edge `F = conv {v₀, v₂}` from the bottom facet `H = conv {v₀, v₁, v₂}`. -/
theorem tetrahedron_isSingleSheetPoint_witness :
    let v : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 1, 0],
        WithLp.toLp 2 ![0, 2, 0], WithLp.toLp 2 ![-1, 1, 1]]
    let P : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ (Set.range v)
    let H : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ {v 0, v 1, v 2}
    let F : Set (EuclideanSpace ℝ (Fin 3)) := convexHull ℝ {v 0, v 2}
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 1, 1 / 4]
    let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    Convex.IsPolytope P ∧ IsSingleSheetPoint P F H y₀ ∧
      Module.finrank ℝ (vectorSpan ℝ H) = 2 ∧
      u ∈ vectorSpan ℝ H ∧ u ∈ (vectorSpan ℝ F)ᗮ ∧ ‖u‖ = 1 ∧
      (∀ z ∈ F, ∀ x ∈ H, 0 ≤ ⟪x - z, u⟫) ∧
      ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
        normalCount P (y₀ + t • u) = normalCount P (y₀ - t • u) + 2 ∧
        criticalCountOfIndex P (y₀ + t • u) 0 = criticalCountOfIndex P (y₀ - t • u) 0 + 1 ∧
        criticalCountOfIndex P (y₀ + t • u) 1 = criticalCountOfIndex P (y₀ - t • u) 1 + 1 := by
  classical
  change Convex.IsPolytope tetP ∧ IsSingleSheetPoint tetP tetF tetH tetY₀ ∧
    Module.finrank ℝ (vectorSpan ℝ tetH) = 2 ∧ tetU ∈ vectorSpan ℝ tetH ∧
    tetU ∈ (vectorSpan ℝ tetF)ᗮ ∧ ‖tetU‖ = 1 ∧ (∀ z ∈ tetF, ∀ x ∈ tetH, 0 ≤ ⟪x - z, tetU⟫) ∧
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      normalCount tetP (tetY₀ + t • tetU) = normalCount tetP (tetY₀ - t • tetU) + 2 ∧
      criticalCountOfIndex tetP (tetY₀ + t • tetU) 0 =
        criticalCountOfIndex tetP (tetY₀ - t • tetU) 0 + 1 ∧
      criticalCountOfIndex tetP (tetY₀ + t • tetU) 1 =
        criticalCountOfIndex tetP (tetY₀ - t • tetU) 1 + 1
  let simp3 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨tetV, tet_aff_ind⟩
  have hy₀int : tetY₀ ∈ interior tetP := by
    let U : Set (EuclideanSpace ℝ (Fin 3)) := ⋂ i : Fin 4, (tetC i) ⁻¹' Ioi 0
    refine interior_maximal (fun x hx ↦ (tet_mem_P x).mpr fun i ↦
        le_of_lt (by simpa [U] using Set.mem_iInter.mp hx i))
      (isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (tetC_cont i))
      (Set.mem_iInter.mpr fun i ↦ ?_)
    change 0 < tetC i tetY₀
    fin_cases i <;> dsimp [tetC] <;> simp [tetY₀] <;> norm_num
  have hF_eq : tetF = convexHull ℝ (tetV '' ({0, 2} : Finset (Fin 4))) :=
    congrArg (convexHull ℝ) (by ext x; simp)
  have hH_eq : tetH = convexHull ℝ (tetV '' ({0, 1, 2} : Finset (Fin 4))) :=
    congrArg (convexHull ℝ) (by ext x; simp)
  let z₀ : EuclideanSpace ℝ (Fin 3) :=
    ∑ k : Fin 4, (((![1, 0, 1, 0] : Fin 4 → ℤ) k : ℝ) / ((2 : ℤ) : ℝ)) • tetV k
  have hz₀_val : z₀ = intToEuc3 ![0, 1, 0] := by
    ext k; fin_cases k <;> simp [z₀, Fin.sum_univ_four, tetV, intToEuc3]
  have hdy₀z₀ : tetY₀ - z₀ = ((1 : ℝ) / ((4 : ℤ) : ℝ)) • intToEuc3 ![0, 0, 1] := by
    ext k; fin_cases k <;> simp [tetY₀, hz₀_val, intToEuc3]
  have hF_prop := tet_face_of_Z {0, 2} ⟨0, by decide⟩ (by decide) 2 (by decide) ![1, 0, 1, 0]
    (by decide) (by decide) (by decide) ![1, 0, 2] 1 (by decide) (by decide) (by decide)
  have hH_prop := tet_face_of_Z {0, 1, 2} ⟨0, by decide⟩ (by decide) 2 (by decide) ![1, 0, 1, 0]
    (by decide) (by decide) (by decide) ![0, 0, 1] 4 (by decide) (by decide) (by decide)
  have hF_mem : tetF ∈ properFaces tetP := hF_eq ▸ hF_prop.1
  have hz₀_riF : z₀ ∈ intrinsicInterior ℝ tetF := hF_eq ▸ hF_prop.2.2 (by decide)
  have hH_mem : tetH ∈ properFaces tetP := hH_eq ▸ hH_prop.1
  have hyz₀_riH : tetY₀ - z₀ ∈ intrinsicInterior ℝ (innerNormalCone tetP tetH) :=
    hH_eq ▸ hdy₀z₀ ▸ hH_prop.2.1
  have hFH_sub : tetF ⊆ tetH := convexHull_mono (by rintro x (rfl | rfl) <;> simp)
  have hproj_F : faceOrthProj tetF tetY₀ = z₀ :=
    (eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hz₀_riF)
      (innerNormalCone_antitone tetP hFH_sub (intrinsicInterior_subset hyz₀_riH))).symm
  have hproj_H : faceOrthProj tetH tetY₀ = z₀ :=
    (eq_faceOrthProj_of_mem_innerNormalCone (hFH_sub (intrinsicInterior_subset hz₀_riF))
      (intrinsicInterior_subset hyz₀_riH)).symm
  have hrepr_H (x : EuclideanSpace ℝ (Fin 3)) (hx : tetC 3 x = 0) :
      x - tetV 0 = tetC 1 x • (tetV 1 - tetV 0) + tetC 2 x • (tetV 2 - tetV 0) := by
    have hsum := tetC_sum x; have hrep := tetC_repr x
    rw [Fin.sum_univ_four, hx, add_zero] at hsum
    rw [Fin.sum_univ_four, hx, zero_smul, add_zero] at hrep
    have hsub : x - tetV 0 = (tetC 0 x • tetV 0 + tetC 1 x • tetV 1 + tetC 2 x • tetV 2) -
        (tetC 0 x + tetC 1 x + tetC 2 x) • tetV 0 := by rw [hrep, hsum, one_smul]
    rw [hsub]; module
  have hdimH : Module.finrank ℝ (vectorSpan ℝ tetH) = 2 := by
    have hspanH : vectorSpan ℝ tetH = Submodule.span ℝ {tetV 1 - tetV 0, tetV 2 - tetV 0} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
        rw [hH_eq, tet_mem_face] at ha hb
        rw [vsub_eq_sub, show a - b = (a - tetV 0) - (b - tetV 0) by abel,
          hrepr_H a (ha.2 3 (by decide)), hrepr_H b (hb.2 3 (by decide))]
        rw [show (tetC 1 a • (tetV 1 - tetV 0) + tetC 2 a • (tetV 2 - tetV 0)) -
            (tetC 1 b • (tetV 1 - tetV 0) + tetC 2 b • (tetV 2 - tetV 0)) =
            (tetC 1 a - tetC 1 b) • (tetV 1 - tetV 0) +
            (tetC 2 a - tetC 2 b) • (tetV 2 - tetV 0) by module]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      · rintro _ (rfl | rfl) <;>
          exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (by simp))
            (subset_convexHull ℝ _ (by simp))
    have hli : LinearIndependent ℝ ![tetV 1 - tetV 0, tetV 2 - tetV 0] := by
      rw [Fintype.linearIndependent_iff]; intro g hg j
      have h0 : g 0 • (tetV 1 - tetV 0) + g 1 • (tetV 2 - tetV 0) = 0 := by
        simpa [Fin.sum_univ_two] using hg
      have hx0 := congrArg (· 0) h0; have hx1 := congrArg (· 1) h0
      simp [tetV] at hx0 hx1
      have hg0 : g 0 = 0 := by linarith
      have hg1 : g 1 = 0 := by linarith
      fin_cases j <;> assumption
    rw [hspanH, show ({tetV 1 - tetV 0, tetV 2 - tetV 0} : Set _) =
        Set.range ![tetV 1 - tetV 0, tetV 2 - tetV 0] by ext x; simp [or_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hHF : Convex.IsFacet tetH tetF := by
    have hspanF : vectorSpan ℝ tetF = Submodule.span ℝ {tetV 2 - tetV 0} := by
      refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
        rw [hF_eq, tet_mem_face] at ha hb
        rw [vsub_eq_sub, show a - b = (a - tetV 0) - (b - tetV 0) by abel,
          hrepr_H a (ha.2 3 (by decide)), hrepr_H b (hb.2 3 (by decide)),
          ha.2 1 (by decide), hb.2 1 (by decide), zero_smul, zero_add, zero_add, ← sub_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rintro _ rfl
        exact vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
    have hdimF : Module.finrank ℝ (vectorSpan ℝ tetF) = 1 := by
      rw [hspanF, finrank_span_singleton
        (fun h ↦ by have := congrArg (· 1) h; simp [tetV] at this)]
    rw [Convex.isFacet_iff_finrank_vectorSpan]
    exact ⟨(mem_properFaces_iff.mp hF_mem).1.mono
        (mem_properFaces_iff.mp hH_mem).1.subset hFH_sub,
      (mem_properFaces_iff.mp hF_mem).2.1, by rw [hdimF, hdimH]⟩
  have hsingle : IsSingleSheetPoint tetP tetF tetH tetY₀ := by
    refine ⟨hF_mem, hH_mem, hHF, hy₀int, hproj_H.trans hproj_F.symm,
      hproj_F ▸ hz₀_riF, hproj_H ▸ hyz₀_riH, ?_⟩
    let 𝒥 : Finset (Finset (Fin 4)) :=
      {{0}, {1}, {2}, {3}, {0, 1}, {0, 3}, {1, 2}, {1, 3}, {2, 3},
        {0, 1, 3}, {0, 2, 3}, {1, 2, 3}}
    have hQd : ∀ J ∈ 𝒥, 0 < tetDenZ J := by decide
    have hQ1 : ∀ J ∈ 𝒥, ∀ i ∈ J, 0 < tetWeightZ J i := by decide
    have hQ2 : ∀ J ∈ 𝒥, ∀ i ∉ J, tetWeightZ J i = 0 := by decide
    have hQ3 : ∀ J ∈ 𝒥, ∑ i : Fin 4, tetWeightZ J i = tetDenZ J := by decide
    have hQ4 : ∀ J ∈ 𝒥, ∀ i ∈ J,
        dotProduct (tetDenZ J • tetVertZ i - ∑ k, tetWeightZ J k • tetVertZ k)
          (tetDenZ J • tetY₀4Z - (4 : ℤ) • ∑ k, tetWeightZ J k • tetVertZ k) = 0 := by decide
    have hQ5 : ∀ J ∈ 𝒥, ∀ j ∉ J,
        0 < dotProduct (tetDenZ J • tetVertZ j - ∑ k, tetWeightZ J k • tetVertZ k)
          (tetDenZ J • tetY₀4Z - (4 : ℤ) • ∑ k, tetWeightZ J k • tetVertZ k) := by decide
    intro K hK hKF hKH
    obtain ⟨hKface, hKne, hKneP⟩ := mem_properFaces_iff.mp hK
    obtain ⟨I, hKI⟩ := (Convex.isFace_closedSimplex_iff simp3).mp hKface
    let J : Finset (Fin 4) := Finset.univ.filter (· ∈ I)
    have hKJ : K = convexHull ℝ (tetV '' (J : Set (Fin 4))) := by
      rw [hKI]; congr 1; ext x; simp [J, simp3]
    have hJne : J.Nonempty := by
      by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
      exact hKne.ne_empty (by rw [hKJ, hempty]; simp)
    have hJneU : J ≠ Finset.univ := fun hU ↦ hKneP (by rw [hKJ, hU]; simp [tetP, Set.image_univ])
    have hJmem : J ∈ 𝒥 := tet_fin4_mem_J J hJne hJneU
      (fun hJF ↦ hKF (by rw [hKJ, hJF, ← hF_eq])) (fun hJH ↦ hKH (by rw [hKJ, hJH, ← hH_eq]))
    have hres := tet_face_of_Z J hJne hJneU (tetDenZ J) (hQd J hJmem) (tetWeightZ J)
      (fun i ↦ by by_cases hi : i ∈ J; exacts [(hQ1 J hJmem i hi).le, (hQ2 J hJmem i hi).ge])
      (hQ2 J hJmem) (hQ3 J hJmem)
      (tetDenZ J • tetY₀4Z - (4 : ℤ) • ∑ k, tetWeightZ J k • tetVertZ k)
      (4 * tetDenZ J) (by linarith [hQd J hJmem]) (hQ4 J hJmem) (hQ5 J hJmem)
    let dR : ℝ := (tetDenZ J : ℝ)
    let z : EuclideanSpace ℝ (Fin 3) := ∑ k : Fin 4, ((tetWeightZ J k : ℝ) / dR) • tetV k
    have hdir_eq : ((1 : ℝ) / ((4 * tetDenZ J : ℤ) : ℝ)) •
        intToEuc3 (tetDenZ J • tetY₀4Z - (4 : ℤ) • ∑ k, tetWeightZ J k • tetVertZ k) =
        tetY₀ - z := by
      have hdR_pos : 0 < dR := Int.cast_pos.mpr (hQd J hJmem)
      have hdiff :
          intToEuc3 (tetDenZ J • tetY₀4Z - (4 : ℤ) • ∑ k, tetWeightZ J k • tetVertZ k) =
            (4 * dR) • (tetY₀ - z) := by
        rw [← intToEuc3_sub, ← intToEuc3_smul, ← intToEuc3_smul,
          ← tet_dZ_smul_eq (tetDenZ J) (hQd J hJmem) (tetWeightZ J), ← tetY₀_smul4,
          show ((4 : ℤ) : ℝ) = 4 by norm_num, show (tetDenZ J : ℝ) = dR by rfl,
          smul_smul, smul_smul, mul_comm dR 4, ← smul_sub]
      rw [hdiff, smul_smul, show ((4 * tetDenZ J : ℤ) : ℝ) = 4 * dR by push_cast; ring,
        one_div, inv_mul_cancel₀ (by positivity : 0 < 4 * dR).ne', one_smul]
    refine fun hfr ↦ hfr.2 ?_
    rw [(interior_activeRegion_eq tet_isPolytope hK).1]
    exact ⟨⟨tetY₀ - z, hKJ ▸ hdir_eq ▸ hres.2.1, z, hKJ ▸ hres.2.2 (hQ1 J hJmem),
      sub_add_cancel _ _⟩, hy₀int⟩
  have hinner_u (x : EuclideanSpace ℝ (Fin 3)) : ⟪x, tetU⟫ = tetC 1 x - tetC 3 x := by
    simp [tetU, tetC, PiLp.inner_apply, Fin.sum_univ_three]
  have hu_span : tetU ∈ vectorSpan ℝ tetH := by
    have hu_eq : tetU = (tetV 1 - tetV 0) - (1 / 2 : ℝ) • (tetV 2 - tetV 0) := by
      ext k; fin_cases k <;> simp [tetU, tetV]
    rw [hu_eq]
    exact (vectorSpan ℝ tetH).sub_mem
      (vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp)))
      ((vectorSpan ℝ tetH).smul_mem _ (vsub_mem_vectorSpan ℝ
        (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))))
  have hu_orth : tetU ∈ (vectorSpan ℝ tetF)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro x hx; rw [vectorSpan_def] at hx
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, tetU⟫ = 0) ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hx
    rintro _ ⟨a, ha, b, hb, rfl⟩; dsimp only
    rw [hF_eq, tet_mem_face] at ha hb
    rw [vsub_eq_sub, inner_sub_left, hinner_u, hinner_u, ha.2 1 (by decide), ha.2 3 (by decide),
      hb.2 1 (by decide), hb.2 3 (by decide)]; norm_num
  have hu_norm : ‖tetU‖ = 1 := by simp [tetU, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hu_nn : ∀ z ∈ tetF, ∀ x ∈ tetH, 0 ≤ ⟪x - z, tetU⟫ := by
    intro z hz x hx
    rw [hF_eq, tet_mem_face] at hz; rw [hH_eq, tet_mem_face] at hx
    rw [inner_sub_left, hinner_u, hinner_u, hz.2 1 (by decide), hz.2 3 (by decide),
      hx.2 3 (by decide)]
    linarith [hx.1 1]
  have hw_pos : 0 < ⟪tetU, tetU⟫ := by rw [real_inner_self_eq_norm_sq, hu_norm]; norm_num
  have hbd :=
    birthDeath_blue_sheet tet_isPolytope hsingle hdimH hu_span hu_orth hu_norm hu_nn hw_pos
  refine ⟨tet_isPolytope, hsingle, hdimH, hu_span, hu_orth, hu_norm, hu_nn, ?_⟩
  filter_upwards [hbd] with t ht
  exact ⟨ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1⟩

end SheetCrossing

end SheetBirthDeath

end Papers.arxiv_2406_01773
