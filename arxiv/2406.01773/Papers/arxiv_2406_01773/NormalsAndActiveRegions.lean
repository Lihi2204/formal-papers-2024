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

public import PaperLib.Geometry.Convex.Polytope.NormalCone

import TauCeti.Analysis.Convex.Polyhedron.Boundary

/-!
# Polytope Normals, Active Regions, Projections, and Morse Indices

Foundational definitions and structural lemmas from Sections 1–2 (`\label{SecDefPrelim}` and
`\label{SectionMorseTheor}`) of Nasonov–Panina–Siersma, *Concurrent normals problem for convex
polytopes and Euclidean distance degree* (`arXiv:2406.01773`), formalized under standard Lean
axioms:

- **Inner normal cones and normals to the boundary**: `innerNormalCone P F`, `IsNormalBase P y z`,
  supporting-hyperplane equivalence (`isNormalBase_iff_supports_hyperplane`), characterization on
  relative interiors of faces (`isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior`),
  and uniqueness per relative-interior face (`IsNormalBase.eq_of_mem_intrinsicInterior`).
- **Normal count and concurrent-normal invariant**: `normalBases P y`, finiteness and upper bound
  by the number of proper faces (`ncard_normalBases_le_numProperFaces`), `normalCount P y`
  ($n(P, y)$), and `maxNormalCount P` ($\mathcal{N}(P) = \sup_{y \in \mathrm{int}(P)} n(P, y)$).
- **Active regions and bifurcation set**: `activeRegion P F` ($\mathcal{AR}(F)$),
  `activeRegionIntrinsic P F`, Lemma `\label{LemmaAR}` (`activeRegion_eq_innerNormalCone_add_inter`,
  `activeRegion_eq_of_zero_mem_intrinsicInterior`), `bifurcationSet P` ($\mathcal{B}(P)$), and
  `intrinsicBifurcationSet P`.
- **Orthogonal face projections and Morse index stratification**: `faceOrthProj`, `projectsTo`,
  `projectsToInterior`, `facet_isNormalBase_faceOrthProj_iff`, `morseIndexOfFace`,
  `IsGenericInteriorPoint`, `criticalBasesOfIndex`, `criticalCountOfIndex`, and
  `normalCount_eq_sum_criticalCountOfIndex`.

## Main declarations

- `Papers.arxiv_2406_01773.innerNormalCone`,
  `Papers.arxiv_2406_01773.innerNormalCone_eq_of_zero_mem_intrinsicInterior`
- `Papers.arxiv_2406_01773.IsNormalBase`,
  `Papers.arxiv_2406_01773.isNormalBase_iff_supports_hyperplane`,
  `Papers.arxiv_2406_01773.isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior`,
  `Papers.arxiv_2406_01773.IsNormalBase.eq_of_mem_intrinsicInterior`,
  `Papers.arxiv_2406_01773.normalBases`, `Papers.arxiv_2406_01773.finite_normalBases`,
  `Papers.arxiv_2406_01773.properFaces`, `Papers.arxiv_2406_01773.finite_properFaces`,
  `Papers.arxiv_2406_01773.ncard_normalBases_le_numProperFaces`,
  `Papers.arxiv_2406_01773.normalCount`, `Papers.arxiv_2406_01773.maxNormalCount`
- `Papers.arxiv_2406_01773.activeRegion`, `Papers.arxiv_2406_01773.activeRegionIntrinsic`,
  `Papers.arxiv_2406_01773.activeRegion_eq_innerNormalCone_add_inter`,
  `Papers.arxiv_2406_01773.activeRegion_eq_of_zero_mem_intrinsicInterior`,
  `Papers.arxiv_2406_01773.bifurcationSet`, `Papers.arxiv_2406_01773.intrinsicBifurcationSet`
- `Papers.arxiv_2406_01773.faceOrthProj`, `Papers.arxiv_2406_01773.projectsTo`,
  `Papers.arxiv_2406_01773.projectsToInterior`,
  `Papers.arxiv_2406_01773.facet_isNormalBase_faceOrthProj_iff`,
  `Papers.arxiv_2406_01773.morseIndexOfFace`,
  `Papers.arxiv_2406_01773.IsGenericInteriorPoint`,
  `Papers.arxiv_2406_01773.criticalBasesOfIndex`,
  `Papers.arxiv_2406_01773.criticalCountOfIndex`,
  `Papers.arxiv_2406_01773.normalCount_eq_sum_criticalCountOfIndex`

## Source correspondence

Read against `ConcNormals.tex`, Sections 1–3:
- Lines 115–120: `normalCount`, `maxNormalCount`.
- Lines 154–156: `innerNormalCone`, `innerNormalCone_eq_of_zero_mem_intrinsicInterior`.
- Lines 169–171: `IsNormalBase`, `isNormalBase_iff_supports_hyperplane`.
- Lines 179–186: `activeRegion`, `activeRegion_eq_innerNormalCone_add_inter`,
  `activeRegion_eq_of_zero_mem_intrinsicInterior`.
- Lines 192–193: `bifurcationSet`, `intrinsicBifurcationSet`.
- Lines 269–293: `morseIndexOfFace`, `criticalBasesOfIndex`, `criticalCountOfIndex`,
  `normalCount_eq_sum_criticalCountOfIndex`.
- Lines 353–354: `faceOrthProj`, `projectsTo`, `projectsToInterior`.

## Formalization Notes

- In Lemma `\label{LemmaAR}` (`ConcNormals.tex`, line 185), the identity is written
  $\mathcal{AR}(F) = (\mathrm{Cone}(F) + F) \cap P$ rather than $\cap \mathrm{Int}\, P$, even
  though $\mathcal{AR}(F)$ is defined on line 179 as a subset of $\mathrm{Int}\, P$; we state the
  exact identity intersecting with `interior P`.
-/

public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_01773

section PolytopeNormals

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Any face of `P` containing a point of `intrinsicInterior ℝ P` equals `P`. -/
theorem face_eq_of_mem_intrinsicInterior {P F : Set E} (hF : Convex.IsFace P F)
    {z : E} (hzF : z ∈ F) (hzint : z ∈ intrinsicInterior ℝ P) : F = P := by
  refine Subset.antisymm hF.subset fun y hyP ↦ ?_
  obtain ⟨l, hl⟩ := hF ⟨z, hzF⟩
  have hzv : z - y ∈ (affineSpan ℝ P).direction := by
    rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hzint) hyP
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hzint hzv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  rw [hl] at hzF ⊢
  refine ⟨hyP, fun w hw ↦ ?_⟩
  have hmax_z : ∀ w ∈ P, l w ≤ l z := hzF.2
  have hle_pert : l (z + ε • (z - y)) ≤ l z := hmax_z _ hε_mem
  rw [map_add, map_smul, map_sub, smul_eq_mul] at hle_pert
  have hly : l z ≤ l y := by nlinarith [hmax_z y hyP]
  exact (hmax_z w hw).trans hly

/-- The **inner normal cone** of a set `P` along a subset `F`: inward directions `x` such that
`∀ z ∈ F, ∀ p ∈ P, 0 ≤ ⟪p - z, x⟫`, equal to `-Convex.normalCone P F`. -/
def innerNormalCone (P F : Set E) : Set E := -Convex.normalCone P F

/-- Definitional unfolding of `innerNormalCone`. -/
theorem innerNormalCone_def (P F : Set E) : innerNormalCone P F = -Convex.normalCone P F := by rfl

/-- Membership characterization of `innerNormalCone P F` when `F ⊆ P`. -/
@[simp, grind =]
theorem mem_innerNormalCone_iff {P F : Set E} (hFP : F ⊆ P) {x : E} :
    x ∈ innerNormalCone P F ↔ ∀ z ∈ F, ∀ p ∈ P, 0 ≤ ⟪p - z, x⟫ := by
  rw [innerNormalCone_def, Set.mem_neg, Convex.mem_normalCone_iff_forall hFP]
  refine forall₂_congr fun z _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [inner_sub_left, inner_neg_right, inner_neg_right, neg_le_neg_iff, sub_nonneg]

/-- Every vector in `innerNormalCone P F` is orthogonal to `vectorSpan ℝ F`. -/
theorem innerNormalCone_subset_orthogonal_vectorSpan (P F : Set E) :
    innerNormalCone P F ⊆ ((vectorSpan ℝ F)ᗮ : Set E) := by
  intro x hx
  have hneg : -x ∈ ((vectorSpan ℝ F)ᗮ : Set E) :=
    Convex.normalCone_subset_orthogonal_vectorSpan P F hx
  rw [SetLike.mem_coe, Submodule.mem_orthogonal] at hneg ⊢
  intro w hw
  have := hneg w hw
  rw [inner_neg_right, neg_eq_zero] at this
  exact this

/-- The inner normal cone `innerNormalCone P F` is convex. -/
theorem convex_innerNormalCone (P F : Set E) : Convex ℝ (innerNormalCone P F) :=
  (Convex.convex_normalCone P F).neg

/-- The inner normal cone `innerNormalCone P F` is closed. -/
theorem isClosed_innerNormalCone (P F : Set E) : IsClosed (innerNormalCone P F) :=
  (Convex.isClosed_normalCone P F).neg

/-- `innerNormalCone P` is inclusion-reversing in the face argument. -/
theorem innerNormalCone_antitone (P : Set E) : Antitone (innerNormalCone P) :=
  fun _ _ hsub _ hx ↦ Convex.normalCone_antitone P hsub hx

/-- When `0 ∈ intrinsicInterior ℝ F` and `x ∈ innerNormalCone P F`, `⟪z, x⟫ = 0` for all `z ∈ F`.
-/
theorem inner_eq_zero_of_mem_innerNormalCone_of_zero_mem_intrinsicInterior
    {P F : Set E} (h0 : (0 : E) ∈ intrinsicInterior ℝ F)
    {x : E} (hx : x ∈ innerNormalCone P F) {z : E} (hz : z ∈ F) :
    ⟪z, x⟫ = 0 := by
  have horth := innerNormalCone_subset_orthogonal_vectorSpan P F hx
  have hz_span : z - 0 ∈ vectorSpan ℝ F :=
    vsub_mem_vectorSpan ℝ hz (intrinsicInterior_subset h0)
  have h0inner := (Submodule.mem_orthogonal (vectorSpan ℝ F) x).mp horth (z - 0) hz_span
  simpa [sub_zero] using h0inner

/-- Inner normal cone at a face containing the origin in its relative interior: if `F ⊆ P` and
`0 ∈ intrinsicInterior ℝ F`, then `innerNormalCone P F = {x | ∀ p ∈ P, 0 ≤ ⟪p, x⟫}`. -/
theorem innerNormalCone_eq_of_zero_mem_intrinsicInterior
    {P F : Set E} (hFP : F ⊆ P) (h0 : (0 : E) ∈ intrinsicInterior ℝ F) :
    innerNormalCone P F = {x : E | ∀ p ∈ P, 0 ≤ ⟪p, x⟫} := by
  ext x
  rw [mem_innerNormalCone_iff hFP, Set.mem_ofPred_eq]
  refine ⟨fun h p hp ↦ ?_, fun h z hz p hp ↦ ?_⟩
  · simpa using h 0 (intrinsicInterior_subset h0) p hp
  · have h0v : (0 : E) - z ∈ (affineSpan ℝ F).direction := by
      rw [direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset h0) hz
    obtain ⟨ε, hε_mem, hε_pos⟩ :=
      (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior h0 h0v).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
    have hneg_mem : (-ε) • z ∈ P := hFP (by simpa [smul_neg, neg_smul] using hε_mem)
    have h1 : 0 ≤ ⟪z, x⟫ := h z (hFP hz)
    have h2 : 0 ≤ (-ε) * ⟪z, x⟫ := by
      simpa [real_inner_smul_left] using h ((-ε) • z) hneg_mem
    have hzx : ⟪z, x⟫ = 0 := by nlinarith
    rw [inner_sub_left, hzx, sub_zero]
    exact h p hp

/-- A point `z ∈ frontier P` is the **base of a normal** to `∂P` emanating from `y` if `z ≠ y` and
`y - z ∈ innerNormalCone P {z}`, i.e., the hyperplane through `z` orthogonal to `y - z` supports `P`
at `z`. -/
def IsNormalBase (P : Set E) (y z : E) : Prop :=
  z ∈ frontier P ∧ z ≠ y ∧ y - z ∈ innerNormalCone P {z}

/-- Definitional unfolding of `IsNormalBase`. -/
theorem isNormalBase_def (P : Set E) (y z : E) :
    IsNormalBase P y z ↔ z ∈ frontier P ∧ z ≠ y ∧ y - z ∈ innerNormalCone P {z} := by rfl

/-- Equivalent supporting-hyperplane characterization of `IsNormalBase` for `y ∈ interior P` and
closed `P`: `z ∈ frontier P` admits a continuous linear functional `l` supporting `P` at `z`
whose kernel is orthogonal to `y - z`. -/
theorem isNormalBase_iff_supports_hyperplane {P : Set E} (hP : IsClosed P) {y z : E}
    (hy : y ∈ interior P) :
    IsNormalBase P y z ↔
      z ∈ frontier P ∧ ∃ l : E →L[ℝ] ℝ, l ≠ 0 ∧ (∀ p ∈ P, l z ≤ l p) ∧
        ∀ w : E, l w = 0 → ⟪y - z, w⟫ = 0 := by
  constructor
  · rintro ⟨hzf, hzy, hcone⟩
    refine ⟨hzf, innerSL ℝ (y - z), ?_, fun p hp ↦ ?_, fun w hw ↦ ?_⟩
    · intro h0
      apply hzy
      have hself : innerSL ℝ (y - z) (y - z) = 0 := by rw [h0]; rfl
      rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
        sub_eq_zero] at hself
      exact hself.symm
    · have hsub_z : ({z} : Set E) ⊆ P := Set.singleton_subset_iff.mpr (hP.closure_eq ▸ hzf.1)
      have hpz := (mem_innerNormalCone_iff hsub_z).mp hcone z rfl p hp
      simp only [innerSL_apply_apply]
      rw [inner_sub_left, real_inner_comm (y - z) p, real_inner_comm (y - z) z] at hpz
      linarith
    · rw [innerSL_apply_apply] at hw
      exact hw
  · rintro ⟨hzf, l, hl0, hsupp, horth⟩
    have hzy : z ≠ y := fun h ↦ hzf.2 (h ▸ hy)
    refine ⟨hzf, hzy, ?_⟩
    rw [mem_innerNormalCone_iff (Set.singleton_subset_iff.mpr (hP.closure_eq ▸ hzf.1))]
    intro w hw p hp
    rw [Set.mem_singleton_iff] at hw
    subst hw
    obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hl0
    have hdecomp (x : E) : l (l v • x - l x • v) = 0 := by
      simp [map_sub, map_smul, mul_comm]
    have hy_orth : ⟪y - w, l v • (y - w) - l (y - w) • v⟫ = 0 :=
      horth _ (hdecomp (y - w))
    have hp_orth : ⟪y - w, l v • (p - w) - l (p - w) • v⟫ = 0 :=
      horth _ (hdecomp (p - w))
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, sub_eq_zero] at hy_orth
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, sub_eq_zero] at hp_orth
    have hly_pos : 0 < l (y - w) := by
      rw [map_sub, sub_pos]
      refine lt_of_le_of_ne (hsupp y (interior_subset hy)) fun heq ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
      let t : ℝ := r / (2 * (‖v‖ + 1))
      have ht : 0 < t := div_pos hr (by positivity)
      have hmem1 : y + t • v ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
        nlinarith [norm_nonneg v]
      have hmem2 : y - t • v ∈ P := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg ht.le]
        dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
        nlinarith [norm_nonneg v]
      have h1 := hsupp (y + t • v) hmem1
      have h2 := hsupp (y - t • v) hmem2
      rw [map_add, map_smul, smul_eq_mul] at h1
      rw [map_sub, map_smul, smul_eq_mul] at h2
      have htv : t * l v = 0 := by linarith
      exact hv ((mul_eq_zero.mp htv).resolve_left ht.ne')
    have hlp_nn : 0 ≤ l (p - w) := by rw [map_sub, sub_nonneg]; exact hsupp p hp
    have hy_norm_pos : 0 < ⟪y - w, y - w⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzy.symm))
    have hy_eq : l (y - w) * ⟪y - w, v⟫ = l v * ⟪y - w, y - w⟫ := hy_orth.symm
    have hp_eq : l v * ⟪y - w, p - w⟫ = l (p - w) * ⟪y - w, v⟫ := hp_orth
    have hprod : l (y - w) * (l v ^ 2 * ⟪y - w, p - w⟫) =
        l (p - w) * (l v ^ 2 * ⟪y - w, y - w⟫) := by
      calc
        l (y - w) * (l v ^ 2 * ⟪y - w, p - w⟫) =
            l v * (l (y - w) * (l v * ⟪y - w, p - w⟫)) := by ring
        _ = l v * (l (y - w) * (l (p - w) * ⟪y - w, v⟫)) := by rw [hp_eq]
        _ = l v * (l (p - w) * (l (y - w) * ⟪y - w, v⟫)) := by ring
        _ = l v * (l (p - w) * (l v * ⟪y - w, y - w⟫)) := by rw [hy_eq]
        _ = l (p - w) * (l v ^ 2 * ⟪y - w, y - w⟫) := by ring
    have hlv2_pos : 0 < l v ^ 2 := sq_pos_of_ne_zero hv
    have h1 : 0 ≤ l (p - w) * (l v ^ 2 * ⟪y - w, y - w⟫) := by positivity
    have h2 : 0 ≤ l (y - w) * (l v ^ 2 * ⟪y - w, p - w⟫) := hprod ▸ h1
    have h3 : 0 ≤ l v ^ 2 * ⟪y - w, p - w⟫ := nonneg_of_mul_nonneg_right h2 hly_pos
    rw [real_inner_comm]
    exact nonneg_of_mul_nonneg_right h3 hlv2_pos

/-- If `z ∈ intrinsicInterior ℝ F` for a face `F` of `P`, then `x ∈ innerNormalCone P {z}`
if and only if `x ∈ innerNormalCone P F`. -/
theorem mem_innerNormalCone_singleton_iff_mem_innerNormalCone
    {P F : Set E} (hF : Convex.IsFace P F) {z : E} (hz : z ∈ intrinsicInterior ℝ F) {x : E} :
    x ∈ innerNormalCone P {z} ↔ x ∈ innerNormalCone P F := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ innerNormalCone_antitone P (Set.singleton_subset_iff.mpr
    (intrinsicInterior_subset hz)) hx⟩
  rw [mem_innerNormalCone_iff
    (Set.singleton_subset_iff.mpr (hF.subset (intrinsicInterior_subset hz)))] at hx
  rw [mem_innerNormalCone_iff hF.subset]
  intro w hw p hp
  have hwz : z - w ∈ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hz) hw
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hz hwz).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  have h1 : 0 ≤ ⟪w - z, x⟫ := hx z rfl w (hF.subset hw)
  have h2 : 0 ≤ ⟪(z + ε • (z - w)) - z, x⟫ := hx z rfl _ (hF.subset hε_mem)
  rw [add_sub_cancel_left] at h2
  have hsub : ε • (z - w) = (-ε) • (w - z) := by module
  rw [hsub, real_inner_smul_left] at h2
  have hzw : ⟪w - z, x⟫ = 0 := by nlinarith
  have hpz : 0 ≤ ⟪p - z, x⟫ := hx z rfl p hp
  have hpw : p - w = (p - z) - (w - z) := by abel
  rw [hpw, inner_sub_left, hzw, sub_zero]
  exact hpz

/-- Characterization of `IsNormalBase P y z` when `z ∈ intrinsicInterior ℝ F` for a proper face
`F` of `P` and `y ∈ interior P`. -/
theorem isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
    {P F : Set E} (hF : Convex.IsFace P F) (hFneP : F ≠ P)
    {y : E} (hy : y ∈ interior P) {z : E} (hz : z ∈ intrinsicInterior ℝ F) :
    IsNormalBase P y z ↔ y - z ∈ innerNormalCone P F := by
  have hzF : z ∈ F := intrinsicInterior_subset hz
  have hzf : z ∈ frontier P := by
    refine ⟨subset_closure (hF.subset hzF), fun hzint ↦ hFneP ?_⟩
    exact face_eq_of_mem_intrinsicInterior hF hzF (interior_subset_intrinsicInterior hzint)
  have hzy : z ≠ y := fun h ↦ hzf.2 (h ▸ hy)
  rw [isNormalBase_def, mem_innerNormalCone_singleton_iff_mem_innerNormalCone hF hz]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hzf, hzy, h⟩⟩

/-- **Uniqueness of normal base in the relative interior of a face**: any face `F` contains at
most one normal base from `y` in `intrinsicInterior ℝ F`. -/
theorem IsNormalBase.eq_of_mem_intrinsicInterior
    {P F : Set E} (hF : Convex.IsFace P F) {y z₁ z₂ : E}
    (hz₁ : z₁ ∈ intrinsicInterior ℝ F) (hz₂ : z₂ ∈ intrinsicInterior ℝ F)
    (hb₁ : IsNormalBase P y z₁) (hb₂ : IsNormalBase P y z₂) :
    z₁ = z₂ := by
  have hc₁ : y - z₁ ∈ innerNormalCone P F :=
    (mem_innerNormalCone_singleton_iff_mem_innerNormalCone hF hz₁).mp hb₁.2.2
  have hc₂ : y - z₂ ∈ innerNormalCone P F :=
    (mem_innerNormalCone_singleton_iff_mem_innerNormalCone hF hz₂).mp hb₂.2.2
  have horth₁ := innerNormalCone_subset_orthogonal_vectorSpan P F hc₁
  have horth₂ := innerNormalCone_subset_orthogonal_vectorSpan P F hc₂
  have hdiff : z₂ - z₁ ∈ (vectorSpan ℝ F)ᗮ := by
    have heq : z₂ - z₁ = (y - z₁) - (y - z₂) := by abel
    rw [heq]
    exact (vectorSpan ℝ F)ᗮ.sub_mem horth₁ horth₂
  have hspan : z₂ - z₁ ∈ vectorSpan ℝ F :=
    vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hz₂) (intrinsicInterior_subset hz₁)
  have hself : ⟪z₂ - z₁, z₂ - z₁⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ F) (z₂ - z₁)).mp hdiff (z₂ - z₁) hspan
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hself
  exact hself.symm

/-- The set of bases of normals to `∂P` emanating from `y`. -/
def normalBases (P : Set E) (y : E) : Set E := {z : E | IsNormalBase P y z}

/-- Definitional unfolding of `normalBases`. -/
theorem normalBases_def (P : Set E) (y : E) :
    normalBases P y = {z : E | IsNormalBase P y z} := by rfl

@[simp, grind =]
theorem mem_normalBases_iff {P : Set E} {y z : E} :
    z ∈ normalBases P y ↔ IsNormalBase P y z := by rfl

/-- The set of nonempty proper faces of `P`. -/
def properFaces (P : Set E) : Set (Set E) := {F : Set E | Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P}

/-- Definitional unfolding of `properFaces`. -/
theorem properFaces_def (P : Set E) :
    properFaces P = {F : Set E | Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P} := by rfl

@[simp, grind =]
theorem mem_properFaces_iff {P F : Set E} :
    F ∈ properFaces P ↔ Convex.IsFace P F ∧ F.Nonempty ∧ F ≠ P := by rfl

/-- Every convex polytope has finitely many proper faces. -/
theorem finite_properFaces {P : Set E} (hP : Convex.IsPolytope P) :
    (properFaces P).Finite :=
  hP.finite_faces.subset fun _ h ↦ h.1

/-- The **active region** `𝒜ℛ(F)` of a face `F` of `P`: the set of all `y ∈ interior P` admitting
a normal emanating from `y` to a supporting hyperplane of `P` along `F` with base in `F`, i.e.,
`∃ z ∈ F, y - z ∈ innerNormalCone P F`. -/
def activeRegion (P F : Set E) : Set E :=
  {y ∈ interior P | ∃ z ∈ F, y - z ∈ innerNormalCone P F}

/-- Definitional unfolding of `activeRegion`. -/
theorem activeRegion_def (P F : Set E) :
    activeRegion P F = {y ∈ interior P | ∃ z ∈ F, y - z ∈ innerNormalCone P F} := by rfl

@[simp, grind =]
theorem mem_activeRegion_iff {P F : Set E} {y : E} :
    y ∈ activeRegion P F ↔ y ∈ interior P ∧ ∃ z ∈ F, y - z ∈ innerNormalCone P F := by rfl

/-- Exact Minkowski-sum identity for `activeRegion` (Lemma `\label{LemmaAR}`):
`activeRegion P F = (innerNormalCone P F + F) ∩ interior P`. -/
theorem activeRegion_eq_innerNormalCone_add_inter (P F : Set E) :
    activeRegion P F = (innerNormalCone P F + F) ∩ interior P := by
  ext y
  simp only [activeRegion_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_add]
  refine ⟨fun ⟨hy, z, hzF, hcone⟩ ↦ ⟨⟨y - z, hcone, z, hzF, sub_add_cancel y z⟩, hy⟩,
    fun ⟨⟨u, hu, z, hzF, huz⟩, hy⟩ ↦ ⟨hy, z, hzF, ?_⟩⟩
  have hyz : y - z = u := by rw [← huz, add_sub_cancel_right]
  rwa [hyz]

/-- Origin-centered **Lemma `\label{LemmaAR}`**: if `F ⊆ P` and `0 ∈ intrinsicInterior ℝ F`, then
`activeRegion P F = ({x | ∀ p ∈ P, 0 ≤ ⟪p, x⟫} + F) ∩ interior P`. -/
theorem activeRegion_eq_of_zero_mem_intrinsicInterior
    {P F : Set E} (hFP : F ⊆ P) (h0 : (0 : E) ∈ intrinsicInterior ℝ F) :
    activeRegion P F = ({x : E | ∀ p ∈ P, 0 ≤ ⟪p, x⟫} + F) ∩ interior P := by
  rw [activeRegion_eq_innerNormalCone_add_inter,
    innerNormalCone_eq_of_zero_mem_intrinsicInterior hFP h0]

/-- Every point of `activeRegion P F` for a proper face `F` of `P` has a normal base in `F`. -/
theorem activeRegion_subset_exists_isNormalBase
    {P F : Set E} (hF : Convex.IsFace P F) (hFneP : F ≠ P) :
    activeRegion P F ⊆ {y ∈ interior P | ∃ z ∈ F, IsNormalBase P y z} := by
  rintro y ⟨hy, z, hzF, hu⟩
  refine ⟨hy, z, hzF, ?_⟩
  have hzf : z ∈ frontier P := by
    refine ⟨subset_closure (hF.subset hzF), fun hzint ↦ hFneP ?_⟩
    exact face_eq_of_mem_intrinsicInterior hF hzF (interior_subset_intrinsicInterior hzint)
  exact ⟨hzf, fun h ↦ hzf.2 (h ▸ hy),
    innerNormalCone_antitone P (Set.singleton_subset_iff.mpr hzF) hu⟩

/-- The **relative-interior active region** of a face `F` of `P`: points `y ∈ interior P` whose
normal base on `F` lies in `intrinsicInterior ℝ F`. -/
def activeRegionIntrinsic (P F : Set E) : Set E :=
  {y ∈ interior P | ∃ z ∈ intrinsicInterior ℝ F, IsNormalBase P y z}

/-- Definitional unfolding of `activeRegionIntrinsic`. -/
theorem activeRegionIntrinsic_def (P F : Set E) :
    activeRegionIntrinsic P F =
      {y ∈ interior P | ∃ z ∈ intrinsicInterior ℝ F, IsNormalBase P y z} := by rfl

@[simp, grind =]
theorem mem_activeRegionIntrinsic_iff {P F : Set E} {y : E} :
    y ∈ activeRegionIntrinsic P F ↔
      y ∈ interior P ∧ ∃ z ∈ intrinsicInterior ℝ F, IsNormalBase P y z := by rfl

/-- Relative-interior active region characterization: for any proper face `F` of `P`,
`activeRegionIntrinsic P F = (innerNormalCone P F + intrinsicInterior ℝ F) ∩ interior P`. -/
theorem activeRegionIntrinsic_eq_innerNormalCone_add_inter
    {P F : Set E} (hF : Convex.IsFace P F) (hFneP : F ≠ P) :
    activeRegionIntrinsic P F = (innerNormalCone P F + intrinsicInterior ℝ F) ∩ interior P := by
  ext y
  simp only [activeRegionIntrinsic_def, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_add]
  refine ⟨fun ⟨hy, z, hzri, hb⟩ ↦ ?_, fun ⟨⟨u, hu, z, hzri, huz⟩, hy⟩ ↦ ?_⟩
  · refine ⟨⟨y - z, ?_, z, hzri, sub_add_cancel y z⟩, hy⟩
    exact (mem_innerNormalCone_singleton_iff_mem_innerNormalCone hF hzri).mp hb.2.2
  · refine ⟨hy, z, hzri, ?_⟩
    rw [isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior hF hFneP hy hzri]
    have hyz : y - z = u := by rw [← huz, add_sub_cancel_right]
    rwa [hyz]

/-- Every relative-interior active region is contained in the active region of the same face. -/
theorem activeRegionIntrinsic_subset_activeRegion
    {P F : Set E} (hF : Convex.IsFace P F) (hFneP : F ≠ P) :
    activeRegionIntrinsic P F ⊆ activeRegion P F := by
  rw [activeRegionIntrinsic_eq_innerNormalCone_add_inter hF hFneP,
    activeRegion_eq_innerNormalCone_add_inter]
  exact Set.inter_subset_inter_left _
    (Set.add_subset_add_left (intrinsicInterior_subset (𝕜 := ℝ) (s := F)))

/-- Origin-centered relative-interior active region identity: when `0 ∈ intrinsicInterior ℝ F`,
`activeRegionIntrinsic P F = ({x | ∀ p ∈ P, 0 ≤ ⟪p, x⟫} + intrinsicInterior ℝ F) ∩ interior P`. -/
theorem activeRegionIntrinsic_eq_of_zero_mem_intrinsicInterior
    {P F : Set E} (hF : Convex.IsFace P F) (hFneP : F ≠ P)
    (h0 : (0 : E) ∈ intrinsicInterior ℝ F) :
    activeRegionIntrinsic P F =
      ({x : E | ∀ p ∈ P, 0 ≤ ⟪p, x⟫} + intrinsicInterior ℝ F) ∩ interior P := by
  rw [activeRegionIntrinsic_eq_innerNormalCone_add_inter hF hFneP,
    innerNormalCone_eq_of_zero_mem_intrinsicInterior hF.subset h0]

/-- The **bifurcation set** `ℬ(P)`: the union of the frontiers of the active regions over all
proper faces of `P`. -/
def bifurcationSet (P : Set E) : Set E :=
  ⋃ F ∈ properFaces P, frontier (activeRegion P F)

/-- Definitional unfolding of `bifurcationSet`. -/
theorem bifurcationSet_def (P : Set E) :
    bifurcationSet P = ⋃ F ∈ properFaces P, frontier (activeRegion P F) := by rfl

@[simp, grind =]
theorem mem_bifurcationSet_iff {P : Set E} {y : E} :
    y ∈ bifurcationSet P ↔ ∃ F ∈ properFaces P, y ∈ frontier (activeRegion P F) := by
  rw [bifurcationSet_def, Set.mem_iUnion₂]
  simp only [exists_prop]

/-- The **relative-interior (sheet) bifurcation set** of `P`: the union of the frontiers of the
relative-interior active regions `activeRegionIntrinsic P F` over all proper faces `F` of `P`. -/
def intrinsicBifurcationSet (P : Set E) : Set E :=
  ⋃ F ∈ properFaces P, frontier (activeRegionIntrinsic P F)

/-- Definitional unfolding of `intrinsicBifurcationSet`. -/
theorem intrinsicBifurcationSet_def (P : Set E) :
    intrinsicBifurcationSet P = ⋃ F ∈ properFaces P, frontier (activeRegionIntrinsic P F) := by rfl

@[simp, grind =]
theorem mem_intrinsicBifurcationSet_iff {P : Set E} {y : E} :
    y ∈ intrinsicBifurcationSet P ↔
      ∃ F ∈ properFaces P, y ∈ frontier (activeRegionIntrinsic P F) := by
  rw [intrinsicBifurcationSet_def, Set.mem_iUnion₂]
  simp only [exists_prop]

/-- The number `n(P, y)` of normals to `∂P` emanating from `y`. -/
noncomputable def normalCount (P : Set E) (y : E) : ℕ := (normalBases P y).ncard

/-- Definitional unfolding of `normalCount`. -/
theorem normalCount_def (P : Set E) (y : E) : normalCount P y = (normalBases P y).ncard := by rfl

/-- The maximum number `𝒩(P) = max_{y ∈ int P} n(P, y)` of concurrent normals. -/
noncomputable def maxNormalCount (P : Set E) : ℕ := sSup (normalCount P '' interior P)

/-- Definitional unfolding of `maxNormalCount`. -/
theorem maxNormalCount_def (P : Set E) : maxNormalCount P = sSup (normalCount P '' interior P) := by
  rfl

section FiniteDimPolytope

variable [FiniteDimensional ℝ E]

/-- For a convex polytope `P`, the minimal face map `z ↦ Convex.minimalFace P z` is injective
on `normalBases P y`. -/
theorem injOn_minimalFace_normalBases {P : Set E} (hP : Convex.IsPolytope P) {y : E} :
    Set.InjOn (Convex.minimalFace P) (normalBases P y) := by
  intro z₁ hz₁ z₂ hz₂ heq
  have hz₁P : z₁ ∈ P := hP.isCompact.isClosed.closure_eq ▸ hz₁.1.1
  have hz₂P : z₂ ∈ P := hP.isCompact.isClosed.closure_eq ▸ hz₂.1.1
  have hF : Convex.IsFace P (Convex.minimalFace P z₁) := Convex.isFace_minimalFace hP hz₁P
  have hri₁ : z₁ ∈ intrinsicInterior ℝ (Convex.minimalFace P z₁) :=
    Convex.mem_intrinsicInterior_minimalFace hP hz₁P
  have hri₂ : z₂ ∈ intrinsicInterior ℝ (Convex.minimalFace P z₁) :=
    heq ▸ Convex.mem_intrinsicInterior_minimalFace hP hz₂P
  exact hz₁.eq_of_mem_intrinsicInterior hF hri₁ hri₂ hz₂

/-- For a convex polytope `P` and `y ∈ interior P`, `Convex.minimalFace P` maps `normalBases P y`
into `properFaces P`. -/
theorem mapsTo_minimalFace_normalBases {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P) :
    Set.MapsTo (Convex.minimalFace P) (normalBases P y) (properFaces P) := by
  intro z hz
  have hzP : z ∈ P := hP.isCompact.isClosed.closure_eq ▸ hz.1.1
  refine ⟨Convex.isFace_minimalFace hP hzP, Convex.minimalFace_nonempty P z, fun hMP ↦ ?_⟩
  have hri : z ∈ intrinsicInterior ℝ (Convex.minimalFace P z) :=
    Convex.mem_intrinsicInterior_minimalFace hP hzP
  rw [hMP, TauCeti.mem_intrinsicInterior_iff_eventually] at hri
  have haffP : affineSpan ℝ P = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      ⟨y, subset_affineSpan ℝ P (interior_subset hy)⟩).mp
      (by
        rw [direction_affineSpan, eq_top_iff]
        intro v _
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
        let t : ℝ := r / (2 * (‖v‖ + 1))
        have ht : 0 < t := div_pos hr (by positivity)
        have hmem : y + t • v ∈ P := interior_subset <| hball <| by
          rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
            Real.norm_of_nonneg ht.le]
          dsimp [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * (‖v‖ + 1))]
          nlinarith [norm_nonneg v]
        have hsub : t • v ∈ vectorSpan ℝ P := by
          simpa [add_sub_cancel_left] using vsub_mem_vectorSpan ℝ hmem (interior_subset hy)
        simpa [inv_smul_smul₀ ht.ne'] using (vectorSpan ℝ P).smul_mem t⁻¹ hsub)
  exact hz.1.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset hri.2 fun w hw ↦ hw (haffP ▸ AffineSubspace.mem_top ℝ E w)))

/-- Every interior point of a convex polytope has only finitely many normals to `∂P`. -/
theorem finite_normalBases {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P) :
    (normalBases P y).Finite :=
  Set.Finite.of_injOn (mapsTo_minimalFace_normalBases hP hy)
    (injOn_minimalFace_normalBases hP) (finite_properFaces hP)

/-- Upper bound on concurrent normals from an interior point: for every `y ∈ interior P`, the
number of normals emanating from `y` does not exceed the number of proper faces of `P`. -/
theorem ncard_normalBases_le_numProperFaces {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P) :
    (normalBases P y).ncard ≤ (properFaces P).ncard :=
  Set.ncard_le_ncard_of_injOn (Convex.minimalFace P) (mapsTo_minimalFace_normalBases hP hy)
    (injOn_minimalFace_normalBases hP) (finite_properFaces hP)

/-- `normalCount P y ≤ (properFaces P).ncard` for every `y ∈ interior P`. -/
theorem normalCount_le_numProperFaces {P : Set E} (hP : Convex.IsPolytope P)
    {y : E} (hy : y ∈ interior P) :
    normalCount P y ≤ (properFaces P).ncard :=
  ncard_normalBases_le_numProperFaces hP hy

/-- `normalCount P y ≤ maxNormalCount P` for every `y ∈ interior P`. -/
theorem le_maxNormalCount {P : Set E} (hP : Convex.IsPolytope P) {y : E} (hy : y ∈ interior P) :
    normalCount P y ≤ maxNormalCount P := by
  refine le_csSup ⟨(properFaces P).ncard, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact normalCount_le_numProperFaces hP hw

/-- `maxNormalCount P` never exceeds the number of proper faces of `P`. -/
theorem maxNormalCount_le_numProperFaces {P : Set E} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    maxNormalCount P ≤ (properFaces P).ncard := by
  refine csSup_le (hPint.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact normalCount_le_numProperFaces hP hy

/-- Orthogonal projection of `y` onto the affine hull `affineSpan ℝ F` of a nonempty subset `F`. -/
noncomputable def faceOrthProj (F : Set E) (y : E) : E := by
  classical
  exact if hF : F.Nonempty then
    hF.some + (vectorSpan ℝ F).starProjection (y - hF.some)
  else y

/-- `y` **projects to** `F` if the orthogonal projection of `y` onto `affineSpan ℝ F` lies in `F`.
-/
def projectsTo (F : Set E) (y : E) : Prop := faceOrthProj F y ∈ F

/-- Definitional unfolding of `projectsTo`. -/
theorem projectsTo_def (F : Set E) (y : E) : projectsTo F y ↔ faceOrthProj F y ∈ F := by rfl

/-- `y` **projects to the relative interior** of `F` if `faceOrthProj F y ∈ intrinsicInterior ℝ F`.
-/
def projectsToInterior (F : Set E) (y : E) : Prop := faceOrthProj F y ∈ intrinsicInterior ℝ F

/-- Definitional unfolding of `projectsToInterior`. -/
theorem projectsToInterior_def (F : Set E) (y : E) :
    projectsToInterior F y ↔ faceOrthProj F y ∈ intrinsicInterior ℝ F := by rfl

/-- For any nonempty `F`, `faceOrthProj F y` belongs to `affineSpan ℝ F`. -/
theorem faceOrthProj_mem_affineSpan {F : Set E} (hF : F.Nonempty) (y : E) :
    faceOrthProj F y ∈ affineSpan ℝ F := by
  classical
  have hdef : faceOrthProj F y = hF.some + (vectorSpan ℝ F).starProjection (y - hF.some) := by
    dsimp [faceOrthProj]; split_ifs; rfl
  rw [hdef, add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction
    (direction_affineSpan ℝ F ▸ Submodule.coe_mem _)
    (subset_affineSpan ℝ F hF.some_mem)

/-- `y - faceOrthProj F y` is orthogonal to `vectorSpan ℝ F`. -/
theorem sub_faceOrthProj_mem_orthogonal_vectorSpan {F : Set E} (hF : F.Nonempty) (y : E) :
    y - faceOrthProj F y ∈ (vectorSpan ℝ F)ᗮ := by
  classical
  have hdef : faceOrthProj F y = hF.some + (vectorSpan ℝ F).starProjection (y - hF.some) := by
    dsimp [faceOrthProj]; split_ifs; rfl
  rw [hdef, show y - (hF.some + (vectorSpan ℝ F).starProjection (y - hF.some)) =
    (y - hF.some) - (vectorSpan ℝ F).starProjection (y - hF.some) by abel]
  exact Submodule.sub_starProjection_mem_orthogonal (y - hF.some)

/-- Uniqueness of orthogonal projection onto `affineSpan ℝ F`: if `z ∈ affineSpan ℝ F` and
`y - z ∈ (vectorSpan ℝ F)ᗮ`, then `faceOrthProj F y = z`. -/
theorem faceOrthProj_eq_of_mem_affineSpan_of_orthogonal {F : Set E} (hF : F.Nonempty)
    {y z : E} (hz : z ∈ affineSpan ℝ F) (horth : y - z ∈ (vectorSpan ℝ F)ᗮ) :
    faceOrthProj F y = z := by
  have h1 := faceOrthProj_mem_affineSpan hF y
  have h2 := sub_faceOrthProj_mem_orthogonal_vectorSpan hF y
  have hspan : faceOrthProj F y - z ∈ vectorSpan ℝ F := by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction h1 hz
  have hperp : faceOrthProj F y - z ∈ (vectorSpan ℝ F)ᗮ := by
    have heq : faceOrthProj F y - z = (y - z) - (y - faceOrthProj F y) := by abel
    rw [heq]
    exact (vectorSpan ℝ F)ᗮ.sub_mem horth h2
  have h0 : ⟪faceOrthProj F y - z, faceOrthProj F y - z⟫ = 0 :=
    (Submodule.mem_orthogonal (vectorSpan ℝ F) _).mp hperp _ hspan
  rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
  exact h0

/-- Formula for `faceOrthProj F y` relative to any base point `z₀ ∈ affineSpan ℝ F`. -/
theorem faceOrthProj_eq_add_starProjection {F : Set E} (hF : F.Nonempty)
    {z₀ : E} (hz₀ : z₀ ∈ affineSpan ℝ F) (y : E) :
    faceOrthProj F y = z₀ + (vectorSpan ℝ F).starProjection (y - z₀) := by
  refine faceOrthProj_eq_of_mem_affineSpan_of_orthogonal hF ?_ ?_
  · rw [add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ F ▸ Submodule.coe_mem _) hz₀
  · rw [show y - (z₀ + (vectorSpan ℝ F).starProjection (y - z₀)) =
      (y - z₀) - (vectorSpan ℝ F).starProjection (y - z₀) by abel]
    exact Submodule.sub_starProjection_mem_orthogonal (y - z₀)

/-- For any normal base `z` of `P` from `y` lying on a face `F` with `y - z ∈ innerNormalCone P F`,
`z` equals the orthogonal projection `faceOrthProj F y`. -/
theorem eq_faceOrthProj_of_mem_innerNormalCone {P F : Set E} {y z : E}
    (hz : z ∈ F) (hcone : y - z ∈ innerNormalCone P F) :
    z = faceOrthProj F y :=
  (faceOrthProj_eq_of_mem_affineSpan_of_orthogonal ⟨z, hz⟩
    (subset_affineSpan ℝ F hz) (innerNormalCone_subset_orthogonal_vectorSpan P F hcone)).symm

/-- Projection characterization of `activeRegion P F`: `y ∈ activeRegion P F` iff
`y ∈ interior P`, `projectsTo F y`, and `y - faceOrthProj F y ∈ innerNormalCone P F`. -/
theorem mem_activeRegion_iff_faceOrthProj {P F : Set E} {y : E} :
    y ∈ activeRegion P F ↔
      y ∈ interior P ∧ projectsTo F y ∧ y - faceOrthProj F y ∈ innerNormalCone P F := by
  rw [mem_activeRegion_iff, projectsTo_def]
  refine ⟨fun ⟨hy, z, hzF, hcone⟩ ↦ ?_,
    fun ⟨hy, hproj, hcone⟩ ↦ ⟨hy, faceOrthProj F y, hproj, hcone⟩⟩
  have hz_eq := eq_faceOrthProj_of_mem_innerNormalCone hzF hcone
  exact ⟨hy, hz_eq ▸ hzF, hz_eq ▸ hcone⟩

/-- Projection characterization of `activeRegionIntrinsic P F` for a proper face `F` of `P`. -/
theorem mem_activeRegionIntrinsic_iff_faceOrthProj {P F : Set E} (hF : Convex.IsFace P F)
    (hFneP : F ≠ P) {y : E} :
    y ∈ activeRegionIntrinsic P F ↔
      y ∈ interior P ∧ projectsToInterior F y ∧ y - faceOrthProj F y ∈ innerNormalCone P F := by
  rw [mem_activeRegionIntrinsic_iff, projectsToInterior_def]
  refine ⟨fun ⟨hy, z, hzri, hb⟩ ↦ ?_, fun ⟨hy, hproj, hcone⟩ ↦ ?_⟩
  · have hcone : y - z ∈ innerNormalCone P F :=
      (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior hF hFneP hy hzri).mp hb
    have hz_eq := eq_faceOrthProj_of_mem_innerNormalCone (intrinsicInterior_subset hzri) hcone
    exact ⟨hy, hz_eq ▸ hzri, hz_eq ▸ hcone⟩
  · refine ⟨hy, faceOrthProj F y, hproj, ?_⟩
    exact (isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior
      hF hFneP hy hproj).mpr hcone

/-- **Facet normal-base criterion**: for a facet `F` of a convex polytope `P` with nonempty
interior and `y ∈ interior P`, `faceOrthProj F y` is a normal base of `P` from `y` lying in
`intrinsicInterior ℝ F` if and only if `projectsToInterior F y`. -/
theorem facet_isNormalBase_faceOrthProj_iff {P F : Set E} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) (hF : Convex.IsFacet P F) {y : E} (hy : y ∈ interior P) :
    (faceOrthProj F y ∈ intrinsicInterior ℝ F ∧ IsNormalBase P y (faceOrthProj F y)) ↔
      projectsToInterior F y := by
  refine ⟨fun h ↦ h.1, fun hproj ↦ ⟨hproj, ?_⟩⟩
  rw [isNormalBase_iff_mem_innerNormalCone_of_mem_intrinsicInterior hF.isFace hF.ne hy hproj]
  obtain ⟨u, ⟨hu_norm, hu_mem⟩, _⟩ := hP.existsUnique_unit_normal_of_isFacet hPint hF
  obtain ⟨hsupp, hray⟩ := hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint hF hu_norm hu_mem
  have hspan_orth : ((vectorSpan ℝ F)ᗮ : Set E) = Submodule.span ℝ {u} := by
    rw [← hP.span_normalCone_eq_orthogonal_vectorSpan hF.isFace hF.nonempty, hray]
    congr 1
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨r, _, rfl⟩
      exact Submodule.smul_mem _ r (Submodule.subset_span (Set.mem_singleton u))
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [hx]
      exact Submodule.subset_span ⟨1, zero_le_one, (one_smul ℝ u).symm⟩
  have horth_mem : y - faceOrthProj F y ∈ ((vectorSpan ℝ F)ᗮ : Set E) :=
    sub_faceOrthProj_mem_orthogonal_vectorSpan hF.nonempty y
  rw [hspan_orth, SetLike.mem_coe, Submodule.mem_span_singleton] at horth_mem
  obtain ⟨c, hc⟩ := horth_mem
  have hzF : faceOrthProj F y ∈ F := intrinsicInterior_subset hproj
  have hy_lt : ⟪y, u⟫ < ⟪faceOrthProj F y, u⟫ := by
    refine lt_of_le_of_ne ((hu_mem hzF).2 y (interior_subset hy)) fun heq ↦ hF.ne ?_
    have hyF : y ∈ F := by
      rw [hsupp]
      exact ⟨interior_subset hy, fun w hwP ↦ heq.symm ▸ (hu_mem hzF).2 w hwP⟩
    exact face_eq_of_mem_intrinsicInterior hF.isFace hyF (interior_subset_intrinsicInterior hy)
  have hc_neg : c < 0 := by
    have hinner : ⟪y - faceOrthProj F y, u⟫ = c := by
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one]
    rw [inner_sub_left] at hinner
    linarith
  rw [innerNormalCone_def, Set.mem_neg, hray, Set.mem_ofPred_eq]
  refine ⟨-c, by linarith, ?_⟩
  rw [← hc]
  module

end FiniteDimPolytope

section MorseIndexStratification

variable {n : ℕ}

/-- The **Morse index** of a critical point lying on the stratum of a face `F` of a polytope in
$\mathbb{R}^n$: `n - 1 - dim F`. -/
noncomputable def morseIndexOfFace (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) : ℕ :=
  n - 1 - Module.finrank ℝ (vectorSpan ℝ F)

/-- Definitional unfolding of `morseIndexOfFace`. -/
theorem morseIndexOfFace_def (n : ℕ) (F : Set (EuclideanSpace ℝ (Fin n))) :
    morseIndexOfFace n F = n - 1 - Module.finrank ℝ (vectorSpan ℝ F) := by rfl

/-- A point `y ∈ interior P` is **generic (nondegenerate)** if every normal base
`z ∈ normalBases P y` satisfies `Convex.minimalFace P z = Convex.supportFaceSet P (z - y)`. -/
def IsGenericInteriorPoint (P : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  y ∈ interior P ∧
    ∀ z ∈ normalBases P y,
      z ∈ intrinsicInterior ℝ (Convex.minimalFace P z) ∧
        Convex.minimalFace P z = Convex.supportFaceSet P (z - y)

/-- Definitional unfolding of `IsGenericInteriorPoint`. -/
theorem isGenericInteriorPoint_def (P : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) :
    IsGenericInteriorPoint P y ↔
      y ∈ interior P ∧
        ∀ z ∈ normalBases P y,
          z ∈ intrinsicInterior ℝ (Convex.minimalFace P z) ∧
            Convex.minimalFace P z = Convex.supportFaceSet P (z - y) := by rfl

/-- The set of normal bases from `y` having Morse index `i`. -/
noncomputable def criticalBasesOfIndex (P : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (i : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {z ∈ normalBases P y | morseIndexOfFace n (Convex.minimalFace P z) = i}

/-- Definitional unfolding of `criticalBasesOfIndex`. -/
theorem criticalBasesOfIndex_def (P : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    criticalBasesOfIndex P y i =
      {z ∈ normalBases P y | morseIndexOfFace n (Convex.minimalFace P z) = i} := by rfl

@[simp, grind =]
theorem mem_criticalBasesOfIndex_iff {P : Set (EuclideanSpace ℝ (Fin n))}
    {y z : EuclideanSpace ℝ (Fin n)} {i : ℕ} :
    z ∈ criticalBasesOfIndex P y i ↔
      z ∈ normalBases P y ∧ morseIndexOfFace n (Convex.minimalFace P z) = i := by rfl

/-- The number `m_i` of critical points of Morse index `i`. -/
noncomputable def criticalCountOfIndex (P : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (i : ℕ) : ℕ :=
  (criticalBasesOfIndex P y i).ncard

/-- Definitional unfolding of `criticalCountOfIndex`. -/
theorem criticalCountOfIndex_def (P : Set (EuclideanSpace ℝ (Fin n)))
    (y : EuclideanSpace ℝ (Fin n)) (i : ℕ) :
    criticalCountOfIndex P y i = (criticalBasesOfIndex P y i).ncard := by rfl

/-- Total normal count equals the sum of index counts `∑ i ∈ Finset.range n, m_i`. -/
theorem normalCount_eq_sum_criticalCountOfIndex (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ interior P) :
    normalCount P y = ∑ i ∈ Finset.range n, criticalCountOfIndex P y i := by
  classical
  have hfin : (normalBases P y).Finite := finite_normalBases hP hy
  have hsub : ∀ z ∈ normalBases P y,
      morseIndexOfFace n (Convex.minimalFace P z) ∈ Finset.range n := by
    intro z _
    rw [Finset.mem_range, morseIndexOfFace_def]
    omega
  rw [normalCount_def, ← hfin.coe_toFinset, Set.ncard_coe_finset]
  have hpart : hfin.toFinset.card =
      ∑ i ∈ Finset.range n,
        (hfin.toFinset.filter (fun z ↦ morseIndexOfFace n (Convex.minimalFace P z) = i)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext z
      simp only [Finset.mem_biUnion, Finset.mem_filter, hfin.mem_toFinset]
      exact ⟨fun hz ↦ ⟨_, hsub z hz, hz, rfl⟩, fun ⟨_, _, hz, _⟩ ↦ hz⟩
    · intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      simp only [Finset.mem_filter] at hz1 hz2
      exact hij (hz1.2.symm.trans hz2.2)
  rw [hpart]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfin_i : (criticalBasesOfIndex P y i).Finite := hfin.subset fun _ h ↦ h.1
  rw [criticalCountOfIndex_def, ← hfin_i.coe_toFinset, Set.ncard_coe_finset]
  congr 1
  ext z
  simp [criticalBasesOfIndex_def, hfin.mem_toFinset]

end MorseIndexStratification

end PolytopeNormals

end Papers.arxiv_2406_01773
