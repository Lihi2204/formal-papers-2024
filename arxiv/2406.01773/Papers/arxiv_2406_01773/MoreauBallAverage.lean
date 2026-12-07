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

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2406_01773.ActiveRegionsAndBifurcations

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import PaperLib.Analysis.PolyhedralBanach.Polytope
import PaperLib.Geometry.Euclidean.MedialAxis
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Moreau Ball Average and Generic Extremal Attainment for Concurrent Normals

Local Lebesgue ball-average invariance of `normalCount P` around arbitrary interior points
(including degenerate multi-sheet intersections of `bifurcationSet P`), generic upper and lower
perturbations, and attainment of `maxNormalCount P` on `interior P \ bifurcationSet P` from
Section 2 (`\label{SectionMorseTheor}`, Lemma at lines 323–333) of Nasonov–Panina–Siersma,
*Concurrent normals problem for convex polytopes and Euclidean distance degree*
(`arXiv:2406.01773v2`), formalized under standard Lean axioms:

- **Moreau ball average (`setIntegral_ball_normalCount`)**: for every convex polytope `P` in
  $\mathbb{R}^n$ and every `y₀ ∈ interior P`, there exists `r > 0` such that
  `Metric.ball y₀ r ⊆ interior P` and the Lebesgue integral of `normalCount P` over
  `Metric.ball y₀ r` equals `normalCount P y₀ * (volume (Metric.ball y₀ r)).toReal`.
- **Generic perturbation bounds (`exists_generic_near_ge`, `exists_generic_near_le`)**: every
  neighborhood of `y₀ ∈ interior P` contains generic points
  `y', y'' ∈ interior P \ bifurcationSet P` with `normalCount P y₀ ≤ normalCount P y'` and
  `normalCount P y'' ≤ normalCount P y₀`.
- **Generic supremum attainment (`maxNormalCount_eq_sSup_generic`)**: when `interior P` is
  nonempty, `maxNormalCount P` equals `sSup (normalCount P '' (interior P \ bifurcationSet P))` and
  is attained at a generic interior point (`exists_generic_normalCount_eq_maxNormalCount`).

## Main declarations

- `Papers.arxiv_2406_01773.setIntegral_ball_normalCount`
- `Papers.arxiv_2406_01773.exists_generic_near_ge`
- `Papers.arxiv_2406_01773.exists_generic_near_le`
- `Papers.arxiv_2406_01773.exists_generic_normalCount_eq_maxNormalCount`
- `Papers.arxiv_2406_01773.maxNormalCount_eq_sSup_generic`

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`), Section 2:
- Lines 323–333: `setIntegral_ball_normalCount`, `exists_generic_near_ge`,
  `exists_generic_near_le`, `exists_generic_normalCount_eq_maxNormalCount`,
  `maxNormalCount_eq_sSup_generic`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_01773

section OrthogonalDecompAndReflections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma starProjection_inf_orth_eq_sub {A B : Submodule ℝ E} (hAB : A ≤ B) (v : E) :
    (B ⊓ Aᗮ).starProjection v = B.starProjection v - A.starProjection v := by
  refine Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_
  · refine Submodule.mem_inf.mpr ⟨B.sub_mem (B.starProjection_apply_mem v)
      (hAB (A.starProjection_apply_mem v)), ?_⟩
    have hcomp : A.starProjection (B.starProjection v) = A.starProjection v :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hAB) v
    rw [← hcomp]
    exact Submodule.sub_starProjection_mem_orthogonal (B.starProjection v)
  · rw [show v - (B.starProjection v - A.starProjection v) =
      (v - B.starProjection v) + A.starProjection v by abel]
    refine (B ⊓ Aᗮ).orthogonal.add_mem ?_ ?_
    · exact Submodule.orthogonal_le inf_le_left (B.sub_starProjection_mem_orthogonal v)
    · intro w hw
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal A w).mp (Submodule.mem_inf.mp hw).2 _
        (A.starProjection_apply_mem v)

private lemma starProjection_inf_comp_eq {U₀ U_F U₁ : Submodule ℝ E}
    (_h₀F : U₀ ≤ U_F) (hF₁ : U_F ≤ U₁) (v : E) :
    (U_F ⊓ U₀ᗮ).starProjection ((U₁ ⊓ U₀ᗮ).starProjection v) = (U_F ⊓ U₀ᗮ).starProjection v := by
  exact DFunLike.congr_fun
    (Submodule.starProjection_comp_starProjection_of_le (inf_le_inf_right _ hF₁)) v

private lemma reflection_activeSubspace_proj {U₀ U_F U₁ : Submodule ℝ E}
    (h₀F : U₀ ≤ U_F) (hF₁ : U_F ≤ U₁) (v : E) :
    let V₁ := U₁ ⊓ U₀ᗮ
    let V_F := U_F ⊓ U₀ᗮ
    let S_F := U_F ⊔ U₁ᗮ
    let w := S_F.reflection v
    U₀.starProjection w = U₀.starProjection v ∧
    U₁ᗮ.starProjection w = U₁ᗮ.starProjection v ∧
    V_F.starProjection (V₁.starProjection w) = V_F.starProjection (V₁.starProjection v) ∧
    V₁.starProjection w - V_F.starProjection (V₁.starProjection w) =
      -(V₁.starProjection v - V_F.starProjection (V₁.starProjection v)) := by
  dsimp only
  set V₁ := U₁ ⊓ U₀ᗮ
  set V_F := U_F ⊓ U₀ᗮ
  set S_F := U_F ⊔ U₁ᗮ
  set a := U_F.starProjection v
  set b := U₁ᗮ.starProjection v
  set c := U₁.starProjection v - U_F.starProjection v
  have ha : a ∈ S_F := Submodule.mem_sup_left (U_F.starProjection_apply_mem v)
  have hb : b ∈ S_F := Submodule.mem_sup_right (U₁ᗮ.starProjection_apply_mem v)
  have hc_orth : c ∈ S_Fᗮ := by
    intro x hx
    rw [Submodule.mem_sup] at hx
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := hx
    have hcomp : U_F.starProjection (U₁.starProjection v) = U_F.starProjection v :=
      DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le hF₁) v
    have h1 : ⟪c, x₁⟫ = 0 := by
      rw [real_inner_comm]
      have horth : U₁.starProjection v - U_F.starProjection (U₁.starProjection v) ∈ U_Fᗮ :=
        Submodule.sub_starProjection_mem_orthogonal _
      rw [hcomp] at horth
      exact (Submodule.mem_orthogonal U_F _).mp horth x₁ hx₁
    have hc_mem : c ∈ U₁ :=
      U₁.sub_mem (U₁.starProjection_apply_mem v) (hF₁ (U_F.starProjection_apply_mem v))
    have h2 : ⟪c, x₂⟫ = 0 := (Submodule.mem_orthogonal U₁ x₂).mp hx₂ c hc_mem
    rw [real_inner_comm, inner_add_right, h1, h2, add_zero]
  have hv : v = a + b + c := by
    have h1 := U₁.starProjection_add_starProjection_orthogonal v
    dsimp only [a, b, c]
    nth_rw 1 [← h1]
    abel
  have hRw : S_F.reflection v = a + b - c := by
    calc S_F.reflection v = S_F.reflection (a + b + c) := by rw [← hv]
      _ = S_F.reflection a + S_F.reflection b + S_F.reflection c := by simp [map_add]
      _ = a + b + (-c) := by
        rw [S_F.reflection_mem_subspace_eq_self ha, S_F.reflection_mem_subspace_eq_self hb,
          S_F.reflection_mem_subspace_orthogonalComplement_eq_neg hc_orth]
      _ = a + b - c := by abel
  have hU_F_w : U_F.starProjection (S_F.reflection v) = a := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (U_F.starProjection_apply_mem v) ?_
    rw [hRw, show a + b - c - a = b - c by abel]
    refine U_Fᗮ.sub_mem ?_ ?_
    · exact Submodule.orthogonal_le hF₁ (U₁ᗮ.starProjection_apply_mem v)
    · exact Submodule.orthogonal_le le_sup_left hc_orth
  have hU₀_w : U₀.starProjection (S_F.reflection v) = U₀.starProjection v := by
    have h1 := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h₀F)
      (S_F.reflection v)
    have h2 := DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h₀F) v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h1 h2
    rw [← h1, hU_F_w, ← h2]
  have hU₁perp_w : U₁ᗮ.starProjection (S_F.reflection v) = b := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (U₁ᗮ.starProjection_apply_mem v) ?_
    rw [hRw, show a + b - c - b = a - c by abel]
    intro x hx
    have haU₁ : a ∈ U₁ := hF₁ (U_F.starProjection_apply_mem v)
    have hcU₁ : c ∈ U₁ :=
      U₁.sub_mem (U₁.starProjection_apply_mem v) (hF₁ (U_F.starProjection_apply_mem v))
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal U₁ x).mp hx _ (U₁.sub_mem haU₁ hcU₁)
  have hU₁_w : U₁.starProjection (S_F.reflection v) = a - c := by
    have h := U₁.starProjection_add_starProjection_orthogonal (S_F.reflection v)
    rw [hU₁perp_w] at h
    have h' := eq_sub_of_add_eq h
    rw [h', hRw]
    abel
  have hV₁_w : V₁.starProjection (S_F.reflection v) =
      (U_F.starProjection v - U₀.starProjection v) - c := by
    rw [starProjection_inf_orth_eq_sub (h₀F.trans hF₁), hU₁_w, hU₀_w]
    dsimp only [a]; abel
  have hV₁_v : V₁.starProjection v = (U_F.starProjection v - U₀.starProjection v) + c := by
    rw [starProjection_inf_orth_eq_sub (h₀F.trans hF₁)]
    dsimp only [c]; abel
  have hVF_v : V_F.starProjection (V₁.starProjection v) =
      U_F.starProjection v - U₀.starProjection v := by
    dsimp only [V_F, V₁]
    rw [starProjection_inf_comp_eq h₀F hF₁, starProjection_inf_orth_eq_sub h₀F]
  have hVF_w : V_F.starProjection (V₁.starProjection (S_F.reflection v)) =
      U_F.starProjection v - U₀.starProjection v := by
    dsimp only [V_F, V₁]
    rw [starProjection_inf_comp_eq h₀F hF₁, starProjection_inf_orth_eq_sub h₀F, hU_F_w, hU₀_w]
  refine ⟨hU₀_w, hU₁perp_w, by rw [hVF_w, hVF_v], ?_⟩
  change V₁.starProjection (S_F.reflection v) -
      V_F.starProjection (V₁.starProjection (S_F.reflection v)) =
    -(V₁.starProjection v - V_F.starProjection (V₁.starProjection v))
  rw [hVF_w, hVF_v, hV₁_w, hV₁_v]
  abel

end OrthogonalDecompAndReflections

section LocalMoreauCone

private lemma exists_pos_le_of_finset {ι : Type*} (M : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ M, 0 < a i) : ∃ t > 0, ∀ i ∈ M, t ≤ a i := by
  rcases M.eq_empty_or_nonempty with rfl | hMne
  · exact ⟨1, zero_lt_one, fun i hi ↦ False.elim (Finset.notMem_empty i hi)⟩
  · exact ⟨M.inf' hMne a, (Finset.lt_inf'_iff hMne).mpr ha, fun i hi ↦ Finset.inf'_le a hi⟩

private lemma exists_pos_mul_lt_of_finset {ι : Type*} (M : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ M, 0 < a i) (hb : ∀ i ∈ M, 0 ≤ b i) :
    ∃ t > 0, ∀ i ∈ M, b i * t < a i := by
  obtain ⟨t, ht, hle⟩ := exists_pos_le_of_finset M (a := fun i ↦ a i / (b i + 1))
    (fun i hi ↦ div_pos (ha i hi) (by linarith [hb i hi]))
  refine ⟨t, ht, fun i hi ↦ ?_⟩
  have h1 : t * (b i + 1) ≤ a i := (le_div_iff₀ (by linarith [hb i hi])).mp (hle i hi)
  have h2 : 0 ≤ b i := hb i hi
  nlinarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma face_eq_inter_affineSpan' {P F : Set E} (hP : Convex ℝ P) (hF : Convex.IsFace P F)
    (hFne : F.Nonempty) : F = P ∩ affineSpan ℝ F := by
  refine Subset.antisymm (fun x hx ↦ ⟨hF.subset hx, subset_affineSpan ℝ F hx⟩) ?_
  rintro x ⟨hxP, hxA⟩
  obtain ⟨q₀, hq₀⟩ := hFne.intrinsicInterior (hF.convex hP)
  have hq₀F : q₀ ∈ F := intrinsicInterior_subset hq₀
  have hv : q₀ - x ∈ (affineSpan ℝ F).direction :=
    AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ F hq₀F) hxA
  obtain ⟨ε, hε_mem, hε_pos⟩ :=
    (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hq₀ hv).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
  exact hF.isExtreme.right_mem_of_mem_openSegment (hF.subset hε_mem) hxP hq₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, by positivity, by positivity, by field_simp, by
      simp only [smul_add, smul_sub, smul_smul]
      rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
        one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

private lemma faceOrthProj_mem_normalBases_of_active {P F : Set E} (_hP : Convex.IsPolytope P)
    (hF : F ∈ properFaces P) {y : E} (hy : y ∈ activeRegion P F) :
    faceOrthProj F y ∈ normalBases P y := by
  obtain ⟨hFace, -, hFneP⟩ := mem_properFaces_iff.mp hF
  obtain ⟨hyint, hproj, hcone⟩ := mem_activeRegion_iff_faceOrthProj.mp hy
  rw [projectsTo_def] at hproj
  have hzf : faceOrthProj F y ∈ frontier P := by
    refine ⟨subset_closure (hFace.subset hproj), fun hzint ↦ hFneP ?_⟩
    exact face_eq_of_mem_intrinsicInterior hFace hproj (interior_subset_intrinsicInterior hzint)
  rw [mem_normalBases_iff, isNormalBase_def]
  exact ⟨hzf, fun h ↦ hzf.2 (h.symm ▸ hyint),
    innerNormalCone_antitone P (singleton_subset_iff.mpr hproj) hcone⟩

private lemma minimalFace_and_supportFaceSet_of_normalBase {P : Set E} (hP : Convex.IsPolytope P)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ interior P) (hz₀ : z₀ ∈ normalBases P y₀) :
    let F₀ := Convex.minimalFace P z₀
    let F₁ := Convex.supportFaceSet P (z₀ - y₀)
    z₀ ∈ P ∧ F₀ ∈ properFaces P ∧ F₁ ∈ properFaces P ∧ F₀ ⊆ F₁ ∧
      y₀ - z₀ ∈ innerNormalCone P F₁ ∧
      ∀ F ∈ properFaces P,
        ((y₀ ∈ activeRegion P F ∧ faceOrthProj F y₀ = z₀) ↔ (F₀ ⊆ F ∧ F ⊆ F₁)) := by
  dsimp only
  have hz₀_nb := (isNormalBase_def P y₀ z₀).mp (mem_normalBases_iff.mp hz₀)
  have hz₀P : z₀ ∈ P := hP.isCompact.isClosed.closure_eq ▸ hz₀_nb.1.1
  let F₀ := Convex.minimalFace P z₀
  let F₁ := Convex.supportFaceSet P (z₀ - y₀)
  have hF₀ : F₀ ∈ properFaces P := mapsTo_minimalFace_normalBases hP hy₀ hz₀
  have hz₀F₁ : z₀ ∈ F₁ := by
    refine ⟨hz₀P, fun p hp ↦ ?_⟩
    have hcone :=
      (mem_innerNormalCone_iff (singleton_subset_iff.mpr hz₀P)).mp hz₀_nb.2.2 z₀ rfl p hp
    rw [inner_sub_left, sub_nonneg] at hcone
    rw [← neg_sub z₀ y₀, inner_neg_right, inner_neg_right] at hcone
    linarith
  have hF₁neP : F₁ ≠ P := by
    intro h
    have hy₀F₁ : y₀ ∈ F₁ := h.symm ▸ interior_subset hy₀
    have h1 : ⟪y₀, z₀ - y₀⟫ ≤ ⟪z₀, z₀ - y₀⟫ := hz₀F₁.2 y₀ (interior_subset hy₀)
    have h2 : ⟪z₀, z₀ - y₀⟫ ≤ ⟪y₀, z₀ - y₀⟫ := hy₀F₁.2 z₀ hz₀P
    have h0 : ⟪z₀ - y₀, z₀ - y₀⟫ = 0 := by rw [inner_sub_left]; linarith
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
    exact hz₀_nb.2.1 h0
  have hF₁ : F₁ ∈ properFaces P :=
    mem_properFaces_iff.mpr ⟨Convex.isFace_supportFaceSet P (z₀ - y₀), ⟨z₀, hz₀F₁⟩, hF₁neP⟩
  have hF₁face : Convex.IsFace P F₁ := (mem_properFaces_iff.mp hF₁).1
  have hF₀F₁ : F₀ ⊆ F₁ := Convex.minimalFace_subset hF₁face hz₀F₁
  have hcone₁ : y₀ - z₀ ∈ innerNormalCone P F₁ := by
    rw [innerNormalCone_def, Set.mem_neg, neg_sub, Convex.mem_normalCone_iff]
  refine ⟨hz₀P, hF₀, hF₁, hF₀F₁, hcone₁, fun F hF ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨hyF, hproj⟩
    have hFface : Convex.IsFace P F := (mem_properFaces_iff.mp hF).1
    obtain ⟨-, hFproj, hFcone⟩ := mem_activeRegion_iff_faceOrthProj.mp hyF
    rw [projectsTo_def, hproj] at hFproj
    refine ⟨Convex.minimalFace_subset hFface hFproj, ?_⟩
    have hneg : z₀ - y₀ ∈ Convex.normalCone P F := by
      have h' : -(y₀ - z₀) ∈ Convex.normalCone P F := by
        rw [← hproj]
        simpa [innerNormalCone_def] using hFcone
      simpa [neg_sub] using h'
    exact Convex.mem_normalCone_iff.mp hneg
  · rintro ⟨hF₀F, hFF₁⟩
    have hz₀F : z₀ ∈ F := hF₀F (Convex.mem_minimalFace P z₀)
    have hconeF : y₀ - z₀ ∈ innerNormalCone P F := innerNormalCone_antitone P hFF₁ hcone₁
    have hproj : faceOrthProj F y₀ = z₀ :=
      (eq_faceOrthProj_of_mem_innerNormalCone hz₀F hconeF).symm
    refine ⟨mem_activeRegion_iff_faceOrthProj.mpr ⟨hy₀, ?_, ?_⟩, hproj⟩
    · rw [projectsTo_def, hproj]; exact hz₀F
    · rw [hproj]; exact hconeF

private noncomputable def localTangentCone (P : Set E) (y₀ z₀ : E) : Set E :=
  let F₀ := Convex.minimalFace P z₀
  let F₁ := Convex.supportFaceSet P (z₀ - y₀)
  let V₁ := vectorSpan ℝ F₁ ⊓ (vectorSpan ℝ F₀)ᗮ
  {k ∈ V₁ | ∃ t : ℝ, 0 < t ∧ z₀ + t • k ∈ F₁}

private lemma localTangentCone_props {P : Set E} (hP : Convex.IsPolytope P)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ interior P) (hz₀ : z₀ ∈ normalBases P y₀) :
    let F₀ := Convex.minimalFace P z₀
    let F₁ := Convex.supportFaceSet P (z₀ - y₀)
    let U₀ := vectorSpan ℝ F₀
    let U₁ := vectorSpan ℝ F₁
    let V₁ := U₁ ⊓ U₀ᗮ
    let K₁ := localTangentCone P y₀ z₀
    (0 : E) ∈ K₁ ∧ K₁.Nonempty ∧ Convex ℝ K₁ ∧ IsClosed K₁ ∧ K₁ ⊆ (V₁ : Set E) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ k ∈ K₁, r • k ∈ K₁) ∧
      (∀ s ∈ F₁, V₁.starProjection (s - z₀) ∈ K₁) ∧
      (∃ r > 0, Metric.ball y₀ r ⊆ interior P ∧
        ∀ F, Convex.IsFace P F → F₀ ⊆ F → F ⊆ F₁ →
          ∀ v, ‖v‖ < r →
            (y₀ + v ∈ activeRegion P F ↔
              (vectorSpan ℝ F ⊓ U₀ᗮ).starProjection (V₁.starProjection v) ∈ K₁ ∧
              ∀ k ∈ K₁, 0 ≤ ⟪k, V₁.starProjection v -
                (vectorSpan ℝ F ⊓ U₀ᗮ).starProjection (V₁.starProjection v)⟫)) := by
  classical
  dsimp only
  obtain ⟨hz₀P, hF₀, hF₁, hF₀F₁, hcone₁, -⟩ :=
    minimalFace_and_supportFaceSet_of_normalBase hP hy₀ hz₀
  let F₀ := Convex.minimalFace P z₀
  let F₁ := Convex.supportFaceSet P (z₀ - y₀)
  let U₀ := vectorSpan ℝ F₀
  let U₁ := vectorSpan ℝ F₁
  let V₁ := U₁ ⊓ U₀ᗮ
  let K₁ := localTangentCone P y₀ z₀
  have hF₀face : Convex.IsFace P F₀ := (mem_properFaces_iff.mp hF₀).1
  have hF₁face : Convex.IsFace P F₁ := (mem_properFaces_iff.mp hF₁).1
  have hF₁conv : Convex ℝ F₁ := hF₁face.convex hP.convex
  have hz₀F₀ : z₀ ∈ F₀ := Convex.mem_minimalFace P z₀
  have hz₀F₁ : z₀ ∈ F₁ := hF₀F₁ hz₀F₀
  have hz₀_ri : z₀ ∈ intrinsicInterior ℝ F₀ := Convex.mem_intrinsicInterior_minimalFace hP hz₀P
  have h0K : (0 : E) ∈ K₁ := ⟨V₁.zero_mem, 1, zero_lt_one, by
    simp only [smul_zero, add_zero]; exact hz₀F₁⟩
  have hKsmul : ∀ r : ℝ, 0 ≤ r → ∀ k ∈ K₁, r • k ∈ K₁ := by
    intro r hr k hk
    rcases hr.eq_or_lt with rfl | hrpos
    · simpa using h0K
    · obtain ⟨hkV, t, ht, hmem⟩ := hk
      refine ⟨V₁.smul_mem r hkV, t / r, div_pos ht hrpos, ?_⟩
      rwa [smul_smul, div_mul_cancel₀ _ hrpos.ne']
  have hKconv : Convex ℝ K₁ := by
    intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | hapos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · rcases hb.eq_or_lt with rfl | hbpos
      · have ha1 : a = 1 := by linarith
        subst ha1; simpa using hx
      · obtain ⟨hxV, t₁, ht₁, hm₁⟩ := hx
        obtain ⟨hyV, t₂, ht₂, hm₂⟩ := hy
        let α := a / t₁ + b / t₂
        have hα : 0 < α := by positivity
        let t := α⁻¹
        have ht : 0 < t := inv_pos.mpr hα
        let w₁ := (a / t₁) * t
        let w₂ := (b / t₂) * t
        have hw₁ : 0 ≤ w₁ := by positivity
        have hw₂ : 0 ≤ w₂ := by positivity
        have hw_sum : w₁ + w₂ = 1 := by
          dsimp [w₁, w₂, t, α]; field_simp [hα.ne']
        refine ⟨V₁.add_mem (V₁.smul_mem a hxV) (V₁.smul_mem b hyV), t, ht, ?_⟩
        have hcomb := hF₁conv hm₁ hm₂ hw₁ hw₂ hw_sum
        have heq : w₁ • (z₀ + t₁ • x) + w₂ • (z₀ + t₂ • y) = z₀ + t • (a • x + b • y) := by
          have ha_eq : w₁ * t₁ = t * a := by
            dsimp [w₁, t]; field_simp [ht₁.ne', hα.ne']
          have hb_eq : w₂ * t₂ = t * b := by
            dsimp [w₂, t]; field_simp [ht₂.ne', hα.ne']
          calc w₁ • (z₀ + t₁ • x) + w₂ • (z₀ + t₂ • y)
              = (w₁ + w₂) • z₀ + ((w₁ * t₁) • x + (w₂ * t₂) • y) := by
                simp only [smul_add, smul_smul]; module
            _ = z₀ + t • (a • x + b • y) := by
                rw [hw_sum, one_smul, ha_eq, hb_eq]; module
        rwa [← heq]
  have hPcp : Convex.IsCompactPolyhedron P :=
    Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨z₀, hz₀P⟩, hP⟩
  obtain ⟨-, -, m, l, c, hP_half⟩ := Convex.isCompactPolyhedron_iff_exists_halfspace.mp hPcp
  have hl_le : ∀ x ∈ P, ∀ j : Fin m, l j x ≤ c j := by
    intro x hx j
    rw [hP_half, mem_iInter] at hx
    exact hx j
  let T : Finset (Fin m) := Finset.univ.filter (fun j ↦ ∀ x ∈ F₀, l j x = c j)
  have hT_U₀ : ∀ j ∈ T, ∀ u₀ ∈ U₀, l j u₀ = 0 := by
    intro j hj u₀ hu₀
    have hj_eq := (Finset.mem_filter.mp hj).2
    dsimp only [U₀] at hu₀
    rw [vectorSpan_def] at hu₀
    refine Submodule.span_induction (p := fun w _ ↦ l j w = 0) ?_ (map_zero _)
      (fun a b _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [map_smul, smul_eq_mul, ha, mul_zero]) hu₀
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp only [vsub_eq_sub, map_sub, hj_eq a ha, hj_eq b hb, sub_self]
  have hnotT_lt : ∀ j : Fin m, j ∉ T → l j z₀ < c j := by
    intro j hj
    refine lt_of_le_of_ne (hl_le z₀ hz₀P j) fun heq ↦ hj ?_
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun x hx ↦ ?_⟩
    let g : E →ᵃ[ℝ] ℝ := AffineMap.const ℝ E (c j) - (l j).toAffineMap
    have hg_apply (y : E) : g y = c j - l j y := rfl
    have hg_nn : ∀ y ∈ F₀, 0 ≤ g y := fun y hy ↦ by
      rw [hg_apply]
      linarith [hl_le y (hF₀face.subset hy) j]
    have hg_z₀ : g z₀ = 0 := by rw [hg_apply]; linarith
    have hgx := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hg_nn hz₀_ri hg_z₀ hx
    rw [hg_apply] at hgx
    linarith
  have hK_half : K₁ = {k ∈ (V₁ : Set E) | ∀ j ∈ T, l j k ≤ 0} := by
    ext k
    simp only [K₁, localTangentCone, Set.mem_ofPred_eq]
    refine and_congr_right fun hkV ↦ ⟨?_, ?_⟩
    · rintro ⟨t, ht, hmem⟩ j hj
      have hj_eq := (Finset.mem_filter.mp hj).2 z₀ hz₀F₀
      have hle := hl_le (z₀ + t • k) (hF₁face.subset hmem) j
      rw [map_add, map_smul, smul_eq_mul, hj_eq] at hle
      nlinarith
    · intro hTle
      let M_k : Finset (Fin m) := Finset.univ.filter (fun j ↦ j ∉ T)
      obtain ⟨t, ht, hbt⟩ := exists_pos_mul_lt_of_finset M_k
        (fun j hj ↦ sub_pos.mpr (hnotT_lt j (Finset.mem_filter.mp hj).2))
        (fun j _ ↦ mul_nonneg (norm_nonneg (l j)) (norm_nonneg k))
      have hbound : ∀ j : Fin m, j ∉ T → t * ‖l j‖ * ‖k‖ < c j - l j z₀ := fun j hj ↦ by
        have := hbt j (by simp [M_k, hj])
        linarith
      refine ⟨t, ht, ?_⟩
      change z₀ + t • k ∈ F₁
      rw [face_eq_inter_affineSpan' hP.convex hF₁face ⟨z₀, hz₀F₁⟩]
      refine ⟨?_, ?_⟩
      · rw [hP_half, mem_iInter]; intro j
        rw [ContinuousLinearMap.mem_supportingHalfspace_iff, map_add, map_smul, smul_eq_mul]
        by_cases hj : j ∈ T
        · have hj_eq := (Finset.mem_filter.mp hj).2 z₀ hz₀F₀
          rw [hj_eq]
          nlinarith [hTle j hj]
        · have hle : l j k ≤ ‖l j‖ * ‖k‖ := by
            calc l j k ≤ |l j k| := le_abs_self _
              _ = ‖l j k‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖l j‖ * ‖k‖ := (l j).le_opNorm k
          nlinarith [hbound j hj]
      · rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (direction_affineSpan ℝ F₁ ▸ U₁.smul_mem t (Submodule.mem_inf.mp hkV).1)
          (subset_affineSpan ℝ F₁ hz₀F₁)
  have hKclosed : IsClosed K₁ := by
    rw [hK_half, show {k : E | k ∈ (V₁ : Set E) ∧ ∀ j ∈ T, l j k ≤ 0} =
      (V₁ : Set E) ∩ ⋂ j ∈ T, {k : E | l j k ≤ 0} by ext; simp]
    refine (Submodule.isClosed_of_finiteDimensional V₁).inter ?_
    exact isClosed_biInter fun j _ ↦ isClosed_le (l j).continuous continuous_const
  have hproj_mem : ∀ s ∈ F₁, V₁.starProjection (s - z₀) ∈ K₁ := by
    intro s hs
    rw [hK_half]
    refine ⟨V₁.starProjection_apply_mem (s - z₀), fun j hj ↦ ?_⟩
    have hs_mem : s - z₀ ∈ U₁ := vsub_mem_vectorSpan ℝ hs hz₀F₁
    have hU₁_s : U₁.starProjection (s - z₀) = s - z₀ :=
      Submodule.starProjection_eq_self_iff.mpr hs_mem
    have hdecomp : V₁.starProjection (s - z₀) = (s - z₀) - U₀.starProjection (s - z₀) := by
      rw [starProjection_inf_orth_eq_sub (vectorSpan_mono ℝ hF₀F₁), hU₁_s]
    rw [hdecomp, map_sub, hT_U₀ j hj _ (U₀.starProjection_apply_mem _), sub_zero, map_sub,
      (Finset.mem_filter.mp hj).2 z₀ hz₀F₀, sub_nonpos]
    exact hl_le s (hF₁face.subset hs) j
  have hSfin := hP.extremePoints_finite
  let S := hSfin.toFinset
  obtain ⟨rP, hrP, hballP⟩ := Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  let M_notT : Finset (Fin m) := Finset.univ.filter (fun j ↦ j ∉ T)
  obtain ⟨r₁, hr₁, hr₁_m⟩ := exists_pos_mul_lt_of_finset M_notT
    (fun j hj ↦ sub_pos.mpr (hnotT_lt j (Finset.mem_filter.mp hj).2))
    (fun j _ ↦ norm_nonneg (l j))
  have hr₁_spec : ∀ j : Fin m, j ∉ T → ‖l j‖ * r₁ < c j - l j z₀ :=
    fun j hj ↦ hr₁_m j (by simp [M_notT, hj])
  let S_out : Finset E := S.filter (fun s ↦ s ∉ F₁)
  have hs_out_pos : ∀ s ∈ S_out, 0 < ⟪s - z₀, y₀ - z₀⟫ := fun s hs ↦ by
    have hsS := (Finset.mem_filter.mp hs).1
    have hsnot := (Finset.mem_filter.mp hs).2
    have hsP : s ∈ P := extremePoints_subset (hSfin.mem_toFinset.mp hsS)
    have hlt : ⟪s, z₀ - y₀⟫ < ⟪z₀, z₀ - y₀⟫ := by
      refine lt_of_le_of_ne (hz₀F₁.2 s hsP) fun heq ↦ hsnot ⟨hsP, fun y hyP ↦ ?_⟩
      exact heq.symm ▸ hz₀F₁.2 y hyP
    rw [inner_sub_left, ← neg_sub z₀ y₀, inner_neg_right, inner_neg_right]
    linarith
  obtain ⟨r₂, hr₂, hr₂_m⟩ := exists_pos_mul_lt_of_finset S_out hs_out_pos
    (fun s _ ↦ norm_nonneg (s - z₀))
  have hr₂_spec : ∀ s ∈ S, s ∉ F₁ → ‖s - z₀‖ * r₂ < ⟪s - z₀, y₀ - z₀⟫ :=
    fun s hs hnot ↦ hr₂_m s (by simp [S_out, hs, hnot])
  let r := min rP (min r₁ r₂)
  have hr_pos : 0 < r := lt_min hrP (lt_min hr₁ hr₂)
  refine ⟨h0K, ⟨0, h0K⟩, hKconv, hKclosed, fun _ h ↦ h.1, hKsmul, hproj_mem, r, hr_pos, ?_, ?_⟩
  · exact fun x hx ↦ hballP ((Metric.mem_ball.mp hx).trans_le (min_le_left _ _))
  · intro F hF hF₀F hFF₁ v hv
    have hvP : y₀ + v ∈ interior P := by
      refine hballP ?_
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hv.trans_le (min_le_left _ _)
    have hvr₁ : ‖v‖ < r₁ := hv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hvr₂ : ‖v‖ < r₂ := hv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    let U_F := vectorSpan ℝ F
    let V_F := U_F ⊓ U₀ᗮ
    have h₀F : U₀ ≤ U_F := vectorSpan_mono ℝ hF₀F
    have hF₁' : U_F ≤ U₁ := vectorSpan_mono ℝ hFF₁
    have hz₀F : z₀ ∈ F := hF₀F hz₀F₀
    have hproj_eq : faceOrthProj F (y₀ + v) =
        z₀ + (U₀.starProjection v + V_F.starProjection (V₁.starProjection v)) := by
      rw [faceOrthProj_eq_add_starProjection ⟨z₀, hz₀F⟩ (subset_affineSpan ℝ F hz₀F)]
      have hyz_orth : U_F.starProjection (y₀ - z₀) = 0 := by
        rw [Submodule.starProjection_apply_eq_zero_iff]
        exact Submodule.orthogonal_le hF₁'
          (innerNormalCone_subset_orthogonal_vectorSpan P F₁ hcone₁)
      have hv_eq : y₀ + v - z₀ = (y₀ - z₀) + v := by abel
      rw [hv_eq, map_add, hyz_orth, zero_add, starProjection_inf_comp_eq h₀F hF₁',
        starProjection_inf_orth_eq_sub h₀F]
      abel
    have hproj_iff : projectsTo F (y₀ + v) ↔ V_F.starProjection (V₁.starProjection v) ∈ K₁ := by
      rw [projectsTo_def, hproj_eq]
      let p₀ := U₀.starProjection v
      let q := V_F.starProjection (V₁.starProjection v)
      have hpq : p₀ + q = U_F.starProjection v := by
        dsimp only [p₀, q]
        rw [starProjection_inf_comp_eq h₀F hF₁', starProjection_inf_orth_eq_sub h₀F]
        abel
      have haff : z₀ + (p₀ + q) ∈ affineSpan ℝ F := by
        rw [add_comm, ← vadd_eq_add]
        exact AffineSubspace.vadd_mem_of_mem_direction
          (direction_affineSpan ℝ F ▸ hpq ▸ U_F.starProjection_apply_mem v)
          (subset_affineSpan ℝ F hz₀F)
      change z₀ + (p₀ + q) ∈ F ↔ q ∈ K₁
      rw [face_eq_inter_affineSpan' hP.convex hF ⟨z₀, hz₀F⟩, mem_inter_iff,
        AffineSubspace.mem_coe, and_iff_left haff]
      rw [hP_half, mem_iInter]
      have hqV₁ : q ∈ V₁ := (inf_le_inf_right U₀ᗮ hF₁') (V_F.starProjection_apply_mem _)
      rw [hK_half, Set.mem_ofPred_eq, SetLike.mem_coe, and_iff_right hqV₁]
      refine ⟨fun h j hj ↦ ?_, fun hTle j ↦ ?_⟩
      · have hle := h j
        rw [ContinuousLinearMap.mem_supportingHalfspace_iff, map_add, map_add,
          hT_U₀ j hj p₀ (U₀.starProjection_apply_mem v), (Finset.mem_filter.mp hj).2 z₀ hz₀F₀,
          zero_add] at hle
        linarith
      · rw [ContinuousLinearMap.mem_supportingHalfspace_iff]
        by_cases hj : j ∈ T
        · rw [map_add, map_add, hT_U₀ j hj p₀ (U₀.starProjection_apply_mem v),
            (Finset.mem_filter.mp hj).2 z₀ hz₀F₀, zero_add]
          linarith [hTle j hj]
        · have hnorm_pq : ‖p₀ + q‖ ≤ ‖v‖ := by
            rw [hpq]; exact U_F.norm_starProjection_apply_le v
          have hle : l j (p₀ + q) ≤ ‖l j‖ * ‖p₀ + q‖ := by
            calc l j (p₀ + q) ≤ |l j (p₀ + q)| := le_abs_self _
              _ = ‖l j (p₀ + q)‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖l j‖ * ‖p₀ + q‖ := (l j).le_opNorm (p₀ + q)
          have hlt := hr₁_spec j hj
          have hmul : ‖l j‖ * ‖p₀ + q‖ < c j - l j z₀ := by
            have hn : ‖l j‖ * ‖p₀ + q‖ ≤ ‖l j‖ * ‖v‖ :=
              mul_le_mul_of_nonneg_left hnorm_pq (norm_nonneg _)
            rcases (norm_nonneg (l j)).eq_or_lt with hl0 | hlpos
            · rw [← hl0, zero_mul]
              exact sub_pos.mpr (hnotT_lt j hj)
            · have hn2 : ‖l j‖ * ‖v‖ < ‖l j‖ * r₁ := mul_lt_mul_of_pos_left hvr₁ hlpos
              linarith
          rw [map_add]; linarith
    have hdiff_eq : (y₀ + v) - faceOrthProj F (y₀ + v) =
        (y₀ - z₀) + (v - U_F.starProjection v) := by
      rw [hproj_eq, starProjection_inf_comp_eq h₀F hF₁', starProjection_inf_orth_eq_sub h₀F]
      abel
    have hdiff_split : v - U_F.starProjection v =
        U₁ᗮ.starProjection v +
          (V₁.starProjection v - V_F.starProjection (V₁.starProjection v)) := by
      rw [starProjection_inf_comp_eq h₀F hF₁', starProjection_inf_orth_eq_sub h₀F,
        starProjection_inf_orth_eq_sub (h₀F.trans hF₁'), U₁.starProjection_orthogonal_val]
      abel
    have hdiff_orth : (y₀ + v) - faceOrthProj F (y₀ + v) ∈ U_Fᗮ := by
      rw [hdiff_eq]
      exact U_Fᗮ.add_mem
        (Submodule.orthogonal_le hF₁' (innerNormalCone_subset_orthogonal_vectorSpan P F₁ hcone₁))
        (U_F.sub_starProjection_mem_orthogonal v)
    have hcone_iff : (y₀ + v) - faceOrthProj F (y₀ + v) ∈ innerNormalCone P F ↔
        ∀ k ∈ K₁, 0 ≤ ⟪k, V₁.starProjection v - V_F.starProjection (V₁.starProjection v)⟫ := by
      set u := (y₀ + v) - faceOrthProj F (y₀ + v)
      have hu_iff : u ∈ innerNormalCone P F ↔ ∀ s ∈ S, 0 ≤ ⟪s - z₀, u⟫ := by
        rw [mem_innerNormalCone_iff hF.subset]
        refine ⟨fun h s hs ↦ h z₀ hz₀F s (extremePoints_subset (hSfin.mem_toFinset.mp hs)),
          fun h x hx p hp ↦ ?_⟩
        have hx0 : ⟪x - z₀, u⟫ = 0 :=
          (Submodule.mem_orthogonal U_F u).mp hdiff_orth _ (vsub_mem_vectorSpan ℝ hx hz₀F)
        have hpx : p - x = (p - z₀) - (x - z₀) := by abel
        rw [hpx, inner_sub_left, hx0, sub_zero]
        rw [hP.convexHull_extremePoints, ← hSfin.coe_toFinset, Finset.mem_convexHull'] at hp
        obtain ⟨w, hw_nn, hw_sum, rfl⟩ := hp
        have hsum : ∑ s ∈ S, w s • s - z₀ = ∑ s ∈ S, w s • (s - z₀) := by
          nth_rw 1 [show z₀ = ∑ s ∈ S, w s • z₀ by rw [← Finset.sum_smul, hw_sum, one_smul]]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ (smul_sub (w s) s z₀).symm
        rw [hsum, sum_inner]
        exact Finset.sum_nonneg fun s hs ↦ by
          rw [real_inner_smul_left]; exact mul_nonneg (hw_nn s hs) (h s hs)
      have h_inner_proj : ∀ s ∈ F₁, ∀ w ∈ V₁,
          ⟪s - z₀, w⟫ = ⟪V₁.starProjection (s - z₀), w⟫ := fun s hs w hw ↦ by
        have hsz : s - z₀ ∈ U₁ := vsub_mem_vectorSpan ℝ hs hz₀F₁
        have hs_decomp : s - z₀ = U₀.starProjection (s - z₀) + V₁.starProjection (s - z₀) := by
          rw [starProjection_inf_orth_eq_sub (vectorSpan_mono ℝ hF₀F₁),
            Submodule.starProjection_eq_self_iff.mpr hsz]
          abel
        have h0 : ⟪U₀.starProjection (s - z₀), w⟫ = 0 :=
          (Submodule.mem_orthogonal U₀ _).mp (Submodule.mem_inf.mp hw).2 _
            (U₀.starProjection_apply_mem _)
        nth_rw 1 [hs_decomp]
        rw [inner_add_left, h0, zero_add]
      have hdiff_in_V₁ : V₁.starProjection v - V_F.starProjection (V₁.starProjection v) ∈ V₁ :=
        V₁.sub_mem (V₁.starProjection_apply_mem v)
          ((inf_le_inf_right U₀ᗮ hF₁') (V_F.starProjection_apply_mem _))
      have hu_F₁ : ∀ s ∈ F₁, ⟪s - z₀, u⟫ =
          ⟪V₁.starProjection (s - z₀),
            V₁.starProjection v - V_F.starProjection (V₁.starProjection v)⟫ := by
        intro s hs
        have hU₁perp : ∀ w ∈ U₁ᗮ, ⟪s - z₀, w⟫ = 0 := fun w hw ↦
          (Submodule.mem_orthogonal U₁ w).mp hw _ (vsub_mem_vectorSpan ℝ hs hz₀F₁)
        rw [show u = (y₀ - z₀) + (v - U_F.starProjection v) from hdiff_eq, hdiff_split,
          inner_add_right, inner_add_right,
          hU₁perp _ (innerNormalCone_subset_orthogonal_vectorSpan P F₁ hcone₁),
          hU₁perp _ (U₁ᗮ.starProjection_apply_mem v), zero_add, zero_add]
        exact h_inner_proj s hs _ hdiff_in_V₁
      rw [hu_iff]
      refine ⟨fun hS k hk ↦ ?_, fun hK s hs ↦ ?_⟩
      · obtain ⟨-, t, ht, hmem⟩ := hk
        change z₀ + t • k ∈ F₁ at hmem
        rw [hF₁face.eq_convexHull_extremePoints hP] at hmem
        have hmem' : z₀ + t • k ∈ convexHull ℝ ((S.filter (· ∈ F₁) : Finset E) : Set E) := by
          rw [Finset.coe_filter]
          convert hmem using 2
          ext x
          simp [S, and_comm]
        rw [Finset.mem_convexHull'] at hmem'
        obtain ⟨w, hw_nn, hw_sum, hweq⟩ := hmem'
        have htk : t • k = ∑ s ∈ S.filter (· ∈ F₁), w s • (s - z₀) := by
          rw [← add_sub_cancel_left z₀ (t • k), ← hweq]
          nth_rw 1 [show z₀ = ∑ s ∈ S.filter (· ∈ F₁), w s • z₀ by
            rw [← Finset.sum_smul, hw_sum, one_smul]]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun s _ ↦ (smul_sub (w s) s z₀).symm
        have hsum_inner : t * ⟪k, V₁.starProjection v - V_F.starProjection (V₁.starProjection v)⟫ =
            ∑ s ∈ S.filter (· ∈ F₁), w s * ⟪s - z₀, u⟫ := by
          rw [← real_inner_smul_left, htk, sum_inner]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hsF₁ : s ∈ F₁ := (Finset.mem_filter.mp hs).2
          rw [real_inner_smul_left, hu_F₁ s hsF₁, h_inner_proj s hsF₁ _ hdiff_in_V₁]
        have hnn_sum : 0 ≤ ∑ s ∈ S.filter (· ∈ F₁), w s * ⟪s - z₀, u⟫ :=
          Finset.sum_nonneg fun s hs ↦
            mul_nonneg (hw_nn s hs) (hS s (Finset.mem_filter.mp hs).1)
        rw [← hsum_inner] at hnn_sum
        exact nonneg_of_mul_nonneg_right hnn_sum ht
      · by_cases hsF₁ : s ∈ F₁
        · rw [hu_F₁ s hsF₁]
          exact hK _ (hproj_mem s hsF₁)
        · have hnorm_rem : ‖v - U_F.starProjection v‖ ≤ ‖v‖ := by
            rw [← U_F.starProjection_orthogonal_val]
            exact U_Fᗮ.norm_starProjection_apply_le v
          have hinner_abs := abs_real_inner_le_norm (s - z₀) (v - U_F.starProjection v)
          have hlt := hr₂_spec s hs hsF₁
          have hmul1 := mul_le_mul_of_nonneg_left hnorm_rem (norm_nonneg (s - z₀))
          have hmul2 := mul_le_mul_of_nonneg_left hvr₂.le (norm_nonneg (s - z₀))
          have hneg := neg_le_abs ⟪s - z₀, v - U_F.starProjection v⟫
          rw [show u = (y₀ - z₀) + (v - U_F.starProjection v) from hdiff_eq, inner_add_right]
          linarith
    rw [mem_activeRegion_iff_faceOrthProj]
    exact ⟨fun h ↦ ⟨hproj_iff.mp h.2.1, hcone_iff.mp h.2.2⟩,
      fun h ↦ ⟨hvP, hproj_iff.mpr h.1, hcone_iff.mpr h.2⟩⟩

end LocalMoreauCone

section MoreauConePartition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma moreau_nearestPointProj_face_exists {P : Set E} (hP : Convex.IsPolytope P)
    {y₀ z₀ : E} (hy₀ : y₀ ∈ interior P) (hz₀ : z₀ ∈ normalBases P y₀)
    {p₁ : E} (hp₁ : p₁ ∈ (vectorSpan ℝ (Convex.supportFaceSet P (z₀ - y₀)) ⊓
      (vectorSpan ℝ (Convex.minimalFace P z₀))ᗮ : Submodule ℝ E)) :
    let F₀ := Convex.minimalFace P z₀
    let F₁ := Convex.supportFaceSet P (z₀ - y₀)
    let U₀ := vectorSpan ℝ F₀
    let U₁ := vectorSpan ℝ F₁
    let V₁ := U₁ ⊓ U₀ᗮ
    let K₁ := localTangentCone P y₀ z₀
    let q := Metric.nearestPointProj K₁ p₁
    ∃ F ∈ properFaces P, F₀ ⊆ F ∧ F ⊆ F₁ ∧
      (vectorSpan ℝ F ⊓ U₀ᗮ).starProjection p₁ = q ∧
      q ∈ K₁ ∧
      (∀ k ∈ K₁, ⟪k, p₁ - (vectorSpan ℝ F ⊓ U₀ᗮ).starProjection p₁⟫ ≤ 0) ∧
      ∀ G, Convex.IsFace P G → F₀ ⊆ G → G ⊆ F₁ →
        (vectorSpan ℝ G ⊓ U₀ᗮ).starProjection p₁ ∈ K₁ →
        (∀ k ∈ K₁, ⟪k, p₁ - (vectorSpan ℝ G ⊓ U₀ᗮ).starProjection p₁⟫ ≤ 0) →
        F ⊆ G ∧ (G ≠ F → p₁ ∈ vectorSpan ℝ F ⊓ U₀ᗮ ⊔ (V₁ ⊓ (vectorSpan ℝ G ⊓ U₀ᗮ)ᗮ)) := by
  dsimp only
  obtain ⟨hz₀P, hF₀, hF₁, hF₀F₁, hcone₁, -⟩ :=
    minimalFace_and_supportFaceSet_of_normalBase hP hy₀ hz₀
  obtain ⟨h0K, hKne, hKconv, hKclosed, hKV₁, hKsmul, hproj_mem, -⟩ :=
    localTangentCone_props hP hy₀ hz₀
  let F₀ := Convex.minimalFace P z₀
  let F₁ := Convex.supportFaceSet P (z₀ - y₀)
  let U₀ := vectorSpan ℝ F₀
  let V₁ := vectorSpan ℝ F₁ ⊓ U₀ᗮ
  let K₁ := localTangentCone P y₀ z₀
  let q := Metric.nearestPointProj K₁ p₁
  have hF₁face : Convex.IsFace P F₁ := (mem_properFaces_iff.mp hF₁).1
  have hF₁neP : F₁ ≠ P := (mem_properFaces_iff.mp hF₁).2.2
  have hunp : p₁ ∈ Metric.unpSet K₁ := by
    rw [Metric.unpSet_eq_univ_of_isClosed_convex hKne hKclosed hKconv]
    exact mem_univ p₁
  have hq_mp : q ∈ Metric.metricProjSet K₁ p₁ :=
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hunp
  obtain ⟨hqK, hq_le⟩ := (Metric.mem_metricProjSet_iff_inner_le_zero hKconv).mp hq_mp
  have hq_orth : ⟪p₁ - q, q⟫ = 0 := by
    have h0 := hq_le 0 h0K
    have h2 : ⟪p₁ - q, q⟫ ≤ 0 := by
      have h2' := hq_le (2 • q) (hKsmul 2 (by norm_num) q hqK)
      rwa [two_smul, add_sub_cancel_right] at h2'
    rw [zero_sub, inner_neg_right] at h0
    linarith
  have hq_cone : ∀ k ∈ K₁, ⟪k, p₁ - q⟫ ≤ 0 := fun k hk ↦ by
    have hk' := hq_le k hk
    rw [inner_sub_right, hq_orth, sub_zero] at hk'
    rwa [real_inner_comm]
  obtain ⟨hqV₁, t₀, ht₀_pos, hzt₀_F₁⟩ := hqK
  have hqK_mem : q ∈ K₁ := ⟨hqV₁, t₀, ht₀_pos, hzt₀_F₁⟩
  let t : ℝ := t₀ / 2
  have ht_pos : 0 < t := half_pos ht₀_pos
  have hzt_mid : z₀ + t • q = ((1 / 2 : ℝ) • z₀ + (1 / 2 : ℝ) • (z₀ + t₀ • q)) := by
    rw [show t = (1 / 2 : ℝ) * t₀ by dsimp [t]; ring]
    simp only [smul_add, smul_smul]
    module
  have hzt_F₁ : z₀ + t • q ∈ F₁ := by
    rw [hzt_mid]
    exact (hF₁face.convex hP.convex) (hF₀F₁ (Convex.mem_minimalFace P z₀)) hzt₀_F₁
      (by norm_num) (by norm_num) (by norm_num)
  have hzt_P : z₀ + t • q ∈ P := hF₁face.subset hzt_F₁
  let F := Convex.minimalFace P (z₀ + t • q)
  have hF_face : Convex.IsFace P F := Convex.isFace_minimalFace hP hzt_P
  have hF_sub_F₁ : F ⊆ F₁ := Convex.minimalFace_subset hF₁face hzt_F₁
  have hz₀_F : z₀ ∈ F := by
    have hmem : (1 - (1 / 2 : ℝ)) • z₀ + (1 / 2 : ℝ) • (z₀ + t₀ • q) ∈ F := by
      rw [show (1 - (1 / 2 : ℝ)) = (1 / 2 : ℝ) by norm_num, ← hzt_mid]
      exact Convex.mem_minimalFace P (z₀ + t • q)
    exact hF_face.mem_left_of_open_combo hz₀P (hF₁face.subset hzt₀_F₁)
      (by norm_num : (1 / 2 : ℝ) ∈ Ioo 0 1) hmem
  have hF₀_sub_F : F₀ ⊆ F := Convex.minimalFace_subset hF_face hz₀_F
  have hF_mem : F ∈ properFaces P :=
    mem_properFaces_iff.mpr ⟨hF_face, Convex.minimalFace_nonempty P _,
      fun hFP ↦ hF₁neP (Subset.antisymm hF₁face.subset (hFP ▸ hF_sub_F₁))⟩
  have hzt_ri : z₀ + t • q ∈ intrinsicInterior ℝ F :=
    Convex.mem_intrinsicInterior_minimalFace hP hzt_P
  have hq_VF : q ∈ (vectorSpan ℝ F ⊓ U₀ᗮ : Submodule ℝ E) := by
    refine Submodule.mem_inf.mpr ⟨?_, (Submodule.mem_inf.mp hqV₁).2⟩
    have h1 : (z₀ + t • q) - z₀ ∈ vectorSpan ℝ F :=
      vsub_mem_vectorSpan ℝ (Convex.mem_minimalFace P (z₀ + t • q)) hz₀_F
    rw [add_sub_cancel_left] at h1
    simpa [inv_smul_smul₀ ht_pos.ne'] using (vectorSpan ℝ F).smul_mem t⁻¹ h1
  have hpq_orth : p₁ - q ∈ (vectorSpan ℝ F ⊓ U₀ᗮ)ᗮ := by
    intro x hx
    have hxp : ∀ y ∈ F, ⟪y - z₀, p₁ - q⟫ = 0 := fun y hy ↦ by
      have hyv : (z₀ + t • q) - y ∈ (affineSpan ℝ F).direction := by
        rw [direction_affineSpan]
        exact vsub_mem_vectorSpan ℝ (Convex.mem_minimalFace P (z₀ + t • q)) hy
      obtain ⟨ε, hε_mem, hε_pos⟩ :=
        (((TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hzt_ri hyv).filter_mono
          nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
      replace hε_pos : 0 < ε := mem_Ioi.mp hε_pos
      have hε_F₁ : (z₀ + t • q) + ε • ((z₀ + t • q) - y) ∈ F₁ := hF_sub_F₁ hε_mem
      have h1_le : ⟪V₁.starProjection (y - z₀), p₁ - q⟫ ≤ 0 :=
        hq_cone _ (hproj_mem y (hF_sub_F₁ hy))
      have h2_le :
          ⟪V₁.starProjection (((z₀ + t • q) + ε • ((z₀ + t • q) - y)) - z₀), p₁ - q⟫ ≤ 0 :=
        hq_cone _ (hproj_mem _ hε_F₁)
      have hpq_V₁ : p₁ - q ∈ V₁ := V₁.sub_mem hp₁ hqV₁
      have h_proj_id (w : E) (hw : w ∈ vectorSpan ℝ F₁) :
          ⟪V₁.starProjection w, p₁ - q⟫ = ⟪w, p₁ - q⟫ := by
        have hw_dec : w = U₀.starProjection w + V₁.starProjection w := by
          rw [starProjection_inf_orth_eq_sub (vectorSpan_mono ℝ hF₀F₁),
            Submodule.starProjection_eq_self_iff.mpr hw]
          abel
        have h0 : ⟪U₀.starProjection w, p₁ - q⟫ = 0 :=
          (Submodule.mem_orthogonal U₀ _).mp (Submodule.mem_inf.mp hpq_V₁).2 _
            (U₀.starProjection_apply_mem _)
        nth_rw 2 [hw_dec]
        rw [inner_add_left, h0, zero_add]
      have h1' : ⟪y - z₀, p₁ - q⟫ ≤ 0 := by
        have hid := h_proj_id (y - z₀)
          (vsub_mem_vectorSpan ℝ (hF_sub_F₁ hy) (hF₀F₁ (Convex.mem_minimalFace P z₀)))
        linarith
      have h2' : ⟪((z₀ + t • q) + ε • ((z₀ + t • q) - y)) - z₀, p₁ - q⟫ ≤ 0 := by
        have hid := h_proj_id (((z₀ + t • q) + ε • ((z₀ + t • q) - y)) - z₀)
          (vsub_mem_vectorSpan ℝ hε_F₁ (hF₀F₁ (Convex.mem_minimalFace P z₀)))
        linarith
      have h_eq : ((z₀ + t • q) + ε • ((z₀ + t • q) - y)) - z₀ =
          ((1 + ε) * t) • q - ε • (y - z₀) := by
        simp only [smul_sub, smul_add, smul_smul]; module
      rw [h_eq, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
        show ⟪q, p₁ - q⟫ = 0 from by rw [real_inner_comm]; exact hq_orth,
        mul_zero, zero_sub] at h2'
      nlinarith
    have hx_UF : x ∈ vectorSpan ℝ F := (Submodule.mem_inf.mp hx).1
    rw [vectorSpan_def] at hx_UF
    refine Submodule.span_induction (p := fun w _ ↦ ⟪w, p₁ - q⟫ = 0) ?_ (inner_zero_left _)
      (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hx_UF
    rintro _ ⟨a, ha, b, hb, rfl⟩
    dsimp only
    rw [vsub_eq_sub, show a - b = (a - z₀) - (b - z₀) by abel, inner_sub_left, hxp a ha,
      hxp b hb, sub_zero]
  have hVF_proj : (vectorSpan ℝ F ⊓ U₀ᗮ).starProjection p₁ = q :=
    Submodule.eq_starProjection_of_mem_orthogonal hq_VF hpq_orth
  refine ⟨F, hF_mem, hF₀_sub_F, hF_sub_F₁, hVF_proj, hqK_mem, ?_, ?_⟩
  · intro k hk
    rw [hVF_proj]
    exact hq_cone k hk
  · intro G hG hF₀G _ hqG_mem hqG_cone
    let V_G := vectorSpan ℝ G ⊓ U₀ᗮ
    let q' := V_G.starProjection p₁
    have hq'_orth : ⟪p₁ - q', q'⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal V_G _).mp (V_G.sub_starProjection_mem_orthogonal p₁) q'
        (V_G.starProjection_apply_mem p₁)
    have hq'_proj : q' ∈ Metric.metricProjSet K₁ p₁ := by
      rw [Metric.mem_metricProjSet_iff_inner_le_zero hKconv]
      refine ⟨hqG_mem, fun k hk ↦ ?_⟩
      rw [inner_sub_right, hq'_orth, sub_zero, real_inner_comm]
      exact hqG_cone k hk
    have hq'_eq : q' = q := Metric.eq_nearestPointProj_of_mem_unpSet hunp hq'_proj
    have hz₀G : z₀ ∈ G := hF₀G (Convex.mem_minimalFace P z₀)
    have hq_in_G : q ∈ vectorSpan ℝ G := by
      have hmem : q ∈ V_G := hq'_eq ▸ V_G.starProjection_apply_mem p₁
      exact (Submodule.mem_inf.mp hmem).1
    have hzt_in_G : z₀ + t • q ∈ G := by
      rw [face_eq_inter_affineSpan' hP.convex hG ⟨z₀, hz₀G⟩]
      refine ⟨hzt_P, ?_⟩
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ G ▸ (vectorSpan ℝ G).smul_mem t hq_in_G)
        (subset_affineSpan ℝ G hz₀G)
    have hFG : F ⊆ G := Convex.minimalFace_subset hG hzt_in_G
    refine ⟨hFG, fun _ ↦ ?_⟩
    have hpq'_mem : p₁ - q ∈ V₁ ⊓ V_Gᗮ := by
      refine Submodule.mem_inf.mpr ⟨V₁.sub_mem hp₁ hqV₁, ?_⟩
      rw [← hq'_eq]
      exact V_G.sub_starProjection_mem_orthogonal p₁
    rw [show p₁ = q + (p₁ - q) by abel]
    exact Submodule.add_mem_sup hq_VF hpq'_mem

private lemma finrank_strict_subspace_of_face_ssubset
    {P F G : Set E} (hP : Convex.IsPolytope P)
    {F₀ F₁ : Set E} (hF₀ne : F₀.Nonempty)
    (hF₀F : F₀ ⊆ F) (hFG : F ⊂ G) (hGF₁ : G ⊆ F₁)
    (hFface : Convex.IsFace P F) (hGface : Convex.IsFace P G) :
    vectorSpan ℝ F₀ ⊔ (vectorSpan ℝ F ⊓ (vectorSpan ℝ F₀)ᗮ) ⊔
      ((vectorSpan ℝ F₁ ⊓ (vectorSpan ℝ F₀)ᗮ) ⊓ (vectorSpan ℝ G ⊓ (vectorSpan ℝ F₀)ᗮ)ᗮ) ⊔
      (vectorSpan ℝ F₁)ᗮ ≠ ⊤ := by
  let U₀ := vectorSpan ℝ F₀
  let U_F := vectorSpan ℝ F
  let U_G := vectorSpan ℝ G
  let U₁ := vectorSpan ℝ F₁
  let V_F := U_F ⊓ U₀ᗮ
  let V_G := U_G ⊓ U₀ᗮ
  let V₁ := U₁ ⊓ U₀ᗮ
  have hdim_sup_le : ∀ A B : Submodule ℝ E, Module.finrank ℝ ↥(A ⊔ B) ≤
      Module.finrank ℝ ↥A + Module.finrank ℝ ↥B := fun A B ↦ by
    have := Submodule.finrank_sup_add_finrank_inf_eq A B
    omega
  have h_orth_sum : ∀ {A B : Submodule ℝ E}, A ≤ B →
      Module.finrank ℝ ↥A + Module.finrank ℝ ↥(B ⊓ Aᗮ) = Module.finrank ℝ ↥B := by
    intro A B hAB
    have hsup : A ⊔ (B ⊓ Aᗮ) = B := by
      refine le_antisymm (sup_le hAB inf_le_left) fun v hv ↦ ?_
      have hv_eq := A.starProjection_add_starProjection_orthogonal v
      rw [← hv_eq]
      refine Submodule.add_mem_sup (A.starProjection_apply_mem v) (Submodule.mem_inf.mpr ⟨?_, ?_⟩)
      · rw [A.starProjection_orthogonal_val]
        exact B.sub_mem hv (hAB (A.starProjection_apply_mem v))
      · exact Aᗮ.starProjection_apply_mem v
    have hinf : A ⊓ (B ⊓ Aᗮ) = ⊥ := by
      rw [eq_bot_iff]; intro v ⟨hvA, hvB⟩; rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal A v).mp
        (Submodule.mem_inf.mp hvB).2 v hvA)
    have hd := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ Aᗮ)
    rw [hsup, hinf, finrank_bot, add_zero] at hd
    exact hd.symm
  have hFne : F.Nonempty := hF₀ne.mono hF₀F
  have hFG_face : Convex.IsFace G F := hFface.mono hGface.subset hFG.subset
  have hdim_FG : Module.finrank ℝ ↥U_F < Module.finrank ℝ ↥U_G := by
    simpa [Convex.affineDim_def, U_F, U_G] using
      Convex.affineDim_lt_of_isFace_ne (hGface.convex hP.convex) hFG_face hFne hFG.ne
  have hsum_F := h_orth_sum (vectorSpan_mono ℝ hF₀F)
  have hsum_G := h_orth_sum (vectorSpan_mono ℝ (hF₀F.trans hFG.subset))
  have hsum_U₁ := h_orth_sum (vectorSpan_mono ℝ (hF₀F.trans (hFG.subset.trans hGF₁)))
  have hVG_V₁ : V_G ≤ V₁ := inf_le_inf_right U₀ᗮ (vectorSpan_mono ℝ hGF₁)
  have hsum_V₁ := h_orth_sum hVG_V₁
  have h_top_orth := Submodule.finrank_add_finrank_orthogonal U₁
  have hle1 := hdim_sup_le (U₀ ⊔ V_F ⊔ (V₁ ⊓ V_Gᗮ)) U₁ᗮ
  have hle2 := hdim_sup_le (U₀ ⊔ V_F) (V₁ ⊓ V_Gᗮ)
  have hle3 := hdim_sup_le U₀ V_F
  dsimp only [V_F, V_G, V₁, U₀, U_F, U_G, U₁] at *
  have hVF_lt : Module.finrank ℝ ↥(vectorSpan ℝ F ⊓ (vectorSpan ℝ F₀)ᗮ) <
      Module.finrank ℝ ↥(vectorSpan ℝ G ⊓ (vectorSpan ℝ F₀)ᗮ) := by
    omega
  have hlt_E : Module.finrank ℝ ↥(vectorSpan ℝ F₀ ⊔ (vectorSpan ℝ F ⊓ (vectorSpan ℝ F₀)ᗮ) ⊔
      ((vectorSpan ℝ F₁ ⊓ (vectorSpan ℝ F₀)ᗮ) ⊓ (vectorSpan ℝ G ⊓ (vectorSpan ℝ F₀)ᗮ)ᗮ) ⊔
      (vectorSpan ℝ F₁)ᗮ) < Module.finrank ℝ E := by
    omega
  intro htop
  rw [htop, finrank_top] at hlt_E
  exact lt_irrefl _ hlt_E

end MoreauConePartition

section BallAverageAndAttainment

variable {n : ℕ}

private lemma measurableSet_activeRegion {P F : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) (hF : Convex.IsFace P F) :
    MeasurableSet (activeRegion P F) := by
  rw [activeRegion_eq_activeRegionHull_inter_interior]
  exact (isClosed_activeRegionHull P (hF.isCompact hP.isCompact)).measurableSet.inter
    isOpen_interior.measurableSet

private lemma ae_notMem_bifurcationSet {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) : ∀ᵐ x ∂volume, x ∉ bifurcationSet P := by
  rw [ae_iff]
  simp only [not_not, Set.ofPred_mem_eq]
  exact measure_bifurcationSet_eq_zero hP

private lemma measure_biUnion_finset_of_aedisjoint {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (t : Finset ι) (s : ι → Set α)
    (hs : ∀ i ∈ t, MeasurableSet (s i))
    (hd : (t : Set ι).Pairwise fun i j ↦ AEDisjoint μ (s i) (s j)) :
    μ (⋃ i ∈ t, s i) = ∑ i ∈ t, μ (s i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hdisj : AEDisjoint μ (s a) (⋃ i ∈ t, s i) := by
      change μ (s a ∩ ⋃ i ∈ t, s i) = 0
      rw [Set.inter_iUnion₂]
      exact (measure_biUnion_null_iff t.countable_toSet).mpr fun i hi ↦
        hd (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    have hm_t : MeasurableSet (⋃ i ∈ t, s i) :=
      Finset.measurableSet_biUnion t fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    rw [measure_union₀ hm_t.nullMeasurableSet hdisj, ih
      (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))
      (hd.mono (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

private lemma normalCount_eq_sum_indicator
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior P \ bifurcationSet P) :
    (normalCount P x : ℝ) =
      ∑ F ∈ (finite_properFaces hP).toFinset, (activeRegion P F).indicator (fun _ ↦ (1 : ℝ)) x := by
  classical
  rw [normalCount_eq_ncard_active_properFaces hP hx]
  have hset : {F ∈ properFaces P | x ∈ activeRegion P F} =
      (((finite_properFaces hP).toFinset.filter (fun F ↦ x ∈ activeRegion P F) :
        Finset (Set (EuclideanSpace ℝ (Fin n)))) : Set (Set (EuclideanSpace ℝ (Fin n)))) := by
    ext F; simp [(finite_properFaces hP).mem_toFinset]
  rw [hset, Set.ncard_coe_finset]
  simp only [Set.indicator_apply, Finset.sum_boole]

private lemma measure_sum_interval_eq_ball
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ z₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior P) (hz₀ : z₀ ∈ normalBases P y₀) :
    ∃ r_z > 0, Metric.ball y₀ r_z ⊆ interior P ∧ ∀ r ∈ Ioo (0 : ℝ) r_z,
      ∑ F ∈ ((finite_properFaces hP).subset (t := {F ∈ properFaces P |
          Convex.minimalFace P z₀ ⊆ F ∧ F ⊆ Convex.supportFaceSet P (z₀ - y₀)})
          (fun ⦃_⦄ h ↦ h.1)).toFinset,
        volume (activeRegion P F ∩ Metric.ball y₀ r) = volume (Metric.ball y₀ r) := by
  classical
  obtain ⟨hz₀P, hF₀, hF₁, hF₀F₁, -, -⟩ :=
    minimalFace_and_supportFaceSet_of_normalBase hP hy₀ hz₀
  obtain ⟨-, -, -, -, -, -, -, r_z, hr_z, hball_z, hlocal⟩ :=
    localTangentCone_props hP hy₀ hz₀
  let F₀ := Convex.minimalFace P z₀
  let F₁ := Convex.supportFaceSet P (z₀ - y₀)
  have hF₀ne : F₀.Nonempty := Convex.minimalFace_nonempty P z₀
  let U₀ := vectorSpan ℝ F₀
  let U₁ := vectorSpan ℝ F₁
  let V₁ := U₁ ⊓ U₀ᗮ
  let K₁ := localTangentCone P y₀ z₀
  let I : Finset (Set (EuclideanSpace ℝ (Fin n))) :=
    (finite_properFaces hP).toFinset.filter (fun F ↦ F₀ ⊆ F ∧ F ⊆ F₁)
  refine ⟨r_z, hr_z, hball_z, fun r hr ↦ ?_⟩
  let R (F : Set (EuclideanSpace ℝ (Fin n))) := (vectorSpan ℝ F ⊔ U₁ᗮ).reflection
  let A' (F : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
    {v ∈ Metric.ball 0 r | y₀ + R F v ∈ activeRegion P F}
  have hA'_meas : ∀ F ∈ I, MeasurableSet (A' F) := fun F hF ↦ by
    have hFprop := (finite_properFaces hP).mem_toFinset.mp (Finset.mem_filter.mp hF).1
    have hFface := (mem_properFaces_iff.mp hFprop).1
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin n) ↦ y₀ + R F v) :=
      continuous_const.add (R F).continuous
    have hm_ar : MeasurableSet (activeRegion P F) := measurableSet_activeRegion hP hFface
    exact measurableSet_ball.inter (hm_ar.preimage hcont.measurable)
  have hA'_vol : ∀ F ∈ I, volume (A' F) = volume (activeRegion P F ∩ Metric.ball y₀ r) := by
    intro F hF
    have hFprop := (finite_properFaces hP).mem_toFinset.mp (Finset.mem_filter.mp hF).1
    have hFface := (mem_properFaces_iff.mp hFprop).1
    have hpre : A' F = (fun v ↦ y₀ + R F v) ⁻¹' (activeRegion P F ∩ Metric.ball y₀ r) := by
      ext v
      simp only [A', Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Metric.mem_ball,
        dist_eq_norm, sub_zero, add_sub_cancel_left, (R F).norm_map]
      tauto
    rw [hpre, show (fun v ↦ y₀ + R F v) ⁻¹' (activeRegion P F ∩ Metric.ball y₀ r) =
        R F ⁻¹' ((y₀ + ·) ⁻¹' (activeRegion P F ∩ Metric.ball y₀ r)) from rfl]
    have hm_set : MeasurableSet (activeRegion P F ∩ Metric.ball y₀ r) :=
      (measurableSet_activeRegion hP hFface).inter measurableSet_ball
    have hm_add : MeasurableSet ((y₀ + ·) ⁻¹' (activeRegion P F ∩ Metric.ball y₀ r)) :=
      hm_set.preimage (continuous_const_add y₀).measurable
    rw [(R F).measurePreserving.measure_preimage hm_add.nullMeasurableSet,
      measure_preimage_add volume y₀]
  have hcov : (⋃ F ∈ I, A' F) = Metric.ball 0 r := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ v hv ↦ hv.1) fun v hv ↦ ?_
    have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv
    have hv_rz : ‖v‖ < r_z := hv_norm.trans hr.2
    obtain ⟨F, hFprop, hF₀F, hFF₁, hVF_proj, hqK, hq_cone, -⟩ :=
      moreau_nearestPointProj_face_exists hP hy₀ hz₀ (V₁.starProjection_apply_mem v)
    have hFI : F ∈ I :=
      Finset.mem_filter.mpr ⟨(finite_properFaces hP).mem_toFinset.mpr hFprop, hF₀F, hFF₁⟩
    have hFface : Convex.IsFace P F := (mem_properFaces_iff.mp hFprop).1
    have hR := reflection_activeSubspace_proj (vectorSpan_mono ℝ hF₀F) (vectorSpan_mono ℝ hFF₁) v
    have hRnorm : ‖R F v‖ < r_z := by rwa [(R F).norm_map]
    have hmem_ar : y₀ + R F v ∈ activeRegion P F := by
      rw [hlocal F hFface hF₀F hFF₁ (R F v) hRnorm]
      refine ⟨?_, fun k hk ↦ ?_⟩
      · rw [hR.2.2.1]; exact hVF_proj ▸ hqK
      · rw [hR.2.2.2, inner_neg_right, neg_nonneg]
        exact hq_cone k hk
    exact mem_iUnion₂.mpr ⟨F, hFI, hv, hmem_ar⟩
  let N : Set (EuclideanSpace ℝ (Fin n)) :=
    ⋃ F' ∈ I, ⋃ F ∈ I, ⋃ (_ : F' ⊂ F),
      ((U₀ ⊔ (vectorSpan ℝ F' ⊓ U₀ᗮ) ⊔ (V₁ ⊓ (vectorSpan ℝ F ⊓ U₀ᗮ)ᗮ) ⊔ U₁ᗮ :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)))
  have hN_null : volume N = 0 := by
    refine (measure_biUnion_null_iff I.countable_toSet).mpr fun F' hF' ↦ ?_
    refine (measure_biUnion_null_iff I.countable_toSet).mpr fun F hF ↦ ?_
    refine measure_iUnion_null fun hF'F ↦ ?_
    have hF'prop := (finite_properFaces hP).mem_toFinset.mp (Finset.mem_filter.mp hF').1
    have hFprop := (finite_properFaces hP).mem_toFinset.mp (Finset.mem_filter.mp hF).1
    have hne_top := finrank_strict_subspace_of_face_ssubset hP hF₀ne
      (Finset.mem_filter.mp hF').2.1 hF'F (Finset.mem_filter.mp hF).2.2
      (mem_properFaces_iff.mp hF'prop).1 (mem_properFaces_iff.mp hFprop).1
    exact Measure.addHaar_submodule volume _ hne_top
  have hdisj : (I : Set (Set (EuclideanSpace ℝ (Fin n)))).Pairwise
      fun F₁' F₂' ↦ AEDisjoint volume (A' F₁') (A' F₂') := by
    intro F₁' hF₁' F₂' hF₂' hne
    have hsub : A' F₁' ∩ A' F₂' ⊆ N := by
      rintro v ⟨⟨hv1, hmem1⟩, ⟨-, hmem2⟩⟩
      have hv_norm : ‖v‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hv1
      have hv_rz : ‖v‖ < r_z := hv_norm.trans hr.2
      let p₁ := V₁.starProjection v
      obtain ⟨F_q, hFq_prop, hF₀Fq, hFqF₁, _, _, _, huniq⟩ :=
        moreau_nearestPointProj_face_exists hP hy₀ hz₀ (V₁.starProjection_apply_mem v)
      have hFqI : F_q ∈ I :=
        Finset.mem_filter.mpr ⟨(finite_properFaces hP).mem_toFinset.mpr hFq_prop, hF₀Fq, hFqF₁⟩
      have h_in_N_of_ne : ∀ G ∈ I, y₀ + R G v ∈ activeRegion P G → G ≠ F_q → v ∈ N := by
        intro G hGI hGmem hGne
        have hG₀ := (Finset.mem_filter.mp hGI).2.1
        have hG₁ := (Finset.mem_filter.mp hGI).2.2
        have hGface := (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp
          (Finset.mem_filter.mp hGI).1)).1
        have hR := reflection_activeSubspace_proj (vectorSpan_mono ℝ hG₀)
          (vectorSpan_mono ℝ hG₁) v
        have hRnorm : ‖R G v‖ < r_z := by rwa [(R G).norm_map]
        obtain ⟨hGK₁, hGcone⟩ := (hlocal G hGface hG₀ hG₁ (R G v) hRnorm).mp hGmem
        rw [hR.2.2.1] at hGK₁
        rw [hR.2.2.2] at hGcone
        have hGcone' : ∀ k ∈ K₁, ⟪k, p₁ - (vectorSpan ℝ G ⊓ U₀ᗮ).starProjection p₁⟫ ≤ 0 := by
          intro k hk
          have := hGcone k hk
          rwa [inner_neg_right, neg_nonneg] at this
        obtain ⟨hFq_G, hp₁_mem⟩ := huniq G hGface hG₀ hG₁ hGK₁ hGcone'
        have hss : F_q ⊂ G := hFq_G.ssubset_of_ne (Ne.symm hGne)
        have hv_eq : v = U₀.starProjection v + p₁ + U₁ᗮ.starProjection v := by
          have h1 := U₁.starProjection_add_starProjection_orthogonal v
          have h2 : p₁ = U₁.starProjection v - U₀.starProjection v :=
            starProjection_inf_orth_eq_sub (vectorSpan_mono ℝ hF₀F₁) v
          rw [h2]
          nth_rw 1 [← h1]
          abel
        have hv_sub : v ∈ U₀ ⊔ (vectorSpan ℝ F_q ⊓ U₀ᗮ) ⊔
            (V₁ ⊓ (vectorSpan ℝ G ⊓ U₀ᗮ)ᗮ) ⊔ U₁ᗮ := by
          rw [hv_eq]
          refine Submodule.add_mem_sup ?_ (U₁ᗮ.starProjection_apply_mem v)
          have hp₁_sub : p₁ ∈ (vectorSpan ℝ F_q ⊓ U₀ᗮ) ⊔ (V₁ ⊓ (vectorSpan ℝ G ⊓ U₀ᗮ)ᗮ) :=
            hp₁_mem hGne
          rw [Submodule.mem_sup] at hp₁_sub
          obtain ⟨a, ha, b, hb, hab⟩ := hp₁_sub
          rw [← hab, ← add_assoc]
          exact Submodule.add_mem_sup
            (Submodule.add_mem_sup (U₀.starProjection_apply_mem v) ha) hb
        exact mem_iUnion₂.mpr ⟨F_q, hFqI, mem_iUnion₂.mpr ⟨G, hGI, mem_iUnion.mpr ⟨hss, hv_sub⟩⟩⟩
      by_cases h1 : F₁' = F_q
      · have h2 : F₂' ≠ F_q := fun h2eq ↦ hne (h1.trans h2eq.symm)
        exact h_in_N_of_ne F₂' hF₂' hmem2 h2
      · exact h_in_N_of_ne F₁' hF₁' hmem1 h1
    change volume (A' F₁' ∩ A' F₂') = 0
    exact measure_mono_null hsub hN_null
  have hsum_A' := measure_biUnion_finset_of_aedisjoint volume I A' hA'_meas hdisj
  rw [hcov] at hsum_A'
  rw [Measure.addHaar_ball_center volume y₀ r, hsum_A']
  have hI_eq : I = ((finite_properFaces hP).subset (t := {F ∈ properFaces P |
      Convex.minimalFace P z₀ ⊆ F ∧ F ⊆ Convex.supportFaceSet P (z₀ - y₀)})
      (fun ⦃_⦄ h ↦ h.1)).toFinset := by
    ext F
    simp [I, Finset.mem_filter, Set.Finite.mem_toFinset, F₀, F₁]
  rw [← hI_eq]
  exact Finset.sum_congr rfl fun F hF ↦ (hA'_vol F hF).symm

private lemma exists_forall_setIntegral_ball_normalCount
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior P) :
    ∃ r₀ > 0, ∀ r ∈ Ioo (0 : ℝ) r₀,
      Metric.ball y₀ r ⊆ interior P ∧
      ∫ x in Metric.ball y₀ r, (normalCount P x : ℝ) =
        (normalCount P y₀ : ℝ) * (volume (Metric.ball y₀ r)).toReal := by
  classical
  let Pf := (finite_properFaces hP).toFinset
  let B₀ := (finite_normalBases hP hy₀).toFinset
  have hrP_ex : ∃ rP : ℝ, 0 < rP ∧ Metric.ball y₀ rP ⊆ interior P :=
    Metric.isOpen_iff.mp isOpen_interior y₀ hy₀
  obtain ⟨rP, hrP, hballP⟩ := hrP_ex
  let Pf_out := Pf.filter (fun F ↦ y₀ ∉ activeRegion P F)
  have hr_out_ex : ∀ F ∈ Pf_out, ∃ rF : ℝ, 0 < rF ∧
      activeRegion P F ∩ Metric.ball y₀ rF = ∅ := fun F hF ↦ by
    have hFprop := (finite_properFaces hP).mem_toFinset.mp (Finset.mem_filter.mp hF).1
    have hFface := (mem_properFaces_iff.mp hFprop).1
    have hynot : y₀ ∉ activeRegionHull P F := fun h ↦ (Finset.mem_filter.mp hF).2 <| by
      rw [activeRegion_eq_activeRegionHull_inter_interior]; exact ⟨h, hy₀⟩
    have hcl := isClosed_activeRegionHull P (hFface.isCompact hP.isCompact)
    obtain ⟨rF, hrF, hball⟩ := Metric.isOpen_iff.mp hcl.isOpen_compl y₀ hynot
    refine ⟨rF, hrF, ?_⟩
    rw [eq_empty_iff_forall_notMem]
    rintro x ⟨hxar, hxball⟩
    rw [activeRegion_eq_activeRegionHull_inter_interior] at hxar
    exact hball hxball hxar.1
  choose r_out hr_out_pos hr_out_disj using hr_out_ex
  have hr_z_ex : ∀ z₀ ∈ B₀, ∃ r_z : ℝ, 0 < r_z ∧ Metric.ball y₀ r_z ⊆ interior P ∧
      ∀ r ∈ Ioo (0 : ℝ) r_z,
        ∑ F ∈ ((finite_properFaces hP).subset (t := {F ∈ properFaces P |
            Convex.minimalFace P z₀ ⊆ F ∧ F ⊆ Convex.supportFaceSet P (z₀ - y₀)})
            (fun ⦃_⦄ h ↦ h.1)).toFinset,
          volume (activeRegion P F ∩ Metric.ball y₀ r) = volume (Metric.ball y₀ r) :=
    fun z₀ hz₀ ↦
      measure_sum_interval_eq_ball hP hy₀ ((finite_normalBases hP hy₀).mem_toFinset.mp hz₀)
  choose r_z hr_z_pos _ hr_z_eq using hr_z_ex
  obtain ⟨r₁, hr₁, hr₁_le⟩ := exists_pos_le_of_finset Pf_out
    (a := fun F ↦ if hF : F ∈ Pf_out then r_out F hF else 1)
    (fun F hF ↦ by simp [hF, hr_out_pos F hF])
  have hr₁_disj : ∀ F ∈ Pf_out, activeRegion P F ∩ Metric.ball y₀ r₁ = ∅ := fun F hF ↦ by
    have hle := hr₁_le F hF
    simp only [hF, ↓reduceDIte] at hle
    exact subset_empty_iff.mp ((inter_subset_inter_right _ (Metric.ball_subset_ball hle)).trans
      (hr_out_disj F hF).subset)
  obtain ⟨r₂, hr₂, hr₂_le⟩ := exists_pos_le_of_finset B₀
    (a := fun z ↦ if hz : z ∈ B₀ then r_z z hz else 1)
    (fun z hz ↦ by simp [hz, hr_z_pos z hz])
  have hr₂_eq : ∀ z₀ ∈ B₀, ∀ r ∈ Ioo (0 : ℝ) r₂,
      ∑ F ∈ ((finite_properFaces hP).subset (t := {F ∈ properFaces P |
          Convex.minimalFace P z₀ ⊆ F ∧ F ⊆ Convex.supportFaceSet P (z₀ - y₀)})
          (fun ⦃_⦄ h ↦ h.1)).toFinset,
        volume (activeRegion P F ∩ Metric.ball y₀ r) = volume (Metric.ball y₀ r) :=
    fun z₀ hz₀ r hr ↦ by
      have hle := hr₂_le z₀ hz₀
      simp only [hz₀, ↓reduceDIte] at hle
      exact hr_z_eq z₀ hz₀ r ⟨hr.1, hr.2.trans_le hle⟩
  let r₀ := min rP (min r₁ r₂)
  have hr₀ : 0 < r₀ := lt_min hrP (lt_min hr₁ hr₂)
  refine ⟨r₀, hr₀, fun r hr ↦ ?_⟩
  have hr_ball : Metric.ball y₀ r ⊆ interior P :=
    (Metric.ball_subset_ball (hr.2.le.trans (min_le_left _ _))).trans hballP
  refine ⟨hr_ball, ?_⟩
  have hball_lt : volume (Metric.ball y₀ r) < ⊤ := measure_ball_lt_top
  have hint_eq : ∫ x in Metric.ball y₀ r, (normalCount P x : ℝ) =
      ∫ x in Metric.ball y₀ r, ∑ F ∈ Pf, (activeRegion P F).indicator (fun _ ↦ (1 : ℝ)) x :=
    setIntegral_congr_ae measurableSet_ball (by
      filter_upwards [ae_notMem_bifurcationSet hP] with x hx hxball
      exact normalCount_eq_sum_indicator hP ⟨hr_ball hxball, hx⟩)
  have hF_int : ∀ F ∈ Pf, IntegrableOn ((activeRegion P F).indicator (fun _ ↦ (1 : ℝ)))
      (Metric.ball y₀ r) volume := fun F hF ↦ by
    have hFface := (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp hF)).1
    exact (integrableOn_const hball_lt.ne).indicator (measurableSet_activeRegion hP hFface)
  rw [hint_eq, integral_finsetSum Pf hF_int]
  have hterm : ∀ F ∈ Pf,
      ∫ x in Metric.ball y₀ r, (activeRegion P F).indicator (fun _ ↦ (1 : ℝ)) x =
        (volume (activeRegion P F ∩ Metric.ball y₀ r)).toReal := fun F hF ↦ by
    have hFface := (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp hF)).1
    rw [setIntegral_indicator (measurableSet_activeRegion hP hFface),
      setIntegral_one_eq_measureReal, Measure.real_def, inter_comm]
  rw [Finset.sum_congr rfl hterm]
  let Pf_act := Pf.filter (fun F ↦ y₀ ∈ activeRegion P F)
  have hsplit : ∑ F ∈ Pf, (volume (activeRegion P F ∩ Metric.ball y₀ r)).toReal =
      ∑ F ∈ Pf_act, (volume (activeRegion P F ∩ Metric.ball y₀ r)).toReal := by
    rw [← Finset.sum_filter_add_sum_filter_not Pf (fun F ↦ y₀ ∈ activeRegion P F)]
    have hzero : ∑ F ∈ Pf_out, (volume (activeRegion P F ∩ Metric.ball y₀ r)).toReal = 0 := by
      refine Finset.sum_eq_zero fun F hF ↦ ?_
      have hrle : r ≤ r₁ := hr.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hdisjF : activeRegion P F ∩ Metric.ball y₀ r = ∅ :=
        subset_empty_iff.mp ((inter_subset_inter_right _ (Metric.ball_subset_ball hrle)).trans
          (hr₁_disj F hF).subset)
      rw [hdisjF, measure_empty, ENNReal.toReal_zero]
    change ∑ F ∈ Pf_act, _ + ∑ F ∈ Pf_out, _ = _
    rw [hzero, add_zero]
  rw [hsplit]
  have hne_top : ∀ F ∈ Pf_act, volume (activeRegion P F ∩ Metric.ball y₀ r) ≠ ⊤ := fun F _ ↦
    ne_top_of_le_ne_top hball_lt.ne (measure_mono inter_subset_right)
  rw [← ENNReal.toReal_sum hne_top]
  have hmaps : ∀ F ∈ Pf_act, faceOrthProj F y₀ ∈ B₀ := fun F hF ↦ by
    have hFm := Finset.mem_filter.mp hF
    have hFprop := (finite_properFaces hP).mem_toFinset.mp hFm.1
    exact (finite_normalBases hP hy₀).mem_toFinset.mpr
      (faceOrthProj_mem_normalBases_of_active hP hFprop hFm.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ z₀ ∈ B₀,
      ∑ F ∈ Pf_act with faceOrthProj F y₀ = z₀, volume (activeRegion P F ∩ Metric.ball y₀ r) =
        volume (Metric.ball y₀ r) := fun z₀ hz₀ ↦ by
    have hset_eq : (Pf_act.filter (fun F ↦ faceOrthProj F y₀ = z₀)) =
        ((finite_properFaces hP).subset (t := {F ∈ properFaces P |
            Convex.minimalFace P z₀ ⊆ F ∧ F ⊆ Convex.supportFaceSet P (z₀ - y₀)})
            (fun ⦃_⦄ h ↦ h.1)).toFinset := by
      ext F
      simp only [Finset.mem_filter, Pf_act, Pf, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
      obtain ⟨-, -, -, -, -, hiff⟩ := minimalFace_and_supportFaceSet_of_normalBase hP hy₀
        ((finite_normalBases hP hy₀).mem_toFinset.mp hz₀)
      constructor
      · rintro ⟨⟨hF, hyF⟩, hproj⟩
        exact ⟨hF, (hiff F hF).mp ⟨hyF, hproj⟩⟩
      · rintro ⟨hF, hsub⟩
        have h' := (hiff F hF).mpr hsub
        exact ⟨⟨hF, h'.1⟩, h'.2⟩
    rw [hset_eq]
    exact hr₂_eq z₀ hz₀ r ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, normalCount_def,
    ← (finite_normalBases hP hy₀).coe_toFinset, Set.ncard_coe_finset]

/-- **Moreau spherical-ball average invariance**: for any convex polytope `P` in $\mathbb{R}^n$
and any `y₀ ∈ interior P`, there exists `r > 0` such that `Metric.ball y₀ r ⊆ interior P` and the
Lebesgue integral of `normalCount P` over `Metric.ball y₀ r` equals
`(normalCount P y₀ : ℝ) * (volume (Metric.ball y₀ r)).toReal`. -/
theorem setIntegral_ball_normalCount
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior P) :
    ∃ r > 0, Metric.ball y₀ r ⊆ interior P ∧
      ∫ x in Metric.ball y₀ r, (normalCount P x : ℝ) =
        (normalCount P y₀ : ℝ) * (volume (Metric.ball y₀ r)).toReal := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_forall_setIntegral_ball_normalCount hP hy₀
  exact ⟨r₀ / 2, half_pos hr₀, hball (r₀ / 2) ⟨half_pos hr₀, half_lt_self hr₀⟩⟩

private lemma integrableOn_normalCount_ball
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hsub : Metric.ball y₀ r ⊆ interior P) :
    IntegrableOn (fun x ↦ (normalCount P x : ℝ)) (Metric.ball y₀ r) volume := by
  let Pf := (finite_properFaces hP).toFinset
  have hg_int : IntegrableOn
      (fun x ↦ ∑ F ∈ Pf, (activeRegion P F).indicator (fun _ ↦ (1 : ℝ)) x)
      (Metric.ball y₀ r) volume := by
    refine integrable_finsetSum Pf fun F hF ↦ ?_
    have hFface := (mem_properFaces_iff.mp ((finite_properFaces hP).mem_toFinset.mp hF)).1
    exact (integrableOn_const measure_ball_lt_top.ne).indicator
      (measurableSet_activeRegion hP hFface)
  refine hg_int.congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_ball,
    ae_restrict_of_ae (ae_notMem_bifurcationSet hP)] with x hxball hxnbif
  exact (normalCount_eq_sum_indicator hP ⟨hsub hxball, hxnbif⟩).symm

private lemma exists_small_ball_avg_generic
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior P) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, r' ≤ r ∧ Metric.ball y₀ r' ⊆ interior P ∧
      0 < (volume (Metric.ball y₀ r')).toReal ∧
      ∫ x in Metric.ball y₀ r', (normalCount P x : ℝ) =
        (normalCount P y₀ : ℝ) * (volume (Metric.ball y₀ r')).toReal := by
  obtain ⟨r₀, hr₀, hball⟩ := exists_forall_setIntegral_ball_normalCount hP hy₀
  let r' := min r (r₀ / 2)
  have hr' : 0 < r' := lt_min hr (half_pos hr₀)
  obtain ⟨hr'_int, hint_eq⟩ := hball r' ⟨hr', (min_le_right _ _).trans_lt (half_lt_self hr₀)⟩
  have hvol_pos : 0 < (volume (Metric.ball y₀ r')).toReal :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨y₀, Metric.mem_ball_self hr'⟩).ne'
      measure_ball_lt_top.ne
  exact ⟨r', hr', min_le_left _ _, hr'_int, hvol_pos, hint_eq⟩

/-- **Generic upper perturbation**: for any convex polytope `P`, `y₀ ∈ interior P`, and `r > 0`,
there exists a generic point `y' ∈ Metric.ball y₀ r ∩ (interior P \ bifurcationSet P)` with
`normalCount P y₀ ≤ normalCount P y'`. -/
theorem exists_generic_near_ge
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior P)
    {r : ℝ} (hr : 0 < r) :
    ∃ y' ∈ Metric.ball y₀ r ∩ (interior P \ bifurcationSet P),
      normalCount P y₀ ≤ normalCount P y' := by
  obtain ⟨r', _, hr'_le, hr'_int, hvol_pos, hint_eq⟩ := exists_small_ball_avg_generic hP hy₀ hr
  by_contra hnone
  push Not at hnone
  have hae_le : ∀ᵐ x ∂(volume.restrict (Metric.ball y₀ r')),
      (normalCount P x : ℝ) ≤ (normalCount P y₀ : ℝ) - 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_notMem_bifurcationSet hP)] with x hxball hxnbif
    have hlt := hnone x ⟨Metric.ball_subset_ball hr'_le hxball, hr'_int hxball, hxnbif⟩
    have hcast : ((normalCount P x + 1 : ℕ) : ℝ) ≤ (normalCount P y₀ : ℝ) :=
      Nat.cast_le.mpr hlt
    push_cast at hcast; linarith
  have hint_le : ∫ x in Metric.ball y₀ r', (normalCount P x : ℝ) ≤
      ∫ _ in Metric.ball y₀ r', ((normalCount P y₀ : ℝ) - 1) :=
    setIntegral_mono_ae_restrict (integrableOn_normalCount_ball hP hr'_int)
      (integrableOn_const measure_ball_lt_top.ne) hae_le
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hint_eq] at hint_le
  nlinarith

/-- **Generic lower perturbation**: for any convex polytope `P`, `y₀ ∈ interior P`, and `r > 0`,
there exists a generic point `y'' ∈ Metric.ball y₀ r ∩ (interior P \ bifurcationSet P)` with
`normalCount P y'' ≤ normalCount P y₀`. -/
theorem exists_generic_near_le
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    {y₀ : EuclideanSpace ℝ (Fin n)} (hy₀ : y₀ ∈ interior P)
    {r : ℝ} (hr : 0 < r) :
    ∃ y'' ∈ Metric.ball y₀ r ∩ (interior P \ bifurcationSet P),
      normalCount P y'' ≤ normalCount P y₀ := by
  obtain ⟨r', _, hr'_le, hr'_int, hvol_pos, hint_eq⟩ := exists_small_ball_avg_generic hP hy₀ hr
  by_contra hnone
  push Not at hnone
  have hae_le : ∀ᵐ x ∂(volume.restrict (Metric.ball y₀ r')),
      (normalCount P y₀ : ℝ) + 1 ≤ (normalCount P x : ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_notMem_bifurcationSet hP)] with x hxball hxnbif
    have hlt := hnone x ⟨Metric.ball_subset_ball hr'_le hxball, hr'_int hxball, hxnbif⟩
    have hcast : ((normalCount P y₀ + 1 : ℕ) : ℝ) ≤ (normalCount P x : ℝ) :=
      Nat.cast_le.mpr hlt
    push_cast at hcast; linarith
  have hint_le : ∫ _ in Metric.ball y₀ r', ((normalCount P y₀ : ℝ) + 1) ≤
      ∫ x in Metric.ball y₀ r', (normalCount P x : ℝ) :=
    setIntegral_mono_ae_restrict (integrableOn_const measure_ball_lt_top.ne)
      (integrableOn_normalCount_ball hP hr'_int) hae_le
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hint_eq] at hint_le
  nlinarith

/-- For a convex polytope `P` with nonempty interior, `maxNormalCount P` is attained at a generic
interior point `y' ∈ interior P \ bifurcationSet P`. -/
theorem exists_generic_normalCount_eq_maxNormalCount
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    ∃ y' ∈ interior P \ bifurcationSet P, normalCount P y' = maxNormalCount P := by
  have hne : (normalCount P '' interior P).Nonempty := hPint.image (normalCount P)
  have hbdd : BddAbove (normalCount P '' interior P) := by
    refine ⟨(properFaces P).ncard, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact normalCount_le_numProperFaces hP hy
  have hmem : maxNormalCount P ∈ normalCount P '' interior P := by
    rw [maxNormalCount_def]
    exact Nat.sSup_mem hne hbdd
  obtain ⟨y₀, hy₀, hy₀_eq⟩ := hmem
  obtain ⟨y', hy', hge⟩ := exists_generic_near_ge hP hy₀ zero_lt_one
  refine ⟨y', hy'.2, le_antisymm (le_maxNormalCount hP hy'.2.1) ?_⟩
  linarith

/-- **Generic supremum formula for `maxNormalCount P`**: when `interior P` is nonempty,
`maxNormalCount P = sSup (normalCount P '' (interior P \ bifurcationSet P))`. -/
theorem maxNormalCount_eq_sSup_generic
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : Convex.IsPolytope P)
    (hPint : (interior P).Nonempty) :
    maxNormalCount P = sSup (normalCount P '' (interior P \ bifurcationSet P)) := by
  obtain ⟨y', hy', hy'_eq⟩ := exists_generic_normalCount_eq_maxNormalCount hP hPint
  refine le_antisymm ?_ ?_
  · rw [← hy'_eq]
    refine le_csSup ⟨(properFaces P).ncard, ?_⟩ ⟨y', hy', rfl⟩
    rintro _ ⟨y, hy, rfl⟩
    exact normalCount_le_numProperFaces hP hy.1
  · refine csSup_le ⟨normalCount P y', y', hy', rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact le_maxNormalCount hP hy.1

end BallAverageAndAttainment

end Papers.arxiv_2406_01773

