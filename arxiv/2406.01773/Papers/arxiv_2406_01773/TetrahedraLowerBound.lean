module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Nasonov, Gaiane Panina, Dirk Siersma,
   "Concurrent normals problem for convex polytopes and Euclidean distance degree",
   arXiv:2406.01773, https://arxiv.org/licenses/by/4.0/, provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
   Source: https://arxiv.org/abs/2406.01773.
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01773.Tetrahedra

import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Lower Bound on Concurrent Normals for 3-Dimensional Tetrahedra

Formalization of Theorem `\label{Thm4normalstetrahedron}`(1) (`ConcNormals.tex`, lines 496 and
518–570) of Nasonov–Panina–Siersma, *Concurrent normals problem for convex polytopes and Euclidean
distance degree* (`arXiv:2406.01773v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_01773.simplex_biorthogonal_facts`
- `Papers.arxiv_2406_01773.all_mem_projectsTo_facet_of_dihedral_nonobtuse`
- `Papers.arxiv_2406_01773.four_le_normalCount_of_tetrahedron` ($n(P, y) \ge 4$ for every
  3-dimensional simplex $P \subset \mathbb{R}^3$ and every interior point $y \in \mathrm{int}(P)$).

## Source correspondence

Read against `ConcNormals.tex` (`arXiv:2406.01773v2`):
- Lines 496 and 518–570 (`\label{Thm4normalstetrahedron}`(1)):
  `four_le_normalCount_of_tetrahedron`.

## Formalization Notes

None.
-/

public section

open Set Filter Topology Real InnerProductGeometry PaperLib
open scoped Pointwise RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2406_01773

/-! ### Theorem `\label{Thm4normalstetrahedron}`(1): every interior point has `≥ 4` normals -/

section TheoremFourNormalsLowerBound

private lemma mem_convexHull_triple_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A B C z : E) :
    z ∈ convexHull ℝ {A, B, C} ↔
      ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ z = α • A + β • B + γ • C := by
  constructor
  · intro hz
    let S : Set E :=
      {x | ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ x = α • A + β • B + γ • C}
    have hconv : Convex ℝ S := by
      rintro _ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hs₁, rfl⟩ _ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hs₂, rfl⟩
        a b ha hb hab
      exact ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂, by positivity, by positivity,
        by positivity, by linear_combination a * hs₁ + b * hs₂ + hab, by module⟩
    refine convexHull_min ?_ hconv hz
    rintro _ (rfl | rfl | rfl)
    · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
    · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
    · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by module⟩
  · rintro ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩
    have hmem : ∑ i : Fin 3, ![α, β, γ] i • ![A, B, C] i ∈ convexHull ℝ {A, B, C} :=
      (convex_convexHull ℝ _).sum_mem (fun i _ ↦ by fin_cases i <;> assumption)
        (by simpa [Fin.sum_univ_three, add_assoc] using hsum)
        fun i _ ↦ subset_convexHull ℝ _ <| by fin_cases i <;> simp
    simpa [Fin.sum_univ_three, add_assoc] using hmem

private lemma triangle_not_two_obtuse (A B C : EuclideanSpace ℝ (Fin 3)) :
    ¬ (⟪C - A, B - A⟫ < 0 ∧ ⟪A - B, C - B⟫ < 0) := by
  rintro ⟨h1, h2⟩
  have hid : ⟪C - A, B - A⟫ + ⟪A - B, C - B⟫ = ⟪B - A, B - A⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    linarith [real_inner_comm C B, real_inner_comm A B, real_inner_comm C A, real_inner_comm B A]
  linarith [real_inner_self_nonneg (x := B - A)]

private lemma triangle_neg_angle {A B C z : EuclideanSpace ℝ (Fin 3)}
    {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hz : z = α • A + β • B + γ • C) (hlt : ⟪z - A, B - A⟫ < 0) : ⟪C - A, B - A⟫ < 0 := by
  have hdiff : z - A = β • (B - A) + γ • (C - A) := by
    rw [hz, show α • A + β • B + γ • C - A = (α + β + γ - 1) • A + β • (B - A) + γ • (C - A)
      by module, hsum, sub_self, zero_smul, zero_add]
  have hid : ⟪z - A, B - A⟫ = β * ⟪B - A, B - A⟫ + γ * ⟪C - A, B - A⟫ := by
    rw [hdiff, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  nlinarith [mul_nonneg hβ (real_inner_self_nonneg (x := B - A))]

private lemma triangle_nonneg_of_angle_nonneg {A B C z : EuclideanSpace ℝ (Fin 3)}
    {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hz : z = α • A + β • B + γ • C) (hnn : 0 ≤ ⟪C - A, B - A⟫) : 0 ≤ ⟪z - A, B - A⟫ :=
  not_lt.mp fun hlt ↦ not_le.mpr (triangle_neg_angle hβ hγ hsum hz hlt) hnn

private lemma triangle_not_both_neg_at_vertex {A B C z : EuclideanSpace ℝ (Fin 3)}
    {α β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hsum : α + β + γ = 1)
    (hz : z = α • A + β • B + γ • C) : ¬ (⟪z - A, B - A⟫ < 0 ∧ ⟪z - A, C - A⟫ < 0) := by
  rintro ⟨h1, h2⟩
  have hdiff : z - A = β • (B - A) + γ • (C - A) := by
    rw [hz, show α • A + β • B + γ • C - A = (α + β + γ - 1) • A + β • (B - A) + γ • (C - A)
      by module, hsum, sub_self, zero_smul, zero_add]
  have hsq : 0 ≤ β * ⟪z - A, B - A⟫ + γ * ⟪z - A, C - A⟫ := by
    have h0 : 0 ≤ ⟪z - A, z - A⟫ := real_inner_self_nonneg
    conv_rhs at h0 => rhs; rw [hdiff]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at h0
    linarith [real_inner_comm (z - A) (B - A), real_inner_comm (z - A) (C - A)]
  rcases eq_or_lt_of_le hβ with rfl | _ <;> rcases eq_or_lt_of_le hγ with rfl | _
  · simp only [zero_smul, zero_add] at hdiff
    rw [hdiff, inner_zero_left] at h1
    exact lt_irrefl 0 h1
  · nlinarith
  · nlinarith
  · nlinarith

private lemma triangle_proj_other_two_of_vertex_neg {A B C z : EuclideanSpace ℝ (Fin 3)}
    (hBC : B ≠ C) (hCA : C ≠ A) {α β γ : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hsum : α + β + γ = 1) (hz : z = α • A + β • B + γ • C) (hA : ⟪z - A, B - A⟫ < 0) :
    projectsTo (segment ℝ C A) z ∧ projectsTo (segment ℝ C B) z := by
  have hobt : ⟪C - A, B - A⟫ < 0 := triangle_neg_angle hβ hγ hsum hz hA
  have hAC_nn : 0 ≤ ⟪z - A, C - A⟫ :=
    not_lt.mp fun h ↦ triangle_not_both_neg_at_vertex hβ hγ hsum hz ⟨hA, h⟩
  have hBA_C : 0 ≤ ⟪B - C, A - C⟫ := not_lt.mp fun h ↦
    triangle_not_two_obtuse A C B ⟨real_inner_comm (B - A) (C - A) ▸ hobt,
      real_inner_comm (B - C) (A - C) ▸ h⟩
  have hAB_C : 0 ≤ ⟪A - C, B - C⟫ := real_inner_comm (B - C) (A - C) ▸ hBA_C
  have hCB_B : 0 ≤ ⟪A - B, C - B⟫ := not_lt.mp fun h ↦ triangle_not_two_obtuse A B C ⟨hobt, h⟩
  exact ⟨(projectsTo_segment_iff hCA z).mpr
      ⟨triangle_nonneg_of_angle_nonneg hα hβ (show γ + α + β = 1 by linarith)
          (by rw [hz]; abel) hBA_C, hAC_nn⟩,
    (projectsTo_segment_iff hBC.symm z).mpr
      ⟨triangle_nonneg_of_angle_nonneg hβ hα (show γ + β + α = 1 by linarith)
          (by rw [hz]; abel) hAB_C,
       triangle_nonneg_of_angle_nonneg hγ hα (show β + γ + α = 1 by linarith)
          (by rw [hz]; abel) hCB_B⟩⟩

private lemma exists_two_edges_projectsTo_of_mem_triangle {A B C z : EuclideanSpace ℝ (Fin 3)}
    (hAB : A ≠ B) (hBC : B ≠ C) (hCA : C ≠ A) (hz : z ∈ convexHull ℝ {A, B, C}) :
    (projectsTo (segment ℝ A B) z ∧ projectsTo (segment ℝ A C) z) ∨
      (projectsTo (segment ℝ B A) z ∧ projectsTo (segment ℝ B C) z) ∨
      (projectsTo (segment ℝ C A) z ∧ projectsTo (segment ℝ C B) z) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩ := (mem_convexHull_triple_iff A B C z).mp hz
  have hnot_imp {X Y : EuclideanSpace ℝ (Fin 3)} (hXY : X ≠ Y)
      (h : ¬ projectsTo (segment ℝ X Y) z) : ⟪z - X, Y - X⟫ < 0 ∨ ⟪z - Y, X - Y⟫ < 0 := by
    rw [projectsTo_segment_iff hXY] at h; by_contra h'; push Not at h'; exact h h'
  by_cases hpAB : projectsTo (segment ℝ A B) z
  · by_cases hpAC : projectsTo (segment ℝ A C) z
    · exact Or.inl ⟨hpAB, hpAC⟩
    · rcases hnot_imp hCA.symm hpAC with hA | hC
      · exact Or.inr (Or.inl ⟨segment_symm ℝ A B ▸ hpAB,
          (triangle_proj_other_two_of_vertex_neg hBC.symm hAB.symm hα hγ hβ
            (show α + γ + β = 1 by linarith) (by rw [hzeq]; abel) hA).2⟩)
      · exact Or.inr (Or.inl ⟨segment_symm ℝ A B ▸ hpAB,
          (triangle_proj_other_two_of_vertex_neg hAB hBC hγ hα hβ
            (show γ + α + β = 1 by linarith) (by rw [hzeq]; abel) hC).1⟩)
  · rcases hnot_imp hAB hpAB with hA | hB
    · exact Or.inr (Or.inr (triangle_proj_other_two_of_vertex_neg hBC hCA hα hβ hγ hsum hzeq hA))
    · exact Or.inr (Or.inr (triangle_proj_other_two_of_vertex_neg hCA.symm hBC.symm hβ hα hγ
        (show β + α + γ = 1 by linarith) (by rw [hzeq]; abel) hB).symm)

private lemma triangle_acute_of_two_projectsTo_not_third {A B C z : EuclideanSpace ℝ (Fin 3)}
    (hBC : B ≠ C) (hz : z ∈ convexHull ℝ {A, B, C}) (hnBC : ¬ projectsTo (segment ℝ B C) z) :
    0 < ⟪B - A, C - A⟫ := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hzeq⟩ := (mem_convexHull_triple_iff A B C z).mp hz
  by_contra hle; push Not at hle
  have hB : 0 ≤ ⟪A - B, C - B⟫ := by
    have hB_id : ⟪A - B, C - B⟫ = ⟪B - A, B - A⟫ - ⟪B - A, C - A⟫ := by
      rw [show A - B = -(B - A) by abel, show C - B = (C - A) - (B - A) by abel,
        inner_neg_left, inner_sub_right, real_inner_comm (C - A) (B - A)]; ring
    linarith [real_inner_self_nonneg (x := B - A)]
  have hC : 0 ≤ ⟪A - C, B - C⟫ := by
    have hC_id : ⟪A - C, B - C⟫ = ⟪C - A, C - A⟫ - ⟪B - A, C - A⟫ := by
      rw [show A - C = -(C - A) by abel, show B - C = (B - A) - (C - A) by abel,
        inner_neg_left, inner_sub_right, real_inner_comm (C - A) (B - A)]; ring
    linarith [real_inner_self_nonneg (x := C - A)]
  exact hnBC ((projectsTo_segment_iff hBC z).mpr
    ⟨triangle_nonneg_of_angle_nonneg hγ hα (show β + γ + α = 1 by linarith)
        (by rw [hzeq]; abel) hB,
     triangle_nonneg_of_angle_nonneg hβ hα (show γ + β + α = 1 by linarith)
        (by rw [hzeq]; abel) hC⟩)

private lemma projectsTo_segment_of_projectsTo_face {F : Set (EuclideanSpace ℝ (Fin 3))}
    {a b y : EuclideanSpace ℝ (Fin 3)} (hab : a ≠ b) (haF : a ∈ F) (hbF : b ∈ F) :
    projectsTo (segment ℝ a b) (faceOrthProj F y) ↔ projectsTo (segment ℝ a b) y := by
  have horth := sub_faceOrthProj_mem_orthogonal_vectorSpan ⟨a, haF⟩ y
  have h1 : ⟪y - faceOrthProj F y, b - a⟫ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal (vectorSpan ℝ F) _).mp horth _ (vsub_mem_vectorSpan ℝ hbF haF)
  have h2 : ⟪y - faceOrthProj F y, a - b⟫ = 0 := by
    rw [show a - b = -(b - a) by abel, inner_neg_right, h1, neg_zero]
  rw [projectsTo_segment_iff hab, projectsTo_segment_iff hab,
    show y - a = (y - faceOrthProj F y) + (faceOrthProj F y - a) by abel,
    show y - b = (y - faceOrthProj F y) + (faceOrthProj F y - b) by abel,
    inner_add_left, inner_add_left, h1, h2, zero_add, zero_add]

/-- **Simplex biorthogonality (`ConcNormals.tex`, Section 3.2)**: if `u i` are the outward unit
facet normals of a nondegenerate 3-simplex `v : Fin 4 → EuclideanSpace ℝ (Fin 3)`, then edges on
facet `i` are orthogonal to `u i`, `⟪v i - v k, u i⟫ < 0` for `k ≠ i`, and at every facet `i` some
other facet normal `u j` makes an acute dihedral angle with `u i` (`⟪u j, u i⟫ < 0`). -/
theorem simplex_biorthogonal_facts {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {u : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_mem : ∀ i, u i ∈ Convex.normalCone (convexHull ℝ (Set.range v))
      (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))))) :
    (∀ i j k, j ≠ i → k ≠ i → ⟪v j - v k, u i⟫ = 0) ∧
    (∀ i k, k ≠ i → ⟪v i - v k, u i⟫ < 0) ∧
    (∀ i : Fin 4, ¬ ∀ j, j ≠ i → 0 ≤ ⟪u j, u i⟫) := by
  let P := convexHull ℝ (Set.range v)
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
  have hP : Convex.IsPolytope P :=
    Convex.IsSimplex.isPolytope (isSimplex_of_affineIndependent_fin4 hv)
  have hPint : (interior P).Nonempty := (isSimplex_of_affineIndependent_fin4 hv).nonempty_interior
  have horth : ∀ i j k, j ≠ i → k ≠ i → ⟪v j - v k, u i⟫ = 0 := fun i j k hji hki ↦ by
    have h1 := (hu_mem i (subset_convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) ⟨j, hji, rfl⟩)).2
      (v k) (subset_convexHull ℝ (Set.range v) ⟨k, rfl⟩)
    have h2 := (hu_mem i (subset_convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) ⟨k, hki, rfl⟩)).2
      (v j) (subset_convexHull ℝ (Set.range v) ⟨j, rfl⟩)
    rw [inner_sub_left]; linarith
  have hneg : ∀ i k, k ≠ i → ⟪v i - v k, u i⟫ < 0 := fun i k hki ↦ by
    have hsupp := (hP.normalCone_eq_ray_and_supportFaceSet_of_isFacet hPint
      ((isFacet_simplex_iff hv).mpr ⟨i, rfl⟩) (hu_norm i) (hu_mem i)).1
    have hvk : v k ∈ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) :=
      subset_convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) ⟨k, hki, rfl⟩
    have hviP : v i ∈ P := subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩
    have hniFi : v i ∉ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4))) := fun hmem ↦ by
      have h := (s.point_mem_faceSet_iff (K := ({i} : Finset (Fin 4))ᶜ) (i := i)).mp
        (by simpa [Affine.Simplex.faceSet_def] using hmem)
      simp at h
    have hlt := lt_of_le_of_ne ((hu_mem i hvk).2 (v i) hviP) fun heq ↦ hniFi <| by
      rw [hsupp]; exact ⟨hviP, fun w hwP ↦ heq.symm ▸ (hu_mem i hvk).2 w hwP⟩
    rw [inner_sub_left]; linarith
  refine ⟨horth, hneg, fun i hall ↦ ?_⟩
  let ι := {j : Fin 4 // j ≠ i}
  have : Nonempty ι := ⟨⟨if i = 0 then 1 else 0, by fin_cases i <;> decide⟩⟩
  have hli : LinearIndependent ℝ (fun j : ι ↦ u j.1) := by
    rw [Fintype.linearIndependent_iff]; intro g hg j
    have hp := congrArg (fun x ↦ ⟪v j.1 - v i, x⟫) hg
    rw [inner_sum, inner_zero_right, Finset.sum_eq_single j] at hp
    · rw [real_inner_smul_right] at hp
      exact (mul_eq_zero.mp hp).resolve_right (hneg j.1 i (Ne.symm j.2)).ne
    · intro m _ hm
      rw [real_inner_smul_right,
        horth m.1 j.1 i (fun h ↦ hm (Subtype.ext h.symm)) (Ne.symm m.2), mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hcard : Fintype.card ι = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, finrank_euclideanSpace_fin]; simp
  let bas := basisOfLinearIndependentOfCardEqFinrank hli hcard
  have hbas (j : ι) : bas j = u j.1 :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hli hcard) j
  have hu_eq : u i = ∑ j : ι, bas.repr (u i) j • u j.1 := by
    simpa only [hbas] using (bas.sum_repr (u i)).symm
  have hc_neg : ∀ j : ι, bas.repr (u i) j < 0 := fun j ↦ by
    have hp := congrArg (fun x ↦ ⟪v j.1 - v i, x⟫) hu_eq
    rw [inner_sum, Finset.sum_eq_single j] at hp
    · rw [real_inner_smul_right] at hp
      have hpos : 0 < ⟪v j.1 - v i, u i⟫ := by
        have := hneg i j.1 j.2
        rw [show v j.1 - v i = -(v i - v j.1) by abel, inner_neg_left]; linarith
      nlinarith [hneg j.1 i (Ne.symm j.2)]
    · intro m _ hm
      rw [real_inner_smul_right,
        horth m.1 j.1 i (fun h ↦ hm (Subtype.ext h.symm)) (Ne.symm m.2), mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  have hself : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm i, one_pow]
  have hsum : ⟪u i, u i⟫ = ∑ j : ι, bas.repr (u i) j * ⟪u j.1, u i⟫ := by
    conv_lhs => lhs; rw [hu_eq]
    simp only [sum_inner, real_inner_smul_left]
  have hle0 : ∑ j : ι, bas.repr (u i) j * ⟪u j.1, u i⟫ ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ mul_nonpos_of_nonpos_of_nonneg (hc_neg j).le (hall j.1 j.2)
  linarith

private lemma dual_frame_expansion {u₁ u₂ u₃ e₁ e₂ e₃ : EuclideanSpace ℝ (Fin 3)}
    (he₁₁ : ⟪e₁, u₁⟫ = -1) (he₁₂ : ⟪e₁, u₂⟫ = 0) (he₁₃ : ⟪e₁, u₃⟫ = 0)
    (he₂₁ : ⟪e₂, u₁⟫ = 0) (he₂₂ : ⟪e₂, u₂⟫ = -1) (he₂₃ : ⟪e₂, u₃⟫ = 0)
    (he₃₁ : ⟪e₃, u₁⟫ = 0) (he₃₂ : ⟪e₃, u₂⟫ = 0) (he₃₃ : ⟪e₃, u₃⟫ = -1)
    (x : EuclideanSpace ℝ (Fin 3)) : x = -(⟪x, u₁⟫ • e₁ + ⟪x, u₂⟫ • e₂ + ⟪x, u₃⟫ • e₃) := by
  let U : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![u₁, u₂, u₃]
  have hli : LinearIndependent ℝ U := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hp (e : EuclideanSpace ℝ (Fin 3)) :
        g 0 * ⟪e, u₁⟫ + g 1 * ⟪e, u₂⟫ + g 2 * ⟪e, u₃⟫ = 0 := by
      simpa [U, Fin.sum_univ_three, inner_add_right, real_inner_smul_right] using
        congrArg (fun z ↦ ⟪e, z⟫) hg
    have hg0 : g 0 = 0 := by have := hp e₁; rw [he₁₁, he₁₂, he₁₃] at this; linarith
    have hg1 : g 1 = 0 := by have := hp e₂; rw [he₂₁, he₂₂, he₂₃] at this; linarith
    have hg2 : g 2 = 0 := by have := hp e₃; rw [he₃₁, he₃₂, he₃₃] at this; linarith
    fin_cases i <;> assumption
  let bas := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let w := -(⟪x, u₁⟫ • e₁ + ⟪x, u₂⟫ • e₂ + ⟪x, u₃⟫ • e₃) - x
  have hw1 : ⟪w, u₁⟫ = 0 := by
    simp only [w, inner_sub_left, inner_neg_left, inner_add_left, real_inner_smul_left,
      he₁₁, he₂₁, he₃₁]; ring
  have hw2 : ⟪w, u₂⟫ = 0 := by
    simp only [w, inner_sub_left, inner_neg_left, inner_add_left, real_inner_smul_left,
      he₁₂, he₂₂, he₃₂]; ring
  have hw3 : ⟪w, u₃⟫ = 0 := by
    simp only [w, inner_sub_left, inner_neg_left, inner_add_left, real_inner_smul_left,
      he₁₃, he₂₃, he₃₃]; ring
  have hww : ⟪w, w⟫ = 0 := by
    have hs := (bas.sum_repr w).symm; rw [Fin.sum_univ_three] at hs
    conv_lhs => rhs; rw [hs]
    simp [bas, U, inner_add_right, real_inner_smul_right, hw1, hw2, hw3]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hww)).symm

private lemma unit_inner_sq_lt_one {x y : EuclideanSpace ℝ (Fin 3)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hne : ∀ c : ℝ, x ≠ c • y) : ⟪x, y⟫ ^ 2 < 1 := by
  have hpos : 0 < ⟪x - ⟪x, y⟫ • y, x - ⟪x, y⟫ • y⟫ :=
    real_inner_self_pos.mpr fun h ↦ hne ⟪x, y⟫ (sub_eq_zero.mp h)
  have hid : ⟪x - ⟪x, y⟫ • y, x - ⟪x, y⟫ • y⟫ = 1 - ⟪x, y⟫ ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hx, real_inner_comm y x, norm_smul, Real.norm_eq_abs, sq_abs,
      hy, one_pow, mul_one]; ring
  linarith

private lemma biorthogonal_angle_obtuse_norm {e₁ e₂ e₃ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)}
    (hu₁n : ‖u₁‖ = 1) (hu₂n : ‖u₂‖ = 1) (hu₃n : ‖u₃‖ = 1)
    (he₁₁ : ⟪e₁, u₁⟫ = -1) (he₁₂ : ⟪e₁, u₂⟫ = 0) (he₁₃ : ⟪e₁, u₃⟫ = 0)
    (he₂₁ : ⟪e₂, u₁⟫ = 0) (he₂₂ : ⟪e₂, u₂⟫ = -1) (he₂₃ : ⟪e₂, u₃⟫ = 0)
    (he₃₁ : ⟪e₃, u₁⟫ = 0) (he₃₂ : ⟪e₃, u₂⟫ = 0) (he₃₃ : ⟪e₃, u₃⟫ = -1)
    (hp_pos : 0 < ⟪u₂, u₃⟫) (hq_pos : 0 < ⟪u₁, u₃⟫) (he₁₂_nn : 0 ≤ ⟪e₁, e₂⟫) :
    ⟪e₁, e₃⟫ < 0 ∧ ⟪e₂, e₃⟫ < 0 := by
  have hexp := dual_frame_expansion he₁₁ he₁₂ he₁₃ he₂₁ he₂₂ he₂₃ he₃₁ he₃₂ he₃₃
  have hu₁_eq := hexp u₁; have hu₂_eq := hexp u₂; have hu₃_eq := hexp u₃
  rw [real_inner_self_eq_norm_sq, hu₁n, one_pow] at hu₁_eq
  rw [real_inner_self_eq_norm_sq, hu₂n, one_pow] at hu₂_eq
  rw [real_inner_self_eq_norm_sq, hu₃n, one_pow] at hu₃_eq
  set p := ⟪u₂, u₃⟫; set q := ⟪u₁, u₃⟫; set r := ⟪u₁, u₂⟫
  have hp2 : p ^ 2 < 1 := unit_inner_sq_lt_one hu₂n hu₃n fun c h ↦ by
    have h0 := congrArg (fun z ↦ ⟪e₂, z⟫) h
    rw [he₂₂, real_inner_smul_right, he₂₃, mul_zero] at h0; norm_num at h0
  have hr2 : r ^ 2 < 1 := unit_inner_sq_lt_one hu₁n hu₂n fun c h ↦ by
    have h0 := congrArg (fun z ↦ ⟪e₁, z⟫) h
    rw [he₁₁, real_inner_smul_right, he₁₂, mul_zero] at h0; norm_num at h0
  have hq2 : q ^ 2 < 1 := unit_inner_sq_lt_one hu₁n hu₃n fun c h ↦ by
    have h0 := congrArg (fun z ↦ ⟪e₁, z⟫) h
    rw [he₁₁, real_inner_smul_right, he₁₃, mul_zero] at h0; norm_num at h0
  have eq1 : r * ⟪e₁, e₁⟫ + ⟪e₁, e₂⟫ + p * ⟪e₁, e₃⟫ = 0 := by
    have h := congrArg (fun x ↦ ⟪e₁, x⟫) hu₂_eq
    rw [he₁₂, inner_neg_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, one_mul, real_inner_comm u₁ u₂] at h
    dsimp [r, p] at h ⊢; linarith
  have eq2 : q * ⟪e₁, e₁⟫ + p * ⟪e₁, e₂⟫ + ⟪e₁, e₃⟫ = 0 := by
    have h := congrArg (fun x ↦ ⟪e₁, x⟫) hu₃_eq
    rw [he₁₃, inner_neg_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, one_mul, real_inner_comm u₁ u₃,
      real_inner_comm u₂ u₃] at h
    dsimp [q, p] at h ⊢; linarith
  have eq3 : ⟪e₁, e₃⟫ + r * ⟪e₂, e₃⟫ + q * ⟪e₃, e₃⟫ = 0 := by
    have h := congrArg (fun x ↦ ⟪e₃, x⟫) hu₁_eq
    rw [he₃₁, inner_neg_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, one_mul, real_inner_comm e₁ e₃,
      real_inner_comm e₂ e₃] at h
    dsimp [r, q] at h ⊢; linarith
  have eq4 : r * ⟪e₁, e₃⟫ + ⟪e₂, e₃⟫ + p * ⟪e₃, e₃⟫ = 0 := by
    have h := congrArg (fun x ↦ ⟪e₃, x⟫) hu₂_eq
    rw [he₃₂, inner_neg_right, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_smul_right, one_mul, real_inner_comm e₁ e₃,
      real_inner_comm e₂ e₃, real_inner_comm u₁ u₂] at h
    dsimp [r, p] at h ⊢; linarith
  have he11_pos : 0 < ⟪e₁, e₁⟫ := real_inner_self_pos.mpr
    (fun h ↦ by rw [h, inner_zero_left] at he₁₁; norm_num at he₁₁)
  have he33_pos : 0 < ⟪e₃, e₃⟫ := real_inner_self_pos.mpr
    (fun h ↦ by rw [h, inner_zero_left] at he₃₃; norm_num at he₃₃)
  have hr_le : r ≤ p * q := by
    have hcomb : (r - p * q) * ⟪e₁, e₁⟫ + (1 - p ^ 2) * ⟪e₁, e₂⟫ = 0 := by
      linear_combination eq1 - p * eq2
    have hnn : 0 ≤ (1 - p ^ 2) * ⟪e₁, e₂⟫ := mul_nonneg (by linarith) he₁₂_nn
    have hmul : (r - p * q) * ⟪e₁, e₁⟫ ≤ 0 := by linarith
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hmul he11_pos)
  have hpr_lt_q : p * r < q := calc
    p * r ≤ p * (p * q) := mul_le_mul_of_nonneg_left hr_le hp_pos.le
    _ = p ^ 2 * q := by ring
    _ < 1 * q := mul_lt_mul_of_pos_right hp2 hq_pos
    _ = q := one_mul q
  have hqr_lt_p : q * r < p := calc
    q * r ≤ q * (p * q) := mul_le_mul_of_nonneg_left hr_le hq_pos.le
    _ = q ^ 2 * p := by ring
    _ < 1 * p := mul_lt_mul_of_pos_right hq2 hp_pos
    _ = p := one_mul p
  have hcomb1 : (1 - p ^ 2) * ⟪e₁, e₃⟫ = (p * r - q) * ⟪e₁, e₁⟫ := by
    linear_combination eq2 - p * eq1
  have hcomb2 : (1 - r ^ 2) * ⟪e₂, e₃⟫ = (q * r - p) * ⟪e₃, e₃⟫ := by
    linear_combination eq4 - r * eq3
  have h1n : (1 - p ^ 2) * ⟪e₁, e₃⟫ < 0 := by
    rw [hcomb1]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hpr_lt_q) he11_pos
  have h2n : (1 - r ^ 2) * ⟪e₂, e₃⟫ < 0 := by
    rw [hcomb2]; exact mul_neg_of_neg_of_pos (sub_neg.mpr hqr_lt_p) he33_pos
  exact ⟨neg_of_mul_neg_right h1n (sub_nonneg.mpr hp2.le),
    neg_of_mul_neg_right h2n (sub_nonneg.mpr hr2.le)⟩

private lemma biorthogonal_angle_obtuse
    {b₁ b₂ b₃ u₁ u₂ u₃ : EuclideanSpace ℝ (Fin 3)}
    (hu₁n : ‖u₁‖ = 1) (hu₂n : ‖u₂‖ = 1) (hu₃n : ‖u₃‖ = 1)
    (hb₁₁ : ⟪b₁, u₁⟫ < 0) (hb₁₂ : ⟪b₁, u₂⟫ = 0) (hb₁₃ : ⟪b₁, u₃⟫ = 0)
    (hb₂₁ : ⟪b₂, u₁⟫ = 0) (hb₂₂ : ⟪b₂, u₂⟫ < 0) (hb₂₃ : ⟪b₂, u₃⟫ = 0)
    (hb₃₁ : ⟪b₃, u₁⟫ = 0) (hb₃₂ : ⟪b₃, u₂⟫ = 0) (hb₃₃ : ⟪b₃, u₃⟫ < 0)
    (hp_pos : 0 < ⟪u₂, u₃⟫) (hq_pos : 0 < ⟪u₁, u₃⟫) (hb₁₂_nn : 0 ≤ ⟪b₁, b₂⟫) :
    ⟪b₁, b₃⟫ < 0 ∧ ⟪b₂, b₃⟫ < 0 := by
  let s₁ := (-⟪b₁, u₁⟫)⁻¹; let s₂ := (-⟪b₂, u₂⟫)⁻¹; let s₃ := (-⟪b₃, u₃⟫)⁻¹
  have hs₁ : 0 < s₁ := inv_pos.mpr (neg_pos.mpr hb₁₁)
  have hs₂ : 0 < s₂ := inv_pos.mpr (neg_pos.mpr hb₂₂)
  have hs₃ : 0 < s₃ := inv_pos.mpr (neg_pos.mpr hb₃₃)
  have hc := biorthogonal_angle_obtuse_norm hu₁n hu₂n hu₃n
    (e₁ := s₁ • b₁) (e₂ := s₂ • b₂) (e₃ := s₃ • b₃)
    (by rw [real_inner_smul_left]; dsimp [s₁]; field_simp [hb₁₁.ne])
    (by simp [real_inner_smul_left, hb₁₂]) (by simp [real_inner_smul_left, hb₁₃])
    (by simp [real_inner_smul_left, hb₂₁])
    (by rw [real_inner_smul_left]; dsimp [s₂]; field_simp [hb₂₂.ne])
    (by simp [real_inner_smul_left, hb₂₃]) (by simp [real_inner_smul_left, hb₃₁])
    (by simp [real_inner_smul_left, hb₃₂])
    (by rw [real_inner_smul_left]; dsimp [s₃]; field_simp [hb₃₃.ne])
    hp_pos hq_pos (by
      rw [real_inner_smul_left, real_inner_smul_right]
      exact mul_nonneg hs₁.le (mul_nonneg hs₂.le hb₁₂_nn))
  simp only [real_inner_smul_left, real_inner_smul_right] at hc
  exact ⟨neg_of_mul_neg_right (neg_of_mul_neg_right hc.1 hs₃.le) hs₁.le,
    neg_of_mul_neg_right (neg_of_mul_neg_right hc.2 hs₃.le) hs₂.le⟩

/-- **Non-obtuse dihedral projection property (`ConcNormals.tex`, Section 3.2)**: if every
dihedral angle along facet `i` of a 3-simplex `v` is non-obtuse (`⟪u j, u i⟫ ≤ 0` for all
`j ≠ i`), then every point `y` of the simplex projects orthogonally onto facet `i`. -/
theorem all_mem_projectsTo_facet_of_dihedral_nonobtuse
    {v : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hv : AffineIndependent ℝ v)
    {u : Fin 4 → EuclideanSpace ℝ (Fin 3)} (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_mem : ∀ i, u i ∈ Convex.normalCone (convexHull ℝ (Set.range v))
      (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))))
    (i : Fin 4) (hnon : ∀ j, j ≠ i → ⟪u j, u i⟫ ≤ 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ convexHull ℝ (Set.range v)) :
    projectsTo (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))) y := by
  obtain ⟨horth, hneg, -⟩ := simplex_biorthogonal_facts hv hu_norm hu_mem
  let base : Fin 4 → Fin 4 := fun j ↦ if j = 0 then 1 else 0
  have hbase_ne : ∀ j, base j ≠ j := fun j ↦ by fin_cases j <;> decide
  obtain ⟨hP_half, -, hn_ne, hproj_eq, hFP_eq⟩ := simplex_halfspace_criteria hv u base hbase_ne
    (fun a b hba ↦ horth a b (base a) hba (hbase_ne a)) (fun a ↦ hneg a (base a) (hbase_ne a))
  have hself : ⟪y - (⟪y - v (base i), u i⟫ / ⟪u i, u i⟫) • u i - v (base i), u i⟫ = 0 := by
    rw [show y - (⟪y - v (base i), u i⟫ / ⟪u i, u i⟫) • u i - v (base i) =
      (y - v (base i)) - (⟪y - v (base i), u i⟫ / ⟪u i, u i⟫) • u i by abel,
      inner_sub_left, real_inner_smul_left,
      div_mul_cancel₀ _ (inner_self_ne_zero.mpr (hn_ne i)), sub_self]
  rw [projectsTo_def, hproj_eq i y, hFP_eq i _ hself, hP_half]
  intro j; by_cases hji : j = i
  · subst hji; exact hself.le
  · have hu_sq : ⟪u i, u i⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu_norm i, one_pow]
    have hyi : ⟪y - v (base i), u i⟫ ≤ 0 := (hP_half y).mp hy i
    have hyj_i : ⟪y - v i, u j⟫ ≤ 0 := by
      rw [show y - v i = (y - v (base j)) - (v i - v (base j)) by abel, inner_sub_left,
        horth j i (base j) (Ne.symm hji) (hbase_ne j), sub_zero]
      exact (hP_half y).mp hy j
    rw [show y - (⟪y - v (base i), u i⟫ / ⟪u i, u i⟫) • u i - v (base j) =
      (y - v i) + (v i - v (base j)) - ⟪y - v (base i), u i⟫ • u i by rw [hu_sq, div_one]; abel,
      inner_sub_left, inner_add_left, horth j i (base j) (Ne.symm hji) (hbase_ne j), add_zero,
      real_inner_smul_left]
    linarith [mul_nonneg_of_nonpos_of_nonpos hyi (real_inner_comm (u j) (u i) ▸ hnon j hji)]

private lemma tetrahedron_step_def {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {u : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hu_mem : ∀ i, u i ∈ Convex.normalCone (convexHull ℝ (Set.range v))
      (convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))))
    {y' : EuclideanSpace ℝ (Fin 3)}
    (hy' : y' ∈ interior (convexHull ℝ (Set.range v)) \
      bifurcationSet (convexHull ℝ (Set.range v)))
    (hm1 : criticalCountOfIndex (convexHull ℝ (Set.range v)) y' 1 = 0)
    (h13 : 0 < ⟪u 1, u 3⟫) (h23 : 0 < ⟪u 2, u 3⟫)
    (h10 : 0 < ⟪u 1, u 0⟫) (hDAB : ⟪v 1 - v 0, v 3 - v 0⟫ < 0)
    (hDAC : ⟪v 2 - v 0, v 3 - v 0⟫ < 0) : False := by
  let P := convexHull ℝ (Set.range v)
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
  have hP : Convex.IsPolytope P :=
    Convex.IsSimplex.isPolytope (isSimplex_of_affineIndependent_fin4 hv)
  obtain ⟨horth, hneg, -⟩ := simplex_biorthogonal_facts hv hu_norm hu_mem
  have hF_fac : ∀ i, Convex.IsFacet P (F i) := fun i ↦ (isFacet_simplex_iff hv).mpr ⟨i, rfl⟩
  have hFne : ∀ i j : Fin 4, i ≠ j → F i ≠ F j := fun i j hij hEq ↦ by
    let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
    have hiFi : v i ∈ F i := hEq ▸ subset_convexHull ℝ (v '' ({j}ᶜ : Set (Fin 4))) ⟨i, hij, rfl⟩
    dsimp only [F] at hiFi
    have h := (s.point_mem_faceSet_iff (K := ({i} : Finset (Fin 4))ᶜ) (i := i)).mp
      (by simpa [Affine.Simplex.faceSet_def] using hiFi)
    simp at h
  have hDCA : 0 < ⟪v 3 - v 2, v 0 - v 2⟫ := by
    have hpos := real_inner_self_pos.mpr
      (sub_ne_zero.mpr (hv.injective.ne (by decide : (2 : Fin 4) ≠ 0)))
    simp only [inner_sub_left, inner_sub_right] at hDAC hpos ⊢
    linarith [real_inner_comm (v 3) (v 0), real_inner_comm (v 3) (v 2), real_inner_comm (v 2) (v 0)]
  have hDCB : ⟪v 3 - v 2, v 1 - v 2⟫ < 0 :=
    (biorthogonal_angle_obtuse (hu_norm 3) (hu_norm 0) (hu_norm 1)
      (hneg 3 2 (by decide)) (horth 0 3 2 (by decide) (by decide))
      (horth 1 3 2 (by decide) (by decide))
      (horth 3 0 2 (by decide) (by decide)) (hneg 0 2 (by decide))
      (horth 1 0 2 (by decide) (by decide))
      (horth 3 1 2 (by decide) (by decide)) (horth 0 1 2 (by decide) (by decide))
      (hneg 1 2 (by decide)) (real_inner_comm (u 1) (u 0) ▸ h10)
      (real_inner_comm (u 1) (u 3) ▸ h13) hDCA.le).1
  have hu02_le : ⟪u 0, u 2⟫ ≤ 0 := by
    by_contra h02; push Not at h02
    have hABD : 0 < ⟪v 0 - v 1, v 3 - v 1⟫ := by
      have hpos := real_inner_self_pos.mpr
        (sub_ne_zero.mpr (hv.injective.ne (by decide : (1 : Fin 4) ≠ 0)))
      simp only [inner_sub_left, inner_sub_right] at hDAB hpos ⊢
      linarith [real_inner_comm (v 3) (v 0), real_inner_comm (v 1) (v 0)]
    have hDBC : ⟪v 3 - v 1, v 2 - v 1⟫ < 0 :=
      (biorthogonal_angle_obtuse (hu_norm 0) (hu_norm 3) (hu_norm 2)
        (hneg 0 1 (by decide)) (horth 3 0 1 (by decide) (by decide))
        (horth 2 0 1 (by decide) (by decide))
        (horth 0 3 1 (by decide) (by decide)) (hneg 3 1 (by decide))
        (horth 2 3 1 (by decide) (by decide))
        (horth 0 2 1 (by decide) (by decide)) (horth 3 2 1 (by decide) (by decide))
        (hneg 2 1 (by decide)) (real_inner_comm (u 2) (u 3) ▸ h23) h02 hABD.le).2
    have hpos := real_inner_self_nonneg (x := v 2 - v 1)
    simp only [inner_sub_left, inner_sub_right] at hDBC hDCB hpos
    linarith [real_inner_comm (v 3) (v 1), real_inner_comm (v 3) (v 2), real_inner_comm (v 2) (v 1)]
  have h1 : ∀ k : Fin 4, 0 ≤ ⟪v k - v 1, v 3 - v 1⟫ := fun k ↦ by
    fin_cases k
    · change 0 ≤ ⟪v 0 - v 1, v 3 - v 1⟫
      have hpos := real_inner_self_nonneg (x := v 1 - v 0)
      simp only [inner_sub_left, inner_sub_right] at hDAB hpos ⊢
      linarith [real_inner_comm (v 3) (v 0), real_inner_comm (v 1) (v 0)]
    · simp
    · change 0 ≤ ⟪v 2 - v 1, v 3 - v 1⟫
      have hpos := real_inner_self_nonneg (x := v 2 - v 1)
      simp only [inner_sub_left, inner_sub_right] at hDCB hpos ⊢
      linarith [real_inner_comm (v 3) (v 1), real_inner_comm (v 3) (v 2),
        real_inner_comm (v 2) (v 1)]
    · exact real_inner_self_nonneg
  have h2 : ∀ k : Fin 4, 0 ≤ ⟪v k - v 3, v 1 - v 3⟫ := fun k ↦ by
    fin_cases k
    · change 0 ≤ ⟪v 0 - v 3, v 1 - v 3⟫
      have hpos := real_inner_self_nonneg (x := v 3 - v 0)
      simp only [inner_sub_left, inner_sub_right] at hDAB hpos ⊢
      linarith [real_inner_comm (v 3) (v 0), real_inner_comm (v 3) (v 1),
        real_inner_comm (v 1) (v 0)]
    · exact real_inner_self_nonneg
    · change 0 ≤ ⟪v 2 - v 3, v 1 - v 3⟫
      have hpos := real_inner_self_nonneg (x := v 3 - v 2)
      simp only [inner_sub_left, inner_sub_right] at hDCB hpos ⊢
      linarith [real_inner_comm (v 3) (v 2), real_inner_comm (v 3) (v 1),
        real_inner_comm (v 2) (v 1)]
    · simp
  have hproj_DB : projectsTo (segment ℝ (v 1) (v 3)) y' := by
    rw [projectsTo_segment_iff (hv.injective.ne (by decide : (1 : Fin 4) ≠ 3))]
    exact ⟨convexHull_min (by rintro _ ⟨k, rfl⟩; exact h1 k) (convex_inner_sub_nonneg _ _)
        (interior_subset hy'.1),
      convexHull_min (by rintro _ ⟨k, rfl⟩; exact h2 k) (convex_inner_sub_nonneg _ _)
        (interior_subset hy'.1)⟩
  have hEF0 : segment ℝ (v 1) (v 3) ⊆ F 0 := ((hF_fac 0).isFace.convex hP.convex).segment_subset
    (subset_convexHull ℝ _ ⟨1, by decide, rfl⟩) (subset_convexHull ℝ _ ⟨3, by decide, rfl⟩)
  have hEF2 : segment ℝ (v 1) (v 3) ⊆ F 2 := ((hF_fac 2).isFace.convex hP.convex).segment_subset
    (subset_convexHull ℝ _ ⟨1, by decide, rfl⟩) (subset_convexHull ℝ _ ⟨3, by decide, rfl⟩)
  obtain ⟨z, hz, -⟩ := (edge_saddle_iff_projectsTo_of_nonobtuse hP
    ((isEdge_simplex_iff hv).mpr ⟨1, 3, by decide, rfl⟩) (hF_fac 0) (hF_fac 2)
    (hFne 0 2 (by decide)) hEF0 hEF2 (hu_norm 0) (hu_mem 0) (hu_norm 2) (hu_mem 2)
    hu02_le hy').mpr hproj_DB
  have hcpos : 0 < criticalCountOfIndex P y' 1 := by
    rw [criticalCountOfIndex_def P y' 1]
    exact (Set.ncard_pos ((finite_normalBases hP hy'.1).subset
      (fun _ h ↦ (mem_criticalBasesOfIndex_iff.mp h).1))).mpr ⟨z, hz⟩
  dsimp only [P] at hcpos; omega

private lemma tetrahedron_no_saddle_contradiction {v : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hv : AffineIndependent ℝ v) {y' : EuclideanSpace ℝ (Fin 3)}
    (hy' : y' ∈ interior (convexHull ℝ (Set.range v)) \
      bifurcationSet (convexHull ℝ (Set.range v)))
    (hm0 : criticalCountOfIndex (convexHull ℝ (Set.range v)) y' 0 = 1)
    (hm1 : criticalCountOfIndex (convexHull ℝ (Set.range v)) y' 1 = 0)
    (hpF3 : projectsTo (convexHull ℝ (v '' ({3}ᶜ : Set (Fin 4)))) y')
    (hpAB : projectsTo (segment ℝ (v 0) (v 1)) y')
    (hpAC : projectsTo (segment ℝ (v 0) (v 2)) y') : False := by
  let P := convexHull ℝ (Set.range v)
  let F : Fin 4 → Set (EuclideanSpace ℝ (Fin 3)) := fun i ↦ convexHull ℝ (v '' ({i}ᶜ : Set (Fin 4)))
  have hP : Convex.IsPolytope P :=
    Convex.IsSimplex.isPolytope (isSimplex_of_affineIndependent_fin4 hv)
  have hF_fac : ∀ i, Convex.IsFacet P (F i) := fun i ↦ (isFacet_simplex_iff hv).mpr ⟨i, rfl⟩
  have hu_ex : ∀ i : Fin 4, ∃ u : EuclideanSpace ℝ (Fin 3),
      ‖u‖ = 1 ∧ u ∈ Convex.normalCone P (F i) := fun i ↦ by
    obtain ⟨u, hu, -⟩ := hP.existsUnique_unit_normal_of_isFacet ⟨y', hy'.1⟩ (hF_fac i)
    exact ⟨u, hu⟩
  choose u hu_norm hu_mem using hu_ex
  have hFne : ∀ i j : Fin 4, i ≠ j → F i ≠ F j := fun i j hij hEq ↦ by
    let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3 := ⟨v, hv⟩
    have hiFi : v i ∈ F i := hEq ▸ subset_convexHull ℝ (v '' ({j}ᶜ : Set (Fin 4))) ⟨i, hij, rfl⟩
    dsimp only [F] at hiFi
    have h := (s.point_mem_faceSet_iff (K := ({i} : Finset (Fin 4))ᶜ) (i := i)).mp
      (by simpa [Affine.Simplex.faceSet_def] using hiFi)
    simp at h
  have hsub_F : ∀ i j k : Fin 4, j ≠ i → k ≠ i → segment ℝ (v j) (v k) ⊆ F i := fun i j k hji hki ↦
    ((hF_fac i).isFace.convex hP.convex).segment_subset
      (subset_convexHull ℝ _ ⟨j, hji, rfl⟩) (subset_convexHull ℝ _ ⟨k, hki, rfl⟩)
  have no_sad : ∀ E : Set (EuclideanSpace ℝ (Fin 3)), Convex.IsEdge P E →
      y' ∉ activeRegion P E := fun E hE hyE ↦ by
    have hpos : 0 < criticalCountOfIndex P y' 1 := by
      rw [three_criticalCountOfIndex_one_eq hP hy']
      have hfin : {E | Convex.IsEdge P E ∧ y' ∈ activeRegion P E}.Finite :=
        hP.finite_faces.subset fun _ h ↦ (Convex.isKFace_iff.mp (Convex.isEdge_iff.mp h.1)).1
      exact (Set.ncard_pos hfin).mpr ⟨E, hE, hyE⟩
    dsimp only [P] at hpos; omega
  have edge_obt {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d)
      (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d)
      (hp : projectsTo (segment ℝ (v a) (v b)) y') : 0 < ⟪u c, u d⟫ := by
    by_contra hle; push Not at hle
    exact no_sad _ ((isEdge_simplex_iff hv).mpr ⟨a, b, hab, rfl⟩)
      ((mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse hP
        ((isEdge_simplex_iff hv).mpr ⟨a, b, hab, rfl⟩) (hF_fac c) (hF_fac d)
        (hFne c d hcd) (hsub_F c a b hac hbc) (hsub_F d a b had hbd)
        (hu_norm c) (hu_mem c) (hu_norm d) (hu_mem d) hle hy'.1).mpr hp)
  have h23 : 0 < ⟪u 2, u 3⟫ :=
    edge_obt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpAB
  have h13 : 0 < ⟪u 1, u 3⟫ :=
    edge_obt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpAC
  obtain ⟨horth, hneg, hnot_all⟩ := simplex_biorthogonal_facts hv hu_norm hu_mem
  have h03 : ⟪u 0, u 3⟫ < 0 := by
    by_contra hge; push Not at hge
    refine hnot_all 3 fun j hj ↦ ?_
    fin_cases j <;> first | exact False.elim (hj rfl) | exact hge | exact h13.le | exact h23.le
  have hnBC : ¬ projectsTo (segment ℝ (v 1) (v 2)) y' := fun hpBC ↦
    no_sad _ ((isEdge_simplex_iff hv).mpr ⟨1, 2, by decide, rfl⟩)
      ((mem_activeRegion_of_isEdge_iff_projectsTo_of_nonobtuse hP
        ((isEdge_simplex_iff hv).mpr ⟨1, 2, by decide, rfl⟩) (hF_fac 0) (hF_fac 3)
        (hFne 0 3 (by decide)) (hsub_F 0 1 2 (by decide) (by decide))
        (hsub_F 3 1 2 (by decide) (by decide)) (hu_norm 0) (hu_mem 0) (hu_norm 3) (hu_mem 3)
        h03.le hy'.1).mpr hpBC)
  have hF3_eq : F 3 = convexHull ℝ {v 0, v 1, v 2} := by
    dsimp [F]; congr 1; ext x; simp only [Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp_all, ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩;
      exact ⟨2, by decide, rfl⟩]
  have hnBC_z : ¬ projectsTo (segment ℝ (v 1) (v 2)) (faceOrthProj (F 3) y') := fun h ↦ hnBC <|
    (projectsTo_segment_of_projectsTo_face (hv.injective.ne (by decide : (1 : Fin 4) ≠ 2))
      (subset_convexHull ℝ (v '' ({3}ᶜ : Set (Fin 4))) ⟨1, by decide, rfl⟩)
      (subset_convexHull ℝ (v '' ({3}ᶜ : Set (Fin 4))) ⟨2, by decide, rfl⟩)).mp h
  have hBAC : 0 < ⟪v 1 - v 0, v 2 - v 0⟫ :=
    triangle_acute_of_two_projectsTo_not_third (hv.injective.ne (by decide))
      (hF3_eq ▸ (projectsTo_def (F 3) y').mp hpF3) hnBC_z
  have hc := biorthogonal_angle_obtuse (hu_norm 1) (hu_norm 2) (hu_norm 3)
    (hneg 1 0 (by decide)) (horth 2 1 0 (by decide) (by decide))
    (horth 3 1 0 (by decide) (by decide))
    (horth 1 2 0 (by decide) (by decide)) (hneg 2 0 (by decide))
    (horth 3 2 0 (by decide) (by decide))
    (horth 1 3 0 (by decide) (by decide)) (horth 2 3 0 (by decide) (by decide))
    (hneg 3 0 (by decide)) h23 h13 hBAC.le
  have hnot_F0 : ¬ projectsTo (F 0) y' := fun hpF0 ↦ by
    have hge2 : 2 ≤ criticalCountOfIndex P y' 0 := by
      rw [three_criticalCountOfIndex_zero_eq hP hy']
      have hsub : {F 0, F 3} ⊆ {G | Convex.IsFacet P G ∧ projectsTo G y'} := by
        rintro G (rfl | rfl) <;> [exact ⟨hF_fac 0, hpF0⟩; exact ⟨hF_fac 3, hpF3⟩]
      have hle := Set.ncard_le_ncard hsub (hP.finite_facets.subset fun _ h ↦ h.1)
      rwa [Set.ncard_pair (hFne 0 3 (by decide))] at hle
    dsimp only [P] at hge2; omega
  have hex_obt : 0 < ⟪u 1, u 0⟫ ∨ 0 < ⟪u 2, u 0⟫ := by
    by_contra h; push Not at h
    exact hnot_F0 (all_mem_projectsTo_facet_of_dihedral_nonobtuse hv hu_norm hu_mem 0
      (fun j hj ↦ by fin_cases j <;> first | exact False.elim (hj rfl) | exact h.1 | exact h.2 |
        exact real_inner_comm (u 0) (u 3) ▸ h03.le) (interior_subset hy'.1))
  rcases hex_obt with h10 | h20
  · exact tetrahedron_step_def hv hu_norm hu_mem hy' hm1 h13 h23 h10 hc.1 hc.2
  · let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let v' := v ∘ σ
    have hPeq : convexHull ℝ (Set.range v') = convexHull ℝ (Set.range v) := by
      rw [Set.range_comp, σ.range_eq_univ, Set.image_univ]
    let u' := u ∘ σ
    have hu'_mem : ∀ i, u' i ∈ Convex.normalCone (convexHull ℝ (Set.range v'))
        (convexHull ℝ (v' '' ({i}ᶜ : Set (Fin 4)))) := fun i ↦ by
      rw [hPeq]
      have himg : v' '' ({i}ᶜ : Set (Fin 4)) = v '' ({σ i}ᶜ : Set (Fin 4)) := by
        ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, v',
          Function.comp_apply]
        exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨σ a, fun h' ↦ ha (σ.injective h'), h⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨σ.symm a, fun h' ↦ ha (by rw [← σ.apply_symm_apply a, h']),
            by simp [h]⟩⟩
      rw [himg]; exact hu_mem (σ i)
    exact tetrahedron_step_def (hv.comp_embedding σ.toEmbedding) (fun i ↦ hu_norm (σ i)) hu'_mem
      (hPeq.symm ▸ hy') (hPeq.symm ▸ hm1)
      (by simpa [u', σ, Equiv.swap_apply_of_ne_of_ne] using h23)
      (by simpa [u', σ, Equiv.swap_apply_of_ne_of_ne] using h13)
      (by simpa [u', σ, Equiv.swap_apply_of_ne_of_ne] using h20) hc.2 hc.1

/-- **Theorem `\label{Thm4normalstetrahedron}` (1)** (`ConcNormals.tex`, line 496): for every
3-dimensional simplex (tetrahedron) $P \subset \mathbb{R}^3$ and every interior point
$y \in \mathrm{int}(P)$, there are at least $4$ normals from $y$ to $\partial P$:
`4 ≤ normalCount P y`. -/
theorem four_le_normalCount_of_tetrahedron
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsSimplex P)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ interior P) :
    4 ≤ normalCount P y := by
  by_contra hlt; push Not at hlt
  have hP_poly : Convex.IsPolytope P := Convex.IsSimplex.isPolytope hP
  obtain ⟨y', hy'_mem, hy'_le⟩ := exists_generic_near_le hP_poly hy zero_lt_one
  have hy' : y' ∈ interior P \ bifurcationSet P := hy'_mem.2
  have hsad := normalCount_three_eq_two_add_two_mul_saddles hP_poly hy'
  have hm1 : criticalCountOfIndex P y' 1 = 0 := by omega
  have heuler := three_euler_criticalCountOfIndex hP_poly hy'
  have hm0_ge := one_le_criticalCountOfIndex_zero (by decide : 1 ≤ 3) hP_poly hy'
  have hm2_ge := one_le_criticalCountOfIndex_sub_one (by decide : 1 ≤ 3) hP_poly hy'
  norm_num at hm2_ge
  have hm0 : criticalCountOfIndex P y' 0 = 1 := by omega
  obtain ⟨_, s, rfl⟩ := hP
  let e : Fin 4 ≃ Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1) :=
    finCongr (by rw [finrank_euclideanSpace_fin])
  let v₀ : Fin 4 → EuclideanSpace ℝ (Fin 3) := s.points ∘ e
  have hv₀ : AffineIndependent ℝ v₀ := s.independent.comp_embedding e.toEmbedding
  have hP₀ : convexHull ℝ (Set.range v₀) = s.closedSimplex := by
    rw [Affine.Simplex.closedSimplex_def, Set.range_comp, e.range_eq_univ, Set.image_univ]
  have hfac_ne : {F | Convex.IsFacet s.closedSimplex F ∧ projectsTo F y'}.Nonempty := by
    rw [three_criticalCountOfIndex_zero_eq hP_poly hy'] at hm0
    exact Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨F₀, hF₀_fac, hF₀_proj⟩ := hfac_ne
  obtain ⟨i₀, rfl⟩ := (isFacet_simplex_iff hv₀).mp (hP₀.symm ▸ hF₀_fac)
  let σ₀ : Equiv.Perm (Fin 4) := Equiv.swap i₀ 3
  let v := v₀ ∘ σ₀
  have hv : AffineIndependent ℝ v := hv₀.comp_embedding σ₀.toEmbedding
  have hPeq : convexHull ℝ (Set.range v) = s.closedSimplex := by
    rw [← hP₀, Set.range_comp, σ₀.range_eq_univ, Set.image_univ]
  have hpF3 : projectsTo (convexHull ℝ (v '' ({3}ᶜ : Set (Fin 4)))) y' := by
    have himg : v '' ({3}ᶜ : Set (Fin 4)) = v₀ '' ({i₀}ᶜ : Set (Fin 4)) := by
      ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, v,
        Function.comp_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨σ₀ a, fun h' ↦ ha (σ₀.injective (by simpa [σ₀] using h')), h⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨σ₀.symm a, fun h' ↦ ha (by rw [← σ₀.apply_symm_apply a, h']; simp [σ₀]),
          by simp [h]⟩⟩
    rwa [himg]
  let F₃ := convexHull ℝ (v '' ({3}ᶜ : Set (Fin 4)))
  have hF3_eq : F₃ = convexHull ℝ {v 0, v 1, v 2} := by
    dsimp [F₃]; congr 1; ext x; simp only [Set.mem_image, Set.mem_compl_iff,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    refine ⟨fun ⟨j, hj, hx⟩ ↦ by fin_cases j <;> simp_all, ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨0, by decide, rfl⟩; exact ⟨1, by decide, rfl⟩;
      exact ⟨2, by decide, rfl⟩]
  have h2e := exists_two_edges_projectsTo_of_mem_triangle
    (hv.injective.ne (by decide : (0 : Fin 4) ≠ 1))
    (hv.injective.ne (by decide : (1 : Fin 4) ≠ 2))
    (hv.injective.ne (by decide : (2 : Fin 4) ≠ 0))
    (hF3_eq ▸ (projectsTo_def F₃ y').mp hpF3)
  rw [← hF3_eq] at h2e
  have hmemF3 : ∀ i : Fin 4, i ≠ 3 → v i ∈ F₃ := fun i hi ↦
    subset_convexHull ℝ (v '' ({3}ᶜ : Set (Fin 4))) ⟨i, hi, rfl⟩
  have lift : ∀ {a b : Fin 4}, a ≠ b → a ≠ 3 → b ≠ 3 →
      projectsTo (segment ℝ (v a) (v b)) (faceOrthProj F₃ y') →
      projectsTo (segment ℝ (v a) (v b)) y' := fun {a b} hab ha3 hb3 h ↦
    (projectsTo_segment_of_projectsTo_face (hv.injective.ne hab)
      (hmemF3 a ha3) (hmemF3 b hb3)).mp h
  have run_perm : ∀ τ : Equiv.Perm (Fin 4), τ 3 = 3 →
      projectsTo (segment ℝ (v (τ 0)) (v (τ 1))) y' →
      projectsTo (segment ℝ (v (τ 0)) (v (τ 2))) y' → False := fun τ hτ3 h1 h2 ↦ by
    have hPτ : convexHull ℝ (Set.range (v ∘ τ)) = s.closedSimplex := by
      rw [← hPeq, Set.range_comp, τ.range_eq_univ, Set.image_univ]
    have himg : (v ∘ τ) '' ({3}ᶜ : Set (Fin 4)) = v '' ({3}ᶜ : Set (Fin 4)) := by
      ext x; simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff,
        Function.comp_apply]
      exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨τ a, fun h' ↦ ha (τ.injective (h'.trans hτ3.symm)), h⟩,
        fun ⟨a, ha, h⟩ ↦ ⟨τ.symm a, fun h' ↦ ha (by rw [← τ.apply_symm_apply a, h', hτ3]),
          by simp [h]⟩⟩
    exact tetrahedron_no_saddle_contradiction (hv.comp_embedding τ.toEmbedding) (hPτ.symm ▸ hy')
      (hPτ.symm ▸ hm0) (hPτ.symm ▸ hm1) (himg ▸ hpF3) h1 h2
  rcases h2e with ⟨hAB, hAC⟩ | ⟨hBA, hBC⟩ | ⟨hCA, hCB⟩
  · exact run_perm (Equiv.refl _) rfl
      (lift (by decide) (by decide) (by decide) hAB)
      (lift (by decide) (by decide) (by decide) hAC)
  · have hswap2 : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
    exact run_perm (Equiv.swap 0 1) (by decide)
      (by simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
        lift (by decide) (by decide) (by decide) hBA)
      (by simpa [Equiv.swap_apply_left, hswap2] using
        lift (by decide) (by decide) (by decide) hBC)
  · have hswap1 : Equiv.swap (0 : Fin 4) 2 1 = 1 := by decide
    exact run_perm (Equiv.swap 0 2) (by decide)
      (by simpa [Equiv.swap_apply_left, hswap1] using
        lift (by decide) (by decide) (by decide) hCB)
      (by simpa [Equiv.swap_apply_left, Equiv.swap_apply_right] using
        lift (by decide) (by decide) (by decide) hCA)

end TheoremFourNormalsLowerBound

end Papers.arxiv_2406_01773
