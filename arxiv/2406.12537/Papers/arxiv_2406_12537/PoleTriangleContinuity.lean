module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Mushkarov, Nikolai Nikolov, Pascal J.
   Thomas, "Lipschitzness of the width and diameter functions of convex bodies in $\mathbb
   R^n$", arXiv:2406.12537, https://arxiv.org/abs/2406.12537. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_12537.PoleInteriorDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent


/-!
# Triangle Pole Diameter and Boundary Continuity in $\mathbb{R}^2$

Formalizes Example 8 of Section 3 (*Dual approach to $\omega_K$*) of Mushkarov, Nikolov, and Thomas
(*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`):

* `triangleBody`: the convex body $\triangle ABC$ in `EuclideanSpace ℝ (Fin 2)`.
* `triangle_frontier_continuousAt_poleDiam_iff_equilateral` (**Example 8**): for a non-degenerate
  triangle $K = \triangle ABC$, the set of continuity points of $e_K$ on $\partial K$ equals
  $\{A, B, C\}$ if and only if $\triangle ABC$ is equilateral.

## Main declarations

* `Papers.arxiv_2406_12537.triangleBody`
* `Papers.arxiv_2406_12537.coe_triangleBody`
* `Papers.arxiv_2406_12537.triangle_frontier_continuousAt_poleDiam_iff_equilateral`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 442–445):
  - Example 8 (lines 442–445): `triangleBody`,
    `triangle_frontier_continuousAt_poleDiam_iff_equilateral`.

## Formalization Notes

None.
-/

public section
open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace
namespace Papers.arxiv_2406_12537

/-! ### Planar determinant, orthogonal rotation, and coordinate helpers -/

section PlanarHelpers

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private noncomputable def det2 (u v : E₂) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private lemma det2_anticomm (u v : E₂) : det2 u v = -det2 v u := by simp [det2]; ring

private lemma det2_ne_zero_of_linearIndependent {v₁ v₂ : E₂}
    (hv : LinearIndependent ℝ ![v₁, v₂]) : det2 v₁ v₂ ≠ 0 := by
  have hv₂_ne : v₂ ≠ 0 := hv.ne_zero 1
  intro hdet
  rw [Fintype.linearIndependent_iff] at hv
  have h0 : v₂ 1 • v₁ - v₁ 1 • v₂ = 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
      have : v₁ 0 * v₂ 1 - v₁ 1 * v₂ 0 = 0 := hdet
      linarith
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
  have hlin0 := hv ![v₂ 1, -v₁ 1] (by
    simpa [Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using h0)
  have hc21 : v₂ 1 = 0 := by simpa using hlin0 0
  have hc11 : v₁ 1 = 0 := by
    have : -v₁ 1 = 0 := by simpa using hlin0 1
    linarith
  have h1 : v₂ 0 • v₁ - v₁ 0 • v₂ = 0 := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]; ring
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
        hc11, hc21, mul_zero, sub_self]
  have hlin1 := hv ![v₂ 0, -v₁ 0] (by
    simpa [Fin.sum_univ_two, sub_eq_add_neg, neg_smul] using h1)
  have hc20 : v₂ 0 = 0 := by simpa using hlin1 0
  have hv₂0 : v₂ = 0 := by ext i; fin_cases i <;> simp [hc20, hc21]
  exact hv₂_ne hv₂0

private lemma det2_sub_ne_zero_of_affineIndependent {A B C : E₂}
    (hABC : AffineIndependent ℝ ![A, B, C]) : det2 (B - A) (C - A) ≠ 0 := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3)] at hABC
  have hcomp := hABC.comp (![(⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }), ⟨2, by decide⟩])
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
  have heq : ((fun i : { x : Fin 3 // x ≠ 0 } ↦ ![A, B, C] i -ᵥ ![A, B, C] 0) ∘
      ![(⟨1, by decide⟩ : { x : Fin 3 // x ≠ 0 }), ⟨2, by decide⟩]) = ![B - A, C - A] := by
    ext i; fin_cases i <;> simp [vsub_eq_sub]
  rw [heq] at hcomp
  exact det2_ne_zero_of_linearIndependent hcomp

end PlanarHelpers

/-! ### Triangle body, barycentric coordinates, and Example 8 -/

section TriangleAndExample8

/-- The triangle $\triangle ABC$ in $\mathbb{R}^2$ as a convex body (`convexHull ℝ {A, B, C}`). -/
noncomputable def triangleBody (A B C : EuclideanSpace ℝ (Fin 2)) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2)))
  convex' := convex_convexHull ℝ _
  isCompact' :=
    ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))).toFinite.isCompact_convexHull (𝕜 := ℝ)
  nonempty' := ⟨A, subset_convexHull ℝ _ (Set.mem_insert A _)⟩
/-- The underlying carrier set of `triangleBody A B C` is `convexHull ℝ {A, B, C}`. -/
@[simp] theorem coe_triangleBody (A B C : EuclideanSpace ℝ (Fin 2)) :
    (triangleBody A B C : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ {A, B, C} := by rfl
private noncomputable def bary1 (A B C x : E₂) : ℝ :=
  det2 (C - B) (x - B) / det2 (B - A) (C - A)
private noncomputable def bary2 (A B C x : E₂) : ℝ :=
  det2 (x - A) (C - A) / det2 (B - A) (C - A)
private noncomputable def bary3 (A B C x : E₂) : ℝ :=
  det2 (B - A) (x - A) / det2 (B - A) (C - A)

private lemma bary_sum_one {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) (x : E₂) :
    bary1 A B C x + bary2 A B C x + bary3 A B C x = 1 := by
  simp only [bary1, bary2, bary3, ← add_div]
  rw [div_eq_iff hdet]
  simp only [one_mul, det2, PiLp.sub_apply]; ring

private lemma bary_combo {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) (x : E₂) :
    bary1 A B C x • A + bary2 A B C x • B + bary3 A B C x • C = x := by
  ext i; fin_cases i <;>
    (simp only [Fin.zero_eta, Fin.mk_one, bary1, bary2, bary3, PiLp.add_apply,
       PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← add_div]
     rw [div_eq_iff hdet]
     simp only [det2, PiLp.sub_apply]; ring)

private lemma bary_affine_combo (A B C x y : E₂) (t : ℝ) :
    bary1 A B C ((1 - t) • x + t • y) = (1 - t) * bary1 A B C x + t * bary1 A B C y ∧
    bary2 A B C ((1 - t) • x + t • y) = (1 - t) * bary2 A B C x + t * bary2 A B C y ∧
    bary3 A B C ((1 - t) • x + t • y) = (1 - t) * bary3 A B C x + t * bary3 A B C y := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [bary1, bary2, bary3, det2, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;>
    ring

private lemma bary_vertices {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) :
    bary1 A B C A = 1 ∧ bary2 A B C A = 0 ∧ bary3 A B C A = 0 ∧
    bary1 A B C B = 0 ∧ bary2 A B C B = 1 ∧ bary3 A B C B = 0 ∧
    bary1 A B C C = 0 ∧ bary2 A B C C = 0 ∧ bary3 A B C C = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [bary1, bary2, bary3]; rw [div_eq_iff hdet]
     simp only [one_mul, zero_mul, det2, PiLp.sub_apply])
  all_goals ring

private lemma continuous_bary {A B C : E₂} :
    Continuous (bary1 A B C) ∧ Continuous (bary2 A B C) ∧ Continuous (bary3 A B C) := by
  have hc0 : Continuous fun x : E₂ ↦ x 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  have hc1 : Continuous fun x : E₂ ↦ x 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  refine ⟨?_, ?_, ?_⟩
  · unfold bary1 det2; simp only [PiLp.sub_apply]; fun_prop
  · unfold bary2 det2; simp only [PiLp.sub_apply]; fun_prop
  · unfold bary3 det2; simp only [PiLp.sub_apply]; fun_prop

private lemma mem_triangleBody_iff {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) (x : E₂) :
    x ∈ (triangleBody A B C : Set E₂) ↔
      0 ≤ bary1 A B C x ∧ 0 ≤ bary2 A B C x ∧ 0 ≤ bary3 A B C x := by
  constructor
  · intro hx
    let S : Set E₂ := {y | 0 ≤ bary1 A B C y ∧ 0 ≤ bary2 A B C y ∧ 0 ≤ bary3 A B C y}
    have hconv : Convex ℝ S := by
      intro u hu v hv a b ha hb hab
      have hba : (1 - b) • u + b • v = a • u + b • v := by
        have : 1 - b = a := by linarith
        rw [this]
      rw [← hba]
      obtain ⟨h1, h2, h3⟩ := bary_affine_combo A B C u v b
      have ha' : a = 1 - b := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [h1, ← ha']; exact add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1)
      · rw [h2, ← ha']; exact add_nonneg (mul_nonneg ha hu.2.1) (mul_nonneg hb hv.2.1)
      · rw [h3, ← ha']; exact add_nonneg (mul_nonneg ha hu.2.2) (mul_nonneg hb hv.2.2)
    have hsub : ({A, B, C} : Set E₂) ⊆ S := by
      obtain ⟨hA1, hA2, hA3, hB1, hB2, hB3, hC1, hC2, hC3⟩ := bary_vertices hdet
      intro y hy
      rcases hy with rfl | rfl | rfl <;> simp [S, hA1, hA2, hA3, hB1, hB2, hB3, hC1, hC2, hC3]
    exact convexHull_min hsub hconv hx
  · rintro ⟨h1, h2, h3⟩
    have hsum := bary_sum_one hdet x
    have hcomb := bary_combo hdet x
    have hA : A ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ (by simp)
    have hB : B ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ (by simp)
    have hC : C ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ (by simp)
    have hBC : bary2 A B C x • B + bary3 A B C x • C ∈
        (bary2 A B C x + bary3 A B C x) • (triangleBody A B C : Set E₂) := by
      by_cases h23 : bary2 A B C x + bary3 A B C x = 0
      · have hb2 : bary2 A B C x = 0 := by linarith
        have hb3 : bary3 A B C x = 0 := by linarith
        exact ⟨A, hA, by simp [hb2, hb3]⟩
      · have hpos : 0 < bary2 A B C x + bary3 A B C x := lt_of_le_of_ne (by linarith) (Ne.symm h23)
        refine ⟨(bary2 A B C x / (bary2 A B C x + bary3 A B C x)) • B +
            (bary3 A B C x / (bary2 A B C x + bary3 A B C x)) • C, ?_, ?_⟩
        · refine (triangleBody A B C).convex hB hC
            (div_nonneg h2 hpos.le) (div_nonneg h3 hpos.le) ?_
          field_simp [h23]
        · simp only [smul_add, smul_smul, mul_div_cancel₀ _ h23]
    rcases hBC with ⟨y, hy, hy_eq⟩
    dsimp only at hy_eq
    have hcomb' : x = bary1 A B C x • A + (bary2 A B C x + bary3 A B C x) • y := by
      rw [hy_eq, ← add_assoc]; exact hcomb.symm
    rw [hcomb']
    exact (triangleBody A B C).convex hA hy h1 (by linarith) (by linarith)

private lemma mem_interior_triangleBody_iff {A B C : E₂}
    (hdet : det2 (B - A) (C - A) ≠ 0) (x : E₂) :
    x ∈ interior (triangleBody A B C : Set E₂) ↔
      0 < bary1 A B C x ∧ 0 < bary2 A B C x ∧ 0 < bary3 A B C x := by
  constructor
  · intro hx
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx
    obtain ⟨r, hr0, hball⟩ := hx
    obtain ⟨hA1, hA2, hA3, hB1, hB2, hB3, hC1, hC2, hC3⟩ := bary_vertices hdet
    have hstep : ∀ V : E₂, V ∈ ({A, B, C} : Set E₂) →
        (1 - (- (r / (2 * (‖V - x‖ + 1))))) • x + (- (r / (2 * (‖V - x‖ + 1)))) • V ∈
          (triangleBody A B C : Set E₂) := by
      intro V _
      refine hball ?_
      rw [Metric.mem_ball, dist_eq_norm]
      set t : ℝ := r / (2 * (‖V - x‖ + 1))
      have ht0 : 0 < t := div_pos hr0 (by positivity)
      have hdiff : (1 - -t) • x + -t • V - x = (-t) • (V - x) := by module
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
      have hlt : ‖V - x‖ / (‖V - x‖ + 1) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      calc t * ‖V - x‖ = (r / 2) * (‖V - x‖ / (‖V - x‖ + 1)) := by
            simp only [t]; field_simp
        _ < (r / 2) * 1 := by gcongr
        _ < r := by linarith
    have hyA := (mem_triangleBody_iff hdet _).mp (hstep A (by simp))
    have hyB := (mem_triangleBody_iff hdet _).mp (hstep B (by simp))
    have hyC := (mem_triangleBody_iff hdet _).mp (hstep C (by simp))
    obtain ⟨h1A, _, _⟩ := bary_affine_combo A B C x A (-(r / (2 * (‖A - x‖ + 1))))
    obtain ⟨_, h2B, _⟩ := bary_affine_combo A B C x B (-(r / (2 * (‖B - x‖ + 1))))
    obtain ⟨_, _, h3C⟩ := bary_affine_combo A B C x C (-(r / (2 * (‖C - x‖ + 1))))
    have htA : 0 < r / (2 * (‖A - x‖ + 1)) := div_pos hr0 (by positivity)
    have htB : 0 < r / (2 * (‖B - x‖ + 1)) := div_pos hr0 (by positivity)
    have htC : 0 < r / (2 * (‖C - x‖ + 1)) := div_pos hr0 (by positivity)
    rw [h1A, hA1] at hyA
    rw [h2B, hB2] at hyB
    rw [h3C, hC3] at hyC
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨hc1, hc2, hc3⟩ := continuous_bary (A := A) (B := B) (C := C)
    let U : Set E₂ := {y | 0 < bary1 A B C y ∧ 0 < bary2 A B C y ∧ 0 < bary3 A B C y}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const hc1).inter
        ((isOpen_lt continuous_const hc2).inter (isOpen_lt continuous_const hc3))
    have hU_sub : U ⊆ (triangleBody A B C : Set E₂) := fun y hy ↦
      (mem_triangleBody_iff hdet y).mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
    exact mem_interior.mpr ⟨U, hU_sub, hU_open, ⟨h1, h2, h3⟩⟩

private lemma nonempty_interior_triangleBody {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) :
    (interior (triangleBody A B C : Set E₂)).Nonempty := by
  refine ⟨(1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C, ?_⟩
  rw [mem_interior_triangleBody_iff hdet]
  have h1 : bary1 A B C ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
    unfold bary1; rw [div_eq_iff hdet]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h2 : bary2 A B C ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
    unfold bary2; rw [div_eq_iff hdet]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have h3 : bary3 A B C ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
    unfold bary3; rw [div_eq_iff hdet]
    simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
  rw [h1, h2, h3]; norm_num

private lemma mem_segment_BC_iff {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) (x : E₂) :
    x ∈ segment ℝ B C ↔ x ∈ (triangleBody A B C : Set E₂) ∧ bary1 A B C x = 0 := by
  rw [segment_eq_image, mem_triangleBody_iff hdet]
  obtain ⟨_, _, _, hB1, hB2, hB3, hC1, hC2, hC3⟩ := bary_vertices hdet
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨h1, h2, h3⟩ := bary_affine_combo A B C B C t
    rw [hB1, hC1] at h1; rw [hB2, hC2] at h2; rw [hB3, hC3] at h3
    rcases ht with ⟨ht0, ht1⟩
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨_, h2, h3⟩, h1⟩
    refine ⟨bary3 A B C x, ⟨h3, by have := bary_sum_one hdet x; linarith⟩, ?_⟩
    have hcomb := bary_combo hdet x
    have hsum := bary_sum_one hdet x
    have hb2 : bary2 A B C x = 1 - bary3 A B C x := by linarith
    rw [h1, hb2, zero_smul, zero_add] at hcomb
    exact hcomb

private lemma triangleBody_perm_set {X Y Z A B C : E₂}
    (hset : ({X, Y, Z} : Set E₂) = {A, B, C}) :
    triangleBody X Y Z = triangleBody A B C := by
  ext x; simp only [triangleBody, hset]

private lemma frontier_triangleBody_eq {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) :
    frontier (triangleBody A B C : Set E₂) =
      segment ℝ B C ∪ segment ℝ C A ∪ segment ℝ A B := by
  have hdet_BCA : det2 (C - B) (A - B) ≠ 0 := by
    have : det2 (C - B) (A - B) = det2 (B - A) (C - A) := by simp [det2]; ring
    rwa [this]
  have hdet_CAB : det2 (A - C) (B - C) ≠ 0 := by
    have : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by simp [det2]; ring
    rwa [this]
  have htri_BCA : triangleBody B C A = triangleBody A B C :=
    triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  have htri_CAB : triangleBody C A B = triangleBody A B C :=
    triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  rw [(triangleBody A B C).isCompact.isClosed.frontier_eq]
  ext x
  simp only [Set.mem_sdiff, Set.mem_union]
  rw [mem_segment_BC_iff hdet, mem_segment_BC_iff hdet_BCA, mem_segment_BC_iff hdet_CAB]
  simp only [htri_BCA, htri_CAB, mem_triangleBody_iff hdet, mem_interior_triangleBody_iff hdet]
  have hb2_eq : bary1 B C A x = bary2 A B C x := by
    simp only [bary1, bary2, det2, PiLp.sub_apply]; ring
  have hb3_eq : bary1 C A B x = bary3 A B C x := by
    simp only [bary1, bary3, det2, PiLp.sub_apply]; ring
  rw [hb2_eq, hb3_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, hnot⟩
    by_cases h10 : bary1 A B C x = 0
    · exact Or.inl (Or.inl ⟨⟨h1, h2, h3⟩, h10⟩)
    · by_cases h20 : bary2 A B C x = 0
      · exact Or.inl (Or.inr ⟨⟨h1, h2, h3⟩, h20⟩)
      · have h30 : bary3 A B C x = 0 := by
          by_contra h30
          exact hnot ⟨lt_of_le_of_ne h1 (Ne.symm h10),
            lt_of_le_of_ne h2 (Ne.symm h20), lt_of_le_of_ne h3 (Ne.symm h30)⟩
        exact Or.inr ⟨⟨h1, h2, h3⟩, h30⟩
  · rintro ((⟨hK, h0⟩ | ⟨hK, h0⟩) | ⟨hK, h0⟩) <;> refine ⟨hK, ?_⟩ <;> intro hpos <;> linarith

private lemma extremePoints_triangleBody_eq {A B C : E₂} (hdet : det2 (B - A) (C - A) ≠ 0) :
    (triangleBody A B C : Set E₂).extremePoints ℝ = {A, B, C} := by
  apply Subset.antisymm
  · exact extremePoints_convexHull_subset
  · intro V hV
    obtain ⟨hA1, hA2, hA3, hB1, hB2, hB3, hC1, hC2, hC3⟩ := bary_vertices hdet
    have hmem : V ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ hV
    rw [mem_extremePoints]
    refine ⟨hmem, fun x hx y hy hVxy ↦ ?_⟩
    rw [openSegment_eq_image] at hVxy
    rcases hVxy with ⟨t, ⟨ht0, ht1⟩, htxy⟩
    dsimp only at htxy
    obtain ⟨hx1, hx2, hx3⟩ := (mem_triangleBody_iff hdet x).mp hx
    obtain ⟨hy1, hy2, hy3⟩ := (mem_triangleBody_iff hdet y).mp hy
    obtain ⟨hc1, hc2, hc3⟩ := bary_affine_combo A B C x y t
    simp only [mem_insert_iff, mem_singleton_iff] at hV
    rcases hV with hV | hV | hV
    · have h1 : (1 - t) * bary1 A B C x + t * bary1 A B C y = 1 := by
        rw [← hc1, htxy, hV, hA1]
      have hx1_le : bary1 A B C x ≤ 1 := by linarith [bary_sum_one hdet x]
      have hy1_le : bary1 A B C y ≤ 1 := by linarith [bary_sum_one hdet y]
      have hx1_eq : bary1 A B C x = 1 := by nlinarith
      have hy1_eq : bary1 A B C y = 1 := by nlinarith
      have hx_eq : x = A := by
        have hx20 : bary2 A B C x = 0 := by linarith [bary_sum_one hdet x]
        have hx30 : bary3 A B C x = 0 := by linarith [bary_sum_one hdet x]
        have hc := bary_combo hdet x; rw [hx1_eq, hx20, hx30] at hc; simpa using hc.symm
      have hy_eq : y = A := by
        have hy20 : bary2 A B C y = 0 := by linarith [bary_sum_one hdet y]
        have hy30 : bary3 A B C y = 0 := by linarith [bary_sum_one hdet y]
        have hc := bary_combo hdet y; rw [hy1_eq, hy20, hy30] at hc; simpa using hc.symm
      exact ⟨hx_eq.trans hV.symm, hy_eq.trans hV.symm⟩
    · have h2 : (1 - t) * bary2 A B C x + t * bary2 A B C y = 1 := by
        rw [← hc2, htxy, hV, hB2]
      have hx2_le : bary2 A B C x ≤ 1 := by linarith [bary_sum_one hdet x]
      have hy2_le : bary2 A B C y ≤ 1 := by linarith [bary_sum_one hdet y]
      have hx2_eq : bary2 A B C x = 1 := by nlinarith
      have hy2_eq : bary2 A B C y = 1 := by nlinarith
      have hx_eq : x = B := by
        have hx10 : bary1 A B C x = 0 := by linarith [bary_sum_one hdet x]
        have hx30 : bary3 A B C x = 0 := by linarith [bary_sum_one hdet x]
        have hc := bary_combo hdet x; rw [hx10, hx2_eq, hx30] at hc; simpa using hc.symm
      have hy_eq : y = B := by
        have hy10 : bary1 A B C y = 0 := by linarith [bary_sum_one hdet y]
        have hy30 : bary3 A B C y = 0 := by linarith [bary_sum_one hdet y]
        have hc := bary_combo hdet y; rw [hy10, hy2_eq, hy30] at hc; simpa using hc.symm
      exact ⟨hx_eq.trans hV.symm, hy_eq.trans hV.symm⟩
    · have h3 : (1 - t) * bary3 A B C x + t * bary3 A B C y = 1 := by
        rw [← hc3, htxy, hV, hC3]
      have hx3_le : bary3 A B C x ≤ 1 := by linarith [bary_sum_one hdet x]
      have hy3_le : bary3 A B C y ≤ 1 := by linarith [bary_sum_one hdet y]
      have hx3_eq : bary3 A B C x = 1 := by nlinarith
      have hy3_eq : bary3 A B C y = 1 := by nlinarith
      have hx_eq : x = C := by
        have hx10 : bary1 A B C x = 0 := by linarith [bary_sum_one hdet x]
        have hx20 : bary2 A B C x = 0 := by linarith [bary_sum_one hdet x]
        have hc := bary_combo hdet x; rw [hx10, hx20, hx3_eq] at hc; simpa using hc.symm
      have hy_eq : y = C := by
        have hy10 : bary1 A B C y = 0 := by linarith [bary_sum_one hdet y]
        have hy20 : bary2 A B C y = 0 := by linarith [bary_sum_one hdet y]
        have hc := bary_combo hdet y; rw [hy10, hy20, hy3_eq] at hc; simpa using hc.symm
      exact ⟨hx_eq.trans hV.symm, hy_eq.trans hV.symm⟩

private lemma dist_le_max_vertices_triangle {A B C O x : E₂}
    (hdet : det2 (B - A) (C - A) ≠ 0) (hx : x ∈ (triangleBody A B C : Set E₂)) :
    dist O x ≤ max (dist O A) (max (dist O B) (dist O C)) := by
  obtain ⟨h1, h2, h3⟩ := (mem_triangleBody_iff hdet x).mp hx
  have hsum := bary_sum_one hdet x
  have hcomb := bary_combo hdet x
  have hdiff : O - x =
      bary1 A B C x • (O - A) + bary2 A B C x • (O - B) + bary3 A B C x • (O - C) := by
    calc O - x = (bary1 A B C x + bary2 A B C x + bary3 A B C x) • O -
          (bary1 A B C x • A + bary2 A B C x • B + bary3 A B C x • C) := by
            rw [hsum, one_smul, hcomb]
      _ = _ := by module
  rw [dist_eq_norm, hdiff]
  set M := max (dist O A) (max (dist O B) (dist O C))
  have hMA : ‖O - A‖ ≤ M := by rw [← dist_eq_norm]; exact le_max_left _ _
  have hMB : ‖O - B‖ ≤ M := by
    rw [← dist_eq_norm]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hMC : ‖O - C‖ ≤ M := by
    rw [← dist_eq_norm]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  calc ‖bary1 A B C x • (O - A) + bary2 A B C x • (O - B) + bary3 A B C x • (O - C)‖
      ≤ ‖bary1 A B C x • (O - A) + bary2 A B C x • (O - B)‖ + ‖bary3 A B C x • (O - C)‖ :=
          norm_add_le _ _
    _ ≤ (‖bary1 A B C x • (O - A)‖ + ‖bary2 A B C x • (O - B)‖) + ‖bary3 A B C x • (O - C)‖ := by
          gcongr; exact norm_add_le _ _
    _ = bary1 A B C x * ‖O - A‖ + bary2 A B C x * ‖O - B‖ + bary3 A B C x * ‖O - C‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg h1,
            Real.norm_of_nonneg h2, Real.norm_of_nonneg h3]
    _ ≤ bary1 A B C x * M + bary2 A B C x * M + bary3 A B C x * M := by gcongr
    _ = M := by linear_combination M * hsum

private lemma poleDiam_triangle_openSegment_BC {A B C O : E₂}
    (hdet : det2 (B - A) (C - A) ≠ 0) (hO : O ∈ openSegment ℝ B C) :
    poleDiam (triangleBody A B C) O = max (dist B C) (dist O A) := by
  have hBC_ne : B ≠ C := fun h ↦ hdet (by rw [h]; simp [det2]; ring)
  rw [openSegment_eq_image] at hO
  rcases hO with ⟨t, ⟨ht0, ht1⟩, hO_eq⟩
  dsimp only at hO_eq
  subst hO_eq
  set O' := (1 - t) • B + t • C
  have hK_B : B ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ (by simp)
  have hK_C : C ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ (by simp)
  have hK_A : A ∈ (triangleBody A B C : Set E₂) := subset_convexHull ℝ _ (by simp)
  have hK_O' : O' ∈ (triangleBody A B C : Set E₂) :=
    (triangleBody A B C).convex hK_B hK_C (by linarith) ht0.le (by ring)
  have hBC0 : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC_ne)
  have hOB : dist O' B < dist B C := by
    rw [dist_eq_norm, dist_eq_norm]
    have : O' - B = (-t) • (B - C) := by simp only [O']; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    nlinarith
  have hOC : dist O' C < dist B C := by
    rw [dist_eq_norm, dist_eq_norm]
    have : O' - C = (1 - t) • (B - C) := by simp only [O']; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  apply le_antisymm
  · rw [poleDiam_def]
    refine csSup_le ⟨0, O', hK_O', O', hK_O', ⟨0, by simp⟩, by simp⟩ ?_
    rintro _ ⟨x, hx, y, hy, ⟨s, hs⟩, rfl⟩
    have hx_bound : dist O' x ≤ max (dist B C) (dist O' A) := by
      calc dist O' x ≤ max (dist O' A) (max (dist O' B) (dist O' C)) :=
            dist_le_max_vertices_triangle hdet hx
        _ ≤ max (dist B C) (dist O' A) := by
            rw [max_comm]; gcongr; exact max_le hOB.le hOC.le
    have hy_bound : dist O' y ≤ max (dist B C) (dist O' A) := by
      calc dist O' y ≤ max (dist O' A) (max (dist O' B) (dist O' C)) :=
            dist_le_max_vertices_triangle hdet hy
        _ ≤ max (dist B C) (dist O' A) := by
            rw [max_comm]; gcongr; exact max_le hOB.le hOC.le
    rcases lt_trichotomy s 0 with hs_neg | rfl | hs_pos
    · have h1s : 1 - s > 1 := by linarith
      have hx_eq : x - y = (1 / (1 - s)) • (O' - y) := by
        have : O' - y = (1 - s) • (x - y) := by rw [hs]; module
        rw [this, smul_smul, one_div_mul_cancel (by linarith), one_smul]
      rw [hx_eq, norm_smul, Real.norm_of_nonneg (by positivity), ← dist_eq_norm]
      calc (1 / (1 - s)) * dist O' y ≤ 1 * dist O' y := by
            gcongr; rw [div_le_one (by linarith)]; linarith
        _ = dist O' y := one_mul _
        _ ≤ max (dist B C) (dist O' A) := hy_bound
    · have : O' = x := by simpa using hs
      rw [← this, ← dist_eq_norm]; exact hy_bound
    · rcases lt_trichotomy s 1 with hs1 | rfl | hs_gt1
      · obtain ⟨_, _, _, hB1, _, _, hC1, _, _⟩ := bary_vertices hdet
        have hO1 : bary1 A B C O' = 0 := by
          obtain ⟨h1, _, _⟩ := bary_affine_combo A B C B C t
          rw [h1, hB1, hC1]; ring
        obtain ⟨h1, _, _⟩ := bary_affine_combo A B C x y s
        rw [← hs, hO1] at h1
        obtain ⟨hx1, _, _⟩ := (mem_triangleBody_iff hdet x).mp hx
        obtain ⟨hy1, _, _⟩ := (mem_triangleBody_iff hdet y).mp hy
        have hx10 : bary1 A B C x = 0 := by nlinarith
        have hy10 : bary1 A B C y = 0 := by nlinarith
        have hx_seg := (mem_segment_BC_iff hdet x).mpr ⟨hx, hx10⟩
        have hy_seg := (mem_segment_BC_iff hdet y).mpr ⟨hy, hy10⟩
        rcases segment_eq_image ℝ B C ▸ hx_seg with ⟨u, hu, rfl⟩
        rcases segment_eq_image ℝ B C ▸ hy_seg with ⟨v, hv, rfl⟩
        have hdiff : ((1 - u) • B + u • C) - ((1 - v) • B + v • C) = (v - u) • (B - C) := by
          module
        rw [hdiff, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have habs : |v - u| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1, hu.2, hv.1, hv.2],
          by linarith [hu.1, hu.2, hv.1, hv.2]⟩
        calc |v - u| * dist B C ≤ 1 * dist B C := by gcongr
          _ = dist B C := one_mul _
          _ ≤ max (dist B C) (dist O' A) := le_max_left _ _
      · have : O' = y := by simpa using hs
        rw [← this, norm_sub_rev, ← dist_eq_norm]; exact hx_bound
      · have hy_eq : x - y = (1 / s) • (x - O') := by
          have : x - O' = s • (x - y) := by rw [hs]; module
          rw [this, smul_smul, one_div_mul_cancel (by linarith), one_smul]
        rw [hy_eq, norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev, ← dist_eq_norm]
        calc (1 / s) * dist O' x ≤ 1 * dist O' x := by
              gcongr; rw [div_le_one (by linarith)]; linarith
          _ = dist O' x := one_mul _
          _ ≤ max (dist B C) (dist O' A) := hx_bound
  · apply max_le
    · rw [dist_eq_norm]
      exact le_poleDiam_of_mem (triangleBody A B C)
        (O := (1 - t) • B + t • C) hK_B hK_C (t := t) rfl
    · rw [dist_eq_norm]
      exact le_poleDiam_of_mem (triangleBody A B C) (O := O') hK_O' hK_A (t := (0 : ℝ)) (by simp)

private lemma continuousAt_triangle_openSegment_BC_iff {A B C O : E₂}
    (hdet : det2 (B - A) (C - A) ≠ 0) (hO : O ∈ openSegment ℝ B C) :
    ContinuousAt (poleDiam (triangleBody A B C)) O ↔ dist B C ≤ dist O A := by
  have hBC_ne : B ≠ C := fun h ↦ hdet (by rw [h]; simp [det2]; ring)
  have hO_fr : O ∈ frontier (triangleBody A B C : Set E₂) := by
    rw [frontier_triangleBody_eq hdet]
    exact Or.inl (Or.inl (openSegment_subset_segment ℝ B C hO))
  rw [continuousAt_frontier_poleDiam_iff (nonempty_interior_triangleBody hdet) hO_fr,
    poleDiam_triangle_openSegment_BC hdet hO]
  have hO_im := hO
  rw [openSegment_eq_image] at hO_im
  rcases hO_im with ⟨t, ⟨ht0, ht1⟩, hO_eq⟩
  dsimp only at hO_eq
  subst hO_eq
  set O' := (1 - t) • B + t • C
  have hBC0 : 0 < ‖B - C‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC_ne)
  have hOB : dist O' B < dist B C := by
    rw [dist_eq_norm, dist_eq_norm]
    have : O' - B = (-t) • (B - C) := by simp only [O']; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    nlinarith
  have hOC : dist O' C < dist B C := by
    rw [dist_eq_norm, dist_eq_norm]
    have : O' - C = (1 - t) • (B - C) := by simp only [O']; module
    rw [this, norm_smul, Real.norm_of_nonneg (by linarith)]
    nlinarith
  constructor
  · rintro ⟨P, hP_fr, hP_eq⟩
    have hP_mem : P ∈ (triangleBody A B C : Set E₂) :=
      (triangleBody A B C).isClosed.closure_eq ▸ hP_fr.1
    have hP_ext : P ∈ ({A, B, C} : Set E₂) := by
      rw [← extremePoints_triangleBody_eq hdet]
      exact extremePoint_of_frontier_poleDiam_eq hO_fr hP_mem
        (by rw [poleDiam_triangle_openSegment_BC hdet hO]; exact hP_eq)
    rw [← dist_eq_norm] at hP_eq
    simp only [mem_insert_iff, mem_singleton_iff] at hP_ext
    rcases hP_ext with hP_eq' | hP_eq' | hP_eq'
    · rw [← hP_eq', ← hP_eq]; exact le_max_left _ _
    · exfalso; rw [hP_eq'] at hP_eq; linarith [le_max_left (dist B C) (dist O' A)]
    · exfalso; rw [hP_eq'] at hP_eq; linarith [le_max_left (dist B C) (dist O' A)]
  · intro hle
    refine ⟨A, ?_, ?_⟩
    · rw [frontier_triangleBody_eq hdet]; exact Or.inr (left_mem_segment ℝ A B)
    · rw [← dist_eq_norm, max_eq_right hle]

/-- **Example 8** (`arXiv:2406.12537`, Section 3, lines 442–445): for a non-degenerate triangle
$K = \triangle ABC$ in $\mathbb{R}^2$, the set of points on $\partial K$ at which $e_K$ is
continuous reduces to $\{A, B, C\}$ if and only if $\triangle ABC$ is equilateral. -/
theorem triangle_frontier_continuousAt_poleDiam_iff_equilateral
    {A B C : EuclideanSpace ℝ (Fin 2)} (hABC : AffineIndependent ℝ ![A, B, C]) :
    {O ∈ frontier (triangleBody A B C : Set (EuclideanSpace ℝ (Fin 2))) |
        ContinuousAt (poleDiam (triangleBody A B C)) O} = ({A, B, C} : Set _) ↔
      dist A B = dist B C ∧ dist B C = dist C A := by
  have hdet := det2_sub_ne_zero_of_affineIndependent hABC
  have hdet_BCA : det2 (C - B) (A - B) ≠ 0 := by
    have : det2 (C - B) (A - B) = det2 (B - A) (C - A) := by simp [det2]; ring
    rwa [this]
  have hdet_CAB : det2 (A - C) (B - C) ≠ 0 := by
    have : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by simp [det2]; ring
    rwa [this]
  have htri_BCA : triangleBody B C A = triangleBody A B C :=
    triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  have htri_CAB : triangleBody C A B = triangleBody A B C :=
    triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
  have hext_sub : ({A, B, C} : Set E₂) ⊆
      {O ∈ frontier (triangleBody A B C : Set E₂) |
        ContinuousAt (poleDiam (triangleBody A B C)) O} := by
    intro V hV
    have hV_ext : V ∈ (triangleBody A B C : Set E₂).extremePoints ℝ := by
      rwa [extremePoints_triangleBody_eq hdet]
    have hV_fr : V ∈ frontier (triangleBody A B C : Set E₂) := by
      rw [frontier_triangleBody_eq hdet]
      simp only [mem_insert_iff, mem_singleton_iff] at hV
      rcases hV with hV | hV | hV
      · rw [hV]; exact Or.inr (left_mem_segment ℝ A B)
      · rw [hV]; exact Or.inl (Or.inl (left_mem_segment ℝ B C))
      · rw [hV]; exact Or.inl (Or.inr (left_mem_segment ℝ C A))
    exact ⟨hV_fr, continuousAt_extremePoint_poleDiam (nonempty_interior_triangleBody hdet) hV_ext⟩
  have hstrict_seg : ∀ {X Y Z : E₂}, det2 (Y - X) (Z - X) ≠ 0 →
      dist X Y = dist X Z → ∀ O ∈ openSegment ℝ Y Z, dist O X < dist X Y := by
    intro X Y Z hdet' hXY O hO
    rw [openSegment_eq_image] at hO
    rcases hO with ⟨t, ⟨ht0, ht1⟩, hO_eq⟩; dsimp only at hO_eq; subst hO_eq
    set v : E₂ := (1 - t) • (Y - X)
    set w : E₂ := t • (Z - X)
    have hdiff : ((1 - t) • Y + t • Z) - X = v + w := by simp only [v, w]; module
    rw [dist_eq_norm, dist_eq_norm, hdiff, norm_sub_rev X Y]
    have hlag : (‖v‖ * ‖w‖) ^ 2 - (inner ℝ v w) ^ 2 = (det2 v w) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, det2]; ring
    have hdet_vw : det2 v w ≠ 0 := by
      have : det2 v w = ((1 - t) * t) * det2 (Y - X) (Z - X) := by
        simp only [v, w, det2, PiLp.smul_apply, smul_eq_mul]; ring
      rw [this]; exact mul_ne_zero (by positivity) hdet'
    have hcs : inner ℝ v w < ‖v‖ * ‖w‖ := by
      have hpos : 0 < (det2 v w) ^ 2 := sq_pos_of_ne_zero hdet_vw
      have hvw0 : 0 ≤ ‖v‖ * ‖w‖ := mul_nonneg (norm_nonneg v) (norm_nonneg w)
      nlinarith
    have hsq_lt : ‖v + w‖ ^ 2 < (‖v‖ + ‖w‖) ^ 2 := by rw [norm_add_sq_real]; linarith
    have hlt : ‖v + w‖ < ‖v‖ + ‖w‖ := by
      nlinarith [norm_nonneg (v + w), norm_nonneg v, norm_nonneg w]
    have hv_norm : ‖v‖ = (1 - t) * ‖Y - X‖ := by
      simp only [v, norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1 - t)]
    have hw_norm : ‖w‖ = t * ‖Y - X‖ := by
      have hXZ : ‖Z - X‖ = ‖Y - X‖ := by
        rw [norm_sub_rev Z X, norm_sub_rev Y X]; simpa [dist_eq_norm] using hXY.symm
      simp only [w, norm_smul, Real.norm_of_nonneg ht0.le, hXZ]
    linarith
  have hseg_open : ∀ {U V W : E₂}, W ∈ segment ℝ U V → W ≠ U → W ≠ V →
      W ∈ openSegment ℝ U V := by
    intro U V W hW hWU hWV
    rw [segment_eq_image] at hW
    rcases hW with ⟨t, ⟨ht0, ht1⟩, hW_eq⟩
    dsimp only at hW_eq
    have ht0_ne : t ≠ 0 := by rintro rfl; exact hWU (by simpa using hW_eq.symm)
    have ht1_ne : t ≠ 1 := by rintro rfl; exact hWV (by simpa using hW_eq.symm)
    rw [openSegment_eq_image]
    exact ⟨t, ⟨lt_of_le_of_ne ht0 (Ne.symm ht0_ne), lt_of_le_of_ne ht1 ht1_ne⟩, hW_eq⟩
  constructor
  · intro heq
    by_contra hnot_eq
    have hex_short : ∃ X Y Z : E₂,
        triangleBody X Y Z = triangleBody A B C ∧
        det2 (Y - X) (Z - X) ≠ 0 ∧
        dist Y Z ≤ dist X Y ∧ dist Y Z < dist X Z := by
      have hdet_ACB : det2 (C - A) (B - A) ≠ 0 := by
        have : det2 (C - A) (B - A) = -det2 (B - A) (C - A) := det2_anticomm _ _
        simp [this, hdet]
      have hdet_BAC : det2 (A - B) (C - B) ≠ 0 := by
        have : det2 (A - B) (C - B) = -det2 (C - B) (A - B) := det2_anticomm _ _
        simp [this, hdet_BCA]
      have hdet_CBA : det2 (B - C) (A - C) ≠ 0 := by
        have : det2 (B - C) (A - C) = -det2 (A - C) (B - C) := det2_anticomm _ _
        simp [this, hdet_CAB]
      have htri_ACB : triangleBody A C B = triangleBody A B C :=
        triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
      have htri_BAC : triangleBody B A C = triangleBody A B C :=
        triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
      have htri_CBA : triangleBody C B A = triangleBody A B C :=
        triangleBody_perm_set (by ext z; simp only [mem_insert_iff, mem_singleton_iff]; tauto)
      by_cases h1 : dist B C ≤ dist A B ∧ dist B C ≤ dist C A
      · by_cases hlt : dist B C < dist C A
        · exact ⟨A, B, C, rfl, hdet,
            by simpa [dist_comm] using h1.1, by simpa [dist_comm] using hlt⟩
        · have hlt' : dist B C < dist A B := by
            have : dist B C = dist C A := le_antisymm h1.2 (not_lt.mp hlt)
            by_contra hle'
            exact hnot_eq ⟨by linarith [h1.1, not_lt.mp hle'], this⟩
          exact ⟨A, C, B, htri_ACB, hdet_ACB,
            by rw [dist_comm C B, dist_comm A C]; exact h1.2,
            by simpa [dist_comm] using hlt'⟩
      · by_cases h2 : dist C A ≤ dist A B ∧ dist C A ≤ dist B C
        · by_cases hlt : dist C A < dist A B
          · exact ⟨B, C, A, htri_BCA, hdet_BCA, by simpa [dist_comm] using h2.2,
              by simpa [dist_comm] using hlt⟩
          · have hlt' : dist C A < dist B C := by
              have : dist C A = dist A B := le_antisymm h2.1 (not_lt.mp hlt)
              by_contra hle'
              have hbc : dist B C = dist C A := (le_antisymm h2.2 (not_lt.mp hle')).symm
              exact hnot_eq ⟨this.symm.trans hbc.symm, hbc⟩
            exact ⟨B, A, C, htri_BAC, hdet_BAC,
              by rw [dist_comm A C, dist_comm B A]; exact h2.1,
              by simpa [dist_comm] using hlt'⟩
        · by_cases h3 : dist A B ≤ dist B C ∧ dist A B ≤ dist C A
          · by_cases hlt : dist A B < dist B C
            · exact ⟨C, A, B, htri_CAB, hdet_CAB,
                by simpa [dist_comm] using h3.2, by simpa [dist_comm] using hlt⟩
            · have hlt' : dist A B < dist C A := by
                have : dist A B = dist B C := le_antisymm h3.1 (not_lt.mp hlt)
                by_contra hle'
                exact hnot_eq ⟨this, this.symm.trans (le_antisymm h3.2 (not_lt.mp hle'))⟩
              exact ⟨C, B, A, htri_CBA, hdet_CBA,
                by simpa [dist_comm] using h3.1, by simpa [dist_comm] using hlt'⟩
          · exfalso
            by_cases hAB_BC : dist A B ≤ dist B C
            · have hCA_lt_AB : dist C A < dist A B := not_le.mp fun h ↦ h3 ⟨hAB_BC, h⟩
              exact h2 ⟨hCA_lt_AB.le, hCA_lt_AB.le.trans hAB_BC⟩
            · have hBC_lt_AB : dist B C < dist A B := not_le.mp hAB_BC
              by_cases hBC_CA : dist B C ≤ dist C A
              · exact h1 ⟨hBC_lt_AB.le, hBC_CA⟩
              · have hCA_lt_BC : dist C A < dist B C := not_le.mp hBC_CA
                exact h2 ⟨(hCA_lt_BC.trans hBC_lt_AB).le, hCA_lt_BC.le⟩
    obtain ⟨X, Y, Z, htri_eq, hdet', _, hYZ_lt⟩ := hex_short
    have hYZ_ne : Y ≠ Z := fun h ↦ hdet' (by rw [h]; simp [det2]; ring)
    have hYZ_pos : 0 < dist Y Z := dist_pos.mpr hYZ_ne
    set δ : ℝ := min (1 / 2) ((dist X Z - dist Y Z) / (2 * dist Y Z))
    have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos (sub_pos.mpr hYZ_lt) (by positivity))
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    set t : ℝ := 1 - δ
    have ht0 : 0 < t := by linarith
    have ht1 : t < 1 := by linarith
    set O : E₂ := (1 - t) • Y + t • Z
    have hO_open : O ∈ openSegment ℝ Y Z := by
      rw [openSegment_eq_image]
      exact ⟨t, ⟨ht0, ht1⟩, rfl⟩
    have hOZ : dist O Z = δ * dist Y Z := by
      rw [dist_eq_norm, dist_eq_norm]
      have : O - Z = δ • (Y - Z) := by simp only [O, t]; module
      rw [this, norm_smul, Real.norm_of_nonneg hδ0.le]
    have hδ_bound : δ * dist Y Z < dist X Z - dist Y Z := by
      have h1 : δ ≤ (dist X Z - dist Y Z) / (2 * dist Y Z) := min_le_right _ _
      calc δ * dist Y Z ≤ ((dist X Z - dist Y Z) / (2 * dist Y Z)) * dist Y Z := by gcongr
        _ = (dist X Z - dist Y Z) / 2 := by field_simp [hYZ_pos.ne']
        _ < dist X Z - dist Y Z := by linarith [sub_pos.mpr hYZ_lt]
    have hOX : dist Y Z ≤ dist O X := by
      have htri : dist X Z ≤ dist O X + dist O Z := by
        rw [dist_comm O X]; exact dist_triangle X O Z
      linarith
    have hO_cont : ContinuousAt (poleDiam (triangleBody A B C)) O := by
      rw [← htri_eq]
      exact (continuousAt_triangle_openSegment_BC_iff hdet' hO_open).mpr hOX
    have hO_fr : O ∈ frontier (triangleBody A B C : Set E₂) := by
      rw [← htri_eq, frontier_triangleBody_eq hdet']
      exact Or.inl (Or.inl (openSegment_subset_segment ℝ Y Z hO_open))
    have hO_mem : O ∈ ({A, B, C} : Set E₂) := by
      rw [← heq]; exact ⟨hO_fr, hO_cont⟩
    have hO_ne_Y : O ≠ Y := by
      intro h
      have h1 : t • (Z - Y) = 0 := by
        have : O - Y = t • (Z - Y) := by simp only [O]; module
        rw [← this, h, sub_self]
      rcases smul_eq_zero.mp h1 with ht_eq | hZY
      · linarith
      · exact hYZ_ne (sub_eq_zero.mp hZY).symm
    have hO_ne_Z : O ≠ Z := by
      intro h
      have h1 : (1 - t) • (Y - Z) = 0 := by
        have : O - Z = (1 - t) • (Y - Z) := by simp only [O]; module
        rw [← this, h, sub_self]
      rcases smul_eq_zero.mp h1 with ht_eq | hYZ
      · linarith
      · exact hYZ_ne (sub_eq_zero.mp hYZ)
    have hO_ne_X : O ≠ X := by
      intro h
      obtain ⟨hX1, _, _, hY1, _, _, hZ1, _, _⟩ := bary_vertices hdet'
      obtain ⟨h1, _, _⟩ := bary_affine_combo X Y Z Y Z t
      change bary1 X Y Z O = (1 - t) * bary1 X Y Z Y + t * bary1 X Y Z Z at h1
      rw [h, hX1, hY1, hZ1] at h1; linarith
    have hset_eq : ({A, B, C} : Set E₂) = {X, Y, Z} := by
      rw [← extremePoints_triangleBody_eq hdet, ← htri_eq, extremePoints_triangleBody_eq hdet']
    rw [hset_eq] at hO_mem
    simp only [mem_insert_iff, mem_singleton_iff] at hO_mem
    rcases hO_mem with hOX_eq | hOY_eq | hOZ_eq
    · exact hO_ne_X hOX_eq
    · exact hO_ne_Y hOY_eq
    · exact hO_ne_Z hOZ_eq
  · rintro ⟨hab, hbc⟩
    apply Subset.antisymm _ hext_sub
    intro O ⟨hO_fr, hO_cont⟩
    by_contra hO_not
    rw [frontier_triangleBody_eq hdet] at hO_fr
    rcases hO_fr with (hBC | hCA) | hAB
    · have hO_open : O ∈ openSegment ℝ B C :=
        hseg_open hBC (fun h ↦ hO_not (by simp [h])) (fun h ↦ hO_not (by simp [h]))
      have hle := (continuousAt_triangle_openSegment_BC_iff hdet hO_open).mp hO_cont
      have hlt := hstrict_seg hdet
        (by rw [dist_comm A C]; exact hab.trans hbc) O hO_open
      linarith [dist_comm A B, dist_comm O A]
    · have hO_open : O ∈ openSegment ℝ C A :=
        hseg_open hCA (fun h ↦ hO_not (by simp [h])) (fun h ↦ hO_not (by simp [h]))
      rw [← htri_BCA] at hO_cont
      have hle := (continuousAt_triangle_openSegment_BC_iff hdet_BCA hO_open).mp hO_cont
      have hlt := hstrict_seg hdet_BCA
        (by rw [dist_comm B A]; exact hbc.trans (hab.trans hbc).symm) O hO_open
      linarith [dist_comm B C, dist_comm O B]
    · have hO_open : O ∈ openSegment ℝ A B :=
        hseg_open hAB (fun h ↦ hO_not (by simp [h])) (fun h ↦ hO_not (by simp [h]))
      rw [← htri_CAB] at hO_cont
      have hle := (continuousAt_triangle_openSegment_BC_iff hdet_CAB hO_open).mp hO_cont
      have hlt := hstrict_seg hdet_CAB
        (by rw [dist_comm C B]; exact (hab.trans hbc).symm.trans hab) O hO_open
      linarith [dist_comm C A, dist_comm O C]

/-- Any affinely independent planar triangle $\triangle ABC$ has nonempty interior. -/
theorem triangleBody_nonempty_interior {A B C : EuclideanSpace ℝ (Fin 2)}
    (hABC : AffineIndependent ℝ ![A, B, C]) :
    (interior (triangleBody A B C : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  have hdet := det2_sub_ne_zero_of_affineIndependent hABC
  refine ⟨(1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C,
    (mem_interior_triangleBody_iff hdet _).mpr ?_⟩
  have hdet' : (B.ofLp 0 - A.ofLp 0) * (C.ofLp 1 - A.ofLp 1) -
      (B.ofLp 1 - A.ofLp 1) * (C.ofLp 0 - A.ofLp 0) ≠ 0 := hdet
  have hb1 : bary1 A B C ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
    simp only [bary1, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [div_eq_iff hdet']; ring
  have hb2 : bary2 A B C ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
    simp only [bary2, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [div_eq_iff hdet']; ring
  have hb3 : bary3 A B C ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
    simp only [bary3, det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [div_eq_iff hdet']; ring
  rw [hb1, hb2, hb3]; norm_num

end TriangleAndExample8

end Papers.arxiv_2406_12537
