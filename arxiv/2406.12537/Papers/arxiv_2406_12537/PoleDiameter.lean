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

public import Papers.arxiv_2406_12537.PoleParallelogram
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent

/-!
# Planar Triangle Altitudes and Pole Diameter Duality in $\mathbb{R}^2$

Formalizes Example 9 of Section 3 (*Dual approach to $\omega_K$*) of Mushkarov, Nikolov, and
Thomas (*Lipschitzness of the width and diameter functions of convex bodies in $\mathbb{R}^n$*,
`arXiv:2406.12537`), and transitively re-exports all Section 3 definitions and theorems:

* `triangleAltitudeFootA`, `triangleHeightA`, `triangleHeightB`, `triangleHeightC`, and
  `triangle_poleThickness_eq_thickness_and_poleDiam_altitude` (**Example 9**): for a non-degenerate
  triangle $K = \triangle ABC$ with heights $h_a \le h_b, h_c$, $\varepsilon_K = \omega_K = h_a$,
  and $e_K(O) = \varepsilon_K$ for every point $O$ on the altitude line $(AA_1) \perp (BC)$
  satisfying $\angle ABO \ge 90^\circ$ and $\angle ACO \ge 90^\circ$.

## Main declarations

* `Papers.arxiv_2406_12537.triangleAltitudeFootA`
* `Papers.arxiv_2406_12537.triangleHeightA`
* `Papers.arxiv_2406_12537.triangleHeightB`
* `Papers.arxiv_2406_12537.triangleHeightC`
* `Papers.arxiv_2406_12537.triangle_poleThickness_eq_thickness_and_poleDiam_altitude`

## Source correspondence

* `main.tex` (`arXiv:2406.12537`, Section 3, lines 349–480):
  - Definitions & line 356 identities (`PoleContinuity.lean`)
  - Proposition 6, lines 358–361 (`PoleContinuity.lean`)
  - Proposition 7, lines 392–400 (`PoleBoundary.lean`)
  - Example 8, lines 442–445 (`PoleTriangleContinuity.lean`)
  - Parallelogram observation, lines 448–450 (`PoleParallelogram.lean`)
  - Example 9, lines 454–468: `triangleAltitudeFootA`, `triangleHeightA`, `triangleHeightB`,
    `triangleHeightC`, `triangle_poleThickness_eq_thickness_and_poleDiam_altitude`
  - Proposition 10, lines 472–474 (`PoleDuality.lean`, `PoleInteriorDuality.lean`)

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2406_12537

/-! ### Planar determinant, $90^\circ$ rotation, and basis helpers -/

section PlanarOrthoHelpers

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private noncomputable def det2 (u v : E₂) : ℝ :=
  u 0 * v 1 - u 1 * v 0

private noncomputable def rot90 (u : E₂) : E₂ :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![-u 1, u 0]

private lemma rot90_zero (u : E₂) : rot90 u 0 = -u 1 := rfl

private lemma rot90_one (u : E₂) : rot90 u 1 = u 0 := rfl

private lemma det2_self (u : E₂) : det2 u u = 0 := by simp [det2]; ring

private lemma det2_anticomm (u v : E₂) : det2 u v = -det2 v u := by simp [det2]; ring

private lemma det2_smul_left (c : ℝ) (u v : E₂) : det2 (c • u) v = c * det2 u v := by
  simp [det2]; ring

private lemma det2_smul_right (c : ℝ) (u v : E₂) : det2 u (c • v) = c * det2 u v := by
  simp [det2]; ring

private lemma inner_e2 (u v : E₂) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_e2 (u : E₂) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2]; ring

private lemma inner_rot90_eq_det2 (u v : E₂) : inner ℝ (rot90 u) v = det2 u v := by
  rw [inner_e2, rot90_zero, rot90_one]; simp [det2]; ring

private lemma norm_rot90 (u : E₂) : ‖rot90 u‖ = ‖u‖ := by
  have h : ‖rot90 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_e2, norm_sq_e2, rot90_zero, rot90_one]; ring
  nlinarith [norm_nonneg (rot90 u), norm_nonneg u]

private lemma det2_orthonormal {u : E₂} (hu : ‖u‖ = 1) (v w : E₂) :
    det2 v w = inner ℝ u v * inner ℝ (rot90 u) w - inner ℝ (rot90 u) v * inner ℝ u w := by
  have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have := norm_sq_e2 u; rw [hu, one_pow] at this; linarith
  rw [inner_e2, inner_rot90_eq_det2, inner_rot90_eq_det2, inner_e2]
  simp only [det2]
  linear_combination -(v 0 * w 1 - v 1 * w 0) * h1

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

private lemma exists_coord_of_det2_ne_zero {v₁ v₂ : E₂} (hdet : det2 v₁ v₂ ≠ 0) (x : E₂) :
    ∃ a b : ℝ, x = a • v₁ + b • v₂ := by
  have hdet' : v₂ 1 * v₁ 0 - v₂ 0 * v₁ 1 ≠ 0 := by
    intro h; apply hdet; simp only [det2]; linarith
  refine ⟨det2 x v₂ / det2 v₁ v₂, det2 v₁ x / det2 v₁ v₂, ?_⟩
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, det2] <;>
    field_simp [hdet, hdet'] <;> ring

end PlanarOrthoHelpers

/-! ### Triangle altitudes and Example 9 -/

section TriangleAltitudesAndExample9

/-- The orthogonal projection (altitude foot) $A_1$ of vertex $A$ onto the line $(BC)$ in
$\mathbb{R}^2$. -/
noncomputable def triangleAltitudeFootA (A B C : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  B + (inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B)

/-- The altitude length $h_a = |AA_1|$ of $\triangle ABC$ from vertex $A$ to side $BC$. -/
noncomputable def triangleHeightA (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  dist A (triangleAltitudeFootA A B C)

/-- The altitude length $h_b$ of $\triangle ABC$ from vertex $B$ to side $CA$. -/
noncomputable def triangleHeightB (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  triangleHeightA B C A

/-- The altitude length $h_c$ of $\triangle ABC$ from vertex $C$ to side $AB$. -/
noncomputable def triangleHeightC (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  triangleHeightA C A B

private lemma altitudeFootA_orth {A B C : E₂} (hBC : B ≠ C) :
    inner ℝ (A - triangleAltitudeFootA A B C) (C - B) = 0 := by
  have hCB0 : ‖C - B‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hBC.symm))
  have hdiff : A - triangleAltitudeFootA A B C =
      (A - B) - (inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
    simp only [triangleAltitudeFootA]; module
  rw [hdiff, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ hCB0, sub_self]

private lemma triangleHeightA_mul_dist {A B C : E₂} (hBC : B ≠ C) :
    triangleHeightA A B C * dist B C = |det2 (B - A) (C - A)| := by
  have hCB_pos : 0 < ‖C - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hBC.symm)
  let u : E₂ := ‖C - B‖⁻¹ • (C - B)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hCB_pos.le), inv_mul_cancel₀ hCB_pos.ne']
  have horth := altitudeFootA_orth (A := A) hBC
  have hA1_C : C - triangleAltitudeFootA A B C =
      (1 - inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
    simp only [triangleAltitudeFootA]; module
  have hA1_B : B - triangleAltitudeFootA A B C =
      (-(inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2)) • (C - B) := by
    simp only [triangleAltitudeFootA]; module
  have hdet_eq : det2 (B - A) (C - A) =
      det2 (B - triangleAltitudeFootA A B C) (C - triangleAltitudeFootA A B C) +
      det2 (A - triangleAltitudeFootA A B C) (B - triangleAltitudeFootA A B C) +
      det2 (C - triangleAltitudeFootA A B C) (A - triangleAltitudeFootA A B C) := by
    have hb : B - A = (B - triangleAltitudeFootA A B C) - (A - triangleAltitudeFootA A B C) := by
      module
    have hc : C - A = (C - triangleAltitudeFootA A B C) - (A - triangleAltitudeFootA A B C) := by
      module
    rw [hb, hc]
    simp [det2]; ring
  have hdet_calc : det2 (B - A) (C - A) =
      -det2 (A - triangleAltitudeFootA A B C) (C - B) := by
    have h0 : det2 (B - triangleAltitudeFootA A B C) (C - triangleAltitudeFootA A B C) = 0 := by
      rw [hA1_B, hA1_C, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    rw [hdet_eq, h0, zero_add, hA1_B, hA1_C, det2_smul_right, det2_smul_left,
      det2_anticomm (C - B)]
    unfold det2; ring
  have hdet_exp := det2_orthonormal hu_norm (A - triangleAltitudeFootA A B C) (C - B)
  have hu_orth : inner ℝ u (A - triangleAltitudeFootA A B C) = 0 := by
    simp only [u, real_inner_smul_left]; rw [real_inner_comm, horth, mul_zero]
  have hu_CB : inner ℝ u (C - B) = ‖C - B‖ := by
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp [hCB_pos.ne']
  rw [hdet_calc, hdet_exp, hu_orth, zero_mul, zero_sub, neg_neg, hu_CB, abs_mul,
    abs_of_pos hCB_pos]
  have hnorm_eq : |inner ℝ (rot90 u) (A - triangleAltitudeFootA A B C)| =
      ‖A - triangleAltitudeFootA A B C‖ := by
    have hsq : ‖A - triangleAltitudeFootA A B C‖ ^ 2 =
        (inner ℝ u (A - triangleAltitudeFootA A B C)) ^ 2 +
        (inner ℝ (rot90 u) (A - triangleAltitudeFootA A B C)) ^ 2 := by
      have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
        have := norm_sq_e2 u; rw [hu_norm, one_pow] at this; linarith
      rw [norm_sq_e2, inner_e2, inner_rot90_eq_det2]; simp only [det2]
      linear_combination -((A - triangleAltitudeFootA A B C) 0 ^ 2 +
        (A - triangleAltitudeFootA A B C) 1 ^ 2) * h1
    rw [hu_orth] at hsq
    have hsq2 : |inner ℝ (rot90 u) (A - triangleAltitudeFootA A B C)| ^ 2 =
        ‖A - triangleAltitudeFootA A B C‖ ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (inner ℝ (rot90 u) (A - triangleAltitudeFootA A B C)),
      norm_nonneg (A - triangleAltitudeFootA A B C)]
  rw [hnorm_eq, triangleHeightA, dist_eq_norm, dist_eq_norm, norm_sub_rev B C]

private lemma dirWidth_triangleBody {A B C : E₂} (hABC : AffineIndependent ℝ ![A, B, C]) (u : E₂) :
    dirWidth (triangleBody A B C) u =
      max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) -
      min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) := by
  let K := triangleBody A B C
  have hA : A ∈ (K : Set E₂) := by
    simp only [K, coe_triangleBody]; exact subset_convexHull ℝ _ (by simp)
  have hB : B ∈ (K : Set E₂) := by
    simp only [K, coe_triangleBody]; exact subset_convexHull ℝ _ (by simp)
  have hC : C ∈ (K : Set E₂) := by
    simp only [K, coe_triangleBody]; exact subset_convexHull ℝ _ (by simp)
  have hne : {inner ℝ u x | x ∈ (K : Set E₂)}.Nonempty := ⟨_, A, hA, rfl⟩
  have hbdd : BddAbove {inner ℝ u x | x ∈ (K : Set E₂)} :=
    (K.isCompact.image (continuous_const.inner continuous_id)).bddAbove
  have hbdd_l : BddBelow {inner ℝ u x | x ∈ (K : Set E₂)} :=
    (K.isCompact.image (continuous_const.inner continuous_id)).bddBelow
  rw [dirWidth_def]
  have hsup : sSup {inner ℝ u x | x ∈ (K : Set E₂)} =
      max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) := by
    apply le_antisymm
    · refine csSup_le hne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hconv : x ∈ convexHull ℝ ({A, B, C} : Set E₂) := by
        simpa only [K, coe_triangleBody] using hx
      let S : Set E₂ := {y | inner ℝ u y ≤ max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C))}
      have hS_conv : Convex ℝ S := by
        intro p hp q hq a b ha hb hab
        simp only [S, mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hp hq ⊢
        set M := max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C))
        calc a * inner ℝ u p + b * inner ℝ u q ≤ a * M + b * M := by gcongr
          _ = (a + b) * M := by ring
          _ = M := by rw [hab, one_mul]
      have hsub : ({A, B, C} : Set E₂) ⊆ S := by
        intro y hy
        rcases hy with rfl | rfl | rfl <;>
          simp only [S, mem_ofPred_eq, le_max_left, le_max_right, le_max_of_le_right]
      exact convexHull_min hsub hS_conv hconv
    · apply max_le (le_csSup hbdd ⟨_, hA, rfl⟩)
      exact max_le (le_csSup hbdd ⟨_, hB, rfl⟩) (le_csSup hbdd ⟨_, hC, rfl⟩)
  have hinf : sInf {inner ℝ u x | x ∈ (K : Set E₂)} =
      min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) := by
    apply le_antisymm
    · apply le_min (csInf_le hbdd_l ⟨_, hA, rfl⟩)
      exact le_min (csInf_le hbdd_l ⟨_, hB, rfl⟩) (csInf_le hbdd_l ⟨_, hC, rfl⟩)
    · refine le_csInf hne ?_
      rintro _ ⟨x, hx, rfl⟩
      have hconv : x ∈ convexHull ℝ ({A, B, C} : Set E₂) := by
        simpa only [K, coe_triangleBody] using hx
      let S : Set E₂ := {y | min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) ≤ inner ℝ u y}
      have hS_conv : Convex ℝ S := by
        intro p hp q hq a b ha hb hab
        simp only [S, mem_ofPred_eq, inner_add_right, real_inner_smul_right] at hp hq ⊢
        set m := min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C))
        calc m = (a + b) * m := by rw [hab, one_mul]
          _ = a * m + b * m := by ring
          _ ≤ a * inner ℝ u p + b * inner ℝ u q := by gcongr
      have hsub : ({A, B, C} : Set E₂) ⊆ S := by
        intro y hy
        rcases hy with rfl | rfl | rfl
        · simp only [S, mem_ofPred_eq]; exact min_le_left _ _
        · simp only [S, mem_ofPred_eq]; exact min_le_of_right_le (min_le_left _ _)
        · simp only [S, mem_ofPred_eq]; exact min_le_of_right_le (min_le_right _ _)
      exact convexHull_min hsub hS_conv hconv
  rw [(triangleBody A B C).innerWidth_def, (triangleBody A B C).innerSupportFun_def,
    (triangleBody A B C).innerSupportFun_def]
  have hpos_set : (fun x ↦ inner ℝ x u) '' (K : Set E₂) =
      {inner ℝ u x | x ∈ (K : Set E₂)} := by
    ext r; simp [real_inner_comm]
  have hneg_set : (fun x ↦ inner ℝ x (-u)) '' (K : Set E₂) =
      -({inner ℝ u x | x ∈ (K : Set E₂)}) := by
    ext r
    simp only [Set.mem_image, Set.mem_neg, Set.mem_ofPred_eq, inner_neg_right, real_inner_comm]
    exact exists_congr fun x ↦ and_congr_right fun _ ↦ neg_eq_iff_eq_neg
  rw [hpos_set, hneg_set, Real.sSup_neg, hsup, hinf]
  ring

private lemma thickness_triangleBody_eq_heightA
    {A B C : EuclideanSpace ℝ (Fin 2)} (hABC : AffineIndependent ℝ ![A, B, C])
    (hab : triangleHeightA A B C ≤ triangleHeightB A B C)
    (hac : triangleHeightA A B C ≤ triangleHeightC A B C) :
    thickness (triangleBody A B C) = triangleHeightA A B C := by
  let K := triangleBody A B C
  let A₁ := triangleAltitudeFootA A B C
  have hdet := det2_sub_ne_zero_of_affineIndependent hABC
  have hAB_ne : A ≠ B := fun h ↦ hdet (by simp [h, det2])
  have hBC_ne : B ≠ C := fun h ↦ hdet (by simp [h, det2]; ring)
  have hCA_ne : C ≠ A := fun h ↦ hdet (by simp [h, det2])
  have hA1_ne_A : A ≠ A₁ := by
    intro h
    have : det2 (B - A) (C - A) = 0 := by
      have hBC : B - A = -(inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
        have : A = triangleAltitudeFootA A B C := h
        calc B - A = B - triangleAltitudeFootA A B C := by rw [← this]
          _ = _ := by simp only [triangleAltitudeFootA]; module
      have hCA : C - A = (1 - inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
        have : A = triangleAltitudeFootA A B C := h
        calc C - A = C - triangleAltitudeFootA A B C := by rw [← this]
          _ = _ := by simp only [triangleAltitudeFootA]; module
      rw [hBC, hCA, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    exact hdet this
  have hha_pos : 0 < triangleHeightA A B C := dist_pos.mpr hA1_ne_A
  have harea_A := triangleHeightA_mul_dist (A := A) hBC_ne
  have harea_B : triangleHeightB A B C * dist C A = |det2 (B - A) (C - A)| := by
    have h1 := triangleHeightA_mul_dist (A := B) hCA_ne
    have hdet' : det2 (C - B) (A - B) = det2 (B - A) (C - A) := by simp [det2]; ring
    dsimp only [triangleHeightB]; rwa [hdet'] at h1
  have harea_C : triangleHeightC A B C * dist A B = |det2 (B - A) (C - A)| := by
    have h1 := triangleHeightA_mul_dist (A := C) hAB_ne
    have hdet' : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by simp [det2]; ring
    dsimp only [triangleHeightC]; rwa [hdet'] at h1
  have horth_A1 := altitudeFootA_orth (A := A) hBC_ne
  refine le_antisymm ?_ ?_
  · let ua : E₂ := ‖A - A₁‖⁻¹ • (A - A₁)
    have hua_norm : ‖ua‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA1_ne_A))]
    have hua_sph : ua ∈ Metric.sphere (0 : E₂) 1 := mem_sphere_zero_iff_norm.mpr hua_norm
    have hua_BC : inner ℝ ua (C - B) = 0 := by
      simp only [ua, A₁, real_inner_smul_left, horth_A1, mul_zero]
    have hua_B_eq_C : inner ℝ ua B = inner ℝ ua C := by
      have : inner ℝ ua C - inner ℝ ua B = inner ℝ ua (C - B) := (inner_sub_right _ _ _).symm
      linarith
    have hua_A_sub : inner ℝ ua A - inner ℝ ua B = triangleHeightA A B C := by
      have hBA1 : B - A₁ = (-(inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2)) • (C - B) := by
        simp only [A₁, triangleAltitudeFootA]; module
      have hAB : A - B = (A - A₁) - (B - A₁) := by module
      calc inner ℝ ua A - inner ℝ ua B = inner ℝ ua (A - B) := (inner_sub_right _ _ _).symm
        _ = inner ℝ ua (A - A₁) - inner ℝ ua (B - A₁) := by rw [hAB, inner_sub_right]
        _ = ‖A - A₁‖ := by
            rw [hBA1, real_inner_smul_right, hua_BC, mul_zero, sub_zero]
            simp only [ua, real_inner_smul_left, real_inner_self_eq_norm_sq]
            field_simp [norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA1_ne_A)]
        _ = triangleHeightA A B C := by rw [triangleHeightA, dist_eq_norm]
    calc thickness K ≤ dirWidth K ua := thickness_le_dirWidth K hua_sph
      _ = triangleHeightA A B C := by
          rw [dirWidth_triangleBody hABC, ← hua_B_eq_C]
          have hge : inner ℝ ua B ≤ inner ℝ ua A := by linarith [hha_pos]
          rw [max_self, max_eq_left hge, min_self, min_eq_right hge]
          exact hua_A_sub
  · obtain ⟨u, hu_sph, hu_eq⟩ := exists_mem_sphere_dirWidth_eq_thickness (E := E₂) K
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    rw [← hu_eq, dirWidth_triangleBody hABC]
    have hmid : ∀ X Y Z : E₂,
        |det2 (Y - X) (Z - X)| = |det2 (B - A) (C - A)| →
        triangleHeightA A B C ≤ triangleHeightA Y Z X →
        triangleHeightA A B C ≤ triangleHeightA Z X Y →
        inner ℝ u Y ≤ inner ℝ u X → inner ℝ u X ≤ inner ℝ u Z →
        triangleHeightA A B C ≤ inner ℝ u Z - inner ℝ u Y := by
        intro X Y Z harea_X hmin_Y hmin_Z hYX hXZ
        have hdet_X : det2 (Y - X) (Z - X) ≠ 0 := by
          intro h0; rw [h0, abs_zero] at harea_X; exact hdet (abs_eq_zero.mp harea_X.symm)
        have hXY_ne : X ≠ Y := fun h ↦ hdet_X (by simp [h, det2])
        have hXZ_ne : X ≠ Z := fun h ↦ hdet_X (by simp [h, det2])
        have hW_pos : 0 < inner ℝ u Z - inner ℝ u Y := by
          by_contra hle
          have heq_yz : inner ℝ u Y = inner ℝ u Z := by linarith
          have heq_xy : inner ℝ u X = inner ℝ u Y := by linarith
          obtain ⟨p₁, p₂, hp⟩ := exists_coord_of_det2_ne_zero hdet_X u
          have hu0 : inner ℝ u u = 0 := by
            have h1 : inner ℝ (Y - X) u = 0 := by
              rw [real_inner_comm, inner_sub_right]; linarith
            have h2 : inner ℝ (Z - X) u = 0 := by
              rw [real_inner_comm, inner_sub_right]; linarith
            calc inner ℝ u u = inner ℝ (p₁ • (Y - X) + p₂ • (Z - X)) u :=
                  congrArg (inner ℝ · u) hp
              _ = p₁ * inner ℝ (Y - X) u + p₂ * inner ℝ (Z - X) u := by
                  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
              _ = 0 := by rw [h1, h2]; ring
          have := inner_self_eq_zero.mp hu0
          rw [this, norm_zero] at hu_norm; norm_num at hu_norm
        let W : ℝ := inner ℝ u Z - inner ℝ u Y
        let t : ℝ := (inner ℝ u X - inner ℝ u Y) / W
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hW_pos.le
        have ht1 : t ≤ 1 := (div_le_one hW_pos).mpr (by linarith)
        let X' : E₂ := (1 - t) • Y + t • Z
        have hu_XX' : inner ℝ u (X' - X) = 0 := by
          have h1 : inner ℝ u (X' - X) =
              (1 - t) * inner ℝ u Y + t * inner ℝ u Z - inner ℝ u X := by
            simp only [X', inner_sub_right, inner_add_right, real_inner_smul_right]
          rw [h1]; dsimp only [t, W]; field_simp [hW_pos.ne']; ring
        have hdet_XX' : det2 (Y - X) (Z - X) = det2 (X' - X) (Z - Y) := by
          have h1 : X' - X = (Y - X) + t • (Z - Y) := by simp only [X']; module
          have h2 : Z - Y = (Z - X) - (Y - X) := by module
          rw [h1, h2]; simp [det2]; ring
        have hdet_exp := det2_orthonormal hu_norm (X' - X) (Z - Y)
        have hdet_area : |det2 (B - A) (C - A)| = ‖X - X'‖ * W := by
          have hZY_W : inner ℝ u (Z - Y) = W := inner_sub_right u Z Y
          rw [← harea_X, hdet_XX', hdet_exp, hu_XX', zero_mul, zero_sub, abs_neg, abs_mul,
            hZY_W, abs_of_pos hW_pos]
          have hnorm_eq : |inner ℝ (rot90 u) (X' - X)| = ‖X - X'‖ := by
            have hsq : ‖X' - X‖ ^ 2 =
                (inner ℝ u (X' - X)) ^ 2 + (inner ℝ (rot90 u) (X' - X)) ^ 2 := by
              have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
                have := norm_sq_e2 u; rw [hu_norm, one_pow] at this; linarith
              rw [norm_sq_e2, inner_e2, inner_rot90_eq_det2]; simp only [det2]
              linear_combination -((X' - X) 0 ^ 2 + (X' - X) 1 ^ 2) * h1
            rw [hu_XX'] at hsq
            have hsq2 : |inner ℝ (rot90 u) (X' - X)| ^ 2 = ‖X' - X‖ ^ 2 := by rw [sq_abs]; linarith
            rw [norm_sub_rev]
            nlinarith [abs_nonneg (inner ℝ (rot90 u) (X' - X)), norm_nonneg (X' - X)]
          rw [hnorm_eq]
        set Mside := max (dist X Y) (dist Z X)
        have hM_pos : 0 < Mside := lt_of_lt_of_le (dist_pos.mpr hXY_ne) (le_max_left _ _)
        have hXX'_le : ‖X - X'‖ ≤ Mside := by
          have hdiff : X - X' = (1 - t) • (X - Y) + t • (X - Z) := by simp only [X']; module
          rw [hdiff]
          calc ‖(1 - t) • (X - Y) + t • (X - Z)‖
              ≤ ‖(1 - t) • (X - Y)‖ + ‖t • (X - Z)‖ := norm_add_le _ _
            _ = (1 - t) * dist X Y + t * dist Z X := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg ht0, ← dist_eq_norm, ← dist_eq_norm, dist_comm X Z]
            _ ≤ (1 - t) * Mside + t * Mside := by
                gcongr
                · exact le_max_left _ _
                · exact le_max_right _ _
            _ = Mside := by ring
        have harea_Z : triangleHeightA Z X Y * dist X Y = |det2 (B - A) (C - A)| := by
          have h1 := triangleHeightA_mul_dist (A := Z) hXY_ne
          have hdet' : det2 (X - Z) (Y - Z) = det2 (Y - X) (Z - X) := by simp [det2]; ring
          rw [hdet', abs_eq_abs.mpr (abs_eq_abs.mp harea_X)] at h1
          exact h1
        have hM_bound : triangleHeightA A B C * Mside ≤ |det2 (B - A) (C - A)| := by
          rcases le_total (dist X Y) (dist Z X) with hle_s | hle_s
          · dsimp only [Mside]; rw [max_eq_right hle_s]
            have harea_Y : triangleHeightA Y X Z * dist X Z = |det2 (B - A) (C - A)| := by
              have h1 := triangleHeightA_mul_dist (A := Y) hXZ_ne
              have hdet' : det2 (X - Y) (Z - Y) = -det2 (Y - X) (Z - X) := by simp [det2]; ring
              rw [hdet', abs_neg, abs_eq_abs.mpr (abs_eq_abs.mp harea_X)] at h1
              exact h1
            calc triangleHeightA A B C * dist Z X ≤ triangleHeightA Y Z X * dist Z X := by gcongr
              _ = |det2 (B - A) (C - A)| := by
                  have hsym : triangleHeightA Y Z X = triangleHeightA Y X Z := by
                    have ha := triangleHeightA_mul_dist (A := Y) hXZ_ne.symm
                    have hb := triangleHeightA_mul_dist (A := Y) hXZ_ne
                    have hd : |det2 (Z - Y) (X - Y)| = |det2 (X - Y) (Z - Y)| := by
                      rw [det2_anticomm, abs_neg]
                    rw [← hd, dist_comm X Z] at hb
                    exact mul_right_cancel₀ (dist_pos.mpr hXZ_ne.symm).ne' (ha.trans hb.symm)
                  rw [hsym, dist_comm Z X]
                  exact harea_Y
          · dsimp only [Mside]; rw [max_eq_left hle_s]
            calc triangleHeightA A B C * dist X Y ≤ triangleHeightA Z X Y * dist X Y := by gcongr
              _ = |det2 (B - A) (C - A)| := harea_Z
        have hmul_le : triangleHeightA A B C * Mside ≤ W * Mside := by
          calc triangleHeightA A B C * Mside ≤ |det2 (B - A) (C - A)| := hM_bound
            _ = ‖X - X'‖ * W := hdet_area
            _ ≤ Mside * W := by gcongr
            _ = W * Mside := mul_comm _ _
        exact le_of_mul_le_mul_right hmul_le hM_pos
    have hdet_ACB : |det2 (C - A) (B - A)| = |det2 (B - A) (C - A)| := by
      rw [det2_anticomm, abs_neg]
    have hdet_BCA : |det2 (C - B) (A - B)| = |det2 (B - A) (C - A)| := by
      have : det2 (C - B) (A - B) = det2 (B - A) (C - A) := by simp [det2]; ring
      rw [this]
    have hdet_BAC : |det2 (A - B) (C - B)| = |det2 (B - A) (C - A)| := by
      rw [det2_anticomm, abs_neg, hdet_BCA]
    have hdet_CAB : |det2 (A - C) (B - C)| = |det2 (B - A) (C - A)| := by
      have : det2 (A - C) (B - C) = det2 (B - A) (C - A) := by simp [det2]; ring
      rw [this]
    have hdet_CBA : |det2 (B - C) (A - C)| = |det2 (B - A) (C - A)| := by
      rw [det2_anticomm, abs_neg, hdet_CAB]
    have hht_symm : ∀ X Y Z : E₂, triangleHeightA X Y Z = triangleHeightA X Z Y := by
      intro X Y Z
      by_cases hYZ : Y = Z
      · simp [triangleHeightA, triangleAltitudeFootA, hYZ]
      · have h1 := triangleHeightA_mul_dist (A := X) hYZ
        have h2 := triangleHeightA_mul_dist (A := X) (Ne.symm hYZ)
        have hdet' : |det2 (Z - X) (Y - X)| = |det2 (Y - X) (Z - X)| := by
          rw [det2_anticomm, abs_neg]
        rw [hdet', dist_comm Z Y] at h2
        exact mul_right_cancel₀ (dist_pos.mpr hYZ).ne' (h1.trans h2.symm)
    rcases le_total (inner ℝ u B) (inner ℝ u C) with hBC | hCB
    · rcases le_total (inner ℝ u A) (inner ℝ u B) with hAB | hBA
      · have hmax : max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) = inner ℝ u C := by
          rw [max_eq_right hBC, max_eq_right (hAB.trans hBC)]
        have hmin : min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) = inner ℝ u A := by
          rw [min_eq_left hBC, min_eq_left hAB]
        rw [hmax, hmin]
        exact hmid B A C hdet_BAC (by rw [hht_symm A B C])
          (by rw [hht_symm C B A]; exact hac) hAB hBC
      · rcases le_total (inner ℝ u A) (inner ℝ u C) with hAC | hCA
        · have hmax : max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) = inner ℝ u C := by
            rw [max_eq_right hBC, max_eq_right hAC]
          have hmin : min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) = inner ℝ u B := by
            rw [min_eq_left hBC, min_eq_right hBA]
          rw [hmax, hmin]
          exact hmid A B C rfl hab hac hBA hAC
        · have hmax : max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) = inner ℝ u A := by
            rw [max_eq_right hBC, max_eq_left hCA]
          have hmin : min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) = inner ℝ u B := by
            rw [min_eq_left hBC, min_eq_right hBA]
          rw [hmax, hmin]
          exact hmid C B A hdet_CBA (by rw [hht_symm B A C]; exact hab)
            (by rw [hht_symm A B C]) hBC hCA
    · rcases le_total (inner ℝ u A) (inner ℝ u C) with hAC | hCA
      · have hmax : max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) = inner ℝ u B := by
          rw [max_eq_left hCB, max_eq_right (hAC.trans hCB)]
        have hmin : min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) = inner ℝ u A := by
          rw [min_eq_right hCB, min_eq_left hAC]
        rw [hmax, hmin]
        exact hmid C A B hdet_CAB le_rfl hab hAC hCB
      · rcases le_total (inner ℝ u A) (inner ℝ u B) with hAB | hBA
        · have hmax : max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) = inner ℝ u B := by
            rw [max_eq_left hCB, max_eq_right hAB]
          have hmin : min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) = inner ℝ u C := by
            rw [min_eq_right hCB, min_eq_right hCA]
          rw [hmax, hmin]
          exact hmid A C B hdet_ACB (by rw [hht_symm C B A]; exact hac)
            (by rw [hht_symm B A C]; exact hab) hCA hAB
        · have hmax : max (inner ℝ u A) (max (inner ℝ u B) (inner ℝ u C)) = inner ℝ u A := by
            rw [max_eq_left hCB, max_eq_left hBA]
          have hmin : min (inner ℝ u A) (min (inner ℝ u B) (inner ℝ u C)) = inner ℝ u C := by
            rw [min_eq_right hCB, min_eq_right hCA]
          rw [hmax, hmin]
          exact hmid B C A hdet_BCA hac le_rfl hCB hBA

/-- **Example 9** (`arXiv:2406.12537`, Section 3, lines 454–468): for a non-degenerate triangle
$K = \triangle ABC$ in $\mathbb{R}^2$ with heights $h_a \le h_b, h_c$, we have
$\varepsilon_K = \omega_K = h_a$, and $e_K(O) = \varepsilon_K$ for any point $O$ on the altitude
line $(AA_1) \perp (BC)$ satisfying $\angle ABO \ge 90^\circ$ and $\angle ACO \ge 90^\circ$. -/
theorem triangle_poleThickness_eq_thickness_and_poleDiam_altitude
    {A B C : EuclideanSpace ℝ (Fin 2)} (hABC : AffineIndependent ℝ ![A, B, C])
    (hab : triangleHeightA A B C ≤ triangleHeightB A B C)
    (hac : triangleHeightA A B C ≤ triangleHeightC A B C) :
    (poleThickness (triangleBody A B C) = thickness (triangleBody A B C) ∧
        thickness (triangleBody A B C) = triangleHeightA A B C) ∧
      ∀ O ∈ affineSpan ℝ ({A, triangleAltitudeFootA A B C} : Set (EuclideanSpace ℝ (Fin 2))),
        inner ℝ (A - B) (O - B) ≤ 0 →
        inner ℝ (A - C) (O - C) ≤ 0 →
        poleDiam (triangleBody A B C) O = poleThickness (triangleBody A B C) := by
  let K := triangleBody A B C
  let A₁ := triangleAltitudeFootA A B C
  have hdet := det2_sub_ne_zero_of_affineIndependent hABC
  have hAB_ne : A ≠ B := fun h ↦ hdet (by simp [h, det2])
  have hBC_ne : B ≠ C := fun h ↦ hdet (by simp [h, det2]; ring)
  have hCA_ne : C ≠ A := fun h ↦ hdet (by simp [h, det2])
  have hA1_ne_A : A ≠ A₁ := by
    intro h
    have : det2 (B - A) (C - A) = 0 := by
      have hBC : B - A = -(inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
        have : A = triangleAltitudeFootA A B C := h
        calc B - A = B - triangleAltitudeFootA A B C := by rw [← this]
          _ = _ := by simp only [triangleAltitudeFootA]; module
      have hCA : C - A = (1 - inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
        have : A = triangleAltitudeFootA A B C := h
        calc C - A = C - triangleAltitudeFootA A B C := by rw [← this]
          _ = _ := by simp only [triangleAltitudeFootA]; module
      rw [hBC, hCA, det2_smul_left, det2_smul_right, det2_self, mul_zero, mul_zero]
    exact hdet this
  have hha_pos : 0 < triangleHeightA A B C := dist_pos.mpr hA1_ne_A
  have horth_A1 := altitudeFootA_orth (A := A) hBC_ne
  have hthick : thickness K = triangleHeightA A B C :=
    thickness_triangleBody_eq_heightA hABC hab hac
  have hnonempty_int : (interior (K : Set E₂)).Nonempty := by
    refine ⟨(1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C, ?_⟩
    have hA : A ∈ (K : Set E₂) := by
      simp only [K, coe_triangleBody]; exact subset_convexHull ℝ _ (by simp)
    have hB : B ∈ (K : Set E₂) := by
      simp only [K, coe_triangleBody]; exact subset_convexHull ℝ _ (by simp)
    have hC : C ∈ (K : Set E₂) := by
      simp only [K, coe_triangleBody]; exact subset_convexHull ℝ _ (by simp)
    let c₂ : E₂ → ℝ := fun x ↦ det2 (x - A) (C - A) / det2 (B - A) (C - A)
    let c₃ : E₂ → ℝ := fun x ↦ det2 (B - A) (x - A) / det2 (B - A) (C - A)
    have hc2_cont : Continuous c₂ := by unfold c₂ det2; simp only [PiLp.sub_apply]; fun_prop
    have hc3_cont : Continuous c₃ := by unfold c₃ det2; simp only [PiLp.sub_apply]; fun_prop
    let U : Set E₂ := {x | 0 < 1 - c₂ x - c₃ x ∧ 0 < c₂ x ∧ 0 < c₃ x}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const ((continuous_const.sub hc2_cont).sub hc3_cont)).inter
        ((isOpen_lt continuous_const hc2_cont).inter (isOpen_lt continuous_const hc3_cont))
    have hU_sub : U ⊆ (K : Set E₂) := by
      intro x hx
      have hx_eq : x = (1 - c₂ x - c₃ x) • A + c₂ x • B + c₃ x • C := by
        ext i
        simp only [c₂, c₃, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [hdet]
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, det2, PiLp.sub_apply] <;> ring
      have h23 : 0 < c₂ x + c₃ x := add_pos hx.2.1 hx.2.2
      have hBC : c₂ x • B + c₃ x • C ∈ (c₂ x + c₃ x) • (K : Set E₂) := by
        refine ⟨(c₂ x / (c₂ x + c₃ x)) • B + (c₃ x / (c₂ x + c₃ x)) • C, ?_, ?_⟩
        · refine K.convex hB hC (div_nonneg hx.2.1.le h23.le) (div_nonneg hx.2.2.le h23.le) ?_
          field_simp [h23.ne']
        · dsimp only
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23.ne',
            mul_div_cancel₀ _ h23.ne']
      rcases hBC with ⟨y, hy, hy_eq⟩
      change (c₂ x + c₃ x) • y = c₂ x • B + c₃ x • C at hy_eq
      rw [hx_eq, add_assoc, ← hy_eq]
      exact K.convex hA hy hx.1.le h23.le (by ring)
    refine mem_interior.mpr ⟨U, hU_sub, hU_open, ?_⟩
    have hv2 : c₂ ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
      simp only [c₂]
      rw [div_eq_iff hdet]
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hv3 : c₃ ((1 / 3 : ℝ) • A + (1 / 3 : ℝ) • B + (1 / 3 : ℝ) • C) = 1 / 3 := by
      simp only [c₃]
      rw [div_eq_iff hdet]
      simp only [det2, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    simp only [U, mem_ofPred_eq, hv2, hv3]; norm_num
  have hpole_thick : poleThickness K = triangleHeightA A B C :=
    (thickness_eq_poleThickness_and_liminf hnonempty_int).1.symm.trans hthick
  refine ⟨⟨hpole_thick.trans hthick.symm, hthick⟩, fun O hO hABO hACO ↦ ?_⟩
  rw [hpole_thick]
  apply le_antisymm _ (hpole_thick ▸ poleThickness_le_poleDiam K O)
  have hO_alt' : ∃ s : ℝ, O = A₁ + s • (A - A₁) := by
    let L : AffineSubspace ℝ E₂ := AffineSubspace.mk' A₁ (ℝ ∙ (A - A₁))
    have hsub : affineSpan ℝ ({A, A₁} : Set E₂) ≤ L := by
      rw [affineSpan_le]
      rintro y (rfl | rfl)
      · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        exact Submodule.subset_span (Set.mem_singleton _)
      · rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_self]
        exact Submodule.zero_mem _
    have hOL : O ∈ L := hsub hO
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hOL
    rcases hOL with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    calc O = A₁ + (O - A₁) := by module
      _ = A₁ + s • (A - A₁) := by rw [← hs]
  obtain ⟨s, hO_alt⟩ := hO_alt'
  have hA1_B_orth : inner ℝ (A - A₁) (A₁ - B) = 0 := by
    have h1 : A₁ - B = (inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2) • (C - B) := by
      simp only [A₁, triangleAltitudeFootA]; module
    rw [h1, real_inner_smul_right, horth_A1, mul_zero]
  have hA1_C_orth : inner ℝ (A - A₁) (A₁ - C) = 0 := by
    have h1 : A₁ - C = (inner ℝ (A - B) (C - B) / ‖C - B‖ ^ 2 - 1) • (C - B) := by
      simp only [A₁, triangleAltitudeFootA]; module
    rw [h1, real_inner_smul_right, horth_A1, mul_zero]
  have hs_neg : s < 0 := by
    have hB_A1_orth : inner ℝ (A₁ - B) (A - A₁) = 0 := by rw [real_inner_comm]; exact hA1_B_orth
    have hC_A1_orth : inner ℝ (A₁ - C) (A - A₁) = 0 := by rw [real_inner_comm]; exact hA1_C_orth
    have hAB_id : inner ℝ (A - B) (O - B) = s * ‖A - A₁‖ ^ 2 + ‖A₁ - B‖ ^ 2 := by
      have h1 : A - B = (A - A₁) + (A₁ - B) := by module
      have h2 : O - B = s • (A - A₁) + (A₁ - B) := by rw [hO_alt]; module
      rw [h1, h2]
      simp only [inner_add_left, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hA1_B_orth, hB_A1_orth]
      ring
    have hAC_id : inner ℝ (A - C) (O - C) = s * ‖A - A₁‖ ^ 2 + ‖A₁ - C‖ ^ 2 := by
      have h1 : A - C = (A - A₁) + (A₁ - C) := by module
      have h2 : O - C = s • (A - A₁) + (A₁ - C) := by rw [hO_alt]; module
      rw [h1, h2]
      simp only [inner_add_left, inner_add_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hA1_C_orth, hC_A1_orth]
      ring
    have ha_sq_pos : 0 < ‖A - A₁‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA1_ne_A))
    by_cases hA1B : A₁ = B
    · have hA1C : A₁ ≠ C := fun h ↦ hBC_ne (hA1B.symm.trans h)
      have hc_pos : 0 < ‖A₁ - C‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA1C))
      nlinarith
    · have hb_pos : 0 < ‖A₁ - B‖ ^ 2 :=
        sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA1B))
      nlinarith
  have hOA_sub_OA1 : ‖O - A‖ - ‖O - A₁‖ = triangleHeightA A B C := by
    have hOA : O - A = (s - 1) • (A - A₁) := by rw [hO_alt]; module
    have hOA1 : O - A₁ = s • (A - A₁) := by rw [hO_alt]; module
    rw [hOA, hOA1, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_neg (by linarith), abs_of_neg hs_neg, triangleHeightA, dist_eq_norm]
    ring
  have hstrip : ∀ X ∈ (K : Set E₂), 0 ≤ inner ℝ (A - A₁) (X - A₁) := by
    let S : Set E₂ := {Y | 0 ≤ inner ℝ (A - A₁) (Y - A₁)}
    have hS_conv : Convex ℝ S := by
      intro p hp q hq a b ha hb hab
      simp only [S, mem_ofPred_eq] at hp hq ⊢
      have hdiff : a • p + b • q - A₁ = a • (p - A₁) + b • (q - A₁) := by
        calc a • p + b • q - A₁ = a • p + b • q - (a + b) • A₁ := by rw [hab, one_smul]
          _ = _ := by module
      rw [hdiff, inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
    have hsub : ({A, B, C} : Set E₂) ⊆ S := by
      intro Y hY
      rcases hY with rfl | rfl | rfl
      · simp only [S, mem_ofPred_eq, real_inner_self_eq_norm_sq]; positivity
      · have hnegB : Y - A₁ = -(A₁ - Y) := by module
        simp only [S, mem_ofPred_eq]; rw [hnegB, inner_neg_right, hA1_B_orth, neg_zero]
      · have hnegC : Y - A₁ = -(A₁ - Y) := by module
        simp only [S, mem_ofPred_eq]; rw [hnegC, inner_neg_right, hA1_C_orth, neg_zero]
    exact fun X hX ↦ convexHull_min hsub hS_conv (by simpa only [K, coe_triangleBody] using hX)
  have hlower : ∀ X ∈ (K : Set E₂), ‖O - A₁‖ ≤ ‖O - X‖ := by
    intro X hX
    have h1 : inner ℝ (O - A₁) (X - A₁) ≤ 0 := by
      have hOA1 : O - A₁ = s • (A - A₁) := by rw [hO_alt]; module
      rw [hOA1, real_inner_smul_left]; exact mul_nonpos_of_nonpos_of_nonneg hs_neg.le (hstrip X hX)
    have hsq : ‖O - A₁‖ ^ 2 ≤ ‖O - X‖ ^ 2 := by
      have hdiff : O - X = (O - A₁) - (X - A₁) := by module
      rw [hdiff, norm_sub_sq_real (O - A₁) (X - A₁)]; nlinarith [sq_nonneg ‖X - A₁‖]
    nlinarith [norm_nonneg (O - A₁), norm_nonneg (O - X)]
  have hupper : ∀ X ∈ (K : Set E₂), ‖O - X‖ ≤ ‖O - A‖ := by
    have hOB : ‖O - B‖ ≤ ‖O - A‖ := by
      have hsq : ‖O - B‖ ^ 2 ≤ ‖O - A‖ ^ 2 := by
        have hdiff : O - A = (O - B) - (A - B) := by module
        rw [hdiff, norm_sub_sq_real (O - B) (A - B), real_inner_comm (A - B) (O - B)]
        nlinarith [sq_nonneg ‖A - B‖]
      nlinarith [norm_nonneg (O - B), norm_nonneg (O - A)]
    have hOC : ‖O - C‖ ≤ ‖O - A‖ := by
      have hsq : ‖O - C‖ ^ 2 ≤ ‖O - A‖ ^ 2 := by
        have hdiff : O - A = (O - C) - (A - C) := by module
        rw [hdiff, norm_sub_sq_real (O - C) (A - C), real_inner_comm (A - C) (O - C)]
        nlinarith [sq_nonneg ‖A - C‖]
      nlinarith [norm_nonneg (O - C), norm_nonneg (O - A)]
    have hsub : ({A, B, C} : Set E₂) ⊆ Metric.closedBall O ‖O - A‖ := by
      intro Y hY
      rcases hY with rfl | rfl | rfl <;>
        simp only [Metric.mem_closedBall, dist_comm, dist_eq_norm, le_rfl, hOB, hOC]
    exact fun X hX ↦ by
      have hm := convexHull_min hsub (convex_closedBall O ‖O - A‖)
        (by simpa only [K, coe_triangleBody] using hX)
      simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hm
  have hO_not_mem : O ∉ (K : Set E₂) := by
    intro hOK
    have h1 := hstrip O hOK
    have hOA1 : O - A₁ = s • (A - A₁) := by rw [hO_alt]; module
    rw [hOA1, real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have ha_sq_pos : 0 < ‖A - A₁‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hA1_ne_A))
    nlinarith
  rw [poleDiam_def]
  by_cases hne_ch : { d : ℝ | ∃ x ∈ (K : Set E₂), ∃ y ∈ (K : Set E₂),
      (∃ t : ℝ, O = (1 - t) • x + t • y) ∧ d = ‖x - y‖ }.Nonempty
  · refine csSup_le hne_ch ?_
    rintro _ ⟨E, hE, E₁, hE₁, ⟨t, ht_eq⟩, rfl⟩
    have ht_out : t < 0 ∨ 1 < t := by
      by_contra hnot
      push Not at hnot
      have hmem : O ∈ (K : Set E₂) := by
        rw [ht_eq]
        exact K.convex hE hE₁ (by linarith [hnot.2]) hnot.1 (by ring)
      exact hO_not_mem hmem
    rcases ht_out with ht_neg | ht_gt1
    · have h1t : 0 < 1 - t := by linarith
      have hE_eq : O - E₁ = (1 - t) • (E - E₁) := by rw [ht_eq]; module
      have hOE_eq : O - E = (-t) • (E - E₁) := by rw [ht_eq]; module
      have hlen : ‖O - E₁‖ = ‖O - E‖ + ‖E - E₁‖ := by
        rw [hE_eq, hOE_eq, norm_smul, norm_smul, Real.norm_of_nonneg h1t.le,
          Real.norm_of_nonneg (by linarith)]
        ring
      linarith [hlower E hE, hupper E₁ hE₁]
    · have hE1_eq : O - E = t • (E₁ - E) := by rw [ht_eq]; module
      have hOE1_eq : O - E₁ = (t - 1) • (E₁ - E) := by rw [ht_eq]; module
      have hlen : ‖O - E‖ = ‖O - E₁‖ + ‖E - E₁‖ := by
        rw [hE1_eq, hOE1_eq, norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith), norm_sub_rev E₁ E]
        ring
      linarith [hlower E₁ hE₁, hupper E hE]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne_ch, Real.sSup_empty]
    exact hha_pos.le

end TriangleAltitudesAndExample9

end Papers.arxiv_2406_12537
