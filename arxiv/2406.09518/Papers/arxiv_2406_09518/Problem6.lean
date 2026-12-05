module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Report on the 50th Annual USA
   Mathematical Olympiad", arXiv:2406.09518 (v1), https://arxiv.org/abs/2406.09518. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.MongePoint
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

/-!
# Problem 6: Circumcenters and Orthocenter in a Parallel-Opposite-Side Hexagon

This module formalizes Problem 6 (proposed by Ankan Bhattacharya) from Bela Bajnok's *Report on the
50th Annual USA Mathematical Olympiad* (`arXiv:2406.09518v1`).

## Main Definitions and Results

- `cross2`: the signed 2-dimensional determinant `u 0 * v 1 - u 1 * v 0` on
  `EuclideanSpace ℝ (Fin 2)`.
- `IsStrictlyCCWHexagon` and `IsConvexHexagon`: strict convexity of a cyclic hexagon `ABCDEF`
  characterized by consistent strict signs of `cross2` along all six directed sides.
- `opposite_side_same_direction_ab_de`, `opposite_side_same_direction_bc_ef`, and
  `opposite_side_same_direction_cd_fa`: if `ABCDEF` is a strictly convex hexagon with opposite
  sides parallel (`AB ∥ DE`, `BC ∥ EF`, `CD ∥ FA`), then opposite side vectors `E - D` and `A - B`
  (and cyclically) are positive scalar multiples of one another.
- `affineIndependent_ace` and `affineIndependent_bdf`: alternating vertex triples `(A, C, E)` and
  `(B, D, F)` of any strictly convex hexagon are affinely independent.
- `paraVertexE'`, `paraVertexF'`, `paraVertexA'`, `paraVertexB'`, `paraVertexC'`, `paraVertexD'`:
  the fourth vertices of the six parallelograms `ABCE'`, `BCDF'`, `CDEA'`, `DEFB'`, `EFAC'`,
  `FABD'` built on pairs of adjacent sides of `ABCDEF`.
- `triangle_b'd'f'_translate_of_a'c'e'`: `△B'D'F'` is a translate of `△A'C'E'`.
- `midpoint_ad_eq_midpoint_midpoints`, `midpoint_be_eq_midpoint_midpoints`, and
  `midpoint_cf_eq_midpoint_midpoints`: the midpoints `X`, `Y`, `Z` of the main diagonals `AD`,
  `BE`, `CF` are the midpoints of segments joining corresponding midpoints of sides of `△A'C'E'`
  and `△B'D'F'`.
- `power_of_point_a_a'c'e'`, `power_of_point_c_a'c'e'`, `power_of_point_e_a'c'e'`, and
  `circumcenter_ace_eq_circumcenter_a'c'e'`: when `AB * DE = BC * EF = CD * FA`, the powers of
  `A`, `C`, `E` with respect to the circumcircle of `△A'C'E'` are equal, so the circumcenters of
  `△ACE` and `△A'C'E'` coincide (and symmetrically for `△BDF` and `△B'D'F'`).
- `usamo2021_problem6_midpoint` and `usamo2021_problem6`: the orthocenter of `△XYZ` is the
  midpoint of the segment connecting the circumcenters of `△ACE` and `△BDF`, and hence these three
  points are collinear.
- `usamo2021_problem6_nonvacuous`: an explicit non-regular strictly convex hexagon satisfying all
  hypotheses of `usamo2021_problem6`.
-/

@[expose] public section

namespace Papers.arxiv_2406_09518

/-! ### 2D Determinant and Convex Hexagons -/

/-- The signed 2-dimensional determinant `u 0 * v 1 - u 1 * v 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def cross2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Evaluation of `cross2` in coordinates. -/
@[simp]
theorem cross2_apply (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 u v = u 0 * v 1 - u 1 * v 0 :=
  rfl

private lemma cross2_self (u : EuclideanSpace ℝ (Fin 2)) : cross2 u u = 0 := by
  simp [cross2]; ring

private lemma cross2_skew (u v : EuclideanSpace ℝ (Fin 2)) : cross2 u v = -cross2 v u := by
  simp [cross2]; ring

private lemma cross2_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 (c • u) v = c * cross2 u v := by
  simp [cross2]; ring

private lemma cross2_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    cross2 u (c • v) = c * cross2 u v := by
  simp [cross2]; ring

private lemma cross2_plucker (a b d e : EuclideanSpace ℝ (Fin 2)) :
    cross2 a b * cross2 d e = cross2 a d * cross2 b e + cross2 a e * cross2 d b := by
  simp [cross2]; ring

private lemma cross2_edge_rev (P Q R : EuclideanSpace ℝ (Fin 2)) :
    cross2 (P - Q) (R - Q) = -cross2 (Q - P) (R - P) := by
  simp [cross2]; ring

private lemma cross2_edge_shift (P Q R : EuclideanSpace ℝ (Fin 2)) :
    cross2 (Q - P) (R - P) = cross2 (R - Q) (P - Q) := by
  simp [cross2]; ring

private lemma cross2_ne_zero_iff_affineIndependent (P Q R : EuclideanSpace ℝ (Fin 2)) :
    cross2 (Q - P) (R - P) ≠ 0 ↔ AffineIndependent ℝ ![P, Q, R] := by
  rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (Set.mem_insert P _)]
  constructor
  · intro hne ⟨v, hv⟩
    obtain ⟨c₁, hc₁⟩ := hv Q (by simp)
    obtain ⟨c₂, hc₂⟩ := hv R (by simp)
    have hQP : Q - P = c₁ • v := by rw [← vsub_eq_sub, hc₁, vadd_vsub]
    have hRP : R - P = c₂ • v := by rw [← vsub_eq_sub, hc₂, vadd_vsub]
    apply hne
    rw [hQP, hRP, cross2_smul_left, cross2_smul_right, cross2_self]
    ring
  · intro hncol hzero
    apply hncol
    by_cases hPQ : Q - P = 0
    · refine ⟨R - P, ?_⟩
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨0, by rw [zero_smul, zero_vadd]; exact sub_eq_zero.mp hPQ⟩
      · exact ⟨1, by simp⟩
    · have hPQ01 : (Q - P) 0 ≠ 0 ∨ (Q - P) 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hPQ
        ext i
        fin_cases i <;> simp [h.1, h.2]
      refine ⟨Q - P, ?_⟩
      intro X hX
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
      rcases hX with rfl | rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · simp only [cross2_apply, PiLp.sub_apply] at hzero
        rcases hPQ01 with h0 | h1
        · simp only [PiLp.sub_apply] at h0
          refine ⟨(X - P) 0 / (Q - P) 0, ?_⟩
          rw [eq_vadd_iff_vsub_eq, vsub_eq_sub]
          ext i
          fin_cases i
          · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.zero_eta]
            rw [div_mul_cancel₀ _ h0]
          · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.mk_one]
            field_simp [h0]
            linarith
        · simp only [PiLp.sub_apply] at h1
          refine ⟨(X - P) 1 / (Q - P) 1, ?_⟩
          rw [eq_vadd_iff_vsub_eq, vsub_eq_sub]
          ext i
          fin_cases i
          · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.zero_eta]
            field_simp [h1]
            linarith
          · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Fin.mk_one]
            rw [div_mul_cancel₀ _ h1]

/-- A cyclic hexagon `ABCDEF` is strictly convex in counterclockwise orientation when every
remaining vertex lies strictly to the left of every directed side line. -/
def IsStrictlyCCWHexagon (A B C D E F : EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < cross2 (B - A) (C - A) ∧ 0 < cross2 (B - A) (D - A) ∧
  0 < cross2 (B - A) (E - A) ∧ 0 < cross2 (B - A) (F - A) ∧
  0 < cross2 (C - B) (D - B) ∧ 0 < cross2 (C - B) (E - B) ∧
  0 < cross2 (C - B) (F - B) ∧ 0 < cross2 (C - B) (A - B) ∧
  0 < cross2 (D - C) (E - C) ∧ 0 < cross2 (D - C) (F - C) ∧
  0 < cross2 (D - C) (A - C) ∧ 0 < cross2 (D - C) (B - C) ∧
  0 < cross2 (E - D) (F - D) ∧ 0 < cross2 (E - D) (A - D) ∧
  0 < cross2 (E - D) (B - D) ∧ 0 < cross2 (E - D) (C - D) ∧
  0 < cross2 (F - E) (A - E) ∧ 0 < cross2 (F - E) (B - E) ∧
  0 < cross2 (F - E) (C - E) ∧ 0 < cross2 (F - E) (D - E) ∧
  0 < cross2 (A - F) (B - F) ∧ 0 < cross2 (A - F) (C - F) ∧
  0 < cross2 (A - F) (D - F) ∧ 0 < cross2 (A - F) (E - F)

/-- A cyclic hexagon `ABCDEF` is strictly convex when all remaining vertices lie strictly on the
interior side of every side line (either counterclockwise or clockwise). -/
def IsConvexHexagon (A B C D E F : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsStrictlyCCWHexagon A B C D E F ∨ IsStrictlyCCWHexagon F E D C B A

/-- Reversing the cyclic order of a strictly convex hexagon preserves strict convexity. -/
theorem isConvexHexagon_symm {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F) : IsConvexHexagon F E D C B A :=
  h.symm

/-- In a counterclockwise strictly convex hexagon `ABCDEF`, the alternating triple `(A, C, E)` is
positively oriented. -/
theorem isStrictlyCCWHexagon_cross2_ace {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictlyCCWHexagon A B C D E F) : 0 < cross2 (C - A) (E - A) := by
  obtain ⟨_, _, _, _, _, hBC_E, hBC_F, hBC_A, _, _, _, _,
    _, _, _, _, _, _, hEF_C, _, _, hFA_C, _⟩ := h
  have hFB : 0 < cross2 (F - C) (B - C) := by
    rw [← cross2_edge_shift]
    exact hBC_F
  have hEF : 0 < cross2 (E - C) (F - C) := by
    rw [cross2_edge_shift]
    exact hEF_C
  have hAB : 0 < cross2 (A - C) (B - C) := by
    rw [← cross2_edge_shift]
    exact hBC_A
  have hEB : 0 < cross2 (E - C) (B - C) := by
    rw [← cross2_edge_shift]
    exact hBC_E
  have hFA : 0 < cross2 (F - C) (A - C) := by
    rw [cross2_edge_shift]
    exact hFA_C
  have hAF : cross2 (A - C) (F - C) = -cross2 (F - C) (A - C) := cross2_skew _ _
  have hpl := cross2_plucker (E - C) (F - C) (A - C) (B - C)
  have hEA_pos : 0 < cross2 (E - C) (A - C) := by
    nlinarith
  rw [cross2_edge_shift]
  exact hEA_pos

/-- In a counterclockwise strictly convex hexagon `ABCDEF`, the alternating triple `(B, D, F)` is
positively oriented. -/
theorem isStrictlyCCWHexagon_cross2_bdf {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsStrictlyCCWHexagon A B C D E F) : 0 < cross2 (D - B) (F - B) := by
  obtain ⟨hAB_C, hAB_D, hAB_E, hAB_F, hBC_D, hBC_E, hBC_F, hBC_A, hCD_E, hCD_F, hCD_A, hCD_B,
    hDE_F, hDE_A, hDE_B, hDE_C, hEF_A, hEF_B, hEF_C, hEF_D, hFA_B, hFA_C, hFA_D, hFA_E⟩ := h
  have h' : IsStrictlyCCWHexagon B C D E F A :=
    ⟨hBC_D, hBC_E, hBC_F, hBC_A, hCD_E, hCD_F, hCD_A, hCD_B,
     hDE_F, hDE_A, hDE_B, hDE_C, hEF_A, hEF_B, hEF_C, hEF_D,
     hFA_B, hFA_C, hFA_D, hFA_E, hAB_C, hAB_D, hAB_E, hAB_F⟩
  exact isStrictlyCCWHexagon_cross2_ace h'

/-- The alternating vertices `(A, C, E)` of any strictly convex hexagon `ABCDEF` are affinely
independent. -/
theorem affineIndependent_ace {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F) : AffineIndependent ℝ ![A, C, E] := by
  rw [← cross2_ne_zero_iff_affineIndependent]
  rcases h with hccw | hcw
  · exact (isStrictlyCCWHexagon_cross2_ace hccw).ne'
  · have hpos := isStrictlyCCWHexagon_cross2_bdf hcw
    have hrel : cross2 (C - A) (E - A) = -cross2 (C - E) (A - E) := by
      simp [cross2]; ring
    rw [hrel]
    linarith

/-- The alternating vertices `(B, D, F)` of any strictly convex hexagon `ABCDEF` are affinely
independent. -/
theorem affineIndependent_bdf {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F) : AffineIndependent ℝ ![B, D, F] := by
  rw [← cross2_ne_zero_iff_affineIndependent]
  rcases h with hccw | hcw
  · exact (isStrictlyCCWHexagon_cross2_bdf hccw).ne'
  · have hpos := isStrictlyCCWHexagon_cross2_ace hcw
    have hrel : cross2 (D - B) (F - B) = -cross2 (D - F) (B - F) := by
      simp [cross2]; ring
    rw [hrel]
    linarith

private lemma parallel_opposite_same_direction
    {A B D E : EuclideanSpace ℝ (Fin 2)}
    (hpar : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
    (hsign : (0 < cross2 (B - A) (E - A) ∧ 0 < cross2 (E - D) (A - D)) ∨
             (cross2 (B - A) (E - A) < 0 ∧ cross2 (E - D) (A - D) < 0)) :
    ∃ t : ℝ, 0 < t ∧ E - D = t • (A - B) := by
  have hdir := hpar.direction_eq
  have hmem : E -ᵥ D ∈ (line[ℝ, D, E]).direction :=
    AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      (subset_affineSpan ℝ _ (Set.mem_insert _ _))
  rw [← hdir, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  rw [vsub_eq_sub, vsub_eq_sub] at hc
  refine ⟨c, ?_, hc.symm⟩
  have hcross : cross2 (E - D) (A - D) = c * cross2 (B - A) (E - A) := by
    have had : A - D = -(E - A) + (E - D) := by abel
    rw [had, ← hc]
    simp only [cross2_apply, PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rcases hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · nlinarith
  · nlinarith

/-- If `ABCDEF` is a strictly convex hexagon and `AB ∥ DE`, then `E - D` is a positive scalar
multiple of `A - B`. -/
theorem opposite_side_same_direction_ab_de {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E]) :
    ∃ t : ℝ, 0 < t ∧ E - D = t • (A - B) := by
  refine parallel_opposite_same_direction hpar ?_
  rcases h with hccw | hcw
  · exact Or.inl ⟨hccw.2.2.1, hccw.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain ⟨_, _, _, _, _, _, hED_A, _, _, _, _, _, _, _, _, _, _, hBA_E, _⟩ := hcw
    rw [cross2_edge_rev] at hBA_E hED_A
    exact Or.inr ⟨by linarith, by linarith⟩

/-- If `ABCDEF` is a strictly convex hexagon and `BC ∥ EF`, then `F - E` is a positive scalar
multiple of `B - C`. -/
theorem opposite_side_same_direction_bc_ef {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F]) :
    ∃ t : ℝ, 0 < t ∧ F - E = t • (B - C) := by
  refine parallel_opposite_same_direction hpar ?_
  rcases h with hccw | hcw
  · exact Or.inl ⟨hccw.2.2.2.2.2.2.1, hccw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain ⟨_, _, hFE_B, _, _, _, _, _, _, _, _, _, _, hCB_F, _⟩ := hcw
    rw [cross2_edge_rev] at hCB_F hFE_B
    exact Or.inr ⟨by linarith, by linarith⟩

/-- If `ABCDEF` is a strictly convex hexagon and `CD ∥ FA`, then `A - F` is a positive scalar
multiple of `C - D`. -/
theorem opposite_side_same_direction_cd_fa {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A]) :
    ∃ t : ℝ, 0 < t ∧ A - F = t • (C - D) := by
  refine parallel_opposite_same_direction hpar ?_
  rcases h with hccw | hcw
  · exact Or.inl ⟨hccw.2.2.2.2.2.2.2.2.2.2.1, hccw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, hDC_A, _, _, _, _, _, _, _, _, _, _, _, _, hAF_C, _⟩ := hcw
    rw [cross2_edge_rev] at hDC_A hAF_C
    exact Or.inr ⟨by linarith, by linarith⟩

/-! ### Six Parallelograms and Translation Congruence -/

/-- Fourth vertex `E'` of the parallelogram `ABCE'`. -/
def paraVertexE' (A B C : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  A + C - B

/-- Fourth vertex `F'` of the parallelogram `BCDF'`. -/
def paraVertexF' (B C D : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  B + D - C

/-- Fourth vertex `A'` of the parallelogram `CDEA'`. -/
def paraVertexA' (C D E : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  C + E - D

/-- Fourth vertex `B'` of the parallelogram `DEFB'`. -/
def paraVertexB' (D E F : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  D + F - E

/-- Fourth vertex `C'` of the parallelogram `EFAC'`. -/
def paraVertexC' (E F A : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  E + A - F

/-- Fourth vertex `D'` of the parallelogram `FABD'`. -/
def paraVertexD' (F A B : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  F + B - A

@[simp]
theorem paraVertexE'_apply (A B C : EuclideanSpace ℝ (Fin 2)) :
    paraVertexE' A B C = A + C - B := rfl

@[simp]
theorem paraVertexF'_apply (B C D : EuclideanSpace ℝ (Fin 2)) :
    paraVertexF' B C D = B + D - C := rfl

@[simp]
theorem paraVertexA'_apply (C D E : EuclideanSpace ℝ (Fin 2)) :
    paraVertexA' C D E = C + E - D := rfl

@[simp]
theorem paraVertexB'_apply (D E F : EuclideanSpace ℝ (Fin 2)) :
    paraVertexB' D E F = D + F - E := rfl

@[simp]
theorem paraVertexC'_apply (E F A : EuclideanSpace ℝ (Fin 2)) :
    paraVertexC' E F A = E + A - F := rfl

@[simp]
theorem paraVertexD'_apply (F A B : EuclideanSpace ℝ (Fin 2)) :
    paraVertexD' F A B = F + B - A := rfl

/-- The triangle `△B'D'F'` is a translate of `△A'C'E'` by `(B - A) + (D - C) + (F - E)`. -/
theorem triangle_b'd'f'_translate_of_a'c'e' (A B C D E F : EuclideanSpace ℝ (Fin 2)) :
    paraVertexD' F A B - paraVertexA' C D E = paraVertexF' B C D - paraVertexC' E F A ∧
    paraVertexF' B C D - paraVertexC' E F A = paraVertexB' D E F - paraVertexE' A B C := by
  simp only [paraVertexA'_apply, paraVertexB'_apply, paraVertexC'_apply,
    paraVertexD'_apply, paraVertexE'_apply, paraVertexF'_apply]
  constructor <;> abel

/-- The midpoint `X` of diagonal `AD` is the midpoint of the midpoints of `C'E'` and `B'F'`. -/
theorem midpoint_ad_eq_midpoint_midpoints (A B C D E F : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ A D =
      midpoint ℝ (midpoint ℝ (paraVertexC' E F A) (paraVertexE' A B C))
        (midpoint ℝ (paraVertexB' D E F) (paraVertexF' B C D)) := by
  simp only [paraVertexB'_apply, paraVertexC'_apply, paraVertexE'_apply, paraVertexF'_apply,
    midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- The midpoint `Y` of diagonal `BE` is the midpoint of the midpoints of `A'C'` and `D'F'`. -/
theorem midpoint_be_eq_midpoint_midpoints (A B C D E F : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ B E =
      midpoint ℝ (midpoint ℝ (paraVertexA' C D E) (paraVertexC' E F A))
        (midpoint ℝ (paraVertexD' F A B) (paraVertexF' B C D)) := by
  simp only [paraVertexA'_apply, paraVertexC'_apply, paraVertexD'_apply, paraVertexF'_apply,
    midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- The midpoint `Z` of diagonal `CF` is the midpoint of the midpoints of `A'E'` and `B'D'`. -/
theorem midpoint_cf_eq_midpoint_midpoints (A B C D E F : EuclideanSpace ℝ (Fin 2)) :
    midpoint ℝ C F =
      midpoint ℝ (midpoint ℝ (paraVertexA' C D E) (paraVertexE' A B C))
        (midpoint ℝ (paraVertexB' D E F) (paraVertexD' F A B)) := by
  simp only [paraVertexA'_apply, paraVertexB'_apply, paraVertexD'_apply, paraVertexE'_apply,
    midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- Nondegeneracy of `△XYZ` implies that `△A'C'E'` is nondegenerate. -/
theorem affineIndependent_a'c'e' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    AffineIndependent ℝ ![paraVertexA' C D E, paraVertexC' E F A, paraVertexE' A B C] := by
  rw [← cross2_ne_zero_iff_affineIndependent] at hXYZ ⊢
  have hYX : midpoint ℝ B E - midpoint ℝ A D =
      (-(1 / 2 : ℝ)) • (paraVertexE' A B C - paraVertexA' C D E) := by
    simp only [paraVertexA'_apply, paraVertexE'_apply, midpoint_eq_smul_add, invOf_eq_inv]
    module
  have hZX : midpoint ℝ C F - midpoint ℝ A D =
      (-(1 / 2 : ℝ)) • (paraVertexC' E F A - paraVertexA' C D E) := by
    simp only [paraVertexA'_apply, paraVertexC'_apply, midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [hYX, hZX, cross2_smul_left, cross2_smul_right, cross2_skew] at hXYZ
  intro hzero
  apply hXYZ
  rw [hzero]
  ring

/-- Nondegeneracy of `△XYZ` implies that `△B'D'F'` is nondegenerate. -/
theorem affineIndependent_b'd'f' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    AffineIndependent ℝ ![paraVertexB' D E F, paraVertexD' F A B, paraVertexF' B C D] := by
  have hA'C'E' := affineIndependent_a'c'e' hXYZ
  rw [← cross2_ne_zero_iff_affineIndependent] at hA'C'E' ⊢
  obtain ⟨h1, h2⟩ := triangle_b'd'f'_translate_of_a'c'e' A B C D E F
  have hDB : paraVertexD' F A B - paraVertexB' D E F =
      paraVertexA' C D E - paraVertexE' A B C := by
    calc
      paraVertexD' F A B - paraVertexB' D E F
          = (paraVertexD' F A B - paraVertexA' C D E) -
              (paraVertexB' D E F - paraVertexE' A B C) +
              (paraVertexA' C D E - paraVertexE' A B C) := by abel
      _ = paraVertexA' C D E - paraVertexE' A B C := by
          rw [h1, h2, sub_self, zero_add]
  have hFB : paraVertexF' B C D - paraVertexB' D E F =
      paraVertexC' E F A - paraVertexE' A B C := by
    calc
      paraVertexF' B C D - paraVertexB' D E F
          = (paraVertexF' B C D - paraVertexC' E F A) -
              (paraVertexB' D E F - paraVertexE' A B C) +
              (paraVertexC' E F A - paraVertexE' A B C) := by abel
      _ = paraVertexC' E F A - paraVertexE' A B C := by
          rw [h2, sub_self, zero_add]
  rw [hDB, hFB]
  have hperm : cross2 (paraVertexA' C D E - paraVertexE' A B C)
      (paraVertexC' E F A - paraVertexE' A B C) =
      cross2 (paraVertexC' E F A - paraVertexA' C D E)
        (paraVertexE' A B C - paraVertexA' C D E) := by
    simp [cross2]; ring
  rw [hperm]
  exact hA'C'E'

/-! ### Coincidence of Circumcenters via Power of a Point -/

private abbrev mkTri {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![P, Q, R]) : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Affine.Simplex.mk ![P, Q, R] h

private lemma sq_norm_sub_eq_mul_dist_of_ray
    {P Q R O : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (ht_pos : 0 < t) (ht_ne : t ≠ 1) (hray : R - P = t • (Q - P))
    (heq : ‖Q - O‖ = ‖R - O‖) :
    ‖P - O‖ ^ 2 - ‖Q - O‖ ^ 2 = dist P Q * dist P R := by
  have h1 : Q - O = (Q - P) + (P - O) := by abel
  have h2 : R - O = (R - P) + (P - O) := by abel
  have hn1 : ‖Q - O‖ ^ 2 = ‖Q - P‖ ^ 2 + 2 * inner ℝ (Q - P) (P - O) + ‖P - O‖ ^ 2 := by
    rw [h1, norm_add_sq_real]
  have hn2 : ‖R - O‖ ^ 2 = ‖R - P‖ ^ 2 + 2 * inner ℝ (R - P) (P - O) + ‖P - O‖ ^ 2 := by
    rw [h2, norm_add_sq_real]
  have hRnorm : ‖R - P‖ = t * ‖Q - P‖ := by
    rw [hray, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hRinner : inner ℝ (R - P) (P - O) = t * inner ℝ (Q - P) (P - O) := by
    rw [hray, inner_smul_left, RCLike.conj_to_real]
  have hdist : dist P Q * dist P R = t * ‖Q - P‖ ^ 2 := by
    rw [dist_eq_norm', dist_eq_norm', hRnorm]
    ring
  rw [hdist]
  have hsub : 1 - t ≠ 0 := sub_ne_zero.mpr ht_ne.symm
  apply mul_left_cancel₀ hsub
  have hsq : ‖Q - O‖ ^ 2 = ‖R - O‖ ^ 2 := by rw [heq]
  calc
    (1 - t) * (‖P - O‖ ^ 2 - ‖Q - O‖ ^ 2)
        = (1 - t) * ‖P - O‖ ^ 2 - (‖R - O‖ ^ 2 - t * ‖Q - O‖ ^ 2) := by linarith [hsq]
    _ = (1 - t) * ‖P - O‖ ^ 2 -
          ((‖R - P‖ ^ 2 + 2 * inner ℝ (R - P) (P - O) + ‖P - O‖ ^ 2) -
            t * (‖Q - P‖ ^ 2 + 2 * inner ℝ (Q - P) (P - O) + ‖P - O‖ ^ 2)) := by
        rw [hn1, hn2]
    _ = (1 - t) * (t * ‖Q - P‖ ^ 2) := by rw [hRnorm, hRinner]; ring

/-- Power of `A` with respect to the circumcircle of `△A'C'E'`. -/
theorem power_of_point_a_a'c'e' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar2 : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F])
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    let E' := paraVertexE' A B C
    let O₁ := (Affine.Simplex.mk ![paraVertexA' C D E, paraVertexC' E F A, paraVertexE' A B C]
      (affineIndependent_a'c'e' hXYZ)).circumcenter
    ‖A - O₁‖ ^ 2 - ‖E' - O₁‖ ^ 2 = dist B C * dist E F := by
  dsimp only
  set A' := paraVertexA' C D E
  set C' := paraVertexC' E F A
  set E' := paraVertexE' A B C
  set T₁ := mkTri (affineIndependent_a'c'e' hXYZ)
  obtain ⟨t, ht_pos, ht_vec⟩ := opposite_side_same_direction_bc_ef h hpar2
  have hEA : E' - A = C - B := by simp [E']; abel
  have hCA : C' - A = E - F := by simp [C']; abel
  have hray : C' - A = t • (E' - A) := by
    rw [hCA, hEA]
    have hFE : E - F = -(F - E) := by abel
    have hCB : C - B = -(B - C) := by abel
    rw [hFE, hCB, ht_vec]
    module
  have ht_ne : t ≠ 1 := by
    intro ht1
    rw [ht1, one_smul] at hray
    have hCE' : C' = E' := sub_left_injective hray
    have h12 := (affineIndependent_a'c'e' hXYZ).injective.ne (by decide : (1 : Fin 3) ≠ 2)
    simp only [Matrix.cons_val_one, Matrix.cons_val_two] at h12
    exact h12 hCE'
  have heq : ‖E' - T₁.circumcenter‖ = ‖C' - T₁.circumcenter‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (T₁.dist_circumcenter_eq_circumradius 2).trans
      (T₁.dist_circumcenter_eq_circumradius 1).symm
  have hpow := sq_norm_sub_eq_mul_dist_of_ray ht_pos ht_ne hray heq
  have hdist1 : dist A E' = dist B C := by
    rw [dist_eq_norm', dist_eq_norm', hEA, norm_sub_rev]
  have hdist2 : dist A C' = dist E F := by
    rw [dist_eq_norm', dist_eq_norm', hCA, norm_sub_rev]
  rw [hpow, hdist1, hdist2]

/-- Power of `C` with respect to the circumcircle of `△A'C'E'`. -/
theorem power_of_point_c_a'c'e' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar1 : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    let A' := paraVertexA' C D E
    let O₁ := (Affine.Simplex.mk ![paraVertexA' C D E, paraVertexC' E F A, paraVertexE' A B C]
      (affineIndependent_a'c'e' hXYZ)).circumcenter
    ‖C - O₁‖ ^ 2 - ‖A' - O₁‖ ^ 2 = dist A B * dist D E := by
  dsimp only
  set A' := paraVertexA' C D E
  set C' := paraVertexC' E F A
  set E' := paraVertexE' A B C
  set T₁ := mkTri (affineIndependent_a'c'e' hXYZ)
  obtain ⟨t, ht_pos, ht_vec⟩ := opposite_side_same_direction_ab_de h hpar1
  have hEC : E' - C = A - B := by simp [E']; abel
  have hAC : A' - C = E - D := by simp [A']; abel
  have hray : A' - C = t • (E' - C) := by
    rw [hAC, hEC, ht_vec]
  have ht_ne : t ≠ 1 := by
    intro ht1
    rw [ht1, one_smul] at hray
    have hAE' : A' = E' := sub_left_injective hray
    have h02 := (affineIndependent_a'c'e' hXYZ).injective.ne (by decide : (0 : Fin 3) ≠ 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two] at h02
    exact h02 hAE'
  have heq : ‖E' - T₁.circumcenter‖ = ‖A' - T₁.circumcenter‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (T₁.dist_circumcenter_eq_circumradius 2).trans
      (T₁.dist_circumcenter_eq_circumradius 0).symm
  have hpow := sq_norm_sub_eq_mul_dist_of_ray ht_pos ht_ne hray heq
  have hdist1 : dist C E' = dist A B := by
    rw [dist_eq_norm', dist_eq_norm', hEC, norm_sub_rev]
  have hdist2 : dist C A' = dist D E := by
    rw [dist_eq_norm', dist_eq_norm', hAC, norm_sub_rev]
  change ‖C - T₁.circumcenter‖ ^ 2 - ‖A' - T₁.circumcenter‖ ^ 2 = dist A B * dist D E
  rw [← heq, hpow, hdist1, hdist2]

/-- Power of `E` with respect to the circumcircle of `△A'C'E'`. -/
theorem power_of_point_e_a'c'e' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar3 : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A])
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    let C' := paraVertexC' E F A
    let O₁ := (Affine.Simplex.mk ![paraVertexA' C D E, paraVertexC' E F A, paraVertexE' A B C]
      (affineIndependent_a'c'e' hXYZ)).circumcenter
    ‖E - O₁‖ ^ 2 - ‖C' - O₁‖ ^ 2 = dist C D * dist F A := by
  dsimp only
  set A' := paraVertexA' C D E
  set C' := paraVertexC' E F A
  set E' := paraVertexE' A B C
  set T₁ := mkTri (affineIndependent_a'c'e' hXYZ)
  obtain ⟨t, ht_pos, ht_vec⟩ := opposite_side_same_direction_cd_fa h hpar3
  have hAE : A' - E = C - D := by simp [A']; abel
  have hCE : C' - E = A - F := by simp [C']; abel
  have hray : C' - E = t • (A' - E) := by
    rw [hCE, hAE, ht_vec]
  have ht_ne : t ≠ 1 := by
    intro ht1
    rw [ht1, one_smul] at hray
    have hCA' : C' = A' := sub_left_injective hray
    have h10 := (affineIndependent_a'c'e' hXYZ).injective.ne (by decide : (1 : Fin 3) ≠ 0)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h10
    exact h10 hCA'
  have heq : ‖A' - T₁.circumcenter‖ = ‖C' - T₁.circumcenter‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (T₁.dist_circumcenter_eq_circumradius 0).trans
      (T₁.dist_circumcenter_eq_circumradius 1).symm
  have hpow := sq_norm_sub_eq_mul_dist_of_ray ht_pos ht_ne hray heq
  have hdist1 : dist E A' = dist C D := by
    rw [dist_eq_norm', dist_eq_norm', hAE, norm_sub_rev]
  have hdist2 : dist E C' = dist F A := by
    rw [dist_eq_norm', dist_eq_norm', hCE, norm_sub_rev]
  change ‖E - T₁.circumcenter‖ ^ 2 - ‖C' - T₁.circumcenter‖ ^ 2 = dist C D * dist F A
  rw [← heq, hpow, hdist1, hdist2]

private lemma circumcenter_eq_of_equidistant
    {P Q R O : EuclideanSpace ℝ (Fin 2)}
    (hind : AffineIndependent ℝ ![P, Q, R])
    (hPQ : dist P O = dist Q O) (hQR : dist Q O = dist R O) :
    (mkTri hind).circumcenter = O := by
  symm
  refine (mkTri hind).eq_circumcenter_of_dist_eq (r := dist P O) ?_ ?_
  · have htop : affineSpan ℝ (Set.range (![P, Q, R] : Fin 3 → EuclideanSpace ℝ (Fin 2))) = ⊤ :=
      hind.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
    rw [htop]
    trivial
  · intro i
    fin_cases i
    · rfl
    · exact hPQ.symm
    · exact (hPQ.trans hQR).symm

/-- When `AB * DE = BC * EF = CD * FA`, the circumcenters of `△ACE` and `△A'C'E'` coincide. -/
theorem circumcenter_ace_eq_circumcenter_a'c'e' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar1 : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
    (hpar2 : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F])
    (hpar3 : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A])
    (hprod1 : dist A B * dist D E = dist B C * dist E F)
    (hprod2 : dist B C * dist E F = dist C D * dist F A)
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    (Affine.Simplex.mk ![A, C, E] (affineIndependent_ace h)).circumcenter =
      (Affine.Simplex.mk ![paraVertexA' C D E, paraVertexC' E F A, paraVertexE' A B C]
        (affineIndependent_a'c'e' hXYZ)).circumcenter := by
  set T₁ := mkTri (affineIndependent_a'c'e' hXYZ)
  set O₁ := T₁.circumcenter
  have hpowA : ‖A - O₁‖ ^ 2 - ‖paraVertexE' A B C - O₁‖ ^ 2 = dist B C * dist E F :=
    power_of_point_a_a'c'e' h hpar2 hXYZ
  have hpowC : ‖C - O₁‖ ^ 2 - ‖paraVertexA' C D E - O₁‖ ^ 2 = dist A B * dist D E :=
    power_of_point_c_a'c'e' h hpar1 hXYZ
  have hpowE : ‖E - O₁‖ ^ 2 - ‖paraVertexC' E F A - O₁‖ ^ 2 = dist C D * dist F A :=
    power_of_point_e_a'c'e' h hpar3 hXYZ
  have hrAC : ‖paraVertexA' C D E - O₁‖ ^ 2 = ‖paraVertexC' E F A - O₁‖ ^ 2 := by
    have hr : ‖paraVertexA' C D E - O₁‖ = ‖paraVertexC' E F A - O₁‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (T₁.dist_circumcenter_eq_circumradius 0).trans
        (T₁.dist_circumcenter_eq_circumradius 1).symm
    rw [hr]
  have hrCE : ‖paraVertexC' E F A - O₁‖ ^ 2 = ‖paraVertexE' A B C - O₁‖ ^ 2 := by
    have hr : ‖paraVertexC' E F A - O₁‖ = ‖paraVertexE' A B C - O₁‖ := by
      rw [← dist_eq_norm, ← dist_eq_norm]
      exact (T₁.dist_circumcenter_eq_circumradius 1).trans
        (T₁.dist_circumcenter_eq_circumradius 2).symm
    rw [hr]
  have hsqAC : ‖A - O₁‖ ^ 2 = ‖C - O₁‖ ^ 2 := by linarith
  have hsqCE : ‖C - O₁‖ ^ 2 = ‖E - O₁‖ ^ 2 := by linarith
  have hdistAC : dist A O₁ = dist C O₁ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (A - O₁), norm_nonneg (C - O₁)]
  have hdistCE : dist C O₁ = dist E O₁ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (C - O₁), norm_nonneg (E - O₁)]
  exact circumcenter_eq_of_equidistant (affineIndependent_ace h) hdistAC hdistCE

/-- When `AB * DE = BC * EF = CD * FA`, the circumcenters of `△BDF` and `△B'D'F'` coincide. -/
theorem circumcenter_bdf_eq_circumcenter_b'd'f' {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar1 : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
    (hpar2 : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F])
    (hpar3 : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A])
    (hprod1 : dist A B * dist D E = dist B C * dist E F)
    (hprod2 : dist B C * dist E F = dist C D * dist F A)
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    (Affine.Simplex.mk ![B, D, F] (affineIndependent_bdf h)).circumcenter =
      (Affine.Simplex.mk ![paraVertexB' D E F, paraVertexD' F A B, paraVertexF' B C D]
        (affineIndependent_b'd'f' hXYZ)).circumcenter := by
  set T₂ := mkTri (affineIndependent_b'd'f' hXYZ)
  set O₂ := T₂.circumcenter
  obtain ⟨t₁, ht₁_pos, ht₁_vec⟩ := opposite_side_same_direction_ab_de h hpar1
  obtain ⟨t₂, ht₂_pos, ht₂_vec⟩ := opposite_side_same_direction_bc_ef h hpar2
  obtain ⟨t₃, ht₃_pos, ht₃_vec⟩ := opposite_side_same_direction_cd_fa h hpar3
  have hFB : paraVertexF' B C D - B = D - C := by simp; abel
  have hDB : paraVertexD' F A B - B = F - A := by simp; abel
  have hrayB : paraVertexD' F A B - B = t₃ • (paraVertexF' B C D - B) := by
    rw [hDB, hFB]
    have hFA : F - A = -(A - F) := by abel
    have hDC : D - C = -(C - D) := by abel
    rw [hFA, hDC, ht₃_vec]
    module
  have ht₃_ne : t₃ ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hrayB
    have hDF' : paraVertexD' F A B = paraVertexF' B C D := sub_left_injective hrayB
    have h12 := (affineIndependent_b'd'f' hXYZ).injective.ne (by decide : (1 : Fin 3) ≠ 2)
    simp only [Matrix.cons_val_one, Matrix.cons_val_two] at h12
    exact h12 hDF'
  have heqFB : ‖paraVertexF' B C D - O₂‖ = ‖paraVertexD' F A B - O₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (T₂.dist_circumcenter_eq_circumradius 2).trans
      (T₂.dist_circumcenter_eq_circumradius 1).symm
  have hpowB : ‖B - O₂‖ ^ 2 - ‖paraVertexF' B C D - O₂‖ ^ 2 = dist C D * dist F A := by
    rw [sq_norm_sub_eq_mul_dist_of_ray ht₃_pos ht₃_ne hrayB heqFB,
      dist_eq_norm', dist_eq_norm', hFB, hDB, dist_eq_norm', dist_eq_norm',
      norm_sub_rev D C, norm_sub_rev F A, mul_comm]
  have hBD : paraVertexB' D E F - D = F - E := by simp; abel
  have hFD : paraVertexF' B C D - D = B - C := by simp; abel
  have hrayD : paraVertexB' D E F - D = t₂ • (paraVertexF' B C D - D) := by
    rw [hBD, hFD, ht₂_vec]
  have ht₂_ne : t₂ ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hrayD
    have hBF' : paraVertexB' D E F = paraVertexF' B C D := sub_left_injective hrayD
    have h02 := (affineIndependent_b'd'f' hXYZ).injective.ne (by decide : (0 : Fin 3) ≠ 2)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_two] at h02
    exact h02 hBF'
  have heqFD : ‖paraVertexF' B C D - O₂‖ = ‖paraVertexB' D E F - O₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (T₂.dist_circumcenter_eq_circumradius 2).trans
      (T₂.dist_circumcenter_eq_circumradius 0).symm
  have hpowD : ‖D - O₂‖ ^ 2 - ‖paraVertexF' B C D - O₂‖ ^ 2 = dist B C * dist E F := by
    rw [sq_norm_sub_eq_mul_dist_of_ray ht₂_pos ht₂_ne hrayD heqFD,
      dist_eq_norm', dist_eq_norm', hFD, hBD, dist_eq_norm', dist_eq_norm',
      norm_sub_rev B C, norm_sub_rev F E, mul_comm]
  have hDF : paraVertexD' F A B - F = B - A := by simp; abel
  have hBF : paraVertexB' D E F - F = D - E := by simp; abel
  have hrayF : paraVertexB' D E F - F = t₁ • (paraVertexD' F A B - F) := by
    rw [hBF, hDF]
    have hDE : D - E = -(E - D) := by abel
    have hBA : B - A = -(A - B) := by abel
    rw [hDE, hBA, ht₁_vec]
    module
  have ht₁_ne : t₁ ≠ 1 := by
    intro h1
    rw [h1, one_smul] at hrayF
    have hBD' : paraVertexB' D E F = paraVertexD' F A B := sub_left_injective hrayF
    have h01 := (affineIndependent_b'd'f' hXYZ).injective.ne (by decide : (0 : Fin 3) ≠ 1)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    exact h01 hBD'
  have heqDF : ‖paraVertexD' F A B - O₂‖ = ‖paraVertexB' D E F - O₂‖ := by
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact (T₂.dist_circumcenter_eq_circumradius 1).trans
      (T₂.dist_circumcenter_eq_circumradius 0).symm
  have hpowF : ‖F - O₂‖ ^ 2 - ‖paraVertexD' F A B - O₂‖ ^ 2 = dist A B * dist D E := by
    rw [sq_norm_sub_eq_mul_dist_of_ray ht₁_pos ht₁_ne hrayF heqDF,
      dist_eq_norm', dist_eq_norm', hDF, hBF, dist_eq_norm', dist_eq_norm',
      norm_sub_rev B A, norm_sub_rev D E, mul_comm]
  have hrBF : ‖paraVertexF' B C D - O₂‖ ^ 2 = ‖paraVertexB' D E F - O₂‖ ^ 2 := by
    rw [heqFD]
  have hrFD : ‖paraVertexB' D E F - O₂‖ ^ 2 = ‖paraVertexD' F A B - O₂‖ ^ 2 := by
    rw [heqDF]
  have hsqBD : ‖B - O₂‖ ^ 2 = ‖D - O₂‖ ^ 2 := by linarith
  have hsqDF : ‖D - O₂‖ ^ 2 = ‖F - O₂‖ ^ 2 := by linarith
  have hdistBD : dist B O₂ = dist D O₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (B - O₂), norm_nonneg (D - O₂)]
  have hdistDF : dist D O₂ = dist F O₂ := by
    rw [dist_eq_norm, dist_eq_norm]
    nlinarith [norm_nonneg (D - O₂), norm_nonneg (F - O₂)]
  exact circumcenter_eq_of_equidistant (affineIndependent_bdf h) hdistBD hdistDF

/-! ### Medial Triangle Orthocenter, Midpoint Theorem, Collinearity, and Non-Vacuity -/

/-- The vertices of the medial triangle of a nondegenerate planar triangle are affinely
independent. -/
theorem medial_affineIndependent {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![P, Q, R]) :
    AffineIndependent ℝ ![midpoint ℝ Q R, midpoint ℝ R P, midpoint ℝ P Q] := by
  rw [← cross2_ne_zero_iff_affineIndependent] at h ⊢
  have h1 : midpoint ℝ R P - midpoint ℝ Q R = (-(1 / 2 : ℝ)) • (Q - P) := by
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  have h2 : midpoint ℝ P Q - midpoint ℝ Q R = (-(1 / 2 : ℝ)) • (R - P) := by
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module
  rw [h1, h2, cross2_smul_left, cross2_smul_right]
  intro hzero
  apply h
  linarith

/-- The orthocenter of the medial triangle of a nondegenerate planar triangle equals the
circumcenter of the original triangle. -/
theorem medialTriangle_orthocenter_eq_circumcenter {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![P, Q, R]) :
    Affine.Triangle.orthocenter (Affine.Simplex.mk
      ![midpoint ℝ Q R, midpoint ℝ R P, midpoint ℝ P Q] (medial_affineIndependent h)) =
      (Affine.Simplex.mk ![P, Q, R] h).circumcenter := by
  set T := mkTri h
  set Tm := mkTri (medial_affineIndependent h)
  set O := T.circumcenter
  set H := Affine.Triangle.orthocenter T
  have hSylv : H - O = (P - O) + (Q - O) + (R - O) := by
    have hs := Affine.Triangle.orthocenter_vsub_circumcenter_eq_sum_vsub T
    rw [Fin.sum_univ_three] at hs
    simp only [T, mkTri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vsub_eq_sub] at hs
    exact hs
  have hH : H = P + Q + R - (2 : ℝ) • O := by
    calc
      H = (H - O) + O := by abel
      _ = ((P - O) + (Q - O) + (R - O)) + O := by rw [hSylv]
      _ = P + Q + R - (2 : ℝ) • O := by module
  set N := midpoint ℝ O H
  have hN : N = (1 / 2 : ℝ) • (P + Q + R - O) := by
    simp only [N, midpoint_eq_smul_add, invOf_eq_inv, hH]
    module
  have hdist0 : dist (midpoint ℝ Q R) N = (1 / 2 : ℝ) * T.circumradius := by
    rw [dist_eq_norm]
    have hv : midpoint ℝ Q R - N = (1 / 2 : ℝ) • (O - P) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv, hN]
      module
    rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev, ← dist_eq_norm]
    exact congrArg ((1 / 2 : ℝ) * ·) (T.dist_circumcenter_eq_circumradius 0)
  have hdist1 : dist (midpoint ℝ R P) N = (1 / 2 : ℝ) * T.circumradius := by
    rw [dist_eq_norm]
    have hv : midpoint ℝ R P - N = (1 / 2 : ℝ) • (O - Q) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv, hN]
      module
    rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev, ← dist_eq_norm]
    exact congrArg ((1 / 2 : ℝ) * ·) (T.dist_circumcenter_eq_circumradius 1)
  have hdist2 : dist (midpoint ℝ P Q) N = (1 / 2 : ℝ) * T.circumradius := by
    rw [dist_eq_norm]
    have hv : midpoint ℝ P Q - N = (1 / 2 : ℝ) • (O - R) := by
      simp only [midpoint_eq_smul_add, invOf_eq_inv, hN]
      module
    rw [hv, norm_smul, Real.norm_of_nonneg (by norm_num), norm_sub_rev, ← dist_eq_norm]
    exact congrArg ((1 / 2 : ℝ) * ·) (T.dist_circumcenter_eq_circumradius 2)
  have hOm : Tm.circumcenter = N :=
    circumcenter_eq_of_equidistant (medial_affineIndependent h)
      (hdist0.trans hdist1.symm) (hdist1.trans hdist2.symm)
  have hSylv_m : Affine.Triangle.orthocenter Tm - N =
      (midpoint ℝ Q R - N) + (midpoint ℝ R P - N) + (midpoint ℝ P Q - N) := by
    have hs := Affine.Triangle.orthocenter_vsub_circumcenter_eq_sum_vsub Tm
    rw [Fin.sum_univ_three] at hs
    simp only [Tm, mkTri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vsub_eq_sub, hOm] at hs
    exact hs
  calc
    Affine.Triangle.orthocenter Tm = (Affine.Triangle.orthocenter Tm - N) + N := by abel
    _ = ((midpoint ℝ Q R - N) + (midpoint ℝ R P - N) + (midpoint ℝ P Q - N)) + N := by
        rw [hSylv_m]
    _ = (midpoint ℝ Q R + midpoint ℝ R P + midpoint ℝ P Q) - (2 : ℝ) • N := by module
    _ = O := by
        simp only [midpoint_eq_smul_add, invOf_eq_inv, hN]
        module

/-- The orthocenter of `△XYZ` is the midpoint of the segment connecting the circumcenters of
`△A'C'E'` and `△B'D'F'`. -/
theorem orthocenter_xyz_eq_midpoint_circumcenters {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    Affine.Triangle.orthocenter
      (Affine.Simplex.mk ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F] hXYZ) =
      midpoint ℝ
        (Affine.Simplex.mk ![paraVertexA' C D E, paraVertexC' E F A, paraVertexE' A B C]
          (affineIndependent_a'c'e' hXYZ)).circumcenter
        (Affine.Simplex.mk ![paraVertexB' D E F, paraVertexD' F A B, paraVertexF' B C D]
          (affineIndependent_b'd'f' hXYZ)).circumcenter := by
  set A' := paraVertexA' C D E
  set C' := paraVertexC' E F A
  set E' := paraVertexE' A B C
  set B' := paraVertexB' D E F
  set D' := paraVertexD' F A B
  set F' := paraVertexF' B C D
  set T₁ := mkTri (affineIndependent_a'c'e' hXYZ)
  set T₂ := mkTri (affineIndependent_b'd'f' hXYZ)
  set O₁ := T₁.circumcenter
  set v := D' - A'
  obtain ⟨hv1, hv2⟩ := triangle_b'd'f'_translate_of_a'c'e' A B C D E F
  have hB' : B' = E' + v := by
    have hv : B' - E' = v := hv2.symm.trans hv1.symm
    calc
      B' = (B' - E') + E' := by abel
      _ = E' + v := by rw [hv]; abel
  have hD' : D' = A' + v := by
    calc
      D' = (D' - A') + A' := by abel
      _ = A' + v := by simp only [v]; abel
  have hF' : F' = C' + v := by
    have hv : F' - C' = v := hv1.symm
    calc
      F' = (F' - C') + C' := by abel
      _ = C' + v := by rw [hv]; abel
  have hO₂ : T₂.circumcenter = O₁ + v := by
    refine circumcenter_eq_of_equidistant (affineIndependent_b'd'f' hXYZ) ?_ ?_
    · change dist B' (O₁ + v) = dist D' (O₁ + v)
      rw [dist_eq_norm, dist_eq_norm, hB', hD']
      have hBE' : E' + v - (O₁ + v) = E' - O₁ := by abel
      have hDA' : A' + v - (O₁ + v) = A' - O₁ := by abel
      rw [hBE', hDA', ← dist_eq_norm, ← dist_eq_norm]
      exact (T₁.dist_circumcenter_eq_circumradius 2).trans
        (T₁.dist_circumcenter_eq_circumradius 0).symm
    · change dist D' (O₁ + v) = dist F' (O₁ + v)
      rw [dist_eq_norm, dist_eq_norm, hD', hF']
      have hDA' : A' + v - (O₁ + v) = A' - O₁ := by abel
      have hFC' : C' + v - (O₁ + v) = C' - O₁ := by abel
      rw [hDA', hFC', ← dist_eq_norm, ← dist_eq_norm]
      exact (T₁.dist_circumcenter_eq_circumradius 0).trans
        (T₁.dist_circumcenter_eq_circumradius 1).symm
  set Tm₁ := mkTri (medial_affineIndependent (affineIndependent_a'c'e' hXYZ))
  have hX : midpoint ℝ A D = midpoint ℝ C' E' + (1 / 2 : ℝ) • v := by
    calc
      midpoint ℝ A D = midpoint ℝ (midpoint ℝ C' E') (midpoint ℝ B' F') :=
        midpoint_ad_eq_midpoint_midpoints A B C D E F
      _ = midpoint ℝ (midpoint ℝ C' E') (midpoint ℝ (E' + v) (C' + v)) := by rw [hB', hF']
      _ = midpoint ℝ C' E' + (1 / 2 : ℝ) • v := by
        simp only [midpoint_eq_smul_add, invOf_eq_inv]
        module
  have hY : midpoint ℝ B E = midpoint ℝ A' C' + (1 / 2 : ℝ) • v := by
    calc
      midpoint ℝ B E = midpoint ℝ (midpoint ℝ A' C') (midpoint ℝ D' F') :=
        midpoint_be_eq_midpoint_midpoints A B C D E F
      _ = midpoint ℝ (midpoint ℝ A' C') (midpoint ℝ (A' + v) (C' + v)) := by rw [hD', hF']
      _ = midpoint ℝ A' C' + (1 / 2 : ℝ) • v := by
        simp only [midpoint_eq_smul_add, invOf_eq_inv]
        module
  have hZ : midpoint ℝ C F = midpoint ℝ E' A' + (1 / 2 : ℝ) • v := by
    calc
      midpoint ℝ C F = midpoint ℝ (midpoint ℝ A' E') (midpoint ℝ B' D') :=
        midpoint_cf_eq_midpoint_midpoints A B C D E F
      _ = midpoint ℝ (midpoint ℝ A' E') (midpoint ℝ (E' + v) (A' + v)) := by rw [hB', hD']
      _ = midpoint ℝ E' A' + (1 / 2 : ℝ) • v := by
        simp only [midpoint_eq_smul_add, invOf_eq_inv]
        module
  have hO_xyz : (mkTri hXYZ).circumcenter = Tm₁.circumcenter + (1 / 2 : ℝ) • v := by
    refine circumcenter_eq_of_equidistant hXYZ ?_ ?_
    · rw [dist_eq_norm, dist_eq_norm, hX, hY]
      have h1 : midpoint ℝ C' E' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v) =
          midpoint ℝ C' E' - Tm₁.circumcenter := by abel
      have h2 : midpoint ℝ A' C' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v) =
          midpoint ℝ A' C' - Tm₁.circumcenter := by abel
      rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm]
      exact (Tm₁.dist_circumcenter_eq_circumradius 0).trans
        (Tm₁.dist_circumcenter_eq_circumradius 2).symm
    · rw [dist_eq_norm, dist_eq_norm, hY, hZ]
      have h1 : midpoint ℝ A' C' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v) =
          midpoint ℝ A' C' - Tm₁.circumcenter := by abel
      have h2 : midpoint ℝ E' A' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v) =
          midpoint ℝ E' A' - Tm₁.circumcenter := by abel
      rw [h1, h2, ← dist_eq_norm, ← dist_eq_norm]
      exact (Tm₁.dist_circumcenter_eq_circumradius 2).trans
        (Tm₁.dist_circumcenter_eq_circumradius 1).symm
  have hSylv_xyz : Affine.Triangle.orthocenter (mkTri hXYZ) - (mkTri hXYZ).circumcenter =
      (midpoint ℝ A D - (mkTri hXYZ).circumcenter) +
      (midpoint ℝ B E - (mkTri hXYZ).circumcenter) +
      (midpoint ℝ C F - (mkTri hXYZ).circumcenter) := by
    have hs := Affine.Triangle.orthocenter_vsub_circumcenter_eq_sum_vsub (mkTri hXYZ)
    rw [Fin.sum_univ_three] at hs
    simp only [mkTri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vsub_eq_sub] at hs
    exact hs
  have hSylv_m1 : Affine.Triangle.orthocenter Tm₁ - Tm₁.circumcenter =
      (midpoint ℝ C' E' - Tm₁.circumcenter) +
      (midpoint ℝ E' A' - Tm₁.circumcenter) +
      (midpoint ℝ A' C' - Tm₁.circumcenter) := by
    have hs := Affine.Triangle.orthocenter_vsub_circumcenter_eq_sum_vsub Tm₁
    rw [Fin.sum_univ_three] at hs
    simp only [Tm₁, mkTri, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      vsub_eq_sub] at hs
    exact hs
  rw [hO_xyz] at hSylv_xyz
  conv_rhs at hSylv_xyz => rw [hX, hY, hZ]
  have hH_xyz : Affine.Triangle.orthocenter (mkTri hXYZ) =
      Affine.Triangle.orthocenter Tm₁ + (1 / 2 : ℝ) • v := by
    calc
      Affine.Triangle.orthocenter (mkTri hXYZ)
          = (Affine.Triangle.orthocenter (mkTri hXYZ) - (Tm₁.circumcenter + (1 / 2 : ℝ) • v)) +
              (Tm₁.circumcenter + (1 / 2 : ℝ) • v) := by abel
      _ = ((midpoint ℝ C' E' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v)) +
            (midpoint ℝ A' C' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v)) +
            (midpoint ℝ E' A' + (1 / 2 : ℝ) • v - (Tm₁.circumcenter + (1 / 2 : ℝ) • v))) +
            (Tm₁.circumcenter + (1 / 2 : ℝ) • v) := by rw [hSylv_xyz]
      _ = ((midpoint ℝ C' E' - Tm₁.circumcenter) + (midpoint ℝ E' A' - Tm₁.circumcenter) +
            (midpoint ℝ A' C' - Tm₁.circumcenter)) + Tm₁.circumcenter + (1 / 2 : ℝ) • v := by
          module
      _ = (Affine.Triangle.orthocenter Tm₁ - Tm₁.circumcenter) +
            Tm₁.circumcenter + (1 / 2 : ℝ) • v := by
          rw [← hSylv_m1]
      _ = Affine.Triangle.orthocenter Tm₁ + (1 / 2 : ℝ) • v := by abel
  change Affine.Triangle.orthocenter (mkTri hXYZ) = midpoint ℝ T₁.circumcenter T₂.circumcenter
  rw [hH_xyz, medialTriangle_orthocenter_eq_circumcenter (affineIndependent_a'c'e' hXYZ), hO₂]
  simp only [O₁, midpoint_eq_smul_add, invOf_eq_inv]
  module

/-- **USAMO 2021 Problem 6 (Midpoint Strengthening)**: For a convex hexagon `ABCDEF` with
`AB ∥ DE`, `BC ∥ EF`, `CD ∥ FA`, and `AB * DE = BC * EF = CD * FA`, the orthocenter of the
midpoint triangle `△XYZ` of the main diagonals `AD`, `BE`, `CF` is the midpoint of the segment
connecting the circumcenters of `△ACE` and `△BDF`. -/
theorem usamo2021_problem6_midpoint {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar1 : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
    (hpar2 : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F])
    (hpar3 : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A])
    (hprod1 : dist A B * dist D E = dist B C * dist E F)
    (hprod2 : dist B C * dist E F = dist C D * dist F A)
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    Affine.Triangle.orthocenter
      (Affine.Simplex.mk ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F] hXYZ) =
      midpoint ℝ
        (Affine.Simplex.mk ![A, C, E] (affineIndependent_ace h)).circumcenter
        (Affine.Simplex.mk ![B, D, F] (affineIndependent_bdf h)).circumcenter := by
  rw [circumcenter_ace_eq_circumcenter_a'c'e' h hpar1 hpar2 hpar3 hprod1 hprod2 hXYZ,
    circumcenter_bdf_eq_circumcenter_b'd'f' h hpar1 hpar2 hpar3 hprod1 hprod2 hXYZ]
  exact orthocenter_xyz_eq_midpoint_circumcenters hXYZ

/-- **USAMO 2021 Problem 6**: For a convex hexagon `ABCDEF` with `AB ∥ DE`, `BC ∥ EF`, `CD ∥ FA`,
and `AB * DE = BC * EF = CD * FA`, the circumcenter of `△ACE`, the circumcenter of `△BDF`, and
the orthocenter of `△XYZ` (where `X`, `Y`, `Z` are the midpoints of `AD`, `BE`, `CF`) are
collinear. -/
theorem usamo2021_problem6 {A B C D E F : EuclideanSpace ℝ (Fin 2)}
    (h : IsConvexHexagon A B C D E F)
    (hpar1 : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
    (hpar2 : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F])
    (hpar3 : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A])
    (hprod1 : dist A B * dist D E = dist B C * dist E F)
    (hprod2 : dist B C * dist E F = dist C D * dist F A)
    (hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]) :
    Collinear ℝ {(Affine.Simplex.mk ![A, C, E] (affineIndependent_ace h)).circumcenter,
      (Affine.Simplex.mk ![B, D, F] (affineIndependent_bdf h)).circumcenter,
      Affine.Triangle.orthocenter
        (Affine.Simplex.mk ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F] hXYZ)} := by
  rw [usamo2021_problem6_midpoint h hpar1 hpar2 hpar3 hprod1 hprod2 hXYZ]
  set O₁ := (Affine.Simplex.mk ![A, C, E] (affineIndependent_ace h)).circumcenter
  set O₂ := (Affine.Simplex.mk ![B, D, F] (affineIndependent_bdf h)).circumcenter
  rw [collinear_iff_of_mem (Set.mem_insert O₁ _)]
  refine ⟨O₂ - O₁, ?_⟩
  intro P hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  rcases hP with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · refine ⟨1 / 2, ?_⟩
    rw [vadd_eq_add]
    simp only [midpoint_eq_smul_add, invOf_eq_inv]
    module

private noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

private lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x := by simp [pt2]

private lemma pt2_one (x y : ℝ) : pt2 x y 1 = y := by simp [pt2]

private lemma dist_pt2_of_sq {x₁ y₁ x₂ y₂ d : ℝ} (hd : 0 ≤ d)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2) :
    dist (pt2 x₁ y₁) (pt2 x₂ y₂) = d := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]
  rw [hsq, Real.sqrt_sq hd]

private lemma parallel_line_of_vec {P₁ P₂ Q₁ Q₂ : EuclideanSpace ℝ (Fin 2)} {c : ℝ}
    (hc : c ≠ 0) (hv : Q₂ - Q₁ = c • (P₂ - P₁)) :
    AffineSubspace.Parallel line[ℝ, P₁, P₂] line[ℝ, Q₁, Q₂] := by
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ?_⟩
  · rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair,
      vsub_eq_sub, vsub_eq_sub]
    have h1 : P₁ - P₂ = (-1 : ℝ) • (P₂ - P₁) := by module
    have h2 : Q₁ - Q₂ = (-c) • (P₂ - P₁) := by
      calc
        Q₁ - Q₂ = -(Q₂ - Q₁) := by abel
        _ = -(c • (P₂ - P₁)) := by rw [hv]
        _ = (-c) • (P₂ - P₁) := by module
    rw [h1, h2, Submodule.span_singleton_smul_eq (neg_ne_zero.mpr one_ne_zero).isUnit,
      Submodule.span_singleton_smul_eq (neg_ne_zero.mpr hc).isUnit]
  · have hne1 : line[ℝ, P₁, P₂] ≠ ⊥ := by
      intro hbot
      have hp := left_mem_affineSpan_pair ℝ P₁ P₂
      rw [hbot] at hp
      exact hp
    have hne2 : line[ℝ, Q₁, Q₂] ≠ ⊥ := by
      intro hbot
      have hq := left_mem_affineSpan_pair ℝ Q₁ Q₂
      rw [hbot] at hq
      exact hq
    exact iff_of_false hne1 hne2

/-- Non-vacuity witness: there exists a non-regular strictly convex hexagon `ABCDEF` satisfying all
hypotheses of `usamo2021_problem6` (with opposite side lengths `(12, 7)`, `(6, 14)`, `(12, 7)`
and common product `84`). -/
theorem usamo2021_problem6_nonvacuous :
    ∃ (A B C D E F : EuclideanSpace ℝ (Fin 2))
      (_ : IsConvexHexagon A B C D E F)
      (_ : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E])
      (_ : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F])
      (_ : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A])
      (_ : dist A B * dist D E = dist B C * dist E F)
      (_ : dist B C * dist E F = dist C D * dist F A)
      (_ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F]),
      dist A B ≠ dist D E ∧ dist A B ≠ dist B C := by
  let A := pt2 0 0
  let B := pt2 (48 / 5) (-36 / 5)
  let C := pt2 (78 / 5) (-36 / 5)
  let D := pt2 (126 / 5) 0
  let E := pt2 (98 / 5) (21 / 5)
  let F := pt2 (28 / 5) (21 / 5)
  have hhex : IsConvexHexagon A B C D E F := by
    left
    dsimp only [IsStrictlyCCWHexagon]
    simp only [cross2_apply, PiLp.sub_apply, A, B, C, D, E, F, pt2_zero, pt2_one]
    norm_num
  have hpar1 : AffineSubspace.Parallel line[ℝ, A, B] line[ℝ, D, E] := by
    refine parallel_line_of_vec (c := -(7 / 12 : ℝ)) (by norm_num) ?_
    ext i
    fin_cases i <;> (simp [A, B, D, E, pt2_zero, pt2_one]; norm_num)
  have hpar2 : AffineSubspace.Parallel line[ℝ, B, C] line[ℝ, E, F] := by
    refine parallel_line_of_vec (c := -(7 / 3 : ℝ)) (by norm_num) ?_
    ext i
    fin_cases i
    · simp [B, C, E, F, pt2_zero]; norm_num
    · simp [B, C, E, F, pt2_one]
  have hpar3 : AffineSubspace.Parallel line[ℝ, C, D] line[ℝ, F, A] := by
    refine parallel_line_of_vec (c := -(7 / 12 : ℝ)) (by norm_num) ?_
    ext i
    fin_cases i <;> (simp [C, D, F, A, pt2_zero, pt2_one]; norm_num)
  have hdAB : dist A B = 12 := dist_pt2_of_sq (by norm_num) (by norm_num)
  have hdBC : dist B C = 6 := dist_pt2_of_sq (by norm_num) (by norm_num)
  have hdCD : dist C D = 12 := dist_pt2_of_sq (by norm_num) (by norm_num)
  have hdDE : dist D E = 7 := dist_pt2_of_sq (by norm_num) (by norm_num)
  have hdEF : dist E F = 14 := dist_pt2_of_sq (by norm_num) (by norm_num)
  have hdFA : dist F A = 7 := dist_pt2_of_sq (by norm_num) (by norm_num)
  have hprod1 : dist A B * dist D E = dist B C * dist E F := by
    rw [hdAB, hdDE, hdBC, hdEF]; norm_num
  have hprod2 : dist B C * dist E F = dist C D * dist F A := by
    rw [hdBC, hdEF, hdCD, hdFA]; norm_num
  have hXYZ : AffineIndependent ℝ ![midpoint ℝ A D, midpoint ℝ B E, midpoint ℝ C F] := by
    rw [← cross2_ne_zero_iff_affineIndependent]
    simp only [cross2_apply, midpoint_eq_smul_add, invOf_eq_inv, PiLp.sub_apply, PiLp.smul_apply,
      PiLp.add_apply, smul_eq_mul, A, B, C, D, E, F, pt2_zero, pt2_one]
    norm_num
  refine ⟨A, B, C, D, E, F, hhex, hpar1, hpar2, hpar3, hprod1, hprod2, hXYZ, ?_, ?_⟩
  · rw [hdAB, hdDE]; norm_num
  · rw [hdAB, hdBC]; norm_num

end Papers.arxiv_2406_09518
