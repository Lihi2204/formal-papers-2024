module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian, "On the
   Intersection of Two Conics", arXiv:2403.08953, https://arxiv.org/abs/2403.08953v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Papers.arxiv_2403_08953.ConicsAndFrames

/-!
# Canonical Parabola Transformation for Conic Intersection

Formalization of the first half of the canonical parabola method (Section 3.1 of Mancini and
Christian, *On the Intersection of Two Conics*, `arXiv:2403.08953`) under standard Lean axioms
(the subsequent quartic reduction and projective intersection set characterization live in
`CanonicalQuartic.lean`).

Given a nonsingular symmetric conic matrix $C_1$ over a field $K$ with $(2 : K) \neq 0$ and
three projectively distinct points $p_1, p_2, p_3 \in C_1$:
1. Quadratic line-intersection formulas (`canonicalPoint1`--`canonicalPoint3Minus`) give points on
   $C_1$ when $a_1, c_1 \neq 0$; over `[IsAlgClosed K]`, every nonsingular symmetric conic admits
   three projectively distinct points without coefficient restrictions.
2. The pole $p_0 = (C_1 p_1) \times_3 (C_1 p_2)$ (`canonicalPole`) satisfies
   $p_1 \cdot (C_1 p_2) \neq 0$, $\det[p_0, p_1, p_2] = -(p_1 \cdot (C_1 p_2))^2 \neq 0$, and
   $p_0^\top C_1 p_0 = -(\det C_1)(p_1 \cdot (C_1 p_2))^2 \neq 0$, giving `NoThreeCollinear4`.
3. `canonicalParabolaFrame C₁ p₁ p₂ p₃` transforms $C_1$ by congruence to a nonzero scalar
   multiple of `canonicalParabolaMatrix` ($x'^2 = y'$).

## Main declarations

* `canonicalPoint1`, `canonicalPoint2`, `canonicalPoint3`, `canonicalPoint3Minus`,
  `exists_canonicalPoints_of_isAlgClosed`, `exists_three_points_on_conic_of_isAlgClosed`.
* `canonicalPole`, `dot_polarLine_ne_zero_of_isOnConic`, `det_canonicalPole_eq`,
  `canonicalPole_quadratic_eq`, `not_isOnConic_canonicalPole`, `canonical_noThreeCollinear4`.
* `canonicalParabolaMatrix`, `canonicalParabolaFrame`, `canonicalParabola_congruence`,
  `isOnConic_canonicalParabolaFrame_iff`, `mem_projectiveConicSet_canonicalParabolaMatrix_iff`,
  `projectiveConicSet_canonical_transform`, `canonicalParabola_witness_rat`.

## Source correspondence

Corresponds to `template.tex`, Section 3.1 (lines 162--209):
Eq. `\eqref{eq:points-on-conic}` (`canonicalPoint1`--`canonicalPoint3Minus`,
`exists_three_points_on_conic_of_isAlgClosed`); Eq. `\eqref{eq:p0}` (`canonicalPole`,
`canonical_noThreeCollinear4`); Eq. `\eqref{eq:c1p-parabola}` (`canonicalParabolaMatrix`,
`canonicalParabola_congruence`).

## Formalization Notes

None. (See `CanonicalQuartic.lean` for the Section 3.1 line 247 degree-reduction analysis.)
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### Projective Plane Cross-Product and Algebraic Closure Helpers -/

section ProjectiveLineHelpers

private lemma cross_cross_right {K : Type*} [CommRing K] (a b c : Fin 3 → K) :
    a ⨯₃ (b ⨯₃ c) = dotProduct a c • b - dotProduct a b • c := by
  ext i; fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private lemma exists_sq_eq_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] (α : K) :
    ∃ r : K, r ^ 2 = α := by
  let q : K[X] := X ^ 2 - C α
  have hdeg : q.natDegree = 2 :=
    le_antisymm ((natDegree_sub_le _ _).trans (by simp)) (le_natDegree_of_ne_zero (by simp [q]))
  have hne : q.degree ≠ 0 := fun h0 ↦ by
    have hnat : q.natDegree = 0 := by rw [natDegree, h0]; rfl
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hne
  exact ⟨r, by simpa [q, Polynomial.IsRoot, sub_eq_zero] using hr⟩

private lemma matrix_conj_apply_basis {K : Type*} [CommRing K] (M A : Matrix (Fin 3) (Fin 3) K)
    (eᵢ eⱼ : Fin 3 → K) (i j : Fin 3)
    (hi : eᵢ = fun k ↦ if k = i then 1 else 0) (hj : eⱼ = fun k ↦ if k = j then 1 else 0) :
    (Aᵀ * M * A) i j = dotProduct (A.mulVec eᵢ) (M.mulVec (A.mulVec eⱼ)) := by
  subst hi hj
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

end ProjectiveLineHelpers

/-! ### Quadratic Line-Intersection Formulas for Three Points on $C_1$ -/

section LineIntersectionPoints

section Defs
variable {K : Type*} [Field K]

/-- First point $[0, (-e_1 + r_1) / (2 c_1), 1]$ on $x = 0$ given $r_1^2 = e_1^2 - 4 c_1 f_1$. -/
def canonicalPoint1 (c₁ e₁ r₁ : K) : Fin 3 → K := ![0, (-e₁ + r₁) / (2 * c₁), 1]
/-- Definitional unfolding of `canonicalPoint1`. -/
theorem canonicalPoint1_def (c₁ e₁ r₁ : K) :
    canonicalPoint1 c₁ e₁ r₁ = ![0, (-e₁ + r₁) / (2 * c₁), 1] := rfl

/-- Second point $[0, (-e_1 - r_1) / (2 c_1), 1]$ on $x = 0$ given $r_1^2 = e_1^2 - 4 c_1 f_1$. -/
def canonicalPoint2 (c₁ e₁ r₁ : K) : Fin 3 → K := ![0, (-e₁ - r₁) / (2 * c₁), 1]
/-- Definitional unfolding of `canonicalPoint2`. -/
theorem canonicalPoint2_def (c₁ e₁ r₁ : K) :
    canonicalPoint2 c₁ e₁ r₁ = ![0, (-e₁ - r₁) / (2 * c₁), 1] := rfl

/-- Third point $[(-d_1 + r_2) / (2 a_1), 0, 1]$ on $y = 0$ given $r_2^2 = d_1^2 - 4 a_1 f_1$. -/
def canonicalPoint3 (a₁ d₁ r₂ : K) : Fin 3 → K := ![(-d₁ + r₂) / (2 * a₁), 0, 1]
/-- Definitional unfolding of `canonicalPoint3`. -/
theorem canonicalPoint3_def (a₁ d₁ r₂ : K) :
    canonicalPoint3 a₁ d₁ r₂ = ![(-d₁ + r₂) / (2 * a₁), 0, 1] := rfl

/-- Alternate third point $[(-d_1 - r_2) / (2 a_1), 0, 1]$ on $y = 0$. -/
def canonicalPoint3Minus (a₁ d₁ r₂ : K) : Fin 3 → K := ![(-d₁ - r₂) / (2 * a₁), 0, 1]
/-- Definitional unfolding of `canonicalPoint3Minus`. -/
theorem canonicalPoint3Minus_def (a₁ d₁ r₂ : K) :
    canonicalPoint3Minus a₁ d₁ r₂ = ![(-d₁ - r₂) / (2 * a₁), 0, 1] := rfl

end Defs

section FieldResults
variable {K : Type*} [Field K]

/-- `canonicalPoint1 c₁ e₁ r₁` is always nonzero. -/
theorem canonicalPoint1_ne_zero (c₁ e₁ r₁ : K) : canonicalPoint1 c₁ e₁ r₁ ≠ 0 := fun h ↦
  (one_ne_zero (α := K)) (by simpa [canonicalPoint1_def] using congrFun h 2)

/-- `canonicalPoint2 c₁ e₁ r₁` is always nonzero. -/
theorem canonicalPoint2_ne_zero (c₁ e₁ r₁ : K) : canonicalPoint2 c₁ e₁ r₁ ≠ 0 := fun h ↦
  (one_ne_zero (α := K)) (by simpa [canonicalPoint2_def] using congrFun h 2)

/-- `canonicalPoint3 a₁ d₁ r₂` is always nonzero. -/
theorem canonicalPoint3_ne_zero (a₁ d₁ r₂ : K) : canonicalPoint3 a₁ d₁ r₂ ≠ 0 := fun h ↦
  (one_ne_zero (α := K)) (by simpa [canonicalPoint3_def] using congrFun h 2)

/-- `canonicalPoint3Minus a₁ d₁ r₂` is always nonzero. -/
theorem canonicalPoint3Minus_ne_zero (a₁ d₁ r₂ : K) : canonicalPoint3Minus a₁ d₁ r₂ ≠ 0 := fun h ↦
  (one_ne_zero (α := K)) (by simpa [canonicalPoint3Minus_def] using congrFun h 2)

/-- `canonicalPoint1 c₁ e₁ r₁` lies on `conicMatrix a₁ b₁ c₁ d₁ e₁ f₁`. -/
theorem isOnConic_canonicalPoint1 (h2 : (2 : K) ≠ 0) (a₁ b₁ : K) {c₁ : K} (hc₁ : c₁ ≠ 0)
    (d₁ e₁ f₁ r₁ : K) (hr₁ : r₁ ^ 2 = e₁ ^ 2 - 4 * c₁ * f₁) :
    EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁) (canonicalPoint1 c₁ e₁ r₁) := by
  rw [canonicalPoint1_def, isOnConic_conicMatrix_affine_iff h2, conicQuadratic_def]
  have hnum : c₁ * ((-e₁ + r₁) / (2 * c₁)) ^ 2 + e₁ * ((-e₁ + r₁) / (2 * c₁)) + f₁ = 0 := by
    field_simp; linear_combination hr₁
  linear_combination hnum

/-- `canonicalPoint2 c₁ e₁ r₁` lies on `conicMatrix a₁ b₁ c₁ d₁ e₁ f₁`. -/
theorem isOnConic_canonicalPoint2 (h2 : (2 : K) ≠ 0) (a₁ b₁ : K) {c₁ : K} (hc₁ : c₁ ≠ 0)
    (d₁ e₁ f₁ r₁ : K) (hr₁ : r₁ ^ 2 = e₁ ^ 2 - 4 * c₁ * f₁) :
    EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁) (canonicalPoint2 c₁ e₁ r₁) := by
  rw [canonicalPoint2_def, isOnConic_conicMatrix_affine_iff h2, conicQuadratic_def]
  have hnum : c₁ * ((-e₁ - r₁) / (2 * c₁)) ^ 2 + e₁ * ((-e₁ - r₁) / (2 * c₁)) + f₁ = 0 := by
    field_simp; linear_combination hr₁
  linear_combination hnum

/-- `canonicalPoint3 a₁ d₁ r₂` lies on `conicMatrix a₁ b₁ c₁ d₁ e₁ f₁`. -/
theorem isOnConic_canonicalPoint3 (h2 : (2 : K) ≠ 0) {a₁ : K} (ha₁ : a₁ ≠ 0)
    (b₁ c₁ d₁ e₁ f₁ r₂ : K) (hr₂ : r₂ ^ 2 = d₁ ^ 2 - 4 * a₁ * f₁) :
    EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁) (canonicalPoint3 a₁ d₁ r₂) := by
  rw [canonicalPoint3_def, isOnConic_conicMatrix_affine_iff h2, conicQuadratic_def]
  have hnum : a₁ * ((-d₁ + r₂) / (2 * a₁)) ^ 2 + d₁ * ((-d₁ + r₂) / (2 * a₁)) + f₁ = 0 := by
    field_simp; linear_combination hr₂
  linear_combination hnum

/-- `canonicalPoint3Minus a₁ d₁ r₂` lies on `conicMatrix a₁ b₁ c₁ d₁ e₁ f₁`. -/
theorem isOnConic_canonicalPoint3Minus (h2 : (2 : K) ≠ 0) {a₁ : K} (ha₁ : a₁ ≠ 0)
    (b₁ c₁ d₁ e₁ f₁ r₂ : K) (hr₂ : r₂ ^ 2 = d₁ ^ 2 - 4 * a₁ * f₁) :
    EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁)
      (canonicalPoint3Minus a₁ d₁ r₂) := by
  rw [canonicalPoint3Minus_def, isOnConic_conicMatrix_affine_iff h2, conicQuadratic_def]
  have hnum : a₁ * ((-d₁ - r₂) / (2 * a₁)) ^ 2 + d₁ * ((-d₁ - r₂) / (2 * a₁)) + f₁ = 0 := by
    field_simp; linear_combination hr₂
  linear_combination hnum

/-- Cross product of `canonicalPoint1` and `canonicalPoint2`. -/
theorem canonicalPoint1_cross_canonicalPoint2 (h2 : (2 : K) ≠ 0) {c₁ : K} (hc₁ : c₁ ≠ 0)
    (e₁ r₁ : K) : canonicalPoint1 c₁ e₁ r₁ ⨯₃ canonicalPoint2 c₁ e₁ r₁ = ![r₁ / c₁, 0, 0] := by
  rw [canonicalPoint1_def, canonicalPoint2_def, cross_apply]
  ext i; fin_cases i <;> simp
  field_simp; ring

/-- `canonicalPoint1` and `canonicalPoint2` are projectively distinct when $2, c_1, r_1 \neq 0$. -/
theorem mk_canonicalPoint1_ne_mk_canonicalPoint2 (h2 : (2 : K) ≠ 0) {c₁ : K} (hc₁ : c₁ ≠ 0)
    (e₁ : K) {r₁ : K} (hr₁ne : r₁ ≠ 0) :
    Projectivization.mk K (canonicalPoint1 c₁ e₁ r₁) (canonicalPoint1_ne_zero c₁ e₁ r₁) ≠
      Projectivization.mk K (canonicalPoint2 c₁ e₁ r₁) (canonicalPoint2_ne_zero c₁ e₁ r₁) := by
  rw [mk_ne_mk_iff_cross_ne_zero, canonicalPoint1_cross_canonicalPoint2 h2 hc₁]
  exact fun h0 ↦ div_ne_zero hr₁ne hc₁ (congrFun h0 0)

/-- `canonicalPoint1` and `canonicalPoint3` are projectively distinct when $x_3 \neq 0$. -/
theorem mk_canonicalPoint1_ne_mk_canonicalPoint3 {c₁ e₁ r₁ a₁ d₁ r₂ : K}
    (hx₃ : (-d₁ + r₂) / (2 * a₁) ≠ 0) :
    Projectivization.mk K (canonicalPoint1 c₁ e₁ r₁) (canonicalPoint1_ne_zero c₁ e₁ r₁) ≠
      Projectivization.mk K (canonicalPoint3 a₁ d₁ r₂) (canonicalPoint3_ne_zero a₁ d₁ r₂) :=
  (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ hx₃ (by
    simpa [canonicalPoint1_def, canonicalPoint3_def, cross_apply] using congrFun h0 1)

/-- `canonicalPoint2` and `canonicalPoint3` are projectively distinct when $x_3 \neq 0$. -/
theorem mk_canonicalPoint2_ne_mk_canonicalPoint3 {c₁ e₁ r₁ a₁ d₁ r₂ : K}
    (hx₃ : (-d₁ + r₂) / (2 * a₁) ≠ 0) :
    Projectivization.mk K (canonicalPoint2 c₁ e₁ r₁) (canonicalPoint2_ne_zero c₁ e₁ r₁) ≠
      Projectivization.mk K (canonicalPoint3 a₁ d₁ r₂) (canonicalPoint3_ne_zero a₁ d₁ r₂) :=
  (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ hx₃ (by
    simpa [canonicalPoint2_def, canonicalPoint3_def, cross_apply] using congrFun h0 1)

/-- `canonicalPoint1` and `canonicalPoint3Minus` are projectively distinct when $x_3^- \neq 0$. -/
theorem mk_canonicalPoint1_ne_mk_canonicalPoint3Minus {c₁ e₁ r₁ a₁ d₁ r₂ : K}
    (hx₃ : (-d₁ - r₂) / (2 * a₁) ≠ 0) :
    Projectivization.mk K (canonicalPoint1 c₁ e₁ r₁) (canonicalPoint1_ne_zero c₁ e₁ r₁) ≠
      Projectivization.mk K (canonicalPoint3Minus a₁ d₁ r₂)
        (canonicalPoint3Minus_ne_zero a₁ d₁ r₂) :=
  (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ hx₃ (by
    simpa [canonicalPoint1_def, canonicalPoint3Minus_def, cross_apply] using congrFun h0 1)

/-- `canonicalPoint2` and `canonicalPoint3Minus` are projectively distinct when $x_3^- \neq 0$. -/
theorem mk_canonicalPoint2_ne_mk_canonicalPoint3Minus {c₁ e₁ r₁ a₁ d₁ r₂ : K}
    (hx₃ : (-d₁ - r₂) / (2 * a₁) ≠ 0) :
    Projectivization.mk K (canonicalPoint2 c₁ e₁ r₁) (canonicalPoint2_ne_zero c₁ e₁ r₁) ≠
      Projectivization.mk K (canonicalPoint3Minus a₁ d₁ r₂)
        (canonicalPoint3Minus_ne_zero a₁ d₁ r₂) :=
  (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ hx₃ (by
    simpa [canonicalPoint2_def, canonicalPoint3Minus_def, cross_apply] using congrFun h0 1)

/-- Over `[IsAlgClosed K]` with $2 \neq 0$, when $a_1, c_1 \neq 0$ and axis discriminants are
nonzero, the axis intersection formulas yield three projectively distinct points on
`conicMatrix a₁ b₁ c₁ d₁ e₁ f₁`. -/
theorem exists_canonicalPoints_of_isAlgClosed [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {a₁ : K} (ha₁ : a₁ ≠ 0) (b₁ : K) {c₁ : K} (hc₁ : c₁ ≠ 0) (d₁ e₁ f₁ : K)
    (hdisc₁ : e₁ ^ 2 - 4 * c₁ * f₁ ≠ 0) (hdisc₂ : d₁ ^ 2 - 4 * a₁ * f₁ ≠ 0) :
    ∃ (p₁ p₂ p₃ : Fin 3 → K) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0),
      EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁) p₁ ∧
      EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁) p₂ ∧
      EuclideanGeometry.IsOnConic (conicMatrix a₁ b₁ c₁ d₁ e₁ f₁) p₃ ∧
      Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂ ∧
      Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃ ∧
      Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃ := by
  obtain ⟨r₁, hr₁⟩ := exists_sq_eq_of_isAlgClosed (e₁ ^ 2 - 4 * c₁ * f₁)
  obtain ⟨r₂, hr₂⟩ := exists_sq_eq_of_isAlgClosed (d₁ ^ 2 - 4 * a₁ * f₁)
  have hr₁ne : r₁ ≠ 0 := fun h ↦ hdisc₁ (by rw [← hr₁, h]; norm_num)
  have hr₂ne : r₂ ≠ 0 := fun h ↦ hdisc₂ (by rw [← hr₂, h]; norm_num)
  by_cases hx₃ : (-d₁ + r₂) / (2 * a₁) ≠ 0
  · exact ⟨_, _, _, canonicalPoint1_ne_zero _ _ _, canonicalPoint2_ne_zero _ _ _,
      canonicalPoint3_ne_zero _ _ _, isOnConic_canonicalPoint1 h2 a₁ b₁ hc₁ d₁ e₁ f₁ r₁ hr₁,
      isOnConic_canonicalPoint2 h2 a₁ b₁ hc₁ d₁ e₁ f₁ r₁ hr₁,
      isOnConic_canonicalPoint3 h2 ha₁ b₁ c₁ d₁ e₁ f₁ r₂ hr₂,
      mk_canonicalPoint1_ne_mk_canonicalPoint2 h2 hc₁ e₁ hr₁ne,
      mk_canonicalPoint1_ne_mk_canonicalPoint3 hx₃, mk_canonicalPoint2_ne_mk_canonicalPoint3 hx₃⟩
  · push Not at hx₃
    have hx₃' : (-d₁ - r₂) / (2 * a₁) ≠ 0 := by
      have hsub : (-d₁ + r₂) / (2 * a₁) - (-d₁ - r₂) / (2 * a₁) = r₂ / a₁ := by field_simp; ring
      rw [hx₃, zero_sub, neg_eq_iff_eq_neg] at hsub
      rw [hsub, neg_ne_zero]; exact div_ne_zero hr₂ne ha₁
    exact ⟨_, _, _, canonicalPoint1_ne_zero _ _ _, canonicalPoint2_ne_zero _ _ _,
      canonicalPoint3Minus_ne_zero _ _ _, isOnConic_canonicalPoint1 h2 a₁ b₁ hc₁ d₁ e₁ f₁ r₁ hr₁,
      isOnConic_canonicalPoint2 h2 a₁ b₁ hc₁ d₁ e₁ f₁ r₁ hr₁,
      isOnConic_canonicalPoint3Minus h2 ha₁ b₁ c₁ d₁ e₁ f₁ r₂ hr₂,
      mk_canonicalPoint1_ne_mk_canonicalPoint2 h2 hc₁ e₁ hr₁ne,
      mk_canonicalPoint1_ne_mk_canonicalPoint3Minus hx₃',
      mk_canonicalPoint2_ne_mk_canonicalPoint3Minus hx₃'⟩

/-- Over `[IsAlgClosed K]` with $2 \neq 0$, every nonsingular symmetric conic matrix $C_1$ admits
three pairwise projectively distinct points (even when $c_1 = 0$ or $a_1 = 0$). -/
theorem exists_three_points_on_conic_of_isAlgClosed [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) :
    ∃ (p₁ p₂ p₃ : Fin 3 → K) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0),
      EuclideanGeometry.IsOnConic C₁ p₁ ∧ EuclideanGeometry.IsOnConic C₁ p₂ ∧
      EuclideanGeometry.IsOnConic C₁ p₃ ∧
      Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂ ∧
      Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃ ∧
      Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃ := by
  obtain ⟨e, he0, he⟩ : ∃ e : Fin 3 → K, e ≠ 0 ∧ EuclideanGeometry.IsOnConic C₁ e := by
    by_cases h11 : C₁ 1 1 = 0
    · exact ⟨![0, 1, 0], fun h ↦ one_ne_zero (congrFun h 1), by
        simp [EuclideanGeometry.isOnConic_iff, mulVec, dotProduct, Fin.sum_univ_three, h11]⟩
    · let q : K[X] := Polynomial.quarticPoly 0 0 (C₁ 1 1) (2 * C₁ 1 2) (C₁ 2 2)
      have hdeg : q.natDegree = 2 := by
        refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_)
          (le_natDegree_of_ne_zero (by simp [q, h11]))
        rcases lt_trichotomy n 4 with hn4 | rfl | hn4
        · have hn3 : n = 3 := by omega
          subst hn3; simp [q]
        · simp [q]
        · exact coeff_quarticPoly_of_gt hn4 _ _ _ _ _
      obtain ⟨y₀, hy₀⟩ := IsAlgClosed.exists_root q (fun h0 ↦ by
        have hnat : q.natDegree = 0 := by rw [natDegree, h0]; rfl
        omega)
      refine ⟨![0, y₀, 1], fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
      have hsym21 : C₁ 2 1 = C₁ 1 2 := hC₁sym.apply 1 2
      have heval : C₁ 1 1 * y₀ ^ 2 + 2 * C₁ 1 2 * y₀ + C₁ 2 2 = 0 := by
        dsimp only [q] at hy₀; rw [Polynomial.IsRoot, Polynomial.quarticPoly_def] at hy₀
        simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, C_0, zero_mul, zero_add] at hy₀
        linear_combination hy₀
      rw [EuclideanGeometry.isOnConic_iff]
      simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val]
      linear_combination heval + y₀ * hsym21
  obtain ⟨P, μ, hPdet, hμ, hPeq⟩ :=
    EuclideanGeometry.exists_congruence_veroneseConic h2 hC₁sym hC₁det he0 he
  let p₁ := P.mulVec (EuclideanGeometry.veronese 1 0)
  let p₂ := P.mulVec (EuclideanGeometry.veronese 0 1)
  let p₃ := P.mulVec (EuclideanGeometry.veronese 1 1)
  have hdetV : Matrix.det ![EuclideanGeometry.veronese (1 : K) 0,
      EuclideanGeometry.veronese 0 1, EuclideanGeometry.veronese 1 1] ≠ 0 := by rw [det_vec3]; simp
  have hdetP : Matrix.det ![p₁, p₂, p₃] ≠ 0 := by
    change Matrix.det ![P.mulVec _, P.mulVec _, P.mulVec _] ≠ 0
    rw [EuclideanGeometry.det_mulVec_rows]; exact mul_ne_zero hPdet hdetV
  have hp₁ : p₁ ≠ 0 := fun h ↦ hdetP (by rw [h, det_vec3]; simp)
  have hp₂ : p₂ ≠ 0 := fun h ↦ hdetP (by rw [h, det_vec3]; simp)
  have hp₃ : p₃ ≠ 0 := fun h ↦ hdetP (by rw [h, det_vec3]; simp)
  have hon : ∀ s t : K,
      EuclideanGeometry.IsOnConic C₁ (P.mulVec (EuclideanGeometry.veronese s t)) := fun s t ↦ by
    rw [EuclideanGeometry.isOnConic_mulVec, hPeq, EuclideanGeometry.isOnConic_smul_matrix_iff hμ]
    exact EuclideanGeometry.isOnConic_veroneseConicMatrix_veronese s t
  exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, hon 1 0, hon 0 1, hon 1 1,
    (mk_ne_mk_iff_cross_ne_zero hp₁ hp₂).mpr fun hc ↦
      hdetP (by rw [← triple_product, hc, zero_dotProduct]),
    (mk_ne_mk_iff_cross_ne_zero hp₁ hp₃).mpr fun hc ↦ hdetP (by
      have h0 : Matrix.det ![p₁, p₃, p₂] = 0 := by rw [← triple_product, hc, zero_dotProduct]
      rw [det_vec3] at h0 ⊢; linear_combination -h0),
    (mk_ne_mk_iff_cross_ne_zero hp₂ hp₃).mpr fun hc ↦ hdetP (by
      have h0 : Matrix.det ![p₂, p₃, p₁] = 0 := by rw [← triple_product, hc, zero_dotProduct]
      rw [det_vec3] at h0 ⊢; linear_combination h0)⟩

end FieldResults

end LineIntersectionPoints

/-! ### Canonical Pole Construction and Automatic General Position -/

section CanonicalPoleAndGeneralPosition

section CommRingPole
variable {K : Type*} [CommRing K]

/-- Pole $p_0 = (C_1 p_1) \times_3 (C_1 p_2)$ of the line through $p_1$ and $p_2$. -/
def canonicalPole (C₁ : Matrix (Fin 3) (Fin 3) K) (p₁ p₂ : Fin 3 → K) : Fin 3 → K :=
  polarLine C₁ p₁ ⨯₃ polarLine C₁ p₂

/-- Definitional unfolding of `canonicalPole`. -/
theorem canonicalPole_def (C₁ : Matrix (Fin 3) (Fin 3) K) (p₁ p₂ : Fin 3 → K) :
    canonicalPole C₁ p₁ p₂ = polarLine C₁ p₁ ⨯₃ polarLine C₁ p₂ := rfl

/-- For symmetric $C_1$, `canonicalPole C₁ p₁ p₂ = adjPolarPoint C₁ (p₁ ⨯₃ p₂)`. -/
theorem canonicalPole_eq_adjPolarPoint_cross {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    (p₁ p₂ : Fin 3 → K) : canonicalPole C₁ p₁ p₂ = adjPolarPoint C₁ (p₁ ⨯₃ p₂) := by
  rw [canonicalPole_def, polarLine_cross_polarLine hC₁sym]

/-- Applying `polarLine C₁` to `canonicalPole C₁ p₁ p₂` gives `C₁.det • (p₁ ⨯₃ p₂)`. -/
theorem polarLine_canonicalPole_eq {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    (p₁ p₂ : Fin 3 → K) : polarLine C₁ (canonicalPole C₁ p₁ p₂) = C₁.det • (p₁ ⨯₃ p₂) := by
  rw [canonicalPole_eq_adjPolarPoint_cross hC₁sym, polarLine_adjPolarPoint_eq]

/-- `canonicalPole C₁ p₁ p₂` lies on the polar line of $p_1$. -/
theorem dotProduct_canonicalPole_polarLine_left (C₁ : Matrix (Fin 3) (Fin 3) K)
    (p₁ p₂ : Fin 3 → K) : dotProduct (canonicalPole C₁ p₁ p₂) (polarLine C₁ p₁) = 0 := by
  rw [canonicalPole_def, dotProduct_comm]; exact dot_self_cross _ _

/-- `canonicalPole C₁ p₁ p₂` lies on the polar line of $p_2$. -/
theorem dotProduct_canonicalPole_polarLine_right (C₁ : Matrix (Fin 3) (Fin 3) K)
    (p₁ p₂ : Fin 3 → K) : dotProduct (canonicalPole C₁ p₁ p₂) (polarLine C₁ p₂) = 0 := by
  rw [canonicalPole_def, dotProduct_comm]; exact dot_cross_self _ _

/-- Exact determinant formula $\det[p_0, p_1, p_2] = -(p_1 \cdot (C_1 p_2))^2$ when $p_1, p_2$
lie on symmetric $C_1$. -/
theorem det_canonicalPole_eq {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    {p₁ p₂ : Fin 3 → K} (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) :
    Matrix.det ![canonicalPole C₁ p₁ p₂, p₁, p₂] = -(dotProduct p₁ (polarLine C₁ p₂)) ^ 2 := by
  rw [← dot_cross_eq_det, canonicalPole_def, cross_dot_cross]
  have h11 : dotProduct (polarLine C₁ p₁) p₁ = 0 := (dotProduct_self_polarLine_iff C₁ p₁).mpr h₁
  have h22 : dotProduct (polarLine C₁ p₂) p₂ = 0 := (dotProduct_self_polarLine_iff C₁ p₂).mpr h₂
  have h12 : dotProduct (polarLine C₁ p₁) p₂ = dotProduct p₁ (polarLine C₁ p₂) := by
    rw [dotProduct_comm, dotProduct_polarLine_comm hC₁sym]
  have h21 : dotProduct (polarLine C₁ p₂) p₁ = dotProduct p₁ (polarLine C₁ p₂) :=
    dotProduct_comm _ _
  rw [h11, h22, h12, h21]; ring

/-- Exact quadratic-form identity $p_0^\top C_1 p_0 = -(\det C_1)(p_1 \cdot (C_1 p_2))^2$. -/
theorem canonicalPole_quadratic_eq {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    {p₁ p₂ : Fin 3 → K} (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) :
    dotProduct (canonicalPole C₁ p₁ p₂) (C₁.mulVec (canonicalPole C₁ p₁ p₂)) =
      -(C₁.det) * (dotProduct p₁ (polarLine C₁ p₂)) ^ 2 := by
  rw [← polarLine_def, polarLine_canonicalPole_eq hC₁sym, dotProduct_smul, smul_eq_mul,
    dot_cross_eq_det, det_canonicalPole_eq hC₁sym h₁ h₂]; ring

end CommRingPole

section FieldPole
variable {K : Type*} [Field K]

/-- For nonsingular symmetric $C_1$, `canonicalPole C₁ p₁ p₂` equals
$(\det C_1) \cdot C_1^{-1} (p_1 \times_3 p_2)$. -/
theorem canonicalPole_eq_det_smul_polarPoint {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (p₁ p₂ : Fin 3 → K) :
    canonicalPole C₁ p₁ p₂ = C₁.det • polarPoint C₁ (p₁ ⨯₃ p₂) := by
  rw [canonicalPole_eq_adjPolarPoint_cross hC₁sym, det_smul_polarPoint hC₁det]

/-- Two points with $p_1 \times_3 p_2 \neq 0$ on nonsingular symmetric $C_1$ satisfy
$p_1 \cdot (C_1 p_2) \neq 0$. -/
theorem dot_polarLine_ne_zero_of_cross_ne_zero {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ : Fin 3 → K}
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (hcross : p₁ ⨯₃ p₂ ≠ 0) : dotProduct p₁ (polarLine C₁ p₂) ≠ 0 := by
  intro hdot
  let u := p₁ ⨯₃ p₂
  have h11 : dotProduct (polarLine C₁ p₁) p₁ = 0 := (dotProduct_self_polarLine_iff C₁ p₁).mpr h₁
  have h12 : dotProduct (polarLine C₁ p₁) p₂ = 0 := by
    rw [dotProduct_comm, dotProduct_polarLine_comm hC₁sym]; exact hdot
  have h21 : dotProduct (polarLine C₁ p₂) p₁ = 0 := by rw [dotProduct_comm]; exact hdot
  have h22 : dotProduct (polarLine C₁ p₂) p₂ = 0 := (dotProduct_self_polarLine_iff C₁ p₂).mpr h₂
  have hsc : ∀ w : Fin 3 → K, dotProduct w p₁ = 0 → dotProduct w p₂ = 0 → ∃ c : K, w = c • u :=
    fun w hw1 hw2 ↦ by
      have huw : u ⨯₃ w = 0 := by
        rw [← neg_eq_zero, cross_anticomm]; dsimp only [u]
        simp only [cross_cross_right, hw1, hw2, zero_smul, sub_self]
      have hnd : ¬ LinearIndependent K ![u, w] := by
        rw [← crossProduct_ne_zero_iff_linearIndependent, not_not]; exact huw
      rw [LinearIndependent.pair_iff' hcross, not_forall_not] at hnd
      obtain ⟨c, hc⟩ := hnd; exact ⟨c, hc.symm⟩
  obtain ⟨c₁, hc₁⟩ := hsc (polarLine C₁ p₁) h11 h12
  obtain ⟨c₂, hc₂⟩ := hsc (polarLine C₁ p₂) h21 h22
  have hcp0 : canonicalPole C₁ p₁ p₂ = 0 := by
    rw [canonicalPole_def, hc₁, hc₂]
    simp only [LinearMap.map_smul, LinearMap.smul_apply, cross_self, smul_zero]
  have hdet0 : C₁.det • u = 0 := by
    rw [← polarLine_canonicalPole_eq hC₁sym p₁ p₂, hcp0, polarLine_def, mulVec_zero]
  exact (smul_eq_zero.mp hdet0).elim hC₁det hcross

/-- Two projectively distinct points on nonsingular symmetric $C_1$ satisfy
$p_1 \cdot (C_1 p_2) \neq 0$. -/
theorem dot_polarLine_ne_zero_of_isOnConic {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (hne : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂) :
    dotProduct p₁ (polarLine C₁ p₂) ≠ 0 :=
  dot_polarLine_ne_zero_of_cross_ne_zero hC₁sym hC₁det h₁ h₂
    ((mk_ne_mk_iff_cross_ne_zero hp₁ hp₂).mp hne)

/-- Under the hypotheses of `dot_polarLine_ne_zero_of_isOnConic`, $\det[p_0, p_1, p_2] \neq 0$. -/
theorem det_canonicalPole_ne_zero {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    (hC₁det : C₁.det ≠ 0) {p₁ p₂ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (hne : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂) :
    Matrix.det ![canonicalPole C₁ p₁ p₂, p₁, p₂] ≠ 0 := by
  rw [det_canonicalPole_eq hC₁sym h₁ h₂, neg_ne_zero]
  exact pow_ne_zero 2 (dot_polarLine_ne_zero_of_isOnConic hC₁sym hC₁det hp₁ hp₂ h₁ h₂ hne)

/-- Under the hypotheses of `dot_polarLine_ne_zero_of_isOnConic`, `canonicalPole C₁ p₁ p₂ ≠ 0`. -/
theorem canonicalPole_ne_zero {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    (hC₁det : C₁.det ≠ 0) {p₁ p₂ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (hne : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂) :
    canonicalPole C₁ p₁ p₂ ≠ 0 := fun h0 ↦
  det_canonicalPole_ne_zero hC₁sym hC₁det hp₁ hp₂ h₁ h₂ hne (by rw [h0, det_vec3]; simp)

/-- For nonsingular symmetric $C_1$ and distinct $p_1, p_2 \in C_1$, `canonicalPole C₁ p₁ p₂`
never lies on $C_1$. -/
theorem not_isOnConic_canonicalPole {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm)
    (hC₁det : C₁.det ≠ 0) {p₁ p₂ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (hne : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂) :
    ¬ EuclideanGeometry.IsOnConic C₁ (canonicalPole C₁ p₁ p₂) := by
  rw [EuclideanGeometry.isOnConic_iff, canonicalPole_quadratic_eq hC₁sym h₁ h₂]
  exact mul_ne_zero (neg_ne_zero.mpr hC₁det)
    (pow_ne_zero 2 (dot_polarLine_ne_zero_of_isOnConic hC₁sym hC₁det hp₁ hp₂ h₁ h₂ hne))

/-- **Automatic general position**: for three pairwise projectively distinct points
$p_1, p_2, p_3 \in C_1$ on nonsingular symmetric $C_1$ with $2 \neq 0$,
`(canonicalPole C₁ p₁ p₂, p₁, p₂, p₃)` satisfies `NoThreeCollinear4`. -/
theorem canonical_noThreeCollinear4 (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0)
    (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    NoThreeCollinear4 (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ := by
  let p₀ := canonicalPole C₁ p₁ p₂
  have h012 : Matrix.det ![p₀, p₁, p₂] ≠ 0 :=
    det_canonicalPole_ne_zero hC₁sym hC₁det hp₁ hp₂ h₁ h₂ h₁₂
  let lam := homographyScalars p₀ p₁ p₂ p₃
  have hlin : lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂ = p₃ :=
    homographyScalars_linearCombination h012 p₃
  have h00 : dotProduct p₀ (C₁.mulVec p₀) ≠ 0 := fun h ↦
    not_isOnConic_canonicalPole hC₁sym hC₁det hp₁ hp₂ h₁ h₂ h₁₂
      (EuclideanGeometry.isOnConic_iff.mpr h)
  have h12 : dotProduct p₁ (polarLine C₁ p₂) ≠ 0 :=
    dot_polarLine_ne_zero_of_isOnConic hC₁sym hC₁det hp₁ hp₂ h₁ h₂ h₁₂
  have h01 : dotProduct p₀ (C₁.mulVec p₁) = 0 := by
    rw [← polarLine_def]; exact dotProduct_canonicalPole_polarLine_left C₁ p₁ p₂
  have h02 : dotProduct p₀ (C₁.mulVec p₂) = 0 := by
    rw [← polarLine_def]; exact dotProduct_canonicalPole_polarLine_right C₁ p₁ p₂
  have hexp : lam 0 ^ 2 * dotProduct p₀ (C₁.mulVec p₀) +
      2 * lam 1 * lam 2 * dotProduct p₁ (polarLine C₁ p₂) = 0 := by
    have hmul : dotProduct (lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂)
        (C₁.mulVec (lam 0 • p₀ + lam 1 • p₁ + lam 2 • p₂)) = 0 := by
      rw [hlin]; exact EuclideanGeometry.isOnConic_iff.mp h₃
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul] at hmul
    rw [h01, dot_symm_mulVec hC₁sym p₁ p₀, h01, h02, dot_symm_mulVec hC₁sym p₂ p₀, h02,
      EuclideanGeometry.isOnConic_iff.mp h₁, EuclideanGeometry.isOnConic_iff.mp h₂,
      dot_symm_mulVec hC₁sym p₂ p₁] at hmul
    rw [polarLine_def]; linear_combination hmul
  have hz0 : lam 0 ≠ 0 := by
    intro h0; rw [h0, zero_pow (by decide), zero_mul, zero_add] at hexp
    rcases mul_eq_zero.mp hexp with hprod | hd0
    · rcases mul_eq_zero.mp hprod with h21p | hl2
      · rcases mul_eq_zero.mp h21p with h20' | hl1
        · exact h2 h20'
        · have hp3eq : lam 2 • p₂ = p₃ := by simpa [h0, hl1] using hlin
          have hl2ne : lam 2 ≠ 0 := fun h ↦ hp₃ (by rw [← hp3eq, h, zero_smul])
          exact h₂₃.symm ((Projectivization.mk_eq_mk_iff K p₃ p₂ hp₃ hp₂).mpr
            ⟨Units.mk0 (lam 2) hl2ne, hp3eq⟩)
      · have hp3eq : lam 1 • p₁ = p₃ := by simpa [h0, hl2] using hlin
        have hl1ne : lam 1 ≠ 0 := fun h ↦ hp₃ (by rw [← hp3eq, h, zero_smul])
        exact h₁₃.symm ((Projectivization.mk_eq_mk_iff K p₃ p₁ hp₃ hp₁).mpr
          ⟨Units.mk0 (lam 1) hl1ne, hp3eq⟩)
    · exact h12 hd0
  have hz1 : lam 1 ≠ 0 := fun h1 ↦ by
    rw [h1, mul_zero, zero_mul, zero_mul, add_zero] at hexp
    exact (mul_eq_zero.mp hexp).elim (fun h ↦ hz0 (sq_eq_zero_iff.mp h)) h00
  have hz2 : lam 2 ≠ 0 := fun h2z ↦ by
    rw [h2z, mul_zero, zero_mul, add_zero] at hexp
    exact (mul_eq_zero.mp hexp).elim (fun h ↦ hz0 (sq_eq_zero_iff.mp h)) h00
  exact (noThreeCollinear4_iff_homographyScalars_ne_zero p₀ p₁ p₂ p₃).mpr ⟨h012, hz0, hz1, hz2⟩

end FieldPole

end CanonicalPoleAndGeneralPosition

/-! ### Canonical Parabola Transformation -/

section CanonicalParabolaTransform

section CommRingParabola
variable {K : Type*} [CommRing K]

/-- Canonical parabola matrix representing $2 (x'^2 - y' z') = 0$. -/
def canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 0]]

/-- Definitional unfolding of `canonicalParabolaMatrix`. -/
theorem canonicalParabolaMatrix_def : (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) =
    Matrix.of ![![2, 0, 0], ![0, 0, -1], ![0, -1, 0]] := rfl

/-- `canonicalParabolaMatrix` is symmetric. -/
theorem canonicalParabolaMatrix_isSymm :
    (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Determinant of `canonicalParabolaMatrix` equals `-2`. -/
theorem canonicalParabolaMatrix_det :
    (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K).det = -2 := by
  rw [canonicalParabolaMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; ring

/-- Quadratic evaluation on `canonicalParabolaMatrix` gives $2 (x_0'^2 - x_1' x_2')$. -/
theorem dotProduct_canonicalParabolaMatrix_mulVec (x' : Fin 3 → K) :
    dotProduct x' ((canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K).mulVec x') =
      2 * (x' 0 ^ 2 - x' 1 * x' 2) := by
  rw [canonicalParabolaMatrix_def]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; ring

/-- Incidence on `canonicalParabolaMatrix` holds iff $2 (x_0'^2 - x_1' x_2') = 0$. -/
theorem isOnConic_canonicalParabolaMatrix_iff (x' : Fin 3 → K) :
    EuclideanGeometry.IsOnConic (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) x' ↔
      2 * (x' 0 ^ 2 - x' 1 * x' 2) = 0 := by
  rw [EuclideanGeometry.isOnConic_iff, dotProduct_canonicalParabolaMatrix_mulVec]

end CommRingParabola

section FieldParabola
variable {K : Type*} [Field K]

/-- `canonicalParabolaMatrix` is nonsingular when $(2 : K) \neq 0$. -/
theorem canonicalParabolaMatrix_det_ne_zero (h2 : (2 : K) ≠ 0) :
    (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by
  rw [canonicalParabolaMatrix_det, neg_ne_zero]; exact h2

/-- Identification `canonicalParabolaMatrix = conicMatrix 2 0 0 0 (-2) 0` when $(2 : K) \neq 0$. -/
theorem canonicalParabolaMatrix_eq_conicMatrix (h2 : (2 : K) ≠ 0) :
    (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) = conicMatrix 2 0 0 0 (-2) 0 := by
  rw [canonicalParabolaMatrix_def, conicMatrix_def]
  ext i j; fin_cases i <;> fin_cases j <;> simp [neg_div, div_self h2]

/-- Homogeneous parabola incidence: `x'` lies on `canonicalParabolaMatrix` iff $x_0'^2 = x_1' x_2'$.
-/
theorem isOnConic_canonicalParabolaMatrix_iff_eq (h2 : (2 : K) ≠ 0) (x' : Fin 3 → K) :
    EuclideanGeometry.IsOnConic (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) x' ↔
      x' 0 ^ 2 = x' 1 * x' 2 := by
  rw [isOnConic_canonicalParabolaMatrix_iff, mul_eq_zero, or_iff_right h2, sub_eq_zero]

/-- Affine parabola incidence: `[x', y', 1]` lies on `canonicalParabolaMatrix` iff $x'^2 = y'$. -/
theorem isOnConic_canonicalParabolaMatrix_affine_iff (h2 : (2 : K) ≠ 0) (x' y' : K) :
    EuclideanGeometry.IsOnConic (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) ![x', y', 1]
      ↔ x' ^ 2 = y' := by
  rw [isOnConic_canonicalParabolaMatrix_iff_eq h2]; simp only [Matrix.cons_val, mul_one]

/-- Every affine parabola vector `![x', x'^2, 1]` is nonzero. -/
theorem parabola_affine_ne_zero (x' : K) : (![x', x' ^ 2, 1] : Fin 3 → K) ≠ 0 := fun h ↦
  one_ne_zero (congrFun h 2)

/-- The standard point at infinity `![0, 1, 0]` is nonzero. -/
theorem e1_ne_zero : (![0, 1, 0] : Fin 3 → K) ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)

/-- Complete projective classification of points on `canonicalParabolaMatrix`. -/
theorem mem_projectiveConicSet_canonicalParabolaMatrix_iff (h2 : (2 : K) ≠ 0)
    (q' : ℙ K (Fin 3 → K)) :
    q' ∈ ProjectiveConicSet (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) ↔
      (∃ x' : K, q' = Projectivization.mk K ![x', x' ^ 2, 1] (parabola_affine_ne_zero x')) ∨
        q' = Projectivization.mk K ![0, 1, 0] e1_ne_zero := by
  induction q' using Projectivization.ind with | h v hv =>
  rw [mk_mem_projectiveConicSet_iff, isOnConic_canonicalParabolaMatrix_iff_eq h2]
  constructor
  · intro heq
    by_cases hv2 : v 2 = 0
    · right
      have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by rw [heq, hv2, mul_zero])
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      exact (Projectivization.mk_eq_mk_iff K v ![0, 1, 0] hv e1_ne_zero).mpr
        ⟨Units.mk0 (v 1) hv1, by ext i; fin_cases i <;> simp [hv0, hv2]⟩
    · left
      refine ⟨v 0 / v 2, (Projectivization.mk_eq_mk_iff K v _ hv _).mpr ⟨Units.mk0 (v 2) hv2, ?_⟩⟩
      ext i; fin_cases i
      · simp [mul_div_cancel₀ _ hv2]
      · simp only [Units.smul_def, Units.val_mk0, Pi.smul_apply, smul_eq_mul]
        change v 2 * (v 0 / v 2) ^ 2 = v 1; field_simp; rw [heq, mul_comm]
      · simp
  · rintro (⟨x', hmk⟩ | hmk)
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K v _ hv _).mp hmk
      rw [← isOnConic_canonicalParabolaMatrix_iff_eq h2, ← ha, Units.smul_def,
        EuclideanGeometry.isOnConic_smul_iff a.ne_zero,
        isOnConic_canonicalParabolaMatrix_affine_iff h2]
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K v _ hv e1_ne_zero).mp hmk
      rw [← isOnConic_canonicalParabolaMatrix_iff_eq h2, ← ha, Units.smul_def,
        EuclideanGeometry.isOnConic_smul_iff a.ne_zero,
        isOnConic_canonicalParabolaMatrix_iff_eq h2]; simp

/-- Homography matrix `frameHomography (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃`. -/
noncomputable def canonicalParabolaFrame (C₁ : Matrix (Fin 3) (Fin 3) K)
    (p₁ p₂ p₃ : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  frameHomography (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃

/-- Definitional unfolding of `canonicalParabolaFrame`. -/
theorem canonicalParabolaFrame_def (C₁ : Matrix (Fin 3) (Fin 3) K) (p₁ p₂ p₃ : Fin 3 → K) :
    canonicalParabolaFrame C₁ p₁ p₂ p₃ = frameHomography (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ := rfl

/-- `canonicalParabolaFrame C₁ p₁ p₂ p₃` is nonsingular. -/
theorem canonicalParabolaFrame_det_ne_zero (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    (canonicalParabolaFrame C₁ p₁ p₂ p₃).det ≠ 0 :=
  frameHomography_det_ne_zero
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)

/-- **Canonical parabola congruence**: under `H := canonicalParabolaFrame C₁ p₁ p₂ p₃`, $C_1$
transforms to `μ • canonicalParabolaMatrix` with nonzero scale
`μ = -(λ₁ * λ₂ * (p₁ · C₁ p₂)) = -(Hᵀ * C₁ * H) 1 2`. -/
theorem canonicalParabola_congruence (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    let lam := homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃
    let μ := -(lam 1 * lam 2 * dotProduct p₁ (polarLine C₁ p₂))
    μ ≠ 0 ∧ (Hᵀ * C₁ * H) 1 2 = -μ ∧ Hᵀ * C₁ * H = μ • canonicalParabolaMatrix := by
  intro H lam μ
  have hntc := canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  obtain ⟨h012, _, hz1, hz2⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp hntc
  have hdot : dotProduct p₁ (polarLine C₁ p₂) ≠ 0 :=
    dot_polarLine_ne_zero_of_isOnConic hC₁sym hC₁det hp₁ hp₂ h₁ h₂ h₁₂
  have hμ : μ ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hz1 hz2) hdot)
  set C₁' := Hᵀ * C₁ * H
  have hsym' : C₁'.IsSymm := isSymm_frameHomography_conj hC₁sym _ p₁ p₂ p₃
  have hHe0 : H.mulVec ![1, 0, 0] = lam 0 • canonicalPole C₁ p₁ p₂ :=
    frameHomography_mulVec_e0 _ p₁ p₂ p₃
  have hHe1 : H.mulVec ![0, 1, 0] = lam 1 • p₁ := frameHomography_mulVec_e1 _ p₁ p₂ p₃
  have hHe2 : H.mulVec ![0, 0, 1] = lam 2 • p₂ := frameHomography_mulVec_e2 _ p₁ p₂ p₃
  have hentry : ∀ i j : Fin 3, C₁' i j = dotProduct (H.mulVec (fun k ↦ if k = i then 1 else 0))
      (C₁.mulVec (H.mulVec (fun k ↦ if k = j then 1 else 0))) := fun i j ↦
    matrix_conj_apply_basis C₁ H _ _ i j rfl rfl
  have he0f : (fun k : Fin 3 ↦ if k = 0 then (1 : K) else 0) = ![1, 0, 0] := by
    ext k; fin_cases k <;> rfl
  have he1f : (fun k : Fin 3 ↦ if k = 1 then (1 : K) else 0) = ![0, 1, 0] := by
    ext k; fin_cases k <;> rfl
  have he2f : (fun k : Fin 3 ↦ if k = 2 then (1 : K) else 0) = ![0, 0, 1] := by
    ext k; fin_cases k <;> rfl
  have h01 : C₁' 0 1 = 0 := by
    rw [hentry 0 1, he0f, he1f, hHe0, hHe1, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← polarLine_def, dotProduct_canonicalPole_polarLine_left,
      mul_zero, mul_zero]
  have h02 : C₁' 0 2 = 0 := by
    rw [hentry 0 2, he0f, he2f, hHe0, hHe2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← polarLine_def, dotProduct_canonicalPole_polarLine_right,
      mul_zero, mul_zero]
  have h11 : C₁' 1 1 = 0 := by
    rw [hentry 1 1, he1f, hHe1, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, EuclideanGeometry.isOnConic_iff.mp h₁, mul_zero, mul_zero]
  have h22 : C₁' 2 2 = 0 := by
    rw [hentry 2 2, he2f, hHe2, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      smul_eq_mul, EuclideanGeometry.isOnConic_iff.mp h₂, mul_zero, mul_zero]
  have h12 : C₁' 1 2 = -μ := by
    rw [hentry 1 2, he1f, he2f, hHe1, hHe2, mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, ← polarLine_def]
    simp only [μ]; ring
  have h10 : C₁' 1 0 = 0 := by rw [hsym'.apply 0 1, h01]
  have h20 : C₁' 2 0 = 0 := by rw [hsym'.apply 0 2, h02]
  have h21 : C₁' 2 1 = -μ := by rw [hsym'.apply 1 2, h12]
  have hon3 : EuclideanGeometry.IsOnConic C₁' ![1, 1, 1] := by
    change EuclideanGeometry.IsOnConic ((frameHomography _ p₁ p₂ p₃)ᵀ * C₁ *
      frameHomography _ p₁ p₂ p₃) ![1, 1, 1]
    rw [← isOnConic_frameHomography_iff, frameHomography_mulVec_e3 h012 p₃]; exact h₃
  have h00 : C₁' 0 0 = 2 * μ := by
    rw [EuclideanGeometry.isOnConic_iff] at hon3
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val] at hon3
    rw [h01, h02, h10, h11, h12, h20, h21, h22] at hon3
    linear_combination hon3
  refine ⟨hμ, h12, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [C₁', canonicalParabolaMatrix_def, h00, h01, h02, h10, h11, h12, h20, h21, h22]; ring

/-- Transforming by `H := canonicalParabolaFrame C₁ p₁ p₂ p₃` reduces incidence on $C_1$ to
incidence on `canonicalParabolaMatrix`. -/
theorem isOnConic_canonicalParabolaFrame_iff (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) (x' : Fin 3 → K) :
    EuclideanGeometry.IsOnConic C₁ ((canonicalParabolaFrame C₁ p₁ p₂ p₃).mulVec x') ↔
      EuclideanGeometry.IsOnConic canonicalParabolaMatrix x' := by
  obtain ⟨hμ, _, hcong⟩ :=
    canonicalParabola_congruence h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  rw [canonicalParabolaFrame_def, isOnConic_frameHomography_iff, ← canonicalParabolaFrame_def,
    hcong, EuclideanGeometry.isOnConic_smul_matrix_iff hμ]

/-- `ProjectiveConicSet (Hᵀ * C₁ * H) = ProjectiveConicSet canonicalParabolaMatrix`. -/
theorem projectiveConicSet_canonical_transform (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    ProjectiveConicSet
        ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₁ * canonicalParabolaFrame C₁ p₁ p₂ p₃) =
      ProjectiveConicSet canonicalParabolaMatrix := by
  obtain ⟨hμ, _, hcong⟩ :=
    canonicalParabola_congruence h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  rw [hcong, projectiveConicSet_smul hμ]

end FieldParabola

end CanonicalParabolaTransform

/-! ### Compiled Rational Congruence Witness -/

section Witnesses

private lemma witness_circle_setup :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 (-6) (-6) 5
    let p₁ : Fin 3 → ℚ := canonicalPoint1 1 (-6) 4
    let p₂ : Fin 3 → ℚ := canonicalPoint2 1 (-6) 4
    let p₃ : Fin 3 → ℚ := canonicalPoint3 1 (-6) 4
    (2 : ℚ) ≠ 0 ∧ C₁.IsSymm ∧ C₁.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ p₁ ∧ EuclideanGeometry.IsOnConic C₁ p₂ ∧
      EuclideanGeometry.IsOnConic C₁ p₃ ∧
      Projectivization.mk ℚ p₁ (canonicalPoint1_ne_zero _ _ _) ≠
        Projectivization.mk ℚ p₂ (canonicalPoint2_ne_zero _ _ _) ∧
      Projectivization.mk ℚ p₁ (canonicalPoint1_ne_zero _ _ _) ≠
        Projectivization.mk ℚ p₃ (canonicalPoint3_ne_zero _ _ _) ∧
      Projectivization.mk ℚ p₂ (canonicalPoint2_ne_zero _ _ _) ≠
        Projectivization.mk ℚ p₃ (canonicalPoint3_ne_zero _ _ _) := by
  intro C₁ p₁ p₂ p₃
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hdet : C₁.det ≠ 0 := by dsimp only [C₁]; rw [conicMatrix_def, det_fin_three]; norm_num
  exact ⟨h2, conicMatrix_isSymm _ _ _ _ _ _, hdet,
    isOnConic_canonicalPoint1 h2 1 0 (by norm_num) (-6) (-6) 5 4 (by norm_num),
    isOnConic_canonicalPoint2 h2 1 0 (by norm_num) (-6) (-6) 5 4 (by norm_num),
    isOnConic_canonicalPoint3 h2 (by norm_num) 0 1 (-6) (-6) 5 4 (by norm_num),
    mk_canonicalPoint1_ne_mk_canonicalPoint2 h2 (by norm_num) (-6) (by norm_num),
    mk_canonicalPoint1_ne_mk_canonicalPoint3 (by norm_num),
    mk_canonicalPoint2_ne_mk_canonicalPoint3 (by norm_num)⟩

/-- Concrete rational witness of the canonical parabola congruence on
$x^2 + y^2 - 6 x - 6 y + 5 = 0$. -/
theorem canonicalParabola_witness_rat :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 (-6) (-6) 5
    let p₁ : Fin 3 → ℚ := canonicalPoint1 1 (-6) 4
    let p₂ : Fin 3 → ℚ := canonicalPoint2 1 (-6) 4
    let p₃ : Fin 3 → ℚ := canonicalPoint3 1 (-6) 4
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ NoThreeCollinear4 (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ ∧
      Hᵀ * C₁ * H = ((325 : ℚ) / 8) • canonicalParabolaMatrix := by
  intro C₁ p₁ p₂ p₃ H
  obtain ⟨h2, hsym, hdet, hon₁, hon₂, hon₃, h₁₂, h₁₃, h₂₃⟩ := witness_circle_setup
  have hp₁ : p₁ ≠ 0 := canonicalPoint1_ne_zero _ _ _
  have hp₂ : p₂ ≠ 0 := canonicalPoint2_ne_zero _ _ _
  have hp₃ : p₃ ≠ 0 := canonicalPoint3_ne_zero _ _ _
  have hntc := canonical_noThreeCollinear4 h2 hsym hdet hp₁ hp₂ hp₃ hon₁ hon₂ hon₃ h₁₂ h₁₃ h₂₃
  obtain ⟨_, _, hcong⟩ :=
    canonicalParabola_congruence h2 hsym hdet hp₁ hp₂ hp₃ hon₁ hon₂ hon₃ h₁₂ h₁₃ h₂₃
  have hlam :
      homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ = ![(-5 : ℚ) / 16, 13 / 8, 25 / 8] := by
    have h012 : Matrix.det ![canonicalPole C₁ p₁ p₂, p₁, p₂] ≠ 0 :=
      det_canonicalPole_ne_zero hsym hdet hp₁ hp₂ hon₁ hon₂ h₁₂
    refine (eq_homographyScalars_of_mulVec_eq h012 ?_).symm
    dsimp only [C₁, p₁, p₂, p₃]
    rw [mulVec_transpose_of_cols]
    ext i; fin_cases i <;>
      (simp only [canonicalPole_def, polarLine_def, conicMatrix_def, canonicalPoint1_def,
        canonicalPoint2_def, canonicalPoint3_def, cross_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val, smul_eq_mul, Pi.smul_apply,
        Pi.add_apply]; norm_num)
  have hμeq : -(homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 1 *
      homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 2 *
      dotProduct p₁ (polarLine C₁ p₂)) = (325 : ℚ) / 8 := by
    rw [hlam]; dsimp only [C₁, p₁, p₂]
    simp only [polarLine_def, conicMatrix_def, canonicalPoint1_def, canonicalPoint2_def, mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; norm_num
  rw [hμeq] at hcong
  exact ⟨hsym, hdet, hntc, hcong⟩

end Witnesses

end Papers.arxiv_2403_08953
