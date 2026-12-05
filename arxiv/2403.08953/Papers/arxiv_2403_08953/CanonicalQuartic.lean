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
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Papers.arxiv_2403_08953.CanonicalParabola

/-!
# Canonical Quartic Reduction and Projective Intersection Set

Continuation of the canonical parabola method (Section 3.1 of Mancini and Christian,
*On the Intersection of Two Conics*, `arXiv:2403.08953`) under standard Lean axioms.

Substituting the canonical parabola relation $y' = x'^2$ into the transformed conic matrix
$C_2' = H^\top C_2 H$ yields the univariate quartic `canonicalQuarticPoly C₂'`. This module
characterizes all projective intersections `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`,
derives the exact $4$-point Bézout upper bound and algebraically closed nonemptiness theorem, and
establishes the sharp degree-reduction criterion together with a counterexample to the Section 3.1
degree remark.

## Main declarations

* `canonicalQuarticPoly`, `eval_canonicalQuarticPoly`, `canonicalIntersectionPoint`,
  `mem_projectiveConicSet_inter_canonical_iff`, `canonicalIntersectionEquiv`,
  `canonicalIntersectionEquiv_def`, `coe_canonicalIntersectionEquiv_apply`,
  `canonicalIntersectionEquiv_symm_apply_mk`, `canonicalIntersectionEquiv_mk_symm_apply`.
* `canonicalQuarticPoly_ne_zero_of_not_smul`, `exists_finset_projectiveConicSet_inter_card_le_four`,
  `nonempty_projectiveConicSet_inter_of_isAlgClosed`, `nonempty_projectiveConicSet_inter_complex`.
* `conicCoeffC_canonical_eq_zero_iff`, `conicCoeffF_canonical_eq_zero_iff`,
  `conicCoeffA_canonical_eq_zero_iff`, `canonicalQuarticPoly_natDegree_lt_four_iff`,
  `canonicalQuarticPoly_eval_zero_iff`, `canonicalIntersectionPoint_zero_mk_eq`.
* `erratum_sec31_p0_and_p2_on_C2_degree_four`, `canonical_degree_lt_four_witness_rat`,
  `complex_nonempty_inter_degenerate_coeffs_witness`.

## Source correspondence

Corresponds to `template.tex`, Section 3.1 (lines 210--248):
Eqs. `\eqref{eq:c2Generic}`--`\eqref{eq:quartic-s}` (`canonicalQuarticPoly`,
`canonicalIntersectionPoint`, `mem_projectiveConicSet_inter_canonical_iff`,
`canonicalQuarticPoly_natDegree_lt_four_iff`, `canonicalQuarticPoly_eval_zero_iff`).

## Formalization Notes

Statement discrepancy in `arXiv:2403.08953v1`, Section 3.1 (line 247): the text remarks that if
any of $\mathbf{p}_0$, $\mathbf{p}_1$, $\mathbf{p}_2$ is an intersection point, Eq.
`\eqref{eq:quartic}` has degree strictly less than $4$ and the missing solution is one of those
reference points. Under nonsingular $\mathbf{C}_1$, however: (1) $\mathbf{p}_0 \notin \mathbf{C}_1$
(`not_isOnConic_canonicalPole`), and $\mathbf{p}_0 \in \mathbf{C}_2$ keeps degree $4$; (2) degree
drops below $4$ iff $\mathbf{p}_1 \in \mathbf{C}_2$ (`canonicalQuarticPoly_natDegree_lt_four_iff`);
and (3) $\mathbf{p}_2$ maps to $[0, 0, 1]^\top = [0, 0^2, 1]^\top$ at root $x' = 0$ with
$f_2' = 0$ (`canonicalQuarticPoly_eval_zero_iff`, `canonicalIntersectionPoint_zero_mk_eq`), keeping
degree $4$ whenever $\mathbf{p}_1 \notin \mathbf{C}_2$
(`erratum_sec31_p0_and_p2_on_C2_degree_four`).
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### Canonical Quartic Reduction and Projective Intersection Bijection -/

section CanonicalQuarticReduction

section CommRingQuartic
variable {K : Type*} [CommRing K]

/-- Quartic polynomial $c_2' X^4 + b_2' X^3 + (a_2' + e_2') X^2 + d_2' X + f_2'$. -/
noncomputable def canonicalQuarticPoly (C₂' : Matrix (Fin 3) (Fin 3) K) : K[X] :=
  Polynomial.quarticPoly (conicCoeffC C₂') (conicCoeffB C₂')
    (conicCoeffA C₂' + conicCoeffE C₂') (conicCoeffD C₂') (conicCoeffF C₂')

/-- Definitional unfolding of `canonicalQuarticPoly` via `Polynomial.quarticPoly`. -/
theorem canonicalQuarticPoly_def (C₂' : Matrix (Fin 3) (Fin 3) K) :
    canonicalQuarticPoly C₂' = Polynomial.quarticPoly (conicCoeffC C₂') (conicCoeffB C₂')
      (conicCoeffA C₂' + conicCoeffE C₂') (conicCoeffD C₂') (conicCoeffF C₂') := rfl

/-- Expanded polynomial form of `canonicalQuarticPoly C₂'`. -/
theorem canonicalQuarticPoly_eq_poly (C₂' : Matrix (Fin 3) (Fin 3) K) :
    canonicalQuarticPoly C₂' = C (conicCoeffC C₂') * X ^ 4 + C (conicCoeffB C₂') * X ^ 3 +
      C (conicCoeffA C₂' + conicCoeffE C₂') * X ^ 2 + C (conicCoeffD C₂') * X +
      C (conicCoeffF C₂') := by rw [canonicalQuarticPoly_def, Polynomial.quarticPoly_def]

/-- For symmetric $C_2'$, `canonicalQuarticPoly C₂'` writes directly in matrix entries. -/
theorem canonicalQuarticPoly_of_symm {C₂' : Matrix (Fin 3) (Fin 3) K} (hC₂' : C₂'.IsSymm) :
    canonicalQuarticPoly C₂' = Polynomial.quarticPoly (C₂' 1 1) (2 * C₂' 0 1)
      (C₂' 0 0 + 2 * C₂' 1 2) (2 * C₂' 0 2) (C₂' 2 2) := by
  rw [canonicalQuarticPoly_def, conicCoeffA_def, conicCoeffB_of_symm hC₂', conicCoeffC_def,
    conicCoeffD_of_symm hC₂', conicCoeffE_of_symm hC₂', conicCoeffF_def]

@[simp, grind =] theorem coeff_canonicalQuarticPoly_four (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').coeff 4 = conicCoeffC C₂' := by
  rw [canonicalQuarticPoly_def, coeff_quarticPoly_four]
@[simp, grind =] theorem coeff_canonicalQuarticPoly_three (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').coeff 3 = conicCoeffB C₂' := by
  rw [canonicalQuarticPoly_def, coeff_quarticPoly_three]
@[simp, grind =] theorem coeff_canonicalQuarticPoly_two (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').coeff 2 = conicCoeffA C₂' + conicCoeffE C₂' := by
  rw [canonicalQuarticPoly_def, coeff_quarticPoly_two]
@[simp, grind =] theorem coeff_canonicalQuarticPoly_one (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').coeff 1 = conicCoeffD C₂' := by
  rw [canonicalQuarticPoly_def, coeff_quarticPoly_one]
@[simp, grind =] theorem coeff_canonicalQuarticPoly_zero (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').coeff 0 = conicCoeffF C₂' := by
  rw [canonicalQuarticPoly_def, coeff_quarticPoly_zero]

/-- `canonicalQuarticPoly C₂'` has natural degree at most `4`. -/
theorem natDegree_canonicalQuarticPoly_le (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').natDegree ≤ 4 := natDegree_quarticPoly_le _ _ _ _ _

/-- `canonicalQuarticPoly C₂'` has natural degree `4` when `conicCoeffC C₂' ≠ 0`. -/
theorem natDegree_canonicalQuarticPoly_eq_four {C₂' : Matrix (Fin 3) (Fin 3) K}
    (hc : conicCoeffC C₂' ≠ 0) : (canonicalQuarticPoly C₂').natDegree = 4 :=
  natDegree_quarticPoly_of_ne_zero hc _ _ _ _

/-- `canonicalQuarticPoly C₂'` has degree `< 4` iff `conicCoeffC C₂' = 0`. -/
theorem canonicalQuarticPoly_natDegree_lt_four_iff_coeffC (C₂' : Matrix (Fin 3) (Fin 3) K) :
    (canonicalQuarticPoly C₂').natDegree < 4 ↔ conicCoeffC C₂' = 0 := by
  by_cases hc : conicCoeffC C₂' = 0
  · refine ⟨fun _ ↦ hc, fun _ ↦ ?_⟩
    have hle : (canonicalQuarticPoly C₂').natDegree ≤ 3 := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hgt
      · simp [hc]
      · exact coeff_quarticPoly_of_gt hgt _ _ _ _ _
    omega
  · rw [natDegree_canonicalQuarticPoly_eq_four hc]
    exact ⟨fun h ↦ absurd h (by omega), fun h ↦ absurd h hc⟩

/-- Evaluating `canonicalQuarticPoly C₂'` at `x'` equals `conicQuadratic` at `(x', x'^2)`. -/
theorem eval_canonicalQuarticPoly_eq_conicQuadratic (C₂' : Matrix (Fin 3) (Fin 3) K) (x' : K) :
    (canonicalQuarticPoly C₂').eval x' =
      conicQuadratic (conicCoeffA C₂') (conicCoeffB C₂') (conicCoeffC C₂')
        (conicCoeffD C₂') (conicCoeffE C₂') (conicCoeffF C₂') x' (x' ^ 2) := by
  rw [canonicalQuarticPoly_eq_poly, conicQuadratic_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

/-- Evaluating `canonicalQuarticPoly C₂'` at `x'` equals `[x', x'^2, 1]ᵀ C₂' [x', x'^2, 1]`. -/
theorem eval_canonicalQuarticPoly (C₂' : Matrix (Fin 3) (Fin 3) K) (x' : K) :
    (canonicalQuarticPoly C₂').eval x' =
      dotProduct ![x', x' ^ 2, 1] (C₂'.mulVec ![x', x' ^ 2, 1]) := by
  rw [dotProduct_mulVec_affine, eval_canonicalQuarticPoly_eq_conicQuadratic]

/-- Recovering a homogeneous intersection point `H *ᵥ ![x', x'^2, 1]` from a quartic root `x'`. -/
def canonicalIntersectionPoint (H : Matrix (Fin 3) (Fin 3) K) (x' : K) : Fin 3 → K :=
  H.mulVec ![x', x' ^ 2, 1]

/-- Definitional unfolding of `canonicalIntersectionPoint`. -/
theorem canonicalIntersectionPoint_def (H : Matrix (Fin 3) (Fin 3) K) (x' : K) :
    canonicalIntersectionPoint H x' = H.mulVec ![x', x' ^ 2, 1] := rfl

end CommRingQuartic

section FieldQuartic
variable {K : Type*} [Field K]

/-- Affine incidence in the canonical frame: `![x', y', 1]` lies on `canonicalParabolaMatrix` and
$C_2'$ iff $y' = x'^2$ and `canonicalQuarticPoly C₂'` vanishes at $x'$. -/
theorem isOnConic_canonicalParabola_and_iff_affine (h2 : (2 : K) ≠ 0)
    (C₂' : Matrix (Fin 3) (Fin 3) K) (x' y' : K) :
    EuclideanGeometry.IsOnConic canonicalParabolaMatrix ![x', y', 1] ∧
        EuclideanGeometry.IsOnConic C₂' ![x', y', 1] ↔
      y' = x' ^ 2 ∧ (canonicalQuarticPoly C₂').eval x' = 0 := by
  rw [isOnConic_canonicalParabolaMatrix_affine_iff h2]
  refine ⟨fun ⟨hy, hC₂⟩ ↦ ⟨hy.symm, by rwa [eval_canonicalQuarticPoly, hy,
    ← EuclideanGeometry.isOnConic_iff]⟩, fun ⟨hy, hev⟩ ↦ ⟨hy.symm, ?_⟩⟩
  rwa [hy, EuclideanGeometry.isOnConic_iff, ← eval_canonicalQuarticPoly]

/-- Homogeneous incidence in the canonical frame for any nonzero `q' : Fin 3 → K`. -/
theorem isOnConic_canonicalParabola_and_iff (h2 : (2 : K) ≠ 0) (C₂' : Matrix (Fin 3) (Fin 3) K)
    {q' : Fin 3 → K} (hq' : q' ≠ 0) :
    EuclideanGeometry.IsOnConic canonicalParabolaMatrix q' ∧ EuclideanGeometry.IsOnConic C₂' q' ↔
      (q' 2 ≠ 0 ∧ q' 1 / q' 2 = (q' 0 / q' 2) ^ 2 ∧
          (canonicalQuarticPoly C₂').eval (q' 0 / q' 2) = 0) ∨
        (q' 2 = 0 ∧ q' 0 = 0 ∧ conicCoeffC C₂' = 0) := by
  constructor
  · rintro ⟨hp, hq⟩
    rw [isOnConic_canonicalParabolaMatrix_iff_eq h2] at hp
    by_cases h2z : q' 2 = 0
    · right
      have h0z : q' 0 = 0 := sq_eq_zero_iff.mp (by rw [hp, h2z, mul_zero])
      have hq'1 : q' = q' 1 • ![0, 1, 0] := by ext i; fin_cases i <;> simp [h0z, h2z]
      have h1nz : q' 1 ≠ 0 := fun h1 ↦ hq' (by rw [hq'1, h1, zero_smul])
      rw [hq'1, EuclideanGeometry.isOnConic_smul_iff h1nz, EuclideanGeometry.isOnConic_iff] at hq
      exact ⟨h2z, h0z, by simpa [conicCoeffC_def, mulVec, dotProduct, Fin.sum_univ_three] using hq⟩
    · left
      have hq'sc : q' = q' 2 • ![q' 0 / q' 2, q' 1 / q' 2, 1] := by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h2z]
      have haff : EuclideanGeometry.IsOnConic canonicalParabolaMatrix ![q' 0 / q' 2, q' 1 / q' 2, 1]
          ∧ EuclideanGeometry.IsOnConic C₂' ![q' 0 / q' 2, q' 1 / q' 2, 1] := by
        rw [← EuclideanGeometry.isOnConic_smul_iff h2z (M := canonicalParabolaMatrix),
          ← EuclideanGeometry.isOnConic_smul_iff h2z (M := C₂'), ← hq'sc]
        exact ⟨(isOnConic_canonicalParabolaMatrix_iff_eq h2 _).mpr hp, hq⟩
      exact ⟨h2z, (isOnConic_canonicalParabola_and_iff_affine h2 C₂' _ _).mp haff⟩
  · rintro (⟨h2z, hy, hev⟩ | ⟨h2z, h0z, hc0⟩)
    · have hq'sc : q' = q' 2 • ![q' 0 / q' 2, q' 1 / q' 2, 1] := by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h2z]
      rw [hq'sc, EuclideanGeometry.isOnConic_smul_iff h2z,
        EuclideanGeometry.isOnConic_smul_iff h2z]
      exact (isOnConic_canonicalParabola_and_iff_affine h2 C₂' _ _).mpr ⟨hy, hev⟩
    · have hq'sc : q' = q' 1 • ![0, 1, 0] := by ext i; fin_cases i <;> simp [h0z, h2z]
      have h1nz : q' 1 ≠ 0 := fun h1 ↦ hq' (by rw [hq'sc, h1, zero_smul])
      rw [hq'sc, EuclideanGeometry.isOnConic_smul_iff h1nz,
        EuclideanGeometry.isOnConic_smul_iff h1nz, isOnConic_canonicalParabolaMatrix_iff_eq h2]
      exact ⟨by simp, by simpa [EuclideanGeometry.isOnConic_iff, conicCoeffC_def, mulVec,
        dotProduct, Fin.sum_univ_three] using hc0⟩

/-- Projective intersection characterization in the canonical frame. -/
theorem mem_projectiveConicSet_canonicalParabola_and_iff (h2 : (2 : K) ≠ 0)
    (C₂' : Matrix (Fin 3) (Fin 3) K) (q' : ℙ K (Fin 3 → K)) :
    q' ∈ ProjectiveConicSet (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) ∩
        ProjectiveConicSet C₂' ↔
      (∃ x' : K, (canonicalQuarticPoly C₂').eval x' = 0 ∧
          q' = Projectivization.mk K ![x', x' ^ 2, 1] (parabola_affine_ne_zero x')) ∨
        (conicCoeffC C₂' = 0 ∧ q' = Projectivization.mk K ![0, 1, 0] e1_ne_zero) := by
  induction q' using Projectivization.ind with | h v hv =>
  simp only [Set.mem_inter_iff, mk_mem_projectiveConicSet_iff]
  rw [isOnConic_canonicalParabola_and_iff h2 C₂' hv]
  constructor
  · rintro (⟨h2z, hy, hev⟩ | ⟨h2z, h0z, hc0⟩)
    · left
      refine ⟨v 0 / v 2, hev, (Projectivization.mk_eq_mk_iff K v _ hv _).mpr
        ⟨Units.mk0 (v 2) h2z, ?_⟩⟩
      ext i; fin_cases i
      · simp [mul_div_cancel₀ _ h2z]
      · simp [← hy, mul_div_cancel₀ _ h2z]
      · simp
    · right
      have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (by ext i; fin_cases i <;> assumption)
      exact ⟨hc0, (Projectivization.mk_eq_mk_iff K v _ hv e1_ne_zero).mpr
        ⟨Units.mk0 (v 1) hv1, by ext i; fin_cases i <;> simp [h0z, h2z]⟩⟩
  · rintro (⟨x', hev, hmk⟩ | ⟨hc0, hmk⟩)
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K v _ hv _).mp hmk
      have hv0 : v 0 = (a : K) * x' := by simp [← ha, Units.smul_def]
      have hv1 : v 1 = (a : K) * x' ^ 2 := by simp [← ha, Units.smul_def]
      have hv2 : v 2 = (a : K) := by simp [← ha, Units.smul_def]
      left; rw [hv0, hv1, hv2, mul_div_cancel_left₀ _ a.ne_zero, mul_div_cancel_left₀ _ a.ne_zero]
      exact ⟨a.ne_zero, rfl, hev⟩
    · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K v _ hv e1_ne_zero).mp hmk
      exact Or.inr ⟨by simp [← ha], by simp [← ha], hc0⟩

/-- `canonicalIntersectionPoint H x'` is nonzero whenever `H.det ≠ 0`. -/
theorem canonicalIntersectionPoint_ne_zero {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0)
    (x' : K) : canonicalIntersectionPoint H x' ≠ 0 := fun h0 ↦
  parabola_affine_ne_zero x' (mulVec_eq_zero_of_det_ne_zero hH h0)

/-- Any root `x'` of `canonicalQuarticPoly (Hᵀ * C₂ * H)` lifts to a common point
`canonicalIntersectionPoint H x'` on both `C₁` and `C₂`. -/
theorem isOnConic_canonicalIntersectionPoint (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) K)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) {x' : K}
    (hx' : (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval x' = 0) :
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    canonicalIntersectionPoint H x' ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ (canonicalIntersectionPoint H x') ∧
      EuclideanGeometry.IsOnConic C₂ (canonicalIntersectionPoint H x') := by
  intro H
  have hHdet : H.det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have haff := (isOnConic_canonicalParabola_and_iff_affine h2 (Hᵀ * C₂ * H) x' (x' ^ 2)).mpr
    ⟨rfl, hx'⟩
  refine ⟨canonicalIntersectionPoint_ne_zero hHdet x', ?_, ?_⟩
  · rw [canonicalIntersectionPoint_def,
      isOnConic_canonicalParabolaFrame_iff h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
    exact haff.1
  · dsimp only [H]
    rw [canonicalIntersectionPoint_def, canonicalParabolaFrame_def, isOnConic_frameHomography_iff]
    exact haff.2

/-- Injectivity of $x' \mapsto [\text{canonicalIntersectionPoint } H\ x']$ for nonsingular $H$. -/
theorem canonicalIntersectionPoint_mk_injective {H : Matrix (Fin 3) (Fin 3) K} (hH : H.det ≠ 0) :
    Function.Injective (fun x' : K ↦ Projectivization.mk K (canonicalIntersectionPoint H x')
      (canonicalIntersectionPoint_ne_zero hH x')) := by
  intro x₁ x₂ hmk
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk
  have hvec : (a : K) • ![x₂, x₂ ^ 2, 1] = ![x₁, x₁ ^ 2, 1] := by
    rw [canonicalIntersectionPoint_def, canonicalIntersectionPoint_def, Units.smul_def,
      ← mulVec_smul] at ha
    exact mulVec_eq_zero_of_det_ne_zero hH (by rw [mulVec_sub, ha, sub_self]) |> sub_eq_zero.mp
  have ha1 : (a : K) = 1 := by simpa using congrFun hvec 2
  have hx : (a : K) * x₂ = x₁ := by simpa using congrFun hvec 0
  rw [ha1, one_mul] at hx; exact hx.symm

/-- No affine parabola point `canonicalIntersectionPoint H x'` is projectively equal to `p₁`. -/
theorem canonicalIntersectionPoint_mk_ne_p1 (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) (x' : K) :
    Projectivization.mk K (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x')
        (canonicalIntersectionPoint_ne_zero
          (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
          x') ≠ Projectivization.mk K p₁ hp₁ := by
  set H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  have hH : H.det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  intro hmk
  obtain ⟨_, _, hz1, _⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
  have hp1_eq : H.mulVec ![0, 1, 0] =
      homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 1 • p₁ :=
    frameHomography_mulVec_e1 _ p₁ p₂ p₃
  have hmk1 : Projectivization.mk K p₁ hp₁ =
      Projectivization.mk K (H.mulVec ![0, 1, 0]) (by rw [hp1_eq]; exact smul_ne_zero hz1 hp₁) :=
    (Projectivization.mk_eq_mk_iff K p₁ _ hp₁ _).mpr ⟨(Units.mk0 _ hz1)⁻¹, by
      rw [hp1_eq, Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul,
        inv_mul_cancel₀ hz1, one_smul]⟩
  rw [hmk1] at hmk
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff K _ _ _ _).mp hmk
  have hvec : (a : K) • (![0, 1, 0] : Fin 3 → K) = ![x', x' ^ 2, 1] := by
    rw [canonicalIntersectionPoint_def, Units.smul_def, ← mulVec_smul] at ha
    exact mulVec_eq_zero_of_det_ne_zero hH (by rw [mulVec_sub, ha, sub_self]) |> sub_eq_zero.mp
  have h01 : (0 : K) = 1 := by simpa using congrFun hvec 2
  exact zero_ne_one h01

end FieldQuartic

end CanonicalQuarticReduction

/-! ### Degree Reduction Characterization and Section 3.1 Erratum Analysis -/

section DegreeReductionAndErratum

section CoeffsHomography
variable {K : Type*} [Field K]

private lemma conj_diag_basis (C₂ : Matrix (Fin 3) (Fin 3) K) (p₀ p₁ p₂ p₃ : Fin 3 → K)
    (eᵢ : Fin 3 → K) (i : Fin 3) (hi : eᵢ = fun k ↦ if k = i then 1 else 0) :
    ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) i i =
      dotProduct ((frameHomography p₀ p₁ p₂ p₃).mulVec eᵢ)
        (C₂.mulVec ((frameHomography p₀ p₁ p₂ p₃).mulVec eᵢ)) := by
  subst hi
  fin_cases i <;>
    simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- `conicCoeffA (Hᵀ * C₂ * H)` equals `λ₀^2 * (p₀ᵀ C₂ p₀)`. -/
theorem conicCoeffA_frameHomography_conj (C₂ : Matrix (Fin 3) (Fin 3) K)
    (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    conicCoeffA ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) =
      homographyScalars p₀ p₁ p₂ p₃ 0 ^ 2 * dotProduct p₀ (C₂.mulVec p₀) := by
  have he0f : (fun k : Fin 3 ↦ if k = 0 then (1 : K) else 0) = ![1, 0, 0] := by
    ext k; fin_cases k <;> rfl
  rw [conicCoeffA_def, conj_diag_basis C₂ p₀ p₁ p₂ p₃ ![1, 0, 0] 0 he0f.symm,
    frameHomography_mulVec_e0, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]; ring

/-- `conicCoeffC (Hᵀ * C₂ * H)` equals `λ₁^2 * (p₁ᵀ C₂ p₁)`. -/
theorem conicCoeffC_frameHomography_conj (C₂ : Matrix (Fin 3) (Fin 3) K)
    (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    conicCoeffC ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) =
      homographyScalars p₀ p₁ p₂ p₃ 1 ^ 2 * dotProduct p₁ (C₂.mulVec p₁) := by
  have he1f : (fun k : Fin 3 ↦ if k = 1 then (1 : K) else 0) = ![0, 1, 0] := by
    ext k; fin_cases k <;> rfl
  rw [conicCoeffC_def, conj_diag_basis C₂ p₀ p₁ p₂ p₃ ![0, 1, 0] 1 he1f.symm,
    frameHomography_mulVec_e1, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]; ring

/-- `conicCoeffF (Hᵀ * C₂ * H)` equals `λ₂^2 * (p₂ᵀ C₂ p₂)`. -/
theorem conicCoeffF_frameHomography_conj (C₂ : Matrix (Fin 3) (Fin 3) K)
    (p₀ p₁ p₂ p₃ : Fin 3 → K) :
    conicCoeffF ((frameHomography p₀ p₁ p₂ p₃)ᵀ * C₂ * frameHomography p₀ p₁ p₂ p₃) =
      homographyScalars p₀ p₁ p₂ p₃ 2 ^ 2 * dotProduct p₂ (C₂.mulVec p₂) := by
  have he2f : (fun k : Fin 3 ↦ if k = 2 then (1 : K) else 0) = ![0, 0, 1] := by
    ext k; fin_cases k <;> rfl
  rw [conicCoeffF_def, conj_diag_basis C₂ p₀ p₁ p₂ p₃ ![0, 0, 1] 2 he2f.symm,
    frameHomography_mulVec_e2, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    smul_eq_mul]; ring

end CoeffsHomography

section FieldErratum
variable {K : Type*} [Field K]

/-- Under the canonical parabola construction, `conicCoeffC (Hᵀ * C₂ * H) = 0` iff
`IsOnConic C₂ p₁`. -/
theorem conicCoeffC_canonical_eq_zero_iff (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) K)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    conicCoeffC ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃) = 0 ↔ EuclideanGeometry.IsOnConic C₂ p₁ := by
  obtain ⟨_, _, hz1, _⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
  rw [canonicalParabolaFrame_def, conicCoeffC_frameHomography_conj, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hz1), EuclideanGeometry.isOnConic_iff]

/-- Under the canonical parabola construction, `conicCoeffF (Hᵀ * C₂ * H) = 0` iff
`IsOnConic C₂ p₂`. -/
theorem conicCoeffF_canonical_eq_zero_iff (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) K)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    conicCoeffF ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃) = 0 ↔ EuclideanGeometry.IsOnConic C₂ p₂ := by
  obtain ⟨_, _, _, hz2⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
  rw [canonicalParabolaFrame_def, conicCoeffF_frameHomography_conj, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hz2), EuclideanGeometry.isOnConic_iff]

/-- Under the canonical parabola construction, `conicCoeffA (Hᵀ * C₂ * H) = 0` iff
`IsOnConic C₂ (canonicalPole C₁ p₁ p₂)`. -/
theorem conicCoeffA_canonical_eq_zero_iff (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) K)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    conicCoeffA ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃) = 0 ↔
      EuclideanGeometry.IsOnConic C₂ (canonicalPole C₁ p₁ p₂) := by
  obtain ⟨_, hz0, _, _⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
  rw [canonicalParabolaFrame_def, conicCoeffA_frameHomography_conj, mul_eq_zero,
    or_iff_right (pow_ne_zero 2 hz0), EuclideanGeometry.isOnConic_iff]

/-- **Sharp degree-reduction criterion**: `canonicalQuarticPoly (Hᵀ * C₂ * H)` has degree `< 4` iff
$p_1$ lies on $C_2$ (hence on $C_1 \cap C_2$), regardless of $p_0$ and $p_2$. -/
theorem canonicalQuarticPoly_natDegree_lt_four_iff (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).natDegree < 4 ↔ EuclideanGeometry.IsOnConic C₂ p₁ := by
  rw [canonicalQuarticPoly_natDegree_lt_four_iff_coeffC]
  exact conicCoeffC_canonical_eq_zero_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃

/-- The reference point $p_2$ lies on $C_2$ iff $0$ is a root of
`canonicalQuarticPoly (Hᵀ * C₂ * H)`. -/
theorem canonicalQuarticPoly_eval_zero_iff (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) K)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval 0 = 0 ↔ EuclideanGeometry.IsOnConic C₂ p₂ := by
  have hev : (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval 0 =
      conicCoeffF ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
        canonicalParabolaFrame C₁ p₁ p₂ p₃) := by rw [canonicalQuarticPoly_eq_poly]; simp
  rw [hev]
  exact conicCoeffF_canonical_eq_zero_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃

/-- Evaluating `canonicalIntersectionPoint H 0` recovers the projective point $[p_2]$. -/
theorem canonicalIntersectionPoint_zero_mk_eq (h2 : (2 : K) ≠ 0) {C₁ : Matrix (Fin 3) (Fin 3) K}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    Projectivization.mk K (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) 0)
        (canonicalIntersectionPoint_ne_zero
          (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
          0) = Projectivization.mk K p₂ hp₂ := by
  obtain ⟨_, _, _, hz2⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
  have heq : canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) 0 =
      homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 2 • p₂ := by
    rw [canonicalIntersectionPoint_def, show (0 : K) ^ 2 = 0 by ring, canonicalParabolaFrame_def]
    exact frameHomography_mulVec_e2 _ p₁ p₂ p₃
  exact (Projectivization.mk_eq_mk_iff K _ p₂ _ hp₂).mpr ⟨Units.mk0 _ hz2, heq.symm⟩

/-- **Complete projective intersection characterization** in original coordinates. -/
theorem mem_projectiveConicSet_inter_canonical_iff (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) (q : ℙ K (Fin 3 → K)) :
    q ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      (∃ x' : K, (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
          canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval x' = 0 ∧
          q = Projectivization.mk K
            (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x')
            (canonicalIntersectionPoint_ne_zero
              (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
                h₁₂ h₁₃ h₂₃) x')) ∨
        (EuclideanGeometry.IsOnConic C₂ p₁ ∧ q = Projectivization.mk K p₁ hp₁) := by
  set H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  have hH : H.det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  obtain ⟨_, _, hz1, _⟩ := (noThreeCollinear4_iff_homographyScalars_ne_zero _ _ _ _).mp
    (canonical_noThreeCollinear4 h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃)
  have hH1 : H.mulVec ![0, 1, 0] =
      homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 1 • p₁ :=
    frameHomography_mulVec_e1 _ p₁ p₂ p₃
  induction q using Projectivization.ind with | h v hv =>
  let w := H⁻¹.mulVec v
  have hvw : v = H.mulVec w := by
    rw [show w = H⁻¹.mulVec v from rfl, mulVec_mulVec,
      mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hH), one_mulVec]
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by rw [hvw, hw0, mulVec_zero])
  have hmem : Projectivization.mk K v hv ∈ ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ ↔
      Projectivization.mk K w hw_ne ∈
        ProjectiveConicSet (canonicalParabolaMatrix : Matrix (Fin 3) (Fin 3) K) ∩
          ProjectiveConicSet (Hᵀ * C₂ * H) := by
    simp only [Set.mem_inter_iff, mk_mem_projectiveConicSet_iff]
    rw [hvw, isOnConic_canonicalParabolaFrame_iff h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃]
    have hcon : EuclideanGeometry.IsOnConic C₂ (H.mulVec w) ↔
        EuclideanGeometry.IsOnConic (Hᵀ * C₂ * H) w := by
      dsimp only [H]; rw [canonicalParabolaFrame_def, isOnConic_frameHomography_iff]
    rw [hcon]
  rw [hmem, mem_projectiveConicSet_canonicalParabola_and_iff h2 (Hᵀ * C₂ * H)]
  have hc_iff : conicCoeffC (Hᵀ * C₂ * H) = 0 ↔ EuclideanGeometry.IsOnConic C₂ p₁ :=
    conicCoeffC_canonical_eq_zero_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hmk_aff : ∀ x' : K,
      Projectivization.mk K w hw_ne = Projectivization.mk K ![x', x' ^ 2, 1]
          (parabola_affine_ne_zero x') ↔
        Projectivization.mk K v hv = Projectivization.mk K (canonicalIntersectionPoint H x')
          (canonicalIntersectionPoint_ne_zero hH x') := fun x' ↦ by
    rw [Projectivization.mk_eq_mk_iff, Projectivization.mk_eq_mk_iff]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, by rw [hvw, canonicalIntersectionPoint_def, Units.smul_def,
      ← mulVec_smul, ← Units.smul_def, ha]⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
    rw [hvw, canonicalIntersectionPoint_def, Units.smul_def, ← mulVec_smul] at ha
    have hd := congrArg H⁻¹.mulVec ha
    rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH),
      one_mulVec, one_mulVec, ← Units.smul_def] at hd
  have hmk_inf : Projectivization.mk K w hw_ne = Projectivization.mk K ![0, 1, 0] e1_ne_zero ↔
      Projectivization.mk K v hv = Projectivization.mk K p₁ hp₁ := by
    rw [Projectivization.mk_eq_mk_iff, Projectivization.mk_eq_mk_iff]
    constructor
    · rintro ⟨a, ha⟩; refine ⟨a * Units.mk0 _ hz1, ?_⟩
      rw [Units.smul_def, Units.val_mul, Units.val_mk0, mul_smul, ← hH1, ← mulVec_smul,
        ← Units.smul_def, ha, hvw]
    · rintro ⟨a, ha⟩; refine ⟨a * (Units.mk0 _ hz1)⁻¹, ?_⟩
      have haeq' : H.mulVec (((a * (Units.mk0 _ hz1)⁻¹ : Kˣ) : K) • ![0, 1, 0]) = H.mulVec w := by
        rw [mulVec_smul, hH1, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, smul_smul,
          mul_assoc, inv_mul_cancel₀ hz1, mul_one, ← Units.smul_def, ha, hvw]
      have hd := congrArg H⁻¹.mulVec haeq'
      rwa [mulVec_mulVec, mulVec_mulVec, nonsing_inv_mul H (isUnit_iff_ne_zero.mpr hH),
        one_mulVec, one_mulVec] at hd
  exact ⟨fun h ↦ h.elim (fun ⟨x', hev, hmk⟩ ↦ Or.inl ⟨x', hev, (hmk_aff x').mp hmk⟩)
      (fun ⟨hc0, hmk⟩ ↦ Or.inr ⟨hc_iff.mp hc0, hmk_inf.mp hmk⟩),
    fun h ↦ h.elim (fun ⟨x', hev, hmk⟩ ↦ Or.inl ⟨x', hev, (hmk_aff x').mpr hmk⟩)
      (fun ⟨hp1on, hmk⟩ ↦ Or.inr ⟨hc_iff.mpr hp1on, hmk_inf.mpr hmk⟩)⟩

/-- When $p_1 \notin C_2$, the affine roots of `canonicalQuarticPoly (Hᵀ * C₂ * H)` are in exact
bijection with `ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`. -/
noncomputable def canonicalIntersectionEquiv (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁) :
    {x' : K // (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval x' = 0} ≃
      ↥(ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂) := by
  have hH : (canonicalParabolaFrame C₁ p₁ p₂ p₃).det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  refine Equiv.ofBijective
    (fun x' ↦ ⟨Projectivization.mk K
        (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x'.1)
        (canonicalIntersectionPoint_ne_zero hH x'.1), by
      rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
        h₁₂ h₁₃ h₂₃]
      exact Or.inl ⟨x'.1, x'.2, rfl⟩⟩) ?_
  refine ⟨fun _ _ heq ↦ Subtype.ext (canonicalIntersectionPoint_mk_injective hH
    (congrArg Subtype.val heq)), fun ⟨_, hq⟩ ↦ ?_⟩
  rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
    h₁₂ h₁₃ h₂₃] at hq
  rcases hq with ⟨x', hev, rfl⟩ | ⟨hp1on, _⟩
  · exact ⟨⟨x', hev⟩, rfl⟩
  · exact absurd hp1on hp1_off

/-- Explicit unfolding of `canonicalIntersectionEquiv`. -/
theorem canonicalIntersectionEquiv_def (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁)
    (x' : {x' : K // (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval x' = 0}) :
    canonicalIntersectionEquiv h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_off x' =
      ⟨Projectivization.mk K
          (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x'.1)
          (canonicalIntersectionPoint_ne_zero
            (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
              h₁₂ h₁₃ h₂₃) x'.1), by
        rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
          h₁₂ h₁₃ h₂₃]
        exact Or.inl ⟨x'.1, x'.2, rfl⟩⟩ := rfl

/-- Projective coercion of `canonicalIntersectionEquiv` evaluates to
`Projectivization.mk K (canonicalIntersectionPoint H x'.1) _`. -/
@[simp, grind =] theorem coe_canonicalIntersectionEquiv_apply (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁)
    (x' : {x' : K // (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval x' = 0}) :
    (canonicalIntersectionEquiv h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_off
        x' : ℙ K (Fin 3 → K)) =
      Projectivization.mk K
        (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x'.1)
        (canonicalIntersectionPoint_ne_zero
          (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
            h₁₂ h₁₃ h₂₃) x'.1) := rfl

/-- When $p_1 \notin C_2$ and `[canonicalIntersectionPoint H x']` lies in
`ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂`, $x'$ is a root of `canonicalQuarticPoly`. -/
theorem eval_canonicalQuarticPoly_eq_zero_of_mk_mem (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁) {x' : K}
    {hnz : canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x' ≠ 0}
    (hmem : Projectivization.mk K
        (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x') hnz ∈
        ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂) :
    (canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃)).eval x' = 0 := by
  have hH : (canonicalParabolaFrame C₁ p₁ p₂ p₃).det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
    h₁₂ h₁₃ h₂₃] at hmem
  rcases hmem with ⟨y', hy', hmk⟩ | ⟨hp1on, _⟩
  · have hxy : x' = y' := canonicalIntersectionPoint_mk_injective hH hmk
    rwa [hxy]
  · exact absurd hp1on hp1_off

/-- Applying `(canonicalIntersectionEquiv ...).symm` to an intersection point
`[canonicalIntersectionPoint H x']` recovers `x'`. -/
@[simp] theorem canonicalIntersectionEquiv_symm_apply_mk (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁) {x' : K}
    {hnz : canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x' ≠ 0}
    (hmem : Projectivization.mk K
        (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x') hnz ∈
        ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂) :
    (canonicalIntersectionEquiv h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
        hp1_off).symm
      ⟨Projectivization.mk K
          (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃) x') hnz,
        hmem⟩ =
      ⟨x', eval_canonicalQuarticPoly_eq_zero_of_mk_mem h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃
        h₁ h₂ h₃ h₁₂ h₁₃ h₂₃ hp1_off hmem⟩ := by
  apply (canonicalIntersectionEquiv h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
    hp1_off).injective
  apply Subtype.ext
  simp only [Equiv.apply_symm_apply, coe_canonicalIntersectionEquiv_apply]

/-- Lifting the parameter `(canonicalIntersectionEquiv ...).symm q` back through
`canonicalIntersectionPoint` recovers `(q : ℙ K (Fin 3 → K))`. -/
@[simp] theorem canonicalIntersectionEquiv_mk_symm_apply (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) {p₁ p₂ p₃ : Fin 3 → K}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0) (h₁ : EuclideanGeometry.IsOnConic C₁ p₁)
    (h₂ : EuclideanGeometry.IsOnConic C₁ p₂) (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃)
    (hp1_off : ¬ EuclideanGeometry.IsOnConic C₂ p₁)
    (q : ↥(ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂)) :
    Projectivization.mk K
        (canonicalIntersectionPoint (canonicalParabolaFrame C₁ p₁ p₂ p₃)
          ((canonicalIntersectionEquiv h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
            h₁₂ h₁₃ h₂₃ hp1_off).symm q).1)
        (canonicalIntersectionPoint_ne_zero
          (canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃
            h₁₂ h₁₃ h₂₃) _) =
      (q : ℙ K (Fin 3 → K)) := by
  rw [← coe_canonicalIntersectionEquiv_apply h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃
    h₂₃ hp1_off, Equiv.apply_symm_apply]

/-- If $C_2$ is symmetric and not a scalar multiple of $C_1$, then
`canonicalQuarticPoly (Hᵀ * C₂ * H)` is nonzero. -/
theorem canonicalQuarticPoly_ne_zero_of_not_smul (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) (hnot : ∀ α : K, C₂ ≠ α • C₁)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    canonicalQuarticPoly ((canonicalParabolaFrame C₁ p₁ p₂ p₃)ᵀ * C₂ *
      canonicalParabolaFrame C₁ p₁ p₂ p₃) ≠ 0 := by
  set H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  intro hzero
  obtain ⟨hμ, _, hcong⟩ :=
    canonicalParabola_congruence h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  set C₂' := Hᵀ * C₂ * H
  have hC₂'sym : C₂'.IsSymm := by
    dsimp only [C₂', H]; rw [canonicalParabolaFrame_def]
    exact isSymm_frameHomography_conj hC₂sym _ _ _ _
  have h4 : C₂' 1 1 = 0 := by
    simpa [conicCoeffC_def] using congrArg (fun p : K[X] ↦ p.coeff 4) hzero
  have h3 : C₂' 0 1 = 0 := (mul_eq_zero.mp (by
    simpa [conicCoeffB_of_symm hC₂'sym] using
      congrArg (fun p : K[X] ↦ p.coeff 3) hzero)).resolve_left h2
  have h2c : C₂' 0 0 + 2 * C₂' 1 2 = 0 := by
    simpa [conicCoeffA_def, conicCoeffE_of_symm hC₂'sym] using
      congrArg (fun p : K[X] ↦ p.coeff 2) hzero
  have h1 : C₂' 0 2 = 0 := (mul_eq_zero.mp (by
    simpa [conicCoeffD_of_symm hC₂'sym] using
      congrArg (fun p : K[X] ↦ p.coeff 1) hzero)).resolve_left h2
  have h0 : C₂' 2 2 = 0 := by
    simpa [conicCoeffF_def] using congrArg (fun p : K[X] ↦ p.coeff 0) hzero
  have hC₂'eq : C₂' = (-C₂' 1 2) • canonicalParabolaMatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [canonicalParabolaMatrix_def, h4, h3, h1, h0, hC₂'sym.apply 0 1, hC₂'sym.apply 0 2,
        hC₂'sym.apply 1 2]
    · linear_combination h2c
  let μ := -(homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 1 *
    homographyScalars (canonicalPole C₁ p₁ p₂) p₁ p₂ p₃ 2 * dotProduct p₁ (polarLine C₁ p₂))
  have hC₂'C₁' : C₂' = (-C₂' 1 2 / μ) • (Hᵀ * C₁ * H) := by
    rw [hcong, smul_smul, div_mul_cancel₀ _ hμ, ← hC₂'eq]
  have hHdet : H.det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  have hHHinv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H (isUnit_iff_ne_zero.mpr hHdet)
  have hHinvT : (H⁻¹)ᵀ * Hᵀ = 1 := by rw [← Matrix.transpose_mul, hHHinv, Matrix.transpose_one]
  have hC₂eq : C₂ = (-C₂' 1 2 / μ) • C₁ := by
    calc C₂ = (H⁻¹)ᵀ * C₂' * H⁻¹ := by
          simp only [C₂']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHinvT, Matrix.one_mul,
            Matrix.mul_assoc, hHHinv, Matrix.mul_one]
      _ = (-C₂' 1 2 / μ) • ((H⁻¹)ᵀ * (Hᵀ * C₁ * H) * H⁻¹) := by
          conv_lhs => rw [hC₂'C₁']
          simp only [Matrix.mul_smul, Matrix.smul_mul]
      _ = (-C₂' 1 2 / μ) • C₁ := by
          rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hHinvT, Matrix.one_mul, Matrix.mul_assoc,
            hHHinv, Matrix.mul_one]
  exact hnot (-C₂' 1 2 / μ) hC₂eq

/-- Two distinct symmetric conics (with $C_1$ nonsingular and $(2 : K) \neq 0$) intersect in at most
$4$ projective points. -/
theorem exists_finset_projectiveConicSet_inter_card_le_four (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    {C₂ : Matrix (Fin 3) (Fin 3) K} (hC₂sym : C₂.IsSymm) (hnot : ∀ α : K, C₂ ≠ α • C₁)
    {p₁ p₂ p₃ : Fin 3 → K} (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) (hp₃ : p₃ ≠ 0)
    (h₁ : EuclideanGeometry.IsOnConic C₁ p₁) (h₂ : EuclideanGeometry.IsOnConic C₁ p₂)
    (h₃ : EuclideanGeometry.IsOnConic C₁ p₃)
    (h₁₂ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₂ hp₂)
    (h₁₃ : Projectivization.mk K p₁ hp₁ ≠ Projectivization.mk K p₃ hp₃)
    (h₂₃ : Projectivization.mk K p₂ hp₂ ≠ Projectivization.mk K p₃ hp₃) :
    ∃ S : Finset (ℙ K (Fin 3 → K)), S.card ≤ 4 ∧
      (S : Set (ℙ K (Fin 3 → K))) = ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂ := by
  classical
  set H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  have hH : H.det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  set P := canonicalQuarticPoly (Hᵀ * C₂ * H)
  have hPne : P ≠ 0 := canonicalQuarticPoly_ne_zero_of_not_smul h2 hC₁sym hC₁det hC₂sym hnot
    hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
  let S₀ : Finset (ℙ K (Fin 3 → K)) := P.roots.toFinset.image fun x' ↦
    Projectivization.mk K (canonicalIntersectionPoint H x')
      (canonicalIntersectionPoint_ne_zero hH x')
  have hS₀_card : S₀.card ≤ P.natDegree :=
    Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P))
  by_cases hp1_on : EuclideanGeometry.IsOnConic C₂ p₁
  · have hdeg3 : P.natDegree ≤ 3 := by
      have hlt := (canonicalQuarticPoly_natDegree_lt_four_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃
        h₁ h₂ h₃ h₁₂ h₁₃ h₂₃).mpr hp1_on
      change P.natDegree < 4 at hlt; omega
    refine ⟨insert (Projectivization.mk K p₁ hp₁) S₀, (Finset.card_insert_le _ _).trans (by omega),
      ?_⟩
    ext q
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image,
      Multiset.mem_toFinset, mem_roots', ne_eq, hPne, not_false_eq_true, IsRoot.def, true_and, S₀]
    rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃]
    exact ⟨fun h ↦ h.elim (fun hr ↦ Or.inr ⟨hp1_on, hr⟩)
        (fun ⟨x', hev, hr⟩ ↦ Or.inl ⟨x', hev, hr.symm⟩),
      fun h ↦ h.elim (fun ⟨x', hev, hr⟩ ↦ Or.inr ⟨x', hev, hr.symm⟩) (fun ⟨_, hr⟩ ↦ Or.inl hr)⟩
  · refine ⟨S₀, hS₀_card.trans (natDegree_canonicalQuarticPoly_le _), ?_⟩
    ext q
    simp only [Finset.mem_coe, Finset.mem_image, Multiset.mem_toFinset, mem_roots', ne_eq, hPne,
      not_false_eq_true, IsRoot.def, true_and, S₀]
    rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃]
    exact ⟨fun ⟨x', hev, hr⟩ ↦ Or.inl ⟨x', hev, hr.symm⟩,
      fun h ↦ h.elim (fun ⟨x', hev, hr⟩ ↦ ⟨x', hev, hr.symm⟩) (fun ⟨hon, _⟩ ↦ absurd hon hp1_on)⟩

/-- **Projective Bézout nonemptiness**: over any algebraically closed field with $(2 : K) \neq 0$,
every nonsingular symmetric conic $C_1$ intersects every conic $C_2$ in $\mathbb{P}_K(K^3)$. -/
theorem nonempty_projectiveConicSet_inter_of_isAlgClosed [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    {C₁ : Matrix (Fin 3) (Fin 3) K} (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0)
    (C₂ : Matrix (Fin 3) (Fin 3) K) :
    (ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂).Nonempty := by
  obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁, h₂, h₃, h₁₂, h₁₃, h₂₃⟩ :=
    exists_three_points_on_conic_of_isAlgClosed h2 hC₁sym hC₁det
  set H := canonicalParabolaFrame C₁ p₁ p₂ p₃
  set P := canonicalQuarticPoly (Hᵀ * C₂ * H)
  by_cases hp1_on : EuclideanGeometry.IsOnConic C₂ p₁
  · refine ⟨Projectivization.mk K p₁ hp₁, ?_⟩
    rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃]
    exact Or.inr ⟨hp1_on, rfl⟩
  · have hdeg : P.natDegree = 4 := natDegree_canonicalQuarticPoly_eq_four fun hc0 ↦ hp1_on
      ((conicCoeffC_canonical_eq_zero_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
        h₁₂ h₁₃ h₂₃).mp hc0)
    have hdeg_ne : P.degree ≠ 0 := fun h0 ↦ by
      have hnat : P.natDegree = 0 := by rw [natDegree, h0]; rfl
      omega
    obtain ⟨x', hx'⟩ := IsAlgClosed.exists_root P hdeg_ne
    have hH : H.det ≠ 0 :=
      canonicalParabolaFrame_det_ne_zero h2 hC₁sym hC₁det hp₁ hp₂ hp₃ h₁ h₂ h₃ h₁₂ h₁₃ h₂₃
    refine ⟨Projectivization.mk K (canonicalIntersectionPoint H x')
        (canonicalIntersectionPoint_ne_zero hH x'), ?_⟩
    rw [mem_projectiveConicSet_inter_canonical_iff h2 hC₁sym hC₁det C₂ hp₁ hp₂ hp₃ h₁ h₂ h₃
      h₁₂ h₁₃ h₂₃]
    exact Or.inl ⟨x', hx', rfl⟩

/-- Complex specialization: in $\mathbb{P}_{\mathbb{C}}(\mathbb{C}^3)$, every nonsingular
symmetric conic intersects every conic. -/
theorem nonempty_projectiveConicSet_inter_complex {C₁ : Matrix (Fin 3) (Fin 3) ℂ}
    (hC₁sym : C₁.IsSymm) (hC₁det : C₁.det ≠ 0) (C₂ : Matrix (Fin 3) (Fin 3) ℂ) :
    (ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂).Nonempty :=
  nonempty_projectiveConicSet_inter_of_isAlgClosed (by norm_num) hC₁sym hC₁det C₂

end FieldErratum

end DegreeReductionAndErratum

/-! ### Compiled Witnesses and Section 3.1 Erratum Counterexample -/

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

/-- Compiled counterexample showing that when $C_1 = x^2 + y^2 - 6 x - 6 y + 5$ and
$C_2 = 9 x^2 - 2 y^2 + 2$, we have $p_2 \in C_1 \cap C_2$ and $p_0 \in C_2$ ($a_2' = 0$), yet
`canonicalQuarticPoly (Hᵀ * C₂ * H)` still has degree `4` and $p_2$ is recovered at the affine
root $x' = 0$. -/
theorem erratum_sec31_p0_and_p2_on_C2_degree_four :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 (-6) (-6) 5
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 9 0 (-2) 0 0 2
    let p₁ : Fin 3 → ℚ := canonicalPoint1 1 (-6) 4
    let p₂ : Fin 3 → ℚ := canonicalPoint2 1 (-6) 4
    let p₃ : Fin 3 → ℚ := canonicalPoint3 1 (-6) 4
    let p₀ : Fin 3 → ℚ := canonicalPole C₁ p₁ p₂
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ C₂.IsSymm ∧ C₂.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ p₂ ∧ EuclideanGeometry.IsOnConic C₂ p₂ ∧
      ¬ EuclideanGeometry.IsOnConic C₁ p₀ ∧ EuclideanGeometry.IsOnConic C₂ p₀ ∧
      (canonicalQuarticPoly (Hᵀ * C₂ * H)).natDegree = 4 ∧
      (canonicalQuarticPoly (Hᵀ * C₂ * H)).eval 0 = 0 ∧
      ∃ h0 : canonicalIntersectionPoint H 0 ≠ 0,
        Projectivization.mk ℚ (canonicalIntersectionPoint H 0) h0 =
          Projectivization.mk ℚ p₂ (canonicalPoint2_ne_zero _ _ _) := by
  intro C₁ C₂ p₁ p₂ p₃ p₀ H
  obtain ⟨h2, hsym₁, hdet₁, hon₁, hon₂, hon₃, h₁₂, h₁₃, h₂₃⟩ := witness_circle_setup
  have hsym₂ : C₂.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hdet₂ : C₂.det ≠ 0 := by dsimp only [C₂]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hp₁ : p₁ ≠ 0 := canonicalPoint1_ne_zero _ _ _
  have hp₂ : p₂ ≠ 0 := canonicalPoint2_ne_zero _ _ _
  have hp₃ : p₃ ≠ 0 := canonicalPoint3_ne_zero _ _ _
  have hp2_C₂ : EuclideanGeometry.IsOnConic C₂ p₂ := by
    dsimp only [C₂, p₂]
    rw [canonicalPoint2_def, show ((-(-6 : ℚ) - 4) / (2 * 1)) = 1 by norm_num,
      isOnConic_conicMatrix_affine_iff h2, conicQuadratic_def]; norm_num
  have hp1_not_C₂ : ¬ EuclideanGeometry.IsOnConic C₂ p₁ := by
    dsimp only [C₂, p₁]
    rw [canonicalPoint1_def, show ((-(-6 : ℚ) + 4) / (2 * 1)) = 5 by norm_num,
      isOnConic_conicMatrix_affine_iff h2, conicQuadratic_def]; norm_num
  have hp0_not_C₁ : ¬ EuclideanGeometry.IsOnConic C₁ p₀ :=
    not_isOnConic_canonicalPole hsym₁ hdet₁ hp₁ hp₂ hon₁ hon₂ h₁₂
  have hp0_C₂ : EuclideanGeometry.IsOnConic C₂ p₀ := by
    dsimp only [p₀, C₁, C₂, p₁, p₂]
    simp only [canonicalPole_def, polarLine_def, conicMatrix_def, canonicalPoint1_def,
      canonicalPoint2_def, EuclideanGeometry.isOnConic_iff, cross_apply, mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val]; norm_num
  have hdeg4 : (canonicalQuarticPoly (Hᵀ * C₂ * H)).natDegree = 4 := by
    refine natDegree_canonicalQuarticPoly_eq_four ?_
    dsimp only [H, C₁]
    rw [ne_eq, conicCoeffC_canonical_eq_zero_iff h2 hsym₁ hdet₁ C₂ hp₁ hp₂ hp₃ hon₁ hon₂ hon₃
      h₁₂ h₁₃ h₂₃]
    exact hp1_not_C₂
  have hev0 : (canonicalQuarticPoly (Hᵀ * C₂ * H)).eval 0 = 0 := by
    dsimp only [H, C₁]
    exact (canonicalQuarticPoly_eval_zero_iff h2 hsym₁ hdet₁ C₂ hp₁ hp₂ hp₃ hon₁ hon₂ hon₃
      h₁₂ h₁₃ h₂₃).mpr hp2_C₂
  have hH := canonicalParabolaFrame_det_ne_zero h2 hsym₁ hdet₁ hp₁ hp₂ hp₃ hon₁ hon₂ hon₃
    h₁₂ h₁₃ h₂₃
  refine ⟨hsym₁, hdet₁, hsym₂, hdet₂, hon₂, hp2_C₂, hp0_not_C₁, hp0_C₂, hdeg4, hev0,
    canonicalIntersectionPoint_ne_zero hH 0, ?_⟩
  exact canonicalIntersectionPoint_zero_mk_eq h2 hsym₁ hdet₁ hp₁ hp₂ hp₃ hon₁ hon₂ hon₃
    h₁₂ h₁₃ h₂₃

/-- Positive degree-reduction witness over $\mathbb{Q}$ when $p_1 \in C_2$. -/
theorem canonical_degree_lt_four_witness_rat :
    let C₁ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 (-6) (-6) 5
    let C₂ : Matrix (Fin 3) (Fin 3) ℚ := conicMatrix 1 0 1 0 (-6) 5
    let p₁ : Fin 3 → ℚ := canonicalPoint1 1 (-6) 4
    let p₂ : Fin 3 → ℚ := canonicalPoint2 1 (-6) 4
    let p₃ : Fin 3 → ℚ := canonicalPoint3 1 (-6) 4
    let H := canonicalParabolaFrame C₁ p₁ p₂ p₃
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ C₂.IsSymm ∧ C₂.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁ p₁ ∧ EuclideanGeometry.IsOnConic C₂ p₁ ∧
      (canonicalQuarticPoly (Hᵀ * C₂ * H)).natDegree < 4 := by
  intro C₁ C₂ p₁ p₂ p₃ H
  obtain ⟨h2, hsym₁, hdet₁, hon₁, hon₂, hon₃, h₁₂, h₁₃, h₂₃⟩ := witness_circle_setup
  have hsym₂ : C₂.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hdet₂ : C₂.det ≠ 0 := by dsimp only [C₂]; rw [conicMatrix_def, det_fin_three]; norm_num
  have hp1_C₂ : EuclideanGeometry.IsOnConic C₂ p₁ :=
    isOnConic_canonicalPoint1 h2 1 0 (by norm_num) 0 (-6) 5 4 (by norm_num)
  have hdeg : (canonicalQuarticPoly (Hᵀ * C₂ * H)).natDegree < 4 := by
    dsimp only [H, C₁]
    rw [canonicalQuarticPoly_natDegree_lt_four_iff h2 hsym₁ hdet₁ C₂
      (canonicalPoint1_ne_zero _ _ _) (canonicalPoint2_ne_zero _ _ _)
      (canonicalPoint3_ne_zero _ _ _) hon₁ hon₂ hon₃ h₁₂ h₁₃ h₂₃]
    exact hp1_C₂
  exact ⟨hsym₁, hdet₁, hsym₂, hdet₂, hon₁, hp1_C₂, hdeg⟩

/-- Complex witness on $x y + x + y - 1 = 0$ with $a_1 = c_1 = 0$. -/
theorem complex_nonempty_inter_degenerate_coeffs_witness :
    let C₁ : Matrix (Fin 3) (Fin 3) ℂ := conicMatrix 0 1 0 1 1 (-1)
    let C₂ : Matrix (Fin 3) (Fin 3) ℂ := conicMatrix 1 0 1 0 0 (-1)
    C₁.IsSymm ∧ C₁.det ≠ 0 ∧ (ProjectiveConicSet C₁ ∩ ProjectiveConicSet C₂).Nonempty := by
  intro C₁ C₂
  have hsym : C₁.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
  have hdet : C₁.det ≠ 0 := by dsimp only [C₁]; rw [conicMatrix_def, det_fin_three]; norm_num
  exact ⟨hsym, hdet, nonempty_projectiveConicSet_inter_complex hsym hdet C₂⟩

end Witnesses

end Papers.arxiv_2403_08953
