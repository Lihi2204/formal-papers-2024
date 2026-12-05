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

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2403_08953.QuarticFormula
public import Papers.arxiv_2403_08953.SingleTangencyFallback

/-!
# Numerical Examples: Four Real Intersections and Single Tangency

Formalization of Section 4 of Mancini and Christian, *On the Intersection of Two Conics*,
`arXiv:2403.08953`, under standard Lean axioms:

1. **Section 4.1 (`lines 370--601`, four distinct real intersections)**:
   - Polymorphic conic matrices `ex1C1`, `ex1C2`, symmetry, exact
     nonzero determinants (`-6718464` and `-1600`), distinctness up to scaling, and the
     generalized matrix `C₂⁻¹ C₁` together with its normalized form over $\mathbb{Q}$ (line 487).
   - Complex canonical parabola points `ex1P1`, `ex1P2`, `ex1P3`, normalized pole `ex1P0`
     (lines 392--415), `NoThreeCollinear4`, canonical congruence, degree-$4$ canonical quartic,
     and full complex `ferrariRoots` characterization.
   - Real resultant polynomial `ex1ResX` and rational elimination `ex1YOfX`, intermediate-value
     construction of all four real intersection points matching the four-decimal coordinates
     `(3.7641, 3.4209)`, `(3.8515, 6.2106)`, `(6.2804, 0.8705)`, `(9.2839, 0.5803)`,
     characteristic cubic `ex1CharPoly` of `C₂⁻¹ C₁`, three distinct IVT eigenvalues giving a
     common self-polar triangle, and uniqueness agreement with the quadrangle diagonal triangle.
2. **Section 4.2 (`lines 602--685`, two touching conics)**:
   - Compiled counterexample `erratum_sec42_matrix_entry_672` to the printed matrix
     `sec42PrintedC1` (line 607) having asymmetric entry `(1, 0) = 672` and failing incidence at
     `[\sqrt{2}, -\sqrt{2}, 1]^\top`.
   - Corrected symmetric conic matrices `sec42C1`, `sec42C2` (`det = -1638400, -810000`),
     tangency at `sec42P1`, exact canonical pole `sec42P0`, homography scalars, canonical frame
     `sec42H`, and exact congruences `sec42Hᵀ * sec42C1 * sec42H`, `sec42Hᵀ * sec42C2 * sec42H`
     (with `(2, 2)` entry `2520 + 200\sqrt{5} \approx 2967.2`).
   - Exact real intersection `{[sec42P1]}`, real non-existence of a common self-polar triangle,
     complex lift via `Matrix.map · ((↑) : ℝ → ℂ)` yielding the two complex-conjugate roots
     `1/2 ± i \sqrt{15(3 + \sqrt{5})} / 24`, and complex non-existence of a common self-polar
     triangle.

## Main declarations

* Section 4.1 matrices and complex canonical method: `ex1C1`, `ex1C2`, `ex1GenMat`,
  `ex1GenMatNorm`, `ex1P1`, `ex1P2`, `ex1P3`, `ex1P0`, `ex1_complex_inter_iff_ferrariRoots`.
* Section 4.1 real resultant and self-polar comparison: `ex1ResX`, `ex1YOfX`,
  `ex1_exists_four_real_roots`, `ex1_four_real_intersections`, `ex1CharPoly`,
  `ex1_eigenvector_common_selfPolar`, `ex1_diagonalTriangle_matches_eigenvectors`.
* Section 4.2 touching conics and erratum: `sec42PrintedC1`, `erratum_sec42_matrix_entry_672`,
  `sec42C1`, `sec42C2`, `sec42P1`, `sec42P2`, `sec42P3`, `sec42P0`, `sec42H`,
  `canonicalParabolaFrame_sec42_eq`, `sec42_congruence_C1`, `sec42_congruence_C2`,
  `sec42_real_inter_eq`, `sec42_real_no_common_selfPolar`, `sec42ComplexPlusRoot`,
  `sec42ComplexMinusRoot`, `sec42_complex_inter_eq`, `sec42_complex_no_common_selfPolar`.

## Source correspondence

Corresponds to `template.tex`, Section 4.1 (lines 370--601) and Section 4.2 (lines 602--685).

## Formalization Notes

Statement discrepancy in `arXiv:2403.08953v1`, Section 4.2 (line 607): the printed matrix for
$\mathbf{C}_1$ has $(1, 0)$ entry `672` instead of `72` (an apparent typographical insertion of
`6` before `72`), violating conic matrix symmetry and failing incidence of the stated tangency
point $\mathbf{p}_1 = [\sqrt{2}, -\sqrt{2}, 1]^\top$ (`erratum_sec42_matrix_entry_672`).
Replacing `672` with `72` (`sec42C1`) restores symmetry and matches every subsequent matrix and
point in lines 626--685 (`\det \mathbf{C}_1 = -1638400`, `\det \mathbf{C}_2 = -810000`).
-/

@[expose] public section

open Matrix Polynomial
open scoped Matrix LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_08953

/-! ### Private Algebraic, IVT, and Real-to-Complex Lifting Helpers -/

section PrivateHelpers

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]; push_cast
    rw [show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring, Complex.exp_log hz]

private lemma complex_sqrt_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (r : ℂ) = (Real.sqrt r : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.ofReal_im, le_refl, ite_true, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, abs_of_nonneg hr]
  rw [show (r + r) / 2 = r by ring, show (r - r) / 2 = 0 by ring, Real.sqrt_zero]; simp

private lemma complex_sqrt_neg_real_sq {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (-((r : ℂ) ^ 2)) = (r : ℂ) * Complex.I := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.sqrt_eq_real_add_ite]
  simp only [Complex.ofReal_im, le_refl, ite_true, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg r)]
  rw [show (r ^ 2 + -(r ^ 2)) / 2 = 0 by ring, show (r ^ 2 - -(r ^ 2)) / 2 = r ^ 2 by ring,
    Real.sqrt_zero, Real.sqrt_sq hr]; simp

private lemma exists_root_Ioo_of_pos_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  obtain ⟨x, hxIcc, hx⟩ := intermediate_value_Icc' hab.le p.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hxIcc.2 (fun h ↦ by subst h; linarith)⟩, hx⟩

private lemma exists_root_Ioo_of_neg_pos {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) : ∃ x ∈ Set.Ioo a b, p.eval x = 0 := by
  obtain ⟨x, hxIcc, hx⟩ := intermediate_value_Icc hab.le p.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨x, ⟨lt_of_le_of_ne hxIcc.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hxIcc.2 (fun h ↦ by subst h; linarith)⟩, hx⟩

private lemma det_ne_zero_of_eigenvectors_distinct {K : Type*} [Field K]
    {M : Matrix (Fin 3) (Fin 3) K} {v₀ v₁ v₂ : Fin 3 → K} (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) {μ₀ μ₁ μ₂ : K} (h01 : μ₀ ≠ μ₁) (h02 : μ₀ ≠ μ₂) (h12 : μ₁ ≠ μ₂)
    (he0 : M.mulVec v₀ = μ₀ • v₀) (he1 : M.mulVec v₁ = μ₁ • v₁) (he2 : M.mulVec v₂ = μ₂ • v₂) :
    Matrix.det ![v₀, v₁, v₂] ≠ 0 := by
  intro hdet
  change (Matrix.of ![v₀, v₁, v₂]).det = 0 at hdet
  have hTdet : (Matrix.of ![v₀, v₁, v₂])ᵀ.det = 0 := by rw [Matrix.det_transpose, hdet]
  obtain ⟨c, hc0, hcmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hTdet
  have hlin : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
    rw [← mulVec_transpose_of_cols v₀ v₁ v₂ (c 0) (c 1) (c 2),
      show ![c 0, c 1, c 2] = c by ext i; fin_cases i <;> rfl]
    exact hcmul
  have hM1 : (c 0 * μ₀) • v₀ + (c 1 * μ₁) • v₁ + (c 2 * μ₂) • v₂ = 0 := by
    have h := congrArg M.mulVec hlin
    simp only [mulVec_add, mulVec_smul, he0, he1, he2, smul_smul, mulVec_zero] at h; exact h
  have hsub1 : (c 0 * (μ₀ - μ₂)) • v₀ + (c 1 * (μ₁ - μ₂)) • v₁ = 0 := by
    have h : ((c 0 * μ₀) • v₀ + (c 1 * μ₁) • v₁ + (c 2 * μ₂) • v₂) -
        μ₂ • (c 0 • v₀ + c 1 • v₁ + c 2 • v₂) = 0 := by rw [hM1, hlin, smul_zero, sub_zero]
    ext i; have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hM2 : (c 0 * (μ₀ - μ₂) * μ₀) • v₀ + (c 1 * (μ₁ - μ₂) * μ₁) • v₁ = 0 := by
    have h := congrArg M.mulVec hsub1
    simp only [mulVec_add, mulVec_smul, he0, he1, smul_smul, mulVec_zero] at h; exact h
  have hsub2 : (c 0 * (μ₀ - μ₂) * (μ₀ - μ₁)) • v₀ = 0 := by
    have h : ((c 0 * (μ₀ - μ₂) * μ₀) • v₀ + (c 1 * (μ₁ - μ₂) * μ₁) • v₁) -
        μ₁ • ((c 0 * (μ₀ - μ₂)) • v₀ + (c 1 * (μ₁ - μ₂)) • v₁) = 0 := by
      rw [hM2, hsub1, smul_zero, sub_zero]
    ext i; have hi := congrFun h i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi ⊢
    linear_combination hi
  have hc₀ : c 0 = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hsub2).resolve_right hv₀)).resolve_right
      (sub_ne_zero.mpr h01))).resolve_right (sub_ne_zero.mpr h02)
  have hc₁ : c 1 = 0 := by
    rw [hc₀, zero_mul, zero_smul, zero_add] at hsub1
    exact (mul_eq_zero.mp ((smul_eq_zero.mp hsub1).resolve_right hv₁)).resolve_right
      (sub_ne_zero.mpr h12)
  have hc₂ : c 2 = 0 := by
    rw [hc₀, hc₁, zero_smul, zero_smul, zero_add, zero_add] at hlin
    exact (smul_eq_zero.mp hlin).resolve_right hv₂
  exact hc0 (by ext i; fin_cases i <;> assumption)

private lemma sqrt10_eq : Real.sqrt 10 = Real.sqrt 2 * Real.sqrt 5 := by
  rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.sqrt_mul (by norm_num)]

private lemma vec_ofReal_ne_zero {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    (fun i ↦ (v i : ℂ)) ≠ 0 := fun h ↦ hv (funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h i))

private lemma vec_ofReal_cross (u v : Fin 3 → ℝ) :
    (fun i ↦ (u i : ℂ)) ⨯₃ (fun i ↦ (v i : ℂ)) = fun i ↦ ((u ⨯₃ v) i : ℂ) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma vec_ofReal_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    (M.map ((↑) : ℝ → ℂ)).mulVec (fun i ↦ (v i : ℂ)) = fun i ↦ (M.mulVec v i : ℂ) := by
  ext i; simp [mulVec, dotProduct, Fin.sum_univ_three]

private lemma isOnConic_map_ofReal_iff (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    EuclideanGeometry.IsOnConic (M.map ((↑) : ℝ → ℂ)) (fun i ↦ (v i : ℂ)) ↔
      EuclideanGeometry.IsOnConic M v := by
  rw [EuclideanGeometry.isOnConic_iff, EuclideanGeometry.isOnConic_iff, vec_ofReal_mulVec]
  have hd : dotProduct (fun i ↦ (v i : ℂ)) (fun i ↦ (M.mulVec v i : ℂ)) =
      ((dotProduct v (M.mulVec v) : ℝ) : ℂ) := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd, Complex.ofReal_eq_zero]

private lemma polarLine_map_ofReal (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    polarLine (M.map ((↑) : ℝ → ℂ)) (fun i ↦ (v i : ℂ)) =
      fun i ↦ ((polarLine M v i : ℝ) : ℂ) := by
  rw [polarLine_def, vec_ofReal_mulVec]; conv_rhs => rw [polarLine_def]

private lemma matrix_map_ofReal_isSymm {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M.IsSymm) :
    (M.map ((↑) : ℝ → ℂ)).IsSymm := by ext i j; simp [hM.apply i j]

private lemma matrix_map_ofReal_det (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (M.map ((↑) : ℝ → ℂ)).det = (M.det : ℂ) := by rw [det_fin_three, det_fin_three]; simp

private lemma matrix_map_ofReal_conj (A M : Matrix (Fin 3) (Fin 3) ℝ) :
    (A.map ((↑) : ℝ → ℂ))ᵀ * (M.map ((↑) : ℝ → ℂ)) * (A.map ((↑) : ℝ → ℂ)) =
      (Aᵀ * M * A).map ((↑) : ℝ → ℂ) := by
  ext i j; simp [Matrix.mul_apply, Fin.sum_univ_three]

private lemma canonicalParabolaFrame_map_ofReal (C₁ : Matrix (Fin 3) (Fin 3) ℝ)
    (p₁ p₂ p₃ : Fin 3 → ℝ) (hdet : Matrix.det ![canonicalPole C₁ p₁ p₂, p₁, p₂] ≠ 0) :
    canonicalParabolaFrame (C₁.map ((↑) : ℝ → ℂ)) (fun i ↦ (p₁ i : ℂ)) (fun i ↦ (p₂ i : ℂ))
        (fun i ↦ (p₃ i : ℂ)) =
      (canonicalParabolaFrame C₁ p₁ p₂ p₃).map ((↑) : ℝ → ℂ) := by
  set p₀ := canonicalPole C₁ p₁ p₂
  set p₀C : Fin 3 → ℂ := fun i ↦ (p₀ i : ℂ)
  have hpole : canonicalPole (C₁.map ((↑) : ℝ → ℂ)) (fun i ↦ (p₁ i : ℂ)) (fun i ↦ (p₂ i : ℂ)) =
      p₀C := by
    rw [canonicalPole_def, polarLine_map_ofReal, polarLine_map_ofReal, vec_ofReal_cross]
    rfl
  have hdetC : Matrix.det ![p₀C, fun i ↦ (p₁ i : ℂ), fun i ↦ (p₂ i : ℂ)] ≠ 0 := by
    rw [det_vec3] at hdet; rw [det_vec3]
    have heq : (p₀C 0 * ((p₁ 1 : ℂ) * p₂ 2 - p₁ 2 * p₂ 1) -
        p₀C 1 * ((p₁ 0 : ℂ) * p₂ 2 - p₁ 2 * p₂ 0) +
        p₀C 2 * ((p₁ 0 : ℂ) * p₂ 1 - p₁ 1 * p₂ 0)) =
        ((p₀ 0 * (p₁ 1 * p₂ 2 - p₁ 2 * p₂ 1) - p₀ 1 * (p₁ 0 * p₂ 2 - p₁ 2 * p₂ 0) +
          p₀ 2 * (p₁ 0 * p₂ 1 - p₁ 1 * p₂ 0) : ℝ) : ℂ) := by simp [p₀C]
    rw [heq]; exact Complex.ofReal_ne_zero.mpr hdet
  have hlam : homographyScalars p₀C (fun i ↦ (p₁ i : ℂ)) (fun i ↦ (p₂ i : ℂ))
      (fun i ↦ (p₃ i : ℂ)) =
        fun i ↦ ((homographyScalars (K := ℝ) p₀ p₁ p₂ p₃ i : ℝ) : ℂ) := by
    refine (eq_homographyScalars_of_mulVec_eq hdetC ?_).symm
    let lamR := homographyScalars (K := ℝ) p₀ p₁ p₂ p₃
    have hvec : (fun i ↦ (lamR i : ℂ)) = ![(lamR 0 : ℂ), (lamR 1 : ℂ), (lamR 2 : ℂ)] := by
      ext i; fin_cases i <;> rfl
    rw [hvec, mulVec_transpose_of_cols]
    have hmul := homographyScalars_linearCombination hdet p₃
    ext i; have hi := congrFun hmul i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, p₀C, lamR] at hi ⊢
    exact_mod_cast congrArg ((↑) : ℝ → ℂ) hi
  rw [canonicalParabolaFrame_def, frameHomography_def, hpole, hlam]
  conv_rhs => rw [canonicalParabolaFrame_def, frameHomography_def]
  ext i j; fin_cases j <;> simp [p₀C, p₀]

end PrivateHelpers

/-! ### Section 4.1: Conics, Generalized Matrix, and Complex Canonical Method -/

section Section41MatricesAndComplex

section FieldMatrices
variable {K : Type*} [Field K]

/-- First conic matrix from the four-real-intersection numerical example. -/
def ex1C1 : Matrix (Fin 3) (Fin 3) K := conicMatrix (65 : K) 8 80 (-1076) (-784) 4772
/-- Explicit unfolding of `ex1C1`. -/
theorem ex1C1_def :
    (ex1C1 : Matrix (Fin 3) (Fin 3) K) = conicMatrix (65 : K) 8 80 (-1076) (-784) 4772 := rfl
/-- Second conic matrix from the four-real-intersection numerical example. -/
def ex1C2 : Matrix (Fin 3) (Fin 3) K := conicMatrix (11 : K) 18 11 (-186) (-174) 779
/-- Explicit unfolding of `ex1C2`. -/
theorem ex1C2_def :
    (ex1C2 : Matrix (Fin 3) (Fin 3) K) = conicMatrix (11 : K) 18 11 (-186) (-174) 779 := rfl
/-- `ex1C1` is symmetric over any field. -/
theorem ex1C1_isSymm : (ex1C1 : Matrix (Fin 3) (Fin 3) K).IsSymm := conicMatrix_isSymm _ _ _ _ _ _
/-- `ex1C2` is symmetric over any field. -/
theorem ex1C2_isSymm : (ex1C2 : Matrix (Fin 3) (Fin 3) K).IsSymm := conicMatrix_isSymm _ _ _ _ _ _

/-- Exact determinant `-6718464` of `ex1C1` when `2 ≠ 0`. -/
theorem ex1C1_det (h2 : (2 : K) ≠ 0) : (ex1C1 : Matrix (Fin 3) (Fin 3) K).det = -6718464 := by
  rw [ex1C1_def, conicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; field_simp; ring

/-- Exact determinant `-1600` of `ex1C2` when `2 ≠ 0`. -/
theorem ex1C2_det (h2 : (2 : K) ≠ 0) : (ex1C2 : Matrix (Fin 3) (Fin 3) K).det = -1600 := by
  rw [ex1C2_def, conicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; field_simp; ring

/-- `ex1C1` is nonsingular over any characteristic-zero field. -/
theorem ex1C1_det_ne_zero [CharZero K] : (ex1C1 : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by
  rw [ex1C1_det (by norm_num)]; norm_num

/-- `ex1C2` is nonsingular over any characteristic-zero field. -/
theorem ex1C2_det_ne_zero [CharZero K] : (ex1C2 : Matrix (Fin 3) (Fin 3) K).det ≠ 0 := by
  rw [ex1C2_det (by norm_num)]; norm_num

/-- `ex1C1` is not a scalar multiple of `ex1C2` when `15 ≠ 0`. -/
theorem ex1C1_ne_smul_ex1C2 (h15 : (15 : K) ≠ 0) (α : K) :
    (ex1C1 : Matrix (Fin 3) (Fin 3) K) ≠ α • ex1C2 := by
  intro h
  have h00 : (65 : K) = α * 11 := by
    simpa [ex1C1_def, ex1C2_def, conicMatrix_def] using congrFun (congrFun h 0) 0
  have h11 : (80 : K) = α * 11 := by
    simpa [ex1C1_def, ex1C2_def, conicMatrix_def] using congrFun (congrFun h 1) 1
  exact h15 (by linear_combination h11 - h00)

/-- `ex1C2` is not a scalar multiple of `ex1C1` in characteristic zero. -/
theorem ex1C2_ne_smul_ex1C1 [CharZero K] (α : K) :
    (ex1C2 : Matrix (Fin 3) (Fin 3) K) ≠ α • ex1C1 := by
  intro h
  have h00 : (11 : K) = α * 65 := by
    simpa [ex1C1_def, ex1C2_def, conicMatrix_def] using congrFun (congrFun h 0) 0
  have h11 : (11 : K) = α * 80 := by
    simpa [ex1C1_def, ex1C2_def, conicMatrix_def] using congrFun (congrFun h 1) 1
  have hα : α = 0 := (mul_eq_zero.mp (by linear_combination h00 - h11 : 15 * α = 0)).resolve_left
    (by norm_num)
  rw [hα, zero_mul] at h00; norm_num at h00

/-- Exact generalized matrix `ex1C2⁻¹ * ex1C1`. -/
def ex1GenMat : Matrix (Fin 3) (Fin 3) K :=
  Matrix.of ![![299 / 8, 23 / 10, -2299 / 20], ![-133 / 40, 307 / 10, -287 / 20],
    ![17 / 5, 16 / 5, -46 / 5]]

/-- Explicit unfolding of `ex1GenMat`. -/
theorem ex1GenMat_def : (ex1GenMat : Matrix (Fin 3) (Fin 3) K) = Matrix.of
    ![![299 / 8, 23 / 10, -2299 / 20], ![-133 / 40, 307 / 10, -287 / 20],
      ![17 / 5, 16 / 5, -46 / 5]] := rfl

/-- Over any characteristic-zero field, `ex1C2⁻¹ * ex1C1` equals `ex1GenMat`. -/
theorem ex1C2_inv_mul_ex1C1_eq [CharZero K] :
    (ex1C2 : Matrix (Fin 3) (Fin 3) K)⁻¹ * ex1C1 = ex1GenMat := by
  have hmul : (ex1C2 : Matrix (Fin 3) (Fin 3) K) * ex1GenMat = ex1C1 := by
    rw [ex1C2_def, ex1C1_def, conicMatrix_def, conicMatrix_def, ex1GenMat_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;> ring
  rw [← hmul, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ex1C2_det_ne_zero), Matrix.one_mul]

end FieldMatrices

/-- Normalized rational generalized matrix `(-5 / 46) • (ex1C2⁻¹ * ex1C1)` with `(2, 2)` entry `1`.
-/
def ex1GenMatNorm : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of ![![-65 / 16, -1 / 4, 2299 / 184], ![133 / 368, -307 / 92, 287 / 184],
    ![-17 / 46, -8 / 23, 1]]

/-- Explicit unfolding of `ex1GenMatNorm`. -/
theorem ex1GenMatNorm_def : ex1GenMatNorm = Matrix.of ![![-65 / 16, -1 / 4, 2299 / 184],
    ![133 / 368, -307 / 92, 287 / 184], ![-17 / 46, -8 / 23, 1]] := rfl

/-- Over $\mathbb{Q}$, scaling `ex1C2⁻¹ * ex1C1` by `-5 / 46` yields `ex1GenMatNorm`. -/
theorem ex1GenMatNorm_eq :
    (-5 / 46 : ℚ) • ((ex1C2 : Matrix (Fin 3) (Fin 3) ℚ)⁻¹ * ex1C1) = ex1GenMatNorm := by
  rw [ex1C2_inv_mul_ex1C1_eq, ex1GenMat_def, ex1GenMatNorm_def]
  ext i j; fin_cases i <;> fin_cases j <;> norm_num

/-- Exact values and four-decimal bounds for `ex1GenMatNorm`. -/
theorem ex1GenMatNorm_bounds :
    ex1GenMatNorm 0 0 = -4.0625 ∧ ex1GenMatNorm 0 1 = -0.25 ∧ ex1GenMatNorm 2 2 = 1 ∧
      (12.4945 < ex1GenMatNorm 0 2 ∧ ex1GenMatNorm 0 2 < 12.4946) ∧
      (0.3614 < ex1GenMatNorm 1 0 ∧ ex1GenMatNorm 1 0 < 0.3615) ∧
      (-3.3370 < ex1GenMatNorm 1 1 ∧ ex1GenMatNorm 1 1 < -3.3369) ∧
      (1.5597 < ex1GenMatNorm 1 2 ∧ ex1GenMatNorm 1 2 < 1.5598) ∧
      (-0.3696 < ex1GenMatNorm 2 0 ∧ ex1GenMatNorm 2 0 < -0.3695) ∧
      (-0.3479 < ex1GenMatNorm 2 1 ∧ ex1GenMatNorm 2 1 < -0.3478) := by
  rw [ex1GenMatNorm_def]; norm_num

/-- First complex point on `ex1C1` along `x = 0`. -/
noncomputable def ex1P1 : Fin 3 → ℂ := ![0, 49 / 10 + (9 / 5) * Complex.sqrt 11 * Complex.I, 1]
/-- Explicit unfolding of `ex1P1`. -/
theorem ex1P1_def : ex1P1 = ![0, 49 / 10 + (9 / 5) * Complex.sqrt 11 * Complex.I, 1] := rfl
/-- Second complex point on `ex1C1` along `x = 0`. -/
noncomputable def ex1P2 : Fin 3 → ℂ := ![0, 49 / 10 - (9 / 5) * Complex.sqrt 11 * Complex.I, 1]
/-- Explicit unfolding of `ex1P2`. -/
theorem ex1P2_def : ex1P2 = ![0, 49 / 10 - (9 / 5) * Complex.sqrt 11 * Complex.I, 1] := rfl
/-- Third complex point on `ex1C1` along `y = 0`. -/
noncomputable def ex1P3 : Fin 3 → ℂ := ![538 / 65 + (144 / 65) * Complex.I, 0, 1]
/-- Explicit unfolding of `ex1P3`. -/
theorem ex1P3_def : ex1P3 = ![538 / 65 + (144 / 65) * Complex.I, 0, 1] := rfl
/-- Normalized pole `[11/2, 37/8, 1]` of `ex1P1` and `ex1P2` with respect to `ex1C1`. -/
noncomputable def ex1P0 : Fin 3 → ℂ := ![11 / 2, 37 / 8, 1]
/-- Explicit unfolding of `ex1P0`. -/
theorem ex1P0_def : ex1P0 = ![11 / 2, 37 / 8, 1] := rfl

/-- `ex1P1 ≠ 0`. -/
theorem ex1P1_ne_zero : ex1P1 ≠ 0 := fun h ↦ by simpa [ex1P1_def] using congrFun h 2
/-- `ex1P2 ≠ 0`. -/
theorem ex1P2_ne_zero : ex1P2 ≠ 0 := fun h ↦ by simpa [ex1P2_def] using congrFun h 2
/-- `ex1P3 ≠ 0`. -/
theorem ex1P3_ne_zero : ex1P3 ≠ 0 := fun h ↦ by simpa [ex1P3_def] using congrFun h 2
/-- `ex1P0 ≠ 0`. -/
theorem ex1P0_ne_zero : ex1P0 ≠ 0 := fun h ↦ by simpa [ex1P0_def] using congrFun h 2

/-- `ex1P1` lies on `ex1C1`. -/
theorem ex1P1_isOnConic : EuclideanGeometry.IsOnConic ex1C1 ex1P1 := by
  rw [ex1P1_def, ex1C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have hs := complex_sqrt_sq (11 : ℂ); have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hs, hi]; ring

/-- `ex1P2` lies on `ex1C1`. -/
theorem ex1P2_isOnConic : EuclideanGeometry.IsOnConic ex1C1 ex1P2 := by
  rw [ex1P2_def, ex1C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have hs := complex_sqrt_sq (11 : ℂ); have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hs, hi]; ring

/-- `ex1P3` lies on `ex1C1`. -/
theorem ex1P3_isOnConic : EuclideanGeometry.IsOnConic ex1C1 ex1P3 := by
  rw [ex1P3_def, ex1C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ring_nf; rw [hi]; ring

/-- `ex1P1` does not lie on `ex1C2`, ensuring the canonical quartic has full degree `4`. -/
theorem ex1P1_not_isOnConic_ex1C2 : ¬ EuclideanGeometry.IsOnConic ex1C2 ex1P1 := by
  intro h2
  have h1 := ex1P1_isOnConic
  rw [ex1P1_def, ex1C1_def, isOnConic_conicMatrix_affine_iff (by norm_num),
    conicQuadratic_def] at h1
  rw [ex1P1_def, ex1C2_def, isOnConic_conicMatrix_affine_iff (by norm_num),
    conicQuadratic_def] at h2
  set y : ℂ := 49 / 10 + (9 / 5) * Complex.sqrt 11 * Complex.I
  have hlin : -5296 * y + 9828 = 0 := by linear_combination 80 * h2 - 11 * h1
  have him : (-5296 * y + 9828).im = 0 := by rw [hlin]; simp
  have hyim : y = (((49 / 10 : ℝ) : ℂ)) + (((9 / 5 * Real.sqrt 11 : ℝ) : ℂ)) * Complex.I := by
    dsimp only [y]
    rw [show (11 : ℂ) = ((11 : ℝ) : ℂ) by norm_num,
      complex_sqrt_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 11)]
    push_cast; ring
  rw [hyim] at him
  simp only [Complex.add_im, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, add_zero, zero_add, neg_zero] at him
  have hsqrt : Real.sqrt 11 = 0 := by linarith
  have h11 : (11 : ℝ) = 0 := by rw [← Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 11), hsqrt]; ring
  norm_num at h11

/-- `ex1P1`, `ex1P2`, `ex1P3` are pairwise projectively distinct. -/
theorem ex1P_pairwise_ne :
    Projectivization.mk ℂ ex1P1 ex1P1_ne_zero ≠ Projectivization.mk ℂ ex1P2 ex1P2_ne_zero ∧
      Projectivization.mk ℂ ex1P1 ex1P1_ne_zero ≠ Projectivization.mk ℂ ex1P3 ex1P3_ne_zero ∧
      Projectivization.mk ℂ ex1P2 ex1P2_ne_zero ≠ Projectivization.mk ℂ ex1P3 ex1P3_ne_zero := by
  have hsq : Complex.sqrt 11 ≠ 0 := fun h ↦ by
    have hs := complex_sqrt_sq (11 : ℂ); rw [h, zero_pow (by decide)] at hs; norm_num at hs
  have hp3re : (538 / 65 + (144 / 65) * Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hr := congrArg Complex.re h; norm_num at hr
  refine ⟨(mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ ?_,
      (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ ?_,
      (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ ?_⟩
  · have h := congrFun h0 0
    simp only [ex1P1_def, ex1P2_def, cross_apply, Matrix.cons_val, mul_one, one_mul,
      Pi.zero_apply] at h
    exact Complex.I_ne_zero ((mul_eq_zero.mp (by linear_combination h :
      (18 / 5 : ℂ) * Complex.sqrt 11 * Complex.I = 0)).resolve_left (mul_ne_zero (by norm_num) hsq))
  · have h := congrFun h0 1
    simp only [ex1P1_def, ex1P3_def, cross_apply, Matrix.cons_val, mul_one, one_mul,
      Pi.zero_apply] at h
    exact hp3re (by linear_combination h)
  · have h := congrFun h0 1
    simp only [ex1P2_def, ex1P3_def, cross_apply, Matrix.cons_val, mul_one, one_mul,
      Pi.zero_apply] at h
    exact hp3re (by linear_combination h)

/-- Exact formula for `canonicalPole ex1C1 ex1P1 ex1P2` as a nonzero scalar multiple of `ex1P0`.
-/
theorem canonicalPole_ex1_eq :
    canonicalPole ex1C1 ex1P1 ex1P2 = ((746496 / 5 : ℂ) * Complex.sqrt 11 * Complex.I) • ex1P0 := by
  simp only [canonicalPole_def, polarLine_def, ex1C1_def, conicMatrix_def, ex1P1_def, ex1P2_def,
    ex1P0_def, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
  ext i; fin_cases i <;> (simp; ring)

/-- `canonicalPole ex1C1 ex1P1 ex1P2` represents the projective point `[ex1P0]`. -/
theorem canonicalPole_ex1_mk_eq :
    Projectivization.mk ℂ (canonicalPole ex1C1 ex1P1 ex1P2)
        (canonicalPole_ne_zero ex1C1_isSymm ex1C1_det_ne_zero ex1P1_ne_zero ex1P2_ne_zero
          ex1P1_isOnConic ex1P2_isOnConic ex1P_pairwise_ne.1) =
      Projectivization.mk ℂ ex1P0 ex1P0_ne_zero := by
  have hsq : Complex.sqrt 11 ≠ 0 := fun h ↦ by
    have hs := complex_sqrt_sq (11 : ℂ); rw [h, zero_pow (by decide)] at hs; norm_num at hs
  exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨Units.mk0 _
    (mul_ne_zero (mul_ne_zero (by norm_num) hsq) Complex.I_ne_zero), canonicalPole_ex1_eq.symm⟩

/-- `(canonicalPole ex1C1 ex1P1 ex1P2, ex1P1, ex1P2, ex1P3)` satisfies `NoThreeCollinear4`. -/
theorem ex1_noThreeCollinear4 :
    NoThreeCollinear4 (canonicalPole ex1C1 ex1P1 ex1P2) ex1P1 ex1P2 ex1P3 :=
  canonical_noThreeCollinear4 (by norm_num) ex1C1_isSymm ex1C1_det_ne_zero ex1P1_ne_zero
    ex1P2_ne_zero ex1P3_ne_zero ex1P1_isOnConic ex1P2_isOnConic ex1P3_isOnConic
    ex1P_pairwise_ne.1 ex1P_pairwise_ne.2.1 ex1P_pairwise_ne.2.2

/-- Exact homography scalars `homographyScalars ex1P0 ex1P1 ex1P2 ex1P3` over $\mathbb{C}$. -/
theorem ex1_homographyScalars_eq :
    homographyScalars ex1P0 ex1P1 ex1P2 ex1P3 =
      ![1076 / 715 + 288 / 715 * Complex.I,
        (-361 / 1430 + 2 / 715 * Complex.sqrt 11) +
          (-144 / 715 + 81 / 715 * Complex.sqrt 11) * Complex.I,
        (-361 / 1430 - 2 / 715 * Complex.sqrt 11) +
          (-144 / 715 - 81 / 715 * Complex.sqrt 11) * Complex.I] := by
  have hdet0 : Matrix.det ![ex1P0, ex1P1, ex1P2] ≠ 0 := by
    rw [det_vec3, ex1P0_def, ex1P1_def, ex1P2_def]
    simp only [Matrix.cons_val]
    have hval : (11 / 2 : ℂ) * ((49 / 10 + 9 / 5 * Complex.sqrt 11 * Complex.I) * 1 -
          1 * (49 / 10 - 9 / 5 * Complex.sqrt 11 * Complex.I)) - (37 / 8 : ℂ) * (0 * 1 - 1 * 0) +
        1 * (0 * (49 / 10 - 9 / 5 * Complex.sqrt 11 * Complex.I) -
          (49 / 10 + 9 / 5 * Complex.sqrt 11 * Complex.I) * 0) =
        (99 / 5 : ℂ) * Complex.sqrt 11 * Complex.I := by ring
    rw [hval]
    have hsq : Complex.sqrt 11 ≠ 0 := fun h ↦ by
      have hs := complex_sqrt_sq (11 : ℂ); rw [h, zero_pow (by decide)] at hs; norm_num at hs
    exact mul_ne_zero (mul_ne_zero (by norm_num) hsq) Complex.I_ne_zero
  refine (eq_homographyScalars_of_mulVec_eq hdet0 ?_).symm
  rw [mulVec_transpose_of_cols]
  have hs := complex_sqrt_sq (11 : ℂ); have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i; fin_cases i
  · simp only [ex1P0_def, ex1P1_def, ex1P2_def, ex1P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    ring
  · simp only [ex1P0_def, ex1P1_def, ex1P2_def, ex1P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring_nf; rw [hs, hi]; ring
  · simp only [ex1P0_def, ex1P1_def, ex1P2_def, ex1P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
    ring

/-- `canonicalParabolaFrame ex1C1 ex1P1 ex1P2 ex1P3` transforms `ex1C1` to a nonzero scalar
multiple of `canonicalParabolaMatrix`. -/
theorem ex1_canonicalParabola_congruence :
    let C₁C : Matrix (Fin 3) (Fin 3) ℂ := ex1C1
    let H := canonicalParabolaFrame C₁C ex1P1 ex1P2 ex1P3
    let lam := homographyScalars (canonicalPole C₁C ex1P1 ex1P2) ex1P1 ex1P2 ex1P3
    let μ := -(lam 1 * lam 2 * dotProduct ex1P1 (polarLine C₁C ex1P2))
    μ ≠ 0 ∧ (Hᵀ * C₁C * H) 1 2 = -μ ∧ Hᵀ * C₁C * H = μ • canonicalParabolaMatrix :=
  canonicalParabola_congruence (by norm_num) ex1C1_isSymm ex1C1_det_ne_zero ex1P1_ne_zero
    ex1P2_ne_zero ex1P3_ne_zero ex1P1_isOnConic ex1P2_isOnConic ex1P3_isOnConic
    ex1P_pairwise_ne.1 ex1P_pairwise_ne.2.1 ex1P_pairwise_ne.2.2

/-- The complex canonical quartic for `(ex1C1, ex1C2)` has leading coefficient `≠ 0` and degree `4`.
-/
theorem ex1_canonicalQuarticPoly_natDegree_eq_four :
    let C₂' := (canonicalParabolaFrame ex1C1 ex1P1 ex1P2 ex1P3)ᵀ * ex1C2 *
      canonicalParabolaFrame ex1C1 ex1P1 ex1P2 ex1P3
    conicCoeffC C₂' ≠ 0 ∧ (canonicalQuarticPoly C₂').natDegree = 4 := by
  intro C₂'
  have hc : conicCoeffC C₂' ≠ 0 := by
    rw [ne_eq, conicCoeffC_canonical_eq_zero_iff (by norm_num) ex1C1_isSymm ex1C1_det_ne_zero
      ex1C2 ex1P1_ne_zero ex1P2_ne_zero ex1P3_ne_zero ex1P1_isOnConic ex1P2_isOnConic
      ex1P3_isOnConic ex1P_pairwise_ne.1 ex1P_pairwise_ne.2.1 ex1P_pairwise_ne.2.2]
    exact ex1P1_not_isOnConic_ex1C2
  exact ⟨hc, natDegree_canonicalQuarticPoly_eq_four hc⟩

/-- Complete complex characterization of `ProjectiveConicSet ex1C1 ∩ ProjectiveConicSet ex1C2` in
terms of the four closed-form Ferrari roots `ferrariRoots`. -/
theorem ex1_complex_inter_iff_ferrariRoots (q : ℙ ℂ (Fin 3 → ℂ)) :
    let H := canonicalParabolaFrame ex1C1 ex1P1 ex1P2 ex1P3
    let C₂' := Hᵀ * ex1C2 * H
    let hH := canonicalParabolaFrame_det_ne_zero (by norm_num) ex1C1_isSymm ex1C1_det_ne_zero
      ex1P1_ne_zero ex1P2_ne_zero ex1P3_ne_zero ex1P1_isOnConic ex1P2_isOnConic ex1P3_isOnConic
      ex1P_pairwise_ne.1 ex1P_pairwise_ne.2.1 ex1P_pairwise_ne.2.2
    let r := ferrariRoots (conicCoeffC C₂') (conicCoeffB C₂') (conicCoeffA C₂' + conicCoeffE C₂')
      (conicCoeffD C₂') (conicCoeffF C₂')
    q ∈ ProjectiveConicSet ex1C1 ∩ ProjectiveConicSet ex1C2 ↔
      ∃ i : Fin 4, q = Projectivization.mk ℂ (canonicalIntersectionPoint H (r i))
        (canonicalIntersectionPoint_ne_zero hH (r i)) := by
  intro H C₂' hH r
  have hc : conicCoeffC C₂' ≠ 0 := ex1_canonicalQuarticPoly_natDegree_eq_four.1
  rw [mem_projectiveConicSet_inter_canonical_iff (by norm_num) ex1C1_isSymm ex1C1_det_ne_zero
    ex1C2 ex1P1_ne_zero ex1P2_ne_zero ex1P3_ne_zero ex1P1_isOnConic ex1P2_isOnConic
    ex1P3_isOnConic ex1P_pairwise_ne.1 ex1P_pairwise_ne.2.1 ex1P_pairwise_ne.2.2]
  have hnot : ¬ EuclideanGeometry.IsOnConic ex1C2 ex1P1 := ex1P1_not_isOnConic_ex1C2
  simp only [hnot, false_and, or_false]
  have hiff : ∀ x' : ℂ, (canonicalQuarticPoly C₂').eval x' = 0 ↔ ∃ i : Fin 4, x' = r i := by
    intro x'; rw [canonicalQuarticPoly_eq_poly]
    have hev : (C (conicCoeffC C₂') * X ^ 4 + C (conicCoeffB C₂') * X ^ 3 +
          C (conicCoeffA C₂' + conicCoeffE C₂') * X ^ 2 + C (conicCoeffD C₂') * X +
          C (conicCoeffF C₂')).eval x' =
        conicCoeffC C₂' * x' ^ 4 + conicCoeffB C₂' * x' ^ 3 +
          (conicCoeffA C₂' + conicCoeffE C₂') * x' ^ 2 + conicCoeffD C₂' * x' +
          conicCoeffF C₂' := by simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    rw [hev, eval_eq_zero_iff_mem_ferrariRoots hc]
  constructor
  · rintro ⟨x', hx', rfl⟩; obtain ⟨i, rfl⟩ := (hiff x').mp hx'; exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨r i, (hiff (r i)).mpr ⟨i, rfl⟩, rfl⟩

end Section41MatricesAndComplex

/-! ### Section 4.1: Real Resultant, IVT Intersections, and Common Self-Polar Triangles -/

section Section41RealAndSelfPolar

/-- Eliminating $y^2$ and $y$ between `ex1C1` and `ex1C2` yields the degree-$4$ resultant in $x$. -/
noncomputable def ex1ResX : ℝ[X] :=
  C 1490089 * X ^ 4 - C 34540024 * X ^ 3 + C 285105240 * X ^ 2 - C 997876192 * X + C 1259548816

/-- Explicit unfolding of `ex1ResX`. -/
theorem ex1ResX_def : ex1ResX = C 1490089 * X ^ 4 - C 34540024 * X ^ 3 +
    C 285105240 * X ^ 2 - C 997876192 * X + C 1259548816 := rfl

/-- Rational elimination formula $y(x)$ obtained from `11 q₁ - 80 q₂ = 0`. -/
noncomputable def ex1YOfX (x : ℝ) : ℝ := (-165 * x ^ 2 + 3044 * x - 9828) / (1352 * x - 5296)

/-- Explicit unfolding of `ex1YOfX`. -/
theorem ex1YOfX_def (x : ℝ) :
    ex1YOfX x = (-165 * x ^ 2 + 3044 * x - 9828) / (1352 * x - 5296) := rfl

/-- `ex1ResX` does not vanish at the denominator zero `x = 662 / 169` of `ex1YOfX`. -/
theorem ex1ResX_eval_denom_zero_ne_zero : ex1ResX.eval (662 / 169) ≠ 0 := by
  rw [ex1ResX_def]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num

/-- Every real root `x` of `ex1ResX` avoids `662 / 169` and lifts via `ex1YOfX x` to a common
affine point on both `ex1C1` and `ex1C2`. -/
theorem ex1_isOnConic_of_resX_eq_zero {x : ℝ} (hx : ex1ResX.eval x = 0) :
    1352 * x - 5296 ≠ 0 ∧
      EuclideanGeometry.IsOnConic ex1C1 ![x, ex1YOfX x, 1] ∧
      EuclideanGeometry.IsOnConic ex1C2 ![x, ex1YOfX x, 1] := by
  have hD : 1352 * x - 5296 ≠ 0 := fun h0 ↦
    ex1ResX_eval_denom_zero_ne_zero (by rw [show (662 / 169 : ℝ) = x by linarith]; exact hx)
  set D := 1352 * x - 5296
  set N := -165 * x ^ 2 + 3044 * x - 9828
  set y := ex1YOfX x
  have hy : D * y = N := by rw [show y = N / D from ex1YOfX_def x, mul_div_cancel₀ _ hD]
  have hres : 1490089 * x ^ 4 - 34540024 * x ^ 3 + 285105240 * x ^ 2 -
      997876192 * x + 1259548816 = 0 := by
    rw [ex1ResX_def] at hx
    simpa only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X] using hx
  have hq2_mul : D ^ 2 * (11 * x ^ 2 + 18 * x * y + 11 * y ^ 2 - 186 * x - 174 * y + 779) =
      11 * (1490089 * x ^ 4 - 34540024 * x ^ 3 + 285105240 * x ^ 2 -
        997876192 * x + 1259548816) := by
    calc D ^ 2 * (11 * x ^ 2 + 18 * x * y + 11 * y ^ 2 - 186 * x - 174 * y + 779)
        = (11 * x ^ 2 - 186 * x + 779) * D ^ 2 + (18 * x - 174) * (D * y) * D + 11 * (D * y) ^ 2
            := by ring
      _ = (11 * x ^ 2 - 186 * x + 779) * D ^ 2 + (18 * x - 174) * N * D + 11 * N ^ 2 := by
            rw [hy]
      _ = 11 * (1490089 * x ^ 4 - 34540024 * x ^ 3 + 285105240 * x ^ 2 -
            997876192 * x + 1259548816) := by ring
  rw [hres, mul_zero] at hq2_mul
  have hq2 : 11 * x ^ 2 + 18 * x * y + 11 * y ^ 2 - 186 * x - 174 * y + 779 = 0 :=
    (mul_eq_zero.mp hq2_mul).resolve_left (pow_ne_zero 2 hD)
  have hlin : 11 * (65 * x ^ 2 + 8 * x * y + 80 * y ^ 2 - 1076 * x - 784 * y + 4772) -
      80 * (11 * x ^ 2 + 18 * x * y + 11 * y ^ 2 - 186 * x - 174 * y + 779) = 0 := by
    linear_combination -hy
  have hq1 : 65 * x ^ 2 + 8 * x * y + 80 * y ^ 2 - 1076 * x - 784 * y + 4772 = 0 := by
    linear_combination (hlin + 80 * hq2) / 11
  refine ⟨hD, ?_, ?_⟩
  · rw [ex1C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
    linear_combination hq1
  · rw [ex1C2_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
    linear_combination hq2

/-- Any real common affine point `![x, y, 1]` on `ex1C1` and `ex1C2` satisfies `ex1ResX.eval x = 0`
and `y = ex1YOfX x`. -/
theorem ex1_resX_eq_zero_of_isOnConic {x y : ℝ}
    (h1 : EuclideanGeometry.IsOnConic ex1C1 ![x, y, 1])
    (h2 : EuclideanGeometry.IsOnConic ex1C2 ![x, y, 1]) :
    ex1ResX.eval x = 0 ∧ y = ex1YOfX x := by
  rw [ex1C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def] at h1
  rw [ex1C2_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def] at h2
  set D := 1352 * x - 5296
  set N := -165 * x ^ 2 + 3044 * x - 9828
  have hlin : N - D * y = 0 := by linear_combination 11 * h1 - 80 * h2
  have hD : D ≠ 0 := fun h0 ↦ by
    have hx : x = 662 / 169 := by linarith
    rw [h0, zero_mul, sub_zero] at hlin; norm_num [N, hx] at hlin
  have hy : y = ex1YOfX x := by
    rw [ex1YOfX_def]; exact eq_div_of_mul_eq hD (by linear_combination -hlin)
  have hDy : D * y = N := by linear_combination -hlin
  refine ⟨?_, hy⟩
  have hid : 11 * ex1ResX.eval x =
      D ^ 2 * (11 * x ^ 2 + 18 * x * y + 11 * y ^ 2 + -186 * x + -174 * y + 779) := by
    rw [ex1ResX_def]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    calc 11 * (1490089 * x ^ 4 - 34540024 * x ^ 3 + 285105240 * x ^ 2 -
            997876192 * x + 1259548816)
        = (11 * x ^ 2 - 186 * x + 779) * D ^ 2 + (18 * x - 174) * N * D + 11 * N ^ 2 := by ring
      _ = (11 * x ^ 2 - 186 * x + 779) * D ^ 2 + (18 * x - 174) * (D * y) * D + 11 * (D * y) ^ 2
            := by rw [hDy]
      _ = D ^ 2 * (11 * x ^ 2 + 18 * x * y + 11 * y ^ 2 + -186 * x + -174 * y + 779) := by ring
  rw [h2, mul_zero] at hid
  exact (mul_eq_zero.mp hid).resolve_left (by norm_num)

/-- Every real nonzero common point of `ex1C1` and `ex1C2` has nonzero third coordinate. -/
theorem ex1_real_z_ne_zero {p : Fin 3 → ℝ} (hp : p ≠ 0)
    (h1 : EuclideanGeometry.IsOnConic ex1C1 p) : p 2 ≠ 0 := by
  intro hz
  rw [ex1C1_def, isOnConic_conicMatrix_iff (by norm_num), hz] at h1
  have hsq : 324 / 5 * p 0 ^ 2 + 80 * (p 1 + p 0 / 20) ^ 2 = 0 := by linear_combination h1
  have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + p 0 / 20)]
  have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1 + p 0 / 20)]
  exact hp (by ext i; fin_cases i <;> assumption)

private lemma ex1ResX_endpoint_signs :
    0 < ex1ResX.eval (376411 / 100000) ∧ ex1ResX.eval (376412 / 100000) < 0 ∧
      ex1ResX.eval (3851450 / 1000000) < 0 ∧ 0 < ex1ResX.eval (3851451 / 1000000) ∧
      0 < ex1ResX.eval (628036 / 100000) ∧ ex1ResX.eval (628037 / 100000) < 0 ∧
      ex1ResX.eval (928391 / 100000) < 0 ∧ 0 < ex1ResX.eval (928392 / 100000) := by
  rw [ex1ResX_def]; simp only [eval_add, eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num

/-- Existence of four distinct real roots of `ex1ResX` inside `(15/4, 19/5)`, `(19/5, 4)`,
`(6, 7)`, and `(9, 10)`, agreeing within `10⁻⁴` with the four-decimal coordinates. -/
theorem ex1_exists_four_real_roots :
    ∃ x₀ x₁ x₂ x₃ : ℝ,
      x₀ ∈ Set.Ioo (15 / 4 : ℝ) (19 / 5) ∧ x₁ ∈ Set.Ioo (19 / 5 : ℝ) 4 ∧
      x₂ ∈ Set.Ioo (6 : ℝ) 7 ∧ x₃ ∈ Set.Ioo (9 : ℝ) 10 ∧
      ex1ResX.eval x₀ = 0 ∧ ex1ResX.eval x₁ = 0 ∧ ex1ResX.eval x₂ = 0 ∧ ex1ResX.eval x₃ = 0 ∧
      |x₀ - 3.7641| < 1 / 10000 ∧ |ex1YOfX x₀ - 3.4209| < 1 / 10000 ∧
      |x₁ - 3.8515| < 1 / 10000 ∧ |ex1YOfX x₁ - 6.2106| < 1 / 10000 ∧
      |x₂ - 6.2804| < 1 / 10000 ∧ |ex1YOfX x₂ - 0.8705| < 1 / 10000 ∧
      |x₃ - 9.2839| < 1 / 10000 ∧ |ex1YOfX x₃ - 0.5803| < 1 / 10000 := by
  have ⟨hs0a, hs0b, hs1a, hs1b, hs2a, hs2b, hs3a, hs3b⟩ := ex1ResX_endpoint_signs
  obtain ⟨x₀, hx₀, hev₀⟩ := exists_root_Ioo_of_pos_neg (by norm_num) hs0a hs0b
  obtain ⟨x₁, hx₁, hev₁⟩ := exists_root_Ioo_of_neg_pos (by norm_num) hs1a hs1b
  obtain ⟨x₂, hx₂, hev₂⟩ := exists_root_Ioo_of_pos_neg (by norm_num) hs2a hs2b
  obtain ⟨x₃, hx₃, hev₃⟩ := exists_root_Ioo_of_neg_pos (by norm_num) hs3a hs3b
  have hneg : ∀ {x y₀ : ℝ}, 1352 * x - 5296 < 0 →
      -165 * x ^ 2 + 3044 * x - 9828 < (y₀ - 1 / 10000) * (1352 * x - 5296) →
      (y₀ + 1 / 10000) * (1352 * x - 5296) < -165 * x ^ 2 + 3044 * x - 9828 →
      |ex1YOfX x - y₀| < 1 / 10000 := fun hDx h1 h2 ↦ by
    rw [ex1YOfX_def, abs_lt]
    exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff_of_neg hDx]; linarith,
      by rw [sub_lt_iff_lt_add, div_lt_iff_of_neg hDx]; linarith⟩
  have hpos : ∀ {x y₀ : ℝ}, 0 < 1352 * x - 5296 →
      (y₀ - 1 / 10000) * (1352 * x - 5296) < -165 * x ^ 2 + 3044 * x - 9828 →
      -165 * x ^ 2 + 3044 * x - 9828 < (y₀ + 1 / 10000) * (1352 * x - 5296) →
      |ex1YOfX x - y₀| < 1 / 10000 := fun hDx h1 h2 ↦ by
    rw [ex1YOfX_def, abs_lt]
    exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hDx]; linarith,
      by rw [sub_lt_iff_lt_add, div_lt_iff₀ hDx]; linarith⟩
  exact ⟨x₀, x₁, x₂, x₃,
    ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩, ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩,
    ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩, ⟨by linarith [hx₃.1], by linarith [hx₃.2]⟩,
    hev₀, hev₁, hev₂, hev₃,
    abs_lt.mpr ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩,
    hneg (by linarith [hx₀.2])
      (by nlinarith [hx₀.1, hx₀.2, sq_nonneg (x₀ - 376411 / 100000)])
      (by nlinarith [hx₀.1, hx₀.2, sq_nonneg (x₀ - 376411 / 100000)]),
    abs_lt.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩,
    hneg (by linarith [hx₁.2])
      (by nlinarith [hx₁.1, hx₁.2, sq_nonneg (x₁ - 3851450 / 1000000)])
      (by nlinarith [hx₁.1, hx₁.2, sq_nonneg (x₁ - 3851450 / 1000000)]),
    abs_lt.mpr ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩,
    hpos (by linarith [hx₂.1]) (by nlinarith [hx₂.1, hx₂.2]) (by nlinarith [hx₂.1, hx₂.2]),
    abs_lt.mpr ⟨by linarith [hx₃.1], by linarith [hx₃.2]⟩,
    hpos (by linarith [hx₃.1]) (by nlinarith [hx₃.1, hx₃.2]) (by nlinarith [hx₃.1, hx₃.2])⟩

/-- Complete real intersection of `ex1C1` and `ex1C2`: four ordered real roots lifting to four
pairwise projectively distinct common points whose set equals `ProjectiveConicSet ex1C1 ∩
ProjectiveConicSet ex1C2`. -/
theorem ex1_four_real_intersections :
    ∃ x : Fin 4 → ℝ,
      x 0 ∈ Set.Ioo (15 / 4 : ℝ) (19 / 5) ∧ x 1 ∈ Set.Ioo (19 / 5 : ℝ) 4 ∧
      x 2 ∈ Set.Ioo (6 : ℝ) 7 ∧ x 3 ∈ Set.Ioo (9 : ℝ) 10 ∧
      let s : Fin 4 → Fin 3 → ℝ := fun i ↦ ![x i, ex1YOfX (x i), 1]
      (∀ i, s i ≠ 0) ∧
      (∀ i, EuclideanGeometry.IsOnConic ex1C1 (s i)) ∧
      (∀ i, EuclideanGeometry.IsOnConic ex1C2 (s i)) ∧
      (∀ i j : Fin 4, i ≠ j →
        Projectivization.mk ℝ (s i) (fun h ↦ one_ne_zero (congrFun h 2)) ≠
          Projectivization.mk ℝ (s j) (fun h ↦ one_ne_zero (congrFun h 2))) ∧
      ProjectiveConicSet (ex1C1 : Matrix (Fin 3) (Fin 3) ℝ) ∩ ProjectiveConicSet ex1C2 =
        { Projectivization.mk ℝ (s 0) (fun h ↦ one_ne_zero (congrFun h 2)),
          Projectivization.mk ℝ (s 1) (fun h ↦ one_ne_zero (congrFun h 2)),
          Projectivization.mk ℝ (s 2) (fun h ↦ one_ne_zero (congrFun h 2)),
          Projectivization.mk ℝ (s 3) (fun h ↦ one_ne_zero (congrFun h 2)) } := by
  obtain ⟨x₀, x₁, x₂, x₃, hx₀, hx₁, hx₂, hx₃, hr₀, hr₁, hr₂, hr₃, _⟩ :=
    ex1_exists_four_real_roots
  let x : Fin 4 → ℝ := ![x₀, x₁, x₂, x₃]
  let s : Fin 4 → Fin 3 → ℝ := fun i ↦ ![x i, ex1YOfX (x i), 1]
  have hsnz : ∀ i, s i ≠ 0 := fun i h ↦ one_ne_zero (congrFun h 2)
  have hxr : ∀ i, ex1ResX.eval (x i) = 0 := fun i ↦ by fin_cases i <;> assumption
  have hcon1 : ∀ i, EuclideanGeometry.IsOnConic ex1C1 (s i) := fun i ↦
    (ex1_isOnConic_of_resX_eq_zero (hxr i)).2.1
  have hcon2 : ∀ i, EuclideanGeometry.IsOnConic ex1C2 (s i) := fun i ↦
    (ex1_isOnConic_of_resX_eq_zero (hxr i)).2.2
  have hxinj : Function.Injective x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      (simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val] at hij;
       first | rfl | exact absurd hij (by linarith [hx₀.1, hx₀.2, hx₁.1, hx₁.2, hx₂.1, hx₂.2,
         hx₃.1, hx₃.2]))
  have hdist : ∀ i j : Fin 4, i ≠ j →
      Projectivization.mk ℝ (s i) (hsnz i) ≠ Projectivization.mk ℝ (s j) (hsnz j) :=
    fun i j hij ↦ (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun hcr ↦ hij <| hxinj <| by
      have h1 := congrFun hcr 1
      simp only [s, cross_apply, Matrix.cons_val, mul_one, one_mul, Pi.zero_apply] at h1
      linarith
  have hres_ne : ex1ResX ≠ 0 := fun h0 ↦ by
    have h := congrArg (Polynomial.eval (662 / 169)) h0
    rw [eval_zero] at h; exact ex1ResX_eval_denom_zero_ne_zero h
  have hroots_eq : ex1ResX.roots.toFinset = {x 0, x 1, x 2, x 3} := by
    have hsub : {x 0, x 1, x 2, x 3} ⊆ ex1ResX.roots.toFinset := by
      intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rw [Multiset.mem_toFinset, mem_roots hres_ne, IsRoot.def]
      rcases hr with rfl | rfl | rfl | rfl
      exacts [hxr 0, hxr 1, hxr 2, hxr 3]
    have hdeg : ex1ResX.natDegree ≤ 4 := by
      rw [ex1ResX_def]; refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
      simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
      have hn0 : n ≠ 0 := by omega
      have hn1 : 1 ≠ n := by omega
      have hn2 : n ≠ 2 := by omega
      have hn3 : n ≠ 3 := by omega
      have hn4 : n ≠ 4 := by omega
      simp [hn0, hn1, hn2, hn3, hn4]
    have hcard4 : ({x 0, x 1, x 2, x 3} : Finset ℝ).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact fun h ↦ absurd (Finset.mem_singleton.mp h) (hxinj.ne (by decide : (2 : Fin 4) ≠ 3))
      · simp [hxinj.ne (by decide : (1 : Fin 4) ≠ 2), hxinj.ne (by decide : (1 : Fin 4) ≠ 3)]
      · simp [hxinj.ne (by decide : (0 : Fin 4) ≠ 1), hxinj.ne (by decide : (0 : Fin 4) ≠ 2),
          hxinj.ne (by decide : (0 : Fin 4) ≠ 3)]
    exact (Finset.eq_of_subset_of_card_le hsub
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (by omega)))).symm
  refine ⟨x, hx₀, hx₁, hx₂, hx₃, hsnz, hcon1, hcon2, hdist, ?_⟩
  ext q
  simp only [Set.mem_inter_iff, mem_projectiveConicSet_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hq1, hq2⟩
    have hz : q.rep 2 ≠ 0 := ex1_real_z_ne_zero q.rep_ne_zero hq1
    let u := q.rep 0 / q.rep 2; let v := q.rep 1 / q.rep 2
    have hrep : q.rep = q.rep 2 • ![u, v, 1] := by
      ext i; fin_cases i <;> simp [u, v, mul_div_cancel₀ _ hz]
    obtain ⟨hres_u, hv_eq⟩ := ex1_resX_eq_zero_of_isOnConic
      ((EuclideanGeometry.isOnConic_smul_iff hz).mp (hrep ▸ hq1))
      ((EuclideanGeometry.isOnConic_smul_iff hz).mp (hrep ▸ hq2))
    have hu_mem : u ∈ ({x 0, x 1, x 2, x 3} : Finset ℝ) := by
      rw [← hroots_eq, Multiset.mem_toFinset, mem_roots hres_ne, IsRoot.def]; exact hres_u
    have hq_uv : q = Projectivization.mk ℝ ![u, ex1YOfX u, 1]
        (fun h ↦ one_ne_zero (congrFun h 2)) := by
      conv_lhs => rw [← q.mk_rep]
      exact (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨Units.mk0 (q.rep 2) hz, by
        rw [Units.smul_def, Units.val_mk0, ← hv_eq, ← hrep]⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
    rcases hu_mem with rfl | rfl | rfl | rfl
    · exact Or.inl hq_uv
    · exact Or.inr (Or.inl hq_uv)
    · exact Or.inr (Or.inr (Or.inl hq_uv))
    · exact Or.inr (Or.inr (Or.inr hq_uv))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨(mk_mem_projectiveConicSet_iff _).mpr (hcon1 _),
        (mk_mem_projectiveConicSet_iff _).mpr (hcon2 _)⟩

/-- Characteristic polynomial $\det(\mu I - \mathbf{C}_2^{-1}\mathbf{C}_1)$ of the generalized
eigenproblem. -/
noncomputable def ex1CharPoly : ℝ[X] :=
  X ^ 3 - C (471 / 8) * X ^ 2 + C (24138 / 25) * X - C (104976 / 25)

/-- Explicit unfolding of `ex1CharPoly`. -/
theorem ex1CharPoly_def :
    ex1CharPoly = X ^ 3 - C (471 / 8) * X ^ 2 + C (24138 / 25) * X - C (104976 / 25) := rfl

/-- Exact determinant identity
$\det(\mu I - \mathbf{C}_2^{-1}\mathbf{C}_1) = \mathrm{ex1CharPoly}(\mu)$. -/
theorem ex1_charPoly_eq_det (μ : ℝ) :
    (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      (ex1C2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * ex1C1).det = ex1CharPoly.eval μ := by
  rw [ex1C2_inv_mul_ex1C1_eq, ex1GenMat_def, ex1CharPoly_def, det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  simp; ring

/-- `ex1CharPoly` admits three distinct real eigenvalues `μ₀ ∈ (6, 7)`, `μ₁ ∈ (7, 20)`,
`μ₂ ∈ (20, 35)`. -/
theorem ex1_exists_three_eigenvalues :
    ∃ μ₀ μ₁ μ₂ : ℝ, μ₀ ∈ Set.Ioo (6 : ℝ) 7 ∧ μ₁ ∈ Set.Ioo (7 : ℝ) 20 ∧
      μ₂ ∈ Set.Ioo (20 : ℝ) 35 ∧ μ₀ ≠ μ₁ ∧ μ₀ ≠ μ₂ ∧ μ₁ ≠ μ₂ ∧
      ex1CharPoly.eval μ₀ = 0 ∧ ex1CharPoly.eval μ₁ = 0 ∧ ex1CharPoly.eval μ₂ = 0 := by
  have hs6 : ex1CharPoly.eval 6 < 0 := by
    rw [ex1CharPoly_def]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  have hs7 : 0 < ex1CharPoly.eval 7 := by
    rw [ex1CharPoly_def]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  have hs20 : ex1CharPoly.eval 20 < 0 := by
    rw [ex1CharPoly_def]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  have hs35 : 0 < ex1CharPoly.eval 35 := by
    rw [ex1CharPoly_def]
    simp only [eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X]; norm_num
  obtain ⟨μ₀, h₀, he₀⟩ := exists_root_Ioo_of_neg_pos (by norm_num) hs6 hs7
  obtain ⟨μ₁, h₁, he₁⟩ := exists_root_Ioo_of_pos_neg (by norm_num) hs7 hs20
  obtain ⟨μ₂, h₂, he₂⟩ := exists_root_Ioo_of_neg_pos (by norm_num) hs20 hs35
  exact ⟨μ₀, μ₁, μ₂, h₀, h₁, h₂, by linarith [h₀.2, h₁.1], by linarith [h₀.2, h₂.1],
    by linarith [h₁.2, h₂.1], he₀, he₁, he₂⟩

/-- Existence of three linearly independent real eigenvectors of `ex1C2⁻¹ * ex1C1` forming a
common self-polar triangle for `ex1C1` and `ex1C2`. -/
theorem ex1_eigenvector_common_selfPolar :
    ∃ (v : Fin 3 → Fin 3 → ℝ) (μ : Fin 3 → ℝ),
      μ 0 ≠ μ 1 ∧ μ 0 ≠ μ 2 ∧ μ 1 ≠ μ 2 ∧
      (∀ i, ((ex1C2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * ex1C1).mulVec (v i) = μ i • v i) ∧
      Matrix.det ![v 0, v 1, v 2] ≠ 0 ∧
      IsSelfPolarTriangle (ex1C1 : Matrix (Fin 3) (Fin 3) ℝ) (v 0) (v 1) (v 2) ∧
      IsSelfPolarTriangle (ex1C2 : Matrix (Fin 3) (Fin 3) ℝ) (v 0) (v 1) (v 2) := by
  obtain ⟨μ₀, μ₁, μ₂, _, _, _, h01, h02, h12, he₀, he₁, he₂⟩ := ex1_exists_three_eigenvalues
  let M : Matrix (Fin 3) (Fin 3) ℝ := (ex1C2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * ex1C1
  have heig : ∀ μ : ℝ, ex1CharPoly.eval μ = 0 →
      ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ M.mulVec v = μ • v := fun μ hμ ↦ by
    obtain ⟨v, hvnz, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
      (by rw [ex1_charPoly_eq_det, hμ] : (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ) - M).det = 0)
    refine ⟨v, hvnz, ?_⟩
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hv0; exact hv0.symm
  obtain ⟨v₀, hv₀, hev₀⟩ := heig μ₀ he₀
  obtain ⟨v₁, hv₁, hev₁⟩ := heig μ₁ he₁
  obtain ⟨v₂, hv₂, hev₂⟩ := heig μ₂ he₂
  have hdet : Matrix.det ![v₀, v₁, v₂] ≠ 0 :=
    det_ne_zero_of_eigenvectors_distinct hv₀ hv₁ hv₂ h01 h02 h12 hev₀ hev₁ hev₂
  obtain ⟨hsp1, hsp2⟩ := isSelfPolarTriangle_of_eigenvectors_distinct ex1C1_isSymm ex1C2_isSymm
    ex1C2_det_ne_zero hdet h01 h02 h12 hev₀ hev₁ hev₂
  refine ⟨![v₀, v₁, v₂], ![μ₀, μ₁, μ₂], h01, h02, h12, fun i ↦ ?_, hdet, hsp1, hsp2⟩
  fin_cases i <;> assumption

/-- The common self-polar triangle built from eigenvectors of `ex1C2⁻¹ * ex1C1` and the
quadrangle diagonal triangle built from the four real IVT intersection points agree up to
permutation and nonzero vertex scaling. -/
theorem ex1_diagonalTriangle_matches_eigenvectors :
    ∃ (v : Fin 3 → Fin 3 → ℝ) (s : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (c : Fin 3 → ℝ),
      IsSelfPolarTriangle (ex1C1 : Matrix (Fin 3) (Fin 3) ℝ) (v 0) (v 1) (v 2) ∧
      IsSelfPolarTriangle (ex1C2 : Matrix (Fin 3) (Fin 3) ℝ) (v 0) (v 1) (v 2) ∧
      (∀ i, s i ≠ 0 ∧ EuclideanGeometry.IsOnConic ex1C1 (s i) ∧
        EuclideanGeometry.IsOnConic ex1C2 (s i)) ∧
      (∀ i, c i ≠ 0) ∧
      (∀ i, ![quadrangleDiag0 (s 0) (s 1) (s 2) (s 3),
              quadrangleDiag1 (s 0) (s 1) (s 2) (s 3),
              quadrangleDiag2 (s 0) (s 1) (s 2) (s 3)] i = c i • v (σ i)) := by
  obtain ⟨v, _, _, _, _, _, _, hsp1, hsp2⟩ := ex1_eigenvector_common_selfPolar
  obtain ⟨x, _, _, _, _, hsnz, hcon1, hcon2, hdist, _⟩ := ex1_four_real_intersections
  let s : Fin 4 → Fin 3 → ℝ := fun i ↦ ![x i, ex1YOfX (x i), 1]
  have hd12 := diagonalTriangle_isCommonSelfPolar_of_four_distinct_on_conics (s := s)
    (by norm_num) ex1C1_isSymm ex1C1_det_ne_zero ex1C2_isSymm hsnz hcon1 hcon2 hdist
  let q : Fin 3 → Fin 3 → ℝ :=
    ![quadrangleDiag0 (s 0) (s 1) (s 2) (s 3),
      quadrangleDiag1 (s 0) (s 1) (s 2) (s 3),
      quadrangleDiag2 (s 0) (s 1) (s 2) (s 3)]
  have hq1 : IsSelfPolarTriangle (ex1C1 : Matrix (Fin 3) (Fin 3) ℝ) (q 0) (q 1) (q 2) := hd12.1
  have hq2 : IsSelfPolarTriangle (ex1C2 : Matrix (Fin 3) (Fin 3) ℝ) (q 0) (q 1) (q 2) := hd12.2
  obtain ⟨σ, c, hc, hmatch⟩ := common_selfPolar_triangle_unique (p := v) (q := q) (by norm_num)
    ex1C1_isSymm ex1C2_isSymm ex1C2_det_ne_zero (ex1C1_ne_smul_ex1C2 (by norm_num)) hsnz
    hcon1 hcon2 hdist hsp1 hsp2 hq1 hq2
  exact ⟨v, s, σ, c, hsp1, hsp2, fun i ↦ ⟨hsnz i, hcon1 i, hcon2 i⟩, hc, hmatch⟩

end Section41RealAndSelfPolar

/-! ### Section 4.2: Two Touching Conics (Erratum, Exact Frame, Real & Complex Solutions) -/

section Section42TouchingConics

/-- Literal printed matrix for the first conic in the touching-conics example, containing the
`(1, 0)` entry `672`. -/
def sec42PrintedC1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-8, 72, 0], ![672, -8, 0], ![0, 0, 320]]

/-- Explicit unfolding of `sec42PrintedC1`. -/
theorem sec42PrintedC1_def :
    sec42PrintedC1 = Matrix.of ![![-8, 72, 0], ![672, -8, 0], ![0, 0, 320]] := rfl

/-- Counterexample witnessing the printed-matrix discrepancy in the touching-conics example:
`sec42PrintedC1` is not symmetric (`72 ≠ 672`) and does not pass through `[\sqrt{2}, -\sqrt{2},
1]^\top`. -/
theorem erratum_sec42_matrix_entry_672 :
    ¬ sec42PrintedC1.IsSymm ∧
      ¬ EuclideanGeometry.IsOnConic sec42PrintedC1 ![Real.sqrt 2, -Real.sqrt 2, 1] := by
  refine ⟨fun hsym ↦ ?_, fun hon ↦ ?_⟩
  · have h := hsym.apply 0 1
    simp only [sec42PrintedC1_def, Matrix.of_apply, Matrix.cons_val] at h; norm_num at h
  · rw [sec42PrintedC1_def, EuclideanGeometry.isOnConic_iff] at hon
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val] at hon
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ring_nf at hon; rw [h2] at hon; norm_num at hon

/-- Corrected symmetric first conic matrix `-8 x^2 + 144 x y - 8 y^2 + 320 = 0` for the
touching-conics example. -/
noncomputable def sec42C1 : Matrix (Fin 3) (Fin 3) ℝ := conicMatrix (-8 : ℝ) 144 (-8) 0 0 320
/-- Explicit unfolding of `sec42C1`. -/
theorem sec42C1_def : sec42C1 = conicMatrix (-8 : ℝ) 144 (-8) 0 0 320 := rfl

/-- Second conic matrix `68 x^2 - 64 x y + 68 y^2 - 50 \sqrt{2} x + 50 \sqrt{2} y - 200 = 0` for
the touching-conics example. -/
noncomputable def sec42C2 : Matrix (Fin 3) (Fin 3) ℝ :=
  conicMatrix (68 : ℝ) (-64) 68 (-50 * Real.sqrt 2) (50 * Real.sqrt 2) (-200)
/-- Explicit unfolding of `sec42C2`. -/
theorem sec42C2_def : sec42C2 =
    conicMatrix (68 : ℝ) (-64) 68 (-50 * Real.sqrt 2) (50 * Real.sqrt 2) (-200) := rfl

/-- `sec42C1` is symmetric. -/
theorem sec42C1_isSymm : sec42C1.IsSymm := conicMatrix_isSymm _ _ _ _ _ _
/-- `sec42C2` is symmetric. -/
theorem sec42C2_isSymm : sec42C2.IsSymm := conicMatrix_isSymm _ _ _ _ _ _

/-- Exact determinant `-1638400` of `sec42C1`. -/
theorem sec42C1_det : sec42C1.det = -1638400 := by
  rw [sec42C1_def, conicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]; norm_num
/-- `sec42C1` is nonsingular. -/
theorem sec42C1_det_ne_zero : sec42C1.det ≠ 0 := by rw [sec42C1_det]; norm_num

/-- Exact determinant `-810000` of `sec42C2`. -/
theorem sec42C2_det : sec42C2.det = -810000 := by
  rw [sec42C2_def, conicMatrix_def, det_fin_three]
  simp only [Matrix.of_apply, Matrix.cons_val]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  linear_combination -45000 * h2
/-- `sec42C2` is nonsingular. -/
theorem sec42C2_det_ne_zero : sec42C2.det ≠ 0 := by rw [sec42C2_det]; norm_num

/-- Real tangency point `[\sqrt{2}, -\sqrt{2}, 1]^\top` of `sec42C1` and `sec42C2`. -/
noncomputable def sec42P1 : Fin 3 → ℝ := ![Real.sqrt 2, -Real.sqrt 2, 1]
/-- Explicit unfolding of `sec42P1`. -/
theorem sec42P1_def : sec42P1 = ![Real.sqrt 2, -Real.sqrt 2, 1] := rfl
/-- Second point `[0, 2 \sqrt{10}, 1]^\top` on `sec42C1`. -/
noncomputable def sec42P2 : Fin 3 → ℝ := ![0, 2 * Real.sqrt 10, 1]
/-- Explicit unfolding of `sec42P2`. -/
theorem sec42P2_def : sec42P2 = ![0, 2 * Real.sqrt 10, 1] := rfl
/-- Third point `[-2 \sqrt{10}, 0, 1]^\top` on `sec42C1`. -/
noncomputable def sec42P3 : Fin 3 → ℝ := ![-2 * Real.sqrt 10, 0, 1]
/-- Explicit unfolding of `sec42P3`. -/
theorem sec42P3_def : sec42P3 = ![-2 * Real.sqrt 10, 0, 1] := rfl
/-- Normalized pole `[-(√10 + √2)/4, -(9√2 + √10)/4, 1]^\top` of `sec42P1` and `sec42P2` on
`sec42C1`. -/
noncomputable def sec42P0 : Fin 3 → ℝ :=
  ![-(Real.sqrt 10 + Real.sqrt 2) / 4, -(9 * Real.sqrt 2 + Real.sqrt 10) / 4, 1]
/-- Explicit unfolding of `sec42P0`. -/
theorem sec42P0_def : sec42P0 =
    ![-(Real.sqrt 10 + Real.sqrt 2) / 4, -(9 * Real.sqrt 2 + Real.sqrt 10) / 4, 1] := rfl

/-- `sec42P1 ≠ 0`. -/
theorem sec42P1_ne_zero : sec42P1 ≠ 0 := fun h ↦ by simpa [sec42P1_def] using congrFun h 2
/-- `sec42P2 ≠ 0`. -/
theorem sec42P2_ne_zero : sec42P2 ≠ 0 := fun h ↦ by simpa [sec42P2_def] using congrFun h 2
/-- `sec42P3 ≠ 0`. -/
theorem sec42P3_ne_zero : sec42P3 ≠ 0 := fun h ↦ by simpa [sec42P3_def] using congrFun h 2
/-- `sec42P0 ≠ 0`. -/
theorem sec42P0_ne_zero : sec42P0 ≠ 0 := fun h ↦ by simpa [sec42P0_def] using congrFun h 2

/-- `sec42P1`, `sec42P2`, `sec42P3` are pairwise projectively distinct. -/
theorem sec42P_pairwise_ne :
    Projectivization.mk ℝ sec42P1 sec42P1_ne_zero ≠
        Projectivization.mk ℝ sec42P2 sec42P2_ne_zero ∧
      Projectivization.mk ℝ sec42P1 sec42P1_ne_zero ≠
        Projectivization.mk ℝ sec42P3 sec42P3_ne_zero ∧
      Projectivization.mk ℝ sec42P2 sec42P2_ne_zero ≠
        Projectivization.mk ℝ sec42P3 sec42P3_ne_zero := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs10 : 0 < Real.sqrt 10 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨(mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ ?_,
      (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ ?_,
      (mk_ne_mk_iff_cross_ne_zero _ _).mpr fun h0 ↦ ?_⟩
  · have h := congrFun h0 1
    simp only [sec42P1_def, sec42P2_def, cross_apply, Matrix.cons_val, mul_one, Pi.zero_apply] at h
    linarith
  · have h := congrFun h0 0
    simp only [sec42P1_def, sec42P3_def, cross_apply, Matrix.cons_val, mul_one, Pi.zero_apply] at h
    linarith
  · have h := congrFun h0 0
    simp only [sec42P2_def, sec42P3_def, cross_apply, Matrix.cons_val, mul_one, Pi.zero_apply] at h
    linarith

/-- `sec42P1` lies on `sec42C1`. -/
theorem sec42P1_isOnConic_C1 : EuclideanGeometry.IsOnConic sec42C1 sec42P1 := by
  rw [sec42P1_def, sec42C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linear_combination -160 * h2

/-- `sec42P2` lies on `sec42C1`. -/
theorem sec42P2_isOnConic_C1 : EuclideanGeometry.IsOnConic sec42C1 sec42P2 := by
  rw [sec42P2_def, sec42C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num); linear_combination -32 * h10

/-- `sec42P3` lies on `sec42C1`. -/
theorem sec42P3_isOnConic_C1 : EuclideanGeometry.IsOnConic sec42C1 sec42P3 := by
  rw [sec42P3_def, sec42C1_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have h10 : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num); linear_combination -32 * h10

/-- `sec42P1` lies on `sec42C2`. -/
theorem sec42P1_isOnConic_C2 : EuclideanGeometry.IsOnConic sec42C2 sec42P1 := by
  rw [sec42P1_def, sec42C2_def, isOnConic_conicMatrix_affine_iff (by norm_num), conicQuadratic_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linear_combination 100 * h2

/-- `sec42C1` and `sec42C2` share the same tangent line at `sec42P1`, with ratio `-15 / 16`. -/
theorem sec42_polarLine_tangency :
    polarLine sec42C2 sec42P1 = (-15 / 16 : ℝ) • polarLine sec42C1 sec42P1 := by
  simp only [polarLine_def, sec42C2_def, sec42C1_def, conicMatrix_def, sec42P1_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.smul_apply,
      smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring_nf; rw [h2]; ring

/-- Exact formula for `canonicalPole sec42C1 sec42P1 sec42P2` as `(-20480 √5) • sec42P0`. -/
theorem canonicalPole_sec42_eq :
    canonicalPole sec42C1 sec42P1 sec42P2 = (-20480 * Real.sqrt 5) • sec42P0 := by
  simp only [canonicalPole_def, polarLine_def, sec42C1_def, conicMatrix_def, sec42P1_def,
    sec42P2_def, sec42P0_def, cross_apply, mulVec, dotProduct, Fin.sum_univ_three]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i <;>
    (simp only [Matrix.of_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val,
      sqrt10_eq]; ring_nf; repeat (first | rw [h2] | rw [h5]); ring)

/-- `canonicalPole sec42C1 sec42P1 sec42P2` represents `[sec42P0]`. -/
theorem canonicalPole_sec42_mk_eq :
    Projectivization.mk ℝ (canonicalPole sec42C1 sec42P1 sec42P2)
        (canonicalPole_ne_zero sec42C1_isSymm sec42C1_det_ne_zero sec42P1_ne_zero sec42P2_ne_zero
          sec42P1_isOnConic_C1 sec42P2_isOnConic_C1 sec42P_pairwise_ne.1) =
      Projectivization.mk ℝ sec42P0 sec42P0_ne_zero :=
  (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨Units.mk0 _
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (by norm_num)).ne'), canonicalPole_sec42_eq.symm⟩

/-- Exact homography scalars `![2 √5 - 2, 2 - 2 √5, 1]` using the normalized pole `sec42P0`. -/
theorem sec42_homographyScalars_norm :
    homographyScalars sec42P0 sec42P1 sec42P2 sec42P3 =
      ![2 * Real.sqrt 5 - 2, 2 - 2 * Real.sqrt 5, 1] := by
  have hdet : Matrix.det ![sec42P0, sec42P1, sec42P2] ≠ 0 := by
    rw [← dot_cross_eq_det]
    have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hval : dotProduct sec42P0 (sec42P1 ⨯₃ sec42P2) = 10 + 6 * Real.sqrt 5 := by
      simp only [sec42P0_def, sec42P1_def, sec42P2_def, cross_apply, dotProduct, Fin.sum_univ_three,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sqrt10_eq]
      ring_nf; rw [h2, h5]; ring
    rw [hval]; positivity
  refine (eq_homographyScalars_of_mulVec_eq hdet ?_).symm
  rw [mulVec_transpose_of_cols]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i; fin_cases i
  · simp only [sec42P0_def, sec42P1_def, sec42P2_def, sec42P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sqrt10_eq]
    ring_nf; rw [h5]; ring
  · simp only [sec42P0_def, sec42P1_def, sec42P2_def, sec42P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, sqrt10_eq]
    ring_nf; rw [h5]; ring
  · simp only [sec42P0_def, sec42P1_def, sec42P2_def, sec42P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
    ring

/-- Exact homography scalars with the unnormalized `canonicalPole sec42C1 sec42P1 sec42P2`. -/
theorem sec42_homographyScalars_pole :
    homographyScalars (canonicalPole sec42C1 sec42P1 sec42P2) sec42P1 sec42P2 sec42P3 =
      ![-(5 - Real.sqrt 5) / 51200, 2 - 2 * Real.sqrt 5, 1] := by
  have hdet : Matrix.det ![canonicalPole sec42C1 sec42P1 sec42P2, sec42P1, sec42P2] ≠ 0 :=
    det_canonicalPole_ne_zero sec42C1_isSymm sec42C1_det_ne_zero sec42P1_ne_zero sec42P2_ne_zero
      sec42P1_isOnConic_C1 sec42P2_isOnConic_C1 sec42P_pairwise_ne.1
  refine (eq_homographyScalars_of_mulVec_eq hdet ?_).symm
  rw [mulVec_transpose_of_cols, canonicalPole_sec42_eq]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5cb : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  ext i; fin_cases i
  · simp only [sec42P0_def, sec42P1_def, sec42P2_def, sec42P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, sqrt10_eq]
    ring_nf; rw [h5cb, h5]; ring
  · simp only [sec42P0_def, sec42P1_def, sec42P2_def, sec42P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, sqrt10_eq]
    ring_nf; rw [h5cb, h5]; ring
  · simp only [sec42P0_def, sec42P1_def, sec42P2_def, sec42P3_def, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Fin.reduceFinMk, Matrix.cons_val]
    ring_nf; rw [h5]; ring

/-- Explicit canonical parabola frame matrix for the touching-conics example. -/
noncomputable def sec42H : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![-2 * Real.sqrt 2, 2 * Real.sqrt 2 - 2 * Real.sqrt 10, 0],
      ![2 * Real.sqrt 2 - 4 * Real.sqrt 10, 2 * Real.sqrt 10 - 2 * Real.sqrt 2, 2 * Real.sqrt 10],
      ![2 * Real.sqrt 5 - 2, 2 - 2 * Real.sqrt 5, 1]]

/-- Explicit unfolding of `sec42H`. -/
theorem sec42H_def : sec42H = Matrix.of
    ![![-2 * Real.sqrt 2, 2 * Real.sqrt 2 - 2 * Real.sqrt 10, 0],
      ![2 * Real.sqrt 2 - 4 * Real.sqrt 10, 2 * Real.sqrt 10 - 2 * Real.sqrt 2, 2 * Real.sqrt 10],
      ![2 * Real.sqrt 5 - 2, 2 - 2 * Real.sqrt 5, 1]] := rfl

/-- `canonicalParabolaFrame sec42C1 sec42P1 sec42P2 sec42P3` equals `sec42H`. -/
theorem canonicalParabolaFrame_sec42_eq :
    canonicalParabolaFrame sec42C1 sec42P1 sec42P2 sec42P3 = sec42H := by
  rw [canonicalParabolaFrame_def, frameHomography_def, sec42_homographyScalars_pole,
    canonicalPole_sec42_eq, sec42H_def]
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5cb : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [sec42P0_def, sec42P1_def, sec42P2_def, Matrix.transpose_apply, Matrix.of_apply,
      Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.reduceFinMk, Matrix.cons_val, sqrt10_eq];
     ring_nf; repeat (first | rw [h5cb] | rw [h5]); ring_nf)

/-- Exact transformed first conic matrix `sec42Hᵀ * sec42C1 * sec42H`. -/
theorem sec42_congruence_C1 :
    sec42Hᵀ * sec42C1 * sec42H = Matrix.of ![![5120, 0, 0], ![0, 0, -2560], ![0, -2560, 0]] := by
  rw [sec42H_def, sec42C1_def, conicMatrix_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val, sqrt10_eq];
     ring_nf; repeat (first | rw [h2] | rw [h5]); ring_nf)

/-- Exact transformed second conic matrix `sec42Hᵀ * sec42C2 * sec42H`. -/
theorem sec42_congruence_C2 :
    sec42Hᵀ * sec42C2 * sec42H =
      Matrix.of ![![2880, 0, -3840], ![0, 0, 2400], ![-3840, 2400, 2520 + 200 * Real.sqrt 5]] := by
  rw [sec42H_def, sec42C2_def, conicMatrix_def]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.reduceFinMk, Matrix.cons_val, sqrt10_eq];
     ring_nf; repeat (first | rw [h2] | rw [h5]); ring_nf)

/-- Tight decimal bounds `2967.21 < 2520 + 200 \sqrt{5} < 2967.22`. -/
theorem sec42_coeffF_bounds :
    2967.21 < 2520 + 200 * Real.sqrt 5 ∧ 2520 + 200 * Real.sqrt 5 < 2967.22 := by
  have hlo : 2.23605 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num : (2.23605 : ℝ) ^ 2 < 5)
  have hhi : Real.sqrt 5 < 2.2361 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < 2.2361 ^ 2)
  constructor <;> linarith

/-- Completing the square shows `7680 x'^2 - 7680 x' + (2520 + 200 \sqrt{5}) > 0` for all
$x' \in \mathbb{R}$. -/
theorem sec42_real_quadratic_pos (x' : ℝ) :
    0 < 7680 * x' ^ 2 - 7680 * x' + (2520 + 200 * Real.sqrt 5) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [sq_nonneg (x' - 1 / 2)]

/-- Over $\mathbb{R}$, the only intersection point of `sec42C1` and `sec42C2` is `[sec42P1]`. -/
theorem sec42_real_inter_eq :
    ProjectiveConicSet sec42C1 ∩ ProjectiveConicSet sec42C2 =
      {Projectivization.mk ℝ sec42P1 sec42P1_ne_zero} := by
  ext q; simp only [Set.mem_singleton_iff]
  have hm := mem_projectiveConicSet_inter_singleTangency_iff (by norm_num) sec42C1_isSymm
    sec42C1_det_ne_zero sec42C2_isSymm sec42P1_ne_zero sec42P2_ne_zero sec42P3_ne_zero
    sec42P1_isOnConic_C1 sec42P2_isOnConic_C1 sec42P3_isOnConic_C1 sec42P_pairwise_ne.1
    sec42P_pairwise_ne.2.1 sec42P_pairwise_ne.2.2 sec42P1_isOnConic_C2 sec42_polarLine_tangency q
  dsimp only at hm; rw [hm]
  constructor
  · rintro (⟨x', hx', rfl⟩ | rfl)
    · exfalso
      rw [canonicalParabolaFrame_sec42_eq, sec42_congruence_C2, conicCoeffA_def, conicCoeffE_def,
        conicCoeffD_def, conicCoeffF_def] at hx'
      simp only [Matrix.of_apply, Matrix.cons_val] at hx'
      have hpos := sec42_real_quadratic_pos x'; linarith
    · rfl
  · rintro rfl; right; rfl

/-- Over $\mathbb{R}$, `sec42C1` and `sec42C2` admit no common self-polar triangle. -/
theorem sec42_real_no_common_selfPolar :
    ¬ ∃ q₀ q₁ q₂ : Fin 3 → ℝ,
      IsSelfPolarTriangle sec42C1 q₀ q₁ q₂ ∧ IsSelfPolarTriangle sec42C2 q₀ q₁ q₂ := by
  refine singleTangency_no_common_selfPolar_triangle (by norm_num) sec42C1_isSymm
    sec42C1_det_ne_zero sec42C2_isSymm sec42C2_det_ne_zero sec42P1_ne_zero sec42P2_ne_zero
    sec42P3_ne_zero sec42P1_isOnConic_C1 sec42P2_isOnConic_C1 sec42P3_isOnConic_C1
    sec42P_pairwise_ne.1 sec42P_pairwise_ne.2.1 sec42P_pairwise_ne.2.2 sec42P1_isOnConic_C2
    sec42_polarLine_tangency ?_
  rw [canonicalParabolaFrame_sec42_eq, sec42_congruence_C2, conicCoeffA_def, conicCoeffE_def,
    conicCoeffD_def, conicCoeffF_def]
  simp only [Matrix.of_apply, Matrix.cons_val]
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num); nlinarith

/-- Plus complex-conjugate root `1/2 + i \sqrt{15(3 + \sqrt{5})} / 24` of the touching-conics
residual quadratic. -/
noncomputable def sec42ComplexPlusRoot : ℂ :=
  1 / 2 + Complex.I * ((Real.sqrt (15 * (3 + Real.sqrt 5)) : ℂ) / 24)
/-- Explicit unfolding of `sec42ComplexPlusRoot`. -/
theorem sec42ComplexPlusRoot_def : sec42ComplexPlusRoot =
    1 / 2 + Complex.I * ((Real.sqrt (15 * (3 + Real.sqrt 5)) : ℂ) / 24) := rfl

/-- Minus complex-conjugate root `1/2 - i \sqrt{15(3 + \sqrt{5})} / 24` of the touching-conics
residual quadratic. -/
noncomputable def sec42ComplexMinusRoot : ℂ :=
  1 / 2 - Complex.I * ((Real.sqrt (15 * (3 + Real.sqrt 5)) : ℂ) / 24)
/-- Explicit unfolding of `sec42ComplexMinusRoot`. -/
theorem sec42ComplexMinusRoot_def : sec42ComplexMinusRoot =
    1 / 2 - Complex.I * ((Real.sqrt (15 * (3 + Real.sqrt 5)) : ℂ) / 24) := rfl

/-- Bounds `0.3692 < \sqrt{15(3 + \sqrt{5})} / 24 < 0.3693` matching the displayed imaginary part
`0.3693`. -/
theorem sec42_complex_root_im_bounds :
    0.3692 < Real.sqrt (15 * (3 + Real.sqrt 5)) / 24 ∧
      Real.sqrt (15 * (3 + Real.sqrt 5)) / 24 < 0.3693 := by
  have h5lo : 2.23606 < Real.sqrt 5 := Real.lt_sqrt_of_sq_lt (by norm_num : (2.23606 : ℝ) ^ 2 < 5)
  have h5hi : Real.sqrt 5 < 2.23607 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (5 : ℝ) < 2.23607 ^ 2)
  have hlo : (0.3692 * 24 : ℝ) < Real.sqrt (15 * (3 + Real.sqrt 5)) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith)
  have hhi : Real.sqrt (15 * (3 + Real.sqrt 5)) < (0.3693 * 24 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  constructor <;> linarith

private lemma sec42_complex_setup :
    let C₁C := sec42C1.map ((↑) : ℝ → ℂ)
    let C₂C := sec42C2.map ((↑) : ℝ → ℂ)
    let p₁C : Fin 3 → ℂ := fun i ↦ (sec42P1 i : ℂ)
    let p₂C : Fin 3 → ℂ := fun i ↦ (sec42P2 i : ℂ)
    let p₃C : Fin 3 → ℂ := fun i ↦ (sec42P3 i : ℂ)
    let HC := sec42H.map ((↑) : ℝ → ℂ)
    ∃ (hp₁C : p₁C ≠ 0) (hp₂C : p₂C ≠ 0) (hp₃C : p₃C ≠ 0),
      C₁C.IsSymm ∧ C₁C.det ≠ 0 ∧ C₂C.IsSymm ∧ C₂C.det ≠ 0 ∧ HC.det ≠ 0 ∧
      EuclideanGeometry.IsOnConic C₁C p₁C ∧ EuclideanGeometry.IsOnConic C₁C p₂C ∧
      EuclideanGeometry.IsOnConic C₁C p₃C ∧
      Projectivization.mk ℂ p₁C hp₁C ≠ Projectivization.mk ℂ p₂C hp₂C ∧
      Projectivization.mk ℂ p₁C hp₁C ≠ Projectivization.mk ℂ p₃C hp₃C ∧
      Projectivization.mk ℂ p₂C hp₂C ≠ Projectivization.mk ℂ p₃C hp₃C ∧
      EuclideanGeometry.IsOnConic C₂C p₁C ∧
      polarLine C₂C p₁C = (-15 / 16 : ℂ) • polarLine C₁C p₁C ∧
      canonicalParabolaFrame C₁C p₁C p₂C p₃C = HC ∧
      HCᵀ * C₂C * HC = (Matrix.of ![![2880, 0, -3840], ![0, 0, 2400],
        ![-3840, 2400, 2520 + 200 * Real.sqrt 5]] : Matrix (Fin 3) (Fin 3) ℝ).map
          ((↑) : ℝ → ℂ) := by
  intro C₁C C₂C p₁C p₂C p₃C HC
  have hp₁C := vec_ofReal_ne_zero sec42P1_ne_zero
  have hp₂C := vec_ofReal_ne_zero sec42P2_ne_zero
  have hp₃C := vec_ofReal_ne_zero sec42P3_ne_zero
  have hpair : ∀ {u v : Fin 3 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0),
      Projectivization.mk ℝ u hu ≠ Projectivization.mk ℝ v hv →
      Projectivization.mk ℂ (fun i ↦ (u i : ℂ)) (vec_ofReal_ne_zero hu) ≠
        Projectivization.mk ℂ (fun i ↦ (v i : ℂ)) (vec_ofReal_ne_zero hv) := by
    intro u v hu hv huv
    rw [mk_ne_mk_iff_cross_ne_zero] at huv ⊢
    rw [vec_ofReal_cross]; exact vec_ofReal_ne_zero huv
  have hdetp : Matrix.det ![canonicalPole sec42C1 sec42P1 sec42P2, sec42P1, sec42P2] ≠ 0 :=
    det_canonicalPole_ne_zero sec42C1_isSymm sec42C1_det_ne_zero sec42P1_ne_zero sec42P2_ne_zero
      sec42P1_isOnConic_C1 sec42P2_isOnConic_C1 sec42P_pairwise_ne.1
  have hH_eq : canonicalParabolaFrame C₁C p₁C p₂C p₃C = HC := by
    rw [canonicalParabolaFrame_map_ofReal sec42C1 sec42P1 sec42P2 sec42P3 hdetp,
      canonicalParabolaFrame_sec42_eq]
  have hHC : HC.det ≠ 0 := by
    have hHnz : sec42H.det ≠ 0 := by
      rw [← canonicalParabolaFrame_sec42_eq]
      exact canonicalParabolaFrame_det_ne_zero (by norm_num) sec42C1_isSymm sec42C1_det_ne_zero
        sec42P1_ne_zero sec42P2_ne_zero sec42P3_ne_zero sec42P1_isOnConic_C1
        sec42P2_isOnConic_C1 sec42P3_isOnConic_C1 sec42P_pairwise_ne.1
        sec42P_pairwise_ne.2.1 sec42P_pairwise_ne.2.2
    dsimp only [HC]; rw [matrix_map_ofReal_det]; exact Complex.ofReal_ne_zero.mpr hHnz
  refine ⟨hp₁C, hp₂C, hp₃C, matrix_map_ofReal_isSymm sec42C1_isSymm,
    (by dsimp only [C₁C]; rw [matrix_map_ofReal_det]
        exact Complex.ofReal_ne_zero.mpr sec42C1_det_ne_zero),
    matrix_map_ofReal_isSymm sec42C2_isSymm,
    (by dsimp only [C₂C]; rw [matrix_map_ofReal_det]
        exact Complex.ofReal_ne_zero.mpr sec42C2_det_ne_zero),
    hHC, (isOnConic_map_ofReal_iff _ _).mpr sec42P1_isOnConic_C1,
    (isOnConic_map_ofReal_iff _ _).mpr sec42P2_isOnConic_C1,
    (isOnConic_map_ofReal_iff _ _).mpr sec42P3_isOnConic_C1,
    hpair sec42P1_ne_zero sec42P2_ne_zero sec42P_pairwise_ne.1,
    hpair sec42P1_ne_zero sec42P3_ne_zero sec42P_pairwise_ne.2.1,
    hpair sec42P2_ne_zero sec42P3_ne_zero sec42P_pairwise_ne.2.2,
    (isOnConic_map_ofReal_iff _ _).mpr sec42P1_isOnConic_C2,
    (by dsimp only [C₂C, C₁C, p₁C]
        rw [polarLine_map_ofReal, polarLine_map_ofReal, sec42_polarLine_tangency]; ext i; simp),
    hH_eq, (by dsimp only [HC, C₂C]; rw [matrix_map_ofReal_conj, sec42_congruence_C2])⟩

/-- Complete complex intersection of `sec42C1.map ((↑) : ℝ → ℂ)` and `sec42C2.map ((↑) : ℝ → ℂ)`:
the real tangency point `[sec42P1]` together with the two distinct complex-conjugate intersections
arising from `sec42ComplexPlusRoot` and `sec42ComplexMinusRoot`. -/
theorem sec42_complex_inter_eq :
    let C₁C := sec42C1.map ((↑) : ℝ → ℂ)
    let C₂C := sec42C2.map ((↑) : ℝ → ℂ)
    let p₁C : Fin 3 → ℂ := fun i ↦ (sec42P1 i : ℂ)
    let HC := sec42H.map ((↑) : ℝ → ℂ)
    ∃ (hp₁C : p₁C ≠ 0) (hHC : HC.det ≠ 0),
      let qp := Projectivization.mk ℂ (canonicalIntersectionPoint HC sec42ComplexPlusRoot)
        (canonicalIntersectionPoint_ne_zero hHC _)
      let qm := Projectivization.mk ℂ (canonicalIntersectionPoint HC sec42ComplexMinusRoot)
        (canonicalIntersectionPoint_ne_zero hHC _)
      qp ≠ qm ∧ qp ≠ Projectivization.mk ℂ p₁C hp₁C ∧ qm ≠ Projectivization.mk ℂ p₁C hp₁C ∧
        ProjectiveConicSet C₁C ∩ ProjectiveConicSet C₂C =
          {Projectivization.mk ℂ p₁C hp₁C, qp, qm} := by
  intro C₁C C₂C p₁C HC
  let p₂C : Fin 3 → ℂ := fun i ↦ (sec42P2 i : ℂ)
  let p₃C : Fin 3 → ℂ := fun i ↦ (sec42P3 i : ℂ)
  obtain ⟨hp₁C, hp₂C, hp₃C, hsym1, hdet1, hsym2, _, hHC, h1, h2, h3, h12, h13, h23, hp1_C2,
    htan, hH_eq, hC2'⟩ := sec42_complex_setup
  let qp := Projectivization.mk ℂ (canonicalIntersectionPoint HC sec42ComplexPlusRoot)
    (canonicalIntersectionPoint_ne_zero hHC _)
  let qm := Projectivization.mk ℂ (canonicalIntersectionPoint HC sec42ComplexMinusRoot)
    (canonicalIntersectionPoint_ne_zero hHC _)
  have hae : conicCoeffA (HCᵀ * C₂C * HC) + conicCoeffE (HCᵀ * C₂C * HC) = 7680 := by
    rw [hC2', conicCoeffA_def, conicCoeffE_def]; simp; norm_num
  have hD : conicCoeffD (HCᵀ * C₂C * HC) = -7680 := by
    rw [hC2', conicCoeffD_def]; simp; norm_num
  have hF : conicCoeffF (HCᵀ * C₂C * HC) = ((2520 + 200 * Real.sqrt 5 : ℝ) : ℂ) := by
    rw [hC2', conicCoeffF_def]; simp
  have hdisc_eq : conicCoeffD (HCᵀ * C₂C * HC) ^ 2 - 4 * conicCoeffF (HCᵀ * C₂C * HC) *
      (conicCoeffA (HCᵀ * C₂C * HC) + conicCoeffE (HCᵀ * C₂C * HC)) =
      -(((640 * Real.sqrt (15 * (3 + Real.sqrt 5)) : ℝ) : ℂ) ^ 2) := by
    have hpos : 0 ≤ 15 * (3 + Real.sqrt 5) := by
      have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5; positivity
    have hnum : (-7680 : ℝ) ^ 2 - 4 * (2520 + 200 * Real.sqrt 5) * 7680 =
        -(640 * Real.sqrt (15 * (3 + Real.sqrt 5))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hpos]; ring
    have heq1 : conicCoeffD (HCᵀ * C₂C * HC) ^ 2 - 4 * conicCoeffF (HCᵀ * C₂C * HC) *
        (conicCoeffA (HCᵀ * C₂C * HC) + conicCoeffE (HCᵀ * C₂C * HC)) =
        (((-7680 : ℝ) ^ 2 - 4 * (2520 + 200 * Real.sqrt 5) * 7680 : ℝ) : ℂ) := by
      rw [hae, hD, hF]; push_cast; ring
    rw [heq1, hnum]; push_cast; ring
  have hsqrt_disc : Complex.sqrt (conicCoeffD (HCᵀ * C₂C * HC) ^ 2 -
      4 * conicCoeffF (HCᵀ * C₂C * HC) *
        (conicCoeffA (HCᵀ * C₂C * HC) + conicCoeffE (HCᵀ * C₂C * HC))) =
      ((640 * Real.sqrt (15 * (3 + Real.sqrt 5)) : ℝ) : ℂ) * Complex.I := by
    rw [hdisc_eq]; exact complex_sqrt_neg_real_sq (by positivity)
  have hplus : singleTangencyPlusRoot (HCᵀ * C₂C * HC) = sec42ComplexPlusRoot := by
    rw [singleTangencyPlusRoot_def, hsqrt_disc, hae, hD, sec42ComplexPlusRoot_def]; push_cast; ring
  have hminus : singleTangencyMinusRoot (HCᵀ * C₂C * HC) = sec42ComplexMinusRoot := by
    rw [singleTangencyMinusRoot_def, hsqrt_disc, hae, hD, sec42ComplexMinusRoot_def]
    push_cast; ring
  have hroot_ne : sec42ComplexPlusRoot ≠ sec42ComplexMinusRoot := fun h ↦ by
    have him := congrArg Complex.im h
    rw [sec42ComplexPlusRoot_def, sec42ComplexMinusRoot_def] at him
    simp only [Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im, zero_div,
      Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.div_ofNat_re, Complex.ofReal_re, Complex.ofReal_im] at him
    have : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    have hpos : 0 < Real.sqrt (15 * (3 + Real.sqrt 5)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hHdet : (canonicalParabolaFrame C₁C p₁C p₂C p₃C).det ≠ 0 :=
    canonicalParabolaFrame_det_ne_zero (by norm_num) hsym1 hdet1 hp₁C hp₂C hp₃C h1 h2 h3
      h12 h13 h23
  have hp_base : Projectivization.mk ℂ
      (canonicalIntersectionPoint (canonicalParabolaFrame C₁C p₁C p₂C p₃C) sec42ComplexPlusRoot)
      (canonicalIntersectionPoint_ne_zero hHdet _) = qp :=
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by rw [one_smul, hH_eq]⟩
  have hm_base : Projectivization.mk ℂ
      (canonicalIntersectionPoint (canonicalParabolaFrame C₁C p₁C p₂C p₃C) sec42ComplexMinusRoot)
      (canonicalIntersectionPoint_ne_zero hHdet _) = qm :=
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by rw [one_smul, hH_eq]⟩
  have hqp_p1 : qp ≠ Projectivization.mk ℂ p₁C hp₁C := by
    rw [← hp_base]
    exact canonicalIntersectionPoint_mk_ne_p1 (by norm_num) hsym1 hdet1 hp₁C hp₂C hp₃C h1 h2 h3
      h12 h13 h23 sec42ComplexPlusRoot
  have hqm_p1 : qm ≠ Projectivization.mk ℂ p₁C hp₁C := by
    rw [← hm_base]
    exact canonicalIntersectionPoint_mk_ne_p1 (by norm_num) hsym1 hdet1 hp₁C hp₂C hp₃C h1 h2 h3
      h12 h13 h23 sec42ComplexMinusRoot
  refine ⟨hp₁C, hHC, fun h ↦ hroot_ne (canonicalIntersectionPoint_mk_injective hHC h),
    hqp_p1, hqm_p1, ?_⟩
  ext q
  have hmem := mem_projectiveConicSet_inter_singleTangency_complex_iff hsym1 hdet1 hsym2
    hp₁C hp₂C hp₃C h1 h2 h3 h12 h13 h23 hp1_C2 htan (by rw [hH_eq, hae]; norm_num) q
  dsimp only at hmem
  have hp_mk : Projectivization.mk ℂ
      (canonicalIntersectionPoint (canonicalParabolaFrame C₁C p₁C p₂C p₃C)
        (singleTangencyPlusRoot ((canonicalParabolaFrame C₁C p₁C p₂C p₃C)ᵀ * C₂C *
          canonicalParabolaFrame C₁C p₁C p₂C p₃C)))
      (canonicalIntersectionPoint_ne_zero hHdet _) = qp :=
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by rw [one_smul, hH_eq, hplus]⟩
  have hm_mk : Projectivization.mk ℂ
      (canonicalIntersectionPoint (canonicalParabolaFrame C₁C p₁C p₂C p₃C)
        (singleTangencyMinusRoot ((canonicalParabolaFrame C₁C p₁C p₂C p₃C)ᵀ * C₂C *
          canonicalParabolaFrame C₁C p₁C p₂C p₃C)))
      (canonicalIntersectionPoint_ne_zero hHdet _) = qm :=
    (Projectivization.mk_eq_mk_iff _ _ _ _ _).mpr ⟨1, by rw [one_smul, hH_eq, hminus]⟩
  rw [hp_mk, hm_mk] at hmem
  rw [hmem]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; rfl

/-- Over $\mathbb{C}$, the lifted touching conics `sec42C1.map ((↑) : ℝ → ℂ)` and
`sec42C2.map ((↑) : ℝ → ℂ)` admit no common self-polar triangle. -/
theorem sec42_complex_no_common_selfPolar :
    ¬ ∃ q₀ q₁ q₂ : Fin 3 → ℂ,
      IsSelfPolarTriangle (sec42C1.map ((↑) : ℝ → ℂ)) q₀ q₁ q₂ ∧
        IsSelfPolarTriangle (sec42C2.map ((↑) : ℝ → ℂ)) q₀ q₁ q₂ := by
  obtain ⟨hp₁C, hp₂C, hp₃C, hsym1, hdet1, hsym2, hdet2, _, h1, h2, h3, h12, h13, h23, hp1_C2,
    htan, hH_eq, hC2'⟩ := sec42_complex_setup
  refine singleTangency_no_common_selfPolar_triangle (by norm_num) hsym1 hdet1 hsym2 hdet2
    hp₁C hp₂C hp₃C h1 h2 h3 h12 h13 h23 hp1_C2 htan ?_
  rw [hH_eq, hC2', conicCoeffA_def, conicCoeffE_def, conicCoeffD_def, conicCoeffF_def]
  simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val]
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hc := Complex.ofReal_ne_zero.mpr (by nlinarith :
    (-7680 : ℝ) ^ 2 - 4 * (2520 + 200 * Real.sqrt 5) * (2880 + (2400 + 2400)) ≠ 0)
  convert hc using 1; push_cast; ring

end Section42TouchingConics

end Papers.arxiv_2403_08953
