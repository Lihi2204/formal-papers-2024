module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared L. Aurentz, Behnam Hashemi, "The
   Laurent-Horner method for validated evaluation of Chebyshev expansions", arXiv:2409.14952,
   https://arxiv.org/abs/2409.14952, DOI: https://doi.org/10.1016/j.aml.2019.106113. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Papers.arxiv_2409_14952.SpectralClenshaw

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Joukowski Map, Bernstein Ellipses, and the Chebyshev–Laurent Representation

Formalization of the Joukowski conformal geometry, unit-circle Chebyshev–Laurent identities,
conversion of finite Chebyshev expansions to Laurent polynomials, and eigenvector-avoiding
spectral cancellation from Section 2 of Jared L. Aurentz and Behnam Hashemi,
*The Laurent-Horner method for validated evaluation of Chebyshev expansions*
(`AML_AML-D-19-01680.tex`, `arXiv:2409.14952`):

1. **Joukowski conformality, Bernstein ellipses, and unit-circle fibers**: explicit complex
   derivative `hasDerivAt_joukowsky` and nonvanishing `deriv_joukowsky_ne_zero` on
   `ℂ \ {0, 1, -1}` (with critical points at `±1`), mapping of the unit circle to `[-1, 1]`,
   mapping of origin-centered circles `‖z‖ = r` (`r > 0, r ≠ 1`) onto Bernstein ellipses (and
   inclusion in `Complex.bernsteinEllipse ρ` for `1 < r < ρ`), exact 2-to-1 unit-circle fiber
   `{joukowskiUpperRoot x, joukowskiLowerRoot x}` for `x ∈ [-1, 1]` (distinct on `(-1, 1)`,
   coalescing at `±1`), and identification of this fiber with the spectrum of `clenshawCompanion x`.
2. **Chebyshev–Laurent identities and Equation (6)**: on the unit circle `‖z‖ = 1`,
   `T_k(Re z) = (z ^ k + z ^ (-k)) / 2 = (z ^ k + (starRingEnd ℂ z) ^ k) / 2 = Re (z ^ k)`,
   yielding the Laurent expansion
   `p(x) = (1 / 2) ∑ k, c_k (z ^ k + z ^ (-k)) = Re (∑ k, c_k z ^ k)` for both
   `chebyshevExpansionPoly ℝ n c` and `chebyshevSeries (Finset.range (n + 1)) c`, specialized at
   `z = joukowskiUpperRoot x` on `[-1, 1]`.
3. **Eigenvector-avoiding spectral cancellation**: explicit formulas for the transformed forcing
   `transformedForcing` and initial transformed state `transformedState n c x 0` on `(-1, 1)`,
   left evaluation `![1, -x] ᵥ* clenshawEigVec x`, and algebraic cancellation of `V` and `V⁻¹`
   between the transformed Clenshaw iteration and the Laurent representation.

## Main declarations

* Joukowski conformality and Bernstein ellipses: `Polynomial.Chebyshev.hasDerivAt_joukowsky`,
  `Polynomial.Chebyshev.deriv_joukowsky`, `Polynomial.Chebyshev.deriv_joukowsky_ne_zero`,
  `Polynomial.Chebyshev.deriv_joukowsky_one`, `Polynomial.Chebyshev.deriv_joukowsky_neg_one`,
  `Polynomial.Chebyshev.joukowsky_eq_re_of_norm_eq_one`,
  `Polynomial.Chebyshev.joukowski_circle_bernstein_equation`,
  `Polynomial.Chebyshev.joukowski_mem_bernsteinEllipse_of_norm_eq`.
* Unit-circle fibers and companion spectrum:
  `Polynomial.Chebyshev.joukowski_joukowskiUpperRoot`,
  `Polynomial.Chebyshev.joukowski_joukowskiLowerRoot`,
  `Polynomial.Chebyshev.joukowski_eq_ofReal_iff`,
  `Polynomial.Chebyshev.joukowski_unit_circle_fiber`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_ne_lowerRoot`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_one`, `Polynomial.Chebyshev.joukowskiLowerRoot_one`,
  `Polynomial.Chebyshev.joukowskiUpperRoot_neg_one`,
  `Polynomial.Chebyshev.joukowskiLowerRoot_neg_one`,
  `Polynomial.Chebyshev.spectrum_clenshawCompanion`.
* Chebyshev–Laurent identities and Equation (6):
  `Polynomial.Chebyshev.eval_chebyshevT_eq_half_zpow_add_inv`,
  `Polynomial.Chebyshev.eval_chebyshevT_eq_half_pow_add_conj`,
  `Polynomial.Chebyshev.eval_chebyshevT_eq_re_pow`,
  `Polynomial.Chebyshev.chebyshevExpansion_eq_half_laurent_sum`,
  `Polynomial.Chebyshev.chebyshevExpansion_eq_re_laurent_sum`,
  `Polynomial.Chebyshev.chebyshevSeries_eq_re_laurent_sum`,
  `Polynomial.Chebyshev.chebyshevSeries_eq_re_laurent_upperRoot`.
* Eigenvector-avoiding spectral cancellation:
  `Polynomial.Chebyshev.transformedForcing_eq_smul`,
  `Polynomial.Chebyshev.transformedState_zero_eq`,
  `Polynomial.Chebyshev.vecMul_clenshawEigVec_one_neg`,
  `Polynomial.Chebyshev.eigenvector_avoiding_cancellation`,
  `Polynomial.Chebyshev.joukowski_chebyshev_witness`.

## Source correspondence

* `AML_AML-D-19-01680.tex` (`arXiv:2409.14952`), Section 2:
  - Joukowski conformality, Bernstein ellipses, unit-circle mapping, 2-to-1 fiber, and companion
    eigenvalues (`lines 150–156`): `Polynomial.Chebyshev.hasDerivAt_joukowsky`,
    `Polynomial.Chebyshev.deriv_joukowsky_ne_zero`,
    `Polynomial.Chebyshev.joukowsky_eq_re_of_norm_eq_one`,
    `Polynomial.Chebyshev.joukowski_circle_bernstein_equation`,
    `Polynomial.Chebyshev.joukowski_mem_bernsteinEllipse_of_norm_eq`,
    `Polynomial.Chebyshev.joukowski_eq_ofReal_iff`,
    `Polynomial.Chebyshev.joukowski_unit_circle_fiber`,
    `Polynomial.Chebyshev.joukowskiUpperRoot_ne_lowerRoot`,
    `Polynomial.Chebyshev.spectrum_clenshawCompanion`.
  - Unit-circle Chebyshev–Laurent identity (`lines 158–167`):
    `Polynomial.Chebyshev.eval_chebyshevT_eq_half_zpow_add_inv`,
    `Polynomial.Chebyshev.eval_chebyshevT_eq_half_pow_add_conj`,
    `Polynomial.Chebyshev.eval_chebyshevT_eq_re_pow`.
  - Equation (6) (`\label{LaurExpand: eq}`, `lines 167–172`):
    `Polynomial.Chebyshev.chebyshevExpansion_eq_half_laurent_sum`,
    `Polynomial.Chebyshev.chebyshevExpansion_eq_re_laurent_sum`,
    `Polynomial.Chebyshev.chebyshevSeries_eq_re_laurent_sum`,
    `Polynomial.Chebyshev.chebyshevSeries_eq_re_laurent_upperRoot`.
  - Eigenvector-avoiding spectral cancellation (`line 184`):
    `Polynomial.Chebyshev.transformedForcing_eq_smul`,
    `Polynomial.Chebyshev.transformedState_zero_eq`,
    `Polynomial.Chebyshev.vecMul_clenshawEigVec_one_neg`,
    `Polynomial.Chebyshev.eigenvector_avoiding_cancellation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_14952

noncomputable section

open Polynomial.Chebyshev
open scoped Matrix

/-! ### Section 1: Joukowski Conformality, Bernstein Ellipses, and Unit-Circle Fibers -/

section JoukowskiGeometry

/-- Complex derivative of `Complex.joukowsky` at every nonzero `z : ℂ`:
`HasDerivAt Complex.joukowsky ((1 - (z ^ 2)⁻¹) / 2) z`. -/
theorem hasDerivAt_joukowsky {z : ℂ} (hz : z ≠ 0) :
    HasDerivAt Complex.joukowsky ((1 - (z ^ 2)⁻¹) / 2) z := by
  have hfn : Complex.joukowsky = fun w : ℂ ↦ (w + w⁻¹) / 2 :=
    _root_.funext fun w ↦ Complex.joukowsky_def w
  rw [hfn, sub_eq_add_neg]
  exact HasDerivAt.div_const (HasDerivAt.add (hasDerivAt_id z) (hasDerivAt_inv hz)) 2

/-- Closed-form derivative `deriv Complex.joukowsky z = (1 - (z ^ 2)⁻¹) / 2` for `z ≠ 0`. -/
theorem deriv_joukowsky {z : ℂ} (hz : z ≠ 0) :
    deriv Complex.joukowsky z = (1 - (z ^ 2)⁻¹) / 2 :=
  (hasDerivAt_joukowsky hz).deriv

/-- Nonvanishing complex derivative of `Complex.joukowsky` on `ℂ \ {0, 1, -1}`, confirming
conformality away from `{0, 1, -1}`. -/
theorem deriv_joukowsky_ne_zero {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (hzn1 : z ≠ -1) :
    deriv Complex.joukowsky z ≠ 0 := by
  rw [deriv_joukowsky hz0]
  intro h
  have h1 : (1 - (z ^ 2)⁻¹ : ℂ) = 0 := by linear_combination 2 * h
  have hinv : (z ^ 2)⁻¹ = 1 := by linear_combination -h1
  have hsq : z ^ 2 = 1 := inv_eq_one.mp hinv
  rcases sq_eq_one_iff.mp hsq with rfl | rfl
  · exact hz1 rfl
  · exact hzn1 rfl

/-- The complex derivative of `Complex.joukowsky` vanishes at `z = 1`. -/
theorem deriv_joukowsky_one : deriv Complex.joukowsky 1 = 0 := by
  rw [deriv_joukowsky one_ne_zero]
  norm_num

/-- The complex derivative of `Complex.joukowsky` vanishes at `z = -1`. -/
theorem deriv_joukowsky_neg_one : deriv Complex.joukowsky (-1) = 0 := by
  rw [deriv_joukowsky (by norm_num)]
  norm_num

/-- On the unit circle `‖z‖ = 1`, `Complex.joukowsky z = (z.re : ℂ)` and
`z.re ∈ Set.Icc (-1 : ℝ) 1`. -/
theorem joukowsky_eq_re_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.joukowsky z = (z.re : ℂ) ∧ z.re ∈ Set.Icc (-1 : ℝ) 1 := by
  have hnsq : Complex.normSq z = 1 := by rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  refine ⟨?_, abs_le.mp (hz ▸ Complex.abs_re_le_norm z)⟩
  apply Complex.ext
  · simp [Complex.joukowsky_def, Complex.inv_re, hnsq]
  · simp [Complex.joukowsky_def, Complex.inv_im, hnsq]

/-- For `r > 0` with `r ≠ 1`, `Complex.joukowsky` maps the circle `‖z‖ = r` onto the ellipse with
semi-axes `Complex.bernsteinSemiMajor r` and `Complex.bernsteinSemiMinor r`. -/
theorem joukowski_circle_bernstein_equation {r : ℝ} {z : ℂ}
    (hr_pos : 0 < r) (hr_ne : r ≠ 1) (hz : ‖z‖ = r) :
    ((Complex.joukowsky z).re / Complex.bernsteinSemiMajor r) ^ 2 +
        ((Complex.joukowsky z).im / Complex.bernsteinSemiMinor r) ^ 2 = 1 := by
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hnsq : Complex.normSq z = r ^ 2 := by rw [Complex.normSq_eq_norm_sq, hz]
  have hnormsq_parts : z.re ^ 2 + z.im ^ 2 = r ^ 2 := by
    rw [← hnsq, Complex.normSq_apply]
    ring
  have ha_ne : Complex.bernsteinSemiMajor r ≠ 0 := (Complex.bernsteinSemiMajor_pos hr_pos).ne'
  have hb_ne : Complex.bernsteinSemiMinor r ≠ 0 := by
    intro h0
    rw [Complex.bernsteinSemiMinor_def] at h0
    have hsub : r - r⁻¹ = 0 := by linarith
    have hsq : r ^ 2 = 1 := by
      have hm := mul_inv_cancel₀ hr0
      linear_combination r * hsub + hm
    rcases sq_eq_one_iff.mp hsq with rfl | hneg
    · exact hr_ne rfl
    · linarith
  have hre : (Complex.joukowsky z).re = Complex.bernsteinSemiMajor r * (z.re / r) := by
    rw [Complex.joukowsky_def, Complex.bernsteinSemiMajor_def]
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.inv_re, hnsq]
    field_simp
  have him : (Complex.joukowsky z).im = Complex.bernsteinSemiMinor r * (z.im / r) := by
    rw [Complex.joukowsky_def, Complex.bernsteinSemiMinor_def]
    simp only [Complex.div_ofNat_im, Complex.add_im, Complex.inv_im, hnsq]
    field_simp
    ring
  rw [hre, him, mul_div_cancel_left₀ _ ha_ne, mul_div_cancel_left₀ _ hb_ne, div_pow, div_pow,
    ← add_div, hnormsq_parts, div_self (pow_ne_zero 2 hr0)]

/-- Any circle `‖z‖ = r` with `1 < r < ρ` maps into the open Bernstein ellipse
`Complex.bernsteinEllipse ρ`. -/
theorem joukowski_mem_bernsteinEllipse_of_norm_eq {r ρ : ℝ} {z : ℂ}
    (hr : 1 < r) (hrρ : r < ρ) (hz : ‖z‖ = r) :
    Complex.joukowsky z ∈ Complex.bernsteinEllipse ρ := by
  have hρ : 1 < ρ := hr.trans hrρ
  have hinv : ρ⁻¹ < r := (inv_lt_one_of_one_lt₀ hρ).trans hr
  exact Complex.joukowsky_mem_bernsteinEllipse (hz ▸ hinv) (hz ▸ hrρ)

/-- For `x ∈ [-1, 1]`, `Complex.joukowsky (joukowskiUpperRoot x) = (x : ℂ)`. -/
theorem joukowski_joukowskiUpperRoot {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Complex.joukowsky (joukowskiUpperRoot x) = (x : ℂ) := by
  have hinv : (joukowskiUpperRoot x)⁻¹ = joukowskiLowerRoot x :=
    inv_eq_of_mul_eq_one_right (joukowskiUpperRoot_mul_lowerRoot hx)
  rw [Complex.joukowsky_def, hinv, joukowskiUpperRoot_add_lowerRoot]
  ring

/-- For `x ∈ [-1, 1]`, `Complex.joukowsky (joukowskiLowerRoot x) = (x : ℂ)`. -/
theorem joukowski_joukowskiLowerRoot {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Complex.joukowsky (joukowskiLowerRoot x) = (x : ℂ) := by
  have hinv : (joukowskiLowerRoot x)⁻¹ = joukowskiUpperRoot x :=
    inv_eq_of_mul_eq_one_right ((mul_comm _ _).trans (joukowskiUpperRoot_mul_lowerRoot hx))
  rw [Complex.joukowsky_def, hinv, add_comm, joukowskiUpperRoot_add_lowerRoot]
  ring

/-- Characterization of the Joukowski preimages of `x ∈ [-1, 1]` on `ℂ \ {0}`:
`Complex.joukowsky z = (x : ℂ) ↔ z = joukowskiUpperRoot x ∨ z = joukowskiLowerRoot x`. -/
theorem joukowski_eq_ofReal_iff {z : ℂ} (hz : z ≠ 0) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    Complex.joukowsky z = (x : ℂ) ↔ z = joukowskiUpperRoot x ∨ z = joukowskiLowerRoot x := by
  have hup0 : joukowskiUpperRoot x ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_joukowskiUpperRoot hx).symm ▸ one_ne_zero)
  rw [← joukowski_joukowskiUpperRoot hx, Complex.joukowsky_eq_joukowsky_iff hz hup0]
  refine or_congr_right ?_
  have hprod : joukowskiLowerRoot x * joukowskiUpperRoot x = 1 :=
    (mul_comm _ _).trans (joukowskiUpperRoot_mul_lowerRoot hx)
  constructor
  · intro hmul
    exact mul_right_cancel₀ hup0 (hmul.trans hprod.symm)
  · rintro rfl
    exact hprod

/-- On the unit circle, the fiber of `Complex.joukowsky` over `x ∈ [-1, 1]` equals
`{joukowskiUpperRoot x, joukowskiLowerRoot x}`. -/
theorem joukowski_unit_circle_fiber {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    {z : ℂ | ‖z‖ = 1 ∧ Complex.joukowsky z = (x : ℂ)} =
      {joukowskiUpperRoot x, joukowskiLowerRoot x} := by
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hz1, hJ⟩
    have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
    exact (joukowski_eq_ofReal_iff hz0 hx).mp hJ
  · rintro (rfl | rfl)
    · exact ⟨norm_joukowskiUpperRoot hx, joukowski_joukowskiUpperRoot hx⟩
    · exact ⟨norm_joukowskiLowerRoot hx, joukowski_joukowskiLowerRoot hx⟩

/-- For `x ∈ (-1, 1)`, the two unit-circle inverse Joukowski branches are distinct, yielding an
exact 2-to-1 correspondence on `(-1, 1)`. -/
theorem joukowskiUpperRoot_ne_lowerRoot {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    joukowskiUpperRoot x ≠ joukowskiLowerRoot x := by
  intro h
  have him := congrArg Complex.im h
  simp only [joukowskiUpperRoot_im, joukowskiLowerRoot_im] at him
  have hpos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])
  linarith

/-- At `x = 1`, the upper inverse Joukowski branch coalesces to `1`. -/
@[simp]
theorem joukowskiUpperRoot_one : joukowskiUpperRoot 1 = 1 := by
  apply Complex.ext <;> simp

/-- At `x = 1`, the lower inverse Joukowski branch coalesces to `1`. -/
@[simp]
theorem joukowskiLowerRoot_one : joukowskiLowerRoot 1 = 1 := by
  apply Complex.ext <;> simp

/-- At `x = -1`, the upper inverse Joukowski branch coalesces to `-1`. -/
@[simp]
theorem joukowskiUpperRoot_neg_one : joukowskiUpperRoot (-1) = -1 := by
  apply Complex.ext <;> simp

/-- At `x = -1`, the lower inverse Joukowski branch coalesces to `-1`. -/
@[simp]
theorem joukowskiLowerRoot_neg_one : joukowskiLowerRoot (-1) = -1 := by
  apply Complex.ext <;> simp

/-- For `x ∈ [-1, 1]`, the complex spectrum of the Clenshaw companion matrix `clenshawCompanion x`
equals `{joukowskiUpperRoot x, joukowskiLowerRoot x}`. -/
theorem spectrum_clenshawCompanion {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    spectrum ℂ ((clenshawCompanion x).map Complex.ofRealHom) =
      {joukowskiUpperRoot x, joukowskiLowerRoot x} := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := (clenshawCompanion x).map Complex.ofRealHom
  have htr : A.trace = joukowskiUpperRoot x + joukowskiLowerRoot x := by
    rw [Matrix.trace_fin_two, joukowskiUpperRoot_add_lowerRoot]
    simp only [A, Matrix.map_apply, Complex.ofRealHom_eq_coe, clenshawCompanion_00,
      clenshawCompanion_11, Complex.ofReal_zero, add_zero]
    push_cast
    rfl
  have hdet : A.det = joukowskiUpperRoot x * joukowskiLowerRoot x := by
    rw [Matrix.det_fin_two, joukowskiUpperRoot_mul_lowerRoot hx]
    simp [A]
  have hchar : A.charpoly =
      (Polynomial.X - Polynomial.C (joukowskiUpperRoot x)) *
        (Polynomial.X - Polynomial.C (joukowskiLowerRoot x)) := by
    rw [Matrix.charpoly_fin_two, htr, hdet]
    simp only [map_add, map_mul]
    ring
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, hchar]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]

end JoukowskiGeometry

/-! ### Section 2: Unit-Circle Chebyshev–Laurent Identity and Equation (6) -/

section ChebyshevLaurent

/-- Unit-circle Chebyshev–Laurent identity for `k : ℤ`: when `‖z‖ = 1`,
`((T ℝ k).eval z.re : ℂ) = (z ^ k + z ^ (-k)) / 2`. -/
theorem eval_chebyshevT_eq_half_zpow_add_inv {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) :
    (((T ℝ k).eval z.re : ℝ) : ℂ) = (z ^ k + z ^ (-k)) / 2 := by
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
  have hre : (z.re : ℂ) = Complex.joukowsky z := (joukowsky_eq_re_of_norm_eq_one hz).1.symm
  have halg := algebraMap_eval_T (R := ℝ) (R' := ℂ) z.re k
  simp only [Complex.coe_algebraMap] at halg
  rw [halg, hre]
  exact Complex.eval_chebyshevT_joukowsky hz0 k

/-- Unit-circle conjugate Chebyshev–Laurent identity for `k : ℕ`: when `‖z‖ = 1`,
`((T ℝ (k : ℤ)).eval z.re : ℂ) = (z ^ k + (starRingEnd ℂ z) ^ k) / 2`. -/
theorem eval_chebyshevT_eq_half_pow_add_conj {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    (((T ℝ (k : ℤ)).eval z.re : ℝ) : ℂ) = (z ^ k + (starRingEnd ℂ z) ^ k) / 2 := by
  have hnsq : (Complex.normSq z : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hmul : z * starRingEnd ℂ z = 1 := (Complex.mul_conj z).trans hnsq
  have hinv : z⁻¹ = starRingEnd ℂ z := inv_eq_of_mul_eq_one_right hmul
  rw [eval_chebyshevT_eq_half_zpow_add_inv hz (k : ℤ), zpow_natCast, zpow_neg, zpow_natCast,
    ← inv_pow, hinv]

/-- Unit-circle real-part Chebyshev–Laurent identity for `k : ℕ`: when `‖z‖ = 1`,
`(T ℝ (k : ℤ)).eval z.re = (z ^ k).re`. -/
theorem eval_chebyshevT_eq_re_pow {z : ℂ} (hz : ‖z‖ = 1) (k : ℕ) :
    (T ℝ (k : ℤ)).eval z.re = (z ^ k).re := by
  apply Complex.ofReal_injective
  rw [eval_chebyshevT_eq_half_pow_add_conj hz k, ← map_pow (starRingEnd ℂ) z k,
    ← Complex.re_eq_add_conj]

/-- Laurent polynomial identity (Eq. (6)) on the unit circle `‖z‖ = 1`:
`((chebyshevExpansionPoly ℝ n c).eval z.re : ℂ) = (1 / 2) * ∑ k, c_k (z ^ k + z ^ (-k))`. -/
theorem chebyshevExpansion_eq_half_laurent_sum (n : ℕ) (c : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (((chebyshevExpansionPoly ℝ n c).eval z.re : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ∑ k ∈ Finset.range (n + 1), (c k : ℂ) * (z ^ (k : ℤ) + z ^ (-(k : ℤ))) := by
  rw [eval_chebyshevExpansionPoly, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Complex.ofReal_mul, eval_chebyshevT_eq_half_zpow_add_inv hz (k : ℤ)]
  ring

/-- Real-part Laurent representation (Eq. (6)) on the unit circle `‖z‖ = 1`:
`(chebyshevExpansionPoly ℝ n c).eval z.re = (∑ k, c_k * z ^ k).re`. -/
theorem chebyshevExpansion_eq_re_laurent_sum (n : ℕ) (c : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    (chebyshevExpansionPoly ℝ n c).eval z.re =
      (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k).re := by
  rw [eval_chebyshevExpansionPoly, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_chebyshevT_eq_re_pow hz k, Complex.re_ofReal_mul]

/-- Real-part Laurent representation (Eq. (6)) for `chebyshevSeries` at `z.re` when `‖z‖ = 1`. -/
theorem chebyshevSeries_eq_re_laurent_sum (n : ℕ) (c : ℕ → ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    chebyshevSeries (Finset.range (n + 1)) c z.re =
      (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * z ^ k).re := by
  rw [← eval_chebyshevExpansionPoly_real_eq_chebyshevSeries,
    chebyshevExpansion_eq_re_laurent_sum n c hz]

/-- Real-part Laurent representation (Eq. (6)) for `chebyshevSeries` on `[-1, 1]` using the
upper unit-circle inverse Joukowski branch `joukowskiUpperRoot x`. -/
theorem chebyshevSeries_eq_re_laurent_upperRoot (n : ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    chebyshevSeries (Finset.range (n + 1)) c x =
      (∑ k ∈ Finset.range (n + 1), (c k : ℂ) * joukowskiUpperRoot x ^ k).re := by
  simpa [joukowskiUpperRoot_re] using
    chebyshevSeries_eq_re_laurent_sum n c (norm_joukowskiUpperRoot hx)

end ChebyshevLaurent

/-! ### Section 3: Eigenvector-Avoiding Spectral Cancellation (Eq. (5) → Eq. (6)) -/

section SpectralCancellation

/-- Explicit closed form of the transformed forcing vector `transformedForcing c x k` on
`(-1, 1)`: `(-i / (2 * √(1 - x ^ 2))) • ![c_k, -c_k]`. -/
theorem transformedForcing_eq_smul (c : ℕ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (k : ℕ) :
    transformedForcing c x k =
      (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) • ![(c k : ℂ), -(c k : ℂ)] := by
  rw [transformedForcing_def, inv_clenshawEigVec_eq hx]
  ext i
  fin_cases i
  · simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, neg_div]
  · simp [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two, neg_div]

/-- Explicit closed form of the initial transformed Clenshaw state vector `transformedState n c x 0`
on `(-1, 1)` via diagonalized companion powers:
`(-i / (2 * √(1 - x ^ 2))) • ![∑ k, c_k z_+ ^ k, -∑ k, c_k z_- ^ k]`. -/
theorem transformedState_zero_eq (n : ℕ) (c : ℕ → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    transformedState n c x 0 =
      (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) •
        ![∑ k ∈ Finset.range (n + 1), (c k : ℂ) * joukowskiUpperRoot x ^ k,
          -∑ k ∈ Finset.range (n + 1), (c k : ℂ) * joukowskiLowerRoot x ^ k] := by
  let V : Matrix (Fin 2) (Fin 2) ℂ := clenshawEigVec x
  let D : Matrix (Fin 2) (Fin 2) ℂ := clenshawEigDiag x
  let M : Matrix (Fin 2) (Fin 2) ℂ := (clenshawCompanion x).map Complex.ofRealHom
  have hx_icc : x ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hx
  have hunit : IsUnit V := (isUnit_clenshawEigVec_iff hx_icc).mpr hx
  have hdet : IsUnit V.det := V.isUnit_iff_isUnit_det.mp hunit
  have hVinvV : V⁻¹ * V = 1 := Matrix.nonsing_inv_mul V hdet
  have hM : M = V * D * V⁻¹ := clenshawCompanion_eq_eigVec_mul_diag_mul_inv hx
  have hpow : ∀ k : ℕ, V⁻¹ * M ^ k = D ^ k * V⁻¹ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc
        V⁻¹ * M ^ (k + 1) = (V⁻¹ * M) * M ^ k := by rw [pow_succ', ← Matrix.mul_assoc]
        _ = (V⁻¹ * V * D * V⁻¹) * M ^ k := by
          rw [hM, Matrix.mul_assoc V⁻¹ V D, Matrix.mul_assoc V⁻¹ (V * D) V⁻¹]
        _ = D * (V⁻¹ * M ^ k) := by rw [hVinvV, Matrix.one_mul, Matrix.mul_assoc]
        _ = D * (D ^ k * V⁻¹) := by rw [ih]
        _ = D ^ (k + 1) * V⁻¹ := by rw [← Matrix.mul_assoc, ← pow_succ']
  have hstate : (fun i ↦ (clenshawState (R := ℝ) n c x 0 i : ℂ)) =
      ∑ k ∈ Finset.range (n + 1),
        M ^ k *ᵥ (fun j ↦ (clenshawForcing (R := ℝ) c k j : ℂ)) := by
    ext i
    rw [clenshawState_zero_eq_sum_pow (R := ℝ) n c x, Finset.sum_apply, Complex.ofReal_sum,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmap := RingHom.map_mulVec Complex.ofRealHom (clenshawCompanion x ^ k)
      (clenshawForcing (R := ℝ) c k) i
    rw [Complex.ofRealHom_eq_coe] at hmap
    simpa only [M, Matrix.map_pow, Function.comp_def, Complex.ofRealHom_eq_coe] using hmap
  have hsum : transformedState n c x 0 =
      ∑ k ∈ Finset.range (n + 1),
        (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) •
          (D ^ k *ᵥ ![(c k : ℂ), -(c k : ℂ)]) := by
    rw [transformedState_def]
    change V⁻¹ *ᵥ (fun i ↦ (clenshawState (R := ℝ) n c x 0 i : ℂ)) = _
    rw [hstate, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      V⁻¹ *ᵥ (M ^ k *ᵥ (fun j ↦ (clenshawForcing (R := ℝ) c k j : ℂ)))
          = (V⁻¹ * M ^ k) *ᵥ (fun j ↦ (clenshawForcing (R := ℝ) c k j : ℂ)) :=
            Matrix.mulVec_mulVec _ _ _
      _ = (D ^ k * V⁻¹) *ᵥ (fun j ↦ (clenshawForcing (R := ℝ) c k j : ℂ)) := by rw [hpow k]
      _ = D ^ k *ᵥ transformedForcing c x k := by
            rw [← Matrix.mulVec_mulVec, ← transformedForcing_def]
      _ = (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) •
            (D ^ k *ᵥ ![(c k : ℂ), -(c k : ℂ)]) := by
            rw [transformedForcing_eq_smul c hx k, Matrix.mulVec_smul]
  rw [hsum, ← Finset.smul_sum]
  congr 1
  ext i
  rw [Finset.sum_apply]
  have hDk : ∀ k : ℕ,
      D ^ k = Matrix.diagonal (![joukowskiUpperRoot x, joukowskiLowerRoot x] ^ k) :=
    fun k ↦ by
      change clenshawEigDiag x ^ k = _
      rw [clenshawEigDiag_def, Matrix.diagonal_pow]
  fin_cases i
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hDk k, Matrix.mulVec_diagonal]
    simp [mul_comm]
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hDk k, Matrix.mulVec_diagonal]
    simp [mul_comm]

/-- Left multiplication of the output row vector `![1, -x]` with the eigenvector matrix
`clenshawEigVec x`: `![1, -x] ᵥ* clenshawEigVec x = ![i √(1 - x ^ 2), -i √(1 - x ^ 2)]`. -/
theorem vecMul_clenshawEigVec_one_neg (x : ℝ) :
    ![(1 : ℂ), -(x : ℂ)] ᵥ* clenshawEigVec x =
      ![Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ), -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ)] := by
  ext j
  rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j
  · apply Complex.ext <;> simp
  · apply Complex.ext <;> simp

/-- Eigenvector-avoiding spectral cancellation (Eq. (5) → Eq. (6)): on `(-1, 1)`, the scalar
factor `i √(1 - x ^ 2)` in `![1, -x] ᵥ* V` cancels `-i / (2 √(1 - x ^ 2))` in `V⁻¹`, reducing
`![1, -x] ⬝ᵥ (V *ᵥ b̌_0)` directly to the real part of the Laurent polynomial `∑ c_k z_+ ^ k`,
which equals `chebyshevSeries (Finset.range (n + 1)) c x`. -/
theorem eigenvector_avoiding_cancellation (n : ℕ) (c : ℕ → ℝ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    ![(1 : ℂ), -(x : ℂ)] ⬝ᵥ (clenshawEigVec x *ᵥ transformedState n c x 0) =
        ((∑ k ∈ Finset.range (n + 1), (c k : ℂ) * joukowskiUpperRoot x ^ k).re : ℂ) ∧
      (![(1 : ℂ), -(x : ℂ)] ⬝ᵥ (clenshawEigVec x *ᵥ transformedState n c x 0)).re =
        chebyshevSeries (Finset.range (n + 1)) c x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hs_ne : (Real.sqrt (1 - x ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  let sPlus : ℂ := ∑ k ∈ Finset.range (n + 1), (c k : ℂ) * joukowskiUpperRoot x ^ k
  let sMinus : ℂ := ∑ k ∈ Finset.range (n + 1), (c k : ℂ) * joukowskiLowerRoot x ^ k
  have hconj : sMinus = starRingEnd ℂ sPlus := by
    simp only [sMinus, sPlus, map_sum, map_mul, map_pow, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [starRingEnd_apply, star_joukowskiUpperRoot]
  have hmain : ![(1 : ℂ), -(x : ℂ)] ⬝ᵥ (clenshawEigVec x *ᵥ transformedState n c x 0) =
      (sPlus.re : ℂ) := by
    rw [Matrix.dotProduct_mulVec, vecMul_clenshawEigVec_one_neg x,
      transformedState_zero_eq n c hx, dotProduct_smul, dotProduct, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have hcancel :
        (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) *
            (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * sPlus +
              -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * -sMinus) =
          (sPlus + sMinus) / 2 := by
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      field_simp [hs_ne]
      linear_combination -(sPlus + sMinus) * hI2
    change (-Complex.I / (2 * (Real.sqrt (1 - x ^ 2) : ℂ))) *
        (Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * sPlus +
          -Complex.I * (Real.sqrt (1 - x ^ 2) : ℂ) * -sMinus) = (sPlus.re : ℂ)
    rw [hcancel, hconj, ← Complex.re_eq_add_conj]
  exact ⟨hmain, by
    rw [hmain, Complex.ofReal_re,
      chebyshevSeries_eq_re_laurent_upperRoot n c (Set.Ioo_subset_Icc_self hx)]⟩

end SpectralCancellation

/-! ### Section 4: Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness connecting the Bernstein ellipse equation at `r = 2`, the
unit-circle fiber and companion spectrum at `x = 1 / 2`, and the eigenvector-avoiding Laurent
cancellation for the degree-3 Chebyshev expansion `1 + 2 T_1(x) - T_2(x) + 3 T_3(x)`. -/
theorem joukowski_chebyshev_witness :
    ((Complex.joukowsky (2 * Complex.I)).re / Complex.bernsteinSemiMajor 2) ^ 2 +
        ((Complex.joukowsky (2 * Complex.I)).im / Complex.bernsteinSemiMinor 2) ^ 2 = 1 ∧
      Complex.joukowsky (2 * Complex.I) ∈ Complex.bernsteinEllipse 3 ∧
      joukowskiUpperRoot (1 / 2) ≠ joukowskiLowerRoot (1 / 2) ∧
      spectrum ℂ ((clenshawCompanion (1 / 2 : ℝ)).map Complex.ofRealHom) =
        {joukowskiUpperRoot (1 / 2), joukowskiLowerRoot (1 / 2)} ∧
      (let c : ℕ → ℝ := fun k ↦
        if k = 0 then 1 else if k = 1 then 2 else if k = 2 then -1 else if k = 3 then 3 else 0
      (![(1 : ℂ), -((1 / 2 : ℝ) : ℂ)] ⬝ᵥ
          (clenshawEigVec (1 / 2) *ᵥ transformedState 3 c (1 / 2) 0)).re =
        chebyshevSeries (Finset.range 4) c (1 / 2) ∧
      chebyshevSeries (Finset.range 4) c (1 / 2) = -(1 / 2 : ℝ)) := by
  have hx_ioo : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hx_icc : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self hx_ioo
  have hnorm2I : ‖(2 : ℂ) * Complex.I‖ = 2 := by
    rw [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one]
  refine ⟨joukowski_circle_bernstein_equation (by norm_num) (by norm_num) hnorm2I,
    joukowski_mem_bernsteinEllipse_of_norm_eq (by norm_num) (by norm_num) hnorm2I,
    joukowskiUpperRoot_ne_lowerRoot hx_ioo, spectrum_clenshawCompanion hx_icc, ?_⟩
  intro c
  refine ⟨(eigenvector_avoiding_cancellation 3 c hx_ioo).2, ?_⟩
  have hcl := clenshawEval_deg_three_witness (1 / 2 : ℝ)
  have hval : chebyshevSeries (Finset.range 4) c (1 / 2) = -(1 / 2 : ℝ) := by
    calc
      chebyshevSeries (Finset.range 4) c (1 / 2)
          = 12 * (1 / 2 : ℝ) ^ 3 - 2 * (1 / 2 : ℝ) ^ 2 - 7 * (1 / 2 : ℝ) + 2 := hcl.2.1
      _ = -(1 / 2 : ℝ) := by norm_num
  exact hval

end Witnesses

end

end Papers.arxiv_2409_14952
