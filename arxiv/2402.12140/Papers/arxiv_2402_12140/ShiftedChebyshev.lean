module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v4), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2402_12140.DiskAndChebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Shifted-Chebyshev Stability Polynomials and Parabolic Pseudo-Extrema

Formalization of Appendix A (`\label{sec:PECheby}`) of *Many-Stage Optimal Stabilized Runge-Kutta
Methods for Hyperbolic Partial Differential Equations* (`arXiv:2402.12140v4`,
`manuscript.tex`).

## Main declarations

- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - `shiftedChebyshevPoly`, `shiftedChebyshevPoly_def`, `eval_shiftedChebyshevPoly`,
    `eval_shiftedChebyshevPoly_eq_cos_arccos`, `natDegree_shiftedChebyshevPoly`,
    `hasExpAccuracyOrder_shiftedChebyshevPoly`,
    `mem_stabilityPolynomialFamily_shiftedChebyshevPoly`,
    `Icc_subset_stabilityRegionPoly_shiftedChebyshevPoly`,
    `eval_shiftedChebyshevPoly_extremePoint`, `eval_shiftedChebyshevPoly_chebyPosRealPart`,
    `deriv_eval_shiftedChebyshevPoly_chebyPosRealPart`, `chebyParabolicRoots`,
    `chebyParabolicRoots_def`, `mem_chebyParabolicRoots_iff`, `card_chebyParabolicRoots`,
    `map_star_chebyParabolicRoots`, `ne_zero_of_mem_chebyParabolicRoots`,
    `count_chebyParabolicRoots_interior`, `count_chebyParabolicRoots_left_even`,
    `count_chebyParabolicRoots_left_odd`, `realFactorizedStabilityPoly_chebyParabolicRoots`,
    `isAdmissiblePseudoExtrema_chebyParabolicRoots`,
    `roots_lowerDegreePoly_chebyParabolicRoots`,
    `map_mul_re_diskPseudoExtrema_eq_chebyParabolicRoots`,
    `witness_shiftedChebyshevPoly_one_two_three`, `erratum_appendixA_rootLabels`.

## Source correspondence & errata

- Appendix A (`\label{sec:PECheby}`): `\label{eq:ShiftedChebyshevPolyFirstKind}`–
  `\label{eq:PseudoExtremaOddLine}`.
- Erratum 3 (Appendix A, line 1789 vs lines 1784, 1798–1801): line 1789 swaps the endpoint labels
  to `\widetilde{r}_0 = -2S^2`, `\widetilde{r}_{S/2} = 0`, whereas `S^2(\cos(2j\pi/S) - 1)` gives
  `0` at `j = 0` and `-2S^2` at `j = S/2` (`erratum_appendixA_rootLabels`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open Papers.arxiv_2402_12140.Polynomial

namespace NumericalAnalysis

private lemma coeff_one_eq_eval_derivative_zero {R : Type*} [CommRing R] (P : Polynomial R) :
    P.coeff 1 = (Polynomial.derivative P).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp

private lemma eval_map_ofReal_apply (P : Polynomial ℝ) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom Complex.ofRealHom x

section AppendixAShiftedChebyshev

/-- Shifted Chebyshev polynomial of the first kind `T_S(1 + z / S^2)`. -/
noncomputable def shiftedChebyshevPoly (S : ℕ) : Polynomial ℝ :=
  (Polynomial.Chebyshev.T ℝ S).comp (1 + Polynomial.C (((S : ℝ) ^ 2)⁻¹) * Polynomial.X)
/-- Definitional equality for `shiftedChebyshevPoly`. -/
lemma shiftedChebyshevPoly_def (S : ℕ) : shiftedChebyshevPoly S =
    (Polynomial.Chebyshev.T ℝ S).comp (1 + Polynomial.C (((S : ℝ) ^ 2)⁻¹) * Polynomial.X) := rfl

/-- Evaluation formula for `shiftedChebyshevPoly S`. -/
theorem eval_shiftedChebyshevPoly (S : ℕ) (x : ℝ) :
    (shiftedChebyshevPoly S).eval x =
      (Polynomial.Chebyshev.T ℝ S).eval (1 + ((S : ℝ) ^ 2)⁻¹ * x) := by
  simp [shiftedChebyshevPoly_def]

/-- Trigonometric representation on `[-2 * S^2, 0]`: for `1 ≤ S` and `x ∈ [-2 * S^2, 0]`,
`T_S(1 + x / S^2) = cos (S * arccos (1 + x / S^2))`. -/
theorem eval_shiftedChebyshevPoly_eq_cos_arccos {S : ℕ} (hS : 1 ≤ S) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 * (S : ℝ) ^ 2) 0) :
    (shiftedChebyshevPoly S).eval x = Real.cos ((S : ℝ) * Real.arccos (1 + x / (S : ℝ) ^ 2)) := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  rw [Set.mem_Icc] at hx
  have hlow : -1 ≤ 1 + x / (S : ℝ) ^ 2 := by
    have hdiv := (div_le_div_iff_of_pos_right hS2).mpr hx.1
    rw [show (-2 * (S : ℝ) ^ 2) / (S : ℝ) ^ 2 = -2 by field_simp [hS2.ne']] at hdiv; linarith
  have hhigh : 1 + x / (S : ℝ) ^ 2 ≤ 1 := by
    linarith [div_nonpos_of_nonpos_of_nonneg hx.2 hS2.le]
  rw [eval_shiftedChebyshevPoly, ← div_eq_inv_mul, ← Real.cos_arccos hlow hhigh,
    Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, Real.cos_arccos hlow hhigh]

/-- For `1 ≤ S`, `shiftedChebyshevPoly S` has degree `S`. -/
theorem natDegree_shiftedChebyshevPoly {S : ℕ} (hS : 1 ≤ S) :
    (shiftedChebyshevPoly S).natDegree = S := by
  have hinv : (((S : ℝ) ^ 2)⁻¹) ≠ 0 := inv_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega)))
  rw [shiftedChebyshevPoly_def, Polynomial.natDegree_comp, Polynomial.Chebyshev.natDegree_T,
    Int.natAbs_natCast, natDegree_one_add_C_mul_X hinv, mul_one]

/-- For `1 ≤ S`, `shiftedChebyshevPoly S` has exponential accuracy order `1`. -/
theorem hasExpAccuracyOrder_shiftedChebyshevPoly {S : ℕ} (hS : 1 ≤ S) :
    HasExpAccuracyOrder (shiftedChebyshevPoly S) 1 := by
  have hS2 : ((S : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  intro j hj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · rw [Polynomial.coeff_zero_eq_eval_zero, eval_shiftedChebyshevPoly]; simp
  · rw [coeff_one_eq_eval_derivative_zero, shiftedChebyshevPoly_def, Polynomial.derivative_comp,
      Polynomial.derivative_add, Polynomial.derivative_one, zero_add, Polynomial.derivative_C_mul_X]
    simp only [Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X, mul_zero, add_zero]
    rw [← (Polynomial.Chebyshev.T ℝ S).deriv, Polynomial.Chebyshev.deriv_eval_T_one S,
      inv_mul_cancel₀ hS2]; norm_num

/-- For `1 ≤ S`, `shiftedChebyshevPoly S ∈ stabilityPolynomialFamily S 1`. -/
theorem mem_stabilityPolynomialFamily_shiftedChebyshevPoly {S : ℕ} (hS : 1 ≤ S) :
    shiftedChebyshevPoly S ∈ stabilityPolynomialFamily S 1 :=
  (mem_stabilityPolynomialFamily_iff).mpr
    ⟨natDegree_shiftedChebyshevPoly hS, hasExpAccuracyOrder_shiftedChebyshevPoly hS⟩

/-- Interval stability for parabolic spectra: for `1 ≤ S` and `x ∈ [-2 * S^2, 0]`,
`(x : ℂ) ∈ stabilityRegionPoly (shiftedChebyshevPoly S)`. -/
theorem Icc_subset_stabilityRegionPoly_shiftedChebyshevPoly {S : ℕ} (hS : 1 ≤ S) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 * (S : ℝ) ^ 2) 0) :
    (x : ℂ) ∈ stabilityRegionPoly (shiftedChebyshevPoly S) := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  rw [Set.mem_Icc] at hx
  have habs : |1 + ((S : ℝ) ^ 2)⁻¹ * x| ≤ 1 := by
    rw [abs_le]
    have hlow : -1 ≤ 1 + ((S : ℝ) ^ 2)⁻¹ * x := by
      have : -2 ≤ ((S : ℝ) ^ 2)⁻¹ * x := by rw [← div_eq_inv_mul, le_div_iff₀ hS2]; exact hx.1
      linarith
    exact ⟨hlow, by linarith [mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hS2.le) hx.2]⟩
  rw [mem_stabilityRegionPoly_iff, eval_map_ofReal_apply, Complex.norm_real, Real.norm_eq_abs,
    eval_shiftedChebyshevPoly]
  exact Polynomial.Chebyshev.abs_eval_T_real_le_one S habs

/-- Extreme point evaluation: for `1 ≤ S`,
`(shiftedChebyshevPoly S).eval (S^2 * (cos (j * π / S) - 1)) = (-1)^j`. -/
theorem eval_shiftedChebyshevPoly_extremePoint {S : ℕ} (hS : 1 ≤ S) (j : ℕ) :
    (shiftedChebyshevPoly S).eval ((S : ℝ) ^ 2 * (Real.cos ((j : ℝ) * Real.pi / S) - 1)) =
      (-1 : ℝ) ^ j := by
  have hS2 : ((S : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  rw [eval_shiftedChebyshevPoly, ← mul_assoc, inv_mul_cancel₀ hS2, one_mul, add_sub_cancel,
    Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega), Int.cast_negOnePow_natCast]

/-- Evaluation at positive extreme points `chebyPosRealPart (S^2) S j` equals `+1`. -/
theorem eval_shiftedChebyshevPoly_chebyPosRealPart {S : ℕ} (hS : 1 ≤ S) (j : ℕ) :
    (shiftedChebyshevPoly S).eval (chebyPosRealPart ((S : ℝ) ^ 2) S j) = 1 := by
  rw [eval_shiftedChebyshevPoly, ← div_eq_inv_mul,
    eval_T_one_add_chebyPosRealPart_div (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) hS j]

/-- Vanishing of the derivative of `shiftedChebyshevPoly S` at interior positive extreme points
(`1 ≤ j` and `2 * j < S`). -/
theorem deriv_eval_shiftedChebyshevPoly_chebyPosRealPart {S j : ℕ} (hS : 1 ≤ S) (hj1 : 1 ≤ j)
    (hjS : 2 * j < S) :
    (Polynomial.derivative (shiftedChebyshevPoly S)).eval
      (chebyPosRealPart ((S : ℝ) ^ 2) S j) = 0 := by
  have hS2 : ((S : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have harg : 1 + ((S : ℝ) ^ 2)⁻¹ * chebyPosRealPart ((S : ℝ) ^ 2) S j =
      Real.cos (2 * (j : ℝ) * Real.pi / S) := by
    rw [chebyPosRealPart_def, ← mul_assoc, inv_mul_cancel₀ hS2, one_mul, add_sub_cancel]
  rw [shiftedChebyshevPoly_def, Polynomial.derivative_comp, Polynomial.derivative_add,
    Polynomial.derivative_one, zero_add, Polynomial.derivative_C_mul_X, Polynomial.eval_mul,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, harg, Polynomial.Chebyshev.T_derivative_eq_U,
    Polynomial.eval_mul, Polynomial.eval_intCast, Int.cast_natCast]
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hpi : 2 * (j : ℝ) * Real.pi / S < Real.pi := by
    rw [div_lt_iff₀ hS0]; have hjR : (2 * (j : ℝ)) < S := by exact_mod_cast hjS
    nlinarith [Real.pi_pos]
  have hsin_ne := (Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi).ne'
  have hU_mul : (Polynomial.Chebyshev.U ℝ ((S : ℤ) - 1)).eval
      (Real.cos (2 * (j : ℝ) * Real.pi / S)) * Real.sin (2 * (j : ℝ) * Real.pi / S) = 0 := by
    rw [Polynomial.Chebyshev.U_real_cos,
      show ((((S : ℤ) - 1 : ℤ) : ℝ) + 1) * (2 * (j : ℝ) * Real.pi / S) =
        ((2 * j : ℕ) : ℝ) * Real.pi by push_cast; field_simp [hS0.ne']; ring,
      Real.sin_nat_mul_pi]
  rw [(mul_eq_zero.mp hU_mul).resolve_right hsin_ne, mul_zero, mul_zero]

/-- The `S - 1` pseudo-extrema of `shiftedChebyshevPoly S`: interior positive extreme points
`chebyPosRealPart (S^2) S j` (`1 ≤ j ≤ (S - 1) / 2`) with multiplicity `2`, plus `-2 * S^2` with
multiplicity `1` when `1 ≤ S` and `S` is even. -/
noncomputable def chebyParabolicRoots (S : ℕ) : Multiset ℂ :=
  (Finset.Icc 1 ((S - 1) / 2)).val.bind
      (fun j ↦ ({(chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ),
        (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ)} : Multiset ℂ)) +
    if 1 ≤ S ∧ Even S then {((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ)} else 0
/-- Definitional equality for `chebyParabolicRoots`. -/
lemma chebyParabolicRoots_def (S : ℕ) : chebyParabolicRoots S =
    (Finset.Icc 1 ((S - 1) / 2)).val.bind
        (fun j ↦ ({(chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ),
          (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ)} : Multiset ℂ)) +
      if 1 ≤ S ∧ Even S then {((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ)} else 0 := rfl

/-- Membership characterization for `chebyParabolicRoots`. -/
theorem mem_chebyParabolicRoots_iff (S : ℕ) (w : ℂ) :
    w ∈ chebyParabolicRoots S ↔
      (∃ j ∈ Finset.Icc 1 ((S - 1) / 2), w = (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ)) ∨
      (1 ≤ S ∧ Even S ∧ w = ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ)) := by
  rw [chebyParabolicRoots_def, Multiset.mem_add, Multiset.mem_bind]
  by_cases h1 : 1 ≤ S <;> by_cases h2 : Even S <;> simp [h1, h2]

/-- Exact cardinality `(chebyParabolicRoots S).card = S - 1`. -/
theorem card_chebyParabolicRoots (S : ℕ) : (chebyParabolicRoots S).card = S - 1 :=
  card_pairBind_add (fun j ↦ (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ))
    (fun j ↦ (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ)) ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) S

/-- Every element of `chebyParabolicRoots S` is real (`map star = self`). -/
theorem map_star_chebyParabolicRoots (S : ℕ) :
    (chebyParabolicRoots S).map star = chebyParabolicRoots S := by
  rw [chebyParabolicRoots_def, Multiset.map_add, Multiset.map_bind]
  congr 1
  · refine Multiset.bind_congr fun j _ ↦ ?_
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]; simp
  · split_ifs
    · rw [Multiset.map_singleton]; simp
    · simp

/-- For `1 ≤ S`, `chebyParabolicRoots S` is nonzero on all elements. -/
theorem ne_zero_of_mem_chebyParabolicRoots {S : ℕ} (hS : 1 ≤ S) {w : ℂ}
    (hw : w ∈ chebyParabolicRoots S) : w ≠ 0 := by
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  rw [mem_chebyParabolicRoots_iff] at hw
  rcases hw with ⟨j, hj, rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
    exact Complex.ofReal_ne_zero.mpr (chebyPosRealPart_mem_Ioo hS2 hj1 hjS).2.ne
  · exact Complex.ofReal_ne_zero.mpr (by linarith)

/-- Exact multiplicity `2` for each interior pseudo-extremum in `chebyParabolicRoots S`. -/
theorem count_chebyParabolicRoots_interior {S j : ℕ} (hS : 1 ≤ S) (hj1 : 1 ≤ j)
    (hjS : 2 * j < S) :
    (chebyParabolicRoots S).count (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ) = 2 := by
  classical
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have hj_mem : j ∈ Finset.Icc 1 ((S - 1) / 2) := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
  have hneqC : (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ) ≠ ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) :=
    fun h ↦ (chebyPosRealPart_mem_Ioo hS2 hj1 hjS).1.ne.symm (Complex.ofReal_injective h)
  rw [chebyParabolicRoots_def, Multiset.count_add, Multiset.count_bind]
  have htail : (if 1 ≤ S ∧ Even S then ({((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ)} : Multiset ℂ) else 0).count
      (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ) = 0 := by
    split_ifs
    · exact Multiset.count_eq_zero.mpr (by
        simp only [Multiset.mem_singleton]; intro h; exact hneqC (by simpa using h))
    · simp
  rw [htail, add_zero]
  change ∑ k ∈ Finset.Icc 1 ((S - 1) / 2),
      ({(chebyPosRealPart ((S : ℝ) ^ 2) S k : ℂ),
        (chebyPosRealPart ((S : ℝ) ^ 2) S k : ℂ)} : Multiset ℂ).count
        (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ) = 2
  rw [Finset.sum_eq_single j]
  · simp [Multiset.insert_eq_cons]
  · intro k hk hne; obtain ⟨_, hkS⟩ := two_mul_lt_of_mem_Icc hk
    have hkC : (chebyPosRealPart ((S : ℝ) ^ 2) S k : ℂ) ≠
        (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ) := fun h ↦ hne
      (chebyPosRealPart_injOn hS2.ne' hS hkS.le hjS.le (Complex.ofReal_injective h))
    simp [Multiset.insert_eq_cons, hkC.symm]
  · intro hnot; exact absurd hj_mem hnot

private lemma count_chebyParabolicRoots_pairBind_left {S : ℕ} (hS : 1 ≤ S) :
    ((Finset.Icc 1 ((S - 1) / 2)).val.bind (fun j ↦
      ({(chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ),
        (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ)} : Multiset ℂ))).count
      ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by
  classical
  have hS2 : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  rw [Multiset.count_bind]
  have hzero : ∀ k ∈ (Finset.Icc 1 ((S - 1) / 2)).val,
      ({(chebyPosRealPart ((S : ℝ) ^ 2) S k : ℂ),
        (chebyPosRealPart ((S : ℝ) ^ 2) S k : ℂ)} : Multiset ℂ).count
        ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) = 0 := fun k hk ↦ by
    obtain ⟨hk1, hkS⟩ := two_mul_lt_of_mem_Icc (Finset.mem_val.mp hk)
    have hneC : (chebyPosRealPart ((S : ℝ) ^ 2) S k : ℂ) ≠ ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) :=
      fun h ↦ (chebyPosRealPart_mem_Ioo hS2 hk1 hkS).1.ne' (Complex.ofReal_injective h)
    exact Multiset.count_eq_zero.mpr (by
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rintro (h | h) <;> exact hneC (by simpa using h.symm))
  rw [Multiset.map_congr rfl hzero, Multiset.map_const', Multiset.sum_replicate, smul_eq_mul,
    mul_zero]

/-- Exact multiplicity `1` for `-2 * S^2` in `chebyParabolicRoots S` when `1 ≤ S` and `Even S`. -/
theorem count_chebyParabolicRoots_left_even {S : ℕ} (hS : 1 ≤ S) (hEven : Even S) :
    (chebyParabolicRoots S).count ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) = 1 := by
  classical
  rw [chebyParabolicRoots_def, Multiset.count_add, count_chebyParabolicRoots_pairBind_left hS,
    zero_add]; simp [hS, hEven]

/-- For odd `S`, `-2 * S^2` does not belong to `chebyParabolicRoots S`. -/
theorem count_chebyParabolicRoots_left_odd {S : ℕ} (hOdd : Odd S) :
    (chebyParabolicRoots S).count ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) = 0 := by
  classical
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · exact absurd hOdd (by decide)
  · have hnot : ¬ (1 ≤ S ∧ Even S) := fun ⟨_, he⟩ ↦ (Nat.not_even_iff_odd.mpr hOdd) he
    rw [chebyParabolicRoots_def, Multiset.count_add, count_chebyParabolicRoots_pairBind_left hS,
      zero_add]; simp [hnot]

/-- Factorization of `shiftedChebyshevPoly S` via `chebyParabolicRoots S` for `1 ≤ S`. -/
theorem realFactorizedStabilityPoly_chebyParabolicRoots {S : ℕ} (hS : 1 ≤ S) :
    Polynomial.realFactorizedStabilityPoly (chebyParabolicRoots S) = shiftedChebyshevPoly S := by
  classical
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  rw [Polynomial.map_ofReal_realFactorizedStabilityPoly (map_star_chebyParabolicRoots S)]
  let P : Polynomial ℂ := (shiftedChebyshevPoly S).map Complex.ofRealHom - 1
  have hP_deg : P.natDegree = S := by
    have hmap_deg : ((shiftedChebyshevPoly S).map Complex.ofRealHom).natDegree = S := by
      rw [Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective,
        natDegree_shiftedChebyshevPoly hS]
    dsimp [P]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hmap_deg
    · rw [Polynomial.natDegree_one, hmap_deg]; omega
  have hP_ne : P ≠ 0 := fun h ↦ by
    have h0 : P.natDegree = 0 := by simp [h]
    omega
  have hord := hasExpAccuracyOrder_shiftedChebyshevPoly hS
  have hP_eval0 : P.eval 0 = 0 := by
    have h0 : (shiftedChebyshevPoly S).coeff 0 = 1 := by simpa using hord.coeff_eq (Nat.zero_le 1)
    dsimp [P]; rw [Polynomial.eval_sub, Polynomial.eval_one, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_map, h0]; simp
  have hP_coeff1 : P.coeff 1 = 1 := by
    have h1 : (shiftedChebyshevPoly S).coeff 1 = 1 := by simpa using hord.coeff_eq le_rfl
    have hsub : P.coeff 1 = (Polynomial.map Complex.ofRealHom (shiftedChebyshevPoly S)).coeff 1 -
        (1 : Polynomial ℂ).coeff 1 := Polynomial.coeff_sub _ _ 1
    rw [hsub, Polynomial.coeff_map, h1, Polynomial.coeff_one]
    simp
  have hm_le : chebyParabolicRoots S ≤ P.roots := (Multiset.le_iff_count).mpr fun w ↦ by
    by_cases hw : w ∈ chebyParabolicRoots S
    · rw [mem_chebyParabolicRoots_iff] at hw
      rcases hw with ⟨j, hj, rfl⟩ | ⟨_, hEven, rfl⟩
      · obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
        rw [count_chebyParabolicRoots_interior hS hj1 hjS, Polynomial.count_roots]
        refine (Polynomial.one_lt_rootMultiplicity_iff_isRoot hP_ne).mpr ⟨?_, ?_⟩
        · dsimp [P]; rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_one,
            eval_map_ofReal_apply, eval_shiftedChebyshevPoly_chebyPosRealPart hS j,
            Complex.ofReal_one, sub_self]
        · have hder : Polynomial.derivative P =
              (Polynomial.derivative (shiftedChebyshevPoly S)).map Complex.ofRealHom := by
            dsimp [P]; rw [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
              Polynomial.derivative_map]
          rw [Polynomial.IsRoot.def, hder, eval_map_ofReal_apply,
            deriv_eval_shiftedChebyshevPoly_chebyPosRealPart hS hj1 hjS, Complex.ofReal_zero]
      · have hS2 : ((S : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
        have hval : (shiftedChebyshevPoly S).eval (-2 * (S : ℝ) ^ 2) = 1 := by
          rw [eval_shiftedChebyshevPoly,
            show 1 + ((S : ℝ) ^ 2)⁻¹ * (-2 * (S : ℝ) ^ 2) = (-1 : ℝ) by field_simp [hS2]; ring,
            Polynomial.Chebyshev.T_eval_neg_one, Int.cast_negOnePow_natCast, hEven.neg_one_pow]
        have hmem_root : ((-2 * (S : ℝ) ^ 2 : ℝ) : ℂ) ∈ P.roots := by
          rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]; dsimp [P]
          rw [Polynomial.eval_sub, Polynomial.eval_one, eval_map_ofReal_apply, hval,
            Complex.ofReal_one, sub_self]
        rw [count_chebyParabolicRoots_left_even hS hEven]; exact Multiset.count_pos.mpr hmem_root
    · rw [Multiset.count_eq_zero.mpr hw]; exact Nat.zero_le _
  have hfact := factorizedStabilityPoly_eq_one_add_of_roots hP_ne
    (by rw [hP_deg, card_chebyParabolicRoots]; omega) hP_eval0 hP_coeff1
    (fun w hw ↦ ne_zero_of_mem_chebyParabolicRoots hS hw) hm_le
  rw [hfact]; dsimp [P]; ring

/-- For `1 ≤ S`, `chebyParabolicRoots S` is admissible for `(S, 1)`. -/
theorem isAdmissiblePseudoExtrema_chebyParabolicRoots {S : ℕ} (hS : 1 ≤ S) :
    IsAdmissiblePseudoExtrema S 1 (chebyParabolicRoots S) :=
  (isAdmissiblePseudoExtrema_iff_realFactorized hS le_rfl).mpr
    ⟨card_chebyParabolicRoots S,
      fun _ hw ↦ ne_zero_of_mem_chebyParabolicRoots hS hw,
      map_star_chebyParabolicRoots S,
      by rw [realFactorizedStabilityPoly_chebyParabolicRoots hS]
         exact mem_stabilityPolynomialFamily_shiftedChebyshevPoly hS⟩

/-- For `1 ≤ S`, `(lowerDegreePoly (chebyParabolicRoots S)).roots = chebyParabolicRoots S`. -/
theorem roots_lowerDegreePoly_chebyParabolicRoots {S : ℕ} (hS : 1 ≤ S) :
    (Polynomial.lowerDegreePoly (chebyParabolicRoots S)).roots = chebyParabolicRoots S :=
  Polynomial.roots_lowerDegreePoly (fun _ hw ↦ ne_zero_of_mem_chebyParabolicRoots hS hw)

/-- Projection correspondence: scaling the real part of `diskArcPoint S S j sgn` by `S` produces
`chebyPosRealPart (S^2) S j`, and mapping `w ↦ S * w.re` sends `diskPseudoExtrema S S` onto
`chebyParabolicRoots S`. -/
theorem map_mul_re_diskPseudoExtrema_eq_chebyParabolicRoots (S : ℕ) :
    (∀ j sgn, chebyPosRealPart ((S : ℝ) ^ 2) S j =
        (S : ℝ) * (diskArcPoint (S : ℝ) S j sgn).re) ∧
      (diskPseudoExtrema (S : ℝ) S).map (fun w : ℂ ↦ (((S : ℝ) * w.re : ℝ) : ℂ)) =
        chebyParabolicRoots S := by
  refine ⟨fun j sgn ↦ by simp [chebyPosRealPart_def, sq, mul_assoc], ?_⟩
  rw [diskPseudoExtrema_def, chebyParabolicRoots_def, Multiset.map_add, Multiset.map_bind]
  congr 1
  · refine Multiset.bind_congr fun j _ ↦ ?_
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton]
    simp [chebyPosRealPart_def, sq, mul_assoc]
  · split_ifs
    · rw [Multiset.map_singleton]; congr 1
      simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re,
        Complex.neg_im, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero]
      push_cast; ring
    · simp

/-- Base-case witnesses (`S = 1, 2, 3`) for `shiftedChebyshevPoly` and `chebyParabolicRoots`. -/
theorem witness_shiftedChebyshevPoly_one_two_three :
    (shiftedChebyshevPoly 1 = 1 + Polynomial.X ∧ chebyParabolicRoots 1 = 0 ∧
      Polynomial.realFactorizedStabilityPoly (chebyParabolicRoots 1) = shiftedChebyshevPoly 1) ∧
    (shiftedChebyshevPoly 2 =
        1 + Polynomial.X + Polynomial.C (1 / 8 : ℝ) * Polynomial.X ^ 2 ∧
      chebyParabolicRoots 2 = {(-8 : ℂ)} ∧
      Polynomial.realFactorizedStabilityPoly (chebyParabolicRoots 2) = shiftedChebyshevPoly 2) ∧
    (shiftedChebyshevPoly 3 = 1 + Polynomial.X + Polynomial.C (4 / 27 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (4 / 729 : ℝ) * Polynomial.X ^ 3 ∧
      chebyParabolicRoots 3 = {(-27 / 2 : ℂ), (-27 / 2 : ℂ)} ∧
      Polynomial.realFactorizedStabilityPoly (chebyParabolicRoots 3) = shiftedChebyshevPoly 3) := by
  have h1 : shiftedChebyshevPoly 1 = 1 + Polynomial.X := by rw [shiftedChebyshevPoly_def]; simp
  have hr1 : chebyParabolicRoots 1 = 0 := by rw [chebyParabolicRoots_def]; simp
  have h2 : shiftedChebyshevPoly 2 =
      1 + Polynomial.X + Polynomial.C (1 / 8 : ℝ) * Polynomial.X ^ 2 := by
    apply Polynomial.funext; intro x
    rw [eval_shiftedChebyshevPoly, show ((2 : ℕ) : ℤ) = 2 from rfl, Polynomial.Chebyshev.T_two]
    simp; norm_num; ring
  have hr2 : chebyParabolicRoots 2 = {(-8 : ℂ)} := by rw [chebyParabolicRoots_def]; simp; norm_num
  have h3 : shiftedChebyshevPoly 3 =
      1 + Polynomial.X + Polynomial.C (4 / 27 : ℝ) * Polynomial.X ^ 2 +
        Polynomial.C (4 / 729 : ℝ) * Polynomial.X ^ 3 := by
    have hT3 : Polynomial.Chebyshev.T ℝ (3 : ℕ) = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
      have h := Polynomial.Chebyshev.T_add_two ℝ 1
      rw [show (1 : ℤ) + 2 = ((3 : ℕ) : ℤ) from rfl, show (1 : ℤ) + 1 = 2 from rfl,
        Polynomial.Chebyshev.T_two, Polynomial.Chebyshev.T_one] at h; rw [h]; ring
    apply Polynomial.funext; intro x; rw [eval_shiftedChebyshevPoly, hT3]; simp; norm_num; ring
  have hr3 : chebyParabolicRoots 3 = {(-27 / 2 : ℂ), (-27 / 2 : ℂ)} := by
    have hcos : Real.cos (2 * ((1 : ℕ) : ℝ) * Real.pi / ((3 : ℕ) : ℝ)) = -1 / 2 := by
      push_cast; rw [show 2 * 1 * Real.pi / 3 = 2 * (Real.pi / 3) by ring, Real.cos_two_mul,
        Real.cos_pi_div_three]; norm_num
    have hcheb : chebyPosRealPart ((3 : ℝ) ^ 2) 3 1 = -27 / 2 := by
      rw [chebyPosRealPart_def, hcos]; norm_num
    have he3 : ¬ Even 3 := by decide
    rw [chebyParabolicRoots_def, show Finset.Icc 1 ((3 - 1) / 2) = {1} by decide]
    simp [he3, hcheb]
  exact ⟨⟨h1, hr1, realFactorizedStabilityPoly_chebyParabolicRoots (by decide)⟩,
    ⟨h2, hr2, realFactorizedStabilityPoly_chebyParabolicRoots (by decide)⟩,
    ⟨h3, hr3, realFactorizedStabilityPoly_chebyParabolicRoots (by decide)⟩⟩

/-- For even `S ≥ 2`, `chebyPosRealPart (S^2) S` yields `0` at `j = 0` (excluded from
`chebyParabolicRoots S`) and `-2 * S^2` at `j = S / 2` (multiplicity `1` in
`chebyParabolicRoots S`), while each interior index `1 ≤ j ≤ S / 2 - 1` has multiplicity `2`. -/
theorem erratum_appendixA_rootLabels {S : ℕ} (hS : 2 ≤ S) (hEven : Even S) :
    chebyPosRealPart ((S : ℝ) ^ 2) S 0 = 0 ∧
      chebyPosRealPart ((S : ℝ) ^ 2) S (S / 2) = -2 * (S : ℝ) ^ 2 ∧
      (0 : ℝ) ≠ -2 * (S : ℝ) ^ 2 ∧
      (chebyParabolicRoots S).count (chebyPosRealPart ((S : ℝ) ^ 2) S 0 : ℂ) = 0 ∧
      (chebyParabolicRoots S).count (chebyPosRealPart ((S : ℝ) ^ 2) S (S / 2) : ℂ) = 1 ∧
      ∀ j ∈ Finset.Icc 1 (S / 2 - 1),
        (chebyParabolicRoots S).count (chebyPosRealPart ((S : ℝ) ^ 2) S j : ℂ) = 2 := by
  have hS1 : 1 ≤ S := by omega
  have hSpos : (0 : ℝ) < (S : ℝ) ^ 2 := by positivity
  have h0 := chebyPosRealPart_zero ((S : ℝ) ^ 2) S
  have hhalf := chebyPosRealPart_half ((S : ℝ) ^ 2) hS1 hEven
  have hcount0 : (chebyParabolicRoots S).count (chebyPosRealPart ((S : ℝ) ^ 2) S 0 : ℂ) = 0 := by
    rw [h0, Complex.ofReal_zero, Multiset.count_eq_zero]
    exact fun h ↦ ne_zero_of_mem_chebyParabolicRoots hS1 h rfl
  have hcounthalf :
      (chebyParabolicRoots S).count (chebyPosRealPart ((S : ℝ) ^ 2) S (S / 2) : ℂ) = 1 := by
    rw [hhalf]; exact count_chebyParabolicRoots_left_even hS1 hEven
  refine ⟨h0, hhalf, by linarith, hcount0, hcounthalf, fun j hj ↦ ?_⟩
  obtain ⟨k, rfl⟩ := hEven
  have hj2 : j ≤ k - 1 := by simpa [show (k + k) / 2 = k by omega] using (Finset.mem_Icc.mp hj).2
  exact count_chebyParabolicRoots_interior hS1 (Finset.mem_Icc.mp hj).1 (by omega)

end AppendixAShiftedChebyshev

end NumericalAnalysis

end Papers.arxiv_2402_12140
