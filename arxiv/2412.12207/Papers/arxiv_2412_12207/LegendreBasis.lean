module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v2),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12207.Defs
public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import TauCeti.Probability.Moments.VanishingMoments

/-!
# Legendre Polynomials and the Orthonormal Basis on $[0, T]$

Formalizes Section 4 (`\label{secLegPoly}`) and the stable coefficient factorization
(`\label{eqDefLegCoefSafe}`) of Konstantin A. Rybakov, *Spectral Representation and Simulation
of Fractional Brownian Motion* (`arXiv:2412.12207v2`, *Computation* 2025, 13(1), 19).

## Main declarations

* Classical Legendre identities: `legendre_rodrigues`, `legendre_three_term_recurrence_poly`,
  `legendre_three_term_recurrence_succ`, `legendre_three_term_recurrence`,
  `legendre_three_term_recurrence_zero`, `legendre_deriv_recurrence`,
  `legendre_deriv_recurrence_zero`, `legendre_eval_one`, `legendre_eval_neg_one`,
  `legendre_eval_neg`.
* Scaled Legendre polynomials on $[0, T]$: `scaledLegendre_eq_shiftedLegendreOrthonormal`,
  `legendreCoeffL_zero`, `legendreCoeffL_eq_factorial`, `legendreCoeffL_eq_prod`,
  `scaledLegendre_eq_sum`, `scaledLegendre_zero`, `scaledLegendre_one`, `scaledLegendre_two`,
  `continuous_scaledLegendre`, `hasDerivAt_scaledLegendre`, `differentiable_scaledLegendre`,
  `abs_scaledLegendre_le`, `scaledLegendre_memLp`.
* Orthonormality & Hilbert basis: `integral_scaledLegendre_mul`,
  `intervalIntegral_scaledLegendre_mul`, `scaledLegendreBasis`, `scaledLegendreBasis_apply_toLp`,
  `scaledLegendreBasis_apply_ae`, `scaledLegendreBasis_apply_ae_Ioo`,
  `basisPowerChar_scaledLegendreBasis`, `basisFracIntLeftChar_scaledLegendreBasis`,
  `basisFracIntRightChar_scaledLegendreBasis`.
* Scaled recurrences, boundaries & parity: `scaledLegendre_three_term_recurrence`,
  `scaledLegendre_three_term_recurrence_zero`, `hasDerivAt_scaledLegendre_recurrence`,
  `scaledLegendre_deriv_recurrence`, `scaledLegendre_deriv_recurrence_printed_false`,
  `scaledLegendre_eval_zero`, `scaledLegendre_eval_T`, `scaledLegendre_boundary_eq_zero`,
  `scaledLegendre_boundary_eq_T`, `scaledLegendre_integral_recurrence`, `scaledLegendre_reflect`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v2`):
Section 4 (`\label{secLegPoly}`, L350–403) and Section 7 (`\label{eqDefLegCoefSafe}`, L779–785).

## Formalization notes

* **Section 4, Eq. `\label{eqLegRec2}` (L386)**: prints $\frac{T}{2}\sqrt{2i+1}\,\hat P(i,t) =
  \frac{1}{\sqrt{2i+3}}\hat P'(i+1,t) - \frac{1}{\sqrt{2i-1}}\hat P'(i-1,t)$ with $\frac{T}{2}$
  instead of $\frac{2}{T}$ (the paper itself uses the true factor $\frac{2}{T}$ in
  `\label{eqLegRec3}` at L391 and in the proof of Theorem 2 at L444). We prove the true identity
  `scaledLegendre_deriv_recurrence` and disprove the printed statement in
  `scaledLegendre_deriv_recurrence_printed_false` at $T = 4$, $i = 1$, $t = 4$.
-/

public section

noncomputable section

open MeasureTheory Set Polynomial TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace Nat

namespace Papers.arxiv_2412_12207

/-! ### Section 4 (part 1): Classical Legendre polynomial identities -/

section ClassicalLegendre

private lemma iterate_derivative_comp_linear (p : ℝ[X]) (a b : ℝ) :
    ∀ k : ℕ, derivative^[k] (p.comp (C a * X + C b)) =
      C (a ^ k) * (derivative^[k] p).comp (C a * X + C b)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', iterate_derivative_comp_linear p a b k, derivative_C_mul,
      derivative_comp, derivative_add, derivative_C_mul, derivative_X, derivative_C, mul_one,
      add_zero, ← Function.iterate_succ_apply' derivative k, pow_succ, C_mul]
    ring

/-- **Rodrigues' formula** for classical Legendre polynomials (Section 4, L356):
$P_i(x) = \frac{1}{2^i i!} \frac{d^i (x^2 - 1)^i}{dx^i}$. -/
theorem legendre_rodrigues (i : ℕ) :
    Polynomial.legendre i =
      Polynomial.C (1 / ((2 : ℝ) ^ i * (i.factorial : ℝ))) *
        Polynomial.derivative^[i] ((Polynomial.X ^ 2 - 1) ^ i) := by
  let q : ℝ[X] := C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ)
  have hq : C (-1 / 2 : ℝ) * X + C (1 / 2 : ℝ) = C (1 / 2 : ℝ) * (1 - X) := by
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, C_neg]; ring
  let f : ℝ[X] := X ^ i * (1 - X) ^ i
  have hf_comp : f.comp q = C ((-1 / 4 : ℝ) ^ i) * (X ^ 2 - 1) ^ i := by
    have h1 : (X * (1 - X) : ℝ[X]).comp q = C (-1 / 4 : ℝ) * (X ^ 2 - 1) := by
      apply Polynomial.funext; intro t
      simp only [q, eval_comp, eval_mul, eval_sub, eval_add, eval_C, eval_X, eval_one, eval_pow]
      ring
    rw [show f = (X * (1 - X)) ^ i by dsimp only [f]; rw [mul_pow], pow_comp, h1, mul_pow, ← C_pow]
  have hderiv_lhs :
      derivative^[i] (f.comp q) = C ((-1 / 2 : ℝ) ^ i * (i.factorial : ℝ)) * legendre i := by
    rw [iterate_derivative_comp_linear,
      show f = (X ^ i * (1 - X) ^ i : ℤ[X]).map (algebraMap ℤ ℝ) by simp [f],
      iterate_derivative_map, ← factorial_mul_shiftedLegendre_eq, Polynomial.map_mul,
      Polynomial.map_natCast, show ((i ! : ℕ) : ℝ[X]) = C (i.factorial : ℝ) by simp,
      mul_comp, C_comp, hq, ← legendre_def, ← mul_assoc, ← C_mul]
  have hne : (-1 / 2 : ℝ) ^ i * (i.factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero i (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))
  have hratio : ((-1 / 2 : ℝ) ^ i * (i.factorial : ℝ))⁻¹ * (-1 / 4 : ℝ) ^ i =
      1 / ((2 : ℝ) ^ i * (i.factorial : ℝ)) := by
    rw [show (-1 / 4 : ℝ) ^ i = (-1 / 2 : ℝ) ^ i * (1 / 2 : ℝ) ^ i by
      rw [← mul_pow]; congr 1; norm_num, one_div_pow]
    field_simp [hne, pow_ne_zero i (by norm_num : (-1 / 2 : ℝ) ≠ 0)]
  have hmul := congr_arg (C (((-1 / 2 : ℝ) ^ i * (i.factorial : ℝ))⁻¹) * ·)
    (hderiv_lhs.symm.trans (by rw [hf_comp, iterate_derivative_C_mul]))
  simp only [← mul_assoc, ← C_mul, inv_mul_cancel₀ hne, map_one, one_mul, hratio] at hmul
  exact hmul

private lemma choose_mul_choose_mul_fac {m k : ℕ} (hkm : k ≤ m) :
    m.choose k * (m + k).choose m * (k ! ^ 2 * (m - k)!) = (m + k)! := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hkm
  have h2 : (m + k).choose m * m ! * k ! = (m + k)! := by
    simpa [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
  calc
    m.choose k * (m + k).choose m * (k ! ^ 2 * (m - k)!)
      = (m + k).choose m * (m.choose k * k ! * (m - k)!) * k ! := by ring
    _ = (m + k).choose m * m ! * k ! := by rw [h1]
    _ = (m + k)! := h2

private lemma coeff_shiftedLegendre_mul_fac₀ {m k : ℕ} (hkm : k ≤ m) :
    (shiftedLegendre m).coeff k * ((k ! ^ 2 * (m - k)! : ℕ) : ℤ) =
      (-1 : ℤ) ^ k * ((m + k)! : ℤ) := by
  have hz : ((m.choose k * (m + k).choose m * (k ! ^ 2 * (m - k)!) : ℕ) : ℤ) = ((m + k)! : ℤ) :=
    by exact_mod_cast choose_mul_choose_mul_fac hkm
  rw [coeff_shiftedLegendre]; push_cast at hz ⊢; linear_combination (-1 : ℤ) ^ k * hz

private lemma coeff_shiftedLegendre_mul_fac₁ {m k : ℕ} (h : k ≤ m + 1) :
    (shiftedLegendre m).coeff k * ((k ! ^ 2 * (m + 1 - k)! : ℕ) : ℤ) =
      (-1 : ℤ) ^ k * ((m : ℤ) + 1 - k) * ((m + k)! : ℤ) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [coeff_shiftedLegendre, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)]; push_cast; ring
  · have h0 := coeff_shiftedLegendre_mul_fac₀ (Nat.lt_succ_iff.mp hlt)
    rw [show (m + 1 - k)! = (m + 1 - k) * (m - k)! by
      rw [show m + 1 - k = (m - k) + 1 by omega, Nat.factorial_succ]]
    push_cast at h0 ⊢
    rw [show ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) + 1 - k by omega]
    linear_combination ((m : ℤ) + 1 - k) * h0

private lemma coeff_shiftedLegendre_mul_fac₂ {m k : ℕ} (h : k ≤ m + 2) :
    (shiftedLegendre m).coeff k * ((k ! ^ 2 * (m + 2 - k)! : ℕ) : ℤ) =
      (-1 : ℤ) ^ k * ((m : ℤ) + 2 - k) * ((m : ℤ) + 1 - k) * ((m + k)! : ℤ) := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · rw [coeff_shiftedLegendre, Nat.choose_eq_zero_of_lt (by omega)]; push_cast; ring
  · have h1 := coeff_shiftedLegendre_mul_fac₁ (Nat.lt_succ_iff.mp hlt)
    rw [show (m + 2 - k)! = (m + 2 - k) * (m + 1 - k)! by
      rw [show m + 2 - k = (m + 1 - k) + 1 by omega, Nat.factorial_succ]]
    push_cast at h1 ⊢
    rw [show ((m + 2 - k : ℕ) : ℤ) = (m : ℤ) + 2 - k by omega]
    linear_combination ((m : ℤ) + 2 - k) * h1

private lemma shiftedLegendre_three_term_recurrence (n : ℕ) :
    C ((n : ℤ) + 2) * shiftedLegendre (n + 2) -
      C (2 * (n : ℤ) + 3) * (1 - 2 * X) * shiftedLegendre (n + 1) +
      C ((n : ℤ) + 1) * shiftedLegendre n = 0 := by
  ext k
  have hX (q : ℤ[X]) : (X * q).coeff k = if 1 ≤ k then q.coeff (k - 1) else 0 := by
    rw [← pow_one (X : ℤ[X]), coeff_X_pow_mul']
  rw [show C (2 * (n : ℤ) + 3) * (1 - 2 * X) * shiftedLegendre (n + 1) =
      C (2 * (n : ℤ) + 3) * shiftedLegendre (n + 1) -
        C (2 * (2 * (n : ℤ) + 3)) * (X * shiftedLegendre (n + 1)) by rw [C_mul, C_ofNat]; ring]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_zero, hX]
  rcases k with _ | j
  · simp [coeff_shiftedLegendre]; ring
  · simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
    rcases le_or_gt j (n + 1) with hj | hj
    · have hD_pos : (0 : ℤ) < (((j + 1)! ^ 2 * (n + 1 - j)! : ℕ) : ℤ) := by positivity
      suffices hmul :
          (((n : ℤ) + 2) * (shiftedLegendre (n + 2)).coeff (j + 1) -
            ((2 * (n : ℤ) + 3) * (shiftedLegendre (n + 1)).coeff (j + 1) -
              2 * (2 * (n : ℤ) + 3) * (shiftedLegendre (n + 1)).coeff j) +
            ((n : ℤ) + 1) * (shiftedLegendre n).coeff (j + 1)) *
              (((j + 1)! ^ 2 * (n + 1 - j)! : ℕ) : ℤ) = 0 from
        (mul_eq_zero.mp hmul).resolve_right hD_pos.ne'
      have h1 := coeff_shiftedLegendre_mul_fac₀ (m := n + 2) (k := j + 1) (by omega)
      have h2 := coeff_shiftedLegendre_mul_fac₁ (m := n + 1) (k := j + 1) (by omega)
      have h3 := coeff_shiftedLegendre_mul_fac₀ (m := n + 1) (k := j) hj
      have h4 := coeff_shiftedLegendre_mul_fac₂ (m := n) (k := j + 1) (by omega)
      rw [show n + 2 - (j + 1) = n + 1 - j by omega,
        show n + 2 + (j + 1) = n + j + 3 by omega] at h1
      rw [show n + 1 + 1 - (j + 1) = n + 1 - j by omega,
        show n + 1 + (j + 1) = n + j + 2 by omega] at h2
      rw [show n + 1 + j = n + j + 1 by omega] at h3
      rw [show n + 2 - (j + 1) = n + 1 - j by omega,
        show n + (j + 1) = n + j + 1 by omega] at h4
      have h3' : (shiftedLegendre (n + 1)).coeff j * (((j + 1)! ^ 2 * (n + 1 - j)! : ℕ) : ℤ) =
          (-1 : ℤ) ^ j * ((j : ℤ) + 1) ^ 2 * ((n + j + 1)! : ℤ) := by
        rw [Nat.factorial_succ j]; push_cast at h3 ⊢; linear_combination ((j : ℤ) + 1) ^ 2 * h3
      have hf3 : ((n + j + 3)! : ℤ) =
          ((n : ℤ) + j + 3) * ((n : ℤ) + j + 2) * ((n + j + 1)! : ℤ) := by
        rw [show n + j + 3 = (n + j + 2) + 1 by omega, Nat.factorial_succ,
          show n + j + 2 = (n + j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hf2 : ((n + j + 2)! : ℤ) = ((n : ℤ) + j + 2) * ((n + j + 1)! : ℤ) := by
        rw [show n + j + 2 = (n + j + 1) + 1 by omega, Nat.factorial_succ]; push_cast; ring
      have hsign : (-1 : ℤ) ^ (j + 1) = -((-1 : ℤ) ^ j) := by rw [pow_succ]; ring
      rw [hf3] at h1; rw [hf2] at h2
      push_cast at h1 h2 h3' h4 ⊢
      linear_combination
        ((n : ℤ) + 2) * h1 - (2 * (n : ℤ) + 3) * h2 +
        2 * (2 * (n : ℤ) + 3) * h3' + ((n : ℤ) + 1) * h4 +
        ((n : ℤ) + 2) * ((n : ℤ) + j + 3) * ((n : ℤ) + j + 2) * ((n + j + 1)! : ℤ) * hsign -
        (2 * (n : ℤ) + 3) * ((n : ℤ) + 1 - j) * ((n : ℤ) + j + 2) * ((n + j + 1)! : ℤ) * hsign +
        ((n : ℤ) + 1) * ((n : ℤ) + 1 - j) * ((n : ℤ) - j) * ((n + j + 1)! : ℤ) * hsign
    · simp only [coeff_shiftedLegendre,
        Nat.choose_eq_zero_of_lt (show n + 2 < j + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n + 1 < j + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n + 1 < j by omega),
        Nat.choose_eq_zero_of_lt (show n < j + 1 by omega)]
      simp

/-- Polynomial-level three-term recurrence for classical Legendre polynomials:
$(i + 2) P_{i + 2} - (2 i + 3) X P_{i + 1} + (i + 1) P_i = 0$. -/
theorem legendre_three_term_recurrence_poly (i : ℕ) :
    Polynomial.C ((i : ℝ) + 2) * Polynomial.legendre (i + 2) -
      Polynomial.C (2 * (i : ℝ) + 3) * Polynomial.X * Polynomial.legendre (i + 1) +
      Polynomial.C ((i : ℝ) + 1) * Polynomial.legendre i = 0 := by
  apply Polynomial.funext; intro x
  have h := congr_arg (aeval ((1 - x) / 2)) (shiftedLegendre_three_term_recurrence i)
  simp only [map_add, map_sub, map_mul, map_one, map_ofNat, map_zero, map_natCast, aeval_X,
    ← Polynomial.legendre_eval] at h
  simp only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero]
  linear_combination h

/-- Three-term recurrence for classical Legendre polynomials in `succ` form (`\label{eqNNLegRec1}`,
L361): $(i + 2) P_{i+2}(x) - (2 i + 3) x P_{i+1}(x) + (i + 1) P_i(x) = 0$. -/
theorem legendre_three_term_recurrence_succ (i : ℕ) (x : ℝ) :
    ((i : ℝ) + 2) * (Polynomial.legendre (i + 2)).eval x -
      (2 * (i : ℝ) + 3) * x * (Polynomial.legendre (i + 1)).eval x +
      ((i : ℝ) + 1) * (Polynomial.legendre i).eval x = 0 := by
  simpa only [eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero] using
    congr_arg (eval x) (legendre_three_term_recurrence_poly i)

/-- Three-term recurrence for classical Legendre polynomials (`\label{eqNNLegRec1}`, L361):
$(i + 1) P_{i+1}(x) - (2i + 1) x P_i(x) + i P_{i-1}(x) = 0$ for $i \ge 1$. -/
theorem legendre_three_term_recurrence (i : ℕ) (hi : 1 ≤ i) (x : ℝ) :
    ((i : ℝ) + 1) * (Polynomial.legendre (i + 1)).eval x -
      (2 * (i : ℝ) + 1) * x * (Polynomial.legendre i).eval x +
      (i : ℝ) * (Polynomial.legendre (i - 1)).eval x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have h := legendre_three_term_recurrence_succ m x
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination h

/-- Base-case ($i = 0$) three-term recurrence (L364): $P_1(x) - x P_0(x) = 0$. -/
theorem legendre_three_term_recurrence_zero (x : ℝ) :
    (Polynomial.legendre 1).eval x - x * (Polynomial.legendre 0).eval x = 0 := by
  rw [Polynomial.legendre_one, Polynomial.legendre_zero]; simp

/-- Derivative recurrence for classical Legendre polynomials (`\label{eqNNLegRec2}`, L362):
$(2i + 1) P_i(x) = P'_{i+1}(x) - P'_{i-1}(x)$ for $i \ge 1$. -/
theorem legendre_deriv_recurrence (i : ℕ) (hi : 1 ≤ i) (x : ℝ) :
    (2 * (i : ℝ) + 1) * (Polynomial.legendre i).eval x =
      (Polynomial.derivative (Polynomial.legendre (i + 1))).eval x -
        (Polynomial.derivative (Polynomial.legendre (i - 1))).eval x := by
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  have h := congr_arg (eval x) (Polynomial.derivative_legendre_succ_two_sub m)
  simp only [eval_sub, eval_mul, eval_C, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at h ⊢
  linear_combination -h

/-- Base-case ($i = 0$) derivative recurrence (L364): $P_0(x) = P_1'(x)$. -/
theorem legendre_deriv_recurrence_zero (x : ℝ) :
    (Polynomial.legendre 0).eval x = (Polynomial.derivative (Polynomial.legendre 1)).eval x := by
  rw [Polynomial.legendre_zero, Polynomial.legendre_one]; simp

/-- Right-endpoint evaluation $P_i(1) = 1$ (`\label{eqNNLegProp1}`, L366). -/
theorem legendre_eval_one (i : ℕ) : (Polynomial.legendre i).eval 1 = 1 :=
  Polynomial.legendre_eval_one i

/-- Left-endpoint evaluation $P_i(-1) = (-1)^i$ (`\label{eqNNLegProp1}`, L366). -/
theorem legendre_eval_neg_one (i : ℕ) : (Polynomial.legendre i).eval (-1) = (-1 : ℝ) ^ i :=
  Polynomial.legendre_eval_neg_one i

/-- Parity identity $P_i(-x) = (-1)^i P_i(x)$ (`\label{eqNNLegProp2}`, L367). -/
theorem legendre_eval_neg (i : ℕ) (x : ℝ) :
    (Polynomial.legendre i).eval (-x) = (-1 : ℝ) ^ i * (Polynomial.legendre i).eval x :=
  Polynomial.legendre_eval_neg i x

end ClassicalLegendre

/-! ### Section 4 (part 2) & Eq. `(eqDefLegCoefSafe)`: Scaled Legendre expansions and regularity -/

section ScaledLegendreExpansion

/-- Relation between `scaledLegendre T i` on $[0, T]$ and `Polynomial.shiftedLegendreOrthonormal i`
on $[0, 1]$: $\hat P(i, t) = \frac{1}{\sqrt{T}}\,\varphi_i(t / T)$. -/
theorem scaledLegendre_eq_shiftedLegendreOrthonormal {T : ℝ} (hT : 0 < T) (i : ℕ) (t : ℝ) :
    scaledLegendre T i t =
      (1 / Real.sqrt T) * Polynomial.shiftedLegendreOrthonormal i (t / T) := by
  rw [scaledLegendre_apply, Polynomial.shiftedLegendreOrthonormal_apply,
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (i : ℝ) + 1),
    show 2 * (t / T) - 1 = 2 * t / T - 1 by ring]
  have hsq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  field_simp [hsq]

/-- Constant-term shifted Legendre coefficient $l_{i, 0} = (-1)^i$. -/
@[simp]
theorem legendreCoeffL_zero (i : ℕ) : legendreCoeffL i 0 = (-1 : ℝ) ^ i := by
  simp [legendreCoeffL_def]

/-- Factorial form of `legendreCoeffL` (`\label{eqDefLegCoefSafe}`, L781):
$l_{ik} = (-1)^{i-k} (i+k)! / ((k!)^2 (i-k)!)$ for $k \le i$. -/
theorem legendreCoeffL_eq_factorial {i k : ℕ} (hki : k ≤ i) :
    legendreCoeffL i k =
      (-1 : ℝ) ^ (i - k) * ((i + k).factorial : ℝ) /
        (((k.factorial : ℝ) ^ 2) * ((i - k).factorial : ℝ)) := by
  rw [legendreCoeffL_def, Nat.choose_symm hki]
  have hreal : ((i.choose k : ℝ) * ((i + k).choose i : ℝ)) *
      ((k.factorial : ℝ) ^ 2 * ((i - k).factorial : ℝ)) = ((i + k).factorial : ℝ) := by
    exact_mod_cast choose_mul_choose_mul_fac hki
  have hden : (k.factorial : ℝ) ^ 2 * ((i - k).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i - k)))
  rw [eq_div_iff hden]; linear_combination (-1 : ℝ) ^ (i - k) * hreal

/-- Computationally stable product form of `legendreCoeffL` (`\label{eqDefLegCoefSafe}`, L783):
$l_{ik} = (-1)^{i-k} \prod_{m=1}^k \frac{(i - m + 1)(i + m)}{m^2}$ for $k \le i$. -/
theorem legendreCoeffL_eq_prod {i k : ℕ} (hki : k ≤ i) :
    legendreCoeffL i k =
      (-1 : ℝ) ^ (i - k) *
        ∏ m ∈ Finset.Icc 1 k, (((i : ℝ) - m + 1) * ((i : ℝ) + m) / (m : ℝ) ^ 2) := by
  suffices hunsigned : ∀ {k : ℕ}, k ≤ i →
      (((i + k).choose i : ℝ) * (i.choose (i - k) : ℝ)) =
        ∏ m ∈ Finset.Icc 1 k, (((i : ℝ) - m + 1) * ((i : ℝ) + m) / (m : ℝ) ^ 2) by
    rw [legendreCoeffL_def, mul_assoc, hunsigned hki]
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk1
    have hki' : k ≤ i := Nat.le_of_succ_le hk1
    rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ← ih hki',
      Nat.choose_symm hk1, Nat.choose_symm hki']
    have h1 := Nat.choose_succ_right_eq i k
    have h2 : (i + (k + 1)).choose i * (k + 1) = (i + k).choose i * (i + k + 1) := by
      simpa [add_assoc] using (Nat.choose_mul_succ_eq (i + k) i).symm
    have hprod_nat : ((i + (k + 1)).choose i * i.choose (k + 1)) * (k + 1) ^ 2 =
        ((i + k).choose i * i.choose k) * ((i - k) * (i + k + 1)) := by
      calc ((i + (k + 1)).choose i * i.choose (k + 1)) * (k + 1) ^ 2
          = ((i + (k + 1)).choose i * (k + 1)) * (i.choose (k + 1) * (k + 1)) := by ring
        _ = ((i + k).choose i * (i + k + 1)) * (i.choose k * (i - k)) := by rw [h2, h1]
        _ = ((i + k).choose i * i.choose k) * ((i - k) * (i + k + 1)) := by ring
    have hr : (((i + (k + 1)).choose i * i.choose (k + 1) * (k + 1) ^ 2 : ℕ) : ℝ) =
        (((i + k).choose i * i.choose k * ((i - k) * (i + k + 1)) : ℕ) : ℝ) := by
      exact_mod_cast hprod_nat
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hk_ne]; push_cast [hki'] at hr ⊢; linear_combination hr

/-- Explicit polynomial expansion of `scaledLegendre` (`\label{eqDefLeg}`, `\label{eqDefLegCoef}`,
L376–381): $\hat P(i, t) = \sqrt{(2i + 1) / T} \sum_{k=0}^i l_{ik} (t^k / T^k)$. -/
theorem scaledLegendre_eq_sum {T : ℝ} (hT : 0 < T) (i : ℕ) (t : ℝ) :
    scaledLegendre T i t =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (i + 1), legendreCoeffL i k * (t ^ k / T ^ k) := by
  rw [scaledLegendre_apply]; congr 1
  rw [Polynomial.legendre_eval_eq_neg_one_pow_mul_aeval_add_one_div_two,
    show (2 * t / T - 1 + 1) / 2 = t / T by field_simp [hT.ne']; ring,
    Polynomial.shiftedLegendre, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsign : (-1 : ℝ) ^ i * (-1 : ℝ) ^ k = (-1 : ℝ) ^ (i - k) := by
    rw [← pow_add, show i + k = (i - k) + 2 * k by omega, pow_add, pow_mul]; norm_num
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, aeval_X,
    div_pow, legendreCoeffL_def, Nat.choose_symm hki]
  linear_combination (i.choose k : ℝ) * ((i + k).choose i : ℝ) * (t ^ k / T ^ k) * hsign

/-- Degree-$0$ scaled Legendre polynomial: $\hat P(0, t) = 1 / \sqrt{T}$. -/
theorem scaledLegendre_zero (T t : ℝ) : scaledLegendre T 0 t = 1 / Real.sqrt T := by
  rw [scaledLegendre_apply, Nat.cast_zero, mul_zero, zero_add, Polynomial.legendre_zero,
    eval_one, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Degree-$1$ scaled Legendre polynomial: $\hat P(1, t) = \sqrt{3 / T}\,(2t/T - 1)$. -/
theorem scaledLegendre_one (T t : ℝ) :
    scaledLegendre T 1 t = Real.sqrt (3 / T) * (2 * t / T - 1) := by
  rw [scaledLegendre_apply, Polynomial.legendre_one, eval_X]; norm_num

/-- Degree-$2$ scaled Legendre polynomial:
$\hat P(2, t) = \sqrt{5 / T}\,(\frac{3}{2}(2t/T - 1)^2 - \frac{1}{2})$. -/
theorem scaledLegendre_two (T t : ℝ) :
    scaledLegendre T 2 t = Real.sqrt (5 / T) * (3 / 2 * (2 * t / T - 1) ^ 2 - 1 / 2) := by
  rw [scaledLegendre_apply, Polynomial.legendre_two]
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X]; norm_num

/-- Continuity of `scaledLegendre T i` on `ℝ`. -/
@[fun_prop]
theorem continuous_scaledLegendre (T : ℝ) (i : ℕ) : Continuous (scaledLegendre T i) := by
  rw [scaledLegendre_def]; fun_prop

/-- Explicit derivative of `scaledLegendre T i` at every `t : ℝ`. -/
theorem hasDerivAt_scaledLegendre (T : ℝ) (i : ℕ) (t : ℝ) :
    HasDerivAt (scaledLegendre T i)
      (Real.sqrt ((2 * (i : ℝ) + 1) / T) * (2 / T) *
        (Polynomial.derivative (Polynomial.legendre i)).eval (2 * t / T - 1)) t := by
  rw [scaledLegendre_def]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s / T - 1) (2 / T) t := by
    simpa [mul_one] using (((hasDerivAt_id t).const_mul (2 : ℝ)).div_const T).sub_const (1 : ℝ)
  have hcomp := ((Polynomial.legendre i).hasDerivAt (2 * t / T - 1)).comp t hlin
  exact (hcomp.const_mul (Real.sqrt ((2 * (i : ℝ) + 1) / T))).congr_deriv (by ring)

/-- Differentiability of `scaledLegendre T i` on `ℝ`. -/
theorem differentiable_scaledLegendre (T : ℝ) (i : ℕ) : Differentiable ℝ (scaledLegendre T i) :=
  fun t ↦ (hasDerivAt_scaledLegendre T i t).differentiableAt

/-- Uniform bound $|\hat P(i, t)| \le \sqrt{(2i + 1) / T}$ on $[0, T]$. -/
theorem abs_scaledLegendre_le {T : ℝ} (hT : 0 < T) (i : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |scaledLegendre T i t| ≤ Real.sqrt ((2 * (i : ℝ) + 1) / T) := by
  rw [scaledLegendre_eq_shiftedLegendreOrthonormal hT, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt T),
    Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (i : ℝ) + 1), one_div, inv_mul_eq_div]
  have hmem : t / T ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
  exact div_le_div_of_nonneg_right (Polynomial.abs_shiftedLegendreOrthonormal_le i hmem)
    (Real.sqrt_nonneg T)

/-- Every `scaledLegendre T i` belongs to `L²(timeMeasure T)`. -/
theorem scaledLegendre_memLp (T : ℝ≥0) (i : ℕ) :
    MemLp (fun t : ℝ≥0 ↦ scaledLegendre (T : ℝ) i (t : ℝ)) 2 (timeMeasure T) := by
  rw [memLp_comp_coe_timeMeasure_iff]
  have hmemIcc : MemLp (scaledLegendre (T : ℝ) i) 2
      (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) := by
    rw [memLp_two_iff_integrable_sq (continuous_scaledLegendre (T : ℝ) i).aestronglyMeasurable]
    exact ((continuous_scaledLegendre (T : ℝ) i).pow 2).integrableOn_Icc
  exact hmemIcc.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)

end ScaledLegendreExpansion

/-! ### Section 4 (part 3): Orthonormality and Hilbert basis on $L^2([0, T])$ -/

section HilbertBasisSection

/-- Orthonormality of `scaledLegendre T` over `Ioo 0 T` (Section 4, L370):
$\int_0^T \hat P(i, t)\,\hat P(j, t)\,dt = \delta_{ij}$. -/
theorem integral_scaledLegendre_mul {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    ∫ t in Set.Ioo 0 T, scaledLegendre T i t * scaledLegendre T j t =
      if i = j then 1 else 0 := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.le]
  have hrew : (fun t : ℝ ↦ scaledLegendre T i t * scaledLegendre T j t) =
      fun t ↦ (1 / T) * (Polynomial.shiftedLegendreOrthonormal i (t / T) *
        Polynomial.shiftedLegendreOrthonormal j (t / T)) := by
    ext t
    rw [scaledLegendre_eq_shiftedLegendreOrthonormal hT i t,
      scaledLegendre_eq_shiftedLegendreOrthonormal hT j t]
    have hsq : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
    field_simp [hsq]; rw [Real.sq_sqrt hT.le]
  rw [hrew, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div hT.ne'
      (f := fun x ↦ Polynomial.shiftedLegendreOrthonormal i x *
        Polynomial.shiftedLegendreOrthonormal j x),
    zero_div, div_self hT.ne', smul_eq_mul,
    Polynomial.integral_shiftedLegendreOrthonormal_mul]
  field_simp [hT.ne']

/-- Orthonormality of `scaledLegendre T` as an interval integral on `0..T`. -/
theorem intervalIntegral_scaledLegendre_mul {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    ∫ t in (0 : ℝ)..T, scaledLegendre T i t * scaledLegendre T j t =
      if i = j then 1 else 0 := by
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  exact integral_scaledLegendre_mul hT i j

private lemma orthonormal_scaledLegendre_toLp (T : ℝ≥0) (hT : 0 < T) :
    Orthonormal ℝ
      (fun i : ℕ ↦ (scaledLegendre_memLp T i).toLp
        (fun t : ℝ≥0 ↦ scaledLegendre (T : ℝ) i (t : ℝ))) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [inner_toLp_timeMeasure T (scaledLegendre_memLp T i) (scaledLegendre_memLp T j)]
  exact integral_scaledLegendre_mul (NNReal.coe_pos.mpr hT) i j

private lemma orthogonal_span_scaledLegendre_eq_bot (T : ℝ≥0) (hT : 0 < T) :
    (Submodule.span ℝ (Set.range (fun i : ℕ ↦ (scaledLegendre_memLp T i).toLp
      (fun t : ℝ≥0 ↦ scaledLegendre (T : ℝ) i (t : ℝ)))))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro f hf
  have hTpos : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  let ν : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ))
  let g : ℝ → ℝ := fun x ↦ f x.toNNReal
  have hg_memLp : MemLp g 2 ν :=
    (memLp_comp_coe_timeMeasure_iff T).mp ((by ext t; simp [g] :
      (fun t : ℝ≥0 ↦ g (t : ℝ)) = fun t : ℝ≥0 ↦ f t) ▸ Lp.memLp f)
  have hexp : ∃ a : ℝ, 0 < a ∧ Integrable (fun x : ℝ ↦ Real.exp (a * |x|)) ν :=
    ⟨1, one_pos, (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (1 * |x|)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self⟩
  have horth_basis : ∀ k : ℕ, ∫ x, scaledLegendre (T : ℝ) k x * g x ∂ν = 0 := by
    intro k
    have hinner : ⟪(scaledLegendre_memLp T k).toLp
        (fun t : ℝ≥0 ↦ scaledLegendre (T : ℝ) k (t : ℝ)), f⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Submodule.subset_span (Set.mem_range_self k)) hf
    rw [← integral_timeMeasure_eq_setIntegral T, ← hinner, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(scaledLegendre_memLp T k).coeFn_toLp] with t ht
    simp only [g, Real.toNNReal_coe, ht, RCLike.inner_apply, conj_trivial, mul_comm]
  have hmom : ∀ n : ℕ, ∫ x, (algebraMap ℝ ℝ x) ^ n * g x ∂ν = 0 := by
    intro n
    let p : ℝ[X] := (C ((T : ℝ) / 2) * (X + 1)) ^ n
    have hp_deg : p.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
      have hlin : (C ((T : ℝ) / 2) * (X + 1)).natDegree ≤ 1 :=
        (natDegree_C_mul_le _ _).trans ((natDegree_add_le _ _).trans (by simp))
      exact lt_of_le_of_lt degree_le_natDegree
        (Nat.cast_lt.mpr (Nat.lt_succ_of_le (natDegree_pow_le.trans
          (by simpa using Nat.mul_le_mul_left n hlin))))
    obtain ⟨c, hc⟩ := Polynomial.exists_eq_sum_legendre hp_deg
    let d : ℕ → ℝ := fun k ↦ c k / Real.sqrt ((2 * (k : ℝ) + 1) / (T : ℝ))
    have hpow_eq : ∀ x : ℝ, (algebraMap ℝ ℝ x) ^ n =
        ∑ k ∈ Finset.range (n + 1), d k * scaledLegendre (T : ℝ) k x := by
      intro x
      have hpx : p.eval (2 * x / (T : ℝ) - 1) = x ^ n := by
        simp only [p, eval_pow, eval_mul, eval_C, eval_add, eval_X, eval_one]
        congr 1; field_simp [hTpos.ne']; ring
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [← hpx, hc, show (∑ k ∈ Finset.range (n + 1), C (c k) * legendre k).eval
          (2 * x / (T : ℝ) - 1) =
          ∑ k ∈ Finset.range (n + 1), c k * (legendre k).eval (2 * x / (T : ℝ) - 1) by
        simpa only [coe_evalRingHom, eval_mul, eval_C] using
          map_sum (evalRingHom (2 * x / (T : ℝ) - 1))
            (fun k ↦ C (c k) * legendre k) (Finset.range (n + 1))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : Real.sqrt ((2 * (k : ℝ) + 1) / (T : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      simp only [d, scaledLegendre_apply]; field_simp [hsq]
    have hint : ∀ k ∈ Finset.range (n + 1),
        Integrable (fun x : ℝ ↦ d k * (scaledLegendre (T : ℝ) k x * g x)) ν := fun k _ ↦
      (((memLp_comp_coe_timeMeasure_iff T).mp (scaledLegendre_memLp T k)).integrable_mul
        hg_memLp).const_mul (d k)
    rw [show (fun x : ℝ ↦ (algebraMap ℝ ℝ x) ^ n * g x) =
        fun x ↦ ∑ k ∈ Finset.range (n + 1), d k * (scaledLegendre (T : ℝ) k x * g x) by
          ext x; rw [hpow_eq x, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum _ hint]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, horth_basis k, mul_zero]
  have hg_zero : g =ᵐ[ν] 0 :=
    TauCeti.ae_eq_zero_of_forall_moment_eq_zero_of_exists_integrable_exp hexp hg_memLp hmom
  have hf_zero : (f : ℝ≥0 → ℝ) =ᵐ[timeMeasure T] 0 := by
    obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hg_zero)
    change ∀ᵐ t ∂(timeMeasure T), f t = (0 : ℝ≥0 → ℝ) t
    rw [ae_iff]
    refine measure_mono_null (t := ((↑) : ℝ≥0 → ℝ) ⁻¹' S)
      (fun t ht ↦ hS_sub (by simpa [g] using ht)) ?_
    have hme := NNReal.isClosedEmbedding_coe.measurableEmbedding
    rw [← Measure.map_apply hme.measurable hS_meas, map_coe_timeMeasure T]; exact hS_null
  exact Lp.ext (hf_zero.trans (Lp.coeFn_zero ℝ 2 (timeMeasure T)).symm)

/-- Complete orthonormal Legendre `HilbertBasis` $\{\hat P(i, \cdot)\}_{i=0}^\infty$ of
$L^2([0, T])$ (`Lp ℝ 2 (timeMeasure T)`). -/
def scaledLegendreBasis (T : ℝ≥0) (hT : 0 < T) :
    HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T)) :=
  HilbertBasis.mkOfOrthogonalEqBot
    (orthonormal_scaledLegendre_toLp T hT)
    (orthogonal_span_scaledLegendre_eq_bot T hT)

/-- Each basis vector `scaledLegendreBasis T hT i` equals the `MemLp.toLp` lift of
`scaledLegendre T i`. -/
theorem scaledLegendreBasis_apply_toLp (T : ℝ≥0) (hT : 0 < T) (i : ℕ) :
    scaledLegendreBasis T hT i =
      (scaledLegendre_memLp T i).toLp (fun t : ℝ≥0 ↦ scaledLegendre (T : ℝ) i (t : ℝ)) :=
  congr_fun (HilbertBasis.coe_mkOfOrthogonalEqBot
    (orthonormal_scaledLegendre_toLp T hT)
    (orthogonal_span_scaledLegendre_eq_bot T hT)) i

/-- Almost-everywhere representative of `scaledLegendreBasis T hT i` for `timeMeasure T`. -/
theorem scaledLegendreBasis_apply_ae (T : ℝ≥0) (hT : 0 < T) (i : ℕ) :
    (scaledLegendreBasis T hT i : ℝ≥0 → ℝ) =ᵐ[timeMeasure T]
      fun t ↦ scaledLegendre (T : ℝ) i (t : ℝ) := by
  rw [scaledLegendreBasis_apply_toLp]; exact (scaledLegendre_memLp T i).coeFn_toLp

private lemma ae_Ioo_toNNReal_of_ae_timeMeasure (T : ℝ≥0) {f : ℝ≥0 → ℝ} {g : ℝ → ℝ}
    (h : f =ᵐ[timeMeasure T] fun t ↦ g (t : ℝ)) :
    (fun t : ℝ ↦ f t.toNNReal) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))] g := by
  obtain ⟨S, hS_sub, hS_meas, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hme := NNReal.isClosedEmbedding_coe.measurableEmbedding
  have hS'_null_Ioc : volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) (((↑) : ℝ≥0 → ℝ) '' S) = 0 := by
    rw [← map_coe_timeMeasure T, Measure.map_apply hme.measurable
      (hme.measurableSet_image.mpr hS_meas), hme.injective.preimage_image]; exact hS_null
  have hnot : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))), t ∉ ((↑) : ℝ≥0 → ℝ) '' S := by
    rw [ae_iff]; simp only [not_not]
    exact le_antisymm ((Measure.restrict_mono Ioo_subset_Ioc_self le_rfl _).trans hS'_null_Ioc.le)
      bot_le
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot] with t ht htS
  have htn : t.toNNReal ∉ S := fun hmem ↦ htS ⟨t.toNNReal, hmem, Real.coe_toNNReal t ht.1.le⟩
  have heq : f t.toNNReal = g (t.toNNReal : ℝ) := by by_contra hne; exact htn (hS_sub hne)
  rwa [Real.coe_toNNReal t ht.1.le] at heq

/-- Almost-everywhere equality on `Ioo 0 T` between `scaledLegendreBasis T hT i ∘ Real.toNNReal`
and `scaledLegendre T i`. -/
theorem scaledLegendreBasis_apply_ae_Ioo (T : ℝ≥0) (hT : 0 < T) (i : ℕ) :
    (fun t : ℝ ↦ scaledLegendreBasis T hT i t.toNNReal) =ᵐ[
      volume.restrict (Set.Ioo (0 : ℝ) (T : ℝ))] scaledLegendre (T : ℝ) i :=
  ae_Ioo_toNNReal_of_ae_timeMeasure T (scaledLegendreBasis_apply_ae T hT i)

/-- `basisPowerChar` evaluated on `scaledLegendreBasis` coincides with `powerSpectralChar`. -/
theorem basisPowerChar_scaledLegendreBasis (T : ℝ≥0) (hT : 0 < T) (α : ℝ) (i : ℕ) :
    basisPowerChar (scaledLegendreBasis T hT) α i = powerSpectralChar (T : ℝ) α i := by
  rw [basisPowerChar_def, powerSpectralChar_def]
  refine integral_congr_ae ?_
  filter_upwards [scaledLegendreBasis_apply_ae_Ioo T hT i] with t ht; rw [ht, mul_comm]

/-- `basisFracIntLeftChar` evaluated on `scaledLegendreBasis` coincides with
`fracIntLeftSpectralChar`. -/
theorem basisFracIntLeftChar_scaledLegendreBasis (T : ℝ≥0) (hT : 0 < T) (β : ℝ) (i j : ℕ) :
    basisFracIntLeftChar (scaledLegendreBasis T hT) β i j =
      fracIntLeftSpectralChar (T : ℝ) β i j := by
  rw [basisFracIntLeftChar_def, fracIntLeftSpectralChar_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    scaledLegendreBasis_apply_ae_Ioo T hT i] with t ht hti
  rw [hti]; congr 1; rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  refine integral_congr_ae ?_
  have hsub := Measure.restrict_mono (μ := volume)
    (Ioo_subset_Ioo_right ht.2.le : Ioo (0 : ℝ) t ⊆ Ioo 0 (T : ℝ)) le_rfl
  filter_upwards [ae_mono hsub (scaledLegendreBasis_apply_ae_Ioo T hT j)] with τ hτ; rw [hτ]

/-- `basisFracIntRightChar` evaluated on `scaledLegendreBasis` coincides with
`fracIntRightSpectralChar`. -/
theorem basisFracIntRightChar_scaledLegendreBasis (T : ℝ≥0) (hT : 0 < T) (β : ℝ) (i j : ℕ) :
    basisFracIntRightChar (scaledLegendreBasis T hT) β i j =
      fracIntRightSpectralChar (T : ℝ) β i j := by
  rw [basisFracIntRightChar_def, fracIntRightSpectralChar_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    scaledLegendreBasis_apply_ae_Ioo T hT i] with t ht hti
  rw [hti]; congr 1; rw [riemannLiouvilleRightIntegral_def, riemannLiouvilleRightIntegral_def]
  refine integral_congr_ae ?_
  have hsub := Measure.restrict_mono (μ := volume)
    (Ioo_subset_Ioo_left ht.1.le : Ioo t (T : ℝ) ⊆ Ioo 0 (T : ℝ)) le_rfl
  filter_upwards [ae_mono hsub (scaledLegendreBasis_apply_ae_Ioo T hT j)] with τ hτ; rw [hτ]

end HilbertBasisSection

/-! ### Section 4 (part 4): Scaled recurrences, boundary conditions, and reflection parity -/

section ScaledRecurrences

private lemma scaledLegendre_div_sqrt_eq {T : ℝ} (hT : 0 < T) (m : ℕ) (t : ℝ) :
    (1 / Real.sqrt (2 * (m : ℝ) + 1)) * scaledLegendre T m t =
      (1 / Real.sqrt T) * (Polynomial.legendre m).eval (2 * t / T - 1) := by
  rw [scaledLegendre_apply, Real.sqrt_div (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) + 1)]
  have hsm : Real.sqrt (2 * (m : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  field_simp [hsm, hsT]

private lemma sqrt_mul_scaledLegendre_eq (T : ℝ) (m : ℕ) (t : ℝ) :
    Real.sqrt (2 * (m : ℝ) + 1) * scaledLegendre T m t =
      ((2 * (m : ℝ) + 1) / Real.sqrt T) * (Polynomial.legendre m).eval (2 * t / T - 1) := by
  have hm : (0 : ℝ) ≤ 2 * (m : ℝ) + 1 := by positivity
  rw [scaledLegendre_apply, Real.sqrt_div hm, ← mul_assoc, mul_div_assoc', Real.mul_self_sqrt hm]

/-- Three-term recurrence for scaled Legendre polynomials (`\label{eqLegRec1}`, L385):
$\sqrt{2i + 1}(2t/T - 1)\hat P(i, t) = \frac{i+1}{\sqrt{2i+3}}\hat P(i+1, t) +
\frac{i}{\sqrt{2i-1}}\hat P(i-1, t)$ for $i \ge 1$, $T > 0$. -/
theorem scaledLegendre_three_term_recurrence {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    Real.sqrt (2 * (i : ℝ) + 1) * (2 * t / T - 1) * scaledLegendre T i t =
      ((i : ℝ) + 1) / Real.sqrt (2 * (i : ℝ) + 3) * scaledLegendre T (i + 1) t +
        (i : ℝ) / Real.sqrt (2 * (i : ℝ) - 1) * scaledLegendre T (i - 1) t := by
  have h3 : 2 * (i : ℝ) + 3 = 2 * ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hm : 2 * (i : ℝ) - 1 = 2 * ((i - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]; ring
  rw [show Real.sqrt (2 * (i : ℝ) + 1) * (2 * t / T - 1) * scaledLegendre T i t =
      (2 * t / T - 1) * (Real.sqrt (2 * (i : ℝ) + 1) * scaledLegendre T i t) by ring,
    sqrt_mul_scaledLegendre_eq T i t,
    show ((i : ℝ) + 1) / Real.sqrt (2 * (i : ℝ) + 3) * scaledLegendre T (i + 1) t =
      ((i : ℝ) + 1) * ((1 / Real.sqrt (2 * ((i + 1 : ℕ) : ℝ) + 1)) *
        scaledLegendre T (i + 1) t) by rw [h3]; ring,
    show (i : ℝ) / Real.sqrt (2 * (i : ℝ) - 1) * scaledLegendre T (i - 1) t =
      (i : ℝ) * ((1 / Real.sqrt (2 * ((i - 1 : ℕ) : ℝ) + 1)) *
        scaledLegendre T (i - 1) t) by rw [hm]; ring,
    scaledLegendre_div_sqrt_eq hT (i + 1) t, scaledLegendre_div_sqrt_eq hT (i - 1) t]
  have hrec := legendre_three_term_recurrence i hi (2 * t / T - 1)
  linear_combination -(1 / Real.sqrt T) * hrec

/-- Base-case ($i = 0$) three-term recurrence:
$(2t / T - 1)\,\hat P(0, t) = \frac{1}{\sqrt{3}}\,\hat P(1, t)$. -/
theorem scaledLegendre_three_term_recurrence_zero {T : ℝ} (hT : 0 < T) (t : ℝ) :
    (2 * t / T - 1) * scaledLegendre T 0 t = (1 / Real.sqrt 3) * scaledLegendre T 1 t := by
  rw [scaledLegendre_zero, scaledLegendre_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3)]
  have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsT, hs3]

/-- `HasDerivAt` form of the derivative recurrence (corrected `\label{eqLegRec2}`, L386). -/
theorem hasDerivAt_scaledLegendre_recurrence {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    HasDerivAt
      (fun τ : ℝ ↦
        (1 / Real.sqrt (2 * (i : ℝ) + 3)) * scaledLegendre T (i + 1) τ -
          (1 / Real.sqrt (2 * (i : ℝ) - 1)) * scaledLegendre T (i - 1) τ)
      ((2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * scaledLegendre T i t) t := by
  have h3 : 2 * (i : ℝ) + 3 = 2 * ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hm : 2 * (i : ℝ) - 1 = 2 * ((i - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]; ring
  have hfun :
      (fun τ : ℝ ↦
        (1 / Real.sqrt (2 * (i : ℝ) + 3)) * scaledLegendre T (i + 1) τ -
          (1 / Real.sqrt (2 * (i : ℝ) - 1)) * scaledLegendre T (i - 1) τ) =
        fun τ ↦ (1 / Real.sqrt T) *
          ((Polynomial.legendre (i + 1)).eval (2 * τ / T - 1) -
            (Polynomial.legendre (i - 1)).eval (2 * τ / T - 1)) := by
    ext τ
    rw [h3, hm, scaledLegendre_div_sqrt_eq hT (i + 1) τ, scaledLegendre_div_sqrt_eq hT (i - 1) τ]
    ring
  rw [hfun]
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s / T - 1) (2 / T) t := by
    simpa [mul_one] using (((hasDerivAt_id t).const_mul (2 : ℝ)).div_const T).sub_const (1 : ℝ)
  have hd1 := ((Polynomial.legendre (i + 1)).hasDerivAt (2 * t / T - 1)).comp t hlin
  have hd2 := ((Polynomial.legendre (i - 1)).hasDerivAt (2 * t / T - 1)).comp t hlin
  refine ((hd1.fun_sub hd2).const_mul (1 / Real.sqrt T)).congr_deriv ?_
  rw [show (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * scaledLegendre T i t =
      (2 / T) * (Real.sqrt (2 * (i : ℝ) + 1) * scaledLegendre T i t) by ring,
    sqrt_mul_scaledLegendre_eq T i t]
  have hrec := legendre_deriv_recurrence i hi (2 * t / T - 1)
  linear_combination -(1 / Real.sqrt T) * (2 / T) * hrec

/-- Derivative recurrence for scaled Legendre polynomials (corrected `\label{eqLegRec2}`, L386):
$\frac{2\sqrt{2i+1}}{T}\hat P(i, t) = \frac{1}{\sqrt{2i+3}}\hat P'(i+1, t) -
\frac{1}{\sqrt{2i-1}}\hat P'(i-1, t)$ for $i \ge 1$, $T > 0$. -/
theorem scaledLegendre_deriv_recurrence {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * scaledLegendre T i t =
      (1 / Real.sqrt (2 * (i : ℝ) + 3)) * deriv (scaledLegendre T (i + 1)) t -
        (1 / Real.sqrt (2 * (i : ℝ) - 1)) * deriv (scaledLegendre T (i - 1)) t := by
  have hd := (hasDerivAt_scaledLegendre_recurrence hT hi t).deriv
  have h1 := (hasDerivAt_scaledLegendre T (i + 1) t).const_mul (1 / Real.sqrt (2 * (i : ℝ) + 3))
  have h2 := (hasDerivAt_scaledLegendre T (i - 1) t).const_mul (1 / Real.sqrt (2 * (i : ℝ) - 1))
  rw [(h1.fun_sub h2).deriv] at hd
  rw [(hasDerivAt_scaledLegendre T (i + 1) t).deriv, (hasDerivAt_scaledLegendre T (i - 1) t).deriv]
  exact hd.symm

/-- **Source erratum witness for Eq. `\label{eqLegRec2}` (L386)**: the verbatim printed formula
with `T / 2` in place of `2 / T` fails at `T = 4`, `i = 1`, `t = 4` (LHS $= 3$, RHS $= 3 / 4$). -/
theorem scaledLegendre_deriv_recurrence_printed_false :
    ¬ ∀ (T : ℝ), 0 < T → ∀ (i : ℕ), 1 ≤ i → ∀ (t : ℝ),
      (T / 2) * Real.sqrt (2 * (i : ℝ) + 1) * scaledLegendre T i t =
        (1 / Real.sqrt (2 * (i : ℝ) + 3)) * deriv (scaledLegendre T (i + 1)) t -
          (1 / Real.sqrt (2 * (i : ℝ) - 1)) * deriv (scaledLegendre T (i - 1)) t := by
  intro h
  have hbad := h 4 (by norm_num) 1 le_rfl 4
  have hgood := scaledLegendre_deriv_recurrence (T := 4) (by norm_num) (i := 1) le_rfl 4
  have hval : scaledLegendre 4 1 4 = Real.sqrt 3 / 2 := by
    rw [scaledLegendre_one, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 3),
      show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; simp]
    norm_num
  have heq : (4 / 2 : ℝ) * Real.sqrt (2 * (1 : ℝ) + 1) * scaledLegendre 4 1 4 =
      (2 * Real.sqrt (2 * (1 : ℝ) + 1) / 4) * scaledLegendre 4 1 4 := by linarith
  rw [hval] at heq
  norm_num [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at heq
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

/-- Left-endpoint value $\hat P(i, 0) = (-1)^i \sqrt{(2i + 1) / T}$. -/
theorem scaledLegendre_eval_zero (T : ℝ) (i : ℕ) :
    scaledLegendre T i 0 = (-1 : ℝ) ^ i * Real.sqrt ((2 * (i : ℝ) + 1) / T) := by
  rw [scaledLegendre_apply, show (2 : ℝ) * 0 / T - 1 = -1 by ring,
    Polynomial.legendre_eval_neg_one, mul_comm]

/-- Right-endpoint value $\hat P(i, T) = \sqrt{(2i + 1) / T}$ for $T \neq 0$. -/
theorem scaledLegendre_eval_T {T : ℝ} (hT : T ≠ 0) (i : ℕ) :
    scaledLegendre T i T = Real.sqrt ((2 * (i : ℝ) + 1) / T) := by
  rw [scaledLegendre_apply, show 2 * T / T - 1 = 1 by field_simp [hT]; ring,
    Polynomial.legendre_eval_one, mul_one]

/-- Left-endpoint cancellation (`\label{eqLegProp1}` at $t = 0$, L395). -/
theorem scaledLegendre_boundary_eq_zero {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : 1 ≤ i) :
    (1 / Real.sqrt (2 * (i : ℝ) + 3)) * scaledLegendre T (i + 1) 0 =
      (1 / Real.sqrt (2 * (i : ℝ) - 1)) * scaledLegendre T (i - 1) 0 := by
  have h3 : 2 * (i : ℝ) + 3 = 2 * ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hm : 2 * (i : ℝ) - 1 = 2 * ((i - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]; ring
  rw [h3, hm, scaledLegendre_div_sqrt_eq hT (i + 1) 0, scaledLegendre_div_sqrt_eq hT (i - 1) 0,
    show (2 : ℝ) * 0 / T - 1 = -1 by ring, Polynomial.legendre_eval_neg_one,
    Polynomial.legendre_eval_neg_one, show i + 1 = (i - 1) + 2 by omega, pow_add]
  norm_num

/-- Right-endpoint cancellation (`\label{eqLegProp1}` at $t = T$, L395). -/
theorem scaledLegendre_boundary_eq_T {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : 1 ≤ i) :
    (1 / Real.sqrt (2 * (i : ℝ) + 3)) * scaledLegendre T (i + 1) T =
      (1 / Real.sqrt (2 * (i : ℝ) - 1)) * scaledLegendre T (i - 1) T := by
  have h3 : 2 * (i : ℝ) + 3 = 2 * ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hm : 2 * (i : ℝ) - 1 = 2 * ((i - 1 : ℕ) : ℝ) + 1 := by
    rw [Nat.cast_sub hi, Nat.cast_one]; ring
  rw [h3, hm, scaledLegendre_div_sqrt_eq hT (i + 1) T, scaledLegendre_div_sqrt_eq hT (i - 1) T,
    show 2 * T / T - 1 = 1 by field_simp [hT.ne']; ring,
    Polynomial.legendre_eval_one, Polynomial.legendre_eval_one]

/-- Integral recurrence for scaled Legendre polynomials (`\label{eqLegRec3}`, L391):
$\frac{2\sqrt{2i+1}}{T} \int_0^t \hat P(i, \tau)\,d\tau = \frac{1}{\sqrt{2i+3}}\hat P(i+1, t) -
\frac{1}{\sqrt{2i-1}}\hat P(i-1, t)$ for $i \ge 1$, $T > 0$. -/
theorem scaledLegendre_integral_recurrence {T : ℝ} (hT : 0 < T) {i : ℕ} (hi : 1 ≤ i) (t : ℝ) :
    (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * ∫ τ in (0 : ℝ)..t, scaledLegendre T i τ =
      (1 / Real.sqrt (2 * (i : ℝ) + 3)) * scaledLegendre T (i + 1) t -
        (1 / Real.sqrt (2 * (i : ℝ) - 1)) * scaledLegendre T (i - 1) t := by
  have hint : IntervalIntegrable
      (fun τ : ℝ ↦ (2 * Real.sqrt (2 * (i : ℝ) + 1) / T) * scaledLegendre T i τ) volume 0 t :=
    (continuous_const.mul (continuous_scaledLegendre T i)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_scaledLegendre_recurrence hT hi τ) hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [hftc, scaledLegendre_boundary_eq_zero hT hi, sub_self, sub_zero]

/-- Reflection parity on $[0, T]$ (`\label{eqLegProp2}`, L401):
$\hat P(i, t) = (-1)^i \hat P(i, T - t)$ for $T \neq 0$. -/
theorem scaledLegendre_reflect {T : ℝ} (hT : T ≠ 0) (i : ℕ) (t : ℝ) :
    scaledLegendre T i t = (-1 : ℝ) ^ i * scaledLegendre T i (T - t) := by
  rw [scaledLegendre_apply, scaledLegendre_apply,
    show 2 * (T - t) / T - 1 = -(2 * t / T - 1) by field_simp [hT]; ring,
    Polynomial.legendre_eval_neg]
  have hsq : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by rw [← mul_pow]; norm_num
  linear_combination
    -(Real.sqrt ((2 * (i : ℝ) + 1) / T) * (Polynomial.legendre i).eval (2 * t / T - 1)) * hsq

end ScaledRecurrences

end Papers.arxiv_2412_12207
