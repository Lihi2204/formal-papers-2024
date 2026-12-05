module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, Hiroki Sukeno, Shuyu Zhang,
   Tzu-Chieh Wei, "Improved Quantum Power Method and Numerical Integration Using Quantum
   Singular Value Transformation", arXiv:2407.11744, https://arxiv.org/abs/2407.11744. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Fejér–Riesz Factorization and QSP Polynomial Completion

This module proves, completely unconditionally under standard Lean axioms:

1. **Real Fejér–Riesz Factorization** (`real_fejer_riesz`): every real palindromic polynomial `H`
   of degree at most `2d` satisfying `Re(e^{-i d θ} H(e^{i θ})) ≥ 0` factors over `ℝ[X]` as
   `H = G * revPoly d G` with `deg G ≤ d`.
2. **Real-to-QSP Polynomial Completion** (`qsp_real_completion`, Gilyén et al. 2019 Corollary 5):
   every real polynomial `P` of degree at most `d`, parity `d mod 2`, and `|P(x)| ≤ 1` on
   `[-1, 1]` completes to real polynomials `A, B` of matching parities satisfying
   `P² + A² + (1 - X²) B² = 1`.
-/

public section

namespace Papers.arxiv_2407_11744

open Polynomial
open scoped ComplexConjugate

/-! ### Palindromic Polynomials and Real Fejér–Riesz Factorization -/

/-- Formal degree-`d` reversal of a real polynomial: `(revPoly d p).coeff k = p.coeff (d - k)` for
`k ≤ d`. -/
noncomputable def revPoly (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff (d - k)) * X ^ k

private theorem aeval_ofReal (p : ℝ[X]) (x : ℝ) : p.aeval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range]
  simp [Complex.coe_algebraMap]

private theorem coeff_revPoly (d : ℕ) (p : ℝ[X]) (k : ℕ) :
    (revPoly d p).coeff k = if k ≤ d then p.coeff (d - k) else 0 := by
  simp only [revPoly, Polynomial.finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one,
    mul_zero]
  by_cases hk : k ≤ d
  · simp only [hk, ↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hk'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  · simp only [hk, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [show k ≠ j by omega]

private theorem natDegree_revPoly_le (d : ℕ) (p : ℝ[X]) : (revPoly d p).natDegree ≤ d := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  simp [coeff_revPoly, show ¬k ≤ d by omega]

private theorem revPoly_zero (d : ℕ) : revPoly d 0 = 0 := by
  ext k; simp [coeff_revPoly]

private theorem revPoly_add (d : ℕ) (p q : ℝ[X]) :
    revPoly d (p + q) = revPoly d p + revPoly d q := by
  ext k; by_cases hk : k ≤ d <;> simp [coeff_revPoly, hk]

private theorem revPoly_sub (d : ℕ) (p q : ℝ[X]) :
    revPoly d (p - q) = revPoly d p - revPoly d q := by
  ext k; by_cases hk : k ≤ d <;> simp [coeff_revPoly, hk]

private theorem revPoly_C_mul (d : ℕ) (c : ℝ) (p : ℝ[X]) :
    revPoly d (C c * p) = C c * revPoly d p := by
  ext k; by_cases hk : k ≤ d <;> simp [coeff_revPoly, hk]

private theorem revPoly_C (c : ℝ) : revPoly 0 (C c) = C c := by
  ext k; cases k <;> simp [coeff_revPoly]

private theorem revPoly_revPoly {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    revPoly d (revPoly d p) = p := by
  ext k
  by_cases hk : k ≤ d
  · simp [coeff_revPoly, hk, Nat.sub_sub_self hk]
  · simp only [coeff_revPoly, hk, ↓reduceIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

private theorem aeval_revPoly {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {z : ℂ} (hz : z ≠ 0) :
    (revPoly d p).aeval z = z ^ d * p.aeval z⁻¹ := by
  have hpeval : p.aeval z⁻¹ = ∑ j ∈ Finset.range (d + 1), (p.coeff j : ℂ) * (z⁻¹) ^ j := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hp)]
    simp
  rw [hpeval, Finset.mul_sum]
  simp only [revPoly, map_sum, map_mul, aeval_C, aeval_X_pow, Complex.coe_algebraMap]
  rw [← Finset.sum_range_reflect (fun k ↦ (p.coeff (d - k) : ℂ) * z ^ k) (d + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : d + 1 - 1 - j = d - j := by omega
  rw [hsub, Nat.sub_sub_self hjle]
  have hpow : z ^ (d - j) = z ^ d * (z⁻¹) ^ j := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero j hz), ← pow_add,
      Nat.sub_add_cancel hjle]
  rw [hpow]; ring

private theorem aeval_revPoly_exp {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (θ : ℝ) :
    (revPoly d p).aeval (Complex.exp (θ * Complex.I)) =
      Complex.exp ((d : ℂ) * θ * Complex.I) * star (p.aeval (Complex.exp (θ * Complex.I))) := by
  rw [aeval_revPoly hp (Complex.exp_ne_zero _), ← Complex.exp_nat_mul]
  have hinv : (Complex.exp (θ * Complex.I))⁻¹ = star (Complex.exp (θ * Complex.I)) := by
    rw [← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
    simp [mul_comm]
  have hconj : p.aeval (star (Complex.exp (θ * Complex.I))) =
      star (p.aeval (Complex.exp (θ * Complex.I))) := by
    rw [aeval_eq_sum_range, aeval_eq_sum_range, star_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp
  rw [hinv, hconj]
  congr 2; ring

private theorem eval_revPoly {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) {x : ℝ} (hx : x ≠ 0) :
    (revPoly d p).eval x = x ^ d * p.eval x⁻¹ := by
  have hc := aeval_revPoly hp (z := (x : ℂ)) (Complex.ofReal_ne_zero.mpr hx)
  rw [aeval_ofReal, ← Complex.ofReal_inv, aeval_ofReal] at hc
  exact_mod_cast hc

private theorem poly_eq_of_eval_eq_nonzero {p q : ℝ[X]}
    (h : ∀ x : ℝ, x ≠ 0 → p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let s : Finset ℝ := insert 0 (p - q).roots.toFinset
  have hinf : (Set.univ : Set ℝ).Infinite := Set.infinite_univ
  obtain ⟨x, _, hx⟩ := hinf.exists_notMem_finset s
  have hx0 : x ≠ 0 := fun h0 ↦ hx (by simp [s, h0])
  have hroot : x ∈ (p - q).roots := by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h x hx0, sub_self]
  exact hx (by simp [s, hroot])

private theorem revPoly_mul {d₁ d₂ : ℕ} {p q : ℝ[X]} (hp : p.natDegree ≤ d₁)
    (hq : q.natDegree ≤ d₂) :
    revPoly (d₁ + d₂) (p * q) = revPoly d₁ p * revPoly d₂ q := by
  refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
  have hpq : (p * q).natDegree ≤ d₁ + d₂ :=
    (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp hq)
  rw [eval_revPoly hpq hx, eval_mul, eval_mul, eval_revPoly hp hx, eval_revPoly hq hx, pow_add]
  ring

private theorem revPoly_X_mul (d : ℕ) (p : ℝ[X]) :
    revPoly (d + 1) (X * p) = revPoly d p := by
  ext k
  by_cases hk : k ≤ d
  · have hk1 : k ≤ d + 1 := Nat.le_succ_of_le hk
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    simp [coeff_revPoly, hk, hk1, hsub, coeff_X_mul]
  · by_cases hkeq : k = d + 1
    · subst hkeq
      simp [coeff_revPoly]
    · simp [coeff_revPoly, hk, show ¬k ≤ d + 1 by omega]

private theorem revPoly_X_sub_C (a : ℝ) : revPoly 1 (X - C a) = 1 - C a * X := by
  ext k
  rcases k with _ | _ | k
  · simp [coeff_revPoly]
  · simp [coeff_revPoly, Polynomial.coeff_one]
  · simp [coeff_revPoly, Polynomial.coeff_one]

private theorem revPoly_X_pow (d : ℕ) : revPoly (2 * d) (X ^ d) = X ^ d := by
  ext k
  by_cases hk : k = d
  · subst hk; simp [coeff_revPoly, show k ≤ 2 * k by omega, show 2 * k - k = k by omega]
  · by_cases hle : k ≤ 2 * d
    · simp [coeff_revPoly, hle, hk, show 2 * d - k ≠ d by omega]
    · simp [coeff_revPoly, hle, hk]

/-- For a palindromic polynomial `H` of degree `≤ 2d`, `e^{-i d θ} H(e^{i θ})` is real. -/
private theorem im_exp_neg_mul_aeval_eq_zero {d : ℕ} {H : ℝ[X]} (hdeg : H.natDegree ≤ 2 * d)
    (hpal : revPoly (2 * d) H = H) (θ : ℝ) :
    (Complex.exp (-(d : ℂ) * θ * Complex.I) * H.aeval (Complex.exp (θ * Complex.I))).im = 0 := by
  set w : ℂ := Complex.exp (-(d : ℂ) * θ * Complex.I) * H.aeval (Complex.exp (θ * Complex.I))
  have hconj : star w = w := by
    have hrev := congrArg (Polynomial.aeval (Complex.exp (θ * Complex.I))) hpal
    rw [aeval_revPoly_exp hdeg θ] at hrev
    have hstar : star (Complex.exp (-(d : ℂ) * θ * Complex.I)) =
        Complex.exp ((d : ℂ) * θ * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp [mul_assoc]
    have hexp2 : Complex.exp (-(d : ℂ) * θ * Complex.I) *
        Complex.exp (((2 * d : ℕ) : ℂ) * θ * Complex.I) =
        Complex.exp ((d : ℂ) * θ * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc star w = star (H.aeval (Complex.exp (θ * Complex.I))) *
            star (Complex.exp (-(d : ℂ) * θ * Complex.I)) := star_mul _ _
      _ = Complex.exp ((d : ℂ) * θ * Complex.I) * star (H.aeval (Complex.exp (θ * Complex.I))) := by
            rw [hstar, mul_comm]
      _ = Complex.exp (-(d : ℂ) * θ * Complex.I) *
            (Complex.exp (((2 * d : ℕ) : ℂ) * θ * Complex.I) *
              star (H.aeval (Complex.exp (θ * Complex.I)))) := by
            rw [← mul_assoc, hexp2]
      _ = w := by rw [hrev]
  have him : (star w).im = -w.im := Complex.conj_im w
  rw [hconj] at him
  linarith

/-- Minimal real quadratic for a non-real complex number `r`: `X² - 2 Re(r) X + ‖r‖²`. -/
private noncomputable def realQuad (r : ℂ) : ℝ[X] :=
  X ^ 2 - C (2 * r.re) * X + C (‖r‖ ^ 2)

private theorem natDegree_realQuad (r : ℂ) : (realQuad r).natDegree = 2 := by
  unfold realQuad
  have h1 : (C (2 * r.re) * X).natDegree < (X ^ 2 : ℝ[X]).natDegree := by
    refine lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) ?_
    simp
  have h2 : (C (‖r‖ ^ 2) : ℝ[X]).natDegree < (X ^ 2 - C (2 * r.re) * X).natDegree := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1]
    simp
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h2,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1]
  simp

private theorem realQuad_monic (r : ℂ) : (realQuad r).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_realQuad]
  simp only [realQuad, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
  norm_num

private theorem aeval_realQuad (r z : ℂ) :
    (realQuad r).aeval z = (z - r) * (z - star r) := by
  simp only [realQuad, map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C,
    Complex.coe_algebraMap]
  have hns : ‖r‖ ^ 2 = r.re ^ 2 + r.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  apply Complex.ext
  · simp [sq]; linarith [hns]
  · simp [sq]; ring

private theorem realQuad_dvd_of_aeval_zero {p : ℝ[X]} {r : ℂ} (him : r.im ≠ 0)
    (hroot : p.aeval r = 0) : realQuad r ∣ p := by
  have hmon := realQuad_monic r
  have hdiv := Polynomial.modByMonic_add_div p (realQuad r)
  set rem := p %ₘ realQuad r
  have hdeg : rem.degree < (realQuad r).degree := Polynomial.degree_modByMonic_lt p hmon
  have hdeg2 : (realQuad r).degree = 2 := by
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, natDegree_realQuad]; rfl
  have hrem_nat : rem.natDegree ≤ 1 := by
    by_cases hr0 : rem = 0
    · simp [hr0]
    · rw [Polynomial.degree_eq_natDegree hr0, hdeg2] at hdeg
      have : rem.natDegree < 2 := WithBot.coe_lt_coe.mp hdeg
      omega
  have hrem_eq : rem = C (rem.coeff 0) + C (rem.coeff 1) * X := by
    ext k
    rcases k with _ | _ | k
    · simp
    · simp
    · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : rem.natDegree < k + 2)]
  have hrem_zero : rem.aeval r = 0 := by
    have h0 := congrArg (Polynomial.aeval r) hdiv
    rw [map_add, map_mul, aeval_realQuad, sub_self, zero_mul, zero_mul, add_zero] at h0
    rw [h0, hroot]
  rw [hrem_eq] at hrem_zero
  simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hrem_zero
  have hc1 : rem.coeff 1 = 0 := by
    have h := congrArg Complex.im hrem_zero
    simp at h
    exact h.resolve_right him
  have hc0 : rem.coeff 0 = 0 := by
    have h := congrArg Complex.re hrem_zero
    simpa [hc1] using h
  have hrem0 : rem = 0 := by rw [hrem_eq, hc0, hc1]; simp
  rw [hrem0, zero_add] at hdiv
  exact ⟨p /ₘ realQuad r, hdiv.symm⟩

private theorem revPoly_realQuad_of_norm_one {r : ℂ} (hr : ‖r‖ = 1) :
    revPoly 2 (realQuad r) = realQuad r := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [coeff_revPoly, realQuad, hr, Polynomial.coeff_one]
  · simp [coeff_revPoly, realQuad]
  · simp [coeff_revPoly, realQuad, hr, Polynomial.coeff_one]
  · simp only [coeff_revPoly, show ¬k + 3 ≤ 2 by omega, ↓reduceIte, realQuad, Polynomial.coeff_add,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    simp [show k + 3 ≠ 2 by omega]

private theorem revPoly_realQuad_eq {r : ℂ} (hr : r ≠ 0) :
    revPoly 2 (realQuad r) = C (‖r‖ ^ 2) * realQuad r⁻¹ := by
  refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
  have hdeg : (realQuad r).natDegree ≤ 2 := le_of_eq (natDegree_realQuad r)
  rw [eval_revPoly hdeg hx]
  have hre : (r⁻¹).re = r.re / ‖r‖ ^ 2 := by
    rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  have hnorm : ‖r⁻¹‖ = ‖r‖⁻¹ := norm_inv r
  simp only [realQuad, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, hre, hnorm]
  have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  field_simp [hx, hrn]
  ring

private theorem real_fejer_riesz_aux :
    ∀ d : ℕ, ∀ H : ℝ[X],
      H.natDegree ≤ 2 * d →
      revPoly (2 * d) H = H →
      (∀ θ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * θ * Complex.I) *
        H.aeval (Complex.exp (θ * Complex.I))).re) →
      ∃ G : ℝ[X], G.natDegree ≤ d ∧ H = G * revPoly d G := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro H hdeg hpal hnonneg
    by_cases hH0 : H = 0
    · exact ⟨0, by simp, by simp [hH0, revPoly_zero]⟩
    rcases d with _ | d
    · -- Base case d = 0
      have hH_const : H = C (H.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hdeg
      have hc0 : 0 ≤ H.coeff 0 := by
        have h0 := hnonneg 0
        rw [hH_const] at h0
        simpa using h0
      refine ⟨C (Real.sqrt (H.coeff 0)), by simp, ?_⟩
      rw [revPoly_C, ← map_mul, Real.mul_self_sqrt hc0, ← hH_const]
    · -- Inductive step: degree ≤ 2 * (d + 1)
      by_cases hc0 : H.coeff 0 = 0
      · -- Subcase 1: root at 0
        have hXdvd : X ∣ H := Polynomial.X_dvd_iff.mpr hc0
        obtain ⟨H₁, hH₁⟩ := hXdvd
        have hH₁_deg : H₁.natDegree ≤ 2 * d := by
          refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
          have hck : H.coeff (k + 1) = H₁.coeff k := by rw [hH₁, coeff_X_mul]
          rw [← hck]
          by_cases hk2 : k + 1 = 2 * (d + 1)
          · have hrev := congrArg (fun p ↦ p.coeff 0) hpal
            rw [coeff_revPoly] at hrev
            simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, hc0] at hrev
            rw [hk2]; exact hrev
          · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        have hH₁_pal : revPoly (2 * d) H₁ = H₁ := by
          ext k
          by_cases hk : k ≤ 2 * d
          · simp only [coeff_revPoly, hk, ↓reduceIte]
            have h1 : H₁.coeff (2 * d - k) = H.coeff (2 * d - k + 1) := by
              rw [hH₁, coeff_X_mul]
            have h2 : H₁.coeff k = H.coeff (k + 1) := by rw [hH₁, coeff_X_mul]
            have hrev := congrArg (fun p ↦ p.coeff (k + 1)) hpal
            simp only [coeff_revPoly, show k + 1 ≤ 2 * (d + 1) by omega, ↓reduceIte] at hrev
            have hsub : 2 * (d + 1) - (k + 1) = 2 * d - k + 1 := by omega
            rw [h1, h2, ← hsub, hrev]
          · simp only [coeff_revPoly, hk, ↓reduceIte]
            exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
        have hH₁_nn : ∀ θ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * θ * Complex.I) *
            H₁.aeval (Complex.exp (θ * Complex.I))).re := by
          intro θ
          have h := hnonneg θ
          rw [hH₁, map_mul, aeval_X] at h
          have heq : Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) *
              (Complex.exp (θ * Complex.I) * H₁.aeval (Complex.exp (θ * Complex.I))) =
              Complex.exp (-(d : ℂ) * θ * Complex.I) * H₁.aeval (Complex.exp (θ * Complex.I)) := by
            rw [← mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rwa [heq] at h
        obtain ⟨G₁, hG₁_deg, hG₁_eq⟩ := ih d (Nat.lt_succ_self d) H₁ hH₁_deg hH₁_pal hH₁_nn
        refine ⟨X * G₁, ?_, ?_⟩
        · exact (Polynomial.natDegree_mul_le).trans (by simp; omega)
        · rw [revPoly_X_mul d G₁, mul_assoc, ← hG₁_eq, hH₁]
      · -- Subcase 2: H.coeff 0 ≠ 0, so H has degree 2 * (d + 1) ≥ 2
        have hH_top : H.coeff (2 * (d + 1)) ≠ 0 := by
          have hrev := congrArg (fun p ↦ p.coeff 0) hpal
          rw [coeff_revPoly] at hrev
          simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hrev
          rwa [hrev]
        have hH_deg_eq : H.natDegree = 2 * (d + 1) :=
          le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hH_top)
        have hdeg_pos : 0 < (H.map (algebraMap ℝ ℂ)).degree := by
          have hnd : (H.map (algebraMap ℝ ℂ)).natDegree = 2 * (d + 1) := by
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hH_deg_eq]
          rw [Polynomial.degree_eq_natDegree (by intro h0; simp [h0] at hnd), hnd]
          exact WithBot.coe_pos.mpr (Nat.mul_pos (by decide) (Nat.succ_pos d))
        obtain ⟨r, hr_root⟩ := IsAlgClosed.exists_root (H.map (algebraMap ℝ ℂ)) (ne_of_gt hdeg_pos)
        have hr_aeval : H.aeval r = 0 := by
          simpa [Polynomial.IsRoot, Polynomial.aeval_def, Polynomial.eval_map] using hr_root
        have hr_ne0 : r ≠ 0 := by
          intro h0; subst h0
          have : (H.coeff 0 : ℂ) = 0 := by simpa [Polynomial.aeval_def] using hr_aeval
          exact hc0 (Complex.ofReal_eq_zero.mp this)
        -- Helper: any nonzero real polynomial avoids zero arbitrarily close to θ on the unit circle
        have hexists_nz : ∀ (Q : ℝ[X]), Q ≠ 0 → ∀ (θ : ℝ) (n : ℕ),
            ∃ t : ℝ, t ∈ Set.Ioo θ (θ + 1 / (n + 2 : ℝ)) ∧
              Q.aeval (Complex.exp (t * Complex.I)) ≠ 0 := by
          intro Q hQ0 θ n
          have hQc0 : Q.map (algebraMap ℝ ℂ) ≠ 0 := by
            intro h0
            exact hQ0 (Polynomial.map_injective (algebraMap ℝ ℂ)
              (algebraMap ℝ ℂ).injective (by simpa using h0))
          have hIoo_inf : (Set.Ioo θ (θ + 1 / (n + 2 : ℝ))).Infinite :=
            Set.Ioo_infinite (by linarith [show (0 : ℝ) < 1 / (n + 2 : ℝ) by positivity])
          have hinj : Set.InjOn (fun t : ℝ ↦ Complex.exp (t * Complex.I))
              (Set.Ioo θ (θ + 1 / (n + 2 : ℝ))) := by
            intro t₁ ht₁ t₂ ht₂ heq
            rw [Complex.exp_eq_exp_iff_exists_int] at heq
            obtain ⟨m, hm⟩ := heq
            have him := congrArg Complex.im hm
            simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
              Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_add] at him
            have hdiff : |t₁ - t₂| < 1 := by
              have h1 : 1 / (n + 2 : ℝ) ≤ 1 :=
                div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
              rw [abs_lt]; constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
            have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            have hm0 : m = 0 := by
              by_contra hne
              have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
              have hge : 2 * Real.pi ≤ |t₁ - t₂| := by
                have heq' : t₁ - t₂ = (m : ℝ) * (2 * Real.pi) := by linarith
                rw [heq', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
                nlinarith
              linarith
            subst hm0; simp at him; linarith
          have himg_inf : ((fun t : ℝ ↦ Complex.exp (t * Complex.I)) ''
              Set.Ioo θ (θ + 1 / (n + 2 : ℝ))).Infinite := hIoo_inf.image hinj
          obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ :=
            himg_inf.exists_notMem_finset (Q.map (algebraMap ℝ ℂ)).roots.toFinset
          refine ⟨t, ht, fun h0 ↦ hz ?_⟩
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hQc0, Polynomial.IsRoot,
            ← Polynomial.eval₂_eq_eval_map]
          simpa [Polynomial.aeval_def] using h0
        -- Helper: factor out Q * revPoly k Q when k ∈ {1, 2}
        have hreduce : ∀ (k : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d + 1) (Q : ℝ[X]),
            Q.natDegree = k →
            (Q * revPoly k Q) ∣ H →
            ∃ G : ℝ[X], G.natDegree ≤ d + 1 ∧ H = G * revPoly (d + 1) G := by
          intro k hk hkd Q hQdeg hQdvd
          obtain ⟨H₁, hH₁⟩ := hQdvd
          have hQ0 : Q ≠ 0 := fun h0 ↦ by simp [h0] at hQdeg; omega
          have hQrev_deg : (revPoly k Q).natDegree ≤ k := natDegree_revPoly_le k Q
          have hQrev0 : revPoly k Q ≠ 0 := by
            intro h0
            have h1 := revPoly_revPoly (le_of_eq hQdeg)
            rw [h0, revPoly_zero] at h1
            exact hQ0 h1.symm
          have hQR0 : Q * revPoly k Q ≠ 0 := mul_ne_zero hQ0 hQrev0
          have hH₁0 : H₁ ≠ 0 := fun h0 ↦ hH0 (by rw [hH₁, h0, mul_zero])
          have hQrev_deg_eq : (revPoly k Q).natDegree = k := by
            -- Wait: what if Q.coeff 0 = 0? We only apply hreduce when Q(0) ≠ 0!
            -- Actually, (Q * revPoly k Q).natDegree ≤ 2k; we get H₁.natDegree ≤ 2(d+1-k) if
            -- (Q * revPoly k Q).natDegree = 2k, i.e. Q.coeff 0 ≠ 0!
            -- Notice H.coeff 0 ≠ 0 and Q ∣ H implies Q.coeff 0 ≠ 0!
            have hQ_c0 : Q.coeff 0 ≠ 0 := by
              intro h0
              have : H.coeff 0 = 0 := by
                rw [hH₁, mul_assoc, Polynomial.mul_coeff_zero, h0, zero_mul]
              exact hc0 this
            refine le_antisymm hQrev_deg (Polynomial.le_natDegree_of_ne_zero ?_)
            simp only [coeff_revPoly, le_rfl, ↓reduceIte, Nat.sub_self]
            exact hQ_c0
          have hQR_deg : (Q * revPoly k Q).natDegree = 2 * k := by
            rw [Polynomial.natDegree_mul hQ0 hQrev0, hQdeg, hQrev_deg_eq]; omega
          have hH₁_deg : H₁.natDegree ≤ 2 * (d + 1 - k) := by
            have hmul := Polynomial.natDegree_mul hQR0 hH₁0
            rw [← hH₁, hH_deg_eq, hQR_deg] at hmul
            omega
          have hQR_pal : revPoly (2 * k) (Q * revPoly k Q) = Q * revPoly k Q := by
            rw [show 2 * k = k + k by omega, revPoly_mul (le_of_eq hQdeg) hQrev_deg,
              revPoly_revPoly (le_of_eq hQdeg), mul_comm]
          have hH₁_pal : revPoly (2 * (d + 1 - k)) H₁ = H₁ := by
            have h1 := hpal
            rw [hH₁, show 2 * (d + 1) = 2 * k + 2 * (d + 1 - k) by omega,
              revPoly_mul (le_of_eq hQR_deg) hH₁_deg, hQR_pal] at h1
            exact mul_left_cancel₀ hQR0 h1
          have hH₁_nn : ∀ θ : ℝ, 0 ≤ (Complex.exp (-((d + 1 - k : ℕ) : ℂ) * θ * Complex.I) *
              H₁.aeval (Complex.exp (θ * Complex.I))).re := by
            have hcont : Continuous (fun θ : ℝ ↦
                (Complex.exp (-((d + 1 - k : ℕ) : ℂ) * θ * Complex.I) *
                  H₁.aeval (Complex.exp (θ * Complex.I))).re) := by
              have h1 : Continuous (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) := by fun_prop
              have h2 : Continuous (fun θ : ℝ ↦
                  Complex.exp (-((d + 1 - k : ℕ) : ℂ) * θ * Complex.I)) := by fun_prop
              have h3 : Continuous (fun z : ℂ ↦ H₁.aeval z) := by
                simpa [Polynomial.aeval_def, Polynomial.eval_map] using
                  (H₁.map (algebraMap ℝ ℂ)).continuous
              exact Complex.continuous_re.comp (h2.mul (h3.comp h1))
            have hpt : ∀ θ : ℝ, Q.aeval (Complex.exp (θ * Complex.I)) ≠ 0 →
                0 ≤ (Complex.exp (-((d + 1 - k : ℕ) : ℂ) * θ * Complex.I) *
                  H₁.aeval (Complex.exp (θ * Complex.I))).re := by
              intro θ hQθ
              have h := hnonneg θ
              have hfactor : Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) *
                  H.aeval (Complex.exp (θ * Complex.I)) =
                  ((‖Q.aeval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) *
                    (Complex.exp (-((d + 1 - k : ℕ) : ℂ) * θ * Complex.I) *
                      H₁.aeval (Complex.exp (θ * Complex.I))) := by
                rw [hH₁, map_mul, map_mul, aeval_revPoly_exp (le_of_eq hQdeg) θ]
                have hnorm_sq : Q.aeval (Complex.exp (θ * Complex.I)) *
                    star (Q.aeval (Complex.exp (θ * Complex.I))) =
                    ((‖Q.aeval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
                  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                    Complex.ofReal_pow]
                have hexp : Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) *
                    Complex.exp ((k : ℂ) * θ * Complex.I) =
                    Complex.exp (-((d + 1 - k : ℕ) : ℂ) * θ * Complex.I) := by
                  rw [← Complex.exp_add]
                  congr 1
                  have hk_cast : ((d + 1 - k : ℕ) : ℂ) = ((d + 1 : ℕ) : ℂ) - (k : ℂ) :=
                    Nat.cast_sub hkd
                  rw [hk_cast]; ring
                calc Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) *
                      (Q.aeval (Complex.exp (θ * Complex.I)) *
                        (Complex.exp ((k : ℂ) * θ * Complex.I) *
                          star (Q.aeval (Complex.exp (θ * Complex.I)))) *
                        H₁.aeval (Complex.exp (θ * Complex.I)))
                    = (Q.aeval (Complex.exp (θ * Complex.I)) *
                        star (Q.aeval (Complex.exp (θ * Complex.I)))) *
                      ((Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) *
                        Complex.exp ((k : ℂ) * θ * Complex.I)) *
                        H₁.aeval (Complex.exp (θ * Complex.I))) := by ring
                  _ = _ := by rw [hnorm_sq, hexp]
              rw [hfactor, Complex.re_ofReal_mul] at h
              have hpos : 0 < ‖Q.aeval (Complex.exp (θ * Complex.I))‖ ^ 2 :=
                sq_pos_of_pos (norm_pos_iff.mpr hQθ)
              exact nonneg_of_mul_nonneg_right h hpos
            intro θ
            choose seq hseq_mem hseq_nz using fun n : ℕ ↦ hexists_nz Q hQ0 θ n
            have htend : Filter.Tendsto seq Filter.atTop (nhds θ) := by
              have hhi : Filter.Tendsto (fun n : ℕ ↦ θ + 1 / (n + 2 : ℝ))
                  Filter.atTop (nhds θ) := by
                have h0 : Filter.Tendsto (fun n : ℕ ↦ 1 / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
                  tendsto_const_nhds.div_atTop
                    (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                simpa using tendsto_const_nhds.add h0
              exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
                (fun n ↦ le_of_lt (hseq_mem n).1) (fun n ↦ le_of_lt (hseq_mem n).2)
            have hf_tend := (hcont.tendsto θ).comp htend
            exact ge_of_tendsto' hf_tend fun n ↦ hpt (seq n) (hseq_nz n)
          obtain ⟨G₁, hG₁_deg, hG₁_eq⟩ :=
            ih (d + 1 - k) (by omega) H₁ hH₁_deg hH₁_pal hH₁_nn
          refine ⟨Q * G₁, ?_, ?_⟩
          · exact (Polynomial.natDegree_mul_le).trans (by omega)
          · rw [show d + 1 = k + (d + 1 - k) by omega, revPoly_mul (le_of_eq hQdeg) hG₁_deg]
            calc H = Q * revPoly k Q * H₁ := hH₁
              _ = Q * revPoly k Q * (G₁ * revPoly (d + 1 - k) G₁) := by rw [hG₁_eq]
              _ = Q * G₁ * (revPoly k Q * revPoly (d + 1 - k) G₁) := by ring
        -- Split on whether r is real or non-real
        by_cases hrim : r.im = 0
        · -- Subcase 2a/2b: r is real (r = a : ℝ)
          set a : ℝ := r.re
          have hra : r = (a : ℂ) := Complex.ext rfl hrim
          have ha0 : a ≠ 0 := fun h0 ↦ hr_ne0 (by rw [hra, h0]; simp)
          have ha_root : H.eval a = 0 := by
            rw [hra, aeval_ofReal] at hr_aeval
            exact Complex.ofReal_eq_zero.mp hr_aeval
          set L : ℝ[X] := X - C a
          have hLdeg : L.natDegree = 1 := Polynomial.natDegree_X_sub_C a
          have hLdvd : L ∣ H := Polynomial.dvd_iff_isRoot.mpr ha_root
          obtain ⟨Q, hQ⟩ := hLdvd
          have hQdvd : revPoly 1 L ∣ Q := by
            by_cases ha1 : a ^ 2 = 1
            · -- Subcase 2b: a = ±1, prove Q.eval a = 0 algebraically from palindromicity!
              have hQ0 : Q ≠ 0 := fun h0 ↦ hH0 (by rw [hQ, h0, mul_zero])
              have hQdeg : Q.natDegree ≤ 2 * d + 1 := by
                have hmul := Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hQ0
                rw [← hQ, hH_deg_eq, hLdeg] at hmul
                omega
              have hrevL : revPoly 1 L = C (-a) * L := by
                rw [revPoly_X_sub_C]; ext k
                rcases k with _ | _ | k
                · simp [L]; nlinarith
                · simp [L, Polynomial.coeff_one]
                · simp [L, Polynomial.coeff_one, Polynomial.coeff_X]
              have hQpal : Q = C (-a) * revPoly (2 * d + 1) Q := by
                have h1 := hpal
                rw [hQ, show 2 * (d + 1) = 1 + (2 * d + 1) by omega,
                  revPoly_mul (le_of_eq hLdeg) hQdeg, hrevL, mul_assoc] at h1
                have h2 : L * (C (-a) * revPoly (2 * d + 1) Q) = L * Q := by
                  calc L * (C (-a) * revPoly (2 * d + 1) Q)
                      = C (-a) * (L * revPoly (2 * d + 1) Q) := by ring
                    _ = L * Q := h1
                exact (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero a) h2).symm
              have hQa : Q.eval a = 0 := by
                have h2 := congrArg (Polynomial.eval a) hQpal
                rw [eval_mul, eval_C, eval_revPoly hQdeg ha0] at h2
                have hainv : a⁻¹ = a := by
                  field_simp [ha0]; nlinarith
                have hapow : a ^ (2 * d + 1) = a := by
                  rw [pow_succ, pow_mul, ha1, one_pow, one_mul]
                rw [hainv, hapow] at h2
                nlinarith
              obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hQa
              refine ⟨C (-a) * Q₁, ?_⟩
              rw [hrevL, hQ₁]
              calc L * Q₁ = C (a ^ 2) * (L * Q₁) := by rw [ha1, map_one, one_mul]
                _ = C (-a) * L * (C (-a) * Q₁) := by
                    rw [show C (-a) * L * (C (-a) * Q₁) = (C (-a) * C (-a)) * (L * Q₁) by ring,
                      ← map_mul]; congr 2; ring
            · -- Subcase 2a: a² ≠ 1, so a⁻¹ ≠ a is a root of Q
              have hinv_root : H.eval a⁻¹ = 0 := by
                have h1 := congrArg (Polynomial.eval a⁻¹) hpal
                rw [eval_revPoly hdeg (inv_ne_zero ha0), inv_inv, ha_root, mul_zero] at h1
                exact h1.symm
              rw [hQ, eval_mul, eval_sub, eval_X, eval_C] at hinv_root
              have hne : a⁻¹ - a ≠ 0 := by
                intro h0
                have h1 : a⁻¹ = a := sub_eq_zero.mp h0
                have h2 : a * a = 1 := by
                  calc a * a = a⁻¹ * a := by rw [h1]
                    _ = 1 := inv_mul_cancel₀ ha0
                exact ha1 (by nlinarith)
              have hQinv : Q.eval a⁻¹ = 0 := (mul_eq_zero.mp hinv_root).resolve_left hne
              obtain ⟨Q₁, hQ₁⟩ := Polynomial.dvd_iff_isRoot.mpr hQinv
              refine ⟨C (-a⁻¹) * Q₁, ?_⟩
              rw [revPoly_X_sub_C, hQ₁]
              have hlin : (1 - C a * X) * C (-a⁻¹) = X - C a⁻¹ := by
                calc (1 - C a * X) * C (-a⁻¹)
                    = C (-a⁻¹) - (C a * C (-a⁻¹)) * X := by ring
                  _ = C (-a⁻¹) - C (a * (-a⁻¹)) * X := by rw [← Polynomial.C_mul]
                  _ = C (-a⁻¹) - C (-1) * X := by
                      rw [mul_neg, mul_inv_cancel₀ ha0]
                  _ = X - C a⁻¹ := by simp; ring
              calc (X - C a⁻¹) * Q₁ = (1 - C a * X) * C (-a⁻¹) * Q₁ := by rw [hlin]
                _ = (1 - C a * X) * (C (-a⁻¹) * Q₁) := by ring
          obtain ⟨H₁, hH₁⟩ := hQdvd
          exact hreduce 1 le_rfl (by omega) L hLdeg ⟨H₁, by rw [hQ, hH₁]; ring⟩
        · -- Subcase 2c/2d: r is non-real (r.im ≠ 0)
          set M : ℝ[X] := realQuad r
          have hMdeg : M.natDegree = 2 := natDegree_realQuad r
          have hMdvd : M ∣ H := realQuad_dvd_of_aeval_zero hrim hr_aeval
          obtain ⟨Q, hQ⟩ := hMdvd
          have hQ0 : Q ≠ 0 := fun h0 ↦ hH0 (by rw [hQ, h0, mul_zero])
          have hM0 : M ≠ 0 := (realQuad_monic r).ne_zero
          have hQdeg : Q.natDegree = 2 * d := by
            have hmul := Polynomial.natDegree_mul hM0 hQ0
            rw [← hQ, hH_deg_eq, hMdeg] at hmul
            omega
          by_cases hnorm1 : ‖r‖ = 1
          · -- Subcase 2d: ‖r‖ = 1, M = revPoly 2 M, prove M ∣ Q via sign change of cos θ - r.re
            have hMpal : revPoly 2 M = M := revPoly_realQuad_of_norm_one hnorm1
            have hQpal : revPoly (2 * d) Q = Q := by
              have h1 := hpal
              rw [hQ, show 2 * (d + 1) = 2 + 2 * d by omega,
                revPoly_mul (le_of_eq hMdeg) (le_of_eq hQdeg), hMpal] at h1
              exact mul_left_cancel₀ hM0 h1
            have hrre_lt : |r.re| < 1 := by
              have hsq : r.re ^ 2 + r.im ^ 2 = 1 := by
                have := Complex.normSq_eq_norm_sq r
                rw [Complex.normSq_apply, hnorm1] at this
                linarith
              have him_pos : 0 < r.im ^ 2 := sq_pos_of_ne_zero hrim
              rw [abs_lt]
              constructor <;> nlinarith
            set α : ℝ := Real.arccos r.re
            have hα_pos : 0 < α :=
              Real.arccos_pos.mpr (abs_lt.mp hrre_lt).2
            have hα_lt : α < Real.pi :=
              Real.arccos_lt_pi.mpr (abs_lt.mp hrre_lt).1
            have hcosα : Real.cos α = r.re :=
              Real.cos_arccos (le_of_lt (abs_lt.mp hrre_lt).1) (le_of_lt (abs_lt.mp hrre_lt).2)
            -- Real-valued function q(θ) = Re(e^{-i d θ} Q(e^{i θ}))
            let qf : ℝ → ℝ := fun θ ↦
              (Complex.exp (-(d : ℂ) * θ * Complex.I) * Q.aeval (Complex.exp (θ * Complex.I))).re
            have hMtrig : ∀ θ : ℝ,
                Complex.exp (-(θ : ℂ) * Complex.I) * M.aeval (Complex.exp (θ * Complex.I)) =
                  ((2 * (Real.cos θ - r.re) : ℝ) : ℂ) := by
              intro θ
              simp only [M, realQuad, hnorm1, one_pow, map_add, map_sub, map_mul, map_pow,
                aeval_X, aeval_C, Complex.coe_algebraMap, Complex.ofReal_one]
              have h1 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) = 1 := by
                rw [← Complex.exp_add]; simp
              have h2 : Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ 2 =
                  Complex.exp (θ * Complex.I) := by
                rw [sq, ← mul_assoc, h1, one_mul]
              have hcos_eq : Complex.exp (θ * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I) =
                  ((2 * Real.cos θ : ℝ) : ℂ) := by
                rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by ring,
                  Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
                push_cast; ring
              calc Complex.exp (-(θ : ℂ) * Complex.I) *
                    (Complex.exp (θ * Complex.I) ^ 2 -
                      (2 : ℂ) * (r.re : ℂ) * Complex.exp (θ * Complex.I) + 1)
                  = (Complex.exp (-(θ : ℂ) * Complex.I) * Complex.exp (θ * Complex.I) ^ 2 +
                      Complex.exp (-(θ : ℂ) * Complex.I)) -
                    ↑(2 * r.re) * (Complex.exp (-(θ : ℂ) * Complex.I) *
                      Complex.exp (θ * Complex.I)) := by push_cast; ring
                _ = ↑(2 * Real.cos θ) - ↑(2 * r.re) * 1 := by rw [h2, hcos_eq, h1]
                _ = ↑(2 * (Real.cos θ - r.re)) := by push_cast; ring
            have hprod_nn : ∀ θ : ℝ, 0 ≤ 2 * (Real.cos θ - r.re) * qf θ := by
              intro θ
              have h := hnonneg θ
              have hfac : Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) *
                  H.aeval (Complex.exp (θ * Complex.I)) =
                  ((2 * (Real.cos θ - r.re) : ℝ) : ℂ) *
                    (Complex.exp (-(d : ℂ) * θ * Complex.I) *
                      Q.aeval (Complex.exp (θ * Complex.I))) := by
                rw [hQ, map_mul, ← hMtrig θ]
                have hexp : Complex.exp (-((d + 1 : ℕ) : ℂ) * θ * Complex.I) =
                    Complex.exp (-(θ : ℂ) * Complex.I) *
                      Complex.exp (-(d : ℂ) * θ * Complex.I) := by
                  rw [← Complex.exp_add]; congr 1; push_cast; ring
                rw [hexp]; ring
              rw [hfac, Complex.re_ofReal_mul] at h
              exact h
            have hqf_cont : Continuous qf := by
              have h1 : Continuous (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) := by fun_prop
              have h2 : Continuous (fun θ : ℝ ↦ Complex.exp (-(d : ℂ) * θ * Complex.I)) := by
                fun_prop
              have h3 : Continuous (fun z : ℂ ↦ Q.aeval z) := by
                simpa [Polynomial.aeval_def, Polynomial.eval_map] using
                  (Q.map (algebraMap ℝ ℂ)).continuous
              exact Complex.continuous_re.comp (h2.mul (h3.comp h1))
            have hqf_ge0 : 0 ≤ qf α := by
              let seq : ℕ → ℝ := fun n ↦ α - α / (n + 2 : ℝ)
              have htend : Filter.Tendsto seq Filter.atTop (nhds α) := by
                have h0 : Filter.Tendsto (fun n : ℕ ↦ α / (n + 2 : ℝ)) Filter.atTop (nhds 0) :=
                  tendsto_const_nhds.div_atTop
                    (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                simpa [seq] using tendsto_const_nhds.sub h0
              refine ge_of_tendsto' ((hqf_cont.tendsto α).comp htend) fun n ↦ ?_
              have hn2 : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hdiv_lt : α / (n + 2 : ℝ) < α := div_lt_self hα_pos hn2
              have hlt : seq n < α := by
                dsimp [seq]
                linarith [div_pos hα_pos (by positivity : (0 : ℝ) < n + 2)]
              have hgt0 : 0 ≤ seq n := by dsimp [seq]; linarith
              have hcos_gt : r.re < Real.cos (seq n) := by
                rw [← hcosα]
                exact Real.strictAntiOn_cos ⟨hgt0, le_of_lt (lt_trans hlt hα_lt)⟩
                  ⟨le_of_lt hα_pos, le_of_lt hα_lt⟩ hlt
              exact nonneg_of_mul_nonneg_right (hprod_nn (seq n)) (by linarith)
            have hqf_le0 : qf α ≤ 0 := by
              let seq : ℕ → ℝ := fun n ↦ α + (Real.pi - α) / (n + 2 : ℝ)
              have htend : Filter.Tendsto seq Filter.atTop (nhds α) := by
                have h0 : Filter.Tendsto (fun n : ℕ ↦ (Real.pi - α) / (n + 2 : ℝ))
                    Filter.atTop (nhds 0) :=
                  tendsto_const_nhds.div_atTop
                    (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
                simpa [seq] using tendsto_const_nhds.add h0
              refine le_of_tendsto' ((hqf_cont.tendsto α).comp htend) fun n ↦ ?_
              have hn2 : (1 : ℝ) < (n + 2 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
              have hgap : 0 < Real.pi - α := by linarith
              have hdiv_lt : (Real.pi - α) / (n + 2 : ℝ) < Real.pi - α := div_lt_self hgap hn2
              have hgt : α < seq n := by
                dsimp [seq]
                linarith [div_pos hgap (by positivity : (0 : ℝ) < n + 2)]
              have hlepi : seq n ≤ Real.pi := by dsimp [seq]; linarith
              have hcos_lt : Real.cos (seq n) < r.re := by
                rw [← hcosα]
                exact Real.strictAntiOn_cos ⟨le_of_lt hα_pos, le_of_lt hα_lt⟩
                  ⟨le_of_lt (lt_trans hα_pos hgt), hlepi⟩ hgt
              have hneg := hprod_nn (seq n)
              dsimp only [Function.comp_def]
              nlinarith
            have hqf0 : qf α = 0 := le_antisymm hqf_le0 hqf_ge0
            have hQim0 := im_exp_neg_mul_aeval_eq_zero (le_of_eq hQdeg) hQpal α
            have hQprod0 : Complex.exp (-(d : ℂ) * α * Complex.I) *
                Q.aeval (Complex.exp (α * Complex.I)) = 0 :=
              Complex.ext hqf0 hQim0
            have hQroot : Q.aeval (Complex.exp (α * Complex.I)) = 0 :=
              (mul_eq_zero.mp hQprod0).resolve_left (Complex.exp_ne_zero _)
            have hexp_im : (Complex.exp (α * Complex.I)).im ≠ 0 := by
              rw [Complex.exp_mul_I]
              simp only [Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im, Complex.I_im,
                mul_one, Complex.sin_ofReal_im, Complex.I_re, mul_zero, add_zero, zero_add,
                Complex.sin_ofReal_re]
              exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt)
            have hMq_eq : realQuad (Complex.exp (α * Complex.I)) = M := by
              have hre_e : (Complex.exp (α * Complex.I)).re = r.re := by
                rw [Complex.exp_mul_I]
                simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hcosα]
              have hnorm_e : ‖Complex.exp (α * Complex.I)‖ = 1 :=
                Complex.norm_exp_ofReal_mul_I α
              simp [realQuad, M, hre_e, hnorm_e, hnorm1]
            have hMdvdQ : M ∣ Q := by
              rw [← hMq_eq]
              exact realQuad_dvd_of_aeval_zero hexp_im hQroot
            obtain ⟨H₂, hH₂⟩ := hMdvdQ
            have h1d : 1 ≤ d := by
              have hH₂0 : H₂ ≠ 0 := fun h0 ↦ hQ0 (by rw [hH₂, h0, mul_zero])
              have hmul := Polynomial.natDegree_mul hM0 hH₂0
              rw [← hH₂, hQdeg, hMdeg] at hmul
              omega
            exact hreduce 2 (by omega) (by omega) M hMdeg ⟨H₂, by rw [hMpal, hQ, hH₂]; ring⟩
          · -- Subcase 2c: ‖r‖ ≠ 1, so r⁻¹ is a root of Q distinct from r, star r
            have hinv_aeval : H.aeval r⁻¹ = 0 := by
              have h1 := congrArg (Polynomial.aeval r⁻¹) hpal
              rw [aeval_revPoly hdeg (inv_ne_zero hr_ne0), inv_inv, hr_aeval, mul_zero] at h1
              exact h1.symm
            rw [hQ, map_mul, aeval_realQuad] at hinv_aeval
            have hne1 : r⁻¹ - r ≠ 0 := by
              intro h0
              have h1 : r⁻¹ = r := sub_eq_zero.mp h0
              have hn : ‖r‖⁻¹ = ‖r‖ := by rw [← norm_inv, h1]
              have hsq : ‖r‖ ^ 2 = 1 := by
                have := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr_ne0)
                rw [hn] at this; nlinarith
              exact hnorm1 (by nlinarith [norm_nonneg r])
            have hne2 : r⁻¹ - star r ≠ 0 := by
              intro h0
              have h1 : r⁻¹ = star r := sub_eq_zero.mp h0
              have hn : ‖r‖⁻¹ = ‖r‖ := by rw [← norm_inv, h1, norm_star]
              have hsq : ‖r‖ ^ 2 = 1 := by
                have := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr_ne0)
                rw [hn] at this; nlinarith
              exact hnorm1 (by nlinarith [norm_nonneg r])
            have hQinv : Q.aeval r⁻¹ = 0 :=
              (mul_eq_zero.mp hinv_aeval).resolve_left (mul_ne_zero hne1 hne2)
            have hinv_im : (r⁻¹).im ≠ 0 := by
              rw [Complex.inv_im, neg_div]
              exact neg_ne_zero.mpr (div_ne_zero hrim (Complex.normSq_pos.mpr hr_ne0).ne')
            obtain ⟨H₂, hH₂⟩ := realQuad_dvd_of_aeval_zero hinv_im hQinv
            have hrevM_dvd : revPoly 2 M ∣ Q := by
              refine ⟨C ((‖r‖ ^ 2)⁻¹) * H₂, ?_⟩
              rw [revPoly_realQuad_eq hr_ne0, hH₂]
              have hr2 : ‖r‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hr_ne0)
              calc realQuad r⁻¹ * H₂ = C (‖r‖ ^ 2 * (‖r‖ ^ 2)⁻¹) * (realQuad r⁻¹ * H₂) := by
                    rw [mul_inv_cancel₀ hr2, map_one, one_mul]
                _ = C (‖r‖ ^ 2) * realQuad r⁻¹ * (C ((‖r‖ ^ 2)⁻¹) * H₂) := by
                    rw [map_mul]; ring
            obtain ⟨H₃, hH₃⟩ := hrevM_dvd
            have h1d : 1 ≤ d := by
              have hrevM0 : revPoly 2 M ≠ 0 := by
                rw [revPoly_realQuad_eq hr_ne0]
                exact mul_ne_zero (C_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr_ne0)))
                  (realQuad_monic r⁻¹).ne_zero
              have hrevM_deg : (revPoly 2 M).natDegree = 2 := by
                rw [revPoly_realQuad_eq hr_ne0,
                  Polynomial.natDegree_C_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hr_ne0)),
                  natDegree_realQuad]
              have hH₃0 : H₃ ≠ 0 := fun h0 ↦ hQ0 (by rw [hH₃, h0, mul_zero])
              have hmul := Polynomial.natDegree_mul hrevM0 hH₃0
              rw [← hH₃, hQdeg, hrevM_deg] at hmul
              omega
            exact hreduce 2 (by omega) (by omega) M hMdeg ⟨H₃, by rw [hQ, hH₃]; ring⟩

/-- **Real Fejér–Riesz Factorization**: every real palindromic polynomial `H` of degree at most
`2d` satisfying `Re(e^{-i d θ} H(e^{i θ})) ≥ 0` for all `θ : ℝ` factors over `ℝ[X]` as
`H = G * revPoly d G` with `G.natDegree ≤ d`. -/
theorem real_fejer_riesz {d : ℕ} {H : ℝ[X]} (hdeg : H.natDegree ≤ 2 * d)
    (hpal : revPoly (2 * d) H = H)
    (hnonneg : ∀ θ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * θ * Complex.I) *
      H.aeval (Complex.exp (θ * Complex.I))).re) :
    ∃ G : ℝ[X], G.natDegree ≤ d ∧ H = G * revPoly d G :=
  real_fejer_riesz_aux d H hdeg hpal hnonneg

/-! ### Real-to-QSP Polynomial Completion (Gilyén et al. Corollary 5) -/

/-- Signed Chebyshev polynomial of the second kind: satisfies
`(signedU m).eval (cos θ) * sin θ = sin (m * θ)` for every integer `m : ℤ`. -/
private noncomputable def signedU (m : ℤ) : ℝ[X] :=
  if m = 0 then 0
  else if 0 < m then Polynomial.Chebyshev.U ℝ ((m.natAbs - 1 : ℕ) : ℤ)
  else -Polynomial.Chebyshev.U ℝ ((m.natAbs - 1 : ℕ) : ℤ)

private theorem eval_signedU_cos_mul_sin (m : ℤ) (θ : ℝ) :
    (signedU m).eval (Real.cos θ) * Real.sin θ = Real.sin ((m : ℝ) * θ) := by
  unfold signedU
  split_ifs with hm0 hmpos
  · simp [hm0]
  · have hcast : (((m.natAbs - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
      exact_mod_cast (by omega : ((m.natAbs - 1 : ℕ) : ℤ) + 1 = m)
    have hU := Polynomial.Chebyshev.U_real_cos θ ((m.natAbs - 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, hcast] at hU
    exact hU
  · have hneg : m < 0 := lt_of_le_of_ne (not_lt.mp hmpos) hm0
    have hcast : (((m.natAbs - 1 : ℕ) : ℝ) + 1) = -(m : ℝ) := by
      exact_mod_cast (by omega : ((m.natAbs - 1 : ℕ) : ℤ) + 1 = -m)
    have hU := Polynomial.Chebyshev.U_real_cos θ ((m.natAbs - 1 : ℕ) : ℤ)
    rw [Int.cast_natCast, hcast] at hU
    simp only [eval_neg, neg_mul]
    rw [hU]
    simp [neg_mul, Real.sin_neg]

private theorem natDegree_signedU_le (m : ℤ) : (signedU m).natDegree ≤ m.natAbs - 1 := by
  unfold signedU
  split_ifs
  · simp
  · rw [Polynomial.Chebyshev.natDegree_U]; omega
  · rw [Polynomial.natDegree_neg, Polynomial.Chebyshev.natDegree_U]; omega

private theorem eval_signedU_neg (m : ℤ) (x : ℝ) :
    (signedU m).eval (-x) = (-1 : ℝ) ^ (m.natAbs - 1) * (signedU m).eval x := by
  unfold signedU
  split_ifs
  · simp
  · rw [Polynomial.Chebyshev.U_eval_neg]; simp
  · rw [eval_neg, eval_neg, Polynomial.Chebyshev.U_eval_neg]; simp

private theorem coeff_comp_neg_X_real (P : ℝ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℝ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : ℝ[X]) = C (-1) * X by simp, mul_pow,
      ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    split_ifs with h
    · subst h; simp [Polynomial.coeff_monomial]; ring
    · simp [Polynomial.coeff_monomial, Ne.symm h]

private theorem coeff_eq_zero_of_parity {P : ℝ[X]} {d : ℕ}
    (hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x) {k : ℕ} (hk : k % 2 ≠ d % 2) :
    P.coeff k = 0 := by
  have hcomp : P.comp (-X) = C ((-1 : ℝ) ^ d) * P := by
    refine Polynomial.funext fun x ↦ ?_
    simp [Polynomial.eval_comp, hpar x]
  have hcoeff := congrArg (fun p : ℝ[X] ↦ p.coeff k) hcomp
  rw [coeff_comp_neg_X_real, Polynomial.coeff_C_mul] at hcoeff
  have hdiff : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ d) := by
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1 <;>
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
    · omega
    · conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hk0]
      conv_rhs => rw [neg_one_pow_eq_pow_mod_two, hd1]
      norm_num
    · conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hk1]
      conv_rhs => rw [neg_one_pow_eq_pow_mod_two, hd0]
      norm_num
    · omega
  rw [hdiff] at hcoeff
  have h2 : (-1 : ℝ) ^ d * P.coeff k = 0 := by linarith
  exact (mul_eq_zero.mp h2).resolve_left (pow_ne_zero d (by norm_num))

private theorem poly_eq_of_eval_eq_Icc {p q : ℝ[X]}
    (h : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : (Set.Icc (-1 : ℝ) 1).Infinite := Set.Icc_infinite (by norm_num)
  obtain ⟨x, hxI, hxnot⟩ := hinf.exists_notMem_finset (p - q).roots.toFinset
  have hroot : x ∈ (p - q).roots := by
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub, h x hxI, sub_self]
  exact hxnot (Multiset.mem_toFinset.mpr hroot)

/-- **Real-to-QSP Polynomial Completion** (Gilyén et al. 2019, Corollary 5):
any real polynomial `P` of degree at most `d`, parity `d mod 2`, and `|P(x)| ≤ 1` on `[-1, 1]`
completes to real polynomials `A, B` of matching degrees and parities satisfying
`P² + A² + (1 - X²) B² = 1`. -/
theorem qsp_real_completion {d : ℕ} {P : ℝ[X]} (hdeg : P.natDegree ≤ d)
    (hpar : ∀ x : ℝ, P.eval (-x) = (-1 : ℝ) ^ d * P.eval x)
    (hbdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P.eval x| ≤ 1) :
    ∃ A B : ℝ[X],
      A.natDegree ≤ d ∧
      (∀ x : ℝ, A.eval (-x) = (-1 : ℝ) ^ d * A.eval x) ∧
      (d = 0 → B = 0) ∧
      (1 ≤ d → B.natDegree ≤ d - 1 ∧
        ∀ x : ℝ, B.eval (-x) = (-1 : ℝ) ^ (d - 1) * B.eval x) ∧
      P ^ 2 + A ^ 2 + (1 - X ^ 2) * B ^ 2 = 1 := by
  let S : ℝ[X] := ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ ↦ k % 2 = d % 2),
    C (P.coeff k) * X ^ ((d - k) / 2) * (C (1 / 2 : ℝ) * (X + 1)) ^ k
  have hS_deg : S.natDegree ≤ d := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hkle : k ≤ d := Nat.lt_succ_iff.mp hk.1
    have h1 : (C (P.coeff k) * X ^ ((d - k) / 2)).natDegree ≤ (d - k) / 2 :=
      (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h2 : ((C (1 / 2 : ℝ) * (X + 1)) ^ k).natDegree ≤ k := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hlin : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
        exact (Polynomial.natDegree_add_le _ _).trans (by simp)
      exact (Nat.mul_le_mul_left k hlin).trans (by simp)
    simp only [Function.comp_apply]
    have := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add h1 h2)
    omega
  have hS_pal : revPoly d S = S := by
    refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
    rw [eval_revPoly hS_deg hx]
    simp only [S, eval_finsetSum, Finset.mul_sum, eval_mul, eval_pow, eval_add, eval_C, eval_X,
      eval_one]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_filter, Finset.mem_range] at hk
    have hkle : k ≤ d := Nat.lt_succ_iff.mp hk.1
    have hd_eq : (d - k) / 2 + ((d - k) / 2 + k) = d := by omega
    have hterm : x ^ d * ((x⁻¹) ^ ((d - k) / 2) * (1 / 2 * (x⁻¹ + 1)) ^ k) =
        x ^ ((d - k) / 2) * (1 / 2 * (x + 1)) ^ k := by
      rw [show 1 / 2 * (x⁻¹ + 1) = x⁻¹ * (1 / 2 * (x + 1)) by field_simp [hx]; ring, mul_pow]
      have hxpow : x ^ d * ((x⁻¹) ^ ((d - k) / 2) * (x⁻¹) ^ k) = x ^ ((d - k) / 2) := by
        rw [← pow_add, inv_pow, ← div_eq_mul_inv, div_eq_iff (pow_ne_zero _ hx), ← pow_add, hd_eq]
      calc x ^ d * ((x⁻¹) ^ ((d - k) / 2) * ((x⁻¹) ^ k * (1 / 2 * (x + 1)) ^ k))
          = (x ^ d * ((x⁻¹) ^ ((d - k) / 2) * (x⁻¹) ^ k)) * (1 / 2 * (x + 1)) ^ k := by ring
        _ = x ^ ((d - k) / 2) * (1 / 2 * (x + 1)) ^ k := by rw [hxpow]
    calc x ^ d * (P.coeff k * (x⁻¹) ^ ((d - k) / 2) * (1 / 2 * (x⁻¹ + 1)) ^ k)
        = P.coeff k * (x ^ d * ((x⁻¹) ^ ((d - k) / 2) * (1 / 2 * (x⁻¹ + 1)) ^ k)) := by ring
      _ = P.coeff k * x ^ ((d - k) / 2) * (1 / 2 * (x + 1)) ^ k := by rw [hterm]; ring
  have hS_eval : ∀ θ : ℝ, S.aeval (Complex.exp (2 * θ * Complex.I)) =
      Complex.exp ((d : ℂ) * θ * Complex.I) * ((Polynomial.eval (Real.cos θ) P : ℝ) : ℂ) := by
    intro θ
    have hcos_fac : (1 / 2 : ℂ) * (Complex.exp (2 * θ * Complex.I) + 1) =
        Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ) := by
      have h1 : Complex.exp (2 * θ * Complex.I) =
          Complex.exp (θ * Complex.I) * Complex.exp (θ * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (θ * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      have h3 : (1 / 2 : ℂ) * (Complex.exp (θ * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I)) =
          (Real.cos θ : ℂ) := by
        rw [Complex.exp_mul_I, show -(θ : ℂ) * Complex.I = (-(θ : ℂ)) * Complex.I by ring,
          Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      calc (1 / 2 : ℂ) * (Complex.exp (2 * θ * Complex.I) + 1)
          = Complex.exp (θ * Complex.I) * ((1 / 2 : ℂ) *
              (Complex.exp (θ * Complex.I) + Complex.exp (-(θ : ℂ) * Complex.I))) := by
            rw [h1, ← h2]; ring
        _ = Complex.exp (θ * Complex.I) * (Real.cos θ : ℂ) := by rw [h3]
    simp only [S, map_sum, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one,
      Complex.coe_algebraMap, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    have hsum_eq : ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ ↦ k % 2 = d % 2),
        (P.coeff k : ℂ) * (Complex.exp (2 * θ * Complex.I)) ^ ((d - k) / 2) *
          ((1 / 2 : ℂ) * (Complex.exp (2 * θ * Complex.I) + 1)) ^ k =
        Complex.exp ((d : ℂ) * θ * Complex.I) *
          ∑ k ∈ (Finset.range (d + 1)).filter (fun k : ℕ ↦ k % 2 = d % 2),
            (P.coeff k : ℂ) * (Real.cos θ : ℂ) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hk
      have hkle : k ≤ d := Nat.lt_succ_iff.mp hk.1
      have h2m : 2 * ((d - k) / 2) + k = d := by omega
      rw [hcos_fac, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have hexp : Complex.exp (((d - k) / 2 : ℕ) * (2 * θ * Complex.I)) *
          Complex.exp ((k : ℕ) * (θ * Complex.I)) = Complex.exp ((d : ℂ) * θ * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hcast : (((2 * ((d - k) / 2) + k : ℕ) : ℂ)) = (d : ℂ) := by exact_mod_cast h2m
        push_cast at hcast ⊢
        linear_combination hcast * (θ * Complex.I)
      calc (P.coeff k : ℂ) * Complex.exp (((d - k) / 2 : ℕ) * (2 * θ * Complex.I)) *
            (Complex.exp ((k : ℕ) * (θ * Complex.I)) * (Real.cos θ : ℂ) ^ k)
          = (Complex.exp (((d - k) / 2 : ℕ) * (2 * θ * Complex.I)) *
              Complex.exp ((k : ℕ) * (θ * Complex.I))) *
            ((P.coeff k : ℂ) * (Real.cos θ : ℂ) ^ k) := by ring
        _ = Complex.exp ((d : ℂ) * θ * Complex.I) * ((P.coeff k : ℂ) * (Real.cos θ : ℂ) ^ k) := by
            rw [hexp]
    rw [hsum_eq]
    congr 1
    have hPfull : ((Polynomial.eval (Real.cos θ) P : ℝ) : ℂ) =
        ∑ k ∈ Finset.range (d + 1), (P.coeff k : ℂ) * (Real.cos θ : ℂ) ^ k := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      push_cast; rfl
    rw [hPfull]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
    have hne : k % 2 ≠ d % 2 := fun heq ↦ hnot (Finset.mem_filter.mpr ⟨hk, heq⟩)
    rw [coeff_eq_zero_of_parity hpar hne]
    simp
  let H : ℝ[X] := X ^ d - S * S
  have hH_deg : H.natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_X_pow]; omega
    · exact (Polynomial.natDegree_mul_le).trans (by omega)
  have hH_pal : revPoly (2 * d) H = H := by
    simp only [H, revPoly_sub, revPoly_X_pow]
    rw [show 2 * d = d + d by omega, revPoly_mul hS_deg hS_deg, hS_pal]
  have hH_eval : ∀ θ : ℝ,
      Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) * H.aeval (Complex.exp (2 * θ * Complex.I)) =
        ((1 - (P.eval (Real.cos θ)) ^ 2 : ℝ) : ℂ) := by
    intro θ
    simp only [H, map_sub, map_pow, map_mul, aeval_X, hS_eval θ]
    rw [← Complex.exp_nat_mul]
    have h1 : Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
        Complex.exp ((d : ℕ) * (2 * θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add]
      have : -(d : ℂ) * (2 * θ) * Complex.I + (d : ℕ) * (2 * θ * Complex.I) = 0 := by ring
      rw [this, Complex.exp_zero]
    have h2 : Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
        (Complex.exp ((d : ℂ) * θ * Complex.I) * Complex.exp ((d : ℂ) * θ * Complex.I)) = 1 := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      have : -(d : ℂ) * (2 * θ) * Complex.I +
          ((d : ℂ) * θ * Complex.I + (d : ℂ) * θ * Complex.I) = 0 := by ring
      rw [this, Complex.exp_zero]
    calc Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
          (Complex.exp ((d : ℕ) * (2 * θ * Complex.I)) -
            Complex.exp ((d : ℂ) * θ * Complex.I) * ↑(P.eval (Real.cos θ)) *
              (Complex.exp ((d : ℂ) * θ * Complex.I) * ↑(P.eval (Real.cos θ))))
        = Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
            Complex.exp ((d : ℕ) * (2 * θ * Complex.I)) -
          (Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
            (Complex.exp ((d : ℂ) * θ * Complex.I) * Complex.exp ((d : ℂ) * θ * Complex.I))) *
            (↑(P.eval (Real.cos θ))) ^ 2 := by ring
      _ = 1 - ((Polynomial.eval (Real.cos θ) P : ℝ) : ℂ) ^ 2 := by rw [h1, h2, one_mul]
      _ = ((1 - (Polynomial.eval (Real.cos θ) P) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have hH_nn : ∀ φ : ℝ, 0 ≤ (Complex.exp (-(d : ℂ) * φ * Complex.I) *
      H.aeval (Complex.exp (φ * Complex.I))).re := by
    intro φ
    have h := hH_eval (φ / 2)
    have h2 : (2 : ℂ) * ((φ / 2 : ℝ) : ℂ) = (φ : ℂ) := by push_cast; ring
    rw [h2] at h
    rw [h, Complex.ofReal_re]
    have hle := hbdd (Real.cos (φ / 2)) ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    nlinarith [sq_abs (P.eval (Real.cos (φ / 2))), abs_nonneg (P.eval (Real.cos (φ / 2)))]
  obtain ⟨G, hG_deg, hG_eq⟩ := real_fejer_riesz hH_deg hH_pal hH_nn
  let A : ℝ[X] := ∑ k ∈ Finset.range (d + 1),
    C (G.coeff k) * Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))
  let B : ℝ[X] := ∑ k ∈ Finset.range (d + 1),
    C (G.coeff k) * signedU (2 * (k : ℤ) - (d : ℤ))
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
    have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    omega
  · intro x
    simp only [A, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.Chebyshev.T_eval_neg]
    have hpar_k : (((2 * (k : ℤ) - (d : ℤ)).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ d := by
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hev : Even (2 * (k : ℤ) - ((m + m : ℕ) : ℤ)) :=
          ⟨(k : ℤ) - (m : ℤ), by push_cast; ring⟩
        rw [Int.negOnePow_even _ hev]
        simp [← two_mul, pow_mul]
      · have hodd : Odd (2 * (k : ℤ) - ((2 * m + 1 : ℕ) : ℤ)) :=
          ⟨(k : ℤ) - (m : ℤ) - 1, by push_cast; ring⟩
        rw [Int.negOnePow_odd _ hodd]
        simp [pow_add, pow_mul]
    rw [hpar_k]; ring
  · intro hd0
    subst hd0
    simp [B, signedU]
  · intro hd1
    constructor
    · refine (Polynomial.natDegree_sum_le _ _).trans ?_
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ((natDegree_signedU_le _).trans ?_)
      omega
    · intro x
      simp only [B, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hm0 : 2 * (k : ℤ) - (d : ℤ) = 0
      · simp [hm0, signedU]
      · rw [eval_signedU_neg]
        have hpar_k : (-1 : ℝ) ^ ((2 * (k : ℤ) - (d : ℤ)).natAbs - 1) = (-1 : ℝ) ^ (d - 1) := by
          have hmod : ((2 * (k : ℤ) - (d : ℤ)).natAbs - 1) % 2 = (d - 1) % 2 := by omega
          conv_lhs => rw [neg_one_pow_eq_pow_mod_two, hmod]
          conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
        rw [hpar_k]; ring
  · refine poly_eq_of_eval_eq_Icc fun x hx ↦ ?_
    set θ : ℝ := Real.arccos x
    have hcos : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
    have hsin2 : Real.sin θ ^ 2 = 1 - x ^ 2 := by
      have := Real.sin_sq_add_cos_sq θ
      rw [hcos] at this; linarith
    have hG_norm : ‖G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 = 1 - (P.eval x) ^ 2 := by
      have h1 := hH_eval θ
      rw [hcos, hG_eq, map_mul] at h1
      have h2t : (2 : ℂ) * (θ : ℂ) = ((2 * θ : ℝ) : ℂ) := by push_cast; rfl
      rw [h2t, aeval_revPoly_exp hG_deg (2 * θ), ← h2t] at h1
      have hcancel : Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
          (G.aeval (Complex.exp (2 * θ * Complex.I)) *
            (Complex.exp ((d : ℂ) * (2 * θ) * Complex.I) *
              star (G.aeval (Complex.exp (2 * θ * Complex.I))))) =
          ((‖G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
        have hexp0 : Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
            Complex.exp ((d : ℂ) * (2 * θ) * Complex.I) = 1 := by
          rw [← Complex.exp_add]; simp
        have hnsq : G.aeval (Complex.exp (2 * θ * Complex.I)) *
            star (G.aeval (Complex.exp (2 * θ * Complex.I))) =
            ((‖G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
        calc Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
              (G.aeval (Complex.exp (2 * θ * Complex.I)) *
                (Complex.exp ((d : ℂ) * (2 * θ) * Complex.I) *
                  star (G.aeval (Complex.exp (2 * θ * Complex.I)))))
            = (Complex.exp (-(d : ℂ) * (2 * θ) * Complex.I) *
                Complex.exp ((d : ℂ) * (2 * θ) * Complex.I)) *
              (G.aeval (Complex.exp (2 * θ * Complex.I)) *
                star (G.aeval (Complex.exp (2 * θ * Complex.I)))) := by ring
          _ = ((‖G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) := by
              rw [hexp0, one_mul, hnsq]
      rw [hcancel] at h1
      exact Complex.ofReal_injective h1
    have hAB_eq : Complex.exp (-(d : ℂ) * θ * Complex.I) *
        G.aeval (Complex.exp (2 * θ * Complex.I)) =
        ((Polynomial.eval x A : ℝ) : ℂ) +
          ((Polynomial.eval x B * Real.sin θ : ℝ) : ℂ) * Complex.I := by
      have hGsum : G.aeval (Complex.exp (2 * θ * Complex.I)) =
          ∑ k ∈ Finset.range (d + 1),
            (G.coeff k : ℂ) * (Complex.exp (2 * θ * Complex.I)) ^ k := by
        rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hG_deg)]; simp
      rw [hGsum, Finset.mul_sum]
      simp only [A, B, ← hcos, eval_finsetSum, eval_mul, eval_C, Complex.ofReal_sum,
        Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_nat_mul]
      have hexp : Complex.exp (-(d : ℂ) * θ * Complex.I) *
          ((G.coeff k : ℂ) * Complex.exp ((k : ℕ) * (2 * θ * Complex.I))) =
          (G.coeff k : ℂ) *
            Complex.exp ((((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ : ℝ) * Complex.I) := by
        rw [← mul_assoc, mul_comm (Complex.exp (-(d : ℂ) * θ * Complex.I)), mul_assoc,
          ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [hexp, Complex.exp_mul_I]
      have hT : (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) - (d : ℤ))).eval (Real.cos θ) =
          Real.cos (((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ) :=
        Polynomial.Chebyshev.T_real_cos θ (2 * (k : ℤ) - (d : ℤ))
      have hU := eval_signedU_cos_mul_sin (2 * (k : ℤ) - (d : ℤ)) θ
      rw [hT]
      have hcosC : Complex.cos ((((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) =
          (Real.cos (((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ) : ℂ) := by
        exact (Complex.ofReal_cos _).symm
      have hsinC : Complex.sin ((((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ : ℝ) : ℂ) =
          (Real.sin (((2 * (k : ℤ) - (d : ℤ) : ℤ) : ℝ) * θ) : ℂ) := by
        exact (Complex.ofReal_sin _).symm
      rw [hcosC, hsinC, ← hU]
      push_cast; ring
    have hnorm_AB : ‖Complex.exp (-(d : ℂ) * θ * Complex.I) *
        G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 =
        (A.eval x) ^ 2 + (1 - x ^ 2) * (B.eval x) ^ 2 := by
      rw [hAB_eq]
      have hsq : ‖((Polynomial.eval x A : ℝ) : ℂ) +
            ((Polynomial.eval x B * Real.sin θ : ℝ) : ℂ) * Complex.I‖ ^ 2 =
          (A.eval x) ^ 2 + (B.eval x * Real.sin θ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp [sq, Complex.sin_ofReal_re]
      rw [hsq, mul_pow, hsin2]; ring
    have hnorm_exp : ‖Complex.exp (-(d : ℂ) * θ * Complex.I) *
        G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 =
        ‖G.aeval (Complex.exp (2 * θ * Complex.I))‖ ^ 2 := by
      rw [norm_mul, show -(d : ℂ) * θ * Complex.I = ((-(d : ℝ) * θ : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X]
    linarith [hG_norm, hnorm_AB, hnorm_exp]

end Papers.arxiv_2407_11744
