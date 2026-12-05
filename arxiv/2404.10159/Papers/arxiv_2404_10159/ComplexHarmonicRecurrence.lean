module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cory D. Hauck, Qiwei Sheng, Yulong Xing,
   "New Asymptotic Preserving, Hybrid Discontinuous Galerkin Methods the Radiation Transport
   Equation with Isotropic Scattering and Diffusive Scaling", arXiv:2404.10159,
   https://arxiv.org/abs/2404.10159. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10159.SphericalHarmonics

import PaperLib.Analysis.Approximation.LegendreProjection
import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.AdditionTheorem
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Complex Spherical Harmonic Recurrence Relations

Formalizes the complex spherical harmonic recurrence identities `\eqref{eq:recur_comp}` from
Appendix A.2 (`appendix.tex:210-221`) of `arXiv:2404.10159v1`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Recurrence Coefficients**: `coeffA`–`coeffF` with sign-reflection symmetries and ladder
   shifts (`coeffB_succ`, `coeffF_succ_succ`, `coeffD_succ_sub`, `coeffC_sub`).
2. **Polar & Azimuthal Recurrences**: unconditional proofs of `cos_mul_sphericalHarmonic_eq`,
   `sin_exp_I_mul_sphericalHarmonic_eq`, `sin_exp_neg_I_mul_sphericalHarmonic_eq`,
   `sin_cos_mul_sphericalHarmonic_eq`, and Cartesian sphere lifts `coordTwo_mul_sphereHarmonic3D`,
   `coordZero_mul_sphereHarmonic3D` for all $\ell \in \mathbb{N}$ and $|k| \le \ell$.
-/

public section

noncomputable section

open scoped Real

namespace Papers.arxiv_2404_10159

/-! ### Section 1: Recurrence Coefficients $A_\ell^k$ through $F_\ell^k$ -/

/-- Recurrence coefficient $A_\ell^k = \sqrt{\frac{(\ell - k + 1)(\ell + k + 1)}
{(2\ell + 3)(2\ell + 1)}}$. -/
def coeffA (ℓ : ℕ) (k : ℤ) : ℝ :=
  Real.sqrt (((ℓ : ℝ) - k + 1) * ((ℓ : ℝ) + k + 1) /
    ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1)))

/-- Recurrence coefficient $B_\ell^k = \sqrt{\frac{(\ell - k)(\ell + k)}
{(2\ell + 1)(2\ell - 1)}}$ for $\ell \ge 1$, and $0$ for $\ell = 0$. -/
def coeffB (ℓ : ℕ) (k : ℤ) : ℝ :=
  if ℓ = 0 then 0
  else Real.sqrt (((ℓ : ℝ) - k) * ((ℓ : ℝ) + k) /
    ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1)))

/-- Recurrence coefficient $C_\ell^k = \sqrt{\frac{(\ell + k + 1)(\ell + k + 2)}
{(2\ell + 3)(2\ell + 1)}}$. -/
def coeffC (ℓ : ℕ) (k : ℤ) : ℝ :=
  Real.sqrt (((ℓ : ℝ) + k + 1) * ((ℓ : ℝ) + k + 2) /
    ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1)))

/-- Recurrence coefficient $D_\ell^k = \sqrt{\frac{(\ell - k)(\ell - k - 1)}
{(2\ell + 1)(2\ell - 1)}}$ for $\ell \ge 1$, and $0$ for $\ell = 0$. -/
def coeffD (ℓ : ℕ) (k : ℤ) : ℝ :=
  if ℓ = 0 then 0
  else Real.sqrt (((ℓ : ℝ) - k) * ((ℓ : ℝ) - k - 1) /
    ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1)))

/-- Recurrence coefficient $E_\ell^k = \sqrt{\frac{(\ell - k + 1)(\ell - k + 2)}
{(2\ell + 3)(2\ell + 1)}}$. -/
def coeffE (ℓ : ℕ) (k : ℤ) : ℝ :=
  Real.sqrt (((ℓ : ℝ) - k + 1) * ((ℓ : ℝ) - k + 2) /
    ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1)))

/-- Recurrence coefficient $F_\ell^k = \sqrt{\frac{(\ell + k)(\ell + k - 1)}
{(2\ell + 1)(2\ell - 1)}}$ for $\ell \ge 1$, and $0$ for $\ell = 0$. -/
def coeffF (ℓ : ℕ) (k : ℤ) : ℝ :=
  if ℓ = 0 then 0
  else Real.sqrt (((ℓ : ℝ) + k) * ((ℓ : ℝ) + k - 1) /
    ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1)))

lemma coeffA_def (ℓ : ℕ) (k : ℤ) : coeffA ℓ k =
    Real.sqrt (((ℓ : ℝ) - k + 1) * ((ℓ : ℝ) + k + 1) /
      ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1))) := by rfl

lemma coeffB_def (ℓ : ℕ) (k : ℤ) : coeffB ℓ k =
    if ℓ = 0 then 0 else Real.sqrt (((ℓ : ℝ) - k) * ((ℓ : ℝ) + k) /
      ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1))) := by rfl

lemma coeffC_def (ℓ : ℕ) (k : ℤ) : coeffC ℓ k =
    Real.sqrt (((ℓ : ℝ) + k + 1) * ((ℓ : ℝ) + k + 2) /
      ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1))) := by rfl

lemma coeffD_def (ℓ : ℕ) (k : ℤ) : coeffD ℓ k =
    if ℓ = 0 then 0 else Real.sqrt (((ℓ : ℝ) - k) * ((ℓ : ℝ) - k - 1) /
      ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1))) := by rfl

lemma coeffE_def (ℓ : ℕ) (k : ℤ) : coeffE ℓ k =
    Real.sqrt (((ℓ : ℝ) - k + 1) * ((ℓ : ℝ) - k + 2) /
      ((2 * (ℓ : ℝ) + 3) * (2 * (ℓ : ℝ) + 1))) := by rfl

lemma coeffF_def (ℓ : ℕ) (k : ℤ) : coeffF ℓ k =
    if ℓ = 0 then 0 else Real.sqrt (((ℓ : ℝ) + k) * ((ℓ : ℝ) + k - 1) /
      ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) - 1))) := by rfl

@[simp] theorem coeffB_zero (k : ℤ) : coeffB 0 k = 0 := by simp [coeffB_def]
@[simp] theorem coeffD_zero (k : ℤ) : coeffD 0 k = 0 := by simp [coeffD_def]
@[simp] theorem coeffF_zero (k : ℤ) : coeffF 0 k = 0 := by simp [coeffF_def]

/-- Sign symmetry $A_\ell^{-k} = A_\ell^k$. -/
theorem coeffA_neg (ℓ : ℕ) (k : ℤ) : coeffA ℓ (-k) = coeffA ℓ k := by
  simp only [coeffA_def, Int.cast_neg]; congr 2; ring

/-- Sign symmetry $B_\ell^{-k} = B_\ell^k$. -/
theorem coeffB_neg (ℓ : ℕ) (k : ℤ) : coeffB ℓ (-k) = coeffB ℓ k := by
  simp only [coeffB_def, Int.cast_neg]
  split_ifs with h0
  · rfl
  · congr 2; ring

/-- Sign reflection $C_\ell^{-k} = E_\ell^k$. -/
theorem coeffC_neg (ℓ : ℕ) (k : ℤ) : coeffC ℓ (-k) = coeffE ℓ k := by
  simp only [coeffC_def, coeffE_def, Int.cast_neg]; congr 2

/-- Sign reflection $D_\ell^{-k} = F_\ell^k$. -/
theorem coeffD_neg (ℓ : ℕ) (k : ℤ) : coeffD ℓ (-k) = coeffF ℓ k := by
  simp only [coeffD_def, coeffF_def, Int.cast_neg]
  split_ifs with h0
  · rfl
  · congr 2; ring

/-- Sign reflection $E_\ell^{-k} = C_\ell^k$. -/
theorem coeffE_neg (ℓ : ℕ) (k : ℤ) : coeffE ℓ (-k) = coeffC ℓ k := by
  simpa using (coeffC_neg ℓ (-k)).symm

/-- Sign reflection $F_\ell^{-k} = D_\ell^k$. -/
theorem coeffF_neg (ℓ : ℕ) (k : ℤ) : coeffF ℓ (-k) = coeffD ℓ k := by
  simpa using (coeffD_neg ℓ (-k)).symm

/-- Adjoint shift $B_{\ell+1}^k = A_\ell^k$. -/
theorem coeffB_succ (ℓ : ℕ) (k : ℤ) : coeffB (ℓ + 1) k = coeffA ℓ k := by
  simp only [coeffB_def, coeffA_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.cast_add, Nat.cast_one]
  congr 1; ring

/-- Shift identity $F_{\ell+1}^{k+1} = C_\ell^k$. -/
theorem coeffF_succ_succ (ℓ : ℕ) (k : ℤ) : coeffF (ℓ + 1) (k + 1) = coeffC ℓ k := by
  simp only [coeffF_def, coeffC_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.cast_add, Nat.cast_one, Int.cast_add, Int.cast_one]
  congr 1; ring

/-- Shift identity $D_{\ell+1}^{k-1} = E_\ell^k$. -/
theorem coeffD_succ_sub (ℓ : ℕ) (k : ℤ) : coeffD (ℓ + 1) (k - 1) = coeffE ℓ k := by
  simp only [coeffD_def, coeffE_def, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_one]
  congr 1; ring

/-- Shift identity $C_\ell^{k-1} = F_{\ell+1}^k$. -/
theorem coeffC_sub (ℓ : ℕ) (k : ℤ) : coeffC ℓ (k - 1) = coeffF (ℓ + 1) k := by
  simpa using (coeffF_succ_succ ℓ (k - 1)).symm

/-! ### Section 2: Iterated Legendre Derivative Identities and Normalization Ratios -/

private lemma iterate_derivative_legendre_succ_two_sub (n m : ℕ) :
    Polynomial.derivative^[m + 1] (Polynomial.legendre (n + 2)) -
        Polynomial.derivative^[m + 1] (Polynomial.legendre n) =
      Polynomial.C (2 * (n : ℝ) + 3) *
        Polynomial.derivative^[m] (Polynomial.legendre (n + 1)) := by
  have h := congrArg (Polynomial.derivative^[m]) (Polynomial.derivative_legendre_succ_two_sub n)
  rw [Polynomial.iterate_derivative_sub, Polynomial.iterate_derivative_C_mul] at h
  simpa only [Function.iterate_succ_apply] using h

private lemma X_mul_iterate_derivative_legendre (n m : ℕ) :
    Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X *
        Polynomial.derivative^[m] (Polynomial.legendre (n + 1)) =
      Polynomial.C ((n : ℝ) + 2 - m) *
          Polynomial.derivative^[m] (Polynomial.legendre (n + 2)) +
        Polynomial.C ((n : ℝ) + 1 + m) *
          Polynomial.derivative^[m] (Polynomial.legendre n) := by
  induction m with
  | zero =>
    have hrec := Polynomial.legendre_three_term_recurrence n
    simp only [Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, add_zero]
    linear_combination -hrec
  | succ m ih =>
    have hd := congrArg Polynomial.derivative ih
    have dL : Polynomial.derivative (Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X *
        Polynomial.derivative^[m] (Polynomial.legendre (n + 1))) =
        Polynomial.C (2 * (n : ℝ) + 3) *
          Polynomial.derivative^[m] (Polynomial.legendre (n + 1)) +
        Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X *
          Polynomial.derivative^[m + 1] (Polynomial.legendre (n + 1)) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul_X,
        Function.iterate_succ_apply' Polynomial.derivative m]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative m, Nat.succ_eq_add_one] at hd
    rw [dL, ← iterate_derivative_legendre_succ_two_sub n m] at hd
    rw [show Polynomial.C ((n : ℝ) + 2 - ((m + 1 : ℕ) : ℝ)) =
        Polynomial.C ((n : ℝ) + 2 - m) - Polynomial.C 1 by
        rw [← Polynomial.C_sub]; congr 1; push_cast; ring,
      show Polynomial.C ((n : ℝ) + 1 + ((m + 1 : ℕ) : ℝ)) =
        Polynomial.C ((n : ℝ) + 1 + m) + Polynomial.C 1 by
        rw [← Polynomial.C_add]; congr 1; push_cast; ring]
    simp only [map_one]
    linear_combination hd

private lemma one_add_X_mul_derivative_legendre_sub (n : ℕ) :
    (1 + Polynomial.X) *
        (Polynomial.derivative (Polynomial.legendre (n + 1)) -
          Polynomial.derivative (Polynomial.legendre n)) =
      Polynomial.C ((n : ℝ) + 1) * (Polynomial.legendre n + Polynomial.legendre (n + 1)) := by
  refine Polynomial.funext fun t ↦ ?_
  have h := congrArg (Polynomial.eval (-t)) (Polynomial.one_sub_X_mul_derivative_legendre_add n)
  have hd_neg (p : ℕ) : (Polynomial.derivative (Polynomial.legendre p)).eval (-t) =
      (-1 : ℝ) ^ (p + 1) * (Polynomial.derivative (Polynomial.legendre p)).eval t := by
    simpa [Function.iterate_one, Polynomial.eval_comp] using
      congrArg (Polynomial.eval t) (Polynomial.iterate_derivative_legendre_comp_neg p 1)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.legendre_eval_neg, hd_neg, pow_succ] at h ⊢
  have hsign : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-1 : ℝ) ^ n * h +
    (((n : ℝ) + 1) * ((Polynomial.legendre n).eval t + (Polynomial.legendre (n + 1)).eval t) -
      (1 + t) * ((Polynomial.derivative (Polynomial.legendre (n + 1))).eval t -
        (Polynomial.derivative (Polynomial.legendre n)).eval t)) * hsign

private lemma one_sub_X_sq_mul_iterate_derivative_legendre_succ (n r : ℕ) :
    Polynomial.C (2 * (n : ℝ) + 3) * (1 - Polynomial.X ^ 2) *
        Polynomial.derivative^[r + 1] (Polynomial.legendre (n + 1)) =
      -Polynomial.C (((n : ℝ) + 1 - r) * ((n : ℝ) + 2 - r)) *
          Polynomial.derivative^[r] (Polynomial.legendre (n + 2)) +
        Polynomial.C (((n : ℝ) + 1 + r) * ((n : ℝ) + 2 + r)) *
          Polynomial.derivative^[r] (Polynomial.legendre n) := by
  induction r with
  | zero =>
    have h1 := Polynomial.one_sub_X_mul_derivative_legendre_add n
    have h2 := one_add_X_mul_derivative_legendre_sub n
    have hrec := Polynomial.legendre_three_term_recurrence n
    have hcomb : (1 - Polynomial.X ^ 2) * Polynomial.derivative (Polynomial.legendre (n + 1)) =
        Polynomial.C ((n : ℝ) + 1) *
          (Polynomial.legendre n - Polynomial.X * Polynomial.legendre (n + 1)) := by
      have hsq : (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
          (1 - Polynomial.X) * (1 + Polynomial.X) := by ring
      have hmid : (2 : Polynomial ℝ) * ((1 - Polynomial.X ^ 2) *
            Polynomial.derivative (Polynomial.legendre (n + 1))) =
          2 * (Polynomial.C ((n : ℝ) + 1) *
            (Polynomial.legendre n - Polynomial.X * Polynomial.legendre (n + 1))) := by
        calc (2 : Polynomial ℝ) * ((1 - Polynomial.X ^ 2) *
                Polynomial.derivative (Polynomial.legendre (n + 1)))
            = (1 + Polynomial.X) * ((1 - Polynomial.X) *
                (Polynomial.derivative (Polynomial.legendre (n + 1)) +
                  Polynomial.derivative (Polynomial.legendre n))) +
              (1 - Polynomial.X) * ((1 + Polynomial.X) *
                (Polynomial.derivative (Polynomial.legendre (n + 1)) -
                  Polynomial.derivative (Polynomial.legendre n))) := by rw [hsq]; ring
          _ = (1 + Polynomial.X) * (Polynomial.C ((n : ℝ) + 1) *
                (Polynomial.legendre n - Polynomial.legendre (n + 1))) +
              (1 - Polynomial.X) * (Polynomial.C ((n : ℝ) + 1) *
                (Polynomial.legendre n + Polynomial.legendre (n + 1))) := by rw [h1, h2]
          _ = 2 * (Polynomial.C ((n : ℝ) + 1) *
                (Polynomial.legendre n - Polynomial.X * Polynomial.legendre (n + 1))) := by ring
      exact mul_left_cancel₀ (by norm_num : (2 : Polynomial ℝ) ≠ 0) hmid
    refine Polynomial.funext fun t ↦ ?_
    have hc := congrArg (Polynomial.eval t) hcomb
    have hr := congrArg (Polynomial.eval t) hrec
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
      Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X, Polynomial.eval_C,
      Polynomial.eval_zero, Function.iterate_zero, id_eq, Nat.cast_zero, sub_zero, add_zero,
      zero_add, Function.iterate_one] at hc hr ⊢
    linear_combination (2 * (n : ℝ) + 3) * hc + ((n : ℝ) + 1) * hr
  | succ r ih =>
    have hd := congrArg Polynomial.derivative ih
    have dL : Polynomial.derivative (Polynomial.C (2 * (n : ℝ) + 3) * (1 - Polynomial.X ^ 2) *
        Polynomial.derivative^[r + 1] (Polynomial.legendre (n + 1))) =
        Polynomial.C (2 * (n : ℝ) + 3) * (1 - Polynomial.X ^ 2) *
          Polynomial.derivative^[r + 2] (Polynomial.legendre (n + 1)) -
        Polynomial.C 2 * (Polynomial.C (2 * (n : ℝ) + 3) * Polynomial.X *
          Polynomial.derivative^[r + 1] (Polynomial.legendre (n + 1))) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul, Polynomial.derivative_sub,
        Polynomial.derivative_one, Polynomial.derivative_X_sq,
        Function.iterate_succ_apply' Polynomial.derivative (r + 1)]
      simp only [Polynomial.C_ofNat]; ring
    simp only [neg_mul, Polynomial.derivative_add, Polynomial.derivative_neg,
      Polynomial.derivative_C_mul, ← Function.iterate_succ_apply' Polynomial.derivative r,
      Nat.succ_eq_add_one] at hd
    have hX := X_mul_iterate_derivative_legendre n (r + 1)
    rw [dL] at hd
    rw [show Polynomial.C (((n : ℝ) + 1 - ((r + 1 : ℕ) : ℝ)) *
          ((n : ℝ) + 2 - ((r + 1 : ℕ) : ℝ))) =
        Polynomial.C (((n : ℝ) + 1 - r) * ((n : ℝ) + 2 - r)) -
          Polynomial.C 2 * Polynomial.C ((n : ℝ) + 2 - ((r + 1 : ℕ) : ℝ)) by
        rw [← Polynomial.C_mul, ← Polynomial.C_sub]; congr 1; push_cast; ring,
      show Polynomial.C (((n : ℝ) + 1 + ((r + 1 : ℕ) : ℝ)) *
          ((n : ℝ) + 2 + ((r + 1 : ℕ) : ℝ))) =
        Polynomial.C (((n : ℝ) + 1 + r) * ((n : ℝ) + 2 + r)) +
          Polynomial.C 2 * Polynomial.C ((n : ℝ) + 1 + ((r + 1 : ℕ) : ℝ)) by
        rw [← Polynomial.C_mul, ← Polynomial.C_add]; congr 1; push_cast; ring]
    linear_combination hd + Polynomial.C 2 * hX

private lemma sqrt_mul_sqrt_eq_mul_sqrt {a b c d : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hab : a * b = c ^ 2 * d) :
    Real.sqrt a * Real.sqrt b = c * Real.sqrt d := by
  rw [← Real.sqrt_mul ha, hab, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma coeffA_mul_normFactor {n m : ℕ} (hm : m ≤ n + 1) :
    coeffA (n + 1) m * SphericalHarmonic.normFactor (n + 2) m =
      (((n : ℝ) + 2 - m) / (2 * (n : ℝ) + 3)) * SphericalHarmonic.normFactor (n + 1) m := by
  rw [coeffA_def, SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega),
    show ((n + 2 : ℕ) : ℤ) - m = ((n + 1 - m + 1 : ℕ) : ℤ) by omega,
    show ((n + 2 : ℕ) : ℤ) + m = ((n + 1 + m + 1 : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) - m = ((n + 1 - m : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) + m = ((n + 1 + m : ℕ) : ℤ) by omega]
  simp only [Int.toNat_natCast, Nat.factorial_succ]
  have hmR : (m : ℝ) ≤ n + 1 := by exact_mod_cast hm
  have hfac1 : ((n + 1 - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((n + 1 + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine sqrt_mul_sqrt_eq_mul_sqrt (div_nonneg (by push_cast; nlinarith) (by positivity))
    (div_nonneg (by linarith) (by positivity)) ?_
  push_cast [hm]; field_simp [hfac1, hfac2, Real.pi_ne_zero]; ring

private lemma coeffB_mul_normFactor {n m : ℕ} (hm : m ≤ n) :
    coeffB (n + 1) m * SphericalHarmonic.normFactor n m =
      (((n : ℝ) + 1 + m) / (2 * (n : ℝ) + 3)) * SphericalHarmonic.normFactor (n + 1) m := by
  rw [coeffB_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega),
    show ((n + 1 : ℕ) : ℤ) - m = ((n - m + 1 : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) + m = ((n + m + 1 : ℕ) : ℤ) by omega,
    show (n : ℤ) - m = ((n - m : ℕ) : ℤ) by omega,
    show (n : ℤ) + m = ((n + m : ℕ) : ℤ) by omega]
  simp only [Int.toNat_natCast, Nat.factorial_succ]
  have hmR : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hfac1 : ((n - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((n + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  refine sqrt_mul_sqrt_eq_mul_sqrt
    (div_nonneg (by push_cast; nlinarith) (by push_cast; nlinarith))
    (by positivity) ?_
  push_cast [hm]
  rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 by ring]
  field_simp [hfac1, hfac2, h2n1, Real.pi_ne_zero]; ring

private lemma coeffC_mul_normFactor {ℓ m : ℕ} (hm : m ≤ ℓ) :
    coeffC ℓ m * SphericalHarmonic.normFactor (ℓ + 1) (m + 1) =
      (1 / (2 * (ℓ : ℝ) + 1)) * SphericalHarmonic.normFactor ℓ m := by
  rw [coeffC_def,
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |((m + 1 : ℤ))| ≤ ↑(ℓ + 1)),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |(m : ℤ)| ≤ ↑ℓ),
    show ((ℓ + 1 : ℕ) : ℤ) - (m + 1 : ℤ) = ((ℓ - m : ℕ) : ℤ) by omega,
    show ((ℓ + 1 : ℕ) : ℤ) + (m + 1 : ℤ) = ((ℓ + m + 1 + 1 : ℕ) : ℤ) by omega,
    show (ℓ : ℤ) - m = ((ℓ - m : ℕ) : ℤ) by omega,
    show (ℓ : ℤ) + m = ((ℓ + m : ℕ) : ℤ) by omega]
  simp only [Int.toNat_natCast, Nat.factorial_succ]
  have hfac1 : ((ℓ - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((ℓ + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine sqrt_mul_sqrt_eq_mul_sqrt (by positivity) (by positivity) ?_
  push_cast; field_simp [hfac1, hfac2, Real.pi_ne_zero]; ring

private lemma coeffD_mul_normFactor {n m : ℕ} (hm : m + 1 ≤ n) :
    coeffD (n + 1) m * SphericalHarmonic.normFactor n (m + 1) =
      (1 / (2 * (n : ℝ) + 3)) * SphericalHarmonic.normFactor (n + 1) m := by
  rw [coeffD_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |((m + 1 : ℤ))| ≤ ↑n),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |(m : ℤ)| ≤ ↑(n + 1)),
    show (n : ℤ) - (m + 1 : ℤ) = ((n - (m + 1) : ℕ) : ℤ) by omega,
    show (n : ℤ) + (m + 1 : ℤ) = ((n + m + 1 : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) - m = (((n - (m + 1) + 1) + 1 : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) + m = ((n + m + 1 : ℕ) : ℤ) by omega]
  simp only [Int.toNat_natCast, Nat.factorial_succ]
  have hmR : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hfac1 : ((n - (m + 1)).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((n + m + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  refine sqrt_mul_sqrt_eq_mul_sqrt
    (div_nonneg (by push_cast; nlinarith) (by push_cast; nlinarith))
    (by positivity) ?_
  push_cast [hm]
  rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 by ring]
  field_simp [hfac1, hfac2, h2n1, Real.pi_ne_zero]; ring

private lemma coeffC_neg_mul_normFactor {n r : ℕ} (hr : r ≤ n) :
    coeffC (n + 1) (-((r + 1 : ℕ) : ℤ)) * SphericalHarmonic.normFactor (n + 2) r =
      ((((n : ℝ) + 1 - r) * ((n : ℝ) + 2 - r)) / (2 * (n : ℝ) + 3)) *
        SphericalHarmonic.normFactor (n + 1) (r + 1) := by
  rw [coeffC_def,
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |(r : ℤ)| ≤ ↑(n + 2)),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |((r + 1 : ℤ))| ≤ ↑(n + 1)),
    show ((n + 2 : ℕ) : ℤ) - r = (((n - r + 1) + 1 : ℕ) : ℤ) by omega,
    show ((n + 2 : ℕ) : ℤ) + r = ((n + r + 2 : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) - (r + 1 : ℤ) = ((n - r : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) + (r + 1 : ℤ) = ((n + r + 2 : ℕ) : ℤ) by omega]
  simp only [Int.toNat_natCast, Nat.factorial_succ]
  have hrR : (r : ℝ) ≤ n := by exact_mod_cast hr
  have hfac1 : ((n - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((n + r + 2).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  refine sqrt_mul_sqrt_eq_mul_sqrt (div_nonneg (by push_cast; nlinarith) (by positivity))
    (div_nonneg (by nlinarith) (by positivity)) ?_
  push_cast [hr]; field_simp [hfac1, hfac2, Real.pi_ne_zero]; ring

private lemma coeffD_neg_mul_normFactor {n r : ℕ} (hr : r ≤ n) :
    coeffD (n + 1) (-((r + 1 : ℕ) : ℤ)) * SphericalHarmonic.normFactor n r =
      ((((n : ℝ) + 1 + r) * ((n : ℝ) + 2 + r)) / (2 * (n : ℝ) + 3)) *
        SphericalHarmonic.normFactor (n + 1) (r + 1) := by
  rw [coeffD_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |(r : ℤ)| ≤ ↑n),
    SphericalHarmonic.normFactor_of_abs_le (by rw [abs_le]; omega : |((r + 1 : ℤ))| ≤ ↑(n + 1)),
    show (n : ℤ) - r = ((n - r : ℕ) : ℤ) by omega,
    show (n : ℤ) + r = ((n + r : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) - (r + 1 : ℤ) = ((n - r : ℕ) : ℤ) by omega,
    show ((n + 1 : ℕ) : ℤ) + (r + 1 : ℤ) = (((n + r + 1) + 1 : ℕ) : ℤ) by omega]
  simp only [Int.toNat_natCast, Nat.factorial_succ]
  have hfac1 : ((n - r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac2 : ((n + r).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2n1 : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
  refine sqrt_mul_sqrt_eq_mul_sqrt
    (div_nonneg (by push_cast; nlinarith) (by push_cast; nlinarith)) (by positivity) ?_
  push_cast
  rw [show 2 * ((n : ℝ) + 1) - 1 = 2 * (n : ℝ) + 1 by ring]
  field_simp [hfac1, hfac2, h2n1, Real.pi_ne_zero]; ring

/-! ### Section 3: Polar and Azimuthal Spherical Harmonic Recurrences -/

private lemma cos_mul_sphericalHarmonic_nat {ℓ m : ℕ} (hm : m ≤ ℓ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    (Real.cos θ : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ m φ θ =
      (coeffA ℓ m : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) m φ θ +
        (coeffB ℓ m : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) m φ θ := by
  rw [SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
    SphericalHarmonic.sphericalHarmonic_def]
  have hreal :
      Real.cos θ * (SphericalHarmonic.normFactor ℓ m * Real.assocLegendre ℓ m (Real.cos θ)) =
        coeffA ℓ m * (SphericalHarmonic.normFactor (ℓ + 1) m *
            Real.assocLegendre (ℓ + 1) m (Real.cos θ)) +
          coeffB ℓ m * (SphericalHarmonic.normFactor (ℓ - 1) m *
            Real.assocLegendre (ℓ - 1) m (Real.cos θ)) := by
    rcases ℓ with _ | n
    · obtain rfl : m = 0 := by omega
      have hsq : coeffA 0 0 * SphericalHarmonic.normFactor 1 0 =
          SphericalHarmonic.normFactor 0 0 := by
        rw [coeffA_def, SphericalHarmonic.normFactor_zero_right,
          SphericalHarmonic.normFactor_zero_right]
        rw [← Real.sqrt_mul (by norm_num)]
        congr 1; norm_num; field_simp [Real.pi_ne_zero]
      rw [show ((0 : ℕ) : ℤ) = 0 from rfl, Nat.zero_add, coeffB_zero, zero_mul, add_zero,
        Real.assocLegendre_zero_right, Real.assocLegendre_zero_right,
        Polynomial.legendre_zero, Polynomial.legendre_one, Polynomial.eval_one,
        Polynomial.eval_X, mul_one, ← mul_assoc, hsq]
      ring
    · rw [Real.assocLegendre_cos (n + 1) m hθ, Real.assocLegendre_cos (n + 2) m hθ,
        Nat.add_sub_cancel, Real.assocLegendre_cos n m hθ]
      simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast]
      have hrec := congrArg (Polynomial.eval (Real.cos θ))
        (X_mul_iterate_derivative_legendre n m)
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X] at hrec
      have hA := coeffA_mul_normFactor hm
      have hB : coeffB (n + 1) m * SphericalHarmonic.normFactor n m *
          ((Polynomial.derivative^[m]) (Polynomial.legendre n)).eval (Real.cos θ) =
          (((n : ℝ) + 1 + m) / (2 * (n : ℝ) + 3)) *
            SphericalHarmonic.normFactor (n + 1) m *
            ((Polynomial.derivative^[m]) (Polynomial.legendre n)).eval (Real.cos θ) := by
        rcases eq_or_lt_of_le hm with rfl | hlt
        · rw [Polynomial.iterate_derivative_eq_zero
              (by rw [Polynomial.natDegree_legendre]; omega), Polynomial.eval_zero, mul_zero,
            mul_zero]
        · rw [coeffB_mul_normFactor (Nat.lt_succ_iff.mp hlt)]
      have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      calc Real.cos θ * (SphericalHarmonic.normFactor (n + 1) m * ((-1 : ℝ) ^ m *
              Real.sin θ ^ m *
              ((Polynomial.derivative^[m]) (Polynomial.legendre (n + 1))).eval (Real.cos θ)))
          = ((-1 : ℝ) ^ m * Real.sin θ ^ m * SphericalHarmonic.normFactor (n + 1) m) /
              (2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 3) * Real.cos θ *
                ((Polynomial.derivative^[m]) (Polynomial.legendre (n + 1))).eval
                  (Real.cos θ)) := by field_simp [hden]
        _ = ((-1 : ℝ) ^ m * Real.sin θ ^ m * SphericalHarmonic.normFactor (n + 1) m) /
              (2 * (n : ℝ) + 3) * (((n : ℝ) + 2 - m) *
                ((Polynomial.derivative^[m]) (Polynomial.legendre (n + 2))).eval (Real.cos θ) +
              ((n : ℝ) + 1 + m) *
                ((Polynomial.derivative^[m]) (Polynomial.legendre n)).eval (Real.cos θ)) := by
              rw [hrec]
        _ = _ := by
              rw [← mul_assoc (coeffA (n + 1) m), ← mul_assoc (coeffB (n + 1) m), hA]
              linear_combination ((-1 : ℝ) ^ m * Real.sin θ ^ m) * hB.symm
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ) * Complex.exp (Complex.I * ((m : ℤ) : ℂ) * (φ : ℂ)))
    hreal
  simpa only [Complex.ofReal_mul, Complex.ofReal_add, mul_assoc, add_mul] using hC

/-- Polar cosine recurrence for complex spherical harmonics:
$\cos\theta\, Y_\ell^k(\varphi, \theta) = A_\ell^k Y_{\ell+1}^k(\varphi, \theta) +
B_\ell^k Y_{\ell-1}^k(\varphi, \theta)$. -/
theorem cos_mul_sphericalHarmonic_eq (ℓ : ℕ) (k : ℤ) (hk : |k| ≤ (ℓ : ℤ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    (Real.cos θ : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ k φ θ =
      (coeffA ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) k φ θ +
        (coeffB ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) k φ θ := by
  rw [abs_le] at hk
  rcases le_or_gt 0 k with hk0 | hk0
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    exact cos_mul_sphericalHarmonic_nat (by omega) hθ φ
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨(-k).toNat, by omega⟩
    subst hm_eq
    have hnat := cos_mul_sphericalHarmonic_nat (ℓ := ℓ) (m := m) (by omega) hθ φ
    have hstar := congrArg star hnat
    have hstar_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    simp only [star_mul', star_add, hstar_real] at hstar
    have hneg_pow (p : ℕ) :
        star (SphericalHarmonic.sphericalHarmonic p (m : ℤ) φ θ) =
          (-1 : ℂ) ^ (-(m : ℤ)) * SphericalHarmonic.sphericalHarmonic p (-(m : ℤ)) φ θ := by
      have h := SphericalHarmonic.star_sphericalHarmonic_neg p (-(m : ℤ)) φ θ
      rwa [neg_neg] at h
    rw [hneg_pow ℓ, hneg_pow (ℓ + 1), hneg_pow (ℓ - 1), ← coeffA_neg ℓ m,
      ← coeffB_neg ℓ m] at hstar
    have hsq : (-1 : ℂ) ^ (-(m : ℤ)) * (-1 : ℂ) ^ (-(m : ℤ)) = 1 := by
      rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
    linear_combination (-1 : ℂ) ^ (-(m : ℤ)) * hstar +
      ((Real.cos θ : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ (-m) φ θ -
        ((coeffA ℓ (-m) : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) (-m) φ θ +
          (coeffB ℓ (-m) : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) (-m) φ θ)) * hsq.symm

/-- Complex raising ladder identity for $\sin\theta\, e^{i\varphi} Y_\ell^k(\varphi, \theta)$. -/
theorem sin_exp_I_mul_sphericalHarmonic_eq (ℓ : ℕ) (k : ℤ) (hk : |k| ≤ (ℓ : ℤ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    (Real.sin θ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        SphericalHarmonic.sphericalHarmonic ℓ k φ θ =
      -(coeffC ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) (k + 1) φ θ +
        (coeffD ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) (k + 1) φ θ := by
  rw [abs_le] at hk
  have hexp :
      Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) =
        Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (φ : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [SphericalHarmonic.sphericalHarmonic_def, SphericalHarmonic.sphericalHarmonic_def,
    SphericalHarmonic.sphericalHarmonic_def]
  have hreal :
      Real.sin θ * (SphericalHarmonic.normFactor ℓ k * Real.assocLegendre ℓ k (Real.cos θ)) =
        -coeffC ℓ k * (SphericalHarmonic.normFactor (ℓ + 1) (k + 1) *
            Real.assocLegendre (ℓ + 1) (k + 1) (Real.cos θ)) +
          coeffD ℓ k * (SphericalHarmonic.normFactor (ℓ - 1) (k + 1) *
            Real.assocLegendre (ℓ - 1) (k + 1) (Real.cos θ)) := by
    rcases le_or_gt 0 k with hk0 | hk0
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
      have hm : m ≤ ℓ := by omega
      rcases ℓ with _ | n
      · obtain rfl : m = 0 := by omega
        have hsq : coeffC 0 0 * SphericalHarmonic.normFactor 1 1 =
            SphericalHarmonic.normFactor 0 0 := by
          rw [coeffC_def, SphericalHarmonic.normFactor_of_abs_le (by norm_num : |(1 : ℤ)| ≤ 1),
            SphericalHarmonic.normFactor_zero_right]
          rw [← Real.sqrt_mul (by norm_num)]
          congr 1; norm_num [Nat.factorial]; field_simp [Real.pi_ne_zero]
        rw [show ((0 : ℕ) : ℤ) = 0 from rfl, Nat.zero_add, zero_add, coeffD_zero, zero_mul,
          add_zero, Real.assocLegendre_zero_right, Real.assocLegendre_cos 1 1 hθ,
          Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
        simp only [zero_le_one, ↓reduceIte, Int.natAbs_one, pow_one, Function.iterate_one,
          Polynomial.legendre_one, Polynomial.derivative_X, Polynomial.eval_one, mul_one]
        linear_combination Real.sin θ * hsq.symm
      · rw [show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
          Real.assocLegendre_cos (n + 1) (m : ℤ) hθ,
          Real.assocLegendre_cos (n + 2) ((m + 1 : ℕ) : ℤ) hθ,
          Nat.add_sub_cancel, Real.assocLegendre_cos n ((m + 1 : ℕ) : ℤ) hθ]
        simp only [Nat.cast_nonneg, ↓reduceIte, Int.natAbs_natCast]
        have hrec := congrArg (Polynomial.eval (Real.cos θ))
          (iterate_derivative_legendre_succ_two_sub n m)
        simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hrec
        have hC : coeffC (n + 1) (m : ℤ) *
            SphericalHarmonic.normFactor (n + 2) ((m + 1 : ℕ) : ℤ) =
            (1 / (2 * (n : ℝ) + 3)) * SphericalHarmonic.normFactor (n + 1) m := by
          have hc := coeffC_mul_normFactor (ℓ := n + 1) hm
          rw [show (2 * ((n + 1 : ℕ) : ℝ) + 1) = 2 * (n : ℝ) + 3 by push_cast; ring] at hc
          exact hc
        have hD : coeffD (n + 1) (m : ℤ) * SphericalHarmonic.normFactor n ((m + 1 : ℕ) : ℤ) *
            ((Polynomial.derivative^[m + 1]) (Polynomial.legendre n)).eval (Real.cos θ) =
            (1 / (2 * (n : ℝ) + 3)) * SphericalHarmonic.normFactor (n + 1) m *
              ((Polynomial.derivative^[m + 1]) (Polynomial.legendre n)).eval (Real.cos θ) := by
          rcases le_or_gt (m + 1) n with hmn | hnm
          · simpa using congrArg (· * ((Polynomial.derivative^[m + 1])
              (Polynomial.legendre n)).eval (Real.cos θ)) (coeffD_mul_normFactor hmn)
          · rw [Polynomial.iterate_derivative_eq_zero
              (by rw [Polynomial.natDegree_legendre]; omega), Polynomial.eval_zero, mul_zero,
              mul_zero]
        have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
        calc Real.sin θ * (SphericalHarmonic.normFactor (n + 1) m * ((-1 : ℝ) ^ m *
                Real.sin θ ^ m *
                ((Polynomial.derivative^[m]) (Polynomial.legendre (n + 1))).eval (Real.cos θ)))
            = ((-1 : ℝ) ^ m * Real.sin θ ^ (m + 1) * SphericalHarmonic.normFactor (n + 1) m) /
                (2 * (n : ℝ) + 3) * ((2 * (n : ℝ) + 3) *
                  ((Polynomial.derivative^[m]) (Polynomial.legendre (n + 1))).eval
                    (Real.cos θ)) := by rw [pow_succ']; field_simp [hden]
          _ = ((-1 : ℝ) ^ m * Real.sin θ ^ (m + 1) * SphericalHarmonic.normFactor (n + 1) m) /
                (2 * (n : ℝ) + 3) *
                (((Polynomial.derivative^[m + 1]) (Polynomial.legendre (n + 2))).eval
                    (Real.cos θ) -
                  ((Polynomial.derivative^[m + 1]) (Polynomial.legendre n)).eval
                    (Real.cos θ)) := by rw [← hrec]
          _ = _ := by
                rw [pow_succ (-1 : ℝ) m]
                linear_combination ((-1 : ℝ) ^ m * Real.sin θ ^ (m + 1) *
                  ((Polynomial.derivative^[m + 1]) (Polynomial.legendre (n + 2))).eval
                    (Real.cos θ)) * hC.symm -
                  ((-1 : ℝ) ^ m * Real.sin θ ^ (m + 1)) * hD.symm
    · obtain ⟨r, hr_eq⟩ : ∃ r : ℕ, k = -((r + 1 : ℕ) : ℤ) := ⟨(-k).toNat - 1, by omega⟩
      subst hr_eq
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, ℓ = n + 1 := ⟨ℓ - 1, by omega⟩
      have hr : r ≤ n := by omega
      have hk1 : -((r + 1 : ℕ) : ℤ) + 1 = -(r : ℤ) := by omega
      rw [hk1, Nat.add_sub_cancel, Real.assocLegendre_cos (n + 1) (-((r + 1 : ℕ) : ℤ)) hθ,
        Real.assocLegendre_cos (n + 2) (-(r : ℤ)) hθ, Real.assocLegendre_cos n (-(r : ℤ)) hθ]
      have hnonneg_r (p : ℕ) (hp : r ≤ p) :
          SphericalHarmonic.normFactor p (-(r : ℤ)) *
            ((if (0 : ℤ) ≤ -(r : ℤ) then (-1 : ℝ) ^ (-(r : ℤ)).natAbs
              else ((p - (-(r : ℤ)).natAbs).factorial : ℝ) /
                ((p + (-(r : ℤ)).natAbs).factorial : ℝ)) *
              Real.sin θ ^ (-(r : ℤ)).natAbs *
              ((Polynomial.derivative^[(-(r : ℤ)).natAbs]) (Polynomial.legendre p)).eval
                (Real.cos θ)) =
            SphericalHarmonic.normFactor p (r : ℤ) * Real.sin θ ^ r *
              ((Polynomial.derivative^[r]) (Polynomial.legendre p)).eval (Real.cos θ) := by
        rcases Nat.eq_zero_or_pos r with rfl | hrpos
        · simp
        · have hneg : ¬ (0 : ℤ) ≤ -((r : ℕ) : ℤ) := by omega
          simp only [hneg, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
          linear_combination (Real.sin θ ^ r *
            ((Polynomial.derivative^[r]) (Polynomial.legendre p)).eval (Real.cos θ)) *
            SphericalHarmonic.normFactor_neg_mul_factorial_ratio hp
      have hneg_r1 : ¬ (0 : ℤ) ≤ -((r + 1 : ℕ) : ℤ) := by omega
      simp only [hneg_r1, ↓reduceIte]
      rw [← mul_assoc (SphericalHarmonic.normFactor (n + 1) (-((r + 1 : ℕ) : ℤ))),
        ← mul_assoc (SphericalHarmonic.normFactor (n + 1) (-((r + 1 : ℕ) : ℤ))),
        show (-((r + 1 : ℕ) : ℤ)).natAbs = r + 1 by omega,
        SphericalHarmonic.normFactor_neg_mul_factorial_ratio (by omega : r + 1 ≤ n + 1),
        hnonneg_r (n + 2) (by omega), hnonneg_r n hr]
      have hode := congrArg (Polynomial.eval (Real.cos θ))
        (one_sub_X_sq_mul_iterate_derivative_legendre_succ n r)
      simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_neg,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X,
        Polynomial.eval_C] at hode
      rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hode
      have hC := coeffC_neg_mul_normFactor hr
      have hD := coeffD_neg_mul_normFactor hr
      have hden : (2 * (n : ℝ) + 3) ≠ 0 := by positivity
      calc Real.sin θ * (SphericalHarmonic.normFactor (n + 1) (r + 1) * Real.sin θ ^ (r + 1) *
              ((Polynomial.derivative^[r + 1]) (Polynomial.legendre (n + 1))).eval (Real.cos θ))
          = (Real.sin θ ^ r * SphericalHarmonic.normFactor (n + 1) (r + 1)) / (2 * (n : ℝ) + 3) *
              ((2 * (n : ℝ) + 3) * Real.sin θ ^ 2 *
                ((Polynomial.derivative^[r + 1]) (Polynomial.legendre (n + 1))).eval
                  (Real.cos θ)) := by rw [pow_succ (Real.sin θ) r, pow_two]; field_simp [hden]
        _ = (Real.sin θ ^ r * SphericalHarmonic.normFactor (n + 1) (r + 1)) / (2 * (n : ℝ) + 3) *
              (-(((n : ℝ) + 1 - r) * ((n : ℝ) + 2 - r)) *
                  ((Polynomial.derivative^[r]) (Polynomial.legendre (n + 2))).eval (Real.cos θ) +
                (((n : ℝ) + 1 + r) * ((n : ℝ) + 2 + r)) *
                  ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval (Real.cos θ)) := by
              rw [hode]
        _ = _ := by
              push_cast at hC hD ⊢
              linear_combination -(Real.sin θ ^ r *
                ((Polynomial.derivative^[r]) (Polynomial.legendre (n + 2))).eval (Real.cos θ)) *
                  hC.symm + (Real.sin θ ^ r *
                  ((Polynomial.derivative^[r]) (Polynomial.legendre n)).eval (Real.cos θ)) *
                  hD.symm
  have hC := congrArg (fun r : ℝ ↦
    (r : ℂ) * Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (φ : ℂ))) hreal
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg] at hC ⊢
  rw [← hexp] at hC ⊢
  linear_combination hC

/-- Complex lowering ladder identity for $\sin\theta\, e^{-i\varphi} Y_\ell^k(\varphi, \theta)$,
derived by conjugating `sin_exp_I_mul_sphericalHarmonic_eq` at $-k$. -/
theorem sin_exp_neg_I_mul_sphericalHarmonic_eq (ℓ : ℕ) (k : ℤ) (hk : |k| ≤ (ℓ : ℤ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    (Real.sin θ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        SphericalHarmonic.sphericalHarmonic ℓ k φ θ =
      (coeffE ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) (k - 1) φ θ -
        (coeffF ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) (k - 1) φ θ := by
  have hneg := sin_exp_I_mul_sphericalHarmonic_eq ℓ (-k) (by rwa [abs_neg]) hθ φ
  have hstar := congrArg star hneg
  have hstar_real (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  simp only [star_mul', star_add, star_neg, hstar_real] at hstar
  have hexp_star : star (Complex.exp (Complex.I * (φ : ℂ))) =
      Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
  have hk_rw : (-k + 1 : ℤ) = -(k - 1) := by ring
  rw [hexp_star, hk_rw, SphericalHarmonic.star_sphericalHarmonic_neg ℓ k φ θ,
    SphericalHarmonic.star_sphericalHarmonic_neg (ℓ + 1) (k - 1) φ θ,
    SphericalHarmonic.star_sphericalHarmonic_neg (ℓ - 1) (k - 1) φ θ,
    coeffC_neg, coeffD_neg] at hstar
  have hpow : (-1 : ℂ) ^ (k - 1) = -((-1 : ℂ) ^ k) := by
    rw [zpow_sub₀ (by norm_num), zpow_one]; ring
  rw [hpow] at hstar
  have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]; norm_num
  linear_combination (-1 : ℂ) ^ k * hstar +
    ((Real.sin θ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) *
        SphericalHarmonic.sphericalHarmonic ℓ k φ θ -
      ((coeffE ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) (k - 1) φ θ -
        (coeffF ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) (k - 1) φ θ)) * hsq.symm

/-- Real azimuthal-cosine recurrence for complex spherical harmonics:
$\sin\theta\cos\varphi\, Y_\ell^k = \frac{1}{2}(-C_\ell^k Y_{\ell+1}^{k+1} +
D_\ell^k Y_{\ell-1}^{k+1} + E_\ell^k Y_{\ell+1}^{k-1} - F_\ell^k Y_{\ell-1}^{k-1})$. -/
theorem sin_cos_mul_sphericalHarmonic_eq (ℓ : ℕ) (k : ℤ) (hk : |k| ≤ (ℓ : ℤ)) {θ : ℝ}
    (hθ : θ ∈ Set.Icc 0 Real.pi) (φ : ℝ) :
    (Real.sin θ * Real.cos φ : ℂ) * SphericalHarmonic.sphericalHarmonic ℓ k φ θ =
      (1 / 2 : ℂ) *
        (-(coeffC ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) (k + 1) φ θ +
          (coeffD ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) (k + 1) φ θ +
          (coeffE ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ + 1) (k - 1) φ θ -
          (coeffF ℓ k : ℂ) * SphericalHarmonic.sphericalHarmonic (ℓ - 1) (k - 1) φ θ) := by
  have hcos : (Real.cos φ : ℂ) =
      (1 / 2 : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) +
        Complex.exp (-Complex.I * (φ : ℂ))) := by
    rw [show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring,
      show -Complex.I * (φ : ℂ) = (-(φ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  have h1 := sin_exp_I_mul_sphericalHarmonic_eq ℓ k hk hθ φ
  have h2 := sin_exp_neg_I_mul_sphericalHarmonic_eq ℓ k hk hθ φ
  rw [hcos]
  linear_combination (1 / 2 : ℂ) * (h1 + h2)

/-- Coordinate $\omega_2$ recurrence on `SphericalHarmonic.sphereHarmonic3D`. -/
theorem coordTwo_mul_sphereHarmonic3D (ℓ : ℕ) (k : ℤ) (hk : |k| ≤ (ℓ : ℤ)) (ω : S2) :
    ((ω : E3) 2 : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ k ω =
      (coeffA ℓ k : ℂ) * SphericalHarmonic.sphereHarmonic3D (ℓ + 1) k ω +
        (coeffB ℓ k : ℂ) * SphericalHarmonic.sphereHarmonic3D (ℓ - 1) k ω := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  simp only [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_two, one_mul,
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint _ _ hθ φ]
  exact cos_mul_sphericalHarmonic_eq ℓ k hk hθ φ

/-- Coordinate $\omega_0$ recurrence on `SphericalHarmonic.sphereHarmonic3D`. -/
theorem coordZero_mul_sphereHarmonic3D (ℓ : ℕ) (k : ℤ) (hk : |k| ≤ (ℓ : ℤ)) (ω : S2) :
    ((ω : E3) 0 : ℂ) * SphericalHarmonic.sphereHarmonic3D ℓ k ω =
      (1 / 2 : ℂ) *
        (-(coeffC ℓ k : ℂ) * SphericalHarmonic.sphereHarmonic3D (ℓ + 1) (k + 1) ω +
          (coeffD ℓ k : ℂ) * SphericalHarmonic.sphereHarmonic3D (ℓ - 1) (k + 1) ω +
          (coeffE ℓ k : ℂ) * SphericalHarmonic.sphereHarmonic3D (ℓ + 1) (k - 1) ω -
          (coeffF ℓ k : ℂ) * SphericalHarmonic.sphereHarmonic3D (ℓ - 1) (k - 1) ω) := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := SphericalHarmonic.exists_colatSpherePoint_eq ω
  simp only [SphericalHarmonic.coe_colatSpherePoint, SphericalHarmonic.polarPoint3D_zero, one_mul,
    SphericalHarmonic.sphereHarmonic3D_colatSpherePoint _ _ hθ φ]
  rw [Complex.ofReal_mul]
  exact sin_cos_mul_sphericalHarmonic_eq ℓ k hk hθ φ

end Papers.arxiv_2404_10159
