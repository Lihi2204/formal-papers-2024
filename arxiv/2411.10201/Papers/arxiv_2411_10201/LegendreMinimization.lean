module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Hindov, Shahaf Nitzan, Jan-Fredrik
   Olsen, Eskil Rydhe, "A sharp higher order Sobolev embedding", arXiv:2411.10201v1,
   https://arxiv.org/abs/2411.10201v1, DOI: https://doi.org/10.1112/mtk.70012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Mathlib.Data.Nat.Factorial.DoubleFactorial

import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Monic Legendre Polynomial Minimization, Gauss–Legendre Roots, and Landau Kernel Norms

Formalizes the sharp constant, monic Legendre polynomial minimization in $L^2(-1, 1)$, strict root
separation in $(-1, 1)$, Landau kernel polynomial $(1 - x^2)^k$ norm identities, and Kalyabin's
lower bound specialization at $q = 1$ under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_10201.sharpSobolevConst`, `Papers.arxiv_2411_10201.factorial_two_mul_eq`:
  the sharp embedding constant $1 / ((2k - 1)!! \sqrt{k + 1/2})$ and the double-factorial identity
  $(2k)! = 2^k k! (2k - 1)!!$.
* `Papers.arxiv_2411_10201.monicLegendre`,
  `Papers.arxiv_2411_10201.rodrigues_real_legendre`,
  `Papers.arxiv_2411_10201.monicLegendre_eq_const_mul_legendre`: monic Legendre polynomials via
  Rodrigues' formula and their exact scaling relation to `Polynomial.legendre`.
* `Papers.arxiv_2411_10201.integral_monicLegendre_sq`,
  `Papers.arxiv_2411_10201.exists_monic_eq_monicLegendre_add_sum`,
  `Papers.arxiv_2411_10201.integral_monicLegendre_sq_le_of_monic`,
  `Papers.arxiv_2411_10201.integral_monic_sq_eq_iff`: exact $L^2(-1, 1)$ norm and unique
  minimization over monic polynomials of degree $k$.
* `Papers.arxiv_2411_10201.existsUnique_strictMono_roots_monicLegendre`,
  `Papers.arxiv_2411_10201.legendreRoots`,
  `Papers.arxiv_2411_10201.monicLegendre_eq_prod_legendreRoots`: the unique strictly increasing
  $k$-tuple of roots of `monicLegendre k` in $(-1, 1)$ and the nodal factorization.
* `Papers.arxiv_2411_10201.integral_abs_one_sub_sq_pow`,
  `Papers.arxiv_2411_10201.iteratedDeriv_one_sub_sq_pow`,
  `Papers.arxiv_2411_10201.integral_iteratedDeriv_one_sub_sq_pow_sq`,
  `Papers.arxiv_2411_10201.landau_poly_norm_ratio`,
  `Papers.arxiv_2411_10201.kalyabinLowerBound_one_eq_sharpSobolevConst`: exact $L^1(-1, 1)$ and
  $k$-th derivative $L^2(-1, 1)$ norms of $(1 - x^2)^k$ and agreement with Kalyabin's lower bound
  at $q = 1$.

## Source correspondence

* `main.tex` (`arXiv:2411.10201v1`): Section 1 (Kalyabin's lower
  estimate at $q = 1$), Section 2.2 (monic Legendre minimization and $L^2(-1, 1)$ norm), and
  Section 2.3 (Landau kernel norm ratio).
-/

public section

namespace Papers.arxiv_2411_10201

open MeasureTheory Polynomial
open scoped Nat

/-! ### Sharp constant and double-factorial identities -/

/-- The sharp Sobolev embedding constant
$c_{k,2,1} = \frac{1}{(2k - 1)!! \sqrt{k + 1/2}}$ for
$W^{k,2}_0(-1, 1) \hookrightarrow L^1(-1, 1)$. -/
noncomputable def sharpSobolevConst (k : ℕ) : ℝ :=
  1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2))

theorem sharpSobolevConst_def :
    sharpSobolevConst = fun k ↦ 1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) := by rfl

@[simp]
theorem sharpSobolevConst_apply (k : ℕ) :
    sharpSobolevConst k = 1 / (((2 * k - 1)‼ : ℝ) * Real.sqrt ((k : ℝ) + 1 / 2)) := by rfl

private lemma odd_doubleFactorial_succ (k : ℕ) :
    (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
  cases k with
  | zero => rfl
  | succ m =>
    change (2 * m + 1 + 2)‼ = (2 * m + 3) * (2 * m + 1)‼
    rw [Nat.doubleFactorial_add_two]

/-- Even factorial decomposition $(2k)! = 2^k k! (2k - 1)!!$ for all $k \in \mathbb{N}$. -/
theorem factorial_two_mul_eq (k : ℕ) :
    (2 * k).factorial = 2 ^ k * k.factorial * (2 * k - 1)‼ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : 2 * (k + 1) = 2 * k + 2 := by ring
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, ih, hsub, odd_doubleFactorial_succ,
      pow_succ, Nat.factorial_succ]
    ring

private lemma doubleFactorial_odd_pos (k : ℕ) : 0 < (2 * k - 1)‼ := by
  by_contra h
  have h0 : (2 * k - 1)‼ = 0 := by omega
  have hfac := factorial_two_mul_eq k
  rw [h0, mul_zero] at hfac
  exact Nat.factorial_ne_zero (2 * k) hfac

/-- The sharp embedding constant `sharpSobolevConst k` is strictly positive for every $k$. -/
theorem sharpSobolevConst_pos (k : ℕ) : 0 < sharpSobolevConst k := by
  rw [sharpSobolevConst_apply]
  have hdf : (0 : ℝ) < ((2 * k - 1)‼ : ℝ) := Nat.cast_pos.mpr (doubleFactorial_odd_pos k)
  have hsq : 0 < Real.sqrt ((k : ℝ) + 1 / 2) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- At order $k = 0$, `sharpSobolevConst 0 = √2`. -/
theorem sharpSobolevConst_zero : sharpSobolevConst 0 = Real.sqrt 2 := by
  rw [sharpSobolevConst_apply]
  have h0 : ((2 * 0 - 1)‼ : ℝ) = 1 := by norm_num
  rw [h0, one_mul, Nat.cast_zero, zero_add]
  have hmul : Real.sqrt 2 * Real.sqrt (1 / 2 : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by positivity)]
    norm_num
  have hne : Real.sqrt (1 / 2 : ℝ) ≠ 0 := by positivity
  exact (div_eq_iff hne).mpr hmul.symm

/-! ### Monic Legendre polynomials, Rodrigues bridge, and $L^2(-1, 1)$ minimization -/

/-- The $k$-th monic Legendre polynomial on $[-1, 1]$, defined via Rodrigues' formula
$P_k(y) = \frac{k!}{(2k)!} \frac{\mathrm{d}^k}{\mathrm{d}y^k}[(y^2 - 1)^k]$. -/
noncomputable def monicLegendre (k : ℕ) : Polynomial ℝ :=
  Polynomial.C ((k.factorial : ℝ) / ((2 * k).factorial : ℝ)) *
    Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1) ^ k)

theorem monicLegendre_def (k : ℕ) :
    monicLegendre k =
      Polynomial.C ((k.factorial : ℝ) / ((2 * k).factorial : ℝ)) *
        Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1) ^ k) := by rfl

private lemma iterate_derivative_C_mul (m : ℕ) (a : ℝ) (q : Polynomial ℝ) :
    Polynomial.derivative^[m] (Polynomial.C a * q) =
      Polynomial.C a * Polynomial.derivative^[m] q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative m q]

private lemma iterate_derivative_comp_affine (m : ℕ) (a b : ℝ) (q : Polynomial ℝ) :
    Polynomial.derivative^[m] (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
      Polynomial.C (a ^ m) *
        (Polynomial.derivative^[m] q).comp (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
  induction m generalizing q with
  | zero => simp
  | succ m ih =>
    have hstep : Polynomial.derivative (q.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
        Polynomial.C a *
          (Polynomial.derivative q).comp (Polynomial.C a * Polynomial.X + Polynomial.C b) := by
      rw [Polynomial.derivative_comp]
      simp
    rw [Function.iterate_succ_apply, hstep, iterate_derivative_C_mul,
      ih (Polynomial.derivative q), ← mul_assoc, ← Polynomial.C_mul, pow_succ',
      Function.iterate_succ_apply]

/-- Rodrigues' formula for the classical real Legendre polynomial `Polynomial.legendre`:
$2^k k! P_k^{\mathrm{std}}(X) = \frac{\mathrm{d}^k}{\mathrm{d}X^k}[(X^2 - 1)^k]$. -/
theorem rodrigues_real_legendre (k : ℕ) :
    Polynomial.C ((2 : ℝ) ^ k * (k.factorial : ℝ)) * Polynomial.legendre k =
      Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1) ^ k) := by
  let L : Polynomial ℝ := Polynomial.C (-1 / 2 : ℝ) * Polynomial.X + Polynomial.C (1 / 2 : ℝ)
  have hL_eq : Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) = L := by
    dsimp [L]
    rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Polynomial.C_neg]
    ring
  have hleg : Polynomial.legendre k = (Quadrature.shiftedLegendreReal k).comp L := by
    rw [Polynomial.legendre_def, Quadrature.shiftedLegendreReal_def, hL_eq]
    rfl
  let q : Polynomial ℝ := Polynomial.X ^ k * (1 - Polynomial.X) ^ k
  have hqL : q.comp L = Polynomial.C ((-1 / 4 : ℝ) ^ k) * (Polynomial.X ^ 2 - 1) ^ k := by
    have h1 : 1 - L = Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X) := by
      have h2 : Polynomial.C (1 / 2 : ℝ) * 2 = 1 := by
        rw [← Polynomial.C_ofNat, ← Polynomial.C_mul]; norm_num
      linear_combination hL_eq - h2
    have hL2 : L = Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X) := hL_eq.symm
    calc
      q.comp L = L ^ k * (1 - L) ^ k := by simp [q]
      _ = (Polynomial.C (1 / 2 : ℝ) * (1 - Polynomial.X)) ^ k *
            (Polynomial.C (1 / 2 : ℝ) * (1 + Polynomial.X)) ^ k := by rw [h1, hL2]
      _ = Polynomial.C ((-1 / 4 : ℝ) ^ k) * (Polynomial.X ^ 2 - 1) ^ k := by
          rw [mul_pow, mul_pow, ← Polynomial.C_pow]
          have hprod : (1 - Polynomial.X : Polynomial ℝ) ^ k * (1 + Polynomial.X) ^ k =
              Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.X ^ 2 - 1) ^ k := by
            rw [← mul_pow, show (1 - Polynomial.X : Polynomial ℝ) * (1 + Polynomial.X) =
                Polynomial.C (-1 : ℝ) * (Polynomial.X ^ 2 - 1) by
                  rw [Polynomial.C_neg, Polynomial.C_1]; ring,
              mul_pow, ← Polynomial.C_pow]
          calc
            Polynomial.C ((1 / 2 : ℝ) ^ k) * (1 - Polynomial.X) ^ k *
                (Polynomial.C ((1 / 2 : ℝ) ^ k) * (1 + Polynomial.X) ^ k)
              = Polynomial.C ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
                  ((1 - Polynomial.X) ^ k * (1 + Polynomial.X) ^ k) := by
                rw [Polynomial.C_mul]; ring
            _ = Polynomial.C ((-1 / 4 : ℝ) ^ k) * (Polynomial.X ^ 2 - 1) ^ k := by
                rw [hprod, ← mul_assoc, ← Polynomial.C_mul]
                congr 1
                rw [← mul_pow, ← mul_pow]
                ring
  have hchain := iterate_derivative_comp_affine k (-1 / 2 : ℝ) (1 / 2 : ℝ) q
  change Polynomial.derivative^[k] (q.comp L) =
    Polynomial.C ((-1 / 2 : ℝ) ^ k) * (Polynomial.derivative^[k] q).comp L at hchain
  rw [hqL, iterate_derivative_C_mul,
    ← Quadrature.factorial_mul_shiftedLegendreReal_eq k] at hchain
  have hcomp_mul :
      (Polynomial.C (k.factorial : ℝ) * Quadrature.shiftedLegendreReal k).comp L =
        Polynomial.C (k.factorial : ℝ) * Polynomial.legendre k := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, hleg]
  rw [hcomp_mul, ← mul_assoc, ← Polynomial.C_mul] at hchain
  have hmul := congrArg (fun p ↦ Polynomial.C ((-4 : ℝ) ^ k) * p) hchain
  rw [← mul_assoc, ← mul_assoc, ← Polynomial.C_mul, ← Polynomial.C_mul] at hmul
  have hc1 : (-4 : ℝ) ^ k * (-1 / 4 : ℝ) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  have hc2 : (-4 : ℝ) ^ k * ((-1 / 2 : ℝ) ^ k * (k.factorial : ℝ)) =
      (2 : ℝ) ^ k * (k.factorial : ℝ) := by
    rw [← mul_assoc, ← mul_pow]; ring
  rw [hc1, hc2, Polynomial.C_1, one_mul] at hmul
  exact hmul.symm

/-- Exact scaling relation between `monicLegendre k` and `Polynomial.legendre k`:
$P_k = \frac{k!}{(2k - 1)!!} P_k^{\mathrm{std}}$. -/
theorem monicLegendre_eq_const_mul_legendre (k : ℕ) :
    monicLegendre k =
      Polynomial.C ((k.factorial : ℝ) / ((2 * k - 1)‼ : ℝ)) * Polynomial.legendre k := by
  rw [monicLegendre_def, ← rodrigues_real_legendre k, ← mul_assoc, ← Polynomial.C_mul]
  congr 1
  have hfac : ((2 * k).factorial : ℝ) = (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k - 1)‼ : ℝ) := by
    exact_mod_cast factorial_two_mul_eq k
  have h2 : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos k).ne'
  rw [hfac]
  field_simp

private lemma coeff_iterate_derivative_mul_factorial (j : ℕ) (p : Polynomial ℝ) (m : ℕ) :
    (Polynomial.derivative^[j] p).coeff m * (m.factorial : ℝ) =
      p.coeff (m + j) * ((m + j).factorial : ℝ) := by
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', Polynomial.coeff_derivative]
    have hstep := ih (m + 1)
    have hfac : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hadd : m + 1 + j = m + (j + 1) := by omega
    rw [hfac, hadd] at hstep
    calc
      (Polynomial.derivative^[j] p).coeff (m + 1) * ((m : ℝ) + 1) * (m.factorial : ℝ)
        = (Polynomial.derivative^[j] p).coeff (m + 1) * (((m : ℝ) + 1) * (m.factorial : ℝ)) := by
            ring
      _ = p.coeff (m + (j + 1)) * ((m + (j + 1)).factorial : ℝ) := hstep

private lemma monic_X_sq_sub_one : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).Monic := by
  simpa using Polynomial.monic_X_pow_sub_C (1 : ℝ) (by omega : 2 ≠ 0)

private lemma natDegree_X_sq_sub_one : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 := by
  simpa using Polynomial.natDegree_X_pow_sub_C (n := 2) (a := (1 : ℝ))

private lemma coeff_monicLegendre_of_gt {k m : ℕ} (hm : k < m) :
    (monicLegendre k).coeff m = 0 := by
  let q : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ k
  have hq_deg : q.natDegree = 2 * k := by
    rw [monic_X_sq_sub_one.natDegree_pow, natDegree_X_sq_sub_one, mul_comm]
  have hq_gt : q.coeff (m + k) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hiter := coeff_iterate_derivative_mul_factorial k q m
  rw [hq_gt, zero_mul] at hiter
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcoeff0 : (Polynomial.derivative^[k] q).coeff m = 0 :=
    (mul_eq_zero.mp hiter).resolve_right hm_ne
  rw [monicLegendre_def, Polynomial.coeff_C_mul, hcoeff0, mul_zero]

private lemma coeff_monicLegendre_self (k : ℕ) :
    (monicLegendre k).coeff k = 1 := by
  let q : Polynomial ℝ := (Polynomial.X ^ 2 - 1) ^ k
  have hq_mon : q.Monic := monic_X_sq_sub_one.pow k
  have hq_deg : q.natDegree = 2 * k := by
    rw [monic_X_sq_sub_one.natDegree_pow, natDegree_X_sq_sub_one, mul_comm]
  have hq_top : q.coeff (k + k) = 1 := by
    rw [show k + k = 2 * k by omega, ← hq_deg]
    exact hq_mon.leadingCoeff
  have hiter := coeff_iterate_derivative_mul_factorial k q k
  rw [hq_top, one_mul, show k + k = 2 * k by omega] at hiter
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  rw [monicLegendre_def, Polynomial.coeff_C_mul]
  have hderiv : (Polynomial.derivative^[k] q).coeff k =
      ((2 * k).factorial : ℝ) / (k.factorial : ℝ) :=
    (eq_div_iff hk_ne).mpr hiter
  rw [hderiv]
  field_simp

/-- The polynomial `monicLegendre k` has `natDegree` equal to $k$. -/
@[simp]
theorem natDegree_monicLegendre (k : ℕ) : (monicLegendre k).natDegree = k := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ coeff_monicLegendre_of_gt hm
  · rw [coeff_monicLegendre_self]
    exact one_ne_zero

/-- Every `monicLegendre k` is a monic polynomial. -/
theorem monic_monicLegendre (k : ℕ) : (monicLegendre k).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_monicLegendre]
  exact coeff_monicLegendre_self k

/-- Every `monicLegendre k` is nonzero. -/
theorem monicLegendre_ne_zero (k : ℕ) : monicLegendre k ≠ 0 :=
  (monic_monicLegendre k).ne_zero

/-- The polynomial `monicLegendre k` has `degree` equal to $k$. -/
@[simp]
theorem degree_monicLegendre (k : ℕ) : (monicLegendre k).degree = k := by
  rw [Polynomial.degree_eq_natDegree (monicLegendre_ne_zero k), natDegree_monicLegendre]

/-- Distinct monic Legendre polynomials are orthogonal in $L^2(-1, 1)$. -/
theorem integral_monicLegendre_mul_eq_zero {j k : ℕ} (hjk : j ≠ k) :
    (∫ y in (-1 : ℝ)..1, (monicLegendre j).eval y * (monicLegendre k).eval y) = 0 := by
  have hfun : (fun y : ℝ ↦ (monicLegendre j).eval y * (monicLegendre k).eval y) =
      fun y ↦ (((j.factorial : ℝ) / ((2 * j - 1)‼ : ℝ)) *
        ((k.factorial : ℝ) / ((2 * k - 1)‼ : ℝ))) *
          ((Polynomial.legendre j).eval y * (Polynomial.legendre k).eval y) := by
    ext y
    rw [monicLegendre_eq_const_mul_legendre j, monicLegendre_eq_const_mul_legendre k]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre,
    ite_eq_right_iff.mpr fun h ↦ absurd h hjk, mul_zero]

/-- Exact squared $L^2(-1, 1)$ norm of `monicLegendre k`:
$\int_{-1}^1 P_k(y)^2\,\mathrm{d}y = (k!\, c_{k,2,1})^2$. -/
theorem integral_monicLegendre_sq (k : ℕ) :
    (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2) =
      ((k.factorial : ℝ) * sharpSobolevConst k) ^ 2 := by
  have hfun : (fun y : ℝ ↦ ((monicLegendre k).eval y) ^ 2) =
      fun y ↦ ((k.factorial : ℝ) / ((2 * k - 1)‼ : ℝ)) ^ 2 *
        ((Polynomial.legendre k).eval y * (Polynomial.legendre k).eval y) := by
    ext y
    rw [monicLegendre_eq_const_mul_legendre k]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  simp only [↓reduceIte, sharpSobolevConst_apply]
  have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos k).ne'
  have hsq : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- Exact $L^2(-1, 1)$ norm of `monicLegendre k`:
$\sqrt{\int_{-1}^1 P_k(y)^2\,\mathrm{d}y} = k!\, c_{k,2,1}$. -/
theorem sqrt_integral_monicLegendre_sq (k : ℕ) :
    Real.sqrt (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2) =
      (k.factorial : ℝ) * sharpSobolevConst k := by
  rw [integral_monicLegendre_sq]
  exact Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg _) (sharpSobolevConst_pos k).le)

/-- The squared $L^2(-1, 1)$ norm of `monicLegendre k` is strictly positive. -/
theorem integral_monicLegendre_sq_pos (k : ℕ) :
    0 < ∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2 := by
  rw [integral_monicLegendre_sq]
  exact sq_pos_of_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (sharpSobolevConst_pos k))

private lemma continuous_poly_eval (p : Polynomial ℝ) : Continuous (fun y : ℝ ↦ p.eval y) :=
  continuous_iff_continuousAt.mpr fun y ↦ (p.hasDerivAt y).continuousAt

private lemma eval_sum_C_mul_monicLegendre (m : ℕ) (a : ℕ → ℝ) (y : ℝ) :
    (∑ n ∈ Finset.range m, Polynomial.C (a n) * monicLegendre n).eval y =
      ∑ n ∈ Finset.range m, a n * (monicLegendre n).eval y := by
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using
    map_sum (Polynomial.evalRingHom y)
      (fun n ↦ Polynomial.C (a n) * monicLegendre n) (Finset.range m)

private lemma integral_sum_C_mul_monicLegendre_sq (m : ℕ) (a : ℕ → ℝ) :
    (∫ y in (-1 : ℝ)..1,
        ((∑ n ∈ Finset.range m, Polynomial.C (a n) * monicLegendre n).eval y) ^ 2) =
      ∑ n ∈ Finset.range m, (a n) ^ 2 * ∫ y in (-1 : ℝ)..1, ((monicLegendre n).eval y) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    let S : Polynomial ℝ := ∑ n ∈ Finset.range m, Polynomial.C (a n) * monicLegendre n
    have hsplit : (fun y : ℝ ↦
        ((∑ n ∈ Finset.range (m + 1), Polynomial.C (a n) * monicLegendre n).eval y) ^ 2) =
        fun y ↦ ((S.eval y) ^ 2 +
          2 * a m * (S.eval y * (monicLegendre m).eval y)) +
          (a m) ^ 2 * ((monicLegendre m).eval y) ^ 2 := by
      ext y
      rw [Finset.sum_range_succ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      ring
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (S.eval y) ^ 2) volume (-1) 1 :=
      ((continuous_poly_eval S).pow 2).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun y : ℝ ↦ 2 * a m * (S.eval y * (monicLegendre m).eval y)) volume (-1) 1 :=
      (continuous_const.mul ((continuous_poly_eval S).mul
        (continuous_poly_eval (monicLegendre m)))).intervalIntegrable _ _
    have hint3 : IntervalIntegrable
        (fun y : ℝ ↦ (a m) ^ 2 * ((monicLegendre m).eval y) ^ 2) volume (-1) 1 :=
      (continuous_const.mul
        ((continuous_poly_eval (monicLegendre m)).pow 2)).intervalIntegrable _ _
    have hcross : (∫ y in (-1 : ℝ)..1, S.eval y * (monicLegendre m).eval y) = 0 := by
      have hsum : (fun y : ℝ ↦ S.eval y * (monicLegendre m).eval y) =
          fun y ↦ ∑ n ∈ Finset.range m, a n *
            ((monicLegendre n).eval y * (monicLegendre m).eval y) := by
        ext y
        rw [eval_sum_C_mul_monicLegendre, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n _ ↦ by ring
      have hint_sum : ∀ n ∈ Finset.range m,
          IntervalIntegrable
            (fun y : ℝ ↦ a n * ((monicLegendre n).eval y * (monicLegendre m).eval y))
            volume (-1) 1 := fun n _ ↦
        (continuous_const.mul ((continuous_poly_eval (monicLegendre n)).mul
          (continuous_poly_eval (monicLegendre m)))).intervalIntegrable _ _
      rw [hsum, intervalIntegral.integral_finsetSum hint_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        integral_monicLegendre_mul_eq_zero (Nat.ne_of_lt (Finset.mem_range.mp hn)), mul_zero]
    rw [hsplit, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hcross, mul_zero, add_zero, ih, Finset.sum_range_succ]

/-- Orthogonal expansion and Pythagorean $L^2(-1, 1)$ norm decomposition of any monic polynomial
of degree $k$ in the `monicLegendre` basis. -/
theorem exists_monic_eq_monicLegendre_add_sum {k : ℕ} {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = k) :
    ∃ c : ℕ → ℝ,
      p = monicLegendre k + ∑ n ∈ Finset.range k, Polynomial.C (c n) * monicLegendre n ∧
      (∫ y in (-1 : ℝ)..1, (p.eval y) ^ 2) =
        (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2) +
          ∑ n ∈ Finset.range k,
            (c n) ^ 2 * ∫ y in (-1 : ℝ)..1, ((monicLegendre n).eval y) ^ 2 := by
  let q : Polynomial ℝ := p - monicLegendre k
  have hq_deg : q.degree < (k : WithBot ℕ) := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]
      have hle : q.natDegree ≤ k := by
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        rw [hdeg, natDegree_monicLegendre, max_self]
      have hne : q.natDegree ≠ k := by
        intro heq
        have hlead : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
        rw [Polynomial.leadingCoeff, heq] at hlead
        apply hlead
        simp only [q, Polynomial.coeff_sub, coeff_monicLegendre_self]
        have hp_k : p.coeff k = 1 := by
          rw [← hdeg, ← Polynomial.leadingCoeff]
          exact hmon
        rw [hp_k, sub_self]
      omega
  obtain ⟨d, hd⟩ := Polynomial.exists_eq_sum_legendre hq_deg
  let c : ℕ → ℝ := fun n ↦ d n * (((2 * n - 1)‼ : ℝ) / (n.factorial : ℝ))
  have hq_eq : q = ∑ n ∈ Finset.range k, Polynomial.C (c n) * monicLegendre n := by
    rw [hd]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [monicLegendre_eq_const_mul_legendre n, ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    dsimp [c]
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hdf : ((2 * n - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos n).ne'
    field_simp
  have hp_eq : p = monicLegendre k + ∑ n ∈ Finset.range k, Polynomial.C (c n) * monicLegendre n :=
    by rw [← hq_eq]; dsimp [q]; abel
  refine ⟨c, hp_eq, ?_⟩
  let a : ℕ → ℝ := fun n ↦ if n < k then c n else 1
  have hp_sum : p = ∑ n ∈ Finset.range (k + 1), Polynomial.C (a n) * monicLegendre n := by
    rw [Finset.sum_range_succ]
    simp only [a, lt_irrefl, ↓reduceIte, Polynomial.C_1, one_mul]
    rw [hp_eq, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]
  have hpyth := integral_sum_C_mul_monicLegendre_sq (k + 1) a
  rw [← hp_sum, Finset.sum_range_succ] at hpyth
  simp only [a, lt_irrefl, ↓reduceIte, one_pow, one_mul] at hpyth
  rw [hpyth, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun n hn ↦ by simp [Finset.mem_range.mp hn]

/-- Among all monic polynomials of degree $k$, `monicLegendre k` minimizes the squared
$L^2(-1, 1)$ norm. -/
theorem integral_monicLegendre_sq_le_of_monic {k : ℕ} {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = k) :
    (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2) ≤
      ∫ y in (-1 : ℝ)..1, (p.eval y) ^ 2 := by
  obtain ⟨c, -, hint⟩ := exists_monic_eq_monicLegendre_add_sum hmon hdeg
  have hnn : 0 ≤ ∑ n ∈ Finset.range k,
      (c n) ^ 2 * ∫ y in (-1 : ℝ)..1, ((monicLegendre n).eval y) ^ 2 :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (sq_nonneg _) (integral_monicLegendre_sq_pos n).le
  linarith

/-- Unique minimization of the $L^2(-1, 1)$ norm over monic polynomials of degree $k$: equality
holds if and only if $p = P_k$. -/
theorem integral_monic_sq_eq_iff {k : ℕ} {p : Polynomial ℝ}
    (hmon : p.Monic) (hdeg : p.natDegree = k) :
    (∫ y in (-1 : ℝ)..1, (p.eval y) ^ 2) =
      (∫ y in (-1 : ℝ)..1, ((monicLegendre k).eval y) ^ 2) ↔
      p = monicLegendre k := by
  constructor
  · intro heq
    obtain ⟨c, hp, hint⟩ := exists_monic_eq_monicLegendre_add_sum hmon hdeg
    have hsum0 : ∑ n ∈ Finset.range k,
        (c n) ^ 2 * ∫ y in (-1 : ℝ)..1, ((monicLegendre n).eval y) ^ 2 = 0 := by
      linarith
    have hc0 : ∀ n ∈ Finset.range k, c n = 0 := by
      intro n hn
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (sq_nonneg (c m)) (integral_monicLegendre_sq_pos m).le).mp hsum0 n hn
      have hsq0 : (c n) ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right (integral_monicLegendre_sq_pos n).ne'
      exact sq_eq_zero_iff.mp hsq0
    rw [hp]
    have hpoly0 : ∑ n ∈ Finset.range k, Polynomial.C (c n) * monicLegendre n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by simp [hc0 n hn]
    rw [hpoly0, add_zero]
  · rintro rfl
    rfl

/-! ### Distinct roots of `monicLegendre k` in `(-1, 1)` -/

private lemma eval_monicLegendre_eq_zero_iff_shiftedLegendreReal (k : ℕ) (y : ℝ) :
    (monicLegendre k).eval y = 0 ↔
      (Quadrature.shiftedLegendreReal k).eval ((1 - y) / 2) = 0 := by
  have hconst_ne : ((k.factorial : ℝ) / ((2 * k - 1)‼ : ℝ)) ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos k).ne')
  have hleg_eval : (Polynomial.legendre k).eval y =
      (Quadrature.shiftedLegendreReal k).eval ((1 - y) / 2) := by
    have hmap : (Polynomial.shiftedLegendre k).map (algebraMap ℤ ℝ) =
        Quadrature.shiftedLegendreReal k := rfl
    rw [Polynomial.legendre_def, hmap, Polynomial.eval_comp]
    congr 1
    simp
    ring
  rw [monicLegendre_eq_const_mul_legendre, Polynomial.eval_mul, Polynomial.eval_C,
    mul_eq_zero, or_iff_right hconst_ne, hleg_eval]

/-- For every $k \in \mathbb{N}$, `monicLegendre k` has a unique strictly increasing $k$-tuple of
roots in $(-1, 1)$. -/
theorem existsUnique_strictMono_roots_monicLegendre (k : ℕ) :
    ∃! yNodes : Fin k → ℝ,
      StrictMono yNodes ∧
      (∀ n, yNodes n ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ∀ n, (monicLegendre k).eval (yNodes n) = 0 := by
  obtain ⟨ξ, ⟨hξ_mono, hξ_Ioo, hξ_root⟩, hξ_uniq⟩ :=
    Quadrature.existsUnique_strictMono_roots_shiftedLegendreReal k
  let yNodes : Fin k → ℝ := fun n ↦ 1 - 2 * ξ (Fin.rev n)
  refine ⟨yNodes, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    have hrev : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    have hlt := hξ_mono hrev
    dsimp [yNodes]
    linarith
  · intro n
    obtain ⟨h0, h1⟩ := hξ_Ioo (Fin.rev n)
    dsimp [yNodes]
    exact ⟨by linarith, by linarith⟩
  · intro n
    rw [eval_monicLegendre_eq_zero_iff_shiftedLegendreReal]
    dsimp [yNodes]
    rw [show (1 - (1 - 2 * ξ (Fin.rev n))) / 2 = ξ (Fin.rev n) by ring]
    exact hξ_root (Fin.rev n)
  · intro z ⟨hz_mono, hz_Ioo, hz_root⟩
    let η : Fin k → ℝ := fun j ↦ (1 - z (Fin.rev j)) / 2
    have hη_eq : η = ξ := by
      refine hξ_uniq η ⟨?_, ?_, ?_⟩
      · intro i j hij
        have hlt := hz_mono (Fin.rev_lt_rev.mpr hij)
        dsimp [η]
        linarith
      · intro j
        obtain ⟨h0, h1⟩ := hz_Ioo (Fin.rev j)
        dsimp [η]
        exact ⟨by linarith, by linarith⟩
      · intro j
        exact (eval_monicLegendre_eq_zero_iff_shiftedLegendreReal k (z (Fin.rev j))).mp
          (hz_root (Fin.rev j))
    funext n
    have hn := congrFun hη_eq (Fin.rev n)
    dsimp [η, yNodes] at hn ⊢
    rw [Fin.rev_rev] at hn
    linarith

/-- The unique strictly increasing $k$-tuple of roots of `monicLegendre k` in $(-1, 1)$. -/
noncomputable def legendreRoots (k : ℕ) : Fin k → ℝ :=
  (existsUnique_strictMono_roots_monicLegendre k).choose

theorem legendreRoots_def (k : ℕ) :
    legendreRoots k = (existsUnique_strictMono_roots_monicLegendre k).choose := by rfl

/-- The roots `legendreRoots k` are strictly increasing. -/
theorem strictMono_legendreRoots (k : ℕ) : StrictMono (legendreRoots k) :=
  (existsUnique_strictMono_roots_monicLegendre k).choose_spec.1.1

/-- Every root `legendreRoots k n` lies in the open interval $(-1, 1)$. -/
theorem legendreRoots_mem_Ioo (k : ℕ) (n : Fin k) :
    legendreRoots k n ∈ Set.Ioo (-1 : ℝ) 1 :=
  (existsUnique_strictMono_roots_monicLegendre k).choose_spec.1.2.1 n

/-- Every `legendreRoots k n` is a root of `monicLegendre k`. -/
theorem eval_monicLegendre_legendreRoots (k : ℕ) (n : Fin k) :
    (monicLegendre k).eval (legendreRoots k n) = 0 :=
  (existsUnique_strictMono_roots_monicLegendre k).choose_spec.1.2.2 n

/-- Nodal factorization of `monicLegendre k` over its $k$ distinct roots in $(-1, 1)$. -/
theorem monicLegendre_eq_prod_legendreRoots (k : ℕ) :
    monicLegendre k = ∏ n : Fin k, (Polynomial.X - Polynomial.C (legendreRoots k n)) := by
  classical
  let Q : Polynomial ℝ := ∏ n : Fin k, (Polynomial.X - Polynomial.C (legendreRoots k n))
  have hQ_mon : Q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun n _ ↦ Polynomial.monic_X_sub_C _
  have hQ_deg : Q.natDegree = k := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun n _ ↦ Polynomial.monic_X_sub_C _]
    simp
  let R : Polynomial ℝ := monicLegendre k - Q
  by_contra hne
  have hR0 : R ≠ 0 := sub_ne_zero.mpr hne
  have hR_lt : R.natDegree < k := by
    have hle : R.natDegree ≤ k := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      rw [natDegree_monicLegendre, hQ_deg, max_self]
    have hR_ne_k : R.natDegree ≠ k := by
      intro heq
      have hlead : R.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0
      rw [Polynomial.leadingCoeff, heq] at hlead
      apply hlead
      have hQ_k : Q.coeff k = 1 := by
        rw [← hQ_deg, ← Polynomial.leadingCoeff]
        exact hQ_mon
      simp [R, coeff_monicLegendre_self, hQ_k]
    omega
  have hsub : Finset.univ.image (legendreRoots k) ⊆ R.roots.toFinset := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Finset.mem_image.mp hx
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hR0).mpr ?_)
    have hQn : Q.eval (legendreRoots k n) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ n) (by simp)
    simp [R, eval_monicLegendre_legendreRoots, hQn]
  have hcard_ge : k ≤ R.roots.toFinset.card := by
    calc
      k = (Finset.univ.image (legendreRoots k)).card := by
            rw [Finset.card_image_of_injective _ (strictMono_legendreRoots k).injective,
              Finset.card_univ, Fintype.card_fin]
      _ ≤ R.roots.toFinset.card := Finset.card_le_card hsub
  have hcard_le : R.roots.toFinset.card ≤ R.natDegree :=
    (Multiset.toFinset_card_le R.roots).trans (Polynomial.card_roots' R)
  omega

/-- Pointwise nodal product formula $P_k(y) = \prod_{n=0}^{k-1} (y - y_n)$ for
`monicLegendre k`. -/
theorem eval_monicLegendre_eq_prod (k : ℕ) (y : ℝ) :
    (monicLegendre k).eval y = ∏ n : Fin k, (y - legendreRoots k n) := by
  rw [monicLegendre_eq_prod_legendreRoots, Polynomial.eval_prod]
  simp

/-- The unique root of the degree-$1$ monic Legendre polynomial $P_1(y) = y$ is $0$. -/
theorem legendreRoots_one_zero : legendreRoots 1 0 = 0 := by
  have h := eval_monicLegendre_legendreRoots 1 0
  rw [monicLegendre_eq_const_mul_legendre, Polynomial.legendre_one] at h
  simpa using h

/-! ### Landau kernel polynomial $(1 - x^2)^k$ norms and Kalyabin's lower estimate -/

private lemma integral_one_sub_pow_mul_one_add_pow (a b : ℕ) :
    (∫ x in (-1 : ℝ)..1, (1 - x) ^ a * (1 + x) ^ b) =
      ((a.factorial : ℝ) * (b.factorial : ℝ) / ((a + b).factorial : ℝ)) *
        ((2 : ℝ) ^ (a + b + 1) / (((a + b : ℕ) : ℝ) + 1)) := by
  induction a generalizing b with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    have hderiv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (b + 1) / ((b : ℝ) + 1)) ((1 + x) ^ b) x := by
      intro x _
      have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
      refine (((((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).pow (b + 1)).div_const
        ((b : ℝ) + 1))).congr_deriv ?_
      simp only [zero_add, Nat.add_sub_cancel, id_eq]
      push_cast
      field_simp
    have hint : IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ b) volume (-1) 1 :=
      (by fun_prop : Continuous fun x : ℝ ↦ (1 + x) ^ b).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h1 : (1 + (1 : ℝ)) = 2 := by norm_num
    have hneg1 : (1 + (-1 : ℝ)) ^ (b + 1) = 0 := by norm_num
    have hdiv1 : (b.factorial : ℝ) / (b.factorial : ℝ) = 1 :=
      div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b))
    rw [h1, hneg1, zero_div, sub_zero, hdiv1, one_mul]
  | succ a ih =>
    let u : ℝ → ℝ := fun x ↦ (1 - x) ^ (a + 1)
    let u' : ℝ → ℝ := fun x ↦ -((a : ℝ) + 1) * (1 - x) ^ a
    let v : ℝ → ℝ := fun x ↦ (1 + x) ^ (b + 1) / ((b : ℝ) + 1)
    let v' : ℝ → ℝ := fun x ↦ (1 + x) ^ b
    have hu : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt u (u' x) x := by
      intro x _
      refine ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).pow (a + 1))).congr_deriv
        ?_
      dsimp [u']
      push_cast
      ring
    have hv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt v (v' x) x := by
      intro x _
      have hb : ((b : ℝ) + 1) ≠ 0 := by positivity
      refine (((((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id x)).pow (b + 1)).div_const
        ((b : ℝ) + 1))).congr_deriv ?_
      dsimp [v']
      push_cast
      field_simp
      ring
    have hu' : IntervalIntegrable u' volume (-1) 1 :=
      (by fun_prop : Continuous u').intervalIntegrable _ _
    have hv' : IntervalIntegrable v' volume (-1) 1 :=
      (by fun_prop : Continuous v').intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
    have hbdry : u 1 * v 1 - u (-1) * v (-1) = 0 := by
      simp [u, v]
    have hrhs : (fun x : ℝ ↦ u' x * v x) =
        fun x ↦ (-(((a : ℝ) + 1) / ((b : ℝ) + 1))) * ((1 - x) ^ a * (1 + x) ^ (b + 1)) := by
      ext x
      dsimp [u', v]
      ring
    change (∫ x in (-1 : ℝ)..1, u x * v' x) = _
    rw [hibp, hbdry, zero_sub, hrhs, intervalIntegral.integral_const_mul, ih (b + 1)]
    have hadd : a + (b + 1) = a + 1 + b := by omega
    rw [hadd]
    have ha_fac : ((a + 1).factorial : ℝ) = ((a : ℝ) + 1) * (a.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb_fac : ((b + 1).factorial : ℝ) = ((b : ℝ) + 1) * (b.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hb_ne : ((b : ℝ) + 1) ≠ 0 := by positivity
    have hab_ne : (((a + 1 + b).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hden_ne : (((a + 1 + b : ℕ) : ℝ) + 1) ≠ 0 := by positivity
    rw [ha_fac, hb_fac]
    field_simp

/-- Exact $L^1(-1, 1)$ norm of the Landau kernel polynomial $L_k(x) = (1 - x^2)^k$:
$\int_{-1}^1 |(1 - x^2)^k|\,\mathrm{d}x = \frac{(k!)^2}{(2k)!} \frac{2^{2k + 1}}{2k + 1}$. -/
theorem integral_abs_one_sub_sq_pow (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, |(1 - x ^ 2) ^ k|) =
      ((k.factorial : ℝ) ^ 2 / ((2 * k).factorial : ℝ)) *
        ((2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  have hcongr : Set.EqOn (fun x : ℝ ↦ |(1 - x ^ 2) ^ k|)
      (fun x : ℝ ↦ (1 - x) ^ k * (1 + x) ^ k) (Set.uIcc (-1 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [abs_of_nonneg (pow_nonneg hnn k), ← mul_pow]
    congr 1
    ring
  rw [intervalIntegral.integral_congr hcongr, integral_one_sub_pow_mul_one_add_pow k k]
  have h2k : k + k = 2 * k := by omega
  rw [h2k]
  push_cast
  ring

private lemma iteratedDeriv_eval_poly (m : ℕ) (p : Polynomial ℝ) :
    iteratedDeriv m (fun t : ℝ ↦ p.eval t) = fun x ↦ (Polynomial.derivative^[m] p).eval x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [(Polynomial.derivative^[m] p).hasDerivAt x |>.deriv, Function.iterate_succ_apply']

/-- Pointwise identity for the $k$-th derivative of $L_k(t) = (1 - t^2)^k$ in terms of
`monicLegendre k`:
$L_k^{(k)}(x) = (-1)^k \frac{(2k)!}{k!} P_k(x)$. -/
theorem iteratedDeriv_one_sub_sq_pow (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ k) x =
      (-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
        (monicLegendre k).eval x := by
  let p : Polynomial ℝ := (1 - Polynomial.X ^ 2) ^ k
  have hp_fun : (fun t : ℝ ↦ (1 - t ^ 2) ^ k) = fun t ↦ p.eval t := by
    ext t
    simp [p]
  have hp_eq : p = Polynomial.C ((-1 : ℝ) ^ k) * (Polynomial.X ^ 2 - 1) ^ k := by
    dsimp [p]
    rw [show (1 - Polynomial.X ^ 2 : Polynomial ℝ) =
        Polynomial.C (-1 : ℝ) * (Polynomial.X ^ 2 - 1) by
      rw [Polynomial.C_neg, Polynomial.C_1]; ring,
      mul_pow, ← Polynomial.C_pow]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2k_ne : ((2 * k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k))
  have hmon := congrArg (Polynomial.eval x) (monicLegendre_def k)
  simp only [Polynomial.eval_mul, Polynomial.eval_C] at hmon
  rw [hp_fun, congrFun (iteratedDeriv_eval_poly k p) x, hp_eq, iterate_derivative_C_mul,
    Polynomial.eval_mul, Polynomial.eval_C]
  have hderiv : (Polynomial.derivative^[k] ((Polynomial.X ^ 2 - 1) ^ k)).eval x =
      (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) * (monicLegendre k).eval x := by
    rw [hmon, ← mul_assoc, div_mul_div_cancel₀ hk_ne, div_self h2k_ne, one_mul]
  rw [hderiv, ← mul_assoc]

private lemma two_pow_two_mul_add_one_div_eq (k : ℕ) :
    (2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) =
      ((2 : ℝ) ^ k / Real.sqrt ((k : ℝ) + 1 / 2)) ^ 2 := by
  have hpos : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hsq : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hden : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hpow : (2 : ℝ) ^ (2 * k + 1) = 2 * ((2 : ℝ) ^ k) ^ 2 := by
    rw [pow_succ', ← pow_mul, mul_comm 2 k]
  rw [hpow, div_pow, Real.sq_sqrt hpos.le]
  field_simp

/-- Exact squared $L^2(-1, 1)$ norm of the $k$-th derivative of $L_k(t) = (1 - t^2)^k$:
$\int_{-1}^1 (L_k^{(k)}(x))^2\,\mathrm{d}x = (k!)^2 \frac{2^{2k + 1}}{2k + 1}$. -/
theorem integral_iteratedDeriv_one_sub_sq_pow_sq (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, (iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ k) x) ^ 2) =
      (k.factorial : ℝ) ^ 2 * ((2 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) := by
  have hfun : (fun x : ℝ ↦ (iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ k) x) ^ 2) =
      fun x ↦ (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
        ((monicLegendre k).eval x) ^ 2 := by
    ext x
    rw [iteratedDeriv_one_sub_sq_pow]
    have hsign : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    calc
      ((-1 : ℝ) ^ k * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) *
          (monicLegendre k).eval x) ^ 2
        = ((-1 : ℝ) ^ k) ^ 2 * (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
            ((monicLegendre k).eval x) ^ 2 := by ring
      _ = (((2 * k).factorial : ℝ) / (k.factorial : ℝ)) ^ 2 *
            ((monicLegendre k).eval x) ^ 2 := by rw [hsign, one_mul]
  rw [hfun, intervalIntegral.integral_const_mul, integral_monicLegendre_sq,
    sharpSobolevConst_apply, two_pow_two_mul_add_one_div_eq]
  have hfac : ((2 * k).factorial : ℝ) = (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k - 1)‼ : ℝ) := by
    exact_mod_cast factorial_two_mul_eq k
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos k).ne'
  have hsq : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hfac]
  field_simp

/-- The Landau kernel polynomial $L_k(x) = (1 - x^2)^k$ achieves the sharp norm ratio
$\|L_k\|_{L^1(-1, 1)} / \|L_k^{(k)}\|_{L^2(-1, 1)} = c_{k,2,1}$ for every $k \in \mathbb{N}$. -/
theorem landau_poly_norm_ratio (k : ℕ) :
    (∫ x in (-1 : ℝ)..1, |(1 - x ^ 2) ^ k|) /
      Real.sqrt (∫ x in (-1 : ℝ)..1, (iteratedDeriv k (fun t : ℝ ↦ (1 - t ^ 2) ^ k) x) ^ 2) =
      sharpSobolevConst k := by
  rw [integral_abs_one_sub_sq_pow, integral_iteratedDeriv_one_sub_sq_pow_sq,
    sharpSobolevConst_apply, two_pow_two_mul_add_one_div_eq, ← mul_pow,
    Real.sqrt_sq (by positivity)]
  have hfac : ((2 * k).factorial : ℝ) = (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k - 1)‼ : ℝ) := by
    exact_mod_cast factorial_two_mul_eq k
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos k).ne'
  have hsq : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hfac]
  field_simp

/-- Kalyabin's integral $\mathcal{L}(s) = \int_{-1}^1 (1 - x^2)^s\,\mathrm{d}x$. -/
noncomputable def kalyabinIntegral (s : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ s

theorem kalyabinIntegral_def :
    kalyabinIntegral = fun s ↦ ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ s := by rfl

@[simp]
theorem kalyabinIntegral_apply (s : ℝ) :
    kalyabinIntegral s = ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) ^ s := by rfl

/-- Kalyabin's lower estimate $\frac{\sqrt{k + 1/2}}{2^k k!} (\mathcal{L}(kq))^{1/q}$ for the
sharp embedding constant $c_{k,2,q}$ of $W^{k,2}_0(-1, 1) \hookrightarrow L^q(-1, 1)$. -/
noncomputable def kalyabinLowerBound (k : ℕ) (q : ℝ) : ℝ :=
  (Real.sqrt ((k : ℝ) + 1 / 2) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
    (kalyabinIntegral ((k : ℝ) * q)) ^ (1 / q)

theorem kalyabinLowerBound_def :
    kalyabinLowerBound = fun (k : ℕ) (q : ℝ) ↦
      (Real.sqrt ((k : ℝ) + 1 / 2) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        (kalyabinIntegral ((k : ℝ) * q)) ^ (1 / q) := by rfl

@[simp]
theorem kalyabinLowerBound_apply (k : ℕ) (q : ℝ) :
    kalyabinLowerBound k q =
      (Real.sqrt ((k : ℝ) + 1 / 2) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) *
        (kalyabinIntegral ((k : ℝ) * q)) ^ (1 / q) := by rfl

/-- At $q = 1$, Kalyabin's lower estimate equals `sharpSobolevConst k`. -/
theorem kalyabinLowerBound_one_eq_sharpSobolevConst (k : ℕ) :
    kalyabinLowerBound k 1 = sharpSobolevConst k := by
  rw [kalyabinLowerBound_apply, mul_one, div_one, Real.rpow_one, kalyabinIntegral_apply,
    sharpSobolevConst_apply]
  have hcongr : Set.EqOn (fun x : ℝ ↦ (1 - x ^ 2) ^ (k : ℝ))
      (fun x : ℝ ↦ |(1 - x ^ 2) ^ k|) (Set.uIcc (-1 : ℝ) 1) := by
    intro x hx
    dsimp only
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    have hnn : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    rw [Real.rpow_natCast, abs_of_nonneg (pow_nonneg hnn k)]
  rw [intervalIntegral.integral_congr hcongr, integral_abs_one_sub_sq_pow,
    two_pow_two_mul_add_one_div_eq]
  have hfac : ((2 * k).factorial : ℝ) = (2 : ℝ) ^ k * (k.factorial : ℝ) * ((2 * k - 1)‼ : ℝ) := by
    exact_mod_cast factorial_two_mul_eq k
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hdf : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (doubleFactorial_odd_pos k).ne'
  have hsq : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [hfac]
  field_simp

end Papers.arxiv_2411_10201
