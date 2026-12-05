module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   degenerate derangement polynomials", arXiv:2410.09394, https://arxiv.org/abs/2410.09394.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09394.TaylorDegLog
public import Mathlib.Combinatorics.Derangements.Finite

import PaperLib.Combinatorics.Derangements.Rencontre
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Classical, Degenerate, and Second-Kind Derangement Polynomials

Definitions, specialization identities, formal power-series EGFs, analyticity at $0$, and
convergent real `HasSum` expansions for:
- classical derangement polynomials `classicDerangementPoly`,
- degenerate derangement polynomials `degDerangementPoly` and numbers `degDerangementNum`,
- degenerate derangement polynomials of the second kind `degDerangementSecondPoly`.

## Main declarations

- `Papers.arxiv_2410_09394.classicDerangementPoly`,
  `Papers.arxiv_2410_09394.classicDerangementSeries_eq`,
  `Papers.arxiv_2410_09394.hasSum_classicDerangementPoly`,
  `Papers.arxiv_2410_09394.analyticAt_classicDerangementEGF`,
  `Papers.arxiv_2410_09394.taylorSeries_classicDerangementEGF`.
- `Papers.arxiv_2410_09394.degDerangementPoly`, `Papers.arxiv_2410_09394.degDerangementNum`,
  `Papers.arxiv_2410_09394.degDerangementSeries_eq`,
  `Papers.arxiv_2410_09394.hasSum_degDerangementPoly`,
  `Papers.arxiv_2410_09394.analyticAt_degDerangementEGF`,
  `Papers.arxiv_2410_09394.taylorSeries_degDerangementEGF`.
- `Papers.arxiv_2410_09394.degDerangementSecondPoly`,
  `Papers.arxiv_2410_09394.degDerangementSecondSeries_eq`,
  `Papers.arxiv_2410_09394.hasSum_degDerangementSecondPoly`,
  `Papers.arxiv_2410_09394.analyticAt_degDerangementSecondEGF`,
  `Papers.arxiv_2410_09394.taylorSeries_degDerangementSecondEGF`.

## Source correspondence

- `main.tex`:
  - Eq. `\eqref{5-1}`: `classicDerangementPoly`,
    `classicDerangementSeries_eq`, `hasSum_classicDerangementPoly`
  - Eq. `\eqref{6}`: `degDerangementPoly`, `degDerangementNum`,
    `degDerangementSeries_eq`, `hasSum_degDerangementPoly`
  - Eq. `\eqref{7}`: `degDerangementSecondPoly`,
    `degDerangementSecondSeries_eq`, `hasSum_degDerangementSecondPoly`

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_09394

open Filter Finset Topology
open scoped PowerSeries

/-! ### Classical, degenerate, and second-kind derangement polynomials -/

section DerangementPolynomials

variable {A : Type*} [CommRing A]

/-- Classical derangement polynomial
$d_n(x) = \sum_{k=0}^{n} \frac{n!}{k!} (x - 1)^k = \sum_{k=0}^{n} \binom{n}{k} (n - k)! (x - 1)^k$
over any commutative ring $A$. -/
def classicDerangementPoly (x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n - k).factorial : ℕ) : A) * (x - 1) ^ k

/-- Definitional formula for `classicDerangementPoly`. -/
theorem classicDerangementPoly_def (x : A) (n : ℕ) :
    classicDerangementPoly x n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k * (n - k).factorial : ℕ) : A) * (x - 1) ^ k :=
  (rfl)

@[simp]
theorem classicDerangementPoly_zero (x : A) : classicDerangementPoly x 0 = 1 := by
  simp [classicDerangementPoly_def]

/-- Linear evaluation $d_1(x) = x$. -/
theorem classicDerangementPoly_one (x : A) : classicDerangementPoly x 1 = x := by
  simp [classicDerangementPoly_def, Finset.sum_range_succ]

/-- Quadratic evaluation $d_2(x) = x^2 + 1$. -/
theorem classicDerangementPoly_two (x : A) : classicDerangementPoly x 2 = x ^ 2 + 1 := by
  simp [classicDerangementPoly_def, Finset.sum_range_succ]; ring

/-- Ring homomorphisms preserve `classicDerangementPoly`. -/
theorem RingHom.map_classicDerangementPoly {B : Type*} [CommRing B] (f : A →+* B)
    (x : A) (n : ℕ) :
    f (classicDerangementPoly x n) = classicDerangementPoly (f x) n := by
  simp [classicDerangementPoly_def]

/-- Specialization $d_n(0) = d_n$ recovers the classical derangement number `numDerangements n`. -/
theorem classicDerangementPoly_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    classicDerangementPoly (0 : R) n = (numDerangements n : R) := by
  have hq : classicDerangementPoly (0 : ℚ) n = (numDerangements n : ℚ) := by
    rw [classicDerangementPoly_def, Nat.numDerangements_eq_factorial_mul_altSum_of_charZero ℚ n,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hk_ne : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmul : (k.factorial : ℚ) * (n.choose k * (n - k).factorial : ℕ) = (n.factorial : ℚ) := by
      exact_mod_cast (by
        calc k.factorial * (n.choose k * (n - k).factorial)
            = n.choose k * k.factorial * (n - k).factorial := by ring
          _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn)
    rw [zero_sub]
    calc ((n.choose k * (n - k).factorial : ℕ) : ℚ) * (-1 : ℚ) ^ k
        = ((n.factorial : ℚ) / (k.factorial : ℚ)) * (-1 : ℚ) ^ k := by
            congr 1; field_simp [hk_ne]; linarith [hmul]
      _ = (n.factorial : ℚ) * ((-1 : ℚ) ^ k / (k.factorial : ℚ)) := by ring
  have hmap := congrArg (algebraMap ℚ R) hq
  rwa [RingHom.map_classicDerangementPoly, map_zero, map_natCast] at hmap

/-- Degenerate derangement polynomial
$d_{n, \lambda}(x) = \sum_{k=0}^{n} \binom{n}{k} (n - k)! (x - 1)_{k, \lambda}$. -/
def degDerangementPoly (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k * (n - k).factorial : ℕ) : A) * degenerateDescFactorial lam (x - 1) k

/-- Definitional formula for `degDerangementPoly`. -/
theorem degDerangementPoly_def (lam x : A) (n : ℕ) :
    degDerangementPoly lam x n =
      ∑ k ∈ Finset.range (n + 1),
        ((n.choose k * (n - k).factorial : ℕ) : A) * degenerateDescFactorial lam (x - 1) k :=
  (rfl)

/-- Degenerate derangement number $d_{n, \lambda} = d_{n, \lambda}(0)$. -/
def degDerangementNum (lam : A) (n : ℕ) : A :=
  degDerangementPoly lam 0 n

/-- Definitional formula for `degDerangementNum`. -/
theorem degDerangementNum_def (lam : A) (n : ℕ) :
    degDerangementNum lam n = degDerangementPoly lam 0 n := (rfl)

@[simp]
theorem degDerangementPoly_zero (lam x : A) : degDerangementPoly lam x 0 = 1 := by
  simp [degDerangementPoly_def]

@[simp]
theorem degDerangementNum_zero (lam : A) : degDerangementNum lam 0 = 1 := by
  simp [degDerangementNum_def]

@[simp]
theorem degDerangementPoly_zero_left (x : A) (n : ℕ) :
    degDerangementPoly (0 : A) x n = classicDerangementPoly x n := by
  simp [degDerangementPoly_def, classicDerangementPoly_def]

/-- Ring homomorphisms preserve `degDerangementPoly`. -/
theorem RingHom.map_degDerangementPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degDerangementPoly lam x n) = degDerangementPoly (f lam) (f x) n := by
  simp [degDerangementPoly_def, RingHom.map_degenerateDescFactorial]

/-- Ring homomorphisms preserve `degDerangementNum`. -/
theorem RingHom.map_degDerangementNum {B : Type*} [CommRing B] (f : A →+* B) (lam : A) (n : ℕ) :
    f (degDerangementNum lam n) = degDerangementNum (f lam) n := by
  simpa [degDerangementNum_def] using RingHom.map_degDerangementPoly f lam 0 n

/-- Degenerate derangement polynomial of the second kind
$D_{n, \lambda}(x) = \sum_{k=0}^{n} \binom{n}{k} (n - k)! (-1)_{k, \lambda} x^{n - k}$. -/
def degDerangementSecondPoly (lam x : A) (n : ℕ) : A :=
  ∑ k ∈ Finset.range (n + 1),
    ((n.choose k * (n - k).factorial : ℕ) : A) * degenerateDescFactorial lam (-1) k * x ^ (n - k)

/-- Definitional formula for `degDerangementSecondPoly`. -/
theorem degDerangementSecondPoly_def (lam x : A) (n : ℕ) :
    degDerangementSecondPoly lam x n = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k * (n - k).factorial : ℕ) : A) *
        degenerateDescFactorial lam (-1) k * x ^ (n - k) :=
  (rfl)

@[simp]
theorem degDerangementSecondPoly_zero (lam x : A) : degDerangementSecondPoly lam x 0 = 1 := by
  simp [degDerangementSecondPoly_def]

@[simp]
theorem degDerangementSecondPoly_one_right (lam : A) (n : ℕ) :
    degDerangementSecondPoly lam 1 n = degDerangementNum lam n := by
  simp [degDerangementSecondPoly_def, degDerangementNum_def, degDerangementPoly_def]

/-- Ring homomorphisms preserve `degDerangementSecondPoly`. -/
theorem RingHom.map_degDerangementSecondPoly {B : Type*} [CommRing B] (f : A →+* B)
    (lam x : A) (n : ℕ) :
    f (degDerangementSecondPoly lam x n) = degDerangementSecondPoly (f lam) (f x) n := by
  simp [degDerangementSecondPoly_def, RingHom.map_degenerateDescFactorial]

end DerangementPolynomials

/-! ### Formal and real exponential generating functions -/

section FormalAndRealEGFs

private lemma coeff_invOneSubPow_one_rescale_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (x : R) (f : R⟦X⟧) (a : ℕ → R) (ha : ∀ k : ℕ,
      PowerSeries.coeff k f = algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.rescale x (PowerSeries.invOneSubPow R 1).val * f) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) *
        ∑ k ∈ Finset.range (n + 1),
          ((n.choose k * (n - k).factorial : ℕ) : R) * a k * x ^ (n - k) := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦
    PowerSeries.coeff k (PowerSeries.rescale x (PowerSeries.invOneSubPow R 1).val) *
      PowerSeries.coeff (n - k) f) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : n + 1 - 1 - k = n - k := by omega
  have hsub2 : n - (n - k) = k := by omega
  rw [hsub, hsub2, PowerSeries.coeff_rescale,
    PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose (S := R) (d := 0), PowerSeries.coeff_mk,
    Nat.zero_add, Nat.choose_zero_right, Nat.cast_one, mul_one, ha k]
  have hq : algebraMap ℚ R (1 / (n.factorial : ℚ)) *
      ((n.choose k * (n - k).factorial : ℕ) : R) = algebraMap ℚ R (1 / (k.factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul]; congr 1
    have hkn_fac : k.factorial * (n.choose k * (n - k).factorial) = n.factorial := by
      calc k.factorial * (n.choose k * (n - k).factorial)
          = n.choose k * k.factorial * (n - k).factorial := by ring
        _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq_fac : ((n.choose k * (n - k).factorial : ℕ) : ℚ) * (k.factorial : ℚ) = n.factorial := by
      exact_mod_cast (mul_comm k.factorial _ ▸ hkn_fac)
    field_simp [hk0, hn0]; exact hq_fac
  calc x ^ (n - k) * (algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k)
      = algebraMap ℚ R (1 / (k.factorial : ℚ)) * a k * x ^ (n - k) := by ring
    _ = algebraMap ℚ R (1 / (n.factorial : ℚ)) *
          (((n.choose k * (n - k).factorial : ℕ) : R) * a k * x ^ (n - k)) := by rw [← hq]; ring

/-- Formal EGF for classical derangement polynomials:
$\sum_{n=0}^{\infty} d_n(x) \frac{X^n}{n!} = (1 - X)^{-1} e^{(x - 1) X}$. -/
theorem classicDerangementSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * classicDerangementPoly x n) =
      (PowerSeries.invOneSubPow R 1).val * PowerSeries.rescale (x - 1) (PowerSeries.exp R) := by
  ext n
  have hres1 : PowerSeries.rescale (1 : R) (PowerSeries.invOneSubPow R 1).val =
      (PowerSeries.invOneSubPow R 1).val := by simp
  rw [← hres1, coeff_invOneSubPow_one_rescale_mul (1 : R) _ (fun k ↦ (x - 1) ^ k) (fun k ↦ by
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    ring) n, PowerSeries.coeff_mk, classicDerangementPoly_def]
  simp only [one_pow, mul_one]

/-- Formal EGF for degenerate derangement polynomials:
$\sum_{n=0}^{\infty} d_{n, \lambda}(x) \frac{X^n}{n!} = (1 - X)^{-1} e_\lambda^{x - 1}(X)$. -/
theorem degDerangementSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * degDerangementPoly lam x n) =
      (PowerSeries.invOneSubPow R 1).val * PowerSeries.degExp lam (x - 1) := by
  ext n
  have hres1 : PowerSeries.rescale (1 : R) (PowerSeries.invOneSubPow R 1).val =
      (PowerSeries.invOneSubPow R 1).val := by simp
  rw [← hres1, coeff_invOneSubPow_one_rescale_mul (1 : R) _
    (fun k ↦ degenerateDescFactorial lam (x - 1) k) (fun k ↦ by
      rw [PowerSeries.coeff_degExp, Algebra.smul_def, one_div]) n,
    PowerSeries.coeff_mk, degDerangementPoly_def]
  simp only [one_pow, mul_one]

/-- Formal EGF for degenerate derangement polynomials of the second kind:
$\sum_{n=0}^{\infty} D_{n, \lambda}(x) \frac{X^n}{n!} = (1 - xX)^{-1} e_\lambda^{-1}(X)$. -/
theorem degDerangementSecondSeries_eq {R : Type*} [CommRing R] [Algebra ℚ R] (lam x : R) :
    PowerSeries.mk (fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * degDerangementSecondPoly lam x n) =
      PowerSeries.rescale x (PowerSeries.invOneSubPow R 1).val * PowerSeries.degExp lam (-1) := by
  ext n
  rw [coeff_invOneSubPow_one_rescale_mul x _ (fun k ↦ degenerateDescFactorial lam (-1) k)
    (fun k ↦ by rw [PowerSeries.coeff_degExp, Algebra.smul_def, one_div]) n,
    PowerSeries.coeff_mk, degDerangementSecondPoly_def]

private lemma degenerateDescFactorial_nonneg_of_nonpos {lam x : ℝ} (hlam : lam ≤ 0) (hx : 0 ≤ x)
    (k : ℕ) : 0 ≤ degenerateDescFactorial lam x k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ]
    exact mul_nonneg ih (by linarith [mul_nonneg (Nat.cast_nonneg k) (neg_nonneg.mpr hlam)])

private lemma abs_degenerateDescFactorial_le (lam x : ℝ) (k : ℕ) :
    |degenerateDescFactorial lam x k| ≤ degenerateDescFactorial (-|lam|) |x| k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ, abs_mul]
    refine mul_le_mul ih ?_ (abs_nonneg _)
      (degenerateDescFactorial_nonneg_of_nonpos (neg_nonpos.mpr (abs_nonneg lam)) (abs_nonneg x) k)
    calc |x - (k : ℝ) * lam| ≤ |x| + |-(k : ℝ) * lam| := by
            simpa [sub_eq_add_neg] using abs_add_le x (-(k : ℝ) * lam)
      _ = |x| - (k : ℝ) * (-|lam|) := by
            rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ))]; ring

private lemma summable_norm_degExp_terms (lam c t : ℝ) (ht : |lam * t| < 1) :
    Summable fun k : ℕ ↦ ‖degenerateDescFactorial lam c k * (t ^ k / (k.factorial : ℝ))‖ := by
  have hmu : |(-|lam|) * (|t|)| < 1 := by simpa [abs_mul] using ht
  have hs := (Real.hasSum_degenerateExp (lam := -|lam|) (x := |c|) (t := |t|) hmu).summable
  refine hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg k.factorial : 0 ≤ (k.factorial : ℝ))]
  exact mul_le_mul_of_nonneg_right (abs_degenerateDescFactorial_le lam c k) (by positivity)

private lemma hasSum_inv_one_sub_mul_degenerateExp {lam c x t : ℝ} (hxt : |x * t| < 1)
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.range (n + 1),
        ((n.choose k * (n - k).factorial : ℕ) : ℝ) * degenerateDescFactorial lam c k *
          x ^ (n - k)) * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * t)⁻¹ * Real.degenerateExp lam c t) := by
  have hgeom := hasSum_geometric_of_abs_lt_one hxt
  have hexp := Real.hasSum_degenerateExp (lam := lam) (x := c) ht
  have hs_geom : Summable fun m : ℕ ↦ ‖(x * t) ^ m‖ := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_lt_one (abs_nonneg _) hxt
  have hs_exp := summable_norm_degExp_terms lam c t ht
  have hprod := hasSum_sum_range_mul_of_summable_norm hs_exp hs_geom
  rw [hexp.tsum_eq, hgeom.tsum_eq, mul_comm (Real.degenerateExp lam c t)] at hprod
  refine hprod.congr_fun fun n ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hkn_fac : ((n.choose k * (n - k).factorial : ℕ) : ℝ) * (k.factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (by
      calc n.choose k * (n - k).factorial * k.factorial
          = n.choose k * k.factorial * (n - k).factorial := by ring
        _ = n.factorial := Nat.choose_mul_factorial_mul_factorial hkn)
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hch_ne : ((n.choose k * (n - k).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.choose_pos hkn).ne' (Nat.factorial_ne_zero _))
  have hpow : t ^ k * t ^ (n - k) = t ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [mul_pow, ← hpow, ← hkn_fac]
  field_simp [hk0, hn0, hch_ne]

/-- Convergent real EGF for degenerate derangement polynomials of the second kind:
for $|xt| < 1$ and $|\lambda t| < 1$,
$\sum_{n=0}^{\infty} D_{n, \lambda}(x) \frac{t^n}{n!} = (1 - xt)^{-1} e_\lambda^{-1}(t)$. -/
theorem hasSum_degDerangementSecondPoly (lam x : ℝ) {t : ℝ} (hxt : |x * t| < 1)
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degDerangementSecondPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - x * t)⁻¹ * Real.degenerateExp lam (-1) t) := by
  simpa only [degDerangementSecondPoly_def] using
    hasSum_inv_one_sub_mul_degenerateExp (c := -1) hxt ht

/-- Convergent real EGF for degenerate derangement polynomials:
for $|t| < 1$ and $|\lambda t| < 1$,
$\sum_{n=0}^{\infty} d_{n, \lambda}(x) \frac{t^n}{n!} = (1 - t)^{-1} e_\lambda^{x - 1}(t)$. -/
theorem hasSum_degDerangementPoly (lam x : ℝ) {t : ℝ} (ht1 : |t| < 1) (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degDerangementPoly lam x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - t)⁻¹ * Real.degenerateExp lam (x - 1) t) := by
  have h1t : |(1 : ℝ) * t| < 1 := by simpa using ht1
  simpa only [degDerangementPoly_def, one_pow, mul_one, one_mul] using
    hasSum_inv_one_sub_mul_degenerateExp (c := x - 1) h1t ht

/-- Convergent real EGF for classical derangement polynomials:
for $|t| < 1$, $\sum_{n=0}^{\infty} d_n(x) \frac{t^n}{n!} = (1 - t)^{-1} e^{(x - 1)t}$. -/
theorem hasSum_classicDerangementPoly (x : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ classicDerangementPoly x n * (t ^ n / (n.factorial : ℝ)))
      ((1 - t)⁻¹ * Real.exp ((x - 1) * t)) := by
  simpa using hasSum_degDerangementPoly 0 x ht (by norm_num)

private lemma analyticAt_inv_one_sub_mul_degenerateExp (lam c x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.degenerateExp lam c t) 0 := by
  have hpos : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), 0 < 1 + lam * t := by
    have hc : Continuous (fun t : ℝ ↦ (1 : ℝ) + lam * t) := by fun_prop
    exact (hc.tendsto 0).eventually (Ioi_mem_nhds (by norm_num : (1 : ℝ) + lam * 0 ∈ Set.Ioi 0))
  have hev : (fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.degenerateExp lam c t) =ᶠ[𝓝 0]
      fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.exp (degLogParam lam t * c) := by
    filter_upwards [hpos] with t ht
    rw [degenerateExp_eq_exp_degLogParam c t ht]
  refine AnalyticAt.congr ?_ hev.symm
  exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by norm_num)).mul
    (((analyticAt_degLogParam lam).mul analyticAt_const).rexp')

/-- Analyticity of the classical derangement EGF $t \mapsto (1 - t)^{-1} e^{(x - 1)t}$ at $0$. -/
theorem analyticAt_classicDerangementEGF (x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - t)⁻¹ * Real.exp ((x - 1) * t)) 0 :=
  ((analyticAt_const.sub analyticAt_id).inv (by norm_num)).mul
    ((analyticAt_const.mul analyticAt_id).rexp')

/-- Taylor series at $0$ of the classical derangement EGF. -/
theorem taylorSeries_classicDerangementEGF (x : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ (1 - t)⁻¹ * Real.exp ((x - 1) * t)) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * classicDerangementPoly x n := by
  have hp := hasFPowerSeriesAt_of_hasSum_ev (r := 1) zero_lt_one
    fun t ht ↦ hasSum_classicDerangementPoly x ht
  ext n; rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  ring

/-- Analyticity of the degenerate derangement EGF $t \mapsto (1 - t)^{-1} e_\lambda^{x - 1}(t)$
at $0$. -/
theorem analyticAt_degDerangementEGF (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - t)⁻¹ * Real.degenerateExp lam (x - 1) t) 0 := by
  simpa using analyticAt_inv_one_sub_mul_degenerateExp lam (x - 1) 1

/-- Taylor series at $0$ of the degenerate derangement EGF. -/
theorem taylorSeries_degDerangementEGF (lam x : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ (1 - t)⁻¹ * Real.degenerateExp lam (x - 1) t) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * degDerangementPoly lam x n := by
  let r : ℝ := if lam = 0 then 1 else min 1 (|lam|⁻¹)
  have hr : 0 < r := by by_cases h : lam = 0 <;> simp [r, h]
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ (1 - t)⁻¹ * Real.degenerateExp lam (x - 1) t)
      (FormalMultilinearSeries.ofScalars ℝ
        fun n : ℕ ↦ degDerangementPoly lam x n / (n.factorial : ℝ)) 0 := by
    refine hasFPowerSeriesAt_of_hasSum_ev hr fun t ht ↦ ?_
    have ht1 : |t| < 1 := lt_of_lt_of_le ht (by by_cases h : lam = 0 <;> simp [r, h])
    have hlamt : |lam * t| < 1 := by
      by_cases h : lam = 0
      · simp [h]
      · have ht2 : |t| < |lam|⁻¹ := lt_of_lt_of_le ht (by simp [r, h])
        rw [abs_mul]
        exact (mul_lt_mul_of_pos_left ht2 (abs_pos.mpr h)).trans_eq
          (mul_inv_cancel₀ (abs_ne_zero.mpr h))
    exact hasSum_degDerangementPoly lam x ht1 hlamt
  ext n; rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  ring

/-- Analyticity of the second-kind degenerate derangement EGF
$t \mapsto (1 - xt)^{-1} e_\lambda^{-1}(t)$ at $0$. -/
theorem analyticAt_degDerangementSecondEGF (lam x : ℝ) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.degenerateExp lam (-1) t) 0 :=
  analyticAt_inv_one_sub_mul_degenerateExp lam (-1) x

/-- Taylor series at $0$ of the second-kind degenerate derangement EGF. -/
theorem taylorSeries_degDerangementSecondEGF (lam x : ℝ) :
    TauCeti.taylorSeries (fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.degenerateExp lam (-1) t) 0 =
      PowerSeries.mk fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * degDerangementSecondPoly lam x n := by
  let r : ℝ := min (if x = 0 then 1 else |x|⁻¹) (if lam = 0 then 1 else |lam|⁻¹)
  have hr : 0 < r := by
    dsimp [r]; rw [lt_min_iff]; constructor <;> [by_cases hx : x = 0; by_cases hlam : lam = 0] <;>
      simp [*]
  have hp : HasFPowerSeriesAt (fun t : ℝ ↦ (1 - x * t)⁻¹ * Real.degenerateExp lam (-1) t)
      (FormalMultilinearSeries.ofScalars ℝ
        fun n : ℕ ↦ degDerangementSecondPoly lam x n / (n.factorial : ℝ)) 0 := by
    refine hasFPowerSeriesAt_of_hasSum_ev hr fun t ht ↦ ?_
    have hxt : |x * t| < 1 := by
      by_cases hx : x = 0
      · simp [hx]
      · have ht1 : |t| < |x|⁻¹ := lt_of_lt_of_le ht (by simp [r, hx])
        rw [abs_mul]
        exact (mul_lt_mul_of_pos_left ht1 (abs_pos.mpr hx)).trans_eq
          (mul_inv_cancel₀ (abs_ne_zero.mpr hx))
    have hlamt : |lam * t| < 1 := by
      by_cases hlam : lam = 0
      · simp [hlam]
      · have ht2 : |t| < |lam|⁻¹ := lt_of_lt_of_le ht (by simp [r, hlam])
        rw [abs_mul]
        exact (mul_lt_mul_of_pos_left ht2 (abs_pos.mpr hlam)).trans_eq
          (mul_inv_cancel₀ (abs_ne_zero.mpr hlam))
    exact hasSum_degDerangementSecondPoly lam x hxt hlamt
  ext n; rw [hp.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars, PowerSeries.coeff_mk]
  ring

end FormalAndRealEGFs

end Papers.arxiv_2410_09394
