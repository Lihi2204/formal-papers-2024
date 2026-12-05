module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ende Pan, Ce Xu, "Mneimneh-type Binomial
   Sums of Multiple Harmonic-type Sums", arXiv:2403.17952, https://arxiv.org/abs/2403.17952.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.Bisnomial.PolynomialConvention
public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.MultipleZeta.MultipleHarmonic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2403_17952.Defs

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Exponential Bell Polynomials and Harmonic Bell Numbers (Section 2.2)

This module formalizes Section 2.2 of Ende Pan and Ce Xu, *Mneimneh-type Binomial Sums of
Multiple Harmonic-type Sums* (`arXiv:2403.17952`):

- `Papers.arxiv_2403_17952.expPartialBellPoly` ($B_{n, k}$) with its formal exponential
  generating series identity and bridge to `Combinatorics.expBellPoly`;
- `Papers.arxiv_2403_17952.completeBellPoly` ($Y_n$) with its triangular recurrence, low-degree
  evaluations $Y_0, \dots, Y_4$, and partition identity $Y_n = \sum_{k=0}^n B_{n, k}$;
- `Papers.arxiv_2403_17952.bellHarmonic` ($Y_k(n)$) with explicit harmonic formulas
  $Y_1(n), \dots, Y_5(n)$ and the identity $\zeta_n^\star(\{1\}_m) = Y_m(n) / m!$.

## Main declarations

- `Papers.arxiv_2403_17952.expPartialBellPoly`
- `Papers.arxiv_2403_17952.coeff_inv_factorial_mul_egf_pow`
- `Papers.arxiv_2403_17952.completeBellPoly`
- `Papers.arxiv_2403_17952.completeBellPoly_eq_sum_expPartialBellPoly`
- `Papers.arxiv_2403_17952.bellHarmonic`
- `Papers.arxiv_2403_17952.unsignedHarmonicStar_replicate_one_eq_bellHarmonic_div_factorial`

## Source correspondence

- Section 2.2: `expPartialBellPoly`,
  `coeff_inv_factorial_mul_egf_pow`, `completeBellPoly`,
  `completeBellPoly_eq_sum_expPartialBellPoly`, `completeBellPoly_zero`..`completeBellPoly_four`,
  `bellHarmonic`, `bellHarmonic_one`..`bellHarmonic_five`,
  `unsignedHarmonicStar_replicate_one_eq_bellHarmonic_div_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_17952

open Finset PaperLib

section BellPoly

/-- Exponential partial Bell polynomial
$B_{n, k}(x_1, \dots, x_n) = \frac{n!}{k!} \widehat{B}_{n, k}(x_1 / 1!, \dots, x_n / n!)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
def expPartialBellPoly {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (x : ℕ → R) : R :=
  algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
    ordBellPoly n k (fun l ↦ algebraMap ℚ R ((l.factorial : ℚ)⁻¹) * x l)

/-- Definitional unfolding of `expPartialBellPoly`. -/
theorem expPartialBellPoly_def {R : Type*} [CommRing R] [Algebra ℚ R] (n k : ℕ) (x : ℕ → R) :
    expPartialBellPoly n k x =
      algebraMap ℚ R ((n.factorial : ℚ) / (k.factorial : ℚ)) *
        ordBellPoly n k (fun l ↦ algebraMap ℚ R ((l.factorial : ℚ)⁻¹) * x l) :=
  rfl

/-- Bridge identifying `expPartialBellPoly` over $\mathbb{Q}$ with `Combinatorics.expBellPoly`. -/
theorem expPartialBellPoly_rat_eq (n k : ℕ) (x : ℕ → ℚ) :
    expPartialBellPoly n k x = Combinatorics.expBellPoly n k x := by
  simp only [expPartialBellPoly_def, Combinatorics.expBellPoly_def, Algebra.algebraMap_self,
    RingHom.id_apply, div_eq_inv_mul]

/-- Base value $B_{0, 0}(x) = 1$. -/
@[simp, grind =]
theorem expPartialBellPoly_zero_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x : ℕ → R) :
    expPartialBellPoly 0 0 x = 1 := by
  simp [expPartialBellPoly_def]

/-- Vanishing above the diagonal: $B_{n, k}(x) = 0$ for $n < k$. -/
theorem expPartialBellPoly_eq_zero_of_lt {R : Type*} [CommRing R] [Algebra ℚ R]
    {n k : ℕ} (h : n < k) (x : ℕ → R) :
    expPartialBellPoly n k x = 0 := by
  simp [expPartialBellPoly_def, ordBellPoly_eq_zero_of_lt h]

/-- Formal exponential generating series characterization of `expPartialBellPoly`:
$[t^n] \frac{1}{k!} \left(\sum_{m=1}^\infty x_m \frac{t^m}{m!}\right)^k =
\frac{B_{n, k}(x)}{n!}$ (vanishing for $n < k$). -/
theorem coeff_inv_factorial_mul_egf_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (n k : ℕ) (x : ℕ → R) :
    PowerSeries.coeff n
        (PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) *
          (PowerSeries.mk fun m ↦
            if m = 0 then 0 else algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m) ^ k) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * expPartialBellPoly n k x := by
  let f : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  change PowerSeries.coeff n (PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * f ^ k) = _
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0,
    expPartialBellPoly_def,
    show ordBellPoly n k (fun l ↦ PowerSeries.coeff l f) =
      ordBellPoly n k (fun l ↦ algebraMap ℚ R ((l.factorial : ℚ)⁻¹) * x l) from
      ordBellPoly_congr fun l hl1 _ ↦ by simp [f, show l ≠ 0 by omega]]
  rw [← mul_assoc, ← map_mul, show ((n.factorial : ℚ)⁻¹ * ((n.factorial : ℚ) /
      (k.factorial : ℚ))) = (k.factorial : ℚ)⁻¹ by
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hn]]

/-- Exponential complete Bell polynomial $Y_n(x_1, \dots, x_n)$, defined recursively by
$Y_0 = 1$ and $Y_n(x_1, \dots, x_n) = \sum_{j=0}^{n-1} \binom{n-1}{j} x_{n-j} Y_j(x_1, \dots, x_j)$
over any commutative semiring $R$. -/
def completeBellPoly {R : Type*} [CommSemiring R] : ℕ → (ℕ → R) → R
  | 0, _ => 1
  | n + 1, x =>
    ∑ j : Fin (n + 1), (n.choose j.1 : R) * x (n + 1 - j.1) * completeBellPoly j.1 x
termination_by n _ => n
decreasing_by exact j.2

/-- Base value $Y_0(x) = 1$. -/
@[simp, grind =]
theorem completeBellPoly_zero {R : Type*} [CommSemiring R] (x : ℕ → R) :
    completeBellPoly 0 x = 1 := by
  rw [completeBellPoly]

/-- Step recurrence $Y_{n+1}(x) = \sum_{j=0}^n \binom{n}{j} x_{n+1-j} Y_j(x)$. -/
theorem completeBellPoly_succ {R : Type*} [CommSemiring R] (n : ℕ) (x : ℕ → R) :
    completeBellPoly (n + 1) x =
      ∑ j ∈ range (n + 1), (n.choose j : R) * x (n + 1 - j) * completeBellPoly j x := by
  rw [completeBellPoly,
    Fin.sum_univ_eq_sum_range (fun j ↦ (n.choose j : R) * x (n + 1 - j) * completeBellPoly j x)]

/-- Congruence of `completeBellPoly`: $Y_n(x)$ depends only on $x_1, \dots, x_n$. -/
theorem completeBellPoly_congr {R : Type*} [CommSemiring R] {n : ℕ} {x y : ℕ → R}
    (h : ∀ m, 1 ≤ m → m ≤ n → x m = y m) :
    completeBellPoly n x = completeBellPoly n y := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [completeBellPoly_succ, completeBellPoly_succ]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjn : j < n + 1 := mem_range.mp hj
      rw [h (n + 1 - j) (by omega) (by omega),
        ih j hjn (fun m hm1 hm2 ↦ h m hm1 (by omega))]

/-- Explicit evaluation $Y_1(x_1) = x_1$. -/
theorem completeBellPoly_one {R : Type*} [CommSemiring R] (x : ℕ → R) :
    completeBellPoly 1 x = x 1 := by
  simp [completeBellPoly_succ]

/-- Explicit evaluation $Y_2(x_1, x_2) = x_1^2 + x_2$. -/
theorem completeBellPoly_two {R : Type*} [CommSemiring R] (x : ℕ → R) :
    completeBellPoly 2 x = x 1 ^ 2 + x 2 := by
  rw [completeBellPoly_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  simp [completeBellPoly_one]
  ring

/-- Explicit evaluation $Y_3(x_1, x_2, x_3) = x_1^3 + 3 x_1 x_2 + x_3$. -/
theorem completeBellPoly_three {R : Type*} [CommSemiring R] (x : ℕ → R) :
    completeBellPoly 3 x = x 1 ^ 3 + 3 * x 1 * x 2 + x 3 := by
  rw [completeBellPoly_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_zero]
  simp [completeBellPoly_one, completeBellPoly_two]
  ring

/-- Explicit evaluation
$Y_4(x_1, x_2, x_3, x_4) = x_1^4 + 6 x_1^2 x_2 + 4 x_1 x_3 + 3 x_2^2 + x_4$. -/
theorem completeBellPoly_four {R : Type*} [CommSemiring R] (x : ℕ → R) :
    completeBellPoly 4 x =
      x 1 ^ 4 + 6 * x 1 ^ 2 * x 2 + 4 * x 1 * x 3 + 3 * x 2 ^ 2 + x 4 := by
  rw [completeBellPoly_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_zero]
  simp [completeBellPoly_one, completeBellPoly_two, completeBellPoly_three,
    show Nat.choose 3 1 = 3 by decide]
  ring

/-- Identity connecting exponential complete and partial Bell polynomials:
$Y_n(x_1, \dots, x_n) = \sum_{k=0}^n B_{n, k}(x_1, \dots, x_n)$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem completeBellPoly_eq_sum_expPartialBellPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    (n : ℕ) (x : ℕ → R) :
    completeBellPoly n x = ∑ k ∈ range (n + 1), expPartialBellPoly n k x := by
  let f : PowerSeries R :=
    PowerSeries.mk fun m ↦ if m = 0 then 0 else algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * x m
  have hf0 : PowerSeries.constantCoeff f = 0 := by simp [f]
  have hf_subst : PowerSeries.HasSubst f := PowerSeries.HasSubst.of_constantCoeff_zero' hf0
  let E : PowerSeries R := (PowerSeries.exp R).subst f
  have hE_coeff : ∀ m : ℕ, (m.factorial : R) * PowerSeries.coeff m E =
      ∑ k ∈ range (m + 1), expPartialBellPoly m k x := fun m ↦ by
    dsimp only [E]
    rw [PowerSeries.coeff_subst' hf_subst]
    have hfin : (finsum fun d ↦
        PowerSeries.coeff d (PowerSeries.exp R) • PowerSeries.coeff m (f ^ d)) =
        ∑ k ∈ range (m + 1),
          PowerSeries.coeff k (PowerSeries.exp R) • PowerSeries.coeff m (f ^ k) := by
      rw [finsum_eq_sum_of_support_subset _ (s := range (m + 1))]
      intro d hd
      rw [Function.mem_support] at hd
      rw [Finset.mem_coe, mem_range]
      by_contra hlt
      have hmd : m < d := by omega
      apply hd
      rw [PowerSeries.coeff_pow_of_constantCoeff_eq_zero hf0, ordBellPoly_eq_zero_of_lt hmd,
        smul_zero]
    rw [hfin, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [PowerSeries.coeff_exp, Algebra.smul_def, ← PowerSeries.coeff_C_mul,
      Algebra.algebraMap_self, RingHom.id_apply, ← inv_eq_one_div]
    have hcoeff := coeff_inv_factorial_mul_egf_pow m k x
    change (m.factorial : R) * PowerSeries.coeff m
        (PowerSeries.C (algebraMap ℚ R ((k.factorial : ℚ)⁻¹)) * f ^ k) =
      expPartialBellPoly m k x
    rw [hcoeff, ← mul_assoc, show (m.factorial : R) = algebraMap ℚ R (m.factorial : ℚ) by simp,
      ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), map_one,
      one_mul]
  have hE_deriv : PowerSeries.derivative E = E * PowerSeries.derivative f := by
    dsimp only [E]
    rw [PowerSeries.derivative_subst hf_subst, PowerSeries.derivative_exp]
  have hE_rec : ∀ m : ℕ, (m.factorial : R) * PowerSeries.coeff m E = completeBellPoly m x := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero =>
        simp only [Nat.factorial_zero, Nat.cast_one, one_mul,
          PowerSeries.coeff_zero_eq_constantCoeff, completeBellPoly_zero]
        dsimp only [E]
        rw [PowerSeries.constantCoeff_eq, PowerSeries.constantCoeff_subst_of_constantCoeff_zero
          (by simpa [PowerSeries.constantCoeff_eq] using hf0), PowerSeries.constantCoeff_exp,
          map_one]
      | succ m =>
        have hcoeff := congrArg (PowerSeries.coeff m) hE_deriv
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
        have hm_fac :
            ((m + 1).factorial : R) * PowerSeries.coeff (m + 1) E =
              (m.factorial : R) * (PowerSeries.coeff (m + 1) E * ((m : R) + 1)) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [hm_fac, hcoeff, mul_sum, completeBellPoly_succ]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m + 1 := mem_range.mp hj
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
        have hne : m - j + 1 ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        have hm_sub : m - j + 1 = m + 1 - j := by omega
        have hchoose := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
        have hmul_fac :
            (m.factorial : R) =
              (m.choose j : R) * (j.factorial : R) * ((m - j).factorial : R) := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, hchoose]
        have hinv_cancel :
            ((m - j).factorial : R) * algebraMap ℚ R (((m + 1 - j).factorial : ℚ)⁻¹) *
                (((m - j : ℕ) : R) + 1) = 1 := by
          have hq : (((m - j).factorial : ℚ) * (((m + 1 - j).factorial : ℚ)⁻¹) *
              (((m - j : ℕ) : ℚ) + 1)) = 1 := by
            rw [← Nat.cast_add_one (m - j), show (m - j) + 1 = m + 1 - j by omega,
              mul_right_comm, ← Nat.cast_mul,
              show (m - j).factorial * (m + 1 - j) = (m + 1 - j).factorial by
                rw [← hm_sub, mul_comm, Nat.factorial_succ],
              mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1 - j)))]
          have hl : ((m - j).factorial : R) = algebraMap ℚ R ((m - j).factorial : ℚ) := by simp
          have hr : (((m - j : ℕ) : R) + 1) = algebraMap ℚ R (((m - j : ℕ) : ℚ) + 1) := by simp
          rw [hl, hr, ← map_mul, ← map_mul, hq, map_one]
        rw [hm_sub]
        calc
          (m.factorial : R) *
              (PowerSeries.coeff j E *
                (algebraMap ℚ R (((m + 1 - j).factorial : ℚ)⁻¹) * x (m + 1 - j) *
                  (((m - j : ℕ) : R) + 1)))
              = (m.choose j : R) * x (m + 1 - j) * ((j.factorial : R) * PowerSeries.coeff j E) *
                  (((m - j).factorial : R) * algebraMap ℚ R (((m + 1 - j).factorial : ℚ)⁻¹) *
                    (((m - j : ℕ) : R) + 1)) := by
                rw [hmul_fac]; ring
          _ = (m.choose j : R) * x (m + 1 - j) * ((j.factorial : R) * PowerSeries.coeff j E) := by
                rw [hinv_cancel, mul_one]
          _ = (m.choose j : R) * x (m + 1 - j) * completeBellPoly j x := by rw [ih j hjm]
  rw [← hE_rec n, hE_coeff n]

/-- The harmonic Bell number
$Y_k(n) := Y_k\bigl(H_n, 1! H_n^{(2)}, 2! H_n^{(3)}, \dots, (k-1)! H_n^{(k)}\bigr)$. -/
noncomputable def bellHarmonic (k n : ℕ) : ℝ :=
  completeBellPoly k (fun r ↦ ((r - 1).factorial : ℝ) * Harmonic.genHarmonic n (r : ℝ))

/-- Definitional unfolding of `bellHarmonic`. -/
theorem bellHarmonic_def (k n : ℕ) :
    bellHarmonic k n =
      completeBellPoly k (fun r ↦ ((r - 1).factorial : ℝ) * Harmonic.genHarmonic n (r : ℝ)) :=
  rfl

/-- Base value $Y_0(n) = 1$. -/
@[simp, grind =]
theorem bellHarmonic_zero (n : ℕ) : bellHarmonic 0 n = 1 := by
  rw [bellHarmonic_def, completeBellPoly_zero]

/-- Vanishing at $n = 0$ for positive order: $Y_k(0) = 0$ whenever $1 \le k$. -/
@[simp, grind =]
theorem bellHarmonic_zero_right {k : ℕ} (hk : 1 ≤ k) : bellHarmonic k 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [bellHarmonic_def, completeBellPoly_succ]
  exact sum_eq_zero fun j _ ↦ by simp [Harmonic.genHarmonic_zero_left]

/-- Explicit formula $Y_1(n) = H_n$. -/
theorem bellHarmonic_one (n : ℕ) : bellHarmonic 1 n = (harmonic n : ℝ) := by
  simp [bellHarmonic_def, completeBellPoly_one]

/-- Explicit formula $Y_2(n) = H_n^2 + H_n^{(2)}$. -/
theorem bellHarmonic_two (n : ℕ) :
    bellHarmonic 2 n = (harmonic n : ℝ) ^ 2 + Harmonic.genHarmonic n 2 := by
  simp [bellHarmonic_def, completeBellPoly_two]

/-- Explicit formula $Y_3(n) = H_n^3 + 3 H_n H_n^{(2)} + 2 H_n^{(3)}$. -/
theorem bellHarmonic_three (n : ℕ) :
    bellHarmonic 3 n =
      (harmonic n : ℝ) ^ 3 + 3 * (harmonic n : ℝ) * Harmonic.genHarmonic n 2 +
        2 * Harmonic.genHarmonic n 3 := by
  simp only [bellHarmonic_def, completeBellPoly_three, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, Nat.cast_ofNat, Harmonic.genHarmonic_one, one_mul]
  norm_num

/-- Explicit formula
$Y_4(n) = H_n^4 + 8 H_n H_n^{(3)} + 6 H_n^2 H_n^{(2)} + 3 (H_n^{(2)})^2 + 6 H_n^{(4)}$. -/
theorem bellHarmonic_four (n : ℕ) :
    bellHarmonic 4 n =
      (harmonic n : ℝ) ^ 4 + 8 * (harmonic n : ℝ) * Harmonic.genHarmonic n 3 +
        6 * (harmonic n : ℝ) ^ 2 * Harmonic.genHarmonic n 2 +
        3 * Harmonic.genHarmonic n 2 ^ 2 + 6 * Harmonic.genHarmonic n 4 := by
  simp only [bellHarmonic_def, completeBellPoly_four, Nat.sub_self, Nat.factorial_zero,
    Nat.cast_one, Nat.cast_ofNat, Harmonic.genHarmonic_one, one_mul]
  norm_num
  ring

/-- Explicit formula
$Y_5(n) = H_n^5 + 10 H_n^3 H_n^{(2)} + 20 H_n^2 H_n^{(3)} + 15 H_n (H_n^{(2)})^2 +
  30 H_n H_n^{(4)} + 20 H_n^{(2)} H_n^{(3)} + 24 H_n^{(5)}$. -/
theorem bellHarmonic_five (n : ℕ) :
    bellHarmonic 5 n =
      (harmonic n : ℝ) ^ 5 + 10 * (harmonic n : ℝ) ^ 3 * Harmonic.genHarmonic n 2 +
        20 * (harmonic n : ℝ) ^ 2 * Harmonic.genHarmonic n 3 +
        15 * (harmonic n : ℝ) * Harmonic.genHarmonic n 2 ^ 2 +
        30 * (harmonic n : ℝ) * Harmonic.genHarmonic n 4 +
        20 * Harmonic.genHarmonic n 2 * Harmonic.genHarmonic n 3 +
        24 * Harmonic.genHarmonic n 5 := by
  rw [bellHarmonic_def, completeBellPoly_succ, sum_range_succ, sum_range_succ, sum_range_succ,
    sum_range_succ, sum_range_succ, sum_range_zero]
  simp only [zero_add, Nat.sub_zero, Nat.reduceAdd, Nat.reduceSub, Nat.choose_zero_right,
    Nat.choose_self, Nat.choose_one_right, show Nat.choose 4 2 = 6 by decide,
    show Nat.choose 4 3 = 4 by decide, completeBellPoly_zero, completeBellPoly_one,
    completeBellPoly_two, completeBellPoly_three, completeBellPoly_four, Nat.factorial,
    Nat.cast_one, Nat.cast_ofNat, Nat.cast_mul, Harmonic.genHarmonic_one]
  ring

private noncomputable def geoPowerSeries (c : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ c ^ k

private lemma one_sub_C_mul_X_mul_geoPowerSeries (c : ℝ) :
    (1 - PowerSeries.C c * PowerSeries.X) * geoPowerSeries c = 1 := by
  ext k
  cases k with
  | zero => simp [geoPowerSeries]
  | succ k =>
    rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
    simp [geoPowerSeries, pow_succ']

private lemma derivative_geoPowerSeries (c : ℝ) :
    PowerSeries.derivative (geoPowerSeries c) =
      (PowerSeries.C c * geoPowerSeries c) * geoPowerSeries c := by
  have h0 : PowerSeries.derivative ((1 - PowerSeries.C c * PowerSeries.X) * geoPowerSeries c) =
      0 := by
    rw [one_sub_C_mul_X_mul_geoPowerSeries, PowerSeries.derivative_one]
  rw [Derivation.leibniz, map_sub, PowerSeries.derivative_one, zero_sub, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_zero, add_zero] at h0
  simp only [smul_eq_mul, mul_one] at h0
  have h1 : (1 - PowerSeries.C c * PowerSeries.X) * PowerSeries.derivative (geoPowerSeries c) =
      PowerSeries.C c * geoPowerSeries c := by
    linear_combination h0
  have h2 := congrArg (geoPowerSeries c * ·) h1
  rw [← mul_assoc, mul_comm (geoPowerSeries c) (1 - PowerSeries.C c * PowerSeries.X),
    one_sub_C_mul_X_mul_geoPowerSeries, one_mul] at h2
  rw [h2, mul_comm (geoPowerSeries c) (PowerSeries.C c * geoPowerSeries c)]

private noncomputable def mhssGenSeries (n : ℕ) : PowerSeries ℝ :=
  ∏ j ∈ Icc 1 n, geoPowerSeries ((j : ℝ)⁻¹)

private lemma coeff_mhssGenSeries (n m : ℕ) :
    PowerSeries.coeff m (mhssGenSeries n) =
      MultipleZeta.unsignedHarmonicStar n (List.replicate m 1) := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp [mhssGenSeries]
    | succ m =>
      simp only [mhssGenSeries, Icc_eq_empty_of_lt zero_lt_one, prod_empty, PowerSeries.coeff_one,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [MultipleZeta.unsignedHarmonicStar_zero_of_ne_nil (by simp)]
  | succ n ih =>
    have hsplit : ∀ d : ℕ,
        MultipleZeta.unsignedHarmonicStar (n + 1) (List.replicate d 1) =
          ∑ a ∈ range (d + 1),
            (((n + 1 : ℕ) : ℝ)⁻¹) ^ a *
              MultipleZeta.unsignedHarmonicStar n (List.replicate (d - a) 1) := fun d ↦ by
      induction d with
      | zero => simp
      | succ d ihd =>
        rw [List.replicate_succ, MultipleZeta.unsignedHarmonicStar_cons (by omega : 1 ≤ n + 1),
          Nat.add_sub_cancel, ← List.replicate_succ, ihd, sum_range_succ' _ (d + 1), pow_zero,
          one_mul, Nat.sub_zero, mul_sum, pow_one, one_div,
          add_comm _ (MultipleZeta.unsignedHarmonicStar n (List.replicate (d + 1) 1))]
        congr 1
        refine sum_congr rfl fun a _ ↦ ?_
        rw [Nat.succ_sub_succ_eq_sub, pow_succ']; ring
    rw [mhssGenSeries, prod_Icc_succ_top (Nat.succ_pos n), ← mhssGenSeries,
      mul_comm (mhssGenSeries n), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, hsplit m]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [ih (m - a), geoPowerSeries, PowerSeries.coeff_mk]

private lemma derivative_mhssGenSeries (n : ℕ) :
    PowerSeries.derivative (mhssGenSeries n) =
      mhssGenSeries n * ∑ j ∈ Icc 1 n, PowerSeries.C ((j : ℝ)⁻¹) * geoPowerSeries ((j : ℝ)⁻¹) := by
  induction n with
  | zero => simp [mhssGenSeries]
  | succ n ih =>
    rw [mhssGenSeries, prod_Icc_succ_top (Nat.succ_pos n), ← mhssGenSeries, Derivation.leibniz,
      ih, derivative_geoPowerSeries, sum_Icc_succ_top (Nat.succ_pos n)]
    simp only [smul_eq_mul]
    ring

/-- Relation between multiple harmonic star sums of repeated ones and harmonic Bell numbers:
for all $n, m \in \mathbb{N}_0$, $\zeta_n^\star(\{1\}_m) = \frac{1}{m!} Y_m(n)$. -/
theorem unsignedHarmonicStar_replicate_one_eq_bellHarmonic_div_factorial (n m : ℕ) :
    MultipleZeta.unsignedHarmonicStar n (List.replicate m 1) =
      bellHarmonic m n / (m.factorial : ℝ) := by
  have hmul : (m.factorial : ℝ) * MultipleZeta.unsignedHarmonicStar n (List.replicate m 1) =
      bellHarmonic m n := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      cases m with
      | zero => simp
      | succ m =>
        have hcoeff := congrArg (PowerSeries.coeff m) (derivative_mhssGenSeries n)
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
        have hm_fac : ((m + 1).factorial : ℝ) *
            MultipleZeta.unsignedHarmonicStar n (List.replicate (m + 1) 1) =
            (m.factorial : ℝ) * (PowerSeries.coeff (m + 1) (mhssGenSeries n) * ((m : ℝ) + 1)) := by
          rw [coeff_mhssGenSeries, Nat.factorial_succ]; push_cast; ring
        rw [hm_fac, hcoeff, mul_sum, bellHarmonic_def, completeBellPoly_succ]
        refine sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m + 1 := mem_range.mp hj
        rw [coeff_mhssGenSeries, map_sum]
        have hsum_j : (∑ x ∈ Icc 1 n,
            PowerSeries.coeff (m - j)
              (PowerSeries.C ((x : ℝ)⁻¹) * geoPowerSeries ((x : ℝ)⁻¹))) =
            Harmonic.genHarmonic n ((m + 1 - j : ℕ) : ℝ) := by
          rw [Harmonic.genHarmonic_natCast]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [PowerSeries.coeff_C_mul, geoPowerSeries, PowerSeries.coeff_mk, ← pow_succ',
            inv_pow, one_div, show m - j + 1 = m + 1 - j by omega]
        dsimp only
        rw [hsum_j, ← bellHarmonic_def j n, ← ih j hjm]
        have hchoose := Nat.choose_mul_factorial_mul_factorial (show j ≤ m by omega)
        have hfac_choose : (m.factorial : ℝ) =
            (m.choose j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) := by
          exact_mod_cast hchoose.symm
        have hm_sub : m + 1 - j - 1 = m - j := by omega
        rw [hm_sub, hfac_choose]
        ring
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact eq_div_of_mul_eq hfac (by linarith)

end BellPoly

end Papers.arxiv_2403_17952
