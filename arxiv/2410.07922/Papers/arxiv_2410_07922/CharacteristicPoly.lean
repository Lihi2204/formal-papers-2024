module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Solutions for $k$-generalized
   Fibonacci numbers using Fuss-Catalan numbers", arXiv:2410.07922 (v4),
   https://arxiv.org/abs/2410.07922v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07922.Defs
public import PaperLib.Combinatorics.Enumerative.NoncrossingPartition.BoxedConvolution

import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# Characteristic Polynomial, Bernoulli Run Bridge, and Proposition 2.1

This module develops the algebraic and generating-series foundations of Sections 1–2 of
S. R. Mane, *Solutions for $k$-generalized Fibonacci numbers using Fuss-Catalan numbers*
(`arXiv:2410.07922v4`), under standard Lean axioms:

* Two-sided recurrence `fibSeqInt_add_order` for `fibSeqInt`.
* Bernoulli success-run waiting-time recurrence bridge at $p = 1/2$:
  `isSolution_bernoulliRunRecurrence_half_iff`, `fibSeq_div_two_pow_isSolution`,
  `charPoly_bernoulliRunRecurrence`, `eval_charPoly_bernoulliRunRecurrence_half`,
  `isRoot_bernoulliRunRecurrence_half_iff`, and general-$p$ root simplicity
  `separable_bernoulliRunRecurrence`.
* Companion trinomial identity `(X - 1) * auxPoly k R = trinomialPoly k R`, non-vanishing at
  $x = 1$, and root simplicity (`not_isRoot_derivative_trinomialPoly_of_isRoot`,
  `separable_trinomialPoly`, `not_isRoot_derivative_auxPoly_of_isRoot`, `separable_auxPoly`)
  for $k \ge 2$ in characteristic zero.
* Fuss-Catalan identities (`fussCatalanCoeff_eq_neg_fussCatalanNum`, `fussCatalanNum_nat_one`,
  `fussCatalanCoeff_mul_eq_choose`) and Proposition 2.1
  (`principalRoot_eq_two_mul_one_sub_wolframEpsilon`).

## Main declarations

* `Papers.arxiv_2410_07922.fibSeqInt_add_order`: two-sided recurrence on $\mathbb{Z}$.
* `Papers.arxiv_2410_07922.isSolution_bernoulliRunRecurrence_half_iff`,
  `Papers.arxiv_2410_07922.fibSeq_div_two_pow_isSolution`,
  `Papers.arxiv_2410_07922.charPoly_bernoulliRunRecurrence`,
  `Papers.arxiv_2410_07922.eval_charPoly_bernoulliRunRecurrence_half`,
  `Papers.arxiv_2410_07922.isRoot_bernoulliRunRecurrence_half_iff`,
  `Papers.arxiv_2410_07922.separable_bernoulliRunRecurrence`: Bernoulli run bridge and root
  simplicity.
* `Papers.arxiv_2410_07922.X_sub_one_mul_auxPoly`, `Papers.arxiv_2410_07922.eval_one_auxPoly`,
  `Papers.arxiv_2410_07922.eval_one_auxPoly_ne_zero`,
  `Papers.arxiv_2410_07922.derivative_trinomialPoly`,
  `Papers.arxiv_2410_07922.not_isRoot_derivative_trinomialPoly_of_isRoot`,
  `Papers.arxiv_2410_07922.separable_trinomialPoly`,
  `Papers.arxiv_2410_07922.not_isRoot_derivative_auxPoly_of_isRoot`,
  `Papers.arxiv_2410_07922.separable_auxPoly`: polynomial identities and separability.
* `Papers.arxiv_2410_07922.fussCatalanCoeff_eq_neg_fussCatalanNum`,
  `Papers.arxiv_2410_07922.fussCatalanNum_nat_one`,
  `Papers.arxiv_2410_07922.fussCatalanCoeff_mul_eq_choose`,
  `Papers.arxiv_2410_07922.principalRoot_eq_two_mul_one_sub_wolframEpsilon`: Fuss-Catalan
  bridges and Proposition 2.1.

## Source correspondence

* `\label{sec:intro}`, `\label{eq:rec_Fnk}`: `fibSeqInt_add_order`
* `\label{sec:fusscat}`, `\label{eq:rec_DM3}`:
  `isSolution_bernoulliRunRecurrence_half_iff`, `fibSeq_div_two_pow_isSolution`,
  `charPoly_bernoulliRunRecurrence`, `eval_charPoly_bernoulliRunRecurrence_half`,
  `isRoot_bernoulliRunRecurrence_half_iff`, `separable_bernoulliRunRecurrence`
* `\label{eq:def_bn}`, `\label{eq:DM_prin}`:
  `fussCatalanCoeff_eq_neg_fussCatalanNum`, `fussCatalanNum_nat_one`
* `\label{eq:W_vareps_k}` (Proposition 2.1): `fussCatalanCoeff_mul_eq_choose`,
  `principalRoot_eq_two_mul_one_sub_wolframEpsilon`
* `\label{eq:A_frac}`: `X_sub_one_mul_auxPoly`, `eval_one_auxPoly`, `eval_one_auxPoly_ne_zero`,
  `derivative_trinomialPoly`, `not_isRoot_derivative_trinomialPoly_of_isRoot`,
  `separable_trinomialPoly`, `not_isRoot_derivative_auxPoly_of_isRoot`, `separable_auxPoly`

## Formalization Notes

None in Sections 1–2.
-/

public section

namespace Papers.arxiv_2410_07922

open Finset Polynomial PaperLib

/-! ### 1. Two-sided recurrence on $\mathbb{Z}$ -/

/-- For `0 < k`, `fibSeqInt k R` satisfies the two-sided recurrence
$F_k(n + k) = \sum_{i=0}^{k-1} F_k(n + i)$ for every integer $n \in \mathbb{Z}$. -/
theorem fibSeqInt_add_order {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] (n : ℤ) :
    fibSeqInt k R (n + k) = ∑ i : Fin k, fibSeqInt k R (n + i) := by
  by_cases hn : 0 ≤ n
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h1 : (m : ℤ) + (k : ℤ) = ((m + k : ℕ) : ℤ) := by push_cast; ring
    rw [h1, fibSeqInt_natCast, fibSeq_add_order hk R m]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h2 : (m : ℤ) + (i : ℤ) = ((m + (i : ℕ) : ℕ) : ℤ) := by push_cast; ring
    rw [h2, fibSeqInt_natCast]
  · have hsum : ∑ i : Fin k, fibSeqInt k R (n + (i : ℤ)) =
        fibSeqInt k R n + ∑ i ∈ Finset.Ico 1 k, fibSeqInt k R (n + (i : ℤ)) := by
      rw [← Finset.sum_range (fun i ↦ fibSeqInt k R (n + (i : ℤ))),
        Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hk]
      simp
    rw [hsum, fibSeqInt_of_not_nonneg hk R hn]
    ring

/-! ### 2. Bernoulli success-run waiting-time recurrence bridge -/

/-- Equivalence between solutions $f_k(n) = f(n) / 2^n$ of the Bernoulli success-run recurrence
at $p = 1/2$ and solutions $f(n)$ of the $k$-generalized Fibonacci recurrence. -/
theorem isSolution_bernoulliRunRecurrence_half_iff {k : ℕ} (_hk : 0 < k) (f : ℕ → ℝ) :
    (bernoulliRunRecurrence k (1 / 2)).IsSolution (fun n ↦ f n / (2 : ℝ) ^ n) ↔
      (fibRecurrence k ℝ).IsSolution f := by
  rw [isSolution_fibRecurrence_iff, bernoulliRunRecurrence_def]
  simp only [LinearRecurrence.IsSolution, one_div]
  have hq : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
  simp_rw [hq]
  refine forall_congr' fun n ↦ ?_
  have hsum :
      (∑ i : Fin k, (2⁻¹ : ℝ) ^ (k - 1 - (i : ℕ)) * 2⁻¹ * (f (n + i) / (2 : ℝ) ^ (n + i))) =
        (∑ i : Fin k, f (n + i)) / (2 : ℝ) ^ (n + k) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < k := i.isLt
    have hexp : n + k = (k - 1 - (i : ℕ)) + 1 + (n + (i : ℕ)) := by omega
    rw [hexp, pow_add, pow_add, pow_succ]
    simp only [div_eq_mul_inv, mul_inv, inv_pow]
    ring
  have hdiv := div_left_inj₀ (pow_ne_zero (n + k) two_ne_zero)
    (a := f (n + k)) (b := ∑ i : Fin k, f (n + i))
  convert hdiv using 2

/-- At $p = 1/2$, the scaled sequence $f_k(n) = F_k(n) / 2^n$ solves
`bernoulliRunRecurrence k (1/2)`. -/
theorem fibSeq_div_two_pow_isSolution {k : ℕ} (hk : 0 < k) :
    (bernoulliRunRecurrence k (1 / 2)).IsSolution
      (fun n ↦ fibSeq k ℝ n / (2 : ℝ) ^ n) :=
  (isSolution_bernoulliRunRecurrence_half_iff hk (fibSeq k ℝ)).mpr (isSolution_fibSeq hk ℝ)

/-- Explicit characteristic polynomial of `bernoulliRunRecurrence k p`. -/
theorem charPoly_bernoulliRunRecurrence (k : ℕ) (p : ℝ) :
    (bernoulliRunRecurrence k p).charPoly =
      X ^ k - ∑ i : Fin k, C (p ^ (k - 1 - (i : ℕ)) * (1 - p)) * X ^ (i : ℕ) := by
  rw [bernoulliRunRecurrence_def]
  simp only [LinearRecurrence.charPoly, ← C_mul_X_pow_eq_monomial, map_one, one_mul]

/-- Scaling relation between the characteristic polynomial of `bernoulliRunRecurrence k (1 / 2)`
and `auxPoly k ℂ`. -/
theorem eval_charPoly_bernoulliRunRecurrence_half (k : ℕ) (z : ℂ) :
    (2 : ℂ) ^ k *
        ((bernoulliRunRecurrence k (1 / 2)).charPoly.map (algebraMap ℝ ℂ)).eval (z / 2) =
      (auxPoly k ℂ).eval z := by
  rw [charPoly_bernoulliRunRecurrence, auxPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum,
    Polynomial.map_mul, Polynomial.map_C, ← C_mul_X_pow_eq_monomial, map_one, one_mul,
    eval_sub, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  rw [mul_sub]
  congr 1
  · rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero k two_ne_zero)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (i : ℕ) < k := i.isLt
    have hcoeff :
        (algebraMap ℝ ℂ) ((1 / 2 : ℝ) ^ (k - 1 - (i : ℕ)) * (1 - 1 / 2)) =
          (2 : ℂ)⁻¹ ^ (k - (i : ℕ)) := by
      have hhalf : (1 : ℝ) - 1 / 2 = 2⁻¹ := by norm_num
      rw [hhalf, one_div, map_mul, map_pow, map_inv₀, map_ofNat, ← pow_succ]
      congr 1
      omega
    have hpow2 : (2 : ℂ) ^ k = (2 : ℂ) ^ (k - (i : ℕ)) * (2 : ℂ) ^ (i : ℕ) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hcoeff, div_pow, inv_pow, hpow2]
    field_simp [pow_ne_zero (k - (i : ℕ)) two_ne_zero, pow_ne_zero (i : ℕ) two_ne_zero]

/-- Root equivalence between the characteristic polynomial of `bernoulliRunRecurrence k (1 / 2)`
at $w \in \mathbb{C}$ and `auxPoly k ℂ` at $2w$. -/
theorem isRoot_bernoulliRunRecurrence_half_iff {k : ℕ} (w : ℂ) :
    ((bernoulliRunRecurrence k (1 / 2)).charPoly.map (algebraMap ℝ ℂ)).IsRoot w ↔
      (auxPoly k ℂ).IsRoot (2 * w) := by
  have heval := eval_charPoly_bernoulliRunRecurrence_half k (2 * w)
  have hhalf : (2 * w) / 2 = w := mul_div_cancel_left₀ w two_ne_zero
  rw [hhalf] at heval
  rw [Polynomial.IsRoot.def, Polynomial.IsRoot.def, ← heval,
    mul_eq_zero_iff_left (pow_ne_zero k two_ne_zero)]

/-! ### 3. Auxiliary and trinomial polynomial identities and root simplicity -/

/-- Fundamental algebraic identity $(X - 1) A_k(X) = X^{k+1} - 2 X^k + 1$. -/
theorem X_sub_one_mul_auxPoly (k : ℕ) (R : Type*) [CommRing R] :
    (X - 1) * auxPoly k R = trinomialPoly k R := by
  rw [auxPoly_def, trinomialPoly_def]
  simp only [← C_mul_X_pow_eq_monomial, map_one, one_mul]
  have htel : (X - 1 : R[X]) * ∑ i : Fin k, X ^ (i : ℕ) = X ^ k - 1 := by
    rw [← Finset.sum_range (fun i ↦ (X : R[X]) ^ i)]
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  calc
    (X - 1 : R[X]) * (X ^ k - ∑ i : Fin k, X ^ (i : ℕ))
      = (X - 1) * X ^ k - (X - 1) * ∑ i : Fin k, X ^ (i : ℕ) := mul_sub _ _ _
    _ = (X - 1) * X ^ k - (X ^ k - 1) := by rw [htel]
    _ = X ^ (k + 1) - 2 * X ^ k + 1 := by ring

/-- Evaluating `auxPoly k R` at `1` gives `1 - k`. -/
@[simp]
theorem eval_one_auxPoly (k : ℕ) (R : Type*) [CommRing R] :
    (auxPoly k R).eval 1 = 1 - (k : R) := by
  rw [auxPoly_def]
  simp [eval_sub, eval_finsetSum]

/-- For $k \ge 2$ over a characteristic-zero ring, $1$ is not a root of `auxPoly k R`. -/
theorem eval_one_auxPoly_ne_zero {k : ℕ} (hk : 2 ≤ k) (R : Type*) [CommRing R] [CharZero R] :
    (auxPoly k R).eval 1 ≠ 0 := by
  rw [eval_one_auxPoly, sub_ne_zero]
  intro h
  have hnat : (1 : ℕ) = k := Nat.cast_injective (by simpa using h)
  omega

/-- Derivative of `trinomialPoly k R` for $1 \le k$: $B_k'(X) = ((k + 1) X - 2k) X^{k - 1}$. -/
theorem derivative_trinomialPoly {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommRing R] :
    Polynomial.derivative (trinomialPoly k R) =
      (((k + 1 : ℕ) : R[X]) * X - 2 * (k : R[X])) * X ^ (k - 1) := by
  rw [trinomialPoly_def]
  simp only [derivative_add, derivative_sub, derivative_one, add_zero, derivative_X_pow,
    derivative_mul, derivative_ofNat, zero_mul, zero_add]
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  calc
    ((k + 1 : ℕ) : R[X]) * X ^ k - 2 * ((k : R[X]) * X ^ (k - 1))
      = ((k + 1 : ℕ) : R[X]) * X ^ (k - 1 + 1) - 2 * (k : R[X]) * X ^ (k - 1) := by
        rw [hk_eq]; ring
    _ = (((k + 1 : ℕ) : R[X]) * X - 2 * (k : R[X])) * X ^ (k - 1) := by
        rw [pow_succ]; ring

/-- Over a field of characteristic zero, for $k \ge 2$, `trinomialPoly k K` has no repeated roots:
no root of $B_k(x)$ is a root of $B_k'(x)$. -/
theorem not_isRoot_derivative_trinomialPoly_of_isRoot {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 2 ≤ k) {α : K} (hroot : (trinomialPoly k K).IsRoot α) :
    ¬ (Polynomial.derivative (trinomialPoly k K)).IsRoot α := by
  intro hderiv
  have hk1 : 1 ≤ k := by omega
  simp only [Polynomial.IsRoot.def, trinomialPoly_def, eval_add, eval_sub, eval_pow, eval_mul,
    eval_ofNat, eval_X, eval_one] at hroot
  simp only [Polynomial.IsRoot.def, derivative_trinomialPoly hk1 K, eval_mul, eval_sub,
    eval_natCast, eval_X, eval_ofNat, eval_pow] at hderiv
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_pow (by omega)] at hroot
    norm_num at hroot
  have hlin : ((k + 1 : ℕ) : K) * α - 2 * (k : K) = 0 :=
    (mul_eq_zero.mp hderiv).resolve_right (pow_ne_zero _ hα0)
  have hk1_ne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hα_eq : α = (2 * (k : K)) / ((k + 1 : ℕ) : K) :=
    eq_div_of_mul_eq hk1_ne (by linear_combination hlin)
  have hval : ((k + 1 : ℕ) : K) ^ (k + 1) * (α ^ (k + 1) - 2 * α ^ k + 1) = 0 := by
    rw [hroot, mul_zero]
  rw [hα_eq, div_pow, div_pow] at hval
  have hpow_ne : ((k + 1 : ℕ) : K) ^ k ≠ 0 := pow_ne_zero _ hk1_ne
  have hpow1_ne : ((k + 1 : ℕ) : K) ^ (k + 1) ≠ 0 := pow_ne_zero _ hk1_ne
  field_simp [hpow_ne, hpow1_ne] at hval
  have hval2 :
      (2 * (k : K)) ^ (k + 1) - ((k + 1 : ℕ) : K) * 2 * (2 * (k : K)) ^ k +
        ((k + 1 : ℕ) : K) ^ (k + 1) = 0 :=
    mul_right_cancel₀ hpow_ne (by linear_combination hval)
  have hnat : ((k + 1) ^ (k + 1) : ℕ) = 2 * (2 * k) ^ k := by
    have hcast : (((k + 1) ^ (k + 1) : ℕ) : K) = ((2 * (2 * k) ^ k : ℕ) : K) := by
      push_cast at hval2 ⊢
      linear_combination hval2
    exact Nat.cast_injective hcast
  have hodd_even : Odd ((k + 1) ^ (k + 1)) ↔ Even ((k + 1) ^ (k + 1)) := by
    constructor
    · intro _; rw [hnat]; exact even_two_mul _
    · intro hev
      exfalso
      rcases Nat.even_or_odd k with hk_ev | hk_odd
      · have hk1_odd : Odd (k + 1) := hk_ev.add_odd odd_one
        exact (Nat.not_even_iff_odd.mpr (hk1_odd.pow)) hev
      · have h2k_eq : 2 * (2 * k) ^ k = (2 * k) * (2 * (2 * k) ^ (k - 1)) := by
          cases k with
          | zero => omega
          | succ m => simp only [Nat.succ_sub_one, pow_succ']; ring
        have hdvd : k ∣ (k + 1) ^ (k + 1) := by
          rw [hnat, h2k_eq]
          exact dvd_mul_of_dvd_left (dvd_mul_left k 2) _
        have hcop : Nat.Coprime k (k + 1) :=
          Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
        have hcop_pow : Nat.Coprime k ((k + 1) ^ (k + 1)) := hcop.pow_right _
        have hk_dvd_one : k ∣ 1 := hcop_pow.dvd_of_dvd_mul_right (by simpa [mul_comm] using hdvd)
        exact Nat.not_dvd_of_pos_of_lt Nat.zero_lt_one hk hk_dvd_one
  rcases Nat.even_or_odd ((k + 1) ^ (k + 1)) with h1 | h2
  · exact (Nat.not_odd_iff_even.mpr h1) (hodd_even.mpr h1)
  · exact (Nat.not_even_iff_odd.mpr h2) (hodd_even.mp h2)

private lemma separable_of_not_common_root_field.{u} {K : Type u} [Field K] [CharZero K]
    (f : K[X])
    (h : ∀ (F : Type u) [Field F] [CharZero F] [Algebra K F] (a : F),
      ¬ ((f.map (algebraMap K F)).IsRoot a ∧
          (Polynomial.derivative (f.map (algebraMap K F))).IsRoot a)) :
    f.Separable := by
  rw [Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero]
  intro A _ _ _ a
  have hinj : Function.Injective (algebraMap K (FractionRing A)) :=
    (IsFractionRing.injective A (FractionRing A)).comp (RingHom.injective (algebraMap K A))
  have : CharZero (FractionRing A) :=
    ⟨fun m n h ↦ Nat.cast_injective (hinj (by simpa using h))⟩
  by_contra! hboth
  obtain ⟨hf0, hg0⟩ := hboth
  refine h (FractionRing A) (algebraMap A (FractionRing A) a) ⟨?_, ?_⟩
  · rw [Polynomial.IsRoot.def, ← eval₂_eq_eval_map, ← aeval_def]
    change aeval (IsScalarTower.toAlgHom K A (FractionRing A) a) f = 0
    rw [aeval_algHom_apply, hf0, map_zero]
  · rw [Polynomial.IsRoot.def, derivative_map, ← eval₂_eq_eval_map, ← aeval_def]
    change aeval (IsScalarTower.toAlgHom K A (FractionRing A) a) (Polynomial.derivative f) = 0
    rw [aeval_algHom_apply, hg0, map_zero]

/-- Over a field of characteristic zero, for $k \ge 2$, `trinomialPoly k K` is separable
(has no repeated roots). -/
theorem separable_trinomialPoly {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.Separable (trinomialPoly k K) := by
  refine separable_of_not_common_root_field (trinomialPoly k K) fun F _ _ _ a ⟨hfa, hga⟩ ↦ ?_
  have hmap :
      (trinomialPoly k K).map (algebraMap K F) = trinomialPoly k F := by
    simp only [trinomialPoly_def, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.map_ofNat, Polynomial.map_one]
  rw [hmap] at hfa hga
  exact not_isRoot_derivative_trinomialPoly_of_isRoot hk hfa hga

/-- Over a field of characteristic zero, for $k \ge 2$, `auxPoly k K` has no repeated roots:
no root of $A_k(x)$ is a root of $A_k'(x)$. -/
theorem not_isRoot_derivative_auxPoly_of_isRoot {K : Type*} [Field K] [CharZero K]
    {k : ℕ} (hk : 2 ≤ k) {α : K} (hroot : (auxPoly k K).IsRoot α) :
    ¬ (Polynomial.derivative (auxPoly k K)).IsRoot α := by
  intro hderiv
  have htr_root : (trinomialPoly k K).IsRoot α := by
    rw [Polynomial.IsRoot.def, ← X_sub_one_mul_auxPoly, eval_mul, hroot.eq_zero, mul_zero]
  have htr_deriv : (Polynomial.derivative (trinomialPoly k K)).IsRoot α := by
    rw [Polynomial.IsRoot.def, ← X_sub_one_mul_auxPoly, derivative_mul, eval_add, eval_mul,
      eval_mul, hroot.eq_zero, hderiv.eq_zero, mul_zero, mul_zero, add_zero]
  exact not_isRoot_derivative_trinomialPoly_of_isRoot hk htr_root htr_deriv

/-- Over any field of characteristic zero, for $k \ge 2$, `auxPoly k K` is separable. -/
theorem separable_auxPoly {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    Polynomial.Separable (auxPoly k K) := by
  rw [Polynomial.separable_def, Polynomial.isCoprime_iff_aeval_ne_zero]
  intro A _ _ _ a
  have hinj : Function.Injective (algebraMap K (FractionRing A)) :=
    (IsFractionRing.injective A (FractionRing A)).comp (RingHom.injective (algebraMap K A))
  have : CharZero (FractionRing A) :=
    ⟨fun m n h ↦ Nat.cast_injective (hinj (by simpa using h))⟩
  have hmap :
      (auxPoly k K).map (algebraMap K (FractionRing A)) = auxPoly k (FractionRing A) := by
    simp only [auxPoly_def, Polynomial.map_sub, Polynomial.map_monomial, Polynomial.map_sum,
      map_one]
  by_contra! hboth
  obtain ⟨hf0, hg0⟩ := hboth
  have hfa : (auxPoly k (FractionRing A)).IsRoot (algebraMap A (FractionRing A) a) := by
    rw [Polynomial.IsRoot.def, ← hmap, ← eval₂_eq_eval_map, ← aeval_def]
    change aeval (IsScalarTower.toAlgHom K A (FractionRing A) a) (auxPoly k K) = 0
    rw [aeval_algHom_apply, hf0, map_zero]
  have hga :
      (Polynomial.derivative (auxPoly k (FractionRing A))).IsRoot
        (algebraMap A (FractionRing A) a) := by
    rw [Polynomial.IsRoot.def, ← hmap, derivative_map, ← eval₂_eq_eval_map, ← aeval_def]
    change aeval (IsScalarTower.toAlgHom K A (FractionRing A) a)
      (Polynomial.derivative (auxPoly k K)) = 0
    rw [aeval_algHom_apply, hg0, map_zero]
  exact not_isRoot_derivative_auxPoly_of_isRoot hk hfa hga

private lemma X_sub_C_mul_sum_pow (k : ℕ) (p : ℝ) :
    (X - C p) * ∑ i ∈ Finset.range k, C (p ^ (k - 1 - i)) * X ^ i =
      X ^ k - C (p ^ k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel]
    have hsplit :
        (∑ i ∈ Finset.range m, C (p ^ (m - (i + 1))) * X ^ (i + 1)) +
            C (p ^ (m - 0)) * X ^ 0 =
          X * (∑ i ∈ Finset.range m, C (p ^ (m - 1 - i)) * X ^ i) + C (p ^ m) := by
      simp only [Nat.sub_zero, pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.sub_add_eq, Nat.sub_right_comm, pow_succ']
      ring
    rw [hsplit, mul_add, ← mul_assoc, mul_comm (X - C p) X, mul_assoc, ih]
    rw [pow_succ', pow_succ' p m, map_mul]
    ring

private lemma X_sub_C_mul_charPoly_bernoulliRunRecurrence (k : ℕ) (p : ℝ) :
    (X - C p) * (bernoulliRunRecurrence k p).charPoly =
      X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p)) := by
  rw [charPoly_bernoulliRunRecurrence]
  have hsum :
      (∑ i : Fin k, C (p ^ (k - 1 - (i : ℕ)) * (1 - p)) * X ^ (i : ℕ)) =
        C (1 - p) * ∑ i ∈ Finset.range k, C (p ^ (k - 1 - i)) * X ^ i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ C (p ^ (k - 1 - i)) * X ^ i) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul]
    ring
  rw [hsum, mul_sub, ← mul_assoc, mul_comm (X - C p) (C (1 - p)), mul_assoc,
    X_sub_C_mul_sum_pow]
  have h1 : C p + C (1 - p) = (1 : ℝ[X]) := by
    rw [← map_add, add_sub_cancel, map_one]
  have h2 : C (1 - p) * C (p ^ k) = C (p ^ k * (1 - p)) := by
    rw [← map_mul, mul_comm]
  calc
    (X - C p) * X ^ k - C (1 - p) * (X ^ k - C (p ^ k))
      = X ^ (k + 1) - (C p + C (1 - p)) * X ^ k + C (1 - p) * C (p ^ k) := by
        rw [pow_succ']
        ring
    _ = X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p)) := by
        rw [h1, one_mul, h2]

private lemma derivative_trinomial_const {k : ℕ} (hk : 1 ≤ k) {R : Type*} [CommRing R] (c : R) :
    Polynomial.derivative (X ^ (k + 1) - X ^ k + C c) =
      (((k + 1 : ℕ) : R[X]) * X - C (k : R)) * X ^ (k - 1) := by
  simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_C, add_zero]
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  calc
    ((k + 1 : ℕ) : R[X]) * X ^ k - (k : R[X]) * X ^ (k - 1)
      = ((k + 1 : ℕ) : R[X]) * X ^ (k - 1 + 1) - C (k : R) * X ^ (k - 1) := by
        rw [hk_eq, C_eq_natCast]
    _ = (((k + 1 : ℕ) : R[X]) * X - C (k : R)) * X ^ (k - 1) := by
        rw [pow_succ]
        ring

private lemma derivative_two_trinomial_const {k : ℕ} (hk : 2 ≤ k) {R : Type*} [CommRing R]
    (c : R) :
    Polynomial.derivative (Polynomial.derivative (X ^ (k + 1) - X ^ k + C c)) =
      (k : R[X]) * X ^ (k - 2) * (((k + 1 : ℕ) : R[X]) * X - ((k - 1 : ℕ) : R[X])) := by
  have hk1 : 1 ≤ k := by omega
  rw [derivative_trinomial_const hk1 c]
  simp only [derivative_mul, derivative_sub, derivative_natCast, zero_mul, zero_add,
    derivative_X, mul_one, derivative_C, sub_zero, derivative_X_pow]
  have hk_eq : k - 2 + 1 = k - 1 := by omega
  have hcast : ((k - 1 : ℕ) : R[X]) + 1 = (k : R[X]) := by
    rw [← Nat.cast_one (R := R[X]), ← Nat.cast_add, Nat.sub_add_cancel hk1]
  calc
    ((k + 1 : ℕ) : R[X]) * X ^ (k - 1) +
        (((k + 1 : ℕ) : R[X]) * X - C (k : R)) * (((k - 1 : ℕ) : R[X]) * X ^ (k - 2))
      = ((k + 1 : ℕ) : R[X]) * X ^ (k - 2 + 1) +
          (((k + 1 : ℕ) : R[X]) * X - (k : R[X])) * ((k - 1 : ℕ) : R[X]) * X ^ (k - 2) := by
        rw [hk_eq, C_eq_natCast]
        ring
    _ = X ^ (k - 2) * (((k + 1 : ℕ) : R[X]) * X +
          (((k + 1 : ℕ) : R[X]) * X - (((k - 1 : ℕ) : R[X]) + 1)) *
            ((k - 1 : ℕ) : R[X])) := by
        rw [pow_succ, ← hcast]
        ring
    _ = X ^ (k - 2) * (((k - 1 : ℕ) : R[X]) + 1) *
          (((k + 1 : ℕ) : R[X]) * X - ((k - 1 : ℕ) : R[X])) := by
        ring
    _ = (k : R[X]) * X ^ (k - 2) * (((k + 1 : ℕ) : R[X]) * X - ((k - 1 : ℕ) : R[X])) := by
        rw [hcast]
        ring

private lemma derivative_two_X_sub_C_mul {R : Type*} [CommRing R] (p : R) (A : R[X]) :
    Polynomial.derivative (Polynomial.derivative ((X - C p) * A)) =
      2 * Polynomial.derivative A +
        (X - C p) * Polynomial.derivative (Polynomial.derivative A) := by
  have h1 : Polynomial.derivative ((X - C p) * A) = A + (X - C p) * Polynomial.derivative A := by
    rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  rw [h1, derivative_add, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero,
    one_mul]
  ring

private lemma pow_mul_succ_sub_mul_lt_one {x : ℝ} (hx0 : 0 < x) (hx1 : x ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    x ^ k * ((k : ℝ) + 1 - (k : ℝ) * x) < 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction m with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.cast_one]
    have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)
    linarith
  | succ m ih =>
    have hstep :
        x ^ (m + 1) * (((m + 1 : ℕ) : ℝ) + 1 - ((m + 1 : ℕ) : ℝ) * x) -
            x ^ (m + 2) * (((m + 2 : ℕ) : ℝ) + 1 - ((m + 2 : ℕ) : ℝ) * x) =
          x ^ (m + 1) * ((m : ℝ) + 2) * (x - 1) ^ 2 := by
      push_cast
      ring
    have hpos : 0 < x ^ (m + 1) * ((m : ℝ) + 2) * (x - 1) ^ 2 := by
      have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hx1)
      positivity
    linarith

private lemma eval_trinomial_ratio_ne_zero {k : ℕ} (hk : 1 ≤ k) {p : ℝ} (hp0 : 0 < p)
    (hp_ne : p ≠ (k : ℝ) / ((k : ℝ) + 1)) :
    (X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p))).eval ((k : ℝ) / ((k : ℝ) + 1)) ≠ 0 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  let x : ℝ := ((k : ℝ) + 1) * p / (k : ℝ)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≠ 1 := by
    intro h
    apply hp_ne
    dsimp [x] at h
    rw [div_eq_one_iff_eq hk_pos.ne'] at h
    exact (eq_div_iff hk1_pos.ne').mpr (by linarith)
  have hineq := pow_mul_succ_sub_mul_lt_one hx0 hx1 hk
  have hid :
      x ^ k * ((k : ℝ) + 1 - (k : ℝ) * x) =
        (((k : ℝ) + 1) ^ (k + 1) / (k : ℝ) ^ k) * (p ^ k * (1 - p)) := by
    dsimp [x]
    rw [div_pow, mul_pow, mul_div_cancel₀ _ hk_pos.ne', pow_succ']
    ring
  rw [hid] at hineq
  have hlt : p ^ k * (1 - p) < (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1) := by
    have hden_pos : (0 : ℝ) < ((k : ℝ) + 1) ^ (k + 1) := pow_pos hk1_pos (k + 1)
    have hnum_pos : (0 : ℝ) < (k : ℝ) ^ k := pow_pos hk_pos k
    rw [lt_div_iff₀ hden_pos]
    rw [div_mul_eq_mul_div, div_lt_one hnum_pos] at hineq
    linarith
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C]
  have heval_eq :
      ((k : ℝ) / ((k : ℝ) + 1)) ^ (k + 1) - ((k : ℝ) / ((k : ℝ) + 1)) ^ k + p ^ k * (1 - p) =
        p ^ k * (1 - p) - (k : ℝ) ^ k / ((k : ℝ) + 1) ^ (k + 1) := by
    rw [div_pow, div_pow, pow_succ' ((k : ℝ) + 1) k, pow_succ' (k : ℝ) k]
    field_simp [hk_pos.ne', hk1_pos.ne']
    ring
  linarith

private lemma eq_of_isRoot_trinomial_and_derivative {k : ℕ} (hk : 2 ≤ k) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) {F : Type*} [Field F] [CharZero F] (ι : ℝ →+* F) {a : F}
    (hG : ((X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p))).map ι).IsRoot a)
    (hG' : (Polynomial.derivative
      ((X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p))).map ι)).IsRoot a) :
    a = ι ((k : ℝ) / ((k : ℝ) + 1)) := by
  have hmap :
      (X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p))).map ι =
        X ^ (k + 1) - X ^ k + C (ι (p ^ k * (1 - p))) := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
  rw [hmap] at hG hG'
  have hk1 : 1 ≤ k := by omega
  rw [Polynomial.IsRoot.def, derivative_trinomial_const hk1] at hG'
  simp only [eval_mul, eval_sub, eval_natCast, eval_X, eval_C, eval_pow] at hG'
  rw [Polynomial.IsRoot.def] at hG
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_C] at hG
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega), zero_pow (by omega), sub_zero, zero_add] at hG
    have hpos : 0 < p ^ k * (1 - p) := mul_pos (pow_pos hp0 k) (sub_pos.mpr hp1)
    exact hpos.ne' (ι.injective (by simpa using hG))
  have hlin : ((k + 1 : ℕ) : F) * a - (k : F) = 0 :=
    (mul_eq_zero.mp hG').resolve_right (pow_ne_zero _ ha0)
  have hk1_ne : ((k + 1 : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_eq : a = (k : F) / ((k + 1 : ℕ) : F) :=
    eq_div_of_mul_eq hk1_ne (by linear_combination hlin)
  rw [ha_eq, map_div₀, map_natCast, map_add, map_natCast, map_one]
  push_cast
  rfl

/-- Over $\mathbb{R}$, for $k \ge 2$ and $p \in (0, 1)$, the characteristic polynomial of
`bernoulliRunRecurrence k p` is separable (all roots are simple). -/
theorem separable_bernoulliRunRecurrence {k : ℕ} (hk : 2 ≤ k) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Polynomial.Separable (bernoulliRunRecurrence k p).charPoly := by
  let A := (bernoulliRunRecurrence k p).charPoly
  let G : ℝ[X] := X ^ (k + 1) - X ^ k + C (p ^ k * (1 - p))
  have hmul : (X - C p) * A = G := X_sub_C_mul_charPoly_bernoulliRunRecurrence k p
  refine separable_of_not_common_root_field A fun F _ _ _ a ⟨hAa, hA'a⟩ ↦ ?_
  let ι := algebraMap ℝ F
  have hG_map : G.map ι = (X - C (ι p)) * (A.map ι) := by
    rw [← hmul, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hGa : (G.map ι).IsRoot a := by
    rw [Polynomial.IsRoot.def, hG_map, eval_mul, hAa.eq_zero, mul_zero]
  have hG'a : (Polynomial.derivative (G.map ι)).IsRoot a := by
    rw [Polynomial.IsRoot.def, hG_map, derivative_mul, eval_add, eval_mul, eval_mul,
      hAa.eq_zero, hA'a.eq_zero, mul_zero, mul_zero, add_zero]
  have ha_eq : a = ι ((k : ℝ) / ((k : ℝ) + 1)) :=
    eq_of_isRoot_trinomial_and_derivative hk hp0 hp1 ι hGa hG'a
  by_cases hp_eq : p = (k : ℝ) / ((k : ℝ) + 1)
  · have ha_p : a = ι p := by rw [ha_eq, hp_eq]
    rw [ha_p, Polynomial.IsRoot.def, derivative_map] at hA'a
    dsimp only [ι] at hA'a
    rw [eval_map_apply] at hA'a
    have hA'_zero : (Polynomial.derivative A).eval p = 0 := ι.injective (by simpa using hA'a)
    have h2 :
        (2 : ℝ) * (Polynomial.derivative A).eval p =
          (Polynomial.derivative (Polynomial.derivative G)).eval p := by
      rw [← hmul, derivative_two_X_sub_C_mul]
      simp
    rw [hA'_zero, mul_zero] at h2
    have hG'' :
        (Polynomial.derivative (Polynomial.derivative G)).eval p =
          (k : ℝ) * p ^ (k - 2) * (((k + 1 : ℕ) : ℝ) * p - ((k - 1 : ℕ) : ℝ)) := by
      dsimp [G]
      rw [derivative_two_trinomial_const hk]
      simp
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
    have hlin : ((k + 1 : ℕ) : ℝ) * p - ((k - 1 : ℕ) : ℝ) = 1 := by
      rw [hp_eq]
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)]
      field_simp [hk1_ne]
      ring
    rw [hG'', hlin, mul_one] at h2
    have hpos : 0 < (k : ℝ) * p ^ (k - 2) := mul_pos hk_pos (pow_pos hp0 (k - 2))
    linarith
  · rw [ha_eq, Polynomial.IsRoot.def] at hGa
    dsimp only [ι] at hGa
    rw [eval_map_apply] at hGa
    have hG_zero : G.eval ((k : ℝ) / ((k : ℝ) + 1)) = 0 := ι.injective (by simpa using hGa)
    exact eval_trinomial_ratio_ne_zero (by omega) hp0 hp_eq hG_zero

/-! ### 4. Fuss-Catalan identities and Proposition 2.1 -/

/-- Identity $b_n = -A_n(1 + 1/k, -1)$ for all $n \ge 1$ and $k \in \mathbb{N}$
(eq. (2.6) of `arXiv:2410.07922v4`). -/
theorem fussCatalanCoeff_eq_neg_fussCatalanNum {n k : ℕ} (hn : 1 ≤ n) :
    fussCatalanCoeff n k = -fussCatalanNum n (1 + 1 / (k : ℝ)) (-1) := by
  rw [fussCatalanCoeff_def, fussCatalanNum_def, ← Nat.sub_add_cancel hn,
    Real.Gamma_nat_eq_factorial, Nat.sub_add_cancel hn]
  have h1 : (n : ℝ) * (1 + 1 / (k : ℝ)) + (-1) = (n : ℝ) - 1 + (n : ℝ) / (k : ℝ) := by ring
  have h2 : (n : ℝ) * (1 + 1 / (k : ℝ) - 1) + (-1) + 1 = (n : ℝ) / (k : ℝ) := by ring
  rw [h1, h2]
  ring

/-- Bridge between the two-parameter Fuss-Catalan function `fussCatalanNum m (k + 1) 1` and the
canonical natural-number Fuss-Catalan sequence `Nat.fussCatalan k m`
(`PaperLib.Combinatorics.NoncrossingPartition.BoxedConvolution`). -/
theorem fussCatalanNum_nat_one (k m : ℕ) :
    fussCatalanNum m ((k : ℝ) + 1) 1 = (Nat.fussCatalan k m : ℝ) := by
  rw [fussCatalanNum_def]
  have harg1 : (m : ℝ) * ((k : ℝ) + 1) + 1 = (((k + 1) * m : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have harg2 : (m : ℝ) * (((k : ℝ) + 1) - 1) + 1 + 1 = (((k * m + 1 : ℕ) : ℝ) + 1) := by
    push_cast; ring
  rw [harg1, harg2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
    Real.Gamma_nat_eq_factorial]
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial (k * m) m
  have hsum : k * m + m = (k + 1) * m := by ring
  rw [hsum] at hchoose
  have hfc := Nat.mul_fussCatalan_eq_choose k m
  have hchoose_cast :
      (((k + 1) * m).choose m * Nat.factorial (k * m) * Nat.factorial m : ℝ) =
        (Nat.factorial ((k + 1) * m) : ℝ) := by
    exact_mod_cast hchoose
  have hfc_cast :
      (((k * m + 1 : ℕ) : ℝ) * (Nat.fussCatalan k m : ℝ)) =
        (((k + 1) * m).choose m : ℝ) := by
    exact_mod_cast hfc
  have hfac_succ :
      (Nat.factorial (k * m + 1) : ℝ) =
        ((k * m + 1 : ℕ) : ℝ) * (Nat.factorial (k * m) : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hm_ne : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hkm_ne : (Nat.factorial (k * m) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k * m))
  have hkm1_ne : ((k * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hchoose_cast, hfac_succ, ← hfc_cast]
  field_simp [hm_ne, hkm_ne, hkm1_ne]

/-- Binomial simplification of $b_{mk}$ for $m \ge 1$ and $k \ge 1$:
$b_{mk} = \frac{1}{mk} \binom{(k+1)m - 2}{m - 1}$ (Proposition 2.1 of `arXiv:2410.07922v4`). -/
theorem fussCatalanCoeff_mul_eq_choose {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    fussCatalanCoeff (m * k) k =
      (Nat.choose ((k + 1) * m - 2) (m - 1) : ℝ) / ((m * k : ℕ) : ℝ) := by
  have hmk_pos : 0 < m * k := Nat.mul_pos hm hk
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [fussCatalanCoeff_def]
  have hdiv : ((m * k : ℕ) : ℝ) / (k : ℝ) = (m : ℝ) := by
    push_cast
    exact mul_div_cancel_right₀ (m : ℝ) hk_ne
  rw [hdiv]
  have harg1 : ((m * k : ℕ) : ℝ) - 1 + (m : ℝ) = (((m * k + m - 2 : ℕ) : ℝ) + 1) := by
    have hge : 2 ≤ m * k + m := by
      have : 1 ≤ m * k := hmk_pos
      omega
    push_cast [Nat.cast_sub hge]
    ring
  have harg2 : (m : ℝ) = (((m - 1 : ℕ) : ℝ) + 1) := by
    push_cast [Nat.cast_sub hm]
    ring
  rw [harg1, harg2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial]
  have hsum_eq : (k + 1) * m - 2 = m * k - 1 + (m - 1) := by
    have : 1 ≤ m * k := hmk_pos
    zify [show 2 ≤ (k + 1) * m by nlinarith, hm, this]
    ring
  have hchoose := Nat.add_choose_mul_factorial_mul_factorial (m * k - 1) (m - 1)
  have hchoose_real :
      (Nat.choose ((k + 1) * m - 2) (m - 1) : ℝ) *
          (Nat.factorial (m - 1) : ℝ) * (Nat.factorial (m * k - 1) : ℝ) =
        (Nat.factorial (m * k + m - 2) : ℝ) := by
    rw [hsum_eq]
    have hfac_eq : m * k - 1 + (m - 1) = m * k + m - 2 := by
      have : 1 ≤ m * k := hmk_pos
      zify [hm, this, show 2 ≤ m * k + m by omega]
      ring
    have hcast :
        ((Nat.choose (m * k - 1 + (m - 1)) (m - 1) *
            Nat.factorial (m * k - 1) * Nat.factorial (m - 1) : ℕ) : ℝ) =
          ((Nat.factorial (m * k - 1 + (m - 1)) : ℕ) : ℝ) :=
      congrArg Nat.cast hchoose
    push_cast at hcast
    rw [← hfac_eq]
    linear_combination hcast
  have hfac_mk : (Nat.factorial (m * k) : ℝ) =
      ((m * k : ℕ) : ℝ) * (Nat.factorial (m * k - 1) : ℝ) := by
    cases hmk : m * k with
    | zero => omega
    | succ d =>
      simp only [Nat.succ_sub_one, Nat.factorial_succ, Nat.cast_mul]
  rw [hfac_mk, ← hchoose_real]
  have hne1 : (Nat.factorial (m - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (Nat.factorial (m * k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((m * k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne1, hne2, hne3]

/-- Proposition 2.1 of `arXiv:2410.07922v4`: for every $k \ge 1$, the Fuss-Catalan series for
`principalRoot k` equals Wolfram's binomial series expression $2(1 - \varepsilon_k)$. -/
theorem principalRoot_eq_two_mul_one_sub_wolframEpsilon {k : ℕ} (hk : 1 ≤ k) :
    principalRoot k = 2 * (1 - wolframEpsilon k) := by
  rw [principalRoot_def, wolframEpsilon_def]
  have hterm :
      (fun m : ℕ ↦ fussCatalanCoeff ((m + 1) * k) k / (2 : ℝ) ^ ((m + 1) * (k + 1))) =
        fun m : ℕ ↦ (1 / (k : ℝ)) *
          ((Nat.choose ((k + 1) * (m + 1) - 2) m : ℝ) /
            (((m + 1 : ℕ) : ℝ) * (2 : ℝ) ^ ((k + 1) * (m + 1)))) := by
    ext m
    rw [fussCatalanCoeff_mul_eq_choose (Nat.succ_pos m) hk]
    simp only [Nat.succ_sub_one, Nat.cast_mul, Nat.mul_comm (m + 1) (k + 1)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk_ne]
  rw [hterm, tsum_mul_left]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk_ne]

end Papers.arxiv_2410_07922
