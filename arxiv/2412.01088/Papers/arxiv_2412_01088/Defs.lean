module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Rather, Ishfaq Dar, Suhail Gulzar,
   "On the zeros of certain composite polynomials and an operator preserving inequalities",
   arXiv:2412.01088v1, https://arxiv.org/abs/2412.01088v1, DOI:
   https://doi.org/10.1007/s11139-020-00261-2. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Complex.Module

import Mathlib.Data.Nat.Choose.Basic

/-!
# Composite Polynomials and General Higher-Order Operators

This module defines the Marden–Rather composite polynomial linear map, the associated binomial
multiplier polynomial $g(z) = \sum_{k=0}^m \binom{n}{k} \lambda_k z^k$, and the higher-order
differential operator $N[P](z) = \sum_{i=0}^m \lambda_i (n z / 2)^i P^{(i)}(z) / i!$ studied in
Rather, Dar, and Gulzar (`arXiv:2412.01088`), together with their basic evaluation, coefficient,
monomial, degree, and Taylor-shift identities.

## Main declarations

* `Papers.«arxiv-2412.01088».mardenCompositeLinearMap`: the `ℂ`-linear composite polynomial map
  $f \mapsto \sum_{k=0}^m \lambda_k \frac{(\sigma X)^k}{k!} f^{(k)}$.
* `Papers.«arxiv-2412.01088».mardenMultiplierPoly`: the multiplier polynomial
  $g(z) = \sum_{k=0}^m \binom{n}{k} \lambda_k z^k$.
* `Papers.«arxiv-2412.01088».ratherOperator`: the higher-order linear operator $N[P]$ obtained at
  shift $\sigma = n / 2$.
* `Papers.«arxiv-2412.01088».ratherOperator_X_pow_self`: $N[X^n] = \phi(n/2) X^n$ for $m \le n$.
* `Papers.«arxiv-2412.01088».eval_iterate_derivative_eq_factorial_mul_coeff_comp`: Taylor shift
  identity $f^{(k)}(w) = k! \cdot [X^k] f(X + w)$.

## Source correspondence

* `main.tex` (§1): definitions of $h(z)$, $g(z)$, $\phi(z)$,
  and $N[P](z)$.
-/

public section

namespace Papers.arxiv_2412_01088

open Polynomial
open scoped Polynomial

private lemma iterate_derivative_add {R : Type*} [CommRing R] (k : ℕ) (f g : R[X]) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply,
      derivative_add, ih]

private lemma iterate_derivative_C_mul {R : Type*} [CommRing R] (k : ℕ) (c : R) (f : R[X]) :
    derivative^[k] (C c * f) = C c * derivative^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, derivative_C_mul, ih]

/-- If `p : R[X]` satisfies `p.degree ≤ (n : WithBot ℕ)`, then all coefficients above `n`
vanish, and conversely. -/
theorem degree_le_iff_forall_coeff_gt_eq_zero {R : Type*} [Semiring R] (p : R[X]) (n : ℕ) :
    p.degree ≤ (n : WithBot ℕ) ↔ ∀ j > n, p.coeff j = 0 := by
  rw [degree_le_iff_coeff_zero]
  refine ⟨fun h j hj ↦ h j (WithBot.coe_lt_coe.mpr hj), fun h j hj ↦ ?_⟩
  exact h j (WithBot.coe_lt_coe.mp hj)

/-- Iterated derivative of `X ^ n`: for every `i : ℕ`,
`derivative^[i] (X ^ n) = C ((n.descFactorial i : R)) * X ^ (n - i)`. -/
theorem iterate_derivative_X_pow {R : Type*} [CommRing R] (n i : ℕ) :
    (derivative^[i] (X ^ n : R[X])) = C (Nat.descFactorial n i : R) * X ^ (n - i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, derivative_C_mul, derivative_X_pow]
    rcases le_or_gt n i with hni | hin
    · have h0 : n - i = 0 := Nat.sub_eq_zero_of_le hni
      have h1 : n - (i + 1) = 0 := Nat.sub_eq_zero_of_le (hni.trans (Nat.le_succ i))
      simp [h0, h1]
    · rw [Nat.sub_sub, Nat.descFactorial_succ, Nat.cast_mul, C_mul, mul_assoc]
      ring_nf

/-- Iterated derivative commutes with translation by `C w`:
`derivative^[k] (f.comp (X + C w)) = (derivative^[k] f).comp (X + C w)`. -/
theorem iterate_derivative_comp_X_add_C {R : Type*} [CommRing R] (f : R[X]) (w : R) (k : ℕ) :
    derivative^[k] (f.comp (X + C w)) = (derivative^[k] f).comp (X + C w) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    simp [Function.iterate_succ_apply, derivative_comp, derivative_add, derivative_X,
      derivative_C, ih]

/-- Taylor coefficient identity on `R[X]`:
`(derivative^[k] p).coeff m = ((m + k).descFactorial k : R) * p.coeff (m + k)`. -/
theorem coeff_iterate_derivative_eq_descFactorial {R : Type*} [CommRing R] (p : R[X])
    (k m : ℕ) :
    (derivative^[k] p).coeff m = ((m + k).descFactorial k : R) * p.coeff (m + k) := by
  induction k generalizing p m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_derivative, ih]
    have hadd : m + 1 + k = m + (k + 1) := by omega
    have hsub : m + (k + 1) - k = m + 1 := by omega
    have hdf : (m + (k + 1)).descFactorial (k + 1) =
        (m + (k + 1)).descFactorial k * (m + 1) := by
      rw [Nat.descFactorial_succ, hsub, Nat.mul_comm]
    rw [hadd, hdf, Nat.cast_mul]
    push_cast
    ring

/-- Taylor shift evaluation identity: for any polynomial `f : R[X]` and `w : R`,
`(derivative^[k] f).eval w = (k! : R) * (f.comp (X + C w)).coeff k`. -/
theorem eval_iterate_derivative_eq_factorial_mul_coeff_comp {R : Type*} [CommRing R]
    (f : R[X]) (w : R) (k : ℕ) :
    (derivative^[k] f).eval w = (Nat.factorial k : R) * (f.comp (X + C w)).coeff k := by
  have hev : (derivative^[k] f).eval w = (derivative^[k] (f.comp (X + C w))).eval 0 := by
    rw [iterate_derivative_comp_X_add_C, eval_comp, eval_add, eval_X, eval_C, zero_add]
  rw [hev, ← coeff_zero_eq_eval_zero, coeff_iterate_derivative_eq_descFactorial, zero_add,
    Nat.descFactorial_self]

/-- The composite polynomial differential operator mapping `f : ℂ[X]` to
$\sum_{k=0}^m \lambda_k \frac{(\sigma X)^k}{k!} f^{(k)}(X)$. -/
noncomputable def mardenCompositeLinearMap (m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1),
    LinearMap.mulLeft ℂ (C (lam k / (Nat.factorial k : ℂ)) * (C σ * X) ^ k) ∘ₗ
      (derivative : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k

/-- Unapplied unfolding equation for `mardenCompositeLinearMap`. -/
theorem mardenCompositeLinearMap_def (m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) :
    mardenCompositeLinearMap m lam σ =
      ∑ k ∈ Finset.range (m + 1),
        LinearMap.mulLeft ℂ (C (lam k / (Nat.factorial k : ℂ)) * (C σ * X) ^ k) ∘ₗ
          (derivative : ℂ[X] →ₗ[ℂ] ℂ[X]) ^ k := by
  simp only [mardenCompositeLinearMap]

/-- Explicit polynomial expansion of `mardenCompositeLinearMap m lam σ f`. -/
theorem mardenCompositeLinearMap_apply (m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) (f : ℂ[X]) :
    mardenCompositeLinearMap m lam σ f =
      ∑ k ∈ Finset.range (m + 1),
        C (lam k / (Nat.factorial k : ℂ)) * (C σ * X) ^ k * derivative^[k] f := by
  rw [mardenCompositeLinearMap_def, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, pow_apply_eq_iterate]

/-- Pointwise evaluation formula for `mardenCompositeLinearMap m lam σ f`. -/
@[simp, grind =]
theorem eval_mardenCompositeLinearMap (m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) (f : ℂ[X]) (z : ℂ) :
    (mardenCompositeLinearMap m lam σ f).eval z =
      ∑ k ∈ Finset.range (m + 1),
        lam k * (derivative^[k] f).eval z * (σ * z) ^ k / (Nat.factorial k : ℂ) := by
  rw [mardenCompositeLinearMap_apply, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [coe_evalRingHom, eval_mul, eval_C, eval_pow, eval_X]
  ring

/-- On a constant polynomial `C a`, `mardenCompositeLinearMap` scales by `lam 0`. -/
@[simp, grind =]
theorem mardenCompositeLinearMap_C (m : ℕ) (lam : ℕ → ℂ) (σ a : ℂ) :
    mardenCompositeLinearMap m lam σ (C a) = C (lam 0 * a) := by
  rw [mardenCompositeLinearMap_apply, Finset.sum_range_succ']
  have hrest : ∑ k ∈ Finset.range m,
      C (lam (k + 1) / (Nat.factorial (k + 1) : ℂ)) * (C σ * X) ^ (k + 1) *
        derivative^[k + 1] (C a) = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Function.iterate_succ_apply, derivative_C]
    simp only [Function.iterate_fixed (derivative_zero (R := ℂ)), mul_zero]
  rw [hrest, zero_add]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one,
    Function.iterate_zero, id_eq, C_mul]

/-- Degree preservation for `mardenCompositeLinearMap`: if `f.degree ≤ n`, then
`(mardenCompositeLinearMap m lam σ f).degree ≤ n`. -/
theorem degree_mardenCompositeLinearMap_le {n : ℕ} (m : ℕ) (lam : ℕ → ℂ) (σ : ℂ) {f : ℂ[X]}
    (hf : f.degree ≤ (n : WithBot ℕ)) :
    (mardenCompositeLinearMap m lam σ f).degree ≤ (n : WithBot ℕ) := by
  rw [degree_le_iff_forall_coeff_gt_eq_zero]
  intro j hj
  rw [mardenCompositeLinearMap_apply, finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [mul_assoc, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul']
  split_ifs with hkj
  · rw [coeff_iterate_derivative_eq_descFactorial, Nat.sub_add_cancel hkj,
      (degree_le_iff_forall_coeff_gt_eq_zero f n).mp hf j hj, mul_zero, mul_zero, mul_zero]
  · simp

/-- The binomial multiplier polynomial $g(z) = \sum_{k=0}^m \binom{n}{k} \lambda_k z^k$. -/
noncomputable def mardenMultiplierPoly (n m : ℕ) (lam : ℕ → ℂ) : ℂ[X] :=
  ∑ k ∈ Finset.range (m + 1), monomial k ((Nat.choose n k : ℂ) * lam k)

/-- Unfolding equation for `mardenMultiplierPoly`. -/
theorem mardenMultiplierPoly_def (n m : ℕ) (lam : ℕ → ℂ) :
    mardenMultiplierPoly n m lam =
      ∑ k ∈ Finset.range (m + 1), monomial k ((Nat.choose n k : ℂ) * lam k) := by
  simp [mardenMultiplierPoly]

/-- Coefficient formula for `mardenMultiplierPoly`. -/
@[simp, grind =]
theorem coeff_mardenMultiplierPoly (n m : ℕ) (lam : ℕ → ℂ) (k : ℕ) :
    (mardenMultiplierPoly n m lam).coeff k =
      if k ≤ m then (Nat.choose n k : ℂ) * lam k else 0 := by
  rw [mardenMultiplierPoly_def, finsetSum_coeff]
  simp_rw [coeff_monomial]
  by_cases hk : k ≤ m
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk.symm]
    · intro hk_mem
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk_mem
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := by rw [Finset.mem_range] at hj; omega
    simp [hjk.symm]

/-- Pointwise evaluation formula for `mardenMultiplierPoly`. -/
@[simp, grind =]
theorem eval_mardenMultiplierPoly (n m : ℕ) (lam : ℕ → ℂ) (z : ℂ) :
    (mardenMultiplierPoly n m lam).eval z =
      ∑ k ∈ Finset.range (m + 1), (Nat.choose n k : ℂ) * lam k * z ^ k := by
  rw [mardenMultiplierPoly_def, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coe_evalRingHom, eval_monomial]

/-- When `σ ≠ 0`, `s > 0`, and every root of `mardenMultiplierPoly n m lam` lies in
`{z | ‖z‖ ≤ s * ‖z - σ‖}`, the multiplier polynomial cannot vanish at `σ`. -/
theorem eval_mardenMultiplierPoly_ne_zero_of_norm_le {n m : ℕ} {lam : ℕ → ℂ} {σ : ℂ}
    (hσ : σ ≠ 0) {s : ℝ}
    (hg : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ s * ‖z - σ‖) :
    (mardenMultiplierPoly n m lam).eval σ ≠ 0 := by
  intro h0
  have hle := hg σ h0
  rw [sub_self, norm_zero, mul_zero] at hle
  exact hσ (norm_eq_zero.mp (le_antisymm hle (norm_nonneg σ)))

/-- The higher-order polynomial operator
$N[P](z) = \sum_{i=0}^m \lambda_i (n z / 2)^i P^{(i)}(z) / i!$
from Rather, Dar, and Gulzar (`arXiv:2412.01088`). -/
noncomputable def ratherOperator (n m : ℕ) (lam : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] :=
  mardenCompositeLinearMap m lam ((n : ℂ) / 2)

/-- Unfolding equation for `ratherOperator`. -/
theorem ratherOperator_def (n m : ℕ) (lam : ℕ → ℂ) :
    ratherOperator n m lam = mardenCompositeLinearMap m lam ((n : ℂ) / 2) := by
  simp [ratherOperator]

/-- Explicit polynomial expansion of `ratherOperator n m lam P`. -/
theorem ratherOperator_apply (n m : ℕ) (lam : ℕ → ℂ) (P : ℂ[X]) :
    ratherOperator n m lam P =
      ∑ i ∈ Finset.range (m + 1),
        C (lam i / (Nat.factorial i : ℂ)) * (C ((n : ℂ) / 2) * X) ^ i * derivative^[i] P := by
  rw [ratherOperator_def, mardenCompositeLinearMap_apply]

/-- Pointwise evaluation formula for `ratherOperator n m lam P`. -/
@[simp, grind =]
theorem eval_ratherOperator (n m : ℕ) (lam : ℕ → ℂ) (P : ℂ[X]) (z : ℂ) :
    (ratherOperator n m lam P).eval z =
      ∑ i ∈ Finset.range (m + 1),
        lam i * (derivative^[i] P).eval z * ((n : ℂ) / 2 * z) ^ i / (Nat.factorial i : ℂ) := by
  rw [ratherOperator_def, eval_mardenCompositeLinearMap]

/-- On constant polynomials `C a`, `ratherOperator n m lam (C a) = C (lam 0 * a)`. -/
@[simp, grind =]
theorem ratherOperator_C (n m : ℕ) (lam : ℕ → ℂ) (a : ℂ) :
    ratherOperator n m lam (C a) = C (lam 0 * a) := by
  rw [ratherOperator_def, mardenCompositeLinearMap_C]

/-- Degree bound for `ratherOperator n m lam P` when `P.degree ≤ n`. -/
theorem degree_ratherOperator_le {n : ℕ} (m : ℕ) (lam : ℕ → ℂ) {P : ℂ[X]}
    (hP : P.degree ≤ (n : WithBot ℕ)) :
    (ratherOperator n m lam P).degree ≤ (n : WithBot ℕ) := by
  rw [ratherOperator_def]
  exact degree_mardenCompositeLinearMap_le m lam ((n : ℂ) / 2) hP

/-- Action of `ratherOperator` on the monomial `X ^ n` when `m ≤ n`:
`N[X ^ n] = C ((mardenMultiplierPoly n m lam).eval ((n : ℂ) / 2)) * X ^ n`. -/
theorem ratherOperator_X_pow_self {n m : ℕ} (hm : m ≤ n) (lam : ℕ → ℂ) :
    ratherOperator n m lam (X ^ n) =
      C ((mardenMultiplierPoly n m lam).eval ((n : ℂ) / 2)) * X ^ n := by
  rw [ratherOperator_apply, eval_mardenMultiplierPoly, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hm
  have hfac : (Nat.factorial i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have hcomb : (Nat.descFactorial n i : ℂ) / (Nat.factorial i : ℂ) = (Nat.choose n i : ℂ) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_div_cancel_left₀ _ hfac]
  rw [iterate_derivative_X_pow, mul_pow, ← C_pow]
  have hC : C (lam i / (Nat.factorial i : ℂ)) * C (((n : ℂ) / 2) ^ i) *
      C (Nat.descFactorial n i : ℂ) =
      C ((Nat.choose n i : ℂ) * lam i * ((n : ℂ) / 2) ^ i) := by
    rw [← C_mul, ← C_mul, ← hcomb]
    congr 1
    ring
  calc
    C (lam i / (Nat.factorial i : ℂ)) * (C (((n : ℂ) / 2) ^ i) * X ^ i) *
        (C (Nat.descFactorial n i : ℂ) * X ^ (n - i))
        = (C (lam i / (Nat.factorial i : ℂ)) * C (((n : ℂ) / 2) ^ i) *
            C (Nat.descFactorial n i : ℂ)) * (X ^ i * X ^ (n - i)) := by ring
    _ = C ((Nat.choose n i : ℂ) * lam i * ((n : ℂ) / 2) ^ i) * X ^ n := by
          rw [hC, ← pow_add, Nat.add_sub_cancel' hin]

/-- For `1 ≤ n`, `m ≤ n`, and an admissible multiplier `lam`,
`(ratherOperator n m lam (X ^ n)).eval z` never vanishes for `z ≠ 0`. -/
theorem eval_ratherOperator_X_pow_self_ne_zero {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    {lam : ℕ → ℂ}
    (hφ : ∀ z : ℂ, (mardenMultiplierPoly n m lam).eval z = 0 → ‖z‖ ≤ ‖z - (n : ℂ) / 2‖)
    {z : ℂ} (hz : z ≠ 0) :
    (ratherOperator n m lam (X ^ n)).eval z ≠ 0 := by
  rw [ratherOperator_X_pow_self hm, eval_mul, eval_C, eval_pow, eval_X]
  have hhalf_ne : (n : ℂ) / 2 ≠ 0 :=
    div_ne_zero (Nat.cast_ne_zero.mpr (by omega)) two_ne_zero
  have hφ_ne := eval_mardenMultiplierPoly_ne_zero_of_norm_le hhalf_ne (s := 1) (by simpa using hφ)
  exact mul_ne_zero hφ_ne (pow_ne_zero n hz)

/-- Specialization of `ratherOperator` to the single-$m$th-derivative multiplier
`lam i = if i = m then 1 else 0`. -/
theorem eval_ratherOperator_single {n m : ℕ} (P : ℂ[X]) (z : ℂ) :
    (ratherOperator n m (fun i ↦ if i = m then 1 else 0) P).eval z =
      ((n : ℂ) / 2 * z) ^ m / (Nat.factorial m : ℂ) * (derivative^[m] P).eval z := by
  rw [eval_ratherOperator, Finset.sum_eq_single m]
  · simp; ring
  · intro i _ him
    simp [him]
  · intro hm_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem

/-- For `1 ≤ m ≤ n`, the single-term multiplier `fun i ↦ if i = m then 1 else 0` satisfies the
half-plane zero-location condition. -/
theorem eval_mardenMultiplierPoly_single_norm_le {n m : ℕ} (hm0 : 1 ≤ m) (hm : m ≤ n) :
    ∀ z : ℂ, (mardenMultiplierPoly n m (fun i ↦ if i = m then 1 else 0)).eval z = 0 →
      ‖z‖ ≤ ‖z - (n : ℂ) / 2‖ := by
  intro z hz
  rw [eval_mardenMultiplierPoly, Finset.sum_eq_single m] at hz
  · have hch : (Nat.choose n m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne'
    simp only [↓reduceIte, mul_one, mul_eq_zero, hch, false_or] at hz
    have hz0 : z = 0 := (pow_eq_zero_iff (by omega : m ≠ 0)).mp hz
    subst hz0
    simp only [norm_zero, zero_sub, norm_neg]
    positivity
  · intro i _ him
    simp [him]
  · intro hm_mem
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hm_mem

end Papers.arxiv_2412_01088

end
