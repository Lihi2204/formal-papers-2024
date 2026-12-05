module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangwu Xu, Yanze Yang, Yiran Jia, "A CRT
   Framework for Montgomery-Type Modular Reduction", arXiv:2402.00675,
   https://arxiv.org/abs/2402.00675. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Algebra.DFT
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

/-!
# Fast Fourier Transform Algorithms (`arXiv:2402.00675`, Section 2.1)

This module formalizes the two radix-2 Fast Fourier Transform decompositions and recursive
algorithms from Section 2.1 of `arXiv:2402.00675`, connecting them directly to `Cslib.dft`
(`CslibFrontier.Foundations.Algebra.DFT`) and `IsPrimitiveRoot.pow_two_pow_eq_neg_one`
(`CslibFrontier.Foundations.RingTheory.RootsOfUnity.Principal`):

* `evenPart`, `oddPart` and `eval_eq_evenPart_add_mul_oddPart`: the Cooley–Tukey even/odd
  polynomial decomposition (`\label{fft1}`, `main.tex:200-213`).
* `plusPart`, `minusPart`, `eval_even_pow_eq_plusPart`, and `eval_odd_pow_eq_minusPart`: the
  Gentleman–Sande sum/difference polynomial decomposition (`\label{fft2}`, `main.tex:215-226`).
* `fft1` and `fft1_correct`: Algorithm 2.1 (`\label{alg:fft1}`, `main.tex:229-250`).
* `fft2` and `fft2_correct`: Algorithm 2.2 (`\label{alg:fft2}`, `main.tex:252-270`).
* `fft1_eq_fft2`: equality of both algorithms and `Cslib.dft`.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2402_00675

variable {R : Type*} [CommRing R]

private theorem coeff_sum_C_mul_X_pow (n : ℕ) (c : ℕ → R) (j : ℕ) :
    (∑ i ∈ range n, C (c i) * X ^ i).coeff j = if j < n then c j else 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, coeff_add, ih, coeff_C_mul, coeff_X_pow]
    by_cases hjk : j < k
    · have hjne : j ≠ k := by omega
      simp [hjk, hjne, show j < k + 1 by omega]
    · by_cases hjeq : j = k
      · subst hjeq
        simp
      · simp [hjk, hjeq, show ¬ (j < k + 1) by omega]

private theorem natDegree_sum_C_mul_X_pow_lt {n : ℕ} (hn : 0 < n) (c : ℕ → R) :
    (∑ i ∈ range n, C (c i) * X ^ i).natDegree < n := by
  have hle : (∑ i ∈ range n, C (c i) * X ^ i).natDegree ≤ n - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
    rw [mem_range] at hi
    exact (Polynomial.natDegree_C_mul_X_pow_le (c i) i).trans (by omega)
  omega

private theorem eval_sum_C_mul_X_pow (n : ℕ) (c : ℕ → R) (x : R) :
    (∑ i ∈ range n, C (c i) * X ^ i).eval x = ∑ i ∈ range n, c i * x ^ i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, eval_add, ih, sum_range_succ, eval_mul, eval_C, eval_pow, eval_X]

/-! ### Even/odd polynomial decomposition (eq. `\label{fft1}`) -/

/-- Even-indexed half polynomial `f_e(y) = ∑_{j < n} a_{2j} y^j` (`main.tex:200-203`). -/
@[expose] noncomputable def evenPart (n : ℕ) (f : R[X]) : R[X] :=
  ∑ j ∈ range n, C (f.coeff (2 * j)) * X ^ j

/-- Odd-indexed half polynomial `f_o(y) = ∑_{j < n} a_{2j + 1} y^j` (`main.tex:200-203`). -/
@[expose] noncomputable def oddPart (n : ℕ) (f : R[X]) : R[X] :=
  ∑ j ∈ range n, C (f.coeff (2 * j + 1)) * X ^ j

/-- Coefficients of `evenPart n f`. -/
theorem coeff_evenPart (n : ℕ) (f : R[X]) (j : ℕ) :
    (evenPart n f).coeff j = if j < n then f.coeff (2 * j) else 0 :=
  coeff_sum_C_mul_X_pow n (fun i ↦ f.coeff (2 * i)) j

/-- Coefficients of `oddPart n f`. -/
theorem coeff_oddPart (n : ℕ) (f : R[X]) (j : ℕ) :
    (oddPart n f).coeff j = if j < n then f.coeff (2 * j + 1) else 0 :=
  coeff_sum_C_mul_X_pow n (fun i ↦ f.coeff (2 * i + 1)) j

/-- `evenPart n f` has `natDegree < n` whenever `0 < n`. -/
theorem natDegree_evenPart_lt {n : ℕ} (hn : 0 < n) (f : R[X]) : (evenPart n f).natDegree < n :=
  natDegree_sum_C_mul_X_pow_lt hn (fun i ↦ f.coeff (2 * i))

/-- `oddPart n f` has `natDegree < n` whenever `0 < n`. -/
theorem natDegree_oddPart_lt {n : ℕ} (hn : 0 < n) (f : R[X]) : (oddPart n f).natDegree < n :=
  natDegree_sum_C_mul_X_pow_lt hn (fun i ↦ f.coeff (2 * i + 1))

/-- Even/odd evaluation identity (`\label{fft1}`, `main.tex:200-213`): for `f.natDegree < 2 * n`,
`f(x) = f_e(x^2) + x * f_o(x^2)`. -/
theorem eval_eq_evenPart_add_mul_oddPart {n : ℕ} {f : R[X]} (hf : f.natDegree < 2 * n) (x : R) :
    f.eval x = (evenPart n f).eval (x ^ 2) + x * (oddPart n f).eval (x ^ 2) := by
  rw [Polynomial.eval_eq_sum_range' hf, evenPart, oddPart, eval_sum_C_mul_X_pow,
    eval_sum_C_mul_X_pow, mul_sum, ← sum_add_distrib]
  have hsum : ∑ i ∈ range (2 * n), f.coeff i * x ^ i =
      ∑ j ∈ range n, (f.coeff (2 * j) * x ^ (2 * j) + f.coeff (2 * j + 1) * x ^ (2 * j + 1)) := by
    clear hf
    induction n with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih,
        sum_range_succ]
      ring
  rw [hsum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, pow_succ]
  ring

/-! ### Sum/difference polynomial decomposition (eq. `\label{fft2}`) -/

/-- Sum half polynomial `f_p(x) = ∑_{j < n} (a_j + a_{j + n}) x^j` (`main.tex:217`). -/
@[expose] noncomputable def plusPart (n : ℕ) (f : R[X]) : R[X] :=
  ∑ j ∈ range n, C (f.coeff j + f.coeff (j + n)) * X ^ j

/-- Difference half polynomial `f_m(x) = ∑_{j < n} (a_j - a_{j + n}) ω^j x^j` (`main.tex:217`). -/
@[expose] noncomputable def minusPart (n : ℕ) (ω : R) (f : R[X]) : R[X] :=
  ∑ j ∈ range n, C ((f.coeff j - f.coeff (j + n)) * ω ^ j) * X ^ j

/-- Coefficients of `plusPart n f`. -/
theorem coeff_plusPart (n : ℕ) (f : R[X]) (j : ℕ) :
    (plusPart n f).coeff j = if j < n then f.coeff j + f.coeff (j + n) else 0 :=
  coeff_sum_C_mul_X_pow n (fun i ↦ f.coeff i + f.coeff (i + n)) j

/-- Coefficients of `minusPart n ω f`. -/
theorem coeff_minusPart (n : ℕ) (ω : R) (f : R[X]) (j : ℕ) :
    (minusPart n ω f).coeff j = if j < n then (f.coeff j - f.coeff (j + n)) * ω ^ j else 0 :=
  coeff_sum_C_mul_X_pow n (fun i ↦ (f.coeff i - f.coeff (i + n)) * ω ^ i) j

/-- `plusPart n f` has `natDegree < n` whenever `0 < n`. -/
theorem natDegree_plusPart_lt {n : ℕ} (hn : 0 < n) (f : R[X]) : (plusPart n f).natDegree < n :=
  natDegree_sum_C_mul_X_pow_lt hn (fun i ↦ f.coeff i + f.coeff (i + n))

/-- `minusPart n ω f` has `natDegree < n` whenever `0 < n`. -/
theorem natDegree_minusPart_lt {n : ℕ} (hn : 0 < n) (ω : R) (f : R[X]) :
    (minusPart n ω f).natDegree < n :=
  natDegree_sum_C_mul_X_pow_lt hn (fun i ↦ (f.coeff i - f.coeff (i + n)) * ω ^ i)

/-- Even-index evaluation identity (`\label{fft2}`, `main.tex:215-226`): for `f.natDegree < 2 * n`
and `ω ^ n = -1`, `f(ω^(2 * k)) = f_p(ω^(2 * k))`. -/
theorem eval_even_pow_eq_plusPart {n : ℕ} {ω : R} (hω : ω ^ n = -1) {f : R[X]}
    (hf : f.natDegree < 2 * n) (k : ℕ) :
    f.eval (ω ^ (2 * k)) = (plusPart n f).eval (ω ^ (2 * k)) := by
  rw [Polynomial.eval_eq_sum_range' hf, two_mul, sum_range_add, plusPart, eval_sum_C_mul_X_pow,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hpow : (ω ^ (2 * k)) ^ n = 1 := by
    rw [← pow_mul, show 2 * k * n = n * (2 * k) by ring, pow_mul, hω, pow_mul, neg_one_sq,
      one_pow]
  rw [add_comm n j, pow_add, hpow, mul_one]
  ring

/-- Odd-index evaluation identity (`\label{fft2}`, `main.tex:215-226`): for `f.natDegree < 2 * n`
and `ω ^ n = -1`, `f(ω^(2 * k + 1)) = f_m(ω^(2 * k))`. -/
theorem eval_odd_pow_eq_minusPart {n : ℕ} {ω : R} (hω : ω ^ n = -1) {f : R[X]}
    (hf : f.natDegree < 2 * n) (k : ℕ) :
    f.eval (ω ^ (2 * k + 1)) = (minusPart n ω f).eval (ω ^ (2 * k)) := by
  rw [Polynomial.eval_eq_sum_range' hf, two_mul, sum_range_add, minusPart, eval_sum_C_mul_X_pow,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  have hpow : (ω ^ (2 * k + 1)) ^ n = -1 := by
    rw [← pow_mul, show (2 * k + 1) * n = n * (2 * k) + n by ring, pow_add, pow_mul, hω,
      pow_mul, neg_one_sq, one_pow, one_mul]
  rw [add_comm n j, pow_add (ω ^ (2 * k + 1)) j n, hpow, pow_add ω (2 * k) 1, mul_pow, pow_one]
  ring

/-! ### Algorithm 2.1 (`alg:fft1`) and Algorithm 2.2 (`alg:fft2`) -/

/-- **Algorithm 2.1** (`\label{alg:fft1}`, `main.tex:229-250`): Cooley–Tukey recursive FFT
evaluating a polynomial `f` of degree `< 2 ^ m` at `1, ω, …, ω ^ (2 ^ m - 1)`. -/
@[expose] noncomputable def fft1 : (m : ℕ) → R → R[X] → Fin (2 ^ m) → R
  | 0, _, f, _ => f.eval 1
  | m + 1, ω, f, j =>
      let fe := fft1 m (ω ^ 2) (evenPart (2 ^ m) f)
      let fo := fft1 m (ω ^ 2) (oddPart (2 ^ m) f)
      if h : (j : ℕ) < 2 ^ m then
        fe ⟨j, h⟩ + ω ^ (j : ℕ) * fo ⟨j, h⟩
      else
        let hlt : (j : ℕ) < 2 * 2 ^ m := by simpa [pow_succ'] using j.isLt
        fe ⟨(j : ℕ) - 2 ^ m, by omega⟩ - ω ^ ((j : ℕ) - 2 ^ m) * fo ⟨(j : ℕ) - 2 ^ m, by omega⟩

/-- **Algorithm 2.2** (`\label{alg:fft2}`, `main.tex:252-270`): Gentleman–Sande recursive FFT
evaluating a polynomial `f` of degree `< 2 ^ m` at `1, ω, …, ω ^ (2 ^ m - 1)`. -/
@[expose] noncomputable def fft2 : (m : ℕ) → R → R[X] → Fin (2 ^ m) → R
  | 0, _, f, _ => f.eval 1
  | m + 1, ω, f, j =>
      let fp := fft2 m (ω ^ 2) (plusPart (2 ^ m) f)
      let fm := fft2 m (ω ^ 2) (minusPart (2 ^ m) ω f)
      let hlt : (j : ℕ) < 2 * 2 ^ m := by simpa [pow_succ'] using j.isLt
      if (j : ℕ) % 2 = 0 then
        fp ⟨(j : ℕ) / 2, by omega⟩
      else
        fm ⟨(j : ℕ) / 2, by omega⟩

private theorem pow_two_step_neg_one {k : ℕ} {ω : R} (hneg : ω ^ (2 ^ k) = -1) :
    k = 0 ∨ (ω ^ 2) ^ (2 ^ (k - 1)) = -1 := by
  cases k with
  | zero => exact Or.inl rfl
  | succ r =>
    right
    rw [← pow_mul, show 2 * 2 ^ (r + 1 - 1) = 2 ^ (r + 1) by simp [pow_succ']]
    exact hneg

/-- Correctness of **Algorithm 2.1** over an arbitrary commutative ring
assuming `ω ^ (2 ^ (m - 1)) = -1` when `m ≥ 1`: `fft1 m ω f` equals `Cslib.dft` of the
coefficient vector of `f`. -/
theorem fft1_eq_dft_of_pow_neg_one (m : ℕ) :
    ∀ {ω : R}, (m = 0 ∨ ω ^ (2 ^ (m - 1)) = -1) →
      ∀ {f : R[X]}, f.natDegree < 2 ^ m →
        fft1 m ω f = Cslib.dft ω (fun i : Fin (2 ^ m) ↦ f.coeff i) := by
  induction m with
  | zero =>
    intro ω _ f hf
    funext j
    have hj0 : (j : ℕ) = 0 := by omega
    rw [Cslib.dft_coeff_eq_eval ω hf j, hj0, pow_zero]
    rfl
  | succ k ih =>
    intro ω hω f hf
    have hneg : ω ^ (2 ^ k) = -1 := by
      rcases hω with h0 | hneg
      · omega
      · simpa using hneg
    have hω2 := pow_two_step_neg_one hneg
    have hfe := ih hω2 (natDegree_evenPart_lt (pow_pos two_pos k) f)
    have hfo := ih hω2 (natDegree_oddPart_lt (pow_pos two_pos k) f)
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := pow_succ' 2 k
    funext j
    simp only [fft1, hfe, hfo]
    have hcoeff_e : (fun i : Fin (2 ^ k) ↦ (evenPart (2 ^ k) f).coeff i) =
        (fun i : Fin (2 ^ k) ↦ f.coeff (⟨2 * (i : ℕ), by omega⟩ : Fin (2 ^ (k + 1)))) := by
      funext i
      rw [coeff_evenPart, ite_eq_left i.isLt]
    have hcoeff_o : (fun i : Fin (2 ^ k) ↦ (oddPart (2 ^ k) f).coeff i) =
        (fun i : Fin (2 ^ k) ↦ f.coeff (⟨2 * (i : ℕ) + 1, by omega⟩ : Fin (2 ^ (k + 1)))) := by
      funext i
      rw [coeff_oddPart, ite_eq_left i.isLt]
    split_ifs with hj
    · rw [Cslib.dft_eq_add_of_lt hpow ω (fun i : Fin (2 ^ (k + 1)) ↦ f.coeff i) j hj,
        hcoeff_e, hcoeff_o]
    · have hjge : 2 ^ k ≤ (j : ℕ) := Nat.le_of_not_lt hj
      rw [Cslib.dft_eq_sub_of_le hpow hneg (fun i : Fin (2 ^ (k + 1)) ↦ f.coeff i) j hjge,
        hcoeff_e, hcoeff_o]

/-- Correctness of **Algorithm 2.1** (`\label{alg:fft1}`, `main.tex:229-250`): for a primitive
`2 ^ m`-th root of unity `ω` in a commutative domain `R` and `f.natDegree < 2 ^ m`,
`fft1 m ω f j = f.eval (ω ^ (j : ℕ))`. -/
theorem fft1_correct [IsDomain R] {m : ℕ} {ω : R} (hω : IsPrimitiveRoot ω (2 ^ m))
    {f : R[X]} (hf : f.natDegree < 2 ^ m) (j : Fin (2 ^ m)) :
    fft1 m ω f j = f.eval (ω ^ (j : ℕ)) := by
  have hcond : m = 0 ∨ ω ^ (2 ^ (m - 1)) = -1 := by
    cases m with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr hω.pow_two_pow_eq_neg_one
  rw [fft1_eq_dft_of_pow_neg_one m hcond hf, Cslib.dft_coeff_eq_eval ω hf j]

/-- Correctness of **Algorithm 2.2** over an arbitrary commutative ring
assuming `ω ^ (2 ^ (m - 1)) = -1` when `m ≥ 1`: `fft2 m ω f j = f.eval (ω ^ (j : ℕ))`. -/
theorem fft2_eq_eval_of_pow_neg_one (m : ℕ) :
    ∀ {ω : R}, (m = 0 ∨ ω ^ (2 ^ (m - 1)) = -1) →
      ∀ {f : R[X]}, f.natDegree < 2 ^ m →
        ∀ j : Fin (2 ^ m), fft2 m ω f j = f.eval (ω ^ (j : ℕ)) := by
  induction m with
  | zero =>
    intro ω _ f _ j
    have hj0 : (j : ℕ) = 0 := by omega
    rw [hj0, pow_zero]
    rfl
  | succ k ih =>
    intro ω hω f hf j
    have hneg : ω ^ (2 ^ k) = -1 := by
      rcases hω with h0 | hneg
      · omega
      · simpa using hneg
    have hω2 := pow_two_step_neg_one hneg
    have hfp := ih hω2 (natDegree_plusPart_lt (pow_pos two_pos k) f)
    have hfm := ih hω2 (natDegree_minusPart_lt (pow_pos two_pos k) ω f)
    have hf2 : f.natDegree < 2 * 2 ^ k := by rwa [← pow_succ']
    simp only [fft2]
    split_ifs with hpar
    · rw [hfp, ← pow_mul]
      have hdiv : 2 * ((j : ℕ) / 2) = (j : ℕ) := by omega
      rw [← eval_even_pow_eq_plusPart hneg hf2 ((j : ℕ) / 2), hdiv]
    · rw [hfm, ← pow_mul]
      have hdiv : 2 * ((j : ℕ) / 2) + 1 = (j : ℕ) := by omega
      rw [← eval_odd_pow_eq_minusPart hneg hf2 ((j : ℕ) / 2), hdiv]

/-- Correctness of **Algorithm 2.2** (`\label{alg:fft2}`, `main.tex:252-270`): for a primitive
`2 ^ m`-th root of unity `ω` in a commutative domain `R` and `f.natDegree < 2 ^ m`,
`fft2 m ω f j = f.eval (ω ^ (j : ℕ))`. -/
theorem fft2_correct [IsDomain R] {m : ℕ} {ω : R} (hω : IsPrimitiveRoot ω (2 ^ m))
    {f : R[X]} (hf : f.natDegree < 2 ^ m) (j : Fin (2 ^ m)) :
    fft2 m ω f j = f.eval (ω ^ (j : ℕ)) := by
  have hcond : m = 0 ∨ ω ^ (2 ^ (m - 1)) = -1 := by
    cases m with
    | zero => exact Or.inl rfl
    | succ k => exact Or.inr hω.pow_two_pow_eq_neg_one
  exact fft2_eq_eval_of_pow_neg_one m hcond hf j

/-- **Algorithm 2.1** and **Algorithm 2.2** compute the exact same DFT vector (`Cslib.dft`). -/
theorem fft1_eq_fft2 {m : ℕ} {ω : R} (hω : m = 0 ∨ ω ^ (2 ^ (m - 1)) = -1)
    {f : R[X]} (hf : f.natDegree < 2 ^ m) :
    fft1 m ω f = fft2 m ω f := by
  funext j
  rw [fft1_eq_dft_of_pow_neg_one m hω hf, Cslib.dft_coeff_eq_eval ω hf j,
    fft2_eq_eval_of_pow_neg_one m hω hf j]

end Papers.arxiv_2402_00675

end
