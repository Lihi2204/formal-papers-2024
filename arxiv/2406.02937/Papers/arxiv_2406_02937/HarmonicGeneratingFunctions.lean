module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kruchinin, Maria Y. Perminova,
   "Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan
   and Harmonic Numbers", arXiv:2406.02937, https://arxiv.org/abs/2406.02937. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Harmonic.Defs
public import Papers.arxiv_2406_02937.ConvolutionIdentity

/-!
# Generating Functions for Products of Generalized Fibonacci and Harmonic Numbers

This module formalizes Section 3 (lines 396–479) of Vladimir V. Kruchinin and Maria Y. Perminova,
*"Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan and
Harmonic Numbers"* (`arXiv:2406.02937v1`):

* The reciprocal sequence $r(0) = 0$, $r(n) = 1 / n$ ($n \ge 1$) (`recipSeq`) and its
  self-convolution identity (`main.tex:406`)
  $$p(n) = \sum_{i=1}^{n-1} \frac{1}{i (n - i)} = \frac{2}{n} H(n - 1).$$
* The harmonic-Fibonacci-Lucas convolution identity (`main.tex:401, 431`)
  $$\frac{2}{n} H(n - 1) F_{a,b}(n) =
    \sum_{i=1}^{n-1} \frac{L_{a,b}(i)}{i} \frac{F_{a,b}(n - i)}{n - i}.$$
* Formal power series $U_1(X), U_2(X), U_3(X), U_4(X), U_5(X), U_6(X) \in K\llbracket X \rrbracket$
  (`main.tex:411-478`), their formal derivative equations, and the rational-differential generating
  function relations for $H(n) F_{a,b}(n + 1)$, $H(n) F_{a,b}(n)$, and $H(n) F_{a,b}(n + j + 1)$.
* Real logarithmic closed-form expressions $U_1(x, a, b), \dots, U_5(x, a, b)$ (`main.tex:421-470`),
  their algebraic identities, and their exact evaluations at $a = 1, b = 1, x = 1 / 2$ (Fibonacci,
  OEIS A372199, `main.tex:455-462`) and $a = 2, b = 1, x = 1 / 3$ (Pell, OEIS A372210,
  `main.tex:465-470`).
-/

public section

namespace Papers.arxiv_2406_02937

open Finset PowerSeries

/-! ### Formal derivative on power series (`main.tex:421-436`) -/

section SeriesDeriv

variable {R : Type*} [CommRing R]

/-- Formal derivative
$\frac{d}{dX} \sum_{n=0}^\infty f_n X^n = \sum_{n=0}^\infty (n + 1) f_{n+1} X^n$
on formal power series $R\llbracket X \rrbracket$. -/
noncomputable def seriesDeriv (f : R⟦X⟧) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f

/-- Unapplied definitional unfolding for `seriesDeriv`. -/
theorem seriesDeriv_def (f : R⟦X⟧) :
    seriesDeriv f =
      PowerSeries.mk fun n ↦ ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f := by rfl

/-- Coefficient extraction $[X^n] f'(X) = (n + 1) [X^{n+1}] f(X)$. -/
@[simp]
theorem coeff_seriesDeriv (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (seriesDeriv f) = ((n + 1 : ℕ) : R) * PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

/-- Constant term $[X^0] f'(X) = [X^1] f(X)$. -/
@[simp]
theorem constantCoeff_seriesDeriv (f : R⟦X⟧) :
    PowerSeries.constantCoeff (seriesDeriv f) = PowerSeries.coeff 1 f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesDeriv]
  simp

/-- Coefficient extraction for the Euler operator $[X^n] (X f'(X)) = n [X^n] f(X)$
(`main.tex:435`). -/
@[simp]
theorem coeff_X_mul_seriesDeriv (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (X * seriesDeriv f) = (n : R) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_seriesDeriv]

/-- Leibniz product rule $(f g)' = f' g + f g'$ for `seriesDeriv` when the constant coefficients
of $f$ and $g$ vanish (`main.tex:435-440`). -/
theorem seriesDeriv_mul_of_coeff_zero (f g : R⟦X⟧)
    (hf : PowerSeries.coeff 0 f = 0) (hg : PowerSeries.coeff 0 g = 0) :
    seriesDeriv (f * g) = seriesDeriv f * g + f * seriesDeriv g := by
  ext n
  rw [coeff_seriesDeriv, map_add, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Nat.sub_self, hg, mul_zero, add_zero]
  rw [Finset.sum_range_succ' _ n, hf, zero_mul, add_zero]
  rw [Finset.sum_range_succ (fun k ↦ PowerSeries.coeff k (seriesDeriv f) *
    PowerSeries.coeff (n - k) g) n, Nat.sub_self, hg, mul_zero, add_zero]
  rw [Finset.sum_range_succ' (fun k ↦ PowerSeries.coeff k f *
    PowerSeries.coeff (n - k) (seriesDeriv g)) n, hf, zero_mul, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i < n := Finset.mem_range.mp hi
  have hsub : n + 1 - (i + 1) = n - i := Nat.succ_sub_succ n i
  have hsub2 : n - (i + 1) = n - i - 1 := rfl
  have hsub' : n - i - 1 + 1 = n - i := Nat.sub_add_cancel (by omega)
  rw [hsub, coeff_seriesDeriv, coeff_seriesDeriv, hsub2, hsub']
  have hcast : ((n + 1 : ℕ) : R) = ((i + 1 : ℕ) : R) + ((n - i : ℕ) : R) := by
    rw [← Nat.cast_add]
    congr 1
    omega
  linear_combination (PowerSeries.coeff (i + 1) f * PowerSeries.coeff (n - i) g) * hcast

end SeriesDeriv

/-! ### Reciprocal sequence and harmonic self-convolution (`main.tex:399-408`) -/

section Field

variable {K : Type*} [Field K]

/-- Reciprocal sequence $r(0) = 0$ and $r(n) = 1 / n$ for $n \ge 1$ (`main.tex:399`). -/
def recipSeq : ℕ → K
  | 0 => 0
  | n + 1 => ((n + 1 : ℕ) : K)⁻¹

/-- Unapplied definitional unfolding for `recipSeq`. -/
theorem recipSeq_def (n : ℕ) :
    (recipSeq n : K) = match n with | 0 => 0 | m + 1 => ((m + 1 : ℕ) : K)⁻¹ := by rfl

/-- Value of `recipSeq` at $0$. -/
@[simp]
theorem recipSeq_zero : (recipSeq 0 : K) = 0 := by rfl

/-- Value of `recipSeq` at $n + 1$. -/
@[simp]
theorem recipSeq_succ (n : ℕ) : (recipSeq (n + 1) : K) = ((n + 1 : ℕ) : K)⁻¹ := by rfl

/-- For $n \ge 1$, `recipSeq n = (n : K)⁻¹`. -/
theorem recipSeq_of_pos {n : ℕ} (hn : 1 ≤ n) : (recipSeq n : K) = (n : K)⁻¹ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- Formal power series $U_2(X, a, b) = \sum_{n=1}^\infty \frac{F_{a,b}(n)}{n} X^n$
(`main.tex:415`). -/
def genFibDivSeries (a b : K) : K⟦X⟧ :=
  weightedGenFibSeries a b recipSeq 1 0

/-- Unapplied definitional unfolding for `genFibDivSeries`. -/
theorem genFibDivSeries_def (a b : K) :
    genFibDivSeries a b = weightedGenFibSeries a b recipSeq 1 0 := by rfl

/-- Constant term $[X^0] U_2(X, a, b) = 0$. -/
@[simp]
theorem coeff_zero_genFibDivSeries (a b : K) :
    PowerSeries.coeff 0 (genFibDivSeries a b) = 0 := by
  simp [genFibDivSeries_def]

/-- Constant coefficient `constantCoeff (genFibDivSeries a b) = 0`. -/
@[simp]
theorem constantCoeff_genFibDivSeries (a b : K) :
    PowerSeries.constantCoeff (genFibDivSeries a b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_genFibDivSeries]

/-- Coefficient $[X^{n+1}] U_2(X, a, b) = \frac{F_{a,b}(n + 1)}{n + 1}$ (`main.tex:415`). -/
@[simp]
theorem coeff_succ_genFibDivSeries (a b : K) (n : ℕ) :
    PowerSeries.coeff (n + 1) (genFibDivSeries a b) =
      genFib a b (n + 1) / ((n + 1 : ℕ) : K) := by
  simp [genFibDivSeries_def, div_eq_inv_mul]

/-- Formal power series $U_3(X, a, b) = \sum_{n=1}^\infty \frac{L_{a,b}(n)}{n} X^n$
(`main.tex:418`). -/
def genLucasDivSeries (a b : K) : K⟦X⟧ :=
  weightedGenLucasSeries a b recipSeq 1 0

/-- Unapplied definitional unfolding for `genLucasDivSeries`. -/
theorem genLucasDivSeries_def (a b : K) :
    genLucasDivSeries a b = weightedGenLucasSeries a b recipSeq 1 0 := by rfl

/-- Constant term $[X^0] U_3(X, a, b) = 0$. -/
@[simp]
theorem coeff_zero_genLucasDivSeries (a b : K) :
    PowerSeries.coeff 0 (genLucasDivSeries a b) = 0 := by
  simp [genLucasDivSeries_def]

/-- Constant coefficient `constantCoeff (genLucasDivSeries a b) = 0`. -/
@[simp]
theorem constantCoeff_genLucasDivSeries (a b : K) :
    PowerSeries.constantCoeff (genLucasDivSeries a b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_genLucasDivSeries]

/-- Coefficient $[X^{n+1}] U_3(X, a, b) = \frac{L_{a,b}(n + 1)}{n + 1}$ (`main.tex:418`). -/
@[simp]
theorem coeff_succ_genLucasDivSeries (a b : K) (n : ℕ) :
    PowerSeries.coeff (n + 1) (genLucasDivSeries a b) =
      genLucas a b (n + 1) / ((n + 1 : ℕ) : K) := by
  simp [genLucasDivSeries_def, div_eq_inv_mul]

/-- Formal power series $U_1(X, a, b) = \sum_{n=1}^\infty \frac{2}{n} H(n - 1) F_{a,b}(n) X^n$
(`main.tex:411, 427, 431`). -/
def harmConvGenFibSeries (a b : K) : K⟦X⟧ :=
  convGenFibSeries a b recipSeq 1 0

/-- Unapplied definitional unfolding for `harmConvGenFibSeries`. -/
theorem harmConvGenFibSeries_def (a b : K) :
    harmConvGenFibSeries a b = convGenFibSeries a b recipSeq 1 0 := by rfl

/-- Product factorization $U_1(X, a, b) = U_2(X, a, b) U_3(X, a, b)$ (`main.tex:411`). -/
theorem harmConvGenFibSeries_eq_mul (a b : K) :
    harmConvGenFibSeries a b = genFibDivSeries a b * genLucasDivSeries a b :=
  convGenFibSeries_eq_mul a b recipSeq 1 0

/-- Constant term $[X^0] U_1(X, a, b) = 0$. -/
@[simp]
theorem coeff_zero_harmConvGenFibSeries (a b : K) :
    PowerSeries.coeff 0 (harmConvGenFibSeries a b) = 0 := by
  simp [harmConvGenFibSeries_def]

variable [CharZero K]

/-- Cast of `harmonic n` into a characteristic-zero field $K$ as a sum over `Finset.range n`. -/
theorem harmonic_cast_eq_sum_range (n : ℕ) :
    (harmonic n : K) = ∑ i ∈ range n, ((i + 1 : ℕ) : K)⁻¹ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Finset.sum_range_succ, ih]

/-- Partial-fraction harmonic identity (`main.tex:406`):
for all $n \ge 1$,
$$p(n) = \sum_{i=1}^{n-1} \frac{1}{i (n - i)} = \frac{2}{n} H(n - 1).$$ -/
theorem seqConv_recipSeq_of_pos {n : ℕ} (hn : 1 ≤ n) :
    seqConv (recipSeq (K := K)) n = (2 / (n : K)) * (harmonic (n - 1) : K) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [seqConv_def, Finset.sum_range_succ', recipSeq_zero, zero_mul, add_zero,
    Finset.sum_range_succ, Nat.sub_self, recipSeq_zero, mul_zero, add_zero, Nat.add_sub_cancel]
  have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [div_mul_eq_mul_div, eq_div_iff hm1, Finset.sum_mul]
  have hstep :
      (∑ i ∈ range m,
          (recipSeq (i + 1) : K) * recipSeq (m + 1 - (i + 1)) * ((m + 1 : ℕ) : K)) =
        ∑ i ∈ range m,
          (((i + 1 : ℕ) : K)⁻¹ + ((m - i : ℕ) : K)⁻¹) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hsub : m + 1 - (i + 1) = m - i := Nat.succ_sub_succ m i
    rw [hsub, recipSeq_succ, recipSeq_of_pos (by omega)]
    have hi_ne : ((i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmi_ne : ((m - i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hadd : ((i + 1 : ℕ) : K) + ((m - i : ℕ) : K) = ((m + 1 : ℕ) : K) := by
      exact_mod_cast (show (i + 1) + (m - i) = m + 1 by omega)
    rw [← hadd]
    field_simp [hi_ne, hmi_ne]
    ring
  rw [hstep, Finset.sum_add_distrib, ← harmonic_cast_eq_sum_range]
  have hrefl :
      (∑ i ∈ range m, ((m - i : ℕ) : K)⁻¹) = (harmonic m : K) := by
    rw [← Finset.sum_range_reflect, harmonic_cast_eq_sum_range]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    congr 2
    omega
  rw [hrefl]
  ring

/-- **Harmonic-Fibonacci-Lucas convolution identity** (`main.tex:401, 431`):
for all $a, b \in K$ and $n \ge 1$,
$$\frac{2}{n} H(n - 1) F_{a,b}(n) =
  \sum_{i=1}^{n-1} \frac{L_{a,b}(i)}{i} \frac{F_{a,b}(n - i)}{n - i}.$$ -/
theorem two_div_mul_harmonic_mul_genFib (a b : K) {n : ℕ} (hn : 1 ≤ n) :
    (2 / (n : K)) * (harmonic (n - 1) : K) * genFib a b n =
      ∑ i ∈ range (n - 1),
        (genLucas a b (i + 1) / ((i + 1 : ℕ) : K)) *
          (genFib a b (n - 1 - i) / ((n - 1 - i : ℕ) : K)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hthm := seqConv_mul_genFib a b (recipSeq (K := K)) 1 0 (m + 1)
  rw [one_mul, mul_zero, add_zero, seqConv_recipSeq_of_pos (by omega)] at hthm
  rw [hthm, Finset.sum_range_succ', recipSeq_zero, zero_mul, zero_mul, zero_mul, add_zero,
    Finset.sum_range_succ, Nat.sub_self, recipSeq_zero, mul_zero, zero_mul, add_zero,
    Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  have hsub : m + 1 - (i + 1) = m - i := Nat.succ_sub_succ m i
  rw [one_mul, one_mul, add_zero, add_zero, hsub, recipSeq_succ, recipSeq_of_pos (by omega)]
  ring

/-- Coefficient identity $[X^n] U_1(X, a, b) = \frac{2}{n} H(n - 1) F_{a,b}(n)$ for $n \ge 1$
(`main.tex:431`). -/
theorem coeff_harmConvGenFibSeries_of_pos (a b : K) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (harmConvGenFibSeries a b) =
      (2 / (n : K)) * (harmonic (n - 1) : K) * genFib a b n := by
  rw [harmConvGenFibSeries_def, coeff_convGenFibSeries, one_mul, mul_zero, add_zero,
    seqConv_recipSeq_of_pos hn]

/-- Coefficient of the formal derivative $[X^n] U_2'(X, a, b) = F_{a,b}(n + 1)$. -/
theorem coeff_seriesDeriv_genFibDivSeries (a b : K) (n : ℕ) :
    PowerSeries.coeff n (seriesDeriv (genFibDivSeries a b)) = genFib a b (n + 1) := by
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coeff_seriesDeriv, coeff_succ_genFibDivSeries, mul_div_cancel₀ _ hn]

/-- Constant coefficient $[X^0] U_2'(X, a, b) = 1$. -/
theorem constantCoeff_seriesDeriv_genFibDivSeries (a b : K) :
    PowerSeries.constantCoeff (seriesDeriv (genFibDivSeries a b)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesDeriv_genFibDivSeries,
    zero_add, genFib_one]

/-- Coefficient of the formal derivative $[X^n] U_3'(X, a, b) = L_{a,b}(n + 1)$. -/
theorem coeff_seriesDeriv_genLucasDivSeries (a b : K) (n : ℕ) :
    PowerSeries.coeff n (seriesDeriv (genLucasDivSeries a b)) = genLucas a b (n + 1) := by
  have hn : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coeff_seriesDeriv, coeff_succ_genLucasDivSeries, mul_div_cancel₀ _ hn]

/-- Constant coefficient $[X^0] U_3'(X, a, b) = a$. -/
theorem constantCoeff_seriesDeriv_genLucasDivSeries (a b : K) :
    PowerSeries.constantCoeff (seriesDeriv (genLucasDivSeries a b)) = a := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_seriesDeriv_genLucasDivSeries,
    zero_add, genLucas_one]

/-- Differential equation $(1 - a X - b X^2) U_2'(X, a, b) = 1$ in $K\llbracket X \rrbracket$
(`main.tex:421`). -/
theorem one_sub_mul_seriesDeriv_genFibDivSeries (a b : K) :
    (1 - C a * X - C b * X ^ 2) * seriesDeriv (genFibDivSeries a b) = 1 := by
  ext n
  rcases n with _ | _ | m
  · simp [sub_mul]
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_seriesDeriv_genFibDivSeries, genFib_two,
      mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_seriesDeriv_genFibDivSeries, genFib_one, sq, mul_assoc (C b), mul_assoc X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_seriesDeriv_genFibDivSeries,
      mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_seriesDeriv_genFibDivSeries, sq, mul_assoc (C b), mul_assoc X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_seriesDeriv_genFibDivSeries, show m + 1 + 1 + 1 = (m + 1) + 2 by omega,
      genFib_add_two, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring

/-- Differential equation $(1 - a X - b X^2) U_3'(X, a, b) = a + 2 b X$ in
$K\llbracket X \rrbracket$ (`main.tex:423, 438`). -/
theorem one_sub_mul_seriesDeriv_genLucasDivSeries (a b : K) :
    (1 - C a * X - C b * X ^ 2) * seriesDeriv (genLucasDivSeries a b) =
      C a + C (2 * b) * X := by
  ext n
  rcases n with _ | _ | m
  · simp [sub_mul]
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_seriesDeriv_genLucasDivSeries,
      genLucas_two, mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_seriesDeriv_genLucasDivSeries, genLucas_one, mul_assoc (C b), sq X, mul_assoc X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      map_add, PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    ring
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_seriesDeriv_genLucasDivSeries,
      mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      coeff_seriesDeriv_genLucasDivSeries, sq, mul_assoc (C b), mul_assoc X,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      coeff_seriesDeriv_genLucasDivSeries, show m + 1 + 1 + 1 = (m + 1) + 2 by omega,
      genLucas_add_two, map_add, PowerSeries.coeff_C_of_ne_zero (by omega),
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring

/-- Coefficient extraction identity $H(n - 1) F_{a,b}(n) = [X^n] \frac{X U_1'(X, a, b)}{2}$ for
$n \ge 1$ (`main.tex:435`). -/
theorem coeff_half_X_mul_seriesDeriv_harmConvGenFibSeries (a b : K) {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff n (C (1 / 2 : K) * (X * seriesDeriv (harmConvGenFibSeries a b))) =
      (harmonic (n - 1) : K) * genFib a b n := by
  have hn_ne : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [PowerSeries.coeff_C_mul, coeff_X_mul_seriesDeriv,
    coeff_harmConvGenFibSeries_of_pos a b hn]
  field_simp [hn_ne]

/-- Formal power series $U_4(X, a, b) = \sum_{n=0}^\infty H(n) F_{a,b}(n + 1) X^n$
(`main.tex:437-441`). -/
def harmGenFibSuccSeries (a b : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b (n + 1)

omit [CharZero K] in
/-- Unapplied definitional unfolding for `harmGenFibSuccSeries`. -/
theorem harmGenFibSuccSeries_def (a b : K) :
    harmGenFibSuccSeries a b =
      PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b (n + 1) := by rfl

omit [CharZero K] in
/-- Coefficient extraction $[X^n] U_4(X, a, b) = H(n) F_{a,b}(n + 1)$ (`main.tex:437`). -/
@[simp]
theorem coeff_harmGenFibSuccSeries (a b : K) (n : ℕ) :
    PowerSeries.coeff n (harmGenFibSuccSeries a b) =
      (harmonic n : K) * genFib a b (n + 1) :=
  PowerSeries.coeff_mk n _

/-- Derivative identity $U_4(X, a, b) = \frac{1}{2} U_1'(X, a, b)$ (`main.tex:435-438`). -/
theorem harmGenFibSuccSeries_eq_half_seriesDeriv (a b : K) :
    harmGenFibSuccSeries a b = C (1 / 2 : K) * seriesDeriv (harmConvGenFibSeries a b) := by
  ext n
  have hn_ne : ((n + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [coeff_harmGenFibSuccSeries, PowerSeries.coeff_C_mul, coeff_seriesDeriv,
    coeff_harmConvGenFibSeries_of_pos a b (n := n + 1) (by omega), Nat.add_sub_cancel]
  field_simp [hn_ne]

/-- Differential-rational identity for $U_4(X, a, b)$ (`main.tex:438-440`):
$$2 (1 - a X - b X^2) U_4(X, a, b) = (a + 2 b X) U_2(X, a, b) + U_3(X, a, b).$$ -/
theorem two_mul_one_sub_mul_harmGenFibSuccSeries (a b : K) :
    2 * (1 - C a * X - C b * X ^ 2) * harmGenFibSuccSeries a b =
      (C a + C (2 * b) * X) * genFibDivSeries a b + genLucasDivSeries a b := by
  have h2 : (2 : K⟦X⟧) * C (1 / 2 : K) = 1 := by
    have hC2 : (2 : K⟦X⟧) = C (2 : K) := by simp [map_ofNat]
    rw [hC2, ← map_mul]
    norm_num
  have hderiv : seriesDeriv (harmConvGenFibSeries a b) =
      seriesDeriv (genFibDivSeries a b) * genLucasDivSeries a b +
        genFibDivSeries a b * seriesDeriv (genLucasDivSeries a b) := by
    rw [harmConvGenFibSeries_eq_mul]
    exact seriesDeriv_mul_of_coeff_zero _ _
      (coeff_zero_genFibDivSeries a b) (coeff_zero_genLucasDivSeries a b)
  calc 2 * (1 - C a * X - C b * X ^ 2) * harmGenFibSuccSeries a b
    _ = (1 - C a * X - C b * X ^ 2) *
          ((2 * C (1 / 2 : K)) * seriesDeriv (harmConvGenFibSeries a b)) := by
        rw [harmGenFibSuccSeries_eq_half_seriesDeriv]
        ring
    _ = (1 - C a * X - C b * X ^ 2) * seriesDeriv (harmConvGenFibSeries a b) := by
        rw [h2, one_mul]
    _ = ((1 - C a * X - C b * X ^ 2) * seriesDeriv (genFibDivSeries a b)) *
          genLucasDivSeries a b +
        ((1 - C a * X - C b * X ^ 2) * seriesDeriv (genLucasDivSeries a b)) *
          genFibDivSeries a b := by
        rw [hderiv]
        ring
    _ = (C a + C (2 * b) * X) * genFibDivSeries a b + genLucasDivSeries a b := by
        rw [one_sub_mul_seriesDeriv_genFibDivSeries,
          one_sub_mul_seriesDeriv_genLucasDivSeries, one_mul, add_comm]

/-- Formal power series $U_5(X, a, b) = \sum_{n=0}^\infty H(n) F_{a,b}(n) X^n$
(`main.tex:442-453`). -/
def harmGenFibSeries (a b : K) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b n

omit [CharZero K] in
/-- Unapplied definitional unfolding for `harmGenFibSeries`. -/
theorem harmGenFibSeries_def (a b : K) :
    harmGenFibSeries a b = PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b n := by rfl

omit [CharZero K] in
/-- Coefficient extraction $[X^n] U_5(X, a, b) = H(n) F_{a,b}(n)$ (`main.tex:442`). -/
@[simp]
theorem coeff_harmGenFibSeries (a b : K) (n : ℕ) :
    PowerSeries.coeff n (harmGenFibSeries a b) = (harmonic n : K) * genFib a b n :=
  PowerSeries.coeff_mk n _

/-- Decomposition $H(n) F_{a,b}(n) = H(n - 1) F_{a,b}(n) + \frac{1}{n} F_{a,b}(n)$ for $n \ge 1$
(`main.tex:444`). -/
theorem harmonic_mul_genFib_of_pos (a b : K) {n : ℕ} (hn : 1 ≤ n) :
    (harmonic n : K) * genFib a b n =
      (harmonic (n - 1) : K) * genFib a b n + (1 / (n : K)) * genFib a b n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, Nat.add_sub_cancel,
    one_div]
  ring

omit [CharZero K] in
/-- Constant coefficient $[X^0] U_5(X, a, b) = 0$. -/
@[simp]
theorem constantCoeff_harmGenFibSeries (a b : K) :
    PowerSeries.constantCoeff (harmGenFibSeries a b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_harmGenFibSeries]
  simp

/-- Power series relation $U_5(X, a, b) = X U_4(X, a, b) + U_2(X, a, b)$ (`main.tex:448`). -/
theorem harmGenFibSeries_eq_X_mul_add (a b : K) :
    harmGenFibSeries a b = X * harmGenFibSuccSeries a b + genFibDivSeries a b := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    rw [coeff_harmGenFibSeries, map_add, PowerSeries.coeff_succ_X_mul,
      coeff_harmGenFibSuccSeries, coeff_succ_genFibDivSeries,
      harmonic_mul_genFib_of_pos a b (by omega), Nat.add_sub_cancel]
    ring

/-- Differential-rational identity for $U_5(X, a, b)$ (`main.tex:451-452`):
$$2 (1 - a X - b X^2) U_5(X, a, b) = (2 - a X) U_2(X, a, b) + X U_3(X, a, b).$$ -/
theorem two_mul_one_sub_mul_harmGenFibSeries (a b : K) :
    2 * (1 - C a * X - C b * X ^ 2) * harmGenFibSeries a b =
      (2 - C a * X) * genFibDivSeries a b + X * genLucasDivSeries a b := by
  have hU4 := two_mul_one_sub_mul_harmGenFibSuccSeries a b
  have hC2 : C (2 * b) = 2 * C b := by rw [map_mul, map_ofNat]
  rw [harmGenFibSeries_eq_X_mul_add]
  calc 2 * (1 - C a * X - C b * X ^ 2) * (X * harmGenFibSuccSeries a b + genFibDivSeries a b)
    _ = X * (2 * (1 - C a * X - C b * X ^ 2) * harmGenFibSuccSeries a b) +
          2 * (1 - C a * X - C b * X ^ 2) * genFibDivSeries a b := by ring
    _ = X * ((C a + C (2 * b) * X) * genFibDivSeries a b + genLucasDivSeries a b) +
          2 * (1 - C a * X - C b * X ^ 2) * genFibDivSeries a b := by rw [hU4]
    _ = (2 - C a * X) * genFibDivSeries a b + X * genLucasDivSeries a b := by
        rw [hC2]
        ring

omit [CharZero K] in
/-- Shifted product decomposition (`main.tex:473`):
$$H(n) F_{a,b}(n + j + 1) =
  F_{a,b}(j + 1) H(n) F_{a,b}(n + 1) + b F_{a,b}(j) H(n) F_{a,b}(n).$$ -/
theorem harmonic_mul_genFib_add_succ (a b : K) (n j : ℕ) :
    (harmonic n : K) * genFib a b (n + j + 1) =
      genFib a b (j + 1) * ((harmonic n : K) * genFib a b (n + 1)) +
        b * genFib a b j * ((harmonic n : K) * genFib a b n) := by
  have h := genFib_succ_add a b j n
  rw [show j + 1 + n = n + j + 1 by omega] at h
  rw [h]
  ring

/-- Formal power series $U_6(X, a, b, j) = \sum_{n=0}^\infty H(n) F_{a,b}(n + j + 1) X^n$
(`main.tex:471-478`). -/
def harmGenFibShiftSeries (a b : K) (j : ℕ) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b (n + j + 1)

omit [CharZero K] in
/-- Unapplied definitional unfolding for `harmGenFibShiftSeries`. -/
theorem harmGenFibShiftSeries_def (a b : K) (j : ℕ) :
    harmGenFibShiftSeries a b j =
      PowerSeries.mk fun n ↦ (harmonic n : K) * genFib a b (n + j + 1) := by rfl

omit [CharZero K] in
/-- Coefficient extraction $[X^n] U_6(X, a, b, j) = H(n) F_{a,b}(n + j + 1)$. -/
@[simp]
theorem coeff_harmGenFibShiftSeries (a b : K) (j n : ℕ) :
    PowerSeries.coeff n (harmGenFibShiftSeries a b j) =
      (harmonic n : K) * genFib a b (n + j + 1) :=
  PowerSeries.coeff_mk n _

omit [CharZero K] in
/-- Generating function decomposition for $H(n) F_{a,b}(n + j + 1)$ (`main.tex:473-478`,
matching the term-by-term identity `main.tex:473` where $U_4$ generates $H(n) F(n + 1)$ and
$U_5$ generates $H(n) F(n)$):
$$U_6(X, a, b, j) = F_{a,b}(j + 1) U_4(X, a, b) + b F_{a,b}(j) U_5(X, a, b).$$ -/
theorem harmGenFibShiftSeries_eq (a b : K) (j : ℕ) :
    harmGenFibShiftSeries a b j =
      C (genFib a b (j + 1)) * harmGenFibSuccSeries a b +
        C (b * genFib a b j) * harmGenFibSeries a b := by
  ext n
  rw [coeff_harmGenFibShiftSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_harmGenFibSuccSeries, coeff_harmGenFibSeries, harmonic_mul_genFib_add_succ]

/-- Disproof of the swapped $U_5, U_4$ labels in Equation (7) (`main.tex:477`):
at $a = 2, b = 1, j = 1, n = 1$, $[X^1] U_6 = H(1) F_{2,1}(3) = 5$, whereas
$[X^1](F_{2,1}(2) U_5 + F_{2,1}(1) U_4) =
  F_{2,1}(2) H(1) F_{2,1}(1) + F_{2,1}(1) H(1) F_{2,1}(2) = 4$. -/
theorem not_harmGenFibShiftSeries_eq_swapped :
    ¬ (∀ (a b : ℚ) (j : ℕ),
        harmGenFibShiftSeries a b j =
          C (genFib a b (j + 1)) * harmGenFibSeries a b +
            C (b * genFib a b j) * harmGenFibSuccSeries a b) := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) (h 2 1 1)
  rw [coeff_harmGenFibShiftSeries, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    coeff_harmGenFibSeries, coeff_harmGenFibSuccSeries] at h1
  rw [show 1 + 1 + 1 = 3 by rfl, show 1 + 1 = 2 by rfl, genFib_three, genFib_two, genFib_one,
    show harmonic 1 = 1 by simp [harmonic_succ]] at h1
  norm_num at h1

end Field

/-! ### Real analytic closed-form functions $U_1, \dots, U_5$ (`main.tex:421-470`) -/

section RealClosedForms

/-- Closed-form logarithmic expression for $U_2(x, a, b)$ (`main.tex:421-422`):
$$U_2(x, a, b) = \frac{1}{\sqrt{4 b + a^2}}
  \log\left(\frac{-\sqrt{4 b + a^2}\,x + a x - 2}{\sqrt{4 b + a^2}\,x + a x - 2}\right).$$ -/
noncomputable def U2ClosedForm (x a b : ℝ) : ℝ :=
  (1 / Real.sqrt (4 * b + a ^ 2)) *
    Real.log ((-Real.sqrt (4 * b + a ^ 2) * x + a * x - 2) /
      (Real.sqrt (4 * b + a ^ 2) * x + a * x - 2))

/-- Unapplied definitional unfolding for `U2ClosedForm`. -/
theorem U2ClosedForm_def (x a b : ℝ) :
    U2ClosedForm x a b =
      (1 / Real.sqrt (4 * b + a ^ 2)) *
        Real.log ((-Real.sqrt (4 * b + a ^ 2) * x + a * x - 2) /
          (Real.sqrt (4 * b + a ^ 2) * x + a * x - 2)) := by rfl

/-- Rewriting `U2ClosedForm` in terms of
$\log\left(\frac{2 - \sqrt{a^2 + 4 b}\,x - a x}{2 + \sqrt{a^2 + 4 b}\,x - a x}\right)$
(`main.tex:427, 438, 451`). -/
theorem U2ClosedForm_eq_neg_log (x a b : ℝ) :
    U2ClosedForm x a b =
      -(1 / Real.sqrt (a ^ 2 + 4 * b)) *
        Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
          (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) := by
  rw [U2ClosedForm_def, show 4 * b + a ^ 2 = a ^ 2 + 4 * b by ring]
  have hfrac :
      (-Real.sqrt (a ^ 2 + 4 * b) * x + a * x - 2) /
          (Real.sqrt (a ^ 2 + 4 * b) * x + a * x - 2) =
        ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
          (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x))⁻¹ := by
    rw [inv_div]
    have hnum : -Real.sqrt (a ^ 2 + 4 * b) * x + a * x - 2 =
        -(2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x) := by ring
    have hden : Real.sqrt (a ^ 2 + 4 * b) * x + a * x - 2 =
        -(2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) := by ring
    rw [hnum, hden, neg_div_neg_eq]
  rw [hfrac, Real.log_inv]
  ring

/-- Closed-form logarithmic expression for $U_3(x, a, b)$ (`main.tex:423`):
$$U_3(x, a, b) = -\log(1 - a x - b x^2).$$ -/
noncomputable def U3ClosedForm (x a b : ℝ) : ℝ :=
  -Real.log (1 - a * x - b * x ^ 2)

/-- Unapplied definitional unfolding for `U3ClosedForm`. -/
theorem U3ClosedForm_def (x a b : ℝ) :
    U3ClosedForm x a b = -Real.log (1 - a * x - b * x ^ 2) := by rfl

/-- Closed-form logarithmic expression for $U_1(x, a, b)$ (`main.tex:427`):
$$U_1(x, a, b) = \frac{1}{\sqrt{a^2 + 4 b}}
  \log\left(\frac{2 - \sqrt{a^2 + 4 b}\,x - a x}{2 + \sqrt{a^2 + 4 b}\,x - a x}\right)
  \log(1 - a x - b x^2).$$ -/
noncomputable def U1ClosedForm (x a b : ℝ) : ℝ :=
  (1 / Real.sqrt (a ^ 2 + 4 * b)) *
    Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
      (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) *
    Real.log (1 - a * x - b * x ^ 2)

/-- Unapplied definitional unfolding for `U1ClosedForm`. -/
theorem U1ClosedForm_def (x a b : ℝ) :
    U1ClosedForm x a b =
      (1 / Real.sqrt (a ^ 2 + 4 * b)) *
        Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
          (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) *
        Real.log (1 - a * x - b * x ^ 2) := by rfl

/-- Product identity $U_1(x, a, b) = U_2(x, a, b) U_3(x, a, b)$ for the closed-form functions
(`main.tex:411, 427`). -/
theorem U1ClosedForm_eq_mul (x a b : ℝ) :
    U1ClosedForm x a b = U2ClosedForm x a b * U3ClosedForm x a b := by
  rw [U1ClosedForm_def, U2ClosedForm_eq_neg_log, U3ClosedForm_def]
  ring

/-- Literal closed-form expression printed for $U_4(x, a, b)$ in `main.tex:438-440`, which omits
the leading minus sign (so it equals $-U_4(x, a, b)$):
$$\frac{(a + 2 b x)
    \log\left(\frac{2 - \sqrt{a^2 + 4 b}\,x - a x}{2 + \sqrt{a^2 + 4 b}\,x - a x}\right) +
    \sqrt{a^2 + 4 b}\,\log(1 - a x - b x^2)}{2 \sqrt{a^2 + 4 b}\,(1 - a x - b x^2)}.$$ -/
noncomputable def U4ClosedFormLiteral (x a b : ℝ) : ℝ :=
  ((a + 2 * b * x) *
      Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
        (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) +
    Real.sqrt (a ^ 2 + 4 * b) * Real.log (1 - a * x - b * x ^ 2)) /
    (2 * Real.sqrt (a ^ 2 + 4 * b) * (1 - a * x - b * x ^ 2))

/-- Unapplied definitional unfolding for `U4ClosedFormLiteral`. -/
theorem U4ClosedFormLiteral_def (x a b : ℝ) :
    U4ClosedFormLiteral x a b =
      ((a + 2 * b * x) *
          Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
            (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) +
        Real.sqrt (a ^ 2 + 4 * b) * Real.log (1 - a * x - b * x ^ 2)) /
        (2 * Real.sqrt (a ^ 2 + 4 * b) * (1 - a * x - b * x ^ 2)) := by rfl

/-- Corrected closed-form logarithmic expression for $U_4(x, a, b)$ (restoring the leading minus
sign omitted in `main.tex:438-440`):
$$U_4(x, a, b) = -\frac{(a + 2 b x)
    \log\left(\frac{2 - \sqrt{a^2 + 4 b}\,x - a x}{2 + \sqrt{a^2 + 4 b}\,x - a x}\right) +
    \sqrt{a^2 + 4 b}\,\log(1 - a x - b x^2)}{2 \sqrt{a^2 + 4 b}\,(1 - a x - b x^2)}.$$ -/
noncomputable def U4ClosedForm (x a b : ℝ) : ℝ :=
  -U4ClosedFormLiteral x a b

/-- Unapplied definitional unfolding for `U4ClosedForm`. -/
theorem U4ClosedForm_def (x a b : ℝ) :
    U4ClosedForm x a b = -U4ClosedFormLiteral x a b := by rfl

/-- Relation between `U4ClosedForm`, `U2ClosedForm`, and `U3ClosedForm` when $a^2 + 4 b > 0$
(`main.tex:435-440`, matching $2 (1 - a X - b X^2) U_4 = (a + 2 b X) U_2 + U_3$). -/
theorem U4ClosedForm_eq_U2_U3 (x a b : ℝ) (hdisc : 0 < a ^ 2 + 4 * b) :
    U4ClosedForm x a b =
      ((a + 2 * b * x) * U2ClosedForm x a b + U3ClosedForm x a b) /
        (2 * (1 - a * x - b * x ^ 2)) := by
  have hs : Real.sqrt (a ^ 2 + 4 * b) ≠ 0 := Real.sqrt_ne_zero'.mpr hdisc
  rw [U4ClosedForm_def, U4ClosedFormLiteral_def, U2ClosedForm_eq_neg_log, U3ClosedForm_def,
    show 2 * Real.sqrt (a ^ 2 + 4 * b) * (1 - a * x - b * x ^ 2) =
      Real.sqrt (a ^ 2 + 4 * b) * (2 * (1 - a * x - b * x ^ 2)) by ring,
    div_mul_eq_div_div, add_div, mul_div_cancel_left₀ _ hs]
  ring

/-- The literal expression `U4ClosedFormLiteral` printed at `main.tex:438-440` equals
$-U_4(x, a, b)$. -/
theorem U4ClosedFormLiteral_eq_neg_U2_U3 (x a b : ℝ) (hdisc : 0 < a ^ 2 + 4 * b) :
    U4ClosedFormLiteral x a b =
      -(((a + 2 * b * x) * U2ClosedForm x a b + U3ClosedForm x a b) /
        (2 * (1 - a * x - b * x ^ 2))) := by
  rw [← U4ClosedForm_eq_U2_U3 x a b hdisc, U4ClosedForm_def, neg_neg]

/-- Closed-form logarithmic expression for $U_5(x, a, b)$ (`main.tex:451-452`):
$$U_5(x, a, b) = -\frac{\frac{2 - a x}{\sqrt{4 b + a^2}}
  \log\left(\frac{2 - \sqrt{a^2 + 4 b}\,x - a x}{2 + \sqrt{a^2 + 4 b}\,x - a x}\right) +
  x \log(1 - a x - b x^2)}{2 (1 - a x - b x^2)}.$$ -/
noncomputable def U5ClosedForm (x a b : ℝ) : ℝ :=
  -(((2 - a * x) / Real.sqrt (4 * b + a ^ 2)) *
      Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
        (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) +
      x * Real.log (1 - a * x - b * x ^ 2)) /
    (2 * (1 - a * x - b * x ^ 2))

/-- Unapplied definitional unfolding for `U5ClosedForm`. -/
theorem U5ClosedForm_def (x a b : ℝ) :
    U5ClosedForm x a b =
      -(((2 - a * x) / Real.sqrt (4 * b + a ^ 2)) *
          Real.log ((2 - Real.sqrt (a ^ 2 + 4 * b) * x - a * x) /
            (2 + Real.sqrt (a ^ 2 + 4 * b) * x - a * x)) +
          x * Real.log (1 - a * x - b * x ^ 2)) /
        (2 * (1 - a * x - b * x ^ 2)) := by rfl

/-- Decomposition of `U5ClosedForm` in terms of `U2ClosedForm` and `U3ClosedForm`
(`main.tex:448-452`):
$$U_5(x, a, b) = \frac{(2 - a x) U_2(x, a, b) + x U_3(x, a, b)}{2 (1 - a x - b x^2)}.$$ -/
theorem U5ClosedForm_eq_U2_U3 (x a b : ℝ) :
    U5ClosedForm x a b =
      ((2 - a * x) * U2ClosedForm x a b + x * U3ClosedForm x a b) /
        (2 * (1 - a * x - b * x ^ 2)) := by
  rw [U5ClosedForm_def, U2ClosedForm_eq_neg_log, U3ClosedForm_def,
    show 4 * b + a ^ 2 = a ^ 2 + 4 * b by ring]
  ring

/-- Standard Fibonacci ($a = 1, b = 1$) specialization of $U_5(x, 1, 1)$ (`main.tex:455-456`):
$$U_5(x, 1, 1) =
  \frac{5 x \log(1 - x - x^2) +
    \sqrt{5} (2 - x) \log\left(-\frac{(\sqrt{5} + 1) x - 2}{(\sqrt{5} - 1) x + 2}\right)}{
    10 (x^2 + x - 1)}.$$ -/
theorem U5ClosedForm_one_one (x : ℝ) :
    U5ClosedForm x 1 1 =
      (5 * x * Real.log (1 - x - x ^ 2) +
        Real.sqrt 5 * (2 - x) *
          Real.log (-(((Real.sqrt 5 + 1) * x - 2) / ((Real.sqrt 5 - 1) * x + 2)))) /
        (10 * (x ^ 2 + x - 1)) := by
  rw [U5ClosedForm_def, show (4 : ℝ) * 1 + 1 ^ 2 = 5 by ring,
    show (1 : ℝ) ^ 2 + 4 * 1 = 5 by ring]
  have h5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h5_ne : Real.sqrt 5 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have harg : (2 - Real.sqrt 5 * x - 1 * x) / (2 + Real.sqrt 5 * x - 1 * x) =
      -(((Real.sqrt 5 + 1) * x - 2) / ((Real.sqrt 5 - 1) * x + 2)) := by
    rw [← neg_div, show -((Real.sqrt 5 + 1) * x - 2) = 2 - Real.sqrt 5 * x - 1 * x by ring,
      show (Real.sqrt 5 - 1) * x + 2 = 2 + Real.sqrt 5 * x - 1 * x by ring]
  rw [harg]
  have hdiv : (2 - 1 * x) / Real.sqrt 5 = Real.sqrt 5 * (2 - x) / 5 := by
    rw [eq_div_iff (by norm_num), div_mul_eq_mul_div, div_eq_iff h5_ne]
    calc (2 - 1 * x) * 5
      _ = (2 - x) * (Real.sqrt 5 * Real.sqrt 5) := by rw [h5]; ring
      _ = Real.sqrt 5 * (2 - x) * Real.sqrt 5 := by ring
  rw [hdiv, show 10 * (x ^ 2 + x - 1) = (1 - x - x ^ 2) * (-10) by ring,
    show 2 * (1 - 1 * x - 1 * x ^ 2) = (1 - x - x ^ 2) * 2 by ring,
    show 1 - 1 * x - 1 * x ^ 2 = 1 - x - x ^ 2 by ring,
    div_mul_eq_div_div, div_mul_eq_div_div]
  ring

/-- Evaluation of the Fibonacci-harmonic generating function $U_5(1 / 2, 1, 1)$ at $x = 1 / 2$
(`main.tex:460-462`, OEIS A372199):
$$U_5\left(\frac{1}{2}, 1, 1\right) =
  \frac{3}{\sqrt{5}} \log\left(\frac{3 + \sqrt{5}}{3 - \sqrt{5}}\right) + \log 4.$$ -/
theorem U5ClosedForm_half_one_one :
    U5ClosedForm (1 / 2) 1 1 =
      (3 / Real.sqrt 5) * Real.log ((3 + Real.sqrt 5) / (3 - Real.sqrt 5)) + Real.log 4 := by
  rw [U5ClosedForm_def, show (4 : ℝ) * 1 + 1 ^ 2 = 5 by ring,
    show (1 : ℝ) ^ 2 + 4 * 1 = 5 by ring,
    show (1 : ℝ) - 1 * (1 / 2) - 1 * (1 / 2) ^ 2 = 4⁻¹ by ring,
    Real.log_inv]
  have hfrac :
      (2 - Real.sqrt 5 * (1 / 2) - 1 * (1 / 2)) /
          (2 + Real.sqrt 5 * (1 / 2) - 1 * (1 / 2)) =
        ((3 + Real.sqrt 5) / (3 - Real.sqrt 5))⁻¹ := by
    rw [inv_div]
    have hnum : 2 - Real.sqrt 5 * (1 / 2) - 1 * (1 / 2) = (3 - Real.sqrt 5) / 2 := by ring
    have hden : 2 + Real.sqrt 5 * (1 / 2) - 1 * (1 / 2) = (3 + Real.sqrt 5) / 2 := by ring
    rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num)]
  rw [hfrac, Real.log_inv]
  ring

/-- Pell ($a = 2, b = 1$) specialization of $U_5(x, 2, 1)$ (`main.tex:465-466`):
$$U_5(x, 2, 1) =
  \frac{2 x \log(1 - 2 x - x^2) +
    \sqrt{2} (1 - x) \log\left(\frac{1 - (\sqrt{2} + 1) x}{1 + (\sqrt{2} - 1) x}\right)}{
    4 (x^2 + 2 x - 1)}.$$ -/
theorem U5ClosedForm_two_one (x : ℝ) :
    U5ClosedForm x 2 1 =
      (2 * x * Real.log (1 - 2 * x - x ^ 2) +
        Real.sqrt 2 * (1 - x) *
          Real.log ((1 - (Real.sqrt 2 + 1) * x) / (1 + (Real.sqrt 2 - 1) * x))) /
        (4 * (x ^ 2 + 2 * x - 1)) := by
  rw [U5ClosedForm_def, show (4 : ℝ) * 1 + 2 ^ 2 = 8 by ring,
    show (2 : ℝ) ^ 2 + 4 * 1 = 8 by ring]
  have hsqrt8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  rw [hsqrt8]
  have harg : (2 - 2 * Real.sqrt 2 * x - 2 * x) / (2 + 2 * Real.sqrt 2 * x - 2 * x) =
      (1 - (Real.sqrt 2 + 1) * x) / (1 + (Real.sqrt 2 - 1) * x) := by
    have hnum : 2 - 2 * Real.sqrt 2 * x - 2 * x = 2 * (1 - (Real.sqrt 2 + 1) * x) := by ring
    have hden : 2 + 2 * Real.sqrt 2 * x - 2 * x = 2 * (1 + (Real.sqrt 2 - 1) * x) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]
  rw [harg]
  have hdiv : (2 - 2 * x) / (2 * Real.sqrt 2) = Real.sqrt 2 * (1 - x) / 2 := by
    rw [show 2 - 2 * x = 2 * (1 - x) by ring, mul_div_mul_left _ _ (by norm_num),
      eq_div_iff (by norm_num), div_mul_eq_mul_div, div_eq_iff h2_ne]
    calc (1 - x) * 2
      _ = (1 - x) * (Real.sqrt 2 * Real.sqrt 2) := by rw [h2]
      _ = Real.sqrt 2 * (1 - x) * Real.sqrt 2 := by ring
  rw [hdiv, show 4 * (x ^ 2 + 2 * x - 1) = (1 - 2 * x - x ^ 2) * (-4) by ring,
    show 2 * (1 - 2 * x - 1 * x ^ 2) = (1 - 2 * x - x ^ 2) * 2 by ring,
    show 1 - 2 * x - 1 * x ^ 2 = 1 - 2 * x - x ^ 2 by ring,
    div_mul_eq_div_div, div_mul_eq_div_div]
  ring

/-- Evaluation of the Pell-harmonic generating function $U_5(1 / 3, 2, 1)$ at $x = 1 / 3$
(`main.tex:469-470`, OEIS A372210):
$$U_5\left(\frac{1}{3}, 2, 1\right) =
  -\frac{3}{4} \left(\sqrt{2} \log\left(\frac{2 - \sqrt{2}}{2 + \sqrt{2}}\right) +
    \log\left(\frac{2}{9}\right)\right).$$ -/
theorem U5ClosedForm_third_two_one :
    U5ClosedForm (1 / 3) 2 1 =
      -(3 / 4) *
        (Real.sqrt 2 * Real.log ((2 - Real.sqrt 2) / (2 + Real.sqrt 2)) +
          Real.log (2 / 9)) := by
  rw [U5ClosedForm_two_one,
    show (1 : ℝ) - 2 * (1 / 3) - (1 / 3) ^ 2 = 2 / 9 by ring,
    show ((1 / 3 : ℝ) ^ 2 + 2 * (1 / 3) - 1) = -(2 / 9) by ring]
  have harg :
      (1 - (Real.sqrt 2 + 1) * (1 / 3)) / (1 + (Real.sqrt 2 - 1) * (1 / 3)) =
        (2 - Real.sqrt 2) / (2 + Real.sqrt 2) := by
    have hnum : 1 - (Real.sqrt 2 + 1) * (1 / 3) = (2 - Real.sqrt 2) / 3 := by ring
    have hden : 1 + (Real.sqrt 2 - 1) * (1 / 3) = (2 + Real.sqrt 2) / 3 := by ring
    rw [hnum, hden, div_div_div_cancel_right₀ (by norm_num)]
  rw [harg]
  ring

end RealClosedForms

end Papers.arxiv_2406_02937
