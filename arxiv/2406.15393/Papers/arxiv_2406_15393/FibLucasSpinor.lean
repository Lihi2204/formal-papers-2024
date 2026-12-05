module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selime Beyza Özçevik, Abdullah Dertli,
   Savaş Karaahmetoğlu, "Fibonacci-Lucas Spinors Obtained from Hybrid Numbers", arXiv:2406.15393
   (v1), https://arxiv.org/abs/2406.15393v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2406_15393.HybridSpinor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hybrid Fibonacci and Lucas Spinors

This module formalizes Section 4 of Selime Beyza Özçevik, Abdullah Dertli, and
Savaş Karaahmetoğlu, *"Fibonacci-Lucas Spinors Obtained from Hybrid Numbers"*
(`arXiv:2406.15393v1`), building on `Nat.fib` (`Mathlib.Data.Nat.Fib.Basic`), `Nat.lucas`
(`PaperLib.Data.Nat.Zeckendorf`), `QuaternionAlgebra.HybridNumber`, and `HybridSpinor`.

## Main declarations

* `Papers.arxiv_2406_15393.hybridFib`, `Papers.arxiv_2406_15393.fibSpinor`,
  `Papers.arxiv_2406_15393.fibSpinor_add_two`: the $n$-th hybrid Fibonacci number $HF_n$,
  hybrid Fibonacci spinor $FSH_n = \chi(HF_n)$, and three-term recurrence.
* `Papers.arxiv_2406_15393.conjFibSpinor`, `Papers.arxiv_2406_15393.hypConjFibSpinor`,
  `Papers.arxiv_2406_15393.spinorConjFibSpinor`, `Papers.arxiv_2406_15393.mateFibSpinor`:
  the four conjugate and mate spinors of Definition 4.1 ($\overline{FSH_n}$, $FSH_n^*$,
  $\widetilde{FSH_n}$, $F\check{S}H_n$), together with the four identities of Corollary 4.2.
* `Papers.arxiv_2406_15393.fibSpinor_binet`: Theorem 4.3 (Binet formula for $FSH_n$ over `ℝ`).
* `Papers.arxiv_2406_15393.fibSpinorSeries_mul_denom`,
  `Papers.arxiv_2406_15393.hasSum_fibSpinor`: Theorem 4.4 (formal power series and analytic
  generating functions for $FSH_n$).
* `Papers.arxiv_2406_15393.fibSpinorMatrix`,
  `Papers.arxiv_2406_15393.det_fibSpinorMatrix`: Theorem 4.5 (Cassini determinant formula
  $\det(Q_n) = 2 F_n^2 - F_{2n+5}$).
* `Papers.arxiv_2406_15393.hybridLucas`, `Papers.arxiv_2406_15393.lucasSpinor`,
  `Papers.arxiv_2406_15393.lucasSpinor_binet`,
  `Papers.arxiv_2406_15393.lucasSpinorSeries_mul_denom`,
  `Papers.arxiv_2406_15393.hasSum_lucasSpinor`: hybrid Lucas spinors $LSH_n$, Theorem 4.6
  (Binet formula), and Theorem 4.7 (generating function).
* `Papers.arxiv_2406_15393.fibSpinor_add_two_sub_sub_two`,
  `Papers.arxiv_2406_15393.five_smul_fibSpinor_add_lucasSpinor`: Theorem 4.8.
* `Papers.arxiv_2406_15393.lucas_smul_fibSpinor_add`,
  `Papers.arxiv_2406_15393.fib_smul_fibSpinor_add`: Theorem 4.9.

## Source correspondence

* `Manuscript.tex` Section 4 (lines 203–503):
  - Definition of $HF_n$, $FSH_n$, and recurrence (lines 216–235): `hybridFib`, `fibSpinor`,
    `fibSpinor_add_two`.
  - Definition (lines 236–274): `conjFibSpinor`, `hypConjFibSpinor`, `spinorConjFibSpinor`,
    `mateFibSpinor`.
  - Corollary (lines 276–297): `fibSpinor_add_conjFibSpinor`, `fibSpinor_add_hypConjFibSpinor`,
    `fibSpinor_add_mateFibSpinor`, `hUnit_smul_spinorConjFibSpinor`.
  - Theorem (lines 300–313): `fibSpinor_binet`.
  - Theorem (lines 335–344): `fibSpinorSeries_mul_denom`, `hasSum_fibSpinor`.
  - Theorem (lines 384–398): `fibSpinorMatrix`, `det_fibSpinorMatrix`.
  - Definition of $HL_n$, $LSH_n$, and Theorems (lines 401–441): `hybridLucas`, `lucasSpinor`,
    `lucasSpinor_binet`, `lucasSpinorSeries_mul_denom`, `hasSum_lucasSpinor`.
  - Theorem (lines 443–449): `fibSpinor_add_two_sub_sub_two`,
    `five_smul_fibSpinor_add_lucasSpinor`.
  - Theorem (lines 464–470): `lucas_smul_fibSpinor_add`, `fib_smul_fibSpinor_add`.

## Formalization Notes

* Line 226 labels $FSH_n$ as `\overline{FSH_n}`, whereas line 243 defines `\overline{FSH_n}` as
  $\chi(\overline{HF_n})$.
* Line 261 writes $F_{n+3} + h(F_{n+1} - F_{n+2})$ for the second component of
  $\widetilde{FSH_n} = h H \overline{FSH_n}$; expanding $h H \overline{FSH_n}$ gives
  $F_{n+3} + h(F_{n+2} - F_{n+1})$, which is required for Corollary 4.2(iv)
  $h \widetilde{FSH_n} = -F\check{S}H_n$. Similarly, line 270 writes
  $(F_{n+2} - F_{n+1}) - h F_{n+3}$ for the second entry of $F\check{S}H_n = -H \overline{FSH_n}$,
  whereas expanding $-H \overline{FSH_n}$ gives
  $(F_{n+1} - F_{n+2}) - h F_{n+3} = -F_n - h F_{n+3}$
  (giving $FSH_n + F\check{S}H_n = 2 [h F_{n+2}, 0]^T$ in Corollary 4.2(iii)).
* Line 326 of the proof of Theorem 4.3 writes $2 + (3\sqrt{5})h$ instead of $2 + (3 + \sqrt{5})h$;
  the theorem statement on lines 304–310 is exact.
* Lines 339–342 and 433–439 omit the factor of $x$ on the $n=1$ term when shifting the
  generating series, giving numerator $[1 + h(3 - x), 1 + h(5 - 2x)]^T$ instead of
  $FSH_0 + (FSH_1 - FSH_0)x = [x + h(1 + x), x + h(2 + x)]^T$ for $FSH_n$, and
  $LSH_0 + LSH_1 - x LSH_0$ instead of $LSH_0 + (LSH_1 - LSH_0)x = [2 - x + h(3 + x),
  2 - x + h(4 + 3x)]^T$ for $LSH_n$.
* Lines 421 and 424 omit a `+` sign and `2 + h(...)` in the Binet coefficients of $LSH_n$,
  writing $(2 + h(3\sqrt{5}))/2$ and $(3 - \sqrt{5} h)/2$ instead of
  $(2 + h(3 + \sqrt{5}))/2$ and $(2 + h(3 - \sqrt{5}))/2$.
-/

@[expose] public section

namespace Papers.arxiv_2406_15393

open QuaternionAlgebra HybridNumber
open scoped Matrix

/-! ### 1. Fibonacci and Lucas scalar identities -/

section ScalarIdentities

/-- Difference of shifted Fibonacci numbers: $F_{n+2} - F_{n-2} = L_n$ for $n \ge 2$. -/
theorem fib_add_two_sub_sub_two {n : ℕ} (hn : 2 ≤ n) :
    (Nat.fib (n + 2) : ℤ) - (Nat.fib (n - 2) : ℤ) = (Nat.lucas n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : Nat.fib (2 + m + 2) = Nat.fib (m + 1) + 2 * Nat.fib (m + 2) := by
    rw [show 2 + m + 2 = (m + 2) + 2 by omega, Nat.fib_add_two (n := m + 2),
      show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1),
      show m + 1 + 1 = m + 2 by omega, Nat.fib_add_two (n := m)]
    omega
  have h2 : Nat.lucas (2 + m) = Nat.fib (m + 1) + Nat.fib (m + 3) := by
    rw [show 2 + m = (m + 1) + 1 by omega]
    exact Nat.lucas_succ_eq_fib_add_fib_add_two (m + 1)
  have h3 : Nat.fib (m + 3) = Nat.fib (m + 2) + Nat.fib (m + 1) := by
    rw [show m + 3 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1),
      show m + 1 + 1 = m + 2 by omega]
    omega
  have hsub : 2 + m - 2 = m := by omega
  have h4 : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two (n := m)
  rw [hsub]
  omega

/-- Linear relation $5 F_n + L_n = 2 L_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem five_mul_fib_add_lucas (n : ℕ) :
    5 * Nat.fib n + Nat.lucas n = 2 * Nat.lucas (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Nat.fib_one, Nat.lucas_one, show (1 + 1 : ℕ) = 2 from rfl, Nat.lucas_two]
  | more n ih0 ih1 =>
    rw [Nat.fib_add_two, Nat.lucas_add_two, show n + 2 + 1 = (n + 1) + 2 by omega,
      Nat.lucas_add_two]
    omega

/-- Convolution identity $L_{n+1} F_k + L_n F_{k-1} = L_{n+k}$ for $n \ge 0$ and $k \ge 1$. -/
theorem lucas_mul_fib_add {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Nat.lucas (n + 1) * Nat.fib k + Nat.lucas n * Nat.fib (k - 1) = Nat.lucas (n + k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  rw [show 1 + m - 1 = m by omega]
  induction m using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [show 1 + 1 = 2 by omega, Nat.fib_two, Nat.fib_one, Nat.lucas_add_two]
    ring
  | more m ih0 ih1 =>
    rw [show 1 + (m + 2) = (1 + m) + 2 by omega, Nat.fib_add_two (n := 1 + m),
      Nat.fib_add_two (n := m), show n + (1 + m + 2) = (n + (1 + m)) + 2 by omega,
      Nat.lucas_add_two]
    have h1 : n + (1 + (m + 1)) = (n + (1 + m)) + 1 := by omega
    have h2 : 1 + (m + 1) = 1 + m + 1 := by omega
    rw [h1, h2] at ih1
    calc
      Nat.lucas (n + 1) * (Nat.fib (1 + m) + Nat.fib (1 + m + 1)) +
          Nat.lucas n * (Nat.fib m + Nat.fib (m + 1))
        = (Nat.lucas (n + 1) * Nat.fib (1 + m) + Nat.lucas n * Nat.fib m) +
            (Nat.lucas (n + 1) * Nat.fib (1 + m + 1) + Nat.lucas n * Nat.fib (m + 1)) := by ring
      _ = Nat.lucas (n + (1 + m)) + Nat.lucas (n + (1 + m) + 1) := by rw [ih0, ih1]

/-- Addition identity $F_{n+1} F_k + F_n F_{k-1} = F_{n+k}$ for $n \ge 0$ and $k \ge 1$. -/
theorem fib_mul_fib_add {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    Nat.fib (n + 1) * Nat.fib k + Nat.fib n * Nat.fib (k - 1) = Nat.fib (n + k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 1 + m - 1 = m by omega, show 1 + m = m + 1 by omega]
  have h := Nat.fib_add n m
  rw [show n + m + 1 = n + (m + 1) by omega] at h
  linarith [h]

end ScalarIdentities

/-! ### 2. Hybrid Fibonacci spinors, conjugates, and Corollary 4.2 -/

section CommRing

variable (R : Type*) [CommRing R]

/-- The $n$-th hybrid Fibonacci number $HF_n = F_n + F_{n+1} i + F_{n+2} \varepsilon + F_{n+3} h$.
-/
def hybridFib (n : ℕ) : HybridNumber R where
  re := (Nat.fib n : R)
  imI := (Nat.fib (n + 1) : R)
  imEps := (Nat.fib (n + 2) : R)
  imH := (Nat.fib (n + 3) : R)

/-- The $n$-th hybrid Fibonacci spinor $FSH_n = \chi(HF_n)$. -/
def fibSpinor (n : ℕ) : HybridSpinor R :=
  chi R (hybridFib R n)

@[simp] theorem fibSpinor_zero_apply (n : ℕ) :
    fibSpinor R n 0 =
      algebraMap R (SplitComplex R) (Nat.fib n : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R) := by
  simp [fibSpinor, hybridFib]

@[simp] theorem fibSpinor_one_apply (n : ℕ) :
    fibSpinor R n 1 =
      algebraMap R (SplitComplex R) (Nat.fib n : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R) := by
  rw [fibSpinor, chi_apply_one]
  have hfib : (Nat.fib (n + 2) : R) - (Nat.fib (n + 1) : R) = (Nat.fib n : R) := by
    rw [Nat.fib_add_two, Nat.cast_add]
    ring
  simp [hybridFib, hfib]

/-- Three-term recurrence $FSH_{n+2} = FSH_{n+1} + FSH_n$ for hybrid Fibonacci spinors. -/
theorem fibSpinor_add_two (n : ℕ) :
    fibSpinor R (n + 2) = fibSpinor R (n + 1) + fibSpinor R n := by
  have hc (k : ℕ) : (Nat.fib (k + 2) : R) = (Nat.fib (k + 1) : R) + (Nat.fib k : R) := by
    rw [Nat.fib_add_two, Nat.cast_add]
    ring
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, fibSpinor_zero_apply,
      fibSpinor_one_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, hUnit_re, hUnit_im, zero_mul, one_mul, add_zero, zero_add]
  · exact hc n
  · rw [show n + 2 + 2 = (n + 2) + 2 by omega, show n + 1 + 2 = (n + 2) + 1 by omega]
    exact hc (n + 2)
  · exact hc n
  · rw [show n + 2 + 3 = (n + 3) + 2 by omega, show n + 1 + 3 = (n + 3) + 1 by omega]
    exact hc (n + 3)

/-- Conjugate hybrid Fibonacci spinor $\overline{FSH_n} = \chi(\overline{HF_n})$ (Definition 4.1).
-/
def conjFibSpinor (n : ℕ) : HybridSpinor R :=
  chi R (star (hybridFib R n))

@[simp] theorem conjFibSpinor_zero_apply (n : ℕ) :
    conjFibSpinor R n 0 =
      algebraMap R (SplitComplex R) (Nat.fib n : R) -
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R) := by
  apply QuadraticAlgebra.ext <;> simp [conjFibSpinor, hybridFib]

@[simp] theorem conjFibSpinor_one_apply (n : ℕ) :
    conjFibSpinor R n 1 =
      -algebraMap R (SplitComplex R) (Nat.fib n : R) -
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R) := by
  rw [conjFibSpinor, chi_apply_one]
  apply QuadraticAlgebra.ext <;>
    simp only [hybridFib, star_imI, star_imEps, star_imH, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.re_neg, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, hUnit_im, zero_mul, sub_zero, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_sub, QuadraticAlgebra.im_neg, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, one_mul, add_zero, zero_add]
  · have hfib : (Nat.fib (n + 2) : R) = (Nat.fib n : R) + (Nat.fib (n + 1) : R) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    rw [hfib]
    ring
  · ring

/-- Hyperbolic conjugate $FSH_n^* = \overline{FSH_n}^*$ of $FSH_n$ (Definition 4.1). -/
def hypConjFibSpinor (n : ℕ) : HybridSpinor R :=
  hypConj (fibSpinor R n)

@[simp] theorem hypConjFibSpinor_zero_apply (n : ℕ) :
    hypConjFibSpinor R n 0 =
      algebraMap R (SplitComplex R) (Nat.fib n : R) -
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R) := by
  apply QuadraticAlgebra.ext <;> simp [hypConjFibSpinor]

@[simp] theorem hypConjFibSpinor_one_apply (n : ℕ) :
    hypConjFibSpinor R n 1 =
      algebraMap R (SplitComplex R) (Nat.fib n : R) -
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R) := by
  apply QuadraticAlgebra.ext <;> simp [hypConjFibSpinor]

/-- Hybrid Fibonacci spinor conjugate $\widetilde{FSH_n} = h H \overline{FSH_n}$ (Definition 4.1).
-/
def spinorConjFibSpinor (n : ℕ) : HybridSpinor R :=
  (hUnit : SplitComplex R) • (pauliH R *ᵥ conjFibSpinor R n)

@[simp] theorem spinorConjFibSpinor_zero_apply (n : ℕ) :
    spinorConjFibSpinor R n 0 =
      -algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib n : R) := by
  apply QuadraticAlgebra.ext <;>
    simp [spinorConjFibSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem spinorConjFibSpinor_one_apply (n : ℕ) :
    spinorConjFibSpinor R n 1 =
      algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib n : R) := by
  apply QuadraticAlgebra.ext <;>
    simp [spinorConjFibSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Mate of the hybrid Fibonacci spinor $F\check{S}H_n = -H \overline{FSH_n}$ (Definition 4.1). -/
def mateFibSpinor (n : ℕ) : HybridSpinor R :=
  -(pauliH R *ᵥ conjFibSpinor R n)

@[simp] theorem mateFibSpinor_zero_apply (n : ℕ) :
    mateFibSpinor R n 0 =
      -algebraMap R (SplitComplex R) (Nat.fib n : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R) := by
  apply QuadraticAlgebra.ext <;>
    simp [mateFibSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] theorem mateFibSpinor_one_apply (n : ℕ) :
    mateFibSpinor R n 1 =
      -algebraMap R (SplitComplex R) (Nat.fib n : R) -
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R) := by
  apply QuadraticAlgebra.ext <;>
    simp [mateFibSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Corollary 4.2(i): $FSH_n + \overline{FSH_n} = 2 \begin{bmatrix} F_n \\ 0 \end{bmatrix}$. -/
theorem fibSpinor_add_conjFibSpinor (n : ℕ) :
    fibSpinor R n + conjFibSpinor R n =
      (2 : R) • ![algebraMap R (SplitComplex R) (Nat.fib n : R), 0] := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;> simp; ring

/-- Corollary 4.2(ii): $FSH_n + FSH_n^* = 2 F_n \begin{bmatrix} 1 \\ 1 \end{bmatrix}$. -/
theorem fibSpinor_add_hypConjFibSpinor (n : ℕ) :
    fibSpinor R n + hypConjFibSpinor R n =
      ((2 : R) * (Nat.fib n : R)) • ![(1 : SplitComplex R), 1] := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] <;> ring

/-- Corollary 4.2(iii): $FSH_n + F\check{S}H_n = 2 \begin{bmatrix} h F_{n+2} \\ 0 \end{bmatrix}$.
-/
theorem fibSpinor_add_mateFibSpinor (n : ℕ) :
    fibSpinor R n + mateFibSpinor R n =
      (2 : R) • ![hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R), 0] := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;> simp; ring

/-- Corollary 4.2(iv): $h \widetilde{FSH_n} = -F\check{S}H_n$. -/
theorem hUnit_smul_spinorConjFibSpinor (n : ℕ) :
    (hUnit : SplitComplex R) • spinorConjFibSpinor R n = -mateFibSpinor R n := by
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;> simp

/-! ### 3. Cassini determinant formula (Theorem 4.5) and hybrid Lucas spinors -/

/-- The hybrid Fibonacci spinor matrix $Q_n$ (Manuscript line 387). -/
def fibSpinorMatrix (n : ℕ) : Matrix (Fin 2) (Fin 2) (SplitComplex R) :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 =>
      algebraMap R (SplitComplex R) (Nat.fib n : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R)
    | 0, 1 =>
      algebraMap R (SplitComplex R) ((Nat.fib (n + 1) : R) - (Nat.fib (n + 2) : R)) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R)
    | 1, 0 =>
      algebraMap R (SplitComplex R) ((Nat.fib (n + 2) : R) - (Nat.fib (n + 1) : R)) +
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 3) : R)
    | 1, 1 =>
      algebraMap R (SplitComplex R) (Nat.fib n : R) -
        hUnit * algebraMap R (SplitComplex R) (Nat.fib (n + 2) : R)

/-- Theorem 4.5 (Cassini formula for hybrid Fibonacci spinors):
$\det(Q_n) = -F_{2n+5} + 2 F_n^2$ for all $n \in \mathbb{N}$ (and in particular for $n \ge 1$).
-/
theorem det_fibSpinorMatrix (n : ℕ) :
    (fibSpinorMatrix R n).det =
      algebraMap R (SplitComplex R) (2 * (Nat.fib n : R) ^ 2 - (Nat.fib (2 * n + 5) : R)) := by
  have hfib_sum : Nat.fib (2 * n + 5) = Nat.fib (n + 2) ^ 2 + Nat.fib (n + 3) ^ 2 := by
    have h := Nat.fib_add (n + 2) (n + 2)
    rw [show n + 2 + (n + 2) + 1 = 2 * n + 5 by omega,
      show n + 2 + 1 = n + 3 by omega, ← sq, ← sq] at h
    exact h
  have hfib_diff : (Nat.fib (n + 2) : R) - (Nat.fib (n + 1) : R) = (Nat.fib n : R) := by
    rw [Nat.fib_add_two, Nat.cast_add]
    ring
  rw [Matrix.det_fin_two]
  apply QuadraticAlgebra.ext
  · simp only [fibSpinorMatrix, Matrix.of_apply, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re, hUnit_re, zero_mul, add_zero,
      sub_zero, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, hUnit_im, one_mul, hfib_sum, Nat.cast_add, Nat.cast_pow]
    have hdiff' : (Nat.fib (n + 1) : R) - (Nat.fib (n + 2) : R) = -(Nat.fib n : R) := by
      linear_combination -hfib_diff
    rw [hfib_diff, hdiff']
    ring
  · simp only [fibSpinorMatrix, Matrix.of_apply, QuadraticAlgebra.im_sub, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul, hUnit_re,
      zero_mul, add_zero, sub_zero, hUnit_im, one_mul]
    ring

/-- The $n$-th hybrid Lucas number $HL_n = L_n + L_{n+1} i + L_{n+2} \varepsilon + L_{n+3} h$. -/
def hybridLucas (n : ℕ) : HybridNumber R where
  re := (Nat.lucas n : R)
  imI := (Nat.lucas (n + 1) : R)
  imEps := (Nat.lucas (n + 2) : R)
  imH := (Nat.lucas (n + 3) : R)

/-- The $n$-th hybrid Lucas spinor $LSH_n = \chi(HL_n)$. -/
def lucasSpinor (n : ℕ) : HybridSpinor R :=
  chi R (hybridLucas R n)

@[simp] theorem lucasSpinor_zero_apply (n : ℕ) :
    lucasSpinor R n 0 =
      algebraMap R (SplitComplex R) (Nat.lucas n : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.lucas (n + 2) : R) := by
  simp [lucasSpinor, hybridLucas]

@[simp] theorem lucasSpinor_one_apply (n : ℕ) :
    lucasSpinor R n 1 =
      algebraMap R (SplitComplex R) (Nat.lucas n : R) +
        hUnit * algebraMap R (SplitComplex R) (Nat.lucas (n + 3) : R) := by
  rw [lucasSpinor, chi_apply_one]
  have hluc : (Nat.lucas (n + 2) : R) - (Nat.lucas (n + 1) : R) = (Nat.lucas n : R) := by
    rw [Nat.lucas_add_two, Nat.cast_add]
    ring
  simp [hybridLucas]

/-- Three-term recurrence $LSH_{n+2} = LSH_{n+1} + LSH_n$ for hybrid Lucas spinors. -/
theorem lucasSpinor_add_two (n : ℕ) :
    lucasSpinor R (n + 2) = lucasSpinor R (n + 1) + lucasSpinor R n := by
  have hc (k : ℕ) : (Nat.lucas (k + 2) : R) = (Nat.lucas (k + 1) : R) + (Nat.lucas k : R) := by
    rw [Nat.lucas_add_two, Nat.cast_add]
    ring
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, lucasSpinor_zero_apply,
      lucasSpinor_one_apply, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul, hUnit_re, hUnit_im, zero_mul, one_mul, add_zero, zero_add]
  · exact hc n
  · rw [show n + 2 + 2 = (n + 2) + 2 by omega, show n + 1 + 2 = (n + 2) + 1 by omega]
    exact hc (n + 2)
  · exact hc n
  · rw [show n + 2 + 3 = (n + 3) + 2 by omega, show n + 1 + 3 = (n + 3) + 1 by omega]
    exact hc (n + 3)

/-- Theorem 4.8(i): $FSH_{n+2} - FSH_{n-2} = LSH_n$ for $n \ge 2$. -/
theorem fibSpinor_add_two_sub_sub_two {n : ℕ} (hn : 2 ≤ n) :
    fibSpinor R (n + 2) - fibSpinor R (n - 2) = lucasSpinor R n := by
  have hc (k : ℕ) (hk : 2 ≤ k) :
      (Nat.fib (k + 2) : R) - (Nat.fib (k - 2) : R) = (Nat.lucas k : R) := by
    have h := congrArg (Int.cast (R := R)) (fib_add_two_sub_sub_two hk)
    simpa using h
  have hsub2 : n - 2 + 2 = n := by omega
  have hsub3 : n - 2 + 3 = n + 1 := by omega
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.sub_apply, fibSpinor_zero_apply,
      fibSpinor_one_apply, lucasSpinor_zero_apply, lucasSpinor_one_apply, hsub2, hsub3,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, zero_add, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul]
  · exact hc n hn
  · exact hc (n + 2) (by omega)
  · exact hc n hn
  · exact hc (n + 3) (by omega)

/-- Theorem 4.8(ii): $5 FSH_n + LSH_n = 2 LSH_{n+1}$ for all $n \in \mathbb{N}$. -/
theorem five_smul_fibSpinor_add_lucasSpinor (n : ℕ) :
    (5 : R) • fibSpinor R n + lucasSpinor R n = (2 : R) • lucasSpinor R (n + 1) := by
  have hc (k : ℕ) :
      (5 : R) * (Nat.fib k : R) + (Nat.lucas k : R) = (2 : R) * (Nat.lucas (k + 1) : R) := by
    have h := congrArg (Nat.cast (R := R)) (five_mul_fib_add_lucas k)
    push_cast at h
    exact h
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      fibSpinor_zero_apply, fibSpinor_one_apply, lucasSpinor_zero_apply, lucasSpinor_one_apply,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, zero_add, smul_eq_mul,
      QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im,
      QuadraticAlgebra.im_mul, hUnit_im, one_mul]
  · exact hc n
  · exact hc (n + 2)
  · exact hc n
  · exact hc (n + 3)

/-- Theorem 4.9(i): $L_{n+1} FSH_n + L_n FSH_{n-1} = LSH_{2n}$ for $n \ge 1$. -/
theorem lucas_smul_fibSpinor_add {n : ℕ} (hn : 1 ≤ n) :
    (Nat.lucas (n + 1) : R) • fibSpinor R n + (Nat.lucas n : R) • fibSpinor R (n - 1) =
      lucasSpinor R (2 * n) := by
  have hc (k : ℕ) (hk : 1 ≤ k) :
      (Nat.lucas (n + 1) : R) * (Nat.fib k : R) +
        (Nat.lucas n : R) * (Nat.fib (k - 1) : R) = (Nat.lucas (n + k) : R) := by
    have h := congrArg (Nat.cast (R := R)) (lucas_mul_fib_add hk n)
    push_cast at h
    exact h
  have hn2 : n + n = 2 * n := by omega
  have hn2' : n + (n + 2) = 2 * n + 2 := by omega
  have hn3' : n + (n + 3) = 2 * n + 3 := by omega
  have hsub2 : n - 1 + 2 = n + 2 - 1 := by omega
  have hsub3 : n - 1 + 3 = n + 3 - 1 := by omega
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      fibSpinor_zero_apply, fibSpinor_one_apply, lucasSpinor_zero_apply, lucasSpinor_one_apply,
      hsub2, hsub3, QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero,
      zero_add, smul_eq_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im, one_mul]
  · rw [hc n hn, hn2]
  · rw [hc (n + 2) (by omega), hn2']
  · rw [hc n hn, hn2]
  · rw [hc (n + 3) (by omega), hn3']

/-- Theorem 4.9(ii): $F_{n+1} FSH_n + F_n FSH_{n-1} = FSH_{2n}$ for $n \ge 1$. -/
theorem fib_smul_fibSpinor_add {n : ℕ} (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : R) • fibSpinor R n + (Nat.fib n : R) • fibSpinor R (n - 1) =
      fibSpinor R (2 * n) := by
  have hc (k : ℕ) (hk : 1 ≤ k) :
      (Nat.fib (n + 1) : R) * (Nat.fib k : R) +
        (Nat.fib n : R) * (Nat.fib (k - 1) : R) = (Nat.fib (n + k) : R) := by
    have h := congrArg (Nat.cast (R := R)) (fib_mul_fib_add hk n)
    push_cast at h
    exact h
  have hn2 : n + n = 2 * n := by omega
  have hn2' : n + (n + 2) = 2 * n + 2 := by omega
  have hn3' : n + (n + 3) = 2 * n + 3 := by omega
  have hsub2 : n - 1 + 2 = n + 2 - 1 := by omega
  have hsub3 : n - 1 + 3 = n + 3 - 1 := by omega
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      fibSpinor_zero_apply, fibSpinor_one_apply, hsub2, hsub3, QuadraticAlgebra.re_add,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul, hUnit_re,
      zero_mul, add_zero, zero_add, smul_eq_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_smul,
      QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im, one_mul]
  · rw [hc n hn, hn2]
  · rw [hc (n + 2) (by omega), hn2']
  · rw [hc n hn, hn2]
  · rw [hc (n + 3) (by omega), hn3']

/-! ### 4. Formal generating series (Theorems 4.4 and 4.7) -/

/-- Formal generating power series $\sum_{n=0}^{\infty} FSH_n X^n$ in
`PowerSeries (HybridSpinor R)`. -/
noncomputable def fibSpinorSeries : PowerSeries (HybridSpinor R) :=
  PowerSeries.mk (fibSpinor R)

/-- Theorem 4.4 (formal generating function):
$(1 - X - X^2) \sum_{n=0}^{\infty} FSH_n X^n = FSH_0 + (FSH_1 - FSH_0) X$. -/
theorem fibSpinorSeries_mul_denom (n : ℕ) :
    PowerSeries.coeff n (fibSpinorSeries R) -
      (if 1 ≤ n then PowerSeries.coeff (n - 1) (fibSpinorSeries R) else 0) -
      (if 2 ≤ n then PowerSeries.coeff (n - 2) (fibSpinorSeries R) else 0) =
      if n = 0 then fibSpinor R 0 else if n = 1 then fibSpinor R 1 - fibSpinor R 0 else 0 := by
  simp only [fibSpinorSeries, PowerSeries.coeff_mk]
  rcases n with _ | _ | k
  · simp
  · simp
  · have hk0 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    rw [show k + 1 + 1 = k + 2 by omega]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.add_sub_cancel, hk0, hk1]
    rw [show k + 2 - 1 = k + 1 by omega, fibSpinor_add_two]
    abel

/-- Formal generating power series $\sum_{n=0}^{\infty} LSH_n X^n$ in
`PowerSeries (HybridSpinor R)`. -/
noncomputable def lucasSpinorSeries : PowerSeries (HybridSpinor R) :=
  PowerSeries.mk (lucasSpinor R)

/-- Theorem 4.7 (formal generating function):
$(1 - X - X^2) \sum_{n=0}^{\infty} LSH_n X^n = LSH_0 + (LSH_1 - LSH_0) X$. -/
theorem lucasSpinorSeries_mul_denom (n : ℕ) :
    PowerSeries.coeff n (lucasSpinorSeries R) -
      (if 1 ≤ n then PowerSeries.coeff (n - 1) (lucasSpinorSeries R) else 0) -
      (if 2 ≤ n then PowerSeries.coeff (n - 2) (lucasSpinorSeries R) else 0) =
      if n = 0 then lucasSpinor R 0
      else if n = 1 then lucasSpinor R 1 - lucasSpinor R 0 else 0 := by
  simp only [lucasSpinorSeries, PowerSeries.coeff_mk]
  rcases n with _ | _ | k
  · simp
  · simp
  · have hk0 : k + 2 ≠ 0 := by omega
    have hk1 : k + 2 ≠ 1 := by omega
    rw [show k + 1 + 1 = k + 2 by omega]
    simp only [Nat.reduceLeDiff, ↓reduceIte, Nat.add_sub_cancel, hk0, hk1]
    rw [show k + 2 - 1 = k + 1 by omega, lucasSpinor_add_two]
    abel

end CommRing

/-! ### 5. Binet formulas and analytic generating functions over `ℝ` (Theorems 4.3, 4.4, 4.6, 4.7)
-/

section RealBinet

/-- Golden ratio $\alpha = \frac{1 + \sqrt{5}}{2}$. -/
noncomputable def goldenAlpha : ℝ := (1 + Real.sqrt 5) / 2

/-- Conjugate root $\beta = \frac{1 - \sqrt{5}}{2}$. -/
noncomputable def goldenBeta : ℝ := (1 - Real.sqrt 5) / 2

private lemma sqrt_five_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_five_ne_zero : Real.sqrt 5 ≠ 0 := by
  positivity

private lemma goldenAlpha_sq : goldenAlpha ^ 2 = goldenAlpha + 1 := by
  unfold goldenAlpha
  nlinarith [sqrt_five_sq]

private lemma goldenBeta_sq : goldenBeta ^ 2 = goldenBeta + 1 := by
  unfold goldenBeta
  nlinarith [sqrt_five_sq]

private lemma goldenAlpha_cube : goldenAlpha ^ 3 = 2 + Real.sqrt 5 := by
  have h : goldenAlpha ^ 3 = goldenAlpha * goldenAlpha ^ 2 := by ring
  rw [h, goldenAlpha_sq]
  unfold goldenAlpha
  nlinarith [sqrt_five_sq]

private lemma goldenBeta_cube : goldenBeta ^ 3 = 2 - Real.sqrt 5 := by
  have h : goldenBeta ^ 3 = goldenBeta * goldenBeta ^ 2 := by ring
  rw [h, goldenBeta_sq]
  unfold goldenBeta
  nlinarith [sqrt_five_sq]

private lemma real_fib_binet (n : ℕ) :
    (Nat.fib n : ℝ) = (goldenAlpha ^ n - goldenBeta ^ n) / Real.sqrt 5 := by
  have hmul : (Nat.fib n : ℝ) * Real.sqrt 5 = goldenAlpha ^ n - goldenBeta ^ n := by
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      simp only [Nat.fib_one, Nat.cast_one, one_mul, pow_one, goldenAlpha, goldenBeta]
      ring
    | more n ih0 ih1 =>
      rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih0, ih1,
        pow_add goldenAlpha n 2, pow_add goldenBeta n 2, goldenAlpha_sq, goldenBeta_sq]
      ring
  exact eq_div_of_mul_eq sqrt_five_ne_zero hmul

private lemma real_lucas_binet (n : ℕ) :
    (Nat.lucas n : ℝ) = goldenAlpha ^ n + goldenBeta ^ n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [Nat.lucas_zero, Nat.cast_ofNat, pow_zero]
    norm_num
  | one =>
    simp only [Nat.lucas_one, Nat.cast_one, pow_one, goldenAlpha, goldenBeta]
    ring
  | more n ih0 ih1 =>
    rw [Nat.lucas_add_two, Nat.cast_add, ih0, ih1,
      pow_add goldenAlpha n 2, pow_add goldenBeta n 2, goldenAlpha_sq, goldenBeta_sq]
    ring

/-- Theorem 4.3 (Binet formula for hybrid Fibonacci spinors over `ℝ`):
$$FSH_n = \begin{bmatrix} \frac{1}{\sqrt{5}} + h\frac{3 + \sqrt{5}}{2\sqrt{5}} \\
\frac{1}{\sqrt{5}} + h\frac{2 + \sqrt{5}}{\sqrt{5}} \end{bmatrix} \alpha^n +
\begin{bmatrix} -\frac{1}{\sqrt{5}} - h\frac{3 - \sqrt{5}}{2\sqrt{5}} \\
-\frac{1}{\sqrt{5}} - h\frac{2 - \sqrt{5}}{\sqrt{5}} \end{bmatrix} \beta^n.$$ -/
theorem fibSpinor_binet (n : ℕ) :
    fibSpinor ℝ n =
      (goldenAlpha ^ n) •
        ![algebraMap ℝ (SplitComplex ℝ) (1 / Real.sqrt 5) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) ((3 + Real.sqrt 5) / (2 * Real.sqrt 5)),
          algebraMap ℝ (SplitComplex ℝ) (1 / Real.sqrt 5) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) ((2 + Real.sqrt 5) / Real.sqrt 5)] +
      (goldenBeta ^ n) •
        ![algebraMap ℝ (SplitComplex ℝ) (-(1 / Real.sqrt 5)) -
            hUnit * algebraMap ℝ (SplitComplex ℝ) ((3 - Real.sqrt 5) / (2 * Real.sqrt 5)),
          algebraMap ℝ (SplitComplex ℝ) (-(1 / Real.sqrt 5)) -
            hUnit * algebraMap ℝ (SplitComplex ℝ) ((2 - Real.sqrt 5) / Real.sqrt 5)] := by
  have h5 : Real.sqrt 5 ≠ 0 := sqrt_five_ne_zero
  have ha2 : goldenAlpha ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [goldenAlpha_sq]; unfold goldenAlpha; ring
  have hb2 : goldenBeta ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [goldenBeta_sq]; unfold goldenBeta; ring
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, fibSpinor_zero_apply, fibSpinor_one_apply,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_sub, QuadraticAlgebra.re_smul,
      QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero,
      sub_zero, smul_eq_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_sub,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul]
  · rw [real_fib_binet]; field_simp [h5]; ring
  · rw [real_fib_binet, pow_add goldenAlpha n 2, pow_add goldenBeta n 2, ha2, hb2]
    field_simp [h5]; ring
  · rw [real_fib_binet]; field_simp [h5]; ring
  · rw [real_fib_binet, pow_add goldenAlpha n 3, pow_add goldenBeta n 3, goldenAlpha_cube,
      goldenBeta_cube]
    field_simp [h5]; ring

/-- Theorem 4.6 (Binet formula for hybrid Lucas spinors over `ℝ`):
$$LSH_n = \begin{bmatrix} \frac{2 + h(3 + \sqrt{5})}{2} \\ 1 + (2 + \sqrt{5}) h \end{bmatrix}
\alpha^n + \begin{bmatrix} \frac{2 + h(3 - \sqrt{5})}{2} \\ 1 + (2 - \sqrt{5}) h \end{bmatrix}
\beta^n.$$ -/
theorem lucasSpinor_binet (n : ℕ) :
    lucasSpinor ℝ n =
      (goldenAlpha ^ n) •
        ![algebraMap ℝ (SplitComplex ℝ) 1 +
            hUnit * algebraMap ℝ (SplitComplex ℝ) ((3 + Real.sqrt 5) / 2),
          algebraMap ℝ (SplitComplex ℝ) 1 +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (2 + Real.sqrt 5)] +
      (goldenBeta ^ n) •
        ![algebraMap ℝ (SplitComplex ℝ) 1 +
            hUnit * algebraMap ℝ (SplitComplex ℝ) ((3 - Real.sqrt 5) / 2),
          algebraMap ℝ (SplitComplex ℝ) 1 +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (2 - Real.sqrt 5)] := by
  have ha2 : goldenAlpha ^ 2 = (3 + Real.sqrt 5) / 2 := by
    rw [goldenAlpha_sq]; unfold goldenAlpha; ring
  have hb2 : goldenBeta ^ 2 = (3 - Real.sqrt 5) / 2 := by
    rw [goldenBeta_sq]; unfold goldenBeta; ring
  ext i : 1
  fin_cases i <;> apply QuadraticAlgebra.ext <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, lucasSpinor_zero_apply, lucasSpinor_one_apply,
      QuadraticAlgebra.re_add, QuadraticAlgebra.re_smul, QuadraticAlgebra.algebraMap_re,
      QuadraticAlgebra.re_mul, hUnit_re, zero_mul, add_zero, smul_eq_mul, QuadraticAlgebra.im_add,
      QuadraticAlgebra.im_smul, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im,
      one_mul]
  · rw [real_lucas_binet]; ring
  · rw [real_lucas_binet, pow_add goldenAlpha n 2, pow_add goldenBeta n 2, ha2, hb2]; ring
  · rw [real_lucas_binet]; ring
  · rw [real_lucas_binet, pow_add goldenAlpha n 3, pow_add goldenBeta n 3, goldenAlpha_cube,
      goldenBeta_cube]; ring

private lemma abs_x_mul_goldenAlpha_lt_one {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    |x * goldenAlpha| < 1 := by
  have hpos : 0 < goldenAlpha := by unfold goldenAlpha; positivity
  rw [abs_mul, abs_of_pos hpos]
  have hprod : (Real.sqrt 5 - 1) / 2 * goldenAlpha = 1 := by
    unfold goldenAlpha
    nlinarith [sqrt_five_sq]
  nlinarith

private lemma abs_x_mul_goldenBeta_lt_one {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    |x * goldenBeta| < 1 := by
  have hneg : goldenBeta < 0 := by
    unfold goldenBeta
    have hgt : 1 < Real.sqrt 5 := by
      nlinarith [sqrt_five_sq, Real.sqrt_nonneg 5]
    linarith
  rw [abs_mul, abs_of_neg hneg]
  have hlt : -goldenBeta < goldenAlpha := by
    unfold goldenAlpha goldenBeta
    linarith
  have h1 := abs_x_mul_goldenAlpha_lt_one hx
  have hpos : 0 < goldenAlpha := by unfold goldenAlpha; positivity
  rw [abs_mul, abs_of_pos hpos] at h1
  nlinarith [abs_nonneg x]

private lemma one_sub_x_sub_x_sq_eq (x : ℝ) :
    1 - x - x ^ 2 = (1 - x * goldenAlpha) * (1 - x * goldenBeta) := by
  unfold goldenAlpha goldenBeta
  nlinarith [sqrt_five_sq]

private lemma one_sub_x_sub_x_sq_ne_zero {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    1 - x - x ^ 2 ≠ 0 := by
  rw [one_sub_x_sub_x_sq_eq]
  have ha := abs_x_mul_goldenAlpha_lt_one hx
  have hb := abs_x_mul_goldenBeta_lt_one hx
  rw [abs_lt] at ha hb
  exact mul_ne_zero (by linarith) (by linarith)

private lemma hasSum_real_fib_pow (x : ℝ) (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (Nat.fib n : ℝ) * x ^ n) (x / (1 - x - x ^ 2)) := by
  have ha := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenAlpha_lt_one hx)
  have hb := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenBeta_lt_one hx)
  have hsub := (ha.sub hb).div_const (Real.sqrt 5)
  have hfun : (fun n : ℕ ↦ ((x * goldenAlpha) ^ n - (x * goldenBeta) ^ n) / Real.sqrt 5) =
      fun n : ℕ ↦ (Nat.fib n : ℝ) * x ^ n := by
    ext n
    rw [real_fib_binet, mul_pow, mul_pow]
    ring
  rw [hfun] at hsub
  have ha_ne : 1 - x * goldenAlpha ≠ 0 := by
    have := abs_x_mul_goldenAlpha_lt_one hx; rw [abs_lt] at this; linarith
  have hb_ne : 1 - x * goldenBeta ≠ 0 := by
    have := abs_x_mul_goldenBeta_lt_one hx; rw [abs_lt] at this; linarith
  have hval : ((1 - x * goldenAlpha)⁻¹ - (1 - x * goldenBeta)⁻¹) / Real.sqrt 5 =
      x / (1 - x - x ^ 2) := by
    rw [one_sub_x_sub_x_sq_eq]
    field_simp [ha_ne, hb_ne, sqrt_five_ne_zero]
    unfold goldenAlpha goldenBeta
    ring
  rwa [hval] at hsub

private lemma hasSum_real_lucas_pow (x : ℝ) (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    HasSum (fun n : ℕ ↦ (Nat.lucas n : ℝ) * x ^ n) ((2 - x) / (1 - x - x ^ 2)) := by
  have ha := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenAlpha_lt_one hx)
  have hb := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenBeta_lt_one hx)
  have hadd := ha.add hb
  have hfun : (fun n : ℕ ↦ (x * goldenAlpha) ^ n + (x * goldenBeta) ^ n) =
      fun n : ℕ ↦ (Nat.lucas n : ℝ) * x ^ n := by
    ext n
    rw [real_lucas_binet, mul_pow, mul_pow]
    ring
  rw [hfun] at hadd
  have ha_ne : 1 - x * goldenAlpha ≠ 0 := by
    have := abs_x_mul_goldenAlpha_lt_one hx; rw [abs_lt] at this; linarith
  have hb_ne : 1 - x * goldenBeta ≠ 0 := by
    have := abs_x_mul_goldenBeta_lt_one hx; rw [abs_lt] at this; linarith
  have hval : (1 - x * goldenAlpha)⁻¹ + (1 - x * goldenBeta)⁻¹ =
      (2 - x) / (1 - x - x ^ 2) := by
    rw [one_sub_x_sub_x_sq_eq]
    field_simp [ha_ne, hb_ne]
    unfold goldenAlpha goldenBeta
    ring
  rwa [hval] at hadd

private lemma hasSum_real_fib_shift_pow {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (Nat.fib (n + k) : ℝ) * x ^ n)
      (((Nat.fib k : ℝ) + ((Nat.fib (k + 1) : ℝ) - (Nat.fib k : ℝ)) * x) /
        (1 - x - x ^ 2)) := by
  induction k with
  | zero =>
    simpa using hasSum_real_fib_pow x hx
  | succ k _ =>
    have ha := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenAlpha_lt_one hx)
    have hb := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenBeta_lt_one hx)
    have hsub := ((ha.mul_left (goldenAlpha ^ (k + 1))).sub
      (hb.mul_left (goldenBeta ^ (k + 1)))).div_const (Real.sqrt 5)
    have hfun : (fun n : ℕ ↦
        (goldenAlpha ^ (k + 1) * (x * goldenAlpha) ^ n -
          goldenBeta ^ (k + 1) * (x * goldenBeta) ^ n) / Real.sqrt 5) =
        fun n : ℕ ↦ (Nat.fib (n + (k + 1)) : ℝ) * x ^ n := by
      ext n
      rw [real_fib_binet, mul_pow, mul_pow, pow_add goldenAlpha n (k + 1),
        pow_add goldenBeta n (k + 1)]
      ring
    rw [hfun] at hsub
    have ha_ne : 1 - x * goldenAlpha ≠ 0 := by
      have := abs_x_mul_goldenAlpha_lt_one hx; rw [abs_lt] at this; linarith
    have hb_ne : 1 - x * goldenBeta ≠ 0 := by
      have := abs_x_mul_goldenBeta_lt_one hx; rw [abs_lt] at this; linarith
    have hval : (goldenAlpha ^ (k + 1) * (1 - x * goldenAlpha)⁻¹ -
        goldenBeta ^ (k + 1) * (1 - x * goldenBeta)⁻¹) / Real.sqrt 5 =
        ((Nat.fib (k + 1) : ℝ) + ((Nat.fib (k + 2) : ℝ) - (Nat.fib (k + 1) : ℝ)) * x) /
          (1 - x - x ^ 2) := by
      rw [one_sub_x_sub_x_sq_eq, real_fib_binet (k + 1), real_fib_binet (k + 2)]
      field_simp [ha_ne, hb_ne, sqrt_five_ne_zero]
      have hmul_ab : goldenAlpha * goldenBeta + 1 = 0 := by
        unfold goldenAlpha goldenBeta
        nlinarith [sqrt_five_sq]
      rw [pow_add goldenAlpha k 2, pow_add goldenBeta k 2, goldenAlpha_sq, goldenBeta_sq,
        pow_succ goldenAlpha k, pow_succ goldenBeta k]
      linear_combination -x * (goldenAlpha ^ k - goldenBeta ^ k) * hmul_ab
    rwa [hval] at hsub

private lemma hasSum_real_lucas_shift_pow {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) (k : ℕ) :
    HasSum (fun n : ℕ ↦ (Nat.lucas (n + k) : ℝ) * x ^ n)
      (((Nat.lucas k : ℝ) + ((Nat.lucas (k + 1) : ℝ) - (Nat.lucas k : ℝ)) * x) /
        (1 - x - x ^ 2)) := by
  have ha := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenAlpha_lt_one hx)
  have hb := hasSum_geometric_of_abs_lt_one (abs_x_mul_goldenBeta_lt_one hx)
  have hadd := (ha.mul_left (goldenAlpha ^ k)).add (hb.mul_left (goldenBeta ^ k))
  have hfun : (fun n : ℕ ↦
      goldenAlpha ^ k * (x * goldenAlpha) ^ n + goldenBeta ^ k * (x * goldenBeta) ^ n) =
      fun n : ℕ ↦ (Nat.lucas (n + k) : ℝ) * x ^ n := by
    ext n
    rw [real_lucas_binet, mul_pow, mul_pow, pow_add goldenAlpha n k, pow_add goldenBeta n k]
    ring
  rw [hfun] at hadd
  have ha_ne : 1 - x * goldenAlpha ≠ 0 := by
    have := abs_x_mul_goldenAlpha_lt_one hx; rw [abs_lt] at this; linarith
  have hb_ne : 1 - x * goldenBeta ≠ 0 := by
    have := abs_x_mul_goldenBeta_lt_one hx; rw [abs_lt] at this; linarith
  have hval : goldenAlpha ^ k * (1 - x * goldenAlpha)⁻¹ +
      goldenBeta ^ k * (1 - x * goldenBeta)⁻¹ =
      ((Nat.lucas k : ℝ) + ((Nat.lucas (k + 1) : ℝ) - (Nat.lucas k : ℝ)) * x) /
        (1 - x - x ^ 2) := by
    rw [one_sub_x_sub_x_sq_eq, real_lucas_binet k, real_lucas_binet (k + 1)]
    field_simp [ha_ne, hb_ne]
    cases k with
    | zero =>
      simp only [pow_zero]
      unfold goldenAlpha goldenBeta
      ring
    | succ m =>
      have hmul_ab : goldenAlpha * goldenBeta + 1 = 0 := by
        unfold goldenAlpha goldenBeta
        nlinarith [sqrt_five_sq]
      rw [pow_add goldenAlpha m 2, pow_add goldenBeta m 2, goldenAlpha_sq, goldenBeta_sq,
        pow_succ goldenAlpha m, pow_succ goldenBeta m]
      linear_combination -x * (goldenAlpha ^ m + goldenBeta ^ m) * hmul_ab
  rwa [hval] at hadd

/-- Componentwise infinite-series convergence in `HybridSpinor ℝ` (real and hyperbolic parts of
both spinor entries). -/
def SpinorHasSum (f : ℕ → HybridSpinor ℝ) (s : HybridSpinor ℝ) : Prop :=
  ∀ i : Fin 2, HasSum (fun n ↦ (f n i).re) (s i).re ∧ HasSum (fun n ↦ (f n i).im) (s i).im

/-- Theorem 4.4 (analytic generating function over `ℝ` for $|x| < \frac{\sqrt{5}-1}{2}$):
$$\sum_{n=0}^{\infty} x^n FSH_n = \frac{1}{1 - x - x^2}
\begin{bmatrix} x + h(1 + x) \\ x + h(2 + x) \end{bmatrix}.$$ -/
theorem hasSum_fibSpinor {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    SpinorHasSum (fun n : ℕ ↦ x ^ n • fibSpinor ℝ n)
      ((1 - x - x ^ 2)⁻¹ •
        ![algebraMap ℝ (SplitComplex ℝ) x + hUnit * algebraMap ℝ (SplitComplex ℝ) (1 + x),
          algebraMap ℝ (SplitComplex ℝ) x + hUnit * algebraMap ℝ (SplitComplex ℝ) (2 + x)]) := by
  have hf0 := hasSum_real_fib_shift_pow hx 0
  have hf2 := hasSum_real_fib_shift_pow hx 2
  have hf3 := hasSum_real_fib_shift_pow hx 3
  intro i
  fin_cases i
  · refine ⟨?_, ?_⟩
    · convert hf0 using 1
      · ext n; simp [mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, mul_zero,
          add_zero, smul_eq_mul, Nat.fib_zero, CharP.cast_eq_zero, zero_add, Nat.fib_one,
          Nat.cast_one, sub_zero, one_mul, div_eq_inv_mul]
    · convert hf2 using 1
      · ext n; simp [mul_comm]
      · have h3 : Nat.fib 3 = 2 := rfl
        simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
          QuadraticAlgebra.im_mul, hUnit_im, one_mul, hUnit_re,
          zero_mul, QuadraticAlgebra.algebraMap_re, add_zero, zero_add, smul_eq_mul,
          Nat.fib_two, Nat.cast_ofNat, Nat.reduceAdd, h3, div_eq_inv_mul]
        ring
  · refine ⟨?_, ?_⟩
    · convert hf0 using 1
      · ext n; simp [mul_comm]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul,
          hUnit_re, zero_mul, mul_zero, add_zero, smul_eq_mul, Nat.fib_zero, CharP.cast_eq_zero,
          zero_add, Nat.fib_one, Nat.cast_one, sub_zero, one_mul, div_eq_inv_mul]
    · convert hf3 using 1
      · ext n; simp [mul_comm]
      · have h3 : Nat.fib 3 = 2 := rfl
        have h4 : Nat.fib 4 = 3 := rfl
        simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im, one_mul,
          hUnit_re, zero_mul, QuadraticAlgebra.algebraMap_re, add_zero,
          zero_add, smul_eq_mul, Nat.reduceAdd, h3, h4, Nat.cast_ofNat, div_eq_inv_mul]
        ring

/-- Theorem 4.7 (analytic generating function over `ℝ` for $|x| < \frac{\sqrt{5}-1}{2}$):
$$\sum_{n=0}^{\infty} x^n LSH_n = \frac{1}{1 - x - x^2}
\begin{bmatrix} 2 - x + h(3 + x) \\ 2 - x + h(4 + 3x) \end{bmatrix}.$$ -/
theorem hasSum_lucasSpinor {x : ℝ} (hx : |x| < (Real.sqrt 5 - 1) / 2) :
    SpinorHasSum (fun n : ℕ ↦ x ^ n • lucasSpinor ℝ n)
      ((1 - x - x ^ 2)⁻¹ •
        ![algebraMap ℝ (SplitComplex ℝ) (2 - x) + hUnit * algebraMap ℝ (SplitComplex ℝ) (3 + x),
          algebraMap ℝ (SplitComplex ℝ) (2 - x) +
            hUnit * algebraMap ℝ (SplitComplex ℝ) (4 + 3 * x)]) := by
  have hl0 := hasSum_real_lucas_shift_pow hx 0
  have hl2 := hasSum_real_lucas_shift_pow hx 2
  have hl3 := hasSum_real_lucas_shift_pow hx 3
  have hluc3 : Nat.lucas 3 = 4 := by
    rw [show (3 : ℕ) = 1 + 2 from rfl, Nat.lucas_add_two]; simp
  have hluc4 : Nat.lucas 4 = 7 := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, Nat.lucas_add_two, hluc3]; simp
  intro i
  fin_cases i
  · refine ⟨?_, ?_⟩
    · convert hl0 using 1
      · ext n; simp [mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, QuadraticAlgebra.algebraMap_re,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul, hUnit_re, zero_mul, mul_zero,
          add_zero, smul_eq_mul, Nat.lucas_zero, Nat.cast_ofNat, zero_add, Nat.lucas_one,
          Nat.cast_one, div_eq_inv_mul]
        ring
    · convert hl2 using 1
      · ext n; simp [mul_comm]
      · simp only [Fin.zero_eta, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero,
          QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, QuadraticAlgebra.algebraMap_im,
          QuadraticAlgebra.im_mul, hUnit_im, one_mul, hUnit_re,
          zero_mul, QuadraticAlgebra.algebraMap_re, add_zero, zero_add, smul_eq_mul,
          Nat.lucas_two, Nat.cast_ofNat, Nat.reduceAdd, hluc3, div_eq_inv_mul]
        ring
  · refine ⟨?_, ?_⟩
    · convert hl0 using 1
      · ext n; simp [mul_comm]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add,
          QuadraticAlgebra.algebraMap_re, QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.re_mul,
          hUnit_re, zero_mul, mul_zero, add_zero, smul_eq_mul, Nat.lucas_zero, Nat.cast_ofNat,
          zero_add, Nat.lucas_one, Nat.cast_one, div_eq_inv_mul]
        ring
    · convert hl3 using 1
      · ext n; simp [mul_comm]
      · simp only [Fin.mk_one, Fin.isValue, Pi.smul_apply, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add,
          QuadraticAlgebra.algebraMap_im, QuadraticAlgebra.im_mul, hUnit_im, one_mul,
          hUnit_re, zero_mul, QuadraticAlgebra.algebraMap_re, add_zero,
          zero_add, smul_eq_mul, Nat.reduceAdd, hluc3, hluc4, Nat.cast_ofNat, div_eq_inv_mul]
        ring

end RealBinet

end Papers.arxiv_2406_15393
