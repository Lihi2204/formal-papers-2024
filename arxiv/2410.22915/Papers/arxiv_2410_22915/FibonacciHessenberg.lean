module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ibrahim Gokcan, Ali Hikmet Deger,
   "Investigation of Determinants of Fibonacci-Hessenberg-Lorentz Matrices and Special Number
   Sequences", arXiv:2410.22915 (v1), https://arxiv.org/abs/2410.22915v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Papers.arxiv_2410_22915.HessenbergLorentz

/-!
# Fibonacci-Hessenberg Matrix Families and Determinant Sequences

This module formalizes the seven Fibonacci-Hessenberg matrix families `C_{n,t}`, `D_{n,t}`,
`E_{n,t}`, `F_{n,t}`, `G_{n,t}`, `H_{n,t}`, and `K_{n,t}` from Section 1 of Gokcan and Deger
(`arXiv:2410.22915v1`, Equations (6)–(12) and Table 1), together with Definitions 1–2 and the
Lucas sequence specializations at `t = 2`:

1. **Definitions 1–2 and Lucas numbers**: `firstTypeFib`, `secondTypeFib`, `IsTypeFibonacci`,
   `IsFibonacciHessenberg`, and `lucasSeq` (`LinearRecurrence.lucasV 1 (-1)`).
2. **Seven matrix families (Equations (6)–(12))**: `matrixC`, `matrixD`, `matrixE`, `matrixF`,
   `matrixG`, `matrixH`, and `matrixK`, their `IsLowerHessenberg` proofs, and checkerboard
   sign-matrix conjugation symmetries (`signDiagMatrix`) relating `(F, C)`, `(H, E)`, and `(K, D)`.
3. **General determinant formulas and Table 1**: exact closed forms for `det` for all `1 ≤ n`
   (`2 ≤ n` for `E`, `G`, `H`, with `det = t + 1` at `n = 1`), `IsFibonacciHessenberg` instances
   for all seven families, and specializations at `t = -1, 0, 1, 2`.

## Main declarations

* `firstTypeFib`, `secondTypeFib`, `IsTypeFibonacci`, `IsFibonacciHessenberg`, `lucasSeq`
* `matrixC`, `matrixD`, `matrixE`, `matrixF`, `matrixG`, `matrixH`, `matrixK`
* `signDiagMatrix`, `det_signConj`, `signConj_matrixF`, `signConj_matrixH`, `signConj_matrixK`
* `det_matrixC`, `det_matrixD`, `det_matrixE`, `det_matrixF`, `det_matrixG`, `det_matrixH`,
  `det_matrixK`
* `isFibonacciHessenberg_matrixC` through `isFibonacciHessenberg_matrixK`

## Source correspondence

* `sn-article.tex` (`arXiv:2410.22915v1`), Section 1:
  * Definitions 1–2 -> `firstTypeFib`, `secondTypeFib`, `IsTypeFibonacci`, `IsFibonacciHessenberg`.
  * Equations (6)–(12) -> `matrixC`, `matrixD`, `matrixE`, `matrixF`, `matrixG`, `matrixH`,
    `matrixK` and `det_matrixC` through `det_matrixK`.
  * Table 1 -> `det_matrixC_neg_one`, `det_matrixC_zero`, `det_matrixC_one`, `det_matrixC_two`,
    and analogous specializations for `D`, `E`, `F`, `G`, `H`, `K`.

## Formalization Notes

* Small-`n` table discrepancies in `arXiv:2410.22915v1` Section 1 and Table 1 (e.g. `n = 3` in
  `D_{n,t}`, `n = 1, 2` in `E_{n,t}`, `n = 1, 2, 3` in `G_{n,t}`, and `n = 2, 3` in `H_{n,t}`)
  are proved here in sharp form and disproved as literally stated in `ErrataCounterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2410_22915

open Finset
open scoped Matrix

/-! ### 1. Definitions 1–2 and Lucas Numbers -/

section Definitions

/-- First-type `(t, k)`-Fibonacci expression `F_{k + 1} * t + F_k` (Definition 1). -/
def firstTypeFib {R : Type*} [Ring R] (t : R) (k : ℕ) : R :=
  (Nat.fib (k + 1) : R) * t + (Nat.fib k : R)

/-- Definitional equation for `firstTypeFib`. -/
theorem firstTypeFib_def {R : Type*} [Ring R] (t : R) (k : ℕ) :
    firstTypeFib t k = (Nat.fib (k + 1) : R) * t + (Nat.fib k : R) :=
  rfl

/-- Second-type `(t, k)`-Fibonacci expression `F_{k + 1} + t * F_k` (Definition 1). -/
def secondTypeFib {R : Type*} [Ring R] (t : R) (k : ℕ) : R :=
  (Nat.fib (k + 1) : R) + t * (Nat.fib k : R)

/-- Definitional equation for `secondTypeFib`. -/
theorem secondTypeFib_def {R : Type*} [Ring R] (t : R) (k : ℕ) :
    secondTypeFib t k = (Nat.fib (k + 1) : R) + t * (Nat.fib k : R) :=
  rfl

/-- Over a commutative ring, `firstTypeFib` and `secondTypeFib` are swapped under `t ↦ ...`;
in particular `firstTypeFib 1 k = secondTypeFib 1 k`. -/
theorem firstTypeFib_one_eq_secondTypeFib_one {R : Type*} [CommRing R] (k : ℕ) :
    firstTypeFib (1 : R) k = secondTypeFib (1 : R) k := by
  rw [firstTypeFib_def, secondTypeFib_def]
  ring

/-- A scalar `x : R` is a `(t, n)`-Fibonacci number when it equals `firstTypeFib t k` or
`secondTypeFib t k` for some index `k : ℕ` (Definition 1). -/
def IsTypeFibonacci {R : Type*} [Ring R] (t x : R) : Prop :=
  ∃ k : ℕ, x = firstTypeFib t k ∨ x = secondTypeFib t k

/-- Definitional characterization of `IsTypeFibonacci`. -/
theorem isTypeFibonacci_def {R : Type*} [Ring R] (t x : R) :
    IsTypeFibonacci t x = (∃ k : ℕ, x = firstTypeFib t k ∨ x = secondTypeFib t k) :=
  rfl

/-- `t + 1` is a `(t, n)`-Fibonacci number (corresponding to `k = 1`). -/
theorem isTypeFibonacci_add_one {R : Type*} [Ring R] (t : R) :
    IsTypeFibonacci t (t + 1) :=
  ⟨1, Or.inl (by simp [firstTypeFib_def])⟩

/-- **Definition 2 (Fibonacci-Hessenberg matrix family):** A matrix family `M n t` is
Fibonacci-Hessenberg when each `M n t` is lower Hessenberg and there exists `m > 0` such that
`(M n t).det` is a `(t, n)`-Fibonacci number for all `n ≥ m` and all `t : R`. -/
def IsFibonacciHessenberg {R : Type*} [CommRing R]
    (M : (n : ℕ) → R → Matrix (Fin n) (Fin n) R) : Prop :=
  (∀ n : ℕ, ∀ t : R, IsLowerHessenberg (M n t)) ∧
    ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n → ∀ t : R, IsTypeFibonacci t (M n t).det

/-- Definitional characterization of `IsFibonacciHessenberg`. -/
theorem isFibonacciHessenberg_def {R : Type*} [CommRing R]
    (M : (n : ℕ) → R → Matrix (Fin n) (Fin n) R) :
    IsFibonacciHessenberg M =
      ((∀ n : ℕ, ∀ t : R, IsLowerHessenberg (M n t)) ∧
        ∃ m : ℕ, 0 < m ∧ ∀ n : ℕ, m ≤ n → ∀ t : R, IsTypeFibonacci t (M n t).det) :=
  rfl

/-- The standard Lucas sequence `L_n = V_n(1, -1)` (`L_0 = 2`, `L_1 = 1`,
`L_{n+2} = L_{n+1} + L_n`). -/
abbrev lucasSeq (n : ℕ) : ℤ :=
  LinearRecurrence.lucasV (1 : ℤ) (-1) n

/-- Three-term Lucas recurrence `L_{n + 2} = L_{n + 1} + L_n`. -/
theorem lucasSeq_add_two (n : ℕ) :
    lucasSeq (n + 2) = lucasSeq (n + 1) + lucasSeq n := by
  simp only [lucasSeq, LinearRecurrence.lucasV_add_two, one_mul, neg_one_mul, sub_neg_eq_add]

/-- Classical Fibonacci representation of Lucas numbers: `L_m = F_{m - 1} + F_{m + 1}` for
`1 ≤ m`. -/
theorem lucasSeq_eq_fib_add_fib {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m) :
    (lucasSeq m : R) = (Nat.fib (m - 1) : R) + (Nat.fib (m + 1) : R) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  simp only [Nat.add_sub_cancel]
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasSeq]
  | one =>
    have h2 : lucasSeq 2 = 3 := by
      rw [lucasSeq_add_two 0]
      simp [lucasSeq]
    have hf3 : Nat.fib 3 = 2 := by decide
    rw [show (lucasSeq 2 : R) = ((lucasSeq 2 : ℤ) : R) from rfl, h2]
    rw [show (Nat.fib 3 : R) = ((Nat.fib 3 : ℕ) : R) from rfl, hf3]
    norm_num
  | more k ih0 ih1 =>
    have hrec : (lucasSeq (k + 3) : R) = (lucasSeq (k + 2) : R) + (lucasSeq (k + 1) : R) := by
      have h := congrArg (Int.cast (R := R)) (lucasSeq_add_two (k + 1))
      push_cast at h
      exact h
    have hf1 : (Nat.fib (k + 2) : R) = (Nat.fib k : R) + (Nat.fib (k + 1) : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k))
      push_cast at h
      exact h
    have hf2 : (Nat.fib (k + 4) : R) = (Nat.fib (k + 2) : R) + (Nat.fib (k + 3) : R) := by
      have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k + 2))
      push_cast at h
      exact h
    rw [show k + 1 + 1 + 1 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at ih1 ⊢
    calc (lucasSeq (k + 3) : R)
        = (lucasSeq (k + 2) : R) + (lucasSeq (k + 1) : R) := hrec
      _ = ((Nat.fib (k + 1) : R) + (Nat.fib (k + 3) : R)) +
            ((Nat.fib k : R) + (Nat.fib (k + 2) : R)) := by rw [ih1, ih0]
      _ = ((Nat.fib k : R) + (Nat.fib (k + 1) : R)) +
            ((Nat.fib (k + 2) : R) + (Nat.fib (k + 3) : R)) := by ring
      _ = (Nat.fib (k + 2) : R) + (Nat.fib (k + 4) : R) := by rw [← hf1, ← hf2]

end Definitions

/-! ### 2. The Seven Fibonacci-Hessenberg Matrix Families (Equations (6)–(12)) -/

section Matrices

variable {R : Type*} [Ring R]

/-- **Equation (6):** The `n × n` Fibonacci-Hessenberg matrix `C_{n,t}` with `2` on the main
diagonal except `t + 1` at `(n - 1, n - 1)`, `1` on the superdiagonal, and `1` below the main
diagonal. -/
def matrixC (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then 1
    else 0

/-- Definitional equation for `matrixC`. -/
theorem matrixC_def (n : ℕ) (t : R) :
    matrixC n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixC`. -/
@[simp, grind =]
theorem matrixC_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixC n t i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Every `matrixC n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixC (n : ℕ) (t : R) : IsLowerHessenberg (matrixC n t) := by
  intro i j hij
  rw [matrixC_apply]
  split_ifs <;> first | rfl | omega

/-- **Equation (7):** The `n × n` Fibonacci-Hessenberg matrix `D_{n,t}` obtained from `C_{n,t}` by
replacing the superdiagonal `1`s with `-1`. -/
def matrixD (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
    else if (i : ℕ) + 1 = j then -1
    else if (j : ℕ) < i then 1
    else 0

/-- Definitional equation for `matrixD`. -/
theorem matrixD_def (n : ℕ) (t : R) :
    matrixD n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixD`. -/
@[simp, grind =]
theorem matrixD_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixD n t i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Every `matrixD n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixD (n : ℕ) (t : R) : IsLowerHessenberg (matrixD n t) := by
  intro i j hij
  rw [matrixD_apply]
  split_ifs <;> first | rfl | omega

/-- **Equation (8):** The `n × n` Fibonacci-Hessenberg matrix `E_{n,t}` obtained from `D_{n,t}` by
replacing the `(0, 0)` entry `2` with `1` (for `2 ≤ n`; at `n = 1` the sole entry is `t + 1`). -/
def matrixE (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then
      if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
    else if (i : ℕ) + 1 = j then -1
    else if (j : ℕ) < i then 1
    else 0

/-- Definitional equation for `matrixE`. -/
theorem matrixE_def (n : ℕ) (t : R) :
    matrixE n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then
        if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixE`. -/
@[simp, grind =]
theorem matrixE_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixE n t i j =
      if (i : ℕ) = j then
        if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then 1
      else 0 :=
  rfl

/-- Every `matrixE n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixE (n : ℕ) (t : R) : IsLowerHessenberg (matrixE n t) := by
  intro i j hij
  rw [matrixE_apply]
  split_ifs <;> first | rfl | omega

/-- **Equation (9):** The `n × n` Fibonacci-Hessenberg matrix `F_{n,t}` with diagonal
`(2, ..., 2, t + 1)`, superdiagonal `-1`, and alternating entries `(-1)^(i - j)` below the main
diagonal (`j < i`). -/
def matrixF (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
    else if (i : ℕ) + 1 = j then -1
    else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
    else 0

/-- Definitional equation for `matrixF`. -/
theorem matrixF_def (n : ℕ) (t : R) :
    matrixF n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixF`. -/
@[simp, grind =]
theorem matrixF_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixF n t i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Every `matrixF n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixF (n : ℕ) (t : R) : IsLowerHessenberg (matrixF n t) := by
  intro i j hij
  rw [matrixF_apply]
  split_ifs <;> first | rfl | omega

/-- **Equation (10):** The `n × n` Fibonacci-Hessenberg matrix `G_{n,t}` obtained from `F_{n,t}` by
replacing the `(0, 0)` entry `2` with `1` (for `2 ≤ n`; at `n = 1` the sole entry is `t + 1`). -/
def matrixG (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then
      if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
    else if (i : ℕ) + 1 = j then -1
    else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
    else 0

/-- Definitional equation for `matrixG`. -/
theorem matrixG_def (n : ℕ) (t : R) :
    matrixG n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then
        if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixG`. -/
@[simp, grind =]
theorem matrixG_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixG n t i j =
      if (i : ℕ) = j then
        if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
      else if (i : ℕ) + 1 = j then -1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Every `matrixG n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixG (n : ℕ) (t : R) : IsLowerHessenberg (matrixG n t) := by
  intro i j hij
  rw [matrixG_apply]
  split_ifs <;> first | rfl | omega

/-- **Equation (11):** The `n × n` Fibonacci-Hessenberg matrix `H_{n,t}` obtained from `G_{n,t}` by
replacing the superdiagonal `-1`s with `1`. -/
def matrixH (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then
      if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
    else 0

/-- Definitional equation for `matrixH`. -/
theorem matrixH_def (n : ℕ) (t : R) :
    matrixH n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then
        if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixH`. -/
@[simp, grind =]
theorem matrixH_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixH n t i j =
      if (i : ℕ) = j then
        if (i : ℕ) + 1 = n then t + 1 else if (i : ℕ) = 0 then 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Every `matrixH n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixH (n : ℕ) (t : R) : IsLowerHessenberg (matrixH n t) := by
  intro i j hij
  rw [matrixH_apply]
  split_ifs <;> first | rfl | omega

/-- **Equation (12):** The `n × n` Fibonacci-Hessenberg matrix `K_{n,t}` obtained from `H_{n,t}` by
replacing the `(0, 0)` entry `1` with `2`. -/
def matrixK (n : ℕ) (t : R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j : Fin n ↦
    if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
    else 0

/-- Definitional equation for `matrixK`. -/
theorem matrixK_def (n : ℕ) (t : R) :
    matrixK n t = Matrix.of fun i j : Fin n ↦
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Entrywise evaluation of `matrixK`. -/
@[simp, grind =]
theorem matrixK_apply {n : ℕ} (t : R) (i j : Fin n) :
    matrixK n t i j =
      if (i : ℕ) = j then if (i : ℕ) + 1 = n then t + 1 else 2
      else if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) < i then (-1 : R) ^ ((i : ℕ) - (j : ℕ))
      else 0 :=
  rfl

/-- Every `matrixK n t` is lower Hessenberg. -/
theorem isLowerHessenberg_matrixK (n : ℕ) (t : R) : IsLowerHessenberg (matrixK n t) := by
  intro i j hij
  rw [matrixK_apply]
  split_ifs <;> first | rfl | omega

end Matrices

/-! ### 3. Checkerboard Sign Conjugation Symmetries -/

section SignConjugation

/-- The diagonal alternating-sign involution `S_n = diag((-1)^0, (-1)^1, ..., (-1)^{n-1})`. -/
def signDiagMatrix (R : Type*) [Ring R] (n : ℕ) : Matrix (Fin n) (Fin n) R :=
  Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)

/-- Definitional equation for `signDiagMatrix`. -/
theorem signDiagMatrix_def (R : Type*) [Ring R] (n : ℕ) :
    signDiagMatrix R n = Matrix.diagonal fun i : Fin n ↦ (-1 : R) ^ (i : ℕ) :=
  rfl

/-- Entrywise evaluation of `signDiagMatrix`. -/
@[simp, grind =]
theorem signDiagMatrix_apply (R : Type*) [Ring R] {n : ℕ} (i j : Fin n) :
    signDiagMatrix R n i j = if i = j then (-1 : R) ^ (i : ℕ) else 0 := by
  rw [signDiagMatrix_def, Matrix.diagonal_apply]

/-- `signDiagMatrix R n` squares to the identity matrix `1`. -/
@[simp]
theorem signDiagMatrix_mul_self (R : Type*) [Ring R] (n : ℕ) :
    signDiagMatrix R n * signDiagMatrix R n = 1 := by
  rw [signDiagMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with h
  · rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · rfl

/-- Conjugating any square matrix over a commutative ring by `signDiagMatrix R n` preserves
its determinant. -/
theorem det_signConj {R : Type*} [CommRing R] {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    (signDiagMatrix R n * M * signDiagMatrix R n).det = M.det := by
  have hdet1 : (signDiagMatrix R n).det * (signDiagMatrix R n).det = 1 := by
    rw [← Matrix.det_mul, signDiagMatrix_mul_self, Matrix.det_one]
  calc (signDiagMatrix R n * M * signDiagMatrix R n).det
      = (signDiagMatrix R n).det * M.det * (signDiagMatrix R n).det := by
          rw [Matrix.det_mul, Matrix.det_mul]
    _ = ((signDiagMatrix R n).det * (signDiagMatrix R n).det) * M.det := by ring
    _ = M.det := by rw [hdet1, one_mul]

/-- Entrywise evaluation of `signDiagMatrix R n * M * signDiagMatrix R n`. -/
private lemma signConj_apply {R : Type*} [Ring R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (signDiagMatrix R n * M * signDiagMatrix R n) i j =
      (-1 : R) ^ (i : ℕ) * M i j * (-1 : R) ^ (j : ℕ) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [signDiagMatrix_apply]
    · intro k _ hk
      simp [signDiagMatrix_apply, hk.symm]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · intro k _ hk
    simp [signDiagMatrix_apply, hk]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma neg_one_pow_conj_diag {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (-1 : R) ^ k * x * (-1 : R) ^ k = x := by
  calc (-1 : R) ^ k * x * (-1 : R) ^ k
      = (-1 : R) ^ (k + k) * x := by rw [pow_add]; ring
    _ = (-1 : R) ^ (2 * k) * x := by rw [two_mul]
    _ = x := by rw [pow_mul, neg_one_sq, one_pow, one_mul]

private lemma neg_one_pow_conj_sup {R : Type*} [CommRing R] (k : ℕ) (x : R) :
    (-1 : R) ^ k * x * (-1 : R) ^ (k + 1) = -x := by
  calc (-1 : R) ^ k * x * (-1 : R) ^ (k + 1)
      = (-1 : R) ^ (2 * k + 1) * x := by
          rw [show 2 * k + 1 = k + (k + 1) by omega, pow_add]; ring
    _ = -x := by rw [pow_succ, pow_mul, neg_one_sq, one_pow]; ring

private lemma neg_one_pow_conj_sub {R : Type*} [CommRing R] {a b : ℕ} (hba : b ≤ a) :
    (-1 : R) ^ a * (-1 : R) ^ (a - b) * (-1 : R) ^ b = 1 := by
  calc (-1 : R) ^ a * (-1 : R) ^ (a - b) * (-1 : R) ^ b
      = (-1 : R) ^ (a + (a - b + b)) := by rw [pow_add, pow_add]; ring
    _ = (-1 : R) ^ (2 * a) := by congr 1; omega
    _ = 1 := by rw [pow_mul, neg_one_sq, one_pow]

/-- Sign conjugation transforms `F_{n,t}` into `C_{n,t}` identically
(`S_n F_{n,t} S_n = C_{n,t}`). -/
@[simp]
theorem signConj_matrixF {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    signDiagMatrix R n * matrixF n t * signDiagMatrix R n = matrixC n t := by
  ext i j
  rw [signConj_apply, matrixF_apply, matrixC_apply]
  by_cases hij : (i : ℕ) = j
  · simp only [hij, ↓reduceIte, neg_one_pow_conj_diag]
  · by_cases hsup : (i : ℕ) + 1 = j
    · simp only [hij, hsup, ↓reduceIte]
      rw [← hsup, neg_one_pow_conj_sup, neg_neg]
    · by_cases hlt : (j : ℕ) < i
      · simp only [hij, hsup, hlt, ↓reduceIte]
        exact neg_one_pow_conj_sub (Nat.le_of_lt hlt)
      · simp [hij, hsup, hlt]

/-- Sign conjugation transforms `H_{n,t}` into `E_{n,t}` identically
(`S_n H_{n,t} S_n = E_{n,t}`). -/
@[simp]
theorem signConj_matrixH {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    signDiagMatrix R n * matrixH n t * signDiagMatrix R n = matrixE n t := by
  ext i j
  rw [signConj_apply, matrixH_apply, matrixE_apply]
  by_cases hij : (i : ℕ) = j
  · simp only [hij, ↓reduceIte, neg_one_pow_conj_diag]
  · by_cases hsup : (i : ℕ) + 1 = j
    · simp only [hij, hsup, ↓reduceIte]
      rw [← hsup, neg_one_pow_conj_sup]
    · by_cases hlt : (j : ℕ) < i
      · simp only [hij, hsup, hlt, ↓reduceIte]
        exact neg_one_pow_conj_sub (Nat.le_of_lt hlt)
      · simp [hij, hsup, hlt]

/-- Sign conjugation transforms `K_{n,t}` into `D_{n,t}` identically
(`S_n K_{n,t} S_n = D_{n,t}`). -/
@[simp]
theorem signConj_matrixK {R : Type*} [CommRing R] (n : ℕ) (t : R) :
    signDiagMatrix R n * matrixK n t * signDiagMatrix R n = matrixD n t := by
  ext i j
  rw [signConj_apply, matrixK_apply, matrixD_apply]
  by_cases hij : (i : ℕ) = j
  · simp only [hij, ↓reduceIte, neg_one_pow_conj_diag]
  · by_cases hsup : (i : ℕ) + 1 = j
    · simp only [hij, hsup, ↓reduceIte]
      rw [← hsup, neg_one_pow_conj_sup]
    · by_cases hlt : (j : ℕ) < i
      · simp only [hij, hsup, hlt, ↓reduceIte]
        exact neg_one_pow_conj_sub (Nat.le_of_lt hlt)
      · simp [hij, hsup, hlt]

end SignConjugation

/-! ### 4. General Determinant Formulas for Equations (6)–(12) -/

section Determinants

variable {R : Type*} [CommRing R]

/-- Transpose identity for uniform lower-Hessenberg matrices with constant subdiagonal `1` and
superdiagonal `s`. -/
private lemma transpose_lowerHessenbergUnif_eq (d0 s : R) (m : ℕ) :
    (Matrix.of fun i j : Fin m ↦
      if (i : ℕ) = j then if (i : ℕ) = 0 then d0 else 2
      else if (i : ℕ) + 1 = j then s
      else if (j : ℕ) < i then 1
      else 0)ᵀ =
      Matrix.hessenbergColMatrix
        (fun j i ↦ if i = j then if j = 0 then d0 else 2 else 1) (fun _ ↦ -s) m := by
  ext i j
  rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.hessenbergColMatrix_apply]
  by_cases hij : (i : ℕ) = j
  · simp [hij]
  · by_cases hlt : (i : ℕ) < j
    · have h1 : ¬(j : ℕ) = i := by omega
      have h2 : ¬(j : ℕ) + 1 = i := by omega
      have h3 : (i : ℕ) ≤ j := by omega
      simp [hij, hlt, h1, h2, h3]
    · have h3 : ¬(i : ℕ) ≤ j := by omega
      by_cases hsucc : (i : ℕ) = (j : ℕ) + 1
      · simp [hsucc]
      · have h1 : ¬(j : ℕ) = i := by omega
        have h2 : ¬(j : ℕ) + 1 = i := by omega
        simp [hlt, h3, hsucc, h1, h2]

/-- Uniform `2`-diagonal helper matrix for `C_{n,t}`, whose `k × k` determinant is `F_{k + 2}`. -/
private def matrixCUnif (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) = j then 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then 1
    else 0

private lemma det_matrixCUnif (k : ℕ) :
    (matrixCUnif (R := R) k).det = (Nat.fib (k + 2) : R) := by
  have hT : (matrixCUnif (R := R) k)ᵀ =
      Matrix.hessenbergColMatrix (fun j i ↦ if i = j then (2 : R) else 1) (fun _ ↦ -1) k := by
    have h := transpose_lowerHessenbergUnif_eq (R := R) 2 1 k
    simpa [matrixCUnif] using h
  rw [← Matrix.det_transpose, hT]
  refine Matrix.det_hessenbergColMatrix_eq_of_rec_one (u := fun m ↦ (Nat.fib (m + 2) : R))
    (by simp) fun j _ ↦ ?_
  have hfib_sum : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 1), (-1 : R) ^ (m - i) *
        (if i = m then (2 : R) else 1) * (Nat.fib (i + 2) : R)) =
        (Nat.fib (m + 3) : R) := by
    intro m
    induction m with
    | zero => simp [Nat.fib_add_two]
    | succ m ih =>
      have hsplit :
          (∑ i ∈ Finset.range (m + 2), (-1 : R) ^ (m + 1 - i) *
            (if i = m + 1 then (2 : R) else 1) * (Nat.fib (i + 2) : R)) =
            -(∑ i ∈ Finset.range (m + 1), (-1 : R) ^ (m - i) *
              (if i = m then (2 : R) else 1) * (Nat.fib (i + 2) : R)) +
              (Nat.fib (m + 2) : R) + 2 * (Nat.fib (m + 3) : R) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have hlt : ∀ i ∈ Finset.range m,
            (-1 : R) ^ (m + 1 - i) * (if i = m + 1 then (2 : R) else 1) * (Nat.fib (i + 2) : R) =
              -((-1 : R) ^ (m - i) * (if i = m then (2 : R) else 1) *
                (Nat.fib (i + 2) : R)) := by
          intro i hi
          have him : i < m := Finset.mem_range.mp hi
          have hne1 : i ≠ m + 1 := by omega
          have hne2 : i ≠ m := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1,
            ite_eq_right_iff.mpr fun h ↦ absurd h hne2,
            show m + 1 - i = (m - i) + 1 by omega, pow_succ']
          ring
        rw [Finset.sum_congr rfl hlt, Finset.sum_neg_distrib]
        simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte,
          show m + 1 - m = 1 by omega, pow_one,
          show (if m = m + 1 then (2 : R) else 1) = (1 : R) by simp]
        ring
      rw [hsplit, ih]
      have hfib1 : (Nat.fib (m + 4) : R) = (Nat.fib (m + 2) : R) + (Nat.fib (m + 3) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := m + 2))
        push_cast at h
        exact h
      rw [hfib1]
      ring
  rw [← hfib_sum j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : (∏ r ∈ Finset.Ico i j, (-1 : R)) = (-1 : R) ^ (j - i) := by
    rw [Finset.prod_const, Nat.card_Ico]
  rw [hprod]

/-- **Equation (6) determinant formula:** `det (C_{n,t}) = F_{n + 1} * t + F_n` for all `1 ≤ n`.
-/
theorem det_matrixC {n : ℕ} (hn : 1 ≤ n) (t : R) :
    (matrixC n t).det = (Nat.fib (n + 1) : R) * t + (Nat.fib n : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrow : matrixC (k + 1) t =
      (matrixCUnif (R := R) (k + 1)).updateRow (Fin.last k)
        (matrixCUnif (R := R) (k + 1) (Fin.last k) + Pi.single (Fin.last k) (t - 1)) := by
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = Fin.last k
      · subst hj
        simp [matrixC, matrixCUnif, Fin.last]
        ring
      · have hjlt : (j : ℕ) < k := by
          have hlt := j.isLt
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          omega
        have hkne : k ≠ (j : ℕ) := by omega
        have hk1ne : k + 1 ≠ (j : ℕ) := by omega
        simp [matrixC_apply, matrixCUnif, Fin.val_last, hkne, hk1ne, hjlt, hj]
    · have hine : (i : ℕ) + 1 ≠ k + 1 := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))
      rw [Matrix.updateRow_ne hi]
      simp only [matrixC_apply, matrixCUnif, Matrix.of_apply, hine, ↓reduceIte]
  have hsub : (matrixCUnif (R := R) (k + 1)).submatrix
      (Fin.castLE k.le_succ) (Fin.castLE k.le_succ) = matrixCUnif (R := R) k := by
    ext i j
    simp [matrixCUnif]
  rw [hrow, det_updateLastDiag_eq_add, hsub, det_matrixCUnif, det_matrixCUnif]
  have hfib := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k + 1))
  push_cast at hfib
  rw [show k + 1 + 2 = k + 3 by omega] at hfib
  rw [show (k + 1) + 2 = k + 3 by omega, hfib]
  ring

/-- Uniform `2`-diagonal helper matrix for `D_{n,t}`, whose `k × k` determinant is `F_{2k + 1}`. -/
private def matrixDUnif (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) = j then 2
    else if (i : ℕ) + 1 = j then -1
    else if (j : ℕ) < i then 1
    else 0

private lemma det_matrixDUnif (k : ℕ) :
    (matrixDUnif (R := R) k).det = (Nat.fib (2 * k + 1) : R) := by
  have hT : (matrixDUnif (R := R) k)ᵀ =
      Matrix.unitHessenbergColMatrix (fun j i ↦ if i = j then (2 : R) else 1) k := by
    have h := transpose_lowerHessenbergUnif_eq (R := R) 2 (-1) k
    rw [Matrix.unitHessenbergColMatrix_def]
    simpa [matrixDUnif] using h
  rw [← Matrix.det_transpose, hT]
  refine Matrix.det_unitHessenbergColMatrix_eq_of_rec_one (u := fun m ↦ (Nat.fib (2 * m + 1) : R))
    (by simp) fun j _ ↦ ?_
  have hfib_sum : ∀ m : ℕ,
      (∑ i ∈ Finset.range (m + 1), (if i = m then (2 : R) else 1) * (Nat.fib (2 * i + 1) : R)) =
        (Nat.fib (2 * (m + 1) + 1) : R) := by
    intro m
    induction m with
    | zero => simp [Nat.fib_add_two]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [↓reduceIte,
        show (if m = m + 1 then (2 : R) else 1) = (1 : R) by simp]
      rw [Finset.sum_range_succ] at ih
      simp only [↓reduceIte] at ih
      have hsub : (∑ x ∈ Finset.range m,
          (if x = m + 1 then (2 : R) else 1) * (Nat.fib (2 * x + 1) : R)) =
          (∑ x ∈ Finset.range m,
            (if x = m then (2 : R) else 1) * (Nat.fib (2 * x + 1) : R)) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxm : x < m := Finset.mem_range.mp hx
        simp [show x ≠ m + 1 by omega, show x ≠ m by omega]
      rw [hsub]
      have hf1 : (Nat.fib (2 * m + 4) : R) =
          (Nat.fib (2 * m + 2) : R) + (Nat.fib (2 * m + 3) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 2))
        push_cast at h
        exact h
      have hf2 : (Nat.fib (2 * m + 5) : R) =
          (Nat.fib (2 * m + 3) : R) + (Nat.fib (2 * m + 4) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 3))
        push_cast at h
        exact h
      rw [show 2 * (m + 1 + 1) + 1 = 2 * m + 5 by omega, hf2, hf1]
      rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega] at ih
      calc (∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) * (Nat.fib (2 * x + 1) : R)) +
            1 * (Nat.fib (2 * m + 1) : R) + 2 * (Nat.fib (2 * (m + 1) + 1) : R)
          = ((∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) * (Nat.fib (2 * x + 1) : R)) +
              2 * (Nat.fib (2 * m + 1) : R)) - (Nat.fib (2 * m + 1) : R) +
              2 * (Nat.fib (2 * m + 3) : R) := by
              rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]; ring
        _ = (Nat.fib (2 * m + 3) : R) - (Nat.fib (2 * m + 1) : R) +
              2 * (Nat.fib (2 * m + 3) : R) := by rw [ih]
        _ = (Nat.fib (2 * m + 3) : R) + ((Nat.fib (2 * m + 3) : R) - (Nat.fib (2 * m + 1) : R)) +
              (Nat.fib (2 * m + 3) : R) := by ring
        _ = (Nat.fib (2 * m + 3) : R) +
              ((Nat.fib (2 * m + 2) : R) + (Nat.fib (2 * m + 3) : R)) := by
              have hf0 : (Nat.fib (2 * m + 3) : R) =
                  (Nat.fib (2 * m + 1) : R) + (Nat.fib (2 * m + 2) : R) := by
                have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 1))
                push_cast at h
                exact h
              rw [hf0]; ring
  exact (hfib_sum j).symm

/-- **Equation (7) determinant formula:** `det (D_{n,t}) = F_{2n - 1} * t + F_{2n}` for all `1 ≤ n`.
-/
theorem det_matrixD {n : ℕ} (hn : 1 ≤ n) (t : R) :
    (matrixD n t).det = (Nat.fib (2 * n - 1) : R) * t + (Nat.fib (2 * n) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hrow : matrixD (k + 1) t =
      (matrixDUnif (R := R) (k + 1)).updateRow (Fin.last k)
        (matrixDUnif (R := R) (k + 1) (Fin.last k) + Pi.single (Fin.last k) (t - 1)) := by
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = Fin.last k
      · subst hj
        simp [matrixD, matrixDUnif, Fin.last]
        ring
      · have hjlt : (j : ℕ) < k := by
          have hlt := j.isLt
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          omega
        have hkne : k ≠ (j : ℕ) := by omega
        have hk1ne : k + 1 ≠ (j : ℕ) := by omega
        simp [matrixD_apply, matrixDUnif, Fin.val_last, hkne, hk1ne, hjlt, hj]
    · have hine : (i : ℕ) + 1 ≠ k + 1 := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))
      rw [Matrix.updateRow_ne hi]
      simp only [matrixD_apply, matrixDUnif, Matrix.of_apply, hine, ↓reduceIte]
  have hsub : (matrixDUnif (R := R) (k + 1)).submatrix
      (Fin.castLE k.le_succ) (Fin.castLE k.le_succ) = matrixDUnif (R := R) k := by
    ext i j
    simp [matrixDUnif]
  rw [hrow, det_updateLastDiag_eq_add, hsub, det_matrixDUnif, det_matrixDUnif]
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
  have hfib := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * k + 1))
  push_cast at hfib
  rw [hfib]
  ring

/-- Uniform helper matrix for `E_{n,t}` (`1` at `(0, 0)`, `2` on the rest of the diagonal), whose
`k × k` determinant is `F_{2k}` for `1 ≤ k` and `1` at `k = 0`. -/
private def matrixEUnif (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) = j then if (i : ℕ) = 0 then 1 else 2
    else if (i : ℕ) + 1 = j then -1
    else if (j : ℕ) < i then 1
    else 0

private lemma det_matrixEUnif {k : ℕ} (hk : 1 ≤ k) :
    (matrixEUnif (R := R) k).det = (Nat.fib (2 * k) : R) := by
  let u : ℕ → R := fun m ↦ if m = 0 then 1 else (Nat.fib (2 * m) : R)
  have hT : (matrixEUnif (R := R) k)ᵀ =
      Matrix.unitHessenbergColMatrix
        (fun j i ↦ if i = j then if j = 0 then (1 : R) else 2 else 1) k := by
    have h := transpose_lowerHessenbergUnif_eq (R := R) 1 (-1) k
    rw [Matrix.unitHessenbergColMatrix_def]
    simpa [matrixEUnif] using h
  have hrec : ∀ j : ℕ,
      u (j + 1) = ∑ i ∈ Finset.range (j + 1),
        (if i = j then if j = 0 then (1 : R) else 2 else 1) * u i := by
    intro j
    induction j with
    | zero => simp [u]
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      rw [Finset.sum_range_succ] at ih
      simp only [↓reduceIte] at ih
      have hsub : (∑ x ∈ Finset.range m, (if x = m + 1 then (2 : R) else 1) * u x) =
          (∑ x ∈ Finset.range m,
            (if x = m then if m = 0 then (1 : R) else 2 else 1) * u x) := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxm : x < m := Finset.mem_range.mp hx
        simp [show x ≠ m + 1 by omega, show x ≠ m by omega]
      rw [hsub]
      simp only [u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have hf1 : (Nat.fib (2 * m + 3) : R) =
          (Nat.fib (2 * m + 1) : R) + (Nat.fib (2 * m + 2) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 1))
        push_cast at h
        exact h
      have hf2 : (Nat.fib (2 * m + 4) : R) =
          (Nat.fib (2 * m + 2) : R) + (Nat.fib (2 * m + 3) : R) := by
        have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m + 2))
        push_cast at h
        exact h
      rw [show 2 * (m + 1 + 1) = 2 * m + 4 by omega, hf2, hf1]
      by_cases hm0 : m = 0
      · subst hm0
        simp [u] at ih ⊢
        ring
      · have hu_m : u (m + 1) = (Nat.fib (2 * m + 2) : R) := by
          simp [u, show 2 * (m + 1) = 2 * m + 2 by omega]
        have hu_m0 : u m = (Nat.fib (2 * m) : R) := by simp [u, hm0]
        have hf0 : (Nat.fib (2 * m + 2) : R) =
            (Nat.fib (2 * m) : R) + (Nat.fib (2 * m + 1) : R) := by
          have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * m))
          push_cast at h
          exact h
        simp only [hm0, ↓reduceIte] at ih
        simp only [hm0, show m ≠ m + 1 by omega, show 2 * (m + 1) = 2 * m + 2 by omega,
          ↓reduceIte]
        have hsum_eq :
            (∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) *
              if x = 0 then 1 else ↑(Nat.fib (2 * x))) + (Nat.fib (2 * m) : R) =
              (Nat.fib (2 * m + 1) : R) := by
          have h1 : (∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) * u x) +
              2 * (Nat.fib (2 * m) : R) =
              (Nat.fib (2 * m) : R) + (Nat.fib (2 * m + 1) : R) := by
            rw [← hu_m0, ← ih, hu_m, hf0, hu_m0]
          simp only [u] at h1
          calc (∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) *
                  if x = 0 then 1 else ↑(Nat.fib (2 * x))) + (Nat.fib (2 * m) : R)
              = ((∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) *
                  if x = 0 then 1 else ↑(Nat.fib (2 * x))) + 2 * (Nat.fib (2 * m) : R)) -
                  (Nat.fib (2 * m) : R) := by ring
            _ = ((Nat.fib (2 * m) : R) + (Nat.fib (2 * m + 1) : R)) -
                  (Nat.fib (2 * m) : R) := by rw [h1]
            _ = (Nat.fib (2 * m + 1) : R) := by ring
        calc (Nat.fib (2 * m + 2) : R) + ((Nat.fib (2 * m + 1) : R) + (Nat.fib (2 * m + 2) : R))
            = (Nat.fib (2 * m + 1) : R) + 2 * (Nat.fib (2 * m + 2) : R) := by ring
          _ = ((∑ x ∈ Finset.range m, (if x = m then (2 : R) else 1) *
                if x = 0 then 1 else ↑(Nat.fib (2 * x))) + 1 * (Nat.fib (2 * m) : R)) +
                2 * (Nat.fib (2 * m + 2) : R) := by rw [← hsum_eq]; ring
  rw [← Matrix.det_transpose, hT,
    Matrix.det_unitHessenbergColMatrix_eq_of_rec_one (by simp [u]) fun j _ ↦ hrec j]
  simp [u, show k ≠ 0 by omega]

/-- Determinant of `E_{1,t}`: `det (E_{1,t}) = t + 1`. -/
theorem det_matrixE_one (t : R) : (matrixE 1 t).det = t + 1 := by
  rw [Matrix.det_fin_one, matrixE_apply]
  simp

/-- **Equation (8) determinant formula:** `det (E_{n,t}) = F_{2n - 2} * t + F_{2n - 1}` for all
`2 ≤ n`. -/
theorem det_matrixE {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (matrixE n t).det = (Nat.fib (2 * n - 2) : R) * t + (Nat.fib (2 * n - 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let k := m + 1
  have hk1 : 1 ≤ k := by omega
  have hrow : matrixE (k + 1) t =
      (matrixEUnif (R := R) (k + 1)).updateRow (Fin.last k)
        (matrixEUnif (R := R) (k + 1) (Fin.last k) + Pi.single (Fin.last k) (t - 1)) := by
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = Fin.last k
      · subst hj
        have hkne0 : k ≠ 0 := by omega
        simp [matrixE, matrixEUnif, Fin.last, hkne0]
        ring
      · have hjlt : (j : ℕ) < k := by
          have hlt := j.isLt
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          omega
        have hkne : k ≠ (j : ℕ) := by omega
        have hk1ne : k + 1 ≠ (j : ℕ) := by omega
        simp [matrixE_apply, matrixEUnif, Fin.val_last, hkne, hk1ne, hjlt, hj]
    · have hine : (i : ℕ) + 1 ≠ k + 1 := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))
      rw [Matrix.updateRow_ne hi]
      simp only [matrixE_apply, matrixEUnif, Matrix.of_apply, hine, ↓reduceIte]
  have hsub : (matrixEUnif (R := R) (k + 1)).submatrix
      (Fin.castLE k.le_succ) (Fin.castLE k.le_succ) = matrixEUnif (R := R) k := by
    ext i j
    simp only [matrixEUnif, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE]
  rw [hrow, det_updateLastDiag_eq_add, hsub, det_matrixEUnif (by omega), det_matrixEUnif hk1]
  have hfib := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * k))
  push_cast at hfib
  rw [show 2 * (k + 1) - 2 = 2 * k by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) = 2 * k + 2 by omega, hfib]
  ring

/-- **Equation (9) determinant formula:** `det (F_{n,t}) = F_n + t * F_{n + 1}` for all `1 ≤ n`,
proved via `S_n F_{n,t} S_n = C_{n,t}`. -/
theorem det_matrixF {n : ℕ} (hn : 1 ≤ n) (t : R) :
    (matrixF n t).det = (Nat.fib n : R) + t * (Nat.fib (n + 1) : R) := by
  rw [← det_signConj (matrixF n t), signConj_matrixF, det_matrixC hn]
  ring

/-- **Equation (10) determinant formula for `n = 1`:** `det (G_{1,t}) = t + 1`. -/
theorem det_matrixG_one (t : R) : (matrixG 1 t).det = t + 1 := by
  rw [Matrix.det_fin_one, matrixG_apply]
  simp

/-- Sign-conjugated helper matrix `S_k G_{unif, k} S_k` for `G_{n,t}`, whose `k × k` determinant is
`F_k` for `1 ≤ k`. -/
private def matrixGConjUnif (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j : Fin k ↦
    if (i : ℕ) = j then if (i : ℕ) = 0 then 1 else 2
    else if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) < i then 1
    else 0

private lemma det_matrixGConjUnif {k : ℕ} (hk : 1 ≤ k) :
    (matrixGConjUnif (R := R) k).det = (Nat.fib k : R) := by
  let u : ℕ → R := fun m ↦ if m = 0 then 1 else (Nat.fib m : R)
  have hT : (matrixGConjUnif (R := R) k)ᵀ =
      Matrix.hessenbergColMatrix
        (fun j i ↦ if i = j then if j = 0 then (1 : R) else 2 else 1) (fun _ ↦ -1) k := by
    have h := transpose_lowerHessenbergUnif_eq (R := R) 1 1 k
    simpa [matrixGConjUnif] using h
  have hrec : ∀ j : ℕ,
      u (j + 1) = ∑ i ∈ Finset.range (j + 1),
        (∏ r ∈ Finset.Ico i j, (-1 : R)) *
          (if i = j then if j = 0 then (1 : R) else 2 else 1) * u i := by
    intro j
    have hprod_eq : ∀ (m : ℕ),
        (∑ i ∈ Finset.range (m + 1), (∏ r ∈ Finset.Ico i m, (-1 : R)) *
          (if i = m then if m = 0 then (1 : R) else 2 else 1) * u i) =
          ∑ i ∈ Finset.range (m + 1), (-1 : R) ^ (m - i) *
            (if i = m then if m = 0 then (1 : R) else 2 else 1) * u i := by
      intro m
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.prod_const, Nat.card_Ico]
    rw [hprod_eq]
    induction j with
    | zero => simp [u]
    | succ m ih =>
      have hsplit :
          (∑ i ∈ Finset.range (m + 2), (-1 : R) ^ (m + 1 - i) *
            (if i = m + 1 then if m + 1 = 0 then (1 : R) else 2 else 1) * u i) =
            -(∑ i ∈ Finset.range (m + 1), (-1 : R) ^ (m - i) *
              (if i = m then if m = 0 then (1 : R) else 2 else 1) * u i) +
              ((if m = 0 then (1 : R) else 2) - 1) * u m + 2 * u (m + 1) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
        have hlt : ∀ i ∈ Finset.range m,
            (-1 : R) ^ (m + 1 - i) *
              (if i = m + 1 then if m + 1 = 0 then (1 : R) else 2 else 1) * u i =
              -((-1 : R) ^ (m - i) *
                (if i = m then if m = 0 then (1 : R) else 2 else 1) * u i) := by
          intro i hi
          have him : i < m := Finset.mem_range.mp hi
          simp only [show i ≠ m + 1 by omega, show i ≠ m by omega, ↓reduceIte,
            show m + 1 - i = (m - i) + 1 by omega, pow_succ']
          ring
        rw [Finset.sum_congr rfl hlt, Finset.sum_neg_distrib]
        simp only [Nat.sub_self, pow_zero, one_mul, ↓reduceIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false,
          show m + 1 - m = 1 by omega, pow_one, show m ≠ m + 1 by omega]
        ring
      rw [hsplit, ← ih]
      by_cases hm0 : m = 0
      · subst hm0
        simp [u]
        norm_num
      · simp only [u, hm0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have hf1 : (Nat.fib (m + 2) : R) = (Nat.fib m : R) + (Nat.fib (m + 1) : R) := by
          have h := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := m))
          push_cast at h
          exact h
        rw [hf1]
        ring
  rw [← Matrix.det_transpose, hT,
    Matrix.det_hessenbergColMatrix_eq_of_rec_one (by simp [u]) fun j _ ↦ hrec j]
  simp [u, show k ≠ 0 by omega]

/-- **Equation (10) determinant formula:** `det (G_{n,t}) = F_{n - 2} + t * F_{n - 1}` for all
`2 ≤ n`. -/
theorem det_matrixG {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (matrixG n t).det = (Nat.fib (n - 2) : R) + t * (Nat.fib (n - 1) : R) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let k := m + 1
  have hk1 : 1 ≤ k := by omega
  have hconj : signDiagMatrix R (k + 1) * matrixG (k + 1) t * signDiagMatrix R (k + 1) =
      (matrixGConjUnif (R := R) (k + 1)).updateRow (Fin.last k)
        (matrixGConjUnif (R := R) (k + 1) (Fin.last k) + Pi.single (Fin.last k) (t - 1)) := by
    ext i j
    rw [signConj_apply, matrixG_apply]
    by_cases hi : i = Fin.last k
    · subst hi
      rw [Matrix.updateRow_self, Pi.add_apply, Pi.single_apply]
      by_cases hj : j = Fin.last k
      · subst hj
        have hkne0 : k ≠ 0 := by omega
        simp only [matrixGConjUnif, Matrix.of_apply, Fin.val_last, ↓reduceIte, hkne0,
          neg_one_pow_conj_diag]
        ring
      · have hjlt : (j : ℕ) < k := by
          have hlt := j.isLt
          have hne : (j : ℕ) ≠ k := fun h ↦ hj (Fin.ext h)
          omega
        have hkne : k ≠ (j : ℕ) := by omega
        have hk1ne : k + 1 ≠ (j : ℕ) := by omega
        simp only [matrixGConjUnif, Matrix.of_apply, Fin.val_last, hkne, ↓reduceIte, hk1ne, hjlt,
          hj, add_zero]
        exact neg_one_pow_conj_sub (Nat.le_of_lt hjlt)
    · have hine : (i : ℕ) + 1 ≠ k + 1 := fun h ↦ hi (Fin.ext (by rw [Fin.val_last]; omega))
      rw [Matrix.updateRow_ne hi]
      simp only [matrixGConjUnif, Matrix.of_apply, hine, ↓reduceIte]
      by_cases hij : (i : ℕ) = j
      · simp only [hij, ↓reduceIte, neg_one_pow_conj_diag]
      · by_cases hsup : (i : ℕ) + 1 = j
        · simp only [hij, hsup, ↓reduceIte]
          rw [← hsup, neg_one_pow_conj_sup, neg_neg]
        · by_cases hlt : (j : ℕ) < i
          · simp only [hij, hsup, hlt, ↓reduceIte]
            exact neg_one_pow_conj_sub (Nat.le_of_lt hlt)
          · simp [hij, hsup, hlt]
  have hsub : (matrixGConjUnif (R := R) (k + 1)).submatrix
      (Fin.castLE k.le_succ) (Fin.castLE k.le_succ) = matrixGConjUnif (R := R) k := by
    ext i j
    simp only [matrixGConjUnif, Matrix.submatrix_apply, Matrix.of_apply, Fin.val_castLE]
  rw [← det_signConj (matrixG (k + 1) t), hconj, det_updateLastDiag_eq_add, hsub,
    det_matrixGConjUnif (by omega), det_matrixGConjUnif hk1]
  have hfib := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k - 1))
  push_cast at hfib
  rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hfib
  rw [show k + 1 - 2 = k - 1 by omega, show k + 1 - 1 = k by omega, hfib]
  ring

/-- **Equation (11) determinant formula for `n = 1`:** `det (H_{1,t}) = t + 1`. -/
theorem det_matrixH_one (t : R) : (matrixH 1 t).det = t + 1 := by
  rw [Matrix.det_fin_one, matrixH_apply]
  simp

/-- **Equation (11) determinant formula:** `det (H_{n,t}) = F_{2n - 1} + t * F_{2n - 2}` for all
`2 ≤ n`, proved via `S_n H_{n,t} S_n = E_{n,t}`. -/
theorem det_matrixH {n : ℕ} (hn : 2 ≤ n) (t : R) :
    (matrixH n t).det = (Nat.fib (2 * n - 1) : R) + t * (Nat.fib (2 * n - 2) : R) := by
  rw [← det_signConj (matrixH n t), signConj_matrixH, det_matrixE hn]
  ring

/-- **Equation (12) determinant formula:** `det (K_{n,t}) = F_{2n} + t * F_{2n - 1}` for all
`1 ≤ n`, proved via `S_n K_{n,t} S_n = D_{n,t}`. -/
theorem det_matrixK {n : ℕ} (hn : 1 ≤ n) (t : R) :
    (matrixK n t).det = (Nat.fib (2 * n) : R) + t * (Nat.fib (2 * n - 1) : R) := by
  rw [← det_signConj (matrixK n t), signConj_matrixK, det_matrixD hn]
  ring

end Determinants

/-! ### 5. `IsFibonacciHessenberg` Instantiations and Table 1 Specializations -/

section TableOne

variable {R : Type*} [CommRing R]

/-- `C_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixC : IsFibonacciHessenberg (matrixC (R := R)) :=
  ⟨isLowerHessenberg_matrixC, 1, zero_lt_one, fun n hn t ↦
    ⟨n, Or.inl (by rw [det_matrixC hn, firstTypeFib_def])⟩⟩

/-- `D_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixD : IsFibonacciHessenberg (matrixD (R := R)) :=
  ⟨isLowerHessenberg_matrixD, 1, zero_lt_one, fun n hn t ↦ by
    refine ⟨2 * n - 1, Or.inr ?_⟩
    have hidx : 2 * n - 1 + 1 = 2 * n := by omega
    rw [det_matrixD hn, secondTypeFib_def, hidx]
    ring⟩

/-- `E_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixE : IsFibonacciHessenberg (matrixE (R := R)) :=
  ⟨isLowerHessenberg_matrixE, 2, by omega, fun n hn t ↦ by
    refine ⟨2 * n - 2, Or.inr ?_⟩
    have hidx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rw [det_matrixE hn, secondTypeFib_def, hidx]
    ring⟩

/-- `F_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixF : IsFibonacciHessenberg (matrixF (R := R)) :=
  ⟨isLowerHessenberg_matrixF, 1, zero_lt_one, fun n hn t ↦
    ⟨n, Or.inl (by rw [det_matrixF hn, firstTypeFib_def]; ring)⟩⟩

/-- `G_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixG : IsFibonacciHessenberg (matrixG (R := R)) :=
  ⟨isLowerHessenberg_matrixG, 2, by omega, fun n hn t ↦ by
    refine ⟨n - 2, Or.inl ?_⟩
    have hidx : n - 2 + 1 = n - 1 := by omega
    rw [det_matrixG hn, firstTypeFib_def, hidx]
    ring⟩

/-- `H_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixH : IsFibonacciHessenberg (matrixH (R := R)) :=
  ⟨isLowerHessenberg_matrixH, 2, by omega, fun n hn t ↦ by
    refine ⟨2 * n - 2, Or.inr ?_⟩
    have hidx : 2 * n - 2 + 1 = 2 * n - 1 := by omega
    rw [det_matrixH hn, secondTypeFib_def, hidx]⟩

/-- `K_{n,t}` is a Fibonacci-Hessenberg matrix family (Definition 2). -/
theorem isFibonacciHessenberg_matrixK : IsFibonacciHessenberg (matrixK (R := R)) :=
  ⟨isLowerHessenberg_matrixK, 1, zero_lt_one, fun n hn t ↦ by
    refine ⟨2 * n - 1, Or.inr ?_⟩
    have hidx : 2 * n - 1 + 1 = 2 * n := by omega
    rw [det_matrixK hn, secondTypeFib_def, hidx]⟩

/-- Table 1 (`C_{n,-1}`): `det (C_{n,-1}) = -F_{n - 1}` for all `1 ≤ n`. -/
theorem det_matrixC_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (matrixC (R := R) n (-1)).det = -(Nat.fib (n - 1) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [det_matrixC (by omega)]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := k))
  push_cast at hf
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega, hf]
  ring

/-- Table 1 (`C_{n,0}`): `det (C_{n,0}) = F_n` for all `1 ≤ n`. -/
theorem det_matrixC_zero {n : ℕ} (hn : 1 ≤ n) :
    (matrixC (R := R) n 0).det = (Nat.fib n : R) := by
  rw [det_matrixC hn]; ring

/-- Table 1 (`C_{n,1}`): `det (C_{n,1}) = F_{n + 2}` for all `1 ≤ n`. -/
theorem det_matrixC_one {n : ℕ} (hn : 1 ≤ n) :
    (matrixC (R := R) n 1).det = (Nat.fib (n + 2) : R) := by
  rw [det_matrixC hn]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n))
  push_cast at hf
  rw [hf]
  ring

/-- Table 1 (`C_{n,2}`): `det (C_{n,2}) = F_{n + 3}` for all `1 ≤ n`. -/
theorem det_matrixC_two {n : ℕ} (hn : 1 ≤ n) :
    (matrixC (R := R) n 2).det = (Nat.fib (n + 3) : R) := by
  rw [det_matrixC hn]
  have hf1 := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n))
  have hf2 := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n + 1))
  push_cast at hf1 hf2
  rw [hf2, hf1]
  ring

/-- Table 1 (`D_{n,-1}`): `det (D_{n,-1}) = F_{2n - 2}` for all `1 ≤ n`. -/
theorem det_matrixD_neg_one {n : ℕ} (hn : 1 ≤ n) :
    (matrixD (R := R) n (-1)).det = (Nat.fib (2 * n - 2) : R) := by
  rw [det_matrixD hn]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * n - 2))
  push_cast at hf
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`D_{n,0}`): `det (D_{n,0}) = F_{2n}` for all `1 ≤ n`. -/
theorem det_matrixD_zero {n : ℕ} (hn : 1 ≤ n) :
    (matrixD (R := R) n 0).det = (Nat.fib (2 * n) : R) := by
  rw [det_matrixD hn]; ring

/-- Table 1 (`D_{n,1}`): `det (D_{n,1}) = F_{2n + 1}` for all `1 ≤ n`. -/
theorem det_matrixD_one {n : ℕ} (hn : 1 ≤ n) :
    (matrixD (R := R) n 1).det = (Nat.fib (2 * n + 1) : R) := by
  rw [det_matrixD hn]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * n - 1))
  push_cast at hf
  rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`D_{n,2}`): `det (D_{n,2}) = L_{2n}` for all `1 ≤ n`. -/
theorem det_matrixD_two {n : ℕ} (hn : 1 ≤ n) :
    (matrixD (R := R) n 2).det = (lucasSeq (2 * n) : R) := by
  rw [det_matrixD hn, lucasSeq_eq_fib_add_fib (by omega)]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * n - 1))
  push_cast at hf
  rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - 1 + 2 = 2 * n + 1 by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`E_{n,-1}`): `det (E_{n,-1}) = F_{2n - 3}` for all `2 ≤ n`. -/
theorem det_matrixE_neg_one {n : ℕ} (hn : 2 ≤ n) :
    (matrixE (R := R) n (-1)).det = (Nat.fib (2 * n - 3) : R) := by
  rw [det_matrixE hn]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * n - 3))
  push_cast at hf
  rw [show 2 * n - 3 + 1 = 2 * n - 2 by omega, show 2 * n - 3 + 2 = 2 * n - 1 by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`E_{n,0}`): `det (E_{n,0}) = F_{2n - 1}` for all `2 ≤ n`. -/
theorem det_matrixE_zero {n : ℕ} (hn : 2 ≤ n) :
    (matrixE (R := R) n 0).det = (Nat.fib (2 * n - 1) : R) := by
  rw [det_matrixE hn]; ring

/-- Table 1 (`E_{n,1}`): `det (E_{n,1}) = F_{2n}` for all `2 ≤ n`. -/
theorem det_matrixE_one_val {n : ℕ} (hn : 2 ≤ n) :
    (matrixE (R := R) n 1).det = (Nat.fib (2 * n) : R) := by
  rw [det_matrixE hn]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * n - 2))
  push_cast at hf
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`E_{n,2}`): `det (E_{n,2}) = L_{2n - 1}` for all `2 ≤ n`. -/
theorem det_matrixE_two {n : ℕ} (hn : 2 ≤ n) :
    (matrixE (R := R) n 2).det = (lucasSeq (2 * n - 1) : R) := by
  rw [det_matrixE hn, lucasSeq_eq_fib_add_fib (by omega)]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := 2 * n - 2))
  push_cast at hf
  rw [show 2 * n - 2 + 1 = 2 * n - 1 by omega, show 2 * n - 2 + 2 = 2 * n by omega] at hf
  rw [show 2 * n - 1 - 1 = 2 * n - 2 by omega, show 2 * n - 1 + 1 = 2 * n by omega, hf]
  ring

/-- Table 1 (`G_{n,-1}`): `det (G_{n,-1}) = -F_{n - 3}` for all `3 ≤ n`. -/
theorem det_matrixG_neg_one {n : ℕ} (hn : 3 ≤ n) :
    (matrixG (R := R) n (-1)).det = -(Nat.fib (n - 3) : R) := by
  rw [det_matrixG (by omega)]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n - 3))
  push_cast at hf
  rw [show n - 3 + 1 = n - 2 by omega, show n - 3 + 2 = n - 1 by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`G_{n,0}`): `det (G_{n,0}) = F_{n - 2}` for all `2 ≤ n`. -/
theorem det_matrixG_zero {n : ℕ} (hn : 2 ≤ n) :
    (matrixG (R := R) n 0).det = (Nat.fib (n - 2) : R) := by
  rw [det_matrixG hn]; ring

/-- Table 1 (`G_{n,1}`): `det (G_{n,1}) = F_n` for all `2 ≤ n`. -/
theorem det_matrixG_one_val {n : ℕ} (hn : 2 ≤ n) :
    (matrixG (R := R) n 1).det = (Nat.fib n : R) := by
  rw [det_matrixG hn]
  have hf := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n - 2))
  push_cast at hf
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at hf
  rw [hf]
  ring

/-- Table 1 (`G_{n,2}`): `det (G_{n,2}) = F_{n + 1}` for all `2 ≤ n`. -/
theorem det_matrixG_two {n : ℕ} (hn : 2 ≤ n) :
    (matrixG (R := R) n 2).det = (Nat.fib (n + 1) : R) := by
  rw [det_matrixG hn]
  have hf1 := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n - 2))
  have hf2 := congrArg (Nat.cast (R := R)) (Nat.fib_add_two (n := n - 1))
  push_cast at hf1 hf2
  rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at hf1
  rw [show n - 1 + 1 = n by omega, show n - 1 + 2 = n + 1 by omega] at hf2
  rw [hf2, hf1]
  ring

/-- Table 1 (`K_{n,2}`): `det (K_{n,2}) = L_{2n}` for all `1 ≤ n`. -/
theorem det_matrixK_two {n : ℕ} (hn : 1 ≤ n) :
    (matrixK (R := R) n 2).det = (lucasSeq (2 * n) : R) := by
  rw [← det_signConj (matrixK n 2), signConj_matrixK, det_matrixD_two hn]

/-- Table 1 (`H_{n,2}`): `det (H_{n,2}) = L_{2n - 1}` for all `2 ≤ n`. -/
theorem det_matrixH_two {n : ℕ} (hn : 2 ≤ n) :
    (matrixH (R := R) n 2).det = (lucasSeq (2 * n - 1) : R) := by
  rw [← det_signConj (matrixH n 2), signConj_matrixH, det_matrixE_two hn]

end TableOne

end Papers.arxiv_2410_22915
