module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Yannick De
   Bruijn, Ping Liu, Clemens Thalhammer, "Spectra and pseudo-spectra of tridiagonal $k$-Toeplitz
   matrices and the topological origin of the non-Hermitian skin effect", arXiv:2401.12626 (v1),
   https://arxiv.org/abs/2401.12626. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12626.Defs
public import Papers.arxiv_2401_12626.Determinant

import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Transfer Matrix and Characteristic Identification for Tridiagonal $k$-Toeplitz Matrices

Algebraic $2 \times 2$ transfer-matrix machinery used in the proof of Theorem 3.2
(`thm_exponential_decay_tridiag_k_matrices`, `Pseudo_spectra.tex`) of
Ammari--Barandun--De Bruijn--Liu--Thalhammer (`arXiv:2401.12626v1`):

- `stepTransferMatrix`, `prefixTransferMatrix`, `periodTransferMatrix`: single-step, prefix, and
  full-period `2 × 2` transfer matrices for the three-term `k`-periodic recurrence.
- `transferSeq`, `tridiagToeplitzMatrix_sub_mulVec_transferSeq`: initial-value recurrence sequence
  solving rows `0 .. N - 2` of `(μ • 1 - A_N) *ᵥ v = 0` identically and leaving only row `N - 1`
  equal to `b_{(N-1)%k} * transferSeq N`.
- `charpoly_periodTransferMatrix_eq`: identifies the Schur upper-triangular diagonal entries of
  `periodTransferMatrix hk a b c μ` with `{z₁⁻¹, z₂⁻¹}` via `det(M) = (∏ c) / (∏ b) = z₁⁻¹ z₂⁻¹`.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped Matrix

namespace Papers.arxiv_2401_12626

/-! ### 1. $2 \times 2$ Transfer Matrix and Initial-Value Recurrence -/

/-- Single-step `2 × 2` transfer matrix advancing `(x_{n+1}, x_n)` to `(x_{n+2}, x_{n+1})` for
the recurrence `c_{n%k} x_n + (a_{(n+1)%k} - μ) x_{n+1} + b_{(n+1)%k} x_{n+2} = 0`. -/
def stepTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) (n : ℕ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  !![(μ - a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩,
      -c ⟨n % k, Nat.mod_lt _ hk⟩ / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩;
    1, 0]

/-- Definitional expansion of `stepTransferMatrix`. -/
theorem stepTransferMatrix_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) (n : ℕ) :
    stepTransferMatrix hk a b c μ n =
      !![(μ - a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩,
          -c ⟨n % k, Nat.mod_lt _ hk⟩ / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩;
        1, 0] := (rfl)

/-- Prefix product `T_{n-1} * ... * T_0` of `stepTransferMatrix`. -/
def prefixTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    ℕ → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => 1
  | n + 1 => stepTransferMatrix hk a b c μ n * prefixTransferMatrix hk a b c μ n

@[simp] theorem prefixTransferMatrix_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    prefixTransferMatrix hk a b c μ 0 = 1 := by
  rw [prefixTransferMatrix]

@[simp] theorem prefixTransferMatrix_succ {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (n : ℕ) :
    prefixTransferMatrix hk a b c μ (n + 1) =
      stepTransferMatrix hk a b c μ n * prefixTransferMatrix hk a b c μ n := by
  rw [prefixTransferMatrix]

/-- Full period-`k` transfer matrix `M(μ) = T_{k-1} * ... * T_0`. -/
def periodTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  prefixTransferMatrix hk a b c μ k

/-- Definitional expansion of `periodTransferMatrix`. -/
theorem periodTransferMatrix_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    periodTransferMatrix hk a b c μ = prefixTransferMatrix hk a b c μ k := (rfl)

/-- Continuity of `μ ↦ stepTransferMatrix hk a b c μ n`. -/
theorem continuous_stepTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (n : ℕ) :
    Continuous fun μ : ℂ ↦ stepTransferMatrix hk a b c μ n := by
  refine continuous_matrix fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · exact ((continuous_id.sub continuous_const).div_const _)
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- Continuity of `μ ↦ prefixTransferMatrix hk a b c μ n`. -/
theorem continuous_prefixTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (n : ℕ) :
    Continuous fun μ : ℂ ↦ prefixTransferMatrix hk a b c μ n := by
  induction n with
  | zero => simp only [prefixTransferMatrix_zero]; exact continuous_const
  | succ n ih =>
    simp only [prefixTransferMatrix_succ]
    exact (continuous_stepTransferMatrix hk a b c n).mul ih

private lemma stepTransferMatrix_periodic {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (n : ℕ) :
    stepTransferMatrix hk a b c μ (n + k) = stepTransferMatrix hk a b c μ n := by
  have h1 : (⟨(n + k + 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
      ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ :=
    Fin.ext (by dsimp only; rw [show n + k + 1 = (n + 1) + k by omega, Nat.add_mod_right])
  have h2 : (⟨(n + k) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨n % k, Nat.mod_lt _ hk⟩ :=
    Fin.ext (by dsimp only; exact Nat.add_mod_right n k)
  simp only [stepTransferMatrix_def, h1, h2]

private lemma stepTransferMatrix_add_mul_k {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (q s : ℕ) :
    stepTransferMatrix hk a b c μ (q * k + s) = stepTransferMatrix hk a b c μ s := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * k + s = (q * k + s) + k by ring, stepTransferMatrix_periodic, ih]

private lemma prefixTransferMatrix_add_mul_k_aux {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (μ : ℂ) (q r : ℕ) :
    prefixTransferMatrix hk a b c μ (q * k + r) =
      prefixTransferMatrix hk a b c μ r * prefixTransferMatrix hk a b c μ (q * k) := by
  induction r with
  | zero => simp
  | succ r ihr =>
    rw [show q * k + (r + 1) = (q * k + r) + 1 by omega, prefixTransferMatrix_succ, ihr,
      prefixTransferMatrix_succ, stepTransferMatrix_add_mul_k, Matrix.mul_assoc]

/-- Decomposition `prefixTransferMatrix (q * k + s) = prefixTransferMatrix s * (M(μ) ^ q)`. -/
theorem prefixTransferMatrix_add_mul_k {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (q s : ℕ) :
    prefixTransferMatrix hk a b c μ (q * k + s) =
      prefixTransferMatrix hk a b c μ s * (periodTransferMatrix hk a b c μ) ^ q := by
  have hmul : ∀ m : ℕ,
      prefixTransferMatrix hk a b c μ (m * k) = (periodTransferMatrix hk a b c μ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [Nat.succ_mul, prefixTransferMatrix_add_mul_k_aux, ihm, pow_succ', periodTransferMatrix]
  rw [prefixTransferMatrix_add_mul_k_aux, hmul]

private lemma det_stepTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) (n : ℕ) :
    (stepTransferMatrix hk a b c μ n).det =
      c ⟨n % k, Nat.mod_lt _ hk⟩ / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ := by
  rw [stepTransferMatrix_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Determinant of the period-`k` transfer matrix equals `(∏ c_i) / (∏ b_i)`. -/
theorem det_periodTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) :
    (periodTransferMatrix hk a b c μ).det = (∏ i : Fin k, c i) / (∏ i : Fin k, b i) := by
  have hprefix : ∀ n : ℕ, (prefixTransferMatrix hk a b c μ n).det =
      (∏ j ∈ Finset.range n, c ⟨j % k, Nat.mod_lt _ hk⟩) /
        (∏ j ∈ Finset.range n, b ⟨(j + 1) % k, Nat.mod_lt _ hk⟩) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prefixTransferMatrix_succ, Matrix.det_mul, det_stepTransferMatrix, ih,
        Finset.prod_range_succ, Finset.prod_range_succ]
      have hb_ne : b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ ≠ 0 :=
        Finset.prod_ne_zero_iff.mp hb _ (Finset.mem_univ _)
      have hprod_ne : (∏ j ∈ Finset.range n, b ⟨(j + 1) % k, Nat.mod_lt _ hk⟩) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mp hb _ (Finset.mem_univ _)
      field_simp [hb_ne, hprod_ne]
  rw [periodTransferMatrix, hprefix k]
  have hc_eq : (∏ j ∈ Finset.range k, c ⟨j % k, Nat.mod_lt _ hk⟩) = ∏ i : Fin k, c i := by
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ c ⟨j % k, Nat.mod_lt j hk⟩) k]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Nat.mod_eq_of_lt i.isLt]
  let e : Fin k ≃ Fin k :=
    { toFun := fun i ↦ ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩
      invFun := fun i ↦ ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩
      left_inv := fun i ↦ Fin.ext <| by
        dsimp only
        by_cases h : i.1 + 1 < k
        · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + k - 1 = i.1 + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        · have hi : i.1 = k - 1 := by have := i.isLt; omega
          rw [hi, Nat.sub_add_cancel hk, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)]
      right_inv := fun i ↦ Fin.ext <| by
        dsimp only
        by_cases h : i.1 = 0
        · rw [h, zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos),
            Nat.sub_add_cancel hk, Nat.mod_self]
        · have hi : 1 ≤ i.1 := Nat.one_le_iff_ne_zero.mpr h
          have hsub_lt : i.1 - 1 < k := by have := i.isLt; omega
          rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hsub_lt, Nat.sub_add_cancel hi, Nat.mod_eq_of_lt i.isLt] }
  have hb_eq : (∏ j ∈ Finset.range k, b ⟨(j + 1) % k, Nat.mod_lt _ hk⟩) = ∏ i : Fin k, b i := by
    rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ b ⟨(j + 1) % k, Nat.mod_lt _ hk⟩) k]
    exact Fintype.prod_equiv e _ b fun _ ↦ rfl
  rw [hc_eq, hb_eq]

private lemma mulVec_stepTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (y : ℕ → ℂ)
    (hrec : ∀ n : ℕ, c ⟨n % k, Nat.mod_lt _ hk⟩ * y n +
      (a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ - μ) * y (n + 1) +
      b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ * y (n + 2) = 0)
    (n : ℕ) :
    stepTransferMatrix hk a b c μ n *ᵥ ![y (n + 1), y n] = ![y (n + 2), y (n + 1)] := by
  have hb_ne : b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hb _ (Finset.mem_univ _)
  ext i
  fin_cases i
  · have hrow0 : (stepTransferMatrix hk a b c μ n *ᵥ ![y (n + 1), y n]) 0 =
        ((μ - a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) * y (n + 1) +
          (-c ⟨n % k, Nat.mod_lt _ hk⟩ / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) * y n := by
      simp [stepTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    change (stepTransferMatrix hk a b c μ n *ᵥ ![y (n + 1), y n]) 0 = y (n + 2)
    rw [hrow0]
    have h := hrec n
    field_simp [hb_ne]
    linear_combination -h
  · simp [stepTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma mulVec_prefixTransferMatrix {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (y : ℕ → ℂ)
    (hrec : ∀ n : ℕ, c ⟨n % k, Nat.mod_lt _ hk⟩ * y n +
      (a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ - μ) * y (n + 1) +
      b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ * y (n + 2) = 0)
    (n : ℕ) :
    prefixTransferMatrix hk a b c μ n *ᵥ ![y 1, y 0] = ![y (n + 1), y n] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefixTransferMatrix_succ, ← Matrix.mulVec_mulVec, ih,
      mulVec_stepTransferMatrix hk a b c μ hb y hrec n]

/-- Initial-value solution sequence `(x_n)` starting at `x_0 = 1`, `x_1 = (μ - a_0)/b_0`. -/
def transferSeq {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) (n : ℕ) : ℂ :=
  (prefixTransferMatrix hk a b c μ n *ᵥ ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, 1]) 1

/-- Definitional expansion of `transferSeq`. -/
theorem transferSeq_def {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) (n : ℕ) :
    transferSeq hk a b c μ n =
      (prefixTransferMatrix hk a b c μ n *ᵥ ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, 1]) 1 := (rfl)

@[simp] theorem transferSeq_zero {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    transferSeq hk a b c μ 0 = 1 := by
  simp [transferSeq]

@[simp] theorem transferSeq_one {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) :
    transferSeq hk a b c μ 1 = (μ - a ⟨0, hk⟩) / b ⟨0, hk⟩ := by
  simp [transferSeq, stepTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma transferSeq_pair {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ) (n : ℕ) :
    prefixTransferMatrix hk a b c μ n *ᵥ ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, 1] =
      ![transferSeq hk a b c μ (n + 1), transferSeq hk a b c μ n] := by
  ext i
  fin_cases i
  · have hsucc : (prefixTransferMatrix hk a b c μ (n + 1) *ᵥ
        ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, 1]) 1 =
        (stepTransferMatrix hk a b c μ n *ᵥ
          (prefixTransferMatrix hk a b c μ n *ᵥ ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, 1])) 1 := by
      rw [prefixTransferMatrix_succ, ← Matrix.mulVec_mulVec]
    simpa [transferSeq, stepTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      hsucc.symm
  · rfl

/-- Three-term recurrence satisfied by `transferSeq` for all `n : ℕ`. -/
theorem transferSeq_rec {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ) (μ : ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (n : ℕ) :
    c ⟨n % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ n +
      (a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ - μ) * transferSeq hk a b c μ (n + 1) +
      b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ (n + 2) = 0 := by
  have hb_ne : b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hb _ (Finset.mem_univ _)
  have h0 : transferSeq hk a b c μ (n + 2) =
      (prefixTransferMatrix hk a b c μ (n + 1) *ᵥ ![(μ - a ⟨0, hk⟩) / b ⟨0, hk⟩, 1]) 0 := by
    rw [transferSeq_pair]; simp
  rw [prefixTransferMatrix_succ, ← Matrix.mulVec_mulVec, transferSeq_pair] at h0
  have hrow0 : (stepTransferMatrix hk a b c μ n *ᵥ
      ![transferSeq hk a b c μ (n + 1), transferSeq hk a b c μ n]) 0 =
      ((μ - a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) *
          transferSeq hk a b c μ (n + 1) +
        (-c ⟨n % k, Nat.mod_lt _ hk⟩ / b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩) *
          transferSeq hk a b c μ n := by
    simp [stepTransferMatrix_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hrow0] at h0
  field_simp [hb_ne] at h0
  linear_combination h0

/-- For `2 ≤ N`, `(μ • 1 - tridiagToeplitzMatrix hk a b c N) *ᵥ v` vanishes identically in rows
`0 .. N - 2` and equals `b_{(N-1)%k} * transferSeq N` in row `N - 1`. -/
theorem tridiagToeplitzMatrix_sub_mulVec_transferSeq {k : ℕ} (hk : 0 < k)
    (a b c : Fin k → ℂ) (μ : ℂ) (hb : ∏ i : Fin k, b i ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    let v : Fin N → ℂ := fun i ↦ transferSeq hk a b c μ i.1
    ∀ i : Fin N,
      ((μ • (1 : Matrix (Fin N) (Fin N) ℂ) - tridiagToeplitzMatrix hk a b c N) *ᵥ v) i =
        if i.1 = N - 1 then
          b ⟨(N - 1) % k, Nat.mod_lt _ hk⟩ * transferSeq hk a b c μ N
        else 0 := by
  intro v i
  let A := tridiagToeplitzMatrix hk a b c N
  have hsum : ((μ • (1 : Matrix (Fin N) (Fin N) ℂ) - A) *ᵥ v) i =
      μ * v i - ∑ j : Fin N, A i j * v j := by
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, sub_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hrow : ∀ r : Fin N,
      ∑ j : Fin N, A r j * v j =
        (if h0 : 0 < r.1 then
          c ⟨(r.1 - 1) % k, Nat.mod_lt _ hk⟩ * v ⟨r.1 - 1, by omega⟩ else 0) +
        a ⟨r.1 % k, Nat.mod_lt _ hk⟩ * v r +
        (if h1 : r.1 + 1 < N then
          b ⟨r.1 % k, Nat.mod_lt _ hk⟩ * v ⟨r.1 + 1, h1⟩ else 0) := by
    intro r
    have hsplit : ∀ j : Fin N, A r j * v j =
        (if j = r then a ⟨r.1 % k, Nat.mod_lt _ hk⟩ * v r else 0) +
        (if j.1 = r.1 + 1 then b ⟨r.1 % k, Nat.mod_lt _ hk⟩ * v j else 0) +
        (if j.1 + 1 = r.1 then c ⟨j.1 % k, Nat.mod_lt _ hk⟩ * v j else 0) := by
      intro j
      by_cases hij : j = r
      · subst hij; simp [A]
      · have hne : r.1 ≠ j.1 := fun h ↦ hij (Fin.ext h.symm)
        have hjr : j.1 = r.1 + 1 ↔ r.1 + 1 = j.1 := eq_comm
        simp only [A, tridiagToeplitzMatrix_apply, tridiagCoeff_def, hij, ↓reduceIte, hne, hjr]
        by_cases h1 : r.1 + 1 = j.1
        · have h2 : ¬ j.1 + 1 = r.1 := by omega
          simp [h1, h2]
        · by_cases h2 : j.1 + 1 = r.1 <;> simp [h1, h2]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hb_sum : (∑ j : Fin N, if j.1 = r.1 + 1 then
        b ⟨r.1 % k, Nat.mod_lt _ hk⟩ * v j else 0) =
        if h1 : r.1 + 1 < N then b ⟨r.1 % k, Nat.mod_lt _ hk⟩ * v ⟨r.1 + 1, h1⟩ else 0 := by
      split_ifs with h1
      · rw [Finset.sum_eq_single ⟨r.1 + 1, h1⟩]
        · simp
        · intro j _ hj; simp [show j.1 ≠ r.1 + 1 from fun h ↦ hj (Fin.ext h)]
        · simp
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ r.1 + 1 by omega]
    have hc_sum : (∑ j : Fin N, if j.1 + 1 = r.1 then
        c ⟨j.1 % k, Nat.mod_lt _ hk⟩ * v j else 0) =
        if _ : 0 < r.1 then
          c ⟨(r.1 - 1) % k, Nat.mod_lt _ hk⟩ * v ⟨r.1 - 1, by omega⟩ else 0 := by
      split_ifs with h0
      · rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
        · simp [Nat.sub_add_cancel h0]
        · intro j _ hj; simp [show j.1 + 1 ≠ r.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
        · simp
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ r.1 by omega]
    rw [hb_sum, hc_sum]; ring
  rw [hsum, hrow i]
  by_cases hi0 : i.1 = 0
  · have hi_ne : i.1 ≠ N - 1 := by omega
    have h1_lt : i.1 + 1 < N := by omega
    have hb0_ne : b ⟨0, hk⟩ ≠ 0 := Finset.prod_ne_zero_iff.mp hb _ (Finset.mem_univ _)
    have h0_fin : (⟨i.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ :=
      Fin.ext (by dsimp only; simp [hi0])
    have hv0 : v i = 1 := by simp [v, hi0]
    have hv1 : v ⟨i.1 + 1, h1_lt⟩ = (μ - a ⟨0, hk⟩) / b ⟨0, hk⟩ := by simp [v, hi0]
    have hnot0 : ¬ 0 < i.1 := by omega
    simp only [hnot0, ↓reduceDIte, zero_add, h1_lt, hi_ne, ↓reduceIte, h0_fin, hv0, hv1]
    field_simp [hb0_ne]; ring
  · have hi_pos : 0 < i.1 := Nat.pos_of_ne_zero hi0
    obtain ⟨m, hm⟩ : ∃ m, i.1 = m + 1 := ⟨i.1 - 1, by omega⟩
    have hrec := transferSeq_rec hk a b c μ hb m
    have hm1 : (⟨i.1 % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨(m + 1) % k, Nat.mod_lt _ hk⟩ :=
      Fin.ext (by dsimp only; rw [hm])
    have hm0 : (⟨(i.1 - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨m % k, Nat.mod_lt _ hk⟩ :=
      Fin.ext (by dsimp only; rw [hm, Nat.add_sub_cancel])
    have hv_prev : v ⟨i.1 - 1, by omega⟩ = transferSeq hk a b c μ m := by simp [v, hm]
    have hv_curr : v i = transferSeq hk a b c μ (m + 1) := by simp [v, hm]
    by_cases hilast : i.1 = N - 1
    · have h1_not : ¬ i.1 + 1 < N := by omega
      have hN1 : (⟨(N - 1) % k, Nat.mod_lt _ hk⟩ : Fin k) =
          ⟨(m + 1) % k, Nat.mod_lt _ hk⟩ := Fin.ext (by dsimp only; rw [← hilast, hm])
      have hxN : transferSeq hk a b c μ N = transferSeq hk a b c μ (m + 2) := by
        congr 1; omega
      simp only [hi_pos, h1_not, ↓reduceDIte, add_zero, hm0, hm1, hv_prev, hv_curr]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hilast h), hN1, hxN]
      linear_combination -hrec
    · have h1_lt : i.1 + 1 < N := by have := i.isLt; omega
      have hv_next : v ⟨i.1 + 1, h1_lt⟩ = transferSeq hk a b c μ (m + 2) := by simp [v, hm]
      simp only [hi_pos, ↓reduceDIte, h1_lt, hilast, ↓reduceIte, hm0, hm1, hv_prev, hv_curr,
        hv_next]
      linear_combination -hrec

/-- Spectral identification for `periodTransferMatrix`: for any nonzero roots `z₁, z₂` factoring
`det(f(z) - μ I) = A z⁻¹ (z - z₁)(z - z₂)`, every Schur upper-triangularization
`R = star U * periodTransferMatrix hk a b c μ * U` has diagonal entries `{z₁⁻¹, z₂⁻¹}`. -/
theorem charpoly_periodTransferMatrix_eq {k : ℕ} (hk : 0 < k) (a b c : Fin k → ℂ)
    (hb : ∏ i : Fin k, b i ≠ 0) (hc : ∏ i : Fin k, c i ≠ 0) (μ : ℂ) :
    ∃ z₁ z₂ : ℂ, z₁ ≠ 0 ∧ z₂ ≠ 0 ∧
      (∀ z : ℂ, z ≠ 0 →
        (tridiagSymbol hk a b c z - μ • 1).det =
          ((-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i) * z⁻¹ * (z - z₁) * (z - z₂)) ∧
      (∀ U ∈ Matrix.unitaryGroup (Fin 2) ℂ,
        (star U * periodTransferMatrix hk a b c μ * U).IsUpperTriangular →
          let R := star U * periodTransferMatrix hk a b c μ * U
          (R 0 0 = z₁⁻¹ ∧ R 1 1 = z₂⁻¹) ∨ (R 0 0 = z₂⁻¹ ∧ R 1 1 = z₁⁻¹)) := by
  obtain ⟨z₁, z₂, hz₁, hz₂, hfac⟩ := exists_tridiagQuad_roots hk a b c μ hb hc
  have hdet₁ : (tridiagSymbol hk a b c z₁ - μ • 1).det = 0 := by
    rw [hfac z₁ hz₁, sub_self, mul_zero, zero_mul]
  obtain ⟨w, hw_ne, hw_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet₁
  let y : ℕ → ℂ := fun n ↦ z₁⁻¹ ^ (n / k) * w ⟨n % k, Nat.mod_lt n hk⟩
  have hy_rec : ∀ n : ℕ, c ⟨n % k, Nat.mod_lt _ hk⟩ * y n +
      (a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ - μ) * y (n + 1) +
      b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ * y (n + 2) = 0 := by
    intro n
    set q := (n + 1) / k
    set r : Fin k := ⟨(n + 1) % k, Nat.mod_lt (n + 1) hk⟩
    have hdivmod : q * k + r.1 = n + 1 := by
      simpa [q, r, mul_comm] using Nat.div_add_mod (n + 1) k
    have hrow := congrFun hw_ker r
    rw [Pi.zero_apply] at hrow
    have hrow' :
        (if r.1 = 0 then z₁ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
            w ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0) +
          ((if _ : 0 < r.1 then
            c ⟨r.1 - 1, by omega⟩ * w ⟨r.1 - 1, by omega⟩ else 0) +
            (a r - μ) * w r +
            (if hrk : r.1 + 1 < k then b r * w ⟨r.1 + 1, hrk⟩ else 0)) +
          (if r.1 = k - 1 then
            z₁⁻¹ * b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * w ⟨0, hk⟩ else 0) = 0 := by
      have hsub : (tridiagSymbol hk a b c z₁ - μ • 1) *ᵥ w =
          (z₁ • blockAPlus1 hk c + (blockA0 a b c - μ • 1) +
            z₁⁻¹ • blockAMinus1 hk b) *ᵥ w := by
        congr 1; rw [tridiagSymbol_def]; abel
      rw [hsub] at hrow
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        at hrow
      have hA1 : (blockAPlus1 hk c *ᵥ w) r =
          if r.1 = 0 then c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
            w ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0 := by
        change ∑ j : Fin k, blockAPlus1 hk c r j * w j = _
        rw [Finset.sum_eq_single ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩]
        · simp [blockAPlus1_apply]
        · intro j _ hj; simp [blockAPlus1_apply, show j.1 ≠ k - 1 from fun h ↦ hj (Fin.ext h)]
        · simp
      have hAm1 : (blockAMinus1 hk b *ᵥ w) r =
          if r.1 = k - 1 then b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * w ⟨0, hk⟩ else 0 := by
        change ∑ j : Fin k, blockAMinus1 hk b r j * w j = _
        rw [Finset.sum_eq_single ⟨0, hk⟩]
        · simp [blockAMinus1_apply]
        · intro j _ hj; simp [blockAMinus1_apply, show j.1 ≠ 0 from fun h ↦ hj (Fin.ext h)]
        · simp
      have hA0 : ((blockA0 a b c - μ • 1) *ᵥ w) r =
          (if _ : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * w ⟨r.1 - 1, by omega⟩ else 0) +
            (a r - μ) * w r +
            (if hrk : r.1 + 1 < k then b r * w ⟨r.1 + 1, hrk⟩ else 0) := by
        rw [← blockA0_sub_const]
        change ∑ j : Fin k, blockA0 (fun i ↦ a i - μ) b c r j * w j = _
        have hsplit : ∀ j : Fin k, blockA0 (fun i ↦ a i - μ) b c r j * w j =
            (if j = r then (a r - μ) * w r else 0) +
            (if j.1 = r.1 + 1 then b r * w j else 0) +
            (if j.1 + 1 = r.1 then c j * w j else 0) := fun j ↦ by
          by_cases hij : j = r
          · subst hij; simp [blockA0_apply]
          · have hne : r.1 ≠ j.1 := fun h ↦ hij (Fin.ext h.symm)
            have hjr : j.1 = r.1 + 1 ↔ r.1 + 1 = j.1 := eq_comm
            simp only [blockA0_apply, hij, ↓reduceIte, hne, hjr]
            by_cases h1 : r.1 + 1 = j.1
            · have h2 : ¬ j.1 + 1 = r.1 := by omega
              simp [h1, h2]
            · by_cases h2 : j.1 + 1 = r.1 <;> simp [h1, h2]
        simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hs1 : (∑ j : Fin k, if j.1 = r.1 + 1 then b r * w j else 0) =
            if hrk : r.1 + 1 < k then b r * w ⟨r.1 + 1, hrk⟩ else 0 := by
          split_ifs with hrk
          · rw [Finset.sum_eq_single ⟨r.1 + 1, hrk⟩]
            · simp
            · intro j _ hj; simp [show j.1 ≠ r.1 + 1 from fun h ↦ hj (Fin.ext h)]
            · simp
          · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 ≠ r.1 + 1 by omega]
        have hs2 : (∑ j : Fin k, if j.1 + 1 = r.1 then c j * w j else 0) =
            if _ : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * w ⟨r.1 - 1, by omega⟩ else 0 := by
          split_ifs with hr0
          · rw [Finset.sum_eq_single ⟨r.1 - 1, by omega⟩]
            · simp [Nat.sub_add_cancel hr0]
            · intro j _ hj; simp [show j.1 + 1 ≠ r.1 from fun h ↦ hj (Fin.ext (by dsimp; omega))]
            · simp
          · exact Finset.sum_eq_zero fun j _ ↦ by simp [show j.1 + 1 ≠ r.1 by omega]
        rw [hs1, hs2]; ring
      rw [hA1, hA0, hAm1] at hrow
      by_cases hr0 : r.1 = 0 <;> by_cases hrk : r.1 = k - 1 <;>
        simp only [hr0, hrk, ↓reduceIte] at hrow ⊢ <;> split_ifs at hrow ⊢ <;>
        first | omega | linear_combination hrow
    have hc_eq : c ⟨n % k, Nat.mod_lt _ hk⟩ * y n = z₁⁻¹ ^ q *
        ((if r.1 = 0 then z₁ * c ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ *
            w ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ else 0) +
          (if _ : 0 < r.1 then c ⟨r.1 - 1, by omega⟩ * w ⟨r.1 - 1, by omega⟩ else 0)) := by
      by_cases hr0 : r.1 = 0
      · have hq : 0 < q := by
          rcases Nat.eq_zero_or_pos q with h0 | hpos
          · exfalso; rw [h0, zero_mul, hr0] at hdivmod; omega
          · exact hpos
        have hn : n = (q - 1) * k + (k - 1) := by
          have : (q - 1) * k + k = q * k := by
            rw [← Nat.add_one_mul, Nat.sub_add_cancel hq]
          omega
        have hdiv_n : n / k = q - 1 := by
          rw [hn, mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.sub_lt hk Nat.one_pos),
            add_zero]
        have hmod_n : (⟨n % k, Nat.mod_lt n hk⟩ : Fin k) = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ :=
          Fin.ext (by dsimp only; rw [hn, mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (Nat.sub_lt hk Nat.one_pos)])
        have hpow : z₁⁻¹ ^ (q - 1) = z₁⁻¹ ^ q * z₁ := by
          conv_rhs =>
            rw [← Nat.sub_add_cancel hq, pow_succ, mul_assoc, inv_mul_cancel₀ hz₁, mul_one]
        simp only [y, hdiv_n, hmod_n, hr0, ↓reduceIte, lt_self_iff_false, ↓reduceDIte, add_zero]
        rw [hpow]; ring
      · have hr_pos : 0 < r.1 := Nat.pos_of_ne_zero hr0
        have hn : n = q * k + (r.1 - 1) := by omega
        have hdiv_n : n / k = q := by
          rw [hn, mul_comm, Nat.mul_add_div hk,
            Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) r.isLt), add_zero]
        have hmod_n : (⟨n % k, Nat.mod_lt n hk⟩ : Fin k) = ⟨r.1 - 1, by omega⟩ :=
          Fin.ext (by dsimp only; rw [hn, mul_comm, Nat.mul_add_mod,
            Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) r.isLt)])
        simp only [y, hdiv_n, hmod_n, hr0, ↓reduceIte, hr_pos, ↓reduceDIte, zero_add]
        ring
    have hb_eq : b ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ * y (n + 2) = z₁⁻¹ ^ q *
        ((if hrk : r.1 + 1 < k then b r * w ⟨r.1 + 1, hrk⟩ else 0) +
          (if r.1 = k - 1 then
            z₁⁻¹ * b ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ * w ⟨0, hk⟩ else 0)) := by
      by_cases hrk : r.1 + 1 < k
      · have hn2 : n + 2 = q * k + (r.1 + 1) := by omega
        have hdiv2 : (n + 2) / k = q := by
          rw [hn2, mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hrk, add_zero]
        have hmod2 : (⟨(n + 2) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨r.1 + 1, hrk⟩ :=
          Fin.ext (by dsimp only; rw [hn2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrk])
        have hr_ne : r.1 ≠ k - 1 := by omega
        simp only [y, hdiv2, hmod2, hrk, ↓reduceDIte, hr_ne, ↓reduceIte, add_zero]
        change b r * (z₁⁻¹ ^ q * w ⟨r.1 + 1, hrk⟩) = _; ring
      · have hr_eq : r.1 = k - 1 := Nat.le_antisymm (Nat.le_sub_one_of_lt r.isLt)
          (Nat.sub_le_of_le_add (not_lt.mp hrk))
        have hn2 : n + 2 = (q + 1) * k + 0 := by rw [Nat.add_mul, one_mul]; omega
        have hdiv2 : (n + 2) / k = q + 1 := by
          rw [hn2, mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt hk, add_zero]
        have hmod2 : (⟨(n + 2) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨0, hk⟩ :=
          Fin.ext (by dsimp only; rw [hn2, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk])
        have hr_fin : r = ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩ := Fin.ext hr_eq
        rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hrk),
          ite_eq_left_iff.mpr (fun h ↦ absurd hr_eq h), zero_add]
        simp only [y, hdiv2, hmod2, pow_succ]
        change b r * (z₁⁻¹ ^ q * z₁⁻¹ * w ⟨0, hk⟩) = _
        rw [hr_fin]; ring
    have ha_eq : (a ⟨(n + 1) % k, Nat.mod_lt _ hk⟩ - μ) * y (n + 1) =
        z₁⁻¹ ^ q * ((a r - μ) * w r) := by
      change (a r - μ) * (z₁⁻¹ ^ q * w r) = _; ring
    rw [hc_eq, ha_eq, hb_eq]
    linear_combination z₁⁻¹ ^ q * hrow'
  have hy_k : ∀ s : ℕ, y (k + s) = z₁⁻¹ * y s := fun s ↦ by
    have hdiv : (k + s) / k = s / k + 1 := by
      rw [add_comm, Nat.add_div_right s hk]
    have hmod : (⟨(k + s) % k, Nat.mod_lt _ hk⟩ : Fin k) = ⟨s % k, Nat.mod_lt _ hk⟩ :=
      Fin.ext (Nat.add_mod_left k s)
    simp only [y, hdiv, hmod, pow_succ']; ring
  have hw0_ne : ![y 1, y 0] ≠ 0 := fun h0 ↦ hw_ne <| funext fun i ↦ by
    have hmul0 : ∀ n : ℕ, y n = 0 := fun n ↦ by
      have hn := congrFun
        (mulVec_prefixTransferMatrix hk a b c μ hb y hy_rec n) 1
      rw [h0, Matrix.mulVec_zero, Pi.zero_apply] at hn
      exact hn.symm
    have hzi : y i.1 = w i := by
      simp [y, Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
    rw [← hzi, hmul0 i.1]; rfl
  have heig : periodTransferMatrix hk a b c μ *ᵥ ![y 1, y 0] = z₁⁻¹ • ![y 1, y 0] := by
    rw [periodTransferMatrix, mulVec_prefixTransferMatrix hk a b c μ hb y hy_rec k]
    ext i; fin_cases i
    · simpa [Pi.smul_apply, smul_eq_mul] using hy_k 1
    · simpa [Pi.smul_apply, smul_eq_mul] using hy_k 0
  have hchar : (periodTransferMatrix hk a b c μ).charpoly.eval z₁⁻¹ = 0 := by
    rw [Matrix.eval_charpoly]
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨![y 1, y 0], hw0_ne, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.scalar_apply]
    have hdiag : (Matrix.diagonal fun _ : Fin 2 ↦ z₁⁻¹) *ᵥ ![y 1, y 0] = z₁⁻¹ • ![y 1, y 0] := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul]
    rw [hdiag, heig, sub_self]
  have hzprod : z₁⁻¹ * z₂⁻¹ = (∏ i : Fin k, c i) / (∏ i : Fin k, b i) := by
    let A : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, c i
    let B : ℂ := (-1 : ℂ) ^ (k + 1) * ∏ i : Fin k, b i
    let Q : Polynomial ℂ := tridiagQuadPoly hk a b c μ
    let Rpoly : Polynomial ℂ := Polynomial.C A * (Polynomial.X - Polynomial.C z₁) *
      (Polynomial.X - Polynomial.C z₂)
    have hQR : Q = Rpoly := by
      by_contra hne
      let D := Q - Rpoly
      have hD : D ≠ 0 := sub_ne_zero.mpr hne
      let S := Finset.image (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) (Finset.range (D.roots.card + 1))
      have hsub : S ⊆ D.roots.toFinset := fun z hz ↦ by
        rcases Finset.mem_image.mp hz with ⟨n, _, rfl⟩
        have hne0 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hD, Polynomial.IsRoot, Polynomial.eval_sub,
          sub_eq_zero, ← mul_det_tridiagSymbol_sub_eq_eval_tridiagQuadPoly hk a b c μ _ hne0,
          hfac _ hne0]
        simp only [Rpoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
          Polynomial.eval_X, A]
        field_simp [hne0]
      have hcard : S.card = D.roots.card + 1 := by
        rw [Finset.card_image_of_injective _ (fun m n h ↦ Nat.succ_inj.mp (Nat.cast_injective h)),
          Finset.card_range]
      have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le D.roots)
      omega
    have h0 := congrArg (Polynomial.eval 0) hQR
    simp only [Q, Rpoly, eval_tridiagQuadPoly, mul_zero, zero_pow two_ne_zero, add_zero, zero_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X, zero_sub]
      at h0
    have hB_eq : B = A * (z₁ * z₂) := by linear_combination h0
    have hprod_eq : (∏ i : Fin k, b i) / (∏ i : Fin k, c i) = z₁ * z₂ := by
      have hsign : (-1 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hbc : ∏ i : Fin k, b i = (∏ i : Fin k, c i) * (z₁ * z₂) :=
        mul_left_cancel₀ hsign (by simpa [A, B, mul_assoc] using hB_eq)
      rw [hbc, mul_div_cancel_left₀ _ hc]
    calc z₁⁻¹ * z₂⁻¹ = (z₁ * z₂)⁻¹ := (mul_inv z₁ z₂).symm
      _ = ((∏ i : Fin k, b i) / (∏ i : Fin k, c i))⁻¹ := by rw [hprod_eq]
      _ = (∏ i : Fin k, c i) / (∏ i : Fin k, b i) := inv_div _ _
  refine ⟨z₁, z₂, hz₁, hz₂, hfac, fun U hU htri ↦ ?_⟩
  have hcp := Matrix.charpoly_eq_prod_of_mem_unitaryGroup_isUpperTriangular hU htri
  have hcp_eval := congrArg (Polynomial.eval z₁⁻¹) hcp
  rw [hchar, Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C] at hcp_eval
  have hdet_eq : (star U * periodTransferMatrix hk a b c μ * U) 0 0 *
      (star U * periodTransferMatrix hk a b c μ * U) 1 1 = z₁⁻¹ * z₂⁻¹ := by
    rw [← Fin.prod_univ_two (fun i ↦ (star U * periodTransferMatrix hk a b c μ * U) i i),
      ← Matrix.det_eq_prod_diag_of_mem_unitaryGroup_isUpperTriangular hU htri,
      det_periodTransferMatrix hk a b c μ hb, hzprod]
  rcases mul_eq_zero.mp hcp_eval.symm with hr0 | hr1
  · have h0 : (star U * periodTransferMatrix hk a b c μ * U) 0 0 = z₁⁻¹ :=
      (sub_eq_zero.mp hr0).symm
    rw [h0] at hdet_eq
    exact Or.inl ⟨h0, mul_left_cancel₀ (inv_ne_zero hz₁) hdet_eq⟩
  · have h1 : (star U * periodTransferMatrix hk a b c μ * U) 1 1 = z₁⁻¹ :=
      (sub_eq_zero.mp hr1).symm
    rw [h1, mul_comm z₁⁻¹ z₂⁻¹] at hdet_eq
    exact Or.inr ⟨mul_right_cancel₀ (inv_ne_zero hz₁) hdet_eq, h1⟩

end Papers.arxiv_2401_12626
end
