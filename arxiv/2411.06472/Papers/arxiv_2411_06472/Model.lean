module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saori Morimoto, Makoto Katori, Tomoyuki
   Shirai, "Generalized Eigenspaces and Pseudospectra of Nonnormal and Defective Matrix-Valued
   Dynamical Systems", arXiv:2411.06472 (v1), https://arxiv.org/abs/2411.06472. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import TauCeti.LinearAlgebra.Matrix.SuperdiagonalShift

import PaperLib.LinearAlgebra.Matrix.ShiftMatrix.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonnormal Toeplitz Matrix-Valued Dynamical System: Core Definitions

Core matrix, vector, combinatorial, and polynomial definitions for the discrete-time nonnormal
matrix-valued dynamical system $S^{(b)}(t, \delta J) = S^{t+1} + b S^{t+2} + \delta J$ of size
$n \ge 2$ on `Matrix (Fin n) (Fin n) ℂ`, built directly on `TauCeti.superdiagonalShift`.

## Main declarations

- `shiftMat`, `downShift`, `allOnesVec`, `allOnesMat`, `vecSum`: the $n \times n$ upper shift
  matrix $S$, downward shift $S^{-(t+1)} = (S^{\mathsf{T}})^{t+1}$, all-ones vector $\mathbf{1}$,
  rank-1 perturbation matrix $J = \mathbf{1}\mathbf{1}^{\mathsf{T}}$, and coordinate sum $\alpha$.
- `nilpotentToeplitz`, `dynMat`: the unperturbed nilpotent Toeplitz matrix $S^{t+1} + b S^{t+2}$
  and the rank-1 perturbed system $S^{(b)}(t, \delta J)$.
- `p1`, `p2`, `xi`, `a0Formula`, `jordanBlockSize`, `jordanIndex`: the discrete invariants
  $p_1(t)$, $p_2(t)$, $\xi(t, n)$, $a_0(t)$, $d_0^{(\ell)}(t)$, and $k_0(t)$.
- `eigenPolyCoeff`, `c0Const`, `eigenPoly`: the exact degree-$(p_1(t)+1)$ characteristic
  polynomial factor and its constant-term coefficient $c_0(n, t, b)$.
- `stdBasisVec`, `rightEigVecBase`: standard basis vectors $\mathbf{e}_j$ and the zero-eigenvalue
  right-eigenvectors $\mathbf{v}_0^{(\ell, 1)}(t) = \mathbf{e}_1 - \mathbf{e}_{\ell+1}$.

## Source correspondence

- `arXiv:2411.06472v1` (`MKS_KIAS_2024_e3a_submit.tex`):
  - Section 1 (`eq:S`, `eq:model`, `eq:p1`, `eq:a0`, `eq:xi`, `eq:k02`): `shiftMat`, `dynMat`,
    `p1`, `a0Formula`, `xi`, `jordanIndex`.
  - Section 2 (`eq:alpha`, `eq:Jv=a1`, `eq:p2`): `vecSum`, `allOnesMat_mulVec`, `p2`.
  - Section 3.1 (`eq:v0_ell1`, `eq:d0A`, `eq:d0B`, `eq:S_inverse`): `rightEigVecBase`,
    `jordanBlockSize`, `downShift`.
-/

@[expose] public section

namespace Papers.arxiv_2411_06472

open Matrix BigOperators Polynomial

/-! ### Shift Matrices, All-Ones Perturbation, and Coordinate Sum -/

/-- The $n \times n$ upper shift matrix $S = S_n$ (`TauCeti.superdiagonalShift n`) over `ℂ`. -/
def shiftMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  TauCeti.superdiagonalShift n

/-- Definitional expansion of `shiftMat`. -/
theorem shiftMat_def (n : ℕ) :
    shiftMat n = (TauCeti.superdiagonalShift n : Matrix (Fin n) (Fin n) ℂ) := rfl

@[simp]
theorem shiftMat_apply (n : ℕ) (i j : Fin n) :
    shiftMat n i j = if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 :=
  TauCeti.superdiagonalShift_apply n i j

theorem shiftMat_pow_apply (n k : ℕ) (i j : Fin n) :
    (shiftMat n ^ k) i j = if (i : ℕ) + k = (j : ℕ) then 1 else 0 :=
  PaperLib.Matrix.superdiagonalShift_pow_apply n k i j

theorem shiftMat_pow_eq_zero_of_le {n k : ℕ} (hk : n ≤ k) :
    shiftMat n ^ k = 0 :=
  PaperLib.Matrix.superdiagonalShift_pow_eq_zero_of_le hk

theorem shiftMat_pow_mulVec_apply {n : ℕ} (k : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    (shiftMat n ^ k *ᵥ v) i = if h : (i : ℕ) + k < n then v ⟨(i : ℕ) + k, h⟩ else 0 :=
  PaperLib.Matrix.superdiagonalShift_pow_mulVec_apply k v i

/-- The $k$-step downward shift matrix $S^{-k} := (S^{\mathsf{T}})^k$ on $\mathbb{C}^n$. -/
def downShift (n k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (shiftMat n)ᵀ ^ k

/-- Definitional expansion of `downShift`. -/
theorem downShift_def (n k : ℕ) : downShift n k = (shiftMat n)ᵀ ^ k := rfl

theorem downShift_apply (n k : ℕ) (i j : Fin n) :
    downShift n k i j = if (j : ℕ) + k = (i : ℕ) then 1 else 0 := by
  rw [downShift_def, ← Matrix.transpose_pow, Matrix.transpose_apply, shiftMat_pow_apply]

theorem downShift_mulVec_apply {n : ℕ} (k : ℕ) (v : Fin n → ℂ) (i : Fin n) :
    (downShift n k *ᵥ v) i = if h : k ≤ (i : ℕ) then v ⟨(i : ℕ) - k, by omega⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  by_cases h : k ≤ (i : ℕ)
  · simp only [h, ↓reduceDIte]
    let j0 : Fin n := ⟨(i : ℕ) - k, by omega⟩
    rw [Finset.sum_eq_single j0]
    · have hj0 : (j0 : ℕ) + k = (i : ℕ) := by simp [j0]; omega
      simp [downShift_apply, hj0, j0]
    · intro j _ hj
      have hne : (j : ℕ) + k ≠ (i : ℕ) := fun hEq ↦ hj (Fin.ext (by simp [j0]; omega))
      simp [downShift_apply, hne]
    · intro hmem; exact absurd (Finset.mem_univ j0) hmem
  · simp only [h, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : (j : ℕ) + k ≠ (i : ℕ) := by omega
    simp [downShift_apply, hne]

/-- Upward shifting by $k$ recovers any vector supported on the first $n - k$ coordinates after a
$k$-step downward shift. -/
theorem shiftMat_pow_mulVec_downShift {n : ℕ} (k : ℕ) (v : Fin n → ℂ)
    (hv : ∀ j : Fin n, n - k ≤ (j : ℕ) → v j = 0) :
    shiftMat n ^ k *ᵥ (downShift n k *ᵥ v) = v := by
  ext i
  rw [shiftMat_pow_mulVec_apply]
  by_cases hi : (i : ℕ) + k < n
  · simp only [hi, ↓reduceDIte, downShift_mulVec_apply, Nat.le_add_left]
    congr 1; ext; simp
  · simp only [hi, ↓reduceDIte]
    exact (hv i (by omega)).symm

/-- The all-ones vector $\mathbf{1} \in \mathbb{C}^n$. -/
def allOnesVec (n : ℕ) : Fin n → ℂ := fun _ ↦ 1

/-- Definitional expansion of `allOnesVec`. -/
theorem allOnesVec_def (n : ℕ) : allOnesVec n = fun _ ↦ (1 : ℂ) := rfl

@[simp]
theorem allOnesVec_apply (n : ℕ) (i : Fin n) : allOnesVec n i = 1 := rfl

/-- The all-ones rank-1 matrix $J = \mathbf{1} \mathbf{1}^{\mathsf{T}} \in \mathbb{C}^{n \times n}$.
-/
def allOnesMat (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.vecMulVec (allOnesVec n) (allOnesVec n)

/-- Definitional expansion of `allOnesMat`. -/
theorem allOnesMat_def (n : ℕ) :
    allOnesMat n = Matrix.vecMulVec (allOnesVec n) (allOnesVec n) := rfl

@[simp]
theorem allOnesMat_apply (n : ℕ) (i j : Fin n) : allOnesMat n i j = 1 := by
  simp [allOnesMat_def, Matrix.vecMulVec_apply]

/-- The coordinate sum linear functional $\alpha(\mathbf{v}) = \langle \mathbf{v}, \mathbf{1}
\rangle = \sum_{j=1}^n v_j$. -/
def vecSum {n : ℕ} (v : Fin n → ℂ) : ℂ := ∑ j : Fin n, v j

/-- Definitional expansion of `vecSum`. -/
theorem vecSum_def {n : ℕ} (v : Fin n → ℂ) : vecSum v = ∑ j : Fin n, v j := rfl

@[simp] theorem vecSum_zero {n : ℕ} : vecSum (0 : Fin n → ℂ) = 0 := by simp [vecSum_def]

@[simp]
theorem vecSum_add {n : ℕ} (u v : Fin n → ℂ) : vecSum (u + v) = vecSum u + vecSum v := by
  simp [vecSum_def, Finset.sum_add_distrib]

@[simp]
theorem vecSum_sub {n : ℕ} (u v : Fin n → ℂ) : vecSum (u - v) = vecSum u - vecSum v := by
  simp [vecSum_def, Finset.sum_sub_distrib]

@[simp]
theorem vecSum_neg {n : ℕ} (v : Fin n → ℂ) : vecSum (-v) = -vecSum v := by
  simp [vecSum_def, Finset.sum_neg_distrib]

@[simp]
theorem vecSum_smul {n : ℕ} (c : ℂ) (v : Fin n → ℂ) : vecSum (c • v) = c * vecSum v := by
  simp [vecSum_def, Finset.mul_sum]

@[simp]
theorem vecSum_allOnesVec (n : ℕ) : vecSum (allOnesVec n) = (n : ℂ) := by
  simp [vecSum_def]

/-- Rank-1 action identity $J \mathbf{v} = \alpha(\mathbf{v}) \mathbf{1}$. -/
theorem allOnesMat_mulVec {n : ℕ} (v : Fin n → ℂ) :
    allOnesMat n *ᵥ v = vecSum v • allOnesVec n := by
  ext i
  simp [Matrix.mulVec, dotProduct, vecSum_def]

/-- Row action identity $\mathbf{w}^{\mathsf{T}} J = \alpha(\mathbf{w}) \mathbf{1}^{\mathsf{T}}$.
-/
theorem vecMul_allOnesMat {n : ℕ} (w : Fin n → ℂ) :
    w ᵥ* allOnesMat n = vecSum w • allOnesVec n := by
  ext j
  simp [Matrix.vecMul, dotProduct, vecSum_def]

/-- Inner product $\langle S^\ell \mathbf{1}, \mathbf{1} \rangle = \max(n - \ell, 0)$. -/
theorem vecSum_shiftMat_pow_allOnesVec (n ℓ : ℕ) :
    vecSum (shiftMat n ^ ℓ *ᵥ allOnesVec n) = if ℓ < n then ((n - ℓ : ℕ) : ℂ) else 0 := by
  rw [vecSum_def]
  have hterm : ∀ i : Fin n, (shiftMat n ^ ℓ *ᵥ allOnesVec n) i =
      if (i : ℕ) < n - ℓ then (1 : ℂ) else 0 := fun i ↦ by
    rw [shiftMat_pow_mulVec_apply]
    by_cases h : (i : ℕ) + ℓ < n
    · have hlt : (i : ℕ) < n - ℓ := by omega
      simp [h, hlt]
    · have hnlt : ¬ ((i : ℕ) < n - ℓ) := by omega
      simp [h, hnlt]
  simp_rw [hterm, Finset.sum_boole]
  by_cases hℓ : ℓ < n
  · simp only [hℓ, ↓reduceIte]
    congr 1
    let e : Fin (n - ℓ) ↪ Fin n :=
      ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hset : Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < n - ℓ) = Finset.univ.map e := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
      constructor
      · intro hi; exact ⟨⟨i.1, hi⟩, rfl⟩
      · rintro ⟨k, rfl⟩; exact k.2
    rw [hset, Finset.card_map, Finset.card_fin]
  · simp only [hℓ, ↓reduceIte]
    have hempty : (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < n - ℓ) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]

/-! ### The Nilpotent Toeplitz Matrix and Matrix-Valued Dynamical System -/

/-- The unperturbed nilpotent Toeplitz matrix $S^{t+1} + b S^{t+2}$. -/
def nilpotentToeplitz (n t : ℕ) (b : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  shiftMat n ^ (t + 1) + b • shiftMat n ^ (t + 2)

/-- Definitional expansion of `nilpotentToeplitz`. -/
theorem nilpotentToeplitz_def (n t : ℕ) (b : ℂ) :
    nilpotentToeplitz n t b = shiftMat n ^ (t + 1) + b • shiftMat n ^ (t + 2) := rfl

theorem nilpotentToeplitz_eq_mul_left (n t : ℕ) (b : ℂ) :
    nilpotentToeplitz n t b = (1 + b • shiftMat n) * shiftMat n ^ (t + 1) := by
  rw [nilpotentToeplitz_def, add_mul, one_mul, Matrix.smul_mul, ← pow_succ']

theorem nilpotentToeplitz_eq_mul_right (n t : ℕ) (b : ℂ) :
    nilpotentToeplitz n t b = shiftMat n ^ (t + 1) * (1 + b • shiftMat n) := by
  rw [nilpotentToeplitz_def, mul_add, mul_one, Matrix.mul_smul, ← pow_succ]

/-- The matrix-valued dynamical system $S^{(b)}(t, \delta J) = S^{t+1} + b S^{t+2} + \delta J$. -/
def dynMat (n t : ℕ) (b δ : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  nilpotentToeplitz n t b + δ • allOnesMat n

/-- Definitional expansion of `dynMat`. -/
theorem dynMat_def (n t : ℕ) (b δ : ℂ) :
    dynMat n t b δ = shiftMat n ^ (t + 1) + b • shiftMat n ^ (t + 2) + δ • allOnesMat n := rfl

theorem dynMat_eq_nilpotentToeplitz_add (n t : ℕ) (b δ : ℂ) :
    dynMat n t b δ = nilpotentToeplitz n t b + δ • allOnesMat n := rfl

theorem dynMat_mulVec (n t : ℕ) (b δ : ℂ) (v : Fin n → ℂ) :
    dynMat n t b δ *ᵥ v = nilpotentToeplitz n t b *ᵥ v + (δ * vecSum v) • allOnesVec n := by
  rw [dynMat_eq_nilpotentToeplitz_add, Matrix.add_mulVec, Matrix.smul_mulVec,
    allOnesMat_mulVec, smul_smul]

/-- Every entry of $(S^{t+1} + b S^{t+2}) \mathbf{v}$ at index $i \ge n - (t + 1)$ vanishes. -/
theorem nilpotentToeplitz_mulVec_eq_zero_of_ge {n t : ℕ} (b : ℂ) (v : Fin n → ℂ)
    {i : Fin n} (hi : n - (t + 1) ≤ (i : ℕ)) :
    (nilpotentToeplitz n t b *ᵥ v) i = 0 := by
  have h1 : ¬ ((i : ℕ) + (t + 1) < n) := by omega
  have h2 : ¬ ((i : ℕ) + (t + 2) < n) := by omega
  rw [nilpotentToeplitz_def, Matrix.add_mulVec, Pi.add_apply, Matrix.smul_mulVec, Pi.smul_apply,
    shiftMat_pow_mulVec_apply, shiftMat_pow_mulVec_apply]
  simp [h1, h2]

/-! ### Discrete Invariants $p_1(t)$, $p_2(t)$, $\xi(t, n)$, $d_0^{(\ell)}(t)$, and $k_0(t)$ -/

/-- The floor quotient $p_1(t) := \lfloor (n - 1) / (t + 1) \rfloor$. -/
def p1 (n t : ℕ) : ℕ := (n - 1) / (t + 1)

/-- Definitional expansion of `p1`. -/
theorem p1_def (n t : ℕ) : p1 n t = (n - 1) / (t + 1) := rfl

/-- The floor quotient $p_2(t) := \lfloor (n - 1) / (t + 2) \rfloor$. -/
def p2 (n t : ℕ) : ℕ := (n - 1) / (t + 2)

/-- Definitional expansion of `p2`. -/
theorem p2_def (n t : ℕ) : p2 n t = (n - 1) / (t + 2) := rfl

/-- The remainder $\xi(t, n) := n \bmod (t + 1)$. -/
def xi (n t : ℕ) : ℕ := n % (t + 1)

/-- Definitional expansion of `xi`. -/
theorem xi_def (n t : ℕ) : xi n t = n % (t + 1) := rfl

/-- The predicted algebraic multiplicity $a_0(t) = n - p_1(t) - 1$ of $\lambda_0 = 0$. -/
def a0Formula (n t : ℕ) : ℕ := n - p1 n t - 1

/-- Definitional expansion of `a0Formula`. -/
theorem a0Formula_def (n t : ℕ) : a0Formula n t = n - p1 n t - 1 := rfl

/-- The size $d_0^{(\ell)}(t)$ of the $(\ell+1)$-th Jordan block associated with $\lambda_0 = 0$
(indexed by `ℓ : Fin t`, corresponding to $1 \le \ell + 1 \le t$). -/
def jordanBlockSize (n t : ℕ) (ℓ : Fin t) : ℕ :=
  if 2 ≤ xi n t ∧ (ℓ : ℕ) + 1 ≤ xi n t - 1 then n / (t + 1) + 1 else n / (t + 1)

/-- Definitional expansion of `jordanBlockSize`. -/
theorem jordanBlockSize_def (n t : ℕ) (ℓ : Fin t) :
    jordanBlockSize n t ℓ =
      if 2 ≤ xi n t ∧ (ℓ : ℕ) + 1 ≤ xi n t - 1 then n / (t + 1) + 1 else n / (t + 1) := rfl

/-- The index $k_0(t) = \max_{1 \le \ell \le t} d_0^{(\ell)}(t)$ of $\lambda_0 = 0$. -/
def jordanIndex (n t : ℕ) : ℕ :=
  if 2 ≤ xi n t then n / (t + 1) + 1 else n / (t + 1)

/-- Definitional expansion of `jordanIndex`. -/
theorem jordanIndex_def (n t : ℕ) :
    jordanIndex n t = if 2 ≤ xi n t then n / (t + 1) + 1 else n / (t + 1) := rfl

theorem p1_pos {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) : 1 ≤ p1 n t := by
  rw [p1_def]
  exact Nat.div_pos (by omega) (Nat.succ_pos t)

theorem p2_le_p1 (n t : ℕ) : p2 n t ≤ p1 n t :=
  Nat.div_le_div_left (by omega) (Nat.succ_pos t)

theorem p1_mul_le (n t : ℕ) : (t + 1) * p1 n t ≤ n - 1 := by
  rw [p1_def, mul_comm]
  exact Nat.div_mul_le_self (n - 1) (t + 1)

theorem lt_mul_p1_add_one {n t : ℕ} : n - 1 < (t + 1) * (p1 n t + 1) := by
  rw [p1_def, mul_comm]
  have h := Nat.lt_mul_div_succ (n - 1) (Nat.succ_pos t)
  rwa [mul_comm] at h

theorem le_mul_p1_add_one {n t : ℕ} (hn : 1 ≤ n) : n ≤ (t + 1) * (p1 n t + 1) := by
  have := lt_mul_p1_add_one (n := n) (t := t)
  omega

theorem p1_add_one_le {n t : ℕ} (hn : 1 ≤ n) : p1 n t + 1 ≤ n := by
  have h1 : p1 n t ≤ n - 1 := Nat.div_le_self (n - 1) (t + 1)
  omega

theorem xi_lt (n t : ℕ) : xi n t < t + 1 :=
  Nat.mod_lt n (Nat.succ_pos t)

theorem nilpotentToeplitz_pow_eq_zero {n t : ℕ} (hn : 1 ≤ n) (b : ℂ) :
    nilpotentToeplitz n t b ^ (p1 n t + 1) = 0 := by
  have hcomm : Commute (shiftMat n ^ (t + 1)) (1 + b • shiftMat n) := by
    rw [Commute, SemiconjBy, mul_add, add_mul, mul_one, one_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← pow_succ, ← pow_succ']
  rw [nilpotentToeplitz_eq_mul_right, hcomm.mul_pow, ← pow_mul]
  rw [shiftMat_pow_eq_zero_of_le (le_mul_p1_add_one hn), zero_mul]

/-- The binomial expansion of $(S^{t+1} + b S^{t+2})^k$. -/
theorem nilpotentToeplitz_pow_eq_sum (n t : ℕ) (b : ℂ) (k : ℕ) :
    nilpotentToeplitz n t b ^ k =
      ∑ q ∈ Finset.range (k + 1),
        (((k.choose q : ℕ) : ℂ) * b ^ q) • shiftMat n ^ ((t + 1) * k + q) := by
  have hcomm : Commute (shiftMat n ^ (t + 1)) (b • shiftMat n ^ (t + 2)) := by
    rw [Commute, SemiconjBy, Matrix.mul_smul, Matrix.smul_mul, ← pow_add, ← pow_add, add_comm]
  rw [nilpotentToeplitz_def, add_comm, hcomm.symm.add_pow]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
  rw [smul_pow, Matrix.smul_mul, ← pow_mul, ← pow_mul, ← pow_add]
  have hexp : (t + 2) * q + (t + 1) * (k - q) = (t + 1) * k + q := by
    have hsub : (t + 1) * q + (t + 1) * (k - q) = (t + 1) * k := by
      rw [← mul_add, Nat.add_sub_of_le hqk]
    linarith
  rw [hexp, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]


theorem jordanBlockSize_pos {n t : ℕ} (hn : 2 ≤ n) (ht : t ≤ n - 2) (ℓ : Fin t) :
    1 ≤ jordanBlockSize n t ℓ := by
  have hdiv : 1 ≤ n / (t + 1) := Nat.div_pos (by omega) (Nat.succ_pos t)
  rw [jordanBlockSize_def]
  split_ifs <;> omega

theorem jordanBlockSize_le_jordanIndex (n t : ℕ) (ℓ : Fin t) :
    jordanBlockSize n t ℓ ≤ jordanIndex n t := by
  rw [jordanBlockSize_def, jordanIndex_def]
  split_ifs <;> omega

theorem exists_jordanBlockSize_eq_jordanIndex {n t : ℕ} (ht : 1 ≤ t) :
    ∃ ℓ : Fin t, jordanBlockSize n t ℓ = jordanIndex n t := by
  refine ⟨⟨0, ht⟩, ?_⟩
  rw [jordanBlockSize_def, jordanIndex_def]
  by_cases h : 2 ≤ xi n t
  · have h1 : (0 : ℕ) + 1 ≤ xi n t - 1 := by omega
    simp [h, h1]
  · simp [h]

/-- Combinatorial characterization of the Jordan block size $d_0^{(\ell)}(t)$: step $q$ fits inside
the $n$-dimensional ambient space iff $q < d_0^{(\ell)}(t)$. -/
theorem mul_add_lt_iff_lt_jordanBlockSize {n t : ℕ} (ℓ : Fin t) (q : ℕ) :
    q * (t + 1) + ((ℓ : ℕ) + 1) < n ↔ q < jordanBlockSize n t ℓ := by
  have hdiv : n = (t + 1) * (n / (t + 1)) + xi n t := (Nat.div_add_mod n (t + 1)).symm
  have hxi : xi n t < t + 1 := xi_lt n t
  have hℓ : (ℓ : ℕ) < t := ℓ.2
  rw [jordanBlockSize_def]
  split_ifs with hcond
  · rcases hcond with ⟨hxi2, hℓxi⟩
    constructor
    · intro h
      by_contra hge
      have hge' : n / (t + 1) + 1 ≤ q := Nat.le_of_not_lt hge
      have hmul : (n / (t + 1) + 1) * (t + 1) ≤ q * (t + 1) := Nat.mul_le_mul_right _ hge'
      nlinarith
    · intro h
      have hle : q ≤ n / (t + 1) := Nat.lt_succ_iff.mp h
      have hmul : q * (t + 1) ≤ (n / (t + 1)) * (t + 1) := Nat.mul_le_mul_right _ hle
      have hℓlt : (ℓ : ℕ) + 1 < xi n t := by omega
      nlinarith
  · constructor
    · intro h
      by_contra hge
      have hge' : n / (t + 1) ≤ q := Nat.le_of_not_lt hge
      have hmul : (n / (t + 1)) * (t + 1) ≤ q * (t + 1) := Nat.mul_le_mul_right _ hge'
      have hℓge : xi n t ≤ (ℓ : ℕ) + 1 := by
        by_contra hlt
        exact hcond ⟨by omega, by omega⟩
      nlinarith
    · intro h
      have hle : q + 1 ≤ n / (t + 1) := h
      have hmul : (q + 1) * (t + 1) ≤ (n / (t + 1)) * (t + 1) := Nat.mul_le_mul_right _ hle
      nlinarith

/-- Sum rule $\sum_{\ell=1}^t d_0^{(\ell)}(t) = n - p_1(t) - 1 = a_0(t)$. -/
theorem sum_jordanBlockSize {n t : ℕ} (hn : 2 ≤ n) (ht2 : t ≤ n - 2) :
    ∑ ℓ : Fin t, jordanBlockSize n t ℓ = a0Formula n t := by
  set d := n / (t + 1) with hd_def
  set r := xi n t with hr_def
  have hdiv : n = (t + 1) * d + r := (Nat.div_add_mod n (t + 1)).symm
  have hr : r < t + 1 := xi_lt n t
  have hd_pos : 1 ≤ d := Nat.div_pos (by omega) (Nat.succ_pos t)
  rw [a0Formula_def, p1_def]
  by_cases hr2 : 2 ≤ r
  · have hp1 : (n - 1) / (t + 1) = d := by
      have h1 : n - 1 = (r - 1) + (t + 1) * d := by omega
      rw [h1, Nat.add_mul_div_left _ _ (Nat.succ_pos t), Nat.div_eq_of_lt (by omega), zero_add]
    rw [hp1]
    have hsplit : ∑ ℓ : Fin t, jordanBlockSize n t ℓ =
        ∑ ℓ : Fin t, (d + if (ℓ : ℕ) + 1 ≤ r - 1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [jordanBlockSize_def]
      by_cases hℓ : (ℓ : ℕ) + 1 ≤ r - 1
      · simp [← hr_def, ← hd_def, hr2, hℓ]
      · simp [← hr_def, ← hd_def, hℓ]
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id]
    have hcard : (Finset.univ.filter fun ℓ : Fin t ↦ (ℓ : ℕ) + 1 ≤ r - 1).card = r - 1 := by
      let e : Fin (r - 1) ↪ Fin t :=
        ⟨fun k ↦ ⟨k.1, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hset : Finset.univ.filter (fun ℓ : Fin t ↦ (ℓ : ℕ) + 1 ≤ r - 1) =
          Finset.univ.map e := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
        constructor
        · intro hℓ; exact ⟨⟨ℓ.1, by omega⟩, rfl⟩
        · rintro ⟨k, rfl⟩; exact Nat.succ_le_of_lt k.2
      rw [hset, Finset.card_map, Finset.card_fin]
    rw [hcard]
    have htd : (t + 1) * d = t * d + d := by ring
    omega
  · have hsum : ∑ ℓ : Fin t, jordanBlockSize n t ℓ = t * d := by
      have hconst : ∀ ℓ : Fin t, jordanBlockSize n t ℓ = d := fun ℓ ↦ by
        rw [jordanBlockSize_def]
        simp [← hr_def, ← hd_def, hr2]
      simp [hconst]
    rw [hsum]
    have hr01 : r = 0 ∨ r = 1 := by omega
    rcases hr01 with h0 | h1
    · have hp1 : (n - 1) / (t + 1) = d - 1 := by
        have hnm1 : n - 1 = t + (t + 1) * (d - 1) := by
          have hstep : (t + 1) * d = (t + 1) * (d - 1) + (t + 1) := by
            rw [← mul_add_one, Nat.sub_add_cancel hd_pos]
          omega
        rw [hnm1, Nat.add_mul_div_left _ _ (Nat.succ_pos t), Nat.div_eq_of_lt (by omega), zero_add]
      rw [hp1]
      have htd : (t + 1) * d = t * d + d := by ring
      omega
    · have hp1 : (n - 1) / (t + 1) = d := by
        have hnm1 : n - 1 = (t + 1) * d := by omega
        rw [hnm1, Nat.mul_div_cancel_left _ (Nat.succ_pos t)]
      rw [hp1]
      have htd : (t + 1) * d = t * d + d := by ring
      omega

/-- Strict inequality $k_0(t) < (n + t + 1) / (t + 1)$ for all $n, t \in \mathbb{N}$. -/
theorem jordanIndex_lt_bound (n t : ℕ) :
    (jordanIndex n t : ℝ) < ((n + t + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
  rw [lt_div_iff₀ hpos]
  have hdiv : n = (t + 1) * (n / (t + 1)) + xi n t := (Nat.div_add_mod n (t + 1)).symm
  have hnat : jordanIndex n t * (t + 1) < n + t + 1 := by
    rw [jordanIndex_def]
    split_ifs with h
    · nlinarith
    · nlinarith
  exact_mod_cast hnat

/-! ### Eigenvalue Polynomial Factor and Constant-Term Coefficient -/

/-- The $k$-th moment coefficient $\langle (S^{t+1} + b S^{t+2})^k \mathbf{1}, \mathbf{1} \rangle$
appearing in the characteristic polynomial factorization of $S^{(b)}(t, \delta J)$. -/
def eigenPolyCoeff (n t : ℕ) (b : ℂ) (k : ℕ) : ℂ :=
  ∑ q ∈ Finset.range (k + 1),
    if (t + 1) * k + q < n then
      ((k.choose q : ℕ) : ℂ) * b ^ q * ((n - ((t + 1) * k + q) : ℕ) : ℂ)
    else 0

/-- Definitional expansion of `eigenPolyCoeff`. -/
theorem eigenPolyCoeff_def (n t : ℕ) (b : ℂ) (k : ℕ) :
    eigenPolyCoeff n t b k =
      ∑ q ∈ Finset.range (k + 1),
        if (t + 1) * k + q < n then
          ((k.choose q : ℕ) : ℂ) * b ^ q * ((n - ((t + 1) * k + q) : ℕ) : ℂ)
        else 0 := rfl

theorem eigenPolyCoeff_zero (n t : ℕ) (b : ℂ) :
    eigenPolyCoeff n t b 0 = (n : ℂ) := by
  by_cases hn : 0 < n
  · simp [eigenPolyCoeff_def, hn]
  · have h0 : n = 0 := by omega
    simp [eigenPolyCoeff_def, h0]

/-- Exact moment evaluation $\alpha((S^{t+1} + b S^{t+2})^k \mathbf{1}) = \mathrm{eigenPolyCoeff}$.
-/
theorem vecSum_nilpotentToeplitz_pow_allOnesVec (n t : ℕ) (b : ℂ) (k : ℕ) :
    vecSum (nilpotentToeplitz n t b ^ k *ᵥ allOnesVec n) = eigenPolyCoeff n t b k := by
  rw [nilpotentToeplitz_pow_eq_sum, Matrix.sum_mulVec, vecSum_def]
  simp_rw [Finset.sum_apply]
  rw [Finset.sum_comm, eigenPolyCoeff_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 : ∑ j : Fin n, (((((k.choose q : ℕ) : ℂ) * b ^ q) •
      shiftMat n ^ ((t + 1) * k + q)) *ᵥ allOnesVec n) j =
      ((k.choose q : ℕ) : ℂ) * b ^ q *
        vecSum (shiftMat n ^ ((t + 1) * k + q) *ᵥ allOnesVec n) := by
    simp [Matrix.smul_mulVec, vecSum_def, Finset.mul_sum]
  rw [h1, vecSum_shiftMat_pow_allOnesVec]
  split_ifs <;> ring

/-- The constant-term coefficient $c_0(n, t, b) = \langle (S^{t+1} + b S^{t+2})^{p_1(t)}
\mathbf{1}, \mathbf{1} \rangle$ controlling whether $0$ is a root of the degree-$(p_1(t)+1)$
factor. -/
def c0Const (n t : ℕ) (b : ℂ) : ℂ := eigenPolyCoeff n t b (p1 n t)

/-- Definitional expansion of `c0Const`. -/
theorem c0Const_def (n t : ℕ) (b : ℂ) : c0Const n t b = eigenPolyCoeff n t b (p1 n t) := rfl

/-- For any real $b \ge 0$, the constant-term coefficient $c_0(n, t, b)$ is strictly positive
(hence nonzero). -/
theorem c0Const_ne_zero_of_nonneg {n t : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 ≤ r) :
    c0Const n t (r : ℂ) ≠ 0 := by
  let f : ℕ → ℝ := fun q ↦
    if (t + 1) * p1 n t + q < n then
      ((p1 n t).choose q : ℝ) * r ^ q * ((n - ((t + 1) * p1 n t + q) : ℕ) : ℝ)
    else 0
  have hreal : c0Const n t (r : ℂ) = ((∑ q ∈ Finset.range (p1 n t + 1), f q : ℝ) : ℂ) := by
    rw [c0Const_def, eigenPolyCoeff_def, show ((∑ q ∈ Finset.range (p1 n t + 1), f q : ℝ) : ℂ) =
      ∑ q ∈ Finset.range (p1 n t + 1), (f q : ℂ) by
        change Complex.ofRealHom _ = _; rw [map_sum]; rfl]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [f]
    split_ifs <;> simp
  rw [hreal, Complex.ofReal_ne_zero]
  have h0mem : 0 ∈ Finset.range (p1 n t + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
  have h0lt : (t + 1) * p1 n t + 0 < n := by
    have := p1_mul_le n t; omega
  have h0pos : (0 : ℝ) < f 0 := by
    simp only [f, h0lt, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
      one_mul]
    exact Nat.cast_pos.mpr (by omega)
  have hnonneg : ∀ q ∈ Finset.range (p1 n t + 1), 0 ≤ f q := fun q _ ↦ by
    simp only [f]
    split_ifs
    · positivity
    · exact le_rfl
  exact (lt_of_lt_of_le h0pos (Finset.single_le_sum hnonneg h0mem)).ne'

/-- The degree-$(p_1(t)+1)$ monic polynomial factor $P_{n, t, b, \delta}(z)$ of the characteristic
polynomial $\det(z I - S^{(b)}(t, \delta J)) = z^{n - p_1(t) - 1} P_{n, t, b, \delta}(z)$. -/
noncomputable def eigenPoly (n t : ℕ) (b δ : ℂ) : ℂ[X] :=
  X ^ (p1 n t + 1) -
    C δ * ∑ k ∈ Finset.range (p1 n t + 1), C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k)

/-- Definitional expansion of `eigenPoly`. -/
theorem eigenPoly_def (n t : ℕ) (b δ : ℂ) :
    eigenPoly n t b δ = X ^ (p1 n t + 1) -
      C δ * ∑ k ∈ Finset.range (p1 n t + 1), C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k) := rfl

private lemma degree_tail_lt (n t : ℕ) (b δ : ℂ) :
    (C δ * ∑ k ∈ Finset.range (p1 n t + 1),
      C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k)).degree <
      (X ^ (p1 n t + 1) : ℂ[X]).degree := by
  rw [Polynomial.degree_X_pow]
  have hsum_le : (∑ k ∈ Finset.range (p1 n t + 1),
      C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k)).degree ≤ (p1 n t : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans ?_
    rw [Finset.sup_le_iff]
    intro k _
    calc (C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k)).degree
        ≤ (C (eigenPolyCoeff n t b k)).degree + (X ^ (p1 n t - k) : ℂ[X]).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + ((p1 n t - k : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_X_pow]
          exact add_le_add (Polynomial.degree_C_le (a := eigenPolyCoeff n t b k)) le_rfl
      _ = ((p1 n t - k : ℕ) : WithBot ℕ) := zero_add _
      _ ≤ (p1 n t : WithBot ℕ) := WithBot.coe_le_coe.mpr (Nat.sub_le _ _)
  calc (C δ * ∑ k ∈ Finset.range (p1 n t + 1),
        C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k)).degree
      ≤ (C δ).degree + (∑ k ∈ Finset.range (p1 n t + 1),
        C (eigenPolyCoeff n t b k) * X ^ (p1 n t - k)).degree := Polynomial.degree_mul_le _ _
    _ ≤ 0 + (p1 n t : WithBot ℕ) := add_le_add Polynomial.degree_C_le hsum_le
    _ = (p1 n t : WithBot ℕ) := zero_add _
    _ < ((p1 n t + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _)

theorem eigenPoly_monic (n t : ℕ) (b δ : ℂ) : (eigenPoly n t b δ).Monic := by
  rw [eigenPoly_def]
  exact (Polynomial.monic_X_pow (p1 n t + 1)).sub_of_left (degree_tail_lt n t b δ)

theorem eigenPoly_natDegree (n t : ℕ) (b δ : ℂ) :
    (eigenPoly n t b δ).natDegree = p1 n t + 1 := by
  have hdeg : (eigenPoly n t b δ).degree = ((p1 n t + 1 : ℕ) : WithBot ℕ) := by
    rw [eigenPoly_def, Polynomial.degree_sub_eq_left_of_degree_lt (degree_tail_lt n t b δ),
      Polynomial.degree_X_pow]
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

theorem eigenPoly_eval (n t : ℕ) (b δ z : ℂ) :
    (eigenPoly n t b δ).eval z =
      z ^ (p1 n t + 1) -
        δ * ∑ k ∈ Finset.range (p1 n t + 1), eigenPolyCoeff n t b k * z ^ (p1 n t - k) := by
  rw [eigenPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

theorem eigenPoly_eval_zero (n t : ℕ) (b δ : ℂ) :
    (eigenPoly n t b δ).eval 0 = -(δ * c0Const n t b) := by
  rw [eigenPoly_eval, zero_pow (Nat.succ_ne_zero _), zero_sub, c0Const_def]
  congr 1
  rw [Finset.sum_eq_single (p1 n t)]
  · simp
  · intro k hk hne
    have hlt : k < p1 n t := by
      have := Finset.mem_range.mp hk; omega
    rw [zero_pow (by omega), mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) hmem

/-! ### Standard Basis Vectors and Initial Zero-Eigenvalue Right-Eigenvectors -/

/-- The $j$-th standard basis vector $\mathbf{e}_{j+1} \in \mathbb{C}^n$. -/
def stdBasisVec (n : ℕ) (j : Fin n) : Fin n → ℂ := Pi.single j 1

/-- Definitional expansion of `stdBasisVec`. -/
theorem stdBasisVec_def (n : ℕ) (j : Fin n) : stdBasisVec n j = Pi.single j (1 : ℂ) := rfl

@[simp]
theorem stdBasisVec_apply (n : ℕ) (j i : Fin n) :
    stdBasisVec n j i = if i = j then 1 else 0 := by
  simp [stdBasisVec_def, Pi.single_apply]

@[simp]
theorem vecSum_stdBasisVec (n : ℕ) (j : Fin n) : vecSum (stdBasisVec n j) = 1 := by
  simp [vecSum_def, stdBasisVec_def]

/-- The $(\ell+1)$-th canonical zero-eigenvalue right-eigenvector
$\mathbf{v}_0^{(\ell+1, 1)}(t) = \mathbf{e}_1 - \mathbf{e}_{\ell+2}$ for $\ell \in \mathrm{Fin}\,t$.
-/
def rightEigVecBase (n t : ℕ) (ht : t + 1 ≤ n) (ℓ : Fin t) : Fin n → ℂ :=
  stdBasisVec n ⟨0, by omega⟩ - stdBasisVec n ⟨(ℓ : ℕ) + 1, by omega⟩

/-- Definitional expansion of `rightEigVecBase`. -/
theorem rightEigVecBase_def (n t : ℕ) (ht : t + 1 ≤ n) (ℓ : Fin t) :
    rightEigVecBase n t ht ℓ =
      stdBasisVec n ⟨0, by omega⟩ - stdBasisVec n ⟨(ℓ : ℕ) + 1, by omega⟩ := rfl

@[simp]
theorem vecSum_rightEigVecBase (n t : ℕ) (ht : t + 1 ≤ n) (ℓ : Fin t) :
    vecSum (rightEigVecBase n t ht ℓ) = 0 := by
  simp [rightEigVecBase_def]

theorem dynMat_mulVec_rightEigVecBase {n t : ℕ} (ht : t + 1 ≤ n) (b δ : ℂ) (ℓ : Fin t) :
    dynMat n t b δ *ᵥ rightEigVecBase n t ht ℓ = 0 := by
  rw [dynMat_mulVec, vecSum_rightEigVecBase, mul_zero, zero_smul, add_zero,
    nilpotentToeplitz_eq_mul_left, ← Matrix.mulVec_mulVec]
  suffices h : shiftMat n ^ (t + 1) *ᵥ rightEigVecBase n t ht ℓ = 0 by
    rw [h, Matrix.mulVec_zero]
  ext i
  rw [shiftMat_pow_mulVec_apply, Pi.zero_apply]
  split_ifs with hi
  · have hne0 : (⟨(i : ℕ) + (t + 1), hi⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have hneℓ : (⟨(i : ℕ) + (t + 1), hi⟩ : Fin n) ≠ ⟨(ℓ : ℕ) + 1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [rightEigVecBase_def, hne0, hneℓ]
  · rfl

end Papers.arxiv_2411_06472
