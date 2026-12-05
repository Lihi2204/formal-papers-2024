module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Edery, "Two types of series
   expansions valid at strong coupling", arXiv:2406.01454 (v1),
   https://arxiv.org/abs/2406.01454, DOI: https://doi.org/10.1007/JHEP09(2024)063. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.TridiagonalToeplitz
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discretized Tridiagonal Action Matrix, Chebyshev Determinants, and Green's Inverse

Algebraic core for the discretized path-integral action of the one-dimensional harmonic and
anharmonic oscillator in *Two types of series expansions valid at strong coupling*
(arXiv:2406.01454v1). All proofs use standard Lean axioms only.

## Main declarations

* `tridiagActionMatrix`, `endpointLinearVec`, `discretizedAction`: the `(N - 1) × (N - 1)`
  symmetric tridiagonal Toeplitz matrix `P • 1 - Matrix.tridiagUnit ℝ (N - 1)`, the boundary
  linear vector encoding fixed endpoints `x₀, x_N`, and the discretized quartic-oscillator action.
* `sum_sq_diff_endpoints`, `discretizedAction_eq_riemannSum`, `discretizedAction_eq_quadForm`,
  `discretizedEuclideanQuad_eq`, `discretizedEuclideanQuad_eq_quadForm`: exact algebraic
  extraction of endpoint terms and reduction of Minkowski and Euclidean quadratic actions to
  `tridiagActionMatrix`.
* `chebyshevDet`, `chebyshevDet_succ_succ`, `det_tridiagActionMatrix`,
  `chebyshevDet_eq_binom_sum`, `chebyshevDet_eq_radical`, `chebyshevDet_two_mul_cos`,
  `chebyshevDet_two_mul_cosh`, `chebyshevDet_ge_self`, `chebyshevDet_pos_of_two_le`:
  the Chebyshev determinant sequence `D(N) = det A`, its three-term recurrence, alternating
  binomial expansion, Binet radical identity, trigonometric and hyperbolic evaluations, and
  positivity for `P ≥ 2`.
* `tridiagGreenMatrix`, `chebyshevDet_add_mul_sub`,
  `tridiagActionMatrix_mul_tridiagGreenMatrix`, `tridiagActionMatrix_inv_eq`,
  `tridiagActionMatrix_inv_zero_zero`, `tridiagActionMatrix_inv_last_last`,
  `tridiagActionMatrix_inv_zero_last`, `tridiagActionMatrix_inv_zero_apply`,
  `tridiagActionMatrix_inv_last_apply`, `posDef_tridiagActionMatrix_of_two_le`:
  explicit closed-form inverse of `tridiagActionMatrix` via the Chebyshev Casorati identity,
  boundary entries, and positive definiteness in the Euclidean regime `P ≥ 2`.
* `det_smul_tridiagActionMatrix`, `inv_smul_tridiagActionMatrix`,
  `quadForm_smul_tridiagActionMatrix`, `endpoint_quadForm_val`, `endpoint_quadForm_eq`,
  `endpoint_exponent_eq`, `forced_quadForm_decomp`, `forced_quadForm_exact`,
  `expFH_diagonal_counterexample`: rescaled complex Gaussian matrix relations, exact endpoint
  and forced-oscillator discrete quadratic forms, and a concrete counterexample showing that the
  doubled weak-triangular sum over `m ≤ l` double-counts the diagonal `l = m`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01454

open scoped BigOperators Matrix

/-! ### 1. Discretized Action Decomposition -/

/-- The `n × n` symmetric tridiagonal Toeplitz matrix `P • 1 - Matrix.tridiagUnit ℝ n`
with `P` on the main diagonal and `-1` on the first subdiagonal and superdiagonal. -/
def tridiagActionMatrix (n : ℕ) (P : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  P • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.tridiagUnit ℝ n

/-- Definitional expansion of `tridiagActionMatrix`. -/
theorem tridiagActionMatrix_def (n : ℕ) (P : ℝ) :
    tridiagActionMatrix n P = P • (1 : Matrix (Fin n) (Fin n) ℝ) - Matrix.tridiagUnit ℝ n :=
  rfl

/-- Entrywise evaluation of `tridiagActionMatrix`. -/
@[simp, grind =]
theorem tridiagActionMatrix_apply (n : ℕ) (P : ℝ) (i j : Fin n) :
    tridiagActionMatrix n P i j =
      (if i = j then P else 0) - (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then 1 else 0) := by
  simp [tridiagActionMatrix, Matrix.one_apply]

/-- `tridiagActionMatrix n P` is symmetric. -/
theorem isSymm_tridiagActionMatrix (n : ℕ) (P : ℝ) : (tridiagActionMatrix n P).IsSymm := by
  rw [Matrix.IsSymm, tridiagActionMatrix_def, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_one, Matrix.tridiagUnit_transpose]

/-- The linear endpoint vector `f ∈ ℝ^{N - 1}` with `-2 x₀` added at the first interior index
and `-2 x_N` added at the last interior index (summing to `-2 x₀ - 2 x_N` when `N = 2`). -/
def endpointLinearVec (N : ℕ) (x₀ xN : ℝ) : Fin (N - 1) → ℝ :=
  fun i ↦ (if i.val = 0 then -2 * x₀ else 0) + (if i.val + 1 = N - 1 then -2 * xN else 0)

/-- Definitional expansion of `endpointLinearVec`. -/
theorem endpointLinearVec_def (N : ℕ) (x₀ xN : ℝ) :
    endpointLinearVec N x₀ xN =
      fun i ↦ (if i.val = 0 then -2 * x₀ else 0) + (if i.val + 1 = N - 1 then -2 * xN else 0) :=
  rfl

/-- Entrywise evaluation of `endpointLinearVec`. -/
@[simp, grind =]
theorem endpointLinearVec_apply (N : ℕ) (x₀ xN : ℝ) (i : Fin (N - 1)) :
    endpointLinearVec N x₀ xN i =
      (if i.val = 0 then -2 * x₀ else 0) + (if i.val + 1 = N - 1 then -2 * xN else 0) :=
  rfl

/-- Discretized action of the harmonic-plus-quartic oscillator over `N` equal time slices of
width `ε` along a discrete path `x : Fin (N + 1) → ℝ`. -/
noncomputable def discretizedAction (N : ℕ) (m ω ε lam : ℝ) (x : Fin (N + 1) → ℝ) : ℝ :=
  (m / (2 * ε)) * ∑ i : Fin N,
    ((x i.succ - x i.castSucc) ^ 2 - ω ^ 2 * (x i.succ) ^ 2 * ε ^ 2 -
      (2 * lam / m) * (x i.succ) ^ 4 * ε ^ 2)

/-- Definitional expansion of `discretizedAction`. -/
theorem discretizedAction_def (N : ℕ) (m ω ε lam : ℝ) (x : Fin (N + 1) → ℝ) :
    discretizedAction N m ω ε lam x =
      (m / (2 * ε)) * ∑ i : Fin N,
        ((x i.succ - x i.castSucc) ^ 2 - ω ^ 2 * (x i.succ) ^ 2 * ε ^ 2 -
          (2 * lam / m) * (x i.succ) ^ 4 * ε ^ 2) :=
  rfl

/-- Equivalence between the Riemann-sum discretization of the action integral and
`discretizedAction` when `m ≠ 0` and `ε ≠ 0`. -/
theorem discretizedAction_eq_riemannSum (N : ℕ) {m ε : ℝ} (hm : m ≠ 0) (hε : ε ≠ 0)
    (ω lam : ℝ) (x : Fin (N + 1) → ℝ) :
    ∑ i : Fin N,
        ((1 / 2) * m * ((x i.succ - x i.castSucc) / ε) ^ 2 -
          (1 / 2) * m * ω ^ 2 * (x i.succ) ^ 2 - lam * (x i.succ) ^ 4) * ε =
      discretizedAction N m ω ε lam x := by
  rw [discretizedAction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  field_simp [hm, hε]

/-- Dot product of `endpointLinearVec N x₀ xN` with any interior vector `v : Fin (N - 1) → ℝ`. -/
theorem dotProduct_endpointLinearVec {N : ℕ} (hN : 2 ≤ N) (x₀ xN : ℝ)
    (v : Fin (N - 1) → ℝ) :
    dotProduct (endpointLinearVec N x₀ xN) v =
      -2 * x₀ * v ⟨0, by omega⟩ - 2 * xN * v ⟨N - 2, by omega⟩ := by
  have h0 : ∀ i : Fin (N - 1),
      (if i.val = 0 then -2 * x₀ else 0) * v i =
        if i = ⟨0, by omega⟩ then -2 * x₀ * v i else 0 := by
    intro i
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp
    · have hval : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      simp [hi, hval]
  have hlast : ∀ i : Fin (N - 1),
      (if i.val + 1 = N - 1 then -2 * xN else 0) * v i =
        if i = ⟨N - 2, by omega⟩ then -2 * xN * v i else 0 := by
    intro i
    by_cases hi : i = ⟨N - 2, by omega⟩
    · subst hi; simp [show N - 2 + 1 = N - 1 by omega]
    · have hval : i.val + 1 ≠ N - 1 := by
        intro h
        apply hi
        ext
        dsimp
        omega
      simp [hi, hval]
  simp only [dotProduct, endpointLinearVec_apply, add_mul, Finset.sum_add_distrib, h0, hlast,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

/-- Action of a matrix on `endpointLinearVec` extracts the first and last columns. -/
theorem mulVec_endpointLinearVec {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ)
    (x₀ xN : ℝ) (i : Fin (N - 1)) :
    M.mulVec (endpointLinearVec N x₀ xN) i =
      -2 * x₀ * M i ⟨0, by omega⟩ - 2 * xN * M i ⟨N - 2, by omega⟩ := by
  have h : M.mulVec (endpointLinearVec N x₀ xN) i =
      dotProduct (endpointLinearVec N x₀ xN) (fun j ↦ M i j) := by
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [h, dotProduct_endpointLinearVec hN]

/-- Entrywise action of `tridiagActionMatrix n P` on a vector `v : Fin n → ℝ`. -/
theorem tridiagActionMatrix_mulVec_apply (n : ℕ) (P : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    (tridiagActionMatrix n P).mulVec v i =
      P * v i -
        (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0) -
        (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
  simp only [Matrix.mulVec, dotProduct, tridiagActionMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  have hdiag : ∑ j : Fin n, (if i = j then P else 0) * v j = P * v i := by
    have hterm : ∀ j : Fin n, (if i = j then P else 0) * v j = if j = i then P * v j else 0 := by
      intro j
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    simp [hterm]
  have hoff : ∑ j : Fin n,
      (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (1 : ℝ) else 0) * v j =
      (if h : i.val + 1 < n then v ⟨i.val + 1, h⟩ else 0) +
        (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) := by
    have hsplit : ∀ j : Fin n,
        (if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then (1 : ℝ) else 0) * v j =
          (if (i : ℕ) + 1 = j then v j else 0) + (if (j : ℕ) + 1 = i then v j else 0) := by
      intro j
      by_cases h1 : (i : ℕ) + 1 = j
      · have h2 : ¬((j : ℕ) + 1 = i) := by omega
        simp [h1, h2]
      · by_cases h2 : (j : ℕ) + 1 = i <;> simp [h1, h2]
    simp only [hsplit, Finset.sum_add_distrib]
    congr 1
    · split_ifs with hi
      · have hterm : ∀ j : Fin n,
            (if (i : ℕ) + 1 = j then v j else 0) =
              if j = ⟨i.val + 1, hi⟩ then v j else 0 := by
          intro j
          by_cases hj : j = ⟨i.val + 1, hi⟩
          · subst hj; simp
          · have hne : (i : ℕ) + 1 ≠ j := fun h ↦ hj (Fin.ext h.symm)
            simp [hj, hne]
        simp [hterm]
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [show (i : ℕ) + 1 ≠ j by omega]
    · split_ifs with hi
      · have hterm : ∀ j : Fin n,
            (if (j : ℕ) + 1 = i then v j else 0) =
              if j = ⟨i.val - 1, by omega⟩ then v j else 0 := by
          intro j
          by_cases hj : j = ⟨i.val - 1, by omega⟩
          · subst hj; simp [show i.val - 1 + 1 = i.val by omega]
          · have hne : (j : ℕ) + 1 ≠ i := by
              intro h; apply hj; ext; dsimp; omega
            simp [hj, hne]
        simp [hterm]
      · exact Finset.sum_eq_zero fun j _ ↦ by simp [show (j : ℕ) + 1 ≠ i by omega]
  rw [hdiag, hoff]
  ring

/-- Explicit expansion of the quadratic form `vᵀ (tridiagActionMatrix n P) v`. -/
theorem dotProduct_tridiagActionMatrix_mulVec (n : ℕ) (P : ℝ) (v : Fin n → ℝ) :
    dotProduct v ((tridiagActionMatrix n P).mulVec v) =
      P * ∑ i : Fin n, (v i) ^ 2 -
        2 * ∑ i : Fin (n - 1), v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ := by
  simp only [dotProduct, tridiagActionMatrix_mulVec_apply, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin n, v i * (P * v i) = P * ∑ i : Fin n, (v i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  cases n with
  | zero => simp
  | succ m =>
    have h2 : ∑ i : Fin (m + 1), v i * (if h : i.val + 1 < m + 1 then v ⟨i.val + 1, h⟩ else 0) =
        ∑ i : Fin m, v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · exact mul_comm (v i.castSucc) (v ⟨i.castSucc.val + 1, h⟩)
      · simp at h
    have h3 : ∑ i : Fin (m + 1), v i * (if h : 0 < i.val then v ⟨i.val - 1, by omega⟩ else 0) =
        ∑ i : Fin m, v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with h
      · rfl
      · simp at h
    have hcross : ∑ i : Fin (m + 1 - 1), v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ =
        ∑ i : Fin m, v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ := rfl
    rw [h1, h2, h3, hcross]
    ring

/-- Algebraic extraction of boundary terms from the discretized kinetic sum `∑ (x_i - x_{i-1})²`. -/
theorem sum_sq_diff_endpoints {N : ℕ} (hN : 2 ≤ N) (x : Fin (N + 1) → ℝ) :
    ∑ i : Fin N, (x i.succ - x i.castSucc) ^ 2 =
      (x 0) ^ 2 + (x (Fin.last N)) ^ 2 - 2 * x 0 * x ⟨1, by omega⟩ -
      2 * x (Fin.last N) * x ⟨N - 1, by omega⟩ +
      2 * ∑ i : Fin (N - 1), (x ⟨i.val + 1, by omega⟩) ^ 2 -
      2 * ∑ i : Fin (N - 2), x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have hexp : ∀ i : Fin (k + 2),
      (x i.succ - x i.castSucc) ^ 2 =
        (x i.succ) ^ 2 + (x i.castSucc) ^ 2 - 2 * (x i.succ * x i.castSucc) := fun i ↦ by ring
  simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsucc : ∑ i : Fin (k + 2), (x i.succ) ^ 2 =
      (∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2) + (x (Fin.last (k + 2))) ^ 2 :=
    Fin.sum_univ_castSucc (fun i : Fin (k + 2) ↦ (x i.succ) ^ 2)
  have hcast : ∑ i : Fin (k + 2), (x i.castSucc) ^ 2 =
      (x 0) ^ 2 + ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2 :=
    Fin.sum_univ_succ (fun i : Fin (k + 2) ↦ (x i.castSucc) ^ 2)
  have hcross : ∑ i : Fin (k + 2), x i.succ * x i.castSucc =
      x ⟨1, by omega⟩ * x 0 +
        (∑ i : Fin k, x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩) +
        x (Fin.last (k + 2)) * x ⟨k + 1, by omega⟩ := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, ← add_assoc]
    rfl
  have hsum1 : ∑ i : Fin (k + 2 - 1), (x ⟨i.val + 1, by omega⟩) ^ 2 =
      ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2 := rfl
  have hsum2 : ∑ i : Fin (k + 2 - 2), x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩ =
      ∑ i : Fin k, x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩ := rfl
  have hlast : x ⟨k + 2 - 1, by omega⟩ = x ⟨k + 1, by omega⟩ := rfl
  rw [hsucc, hcast, hcross, hsum1, hsum2, hlast]
  ring

/-- Matrix quadratic-form decomposition of the discretized harmonic-plus-quartic action. -/
theorem discretizedAction_eq_quadForm {N : ℕ} (hN : 2 ≤ N) (m ε ω lam : ℝ)
    (x : Fin (N + 1) → ℝ) :
    let v : Fin (N - 1) → ℝ := fun i ↦ x ⟨i.val + 1, by omega⟩
    let A := tridiagActionMatrix (N - 1) (2 - ω ^ 2 * ε ^ 2)
    let f := endpointLinearVec N (x 0) (x (Fin.last N))
    discretizedAction N m ω ε lam x =
      (m / (2 * ε)) *
        (((x 0) ^ 2 + (x (Fin.last N)) ^ 2 - ω ^ 2 * (x (Fin.last N)) ^ 2 * ε ^ 2 -
            (2 * lam / m) * (x (Fin.last N)) ^ 4 * ε ^ 2) +
          (dotProduct v (A.mulVec v) + dotProduct f v -
            (2 * lam / m) * ε ^ 2 * ∑ i : Fin (N - 1), (v i) ^ 4)) := by
  intro v A f
  dsimp only [A, f]
  rw [discretizedAction_def]
  congr 1
  simp only [Finset.sum_sub_distrib]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have hsq : ∑ i : Fin (k + 2), ω ^ 2 * (x i.succ) ^ 2 * ε ^ 2 =
      ω ^ 2 * (x (Fin.last (k + 2))) ^ 2 * ε ^ 2 +
        ω ^ 2 * ε ^ 2 * ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2 := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ω ^ 2 * (x ⟨i.val + 1, by omega⟩) ^ 2 * ε ^ 2 = _
    ring
  have hq : ∑ i : Fin (k + 2), (2 * lam / m) * (x i.succ) ^ 4 * ε ^ 2 =
      (2 * lam / m) * (x (Fin.last (k + 2))) ^ 4 * ε ^ 2 +
        (2 * lam / m) * ε ^ 2 * ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 4 := by
    rw [Fin.sum_univ_castSucc, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (2 * lam / m) * (x ⟨i.val + 1, by omega⟩) ^ 4 * ε ^ 2 = _
    ring
  have hkin := sum_sq_diff_endpoints (N := k + 2) (by omega) x
  have hquad := dotProduct_tridiagActionMatrix_mulVec (k + 2 - 1) (2 - ω ^ 2 * ε ^ 2) v
  have hlin := dotProduct_endpointLinearVec (N := k + 2) (by omega) (x 0) (x (Fin.last (k + 2))) v
  rw [hkin, hsq, hq, hquad, hlin]
  have hv0 : v ⟨0, by omega⟩ = x ⟨1, by omega⟩ := rfl
  have hvlast : v ⟨k + 2 - 2, by omega⟩ = x ⟨k + 2 - 1, by omega⟩ := rfl
  have hvsum : ∑ i : Fin (k + 2 - 1), (v i) ^ 2 =
      ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2 := rfl
  have hv4 : ∑ i : Fin (k + 2 - 1), (v i) ^ 4 =
      ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 4 := rfl
  have hvcross : ∑ i : Fin (k + 2 - 1 - 1), v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ =
      ∑ i : Fin (k + 2 - 2), x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩ := rfl
  rw [hv0, hvlast, hvsum, hv4, hvcross]
  ring

/-- Discretized Euclidean quadratic exponent with vanishing endpoints `x 0 = 0` and
`x (Fin.last N) = 0`. -/
theorem discretizedEuclideanQuad_eq {N : ℕ} (hN : 2 ≤ N) (m ω ħ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : Fin (N + 1) → ℝ) (hx0 : x 0 = 0) (hxN : x (Fin.last N) = 0) :
    -(1 / ħ) * ∑ i : Fin N,
        ((1 / 2) * m * ((x i.succ - x i.castSucc) / ε) ^ 2 +
          (1 / 2) * m * ω ^ 2 * (x i.succ) ^ 2) * ε =
      -(m / (2 * ε * ħ)) *
        ((2 + ω ^ 2 * ε ^ 2) * ∑ i : Fin (N - 1), (x ⟨i.val + 1, by omega⟩) ^ 2 -
          2 * ∑ i : Fin (N - 2), x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩) := by
  have hterm : ∀ i : Fin N,
      ((1 / 2) * m * ((x i.succ - x i.castSucc) / ε) ^ 2 +
        (1 / 2) * m * ω ^ 2 * (x i.succ) ^ 2) * ε =
        (m / (2 * ε)) * ((x i.succ - x i.castSucc) ^ 2 + ω ^ 2 * ε ^ 2 * (x i.succ) ^ 2) := by
    intro i
    field_simp [hε]
  simp only [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  have hkin := sum_sq_diff_endpoints (N := k + 2) (by omega) x
  have hsq : ∑ i : Fin (k + 2), (x i.succ) ^ 2 =
      ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2 := by
    rw [Fin.sum_univ_castSucc, Fin.succ_last, hxN, sq, mul_zero, add_zero]
    rfl
  have hsum1 : ∑ i : Fin (k + 2 - 1), (x ⟨i.val + 1, by omega⟩) ^ 2 =
      ∑ i : Fin (k + 1), (x ⟨i.val + 1, by omega⟩) ^ 2 := rfl
  rw [hkin, hsq, hsum1, hx0, hxN]
  ring

/-- Matrix quadratic-form formulation of the discretized Euclidean quadratic exponent with
vanishing endpoints. -/
theorem discretizedEuclideanQuad_eq_quadForm {N : ℕ} (hN : 2 ≤ N) (m ω ħ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (x : Fin (N + 1) → ℝ) (hx0 : x 0 = 0) (hxN : x (Fin.last N) = 0) :
    let v : Fin (N - 1) → ℝ := fun i ↦ x ⟨i.val + 1, by omega⟩
    (-(1 / ħ)) * ∑ i : Fin N,
        ((1 / 2) * m * ((x i.succ - x i.castSucc) / ε) ^ 2 +
          (1 / 2) * m * ω ^ 2 * (x i.succ) ^ 2) * ε =
      -(m / (2 * ε * ħ)) *
        dotProduct v ((tridiagActionMatrix (N - 1) (2 + ω ^ 2 * ε ^ 2)).mulVec v) := by
  intro v
  rw [discretizedEuclideanQuad_eq hN m ω ħ hε x hx0 hxN,
    dotProduct_tridiagActionMatrix_mulVec (N - 1) (2 + ω ^ 2 * ε ^ 2) v]
  have hvsum : ∑ i : Fin (N - 1), (v i) ^ 2 =
      ∑ i : Fin (N - 1), (x ⟨i.val + 1, by omega⟩) ^ 2 := rfl
  have hvcross : ∑ i : Fin (N - 1 - 1), v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ =
      ∑ i : Fin (N - 2), x ⟨i.val + 2, by omega⟩ * x ⟨i.val + 1, by omega⟩ := by
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
    rfl
  rw [hvsum, hvcross]

/-! ### 2. Chebyshev Determinant Sequence `D(N)` -/

/-- The determinant sequence `D(N) = det (tridiagActionMatrix (N - 1) P)` extended by
`chebyshevDet 0 P = 0`, expressed via rescaled Chebyshev polynomials of the second kind. -/
noncomputable def chebyshevDet (N : ℕ) (P : ℝ) : ℝ :=
  if N = 0 then 0 else (Polynomial.Chebyshev.S ℝ ((N - 1 : ℕ) : ℤ)).eval P

/-- Definitional expansion of `chebyshevDet`. -/
theorem chebyshevDet_def (N : ℕ) (P : ℝ) :
    chebyshevDet N P =
      if N = 0 then 0 else (Polynomial.Chebyshev.S ℝ ((N - 1 : ℕ) : ℤ)).eval P :=
  rfl

/-- Uniform identification of `chebyshevDet N P` with `(Polynomial.Chebyshev.S ℝ (N - 1)).eval P`
for all `N : ℕ`, including `N = 0`. -/
theorem chebyshevDet_eq_eval_S (N : ℕ) (P : ℝ) :
    chebyshevDet N P = (Polynomial.Chebyshev.S ℝ ((N : ℤ) - 1)).eval P := by
  cases N with
  | zero => simp [chebyshevDet, Polynomial.Chebyshev.S_neg_one]
  | succ k => simp [chebyshevDet]

/-- Base value `chebyshevDet 0 P = 0`. -/
@[simp]
theorem chebyshevDet_zero (P : ℝ) : chebyshevDet 0 P = 0 := by
  simp [chebyshevDet]

/-- Base value `chebyshevDet 1 P = 1`. -/
@[simp]
theorem chebyshevDet_one (P : ℝ) : chebyshevDet 1 P = 1 := by
  simp [chebyshevDet, Polynomial.Chebyshev.S_zero]

/-- Base value `chebyshevDet 2 P = P`. -/
@[simp]
theorem chebyshevDet_two (P : ℝ) : chebyshevDet 2 P = P := by
  simp [chebyshevDet, Polynomial.Chebyshev.S_one]

/-- Three-term Chebyshev recurrence `D(N + 2) = P * D(N + 1) - D(N)` for all `N : ℕ`. -/
theorem chebyshevDet_succ_succ (N : ℕ) (P : ℝ) :
    chebyshevDet (N + 2) P = P * chebyshevDet (N + 1) P - chebyshevDet N P := by
  simp only [chebyshevDet_eq_eval_S]
  have h1 : (((N + 2 : ℕ) : ℤ) - 1) = (((N : ℤ) - 1) + 2) := by omega
  have h2 : (((N + 1 : ℕ) : ℤ) - 1) = (((N : ℤ) - 1) + 1) := by omega
  rw [h1, h2, Polynomial.Chebyshev.S_add_two]
  simp

/-- The determinant of the `(N - 1) × (N - 1)` tridiagonal action matrix equals `chebyshevDet N P`
for every `N ≥ 1`. -/
theorem det_tridiagActionMatrix (N : ℕ) (hN : 1 ≤ N) (P : ℝ) :
    (tridiagActionMatrix (N - 1) P).det = chebyshevDet N P := by
  rw [tridiagActionMatrix_def, Matrix.det_smul_one_sub_tridiagUnit, chebyshevDet_def]
  simp [show N ≠ 0 by omega]

private def chebyshevBinomSum (M N : ℕ) (P : ℝ) : ℝ :=
  ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * ((N - 1 - k).choose k : ℝ) * P ^ (N - 1 - 2 * k)

private theorem chebyshevBinomSum_eq_of_le {M₁ M₂ N : ℕ} (hN : 1 ≤ N) (h1 : (N + 1) / 2 ≤ M₁)
    (h12 : M₁ ≤ M₂) (P : ℝ) :
    chebyshevBinomSum M₁ N P = chebyshevBinomSum M₂ N P := by
  unfold chebyshevBinomSum
  refine Finset.sum_subset (Finset.range_mono h12) fun k _ hk ↦ ?_
  rw [Finset.mem_range, not_lt] at hk
  have hlt : N - 1 - k < k := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

/-- Explicit alternating binomial expansion of `chebyshevDet N P` for `1 ≤ N`. -/
theorem chebyshevDet_eq_binom_sum {N : ℕ} (hN : 1 ≤ N) (P : ℝ) :
    chebyshevDet N P =
      ∑ j ∈ Finset.Icc 1 ((N + 1) / 2),
        (-1 : ℝ) ^ (j + 1) * ((N - j).choose (j - 1) : ℝ) * P ^ (N + 1 - 2 * j) := by
  have hreidx : ∀ n : ℕ, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 ((n + 1) / 2),
          (-1 : ℝ) ^ (j + 1) * ((n - j).choose (j - 1) : ℝ) * P ^ (n + 1 - 2 * j) =
        chebyshevBinomSum ((n + 1) / 2) n P := by
    intro n _
    unfold chebyshevBinomSum
    symm
    refine Finset.sum_nbij (· + 1) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_range, Finset.mem_Icc] at hk ⊢
      omega
    · intro a _ b _ h
      dsimp at h
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp; omega⟩
    · intro k _
      have h1 : n - (k + 1) = n - 1 - k := by omega
      have h2 : k + 1 - 1 = k := by omega
      have h3 : n + 1 - 2 * (k + 1) = n - 1 - 2 * k := by omega
      have hsign : (-1 : ℝ) ^ (k + 1 + 1) = (-1 : ℝ) ^ k := by
        rw [show k + 1 + 1 = k + 2 by omega, pow_add, show (-1 : ℝ) ^ 2 = 1 by norm_num, mul_one]
      rw [h1, h2, h3, hsign]
  rw [hreidx N hN]
  have hmain : ∀ n : ℕ, 1 ≤ n → chebyshevDet n P = chebyshevBinomSum n n P := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      match n with
      | 0 => omega
      | 1 => simp [chebyshevBinomSum]
      | 2 => simp [chebyshevBinomSum, Finset.sum_range_succ]
      | m + 3 =>
        have hstep1 := ih (m + 2) (by omega) (by omega)
        have hstep2 := ih (m + 1) (by omega) (by omega)
        rw [chebyshevDet_succ_succ (m + 1) P, hstep1, hstep2]
        rw [chebyshevBinomSum_eq_of_le (N := m + 2) (by omega) (by omega) (Nat.le_succ _) P]
        rw [chebyshevBinomSum_eq_of_le (N := m + 1) (by omega) (by omega) (by omega : m + 1 ≤ m + 2)
          P]
        unfold chebyshevBinomSum
        rw [Finset.sum_range_succ' _ (m + 2), Finset.sum_range_succ' _ (m + 2)]
        rw [mul_add, add_sub_right_comm]
        refine congrArg₂ (· + ·) ?_ (by simp [pow_succ'])
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsub1 : m + 3 - 1 - (k + 1) = m + 1 - k := by omega
        have hsub2 : m + 2 - 1 - (k + 1) = m - k := by omega
        have hsub3 : m + 1 - 1 - k = m - k := by omega
        have hexp1 : m + 3 - 1 - 2 * (k + 1) = m - 2 * k := by omega
        have hexp3 : m + 1 - 1 - 2 * k = m - 2 * k := by omega
        rw [hsub1, hsub2, hsub3, hexp1, hexp3]
        by_cases hk : 2 * k + 1 ≤ m
        · have hexp2 : m + 2 - 1 - 2 * (k + 1) + 1 = m - 2 * k := by omega
          have hmk : m + 1 - k = (m - k) + 1 := by omega
          rw [hmk, Nat.choose_succ_succ, Nat.cast_add]
          have hpow : P * P ^ (m + 2 - 1 - 2 * (k + 1)) = P ^ (m - 2 * k) := by
            rw [← pow_succ', hexp2]
          have hrearr :
              P * ((-1 : ℝ) ^ (k + 1) * ((m - k).choose (k + 1) : ℝ) *
                  P ^ (m + 2 - 1 - 2 * (k + 1))) =
                (-1 : ℝ) ^ (k + 1) * ((m - k).choose (k + 1) : ℝ) *
                  (P * P ^ (m + 2 - 1 - 2 * (k + 1))) := by ring
          rw [hrearr, hpow, pow_succ]
          ring
        · have hch2 : (m - k).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          by_cases hkm : 2 * k = m
          · rw [hch2, show m + 1 - k = k + 1 by omega, show m - k = k by omega]
            simp [pow_succ]
          · rw [Nat.choose_eq_zero_of_lt (by omega : m + 1 - k < k + 1), hch2,
              Nat.choose_eq_zero_of_lt (by omega : m - k < k)]
            simp
  rw [hmain N hN, ← chebyshevBinomSum_eq_of_le (N := N) hN (le_refl _) (by omega) P]

/-- Complex Binet radical formula for `Polynomial.Chebyshev.S ℂ` whenever `Δ ^ 2 = P ^ 2 - 4`
and `Δ ≠ 0`. -/
theorem chebyshevDet_eq_radical (N : ℕ) (P Δ : ℂ) (hΔ : Δ ^ 2 = P ^ 2 - 4) (hΔ0 : Δ ≠ 0) :
    (if N = 0 then (0 : ℂ) else (Polynomial.Chebyshev.S ℂ ((N - 1 : ℕ) : ℤ)).eval P) =
      (2 : ℂ)⁻¹ ^ N / Δ * ((P + Δ) ^ N - (P - Δ) ^ N) := by
  have hS : ∀ n : ℕ,
      (if n = 0 then (0 : ℂ) else (Polynomial.Chebyshev.S ℂ ((n - 1 : ℕ) : ℤ)).eval P) =
        (Polynomial.Chebyshev.S ℂ ((n : ℤ) - 1)).eval P := by
    intro n
    cases n with
    | zero => simp [Polynomial.Chebyshev.S_neg_one]
    | succ k => simp
  rw [hS N]
  have h2 : (2 : ℂ) ≠ 0 := by norm_num
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp [Polynomial.Chebyshev.S_neg_one]
    | 1 =>
      simp only [Nat.cast_one, sub_self, Polynomial.Chebyshev.S_zero, Polynomial.eval_one, pow_one]
      field_simp [h2, hΔ0]
      ring
    | m + 2 =>
      have h1 : (((m + 2 : ℕ) : ℤ) - 1) = (((m : ℤ) - 1) + 2) := by omega
      have h2' : (((m + 1 : ℕ) : ℤ) - 1) = (((m : ℤ) - 1) + 1) := by omega
      rw [h1, Polynomial.Chebyshev.S_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      rw [← h2', ih (m + 1) (by omega), ih m (by omega)]
      have hplus : (P + Δ) ^ 2 = 2 * P * (P + Δ) - 4 := by linear_combination hΔ
      have hminus : (P - Δ) ^ 2 = 2 * P * (P - Δ) - 4 := by linear_combination hΔ
      calc P * ((2 : ℂ)⁻¹ ^ (m + 1) / Δ * ((P + Δ) ^ (m + 1) - (P - Δ) ^ (m + 1))) -
              (2 : ℂ)⁻¹ ^ m / Δ * ((P + Δ) ^ m - (P - Δ) ^ m)
          = (2 : ℂ)⁻¹ ^ (m + 2) / Δ *
              ((2 * P * (P + Δ) - 4) * (P + Δ) ^ m -
                (2 * P * (P - Δ) - 4) * (P - Δ) ^ m) := by
            field_simp [h2, hΔ0]
            ring
        _ = (2 : ℂ)⁻¹ ^ (m + 2) / Δ * ((P + Δ) ^ (m + 2) - (P - Δ) ^ (m + 2)) := by
            rw [← hplus, ← hminus]
            ring

/-- Complex cast of `chebyshevDet N P` agrees with evaluating `Polynomial.Chebyshev.S ℂ` at `P`. -/
theorem chebyshevDet_coe_complex (N : ℕ) (P : ℝ) :
    (chebyshevDet N P : ℂ) =
      if N = 0 then (0 : ℂ) else (Polynomial.Chebyshev.S ℂ ((N - 1 : ℕ) : ℤ)).eval (P : ℂ) := by
  cases N with
  | zero => simp
  | succ k =>
    simp only [chebyshevDet, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    change Complex.ofRealHom ((Polynomial.Chebyshev.S ℝ (k : ℤ)).eval P) =
      (Polynomial.Chebyshev.S ℂ (k : ℤ)).eval (Complex.ofRealHom P)
    rw [← Polynomial.eval_map_apply, Polynomial.Chebyshev.map_S]

/-- Trigonometric evaluation `D(N, 2 cos θ) * sin θ = sin (N θ)`. -/
theorem chebyshevDet_two_mul_cos (N : ℕ) (θ : ℝ) :
    chebyshevDet N (2 * Real.cos θ) * Real.sin θ = Real.sin (N * θ) := by
  rw [chebyshevDet_eq_eval_S, Polynomial.Chebyshev.S_two_mul_real_cos]
  congr 1
  push_cast
  ring

/-- Hyperbolic evaluation `D(N, 2 cosh θ) * sinh θ = sinh (N θ)`. -/
theorem chebyshevDet_two_mul_cosh (N : ℕ) (θ : ℝ) :
    chebyshevDet N (2 * Real.cosh θ) * Real.sinh θ = Real.sinh (N * θ) := by
  rw [chebyshevDet_eq_eval_S, Polynomial.Chebyshev.S_two_mul_real_cosh]
  congr 1
  push_cast
  ring

/-- At `P = 2`, `chebyshevDet N 2 = N` for all `N : ℕ`. -/
theorem chebyshevDet_at_two (N : ℕ) : chebyshevDet N 2 = N := by
  induction N using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | m + 2 =>
      rw [chebyshevDet_succ_succ, ih (m + 1) (by omega), ih m (by omega)]
      push_cast
      ring

/-- For `P ≥ 2`, `chebyshevDet N P` grows at least linearly: `N ≤ chebyshevDet N P`. -/
theorem chebyshevDet_ge_self (N : ℕ) {P : ℝ} (hP : 2 ≤ P) :
    (N : ℝ) ≤ chebyshevDet N P := by
  suffices h : (N : ℝ) ≤ chebyshevDet N P ∧ 1 ≤ chebyshevDet (N + 1) P - chebyshevDet N P from h.1
  induction N with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨hk1, hk2⟩
    have hnext : ((k + 1 : ℕ) : ℝ) ≤ chebyshevDet (k + 1) P := by
      push_cast
      linarith
    refine ⟨hnext, ?_⟩
    rw [chebyshevDet_succ_succ]
    have hD : 0 ≤ chebyshevDet (k + 1) P := le_trans (Nat.cast_nonneg _) hnext
    have hnonneg : 0 ≤ (P - 2) * chebyshevDet (k + 1) P := mul_nonneg (by linarith) hD
    linarith

/-- For `1 ≤ N` and `2 ≤ P`, `chebyshevDet N P` is strictly positive. -/
theorem chebyshevDet_pos_of_two_le {N : ℕ} (hN : 1 ≤ N) {P : ℝ} (hP : 2 ≤ P) :
    0 < chebyshevDet N P := by
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have h2 := chebyshevDet_ge_self N hP
  linarith

/-! ### 3. Explicit Inverse Green's Matrix and Positive Definiteness -/

/-- Casorati / addition identity for `chebyshevDet`:
`D(a + 1) D(b + 1) - D(a) D(b) = D(a + b + 1)`. -/
theorem chebyshevDet_add_mul_sub (a b : ℕ) (P : ℝ) :
    chebyshevDet (a + 1) P * chebyshevDet (b + 1) P -
      chebyshevDet a P * chebyshevDet b P = chebyshevDet (a + b + 1) P := by
  induction a using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [show 1 + 1 = 2 by rfl, show 1 + b + 1 = b + 2 by omega,
        chebyshevDet_two, chebyshevDet_one, one_mul, chebyshevDet_succ_succ]
    | m + 2 =>
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hrec1 : chebyshevDet (m + 2 + 1) P =
          P * chebyshevDet (m + 1 + 1) P - chebyshevDet (m + 1) P := by
        rw [show m + 2 + 1 = (m + 1) + 2 by omega, chebyshevDet_succ_succ]
      have hrec0 := chebyshevDet_succ_succ m P
      have hrec2 : chebyshevDet (m + 2 + b + 1) P =
          P * chebyshevDet (m + 1 + b + 1) P - chebyshevDet (m + b + 1) P := by
        rw [show m + 2 + b + 1 = (m + b + 1) + 2 by omega, chebyshevDet_succ_succ,
          show m + b + 1 + 1 = m + 1 + b + 1 by omega]
      linear_combination chebyshevDet (b + 1) P * hrec1 - chebyshevDet b P * hrec0 +
        P * h1 - h0 - hrec2

/-- Explicit discrete Green's matrix representing the inverse of `tridiagActionMatrix (N - 1) P`:
entry `(i, j)` is `D(N - 1 - max i j) * D(min i j + 1) / D(N)`. -/
noncomputable def tridiagGreenMatrix (N : ℕ) (P : ℝ) : Matrix (Fin (N - 1)) (Fin (N - 1)) ℝ :=
  Matrix.of fun i j ↦
    chebyshevDet (N - 1 - max i.val j.val) P *
      chebyshevDet (min i.val j.val + 1) P / chebyshevDet N P

/-- Definitional expansion of `tridiagGreenMatrix`. -/
theorem tridiagGreenMatrix_def (N : ℕ) (P : ℝ) :
    tridiagGreenMatrix N P = Matrix.of fun i j ↦
      chebyshevDet (N - 1 - max i.val j.val) P *
        chebyshevDet (min i.val j.val + 1) P / chebyshevDet N P :=
  rfl

/-- Entrywise evaluation of `tridiagGreenMatrix`. -/
@[simp, grind =]
theorem tridiagGreenMatrix_apply (N : ℕ) (P : ℝ) (i j : Fin (N - 1)) :
    tridiagGreenMatrix N P i j =
      chebyshevDet (N - 1 - max i.val j.val) P *
        chebyshevDet (min i.val j.val + 1) P / chebyshevDet N P :=
  rfl

/-- `tridiagGreenMatrix N P` is symmetric. -/
theorem isSymm_tridiagGreenMatrix (N : ℕ) (P : ℝ) : (tridiagGreenMatrix N P).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, tridiagGreenMatrix_apply, max_comm, min_comm]

/-- Right-inverse identity `tridiagActionMatrix (N - 1) P * tridiagGreenMatrix N P = 1`
whenever `2 ≤ N` and `chebyshevDet N P ≠ 0`. -/
theorem tridiagActionMatrix_mul_tridiagGreenMatrix {N : ℕ} (hN : 2 ≤ N) {P : ℝ}
    (hdet : chebyshevDet N P ≠ 0) :
    tridiagActionMatrix (N - 1) P * tridiagGreenMatrix N P = 1 := by
  ext i j
  rw [Matrix.one_apply]
  change (tridiagActionMatrix (N - 1) P).mulVec (fun k ↦ tridiagGreenMatrix N P k j) i =
    if i = j then 1 else 0
  rw [tridiagActionMatrix_mulVec_apply]
  have hleft_le (hij : i.val ≤ j.val) :
      (if h : 0 < i.val then tridiagGreenMatrix N P ⟨i.val - 1, by omega⟩ j else 0) =
        chebyshevDet (N - 1 - j.val) P * chebyshevDet i.val P / chebyshevDet N P := by
    split_ifs with hi0
    · simp only [tridiagGreenMatrix_apply, max_eq_right (by omega : i.val - 1 ≤ j.val),
        min_eq_left (by omega : i.val - 1 ≤ j.val), show i.val - 1 + 1 = i.val by omega]
    · simp [show i.val = 0 by omega]
  have hright_ge (hji : j.val ≤ i.val) :
      (if h : i.val + 1 < N - 1 then tridiagGreenMatrix N P ⟨i.val + 1, h⟩ j else 0) =
        chebyshevDet (N - 2 - i.val) P * chebyshevDet (j.val + 1) P / chebyshevDet N P := by
    split_ifs with hi1
    · simp only [tridiagGreenMatrix_apply, max_eq_left (by omega : j.val ≤ i.val + 1),
        min_eq_right (by omega : j.val ≤ i.val + 1),
        show N - 1 - (i.val + 1) = N - 2 - i.val by omega]
    · simp [show N - 2 - i.val = 0 by omega]
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · have hne : i ≠ j := fun h ↦ by omega
    have hi1 : i.val + 1 < N - 1 := by omega
    simp only [hne, ↓reduceIte, hi1, ↓reduceDIte]
    rw [hleft_le (le_of_lt hij), tridiagGreenMatrix_apply, tridiagGreenMatrix_apply]
    simp only [max_eq_right (le_of_lt hij), min_eq_left (le_of_lt hij),
      max_eq_right (by omega : i.val + 1 ≤ j.val), min_eq_left (by omega : i.val + 1 ≤ j.val)]
    have hrec := chebyshevDet_succ_succ i.val P
    rw [show i.val + 1 + 1 = i.val + 2 by omega]
    field_simp [hdet]
    linear_combination -chebyshevDet (N - 1 - j.val) P * hrec
  · have heq : i = j := Fin.ext hij
    subst heq
    simp only [↓reduceIte]
    rw [hright_ge (le_refl _), hleft_le (le_refl _), tridiagGreenMatrix_apply, max_self, min_self]
    have hrec := chebyshevDet_succ_succ i.val P
    have hcas := chebyshevDet_add_mul_sub (i.val + 1) (N - 2 - i.val) P
    rw [show N - 2 - i.val + 1 = N - 1 - i.val by omega,
      show i.val + 1 + (N - 2 - i.val) + 1 = N by omega] at hcas
    field_simp [hdet]
    linear_combination chebyshevDet (N - 1 - i.val) P * (-hrec) + hcas
  · have hne : i ≠ j := fun h ↦ by omega
    have hi0 : 0 < i.val := by omega
    simp only [hne, ↓reduceIte, hi0, ↓reduceDIte]
    rw [hright_ge (le_of_lt hji), tridiagGreenMatrix_apply, tridiagGreenMatrix_apply]
    simp only [max_eq_left (le_of_lt hji), min_eq_right (le_of_lt hji),
      max_eq_left (by omega : j.val ≤ i.val - 1), min_eq_right (by omega : j.val ≤ i.val - 1)]
    have hrec := chebyshevDet_succ_succ (N - 2 - i.val) P
    rw [show N - 2 - i.val + 2 = N - 1 - (i.val - 1) by omega,
      show N - 2 - i.val + 1 = N - 1 - i.val by omega] at hrec
    field_simp [hdet]
    linear_combination -chebyshevDet (j.val + 1) P * hrec

/-- Explicit inverse of `tridiagActionMatrix (N - 1) P` whenever `2 ≤ N` and
`chebyshevDet N P ≠ 0`. -/
theorem tridiagActionMatrix_inv_eq {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hdet : chebyshevDet N P ≠ 0) :
    (tridiagActionMatrix (N - 1) P)⁻¹ = tridiagGreenMatrix N P :=
  Matrix.inv_eq_right_inv (tridiagActionMatrix_mul_tridiagGreenMatrix hN hdet)

/-- Top-left `(0, 0)` entry of `(tridiagActionMatrix (N - 1) P)⁻¹`. -/
theorem tridiagActionMatrix_inv_zero_zero {N : ℕ} (hN : 2 ≤ N) {P : ℝ}
    (hdet : chebyshevDet N P ≠ 0) :
    (tridiagActionMatrix (N - 1) P)⁻¹ ⟨0, by omega⟩ ⟨0, by omega⟩ =
      chebyshevDet (N - 1) P / chebyshevDet N P := by
  rw [tridiagActionMatrix_inv_eq hN hdet, tridiagGreenMatrix_apply]
  simp

/-- Bottom-right `(N - 2, N - 2)` entry of `(tridiagActionMatrix (N - 1) P)⁻¹`. -/
theorem tridiagActionMatrix_inv_last_last {N : ℕ} (hN : 2 ≤ N) {P : ℝ}
    (hdet : chebyshevDet N P ≠ 0) :
    (tridiagActionMatrix (N - 1) P)⁻¹ ⟨N - 2, by omega⟩ ⟨N - 2, by omega⟩ =
      chebyshevDet (N - 1) P / chebyshevDet N P := by
  rw [tridiagActionMatrix_inv_eq hN hdet, tridiagGreenMatrix_apply]
  simp [show N - 1 - (N - 2) = 1 by omega, show N - 2 + 1 = N - 1 by omega]

/-- Corner `(0, N - 2)` entry of `(tridiagActionMatrix (N - 1) P)⁻¹`. -/
theorem tridiagActionMatrix_inv_zero_last {N : ℕ} (hN : 2 ≤ N) {P : ℝ}
    (hdet : chebyshevDet N P ≠ 0) :
    (tridiagActionMatrix (N - 1) P)⁻¹ ⟨0, by omega⟩ ⟨N - 2, by omega⟩ =
      1 / chebyshevDet N P := by
  rw [tridiagActionMatrix_inv_eq hN hdet, tridiagGreenMatrix_apply]
  simp [show N - 1 - (N - 2) = 1 by omega]

/-- First row `(0, m)` of `(tridiagActionMatrix (N - 1) P)⁻¹`. -/
theorem tridiagActionMatrix_inv_zero_apply {N : ℕ} (hN : 2 ≤ N) {P : ℝ}
    (hdet : chebyshevDet N P ≠ 0) (m : Fin (N - 1)) :
    (tridiagActionMatrix (N - 1) P)⁻¹ ⟨0, by omega⟩ m =
      chebyshevDet (N - 1 - m.val) P / chebyshevDet N P := by
  rw [tridiagActionMatrix_inv_eq hN hdet, tridiagGreenMatrix_apply]
  simp

/-- Last row `(N - 2, m)` of `(tridiagActionMatrix (N - 1) P)⁻¹`. -/
theorem tridiagActionMatrix_inv_last_apply {N : ℕ} (hN : 2 ≤ N) {P : ℝ}
    (hdet : chebyshevDet N P ≠ 0) (m : Fin (N - 1)) :
    (tridiagActionMatrix (N - 1) P)⁻¹ ⟨N - 2, by omega⟩ m =
      chebyshevDet (m.val + 1) P / chebyshevDet N P := by
  rw [tridiagActionMatrix_inv_eq hN hdet, tridiagGreenMatrix_apply]
  have hm : m.val ≤ N - 2 := by omega
  simp [max_eq_left hm, min_eq_right hm, show N - 1 - (N - 2) = 1 by omega]

/-- Sum-of-squares decomposition of `vᵀ (tridiagActionMatrix n P) v` for `1 ≤ n`. -/
theorem dotProduct_tridiagActionMatrix_eq_sum_sq {n : ℕ} (hn : 1 ≤ n) (P : ℝ) (v : Fin n → ℝ) :
    dotProduct v ((tridiagActionMatrix n P).mulVec v) =
      (P - 2) * ∑ i : Fin n, (v i) ^ 2 + (v ⟨0, by omega⟩) ^ 2 +
        (∑ i : Fin (n - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2) +
        (v ⟨n - 1, by omega⟩) ^ 2 := by
  rw [dotProduct_tridiagActionMatrix_mulVec]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hdiff : ∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 =
      (∑ i : Fin m, (v ⟨i.val + 1, by omega⟩) ^ 2) +
        (∑ i : Fin m, (v ⟨i.val, by omega⟩) ^ 2) -
        2 * ∑ i : Fin m, v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ := by
    have hexp : ∀ i : Fin m,
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 =
          (v ⟨i.val + 1, by omega⟩) ^ 2 + (v ⟨i.val, by omega⟩) ^ 2 -
            2 * (v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩) := fun i ↦ by ring
    simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : (v ⟨0, by omega⟩) ^ 2 + ∑ i : Fin m, (v ⟨i.val + 1, by omega⟩) ^ 2 =
      ∑ i : Fin (m + 1), (v i) ^ 2 :=
    (Fin.sum_univ_succ (fun i : Fin (m + 1) ↦ (v i) ^ 2)).symm
  have h2 : (∑ i : Fin m, (v ⟨i.val, by omega⟩) ^ 2) + (v ⟨m, by omega⟩) ^ 2 =
      ∑ i : Fin (m + 1), (v i) ^ 2 :=
    (Fin.sum_univ_castSucc (fun i : Fin (m + 1) ↦ (v i) ^ 2)).symm
  have hsum_diff : ∑ i : Fin (m + 1 - 1), (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 =
      ∑ i : Fin m, (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 := rfl
  have hsum_cross : ∑ i : Fin (m + 1 - 1), v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ =
      ∑ i : Fin m, v ⟨i.val + 1, by omega⟩ * v ⟨i.val, by omega⟩ := rfl
  have hlast : v ⟨m + 1 - 1, by omega⟩ = v ⟨m, by omega⟩ := rfl
  rw [hsum_cross, hsum_diff, hlast, hdiff]
  linarith [h1, h2]

/-- The Euclidean tridiagonal matrix `tridiagActionMatrix (N - 1) P` is positive definite
whenever `2 ≤ N` and `2 ≤ P`. -/
theorem posDef_tridiagActionMatrix_of_two_le {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hP : 2 ≤ P) :
    (tridiagActionMatrix (N - 1) P).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_tridiagActionMatrix (N - 1) P
  · intro v hv
    simp only [star_trivial]
    rw [dotProduct_tridiagActionMatrix_eq_sum_sq (by omega : 1 ≤ N - 1) P v]
    have h1 : 0 ≤ (P - 2) * ∑ i : Fin (N - 1), (v i) ^ 2 :=
      mul_nonneg (by linarith) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have h2 : 0 ≤ (v ⟨0, by omega⟩) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ ∑ i : Fin (N - 1 - 1),
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h4 : 0 ≤ (v ⟨N - 1 - 1, by omega⟩) ^ 2 := sq_nonneg _
    by_contra hle
    push Not at hle
    have hv0 : v ⟨0, by omega⟩ = 0 := sq_eq_zero_iff.mp (by linarith)
    have hdiffsq : ∑ i : Fin (N - 1 - 1),
        (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 = 0 := by linarith
    have hdiff : ∀ i : Fin (N - 1 - 1),
        v ⟨i.val + 1, by omega⟩ = v ⟨i.val, by omega⟩ := by
      intro i
      have hsq : (v ⟨i.val + 1, by omega⟩ - v ⟨i.val, by omega⟩) ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp hdiffsq i (Finset.mem_univ i)
      linarith [sq_eq_zero_iff.mp hsq]
    have hall : ∀ k : ℕ, (hk : k < N - 1) → v ⟨k, hk⟩ = 0 := by
      intro k
      induction k with
      | zero => intro _; exact hv0
      | succ j ih =>
        intro hj
        simpa [ih (by omega)] using hdiff ⟨j, by omega⟩
    exact hv (funext fun i ↦ hall i.val i.isLt)

/-! ### 4. Rescaled Gaussian Relations, Discrete Quadratic Forms, and Counterexample -/

/-- Determinant scaling identity for `A' = (-i m / (ħ ε)) • A`. -/
theorem det_smul_tridiagActionMatrix (N : ℕ) (m P : ℝ) {ħ ε : ℝ} (hħ : ħ ≠ 0) (hε : ε ≠ 0) :
    ((-Complex.I * (m : ℂ) / ((ħ : ℂ) * (ε : ℂ))) •
        (tridiagActionMatrix (N - 1) P).map (Complex.ofReal)).det =
      ((m : ℂ) / (Complex.I * (ħ : ℂ) * (ε : ℂ))) ^ (N - 1) *
        (((tridiagActionMatrix (N - 1) P).det : ℝ) : ℂ) := by
  rw [Matrix.det_smul, Fintype.card_fin]
  have hmap : ((tridiagActionMatrix (N - 1) P).map Complex.ofReal).det =
      (((tridiagActionMatrix (N - 1) P).det : ℝ) : ℂ) :=
    (RingHom.map_det Complex.ofRealHom (tridiagActionMatrix (N - 1) P)).symm
  rw [hmap]
  congr 1
  congr 1
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp [hħc, hεc, Complex.I_ne_zero]
  simp [Complex.I_sq]

/-- Inverse scaling identity for `A' = (-i m / (ħ ε)) • A`. -/
theorem inv_smul_tridiagActionMatrix {N : ℕ} (hN : 2 ≤ N) {m ħ ε P : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hε : ε ≠ 0) (hdet : chebyshevDet N P ≠ 0) :
    ((-Complex.I * (m : ℂ) / ((ħ : ℂ) * (ε : ℂ))) •
        (tridiagActionMatrix (N - 1) P).map (Complex.ofReal))⁻¹ =
      (((ħ : ℂ) * (ε : ℂ)) / (-Complex.I * (m : ℂ))) •
        (tridiagActionMatrix (N - 1) P)⁻¹.map (Complex.ofReal) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hc : (-Complex.I * (m : ℂ) / ((ħ : ℂ) * (ε : ℂ))) *
      (((ħ : ℂ) * (ε : ℂ)) / (-Complex.I * (m : ℂ))) = 1 := by
    field_simp [hmc, hħc, hεc, Complex.I_ne_zero]
  rw [hc, one_smul, tridiagActionMatrix_inv_eq hN hdet]
  have hmul : (tridiagActionMatrix (N - 1) P).map Complex.ofReal *
      (tridiagGreenMatrix N P).map Complex.ofReal =
      (tridiagActionMatrix (N - 1) P * tridiagGreenMatrix N P).map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hmul, tridiagActionMatrix_mul_tridiagGreenMatrix hN hdet]
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

/-- Complex quadratic-form scaling identity `f'ᵀ A'⁻¹ f' = (m / (4 i ħ ε)) fᵀ A⁻¹ f`. -/
theorem quadForm_smul_tridiagActionMatrix {N : ℕ} (hN : 2 ≤ N) {m ħ ε P : ℝ}
    (hm : m ≠ 0) (hħ : ħ ≠ 0) (hε : ε ≠ 0) (hdet : chebyshevDet N P ≠ 0)
    (f : Fin (N - 1) → ℝ) :
    let A' := (-Complex.I * (m : ℂ) / ((ħ : ℂ) * (ε : ℂ))) •
      (tridiagActionMatrix (N - 1) P).map (Complex.ofReal)
    let f' : Fin (N - 1) → ℂ := (Complex.I * (m : ℂ) / (2 * (ħ : ℂ) * (ε : ℂ))) •
      (fun i ↦ (f i : ℂ))
    dotProduct f' (A'⁻¹.mulVec f') =
      ((m : ℂ) / (4 * Complex.I * (ħ : ℂ) * (ε : ℂ))) *
        ((dotProduct f ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec f) : ℝ) : ℂ) := by
  intro A' f'
  rw [inv_smul_tridiagActionMatrix hN hm hħ hε hdet]
  have hvec :
      dotProduct f'
        (((((ħ : ℂ) * (ε : ℂ)) / (-Complex.I * (m : ℂ))) •
          (tridiagActionMatrix (N - 1) P)⁻¹.map Complex.ofReal).mulVec f') =
        (Complex.I * (m : ℂ) / (2 * (ħ : ℂ) * (ε : ℂ))) *
          (((ħ : ℂ) * (ε : ℂ)) / (-Complex.I * (m : ℂ))) *
          (Complex.I * (m : ℂ) / (2 * (ħ : ℂ) * (ε : ℂ))) *
          ((dotProduct f ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec f) : ℝ) : ℂ) := by
    simp only [f', dotProduct, Matrix.mulVec, Matrix.smul_apply, Matrix.map_apply, Pi.smul_apply,
      smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hvec]
  congr 1
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  field_simp [hmc, hħc, hεc, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

/-- Explicit evaluation of `fᵀ A⁻¹ f` for the endpoint vector `f = endpointLinearVec N x₀ xN`. -/
theorem endpoint_quadForm_val {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hdet : chebyshevDet N P ≠ 0)
    (x₀ xN : ℝ) :
    let f := endpointLinearVec N x₀ xN
    dotProduct f ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec f) =
      (4 * (x₀ ^ 2 + xN ^ 2) * chebyshevDet (N - 1) P + 8 * x₀ * xN) / chebyshevDet N P := by
  intro f
  rw [dotProduct_endpointLinearVec hN, mulVec_endpointLinearVec hN, mulVec_endpointLinearVec hN]
  have hsym : (tridiagActionMatrix (N - 1) P)⁻¹ ⟨N - 2, by omega⟩ ⟨0, by omega⟩ =
      (tridiagActionMatrix (N - 1) P)⁻¹ ⟨0, by omega⟩ ⟨N - 2, by omega⟩ := by
    rw [tridiagActionMatrix_inv_eq hN hdet]
    exact congrFun (congrFun (isSymm_tridiagGreenMatrix N P) ⟨0, by omega⟩) ⟨N - 2, by omega⟩
  rw [hsym, tridiagActionMatrix_inv_zero_zero hN hdet, tridiagActionMatrix_inv_last_last hN hdet,
    tridiagActionMatrix_inv_zero_last hN hdet]
  ring

/-- Algebraic combination of the endpoint boundary quadratic term `(x₀² + x_N²)/ε` and
`-fᵀ A⁻¹ f / (4 ε)` yielding `(x₀² + x_N²) (D(N) - D(N - 1)) / (D(N) ε) - 2 x₀ x_N / (D(N) ε)`. -/
theorem endpoint_quadForm_eq {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hdet : chebyshevDet N P ≠ 0)
    (x₀ xN ε : ℝ) :
    let f := endpointLinearVec N x₀ xN
    (x₀ ^ 2 + xN ^ 2) / ε - dotProduct f ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec f) / (4 * ε) =
      (x₀ ^ 2 + xN ^ 2) * (chebyshevDet N P - chebyshevDet (N - 1) P) /
        (chebyshevDet N P * ε) - 2 * x₀ * xN / (chebyshevDet N P * ε) := by
  intro f
  rw [endpoint_quadForm_val hN hdet x₀ xN]
  by_cases hε : ε = 0
  · subst hε; simp
  · field_simp [hdet, hε]
    ring

/-- Complex exponent combination for the discrete harmonic-oscillator propagator. -/
theorem endpoint_exponent_eq {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hdet : chebyshevDet N P ≠ 0)
    (m ω x₀ xN : ℝ) {ħ ε : ℝ} (hħ : ħ ≠ 0) (hε : ε ≠ 0) :
    let f := endpointLinearVec N x₀ xN
    ((m : ℂ) / (8 * Complex.I * (ħ : ℂ) * (ε : ℂ))) *
        ((dotProduct f ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec f) : ℝ) : ℂ) +
      (Complex.I * (m : ℂ) / (2 * (ε : ℂ) * (ħ : ℂ))) *
        ((x₀ ^ 2 + xN ^ 2 - ω ^ 2 * xN ^ 2 * ε ^ 2 : ℝ) : ℂ) =
      (Complex.I * (m : ℂ) / (2 * (ħ : ℂ))) *
        (((x₀ ^ 2 + xN ^ 2) * (chebyshevDet N P - chebyshevDet (N - 1) P) /
            (chebyshevDet N P * ε) -
          2 * x₀ * xN / (chebyshevDet N P * ε) - ω ^ 2 * xN ^ 2 * ε : ℝ) : ℂ) := by
  intro f
  rw [endpoint_quadForm_val hN hdet x₀ xN]
  have hdetc : (chebyshevDet N P : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdet
  have hħc : (ħ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hħ
  have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  push_cast
  field_simp [hdetc, hħc, hεc, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]

/-- Expansion of the quadratic form of any symmetric matrix into twice its strictly
lower-triangular part plus its diagonal. -/
theorem dotProduct_symm_eq_two_mul_strict_lower_add_diag {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (J : Fin n → ℝ) :
    dotProduct J (M.mulVec J) =
      2 * (∑ l : Fin n, ∑ k ∈ Finset.univ.filter (· < l), M l k * J l * J k) +
        ∑ l : Fin n, M l l * (J l) ^ 2 := by
  have hfull : dotProduct J (M.mulVec J) =
      ∑ l : Fin n, ∑ k : Fin n, M l k * J l * J k := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfull]
  have htri : ∀ l : Fin n, ∑ k : Fin n, M l k * J l * J k =
      (∑ k ∈ Finset.univ.filter (· < l), M l k * J l * J k) +
        M l l * (J l) ^ 2 +
        (∑ k ∈ Finset.univ.filter (l < ·), M l k * J l * J k) := by
    intro l
    have hsplit : ∀ k : Fin n, M l k * J l * J k =
        (if k < l then M l k * J l * J k else 0) +
          (if k = l then M l k * J l * J k else 0) +
          (if l < k then M l k * J l * J k else 0) := by
      intro k
      rcases lt_trichotomy k l with hlt | rfl | hgt
      · simp only [hlt, ne_of_lt hlt, not_lt_of_gt hlt, ↓reduceIte, add_zero]
      · simp only [lt_self_iff_false, ↓reduceIte, zero_add, add_zero]
      · simp only [hgt, ne_of_gt hgt, not_lt_of_gt hgt, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
    simp only [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
    ring
  simp only [htri, Finset.sum_add_distrib]
  have hupper : ∑ l : Fin n, ∑ k ∈ Finset.univ.filter (l < ·), M l k * J l * J k =
      ∑ l : Fin n, ∑ k ∈ Finset.univ.filter (· < l), M l k * J l * J k := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with h
    · have hlk : M k l = M l k := congrFun (congrFun hM l) k
      rw [hlk]; ring
    · rfl
  rw [hupper]
  ring

/-- Equivalent expansion of a symmetric quadratic form into twice its weak lower-triangular sum
(`k ≤ l`) minus its diagonal. -/
theorem dotProduct_symm_eq_two_mul_weak_lower_sub_diag {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsSymm) (J : Fin n → ℝ) :
    dotProduct J (M.mulVec J) =
      2 * (∑ l : Fin n, ∑ k ∈ Finset.univ.filter (· ≤ l), M l k * J l * J k) -
        ∑ l : Fin n, M l l * (J l) ^ 2 := by
  rw [dotProduct_symm_eq_two_mul_strict_lower_add_diag hM J]
  have hle : ∀ l : Fin n,
      ∑ k ∈ Finset.univ.filter (· ≤ l), M l k * J l * J k =
        (∑ k ∈ Finset.univ.filter (· < l), M l k * J l * J k) + M l l * (J l) ^ 2 := by
    intro l
    simp only [Finset.sum_filter]
    have hsplit : ∀ k : Fin n,
        (if k ≤ l then M l k * J l * J k else 0) =
          (if k < l then M l k * J l * J k else 0) + (if k = l then M l k * J l * J k else 0) := by
      intro k
      rcases lt_trichotomy k l with hlt | rfl | hgt
      · simp only [le_of_lt hlt, hlt, ne_of_lt hlt, ↓reduceIte, add_zero]
      · simp only [le_refl, lt_self_iff_false, ↓reduceIte, zero_add]
      · simp only [not_le_of_gt hgt, not_lt_of_gt hgt, ne_of_gt hgt, ↓reduceIte, add_zero]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp only [hle, Finset.sum_add_distrib]
  ring

/-- Expansion of `Fᵀ A⁻¹ F` for the forced harmonic oscillator vector
`F = (2 ε² / m) • J + endpointLinearVec N x₀ xN`. -/
theorem forced_quadForm_decomp {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hdet : chebyshevDet N P ≠ 0)
    (m ε x₀ xN : ℝ) (J : Fin (N - 1) → ℝ) :
    let Ainv := (tridiagActionMatrix (N - 1) P)⁻¹
    let F := (2 * ε ^ 2 / m) • J + endpointLinearVec N x₀ xN
    dotProduct F (Ainv.mulVec F) =
      (4 * x₀ ^ 2 + 4 * xN ^ 2) * Ainv ⟨0, by omega⟩ ⟨0, by omega⟩ +
        8 * x₀ * xN * Ainv ⟨0, by omega⟩ ⟨N - 2, by omega⟩ -
        (8 * ε ^ 2 / m) * x₀ * ∑ k : Fin (N - 1), Ainv ⟨0, by omega⟩ k * J k -
        (8 * ε ^ 2 / m) * xN * ∑ k : Fin (N - 1), Ainv ⟨N - 2, by omega⟩ k * J k +
        (4 * ε ^ 4 / m ^ 2) * dotProduct J (Ainv.mulVec J) := by
  intro Ainv F
  have hsym : Ainv.IsSymm := by
    dsimp only [Ainv]
    rw [tridiagActionMatrix_inv_eq hN hdet]
    exact isSymm_tridiagGreenMatrix N P
  set c : ℝ := 2 * ε ^ 2 / m
  set f : Fin (N - 1) → ℝ := endpointLinearVec N x₀ xN
  have hF : F = c • J + f := rfl
  have hexpand : dotProduct (c • J + f) (Ainv.mulVec (c • J + f)) =
      c ^ 2 * dotProduct J (Ainv.mulVec J) +
        2 * c * dotProduct f (Ainv.mulVec J) +
        dotProduct f (Ainv.mulVec f) := by
    have hmul : Ainv.mulVec (c • J + f) = c • Ainv.mulVec J + Ainv.mulVec f := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    rw [hmul, add_dotProduct, dotProduct_add, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul]
    have hcross : dotProduct J (Ainv.mulVec f) = dotProduct f (Ainv.mulVec J) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm]
    rw [hcross]
    simp only [smul_eq_mul]
    ring
  rw [hF, hexpand]
  have hfAf : dotProduct f (Ainv.mulVec f) =
      (4 * x₀ ^ 2 + 4 * xN ^ 2) * Ainv ⟨0, by omega⟩ ⟨0, by omega⟩ +
        8 * x₀ * xN * Ainv ⟨0, by omega⟩ ⟨N - 2, by omega⟩ := by
    dsimp only [Ainv, f]
    rw [endpoint_quadForm_val hN hdet x₀ xN, tridiagActionMatrix_inv_zero_zero hN hdet,
      tridiagActionMatrix_inv_zero_last hN hdet]
    ring
  have hfAJ : dotProduct f (Ainv.mulVec J) =
      -2 * x₀ * ∑ k : Fin (N - 1), Ainv ⟨0, by omega⟩ k * J k -
        2 * xN * ∑ k : Fin (N - 1), Ainv ⟨N - 2, by omega⟩ k * J k := by
    rw [dotProduct_endpointLinearVec hN]
    simp only [Matrix.mulVec, dotProduct]
  rw [hfAf, hfAJ]
  dsimp only [c]
  ring

/-- Exact discrete quadratic form of the forced harmonic oscillator in terms of `chebyshevDet`,
with the exact symmetric double sum over `k < l` plus the diagonal term. -/
theorem forced_quadForm_exact {N : ℕ} (hN : 2 ≤ N) {P : ℝ} (hdet : chebyshevDet N P ≠ 0)
    (m ε x₀ xN : ℝ) (J : Fin (N - 1) → ℝ) :
    let F := (2 * ε ^ 2 / m) • J + endpointLinearVec N x₀ xN
    dotProduct F ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec F) =
      (4 * (x₀ ^ 2 + xN ^ 2) * chebyshevDet (N - 1) P + 8 * x₀ * xN) / chebyshevDet N P -
        (8 * ε ^ 2 / m) * x₀ *
          ∑ k : Fin (N - 1), chebyshevDet (N - 1 - k.val) P / chebyshevDet N P * J k -
        (8 * ε ^ 2 / m) * xN *
          ∑ k : Fin (N - 1), chebyshevDet (k.val + 1) P / chebyshevDet N P * J k +
        (4 * ε ^ 4 / m ^ 2) *
          (2 * (∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l),
              chebyshevDet (N - 1 - l.val) P * chebyshevDet (k.val + 1) P /
                chebyshevDet N P * J l * J k) +
            ∑ l : Fin (N - 1),
              chebyshevDet (N - 1 - l.val) P * chebyshevDet (l.val + 1) P /
                chebyshevDet N P * (J l) ^ 2) := by
  intro F
  rw [forced_quadForm_decomp hN hdet m ε x₀ xN J]
  rw [tridiagActionMatrix_inv_zero_zero hN hdet, tridiagActionMatrix_inv_zero_last hN hdet]
  have hrow0 : ∑ k : Fin (N - 1), (tridiagActionMatrix (N - 1) P)⁻¹ ⟨0, by omega⟩ k * J k =
      ∑ k : Fin (N - 1), chebyshevDet (N - 1 - k.val) P / chebyshevDet N P * J k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [tridiagActionMatrix_inv_zero_apply hN hdet]
  have hrowLast : ∑ k : Fin (N - 1), (tridiagActionMatrix (N - 1) P)⁻¹ ⟨N - 2, by omega⟩ k * J k =
      ∑ k : Fin (N - 1), chebyshevDet (k.val + 1) P / chebyshevDet N P * J k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [tridiagActionMatrix_inv_last_apply hN hdet]
  have hJ : dotProduct J ((tridiagActionMatrix (N - 1) P)⁻¹.mulVec J) =
      2 * (∑ l : Fin (N - 1), ∑ k ∈ Finset.univ.filter (· < l),
          chebyshevDet (N - 1 - l.val) P * chebyshevDet (k.val + 1) P /
            chebyshevDet N P * J l * J k) +
        ∑ l : Fin (N - 1),
          chebyshevDet (N - 1 - l.val) P * chebyshevDet (l.val + 1) P /
            chebyshevDet N P * (J l) ^ 2 := by
    rw [tridiagActionMatrix_inv_eq hN hdet,
      dotProduct_symm_eq_two_mul_strict_lower_add_diag (isSymm_tridiagGreenMatrix N P) J]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      have hkl : k.val ≤ l.val := le_of_lt (Finset.mem_filter.mp hk).2
      rw [tridiagGreenMatrix_apply, max_eq_left hkl, min_eq_right hkl]
    · refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [tridiagGreenMatrix_apply, max_self, min_self]
  rw [hrow0, hrowLast, hJ]
  ring

/-- Concrete counterexample at `N = 3`, `ω = 1 / 2`, `ε = 1` (`P = 2 - ω² ε² = 7 / 4`),
and constant forcing `J = (1, 1)` showing that the doubled weak lower-triangular sum over `m ≤ l`
overcounts the diagonal `l = m` (`48 / 11` versus the true value `8 / 3`). -/
theorem expFH_diagonal_counterexample :
    let P : ℝ := 2 - (1 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2
    let J : Fin 2 → ℝ := fun _ ↦ 1
    chebyshevDet 3 P ≠ 0 ∧
      dotProduct J ((tridiagActionMatrix 2 P)⁻¹.mulVec J) = 8 / 3 ∧
      2 * (∑ l : Fin 2, ∑ m ∈ Finset.univ.filter (· ≤ l),
        tridiagGreenMatrix 3 P l m * J l * J m) = 48 / 11 ∧
      dotProduct J ((tridiagActionMatrix 2 P)⁻¹.mulVec J) ≠
        2 * (∑ l : Fin 2, ∑ m ∈ Finset.univ.filter (· ≤ l),
          tridiagGreenMatrix 3 P l m * J l * J m) := by
  intro P J
  have hP : P = 7 / 4 := by norm_num [P]
  have hD3 : chebyshevDet 3 P = 33 / 16 := by
    rw [show (3 : ℕ) = 1 + 2 by rfl, chebyshevDet_succ_succ, chebyshevDet_two, chebyshevDet_one,
      hP]
    norm_num
  have hD3ne : chebyshevDet 3 P ≠ 0 := by rw [hD3]; norm_num
  have hinv : (tridiagActionMatrix 2 P)⁻¹ = tridiagGreenMatrix 3 P :=
    tridiagActionMatrix_inv_eq (N := 3) (by omega) hD3ne
  have hG00 : tridiagGreenMatrix 3 P 0 0 = 28 / 33 := by
    rw [tridiagGreenMatrix_apply, hD3]
    simp [hP]
    norm_num
  have hG11 : tridiagGreenMatrix 3 P 1 1 = 28 / 33 := by
    rw [tridiagGreenMatrix_apply, hD3]
    simp [hP]
    norm_num
  have hG01 : tridiagGreenMatrix 3 P 0 1 = 16 / 33 := by
    rw [tridiagGreenMatrix_apply, hD3]
    simp
  have hG10 : tridiagGreenMatrix 3 P 1 0 = 16 / 33 := by
    rw [tridiagGreenMatrix_apply, hD3]
    simp
  have htrue : dotProduct J ((tridiagActionMatrix 2 P)⁻¹.mulVec J) = 8 / 3 := by
    rw [hinv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, J, hG00, hG01, hG10, hG11]
    norm_num
  have hdouble : 2 * (∑ l : Fin 2, ∑ m ∈ Finset.univ.filter (· ≤ l),
      tridiagGreenMatrix 3 P l m * J l * J m) = 48 / 11 := by
    simp only [Finset.sum_filter, Fin.sum_univ_two, J]
    have h00 : (0 : Fin 2) ≤ 0 := le_refl _
    have h01 : (0 : Fin 2) ≤ 1 := by decide
    have h10 : ¬((1 : Fin 2) ≤ 0) := by decide
    have h11 : (1 : Fin 2) ≤ 1 := le_refl _
    simp only [h00, h01, h10, h11, ↓reduceIte, hG00, hG10, hG11]
    norm_num
  refine ⟨hD3ne, htrue, hdouble, ?_⟩
  rw [htrue, hdouble]
  norm_num

end Papers.arxiv_2406_01454
