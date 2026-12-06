module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongdan Li, Yawen Sun, Huanshui Zhang, "A
   General Method for Optimal Decentralized Control with Current State/Output Feedback
   Strategy", arXiv:2409.04144 (arXiv:2409.04144v1), https://arxiv.org/abs/2409.04144v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Forward Riccati Iteration and Kronecker Vectorization

This module formalizes the forward/backward Riccati iteration, steady-state ARE consistency,
and Kronecker vectorization of the decentralized gain equations from Section 3.2 of Hongdan Li,
Yawen Sun, and Huanshui Zhang, *A General Method for Optimal Decentralized Control with Current
State/Output Feedback Strategy* (`arXiv:2409.04144v1`, CC BY 4.0).

## Main declarations

* `riccatiStep`, `forwardRiccati`, `forwardRiccatiFromScalar`, `linearBackwardRiccati`:
  discrete-time Riccati operator and forward/backward matrix iterations, symmetry and positive
  (semi)definiteness preservation, constant-gain series expansion, and steady-state ARE
  (`IsSteadyStateARE`) uniqueness and convergence.
* `vec_mul_mul`, `gainStack`, `gainStackEquiv`, `kroneckerSysMat`, `kroneckerSysRhs`,
  `kroneckerSysMatOfBlocks`, `kroneckerSysRhsOfBlocks`: Kronecker vectorization equivalence for
  the coupled two-controller gain optimality equations, trace quadratic-form identity, and
  symmetry and positive (semi)definiteness.

## Source correspondence

Corresponds to `arXivdecentralized08.tex`, Section 3.2 (`(3.05)`,
Lemma 1, and `\bar{A}(k)\bar{x}(k) = \bar{b}(k)`). Because `K₁` (`m₁ × n₁`) and
`K₂` (`m₂ × n₂`) need not share column counts in general, `\bar{x}` is modeled on
`(n₁ × m₁) ⊕ (n₂ × m₂) → R`, and the `(2,2)` block `X₂₂ ⊗ₖ Υ₂₂` matches `X₂₂ᵀ ⊗ₖ Υ₂₂` under
`X₂₂ = x₂ x₂'`.

## Formalization Notes

None.
-/

public section

open Filter Matrix
open scoped Kronecker Topology

namespace Papers.arxiv_2409_04144

/-! ### 1. Forward Riccati iteration and steady-state consistency -/

section ForwardRiccati

/-- Single discrete-time Riccati operator step
`Q + Kᵀ * R * K + (A + B * K)ᵀ * P * (A + B * K)`. -/
@[expose] def riccatiStep {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  Q + Kᵀ * R * K + (A + B * K)ᵀ * P * (A + B * K)

/-- Definitional expansion of `riccatiStep`. -/
theorem riccatiStep_def {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P : Matrix n n 𝕜) :
    riccatiStep A B Q R K P = Q + Kᵀ * R * K + (A + B * K)ᵀ * P * (A + B * K) := rfl

/-- `riccatiStep` preserves matrix symmetry. -/
theorem riccatiStep_isSymm {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : Matrix m n 𝕜) {P : Matrix n n 𝕜} (hQ : Q.IsSymm) (hR : R.IsSymm) (hP : P.IsSymm) :
    (riccatiStep A B Q R K P).IsSymm := by
  rw [riccatiStep_def, IsSymm, transpose_add, transpose_add, transpose_mul, transpose_mul,
    transpose_transpose, hQ.eq, hR.eq, transpose_mul, transpose_mul, transpose_transpose, hP.eq,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- `riccatiStep` preserves positive semidefiniteness over a trivial-star ordered commutative ring
such as `ℝ`. -/
theorem riccatiStep_posSemidef {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [TrivialStar 𝕜] [AddLeftMono 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : Matrix m n 𝕜) {P : Matrix n n 𝕜}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP : P.PosSemidef) :
    (riccatiStep A B Q R K P).PosSemidef := by
  rw [riccatiStep_def, ← conjTranspose_eq_transpose_of_trivial K,
    ← conjTranspose_eq_transpose_of_trivial (A + B * K)]
  exact (hQ.add (hR.conjTranspose_mul_mul_same K)).add (hP.conjTranspose_mul_mul_same (A + B * K))

/-- `riccatiStep` produces a positive definite matrix whenever `Q` is positive definite and `R`,
`P` are positive semidefinite. -/
theorem riccatiStep_posDef_of_posDef_left {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [TrivialStar 𝕜] [AddLeftMono 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : Matrix m n 𝕜) {P : Matrix n n 𝕜}
    (hQ : Q.PosDef) (hR : R.PosSemidef) (hP : P.PosSemidef) :
    (riccatiStep A B Q R K P).PosDef := by
  rw [riccatiStep_def, ← conjTranspose_eq_transpose_of_trivial K,
    ← conjTranspose_eq_transpose_of_trivial (A + B * K)]
  exact (hQ.add_posSemidef (hR.conjTranspose_mul_mul_same K)).add_posSemidef
    (hP.conjTranspose_mul_mul_same (A + B * K))

/-- Difference of two `riccatiStep` evaluations at the same gain `K`. -/
theorem riccatiStep_sub_riccatiStep {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P₁ P₂ : Matrix n n 𝕜) :
    riccatiStep A B Q R K P₁ - riccatiStep A B Q R K P₂ =
      (A + B * K)ᵀ * (P₁ - P₂) * (A + B * K) := by
  simp only [riccatiStep_def, add_sub_add_left_eq_sub, Matrix.sub_mul, Matrix.mul_sub]

/-- Forward Riccati iteration starting from an initial matrix `P₀`. -/
@[expose] def forwardRiccati {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P₀ : Matrix n n 𝕜) : ℕ → Matrix n n 𝕜
  | 0 => P₀
  | k + 1 => riccatiStep A B Q R (K k) (forwardRiccati A B Q R K P₀ k)

/-- Initial value of `forwardRiccati`. -/
@[simp, grind =]
theorem forwardRiccati_zero {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P₀ : Matrix n n 𝕜) : forwardRiccati A B Q R K P₀ 0 = P₀ := rfl

/-- Recursive step of `forwardRiccati`. -/
@[simp, grind =]
theorem forwardRiccati_succ {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P₀ : Matrix n n 𝕜) (k : ℕ) :
    forwardRiccati A B Q R K P₀ (k + 1) =
      riccatiStep A B Q R (K k) (forwardRiccati A B Q R K P₀ k) := rfl

/-- Forward Riccati iteration initialized at `P(0) = δ • 1`. -/
@[expose] def forwardRiccatiFromScalar {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (δ : 𝕜) : ℕ → Matrix n n 𝕜 :=
  forwardRiccati A B Q R K (δ • (1 : Matrix n n 𝕜))

/-- Definitional expansion of `forwardRiccatiFromScalar`. -/
@[simp, grind =]
theorem forwardRiccatiFromScalar_def {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (δ : 𝕜) :
    forwardRiccatiFromScalar A B Q R K δ =
      forwardRiccati A B Q R K (δ • (1 : Matrix n n 𝕜)) := rfl

/-- `forwardRiccati` preserves symmetry. -/
theorem forwardRiccati_isSymm {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : ℕ → Matrix m n 𝕜) {P₀ : Matrix n n 𝕜}
    (hQ : Q.IsSymm) (hR : R.IsSymm) (hP₀ : P₀.IsSymm) (k : ℕ) :
    (forwardRiccati A B Q R K P₀ k).IsSymm := by
  induction k with | zero => exact hP₀ | succ k ih => exact riccatiStep_isSymm (K k) hQ hR ih

/-- `forwardRiccati` preserves positive semidefiniteness. -/
theorem forwardRiccati_posSemidef {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [TrivialStar 𝕜] [AddLeftMono 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : ℕ → Matrix m n 𝕜) {P₀ : Matrix n n 𝕜}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (hP₀ : P₀.PosSemidef) (k : ℕ) :
    (forwardRiccati A B Q R K P₀ k).PosSemidef := by
  induction k with
  | zero => exact hP₀
  | succ k ih => exact riccatiStep_posSemidef (K k) hQ hR ih

/-- `forwardRiccatiFromScalar` is positive semidefinite for every `k` when `0 ≤ δ`. -/
theorem forwardRiccatiFromScalar_posSemidef {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    [TrivialStar 𝕜] [AddLeftMono 𝕜] [PosSMulMono 𝕜 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : ℕ → Matrix m n 𝕜) {δ : 𝕜} (hδ : 0 ≤ δ) (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (k : ℕ) : (forwardRiccatiFromScalar A B Q R K δ k).PosSemidef :=
  forwardRiccati_posSemidef K hQ hR (Matrix.PosSemidef.one.smul hδ) k

/-- `forwardRiccatiFromScalar` is positive definite for every `k` when `0 < δ` and `Q.PosDef`. -/
theorem forwardRiccatiFromScalar_posDef {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] [CommRing 𝕜] [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜]
    [TrivialStar 𝕜] [IsProperStar 𝕜] [AddLeftMono 𝕜] [PosSMulStrictMono 𝕜 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    (K : ℕ → Matrix m n 𝕜) {δ : 𝕜} (hδ : 0 < δ) (hQ : Q.PosDef) (hR : R.PosSemidef) (k : ℕ) :
    (forwardRiccatiFromScalar A B Q R K δ k).PosDef := by
  cases k with
  | zero => exact Matrix.PosDef.one.smul hδ
  | succ k =>
    exact riccatiStep_posDef_of_posDef_left (K k) hQ hR
      (forwardRiccatiFromScalar_posSemidef K hδ.le hQ.posSemidef hR k)

/-- Auxiliary reverse-indexed helper for `linearBackwardRiccati`. -/
@[expose] def linearBackwardRiccatiAux {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P_term : Matrix n n 𝕜) (N : ℕ) : ℕ → Matrix n n 𝕜
  | 0 => P_term
  | d + 1 => riccatiStep A B Q R (K (N - d)) (linearBackwardRiccatiAux A B Q R K P_term N d)

/-- Backward Riccati sequence on horizon `N + 1` with terminal value `P(N + 1) = P_term` for
unconstrained linear gains `K : ℕ → Matrix m n 𝕜`. -/
@[expose] def linearBackwardRiccati {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P_term : Matrix n n 𝕜) (N k : ℕ) : Matrix n n 𝕜 :=
  linearBackwardRiccatiAux A B Q R K P_term N (N + 1 - k)

/-- Terminal condition `P(N + 1) = P_term` for `linearBackwardRiccati`. -/
@[simp]
theorem linearBackwardRiccati_terminal {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P_term : Matrix n n 𝕜) (N : ℕ) :
    linearBackwardRiccati A B Q R K P_term N (N + 1) = P_term := by
  simp [linearBackwardRiccati, linearBackwardRiccatiAux]

/-- Backward Riccati recurrence for `k ≤ N`. -/
theorem linearBackwardRiccati_step {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P_term : Matrix n n 𝕜) {N k : ℕ} (hk : k ≤ N) :
    linearBackwardRiccati A B Q R K P_term N k =
      riccatiStep A B Q R (K k) (linearBackwardRiccati A B Q R K P_term N (k + 1)) := by
  have hsub : N + 1 - k = (N - k) + 1 := by omega
  have hsub' : N + 1 - (k + 1) = N - k := by omega
  have hidx : N - (N - k) = k := by omega
  rw [linearBackwardRiccati, hsub, linearBackwardRiccatiAux, hidx, linearBackwardRiccati, hsub']

/-- `linearBackwardRiccati` equals `P_term` whenever `N < k`. -/
theorem linearBackwardRiccati_of_lt {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P_term : Matrix n n 𝕜) {N k : ℕ} (hk : N < k) :
    linearBackwardRiccati A B Q R K P_term N k = P_term := by
  have hsub : N + 1 - k = 0 := Nat.sub_eq_zero_of_le (Nat.succ_le_of_lt hk)
  rw [linearBackwardRiccati, hsub]; rfl

/-- Piecewise recursive characterization of `linearBackwardRiccati`. -/
theorem linearBackwardRiccati_def {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : ℕ → Matrix m n 𝕜) (P_term : Matrix n n 𝕜) (N k : ℕ) :
    linearBackwardRiccati A B Q R K P_term N k =
      if k ≤ N then
        riccatiStep A B Q R (K k) (linearBackwardRiccati A B Q R K P_term N (k + 1))
      else P_term := by
  split_ifs with hk
  · exact linearBackwardRiccati_step A B Q R K P_term hk
  · exact linearBackwardRiccati_of_lt A B Q R K P_term (Nat.lt_of_not_ge hk)

/-- Steady-state algebraic Riccati equation `P = riccatiStep A B Q R K P`. -/
@[expose] def IsSteadyStateARE {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P : Matrix n n 𝕜) : Prop :=
  P = riccatiStep A B Q R K P

/-- Characterization of `IsSteadyStateARE`. -/
@[simp, grind =]
lemma isSteadyStateARE_iff {n m 𝕜 : Type*} [Fintype n] [Fintype m] [CommRing 𝕜]
    {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    {K : Matrix m n 𝕜} {P : Matrix n n 𝕜} :
    IsSteadyStateARE A B Q R K P ↔ P = riccatiStep A B Q R K P := Iff.rfl

/-- A steady-state ARE solution is fixed by `forwardRiccati` under constant gain `K`. -/
theorem forwardRiccati_const_of_isSteadyStateARE {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [CommRing 𝕜] {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    {K : Matrix m n 𝕜} {P : Matrix n n 𝕜} (hP : IsSteadyStateARE A B Q R K P) (k : ℕ) :
    forwardRiccati A B Q R (fun _ ↦ K) P k = P := by
  induction k with | zero => rfl | succ k ih => rw [forwardRiccati_succ, ih, ← hP]

/-- A steady-state ARE solution is fixed by `linearBackwardRiccati` under constant gain `K`. -/
theorem linearBackwardRiccati_const_of_isSteadyStateARE {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [CommRing 𝕜] {A : Matrix n n 𝕜} {B : Matrix n m 𝕜} {Q : Matrix n n 𝕜} {R : Matrix m m 𝕜}
    {K : Matrix m n 𝕜} {P : Matrix n n 𝕜} (hP : IsSteadyStateARE A B Q R K P) (N k : ℕ) :
    linearBackwardRiccati A B Q R (fun _ ↦ K) P N k = P := by
  have haux : ∀ d : ℕ, linearBackwardRiccatiAux A B Q R (fun _ ↦ K) P N d = P := fun d ↦ by
    induction d with | zero => rfl | succ d ih => rw [linearBackwardRiccatiAux, ih, ← hP]
  exact haux (N + 1 - k)

/-- Closed-form series expansion of `forwardRiccati` under a constant gain `K`. -/
theorem forwardRiccati_const_eq_sum {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P₀ : Matrix n n 𝕜) (k : ℕ) :
    forwardRiccati A B Q R (fun _ ↦ K) P₀ k =
      (∑ j ∈ Finset.range k, ((A + B * K)ᵀ) ^ j * (Q + Kᵀ * R * K) * (A + B * K) ^ j) +
        ((A + B * K)ᵀ) ^ k * P₀ * (A + B * K) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    set F := A + B * K; set W := Q + Kᵀ * R * K
    change W + Fᵀ * forwardRiccati A B Q R (fun _ ↦ K) P₀ k * F = _
    rw [ih]
    have hmul :
        Fᵀ * (∑ j ∈ Finset.range k, Fᵀ ^ j * W * F ^ j + Fᵀ ^ k * P₀ * F ^ k) * F =
          (∑ j ∈ Finset.range k, Fᵀ * (Fᵀ ^ j * W * F ^ j) * F) +
            Fᵀ * (Fᵀ ^ k * P₀ * F ^ k) * F := by
      simp only [Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul]
    rw [hmul, Finset.sum_range_succ',
      show ∑ x ∈ Finset.range k, Fᵀ * (Fᵀ ^ x * W * F ^ x) * F =
        ∑ x ∈ Finset.range k, Fᵀ ^ (x + 1) * W * F ^ (x + 1) from
        Finset.sum_congr rfl fun x _ ↦ by
          rw [pow_succ' Fᵀ x, pow_succ F x]; simp only [Matrix.mul_assoc]]
    simp only [pow_zero, Matrix.one_mul, Matrix.mul_one]
    rw [pow_succ' Fᵀ k, pow_succ F k]; simp only [Matrix.mul_assoc, add_assoc, add_left_comm]

/-- Error propagation identity comparing `forwardRiccati` at constant gain `K` with an ARE fixed
point `Pstar`. -/
theorem forwardRiccati_sub_steadyState {n m 𝕜 : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P₀ Pstar : Matrix n n 𝕜) (hP : IsSteadyStateARE A B Q R K Pstar) (k : ℕ) :
    forwardRiccati A B Q R (fun _ ↦ K) P₀ k - Pstar =
      ((A + B * K)ᵀ) ^ k * (P₀ - Pstar) * (A + B * K) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardRiccati_succ]; conv_lhs => rhs; rw [hP]
    rw [riccatiStep_sub_riccatiStep, ih, pow_succ' ((A + B * K)ᵀ) k, pow_succ (A + B * K) k]
    simp only [Matrix.mul_assoc]

/-- Under constant gain `K`, `linearBackwardRiccati` at index `k` coincides with `forwardRiccati`
run for `N + 1 - k` steps from the terminal matrix `P_term`. -/
theorem linearBackwardRiccati_const_eq_forwardRiccati {n m 𝕜 : Type*} [Fintype n] [Fintype m]
    [CommRing 𝕜] (A : Matrix n n 𝕜) (B : Matrix n m 𝕜) (Q : Matrix n n 𝕜) (R : Matrix m m 𝕜)
    (K : Matrix m n 𝕜) (P_term : Matrix n n 𝕜) (N k : ℕ) :
    linearBackwardRiccati A B Q R (fun _ ↦ K) P_term N k =
      forwardRiccati A B Q R (fun _ ↦ K) P_term (N + 1 - k) := by
  have haux : ∀ d : ℕ, linearBackwardRiccatiAux A B Q R (fun _ ↦ K) P_term N d =
      forwardRiccati A B Q R (fun _ ↦ K) P_term d := fun d ↦ by
    induction d with
    | zero => rfl
    | succ d ih => rw [linearBackwardRiccatiAux, forwardRiccati_succ, ih]
  exact haux (N + 1 - k)

private theorem tendsto_mul_transpose_pow_sub_mul_pow_zero {n : Type*} [Fintype n] [DecidableEq n]
    (F D : Matrix n n ℝ)
    (hF : ∀ a b, Filter.Tendsto (fun k : ℕ ↦ (F ^ k) a b) Filter.atTop (nhds 0)) (i j : n) :
    Filter.Tendsto (fun k : ℕ ↦ ((Fᵀ ^ k) * D * (F ^ k)) i j) Filter.atTop (nhds 0) := by
  have htr : ∀ (k : ℕ) (a b : n), (Fᵀ ^ k) a b = (F ^ k) b a := fun k a b ↦ by
    rw [← transpose_pow, transpose_apply]
  simp_rw [show ∀ k : ℕ, ((Fᵀ ^ k) * D * (F ^ k)) i j =
      ∑ a : n, ∑ b : n, (F ^ k) a i * D a b * (F ^ k) b j from fun k ↦ by
    simp only [Matrix.mul_apply, Finset.sum_mul, htr k i]; rw [Finset.sum_comm]]
  rw [show (0 : ℝ) = ∑ _a : n, ∑ _b : n, (0 : ℝ) by simp]
  exact tendsto_finsetSum _ fun a _ ↦ tendsto_finsetSum _ fun b _ ↦ by
    simpa using ((hF a i).mul (tendsto_const_nhds (x := D a b))).mul (hF b j)

/-- Uniqueness of a steady-state ARE solution when closed-loop powers `(A + B * K)^k → 0`. -/
theorem eq_of_isSteadyStateARE_of_tendsto {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} {P₁ P₂ : Matrix n n ℝ}
    (hP₁ : IsSteadyStateARE A B Q R K P₁) (hP₂ : IsSteadyStateARE A B Q R K P₂)
    (hF : ∀ i j, Filter.Tendsto (fun k : ℕ ↦ ((A + B * K) ^ k) i j) Filter.atTop (nhds 0)) :
    P₁ = P₂ := by
  ext i j
  have hdiff : ∀ k : ℕ, (((A + B * K)ᵀ ^ k * (P₁ - P₂) * (A + B * K) ^ k : Matrix n n ℝ)) i j =
      P₁ i j - P₂ i j := fun k ↦ by
    have h := congr_arg (fun M : Matrix n n ℝ ↦ M i j)
      (forwardRiccati_sub_steadyState A B Q R K P₁ P₂ hP₂ k)
    rw [forwardRiccati_const_of_isSteadyStateARE hP₁] at h; exact h.symm
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds
    ((tendsto_mul_transpose_pow_sub_mul_pow_zero (A + B * K) (P₁ - P₂) hF i j).congr hdiff))

/-- Entrywise convergence of `forwardRiccati` under constant gain `K` to the steady-state ARE
solution `Pstar` whenever `(A + B * K)^k → 0`. -/
theorem tendsto_forwardRiccati_of_isSteadyStateARE {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (P₀ : Matrix n n ℝ) {Pstar : Matrix n n ℝ}
    (hP : IsSteadyStateARE A B Q R K Pstar)
    (hF : ∀ i j, Filter.Tendsto (fun k : ℕ ↦ ((A + B * K) ^ k) i j) Filter.atTop (nhds 0))
    (i j : n) :
    Filter.Tendsto (fun k ↦ forwardRiccati A B Q R (fun _ ↦ K) P₀ k i j)
      Filter.atTop (nhds (Pstar i j)) := by
  have h0 : Filter.Tendsto (fun k ↦ forwardRiccati A B Q R (fun _ ↦ K) P₀ k i j - Pstar i j)
      Filter.atTop (nhds 0) :=
    (tendsto_mul_transpose_pow_sub_mul_pow_zero (A + B * K) (P₀ - Pstar) hF i j).congr
      fun k ↦ (congr_arg (fun M : Matrix n n ℝ ↦ M i j)
        (forwardRiccati_sub_steadyState A B Q R K P₀ Pstar hP k)).symm
  simpa using h0.add (tendsto_const_nhds (x := Pstar i j))

/-- Entrywise convergence of `linearBackwardRiccati` (as horizon `N → ∞`) under constant gain `K`
to the same steady-state ARE solution `Pstar` whenever `(A + B * K)^k → 0`. -/
theorem tendsto_linearBackwardRiccati_of_isSteadyStateARE {n m : Type*} [Fintype n] [Fintype m]
    [DecidableEq n] {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {K : Matrix m n ℝ} (P_term : Matrix n n ℝ) {Pstar : Matrix n n ℝ}
    (hP : IsSteadyStateARE A B Q R K Pstar)
    (hF : ∀ i j, Filter.Tendsto (fun k : ℕ ↦ ((A + B * K) ^ k) i j) Filter.atTop (nhds 0))
    (k : ℕ) (i j : n) :
    Filter.Tendsto (fun N ↦ linearBackwardRiccati A B Q R (fun _ ↦ K) P_term N k i j)
      Filter.atTop (nhds (Pstar i j)) := by
  simp_rw [fun N ↦ congr_arg (fun M : Matrix n n ℝ ↦ M i j)
    (linearBackwardRiccati_const_eq_forwardRiccati A B Q R K P_term N k)]
  exact (tendsto_forwardRiccati_of_isSteadyStateARE P_term hP hF i j).comp
    (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b + k, fun N hN ↦ by omega⟩)

end ForwardRiccati

/-! ### 2. Kronecker vectorization of the decentralized gain equations -/

section KroneckerVectorization

/-- Kronecker vectorization identity `vec (A * B * C) = (Cᵀ ⊗ₖ A) *ᵥ vec B` over any non-unital
commutative semiring. -/
theorem vec_mul_mul {R l m n p : Type*} [NonUnitalCommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (B : Matrix m n R) (C : Matrix n p R) :
    (A * B * C).vec = (Cᵀ ⊗ₖ A) *ᵥ B.vec := by rw [kronecker_mulVec_vec, transpose_transpose]

/-- Transpose-right variant of `vec_mul_mul`: `vec (A * B * Cᵀ) = (C ⊗ₖ A) *ᵥ vec B`. -/
theorem vec_mul_mul_transpose {R l m n p : Type*} [NonUnitalCommSemiring R] [Fintype m] [Fintype n]
    (A : Matrix l m R) (B : Matrix m n R) (C : Matrix p n R) :
    (A * B * Cᵀ).vec = (C ⊗ₖ A) *ᵥ B.vec := (kronecker_mulVec_vec A B C).symm

/-- Stacked column vectorization `\bar{x}` of the two decentralized feedback gains `(K₁, K₂)`. -/
@[expose] def gainStack {R m₁ m₂ n₁ n₂ : Type*} (K₁ : Matrix m₁ n₁ R) (K₂ : Matrix m₂ n₂ R) :
    (n₁ × m₁) ⊕ (n₂ × m₂) → R := Sum.elim K₁.vec K₂.vec

/-- Definitional expansion of `gainStack`. -/
theorem gainStack_def {R m₁ m₂ n₁ n₂ : Type*} (K₁ : Matrix m₁ n₁ R) (K₂ : Matrix m₂ n₂ R) :
    gainStack K₁ K₂ = Sum.elim K₁.vec K₂.vec := rfl

/-- Injectivity of `gainStack`. -/
theorem gainStack_inj {R m₁ m₂ n₁ n₂ : Type*} {K₁ K₁' : Matrix m₁ n₁ R}
    {K₂ K₂' : Matrix m₂ n₂ R} : gainStack K₁ K₂ = gainStack K₁' K₂' ↔ K₁ = K₁' ∧ K₂ = K₂' := by
  simp only [gainStack, Sum.elim_eq_iff, vec_inj]

/-- `R`-linear equivalence between gain pairs `Matrix m₁ n₁ R × Matrix m₂ n₂ R` and stacked vectors
`(n₁ × m₁) ⊕ (n₂ × m₂) → R`. -/
@[expose] def gainStackEquiv (R m₁ m₂ n₁ n₂ : Type*) [Semiring R] :
    (Matrix m₁ n₁ R × Matrix m₂ n₂ R) ≃ₗ[R] ((n₁ × m₁) ⊕ (n₂ × m₂) → R) where
  toFun K := gainStack K.1 K.2
  invFun v := (Matrix.of fun i j ↦ v (Sum.inl (j, i)), Matrix.of fun i j ↦ v (Sum.inr (j, i)))
  map_add' _ _ := by ext (ij | ij) <;> rfl
  map_smul' _ _ := by ext (ij | ij) <;> rfl
  left_inv _ := by ext _ _ <;> rfl
  right_inv _ := by ext (ij | ij) <;> rfl

@[simp]
lemma gainStackEquiv_apply {R m₁ m₂ n₁ n₂ : Type*} [Semiring R]
    (K : Matrix m₁ n₁ R × Matrix m₂ n₂ R) :
    gainStackEquiv R m₁ m₂ n₁ n₂ K = gainStack K.1 K.2 := rfl

@[simp]
lemma gainStackEquiv_symm_apply {R m₁ m₂ n₁ n₂ : Type*} [Semiring R]
    (v : (n₁ × m₁) ⊕ (n₂ × m₂) → R) :
    (gainStackEquiv R m₁ m₂ n₁ n₂).symm v =
      (Matrix.of fun i j ↦ v (Sum.inl (j, i)), Matrix.of fun i j ↦ v (Sum.inr (j, i))) := rfl

/-- Block Kronecker coefficient matrix `\bar{A}(k)` for the decentralized gain equations. -/
@[expose] def kroneckerSysMat {R m₁ m₂ n₁ n₂ : Type*} [Mul R]
    (X₁₁ : Matrix n₁ n₁ R) (X₁₂ : Matrix n₁ n₂ R) (X₂₂ : Matrix n₂ n₂ R)
    (Υ₁₁ : Matrix m₁ m₁ R) (Υ₁₂ : Matrix m₁ m₂ R) (Υ₂₂ : Matrix m₂ m₂ R) :
    Matrix ((n₁ × m₁) ⊕ (n₂ × m₂)) ((n₁ × m₁) ⊕ (n₂ × m₂)) R :=
  fromBlocks (X₁₁ᵀ ⊗ₖ Υ₁₁) (X₁₂ ⊗ₖ Υ₁₂) (X₁₂ᵀ ⊗ₖ Υ₁₂ᵀ) (X₂₂ ⊗ₖ Υ₂₂)

/-- Definitional expansion of `kroneckerSysMat`. -/
theorem kroneckerSysMat_def {R m₁ m₂ n₁ n₂ : Type*} [Mul R]
    (X₁₁ : Matrix n₁ n₁ R) (X₁₂ : Matrix n₁ n₂ R) (X₂₂ : Matrix n₂ n₂ R)
    (Υ₁₁ : Matrix m₁ m₁ R) (Υ₁₂ : Matrix m₁ m₂ R) (Υ₂₂ : Matrix m₂ m₂ R) :
    kroneckerSysMat X₁₁ X₁₂ X₂₂ Υ₁₁ Υ₁₂ Υ₂₂ =
      fromBlocks (X₁₁ᵀ ⊗ₖ Υ₁₁) (X₁₂ ⊗ₖ Υ₁₂) (X₁₂ᵀ ⊗ₖ Υ₁₂ᵀ) (X₂₂ ⊗ₖ Υ₂₂) := rfl

/-- Right-hand side vector `\bar{b}(k)` for the Kronecker-vectorized system
`\bar{A}(k) \bar{x}(k) = \bar{b}(k)`. -/
@[expose] def kroneckerSysRhs {R m₁ m₂ n₁ n₂ : Type*} [CommRing R] [Fintype n₁] [Fintype n₂]
    (X₁₁ : Matrix n₁ n₁ R) (X₁₂ : Matrix n₁ n₂ R) (X₂₂ : Matrix n₂ n₂ R)
    (M₁₁ : Matrix m₁ n₁ R) (M₁₂ : Matrix m₁ n₂ R)
    (M₂₁ : Matrix m₂ n₁ R) (M₂₂ : Matrix m₂ n₂ R) : (n₁ × m₁) ⊕ (n₂ × m₂) → R :=
  -Sum.elim (M₁₁ * X₁₁ + M₁₂ * X₁₂ᵀ).vec (M₂₂ * X₂₂ + M₂₁ * X₁₂).vec

/-- Definitional expansion of `kroneckerSysRhs`. -/
theorem kroneckerSysRhs_def {R m₁ m₂ n₁ n₂ : Type*} [CommRing R] [Fintype n₁] [Fintype n₂]
    (X₁₁ : Matrix n₁ n₁ R) (X₁₂ : Matrix n₁ n₂ R) (X₂₂ : Matrix n₂ n₂ R)
    (M₁₁ : Matrix m₁ n₁ R) (M₁₂ : Matrix m₁ n₂ R)
    (M₂₁ : Matrix m₂ n₁ R) (M₂₂ : Matrix m₂ n₂ R) :
    kroneckerSysRhs X₁₁ X₁₂ X₂₂ M₁₁ M₁₂ M₂₁ M₂₂ =
      -Sum.elim (M₁₁ * X₁₁ + M₁₂ * X₁₂ᵀ).vec (M₂₂ * X₂₂ + M₂₁ * X₁₂).vec := rfl

/-- Block-matrix wrapper for `kroneckerSysMat`. -/
@[expose] def kroneckerSysMatOfBlocks {R m₁ m₂ n₁ n₂ : Type*} [Mul R]
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R) (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) :
    Matrix ((n₁ × m₁) ⊕ (n₂ × m₂)) ((n₁ × m₁) ⊕ (n₂ × m₂)) R :=
  kroneckerSysMat X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₂ Υ.toBlocks₁₁ Υ.toBlocks₁₂ Υ.toBlocks₂₂

/-- Definitional expansion of `kroneckerSysMatOfBlocks`. -/
theorem kroneckerSysMatOfBlocks_def {R m₁ m₂ n₁ n₂ : Type*} [Mul R]
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R) (Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R) :
    kroneckerSysMatOfBlocks X Υ =
      kroneckerSysMat X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₂
        Υ.toBlocks₁₁ Υ.toBlocks₁₂ Υ.toBlocks₂₂ := rfl

/-- Block-matrix wrapper for `kroneckerSysRhs`. -/
@[expose] def kroneckerSysRhsOfBlocks {R m₁ m₂ n₁ n₂ : Type*} [CommRing R] [Fintype n₁] [Fintype n₂]
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) :
    (n₁ × m₁) ⊕ (n₂ × m₂) → R :=
  kroneckerSysRhs X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₂
    M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂

/-- Definitional expansion of `kroneckerSysRhsOfBlocks`. -/
theorem kroneckerSysRhsOfBlocks_def {R m₁ m₂ n₁ n₂ : Type*} [CommRing R] [Fintype n₁] [Fintype n₂]
    (X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R) (M : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R) :
    kroneckerSysRhsOfBlocks X M =
      kroneckerSysRhs X.toBlocks₁₁ X.toBlocks₁₂ X.toBlocks₂₂
        M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ := rfl

/-- Action of `kroneckerSysMat` on `gainStack K₁ K₂` under `X₂₂.IsSymm`. -/
theorem kroneckerSysMat_mulVec_gainStack {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (X₁₁ : Matrix n₁ n₁ R) (X₁₂ : Matrix n₁ n₂ R) {X₂₂ : Matrix n₂ n₂ R} (hX₂₂ : X₂₂.IsSymm)
    (Υ₁₁ : Matrix m₁ m₁ R) (Υ₁₂ : Matrix m₁ m₂ R) (Υ₂₂ : Matrix m₂ m₂ R)
    (K₁ : Matrix m₁ n₁ R) (K₂ : Matrix m₂ n₂ R) :
    kroneckerSysMat X₁₁ X₁₂ X₂₂ Υ₁₁ Υ₁₂ Υ₂₂ *ᵥ gainStack K₁ K₂ =
      Sum.elim (Υ₁₁ * K₁ * X₁₁ + Υ₁₂ * K₂ * X₁₂ᵀ).vec
        (Υ₁₂ᵀ * K₁ * X₁₂ + Υ₂₂ * K₂ * X₂₂).vec := by
  rw [kroneckerSysMat, gainStack, fromBlocks_mulVec]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  congr 1
  · rw [← vec_mul_mul Υ₁₁ K₁ X₁₁, ← vec_mul_mul_transpose Υ₁₂ K₂ X₁₂, vec_add]
  · rw [← vec_mul_mul Υ₁₂ᵀ K₁ X₁₂, ← hX₂₂.eq, ← vec_mul_mul Υ₂₂ K₂ X₂₂, hX₂₂.eq, vec_add]

/-- Equivalence between the Kronecker-vectorized linear system
`kroneckerSysMat ... *ᵥ gainStack K₁ K₂ = kroneckerSysRhs ...` and the decentralized matrix
optimality equations whenever `X₂₂.IsSymm`. -/
theorem kroneckerSysMat_mulVec_eq_rhs_iff {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (X₁₁ : Matrix n₁ n₁ R) (X₁₂ : Matrix n₁ n₂ R) {X₂₂ : Matrix n₂ n₂ R} (hX₂₂ : X₂₂.IsSymm)
    (Υ₁₁ : Matrix m₁ m₁ R) (Υ₁₂ : Matrix m₁ m₂ R) (Υ₂₂ : Matrix m₂ m₂ R)
    (M₁₁ : Matrix m₁ n₁ R) (M₁₂ : Matrix m₁ n₂ R)
    (M₂₁ : Matrix m₂ n₁ R) (M₂₂ : Matrix m₂ n₂ R)
    (K₁ : Matrix m₁ n₁ R) (K₂ : Matrix m₂ n₂ R) :
    kroneckerSysMat X₁₁ X₁₂ X₂₂ Υ₁₁ Υ₁₂ Υ₂₂ *ᵥ gainStack K₁ K₂ =
        kroneckerSysRhs X₁₁ X₁₂ X₂₂ M₁₁ M₁₂ M₂₁ M₂₂ ↔
      Υ₁₁ * K₁ * X₁₁ + M₁₁ * X₁₁ + Υ₁₂ * K₂ * X₁₂ᵀ + M₁₂ * X₁₂ᵀ = 0 ∧
        Υ₂₂ * K₂ * X₂₂ + M₂₂ * X₂₂ + Υ₁₂ᵀ * K₁ * X₁₂ + M₂₁ * X₁₂ = 0 := by
  rw [kroneckerSysMat_mulVec_gainStack X₁₁ X₁₂ hX₂₂ Υ₁₁ Υ₁₂ Υ₂₂ K₁ K₂, kroneckerSysRhs]
  have hneg : ∀ (u₁ b₁ : n₁ × m₁ → R) (u₂ b₂ : n₂ × m₂ → R),
      Sum.elim u₁ u₂ = -Sum.elim b₁ b₂ ↔ u₁ + b₁ = 0 ∧ u₂ + b₂ = 0 := fun u₁ b₁ u₂ b₂ ↦ by
    rw [eq_neg_iff_add_eq_zero,
      show Sum.elim u₁ u₂ + Sum.elim b₁ b₂ = Sum.elim (u₁ + b₁) (u₂ + b₂) by ext (x | x) <;> rfl,
      show (0 : (n₁ × m₁) ⊕ (n₂ × m₂) → R) =
        Sum.elim (0 : n₁ × m₁ → R) (0 : n₂ × m₂ → R) by ext (x | x) <;> rfl,
      Sum.elim_eq_iff]
  rw [hneg, ← vec_add, ← vec_add, ← vec_zero (m := m₁) (n := n₁),
    ← vec_zero (m := m₂) (n := n₂), vec_inj, vec_inj]
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨by rw [← h₁]; abel, by rw [← h₂]; abel⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨by rw [← h₁]; abel, by rw [← h₂]; abel⟩⟩

/-- Symmetry of `kroneckerSysMatOfBlocks X Υ` when `X` and `Υ` are symmetric. -/
theorem kroneckerSysMatOfBlocks_isSymm {R m₁ m₂ n₁ n₂ : Type*} [CommRing R]
    {X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R} {Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R}
    (hX : X.IsSymm) (hΥ : Υ.IsSymm) : (kroneckerSysMatOfBlocks X Υ).IsSymm := by
  have hX₁₁ : X.toBlocks₁₁ᵀ = X.toBlocks₁₁ := by ext i j; exact (hX.apply (.inl j) (.inl i)).symm
  have hX₂₂ : X.toBlocks₂₂ᵀ = X.toBlocks₂₂ := by ext i j; exact (hX.apply (.inr j) (.inr i)).symm
  have hΥ₁₁ : Υ.toBlocks₁₁ᵀ = Υ.toBlocks₁₁ := by ext i j; exact (hΥ.apply (.inl j) (.inl i)).symm
  have hΥ₂₂ : Υ.toBlocks₂₂ᵀ = Υ.toBlocks₂₂ := by ext i j; exact (hΥ.apply (.inr j) (.inr i)).symm
  rw [kroneckerSysMatOfBlocks, kroneckerSysMat, IsSymm, fromBlocks_transpose]
  simp only [← kroneckerMap_transpose, transpose_transpose, hX₁₁, hX₂₂, hΥ₁₁, hΥ₂₂]

/-- Trace quadratic-form representation of `kroneckerSysMatOfBlocks X Υ`: for symmetric `X` and
`Υ` and block-diagonal `K = fromBlocks K₁ 0 0 K₂`,
`gainStack K₁ K₂ ⬝ᵥ (kroneckerSysMatOfBlocks X Υ) *ᵥ gainStack K₁ K₂ = (Kᵀ * Υ * K * X).trace`. -/
theorem gainStack_dotProduct_kroneckerSysMatOfBlocks_mulVec {R m₁ m₂ n₁ n₂ : Type*}
    [CommRing R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    {X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) R} (hX : X.IsSymm)
    {Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R} (hΥ : Υ.IsSymm)
    (K₁ : Matrix m₁ n₁ R) (K₂ : Matrix m₂ n₂ R) :
    gainStack K₁ K₂ ⬝ᵥ kroneckerSysMatOfBlocks X Υ *ᵥ gainStack K₁ K₂ =
      ((fromBlocks K₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) K₂)ᵀ * Υ *
        fromBlocks K₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) K₂ * X).trace := by
  have hX₂₂ : X.toBlocks₂₂.IsSymm := by ext i j; exact (hX.apply (.inr j) (.inr i)).symm
  have hX₁₂ : X.toBlocks₁₂ᵀ = X.toBlocks₂₁ := by ext i j; exact (hX.apply (.inl j) (.inr i)).symm
  have hΥ₁₂ : Υ.toBlocks₁₂ᵀ = Υ.toBlocks₂₁ := by ext i j; exact (hΥ.apply (.inl j) (.inr i)).symm
  have htrace_fb : ∀ (A : Matrix n₁ n₁ R) (B : Matrix n₁ n₂ R)
      (C : Matrix n₂ n₁ R) (D : Matrix n₂ n₂ R), (fromBlocks A B C D).trace = A.trace + D.trace :=
    fun A B C D ↦ by simp [Matrix.trace, Matrix.diag, Fintype.sum_sum_type]
  rw [kroneckerSysMatOfBlocks, kroneckerSysMat_mulVec_gainStack _ _ hX₂₂, gainStack,
    dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, vec_dotProduct_vec]
  conv_rhs =>
    rw [← fromBlocks_toBlocks Υ, ← fromBlocks_toBlocks X, fromBlocks_transpose,
      transpose_zero, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply, htrace_fb]
  simp only [transpose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, hX₁₂, hΥ₁₂,
    Matrix.mul_add, Matrix.mul_assoc]

/-- `kroneckerSysMatOfBlocks X Υ` is positive semidefinite over `ℝ` whenever `X` and `Υ` are
positive semidefinite. -/
theorem kroneckerSysMatOfBlocks_posSemidef {m₁ m₂ n₁ n₂ : Type*}
    [Finite m₁] [Finite m₂] [Finite n₁] [Finite n₂]
    {X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    (hX : X.PosSemidef) (hΥ : Υ.PosSemidef) :
    (kroneckerSysMatOfBlocks X Υ).PosSemidef := by
  classical
  have := Fintype.ofFinite m₁; have := Fintype.ofFinite m₂
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun w ↦ ?_
  · rw [isHermitian_iff_isSymm]
    exact kroneckerSysMatOfBlocks_isSymm hX.isHermitian.isSymm hΥ.isHermitian.isSymm
  · obtain ⟨K, rfl⟩ := (gainStackEquiv ℝ m₁ m₂ n₁ n₂).surjective w
    change 0 ≤ gainStack K.1 K.2 ⬝ᵥ kroneckerSysMatOfBlocks X Υ *ᵥ gainStack K.1 K.2
    rw [gainStack_dotProduct_kroneckerSysMatOfBlocks_mulVec hX.isHermitian.isSymm
      hΥ.isHermitian.isSymm]
    let Kblk : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ := fromBlocks K.1 0 0 K.2
    let U : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ := (hX.isHermitian.eigenvectorUnitary : _)
    let d : n₁ ⊕ n₂ → ℝ := hX.isHermitian.eigenvalues
    have hspec : X = U * diagonal d * Uᴴ := by
      simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
        hX.isHermitian.spectral_theorem
    have hMpsd : ((Kblk * U)ᴴ * Υ * (Kblk * U)).PosSemidef :=
      hΥ.conjTranspose_mul_mul_same (Kblk * U)
    rw [hspec, ← Matrix.mul_assoc (Kblkᵀ * Υ * Kblk), ← Matrix.mul_assoc,
      trace_mul_cycle (Kblkᵀ * Υ * Kblk * U) (diagonal d) Uᴴ, ← Matrix.mul_assoc,
      show Uᴴ * (Kblkᵀ * Υ * Kblk) * U * diagonal d =
        ((Kblk * U)ᴴ * Υ * (Kblk * U)) * diagonal d by
        simp only [conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc]]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg hMpsd.diag_nonneg (hX.eigenvalues_nonneg i)

/-- Quadratic form of `kroneckerSysMatOfBlocks (vecMulVec x x) Υ` for rank-one `X = x xᵀ` and
symmetric `Υ`. -/
theorem gainStack_dotProduct_kroneckerSysMatOfBlocks_vecMulVec {R m₁ m₂ n₁ n₂ : Type*}
    [CommRing R] [Fintype m₁] [Fintype m₂] [Fintype n₁] [Fintype n₂]
    (x : n₁ ⊕ n₂ → R) {Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) R} (hΥ : Υ.IsSymm)
    (K₁ : Matrix m₁ n₁ R) (K₂ : Matrix m₂ n₂ R) :
    gainStack K₁ K₂ ⬝ᵥ
        kroneckerSysMatOfBlocks (vecMulVec x x) Υ *ᵥ gainStack K₁ K₂ =
      (fromBlocks K₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) K₂ *ᵥ x) ⬝ᵥ
        Υ *ᵥ (fromBlocks K₁ (0 : Matrix m₁ n₂ R) (0 : Matrix m₂ n₁ R) K₂ *ᵥ x) := by
  have hX : (vecMulVec x x).IsSymm := by ext i j; simp [vecMulVec_apply, mul_comm]
  rw [gainStack_dotProduct_kroneckerSysMatOfBlocks_mulVec hX hΥ]
  set Kblk : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) R := fromBlocks K₁ 0 0 K₂
  have hquad : (Kblkᵀ * Υ * Kblk * vecMulVec x x).trace = x ⬝ᵥ (Kblkᵀ * Υ * Kblk) *ᵥ x := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_transpose, mulVec_mulVec]

/-- `kroneckerSysMatOfBlocks X Υ` is positive definite over `ℝ` whenever both `X` and `Υ` are
positive definite. -/
theorem kroneckerSysMatOfBlocks_posDef {m₁ m₂ n₁ n₂ : Type*}
    [Finite m₁] [Finite m₂] [Finite n₁] [Finite n₂]
    {X : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ} {Υ : Matrix (m₁ ⊕ m₂) (m₁ ⊕ m₂) ℝ}
    (hX : X.PosDef) (hΥ : Υ.PosDef) : (kroneckerSysMatOfBlocks X Υ).PosDef := by
  classical
  have := Fintype.ofFinite m₁; have := Fintype.ofFinite m₂
  have := Fintype.ofFinite n₁; have := Fintype.ofFinite n₂
  rw [Matrix.PosSemidef.posDef_iff_mulVec_injective
    (kroneckerSysMatOfBlocks_posSemidef hX.posSemidef hΥ.posSemidef)]
  suffices hker : ∀ w : (n₁ × m₁) ⊕ (n₂ × m₂) → ℝ,
      kroneckerSysMatOfBlocks X Υ *ᵥ w = 0 → w = 0 from
    fun w₁ w₂ hw ↦ sub_eq_zero.mp (hker (w₁ - w₂) (by rw [mulVec_sub, hw, sub_self]))
  intro w hw
  have hdot : w ⬝ᵥ kroneckerSysMatOfBlocks X Υ *ᵥ w = 0 := by simp [hw]
  obtain ⟨K, rfl⟩ := (gainStackEquiv ℝ m₁ m₂ n₁ n₂).surjective w
  change gainStack K.1 K.2 ⬝ᵥ kroneckerSysMatOfBlocks X Υ *ᵥ gainStack K.1 K.2 = 0 at hdot
  rw [gainStack_dotProduct_kroneckerSysMatOfBlocks_mulVec hX.isHermitian.isSymm
    hΥ.isHermitian.isSymm] at hdot
  let Kblk : Matrix (m₁ ⊕ m₂) (n₁ ⊕ n₂) ℝ := fromBlocks K.1 0 0 K.2
  let U : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ := (hX.isHermitian.eigenvectorUnitary : _)
  let d : n₁ ⊕ n₂ → ℝ := hX.isHermitian.eigenvalues
  have hspec : X = U * diagonal d * Uᴴ := by
    simpa [U, d, Unitary.conjStarAlgAut_apply, Function.comp_def, star_eq_conjTranspose] using
      hX.isHermitian.spectral_theorem
  let M : Matrix (n₁ ⊕ n₂) (n₁ ⊕ n₂) ℝ := (Kblk * U)ᴴ * Υ * (Kblk * U)
  have hMpsd : M.PosSemidef := hΥ.posSemidef.conjTranspose_mul_mul_same (Kblk * U)
  have htrace : (M * diagonal d).trace = 0 := by
    rw [← hdot, hspec, ← Matrix.mul_assoc (Kblkᵀ * Υ * Kblk), ← Matrix.mul_assoc,
      trace_mul_cycle (Kblkᵀ * Υ * Kblk * U) (diagonal d) Uᴴ, ← Matrix.mul_assoc]
    congr 1; simp only [M, conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc]
  have hdiag : ∀ i, M i i = 0 := by
    have hsum : ∑ i : n₁ ⊕ n₂, M i i * d i = 0 := by
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_diagonal] using htrace
    have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      mul_nonneg hMpsd.diag_nonneg (hX.eigenvalues_pos i).le).mp hsum
    exact fun i ↦ (mul_eq_zero.mp (heach i (Finset.mem_univ i))).resolve_right
      (hX.eigenvalues_pos i).ne'
  have hM0 : M = 0 := by rw [← hMpsd.trace_eq_zero_iff]; simp [Matrix.trace, Matrix.diag, hdiag]
  have hKU0 : Kblk * U = 0 := by
    ext i j
    have hj : (Kblk * U) *ᵥ Pi.single j 1 = 0 := by
      by_contra hne
      have hpos : 0 < ((Kblk * U) *ᵥ Pi.single j 1) ⬝ᵥ Υ *ᵥ ((Kblk * U) *ᵥ Pi.single j 1) :=
        hΥ.dotProduct_mulVec_pos hne
      have heq : ((Kblk * U) *ᵥ Pi.single j 1) ⬝ᵥ Υ *ᵥ ((Kblk * U) *ᵥ Pi.single j 1) =
          Pi.single j (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 := by
        calc ((Kblk * U) *ᵥ Pi.single j 1) ⬝ᵥ Υ *ᵥ ((Kblk * U) *ᵥ Pi.single j 1)
            = (Pi.single j (1 : ℝ) ᵥ* (Kblk * U)ᵀ) ⬝ᵥ (Υ *ᵥ ((Kblk * U) *ᵥ Pi.single j 1)) := by
              rw [← mulVec_transpose, transpose_transpose]
          _ = Pi.single j (1 : ℝ) ⬝ᵥ ((Kblk * U)ᵀ *ᵥ (Υ *ᵥ ((Kblk * U) *ᵥ Pi.single j 1))) :=
              (dotProduct_mulVec _ _ _).symm
          _ = Pi.single j (1 : ℝ) ⬝ᵥ M *ᵥ Pi.single j 1 := by
              simp only [M, conjTranspose_eq_transpose_of_trivial, mulVec_mulVec, Matrix.mul_assoc]
      rw [heq, hM0] at hpos; simp at hpos
    simpa [mulVec_single_one] using congr_fun hj i
  have hUU : U * Uᴴ = 1 := by
    simpa [U, star_eq_conjTranspose] using
      Unitary.coe_mul_star_self hX.isHermitian.eigenvectorUnitary
  have hKblk0 : Kblk = 0 := by
    rw [← Matrix.mul_one Kblk, ← hUU, ← Matrix.mul_assoc, hKU0, Matrix.zero_mul]
  have hK1 : K.1 = 0 := by
    ext i j; simpa [Kblk] using congr_fun (congr_fun hKblk0 (.inl i)) (.inl j)
  have hK2 : K.2 = 0 := by
    ext i j; simpa [Kblk] using congr_fun (congr_fun hKblk0 (.inr i)) (.inr j)
  change gainStack K.1 K.2 = 0; rw [hK1, hK2, gainStack]; ext (x | x) <;> rfl

end KroneckerVectorization

end Papers.arxiv_2409_04144
