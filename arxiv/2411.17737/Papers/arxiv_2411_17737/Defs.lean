module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia yaning, Shengyong Pan, "The Smith
   normal form of the Q-walk matrix of the Dynkin graph $A_n$", arXiv:2411.17737,
   https://arxiv.org/abs/2411.17737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Definitions for the $Q$-Walk Matrix of the Dynkin Graph $A_n$

Core definitions and foundational APIs for the formalization of Yaning Jia and Shengyong Pan,
*The Smith normal form of the $Q$-walk matrix of the Dynkin graph $A_n$* (`arXiv:2411.17737`).

## Main declarations

- **Walk matrices (`Section 1`)**: `walkMatrix`, `walkMatrixOn`, `adjWalkMatrix`, `qWalkMatrix`,
  `qWalkMatrixOn`, together with `_def` and `@[simp]` `_apply` lemmas.
- **Leading submatrices and block zero-padding (`Section 2`)**: `halfCeil` (`⌈n / 2⌉`),
  `leadingSubmatrix`, `leadingQWalkMatrix`, `leadingDegMatrix`, `blockPadZero`.
- **Equitable partitions and divisor matrices (`Section 2`)**: `evenPartition` (`Π₁`),
  `oddPartition` (`Π₂`), `charMatrix1` (`C₁`), `charMatrix2` (`C₂`), `divisorMatrix1` (`B₁`),
  `divisorMatrix2` (`B₂`).
- **Smith normal form targets and determinant divisors (`Section 1`)**: `snfDiagOneTwos`,
  `detDivisor`, `invariantFactor`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17737

open SimpleGraph Matrix

/-! ### 1. Walk Matrices -/

section WalkMatrices

/-- The *walk matrix* `W(M) = [eₙ, M eₙ, ..., M^(n-1) eₙ]` of a square `n × n` matrix `M` over
`R`, whose `j`-th column (`0 ≤ j < n`) is `M ^ j *ᵥ 1`. -/
def walkMatrix {n : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ ((M ^ (j : ℕ)) *ᵥ (1 : Fin n → R)) i

/-- Definitional expansion of `walkMatrix`. -/
theorem walkMatrix_def {n : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R) :
    walkMatrix M = Matrix.of fun (i j : Fin n) ↦ ((M ^ (j : ℕ)) *ᵥ (1 : Fin n → R)) i := rfl

/-- Entry `(i, j)` of `walkMatrix M` is `((M ^ (j : ℕ)) *ᵥ 1) i`. -/
@[simp, grind =]
theorem walkMatrix_apply {n : ℕ} {R : Type*} [Semiring R] (M : Matrix (Fin n) (Fin n) R)
    (i j : Fin n) :
    walkMatrix M i j = ((M ^ (j : ℕ)) *ᵥ (1 : Fin n → R)) i := rfl

private lemma matrix_map_pow {n : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (M ^ k).map φ = (M.map φ) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp only [pow_zero, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.map_mul, ih]

/-- Mapping a ring homomorphism across `walkMatrix M` commutes with taking the walk matrix. -/
theorem walkMatrix_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (M : Matrix (Fin n) (Fin n) R) :
    (walkMatrix M).map φ = walkMatrix (M.map φ) := by
  ext i j
  simp only [Matrix.map_apply, walkMatrix_apply, Matrix.mulVec, dotProduct, Pi.one_apply, mul_one,
    map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h := congrFun (congrFun (matrix_map_pow φ M (j : ℕ)) i) l
  simpa [Matrix.map_apply] using h

/-- Walk matrix `W(M)` for an arbitrary finite vertex type `V`. -/
def walkMatrixOn {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R]
    (M : Matrix V V R) : Matrix V (Fin (Fintype.card V)) R :=
  Matrix.of fun v j ↦ ((M ^ (j : ℕ)) *ᵥ (1 : V → R)) v

/-- Definitional expansion of `walkMatrixOn`. -/
theorem walkMatrixOn_def {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R]
    (M : Matrix V V R) :
    walkMatrixOn M = Matrix.of fun (v : V) (j : Fin (Fintype.card V)) ↦
      ((M ^ (j : ℕ)) *ᵥ (1 : V → R)) v := rfl

/-- Entry `(v, j)` of `walkMatrixOn M` is `((M ^ (j : ℕ)) *ᵥ 1) v`. -/
@[simp, grind =]
theorem walkMatrixOn_apply {V : Type*} [Fintype V] [DecidableEq V] {R : Type*} [Semiring R]
    (M : Matrix V V R) (v : V) (j : Fin (Fintype.card V)) :
    walkMatrixOn M v j = ((M ^ (j : ℕ)) *ᵥ (1 : V → R)) v := rfl

/-- The *adjacency walk matrix* `W_A(G) = W(A(G))` of a simple graph `G` on `Fin n`. -/
def adjWalkMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  walkMatrix (G.adjMatrix R)

/-- Definitional expansion of `adjWalkMatrix`. -/
theorem adjWalkMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] :
    adjWalkMatrix G R = walkMatrix (G.adjMatrix R) := rfl

/-- The *$Q$-walk matrix* `W_Q(G) = W(Q(G))` of a simple graph `G` on `Fin n`, where
`Q(G) = G.signlessLapMatrix R`. -/
def qWalkMatrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] : Matrix (Fin n) (Fin n) R :=
  walkMatrix (G.signlessLapMatrix R)

/-- Definitional expansion of `qWalkMatrix`. -/
theorem qWalkMatrix_def {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] :
    qWalkMatrix G R = walkMatrix (G.signlessLapMatrix R) := rfl

/-- Entry `(i, j)` of `qWalkMatrix G R`. -/
@[simp, grind =]
theorem qWalkMatrix_apply {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (R : Type*) [Semiring R] (i j : Fin n) :
    qWalkMatrix G R i j = (((G.signlessLapMatrix R) ^ (j : ℕ)) *ᵥ (1 : Fin n → R)) i := rfl

/-- Mapping a ring homomorphism across `qWalkMatrix G R` yields `qWalkMatrix G S`. -/
theorem qWalkMatrix_map {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    (qWalkMatrix G R).map φ = qWalkMatrix G S := by
  rw [qWalkMatrix_def, qWalkMatrix_def, walkMatrix_map]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- The $Q$-walk matrix `W_Q(G)` of a simple graph `G` on a general finite vertex type `V`. -/
def qWalkMatrixOn {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] : Matrix V (Fin (Fintype.card V)) R :=
  walkMatrixOn (G.signlessLapMatrix R)

/-- Definitional expansion of `qWalkMatrixOn`. -/
theorem qWalkMatrixOn_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] :
    qWalkMatrixOn G R = walkMatrixOn (G.signlessLapMatrix R) := rfl

/-- Entry `(v, j)` of `qWalkMatrixOn G R`. -/
@[simp, grind =]
theorem qWalkMatrixOn_apply {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Semiring R] (v : V) (j : Fin (Fintype.card V)) :
    qWalkMatrixOn G R v j = (((G.signlessLapMatrix R) ^ (j : ℕ)) *ᵥ (1 : V → R)) v := rfl

end WalkMatrices

/-! ### 2. Leading Submatrices and Block Zero-Padding -/

section SubmatricesAndBlocks

/-- Ceiling half `⌈n / 2⌉ = (n + 1) / 2` for `n : ℕ`. -/
def halfCeil (n : ℕ) : ℕ := (n + 1) / 2

/-- Definitional expansion of `halfCeil`. -/
theorem halfCeil_def (n : ℕ) : halfCeil n = (n + 1) / 2 := rfl

@[simp]
theorem halfCeil_zero : halfCeil 0 = 0 := rfl

@[simp]
theorem halfCeil_one : halfCeil 1 = 1 := rfl

@[simp]
theorem halfCeil_two_mul (r : ℕ) : halfCeil (2 * r) = r := by
  simp only [halfCeil_def]
  omega

@[simp]
theorem halfCeil_two_mul_sub_one {r : ℕ} (hr : 1 ≤ r) : halfCeil (2 * r - 1) = r := by
  simp only [halfCeil_def]
  omega

theorem halfCeil_le (n : ℕ) : halfCeil n ≤ n := by
  simp only [halfCeil_def]
  omega

theorem halfCeil_pos {n : ℕ} (hn : 1 ≤ n) : 0 < halfCeil n := by
  simp only [halfCeil_def]
  omega

theorem two_mul_halfCeil_ge (n : ℕ) : n ≤ 2 * halfCeil n := by
  simp only [halfCeil_def]
  omega

/-- The leading `k × k` principal submatrix of an `n × n` matrix (`k ≤ n`). -/
def leadingSubmatrix {n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ n) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin k) (Fin k) R :=
  M.submatrix (Fin.castLE hk) (Fin.castLE hk)

/-- Definitional expansion of `leadingSubmatrix`. -/
theorem leadingSubmatrix_def {n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) R) :
    leadingSubmatrix k hk M = M.submatrix (Fin.castLE hk) (Fin.castLE hk) := rfl

@[simp, grind =]
theorem leadingSubmatrix_apply {n : ℕ} {R : Type*} (k : ℕ) (hk : k ≤ n)
    (M : Matrix (Fin n) (Fin n) R) (i j : Fin k) :
    leadingSubmatrix k hk M i j = M (Fin.castLE hk i) (Fin.castLE hk j) := rfl

/-- The leading `r × r` submatrix `overline{W_Q(A_n)}` (`r = halfCeil n`). -/
def leadingQWalkMatrix (n : ℕ) (R : Type*) [Semiring R] :
    Matrix (Fin (halfCeil n)) (Fin (halfCeil n)) R :=
  leadingSubmatrix (halfCeil n) (halfCeil_le n) (qWalkMatrix (pathGraph n) R)

/-- Definitional expansion of `leadingQWalkMatrix`. -/
theorem leadingQWalkMatrix_def (n : ℕ) (R : Type*) [Semiring R] :
    leadingQWalkMatrix n R =
      leadingSubmatrix (halfCeil n) (halfCeil_le n) (qWalkMatrix (pathGraph n) R) := rfl

@[simp, grind =]
theorem leadingQWalkMatrix_apply (n : ℕ) (R : Type*) [Semiring R] (i j : Fin (halfCeil n)) :
    leadingQWalkMatrix n R i j =
      qWalkMatrix (pathGraph n) R (Fin.castLE (halfCeil_le n) i) (Fin.castLE (halfCeil_le n) j) :=
  rfl

/-- Mapping a ring homomorphism across `leadingQWalkMatrix n R` yields `leadingQWalkMatrix n S`. -/
theorem leadingQWalkMatrix_map (n : ℕ) {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    (leadingQWalkMatrix n R).map φ = leadingQWalkMatrix n S := by
  ext i j
  simp only [leadingQWalkMatrix_def, leadingSubmatrix_apply, Matrix.map_apply]
  have h := congrFun (congrFun (qWalkMatrix_map (pathGraph n) φ) (Fin.castLE (halfCeil_le n) i))
    (Fin.castLE (halfCeil_le n) j)
  simpa [Matrix.map_apply] using h

/-- The leading `r × r` degree matrix `overline{D(A_n)}` (`r = halfCeil n`). -/
def leadingDegMatrix (n : ℕ) (R : Type*) [AddMonoidWithOne R] :
    Matrix (Fin (halfCeil n)) (Fin (halfCeil n)) R :=
  leadingSubmatrix (halfCeil n) (halfCeil_le n) ((pathGraph n).degMatrix R)

/-- Definitional expansion of `leadingDegMatrix`. -/
theorem leadingDegMatrix_def (n : ℕ) (R : Type*) [AddMonoidWithOne R] :
    leadingDegMatrix n R =
      leadingSubmatrix (halfCeil n) (halfCeil_le n) ((pathGraph n).degMatrix R) := rfl

@[simp, grind =]
theorem leadingDegMatrix_apply (n : ℕ) (R : Type*) [AddMonoidWithOne R]
    (i j : Fin (halfCeil n)) :
    leadingDegMatrix n R i j =
      (pathGraph n).degMatrix R (Fin.castLE (halfCeil_le n) i) (Fin.castLE (halfCeil_le n) j) :=
  rfl

/-- Block direct sum `M ⊕ O_m` padding an `r × r` matrix `M` with an `m × m` zero block in the
bottom-right corner of an `(r + m) × (r + m)` matrix. -/
def blockPadZero {r : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin r) (Fin r) R) (m : ℕ) :
    Matrix (Fin (r + m)) (Fin (r + m)) R :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) < r ∧ (j : ℕ) < r then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

/-- Definitional expansion of `blockPadZero`. -/
theorem blockPadZero_def {r : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin r) (Fin r) R) (m : ℕ) :
    blockPadZero M m =
      Matrix.of fun (i j : Fin (r + m)) ↦
        if h : (i : ℕ) < r ∧ (j : ℕ) < r then M ⟨i, h.1⟩ ⟨j, h.2⟩ else 0 := rfl

@[simp]
theorem blockPadZero_apply_lt {r : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin r) (Fin r) R)
    (m : ℕ) (i j : Fin r) :
    blockPadZero M m (Fin.castAdd m i) (Fin.castAdd m j) = M i j := by
  simp [blockPadZero_def, i.isLt, j.isLt]

@[simp]
theorem blockPadZero_apply_ge_left {r : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin r) (Fin r) R)
    (m : ℕ) {i j : Fin (r + m)} (hi : r ≤ (i : ℕ)) :
    blockPadZero M m i j = 0 := by
  simp [blockPadZero_def, Nat.not_lt.mpr hi]

@[simp]
theorem blockPadZero_apply_ge_right {r : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin r) (Fin r) R)
    (m : ℕ) {i j : Fin (r + m)} (hj : r ≤ (j : ℕ)) :
    blockPadZero M m i j = 0 := by
  simp [blockPadZero_def, Nat.not_lt.mpr hj]

end SubmatricesAndBlocks

/-! ### 3. Equitable Partitions, Characteristic Matrices, and Divisor Matrices -/

section EquitablePartitions

/-- Equitable partition `Π₁` of `A_{2r}` into `r` cells `{i, 2r - 1 - i}` (`0 ≤ i < r`). -/
def evenPartition (r : ℕ) (i : Fin (2 * r)) : Fin r :=
  if hi : (i : ℕ) < r then ⟨i, hi⟩ else ⟨2 * r - 1 - i, by omega⟩

/-- Definitional expansion of `evenPartition`. -/
theorem evenPartition_def (r : ℕ) (i : Fin (2 * r)) :
    evenPartition r i = if hi : (i : ℕ) < r then ⟨i, hi⟩ else ⟨2 * r - 1 - i, by omega⟩ := rfl

@[simp]
theorem evenPartition_lt {r : ℕ} {i : Fin (2 * r)} (hi : (i : ℕ) < r) :
    evenPartition r i = ⟨i, hi⟩ := by
  simp [evenPartition_def, hi]

@[simp]
theorem evenPartition_ge {r : ℕ} {i : Fin (2 * r)} (hi : r ≤ (i : ℕ)) :
    evenPartition r i = ⟨2 * r - 1 - i, by omega⟩ := by
  simp [evenPartition_def, Nat.not_lt.mpr hi]

@[simp]
theorem evenPartition_rev (r : ℕ) (i : Fin (2 * r)) :
    evenPartition r i.rev = evenPartition r i := by
  ext
  simp only [evenPartition_def, Fin.val_rev]
  split_ifs <;> dsimp only <;> omega

/-- Equitable partition `Π₂` of `A_{2r-1}` into `r` cells `{i, 2r - 2 - i}` (`0 ≤ i < r`). -/
def oddPartition (r : ℕ) (i : Fin (2 * r - 1)) : Fin r :=
  if hi : (i : ℕ) < r then ⟨i, hi⟩ else ⟨2 * r - 2 - i, by omega⟩

/-- Definitional expansion of `oddPartition`. -/
theorem oddPartition_def (r : ℕ) (i : Fin (2 * r - 1)) :
    oddPartition r i = if hi : (i : ℕ) < r then ⟨i, hi⟩ else ⟨2 * r - 2 - i, by omega⟩ := rfl

@[simp]
theorem oddPartition_lt {r : ℕ} {i : Fin (2 * r - 1)} (hi : (i : ℕ) < r) :
    oddPartition r i = ⟨i, hi⟩ := by
  simp [oddPartition_def, hi]

@[simp]
theorem oddPartition_ge {r : ℕ} {i : Fin (2 * r - 1)} (hi : r ≤ (i : ℕ)) :
    oddPartition r i = ⟨2 * r - 2 - i, by omega⟩ := by
  simp [oddPartition_def, Nat.not_lt.mpr hi]

@[simp]
theorem oddPartition_rev (r : ℕ) (i : Fin (2 * r - 1)) :
    oddPartition r i.rev = oddPartition r i := by
  ext
  simp only [oddPartition_def, Fin.val_rev]
  split_ifs <;> dsimp only <;> omega

/-- Characteristic matrix `C₁` (`2r × r`) of the equitable partition `Π₁` of `A_{2r}`. -/
def charMatrix1 (r : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin (2 * r)) (Fin r) R :=
  Matrix.of fun i j ↦ if evenPartition r i = j then 1 else 0

/-- Definitional expansion of `charMatrix1`. -/
theorem charMatrix1_def (r : ℕ) (R : Type*) [Zero R] [One R] :
    charMatrix1 r R = Matrix.of fun (i : Fin (2 * r)) (j : Fin r) ↦
      if evenPartition r i = j then 1 else 0 := rfl

@[simp, grind =]
theorem charMatrix1_apply (r : ℕ) (R : Type*) [Zero R] [One R] (i : Fin (2 * r)) (j : Fin r) :
    charMatrix1 r R i j = if evenPartition r i = j then 1 else 0 := rfl

/-- Characteristic matrix `C₂` (`(2r - 1) × r`) of the equitable partition `Π₂` of `A_{2r-1}`. -/
def charMatrix2 (r : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin (2 * r - 1)) (Fin r) R :=
  Matrix.of fun i j ↦ if oddPartition r i = j then 1 else 0

/-- Definitional expansion of `charMatrix2`. -/
theorem charMatrix2_def (r : ℕ) (R : Type*) [Zero R] [One R] :
    charMatrix2 r R = Matrix.of fun (i : Fin (2 * r - 1)) (j : Fin r) ↦
      if oddPartition r i = j then 1 else 0 := rfl

@[simp, grind =]
theorem charMatrix2_apply (r : ℕ) (R : Type*) [Zero R] [One R] (i : Fin (2 * r - 1)) (j : Fin r) :
    charMatrix2 r R i j = if oddPartition r i = j then 1 else 0 := rfl

/-- Divisor (quotient) matrix `B₁` (`r × r`) of the equitable partition `Π₁` for `A_{2r}`:
tridiagonal with `1` on the superdiagonal and subdiagonal and `(r - 1, r - 1)` entry `1`. -/
def divisorMatrix1 (r : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) + 1 = r ∧ i = j) then 1 else 0

/-- Definitional expansion of `divisorMatrix1`. -/
theorem divisorMatrix1_def (r : ℕ) (R : Type*) [Zero R] [One R] :
    divisorMatrix1 r R =
      Matrix.of fun (i j : Fin r) ↦
        if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) + 1 = r ∧ i = j) then 1 else 0 := rfl

@[simp, grind =]
theorem divisorMatrix1_apply (r : ℕ) (R : Type*) [Zero R] [One R] (i j : Fin r) :
    divisorMatrix1 r R i j =
      if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i ∨ ((i : ℕ) + 1 = r ∧ i = j) then 1 else 0 := rfl

/-- Divisor (quotient) matrix `B₂` (`r × r`) of the equitable partition `Π₂` for `A_{2r-1}`:
tridiagonal with `1` on the superdiagonal, `1` on the subdiagonal except `2` at `(r - 1, r - 2)`
when `r ≥ 2`, and `0` on the diagonal. -/
def divisorMatrix2 (r : ℕ) (R : Type*) [Semiring R] : Matrix (Fin r) (Fin r) R :=
  Matrix.of fun i j ↦
    if (i : ℕ) + 1 = j then 1
    else if (j : ℕ) + 1 = i then (if (i : ℕ) + 1 = r then 2 else 1)
    else 0

/-- Definitional expansion of `divisorMatrix2`. -/
theorem divisorMatrix2_def (r : ℕ) (R : Type*) [Semiring R] :
    divisorMatrix2 r R =
      Matrix.of fun (i j : Fin r) ↦
        if (i : ℕ) + 1 = j then 1
        else if (j : ℕ) + 1 = i then (if (i : ℕ) + 1 = r then 2 else 1)
        else 0 := rfl

@[simp, grind =]
theorem divisorMatrix2_apply (r : ℕ) (R : Type*) [Semiring R] (i j : Fin r) :
    divisorMatrix2 r R i j =
      if (i : ℕ) + 1 = j then 1
      else if (j : ℕ) + 1 = i then (if (i : ℕ) + 1 = r then 2 else 1)
      else 0 := rfl

end EquitablePartitions

/-! ### 4. Smith Normal Form Target, Determinant Divisors, and Invariant Factors -/

section SnfTargets

/-- Target Smith normal form diagonal `(1, 2, ..., 2, 0, ..., 0)` of length `n` with `r` nonzero
entries (`1` at index `0`, `2` at indices `1 ≤ i < r`, and `0` for `r ≤ i < n`). -/
def snfDiagOneTwos (n r : ℕ) : Fin n → ℤ :=
  fun i ↦ if (i : ℕ) = 0 then 1 else if (i : ℕ) < r then 2 else 0

/-- Definitional expansion of `snfDiagOneTwos`. -/
theorem snfDiagOneTwos_def (n r : ℕ) :
    snfDiagOneTwos n r =
      fun (i : Fin n) ↦ if (i : ℕ) = 0 then (1 : ℤ) else if (i : ℕ) < r then 2 else 0 := rfl

@[simp]
theorem snfDiagOneTwos_zero {n : ℕ} (hn : 0 < n) (r : ℕ) :
    snfDiagOneTwos n r ⟨0, hn⟩ = 1 := rfl

@[simp]
theorem snfDiagOneTwos_apply_pos_lt {n r : ℕ} {i : Fin n} (hi0 : 0 < (i : ℕ))
    (hir : (i : ℕ) < r) :
    snfDiagOneTwos n r i = 2 := by
  simp [snfDiagOneTwos_def, hi0.ne', hir]

@[simp]
theorem snfDiagOneTwos_apply_ge {n r : ℕ} {i : Fin n} (hi0 : 0 < (i : ℕ)) (hir : r ≤ (i : ℕ)) :
    snfDiagOneTwos n r i = 0 := by
  simp [snfDiagOneTwos_def, hi0.ne', Nat.not_lt.mpr hir]

theorem snfDiagOneTwos_nonneg (n r : ℕ) (i : Fin n) : 0 ≤ snfDiagOneTwos n r i := by
  simp only [snfDiagOneTwos_def]
  split_ifs <;> norm_num

theorem snfDiagOneTwos_dvd_of_le (n r : ℕ) {i j : Fin n} (hij : i ≤ j) :
    snfDiagOneTwos n r i ∣ snfDiagOneTwos n r j := by
  simp only [snfDiagOneTwos_def]
  split_ifs with hi0 hir hj0 hjr hj0' hjr'
  · exact dvd_rfl
  · exact one_dvd _
  · exact one_dvd _
  · omega
  · exact dvd_rfl
  · exact dvd_zero _
  · omega
  · omega
  · exact dvd_rfl

/-- The `k`-th determinant divisor `D(k)` of an `n × n` integer matrix `M`: the normalized
greatest common divisor of all `k × k` minors of `M` (giving `D(0) = 1` automatically). -/
noncomputable def detDivisor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) : ℤ :=
  Finset.univ.gcd fun p : (Fin k → Fin n) × (Fin k → Fin n) ↦ (M.submatrix p.1 p.2).det

/-- Definitional expansion of `detDivisor`. -/
theorem detDivisor_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    detDivisor M k =
      Finset.univ.gcd fun p : (Fin k → Fin n) × (Fin k → Fin n) ↦ (M.submatrix p.1 p.2).det :=
  rfl

theorem detDivisor_nonneg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : ℕ) :
    0 ≤ detDivisor M k := by
  rw [detDivisor_def]
  exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

@[simp]
theorem detDivisor_zero {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    detDivisor M 0 = 1 := by
  rw [detDivisor_def]
  refine Int.dvd_antisymm (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) zero_le_one ?_
    (one_dvd _)
  have h1 : (M.submatrix (Fin.elim0 : Fin 0 → Fin n) Fin.elim0).det = 1 := Matrix.det_isEmpty
  exact h1 ▸ Finset.gcd_dvd (Finset.mem_univ (Fin.elim0, Fin.elim0))

/-- The `(i + 1)`-th invariant factor `d_{i+1} = D(i + 1) / D(i)` (0-indexed `i : ℕ`) of an
`n × n` integer matrix `M`. -/
noncomputable def invariantFactor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) : ℤ :=
  detDivisor M (i + 1) / detDivisor M i

/-- Definitional expansion of `invariantFactor`. -/
theorem invariantFactor_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i : ℕ) :
    invariantFactor M i = detDivisor M (i + 1) / detDivisor M i := rfl

end SnfTargets

end Papers.arxiv_2411_17737
