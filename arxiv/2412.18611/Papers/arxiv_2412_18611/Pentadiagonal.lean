module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Pratihar, K. C. Sivakumar, "Graph
   theoretic proofs for some results on banded inverses of $M$-matrices", arXiv:2412.18611 (v1),
   https://arxiv.org/abs/2412.18611. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2412.18611/README.md.
-/

public import Papers.arxiv_2412_18611.MMatrixDigraph

/-!
# Pentadiagonal Inverses of Nonsingular $M$-Matrices

Formalization of the pentadiagonal matrix definition (Section 1, `main.tex:77`) and Section 4
(conditions (4)–(9), Theorem 4.1, and Remark 4, `main.tex:272-366`) of S. Pratihar and
K. C. Sivakumar, *Graph theoretic proofs for some results on banded inverses of $M$-matrices*
(`arXiv:2412.18611v1`).

## Main declarations

* `Papers.«arxiv-2412.18611».IsPentadiagonal`: predicate asserting that an $n \times n$ matrix $A$
  vanishes whenever $|i - j| > 2$.
* `Papers.«arxiv-2412.18611».submatrix2Det`: determinant of a $2 \times 2$ submatrix
  $A[r_1, r_2 \mid c_1, c_2]$.
* `Papers.«arxiv-2412.18611».SatisfiesFirstOrderPentadiag`,
  `Papers.«arxiv-2412.18611».SatisfiesSecondOrderPentadiag`,
  `Papers.«arxiv-2412.18611».SatisfiesThirdOrderPentadiag`,
  `Papers.«arxiv-2412.18611».SatisfiesPentadiagCond`: the first-, second-, and third-order
  structural conditions (4)–(9) on the entries and $2 \times 2$ minors of $A$.
* `Papers.«arxiv-2412.18611».nonsingularMMatrix_pentadiagonal_and_cond_of_inv_isPentadiagonal`:
  Theorem 4.1 (`\label{pentadiagonal}`), proving via directed paths in $\mathcal{D}(A)$ that if
  $A$ is a nonsingular $M$-matrix and $A^{-1}$ is pentadiagonal, then $A$ is pentadiagonal and
  satisfies conditions (4)–(9).
* `Papers.«arxiv-2412.18611».pentadiagWitnessMatrix`: a concrete $5 \times 5$ non-tridiagonal
  pentadiagonal nonsingular $M$-matrix whose inverse is pentadiagonal.

## Source correspondence

* `main.tex`:
  - Section 1 (`main.tex:77`): `IsPentadiagonal`, `isPentadiagonal_iff_natAbs`.
  - Section 4 (`main.tex:275-297`): `submatrix2Det`, `SatisfiesFirstOrderPentadiag`
    (`\label{1st equ of first order}`, `\label{2nd equ of first order}`),
    `satisfiesFirstOrderPentadiag_iff_triple_mul_eq_zero`, `SatisfiesSecondOrderPentadiag`
    (`\label{1st equ of second order}`, `\label{2nd equ of second order}`),
    `SatisfiesThirdOrderPentadiag` (`\label{1st equ of third order}`,
    `\label{2nd equ of third order}`), `SatisfiesPentadiagCond`.
  - Section 4 (`main.tex:299-360`, Figures 3, 4a, 4b, 5, 6a, 6b):
    `nonsingularMMatrix_pentadiagonal_and_cond_of_inv_isPentadiagonal` (`\label{pentadiagonal}`).
-/

public section

namespace Papers.arxiv_2412_18611

open Finset Matrix

/-! ### Section 1: Pentadiagonal Matrices -/

section PentadiagonalDef

/-- A square matrix $A \in \mathbf{M}_n(R)$ is *pentadiagonal* if $A_{ij} = 0$ whenever
$|i - j| > 2$ (`main.tex:77`). -/
def IsPentadiagonal {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n, ((i : ℕ) + 2 < j ∨ (j : ℕ) + 2 < i) → A i j = 0

/-- Definitional unfolding of `IsPentadiagonal`. -/
lemma isPentadiagonal_def {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsPentadiagonal A = ∀ i j : Fin n, ((i : ℕ) + 2 < j ∨ (j : ℕ) + 2 < i) → A i j = 0 := by
  rfl

/-- Characterization of `IsPentadiagonal A` in terms of entrywise vanishing outside the five
central diagonals. -/
@[simp]
theorem isPentadiagonal_iff {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    IsPentadiagonal A ↔ ∀ i j : Fin n, ((i : ℕ) + 2 < j ∨ (j : ℕ) + 2 < i) → A i j = 0 := by
  rfl

/-- Characterization of `IsPentadiagonal A` via the absolute index distance
$2 < |i - j|$ (`main.tex:77`). -/
theorem isPentadiagonal_iff_natAbs {R : Type*} [Zero R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsPentadiagonal A ↔ ∀ i j : Fin n, 2 < Int.natAbs ((i : ℤ) - (j : ℤ)) → A i j = 0 := by
  rw [isPentadiagonal_iff]
  refine ⟨fun h i j hij ↦ h i j (by omega), fun h i j hij ↦ h i j (by omega)⟩

/-- Transpose preserves pentadiagonality. -/
theorem isPentadiagonal_transpose_iff {R : Type*} [Zero R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    IsPentadiagonal Aᵀ ↔ IsPentadiagonal A := by
  simp only [isPentadiagonal_iff, Matrix.transpose_apply]
  exact ⟨fun h i j hij ↦ h j i hij.symm, fun h i j hij ↦ h j i hij.symm⟩

/-- If `A` is pentadiagonal, then `Aᵀ` is pentadiagonal. -/
theorem IsPentadiagonal.transpose {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : IsPentadiagonal A) : IsPentadiagonal Aᵀ :=
  (isPentadiagonal_transpose_iff A).mpr hA

/-- The zero matrix is pentadiagonal. -/
theorem isPentadiagonal_zero (R : Type*) [Zero R] (n : ℕ) :
    IsPentadiagonal (0 : Matrix (Fin n) (Fin n) R) := by
  intro _ _ _
  rfl

/-- Any diagonal matrix is pentadiagonal. -/
theorem isPentadiagonal_diagonal {R : Type*} [Zero R] {n : ℕ} (d : Fin n → R) :
    IsPentadiagonal (diagonal d) := by
  intro i j hij
  have hne : i ≠ j := by
    intro h
    rw [Fin.ext_iff] at h
    omega
  exact diagonal_apply_ne d hne

/-- The identity matrix is pentadiagonal. -/
theorem isPentadiagonal_one (R : Type*) [Zero R] [One R] (n : ℕ) :
    IsPentadiagonal (1 : Matrix (Fin n) (Fin n) R) := by
  intro i j hij
  have hne : i ≠ j := by
    intro h
    rw [Fin.ext_iff] at h
    omega
  exact Matrix.one_apply_ne hne

end PentadiagonalDef

/-! ### Section 2: $2 \times 2$ Submatrix Determinants and Conditions (4)–(9) -/

section PentadiagonalConditions

/-- The determinant $\det A[r_1, r_2 \mid c_1, c_2]$ of the $2 \times 2$ submatrix selected by
rows `r₁, r₂` and columns `c₁, c₂`. -/
def submatrix2Det {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r₁ r₂ : Fin m) (c₁ c₂ : Fin n) : R :=
  (A.submatrix ![r₁, r₂] ![c₁, c₂]).det

/-- Definitional unfolding of `submatrix2Det`. -/
lemma submatrix2Det_def {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r₁ r₂ : Fin m) (c₁ c₂ : Fin n) :
    submatrix2Det A r₁ r₂ c₁ c₂ = (A.submatrix ![r₁, r₂] ![c₁, c₂]).det := by
  rfl

/-- Explicit $2 \times 2$ determinant expansion of `submatrix2Det`. -/
@[simp]
theorem submatrix2Det_apply {R : Type*} [CommRing R] {m n : ℕ} (A : Matrix (Fin m) (Fin n) R)
    (r₁ r₂ : Fin m) (c₁ c₂ : Fin n) :
    submatrix2Det A r₁ r₂ c₁ c₂ = A r₁ c₁ * A r₂ c₂ - A r₁ c₂ * A r₂ c₁ := by
  rw [submatrix2Det, Matrix.det_fin_two]
  simp

/-- The **first-order conditions** (4) and (5) (`\label{1st equ of first order}`,
`\label{2nd equ of first order}`, `main.tex:275-282`), indexed in 0-based coordinates by
$1 \le i$ and $i + 2 < n$ (corresponding to $2 \le i \le n - 2$ in 1-based indexing):
* $A_{i, i-1} A_{i+1, i} \neq 0 \implies A_{i+2, i+1} = 0$, and
* $A_{i, i+1} A_{i+1, i+2} \neq 0 \implies A_{i-1, i} = 0$. -/
def SatisfiesFirstOrderPentadiag {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 2 < n),
    (A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 →
      A ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ = 0) ∧
    (A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
      A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0)

/-- Definitional unfolding of `SatisfiesFirstOrderPentadiag`. -/
lemma satisfiesFirstOrderPentadiag_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesFirstOrderPentadiag A =
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 2 < n),
        (A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 →
          A ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ = 0) ∧
        (A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
          A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0) := by
  rfl

/-- Characterization of `SatisfiesFirstOrderPentadiag`. -/
@[simp]
theorem satisfiesFirstOrderPentadiag_iff {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesFirstOrderPentadiag A ↔
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 2 < n),
        (A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 →
          A ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ = 0) ∧
        (A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
          A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0) := by
  rfl

/-- Over a ring with no zero divisors, the first-order conditions (4) and (5) are equivalent to
the vanishing of every product of three consecutive subdiagonal or superdiagonal entries
(`main.tex:297`). -/
theorem satisfiesFirstOrderPentadiag_iff_triple_mul_eq_zero {R : Type*} [CommRing R]
    [NoZeroDivisors R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesFirstOrderPentadiag A ↔
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 2 < n),
        A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i, by omega⟩ *
          A ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ = 0 ∧
        A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ *
          A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0 := by
  rw [satisfiesFirstOrderPentadiag_iff]
  refine ⟨fun h i hi1 hi2 ↦ ?_, fun h i hi1 hi2 ↦ ?_⟩
  · obtain ⟨hsub, hsup⟩ := h i hi1 hi2
    refine ⟨?_, ?_⟩
    · by_cases hab : A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i, by omega⟩ = 0
      · rw [hab, zero_mul]
      · rw [hsub hab, mul_zero]
    · by_cases hab : A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ * A ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ = 0
      · rw [hab, zero_mul]
      · rw [hsup hab, mul_zero]
  · obtain ⟨hsub, hsup⟩ := h i hi1 hi2
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · exact (mul_eq_zero.mp hsub).resolve_left hab
    · exact (mul_eq_zero.mp hsup).resolve_left hab

/-- The **second-order conditions** (6) and (7) (`\label{1st equ of second order}`,
`\label{2nd equ of second order}`, `main.tex:283-289`), indexed in 0-based coordinates by
$2 \le i$ and $i + 2 < n$ (corresponding to $3 \le i \le n - 2$ in 1-based indexing):
* $\det A[i-2, i \mid i-2, i-1] \neq 0 \implies A_{i+2, i} = 0$, and
* $\det A[i, i+2 \mid i+1, i+2] \neq 0 \implies A_{i-2, i} = 0$. -/
def SatisfiesSecondOrderPentadiag {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 < n),
    (submatrix2Det A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ ⟨i - 2, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 →
      A ⟨i + 2, hi2⟩ ⟨i, by omega⟩ = 0) ∧
    (submatrix2Det A ⟨i, by omega⟩ ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
      A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ = 0)

/-- Definitional unfolding of `SatisfiesSecondOrderPentadiag`. -/
lemma satisfiesSecondOrderPentadiag_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesSecondOrderPentadiag A =
      ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 < n),
        (submatrix2Det A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ ⟨i - 2, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 →
          A ⟨i + 2, hi2⟩ ⟨i, by omega⟩ = 0) ∧
        (submatrix2Det A ⟨i, by omega⟩ ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
          A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ = 0) := by
  rfl

/-- Characterization of `SatisfiesSecondOrderPentadiag`. -/
@[simp]
theorem satisfiesSecondOrderPentadiag_iff {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesSecondOrderPentadiag A ↔
      ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 < n),
        (submatrix2Det A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ ⟨i - 2, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 →
          A ⟨i + 2, hi2⟩ ⟨i, by omega⟩ = 0) ∧
        (submatrix2Det A ⟨i, by omega⟩ ⟨i + 2, hi2⟩ ⟨i + 1, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
          A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ = 0) := by
  rfl

/-- The **third-order conditions** (8) and (9) (`\label{1st equ of third order}`,
`\label{2nd equ of third order}`, `main.tex:290-296`), indexed in 0-based coordinates by
$2 \le i$ and $i + 2 < n$ (corresponding to $3 \le i \le n - 2$ in 1-based indexing):
* $A_{i, i-2} \neq 0 \implies A_{i+2, i} = 0 \text{ and } \det A[i-1, i+1 \mid i-1, i] = 0$, and
* $A_{i, i+2} \neq 0 \implies A_{i-2, i} = 0 \text{ and } \det A[i-1, i+1 \mid i, i+1] = 0$. -/
def SatisfiesThirdOrderPentadiag {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 < n),
    (A ⟨i, by omega⟩ ⟨i - 2, by omega⟩ ≠ 0 →
      A ⟨i + 2, hi2⟩ ⟨i, by omega⟩ = 0 ∧
      submatrix2Det A ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0) ∧
    (A ⟨i, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
      A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ = 0 ∧
      submatrix2Det A ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 0)

/-- Definitional unfolding of `SatisfiesThirdOrderPentadiag`. -/
lemma satisfiesThirdOrderPentadiag_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesThirdOrderPentadiag A =
      ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 < n),
        (A ⟨i, by omega⟩ ⟨i - 2, by omega⟩ ≠ 0 →
          A ⟨i + 2, hi2⟩ ⟨i, by omega⟩ = 0 ∧
          submatrix2Det A ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0) ∧
        (A ⟨i, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
          A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ = 0 ∧
          submatrix2Det A ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ ⟨i, by omega⟩
            ⟨i + 1, by omega⟩ = 0) := by
  rfl

/-- Characterization of `SatisfiesThirdOrderPentadiag`. -/
@[simp]
theorem satisfiesThirdOrderPentadiag_iff {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesThirdOrderPentadiag A ↔
      ∀ (i : ℕ) (hi1 : 2 ≤ i) (hi2 : i + 2 < n),
        (A ⟨i, by omega⟩ ⟨i - 2, by omega⟩ ≠ 0 →
          A ⟨i + 2, hi2⟩ ⟨i, by omega⟩ = 0 ∧
          submatrix2Det A ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0) ∧
        (A ⟨i, by omega⟩ ⟨i + 2, hi2⟩ ≠ 0 →
          A ⟨i - 2, by omega⟩ ⟨i, by omega⟩ = 0 ∧
          submatrix2Det A ⟨i - 1, by omega⟩ ⟨i + 1, by omega⟩ ⟨i, by omega⟩
            ⟨i + 1, by omega⟩ = 0) := by
  rfl

/-- Combined first-, second-, and third-order necessary conditions (4)–(9) for an $M$-matrix to
have a pentadiagonal inverse (`main.tex:275-296`). -/
def SatisfiesPentadiagCond {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : Prop :=
  SatisfiesFirstOrderPentadiag A ∧ SatisfiesSecondOrderPentadiag A ∧
    SatisfiesThirdOrderPentadiag A

/-- Definitional unfolding of `SatisfiesPentadiagCond`. -/
lemma satisfiesPentadiagCond_def {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesPentadiagCond A =
      (SatisfiesFirstOrderPentadiag A ∧ SatisfiesSecondOrderPentadiag A ∧
        SatisfiesThirdOrderPentadiag A) := by
  rfl

/-- Characterization of `SatisfiesPentadiagCond`. -/
@[simp]
theorem satisfiesPentadiagCond_iff {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesPentadiagCond A ↔
      SatisfiesFirstOrderPentadiag A ∧ SatisfiesSecondOrderPentadiag A ∧
        SatisfiesThirdOrderPentadiag A := by
  rfl

end PentadiagonalConditions

/-! ### Section 3: Digraph Proof of Theorem 4.1 -/

section Theorem41

private lemma exists_path_pair {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {u v : Fin n}
    (huv : u ≠ v) (hA : A u v ≠ 0) :
    ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p u v := by
  refine ⟨[u, v], ?_⟩
  rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
  · simp [huv]
  · rw [List.isChain_cons_cons]
    exact ⟨(matrixDigraph_adj A u v).mpr ⟨huv, hA⟩, List.isChain_singleton _⟩

private lemma exists_path_triple {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {u v w : Fin n}
    (huv : u ≠ v) (hvw : v ≠ w) (huw : u ≠ w) (h1 : A u v ≠ 0) (h2 : A v w ≠ 0) :
    ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p u w := by
  refine ⟨[u, v, w], ?_⟩
  rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
  · simp [huv, huw, hvw]
  · rw [List.isChain_cons_cons]
    refine ⟨(matrixDigraph_adj A u v).mpr ⟨huv, h1⟩, ?_⟩
    exact List.isChain_cons_cons.mpr ⟨(matrixDigraph_adj A v w).mpr ⟨hvw, h2⟩,
      List.isChain_singleton _⟩

private lemma exists_path_quad {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {u v w z : Fin n}
    (huv : u ≠ v) (hvw : v ≠ w) (hwz : w ≠ z) (huw : u ≠ w) (huz : u ≠ z) (hvz : v ≠ z)
    (h1 : A u v ≠ 0) (h2 : A v w ≠ 0) (h3 : A w z ≠ 0) :
    ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p u z := by
  refine ⟨[u, v, w, z], ?_⟩
  rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
  · simp [huv, huw, huz, hvw, hvz, hwz]
  · rw [List.isChain_cons_cons]
    refine ⟨(matrixDigraph_adj A u v).mpr ⟨huv, h1⟩,
      List.isChain_cons_cons.mpr ⟨(matrixDigraph_adj A v w).mpr ⟨hvw, h2⟩, ?_⟩⟩
    exact List.isChain_cons_cons.mpr ⟨(matrixDigraph_adj A w z).mpr ⟨hwz, h3⟩,
      List.isChain_singleton _⟩

private lemma inv_entry_ne_zero_of_path_and_far {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonsingularMMatrix) (hInv : IsPentadiagonal A⁻¹) {u v : Fin n}
    (hfar : (u : ℕ) + 2 < v ∨ (v : ℕ) + 2 < u)
    (hpath : ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p u v) : False := by
  have hpos : 0 < A⁻¹ u v := (inv_offDiag_pos_iff_exists_path hA u v).mpr hpath
  have hzero : A⁻¹ u v = 0 := hInv u v hfar
  linarith

private lemma isPentadiagonal_of_inv_isPentadiagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonsingularMMatrix) (hInv : IsPentadiagonal A⁻¹) :
    IsPentadiagonal A := by
  intro i j hfar
  by_contra hne
  have hij : i ≠ j := by
    intro h
    rw [Fin.ext_iff] at h
    omega
  exact inv_entry_ne_zero_of_path_and_far hA hInv hfar (exists_path_pair hij hne)

private lemma fin_mk_ne {n a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ := by
  intro h
  exact hne (congrArg Fin.val h)

private lemma satisfiesFirstOrderPentadiag_of_inv_isPentadiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsNonsingularMMatrix)
    (hInv : IsPentadiagonal A⁻¹) :
    SatisfiesFirstOrderPentadiag A := by
  intro i hi1 hi2
  let vm1 : Fin n := ⟨i - 1, by omega⟩
  let v0 : Fin n := ⟨i, by omega⟩
  let vp1 : Fin n := ⟨i + 1, by omega⟩
  let vp2 : Fin n := ⟨i + 2, hi2⟩
  refine ⟨fun hprod ↦ ?_, fun hprod ↦ ?_⟩
  · by_contra hstep
    have h1 : A v0 vm1 ≠ 0 := left_ne_zero_of_mul hprod
    have h2 : A vp1 v0 ≠ 0 := right_ne_zero_of_mul hprod
    have hpath := exists_path_quad (u := vp2) (v := vp1) (w := v0) (z := vm1)
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      hstep h2 h1
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inr (by simp [vp2, vm1]; omega)) hpath
  · by_contra hstep
    have h1 : A v0 vp1 ≠ 0 := left_ne_zero_of_mul hprod
    have h2 : A vp1 vp2 ≠ 0 := right_ne_zero_of_mul hprod
    have hpath := exists_path_quad (u := vm1) (v := v0) (w := vp1) (z := vp2)
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      hstep h1 h2
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inl (by simp [vm1, vp2]; omega)) hpath

private lemma satisfiesSecondOrderPentadiag_of_inv_isPentadiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsNonsingularMMatrix)
    (hInv : IsPentadiagonal A⁻¹) :
    SatisfiesSecondOrderPentadiag A := by
  intro i hi1 hi2
  let vm2 : Fin n := ⟨i - 2, by omega⟩
  let vm1 : Fin n := ⟨i - 1, by omega⟩
  let v0 : Fin n := ⟨i, by omega⟩
  let vp1 : Fin n := ⟨i + 1, by omega⟩
  let vp2 : Fin n := ⟨i + 2, hi2⟩
  refine ⟨fun hdet ↦ ?_, fun hdet ↦ ?_⟩
  · by_contra hstep
    have hpath : ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p vp2 vm1 := by
      by_cases h0m1 : A v0 vm1 ≠ 0
      · exact exists_path_triple (u := vp2) (v := v0) (w := vm1)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hstep h0m1
      · have h0m1' : A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ = 0 := not_ne_iff.mp h0m1
        rw [submatrix2Det_apply, h0m1', mul_zero, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hdet
        exact exists_path_quad (u := vp2) (v := v0) (w := vm2) (z := vm1)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hstep hdet.2 hdet.1
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inr (by simp [vp2, vm1]; omega)) hpath
  · by_contra hstep
    have hpath : ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p vm2 vp1 := by
      by_cases h0p1 : A v0 vp1 ≠ 0
      · exact exists_path_triple (u := vm2) (v := v0) (w := vp1)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hstep h0p1
      · have h0p1' : A ⟨i, by omega⟩ ⟨i + 1, by omega⟩ = 0 := not_ne_iff.mp h0p1
        rw [submatrix2Det_apply, h0p1', zero_mul, zero_sub, neg_ne_zero, mul_ne_zero_iff] at hdet
        exact exists_path_quad (u := vm2) (v := v0) (w := vp2) (z := vp1)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hstep hdet.1 hdet.2
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inl (by simp [vm2, vp1]; omega)) hpath

private lemma satisfiesThirdOrderPentadiag_of_inv_isPentadiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsNonsingularMMatrix)
    (hInv : IsPentadiagonal A⁻¹) :
    SatisfiesThirdOrderPentadiag A := by
  intro i hi1 hi2
  let vm2 : Fin n := ⟨i - 2, by omega⟩
  let vm1 : Fin n := ⟨i - 1, by omega⟩
  let v0 : Fin n := ⟨i, by omega⟩
  let vp1 : Fin n := ⟨i + 1, by omega⟩
  let vp2 : Fin n := ⟨i + 2, hi2⟩
  refine ⟨fun h0m2 ↦ ⟨?_, ?_⟩, fun h0p2 ↦ ⟨?_, ?_⟩⟩
  · by_contra hstep
    have hpath := exists_path_triple (u := vp2) (v := v0) (w := vm2)
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      hstep h0m2
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inr (by simp [vp2, vm2]; omega)) hpath
  · by_contra hdet
    have hpath : ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p vp1 vm2 := by
      by_cases hp10 : A vp1 v0 ≠ 0
      · exact exists_path_triple (u := vp1) (v := v0) (w := vm2)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hp10 h0m2
      · have hp10' : A ⟨i + 1, by omega⟩ ⟨i, by omega⟩ = 0 := not_ne_iff.mp hp10
        rw [submatrix2Det_apply, hp10', mul_zero, zero_sub, neg_eq_zero,
          mul_eq_zero, not_or] at hdet
        exact exists_path_quad (u := vp1) (v := vm1) (w := v0) (z := vm2)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hdet.2 hdet.1 h0m2
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inr (by simp [vp1, vm2]; omega)) hpath
  · by_contra hstep
    have hpath := exists_path_triple (u := vm2) (v := v0) (w := vp2)
      (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
      hstep h0p2
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inl (by simp [vm2, vp2]; omega)) hpath
  · by_contra hdet
    have hpath : ∃ p : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo p vm1 vp2 := by
      by_cases hm10 : A vm1 v0 ≠ 0
      · exact exists_path_triple (u := vm1) (v := v0) (w := vp2)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hm10 h0p2
      · have hm10' : A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0 := not_ne_iff.mp hm10
        rw [submatrix2Det_apply, hm10', zero_mul, zero_sub, neg_eq_zero,
          mul_eq_zero, not_or] at hdet
        exact exists_path_quad (u := vm1) (v := vp1) (w := v0) (z := vp2)
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega)) (fin_mk_ne _ _ (by omega))
          hdet.1 hdet.2 h0p2
    exact inv_entry_ne_zero_of_path_and_far hA hInv
      (Or.inl (by simp [vm1, vp2]; omega)) hpath

/-- **Theorem 4.1** (`\label{pentadiagonal}`, `main.tex:299-360`): if
$A \in \mathbf{M}_n(\mathbb{R})$ is a nonsingular $M$-matrix whose inverse $A^{-1}$ is
pentadiagonal, then $A$ itself is pentadiagonal and satisfies the first-, second-, and
third-order conditions (4)–(9). -/
theorem nonsingularMMatrix_pentadiagonal_and_cond_of_inv_isPentadiagonal {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsNonsingularMMatrix)
    (hInv : IsPentadiagonal A⁻¹) :
    IsPentadiagonal A ∧ SatisfiesPentadiagCond A :=
  ⟨isPentadiagonal_of_inv_isPentadiagonal hA hInv,
   satisfiesFirstOrderPentadiag_of_inv_isPentadiagonal hA hInv,
   satisfiesSecondOrderPentadiag_of_inv_isPentadiagonal hA hInv,
   satisfiesThirdOrderPentadiag_of_inv_isPentadiagonal hA hInv⟩

/-- Necessity contrapositive: if a nonsingular $M$-matrix $A$ violates `SatisfiesPentadiagCond A`,
then $A^{-1}$ cannot be pentadiagonal. -/
theorem not_inv_isPentadiagonal_of_not_satisfiesPentadiagCond {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsNonsingularMMatrix)
    (hcond : ¬ SatisfiesPentadiagCond A) :
    ¬ IsPentadiagonal A⁻¹ :=
  fun hInv ↦ hcond (nonsingularMMatrix_pentadiagonal_and_cond_of_inv_isPentadiagonal hA hInv).2

end Theorem41

/-! ### Section 4: Non-Vacuity Witness on $5 \times 5$ Pentadiagonal $M$-Matrices -/

section NonVacuityWitness

/-- A concrete $5 \times 5$ non-tridiagonal pentadiagonal matrix with nonzero super-2-diagonal
entry `(0, 2)` and sub-2-diagonal entry `(4, 2)`. -/
def pentadiagWitnessMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![4, -1, -1,  0, 0],
      ![0,  4,  0,  0, 0],
      ![0,  0,  4,  0, 0],
      ![0,  0,  0,  4, 0],
      ![0,  0, -1, -1, 4]]

/-- The explicit inverse of `pentadiagWitnessMatrix`. -/
noncomputable def pentadiagWitnessInvMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of
    ![![1 / 4, 1 / 16, 1 / 16,      0,     0],
      ![    0,  1 / 4,      0,      0,     0],
      ![    0,      0,  1 / 4,      0,     0],
      ![    0,      0,      0,  1 / 4,     0],
      ![    0,      0, 1 / 16, 1 / 16, 1 / 4]]

/-- `pentadiagWitnessMatrix` is a nonsingular $M$-matrix (row-diagonally dominant $Z$-matrix). -/
theorem isNonsingularMMatrix_pentadiagWitnessMatrix :
    pentadiagWitnessMatrix.IsNonsingularMMatrix := by
  refine isNonsingularMMatrix_of_rowSum_pos ?_ ?_
  · rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [pentadiagWitnessMatrix]
  · intro i
    fin_cases i <;> norm_num [pentadiagWitnessMatrix, Fin.sum_univ_five]

/-- Explicit inverse verification for `pentadiagWitnessMatrix`. -/
theorem pentadiagWitnessMatrix_inv :
    pentadiagWitnessMatrix⁻¹ = pentadiagWitnessInvMatrix := by
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pentadiagWitnessMatrix, pentadiagWitnessInvMatrix, Matrix.mul_apply,
      Fin.sum_univ_five]

/-- `pentadiagWitnessMatrix⁻¹` is pentadiagonal. -/
theorem isPentadiagonal_pentadiagWitnessMatrix_inv :
    IsPentadiagonal pentadiagWitnessMatrix⁻¹ := by
  rw [pentadiagWitnessMatrix_inv]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [pentadiagWitnessInvMatrix]

/-- `pentadiagWitnessMatrix` is genuinely pentadiagonal (not tridiagonal, as both `(0, 2)` and
`(4, 2)` entries are nonzero), is a nonsingular $M$-matrix, has pentadiagonal inverse, and
jointly satisfies `SatisfiesPentadiagCond`. -/
theorem pentadiagWitnessMatrix_pentadiagonal_and_cond :
    IsPentadiagonal pentadiagWitnessMatrix ∧
      SatisfiesPentadiagCond pentadiagWitnessMatrix ∧
      pentadiagWitnessMatrix 0 2 ≠ 0 ∧
      pentadiagWitnessMatrix 4 2 ≠ 0 := by
  obtain ⟨hpent, hcond⟩ :=
    nonsingularMMatrix_pentadiagonal_and_cond_of_inv_isPentadiagonal
      isNonsingularMMatrix_pentadiagWitnessMatrix isPentadiagonal_pentadiagWitnessMatrix_inv
  refine ⟨hpent, hcond, ?_, ?_⟩ <;> norm_num [pentadiagWitnessMatrix]

end NonVacuityWitness

end Papers.arxiv_2412_18611
