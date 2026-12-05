module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish S. Bhat, Hardeep Bassi, Christine M.
   Isborn, "Nonlinear Optimal Control of Electron Dynamics within Hartree-Fock Theory",
   arXiv:2412.03672, https://arxiv.org/abs/2412.03672v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Real Representation of Complex Hermitian Matrices

This module formalizes the real vector space parametrization of complex Hermitian matrices used in
time-dependent Hartree-Fock optimal control (Bhat, Bassi, and Isborn, 2024, Section 3.1).

## Main declarations

* `Papers.arxiv_2412_03672.HermitianMatrix`: the real vector space of `N × N` complex Hermitian
  matrices, defined as `selfAdjoint (Matrix (Fin N) (Fin N) ℂ)`.
* `Papers.arxiv_2412_03672.hermitianBasisIndexEquiv`,
  `Papers.arxiv_2412_03672.hermitianBasisMatrix`: an explicit `N^2`-element basis of complex
  Hermitian matrices indexed in row-major order by upper-triangular real symmetric generators
  followed by strictly upper-triangular skew-imaginary generators.
* `Papers.arxiv_2412_03672.vecMatrix`, `Papers.arxiv_2412_03672.repMatrix`,
  `Papers.arxiv_2412_03672.invRepMatrix`, `Papers.arxiv_2412_03672.unvecMatrix`,
  `Papers.arxiv_2412_03672.unvecEuclidean`: row-major vectorization, the `N^2 × N^2` basis
  transformation matrix `R`, its explicit two-sided inverse `R⁻¹`, and the inverse real-vector
  parametrization.
* `Papers.arxiv_2412_03672.hermitianRealEquiv`,
  `Papers.arxiv_2412_03672.hermitianEuclideanEquiv`,
  `Papers.arxiv_2412_03672.finrank_hermitianMatrix`: linear isomorphisms between
  `HermitianMatrix N`, `Fin (N * N) → ℝ`, and `EuclideanSpace ℝ (Fin (N * N))`, establishing that
  the real dimension is `N * N`.
-/

public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2412_03672

/-! ### Space of Complex Hermitian Matrices -/

/-- The real vector space of `N × N` complex Hermitian matrices. -/
abbrev HermitianMatrix (N : ℕ) := selfAdjoint (Matrix (Fin N) (Fin N) ℂ)

/-- Coercing an element of `HermitianMatrix N` to a complex matrix yields a Hermitian matrix. -/
theorem isHermitian_coe {N : ℕ} (P : HermitianMatrix N) :
    (P : Matrix (Fin N) (Fin N) ℂ).IsHermitian :=
  P.prop

/-- Two elements of `HermitianMatrix N` are equal if their underlying matrices are equal. -/
theorem hermitianMatrix_ext {N : ℕ} {P Q : HermitianMatrix N}
    (h : (P : Matrix (Fin N) (Fin N) ℂ) = Q) : P = Q :=
  Subtype.ext h

/-- Construct an element of `HermitianMatrix N` from a complex matrix and a Hermiticity proof. -/
def hermitianMatrixMk {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) :
    HermitianMatrix N :=
  ⟨P, hP⟩

/-- The matrix coercion of `hermitianMatrixMk hP` is `P`. -/
@[simp, grind =]
theorem coe_hermitianMatrixMk {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) :
    ((hermitianMatrixMk hP : HermitianMatrix N) : Matrix (Fin N) (Fin N) ℂ) = P := by
  unfold hermitianMatrixMk
  rfl

/-- Addition in `HermitianMatrix N` coerces to matrix addition. -/
theorem coe_hermitianMatrix_add {N : ℕ} (P Q : HermitianMatrix N) :
    ((P + Q : HermitianMatrix N) : Matrix (Fin N) (Fin N) ℂ) = P + Q :=
  rfl

/-- Real scalar multiplication in `HermitianMatrix N` coerces to complex scalar multiplication. -/
theorem coe_hermitianMatrix_smul {N : ℕ} (c : ℝ) (P : HermitianMatrix N) :
    ((c • P : HermitianMatrix N) : Matrix (Fin N) (Fin N) ℂ) =
      (c : ℂ) • (P : Matrix (Fin N) (Fin N) ℂ) :=
  Complex.coe_smul c (P : Matrix (Fin N) (Fin N) ℂ)

/-! ### Explicit Basis of Hermitian Matrices -/

private def upperTriangularIndices (N : ℕ) : Finset (Fin (N * N)) :=
  (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 ≤ p.2).map finProdFinEquiv.toEmbedding

private def strictUpperTriangularIndices (N : ℕ) : Finset (Fin (N * N)) :=
  (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).map finProdFinEquiv.toEmbedding

private theorem card_upper_add_strictUpper (N : ℕ) :
    (upperTriangularIndices N).card + (strictUpperTriangularIndices N).card = N * N := by
  rw [upperTriangularIndices, strictUpperTriangularIndices, Finset.card_map, Finset.card_map]
  have hswap :
      (Finset.univ.filter fun p : Fin N × Fin N ↦ p.1 < p.2).card =
        (Finset.univ.filter fun p : Fin N × Fin N ↦ ¬ p.1 ≤ p.2).card := by
    refine Finset.card_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hp
      exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩
  rw [hswap, Finset.card_filter_add_card_filter_not]
  simp

private def upperSubtypeEquiv (N : ℕ) :
    {p : Fin N × Fin N // p.1 ≤ p.2} ≃ upperTriangularIndices N where
  toFun p := ⟨finProdFinEquiv p.1,
    Finset.mem_map.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩⟩
  invFun k := ⟨finProdFinEquiv.symm k.1, by
    rcases Finset.mem_map.mp k.2 with ⟨p, hp, hpk⟩
    simp only [Equiv.coe_toEmbedding] at hpk
    rw [← hpk, finProdFinEquiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hp).2⟩
  left_inv p := by ext <;> simp
  right_inv k := by ext; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply k.1)

private def strictUpperSubtypeEquiv (N : ℕ) :
    {p : Fin N × Fin N // p.1 < p.2} ≃ strictUpperTriangularIndices N where
  toFun p := ⟨finProdFinEquiv p.1,
    Finset.mem_map.mpr ⟨p.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.2⟩, rfl⟩⟩
  invFun k := ⟨finProdFinEquiv.symm k.1, by
    rcases Finset.mem_map.mp k.2 with ⟨p, hp, hpk⟩
    simp only [Equiv.coe_toEmbedding] at hpk
    rw [← hpk, finProdFinEquiv.symm_apply_apply]
    exact (Finset.mem_filter.mp hp).2⟩
  left_inv p := by ext <;> simp
  right_inv k := by ext; exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply k.1)

/-- Explicit bijection between upper-triangular pairs (real symmetric basis elements) plus strictly
upper-triangular pairs (skew-imaginary basis elements) and `Fin (N * N)` in row-major order. -/
def hermitianBasisIndexEquiv (N : ℕ) :
    ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) ≃ Fin (N * N) :=
  ((Equiv.sumCongr
    ((upperSubtypeEquiv N).trans ((upperTriangularIndices N).orderIsoOfFin rfl).symm.toEquiv)
    ((strictUpperSubtypeEquiv N).trans
      ((strictUpperTriangularIndices N).orderIsoOfFin rfl).symm.toEquiv)).trans
    finSumFinEquiv).trans
    (Fin.castOrderIso (card_upper_add_strictUpper N)).toEquiv

private def hermitianBasisMatrixRaw {N : ℕ} :
    ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) →
      Matrix (Fin N) (Fin N) ℂ
  | Sum.inl ⟨(q, r), _⟩ =>
      if q = r then Matrix.single q q 1
      else Matrix.single q r 1 + Matrix.single r q 1
  | Sum.inr ⟨(q, r), _⟩ =>
      Matrix.single q r Complex.I + Matrix.single r q (-Complex.I)

/-- The `m`-th basis matrix `B_{·,·,m}` of the space of `N × N` complex Hermitian matrices. -/
def hermitianBasisMatrix (N : ℕ) (m : Fin (N * N)) : Matrix (Fin N) (Fin N) ℂ :=
  hermitianBasisMatrixRaw ((hermitianBasisIndexEquiv N).symm m)

private theorem isHermitian_hermitianBasisMatrixRaw {N : ℕ}
    (a : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) :
    (hermitianBasisMatrixRaw a).IsHermitian := by
  rcases a with ⟨⟨q, r⟩, _⟩ | ⟨⟨q, r⟩, _⟩
  · dsimp only [hermitianBasisMatrixRaw]
    split_ifs with hqr
    · subst hqr
      rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
        Matrix.conjTranspose_single, star_one, add_comm]
  · dsimp only [hermitianBasisMatrixRaw]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_single,
      Matrix.conjTranspose_single, star_neg, Complex.star_def, Complex.conj_I, neg_neg, add_comm]

/-- Every basis matrix `hermitianBasisMatrix N m` is Hermitian. -/
theorem isHermitian_hermitianBasisMatrix (N : ℕ) (m : Fin (N * N)) :
    (hermitianBasisMatrix N m).IsHermitian :=
  isHermitian_hermitianBasisMatrixRaw ((hermitianBasisIndexEquiv N).symm m)

/-- The `m`-th basis element of `HermitianMatrix N`. -/
def hermitianBasisElement (N : ℕ) (m : Fin (N * N)) : HermitianMatrix N :=
  ⟨hermitianBasisMatrix N m, isHermitian_hermitianBasisMatrix N m⟩

/-- The matrix coercion of `hermitianBasisElement N m` is `hermitianBasisMatrix N m`. -/
@[simp, grind =]
theorem coe_hermitianBasisElement (N : ℕ) (m : Fin (N * N)) :
    (hermitianBasisElement N m : Matrix (Fin N) (Fin N) ℂ) = hermitianBasisMatrix N m := by
  unfold hermitianBasisElement
  rfl

private theorem sort_upperTriangularIndices_two :
    (upperTriangularIndices 2).sort (· ≤ ·) = [0, 1, 3] := by
  have hu : upperTriangularIndices 2 = ([0, 1, 3] : List (Fin 4)).toFinset := by
    ext x
    fin_cases x <;> decide
  rw [hu]
  exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

private theorem sort_strictUpperTriangularIndices_two :
    (strictUpperTriangularIndices 2).sort (· ≤ ·) = [1] := by
  have hl : strictUpperTriangularIndices 2 = ([1] : List (Fin 4)).toFinset := by
    ext x
    fin_cases x <;> decide
  rw [hl]
  exact (List.toFinset_sort (· ≤ ·) (by decide)).mpr (by decide)

private theorem card_upperTriangularIndices_two :
    (upperTriangularIndices 2).card = 3 := by
  rw [← Finset.length_sort (· ≤ ·), sort_upperTriangularIndices_two]
  rfl

private theorem hermitianBasisIndexEquiv_symm_two_zero :
    (hermitianBasisIndexEquiv 2).symm 0 = Sum.inl ⟨(0, 0), by decide⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  have h1 :
      ((hermitianBasisIndexEquiv 2) (Sum.inl ⟨(0, 0), by decide⟩)).val =
        ((upperTriangularIndices 2).sort (· ≤ ·)).idxOf (finProdFinEquiv (0, 0)) := by
    simp [hermitianBasisIndexEquiv, upperSubtypeEquiv, Finset.orderIsoOfFin_symm_apply]
  rw [h1, sort_upperTriangularIndices_two]
  decide

private theorem hermitianBasisIndexEquiv_symm_two_one :
    (hermitianBasisIndexEquiv 2).symm 1 = Sum.inl ⟨(0, 1), by decide⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  have h1 :
      ((hermitianBasisIndexEquiv 2) (Sum.inl ⟨(0, 1), by decide⟩)).val =
        ((upperTriangularIndices 2).sort (· ≤ ·)).idxOf (finProdFinEquiv (0, 1)) := by
    simp [hermitianBasisIndexEquiv, upperSubtypeEquiv, Finset.orderIsoOfFin_symm_apply]
  rw [h1, sort_upperTriangularIndices_two]
  decide

private theorem hermitianBasisIndexEquiv_symm_two_two :
    (hermitianBasisIndexEquiv 2).symm 2 = Sum.inl ⟨(1, 1), by decide⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  have h1 :
      ((hermitianBasisIndexEquiv 2) (Sum.inl ⟨(1, 1), by decide⟩)).val =
        ((upperTriangularIndices 2).sort (· ≤ ·)).idxOf (finProdFinEquiv (1, 1)) := by
    simp [hermitianBasisIndexEquiv, upperSubtypeEquiv, Finset.orderIsoOfFin_symm_apply]
  rw [h1, sort_upperTriangularIndices_two]
  decide

private theorem hermitianBasisIndexEquiv_symm_two_three :
    (hermitianBasisIndexEquiv 2).symm 3 = Sum.inr ⟨(0, 1), by decide⟩ := by
  rw [Equiv.symm_apply_eq]
  apply Fin.ext
  have h1 :
      ((hermitianBasisIndexEquiv 2) (Sum.inr ⟨(0, 1), by decide⟩)).val =
        (upperTriangularIndices 2).card +
          ((strictUpperTriangularIndices 2).sort (· ≤ ·)).idxOf (finProdFinEquiv (0, 1)) := by
    simp [hermitianBasisIndexEquiv, strictUpperSubtypeEquiv, Finset.orderIsoOfFin_symm_apply]
  rw [h1, sort_strictUpperTriangularIndices_two, card_upperTriangularIndices_two]
  decide

/-- For `N = 2`, the `0`-th Hermitian basis matrix is `diag(1, 0)`. -/
theorem hermitianBasisMatrix_fin_two_zero :
    hermitianBasisMatrix 2 0 = Matrix.of ![![1, 0], ![0, 0]] := by
  rw [hermitianBasisMatrix, hermitianBasisIndexEquiv_symm_two_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianBasisMatrixRaw]

/-- For `N = 2`, the `1`-st Hermitian basis matrix is `[[0, 1], [1, 0]]`. -/
theorem hermitianBasisMatrix_fin_two_one :
    hermitianBasisMatrix 2 1 = Matrix.of ![![0, 1], ![1, 0]] := by
  rw [hermitianBasisMatrix, hermitianBasisIndexEquiv_symm_two_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianBasisMatrixRaw]

/-- For `N = 2`, the `2`-nd Hermitian basis matrix is `diag(0, 1)`. -/
theorem hermitianBasisMatrix_fin_two_two :
    hermitianBasisMatrix 2 2 = Matrix.of ![![0, 0], ![0, 1]] := by
  rw [hermitianBasisMatrix, hermitianBasisIndexEquiv_symm_two_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianBasisMatrixRaw]

/-- For `N = 2`, the `3`-rd Hermitian basis matrix is `[[0, i], [-i, 0]]`. -/
theorem hermitianBasisMatrix_fin_two_three :
    hermitianBasisMatrix 2 3 = Matrix.of ![![0, Complex.I], ![-Complex.I, 0]] := by
  rw [hermitianBasisMatrix, hermitianBasisIndexEquiv_symm_two_three]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hermitianBasisMatrixRaw]

/-! ### Row-Major Vectorization, Basis Matrix `R`, and Inverse `R⁻¹` -/

/-- Row-major index equivalence `(q, r) ↦ q * N + r` between `Fin N × Fin N` and `Fin (N * N)`. -/
def vecIndexEquiv (N : ℕ) : Fin N × Fin N ≃ Fin (N * N) :=
  finProdFinEquiv

/-- Row-major vectorization of an `N × N` complex matrix as a `ℂ`-linear equivalence. -/
def vecMatrix {N : ℕ} : Matrix (Fin N) (Fin N) ℂ ≃ₗ[ℂ] (Fin (N * N) → ℂ) where
  toFun P k :=
    let qr := (vecIndexEquiv N).symm k
    P qr.1 qr.2
  invFun v := Matrix.of fun q r ↦ v (vecIndexEquiv N (q, r))
  left_inv P := by ext q r; simp
  right_inv v := by ext k; simp
  map_add' P Q := by ext k; simp
  map_smul' c P := by ext k; simp

/-- Applying `vecMatrix P` at row-major index `vecIndexEquiv N (q, r)` yields `P q r`. -/
@[simp, grind =]
theorem vecMatrix_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (q r : Fin N) :
    vecMatrix P (vecIndexEquiv N (q, r)) = P q r := by
  simp [vecMatrix]

/-- Applying `vecMatrix.symm v` at entry `(q, r)` yields `v (vecIndexEquiv N (q, r))`. -/
@[simp, grind =]
theorem vecMatrix_symm_apply {N : ℕ} (v : Fin (N * N) → ℂ) (q r : Fin N) :
    vecMatrix.symm v q r = v (vecIndexEquiv N (q, r)) := by
  unfold vecMatrix
  rfl

/-- Applying `vecMatrix P` at index `k` yields `P ((vecIndexEquiv N).symm k).1 ...`. -/
theorem vecMatrix_apply_symm {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (k : Fin (N * N)) :
    vecMatrix P k = P ((vecIndexEquiv N).symm k).1 ((vecIndexEquiv N).symm k).2 := by
  unfold vecMatrix
  rfl

/-- The `N^2 × N^2` complex matrix `R` whose columns are the vectorized Hermitian basis matrices:
`R_{(q,r), m} = B_{q, r, m}`. -/
def repMatrix (N : ℕ) : Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  Matrix.of fun row col ↦
    let qr := (vecIndexEquiv N).symm row
    hermitianBasisMatrix N col qr.1 qr.2

/-- Entrywise formula for `repMatrix N` at row-major index `vecIndexEquiv N (q, r)` and
column `m`. -/
@[simp, grind =]
theorem repMatrix_apply {N : ℕ} (q r : Fin N) (m : Fin (N * N)) :
    repMatrix N (vecIndexEquiv N (q, r)) m = hermitianBasisMatrix N m q r := by
  simp [repMatrix]

private def invRepMatrixRaw {N : ℕ} :
    ({p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) →
      Fin N × Fin N → ℂ
  | Sum.inl ⟨(q, r), _⟩, (i, j) =>
      if q = r then (if i = q ∧ j = q then 1 else 0)
      else (if (i = q ∧ j = r) ∨ (i = r ∧ j = q) then (1 / 2 : ℂ) else 0)
  | Sum.inr ⟨(q, r), _⟩, (i, j) =>
      if i = q ∧ j = r then -(Complex.I / 2)
      else if i = r ∧ j = q then Complex.I / 2
      else 0

/-- The explicit inverse `R⁻¹` of `repMatrix N`. -/
def invRepMatrix (N : ℕ) : Matrix (Fin (N * N)) (Fin (N * N)) ℂ :=
  Matrix.of fun row col ↦
    invRepMatrixRaw ((hermitianBasisIndexEquiv N).symm row) ((vecIndexEquiv N).symm col)

private theorem invRepMatrix_apply {N : ℕ} (m : Fin (N * N)) (r s : Fin N) :
    invRepMatrix N m (vecIndexEquiv N (r, s)) =
      invRepMatrixRaw ((hermitianBasisIndexEquiv N).symm m) (r, s) := by
  simp [invRepMatrix]

private theorem sum_invRepMatrixRaw_mul_entry {N : ℕ}
    (a : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2})
    (P : Matrix (Fin N) (Fin N) ℂ) :
    (∑ ij : Fin N × Fin N, invRepMatrixRaw a ij * P ij.1 ij.2) =
      match a with
      | Sum.inl ⟨(q, r), _⟩ =>
          if q = r then P q q else (1 / 2 : ℂ) * (P q r + P r q)
      | Sum.inr ⟨(q, r), _⟩ =>
          -(Complex.I / 2) * P q r + (Complex.I / 2) * P r q := by
  rcases a with ⟨⟨q, r⟩, hqr⟩ | ⟨⟨q, r⟩, hqr⟩
  · dsimp only [invRepMatrixRaw]
    split_ifs with hdiag
    · subst hdiag
      have hterm : ∀ ij : Fin N × Fin N,
          (if ij.1 = q ∧ ij.2 = q then (1 : ℂ) else 0) * P ij.1 ij.2 =
            if ij = (q, q) then P q q else 0 := by
        intro ij
        rcases eq_or_ne ij (q, q) with rfl | hij
        · simp
        · have hnot : ¬ (ij.1 = q ∧ ij.2 = q) := fun ⟨h1, h2⟩ ↦ hij (Prod.ext h1 h2)
          simp [hij, hnot]
      simp [hterm]
    · have hne : (q, r) ≠ (r, q) := fun h ↦ hdiag (congrArg Prod.fst h)
      have hterm : ∀ ij : Fin N × Fin N,
          (if (ij.1 = q ∧ ij.2 = r) ∨ (ij.1 = r ∧ ij.2 = q) then (1 / 2 : ℂ) else 0) * P ij.1 ij.2 =
            (if ij = (q, r) then (1 / 2 : ℂ) * P q r else 0) +
              (if ij = (r, q) then (1 / 2 : ℂ) * P r q else 0) := by
        intro ij
        rcases eq_or_ne ij (q, r) with rfl | h1
        · simp [hne]
        · rcases eq_or_ne ij (r, q) with rfl | h2
          · simp [hne.symm]
          · have hnot : ¬ ((ij.1 = q ∧ ij.2 = r) ∨ (ij.1 = r ∧ ij.2 = q)) := by
              rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
              · exact h1 (Prod.ext ha hb)
              · exact h2 (Prod.ext ha hb)
            simp [h1, h2, hnot]
      simp_rw [hterm, Finset.sum_add_distrib]
      simp [mul_add]
  · have hdiag : q ≠ r := ne_of_lt hqr
    have hne : (q, r) ≠ (r, q) := fun h ↦ hdiag (congrArg Prod.fst h)
    have hterm : ∀ ij : Fin N × Fin N,
        invRepMatrixRaw (Sum.inr ⟨(q, r), hqr⟩) ij * P ij.1 ij.2 =
          (if ij = (q, r) then -(Complex.I / 2) * P q r else 0) +
            (if ij = (r, q) then (Complex.I / 2) * P r q else 0) := by
      intro ij
      dsimp only [invRepMatrixRaw]
      rcases eq_or_ne ij (q, r) with rfl | h1
      · simp [hdiag]
      · rcases eq_or_ne ij (r, q) with rfl | h2
        · simp [hdiag.symm]
        · have hnot1 : ¬ (ij.1 = q ∧ ij.2 = r) := fun ⟨ha, hb⟩ ↦ h1 (Prod.ext ha hb)
          have hnot2 : ¬ (ij.1 = r ∧ ij.2 = q) := fun ⟨ha, hb⟩ ↦ h2 (Prod.ext ha hb)
          simp [h1, h2, hnot1, hnot2]
    simp_rw [hterm, Finset.sum_add_distrib]
    simp

private theorem hermitianBasisMatrixRaw_apply {N : ℕ}
    (a : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2})
    (i j : Fin N) :
    hermitianBasisMatrixRaw a i j =
      match a with
      | Sum.inl ⟨(q, r), _⟩ =>
          if q = r then (if q = i ∧ q = j then 1 else 0)
          else (if q = i ∧ r = j then 1 else 0) + (if r = i ∧ q = j then 1 else 0)
      | Sum.inr ⟨(q, r), _⟩ =>
          (if q = i ∧ r = j then Complex.I else 0) +
            (if r = i ∧ q = j then -Complex.I else 0) := by
  rcases a with ⟨⟨q, r⟩, _⟩ | ⟨⟨q, r⟩, _⟩
  · dsimp only [hermitianBasisMatrixRaw]
    by_cases hqr : q = r
    · simp only [hqr, ↓reduceIte, Matrix.single_apply]
    · simp only [hqr, ↓reduceIte, Matrix.add_apply, Matrix.single_apply]
  · dsimp only [hermitianBasisMatrixRaw]
    rw [Matrix.add_apply, Matrix.single_apply, Matrix.single_apply]

private theorem sum_invRepMatrixRaw_mul_hermitianBasisMatrixRaw {N : ℕ}
    (a₁ a₂ : {p : Fin N × Fin N // p.1 ≤ p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) :
    (∑ ij : Fin N × Fin N, invRepMatrixRaw a₁ ij * hermitianBasisMatrixRaw a₂ ij.1 ij.2) =
      if a₁ = a₂ then 1 else 0 := by
  rw [sum_invRepMatrixRaw_mul_entry]
  rcases a₁ with ⟨⟨q₁, r₁⟩, h₁⟩ | ⟨⟨q₁, r₁⟩, h₁⟩ <;>
    rcases a₂ with ⟨⟨q₂, r₂⟩, h₂⟩ | ⟨⟨q₂, r₂⟩, h₂⟩ <;>
    simp_rw [hermitianBasisMatrixRaw_apply]
  · simp only [Sum.inl.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    split_ifs <;>
      first
      | (exfalso; simp only [Fin.ext_iff, Fin.le_def] at *; omega)
      | norm_num
  · simp only [reduceCtorEq, ↓reduceIte]
    split_ifs <;>
      first
      | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *; omega)
      | ring
  · simp only [reduceCtorEq, ↓reduceIte]
    split_ifs <;>
      first
      | (exfalso; simp only [Fin.ext_iff, Fin.lt_def, Fin.le_def] at *; omega)
      | ring
  · simp only [Sum.inr.injEq, Subtype.mk.injEq, Prod.mk.injEq]
    split_ifs <;>
      first
      | (exfalso; simp only [Fin.ext_iff, Fin.lt_def] at *; omega)
      | norm_num [Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.neg_re, Complex.neg_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.zero_re,
          Complex.zero_im]

/-- Left inverse property `R⁻¹ * R = 1`. -/
theorem invRepMatrix_mul_repMatrix (N : ℕ) : invRepMatrix N * repMatrix N = 1 := by
  ext row col
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      (∑ k : Fin (N * N), invRepMatrix N row k * repMatrix N k col) =
        ∑ ij : Fin N × Fin N,
          invRepMatrixRaw ((hermitianBasisIndexEquiv N).symm row) ij *
            hermitianBasisMatrixRaw ((hermitianBasisIndexEquiv N).symm col) ij.1 ij.2 := by
    refine Fintype.sum_equiv (vecIndexEquiv N).symm _ _ fun k ↦ ?_
    simp [invRepMatrix, repMatrix, hermitianBasisMatrix]
  rw [hsum, sum_invRepMatrixRaw_mul_hermitianBasisMatrixRaw]
  simp

/-- Right inverse property `R * R⁻¹ = 1`. -/
theorem repMatrix_mul_invRepMatrix (N : ℕ) : repMatrix N * invRepMatrix N = 1 := by
  have hleft : invRepMatrix N * repMatrix N = 1 := invRepMatrix_mul_repMatrix N
  have hdet : IsUnit (repMatrix N).det := Matrix.isUnit_det_of_left_inverse hleft
  have hinv : invRepMatrix N = (repMatrix N)⁻¹ := by
    calc
      invRepMatrix N = invRepMatrix N * (repMatrix N * (repMatrix N)⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
      _ = (invRepMatrix N * repMatrix N) * (repMatrix N)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = (repMatrix N)⁻¹ := by rw [hleft, Matrix.one_mul]
  rw [hinv, Matrix.mul_nonsing_inv _ hdet]

/-- The basis transformation matrix `repMatrix N` is invertible (`IsUnit`). -/
theorem isUnit_repMatrix (N : ℕ) : IsUnit (repMatrix N) :=
  ⟨⟨repMatrix N, invRepMatrix N, repMatrix_mul_invRepMatrix N, invRepMatrix_mul_repMatrix N⟩, rfl⟩

/-! ### Inverse Vectorization `unvec` and Linear Isomorphisms -/

/-- Real coordinate vector `unvec(P) := Re(R⁻¹ vec(P)) ∈ Fin (N * N) → ℝ` of a matrix `P`. -/
def unvecMatrix {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : Fin (N * N) → ℝ :=
  fun m ↦ ((invRepMatrix N *ᵥ vecMatrix P) m).re

/-- Unfolding lemma for `unvecMatrix`. -/
theorem unvecMatrix_def {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    unvecMatrix P = fun m ↦ ((invRepMatrix N *ᵥ vecMatrix P) m).re := by
  unfold unvecMatrix
  rfl

/-- Euclidean space coordinate vector `unvecEuclidean P ∈ EuclideanSpace ℝ (Fin (N * N))`. -/
def unvecEuclidean {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) : EuclideanSpace ℝ (Fin (N * N)) :=
  WithLp.toLp 2 (unvecMatrix P)

/-- Coordinate evaluation of `unvecEuclidean P` at index `m`. -/
@[simp, grind =]
theorem unvecEuclidean_apply {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) (m : Fin (N * N)) :
    unvecEuclidean P m = unvecMatrix P m := by
  unfold unvecEuclidean
  rfl

private theorem invRepMatrix_mulVec_vecMatrix_eq_raw {N : ℕ}
    (P : Matrix (Fin N) (Fin N) ℂ) (m : Fin (N * N)) :
    (invRepMatrix N *ᵥ vecMatrix P) m =
      ∑ ij : Fin N × Fin N,
        invRepMatrixRaw ((hermitianBasisIndexEquiv N).symm m) ij * P ij.1 ij.2 := by
  rw [Matrix.mulVec]
  refine Fintype.sum_equiv (vecIndexEquiv N).symm _ _ fun k ↦ ?_
  simp [invRepMatrix, vecMatrix]

private theorem invRepMatrix_mulVec_vecMatrix_im_eq_zero {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) (m : Fin (N * N)) :
    ((invRepMatrix N *ᵥ vecMatrix P) m).im = 0 := by
  rw [invRepMatrix_mulVec_vecMatrix_eq_raw, sum_invRepMatrixRaw_mul_entry]
  rcases (hermitianBasisIndexEquiv N).symm m with ⟨⟨q, r⟩, _⟩ | ⟨⟨q, r⟩, _⟩
  · dsimp only
    split_ifs
    · have hqq : star (P q q) = P q q := hP.apply q q
      simpa [Complex.star_def] using (Complex.conj_eq_iff_im.mp hqq)
    · have hrq : P r q = star (P q r) := (hP.apply r q).symm
      rw [hrq, Complex.star_def]
      simp [Complex.add_im, Complex.mul_im]
  · dsimp only
    have hrq : P r q = star (P q r) := (hP.apply r q).symm
    rw [hrq, Complex.star_def]
    simp [Complex.add_im, Complex.mul_im]

/-- For any Hermitian matrix `P`, the real coordinate vector `unvecMatrix P` coerced to `ℂ`
equals `invRepMatrix N *ᵥ vecMatrix P`. -/
theorem ofReal_unvecMatrix_eq_invRepMatrix_mulVec {N : ℕ}
    {P : Matrix (Fin N) (Fin N) ℂ} (hP : P.IsHermitian) :
    (Complex.ofReal ∘ unvecMatrix P) = invRepMatrix N *ᵥ vecMatrix P := by
  ext m
  simp only [Function.comp_apply, unvecMatrix]
  exact Complex.ext rfl (invRepMatrix_mulVec_vecMatrix_im_eq_zero hP m).symm

/-- For every Hermitian matrix `P`, `vec(P) = R *ᵥ unvec(P)`. -/
theorem vecMatrix_eq_repMatrix_mulVec {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.IsHermitian) :
    vecMatrix P = repMatrix N *ᵥ (Complex.ofReal ∘ unvecMatrix P) := by
  rw [ofReal_unvecMatrix_eq_invRepMatrix_mulVec hP, Matrix.mulVec_mulVec,
    repMatrix_mul_invRepMatrix, Matrix.one_mulVec]

private theorem vecMatrix_symm_repMatrix_mulVec {N : ℕ} (w : Fin (N * N) → ℂ) :
    vecMatrix.symm (repMatrix N *ᵥ w) =
      ∑ m : Fin (N * N), w m • hermitianBasisMatrix N m := by
  ext q r
  rw [vecMatrix_symm_apply, Matrix.mulVec]
  simp only [dotProduct, repMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

/-- Every complex Hermitian matrix `P` expands uniquely in the basis `hermitianBasisMatrix N`
with real coefficients `unvecMatrix P`. -/
theorem eq_sum_unvecMatrix_smul_basis {N : ℕ} {P : Matrix (Fin N) (Fin N) ℂ}
    (hP : P.IsHermitian) :
    P = ∑ m : Fin (N * N), (unvecMatrix P m : ℂ) • hermitianBasisMatrix N m := by
  have hvec := congrArg vecMatrix.symm (vecMatrix_eq_repMatrix_mulVec hP)
  simpa [vecMatrix_symm_repMatrix_mulVec] using hvec

/-- Applying `unvecMatrix` to a real linear combination of the Hermitian basis matrices recovers
the coefficient vector `p`. -/
theorem unvecMatrix_sum_smul_basis (N : ℕ) (p : Fin (N * N) → ℝ) :
    unvecMatrix (∑ m : Fin (N * N), (p m : ℂ) • hermitianBasisMatrix N m) = p := by
  have hvec :
      vecMatrix (∑ m : Fin (N * N), (p m : ℂ) • hermitianBasisMatrix N m) =
        repMatrix N *ᵥ (fun m ↦ (p m : ℂ)) := by
    rw [← vecMatrix_symm_repMatrix_mulVec (fun m ↦ (p m : ℂ)), vecMatrix.apply_symm_apply]
  ext m
  simp only [unvecMatrix, hvec, Matrix.mulVec_mulVec, invRepMatrix_mul_repMatrix,
    Matrix.one_mulVec, Complex.ofReal_re]

private theorem isHermitian_sum_smul_basis (N : ℕ) (p : Fin (N * N) → ℝ) :
    (∑ m : Fin (N * N), (p m : ℂ) • hermitianBasisMatrix N m).IsHermitian := by
  refine Finset.sum_induction _ (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M.IsHermitian)
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun m _ ↦ ?_
  exact (isHermitian_hermitianBasisMatrix N m).smul (Complex.conj_ofReal (p m))

/-- `unvecMatrix` distributes over matrix addition. -/
theorem unvecMatrix_add {N : ℕ} (P Q : Matrix (Fin N) (Fin N) ℂ) :
    unvecMatrix (P + Q) = unvecMatrix P + unvecMatrix Q := by
  ext m
  simp only [unvecMatrix, map_add, Matrix.mulVec_add, Pi.add_apply, Complex.add_re]

/-- `unvecMatrix` commutes with multiplication by coerced real scalars. -/
theorem unvecMatrix_smul_real {N : ℕ} (c : ℝ) (P : Matrix (Fin N) (Fin N) ℂ) :
    unvecMatrix ((c : ℂ) • P) = c • unvecMatrix P := by
  ext m
  simp only [unvecMatrix, map_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
    Complex.re_ofReal_mul]

/-- `ℝ`-linear equivalence between `HermitianMatrix N` and coordinate vectors `Fin (N * N) → ℝ`. -/
def hermitianRealEquiv (N : ℕ) : HermitianMatrix N ≃ₗ[ℝ] (Fin (N * N) → ℝ) where
  toFun P := unvecMatrix (P : Matrix (Fin N) (Fin N) ℂ)
  invFun p :=
    ⟨∑ m : Fin (N * N), (p m : ℂ) • hermitianBasisMatrix N m, isHermitian_sum_smul_basis N p⟩
  left_inv P := Subtype.ext (eq_sum_unvecMatrix_smul_basis (isHermitian_coe P)).symm
  right_inv p := unvecMatrix_sum_smul_basis N p
  map_add' P Q :=
    (congrArg unvecMatrix (coe_hermitianMatrix_add P Q)).trans
      (unvecMatrix_add (P : Matrix (Fin N) (Fin N) ℂ) (Q : Matrix (Fin N) (Fin N) ℂ))
  map_smul' c P :=
    (congrArg unvecMatrix (coe_hermitianMatrix_smul c P)).trans
      (unvecMatrix_smul_real c (P : Matrix (Fin N) (Fin N) ℂ))

/-- Applying `hermitianRealEquiv N` to `P` gives `unvecMatrix P`. -/
@[simp, grind =]
theorem hermitianRealEquiv_apply (N : ℕ) (P : HermitianMatrix N) :
    hermitianRealEquiv N P = unvecMatrix (P : Matrix (Fin N) (Fin N) ℂ) := by
  unfold hermitianRealEquiv
  rfl

/-- Applying `(hermitianRealEquiv N).symm` to `p` gives the basis expansion. -/
@[simp, grind =]
theorem hermitianRealEquiv_symm_apply (N : ℕ) (p : Fin (N * N) → ℝ) :
    ((hermitianRealEquiv N).symm p : Matrix (Fin N) (Fin N) ℂ) =
      ∑ m : Fin (N * N), (p m : ℂ) • hermitianBasisMatrix N m := by
  unfold hermitianRealEquiv
  rfl

/-- `ℝ`-linear equivalence between `HermitianMatrix N` and `EuclideanSpace ℝ (Fin (N * N))`. -/
def hermitianEuclideanEquiv (N : ℕ) :
    HermitianMatrix N ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (N * N)) :=
  (hermitianRealEquiv N).trans (WithLp.linearEquiv 2 ℝ (Fin (N * N) → ℝ)).symm

/-- Applying `hermitianEuclideanEquiv N` to `P` gives `unvecEuclidean P`. -/
@[simp, grind =]
theorem hermitianEuclideanEquiv_apply (N : ℕ) (P : HermitianMatrix N) :
    hermitianEuclideanEquiv N P = unvecEuclidean (P : Matrix (Fin N) (Fin N) ℂ) := by
  unfold hermitianEuclideanEquiv unvecEuclidean
  rw [LinearEquiv.trans_apply, hermitianRealEquiv_apply]
  rfl

/-- Applying `(hermitianEuclideanEquiv N).symm` to `p` gives the basis expansion. -/
@[simp, grind =]
theorem hermitianEuclideanEquiv_symm_apply (N : ℕ) (p : EuclideanSpace ℝ (Fin (N * N))) :
    ((hermitianEuclideanEquiv N).symm p : Matrix (Fin N) (Fin N) ℂ) =
      ∑ m : Fin (N * N), (p m : ℂ) • hermitianBasisMatrix N m := by
  unfold hermitianEuclideanEquiv
  rw [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.symm_symm]
  exact hermitianRealEquiv_symm_apply N p.ofLp

/-- The real vector space `HermitianMatrix N` has dimension `N * N`. -/
theorem finrank_hermitianMatrix (N : ℕ) :
    Module.finrank ℝ (HermitianMatrix N) = N * N := by
  rw [(hermitianRealEquiv N).finrank_eq, Module.finrank_fin_fun]

private theorem re_half_add_conj (z : ℂ) :
    ((1 / 2 : ℂ) * (z + star z)).re = z.re := by
  simp only [Complex.star_def, Complex.add_re, Complex.conj_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
  ring

private theorem re_half_add_hermPart (z w : ℂ) :
    ((1 / 2 : ℂ) * ((1 / 2 : ℂ) * (z + star w) + (1 / 2 : ℂ) * (w + star z))).re =
      ((1 / 2 : ℂ) * (z + w)).re := by
  simp only [Complex.star_def, Complex.add_re, Complex.conj_re, Complex.mul_re,
    Complex.div_ofNat_re, Complex.one_re, Complex.div_ofNat_im, Complex.one_im]
  ring

private theorem re_skew_hermPart (z w : ℂ) :
    (-(Complex.I / 2) * ((1 / 2 : ℂ) * (z + star w)) +
      (Complex.I / 2) * ((1 / 2 : ℂ) * (w + star z))).re =
      (-(Complex.I / 2) * z + (Complex.I / 2) * w).re := by
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im]
  ring

/-- `unvecMatrix` depends only on the Hermitian part `(1 / 2) • (P + Pᴴ)` of a complex matrix. -/
theorem unvecMatrix_hermitianPart {N : ℕ} (P : Matrix (Fin N) (Fin N) ℂ) :
    unvecMatrix ((1 / 2 : ℂ) • (P + Pᴴ)) = unvecMatrix P := by
  ext m
  rw [unvecMatrix, unvecMatrix, invRepMatrix_mulVec_vecMatrix_eq_raw,
    invRepMatrix_mulVec_vecMatrix_eq_raw, sum_invRepMatrixRaw_mul_entry,
    sum_invRepMatrixRaw_mul_entry]
  rcases (hermitianBasisIndexEquiv N).symm m with ⟨⟨q, r⟩, _⟩ | ⟨⟨q, r⟩, _⟩
  · dsimp only
    split_ifs
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      exact re_half_add_conj (P q q)
    · simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
      exact re_half_add_hermPart (P q r) (P r q)
  · dsimp only
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.conjTranspose_apply, smul_eq_mul]
    exact re_skew_hermPart (P q r) (P r q)

/-- For every Hermitian matrix `H`, `unvecMatrix (Complex.I • H) = 0`. -/
theorem unvecMatrix_I_smul_hermitian {N : ℕ} {H : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) :
    unvecMatrix (Complex.I • H) = 0 := by
  rw [← unvecMatrix_hermitianPart (Complex.I • H)]
  have hskew : Complex.I • H + (Complex.I • H)ᴴ = 0 := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul,
      add_neg_cancel]
  rw [hskew, smul_zero]
  ext m
  simp [unvecMatrix]

end Papers.arxiv_2412_03672
