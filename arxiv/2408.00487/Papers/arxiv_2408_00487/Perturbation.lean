module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón Kojakhmetov, "On the Eigenvalues of Graphs with Mixed
Algebraic Structure", arXiv:2408.00487 (staged source dated 2024-08-01),
https://arxiv.org/abs/2408.00487v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2408_00487.MixedMatrix

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Variational Eigenvalue Bounds and Persistence of Positive Eigenvalues

This module formalizes the variational spectral machinery and Proposition 3
(`\label{prop:positive_stay_positive}`, Section 2.1, `sections/definitions.tex`) of Riccardo
Bonetto and Hildeberto Jardón Kojakhmetov, *On the Eigenvalues of Graphs with Mixed Algebraic
Structure* (`arXiv:2408.00487`), establishing:

1. Entrywise and bilinear bounds on the adjacency quadratic form, together with spectral
   expansions of quadratic forms and inner products in the orthonormal eigenbasis of a real
   Hermitian matrix.
2. The coordinate-filtered eigenspace `eigenCoordSubmodule`, its dimension formula, and
   restricted quadratic-form and Parseval identities, yielding variational subspace bounds for
   `posEigenCount` and `negEigenCount`.
3. Proposition 3: for a graph `G` on `n` vertices with `r`
   connected components and `|ε|` sufficiently small, `mixedMatrix G H ε` has at least `n - r`
   strictly positive eigenvalues.

## Main declarations

* `quadraticForm_eq_sum_eigenvalues`, `dotProduct_self_eq_sum_eigenCoords`: spectral and Parseval
  expansions in the orthonormal eigenbasis of a real Hermitian matrix `Q`.
* `eigenCoordSubmodule`, `finrank_eigenCoordSubmodule`, `quadraticForm_eigenCoordSubmodule`,
  `dotProduct_self_eigenCoordSubmodule`: subspace of vectors supported on eigen-coordinates
  satisfying `P`, its `finrank`, and restricted quadratic-form and norm expansions.
* `posEigenCount_ge_finrank_of_pos`, `negEigenCount_add_finrank_le_of_nonneg`: variational
  subspace eigenvalue-counting bounds.
* `posEigenCount_lapMatrix`, `exists_pos_eigenspace_lower_bound`: positive eigenvalue count and
  strictly positive lower bound of `G.lapMatrix ℝ` on its `(n - r)`-dimensional positive
  eigenspace.
* `posEigenCount_mixedMatrix_ge_of_small`: Proposition 3 (`n - r ≤ posEigenCount`).

## Source correspondence

- `arXiv:2408.00487`, Section 2.1 (`\label{sec:perturbations}`, `sections/definitions.tex`):
  - Proposition 3:
    `posEigenCount_mixedMatrix_ge_of_small`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_00487

open Finset Matrix SimpleGraph

section VariationalBounds

variable {V : Type*} [Fintype V]

/-- For a non-zero vector `x : V → ℝ`, `0 < x ⬝ᵥ x`. -/
theorem dotProduct_self_pos {x : V → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hnonneg : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  refine lt_of_le_of_ne hnonneg ?_
  intro heq
  apply hx
  ext i
  have hzero : x i * x i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (x j)).mp heq.symm i
      (Finset.mem_univ i)
  exact mul_self_eq_zero.mp hzero

/-- Entrywise bound on the adjacency quadratic form: `|x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)| ≤
(Fintype.card V : ℝ) * (x ⬝ᵥ x)`. -/
theorem abs_dotProduct_adjMatrix_mulVec_le
    (H : SimpleGraph V) [DecidableRel H.Adj] (x : V → ℝ) :
    |x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)| ≤ (Fintype.card V : ℝ) * (x ⬝ᵥ x) := by
  calc
    |x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)|
        = |∑ i : V, ∑ j : V, x i * (H.adjMatrix ℝ i j * x j)| := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : V, ∑ j : V, |x i * (H.adjMatrix ℝ i j * x j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : V, ∑ j : V, |x i| * |x j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hadj : |H.adjMatrix ℝ i j| ≤ 1 := by
            by_cases h : H.Adj i j <;> simp [adjMatrix_apply, h]
          calc
            |x i| * (|H.adjMatrix ℝ i j| * |x j|)
                ≤ |x i| * (1 * |x j|) := by gcongr
            _ = |x i| * |x j| := by ring
    _ ≤ ∑ i : V, ∑ j : V, (x i ^ 2 + x j ^ 2) / 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hsq : 0 ≤ (|x i| - |x j|) ^ 2 := sq_nonneg _
          have habs : |x i| ^ 2 = x i ^ 2 := sq_abs (x i)
          have habs' : |x j| ^ 2 = x j ^ 2 := sq_abs (x j)
          linarith
    _ = (Fintype.card V : ℝ) * (x ⬝ᵥ x) := by
          simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, dotProduct, sq]
          simp only [mul_assoc, ← Finset.mul_sum]
          ring

/-- Bilinear entrywise bound on the adjacency form: `|x ⬝ᵥ (H.adjMatrix ℝ *ᵥ y)| ≤
(Fintype.card V : ℝ) * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y)`. -/
theorem abs_dotProduct_adjMatrix_mulVec_bilin_le
    (H : SimpleGraph V) [DecidableRel H.Adj] (x y : V → ℝ) :
    |x ⬝ᵥ (H.adjMatrix ℝ *ᵥ y)| ≤
      (Fintype.card V : ℝ) * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  have hx0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
  have hy0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
  have hsum_x : (∑ i : V, |x i|) ≤ Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (x ⬝ᵥ x) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset V)
      (fun _ ↦ (1 : ℝ)) (fun i ↦ |x i|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hdot : (∑ i : V, x i ^ 2) = x ⬝ᵥ x := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ sq (x i)
    rwa [hdot] at hcs
  have hsum_y : (∑ j : V, |y j|) ≤ Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (y ⬝ᵥ y) := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset V)
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |y j|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hdot : (∑ j : V, y j ^ 2) = y ⬝ᵥ y := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ sq (y j)
    rwa [hdot] at hcs
  calc
    |x ⬝ᵥ (H.adjMatrix ℝ *ᵥ y)|
        = |∑ i : V, ∑ j : V, x i * (H.adjMatrix ℝ i j * y j)| := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : V, ∑ j : V, |x i * (H.adjMatrix ℝ i j * y j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : V, ∑ j : V, |x i| * |y j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul, abs_mul]
          have hadj : |H.adjMatrix ℝ i j| ≤ 1 := by
            by_cases h : H.Adj i j <;> simp [adjMatrix_apply, h]
          calc
            |x i| * (|H.adjMatrix ℝ i j| * |y j|)
                ≤ |x i| * (1 * |y j|) := by gcongr
            _ = |x i| * |y j| := by ring
    _ = (∑ i : V, |x i|) * (∑ j : V, |y j|) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
    _ ≤ (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (x ⬝ᵥ x)) *
          (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (y ⬝ᵥ y)) := by
          gcongr
    _ = (Real.sqrt (Fintype.card V : ℝ) * Real.sqrt (Fintype.card V : ℝ)) *
          Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by ring
    _ = (Fintype.card V : ℝ) * Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

variable [DecidableEq V]

/-- Spectral expansion of the quadratic form `x ⬝ᵥ (Q *ᵥ x)` in the orthonormal eigenbasis of a
real Hermitian matrix `Q`. -/
theorem quadraticForm_eq_sum_eigenvalues {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ (Q *ᵥ x) =
      ∑ i : V, hQ.eigenvalues i * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 := by
  have hspec : Q = (hQ.eigenvectorUnitary : Matrix V V ℝ) * diagonal hQ.eigenvalues *
      (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ := by
    simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hQ.spectral_theorem
  calc
    x ⬝ᵥ (Q *ᵥ x)
        = x ⬝ᵥ (((hQ.eigenvectorUnitary : Matrix V V ℝ) * diagonal hQ.eigenvalues *
            (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ) *ᵥ x) := by
          conv_lhs => rw [hspec]
    _ = x ⬝ᵥ ((hQ.eigenvectorUnitary : Matrix V V ℝ) *ᵥ
          (diagonal hQ.eigenvalues *ᵥ ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x))) := by
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    _ = (x ᵥ* (hQ.eigenvectorUnitary : Matrix V V ℝ)) ⬝ᵥ
          (diagonal hQ.eigenvalues *ᵥ ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x)) := by
          rw [Matrix.dotProduct_mulVec]
    _ = ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) ⬝ᵥ
          (diagonal hQ.eigenvalues *ᵥ ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x)) := by
          rw [Matrix.mulVec_transpose]
    _ = ∑ i : V, ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i *
          (hQ.eigenvalues i * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i) := by
          simp [dotProduct, Matrix.mulVec_diagonal]
    _ = ∑ i : V, hQ.eigenvalues i * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring

/-- Parseval identity in the orthonormal eigenbasis of a real Hermitian matrix `Q`. -/
theorem dotProduct_self_eq_sum_eigenCoords {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (x : V → ℝ) :
    x ⬝ᵥ x = ∑ i : V, ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 := by
  have hUU : (hQ.eigenvectorUnitary : Matrix V V ℝ) *
      (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  calc
    x ⬝ᵥ x = x ⬝ᵥ (((hQ.eigenvectorUnitary : Matrix V V ℝ) *
        (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ) *ᵥ x) := by
          rw [hUU, Matrix.one_mulVec]
    _ = x ⬝ᵥ ((hQ.eigenvectorUnitary : Matrix V V ℝ) *ᵥ
          ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x)) := by
          rw [Matrix.mulVec_mulVec]
    _ = (x ᵥ* (hQ.eigenvectorUnitary : Matrix V V ℝ)) ⬝ᵥ
          ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) := by
          rw [Matrix.dotProduct_mulVec]
    _ = ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) ⬝ᵥ
          ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) := by
          rw [Matrix.mulVec_transpose]
    _ = ∑ i : V, ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ (sq _).symm

/-- Coordinate vector `(Uᵀ *ᵥ x)` vanishes iff `x = 0` for the eigenvector unitary `U`. -/
theorem eigenvectorUnitary_transpose_mulVec_eq_zero_iff
    {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (x : V → ℝ) :
    (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x = 0 ↔ x = 0 := by
  have hUU : (hQ.eigenvectorUnitary : Matrix V V ℝ) *
      (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  calc
    x = (1 : Matrix V V ℝ) *ᵥ x := (Matrix.one_mulVec x).symm
    _ = ((hQ.eigenvectorUnitary : Matrix V V ℝ) *
          (hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ) *ᵥ x := by rw [hUU]
    _ = (hQ.eigenvectorUnitary : Matrix V V ℝ) *ᵥ
          ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h, Matrix.mulVec_zero]

/-- Subspace of vectors `x : V → ℝ` whose eigenbasis coordinates vanish outside
`{i : V | P i}`. -/
noncomputable def eigenCoordSubmodule {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (P : V → Prop) :
    Submodule ℝ (V → ℝ) where
  carrier := {x | ∀ i : V, ¬P i → ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i = 0}
  add_mem' {x y} hx hy i hi := by simp [Matrix.mulVec_add, hx i hi, hy i hi]
  zero_mem' _ _ := by simp
  smul_mem' c {x} hx i hi := by simp [Matrix.mulVec_smul, hx i hi]

/-- Unfolding identity for `eigenCoordSubmodule`. -/
theorem eigenCoordSubmodule_def {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (P : V → Prop) :
    (eigenCoordSubmodule hQ P : Set (V → ℝ)) =
      {x | ∀ i : V, ¬P i → ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i = 0} := by
  rfl

/-- Membership characterization for `eigenCoordSubmodule`. -/
@[simp, grind =]
theorem mem_eigenCoordSubmodule_iff {Q : Matrix V V ℝ} {hQ : Q.IsHermitian} {P : V → Prop}
    {x : V → ℝ} :
    x ∈ eigenCoordSubmodule hQ P ↔
      ∀ i : V, ¬P i → ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i = 0 := by
  rfl

/-- Dimension formula for `eigenCoordSubmodule`: its `finrank` equals
`(Finset.univ.filter P).card`. -/
theorem finrank_eigenCoordSubmodule {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (P : V → Prop)
    [DecidablePred P] :
    Module.finrank ℝ (eigenCoordSubmodule hQ P) = (Finset.univ.filter P).card := by
  let U : Matrix V V ℝ := hQ.eigenvectorUnitary
  have hUUt : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hQ.eigenvectorUnitary
  have hUtU : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  let e : eigenCoordSubmodule hQ P ≃ₗ[ℝ] ({i : V // P i} → ℝ) :=
    { toFun := fun x i ↦ (Uᵀ *ᵥ (x : V → ℝ)) i.1
      map_add' := fun x y ↦ by ext i; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by ext i; simp [Matrix.mulVec_smul]
      invFun := fun y ↦
        ⟨U *ᵥ fun i ↦ if hi : P i then y ⟨i, hi⟩ else 0, by
          intro i hi
          change (Uᵀ *ᵥ (U *ᵥ fun j ↦ if hj : P j then y ⟨j, hj⟩ else 0)) i = 0
          rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
          simp [hi]⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        calc
          U *ᵥ (fun i ↦ if hi : P i then (Uᵀ *ᵥ (x : V → ℝ)) i else 0)
              = U *ᵥ (Uᵀ *ᵥ (x : V → ℝ)) := by
                congr 1; ext i
                split_ifs with hi
                · rfl
                · exact (x.2 i hi).symm
          _ = (U * Uᵀ) *ᵥ (x : V → ℝ) := by rw [Matrix.mulVec_mulVec]
          _ = (x : V → ℝ) := by rw [hUUt, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        ext i
        dsimp
        rw [Matrix.mulVec_mulVec, hUtU, Matrix.one_mulVec]
        simp [i.2] }
  rw [LinearEquiv.finrank_eq e, Module.finrank_pi, Fintype.card_subtype]

/-- Restricted spectral expansion of `x ⬝ᵥ (Q *ᵥ x)` on `eigenCoordSubmodule hQ P`. -/
theorem quadraticForm_eigenCoordSubmodule {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (P : V → Prop)
    [DecidablePred P] {x : V → ℝ} (hx : x ∈ eigenCoordSubmodule hQ P) :
    x ⬝ᵥ (Q *ᵥ x) =
      ∑ i ∈ Finset.univ.filter P,
        hQ.eigenvalues i * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 := by
  rw [quadraticForm_eq_sum_eigenvalues hQ x]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnotP : ¬P i := fun hP ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
  rw [mem_eigenCoordSubmodule_iff.mp hx i hnotP]
  simp

/-- Restricted Parseval identity for `x ⬝ᵥ x` on `eigenCoordSubmodule hQ P`. -/
theorem dotProduct_self_eigenCoordSubmodule {Q : Matrix V V ℝ} (hQ : Q.IsHermitian) (P : V → Prop)
    [DecidablePred P] {x : V → ℝ} (hx : x ∈ eigenCoordSubmodule hQ P) :
    x ⬝ᵥ x =
      ∑ i ∈ Finset.univ.filter P, ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 := by
  rw [dotProduct_self_eq_sum_eigenCoords hQ x]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnotP : ¬P i := fun hP ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hP⟩)
  rw [mem_eigenCoordSubmodule_iff.mp hx i hnotP]
  simp

/-- If `Q` is strictly positive definite on a subspace `W ≤ (V → ℝ)`, then `Q` has at least
`Module.finrank ℝ W` strictly positive eigenvalues. -/
theorem posEigenCount_ge_finrank_of_pos {Q : Matrix V V ℝ} (hQ : Q.IsHermitian)
    (W : Submodule ℝ (V → ℝ)) (hpos : ∀ x ∈ W, x ≠ 0 → 0 < x ⬝ᵥ (Q *ᵥ x)) :
    Module.finrank ℝ W ≤ posEigenCount hQ := by
  let Wnonpos := eigenCoordSubmodule hQ fun i ↦ hQ.eigenvalues i ≤ 0
  have hdisj : Disjoint W Wnonpos := by
    rw [Submodule.disjoint_def]
    intro x hxW hxN
    by_contra hx0
    have hgt : 0 < x ⬝ᵥ (Q *ᵥ x) := hpos x hxW hx0
    have hle : x ⬝ᵥ (Q *ᵥ x) ≤ 0 := by
      rw [quadraticForm_eigenCoordSubmodule hQ _ hxN]
      exact Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2 (sq_nonneg _)
    linarith
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wnonpos
  have htop : Module.finrank ℝ ↥(W ⊔ Wnonpos) ≤ Fintype.card V :=
    (Submodule.finrank_le (W ⊔ Wnonpos)).trans_eq (Module.finrank_pi (R := ℝ))
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_eigenCoordSubmodule] at hsup
  have hcard := Finset.card_filter_add_card_filter_not
    (p := fun i : V ↦ hQ.eigenvalues i ≤ 0) (s := (Finset.univ : Finset V))
  have hnot : (Finset.univ : Finset V).filter (fun i ↦ ¬hQ.eigenvalues i ≤ 0) =
      Finset.univ.filter (fun i ↦ 0 < hQ.eigenvalues i) := by
    ext i; simp
  rw [hnot, Finset.card_univ, ← posEigenCount_def] at hcard
  omega

/-- If `Q` is positive semidefinite on a subspace `W ≤ (V → ℝ)`, then `Q` has at most
`Fintype.card V - Module.finrank ℝ W` strictly negative eigenvalues. -/
theorem negEigenCount_add_finrank_le_of_nonneg {Q : Matrix V V ℝ} (hQ : Q.IsHermitian)
    (W : Submodule ℝ (V → ℝ)) (hnonneg : ∀ x ∈ W, 0 ≤ x ⬝ᵥ (Q *ᵥ x)) :
    negEigenCount hQ + Module.finrank ℝ W ≤ Fintype.card V := by
  let Wneg := eigenCoordSubmodule hQ fun i ↦ hQ.eigenvalues i < 0
  have hdisj : Disjoint W Wneg := by
    rw [Submodule.disjoint_def]
    intro x hxW hxN
    have hq0 : x ⬝ᵥ (Q *ᵥ x) = 0 := by
      refine le_antisymm ?_ (hnonneg x hxW)
      rw [quadraticForm_eigenCoordSubmodule hQ _ hxN]
      exact Finset.sum_nonpos fun i hi ↦
        mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2.le (sq_nonneg _)
    rw [quadraticForm_eigenCoordSubmodule hQ _ hxN] at hq0
    have hnonpos : ∀ i ∈ Finset.univ.filter (fun j : V ↦ hQ.eigenvalues j < 0),
        hQ.eigenvalues i * ((hQ.eigenvectorUnitary : Matrix V V ℝ)ᵀ *ᵥ x) i ^ 2 ≤ 0 :=
      fun i hi ↦ mul_nonpos_of_nonpos_of_nonneg (Finset.mem_filter.mp hi).2.le (sq_nonneg _)
    refine (eigenvectorUnitary_transpose_mulVec_eq_zero_iff hQ x).mp ?_
    ext i
    by_cases hi : hQ.eigenvalues i < 0
    · have hterm := (Finset.sum_eq_zero_iff_of_nonpos hnonpos).mp hq0 i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hterm).resolve_left hi.ne)
    · exact mem_eigenCoordSubmodule_iff.mp hxN i hi
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq W Wneg
  have htop : Module.finrank ℝ ↥(W ⊔ Wneg) ≤ Fintype.card V :=
    (Submodule.finrank_le (W ⊔ Wneg)).trans_eq (Module.finrank_pi (R := ℝ))
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_eigenCoordSubmodule,
    ← negEigenCount_def] at hsup
  omega

end VariationalBounds

section Proposition3

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a simple graph `G` with `r = Fintype.card G.ConnectedComponent` connected components,
`G.lapMatrix ℝ` has `Fintype.card V - r` strictly positive eigenvalues. -/
theorem posEigenCount_lapMatrix (G : SimpleGraph V) [DecidableRel G.Adj] :
    posEigenCount (G.isHermitian_lapMatrix ℝ) =
      Fintype.card V - Fintype.card G.ConnectedComponent := by
  have hpsd : (G.lapMatrix ℝ).PosSemidef := SimpleGraph.posSemidef_lapMatrix ℝ G
  have hneg : negEigenCount (G.isHermitian_lapMatrix ℝ) = 0 :=
    (posSemidef_iff_negEigenCount_eq_zero (G.isHermitian_lapMatrix ℝ)).mp hpsd
  have hker_sum : (G.lapMatrix ℝ).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ))) = Fintype.card V := by
    change Module.finrank ℝ (LinearMap.range (Matrix.toLin' (G.lapMatrix ℝ))) +
      Module.finrank ℝ (LinearMap.ker (Matrix.toLin' (G.lapMatrix ℝ))) = Fintype.card V
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi]
  have hker := G.card_connectedComponent_eq_finrank_ker_toLin'_lapMatrix
  have hcard := card_eq_rank_add_zeroEigenCount (G.isHermitian_lapMatrix ℝ)
  have hpart := negEigenCount_add_zeroEigenCount_add_posEigenCount (G.isHermitian_lapMatrix ℝ)
  omega

/-- On the positive eigenspace `W` of `G.lapMatrix ℝ` (of dimension `n - r`), `G.lapMatrix ℝ`
is bounded below by a strictly positive constant `lamMin > 0`. -/
theorem exists_pos_eigenspace_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (lamMin : ℝ) (W : Submodule ℝ (V → ℝ)),
      0 < lamMin ∧
      Module.finrank ℝ W = Fintype.card V - Fintype.card G.ConnectedComponent ∧
      (∀ x ∈ W, lamMin * (x ⬝ᵥ x) ≤ x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x)) ∧
      (∀ x : V → ℝ, (∀ y : V → ℝ, G.lapMatrix ℝ *ᵥ y = 0 → y ⬝ᵥ x = 0) → x ∈ W) := by
  let hL := G.isHermitian_lapMatrix ℝ
  let W := eigenCoordSubmodule hL fun i ↦ 0 < hL.eigenvalues i
  have hfinrankW : Module.finrank ℝ W = Fintype.card V - Fintype.card G.ConnectedComponent := by
    rw [finrank_eigenCoordSubmodule, ← posEigenCount_def, posEigenCount_lapMatrix G]
  have horth : ∀ x : V → ℝ, (∀ y : V → ℝ, G.lapMatrix ℝ *ᵥ y = 0 → y ⬝ᵥ x = 0) → x ∈ W := by
    intro x hx
    rw [mem_eigenCoordSubmodule_iff]
    intro i hi
    have hnonneg : 0 ≤ hL.eigenvalues i :=
      (SimpleGraph.posSemidef_lapMatrix ℝ G).eigenvalues_nonneg i
    have heig0 : hL.eigenvalues i = 0 := le_antisymm (not_lt.mp hi) hnonneg
    let vi : V → ℝ := ⇑(hL.eigenvectorBasis i)
    have hvi : G.lapMatrix ℝ *ᵥ vi = 0 := by
      have hm := hL.mulVec_eigenvectorBasis i
      rw [heig0, zero_smul] at hm
      exact hm
    have hdot := hx vi hvi
    have hcol : ∀ v : V, vi v = (hL.eigenvectorUnitary : Matrix V V ℝ) v i := fun _ ↦ rfl
    simp only [Matrix.mulVec, dotProduct, hcol] at hdot ⊢
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hdot
    simp [Matrix.transpose_apply, mul_comm]
  by_cases hempty : (Finset.univ.filter fun i : V ↦ 0 < hL.eigenvalues i) = ∅
  · refine ⟨1, W, zero_lt_one, hfinrankW, fun x hxW ↦ ?_, horth⟩
    rw [dotProduct_self_eigenCoordSubmodule hL _ hxW, quadraticForm_eigenCoordSubmodule hL _ hxW,
      hempty]
    simp
  · have hne : (Finset.univ.filter fun i : V ↦ 0 < hL.eigenvalues i).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hempty
    set lamMin : ℝ := (Finset.univ.filter fun i : V ↦ 0 < hL.eigenvalues i).inf' hne
      fun i ↦ hL.eigenvalues i
    have hlamPos : 0 < lamMin :=
      (Finset.lt_inf'_iff hne).mpr fun i hi ↦ (Finset.mem_filter.mp hi).2
    refine ⟨lamMin, W, hlamPos, hfinrankW, fun x hxW ↦ ?_, horth⟩
    rw [dotProduct_self_eigenCoordSubmodule hL _ hxW, quadraticForm_eigenCoordSubmodule hL _ hxW,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ hi) (sq_nonneg _)

/-- Proposition 3: if `G` has `n = Fintype.card V`
vertices and `r = Fintype.card G.ConnectedComponent` connected components, then for all
sufficiently small `|ε|`, `mixedMatrix G H ε` has at least `n - r` strictly positive
eigenvalues. -/
theorem posEigenCount_mixedMatrix_ge_of_small
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| < ε₀ →
      Fintype.card V - Fintype.card G.ConnectedComponent ≤
        posEigenCount (isHermitian_mixedMatrix G H ε) := by
  obtain ⟨lamMin, W, hlamPos, hfinrankW, hLlower, _⟩ := exists_pos_eigenspace_lower_bound G
  refine ⟨lamMin / ((Fintype.card V : ℝ) + 1), by positivity, fun ε hε ↦ ?_⟩
  rw [← hfinrankW]
  refine posEigenCount_ge_finrank_of_pos (isHermitian_mixedMatrix G H ε) W fun x hxW hx0 ↦ ?_
  have hxx : 0 < x ⬝ᵥ x := dotProduct_self_pos hx0
  have hLpos := hLlower x hxW
  have hHbound := abs_dotProduct_adjMatrix_mulVec_le H x
  have hM : x ⬝ᵥ (mixedMatrix G H ε *ᵥ x) =
      x ⬝ᵥ (G.lapMatrix ℝ *ᵥ x) + ε * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) := by
    simp [mixedMatrix_def, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul]
  have habs : |ε * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x))| ≤ |ε| * ((Fintype.card V : ℝ) * (x ⬝ᵥ x)) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hHbound (abs_nonneg ε)
  have hstrict : |ε| * ((Fintype.card V : ℝ) * (x ⬝ᵥ x)) < lamMin * (x ⬝ᵥ x) := by
    have hcardlt : |ε| * (Fintype.card V : ℝ) < lamMin := by
      have hlt1 : |ε| * ((Fintype.card V : ℝ) + 1) < lamMin :=
        (lt_div_iff₀ (by positivity)).mp hε
      have hle2 : |ε| * (Fintype.card V : ℝ) ≤ |ε| * ((Fintype.card V : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg ε)
      linarith
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hcardlt hxx
  have hneg_lt : -(lamMin * (x ⬝ᵥ x)) < ε * (x ⬝ᵥ (H.adjMatrix ℝ *ᵥ x)) := by
    have h1 := (abs_le.mp habs).1
    linarith
  linarith

end Proposition3

end Papers.arxiv_2408_00487
