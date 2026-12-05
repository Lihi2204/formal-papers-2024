module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samapti Pratihar, K. C. Sivakumar, "Inverse
   $Z$-matrices with the bi-diagonal south-west structure", arXiv:2412.00003,
   https://arxiv.org/abs/2412.00003. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_00003/README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Connectivity
public import TauCeti.LinearAlgebra.Matrix.Minor
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Tactic.FinCases

/-!
# Full Matrices, Matrix Digraphs, BDSW Matrices, and Unipathicity

This module formalizes matrix digraphs, full matrices, bi-diagonal south-west (bdsw) matrices,
proper principal submatrix structure, and unipathicity, covering Section 1.1 (lines 99–112) and
Section 2 (lines 304–350) of Pratihar and Sivakumar, *Inverse $Z$-matrices with the bi-diagonal
south-west structure* (`arXiv:2412.00003`).

## Main declarations

- `IsFullMatrix`: matrices with every entry nonzero.
- `matrixDigraph`: the directed graph $\mathcal{D}(A)$ of nonzero entries of a square matrix `A`.
- `loopedCycleDigraph`: the simple directed $n$-cycle with loops at every vertex, together with an
  explicit arc verification for $n = 4$.
- `IsBdsw`: bi-diagonal south-west (bdsw) matrices, shown to coincide with
  `matrixDigraph A = loopedCycleDigraph n`.
- `IsBdsw.proper_principal_submatrix_structure`, `IsBdsw.principalMinor_eq_prod_diag`,
  `IsBdsw.principalMinor_ne_zero`, `IsBdsw.isUnit_principalMinor`,
  `IsBdsw.isUnit_proper_principal_submatrix`: every proper principal submatrix of a bdsw matrix is
  either upper triangular or block lower triangular with upper-triangular diagonal blocks, has
  principal minor equal to the product of its diagonal entries, and is nonsingular over an integral
  domain or field.
- `IsUnipathicDigraph`, `IsUnipathicMatrix`,
  `existsUnique_directedPathFromTo_loopedCycleDigraph`, `isUnipathicDigraph_loopedCycleDigraph`,
  `isStronglyConnected_loopedCycleDigraph`, `IsBdsw.isUnipathicMatrix`,
  `IsBdsw.isStronglyConnected`, `IsBdsw.existsUnique_directedPathFromTo`: unipathic digraphs and
  proof that every bdsw matrix is strongly connected (irreducible) and unipathic.

## Source correspondence

- `main.tex`:
  - Line 99: `IsFullMatrix` (full matrices).
  - Lines 107–112 (Definition 1.1): `matrixDigraph`, `matrixDigraph_eq_ofArcSet`.
  - Lines 306–308 (Definition 2.4): `IsBdsw`, `matrixDigraph_eq_loopedCycleDigraph_iff`.
  - Lines 317–319 (Remark 2.5):
    `IsBdsw.proper_principal_submatrix_structure`, `IsBdsw.principalMinor_eq_prod_diag`,
    `IsBdsw.principalMinor_ne_zero`, `IsBdsw.isUnit_principalMinor`,
    `IsBdsw.isUnit_proper_principal_submatrix`.
  - Lines 321–348 (Figure 1): `loopedCycleDigraph`,
    `loopedCycleDigraph_four_adj`, `loopedCycleDigraph_four_arcSet`.
  - Lines 349–350 (unipathicity): `IsUnipathicDigraph`, `IsUnipathicMatrix`,
    `IsBdsw.isUnipathicMatrix`, `IsBdsw.isStronglyConnected`,
    `IsBdsw.existsUnique_directedPathFromTo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

open Matrix Finset

/-! ### Section 1: Full Matrices, Matrix Digraphs, and the Looped Cycle Digraph -/

section FullAndDigraph

/-- A matrix `A` is a *full matrix* if every entry of `A` is nonzero. -/
def IsFullMatrix {m n R : Type*} [Zero R] (A : Matrix m n R) : Prop :=
  ∀ i j, A i j ≠ 0

/-- Definitional unfolding of `IsFullMatrix`. -/
lemma isFullMatrix_def {m n R : Type*} [Zero R] (A : Matrix m n R) :
    IsFullMatrix A = ∀ i j, A i j ≠ 0 :=
  rfl

/-- Characterization of `IsFullMatrix`. -/
@[simp, grind =]
theorem isFullMatrix_iff {m n R : Type*} [Zero R] {A : Matrix m n R} :
    IsFullMatrix A ↔ ∀ i j, A i j ≠ 0 :=
  .rfl

/-- Every entry of a full matrix is nonzero. -/
theorem IsFullMatrix.apply_ne_zero {m n R : Type*} [Zero R] {A : Matrix m n R}
    (hA : IsFullMatrix A) (i : m) (j : n) : A i j ≠ 0 :=
  hA i j

/-- A matrix is full if and only if its transpose is full. -/
theorem isFullMatrix_transpose_iff {m n R : Type*} [Zero R] (A : Matrix m n R) :
    IsFullMatrix Aᵀ ↔ IsFullMatrix A :=
  ⟨fun h i j ↦ h j i, fun h i j ↦ h j i⟩

/-- The digraph $\mathcal{D}(A)$ associated with a square matrix `A`, having an arc from `i` to
`j` (including self-loops when `i = j`) precisely when `A i j ≠ 0`. -/
def matrixDigraph {ι R : Type*} [Zero R] (A : Matrix ι ι R) : Digraph ι where
  Adj i j := A i j ≠ 0

/-- Definitional unfolding of `matrixDigraph`. -/
lemma matrixDigraph_def {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    matrixDigraph A = ⟨fun i j ↦ A i j ≠ 0⟩ :=
  rfl

/-- Adjacency characterization for `matrixDigraph`. -/
@[simp, grind =]
theorem matrixDigraph_adj {ι R : Type*} [Zero R] (A : Matrix ι ι R) (i j : ι) :
    (matrixDigraph A).Adj i j ↔ A i j ≠ 0 :=
  .rfl

/-- `matrixDigraph A` coincides with `Digraph.ofArcSet {p | A p.1 p.2 ≠ 0}`. -/
theorem matrixDigraph_eq_ofArcSet {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    matrixDigraph A = Digraph.ofArcSet {p | A p.1 p.2 ≠ 0} :=
  rfl

/-- The simple directed $n$-cycle $0 \to 1 \to \cdots \to n - 1 \to 0$ on `Fin n` with
self-loops at every vertex. -/
def loopedCycleDigraph (n : ℕ) : Digraph (Fin n) where
  Adj i j := i = j ∨ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)

/-- Definitional unfolding of `loopedCycleDigraph`. -/
lemma loopedCycleDigraph_def (n : ℕ) :
    loopedCycleDigraph n =
      ⟨fun i j ↦ i = j ∨ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)⟩ :=
  rfl

/-- Adjacency characterization for `loopedCycleDigraph`. -/
@[simp, grind =]
theorem loopedCycleDigraph_adj (n : ℕ) (i j : Fin n) :
    (loopedCycleDigraph n).Adj i j ↔
      i = j ∨ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) :=
  .rfl

/-- Modular characterization of adjacency in `loopedCycleDigraph n`: either `i = j` or `j` is the
cyclic successor of `i` modulo `n`. -/
theorem loopedCycleDigraph_adj_iff_mod (n : ℕ) (i j : Fin n) :
    (loopedCycleDigraph n).Adj i j ↔ i = j ∨ (j : ℕ) = ((i : ℕ) + 1) % n := by
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  rw [loopedCycleDigraph_adj]
  by_cases hlast : (i : ℕ) + 1 = n
  · have hmod : ((i : ℕ) + 1) % n = 0 := by rw [hlast, Nat.mod_self]
    rw [hmod]
    omega
  · have hlt : (i : ℕ) + 1 < n := by omega
    have hmod : ((i : ℕ) + 1) % n = (i : ℕ) + 1 := Nat.mod_eq_of_lt hlt
    rw [hmod]
    omega

/-- Explicit arc characterization of `loopedCycleDigraph 4` matching the $4 \times 4$ bdsw
digraph diagram: the 4-cycle `0 → 1 → 2 → 3 → 0` together with all four self-loops. -/
theorem loopedCycleDigraph_four_adj (i j : Fin 4) :
    (loopedCycleDigraph 4).Adj i j ↔
      i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 0) := by
  rw [loopedCycleDigraph_adj]
  fin_cases i <;> fin_cases j <;> decide

/-- The arc set of `loopedCycleDigraph 4` consists of the four self-loops and the four cycle
arcs `(0, 1), (1, 2), (2, 3), (3, 0)`. -/
theorem loopedCycleDigraph_four_arcSet :
    (loopedCycleDigraph 4).arcSet =
      {(0, 0), (1, 1), (2, 2), (3, 3), (0, 1), (1, 2), (2, 3), (3, 0)} := by
  ext ⟨i, j⟩
  change (loopedCycleDigraph 4).Adj i j ↔ _
  rw [loopedCycleDigraph_four_adj]
  fin_cases i <;> fin_cases j <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] <;> decide

end FullAndDigraph

/-! ### Section 2: Bi-Diagonal South-West Matrices, Principal Submatrices, and Unipathicity -/

section BdswAndUnipathic

/-- A square matrix $A$ of order $n$ is a *bi-diagonal south-west* (bdsw) matrix if its nonzero
entries are precisely those on the main diagonal, the superdiagonal, and the south-west corner
`(n - 1, 0)`. -/
def IsBdsw {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j : Fin n,
    A i j ≠ 0 ↔ i = j ∨ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)

/-- Definitional unfolding of `IsBdsw`. -/
lemma isBdsw_def {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    IsBdsw A =
      ∀ i j : Fin n,
        A i j ≠ 0 ↔ i = j ∨ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) :=
  rfl

/-- Characterization of `IsBdsw`. -/
@[simp, grind =]
theorem isBdsw_iff {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R} :
    IsBdsw A ↔
      ∀ i j : Fin n,
        A i j ≠ 0 ↔ i = j ∨ (j : ℕ) = (i : ℕ) + 1 ∨ ((i : ℕ) + 1 = n ∧ (j : ℕ) = 0) :=
  .rfl

/-- A matrix `A` is bdsw if and only if its digraph $\mathcal{D}(A)$ equals
`loopedCycleDigraph n`. -/
@[simp]
theorem matrixDigraph_eq_loopedCycleDigraph_iff {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) :
    matrixDigraph A = loopedCycleDigraph n ↔ IsBdsw A := by
  constructor
  · intro h i j
    have hadj := congrArg (fun D : Digraph (Fin n) ↦ D.Adj i j) h
    simpa [matrixDigraph_adj, loopedCycleDigraph_adj] using eq_iff_iff.mp hadj
  · intro h
    ext i j
    exact h i j

/-- Every diagonal entry of a bdsw matrix is nonzero. -/
theorem IsBdsw.diag_ne_zero {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) (i : Fin n) : A i i ≠ 0 :=
  (hA i i).mpr (.inl rfl)

/-- Every superdiagonal entry `(i, j)` with `(j : ℕ) = (i : ℕ) + 1` of a bdsw matrix is nonzero.
-/
theorem IsBdsw.superdiag_ne_zero {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) {i j : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) : A i j ≠ 0 :=
  (hA i j).mpr (.inr (.inl hij))

/-- The south-west entry of a bdsw matrix (`(i : ℕ) + 1 = n` and `(j : ℕ) = 0`) is nonzero. -/
theorem IsBdsw.southwest_ne_zero {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) {i j : Fin n} (hi : (i : ℕ) + 1 = n) (hj : (j : ℕ) = 0) : A i j ≠ 0 :=
  (hA i j).mpr (.inr (.inr ⟨hi, hj⟩))

/-- For `0 < n`, the south-west corner `A ⟨n - 1, _⟩ ⟨0, _⟩` of a bdsw matrix is nonzero. -/
theorem IsBdsw.southwest_ne_zero_of_pos {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) (hn : 0 < n) :
    A ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ ⟨0, hn⟩ ≠ 0 :=
  hA.southwest_ne_zero (Nat.sub_add_cancel hn) rfl

/-- Any entry of a bdsw matrix not on the main diagonal, superdiagonal, or south-west corner is
zero. -/
theorem IsBdsw.eq_zero_of_other {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) {i j : Fin n} (h1 : i ≠ j) (h2 : (j : ℕ) ≠ (i : ℕ) + 1)
    (h3 : ¬((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)) : A i j = 0 := by
  by_contra hne
  rcases (hA i j).mp hne with rfl | hsup | hsw
  · exact h1 rfl
  · exact h2 hsup
  · exact h3 hsw

/-- Every strictly lower-triangular entry of a bdsw matrix outside the south-west corner is zero.
-/
theorem IsBdsw.eq_zero_of_lt {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) {i j : Fin n} (hji : j < i)
    (hsw : ¬((i : ℕ) + 1 = n ∧ (j : ℕ) = 0)) : A i j = 0 :=
  hA.eq_zero_of_other hji.ne' (by omega) hsw

/-- Every entry strictly above the superdiagonal of a bdsw matrix is zero. -/
theorem IsBdsw.eq_zero_of_succ_lt {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) {i j : Fin n} (hij : (i : ℕ) + 1 < (j : ℕ)) : A i j = 0 :=
  hA.eq_zero_of_other (Fin.ne_of_lt (by omega)) (by omega) (by omega)

/-- The canonical $4 \times 4$ bdsw matrix of ones on the bdsw support is bdsw. -/
theorem isBdsw_fin4_pattern :
    IsBdsw
      (Matrix.of ![![(1 : ℝ), 1, 0, 0], ![0, 1, 1, 0], ![0, 0, 1, 1], ![1, 0, 0, 1]]) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private lemma isUpperTriangular_submatrix_bdsw_of_not_both {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) {m : ℕ} (f : Fin m → Fin n)
    (hf : StrictMono f)
    (hnot : ¬(∃ h : 0 < n, (∃ r, f r = ⟨0, h⟩) ∧
      (∃ r, f r = ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩))) :
    (A.submatrix f f).IsUpperTriangular := by
  intro r₁ r₂ hr
  have hlt : f r₂ < f r₁ := hf hr
  refine hA.eq_zero_of_lt hlt ?_
  rintro ⟨hi, hj⟩
  have hn : 0 < n := Nat.zero_lt_of_lt (f r₂).isLt
  refine hnot ⟨hn, ⟨r₂, Fin.ext hj⟩, ⟨r₁, Fin.ext (by dsimp; omega)⟩⟩

private lemma isUpperTriangular_of_orderEmbOfFin_not_both {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) {s : Finset (Fin n)}
    (hnot : ¬(∃ h : 0 < n, ⟨0, h⟩ ∈ s ∧ ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ∈ s)) :
    (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).IsUpperTriangular := by
  apply isUpperTriangular_submatrix_bdsw_of_not_both hA _ (s.orderEmbOfFin rfl).strictMono
  rintro ⟨hn, ⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
  exact hnot ⟨hn, hr₀ ▸ Finset.orderEmbOfFin_mem s rfl r₀,
    hr₁ ▸ Finset.orderEmbOfFin_mem s rfl r₁⟩

/-- **Proper principal submatrix structure of a bdsw matrix**: every proper principal submatrix
`A[s]` (`s ≠ Finset.univ`) is either upper triangular or block lower triangular (for a nontrivial
monotone 2-block partition `b : Fin s.card → Fin 2` whose two diagonal blocks are each upper
triangular). -/
theorem IsBdsw.proper_principal_submatrix_structure {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) {s : Finset (Fin n)}
    (hs : s ≠ Finset.univ) :
    (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).IsUpperTriangular ∨
      ∃ b : Fin s.card → Fin 2,
        Monotone b ∧
        (∀ k : Fin 2, ∃ r, b r = k) ∧
        (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).BlockTriangular
          (OrderDual.toDual ∘ b) ∧
        ∀ k : Fin 2,
          ((A.submatrix (s.orderEmbOfFin rfl)
            (s.orderEmbOfFin rfl)).toSquareBlock b k).IsUpperTriangular := by
  by_cases hboth : ∃ h : 0 < n, ⟨0, h⟩ ∈ s ∧ ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ∈ s
  · right
    obtain ⟨hn, h0, hn1⟩ := hboth
    have hex : ∃ p : Fin n, p ∉ s := by
      by_contra h
      apply hs
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hnx
      exact h ⟨x, hnx⟩
    obtain ⟨p, hp⟩ := hex
    set e := s.orderEmbOfFin rfl
    let b : Fin s.card → Fin 2 := fun r ↦ if (e r : ℕ) < (p : ℕ) then 0 else 1
    have hp_pos : 0 < (p : ℕ) := by
      by_contra h0p
      have hp0 : p = ⟨0, hn⟩ := Fin.ext (by dsimp; omega)
      exact hp (hp0 ▸ h0)
    have hp_lt : (p : ℕ) < n - 1 := by
      by_contra hnp
      have hp1 : p = ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ := by
        ext; dsimp; have := p.isLt; omega
      exact hp (hp1 ▸ hn1)
    have he_ne_p : ∀ r : Fin s.card, (e r : ℕ) ≠ (p : ℕ) := fun r hEq ↦
      hp (Fin.ext hEq ▸ Finset.orderEmbOfFin_mem s rfl r)
    have himg : Finset.image e Finset.univ = s := Finset.image_orderEmbOfFin_univ s rfl
    refine ⟨b, ?_, ?_, ?_, ?_⟩
    · intro r₁ r₂ hr
      have hle : (e r₁ : ℕ) ≤ (e r₂ : ℕ) := e.monotone hr
      dsimp only [b]
      split_ifs <;> omega
    · intro k
      fin_cases k
      · rw [← himg] at h0
        obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp h0
        refine ⟨r₀, ?_⟩
        have hr₀_lt : (e r₀ : ℕ) < (p : ℕ) := by rw [hr₀]; exact hp_pos
        dsimp only [b]
        split_ifs
        rfl
      · rw [← himg] at hn1
        obtain ⟨r₁, _, hr₁⟩ := Finset.mem_image.mp hn1
        refine ⟨r₁, ?_⟩
        have hr₁_ge : ¬ (e r₁ : ℕ) < (p : ℕ) := by
          rw [hr₁]; exact Nat.not_lt_of_ge hp_lt.le
        dsimp only [b]
        split_ifs
        rfl
    · intro r₁ r₂ hr
      have hlt : b r₁ < b r₂ := OrderDual.toDual_lt_toDual.mp hr
      dsimp only [b] at hlt
      split_ifs at hlt with h₁ h₂
      · exact absurd hlt (by decide)
      · have := he_ne_p r₂
        exact hA.eq_zero_of_succ_lt (by omega)
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
    · intro k
      fin_cases k
      · intro r₁ r₂ hr
        have hlt : e r₂.1 < e r₁.1 := e.strictMono hr
        have hr₁_lt : (e r₁.1 : ℕ) < (p : ℕ) := by
          by_contra h1
          have hb : b r₁.1 = 1 := by dsimp only [b]; split_ifs <;> [contradiction; rfl]
          exact absurd (hb.symm.trans r₁.2) (by decide)
        refine hA.eq_zero_of_lt hlt ?_
        rintro ⟨hi, _⟩
        omega
      · intro r₁ r₂ hr
        have hlt : e r₂.1 < e r₁.1 := e.strictMono hr
        have hr₂_gt : (p : ℕ) < (e r₂.1 : ℕ) := by
          by_contra h2
          have h2' : (e r₂.1 : ℕ) < (p : ℕ) := lt_of_le_of_ne (not_lt.mp h2) (he_ne_p r₂.1)
          have hb : b r₂.1 = 0 := by dsimp only [b]; split_ifs <;> [rfl; contradiction]
          exact absurd (hb.symm.trans r₂.2) (by decide)
        refine hA.eq_zero_of_lt hlt ?_
        rintro ⟨_, hj⟩
        omega
  · exact .inl (isUpperTriangular_of_orderEmbOfFin_not_both hA hboth)

/-- Every proper principal minor of a bdsw matrix equals the product of the corresponding diagonal
entries. -/
theorem IsBdsw.principalMinor_eq_prod_diag {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) {s : Finset (Fin n)}
    (hs : s ≠ Finset.univ) :
    A.principalMinor s = ∏ i ∈ s, A i i := by
  set e := s.orderEmbOfFin rfl
  have hdet_eq : A.principalMinor s = (A.submatrix e e).det := by
    rw [Matrix.principalMinor_def,
      ← Matrix.det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv
        (A.submatrix (Subtype.val : ↥s → Fin n) (Subtype.val : ↥s → Fin n))]
    congr 1
  have hprod_eq : (∏ r : Fin s.card, A (e r) (e r)) = ∏ i ∈ s, A i i := by
    conv_rhs => rw [← s.map_orderEmbOfFin_univ rfl, Finset.prod_map]
    rfl
  rw [hdet_eq, ← hprod_eq]
  rcases hA.proper_principal_submatrix_structure hs with htri | ⟨b, _, _, hbtri, hdiag⟩
  · exact Matrix.det_of_isUpperTriangular htri
  · let q : Fin s.card → Prop := fun r ↦ b r = 0
    have hfin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    have hq_iff : ∀ r, ¬ q r ↔ b r = 1 := fun r ↦ by
      rcases hfin2 (b r) with h | h <;> simp [q, h]
    have hsplit : (A.submatrix e e).det =
        ((A.submatrix e e).toSquareBlockProp q).det *
          ((A.submatrix e e).toSquareBlockProp fun r ↦ ¬ q r).det := by
      refine Matrix.twoBlockTriangular_det' (A.submatrix e e) q fun r₁ hr₁ r₂ hr₂ ↦ ?_
      apply hbtri
      have hb₁ : b r₁ = 0 := hr₁
      have hb₂ : b r₂ = 1 := (hq_iff r₂).mp hr₂
      exact OrderDual.toDual_lt_toDual.mpr (by rw [hb₁, hb₂]; decide)
    have h1 : ((A.submatrix e e).toSquareBlockProp q).det =
        ∏ r : {r : Fin s.card // q r}, (A.submatrix e e) r.1 r.1 :=
      Matrix.det_of_isUpperTriangular (hdiag 0)
    have h2 : ((A.submatrix e e).toSquareBlockProp fun r ↦ ¬ q r).det =
        ∏ r : {r : Fin s.card // ¬ q r}, (A.submatrix e e) r.1 r.1 := by
      have htri1 : ((A.submatrix e e).toSquareBlockProp fun r ↦ ¬ q r).IsUpperTriangular := by
        intro r₁ r₂ hr
        have hr₁' : b r₁.1 = 1 := (hq_iff r₁.1).mp r₁.2
        have hr₂' : b r₂.1 = 1 := (hq_iff r₂.1).mp r₂.2
        exact hdiag 1 (i := ⟨r₁.1, hr₁'⟩) (j := ⟨r₂.1, hr₂'⟩) hr
      exact Matrix.det_of_isUpperTriangular htri1
    rw [hsplit, h1, h2]
    exact Fintype.prod_subtype_mul_prod_subtype q (fun r ↦ (A.submatrix e e) r r)

/-- Over an integral domain, every proper principal minor of a bdsw matrix is nonzero. -/
theorem IsBdsw.principalMinor_ne_zero {n : ℕ} {R : Type*} [CommRing R] [IsDomain R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) {s : Finset (Fin n)}
    (hs : s ≠ Finset.univ) :
    A.principalMinor s ≠ 0 := by
  rw [hA.principalMinor_eq_prod_diag hs]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hA.diag_ne_zero i

/-- Over a field, every proper principal minor of a bdsw matrix is a unit. -/
theorem IsBdsw.isUnit_principalMinor {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsBdsw A) {s : Finset (Fin n)}
    (hs : s ≠ Finset.univ) :
    IsUnit (A.principalMinor s) :=
  (hA.principalMinor_ne_zero hs).isUnit

/-- Over a field, every proper principal submatrix of a bdsw matrix is nonsingular. -/
theorem IsBdsw.isUnit_proper_principal_submatrix {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : IsBdsw A) {s : Finset (Fin n)}
    (hs : s ≠ Finset.univ) :
    IsUnit (A.submatrix (Subtype.val : ↥s → Fin n) (Subtype.val : ↥s → Fin n)) ∧
      IsUnit (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)) := by
  have hu : IsUnit (A.submatrix (Subtype.val : ↥s → Fin n) (Subtype.val : ↥s → Fin n)).det := by
    rw [← Matrix.principalMinor_def]
    exact hA.isUnit_principalMinor hs
  have hu' : IsUnit (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det := by
    have heq : (A.submatrix (Subtype.val : ↥s → Fin n) (Subtype.val : ↥s → Fin n)).det =
        (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl)).det := by
      rw [← Matrix.det_submatrix_equiv_self (s.orderIsoOfFin rfl).toEquiv
        (A.submatrix (Subtype.val : ↥s → Fin n) (Subtype.val : ↥s → Fin n))]
      congr 1
    rwa [← heq]
  exact ⟨(Matrix.isUnit_iff_isUnit_det
      (A.submatrix (Subtype.val : ↥s → Fin n) (Subtype.val : ↥s → Fin n))).mpr hu,
    (Matrix.isUnit_iff_isUnit_det
      (A.submatrix (s.orderEmbOfFin rfl) (s.orderEmbOfFin rfl))).mpr hu'⟩

/-- A digraph `D` is *unipathic* if there is at most one simple directed path from `u` to `v` for
every pair of vertices `u, v`. -/
def IsUnipathicDigraph {V : Type*} (D : Digraph V) : Prop :=
  ∀ u v : V, Subsingleton {P : List V // D.IsDirectedPathFromTo P u v}

/-- Definitional unfolding of `IsUnipathicDigraph`. -/
lemma isUnipathicDigraph_def {V : Type*} (D : Digraph V) :
    IsUnipathicDigraph D = ∀ u v : V, Subsingleton {P : List V // D.IsDirectedPathFromTo P u v} :=
  rfl

/-- Uniqueness characterization of `IsUnipathicDigraph`. -/
@[simp, grind =]
theorem isUnipathicDigraph_iff {V : Type*} {D : Digraph V} :
    IsUnipathicDigraph D ↔
      ∀ u v : V, ∀ P Q : List V,
        D.IsDirectedPathFromTo P u v → D.IsDirectedPathFromTo Q u v → P = Q := by
  constructor
  · intro h u v P Q hP hQ
    exact congrArg Subtype.val ((h u v).elim ⟨P, hP⟩ ⟨Q, hQ⟩)
  · intro h u v
    refine ⟨fun ⟨P, hP⟩ ⟨Q, hQ⟩ ↦ Subtype.ext (h u v P Q hP hQ)⟩

/-- A square matrix `A` is *unipathic* if its digraph $\mathcal{D}(A)$ is unipathic. -/
def IsUnipathicMatrix {ι R : Type*} [Zero R] (A : Matrix ι ι R) : Prop :=
  IsUnipathicDigraph (matrixDigraph A)

/-- Definitional unfolding of `IsUnipathicMatrix`. -/
lemma isUnipathicMatrix_def {ι R : Type*} [Zero R] (A : Matrix ι ι R) :
    IsUnipathicMatrix A = IsUnipathicDigraph (matrixDigraph A) :=
  rfl

/-- Characterization of `IsUnipathicMatrix`. -/
@[simp, grind =]
theorem isUnipathicMatrix_iff {ι R : Type*} [Zero R] {A : Matrix ι ι R} :
    IsUnipathicMatrix A ↔
      ∀ u v : ι, ∀ P Q : List ι,
        (matrixDigraph A).IsDirectedPathFromTo P u v →
          (matrixDigraph A).IsDirectedPathFromTo Q u v → P = Q :=
  isUnipathicDigraph_iff

private def cycleDistance (n : ℕ) (i j : Fin n) : ℕ :=
  ((j : ℕ) + n - (i : ℕ)) % n

private lemma cycleDistance_lt {n : ℕ} (i j : Fin n) : cycleDistance n i j < n :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)

private lemma add_cycleDistance_mod {n : ℕ} (i j : Fin n) :
    ((i : ℕ) + cycleDistance n i j) % n = (j : ℕ) := by
  have hi : (i : ℕ) < n := i.isLt
  have hj : (j : ℕ) < n := j.isLt
  dsimp only [cycleDistance]
  by_cases hij : (i : ℕ) ≤ (j : ℕ)
  · have hsub : (j : ℕ) + n - (i : ℕ) = ((j : ℕ) - (i : ℕ)) + n := by omega
    rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (show (j : ℕ) - (i : ℕ) < n by omega),
      Nat.add_sub_cancel' hij, Nat.mod_eq_of_lt hj]
  · have hlt : (j : ℕ) + n - (i : ℕ) < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.add_sub_cancel' (by omega), Nat.add_mod_right,
      Nat.mod_eq_of_lt hj]

private lemma cycleDistance_self {n : ℕ} (i : Fin n) : cycleDistance n i i = 0 := by
  dsimp only [cycleDistance]
  rw [Nat.add_sub_cancel_left, Nat.mod_self]

private lemma cycleDistance_eq_zero_iff {n : ℕ} (i j : Fin n) :
    cycleDistance n i j = 0 ↔ i = j := by
  constructor
  · intro h
    have hm := add_cycleDistance_mod i j
    rw [h, add_zero, Nat.mod_eq_of_lt i.isLt] at hm
    exact Fin.ext hm
  · rintro rfl
    exact cycleDistance_self i

private lemma eq_of_add_mod_eq {n b x y : ℕ} (hx : x < n) (hy : y < n)
    (h : (b + x) % n = (b + y) % n) : x = y := by
  have aux : ∀ u v : ℕ, u < n → v < n → u ≤ v → (b + u) % n = (b + v) % n → u = v := by
    intro u v hu hv huv heq
    have hstep : (((b + u) % n) + (v - u)) % n = (b + u) % n := by
      rw [Nat.mod_add_mod, show b + u + (v - u) = b + v by omega, heq]
    by_cases hlt : (b + u) % n + (v - u) < n
    · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
    · have hle : n ≤ (b + u) % n + (v - u) := by omega
      have hrem_lt : (b + u) % n + (v - u) - n < n := by
        have := Nat.mod_lt (b + u) (by omega : 0 < n); omega
      rw [Nat.mod_eq_sub_mod hle, Nat.mod_eq_of_lt hrem_lt] at hstep; omega
  rcases le_total x y with hxy | hyx
  · exact aux x y hx hy hxy h
  · exact (aux y x hy hx hyx h.symm).symm

private def cyclePath (n : ℕ) (i j : Fin n) : List (Fin n) :=
  (List.range (cycleDistance n i j + 1)).map fun k ↦
    ⟨((i : ℕ) + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private lemma cyclePath_isDirectedPathFromTo (n : ℕ) (i j : Fin n) :
    (loopedCycleDigraph n).IsDirectedPathFromTo (cyclePath n i j) i j := by
  have hd : cycleDistance n i j < n := cycleDistance_lt i j
  have hne : cyclePath n i j ≠ [] := by
    simp [cyclePath, List.range_succ]
  have hnd : (cyclePath n i j).Nodup := by
    refine (List.nodup_map_iff_inj_on List.nodup_range).mpr fun a ha b hb hEq ↦ ?_
    rw [List.mem_range] at ha hb
    exact eq_of_add_mod_eq (by omega) (by omega) (congrArg Fin.val hEq)
  have hchain : (cyclePath n i j).IsChain (loopedCycleDigraph n).Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [cyclePath, List.getElem_map, List.getElem_range]
    rw [loopedCycleDigraph_adj_iff_mod]
    right
    simp only [Nat.mod_add_mod, Nat.add_assoc]
  refine ⟨⟨hne, hnd, hchain⟩, ?_, ?_⟩
  · simp [cyclePath, List.range_succ_eq_map, Nat.mod_eq_of_lt i.isLt]
  · rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    simp only [cyclePath, List.length_map, List.length_range, Nat.add_sub_cancel,
      List.getElem_map, List.getElem_range]
    congr 1
    exact Fin.ext (add_cycleDistance_mod i j)

private lemma eq_cyclePath_of_isDirectedPathFromTo {n : ℕ} :
    ∀ {P : List (Fin n)} {i j : Fin n},
      (loopedCycleDigraph n).IsDirectedPathFromTo P i j → P = cyclePath n i j
  | [], _, _, hP => absurd rfl hP.1.ne_nil
  | [x], i, j, hP => by
    have hxi : x = i := by simpa using hP.2.1
    have hxj : x = j := by simpa using hP.2.2
    subst x
    subst hxj
    simp [cyclePath, cycleDistance_self, Nat.mod_eq_of_lt i.isLt]
  | x :: y :: rest, i, j, hP => by
    have hxi : x = i := by simpa using hP.2.1
    subst x
    have hnd := hP.1.nodup
    have hni : i ∉ y :: rest := (List.nodup_cons.mp hnd).1
    have hj_mem : j ∈ y :: rest :=
      List.mem_of_getLast? (by simpa [List.getLast?_cons_cons] using hP.2.2)
    have hij : i ≠ j := fun h ↦ hni (h ▸ hj_mem)
    have hadj_iy : (loopedCycleDigraph n).Adj i y :=
      (List.isChain_cons_cons.mp hP.1.isChain).1
    have hiy : i ≠ y := fun h ↦ hni (h ▸ List.mem_cons_self ..)
    have hyval : (y : ℕ) = ((i : ℕ) + 1) % n :=
      ((loopedCycleDigraph_adj_iff_mod n i y).mp hadj_iy).resolve_left hiy
    have htail : (loopedCycleDigraph n).IsDirectedPathFromTo (y :: rest) y j := by
      refine ⟨⟨List.cons_ne_nil _ _, hnd.of_cons, (List.isChain_cons_cons.mp hP.1.isChain).2⟩,
        rfl, ?_⟩
      simpa [List.getLast?_cons_cons] using hP.2.2
    have ih := eq_cyclePath_of_isDirectedPathFromTo htail
    rw [ih]
    have hd_pos : 0 < cycleDistance n i j := by
      by_contra h0
      have hd0 : cycleDistance n i j = 0 := by omega
      exact hij ((cycleDistance_eq_zero_iff i j).mp hd0)
    have hd_succ : cycleDistance n i j = cycleDistance n y j + 1 := by
      have h1 : ((y : ℕ) + (cycleDistance n i j - 1)) % n = (j : ℕ) := by
        rw [hyval, Nat.mod_add_mod]
        have heq : (i : ℕ) + 1 + (cycleDistance n i j - 1) = (i : ℕ) + cycleDistance n i j := by
          omega
        rw [heq]
        exact add_cycleDistance_mod i j
      have hsub_eq : cycleDistance n i j - 1 = cycleDistance n y j :=
        eq_of_add_mod_eq (lt_of_le_of_lt (Nat.sub_le _ _) (cycleDistance_lt i j))
          (cycleDistance_lt y j) (h1.trans (add_cycleDistance_mod y j).symm)
      omega
    conv_rhs => rw [cyclePath, hd_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    conv_lhs => rw [cyclePath]
    rw [List.cons.injEq]
    refine ⟨Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt]), List.map_congr_left fun k _ ↦ ?_⟩
    apply Fin.ext
    dsimp only [Function.comp_apply]
    rw [hyval, Nat.mod_add_mod]
    congr 1
    omega

/-- In `loopedCycleDigraph n`, there is a unique directed path from `i` to `j` for every
`i, j : Fin n`. -/
theorem existsUnique_directedPathFromTo_loopedCycleDigraph {n : ℕ} (i j : Fin n) :
    ∃! P : List (Fin n), (loopedCycleDigraph n).IsDirectedPathFromTo P i j :=
  ⟨cyclePath n i j, cyclePath_isDirectedPathFromTo n i j,
    fun _ hP ↦ eq_cyclePath_of_isDirectedPathFromTo hP⟩

/-- `loopedCycleDigraph n` is unipathic. -/
theorem isUnipathicDigraph_loopedCycleDigraph (n : ℕ) :
    IsUnipathicDigraph (loopedCycleDigraph n) := by
  rw [isUnipathicDigraph_iff]
  intro u v P Q hP hQ
  exact (eq_cyclePath_of_isDirectedPathFromTo hP).trans
    (eq_cyclePath_of_isDirectedPathFromTo hQ).symm

private lemma reflTransGen_of_isDirectedPathFromTo {V : Type*} {D : Digraph V} {P : List V}
    {u v : V} (hP : D.IsDirectedPathFromTo P u v) : Relation.ReflTransGen D.Adj u v := by
  rcases hP with ⟨⟨hne, hnd, hchain⟩, hu, hv⟩
  induction P generalizing u with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    have ha : a = u := by simpa using hu
    subst a
    cases rest with
    | nil =>
      have hav : u = v := by simpa using hv
      subst v
      exact .refl
    | cons b tail =>
      have hstep := List.isChain_cons_cons.mp hchain
      refine .head hstep.1 (ih (List.cons_ne_nil _ _) hnd.of_cons hstep.2 rfl ?_)
      simpa [List.getLast?_cons_cons] using hv

/-- `loopedCycleDigraph n` is strongly connected. -/
theorem isStronglyConnected_loopedCycleDigraph (n : ℕ) :
    (loopedCycleDigraph n).IsStronglyConnected := fun i j ↦
  reflTransGen_of_isDirectedPathFromTo (cyclePath_isDirectedPathFromTo n i j)

/-- Every bdsw matrix is unipathic. -/
theorem IsBdsw.isUnipathicMatrix {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) : IsUnipathicMatrix A := by
  rw [isUnipathicMatrix_def, (matrixDigraph_eq_loopedCycleDigraph_iff A).mpr hA]
  exact isUnipathicDigraph_loopedCycleDigraph n

/-- The digraph $\mathcal{D}(A)$ of any bdsw matrix is strongly connected (so `A` is irreducible).
-/
theorem IsBdsw.isStronglyConnected {n : ℕ} {R : Type*} [Zero R] {A : Matrix (Fin n) (Fin n) R}
    (hA : IsBdsw A) : (matrixDigraph A).IsStronglyConnected := by
  rw [(matrixDigraph_eq_loopedCycleDigraph_iff A).mpr hA]
  exact isStronglyConnected_loopedCycleDigraph n

/-- In the digraph $\mathcal{D}(A)$ of a bdsw matrix, there exists a unique directed path from
`i` to `j` for every `i, j : Fin n`. -/
theorem IsBdsw.existsUnique_directedPathFromTo {n : ℕ} {R : Type*} [Zero R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsBdsw A) (i j : Fin n) :
    ∃! P : List (Fin n), (matrixDigraph A).IsDirectedPathFromTo P i j := by
  rw [(matrixDigraph_eq_loopedCycleDigraph_iff A).mpr hA]
  exact existsUnique_directedPathFromTo_loopedCycleDigraph i j

end BdswAndUnipathic

end Papers.arxiv_2412_00003
