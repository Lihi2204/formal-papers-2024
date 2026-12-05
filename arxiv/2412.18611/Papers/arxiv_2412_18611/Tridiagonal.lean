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

public import PaperLib.LinearAlgebra.Determinant.Condensation
public import Papers.arxiv_2412_18611.MMatrixDigraph

import Mathlib.Data.List.TFAE

/-!
# Tridiagonal $M$-Matrices and Tridiagonal Inverses

Formalization of Section 3 (Condition (3), Lemma 3.1, Remark 3, Theorem 3.2, Theorem 3.3,
Example 3.4, and Example 3.5) of S. Pratihar and K. C. Sivakumar, *Graph theoretic proofs for
some results on banded inverses of $M$-matrices* (`arXiv:2412.18611v1`).

## Main declarations

* `Papers.«arxiv-2412.18611».SatisfiesTridiagCond`: condition (3) requiring that consecutive
  nonzero entries along the subdiagonal or superdiagonal cannot occur simultaneously.
* `Papers.«arxiv-2412.18611».tridiagonal_inv_eq_zero_of_adj_eq_zero`,
  `Papers.«arxiv-2412.18611».SatisfiesTridiagCond.inv`: Lemma 3.1, showing that for a tridiagonal
  matrix over a field, zero adjacent entries persist in $A^{-1}$ and condition (3) passes from $A$
  to $A^{-1}$.
* `Papers.«arxiv-2412.18611».IsTridiagonal.isBlockReducible_of_satisfiesTridiagCond`: Remark 3,
  showing that any tridiagonal matrix of order $n \ge 3$ satisfying condition (3) is reducible.
* `Papers.«arxiv-2412.18611».nonsingularMMatrix_inv_isTridiagonal_iff`: Theorem 3.2, proving that
  for a nonsingular $M$-matrix $A$, $A^{-1}$ is tridiagonal if and only if $A$ is tridiagonal and
  satisfies condition (3).
* `Papers.«arxiv-2412.18611».nonsingularMMatrix_tridiagonal_tfae`: Theorem 3.3, three-way TFAE
  characterizing nonsingular $M$-matrices with tridiagonal inverses.
* `Papers.«arxiv-2412.18611».ex34Matrix`, `Papers.«arxiv-2412.18611».ex34InvMatrix`,
  `Papers.«arxiv-2412.18611».ex35Matrix`, `Papers.«arxiv-2412.18611».ex35InvMatrix`:
  parametric and numerical $4 \times 4$ matrices of Examples 3.4 and 3.5.

## Source correspondence

* `main.tex`:
  - Section 3 (`main.tex:171-173`): `SatisfiesTridiagCond`
    (`\label{condition on tridiagonal theorem}`), `satisfiesTridiagCond_def`,
    `satisfiesTridiagCond_iff`, `satisfiesTridiagCond_transpose_iff`,
    `satisfiesTridiagCond_iff_mul_eq_zero`.
  - Section 3 (`main.tex:177-189`): `tridiagonal_inv_eq_zero_of_adj_eq_zero`,
    `SatisfiesTridiagCond.inv` (Lemma 3.1, `\label{lemma for tridiagonal}`).
  - Section 3 (`main.tex:191-197`):
    `IsTridiagonal.isBlockReducible_of_satisfiesTridiagCond` (Remark 3).
  - Section 3 (`main.tex:199-220`): `nonsingularMMatrix_inv_isTridiagonal_iff`
    (Theorem 3.2, `\label{tridiagonal}`).
  - Section 3 (`main.tex:224-231`): `nonsingularMMatrix_tridiagonal_tfae` (Theorem 3.3).
  - Section 3 (`main.tex:233-267`): `ex34Matrix`, `ex34InvMatrix`, `ex34Matrix_inv`,
    `ex35Matrix`, `ex35InvMatrix`, `ex35Matrix_inv` (Examples 3.4 and 3.5).
-/

public section

namespace Papers.arxiv_2412_18611

open Finset Matrix

/-! ### Condition (3) on Subdiagonal and Superdiagonal Entries -/

section TridiagCond

/-- Condition (3) (`\label{condition on tridiagonal theorem}`, `main.tex:171-173`): for every
interior index `1 ≤ i` with `i + 1 < n`, a nonzero subdiagonal entry `A i (i - 1) ≠ 0` forces
`A (i + 1) i = 0`, and a nonzero superdiagonal entry `A (i - 1) i ≠ 0` forces `A i (i + 1) = 0`.
This is the 0-indexed form of $i = 2, \dots, n - 1$. -/
def SatisfiesTridiagCond {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
    (A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 → A ⟨i + 1, hi2⟩ ⟨i, by omega⟩ = 0) ∧
    (A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 → A ⟨i, by omega⟩ ⟨i + 1, hi2⟩ = 0)

/-- Definitional unfolding of `SatisfiesTridiagCond`. -/
theorem satisfiesTridiagCond_def {R : Type*} [Zero R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    SatisfiesTridiagCond A =
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        (A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 → A ⟨i + 1, hi2⟩ ⟨i, by omega⟩ = 0) ∧
        (A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 → A ⟨i, by omega⟩ ⟨i + 1, hi2⟩ = 0) := by rfl

/-- Pointwise characterization of `SatisfiesTridiagCond`. -/
@[simp]
theorem satisfiesTridiagCond_iff {R : Type*} [Zero R] {n : ℕ} {A : Matrix (Fin n) (Fin n) R} :
    SatisfiesTridiagCond A ↔
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        (A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 → A ⟨i + 1, hi2⟩ ⟨i, by omega⟩ = 0) ∧
        (A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 → A ⟨i, by omega⟩ ⟨i + 1, hi2⟩ = 0) :=
  Iff.rfl

/-- Transposition preserves and reflects `SatisfiesTridiagCond`. -/
theorem satisfiesTridiagCond_transpose_iff {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    SatisfiesTridiagCond Aᵀ ↔ SatisfiesTridiagCond A := by
  simp only [satisfiesTridiagCond_iff, Matrix.transpose_apply]
  exact ⟨fun h i hi1 hi2 ↦ ⟨(h i hi1 hi2).2, (h i hi1 hi2).1⟩,
    fun h i hi1 hi2 ↦ ⟨(h i hi1 hi2).2, (h i hi1 hi2).1⟩⟩

/-- Dot-notation form of transposition invariance for `SatisfiesTridiagCond`. -/
theorem SatisfiesTridiagCond.transpose {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hA : SatisfiesTridiagCond A) :
    SatisfiesTridiagCond Aᵀ :=
  satisfiesTridiagCond_transpose_iff.mpr hA

/-- Over a commutative ring without zero divisors, `SatisfiesTridiagCond A` holds if and only if
the product of every two consecutive subdiagonal entries is zero and the product of every two
consecutive superdiagonal entries is zero (`main.tex:173`). -/
theorem satisfiesTridiagCond_iff_mul_eq_zero {R : Type*} [CommRing R] [NoZeroDivisors R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} :
    SatisfiesTridiagCond A ↔
      ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i + 1 < n),
        A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ * A ⟨i + 1, hi2⟩ ⟨i, by omega⟩ = 0 ∧
        A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ * A ⟨i, by omega⟩ ⟨i + 1, hi2⟩ = 0 := by
  rw [satisfiesTridiagCond_iff]
  refine forall₃_congr fun i hi1 hi2 ↦ ?_
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_cases ha : A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ = 0
      · rw [ha, zero_mul]
      · rw [h1 ha, mul_zero]
    · by_cases ha : A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ = 0
      · rw [ha, zero_mul]
      · rw [h2 ha, mul_zero]
  · rintro ⟨h1, h2⟩
    exact ⟨fun ha ↦ (mul_eq_zero.mp h1).resolve_left ha,
      fun ha ↦ (mul_eq_zero.mp h2).resolve_left ha⟩

end TridiagCond

/-! ### Lemma 3.1 and Remark 3 -/

section Lemma31AndRemark3

private lemma isTridiagonal_adj_natAbs_eq_one {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hTri : A.IsTridiagonal) {u v : Fin n}
    (hadj : (matrixDigraph A).Adj u v) :
    Int.natAbs ((u : ℤ) - (v : ℤ)) = 1 := by
  rw [matrixDigraph_adj] at hadj
  have hnot1 : ¬ ((u : ℕ) + 1 < v) := fun hlt ↦ hadj.2 (hTri u v (Or.inl hlt))
  have hnot2 : ¬ ((v : ℕ) + 1 < u) := fun hlt ↦ hadj.2 (hTri u v (Or.inr hlt))
  have hne : (u : ℕ) ≠ (v : ℕ) := Fin.val_ne_of_ne hadj.1
  omega

private lemma isChain_step_one_mem_between {n : ℕ} :
    ∀ {L : List (Fin n)} (hne : L ≠ []),
      L.IsChain (fun u v : Fin n ↦ Int.natAbs ((u : ℤ) - (v : ℤ)) = 1) →
      ∀ k : Fin n,
        (((L.head hne : ℕ) ≤ k ∧ (k : ℕ) ≤ L.getLast hne) ∨
          ((L.getLast hne : ℕ) ≤ k ∧ (k : ℕ) ≤ L.head hne)) →
        k ∈ L
  | [], hne, _, _, _ => (hne rfl).elim
  | [x], _, _, k, hk => by
    simp only [List.head_cons, List.getLast_singleton] at hk
    have hkx : k = x := Fin.ext (by omega)
    simp [hkx]
  | x :: y :: ys, _, hch, k, hk => by
    have hch' := List.isChain_cons_cons.mp hch
    have hxy := hch'.1
    have ih := isChain_step_one_mem_between (List.cons_ne_nil y ys) hch'.2 k
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil y ys)] at hk
    by_cases hkx : k = x
    · simp [hkx]
    · have hk_val : (k : ℕ) ≠ (x : ℕ) := Fin.val_ne_of_ne hkx
      have hmid : ((y : ℕ) ≤ k ∧ (k : ℕ) ≤ (y :: ys).getLast (List.cons_ne_nil y ys)) ∨
          (((y :: ys).getLast (List.cons_ne_nil y ys) : ℕ) ≤ k ∧ (k : ℕ) ≤ y) := by
        omega
      exact List.mem_cons_of_mem x (ih hmid)

/-- **Lemma 3.1 (part 1)** (`\label{lemma for tridiagonal}`, `main.tex:177-184`): if `A` is a
tridiagonal matrix over a field `K` and `|i - j| = 1`, then `A i j = 0` implies `A⁻¹ i j = 0`. -/
theorem tridiagonal_inv_eq_zero_of_adj_eq_zero {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hTri : A.IsTridiagonal) {i j : Fin n}
    (hadj : Int.natAbs ((i : ℤ) - (j : ℤ)) = 1) (hij : A i j = 0) :
    A⁻¹ i j = 0 := by
  refine inv_offDiag_eq_zero_of_not_exists_path A ?_
  rintro ⟨p, hp⟩
  obtain ⟨⟨hne, hnd, hch⟩, hhead, hlast⟩ := hp
  match p with
  | [] => exact hne rfl
  | [u] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    simp at hadj
  | [u, v] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead hlast
    exact ((matrixDigraph_adj A u v).mp (List.isChain_cons_cons.mp hch).1).2 hij
  | u :: v :: w :: xs =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hch1 := List.isChain_cons_cons.mp hch
    have hstep_uv : Int.natAbs ((u : ℤ) - (v : ℤ)) = 1 :=
      isTridiagonal_adj_natAbs_eq_one hTri hch1.1
    have htail_step : (v :: w :: xs).IsChain
        (fun a b : Fin n ↦ Int.natAbs ((a : ℤ) - (b : ℤ)) = 1) :=
      hch1.2.imp fun _ _ h ↦ isTridiagonal_adj_natAbs_eq_one hTri h
    have hlast_eq : (v :: w :: xs).getLast (List.cons_ne_nil v (w :: xs)) = j := by
      have hlast' : (v :: w :: xs).getLast? = some j := by
        simpa [List.getLast?_cons_cons] using hlast
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil v (w :: xs))] at hlast'
      exact Option.some.inj hlast'
    have hlast_w : (w :: xs).getLast (List.cons_ne_nil w xs) = j := by
      rw [List.getLast_cons (List.cons_ne_nil w xs)] at hlast_eq
      exact hlast_eq
    have hj_mem_w : j ∈ w :: xs := by
      rw [← hlast_w]
      exact List.getLast_mem (List.cons_ne_nil w xs)
    have hv_not_mem_w : v ∉ w :: xs := (List.nodup_cons.mp hnd.of_cons).1
    have hvj : v ≠ j := fun h ↦ hv_not_mem_w (h ▸ hj_mem_w)
    have hvj_val : (v : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hvj
    have hu_between : (((v :: w :: xs).head (List.cons_ne_nil v (w :: xs)) : ℕ) ≤ u ∧
        (u : ℕ) ≤ (v :: w :: xs).getLast (List.cons_ne_nil v (w :: xs))) ∨
        (((v :: w :: xs).getLast (List.cons_ne_nil v (w :: xs)) : ℕ) ≤ u ∧
        (u : ℕ) ≤ (v :: w :: xs).head (List.cons_ne_nil v (w :: xs))) := by
      rw [List.head_cons, hlast_eq]
      omega
    have hu_mem : u ∈ v :: w :: xs :=
      isChain_step_one_mem_between (List.cons_ne_nil v (w :: xs)) htail_step u hu_between
    exact (List.nodup_cons.mp hnd).1 hu_mem

/-- **Lemma 3.1 (part 2)** (`\label{lemma for tridiagonal}`, `main.tex:185-188`): if a tridiagonal
matrix `A` over a field `K` satisfies condition (3), then its inverse `A⁻¹` also satisfies
condition (3). -/
theorem SatisfiesTridiagCond.inv {K : Type*} [Field K] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) K} (hTri : A.IsTridiagonal) (hCond : SatisfiesTridiagCond A) :
    SatisfiesTridiagCond A⁻¹ := by
  intro i hi1 hi2
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have ha1 : A ⟨i, by omega⟩ ⟨i - 1, by omega⟩ ≠ 0 := fun hz ↦
      h1 (tridiagonal_inv_eq_zero_of_adj_eq_zero hTri (by dsimp; omega) hz)
    exact tridiagonal_inv_eq_zero_of_adj_eq_zero hTri (by dsimp; omega) ((hCond i hi1 hi2).1 ha1)
  · have ha2 : A ⟨i - 1, by omega⟩ ⟨i, by omega⟩ ≠ 0 := fun hz ↦
      h2 (tridiagonal_inv_eq_zero_of_adj_eq_zero hTri (by dsimp; omega) hz)
    exact tridiagonal_inv_eq_zero_of_adj_eq_zero hTri (by dsimp; omega) ((hCond i hi1 hi2).2 ha2)

/-- **Remark 3** (`main.tex:191-197`): every tridiagonal matrix `A` of order `3 ≤ n` satisfying
condition (3) is block-reducible (`A.IsBlockReducible`, equivalently permutation-similar to a
nontrivial block upper-triangular matrix via `Matrix.isBlockReducible_iff_exists_equiv_fromBlocks`).
-/
theorem IsTridiagonal.isBlockReducible_of_satisfiesTridiagCond {R : Type*} [Zero R] {n : ℕ}
    (hn : 3 ≤ n) {A : Matrix (Fin n) (Fin n) R} (hTri : A.IsTridiagonal)
    (hCond : SatisfiesTridiagCond A) : A.IsBlockReducible := by
  rw [isBlockReducible_iff]
  by_cases h10 : A ⟨1, by omega⟩ ⟨0, by omega⟩ = 0
  · refine ⟨{⟨0, by omega⟩}, Finset.singleton_nonempty _, ?_, fun i hi j hj ↦ ?_⟩
    · intro huniv
      have hmem : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) :=
        huniv ▸ Finset.mem_univ _
      simp only [Finset.mem_singleton, Fin.mk.injEq] at hmem
      omega
    · simp only [Finset.mem_singleton] at hi hj
      subst hj
      have hi0 : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi
      by_cases hi1 : (i : ℕ) = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq, h10]
      · exact hTri i ⟨0, by omega⟩ (Or.inr (by dsimp; omega))
  · have h21 : A ⟨2, by omega⟩ ⟨1, by omega⟩ = 0 := (hCond 1 le_rfl (by omega)).1 h10
    let s : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    refine ⟨s, ⟨⟨0, by omega⟩, by simp [s]⟩, ?_, fun i hi j hj ↦ ?_⟩
    · intro huniv
      have hmem : (⟨2, by omega⟩ : Fin n) ∈ s := huniv ▸ Finset.mem_univ _
      simp only [s, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq] at hmem
      omega
    · simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hi hj
      have hi0 : (i : ℕ) ≠ 0 := Fin.val_ne_of_ne hi.1
      have hi1 : (i : ℕ) ≠ 1 := Fin.val_ne_of_ne hi.2
      rcases hj with rfl | rfl
      · exact hTri i ⟨0, by omega⟩ (Or.inr (by dsimp; omega))
      · by_cases hi2 : (i : ℕ) = 2
        · have hi_eq : i = ⟨2, by omega⟩ := Fin.ext hi2
          rw [hi_eq, h21]
        · exact hTri i ⟨1, by omega⟩ (Or.inr (by dsimp; omega))

end Lemma31AndRemark3

/-! ### Theorems 3.2 and 3.3: Tridiagonal Inverses of Nonsingular $M$-Matrices -/

section MainTheorems

private lemma isTridiagonal_satisfiesTridiagCond_path_length_le_two {R : Type*} [Zero R] {n : ℕ}
    {A : Matrix (Fin n) (Fin n) R} (hTri : A.IsTridiagonal) (hCond : SatisfiesTridiagCond A)
    {p : List (Fin n)} (hp : (matrixDigraph A).IsDirectedPath p) :
    p.length ≤ 2 := by
  match p with
  | [] | [_] | [_, _] => simp
  | u :: v :: w :: xs =>
    exfalso
    obtain ⟨_, hnd, hch⟩ := hp
    have hch1 := List.isChain_cons_cons.mp hch
    have hch2 := List.isChain_cons_cons.mp hch1.2
    have huv_step : Int.natAbs ((u : ℤ) - (v : ℤ)) = 1 :=
      isTridiagonal_adj_natAbs_eq_one hTri hch1.1
    have hvw_step : Int.natAbs ((v : ℤ) - (w : ℤ)) = 1 :=
      isTridiagonal_adj_natAbs_eq_one hTri hch2.1
    have huw : u ≠ w := by
      intro heq
      subst heq
      exact (List.nodup_cons.mp hnd).1 (List.mem_cons_of_mem v (List.mem_cons_self ..))
    have huw_val : (u : ℕ) ≠ (w : ℕ) := Fin.val_ne_of_ne huw
    have huv_nz : A u v ≠ 0 := ((matrixDigraph_adj A u v).mp hch1.1).2
    have hvw_nz : A v w ≠ 0 := ((matrixDigraph_adj A v w).mp hch2.1).2
    have hv1 : 1 ≤ v.1 := by omega
    have hv2 : v.1 + 1 < n := by omega
    by_cases hgt : v.1 < u.1
    · have hu_eq : u = ⟨v.1 + 1, hv2⟩ := Fin.ext (by dsimp; omega)
      have hw_eq : w = ⟨v.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq] at huv_nz
      rw [hw_eq] at hvw_nz
      exact huv_nz ((hCond v.1 hv1 hv2).1 hvw_nz)
    · have hu_eq : u = ⟨v.1 - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hw_eq : w = ⟨v.1 + 1, hv2⟩ := Fin.ext (by dsimp; omega)
      rw [hu_eq] at huv_nz
      rw [hw_eq] at hvw_nz
      exact hvw_nz ((hCond v.1 hv1 hv2).2 huv_nz)

/-- **Theorem 3.2** (`\label{tridiagonal}`, `main.tex:199-220`): for a nonsingular $M$-matrix $A$,
$A^{-1}$ is tridiagonal if and only if $A$ is tridiagonal and satisfies condition (3). -/
theorem nonsingularMMatrix_inv_isTridiagonal_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonsingularMMatrix) :
    A⁻¹.IsTridiagonal ↔ A.IsTridiagonal ∧ SatisfiesTridiagCond A := by
  constructor
  · intro hInvTri
    refine ⟨?_, ?_⟩
    · rw [isTridiagonal_iff]
      intro i j hij
      by_contra hne
      have hij_ne : i ≠ j := by rintro rfl; omega
      have hpath : (matrixDigraph A).IsDirectedPathFromTo [i, j] i j := by
        rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
        refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
        · simp [hij_ne]
        · exact List.isChain_cons_cons.mpr
            ⟨(matrixDigraph_adj A i j).mpr ⟨hij_ne, hne⟩, List.isChain_singleton j⟩
      have hpos : 0 < A⁻¹ i j := (inv_offDiag_pos_iff_exists_path hA i j).mpr ⟨[i, j], hpath⟩
      have hzero : A⁻¹ i j = 0 := hInvTri i j hij
      linarith
    · intro i hi1 hi2
      refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
      · by_contra hnext
        let u : Fin n := ⟨i + 1, hi2⟩
        let v : Fin n := ⟨i, by omega⟩
        let w : Fin n := ⟨i - 1, by omega⟩
        have huv : u ≠ v := by intro h; have := congrArg Fin.val h; dsimp [u, v] at this; omega
        have hvw : v ≠ w := by intro h; have := congrArg Fin.val h; dsimp [v, w] at this; omega
        have huw : u ≠ w := by intro h; have := congrArg Fin.val h; dsimp [u, w] at this; omega
        have hpath : (matrixDigraph A).IsDirectedPathFromTo [u, v, w] u w := by
          rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
          refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
          · simp [huv, huw, hvw]
          · exact List.isChain_cons_cons.mpr ⟨(matrixDigraph_adj A u v).mpr ⟨huv, hnext⟩,
              List.isChain_cons_cons.mpr
                ⟨(matrixDigraph_adj A v w).mpr ⟨hvw, h1⟩, List.isChain_singleton w⟩⟩
        have hpos : 0 < A⁻¹ u w :=
          (inv_offDiag_pos_iff_exists_path hA u w).mpr ⟨[u, v, w], hpath⟩
        have hzero : A⁻¹ u w = 0 := hInvTri u w (Or.inr (by dsimp [u, w]; omega))
        linarith
      · by_contra hnext
        let w : Fin n := ⟨i - 1, by omega⟩
        let v : Fin n := ⟨i, by omega⟩
        let u : Fin n := ⟨i + 1, hi2⟩
        have hwv : w ≠ v := by intro h; have := congrArg Fin.val h; dsimp [w, v] at this; omega
        have hvu : v ≠ u := by intro h; have := congrArg Fin.val h; dsimp [v, u] at this; omega
        have hwu : w ≠ u := by intro h; have := congrArg Fin.val h; dsimp [w, u] at this; omega
        have hpath : (matrixDigraph A).IsDirectedPathFromTo [w, v, u] w u := by
          rw [Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
          refine ⟨⟨List.cons_ne_nil _ _, ?_, ?_⟩, rfl, rfl⟩
          · simp [hwv, hwu, hvu]
          · exact List.isChain_cons_cons.mpr ⟨(matrixDigraph_adj A w v).mpr ⟨hwv, h2⟩,
              List.isChain_cons_cons.mpr
                ⟨(matrixDigraph_adj A v u).mpr ⟨hvu, hnext⟩, List.isChain_singleton u⟩⟩
        have hpos : 0 < A⁻¹ w u :=
          (inv_offDiag_pos_iff_exists_path hA w u).mpr ⟨[w, v, u], hpath⟩
        have hzero : A⁻¹ w u = 0 := hInvTri w u (Or.inl (by dsimp [w, u]; omega))
        linarith
  · rintro ⟨hTri, hCond⟩
    rw [isTridiagonal_iff]
    intro i j hij
    rw [inv_offDiag_eq_zero_iff_not_exists_path hA i j]
    rintro ⟨p, hp⟩
    have hlen := isTridiagonal_satisfiesTridiagCond_path_length_le_two hTri hCond hp.1
    obtain ⟨⟨hne, _, hch⟩, hhead, hlast⟩ := hp
    match p with
    | [] => exact hne rfl
    | [u] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast
      omega
    | [u, v] =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hhead hlast
      have hstep := isTridiagonal_adj_natAbs_eq_one hTri (List.isChain_cons_cons.mp hch).1
      omega
    | _ :: _ :: _ :: _ =>
      simp at hlen

/-- **Theorem 3.3** (`main.tex:224-231`): for a nonsingular $M$-matrix $A$, the following three
conditions are equivalent:
1. $A^{-1}$ is tridiagonal.
2. $A$ is tridiagonal and satisfies condition (3).
3. $A^{-1}$ is tridiagonal and satisfies condition (3). -/
theorem nonsingularMMatrix_tridiagonal_tfae {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsNonsingularMMatrix) :
    List.TFAE [
      A⁻¹.IsTridiagonal,
      A.IsTridiagonal ∧ SatisfiesTridiagCond A,
      A⁻¹.IsTridiagonal ∧ SatisfiesTridiagCond A⁻¹
    ] := by
  tfae_have 1 ↔ 2 := nonsingularMMatrix_inv_isTridiagonal_iff hA
  tfae_have 2 → 3 := fun ⟨hTri, hCond⟩ ↦
    ⟨(nonsingularMMatrix_inv_isTridiagonal_iff hA).mpr ⟨hTri, hCond⟩, hCond.inv hTri⟩
  tfae_have 3 → 1 := fun h ↦ h.1
  tfae_finish

end MainTheorems

/-! ### Examples 3.4 and 3.5: Parametric and Numerical $4 \times 4$ Matrices -/

section Examples

/-- The $4 \times 4$ parametric tridiagonal matrix $A$ of Example 3.4 (`main.tex:235-240`). -/
def ex34Matrix (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![a₁₁, a₁₂, 0, 0], ![0, a₂₂, 0, 0], ![0, a₃₂, a₃₃, a₃₄], ![0, 0, 0, a₄₄]]

/-- Entrywise evaluation of `ex34Matrix`. -/
@[simp]
theorem ex34Matrix_apply (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) (i j : Fin 4) :
    ex34Matrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ i j =
      (![![a₁₁, a₁₂, 0, 0], ![0, a₂₂, 0, 0], ![0, a₃₂, a₃₃, a₃₄], ![0, 0, 0, a₄₄]]) i j := by
  rfl

/-- The explicit $4 \times 4$ inverse matrix $A^{-1}$ of Example 3.4 (`main.tex:243-249`). -/
noncomputable def ex34InvMatrix (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![1 / a₁₁, -(a₁₂ / (a₁₁ * a₂₂)), 0, 0],
      ![0, 1 / a₂₂, 0, 0],
      ![0, -(a₃₂ / (a₂₂ * a₃₃)), 1 / a₃₃, -(a₃₄ / (a₃₃ * a₄₄))],
      ![0, 0, 0, 1 / a₄₄]]

/-- Entrywise evaluation of `ex34InvMatrix`. -/
@[simp]
theorem ex34InvMatrix_apply (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) (i j : Fin 4) :
    ex34InvMatrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ i j =
      (![![1 / a₁₁, -(a₁₂ / (a₁₁ * a₂₂)), 0, 0],
        ![0, 1 / a₂₂, 0, 0],
        ![0, -(a₃₂ / (a₂₂ * a₃₃)), 1 / a₃₃, -(a₃₄ / (a₃₃ * a₄₄))],
        ![0, 0, 0, 1 / a₄₄]]) i j := by
  rfl

/-- `ex34Matrix` is tridiagonal for all parameter values. -/
theorem ex34Matrix_isTridiagonal (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) :
    (ex34Matrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄).IsTridiagonal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- `ex34Matrix` satisfies condition (3) for all parameter values. -/
theorem ex34Matrix_satisfiesTridiagCond (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) :
    SatisfiesTridiagCond (ex34Matrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄) := by
  intro i hi1 hi2
  have hi_cases : i = 1 ∨ i = 2 := by omega
  rcases hi_cases with rfl | rfl <;> simp

/-- Verification of $A^{-1}$ for Example 3.4 whenever all diagonal entries are nonzero. -/
theorem ex34Matrix_inv {a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ}
    (ha₁₁ : a₁₁ ≠ 0) (ha₂₂ : a₂₂ ≠ 0) (ha₃₃ : a₃₃ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) :
    (ex34Matrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄)⁻¹ =
      ex34InvMatrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ := by
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;>
    ring

/-- `ex34InvMatrix` is tridiagonal for all parameter values. -/
theorem ex34InvMatrix_isTridiagonal (a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) :
    (ex34InvMatrix a₁₁ a₁₂ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄).IsTridiagonal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Concrete numerical instantiation of Example 3.4 (`a₁₁ = a₂₂ = a₃₃ = a₄₄ = 4`,
`a₁₂ = a₃₂ = a₃₄ = -1`) is a nonsingular $M$-matrix. -/
theorem isNonsingularMMatrix_ex34NumMatrix :
    (ex34Matrix 4 (-1) 4 (-1) 4 (-1) 4).IsNonsingularMMatrix := by
  refine isNonsingularMMatrix_of_rowSum_pos ?_ ?_
  · rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- The inverse of the numerical $M$-matrix in Example 3.4 is tridiagonal. -/
theorem ex34NumMatrix_inv_isTridiagonal :
    (ex34Matrix 4 (-1) 4 (-1) 4 (-1) 4)⁻¹.IsTridiagonal :=
  (nonsingularMMatrix_inv_isTridiagonal_iff isNonsingularMMatrix_ex34NumMatrix).mpr
    ⟨ex34Matrix_isTridiagonal 4 (-1) 4 (-1) 4 (-1) 4,
      ex34Matrix_satisfiesTridiagCond 4 (-1) 4 (-1) 4 (-1) 4⟩

/-- The $4 \times 4$ parametric tridiagonal matrix $B$ of Example 3.5 (`main.tex:254-259`),
obtained from `ex34Matrix` by inserting the nonzero $(2, 1)$ (0-indexed `(1, 0)`) entry `a₂₁`. -/
def ex35Matrix (a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![a₁₁, a₁₂, 0, 0], ![a₂₁, a₂₂, 0, 0], ![0, a₃₂, a₃₃, a₃₄], ![0, 0, 0, a₄₄]]

/-- Entrywise evaluation of `ex35Matrix`. -/
@[simp]
theorem ex35Matrix_apply (a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) (i j : Fin 4) :
    ex35Matrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ i j =
      (![![a₁₁, a₁₂, 0, 0], ![a₂₁, a₂₂, 0, 0], ![0, a₃₂, a₃₃, a₃₄], ![0, 0, 0, a₄₄]]) i j := by
  rfl

/-- The explicit $4 \times 4$ inverse matrix $B^{-1}$ of Example 3.5 (`main.tex:261-266`), with
$\gamma = a_{11} a_{22} - a_{12} a_{21}$. -/
noncomputable def ex35InvMatrix (a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let γ := a₁₁ * a₂₂ - a₁₂ * a₂₁
  Matrix.of
    ![![a₂₂ / γ, -(a₁₂ / γ), 0, 0],
      ![-(a₂₁ / γ), a₁₁ / γ, 0, 0],
      ![a₂₁ * a₃₂ / (γ * a₃₃), -(a₁₁ * a₃₂ / (γ * a₃₃)), 1 / a₃₃, -(a₃₄ / (a₃₃ * a₄₄))],
      ![0, 0, 0, 1 / a₄₄]]

/-- Entrywise evaluation of `ex35InvMatrix`. -/
@[simp]
theorem ex35InvMatrix_apply (a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) (i j : Fin 4) :
    ex35InvMatrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ i j =
      let γ := a₁₁ * a₂₂ - a₁₂ * a₂₁
      (![![a₂₂ / γ, -(a₁₂ / γ), 0, 0],
        ![-(a₂₁ / γ), a₁₁ / γ, 0, 0],
        ![a₂₁ * a₃₂ / (γ * a₃₃), -(a₁₁ * a₃₂ / (γ * a₃₃)), 1 / a₃₃, -(a₃₄ / (a₃₃ * a₄₄))],
        ![0, 0, 0, 1 / a₄₄]]) i j := by
  rfl

/-- `ex35Matrix` is tridiagonal for all parameter values. -/
theorem ex35Matrix_isTridiagonal (a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ) :
    (ex35Matrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄).IsTridiagonal := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Whenever `a₂₁ ≠ 0` and `a₃₂ ≠ 0`, `ex35Matrix` violates condition (3) at $i = 2$ (0-indexed
`i = 1`), since the consecutive subdiagonal entries `B 1 0 = a₂₁` and `B 2 1 = a₃₂` are both
nonzero. -/
theorem not_satisfiesTridiagCond_ex35Matrix {a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ}
    (ha₂₁ : a₂₁ ≠ 0) (ha₃₂ : a₃₂ ≠ 0) :
    ¬ SatisfiesTridiagCond (ex35Matrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄) := by
  intro hCond
  have h := (hCond 1 le_rfl (by decide)).1
  simp [ha₂₁, ha₃₂] at h

/-- Verification of $B^{-1}$ for Example 3.5 whenever $\gamma = a_{11}a_{22} - a_{12}a_{21} \neq 0$,
$a_{33} \neq 0$, and $a_{44} \neq 0$. -/
theorem ex35Matrix_inv {a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ}
    (hγ : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (ha₃₃ : a₃₃ ≠ 0) (ha₄₄ : a₄₄ ≠ 0) :
    (ex35Matrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄)⁻¹ =
      ex35InvMatrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ := by
  have hγ' : a₁₁ * a₂₂ - a₂₁ * a₁₂ ≠ 0 := by
    convert hγ using 1
    ring
  refine inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp <;>
    ring

/-- Whenever $\gamma \neq 0$, $a_{21} \neq 0$, $a_{32} \neq 0$, and $a_{33} \neq 0$, the `(2, 0)`
entry of `ex35InvMatrix` equals `a₂₁ * a₃₂ / (γ * a₃₃) ≠ 0`, so `ex35InvMatrix` is not
tridiagonal. -/
theorem not_isTridiagonal_ex35Matrix_inv {a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ : ℝ}
    (hγ : a₁₁ * a₂₂ - a₁₂ * a₂₁ ≠ 0) (ha₂₁ : a₂₁ ≠ 0) (ha₃₂ : a₃₂ ≠ 0) (ha₃₃ : a₃₃ ≠ 0) :
    ¬ (ex35InvMatrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄).IsTridiagonal := by
  intro hTri
  have hzero : ex35InvMatrix a₁₁ a₁₂ a₂₁ a₂₂ a₃₂ a₃₃ a₃₄ a₄₄ 2 0 = 0 :=
    hTri 2 0 (Or.inr (by decide))
  simp [hγ, ha₂₁, ha₃₂, ha₃₃] at hzero

/-- Concrete numerical instantiation of Example 3.5 (`a₁₁ = a₂₂ = a₃₃ = a₄₄ = 4`,
`a₁₂ = a₂₁ = a₃₂ = a₃₄ = -1`, $\gamma = 15 > 0$) is a nonsingular $M$-matrix. -/
theorem isNonsingularMMatrix_ex35NumMatrix :
    (ex35Matrix 4 (-1) (-1) 4 (-1) 4 (-1) 4).IsNonsingularMMatrix := by
  refine isNonsingularMMatrix_of_rowSum_pos ?_ ?_
  · rw [isZMatrix_iff]
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num
  · intro i
    fin_cases i <;> norm_num [Fin.sum_univ_four]

/-- The inverse of the numerical $M$-matrix in Example 3.5 is not tridiagonal. -/
theorem not_isTridiagonal_ex35NumMatrix_inv :
    ¬ (ex35Matrix 4 (-1) (-1) 4 (-1) 4 (-1) 4)⁻¹.IsTridiagonal := by
  rw [ex35Matrix_inv (by norm_num) (by norm_num) (by norm_num)]
  exact not_isTridiagonal_ex35Matrix_inv (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Examples

end Papers.arxiv_2412_18611
