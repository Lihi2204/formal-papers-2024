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

public import Papers.arxiv_2412_00003.DigraphBdsw
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import TauCeti.LinearAlgebra.Matrix.Determinant.Jacobi
public import TauCeti.LinearAlgebra.Matrix.Minor
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.GroupTheory.Perm.List
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Graph-Theoretic Inverse Formulas and Complementary Minors

This module formalizes Maybee's graph-theoretic formula for the entries of the inverse of a
nonsingular matrix, its specialization to unipathic and bdsw matrices, the counterexample showing
that a nonsingular full matrix need not have a bdsw inverse, and Karlin's complementary minor
formula, covering Section 2 (lines 352–403) of Pratihar and Sivakumar, *Inverse $Z$-matrices with
the bi-diagonal south-west structure* (`arXiv:2412.00003`).

## Main declarations

- `pathWeight`, `pathEdgeLength`, `pathCompl`, `directedPathsFinset`: graph-theoretic path weights,
  edge lengths, complementary vertex sets, and finite path enumeration.
- `inv_apply_self_eq_principalMinor_div_det`, `inv_apply_ne_eq_sum_directedPaths`: Maybee's
  graph-theoretic formula for the diagonal and off-diagonal entries of $A^{-1}$.
- `IsUnipathicMatrix.inv_apply_ne_eq`, `IsUnipathicMatrix.inv_apply_ne_eq_zero`: specialization to
  nonsingular unipathic matrices.
- `IsBdsw.isFullMatrix_inv`: the inverse of a nonsingular bdsw matrix is a full matrix.
- `remark29Matrix`, `isUnit_remark29Matrix`, `isFullMatrix_remark29Matrix`,
  `remark29Matrix_inv_eq`, `not_isBdsw_remark29Matrix_inv`: explicit $3 \times 3$ counterexample
  showing that the inverse of a nonsingular full matrix need not be bdsw.
- `det_submatrix_inv_eq`, `det_submatrix_eq_inv_compl`, `neg_one_pow_oneBased_eq`: Karlin's
  complementary minor formula for submatrices of $A^{-1}$ and $A$.

## Source correspondence

- `main.tex`:
  - Lines 352–358 (Theorem 2.6, `\label{entries of $A^{-1}$}`):
    `inv_apply_self_eq_principalMinor_div_det`, `inv_apply_ne_eq_sum_directedPaths`.
  - Lines 360–366 (Corollary 2.7): `IsUnipathicMatrix.inv_apply_ne_eq`,
    `IsUnipathicMatrix.inv_apply_ne_eq_zero`.
  - Lines 369–374 (Lemma 2.8):
    `IsBdsw.isFullMatrix_inv`.
  - Lines 376–386 (Remark 2.9): `remark29Matrix`, `isUnit_remark29Matrix`,
    `isFullMatrix_remark29Matrix`, `remark29Matrix_inv_eq`, `not_isBdsw_remark29Matrix_inv`.
  - Lines 390–403 (Lemma 2.10): `det_submatrix_inv_eq`,
    `det_submatrix_eq_inv_compl`, `neg_one_pow_oneBased_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_00003

open Matrix Finset

/-! ### Section 3: Maybee's Graph-Theoretic Inverse Formula and Consequences -/

section MaybeeInverse

/-- The path weight $A[p]$ along a vertex list $p = [v_0, v_1, \dots, v_l]$, given by the product
$\prod_{r=0}^{l-1} A_{v_r, v_{r+1}}$ (with empty and singleton paths having weight `1`). -/
def pathWeight {ι R : Type*} [Mul R] [One R] (A : Matrix ι ι R) : List ι → R
  | [] => 1
  | [_] => 1
  | u :: v :: rest => A u v * pathWeight A (v :: rest)

/-- Path weight of the empty vertex list is `1`. -/
@[simp]
theorem pathWeight_nil {ι R : Type*} [Mul R] [One R] (A : Matrix ι ι R) :
    pathWeight A [] = 1 :=
  rfl

/-- Path weight of a singleton vertex list is `1`. -/
@[simp]
theorem pathWeight_singleton {ι R : Type*} [Mul R] [One R] (A : Matrix ι ι R) (v : ι) :
    pathWeight A [v] = 1 :=
  rfl

/-- Recursive unfolding of `pathWeight` on lists of length at least `2`. -/
@[simp]
theorem pathWeight_cons_cons {ι R : Type*} [Mul R] [One R] (A : Matrix ι ι R) (u v : ι)
    (rest : List ι) :
    pathWeight A (u :: v :: rest) = A u v * pathWeight A (v :: rest) :=
  rfl

/-- Every directed path in $\mathcal{D}(A)$ has nonzero path weight over a nontrivial ring without
zero divisors. -/
theorem pathWeight_ne_zero_of_isDirectedPath {ι R : Type*} [Ring R] [NoZeroDivisors R]
    [Nontrivial R] {A : Matrix ι ι R} {P : List ι}
    (hP : (matrixDigraph A).IsDirectedPath P) :
    pathWeight A P ≠ 0 := by
  rcases hP with ⟨hne, hnd, hchain⟩
  induction P with
  | nil => exact absurd rfl hne
  | cons u rest ih =>
    cases rest with
    | nil => simp
    | cons v tail =>
      have hstep := List.isChain_cons_cons.mp hchain
      have huv : A u v ≠ 0 := hstep.1
      have hrest : pathWeight A (v :: tail) ≠ 0 := ih (List.cons_ne_nil _ _) hnd.of_cons hstep.2
      simpa using mul_ne_zero huv hrest

private lemma pathWeight_eq_zero_of_not_isChain {ι R : Type*} [MulZeroOneClass R]
    (A : Matrix ι ι R) {P : List ι} (h : ¬ P.IsChain (matrixDigraph A).Adj) :
    pathWeight A P = 0 := by
  induction P with
  | nil => exact absurd .nil h
  | cons u rest ih =>
    cases rest with
    | nil => exact absurd (List.isChain_singleton u) h
    | cons v tail =>
      rw [List.isChain_cons_cons, not_and] at h
      by_cases huv : A u v = 0
      · simp [huv]
      · have huv' : (matrixDigraph A).Adj u v := huv
        simp [ih (h huv')]

/-- The edge length $l(p) = \mathrm{length}(p) - 1$ of a vertex list $p$. -/
def pathEdgeLength {ι : Type*} (P : List ι) : ℕ :=
  P.length - 1

/-- Definitional unfolding of `pathEdgeLength`. -/
lemma pathEdgeLength_def {ι : Type*} (P : List ι) : pathEdgeLength P = P.length - 1 :=
  rfl

/-- The edge length of the empty vertex list is `0`. -/
@[simp]
theorem pathEdgeLength_nil {ι : Type*} : pathEdgeLength ([] : List ι) = 0 :=
  rfl

/-- The edge length of a singleton path is `0`. -/
@[simp]
theorem pathEdgeLength_singleton {ι : Type*} (v : ι) : pathEdgeLength [v] = 0 :=
  rfl

/-- The edge length of `u :: v :: rest` is `rest.length + 1`. -/
@[simp]
theorem pathEdgeLength_cons_cons {ι : Type*} (u v : ι) (rest : List ι) :
    pathEdgeLength (u :: v :: rest) = rest.length + 1 :=
  rfl

/-- The complementary vertex finset $V(p)$ of vertices in `ι` not belonging to `P`. -/
def pathCompl {ι : Type*} [Fintype ι] [DecidableEq ι] (P : List ι) : Finset ι :=
  P.toFinsetᶜ

/-- Definitional unfolding of `pathCompl`. -/
lemma pathCompl_def {ι : Type*} [Fintype ι] [DecidableEq ι] (P : List ι) :
    pathCompl P = P.toFinsetᶜ :=
  rfl

/-- Membership characterization for `pathCompl`. -/
@[simp, grind =]
theorem mem_pathCompl {ι : Type*} [Fintype ι] [DecidableEq ι] {P : List ι} {v : ι} :
    v ∈ pathCompl P ↔ v ∉ P := by
  simp [pathCompl]

/-- The finite set of all lists of length `k` with entries in `ι`. -/
def listsOfLen (ι : Type*) [Fintype ι] [DecidableEq ι] : ℕ → Finset (List ι)
  | 0 => {[]}
  | k + 1 => Finset.univ.biUnion fun x : ι ↦ (listsOfLen ι k).image (x :: ·)

/-- Membership in `listsOfLen ι k` characterizes lists of length `k`. -/
lemma mem_listsOfLen_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (L : List ι) :
    L ∈ listsOfLen ι k ↔ L.length = k := by
  induction k generalizing L with
  | zero => simp [listsOfLen]
  | succ k ih =>
    cases L with
    | nil => simp [listsOfLen]
    | cons x xs =>
      simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨y, L', hL', _, hL⟩
        subst hL
        exact (ih L').mp hL'
      · intro hlen
        exact ⟨x, xs, (ih xs).mpr hlen, rfl, rfl⟩

/-- The finite set of all duplicate-free lists over a finite type `ι`. -/
def allNodupLists (ι : Type*) [Fintype ι] [DecidableEq ι] : Finset (List ι) :=
  ((Finset.range (Fintype.card ι + 1)).biUnion (listsOfLen ι)).filter List.Nodup

/-- Membership in `allNodupLists ι` characterizes duplicate-free lists. -/
lemma mem_allNodupLists_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (P : List ι) :
    P ∈ allNodupLists ι ↔ P.Nodup := by
  simp only [allNodupLists, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range,
    mem_listsOfLen_iff]
  refine ⟨fun h ↦ h.2, fun hnd ↦ ⟨⟨P.length, ?_, rfl⟩, hnd⟩⟩
  have hcard : P.length ≤ Fintype.card ι := by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_univ _
  omega

/-- The finite set of all simple directed paths from `i` to `j` in $\mathcal{D}(A)$. -/
noncomputable def directedPathsFinset {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) (i j : ι) : Finset (List ι) := by
  classical
  exact (allNodupLists ι).filter fun P ↦
    P ≠ [] ∧ P.IsChain (matrixDigraph A).Adj ∧ P.head? = some i ∧ P.getLast? = some j

/-- Membership in `directedPathsFinset A i j` characterizes simple directed paths from `i` to `j`
in $\mathcal{D}(A)$. -/
@[simp, grind =]
theorem mem_directedPathsFinset_iff {ι R : Type*} [Fintype ι] [DecidableEq ι] [Zero R]
    (A : Matrix ι ι R) (i j : ι) (P : List ι) :
    P ∈ directedPathsFinset A i j ↔ (matrixDigraph A).IsDirectedPathFromTo P i j := by
  classical
  simp only [directedPathsFinset, Finset.mem_filter, mem_allNodupLists_iff,
    Digraph.isDirectedPathFromTo_iff, Digraph.isDirectedPath_iff]
  tauto

private lemma sign_formPerm_of_nodup {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {P : List ι}, P ≠ [] → P.Nodup → Equiv.Perm.sign P.formPerm = (-1 : ℤˣ) ^ (P.length - 1)
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by simp
  | x :: y :: rest, _, hnd => by
    have hxy : x ≠ y := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
    have ih := sign_formPerm_of_nodup (List.cons_ne_nil y rest) hnd.of_cons
    rw [List.formPerm_cons_cons, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy, ih]
    simp only [List.length_cons, Nat.add_sub_cancel, pow_succ']

private lemma inv_apply_eq_det_updateRow_div {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hA : IsUnit A) (i j : ι) :
    A⁻¹ i j = (A.updateRow j (Pi.single i 1)).det / A.det := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hmul : A.det * A⁻¹ i j = (A.updateRow j (Pi.single i 1)).det := by
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, ← mul_assoc,
      Ring.mul_inverse_cancel A.det hdet, one_mul, Matrix.adjugate_apply]
  exact eq_div_of_mul_eq hdet.ne_zero (mul_comm A.det (A⁻¹ i j) ▸ hmul)

/-- **Diagonal entries of $A^{-1}$ (Maybee's formula)**: for any nonsingular matrix `A` over a
field, $(A^{-1})_{ii} = \det A(i) / \det A$. -/
theorem inv_apply_self_eq_principalMinor_div_det {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {A : Matrix ι ι K} (hA : IsUnit A) (i : ι) :
    A⁻¹ i i = A.principalMinor ({i}ᶜ) / A.det := by
  rw [inv_apply_eq_det_updateRow_div hA i i]
  congr 1
  set M : Matrix ι ι K := A.updateRow i (Pi.single i (1 : K))
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  have hfilter :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x)) =
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ i = i),
          (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x) := by
    have hzero_sum :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ¬ σ i = i),
          (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x)) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hzero : M i (σ i) = 0 := by simp [M, hσ]
      have hprod : (∏ x : ι, M x (σ x)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprod, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm ι ↦ σ i = i),
      hzero_sum, add_zero]
  rw [hfilter]
  have hbij :
      (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ σ i = i),
          (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x)) =
        ∑ τ : Equiv.Perm ↥({i}ᶜ : Finset ι),
          (Equiv.Perm.sign τ : K) *
            ∏ x : ↥({i}ᶜ : Finset ι), A x.1 (τ x).1 := by
    symm
    refine Finset.sum_bij
      (fun (τ : Equiv.Perm ↥({i}ᶜ : Finset ι)) _ ↦ Equiv.Perm.ofSubtype τ) ?_ ?_ ?_ ?_
    · intro τ _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp)
    · intro τ₁ _ τ₂ _ hEq
      ext x
      have h1 := congrArg (fun (σ : Equiv.Perm ι) ↦ σ x.1) hEq
      simpa [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] using h1
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hpres : ∀ x : ι, (σ x ∈ ({i}ᶜ : Finset ι)) ↔ (x ∈ ({i}ᶜ : Finset ι)) := fun x ↦ by
        simp only [Finset.mem_compl, Finset.mem_singleton]
        conv_lhs => rw [← hσ, σ.injective.eq_iff]
      refine ⟨σ.subtypePerm hpres, Finset.mem_univ _, ?_⟩
      ext x
      by_cases hx : x ∈ ({i}ᶜ : Finset ι)
      · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx, Equiv.Perm.subtypePerm_apply]
      · have hxi : x = i := by simpa using hx
        subst x
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx, hσ]
    · intro τ _
      rw [Equiv.Perm.sign_ofSubtype]
      congr 1
      have hsplit : (∏ x : ι, M x (Equiv.Perm.ofSubtype τ x)) =
          M i (Equiv.Perm.ofSubtype τ i) *
            ∏ x : ↥({i}ᶜ : Finset ι), M x.1 (Equiv.Perm.ofSubtype τ x.1) := by
        rw [← Finset.prod_compl_mul_prod ({i}ᶜ : Finset ι)
          (fun x ↦ M x (Equiv.Perm.ofSubtype τ x)), compl_compl, Finset.prod_singleton]
        congr 1
        exact (Finset.prod_coe_sort ({i}ᶜ : Finset ι)
          (fun x ↦ M x (Equiv.Perm.ofSubtype τ x))).symm
      rw [hsplit]
      have hi1 : M i (Equiv.Perm.ofSubtype τ i) = 1 := by
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ (by simp)]
        simp [M]
      rw [hi1, one_mul]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hxne : x.1 ≠ i := fun h ↦ (Finset.mem_compl.mp x.2) (Finset.mem_singleton.mpr h)
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ x.2]
      simp [M, hxne]
  rw [hbij, Matrix.principalMinor_def,
    ← Matrix.det_transpose
      (A.submatrix (Subtype.val : ↥({i}ᶜ : Finset ι) → ι)
        (Subtype.val : ↥({i}ᶜ : Finset ι) → ι)),
    Matrix.det_apply']
  simp

private def allSimplePaths {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) :
    Finset (List ι) := by
  classical
  exact (allNodupLists ι).filter fun P ↦ P ≠ [] ∧ P.head? = some i ∧ P.getLast? = some j

private lemma mem_allSimplePaths_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι)
    (P : List ι) :
    P ∈ allSimplePaths i j ↔ P ≠ [] ∧ P.Nodup ∧ P.head? = some i ∧ P.getLast? = some j := by
  classical
  simp only [allSimplePaths, Finset.mem_filter, mem_allNodupLists_iff]
  tauto

private lemma pathWeight_eq_prod_dropLast {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) :
    ∀ {P : List ι} (σ : Equiv.Perm ι), P ≠ [] → P.Nodup →
      (∀ k : ℕ, (hk : k + 1 < P.length) → σ P[k] = P[k + 1]) →
      (∏ x ∈ P.dropLast.toFinset, A x (σ x)) = pathWeight A P
  | [], _, hne, _, _ => absurd rfl hne
  | [x], _, _, _, _ => by simp
  | x :: y :: rest, σ, _, hnd, hσ => by
    have hdrop : (x :: y :: rest).dropLast = x :: (y :: rest).dropLast := rfl
    have hx_not : x ∉ (y :: rest).dropLast :=
      fun h ↦ (List.nodup_cons.mp hnd).1 (List.mem_of_mem_dropLast h)
    rw [hdrop, List.toFinset_cons, Finset.prod_insert (by simpa using hx_not)]
    have hxσ : σ x = y := hσ 0 (by simp)
    have ih := pathWeight_eq_prod_dropLast A σ (List.cons_ne_nil y rest) hnd.of_cons
      (fun k hk ↦ hσ (k + 1) (Nat.succ_lt_succ hk))
    rw [hxσ, ih, pathWeight_cons_cons]

private lemma formPerm_apply_getLast_of_head_getLast {ι : Type*} [DecidableEq ι]
    {P : List ι} {i j : ι} (hhead : P.head? = some i) (hlast : P.getLast? = some j) :
    P.formPerm j = i := by
  cases P with
  | nil => simp at hhead
  | cons a xs =>
    have ha : a = i := by simpa using hhead
    subst a
    have hgl : (i :: xs).getLast (List.cons_ne_nil _ _) = j := by
      simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil i xs)] using hlast
    rw [← hgl]
    exact List.formPerm_apply_getLast i xs

private lemma permCycleList_formPerm_mul_ofSubtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {i j : ι} {P : List ι} (hP : P ≠ [] ∧ P.Nodup ∧ P.head? = some i ∧ P.getLast? = some j)
    (τ : Equiv.Perm ↥(pathCompl P)) :
    let σ : Equiv.Perm ι := P.formPerm * Equiv.Perm.ofSubtype τ
    Digraph.permCycleList σ i = P := by
  rcases hP with ⟨hne, hnd, hhead, _⟩
  intro σ
  have hσ_mem : ∀ x ∈ P, σ x = P.formPerm x := fun x hx ↦ by
    have hx' : x ∉ pathCompl P := by simpa using hx
    simp [σ, Equiv.Perm.ofSubtype_apply_of_not_mem τ hx']
  have hiter : ∀ k : ℕ, (hk : k < P.length) → (σ^[k]) i = P[k] := by
    intro k
    induction k with
    | zero =>
      intro hk
      simpa [List.head?_eq_some_head hne, List.head_eq_getElem_zero] using hhead.symm
    | succ k ih =>
      intro hk
      rw [Function.iterate_succ_apply', ih (Nat.lt_of_succ_lt hk),
        hσ_mem _ (List.getElem_mem _)]
      exact List.formPerm_apply_lt_getElem P hnd k hk
  have hper_pt : (σ^[P.length]) i = i := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hne).ne'
    rw [hm, Function.iterate_succ_apply', hiter m (by omega),
      hσ_mem _ (List.getElem_mem _)]
    have hlast : P[m]'(by omega) = P.getLast hne := by
      rw [List.getLast_eq_getElem]; congr 1; omega
    rw [hlast]
    cases P with
    | nil => exact absurd rfl hne
    | cons a xs =>
      have ha : a = i := by simpa using hhead
      subst a
      exact List.formPerm_apply_getLast i xs
  have hper_eq : Function.minimalPeriod σ i = P.length := by
    have hle : Function.minimalPeriod σ i ≤ P.length :=
      Function.IsPeriodicPt.minimalPeriod_le (List.length_pos_iff.mpr hne) hper_pt
    refine le_antisymm hle ?_
    by_contra hlt
    have hlt' : Function.minimalPeriod σ i < P.length := lt_of_not_ge hlt
    have heq := (Function.isPeriodicPt_minimalPeriod σ i).eq
    rw [hiter _ hlt'] at heq
    have heq0 : P[Function.minimalPeriod σ i]'hlt' = P[0]'(List.length_pos_iff.mpr hne) :=
      heq.trans (hiter 0 (List.length_pos_iff.mpr hne))
    have hidx : (⟨Function.minimalPeriod σ i, hlt'⟩ : Fin P.length) =
        ⟨0, List.length_pos_iff.mpr hne⟩ :=
      (List.nodup_iff_injective_getElem.mp hnd) heq0
    have h0 : Function.minimalPeriod σ i = 0 := congrArg Fin.val hidx
    have hpos : 0 < Function.minimalPeriod σ i :=
      Function.minimalPeriod_pos_of_mem_periodicPts
        ⟨P.length, List.length_pos_iff.mpr hne, hper_pt⟩
    omega
  rw [Digraph.permCycleList_def, hper_eq]
  refine List.ext_getElem (by simp) fun k hk₁ hk₂ ↦ ?_
  simp [hiter k hk₂]

/-- **Off-diagonal entries of $A^{-1}$ (Maybee's formula)**: for any nonsingular matrix `A` over
a field and `i ≠ j`,
`(A⁻¹) i j = (1 / A.det) * ∑ P ∈ directedPathsFinset A i j, (-1) ^ l(P) * A[P] * det A[V(P)]`.
-/
theorem inv_apply_ne_eq_sum_directedPaths {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hA : IsUnit A) {i j : ι} (hij : i ≠ j) :
    A⁻¹ i j = (1 / A.det) *
      ∑ P ∈ directedPathsFinset A i j,
        (-1 : K) ^ pathEdgeLength P * pathWeight A P * A.principalMinor (pathCompl P) := by
  classical
  rw [inv_apply_eq_det_updateRow_div hA i j, one_div, div_eq_inv_mul]
  congr 1
  set M : Matrix ι ι K := A.updateRow j (Pi.single i (1 : K))
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  simp only [Matrix.transpose_apply]
  let S : Finset (Equiv.Perm ι) := Finset.univ.filter fun σ : Equiv.Perm ι ↦ σ j = i
  have hfilter :
      (∑ σ : Equiv.Perm ι, (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x)) =
        ∑ σ ∈ S, (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x) := by
    have hzero_sum :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm ι ↦ ¬ σ j = i),
          (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x)) = 0 := by
      refine Finset.sum_eq_zero fun σ hσ ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hzero : M j (σ j) = 0 := by simp [M, hσ]
      have hprod : (∏ x : ι, M x (σ x)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) hzero
      rw [hprod, mul_zero]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun σ : Equiv.Perm ι ↦ σ j = i),
      hzero_sum, add_zero]
  rw [hfilter]
  have hbij :
      (∑ σ ∈ S, (Equiv.Perm.sign σ : K) * ∏ x : ι, M x (σ x)) =
        ∑ Pτ ∈ (allSimplePaths i j).sigma
            (fun P ↦ (Finset.univ : Finset (Equiv.Perm ↥(pathCompl P)))),
          (Equiv.Perm.sign (Pτ.1.formPerm * Equiv.Perm.ofSubtype Pτ.2) : K) *
            ∏ x : ι, M x ((Pτ.1.formPerm * Equiv.Perm.ofSubtype Pτ.2) x) := by
    symm
    refine Finset.sum_bij (fun Pτ _ ↦ Pτ.1.formPerm * Equiv.Perm.ofSubtype Pτ.2) ?_ ?_ ?_ ?_
    · intro ⟨P, τ⟩ hPτ
      simp only [Finset.mem_sigma, mem_allSimplePaths_iff, Finset.mem_univ, and_true] at hPτ
      rcases hPτ with ⟨_, _, hhead, hlast⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      have hj_mem : j ∈ P := List.mem_of_getLast? hlast
      rw [Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hj_mem)]
      exact formPerm_apply_getLast_of_head_getLast hhead hlast
    · intro ⟨P₁, τ₁⟩ h₁ ⟨P₂, τ₂⟩ h₂ hEq
      simp only [Finset.mem_sigma, mem_allSimplePaths_iff, Finset.mem_univ, and_true] at h₁ h₂
      have hcyc₁ := permCycleList_formPerm_mul_ofSubtype h₁ τ₁
      have hcyc₂ := permCycleList_formPerm_mul_ofSubtype h₂ τ₂
      have hP : P₁ = P₂ := by rw [← hcyc₁, ← hcyc₂, hEq]
      subst hP
      congr 1
      ext ⟨x, hx⟩
      have h1 := congrArg (fun (σ : Equiv.Perm ι) ↦ σ x) hEq
      have happly : ∀ (τ : Equiv.Perm ↥(pathCompl P₁)),
          (P₁.formPerm * Equiv.Perm.ofSubtype τ) x = (τ ⟨x, hx⟩).1 := fun τ ↦ by
        have htx : (Equiv.Perm.ofSubtype τ x) ∉ P₁ := by
          rw [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
          exact mem_pathCompl.mp (τ ⟨x, hx⟩).2
        rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem htx,
          Equiv.Perm.ofSubtype_apply_of_mem _ hx]
      rw [happly τ₁, happly τ₂] at h1
      exact h1
    · intro σ hσ
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      let P : List ι := Digraph.permCycleList σ i
      have hper : i ∈ Function.periodicPts σ := by
        refine ⟨orderOf σ, orderOf_pos σ, ?_⟩
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow, pow_orderOf_eq_one]
        rfl
      have hp_pos : 0 < Function.minimalPeriod σ i :=
        Function.minimalPeriod_pos_of_mem_periodicPts hper
      have hσi : σ i ≠ i := fun hi ↦ hij (σ.injective (hi.trans hσ.symm))
      have hp_gt1 : 1 < Function.minimalPeriod σ i := by
        by_contra hle
        have heq1 : Function.minimalPeriod σ i = 1 := le_antisymm (not_lt.mp hle) hp_pos
        exact hσi (Function.minimalPeriod_eq_one_iff_isFixedPt.mp heq1)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Function.minimalPeriod σ i ≠ 0)
      have hPne : P ≠ [] := by
        simp [P, Digraph.permCycleList_def, hm]
      have hPnd : P.Nodup := Digraph.permCycleList_nodup σ i
      have hPhead : P.head? = some i := by
        simp [P, Digraph.permCycleList_def, hm, List.range_succ_eq_map]
      have hPlast : P.getLast? = some j := by
        rw [List.getLast?_eq_some_getLast hPne, List.getLast_eq_getElem]
        congr 1
        simp only [P, Digraph.permCycleList_def, hm, List.length_map, List.length_range,
          Nat.succ_sub_one, List.getElem_map, List.getElem_range]
        apply σ.injective
        rw [← Function.iterate_succ_apply' σ m i, ← hm, Function.iterate_minimalPeriod, hσ]
      have hpres : ∀ x : ι, σ x ∈ pathCompl P ↔ x ∈ pathCompl P := fun x ↦ by
        simp only [P, mem_pathCompl, Digraph.mem_permCycleList_iff_sameCycle,
          Equiv.Perm.sameCycle_apply_right]
      let τ : Equiv.Perm ↥(pathCompl P) := σ.subtypePerm hpres
      refine ⟨⟨P, τ⟩, ?_, ?_⟩
      · simp [mem_allSimplePaths_iff, hPne, hPnd, hPhead, hPlast]
      · ext x
        by_cases hx : x ∈ P
        · have hx' : x ∉ pathCompl P := by simpa using hx
          rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ hx']
          obtain ⟨k, hk, hkx⟩ := List.getElem_of_mem hx
          have hkx' : (σ^[k]) i = x := by
            simpa [P, Digraph.permCycleList_def] using hkx
          by_cases hklast : k + 1 < P.length
          · rw [← hkx, List.formPerm_apply_lt_getElem P hPnd k hklast]
            have hsucc : P[k + 1]'hklast = (σ^[k + 1]) i := by
              simp [P, Digraph.permCycleList_def]
            rw [hsucc, Function.iterate_succ_apply', hkx', hkx]
          · have hgl : P[k]'hk = P.getLast hPne := by
              rw [List.getLast_eq_getElem]; congr 1; omega
            have hx_eq : x = j := by
              rw [← hkx, hgl]
              simpa [List.getLast?_eq_some_getLast hPne] using hPlast
            rw [hx_eq, formPerm_apply_getLast_of_head_getLast hPhead hPlast, ← hσ, ← hx_eq]
        · have hx' : x ∈ pathCompl P := by simpa using hx
          have hσx : σ x ∉ P := mem_pathCompl.mp ((hpres x).mpr hx')
          rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_mem τ hx',
            Equiv.Perm.subtypePerm_apply, List.formPerm_apply_of_notMem hσx]
    · intro _ _; rfl
  rw [hbij, Finset.sum_sigma]
  have hinner : ∀ P ∈ allSimplePaths i j,
      (∑ τ : Equiv.Perm ↥(pathCompl P),
        (Equiv.Perm.sign (P.formPerm * Equiv.Perm.ofSubtype τ) : K) *
          ∏ x : ι, M x ((P.formPerm * Equiv.Perm.ofSubtype τ) x)) =
      (-1 : K) ^ pathEdgeLength P * pathWeight A P * A.principalMinor (pathCompl P) := by
    intro P hP
    rw [mem_allSimplePaths_iff] at hP
    rcases hP with ⟨hne, hnd, hhead, hlast⟩
    have hj_mem : j ∈ P := List.mem_of_getLast? hlast
    have hj_not_drop : j ∉ P.dropLast := by
      have hsplit : P.dropLast ++ [j] = P := by
        have hgl : P.getLast hne = j := by
          simpa [List.getLast?_eq_some_getLast hne] using hlast
        rw [← hgl]
        exact List.dropLast_append_getLast hne
      have hnd' : (P.dropLast ++ [j]).Nodup := hsplit.symm ▸ hnd
      intro hmem
      exact (List.nodup_append.mp hnd').2.2 j hmem j (List.mem_singleton_self j) rfl
    have hdrop_eq : insert j P.dropLast.toFinset = P.toFinset := by
      have hsplit : P.dropLast ++ [j] = P := by
        have hgl : P.getLast hne = j := by
          simpa [List.getLast?_eq_some_getLast hne] using hlast
        rw [← hgl]
        exact List.dropLast_append_getLast hne
      conv_rhs => rw [← hsplit]
      ext x; simp
    have hsignP : (Equiv.Perm.sign P.formPerm : K) = (-1 : K) ^ pathEdgeLength P := by
      have h := sign_formPerm_of_nodup hne hnd
      simpa [pathEdgeLength_def] using congrArg (fun (u : ℤˣ) ↦ (u : K)) h
    have hterm : ∀ τ : Equiv.Perm ↥(pathCompl P),
        (Equiv.Perm.sign (P.formPerm * Equiv.Perm.ofSubtype τ) : K) *
          ∏ x : ι, M x ((P.formPerm * Equiv.Perm.ofSubtype τ) x) =
        (-1 : K) ^ pathEdgeLength P * pathWeight A P *
          ((Equiv.Perm.sign τ : K) * ∏ x : ↥(pathCompl P), A x.1 (τ x).1) := by
      intro τ
      let σ := P.formPerm * Equiv.Perm.ofSubtype τ
      have hsign : (Equiv.Perm.sign σ : K) =
          (-1 : K) ^ pathEdgeLength P * (Equiv.Perm.sign τ : K) := by
        simp only [σ, Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Equiv.Perm.sign_ofSubtype,
          hsignP]
      have hprod_split : (∏ x : ι, M x (σ x)) =
          (∏ x ∈ P.toFinset, M x (σ x)) * ∏ x ∈ pathCompl P, M x (σ x) := by
        rw [pathCompl_def]
        exact (Finset.prod_mul_prod_compl P.toFinset (fun x ↦ M x (σ x))).symm
      have hprod_P : (∏ x ∈ P.toFinset, M x (σ x)) = pathWeight A P := by
        rw [← hdrop_eq, Finset.prod_insert (by simp [hj_not_drop])]
        have hσj : σ j = i := by
          rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simpa using hj_mem)]
          exact formPerm_apply_getLast_of_head_getLast hhead hlast
        have hMj : M j (σ j) = 1 := by simp [M, hσj]
        rw [hMj, one_mul]
        have hcongr : (∏ x ∈ P.dropLast.toFinset, M x (σ x)) =
            ∏ x ∈ P.dropLast.toFinset, A x (σ x) := by
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxj : x ≠ j := fun h ↦ hj_not_drop (h ▸ (by simpa using hx))
          simp [M, hxj]
        rw [hcongr]
        refine pathWeight_eq_prod_dropLast A σ hne hnd fun k hk ↦ ?_
        have hmem : P[k]'(Nat.lt_trans (Nat.lt_succ_self k) hk) ∈ P := List.getElem_mem _
        rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem τ (by simp [hmem])]
        exact List.formPerm_apply_lt_getElem P hnd k hk
      have hprod_compl : (∏ x ∈ pathCompl P, M x (σ x)) =
          ∏ x : ↥(pathCompl P), A x.1 (τ x).1 := by
        rw [← Finset.prod_coe_sort (pathCompl P) (fun x ↦ M x (σ x))]
        refine Finset.prod_congr rfl fun x _ ↦ ?_
        have hxj : x.1 ≠ j := fun h ↦ by
          have := x.2
          simp [h, hj_mem] at this
        have hσx : σ x.1 = (τ x).1 := by
          have htx : Equiv.Perm.ofSubtype τ x.1 ∉ P := by
            rw [Equiv.Perm.ofSubtype_apply_of_mem _ x.2]
            exact mem_pathCompl.mp (τ x).2
          rw [Equiv.Perm.mul_apply, List.formPerm_apply_of_notMem htx,
            Equiv.Perm.ofSubtype_apply_of_mem _ x.2]
        simp [M, hxj, hσx]
      rw [hsign, hprod_split, hprod_P, hprod_compl]
      ring
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    rw [Matrix.principalMinor_def,
      ← Matrix.det_transpose
        (A.submatrix (Subtype.val : ↥(pathCompl P) → ι) (Subtype.val : ↥(pathCompl P) → ι)),
      Matrix.det_apply']
    simp
  rw [Finset.sum_congr rfl hinner]
  have hsub : directedPathsFinset A i j ⊆ allSimplePaths i j := by
    intro P hP
    rw [mem_directedPathsFinset_iff] at hP
    rw [mem_allSimplePaths_iff]
    exact ⟨hP.1.ne_nil, hP.1.nodup, hP.2.1, hP.2.2⟩
  symm
  refine Finset.sum_subset hsub fun P hPall hPnot ↦ ?_
  rw [mem_allSimplePaths_iff] at hPall
  rw [mem_directedPathsFinset_iff] at hPnot
  have hnot_chain : ¬ P.IsChain (matrixDigraph A).Adj := fun hc ↦
    hPnot ⟨⟨hPall.1, hPall.2.1, hc⟩, hPall.2.2.1, hPall.2.2.2⟩
  simp [pathWeight_eq_zero_of_not_isChain A hnot_chain]

/-- **Off-diagonal entries of $A^{-1}$ for unipathic matrices**: if `A` is nonsingular and
unipathic and `P` is a directed path from `i` to `j` (`i ≠ j`) in $\mathcal{D}(A)$, then
`(A⁻¹) i j = (-1) ^ l(P) * A[P] * det A[V(P)] / A.det`. -/
theorem IsUnipathicMatrix.inv_apply_ne_eq {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
    {A : Matrix ι ι K} (hA : IsUnit A) (hu : IsUnipathicMatrix A) {i j : ι} (hij : i ≠ j)
    {P : List ι} (hP : (matrixDigraph A).IsDirectedPathFromTo P i j) :
    A⁻¹ i j = (-1 : K) ^ pathEdgeLength P * pathWeight A P * A.principalMinor (pathCompl P) /
      A.det := by
  rw [inv_apply_ne_eq_sum_directedPaths hA hij]
  have hset : directedPathsFinset A i j = {P} := by
    ext Q
    rw [Finset.mem_singleton, mem_directedPathsFinset_iff]
    exact ⟨fun hQ ↦ (isUnipathicMatrix_iff.mp hu) i j Q P hQ hP, fun hQ ↦ hQ ▸ hP⟩
  rw [hset, Finset.sum_singleton, one_div, div_eq_inv_mul]

/-- If `A` is nonsingular and unipathic and there is no directed path from `i` to `j` (`i ≠ j`)
in $\mathcal{D}(A)$, then `(A⁻¹) i j = 0`. -/
theorem IsUnipathicMatrix.inv_apply_ne_eq_zero {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] {A : Matrix ι ι K} (hA : IsUnit A) {i j : ι} (hij : i ≠ j)
    (hno : ¬ ∃ P : List ι, (matrixDigraph A).IsDirectedPathFromTo P i j) :
    A⁻¹ i j = 0 := by
  rw [inv_apply_ne_eq_sum_directedPaths hA hij]
  have hset : directedPathsFinset A i j = ∅ := by
    ext P
    simp only [Finset.notMem_empty, iff_false, mem_directedPathsFinset_iff]
    exact fun hP ↦ hno ⟨P, hP⟩
  simp [hset]

/-- **The inverse of a nonsingular bdsw matrix is a full matrix**. -/
theorem IsBdsw.isFullMatrix_inv {n : ℕ} {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K}
    (hunit : IsUnit A) (hA : IsBdsw A) : IsFullMatrix A⁻¹ := by
  intro i j
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hunit).ne_zero
  by_cases hij : i = j
  · subst hij
    rw [inv_apply_self_eq_principalMinor_div_det hunit i]
    have hproper : ({i}ᶜ : Finset (Fin n)) ≠ Finset.univ := by
      intro h
      have hi : i ∈ ({i}ᶜ : Finset (Fin n)) := h ▸ Finset.mem_univ i
      simp at hi
    exact div_ne_zero (hA.principalMinor_ne_zero hproper) hdet
  · obtain ⟨P, hP, _⟩ := hA.existsUnique_directedPathFromTo i j
    rw [hA.isUnipathicMatrix.inv_apply_ne_eq hunit hij hP]
    have hproper : pathCompl P ≠ Finset.univ := by
      intro h
      have hi_mem : i ∈ P := List.mem_of_head? hP.2.1
      have hi_compl : i ∈ pathCompl P := h ▸ Finset.mem_univ i
      exact (mem_pathCompl.mp hi_compl) hi_mem
    refine div_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) (hA.principalMinor_ne_zero hproper)) hdet
    · exact pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    · exact pathWeight_ne_zero_of_isDirectedPath hP.1

/-- Explicit $3 \times 3$ nonsingular full matrix whose inverse is not bdsw. -/
def remark29Matrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 2, 2], ![1, 1, 1], ![2, 2, 1]]

/-- Explicit inverse of `remark29Matrix`. -/
def remark29MatrixInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-1, 2, 0], ![1, -3, 1], ![0, 2, -1]]

/-- `remark29Matrix * remark29MatrixInv = 1`. -/
theorem remark29Matrix_mul_inv : remark29Matrix * remark29MatrixInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, remark29Matrix, remark29MatrixInv] <;> norm_num

/-- `remark29MatrixInv * remark29Matrix = 1`. -/
theorem remark29MatrixInv_mul : remark29MatrixInv * remark29Matrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, remark29Matrix, remark29MatrixInv] <;> norm_num

/-- `remark29Matrix` is nonsingular. -/
theorem isUnit_remark29Matrix : IsUnit remark29Matrix :=
  ⟨⟨remark29Matrix, remark29MatrixInv, remark29Matrix_mul_inv, remark29MatrixInv_mul⟩, rfl⟩

/-- `remark29Matrix` is a full matrix. -/
theorem isFullMatrix_remark29Matrix : IsFullMatrix remark29Matrix := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [remark29Matrix]

/-- `remark29Matrix⁻¹ = remark29MatrixInv`. -/
theorem remark29Matrix_inv_eq : remark29Matrix⁻¹ = remark29MatrixInv :=
  Matrix.inv_eq_right_inv remark29Matrix_mul_inv

/-- The inverse of `remark29Matrix` is not a bdsw matrix, showing that the converse of
`IsBdsw.isFullMatrix_inv` is false. -/
theorem not_isBdsw_remark29Matrix_inv : ¬ IsBdsw remark29Matrix⁻¹ := by
  rw [remark29Matrix_inv_eq]
  intro h
  have h10 : remark29MatrixInv 1 0 ≠ 0 := by simp [remark29MatrixInv]
  rcases (h 1 0).mp h10 with h1 | h2 | h3 <;> simp_all

end MaybeeInverse

/-! ### Section 4: Karlin's Complementary Minor Formula for $A^{-1}$ -/

section KarlinMinor

private lemma neg_one_pow_compl_sum_eq {n : ℕ} {K : Type*} [Ring K] (α β : Finset (Fin n)) :
    (-1 : K) ^ (∑ i ∈ βᶜ, (i : ℕ) + ∑ j ∈ αᶜ, (j : ℕ)) =
      (-1 : K) ^ (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) := by
  set a : ℕ := ∑ i ∈ βᶜ, (i : ℕ) + ∑ j ∈ αᶜ, (j : ℕ)
  set b : ℕ := ∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)
  have hα : ∑ j ∈ α, (j : ℕ) + ∑ j ∈ αᶜ, (j : ℕ) = ∑ j : Fin n, (j : ℕ) :=
    Finset.sum_add_sum_compl α _
  have hβ : ∑ i ∈ β, (i : ℕ) + ∑ i ∈ βᶜ, (i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
    Finset.sum_add_sum_compl β _
  have hsum : a + b = 2 * ∑ i : Fin n, (i : ℕ) := by
    dsimp only [a, b]
    omega
  have h2 : (-1 : K) ^ a * (-1 : K) ^ b = 1 := by
    rw [← pow_add, hsum, pow_mul, neg_one_sq, one_pow]
  have hsqb : (-1 : K) ^ b * (-1 : K) ^ b = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (-1 : K) ^ a
      = (-1 : K) ^ a * ((-1 : K) ^ b * (-1 : K) ^ b) := by rw [hsqb, mul_one]
    _ = ((-1 : K) ^ a * (-1 : K) ^ b) * (-1 : K) ^ b := by rw [mul_assoc]
    _ = (-1 : K) ^ b := by rw [h2, one_mul]

/-- The 1-based and 0-based sign exponents in Karlin's minor formula yield the same power of
`-1`. -/
theorem neg_one_pow_oneBased_eq {n p : ℕ} {K : Type*} [Ring K] {α β : Finset (Fin n)}
    (hα : α.card = p) (hβ : β.card = p) :
    (-1 : K) ^ (∑ i ∈ α, ((i : ℕ) + 1) + ∑ j ∈ β, ((j : ℕ) + 1)) =
      (-1 : K) ^ (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) := by
  have h1 : ∑ i ∈ α, ((i : ℕ) + 1) = (∑ i ∈ α, (i : ℕ)) + p := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hα]
  have h2 : ∑ j ∈ β, ((j : ℕ) + 1) = (∑ j ∈ β, (j : ℕ)) + p := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, hβ]
  rw [h1, h2, show (∑ i ∈ α, (i : ℕ)) + p + ((∑ j ∈ β, (j : ℕ)) + p) =
    (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) + 2 * p by ring, pow_add, pow_mul, neg_one_sq,
    one_pow, mul_one]

private lemma det_submatrix_compl_compl {n p : ℕ} {R : Type*} [CommRing R]
    (M : Matrix (Fin n) (Fin n) R) {α β : Finset (Fin n)}
    (hα : α.card = p) (hβ : β.card = p)
    (hα' : (αᶜ)ᶜ.card = n - (n - p)) (hβ' : (βᶜ)ᶜ.card = n - (n - p)) :
    (M.submatrix ((αᶜ)ᶜ.orderEmbOfFin hα') ((βᶜ)ᶜ.orderEmbOfFin hβ')).det =
      (M.submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det := by
  have hp : p ≤ n := by simpa [hα] using α.card_le_univ
  have hnp : n - (n - p) = p := Nat.sub_sub_self hp
  rw [← Matrix.det_submatrix_equiv_self (finCongr hnp.symm)]
  congr 1
  ext r c
  simp only [Matrix.submatrix_apply]
  have hleft :
      ((αᶜ)ᶜ.orderEmbOfFin hα') ∘ (finCongr hnp.symm) = α.orderEmbOfFin hα := by
    refine Finset.orderEmbOfFin_unique hα (fun x ↦ ?_) ?_
    · rw [Function.comp_apply]
      simp
    · intro x y hxy
      exact ((αᶜ)ᶜ.orderEmbOfFin hα').strictMono (by simpa using hxy)
  have hright :
      ((βᶜ)ᶜ.orderEmbOfFin hβ') ∘ (finCongr hnp.symm) = β.orderEmbOfFin hβ := by
    refine Finset.orderEmbOfFin_unique hβ (fun x ↦ ?_) ?_
    · rw [Function.comp_apply]
      simp
    · intro x y hxy
      exact ((βᶜ)ᶜ.orderEmbOfFin hβ').strictMono (by simpa using hxy)
  rw [← Function.comp_apply (f := (αᶜ)ᶜ.orderEmbOfFin hα'), hleft,
    ← Function.comp_apply (f := (βᶜ)ᶜ.orderEmbOfFin hβ'), hright]

/-- **Karlin's complementary minor formula for $A^{-1}$**: for any nonsingular matrix `A` over a
field and `α, β ⊆ Fin n` of equal cardinality `p`, the `(α, β)`-minor of $A^{-1}$ equals
`((-1) ^ (∑ i ∈ α, i + ∑ j ∈ β, j) / A.det) * det (A[βᶜ, αᶜ])`. -/
theorem det_submatrix_inv_eq {n p : ℕ} {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K)
    (hA : IsUnit A) {α β : Finset (Fin n)} (hα : α.card = p) (hβ : β.card = p) :
    ((A⁻¹).submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det =
      ((-1 : K) ^ (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) / A.det) *
        (A.submatrix
          (βᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hβ]))
          (αᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, hα]))).det := by
  have hdet_ne : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hp : p ≤ n := by simpa [hα] using α.card_le_univ
  have hnp : n - (n - p) = p := Nat.sub_sub_self hp
  have hβ' : βᶜ.card = n - p := by rw [Finset.card_compl, Fintype.card_fin, hβ]
  have hα' : αᶜ.card = n - p := by rw [Finset.card_compl, Fintype.card_fin, hα]
  have hjac := Matrix.det_mul_det_submatrix_adjugate A (I := βᶜ) (J := αᶜ) hβ' hα'
  rw [det_submatrix_compl_compl (adjugate A) hα hβ] at hjac
  have hadj : adjugate A = A.det • A⁻¹ := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, smul_smul, mul_inv_cancel₀ hdet_ne, one_smul]
  have hsmul :
      (A.det • A⁻¹).submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ) =
        A.det • (A⁻¹.submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)) :=
    rfl
  rw [hadj, hsmul, Matrix.det_smul, Fintype.card_fin] at hjac
  rw [hnp, neg_one_pow_compl_sum_eq] at hjac
  have hmul :
      A.det ^ (p + 1) * ((A⁻¹).submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det =
        A.det ^ p *
          ((-1 : K) ^ (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) *
            (A.submatrix (βᶜ.orderEmbOfFin hβ') (αᶜ.orderEmbOfFin hα')).det) := by
    calc A.det ^ (p + 1) * ((A⁻¹).submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det
        = A.det * (A.det ^ p *
            ((A⁻¹).submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det) := by ring
      _ = (-1 : K) ^ (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) * A.det ^ p *
            (A.submatrix (βᶜ.orderEmbOfFin hβ') (αᶜ.orderEmbOfFin hα')).det := hjac
      _ = _ := by ring
  have hp1_ne : A.det ^ (p + 1) ≠ 0 := pow_ne_zero _ hdet_ne
  apply mul_left_cancel₀ hp1_ne
  rw [hmul]
  field_simp [hdet_ne]
  ring

/-- Complementary minor form expressing the `(α, β)`-minor of `A` in terms of `A.det` and the
`(βᶜ, αᶜ)`-minor of $A^{-1}$. -/
theorem det_submatrix_eq_inv_compl {n p : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (hA : IsUnit A) {α β : Finset (Fin n)}
    (hα : α.card = p) (hβ : β.card = p) :
    (A.submatrix (α.orderEmbOfFin hα) (β.orderEmbOfFin hβ)).det =
      ((-1 : K) ^ (∑ i ∈ α, (i : ℕ) + ∑ j ∈ β, (j : ℕ)) * A.det) *
        ((A⁻¹).submatrix
          (βᶜ.orderEmbOfFin (k := n - p) (by rw [Finset.card_compl, Fintype.card_fin, hβ]))
          (αᶜ.orderEmbOfFin (k := n - p)
            (by rw [Finset.card_compl, Fintype.card_fin, hα]))).det := by
  have hunit_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hunit_inv : IsUnit A⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hA
  have hinv_det : A⁻¹.det = (A.det)⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  have h := det_submatrix_inv_eq A⁻¹ hunit_inv hα hβ
  rw [Matrix.nonsing_inv_nonsing_inv A hunit_det, hinv_det, div_inv_eq_mul] at h
  exact h

end KarlinMinor

end Papers.arxiv_2412_00003
