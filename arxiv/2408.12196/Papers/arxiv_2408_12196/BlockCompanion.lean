module

/- Source paper attribution (adapted work):
   Adapted from: László Németh and László Szalay, "Explicit solution of system of two
   higher-order recurrences", arXiv:2408.12196v1 (2024-08-22), https://arxiv.org/abs/2408.12196v1.
   Copyright (c) 2024 László Németh and László Szalay, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted
   from the source preprint; no endorsement by the original authors is implied.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2408_12196.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Block Companion Matrices and Component Recurrences

This module develops the block companion-matrix formulation for finite-dimensional homogeneous
vector recurrences `LinearRecurrence.VectorRecurrence` and specializes it to coupled
two-sequence recurrences (`LinearRecurrence.IsCoupledRecurrence`), formalizing the companion-matrix
setup and polynomial reduction from Section 2 of László Németh and László Szalay, *Explicit
solution of system of two higher-order recurrences* (`arXiv:2408.12196`), staged in
`Recu_2xn_sys_arxiv.tex`.

We construct the block companion matrix `LinearRecurrence.VectorRecurrence.companionMatrix` and
its `2s × 2s` coupled specialization `LinearRecurrence.coupledCompanionMatrix`, prove that iterates
of `companionMatrix` advance `LinearRecurrence.VectorRecurrence.initialState` along any solution,
establish the polynomial matrix determinant identity
`LinearRecurrence.VectorRecurrence.charpoly_companionMatrix` reducing the characteristic polynomial
of the `s × s` block companion matrix to the determinant of the `κ × κ` matrix polynomial
`X ^ s • 1 - ∑ t, X ^ (s - 1 - t) • C (coeffs t)`, and deduce via the Cayley–Hamilton theorem
that every component sequence satisfies the scalar recurrence associated to the companion
characteristic polynomial.

## Main declarations

* `LinearRecurrence.VectorRecurrence.companionMatrix`,
  `LinearRecurrence.VectorRecurrence.companionMatrix_def`,
  `LinearRecurrence.VectorRecurrence.companionMatrix_apply`,
  `LinearRecurrence.VectorRecurrence.companionMatrix_apply_zero`,
  `LinearRecurrence.VectorRecurrence.companionMatrix_apply_succ`:
  block companion matrix of a general homogeneous vector recurrence.
* `LinearRecurrence.coupledCompanionMatrix`, `LinearRecurrence.coupledCompanionMatrix_def`,
  `LinearRecurrence.charpoly_coupledCompanionMatrix`:
  the `2s × 2s` companion matrix `M^{(s)}` for a coupled two-sequence recurrence and equality of
  its characteristic polynomial with that of the `Fin s × Fin 2` block companion matrix.
* `LinearRecurrence.VectorRecurrence.initialState`,
  `LinearRecurrence.VectorRecurrence.initialState_def`,
  `LinearRecurrence.VectorRecurrence.initialState_apply`,
  `LinearRecurrence.VectorRecurrence.IsSolution.companionMatrix_mulVec_initialState`,
  `LinearRecurrence.VectorRecurrence.IsSolution.companionMatrix_pow_mulVec_initialState`,
  `LinearRecurrence.VectorRecurrence.IsSolution.companionMatrix_pow_mulVec_initialState_last`:
  state-vector encoding of `s` consecutive vector terms and iteration of the companion matrix.
* `LinearRecurrence.VectorRecurrence.charpoly_companionMatrix`:
  polynomial determinant identity for the characteristic polynomial of a block companion matrix
  over any commutative ring.
* `LinearRecurrence.VectorRecurrence.IsSolution.isSolution_ofMonic_charpoly`,
  `LinearRecurrence.IsCoupledRecurrence.isSolution_ofMonic_charpoly`:
  Cayley–Hamilton theorem showing each component sequence solves the scalar recurrence of the
  companion characteristic polynomial.

## Source correspondence

* `eqsys:ext` (Section 2): `LinearRecurrence.VectorRecurrence.companionMatrix`,
  `LinearRecurrence.coupledCompanionMatrix`
* `eqsys:ext_vec` (Section 2): `LinearRecurrence.VectorRecurrence.initialState`,
  `LinearRecurrence.VectorRecurrence.IsSolution.companionMatrix_mulVec_initialState`,
  `LinearRecurrence.VectorRecurrence.IsSolution.companionMatrix_pow_mulVec_initialState`,
  `LinearRecurrence.VectorRecurrence.IsSolution.companionMatrix_pow_mulVec_initialState_last`
* `eq:pk_def` (Section 2): `LinearRecurrence.charpoly_coupledCompanionMatrix`,
  `LinearRecurrence.VectorRecurrence.charpoly_companionMatrix`
* `th:main`, `eq:z` (Section 1 and Section 2):
  `LinearRecurrence.VectorRecurrence.IsSolution.isSolution_ofMonic_charpoly`,
  `LinearRecurrence.IsCoupledRecurrence.isSolution_ofMonic_charpoly`
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2408_12196

namespace LinearRecurrence

open _root_.LinearRecurrence

namespace VectorRecurrence

section CompanionSemiring

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]

/-- Block companion matrix of a vector recurrence `V` of order `V.order` over `κ → R`. Its block
row `0` contains `V.coeffs b`, its subdiagonal blocks `(a, b)` with `a.1 = b.1 + 1` equal
`1 : Matrix κ κ R`, and all remaining blocks vanish. -/
def companionMatrix (V : VectorRecurrence κ R) : Matrix (Fin V.order × κ) (Fin V.order × κ) R :=
  Matrix.of fun (a, i) (b, j) ↦
    if a.1 = 0 then V.coeffs b i j
    else if a.1 = b.1 + 1 then (1 : Matrix κ κ R) i j
    else 0

/-- Definitional formula for `LinearRecurrence.VectorRecurrence.companionMatrix`. -/
theorem companionMatrix_def (V : VectorRecurrence κ R) :
    V.companionMatrix =
      Matrix.of fun (a, i) (b, j) ↦
        if a.1 = 0 then V.coeffs b i j
        else if a.1 = b.1 + 1 then (1 : Matrix κ κ R) i j
        else 0 :=
  rfl

/-- Entrywise evaluation of `LinearRecurrence.VectorRecurrence.companionMatrix`. -/
@[simp, grind =]
theorem companionMatrix_apply (V : VectorRecurrence κ R) (a b : Fin V.order) (i j : κ) :
    V.companionMatrix (a, i) (b, j) =
      if a.1 = 0 then V.coeffs b i j
      else if a.1 = b.1 + 1 then (1 : Matrix κ κ R) i j
      else 0 :=
  rfl

/-- Block row `0` of `LinearRecurrence.VectorRecurrence.companionMatrix` equals `V.coeffs`. -/
@[simp 1100]
theorem companionMatrix_apply_zero (V : VectorRecurrence κ R) [NeZero V.order]
    (b : Fin V.order) (i j : κ) :
    V.companionMatrix (0, i) (b, j) = V.coeffs b i j := by
  simp [companionMatrix_apply]

/-- Subdiagonal block rows `a + 1` of `LinearRecurrence.VectorRecurrence.companionMatrix` select
block column `a` with identity matrix `1 : Matrix κ κ R`. -/
@[simp 1100]
theorem companionMatrix_apply_succ (V : VectorRecurrence κ R) {a : ℕ} (ha : a + 1 < V.order)
    (b : Fin V.order) (i j : κ) :
    V.companionMatrix (⟨a + 1, ha⟩, i) (b, j) =
      if b.1 = a then (1 : Matrix κ κ R) i j else 0 := by
  simp [companionMatrix_apply, eq_comm]

end CompanionSemiring

section InitialStateSemiring

variable {κ R : Type*} [Fintype κ] [Semiring R]

/-- Initial state vector in `Fin V.order × κ → R` packing `(v (V.order - 1), ..., v 0)` in
decreasing time order. -/
def initialState (V : VectorRecurrence κ R) (v : ℕ → κ → R) : Fin V.order × κ → R :=
  fun p ↦ v (V.order - 1 - p.1.1) p.2

/-- Definitional formula for `LinearRecurrence.VectorRecurrence.initialState`. -/
theorem initialState_def (V : VectorRecurrence κ R) (v : ℕ → κ → R) :
    V.initialState v = fun p ↦ v (V.order - 1 - p.1.1) p.2 :=
  rfl

/-- Entrywise evaluation of `LinearRecurrence.VectorRecurrence.initialState`. -/
@[simp, grind =]
theorem initialState_apply (V : VectorRecurrence κ R) (v : ℕ → κ → R)
    (a : Fin V.order) (i : κ) :
    V.initialState v (a, i) = v (V.order - 1 - a.1) i :=
  rfl

private theorem IsSolution.shift {V : VectorRecurrence κ R} {v : ℕ → κ → R}
    (hv : V.IsSolution v) (k : ℕ) : V.IsSolution (fun n ↦ v (n + k)) := by
  rw [isSolution_iff] at hv ⊢
  intro n
  simpa only [add_right_comm _ _ k] using hv (n + k)

end InitialStateSemiring

section ActionSemiring

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [Semiring R]

/-- Multiplying `V.companionMatrix` by `V.initialState v` advances a solution `v` by one step
when `0 < V.order`. -/
theorem IsSolution.companionMatrix_mulVec_initialState {V : VectorRecurrence κ R} {v : ℕ → κ → R}
    (hv : V.IsSolution v) (h : 0 < V.order) :
    V.companionMatrix *ᵥ V.initialState v = V.initialState (fun n ↦ v (n + 1)) := by
  ext ⟨a, i⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, initialState_apply]
  rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos
  · have ha_eq : a = ⟨0, h⟩ := Fin.ext ha0
    subst ha_eq
    have hstep := (isSolution_iff V v).mp hv 0
    have hi := congrFun hstep i
    simp only [zero_add] at hi
    have hidx : V.order - 1 - 0 + 1 = V.order := by omega
    rw [hidx, hi, Finset.sum_apply]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [companionMatrix_apply, ↓reduceIte, initialState_apply, Matrix.mulVec, dotProduct]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hapos.ne'
    have hka : k + 1 < V.order := by omega
    have ha_eq : a = ⟨k + 1, hka⟩ := Fin.ext hk
    subst ha_eq
    have hk_lt : k < V.order := Nat.lt_of_succ_lt hka
    have hidx : V.order - 1 - (k + 1) + 1 = V.order - 1 - k := by omega
    rw [hidx, Finset.sum_eq_single ⟨k, hk_lt⟩]
    · simp only [companionMatrix_apply_succ, ↓reduceIte, initialState_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    · intro b _ hne
      have hne_val : b.1 ≠ k := fun hval ↦ hne (Fin.ext hval)
      simp only [companionMatrix_apply_succ, hne_val, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))

private theorem IsSolution.companionMatrix_pow_mulVec_initialState_eq
    {V : VectorRecurrence κ R} {v : ℕ → κ → R} (hv : V.IsSolution v) (h : 0 < V.order)
    (n : ℕ) :
    V.companionMatrix ^ n *ᵥ V.initialState v = V.initialState (fun m ↦ v (m + n)) := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec, add_zero]
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, hv.companionMatrix_mulVec_initialState h,
      ih (hv.shift 1)]
    ext ⟨a, i⟩
    simp only [initialState_apply, Nat.add_assoc]

/-- For every `n : ℕ`, `(V.companionMatrix ^ n *ᵥ V.initialState v) (a, i)` equals
`v (n + (V.order - 1 - a.1)) i` when `0 < V.order`. -/
theorem IsSolution.companionMatrix_pow_mulVec_initialState {V : VectorRecurrence κ R}
    {v : ℕ → κ → R} (hv : V.IsSolution v) (h : 0 < V.order) (n : ℕ)
    (a : Fin V.order) (i : κ) :
    (V.companionMatrix ^ n *ᵥ V.initialState v) (a, i) = v (n + (V.order - 1 - a.1)) i := by
  rw [hv.companionMatrix_pow_mulVec_initialState_eq h n, initialState_apply, Nat.add_comm]

/-- Evaluating the `n`-th companion-matrix iterate at the last block row `V.order - 1` recovers
`v n i` for all `n : ℕ`. -/
theorem IsSolution.companionMatrix_pow_mulVec_initialState_last {V : VectorRecurrence κ R}
    {v : ℕ → κ → R} (hv : V.IsSolution v) (h : 0 < V.order) (n : ℕ) (i : κ) :
    (V.companionMatrix ^ n *ᵥ V.initialState v)
      (⟨V.order - 1, Nat.sub_lt h Nat.zero_lt_one⟩, i) = v n i := by
  simpa only [Nat.sub_self, Nat.add_zero] using
    hv.companionMatrix_pow_mulVec_initialState h n ⟨V.order - 1, Nat.sub_lt h Nat.zero_lt_one⟩ i

end ActionSemiring

end VectorRecurrence

section CoupledSemiring

variable {R : Type*} [Semiring R]

/-- The `2s × 2s` companion matrix `M^{(s)}` of a coupled two-sequence recurrence of order `s`
with transition matrices `A : Fin s → Matrix (Fin 2) (Fin 2) R`, obtained by reindexing
`(VectorRecurrence.mk s A).companionMatrix` along `finProdFinEquiv`. -/
def coupledCompanionMatrix {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin (2 * s)) (Fin (2 * s)) R :=
  Matrix.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2)))
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2)))
    (VectorRecurrence.mk s A).companionMatrix

/-- Definitional formula for `LinearRecurrence.coupledCompanionMatrix`. -/
theorem coupledCompanionMatrix_def {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    coupledCompanionMatrix A =
      Matrix.reindex (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2)))
        (finProdFinEquiv.trans (finCongr (Nat.mul_comm s 2)))
        (VectorRecurrence.mk s A).companionMatrix :=
  rfl

end CoupledSemiring

section CoupledCommRing

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial of `LinearRecurrence.coupledCompanionMatrix A` equals that of
`(VectorRecurrence.mk s A).companionMatrix`. -/
@[simp]
theorem charpoly_coupledCompanionMatrix {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    (coupledCompanionMatrix A).charpoly = (VectorRecurrence.mk s A).companionMatrix.charpoly :=
  Matrix.charpoly_reindex _ _

end CoupledCommRing

namespace VectorRecurrence

section CharpolyHelpers

private noncomputable def companionElimMatrix (m : ℕ) (κ R : Type*) [DecidableEq κ] [CommRing R] :
    Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) R[X] :=
  Matrix.of fun (a, i) (b, j) ↦
    if b = Fin.last m then
      if a ≤ b then X ^ (m - a.1) * (1 : Matrix κ κ R[X]) i j else 0
    else if a = b then (1 : Matrix κ κ R[X]) i j else 0

private lemma companionElimMatrix_last {κ R : Type*} [DecidableEq κ] [CommRing R]
    (m : ℕ) (b : Fin (m + 1)) (k j : κ) :
    companionElimMatrix m κ R (b, k) (Fin.last m, j) = if k = j then X ^ (m - b.1) else 0 := by
  dsimp [companionElimMatrix]
  rw [ite_eq_left rfl, ite_eq_left (Fin.le_last b), Matrix.one_apply]
  split_ifs <;> simp

end CharpolyHelpers

section CharpolyCommRing

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]

private def lastColEquiv (m : ℕ) (κ : Type*) : (Fin m × κ) ⊕ κ ≃ Fin (m + 1) × κ where
  toFun := Sum.elim (fun p ↦ (p.1.castSucc, p.2)) (fun i ↦ (Fin.last m, i))
  invFun := fun p ↦ Fin.lastCases (Sum.inr p.2) (fun a ↦ Sum.inl (a, p.2)) p.1
  left_inv x := by
    rcases x with ⟨a, i⟩ | i
    · simp [Fin.lastCases_castSucc]
    · simp [Fin.lastCases_last]
  right_inv p := by
    rcases p with ⟨a, i⟩
    refine Fin.lastCases ?_ ?_ a
    · simp [Fin.lastCases_last]
    · intro b
      simp [Fin.lastCases_castSucc]

private lemma companionCharmatrix_zero_row (m : ℕ) (c : Fin (m + 1) → Matrix κ κ R)
    (b : Fin (m + 1)) (i j : κ) :
    (VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix (0, i) (b, j) =
      (if b = 0 ∧ i = j then (Polynomial.X : R[X]) else 0) - C (c b i j) := by
  rw [Matrix.charmatrix_apply, Matrix.diagonal_apply,
    companionMatrix_apply_zero (VectorRecurrence.mk (m + 1) c) b i j]
  simp [Prod.ext_iff, eq_comm]

private lemma companionCharmatrix_succ_row (m : ℕ) (c : Fin (m + 1) → Matrix κ κ R)
    (a : Fin m) (b : Fin (m + 1)) (i j : κ) :
    (VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix (a.succ, i) (b, j) =
      (if b = a.succ ∧ i = j then (Polynomial.X : R[X]) else 0) -
        if b.1 = a.1 then (1 : Matrix κ κ R[X]) i j else 0 := by
  rw [Matrix.charmatrix_apply]
  have hdiag : (Matrix.diagonal fun _ : Fin (m + 1) × κ ↦ (Polynomial.X : R[X]))
      (a.succ, i) (b, j) =
      if b = a.succ ∧ i = j then (Polynomial.X : R[X]) else 0 := by
    simp [Matrix.diagonal_apply, Prod.ext_iff, eq_comm]
  have hcomp : (VectorRecurrence.mk (m + 1) c).companionMatrix (a.succ, i) (b, j) =
      if b.1 = a.1 then (1 : Matrix κ κ R) i j else 0 := by
    rw [companionMatrix_apply]
    have ha0 : a.succ.1 ≠ 0 := Nat.succ_ne_zero a.1
    rw [ite_eq_right ha0]
    simp only [Fin.val_succ, add_left_inj, eq_comm]
  rw [hdiag, hcomp]
  congr 1
  by_cases hba : b.1 = a.1
  · rw [ite_eq_left hba, ite_eq_left hba]
    simp [Matrix.one_apply, apply_ite C]
  · rw [ite_eq_right hba, ite_eq_right hba, map_zero]

private lemma companionElimMatrix_det (m : ℕ) :
    (companionElimMatrix m κ R).det = 1 := by
  have htri : (companionElimMatrix m κ R).BlockTriangular Prod.fst := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hba
    dsimp [companionElimMatrix]
    by_cases hbl : b = Fin.last m
    · subst hbl
      exact absurd (Fin.le_last a) (not_le_of_gt hba)
    · rw [ite_eq_right hbl, ite_eq_right hba.ne']
  rw [htri.det_fintype]
  refine Finset.prod_eq_one fun k _ ↦ ?_
  let ek : { p : Fin (m + 1) × κ // p.1 = k } ≃ κ :=
    { toFun := fun p ↦ p.1.2
      invFun := fun i ↦ ⟨(k, i), rfl⟩
      left_inv := fun ⟨⟨a, i⟩, ha⟩ ↦ by subst ha; rfl
      right_inv := fun _ ↦ rfl }
  rw [← Matrix.det_reindex_self ek]
  have hblk : Matrix.reindex ek ek ((companionElimMatrix m κ R).toSquareBlock Prod.fst k) =
      (1 : Matrix κ κ R[X]) := by
    refine Matrix.ext fun i j ↦ ?_
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock,
      Matrix.toSquareBlockProp_def, Matrix.of_apply, ek, Equiv.coe_fn_symm_mk]
    dsimp [companionElimMatrix]
    by_cases hkl : k = Fin.last m
    · subst hkl
      simp [Fin.val_last]
    · simp [hkl]
  rw [hblk, Matrix.det_one]

private lemma companionCharmatrix_mul_elim_last_zero (m : ℕ)
    (c : Fin (m + 1) → Matrix κ κ R) (a : Fin m) (i j : κ) :
    ((VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix * companionElimMatrix m κ R)
        (a.succ, i) (Fin.last m, j) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hsum : ∀ b : Fin (m + 1),
      (∑ k : κ,
        (VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix (a.succ, i) (b, k) *
          companionElimMatrix m κ R (b, k) (Fin.last m, j)) =
      (if b = a.succ then if i = j then X * X ^ (m - (a.1 + 1)) else 0 else 0) -
        if b = a.castSucc then if i = j then X ^ (m - a.1) else 0 else 0 := by
    intro b
    rw [Finset.sum_eq_single j]
    · rw [companionElimMatrix_last, ite_eq_left rfl, companionCharmatrix_succ_row]
      by_cases h1 : b = a.succ
      · subst h1
        simp [Fin.castSucc_lt_succ.ne', Fin.val_succ]
      · by_cases h2 : b = a.castSucc
        · subst h2
          simp [h1, Matrix.one_apply]
        · have hba : b.1 ≠ a.1 := fun hv ↦ h2 (Fin.ext (by simp [hv]))
          simp [h1, h2, hba]
    · intro k _ hkj
      rw [companionElimMatrix_last, ite_eq_right hkj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hsum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial]
  split_ifs with hij
  · have ha : a.1 < m := a.isLt
    have hexp : m - (a.1 + 1) + 1 = m - a.1 := by omega
    rw [← pow_succ', hexp, sub_self]
  · simp

private lemma companionCharmatrix_mul_elim_last_row0 (m : ℕ)
    (c : Fin (m + 1) → Matrix κ κ R) (i j : κ) :
    ((VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix * companionElimMatrix m κ R)
        (0, i) (Fin.last m, j) =
      ((Polynomial.X : R[X]) ^ (m + 1) • (1 : Matrix κ κ R[X]) -
        ∑ t : Fin (m + 1), (Polynomial.X : R[X]) ^ (m - t.1) • (c t).map C) i j := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ b : Fin (m + 1),
      (∑ k : κ,
        (VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix (0, i) (b, k) *
          companionElimMatrix m κ R (b, k) (Fin.last m, j)) =
      (if b = 0 then if i = j then X ^ (m + 1) else 0 else 0) -
        X ^ (m - b.1) * C (c b i j) := by
    intro b
    rw [Finset.sum_eq_single j]
    · rw [companionElimMatrix_last, ite_eq_left rfl, companionCharmatrix_zero_row]
      by_cases hb0 : b = 0
      · subst hb0
        simp only [Fin.val_zero, tsub_zero, true_and]
        split_ifs <;> ring
      · simp only [hb0, false_and, ↓reduceIte]
        ring
    · intro k _ hkj
      rw [companionElimMatrix_last, ite_eq_right hkj, mul_zero]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_eq_left trivial]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

private lemma companionCharmatrix_mul_elim_castSucc (m : ℕ)
    (c : Fin (m + 1) → Matrix κ κ R) (a b : Fin m) (i j : κ) :
    ((VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix * companionElimMatrix m κ R)
        (a.succ, i) (b.castSucc, j) =
      (VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix (a.succ, i) (b.castSucc, j) := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hbl : b.castSucc ≠ Fin.last m := (Fin.castSucc_lt_last b).ne
  have hcol : ∀ (d : Fin (m + 1)) (l : κ),
      companionElimMatrix m κ R (d, l) (b.castSucc, j) =
        if d = b.castSucc ∧ l = j then 1 else 0 := by
    intro d l
    dsimp [companionElimMatrix]
    rw [ite_eq_right hbl]
    by_cases hd : d = b.castSucc
    · subst hd
      simp [Matrix.one_apply]
    · simp [hd]
  simp_rw [hcol, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single b.castSucc]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hlj
      simp [hlj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · intro d _ hd
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    simp [hd]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma companionPermBlock_det (m : ℕ) (c : Fin (m + 1) → Matrix κ κ R) :
    let τ : Equiv.Perm (Fin (m + 1) × κ) :=
      Equiv.prodCongrLeft (fun _ : κ ↦ finRotate (m + 1))
    let P : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) R[X] :=
      ((VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix *
        companionElimMatrix m κ R).submatrix τ id
    ((P.reindex (lastColEquiv m κ).symm (lastColEquiv m κ).symm).toBlocks₁₁).det =
      (-1 : R[X]) ^ (Fintype.card κ * m) := by
  intro τ P
  let A : Matrix (Fin m × κ) (Fin m × κ) R[X] :=
    (P.reindex (lastColEquiv m κ).symm (lastColEquiv m κ).symm).toBlocks₁₁
  have hA_tri : A.BlockTriangular Prod.fst := by
    rintro ⟨a, i⟩ ⟨b, j⟩ hba
    change P (a.castSucc, i) (b.castSucc, j) = 0
    dsimp [P, τ]
    rw [show finRotate (m + 1) a.castSucc = a.succ from finRotate_of_lt a.isLt,
      companionCharmatrix_mul_elim_castSucc, companionCharmatrix_succ_row]
    have hlt : b.1 < a.1 := hba
    have hne1 : b.castSucc ≠ a.succ := by
      simp [Fin.ext_iff]
      omega
    have hne2 : b.1 ≠ a.1 := ne_of_lt hlt
    simp [hne1, hne2]
  rw [hA_tri.det_fintype]
  have hblk_det : ∀ k : Fin m,
      (A.toSquareBlock Prod.fst k).det = (-1 : R[X]) ^ Fintype.card κ := by
    intro k
    let ek : { p : Fin m × κ // p.1 = k } ≃ κ :=
      { toFun := fun p ↦ p.1.2
        invFun := fun i ↦ ⟨(k, i), rfl⟩
        left_inv := fun ⟨⟨a, i⟩, ha⟩ ↦ by subst ha; rfl
        right_inv := fun _ ↦ rfl }
    rw [← Matrix.det_reindex_self ek]
    have hblk : Matrix.reindex ek ek (A.toSquareBlock Prod.fst k) =
        -(1 : Matrix κ κ R[X]) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.toSquareBlock,
        Matrix.toSquareBlockProp_def, Matrix.of_apply, ek, Equiv.coe_fn_symm_mk,
        Matrix.neg_apply, Matrix.one_apply]
      change P (k.castSucc, i) (k.castSucc, j) = -(if i = j then 1 else 0)
      dsimp [P, τ]
      rw [show finRotate (m + 1) k.castSucc = k.succ from finRotate_of_lt k.isLt,
        companionCharmatrix_mul_elim_castSucc, companionCharmatrix_succ_row]
      have hne : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
      simp [hne, Matrix.one_apply]
    rw [hblk, Matrix.det_neg, Matrix.det_one, mul_one]
  simp_rw [hblk_det, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

private theorem charpoly_companionMatrix_mk (m : ℕ) (c : Fin (m + 1) → Matrix κ κ R) :
    (VectorRecurrence.mk (m + 1) c).companionMatrix.charpoly =
      ((Polynomial.X : R[X]) ^ (m + 1) • (1 : Matrix κ κ R[X]) -
        ∑ t : Fin (m + 1), (Polynomial.X : R[X]) ^ (m - t.1) • (c t).map C).det := by
  let M : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) R[X] :=
    (VectorRecurrence.mk (m + 1) c).companionMatrix.charmatrix
  let U : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) R[X] := companionElimMatrix m κ R
  let τ : Equiv.Perm (Fin (m + 1) × κ) := Equiv.prodCongrLeft (fun _ : κ ↦ finRotate (m + 1))
  let P : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) R[X] := (M * U).submatrix τ id
  have hτ_sign : (Equiv.Perm.sign τ : R[X]) = (-1 : R[X]) ^ (Fintype.card κ * m) := by
    have hsign : Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (m * Fintype.card κ) := by
      simp [τ, Equiv.Perm.sign_prodCongrLeft, sign_finRotate, pow_mul]
    rw [hsign]
    push_cast
    rw [mul_comm]
  have hP_det : P.det = (-1 : R[X]) ^ (Fintype.card κ * m) * M.det := by
    rw [Matrix.det_permute, hτ_sign, Matrix.det_mul, companionElimMatrix_det, mul_one]
  let e := lastColEquiv m κ
  let A : Matrix (Fin m × κ) (Fin m × κ) R[X] := (P.reindex e.symm e.symm).toBlocks₁₁
  let Cmat : Matrix κ (Fin m × κ) R[X] := (P.reindex e.symm e.symm).toBlocks₂₁
  let D : Matrix κ κ R[X] :=
    (Polynomial.X : R[X]) ^ (m + 1) • (1 : Matrix κ κ R[X]) -
      ∑ t : Fin (m + 1), (Polynomial.X : R[X]) ^ (m - t.1) • (c t).map C
  have hP_blocks : P.reindex e.symm e.symm = Matrix.fromBlocks A 0 Cmat D := by
    rw [Matrix.ext_iff_blocks]
    refine ⟨rfl, ?_, rfl, ?_⟩
    · refine Matrix.ext fun ⟨a, i⟩ j ↦ ?_
      simp only [Matrix.toBlocks₁₂, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      change P (e (Sum.inl (a, i))) (e (Sum.inr j)) = 0
      dsimp [P, τ, e, lastColEquiv]
      rw [show finRotate (m + 1) a.castSucc = a.succ from finRotate_of_lt a.isLt]
      exact companionCharmatrix_mul_elim_last_zero m c a i j
    · refine Matrix.ext fun i j ↦ ?_
      simp only [Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm]
      change P (e (Sum.inr i)) (e (Sum.inr j)) = D i j
      dsimp [P, τ, e, lastColEquiv]
      rw [finRotate_last]
      exact companionCharmatrix_mul_elim_last_row0 m c i j
  have hP_det2 : P.det = (-1 : R[X]) ^ (Fintype.card κ * m) * D.det := by
    rw [← Matrix.det_reindex_self e.symm P, hP_blocks, Matrix.det_fromBlocks_zero₁₂,
      companionPermBlock_det]
  have hsq : ((-1 : R[X]) ^ (Fintype.card κ * m)) * ((-1 : R[X]) ^ (Fintype.card κ * m)) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc M.det = 1 * M.det := (one_mul _).symm
    _ = ((-1 : R[X]) ^ (Fintype.card κ * m) * (-1 : R[X]) ^ (Fintype.card κ * m)) * M.det := by
      rw [hsq]
    _ = (-1 : R[X]) ^ (Fintype.card κ * m) * ((-1 : R[X]) ^ (Fintype.card κ * m) * M.det) := by
      ring
    _ = (-1 : R[X]) ^ (Fintype.card κ * m) * P.det := by rw [← hP_det]
    _ = (-1 : R[X]) ^ (Fintype.card κ * m) * ((-1 : R[X]) ^ (Fintype.card κ * m) * D.det) := by
      rw [hP_det2]
    _ = ((-1 : R[X]) ^ (Fintype.card κ * m) * (-1 : R[X]) ^ (Fintype.card κ * m)) * D.det := by
      ring
    _ = D.det := by rw [hsq, one_mul]

/-- For `0 < V.order`, the characteristic polynomial of `V.companionMatrix` over any commutative
ring equals
`det (X ^ V.order • 1 - ∑ t : Fin V.order, X ^ (V.order - 1 - t.1) • (V.coeffs t).map C)`. -/
theorem charpoly_companionMatrix (V : VectorRecurrence κ R) (h : 0 < V.order) :
    V.companionMatrix.charpoly =
      ((Polynomial.X : R[X]) ^ V.order • (1 : Matrix κ κ R[X]) -
        ∑ t : Fin V.order,
          (Polynomial.X : R[X]) ^ (V.order - 1 - t.1) • (V.coeffs t).map C).det := by
  rcases V with ⟨s, c⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact charpoly_companionMatrix_mk m c

end CharpolyCommRing

section CayleyHamilton

variable {κ R : Type*} [Fintype κ] [DecidableEq κ] [CommRing R]

private theorem aeval_funLeft_apply_eq_companionMatrix {V : VectorRecurrence κ R}
    {v : ℕ → κ → R} (hv : V.IsSolution v) (h : 0 < V.order) (i : κ) (Q : R[X]) (n : ℕ) :
    Polynomial.aeval (LinearMap.funLeft R R Nat.succ) Q (fun m ↦ v m i) n =
      (Polynomial.aeval V.companionMatrix Q *ᵥ
        (V.companionMatrix ^ n *ᵥ V.initialState v))
        (⟨V.order - 1, Nat.sub_lt h Nat.zero_lt_one⟩, i) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, Matrix.add_mulVec, hp, hq]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X,
      map_mul, map_pow, aeval_C, aeval_X]
    simp only [mul_apply_eq_comp, Module.algebraMap_end_apply, funLeft_succ_pow_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.smul_mulVec,
      Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← pow_add,
      hv.companionMatrix_pow_mulVec_initialState_last h (k + n) i, Nat.add_comm k n]

/-- **Cayley–Hamilton scalar recurrence.** For `0 < V.order`, if `v : ℕ → κ → R` is a solution
of `V`, then every component sequence `fun n ↦ v n i` solves
`LinearRecurrence.ofMonic V.companionMatrix.charpoly`. -/
theorem IsSolution.isSolution_ofMonic_charpoly {V : VectorRecurrence κ R} {v : ℕ → κ → R}
    (hv : V.IsSolution v) (h : 0 < V.order) (i : κ) :
    (ofMonic V.companionMatrix.charpoly).IsSolution (fun n ↦ v n i) := by
  rw [isSolution_ofMonic_iff V.companionMatrix.charpoly_monic]
  ext n
  rw [aeval_funLeft_apply_eq_companionMatrix hv h i V.companionMatrix.charpoly n,
    Matrix.aeval_self_charpoly, Matrix.zero_mulVec, Pi.zero_apply, Pi.zero_apply]

end CayleyHamilton

end VectorRecurrence

section CoupledCayleyHamilton

variable {R : Type*} [CommRing R]

/-- Both component sequences `a` and `b` of a coupled recurrence `IsCoupledRecurrence A a b` of
order `1 ≤ s` solve `LinearRecurrence.ofMonic (coupledCompanionMatrix A).charpoly`. -/
theorem IsCoupledRecurrence.isSolution_ofMonic_charpoly {s : ℕ} (hs : 1 ≤ s)
    {A : Fin s → Matrix (Fin 2) (Fin 2) R} {a b : ℕ → R} (hab : IsCoupledRecurrence A a b) :
    (ofMonic (coupledCompanionMatrix A).charpoly).IsSolution a ∧
      (ofMonic (coupledCompanionMatrix A).charpoly).IsSolution b := by
  have hv : (VectorRecurrence.mk s A).IsSolution (fun n i ↦ if i = 0 then a n else b n) :=
    (isCoupledRecurrence_iff_vectorRecurrence A a b).mp hab
  rw [charpoly_coupledCompanionMatrix]
  exact ⟨by simpa using hv.isSolution_ofMonic_charpoly hs 0,
    by simpa using hv.isSolution_ofMonic_charpoly hs 1⟩

end CoupledCayleyHamilton

end LinearRecurrence

end Papers.arxiv_2408_12196
