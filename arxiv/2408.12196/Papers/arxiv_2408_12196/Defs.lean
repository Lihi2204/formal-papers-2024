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

public import PaperLib.Algebra.LinearRecurrence.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Coupled Linear Recurrences, Cross-Column Matrices, and Coefficient Vectors

This module develops the foundational definitions and coefficient-vector API for the
formalization of László Németh and László Szalay, *Explicit solution of system of two
higher-order recurrences* (`arXiv:2408.12196`), staged in
`Recu_2xn_sys_arxiv.tex`.

We formalize general finite-dimensional homogeneous vector recurrences
`LinearRecurrence.VectorRecurrence`, a backward-indexed constructor
`LinearRecurrence.toLinearRecurrence` matching the paper's indexing convention for scalar
linear recurrences, the two-sequence coupled recurrence predicate
`LinearRecurrence.IsCoupledRecurrence` and its recursive sequence builder
`LinearRecurrence.mkCoupledSeq`, the `2 × 2` cross-column matrix `Matrix.crossCol` and symmetric
cross-determinant `Matrix.crossDet`, and both the recursive (`LinearRecurrence.coupledRecCoeffs`)
and explicit closed-form (`LinearRecurrence.coupledRecCoeffsClosed`) coefficient vectors, proving
their equality by induction on the order `s`.

## Main declarations

* `LinearRecurrence.VectorRecurrence`, `LinearRecurrence.VectorRecurrence.IsSolution`,
  `LinearRecurrence.VectorRecurrence.isSolution_def`,
  `LinearRecurrence.VectorRecurrence.isSolution_iff`,
  `LinearRecurrence.VectorRecurrence.isSolution_iff_ge`:
  general homogeneous vector recurrence of order `order` over `κ → R` and its solution predicate.
* `LinearRecurrence.toLinearRecurrence`, `LinearRecurrence.toLinearRecurrence_def`,
  `LinearRecurrence.toLinearRecurrence_order`, `LinearRecurrence.toLinearRecurrence_coeffs`,
  `LinearRecurrence.isSolution_toLinearRecurrence_iff`,
  `LinearRecurrence.charPoly_toLinearRecurrence`:
  backward-indexed embedding of coefficient vectors `Fin k → R` into `LinearRecurrence R`.
* `LinearRecurrence.IsCoupledRecurrence`, `LinearRecurrence.isCoupledRecurrence_def`,
  `LinearRecurrence.isCoupledRecurrence_iff`,
  `LinearRecurrence.isCoupledRecurrence_iff_vectorRecurrence`,
  `LinearRecurrence.mkCoupledSeq`, `LinearRecurrence.mkCoupledSeq_lt`,
  `LinearRecurrence.mkCoupledSeq_ge`, `LinearRecurrence.isCoupledRecurrence_mkCoupledSeq`:
  coupled two-sequence linear recurrence relation and its inductive construction.
* `Matrix.crossCol`, `Matrix.crossCol_def`, `Matrix.crossCol_apply`,
  `Matrix.crossCol_eq_add_mul`, `Matrix.crossCol_self`, `Matrix.crossCol_add_left`,
  `Matrix.crossCol_add_right`, `Matrix.crossCol_smul_left`, `Matrix.crossCol_smul_right`,
  `Matrix.crossCol_zero_left`, `Matrix.crossCol_zero_right`:
  cross-column matrix formed from the first column of `A` and second column of `B`.
* `Matrix.crossDet`, `Matrix.crossDet_def`, `Matrix.crossDet_comm`, `Matrix.crossDet_self`,
  `Matrix.crossDet_one_left`, `Matrix.crossDet_one_right`, `Matrix.crossDet_add_left`,
  `Matrix.crossDet_add_right`, `Matrix.crossDet_smul_left`, `Matrix.crossDet_smul_right`,
  `Matrix.crossDet_neg_left`, `Matrix.crossDet_neg_right`, `Matrix.crossDet_zero_left`,
  `Matrix.crossDet_zero_right`, `Matrix.det_add_fin_two`, `Matrix.det_sub_fin_two`,
  `Matrix.det_sum_fin_two`, `Matrix.det_sum_fin_two_lt`:
  symmetric cross-determinant and expansion formulas for determinants of `2 × 2` matrix sums.
* `LinearRecurrence.coupledRecCoeffsAux`, `LinearRecurrence.coupledRecCoeffs`,
  `LinearRecurrence.coupledRecCoeffs_one`, `LinearRecurrence.coupledRecCoeffs_succ`,
  `LinearRecurrence.coupledRecCoeffsClosed`, `LinearRecurrence.coupledRecCoeffsClosed_def`,
  `LinearRecurrence.coupledRecCoeffs_eq_coupledRecCoeffsClosed`:
  recursive and closed-form coefficient vectors for the separated scalar recurrence of order `2s`.

## Source correspondence

* `vecrec` (Section 1): `LinearRecurrence.VectorRecurrence`,
  `LinearRecurrence.VectorRecurrence.IsSolution`,
  `LinearRecurrence.VectorRecurrence.isSolution_iff_ge`
* `eqsys:def` (Section 1): `LinearRecurrence.IsCoupledRecurrence`,
  `LinearRecurrence.isCoupledRecurrence_iff_vectorRecurrence`,
  `LinearRecurrence.mkCoupledSeq`
* `eq:z-K`, `eq:z` (Section 1): `LinearRecurrence.toLinearRecurrence`,
  `LinearRecurrence.isSolution_toLinearRecurrence_iff`,
  `LinearRecurrence.charPoly_toLinearRecurrence`
* Section 1 (cross-column matrix and symmetric cross-determinant): `Matrix.crossCol`,
  `Matrix.crossCol_eq_add_mul`, `Matrix.crossDet`, `Matrix.crossDet_comm`, `Matrix.crossDet_self`
* `eqvect_recu` (Section 1, recursive coefficient formula):
  `LinearRecurrence.coupledRecCoeffs`, `LinearRecurrence.coupledRecCoeffs_one`,
  `LinearRecurrence.coupledRecCoeffs_succ`
* Section 1, Remark 1 (explicit coefficient vector): `LinearRecurrence.coupledRecCoeffsClosed`,
  `LinearRecurrence.coupledRecCoeffs_eq_coupledRecCoeffsClosed`
-/

@[expose] public section

open Finset Matrix Polynomial

namespace Papers.arxiv_2408_12196

namespace LinearRecurrence

open _root_.LinearRecurrence

/-! ### General Vector Recurrences -/

/-- A homogeneous linear vector recurrence of order `order` over `κ → R`, specified by a finite
family of transition matrices `coeffs : Fin order → Matrix κ κ R`. -/
structure VectorRecurrence (κ R : Type*) [Fintype κ] [Semiring R] where
  /-- Order of the vector recurrence. -/
  order : ℕ
  /-- Transition matrices indexed by `Fin order` (with `t = 0` acting on lag `1`). -/
  coeffs : Fin order → Matrix κ κ R

/-- Default order-`0` vector recurrence. -/
instance (κ R : Type*) [Fintype κ] [Semiring R] : Inhabited (VectorRecurrence κ R) :=
  ⟨⟨0, Fin.elim0⟩⟩

namespace VectorRecurrence

section Semiring

variable {κ R : Type*} [Fintype κ] [Semiring R]

/-- A vector sequence `v : ℕ → κ → R` solves `V` if for every `n : ℕ`,
`v (n + V.order) = ∑ t : Fin V.order, V.coeffs t *ᵥ v (n + (V.order - 1 - t.1))`. -/
def IsSolution (V : VectorRecurrence κ R) (v : ℕ → κ → R) : Prop :=
  ∀ n : ℕ, v (n + V.order) = ∑ t : Fin V.order, V.coeffs t *ᵥ v (n + (V.order - 1 - t.1))

/-- Definitional equality for `LinearRecurrence.VectorRecurrence.IsSolution`. -/
theorem isSolution_def (V : VectorRecurrence κ R) (v : ℕ → κ → R) :
    V.IsSolution v =
      (∀ n : ℕ,
        v (n + V.order) = ∑ t : Fin V.order, V.coeffs t *ᵥ v (n + (V.order - 1 - t.1))) :=
  rfl

/-- Characterization of `LinearRecurrence.VectorRecurrence.IsSolution`. -/
@[simp, grind =]
theorem isSolution_iff (V : VectorRecurrence κ R) (v : ℕ → κ → R) :
    V.IsSolution v ↔
      ∀ n : ℕ,
        v (n + V.order) = ∑ t : Fin V.order, V.coeffs t *ᵥ v (n + (V.order - 1 - t.1)) :=
  Iff.rfl

/-- Offset characterization of `LinearRecurrence.VectorRecurrence.IsSolution` for `n ≥ V.order`. -/
theorem isSolution_iff_ge (V : VectorRecurrence κ R) (v : ℕ → κ → R) :
    V.IsSolution v ↔
      ∀ n : ℕ, V.order ≤ n → v n = ∑ t : Fin V.order, V.coeffs t *ᵥ v (n - (t.1 + 1)) := by
  rw [isSolution_iff]
  constructor
  · intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + V.order := ⟨n - V.order, (Nat.sub_add_cancel hn).symm⟩
    rw [h m]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : t.1 < V.order := t.isLt
    have hidx : m + (V.order - 1 - t.1) = m + V.order - (t.1 + 1) := by omega
    rw [hidx]
  · intro h n
    rw [h (n + V.order) (Nat.le_add_left V.order n)]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : t.1 < V.order := t.isLt
    have hidx : n + V.order - (t.1 + 1) = n + (V.order - 1 - t.1) := by omega
    rw [hidx]

end Semiring

end VectorRecurrence

/-! ### Backward-Indexed Scalar Linear Recurrences -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Converts a backward-indexed coefficient vector `c : Fin k → R` (where `c i` multiplies lag
`i + 1`) into a `LinearRecurrence R` of order `k`. -/
def toLinearRecurrence {k : ℕ} (c : Fin k → R) : LinearRecurrence R :=
  ⟨k, fun i ↦ c i.rev⟩

/-- Explicit constructor equality for `LinearRecurrence.toLinearRecurrence`. -/
theorem toLinearRecurrence_def {k : ℕ} (c : Fin k → R) :
    toLinearRecurrence c = ⟨k, fun i ↦ c i.rev⟩ :=
  rfl

/-- The order of `LinearRecurrence.toLinearRecurrence c` is `k`. -/
@[simp, grind =]
theorem toLinearRecurrence_order {k : ℕ} (c : Fin k → R) :
    (toLinearRecurrence c).order = k :=
  rfl

/-- The `i`-th coefficient of `LinearRecurrence.toLinearRecurrence c` is `c i.rev`. -/
@[simp, grind =]
theorem toLinearRecurrence_coeffs {k : ℕ} (c : Fin k → R)
    (i : Fin (toLinearRecurrence c).order) :
    (toLinearRecurrence c).coeffs i = c (i.cast (toLinearRecurrence_order c)).rev :=
  rfl

/-- A sequence `z : ℕ → R` solves `LinearRecurrence.toLinearRecurrence c` if and only if
`z n = ∑ i : Fin k, c i * z (n - (i.1 + 1))` for all `n ≥ k`. -/
theorem isSolution_toLinearRecurrence_iff {k : ℕ} (c : Fin k → R) (z : ℕ → R) :
    (toLinearRecurrence c).IsSolution z ↔
      ∀ n : ℕ, k ≤ n → z n = ∑ i : Fin k, c i * z (n - (i.1 + 1)) := by
  have hrev (m : ℕ) :
      (∑ i : Fin k, (⟨k, fun j ↦ c j.rev⟩ : LinearRecurrence R).coeffs i * z (m + i.1)) =
        ∑ i : Fin k, c i * z (m + (k - 1 - i.1)) := by
    rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < k := i.isLt
    simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    rw [show k - (i.1 + 1) = k - 1 - i.1 by omega]
  constructor
  · intro hz n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + k := ⟨n - k, (Nat.sub_add_cancel hn).symm⟩
    have hm := hz m
    change z (m + k) =
      ∑ i : Fin k, (⟨k, fun j ↦ c j.rev⟩ : LinearRecurrence R).coeffs i * z (m + i.1) at hm
    rw [hrev m] at hm
    rw [hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < k := i.isLt
    have hidx : m + (k - 1 - i.1) = m + k - (i.1 + 1) := by omega
    rw [hidx]
  · intro hz m
    have hm := hz (m + k) (Nat.le_add_left k m)
    change z (m + k) =
      ∑ i : Fin k, (⟨k, fun j ↦ c j.rev⟩ : LinearRecurrence R).coeffs i * z (m + i.1)
    rw [hrev m, hm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : i.1 < k := i.isLt
    have hidx : m + k - (i.1 + 1) = m + (k - 1 - i.1) := by omega
    rw [hidx]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial of `LinearRecurrence.toLinearRecurrence c` over a commutative
ring is `X ^ k - ∑ i : Fin k, monomial (k - 1 - i.1) (c i)`. -/
theorem charPoly_toLinearRecurrence {k : ℕ} (c : Fin k → R) :
    (toLinearRecurrence c).charPoly =
      Polynomial.X ^ k - ∑ i : Fin k, Polynomial.monomial (k - 1 - i.1) (c i) := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · set E := toLinearRecurrence c
    have hdeg : E.charPoly.natDegree = k :=
      natDegree_eq_of_degree_eq_some (E.charPoly_degree_eq_order.trans (by simp [E]))
    ext d
    rcases lt_trichotomy d k with hd | heq | hd
    · have hdE : d < E.order := (toLinearRecurrence_order c).symm ▸ hd
      rw [charPoly_coeff_of_lt hdE, toLinearRecurrence_coeffs]
      simp only [coeff_sub, coeff_X_pow, hd.ne, ↓reduceIte, zero_sub, finsetSum_coeff,
        coeff_monomial, Finsupp.single_apply]
      have hsum :
          (∑ i : Fin k, if k - 1 - i.1 = d then c i else 0) =
            c (⟨d, hd⟩ : Fin k).rev := by
        rw [Finset.sum_eq_single (⟨d, hd⟩ : Fin k).rev]
        · simp only [Fin.val_rev]
          rw [ite_eq_left (by omega)]
        · intro i _ hne
          refine ite_eq_right fun heq ↦ hne (Fin.ext ?_)
          simp only [Fin.val_rev]
          omega
        · intro hmem
          exact False.elim (hmem (Finset.mem_univ _))
      rw [hsum]
      rfl
    · subst heq
      have hlead : E.charPoly.coeff d = 1 := by
        rw [← hdeg]
        exact E.charPoly_monic.coeff_natDegree
      rw [hlead, coeff_sub, coeff_X_pow, ite_eq_left rfl, finsetSum_coeff]
      symm
      rw [sub_eq_self]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.1 < d := i.isLt
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt (hdeg ▸ hd), coeff_sub, coeff_X_pow,
        ite_eq_right hd.ne', zero_sub, finsetSum_coeff]
      symm
      rw [neg_eq_zero]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : i.1 < k := i.isLt
      rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]

end CommRing

/-! ### Coupled Two-Sequence Recurrences -/

section Semiring

variable {R : Type*} [Semiring R]

/-- A pair of sequences `(a, b)` satisfies the coupled linear recurrence defined by
`A : Fin s → Matrix (Fin 2) (Fin 2) R` when for all `n ≥ s`,
`a n = ∑ t : Fin s, (A t 0 0 * a (n - (t.1 + 1)) + A t 0 1 * b (n - (t.1 + 1)))` and
`b n = ∑ t : Fin s, (A t 1 0 * a (n - (t.1 + 1)) + A t 1 1 * b (n - (t.1 + 1)))`. -/
def IsCoupledRecurrence {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) (a b : ℕ → R) : Prop :=
  ∀ n : ℕ, s ≤ n →
    a n = ∑ t : Fin s, (A t 0 0 * a (n - (t.1 + 1)) + A t 0 1 * b (n - (t.1 + 1))) ∧
    b n = ∑ t : Fin s, (A t 1 0 * a (n - (t.1 + 1)) + A t 1 1 * b (n - (t.1 + 1)))

/-- Definitional equality for `LinearRecurrence.IsCoupledRecurrence`. -/
theorem isCoupledRecurrence_def {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) (a b : ℕ → R) :
    IsCoupledRecurrence A a b =
      (∀ n : ℕ, s ≤ n →
        a n = ∑ t : Fin s, (A t 0 0 * a (n - (t.1 + 1)) + A t 0 1 * b (n - (t.1 + 1))) ∧
        b n = ∑ t : Fin s, (A t 1 0 * a (n - (t.1 + 1)) + A t 1 1 * b (n - (t.1 + 1)))) :=
  rfl

/-- Characterization of `LinearRecurrence.IsCoupledRecurrence`. -/
@[simp, grind =]
theorem isCoupledRecurrence_iff {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) (a b : ℕ → R) :
    IsCoupledRecurrence A a b ↔
      ∀ n : ℕ, s ≤ n →
        a n = ∑ t : Fin s, (A t 0 0 * a (n - (t.1 + 1)) + A t 0 1 * b (n - (t.1 + 1))) ∧
        b n = ∑ t : Fin s, (A t 1 0 * a (n - (t.1 + 1)) + A t 1 1 * b (n - (t.1 + 1))) :=
  Iff.rfl

/-- A pair `(a, b)` satisfies `LinearRecurrence.IsCoupledRecurrence A a b` if and only if
`fun n i ↦ if i = 0 then a n else b n` is a solution of `VectorRecurrence.mk s A`. -/
theorem isCoupledRecurrence_iff_vectorRecurrence {s : ℕ}
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) (a b : ℕ → R) :
    IsCoupledRecurrence A a b ↔
      (VectorRecurrence.mk s A).IsSolution (fun n i ↦ if i = 0 then a n else b n) := by
  rw [isCoupledRecurrence_iff, VectorRecurrence.isSolution_iff_ge]
  refine forall₂_congr fun n _ ↦ ?_
  rw [funext_iff, Fin.forall_fin_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Finset.sum_apply]

/-- Recursive construction of the coupled sequence `(aₙ, bₙ)` with initial terms `(a₀, b₀)`
and transition matrices `A : Fin s → Matrix (Fin 2) (Fin 2) R`. -/
def mkCoupledSeq {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R)
    (a₀ b₀ : Fin s → R) : ℕ → R × R
  | n =>
    if h : n < s then (a₀ ⟨n, h⟩, b₀ ⟨n, h⟩)
    else
      (∑ t : Fin s,
        (A t 0 0 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).1 +
          A t 0 1 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).2),
       ∑ t : Fin s,
        (A t 1 0 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).1 +
          A t 1 1 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).2))
termination_by n => n
decreasing_by
  all_goals
    have hlt : t.1 < s := t.isLt
    omega

/-- Below the order `s`, `LinearRecurrence.mkCoupledSeq A a₀ b₀ n` equals
`(a₀ ⟨n, hn⟩, b₀ ⟨n, hn⟩)`. -/
@[simp]
theorem mkCoupledSeq_lt {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) (a₀ b₀ : Fin s → R)
    {n : ℕ} (hn : n < s) :
    mkCoupledSeq A a₀ b₀ n = (a₀ ⟨n, hn⟩, b₀ ⟨n, hn⟩) := by
  rw [mkCoupledSeq, dite_eq_left hn]

/-- For `n ≥ s`, `LinearRecurrence.mkCoupledSeq A a₀ b₀ n` satisfies the coupled recurrence step. -/
theorem mkCoupledSeq_ge {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R) (a₀ b₀ : Fin s → R)
    {n : ℕ} (hn : s ≤ n) :
    mkCoupledSeq A a₀ b₀ n =
      (∑ t : Fin s,
        (A t 0 0 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).1 +
          A t 0 1 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).2),
       ∑ t : Fin s,
        (A t 1 0 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).1 +
          A t 1 1 * (mkCoupledSeq A a₀ b₀ (n - (t.1 + 1))).2)) := by
  rw [mkCoupledSeq, dite_eq_right (Nat.not_lt_of_ge hn)]

/-- The two components of `LinearRecurrence.mkCoupledSeq A a₀ b₀` satisfy
`LinearRecurrence.IsCoupledRecurrence A`. -/
theorem isCoupledRecurrence_mkCoupledSeq {s : ℕ} (A : Fin s → Matrix (Fin 2) (Fin 2) R)
    (a₀ b₀ : Fin s → R) :
    IsCoupledRecurrence A (fun n ↦ (mkCoupledSeq A a₀ b₀ n).1)
      (fun n ↦ (mkCoupledSeq A a₀ b₀ n).2) := by
  intro n hn
  have hstep := mkCoupledSeq_ge A a₀ b₀ hn
  exact ⟨congrArg Prod.fst hstep, congrArg Prod.snd hstep⟩

end Semiring

end LinearRecurrence

/-! ### Cross-Column Matrices and Cross-Determinants -/

namespace Matrix

section Basic

variable {R : Type*}

/-- The `2 × 2` cross-column matrix formed by taking column `0` from `A` and column `1`
from `B`. -/
def crossCol (A B : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if j = 0 then A i 0 else B i 1

/-- Explicit matrix formula for `Matrix.crossCol`. -/
theorem crossCol_def (A B : Matrix (Fin 2) (Fin 2) R) :
    crossCol A B = Matrix.of fun i j ↦ if j = 0 then A i 0 else B i 1 :=
  rfl

/-- Entrywise evaluation of `Matrix.crossCol`. -/
@[simp, grind =]
theorem crossCol_apply (A B : Matrix (Fin 2) (Fin 2) R) (i j : Fin 2) :
    crossCol A B i j = if j = 0 then A i 0 else B i 1 :=
  rfl

/-- Combining a `2 × 2` matrix with itself via `Matrix.crossCol` returns the matrix itself. -/
@[simp]
theorem crossCol_self (A : Matrix (Fin 2) (Fin 2) R) : crossCol A A = A := by
  ext i j
  fin_cases j <;> simp

end Basic

section Semiring

variable {R : Type*} [Semiring R]

/-- Decomposition of `Matrix.crossCol A B` via the two elementary column-projection matrices. -/
theorem crossCol_eq_add_mul (A B : Matrix (Fin 2) (Fin 2) R) :
    crossCol A B =
      A * Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then (1 : R) else 0) +
        B * Matrix.of (fun i j ↦ if i = 1 ∧ j = 1 then (1 : R) else 0) := by
  ext i j
  fin_cases j <;> simp [Matrix.mul_apply]

/-- Left addition formula for `Matrix.crossCol`. -/
theorem crossCol_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) R) :
    crossCol (A₁ + A₂) B = crossCol A₁ B + crossCol A₂ 0 := by
  ext i j
  fin_cases j <;> simp

/-- Right addition formula for `Matrix.crossCol`. -/
theorem crossCol_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    crossCol A (B₁ + B₂) = crossCol A B₁ + crossCol 0 B₂ := by
  ext i j
  fin_cases j <;> simp

/-- Left scalar multiplication formula for `Matrix.crossCol`. -/
theorem crossCol_smul_left (c : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    crossCol (c • A) B = c • crossCol A 0 + crossCol 0 B := by
  ext i j
  fin_cases j <;> simp

/-- Right scalar multiplication formula for `Matrix.crossCol`. -/
theorem crossCol_smul_right (c : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    crossCol A (c • B) = crossCol A 0 + c • crossCol 0 B := by
  ext i j
  fin_cases j <;> simp

/-- Formula for `Matrix.crossCol 0 B` as a right column projection. -/
theorem crossCol_zero_left (B : Matrix (Fin 2) (Fin 2) R) :
    crossCol 0 B = B * Matrix.of (fun i j ↦ if i = 1 ∧ j = 1 then (1 : R) else 0) := by
  rw [crossCol_eq_add_mul, Matrix.zero_mul, zero_add]

/-- Formula for `Matrix.crossCol A 0` as a left column projection. -/
theorem crossCol_zero_right (A : Matrix (Fin 2) (Fin 2) R) :
    crossCol A 0 = A * Matrix.of (fun i j ↦ if i = 0 ∧ j = 0 then (1 : R) else 0) := by
  rw [crossCol_eq_add_mul, Matrix.zero_mul, add_zero]

end Semiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Determinant of `Matrix.crossCol` is additive in the left matrix. -/
theorem det_crossCol_add_left (A₁ A₂ B : Matrix (Fin 2) (Fin 2) R) :
    (crossCol (A₁ + A₂) B).det = (crossCol A₁ B).det + (crossCol A₂ B).det := by
  simp only [det_fin_two, crossCol_apply]
  simp
  ring

/-- Determinant of `Matrix.crossCol` is additive in the right matrix. -/
theorem det_crossCol_add_right (A B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    (crossCol A (B₁ + B₂)).det = (crossCol A B₁).det + (crossCol A B₂).det := by
  simp only [det_fin_two, crossCol_apply]
  simp
  ring

/-- Determinant of `Matrix.crossCol` scales linearly in the left matrix. -/
theorem det_crossCol_smul_left (c : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    (crossCol (c • A) B).det = c * (crossCol A B).det := by
  simp only [det_fin_two, crossCol_apply]
  simp
  ring

/-- Determinant of `Matrix.crossCol` scales linearly in the right matrix. -/
theorem det_crossCol_smul_right (c : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    (crossCol A (c • B)).det = c * (crossCol A B).det := by
  simp only [det_fin_two, crossCol_apply]
  simp
  ring

/-- Determinant of `Matrix.crossCol` vanishes when the left matrix is `0`. -/
@[simp]
theorem det_crossCol_zero_left (B : Matrix (Fin 2) (Fin 2) R) :
    (crossCol 0 B).det = 0 := by
  simp [det_fin_two]

/-- Determinant of `Matrix.crossCol` vanishes when the right matrix is `0`. -/
@[simp]
theorem det_crossCol_zero_right (A : Matrix (Fin 2) (Fin 2) R) :
    (crossCol A 0).det = 0 := by
  simp [det_fin_two]

/-- Symmetric cross-determinant of two `2 × 2` matrices:
`crossDet A B = (crossCol A B).det + (crossCol B A).det`. -/
def crossDet (A B : Matrix (Fin 2) (Fin 2) R) : R :=
  (crossCol A B).det + (crossCol B A).det

/-- Definitional formula for `Matrix.crossDet`. -/
theorem crossDet_def (A B : Matrix (Fin 2) (Fin 2) R) :
    crossDet A B = (crossCol A B).det + (crossCol B A).det :=
  rfl

/-- Symmetry of `Matrix.crossDet`. -/
theorem crossDet_comm (A B : Matrix (Fin 2) (Fin 2) R) :
    crossDet A B = crossDet B A := by
  rw [crossDet_def, crossDet_def, add_comm]

/-- Diagonal value `crossDet A A = 2 * A.det`. -/
@[simp]
theorem crossDet_self (A : Matrix (Fin 2) (Fin 2) R) :
    crossDet A A = 2 * A.det := by
  rw [crossDet_def, crossCol_self, two_mul]

/-- Evaluating `Matrix.crossDet` against the identity matrix on the left gives the trace. -/
@[simp]
theorem crossDet_one_left (A : Matrix (Fin 2) (Fin 2) R) :
    crossDet 1 A = A.trace := by
  rw [crossDet_def, det_fin_two, det_fin_two, trace_fin_two]
  simp [add_comm]

/-- Evaluating `Matrix.crossDet` against the identity matrix on the right gives the trace. -/
@[simp]
theorem crossDet_one_right (A : Matrix (Fin 2) (Fin 2) R) :
    crossDet A 1 = A.trace := by
  rw [crossDet_comm, crossDet_one_left]

/-- Additivity of `Matrix.crossDet` in its left argument. -/
theorem crossDet_add_left (A B C : Matrix (Fin 2) (Fin 2) R) :
    crossDet (A + B) C = crossDet A C + crossDet B C := by
  rw [crossDet_def, det_crossCol_add_left, det_crossCol_add_right,
    crossDet_def, crossDet_def]
  ring

/-- Additivity of `Matrix.crossDet` in its right argument. -/
theorem crossDet_add_right (A B C : Matrix (Fin 2) (Fin 2) R) :
    crossDet A (B + C) = crossDet A B + crossDet A C := by
  rw [crossDet_comm, crossDet_add_left, crossDet_comm B A, crossDet_comm C A]

/-- Scalar homogeneity of `Matrix.crossDet` in its left argument. -/
theorem crossDet_smul_left (c : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    crossDet (c • A) B = c * crossDet A B := by
  rw [crossDet_def, det_crossCol_smul_left, det_crossCol_smul_right, crossDet_def]
  ring

/-- Scalar homogeneity of `Matrix.crossDet` in its right argument. -/
theorem crossDet_smul_right (c : R) (A B : Matrix (Fin 2) (Fin 2) R) :
    crossDet A (c • B) = c * crossDet A B := by
  rw [crossDet_comm, crossDet_smul_left, crossDet_comm]

/-- Negation in the left argument of `Matrix.crossDet`. -/
theorem crossDet_neg_left (A B : Matrix (Fin 2) (Fin 2) R) :
    crossDet (-A) B = -crossDet A B := by
  have h := crossDet_smul_left (-1 : R) A B
  simpa using h

/-- Negation in the right argument of `Matrix.crossDet`. -/
theorem crossDet_neg_right (A B : Matrix (Fin 2) (Fin 2) R) :
    crossDet A (-B) = -crossDet A B := by
  rw [crossDet_comm, crossDet_neg_left, crossDet_comm]

/-- Left zero evaluation of `Matrix.crossDet`. -/
@[simp]
theorem crossDet_zero_left (B : Matrix (Fin 2) (Fin 2) R) :
    crossDet 0 B = 0 := by
  simp [crossDet_def]

/-- Right zero evaluation of `Matrix.crossDet`. -/
@[simp]
theorem crossDet_zero_right (A : Matrix (Fin 2) (Fin 2) R) :
    crossDet A 0 = 0 := by
  simp [crossDet_def]

/-- Determinant of a sum of two `2 × 2` matrices in terms of `Matrix.crossDet`. -/
theorem det_add_fin_two (A B : Matrix (Fin 2) (Fin 2) R) :
    (A + B).det = A.det + B.det + crossDet A B := by
  rw [det_fin_two, det_fin_two, det_fin_two, crossDet_def, det_fin_two, det_fin_two]
  simp
  ring

/-- Determinant of a difference of two `2 × 2` matrices in terms of `Matrix.crossDet`. -/
theorem det_sub_fin_two (A B : Matrix (Fin 2) (Fin 2) R) :
    (A - B).det = A.det + B.det - crossDet A B := by
  rw [sub_eq_add_neg, det_add_fin_two, det_neg, Fintype.card_fin, crossDet_neg_right]
  norm_num
  ring

/-- Determinant of a finite sum of `2 × 2` matrices expanded over `Matrix.crossCol`. -/
theorem det_sum_fin_two {ι : Type*} (s : Finset ι) (F : ι → Matrix (Fin 2) (Fin 2) R) :
    (∑ i ∈ s, F i).det = ∑ i ∈ s, ∑ j ∈ s, (crossCol (F i) (F j)).det := by
  rw [det_fin_two]
  simp only [Matrix.sum_apply]
  have h1 : (∑ x ∈ s, F x 0 0) * (∑ x ∈ s, F x 1 1) =
      ∑ i ∈ s, ∑ j ∈ s, F i 0 0 * F j 1 1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum s _ _
  have h2 : (∑ x ∈ s, F x 0 1) * (∑ x ∈ s, F x 1 0) =
      ∑ i ∈ s, ∑ j ∈ s, F j 0 1 * F i 1 0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul s _ _
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [det_fin_two]

/-- Determinant of an ordered `Fin n`-sum of `2 × 2` matrices grouped into individual
determinants and strict upper-triangular `Matrix.crossDet` terms. -/
theorem det_sum_fin_two_lt {n : ℕ} (F : Fin n → Matrix (Fin 2) (Fin 2) R) :
    (∑ i : Fin n, F i).det =
      ∑ i : Fin n, (F i).det +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), crossDet (F i) (F j) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, det_add_fin_two, ih (fun i ↦ F i.castSucc)]
    have hcross :
        crossDet (∑ i : Fin m, F i.castSucc) (F (Fin.last m)) =
          ∑ i : Fin m, crossDet (F i.castSucc) (F (Fin.last m)) := by
      clear ih
      induction Finset.univ (α := Fin m) using Finset.cons_induction with
      | empty => simp
      | cons a s ha hs =>
        rw [Finset.sum_cons, Finset.sum_cons, crossDet_add_left, hs]
    rw [hcross, Fin.sum_univ_castSucc (f := fun i ↦ (F i).det),
      Fin.sum_univ_castSucc (f := fun i ↦
        ∑ j ∈ Finset.univ.filter (i < ·), crossDet (F i) (F j))]
    have hlast :
        (Finset.univ.filter (Fin.last m < ·) : Finset (Fin (m + 1))) = ∅ := by
      ext j
      simp [Fin.le_last]
    have hsplit (i : Fin m) :
        (∑ j ∈ Finset.univ.filter (i.castSucc < ·), crossDet (F i.castSucc) (F j)) =
          (∑ j ∈ Finset.univ.filter (i < ·), crossDet (F i.castSucc) (F j.castSucc)) +
            crossDet (F i.castSucc) (F (Fin.last m)) := by
      have huniv :
          (Finset.univ.filter (i.castSucc < ·) : Finset (Fin (m + 1))) =
            insert (Fin.last m)
              ((Finset.univ.filter (i < ·)).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩) := by
        ext j
        refine j.lastCases ?_ ?_
        · simp [Fin.castSucc_lt_last]
        · intro k
          simp [Fin.castSucc_lt_castSucc_iff, (Fin.castSucc_lt_last k).ne]
      rw [huniv, Finset.sum_insert (by simp [(Fin.castSucc_lt_last _).ne]), Finset.sum_map]
      simp [add_comm]
    simp only [hlast, Finset.sum_empty, add_zero, hsplit, Finset.sum_add_distrib]
    ring

end CommRing

end Matrix

/-! ### Recursive and Closed-Form Coefficient Vectors -/

namespace LinearRecurrence

section CommRing

variable {R : Type*} [CommRing R]

/-- Recursive helper defining the `2 * (m + 1)` scalar recurrence coefficients from a tuple of
`m + 1` matrices of size `2 × 2`. -/
def coupledRecCoeffsAux :
    ∀ m : ℕ, (Fin (m + 1) → Matrix (Fin 2) (Fin 2) R) → Fin (2 * (m + 1)) → R
  | 0, A, i => if i.1 = 0 then (A 0).trace else -(A 0).det
  | m + 1, A, i =>
    (if h1 : i.1 < 2 * (m + 1) then
      coupledRecCoeffsAux m (fun t ↦ A t.castSucc) ⟨i.1, h1⟩
    else 0) +
    (if _h2 : i.1 = m + 1 then (A (Fin.last (m + 1))).trace
     else if _h3 : m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1) then
       -Matrix.crossDet (A ⟨i.1 - (m + 2), by omega⟩) (A (Fin.last (m + 1)))
     else 0) +
    (if i.1 = 2 * (m + 1) + 1 then -(A (Fin.last (m + 1))).det else 0)

/-- Base case (`m = 0`, order `1`) for `LinearRecurrence.coupledRecCoeffsAux`. -/
theorem coupledRecCoeffsAux_zero (A : Fin 1 → Matrix (Fin 2) (Fin 2) R) (i : Fin (2 * 1)) :
    coupledRecCoeffsAux 0 A i = if i.1 = 0 then (A 0).trace else -(A 0).det :=
  rfl

/-- Inductive step for `LinearRecurrence.coupledRecCoeffsAux`. -/
theorem coupledRecCoeffsAux_succ (m : ℕ) (A : Fin (m + 2) → Matrix (Fin 2) (Fin 2) R)
    (i : Fin (2 * (m + 2))) :
    coupledRecCoeffsAux (m + 1) A i =
      (if h1 : i.1 < 2 * (m + 1) then
        coupledRecCoeffsAux m (fun t ↦ A t.castSucc) ⟨i.1, h1⟩
      else 0) +
      (if i.1 = m + 1 then (A (Fin.last (m + 1))).trace
       else if h3 : m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1) then
         -Matrix.crossDet (A ⟨i.1 - (m + 2), by omega⟩) (A (Fin.last (m + 1)))
       else 0) +
      (if i.1 = 2 * (m + 1) + 1 then -(A (Fin.last (m + 1))).det else 0) :=
  rfl

/-- Recursive coefficient vector `c^{(s)} : Fin (2 * s) → R` of the separated scalar recurrence
for a coupled two-sequence recurrence of order `s ≥ 1`. -/
def coupledRecCoeffs {s : ℕ} (hs : 1 ≤ s) (A : Fin s → Matrix (Fin 2) (Fin 2) R) :
    Fin (2 * s) → R :=
  match s, hs with
  | 0, hs => absurd hs (by decide)
  | m + 1, _ => coupledRecCoeffsAux m A

/-- Base case (`s = 1`) for `LinearRecurrence.coupledRecCoeffs`. -/
theorem coupledRecCoeffs_one (hs : 1 ≤ 1) (A : Fin 1 → Matrix (Fin 2) (Fin 2) R)
    (i : Fin (2 * 1)) :
    coupledRecCoeffs hs A i = if i.1 = 0 then (A 0).trace else -(A 0).det :=
  rfl

/-- Recursive three-vector formula for `LinearRecurrence.coupledRecCoeffs` at `s = m + 1`
with `1 ≤ m`. -/
theorem coupledRecCoeffs_succ {m : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ m + 1)
    (A : Fin (m + 1) → Matrix (Fin 2) (Fin 2) R) (i : Fin (2 * (m + 1))) :
    coupledRecCoeffs hs A i =
      (if h1 : i.1 < 2 * m then
        coupledRecCoeffs hm (fun t ↦ A t.castSucc) ⟨i.1, h1⟩
      else 0) +
      (if i.1 = m then (A (Fin.last m)).trace
       else if h3 : m < i.1 ∧ i.1 ≤ 2 * m then
         -Matrix.crossDet (A ⟨i.1 - (m + 1), by omega⟩) (A (Fin.last m))
       else 0) +
      (if i.1 = 2 * m + 1 then -(A (Fin.last m)).det else 0) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  rfl

/-- Explicit closed-form coefficient vector `c^{(s)} : Fin (2 * s) → R` for a coupled
two-sequence recurrence of order `s` with transition matrices `A`. -/
def coupledRecCoeffsClosed (s : ℕ) (A : Fin s → Matrix (Fin 2) (Fin 2) R) (i : Fin (2 * s)) : R :=
  (if h : i.1 < s then (A ⟨i.1, h⟩).trace else 0) -
    (if he : (i.1 + 1) % 2 = 0 then (A ⟨(i.1 + 1) / 2 - 1, by omega⟩).det else 0) -
    ∑ p : Fin s × Fin s,
      if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then Matrix.crossDet (A p.1) (A p.2) else 0

/-- Definitional formula for `LinearRecurrence.coupledRecCoeffsClosed`. -/
theorem coupledRecCoeffsClosed_def (s : ℕ) (A : Fin s → Matrix (Fin 2) (Fin 2) R)
    (i : Fin (2 * s)) :
    coupledRecCoeffsClosed s A i =
      (if h : i.1 < s then (A ⟨i.1, h⟩).trace else 0) -
        (if he : (i.1 + 1) % 2 = 0 then (A ⟨(i.1 + 1) / 2 - 1, by omega⟩).det else 0) -
        ∑ p : Fin s × Fin s,
          if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then Matrix.crossDet (A p.1) (A p.2) else 0 :=
  rfl

private theorem sum_crossDet_succ (m : ℕ) (A : Fin (m + 2) → Matrix (Fin 2) (Fin 2) R)
    (k : ℕ) :
    (∑ p : Fin (m + 2) × Fin (m + 2),
      if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = k then Matrix.crossDet (A p.1) (A p.2) else 0) =
      (∑ p : Fin (m + 1) × Fin (m + 1),
        if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = k then
          Matrix.crossDet (A p.1.castSucc) (A p.2.castSucc)
        else 0) +
      (if hk : m + 1 < k ∧ k ≤ 2 * (m + 1) then
        Matrix.crossDet (A ⟨k - (m + 2), by omega⟩) (A (Fin.last (m + 1)))
      else 0) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlast_left :
      (∑ p₂ : Fin (m + 2),
        if (Fin.last (m + 1)) < p₂ ∧ (Fin.last (m + 1)).1 + p₂.1 + 1 = k then
          Matrix.crossDet (A (Fin.last (m + 1))) (A p₂)
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun p₂ _ ↦ ite_eq_right fun h ↦ ?_
    exact False.elim (not_lt_of_ge (Fin.le_last p₂) h.1)
  rw [hlast_left, add_zero]
  have hsplit_inner :
      (∑ p₁ : Fin (m + 1), ∑ p₂ : Fin (m + 2),
        if p₁.castSucc < p₂ ∧ p₁.castSucc.1 + p₂.1 + 1 = k then
          Matrix.crossDet (A p₁.castSucc) (A p₂)
        else 0) =
        (∑ p₁ : Fin (m + 1), ∑ p₂ : Fin (m + 1),
          if p₁.castSucc < p₂.castSucc ∧ p₁.castSucc.1 + p₂.castSucc.1 + 1 = k then
            Matrix.crossDet (A p₁.castSucc) (A p₂.castSucc)
          else 0) +
        (∑ p₁ : Fin (m + 1),
          if p₁.castSucc < Fin.last (m + 1) ∧
              p₁.castSucc.1 + (Fin.last (m + 1)).1 + 1 = k then
            Matrix.crossDet (A p₁.castSucc) (A (Fin.last (m + 1)))
          else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Fin.sum_univ_castSucc _
  rw [hsplit_inner]
  congr 1
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    simp [Fin.castSucc_lt_castSucc_iff]
  · split_ifs with hk
    · rw [Finset.sum_eq_single ⟨k - (m + 2), by omega⟩]
      · simp only [Fin.castSucc_lt_last, Fin.val_castSucc, Fin.val_last, true_and]
        rw [ite_eq_left (by omega)]
        rfl
      · intro q _ hne
        refine ite_eq_right fun h ↦ False.elim (hne (Fin.ext ?_))
        simp only [Fin.val_castSucc, Fin.val_last] at h
        have hq : q.1 = k - (m + 2) := by omega
        simp [hq]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    · refine Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ ?_
      simp only [Fin.val_castSucc, Fin.val_last] at h
      have hq : q.1 < m + 1 := q.isLt
      omega

private theorem coupledRecCoeffsAux_eq_coupledRecCoeffsClosed :
    ∀ (m : ℕ) (A : Fin (m + 1) → Matrix (Fin 2) (Fin 2) R) (i : Fin (2 * (m + 1))),
      coupledRecCoeffsAux m A i = coupledRecCoeffsClosed (m + 1) A i
  | 0, A, i => by
    rw [coupledRecCoeffsAux_zero, coupledRecCoeffsClosed_def]
    have hsum :
        (∑ p : Fin 1 × Fin 1,
          if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then
            Matrix.crossDet (A p.1) (A p.2)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ ?_
      have hp : p.1 = p.2 := Subsingleton.elim p.1 p.2
      exact False.elim (lt_irrefl p.1 (hp ▸ h.1))
    rw [hsum, sub_zero]
    fin_cases i <;> simp
  | m + 1, A, i => by
    have ih := coupledRecCoeffsAux_eq_coupledRecCoeffsClosed m (fun t ↦ A t.castSucc)
    rw [coupledRecCoeffsAux_succ, coupledRecCoeffsClosed_def, sum_crossDet_succ]
    by_cases h1 : i.1 < 2 * (m + 1)
    · rw [dite_eq_left h1, ih ⟨i.1, h1⟩, coupledRecCoeffsClosed_def]
      have hnotlast : i.1 ≠ 2 * (m + 1) + 1 := by omega
      simp only [hnotlast, ↓reduceIte, add_zero]
      have hdet :
          (if he : (i.1 + 1) % 2 = 0 then
            (A (Fin.castSucc ⟨(i.1 + 1) / 2 - 1, by omega⟩)).det else 0) =
          (if he : (i.1 + 1) % 2 = 0 then
            (A ⟨(i.1 + 1) / 2 - 1, by omega⟩).det else 0) := by
        split_ifs with he <;> rfl
      rw [hdet]
      rcases lt_trichotomy i.1 (m + 1) with hlt | heq | hgt
      · have hnotgt : ¬ (m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1)) := by omega
        have hlt2 : i.1 < m + 2 := Nat.lt_succ_of_lt hlt
        simp only [hlt.ne, ↓reduceIte, hnotgt, ↓reduceDIte, hlt, hlt2, Fin.castSucc_mk, add_zero]
      · have hnotgt : ¬ (m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1)) := by omega
        have hnotlt : ¬ i.1 < m + 1 := by omega
        have hlt2 : i.1 < m + 2 := by omega
        rw [ite_eq_left heq, dite_eq_right hnotgt, dite_eq_right hnotlt,
          dite_eq_left hlt2, add_zero]
        have hlast : A ⟨i.1, hlt2⟩ = A (Fin.last (m + 1)) := by
          congr 1
          exact Fin.ext heq
        rw [hlast]
        ring
      · have hgt_le : m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1) := ⟨hgt, by omega⟩
        have hnotlt1 : ¬ i.1 < m + 1 := by omega
        have hnotlt2 : ¬ i.1 < m + 2 := by omega
        simp only [hgt.ne', ↓reduceIte, hgt_le, and_self, ↓reduceDIte, hnotlt1, hnotlt2]
        ring
    · have hsum_zero :
          (∑ p : Fin (m + 1) × Fin (m + 1),
            if p.1 < p.2 ∧ p.1.1 + p.2.1 + 1 = i.1 then
              Matrix.crossDet (A p.1.castSucc) (A p.2.castSucc)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ ?_
        have hp1 : p.1.1 < p.2.1 := h.1
        have hp2 : p.2.1 < m + 1 := p.2.isLt
        omega
      have hnot_eq : i.1 ≠ m + 1 := by omega
      have hnotlt2 : ¬ i.1 < m + 2 := by omega
      simp only [h1, ↓reduceDIte, zero_add, hsum_zero, hnot_eq, ↓reduceIte, hnotlt2]
      have hi : i.1 = 2 * (m + 1) ∨ i.1 = 2 * (m + 1) + 1 := by omega
      rcases hi with h2m | h2m1
      · have hgt_le : m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1) := by omega
        have hmod : ¬ (i.1 + 1) % 2 = 0 := by omega
        have hnotlast : i.1 ≠ 2 * (m + 1) + 1 := by omega
        simp only [hgt_le, and_self, ↓reduceDIte, hnotlast, ↓reduceIte, hmod]
        ring
      · have hnotgt : ¬ (m + 1 < i.1 ∧ i.1 ≤ 2 * (m + 1)) := by omega
        have hmod : (i.1 + 1) % 2 = 0 := by omega
        rw [dite_eq_right hnotgt, dite_eq_right hnotgt, ite_eq_left h2m1, dite_eq_left hmod]
        have hlast : A ⟨(i.1 + 1) / 2 - 1, by omega⟩ = A (Fin.last (m + 1)) := by
          congr 1
          exact Fin.ext (by simp only [Fin.val_last]; omega)
        rw [hlast]
        ring

/-- Equality between the recursive coefficient vector `LinearRecurrence.coupledRecCoeffs` and the
explicit closed form `LinearRecurrence.coupledRecCoeffsClosed` for every `s ≥ 1`. -/
theorem coupledRecCoeffs_eq_coupledRecCoeffsClosed {s : ℕ} (hs : 1 ≤ s)
    (A : Fin s → Matrix (Fin 2) (Fin 2) R) (i : Fin (2 * s)) :
    coupledRecCoeffs hs A i = coupledRecCoeffsClosed s A i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = m + 1 := ⟨s - 1, (Nat.sub_add_cancel hs).symm⟩
  exact coupledRecCoeffsAux_eq_coupledRecCoeffsClosed m A i

end CommRing

end LinearRecurrence

namespace Finpartition

/-- Colors of tiles in the black-and-white domino tiling system. -/
inductive DominoColor
  | black
  | white
  deriving DecidableEq, Inhabited

/-- Finite type instance for `Finpartition.DominoColor`. -/
instance instFintypeDominoColor : Fintype DominoColor where
  elems := {DominoColor.black, DominoColor.white}
  complete c := by cases c <;> simp

end Finpartition

end Papers.arxiv_2408_12196
