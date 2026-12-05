module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Arash Javan, Omid
   Hasanzadeh, Ahmad Moussavi, "Rings Whose Non-Invertible Elements are Weakly Nil-Clean",
   arXiv:2407.10232 (v1), https://arxiv.org/abs/2407.10232v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10232.Compat
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2407_10232.Defs

import PaperLib.LinearAlgebra.Matrix.NilClean.CommutativeMatrix
import PaperLib.RingTheory.Jacobson.Quotient
import PaperLib.RingTheory.LocalRing.Noncommutative
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Papers.arxiv_2407_10232.DiagramExamples
import Papers.arxiv_2407_10232.ProductRings
import TauCeti.LinearAlgebra.Trace.Idempotent
import TauCeti.RingTheory.LocalRing.Residue

/-!
# Matrix Rings over Division and Local Rings, and Semilocal GWNC Classifications

This module formalizes under standard Lean axioms the matrix-ring and Wedderburn–Artin semilocal
classifications of generalized weakly nil-clean (`IsGWNCRing`) rings from `arXiv:2407.10232v1`:

1. **Matrix rings over division rings**: over any (not necessarily commutative) division ring `D`,
   a rank-one elementary matrix `Matrix.single i₀ i₀ a` with `a ∉ ({0, 1, -1} : Set D)` is never
   weakly nil-clean (`not_isWeaklyNilCleanElem_single_of_divisionRing`,
   `not_isWeaklyNilCleanElem_single_zero_zero`). Combining this with a rank-trace obstruction for
   `diag(1, -1, 0, …, 0)` in `Matrix (Fin n) (Fin n) (ZMod 3)` when `3 ≤ n` yields the complete
   classification of `IsGWNCRing (Matrix (Fin n) (Fin n) D)` for `2 ≤ n`
   (`isGWNCRing_matrix_divisionRing_iff`) and `3 ≤ n`
   (`isGWNCRing_matrix_divisionRing_iff_of_three_le`), together with the companion characterization
   of `IsWeaklyNilCleanRing (Matrix (Fin n) (Fin n) D)` for `1 ≤ n`
   (`isWeaklyNilCleanRing_matrix_divisionRing_iff`).
2. **Matrix rings over rings without nontrivial idempotents and over commutative rings**: if `R` is
   a nontrivial ring whose only idempotents are `0` and `1` and `Matrix (Fin n) (Fin n) R` (`2 ≤ n`)
   is GWNC, then `R` is necessarily a local ring
   (`isLocalRing_of_isGWNCRing_matrix_of_idempotent_eq_zero_or_one`), giving the radical-quotient
   and matrix-nil characterization `isGWNCRing_matrix_iff_of_idempotent_eq_zero_or_one`. Over any
   commutative ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if it is
   nil-clean, if and only if `Matrix (Fin m) (Fin m) R` is nil-clean for every `3 ≤ m`, if and only
   if `R` is nil-clean (`isGWNCRing_matrix_iff_isNilCleanRing_of_commRing`,
   `isGWNCRing_matrix_iff_forall_isNilCleanRing_of_commRing`, `isGWNCRing_matrix_commRing_tfae`).
3. **Semilocal, semisimple, Artinian, and finite GWNC rings**: applying the Wedderburn–Artin
   decomposition of `R ⧸ Ring.jacobson R` yields the four-branch classification of semilocal GWNC
   rings (`isGWNCRing_iff_of_isSemilocalRing`) and its specializations to semisimple rings
   (`isGWNCRing_iff_of_isSemisimpleRing`), left Artinian rings
   (`isGWNCRing_iff_of_isArtinianRing`, `isGWNCRing_iff_of_isArtinianRing'`), and finite rings
   (`isGWNCRing_iff_of_finite`, `isGWNCRing_iff_of_finite'`).

## Main declarations

* `four_le_enatCard_iff_exists_notMem`, `not_isWeaklyNilCleanElem_single_of_divisionRing`,
  `not_isWeaklyNilCleanElem_single_zero_zero`,
  `exists_not_isUnit_and_not_isWeaklyNilCleanElem_single_zero_zero`: elementary rank-one matrix
  obstruction over arbitrary division rings.
* `isGWNCRing_matrix_divisionRing_iff`, `isGWNCRing_matrix_divisionRing_iff_of_three_le`,
  `isWeaklyNilCleanRing_matrix_divisionRing_iff`: complete GWNC and weakly nil-clean
  classifications for matrix rings over division rings.
* `isLocalRing_of_isGWNCRing_matrix_of_idempotent_eq_zero_or_one`,
  `isGWNCRing_matrix_iff_of_idempotent_eq_zero_or_one`: matrix GWNC characterization over
  nontrivial rings with only trivial idempotents.
* `isNilCleanRing_of_isGWNCRing_matrix_of_commRing`,
  `isGWNCRing_matrix_iff_isNilCleanRing_of_commRing`,
  `isGWNCRing_matrix_iff_forall_isNilCleanRing_of_commRing`,
  `isGWNCRing_matrix_commRing_tfae`: equivalence of GWNC and nil-clean matrix rings of size `≥ 3`
  over commutative rings.
* `isGWNCRing_iff_of_isSemilocalRing`, `exists_divisionRing_iff_nontrivial_and_isUnit`,
  `isGWNCRing_iff_of_isSemisimpleRing`, `isGWNCRing_iff_of_isArtinianRing`,
  `isGWNCRing_iff_of_isArtinianRing'`, `isGWNCRing_iff_of_finite`, `isGWNCRing_iff_of_finite'`:
  semilocal, semisimple, Artinian, and finite GWNC ring classifications.

## Source correspondence

In `main.tex` (`arXiv:2407.10232v1`, lines 943–1060):

* `\label{lemma 2.32}`: `four_le_enatCard_iff_exists_notMem`,
  `not_isWeaklyNilCleanElem_single_of_divisionRing`,
  `not_isWeaklyNilCleanElem_single_zero_zero`,
  `exists_not_isUnit_and_not_isWeaklyNilCleanElem_single_zero_zero`.
* `\label{lemma 2.33}`: `isGWNCRing_matrix_divisionRing_iff`,
  `isWeaklyNilCleanRing_matrix_divisionRing_iff`.
* `\label{corollary 2.34}`: `isGWNCRing_matrix_divisionRing_iff_of_three_le`.
* `\label{cor nontriv idem}`: `isLocalRing_of_isGWNCRing_matrix_of_idempotent_eq_zero_or_one`,
  `isGWNCRing_matrix_iff_of_idempotent_eq_zero_or_one` (with the tacit nonzero ring assumption made
  explicit via `[Nontrivial R]`).
* `\label{theorem 2.35}`: `isNilCleanRing_of_isGWNCRing_matrix_of_commRing`,
  `isGWNCRing_matrix_iff_isNilCleanRing_of_commRing`,
  `isGWNCRing_matrix_iff_forall_isNilCleanRing_of_commRing`,
  `isGWNCRing_matrix_commRing_tfae`.
* `\label{theorem 2.36}`: `isGWNCRing_iff_of_isSemilocalRing`.
* `\label{corollary 2.37}`: `exists_divisionRing_iff_nontrivial_and_isUnit`,
  `isGWNCRing_iff_of_isSemisimpleRing`.
* `\label{corollary 2.38}`: `isGWNCRing_iff_of_isArtinianRing`,
  `isGWNCRing_iff_of_isArtinianRing'`, `isGWNCRing_iff_of_finite`, `isGWNCRing_iff_of_finite'`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_10232

open PaperLib

/-! ### Elementary Single-Entry Matrices over Division Rings -/

section DivisionRingSingleMatrix

private lemma vecMul_smul_left {R ι : Type*} [Ring R] [Fintype ι] (c : R) (v : ι → R)
    (M : Matrix ι ι R) : Matrix.vecMul (c • v) M = c • Matrix.vecMul v M := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private lemma vecMul_neg_left {R ι : Type*} [Ring R] [Fintype ι] (v : ι → R) (M : Matrix ι ι R) :
    Matrix.vecMul (-v) M = -Matrix.vecMul v M := by
  simpa using vecMul_smul_left (-1 : R) v M

private lemma vecMul_sub_left {R ι : Type*} [Ring R] [Fintype ι] (u v : ι → R)
    (M : Matrix ι ι R) : Matrix.vecMul (u - v) M = Matrix.vecMul u M - Matrix.vecMul v M := by
  rw [sub_eq_add_neg, Matrix.add_vecMul, vecMul_neg_left, ← sub_eq_add_neg]

private lemma vecMul_pi_single_one {R ι : Type*} [Semiring R] [Fintype ι] [DecidableEq ι]
    (i : ι) (M : Matrix ι ι R) : Matrix.vecMul (Pi.single i (1 : R)) M = M i := by
  ext j
  simp only [Matrix.vecMul, dotProduct]
  rw [Fintype.sum_eq_single i]
  · simp
  · intro k hk
    rw [Pi.single_eq_of_ne hk, zero_mul]

private lemma single_neg_eq {R ι : Type*} [Ring R] [DecidableEq ι] (i₀ : ι) (a : R) :
    Matrix.single i₀ i₀ (-a) = -Matrix.single i₀ i₀ a := by
  ext i j
  by_cases h : i₀ = i ∧ i₀ = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · rw [Matrix.single_apply_of_ne i₀ i₀ (-a) i j h, Matrix.neg_apply,
      Matrix.single_apply_of_ne i₀ i₀ a i j h, neg_zero]

private lemma vecMul_single_of_apply_eq_zero {R ι : Type*} [Semiring R] [Fintype ι]
    [DecidableEq ι] {i₀ : ι} {v : ι → R} (hv : v i₀ = 0) (a : R) :
    Matrix.vecMul v (Matrix.single i₀ i₀ a) = 0 := by
  ext j
  simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : i₀ = k
  · subst hk; rw [hv, zero_mul]
  · rw [Matrix.single_apply_of_row_ne hk i₀ j a, mul_zero]

private lemma pow_apply_col_of_forall_ne_zero {R ι : Type*} [Semiring R] [Fintype ι]
    [DecidableEq ι] {i₀ : ι} {M : Matrix ι ι R} (hcol : ∀ i : ι, i ≠ i₀ → M i i₀ = 0) :
    ∀ (k : ℕ) (i : ι), (M ^ k) i i₀ = if i = i₀ then (M i₀ i₀) ^ k else 0
  | 0, i => by
    by_cases hi : i = i₀
    · subst hi; simp
    · simp [Matrix.one_apply_ne hi, hi]
  | k + 1, i => by
    rw [pow_succ, Matrix.mul_apply, Fintype.sum_eq_single i₀]
    · rw [pow_apply_col_of_forall_ne_zero hcol k i]
      by_cases hi : i = i₀
      · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, pow_succ]
      · rw [ite_eq_right hi, ite_eq_right hi, zero_mul]
    · intro r hr; rw [hcol r hr, mul_zero]

private lemma one_le_of_pow_eq_zero_matrix {R ι : Type*} [Semiring R] [Nontrivial R]
    [Fintype ι] [DecidableEq ι] (i₀ : ι) {M : Matrix ι ι R} {m : ℕ} (hm : M ^ m = 0) : 1 ≤ m := by
  by_contra hm0
  have h0 : m = 0 := by omega
  rw [h0, pow_zero] at hm
  have h10 := congrFun (congrFun hm i₀) i₀
  rw [Matrix.one_apply_eq, Matrix.zero_apply] at h10
  exact one_ne_zero h10

private lemma isNilpotent_of_isNilpotent_single {R ι : Type*} [Semiring R]
    [Fintype ι] [DecidableEq ι] (i₀ : ι) {a : R} (h : IsNilpotent (Matrix.single i₀ i₀ a)) :
    IsNilpotent a := by
  obtain ⟨m, hm⟩ := h
  have hcol : ∀ i : ι, i ≠ i₀ → Matrix.single i₀ i₀ a i i₀ = 0 :=
    fun i hi ↦ Matrix.single_apply_of_row_ne hi.symm i₀ i₀ a
  have hdiag := pow_apply_col_of_forall_ne_zero hcol m i₀
  rw [hm, Matrix.zero_apply, ite_eq_left rfl, Matrix.single_apply_same] at hdiag
  exact ⟨m, hdiag.symm⟩

private lemma sq_eq_zero_of_isNilpotent_matrix_fin_two_divisionRing {D : Type*} [DivisionRing D]
    {N : Matrix (Fin 2) (Fin 2) D} (hN : IsNilpotent N) : N ^ 2 = 0 := by
  obtain ⟨m, hm⟩ := hN
  have hm_pos : 1 ≤ m := one_le_of_pow_eq_zero_matrix (0 : Fin 2) hm
  by_cases hrow0 : N 0 0 = 0 ∧ N 0 1 = 0
  · have hpow11 : ∀ k : ℕ, (N ^ (k + 1)) 0 0 = 0 ∧ (N ^ (k + 1)) 0 1 = 0 ∧
        (N ^ (k + 1)) 1 1 = (N 1 1) ^ (k + 1) := by
      intro k
      induction k with
      | zero => simp [hrow0.1, hrow0.2]
      | succ k ih =>
        refine ⟨?_, ?_, ?_⟩
        · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, zero_mul, zero_mul,
            add_zero]
        · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2.1, zero_mul, zero_mul,
            add_zero]
        · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hrow0.2, mul_zero, zero_add,
            ih.2.2, ← pow_succ]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have h11_pow : (N 1 1) ^ (k + 1) = 0 := by
      rw [← (hpow11 k).2.2, hm, Matrix.zero_apply]
    have h11 : N 1 1 = 0 := eq_zero_of_pow_eq_zero h11_pow
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sq, Matrix.mul_apply, Fin.sum_univ_two, hrow0.1, hrow0.2, h11]
  · by_cases hprop : ∃ c : D, N 1 0 = c * N 0 0 ∧ N 1 1 = c * N 0 1
    · obtain ⟨c, hc0, hc1⟩ := hprop
      let t : D := N 0 0 + N 0 1 * c
      have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      have hsq0 : ∀ j : Fin 2, (N * N) 0 j = t * N 0 j := fun j ↦ by
        rcases hfin2 j with rfl | rfl
        · rw [Matrix.mul_apply, Fin.sum_univ_two, hc0]; dsimp only [t]; noncomm_ring
        · rw [Matrix.mul_apply, Fin.sum_univ_two, hc1]; dsimp only [t]; noncomm_ring
      have hsq1 : ∀ j : Fin 2, (N * N) 1 j = c * (t * N 0 j) := fun j ↦ by
        rcases hfin2 j with rfl | rfl
        · rw [Matrix.mul_apply, Fin.sum_univ_two, hc0, hc1]; dsimp only [t]; noncomm_ring
        · rw [Matrix.mul_apply, Fin.sum_univ_two, hc0, hc1]; dsimp only [t]; noncomm_ring
      have hpow0 : ∀ (k : ℕ) (j : Fin 2), (N ^ (k + 1)) 0 j = t ^ k * N 0 j := by
        intro k
        induction k with
        | zero => intro j; simp
        | succ k ih =>
          intro j
          calc (N ^ (k + 2)) 0 j = (N ^ k * (N * N)) 0 j := by rw [pow_succ, pow_succ, mul_assoc]
            _ = (N ^ k) 0 0 * (t * N 0 j) + (N ^ k) 0 1 * (c * (t * N 0 j)) := by
                rw [Matrix.mul_apply, Fin.sum_univ_two, hsq0 j, hsq1 j]
            _ = ((N ^ k) 0 0 + (N ^ k) 0 1 * c) * (t * N 0 j) := by noncomm_ring
            _ = ((N ^ (k + 1)) 0 0 + (N ^ (k + 1)) 0 1 * c) * N 0 j := by
                have h00 : (N ^ (k + 1)) 0 0 = (N ^ k) 0 0 * N 0 0 + (N ^ k) 0 1 * (c * N 0 0) := by
                  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hc0]
                have h01 : (N ^ (k + 1)) 0 1 = (N ^ k) 0 0 * N 0 1 + (N ^ k) 0 1 * (c * N 0 1) := by
                  rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two, hc1]
                rw [h00, h01]; dsimp only [t]; noncomm_ring
            _ = (t ^ k * N 0 0 + (t ^ k * N 0 1) * c) * N 0 j := by rw [ih 0, ih 1]
            _ = t ^ (k + 1) * N 0 j := by rw [pow_succ]; dsimp only [t]; noncomm_ring
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      have ht_pow : t ^ k = 0 := by
        have h00 : t ^ k * N 0 0 = 0 := by rw [← hpow0 k 0, hm, Matrix.zero_apply]
        have h01 : t ^ k * N 0 1 = 0 := by rw [← hpow0 k 1, hm, Matrix.zero_apply]
        by_cases hn00 : N 0 0 = 0
        · exact (mul_eq_zero.mp h01).resolve_right (fun hn01 ↦ hrow0 ⟨hn00, hn01⟩)
        · exact (mul_eq_zero.mp h00).resolve_right hn00
      have ht0 : t = 0 := eq_zero_of_pow_eq_zero ht_pow
      ext i j
      rw [sq]
      fin_cases i <;> simp [hsq0 j, hsq1 j, ht0]
    · exfalso
      have hinj : ∀ u : Fin 2 → D, Matrix.vecMul u N = 0 → u = 0 := by
        intro u hu
        have hu0 : u 0 * N 0 0 + u 1 * N 1 0 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hu 0
        have hu1 : u 0 * N 0 1 + u 1 * N 1 1 = 0 := by
          simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun hu 1
        have hu1_eq : u 1 = 0 := by
          by_contra hu1_ne
          apply hprop
          refine ⟨-(u 1)⁻¹ * u 0, ?_, ?_⟩
          · calc N 1 0 = (u 1)⁻¹ * (u 1 * N 1 0) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hu1_ne, one_mul]
              _ = (u 1)⁻¹ * -(u 0 * N 0 0) := by rw [eq_neg_of_add_eq_zero_right hu0]
              _ = (-(u 1)⁻¹ * u 0) * N 0 0 := by noncomm_ring
          · calc N 1 1 = (u 1)⁻¹ * (u 1 * N 1 1) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hu1_ne, one_mul]
              _ = (u 1)⁻¹ * -(u 0 * N 0 1) := by rw [eq_neg_of_add_eq_zero_right hu1]
              _ = (-(u 1)⁻¹ * u 0) * N 0 1 := by noncomm_ring
        rw [hu1_eq, zero_mul, add_zero] at hu0 hu1
        have hu0_eq : u 0 = 0 := by
          by_cases hn00 : N 0 0 = 0
          · exact (mul_eq_zero.mp hu1).resolve_right (fun hn01 ↦ hrow0 ⟨hn00, hn01⟩)
          · exact (mul_eq_zero.mp hu0).resolve_right hn00
        ext t
        fin_cases t
        · exact hu0_eq
        · exact hu1_eq
      have hinj_pow : ∀ (k : ℕ) (u : Fin 2 → D), Matrix.vecMul u (N ^ k) = 0 → u = 0 := by
        intro k
        induction k with
        | zero => intro u hu; simpa using hu
        | succ k ih =>
          intro u hu
          rw [pow_succ, ← Matrix.vecMul_vecMul] at hu
          exact ih u (hinj _ hu)
      have hvm : Matrix.vecMul (Pi.single (0 : Fin 2) (1 : D)) (N ^ m) = 0 := by
        rw [hm, Matrix.vecMul_zero]
      have h10 := congrFun (hinj_pow m (Pi.single (0 : Fin 2) (1 : D)) hvm) 0
      rw [Pi.single_eq_same, Pi.zero_apply] at h10
      exact one_ne_zero h10

private lemma idempotent_eq_zero_or_one_of_divisionRing {D : Type*} [DivisionRing D] {x : D}
    (hx : x * x = x) : x = 0 ∨ x = 1 := by
  have hmul : x * (x - 1) = 0 := by rw [mul_sub, mul_one, hx, sub_self]
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

private lemma not_single_sub_idem_isNilpotent_divisionRing {D ι : Type*} [DivisionRing D]
    [Fintype ι] [DecidableEq ι] (i₀ : ι) {a : D} (ha : a ∉ ({0, 1, -1} : Set D))
    {E : Matrix ι ι D} (hE : IsIdempotentElem E) (hQ : IsNilpotent (Matrix.single i₀ i₀ a - E)) :
    False := by
  let A : Matrix ι ι D := Matrix.single i₀ i₀ a
  let Q : Matrix ι ι D := A - E
  obtain ⟨m, hm⟩ := hQ
  have hm_pos : 1 ≤ m := one_le_of_pow_eq_zero_matrix i₀ hm
  have hW1_kill : ∀ v : ι → D, v i₀ = 0 → (Matrix.vecMul v E) i₀ = 0 →
      Matrix.vecMul v A = 0 ∧ Matrix.vecMul v E = 0 ∧ Matrix.vecMul v Q = 0 := by
    intro v hv0 hvE0
    have hvA : Matrix.vecMul v A = 0 := vecMul_single_of_apply_eq_zero hv0 a
    let u : ι → D := Matrix.vecMul v E
    have huA : Matrix.vecMul u A = 0 := vecMul_single_of_apply_eq_zero hvE0 a
    have huE : Matrix.vecMul u E = u := by
      dsimp only [u]; rw [Matrix.vecMul_vecMul, hE.eq]
    have huQ : Matrix.vecMul u Q = -u := by
      dsimp only [Q]; rw [Matrix.vecMul_sub, huA, huE, zero_sub]
    have hpow_u : ∀ k : ℕ, Matrix.vecMul u (Q ^ k) = u ∨ Matrix.vecMul u (Q ^ k) = -u := by
      intro k
      induction k with
      | zero => exact Or.inl (by simp)
      | succ k ih =>
        rw [pow_succ, ← Matrix.vecMul_vecMul]
        rcases ih with hk | hk
        · rw [hk, huQ]; exact Or.inr rfl
        · rw [hk, vecMul_neg_left, huQ, neg_neg]; exact Or.inl rfl
    have hu_zero : Matrix.vecMul v E = 0 := by
      have hm_u := hpow_u m
      rw [hm, Matrix.vecMul_zero] at hm_u
      rcases hm_u with h1 | h2
      · exact h1.symm
      · exact neg_eq_zero.mp h2.symm
    have hvQ : Matrix.vecMul v Q = 0 := by
      dsimp only [Q]; rw [Matrix.vecMul_sub, hvA, hu_zero, sub_zero]
    exact ⟨hvA, hu_zero, hvQ⟩
  by_cases hcol : ∀ i : ι, i ≠ i₀ → E i i₀ = 0
  · have hE00_idem : E i₀ i₀ * E i₀ i₀ = E i₀ i₀ := by
      have h := congrFun (congrFun hE.eq i₀) i₀
      rw [Matrix.mul_apply, Fintype.sum_eq_single i₀] at h
      · exact h
      · intro k hk
        rw [hcol k hk, mul_zero]
    have hQ_col : ∀ i : ι, i ≠ i₀ → Q i i₀ = 0 := fun i hi ↦ by
      dsimp only [Q, A]
      rw [Matrix.sub_apply, Matrix.single_apply_of_row_ne hi.symm i₀ i₀ a, hcol i hi, sub_zero]
    have hQ00_pow : (Q i₀ i₀) ^ m = 0 := by
      have h := pow_apply_col_of_forall_ne_zero hQ_col m i₀
      rw [hm, Matrix.zero_apply, ite_eq_left rfl] at h
      exact h.symm
    have hQ00 : Q i₀ i₀ = 0 := eq_zero_of_pow_eq_zero hQ00_pow
    have haE : a = E i₀ i₀ := by
      have h : A i₀ i₀ - E i₀ i₀ = 0 := hQ00
      simpa [A] using sub_eq_zero.mp h
    rcases idempotent_eq_zero_or_one_of_divisionRing hE00_idem with h0 | h1
    · exact ha (by simp [haE, h0])
    · exact ha (by simp [haE, h1])
  · push Not at hcol
    obtain ⟨i₁, hi₁, hb_ne⟩ := hcol
    let b : D := E i₁ i₀
    let e₀ : ι → D := Pi.single i₀ 1
    let w₀ : ι → D := b⁻¹ • Pi.single i₁ (1 : D)
    have he₀_i₀ : e₀ i₀ = 1 := Pi.single_eq_same i₀ 1
    have hw₀_i₀ : w₀ i₀ = 0 := by
      dsimp only [w₀]
      rw [Pi.smul_apply, Pi.single_eq_of_ne hi₁.symm, smul_zero]
    have hw₀_E : (Matrix.vecMul w₀ E) i₀ = 1 := by
      dsimp only [w₀]
      rw [vecMul_smul_left, vecMul_pi_single_one, Pi.smul_apply, smul_eq_mul]
      exact inv_mul_cancel₀ hb_ne
    let π : (ι → D) → (Fin 2 → D) := fun v t ↦
      if t = 0 then v i₀ else (Matrix.vecMul (v - v i₀ • e₀) E) i₀
    have hπ_add : ∀ u v : ι → D, π (u + v) = π u + π v := by
      intro u v
      ext t
      fin_cases t
      · rfl
      · change (Matrix.vecMul ((u + v) - (u i₀ + v i₀) • e₀) E) i₀ =
            (Matrix.vecMul (u - u i₀ • e₀) E) i₀ + (Matrix.vecMul (v - v i₀ • e₀) E) i₀
        have hdecomp : (u + v) - (u i₀ + v i₀) • e₀ = (u - u i₀ • e₀) + (v - v i₀ • e₀) := by
          rw [add_smul]; abel
        rw [hdecomp, Matrix.add_vecMul, Pi.add_apply]
    have hπ_smul : ∀ (c : D) (v : ι → D), π (c • v) = c • π v := by
      intro c v
      ext t
      fin_cases t
      · rfl
      · change (Matrix.vecMul (c • v - (c * v i₀) • e₀) E) i₀ =
            c * (Matrix.vecMul (v - v i₀ • e₀) E) i₀
        have hdecomp : c • v - (c * v i₀) • e₀ = c • (v - v i₀ • e₀) := by
          rw [smul_sub, smul_smul]
        rw [hdecomp, vecMul_smul_left, Pi.smul_apply, smul_eq_mul]
    have hπ_zero : π 0 = 0 := by simpa using hπ_smul 0 0
    have hπ_e₀ : π e₀ = Pi.single 0 1 := by
      ext t; fin_cases t
      · exact he₀_i₀
      · change (Matrix.vecMul (e₀ - e₀ i₀ • e₀) E) i₀ = 0
        rw [he₀_i₀, one_smul, sub_self, Matrix.zero_vecMul, Pi.zero_apply]
    have hπ_w₀ : π w₀ = Pi.single 1 1 := by
      ext t; fin_cases t
      · exact hw₀_i₀
      · change (Matrix.vecMul (w₀ - w₀ i₀ • e₀) E) i₀ = 1
        rw [hw₀_i₀, zero_smul, sub_zero, hw₀_E]
    have hrem_W1 : ∀ v : ι → D,
        (v - (π v 0) • e₀ - (π v 1) • w₀) i₀ = 0 ∧
          (Matrix.vecMul (v - (π v 0) • e₀ - (π v 1) • w₀) E) i₀ = 0 := by
      intro v
      have hc0 : π v 0 = v i₀ := rfl
      have hc1 : π v 1 = (Matrix.vecMul (v - v i₀ • e₀) E) i₀ := rfl
      refine ⟨by simp [hc0, he₀_i₀, hw₀_i₀], ?_⟩
      rw [vecMul_sub_left, vecMul_smul_left, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hw₀_E, mul_one, hc0, hc1, sub_self]
    let Φ : Matrix ι ι D → Matrix (Fin 2) (Fin 2) D := fun M ↦
      Matrix.of fun r s ↦ if r = 0 then π (Matrix.vecMul e₀ M) s else π (Matrix.vecMul w₀ M) s
    have hintertwine : ∀ (M : Matrix ι ι D),
        (∀ r : ι → D, r i₀ = 0 → (Matrix.vecMul r E) i₀ = 0 → Matrix.vecMul r M = 0) →
        ∀ v : ι → D, π (Matrix.vecMul v M) = Matrix.vecMul (π v) (Φ M) := by
      intro M hM v
      let r : ι → D := v - (π v 0) • e₀ - (π v 1) • w₀
      have hrM : Matrix.vecMul r M = 0 := hM r (hrem_W1 v).1 (hrem_W1 v).2
      have hv_eq : v = r + (π v 0) • e₀ + (π v 1) • w₀ := by dsimp only [r]; abel
      have hvec : Matrix.vecMul v M =
          (π v 0) • Matrix.vecMul e₀ M + (π v 1) • Matrix.vecMul w₀ M := by
        conv_lhs => rw [hv_eq]
        rw [Matrix.add_vecMul, Matrix.add_vecMul, hrM, zero_add,
          vecMul_smul_left, vecMul_smul_left]
      rw [hvec, hπ_add, hπ_smul, hπ_smul]
      ext s
      simp [Φ, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    have hΦ_eq_of_intertwine : ∀ (M : Matrix ι ι D) (B : Matrix (Fin 2) (Fin 2) D),
        (∀ v : ι → D, π (Matrix.vecMul v M) = Matrix.vecMul (π v) B) → Φ M = B := by
      intro M B hMB
      ext r s
      rcases (by decide : ∀ r : Fin 2, r = 0 ∨ r = 1) r with rfl | rfl
      · have h0 := congrFun (hMB e₀) s
        rw [hπ_e₀] at h0
        exact h0.trans (congrFun (vecMul_pi_single_one 0 B) s)
      · have h1 := congrFun (hMB w₀) s
        rw [hπ_w₀] at h1
        exact h1.trans (congrFun (vecMul_pi_single_one 1 B) s)
    have hA_kill : ∀ r : ι → D, r i₀ = 0 → (Matrix.vecMul r E) i₀ = 0 → Matrix.vecMul r A = 0 :=
      fun r hr0 hrE ↦ (hW1_kill r hr0 hrE).1
    have hE_kill : ∀ r : ι → D, r i₀ = 0 → (Matrix.vecMul r E) i₀ = 0 → Matrix.vecMul r E = 0 :=
      fun r hr0 hrE ↦ (hW1_kill r hr0 hrE).2.1
    have hQ_kill : ∀ r : ι → D, r i₀ = 0 → (Matrix.vecMul r E) i₀ = 0 → Matrix.vecMul r Q = 0 :=
      fun r hr0 hrE ↦ (hW1_kill r hr0 hrE).2.2
    have hΦE_idem : IsIdempotentElem (Φ E) := by
      rw [IsIdempotentElem]
      have hmul : Φ (E * E) = Φ E * Φ E := by
        apply hΦ_eq_of_intertwine (E * E) (Φ E * Φ E)
        intro v
        rw [← Matrix.vecMul_vecMul, hintertwine E hE_kill, hintertwine E hE_kill,
          Matrix.vecMul_vecMul]
      rw [← hmul, hE.eq]
    have hΦQ_pow : ∀ k : ℕ, 1 ≤ k →
        (∀ r : ι → D, r i₀ = 0 → (Matrix.vecMul r E) i₀ = 0 → Matrix.vecMul r (Q ^ k) = 0) ∧
          Φ (Q ^ k) = (Φ Q) ^ k := by
      intro k hk
      obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      clear hk
      induction d with
      | zero => simpa using hQ_kill
      | succ d ih =>
        have hkill_next : ∀ r : ι → D, r i₀ = 0 → (Matrix.vecMul r E) i₀ = 0 →
            Matrix.vecMul r (Q ^ (d + 2)) = 0 := by
          intro r hr0 hrE
          rw [pow_succ, ← Matrix.vecMul_vecMul, ih.1 r hr0 hrE, Matrix.zero_vecMul]
        refine ⟨hkill_next, ?_⟩
        apply hΦ_eq_of_intertwine (Q ^ (d + 2)) ((Φ Q) ^ (d + 2))
        intro v
        rw [pow_succ Q (d + 1), ← Matrix.vecMul_vecMul, hintertwine Q hQ_kill,
          hintertwine (Q ^ (d + 1)) ih.1, ih.2, Matrix.vecMul_vecMul, ← pow_succ]
    have hΦQ_nil : IsNilpotent (Φ Q) := ⟨m, by
      rw [← (hΦQ_pow m hm_pos).2, hm]
      ext r s
      fin_cases r <;> simp [Φ, hπ_zero]⟩
    have hΦQ_eq : Φ Q = Φ A - Φ E := by
      apply hΦ_eq_of_intertwine Q (Φ A - Φ E)
      intro v
      dsimp only [Q]
      rw [Matrix.vecMul_sub, show Matrix.vecMul v A - Matrix.vecMul v E =
          Matrix.vecMul v A + (-1 : D) • Matrix.vecMul v E by simp [sub_eq_add_neg],
        hπ_add, hπ_smul, hintertwine A hA_kill, hintertwine E hE_kill, Matrix.vecMul_sub]
      simp [sub_eq_add_neg]
    have hΦA : Φ A = Matrix.single 0 0 a := by
      have he₀A : Matrix.vecMul e₀ A = a • e₀ := by
        rw [vecMul_pi_single_one]
        ext j
        by_cases hj : j = i₀
        · subst hj; simp [e₀, A]
        · dsimp only [A, e₀]
          rw [Matrix.single_apply_of_col_ne i₀ i₀ (Ne.symm hj) a, Pi.smul_apply,
            Pi.single_eq_of_ne hj, smul_zero]
      have hw₀A : Matrix.vecMul w₀ A = 0 := vecMul_single_of_apply_eq_zero hw₀_i₀ a
      ext r s
      fin_cases r <;> fin_cases s <;> simp [Φ, he₀A, hw₀A, hπ_smul, hπ_e₀, hπ_zero]
    have hΦE_10 : (Φ E) 1 0 = 1 := hw₀_E
    have hsq0 : (Φ A - Φ E) ^ 2 = 0 := by
      rw [← hΦQ_eq]
      exact sq_eq_zero_of_isNilpotent_matrix_fin_two_divisionRing hΦQ_nil
    have h10 := congrFun (congrFun hsq0 1) 0
    have hexp : ((Φ A - Φ E) ^ 2) 1 0 =
        (Φ A * Φ A) 1 0 - (Φ A * Φ E) 1 0 - (Φ E * Φ A) 1 0 + (Φ E * Φ E) 1 0 := by
      rw [sq]
      have h : (Φ A - Φ E) * (Φ A - Φ E) =
          Φ A * Φ A - Φ A * Φ E - Φ E * Φ A + Φ E * Φ E := by noncomm_ring
      rw [h]; simp
    rw [hexp, hΦE_idem.eq, hΦA] at h10
    have hAA : (Matrix.single (0 : Fin 2) (0 : Fin 2) a *
        Matrix.single (0 : Fin 2) (0 : Fin 2) a) 1 0 = 0 := by simp [Matrix.mul_apply]
    have hAE : (Matrix.single (0 : Fin 2) (0 : Fin 2) a * Φ E) 1 0 = 0 := by
      simp [Matrix.mul_apply]
    have hEA : (Φ E * Matrix.single (0 : Fin 2) (0 : Fin 2) a) 1 0 = a := by
      simp [Matrix.mul_apply, Fin.sum_univ_two, hΦE_10]
    rw [hAA, hAE, hEA, hΦE_10, Matrix.zero_apply] at h10
    have ha1 : a = 1 :=
      (neg_eq_iff_eq_neg.mp (eq_neg_of_add_eq_zero_left (by simpa using h10))).trans (neg_neg 1)
    exact ha (by simp [ha1])

private lemma four_le_enatCard_of_pairwise_ne {α : Type*} {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h03 : x₀ ≠ x₃)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h23 : x₂ ≠ x₃) : 4 ≤ ENat.card α := by
  let f : Fin 4 → α := fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ | 3 => x₃
  have hf : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [f] at hij <;> first
      | rfl
      | exact absurd hij h01 | exact absurd hij.symm h01
      | exact absurd hij h02 | exact absurd hij.symm h02
      | exact absurd hij h03 | exact absurd hij.symm h03
      | exact absurd hij h12 | exact absurd hij.symm h12
      | exact absurd hij h13 | exact absurd hij.symm h13
      | exact absurd hij h23 | exact absurd hij.symm h23
  simpa using ENat.card_le_card_of_injective hf

/-- Over any division ring `D`, `4 ≤ ENat.card D` holds if and only if there exists an element
`a : D` outside `{0, 1, -1}`. -/
theorem four_le_enatCard_iff_exists_notMem {D : Type*} [DivisionRing D] :
    4 ≤ ENat.card D ↔ ∃ a : D, a ∉ ({0, 1, -1} : Set D) := by
  refine ⟨fun hcard ↦ ?_, fun ⟨a, ha⟩ ↦ ?_⟩
  · by_contra hall
    push Not at hall
    let g : Fin 3 → D := fun i ↦ match i with | 0 => 0 | 1 => 1 | 2 => -1
    have hg : Function.Surjective g := fun x ↦ by
      rcases hall x with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
    have hfin : Finite D := Finite.of_surjective g hg
    let _ : Fintype D := Fintype.ofFinite D
    have hle3 : Fintype.card D ≤ 3 := (Fintype.card_le_of_surjective g hg).trans (by simp)
    have henat : ENat.card D ≤ 3 :=
      ENat.card_eq_coe_fintype_card (α := D) ▸ Nat.cast_le.mpr hle3
    exact (by decide : ¬ ((4 : ℕ∞) ≤ 3)) (hcard.trans henat)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
    obtain ⟨ha0, ha1, ha_neg1⟩ := ha
    by_cases h1 : (1 : D) = -1
    · exact four_le_enatCard_of_pairwise_ne zero_ne_one (Ne.symm ha0)
        (fun h ↦ ha_neg1 (eq_neg_of_add_eq_zero_left h.symm)) (Ne.symm ha1)
        (fun h ↦ ha0 (by rw [← add_sub_cancel_right a 1, ← h, sub_self]))
        (fun h ↦ one_ne_zero (by rw [← add_sub_cancel_left a 1, ← h, sub_self]))
    · exact four_le_enatCard_of_pairwise_ne zero_ne_one
        (fun h ↦ zero_ne_one (neg_eq_zero.mp h.symm).symm) (Ne.symm ha0) h1
        (Ne.symm ha1) (Ne.symm ha_neg1)

/-- Over any division ring `D` and finite index type `ι`, the elementary matrix
`Matrix.single i₀ i₀ a` is not weakly nil-clean whenever `a ∉ ({0, 1, -1} : Set D)`. -/
theorem not_isWeaklyNilCleanElem_single_of_divisionRing {D ι : Type*} [DivisionRing D]
    [Fintype ι] [DecidableEq ι] (i₀ : ι) {a : D} (ha : a ∉ ({0, 1, -1} : Set D)) :
    ¬ IsWeaklyNilCleanElem (Matrix.single i₀ i₀ a) := by
  rintro ⟨E, hE, hsub | hadd⟩
  · exact not_single_sub_idem_isNilpotent_divisionRing i₀ ha hE hsub
  · have hneg_notMem : -a ∉ ({0, 1, -1} : Set D) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha ⊢
      exact ⟨neg_ne_zero.mpr ha.1, fun h ↦ ha.2.2 (neg_eq_iff_eq_neg.mp h),
        fun h ↦ ha.2.1 (neg_inj.mp h)⟩
    have hneg_nil : IsNilpotent (Matrix.single i₀ i₀ (-a) - E) := by
      rw [single_neg_eq, show -Matrix.single i₀ i₀ a - E = -(Matrix.single i₀ i₀ a + E) by abel]
      exact hadd.neg
    exact not_single_sub_idem_isNilpotent_divisionRing i₀ hneg_notMem hE hneg_nil

/-- Over any nontrivial ring `R` and `2 ≤ n`, the single-entry matrix `Matrix.single 0 0 a` in
`Matrix (Fin n) (Fin n) R` is not a unit. -/
theorem not_isUnit_single_zero_zero {R : Type*} [Ring R] [Nontrivial R] {n : ℕ} (hn : 2 ≤ n)
    (a : R) :
    ¬ IsUnit (Matrix.single (⟨0, zero_lt_two.trans_le hn⟩ : Fin n)
      (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) a) := by
  rintro ⟨U, hU⟩
  let i₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let i₁ : Fin n := ⟨1, hn⟩
  have hne : i₀ ≠ i₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have h1 := congrFun (congrFun U.mul_inv i₁) i₁
  rw [hU, Matrix.mul_apply, Matrix.one_apply_eq] at h1
  have hsum0 : ∑ k : Fin n, Matrix.single i₀ i₀ a i₁ k * (↑U⁻¹ : Matrix _ _ R) k i₁ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [Matrix.single_apply_of_row_ne hne i₀ k a, zero_mul]
  rw [hsum0] at h1
  exact zero_ne_one h1

/-- Over any division ring `D` and `2 ≤ n`, the elementary matrix with `a ∉ ({0, 1, -1} : Set D)`
in the `(0, 0)`-entry and `0` elsewhere is not weakly nil-clean in `Matrix (Fin n) (Fin n) D`. -/
theorem not_isWeaklyNilCleanElem_single_zero_zero {D : Type*} [DivisionRing D] {n : ℕ}
    (hn : 2 ≤ n) {a : D} (ha : a ∉ ({0, 1, -1} : Set D)) :
    ¬ IsWeaklyNilCleanElem
      (Matrix.single (⟨0, zero_lt_two.trans_le hn⟩ : Fin n)
        (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) a) :=
  not_isWeaklyNilCleanElem_single_of_divisionRing (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) ha

/-- Over any division ring `D` with `4 ≤ ENat.card D` and `2 ≤ n`, there exists `a : D` outside
`{0, 1, -1}` whose elementary `(0, 0)`-matrix in `Matrix (Fin n) (Fin n) D` is a non-unit that is
not weakly nil-clean. -/
theorem exists_not_isUnit_and_not_isWeaklyNilCleanElem_single_zero_zero {D : Type*}
    [DivisionRing D] {n : ℕ} (hn : 2 ≤ n) (hcard : 4 ≤ ENat.card D) :
    ∃ a : D, a ∉ ({0, 1, -1} : Set D) ∧
      ¬ IsUnit (Matrix.single (⟨0, zero_lt_two.trans_le hn⟩ : Fin n)
        (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) a) ∧
      ¬ IsWeaklyNilCleanElem
        (Matrix.single (⟨0, zero_lt_two.trans_le hn⟩ : Fin n)
          (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) a) := by
  obtain ⟨a, ha⟩ := four_le_enatCard_iff_exists_notMem.mp hcard
  exact ⟨a, ha, not_isUnit_single_zero_zero hn a,
    not_isWeaklyNilCleanElem_single_zero_zero hn ha⟩

end DivisionRingSingleMatrix

/-! ### GWNC and Weakly Nil-Clean Matrix Rings over Division Rings -/

section DivisionRingMatrixClassification

private lemma nonempty_ringEquiv_zmod_two_or_three_of_subset {D : Type*} [DivisionRing D]
    (hall : ∀ a : D, a ∈ ({0, 1, -1} : Set D)) :
    Nonempty (D ≃+* ZMod 2) ∨ Nonempty (D ≃+* ZMod 3) := by
  classical
  by_cases h1 : (1 : D) = -1
  · left
    have h01 : ∀ a : D, a = 0 ∨ a = 1 := fun a ↦ by
      rcases hall a with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr h1.symm
    have h11 : (1 : D) + 1 = 0 := add_eq_zero_iff_eq_neg.mpr h1
    refine ⟨{
      toFun := fun a ↦ if a = 0 then 0 else 1
      invFun := fun x ↦ if x = 0 then 0 else 1
      left_inv := fun a ↦ by rcases h01 a with rfl | rfl <;> simp [one_ne_zero]
      right_inv := fun x ↦ by
        rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) x with rfl | rfl <;> simp [one_ne_zero]
      map_mul' := fun a b ↦ by
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl <;> simp [one_ne_zero]
      map_add' := fun a b ↦ by
        rcases h01 a with rfl | rfl <;> rcases h01 b with rfl | rfl
        · simp
        · simp [one_ne_zero]
        · simp [one_ne_zero]
        · rw [h11]; simp only [one_ne_zero, ↓reduceIte]; decide }⟩
  · right
    have h2 : (1 : D) + 1 = -1 := by
      rcases hall (1 + 1) with h0 | h1' | hneg
      · exact absurd (eq_neg_of_add_eq_zero_left h0) h1
      · exact absurd (by rw [← add_sub_cancel_right (1 : D) 1, h1', sub_self]) one_ne_zero
      · exact hneg
    have hneg1_ne0 : (-1 : D) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hneg1_ne1 : (-1 : D) ≠ 1 := fun h ↦ h1 h.symm
    have hneg2 : (-1 : D) + (-1 : D) = 1 := by
      calc (-1 : D) + (-1 : D) = -((1 : D) + 1) := by abel
        _ = 1 := by rw [h2, neg_neg]
    let toD : ZMod 3 → D := fun x ↦ match x with | 0 => 0 | 1 => 1 | 2 => -1
    have hz3 : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    let φ : ZMod 3 ≃+* D := {
      toFun := toD
      invFun := fun a ↦ if a = 0 then 0 else if a = 1 then 1 else 2
      left_inv := fun x ↦ by
        rcases hz3 x with rfl | rfl | rfl
        · simp [toD]
        · simp [toD, one_ne_zero]
        · simp [toD, hneg1_ne0, hneg1_ne1]
      right_inv := fun a ↦ by
        rcases hall a with rfl | rfl | rfl
        · simp [toD]
        · simp [toD, one_ne_zero]
        · simp [toD, hneg1_ne0, hneg1_ne1]
      map_mul' := fun x y ↦ by
        (rcases hz3 x with rfl | rfl | rfl <;> rcases hz3 y with rfl | rfl | rfl <;>
          simp only [toD, zero_mul, mul_zero, one_mul, mul_one, mul_neg, neg_zero, neg_neg])
        rfl
      map_add' := fun x y ↦ by
        rcases hz3 x with rfl | rfl | rfl <;> rcases hz3 y with rfl | rfl | rfl
        · exact (zero_add _).symm
        · exact (zero_add _).symm
        · exact (zero_add _).symm
        · exact (add_zero _).symm
        · exact h2.symm
        · exact (add_neg_cancel (1 : D)).symm
        · exact (add_zero _).symm
        · exact (neg_add_cancel (1 : D)).symm
        · exact hneg2.symm }
    exact ⟨φ.symm⟩

private lemma not_isWeaklyNilCleanElem_diag_one_neg_one_zmod_three {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsWeaklyNilCleanElem
      (Matrix.diagonal fun i : Fin n ↦
        if i.1 = 0 then (1 : ZMod 3) else if i.1 = 1 then -1 else 0) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let d : Fin n → ZMod 3 := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  let A : Matrix (Fin n) (Fin n) (ZMod 3) := Matrix.diagonal d
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := by
    intro h; have hv := congrArg Fin.val h; dsimp [i₀, i₁] at hv; omega
  have htrA : A.trace = 0 := by
    rw [Matrix.trace_diagonal]
    have hsub : ∀ i : Fin n, i ∉ ({i₀, i₁} : Finset (Fin n)) → d i = 0 := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      have h0 : i.1 ≠ 0 := fun hv ↦ hi.1 (Fin.ext hv)
      have h1 : i.1 ≠ 1 := fun hv ↦ hi.2 (Fin.ext hv)
      simp [d, h0, h1]
    rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n)))
        (fun i _ hi ↦ hsub i hi),
      Finset.sum_pair hi01]
    simp [d, i₀, i₁]
  have hrefute : ∀ {E : Matrix (Fin n) (Fin n) (ZMod 3)},
      IsIdempotentElem E → ¬ IsNilpotent (A - E) := by
    intro E hE hQ
    let Q := A - E
    have htrQ : Q.trace = 0 := (Matrix.isNilpotent_trace_of_isNilpotent hQ).eq_zero
    have htrE : E.trace = 0 := by
      have h : A.trace - E.trace = 0 := by simpa [Q, Matrix.trace_sub] using htrQ
      rw [htrA, zero_sub, neg_eq_zero] at h
      exact h
    let f : Module.End (ZMod 3) (Fin n → ZMod 3) := Matrix.toLin' E
    have hf_idem : IsIdempotentElem f := hE.map Matrix.toLinAlgEquiv'.toRingHom
    have hfinrank_cast : (Module.finrank (ZMod 3) (LinearMap.range f) : ZMod 3) = 0 := by
      rw [← LinearMap.trace_eq_finrank_range_of_isIdempotentElem hf_idem,
        Matrix.trace_toLin'_eq, htrE]
    have hdvd : 3 ∣ Module.finrank (ZMod 3) (LinearMap.range f) :=
      (ZMod.natCast_eq_zero_iff (Module.finrank (ZMod 3) (LinearMap.range f)) 3).mp hfinrank_cast
    obtain ⟨m, hm⟩ := hQ
    by_cases hr0 : Module.finrank (ZMod 3) (LinearMap.range f) = 0
    · have hbot : LinearMap.range f = ⊥ := Submodule.finrank_eq_zero.mp hr0
      have hf0 : f = 0 := LinearMap.ext fun v ↦
        (Submodule.mem_bot (R := ZMod 3)).mp (hbot ▸ LinearMap.mem_range_self f v)
      have hE0 : E = 0 := Matrix.toLinAlgEquiv'.injective (by simpa [f] using hf0)
      have hAm : A ^ m = 0 := by simpa [Q, hE0] using hm
      have hdiag_pow : (A ^ m) i₀ i₀ = (d i₀) ^ m := by rw [Matrix.diagonal_pow]; simp
      have h10 : (1 : ZMod 3) = 0 := by
        rw [hAm, Matrix.zero_apply] at hdiag_pow
        simpa [d, i₀] using hdiag_pow.symm
      exact one_ne_zero h10
    · have hr3 : 3 ≤ Module.finrank (ZMod 3) (LinearMap.range f) := by
        obtain ⟨k, hk⟩ := hdvd; omega
      let g : (Fin n → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) := {
        toFun := fun v t ↦ if t = 0 then v i₀ else v i₁
        map_add' := fun u v ↦ by ext t; fin_cases t <;> simp
        map_smul' := fun c v ↦ by ext t; fin_cases t <;> simp }
      have hg_surj : Function.Surjective g := fun u ↦ by
        refine ⟨fun i ↦ if i.1 = 0 then u 0 else if i.1 = 1 then u 1 else 0, ?_⟩
        ext t; fin_cases t <;> simp [g, i₀, i₁]
      have hrange_g : LinearMap.range g = ⊤ := LinearMap.range_eq_top.mpr hg_surj
      let W : Submodule (ZMod 3) (Fin n → ZMod 3) := LinearMap.ker g
      let Rf : Submodule (ZMod 3) (Fin n → ZMod 3) := LinearMap.range f
      have hker_dim : 2 + Module.finrank (ZMod 3) W = n := by
        have h := LinearMap.finrank_range_add_finrank_ker g
        rw [hrange_g, finrank_top, Module.finrank_fin_fun (ZMod 3),
          Module.finrank_fin_fun (ZMod 3)] at h
        exact h
      have hsup_le : Module.finrank (ZMod 3) ↥(W ⊔ Rf) ≤ n := by
        calc Module.finrank (ZMod 3) ↥(W ⊔ Rf)
            ≤ Module.finrank (ZMod 3) (Fin n → ZMod 3) := Submodule.finrank_le (W ⊔ Rf)
          _ = n := Module.finrank_fin_fun (ZMod 3)
      have hsum_eq := Submodule.finrank_sup_add_finrank_inf_eq W Rf
      have hinf_pos : 0 < Module.finrank (ZMod 3) ↥(W ⊓ Rf) := by
        change 3 ≤ Module.finrank (ZMod 3) Rf at hr3; omega
      have hinf_ne_bot : (W ⊓ Rf) ≠ ⊥ := fun hbot ↦
        Nat.lt_irrefl 0 (by rw [hbot, finrank_bot] at hinf_pos; exact hinf_pos)
      obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne_bot
      have hz_ker : g z = 0 := LinearMap.mem_ker.mp hz_mem.1
      have hz0 : z i₀ = 0 := by simpa [g] using congrFun hz_ker 0
      have hz1 : z i₁ = 0 := by simpa [g] using congrFun hz_ker 1
      have hAz : Matrix.toLin' A z = 0 := by
        ext k
        change (Matrix.mulVec A z) k = 0
        rw [Matrix.mulVec_diagonal]
        by_cases hk0 : k.1 = 0
        · rw [show k = i₀ from Fin.ext hk0, hz0, mul_zero]
        · by_cases hk1 : k.1 = 1
          · rw [show k = i₁ from Fin.ext hk1, hz1, mul_zero]
          · simp [d, hk0, hk1]
      obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hz_mem.2
      have hfz : f z = z := by
        rw [← hy]; exact congrArg (fun L : Module.End (ZMod 3) _ ↦ L y) hf_idem.eq
      let q : Module.End (ZMod 3) (Fin n → ZMod 3) := Matrix.toLin' Q
      have hqz : q z = -z := by
        have hq_eq : q = Matrix.toLin' A - f := map_sub Matrix.toLin' A E
        rw [hq_eq, LinearMap.sub_apply, hAz, hfz, zero_sub]
      have hq_pow : ∀ k : ℕ, (q ^ k) z = z ∨ (q ^ k) z = -z := by
        intro k
        induction k with
        | zero => exact Or.inl rfl
        | succ k ih =>
          rw [pow_succ']
          change q ((q ^ k) z) = z ∨ q ((q ^ k) z) = -z
          rcases ih with hk | hk
          · rw [hk, hqz]; exact Or.inr rfl
          · rw [hk, map_neg, hqz, neg_neg]; exact Or.inl rfl
      have hqm0 : q ^ m = 0 := by
        change (Matrix.toLinAlgEquiv' Q) ^ m = 0; rw [← map_pow, hm, map_zero]
      have hmz := hq_pow m
      rw [hqm0, LinearMap.zero_apply] at hmz
      rcases hmz with hz_eq | hz_eq
      · exact hz_ne hz_eq.symm
      · exact hz_ne (neg_eq_zero.mp hz_eq.symm)
  rintro ⟨E, hE, hsub | hadd⟩
  · exact hrefute hE hsub
  · let σ : Fin n ≃ Fin n := Equiv.swap i₀ i₁
    let ψ : Matrix (Fin n) (Fin n) (ZMod 3) ≃+* Matrix (Fin n) (Fin n) (ZMod 3) :=
      Matrix.reindexRingEquiv (ZMod 3) σ
    have hψA : ψ (-A) = A := by
      ext r s
      change -(A (σ.symm r) (σ.symm s)) = A r s
      by_cases hrs : r = s
      · subst hrs
        simp only [A, Matrix.diagonal_apply_eq]
        by_cases hr0 : r = i₀
        · subst hr0; rw [Equiv.symm_swap, Equiv.swap_apply_left]; simp [d, i₀, i₁]
        · by_cases hr1 : r = i₁
          · subst hr1; rw [Equiv.symm_swap, Equiv.swap_apply_right]; simp [d, i₀, i₁]
          · rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hr0 hr1]
            have h0 : r.1 ≠ 0 := fun hv ↦ hr0 (Fin.ext hv)
            have h1 : r.1 ≠ 1 := fun hv ↦ hr1 (Fin.ext hv)
            simp [d, h0, h1]
      · have hσrs : σ.symm r ≠ σ.symm s := fun h ↦ hrs (σ.symm.injective h)
        simp [A, Matrix.diagonal_apply_ne _ hrs, Matrix.diagonal_apply_ne _ hσrs]
    have hneg_nil : IsNilpotent (-A - E) := by
      rw [show -A - E = -(A + E) by abel]
      exact hadd.neg
    have hmapped : IsNilpotent (A - ψ E) := by
      rw [← hψA, ← map_sub]
      exact hneg_nil.map ψ.toRingHom
    exact hrefute (hE.map ψ.toRingHom) hmapped

private lemma not_isGWNCRing_matrix_zmod_three_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsGWNCRing (Matrix (Fin n) (Fin n) (ZMod 3)) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hgwnc
  let d : Fin n → ZMod 3 := fun i ↦ if i.1 = 0 then 1 else if i.1 = 1 then -1 else 0
  let A : Matrix (Fin n) (Fin n) (ZMod 3) := Matrix.diagonal d
  let i₂ : Fin n := ⟨2, hn⟩
  have hdet0 : A.det = 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_eq_zero (Finset.mem_univ i₂) (by simp [d, i₂])
  have hnu : ¬ IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet0]
    exact not_isUnit_zero
  exact not_isWeaklyNilCleanElem_diag_one_neg_one_zmod_three hn
    (IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit hnu)

private def matrixFinOneRingEquiv (R : Type*) [Semiring R] :
    Matrix (Fin 1) (Fin 1) R ≃+* R where
  toFun M := M 0 0
  invFun r := Matrix.of fun _ _ ↦ r
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  map_mul' M N := by simp [Matrix.mul_apply]
  map_add' _ _ := rfl

private def matrixCastSizeRingEquiv {m n : ℕ} (h : m = n) (R : Type*) [Semiring R] :
    Matrix (Fin m) (Fin m) R ≃+* Matrix (Fin n) (Fin n) R := by
  subst h
  exact RingEquiv.refl _

private lemma isNilCleanRing_matrix_of_ringEquiv_zmod_two {R : Type*} [Ring R]
    (iso : R ≃+* ZMod 2) (n : ℕ) : Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) := by
  let eqv : Matrix (Fin n) (Fin n) (ZMod 2) ≃+* Matrix (Fin n) (Fin n) R := iso.symm.mapMatrix
  exact Ring.IsNilCleanRing.of_surjective eqv.toRingHom eqv.surjective

/-- For `2 ≤ n` and any division ring `D`, the matrix ring `Matrix (Fin n) (Fin n) D` is GWNC if
and only if `D` is ring-isomorphic to `ZMod 2`, or `D` is ring-isomorphic to `ZMod 3` and `n = 2`.
-/
theorem isGWNCRing_matrix_divisionRing_iff {D : Type*} [DivisionRing D] {n : ℕ} (hn : 2 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) D) ↔
      Nonempty (D ≃+* ZMod 2) ∨ (Nonempty (D ≃+* ZMod 3) ∧ n = 2) := by
  refine ⟨fun hgwnc ↦ ?_, fun h ↦ ?_⟩
  · have hall : ∀ a : D, a ∈ ({0, 1, -1} : Set D) := by
      intro a
      by_contra ha
      exact not_isWeaklyNilCleanElem_single_zero_zero hn ha
        (IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit (not_isUnit_single_zero_zero hn a))
    rcases nonempty_ringEquiv_zmod_two_or_three_of_subset hall with h2 | h3
    · exact Or.inl h2
    · obtain ⟨iso3⟩ := h3
      right
      refine ⟨⟨iso3⟩, ?_⟩
      by_contra hn2
      have hn3 : 3 ≤ n := by omega
      have hgwnc3 : IsGWNCRing (Matrix (Fin n) (Fin n) (ZMod 3)) :=
        (isGWNCRing_iff_of_ringEquiv iso3.mapMatrix).mp hgwnc
      exact not_isGWNCRing_matrix_zmod_three_of_three_le hn3 hgwnc3
  · rcases h with h2 | ⟨h3, rfl⟩
    · obtain ⟨iso2⟩ := h2
      have := isNilCleanRing_matrix_of_ringEquiv_zmod_two iso2 n
      exact inferInstance
    · obtain ⟨iso3⟩ := h3
      exact (isGWNCRing_iff_of_ringEquiv iso3.mapMatrix).mpr instIsGWNCRingMatrixFinTwoZModThree

/-- For `3 ≤ n` and any division ring `D`, `Matrix (Fin n) (Fin n) D` is GWNC if and only if `D` is
ring-isomorphic to `ZMod 2`. -/
theorem isGWNCRing_matrix_divisionRing_iff_of_three_le {D : Type*} [DivisionRing D] {n : ℕ}
    (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) D) ↔ Nonempty (D ≃+* ZMod 2) := by
  rw [isGWNCRing_matrix_divisionRing_iff (by omega : 2 ≤ n)]
  refine ⟨fun h ↦ h.resolve_right fun ⟨_, hn2⟩ ↦ by omega, Or.inl⟩

/-- For `1 ≤ n` and any division ring `D`, `Matrix (Fin n) (Fin n) D` is weakly nil-clean if and
only if `D` is ring-isomorphic to `ZMod 2`, or `D` is ring-isomorphic to `ZMod 3` and `n = 1`. -/
theorem isWeaklyNilCleanRing_matrix_divisionRing_iff {D : Type*} [DivisionRing D] {n : ℕ}
    (hn : 1 ≤ n) :
    IsWeaklyNilCleanRing (Matrix (Fin n) (Fin n) D) ↔
      Nonempty (D ≃+* ZMod 2) ∨ (Nonempty (D ≃+* ZMod 3) ∧ n = 1) := by
  refine ⟨fun hwnc ↦ ?_, fun h ↦ ?_⟩
  · by_cases hn1 : n = 1
    · subst hn1
      have hall : ∀ a : D, a ∈ ({0, 1, -1} : Set D) := by
        intro a
        by_contra ha
        exact not_isWeaklyNilCleanElem_single_of_divisionRing (0 : Fin 1) ha
          (IsWeaklyNilCleanRing.isWeaklyNilCleanElem _)
      rcases nonempty_ringEquiv_zmod_two_or_three_of_subset hall with h2 | h3
      · exact Or.inl h2
      · exact Or.inr ⟨h3, rfl⟩
    · have hn2 : 2 ≤ n := by omega
      have hgwnc : IsGWNCRing (Matrix (Fin n) (Fin n) D) := inferInstance
      rcases (isGWNCRing_matrix_divisionRing_iff hn2).mp hgwnc with h2 | ⟨h3, rfl⟩
      · exact Or.inl h2
      · obtain ⟨iso3⟩ := h3
        exfalso
        have hwnc3 : IsWeaklyNilCleanRing (Matrix (Fin 2) (Fin 2) (ZMod 3)) :=
          (isWeaklyNilCleanRing_iff_of_ringEquiv iso3.mapMatrix).mp hwnc
        exact not_isWeaklyNilCleanRing_matrix_fin_two_zmod_three hwnc3
  · rcases h with h2 | ⟨h3, rfl⟩
    · obtain ⟨iso2⟩ := h2
      have := isNilCleanRing_matrix_of_ringEquiv_zmod_two iso2 n
      exact inferInstance
    · obtain ⟨iso3⟩ := h3
      exact (isWeaklyNilCleanRing_iff_of_ringEquiv
        ((matrixFinOneRingEquiv D).trans iso3)).mpr instIsWeaklyNilCleanRingZModThree

end DivisionRingMatrixClassification

/-! ### Matrix Rings over Rings Without Nontrivial Idempotents -/

section TrivialIdempotentsMatrix

private lemma jacobson_matrix_eq (R : Type*) [Ring R] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Ring.jacobson (Matrix ι ι R) = (Ring.jacobson R).matrix ι := by
  rw [← Ideal.jacobson_bot, ← TwoSidedIdeal.bot_asIdeal, ← TwoSidedIdeal.asIdeal_jacobson,
    ← TwoSidedIdeal.matrix_jacobson_bot, TwoSidedIdeal.asIdeal_matrix,
    TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, Ideal.jacobson_bot]

private instance instIsTwoSidedMatrixIdeal {R : Type*} [Ring R] (I : Ideal R) [I.IsTwoSided]
    (ι : Type*) [Fintype ι] [DecidableEq ι] : (I.matrix ι).IsTwoSided where
  mul_mem_of_left {M} N hM i j := by
    rw [Matrix.mul_apply]
    exact Ideal.sum_mem I fun k _ ↦ Ideal.IsTwoSided.mul_mem_of_left (N k j) (hM i k)

private noncomputable def matrixQuotientIdealRingEquiv {R : Type*} [Ring R] (I : Ideal R)
    [I.IsTwoSided] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix ι ι R ⧸ I.matrix ι) ≃+* Matrix ι ι (R ⧸ I) := by
  let Φ : Matrix ι ι R →+* Matrix ι ι (R ⧸ I) := (Ideal.Quotient.mk I).mapMatrix
  have hΦ_surj : Function.Surjective Φ := fun M ↦ by
    choose lift hlift using fun i j ↦ Ideal.Quotient.mk_surjective (M i j)
    exact ⟨Matrix.of lift, Matrix.ext fun i j ↦ hlift i j⟩
  have hker : I.matrix ι = RingHom.ker Φ := by
    ext M
    simp [Φ, RingHom.mem_ker, ← Matrix.ext_iff, Ideal.Quotient.eq_zero_iff_mem]
  exact (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hΦ_surj)

private lemma isUnit_neg_or_eq_zero_of_one_sub_idem_eq_unit_add_single {R : Type*} [Ring R]
    [Nontrivial R] (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {n : ℕ} (hn : 2 ≤ n)
    {E : Matrix (Fin n) (Fin n) R} (hE : IsIdempotentElem E)
    (U : (Matrix (Fin n) (Fin n) R)ˣ) (b : R)
    (h1E : 1 - E = (U : Matrix (Fin n) (Fin n) R) +
      Matrix.single (⟨0, zero_lt_two.trans_le hn⟩ : Fin n)
        (⟨0, zero_lt_two.trans_le hn⟩ : Fin n) b) :
    E = 0 ∨ IsUnit (-b) := by
  let i₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let B : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₀ b
  let V : Matrix (Fin n) (Fin n) R := ↑U⁻¹
  let F : Matrix (Fin n) (Fin n) R := V * (1 - E) * (U : Matrix (Fin n) (Fin n) R)
  have hF_idem : IsIdempotentElem F := by
    rw [IsIdempotentElem]
    calc (V * (1 - E) * (U : Matrix _ _ R)) * (V * (1 - E) * (U : Matrix _ _ R))
        = V * (1 - E) * ((U : Matrix _ _ R) * V) * (1 - E) * (U : Matrix _ _ R) := by
          simp only [mul_assoc]
      _ = V * ((1 - E) * (1 - E)) * (U : Matrix _ _ R) := by
          rw [U.mul_inv, mul_one]; simp only [mul_assoc]
      _ = F := by rw [hE.one_sub.eq]
  have hFV : F * V = 1 + V * B := by
    calc F * V = V * (1 - E) * ((U : Matrix _ _ R) * V) := by dsimp [F]; simp only [mul_assoc]
      _ = V * (1 - E) := by rw [U.mul_inv, mul_one]
      _ = V * ((U : Matrix _ _ R) + B) := by rw [h1E]
      _ = V * (U : Matrix _ _ R) + V * B := mul_add _ _ _
      _ = 1 + V * B := by rw [U.inv_mul]
  have h1FV : 1 - F * V = -(V * B) := by rw [hFV]; abel
  have h1F_eq : 1 - F = -(((1 - F) * V) * B) := by
    calc 1 - F = (1 - F) - ((1 - F) * F) * V := by
          rw [hF_idem.one_sub_mul_self, zero_mul, sub_zero]
      _ = (1 - F) * (1 - F * V) := by noncomm_ring
      _ = (1 - F) * -(V * B) := by rw [h1FV]
      _ = -(((1 - F) * V) * B) := by noncomm_ring
  have h1F_col : ∀ (i j : Fin n), j ≠ i₀ → (1 - F) i j = 0 := by
    intro i j hj
    rw [h1F_eq, Matrix.neg_apply, Matrix.mul_apply]
    have hsum : ∑ k : Fin n, ((1 - F) * V) i k * B k j = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        dsimp only [B]; rw [Matrix.single_apply_of_col_ne i₀ k (Ne.symm hj) b, mul_zero]
    rw [hsum, neg_zero]
  have he_idem : IsIdempotentElem ((1 - F) i₀ i₀) := by
    rw [IsIdempotentElem]
    have h := congrFun (congrFun hF_idem.one_sub.eq i₀) i₀
    rw [Matrix.mul_apply, Fintype.sum_eq_single i₀] at h
    · exact h
    · intro k hk; rw [h1F_col i₀ k hk, zero_mul]
  rcases hidem ((1 - F) i₀ i₀) he_idem with he0 | he1
  · left
    have h1F_zero : 1 - F = 0 := by
      ext i j
      by_cases hj : j = i₀
      · subst hj
        have h := congrFun (congrFun hF_idem.one_sub.eq i) i₀
        rw [Matrix.mul_apply, Fintype.sum_eq_single i₀] at h
        · rw [he0, mul_zero] at h; exact h.symm
        · intro k hk; rw [h1F_col i k hk, zero_mul]
      · exact h1F_col i j hj
    have hF1 : F = 1 := (sub_eq_zero.mp h1F_zero).symm
    have h1E_one : 1 - E = 1 := by
      calc 1 - E = ((U : Matrix _ _ R) * V) * (1 - E) * ((U : Matrix _ _ R) * V) := by
            rw [U.mul_inv, one_mul, mul_one]
        _ = (U : Matrix _ _ R) * F * V := by dsimp [F]; simp only [mul_assoc]
        _ = 1 := by rw [hF1, mul_one, U.mul_inv]
    exact sub_eq_self.mp h1E_one
  · right
    have hF_row0 : ∀ k : Fin n, F i₀ k = 0 := fun k ↦ by
      by_cases hk : k = i₀
      · subst hk; exact sub_eq_self.mp he1
      · exact neg_eq_zero.mp (by simpa [Matrix.one_apply_ne (Ne.symm hk)] using h1F_col i₀ k hk)
    have hFV00 : (F * V) i₀ i₀ = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hF_row0 k, zero_mul]
    have hv_left : V i₀ i₀ * (-b) = 1 := by
      have h := congrFun (congrFun h1FV i₀) i₀
      rw [Matrix.sub_apply, Matrix.one_apply_eq, hFV00, sub_zero, Matrix.neg_apply,
        Matrix.mul_apply, Fintype.sum_eq_single i₀] at h
      · simpa [B, mul_neg] using h.symm
      · intro k hk
        dsimp only [B]; rw [Matrix.single_apply_of_row_ne (Ne.symm hk) i₀ i₀ b, mul_zero]
    have hprod_idem : IsIdempotentElem ((-b) * V i₀ i₀) := by
      rw [IsIdempotentElem, mul_assoc, ← mul_assoc (V i₀ i₀) (-b), hv_left, one_mul]
    rcases hidem ((-b) * V i₀ i₀) hprod_idem with hp0 | hp1
    · exfalso
      have hb0 : -b = 0 := by
        calc -b = (-b) * (V i₀ i₀ * (-b)) := by rw [hv_left, mul_one]
          _ = ((-b) * V i₀ i₀) * (-b) := (mul_assoc _ _ _).symm
          _ = 0 := by rw [hp0, zero_mul]
      rw [hb0, mul_zero] at hv_left
      exact zero_ne_one hv_left
    · exact ⟨⟨-b, V i₀ i₀, hp1, hv_left⟩, rfl⟩

/-- If `R` is a nontrivial ring whose only idempotents are `0` and `1` and
`Matrix (Fin n) (Fin n) R` is GWNC for some `2 ≤ n`, then `R` is a local ring. -/
theorem isLocalRing_of_isGWNCRing_matrix_of_idempotent_eq_zero_or_one {R : Type*} [Ring R]
    [Nontrivial R] (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {n : ℕ} (hn : 2 ≤ n)
    [IsGWNCRing (Matrix (Fin n) (Fin n) R)] : IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  let i₀ : Fin n := ⟨0, zero_lt_two.trans_le hn⟩
  let A : Matrix (Fin n) (Fin n) R := Matrix.single i₀ i₀ a
  obtain ⟨E, hE, hsub | hadd⟩ :=
    IsGWNCRing.isWeaklyNilCleanElem_of_not_isUnit (not_isUnit_single_zero_zero hn a)
  · obtain ⟨U, hU⟩ := hsub.isUnit_one_add
    have h1E : 1 - E = (U : Matrix (Fin n) (Fin n) R) + Matrix.single i₀ i₀ (-a) := by
      rw [hU, single_neg_eq i₀ a]; abel
    rcases isUnit_neg_or_eq_zero_of_one_sub_idem_eq_unit_add_single hidem hn hE U (-a) h1E with
      rfl | hu
    · rw [sub_zero] at hsub
      exact Or.inr (isNilpotent_of_isNilpotent_single i₀ hsub).isUnit_one_sub
    · exact Or.inl (neg_neg a ▸ hu)
  · obtain ⟨U, hU⟩ := hadd.isUnit_one_sub
    have h1E : 1 - E = (U : Matrix (Fin n) (Fin n) R) + A := by rw [hU]; abel
    rcases isUnit_neg_or_eq_zero_of_one_sub_idem_eq_unit_add_single hidem hn hE U a h1E with
      rfl | hu
    · rw [add_zero] at hadd
      exact Or.inr (isNilpotent_of_isNilpotent_single i₀ hadd).isUnit_one_sub
    · exact Or.inl ((IsUnit.neg_iff a).mp hu)

/-- Over any nontrivial ring `R` whose only idempotents are `0` and `1` and any `2 ≤ n`,
`Matrix (Fin n) (Fin n) R` is GWNC if and only if `(Ring.jacobson R).matrix (Fin n)` is nil and
either `(R ⧸ Ring.jacobson R) ≃+* ZMod 2` or (`(R ⧸ Ring.jacobson R) ≃+* ZMod 3` and `n = 2`). -/
theorem isGWNCRing_matrix_iff_of_idempotent_eq_zero_or_one {R : Type*} [Ring R] [Nontrivial R]
    (hidem : ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1) {n : ℕ} (hn : 2 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 2) ∧
        ∀ M ∈ (Ring.jacobson R).matrix (Fin n), IsNilpotent M) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3) ∧ n = 2 ∧
        ∀ M ∈ (Ring.jacobson R).matrix (Fin n), IsNilpotent M) := by
  let eqvQuot : (Matrix (Fin n) (Fin n) R ⧸ Ring.jacobson (Matrix (Fin n) (Fin n) R)) ≃+*
      Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R) :=
    (Ideal.quotEquivOfEq (jacobson_matrix_eq R (Fin n))).trans
      (matrixQuotientIdealRingEquiv (Ring.jacobson R) (Fin n))
  refine ⟨fun hgwnc ↦ ?_, fun h ↦ ?_⟩
  · have : IsLocalRing R := isLocalRing_of_isGWNCRing_matrix_of_idempotent_eq_zero_or_one hidem hn
    obtain ⟨hJ_nil, hQ_gwnc⟩ :=
      (isGWNCRing_iff_jacobson_isNil_and_quotient (R := Matrix (Fin n) (Fin n) R)).mp hgwnc
    have hmat_nil : ∀ M ∈ (Ring.jacobson R).matrix (Fin n), IsNilpotent M := by
      rwa [← jacobson_matrix_eq R (Fin n)]
    have hdiv_gwnc : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ Ring.jacobson R)) :=
      (isGWNCRing_iff_of_ringEquiv eqvQuot).mp hQ_gwnc
    rcases (isGWNCRing_matrix_divisionRing_iff hn).mp hdiv_gwnc with h2 | ⟨h3, hn2⟩
    · exact Or.inl ⟨h2, hmat_nil⟩
    · exact Or.inr ⟨h3, hn2, hmat_nil⟩
  · refine (isGWNCRing_iff_jacobson_isNil_and_quotient (R := Matrix (Fin n) (Fin n) R)).mpr ?_
    rcases h with ⟨h2, hmat_nil⟩ | ⟨h3, rfl, hmat_nil⟩
    · obtain ⟨iso2⟩ := h2
      refine ⟨by rwa [jacobson_matrix_eq R (Fin n)],
        (isGWNCRing_iff_of_ringEquiv eqvQuot).mpr ?_⟩
      have := isNilCleanRing_matrix_of_ringEquiv_zmod_two iso2 n
      exact inferInstance
    · obtain ⟨iso3⟩ := h3
      refine ⟨by rwa [jacobson_matrix_eq R (Fin 2)],
        (isGWNCRing_iff_of_ringEquiv eqvQuot).mpr ?_⟩
      exact (isGWNCRing_iff_of_ringEquiv iso3.mapMatrix).mpr instIsGWNCRingMatrixFinTwoZModThree

end TrivialIdempotentsMatrix

/-! ### Commutative Matrix Rings of Size `n ≥ 3` -/

section CommutativeMatrixGWNC

/-- Over any commutative ring `R`, if `Matrix (Fin n) (Fin n) R` is GWNC for some `3 ≤ n`, then
`R` is nil-clean (in fact, strongly nil-clean). -/
theorem isNilCleanRing_of_isGWNCRing_matrix_of_commRing {R : Type*} [CommRing R] {n : ℕ}
    (hn : 3 ≤ n) [hgwnc : IsGWNCRing (Matrix (Fin n) (Fin n) R)] :
    Ring.IsNilCleanRing R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact inferInstance
  · let i₀ : Fin n := ⟨0, by omega⟩
    have hJ_nil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
      intro x hx
      have hmem : Matrix.single i₀ i₀ x ∈ Ring.jacobson (Matrix (Fin n) (Fin n) R) := by
        rw [jacobson_matrix_eq, Ideal.mem_matrix]
        intro i j
        by_cases hij : i₀ = i ∧ i₀ = j
        · rcases hij with ⟨rfl, rfl⟩; simpa using hx
        · rw [Matrix.single_apply_of_ne i₀ i₀ x i j hij]; exact (Ring.jacobson R).zero_mem
      exact isNilpotent_of_isNilpotent_single i₀
        (isNilpotent_of_mem_jacobson_of_isGWNCRing hmem)
    have hbool : ∀ r : R, r ^ 2 - r ∈ Ring.jacobson R := by
      intro r
      rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
      intro 𝔪 h𝔪
      let _ : Field (R ⧸ 𝔪) := @Ideal.Quotient.field R _ 𝔪 h𝔪
      let Φ : Matrix (Fin n) (Fin n) R →+* Matrix (Fin n) (Fin n) (R ⧸ 𝔪) :=
        (Ideal.Quotient.mk 𝔪).mapMatrix
      have hΦ_surj : Function.Surjective Φ := fun M ↦ by
        choose lift hlift using fun i j ↦ Ideal.Quotient.mk_surjective (M i j)
        exact ⟨Matrix.of lift, Matrix.ext fun i j ↦ hlift i j⟩
      have hgwnc_quot : IsGWNCRing (Matrix (Fin n) (Fin n) (R ⧸ 𝔪)) :=
        IsGWNCRing.of_surjective Φ hΦ_surj
      obtain ⟨iso2⟩ := (isGWNCRing_matrix_divisionRing_iff_of_three_le hn).mp hgwnc_quot
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      apply iso2.injective
      simp only [map_zero, map_sub, map_pow]
      exact (by decide : ∀ z : ZMod 2, z ^ 2 - z = 0) (iso2 (Ideal.Quotient.mk 𝔪 r))
    have hsnc : Ring.IsStronglyNilCleanRing R :=
      Ring.isStronglyNilCleanRing_of_sq_sub_self_mem_of_isNil (Ring.jacobson R) hJ_nil hbool
    exact inferInstance

/-- Over any commutative ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`Matrix (Fin n) (Fin n) R` is nil-clean. -/
theorem isGWNCRing_matrix_iff_isNilCleanRing_of_commRing {R : Type*} [CommRing R] {n : ℕ}
    (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔ Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ inferInstance⟩
  have : Ring.IsNilCleanRing R := isNilCleanRing_of_isGWNCRing_matrix_of_commRing hn
  exact inferInstance

/-- Over any commutative ring `R` and `3 ≤ n`, `Matrix (Fin n) (Fin n) R` is GWNC if and only if
`Matrix (Fin m) (Fin m) R` is nil-clean for every `3 ≤ m`. -/
theorem isGWNCRing_matrix_iff_forall_isNilCleanRing_of_commRing {R : Type*} [CommRing R] {n : ℕ}
    (hn : 3 ≤ n) :
    IsGWNCRing (Matrix (Fin n) (Fin n) R) ↔
      ∀ m : ℕ, 3 ≤ m → Ring.IsNilCleanRing (Matrix (Fin m) (Fin m) R) := by
  refine ⟨fun _ m _ ↦ ?_, fun h ↦ ?_⟩
  · have : Ring.IsNilCleanRing R := isNilCleanRing_of_isGWNCRing_matrix_of_commRing hn
    exact inferInstance
  · have : Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R) := h n hn
    exact inferInstance

/-- Four-way equivalence (`List.TFAE`) for `n × n` matrix rings (`3 ≤ n`) over a commutative ring
`R`: `Matrix (Fin n) (Fin n) R` being GWNC, `Matrix (Fin n) (Fin n) R` being nil-clean,
`Matrix (Fin m) (Fin m) R` being nil-clean for all `3 ≤ m`, and `R` being nil-clean are
equivalent. -/
theorem isGWNCRing_matrix_commRing_tfae (R : Type*) [CommRing R] {n : ℕ} (hn : 3 ≤ n) :
    List.TFAE
      [IsGWNCRing (Matrix (Fin n) (Fin n) R),
       Ring.IsNilCleanRing (Matrix (Fin n) (Fin n) R),
       ∀ m : ℕ, 3 ≤ m → Ring.IsNilCleanRing (Matrix (Fin m) (Fin m) R),
       Ring.IsNilCleanRing R] := by
  tfae_have 1 → 4 := fun _ ↦ isNilCleanRing_of_isGWNCRing_matrix_of_commRing hn
  tfae_have 4 → 3 := fun _ _ _ ↦ inferInstance
  tfae_have 3 → 2 := fun h ↦ h n hn
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_finish

end CommutativeMatrixGWNC

/-! ### Semilocal, Semisimple, Artinian, and Finite GWNC Rings -/

section SemilocalClassification

universe u

private def piSplitOneFinEquiv {m : ℕ} (A : Fin m → Type*) [∀ i, Ring (A i)] (i₀ : Fin m) :
    (∀ i, A i) ≃+* A i₀ × (∀ j : {j : Fin m // j ≠ i₀}, A j.1) where
  toFun x := (x i₀, fun j ↦ x j.1)
  invFun p i := if h : i = i₀ then h ▸ p.1 else p.2 ⟨i, h⟩
  left_inv x := funext fun i ↦ by
    by_cases h : i = i₀
    · subst h; simp
    · simp [h]
  right_inv p := Prod.ext (by simp) (funext fun j ↦ by
    dsimp only
    split_ifs with h
    · exact absurd h j.2
    · rfl)
  map_mul' _ _ := Prod.ext rfl rfl
  map_add' _ _ := Prod.ext rfl rfl

private lemma isWeaklyNilCleanRing_of_isGWNCRing_fin_pi_of_three_le {m : ℕ} (hm : 3 ≤ m)
    {A : Fin m → Type*} [∀ i, Ring (A i)] [∀ i, Nontrivial (A i)] [hpi : IsGWNCRing (∀ i, A i)] :
    IsWeaklyNilCleanRing (∀ i, A i) := by
  classical
  obtain ⟨hwnc, hsub⟩ := (isGWNCRing_pi_fin_iff hm (R := A)).mp hpi
  by_cases hall : ∀ i, Ring.IsNilCleanRing (A i)
  · have : Ring.IsNilCleanRing (∀ i, A i) := Ring.instIsNilCleanRingPi
    exact inferInstance
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hrest : ∀ j : {j : Fin m // j ≠ i₀}, Ring.IsNilCleanRing (A j.1) := fun j ↦ by
      by_contra hnot
      exact j.2 (congrArg Subtype.val
        (Subsingleton.elim (⟨j.1, hnot⟩ : {i : Fin m // ¬ Ring.IsNilCleanRing (A i)}) ⟨i₀, hi₀⟩))
    have : IsWeaklyNilCleanRing (A i₀) := hwnc i₀
    have : Ring.IsNilCleanRing (∀ j : {j : Fin m // j ≠ i₀}, A j.1) := Ring.instIsNilCleanRingPi
    have hprod : IsWeaklyNilCleanRing (A i₀ × ∀ j : {j : Fin m // j ≠ i₀}, A j.1) :=
      isWeaklyNilCleanRing_prod_of_isNilCleanRing_right
    exact (isWeaklyNilCleanRing_iff_of_ringEquiv (piSplitOneFinEquiv A i₀)).mpr hprod

private lemma nontrivial_matrix_of_neZero {k : ℕ} (hk : NeZero k) (S : Type*) [DivisionRing S] :
    Nontrivial (Matrix (Fin k) (Fin k) S) :=
  ⟨⟨0, 1, fun h01 ↦ by
    have h := congrFun (congrFun h01 0) 0
    rw [Matrix.zero_apply, Matrix.one_apply_eq] at h
    exact zero_ne_one h⟩⟩

/-- **Semilocal GWNC Classification**: a semilocal ring `R` is GWNC if and only if one of the
following holds:
1. `R` is a local ring and `Ring.jacobson R` is nil;
2. `(R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)` and `Ring.jacobson R` is nil;
3. `(R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3` and `Ring.jacobson R` is nil;
4. `R` is a weakly nil-clean ring. -/
theorem isGWNCRing_iff_of_isSemilocalRing {R : Type u} [Ring R] [IsSemilocalRing R] :
    IsGWNCRing R ↔
      (IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      IsWeaklyNilCleanRing R := by
  refine ⟨fun hgwnc ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨hJ, hQ⟩ := (isGWNCRing_iff_jacobson_isNil_and_quotient (R := R)).mp hgwnc
    have liftWNC : ∀ {S : Type u} [Ring S], ((R ⧸ Ring.jacobson R) ≃+* S) →
        IsWeaklyNilCleanRing S → IsWeaklyNilCleanRing R := fun eqv hw ↦
      (isWeaklyNilCleanRing_iff_quotient_of_isNil (Ring.jacobson R) hJ).mpr
        ((isWeaklyNilCleanRing_iff_of_ringEquiv eqv).mpr hw)
    rcases IsSemisimpleRing.exists_ringEquiv_pi_matrix_divisionRing (R ⧸ Ring.jacobson R) with
      ⟨_ | _ | _ | m', D, d, _, hd_nz, ⟨eqv⟩⟩
    · have : Subsingleton (∀ i : Fin 0, Matrix (Fin (d i)) (Fin (d i)) (D i)) :=
        ⟨fun f g ↦ funext fun i ↦ Fin.elim0 i⟩
      exact Or.inr (Or.inr (Or.inr (liftWNC eqv inferInstance)))
    · let M : Fin 1 → Type _ := fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)
      let e1 : (∀ i : Fin 1, M i) ≃+* M 0 := RingEquiv.piUnique M
      have hM0_gwnc : IsGWNCRing (M 0) :=
        (isGWNCRing_iff_of_ringEquiv (eqv.trans e1)).mp hQ
      by_cases hd0_one : d 0 = 1
      · left
        let eqvD : (R ⧸ Ring.jacobson R) ≃+* D 0 :=
          eqv.trans (e1.trans ((matrixCastSizeRingEquiv hd0_one (D 0)).trans
            (matrixFinOneRingEquiv (D 0))))
        exact ⟨IsLocalRing.of_ringEquiv_divisionRing_quotient_jacobson eqvD, hJ⟩
      · have hd0_two : 2 ≤ d 0 := by have := Nat.pos_of_ne_zero (hd_nz 0).out; omega
        rcases (isGWNCRing_matrix_divisionRing_iff hd0_two).mp hM0_gwnc with h2 | ⟨h3, hd0_eq2⟩
        · obtain ⟨iso2⟩ := h2
          have : Ring.IsNilCleanRing (M 0) :=
            isNilCleanRing_matrix_of_ringEquiv_zmod_two iso2 (d 0)
          exact Or.inr (Or.inr (Or.inr (liftWNC (eqv.trans e1) inferInstance)))
        · obtain ⟨iso3⟩ := h3
          exact Or.inr (Or.inl ⟨⟨eqv.trans (e1.trans
            ((matrixCastSizeRingEquiv hd0_eq2 (D 0)).trans iso3.mapMatrix))⟩, hJ⟩)
    · let M : Fin 2 → Type _ := fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)
      let e2 : (∀ i : Fin 2, M i) ≃+* M 0 × M 1 := RingEquiv.piFinTwo M
      have hprod_gwnc : IsGWNCRing (M 0 × M 1) :=
        (isGWNCRing_iff_of_ringEquiv (eqv.trans e2)).mp hQ
      have ⟨hw0, hw1⟩ := @isWeaklyNilCleanRing_of_isGWNCRing_prod (M 0) (M 1) _ _
        (nontrivial_matrix_of_neZero (hd_nz 0) (D 0))
        (nontrivial_matrix_of_neZero (hd_nz 1) (D 1)) hprod_gwnc
      have hd0_pos : 1 ≤ d 0 := Nat.pos_of_ne_zero (hd_nz 0).out
      have hd1_pos : 1 ≤ d 1 := Nat.pos_of_ne_zero (hd_nz 1).out
      rcases (isWeaklyNilCleanRing_matrix_divisionRing_iff hd0_pos).mp hw0 with
        h0_2 | ⟨h0_3, hd0_eq1⟩
      · obtain ⟨iso0⟩ := h0_2
        have : Ring.IsNilCleanRing (M 0) := isNilCleanRing_matrix_of_ringEquiv_zmod_two iso0 (d 0)
        exact Or.inr (Or.inr (Or.inr (liftWNC (eqv.trans e2)
          (@isWeaklyNilCleanRing_prod_of_isNilCleanRing_left (M 0) (M 1) _ _ inferInstance hw1))))
      · obtain ⟨iso0⟩ := h0_3
        rcases (isWeaklyNilCleanRing_matrix_divisionRing_iff hd1_pos).mp hw1 with
          h1_2 | ⟨h1_3, hd1_eq1⟩
        · obtain ⟨iso1⟩ := h1_2
          have : Ring.IsNilCleanRing (M 1) :=
            isNilCleanRing_matrix_of_ringEquiv_zmod_two iso1 (d 1)
          exact Or.inr (Or.inr (Or.inr (liftWNC (eqv.trans e2)
            (@isWeaklyNilCleanRing_prod_of_isNilCleanRing_right (M 0) (M 1) _ _ hw0
              inferInstance))))
        · obtain ⟨iso1⟩ := h1_3
          let f0 : M 0 ≃+* ZMod 3 :=
            (matrixCastSizeRingEquiv hd0_eq1 (D 0)).trans
              ((matrixFinOneRingEquiv (D 0)).trans iso0)
          let f1 : M 1 ≃+* ZMod 3 :=
            (matrixCastSizeRingEquiv hd1_eq1 (D 1)).trans
              ((matrixFinOneRingEquiv (D 1)).trans iso1)
          exact Or.inr (Or.inr (Or.inl ⟨⟨eqv.trans (e2.trans (RingEquiv.prodCongr f0 f1))⟩, hJ⟩))
    · let M : Fin (m' + 3) → Type _ := fun i ↦ Matrix (Fin (d i)) (Fin (d i)) (D i)
      have hM_nt : ∀ i, Nontrivial (M i) := fun i ↦ nontrivial_matrix_of_neZero (hd_nz i) (D i)
      have hpi : IsGWNCRing (∀ i, M i) := (isGWNCRing_iff_of_ringEquiv eqv).mp hQ
      exact Or.inr (Or.inr (Or.inr (liftWNC eqv
        (@isWeaklyNilCleanRing_of_isGWNCRing_fin_pi_of_three_le (m' + 3) (by omega) M _
          hM_nt hpi))))
  · rcases h with ⟨hloc, hJ⟩ | ⟨hM2, hJ⟩ | ⟨h33, hJ⟩ | hwnc
    · refine ⟨fun a ha ↦ ?_⟩
      have haJ : a ∈ Ring.jacobson R := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr ha
      exact ⟨0, IsIdempotentElem.zero, Or.inl (by simpa using hJ a haJ)⟩
    · obtain ⟨isoM2⟩ := hM2
      exact (isGWNCRing_iff_jacobson_isNil_and_quotient (R := R)).mpr
        ⟨hJ, (isGWNCRing_iff_of_ringEquiv isoM2).mpr instIsGWNCRingMatrixFinTwoZModThree⟩
    · obtain ⟨iso33⟩ := h33
      exact (isGWNCRing_iff_jacobson_isNil_and_quotient (R := R)).mpr
        ⟨hJ, (isGWNCRing_iff_of_ringEquiv iso33).mpr isGWNCRing_zmod_three_prod⟩
    · exact inferInstance

/-- A ring `R` extends to a `DivisionRing R` compatible with its `Ring R` structure if and only if
`R` is nontrivial and every nonzero element of `R` is a two-sided unit. -/
theorem exists_divisionRing_iff_nontrivial_and_isUnit {R : Type*} [inst : Ring R] :
    (∃ d : DivisionRing R, d.toRing = inst) ↔
      Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsUnit x := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun ⟨hnt, hu⟩ ↦ ?_⟩
  · subst hd
    let _ : DivisionRing R := d
    exact ⟨inferInstance, fun x hx ↦ IsUnit.mk0 x hx⟩
  · exact ⟨DivisionRing.ofIsUnitOrEqZero fun a ↦ or_iff_not_imp_right.mpr (hu a), rfl⟩

/-- **Semisimple GWNC Classification**: a semisimple ring `R` is GWNC if and only if `R` is a
division ring (`Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsUnit x`), or
`R ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)`, or `R ≃+* ZMod 3 × ZMod 3`, or `R` is weakly nil-clean. -/
theorem isGWNCRing_iff_of_isSemisimpleRing {R : Type*} [Ring R] [IsSemisimpleRing R] :
    IsGWNCRing R ↔
      (Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsUnit x) ∨
      Nonempty (R ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)) ∨
      Nonempty (R ≃+* ZMod 3 × ZMod 3) ∨
      IsWeaklyNilCleanRing R := by
  have hjac : Ring.jacobson R = ⊥ := IsArtinianRing.isSemisimpleRing_iff_jacobson.mp inferInstance
  let eqvBot : R ≃+* (R ⧸ Ring.jacobson R) :=
    ((Ideal.quotEquivOfEq hjac).trans (RingEquiv.quotientBot R)).symm
  have hJ_nil : ∀ x ∈ Ring.jacobson R, IsNilpotent x := by
    intro x hx
    rw [hjac, Ideal.mem_bot] at hx
    rw [hx]
    exact IsNilpotent.zero
  have hloc_iff : IsLocalRing R ↔ Nontrivial R ∧ ∀ x : R, x ≠ 0 → IsUnit x := by
    refine ⟨fun hloc ↦ ⟨hloc.toNontrivial, fun x hx ↦ ?_⟩, fun ⟨hnt, hu⟩ ↦ ?_⟩
    · by_contra hnu
      have hxJ : x ∈ Ring.jacobson R := TauCeti.IsLocalRing.mem_jacobson_iff_not_isUnit.mpr hnu
      rw [hjac, Ideal.mem_bot] at hxJ
      exact hx hxJ
    · refine @IsLocalRing.of_isUnit_or_isUnit_one_sub_self R _ hnt fun a ↦ ?_
      by_cases ha : a = 0
      · exact Or.inr (by rw [ha, sub_zero]; exact isUnit_one)
      · exact Or.inl (hu a ha)
  rw [isGWNCRing_iff_of_isSemilocalRing, hloc_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨hdiv, _⟩ | ⟨hM2, _⟩ | ⟨h33, _⟩ | hwnc
    · exact Or.inl hdiv
    · obtain ⟨isoM2⟩ := hM2; exact Or.inr (Or.inl ⟨eqvBot.trans isoM2⟩)
    · obtain ⟨iso33⟩ := h33; exact Or.inr (Or.inr (Or.inl ⟨eqvBot.trans iso33⟩))
    · exact Or.inr (Or.inr (Or.inr hwnc))
  · rcases h with hdiv | hM2 | h33 | hwnc
    · exact Or.inl ⟨hdiv, hJ_nil⟩
    · obtain ⟨isoM2⟩ := hM2; exact Or.inr (Or.inl ⟨⟨eqvBot.symm.trans isoM2⟩, hJ_nil⟩)
    · obtain ⟨iso33⟩ := h33; exact Or.inr (Or.inr (Or.inl ⟨⟨eqvBot.symm.trans iso33⟩, hJ_nil⟩))
    · exact Or.inr (Or.inr (Or.inr hwnc))

private lemma isNilpotent_of_mem_jacobson_of_isArtinianRing {R : Type*} [Ring R]
    [IsArtinianRing R] {x : R} (hx : x ∈ Ring.jacobson R) : IsNilpotent x := by
  obtain ⟨k, hk⟩ := IsSemiprimaryRing.isNilpotent (R := R)
  refine ⟨k, ?_⟩
  have hmem : x ^ k ∈ (Ring.jacobson R) ^ k := Ideal.pow_mem_pow hx k
  rwa [hk, Submodule.zero_eq_bot, Ideal.mem_bot] at hmem

/-- **Artinian GWNC Classification**: a left Artinian ring `R` is GWNC if and only if either `R` is
a local ring with nil Jacobson radical, or `(R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2)
(ZMod 3)` with nil Jacobson radical, or `(R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3` with nil
Jacobson radical, or `R` is weakly nil-clean. -/
theorem isGWNCRing_iff_of_isArtinianRing {R : Type*} [Ring R] [IsArtinianRing R] :
    IsGWNCRing R ↔
      (IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      IsWeaklyNilCleanRing R :=
  isGWNCRing_iff_of_isSemilocalRing

/-- Simplified Artinian GWNC classification using automatic nilpotency of `Ring.jacobson R` in any
left Artinian ring. -/
theorem isGWNCRing_iff_of_isArtinianRing' {R : Type*} [Ring R] [IsArtinianRing R] :
    IsGWNCRing R ↔
      IsLocalRing R ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)) ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3) ∨
      IsWeaklyNilCleanRing R := by
  have hJ : ∀ x ∈ Ring.jacobson R, IsNilpotent x :=
    fun _ hx ↦ isNilpotent_of_mem_jacobson_of_isArtinianRing hx
  rw [isGWNCRing_iff_of_isArtinianRing]
  tauto

/-- **Finite GWNC Classification**: a finite ring `R` is GWNC if and only if either `R` is a local
ring with nil Jacobson radical, or `(R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)` with
nil Jacobson radical, or `(R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3` with nil Jacobson radical, or
`R` is weakly nil-clean. -/
theorem isGWNCRing_iff_of_finite {R : Type*} [Ring R] [Finite R] :
    IsGWNCRing R ↔
      (IsLocalRing R ∧ ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      (Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3) ∧
        ∀ x ∈ Ring.jacobson R, IsNilpotent x) ∨
      IsWeaklyNilCleanRing R := by
  have : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  exact isGWNCRing_iff_of_isArtinianRing

/-- Simplified finite GWNC classification using automatic nilpotency of `Ring.jacobson R` in any
finite ring. -/
theorem isGWNCRing_iff_of_finite' {R : Type*} [Ring R] [Finite R] :
    IsGWNCRing R ↔
      IsLocalRing R ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* Matrix (Fin 2) (Fin 2) (ZMod 3)) ∨
      Nonempty ((R ⧸ Ring.jacobson R) ≃+* ZMod 3 × ZMod 3) ∨
      IsWeaklyNilCleanRing R := by
  have : IsArtinianRing R := isArtinianRing_iff.mpr isArtinian_of_finite
  exact isGWNCRing_iff_of_isArtinianRing'

end SemilocalClassification

end Papers.arxiv_2407_10232

end
