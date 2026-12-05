module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashkan Nikseresht, Shohreh Namazi, Marziyeh
   Beygi Khormaei, "Linear Complementary Equi-Dual Codes", arXiv:2408.05509 (v1),
   https://arxiv.org/abs/2408.05509v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Papers.arxiv_2408_05509.Defs

import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linear Complementary Equi-Dual Codes: Permutation Characteristic-Polynomial Sums and `\Pi_k`

This module formalizes the permutation-matrix sum identities, characteristic-polynomial summation
formulas over the symmetric group, the `3 × 3` characteristic-2 trace theorem, the resulting cases
of condition `\Pi_k`, and the Section 4 observation on constant row/column sum `-1` from
`arXiv:2408.05509v1`. All permutation-sum and involution-cancellation results avoid dividing by
`2` in the coefficient ring and hold in every characteristic.

## Main declarations

* `allOnesMatrix`, `allOnesMatrix_apply`: the `k × k` all-ones square matrix `U`.
* `sum_permMatrixHom_even`, `sum_permMatrixHom_odd`, `sum_det_smul_permMatrixHom`,
  `sum_permMatrixHom`: even, odd, signed, and full permutation-matrix sums (Lemma `\ref{psigma}`).
* `charpoly_eq_sum_principalMinorSum`, `sum_principalMinorSum_one_permMatrix_mul`,
  `sum_eq_zero_of_involution_neg`, `sum_principalMinorSum_permMatrix_mul_eq_zero`: principal-minor
  charpoly expansion, trace sum, involution cancellation, and vanishing of higher minor sums
  (Theorems `\ref{CA}`, `\ref{delta2}`, Lemma `\ref{correspondence}`, Theorem `\ref{delta}`).
* `sum_charpoly_permMatrix_mul`, `errata_cor_c1dd_counterexample`, `sum_charpoly_permMatrix`,
  `factorial_pred_mul_add_sum_eq_zero`: charpoly sums over `S_k`, the literal-statement
  counterexample for Corollary `\ref{c1dd}`, and the `(k - 1)!` obstruction (Corollaries
  `\ref{c1dd}`–`\ref{c3dd}`).
* `trace_eq_one_of_symm_char_two`, `piCondition_three_of_char_two`,
  `sum_entries_eq_neg_of_char_zero_or_le_char`, `piCondition_of_char_zero_or_le_char`,
  `piCondition_one`, `piCondition_two`, `piCondition_three`: Lemma `\ref{33}` and Corollary
  `\ref{c4dd}`.
* `hasEigenvalue_neg_one_permMatrix_mul_of_rowSum_or_colSum_neg_one`: Section 4 observation on
  matrices with every row sum or every column sum equal to `-1`.

## Source correspondence (`main.tex`, `arXiv:2408.05509v1`)

* `\label{33}` (lines 765–805): `trace_eq_one_of_symm_char_two`, `piCondition_three_of_char_two`
* `\label{psigma}` (lines 816–831): `allOnesMatrix`, `sum_permMatrixHom_even`,
  `sum_permMatrixHom_odd`, `sum_det_smul_permMatrixHom`, `sum_permMatrixHom`
* `\label{CA}` (lines 841–844): `charpoly_eq_sum_principalMinorSum`
* `\label{delta2}` (lines 848–862): `sum_principalMinorSum_one_permMatrix_mul`
* `\label{correspondence}` (lines 865–868): `sum_eq_zero_of_involution_neg`
* `\label{delta}` (lines 869–881): `sum_principalMinorSum_permMatrix_mul_eq_zero`
* `\label{c1dd}` (lines 883–889): `sum_charpoly_permMatrix_mul`, `errata_cor_c1dd_counterexample`
* `\label{c2dd}` (lines 898–903): `sum_charpoly_permMatrix`
* `\label{c3dd}` (lines 905–913): `factorial_pred_mul_add_sum_eq_zero`
* `\label{c4dd}` (lines 915–925): `sum_entries_eq_neg_of_char_zero_or_le_char`,
  `piCondition_of_char_zero_or_le_char`, `piCondition_one`, `piCondition_two`, `piCondition_three`
* Section 4 (lines 1057–1059): `hasEigenvalue_neg_one_permMatrix_mul_of_rowSum_or_colSum_neg_one`

## Formalization Notes

* In `arXiv:2408.05509v1`, Corollary `\ref{c1dd}` prints `C_{P_\pi}(x)` on the left-hand side
  instead of `C_{P_\pi A}(x)`. The intended formula for `P_\pi A` is proved in
  `sum_charpoly_permMatrix_mul`, and `errata_cor_c1dd_counterexample` gives `k = 1`, `A = 0` over
  `ℚ` witnessing that the literal printed statement does not hold.
-/

public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2408_05509

/-! ### All-ones matrix and permutation-matrix sums (Lemma `\ref{psigma}`) -/

section PermMatrixSums

/-- The `k × k` all-ones square matrix `U` with every entry equal to `1`. -/
@[expose] def allOnesMatrix (R : Type*) [One R] (k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun _ _ ↦ 1

/-- Entrywise evaluation of `allOnesMatrix`. -/
@[simp]
theorem allOnesMatrix_apply (R : Type*) [One R] (k : ℕ) (i j : Fin k) :
    allOnesMatrix R k i j = 1 :=
  rfl

private theorem card_perm_apply_eq {k : ℕ} (hk : 1 ≤ k) (i j : Fin k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i).card = (k - 1).factorial := by
  have hconst : ∀ i' : Fin k,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i').card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i).card := fun i' ↦
    Finset.card_bij (fun σ _ ↦ Equiv.swap i i' * σ)
      (fun σ hσ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        simp [Equiv.Perm.mul_apply, hσ])
      (fun _ _ _ _ h ↦ mul_left_cancel h)
      (fun τ hτ ↦ ⟨Equiv.swap i i' * τ, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [Equiv.Perm.mul_apply, hτ], by simp [← mul_assoc]⟩)
  have hsum : ∑ i' : Fin k,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i').card = k.factorial := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion
          (fun i' : Fin k ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i') =
          Finset.univ := by ext σ; simp
      rw [huniv, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    · intro a _ b _ hab
      exact Finset.disjoint_left.mpr fun σ ha hb ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact hab (ha.symm.trans hb)
  simp_rw [hconst] at hsum
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    ← Nat.mul_factorial_pred (by omega)] at hsum
  exact Nat.eq_of_mul_eq_mul_left (by omega) hsum

private theorem card_perm_sign_apply_eq {k : ℕ} (hk : 3 ≤ k) (i j : Fin k) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1).filter
        fun σ ↦ σ j = i).card = (k - 1).factorial / 2 ∧
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = -1).filter
        fun σ ↦ σ j = i).card = (k - 1).factorial / 2 := by
  let S := Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i
  let E := (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1).filter
    fun σ ↦ σ j = i
  let O := (Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = -1).filter
    fun σ ↦ σ j = i
  have hdisj : Disjoint E O := Finset.disjoint_left.mpr fun σ hE hO ↦ by
    have h1 : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hE).1).2
    have h2 : Equiv.Perm.sign σ = -1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hO).1).2
    exact absurd (h1.symm.trans h2) (by decide)
  have hunion : E ∪ O = S := by
    ext σ
    simp only [E, O, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h, fun h ↦ ?_⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h2
    · exact Or.inl ⟨h1, h⟩
    · exact Or.inr ⟨h2, h⟩
  have htot : E.card + O.card = (k - 1).factorial := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact card_perm_apply_eq (by omega) i j
  have hcard_er : 1 < ((Finset.univ : Finset (Fin k)).erase j).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_er
  let τ : Equiv.Perm (Fin k) := Equiv.swap a b
  have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne
    (Finset.mem_erase.mp ha).1.symm (Finset.mem_erase.mp hb).1.symm
  have hτsign : Equiv.Perm.sign τ = -1 := Equiv.Perm.sign_swap hab
  have heq : E.card = O.card := Finset.card_bij (fun σ _ ↦ σ * τ)
    (fun σ hσ ↦ by
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by rw [map_mul, hσ.1, hτsign, one_mul], by simp [Equiv.Perm.mul_apply, hτj, hσ.2]⟩)
    (fun _ _ _ _ h ↦ mul_right_cancel h)
    (fun σ hσ ↦ ⟨σ * τ, by
      simp only [E, O, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      exact ⟨by rw [map_mul, hσ.1, hτsign]; decide, by simp [Equiv.Perm.mul_apply, hτj, hσ.2]⟩,
      by rw [mul_assoc, Equiv.swap_mul_self, mul_one]⟩)
  change E.card = (k - 1).factorial / 2 ∧ O.card = (k - 1).factorial / 2
  exact ⟨by omega, by omega⟩

variable {R : Type*} [CommRing R]

private theorem sum_permMatrixHom_apply (k : ℕ) (s : Finset (Equiv.Perm (Fin k))) (i j : Fin k) :
    (∑ σ ∈ s, Matrix.permMatrixHom (R := R) σ) i j =
      ((s.filter fun σ : Equiv.Perm (Fin k) ↦ σ j = i).card : R) := by
  rw [Matrix.sum_apply]; simp_rw [permMatrixHom_apply]; rw [Finset.sum_boole]

/-- For `k ≥ 3`, the sum of all even `k × k` permutation matrices equals `((k - 1)! / 2) • U` over
any commutative ring `R`. -/
theorem sum_permMatrixHom_even {k : ℕ} (hk : 3 ≤ k) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1),
        Matrix.permMatrixHom (R := R) σ =
      (((k - 1).factorial / 2 : ℕ) : R) • allOnesMatrix R k := by
  ext i j
  rw [sum_permMatrixHom_apply, (card_perm_sign_apply_eq hk i j).1]
  simp [allOnesMatrix_apply]

/-- For `k ≥ 3`, the sum of all odd `k × k` permutation matrices equals `((k - 1)! / 2) • U` over
any commutative ring `R`. -/
theorem sum_permMatrixHom_odd {k : ℕ} (hk : 3 ≤ k) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = -1),
        Matrix.permMatrixHom (R := R) σ =
      (((k - 1).factorial / 2 : ℕ) : R) • allOnesMatrix R k := by
  ext i j
  rw [sum_permMatrixHom_apply, (card_perm_sign_apply_eq hk i j).2]
  simp [allOnesMatrix_apply]

private theorem det_permMatrixHom {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    (Matrix.permMatrixHom (R := R) σ).det = (Equiv.Perm.sign σ : R) := by
  rw [Matrix.permMatrixHom_apply, Matrix.det_permutation, Equiv.Perm.sign_inv]

/-- For `k ≥ 3`, the sum of `(det P_σ) • P_σ` over all `σ ∈ S_k` vanishes over any commutative
ring `R`. -/
theorem sum_det_smul_permMatrixHom {k : ℕ} (hk : 3 ≤ k) :
    ∑ σ : Equiv.Perm (Fin k),
        (Matrix.permMatrixHom (R := R) σ).det • Matrix.permMatrixHom (R := R) σ = 0 := by
  let E := Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1
  let O := Finset.univ.filter fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = -1
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun σ : Equiv.Perm (Fin k) ↦ Equiv.Perm.sign σ = 1)]
  have hneg : Finset.univ.filter (fun σ : Equiv.Perm (Fin k) ↦ ¬Equiv.Perm.sign σ = 1) = O := by
    ext σ; simp only [O, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hneg]
  have h1 : ∑ σ ∈ E, (Matrix.permMatrixHom (R := R) σ).det • Matrix.permMatrixHom (R := R) σ =
      ∑ σ ∈ E, Matrix.permMatrixHom (R := R) σ :=
    Finset.sum_congr rfl fun σ hσ ↦ by rw [det_permMatrixHom, (Finset.mem_filter.mp hσ).2]; simp
  have h2 : ∑ σ ∈ O, (Matrix.permMatrixHom (R := R) σ).det • Matrix.permMatrixHom (R := R) σ =
      -∑ σ ∈ O, Matrix.permMatrixHom (R := R) σ := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun σ hσ ↦ by
      rw [det_permMatrixHom, (Finset.mem_filter.mp hσ).2]; simp
  change (∑ σ ∈ E, _) + (∑ σ ∈ O, _) = 0
  rw [h1, h2, sum_permMatrixHom_even hk, sum_permMatrixHom_odd hk, add_neg_cancel]

/-- For `k ≥ 1`, the sum of all `k × k` permutation matrices equals `(k - 1)! • U` over any
commutative ring `R`. -/
theorem sum_permMatrixHom {k : ℕ} (hk : 1 ≤ k) :
    ∑ σ : Equiv.Perm (Fin k), Matrix.permMatrixHom (R := R) σ =
      ((k - 1).factorial : R) • allOnesMatrix R k := by
  ext i j
  rw [sum_permMatrixHom_apply, card_perm_apply_eq hk i j]
  simp [allOnesMatrix_apply]

end PermMatrixSums

/-! ### Characteristic polynomial expansion and sums over permutations -/

section CharpolyPermSums

/-- If `f : I → I` is a fixed-point-free involution on a finite index type `I` and
`a i = -a (f i)` for all `i`, then `∑ i, a i = 0` in any additive commutative group `M` (including
characteristic `2`). -/
theorem sum_eq_zero_of_involution_neg {I M : Type*} [Fintype I] [AddCommGroup M]
    (a : I → M) (f : I → I) (hf_inv : ∀ i, f (f i) = i) (hf_ne : ∀ i, f i ≠ i)
    (ha : ∀ i, a i = -a (f i)) :
    ∑ i : I, a i = 0 := by
  classical
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  let s₁ : Finset I := Finset.univ.filter fun i ↦ e i < e (f i)
  let s₂ : Finset I := Finset.univ.filter fun i ↦ e (f i) < e i
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
    lt_asymm (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  have hunion : s₁ ∪ s₂ = Finset.univ := by
    ext i
    simp only [s₁, s₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_or_gt_of_ne fun h ↦ hf_ne i (e.injective h.symm)
  have hbij : ∑ i ∈ s₁, a (f i) = ∑ j ∈ s₂, a j :=
    Finset.sum_bij (fun i _ ↦ f i)
      (fun i hi ↦ by
        simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [hf_inv])
      (fun _ _ _ _ h ↦ by have := congrArg f h; rwa [hf_inv, hf_inv] at this)
      (fun j hj ↦ ⟨f j, by
        simp only [s₁, s₂, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [hf_inv],
        hf_inv j⟩)
      (fun _ _ ↦ rfl)
  rw [← hunion, Finset.sum_union hdisj, ← hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [ha i, neg_add_cancel]

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial of a `k × k` matrix `A` expands in terms of its principal minor
sums `A.principalMinorSum r`. -/
theorem charpoly_eq_sum_principalMinorSum {k : ℕ} (A : Matrix (Fin k) (Fin k) R) :
    A.charpoly =
      ∑ r ∈ Finset.range (k + 1),
        Polynomial.C ((-1 : R) ^ r * A.principalMinorSum r) * Polynomial.X ^ (k - r) := by
  nontriviality R
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n ≤ k
  · rw [Finset.sum_eq_single (k - n)]
    · have hsub : k - (k - n) = n := by omega
      have hcard : Fintype.card (Fin k) = k := Fintype.card_fin k
      have hcoeff := A.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum (k := k - n)
        (by rw [hcard]; omega)
      rw [hcard, hsub] at hcoeff
      simp [hsub, hcoeff]
    · intro r hr hne; rw [Finset.mem_range] at hr; exact ite_eq_right_iff.mpr (by omega)
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  · have hdeg : A.charpoly.natDegree < n := by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg]
    exact (Finset.sum_eq_zero fun r hr ↦ by
      rw [Finset.mem_range] at hr; exact ite_eq_right_iff.mpr (by omega)).symm

/-- For `k ≥ 1`, the sum of traces `(P_π * A).principalMinorSum 1` over all `π : Equiv.Perm (Fin k)`
equals `(k - 1)! * ∑ i, ∑ j, A i j`. -/
theorem sum_principalMinorSum_one_permMatrix_mul {k : ℕ} (hk : 1 ≤ k)
    (A : Matrix (Fin k) (Fin k) R) :
    ∑ π : Equiv.Perm (Fin k), (Matrix.permMatrixHom (R := R) π * A).principalMinorSum 1 =
      ((k - 1).factorial : R) * ∑ i : Fin k, ∑ j : Fin k, A i j := by
  simp_rw [Matrix.principalMinorSum_one]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, sum_permMatrixHom hk, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, allOnesMatrix_apply, one_mul]
  exact Finset.sum_comm

/-- For `r ≥ 2`, the sum of order-`r` principal minor sums `(P_π * A).principalMinorSum r` over all
`π : Equiv.Perm (Fin k)` vanishes over any commutative ring `R`. -/
theorem sum_principalMinorSum_permMatrix_mul_eq_zero {k r : ℕ} (hr : 2 ≤ r)
    (A : Matrix (Fin k) (Fin k) R) :
    ∑ π : Equiv.Perm (Fin k), (Matrix.permMatrixHom (R := R) π * A).principalMinorSum r = 0 := by
  let S := {J : Finset (Fin k) // J.card = r}
  have hsum :
      ∑ π : Equiv.Perm (Fin k), (Matrix.permMatrixHom (R := R) π * A).principalMinorSum r =
        ∑ x : Equiv.Perm (Fin k) × S,
          (Matrix.permMatrixHom (R := R) x.1 * A).principalMinor x.2.1 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    rw [Matrix.principalMinorSum_def]
    exact Finset.sum_subtype (p := fun J : Finset (Fin k) ↦ J.card = r)
      (Finset.univ.powersetCard r) (fun _ ↦ by simp [Finset.mem_powersetCard]) _
  rw [hsum]
  let j₁ : S → Fin k := fun J ↦ J.1.min' (Finset.card_pos.mp (by omega))
  have hj₁ : ∀ J, j₁ J ∈ J.1 := fun J ↦ Finset.min'_mem J.1 _
  let j₂ : S → Fin k := fun J ↦ (J.1.erase (j₁ J)).min'
    (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (hj₁ J), J.2]; omega))
  have hj₂ : ∀ J, j₂ J ∈ J.1 := fun J ↦ (Finset.mem_erase.mp (Finset.min'_mem _ _)).2
  have hj₂_ne : ∀ J, j₂ J ≠ j₁ J := fun J ↦ (Finset.mem_erase.mp (Finset.min'_mem _ _)).1
  refine sum_eq_zero_of_involution_neg
    (fun x : Equiv.Perm (Fin k) × S ↦
      (Matrix.permMatrixHom (R := R) x.1 * A).principalMinor x.2.1)
    (fun x ↦ (Equiv.swap (j₁ x.2) (j₂ x.2) * x.1, x.2)) ?_ ?_ ?_
  · rintro ⟨π, J⟩; ext1
    · dsimp only; rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    · rfl
  · rintro ⟨π, J⟩ h
    have hsw : Equiv.swap (j₁ J) (j₂ J) = 1 :=
      mul_right_cancel ((congrArg Prod.fst h).trans (one_mul π).symm)
    have heq := congrArg (fun σ : Equiv.Perm (Fin k) ↦ σ (j₁ J)) hsw
    simp only [Equiv.swap_apply_left, Equiv.Perm.coe_one, id_eq] at heq
    exact hj₂_ne J heq
  · rintro ⟨π, J⟩
    set B : Matrix (Fin k) (Fin k) R := Matrix.permMatrixHom (R := R) π * A
    have hmul : Matrix.permMatrixHom (R := R) (Equiv.swap (j₁ J) (j₂ J) * π) * A =
        B.submatrix (Equiv.swap (j₁ J) (j₂ J)) id := by
      rw [map_mul, Matrix.mul_assoc, permMatrixHom_mul_eq_submatrix, Equiv.symm_swap]
    rw [hmul, Matrix.principalMinor_def, Matrix.principalMinor_def]
    let σ : Equiv.Perm J.1 := Equiv.swap ⟨j₁ J, hj₁ J⟩ ⟨j₂ J, hj₂ J⟩
    let val : J.1 → Fin k := Subtype.val
    have hsub : (B.submatrix (Equiv.swap (j₁ J) (j₂ J)) id).submatrix val val =
        (B.submatrix val val).submatrix σ id := by
      ext u v; simp only [Matrix.submatrix_apply, id_eq, val]; congr 1
      by_cases h1 : u.1 = j₁ J
      · have hu : u = ⟨j₁ J, hj₁ J⟩ := Subtype.ext h1
        rw [h1, hu, Equiv.swap_apply_left]; simp [σ]
      · by_cases h2 : u.1 = j₂ J
        · have hu : u = ⟨j₂ J, hj₂ J⟩ := Subtype.ext h2
          rw [h2, hu, Equiv.swap_apply_right]; simp [σ]
        · have hu1 : u ≠ ⟨j₁ J, hj₁ J⟩ := fun h ↦ h1 (congrArg Subtype.val h)
          have hu2 : u ≠ ⟨j₂ J, hj₂ J⟩ := fun h ↦ h2 (congrArg Subtype.val h)
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
          simp [σ, Equiv.swap_apply_of_ne_of_ne hu1 hu2]
    have hne_sub : (⟨j₁ J, hj₁ J⟩ : J.1) ≠ ⟨j₂ J, hj₂ J⟩ := fun h ↦
      (hj₂_ne J) (congrArg Subtype.val h).symm
    change (B.submatrix val val).det =
      -((B.submatrix (Equiv.swap (j₁ J) (j₂ J)) id).submatrix val val).det
    rw [hsub, Matrix.det_permute, Equiv.Perm.sign_swap hne_sub]; simp

/-- For `k ≥ 1`, the sum of characteristic polynomials `(P_π * A).charpoly` over all
`π : Equiv.Perm (Fin k)` equals `k! x^k - (k - 1)! (∑_{i, j} A_{ij}) x^{k - 1}`. -/
theorem sum_charpoly_permMatrix_mul {k : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin k) (Fin k) R) :
    ∑ π : Equiv.Perm (Fin k), (Matrix.permMatrixHom (R := R) π * A).charpoly =
      Polynomial.C (k.factorial : R) * Polynomial.X ^ k -
        Polynomial.C (((k - 1).factorial : R) * ∑ i : Fin k, ∑ j : Fin k, A i j) *
          Polynomial.X ^ (k - 1) := by
  simp_rw [charpoly_eq_sum_principalMinorSum]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show m + 1 + 1 = m + 2 from by omega, Finset.sum_range_succ', Finset.sum_range_succ']
  have htail : ∑ r ∈ Finset.range m,
      Polynomial.C ((-1 : R) ^ (r + 1 + 1) * ∑ π : Equiv.Perm (Fin (m + 1)),
        (Matrix.permMatrixHom (R := R) π * A).principalMinorSum (r + 1 + 1)) *
        Polynomial.X ^ (m + 1 - (r + 1 + 1)) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      rw [sum_principalMinorSum_permMatrix_mul_eq_zero (by omega)]; simp
  rw [htail, zero_add]
  have h0 : ∑ π : Equiv.Perm (Fin (m + 1)),
      (Matrix.permMatrixHom (R := R) π * A).principalMinorSum 0 = ((m + 1).factorial : R) := by
    simp [Fintype.card_perm]
  have h1 : ∑ π : Equiv.Perm (Fin (m + 1)),
      (Matrix.permMatrixHom (R := R) π * A).principalMinorSum 1 =
        (m.factorial : R) * ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j := by
    simpa using sum_principalMinorSum_one_permMatrix_mul (by omega : 1 ≤ m + 1) A
  simp only [zero_add, pow_zero, one_mul, Nat.sub_zero, pow_one, Nat.add_sub_cancel, map_neg,
    neg_mul]
  rw [h0, h1]
  ring

/-- For `k ≥ 1`, the sum of characteristic polynomials of all `k × k` permutation matrices equals
`k! (x^k - x^{k - 1})`. -/
theorem sum_charpoly_permMatrix {k : ℕ} (hk : 1 ≤ k) :
    ∑ π : Equiv.Perm (Fin k), (Matrix.permMatrixHom (R := R) π).charpoly =
      Polynomial.C (k.factorial : R) * (Polynomial.X ^ k - Polynomial.X ^ (k - 1)) := by
  have h := sum_charpoly_permMatrix_mul (R := R) hk (1 : Matrix (Fin k) (Fin k) R)
  simp only [Matrix.mul_one] at h
  have hsum_one : ∑ i : Fin k, ∑ j : Fin k, (1 : Matrix (Fin k) (Fin k) R) i j = (k : R) := by
    simp [Matrix.one_apply]
  rw [h, hsum_one, ← Nat.cast_mul, mul_comm (k - 1).factorial k,
    Nat.mul_factorial_pred (by omega), mul_sub]

/-- Counterexample refuting the unperturbed permutation-charpoly sum identity `∑ P_π.charpoly = ...`
for `k = 1` and `A = 0` over `ℚ`: the two sides evaluate to `X - 1` and `X`. -/
theorem errata_cor_c1dd_counterexample :
    ∑ π : Equiv.Perm (Fin 1), (Matrix.permMatrixHom (R := ℚ) π).charpoly ≠
      Polynomial.C ((1 : ℕ).factorial : ℚ) * Polynomial.X ^ 1 -
        Polynomial.C (((1 - 1).factorial : ℚ) *
          ∑ i : Fin 1, ∑ j : Fin 1, (0 : Matrix (Fin 1) (Fin 1) ℚ) i j) *
          Polynomial.X ^ (1 - 1) := by
  rw [sum_charpoly_permMatrix (R := ℚ) (k := 1) le_rfl]
  intro heq
  have heval := congrArg (Polynomial.eval (0 : ℚ)) heq
  simp at heval

end CharpolyPermSums

/-! ### Characteristic-2 `3 × 3` symmetric trace theorem (Lemma `\ref{33}`) -/

section CharTwoThreeByThree

variable {F : Type*} [Field F]

private theorem eq_of_sub_eq_two_mul [CharP F 2] {u v w : F} (h : u - v = 2 * w) : u = v := by
  rw [CharTwo.two_eq_zero (R := F), zero_mul, sub_eq_zero] at h
  exact h

private theorem det_one_add_fin_three_eq_zero_iff_char_two [CharP F 2]
    (B : Matrix (Fin 3) (Fin 3) F) :
    (1 + B).det = 0 ↔
      1 + B.det + B.trace =
        (B 0 0 * B 1 1 + B 0 0 * B 2 2 + B 1 1 * B 2 2) +
          (B 0 1 * B 1 0 + B 0 2 * B 2 0 + B 1 2 * B 2 1) := by
  have hdet : (1 + B).det =
      1 + B.det + B.trace +
        (B 0 0 * B 1 1 + B 0 0 * B 2 2 + B 1 1 * B 2 2) +
        (B 0 1 * B 1 0 + B 0 2 * B 2 0 + B 1 2 * B 2 1) :=
    eq_of_sub_eq_two_mul (w := -(B 0 1 * B 1 0) - B 0 2 * B 2 0 - B 1 2 * B 2 1) (by
      simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag, Fin.sum_univ_three,
        Matrix.add_apply, Matrix.one_apply]
      norm_num; ring)
  rw [hdet, add_assoc, CharTwo.add_eq_zero]

private theorem det_permMatrixHom_mul_char_two [CharP F 2] {k : ℕ}
    (π : Equiv.Perm (Fin k)) (M : Matrix (Fin k) (Fin k) F) :
    (Matrix.permMatrixHom (R := F) π * M).det = M.det := by
  rw [Matrix.det_mul, det_permMatrixHom]
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
  · simp [h]
  · simp [h, CharTwo.neg_one_eq_one]

/-- If `M` is a `3 × 3` symmetric matrix over a field `F` of characteristic `2` such that `-1` is an
eigenvalue of `P M` for every permutation matrix `P`, then `M.trace = 1`. -/
theorem trace_eq_one_of_symm_char_two [CharP F 2] {M : Matrix (Fin 3) (Fin 3) F}
    (hM : M.IsSymm)
    (heig : ∀ π : Equiv.Perm (Fin 3),
      Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) π * M).toLin' (-1)) :
    M.trace = 1 := by
  set a := M 0 0 with ha
  set b := M 1 1 with hb
  set c := M 2 2 with hc
  set x := M 0 1 with hx
  set y := M 0 2 with hy
  set z := M 1 2 with hz
  set d := M.det
  set t := M.trace
  have h10 : M 1 0 = x := hM.apply 0 1
  have h20 : M 2 0 = y := hM.apply 0 2
  have h21 : M 2 1 = z := hM.apply 1 2
  have ht : t = a + b + c := by simp [t, ha, hb, hc, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  have hd : d = a * b * c + c * x ^ 2 + b * y ^ 2 + a * z ^ 2 :=
    eq_of_sub_eq_two_mul (w := x * y * z - a * z ^ 2 - b * y ^ 2 - c * x ^ 2) (by
      simp only [d, Matrix.det_fin_three, h10, h20, h21, ← ha, ← hb, ← hc, ← hx, ← hy, ← hz]; ring)
  have hB : ∀ π : Equiv.Perm (Fin 3),
      1 + d + (M (π.symm 0) 0 + M (π.symm 1) 1 + M (π.symm 2) 2) =
        (M (π.symm 0) 0 * M (π.symm 1) 1 + M (π.symm 0) 0 * M (π.symm 2) 2 +
          M (π.symm 1) 1 * M (π.symm 2) 2) +
        (M (π.symm 0) 1 * M (π.symm 1) 0 + M (π.symm 0) 2 * M (π.symm 2) 0 +
          M (π.symm 1) 2 * M (π.symm 2) 1) := fun π ↦ by
    have h1 := (det_one_add_fin_three_eq_zero_iff_char_two _).mp
      ((hasEigenvalue_neg_one_iff_det_one_add_eq_zero _).mp (heig π))
    rw [det_permMatrixHom_mul_char_two] at h1
    simpa only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, permMatrixHom_mul_eq_submatrix,
      Matrix.submatrix_apply, id_eq] using h1
  have eq1 : 1 + d + c = a * b + x ^ 2 := by
    have h := hB (Equiv.swap 0 1)
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
      h10, h20, h21, ← ha, ← hb, ← hc, ← hx, ← hy, ← hz] at h
    exact eq_of_sub_eq_two_mul (w := x * c + y * z - x) (by linear_combination h)
  have eq2 : 1 + d + b = a * c + y ^ 2 := by
    have h := hB (Equiv.swap 0 2)
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
      h10, h20, h21, ← ha, ← hb, ← hc, ← hx, ← hy, ← hz] at h
    exact eq_of_sub_eq_two_mul (w := b * y + x * z - y) (by linear_combination h)
  have eq3 : 1 + d + a = b * c + z ^ 2 := by
    have h := hB (Equiv.swap 1 2)
    simp only [Equiv.symm_swap, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
      h10, h20, h21, ← ha, ← hb, ← hc, ← hx, ← hy, ← hz] at h
    exact eq_of_sub_eq_two_mul (w := a * z + x * y - z) (by linear_combination h)
  have eq4 : 1 + d + (x + y + z) = a * z + c * x + b * y + x * y + x * z + y * z := by
    let π₄ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    have h := hB π₄
    simp only [show π₄.symm 0 = 2 by decide, show π₄.symm 1 = 0 by decide,
      show π₄.symm 2 = 1 by decide, h10, h20, h21, ← ha, ← hb, ← hc, ← hx, ← hy, ← hz] at h
    linear_combination h
  have hfac : (t + 1) * (t + d) = 0 := by
    rw [ht]
    exact eq_of_sub_eq_two_mul (w := a * b + a * c + b * c + a * b * c + d)
      (by linear_combination c * eq1 + b * eq2 + a * eq3 - hd)
  rcases mul_eq_zero.mp hfac with ht1 | htd
  · exact CharTwo.add_eq_zero.mp ht1
  · have htd' : t = d := CharTwo.add_eq_zero.mp htd
    have hd_abc : d = a + b + c := htd'.symm.trans ht
    have hx2 : x ^ 2 = (1 + a) * (1 + b) :=
      eq_of_sub_eq_two_mul (w := c - a * b) (by linear_combination -eq1 + hd_abc)
    have hz2 : z ^ 2 = (1 + b) * (1 + c) :=
      eq_of_sub_eq_two_mul (w := a - b * c) (by linear_combination -eq3 + hd_abc)
    have hy2 : y ^ 2 = (1 + a) * (1 + c) :=
      eq_of_sub_eq_two_mul (w := b - a * c) (by linear_combination -eq2 + hd_abc)
    have hxy : x ^ 2 * y ^ 2 = z ^ 2 + z ^ 2 * a ^ 2 := by
      rw [hx2, hy2]
      exact eq_of_sub_eq_two_mul (w := a * z ^ 2) (by linear_combination -(1 + a) ^ 2 * hz2)
    have hxz : x ^ 2 * z ^ 2 = y ^ 2 + y ^ 2 * b ^ 2 := by
      rw [hx2, hz2]
      exact eq_of_sub_eq_two_mul (w := b * y ^ 2) (by linear_combination -(1 + b) ^ 2 * hy2)
    have hyz : y ^ 2 * z ^ 2 = x ^ 2 + x ^ 2 * c ^ 2 := by
      rw [hy2, hz2]
      exact eq_of_sub_eq_two_mul (w := c * x ^ 2) (by linear_combination -(1 + c) ^ 2 * hx2)
    have hsq := congrArg (· ^ 2) eq4
    simp only [CharTwo.add_sq, one_pow, mul_pow] at hsq
    have hdsq : d ^ 2 = 1 ^ 2 :=
      eq_of_sub_eq_two_mul (w := a ^ 2 * z ^ 2 + b ^ 2 * y ^ 2 + c ^ 2 * x ^ 2 - 1)
        (by linear_combination hsq + hxy + hxz + hyz)
    rw [htd', CharTwo.sq_inj.mp hdsq]

end CharTwoThreeByThree

/-! ### Condition `\Pi_k` consequences (Corollaries `\ref{c3dd}` and `\ref{c4dd}`) -/

section FieldPiResults

variable {F : Type*} [Field F]

/-- If `M` is a `k × k` matrix over a field `F` such that `-1` is an eigenvalue of `P M` for every
permutation matrix `P`, then `(k - 1)! * (k + ∑_{i, j} M_{ij}) = 0`. -/
theorem factorial_pred_mul_add_sum_eq_zero {k : ℕ} {M : Matrix (Fin k) (Fin k) F}
    (heig : ∀ π : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) π * M).toLin' (-1)) :
    ((k - 1).factorial : F) * ((k : F) + ∑ i : Fin k, ∑ j : Fin k, M i j) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hdet := (hasEigenvalue_neg_one_iff_det_one_add_eq_zero _).mp (heig 1)
    rw [Matrix.det_isEmpty] at hdet
    exact absurd hdet one_ne_zero
  · have heval :
        (∑ π : Equiv.Perm (Fin k),
          (Matrix.permMatrixHom (R := F) π * M).charpoly).eval (-1) = 0 := by
      change Polynomial.evalRingHom (-1) _ = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun π _ ↦
        (hasEigenvalue_neg_one_iff_charpoly_isRoot _).mp (heig π)
    rw [sum_charpoly_permMatrix_mul hk M] at heval
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] at heval
    have hpow : (-1 : F) ^ k = -((-1 : F) ^ (k - 1)) := by
      conv_lhs => rw [show k = (k - 1) + 1 from (Nat.sub_add_cancel hk).symm]
      rw [pow_succ]; ring
    have hfac : (k.factorial : F) = (k : F) * ((k - 1).factorial : F) := by
      rw [← Nat.cast_mul, Nat.mul_factorial_pred (by omega)]
    rw [hpow, hfac] at heval
    have hfactor :
        -(((-1 : F) ^ (k - 1)) *
          (((k - 1).factorial : F) * ((k : F) + ∑ i : Fin k, ∑ j : Fin k, M i j))) = 0 := by
      linear_combination heval
    rw [neg_eq_zero, mul_eq_zero] at hfactor
    exact hfactor.resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

/-- Strong non-symmetric entry-sum theorem: if `ringChar F = 0` or `k ≤ ringChar F`, then any
`k × k` matrix `M` over `F` (not necessarily symmetric) such that `-1` is an eigenvalue of `P M`
for every permutation matrix `P` has entry sum `-k`. -/
theorem sum_entries_eq_neg_of_char_zero_or_le_char {k : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F) {M : Matrix (Fin k) (Fin k) F}
    (heig : ∀ π : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) π * M).toLin' (-1)) :
    ∑ i : Fin k, ∑ j : Fin k, M i j = -(k : F) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hmul := factorial_pred_mul_add_sum_eq_zero heig
    have hfac_ne : ((k - 1).factorial : F) ≠ 0 := by
      rcases hchar with h0 | hle
      · have : CharZero F := (CharP.ringChar_zero_iff_CharZero F).mp h0
        exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
      · intro hzero
        have hdvd : ringChar F ∣ (k - 1).factorial := ringChar.dvd hzero
        have hp_ne : ringChar F ≠ 0 := by omega
        have hp : (ringChar F).Prime := CharP.char_prime_of_ne_zero (R := F) hp_ne
        have hle' : ringChar F ≤ k - 1 := hp.dvd_factorial.mp hdvd
        omega
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hmul).resolve_left hfac_ne)

end FieldPiResults

section PiConditionStatements

variable (F : Type*) [Field F]

/-- Every field of characteristic `2` satisfies condition `\Pi_3`. -/
theorem piCondition_three_of_char_two [CharP F 2] : PiCondition F 3 := by
  rw [piCondition_def]
  intro M hM heig
  have htr := trace_eq_one_of_symm_char_two hM heig
  have hsum : ∑ i : Fin 3, ∑ j : Fin 3, M i j = M.trace :=
    eq_of_sub_eq_two_mul (w := M 0 1 + M 0 2 + M 1 2) (by
      have h10 : M 1 0 = M 0 1 := hM.apply 0 1
      have h20 : M 2 0 = M 0 2 := hM.apply 0 2
      have h21 : M 2 1 = M 1 2 := hM.apply 1 2
      simp only [Fin.sum_univ_three, Matrix.trace, Matrix.diag, h10, h20, h21]; ring)
  rw [hsum, htr, CharTwo.neg_eq]
  exact (eq_of_sub_eq_two_mul (u := (3 : F)) (v := 1) (w := 1) (by norm_num)).symm

/-- If `ringChar F = 0` or `k ≤ ringChar F`, then `F` satisfies condition `\Pi_k`. -/
theorem piCondition_of_char_zero_or_le_char {k : ℕ} (hchar : ringChar F = 0 ∨ k ≤ ringChar F) :
    PiCondition F k := by
  rw [piCondition_def]
  exact fun _ _ heig ↦ sum_entries_eq_neg_of_char_zero_or_le_char hchar heig

/-- Every field satisfies condition `\Pi_1`. -/
theorem piCondition_one : PiCondition F 1 := by
  refine piCondition_of_char_zero_or_le_char F ?_
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact Or.inr (le_trans (by decide : 1 ≤ 2) hp.two_le)
  · exact Or.inl h0

/-- Every field satisfies condition `\Pi_2`. -/
theorem piCondition_two : PiCondition F 2 := by
  refine piCondition_of_char_zero_or_le_char F ?_
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · exact Or.inr hp.two_le
  · exact Or.inl h0

/-- Every field satisfies condition `\Pi_3`. -/
theorem piCondition_three : PiCondition F 3 := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · by_cases h2 : ringChar F = 2
    · have : CharP F 2 := ringChar.of_eq h2
      exact piCondition_three_of_char_two F
    · have hp2 : 2 ≤ ringChar F := hp.two_le
      exact piCondition_of_char_zero_or_le_char F (Or.inr (by omega))
  · exact piCondition_of_char_zero_or_le_char F (Or.inl h0)

end PiConditionStatements

/-! ### Section 4 observation: matrices with constant row or column sum `-1` -/

section RowColSumObservation

variable {F : Type*} [Field F]

private theorem det_eq_zero_of_mulVec_allOnes_eq_zero {k : ℕ} (hk : 1 ≤ k)
    {B : Matrix (Fin k) (Fin k) F} (hB : B *ᵥ allOnes F (Fin k) = 0) :
    B.det = 0 := by
  by_contra hdet
  have hu : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hall : allOnes F (Fin k) = 0 :=
    (Matrix.mulVec_injective_iff_isUnit.mpr hu) (hB.trans (Matrix.mulVec_zero B).symm)
  have h0 := congrFun hall ⟨0, hk⟩
  rw [allOnes_apply, Pi.zero_apply] at h0
  exact one_ne_zero h0

/-- If `k ≥ 1` and a `k × k` matrix `M` over a field `F` has either every row sum equal to `-1` or
every column sum equal to `-1`, then `-1` is an eigenvalue of `P M` for every `k × k` permutation
matrix `P`. -/
theorem hasEigenvalue_neg_one_permMatrix_mul_of_rowSum_or_colSum_neg_one {k : ℕ} (hk : 1 ≤ k)
    {M : Matrix (Fin k) (Fin k) F}
    (h : (∀ i : Fin k, ∑ j : Fin k, M i j = -1) ∨ (∀ j : Fin k, ∑ i : Fin k, M i j = -1)) :
    ∀ π : Equiv.Perm (Fin k),
      Module.End.HasEigenvalue (Matrix.permMatrixHom (R := F) π * M).toLin' (-1) := by
  intro π
  rw [hasEigenvalue_neg_one_iff_det_one_add_eq_zero]
  rcases h with hrow | hcol
  · refine det_eq_zero_of_mulVec_allOnes_eq_zero hk ?_
    have hMe : M *ᵥ allOnes F (Fin k) = -allOnes F (Fin k) := by
      ext i; simp [Matrix.mulVec, dotProduct, allOnes_apply, hrow i]
    rw [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hMe, Matrix.mulVec_neg,
      permMatrixHom_mulVec_allOnes, add_neg_cancel]
  · rw [← Matrix.det_transpose]
    refine det_eq_zero_of_mulVec_allOnes_eq_zero hk ?_
    have hMTe : Mᵀ *ᵥ allOnes F (Fin k) = -allOnes F (Fin k) := by
      ext j; simp [Matrix.mulVec, dotProduct, allOnes_apply, hcol j]
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, transpose_permMatrixHom,
      Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      permMatrixHom_mulVec_allOnes, hMTe, add_neg_cancel]

end RowColSumObservation

end Papers.arxiv_2408_05509
