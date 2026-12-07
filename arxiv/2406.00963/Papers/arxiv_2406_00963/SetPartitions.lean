module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Skandera, Daniel Soskin, "Permanental
   Inequalities for Totally Positive Matrices", arXiv:2406.00963,
   https://arxiv.org/abs/2406.00963v1, DOI: https://doi.org/10.37236/13098. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Permanent.TotallyNonneg
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.LinearAlgebra.Span.Defs
public import Papers.arxiv_2406_00963.BruhatOrder

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Set-Partition Permanent Inequalities, Open Problems, and Complete `n = 3` Analysis

Formalizes Section 4 ("Future directions") of `arXiv:2406.00963`
(`arXiv:2406.00963v1`): Problem 4.1 and non-determination by
index-set cardinalities, Conjecture 4.2 bridged to
`Matrix.ParityBlockPermanentConjecture` with unconditional proofs for `n = 0, 1, 2`, set-partition
permanent differences in the `ℕ`-span of permutation monomials,
factorial-normalized permanent products (`\label{eq:nottnn}` and Proposition 3.2 upper bound),
Problem 4.3, Problem 4.4, and the complete
`n = 3` analysis (`\label{eq:121233}`–`\label{eq:131322}`).

## Main declarations

* Problem 4.1 & Conjecture 4.2: `permProdDiffPoly`, `parityBlockPermDiffPoly`,
  `isTotallyNonnegPoly_parityBlockPermDiffPoly_iff`,
  `forall_isTotallyNonnegPoly_parityBlockPermDiffPoly_iff`,
  `isTotallyNonnegPoly_parityBlockPermDiffPoly_zero`,
  `isTotallyNonnegPoly_parityBlockPermDiffPoly_one`,
  `isTotallyNonnegPoly_parityBlockPermDiffPoly_two`,
  `isTotallyNonnegPoly_parityBlockPermDiffPoly_of_conjecture`,
  `exists_same_cardinalities_tnn_and_not_tnn`
* Set-partition permanent products & `ℕ`-span: `principalPermProdPoly`,
  `isTotallyNonnegPoly_of_mem_span_nat_diagPermMonomial`,
  `permanent_sub_principalPermProdPoly_mem_span_nat`,
  `principalPermProdPoly_sub_diag_mem_span_nat`,
  `isTotallyNonnegPoly_permanent_sub_principalPermProdPoly`,
  `isTotallyNonnegPoly_principalPermProdPoly_sub_diag`, `normalizedPrincipalPermProdPoly`,
  `isTotallyNonnegPoly_diag_sub_normalizedPrincipalPermProdPoly`, `normalizedPermDiffPoly`
* Ordered set partitions, Problem 4.3 & Problem 4.4: `orderedSetPartitions`,
  `card_orderedSetPartitions`, `barrettJohnsonPermDiffPoly`,
  `isTotallyNonnegPoly_barrettJohnsonPermDiffPoly_singleton_left`,
  `isTotallyNonnegPoly_barrettJohnsonPermDiffPoly_ones_right`, `avgMinusPermPoly`
* Complete `n = 3` analysis: `diff121233`, `diff232311`, `diff131322`,
  `three_mul_perm12_sub_permanent_eq_minors`, `three_mul_perm23_sub_permanent_eq_minors`,
  `isTotallyNonnegPoly_diff121233`, `isTotallyNonnegPoly_diff232311`,
  `counterexampleMatrix131322`, `isTotallyNonneg_counterexampleMatrix131322`,
  `evalMatrix_counterexampleMatrix131322_diff131322`, `not_isTotallyNonnegPoly_diff131322`,
  `exists_not_isTotallyNonnegPoly_normalizedPermDiffPoly`,
  `two_mul_sum_diffs_eq_avgMinusPermPoly`, `avgMinusPermPoly_three_two_one_eq`,
  `avgMinusPermPoly_three_two_one_eq_diagPermMonomial_sub`,
  `isTotallyNonnegPoly_avgMinusPermPoly_three_two_one`, `isTotallyNonnegPoly_two_mul_sum_diffs`

## Source correspondence

* `main.tex` (`arXiv:2406.00963v1`, Section 4, lines 2008–2145):
  - `\label{eq:perprodminusperprod}` (Problem 4.1, lines 2010–2017 & line 2072) ->
    `permProdDiffPoly`, `exists_same_cardinalities_tnn_and_not_tnn`
  - `\label{eq:sihong}` (Conjecture 4.2, lines 2020–2052) -> `parityBlockPermDiffPoly`,
    `isTotallyNonnegPoly_parityBlockPermDiffPoly_iff`,
    `forall_isTotallyNonnegPoly_parityBlockPermDiffPoly_iff`,
    `isTotallyNonnegPoly_parityBlockPermDiffPoly_zero`,
    `isTotallyNonnegPoly_parityBlockPermDiffPoly_one`,
    `isTotallyNonnegPoly_parityBlockPermDiffPoly_two`,
    `isTotallyNonnegPoly_parityBlockPermDiffPoly_of_conjecture`
  - `\label{eq:permprodgen}` & lines 2064–2071, 2088–2097 -> `principalPermProdPoly`,
    `permanent_sub_principalPermProdPoly_mem_span_nat`,
    `principalPermProdPoly_sub_diag_mem_span_nat`,
    `isTotallyNonnegPoly_permanent_sub_principalPermProdPoly`,
    `isTotallyNonnegPoly_principalPermProdPoly_sub_diag`, `normalizedPrincipalPermProdPoly`,
    `isTotallyNonnegPoly_diag_sub_normalizedPrincipalPermProdPoly`, `normalizedPermDiffPoly`
  - `\label{eq:bjperm}` (Problem 4.3) & `\label{p:avgminusperm}` (Problem 4.4) ->
    `orderedSetPartitions`, `card_orderedSetPartitions`, `barrettJohnsonPermDiffPoly`,
    `avgMinusPermPoly`
  - `\label{eq:121233}`, `\label{eq:131322}` & lines 2114–2145 ->
    `diff121233`, `diff232311`, `diff131322`, `counterexampleMatrix131322`,
    `two_mul_sum_diffs_eq_avgMinusPermPoly`, `isTotallyNonnegPoly_avgMinusPermPoly_three_two_one`

## Formalization Notes

* In Problem 4.3 (`\label{eq:bjperm}`, `main.tex` line 2082, `arXiv:2406.00963v1`), the second
  multinomial denominator writes `\tbinom{n}{\mu_1, \dots, \mu_r}` instead of
  `\tbinom{n}{\mu_1, \dots, \mu_q}` for `\mu = (\mu_1, \dots, \mu_q)`; formalized in
  `barrettJohnsonPermDiffPoly` with `q`.
* In `main.tex` line 2118 (`arXiv:2406.00963v1`), the expression
  `$3\mathrm{per}(x_{12,12})x_{3,3} - \mathrm{per}(x)$` is described as "a sum of matrix minors";
  since it is homogeneous of degree `3` and `\det(x)` is the unique `3 × 3` minor, it is more
  precisely a sum of four products of `1 × 1` and `2 × 2` minors
  (`three_mul_perm12_sub_permanent_eq_minors`).
-/

public section

namespace Papers.arxiv_2406_00963

open scoped Matrix BigOperators

/-! ### 1. Differences of products of generalized submatrix permanents and parity blocks -/

/-- Difference of products of generalized submatrix permanents
`∏ b, per(x_{J_b, J'_b}) - ∏ a, per(x_{I_a, I'_a})` in `ℤ[x]`. -/
noncomputable def permProdDiffPoly {n r q : ℕ} (kJ : Fin q → ℕ)
    (J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n) (kI : Fin r → ℕ)
    (I I' : ∀ a : Fin r, Fin (kI a) →o Fin n) : MvPolynomial (Fin n × Fin n) ℤ :=
  (∏ b : Fin q, ((indeterminateMatrix ℤ n).submatrix (J b) (J' b)).permanent) -
    (∏ a : Fin r, ((indeterminateMatrix ℤ n).submatrix (I a) (I' a)).permanent)
theorem permProdDiffPoly_def {n r q : ℕ} (kJ : Fin q → ℕ)
    (J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n) (kI : Fin r → ℕ)
    (I I' : ∀ a : Fin r, Fin (kI a) →o Fin n) :
    permProdDiffPoly kJ J J' kI I I' =
      (∏ b : Fin q, ((indeterminateMatrix ℤ n).submatrix (J b) (J' b)).permanent) -
        (∏ a : Fin r, ((indeterminateMatrix ℤ n).submatrix (I a) (I' a)).permanent) := by rfl
@[simp, grind =] theorem evalMatrix_permProdDiffPoly {S : Type*} [CommRing S] {n r q : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (kJ : Fin q → ℕ)
    (J J' : ∀ b : Fin q, Fin (kJ b) →o Fin n) (kI : Fin r → ℕ)
    (I I' : ∀ a : Fin r, Fin (kI a) →o Fin n) :
    evalMatrix A (permProdDiffPoly kJ J J' kI I I') =
      (∏ b : Fin q, (A.submatrix (J b) (J' b)).permanent) -
        (∏ a : Fin r, (A.submatrix (I a) (I' a)).permanent) := by simp [permProdDiffPoly]

private lemma submatrix_ofFinset_eq {R : Type*} {m : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (I : Finset (Fin m)) :
    A.submatrix (ofFinset I) (ofFinset I) =
      A.submatrix (I.orderEmbOfFin rfl) (I.orderEmbOfFin rfl) := by ext i j; simp

/-- The parity-block permanent difference
`per(x_{[n],[n]}) per(x_{[n+1,2n],[n+1,2n]}) - per(x_{I,I}) per(x_{J,J})` in `ℤ[x]`, where
`I = Matrix.evenSlotIndices n` and `J = Matrix.oddSlotIndices n`. -/
noncomputable def parityBlockPermDiffPoly (n : ℕ) :
    MvPolynomial (Fin (2 * n) × Fin (2 * n)) ℤ :=
  ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.firstHalfIndices n))
      (ofFinset (Matrix.firstHalfIndices n))).permanent *
    ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.secondHalfIndices n))
      (ofFinset (Matrix.secondHalfIndices n))).permanent -
  ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.evenSlotIndices n))
      (ofFinset (Matrix.evenSlotIndices n))).permanent *
    ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.oddSlotIndices n))
      (ofFinset (Matrix.oddSlotIndices n))).permanent
theorem parityBlockPermDiffPoly_def (n : ℕ) :
    parityBlockPermDiffPoly n =
      ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.firstHalfIndices n))
          (ofFinset (Matrix.firstHalfIndices n))).permanent *
        ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.secondHalfIndices n))
          (ofFinset (Matrix.secondHalfIndices n))).permanent -
      ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.evenSlotIndices n))
          (ofFinset (Matrix.evenSlotIndices n))).permanent *
        ((indeterminateMatrix ℤ (2 * n)).submatrix (ofFinset (Matrix.oddSlotIndices n))
          (ofFinset (Matrix.oddSlotIndices n))).permanent := by rfl
@[simp, grind =] theorem evalMatrix_parityBlockPermDiffPoly {S : Type*} [CommRing S] (n : ℕ)
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) S) :
    evalMatrix A (parityBlockPermDiffPoly n) =
      (A.submatrix (ofFinset (Matrix.firstHalfIndices n))
          (ofFinset (Matrix.firstHalfIndices n))).permanent *
        (A.submatrix (ofFinset (Matrix.secondHalfIndices n))
          (ofFinset (Matrix.secondHalfIndices n))).permanent -
      (A.submatrix (ofFinset (Matrix.evenSlotIndices n))
          (ofFinset (Matrix.evenSlotIndices n))).permanent *
        (A.submatrix (ofFinset (Matrix.oddSlotIndices n))
          (ofFinset (Matrix.oddSlotIndices n))).permanent := by simp [parityBlockPermDiffPoly]

/-- At half-dimension `n`, `parityBlockPermDiffPoly n` is a totally nonnegative polynomial if and
only if `Matrix.ParityBlockPermanentConjectureAt n` holds. -/
theorem isTotallyNonnegPoly_parityBlockPermDiffPoly_iff (n : ℕ) :
    IsTotallyNonnegPoly (parityBlockPermDiffPoly n) ↔
      Matrix.ParityBlockPermanentConjectureAt n := by
  rw [isTotallyNonnegPoly_iff, Matrix.parityBlockPermanentConjectureAt_iff]
  refine forall_congr' fun A ↦ imp_congr_right fun _ ↦ ?_
  simp only [evalMatrix_parityBlockPermDiffPoly, submatrix_ofFinset_eq, sub_nonneg]

/-- `parityBlockPermDiffPoly n` is totally nonnegative for all `n : ℕ` if and only if
`Matrix.ParityBlockPermanentConjecture` holds. -/
theorem forall_isTotallyNonnegPoly_parityBlockPermDiffPoly_iff :
    (∀ n : ℕ, IsTotallyNonnegPoly (parityBlockPermDiffPoly n)) ↔
      Matrix.ParityBlockPermanentConjecture := by
  rw [Matrix.parityBlockPermanentConjecture_def]
  exact forall_congr' isTotallyNonnegPoly_parityBlockPermDiffPoly_iff

/-- Unconditional total nonnegativity of `parityBlockPermDiffPoly 0`. -/
theorem isTotallyNonnegPoly_parityBlockPermDiffPoly_zero :
    IsTotallyNonnegPoly (parityBlockPermDiffPoly 0) :=
  (isTotallyNonnegPoly_parityBlockPermDiffPoly_iff 0).mpr Matrix.parityBlockPermanent_zero

/-- Unconditional total nonnegativity of `parityBlockPermDiffPoly 1`. -/
theorem isTotallyNonnegPoly_parityBlockPermDiffPoly_one :
    IsTotallyNonnegPoly (parityBlockPermDiffPoly 1) :=
  (isTotallyNonnegPoly_parityBlockPermDiffPoly_iff 1).mpr Matrix.parityBlockPermanent_one

/-- Unconditional total nonnegativity of `parityBlockPermDiffPoly 2` (the `4 × 4` case). -/
theorem isTotallyNonnegPoly_parityBlockPermDiffPoly_two :
    IsTotallyNonnegPoly (parityBlockPermDiffPoly 2) :=
  (isTotallyNonnegPoly_parityBlockPermDiffPoly_iff 2).mpr Matrix.parityBlockPermanent_two

/-- Conditional implication: under `Matrix.ParityBlockPermanentConjecture`,
`parityBlockPermDiffPoly n` is totally nonnegative for every `n : ℕ`. -/
theorem isTotallyNonnegPoly_parityBlockPermDiffPoly_of_conjecture
    (h : Matrix.ParityBlockPermanentConjecture) (n : ℕ) :
    IsTotallyNonnegPoly (parityBlockPermDiffPoly n) :=
  (isTotallyNonnegPoly_parityBlockPermDiffPoly_iff n).mpr (h n)

private lemma permanent_fin_one {R : Type*} [CommSemiring R] (M : Matrix (Fin 1) (Fin 1) R) :
    M.permanent = M 0 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_singleton]; simp

private lemma permanent_fin_two {R : Type*} [CommSemiring R] (M : Matrix (Fin 2) (Fin 2) R) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, huniv, Finset.sum_pair (by decide)]; simp [Fin.prod_univ_two]; ring

private lemma permanent_submatrix_equiv {R : Type*} [CommSemiring R] {k l : ℕ}
    (M : Matrix (Fin l) (Fin l) R) (e : Fin k ≃ Fin l) :
    (M.submatrix e e).permanent = M.permanent := by
  simp only [Matrix.permanent, Matrix.submatrix_apply]
  refine (Finset.sum_congr rfl fun σ _ ↦ ?_).trans
    ((Equiv.permCongr e).sum_comp fun τ : Equiv.Perm (Fin l) ↦ ∏ i : Fin l, M (τ i) i)
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans
    (e.prod_comp fun i ↦ M (Equiv.permCongr e σ i) i)
  simp

private lemma strictMono_vec2 {m : ℕ} {a b : Fin m} (hab : a < b) : StrictMono ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact (lt_irrefl _ hij).elim | exact absurd hij (by decide) | simpa using hab

private lemma permanent_submatrix_ofFinset_pair {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (S : Finset (Fin m)) (hS : S.card = 2)
    {a b : Fin m} (hab : a < b) (ha : a ∈ S) (hb : b ∈ S) :
    (A.submatrix (ofFinset S) (ofFinset S)).permanent = A a a * A b b + A a b * A b a := by
  let e : Fin S.card ≃ Fin 2 := finCongr hS
  have hf : ![a, b] = S.orderEmbOfFin hS := by
    refine Finset.orderEmbOfFin_unique hS (fun x ↦ ?_) (strictMono_vec2 hab)
    fin_cases x <;> assumption
  have hsub : A.submatrix (ofFinset S) (ofFinset S) =
      (A.submatrix ![a, b] ![a, b]).submatrix e e := by
    ext u v
    have hu : S.orderEmbOfFin hS (e u) = S.orderEmbOfFin rfl u :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have hv : S.orderEmbOfFin hS (e v) = S.orderEmbOfFin rfl v :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    simp [Matrix.submatrix_apply, hf, hu, hv]
  rw [hsub, permanent_submatrix_equiv, permanent_fin_two]; simp [Matrix.submatrix_apply]

/-- Index-set cardinalities alone do not determine whether `permProdDiffPoly` is totally
nonnegative, even for principal submatrices of identical cardinalities `(2, 2)` and `(2, 2)` on
`n = 4`. -/
theorem exists_same_cardinalities_tnn_and_not_tnn :
    ∃ (n r q : ℕ) (kJ : Fin q → ℕ) (kI : Fin r → ℕ)
      (J₁ J₂ : ∀ b : Fin q, Fin (kJ b) →o Fin n)
      (I₁ I₂ : ∀ a : Fin r, Fin (kI a) →o Fin n),
      (∀ b, StrictMono (J₁ b) ∧ StrictMono (J₂ b)) ∧
      (∀ a, StrictMono (I₁ a) ∧ StrictMono (I₂ a)) ∧
      IsTotallyNonnegPoly (permProdDiffPoly kJ J₁ J₁ kI I₁ I₁) ∧
      ¬ IsTotallyNonnegPoly (permProdDiffPoly kJ J₂ J₂ kI I₂ I₂) := by
  let f01 : Fin 2 →o Fin 4 := ⟨![0, 1], (strictMono_vec2 (by decide)).monotone⟩
  let f23 : Fin 2 →o Fin 4 := ⟨![2, 3], (strictMono_vec2 (by decide)).monotone⟩
  let f02 : Fin 2 →o Fin 4 := ⟨![0, 2], (strictMono_vec2 (by decide)).monotone⟩
  let f13 : Fin 2 →o Fin 4 := ⟨![1, 3], (strictMono_vec2 (by decide)).monotone⟩
  let J₁ : Fin 2 → Fin 2 →o Fin 4 := ![f01, f23]
  let I₁ : Fin 2 → Fin 2 →o Fin 4 := ![f02, f13]
  refine ⟨4, 2, 2, fun _ ↦ 2, fun _ ↦ 2, J₁, I₁, I₁, J₁, ?_, ?_, ?_, ?_⟩
  · intro b; fin_cases b <;> exact ⟨strictMono_vec2 (by decide), strictMono_vec2 (by decide)⟩
  · intro a; fin_cases a <;> exact ⟨strictMono_vec2 (by decide), strictMono_vec2 (by decide)⟩
  · rw [isTotallyNonnegPoly_iff]; intro A hA
    rw [evalMatrix_permProdDiffPoly, Fin.prod_univ_two, Fin.prod_univ_two]
    dsimp only [J₁, I₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [permanent_fin_two, permanent_fin_two, permanent_fin_two, permanent_fin_two, sub_nonneg]
    simpa [f01, f23, f02, f13, Matrix.submatrix_apply] using Matrix.parityBlockPermanent_two_ring hA
  · intro hnot
    have hstep := (isTotallyNonnegPoly_iff _).mp hnot (stepMatrix (1 : Fin 4) (1 : Fin 4) 2)
      (isTotallyNonneg_stepMatrix_of_one_le 1 1 (by norm_num))
    rw [evalMatrix_permProdDiffPoly, Fin.prod_univ_two, Fin.prod_univ_two] at hstep
    dsimp only [J₁, I₁, Matrix.cons_val_zero, Matrix.cons_val_one] at hstep
    rw [permanent_fin_two, permanent_fin_two, permanent_fin_two, permanent_fin_two] at hstep
    simp only [f01, f23, f02, f13, OrderHom.coe_mk, Matrix.submatrix_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, stepMatrix_apply] at hstep
    norm_num [Fin.le_def] at hstep

/-! ### 2. Set-partition permanent products, `ℕ`-span of `x^{e, w}`, and normalized bounds -/

/-- Principal permanent product polynomial `∏ k, per(x_{I_k, I_k})` in `R[x]` associated to a
family of subsets `I : Fin r → Finset (Fin n)`. -/
noncomputable def principalPermProdPoly (R : Type*) [CommRing R] {n r : ℕ}
    (I : Fin r → Finset (Fin n)) : MvPolynomial (Fin n × Fin n) R :=
  ∏ k : Fin r,
    ((indeterminateMatrix R n).submatrix (ofFinset (I k)) (ofFinset (I k))).permanent
theorem principalPermProdPoly_def (R : Type*) [CommRing R] {n r : ℕ}
    (I : Fin r → Finset (Fin n)) :
    principalPermProdPoly R I =
      ∏ k : Fin r,
        ((indeterminateMatrix R n).submatrix (ofFinset (I k)) (ofFinset (I k))).permanent := by rfl
@[simp, grind =] theorem evalMatrix_principalPermProdPoly {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {n r : ℕ} (A : Matrix (Fin n) (Fin n) S)
    (I : Fin r → Finset (Fin n)) :
    evalMatrix A (principalPermProdPoly R I) =
      ∏ k : Fin r, (A.submatrix (ofFinset (I k)) (ofFinset (I k))).permanent := by
  simp [principalPermProdPoly]

private lemma map_intCast_indeterminateMatrix_permanent (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) ((indeterminateMatrix ℤ n).permanent) =
      (indeterminateMatrix R n).permanent := by simp [Matrix.permanent]

private lemma map_intCast_principalPermProdPoly (R : Type*) [CommRing R] {n r : ℕ}
    (I : Fin r → Finset (Fin n)) :
    MvPolynomial.map (Int.castRingHom R) (principalPermProdPoly ℤ I) =
      principalPermProdPoly R I := by simp [principalPermProdPoly, Matrix.permanent]

private lemma map_intCast_diagPermMonomial (R : Type*) [CommRing R] {n : ℕ}
    (v w : Equiv.Perm (Fin n)) :
    MvPolynomial.map (Int.castRingHom R) (diagPermMonomial ℤ v w) = diagPermMonomial R v w := by
  simp [diagPermMonomial_def, permMonomial_def]

private lemma evalMatrix_map_intCast {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (A : Matrix (Fin n) (Fin n) S) (f : MvPolynomial (Fin n × Fin n) ℤ) :
    evalMatrix (R := R) A (MvPolynomial.map (Int.castRingHom R) f) = evalMatrix A f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p u hp => simp [hp]

private lemma isTotallyNonnegPoly_map_intCast_iff {R : Type*} [CommRing R] [Algebra R ℝ]
    {n : ℕ} (f : MvPolynomial (Fin n × Fin n) ℤ) :
    IsTotallyNonnegPoly (MvPolynomial.map (Int.castRingHom R) f) ↔ IsTotallyNonnegPoly f := by
  simp [isTotallyNonnegPoly_iff, evalMatrix_map_intCast]

private noncomputable def partitionSigmaEquiv {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    (Σ k : Fin r, Fin (I k).card) ≃ Fin n :=
  Equiv.ofBijective (fun p ↦ ofFinset (I p.1) p.2) ⟨by
    rintro ⟨k₁, u₁⟩ ⟨k₂, u₂⟩ h; dsimp only at h
    have hm₁ : ofFinset (I k₁) u₁ ∈ I k₁ := by simp
    have hm₂ : ofFinset (I k₁) u₁ ∈ I k₂ := by rw [h]; simp
    have hk : k₁ = k₂ := by
      by_contra hne; exact Finset.disjoint_left.mp (hdisj hne) hm₁ hm₂
    subst hk
    exact Sigma.ext rfl (heq_of_eq ((I k₁).orderEmbOfFin rfl |>.injective (by simpa using h))),
    fun i ↦ by
      obtain ⟨k, _, hik⟩ := Finset.mem_biUnion.mp (huniv.symm ▸ Finset.mem_univ i)
      obtain ⟨u, rfl⟩ : i ∈ Set.range ((I k).orderEmbOfFin rfl) := by
        rwa [Finset.range_orderEmbOfFin, Finset.mem_coe]
      exact ⟨⟨k, u⟩, by simp⟩⟩

private noncomputable def sigmaBlockPerm {r : ℕ} {c : Fin r → ℕ}
    (σ : ∀ k : Fin r, Equiv.Perm (Fin (c k))) : Equiv.Perm (Σ k : Fin r, Fin (c k)) where
  toFun p := ⟨p.1, σ p.1 p.2⟩
  invFun p := ⟨p.1, (σ p.1).symm p.2⟩
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

private noncomputable def partitionBlockPerm {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ)
    (σ : ∀ k : Fin r, Equiv.Perm (Fin (I k).card)) : Equiv.Perm (Fin n) :=
  Equiv.permCongr (partitionSigmaEquiv hdisj huniv) (sigmaBlockPerm σ)

private lemma partitionBlockPerm_injective {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    Function.Injective (partitionBlockPerm hdisj huniv) := by
  intro σ₁ σ₂ h
  have hs := (Equiv.permCongr (partitionSigmaEquiv hdisj huniv)).injective h
  exact funext fun k ↦ Equiv.ext fun u ↦ by simpa [sigmaBlockPerm] using Equiv.congr_fun hs ⟨k, u⟩

private lemma partitionBlockPerm_one {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    partitionBlockPerm hdisj huniv 1 = 1 := by
  ext i; simp [partitionBlockPerm, sigmaBlockPerm]

private lemma permanent_indeterminateMatrix_eq_sum_diagPermMonomial {n : ℕ} :
    (indeterminateMatrix ℤ n).permanent =
      ∑ w : Equiv.Perm (Fin n), diagPermMonomial ℤ 1 w := by
  rw [Matrix.permanent, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin n)))
    (fun σ : Equiv.Perm (Fin n) ↦ ∏ i : Fin n, indeterminateMatrix ℤ n (σ i) i)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Equiv.inv_apply]
  rw [diagPermMonomial_def, permMonomial_def,
    ← Equiv.prod_comp w (fun i : Fin n ↦ indeterminateMatrix ℤ n (w⁻¹ i) i)]
  change (∏ i : Fin n, indeterminateMatrix ℤ n (w⁻¹ (w i)) (w i)) =
    ∏ k : Fin n, MvPolynomial.X (k, w k)
  simp

private lemma principalPermProdPoly_eq_sum_partitionBlockPerm {n r : ℕ}
    {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    principalPermProdPoly ℤ I =
      ∑ σ : (∀ k : Fin r, Equiv.Perm (Fin (I k).card)),
        diagPermMonomial ℤ 1 (partitionBlockPerm hdisj huniv σ) := by
  rw [principalPermProdPoly_def]
  have hfactor (k : Fin r) :
      ((indeterminateMatrix ℤ n).submatrix (ofFinset (I k)) (ofFinset (I k))).permanent =
        ∑ τ : Equiv.Perm (Fin (I k).card),
          ∏ u : Fin (I k).card, MvPolynomial.X (ofFinset (I k) u, ofFinset (I k) (τ u)) := by
    rw [Matrix.permanent, ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (I k).card)))
      (fun τ : Equiv.Perm (Fin (I k).card) ↦ ∏ u : Fin (I k).card,
        ((indeterminateMatrix ℤ n).submatrix (ofFinset (I k)) (ofFinset (I k))) (τ u) u)]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    simp only [Equiv.inv_apply]
    rw [← Equiv.prod_comp τ (fun u : Fin (I k).card ↦
      ((indeterminateMatrix ℤ n).submatrix (ofFinset (I k)) (ofFinset (I k))) (τ⁻¹ u) u)]
    change (∏ u : Fin (I k).card,
      ((indeterminateMatrix ℤ n).submatrix (ofFinset (I k)) (ofFinset (I k))) (τ⁻¹ (τ u)) (τ u)) = _
    simp
  simp only [hfactor]; rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  let e := partitionSigmaEquiv hdisj huniv
  have he (k : Fin r) (u : Fin (I k).card) : e ⟨k, u⟩ = ofFinset (I k) u := rfl
  have happ (k : Fin r) (u : Fin (I k).card) :
      partitionBlockPerm hdisj huniv σ (e ⟨k, u⟩) = ofFinset (I k) (σ k u) := by
    change e (sigmaBlockPerm σ (e.symm (e ⟨k, u⟩))) = e ⟨k, σ k u⟩; simp [sigmaBlockPerm]
  rw [diagPermMonomial_def, permMonomial_def]
  change _ = ∏ i : Fin n, MvPolynomial.X (i, partitionBlockPerm hdisj huniv σ i)
  rw [← e.prod_comp (fun i : Fin n ↦
    (MvPolynomial.X (i, partitionBlockPerm hdisj huniv σ i) : MvPolynomial (Fin n × Fin n) ℤ)),
    Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun u _ ↦ ?_
  change MvPolynomial.X (ofFinset (I k) u, ofFinset (I k) (σ k u)) =
    MvPolynomial.X (e ⟨k, u⟩, partitionBlockPerm hdisj huniv σ (e ⟨k, u⟩))
  rw [happ, he]

/-- Every polynomial in the `ℕ`-span of `{x^{e, w} | w ∈ S_n}` is totally nonnegative. -/
theorem isTotallyNonnegPoly_of_mem_span_nat_diagPermMonomial {n : ℕ}
    {f : MvPolynomial (Fin n × Fin n) ℤ}
    (hf : f ∈ Submodule.span ℕ (Set.range fun w : Equiv.Perm (Fin n) ↦ diagPermMonomial ℤ 1 w)) :
    IsTotallyNonnegPoly f := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨w, rfl⟩ := hg; dsimp only; rw [diagPermMonomial_def, permMonomial_def]
    exact IsTotallyNonnegPoly.prod _ fun _ _ ↦ isTotallyNonnegPoly_X _
  | zero => exact isTotallyNonnegPoly_zero
  | add _ _ _ _ hp hq => exact hp.add hq
  | smul c g _ hg =>
    have hsmul : c • g = MvPolynomial.C (c : ℤ) * g := by simp [nsmul_eq_mul]
    rw [hsmul]; exact (isTotallyNonnegPoly_C_of_nonneg (Nat.cast_nonneg c)).mul hg

/-- For any set partition `I` of `Fin n`, `per(x) - ∏ k, per(x_{I_k, I_k})` lies in
`span_ℕ {x^{e, w} | w ∈ S_n}`. -/
theorem permanent_sub_principalPermProdPoly_mem_span_nat {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    (indeterminateMatrix ℤ n).permanent - principalPermProdPoly ℤ I ∈
      Submodule.span ℕ (Set.range fun w : Equiv.Perm (Fin n) ↦ diagPermMonomial ℤ 1 w) := by
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.image (partitionBlockPerm hdisj huniv)
  have hprod : principalPermProdPoly ℤ I = ∑ w ∈ H, diagPermMonomial ℤ 1 w := by
    rw [principalPermProdPoly_eq_sum_partitionBlockPerm hdisj huniv,
      Finset.sum_image fun _ _ _ _ h ↦ partitionBlockPerm_injective hdisj huniv h]
  rw [permanent_indeterminateMatrix_eq_sum_diagPermMonomial, hprod,
    ← Finset.sum_sdiff (Finset.subset_univ H), add_sub_cancel_right]
  exact sum_mem fun w _ ↦ Submodule.subset_span ⟨w, rfl⟩

/-- For any set partition `I` of `Fin n`, `∏ k, per(x_{I_k, I_k}) - x_{1,1} ⋯ x_{n,n}` lies in
`span_ℕ {x^{e, w} | w ∈ S_n}`. -/
theorem principalPermProdPoly_sub_diag_mem_span_nat {n r : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    principalPermProdPoly ℤ I - diagPermMonomial ℤ 1 1 ∈
      Submodule.span ℕ (Set.range fun w : Equiv.Perm (Fin n) ↦ diagPermMonomial ℤ 1 w) := by
  let H : Finset (Equiv.Perm (Fin n)) := Finset.univ.image (partitionBlockPerm hdisj huniv)
  have h1 : (1 : Equiv.Perm (Fin n)) ∈ H :=
    Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, partitionBlockPerm_one hdisj huniv⟩
  have hprod : principalPermProdPoly ℤ I = ∑ w ∈ H, diagPermMonomial ℤ 1 w := by
    rw [principalPermProdPoly_eq_sum_partitionBlockPerm hdisj huniv,
      Finset.sum_image fun _ _ _ _ h ↦ partitionBlockPerm_injective hdisj huniv h]
  rw [hprod, ← Finset.add_sum_erase H (fun w ↦ diagPermMonomial ℤ 1 w) h1, add_sub_cancel_left]
  exact sum_mem fun w _ ↦ Submodule.subset_span ⟨w, rfl⟩

/-- Total nonnegativity of `per(x) - ∏ k, per(x_{I_k, I_k})` for any set partition `I` of
`Fin n`. -/
theorem isTotallyNonnegPoly_permanent_sub_principalPermProdPoly {n r : ℕ}
    {I : Fin r → Finset (Fin n)} (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    IsTotallyNonnegPoly ((indeterminateMatrix ℤ n).permanent - principalPermProdPoly ℤ I) :=
  isTotallyNonnegPoly_of_mem_span_nat_diagPermMonomial
    (permanent_sub_principalPermProdPoly_mem_span_nat hdisj huniv)

/-- Total nonnegativity of `∏ k, per(x_{I_k, I_k}) - x_{1,1} ⋯ x_{n,n}` for any set partition `I`
of `Fin n`. -/
theorem isTotallyNonnegPoly_principalPermProdPoly_sub_diag {n r : ℕ}
    {I : Fin r → Finset (Fin n)} (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    IsTotallyNonnegPoly (principalPermProdPoly ℤ I - diagPermMonomial ℤ 1 1) :=
  isTotallyNonnegPoly_of_mem_span_nat_diagPermMonomial
    (principalPermProdPoly_sub_diag_mem_span_nat hdisj huniv)

/-- Factorial-normalized principal permanent product
`per(x_{I_1, I_1}) ⋯ per(x_{I_r, I_r}) / (|I_1|! ⋯ |I_r|!)` in `ℚ[x]`. -/
noncomputable def normalizedPrincipalPermProdPoly {n r : ℕ}
    (I : Fin r → Finset (Fin n)) : MvPolynomial (Fin n × Fin n) ℚ :=
  MvPolynomial.C ((∏ k : Fin r, ((I k).card.factorial : ℚ))⁻¹) * principalPermProdPoly ℚ I
theorem normalizedPrincipalPermProdPoly_def {n r : ℕ} (I : Fin r → Finset (Fin n)) :
    normalizedPrincipalPermProdPoly I =
      MvPolynomial.C ((∏ k : Fin r, ((I k).card.factorial : ℚ))⁻¹) *
        principalPermProdPoly ℚ I := by rfl
@[simp, grind =] theorem evalMatrix_normalizedPrincipalPermProdPoly {S : Type*} [CommRing S]
    [Algebra ℚ S] {n r : ℕ} (A : Matrix (Fin n) (Fin n) S) (I : Fin r → Finset (Fin n)) :
    evalMatrix A (normalizedPrincipalPermProdPoly I) =
      algebraMap ℚ S ((∏ k : Fin r, ((I k).card.factorial : ℚ))⁻¹) *
        ∏ k : Fin r, (A.submatrix (ofFinset (I k)) (ofFinset (I k))).permanent := by
  simp [normalizedPrincipalPermProdPoly]

private lemma fin_prod_le_prod_nonneg {m : ℕ} {f g : Fin m → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) : (∏ i : Fin m, f i) ≤ ∏ i : Fin m, g i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact mul_le_mul (hfg 0) (ih (fun j ↦ hf0 j.succ) (fun j ↦ hfg j.succ))
      (Finset.prod_nonneg fun j _ ↦ hf0 j.succ) ((hf0 0).trans (hfg 0))

/-- For any set partition `I` of `Fin n`,
`x_{1,1} ⋯ x_{n,n} - per(x_{I_1, I_1}) ⋯ per(x_{I_r, I_r}) / (|I_1|! ⋯ |I_r|!)` is a totally
nonnegative polynomial in `ℚ[x]`. -/
theorem isTotallyNonnegPoly_diag_sub_normalizedPrincipalPermProdPoly {n r : ℕ}
    {I : Fin r → Finset (Fin n)} (hdisj : Pairwise fun a b ↦ Disjoint (I a) (I b))
    (huniv : Finset.univ.biUnion I = Finset.univ) :
    IsTotallyNonnegPoly (diagPermMonomial ℚ 1 1 - normalizedPrincipalPermProdPoly I) := by
  rw [isTotallyNonnegPoly_iff]; intro A hA
  rw [map_sub, sub_nonneg, evalMatrix_diagPermMonomial, evalMatrix_normalizedPrincipalPermProdPoly]
  simp only [Equiv.Perm.coe_one, id_eq, eq_ratCast, Rat.cast_inv, Rat.cast_prod, Rat.cast_natCast,
    ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  let e := partitionSigmaEquiv hdisj huniv
  have hdiag : (∏ i : Fin n, A i i) =
      ∏ k : Fin r, ∏ u : Fin (I k).card, A (ofFinset (I k) u) (ofFinset (I k) u) := by
    rw [← e.prod_comp (fun i ↦ A i i), Fintype.prod_sigma]; rfl
  rw [hdiag]
  refine fin_prod_le_prod_nonneg (fun k ↦ ?_) fun k ↦ ?_
  · refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) ?_
    rw [Matrix.permanent]
    exact Finset.sum_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hA.nonneg _ _
  · exact (inv_mul_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mpr
      (permanent_submatrix_bounds_of_isTotallyNonneg hA (ofFinset (I k)) (ofFinset (I k))).2

/-- Normalized permanent difference polynomial
`per(x_{I_1, I_1}) ⋯ per(x_{I_r, I_r}) / (|I_1|! ⋯ |I_r|!) - per(x) / n!` in `ℚ[x]`. -/
noncomputable def normalizedPermDiffPoly {n r : ℕ}
    (I : Fin r → Finset (Fin n)) : MvPolynomial (Fin n × Fin n) ℚ :=
  normalizedPrincipalPermProdPoly I -
    MvPolynomial.C ((n.factorial : ℚ)⁻¹) * (indeterminateMatrix ℚ n).permanent
theorem normalizedPermDiffPoly_def {n r : ℕ} (I : Fin r → Finset (Fin n)) :
    normalizedPermDiffPoly I =
      normalizedPrincipalPermProdPoly I -
        MvPolynomial.C ((n.factorial : ℚ)⁻¹) * (indeterminateMatrix ℚ n).permanent := by rfl
@[simp, grind =] theorem evalMatrix_normalizedPermDiffPoly {S : Type*} [CommRing S]
    [Algebra ℚ S] {n r : ℕ} (A : Matrix (Fin n) (Fin n) S) (I : Fin r → Finset (Fin n)) :
    evalMatrix A (normalizedPermDiffPoly I) =
      algebraMap ℚ S ((∏ k : Fin r, ((I k).card.factorial : ℚ))⁻¹) *
        (∏ k : Fin r, (A.submatrix (ofFinset (I k)) (ofFinset (I k))).permanent) -
      algebraMap ℚ S ((n.factorial : ℚ)⁻¹) * A.permanent := by
  have hperm : evalMatrix (R := ℚ) A ((indeterminateMatrix ℚ n).permanent) = A.permanent := by
    simpa using evalMatrix_permanent_submatrix (R := ℚ) A id id
  simp [normalizedPermDiffPoly, hperm]

/-! ### 3. Ordered set partitions and symmetrized permanent differences -/

/-- Classical decidability for the ordered set-partition filter predicate on `Fin n`. -/
noncomputable local instance instDecidableOrderedPartitionPred {n r : ℕ} (S : Finset (Fin n))
    (lam : Fin r → ℕ) :
    DecidablePred fun I : Fin r → Finset (Fin n) ↦
      (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
        Finset.univ.biUnion I = S ∧ ∀ k : Fin r, (I k).card = lam k :=
  fun _ ↦ Classical.propDecidable _

private noncomputable def orderedPartitionsOf {n r : ℕ} (S : Finset (Fin n))
    (lam : Fin r → ℕ) : Finset (Fin r → Finset (Fin n)) :=
  Finset.univ.filter fun I : Fin r → Finset (Fin n) ↦
    (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
      Finset.univ.biUnion I = S ∧ ∀ k : Fin r, (I k).card = lam k

/-- Finite set of ordered set partitions `(I_1, …, I_r)` of `Fin n` of block-size tuple `lam`:
pairwise disjoint subsets with `⋃ k, I k = Finset.univ` and `(I k).card = lam k` for all `k`. -/
noncomputable def orderedSetPartitions (n : ℕ) {r : ℕ} (lam : Fin r → ℕ) :
    Finset (Fin r → Finset (Fin n)) :=
  Finset.univ.filter fun I : Fin r → Finset (Fin n) ↦
    (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
      Finset.univ.biUnion I = Finset.univ ∧ ∀ k : Fin r, (I k).card = lam k
theorem orderedSetPartitions_def (n : ℕ) {r : ℕ} (lam : Fin r → ℕ) :
    orderedSetPartitions n lam =
      Finset.univ.filter fun I : Fin r → Finset (Fin n) ↦
        (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
          Finset.univ.biUnion I = Finset.univ ∧ ∀ k : Fin r, (I k).card = lam k := by rfl
@[simp, grind =] theorem mem_orderedSetPartitions {n r : ℕ} {lam : Fin r → ℕ}
    {I : Fin r → Finset (Fin n)} :
    I ∈ orderedSetPartitions n lam ↔
      (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
        Finset.univ.biUnion I = Finset.univ ∧ ∀ k : Fin r, (I k).card = lam k := by
  simp [orderedSetPartitions]

/-- If `∑ k, lam k ≠ n`, there are no ordered set partitions of `Fin n` of shape `lam`. -/
theorem orderedSetPartitions_eq_empty_of_sum_ne {n r : ℕ} {lam : Fin r → ℕ}
    (h : ∑ k : Fin r, lam k ≠ n) : orderedSetPartitions n lam = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro I hI
  obtain ⟨hdisj, huniv, hcard⟩ := mem_orderedSetPartitions.mp hI
  refine h ?_; simp only [← hcard]
  rw [← Finset.card_biUnion fun a _ b _ hab ↦ hdisj hab, huniv, Finset.card_fin]

private lemma mem_orderedPartitionsOf {n r : ℕ} {S : Finset (Fin n)} {lam : Fin r → ℕ}
    {I : Fin r → Finset (Fin n)} :
    I ∈ orderedPartitionsOf S lam ↔
      (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
        Finset.univ.biUnion I = S ∧ ∀ k : Fin r, (I k).card = lam k := by
  simp [orderedPartitionsOf]

private lemma prod_factorial_mul_card_orderedPartitionsOf {n : ℕ} :
    ∀ {r : ℕ} (S : Finset (Fin n)) (lam : Fin r → ℕ),
      ∑ k : Fin r, lam k = S.card →
      (∏ k : Fin r, (lam k).factorial) * (orderedPartitionsOf S lam).card = S.card.factorial
  | 0, S, lam, hsum => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    have hS : S = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hS
    have heq : orderedPartitionsOf (∅ : Finset (Fin n)) lam = Finset.univ := by
      ext I; simp [orderedPartitionsOf, Pairwise]
    simp [heq]
  | r + 1, S, lam, hsum => by
    let tailLam : Fin r → ℕ := Fin.tail lam
    have hbij : (orderedPartitionsOf S lam).card =
        ∑ A ∈ S.powersetCard (lam 0), (orderedPartitionsOf (S \ A) tailLam).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun I _ ↦ ⟨I 0, Fin.tail I⟩)
        (fun I hI ↦ ?_) (fun I₁ _ I₂ _ h ↦ ?_) (fun ⟨A, J⟩ hAJ ↦ ?_)
      · obtain ⟨hdisj, huniv, hcard⟩ := mem_orderedPartitionsOf.mp hI
        have hI0_sub : I 0 ⊆ S := fun x hx ↦
          huniv ▸ Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ 0, hx⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨hI0_sub, hcard 0⟩,
          mem_orderedPartitionsOf.mpr ⟨fun a b hab ↦ hdisj ((Fin.succ_injective r).ne hab),
            ?_, fun k ↦ hcard k.succ⟩⟩
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, Fin.tail]
        refine ⟨fun ⟨k, hk⟩ ↦ ⟨huniv ▸ Finset.mem_biUnion.mpr ⟨k.succ, Finset.mem_univ _, hk⟩,
          fun hx0 ↦ Finset.disjoint_left.mp (hdisj (Fin.succ_ne_zero k)) hk hx0⟩,
          fun ⟨hxS, hx0⟩ ↦ ?_⟩
        obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (huniv.symm ▸ hxS)
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · exact (hx0 hk).elim
        · exact ⟨j, hk⟩
      · obtain ⟨h0, ht⟩ := Sigma.mk.inj_iff.mp h
        rw [← Fin.cons_self_tail I₁, ← Fin.cons_self_tail I₂, h0, eq_of_heq ht]
      · obtain ⟨hA, hJ⟩ := Finset.mem_sigma.mp hAJ
        obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hA
        obtain ⟨hJdisj, hJuniv, hJcard⟩ := mem_orderedPartitionsOf.mp hJ
        have hAJ_disj (j : Fin r) : Disjoint A (J j) := Finset.disjoint_left.mpr fun x hxA hxJ ↦
          (Finset.mem_sdiff.mp (hJuniv ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hxJ⟩)).2 hxA
        refine ⟨Fin.cons A J, mem_orderedPartitionsOf.mpr ⟨fun a b hab ↦ ?_, ?_, fun k ↦ ?_⟩,
          by simp⟩
        · rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
          · exact (hab rfl).elim
          · simpa using hAJ_disj j
          · simpa using (hAJ_disj i).symm
          · simpa using hJdisj fun hij ↦ hab (congrArg Fin.succ hij)
        · ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
          refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hxS ↦ ?_⟩
          · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
            · exact hAS hk
            · exact (Finset.mem_sdiff.mp
                (hJuniv ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hk⟩)).1
          · by_cases hxA : x ∈ A
            · exact ⟨0, hxA⟩
            · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp
                (hJuniv.symm ▸ Finset.mem_sdiff.mpr ⟨hxS, hxA⟩)
              exact ⟨j.succ, hj⟩
        · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
          · exact hAcard
          · exact hJcard j
    rw [Fin.sum_univ_succ] at hsum
    rw [Fin.prod_univ_succ, hbij, Finset.mul_sum]
    have hconst : ∀ A ∈ S.powersetCard (lam 0),
        (lam 0).factorial * (∏ i : Fin r, (lam i.succ).factorial) *
          (orderedPartitionsOf (S \ A) tailLam).card =
        (lam 0).factorial * (S.card - lam 0).factorial := by
      intro A hA
      obtain ⟨hAS, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hsdiff : (S \ A).card = S.card - lam 0 := by
        rw [Finset.card_sdiff_of_subset hAS, hAcard]
      have htail_sum : ∑ k : Fin r, tailLam k = (S \ A).card := by
        dsimp [tailLam, Fin.tail]; omega
      change (lam 0).factorial * (∏ k : Fin r, (tailLam k).factorial) *
        (orderedPartitionsOf (S \ A) tailLam).card = _
      rw [mul_assoc, prod_factorial_mul_card_orderedPartitionsOf (S \ A) tailLam htail_sum, hsdiff]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
      ← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (by omega)

/-- **Multinomial cardinality of `orderedSetPartitions`**: when `∑ k, lam k = n`, the number of
ordered set partitions of `Fin n` of shape `lam` equals `Nat.multinomial Finset.univ lam`. -/
theorem card_orderedSetPartitions (n : ℕ) {r : ℕ} (lam : Fin r → ℕ)
    (hlam : ∑ k : Fin r, lam k = n) :
    (orderedSetPartitions n lam).card = Nat.multinomial Finset.univ lam := by
  have heq : orderedSetPartitions n lam = orderedPartitionsOf Finset.univ lam := rfl
  have h1 := prod_factorial_mul_card_orderedPartitionsOf (Finset.univ : Finset (Fin n)) lam
    (by simpa using hlam)
  have h2 := Nat.multinomial_spec Finset.univ lam
  rw [Finset.card_fin] at h1; rw [hlam] at h2
  exact Nat.mul_left_cancel (Finset.prod_pos fun k _ ↦ Nat.factorial_pos (lam k))
    (by rw [heq, h1, h2])

/-- Barrett–Johnson symmetrized permanent difference between normalized averages of principal
permanent products over `orderedSetPartitions n lam` and `orderedSetPartitions n mu` in `ℚ[x]`. -/
noncomputable def barrettJohnsonPermDiffPoly {n r q : ℕ} (lam : Fin r → ℕ) (mu : Fin q → ℕ) :
    MvPolynomial (Fin n × Fin n) ℚ :=
  MvPolynomial.C ((Nat.multinomial Finset.univ lam : ℚ)⁻¹) *
      (∑ I ∈ orderedSetPartitions n lam, principalPermProdPoly ℚ I) -
    MvPolynomial.C ((Nat.multinomial Finset.univ mu : ℚ)⁻¹) *
      (∑ J ∈ orderedSetPartitions n mu, principalPermProdPoly ℚ J)
theorem barrettJohnsonPermDiffPoly_def {n r q : ℕ} (lam : Fin r → ℕ) (mu : Fin q → ℕ) :
    barrettJohnsonPermDiffPoly (n := n) lam mu =
      MvPolynomial.C ((Nat.multinomial Finset.univ lam : ℚ)⁻¹) *
          (∑ I ∈ orderedSetPartitions n lam, principalPermProdPoly ℚ I) -
        MvPolynomial.C ((Nat.multinomial Finset.univ mu : ℚ)⁻¹) *
          (∑ J ∈ orderedSetPartitions n mu, principalPermProdPoly ℚ J) := by rfl
@[simp, grind =] theorem evalMatrix_barrettJohnsonPermDiffPoly {S : Type*} [CommRing S]
    [Algebra ℚ S] {n r q : ℕ} (A : Matrix (Fin n) (Fin n) S)
    (lam : Fin r → ℕ) (mu : Fin q → ℕ) :
    evalMatrix A (barrettJohnsonPermDiffPoly (n := n) lam mu) =
      algebraMap ℚ S ((Nat.multinomial Finset.univ lam : ℚ)⁻¹) *
          (∑ I ∈ orderedSetPartitions n lam,
            ∏ k : Fin r, (A.submatrix (ofFinset (I k)) (ofFinset (I k))).permanent) -
        algebraMap ℚ S ((Nat.multinomial Finset.univ mu : ℚ)⁻¹) *
          (∑ J ∈ orderedSetPartitions n mu,
            ∏ k : Fin q, (A.submatrix (ofFinset (J k)) (ofFinset (J k))).permanent) := by
  simp [barrettJohnsonPermDiffPoly]

private lemma inv_multinomial_mul_sum_const {n r : ℕ} {lam : Fin r → ℕ}
    (hlam : ∑ k : Fin r, lam k = n) (p : MvPolynomial (Fin n × Fin n) ℚ) :
    MvPolynomial.C ((Nat.multinomial Finset.univ lam : ℚ)⁻¹) *
      (∑ _I ∈ orderedSetPartitions n lam, p) = p := by
  have hpos : (Nat.multinomial Finset.univ lam : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.multinomial_pos Finset.univ lam).ne'
  have hcard : ((orderedSetPartitions n lam).card : ℚ) = (Nat.multinomial Finset.univ lam : ℚ) := by
    exact_mod_cast card_orderedSetPartitions n lam hlam
  rw [Finset.sum_const, nsmul_eq_mul, ← map_natCast MvPolynomial.C, hcard, ← mul_assoc,
    ← map_mul, inv_mul_cancel₀ hpos, map_one, one_mul]

private lemma principalPermProdPoly_univ {R : Type*} [CommRing R] (n : ℕ) :
    principalPermProdPoly R (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin n))) =
      (indeterminateMatrix R n).permanent := by
  rw [principalPermProdPoly_def, Fin.prod_univ_one]
  let e : Fin (Finset.univ : Finset (Fin n)).card ≃ Fin n := finCongr (Finset.card_fin n)
  have hf : (e : Fin (Finset.univ : Finset (Fin n)).card → Fin n) =
      ofFinset (Finset.univ : Finset (Fin n)) := by
    have hord := Finset.orderEmbOfFin_unique (s := (Finset.univ : Finset (Fin n))) rfl
      (fun _ ↦ Finset.mem_univ _) (Fin.cast_strictMono (Finset.card_fin n))
    exact funext fun k ↦ (congrFun hord k).trans (ofFinset_apply Finset.univ k).symm
  have hsub : (indeterminateMatrix R n).submatrix
      (ofFinset (Finset.univ : Finset (Fin n))) (ofFinset (Finset.univ : Finset (Fin n))) =
      (indeterminateMatrix R n).submatrix e e := by
    ext i j; simp only [Matrix.submatrix_apply, hf]
  rw [hsub, permanent_submatrix_equiv]

/-- For `lam = (n)` and any `mu : Fin q → ℕ` summing to `n`, `barrettJohnsonPermDiffPoly ![n] mu`
is totally nonnegative. -/
theorem isTotallyNonnegPoly_barrettJohnsonPermDiffPoly_singleton_left {n q : ℕ}
    {mu : Fin q → ℕ} (hmu : ∑ b : Fin q, mu b = n) :
    IsTotallyNonnegPoly (barrettJohnsonPermDiffPoly (n := n) ![n] mu) := by
  have hsing : orderedSetPartitions n ![n] = {fun _ : Fin 1 ↦ Finset.univ} := by
    ext I; simp only [mem_orderedSetPartitions, Finset.mem_singleton]
    refine ⟨fun ⟨_, huniv, _⟩ ↦ funext fun k ↦ by
      fin_cases k; simpa [Finset.biUnion_singleton] using huniv, ?_⟩
    rintro rfl
    exact ⟨fun a b hab ↦ by fin_cases a; fin_cases b; exact (hab rfl).elim,
      by simp, fun k ↦ by fin_cases k; simp⟩
  have hm1 : Nat.multinomial (Finset.univ : Finset (Fin 1)) ![n] = 1 := by
    rw [show (Finset.univ : Finset (Fin 1)) = {0} by decide, Nat.multinomial_singleton]
  rw [barrettJohnsonPermDiffPoly_def, hm1, Nat.cast_one, inv_one, map_one, one_mul, hsing,
    Finset.sum_singleton, principalPermProdPoly_univ,
    ← inv_multinomial_mul_sum_const hmu ((indeterminateMatrix ℚ n).permanent),
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine (isTotallyNonnegPoly_C_of_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _))).mul (IsTotallyNonnegPoly.sum _ fun J hJ ↦ ?_)
  obtain ⟨hdisj, huniv, _⟩ := mem_orderedSetPartitions.mp hJ
  have hmap : (indeterminateMatrix ℚ n).permanent - principalPermProdPoly ℚ J =
      MvPolynomial.map (Int.castRingHom ℚ)
        ((indeterminateMatrix ℤ n).permanent - principalPermProdPoly ℤ J) := by
    rw [map_sub, map_intCast_indeterminateMatrix_permanent, map_intCast_principalPermProdPoly]
  rw [hmap, isTotallyNonnegPoly_map_intCast_iff]
  exact isTotallyNonnegPoly_permanent_sub_principalPermProdPoly hdisj huniv

/-- For any `lam : Fin r → ℕ` summing to `n` and `mu = (1, …, 1)`,
`barrettJohnsonPermDiffPoly lam (fun _ : Fin n ↦ 1)` is totally nonnegative. -/
theorem isTotallyNonnegPoly_barrettJohnsonPermDiffPoly_ones_right {n r : ℕ}
    {lam : Fin r → ℕ} (hlam : ∑ a : Fin r, lam a = n) :
    IsTotallyNonnegPoly (barrettJohnsonPermDiffPoly (n := n) lam (fun _ : Fin n ↦ 1)) := by
  have hones : ∀ J ∈ orderedSetPartitions n (fun _ : Fin n ↦ 1),
      principalPermProdPoly ℚ J = diagPermMonomial ℚ 1 1 := by
    intro J hJ; obtain ⟨hdisj, huniv, hcard⟩ := mem_orderedSetPartitions.mp hJ
    have hZ : principalPermProdPoly ℤ J = diagPermMonomial ℤ 1 1 := by
      rw [principalPermProdPoly_eq_sum_partitionBlockPerm hdisj huniv]
      have hunique : (Finset.univ : Finset (∀ k : Fin n, Equiv.Perm (Fin (J k).card))) = {1} := by
        ext σ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        refine funext fun k ↦ Equiv.ext fun u ↦ ?_
        have hsub : Subsingleton (Fin (J k).card) := by rw [hcard k]; infer_instance
        exact hsub.elim _ _
      rw [hunique, Finset.sum_singleton, partitionBlockPerm_one]
    simpa [map_intCast_principalPermProdPoly, map_intCast_diagPermMonomial] using
      congrArg (MvPolynomial.map (Int.castRingHom ℚ)) hZ
  rw [barrettJohnsonPermDiffPoly_def, Finset.sum_congr rfl hones,
    inv_multinomial_mul_sum_const (by simp : ∑ _ : Fin n, 1 = n),
    ← inv_multinomial_mul_sum_const hlam (diagPermMonomial ℚ 1 1),
    ← mul_sub, ← Finset.sum_sub_distrib]
  refine (isTotallyNonnegPoly_C_of_nonneg
    (inv_nonneg.mpr (Nat.cast_nonneg _))).mul (IsTotallyNonnegPoly.sum _ fun I hI ↦ ?_)
  obtain ⟨hdisj, huniv, _⟩ := mem_orderedSetPartitions.mp hI
  have hmap : principalPermProdPoly ℚ I - diagPermMonomial ℚ 1 1 =
      MvPolynomial.map (Int.castRingHom ℚ)
        (principalPermProdPoly ℤ I - diagPermMonomial ℤ 1 1) := by
    rw [map_sub, map_intCast_principalPermProdPoly, map_intCast_diagPermMonomial]
  rw [hmap, isTotallyNonnegPoly_map_intCast_iff]
  exact isTotallyNonnegPoly_principalPermProdPoly_sub_diag hdisj huniv

/-- Sum-minus-permanent polynomial
`(∑_{I ∈ orderedSetPartitions n lam} ∏ k, per(x_{I_k, I_k})) - per(x)` in `ℤ[x]`. -/
noncomputable def avgMinusPermPoly (n : ℕ) {r : ℕ} (lam : Fin r → ℕ) :
    MvPolynomial (Fin n × Fin n) ℤ :=
  (∑ I ∈ orderedSetPartitions n lam, principalPermProdPoly ℤ I) -
    (indeterminateMatrix ℤ n).permanent
theorem avgMinusPermPoly_def (n : ℕ) {r : ℕ} (lam : Fin r → ℕ) :
    avgMinusPermPoly n lam =
      (∑ I ∈ orderedSetPartitions n lam, principalPermProdPoly ℤ I) -
        (indeterminateMatrix ℤ n).permanent := by rfl
@[simp, grind =] theorem evalMatrix_avgMinusPermPoly {S : Type*} [CommRing S] (n : ℕ) {r : ℕ}
    (A : Matrix (Fin n) (Fin n) S) (lam : Fin r → ℕ) :
    evalMatrix A (avgMinusPermPoly n lam) =
      (∑ I ∈ orderedSetPartitions n lam,
        ∏ k : Fin r, (A.submatrix (ofFinset (I k)) (ofFinset (I k))).permanent) -
      A.permanent := by
  have hperm : evalMatrix (R := ℤ) A ((indeterminateMatrix ℤ n).permanent) = A.permanent := by
    simpa using evalMatrix_permanent_submatrix (R := ℤ) A id id
  simp [avgMinusPermPoly, hperm]

/-! ### 4. Complete `n = 3` analysis for shape `(2, 1)` -/

private lemma permanent_fin_three {R : Type*} [CommSemiring R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.permanent =
      M 0 0 * M 1 1 * M 2 2 + M 0 1 * M 1 0 * M 2 2 + M 0 0 * M 1 2 * M 2 1 +
        M 0 2 * M 1 1 * M 2 0 + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 := by
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let s02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let c1 : Equiv.Perm (Fin 3) := s01 * s12
  let c2 : Equiv.Perm (Fin 3) := s12 * s01
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, s01, s12, s02, c1, c2} := by
    decide
  have hs01 : (s01 : Fin 3 → Fin 3) = ![1, 0, 2] := by decide
  have hs12 : (s12 : Fin 3 → Fin 3) = ![0, 2, 1] := by decide
  have hs02 : (s02 : Fin 3 → Fin 3) = ![2, 1, 0] := by decide
  have hc1 : (c1 : Fin 3 → Fin 3) = ![1, 2, 0] := by decide
  have hc2 : (c2 : Fin 3 → Fin 3) = ![2, 0, 1] := by decide
  rw [Matrix.permanent, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_three, hs01, hs12, hs02, hc1, hc2]; ring

private lemma permanent_submatrix_ofFinset_singleton {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (a : Fin m) :
    (A.submatrix (ofFinset ({a} : Finset (Fin m)))
      (ofFinset ({a} : Finset (Fin m)))).permanent = A a a := by
  let e : Fin ({a} : Finset (Fin m)).card ≃ Fin 1 := finCongr (Finset.card_singleton a)
  have hsub : A.submatrix (ofFinset ({a} : Finset (Fin m))) (ofFinset ({a} : Finset (Fin m))) =
      (Matrix.of fun (_ _ : Fin 1) ↦ A a a).submatrix e e := by
    ext u v
    have hu := Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({a} : Finset (Fin m)) rfl u)
    have hv := Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({a} : Finset (Fin m)) rfl v)
    simp [Matrix.submatrix_apply, hu, hv]
  rw [hsub, permanent_submatrix_equiv, permanent_fin_one]; simp

private lemma prod_permanent_vec2 {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (S₁ S₂ : Finset (Fin m)) :
    (∏ k : Fin 2, (A.submatrix (ofFinset (![S₁, S₂] k)) (ofFinset (![S₁, S₂] k))).permanent) =
      (A.submatrix (ofFinset S₁) (ofFinset S₁)).permanent *
        (A.submatrix (ofFinset S₂) (ofFinset S₂)).permanent := by
  rw [Fin.prod_univ_two]; rfl

/-- First `n = 3` normalized permanent difference
`per(x_{12,12}) x_{3,3} / (2! 1!) - per(x) / 3!` in `ℚ[x]`. -/
noncomputable def diff121233 : MvPolynomial (Fin 3 × Fin 3) ℚ :=
  normalizedPermDiffPoly ![(({0, 1} : Finset (Fin 3))), {2}]
theorem diff121233_def :
    diff121233 = normalizedPermDiffPoly ![(({0, 1} : Finset (Fin 3))), {2}] := by rfl
@[simp, grind =] theorem evalMatrix_diff121233 {S : Type*} [CommRing S] [Algebra ℚ S]
    (A : Matrix (Fin 3) (Fin 3) S) :
    evalMatrix A diff121233 =
      algebraMap ℚ S (1 / 2) * ((A 0 0 * A 1 1 + A 0 1 * A 1 0) * A 2 2) -
        algebraMap ℚ S (1 / 6) * A.permanent := by
  rw [diff121233_def, evalMatrix_normalizedPermDiffPoly, Fin.prod_univ_two, prod_permanent_vec2,
    permanent_submatrix_ofFinset_pair A {0, 1} (by decide) (a := 0) (b := 1)
      (by decide) (by decide) (by decide), permanent_submatrix_ofFinset_singleton A 2]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc1 : (({0, 1} : Finset (Fin 3))).card = 2 := by decide
  have hc2 : (({2} : Finset (Fin 3))).card = 1 := by decide
  rw [hc1, hc2]; norm_num

/-- Second `n = 3` normalized permanent difference
`per(x_{23,23}) x_{1,1} / (2! 1!) - per(x) / 3!` in `ℚ[x]`. -/
noncomputable def diff232311 : MvPolynomial (Fin 3 × Fin 3) ℚ :=
  normalizedPermDiffPoly ![(({1, 2} : Finset (Fin 3))), {0}]
theorem diff232311_def :
    diff232311 = normalizedPermDiffPoly ![(({1, 2} : Finset (Fin 3))), {0}] := by rfl
@[simp, grind =] theorem evalMatrix_diff232311 {S : Type*} [CommRing S] [Algebra ℚ S]
    (A : Matrix (Fin 3) (Fin 3) S) :
    evalMatrix A diff232311 =
      algebraMap ℚ S (1 / 2) * ((A 1 1 * A 2 2 + A 1 2 * A 2 1) * A 0 0) -
        algebraMap ℚ S (1 / 6) * A.permanent := by
  rw [diff232311_def, evalMatrix_normalizedPermDiffPoly, Fin.prod_univ_two, prod_permanent_vec2,
    permanent_submatrix_ofFinset_pair A {1, 2} (by decide) (a := 1) (b := 2)
      (by decide) (by decide) (by decide), permanent_submatrix_ofFinset_singleton A 0]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc1 : (({1, 2} : Finset (Fin 3))).card = 2 := by decide
  have hc2 : (({0} : Finset (Fin 3))).card = 1 := by decide
  rw [hc1, hc2]; norm_num

/-- Third `n = 3` normalized permanent difference
`per(x_{13,13}) x_{2,2} / (2! 1!) - per(x) / 3!` in `ℚ[x]`. -/
noncomputable def diff131322 : MvPolynomial (Fin 3 × Fin 3) ℚ :=
  normalizedPermDiffPoly ![(({0, 2} : Finset (Fin 3))), {1}]
theorem diff131322_def :
    diff131322 = normalizedPermDiffPoly ![(({0, 2} : Finset (Fin 3))), {1}] := by rfl
@[simp, grind =] theorem evalMatrix_diff131322 {S : Type*} [CommRing S] [Algebra ℚ S]
    (A : Matrix (Fin 3) (Fin 3) S) :
    evalMatrix A diff131322 =
      algebraMap ℚ S (1 / 2) * ((A 0 0 * A 2 2 + A 0 2 * A 2 0) * A 1 1) -
        algebraMap ℚ S (1 / 6) * A.permanent := by
  rw [diff131322_def, evalMatrix_normalizedPermDiffPoly, Fin.prod_univ_two, prod_permanent_vec2,
    permanent_submatrix_ofFinset_pair A {0, 2} (by decide) (a := 0) (b := 2)
      (by decide) (by decide) (by decide), permanent_submatrix_ofFinset_singleton A 1]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc1 : (({0, 2} : Finset (Fin 3))).card = 2 := by decide
  have hc2 : (({1} : Finset (Fin 3))).card = 1 := by decide
  rw [hc1, hc2]; norm_num

/-- Explicit minor-product decomposition in `ℤ[x]`: `3 * per(x_{12,12}) * x_{3,3} - per(x)` equals
a sum of four products of `1 × 1` and `2 × 2` matrix minors. -/
theorem three_mul_perm12_sub_permanent_eq_minors :
    3 * principalPermProdPoly ℤ ![(({0, 1} : Finset (Fin 3))), {2}] -
        (indeterminateMatrix ℤ 3).permanent =
      MvPolynomial.X (0, 0) * ((indeterminateMatrix ℤ 3).submatrix ![1, 2] ![1, 2]).det +
        MvPolynomial.X (1, 1) * ((indeterminateMatrix ℤ 3).submatrix ![0, 2] ![0, 2]).det +
        MvPolynomial.X (0, 1) * ((indeterminateMatrix ℤ 3).submatrix ![1, 2] ![0, 2]).det +
        MvPolynomial.X (1, 0) * ((indeterminateMatrix ℤ 3).submatrix ![0, 2] ![1, 2]).det := by
  rw [principalPermProdPoly_def, prod_permanent_vec2,
    permanent_submatrix_ofFinset_pair (indeterminateMatrix ℤ 3) {0, 1} (by decide)
      (a := 0) (b := 1) (by decide) (by decide) (by decide),
    permanent_submatrix_ofFinset_singleton (indeterminateMatrix ℤ 3) 2, permanent_fin_three]
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, indeterminateMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Explicit minor-product decomposition in `ℤ[x]`: `3 * per(x_{23,23}) * x_{1,1} - per(x)` equals
a sum of four products of `1 × 1` and `2 × 2` matrix minors. -/
theorem three_mul_perm23_sub_permanent_eq_minors :
    3 * principalPermProdPoly ℤ ![(({1, 2} : Finset (Fin 3))), {0}] -
        (indeterminateMatrix ℤ 3).permanent =
      MvPolynomial.X (2, 2) * ((indeterminateMatrix ℤ 3).submatrix ![0, 1] ![0, 1]).det +
        MvPolynomial.X (1, 1) * ((indeterminateMatrix ℤ 3).submatrix ![0, 2] ![0, 2]).det +
        MvPolynomial.X (2, 1) * ((indeterminateMatrix ℤ 3).submatrix ![0, 1] ![0, 2]).det +
        MvPolynomial.X (1, 2) * ((indeterminateMatrix ℤ 3).submatrix ![0, 2] ![0, 1]).det := by
  rw [principalPermProdPoly_def, prod_permanent_vec2,
    permanent_submatrix_ofFinset_pair (indeterminateMatrix ℤ 3) {1, 2} (by decide)
      (a := 1) (b := 2) (by decide) (by decide) (by decide),
    permanent_submatrix_ofFinset_singleton (indeterminateMatrix ℤ 3) 0, permanent_fin_three]
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply, indeterminateMatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma normalizedPermDiffPoly_pair_singleton {S : Finset (Fin 3)} (hS : S.card = 2)
    (a : Fin 3) :
    normalizedPermDiffPoly ![S, {a}] =
      MvPolynomial.C (1 / 2 : ℚ) * principalPermProdPoly ℚ ![S, {a}] -
        MvPolynomial.C (1 / 6 : ℚ) * (indeterminateMatrix ℚ 3).permanent := by
  rw [normalizedPermDiffPoly_def, normalizedPrincipalPermProdPoly_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hS, Finset.card_singleton]
  norm_num

private lemma isTotallyNonnegPoly_normalizedPermDiffPoly_of_three_mul {S : Finset (Fin 3)}
    (hS : S.card = 2) (a : Fin 3)
    (hZ : IsTotallyNonnegPoly
      (3 * principalPermProdPoly ℤ ![S, {a}] - (indeterminateMatrix ℤ 3).permanent)) :
    IsTotallyNonnegPoly (normalizedPermDiffPoly ![S, {a}]) := by
  have hrel : normalizedPermDiffPoly ![S, {a}] = MvPolynomial.C (1 / 6 : ℚ) *
      MvPolynomial.map (Int.castRingHom ℚ)
        (3 * principalPermProdPoly ℤ ![S, {a}] - (indeterminateMatrix ℤ 3).permanent) := by
    rw [normalizedPermDiffPoly_pair_singleton hS a, map_sub, map_mul, map_ofNat,
      map_intCast_principalPermProdPoly, map_intCast_indeterminateMatrix_permanent, mul_sub,
      ← mul_assoc, ← map_ofNat MvPolynomial.C 3, ← map_mul]
    norm_num
  rw [hrel]
  exact (isTotallyNonnegPoly_C_of_nonneg (by norm_num)).mul
    ((isTotallyNonnegPoly_map_intCast_iff _).mpr hZ)

private lemma isTotallyNonnegPoly_X_mul_det2 (p : Fin 3 × Fin 3) {r₁ r₂ c₁ c₂ : Fin 3}
    (hr : r₁ < r₂) (hc : c₁ < c₂) :
    IsTotallyNonnegPoly (MvPolynomial.X p *
      ((indeterminateMatrix ℤ 3).submatrix ![r₁, r₂] ![c₁, c₂]).det) :=
  (isTotallyNonnegPoly_X p).mul
    (isTotallyNonnegPoly_det_submatrix (strictMono_vec2 hr) (strictMono_vec2 hc))

/-- Total nonnegativity of `diff121233`. -/
theorem isTotallyNonnegPoly_diff121233 : IsTotallyNonnegPoly diff121233 := by
  refine isTotallyNonnegPoly_normalizedPermDiffPoly_of_three_mul (by decide) 2 ?_
  rw [three_mul_perm12_sub_permanent_eq_minors]
  exact (((isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide)).add
    (isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide))).add
    (isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide))).add
    (isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide))

/-- Total nonnegativity of `diff232311`. -/
theorem isTotallyNonnegPoly_diff232311 : IsTotallyNonnegPoly diff232311 := by
  refine isTotallyNonnegPoly_normalizedPermDiffPoly_of_three_mul (by decide) 0 ?_
  rw [three_mul_perm23_sub_permanent_eq_minors]
  exact (((isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide)).add
    (isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide))).add
    (isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide))).add
    (isTotallyNonnegPoly_X_mul_det2 _ (by decide) (by decide))

/-- The `3 × 3` totally nonnegative witness matrix `[[1, 1, 0], [1, 1, 1], [1, 1, 1]]` at which
`diff131322` takes a negative value. -/
def counterexampleMatrix131322 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 1, 0], ![1, 1, 1], ![1, 1, 1]]
theorem counterexampleMatrix131322_def :
    counterexampleMatrix131322 = Matrix.of ![![1, 1, 0], ![1, 1, 1], ![1, 1, 1]] := by rfl

private lemma strictMono_fin_two_fin_three {f : Fin 2 → Fin 3} (hf : StrictMono f) :
    f = ![0, 1] ∨ f = ![0, 2] ∨ f = ![1, 2] := by
  have h01 : f 0 < f 1 := hf (by decide : (0 : Fin 2) < 1)
  generalize h0 : f 0 = a at h01; generalize h1 : f 1 = b at h01
  fin_cases a <;> fin_cases b
  · exact (lt_irrefl _ h01).elim
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd h01 (by decide)
  · exact (lt_irrefl _ h01).elim
  · right; right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd h01 (by decide)
  · exact absurd h01 (by decide)
  · exact (lt_irrefl _ h01).elim

/-- `counterexampleMatrix131322` is totally nonnegative. -/
theorem isTotallyNonneg_counterexampleMatrix131322 :
    counterexampleMatrix131322.IsTotallyNonneg := by
  intro k rows cols hrows hcols
  have hk : k ≤ 3 := by simpa using Fintype.card_le_of_injective rows hrows.injective
  interval_cases k
  · simp
  · rw [Matrix.det_unique]; change 0 ≤ counterexampleMatrix131322 (rows 0) (cols 0)
    generalize rows 0 = r; generalize cols 0 = c
    fin_cases r <;> fin_cases c <;> norm_num [counterexampleMatrix131322]
  · rw [Matrix.det_fin_two]
    rcases strictMono_fin_two_fin_three hrows with rfl | rfl | rfl <;>
      rcases strictMono_fin_two_fin_three hcols with rfl | rfl | rfl <;>
      norm_num [counterexampleMatrix131322, Matrix.submatrix_apply]
  · have hr : rows = id := (Finset.orderEmbOfFin_unique (s := Finset.univ) (Finset.card_fin 3)
        (fun x ↦ Finset.mem_univ (rows x)) hrows).trans
      (Finset.orderEmbOfFin_unique (Finset.card_fin 3) (fun x ↦ Finset.mem_univ x)
        strictMono_id).symm
    have hc : cols = id := (Finset.orderEmbOfFin_unique (s := Finset.univ) (Finset.card_fin 3)
        (fun x ↦ Finset.mem_univ (cols x)) hcols).trans
      (Finset.orderEmbOfFin_unique (Finset.card_fin 3) (fun x ↦ Finset.mem_univ x)
        strictMono_id).symm
    rw [hr, hc, Matrix.submatrix_id_id, Matrix.det_fin_three]
    norm_num [counterexampleMatrix131322]

/-- Evaluating `diff131322` at `counterexampleMatrix131322` yields `-1 / 6`. -/
theorem evalMatrix_counterexampleMatrix131322_diff131322 :
    evalMatrix counterexampleMatrix131322 diff131322 = -1 / 6 := by
  rw [evalMatrix_diff131322, permanent_fin_three]; norm_num [counterexampleMatrix131322]

/-- `diff131322` is not totally nonnegative. -/
theorem not_isTotallyNonnegPoly_diff131322 : ¬ IsTotallyNonnegPoly diff131322 := by
  intro h
  have hev := (isTotallyNonnegPoly_iff _).mp h counterexampleMatrix131322
    isTotallyNonneg_counterexampleMatrix131322
  rw [evalMatrix_counterexampleMatrix131322_diff131322] at hev; norm_num at hev

/-- There exists a set partition `I` of `Fin n` such that `normalizedPermDiffPoly I` is not
totally nonnegative. -/
theorem exists_not_isTotallyNonnegPoly_normalizedPermDiffPoly :
    ∃ (n r : ℕ) (I : Fin r → Finset (Fin n)),
      (Pairwise fun a b ↦ Disjoint (I a) (I b)) ∧
        Finset.univ.biUnion I = Finset.univ ∧
        ¬ IsTotallyNonnegPoly (normalizedPermDiffPoly I) := by
  refine ⟨3, 2, ![(({0, 2} : Finset (Fin 3))), {1}], ?_, by decide,
    not_isTotallyNonnegPoly_diff131322⟩
  intro a b hab; fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide

/-- Explicit enumeration of the three ordered set partitions of `Fin 3` of shape `![2, 1]`. -/
theorem orderedSetPartitions_three_two_one :
    orderedSetPartitions 3 ![2, 1] =
      {![(({0, 1} : Finset (Fin 3))), {2}],
       ![(({1, 2} : Finset (Fin 3))), {0}],
       ![(({0, 2} : Finset (Fin 3))), {1}]} := by
  let S : Finset (Fin 2 → Finset (Fin 3)) :=
    {![(({0, 1} : Finset (Fin 3))), {2}], ![(({1, 2} : Finset (Fin 3))), {0}],
     ![(({0, 2} : Finset (Fin 3))), {1}]}
  refine (Finset.eq_of_subset_of_card_le (s := S) (fun I hI ↦ ?_) ?_).symm
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl <;>
      refine mem_orderedSetPartitions.mpr
        ⟨fun a b hab ↦ by fin_cases a <;> fin_cases b <;> first | exact (hab rfl).elim | decide,
         by decide, fun k ↦ by fin_cases k <;> decide⟩
  · have hcard := card_orderedSetPartitions 3 ![2, 1] (by decide)
    have hmult : Nat.multinomial Finset.univ ![2, 1] = 3 := by
      rw [Nat.multinomial_univ_two]; norm_num
    have hS : S.card = 3 := by decide
    omega

/-- Twice the sum of the three `n = 3` differences equals `avgMinusPermPoly 3 ![2, 1]`. -/
theorem two_mul_sum_diffs_eq_avgMinusPermPoly :
    2 * (diff121233 + diff232311 + diff131322) =
      MvPolynomial.map (Int.castRingHom ℚ) (avgMinusPermPoly 3 ![2, 1]) := by
  rw [avgMinusPermPoly_def, orderedSetPartitions_three_two_one,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    map_sub, map_add, map_add, map_intCast_indeterminateMatrix_permanent,
    map_intCast_principalPermProdPoly, map_intCast_principalPermProdPoly,
    map_intCast_principalPermProdPoly, diff121233_def, diff232311_def, diff131322_def,
    normalizedPermDiffPoly_pair_singleton (by decide) 2,
    normalizedPermDiffPoly_pair_singleton (by decide) 0,
    normalizedPermDiffPoly_pair_singleton (by decide) 1]
  have h2_12 : (2 : MvPolynomial (Fin 3 × Fin 3) ℚ) * MvPolynomial.C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
  have h6_16 : (6 : MvPolynomial (Fin 3 × Fin 3) ℚ) * MvPolynomial.C (1 / 6 : ℚ) = 1 := by
    rw [← map_ofNat MvPolynomial.C 6, ← map_mul]; norm_num
  calc
    2 * (MvPolynomial.C (1 / 2) * principalPermProdPoly ℚ ![{0, 1}, {2}] -
          MvPolynomial.C (1 / 6) * (indeterminateMatrix ℚ 3).permanent +
        (MvPolynomial.C (1 / 2) * principalPermProdPoly ℚ ![{1, 2}, {0}] -
          MvPolynomial.C (1 / 6) * (indeterminateMatrix ℚ 3).permanent) +
        (MvPolynomial.C (1 / 2) * principalPermProdPoly ℚ ![{0, 2}, {1}] -
          MvPolynomial.C (1 / 6) * (indeterminateMatrix ℚ 3).permanent))
      = (2 * MvPolynomial.C (1 / 2)) * principalPermProdPoly ℚ ![{0, 1}, {2}] +
          (2 * MvPolynomial.C (1 / 2)) * principalPermProdPoly ℚ ![{1, 2}, {0}] +
          (2 * MvPolynomial.C (1 / 2)) * principalPermProdPoly ℚ ![{0, 2}, {1}] -
          (6 * MvPolynomial.C (1 / 6)) * (indeterminateMatrix ℚ 3).permanent := by ring
    _ = _ := by rw [h2_12, h6_16]; ring

/-- Explicit monomial formula: `avgMinusPermPoly 3 ![2, 1]` equals
`2 x_{1,1} x_{2,2} x_{3,3} - x_{1,2} x_{2,3} x_{3,1} - x_{1,3} x_{2,1} x_{3,2}`. -/
theorem avgMinusPermPoly_three_two_one_eq :
    avgMinusPermPoly 3 ![2, 1] =
      2 * (MvPolynomial.X (0, 0) * MvPolynomial.X (1, 1) * MvPolynomial.X (2, 2)) -
        MvPolynomial.X (0, 1) * MvPolynomial.X (1, 2) * MvPolynomial.X (2, 0) -
        MvPolynomial.X (0, 2) * MvPolynomial.X (1, 0) * MvPolynomial.X (2, 1) := by
  rw [avgMinusPermPoly_def, orderedSetPartitions_three_two_one,
    Finset.sum_insert (by decide), Finset.sum_pair (by decide),
    principalPermProdPoly_def, principalPermProdPoly_def, principalPermProdPoly_def,
    prod_permanent_vec2, prod_permanent_vec2, prod_permanent_vec2,
    permanent_submatrix_ofFinset_pair (indeterminateMatrix ℤ 3) {0, 1} (by decide)
      (a := 0) (b := 1) (by decide) (by decide) (by decide),
    permanent_submatrix_ofFinset_singleton (indeterminateMatrix ℤ 3) 2,
    permanent_submatrix_ofFinset_pair (indeterminateMatrix ℤ 3) {1, 2} (by decide)
      (a := 1) (b := 2) (by decide) (by decide) (by decide),
    permanent_submatrix_ofFinset_singleton (indeterminateMatrix ℤ 3) 0,
    permanent_submatrix_ofFinset_pair (indeterminateMatrix ℤ 3) {0, 2} (by decide)
      (a := 0) (b := 2) (by decide) (by decide) (by decide),
    permanent_submatrix_ofFinset_singleton (indeterminateMatrix ℤ 3) 1, permanent_fin_three]
  simp only [indeterminateMatrix_apply]; ring

/-- Bruhat monomial decomposition: `avgMinusPermPoly 3 ![2, 1]` splits as
`(x^{e, e} - x^{e, c₁}) + (x^{e, e} - x^{e, c₂})` for the two `3`-cycles
`c₁ = (0 1)(1 2)` and `c₂ = (1 2)(0 1)` in `Equiv.Perm (Fin 3)`. -/
theorem avgMinusPermPoly_three_two_one_eq_diagPermMonomial_sub :
    avgMinusPermPoly 3 ![2, 1] =
      (diagPermMonomial ℤ 1 1 - diagPermMonomial ℤ 1 (Equiv.swap 0 1 * Equiv.swap 1 2)) +
        (diagPermMonomial ℤ 1 1 - diagPermMonomial ℤ 1 (Equiv.swap 1 2 * Equiv.swap 0 1)) := by
  let c1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  let c2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 1
  have hc1 : (c1 : Fin 3 → Fin 3) = ![1, 2, 0] := by decide
  have hc2 : (c2 : Fin 3 → Fin 3) = ![2, 0, 1] := by decide
  rw [avgMinusPermPoly_three_two_one_eq, diagPermMonomial_def, diagPermMonomial_def,
    diagPermMonomial_def, permMonomial_def, permMonomial_def, permMonomial_def]
  change _ = (∏ k : Fin 3, MvPolynomial.X (k, k) - ∏ k : Fin 3, MvPolynomial.X (k, c1 k)) +
    (∏ k : Fin 3, MvPolynomial.X (k, k) - ∏ k : Fin 3, MvPolynomial.X (k, c2 k))
  simp [Fin.prod_univ_three, hc1, hc2]; ring

/-- Total nonnegativity of `avgMinusPermPoly 3 ![2, 1]`, proved via strong Bruhat order on
`Equiv.Perm (Fin 3)`. -/
theorem isTotallyNonnegPoly_avgMinusPermPoly_three_two_one :
    IsTotallyNonnegPoly (avgMinusPermPoly 3 ![2, 1]) := by
  rw [avgMinusPermPoly_three_two_one_eq_diagPermMonomial_sub]
  exact ((isTotallyNonnegPoly_diagPermMonomial_sub_iff 1 _).mpr
      ((TauCeti.permCoxeterSystem 3).one_bruhatLE _)).add
    ((isTotallyNonnegPoly_diagPermMonomial_sub_iff 1 _).mpr
      ((TauCeti.permCoxeterSystem 3).one_bruhatLE _))

/-- Total nonnegativity of `2 * (diff121233 + diff232311 + diff131322)`. -/
theorem isTotallyNonnegPoly_two_mul_sum_diffs :
    IsTotallyNonnegPoly (2 * (diff121233 + diff232311 + diff131322)) := by
  rw [two_mul_sum_diffs_eq_avgMinusPermPoly, isTotallyNonnegPoly_map_intCast_iff]
  exact isTotallyNonnegPoly_avgMinusPermPoly_three_two_one

end Papers.arxiv_2406_00963
