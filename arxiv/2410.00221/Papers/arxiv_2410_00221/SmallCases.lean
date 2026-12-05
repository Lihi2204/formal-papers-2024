module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarif Ahsan, Xiran Liu, Noah A. Rosenberg,
   "Combinatorics of a dissimilarity measure for pairs of draws from discrete probability
   vectors on finite sets of objects", arXiv:2410.00221, https://arxiv.org/abs/2410.00221.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2410_00221.CompressedProbabilities
public import Papers.arxiv_2410_00221.Enumeration
public import Papers.arxiv_2410_00221.StateProbabilities

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Explicit Enumeration, Matrices, Dissimilarities, and Probabilities for $K = 2$ and $K = 3$

This module formalizes Table 3 (`\label{tab:3prob-combs-k2}`, $K = 2, I \ge 4$, 7 identity
states) and Table 4 (`\label{tab:4prob-combs-k3}`, $K = 3, I \ge 6$, 21 identity states) of
Zarif Ahsan, Xiran Liu, and Noah A. Rosenberg, *Combinatorics of a dissimilarity measure for
pairs of draws from discrete probability vectors on finite sets of objects* (`arXiv:2410.00221`).

## Main declarations

* `Papers.arxiv_2410_00221.mkMatrix3`,
  `Papers.arxiv_2410_00221.table3BaseDrawPair`,
  `Papers.arxiv_2410_00221.table3DrawPair`,
  `Papers.arxiv_2410_00221.table3_state_bijective`,
  `Papers.arxiv_2410_00221.table3_dissimilarities`,
  `Papers.arxiv_2410_00221.table3_matrices`,
  `Papers.arxiv_2410_00221.table3_probabilities`: complete enumeration of $\mathcal{C}_I^2$
  for $I \ge 4$, together with all 7 multiplicity matrices $M$, dissimilarities $\mathcal{D}$,
  and identity-state probabilities in Table 3.
* `Papers.arxiv_2410_00221.mkMatrix4`,
  `Papers.arxiv_2410_00221.table4BaseDrawPair`,
  `Papers.arxiv_2410_00221.table4DrawPair`,
  `Papers.arxiv_2410_00221.table4_state_bijective`,
  `Papers.arxiv_2410_00221.table4_dissimilarities`,
  `Papers.arxiv_2410_00221.table4_matrices`,
  `Papers.arxiv_2410_00221.table4_probabilities`: complete enumeration of $\mathcal{C}_I^3$
  for $I \ge 6$, together with all 21 multiplicity matrices $M$, dissimilarities $\mathcal{D}$,
  and repaired identity-state probabilities in Table 4.
* `Papers.arxiv_2410_00221.erratum_table4_caption_card`,
  `Papers.arxiv_2410_00221.erratum_table4_case13_counterexample`,
  `Papers.arxiv_2410_00221.erratum_table4_case20_counterexample`: explicit counterexamples
  for the Table 4 caption ($K = 2, I \ge 4$ vs. $K = 3, I \ge 6$) and Case 13 and Case 20 formulas.

## Source correspondence

* `main-arxivVersion.tex`:
  * Table `\label{tab:3prob-combs-k2}` (Cases 1–7 for $K = 2, I \ge 4$, lines 265–275)
  * Table `\label{tab:4prob-combs-k3}` (Cases 1–21 for $K = 3, I \ge 6$, lines 302–327)

## Formalization Notes

* In Table 4, the caption (line 302) prints `for $K=2$, $I \geq 4$`
  instead of `for $K=3$, $I \geq 6$`.
* In Table 4, Case 12 (line 317), $\mathbf{g}_1 \sim \mathbf{g}_2$ while
  $M(\hat{\mathbf{g}})^T \ne M(\hat{\mathbf{g}})$; Table 4 lists the true coefficient $9$ rather
  than the value $9/2$ that would result from literal Theorem 3.1.
* In Table 4, Case 13 (line 318), the source prints
  $9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4}^I (p_{i_1}^2 p_{i_2} q_{i_2} q_{i_3} q_{i_4} +
  p_{i_2} p_{i_3} p_{i_4} q_{i_1}^2 q_{i_2}^2)$, with index/exponent typos ($q_{i_2}$ instead of
  $q_{i_1}$ in the first term, and $p_{i_2}$ instead of $p_{i_1}$ and $q_{i_2}^2$ instead of
  $q_{i_2}$ in the second term); the true probability is
  $9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4}^I (p_{i_1}^2 p_{i_2} q_{i_1} q_{i_3} q_{i_4} +
  p_{i_1} p_{i_3} p_{i_4} q_{i_1}^2 q_{i_2})$.
* In Table 4, Case 20 (line 325), the source prints
  $9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4 \ne i_5}^I p_{i_1} p_{i_2} p_{i_3} q_{i_1} p_{i_4} p_{i_5}$,
  with $p_{i_4} p_{i_5}$ instead of $q_{i_4} q_{i_5}$; the true probability is
  $9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4 \ne i_5}^I p_{i_1} p_{i_2} p_{i_3} q_{i_1} q_{i_4} q_{i_5}$.
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2410_00221

/-! ### 1. Table 3: Enumeration, Matrices, and Probabilities for $K = 2, I \ge 4$ -/

section Table3

/-- Construct a $3 \times 3$ multiplicity matrix in `MultiplicityMatrix 2 I` from its 9 entries. -/
def mkMatrix3 {I : ℕ} (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℕ)
    (hsum : m00 + m01 + m02 + m10 + m11 + m12 + m20 + m21 + m22 = I)
    (hrow : m10 + m11 + m12 + 2 * (m20 + m21 + m22) = 2)
    (hcol : m01 + m11 + m21 + 2 * (m02 + m12 + m22) = 2) : MultiplicityMatrix 2 I where
  entry
    | 0, 0 => m00 | 0, 1 => m01 | 0, 2 => m02
    | 1, 0 => m10 | 1, 1 => m11 | 1, 2 => m12
    | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => m22
  sum_eq := by
    simp only [Nat.reduceAdd, Fin.sum_univ_three]
    omega
  row_weighted_sum := by
    simp only [Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  col_weighted_sum := by
    simp only [Nat.reduceAdd, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega

/-- Canonical 4-object ordered draw pairs representing the 7 identity states of Table 3 ($K = 2$).
-/
def table3BaseDrawPair : Fin 7 → OrderedDraw 4 2 × OrderedDraw 4 2
  | 0 => (⟨![0, 0]⟩, ⟨![0, 0]⟩)
  | 1 => (⟨![0, 0]⟩, ⟨![0, 1]⟩)
  | 2 => (⟨![0, 0]⟩, ⟨![1, 1]⟩)
  | 3 => (⟨![0, 0]⟩, ⟨![1, 2]⟩)
  | 4 => (⟨![0, 1]⟩, ⟨![0, 1]⟩)
  | 5 => (⟨![0, 1]⟩, ⟨![0, 2]⟩)
  | 6 => (⟨![0, 1]⟩, ⟨![2, 3]⟩)

/-- Representative pairs $(G_1, G_2) \in \mathcal{G}_I^2 \times \mathcal{G}_I^2$ for all 7
identity states in Table 3 when $I \ge 4$. -/
def table3DrawPair (c : Fin 7) {I : ℕ} (hI : 4 ≤ I) : UnorderedDraw I 2 × UnorderedDraw I 2 :=
  liftDrawPair hI (table3BaseDrawPair c)

private lemma liftMatrix3_eq {I : ℕ} (hI : 4 ≤ I) (c : Fin 7)
    (m00 m01 m02 m10 m11 m12 m20 m21 m22 : ℕ)
    (hsum : m00 + m01 + m02 + m10 + m11 + m12 + m20 + m21 + m22 = I)
    (hrow : m10 + m11 + m12 + 2 * (m20 + m21 + m22) = 2)
    (hcol : m01 + m11 + m21 + 2 * (m02 + m12 + m22) = 2)
    (m00₀ : ℕ) (hm00 : m00 = m00₀ + (I - 4))
    (hsum₀ : m00₀ + m01 + m02 + m10 + m11 + m12 + m20 + m21 + m22 = 4)
    (hbase : toMultiplicityMatrix (orderedDrawCount (table3BaseDrawPair c).1,
      orderedDrawCount (table3BaseDrawPair c).2) =
      mkMatrix3 m00₀ m01 m02 m10 m11 m12 m20 m21 m22 hsum₀ hrow hcol) :
    toMultiplicityMatrix (countVec (table3DrawPair c hI).1, countVec (table3DrawPair c hI).2) =
      mkMatrix3 m00 m01 m02 m10 m11 m12 m20 m21 m22 hsum hrow hcol := by
  ext a b
  rw [table3DrawPair, liftDrawPair_apply, toMultiplicityMatrix_liftDraw_entry, hbase]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    dsimp only [mkMatrix3]
    exact hm00.symm
  · simp only [hab, ↓reduceIte, add_zero]
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b <;> first | exact absurd ⟨rfl, rfl⟩ hab | rfl

private lemma table3_diss_case {I : ℕ} (hI : 4 ≤ I) (c : Fin 7) (m : ℕ) (r : ℝ)
    (hm : (∑ i : Fin 2, ∑ j : Fin 2,
      if (table3BaseDrawPair c).1 i = (table3BaseDrawPair c).2 j then 1 else 0) = m)
    (hr : (1 : ℝ) - (m : ℝ) / 4 = r) :
    dissimilarity (table3DrawPair c hI).1 (table3DrawPair c hI).2 = r := by
  rw [table3DrawPair, liftDrawPair_apply, dissimilarity_liftDraw, dissimilarity_toUnorderedDraw,
    dissimilarityOrd_def]
  have hcast :
      (∑ i : Fin 2, ∑ j : Fin 2,
        if (table3BaseDrawPair c).1 i = (table3BaseDrawPair c).2 j then (1 : ℝ) else 0) =
        (m : ℝ) := by
    rw [← hm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hcast, ← hr]
  norm_num

private lemma eval_table3_asymm {I N : ℕ} (hI : 4 ≤ I) (hN : N ≤ 4)
    (p q : Fin I → ℝ) (c : Fin 7)
    (hfirst₀ : ∀ j : Fin 4,
      (orderedDrawCount (table3BaseDrawPair c).1).count j ≠ 0 ∨
        (orderedDrawCount (table3BaseDrawPair c).2).count j ≠ 0 ↔ j.val < N)
    (a b : Fin N → ℕ)
    (ha : (fun j : Fin N =>
      (orderedDrawCount (table3BaseDrawPair c).1).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = a)
    (hb : (fun j : Fin N =>
      (orderedDrawCount (table3BaseDrawPair c).2).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = b)
    (num den : ℕ)
    (hnum : statePrefactorNum (table3BaseDrawPair c).1 (table3BaseDrawPair c).2 = num)
    (hden : statePrefactorDen (table3BaseDrawPair c).1 (table3BaseDrawPair c).2 = den)
    (coeff : ℝ) (hc : (num : ℝ) / (den : ℝ) = coeff) (rhs : ℝ)
    (hrhs : distinctTupleSum (fun ι : Fin N → Fin I =>
      tupleMonomial p q a b ι + tupleMonomial p q b a ι) = rhs) :
    identityStateProb p q (toIdentityState (table3DrawPair c hI)) = coeff * rhs :=
  eval_asymm_tuple hI hN p q (table3BaseDrawPair c).1 (table3BaseDrawPair c).2
    hfirst₀ a b ha hb num den hnum hden coeff hc rhs hrhs

private lemma eval_table3_symm {I N : ℕ} (hI : 4 ≤ I) (hN : N ≤ 4)
    (p q : Fin I → ℝ) (c : Fin 7)
    (hfirst₀ : ∀ j : Fin 4,
      (orderedDrawCount (table3BaseDrawPair c).1).count j ≠ 0 ∨
        (orderedDrawCount (table3BaseDrawPair c).2).count j ≠ 0 ↔ j.val < N)
    (a b : Fin N → ℕ)
    (ha : (fun j : Fin N =>
      (orderedDrawCount (table3BaseDrawPair c).1).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = a)
    (hb : (fun j : Fin N =>
      (orderedDrawCount (table3BaseDrawPair c).2).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = b)
    (π : Equiv.Perm (Fin N)) (hπ : ∀ j : Fin N, b j = a (π j) ∧ a j = b (π j))
    (num den : ℕ)
    (hnum : statePrefactorNum (table3BaseDrawPair c).1 (table3BaseDrawPair c).2 = num)
    (hden : statePrefactorDen (table3BaseDrawPair c).1 (table3BaseDrawPair c).2 = den)
    (coeff : ℝ) (hc : 2 * ((num : ℝ) / (den : ℝ)) = coeff) (rhs : ℝ)
    (hrhs : distinctTupleSum (tupleMonomial p q a b) = rhs) :
    identityStateProb p q (toIdentityState (table3DrawPair c hI)) = coeff * rhs :=
  eval_symm_tuple hI hN p q (table3BaseDrawPair c).1 (table3BaseDrawPair c).2
    hfirst₀ a b ha hb π hπ num den hnum hden coeff hc rhs hrhs

/-- Complete enumeration of $\mathcal{C}_I^2$ for $I \ge 4$: the 7 pairs `table3DrawPair c hI`
map bijectively onto `IdentityState I 2`. -/
theorem table3_state_bijective {I : ℕ} (hI : 4 ≤ I) :
    Function.Bijective (fun c : Fin 7 => toIdentityState (table3DrawPair c hI)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · refine eq_of_toIdentityState_liftDrawPair hI table3BaseDrawPair fun c₁ c₂ h => ?_
    revert c₁ c₂ h
    decide
  · simp [card_identityState_two_mul_le_k2 hI]

/-- Exact dissimilarities $\mathcal{D}$ for all 7 cases in Table 3 ($K = 2, I \ge 4$):
$0, 1/2, 1, 1, 1/2, 3/4, 1$. -/
theorem table3_dissimilarities {I : ℕ} (hI : 4 ≤ I) :
    dissimilarity (table3DrawPair 0 hI).1 (table3DrawPair 0 hI).2 = 0 ∧
    dissimilarity (table3DrawPair 1 hI).1 (table3DrawPair 1 hI).2 = 1 / 2 ∧
    dissimilarity (table3DrawPair 2 hI).1 (table3DrawPair 2 hI).2 = 1 ∧
    dissimilarity (table3DrawPair 3 hI).1 (table3DrawPair 3 hI).2 = 1 ∧
    dissimilarity (table3DrawPair 4 hI).1 (table3DrawPair 4 hI).2 = 1 / 2 ∧
    dissimilarity (table3DrawPair 5 hI).1 (table3DrawPair 5 hI).2 = 3 / 4 ∧
    dissimilarity (table3DrawPair 6 hI).1 (table3DrawPair 6 hI).2 = 1 :=
  ⟨table3_diss_case hI 0 4 0       (by decide) (by norm_num),
   table3_diss_case hI 1 2 (1 / 2) (by decide) (by norm_num),
   table3_diss_case hI 2 0 1       (by decide) (by norm_num),
   table3_diss_case hI 3 0 1       (by decide) (by norm_num),
   table3_diss_case hI 4 2 (1 / 2) (by decide) (by norm_num),
   table3_diss_case hI 5 1 (3 / 4) (by decide) (by norm_num),
   table3_diss_case hI 6 0 1       (by decide) (by norm_num)⟩

/-- Exact $3 \times 3$ multiplicity matrices $M$ for all 7 cases in Table 3 ($K = 2, I \ge 4$). -/
theorem table3_matrices {I : ℕ} (hI : 4 ≤ I) :
    toMultiplicityMatrix (countVec (table3DrawPair 0 hI).1, countVec (table3DrawPair 0 hI).2) =
      mkMatrix3 (I - 1) 0 0 0 0 0 0 0 1 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table3DrawPair 1 hI).1, countVec (table3DrawPair 1 hI).2) =
      mkMatrix3 (I - 2) 1 0 0 0 0 0 1 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table3DrawPair 2 hI).1, countVec (table3DrawPair 2 hI).2) =
      mkMatrix3 (I - 2) 0 1 0 0 0 1 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table3DrawPair 3 hI).1, countVec (table3DrawPair 3 hI).2) =
      mkMatrix3 (I - 3) 2 0 0 0 0 1 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table3DrawPair 4 hI).1, countVec (table3DrawPair 4 hI).2) =
      mkMatrix3 (I - 2) 0 0 0 2 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table3DrawPair 5 hI).1, countVec (table3DrawPair 5 hI).2) =
      mkMatrix3 (I - 3) 1 0 1 1 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table3DrawPair 6 hI).1, countVec (table3DrawPair 6 hI).2) =
      mkMatrix3 (I - 4) 2 0 2 0 0 0 0 0 (by omega) rfl rfl :=
  ⟨liftMatrix3_eq hI 0 (I - 1) 0 0 0 0 0 0 0 1 (by omega) rfl rfl 3 (by omega) rfl (by decide),
   liftMatrix3_eq hI 1 (I - 2) 1 0 0 0 0 0 1 0 (by omega) rfl rfl 2 (by omega) rfl (by decide),
   liftMatrix3_eq hI 2 (I - 2) 0 1 0 0 0 1 0 0 (by omega) rfl rfl 2 (by omega) rfl (by decide),
   liftMatrix3_eq hI 3 (I - 3) 2 0 0 0 0 1 0 0 (by omega) rfl rfl 1 (by omega) rfl (by decide),
   liftMatrix3_eq hI 4 (I - 2) 0 0 0 2 0 0 0 0 (by omega) rfl rfl 2 (by omega) rfl (by decide),
   liftMatrix3_eq hI 5 (I - 3) 1 0 1 1 0 0 0 0 (by omega) rfl rfl 1 (by omega) rfl (by decide),
   liftMatrix3_eq hI 6 (I - 4) 2 0 2 0 0 0 0 0 (by omega) rfl rfl 0 (by omega) rfl (by decide)⟩

/-- Exact identity-state probabilities $\mathbb{P}[[\hat{\mathbf{g}}]]$ for all 7 cases in
Table 3 (`\label{tab:3prob-combs-k2}`, $K = 2, I \ge 4$). -/
theorem table3_probabilities {I : ℕ} (hI : 4 ≤ I) (p q : Fin I → ℝ) :
    identityStateProb p q (toIdentityState (table3DrawPair 0 hI)) =
      distinctSum1 (fun i₁ => p i₁ ^ 2 * q i₁ ^ 2) ∧
    identityStateProb p q (toIdentityState (table3DrawPair 1 hI)) =
      2 * distinctSum2 (fun i₁ i₂ => p i₁ ^ 2 * q i₁ * q i₂ + p i₁ * p i₂ * q i₁ ^ 2) ∧
    identityStateProb p q (toIdentityState (table3DrawPair 2 hI)) =
      distinctSum2 (fun i₁ i₂ => p i₁ ^ 2 * q i₂ ^ 2) ∧
    identityStateProb p q (toIdentityState (table3DrawPair 3 hI)) =
      distinctSum3 (fun i₁ i₂ i₃ =>
        p i₁ ^ 2 * q i₂ * q i₃ + p i₂ * p i₃ * q i₁ ^ 2) ∧
    identityStateProb p q (toIdentityState (table3DrawPair 4 hI)) =
      2 * distinctSum2 (fun i₁ i₂ => p i₁ * p i₂ * q i₁ * q i₂) ∧
    identityStateProb p q (toIdentityState (table3DrawPair 5 hI)) =
      4 * distinctSum3 (fun i₁ i₂ i₃ => p i₁ * p i₂ * q i₁ * q i₃) ∧
    identityStateProb p q (toIdentityState (table3DrawPair 6 hI)) =
      distinctSum4 (fun i₁ i₂ i₃ i₄ => p i₁ * p i₂ * q i₃ * q i₄) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← one_mul (distinctSum1 _)]
    refine eval_table3_symm hI (by decide) p q 0 (by decide) ![2] ![2] (by decide)
      (by decide) (1 : Equiv.Perm (Fin 1)) (by decide) 1 2 (by decide) (by decide) 1
      (by norm_num) _ (dsum1_eq fun i₁ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table3_asymm hI (by decide) p q 1 (by decide) ![2, 0] ![1, 1] (by decide)
      (by decide) 2 1 (by decide) (by decide) 2 (by norm_num) _ (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · rw [← one_mul (distinctSum2 _)]
    refine eval_table3_symm hI (by decide) p q 2 (by decide) ![2, 0] ![0, 2] (by decide)
      (by decide) (Equiv.swap 0 1) (by decide) 1 2 (by decide) (by decide) 1 (by norm_num) _
      (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · rw [← one_mul (distinctSum3 _)]
    refine eval_table3_asymm hI (by decide) p q 3 (by decide) ![2, 0, 0] ![0, 1, 1]
      (by decide) (by decide) 2 2 (by decide) (by decide) 1 (by norm_num) _
      (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table3_symm hI (by decide) p q 4 (by decide) ![1, 1] ![1, 1] (by decide)
      (by decide) (1 : Equiv.Perm (Fin 2)) (by decide) 4 4 (by decide) (by decide) 2
      (by norm_num) _ (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table3_symm hI (by decide) p q 5 (by decide) ![1, 1, 0] ![1, 0, 1]
      (by decide) (by decide) (Equiv.swap 1 2) (by decide) 4 2 (by decide) (by decide) 4
      (by norm_num) _ (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · rw [← one_mul (distinctSum4 _)]
    refine eval_table3_symm hI (by decide) p q 6 (by decide) ![1, 1, 0, 0] ![0, 0, 1, 1]
      (by decide) (by decide) (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) 4 8 (by decide)
      (by decide) 1 (by norm_num) _ (dsum4_eq fun i₁ i₂ i₃ i₄ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)

end Table3

/-! ### 2. Table 4: Enumeration, Matrices, and Probabilities for $K = 3, I \ge 6$ -/

section Table4

/-- Construct a $4 \times 4$ multiplicity matrix in `MultiplicityMatrix 3 I` from its 16 entries. -/
def mkMatrix4 {I : ℕ}
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : ℕ)
    (hsum : m00 + m01 + m02 + m03 + m10 + m11 + m12 + m13 +
      m20 + m21 + m22 + m23 + m30 + m31 + m32 + m33 = I)
    (hrow : (m10 + m11 + m12 + m13) + 2 * (m20 + m21 + m22 + m23) +
      3 * (m30 + m31 + m32 + m33) = 3)
    (hcol : (m01 + m11 + m21 + m31) + 2 * (m02 + m12 + m22 + m32) +
      3 * (m03 + m13 + m23 + m33) = 3) : MultiplicityMatrix 3 I where
  entry
    | 0, 0 => m00 | 0, 1 => m01 | 0, 2 => m02 | 0, 3 => m03
    | 1, 0 => m10 | 1, 1 => m11 | 1, 2 => m12 | 1, 3 => m13
    | 2, 0 => m20 | 2, 1 => m21 | 2, 2 => m22 | 2, 3 => m23
    | 3, 0 => m30 | 3, 1 => m31 | 3, 2 => m32 | 3, 3 => m33
  sum_eq := by
    simp only [Nat.reduceAdd, Fin.sum_univ_four]
    omega
  row_weighted_sum := by
    simp only [Nat.reduceAdd, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega
  col_weighted_sum := by
    simp only [Nat.reduceAdd, Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two]
    omega

/-- Canonical 6-object ordered draw pairs representing the 21 identity states of Table 4 ($K = 3$).
-/
def table4BaseDrawPair (c : Fin 21) : OrderedDraw 6 3 × OrderedDraw 6 3 :=
  match c.val with
  | 0  => (⟨![0, 0, 0]⟩, ⟨![0, 0, 0]⟩)
  | 1  => (⟨![0, 0, 0]⟩, ⟨![0, 0, 1]⟩)
  | 2  => (⟨![0, 0, 0]⟩, ⟨![0, 1, 1]⟩)
  | 3  => (⟨![0, 0, 0]⟩, ⟨![0, 1, 2]⟩)
  | 4  => (⟨![0, 0, 0]⟩, ⟨![1, 1, 1]⟩)
  | 5  => (⟨![0, 0, 0]⟩, ⟨![1, 1, 2]⟩)
  | 6  => (⟨![0, 0, 0]⟩, ⟨![1, 2, 3]⟩)
  | 7  => (⟨![0, 0, 1]⟩, ⟨![0, 0, 1]⟩)
  | 8  => (⟨![0, 0, 1]⟩, ⟨![0, 0, 2]⟩)
  | 9  => (⟨![0, 0, 1]⟩, ⟨![0, 1, 1]⟩)
  | 10 => (⟨![0, 0, 1]⟩, ⟨![0, 1, 2]⟩)
  | 11 => (⟨![0, 0, 1]⟩, ⟨![0, 2, 2]⟩)
  | 12 => (⟨![0, 0, 1]⟩, ⟨![0, 2, 3]⟩)
  | 13 => (⟨![0, 0, 1]⟩, ⟨![1, 2, 2]⟩)
  | 14 => (⟨![0, 0, 1]⟩, ⟨![1, 2, 3]⟩)
  | 15 => (⟨![0, 0, 1]⟩, ⟨![2, 2, 3]⟩)
  | 16 => (⟨![0, 0, 1]⟩, ⟨![2, 3, 4]⟩)
  | 17 => (⟨![0, 1, 2]⟩, ⟨![0, 1, 2]⟩)
  | 18 => (⟨![0, 1, 2]⟩, ⟨![0, 1, 3]⟩)
  | 19 => (⟨![0, 1, 2]⟩, ⟨![0, 3, 4]⟩)
  | _  => (⟨![0, 1, 2]⟩, ⟨![3, 4, 5]⟩)

/-- Representative pairs $(G_1, G_2) \in \mathcal{G}_I^3 \times \mathcal{G}_I^3$ for all 21
identity states in Table 4 when $I \ge 6$. -/
def table4DrawPair (c : Fin 21) {I : ℕ} (hI : 6 ≤ I) : UnorderedDraw I 3 × UnorderedDraw I 3 :=
  liftDrawPair hI (table4BaseDrawPair c)

/-- Canonical $4 \times 4$ multiplicity matrices in `MultiplicityMatrix 3 6` for the 21 Table 4
cases. -/
def table4BaseMatrix (c : Fin 21) : MultiplicityMatrix 3 6 :=
  match c.val with
  | 0  => mkMatrix4 5 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 rfl rfl rfl
  | 1  => mkMatrix4 4 1 0 0 0 0 0 0 0 0 0 0 0 0 1 0 rfl rfl rfl
  | 2  => mkMatrix4 4 0 1 0 0 0 0 0 0 0 0 0 0 1 0 0 rfl rfl rfl
  | 3  => mkMatrix4 3 2 0 0 0 0 0 0 0 0 0 0 0 1 0 0 rfl rfl rfl
  | 4  => mkMatrix4 4 0 0 1 0 0 0 0 0 0 0 0 1 0 0 0 rfl rfl rfl
  | 5  => mkMatrix4 3 1 1 0 0 0 0 0 0 0 0 0 1 0 0 0 rfl rfl rfl
  | 6  => mkMatrix4 2 3 0 0 0 0 0 0 0 0 0 0 1 0 0 0 rfl rfl rfl
  | 7  => mkMatrix4 4 0 0 0 0 1 0 0 0 0 1 0 0 0 0 0 rfl rfl rfl
  | 8  => mkMatrix4 3 1 0 0 1 0 0 0 0 0 1 0 0 0 0 0 rfl rfl rfl
  | 9  => mkMatrix4 4 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 rfl rfl rfl
  | 10 => mkMatrix4 3 1 0 0 0 1 0 0 0 1 0 0 0 0 0 0 rfl rfl rfl
  | 11 => mkMatrix4 3 0 1 0 1 0 0 0 0 1 0 0 0 0 0 0 rfl rfl rfl
  | 12 => mkMatrix4 2 2 0 0 1 0 0 0 0 1 0 0 0 0 0 0 rfl rfl rfl
  | 13 => mkMatrix4 3 0 1 0 0 1 0 0 1 0 0 0 0 0 0 0 rfl rfl rfl
  | 14 => mkMatrix4 2 2 0 0 0 1 0 0 1 0 0 0 0 0 0 0 rfl rfl rfl
  | 15 => mkMatrix4 2 1 1 0 1 0 0 0 1 0 0 0 0 0 0 0 rfl rfl rfl
  | 16 => mkMatrix4 1 3 0 0 1 0 0 0 1 0 0 0 0 0 0 0 rfl rfl rfl
  | 17 => mkMatrix4 3 0 0 0 0 3 0 0 0 0 0 0 0 0 0 0 rfl rfl rfl
  | 18 => mkMatrix4 2 1 0 0 1 2 0 0 0 0 0 0 0 0 0 0 rfl rfl rfl
  | 19 => mkMatrix4 1 2 0 0 2 1 0 0 0 0 0 0 0 0 0 0 rfl rfl rfl
  | _  => mkMatrix4 0 3 0 0 3 0 0 0 0 0 0 0 0 0 0 0 rfl rfl rfl

private lemma table4BaseDrawPair_matrix (c : Fin 21) :
    toMultiplicityMatrix (orderedDrawCount (table4BaseDrawPair c).1,
      orderedDrawCount (table4BaseDrawPair c).2) = table4BaseMatrix c := by
  fin_cases c <;> decide

private lemma lm4 {I : ℕ} (hI : 6 ≤ I) (c : Fin 21)
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : ℕ)
    (hsum : m00 + m01 + m02 + m03 + m10 + m11 + m12 + m13 +
      m20 + m21 + m22 + m23 + m30 + m31 + m32 + m33 = I)
    (hrow : (m10 + m11 + m12 + m13) + 2 * (m20 + m21 + m22 + m23) +
      3 * (m30 + m31 + m32 + m33) = 3)
    (hcol : (m01 + m11 + m21 + m31) + 2 * (m02 + m12 + m22 + m32) +
      3 * (m03 + m13 + m23 + m33) = 3)
    (m00₀ : ℕ) (hm00 : m00 = m00₀ + (I - 6))
    (hsum₀ : m00₀ + m01 + m02 + m03 + m10 + m11 + m12 + m13 +
      m20 + m21 + m22 + m23 + m30 + m31 + m32 + m33 = 6)
    (hbase : table4BaseMatrix c =
      mkMatrix4 m00₀ m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33
        hsum₀ hrow hcol) :
    toMultiplicityMatrix (countVec (table4DrawPair c hI).1, countVec (table4DrawPair c hI).2) =
      mkMatrix4 m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33
        hsum hrow hcol := by
  ext a b
  rw [table4DrawPair, liftDrawPair_apply, toMultiplicityMatrix_liftDraw_entry,
    table4BaseDrawPair_matrix c, hbase]
  by_cases hab : a = 0 ∧ b = 0
  · rcases hab with ⟨rfl, rfl⟩
    dsimp only [mkMatrix4]
    exact hm00.symm
  · simp only [hab, ↓reduceIte, add_zero]
    rcases a with ⟨a, ha⟩
    rcases b with ⟨b, hb⟩
    interval_cases a <;> interval_cases b <;> first | exact absurd ⟨rfl, rfl⟩ hab | rfl

private lemma table4_diss_case {I : ℕ} (hI : 6 ≤ I) (c : Fin 21) (m : ℕ) (r : ℝ)
    (hm : (∑ i : Fin 3, ∑ j : Fin 3,
      if (table4BaseDrawPair c).1 i = (table4BaseDrawPair c).2 j then 1 else 0) = m)
    (hr : (1 : ℝ) - (m : ℝ) / 9 = r) :
    dissimilarity (table4DrawPair c hI).1 (table4DrawPair c hI).2 = r := by
  rw [table4DrawPair, liftDrawPair_apply, dissimilarity_liftDraw, dissimilarity_toUnorderedDraw,
    dissimilarityOrd_def]
  have hcast :
      (∑ i : Fin 3, ∑ j : Fin 3,
        if (table4BaseDrawPair c).1 i = (table4BaseDrawPair c).2 j then (1 : ℝ) else 0) =
        (m : ℝ) := by
    rw [← hm]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  rw [hcast, ← hr]
  norm_num

private lemma eval_table4_asymm {I N : ℕ} (hI : 6 ≤ I) (hN : N ≤ 6)
    (p q : Fin I → ℝ) (c : Fin 21)
    (hfirst₀ : ∀ j : Fin 6,
      (orderedDrawCount (table4BaseDrawPair c).1).count j ≠ 0 ∨
        (orderedDrawCount (table4BaseDrawPair c).2).count j ≠ 0 ↔ j.val < N)
    (a b : Fin N → ℕ)
    (ha : (fun j : Fin N =>
      (orderedDrawCount (table4BaseDrawPair c).1).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = a)
    (hb : (fun j : Fin N =>
      (orderedDrawCount (table4BaseDrawPair c).2).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = b)
    (num den : ℕ)
    (hnum : statePrefactorNum (table4BaseDrawPair c).1 (table4BaseDrawPair c).2 = num)
    (hden : statePrefactorDen (table4BaseDrawPair c).1 (table4BaseDrawPair c).2 = den)
    (coeff : ℝ) (hc : (num : ℝ) / (den : ℝ) = coeff) (rhs : ℝ)
    (hrhs : distinctTupleSum (fun ι : Fin N → Fin I =>
      tupleMonomial p q a b ι + tupleMonomial p q b a ι) = rhs) :
    identityStateProb p q (toIdentityState (table4DrawPair c hI)) = coeff * rhs :=
  eval_asymm_tuple hI hN p q (table4BaseDrawPair c).1 (table4BaseDrawPair c).2
    hfirst₀ a b ha hb num den hnum hden coeff hc rhs hrhs

private lemma eval_table4_symm {I N : ℕ} (hI : 6 ≤ I) (hN : N ≤ 6)
    (p q : Fin I → ℝ) (c : Fin 21)
    (hfirst₀ : ∀ j : Fin 6,
      (orderedDrawCount (table4BaseDrawPair c).1).count j ≠ 0 ∨
        (orderedDrawCount (table4BaseDrawPair c).2).count j ≠ 0 ↔ j.val < N)
    (a b : Fin N → ℕ)
    (ha : (fun j : Fin N =>
      (orderedDrawCount (table4BaseDrawPair c).1).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = a)
    (hb : (fun j : Fin N =>
      (orderedDrawCount (table4BaseDrawPair c).2).count ⟨j.val, Nat.lt_of_lt_of_le j.isLt hN⟩) = b)
    (π : Equiv.Perm (Fin N)) (hπ : ∀ j : Fin N, b j = a (π j) ∧ a j = b (π j))
    (num den : ℕ)
    (hnum : statePrefactorNum (table4BaseDrawPair c).1 (table4BaseDrawPair c).2 = num)
    (hden : statePrefactorDen (table4BaseDrawPair c).1 (table4BaseDrawPair c).2 = den)
    (coeff : ℝ) (hc : 2 * ((num : ℝ) / (den : ℝ)) = coeff) (rhs : ℝ)
    (hrhs : distinctTupleSum (tupleMonomial p q a b) = rhs) :
    identityStateProb p q (toIdentityState (table4DrawPair c hI)) = coeff * rhs :=
  eval_symm_tuple hI hN p q (table4BaseDrawPair c).1 (table4BaseDrawPair c).2
    hfirst₀ a b ha hb π hπ num den hnum hden coeff hc rhs hrhs

/-- Complete enumeration of $\mathcal{C}_I^3$ for $I \ge 6$: the 21 pairs `table4DrawPair c hI`
map bijectively onto `IdentityState I 3`. -/
theorem table4_state_bijective {I : ℕ} (hI : 6 ≤ I) :
    Function.Bijective (fun c : Fin 21 => toIdentityState (table4DrawPair c hI)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
  · refine eq_of_toIdentityState_liftDrawPair hI table4BaseDrawPair fun c₁ c₂ h => ?_
    change _ = _ ∨ _ = _ at h
    rw [table4BaseDrawPair_matrix c₁, table4BaseDrawPair_matrix c₂] at h
    revert c₁ c₂ h
    decide
  · simp [card_identityState_two_mul_le_k3 hI]

/-- Exact dissimilarities $\mathcal{D}$ for all 21 cases in Table 4 ($K = 3, I \ge 6$). -/
theorem table4_dissimilarities {I : ℕ} (hI : 6 ≤ I) :
    dissimilarity (table4DrawPair 0 hI).1 (table4DrawPair 0 hI).2 = 0 ∧
    dissimilarity (table4DrawPair 1 hI).1 (table4DrawPair 1 hI).2 = 1 / 3 ∧
    dissimilarity (table4DrawPair 2 hI).1 (table4DrawPair 2 hI).2 = 2 / 3 ∧
    dissimilarity (table4DrawPair 3 hI).1 (table4DrawPair 3 hI).2 = 2 / 3 ∧
    dissimilarity (table4DrawPair 4 hI).1 (table4DrawPair 4 hI).2 = 1 ∧
    dissimilarity (table4DrawPair 5 hI).1 (table4DrawPair 5 hI).2 = 1 ∧
    dissimilarity (table4DrawPair 6 hI).1 (table4DrawPair 6 hI).2 = 1 ∧
    dissimilarity (table4DrawPair 7 hI).1 (table4DrawPair 7 hI).2 = 4 / 9 ∧
    dissimilarity (table4DrawPair 8 hI).1 (table4DrawPair 8 hI).2 = 5 / 9 ∧
    dissimilarity (table4DrawPair 9 hI).1 (table4DrawPair 9 hI).2 = 5 / 9 ∧
    dissimilarity (table4DrawPair 10 hI).1 (table4DrawPair 10 hI).2 = 2 / 3 ∧
    dissimilarity (table4DrawPair 11 hI).1 (table4DrawPair 11 hI).2 = 7 / 9 ∧
    dissimilarity (table4DrawPair 12 hI).1 (table4DrawPair 12 hI).2 = 7 / 9 ∧
    dissimilarity (table4DrawPair 13 hI).1 (table4DrawPair 13 hI).2 = 8 / 9 ∧
    dissimilarity (table4DrawPair 14 hI).1 (table4DrawPair 14 hI).2 = 8 / 9 ∧
    dissimilarity (table4DrawPair 15 hI).1 (table4DrawPair 15 hI).2 = 1 ∧
    dissimilarity (table4DrawPair 16 hI).1 (table4DrawPair 16 hI).2 = 1 ∧
    dissimilarity (table4DrawPair 17 hI).1 (table4DrawPair 17 hI).2 = 2 / 3 ∧
    dissimilarity (table4DrawPair 18 hI).1 (table4DrawPair 18 hI).2 = 7 / 9 ∧
    dissimilarity (table4DrawPair 19 hI).1 (table4DrawPair 19 hI).2 = 8 / 9 ∧
    dissimilarity (table4DrawPair 20 hI).1 (table4DrawPair 20 hI).2 = 1 :=
  ⟨table4_diss_case hI 0  9 0       (by decide) (by norm_num),
   table4_diss_case hI 1  6 (1 / 3) (by decide) (by norm_num),
   table4_diss_case hI 2  3 (2 / 3) (by decide) (by norm_num),
   table4_diss_case hI 3  3 (2 / 3) (by decide) (by norm_num),
   table4_diss_case hI 4  0 1       (by decide) (by norm_num),
   table4_diss_case hI 5  0 1       (by decide) (by norm_num),
   table4_diss_case hI 6  0 1       (by decide) (by norm_num),
   table4_diss_case hI 7  5 (4 / 9) (by decide) (by norm_num),
   table4_diss_case hI 8  4 (5 / 9) (by decide) (by norm_num),
   table4_diss_case hI 9  4 (5 / 9) (by decide) (by norm_num),
   table4_diss_case hI 10 3 (2 / 3) (by decide) (by norm_num),
   table4_diss_case hI 11 2 (7 / 9) (by decide) (by norm_num),
   table4_diss_case hI 12 2 (7 / 9) (by decide) (by norm_num),
   table4_diss_case hI 13 1 (8 / 9) (by decide) (by norm_num),
   table4_diss_case hI 14 1 (8 / 9) (by decide) (by norm_num),
   table4_diss_case hI 15 0 1       (by decide) (by norm_num),
   table4_diss_case hI 16 0 1       (by decide) (by norm_num),
   table4_diss_case hI 17 3 (2 / 3) (by decide) (by norm_num),
   table4_diss_case hI 18 2 (7 / 9) (by decide) (by norm_num),
   table4_diss_case hI 19 1 (8 / 9) (by decide) (by norm_num),
   table4_diss_case hI 20 0 1       (by decide) (by norm_num)⟩

/-- Exact $4 \times 4$ multiplicity matrices $M$ for all 21 cases in Table 4 ($K = 3, I \ge 6$). -/
theorem table4_matrices {I : ℕ} (hI : 6 ≤ I) :
    toMultiplicityMatrix (countVec (table4DrawPair 0 hI).1, countVec (table4DrawPair 0 hI).2) =
      mkMatrix4 (I - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 1 hI).1, countVec (table4DrawPair 1 hI).2) =
      mkMatrix4 (I - 2) 1 0 0 0 0 0 0 0 0 0 0 0 0 1 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 2 hI).1, countVec (table4DrawPair 2 hI).2) =
      mkMatrix4 (I - 2) 0 1 0 0 0 0 0 0 0 0 0 0 1 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 3 hI).1, countVec (table4DrawPair 3 hI).2) =
      mkMatrix4 (I - 3) 2 0 0 0 0 0 0 0 0 0 0 0 1 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 4 hI).1, countVec (table4DrawPair 4 hI).2) =
      mkMatrix4 (I - 2) 0 0 1 0 0 0 0 0 0 0 0 1 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 5 hI).1, countVec (table4DrawPair 5 hI).2) =
      mkMatrix4 (I - 3) 1 1 0 0 0 0 0 0 0 0 0 1 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 6 hI).1, countVec (table4DrawPair 6 hI).2) =
      mkMatrix4 (I - 4) 3 0 0 0 0 0 0 0 0 0 0 1 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 7 hI).1, countVec (table4DrawPair 7 hI).2) =
      mkMatrix4 (I - 2) 0 0 0 0 1 0 0 0 0 1 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 8 hI).1, countVec (table4DrawPair 8 hI).2) =
      mkMatrix4 (I - 3) 1 0 0 1 0 0 0 0 0 1 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 9 hI).1, countVec (table4DrawPair 9 hI).2) =
      mkMatrix4 (I - 2) 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 10 hI).1, countVec (table4DrawPair 10 hI).2) =
      mkMatrix4 (I - 3) 1 0 0 0 1 0 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 11 hI).1, countVec (table4DrawPair 11 hI).2) =
      mkMatrix4 (I - 3) 0 1 0 1 0 0 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 12 hI).1, countVec (table4DrawPair 12 hI).2) =
      mkMatrix4 (I - 4) 2 0 0 1 0 0 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 13 hI).1, countVec (table4DrawPair 13 hI).2) =
      mkMatrix4 (I - 3) 0 1 0 0 1 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 14 hI).1, countVec (table4DrawPair 14 hI).2) =
      mkMatrix4 (I - 4) 2 0 0 0 1 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 15 hI).1, countVec (table4DrawPair 15 hI).2) =
      mkMatrix4 (I - 4) 1 1 0 1 0 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 16 hI).1, countVec (table4DrawPair 16 hI).2) =
      mkMatrix4 (I - 5) 3 0 0 1 0 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 17 hI).1, countVec (table4DrawPair 17 hI).2) =
      mkMatrix4 (I - 3) 0 0 0 0 3 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 18 hI).1, countVec (table4DrawPair 18 hI).2) =
      mkMatrix4 (I - 4) 1 0 0 1 2 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 19 hI).1, countVec (table4DrawPair 19 hI).2) =
      mkMatrix4 (I - 5) 2 0 0 2 1 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl ∧
    toMultiplicityMatrix (countVec (table4DrawPair 20 hI).1, countVec (table4DrawPair 20 hI).2) =
      mkMatrix4 (I - 6) 3 0 0 3 0 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl :=
  ⟨lm4 hI 0  (I - 1) 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 (by omega) rfl rfl 5 (by omega) rfl rfl,
   lm4 hI 1  (I - 2) 1 0 0 0 0 0 0 0 0 0 0 0 0 1 0 (by omega) rfl rfl 4 (by omega) rfl rfl,
   lm4 hI 2  (I - 2) 0 1 0 0 0 0 0 0 0 0 0 0 1 0 0 (by omega) rfl rfl 4 (by omega) rfl rfl,
   lm4 hI 3  (I - 3) 2 0 0 0 0 0 0 0 0 0 0 0 1 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 4  (I - 2) 0 0 1 0 0 0 0 0 0 0 0 1 0 0 0 (by omega) rfl rfl 4 (by omega) rfl rfl,
   lm4 hI 5  (I - 3) 1 1 0 0 0 0 0 0 0 0 0 1 0 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 6  (I - 4) 3 0 0 0 0 0 0 0 0 0 0 1 0 0 0 (by omega) rfl rfl 2 (by omega) rfl rfl,
   lm4 hI 7  (I - 2) 0 0 0 0 1 0 0 0 0 1 0 0 0 0 0 (by omega) rfl rfl 4 (by omega) rfl rfl,
   lm4 hI 8  (I - 3) 1 0 0 1 0 0 0 0 0 1 0 0 0 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 9  (I - 2) 0 0 0 0 0 1 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl 4 (by omega) rfl rfl,
   lm4 hI 10 (I - 3) 1 0 0 0 1 0 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 11 (I - 3) 0 1 0 1 0 0 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 12 (I - 4) 2 0 0 1 0 0 0 0 1 0 0 0 0 0 0 (by omega) rfl rfl 2 (by omega) rfl rfl,
   lm4 hI 13 (I - 3) 0 1 0 0 1 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 14 (I - 4) 2 0 0 0 1 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl 2 (by omega) rfl rfl,
   lm4 hI 15 (I - 4) 1 1 0 1 0 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl 2 (by omega) rfl rfl,
   lm4 hI 16 (I - 5) 3 0 0 1 0 0 0 1 0 0 0 0 0 0 0 (by omega) rfl rfl 1 (by omega) rfl rfl,
   lm4 hI 17 (I - 3) 0 0 0 0 3 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl 3 (by omega) rfl rfl,
   lm4 hI 18 (I - 4) 1 0 0 1 2 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl 2 (by omega) rfl rfl,
   lm4 hI 19 (I - 5) 2 0 0 2 1 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl 1 (by omega) rfl rfl,
   lm4 hI 20 (I - 6) 3 0 0 3 0 0 0 0 0 0 0 0 0 0 0 (by omega) rfl rfl 0 (by omega) rfl rfl⟩

/-- Exact repaired identity-state probabilities $\mathbb{P}[[\hat{\mathbf{g}}]]$ for all 21 cases
in Table 4 (`\label{tab:4prob-combs-k3}`, $K = 3, I \ge 6$), including the repaired index/exponent
formulas in Case 13 and Case 20. -/
theorem table4_probabilities {I : ℕ} (hI : 6 ≤ I) (p q : Fin I → ℝ) :
    identityStateProb p q (toIdentityState (table4DrawPair 0 hI)) =
      distinctSum1 (fun i₁ => p i₁ ^ 3 * q i₁ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 1 hI)) =
      3 * distinctSum2 (fun i₁ i₂ =>
        p i₁ ^ 3 * q i₁ ^ 2 * q i₂ + p i₁ ^ 2 * p i₂ * q i₁ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 2 hI)) =
      3 * distinctSum2 (fun i₁ i₂ =>
        p i₁ ^ 3 * q i₁ * q i₂ ^ 2 + p i₁ * p i₂ ^ 2 * q i₁ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 3 hI)) =
      3 * distinctSum3 (fun i₁ i₂ i₃ =>
        p i₁ ^ 3 * q i₁ * q i₂ * q i₃ + p i₁ * p i₂ * p i₃ * q i₁ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 4 hI)) =
      distinctSum2 (fun i₁ i₂ => p i₁ ^ 3 * q i₂ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 5 hI)) =
      3 * distinctSum3 (fun i₁ i₂ i₃ =>
        p i₁ ^ 3 * q i₂ ^ 2 * q i₃ + p i₂ ^ 2 * p i₃ * q i₁ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 6 hI)) =
      distinctSum4 (fun i₁ i₂ i₃ i₄ =>
        p i₁ ^ 3 * q i₂ * q i₃ * q i₄ + p i₂ * p i₃ * p i₄ * q i₁ ^ 3) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 7 hI)) =
      9 * distinctSum2 (fun i₁ i₂ => p i₁ ^ 2 * p i₂ * q i₁ ^ 2 * q i₂) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 8 hI)) =
      9 * distinctSum3 (fun i₁ i₂ i₃ => p i₁ ^ 2 * p i₂ * q i₁ ^ 2 * q i₃) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 9 hI)) =
      9 * distinctSum2 (fun i₁ i₂ => p i₁ ^ 2 * p i₂ * q i₁ * q i₂ ^ 2) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 10 hI)) =
      18 * distinctSum3 (fun i₁ i₂ i₃ =>
        p i₁ ^ 2 * p i₂ * q i₁ * q i₂ * q i₃ + p i₁ * p i₂ * p i₃ * q i₁ ^ 2 * q i₂) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 11 hI)) =
      9 * distinctSum3 (fun i₁ i₂ i₃ =>
        p i₁ ^ 2 * p i₂ * q i₁ * q i₃ ^ 2 + p i₁ * p i₃ ^ 2 * q i₁ ^ 2 * q i₂) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 12 hI)) =
      9 * distinctSum4 (fun i₁ i₂ i₃ i₄ =>
        p i₁ ^ 2 * p i₂ * q i₁ * q i₃ * q i₄ + p i₁ * p i₃ * p i₄ * q i₁ ^ 2 * q i₂) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 13 hI)) =
      9 * distinctSum3 (fun i₁ i₂ i₃ => p i₁ ^ 2 * p i₂ * q i₂ * q i₃ ^ 2) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 14 hI)) =
      9 * distinctSum4 (fun i₁ i₂ i₃ i₄ =>
        p i₁ ^ 2 * p i₂ * q i₂ * q i₃ * q i₄ + p i₂ * p i₃ * p i₄ * q i₁ ^ 2 * q i₂) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 15 hI)) =
      9 * distinctSum4 (fun i₁ i₂ i₃ i₄ => p i₁ ^ 2 * p i₂ * q i₃ ^ 2 * q i₄) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 16 hI)) =
      3 * distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ =>
        p i₁ ^ 2 * p i₂ * q i₃ * q i₄ * q i₅ + p i₃ * p i₄ * p i₅ * q i₁ ^ 2 * q i₂) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 17 hI)) =
      6 * distinctSum3 (fun i₁ i₂ i₃ => p i₁ * p i₂ * p i₃ * q i₁ * q i₂ * q i₃) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 18 hI)) =
      18 * distinctSum4 (fun i₁ i₂ i₃ i₄ => p i₁ * p i₂ * p i₃ * q i₁ * q i₂ * q i₄) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 19 hI)) =
      9 * distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ => p i₁ * p i₂ * p i₃ * q i₁ * q i₄ * q i₅) ∧
    identityStateProb p q (toIdentityState (table4DrawPair 20 hI)) =
      distinctSum6 (fun i₁ i₂ i₃ i₄ i₅ i₆ =>
        p i₁ * p i₂ * p i₃ * q i₄ * q i₅ * q i₆) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← one_mul (distinctSum1 _)]
    refine eval_table4_symm hI (by decide) p q 0 (by decide) ![3] ![3] (by decide)
      (by decide) (1 : Equiv.Perm (Fin 1)) (by decide) 1 2 (by decide) (by decide) 1
      (by norm_num) _ (dsum1_eq fun i₁ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 1 (by decide) ![3, 0] ![2, 1] (by decide)
      (by decide) 3 1 (by decide) (by decide) 3 (by norm_num) _ (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 2 (by decide) ![3, 0] ![1, 2] (by decide)
      (by decide) 3 1 (by decide) (by decide) 3 (by norm_num) _ (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 3 (by decide) ![3, 0, 0] ![1, 1, 1]
      (by decide) (by decide) 6 2 (by decide) (by decide) 3 (by norm_num) _
      (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · rw [← one_mul (distinctSum2 _)]
    refine eval_table4_symm hI (by decide) p q 4 (by decide) ![3, 0] ![0, 3] (by decide)
      (by decide) (Equiv.swap 0 1) (by decide) 1 2 (by decide) (by decide) 1 (by norm_num) _
      (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 5 (by decide) ![3, 0, 0] ![0, 2, 1]
      (by decide) (by decide) 3 1 (by decide) (by decide) 3 (by norm_num) _
      (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · rw [← one_mul (distinctSum4 _)]
    refine eval_table4_asymm hI (by decide) p q 6 (by decide) ![3, 0, 0, 0] ![0, 1, 1, 1]
      (by decide) (by decide) 6 6 (by decide) (by decide) 1 (by norm_num) _
      (dsum4_eq fun i₁ i₂ i₃ i₄ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 7 (by decide) ![2, 1] ![2, 1] (by decide)
      (by decide) (1 : Equiv.Perm (Fin 2)) (by decide) 9 2 (by decide) (by decide) 9
      (by norm_num) _ (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 8 (by decide) ![2, 1, 0] ![2, 0, 1]
      (by decide) (by decide) (Equiv.swap 1 2) (by decide) 9 2 (by decide) (by decide) 9
      (by norm_num) _ (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 9 (by decide) ![2, 1] ![1, 2] (by decide)
      (by decide) (Equiv.swap 0 1) (by decide) 9 2 (by decide) (by decide) 9 (by norm_num) _
      (dsum2_eq fun i₁ i₂ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 10 (by decide) ![2, 1, 0] ![1, 1, 1]
      (by decide) (by decide) 18 1 (by decide) (by decide) 18 (by norm_num) _
      (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 11 (by decide) ![2, 1, 0] ![1, 0, 2]
      (by decide) (by decide) 9 1 (by decide) (by decide) 9 (by norm_num) _
      (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 12 (by decide) ![2, 1, 0, 0] ![1, 0, 1, 1]
      (by decide) (by decide) 18 2 (by decide) (by decide) 9 (by norm_num) _
      (dsum4_eq fun i₁ i₂ i₃ i₄ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 13 (by decide) ![2, 1, 0] ![0, 1, 2]
      (by decide) (by decide) (Equiv.swap 0 2) (by decide) 9 2 (by decide) (by decide) 9
      (by norm_num) _ (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 14 (by decide) ![2, 1, 0, 0] ![0, 1, 1, 1]
      (by decide) (by decide) 18 2 (by decide) (by decide) 9 (by norm_num) _
      (dsum4_eq fun i₁ i₂ i₃ i₄ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 15 (by decide) ![2, 1, 0, 0] ![0, 0, 2, 1]
      (by decide) (by decide) (Equiv.swap 0 2 * Equiv.swap 1 3) (by decide) 9 2 (by decide)
      (by decide) 9 (by norm_num) _ (dsum4_eq fun i₁ i₂ i₃ i₄ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_asymm hI (by decide) p q 16 (by decide) ![2, 1, 0, 0, 0] ![0, 0, 1, 1, 1]
      (by decide) (by decide) 18 6 (by decide) (by decide) 3 (by norm_num) _
      (dsum5_eq fun i₁ i₂ i₃ i₄ i₅ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 17 (by decide) ![1, 1, 1] ![1, 1, 1] (by decide)
      (by decide) (1 : Equiv.Perm (Fin 3)) (by decide) 36 12 (by decide) (by decide) 6
      (by norm_num) _ (dsum3_eq fun i₁ i₂ i₃ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 18 (by decide) ![1, 1, 1, 0] ![1, 1, 0, 1]
      (by decide) (by decide) (Equiv.swap 2 3) (by decide) 36 4 (by decide) (by decide) 18
      (by norm_num) _ (dsum4_eq fun i₁ i₂ i₃ i₄ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · refine eval_table4_symm hI (by decide) p q 19 (by decide) ![1, 1, 1, 0, 0] ![1, 0, 0, 1, 1]
      (by decide) (by decide) (Equiv.swap 1 3 * Equiv.swap 2 4) (by decide) 36 8 (by decide)
      (by decide) 9 (by norm_num) _ (dsum5_eq fun i₁ i₂ i₃ i₄ i₅ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)
  · rw [← one_mul (distinctSum6 _)]
    refine eval_table4_symm hI (by decide) p q 20 (by decide)
      ![1, 1, 1, 0, 0, 0] ![0, 0, 0, 1, 1, 1] (by decide) (by decide)
      (Equiv.swap 0 3 * Equiv.swap 1 4 * Equiv.swap 2 5) (by decide) 36 72 (by decide)
      (by decide) 1 (by norm_num) _ (dsum6_eq fun i₁ i₂ i₃ i₄ i₅ i₆ => by
        simp only [tupleMonomial_apply, Fin.prod_univ_succ, Fin.prod_univ_zero,
          Matrix.cons_val_zero, Matrix.cons_val_succ]; ring)

end Table4

/-! ### 3. Source Discrepancy Counterexamples for Table 4 -/

section Table4Errata

private def distinctSum4N {I : ℕ} (f : Fin I → Fin I → Fin I → Fin I → ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.univ, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
    ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
      ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃), f i₁ i₂ i₃ i₄

private lemma distinctSum4_natDiv {I : ℕ} (f : Fin I → Fin I → Fin I → Fin I → ℕ) (d : ℝ) :
    distinctSum4 (fun i₁ i₂ i₃ i₄ => (f i₁ i₂ i₃ i₄ : ℝ) / d) = (distinctSum4N f : ℝ) / d := by
  simp only [distinctSum4_def, distinctSum4N, ← Finset.sum_div, Nat.cast_sum]

private def distinctSum5N {I : ℕ} (f : Fin I → Fin I → Fin I → Fin I → Fin I → ℕ) : ℕ :=
  ∑ i₁ ∈ Finset.univ, ∑ i₂ ∈ Finset.univ.filter (· ≠ i₁),
    ∑ i₃ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂),
      ∑ i₄ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃),
        ∑ i₅ ∈ Finset.univ.filter (fun x => x ≠ i₁ ∧ x ≠ i₂ ∧ x ≠ i₃ ∧ x ≠ i₄),
          f i₁ i₂ i₃ i₄ i₅

private lemma distinctSum5_natDiv {I : ℕ}
    (f : Fin I → Fin I → Fin I → Fin I → Fin I → ℕ) (d : ℝ) :
    distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ => (f i₁ i₂ i₃ i₄ i₅ : ℝ) / d) =
      (distinctSum5N f : ℝ) / d := by
  simp only [distinctSum5_def, distinctSum5N, ← Finset.sum_div, Nat.cast_sum]

/-- Source erratum witness for the Table 4 (`\label{tab:4prob-combs-k3}`, line 302) caption:
for $K = 2, I = 4$ there are $|\mathcal{C}_4^2| = 7$ identity states (`table3_state_bijective`),
whereas Table 4 enumerates the $|\mathcal{C}_6^3| = 21$ identity states for $K = 3, I \ge 6$
(`table4_state_bijective`). -/
theorem erratum_table4_caption_card :
    Fintype.card (IdentityState 4 2) = 7 ∧
      Fintype.card (IdentityState 6 3) = 21 ∧
      Fintype.card (IdentityState 4 2) ≠ Fintype.card (IdentityState 6 3) := by
  have h2 := card_identityState_stabilized_k2
  have h3 := card_identityState_stabilized_k3
  exact ⟨h2, h3, by omega⟩

/-- Source erratum counterexample for Table 4, Case 13 (`\label{tab:4prob-combs-k3}`, line 318):
for uniform $p = q = (1/6, \dots, 1/6)$ on $I = 6$, the true identity-state probability is $5/36$,
whereas the literal Table 4 Case 13 formula
$9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4}^6 (p_{i_1}^2 p_{i_2} q_{i_2} q_{i_3} q_{i_4} +
p_{i_2} p_{i_3} p_{i_4} q_{i_1}^2 q_{i_2}^2)$ evaluates to $35/432 \ne 5/36$. -/
theorem erratum_table4_case13_counterexample :
    let p : Fin 6 → ℝ := fun _ => 1 / 6
    let literalCase13 : ℝ :=
      9 * distinctSum4 (fun i₁ i₂ i₃ i₄ =>
        p i₁ ^ 2 * p i₂ * p i₂ * p i₃ * p i₄ +
          p i₂ * p i₃ * p i₄ * p i₁ ^ 2 * p i₂ ^ 2)
    ProbabilityTheory.IsProbDist p ∧
      identityStateProb p p (toIdentityState (table4DrawPair 12 (le_refl 6))) = 5 / 36 ∧
      literalCase13 = 35 / 432 ∧
      literalCase13 ≠ identityStateProb p p (toIdentityState (table4DrawPair 12 (le_refl 6))) := by
  intro p literalCase13
  have hp : ProbabilityTheory.IsProbDist p := ⟨fun _ => by norm_num, by norm_num⟩
  have htrue :
      identityStateProb p p (toIdentityState (table4DrawPair 12 (le_refl 6))) = 5 / 36 := by
    have h12 := (table4_probabilities (le_refl 6) p p).2.2.2.2.2.2.2.2.2.2.2.2.1
    let fN : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℕ := fun _ _ _ _ => 2
    have hf :
        distinctSum4 (fun i₁ i₂ i₃ i₄ : Fin 6 =>
          p i₁ ^ 2 * p i₂ * p i₁ * p i₃ * p i₄ + p i₁ * p i₃ * p i₄ * p i₁ ^ 2 * p i₂) =
          distinctSum4 (fun i₁ i₂ i₃ i₄ => (fN i₁ i₂ i₃ i₄ : ℝ) / (6 ^ 6 : ℝ)) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ => ?_
      simp only [p, fN]; norm_num
    have hcnt : (distinctSum4N fN : ℝ) = ((720 : ℕ) : ℝ) := by
      exact_mod_cast (by decide : distinctSum4N fN = 720)
    rw [h12, hf, distinctSum4_natDiv, hcnt]
    norm_num
  have hlit : literalCase13 = 35 / 432 := by
    let gN : Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℕ := fun _ _ _ _ => 7
    have hg :
        distinctSum4 (fun i₁ i₂ i₃ i₄ : Fin 6 =>
          p i₁ ^ 2 * p i₂ * p i₂ * p i₃ * p i₄ +
            p i₂ * p i₃ * p i₄ * p i₁ ^ 2 * p i₂ ^ 2) =
          distinctSum4 (fun i₁ i₂ i₃ i₄ => (gN i₁ i₂ i₃ i₄ : ℝ) / (6 ^ 7 : ℝ)) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ => ?_
      simp only [p, gN]; norm_num
    have hcnt : (distinctSum4N gN : ℝ) = ((2520 : ℕ) : ℝ) := by
      exact_mod_cast (by decide : distinctSum4N gN = 2520)
    change 9 * distinctSum4 _ = 35 / 432
    rw [hg, distinctSum4_natDiv, hcnt]
    norm_num
  exact ⟨hp, htrue, hlit, by rw [htrue, hlit]; norm_num⟩

/-- Source erratum counterexample for Table 4, Case 20 (`\label{tab:4prob-combs-k3}`, line 325):
for $p = (1/3, 1/3, 1/3, 0, 0, 0)$ and $q = (1/3, 0, 0, 1/3, 1/3, 0)$ on $I = 6$, the true
identity-state probability is $4/81$, whereas the literal Table 4 Case 20 formula
$9 \sum_{i_1 \ne i_2 \ne i_3 \ne i_4 \ne i_5}^6 p_{i_1} p_{i_2} p_{i_3} q_{i_1} p_{i_4} p_{i_5}$
evaluates to $0 \ne 4/81$. -/
theorem erratum_table4_case20_counterexample :
    let p : Fin 6 → ℝ := ![1 / 3, 1 / 3, 1 / 3, 0, 0, 0]
    let q : Fin 6 → ℝ := ![1 / 3, 0, 0, 1 / 3, 1 / 3, 0]
    let literalCase20 : ℝ :=
      9 * distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ =>
        p i₁ * p i₂ * p i₃ * q i₁ * p i₄ * p i₅)
    ProbabilityTheory.IsProbDist p ∧
      ProbabilityTheory.IsProbDist q ∧
      identityStateProb p q (toIdentityState (table4DrawPair 19 (le_refl 6))) = 4 / 81 ∧
      literalCase20 = 0 ∧
      literalCase20 ≠ identityStateProb p q (toIdentityState (table4DrawPair 19 (le_refl 6))) := by
  intro p q literalCase20
  let pN : Fin 6 → ℕ := ![1, 1, 1, 0, 0, 0]
  let qN : Fin 6 → ℕ := ![1, 0, 0, 1, 1, 0]
  have hpR : ∀ i : Fin 6, p i = (pN i : ℝ) / 3 := fun i => by fin_cases i <;> norm_num [p, pN]
  have hqR : ∀ i : Fin 6, q i = (qN i : ℝ) / 3 := fun i => by fin_cases i <;> norm_num [q, qN]
  have hp : ProbabilityTheory.IsProbDist p :=
    ⟨fun i => by rw [hpR i]; positivity,
     by simp_rw [hpR, ← Finset.sum_div, ← Nat.cast_sum]; norm_num [pN, Fin.sum_univ_six]⟩
  have hq : ProbabilityTheory.IsProbDist q :=
    ⟨fun i => by rw [hqR i]; positivity,
     by simp_rw [hqR, ← Finset.sum_div, ← Nat.cast_sum]; norm_num [qN, Fin.sum_univ_six]⟩
  have htrue :
      identityStateProb p q (toIdentityState (table4DrawPair 19 (le_refl 6))) = 4 / 81 := by
    have h19 := (table4_probabilities (le_refl 6) p q).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    let fN : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℕ :=
      fun i₁ i₂ i₃ i₄ i₅ => pN i₁ * pN i₂ * pN i₃ * qN i₁ * qN i₄ * qN i₅
    have hf :
        distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ : Fin 6 =>
          p i₁ * p i₂ * p i₃ * q i₁ * q i₄ * q i₅) =
          distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ => (fN i₁ i₂ i₃ i₄ i₅ : ℝ) / (3 ^ 6 : ℝ)) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
          Finset.sum_congr rfl fun i₅ _ => ?_
      simp only [fN, hpR, hqR]; push_cast; ring
    have hcnt : (distinctSum5N fN : ℝ) = ((4 : ℕ) : ℝ) := by
      exact_mod_cast (by decide : distinctSum5N fN = 4)
    rw [h19, hf, distinctSum5_natDiv, hcnt]
    norm_num
  have hlit : literalCase20 = 0 := by
    let gN : Fin 6 → Fin 6 → Fin 6 → Fin 6 → Fin 6 → ℕ :=
      fun i₁ i₂ i₃ i₄ i₅ => pN i₁ * pN i₂ * pN i₃ * qN i₁ * pN i₄ * pN i₅
    have hg :
        distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ : Fin 6 =>
          p i₁ * p i₂ * p i₃ * q i₁ * p i₄ * p i₅) =
          distinctSum5 (fun i₁ i₂ i₃ i₄ i₅ => (gN i₁ i₂ i₃ i₄ i₅ : ℝ) / (3 ^ 6 : ℝ)) := by
      refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun i₃ _ => Finset.sum_congr rfl fun i₄ _ =>
          Finset.sum_congr rfl fun i₅ _ => ?_
      simp only [gN, hpR, hqR]; push_cast; ring
    have hcnt : (distinctSum5N gN : ℝ) = ((0 : ℕ) : ℝ) := by
      exact_mod_cast (by decide : distinctSum5N gN = 0)
    change 9 * distinctSum5 _ = 0
    rw [hg, distinctSum5_natDiv, hcnt]
    norm_num
  exact ⟨hp, hq, htrue, hlit, by rw [htrue, hlit]; norm_num⟩

end Table4Errata

end Papers.arxiv_2410_00221
