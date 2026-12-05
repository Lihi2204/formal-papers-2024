module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erfei Yue, "Some new Bollob\'as-type
   inequalities", arXiv:2405.17639 (v2), https://arxiv.org/abs/2405.17639v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17639.OrderedSetPair

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Partitioned Skew Bollobás Inequalities and Tightness

This module develops Wave 2A of the Lean 4 formalization of Erfei Yue, *Some new Bollobás-type
inequalities* (*Discrete Mathematics*, 2026; `arXiv:2405.17639`), covering the uniform and
nonuniform skew Bollobás inequalities over ground-set partitions together with their extremal
sharpness constructions and multi-block non-vacuity witnesses:

1. **Partitioned uniform skew Bollobás bound (Alon 1985) and Frankl's uniform skew bound (1982)**:
   standard Lean axioms multilinear/polynomial proof via upper-triangular evaluation of
   `MvPolynomial` over `ℚ`
   and block-degree monomial enumeration that any finite linearly ordered family `(A i, B i)` with
   `A i ⊆ Finset.univ.biUnion X`, `#(A i ∩ X k) ≤ a k`, and `#(B i ∩ X k) ≤ b k` satisfies
   `Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k)`, along with its `Fin m` / `Fin n` / `Fin r`
   specialization and the single-block deduction `Fintype.card ι ≤ (a + b).choose a` (`m ≤
   (a + b).choose a`).
2. **Nonuniform $r$-partite skew Bollobás inequality**: product-of-sentinels separation on
   `∀ k : κ, Numbering (Option ↥(X k))` yielding the strengthened $r$-partite bound
   `∑ i, (∏ k, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
     (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹ ≤ 1`,
   the partition-product bound
   `∑ i, (∏ k, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)⁻¹ ≤
     ∏ k, (1 + (#(X k) : 𝕜))`,
   the two-step AM-GM inequality `≤ ∏ k, (1 + (#(X k) : ℝ)) ≤ (1 + (n : ℝ) / r) ^ r` on `Fin n`,
   and the `r = 1` specialization recovering `1 + (n : ℝ)`.
3. **Tightness of the $r$-partite skew inequality and intended-domain witnesses**: sorting all
   `2 ^ n` subsets of `Fin n` in cardinality-descending order with complementary pairs `(A i, A iᶜ)`
   to attain exact equality `∏ k : Fin r, (1 + (#(X k) : ℝ))` for every disjoint partition `X` (and
   `(1 + (n : ℝ) / r) ^ r` when all blocks have equal size `n / r`), plus concrete multi-block
   witnesses on `Fin 4` and `Fin 6` refuting symmetric cross-disjointness while satisfying the
   hypotheses of the partitioned skew theorems.

## Main declarations

- `Finset.card_le_prod_choose_add_of_isOrderedCrossDisjointPairs`,
  `Finset.le_prod_choose_add_of_isOrderedCrossDisjointPairs_fin`: Alon's partitioned uniform skew
  Bollobás bound in general and `Fin m` / `Fin n` / `Fin r` forms.
- `Finset.card_le_choose_add_of_isOrderedCrossDisjointPairs`,
  `Finset.le_choose_add_of_isOrderedCrossDisjointPairs_fin`: Frankl's uniform skew two-families
  bound in general and `Fin m` / `Fin n` forms.
- `Finset.sum_inv_prod_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs`,
  `Finset.sum_inv_prod_choose_add_le_prod_one_add_card_of_isSkewCrossDisjointPairs`,
  `Finset.sum_inv_prod_choose_add_le_prod_one_add_card_fin`,
  `Finset.sum_inv_prod_choose_add_le_prod_and_one_add_div_pow_fin`,
  `Finset.sum_inv_prod_choose_add_le_one_add_div_pow_fin`,
  `Finset.sum_inv_prod_choose_add_le_one_add_fin_one`: nonuniform $r$-partite skew Bollobás
  inequalities and `r = 1` specialization.
- `Finset.exists_isOrderedCrossDisjointPairs_eq_prod_one_add_card`,
  `Finset.exists_isOrderedCrossDisjointPairs_eq_one_add_div_pow`,
  `Finset.exists_partite_isOrderedCrossDisjointPairs_fin_four`,
  `Finset.exists_partite_uniform_isOrderedCrossDisjointPairs_fin_six`: extremal complementary
  tightness constructions and non-symmetric multi-block intended-domain witnesses.

## Source correspondence

- `main.tex`:
  - Frankl's uniform skew Bollobás bound (Section 1, lines 126–127):
    `Finset.card_le_choose_add_of_isOrderedCrossDisjointPairs`,
    `Finset.le_choose_add_of_isOrderedCrossDisjointPairs_fin`.
  - Theorem 1.6 (`\label{Th:Sets}`, Alon's $r$-partite uniform skew Bollobás theorem, lines
    157–167): `Finset.card_le_prod_choose_add_of_isOrderedCrossDisjointPairs`,
    `Finset.le_prod_choose_add_of_isOrderedCrossDisjointPairs_fin`.
  - Theorem 1.7 (`\label{Th:skew}`, equation `\label{E2}`, lines 171–177; proof in Section 2, lines
    276–316) and `r = 1` remark (line 182):
    `Finset.sum_inv_prod_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs`,
    `Finset.sum_inv_prod_choose_add_le_prod_one_add_card_of_isSkewCrossDisjointPairs`,
    `Finset.sum_inv_prod_choose_add_le_prod_one_add_card_fin`,
    `Finset.sum_inv_prod_choose_add_le_prod_and_one_add_div_pow_fin`,
    `Finset.sum_inv_prod_choose_add_le_one_add_div_pow_fin`,
    `Finset.sum_inv_prod_choose_add_le_one_add_fin_one`.
  - Section 2 Tightness Example (`lizi`, lines 320–334):
    `Finset.exists_isOrderedCrossDisjointPairs_eq_prod_one_add_card`,
    `Finset.exists_isOrderedCrossDisjointPairs_eq_one_add_div_pow`,
    `Finset.exists_partite_isOrderedCrossDisjointPairs_fin_four`,
    `Finset.exists_partite_uniform_isOrderedCrossDisjointPairs_fin_six`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Nat PaperLib.Finset

namespace Finset

section UniformPartiteSkew

private def boundedSumTuples (a b : ℕ) : Finset (Fin a → ℕ) :=
  (Fintype.piFinset fun _ : Fin a ↦ Finset.range (b + 1)).filter fun e ↦ ∑ t : Fin a, e t ≤ b

private lemma mem_boundedSumTuples {a b : ℕ} {e : Fin a → ℕ} :
    e ∈ boundedSumTuples a b ↔ ∑ t : Fin a, e t ≤ b := by
  simp only [boundedSumTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun t ↦ Nat.lt_succ_of_le ?_, h⟩⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t)).trans h

private lemma card_boundedSumTuples (a b : ℕ) :
    #(boundedSumTuples a b) = (a + b).choose a := by
  induction a generalizing b with
  | zero =>
    have heq : boundedSumTuples 0 b = {0} := by
      ext e
      simp only [mem_boundedSumTuples, Fin.sum_univ_zero, Nat.zero_le, Finset.mem_singleton,
        true_iff]
      exact funext fun t ↦ Fin.elim0 t
    rw [heq, Finset.card_singleton, Nat.choose_zero_right]
  | succ a iha =>
    induction b with
    | zero =>
      have heq : boundedSumTuples (a + 1) 0 = {0} := by
        ext e
        simp only [mem_boundedSumTuples, Nat.le_zero, Finset.sum_eq_zero_iff, Finset.mem_univ,
          forall_const, Finset.mem_singleton, funext_iff, Pi.zero_apply]
      rw [heq, Finset.card_singleton, Nat.add_zero, Nat.choose_self]
    | succ b ihb =>
      let S₀ := {e ∈ boundedSumTuples (a + 1) (b + 1) | e 0 = 0}
      let S₁ := {e ∈ boundedSumTuples (a + 1) (b + 1) | ¬ e 0 = 0}
      have hdisjS : Disjoint S₀ S₁ := Finset.disjoint_left.2 fun _ he₀ he₁ ↦
        (Finset.mem_filter.1 he₁).2 (Finset.mem_filter.1 he₀).2
      have hunionS : S₀ ∪ S₁ = boundedSumTuples (a + 1) (b + 1) := by
        ext e
        by_cases h0 : e 0 = 0 <;> simp [S₀, S₁, h0]
      have hcard₀ : #S₀ = #(boundedSumTuples a (b + 1)) := by
        refine Finset.card_bij (fun e _ j ↦ e j.succ) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.1 he with ⟨heb, he0⟩
          rw [mem_boundedSumTuples] at heb ⊢
          rwa [Fin.sum_univ_succ, he0, zero_add] at heb
        · intro e₁ he₁ e₂ he₂ htail
          ext t
          exact Fin.cases ((Finset.mem_filter.1 he₁).2.trans (Finset.mem_filter.1 he₂).2.symm)
            (congrFun htail) t
        · intro g hg
          refine ⟨Fin.cons 0 g, Finset.mem_filter.2 ⟨?_, rfl⟩, funext fun _ ↦ by simp⟩
          rw [mem_boundedSumTuples] at hg ⊢
          simpa only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] using hg
      have hcard₁ : #S₁ = #(boundedSumTuples (a + 1) b) := by
        refine Finset.card_bij (fun e _ ↦ Fin.cons (e 0 - 1) (fun j ↦ e j.succ)) ?_ ?_ ?_
        · intro e he
          rcases Finset.mem_filter.1 he with ⟨heb, he0⟩
          rw [mem_boundedSumTuples, Fin.sum_univ_succ] at heb ⊢
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
        · intro e₁ he₁ e₂ he₂ heq
          have h10 := (Finset.mem_filter.1 he₁).2
          have h20 := (Finset.mem_filter.1 he₂).2
          have hz : e₁ 0 - 1 = e₂ 0 - 1 := by simpa only [Fin.cons_zero] using congrFun heq 0
          ext t
          exact Fin.cases (by omega) (fun j ↦ by
            simpa only [Fin.cons_succ] using congrFun heq j.succ) t
        · intro g hg
          refine ⟨Fin.cons (g 0 + 1) (fun j ↦ g j.succ),
            Finset.mem_filter.2 ⟨?_, by simp⟩, funext fun t ↦ Fin.cases (by simp) (by simp) t⟩
          rw [mem_boundedSumTuples, Fin.sum_univ_succ] at hg ⊢
          simp only [Fin.cons_zero, Fin.cons_succ]
          omega
      have hpascal := Nat.choose_succ_succ (a + b + 1) a
      rw [← hunionS, Finset.card_union_of_disjoint hdisjS, hcard₀, hcard₁, iha (b + 1), ihb]
      have h1 : a + (b + 1) = a + b + 1 := by omega
      have h2 : a + 1 + b = a + b + 1 := by omega
      have h3 : a + 1 + (b + 1) = a + b + 1 + 1 := by omega
      rw [h1, h2, h3, hpascal]

private noncomputable def polyOfFinset {β : Type*} (pt : β → ℚ) (s : Finset β) : Polynomial ℚ :=
  ∏ u ∈ s, (1 - Polynomial.C (pt u)⁻¹ * Polynomial.X)

private lemma natDegree_polyOfFinset_le {β : Type*} (pt : β → ℚ) (s : Finset β) :
    (polyOfFinset pt s).natDegree ≤ #s := by
  rw [polyOfFinset]
  refine (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1) fun u _ ↦ ?_).trans_eq (by simp))
  exact (Polynomial.natDegree_sub_le _ _).trans
    (max_le (by simp) (Polynomial.natDegree_mul_le.trans (by simp)))

private lemma coeff_zero_polyOfFinset {β : Type*} (pt : β → ℚ) (s : Finset β) :
    (polyOfFinset pt s).coeff 0 = 1 := by
  simp [Polynomial.coeff_zero_eq_eval_zero, polyOfFinset, Polynomial.eval_prod]

private lemma eval_polyOfFinset_eq_zero_iff {β : Type*} {pt : β → ℚ}
    (hpt0 : ∀ u, pt u ≠ 0) (hpt_inj : Function.Injective pt) (s : Finset β) (y : β) :
    (polyOfFinset pt s).eval (pt y) = 0 ↔ y ∈ s := by
  rw [polyOfFinset, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, sub_eq_zero]
  constructor
  · rintro ⟨u, hu, heq⟩
    have hmul : pt u * ((pt u)⁻¹ * pt y) = pt u * 1 := congrArg (pt u * ·) heq.symm
    rw [← mul_assoc, mul_inv_cancel₀ (hpt0 u), one_mul, mul_one] at hmul
    exact hpt_inj hmul ▸ hu
  · intro hy
    exact ⟨y, hy, (inv_mul_cancel₀ (hpt0 y)).symm⟩

private lemma one_add_sum_coeff_mul_pow_eq_eval {p : Polynomial ℚ} {a : ℕ}
    (hp_deg : p.natDegree ≤ a) (hp0 : p.coeff 0 = 1) (x : ℚ) :
    1 + ∑ t : Fin a, p.coeff (t.1 + 1) * x ^ (t.1 + 1) = p.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.succ_le_succ hp_deg), Finset.sum_range_succ',
    Fin.sum_univ_eq_sum_range (fun k ↦ p.coeff (k + 1) * x ^ (k + 1)) a,
    pow_zero, mul_one, hp0, add_comm]

private def blockDeg {κ : Type*} {a : κ → ℕ} (k₀ : κ) (d : (Σ k : κ, Fin (a k)) →₀ ℕ) : ℕ :=
  ∑ t : Fin (a k₀), d ⟨k₀, t⟩

private lemma blockDeg_zero {κ : Type*} {a : κ → ℕ} (k₀ : κ) :
    blockDeg (a := a) k₀ 0 = 0 := by
  simp [blockDeg]

private lemma blockDeg_add {κ : Type*} {a : κ → ℕ} (k₀ : κ)
    (d₁ d₂ : (Σ k : κ, Fin (a k)) →₀ ℕ) :
    blockDeg k₀ (d₁ + d₂) = blockDeg k₀ d₁ + blockDeg k₀ d₂ := by
  simp [blockDeg, Finset.sum_add_distrib]

private lemma blockDeg_le_of_mem_support_mul {κ : Type*} {a : κ → ℕ} (k₀ : κ)
    {p q : MvPolynomial (Σ k : κ, Fin (a k)) ℚ} {m n : ℕ}
    (hp : ∀ d ∈ p.support, blockDeg k₀ d ≤ m)
    (hq : ∀ d ∈ q.support, blockDeg k₀ d ≤ n)
    {d : (Σ k : κ, Fin (a k)) →₀ ℕ} (hd : d ∈ (p * q).support) :
    blockDeg k₀ d ≤ m + n := by
  let _ : DecidableEq κ := Classical.typeDecidableEq κ
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hd
  rcases Finset.exists_ne_zero_of_sum_ne_zero hd with ⟨⟨d₁, d₂⟩, hmem, hne⟩
  rw [← Finset.mem_antidiagonal.1 hmem, blockDeg_add]
  exact Nat.add_le_add (hp d₁ (MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hne)))
    (hq d₂ (MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hne)))

private lemma blockDeg_le_of_mem_support_prod {κ γ : Type*} {a : κ → ℕ} (k₀ : κ)
    (s : Finset γ) (f : γ → MvPolynomial (Σ k : κ, Fin (a k)) ℚ) (c : γ → ℕ)
    (hf : ∀ x ∈ s, ∀ d ∈ (f x).support, blockDeg k₀ d ≤ c x) :
    ∀ d ∈ (∏ x ∈ s, f x).support, blockDeg k₀ d ≤ ∑ x ∈ s, c x := by
  let _ : DecidableEq γ := Classical.typeDecidableEq γ
  let _ : DecidableEq κ := Classical.typeDecidableEq κ
  induction s using Finset.cons_induction with
  | empty =>
    intro d hd
    rw [Finset.prod_empty, MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
    split_ifs at hd with h0
    · subst h0; simp [blockDeg_zero]
    · exact False.elim (hd rfl)
  | cons x s hxs ih =>
    intro d hd
    rw [Finset.prod_cons] at hd; rw [Finset.sum_cons]
    exact blockDeg_le_of_mem_support_mul k₀ (hf x (Finset.mem_cons_self x s))
      (ih (fun y hy ↦ hf y (Finset.mem_cons_of_mem hy))) hd

private lemma coeff_add_apply {σ : Type*} (p q : MvPolynomial σ ℚ) (d : σ →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by simp

private lemma coeff_zero_apply {σ : Type*} (d : σ →₀ ℕ) :
    (0 : MvPolynomial σ ℚ).coeff d = 0 := by simp

private noncomputable def partiteFactor {κ : Type*} {a : κ → ℕ} (k : κ) (x : ℚ) :
    MvPolynomial (Σ k' : κ, Fin (a k')) ℚ :=
  1 + ∑ t : Fin (a k), MvPolynomial.C (x ^ (t.1 + 1)) * MvPolynomial.X ⟨k, t⟩

private lemma blockDeg_partiteFactor_le {κ : Type*} [DecidableEq κ] {a : κ → ℕ}
    (k₀ k : κ) (x : ℚ) {d : (Σ k' : κ, Fin (a k')) →₀ ℕ}
    (hd : d ∈ (partiteFactor (a := a) k x).support) :
    blockDeg k₀ d ≤ if k = k₀ then 1 else 0 := by
  rw [partiteFactor, MvPolynomial.mem_support_iff, coeff_add_apply] at hd
  by_cases h1 : (1 : MvPolynomial (Σ k' : κ, Fin (a k')) ℚ).coeff d ≠ 0
  · rw [MvPolynomial.coeff_one] at h1
    split_ifs at h1 with h0
    · subst h0; simp [blockDeg_zero]
    · exact False.elim (h1 rfl)
  · push Not at h1
    rw [h1, zero_add, MvPolynomial.coeff_sum] at hd
    rcases Finset.exists_ne_zero_of_sum_ne_zero hd with ⟨t, -, ht⟩
    rw [MvPolynomial.coeff_C_mul] at ht
    have hX := right_ne_zero_of_mul ht
    rw [MvPolynomial.coeff_X] at hX
    split_ifs at hX with hsingle
    · subst hsingle
      split_ifs with hkk₀
      · subst hkk₀
        rw [blockDeg, Finset.sum_eq_single t]
        · simp
        · intro t' _ ht'
          rw [Finsupp.single_eq_of_ne]
          exact fun heq ↦ ht' (eq_of_heq (Sigma.mk.inj_iff.1 heq).2)
        · exact fun ht_mem ↦ False.elim (ht_mem (Finset.mem_univ t))
      · refine le_of_eq (Finset.sum_eq_zero fun t' _ ↦ ?_)
        rw [Finsupp.single_eq_of_ne]
        exact fun heq ↦ hkk₀ (congrArg Sigma.fst heq).symm
    · exact False.elim (hX rfl)

private lemma linearIndependent_of_upperTriangular_eval
    {ι σ : Type*} [Finite ι] [LinearOrder ι]
    {F : ι → MvPolynomial σ ℚ} {v : ι → σ → ℚ}
    (hdiag : ∀ i, MvPolynomial.eval (v i) (F i) ≠ 0)
    (hlt : ∀ ⦃i j : ι⦄, i < j → MvPolynomial.eval (v i) (F j) = 0) :
    LinearIndependent ℚ F := by
  cases nonempty_fintype ι
  rw [Fintype.linearIndependent_iff]
  intro c hsum j₀
  by_contra hc₀
  let t : Finset ι := {j | c j ≠ 0}
  have ht : t.Nonempty := ⟨j₀, Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hc₀⟩⟩
  let i : ι := t.min' ht
  have hi_mem : i ∈ t := Finset.min'_mem t ht
  have hi_ne : c i ≠ 0 := (Finset.mem_filter.1 hi_mem).2
  have hev : MvPolynomial.eval (v i) (∑ j : ι, c j • F j) = 0 := by rw [hsum, map_zero]
  simp only [map_sum, MvPolynomial.smul_eval] at hev
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hev
  have herase : ∑ j ∈ Finset.univ.erase i, c j * MvPolynomial.eval (v i) (F j) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.1 hj).1
    by_cases hcj : c j = 0
    · rw [hcj, zero_mul]
    · have hij : i < j := lt_of_le_of_ne
        (Finset.min'_le t j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩)) hji.symm
      rw [hlt hij, mul_zero]
  rw [herase, add_zero] at hev
  exact mul_ne_zero hi_ne (hdiag i) hev

private def allBoundedSumTuples {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ → ℕ) :
    Finset (∀ k : κ, Fin (a k) → ℕ) :=
  Fintype.piFinset fun k : κ ↦ boundedSumTuples (a k) (b k)

private lemma card_allBoundedSumTuples {κ : Type*} [Fintype κ] [DecidableEq κ] (a b : κ → ℕ) :
    #(allBoundedSumTuples a b) = ∏ k : κ, (a k + b k).choose (a k) := by
  rw [allBoundedSumTuples, Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun k _ ↦ card_boundedSumTuples (a k) (b k)

private lemma mem_allBoundedSumTuples {κ : Type*} [Fintype κ] [DecidableEq κ] {a b : κ → ℕ}
    {g : ∀ k : κ, Fin (a k) → ℕ} :
    g ∈ allBoundedSumTuples a b ↔ ∀ k : κ, ∑ t : Fin (a k), g k t ≤ b k := by
  simp [allBoundedSumTuples, mem_boundedSumTuples]

private lemma card_le_prod_choose_of_linearIndependent_blockDeg
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a b : κ → ℕ}
    {F : ι → MvPolynomial (Σ k : κ, Fin (a k)) ℚ}
    (hlin : LinearIndependent ℚ F)
    (hdeg : ∀ (j : ι) (d : (Σ k : κ, Fin (a k)) →₀ ℕ), d ∈ (F j).support →
      ∀ k : κ, blockDeg k d ≤ b k) :
    Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) := by
  classical
  let monom : (∀ k : κ, Fin (a k) → ℕ) → ((Σ k : κ, Fin (a k)) →₀ ℕ) :=
    fun g ↦ Finsupp.equivFunOnFinite.symm fun ⟨k, t⟩ ↦ g k t
  let coeffVec : ι → (↥(allBoundedSumTuples a b) → ℚ) :=
    fun j m ↦ (F j).coeff (monom m.1)
  have hlinVec : LinearIndependent ℚ coeffVec := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum
    refine Fintype.linearIndependent_iff.1 hlin c ?_
    ext d
    rw [coeff_zero_apply]
    by_contra hd0
    have hd_supp : d ∈ (∑ j : ι, c j • F j).support := MvPolynomial.mem_support_iff.2 hd0
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hd_supp
    rcases Finset.exists_ne_zero_of_sum_ne_zero hd_supp with ⟨j, -, hcjF⟩
    rw [MvPolynomial.coeff_smul, smul_eq_mul] at hcjF
    have hdF : d ∈ (F j).support := MvPolynomial.mem_support_iff.2 (right_ne_zero_of_mul hcjF)
    let g : ∀ k : κ, Fin (a k) → ℕ := fun k t ↦ d ⟨k, t⟩
    have hgM : g ∈ allBoundedSumTuples a b := mem_allBoundedSumTuples.2 (hdeg j d hdF)
    have hmonom : monom g = d := by
      ext ⟨k, t⟩
      simp [monom, g]
    have hm0 := congrFun hsum ⟨g, hgM⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, coeffVec, hmonom]
      at hm0
    rw [MvPolynomial.coeff_sum] at hd0
    simp only [MvPolynomial.coeff_smul, smul_eq_mul] at hd0
    exact hd0 hm0
  have hcard_le := LinearIndependent.fintype_card_le_finrank hlinVec
  rw [Module.finrank_pi, Fintype.card_coe, card_allBoundedSumTuples] at hcard_le
  exact hcard_le

private noncomputable def partitePoly {κ β : Type*} [Fintype κ] {a : κ → ℕ}
    (pt : β → ℚ) (sB : κ → Finset β) : MvPolynomial (Σ k : κ, Fin (a k)) ℚ :=
  ∏ k : κ, ∏ y ∈ sB k, partiteFactor k (pt y)

private lemma eval_partitePoly {κ β : Type*} [Fintype κ] {a : κ → ℕ}
    (pt : β → ℚ) (sB : κ → Finset β) (P : κ → Polynomial ℚ)
    (hdeg : ∀ k, (P k).natDegree ≤ a k) (hp0 : ∀ k, (P k).coeff 0 = 1) :
    MvPolynomial.eval (fun (x : Σ k : κ, Fin (a k)) ↦ (P x.1).coeff (x.2.1 + 1))
        (partitePoly (a := a) pt sB) =
      ∏ k : κ, ∏ y ∈ sB k, (P k).eval (pt y) := by
  simp only [partitePoly, partiteFactor, map_prod, map_add, map_one, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun y _ ↦ ?_
  simpa only [mul_comm (pt y ^ _)] using one_add_sum_coeff_mul_pow_eq_eval (hdeg k) (hp0 k) (pt y)

private lemma blockDeg_partitePoly_le {κ β : Type*} [Fintype κ] {a b : κ → ℕ}
    (pt : β → ℚ) (sB : κ → Finset β) (hsB : ∀ k, #(sB k) ≤ b k)
    {d : (Σ k : κ, Fin (a k)) →₀ ℕ} (hd : d ∈ (partitePoly (a := a) pt sB).support) (k₀ : κ) :
    blockDeg k₀ d ≤ b k₀ := by
  let _ : DecidableEq κ := Classical.typeDecidableEq κ
  rw [partitePoly] at hd
  have hprod := blockDeg_le_of_mem_support_prod k₀ Finset.univ
    (fun k ↦ ∏ y ∈ sB k, partiteFactor (a := a) k (pt y))
    (fun k ↦ if k = k₀ then #(sB k) else 0)
    (fun k _ d' hd' ↦ by
      have hk := blockDeg_le_of_mem_support_prod k₀ (sB k)
        (fun y ↦ partiteFactor (a := a) k (pt y))
        (fun _ ↦ if k = k₀ then 1 else 0)
        (fun y _ d'' hd'' ↦ blockDeg_partiteFactor_le k₀ k (pt y) hd'')
        d' hd'
      refine hk.trans ?_
      split_ifs <;> simp)
    d hd
  have hsum : (∑ k : κ, if k = k₀ then #(sB k) else 0) = #(sB k₀) := by simp
  exact hprod.trans (hsum.trans_le (hsB k₀))

/-- **Alon's Partitioned Skew Bollobás Bound**: if `(A i, B i)` is an ordered cross-disjoint family
indexed by a finite linearly ordered type `ι` on a ground type `α` with a finite family of subsets
`X : κ → Finset α` covering every `A i` (`A i ⊆ Finset.univ.biUnion X`), and `#(A i ∩ X k) ≤ a k`
and `#(B i ∩ X k) ≤ b k` for all `i : ι` and `k : κ`, then
`Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k)`. -/
theorem card_le_prod_choose_add_of_isOrderedCrossDisjointPairs
    {α ι κ : Type*} [DecidableEq α] [Fintype ι] [LinearOrder ι] [Fintype κ]
    {X : κ → Finset α} {a b : κ → ℕ} {A B : ι → Finset α}
    (hcover : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (h : IsOrderedCrossDisjointPairs A B)
    (hA : ∀ i k, #(A i ∩ X k) ≤ a k)
    (hB : ∀ i k, #(B i ∩ X k) ≤ b k) :
    Fintype.card ι ≤ ∏ k : κ, (a k + b k).choose (a k) := by
  classical
  let U : Finset α := Finset.univ.biUnion fun i ↦ A i ∪ B i
  have hsubA : ∀ i, A i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hx⟩
  have hsubB : ∀ i, B i ⊆ U := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_right _ hx⟩
  let pt : ↥U → ℚ := fun u ↦ ((Fintype.equivFin ↥U u : ℕ) : ℚ) + 1
  have hpt0 : ∀ u : ↥U, pt u ≠ 0 := fun u ↦ by
    dsimp [pt]
    positivity
  have hpt_inj : Function.Injective pt := fun u₁ u₂ heq ↦ by
    have h1 : ((Fintype.equivFin ↥U u₁ : ℕ) : ℚ) = ((Fintype.equivFin ↥U u₂ : ℕ) : ℚ) := by
      dsimp [pt] at heq
      linarith
    exact (Fintype.equivFin ↥U).injective (Fin.ext (Nat.cast_injective h1))
  let sA : ι → κ → Finset ↥U := fun i k ↦ (A i ∩ X k).subtype (· ∈ U)
  let sB : ι → κ → Finset ↥U := fun j k ↦ (B j ∩ X k).subtype (· ∈ U)
  have hsA_card : ∀ i k, #(sA i k) ≤ a k := fun i k ↦ by
    have heq : #(sA i k) = #(A i ∩ X k) := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem
        (fun x hx ↦ hsubA i (Finset.mem_inter.1 hx).1)]
    exact heq.trans_le (hA i k)
  have hsB_card : ∀ j k, #(sB j k) ≤ b k := fun j k ↦ by
    have heq : #(sB j k) = #(B j ∩ X k) := by
      rw [Finset.card_subtype, Finset.filter_true_of_mem
        (fun x hx ↦ hsubB j (Finset.mem_inter.1 hx).1)]
    exact heq.trans_le (hB j k)
  let P : ι → κ → Polynomial ℚ := fun i k ↦ polyOfFinset pt (sA i k)
  let v : ι → (Σ k : κ, Fin (a k)) → ℚ := fun i x ↦ (P i x.1).coeff (x.2.1 + 1)
  have heval : ∀ i j : ι,
      MvPolynomial.eval (v i) (partitePoly (a := a) pt (sB j)) =
        ∏ k : κ, ∏ y ∈ sB j k, (P i k).eval (pt y) :=
    fun i j ↦ eval_partitePoly pt (sB j) (P i)
      (fun k ↦ (natDegree_polyOfFinset_le pt (sA i k)).trans (hsA_card i k))
      (fun k ↦ coeff_zero_polyOfFinset pt (sA i k))
  have heval_diag : ∀ i : ι, MvPolynomial.eval (v i) (partitePoly (a := a) pt (sB i)) ≠ 0 := by
    intro i h0
    rw [heval i i, Finset.prod_eq_zero_iff] at h0
    rcases h0 with ⟨k, -, hk0⟩
    rw [Finset.prod_eq_zero_iff] at hk0
    rcases hk0 with ⟨y, hyB, hy0⟩
    have hyA : y ∈ sA i k := (eval_polyOfFinset_eq_zero_iff hpt0 hpt_inj (sA i k) y).1 hy0
    exact Finset.disjoint_left.1 (h.disjoint i)
      (Finset.mem_inter.1 (Finset.mem_subtype.1 hyA)).1
      (Finset.mem_inter.1 (Finset.mem_subtype.1 hyB)).1
  have heval_lt : ∀ ⦃i j : ι⦄, i < j →
      MvPolynomial.eval (v i) (partitePoly (a := a) pt (sB j)) = 0 := by
    intro i j hij
    rcases Finset.not_disjoint_iff.1 (h.not_disjoint_of_lt hij) with ⟨x, hxA, hxB⟩
    rcases Finset.mem_biUnion.1 (hcover i hxA) with ⟨k, -, hxX⟩
    let y : ↥U := ⟨x, hsubA i hxA⟩
    have hyA : y ∈ sA i k := Finset.mem_subtype.2 (Finset.mem_inter.2 ⟨hxA, hxX⟩)
    have hyB : y ∈ sB j k := Finset.mem_subtype.2 (Finset.mem_inter.2 ⟨hxB, hxX⟩)
    rw [heval i j, Finset.prod_eq_zero_iff]
    refine ⟨k, Finset.mem_univ k, Finset.prod_eq_zero_iff.2 ⟨y, hyB, ?_⟩⟩
    exact (eval_polyOfFinset_eq_zero_iff hpt0 hpt_inj (sA i k) y).2 hyA
  exact card_le_prod_choose_of_linearIndependent_blockDeg
    (F := fun j ↦ partitePoly (a := a) pt (sB j))
    (linearIndependent_of_upperTriangular_eval heval_diag heval_lt)
    (fun j _ hd ↦ blockDeg_partitePoly_le pt (sB j) (hsB_card j) hd)

/-- If `X : Fin r → Finset (Fin n)` covers `Fin n` (`Finset.univ.biUnion X = Finset.univ` — holding
in particular for any pairwise-disjoint partition of `Fin n`) and `(A i, B i)` is an ordered
cross-disjoint family indexed by `Fin m` with `#(A i ∩ X k) = a k` and `#(B i ∩ X k) = b k` for all
`i : Fin m` and `k : Fin r`, then `m ≤ ∏ k : Fin r, (a k + b k).choose (a k)`. -/
theorem le_prod_choose_add_of_isOrderedCrossDisjointPairs_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {a b : Fin r → ℕ}
    {A B : Fin m → Finset (Fin n)}
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsOrderedCrossDisjointPairs A B)
    (hA : ∀ i k, #(A i ∩ X k) = a k)
    (hB : ∀ i k, #(B i ∩ X k) = b k) :
    m ≤ ∏ k : Fin r, (a k + b k).choose (a k) := by
  simpa only [Fintype.card_fin] using
    card_le_prod_choose_add_of_isOrderedCrossDisjointPairs
      (fun i ↦ hunion ▸ Finset.subset_univ (A i)) h
      (fun i k ↦ (hA i k).le) (fun i k ↦ (hB i k).le)

/-- **Frankl's Skew Two-Families Bound (`Fintype` form)**: if `(A i, B i)` is an ordered
cross-disjoint family indexed by a finite linearly ordered type `ι` on an arbitrary type `α` with
`#(A i) ≤ a` and `#(B i) ≤ b` for all `i : ι`, then `Fintype.card ι ≤ (a + b).choose a`. -/
theorem card_le_choose_add_of_isOrderedCrossDisjointPairs
    {α ι : Type*} [Fintype ι] [LinearOrder ι] {A B : ι → Finset α} {a b : ℕ}
    (h : IsOrderedCrossDisjointPairs A B)
    (hA : ∀ i, #(A i) ≤ a) (hB : ∀ i, #(B i) ≤ b) :
    Fintype.card ι ≤ (a + b).choose a := by
  classical
  let X : Unit → Finset α := fun _ ↦ Finset.univ.biUnion fun i ↦ A i ∪ B i
  have hcover : ∀ i, A i ⊆ Finset.univ.biUnion X := fun i x hx ↦
    Finset.mem_biUnion.2 ⟨(), Finset.mem_univ (),
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_union_left _ hx⟩⟩
  simpa using card_le_prod_choose_add_of_isOrderedCrossDisjointPairs
    (a := fun _ ↦ a) (b := fun _ ↦ b) hcover h
    (fun i _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans (hA i))
    (fun i _ ↦ (Finset.card_le_card Finset.inter_subset_left).trans (hB i))

/-- If `(A i, B i)` is an ordered cross-disjoint family indexed by `Fin m` of subsets of `Fin n`
with uniform sizes `#(A i) = a` and `#(B i) = b` for all `i`, then `m ≤ (a + b).choose a`. -/
theorem le_choose_add_of_isOrderedCrossDisjointPairs_fin
    {m n a b : ℕ} {A B : Fin m → Finset (Fin n)} (h : IsOrderedCrossDisjointPairs A B)
    (hA : ∀ i, #(A i) = a) (hB : ∀ i, #(B i) = b) : m ≤ (a + b).choose a := by
  simpa only [Fintype.card_fin] using
    card_le_choose_add_of_isOrderedCrossDisjointPairs h (fun i ↦ (hA i).le) (fun i ↦ (hB i).le)

end UniformPartiteSkew

section NonuniformPartiteSkew

/-- **Strengthened Partite Skew Set-Pairs Inequality**: for any finite index type `ι`, any finite
block index type `κ`, any family `X : κ → Finset α` covering every `A i`
(`A i ⊆ Finset.univ.biUnion X`), any skew cross-disjoint family `(A i, B i)` of finite subsets of
`α`, and any strictly ordered semifield `𝕜`,
`∑ i : ι, ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
  (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) ≤ 1`. -/
theorem sum_inv_prod_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs
    {α ι κ 𝕜 : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {X : κ → Finset α} {A B : ι → Finset α}
    (hcover : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (h : IsSkewCrossDisjointPairs A B) :
    ∑ i : ι, ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
      (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) ≤ 1 := by
  classical
  let Ω := ∀ k : κ, Numbering (Option ↥(X k))
  let A' : ι → ∀ k : κ, Finset ↥(X k) := fun i k ↦ (A i ∩ X k).subtype (· ∈ X k)
  let B' : ι → ∀ k : κ, Finset ↥(X k) := fun i k ↦ (B i ∩ X k).subtype (· ∈ X k)
  let E : ι → Finset Ω := fun i ↦
    Fintype.piFinset fun k : κ ↦ Numbering.sentinelSeparatingFinset (A' i k) (B' i k)
  have hdisjE : Pairwise fun i j ↦ Disjoint (E i) (E j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro σ hσi hσj
    have hcross : ∀ k : κ, Disjoint (A i ∩ X k) (B j ∩ X k) ∧
        Disjoint (A j ∩ X k) (B i ∩ X k) := by
      intro k
      have hi := Numbering.mem_sentinelSeparatingFinset.1 (Fintype.mem_piFinset.1 hσi k)
      have hj := Numbering.mem_sentinelSeparatingFinset.1 (Fintype.mem_piFinset.1 hσj k)
      rcases hi.disjoint_cross hj with ⟨h1, h2⟩
      exact ⟨(disjoint_subtype_inter_iff (A i) (B j) (X k)).1 h1,
        (disjoint_subtype_inter_iff (A j) (B i) (X k)).1 h2⟩
    have hAB₁ : Disjoint (A i) (B j) :=
      (forall_disjoint_inter_iff_of_subset_biUnion (hcover i)).1 fun k ↦ (hcross k).1
    have hAB₂ : Disjoint (A j) (B i) :=
      (forall_disjoint_inter_iff_of_subset_biUnion (hcover j)).1 fun k ↦ (hcross k).2
    rcases h.not_disjoint_or hij with h1 | h2
    · exact h1 hAB₁
    · exact h2 hAB₂
  have hcardΩ : Fintype.card Ω = ∏ k : κ, (Fintype.card (Option ↥(X k)))! := by
    rw [Fintype.card_pi]
    exact Finset.prod_congr rfl fun k _ ↦ Fintype.card_numbering
  have hsumE : ∑ i : ι, #(E i) ≤ Fintype.card Ω := by
    calc
      ∑ i : ι, #(E i) = #(Finset.univ.biUnion E) :=
        (Finset.card_biUnion fun i _ j _ hij ↦ hdisjE hij).symm
      _ ≤ #(Finset.univ : Finset Ω) := Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card Ω := Finset.card_univ
  have hΩ_pos : (0 : 𝕜) < (Fintype.card Ω : 𝕜) := by
    rw [hcardΩ]
    exact Nat.cast_pos.2 (Finset.prod_pos fun k _ ↦ Nat.factorial_pos _)
  have hterm : ∀ i : ι,
      ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
        (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) =
        (#(E i) : 𝕜) / (Fintype.card Ω : 𝕜) := by
    intro i
    let d : κ → ℕ := fun k ↦ (1 + #(A i ∩ X k) + #(B i ∩ X k)) *
      (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k)
    have hd_pos : 0 < ∏ k : κ, d k := Finset.prod_pos fun k _ ↦
      Nat.mul_pos (by omega) (PaperLib.Nat.choose_add_pos #(A i ∩ X k) #(B i ∩ X k))
    have hd_ne : ((∏ k : κ, d k : ℕ) : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 hd_pos.ne'
    have hd_cast :
        (∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
          (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)) =
          ((∏ k : κ, d k : ℕ) : 𝕜) := by
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      push_cast [d]
      rfl
    have hid_nat : #(E i) * ∏ k : κ, d k = Fintype.card Ω := by
      rw [Fintype.card_piFinset, hcardΩ, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      have hdisj_ik : Disjoint (A' i k) (B' i k) :=
        (disjoint_subtype_inter_iff (A i) (B i) (X k)).2
          ((h.disjoint i).mono Finset.inter_subset_left Finset.inter_subset_left)
      have hnat := Numbering.card_sentinelSeparatingFinset_mul_choose hdisj_ik
      rwa [card_subtype_inter_eq (A i) (X k), card_subtype_inter_eq (B i) (X k)] at hnat
    have hid : (#(E i) : 𝕜) * ((∏ k : κ, d k : ℕ) : 𝕜) = (Fintype.card Ω : 𝕜) := by
      exact_mod_cast hid_nat
    rw [hd_cast]
    apply mul_left_cancel₀ hd_ne
    rw [mul_inv_cancel₀ hd_ne, mul_div_assoc', mul_comm, hid, div_self hΩ_pos.ne']
  calc
    ∑ i : ι, ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
        (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹)
        = ∑ i : ι, (#(E i) : 𝕜) / (Fintype.card Ω : 𝕜) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
    _ = (∑ i : ι, (#(E i) : 𝕜)) / (Fintype.card Ω : 𝕜) := (Finset.sum_div _ _ _).symm
    _ ≤ (Fintype.card Ω : 𝕜) / (Fintype.card Ω : 𝕜) := by
          refine div_le_div_of_nonneg_right ?_ hΩ_pos.le
          rw [← Nat.cast_sum]
          exact Nat.cast_le.2 hsumE
    _ = 1 := div_self hΩ_pos.ne'

/-- **Partite Skew Set-Pairs Inequality (`Fintype` form)**: for any finite index type `ι`, any
finite block index type `κ`, any family `X : κ → Finset α` covering every `A i`
(`A i ⊆ Finset.univ.biUnion X`), any skew cross-disjoint family `(A i, B i)` of finite subsets of
`α`, and any strictly ordered semifield `𝕜`,
`∑ i : ι, ((∏ k : κ, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)⁻¹) ≤
  ∏ k : κ, (1 + (#(X k) : 𝕜))`. -/
theorem sum_inv_prod_choose_add_le_prod_one_add_card_of_isSkewCrossDisjointPairs
    {α ι κ 𝕜 : Type*} [DecidableEq α] [Fintype ι] [Fintype κ]
    [Semifield 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    {X : κ → Finset α} {A B : ι → Finset α}
    (hcover : ∀ i, A i ⊆ Finset.univ.biUnion X)
    (h : IsSkewCrossDisjointPairs A B) :
    ∑ i : ι, ((∏ k : κ, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)⁻¹) ≤
      ∏ k : κ, (1 + (#(X k) : 𝕜)) := by
  let P : 𝕜 := ∏ k : κ, (1 + (#(X k) : 𝕜))
  have hP_nonneg : 0 ≤ P := Finset.prod_nonneg fun k _ ↦
    add_nonneg zero_le_one (Nat.cast_nonneg _)
  have hterm : ∀ i : ι,
      ((∏ k : κ, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)⁻¹) ≤
        P * ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
          (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) := by
    intro i
    let s : 𝕜 := ∏ k : κ, (1 + (#(A i ∩ X k) : 𝕜) + (#(B i ∩ X k) : 𝕜))
    let c : 𝕜 := ∏ k : κ, (((#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℕ) : 𝕜)
    have hc_eq : c = (∏ k : κ, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜) := by
      simp [c]
    have hs_pos : 0 < s := Finset.prod_pos fun k _ ↦ by
      have hpos_nat : 0 < 1 + #(A i ∩ X k) + #(B i ∩ X k) := by omega
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_pos.2 hpos_nat : (0 : 𝕜) < _)
    have hc_pos : 0 < c := Finset.prod_pos fun k _ ↦
      Nat.cast_pos.2 (PaperLib.Nat.choose_add_pos #(A i ∩ X k) #(B i ∩ X k))
    have hs_le : s ≤ P := by
      refine Finset.prod_le_prod₀ (fun k _ ↦ by positivity) (fun k _ ↦ ?_)
      have hle_nat : 1 + #(A i ∩ X k) + #(B i ∩ X k) ≤ 1 + #(X k) := by
        have := card_inter_add_card_inter_le (S := X k) (h.disjoint i)
        omega
      simpa only [Nat.cast_add, Nat.cast_one] using (Nat.cast_le.2 hle_nat : (_ : 𝕜) ≤ _)
    have hprod_eq :
        s * c = ∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
          (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜) := by
      dsimp [s, c]
      rw [← Finset.prod_mul_distrib]
    have heq : c⁻¹ = s * (s * c)⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
    rw [← hc_eq, ← hprod_eq, heq]
    exact mul_le_mul_of_nonneg_right hs_le (inv_nonneg.2 (mul_pos hs_pos hc_pos).le)
  calc
    ∑ i : ι, ((∏ k : κ, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜)⁻¹)
        ≤ ∑ i : ι, P * ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
            (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) :=
          Finset.sum_le_sum fun i _ ↦ hterm i
    _ = P * ∑ i : ι, ((∏ k : κ, ((1 + #(A i ∩ X k) + #(B i ∩ X k)) *
          (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : 𝕜))⁻¹) :=
          (Finset.mul_sum _ _ _).symm
    _ ≤ P * 1 := mul_le_mul_of_nonneg_left
          (sum_inv_prod_one_add_mul_choose_le_one_of_isSkewCrossDisjointPairs hcover h) hP_nonneg
    _ = P := mul_one P

/-- If `X : Fin r → Finset (Fin n)` covers `Fin n` (`Finset.univ.biUnion X = Finset.univ`) and
`(A i, B i)` is an ordered cross-disjoint family indexed by `Fin m`, then
`∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  ∏ k : Fin r, (1 + (#(X k) : ℝ))`. -/
theorem sum_inv_prod_choose_add_le_prod_one_add_card_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      ∏ k : Fin r, (1 + (#(X k) : ℝ)) :=
  sum_inv_prod_choose_add_le_prod_one_add_card_of_isSkewCrossDisjointPairs
    (fun i ↦ hunion ▸ Finset.subset_univ (A i)) h.isSkewCrossDisjointPairs

/-- For any partition of `Fin n` into `r ≥ 1` pairwise-disjoint blocks `X : Fin r → Finset (Fin n)`
with `Finset.univ.biUnion X = Finset.univ` and any ordered cross-disjoint family `(A i, B i)`
indexed by `Fin m`,
`∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  ∏ k : Fin r, (1 + (#(X k) : ℝ))` and `∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤ (1 + (n : ℝ) / r) ^ r`. -/
theorem sum_inv_prod_choose_add_le_prod_and_one_add_div_pow_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hr : 1 ≤ r)
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      ∏ k : Fin r, (1 + (#(X k) : ℝ)) ∧
      ∏ k : Fin r, (1 + (#(X k) : ℝ)) ≤ (1 + (n : ℝ) / r) ^ r :=
  ⟨sum_inv_prod_choose_add_le_prod_one_add_card_fin hunion h,
    prod_one_add_card_le_one_add_div_pow hr hdisj hunion⟩

/-- For any partition of `Fin n` into `r ≥ 1` pairwise-disjoint blocks `X : Fin r → Finset (Fin n)`
with `Finset.univ.biUnion X = Finset.univ` and any ordered cross-disjoint family `(A i, B i)`
indexed by `Fin m`,
`∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  (1 + (n : ℝ) / r) ^ r`. -/
theorem sum_inv_prod_choose_add_le_one_add_div_pow_fin
    {m n r : ℕ} {X : Fin r → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hr : 1 ≤ r)
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      (1 + (n : ℝ) / r) ^ r := by
  obtain ⟨h₁, h₂⟩ := sum_inv_prod_choose_add_le_prod_and_one_add_div_pow_fin hr hdisj hunion h
  exact h₁.trans h₂

/-- Single-block (`r = 1`) specialization of the partite skew set-pairs inequality: when
`X : Fin 1 → Finset (Fin n)` covers `Fin n`, any ordered cross-disjoint family `(A i, B i)` indexed
by `Fin m` satisfies
`∑ i : Fin m, ((∏ k : Fin 1, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
  1 + (n : ℝ)`. -/
theorem sum_inv_prod_choose_add_le_one_add_fin_one
    {m n : ℕ} {X : Fin 1 → Finset (Fin n)} {A B : Fin m → Finset (Fin n)}
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (h : IsOrderedCrossDisjointPairs A B) :
    ∑ i : Fin m, ((∏ k : Fin 1, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) ≤
      1 + (n : ℝ) := by
  have hle := sum_inv_prod_choose_add_le_prod_one_add_card_fin hunion h
  have hX0 : X 0 = Finset.univ := by
    have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    rwa [huniv1, Finset.singleton_biUnion] at hunion
  simpa only [Fin.prod_univ_one, hX0, Finset.card_univ, Fintype.card_fin] using hle

end NonuniformPartiteSkew

section TightnessAndWitnesses

private noncomputable def decreasingSubsetsList (n : ℕ) : List (Finset (Fin n)) :=
  (Finset.univ : Finset (Finset (Fin n))).toList.mergeSort (fun S T ↦ decide (#T ≤ #S))

private lemma length_decreasingSubsetsList (n : ℕ) :
    (decreasingSubsetsList n).length = 2 ^ n := by
  rw [decreasingSubsetsList, (List.mergeSort_perm _ _).length_eq, Finset.length_toList,
    Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private noncomputable def decreasingSubsetsEquiv (n : ℕ) : Fin (2 ^ n) ≃ Finset (Fin n) := by
  let f : Fin (2 ^ n) → Finset (Fin n) :=
    fun i ↦ (decreasingSubsetsList n)[i.1]'(i.2.trans_eq (length_decreasingSubsetsList n).symm)
  have hnodup : (decreasingSubsetsList n).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)
  have hinj : Function.Injective f := fun _ _ hij ↦ Fin.ext (hnodup.getElem_inj_iff.1 hij)
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
    ⟨hinj, by rw [Fintype.card_fin, Fintype.card_finset, Fintype.card_fin]⟩)

private lemma card_decreasingSubsetsEquiv_anti (n : ℕ) {i j : Fin (2 ^ n)} (hij : i ≤ j) :
    #(decreasingSubsetsEquiv n j) ≤ #(decreasingSubsetsEquiv n i) := by
  rcases hij.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hsorted : (decreasingSubsetsList n).Pairwise (fun S T ↦ decide (#T ≤ #S) = true) :=
      List.pairwise_mergeSort (le := fun S T : Finset (Fin n) ↦ decide (#T ≤ #S))
        (fun _ _ _ h₁ h₂ ↦ decide_eq_true (le_trans (of_decide_eq_true h₂) (of_decide_eq_true h₁)))
        (fun S T ↦ Bool.or_eq_true_iff.2 ((le_total #T #S).imp decide_eq_true decide_eq_true)) _
    exact of_decide_eq_true (List.pairwise_iff_getElem.1 hsorted i.1 j.1
      (i.2.trans_eq (length_decreasingSubsetsList n).symm)
      (j.2.trans_eq (length_decreasingSubsetsList n).symm) hlt)

private lemma isOrderedCrossDisjointPairs_decreasingSubsetsEquiv (n : ℕ) :
    IsOrderedCrossDisjointPairs (decreasingSubsetsEquiv n)
      (fun i ↦ (decreasingSubsetsEquiv n i)ᶜ) := by
  refine ⟨fun _ ↦ disjoint_compl_right, fun i j hij hdisj ↦ hij.ne <|
    (decreasingSubsetsEquiv n).injective <| Finset.eq_of_subset_of_card_le
      (fun x hx ↦ by_contra fun hxj ↦ Finset.disjoint_left.1 hdisj hx (Finset.mem_compl.2 hxj))
      (card_decreasingSubsetsEquiv_anti n hij.le)⟩

private def partitionTraceEquiv {n r : ℕ} {X : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ) :
    Finset (Fin n) ≃ ∀ k : Fin r, Finset ↥(X k) where
  toFun S k := (S ∩ X k).subtype (· ∈ X k)
  invFun T := Finset.univ.biUnion fun k ↦ (T k).map (Function.Embedding.subtype (· ∈ X k))
  left_inv S := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Finset.mem_subtype, Function.Embedding.coe_subtype, Finset.mem_inter]
    constructor
    · rintro ⟨k, u, ⟨huS, _⟩, rfl⟩
      exact huS
    · intro hxS
      have hxU : x ∈ Finset.univ.biUnion X := hunion.symm ▸ Finset.mem_univ x
      rcases Finset.mem_biUnion.1 hxU with ⟨k, -, hxX⟩
      exact ⟨k, ⟨x, hxX⟩, ⟨hxS, hxX⟩, rfl⟩
  right_inv T := by
    ext k u
    simp only [Finset.mem_subtype, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨k', v, hvT, hvu⟩, _⟩
      have huX' : u.1 ∈ X k' := hvu ▸ v.2
      have hkk' : k' = k := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj hne) huX' u.2
      subst hkk'
      have hv_eq : v = u := Subtype.ext hvu
      exact hv_eq ▸ hvT
    · intro huT
      exact ⟨⟨k, u, huT, rfl⟩, u.2⟩

private lemma sum_inv_choose_card_eq_one_add {Y : Type*} [Fintype Y] :
    ∑ U : Finset Y, (((Fintype.card Y).choose #U : ℝ)⁻¹) = 1 + (Fintype.card Y : ℝ) := by
  classical
  have hmaps : ∀ U ∈ (Finset.univ : Finset (Finset Y)), #U ∈ Finset.range (Fintype.card Y + 1) :=
    fun U _ ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.card_le_univ U))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber : ∀ a ∈ Finset.range (Fintype.card Y + 1),
      ∑ U ∈ {U ∈ (Finset.univ : Finset (Finset Y)) | #U = a},
        (((Fintype.card Y).choose #U : ℝ)⁻¹) = 1 := by
    intro a ha
    have hpow : {U ∈ (Finset.univ : Finset (Finset Y)) | #U = a} =
        (Finset.univ : Finset Y).powersetCard a := by ext U; simp [Finset.mem_powersetCard]
    have hpos : (((Fintype.card Y).choose a : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 ha))).ne'
    rw [Finset.sum_congr rfl (fun U hU ↦ by rw [(Finset.mem_filter.1 hU).2]),
      Finset.sum_const, hpow, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hpos]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_range, nsmul_one]
  push_cast
  ring

/-- **Tightness of the Partite Skew Set-Pairs Inequality (Partition Form)**: for every `n, r : ℕ`
and every pairwise-disjoint partition `X : Fin r → Finset (Fin n)` with
`Finset.univ.biUnion X = Finset.univ`, enumerating all `2 ^ n` subsets of `Fin n` in decreasing
order of cardinality with `B i = (A i)ᶜ` yields an ordered cross-disjoint family attaining exact
equality
`∑ i : Fin (2 ^ n), ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) =
  ∏ k : Fin r, (1 + (#(X k) : ℝ))`. -/
theorem exists_isOrderedCrossDisjointPairs_eq_prod_one_add_card
    {n r : ℕ} {X : Fin r → Finset (Fin n)}
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ) :
    ∃ A B : Fin (2 ^ n) → Finset (Fin n),
      (∀ i, B i = (A i)ᶜ) ∧
      (∀ ⦃i j : Fin (2 ^ n)⦄, i ≤ j → #(A j) ≤ #(A i)) ∧
      IsOrderedCrossDisjointPairs A B ∧
      ∑ i : Fin (2 ^ n),
        ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) =
          ∏ k : Fin r, (1 + (#(X k) : ℝ)) := by
  let A : Fin (2 ^ n) → Finset (Fin n) := decreasingSubsetsEquiv n
  let B : Fin (2 ^ n) → Finset (Fin n) := fun i ↦ (A i)ᶜ
  refine ⟨A, B, fun _ ↦ rfl, fun _ _ hij ↦ card_decreasingSubsetsEquiv_anti n hij,
    isOrderedCrossDisjointPairs_decreasingSubsetsEquiv n, ?_⟩
  have hinter_sum : ∀ (S : Finset (Fin n)) (k : Fin r),
      #(S ∩ X k) + #(Sᶜ ∩ X k) = #(X k) := by
    intro S k
    have hdisj_inter : Disjoint (S ∩ X k) (Sᶜ ∩ X k) :=
      disjoint_compl_right.mono Finset.inter_subset_left Finset.inter_subset_left
    have hunion_inter : (S ∩ X k) ∪ (Sᶜ ∩ X k) = X k := by
      rw [← Finset.union_inter_distrib_right, Finset.union_compl, Finset.univ_inter]
    rw [← Finset.card_union_of_disjoint hdisj_inter, hunion_inter]
  let e := partitionTraceEquiv hdisj hunion
  calc
    ∑ i : Fin (2 ^ n),
        ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹)
        = ∑ S : Finset (Fin n),
            ((∏ k : Fin r, (#(S ∩ X k) + #(Sᶜ ∩ X k)).choose #(S ∩ X k) : ℝ)⁻¹) :=
          Equiv.sum_comp (decreasingSubsetsEquiv n) fun S ↦
            ((∏ k : Fin r, (#(S ∩ X k) + #(Sᶜ ∩ X k)).choose #(S ∩ X k) : ℝ)⁻¹)
    _ = ∑ S : Finset (Fin n),
          ((∏ k : Fin r, (#(X k)).choose #(e S k) : ℝ)⁻¹) := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          congr 1
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [hinter_sum S k, ← card_subtype_inter_eq S (X k)]
          rfl
    _ = ∑ T : (∀ k : Fin r, Finset ↥(X k)),
          ∏ k : Fin r, (((#(X k)).choose #(T k) : ℝ)⁻¹) := by
          rw [← Equiv.sum_comp e.symm]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          rw [e.apply_symm_apply, ← Finset.prod_inv_distrib]
    _ = ∏ k : Fin r, ∑ U : Finset ↥(X k), (((#(X k)).choose #U : ℝ)⁻¹) :=
          (Fintype.prod_sum fun k U ↦ (((#(X k)).choose #U : ℝ)⁻¹)).symm
    _ = ∏ k : Fin r, (1 + (#(X k) : ℝ)) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          simpa only [Fintype.card_coe] using sum_inv_choose_card_eq_one_add (Y := ↥(X k))

/-- **Tightness of the Partite Skew Set-Pairs Inequality (Equal-Block AM-GM Form)**: whenever
`1 ≤ r` and `X : Fin r → Finset (Fin n)` partitions `Fin n` into `r` pairwise-disjoint blocks of
equal size `#(X k) = n / r`, the cardinality-descending complementary family `(A i, A iᶜ)` attains
exact equality `(1 + (n : ℝ) / r) ^ r`. -/
theorem exists_isOrderedCrossDisjointPairs_eq_one_add_div_pow
    {n r : ℕ} {X : Fin r → Finset (Fin n)} (hr : 1 ≤ r)
    (hdisj : Pairwise fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂))
    (hunion : Finset.univ.biUnion X = Finset.univ)
    (heq : ∀ k : Fin r, #(X k) = n / r) :
    ∃ A B : Fin (2 ^ n) → Finset (Fin n),
      (∀ i, B i = (A i)ᶜ) ∧
      (∀ ⦃i j : Fin (2 ^ n)⦄, i ≤ j → #(A j) ≤ #(A i)) ∧
      IsOrderedCrossDisjointPairs A B ∧
      ∑ i : Fin (2 ^ n),
        ((∏ k : Fin r, (#(A i ∩ X k) + #(B i ∩ X k)).choose #(A i ∩ X k) : ℝ)⁻¹) =
          (1 + (n : ℝ) / r) ^ r := by
  obtain ⟨A, B, hB, hanti, hord, hsum⟩ :=
    exists_isOrderedCrossDisjointPairs_eq_prod_one_add_card hdisj hunion
  refine ⟨A, B, hB, hanti, hord, hsum.trans ?_⟩
  have hsum_card : ∑ k : Fin r, #(X k) = n := by
    simpa only [Fintype.card_fin] using
      sum_card_of_pairwise_disjoint_biUnion_eq_univ hdisj hunion
  have hmul_nat : r * (n / r) = n := by
    simpa only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using
      hsum_card
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hdiv : ((n / r : ℕ) : ℝ) = (n : ℝ) / (r : ℝ) := by
    rw [eq_div_iff hr_ne, mul_comm]
    exact_mod_cast hmul_nat
  calc
    ∏ k : Fin r, (1 + (#(X k) : ℝ))
        = ∏ _k : Fin r, (1 + (n : ℝ) / r) := by
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [heq k, hdiv]
    _ = (1 + (n : ℝ) / r) ^ r := by simp

/-- Multi-block intended-domain witness on `Fin 4` (`r = 2`): exhibits the partition
`X = ![{0, 1}, {2, 3}]` into two disjoint blocks of size `2`, an ordered cross-disjoint 3-pair
family `(A, B)` that is not symmetrically cross-disjoint (`¬ IsCrossDisjointPairs A B`) and obeys
positive block bounds `#(A i ∩ X k) ≤ 1` and `#(B i ∩ X k) ≤ 1`, and a block-uniform 4-pair family
`(A', B')` with `#(A' i ∩ X k) = 1` and `#(B' i ∩ X k) = 1` attaining Alon's bound `4`. -/
theorem exists_partite_isOrderedCrossDisjointPairs_fin_four :
    Nontrivial (Fin 4) ∧
      ∃ X : Fin 2 → Finset (Fin 4),
        Pairwise (fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂)) ∧
        Finset.univ.biUnion X = Finset.univ ∧
        (∀ k : Fin 2, #(X k) = 2) ∧
        (∃ A B : Fin 3 → Finset (Fin 4),
          IsOrderedCrossDisjointPairs A B ∧
          ¬ IsCrossDisjointPairs A B ∧
          (∀ i k, #(A i ∩ X k) ≤ 1 ∧ #(B i ∩ X k) ≤ 1)) ∧
        (∃ A' B' : Fin 4 → Finset (Fin 4),
          IsOrderedCrossDisjointPairs A' B' ∧
          (∀ i k, #(A' i ∩ X k) = 1 ∧ #(B' i ∩ X k) = 1) ∧
          Fintype.card (Fin 4) = ∏ _k : Fin 2, (1 + 1).choose 1) := by
  let X : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2, 3}]
  let A : Fin 3 → Finset (Fin 4) := ![{0, 2}, {0}, {2}]
  let B : Fin 3 → Finset (Fin 4) := ![{1, 3}, {2}, {0}]
  let A' : Fin 4 → Finset (Fin 4) := ![{0, 2}, {0, 3}, {1, 2}, {1, 3}]
  let B' : Fin 4 → Finset (Fin 4) := ![{1, 3}, {1, 2}, {0, 3}, {0, 2}]
  refine ⟨inferInstance, X, ?_, by decide, by decide, ⟨A, B, ?_, ?_, by decide⟩,
    ⟨A', B', ?_, by decide, by decide⟩⟩
  · intro k₁ k₂ hk; revert k₁ k₂ hk; decide
  · refine ⟨by decide, fun i j hij ↦ ?_⟩; revert i j hij; decide
  · intro hcross
    have h10 := hcross.not_disjoint (by decide : (1 : Fin 3) ≠ 0)
    revert h10; decide
  · refine ⟨by decide, fun i j hij ↦ ?_⟩; revert i j hij; decide

/-- Joint multi-block intended-domain witness on `Fin 6` (`r = 2`): exhibits a partition
`X : Fin 2 → Finset (Fin 6)` into two disjoint blocks of size `3` and a 4-pair family `(A, B)` with
exact positive uniform block sizes `#(A i ∩ X k) = 1` and `#(B i ∩ X k) = 1` that is ordered
cross-disjoint, refutes symmetric cross-disjointness (`¬ IsCrossDisjointPairs A B`), and attains
Alon's bound `4 = ∏ k : Fin 2, (1 + 1).choose 1`. -/
theorem exists_partite_uniform_isOrderedCrossDisjointPairs_fin_six :
    Nontrivial (Fin 6) ∧
      ∃ (X : Fin 2 → Finset (Fin 6)) (A B : Fin 4 → Finset (Fin 6)),
        Pairwise (fun k₁ k₂ ↦ Disjoint (X k₁) (X k₂)) ∧
        Finset.univ.biUnion X = Finset.univ ∧
        (∀ k : Fin 2, #(X k) = 3) ∧
        IsOrderedCrossDisjointPairs A B ∧
        ¬ IsCrossDisjointPairs A B ∧
        (∀ i k, #(A i ∩ X k) = 1 ∧ #(B i ∩ X k) = 1) ∧
        Fintype.card (Fin 4) = ∏ _k : Fin 2, (1 + 1).choose 1 := by
  let X : Fin 2 → Finset (Fin 6) := ![{0, 1, 2}, {3, 4, 5}]
  let A : Fin 4 → Finset (Fin 6) := ![{0, 3}, {0, 5}, {2, 3}, {2, 5}]
  let B : Fin 4 → Finset (Fin 6) := ![{1, 4}, {1, 3}, {0, 4}, {0, 3}]
  refine ⟨inferInstance, X, A, B, ?_, by decide, by decide, ?_, ?_, by decide, by decide⟩
  · intro k₁ k₂ hk; revert k₁ k₂ hk; decide
  · refine ⟨by decide, fun i j hij ↦ ?_⟩; revert i j hij; decide
  · intro hcross
    have h30 := hcross.not_disjoint (by decide : (3 : Fin 4) ≠ 0)
    revert h30; decide

end TightnessAndWitnesses

end Finset
