module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karlee J. Westrem, "A New Symmetric
   Function Identity With an Application to symmetric group character values",
   arXiv:2410.04644 (v1), https://arxiv.org/abs/2410.04644v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_04644/README.md.
-/

public import PaperLib.Combinatorics.SymmetricFunction.Bases
public import Papers.arxiv_2410_04644.InverseKostka
public import Papers.arxiv_2410_04644.PartitionMultiset

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-!
# Alternating Power-Sum Identity over $\mathrm{Ev}(\lambda)$

This module formalizes the main symmetric function identity and its $2r$-tuple monomial
cancellation proof from Karlee J. Westrem, *A New Symmetric Function Identity With an Application
to symmetric group character values* (`arXiv:2410.04644v1`), under standard Lean axioms, together
with the degree-$6$ worked example at $\lambda = (2, 1)$ and a formal disproof of the intermediate
sign typo in that example.

For a partition $\lambda = (\lambda_1, \dots, \lambda_r) \vdash n$, Westrem proves that the
length-signed sum of power-sum symmetric functions over Amdeberhan's multiset
$\mathrm{Ev}(\lambda)$ satisfies
$$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} p_{\tilde{\lambda}}
  = 2^r \prod_{i=1}^r m_{(\lambda_i, \lambda_i)}.$$
We formalize both the factorized product expansion across Boolean choices on the parts of
$\lambda$ and Westrem's $2r$-tuple monomial cancellation proof via diagonal-position subsets and
alternating binomial sums, establishing the identity in finite alphabets `MvPolynomial σ R`, the
graded ring `TauCeti.SymmetricFunction R`, and homogeneous degree $2n$
`TauCeti.stableSymmetricSubmodule R (2 * n)`.

## Main declarations

- **Single-part power-sum and factorized $\mathrm{Ev}(\lambda)$ expansions**:
  - `Papers.arxiv_2410_04644.psum_eq_msymm_indiscrete`,
    `Papers.arxiv_2410_04644.stablePsum_eq_stableMsymm_indiscrete`, and
    `Papers.arxiv_2410_04644.of_stablePsumPart_eq_prod_of_stableMsymm_indiscrete`: single-row
    monomial identity $p_k = m_{(k)}$ ($k \ge 1$) and multiplicative expansion of $p_\mu$.
  - `Papers.arxiv_2410_04644.psumPart_evChoice` and
    `Papers.arxiv_2410_04644.neg_one_pow_mul_psumPart_evChoice`: unsigned and signed factorized
    product formulas for $p_{\tilde{\lambda}}$ on each choice
    $\tilde{\lambda} = \mathrm{evChoice}(\lambda, c)$.
  - `Papers.arxiv_2410_04644.sum_ev_alternating_psumPart_eq_prod_psum_sq_sub` and
    `Papers.arxiv_2410_04644.sum_ev_alternating_psumPart_eq_list_prod`: factorized product
    expansion $\prod_i (p_{\lambda_i}^2 - p_{2\lambda_i})$ in sorted-index and list-parts forms.
- **$2r$-tuple monomial cancellation proof**:
  - `Papers.arxiv_2410_04644.pairTupleMonomial`, `Papers.arxiv_2410_04644.IsChoiceCompatible`,
    and `Papers.arxiv_2410_04644.diagPositions`: un-rearranged $2r$-factor monomials
    $\prod_{k=1}^r x_{i_k}^{\lambda_k} x_{j_k}^{\lambda_k}$, compatibility with Boolean choices,
    and diagonal index sets $\{s \mid i_s = j_s\}$.
  - `Papers.arxiv_2410_04644.sum_evChoice_eq_sum_pairTupleMonomial`: expansion of the signed sum
    over $\mathrm{Ev}(\lambda)$ into compatible-choice weights on $2r$-tuples.
  - `Papers.arxiv_2410_04644.sum_isChoiceCompatible_neg_one_pow_eq_sum_range_choose`,
    `Papers.arxiv_2410_04644.sum_isChoiceCompatible_neg_one_pow_eq_zero_of_pos`, and
    `Papers.arxiv_2410_04644.sum_isChoiceCompatible_neg_one_pow_eq_ite`: evaluation of the
    compatible-choice signed weight as $\sum_{m=0}^t (-1)^{2r - (t - m)} \binom{t}{m}$, vanishing
    for $t > 0$, and reducing to $1$ at $t = 0$.
  - `Papers.arxiv_2410_04644.sum_ev_alternating_psumPart_eq_sum_offDiag_pairTupleMonomial` and
    `Papers.arxiv_2410_04644.sum_offDiag_pairs_eq_two_mul_msymm_doublePart`: survivor sum over
    off-diagonal $2r$-tuples $i_k \ne j_k$ and factorwise pair grouping into
    $2 m_{(\lambda_k, \lambda_k)}$.
- **Main identity in finite alphabets, graded ring, and homogeneous degree $2n$**:
  - `Papers.arxiv_2410_04644.sum_ev_alternating_psumPart`: finite-alphabet identity in
    `MvPolynomial σ R`.
  - `Papers.arxiv_2410_04644.sum_ev_alternating_of_stablePsumPart`: graded-ring identity in
    `TauCeti.SymmetricFunction R`.
  - `Papers.arxiv_2410_04644.sum_ev_alternating_stablePsumPart`: homogeneous degree-$2n$
    identity in `TauCeti.stableSymmetricSubmodule R (2 * n)`.
- **Worked evaluation at $\lambda = (2, 1)$ and intermediate sign-discrepancy counterexample**:
  - `Papers.arxiv_2410_04644.partition21`, `Papers.arxiv_2410_04644.ev_partition21`,
    `Papers.arxiv_2410_04644.of_stableMsymm_four_mul_two`,
    `Papers.arxiv_2410_04644.of_stableMsymm_four_mul_one_sq`,
    `Papers.arxiv_2410_04644.of_stableMsymm_two_pow_three`,
    `Papers.arxiv_2410_04644.of_stableMsymm_two_sq_mul_one_sq`,
    `Papers.arxiv_2410_04644.sum_ev_partition21_eq_psumPart`,
    `Papers.arxiv_2410_04644.sum_ev_partition21_eq_single_msymm`,
    `Papers.arxiv_2410_04644.sum_ev_partition21_eq_linear_msymm`, and
    `Papers.arxiv_2410_04644.sum_ev_partition21_eq_four_mul_doublePart`.
  - `Papers.arxiv_2410_04644.literal_seventeen_term_sum_partition21_eq` and
    `Papers.arxiv_2410_04644.literal_seventeen_term_sum_partition21_ne`: evaluation and
    disproof of the literal $17$-term intermediate display with $+ m_{(6)}$ in place of $- m_{(6)}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2410.04644v1`)

- Section 2, lines 98–105 (monomial and power-sum symmetric functions $p_n = m_n$ and
  $p_\lambda = p_{\lambda_1} p_{\lambda_2} \cdots$): `psum_eq_msymm_indiscrete`,
  `stablePsum_eq_stableMsymm_indiscrete`, `of_stablePsumPart_eq_prod_of_stableMsymm_indiscrete`.
- Section 2, Theorem 2.1 (`\label{main-result}`, lines 113–117):
  `sum_ev_alternating_psumPart`, `sum_ev_alternating_of_stablePsumPart`,
  `sum_ev_alternating_stablePsumPart`.
- Section 2, Example 2.2 (lines 120–127): `partition21`, `ev_partition21`,
  `sum_ev_partition21_eq_psumPart`, `sum_ev_partition21_eq_single_msymm`,
  `of_stableMsymm_four_mul_two`, `of_stableMsymm_four_mul_one_sq`,
  `of_stableMsymm_two_pow_three`, `of_stableMsymm_two_sq_mul_one_sq`,
  `sum_ev_partition21_eq_linear_msymm`, `sum_ev_partition21_eq_four_mul_doublePart`.
- Section 2, Proof of Theorem 2.1 (`\label{eq: expansion}`, lines 128–205): `psumPart_evChoice`,
  `neg_one_pow_mul_psumPart_evChoice`, `sum_ev_alternating_psumPart_eq_prod_psum_sq_sub`,
  `sum_ev_alternating_psumPart_eq_list_prod`, `pairTupleMonomial`, `IsChoiceCompatible`,
  `diagPositions`, `sum_evChoice_eq_sum_pairTupleMonomial`,
  `sum_isChoiceCompatible_neg_one_pow_eq_sum_range_choose`,
  `sum_isChoiceCompatible_neg_one_pow_eq_zero_of_pos`,
  `two_pow_mul_sum_isChoiceCompatible_neg_one_pow_eq_zero_of_pos`,
  `sum_isChoiceCompatible_neg_one_pow_eq_ite`,
  `sum_ev_alternating_psumPart_eq_sum_offDiag_pairTupleMonomial`,
  `sum_offDiag_pairs_eq_two_mul_msymm_doublePart`.

## Formalization Notes

- In Example 2.2 (`main.tex`, line 123), expanding
  $- m_4 m_1 m_1 = -(2 m_{411} + m_{42} + 2 m_{51} + m_6)$ is written with $+ m_6$ instead of
  $- m_6$, so the literal $17$-term sum on lines 123–124 equals
  $2 m_6 + 4 m_{2211} + 4 m_{321} + 4 m_{33}$ rather than $4 m_{2211} + 4 m_{321} + 4 m_{33}$.
  We prove both the corrected expansion (`sum_ev_partition21_eq_linear_msymm`) and the explicit
  non-equality of the literal $17$-term sum (`literal_seventeen_term_sum_partition21_eq`,
  `literal_seventeen_term_sum_partition21_ne`).
-/

public section

namespace Papers.arxiv_2410_04644

open Finset MvPolynomial DirectSum
open scoped BigOperators

/-! ### 1. Single-part power-sum identity and factorized $\mathrm{Ev}(\lambda)$ expansion -/

/-- For $k \ne 0$, the power-sum symmetric polynomial $p_k$ coincides with the single-part
monomial symmetric polynomial $m_{(k)}$. -/
theorem psum_eq_msymm_indiscrete {σ : Type*} [Fintype σ] [DecidableEq σ] (R : Type*)
    [CommSemiring R] {k : ℕ} (hk : k ≠ 0) :
    psum σ R k = msymm σ R (Nat.Partition.indiscrete k) := by
  ext d
  rw [psum, coeff_sum]
  simp only [X_pow_eq_monomial, coeff_monomial]
  rw [sum_boole]
  by_cases hd : d.degree = k
  · rw [TauCeti.coeff_msymm R (Nat.Partition.indiscrete k) hd]
    by_cases hw : TauCeti.weightPartition d hd = Nat.Partition.indiscrete k
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hw h]
      have hparts : Multiset.map d d.support.val = {k} := by
        have hc := congrArg Nat.Partition.parts hw
        rwa [TauCeti.weightPartition_parts, Nat.Partition.indiscrete_parts hk] at hc
      have hcard : d.support.card = 1 := by
        have hc := congrArg Multiset.card hparts
        simpa using hc
      obtain ⟨i, hi⟩ := card_eq_one.mp hcard
      have hdi : d i = k := by
        have hm : d i ∈ Multiset.map d d.support.val :=
          Multiset.mem_map.mpr ⟨i, by rw [hi]; simp, rfl⟩
        rw [hparts, Multiset.mem_singleton] at hm
        exact hm
      have hdeq : d = Finsupp.single i k := by
        ext x
        by_cases hxi : x = i
        · subst hxi
          rw [hdi, Finsupp.single_eq_same]
        · have hxnot : x ∉ d.support := by rw [hi]; simp [hxi]
          rw [Finsupp.notMem_support_iff.mp hxnot, Finsupp.single_eq_of_ne hxi]
      suffices (univ.filter fun j : σ ↦ Finsupp.single j k = d) = {i} by
        rw [this, card_singleton, Nat.cast_one]
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun hj ↦ ?_, fun hj ↦ hj ▸ hdeq.symm⟩
      by_contra hji
      have h0 : (Finsupp.single j k : σ →₀ ℕ) i = d i := congrArg (fun f ↦ f i) hj
      rw [Finsupp.single_eq_of_ne (Ne.symm hji), hdi] at h0
      exact hk h0.symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw]
      suffices (univ.filter fun j : σ ↦ Finsupp.single j k = d) = ∅ by
        rw [this, card_empty, Nat.cast_zero]
      rw [filter_eq_empty_iff]
      intro i _ hsingle
      apply hw
      refine Nat.Partition.ext ?_
      have hsupp : d.support = {i} := by
        rw [← hsingle]
        ext x
        simp only [Finsupp.mem_support_iff, mem_singleton]
        by_cases hxi : x = i
        · subst hxi; simp [hk]
        · simp [hxi]
      rw [TauCeti.weightPartition_parts, Nat.Partition.indiscrete_parts hk, hsupp, singleton_val,
        Multiset.map_singleton, ← hsingle, Finsupp.single_eq_same]
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne R (Nat.Partition.indiscrete k) hd]
    suffices (univ.filter fun j : σ ↦ Finsupp.single j k = d) = ∅ by
      rw [this, card_empty, Nat.cast_zero]
    rw [filter_eq_empty_iff]
    intro i _ hsingle
    apply hd
    rw [← hsingle, Finsupp.degree_single]

/-- In homogeneous degree $k \ne 0$, `TauCeti.stablePsum R hk` coincides with the single-part
monomial symmetric function `TauCeti.stableMsymm R (Nat.Partition.indiscrete k)`. -/
theorem stablePsum_eq_stableMsymm_indiscrete (R : Type*) [CommSemiring R] {k : ℕ} (hk : k ≠ 0) :
    TauCeti.stablePsum R hk = TauCeti.stableMsymm R (Nat.Partition.indiscrete k) := by
  refine TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext ?_
  rw [TauCeti.coe_stableSymmetricProj_stablePsum, TauCeti.coe_stableSymmetricProj_stableMsymm,
    psum_eq_msymm_indiscrete R hk]

/-- In `TauCeti.SymmetricFunction R`, the power-sum symmetric function $p_\mu$ factors as the
product over parts $k \in \mu$ of the single-row monomial symmetric functions $m_{(k)}$. -/
theorem of_stablePsumPart_eq_prod_of_stableMsymm_indiscrete (R : Type*) [CommSemiring R] {n : ℕ}
    (μ : n.Partition) :
    (DirectSum.of _ n (TauCeti.stablePsumPartBases R μ) : TauCeti.SymmetricFunction R) =
      (μ.parts.map fun k ↦
        DirectSum.of _ k (TauCeti.stableMsymm R (Nat.Partition.indiscrete k))).prod := by
  rw [TauCeti.SymmetricFunction.of_stablePsumPart_bases]
  congr 1
  have hpmap : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k),
      Multiset.pmap
          (fun k hk ↦
            (DirectSum.of _ k (TauCeti.stablePsum R (Nat.pos_iff_ne_zero.mp hk)) :
              TauCeti.SymmetricFunction R))
          s hs =
        s.map fun k ↦ DirectSum.of _ k (TauCeti.stableMsymm R (Nat.Partition.indiscrete k)) := by
    intro s hs
    induction s using Multiset.induction_on with
    | empty => rfl
    | cons a s ih =>
      simp only [Multiset.pmap_cons, Multiset.map_cons]
      rw [stablePsum_eq_stableMsymm_indiscrete,
        ih (fun k hk ↦ hs k (Multiset.mem_cons_of_mem hk))]
  exact hpmap μ.parts (fun _ hk ↦ μ.parts_pos hk)

/-- Summing a function across the multiset $\mathrm{Ev}(\lambda)$ equals summing across all
Boolean choice functions $c : \mathrm{Fin}\,\ell(\lambda) \to \mathrm{Bool}$. -/
theorem sum_map_ev {M : Type*} [AddCommMonoid M] {n : ℕ} (lam : n.Partition)
    (g : (2 * n).Partition → M) :
    ((ev lam).map g).sum = ∑ c : Fin lam.parts.card → Bool, g (evChoice lam c) := by
  rw [ev_def, Multiset.map_map]
  rfl

private theorem prod_map_multiset_sum {M : Type*} [CommMonoid M] (S : Multiset (Multiset ℕ))
    (f : ℕ → M) :
    (S.sum.map f).prod = (S.map fun m ↦ (m.map f).prod).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih]

/-- Unsigned factorized product formula for $p_{\tilde{\lambda}}$ at
$\tilde{\lambda} = \mathrm{evChoice}(\lambda, c)$. -/
theorem psumPart_evChoice {σ : Type*} [Fintype σ] (R : Type*) [CommSemiring R] {n : ℕ}
    (lam : n.Partition) (c : Fin lam.parts.card → Bool) :
    psumPart σ R (evChoice lam c) =
      ∏ k : Fin lam.parts.card,
        if c k then psum σ R (partAt lam k) ^ 2 else psum σ R (2 * partAt lam k) := by
  rw [psumPart, evChoice_parts, prod_map_multiset_sum, Multiset.map_map]
  change (univ.val.map _).prod = ∏ k : Fin lam.parts.card, _
  rw [← prod_eq_multiset_prod]
  refine prod_congr rfl fun k _ ↦ ?_
  cases hc : c k
  · simp [hc]
  · simp [hc, sq]

/-- Signed factorized product formula for $(-1)^{\ell(\tilde{\lambda})} p_{\tilde{\lambda}}$ at
$\tilde{\lambda} = \mathrm{evChoice}(\lambda, c)$. -/
theorem neg_one_pow_mul_psumPart_evChoice {σ : Type*} [Fintype σ] (R : Type*) [CommRing R]
    {n : ℕ} (lam : n.Partition) (c : Fin lam.parts.card → Bool) :
    (-1 : MvPolynomial σ R) ^ (evChoice lam c).parts.card *
        psumPart σ R (evChoice lam c) =
      ∏ k : Fin lam.parts.card,
        if c k then psum σ R (partAt lam k) ^ 2 else -psum σ R (2 * partAt lam k) := by
  rw [card_parts_evChoice, ← prod_pow_eq_pow_sum, psumPart_evChoice, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ ↦ ?_
  cases c k <;> simp

private theorem sum_bool_prod_ite {A : Type*} [CommSemiring A] :
    ∀ (r : ℕ) (u v : Fin r → A),
      (∑ c : Fin r → Bool, ∏ k : Fin r, if c k then u k else v k) =
        ∏ k : Fin r, (u k + v k)
  | 0, u, v => by simp
  | r + 1, u, v => by
    let e : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) :=
      { toFun := fun bc ↦ Fin.cons bc.1 bc.2
        invFun := fun c ↦ (c 0, fun j ↦ c j.succ)
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun c ↦ by ext i; cases i using Fin.cases <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool,
        (∑ g : Fin r → Bool, ∏ k : Fin (r + 1), if e (b, g) k then u k else v k) =
          (if b then u 0 else v 0) *
            ∑ g : Fin r → Bool, ∏ j : Fin r, if g j then u j.succ else v j.succ := by
      intro b
      rw [mul_sum]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [Fin.prod_univ_succ]
      simp [e]
    rw [Fintype.sum_bool, hstep true, hstep false, ← add_mul,
      sum_bool_prod_ite r (fun j ↦ u j.succ) (fun j ↦ v j.succ), Fin.prod_univ_succ]
    simp

/-- Factorized expansion of the alternating power-sum sum over $\mathrm{Ev}(\lambda)$ as
$\prod_{i=1}^r (p_{\lambda_i}^2 - p_{2\lambda_i})$. -/
theorem sum_ev_alternating_psumPart_eq_prod_psum_sq_sub {σ : Type*} [Fintype σ]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦
        (-1 : MvPolynomial σ R) ^ tildeLam.parts.card * psumPart σ R tildeLam).sum =
      ∏ i : Fin lam.parts.card,
        (psum σ R (partAt lam i) ^ 2 - psum σ R (2 * partAt lam i)) := by
  rw [sum_map_ev]
  simp_rw [neg_one_pow_mul_psumPart_evChoice,
    sum_bool_prod_ite lam.parts.card (fun i ↦ psum σ R (partAt lam i) ^ 2)
      (fun i ↦ -psum σ R (2 * partAt lam i)),
    sub_eq_add_neg]

/-- List-parts version of the factorized alternating power-sum expansion over
$\mathrm{Ev}(\lambda)$ whenever $\lambda$ has parts multiset `(L : Multiset ℕ)`. -/
theorem sum_ev_alternating_psumPart_eq_list_prod {σ : Type*} [Fintype σ]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) (L : List ℕ)
    (hL : lam.parts = (L : Multiset ℕ)) :
    ((ev lam).map fun tildeLam ↦
        (-1 : MvPolynomial σ R) ^ tildeLam.parts.card * psumPart σ R tildeLam).sum =
      (L.map fun k ↦ psum σ R k ^ 2 - psum σ R (2 * k)).prod := by
  let f : ℕ → MvPolynomial σ R := fun k ↦ psum σ R k ^ 2 - psum σ R (2 * k)
  rw [sum_ev_alternating_psumPart_eq_prod_psum_sq_sub, prod_eq_multiset_prod]
  change (univ.val.map (f ∘ partAt lam)).prod = (L.map f).prod
  rw [← Multiset.map_map, univ_map_partAt, hL, Multiset.map_coe, Multiset.prod_coe]

/-! ### 2. $2r$-tuple monomial cancellation proof -/

/-- The un-rearranged $2r$-factor monomial
$\prod_{k=1}^r x_{i_k}^{\lambda_k} x_{j_k}^{\lambda_k}$ associated to a tuple of variable pairs
$p : \mathrm{Fin}\,\ell(\lambda) \to \sigma \times \sigma$. -/
noncomputable def pairTupleMonomial {σ : Type*} (R : Type*) [CommSemiring R] {n : ℕ}
    (lam : n.Partition) (p : Fin lam.parts.card → σ × σ) : MvPolynomial σ R :=
  ∏ k : Fin lam.parts.card,
    (X (p k).1 : MvPolynomial σ R) ^ partAt lam k * X (p k).2 ^ partAt lam k

/-- Unfolding lemma for `pairTupleMonomial`. -/
theorem pairTupleMonomial_def {σ : Type*} (R : Type*) [CommSemiring R] {n : ℕ}
    (lam : n.Partition) (p : Fin lam.parts.card → σ × σ) :
    pairTupleMonomial R lam p =
      ∏ k : Fin lam.parts.card,
        (X (p k).1 : MvPolynomial σ R) ^ partAt lam k * X (p k).2 ^ partAt lam k := by
  rfl

/-- Compatibility between a Boolean choice $c : \mathrm{Fin}\,r \to \mathrm{Bool}$ and a pair tuple
$p : \mathrm{Fin}\,r \to \sigma \times \sigma$: each doubled-part choice `c k = false`
($p_{2\lambda_k}$) forces `(p k).1 = (p k).2`, whereas `c k = true` ($p_{\lambda_k}^2$) imposes no
restriction. -/
def IsChoiceCompatible {σ : Type*} {r : ℕ} (c : Fin r → Bool) (p : Fin r → σ × σ) : Prop :=
  ∀ k, c k = false → (p k).1 = (p k).2

/-- Unfolding lemma for `IsChoiceCompatible`. -/
theorem isChoiceCompatible_def {σ : Type*} {r : ℕ} (c : Fin r → Bool) (p : Fin r → σ × σ) :
    IsChoiceCompatible c p = (∀ k, c k = false → (p k).1 = (p k).2) := by
  rfl

/-- Simp characterization of `IsChoiceCompatible`. -/
@[simp, grind =]
theorem isChoiceCompatible_iff {σ : Type*} {r : ℕ} {c : Fin r → Bool} {p : Fin r → σ × σ} :
    IsChoiceCompatible c p ↔ ∀ k, c k = false → (p k).1 = (p k).2 :=
  Iff.rfl

instance instDecidableIsChoiceCompatible {σ : Type*} [DecidableEq σ] {r : ℕ}
    (c : Fin r → Bool) (p : Fin r → σ × σ) : Decidable (IsChoiceCompatible c p) :=
  inferInstanceAs (Decidable (∀ k, c k = false → (p k).1 = (p k).2))

/-- The set of diagonal coordinate positions $\{s \mid i_s = j_s\}$ of a pair tuple
$p : \mathrm{Fin}\,r \to \sigma \times \sigma$. -/
def diagPositions {σ : Type*} [DecidableEq σ] {r : ℕ} (p : Fin r → σ × σ) : Finset (Fin r) :=
  univ.filter fun s ↦ (p s).1 = (p s).2

/-- Unfolding lemma for `diagPositions`. -/
theorem diagPositions_def {σ : Type*} [DecidableEq σ] {r : ℕ} (p : Fin r → σ × σ) :
    diagPositions p = univ.filter fun s ↦ (p s).1 = (p s).2 := by
  rfl

/-- Membership characterization for `diagPositions`. -/
@[simp, grind =]
theorem mem_diagPositions {σ : Type*} [DecidableEq σ] {r : ℕ} {p : Fin r → σ × σ} {s : Fin r} :
    s ∈ diagPositions p ↔ (p s).1 = (p s).2 := by
  simp [diagPositions_def]

private theorem ite_psum_sq_neg_psum_two_mul_eq_sum_pairs {σ : Type*} [Fintype σ]
    [DecidableEq σ] (R : Type*) [CommRing R] (a : ℕ) (b : Bool) :
    (if b then psum σ R a ^ 2 else -psum σ R (2 * a)) =
      ∑ xy : σ × σ,
        (if b = false → xy.1 = xy.2 then (-1 : ℤ) ^ (if b then 2 else 1) else 0) •
          ((X xy.1 : MvPolynomial σ R) ^ a * X xy.2 ^ a) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, forall_const, pow_one, ite_smul, neg_smul,
      one_smul, zero_smul]
    rw [← sum_filter, sum_neg_distrib, neg_inj, psum]
    refine sum_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun ⟨i, j⟩ hij ↦ ⟨i, mem_univ i, by
        have heq : i = j := (mem_filter.mp hij).2
        subst heq; rfl⟩)
      (fun i _ ↦ by rw [← pow_add, ← two_mul])
  · simp only [↓reduceIte, reduceCtorEq, IsEmpty.forall_iff]
    rw [show (-1 : ℤ) ^ 2 = 1 by decide]
    simp only [one_smul, sq, psum, sum_mul_sum, Fintype.sum_prod_type]

/-- Expansion of the signed choice sum over $\mathrm{Ev}(\lambda)$ as a sum over all $2r$-tuples
$p : \mathrm{Fin}\,\ell(\lambda) \to \sigma \times \sigma$ weighted by the compatible-choice
alternating sum. -/
theorem sum_evChoice_eq_sum_pairTupleMonomial {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    (∑ c : Fin lam.parts.card → Bool,
        (-1 : MvPolynomial σ R) ^ (evChoice lam c).parts.card *
          psumPart σ R (evChoice lam c)) =
      ∑ p : Fin lam.parts.card → σ × σ,
        (∑ c ∈ univ.filter (fun c ↦ IsChoiceCompatible c p),
            (-1 : ℤ) ^ (evChoice lam c).parts.card) •
          pairTupleMonomial R lam p := by
  have hchoice : ∀ c : Fin lam.parts.card → Bool,
      (-1 : MvPolynomial σ R) ^ (evChoice lam c).parts.card * psumPart σ R (evChoice lam c) =
        ∑ p : Fin lam.parts.card → σ × σ,
          (if IsChoiceCompatible c p then (-1 : ℤ) ^ (evChoice lam c).parts.card else 0) •
            pairTupleMonomial R lam p := by
    intro c
    rw [neg_one_pow_mul_psumPart_evChoice]
    simp_rw [ite_psum_sq_neg_psum_two_mul_eq_sum_pairs R _ (c _)]
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun p _ ↦ ?_
    simp_rw [zsmul_eq_mul]
    rw [prod_mul_distrib, ← pairTupleMonomial_def]
    congr 1
    by_cases hcomp : IsChoiceCompatible c p
    · have hcomp' := isChoiceCompatible_iff.mp hcomp
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hcomp h, Int.cast_pow, Int.cast_neg, Int.cast_one,
        card_parts_evChoice, ← prod_pow_eq_pow_sum]
      refine prod_congr rfl fun k _ ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hcomp' k) h, Int.cast_pow, Int.cast_neg,
        Int.cast_one]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcomp, Int.cast_zero]
      rw [isChoiceCompatible_iff] at hcomp
      push Not at hcomp
      obtain ⟨k, hk1, hk2⟩ := hcomp
      exact prod_eq_zero (mem_univ k)
        (by rw [ite_eq_right_iff.mpr fun h ↦ absurd (h hk1) hk2, Int.cast_zero])
  simp_rw [hchoice]
  rw [sum_comm]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_smul]
  simp [sum_filter]

/-- For a pair tuple $p$ with $t = |\mathrm{diagPositions}(p)|$ diagonal coordinates, the signed
sum over compatible Boolean choices equals
$\sum_{m=0}^t (-1)^{2\ell(\lambda) - (t - m)} \binom{t}{m}$, indexing subsets of size $m$ of
diagonal positions selecting $p_{\lambda_s}^2$. -/
theorem sum_isChoiceCompatible_neg_one_pow_eq_sum_range_choose {σ : Type*} [DecidableEq σ]
    {n : ℕ} (lam : n.Partition) (p : Fin lam.parts.card → σ × σ) :
    (∑ c ∈ univ.filter (fun c ↦ IsChoiceCompatible c p),
        (-1 : ℤ) ^ (evChoice lam c).parts.card) =
      ∑ m ∈ range ((diagPositions p).card + 1),
        (-1 : ℤ) ^ (2 * lam.parts.card - ((diagPositions p).card - m)) *
          (Nat.choose (diagPositions p).card m : ℤ) := by
  let D := diagPositions p
  have ht_le : D.card ≤ lam.parts.card := by
    simpa [D] using card_le_univ D
  let toChoice : Finset (Fin lam.parts.card) → (Fin lam.parts.card → Bool) :=
    fun S k ↦ if k ∈ D then decide (k ∈ S) else true
  have hbij : (∑ c ∈ univ.filter (fun c ↦ IsChoiceCompatible c p),
        (-1 : ℤ) ^ (evChoice lam c).parts.card) =
      ∑ S ∈ D.powerset, (-1 : ℤ) ^ (2 * lam.parts.card - (D.card - S.card)) := by
    symm
    refine sum_bij (fun S _ ↦ toChoice S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [mem_filter]
      refine ⟨mem_univ _, isChoiceCompatible_iff.mpr fun k hk ↦ ?_⟩
      by_cases hkD : k ∈ D
      · exact mem_diagPositions.mp hkD
      · simp [toChoice, hkD] at hk
    · intro S₁ hS₁ S₂ hS₂ heq
      rw [mem_powerset] at hS₁ hS₂
      ext k
      constructor <;> intro hk
      · have hkD : k ∈ D := hS₁ hk
        have hval := congrFun heq k
        simpa [toChoice, hkD, hk] using hval
      · have hkD : k ∈ D := hS₂ hk
        have hval := congrFun heq k
        simpa [toChoice, hkD, hk] using hval.symm
    · intro c hc
      have hcomp : IsChoiceCompatible c p := (mem_filter.mp hc).2
      refine ⟨D.filter fun s ↦ c s = true, mem_powerset.mpr (filter_subset _ _), ?_⟩
      ext k
      by_cases hkD : k ∈ D
      · simp [toChoice, hkD]
      · have hne : (p k).1 ≠ (p k).2 := fun h ↦ hkD (mem_diagPositions.mpr h)
        have hck : c k = true := by
          cases hval : c k
          · exact absurd (isChoiceCompatible_iff.mp hcomp k hval) hne
          · rfl
        simp [toChoice, hkD, hck]
    · intro S hS
      have hSD : S ⊆ D := mem_powerset.mp hS
      have hScard : S.card ≤ D.card := card_le_card hSD
      have htrue : (univ.filter fun k : Fin lam.parts.card ↦ toChoice S k = true) = Dᶜ ∪ S := by
        ext k
        by_cases hkD : k ∈ D
        · simp [toChoice, hkD]
        · have hkS : k ∉ S := fun h ↦ hkD (hSD h)
          simp [toChoice, hkD, hkS]
      have hdisj : Disjoint Dᶜ S := disjoint_compl_left.mono_right hSD
      have hlen : (evChoice lam (toChoice S)).parts.card =
          2 * lam.parts.card - (D.card - S.card) := by
        rw [card_parts_evChoice_eq_add_card_filter, htrue, card_union_of_disjoint hdisj,
          card_compl, Fintype.card_fin]
        omega
      rw [hlen]
  have hdisj_sum : (∑ S ∈ D.powerset, (-1 : ℤ) ^ (2 * lam.parts.card - (D.card - S.card))) =
      ∑ m ∈ range (D.card + 1),
        ∑ S ∈ D.powersetCard m, (-1 : ℤ) ^ (2 * lam.parts.card - (D.card - S.card)) := by
    rw [powerset_card_disjiUnion]
    exact sum_disjiUnion _ _ _
  rw [hbij, hdisj_sum]
  refine sum_congr rfl fun m hm ↦ ?_
  have hconst : ∀ S ∈ D.powersetCard m,
      (-1 : ℤ) ^ (2 * lam.parts.card - (D.card - S.card)) =
        (-1 : ℤ) ^ (2 * lam.parts.card - (D.card - m)) := fun S hS ↦ by
    rw [(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hconst, sum_const, card_powersetCard, nsmul_eq_mul, mul_comm]

private theorem neg_one_pow_two_mul_sub {r t m : ℕ} (ht : t ≤ r) (hm : m ≤ t) :
    (-1 : ℤ) ^ (2 * r - (t - m)) = (-1 : ℤ) ^ t * (-1 : ℤ) ^ m := by
  have hexp : 2 * r - (t - m) + (t + m) = 2 * (r + m) := by omega
  have hsq : (-1 : ℤ) ^ (t + m) * (-1 : ℤ) ^ (t + m) = 1 := by
    rw [← pow_add, ← two_mul]; simp
  calc
    (-1 : ℤ) ^ (2 * r - (t - m))
        = (-1 : ℤ) ^ (2 * r - (t - m)) * ((-1 : ℤ) ^ (t + m) * (-1 : ℤ) ^ (t + m)) := by
          rw [hsq, mul_one]
    _ = (-1 : ℤ) ^ (2 * r - (t - m) + (t + m)) * (-1 : ℤ) ^ (t + m) := by
          rw [← mul_assoc, ← pow_add]
    _ = (-1 : ℤ) ^ t * (-1 : ℤ) ^ m := by
          rw [hexp, pow_mul, show (-1 : ℤ) ^ 2 = 1 by rfl, one_pow, one_mul, pow_add]

/-- Closed-form evaluation of the compatible-choice signed sum: $1$ if $p$ has zero diagonal
positions ($t = 0$) and $0$ whenever $t > 0$. -/
theorem sum_isChoiceCompatible_neg_one_pow_eq_ite {σ : Type*} [DecidableEq σ] {n : ℕ}
    (lam : n.Partition) (p : Fin lam.parts.card → σ × σ) :
    (∑ c ∈ univ.filter (fun c ↦ IsChoiceCompatible c p),
        (-1 : ℤ) ^ (evChoice lam c).parts.card) =
      if (diagPositions p).card = 0 then 1 else 0 := by
  rw [sum_isChoiceCompatible_neg_one_pow_eq_sum_range_choose]
  have ht_le : (diagPositions p).card ≤ lam.parts.card := by
    simpa using card_le_univ (diagPositions p)
  have hterm : ∀ m ∈ range ((diagPositions p).card + 1),
      (-1 : ℤ) ^ (2 * lam.parts.card - ((diagPositions p).card - m)) *
          (Nat.choose (diagPositions p).card m : ℤ) =
        (-1 : ℤ) ^ (diagPositions p).card *
          ((-1 : ℤ) ^ m * (Nat.choose (diagPositions p).card m : ℤ)) := by
    intro m hm
    rw [neg_one_pow_two_mul_sub ht_le (Nat.lt_succ_iff.mp (mem_range.mp hm)), mul_assoc]
  rw [sum_congr rfl hterm, ← mul_sum, Int.alternating_sum_range_choose]
  split_ifs with h0
  · rw [h0, pow_zero, mul_one]
  · rw [mul_zero]

/-- When a pair tuple $p$ has at least one diagonal position ($t > 0$), the compatible-choice
signed sum vanishes. -/
theorem sum_isChoiceCompatible_neg_one_pow_eq_zero_of_pos {σ : Type*} [DecidableEq σ] {n : ℕ}
    (lam : n.Partition) (p : Fin lam.parts.card → σ × σ)
    (ht : 0 < (diagPositions p).card) :
    (∑ c ∈ univ.filter (fun c ↦ IsChoiceCompatible c p),
        (-1 : ℤ) ^ (evChoice lam c).parts.card) = 0 := by
  rw [sum_isChoiceCompatible_neg_one_pow_eq_ite, ite_eq_right_iff.mpr fun h ↦ absurd h ht.ne']

/-- Including the $2^{r - t}$ off-diagonal pair-ordering multiplicity, the unordered-monomial
coefficient $2^{r - t} \sum_{m=0}^t (-1)^{2r - (t - m)} \binom{t}{m}$ vanishes whenever $t > 0$. -/
theorem two_pow_mul_sum_isChoiceCompatible_neg_one_pow_eq_zero_of_pos {σ : Type*}
    [DecidableEq σ] {n : ℕ} (lam : n.Partition) (p : Fin lam.parts.card → σ × σ)
    (ht : 0 < (diagPositions p).card) :
    (2 : ℤ) ^ (lam.parts.card - (diagPositions p).card) *
        (∑ m ∈ range ((diagPositions p).card + 1),
          (-1 : ℤ) ^ (2 * lam.parts.card - ((diagPositions p).card - m)) *
            (Nat.choose (diagPositions p).card m : ℤ)) = 0 := by
  rw [← sum_isChoiceCompatible_neg_one_pow_eq_sum_range_choose,
    sum_isChoiceCompatible_neg_one_pow_eq_zero_of_pos lam p ht, mul_zero]

/-- Cancellation of all $t > 0$ tuples leaves the sum of `pairTupleMonomial R lam p` over
off-diagonal $2r$-tuples satisfying $i_k \ne j_k$ for every $k$. -/
theorem sum_ev_alternating_psumPart_eq_sum_offDiag_pairTupleMonomial {σ : Type*} [Fintype σ]
    [DecidableEq σ] (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦
        (-1 : MvPolynomial σ R) ^ tildeLam.parts.card * psumPart σ R tildeLam).sum =
      ∑ p ∈ univ.filter (fun p : Fin lam.parts.card → σ × σ ↦ ∀ k, (p k).1 ≠ (p k).2),
        pairTupleMonomial R lam p := by
  rw [sum_map_ev, sum_evChoice_eq_sum_pairTupleMonomial, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [sum_isChoiceCompatible_neg_one_pow_eq_ite]
  have hiff : (diagPositions p).card = 0 ↔ ∀ k, (p k).1 ≠ (p k).2 := by
    rw [card_eq_zero, diagPositions_def, filter_eq_empty_iff]
    simp
  by_cases hp : ∀ k, (p k).1 ≠ (p k).2
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hp) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hp h, one_smul]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hp,
      ite_eq_right_iff.mpr fun h ↦ absurd h hp, zero_smul]

/-- Summing $x_i^k x_j^k$ over all ordered off-diagonal pairs $(i, j) \in \sigma \times \sigma$
with $i \ne j$ groups the two orderings $(i, j)$ and $(j, i)$ to yield $2 m_{(k, k)}$. -/
theorem sum_offDiag_pairs_eq_two_mul_msymm_doublePart {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] {k : ℕ} (hk : 0 < k) :
    (∑ xy ∈ univ.filter (fun xy : σ × σ ↦ xy.1 ≠ xy.2),
        (X xy.1 : MvPolynomial σ R) ^ k * X xy.2 ^ k) =
      2 * msymm σ R (doublePart k hk) := by
  rw [← psum_sq_sub_psum_two_mul_eq_two_mul_msymm_doublePart R hk]
  have htot : psum σ R k ^ 2 =
      ∑ xy : σ × σ, (X xy.1 : MvPolynomial σ R) ^ k * X xy.2 ^ k := by
    rw [sq, psum, sum_mul_sum, Fintype.sum_prod_type]
  have hdiag : psum σ R (2 * k) =
      ∑ xy ∈ univ.filter (fun xy : σ × σ ↦ ¬ xy.1 ≠ xy.2),
        (X xy.1 : MvPolynomial σ R) ^ k * X xy.2 ^ k := by
    simp only [not_not, psum]
    refine sum_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp)
      (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
      (fun ⟨i, j⟩ hij ↦ ⟨i, mem_univ i, by
        have heq : i = j := (mem_filter.mp hij).2
        subst heq; rfl⟩)
      (fun i _ ↦ by rw [← pow_add, ← two_mul])
  rw [htot, hdiag, ← sum_filter_add_sum_filter_not univ (fun xy : σ × σ ↦ xy.1 ≠ xy.2)
    (fun xy ↦ (X xy.1 : MvPolynomial σ R) ^ k * X xy.2 ^ k), add_sub_cancel_right]

/-! ### 3. Main identity in finite alphabets, $\Lambda_R$, and $\Lambda_R^{2n}$ -/

/-- Finite-alphabet alternating power-sum identity over $\mathrm{Ev}(\lambda)$:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} p_{\tilde{\lambda}}
= 2^{\ell(\lambda)} \prod_{i=1}^{\ell(\lambda)} m_{(\lambda_i, \lambda_i)}$
in `MvPolynomial σ R`. -/
theorem sum_ev_alternating_psumPart {σ : Type*} [Fintype σ] [DecidableEq σ]
    (R : Type*) [CommRing R] {n : ℕ} (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦
        (-1 : MvPolynomial σ R) ^ tildeLam.parts.card * psumPart σ R tildeLam).sum =
      2 ^ lam.parts.card *
        ∏ i : Fin lam.parts.card,
          msymm σ R (doublePart (partAt lam i) (partAt_pos lam i)) := by
  rw [sum_ev_alternating_psumPart_eq_sum_offDiag_pairTupleMonomial, sum_filter]
  have hterm : ∀ p : Fin lam.parts.card → σ × σ,
      (if ∀ k, (p k).1 ≠ (p k).2 then pairTupleMonomial R lam p else 0) =
        ∏ k : Fin lam.parts.card,
          if (p k).1 ≠ (p k).2 then
            (X (p k).1 : MvPolynomial σ R) ^ partAt lam k * X (p k).2 ^ partAt lam k
          else 0 := by
    intro p
    by_cases hp : ∀ k, (p k).1 ≠ (p k).2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h, pairTupleMonomial_def]
      exact prod_congr rfl fun k _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd (hp k) h).symm
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      push Not at hp
      obtain ⟨k, hk⟩ := hp
      exact (prod_eq_zero (mem_univ k) (ite_eq_right_iff.mpr fun h ↦ absurd hk h)).symm
  simp_rw [hterm]
  rw [(Fintype.prod_sum fun k (xy : σ × σ) ↦
    if xy.1 ≠ xy.2 then (X xy.1 : MvPolynomial σ R) ^ partAt lam k * X xy.2 ^ partAt lam k
    else 0).symm]
  have hfac : ∀ i : Fin lam.parts.card,
      (∑ xy : σ × σ,
          if xy.1 ≠ xy.2 then
            (X xy.1 : MvPolynomial σ R) ^ partAt lam i * X xy.2 ^ partAt lam i
          else 0) =
        2 * msymm σ R (doublePart (partAt lam i) (partAt_pos lam i)) := by
    intro i
    rw [← sum_filter, sum_offDiag_pairs_eq_two_mul_msymm_doublePart R (partAt_pos lam i)]
  simp_rw [hfac]
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]

/-- Graded-ring alternating power-sum identity over $\mathrm{Ev}(\lambda)$ in
`TauCeti.SymmetricFunction R`. -/
theorem sum_ev_alternating_of_stablePsumPart (R : Type*) [CommRing R] {n : ℕ}
    (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦
        (-1 : TauCeti.SymmetricFunction R) ^ tildeLam.parts.card *
          DirectSum.of _ (2 * n) (TauCeti.stablePsumPartBases R tildeLam)).sum =
      2 ^ lam.parts.card *
        ∏ i : Fin lam.parts.card,
          DirectSum.of _ (2 * partAt lam i)
            (TauCeti.stableMsymm R (doublePart (partAt lam i) (partAt_pos lam i))) := by
  refine TauCeti.SymmetricFunction.ext_specialization fun d ↦ ?_
  rw [map_multiset_sum, Multiset.map_map]
  simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_one, map_ofNat, map_prod,
    TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stablePsumPart_bases,
    TauCeti.coe_stableSymmetricProj_stableMsymm]
  exact sum_ev_alternating_psumPart R lam

/-- Homogeneous degree-$2n$ alternating power-sum identity over $\mathrm{Ev}(\lambda)$ in
`TauCeti.stableSymmetricSubmodule R (2 * n)`. -/
theorem sum_ev_alternating_stablePsumPart (R : Type*) [CommRing R] {n : ℕ}
    (lam : n.Partition) :
    ((ev lam).map fun tildeLam ↦
        (-1 : R) ^ tildeLam.parts.card • TauCeti.stablePsumPartBases R tildeLam).sum =
      (2 : R) ^ lam.parts.card •
        ((∏ i : Fin lam.parts.card,
            (DirectSum.of _ (2 * partAt lam i)
              (TauCeti.stableMsymm R (doublePart (partAt lam i) (partAt_pos lam i))) :
                TauCeti.SymmetricFunction R)) (2 * n)) := by
  let comp := DirectSum.component R ℕ (fun m ↦ TauCeti.stableSymmetricSubmodule R m) (2 * n)
  have hid := congrArg comp (sum_ev_alternating_of_stablePsumPart R lam)
  have hlhs : comp (((ev lam).map fun tildeLam ↦
        (-1 : TauCeti.SymmetricFunction R) ^ tildeLam.parts.card *
          DirectSum.of _ (2 * n) (TauCeti.stablePsumPartBases R tildeLam)).sum) =
      ((ev lam).map fun tildeLam ↦
        (-1 : R) ^ tildeLam.parts.card • TauCeti.stablePsumPartBases R tildeLam).sum := by
    rw [map_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun tildeLam _ ↦ ?_
    have hsmul : (-1 : TauCeti.SymmetricFunction R) ^ tildeLam.parts.card *
        DirectSum.of _ (2 * n) (TauCeti.stablePsumPartBases R tildeLam) =
      ((-1 : R) ^ tildeLam.parts.card) •
        (DirectSum.of _ (2 * n) (TauCeti.stablePsumPartBases R tildeLam) :
          TauCeti.SymmetricFunction R) := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    simp only [Function.comp_apply, hsmul, map_smul, comp]
    rw [← DirectSum.lof_eq_of R ℕ _, DirectSum.component.of, dite_eq_left rfl]
  have hrhs : comp (2 ^ lam.parts.card *
        ∏ i : Fin lam.parts.card,
          DirectSum.of _ (2 * partAt lam i)
            (TauCeti.stableMsymm R (doublePart (partAt lam i) (partAt_pos lam i)))) =
      (2 : R) ^ lam.parts.card •
        ((∏ i : Fin lam.parts.card,
            (DirectSum.of _ (2 * partAt lam i)
              (TauCeti.stableMsymm R (doublePart (partAt lam i) (partAt_pos lam i))) :
                TauCeti.SymmetricFunction R)) (2 * n)) := by
    have hsmul : (2 : TauCeti.SymmetricFunction R) ^ lam.parts.card *
        (∏ i : Fin lam.parts.card,
          DirectSum.of _ (2 * partAt lam i)
            (TauCeti.stableMsymm R (doublePart (partAt lam i) (partAt_pos lam i)))) =
      ((2 : R) ^ lam.parts.card) •
        (∏ i : Fin lam.parts.card,
          (DirectSum.of _ (2 * partAt lam i)
            (TauCeti.stableMsymm R (doublePart (partAt lam i) (partAt_pos lam i))) :
              TauCeti.SymmetricFunction R)) := by
      rw [Algebra.smul_def, map_pow, map_ofNat]
    rw [hsmul, map_smul]
    rfl
  rw [hlhs, hrhs] at hid
  exact hid

/-! ### 4. Worked degree-$6$ evaluation at $\lambda = (2, 1)$ and sign-typo counterexample -/

/-- The partition $\lambda = (2, 1) \vdash 3$. -/
def partition21 : (3 : ℕ).Partition :=
  mkPartition 3 [2, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition21`. -/
theorem partition21_def : partition21 = mkPartition 3 [2, 1] (by decide) (by decide) := by rfl

/-- The partition $(6) \vdash 6$. -/
def partition6 : (6 : ℕ).Partition :=
  mkPartition 6 [6] (by decide) (by decide)

/-- Unfolding lemma for `partition6`. -/
theorem partition6_def : partition6 = mkPartition 6 [6] (by decide) (by decide) := by rfl

/-- The partition $(5, 1) \vdash 6$. -/
def partition51 : (6 : ℕ).Partition :=
  mkPartition 6 [5, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition51`. -/
theorem partition51_def : partition51 = mkPartition 6 [5, 1] (by decide) (by decide) := by rfl

/-- The partition $(4, 2) \vdash 6$. -/
def partition42 : (6 : ℕ).Partition :=
  mkPartition 6 [4, 2] (by decide) (by decide)

/-- Unfolding lemma for `partition42`. -/
theorem partition42_def : partition42 = mkPartition 6 [4, 2] (by decide) (by decide) := by rfl

/-- The partition $(4, 1, 1) \vdash 6$. -/
def partition411 : (6 : ℕ).Partition :=
  mkPartition 6 [4, 1, 1] (by decide) (by decide)

/-- Unfolding lemma for `partition411`. -/
theorem partition411_def : partition411 = mkPartition 6 [4, 1, 1] (by decide) (by decide) := by
  rfl

/-- The partition $(3, 3) \vdash 6$. -/
def partition33 : (6 : ℕ).Partition :=
  mkPartition 6 [3, 3] (by decide) (by decide)

/-- Unfolding lemma for `partition33`. -/
theorem partition33_def : partition33 = mkPartition 6 [3, 3] (by decide) (by decide) := by rfl

/-- The partition $(2, 2, 2) \vdash 6$. -/
def partition222 : (6 : ℕ).Partition :=
  mkPartition 6 [2, 2, 2] (by decide) (by decide)

/-- Unfolding lemma for `partition222`. -/
theorem partition222_def : partition222 = mkPartition 6 [2, 2, 2] (by decide) (by decide) := by
  rfl

/-- Evaluation of $\mathrm{Ev}((2, 1))$ as the $4$-element multiset
$\{(4, 2), (4, 1, 1), (2, 2, 2), (2, 2, 1, 1)\}$ of partitions of $6$. -/
theorem ev_partition21 :
    ev partition21 =
      {partition42} + {partition411} + {partition222} + {partition2211} := by
  apply Multiset.map_injective (fun _ _ ↦ Nat.Partition.ext)
  rw [map_parts_ev]
  simp only [partition21_def, partition42_def, partition411_def, partition222_def,
    partition2211_def, mkPartition_parts, Multiset.map_add, Multiset.map_singleton, evParts_def]
  decide

/-- Alternating power-sum expansion over $\mathrm{Ev}((2, 1))$:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}((2,1))} (-1)^{\ell(\tilde{\lambda})} p_{\tilde{\lambda}}
= p_{(4,2)} - p_{(4,1,1)} - p_{(2,2,2)} + p_{(2,2,1,1)}$ in `TauCeti.SymmetricFunction ℤ`. -/
theorem sum_ev_partition21_eq_psumPart :
    ((ev partition21).map fun tildeLam ↦
        (-1 : TauCeti.SymmetricFunction ℤ) ^ tildeLam.parts.card *
          DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ tildeLam)).sum =
      DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ partition42) -
        DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ partition411) -
        DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ partition222) +
        DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ partition2211) := by
  rw [ev_partition21]
  have hc42 : partition42.parts.card = 2 := by rw [partition42_def, mkPartition_parts]; rfl
  have hc411 : partition411.parts.card = 3 := by rw [partition411_def, mkPartition_parts]; rfl
  have hc222 : partition222.parts.card = 3 := by rw [partition222_def, mkPartition_parts]; rfl
  have hc2211 : partition2211.parts.card = 4 := by
    rw [partition2211_def, mkPartition_parts]; rfl
  simp only [Multiset.map_add, Multiset.map_singleton, Multiset.sum_add, Multiset.sum_singleton,
    hc42, hc411, hc222, hc2211]
  ring

/-- Rewriting $p_{(4,2)} - p_{(4,1,1)} - p_{(2,2,2)} + p_{(2,2,1,1)}$ in terms of single-part
monomial symmetric functions:
$m_{(4)} m_{(2)} - m_{(4)} m_{(1)} m_{(1)} - m_{(2)}^3 + m_{(2)}^2 m_{(1)}^2$. -/
theorem sum_ev_partition21_eq_single_msymm :
    ((ev partition21).map fun tildeLam ↦
        (-1 : TauCeti.SymmetricFunction ℤ) ^ tildeLam.parts.card *
          DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ tildeLam)).sum =
      DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) *
          DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) -
        DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) *
          DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) *
          DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) -
        DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) ^ 3 +
        DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) ^ 2 *
          DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) ^ 2 := by
  rw [sum_ev_partition21_eq_psumPart]
  simp only [of_stablePsumPart_eq_prod_of_stableMsymm_indiscrete, partition42_def,
    partition411_def, partition222_def, partition2211_def, mkPartition_parts, Multiset.map_coe,
    Multiset.prod_coe, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  ring

private def subvecs : List ℕ → List (List ℕ)
  | [] => [[]]
  | b :: bs =>
    (List.range (b + 1)).flatMap fun x ↦ (subvecs bs).map (x :: ·)

private def mulMsymmCount (p₁ p₂ L : List ℕ) : ℤ :=
  ((subvecs L).countP fun u ↦
    decide (((u.filter (· ≠ 0) : List ℕ) : Multiset ℕ) = (p₁ : Multiset ℕ) ∧
      (((List.zipWith (· - ·) L u).filter (· ≠ 0) : List ℕ) : Multiset ℕ) =
        (p₂ : Multiset ℕ)))

private theorem mem_subvecs_iff : ∀ (L u : List ℕ),
    u ∈ subvecs L ↔ u.length = L.length ∧ ∀ k (hk : k < L.length), u.getD k 0 ≤ L[k]
  | [], [] => by simp [subvecs]
  | [], _ :: _ => by simp [subvecs]
  | b :: bs, [] => by simp [subvecs]
  | b :: bs, x :: xs => by
    simp only [subvecs, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
      Nat.lt_succ_iff]
    constructor
    · rintro ⟨a, ha, v, hv, rfl, rfl⟩
      obtain ⟨hlen, hle⟩ := (mem_subvecs_iff bs v).mp hv
      refine ⟨by simp [hlen], fun k hk ↦ ?_⟩
      cases k with
      | zero => simpa using ha
      | succ k => simpa using hle k (Nat.lt_of_succ_lt_succ hk)
    · rintro ⟨hlen, hle⟩
      refine ⟨x, hle 0 (Nat.zero_lt_succ _), xs, (mem_subvecs_iff bs xs).mpr ⟨by simpa using hlen,
        fun k hk ↦ by simpa using hle (k + 1) (Nat.succ_lt_succ hk)⟩, rfl, rfl⟩

private theorem subvecs_nodup : ∀ L : List ℕ, (subvecs L).Nodup
  | [] => by simp [subvecs]
  | b :: bs => by
    rw [subvecs, List.nodup_flatMap]
    refine ⟨fun x _ ↦ (subvecs_nodup bs).map (fun _ _ h ↦ (List.cons.inj h).2), ?_⟩
    exact List.nodup_range.pairwise_of_forall_ne fun x _ y _ hxy u hu₁ hu₂ ↦ by
      rw [List.mem_map] at hu₁ hu₂
      obtain ⟨v₁, -, rfl⟩ := hu₁
      obtain ⟨v₂, -, heq⟩ := hu₂
      exact hxy (List.cons.inj heq).1.symm

private theorem coeff_msymm_eq_ite_parts {d m : ℕ} (μ : m.Partition) (u : Fin d →₀ ℕ) :
    (msymm (Fin d) ℤ μ).coeff u =
      if (((List.finRange d).map u).filter (· ≠ 0) : Multiset ℕ) = μ.parts then 1 else 0 := by
  have hval : (((List.finRange d).map u).filter (· ≠ 0) : Multiset ℕ) =
      Multiset.map u u.support.val := by
    have huniv : ((List.finRange d : List (Fin d)) : Multiset (Fin d)) =
        (univ : Finset (Fin d)).val := rfl
    rw [← Multiset.filter_coe (· ≠ 0), ← Multiset.map_coe, huniv, Multiset.filter_map]
    congr 1
    ext x
    rw [Multiset.count_filter]
    dsimp only [Function.comp_apply]
    split_ifs with h
    · rw [Multiset.count_eq_one_of_mem univ.nodup (mem_univ x),
        Multiset.count_eq_one_of_mem u.support.nodup
          (Finsupp.mem_support_iff.mpr (by simpa using h))]
    · rw [Multiset.count_eq_zero.mpr (by simpa [Finsupp.mem_support_iff] using h)]
  rw [hval]
  by_cases hu : u.degree = m
  · rw [TauCeti.coeff_msymm ℤ μ hu]
    congr 1
    exact propext ⟨fun h ↦ by rw [← TauCeti.weightPartition_parts u hu, h],
      fun h ↦ Nat.Partition.ext (by rwa [TauCeti.weightPartition_parts])⟩
  · rw [TauCeti.coeff_msymm_eq_zero_of_degree_ne ℤ μ hu, eq_comm, ite_eq_right_iff]
    intro hparts
    exfalso
    apply hu
    have hsum := congrArg Multiset.sum hparts
    rw [μ.parts_sum] at hsum
    rw [Finsupp.degree_eq_sum, ← Finset.sum_subset (subset_univ u.support)
        (fun x _ hx ↦ Finsupp.notMem_support_iff.mp hx),
      Finset.sum_eq_multiset_sum]
    exact hsum

private theorem repr_mul_of_stableMsymm_six {a b : ℕ} (hab : a + b = 6)
    (μ₁ : a.Partition) (μ₂ : b.Partition) (ν : (6 : ℕ).Partition) :
    (TauCeti.stableMsymmBasis ℤ 6).repr
        (((DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℤ m) a
            (TauCeti.stableMsymm ℤ μ₁) *
          DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℤ m) b
            (TauCeti.stableMsymm ℤ μ₂) : TauCeti.SymmetricFunction ℤ) 6)) ν =
      mulMsymmCount (μ₁.parts.sort (· ≥ ·)) (μ₂.parts.sort (· ≥ ·))
        (ν.parts.sort (· ≥ ·)) := by
  rw [TauCeti.stableMsymmBasis_repr_apply (le_rfl : 6 ≤ 6), TauCeti.msymmBasis_repr_apply,
    TauCeti.partitionEquivSchurIndex_apply,
    ← TauCeti.SymmetricFunction.homogeneousComponent_specialization, map_mul,
    TauCeti.SymmetricFunction.specialization_of, TauCeti.SymmetricFunction.specialization_of,
    TauCeti.coe_stableSymmetricProj_stableMsymm, TauCeti.coe_stableSymmetricProj_stableMsymm]
  have hhom : (msymm (Fin 6) ℤ μ₁ * msymm (Fin 6) ℤ μ₂).IsHomogeneous 6 := by
    rw [← hab]
    exact (TauCeti.isHomogeneous_msymm ℤ μ₁).mul (TauCeti.isHomogeneous_msymm ℤ μ₂)
  rw [homogeneousComponent_of_mem hhom, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  set L := ν.parts.sort (· ≥ ·)
  have hLlen : L.length ≤ 6 := by rw [Multiset.length_sort]; exact Nat.Partition.card_parts_le ν
  let e : Fin 6 ≃ Fin 6 := Fintype.equivFin (Fin 6)
  have hpw : ∀ i : Fin 6, TauCeti.partWeight (Fin 6) ν i = L.getD (e i).1 0 := fun i ↦ by
    rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition]; rfl
  set w := TauCeti.partWeight (Fin 6) ν
  rw [coeff_mul]
  simp_rw [coeff_msymm_eq_ite_parts]
  have hperm_mset : ∀ g : Fin 6 → ℕ,
      (((List.finRange 6).map g).filter (· ≠ 0) : Multiset ℕ) =
        (((List.finRange 6).map (fun i ↦ g (e.symm i))).filter (· ≠ 0) : Multiset ℕ) := by
    intro g
    rw [← Multiset.filter_coe, ← Multiset.filter_coe]
    congr 1
    rw [← Multiset.map_coe, ← Multiset.map_coe]
    have huniv : ((List.finRange 6 : List (Fin 6)) : Multiset (Fin 6)) =
        (univ : Finset (Fin 6)).val := rfl
    rw [huniv]
    conv_lhs => rw [← Finset.map_univ_equiv e.symm]
    rw [Finset.map_val, Multiset.map_map]
    rfl
  let toAntidiag : (u : List ℕ) → u ∈ subvecs L → (Fin 6 →₀ ℕ) × (Fin 6 →₀ ℕ) := fun u _ ↦
    (Finsupp.equivFunOnFinite.symm (fun i : Fin 6 ↦ u.getD (e i).1 0),
     Finsupp.equivFunOnFinite.symm (fun i : Fin 6 ↦ L.getD (e i).1 0 - u.getD (e i).1 0))
  have hfilter_take : ∀ f : Fin 6 → ℕ, (∀ i : Fin 6, L.length ≤ i.1 → f i = 0) →
      (((List.finRange 6).map f).filter (· ≠ 0) : Multiset ℕ) =
        (((List.range L.length).map (fun k ↦ if hk : k < 6 then f ⟨k, hk⟩ else 0)).filter
          (· ≠ 0) : Multiset ℕ) := by
    intro f hf0
    have hfr : (List.finRange 6).map f =
        (List.range 6).map (fun k ↦ if hk : k < 6 then f ⟨k, hk⟩ else 0) := by
      refine List.ext_getElem (by simp) fun k hk₁ _ ↦ ?_
      simp only [List.length_map, List.length_finRange] at hk₁
      simp [hk₁]
    rw [hfr, show List.range 6 = List.range (L.length + (6 - L.length)) from
      congrArg List.range (Nat.add_sub_of_le hLlen).symm, List.range_add, List.map_append,
      List.filter_append]
    have htail : (((List.range (6 - L.length)).map (L.length + ·)).map
        (fun k ↦ if hk : k < 6 then f ⟨k, hk⟩ else 0)).filter (· ≠ 0) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      simp only [List.mem_map, List.mem_range] at hy
      obtain ⟨_, ⟨j, -, rfl⟩, rfl⟩ := hy
      split_ifs with hj
      · simp [hf0 ⟨L.length + j, hj⟩ (Nat.le_add_right _ _)]
      · simp
    rw [htail, List.append_nil]
  have hlist_eq_range : ∀ v : List ℕ, v.length = L.length →
      ((List.range L.length).map (fun k ↦ if hk : k < 6 then v.getD k 0 else 0)) = v := by
    intro v hv
    refine List.ext_getElem (by simp [hv]) fun k hk₁ hk₂ ↦ ?_
    simp only [List.length_map, List.length_range] at hk₁
    have hk6 : k < 6 := lt_of_lt_of_le hk₁ hLlen
    simp only [List.getElem_map, List.getElem_range, hk6, ↓reduceDIte,
      List.getD_eq_getElem _ _ hk₂]
  let P : List ℕ → Bool := fun u ↦
    decide (((u.filter (· ≠ 0) : List ℕ) : Multiset ℕ) = (μ₁.parts.sort (· ≥ ·) : Multiset ℕ) ∧
      (((List.zipWith (· - ·) L u).filter (· ≠ 0) : List ℕ) : Multiset ℕ) =
        (μ₂.parts.sort (· ≥ ·) : Multiset ℕ))
  have hsum : (∑ uv ∈ antidiagonal w,
        (if (((List.finRange 6).map uv.1).filter (· ≠ 0) : Multiset ℕ) = μ₁.parts then (1 : ℤ)
          else 0) *
        (if (((List.finRange 6).map uv.2).filter (· ≠ 0) : Multiset ℕ) = μ₂.parts then 1
          else 0)) =
      ∑ u ∈ (subvecs L).toFinset, if P u then (1 : ℤ) else 0 := by
    symm
    refine sum_bij (fun u hu ↦ toAntidiag u (List.mem_toFinset.mp hu)) ?_ ?_ ?_ ?_
    · intro u hu
      obtain ⟨hlen, hle⟩ := (mem_subvecs_iff L u).mp (List.mem_toFinset.mp hu)
      rw [mem_antidiagonal]
      ext i
      simp only [toAntidiag, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply, hpw]
      by_cases hi : (e i).1 < L.length
      · rw [List.getD_eq_getElem _ _ hi]
        exact Nat.add_sub_of_le (hle (e i).1 hi)
      · have hu0 : u.getD (e i).1 0 = 0 := List.getD_eq_default u 0 (by omega)
        have hL0 : L.getD (e i).1 0 = 0 := List.getD_eq_default L 0 (by omega)
        omega
    · intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨hlen₁, -⟩ := (mem_subvecs_iff L u₁).mp (List.mem_toFinset.mp hu₁)
      obtain ⟨hlen₂, -⟩ := (mem_subvecs_iff L u₂).mp (List.mem_toFinset.mp hu₂)
      apply List.ext_getElem (hlen₁.trans hlen₂.symm)
      intro k hk₁ hk₂
      have hk6 : k < 6 := lt_of_lt_of_le (hlen₁ ▸ hk₁) hLlen
      have hf := congrArg (fun p ↦ p.1 (e.symm ⟨k, hk6⟩)) heq
      simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply, e.apply_symm_apply] at hf
      rwa [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hk₂] at hf
    · intro ⟨f, g⟩ hfg
      rw [mem_antidiagonal] at hfg
      let u : List ℕ := (List.range L.length).map fun k ↦
        if hk : k < 6 then f (e.symm ⟨k, hk⟩) else 0
      have humem : u ∈ subvecs L := by
        rw [mem_subvecs_iff]
        refine ⟨by simp [u], fun k hk ↦ ?_⟩
        have hk6 : k < 6 := lt_of_lt_of_le hk hLlen
        have hle_w : f (e.symm ⟨k, hk6⟩) ≤ w (e.symm ⟨k, hk6⟩) := by
          have hsum_i := congrArg (fun x ↦ x (e.symm ⟨k, hk6⟩)) hfg
          simp only [Finsupp.add_apply] at hsum_i
          omega
        rw [hpw, e.apply_symm_apply, List.getD_eq_getElem _ _ hk] at hle_w
        have hget : u.getD k 0 = f (e.symm ⟨k, hk6⟩) := by
          rw [List.getD_eq_getElem _ _ (by simp [u, hk])]; simp [u, hk6]
        rwa [hget]
      refine ⟨u, List.mem_toFinset.mpr humem, Prod.ext (Finsupp.ext fun i ↦ ?_)
        (Finsupp.ext fun i ↦ ?_)⟩
      · simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply]
        by_cases hi : (e i).1 < L.length
        · rw [List.getD_eq_getElem _ _ (by simp [u, hi])]
          simp [u, (e i).2, e.symm_apply_apply]
        · rw [List.getD_eq_default u 0 (by simp [u]; omega)]
          have hsum_i := congrArg (fun x ↦ x i) hfg
          have hw0 : w i = 0 := by rw [hpw, List.getD_eq_default L 0 (by omega)]
          simp only [Finsupp.add_apply, hw0] at hsum_i
          omega
      · simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply]
        have hsum_i := congrArg (fun x ↦ x i) hfg
        dsimp only at hsum_i
        rw [Finsupp.add_apply, hpw] at hsum_i
        by_cases hi : (e i).1 < L.length
        · rw [List.getD_eq_getElem L 0 hi, List.getD_eq_getElem u 0 (by simp [u, hi])]
          rw [List.getD_eq_getElem L 0 hi] at hsum_i
          simp only [u, List.getElem_map, List.getElem_range, (e i).2, ↓reduceDIte, Fin.eta,
            e.symm_apply_apply]
          omega
        · rw [List.getD_eq_default u 0 (by simp [u]; omega),
            List.getD_eq_default L 0 (by omega)]
          rw [List.getD_eq_default L 0 (by omega)] at hsum_i
          omega
    · intro u hu
      obtain ⟨hlen, -⟩ := (mem_subvecs_iff L u).mp (List.mem_toFinset.mp hu)
      have hf1 : (((List.finRange 6).map (toAntidiag u (List.mem_toFinset.mp hu)).1).filter
          (· ≠ 0) : Multiset ℕ) = ((u.filter (· ≠ 0) : List ℕ) : Multiset ℕ) := by
        rw [hperm_mset, hfilter_take _ (fun i hi ↦ by
          simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply, e.apply_symm_apply]
          exact List.getD_eq_default u 0 (by omega))]
        congr 2
        simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply, e.apply_symm_apply]
        exact hlist_eq_range u hlen
      have hzip_len : (List.zipWith (· - ·) L u).length = L.length := by simp [hlen]
      have hf2 : (((List.finRange 6).map (toAntidiag u (List.mem_toFinset.mp hu)).2).filter
          (· ≠ 0) : Multiset ℕ) =
            (((List.zipWith (· - ·) L u).filter (· ≠ 0) : List ℕ) : Multiset ℕ) := by
        rw [hperm_mset, hfilter_take _ (fun i hi ↦ by
          simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply, e.apply_symm_apply]
          rw [List.getD_eq_default L 0 hi, List.getD_eq_default u 0 (by omega)])]
        congr 2
        refine List.ext_getElem (by simp [hzip_len]) fun k hk₁ _ ↦ ?_
        simp only [List.length_map, List.length_range] at hk₁
        have hk6 : k < 6 := lt_of_lt_of_le hk₁ hLlen
        have hku : k < u.length := hlen ▸ hk₁
        simp only [toAntidiag, Finsupp.equivFunOnFinite_symm_apply_apply, e.apply_symm_apply,
          List.getElem_map, List.getElem_range, hk6, ↓reduceDIte, List.getElem_zipWith]
        rw [List.getD_eq_getElem _ _ hk₁, List.getD_eq_getElem _ _ hku]
      rw [hf1, hf2]
      simp only [P, decide_eq_true_eq, Multiset.sort_eq]
      split_ifs <;> simp_all
  rw [hsum, sum_boole, mulMsymmCount, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((subvecs_nodup L).filter _), List.toFinset_filter]

private def genSortedPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => []
  | _ + 1, _, 0 => [[]]
  | _ + 1, 0, _ + 1 => []
  | fuel + 1, b + 1, m + 1 =>
    genSortedPartsAux fuel b (m + 1) ++
      if b + 1 ≤ m + 1 then
        (genSortedPartsAux fuel (b + 1) (m - b)).map ((b + 1) :: ·)
      else []

private def genSortedParts (b m : ℕ) : List (List ℕ) :=
  genSortedPartsAux (b + m + 1) b m

private theorem mem_genSortedPartsAux : ∀ (fuel b m : ℕ) (L : List ℕ),
    b + m < fuel → L.Pairwise (· ≥ ·) → (∀ x ∈ L, 0 < x) → (∀ x ∈ L, x ≤ b) →
      L.sum = m → L ∈ genSortedPartsAux fuel b m
  | 0, _, _, _, hfuel, _, _, _, _ => by omega
  | _ + 1, _, 0, L, _, _, hpos, _, hsum => by
    cases L with
    | nil => simp [genSortedPartsAux]
    | cons x xs =>
      have hxpos := hpos x List.mem_cons_self
      rw [List.sum_cons] at hsum
      omega
  | _ + 1, 0, _ + 1, L, _, _, hpos, hle, hsum => by
    cases L with
    | nil => simp at hsum
    | cons x xs =>
      have hxpos := hpos x List.mem_cons_self
      have hxle := hle x List.mem_cons_self
      omega
  | fuel + 1, b + 1, m + 1, L, hfuel, hpw, hpos, hle, hsum => by
    cases L with
    | nil => simp at hsum
    | cons x xs =>
      have hxpos := hpos x List.mem_cons_self
      have hxle := hle x List.mem_cons_self
      rw [genSortedPartsAux, List.mem_append]
      rcases Nat.lt_or_eq_of_le hxle with hlt | rfl
      · left
        refine mem_genSortedPartsAux fuel b (m + 1) (x :: xs) (by omega) hpw hpos ?_ hsum
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · have hyx : x ≥ y := (List.pairwise_cons.mp hpw).1 y hy'
          omega
      · right
        have hbm : b + 1 ≤ m + 1 := by rw [← hsum, List.sum_cons]; omega
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hbm h, List.mem_map]
        refine ⟨xs, mem_genSortedPartsAux fuel (b + 1) (m - b) xs (by omega)
          (List.pairwise_cons.mp hpw).2 (fun y hy ↦ hpos y (List.mem_cons_of_mem (b + 1) hy))
          (fun y hy ↦ (List.pairwise_cons.mp hpw).1 y hy)
          (by rw [List.sum_cons] at hsum; omega), rfl⟩

private theorem mem_genSortedParts (b m : ℕ) (L : List ℕ)
    (hpw : L.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ L, 0 < x) (hle : ∀ x ∈ L, x ≤ b)
    (hsum : L.sum = m) : L ∈ genSortedParts b m :=
  mem_genSortedPartsAux (b + m + 1) b m L (Nat.lt_succ_self _) hpw hpos hle hsum

private theorem forall_partition_six_iff (P : List ℕ → Prop) [DecidablePred P] :
    ((genSortedParts 6 6).all fun L ↦ decide (P L)) = true →
      ∀ ν : (6 : ℕ).Partition, P (ν.parts.sort (· ≥ ·)) := by
  intro hall ν
  have hmem : ν.parts.sort (· ≥ ·) ∈ genSortedParts 6 6 := by
    refine mem_genSortedParts 6 6 _ (Multiset.pairwise_sort _ _)
      (fun x hx ↦ ν.parts_pos ((Multiset.mem_sort _).mp hx))
      (fun x hx ↦ ?_) (Nat.Partition.sum_sort_parts ν)
    have hmem_parts : x ∈ ν.parts := (Multiset.mem_sort _).mp hx
    have hle := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) x hmem_parts
    rwa [ν.parts_sum] at hle
  simpa using List.all_eq_true.mp hall _ hmem

private theorem of_mul_of_stableMsymm_eq_of_six {a b : ℕ} (hab : a + b = 6)
    (μ₁ : a.Partition) (μ₂ : b.Partition) (rhs : TauCeti.stableSymmetricSubmodule ℤ 6)
    (hrepr : ∀ ν : (6 : ℕ).Partition,
      mulMsymmCount (μ₁.parts.sort (· ≥ ·)) (μ₂.parts.sort (· ≥ ·)) (ν.parts.sort (· ≥ ·)) =
        (TauCeti.stableMsymmBasis ℤ 6).repr rhs ν) :
    (DirectSum.of _ a (TauCeti.stableMsymm ℤ μ₁) : TauCeti.SymmetricFunction ℤ) *
        DirectSum.of _ b (TauCeti.stableMsymm ℤ μ₂) =
      DirectSum.of _ 6 rhs := by
  have hcast : ∀ {k : ℕ} (hk : k = 6) (x : TauCeti.stableSymmetricSubmodule ℤ k),
      (DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℤ m) k x :
          TauCeti.SymmetricFunction ℤ) =
        DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℤ m) 6
          ((DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℤ m) k x :
            TauCeti.SymmetricFunction ℤ) 6) := by
    rintro _ rfl x
    rw [DirectSum.of_eq_same]
  have hdeg : ((DirectSum.of _ a (TauCeti.stableMsymm ℤ μ₁) : TauCeti.SymmetricFunction ℤ) *
        DirectSum.of _ b (TauCeti.stableMsymm ℤ μ₂)) =
      DirectSum.of _ 6 (((DirectSum.of _ a (TauCeti.stableMsymm ℤ μ₁) :
        TauCeti.SymmetricFunction ℤ) *
        DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℤ m) b
          (TauCeti.stableMsymm ℤ μ₂)) 6) := by
    rw [DirectSum.of_mul_of]
    exact hcast hab _
  rw [hdeg]
  congr 1
  refine (TauCeti.stableMsymmBasis ℤ 6).repr.injective ?_
  ext ν
  rw [repr_mul_of_stableMsymm_six hab μ₁ μ₂ ν, hrepr ν]

private theorem sort_coe_of_pairwise : ∀ L : List ℕ, L.Pairwise (· ≥ ·) →
    (L : Multiset ℕ).sort (· ≥ ·) = L
  | [], _ => Multiset.sort_zero _
  | a :: L, h => by
    rw [List.pairwise_cons] at h
    rw [← Multiset.cons_coe,
      Multiset.sort_cons _ _ _ (fun b hb ↦ h.1 b (Multiset.mem_coe.mp hb)),
      sort_coe_of_pairwise L h.2]

private theorem partition_six_eq_iff_sort (τ ν : (6 : ℕ).Partition) :
    (τ = ν) ↔ τ.parts.sort (· ≥ ·) = ν.parts.sort (· ≥ ·) :=
  ⟨fun h ↦ h ▸ rfl, fun h ↦ Nat.Partition.ext
    (by rw [← Multiset.sort_eq τ.parts (· ≥ ·), h, Multiset.sort_eq])⟩

/-- Monomial product expansion $m_{(4)} m_{(2)} = m_{(4, 2)} + m_{(6)}$ in
`TauCeti.SymmetricFunction ℤ`. -/
theorem of_stableMsymm_four_mul_two :
    (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) :
        TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) =
    DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) := by
  rw [← map_add]
  refine of_mul_of_stableMsymm_eq_of_six (by decide : 4 + 2 = 6) _ _ _ fun ν ↦ ?_
  rw [map_add, Finsupp.add_apply, TauCeti.stableMsymmBasis_repr_stableMsymm,
    TauCeti.stableMsymmBasis_repr_stableMsymm, Finsupp.single_apply, Finsupp.single_apply]
  simp only [partition_six_eq_iff_sort]
  rw [Nat.Partition.indiscrete_parts (by decide), Nat.Partition.indiscrete_parts (by decide),
    Multiset.sort_singleton, Multiset.sort_singleton, partition42_def, partition6_def,
    mkPartition_parts, mkPartition_parts, sort_coe_of_pairwise _ (by decide),
    sort_coe_of_pairwise _ (by decide)]
  exact forall_partition_six_iff (fun L ↦
    mulMsymmCount [4] [2] L = (if [4, 2] = L then 1 else 0) + (if [6] = L then 1 else 0))
    (by decide) ν

private theorem of_stableMsymm_four_mul_doublePart_one :
    (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) :
        TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (doublePart 1 Nat.one_pos)) =
    DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) := by
  rw [← map_add]
  refine of_mul_of_stableMsymm_eq_of_six (by decide : 4 + 2 = 6) _ _ _ fun ν ↦ ?_
  rw [map_add, Finsupp.add_apply, TauCeti.stableMsymmBasis_repr_stableMsymm,
    TauCeti.stableMsymmBasis_repr_stableMsymm, Finsupp.single_apply, Finsupp.single_apply]
  simp only [partition_six_eq_iff_sort]
  rw [Nat.Partition.indiscrete_parts (by decide), Multiset.sort_singleton,
    sort_parts_doublePart 1 Nat.one_pos, partition411_def, partition51_def, mkPartition_parts,
    mkPartition_parts, sort_coe_of_pairwise _ (by decide), sort_coe_of_pairwise _ (by decide)]
  exact forall_partition_six_iff (fun L ↦
    mulMsymmCount [4] [1, 1] L =
      (if [4, 1, 1] = L then 1 else 0) + (if [5, 1] = L then 1 else 0))
    (by decide) ν

private theorem of_stableMsymm_doublePart_two_mul_two :
    (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (doublePart 2 Nat.two_pos)) :
        TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) =
    (3 : ℤ) • DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) := by
  rw [← DirectSum.of_smul ℤ, ← map_add]
  refine of_mul_of_stableMsymm_eq_of_six (by decide : 4 + 2 = 6) _ _ _ fun ν ↦ ?_
  rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
    TauCeti.stableMsymmBasis_repr_stableMsymm, TauCeti.stableMsymmBasis_repr_stableMsymm,
    Finsupp.single_apply, Finsupp.single_apply]
  simp only [partition_six_eq_iff_sort]
  rw [sort_parts_doublePart 2 Nat.two_pos, Nat.Partition.indiscrete_parts (by decide),
    Multiset.sort_singleton, partition222_def, partition42_def, mkPartition_parts,
    mkPartition_parts, sort_coe_of_pairwise _ (by decide), sort_coe_of_pairwise _ (by decide)]
  exact forall_partition_six_iff (fun L ↦
    mulMsymmCount [2, 2] [2] L =
      3 * (if [2, 2, 2] = L then 1 else 0) + (if [4, 2] = L then 1 else 0))
    (by decide) ν

/-- Monomial product expansion
$m_{(2, 2)} m_{(1, 1)} = m_{(2, 2, 1, 1)} + m_{(3, 2, 1)} + m_{(3, 3)}$ in
`TauCeti.SymmetricFunction ℤ`. -/
theorem of_stableMsymm_doublePart_two_mul_one :
    (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (doublePart 2 Nat.two_pos)) :
        TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (doublePart 1 Nat.one_pos)) =
    DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) := by
  rw [← map_add, ← map_add]
  refine of_mul_of_stableMsymm_eq_of_six (by decide : 4 + 2 = 6) _ _ _ fun ν ↦ ?_
  rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply,
    TauCeti.stableMsymmBasis_repr_stableMsymm, TauCeti.stableMsymmBasis_repr_stableMsymm,
    TauCeti.stableMsymmBasis_repr_stableMsymm, Finsupp.single_apply, Finsupp.single_apply,
    Finsupp.single_apply]
  simp only [partition_six_eq_iff_sort]
  rw [sort_parts_doublePart 2 Nat.two_pos, sort_parts_doublePart 1 Nat.one_pos,
    partition2211_def, partition321_def, partition33_def, mkPartition_parts, mkPartition_parts,
    mkPartition_parts, sort_coe_of_pairwise _ (by decide), sort_coe_of_pairwise _ (by decide),
    sort_coe_of_pairwise _ (by decide)]
  exact forall_partition_six_iff (fun L ↦
    mulMsymmCount [2, 2] [1, 1] L =
      (if [2, 2, 1, 1] = L then 1 else 0) + (if [3, 2, 1] = L then 1 else 0) +
        (if [3, 3] = L then 1 else 0))
    (by decide) ν

private theorem of_stableMsymm_indiscrete_sq {k : ℕ} (hk : 0 < k) :
    (DirectSum.of _ k (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete k)) :
        TauCeti.SymmetricFunction ℤ) ^ 2 =
      DirectSum.of _ (2 * k) (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete (2 * k))) +
        2 * DirectSum.of _ (2 * k) (TauCeti.stableMsymm ℤ (doublePart k hk)) := by
  have hid := of_stablePsum_sq_sub_two_mul_eq_two_mul_stableMsymm_doublePart ℤ hk
  rw [stablePsum_eq_stableMsymm_indiscrete, stablePsum_eq_stableMsymm_indiscrete] at hid
  linear_combination hid

/-- Monomial product expansion
$m_{(4)} m_{(1)}^2 = 2 m_{(4, 1, 1)} + m_{(4, 2)} + 2 m_{(5, 1)} + m_{(6)}$ in
`TauCeti.SymmetricFunction ℤ`. -/
theorem of_stableMsymm_four_mul_one_sq :
    (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) :
        TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) ^ 2 =
    2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) := by
  have h1 := of_stableMsymm_indiscrete_sq Nat.one_pos
  change (DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) :
      TauCeti.SymmetricFunction ℤ) ^ 2 =
    DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) +
      2 * DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (doublePart 1 Nat.one_pos)) at h1
  rw [h1, mul_add, of_stableMsymm_four_mul_two, mul_left_comm _ (2 : TauCeti.SymmetricFunction ℤ),
    of_stableMsymm_four_mul_doublePart_one]
  ring

/-- Monomial product expansion $m_{(2)}^3 = 6 m_{(2, 2, 2)} + 3 m_{(4, 2)} + m_{(6)}$ in
`TauCeti.SymmetricFunction ℤ`. -/
theorem of_stableMsymm_two_pow_three :
    (DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) :
        TauCeti.SymmetricFunction ℤ) ^ 3 =
    6 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) +
      3 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) := by
  have h2 := of_stableMsymm_indiscrete_sq Nat.two_pos
  change (DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) :
      TauCeti.SymmetricFunction ℤ) ^ 2 =
    DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) +
      2 * DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (doublePart 2 Nat.two_pos)) at h2
  rw [pow_succ, h2, add_mul, of_stableMsymm_four_mul_two, mul_assoc,
    of_stableMsymm_doublePart_two_mul_two, zsmul_eq_mul, Int.cast_ofNat]
  ring

/-- Monomial product expansion
$m_{(2)}^2 m_{(1)}^2 = 4 m_{(2,2,1,1)} + 6 m_{(2,2,2)} + 4 m_{(3,2,1)} + 4 m_{(3,3)} +
2 m_{(4,1,1)} + 3 m_{(4,2)} + 2 m_{(5,1)} + m_{(6)}$ in `TauCeti.SymmetricFunction ℤ`. -/
theorem of_stableMsymm_two_sq_mul_one_sq :
    (DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) :
        TauCeti.SymmetricFunction ℤ) ^ 2 *
      DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) ^ 2 =
    4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
      6 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) +
      3 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) := by
  have h1 := of_stableMsymm_indiscrete_sq Nat.one_pos
  change (DirectSum.of _ 1 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 1)) :
      TauCeti.SymmetricFunction ℤ) ^ 2 =
    DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) +
      2 * DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (doublePart 1 Nat.one_pos)) at h1
  have h2 := of_stableMsymm_indiscrete_sq Nat.two_pos
  change (DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 2)) :
      TauCeti.SymmetricFunction ℤ) ^ 2 =
    DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) +
      2 * DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (doublePart 2 Nat.two_pos)) at h2
  have h22_2 := of_stableMsymm_doublePart_two_mul_two
  rw [zsmul_eq_mul, Int.cast_ofNat] at h22_2
  rw [h2, h1]
  linear_combination
    of_stableMsymm_four_mul_two + 2 * of_stableMsymm_four_mul_doublePart_one +
      2 * h22_2 + 4 * of_stableMsymm_doublePart_two_mul_one

/-- Monomial-basis simplification of the alternating power-sum sum at $\lambda = (2, 1)$:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}((2,1))} (-1)^{\ell(\tilde{\lambda})} p_{\tilde{\lambda}}
= 4 m_{(2,2,1,1)} + 4 m_{(3,2,1)} + 4 m_{(3,3)}$. -/
theorem sum_ev_partition21_eq_linear_msymm :
    ((ev partition21).map fun tildeLam ↦
        (-1 : TauCeti.SymmetricFunction ℤ) ^ tildeLam.parts.card *
          DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ tildeLam)).sum =
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
        4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
        4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) := by
  rw [sum_ev_partition21_eq_single_msymm,
    mul_assoc (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (Nat.Partition.indiscrete 4)) :
      TauCeti.SymmetricFunction ℤ),
    ← sq, of_stableMsymm_four_mul_two, of_stableMsymm_four_mul_one_sq,
    of_stableMsymm_two_pow_three, of_stableMsymm_two_sq_mul_one_sq]
  ring

/-- Factorized two-copy monomial evaluation at $\lambda = (2, 1)$:
$\sum_{\tilde{\lambda} \in \mathrm{Ev}((2,1))} (-1)^{\ell(\tilde{\lambda})} p_{\tilde{\lambda}}
= 2^2 m_{(2,2)} m_{(1,1)}$ in `TauCeti.SymmetricFunction ℤ`. -/
theorem sum_ev_partition21_eq_four_mul_doublePart :
    ((ev partition21).map fun tildeLam ↦
        (-1 : TauCeti.SymmetricFunction ℤ) ^ tildeLam.parts.card *
          DirectSum.of _ 6 (TauCeti.stablePsumPartBases ℤ tildeLam)).sum =
      2 ^ 2 *
        (DirectSum.of _ 4 (TauCeti.stableMsymm ℤ (doublePart 2 Nat.two_pos)) *
          DirectSum.of _ 2 (TauCeti.stableMsymm ℤ (doublePart 1 Nat.one_pos))) := by
  rw [sum_ev_partition21_eq_linear_msymm, of_stableMsymm_doublePart_two_mul_one]
  ring

/-- The literal $17$-term sum written with $+ m_{(6)}$ instead of $- m_{(6)}$ in the second
grouped expansion at $\lambda = (2, 1)$ evaluates to
$2 m_{(6)} + 4 m_{(2,2,1,1)} + 4 m_{(3,2,1)} + 4 m_{(3,3)}$. -/
theorem literal_seventeen_term_sum_partition21_eq :
    (DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) : TauCeti.SymmetricFunction ℤ) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) -
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) -
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) -
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) -
      6 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) -
      3 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) -
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
      6 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) +
      3 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) =
    2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) := by
  ring

/-- Explicit counterexample to the intermediate sign typo at $\lambda = (2, 1)$: the literal
$17$-term sum with $+ m_{(6)}$ in place of $- m_{(6)}$ does not equal
$4 m_{(2,2,1,1)} + 4 m_{(3,2,1)} + 4 m_{(3,3)}$ in `TauCeti.SymmetricFunction ℤ`. -/
theorem literal_seventeen_term_sum_partition21_ne :
    (DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) : TauCeti.SymmetricFunction ℤ) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) -
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) -
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) -
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) -
      6 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) -
      3 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) -
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
      6 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition222) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition411) +
      3 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition42) +
      2 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition51) +
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) ≠
    4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition2211) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition321) +
      4 * DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition33) := by
  rw [literal_seventeen_term_sum_partition21_eq]
  intro heq
  have h2m6 : (2 : TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) = 0 := by
    linear_combination heq
  have hsmul : (2 : TauCeti.SymmetricFunction ℤ) *
      DirectSum.of _ 6 (TauCeti.stableMsymm ℤ partition6) =
    DirectSum.of _ 6 ((2 : ℤ) • TauCeti.stableMsymm ℤ partition6) := by
    rw [DirectSum.of_smul ℤ, zsmul_eq_mul, Int.cast_ofNat]
  rw [hsmul] at h2m6
  have hcomp := congrArg (fun f : TauCeti.SymmetricFunction ℤ ↦
    (TauCeti.stableMsymmBasis ℤ 6).repr (f 6) partition6) h2m6
  simp only [DirectSum.of_eq_same, DirectSum.zero_apply, map_smul, map_zero,
    TauCeti.stableMsymmBasis_repr_stableMsymm, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply] at hcomp
  omega

end Papers.arxiv_2410_04644
