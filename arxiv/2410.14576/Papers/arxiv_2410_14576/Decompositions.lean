module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suman Mondal, Dhiren Kumar Basnet,
   "Idempotents of $\mathbb{Z}_n$", arXiv:2410.14576, https://arxiv.org/abs/2410.14576. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2410_14576.ExactDivisorEquiv
public import Papers.arxiv_2410_14576.FamilyCardinality
public import Papers.arxiv_2410_14576.OneSidedFamilies
public import Papers.arxiv_2410_14576.PrimeSplits
public import Papers.arxiv_2410_14576.SibleyUniqueness

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum.Prime

/-!
# Idempotent Decompositions and Global Representation Theorem in $\mathbb{Z}_n$

This module formalizes the three complete idempotent decompositions (Propositions 5.1, 5.2, and
5.3) and the global representation theorem (Theorem 5.1) from Section 5 (Final Results) of Suman
Mondal and Dhiren Kumar Basnet, *Idempotents of $\mathbb{Z}_n$*, `arXiv:2410.14576`
(lines 372–525), together with a compiling `ZMod 10` counterexample documenting the index slip in
the second single-form decomposition.

## Main declarations

- `Papers.arxiv_2410_14576.idempotent_decomp_odd`: for odd `k ≥ 2`, the `2 ^ k` idempotents
  of `ZMod n` are partitioned into `{0, 1}` and the pairwise disjoint families
  `idempotentFamily p_ α h` for `1 ≤ h ≤ (k - 1) / 2`.
- `Papers.arxiv_2410_14576.idempotent_decomp_even`,
  `Papers.arxiv_2410_14576.idempotent_decomp_even_canonical`: for even `k ≥ 2` and any
  half-size split transversal `𝒜` avoiding complementary pairs (explicitly inhabited by
  `canonicalHalfTransversal`), the `2 ^ k` idempotents of `ZMod n` are partitioned into
  `{0, 1}`, `idempotentFamily p_ α h` (`1 ≤ h ≤ k / 2 - 1`), and `halfIdempotentFamily p_ α 𝒜`.
- `Papers.arxiv_2410_14576.idempotent_decomp_addOne`,
  `Papers.arxiv_2410_14576.idempotent_decomp_subMul`: for every `k ≥ 2`, the `2 ^ k`
  idempotents of `ZMod n` are partitioned into `{0, 1}` and either
  `addOneIdempotentFamily p_ α h` (`1 ≤ h ≤ k - 1`) or `subMulIdempotentFamily p_ α h`
  (`1 ≤ h ≤ k - 1`, repaired with `1 ≤ t ≤ p - 1`).
- `Papers.arxiv_2410_14576.counterexample_proposition_5_3`: counterexample in `ZMod 10`
  (`n = 2 * 5 ≥ 6`) showing that replacing `1 ≤ t ≤ p - 1` by `1 ≤ s ≤ p - 1` leaves zero valid
  splits.
- `Papers.arxiv_2410_14576.exists_idempotent_repr_of_isNontrivialIdempotent`: for every
  `n : ℕ` and every nontrivial idempotent `e : ZMod n`, `e` has both an
  `((r * m + 1 : ℕ) : ZMod n)` representation and an `(((p - r) * m : ℕ) : ZMod n)`
  representation with positive coprime factors `n = p * m`, `1 ≤ r ≤ p - 1`, `p.Coprime r`, and
  `p ∣ r * m + 1`.

## Source correspondence

- Section 5, odd/even $k$ idempotent decomposition (lines 374–397): `idempotent_decomp_odd`,
  `idempotent_decomp_even`, `idempotent_decomp_even_canonical`.
- Section 5, single-form decompositions over `1 ≤ h ≤ k - 1` (lines 455–478):
  `idempotent_decomp_addOne`, `idempotent_decomp_subMul`, `counterexample_proposition_5_3`.
- Section 5, global representation theorem for arbitrary `n` (lines 514–522):
  `exists_idempotent_repr_of_isNontrivialIdempotent`.

## Formalization Notes

- **Typographical index slip `1 ≤ r, s ≤ p - 1` instead of `1 ≤ r, t ≤ p - 1`**
  (`arXiv:2410.14576`, lines 470 and 474): for `n = 10 = 2 * 5 ≥ 6` (`k = 2`), the split
  `(p, m) = (2, 5)` has `s = 2 > p - 1 = 1` and `(p, m) = (5, 2)` has `s = 0 < 1`, so no split
  satisfies `1 ≤ s ≤ p - 1` (`counterexample_proposition_5_3`). Using `1 ≤ r, t ≤ p - 1` makes the
  decomposition hold for every `k ≥ 2` (`idempotent_decomp_subMul`).
-/

public section

namespace Papers.arxiv_2410_14576

open scoped Papers.arxiv_2410_14576

private lemma prod_primePow_pos_decomp {k : ℕ} (p_ α : Fin k → ℕ)
    (hp_prime : ∀ i, (p_ i).Prime) :
    0 < ∏ i : Fin k, p_ i ^ α i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (hp_prime i).ne_zero)

private lemma filter_idempotents_eq_and_card_of_disjoint
    {k : ℕ} (p_ α : Fin k → ℕ) (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) (hk : 2 ≤ k)
    {B : Finset (ZMod (∏ i : Fin k, p_ i ^ α i))}
    (hB_nontriv : ∀ e ∈ B, IsNontrivialIdempotent e)
    (hB_card : B.card = 2 ^ k - 2) :
    ((↑({0, 1} ∪ B) : Set (ZMod (∏ i : Fin k, p_ i ^ α i))) =
        {e | IsIdempotentElem e}) ∧
      (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i), IsIdempotentElem e ↔ e ∈ ({0, 1} ∪ B)) ∧
      ({0, 1} ∪ B).card = 2 ^ k ∧
      Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i))) B := by
  let n := ∏ i : Fin k, p_ i ^ α i
  have hn_pos : 0 < n := prod_primePow_pos_decomp p_ α hp_prime
  have hn_ne0 : NeZero n := ⟨hn_pos.ne'⟩
  have h1_lt_n : 1 < n := by
    have hk0 : 0 < k := by omega
    let i₀ : Fin k := ⟨0, hk0⟩
    have hi₀ : 2 ≤ p_ i₀ ^ α i₀ :=
      le_trans (hp_prime i₀).two_le (Nat.le_self_pow (by have := hα i₀; omega) _)
    have hdvd : p_ i₀ ^ α i₀ ∣ n := Finset.dvd_prod_of_mem _ (Finset.mem_univ i₀)
    have h2le : 2 ≤ n := le_trans hi₀ (Nat.le_of_dvd hn_pos hdvd)
    omega
  have hn1 : Fact (1 < n) := ⟨h1_lt_n⟩
  have hdisj : Disjoint ({0, 1} : Finset (ZMod n)) B := by
    rw [Finset.disjoint_left]
    intro e he01 heB
    have hnt := (isNontrivialIdempotent_iff.mp (hB_nontriv e heB)).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he01
    rcases he01 with rfl | rfl
    · exact hnt.1 rfl
    · exact hnt.2 rfl
  have h01_card : ({0, 1} : Finset (ZMod n)).card = 2 :=
    Finset.card_pair zero_ne_one
  have h2pow : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hunion_card : ({0, 1} ∪ B).card = 2 ^ k := by
    rw [Finset.card_union_of_disjoint hdisj, h01_card, hB_card]
    omega
  have hsub : {0, 1} ∪ B ⊆ Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e) := by
    intro e he
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ e, ?_⟩
    rcases Finset.mem_union.mp he with he01 | heB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at he01
      rcases he01 with rfl | rfl
      · exact IsIdempotentElem.zero
      · exact IsIdempotentElem.one
    · exact (isNontrivialIdempotent_iff.mp (hB_nontriv e heB)).1
  have htot : (Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e)).card = 2 ^ k :=
    card_idempotent_zmod_of_factorization hp_prime hp_inj hα rfl
  have heq_fin : Finset.univ.filter (fun e : ZMod n ↦ IsIdempotentElem e) = {0, 1} ∪ B :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hunion_card, htot])).symm
  have hiff : ∀ e : ZMod n, IsIdempotentElem e ↔ e ∈ ({0, 1} ∪ B) := fun e ↦ by
    rw [← heq_fin, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]
  have hset : (↑({0, 1} ∪ B) : Set (ZMod n)) = {e | IsIdempotentElem e} := by
    ext e
    exact (hiff e).symm
  exact ⟨hset, hiff, hunion_card, hdisj⟩

private lemma sum_range_eq_zero_add_sum_Icc (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.range n, f i = f 0 + ∑ i ∈ Finset.Icc 1 (n - 1), f i := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn,
    show Finset.Ico 1 n = Finset.Icc 1 (n - 1) by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

private lemma idempotent_decomp_biUnion
    {k : ℕ} (p_ α : Fin k → ℕ) (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_)
    (hα : ∀ i, 1 ≤ α i) (hk : 2 ≤ k) (top : ℕ)
    (fam : ℕ → Finset (ZMod (∏ i : Fin k, p_ i ^ α i)))
    (hpw : (Finset.Icc 1 top : Set ℕ).PairwiseDisjoint fam)
    (hnontriv : ∀ h ∈ Finset.Icc 1 top, ∀ e ∈ fam h, IsNontrivialIdempotent e)
    (hcard : (∑ h ∈ Finset.Icc 1 top, (fam h).card) = 2 ^ k - 2) :
    (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i),
      IsIdempotentElem e ↔ e ∈ ({0, 1} ∪ (Finset.Icc 1 top).biUnion fam)) ∧
      ((↑({0, 1} ∪ (Finset.Icc 1 top).biUnion fam) : Set (ZMod (∏ i : Fin k, p_ i ^ α i))) =
        {e | IsIdempotentElem e}) ∧
      ({0, 1} ∪ (Finset.Icc 1 top).biUnion fam).card = 2 ^ k ∧
      ((Finset.Icc 1 top).biUnion fam).card = 2 ^ k - 2 ∧
      Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)))
        ((Finset.Icc 1 top).biUnion fam) ∧
      (Finset.Icc 1 top : Set ℕ).PairwiseDisjoint fam := by
  let B := (Finset.Icc 1 top).biUnion fam
  have hB_nontriv : ∀ e ∈ B, IsNontrivialIdempotent e := by
    intro e he
    obtain ⟨h, hh, heh⟩ := Finset.mem_biUnion.mp he
    exact hnontriv h hh e heh
  have hB_card : B.card = 2 ^ k - 2 := by
    rw [Finset.card_biUnion (fun g hg h hh hne ↦ hpw hg hh hne), hcard]
  obtain ⟨hset, hiff, hunion, hdisj⟩ :=
    filter_idempotents_eq_and_card_of_disjoint p_ α hp_prime hp_inj hα hk hB_nontriv hB_card
  exact ⟨hiff, hset, hunion, hB_card, hdisj, hpw⟩

/-- For odd `k ≥ 2`, the `2 ^ k` idempotents of `ZMod (∏ i : Fin k, p_ i ^ α i)` are partitioned
into `{0, 1}` and the pairwise disjoint families `idempotentFamily p_ α h` for
`1 ≤ h ≤ (k - 1) / 2`. -/
theorem idempotent_decomp_odd
    {k : ℕ} {p_ α : Fin k → ℕ} (hk : 2 ≤ k) (hk_odd : Odd k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i) :
    (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪ (Finset.Icc 1 ((k - 1) / 2)).biUnion (idempotentFamily p_ α))) ∧
      ((↑({0, 1} ∪ (Finset.Icc 1 ((k - 1) / 2)).biUnion (idempotentFamily p_ α)) :
          Set (ZMod (∏ i : Fin k, p_ i ^ α i))) = {e | IsIdempotentElem e}) ∧
      ({0, 1} ∪ (Finset.Icc 1 ((k - 1) / 2)).biUnion (idempotentFamily p_ α)).card = 2 ^ k ∧
      ((Finset.Icc 1 ((k - 1) / 2)).biUnion (idempotentFamily p_ α)).card = 2 ^ k - 2 ∧
      Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)))
        ((Finset.Icc 1 ((k - 1) / 2)).biUnion (idempotentFamily p_ α)) ∧
      (Finset.Icc 1 ((k - 1) / 2) : Set ℕ).PairwiseDisjoint (idempotentFamily p_ α) := by
  obtain ⟨m, rfl⟩ := hk_odd
  have hm1 : 1 ≤ m := by omega
  have hdiv : (2 * m + 1 - 1) / 2 = m := by omega
  have hpw : (Finset.Icc 1 ((2 * m + 1 - 1) / 2) : Set ℕ).PairwiseDisjoint
      (idempotentFamily p_ α) := by
    intro g hg h hh hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hg hh
    exact disjoint_idempotentFamily hp_prime hp_inj hα hg.1 (by omega) hh.1 (by omega)
      hne (by omega)
  have hcard : (∑ h ∈ Finset.Icc 1 ((2 * m + 1 - 1) / 2),
      (idempotentFamily p_ α h).card) = 2 ^ (2 * m + 1) - 2 := by
    calc
      ∑ h ∈ Finset.Icc 1 ((2 * m + 1 - 1) / 2), (idempotentFamily p_ α h).card
        = ∑ h ∈ Finset.Icc 1 m, 2 * Nat.choose (2 * m + 1) h := by
          rw [hdiv]
          refine Finset.sum_congr rfl fun h hh ↦ ?_
          rw [Finset.mem_Icc] at hh
          exact card_idempotentFamily_ne_half hp_prime hp_inj hα hh.1 (by omega) (by omega)
      _ = 2 * ∑ h ∈ Finset.Icc 1 m, Nat.choose (2 * m + 1) h := (Finset.mul_sum _ _ _).symm
      _ = 2 * (4 ^ m - 1) := by
          have hhalf := Nat.sum_range_choose_halfway m
          have hsplit := sum_range_eq_zero_add_sum_Icc
            (fun i ↦ (2 * m + 1).choose i) (n := m + 1) (by omega)
          rw [Nat.add_sub_cancel, Nat.choose_zero_right] at hsplit
          have hsum_sub : ∑ i ∈ Finset.Icc 1 m, (2 * m + 1).choose i = 4 ^ m - 1 := by omega
          rw [hsum_sub]
      _ = 2 ^ (2 * m + 1) - 2 := by
          have h4m : 4 ^ m = 2 ^ (2 * m) := by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
          have hpow_ge : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by norm_num)
          rw [h4m, pow_succ', Nat.mul_sub_left_distrib, mul_one]
  refine idempotent_decomp_biUnion p_ α hp_prime hp_inj hα hk _ _ hpw (fun h hh e he ↦ ?_) hcard
  rw [Finset.mem_Icc] at hh
  exact isNontrivialIdempotent_of_mem_idempotentFamily p_ α hp_prime hp_inj hα hh.1 (by omega) he

/-- For even `k ≥ 2` and any half-size transversal `𝒜` with `splitProd p_ α S ≠ splitComp p_ α T`
and `splitProd p_ α T ≠ splitComp p_ α S` for distinct `S, T ∈ 𝒜`, the `2 ^ k` idempotents of
`ZMod (∏ i : Fin k, p_ i ^ α i)` are partitioned into `{0, 1}`, `idempotentFamily p_ α h`
(`1 ≤ h ≤ k / 2 - 1`), and `halfIdempotentFamily p_ α 𝒜`. -/
theorem idempotent_decomp_even
    {k : ℕ} {p_ α : Fin k → ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i)
    (𝒜 : Finset (Finset (Fin k)))
    (h𝒜_card : ∀ S ∈ 𝒜, S.card = k / 2)
    (h𝒜_cover : ∀ S : Finset (Fin k), S.card = k / 2 → S ∈ 𝒜 ∨ Sᶜ ∈ 𝒜)
    (h𝒜_norep : ∀ S ∈ 𝒜, ∀ T ∈ 𝒜, S ≠ T →
      splitProd p_ α S ≠ splitComp p_ α T ∧ splitProd p_ α T ≠ splitComp p_ α S) :
    (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪
          ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α) ∪
            halfIdempotentFamily p_ α 𝒜))) ∧
      ((↑({0, 1} ∪
          ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α) ∪
            halfIdempotentFamily p_ α 𝒜)) : Set (ZMod (∏ i : Fin k, p_ i ^ α i))) =
        {e | IsIdempotentElem e}) ∧
      ({0, 1} ∪
        ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α) ∪
          halfIdempotentFamily p_ α 𝒜)).card = 2 ^ k ∧
      halfIdempotentFamily p_ α 𝒜 = idempotentFamily p_ α (k / 2) ∧
      (halfIdempotentFamily p_ α 𝒜).card = Nat.choose k (k / 2) ∧
      Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)))
        ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α) ∪
          halfIdempotentFamily p_ α 𝒜) ∧
      Disjoint ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α))
        (halfIdempotentFamily p_ α 𝒜) ∧
      (Finset.Icc 1 (k / 2 - 1) : Set ℕ).PairwiseDisjoint (idempotentFamily p_ α) := by
  let L := (Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α)
  let H := halfIdempotentFamily p_ α 𝒜
  change (∀ e, IsIdempotentElem e ↔ e ∈ ({0, 1} ∪ (L ∪ H))) ∧
    ((↑({0, 1} ∪ (L ∪ H)) : Set (ZMod (∏ i : Fin k, p_ i ^ α i))) = {e | IsIdempotentElem e}) ∧
    ({0, 1} ∪ (L ∪ H)).card = 2 ^ k ∧
    H = idempotentFamily p_ α (k / 2) ∧
    H.card = Nat.choose k (k / 2) ∧
    Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i))) (L ∪ H) ∧
    Disjoint L H ∧
    (Finset.Icc 1 (k / 2 - 1) : Set ℕ).PairwiseDisjoint (idempotentFamily p_ α)
  obtain ⟨m, rfl⟩ := hk_even
  have hm1 : 1 ≤ m := by omega
  have h2m_div : (m + m) / 2 = m := by omega
  have hH_eq : H = idempotentFamily p_ α m := by
    simpa [H, h2m_div] using halfIdempotentFamily_eq_idempotentFamily
      hk ⟨m, rfl⟩ hp_prime hp_inj hα h𝒜_card h𝒜_cover
  have hH_card : H.card = Nat.choose (m + m) m := by
    have hcard := (card_halfIdempotentFamily hk ⟨m, rfl⟩ hp_prime hp_inj hα
      h𝒜_card h𝒜_cover h𝒜_norep).1
    simpa [H, h2m_div] using hcard
  have hpw : (Finset.Icc 1 ((m + m) / 2 - 1) : Set ℕ).PairwiseDisjoint
      (idempotentFamily p_ α) := by
    intro g hg h hh hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hg hh
    exact disjoint_idempotentFamily hp_prime hp_inj hα hg.1 (by omega) hh.1 (by omega)
      hne (by omega)
  have hdisj_LH : Disjoint L H := by
    rw [Finset.disjoint_left]
    intro e heL heH
    obtain ⟨g, hg, heg⟩ := Finset.mem_biUnion.mp heL
    rw [Finset.mem_Icc] at hg
    rw [hH_eq] at heH
    have hd := disjoint_idempotentFamily hp_prime hp_inj hα hg.1 (by omega)
      hm1 (by omega) (by omega : g ≠ m) (by omega : g + m ≠ m + m)
    exact Finset.disjoint_left.mp hd heg heH
  have hLH_nontriv : ∀ e ∈ L ∪ H, IsNontrivialIdempotent e := by
    intro e he
    rcases Finset.mem_union.mp he with heL | heH
    · obtain ⟨h, hh, heh⟩ := Finset.mem_biUnion.mp heL
      rw [Finset.mem_Icc] at hh
      exact isNontrivialIdempotent_of_mem_idempotentFamily p_ α hp_prime hp_inj hα
        hh.1 (by omega) heh
    · rw [hH_eq] at heH
      exact isNontrivialIdempotent_of_mem_idempotentFamily p_ α hp_prime hp_inj hα
        hm1 (by omega) heH
  have hsum_L : L.card = ∑ h ∈ Finset.Icc 1 (m - 1), 2 * Nat.choose (m + m) h := by
    rw [Finset.card_biUnion (fun g hg h hh hne ↦ hpw hg hh hne)]
    rw [show (m + m) / 2 - 1 = m - 1 by omega]
    refine Finset.sum_congr rfl fun h hh ↦ ?_
    rw [Finset.mem_Icc] at hh
    exact card_idempotentFamily_ne_half hp_prime hp_inj hα hh.1 (by omega) (by omega)
  have hchoose_sym : ∑ h ∈ Finset.Icc 1 (m - 1), Nat.choose (m + m) h =
      ∑ h ∈ Finset.Icc (m + 1) (2 * m - 1), Nat.choose (m + m) h := by
    refine Finset.sum_bij (fun h _ ↦ m + m - h) ?_ ?_ ?_ ?_
    · intro h hh; rw [Finset.mem_Icc] at hh ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      exact ⟨m + m - b, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro h hh
      rw [Finset.mem_Icc] at hh
      exact (Nat.choose_symm (by omega : h ≤ m + m)).symm
  have hsum_all : (∑ i ∈ Finset.range (m + m + 1), Nat.choose (m + m) i) =
      1 + (∑ h ∈ Finset.Icc 1 (m - 1), Nat.choose (m + m) h) + Nat.choose (m + m) m +
        (∑ h ∈ Finset.Icc (m + 1) (2 * m - 1), Nat.choose (m + m) h) + 1 := by
    have hsplit_top : ∑ i ∈ Finset.range (m + m + 1), Nat.choose (m + m) i =
        (∑ i ∈ Finset.range (m + m), Nat.choose (m + m) i) + Nat.choose (m + m) (m + m) :=
      Finset.sum_range_succ _ _
    have hsplit_bot :=
      sum_range_eq_zero_add_sum_Icc (fun i ↦ (m + m).choose i) (n := m + m) (by omega)
    rw [show m + m - 1 = 2 * m - 1 by omega] at hsplit_bot
    have hsplit_mid : ∑ i ∈ Finset.Icc 1 (2 * m - 1), Nat.choose (m + m) i =
        (∑ h ∈ Finset.Icc 1 (m - 1), Nat.choose (m + m) h) + Nat.choose (m + m) m +
          ∑ h ∈ Finset.Icc (m + 1) (2 * m - 1), Nat.choose (m + m) h := by
      have h1 : Finset.Icc 1 (2 * m - 1) = Finset.Icc 1 m ∪ Finset.Icc (m + 1) (2 * m - 1) := by
        ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have h2 : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) (2 * m - 1)) := by
        rw [Finset.disjoint_left]; intro i hi1 hi2
        rw [Finset.mem_Icc] at hi1 hi2; omega
      have h3 : ∑ i ∈ Finset.Icc 1 m, Nat.choose (m + m) i =
          (∑ h ∈ Finset.Icc 1 (m - 1), Nat.choose (m + m) h) + Nat.choose (m + m) m := by
        rw [show Finset.Icc 1 m = Finset.Ico 1 (m + 1) by
            ext i; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
          Finset.sum_Ico_succ_top hm1,
          show Finset.Ico 1 m = Finset.Icc 1 (m - 1) by
            ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]
      rw [h1, Finset.sum_union h2, h3]
    rw [hsplit_top, Nat.choose_self, hsplit_bot, Nat.choose_zero_right, hsplit_mid]
    ring
  rw [Nat.sum_range_choose, ← hchoose_sym] at hsum_all
  have hLH_card : (L ∪ H).card = 2 ^ (m + m) - 2 := by
    rw [Finset.card_union_of_disjoint hdisj_LH, hsum_L, hH_card, ← Finset.mul_sum]
    omega
  obtain ⟨hset, hiff, hunion, hdisj⟩ :=
    filter_idempotents_eq_and_card_of_disjoint p_ α hp_prime hp_inj hα hk hLH_nontriv hLH_card
  have hH_eq' : H = idempotentFamily p_ α ((m + m) / 2) := by rwa [h2m_div]
  have hH_card' : H.card = Nat.choose (m + m) ((m + m) / 2) := by rwa [h2m_div]
  exact ⟨hiff, hset, hunion, hH_eq', hH_card', hdisj, hdisj_LH, hpw⟩

/-- Canonical instantiation of the even-`k` idempotent decomposition using
`canonicalHalfTransversal`, also expressing the middle piece directly as `idempotentFamily`. -/
theorem idempotent_decomp_even_canonical
    {k : ℕ} {p_ α : Fin k → ℕ} (hk : 2 ≤ k) (hk_even : Even k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i) :
    (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪
          ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α) ∪
            idempotentFamily p_ α (k / 2)))) ∧
      ({0, 1} ∪
        ((Finset.Icc 1 (k / 2 - 1)).biUnion (idempotentFamily p_ α) ∪
          idempotentFamily p_ α (k / 2))).card = 2 ^ k ∧
      halfIdempotentFamily p_ α (canonicalHalfTransversal (by omega : 1 ≤ k)) =
        idempotentFamily p_ α (k / 2) := by
  obtain ⟨hc, hcov, hnorep⟩ :=
    canonicalHalfTransversal_spec (p_ := p_) (α := α) hk hk_even hp_prime hp_inj hα
  have hdec := idempotent_decomp_even hk hk_even hp_prime hp_inj hα
    (canonicalHalfTransversal (by omega : 1 ≤ k)) hc hcov hnorep
  rcases hdec with ⟨hiff, _, hcard, hHeq, _, _, _, _⟩
  refine ⟨fun e ↦ ?_, ?_, hHeq⟩
  · simpa [hHeq] using hiff e
  · simpa [hHeq] using hcard

private lemma sum_Icc_choose_eq (k : ℕ) (hk : 2 ≤ k) :
    ∑ h ∈ Finset.Icc 1 (k - 1), Nat.choose k h = 2 ^ k - 2 := by
  have hsum := Nat.sum_range_choose k
  have hsplit_top : ∑ i ∈ Finset.range (k + 1), k.choose i =
      (∑ i ∈ Finset.range k, k.choose i) + k.choose k := Finset.sum_range_succ _ _
  have hsplit_bot := sum_range_eq_zero_add_sum_Icc (fun i ↦ k.choose i) (n := k) (by omega)
  rw [hsplit_top, Nat.choose_self, hsplit_bot, Nat.choose_zero_right] at hsum
  omega

/-- For every `k ≥ 2`, the `2 ^ k` idempotents of `ZMod (∏ i : Fin k, p_ i ^ α i)` are
partitioned into `{0, 1}` and the pairwise disjoint families `addOneIdempotentFamily p_ α h`
(`1 ≤ h ≤ k - 1`) consisting of elements `((r * m + 1 : ℕ) : ZMod n)` with `1 ≤ r, t ≤ p - 1`
and `p ∣ r * t + 1`. -/
theorem idempotent_decomp_addOne
    {k : ℕ} {p_ α : Fin k → ℕ} (hk : 2 ≤ k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i) :
    (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪ (Finset.Icc 1 (k - 1)).biUnion (addOneIdempotentFamily p_ α))) ∧
      ((↑({0, 1} ∪ (Finset.Icc 1 (k - 1)).biUnion (addOneIdempotentFamily p_ α)) :
          Set (ZMod (∏ i : Fin k, p_ i ^ α i))) = {e | IsIdempotentElem e}) ∧
      ({0, 1} ∪ (Finset.Icc 1 (k - 1)).biUnion (addOneIdempotentFamily p_ α)).card = 2 ^ k ∧
      ((Finset.Icc 1 (k - 1)).biUnion (addOneIdempotentFamily p_ α)).card = 2 ^ k - 2 ∧
      Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)))
        ((Finset.Icc 1 (k - 1)).biUnion (addOneIdempotentFamily p_ α)) ∧
      (Finset.Icc 1 (k - 1) : Set ℕ).PairwiseDisjoint (addOneIdempotentFamily p_ α) := by
  refine idempotent_decomp_biUnion p_ α hp_prime hp_inj hα hk (k - 1)
    (addOneIdempotentFamily p_ α) ?_ ?_ ?_
  · intro g hg h hh hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hg hh
    exact disjoint_addOneIdempotentFamily hp_prime hp_inj hα hg.1 hh.1 hne
  · intro h hh e he
    rw [Finset.mem_Icc] at hh
    exact isNontrivialIdempotent_of_mem_addOneIdempotentFamily hp_prime hp_inj hα hh.1 hh.2 he
  · calc
      ∑ h ∈ Finset.Icc 1 (k - 1), (addOneIdempotentFamily p_ α h).card
        = ∑ h ∈ Finset.Icc 1 (k - 1), Nat.choose k h := Finset.sum_congr rfl fun h hh ↦
          card_addOneIdempotentFamily hp_prime hp_inj hα (Finset.mem_Icc.mp hh).1
      _ = 2 ^ k - 2 := sum_Icc_choose_eq k hk

/-- For every `k ≥ 2`, the `2 ^ k` idempotents of `ZMod (∏ i : Fin k, p_ i ^ α i)` are
partitioned into `{0, 1}` and the pairwise disjoint families `subMulIdempotentFamily p_ α h`
(`1 ≤ h ≤ k - 1`) consisting of elements `(((p - r) * m : ℕ) : ZMod n)` with `1 ≤ r, t ≤ p - 1`
(repaired from `1 ≤ r, s ≤ p - 1`) and `p ∣ r * t + 1`. -/
theorem idempotent_decomp_subMul
    {k : ℕ} {p_ α : Fin k → ℕ} (hk : 2 ≤ k)
    (hp_prime : ∀ i, (p_ i).Prime) (hp_inj : Function.Injective p_) (hα : ∀ i, 1 ≤ α i) :
    (∀ e : ZMod (∏ i : Fin k, p_ i ^ α i),
      IsIdempotentElem e ↔
        e ∈ ({0, 1} ∪ (Finset.Icc 1 (k - 1)).biUnion (subMulIdempotentFamily p_ α))) ∧
      ((↑({0, 1} ∪ (Finset.Icc 1 (k - 1)).biUnion (subMulIdempotentFamily p_ α)) :
          Set (ZMod (∏ i : Fin k, p_ i ^ α i))) = {e | IsIdempotentElem e}) ∧
      ({0, 1} ∪ (Finset.Icc 1 (k - 1)).biUnion (subMulIdempotentFamily p_ α)).card = 2 ^ k ∧
      ((Finset.Icc 1 (k - 1)).biUnion (subMulIdempotentFamily p_ α)).card = 2 ^ k - 2 ∧
      Disjoint ({0, 1} : Finset (ZMod (∏ i : Fin k, p_ i ^ α i)))
        ((Finset.Icc 1 (k - 1)).biUnion (subMulIdempotentFamily p_ α)) ∧
      (Finset.Icc 1 (k - 1) : Set ℕ).PairwiseDisjoint (subMulIdempotentFamily p_ α) := by
  refine idempotent_decomp_biUnion p_ α hp_prime hp_inj hα hk (k - 1)
    (subMulIdempotentFamily p_ α) ?_ ?_ ?_
  · intro g hg h hh hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hg hh
    exact disjoint_subMulIdempotentFamily hp_prime hp_inj hα hg.1 hh.1 hne
  · intro h hh e he
    rw [Finset.mem_Icc] at hh
    exact isNontrivialIdempotent_of_mem_subMulIdempotentFamily hp_prime hp_inj hα hh.1 hh.2 he
  · calc
      ∑ h ∈ Finset.Icc 1 (k - 1), (subMulIdempotentFamily p_ α h).card
        = ∑ h ∈ Finset.Icc 1 (k - 1), Nat.choose k h := Finset.sum_congr rfl fun h hh ↦
          card_subMulIdempotentFamily hp_prime hp_inj hα (Finset.mem_Icc.mp hh).1
      _ = 2 ^ k - 2 := sum_Icc_choose_eq k hk

/-- Counterexample in `ZMod 10` (`k = 2`, `p_ = ![2, 5]`, `α = ![1, 1]`, `n = 10 ≥ 6`): all
standing and factorization hypotheses hold and `ZMod 10` has nontrivial idempotents `5` and `6`, yet
no representation `1 ≤ h ≤ k - 1`, `n = p * m`, `m = p * s + t` with `1 ≤ t ≤ p - 1` satisfies the
literal inequality `1 ≤ s ∧ s ≤ p - 1`. -/
theorem counterexample_proposition_5_3 :
    2 ≤ (2 : ℕ) ∧ (∀ i : Fin 2, (![2, 5] i).Prime) ∧
    Function.Injective (![2, 5] : Fin 2 → ℕ) ∧ (∀ i : Fin 2, 1 ≤ ![1, 1] i) ∧
    (∏ i : Fin 2, ![2, 5] i ^ ![1, 1] i) = 10 ∧ 6 ≤ 10 ∧
    IsNontrivialIdempotent ((5 : ℕ) : ZMod 10) ∧
    IsNontrivialIdempotent ((6 : ℕ) : ZMod 10) ∧
    (Finset.univ.filter (fun e : ZMod 10 ↦ IsIdempotentElem e)).card = 4 ∧
    ¬ ∃ (h : ℕ) (S : Finset (Fin 2)) (s t r : ℕ),
      1 ≤ h ∧ h ≤ 2 - 1 ∧ S.card = h ∧
      splitComp ![2, 5] ![1, 1] S = splitProd ![2, 5] ![1, 1] S * s + t ∧
      1 ≤ t ∧ t ≤ splitProd ![2, 5] ![1, 1] S - 1 ∧
      1 ≤ r ∧ r ≤ splitProd ![2, 5] ![1, 1] S - 1 ∧
      1 ≤ s ∧ s ≤ splitProd ![2, 5] ![1, 1] S - 1 ∧
      splitProd ![2, 5] ![1, 1] S ∣ r * t + 1 := by
  refine ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num,
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> norm_num,
    by rw [Fin.prod_univ_two]; norm_num, by norm_num,
    by decide, by decide, by decide, ?_⟩
  rintro ⟨h, S, s, t, r, hh1, hh2, hS_card, hst, ht1, htp, _, _, hs1, hsp, _⟩
  have hh_eq : h = 1 := by omega
  subst hh_eq
  rcases Finset.card_eq_one.mp hS_card with ⟨i, rfl⟩
  rcases (by omega : i.val = 0 ∨ i.val = 1) with hi | hi
  · have hi0 : i = 0 := Fin.ext hi
    subst hi0
    have hP : splitProd ![2, 5] ![1, 1] ({0} : Finset (Fin 2)) = 2 := by
      rw [splitProd_def]; decide
    have hM : splitComp ![2, 5] ![1, 1] ({0} : Finset (Fin 2)) = 5 := by
      rw [splitComp_def]; decide
    rw [hP, hM] at hst
    rw [hP] at htp hsp
    omega
  · have hi1 : i = 1 := Fin.ext hi
    subst hi1
    have hP : splitProd ![2, 5] ![1, 1] ({1} : Finset (Fin 2)) = 5 := by
      rw [splitProd_def]; decide
    have hM : splitComp ![2, 5] ![1, 1] ({1} : Finset (Fin 2)) = 2 := by
      rw [splitComp_def]; decide
    rw [hP, hM] at hst
    omega

/-- Every nontrivial idempotent `e` of `ZMod n` (for arbitrary `n : ℕ`) admits both an
`((r * m + 1 : ℕ) : ZMod n)` representation and an `(((p - r) * m : ℕ) : ZMod n)` representation
with positive coprime factors `n = p * m`, `1 ≤ r ≤ p - 1`, `p.Coprime r`, and `p ∣ r * m + 1`.
-/
theorem exists_idempotent_repr_of_isNontrivialIdempotent {n : ℕ} {e : ZMod n}
    (he : IsNontrivialIdempotent e) :
    (∃ p m r : ℕ, 0 < p ∧ 0 < m ∧ n = p * m ∧ p.Coprime m ∧
      1 ≤ r ∧ r ≤ p - 1 ∧ p.Coprime r ∧ p ∣ r * m + 1 ∧
      e = ((r * m + 1 : ℕ) : ZMod n)) ∧
    (∃ p m r : ℕ, 0 < p ∧ 0 < m ∧ n = p * m ∧ p.Coprime m ∧
      1 ≤ r ∧ r ≤ p - 1 ∧ p.Coprime r ∧ p ∣ r * m + 1 ∧
      e = (((p - r) * m : ℕ) : ZMod n)) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have he' := isNontrivialIdempotent_iff.mp he
    have hmul : e * (e - 1) = 0 := by rw [mul_sub, mul_one, he'.1, sub_self]
    rcases mul_eq_zero.mp hmul with h0 | h1
    · exact he'.2.1 h0
    · exact he'.2.2 (sub_eq_zero.mp h1)
  have hn1 : n ≠ 1 := by
    rintro rfl
    exact (isNontrivialIdempotent_iff.mp he).2.2 (Subsingleton.elim e 1)
  have hk2 : 2 ≤ n.primeFactors.card := by
    by_contra hk_lt
    rcases Nat.lt_succ_iff_lt_or_eq.mp (by omega : n.primeFactors.card < 2) with h0 | h1
    · have hcard0 : n.primeFactors.card = 0 := by omega
      have hpf0 : n.primeFactors = ∅ := Finset.card_eq_zero.mp hcard0
      have hn_eq : n = 1 := by
        rw [Nat.prod_primeFactors_pow_factorization hn0, hpf0, Finset.prod_empty]
      exact hn1 hn_eq
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      have hq_mem : q ∈ n.primeFactors := by rw [hq]; exact Finset.mem_singleton_self q
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
      have hq_exp : n.factorization q ≠ 0 :=
        Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hq_mem)
      have hn_eq : n = q ^ n.factorization q := by
        have hprod := Nat.prod_primeFactors_pow_factorization hn0
        rw [hq, Finset.prod_singleton] at hprod
        exact hprod
      have hpp : IsPrimePow n := by
        have hpow : IsPrimePow (q ^ n.factorization q) := hq_prime.isPrimePow.pow hq_exp
        exact hn_eq.symm ▸ hpow
      have he' := isNontrivialIdempotent_iff.mp he
      rcases (isIdempotentElem_isPrimePow_iff hpp e).mp he'.1 with rfl | rfl
      · exact he'.2.1 rfl
      · exact he'.2.2 rfl
  let k := n.primeFactors.card
  let pfEquiv : Fin k ≃ n.primeFactors := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let p_ : Fin k → ℕ := fun i ↦ (pfEquiv i).1
  let α : Fin k → ℕ := fun i ↦ n.factorization (p_ i)
  have hp_prime : ∀ i, (p_ i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (pfEquiv i).2
  have hp_inj : Function.Injective p_ := fun a b hab ↦ pfEquiv.injective (Subtype.ext hab)
  have hα : ∀ i, 1 ≤ α i := fun i ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ (pfEquiv i).2))
  have hn_eq : n = ∏ i : Fin k, p_ i ^ α i := by
    rw [Nat.prod_primeFactors_pow_factorization hn0]
    exact ((Fintype.prod_equiv pfEquiv (fun i ↦ p_ i ^ α i)
      (fun q : n.primeFactors ↦ (q : ℕ) ^ n.factorization q) (fun _ ↦ rfl)).trans
      (Finset.prod_coe_sort n.primeFactors (fun q ↦ q ^ n.factorization q))).symm
  let castEquiv : ZMod n ≃+* ZMod (∏ i : Fin k, p_ i ^ α i) := ZMod.ringEquivCongr hn_eq
  have he_cast_idem : IsIdempotentElem (castEquiv e) :=
    (isNontrivialIdempotent_iff.mp he).1.map _
  have hdec1 := idempotent_decomp_addOne hk2 hp_prime hp_inj hα
  have hdec2 := idempotent_decomp_subMul hk2 hp_prime hp_inj hα
  have hmem1 := (hdec1.1 (castEquiv e)).mp he_cast_idem
  have hmem2 := (hdec2.1 (castEquiv e)).mp he_cast_idem
  have hcast_ne0 : castEquiv e ≠ 0 := fun h0 ↦
    (isNontrivialIdempotent_iff.mp he).2.1 (castEquiv.injective (by simpa using h0))
  have hcast_ne1 : castEquiv e ≠ 1 := fun h1 ↦
    (isNontrivialIdempotent_iff.mp he).2.2 (castEquiv.injective (by simpa using h1))
  have hB1 : castEquiv e ∈ (Finset.Icc 1 (k - 1)).biUnion (addOneIdempotentFamily p_ α) := by
    rcases Finset.mem_union.mp hmem1 with h01 | hB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h01
      rcases h01 with h0 | h1
      · exact (hcast_ne0 h0).elim
      · exact (hcast_ne1 h1).elim
    · exact hB
  have hB2 : castEquiv e ∈ (Finset.Icc 1 (k - 1)).biUnion (subMulIdempotentFamily p_ α) := by
    rcases Finset.mem_union.mp hmem2 with h01 | hB
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h01
      rcases h01 with h0 | h1
      · exact (hcast_ne0 h0).elim
      · exact (hcast_ne1 h1).elim
    · exact hB
  obtain ⟨h1, hh1, he1⟩ := Finset.mem_biUnion.mp hB1
  rw [mem_addOneIdempotentFamily_iff] at he1
  obtain ⟨S1, hS1_card, hS1_eq⟩ := he1
  obtain ⟨h2, hh2, he2⟩ := Finset.mem_biUnion.mp hB2
  rw [mem_subMulIdempotentFamily_iff] at he2
  obtain ⟨S2, hS2_card, hS2_eq⟩ := he2
  rw [Finset.mem_Icc] at hh1 hh2
  constructor
  · have hS1_ne : S1.Nonempty := Finset.card_pos.mp (by omega)
    have hS1c_ne : S1ᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    let p := splitProd p_ α S1
    let m := splitComp p_ α S1
    let r := idempotentCoeff p m
    have hp2 : 2 ≤ p := two_le_splitProd p_ α hp_prime hα hS1_ne
    have hm2 : 2 ≤ m := two_le_splitComp p_ α hp_prime hα hS1c_ne
    have hcop : p.Coprime m := coprime_splitProd_splitComp p_ α hp_prime hp_inj S1
    refine ⟨p, m, r, by omega, by omega, hn_eq.trans (splitProd_mul_splitComp p_ α S1).symm,
      hcop, one_le_idempotentCoeff hp2 hcop, idempotentCoeff_le hp2,
      coprime_idempotentCoeff hp2 hcop, dvd_idempotentCoeff_mul_add_one hp2 hcop, ?_⟩
    apply castEquiv.injective
    rw [hS1_eq, splitIdemAddOne_def, map_natCast]
  · have hS2_ne : S2.Nonempty := Finset.card_pos.mp (by omega)
    have hS2c_ne : S2ᶜ.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl, Fintype.card_fin]; omega)
    let p := splitProd p_ α S2
    let m := splitComp p_ α S2
    let r := idempotentCoeff p m
    have hp2 : 2 ≤ p := two_le_splitProd p_ α hp_prime hα hS2_ne
    have hm2 : 2 ≤ m := two_le_splitComp p_ α hp_prime hα hS2c_ne
    have hcop : p.Coprime m := coprime_splitProd_splitComp p_ α hp_prime hp_inj S2
    refine ⟨p, m, r, by omega, by omega, hn_eq.trans (splitProd_mul_splitComp p_ α S2).symm,
      hcop, one_le_idempotentCoeff hp2 hcop, idempotentCoeff_le hp2,
      coprime_idempotentCoeff hp2 hcop, dvd_idempotentCoeff_mul_add_one hp2 hcop, ?_⟩
    apply castEquiv.injective
    rw [hS2_eq, splitIdemMul_def, map_natCast]

end Papers.arxiv_2410_14576
