module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Stump, "Chow and augmented Chow polynomials as evaluations of Poincaré-extended
ab-indices", arXiv:2406.18932 (2025-10-20 revision), https://arxiv.org/abs/2406.18932. Original
paper copyright (c) 2024-2025 Christian Stump, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2406_18932.BraidPartitionLabeling
public import Papers.arxiv_2406_18932.EvaluationAndGamma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Closed Formulas for Chow and Augmented Chow Polynomials of the Braid Arrangement

This module proves Theorem 3.1 (`\label{thm:typeA}`) and verifies Example 3.2 of
`arXiv:2406.18932` under standard Lean axioms, expressing the Chow and augmented Chow polynomials
of the braid arrangement $\mathcal{B}_n$ (and its partition lattice $\Pi_n$) as weighted sums over
bounded inversion tuples $a = (a_1, \dots, a_n) \in \prod_{i=1}^n \{1, \dots, n+1-i\}$ with
isolated descent sets.

## Main declarations

- `Papers.«arxiv-2406.18932».BraidInvTuple.desSet`, `BraidInvTuple.des`,
  `BraidInvTuple.mem_desSet_iff`, `BraidInvTuple.succ_mem_desSet_iff`,
  `BraidInvTuple.one_notMem_desSet_iff`, `MaxChain.desSet_braidMaxOfMinLabel_eq_invSeq`,
  `MaxChain.des_braidMaxOfMinLabel_eq_invSeq`: 1-based descent set and count on
  `BraidInvTuple n` and exact descent bridge to `MaxChain (BraidPartitionLattice n)`.
- `Papers.«arxiv-2406.18932».augChowPoly_braidPartitionLattice_eq`,
  `Papers.«arxiv-2406.18932».chowPoly_braidPartitionLattice_eq`,
  `Papers.«arxiv-2406.18932».augChowPoly_braidMatroid_eq_formula`,
  `Papers.«arxiv-2406.18932».chowPoly_braidMatroid_eq_formula`: **Theorem 3.1** closed formulas
  for `BraidPartitionLattice n` and `(braidMatroid n).Flat`, for all `n : ℕ` (including `n = 0`).
- `Papers.«arxiv-2406.18932».filter_isIsolatedDes_notMem_one_braidInvTuple_two`,
  `Papers.«arxiv-2406.18932».filter_isIsolatedDes_braidInvTuple_two`,
  `Papers.«arxiv-2406.18932».filter_isIsolatedDes_notMem_one_braidInvTuple_three`,
  `Papers.«arxiv-2406.18932».filter_isIsolatedDes_braidInvTuple_three`,
  `Papers.«arxiv-2406.18932».chowPoly_braidPartitionLattice_two`,
  `Papers.«arxiv-2406.18932».chowPoly_braidMatroid_two`,
  `Papers.«arxiv-2406.18932».augChowPoly_braidPartitionLattice_two`,
  `Papers.«arxiv-2406.18932».augChowPoly_braidMatroid_two`,
  `Papers.«arxiv-2406.18932».chowPoly_braidPartitionLattice_three`,
  `Papers.«arxiv-2406.18932».chowPoly_braidMatroid_three`,
  `Papers.«arxiv-2406.18932».augChowPoly_braidPartitionLattice_three`,
  `Papers.«arxiv-2406.18932».augChowPoly_braidMatroid_three`: **Example 3.2** tuple
  enumerations and explicit polynomial values for `n = 2` and `n = 3`.

## Source correspondence

In `24-06_Stu.tex` (`\label{sec:typeA}`):

- Theorem 3.1 (`\label{thm:typeA}`, lines 569--583, proof lines 682--686):
  `augChowPoly_braidPartitionLattice_eq`, `chowPoly_braidPartitionLattice_eq`,
  `augChowPoly_braidMatroid_eq_formula`, `chowPoly_braidMatroid_eq_formula`.
- Example 3.2 (lines 585--610): `filter_isIsolatedDes_*_braidInvTuple_*`,
  `chowPoly_braidMatroid_two`, `augChowPoly_braidMatroid_two`,
  `chowPoly_braidMatroid_three`, `augChowPoly_braidMatroid_three`.

-/

public section

open Finset Polynomial

namespace Papers.arxiv_2406_18932

/-! ### 1. Descent Sets of Bounded Inversion Tuples and Chain Bridge -/

section InvTupleDescents

/-- The 1-based descent set $\mathrm{Des}(a) = \{i \in \{1, \dots, n - 1\} \mid a_i > a_{i+1}\}$
of a bounded inversion tuple `a : BraidInvTuple n`. -/
def BraidInvTuple.desSet {n : ℕ} (a : BraidInvTuple n) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin (n - 1) ↦
    a.1 ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
      a.1 ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩).image (·.1 + 1)

/-- Unfolding equation for `BraidInvTuple.desSet`. -/
theorem BraidInvTuple.desSet_def {n : ℕ} (a : BraidInvTuple n) :
    a.desSet =
      (Finset.univ.filter fun i : Fin (n - 1) ↦
        a.1 ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ <
          a.1 ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩).image (·.1 + 1) := by
  rw [BraidInvTuple.desSet]

/-- Number of descents $\mathrm{des}(a) = |\mathrm{Des}(a)|$ of a bounded inversion tuple
`a : BraidInvTuple n`. -/
def BraidInvTuple.des {n : ℕ} (a : BraidInvTuple n) : ℕ :=
  a.desSet.card

/-- Unfolding equation for `BraidInvTuple.des`. -/
theorem BraidInvTuple.des_def {n : ℕ} (a : BraidInvTuple n) :
    a.des = a.desSet.card := by
  rw [BraidInvTuple.des]

/-- Membership characterization for `BraidInvTuple.desSet`. -/
theorem BraidInvTuple.mem_desSet_iff {n : ℕ} (a : BraidInvTuple n) {k : ℕ} :
    k ∈ a.desSet ↔
      1 ≤ k ∧ ∃ hk : k < n,
        a.1 ⟨k, hk⟩ < a.1 ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hk⟩ := by
  rw [BraidInvTuple.desSet_def, Finset.mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨_, hlt⟩ := Finset.mem_filter.mp hi
    have h2 : (⟨i.1 + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i.1 + 1) 1)
        (Nat.add_lt_of_lt_sub i.2)⟩ : Fin n) = ⟨i.1, i.2.trans_le (Nat.sub_le _ 1)⟩ :=
      Fin.ext (Nat.add_sub_cancel i.1 1)
    exact ⟨Nat.succ_pos i.1, Nat.add_lt_of_lt_sub i.2, lt_of_lt_of_eq hlt (congrArg a.1 h2.symm)⟩
  · rintro ⟨hk1, hk, hlt⟩
    have hi : k - 1 < n - 1 := Nat.sub_lt_sub_right hk1 hk
    have h1 : (⟨(k - 1) + 1, Nat.add_lt_of_lt_sub hi⟩ : Fin n) = ⟨k, hk⟩ :=
      Fin.ext (Nat.sub_add_cancel hk1)
    refine ⟨⟨k - 1, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Nat.sub_add_cancel hk1⟩
    exact lt_of_eq_of_lt (congrArg a.1 h1) hlt

/-- Adjacent-index characterization of `i + 1 ∈ a.desSet` for `a : BraidInvTuple n`. -/
@[simp]
theorem BraidInvTuple.succ_mem_desSet_iff {n : ℕ} (a : BraidInvTuple n) {i : ℕ}
    (hi : i + 1 < n) :
    i + 1 ∈ a.desSet ↔ a.1 ⟨i + 1, hi⟩ < a.1 ⟨i, Nat.lt_of_succ_lt hi⟩ := by
  rw [BraidInvTuple.mem_desSet_iff]
  refine ⟨fun ⟨_, hk, hlt⟩ ↦ ?_, fun hlt ↦ ⟨Nat.succ_pos i, hi, ?_⟩⟩
  · have hidx : (⟨i + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i + 1) 1) hk⟩ : Fin n) =
        ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext (Nat.add_sub_cancel i 1)
    exact hidx ▸ hlt
  · have hidx : (⟨i + 1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le (i + 1) 1) hi⟩ : Fin n) =
        ⟨i, Nat.lt_of_succ_lt hi⟩ := Fin.ext (Nat.add_sub_cancel i 1)
    exact hidx ▸ hlt

/-- Every element of `a.desSet` is strictly less than `n`. -/
theorem BraidInvTuple.mem_desSet_lt {n : ℕ} {a : BraidInvTuple n} {k : ℕ}
    (hk : k ∈ a.desSet) : k < n :=
  (BraidInvTuple.mem_desSet_iff a).mp hk |>.2.1

/-- Every element of `a.desSet` lies in `{1, ..., n - 1}`. -/
theorem BraidInvTuple.mem_desSet_le {n : ℕ} {a : BraidInvTuple n} {k : ℕ}
    (hk : k ∈ a.desSet) : 1 ≤ k ∧ k ≤ n - 1 := by
  obtain ⟨hk1, hk2, _⟩ := (BraidInvTuple.mem_desSet_iff a).mp hk
  exact ⟨hk1, Nat.le_sub_one_of_lt hk2⟩

/-- Characterization of `1 ∉ a.desSet` for `a : BraidInvTuple n`. -/
theorem BraidInvTuple.one_notMem_desSet_iff {n : ℕ} (a : BraidInvTuple n) :
    1 ∉ a.desSet ↔ ∀ h : 1 < n, a.1 ⟨0, Nat.zero_lt_one.trans h⟩ ≤ a.1 ⟨1, h⟩ := by
  rw [BraidInvTuple.mem_desSet_iff]
  push Not
  exact ⟨fun h h1n ↦ h le_rfl h1n, fun h _ h1n ↦ h h1n⟩

/-- For `n = 0`, every `a : BraidInvTuple 0` has empty descent set. -/
@[simp]
theorem BraidInvTuple.desSet_zero (a : BraidInvTuple 0) : a.desSet = ∅ :=
  Finset.eq_empty_iff_forall_notMem.mpr fun _ hk ↦
    Nat.not_lt_zero _ (BraidInvTuple.mem_desSet_lt hk)

/-- For `n = 0`, every `a : BraidInvTuple 0` has `0` descents. -/
@[simp]
theorem BraidInvTuple.des_zero (a : BraidInvTuple 0) : a.des = 0 := by
  rw [BraidInvTuple.des_def, BraidInvTuple.desSet_zero, Finset.card_empty]

/-- For a maximal chain `F` in `BraidPartitionLattice n`, the descent set of `F` under
`braidMaxOfMinLabel n` equals the descent set of the inversion sequence `invSeq F.braidPerm`. -/
@[simp]
theorem MaxChain.desSet_braidMaxOfMinLabel_eq_invSeq {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) :
    F.desSet (braidMaxOfMinLabel n) = (invSeq F.braidPerm).desSet := by
  ext k
  rw [MaxChain.mem_desSet_braidMaxOfMinLabel_iff_invSeq, BraidInvTuple.mem_desSet_iff]

/-- For a maximal chain `F` in `BraidPartitionLattice n`, the descent count of `F` under
`braidMaxOfMinLabel n` equals `(invSeq F.braidPerm).des`. -/
@[simp]
theorem MaxChain.des_braidMaxOfMinLabel_eq_invSeq {n : ℕ}
    (F : MaxChain (BraidPartitionLattice n)) :
    F.des (braidMaxOfMinLabel n) = (invSeq F.braidPerm).des := by
  rw [MaxChain.des_def, BraidInvTuple.des_def, MaxChain.desSet_braidMaxOfMinLabel_eq_invSeq]

/-- Scoped decidability instance for `IsIsolatedDes`. -/
scoped instance instDecidableIsIsolatedDes (S : Finset ℕ) : Decidable (IsIsolatedDes S) :=
  decidable_of_iff (∀ i ∈ S, i + 1 ∉ S) isIsolatedDes_def.symm

end InvTupleDescents

/-! ### 2. Closed Formulas for the Braid Arrangement -/

section TypeAChowFormulas

private lemma card_filter_invSeq_eq {n : ℕ} [Fintype (MaxChain (BraidPartitionLattice n))]
    (a : BraidInvTuple n) :
    #(Finset.univ.filter fun F : MaxChain (BraidPartitionLattice n) ↦
      invSeq F.braidPerm = a) = ∏ i : Fin n, a.1 i := by
  have hfilter :
      (Finset.univ.filter fun F : MaxChain (BraidPartitionLattice n) ↦
        invSeq F.braidPerm = a) =
      Finset.univ.filter fun F : MaxChain (BraidPartitionLattice n) ↦
        F.braidPerm = (invSeqEquiv n).symm a := by
    ext F
    simp only [mem_filter, mem_univ, true_and]
    rw [← invSeqEquiv_apply]
    exact (invSeqEquiv n).eq_symm_apply.symm
  rw [hfilter, card_maxChain_braidPerm_eq, invSeq_invSeqEquiv_symm]

private lemma sum_maxChain_invSeq_eq (n : ℕ) (P : Finset ℕ → Prop)
    [Fintype (MaxChain (BraidPartitionLattice n))]
    [DecidablePred fun F : MaxChain (BraidPartitionLattice n) ↦
      P (F.desSet (braidMaxOfMinLabel n))]
    [DecidablePred fun a : BraidInvTuple n ↦ P a.desSet]
    (w : ℕ → ℤ[X]) :
    (∑ F : MaxChain (BraidPartitionLattice n) with P (F.desSet (braidMaxOfMinLabel n)),
      w (F.des (braidMaxOfMinLabel n))) =
    ∑ a : BraidInvTuple n with P a.desSet,
      ((∏ i : Fin n, a.1 i : ℕ) : ℤ[X]) * w a.des := by
  let s : Finset (MaxChain (BraidPartitionLattice n)) :=
    Finset.univ.filter fun F ↦ P (F.desSet (braidMaxOfMinLabel n))
  let t : Finset (BraidInvTuple n) := Finset.univ.filter fun a ↦ P a.desSet
  have hmaps : Set.MapsTo (fun F : MaxChain (BraidPartitionLattice n) ↦ invSeq F.braidPerm)
      ↑s ↑t := fun F hF ↦ by
    simp only [s, t, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hF ⊢
    rwa [← MaxChain.desSet_braidMaxOfMinLabel_eq_invSeq]
  rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := t)
    (g := fun F ↦ invSeq F.braidPerm) hmaps]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have haP : P a.desSet := (Finset.mem_filter.mp ha).2
  have hconst :
      (∑ F ∈ s with invSeq F.braidPerm = a, w (F.des (braidMaxOfMinLabel n))) =
      ∑ F ∈ s with invSeq F.braidPerm = a, w a.des := by
    refine Finset.sum_congr rfl fun F hF ↦ ?_
    have hFa : invSeq F.braidPerm = a := (Finset.mem_filter.mp hF).2
    rw [MaxChain.des_braidMaxOfMinLabel_eq_invSeq, hFa]
  have hfilt : (s.filter fun F ↦ invSeq F.braidPerm = a) =
      Finset.univ.filter fun F : MaxChain (BraidPartitionLattice n) ↦ invSeq F.braidPerm = a := by
    ext F
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    rwa [MaxChain.desSet_braidMaxOfMinLabel_eq_invSeq, h]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, hfilt, card_filter_invSeq_eq]

/-- Closed formula for the augmented Chow polynomial of `BraidPartitionLattice n` summed over
bounded inversion tuples with isolated descent sets. -/
theorem augChowPoly_braidPartitionLattice_eq (n : ℕ) :
    augChowPoly (BraidPartitionLattice n) =
      ∑ a : BraidInvTuple n with IsIsolatedDes a.desSet,
        ((∏ i : Fin n, a.1 i : ℕ) : ℤ[X]) * X ^ a.des * (1 + X) ^ (n - 2 * a.des) := by
  let _ : Fintype (MaxChain (BraidPartitionLattice n)) := Fintype.ofFinite _
  let _ : DecidablePred (fun F : MaxChain (BraidPartitionLattice n) ↦
      IsIsolatedDes (F.desSet (braidMaxOfMinLabel n))) := Classical.decPred _
  rw [augChowPoly_eq_sum_gamma (braidMaxOfMinLabel_isRLabeling n),
    totalRank_braidPartitionLattice n]
  convert sum_maxChain_invSeq_eq n IsIsolatedDes
    (fun d ↦ (X : ℤ[X]) ^ d * (1 + X) ^ (n - 2 * d)) using 2 with a
  rw [mul_assoc]

/-- Closed formula for the Chow polynomial of `BraidPartitionLattice n` summed over bounded
inversion tuples with isolated descent sets not containing `1`. -/
theorem chowPoly_braidPartitionLattice_eq (n : ℕ) :
    chowPoly (BraidPartitionLattice n) =
      ∑ a : BraidInvTuple n with IsIsolatedDes a.desSet ∧ 1 ∉ a.desSet,
        ((∏ i : Fin n, a.1 i : ℕ) : ℤ[X]) * X ^ a.des * (1 + X) ^ (n - 1 - 2 * a.des) := by
  let _ : Fintype (MaxChain (BraidPartitionLattice n)) := Fintype.ofFinite _
  let _ : DecidablePred (fun F : MaxChain (BraidPartitionLattice n) ↦
      IsIsolatedDes (F.desSet (braidMaxOfMinLabel n)) ∧
        1 ∉ F.desSet (braidMaxOfMinLabel n)) := Classical.decPred _
  rw [chowPoly_eq_sum_gamma (braidMaxOfMinLabel_isRLabeling n),
    totalRank_braidPartitionLattice n]
  convert sum_maxChain_invSeq_eq n (fun S ↦ IsIsolatedDes S ∧ 1 ∉ S)
    (fun d ↦ (X : ℤ[X]) ^ d * (1 + X) ^ (n - 1 - 2 * d)) using 2 with a
  rw [mul_assoc]

/-- Closed formula for the augmented Chow polynomial of the braid arrangement matroid
`(braidMatroid n).Flat`. -/
theorem augChowPoly_braidMatroid_eq_formula (n : ℕ) :
    augChowPoly (braidMatroid n).Flat =
      ∑ a : BraidInvTuple n with IsIsolatedDes a.desSet,
        ((∏ i : Fin n, a.1 i : ℕ) : ℤ[X]) * X ^ a.des * (1 + X) ^ (n - 2 * a.des) := by
  rw [← augChowPoly_braidMatroid_eq n, augChowPoly_braidPartitionLattice_eq n]

/-- Closed formula for the Chow polynomial of the braid arrangement matroid
`(braidMatroid n).Flat`. -/
theorem chowPoly_braidMatroid_eq_formula (n : ℕ) :
    chowPoly (braidMatroid n).Flat =
      ∑ a : BraidInvTuple n with IsIsolatedDes a.desSet ∧ 1 ∉ a.desSet,
        ((∏ i : Fin n, a.1 i : ℕ) : ℤ[X]) * X ^ a.des * (1 + X) ^ (n - 1 - 2 * a.des) := by
  rw [← chowPoly_braidMatroid_eq n, chowPoly_braidPartitionLattice_eq n]

/-- For `n = 0`, `augChowPoly (BraidPartitionLattice 0) = 1`. -/
theorem augChowPoly_braidPartitionLattice_zero : augChowPoly (BraidPartitionLattice 0) = 1 :=
  augChowPoly_of_totalRank_zero (totalRank_braidPartitionLattice 0)

/-- For `n = 0`, `chowPoly (BraidPartitionLattice 0) = 1`. -/
theorem chowPoly_braidPartitionLattice_zero : chowPoly (BraidPartitionLattice 0) = 1 :=
  chowPoly_of_totalRank_zero (totalRank_braidPartitionLattice 0)

/-- For `n = 0`, `augChowPoly (braidMatroid 0).Flat = 1`. -/
theorem augChowPoly_braidMatroid_zero : augChowPoly (braidMatroid 0).Flat = 1 := by
  rw [← augChowPoly_braidMatroid_eq 0, augChowPoly_braidPartitionLattice_zero]

/-- For `n = 0`, `chowPoly (braidMatroid 0).Flat = 1`. -/
theorem chowPoly_braidMatroid_zero : chowPoly (braidMatroid 0).Flat = 1 := by
  rw [← chowPoly_braidMatroid_eq 0, chowPoly_braidPartitionLattice_zero]

end TypeAChowFormulas

/-! ### 3. Explicit Tuple Enumerations and Polynomial Evaluations for $n = 2$ and $n = 3$ -/

section SmallExamples

/-- Constructor helper packaging a pair `(a, b)` as an element of `BraidInvTuple 2`. -/
@[expose] def mkBraidInvTuple2 (a b : ℕ)
    (h : ∀ i : Fin 2, (![a, b] : Fin 2 → ℕ) i ∈ Icc 1 (2 - i.1)) :
    BraidInvTuple 2 :=
  ⟨![a, b], h⟩

private lemma mkBraidInvTuple2_apply (a b : ℕ) (h) (i : Fin 2) :
    (mkBraidInvTuple2 a b h).1 i = ![a, b] i := rfl

private lemma mkBraidInvTuple2_eq_iff {a₁ b₁ a₂ b₂ : ℕ} (h₁ h₂) :
    mkBraidInvTuple2 a₁ b₁ h₁ = mkBraidInvTuple2 a₂ b₂ h₂ ↔ a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨fun heq ↦ ⟨congrArg (fun t : BraidInvTuple 2 ↦ t.1 0) heq,
    congrArg (fun t : BraidInvTuple 2 ↦ t.1 1) heq⟩,
   fun ⟨ha, hb⟩ ↦ by subst ha hb; rfl⟩

private lemma prod_mkBraidInvTuple2 (a b : ℕ) (h) :
    (∏ i : Fin 2, (mkBraidInvTuple2 a b h).1 i) = a * b := by
  rw [Fin.prod_univ_two]; rfl

private lemma braidInvTuple2_eq_cases (a : BraidInvTuple 2) :
    a = mkBraidInvTuple2 1 1 (by decide) ∨ a = mkBraidInvTuple2 2 1 (by decide) := by
  have h0 := mem_Icc.mp (a.2 0)
  have h1 := mem_Icc.mp (a.2 1)
  change 1 ≤ a.1 0 ∧ a.1 0 ≤ 2 - 0 at h0
  change 1 ≤ a.1 1 ∧ a.1 1 ≤ 2 - 1 at h1
  have ha1 : a.1 1 = 1 := by omega
  have ha0 : a.1 0 = 1 ∨ a.1 0 = 2 := by omega
  rcases ha0 with h0_eq | h0_eq
  · left; ext i; fin_cases i <;> simp [mkBraidInvTuple2_apply, h0_eq, ha1]
  · right; ext i; fin_cases i <;> simp [mkBraidInvTuple2_apply, h0_eq, ha1]

private lemma braidInvTuple2_isIsolatedDes (a : BraidInvTuple 2) : IsIsolatedDes a.desSet := by
  rw [isIsolatedDes_def]
  intro i hi hsucc
  have hle1 := BraidInvTuple.mem_desSet_le hi
  have hlt2 := BraidInvTuple.mem_desSet_lt hsucc
  omega

private lemma isIsolatedDes_empty : IsIsolatedDes ∅ := by
  rw [isIsolatedDes_def]; simp

private lemma mem_desSet_braidInvTuple2_iff (a : BraidInvTuple 2) {k : ℕ} :
    k ∈ a.desSet ↔ k = 1 ∧ a.1 1 < a.1 0 := by
  constructor
  · intro hk
    obtain ⟨hk1, hk2⟩ := BraidInvTuple.mem_desSet_le hk
    have hk_eq : k = 1 := by omega
    subst hk_eq
    exact ⟨rfl, (BraidInvTuple.succ_mem_desSet_iff a (i := 0) (by omega)).mp hk⟩
  · rintro ⟨rfl, hlt⟩
    exact (BraidInvTuple.succ_mem_desSet_iff a (i := 0) (by omega)).mpr hlt

private lemma desSet_t11 (h) : (mkBraidInvTuple2 1 1 h).desSet = ∅ := by
  ext k; rw [mem_desSet_braidInvTuple2_iff]; simp [mkBraidInvTuple2_apply]

private lemma desSet_t21 (h) : (mkBraidInvTuple2 2 1 h).desSet = {1} := by
  ext k; rw [mem_desSet_braidInvTuple2_iff]; simp [mkBraidInvTuple2_apply]

/-- Exact enumeration of the `n = 2` Chow filter `{(1, 1)}` on `BraidInvTuple 2`. -/
theorem filter_isIsolatedDes_notMem_one_braidInvTuple_two :
    (Finset.univ.filter fun a : BraidInvTuple 2 ↦ IsIsolatedDes a.desSet ∧ 1 ∉ a.desSet) =
      {mkBraidInvTuple2 1 1 (by decide)} := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rcases braidInvTuple2_eq_cases a with rfl | rfl
  · simp [isIsolatedDes_empty, desSet_t11]
  · simp [desSet_t21, mkBraidInvTuple2_eq_iff]

/-- Exact enumeration of the `n = 2` augmented Chow filter `{(1, 1), (2, 1)}` on
`BraidInvTuple 2`. -/
theorem filter_isIsolatedDes_braidInvTuple_two :
    (Finset.univ.filter fun a : BraidInvTuple 2 ↦ IsIsolatedDes a.desSet) =
      {mkBraidInvTuple2 1 1 (by decide), mkBraidInvTuple2 2 1 (by decide)} := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
  exact ⟨fun _ ↦ braidInvTuple2_eq_cases a, fun _ ↦ braidInvTuple2_isIsolatedDes a⟩

/-- Concrete value of `chowPoly (BraidPartitionLattice 2)`: `X + 1`. -/
theorem chowPoly_braidPartitionLattice_two :
    chowPoly (BraidPartitionLattice 2) = X + 1 := by
  rw [chowPoly_braidPartitionLattice_eq 2, filter_isIsolatedDes_notMem_one_braidInvTuple_two,
    Finset.sum_singleton, BraidInvTuple.des_def, desSet_t11, Finset.card_empty,
    prod_mkBraidInvTuple2]
  norm_num
  ring

/-- Concrete value of `chowPoly (braidMatroid 2).Flat`: `X + 1`. -/
theorem chowPoly_braidMatroid_two : chowPoly (braidMatroid 2).Flat = X + 1 := by
  rw [← chowPoly_braidMatroid_eq 2, chowPoly_braidPartitionLattice_two]

/-- Concrete value of `augChowPoly (BraidPartitionLattice 2)`: `X ^ 2 + 4 * X + 1`. -/
theorem augChowPoly_braidPartitionLattice_two :
    augChowPoly (BraidPartitionLattice 2) = X ^ 2 + 4 * X + 1 := by
  rw [augChowPoly_braidPartitionLattice_eq 2, filter_isIsolatedDes_braidInvTuple_two,
    Finset.sum_pair (by simp [mkBraidInvTuple2_eq_iff]),
    BraidInvTuple.des_def, BraidInvTuple.des_def, desSet_t11, desSet_t21,
    Finset.card_empty, Finset.card_singleton, prod_mkBraidInvTuple2, prod_mkBraidInvTuple2]
  norm_num
  ring

/-- Concrete value of `augChowPoly (braidMatroid 2).Flat`: `X ^ 2 + 4 * X + 1`. -/
theorem augChowPoly_braidMatroid_two :
    augChowPoly (braidMatroid 2).Flat = X ^ 2 + 4 * X + 1 := by
  rw [← augChowPoly_braidMatroid_eq 2, augChowPoly_braidPartitionLattice_two]

private lemma mkBraidInvTuple3_apply (a b c : ℕ) (h) (i : Fin 3) :
    (mkBraidInvTuple3 a b c h).1 i = ![a, b, c] i := rfl

private lemma mkBraidInvTuple3_eq_iff {a₁ b₁ c₁ a₂ b₂ c₂ : ℕ} (h₁ h₂) :
    mkBraidInvTuple3 a₁ b₁ c₁ h₁ = mkBraidInvTuple3 a₂ b₂ c₂ h₂ ↔
      a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ :=
  ⟨fun heq ↦ ⟨congrArg (fun t : BraidInvTuple 3 ↦ t.1 0) heq,
    congrArg (fun t : BraidInvTuple 3 ↦ t.1 1) heq,
    congrArg (fun t : BraidInvTuple 3 ↦ t.1 2) heq⟩,
   fun ⟨ha, hb, hc⟩ ↦ by subst ha hb hc; rfl⟩

private lemma prod_mkBraidInvTuple3 (a b c : ℕ) (h) :
    (∏ i : Fin 3, (mkBraidInvTuple3 a b c h).1 i) = a * b * c := by
  rw [Fin.prod_univ_three]
  rfl

private lemma braidInvTuple3_eq_cases (a : BraidInvTuple 3) :
    a = mkBraidInvTuple3 1 1 1 (by decide) ∨
    a = mkBraidInvTuple3 1 2 1 (by decide) ∨
    a = mkBraidInvTuple3 2 2 1 (by decide) ∨
    a = mkBraidInvTuple3 2 1 1 (by decide) ∨
    a = mkBraidInvTuple3 3 1 1 (by decide) ∨
    a = mkBraidInvTuple3 3 2 1 (by decide) := by
  have h0 := mem_Icc.mp (a.2 0)
  have h1 := mem_Icc.mp (a.2 1)
  have h2 := mem_Icc.mp (a.2 2)
  change 1 ≤ a.1 0 ∧ a.1 0 ≤ 3 - 0 at h0
  change 1 ≤ a.1 1 ∧ a.1 1 ≤ 3 - 1 at h1
  change 1 ≤ a.1 2 ∧ a.1 2 ≤ 3 - 2 at h2
  have ha2 : a.1 2 = 1 := by omega
  have ha1 : a.1 1 = 1 ∨ a.1 1 = 2 := by omega
  have ha0 : a.1 0 = 1 ∨ a.1 0 = 2 ∨ a.1 0 = 3 := by omega
  rcases ha0 with h0_eq | h0_eq | h0_eq <;> rcases ha1 with h1_eq | h1_eq
  · left; ext i; fin_cases i <;> simp [mkBraidInvTuple3_apply, h0_eq, h1_eq, ha2]
  · right; left; ext i; fin_cases i <;> simp [mkBraidInvTuple3_apply, h0_eq, h1_eq, ha2]
  · right; right; right; left; ext i
    fin_cases i <;> simp [mkBraidInvTuple3_apply, h0_eq, h1_eq, ha2]
  · right; right; left; ext i; fin_cases i <;> simp [mkBraidInvTuple3_apply, h0_eq, h1_eq, ha2]
  · right; right; right; right; left; ext i
    fin_cases i <;> simp [mkBraidInvTuple3_apply, h0_eq, h1_eq, ha2]
  · right; right; right; right; right; ext i
    fin_cases i <;> simp [mkBraidInvTuple3_apply, h0_eq, h1_eq, ha2]

private lemma mem_desSet_braidInvTuple3_iff (a : BraidInvTuple 3) {k : ℕ} :
    k ∈ a.desSet ↔ (k = 1 ∧ a.1 1 < a.1 0) ∨ (k = 2 ∧ a.1 2 < a.1 1) := by
  constructor
  · intro hk
    obtain ⟨hk1, hk2⟩ := BraidInvTuple.mem_desSet_le hk
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · exact Or.inl ⟨rfl, (BraidInvTuple.succ_mem_desSet_iff a (i := 0) (by omega)).mp hk⟩
    · exact Or.inr ⟨rfl, (BraidInvTuple.succ_mem_desSet_iff a (i := 1) (by omega)).mp hk⟩
  · rintro (⟨rfl, hlt⟩ | ⟨rfl, hlt⟩)
    · exact (BraidInvTuple.succ_mem_desSet_iff a (i := 0) (by omega)).mpr hlt
    · exact (BraidInvTuple.succ_mem_desSet_iff a (i := 1) (by omega)).mpr hlt

private lemma isIsolatedDes_braidInvTuple3_iff (a : BraidInvTuple 3) :
    IsIsolatedDes a.desSet ↔ ¬ (a.1 1 < a.1 0 ∧ a.1 2 < a.1 1) := by
  rw [isIsolatedDes_def]
  constructor
  · intro h ⟨h1, h2⟩
    exact h 1 ((mem_desSet_braidInvTuple3_iff a).mpr (Or.inl ⟨rfl, h1⟩))
      ((mem_desSet_braidInvTuple3_iff a).mpr (Or.inr ⟨rfl, h2⟩))
  · intro hnot k hk hsucc
    rw [mem_desSet_braidInvTuple3_iff] at hk hsucc
    rcases hk with ⟨rfl, h1⟩ | ⟨rfl, _⟩ <;> rcases hsucc with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega

private lemma desSet_t111 (h) : (mkBraidInvTuple3 1 1 1 h).desSet = ∅ := by
  ext k; rw [mem_desSet_braidInvTuple3_iff]; simp [mkBraidInvTuple3_apply]

private lemma desSet_t121 (h) : (mkBraidInvTuple3 1 2 1 h).desSet = {2} := by
  ext k; rw [mem_desSet_braidInvTuple3_iff]; simp [mkBraidInvTuple3_apply]

private lemma desSet_t221 (h) : (mkBraidInvTuple3 2 2 1 h).desSet = {2} := by
  ext k; rw [mem_desSet_braidInvTuple3_iff]; simp [mkBraidInvTuple3_apply]

private lemma desSet_t211 (h) : (mkBraidInvTuple3 2 1 1 h).desSet = {1} := by
  ext k; rw [mem_desSet_braidInvTuple3_iff]; simp [mkBraidInvTuple3_apply]

private lemma desSet_t311 (h) : (mkBraidInvTuple3 3 1 1 h).desSet = {1} := by
  ext k; rw [mem_desSet_braidInvTuple3_iff]; simp [mkBraidInvTuple3_apply]

/-- Exact enumeration of the `n = 3` Chow filter `{(1, 1, 1), (1, 2, 1), (2, 2, 1)}` on
`BraidInvTuple 3`. -/
theorem filter_isIsolatedDes_notMem_one_braidInvTuple_three :
    (Finset.univ.filter fun a : BraidInvTuple 3 ↦ IsIsolatedDes a.desSet ∧ 1 ∉ a.desSet) =
      {mkBraidInvTuple3 1 1 1 (by decide),
       mkBraidInvTuple3 1 2 1 (by decide),
       mkBraidInvTuple3 2 2 1 (by decide)} := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
    isIsolatedDes_braidInvTuple3_iff, mem_desSet_braidInvTuple3_iff]
  rcases braidInvTuple3_eq_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mkBraidInvTuple3_apply, mkBraidInvTuple3_eq_iff]

/-- Exact enumeration of the `n = 3` augmented Chow filter
`{(1, 1, 1), (1, 2, 1), (2, 2, 1), (2, 1, 1), (3, 1, 1)}` on `BraidInvTuple 3`. -/
theorem filter_isIsolatedDes_braidInvTuple_three :
    (Finset.univ.filter fun a : BraidInvTuple 3 ↦ IsIsolatedDes a.desSet) =
      {mkBraidInvTuple3 1 1 1 (by decide),
       mkBraidInvTuple3 1 2 1 (by decide),
       mkBraidInvTuple3 2 2 1 (by decide),
       mkBraidInvTuple3 2 1 1 (by decide),
       mkBraidInvTuple3 3 1 1 (by decide)} := by
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
    isIsolatedDes_braidInvTuple3_iff]
  rcases braidInvTuple3_eq_cases a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [mkBraidInvTuple3_apply, mkBraidInvTuple3_eq_iff]

/-- Concrete value of `chowPoly (BraidPartitionLattice 3)`: `X ^ 2 + 8 * X + 1`. -/
theorem chowPoly_braidPartitionLattice_three :
    chowPoly (BraidPartitionLattice 3) = X ^ 2 + 8 * X + 1 := by
  rw [chowPoly_braidPartitionLattice_eq 3, filter_isIsolatedDes_notMem_one_braidInvTuple_three,
    Finset.sum_insert (by simp [mkBraidInvTuple3_eq_iff]),
    Finset.sum_insert (by simp [mkBraidInvTuple3_eq_iff]), Finset.sum_singleton,
    BraidInvTuple.des_def, BraidInvTuple.des_def, BraidInvTuple.des_def,
    desSet_t111, desSet_t121, desSet_t221, Finset.card_empty, Finset.card_singleton,
    prod_mkBraidInvTuple3, prod_mkBraidInvTuple3, prod_mkBraidInvTuple3]
  norm_num
  ring

/-- Concrete value of `chowPoly (braidMatroid 3).Flat`: `X ^ 2 + 8 * X + 1`. -/
theorem chowPoly_braidMatroid_three :
    chowPoly (braidMatroid 3).Flat = X ^ 2 + 8 * X + 1 := by
  rw [← chowPoly_braidMatroid_eq 3, chowPoly_braidPartitionLattice_three]

/-- Concrete value of `augChowPoly (BraidPartitionLattice 3)`:
`X ^ 3 + 14 * X ^ 2 + 14 * X + 1`. -/
theorem augChowPoly_braidPartitionLattice_three :
    augChowPoly (BraidPartitionLattice 3) = X ^ 3 + 14 * X ^ 2 + 14 * X + 1 := by
  rw [augChowPoly_braidPartitionLattice_eq 3, filter_isIsolatedDes_braidInvTuple_three,
    Finset.sum_insert (by simp [mkBraidInvTuple3_eq_iff]),
    Finset.sum_insert (by simp [mkBraidInvTuple3_eq_iff]),
    Finset.sum_insert (by simp [mkBraidInvTuple3_eq_iff]),
    Finset.sum_insert (by simp [mkBraidInvTuple3_eq_iff]), Finset.sum_singleton,
    BraidInvTuple.des_def, BraidInvTuple.des_def, BraidInvTuple.des_def,
    BraidInvTuple.des_def, BraidInvTuple.des_def,
    desSet_t111, desSet_t121, desSet_t221, desSet_t211, desSet_t311,
    Finset.card_empty, Finset.card_singleton, Finset.card_singleton,
    prod_mkBraidInvTuple3, prod_mkBraidInvTuple3, prod_mkBraidInvTuple3,
    prod_mkBraidInvTuple3, prod_mkBraidInvTuple3]
  norm_num
  ring

/-- Concrete value of `augChowPoly (braidMatroid 3).Flat`:
`X ^ 3 + 14 * X ^ 2 + 14 * X + 1`. -/
theorem augChowPoly_braidMatroid_three :
    augChowPoly (braidMatroid 3).Flat = X ^ 3 + 14 * X ^ 2 + 14 * X + 1 := by
  rw [← augChowPoly_braidMatroid_eq 3, augChowPoly_braidPartitionLattice_three]

end SmallExamples

end Papers.arxiv_2406_18932
