module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kennett L. Dela Rosa, Juan Paolo C. Santos,
   "On commutators of unipotent matrices of index 2", arXiv:2409.13339,
   https://arxiv.org/abs/2409.13339, DOI: https://doi.org/10.1016/j.laa.2025.02.003. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2409_13339.Defs
public import Papers.arxiv_2409_13339.SLnScalarAndMain

import PaperLib.LinearAlgebra.Matrix.SourourFactorization
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_13339.SL2Commutators
import Papers.arxiv_2409_13339.SL2LargeFields
import Papers.arxiv_2409_13339.UnipotentPrelims

/-!
# Reduction of Commutator Factors under Field Cardinality and Characteristic Hypotheses

Formalizes Section 5 (`prop:pairsfin`, `mainlem2`, `lem:scalars`, `mainthm:char2`, `mainthm6`) of
Dela Rosa and Santos (`arXiv:2409.13339`):
1. Pairing of nonzero squares outside `{±1}` (`prop:pairsfin`) with exact pair counts over finite
   fields and arbitrarily large finite selections over infinite fields.
2. Reduction to at most two `U_2`-commutators for nonscalar matrices in `SL_n(F)` under the sharp
   field-size bounds (`mainlem2`).
3. Reduction for even-dimensional scalar matrices when `|F| > 2n + 1`, giving at most three
   commutators in general and at most two when `F` is algebraically closed (`lem:scalars`).
4. Main improved bounds in characteristic `2` (`mainthm:char2`: `≤ 2` commutators, `≤ 4`
   `U_2`-matrices) and under `|F| ≥ 4⌊n/2⌋ + 5` or algebraic closure (`mainthm6`: `≤ 3`
   commutators / `≤ 6` `U_2`-matrices, and `≤ 2` / `≤ 4` for algebraically closed `F`).
Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_13339

open Matrix
open scoped MatrixGroups

private lemma isProdAtMostCommutators_one_of_comm {n : ℕ} {R : Type*} [Ring R]
    {A : Matrix (Fin n) (Fin n) R} (hA : IsUnipotentCommutator 2 A) :
    IsProdAtMostCommutators 2 1 A :=
  isProdAtMostCommutators_iff.mpr ⟨1, le_rfl, isProdOfCommutators_one_iff.mpr hA⟩

/-! ### 1. Pairing of nonzero squares (`prop:pairsfin`) -/

section SquarePairs

/-- The exceptional subset `E` of `nonzeroSquares F` consisting of elements equal to their own
multiplicative inverse (`{1}` if `char(F) = 2` or `-1 ∉ nonzeroSquares F`, and `{-1, 1}` if
`char(F) ≠ 2` and `-1 ∈ nonzeroSquares F`). -/
noncomputable def squarePairExcSet (F : Type*) [Field F] : Set F := by
  classical
  exact if (2 : F) = 0 then {1} else if (-1 : F) ∈ nonzeroSquares F then {-1, 1} else {1}

theorem squarePairExcSet_def (F : Type*) [Field F]
    [Decidable ((2 : F) = 0)] [Decidable ((-1 : F) ∈ nonzeroSquares F)] :
    squarePairExcSet F =
      if (2 : F) = 0 then {1} else if (-1 : F) ∈ nonzeroSquares F then {-1, 1} else {1} := by
  rw [squarePairExcSet]; split_ifs <;> simp_all

@[simp] theorem mem_squarePairExcSet_iff {F : Type*} [Field F] {x : F} :
    x ∈ squarePairExcSet F ↔
      x = 1 ∨ ((2 : F) ≠ 0 ∧ (∃ a : F, a ≠ 0 ∧ (-1 : F) = a ^ 2) ∧ x = -1) := by
  classical
  rw [squarePairExcSet_def]
  split_ifs with h2 hneg
  · simp [h2]
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, ne_eq, h2, not_false_eq_true,
      mem_nonzeroSquares_iff.mp hneg, true_and]
    exact ⟨fun h ↦ h.elim Or.inr Or.inl, fun h ↦ h.elim Or.inr Or.inl⟩
  · have hneg' : ¬ ∃ a : F, a ≠ 0 ∧ (-1 : F) = a ^ 2 := by
      simpa [mem_nonzeroSquares_iff] using hneg
    simp [hneg']

theorem squarePairExcSet_eq_singleton_of_two_eq_zero {F : Type*} [Field F] (hchar : (2 : F) = 0) :
    squarePairExcSet F = {1} := by
  classical
  rw [squarePairExcSet_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hchar h

theorem squarePairExcSet_eq_pair_of_neg_one_mem {F : Type*} [Field F] (hchar : (2 : F) ≠ 0)
    (hneg : (-1 : F) ∈ nonzeroSquares F) : squarePairExcSet F = {-1, 1} := by
  classical
  rw [squarePairExcSet_def, ite_eq_right_iff.mpr fun h ↦ absurd h hchar]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hneg h

theorem squarePairExcSet_eq_singleton_of_neg_one_notMem {F : Type*} [Field F]
    (hchar : (2 : F) ≠ 0) (hneg : (-1 : F) ∉ nonzeroSquares F) : squarePairExcSet F = {1} := by
  classical
  rw [squarePairExcSet_def, ite_eq_right_iff.mpr fun h ↦ absurd h hchar]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg

theorem squarePairExcSet_subset_nonzeroSquares (F : Type*) [Field F] :
    squarePairExcSet F ⊆ nonzeroSquares F := by
  intro x hx; rw [mem_squarePairExcSet_iff] at hx
  rcases hx with rfl | ⟨_, ⟨a, ha, hsq⟩, rfl⟩
  · exact mem_nonzeroSquares_iff.mpr ⟨1, one_ne_zero, by ring⟩
  · exact mem_nonzeroSquares_iff.mpr ⟨a, ha, hsq⟩

theorem disjoint_squarePairExcSet_sdiff (F : Type*) [Field F] :
    Disjoint (squarePairExcSet F) (nonzeroSquares F \ squarePairExcSet F) :=
  disjoint_sdiff_self_right

theorem squarePairExcSet_union_sdiff (F : Type*) [Field F] :
    squarePairExcSet F ∪ (nonzeroSquares F \ squarePairExcSet F) = nonzeroSquares F :=
  Set.union_sdiff_cancel (squarePairExcSet_subset_nonzeroSquares F)

theorem mem_sdiff_squarePairExcSet_inv_iff {F : Type*} [Field F] {α : F} :
    α ∈ nonzeroSquares F \ squarePairExcSet F ↔
      α⁻¹ ∈ nonzeroSquares F \ squarePairExcSet F := by
  have hmem : ∀ x : F, x ∈ nonzeroSquares F \ squarePairExcSet F →
      x⁻¹ ∈ nonzeroSquares F \ squarePairExcSet F := by
    rintro x ⟨hxS, hxE⟩
    obtain ⟨a, ha0, rfl⟩ := mem_nonzeroSquares_iff.mp hxS
    refine ⟨mem_nonzeroSquares_iff.mpr ⟨a⁻¹, inv_ne_zero ha0, by ring⟩, fun hinv ↦ hxE ?_⟩
    rw [mem_squarePairExcSet_iff] at hinv ⊢
    rcases hinv with h1 | ⟨h2, hneg, hn1⟩
    · left; rw [← inv_inv (a ^ 2), h1, inv_one]
    · right; exact ⟨h2, hneg, by rw [← inv_inv (a ^ 2), hn1, inv_neg, inv_one]⟩
  exact ⟨hmem α, fun h ↦ by simpa using hmem α⁻¹ h⟩

theorem ne_of_mem_sdiff_squarePairExcSet {F : Type*} [Field F] {α : F}
    (hα : α ∈ nonzeroSquares F \ squarePairExcSet F) :
    α ≠ α⁻¹ ∧ α ≠ 0 ∧ α ≠ 1 ∧ α ≠ -1 := by
  obtain ⟨hS, hE⟩ := hα
  obtain ⟨a, ha0, rfl⟩ := mem_nonzeroSquares_iff.mp hS
  rw [mem_squarePairExcSet_iff] at hE
  have h0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have h1 : a ^ 2 ≠ 1 := fun h ↦ hE (Or.inl h)
  have hn1 : a ^ 2 ≠ -1 := by
    intro h
    by_cases h2 : (2 : F) = 0
    · exact h1 (h.trans (neg_eq_iff_add_eq_zero.mpr (by linear_combination h2)))
    · exact hE (Or.inr ⟨h2, ⟨a, ha0, h.symm⟩, h⟩)
  refine ⟨fun heq ↦ ?_, h0, h1, hn1⟩
  have hmul : a ^ 2 * a ^ 2 = 1 := by
    calc a ^ 2 * a ^ 2 = a ^ 2 * (a ^ 2)⁻¹ := by nth_rw 2 [heq]
      _ = 1 := mul_inv_cancel₀ h0
  rcases mul_eq_zero.mp (by linear_combination hmul : (a ^ 2 - 1) * (a ^ 2 + 1) = 0) with h | h
  · exact h1 (sub_eq_zero.mp h)
  · exact hn1 (eq_neg_of_add_eq_zero_left h)

theorem sdiff_squarePairExcSet_nonempty {F : Type*} [Field F]
    (h2 : ENat.card F ≠ 2) (h3 : ENat.card F ≠ 3) (h5 : ENat.card F ≠ 5) :
    (nonzeroSquares F \ squarePairExcSet F).Nonempty := by
  obtain ⟨b, hb0, hb2⟩ := exists_sq_ne_sq_inv h2 h3 h5
  refine ⟨b ^ 2, mem_nonzeroSquares_iff.mpr ⟨b, hb0, rfl⟩, fun hE ↦ hb2 ?_⟩
  rw [mem_squarePairExcSet_iff] at hE
  rcases hE with h1 | ⟨_, _, hn1⟩
  · rw [h1, inv_one]
  · rw [hn1, inv_neg, inv_one]

theorem sdiff_squarePairExcSet_infinite {F : Type*} [Field F] [Infinite F] :
    (nonzeroSquares F \ squarePairExcSet F).Infinite := by
  have hsq_inf : (nonzeroSquares F).Infinite := by
    intro hfin
    let S' : Set F := insert (0 : F) (nonzeroSquares F)
    have hfib : ∀ y ∈ S', ({x : F | x ^ 2 = y}).Finite := by
      intro y _
      by_cases hex : ∃ x₀ : F, x₀ ^ 2 = y
      · obtain ⟨x₀, rfl⟩ := hex
        refine ((Set.finite_singleton (-x₀)).insert x₀).subset fun x hx ↦ ?_
        have hx' : x ^ 2 = x₀ ^ 2 := hx
        rcases mul_eq_zero.mp (by linear_combination hx' : (x - x₀) * (x + x₀) = 0) with h | h
        · exact Or.inl (sub_eq_zero.mp h)
        · exact Or.inr (eq_neg_of_add_eq_zero_left h)
      · rw [show {x : F | x ^ 2 = y} = ∅ from by ext x; simpa using fun h ↦ hex ⟨x, h⟩]
        exact Set.finite_empty
    have huniv : (Set.univ : Set F) ⊆ ⋃ y ∈ S', {x : F | x ^ 2 = y} := by
      classical
      intro x _
      exact Set.mem_iUnion₂.mpr ⟨x ^ 2, if hx0 : x = 0 then by subst hx0; simp [S'] else
        Set.mem_insert_of_mem 0 (mem_nonzeroSquares_iff.mpr ⟨x, hx0, rfl⟩), rfl⟩
    exact Set.infinite_univ (((hfin.insert 0).biUnion hfib).subset huniv)
  have hE_fin : (squarePairExcSet F).Finite := by
    refine ((Set.finite_singleton (-1 : F)).insert (1 : F)).subset fun x hx ↦ ?_
    rw [mem_squarePairExcSet_iff] at hx
    rcases hx with rfl | ⟨_, _, rfl⟩
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  exact hsq_inf.sdiff hE_fin

/-- Helper for `prop:pairsfin` and `mainlem2`: whenever `2 * k ≤ T.encard` for
`T = nonzeroSquares F \ squarePairExcSet F`, there exist `k` elements `α₀, …, α_{k-1} ∈ T` whose
`2 * k` values `αᵢ` and `αᵢ⁻¹` are pairwise distinct. -/
theorem exists_distinct_squarePairs_of_le {F : Type*} [Field F] {k : ℕ}
    (hk : ((2 * k : ℕ) : ℕ∞) ≤ (nonzeroSquares F \ squarePairExcSet F).encard) :
    ∃ α : Fin k → F,
      (∀ i, α i ∈ nonzeroSquares F \ squarePairExcSet F) ∧
        Function.Injective (fun p : Fin k × Bool ↦ if p.2 then α p.1 else (α p.1)⁻¹) := by
  let T : Set F := nonzeroSquares F \ squarePairExcSet F
  induction k with
  | zero => exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun p ↦ Fin.elim0 p.1⟩
  | succ k ih =>
    obtain ⟨α₀, hα₀T, hinj₀⟩ := ih (le_trans (Nat.cast_le.mpr (by omega)) hk)
    let f₀ : Fin k × Bool → F := fun p ↦ if p.2 then α₀ p.1 else (α₀ p.1)⁻¹
    let S₀ : Set F := Set.range f₀
    have hS₀_card : S₀.encard = ((2 * k : ℕ) : ℕ∞) := by
      rw [hinj₀.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, mul_comm]
    have hS₀_lt : S₀.encard < T.encard :=
      hS₀_card ▸ lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hk
    have hdiff_ne : (T \ S₀).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      exact fun hemp ↦ (Set.encard_le_encard (Set.sdiff_eq_empty.mp hemp)).not_gt hS₀_lt
    obtain ⟨a, haT, haS₀⟩ := hdiff_ne
    have hainv_S₀ : a⁻¹ ∉ S₀ := by
      rintro ⟨⟨i, b⟩, hpb⟩
      apply haS₀
      cases b <;> dsimp [f₀] at hpb
      · exact ⟨(i, true), inv_inj.mp hpb⟩
      · exact ⟨(i, false), by dsimp [f₀]; rw [← inv_inv a, hpb]⟩
    have ha_ne : a ≠ a⁻¹ := (ne_of_mem_sdiff_squarePairExcSet haT).1
    let α : Fin (k + 1) → F := Fin.cons a α₀
    refine ⟨α, Fin.cases haT hα₀T, fun ⟨i, b₁⟩ ⟨j, b₂⟩ hpq ↦ ?_⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · cases b₁ <;> cases b₂ <;> simp [α, ha_ne, ha_ne.symm] at hpq ⊢
    · exfalso; cases b₁
      · exact hainv_S₀ ⟨(j', b₂), by simpa [α, f₀] using hpq.symm⟩
      · exact haS₀ ⟨(j', b₂), by simpa [α, f₀] using hpq.symm⟩
    · exfalso; cases b₂
      · exact hainv_S₀ ⟨(i', b₁), by simpa [α, f₀] using hpq⟩
      · exact haS₀ ⟨(i', b₁), by simpa [α, f₀] using hpq⟩
    · have h1 := hinj₀ (by simpa [α, f₀] using hpq : f₀ (i', b₁) = f₀ (j', b₂))
      simp only [Prod.mk.injEq] at h1; rw [h1.1, h1.2]

private lemma even_natCard_iff_two_eq_zero_red {F : Type*} [Field F] [Finite F] :
    Even (Nat.card F) ↔ (2 : F) = 0 := by
  let := Fintype.ofFinite F
  obtain ⟨p, hcharp, k, hp, hpow⟩ := FiniteField.card' (K := F)
  have hcard : Nat.card F = p ^ (k : ℕ) := by rw [Nat.card_eq_fintype_card, hpow]
  constructor
  · intro heven
    have hp2 : p = 2 := ((Nat.dvd_prime hp).mp
      (Nat.prime_two.dvd_of_dvd_pow (hcard ▸ even_iff_two_dvd.mp heven))).resolve_left
      (by decide) |>.symm
    have hchar2 : CharP F 2 := hp2 ▸ hcharp
    simpa using CharP.cast_eq_zero F 2
  · intro h2z
    have h2p : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2z)
    have hp2 : p = 2 := (Nat.dvd_prime Nat.prime_two).mp h2p |>.resolve_left hp.ne_one
    rw [hcard, hp2]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 k.pos.ne')

private lemma even_ncard_of_inv_no_fixed {F : Type*} [Field F] :
    ∀ (m : ℕ) (S : Set F), S.Finite → S.ncard = m →
      (∀ x ∈ S, x⁻¹ ∈ S ∧ x ≠ x⁻¹) → Even S.ncard := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro S hfin hm hinv
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · obtain ⟨hxinv, hxne⟩ := hinv x hx
      let S' : Set F := S \ {x, x⁻¹}
      have hpair_sub : {x, x⁻¹} ⊆ S := by intro y hy; rcases hy with rfl | rfl <;> assumption
      have hS'card : S'.ncard + 2 = S.ncard := by
        rw [← Set.ncard_pair hxne]
        exact Set.ncard_sdiff_add_ncard_of_subset hpair_sub hfin
      have hS'inv : ∀ y ∈ S', y⁻¹ ∈ S' ∧ y ≠ y⁻¹ := by
        intro y ⟨hyS, hyP⟩
        obtain ⟨hyinvS, hyne⟩ := hinv y hyS
        refine ⟨⟨hyinvS, fun hmem ↦ hyP ?_⟩, hyne⟩
        rcases Set.mem_insert_iff.mp hmem with h1 | h2
        · exact Or.inr (by rw [← inv_inv y, h1]; rfl)
        · exact Or.inl (by rw [← inv_inv y, Set.mem_singleton_iff.mp h2, inv_inv])
      rw [← hS'card]
      exact (ih S'.ncard (by omega) S' hfin.sdiff rfl hS'inv).add (by decide)

/-- Finite-field specialization of `prop:pairsfin`: `nonzeroSquares F \ squarePairExcSet F`
decomposes into `k` disjoint inverse pairs `(α i, (α i)⁻¹)`, with exact pair counts
`2 * k = |F| - 2` in characteristic `2` and `4 * k = |F| - 3` or `4 * k = |F| - 5` in odd
characteristic. -/
theorem exists_distinct_squarePairs_of_finite {F : Type*} [Field F] [Finite F] :
    let T := nonzeroSquares F \ squarePairExcSet F
    ∃ k : ℕ,
      (∃ α : Fin k → F, (∀ i, α i ∈ T) ∧
        Function.Injective (fun p : Fin k × Bool ↦ if p.2 then α p.1 else (α p.1)⁻¹) ∧
        Set.range (fun p : Fin k × Bool ↦ if p.2 then α p.1 else (α p.1)⁻¹) = T) ∧
      ((2 : F) = 0 → 2 * k = Nat.card F - 2 ∧ k = (Nat.card F - 2) / 2) ∧
      ((2 : F) ≠ 0 → (-1 : F) ∉ nonzeroSquares F →
        4 * k = Nat.card F - 3 ∧ k = (Nat.card F - 3) / 4) ∧
      ((2 : F) ≠ 0 → (-1 : F) ∈ nonzeroSquares F →
        4 * k = Nat.card F - 5 ∧ k = (Nat.card F - 5) / 4) := by
  intro T
  have hTfin : T.Finite := Set.toFinite T
  obtain ⟨k, hk2⟩ := even_ncard_of_inv_no_fixed T.ncard T hTfin rfl
    (fun x hx ↦ ⟨mem_sdiff_squarePairExcSet_inv_iff.mp hx,
      (ne_of_mem_sdiff_squarePairExcSet hx).1⟩)
  have hk_mul : 2 * k = T.ncard := by omega
  obtain ⟨α, hαT, hinj⟩ := exists_distinct_squarePairs_of_le (by rw [← hTfin.cast_ncard_eq, hk_mul])
  let f : Fin k × Bool → F := fun p ↦ if p.2 then α p.1 else (α p.1)⁻¹
  have hrange_sub : Set.range f ⊆ T := by
    rintro _ ⟨⟨i, b⟩, rfl⟩
    cases b <;> dsimp [f]
    · exact mem_sdiff_squarePairExcSet_inv_iff.mp (hαT i)
    · exact hαT i
  have hrange_card : (Set.range f).encard = T.encard := by
    rw [hinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, mul_comm, ← hTfin.cast_ncard_eq, ← hk_mul]
  have hrange_eq : Set.range f = T :=
    (hTfin.subset hrange_sub).eq_of_subset_of_encard_le hrange_sub hrange_card.symm.le
  have hT_ncard : T.ncard = Nat.card (nonzeroSquares F) - (squarePairExcSet F).ncard := by
    rw [Nat.card_coe_set_eq]; exact Set.ncard_sdiff' (squarePairExcSet_subset_nonzeroSquares F)
  let := Fintype.ofFinite F
  have hFge2 : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card_iff.mpr ⟨0, 1, zero_ne_one⟩
  refine ⟨k, ⟨α, hαT, hinj, hrange_eq⟩, fun hchar ↦ ?_, fun hchar hneg ↦ ?_, fun hchar hneg ↦ ?_⟩
  · have hScard := natCard_nonzeroSquares.1 (even_natCard_iff_two_eq_zero_red.mpr hchar)
    have hEcard : (squarePairExcSet F).ncard = 1 := by
      rw [squarePairExcSet_eq_singleton_of_two_eq_zero hchar, Set.ncard_singleton]
    exact ⟨by omega, by omega⟩
  · have hFodd : Odd (Nat.card F) :=
      Nat.not_even_iff_odd.mp fun he ↦ hchar (even_natCard_iff_two_eq_zero_red.mp he)
    have hScard := natCard_nonzeroSquares.2 hFodd
    have hEcard : (squarePairExcSet F).ncard = 1 := by
      rw [squarePairExcSet_eq_singleton_of_neg_one_notMem hchar hneg, Set.ncard_singleton]
    obtain ⟨m, hm⟩ := hFodd; exact ⟨by omega, by omega⟩
  · have hFodd : Odd (Nat.card F) :=
      Nat.not_even_iff_odd.mp fun he ↦ hchar (even_natCard_iff_two_eq_zero_red.mp he)
    have hScard := natCard_nonzeroSquares.2 hFodd
    have hn1_ne1 : (-1 : F) ≠ 1 := fun h ↦ hchar (by linear_combination -h)
    have hEcard : (squarePairExcSet F).ncard = 2 := by
      rw [squarePairExcSet_eq_pair_of_neg_one_mem hchar hneg, Set.ncard_pair hn1_ne1]
    obtain ⟨m, hm⟩ := hFodd; exact ⟨by omega, by omega⟩

/-- **Lemma `prop:pairsfin`**: for `|F| ∉ {2, 3, 5}`, `T = nonzeroSquares F \ squarePairExcSet F`
is nonempty, disjoint from `squarePairExcSet F`, partitions `nonzeroSquares F` with
`squarePairExcSet F`, is closed under inversion with `α ≠ α⁻¹`, is infinite when `F` is infinite,
and admits an exact `k`-pair decomposition of `T` when `F` is finite. -/
theorem nonzeroSquares_sdiff_squarePairExcSet_decomposition {F : Type*} [Field F]
    (h2 : ENat.card F ≠ 2) (h3 : ENat.card F ≠ 3) (h5 : ENat.card F ≠ 5) :
    let T := nonzeroSquares F \ squarePairExcSet F
    T.Nonempty ∧ Disjoint (squarePairExcSet F) T ∧
      squarePairExcSet F ∪ T = nonzeroSquares F ∧
      (∀ α, α ∈ T ↔ α⁻¹ ∈ T) ∧
      (∀ α ∈ T, α ≠ α⁻¹ ∧ α ≠ 0 ∧ α ≠ 1 ∧ α ≠ -1) ∧
      (Infinite F → T.Infinite ∧ ∀ k : ℕ, ∃ α : Fin k → F, (∀ i, α i ∈ T) ∧
        Function.Injective (fun p : Fin k × Bool ↦ if p.2 then α p.1 else (α p.1)⁻¹)) ∧
      (Finite F → ∃ k : ℕ,
        (∃ α : Fin k → F, (∀ i, α i ∈ T) ∧
          Function.Injective (fun p : Fin k × Bool ↦ if p.2 then α p.1 else (α p.1)⁻¹) ∧
          Set.range (fun p : Fin k × Bool ↦ if p.2 then α p.1 else (α p.1)⁻¹) = T) ∧
        ((2 : F) = 0 → 2 * k = Nat.card F - 2 ∧ k = (Nat.card F - 2) / 2) ∧
        ((2 : F) ≠ 0 → (-1 : F) ∉ nonzeroSquares F →
          4 * k = Nat.card F - 3 ∧ k = (Nat.card F - 3) / 4) ∧
        ((2 : F) ≠ 0 → (-1 : F) ∈ nonzeroSquares F →
          4 * k = Nat.card F - 5 ∧ k = (Nat.card F - 5) / 4)) := by
  intro T
  refine ⟨sdiff_squarePairExcSet_nonempty h2 h3 h5, disjoint_squarePairExcSet_sdiff F,
    squarePairExcSet_union_sdiff F, fun α ↦ mem_sdiff_squarePairExcSet_inv_iff,
    fun α hα ↦ ne_of_mem_sdiff_squarePairExcSet hα, fun _ ↦ ⟨sdiff_squarePairExcSet_infinite,
      fun k ↦ exists_distinct_squarePairs_of_le (by
        rw [sdiff_squarePairExcSet_infinite.encard_eq]; exact le_top)⟩,
    fun _ ↦ exists_distinct_squarePairs_of_finite⟩

end SquarePairs

/-! ### 2. Nonscalar matrices over fields with enough squares (`mainlem2`) -/

section NonscalarReduction

/-- A matrix outside the range of scalar matrices must have dimension at least `2`. -/
theorem two_le_of_notMem_range_scalar {n : ℕ} {R : Type*} [Semiring R]
    {A : Matrix (Fin n) (Fin n) R} (hns : A ∉ Set.range (Matrix.scalar (Fin n))) : 2 ≤ n := by
  rcases n with _ | _ | n
  · exact absurd ⟨0, Subsingleton.elim _ _⟩ hns
  · exact absurd ⟨A 0 0, by ext i j; fin_cases i; fin_cases j; simp [Matrix.scalar_apply]⟩ hns
  · omega

private lemma blockDiagConst_fin_two_diagonal_red {k : ℕ} {R : Type*} [Semiring R]
    (g : Fin k → Fin 2 → R) :
    blockDiagConst k 2 (fun p ↦ Matrix.diagonal (g p)) = Matrix.diagonal (fun x : Fin (k * 2) ↦
        g ⟨x.val / 2, Nat.div_lt_of_lt_mul (mul_comm k 2 ▸ x.isLt)⟩
          ⟨x.val % 2, Nat.mod_lt x.val (by decide)⟩) := by
  let e : (Σ _ : Fin k, Fin 2) ≃ Fin (k * 2) := finSigmaFinEquiv.trans (finCongr (by simp))
  have he (p : Fin k) (a : Fin 2) :
      e ⟨p, a⟩ = Fin.cast (by simp) (finSigmaFinEquiv (⟨p, a⟩ : Σ _ : Fin k, Fin 2)) := rfl
  have hval (p : Fin k) (a : Fin 2) : (e ⟨p, a⟩ : ℕ) = p.val * 2 + a.val := by
    simp [e, finSigmaFinEquiv_apply, smul_eq_mul]
  ext x y; obtain ⟨⟨p₁, a₁⟩, rfl⟩ := e.surjective x; obtain ⟨⟨p₂, a₂⟩, rfl⟩ := e.surjective y
  rcases eq_or_ne p₁ p₂ with rfl | hp
  · have hblk := blockDiagConst_apply_same (fun p ↦ Matrix.diagonal (g p)) p₁ a₁ a₂
    rw [← he p₁ a₁, ← he p₁ a₂] at hblk; rw [hblk]
    by_cases ha : a₁ = a₂
    · subst ha; simp only [Matrix.diagonal_apply_eq]; have ha1 := a₁.isLt
      congr <;> ext <;> dsimp <;> rw [hval] <;> omega
    · simp [ha, show e ⟨p₁, a₁⟩ ≠ e ⟨p₁, a₂⟩ from fun h ↦ ha (by simpa using e.injective h)]
  · have hblk := blockDiagConst_apply_ne (fun p ↦ Matrix.diagonal (g p)) hp a₁ a₂
    rw [← he p₁ a₁, ← he p₂ a₂] at hblk; rw [hblk]
    simp [show e ⟨p₁, a₁⟩ ≠ e ⟨p₂, a₂⟩ from fun h ↦ hp (congrArg Sigma.fst (e.injective h))]

private lemma blockDirectSum_diagonal_red {m n : ℕ} {R : Type*} [Semiring R]
    (d₁ : Fin m → R) (d₂ : Fin n → R) :
    blockDirectSum (Matrix.diagonal d₁) (Matrix.diagonal d₂) =
      Matrix.diagonal (fun x : Fin (m + n) ↦
        if h : x.val < m then d₁ ⟨x.val, h⟩ else d₂ ⟨x.val - m, by omega⟩) := by
  ext x y
  obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective x <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective y <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      blockDirectSum_apply_castAdd_castAdd, blockDirectSum_apply_castAdd_natAdd,
      blockDirectSum_apply_natAdd_castAdd, blockDirectSum_apply_natAdd_natAdd]
  · by_cases hab : a = b
    · subst hab; simp [a.isLt]
    · simp [hab, Fin.castAdd_inj]
  · simp [show Fin.castAdd n a ≠ Fin.natAdd m b from
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
  · simp [show Fin.natAdd m a ≠ Fin.castAdd n b from
      fun h ↦ by have := congrArg Fin.val h; simp at this; omega]
  · by_cases hab : a = b
    · subst hab; simp [show ¬ (m + (a : ℕ) < m) by omega]
    · simp [hab, show Fin.natAdd m a ≠ Fin.natAdd m b from
        fun h ↦ hab (Fin.ext (by have := congrArg Fin.val h; simp at this; omega))]

private lemma reindex_diagonal_red {m n : ℕ} {R : Type*} [Semiring R]
    (e : Fin m ≃ Fin n) (d : Fin m → R) :
    (Matrix.diagonal d).reindex e e = Matrix.diagonal (d ∘ e.symm) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.reindex_apply, Matrix.submatrix_apply, h]

private lemma scalar_eq_diagonal_red {n : ℕ} {R : Type*} [Semiring R] (c : R) :
    Matrix.scalar (Fin n) c = Matrix.diagonal (fun _ : Fin n ↦ c) := by
  ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]

private lemma sourour_two_commutators_of_diag {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    {A : SL(n, F)} (hns : (A : Matrix (Fin n) (Fin n) F) ∉ Set.range (Matrix.scalar (Fin n)))
    {d : Fin n → F} (hinj : Function.Injective d) (hd0 : ∀ i, d i ≠ 0)
    (hprod : ∏ i, d i * d i = (A : Matrix (Fin n) (Fin n) F).det)
    (hdiag : IsProdAtMostCommutators 2 1 (Matrix.diagonal d)) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) := by
  obtain ⟨B, C, hBC, ⟨U, hUtri, hUdiag, hBsim⟩, ⟨V, hVtri, hVdiag, hCsim⟩⟩ :=
    Matrix.sourour_factorization hn hns hd0 hd0 hprod
  have hBs := Matrix.isSimilar_diagonal_of_isSimilar_upperTriangular_injective
    hBsim hUtri hUdiag hinj
  have hCs := Matrix.isSimilar_diagonal_of_isSimilar_upperTriangular_injective
    hCsim hVtri hVdiag hinj
  rw [hBC]
  exact isProdAtMostCommutators_mul
    (isProdAtMostCommutators_of_isSimilar hBs.symm hdiag)
    (isProdAtMostCommutators_of_isSimilar hCs.symm hdiag)

/-- **Proposition `mainlem2`**: under the sharp field-size condition for `char(F) = 2`,
`char(F) ≠ 2` with `-1 ∉ F^2`, or `char(F) ≠ 2` with `-1 ∈ F^2`, every nonscalar matrix in
`SL_n(F)` is a product of at most two commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_not_scalar_of_card_cond {n : ℕ} {F : Type*} [Field F]
    {A : SL(n, F)} (hns : (A : Matrix (Fin n) (Fin n) F) ∉ Set.range (Matrix.scalar (Fin n)))
    (hcard :
      ((2 : F) = 0 ∧ ((2 * (n / 2) + 2 : ℕ) : ℕ∞) ≤ ENat.card F) ∨
      ((2 : F) ≠ 0 ∧ (∀ α : F, (-1 : F) ≠ α ^ 2) ∧
        ((4 * (n / 2) + 3 : ℕ) : ℕ∞) ≤ ENat.card F) ∨
      ((2 : F) ≠ 0 ∧ (∃ α : F, (-1 : F) = α ^ 2) ∧
        ((4 * (n / 2) + 5 : ℕ) : ℕ∞) ≤ ENat.card F)) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) := by
  have hn : 2 ≤ n := two_le_of_notMem_range_scalar hns
  let k : ℕ := n / 2
  let T : Set F := nonzeroSquares F \ squarePairExcSet F
  have h2k_le : ((2 * k : ℕ) : ℕ∞) ≤ T.encard := by
    rcases finite_or_infinite F with hfin | hinf
    · obtain ⟨m, ⟨α', _, hinj', hrange'⟩, h1, h2', h3'⟩ :=
        exists_distinct_squarePairs_of_finite (F := F)
      let := Fintype.ofFinite F
      have hTcard_eq : T.encard = ((2 * m : ℕ) : ℕ∞) := by
        change (nonzeroSquares F \ squarePairExcSet F).encard = _
        rw [← hrange', hinj'.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_bool, mul_comm]
      have hFcard : ENat.card F = (Nat.card F : ℕ∞) := by
        rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]
      have hkm : k ≤ m := by
        rcases hcard with ⟨hc, hle⟩ | ⟨hc, hnsq, hle⟩ | ⟨hc, hsq, hle⟩
        · have hle' : 2 * k + 2 ≤ Nat.card F := Nat.cast_le.mp (hFcard ▸ hle)
          have := (h1 hc).1; omega
        · have hle' : 4 * k + 3 ≤ Nat.card F := Nat.cast_le.mp (hFcard ▸ hle)
          have hnot : (-1 : F) ∉ nonzeroSquares F := fun hm ↦ by
            obtain ⟨a, _, ha⟩ := mem_nonzeroSquares_iff.mp hm; exact hnsq a ha
          have := (h2' hc hnot).1; omega
        · have hle' : 4 * k + 5 ≤ Nat.card F := Nat.cast_le.mp (hFcard ▸ hle)
          obtain ⟨a, ha⟩ := hsq
          have ha0 : a ≠ 0 := fun h ↦ by
            rw [h, sq, mul_zero] at ha; exact one_ne_zero (by linear_combination -ha)
          have := (h3' hc (mem_nonzeroSquares_iff.mpr ⟨a, ha0, ha⟩)).1; omega
      rw [hTcard_eq]; exact Nat.cast_le.mpr (by omega)
    · rw [sdiff_squarePairExcSet_infinite.encard_eq]; exact le_top
  obtain ⟨α, hαT, hinj⟩ := exists_distinct_squarePairs_of_le h2k_le
  let e2 : (Σ _ : Fin k, Fin 2) ≃ Fin (k * 2) := finSigmaFinEquiv.trans (finCongr (by simp))
  let d_even : Fin (k * 2) → F := fun x ↦
    if (e2.symm x).2 = 0 then α (e2.symm x).1 else (α (e2.symm x).1)⁻¹
  have hd_even_mem : ∀ x, d_even x ∈ T := fun x ↦ by
    dsimp only [d_even]; split_ifs
    · exact hαT _
    · exact mem_sdiff_squarePairExcSet_inv_iff.mp (hαT _)
  have hd_even_ne0 : ∀ x, d_even x ≠ 0 := fun x ↦
    (ne_of_mem_sdiff_squarePairExcSet (hd_even_mem x)).2.1
  have hd_even_inj : Function.Injective d_even := by
    intro x y hxy
    have hval (z : Fin (k * 2)) : (if decide ((e2.symm z).2 = 0) then α (e2.symm z).1
        else (α (e2.symm z).1)⁻¹) = d_even z := by
      by_cases h : (e2.symm z).2 = 0 <;> simp [d_even, h]
    have hp : ((e2.symm x).1, decide ((e2.symm x).2 = 0)) =
        ((e2.symm y).1, decide ((e2.symm y).2 = 0)) :=
      hinj (by dsimp only; rw [hval x, hval y, hxy])
    simp only [Prod.mk.injEq, decide_eq_decide] at hp
    exact e2.symm.injective (Sigma.ext hp.1 (heq_of_eq (Fin.ext (by
      have hx2 := (e2.symm x).2.isLt; have hy2 := (e2.symm y).2.isLt
      have h00 := hp.2; simp only [Fin.ext_iff, Fin.val_zero] at h00; omega))))
  have hd_even_prod : ∏ x : Fin (k * 2), d_even x = 1 := by
    rw [← Fintype.prod_equiv e2 (fun p ↦ if p.2 = 0 then α p.1 else (α p.1)⁻¹) d_even
      (fun p ↦ by simp [d_even]), Fintype.prod_sigma]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rw [Fin.prod_univ_two]
    simp [mul_inv_cancel₀ (ne_of_mem_sdiff_squarePairExcSet (hαT i)).2.1]
  have hdiag_even_eq : Matrix.diagonal d_even =
      blockDiagConst k 2 (fun i ↦ Matrix.diagonal ![α i, (α i)⁻¹]) := by
    rw [blockDiagConst_fin_two_diagonal_red]
    congr 1; funext x; obtain ⟨⟨p, a⟩, rfl⟩ := e2.surjective x
    have hval : (e2 ⟨p, a⟩).val = p.val * 2 + a.val := by
      simp [e2, finSigmaFinEquiv_apply, smul_eq_mul]
    rw [show (⟨(e2 ⟨p, a⟩).val / 2, Nat.div_lt_of_lt_mul (mul_comm k 2 ▸
          (e2 ⟨p, a⟩).isLt)⟩ : Fin k) = p from Fin.ext (by dsimp; rw [hval]; omega),
      show (⟨(e2 ⟨p, a⟩).val % 2, Nat.mod_lt _ (by decide)⟩ : Fin 2) = a from
        Fin.ext (by dsimp; rw [hval]; omega)]
    dsimp only [d_even]; rw [e2.symm_apply_apply]; fin_cases a <;> simp
  have hcomm_even : IsProdAtMostCommutators 2 1 (Matrix.diagonal d_even) := by
    rw [hdiag_even_eq]
    refine isProdAtMostCommutators_blockDiagConst _ fun i ↦ isProdAtMostCommutators_one_of_comm ?_
    obtain ⟨_, h0, h1, hn1⟩ := ne_of_mem_sdiff_squarePairExcSet (hαT i)
    obtain ⟨b, _, hb⟩ := mem_nonzeroSquares_iff.mp (hαT i).1
    exact (isUnipotentCommutator_two_diagonal_fin_two_iff h0 h1 hn1).mpr ⟨b, hb⟩
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · let e : Fin (k * 2) ≃ Fin (m + m) := finCongr (by omega)
    let d : Fin (m + m) → F := d_even ∘ e.symm
    have hprod_d :
        ∏ i : Fin (m + m), d i * d i = (A : Matrix (Fin (m + m)) (Fin (m + m)) F).det := by
      rw [A.det_coe, Finset.prod_mul_distrib,
        Fintype.prod_equiv e.symm d d_even (fun _ ↦ rfl), hd_even_prod, one_mul]
    exact sourour_two_commutators_of_diag hn hns (hd_even_inj.comp e.symm.injective)
      (fun i ↦ hd_even_ne0 (e.symm i)) hprod_d <| by
      rw [show Matrix.diagonal d = (Matrix.diagonal d_even).reindex e e from
        (reindex_diagonal_red e d_even).symm]
      exact isProdAtMostCommutators_reindex e hcomm_even
  · let d_odd : Fin (k * 2 + 1) → F := fun x ↦
      if h : x.val < k * 2 then d_even ⟨x.val, h⟩ else 1
    have hd_odd_inj : Function.Injective d_odd := by
      intro x y hxy; dsimp only [d_odd] at hxy
      split_ifs at hxy with hx hy hy
      · exact Fin.ext (by simpa using congrArg Fin.val (hd_even_inj hxy))
      · exact False.elim ((ne_of_mem_sdiff_squarePairExcSet (hd_even_mem _)).2.2.1 hxy)
      · exact False.elim ((ne_of_mem_sdiff_squarePairExcSet (hd_even_mem _)).2.2.1 hxy.symm)
      · exact Fin.ext (by have := x.isLt; have := y.isLt; omega)
    have hd_odd_diag : Matrix.diagonal d_odd =
        blockDirectSum (Matrix.diagonal d_even) (1 : Matrix (Fin 1) (Fin 1) F) := by
      rw [← Matrix.diagonal_one (n := Fin 1), blockDirectSum_diagonal_red]
    have hd_odd_prod : ∏ x : Fin (k * 2 + 1), d_odd x = 1 := by
      rw [← Matrix.det_diagonal, hd_odd_diag, blockDirectSum_det, Matrix.det_diagonal,
        hd_even_prod, Matrix.det_one, mul_one]
    let e : Fin (k * 2 + 1) ≃ Fin (2 * m + 1) := finCongr (by omega)
    let d : Fin (2 * m + 1) → F := d_odd ∘ e.symm
    have hprod_d : ∏ i : Fin (2 * m + 1), d i * d i =
        (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) F).det := by
      rw [A.det_coe, Finset.prod_mul_distrib,
        Fintype.prod_equiv e.symm d d_odd (fun _ ↦ rfl), hd_odd_prod, one_mul]
    exact sourour_two_commutators_of_diag hn hns (hd_odd_inj.comp e.symm.injective)
      (fun i ↦ by
        dsimp [d, d_odd]; split_ifs
        · exact hd_even_ne0 _
        · exact one_ne_zero)
      hprod_d <| by
      rw [show Matrix.diagonal d = (Matrix.diagonal d_odd).reindex e e from
        (reindex_diagonal_red e d_odd).symm, hd_odd_diag]
      exact isProdAtMostCommutators_reindex e
        (isProdAtMostCommutators_blockDirectSum_one_right hcomm_even)

/-- Corollary of `mainlem2`: if `|F| ≥ 4⌊n/2⌋ + 5`, then every nonscalar matrix in `SL_n(F)` is
a product of at most two commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_not_scalar_of_four_mul_card {n : ℕ} {F : Type*} [Field F]
    {A : SL(n, F)} (hcard : ((4 * (n / 2) + 5 : ℕ) : ℕ∞) ≤ ENat.card F)
    (hns : (A : Matrix (Fin n) (Fin n) F) ∉ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) := by
  refine isProdAtMostCommutators_two_of_not_scalar_of_card_cond hns ?_
  by_cases hchar : (2 : F) = 0
  · exact Or.inl ⟨hchar, le_trans (Nat.cast_le.mpr (by omega)) hcard⟩
  · by_cases hsq : ∃ α : F, (-1 : F) = α ^ 2
    · exact Or.inr (Or.inr ⟨hchar, hsq, hcard⟩)
    · push Not at hsq
      exact Or.inr (Or.inl ⟨hchar, hsq, le_trans (Nat.cast_le.mpr (by omega)) hcard⟩)

end NonscalarReduction

/-! ### 3. Even-dimensional scalar matrices when `|F| > 2n + 1` (`lem:scalars`) -/

section ScalarReduction

private lemma exists_pow_two_mul_ne_one_of_lt_card {n : ℕ} (hn : 2 ≤ n) {F : Type*} [Field F]
    (hcard : ((2 * n + 1 : ℕ) : ℕ∞) < ENat.card F) :
    ∃ a : F, a ≠ 0 ∧ a ^ (2 * n) ≠ 1 := by
  classical
  let p : Polynomial F := Polynomial.X ^ (2 * n) - Polynomial.C 1
  have hp_deg : 0 < ((Polynomial.X : Polynomial F) ^ (2 * n)).degree := by
    rw [Polynomial.degree_X_pow]; exact Nat.cast_pos.mpr (by omega)
  let S : Finset F := insert 0 p.roots.toFinset
  have hroots : Multiset.card p.roots ≤ 2 * n :=
    Polynomial.card_roots_X_pow_sub_C (R := F) (by omega : 0 < 2 * n) (1 : F)
  have hScard : (S : Set F).encard ≤ ((2 * n + 1 : ℕ) : ℕ∞) := by
    rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le]
    have h1 : S.card ≤ p.roots.toFinset.card + 1 := Finset.card_insert_le 0 p.roots.toFinset
    have h2 := Multiset.toFinset_card_le p.roots
    omega
  have hSne : (S : Set F) ≠ Set.univ := fun huniv ↦ by
    have hlt : (S : Set F).encard < ENat.card F := lt_of_le_of_lt hScard hcard
    rw [huniv, Set.encard_univ] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a, haS⟩ : ∃ a : F, a ∉ S := by
    by_contra! hall; exact hSne (Set.eq_univ_iff_forall.mpr hall)
  refine ⟨a, fun h ↦ haS (h ▸ Finset.mem_insert_self 0 _), fun heq ↦ haS ?_⟩
  exact Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr
    ((Polynomial.mem_roots_sub_C hp_deg).mpr (by simpa using heq)))

private def permB (k : ℕ) (x : Fin (k * 2)) : Fin (k * 2) :=
  if _ : x.val % 2 = 0 then x else ⟨2 * (k - 1 - x.val / 2) + 1, by have := x.isLt; omega⟩

private lemma permB_involutive (k : ℕ) : Function.Involutive (permB k) := fun x ↦ by
  have hx := x.isLt; by_cases h0 : x.val % 2 = 0
  · simp [permB, h0]
  · simp only [permB, h0, ↓reduceDIte, show (2 * (k - 1 - x.val / 2) + 1) % 2 ≠ 0 by omega]
    ext; dsimp only; omega

private def permC (k : ℕ) (x : Fin (k * 2)) : Fin (k * 2) :=
  if _ : x.val % 2 = 0 then x
  else if _ : x.val / 2 = 0 then x
  else ⟨2 * (k - x.val / 2) + 1, by have := x.isLt; omega⟩

private lemma permC_involutive (k : ℕ) : Function.Involutive (permC k) := fun x ↦ by
  have hx := x.isLt; by_cases h0 : x.val % 2 = 0
  · simp [permC, h0]
  · by_cases h1 : x.val / 2 = 0
    · simp [permC, h0, h1]
    · simp only [permC, h0, h1, ↓reduceDIte, show (2 * (k - x.val / 2) + 1) % 2 ≠ 0 by omega,
        show (2 * (k - x.val / 2) + 1) / 2 ≠ 0 by omega]
      ext; dsimp only; omega

private lemma blockDiagConst_smul_diag_two {k : ℕ} {F : Type*} [Field F]
    (c : Fin k → F) (a b : F) :
    blockDiagConst k 2 (fun i ↦ c i • Matrix.diagonal ![a, b]) =
      Matrix.diagonal (fun x : Fin (k * 2) ↦
        c ⟨x.val / 2, Nat.div_lt_of_lt_mul (mul_comm k 2 ▸ x.isLt)⟩ *
          if x.val % 2 = 0 then a else b) := by
  have heq : (fun i : Fin k ↦ c i • Matrix.diagonal ![a, b]) =
      fun i : Fin k ↦ Matrix.diagonal ![c i * a, c i * b] := by
    funext i; ext r s; by_cases hrs : r = s <;> fin_cases r <;> fin_cases s <;> simp
  rw [heq, blockDiagConst_fin_two_diagonal_red]
  congr 1; funext x; rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm <;> simp [hm]

private lemma blockDiagConst_fin_two_inv_pair {k : ℕ} {F : Type*} [Field F] (w : Fin k → F) :
    blockDiagConst k 2 (fun i ↦ Matrix.diagonal ![w i, (w i)⁻¹]) =
      Matrix.diagonal (fun x : Fin (k * 2) ↦ if x.val % 2 = 0 then
        w ⟨x.val / 2, Nat.div_lt_of_lt_mul (mul_comm k 2 ▸ x.isLt)⟩
        else (w ⟨x.val / 2, Nat.div_lt_of_lt_mul (mul_comm k 2 ▸ x.isLt)⟩)⁻¹) := by
  rw [blockDiagConst_fin_two_diagonal_red]; congr 1; funext x
  rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm <;> simp [hm]

private lemma even_scalar_two_factors {n : ℕ} (hn : 2 ≤ n) (heven : Even n) {F : Type*} [Field F]
    (hcard : ((2 * n + 1 : ℕ) : ℕ∞) < ENat.card F) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 3 (A : Matrix (Fin n) (Fin n) F) ∧
      (IsAlgClosed F → IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F)) := by
  obtain ⟨lam, hlam⟩ := hscal
  have hpow : lam ^ n = 1 := by
    have hdet := A.det_coe
    rwa [← hlam, scalar_eq_diagonal_red, Matrix.det_diagonal, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hdet
  have hlam0 : lam ≠ 0 := fun h ↦ by rw [h, zero_pow (by omega)] at hpow; exact zero_ne_one hpow
  obtain ⟨k, hk⟩ := heven; have hkn : k * 2 = n := by omega
  obtain ⟨a, ha0, ha2n⟩ := exists_pow_two_mul_ne_one_of_lt_card hn hcard
  have ha2_ne0 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  let D : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![a ^ 2, (a ^ 2)⁻¹]
  let Dinv : Matrix (Fin 2) (Fin 2) F := Matrix.diagonal ![(a ^ 2)⁻¹, a ^ 2]
  have hDD : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext j; fin_cases j <;> simp [mul_inv_cancel₀ ha2_ne0, inv_mul_cancel₀ ha2_ne0]
  let B := blockDiagConst k 2 (fun i : Fin k ↦ lam ^ (2 * i.val + 1) • D)
  let C := blockDiagConst k 2 (fun i : Fin k ↦ lam ^ (n - 2 * i.val) • Dinv)
  have hBC_prod : B * C = Matrix.scalar (Fin (k * 2)) lam := by
    have hblk : (fun i : Fin k ↦
        (lam ^ (2 * i.val + 1) • D) * (lam ^ (n - 2 * i.val) • Dinv)) =
        fun _ ↦ Matrix.scalar (Fin 2) lam := by
      funext i
      rw [smul_mul_smul_comm, hDD, ← pow_add,
        show 2 * i.val + 1 + (n - 2 * i.val) = n + 1 by omega, pow_succ, hpow, one_mul]
      ext r s; by_cases hrs : r = s <;> simp [Matrix.scalar_apply, hrs]
    have hsc : blockDiagConst k 2 (fun _ : Fin k ↦ Matrix.scalar (Fin 2) lam) =
        Matrix.scalar (Fin (k * 2)) lam := by
      rw [show (fun _ : Fin k ↦ Matrix.scalar (Fin 2) lam) =
          fun _ ↦ lam • Matrix.diagonal ![(1 : F), 1] from funext fun _ ↦ by
            ext p q; fin_cases p <;> fin_cases q <;> simp [Matrix.scalar_apply],
        blockDiagConst_smul_diag_two]
      ext p q; by_cases hpq : p = q <;> simp [Matrix.scalar_apply, hpq]
    dsimp only [B, C]; rw [← blockDiagConst_mul, hblk, hsc]
  let v : Fin k → F := fun i ↦ lam ^ (2 * i.val + 1) * a ^ 2
  let u : Fin k → F := fun i ↦ lam ^ (n - 2 * i.val) * (a ^ 2)⁻¹
  have hv_ne0 : ∀ i, v i ≠ 0 := fun i ↦ mul_ne_zero (pow_ne_zero _ hlam0) ha2_ne0
  have hv_pow : ∀ i, (v i) ^ n = a ^ (2 * n) := fun i ↦ by
    dsimp only [v]; rw [mul_pow, ← pow_mul, mul_comm (2 * i.val + 1) n, pow_mul, hpow,
      one_pow, one_mul, ← pow_mul, mul_comm 2 n]
  have hv_ne1 : ∀ i, v i ≠ 1 := fun i h ↦ ha2n <| by rw [← hv_pow i, h, one_pow]
  have hv_nen1 : ∀ i, v i ≠ -1 := fun i h ↦ ha2n <| by
    rw [← hv_pow i, h, hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hu_ne0 : ∀ i, u i ≠ 0 := fun i ↦ mul_ne_zero (pow_ne_zero _ hlam0) (inv_ne_zero ha2_ne0)
  have hu_pow : ∀ i, (u i) ^ n = (a ^ (2 * n))⁻¹ := fun i ↦ by
    dsimp only [u]; rw [mul_pow, ← pow_mul, mul_comm (n - 2 * i.val) n, pow_mul, hpow,
      one_pow, one_mul, inv_pow, ← pow_mul, mul_comm 2 n]
  have hu_ne1 : ∀ i, u i ≠ 1 := fun i h ↦ ha2n <| by
    have hinv : (a ^ (2 * n))⁻¹ = 1 := by rw [← hu_pow i, h, one_pow]
    rw [← inv_inv (a ^ (2 * n)), hinv, inv_one]
  have hu_nen1 : ∀ i, u i ≠ -1 := fun i h ↦ ha2n <| by
    have hinv : (a ^ (2 * n))⁻¹ = 1 := by
      rw [← hu_pow i, h, hk, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [← inv_inv (a ^ (2 * n)), hinv, inv_one]
  have hu_sq : ∀ i, ∃ b : F, u i = b ^ 2 := fun i ↦ ⟨lam ^ (k - i.val) * a⁻¹, by
    dsimp only [u]; rw [mul_pow, ← pow_mul, inv_pow, show (k - i.val) * 2 = n - 2 * i.val by omega]⟩
  let πB : Equiv.Perm (Fin (k * 2)) := (permB_involutive k).toPerm
  let πC : Equiv.Perm (Fin (k * 2)) := (permC_involutive k).toPerm
  have hB_re : B.reindex πB πB =
      blockDiagConst k 2 (fun i ↦ Matrix.diagonal ![v i, (v i)⁻¹]) := by
    rw [show B = _ from blockDiagConst_smul_diag_two (fun i ↦ lam ^ (2 * i.val + 1)) (a ^ 2)
      ((a ^ 2)⁻¹), blockDiagConst_fin_two_inv_pair v, reindex_diagonal_red]
    congr 1; funext x; dsimp only [Function.comp_apply]
    rw [show πB.symm x = permB k x from rfl]
    rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm
    · simp only [permB, hm, ↓reduceDIte, ↓reduceIte]; rfl
    · have hm' : x.val % 2 ≠ 0 := by omega
      have hmod1 : (2 * (k - 1 - x.val / 2) + 1) % 2 = 1 := by omega
      have hdiv1 : (2 * (k - 1 - x.val / 2) + 1) / 2 = k - 1 - x.val / 2 := by omega
      simp only [permB, hm', ↓reduceDIte, hmod1, one_ne_zero, ↓reduceIte, hdiv1]; dsimp only [v]
      have hprod1 : lam ^ (2 * (x.val / 2) + 1) * lam ^ (2 * (k - 1 - x.val / 2) + 1) = 1 := by
        rw [← pow_add, show 2 * (x.val / 2) + 1 + (2 * (k - 1 - x.val / 2) + 1) = n by
          have := x.isLt; omega, hpow]
      rw [mul_inv, eq_inv_of_mul_eq_one_right hprod1, mul_comm]
  have hC_re : C.reindex πC πC =
      blockDiagConst k 2 (fun i ↦ Matrix.diagonal ![u i, (u i)⁻¹]) := by
    rw [show C = _ from blockDiagConst_smul_diag_two (fun i ↦ lam ^ (n - 2 * i.val)) ((a ^ 2)⁻¹)
      (a ^ 2), blockDiagConst_fin_two_inv_pair u, reindex_diagonal_red]
    congr 1; funext x; dsimp only [Function.comp_apply]
    rw [show πC.symm x = permC k x from rfl]
    rcases Nat.mod_two_eq_zero_or_one x.val with hm | hm
    · simp only [permC, hm, ↓reduceDIte, ↓reduceIte]; rfl
    · have hm' : x.val % 2 ≠ 0 := by omega
      by_cases hdiv0 : x.val / 2 = 0
      · simp only [permC, hdiv0, ↓reduceDIte, one_ne_zero, ↓reduceIte, hm]
        dsimp only [u]; simp [hpow]
      · have hmod1 : (2 * (k - x.val / 2) + 1) % 2 = 1 := by omega
        have hdiv1 : (2 * (k - x.val / 2) + 1) / 2 = k - x.val / 2 := by omega
        simp only [permC, hm', hdiv0, ↓reduceDIte, hmod1, one_ne_zero, ↓reduceIte, hdiv1]
        dsimp only [u]
        have hprod1 : lam ^ (n - 2 * (x.val / 2)) * lam ^ (n - 2 * (k - x.val / 2)) = 1 := by
          rw [← pow_add, show n - 2 * (x.val / 2) + (n - 2 * (k - x.val / 2)) = n by
            have := x.isLt; omega, hpow]
        rw [mul_inv, inv_inv, eq_inv_of_mul_eq_one_right hprod1, mul_comm]
  have hC_comm : IsProdAtMostCommutators 2 1 C := by
    have hCre : IsProdAtMostCommutators 2 1 (C.reindex πC πC) := by
      rw [hC_re]
      exact isProdAtMostCommutators_blockDiagConst _ fun i ↦ isProdAtMostCommutators_one_of_comm
        ((isUnipotentCommutator_two_diagonal_fin_two_iff
          (hu_ne0 i) (hu_ne1 i) (hu_nen1 i)).mpr (hu_sq i))
    simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using
      isProdAtMostCommutators_reindex πC.symm hCre
  have hre_A : (Matrix.scalar (Fin (k * 2)) lam).reindex (finCongr hkn) (finCongr hkn) =
      (A : Matrix (Fin n) (Fin n) F) := by
    rw [← hlam]; ext i j; by_cases h : i = j <;> simp [Matrix.scalar_apply, h]
  refine ⟨?_, ?_⟩
  · have h5n : 5 ≤ 2 * n + 1 := by omega
    have h4 : (4 : ℕ∞) ≤ ENat.card F :=
      le_trans (by decide : (4 : ℕ∞) ≤ 5) (lt_of_le_of_lt (Nat.cast_le.mpr h5n) hcard).le
    have hB_comm : IsProdAtMostCommutators 2 2 B := by
      have hBre : IsProdAtMostCommutators 2 2 (B.reindex πB πB) := by
        rw [hB_re]
        refine isProdAtMostCommutators_blockDiagConst _ fun i ↦ ?_
        let M : SL(2, F) := ⟨Matrix.diagonal ![v i, (v i)⁻¹], by
          rw [Matrix.det_diagonal, Fin.prod_univ_two]; simp [mul_inv_cancel₀ (hv_ne0 i)]⟩
        have hMns : (M : Matrix (Fin 2) (Fin 2) F) ∉ Set.range (Matrix.scalar (Fin 2)) := by
          rintro ⟨c, hc⟩
          have h00 := congrFun (congrFun hc 0) 0; have h11 := congrFun (congrFun hc 1) 1
          simp only [M, Matrix.scalar_apply, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
            Matrix.cons_val_one] at h00 h11
          have hsq1 : (v i - 1) * (v i + 1) = 0 := by
            linear_combination v i * (h00.symm.trans h11) + mul_inv_cancel₀ (hv_ne0 i)
          rcases mul_eq_zero.mp hsq1 with h1 | hn1
          · exact hv_ne1 i (sub_eq_zero.mp h1)
          · exact hv_nen1 i (eq_neg_of_add_eq_zero_left hn1)
        exact isProdAtMostCommutators_two_of_not_scalar h4 hMns
      simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using
        isProdAtMostCommutators_reindex πB.symm hBre
    rw [← hre_A, ← hBC_prod]
    exact isProdAtMostCommutators_reindex (finCongr hkn)
      (isProdAtMostCommutators_mul hB_comm hC_comm)
  · intro halg
    have hB_comm : IsProdAtMostCommutators 2 1 B := by
      have hBre : IsProdAtMostCommutators 2 1 (B.reindex πB πB) := by
        rw [hB_re]
        refine isProdAtMostCommutators_blockDiagConst _ fun i ↦
          isProdAtMostCommutators_one_of_comm ?_
        have hsq : ∃ r : F, v i = r ^ 2 := by
          let q : Polynomial F := Polynomial.X ^ 2 - Polynomial.C (v i)
          have hdeg : q.degree ≠ 0 := by
            rw [Polynomial.degree_X_pow_sub_C (by decide : 0 < 2) (v i)]; decide
          obtain ⟨r, hr⟩ := IsAlgClosed.exists_root q hdeg
          exact ⟨r, (sub_eq_zero.mp (by simpa [q] using hr)).symm⟩
        exact (isUnipotentCommutator_two_diagonal_fin_two_iff
          (hv_ne0 i) (hv_ne1 i) (hv_nen1 i)).mpr hsq
      simpa [Matrix.reindex_apply, Matrix.submatrix_submatrix] using
        isProdAtMostCommutators_reindex πB.symm hBre
    rw [← hre_A, ← hBC_prod]
    exact isProdAtMostCommutators_reindex (finCongr hkn)
      (isProdAtMostCommutators_mul hB_comm hC_comm)

/-- **Proposition `lem:scalars`**: if `n` is even and `|F| > 2n + 1`, then every scalar matrix
in `SL_n(F)` is a product of at most three commutators of `U_2`-matrices, and at most two if `F`
is algebraically closed. -/
theorem sl_scalar_even_isProdAtMostCommutators_of_lt_card {n : ℕ} (heven : Even n)
    {F : Type*} [Field F] (hcard : ((2 * n + 1 : ℕ) : ℕ∞) < ENat.card F) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 3 (A : Matrix (Fin n) (Fin n) F) ∧
      (IsAlgClosed F → IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · rw [show (A : Matrix (Fin 0) (Fin 0) F) = 1 from Subsingleton.elim _ _]
    exact ⟨one_isProdAtMostCommutators 2 3, fun _ ↦ one_isProdAtMostCommutators 2 2⟩
  · obtain ⟨k, hk⟩ := heven; exact even_scalar_two_factors (by omega) ⟨k, hk⟩ hcard hscal

/-- General-field scalar bound from `lem:scalars`: if `n` is even and `2 * n + 1 < |F|`, then every
scalar matrix in `SL_n(F)` is a product of at most three commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_three_of_scalar_of_even_of_lt_card {n : ℕ} (heven : Even n)
    {F : Type*} [Field F] (hcard : ((2 * n + 1 : ℕ) : ℕ∞) < ENat.card F) {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 3 (A : Matrix (Fin n) (Fin n) F) :=
  (sl_scalar_even_isProdAtMostCommutators_of_lt_card heven hcard hscal).1

/-- Algebraically closed scalar bound from `lem:scalars`: if `n` is even and `F` is
algebraically closed, then every scalar matrix in `SL_n(F)` is a product of at most two
commutators of `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_scalar_of_even_of_isAlgClosed {n : ℕ} (heven : Even n)
    {F : Type*} [Field F] [IsAlgClosed F] {A : SL(n, F)}
    (hscal : (A : Matrix (Fin n) (Fin n) F) ∈ Set.range (Matrix.scalar (Fin n))) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) :=
  (sl_scalar_even_isProdAtMostCommutators_of_lt_card heven
    (by rw [ENat.card_eq_top_of_infinite]; exact WithTop.coe_lt_top _) hscal).2 inferInstance

end ScalarReduction

/-! ### 4. Main reduction theorems (`mainthm:char2`, `mainthm6`) -/

section MainReductions

private lemma sl_eq_one_of_le_one {n : ℕ} (hn : n ≤ 1) {F : Type*} [Field F] (A : SL(n, F)) :
    (A : Matrix (Fin n) (Fin n) F) = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact Subsingleton.elim _ _
  · ext i j; fin_cases i; fin_cases j; simpa [Matrix.det_fin_one] using A.det_coe

/-- **Theorem `mainthm:char2`**: if `char(F) = 2` and `|F| ≥ 2⌊n/2⌋ + 2`, then every matrix in
`SL_n(F)` is a product of at most two commutators of `U_2`-matrices and at most four
`U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_sl_of_char_two {n : ℕ} {F : Type*} [Field F]
    (hchar : (2 : F) = 0) (hcard : ((2 * (n / 2) + 2 : ℕ) : ℕ∞) ≤ ENat.card F) (A : SL(n, F)) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) ∧
      IsProdAtMostUnipotents 2 4 (A : Matrix (Fin n) (Fin n) F) := by
  have hcomm : IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) := by
    by_cases hn1 : n ≤ 1
    · rw [sl_eq_one_of_le_one hn1 A]; exact one_isProdAtMostCommutators 2 2
    · have hn : 2 ≤ n := by omega
      by_cases hns : (A : Matrix (Fin n) (Fin n) F) ∉ Set.range (Matrix.scalar (Fin n))
      · exact isProdAtMostCommutators_two_of_not_scalar_of_card_cond hns (Or.inl ⟨hchar, hcard⟩)
      · rw [not_not] at hns
        rcases Nat.even_or_odd n with heven | hodd
        · exact isProdAtMostCommutators_two_of_scalar_of_even_of_char_two hn heven hchar hns
        · exact isProdAtMostCommutators_two_of_scalar_of_odd hn hodd hns
  exact ⟨hcomm, isProdAtMostUnipotents_mul_two_of_isProdAtMostCommutators hcomm⟩

/-- **Theorem `mainthm6`**: if `|F| ≥ 4⌊n/2⌋ + 5`, then every matrix in `SL_n(F)` is a product
of at most three commutators of `U_2`-matrices and at most six `U_2`-matrices; moreover, if `F` is
algebraically closed, then every matrix in `SL_n(F)` is a product of at most two commutators of
`U_2`-matrices and at most four `U_2`-matrices. -/
theorem isProdAtMostCommutators_three_of_sl_of_four_mul_card {n : ℕ} {F : Type*} [Field F]
    (hcard : ((4 * (n / 2) + 5 : ℕ) : ℕ∞) ≤ ENat.card F) (A : SL(n, F)) :
    (IsProdAtMostCommutators 2 3 (A : Matrix (Fin n) (Fin n) F) ∧
      IsProdAtMostUnipotents 2 6 (A : Matrix (Fin n) (Fin n) F)) ∧
    (IsAlgClosed F →
      IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) ∧
      IsProdAtMostUnipotents 2 4 (A : Matrix (Fin n) (Fin n) F)) := by
  let pair {m : ℕ} {M : Matrix (Fin n) (Fin n) F} (h : IsProdAtMostCommutators 2 m M) :=
    (⟨h, isProdAtMostUnipotents_mul_two_of_isProdAtMostCommutators h⟩ :
      IsProdAtMostCommutators 2 m M ∧ IsProdAtMostUnipotents 2 (2 * m) M)
  by_cases hn1 : n ≤ 1
  · rw [sl_eq_one_of_le_one hn1 A]
    exact ⟨pair (one_isProdAtMostCommutators 2 3), fun _ ↦ pair (one_isProdAtMostCommutators 2 2)⟩
  · have hn : 2 ≤ n := by omega
    by_cases hns : (A : Matrix (Fin n) (Fin n) F) ∉ Set.range (Matrix.scalar (Fin n))
    · have h2 := isProdAtMostCommutators_two_of_not_scalar_of_four_mul_card hcard hns
      exact ⟨pair (isProdAtMostCommutators_mono (by decide : 2 ≤ 3) h2), fun _ ↦ pair h2⟩
    · rw [not_not] at hns
      rcases Nat.even_or_odd n with heven | hodd
      · obtain ⟨h3, halg⟩ := sl_scalar_even_isProdAtMostCommutators_of_lt_card heven
          (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hcard) hns
        exact ⟨pair h3, fun hF ↦ pair (halg hF)⟩
      · have h2 := isProdAtMostCommutators_two_of_scalar_of_odd hn hodd hns
        exact ⟨pair (isProdAtMostCommutators_mono (by decide : 2 ≤ 3) h2), fun _ ↦ pair h2⟩

/-- Corollary of `mainthm6`: over an algebraically closed field `F`, every matrix in `SL_n(F)` is
a product of at most two commutators of `U_2`-matrices and at most four `U_2`-matrices. -/
theorem isProdAtMostCommutators_two_of_sl_of_isAlgClosed {n : ℕ} {F : Type*} [Field F]
    [IsAlgClosed F] (A : SL(n, F)) :
    IsProdAtMostCommutators 2 2 (A : Matrix (Fin n) (Fin n) F) ∧
      IsProdAtMostUnipotents 2 4 (A : Matrix (Fin n) (Fin n) F) :=
  (isProdAtMostCommutators_three_of_sl_of_four_mul_card
    (by rw [ENat.card_eq_top_of_infinite]; exact le_top) A).2 inferInstance

end MainReductions

end Papers.arxiv_2409_13339
