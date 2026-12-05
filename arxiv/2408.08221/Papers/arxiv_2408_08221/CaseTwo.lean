module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Frankl, Andrey Kupavskii,
   "Intersection Problems and a Correlation Inequality for Integer Sequences", arXiv:2408.08221,
   https://arxiv.org/abs/2408.08221, DOI: https://doi.org/10.1137/24m168550x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.Katona
public import PaperLib.Combinatorics.SetFamily.SequenceIntersection
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2408_08221.Correlation
public import Papers.arxiv_2408_08221.Defs

import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.Basic
import Papers.arxiv_2408_08221.ClassicalBounds

/-!
# The Binary Case $s = 2$: Asymptotic Density, Frankl's Conjecture, and Katona Equivalence

This module formalizes Section 3 (*The case $s = 2$*, lines 189–214) of Peter Frankl and Andrey
Kupavskii (*Intersection Problems and a Correlation Inequality for Integer Sequences*,
`arXiv:2408.08221`, CC BY 4.0). All results are proved under standard Lean axioms.

- **Binary sequence intersection bridges**: equivalence between `IsWordTIntersecting ![t₁, t₂]`
  and `Finset.IsBinaryTIntersecting t₁ t₂`, the `(t₁, t₂)`-intersecting property of
  `Finset.franklBinaryFamily`, and `Finset.franklBinaryMax ≤ maxTupleTInterCard`.
- **Asymptotic extremal density (`pMax n 2 ![t₁, t₂] → 1 / 4`)**: the universal upper bound
  `pMax n 2 ![t₁, t₂] ≤ 1 / 4` from the `(1, 1)`-intersecting bound, single-block binary majority
  convergence to `1 / 2` via central binomial decay (`Real.centralBinomHalf`), product density
  convergence to `1 / 4` for disjoint growing blocks `X₁, X₂`, and `tendsto_pMax_two_atTop`.
- **Frankl's Binary Sequence Conjecture and maximizer structure**: reformulation of
  `Finset.FranklBinarySequenceConjectureAt n t₁ t₂` in terms of `maxTupleTInterCard`, together
  with an unconditional proof that `Finset.franklBinaryMax n t₁ t₂` is attained by disjoint
  blocks `X₁, X₂` satisfying `#X₁ % 2 = t₁ % 2`, `#X₂ % 2 = t₂ % 2`, and
  `#X₁ + #X₂ ∈ {n, n - 1}`.
- **Unconditional base cases and Katona equivalence**: exact values of `maxTupleTInterCard` for
  `n = t₁ + t₂` (`q = 0`), `n = t₁ + t₂ + 1` (`q = 1`), `(t₁, t₂) = (1, 1)`, and the equivalence
  and exact evaluation of the `(t, 0)` and `(0, t)` cases via Katona's theorem
  (`Finset.katonaBound`).

## Main declarations

- `Papers.arxiv_2408_08221.isWordTIntersecting_fin_two_iff_isBinaryTIntersecting`,
  `Papers.arxiv_2408_08221.isWordTIntersecting_franklBinaryFamily`,
  `Papers.arxiv_2408_08221.franklBinaryMax_le_maxTupleTInterCard`: bridges to
  `Finset.IsBinaryTIntersecting` and `Finset.franklBinaryMax`.
- `Papers.arxiv_2408_08221.pMax_two_le_one_fourth`,
  `Papers.arxiv_2408_08221.tendsto_card_binaryMajority_div_two_pow`,
  `Papers.arxiv_2408_08221.tendsto_card_franklBinaryFamily_div_two_pow`,
  `Papers.arxiv_2408_08221.tendsto_pMax_two_atTop`: asymptotic density `1 / 4` for `s = 2`.
- `Papers.arxiv_2408_08221.franklBinarySequenceConjectureAt_iff_maxTupleTInterCard`,
  `Papers.arxiv_2408_08221.card_le_franklBinaryMax_of_isWordTIntersecting`,
  `Papers.arxiv_2408_08221.exists_franklBinaryFamily_eq_franklBinaryMax_parity_sum`:
  Frankl's conjecture reformulation and unconditional maximizer parity/sum structure.
- `Papers.arxiv_2408_08221.maxTupleTInterCard_two_add_zero`,
  `Papers.arxiv_2408_08221.maxTupleTInterCard_two_add_one`,
  `Papers.arxiv_2408_08221.maxTupleTInterCard_two_one_one`: unconditional `q = 0`, `q = 1`,
  and `(1, 1)` extremal evaluations.
- `Papers.arxiv_2408_08221.forall_isWordTIntersecting_left_zero_le_iff_isTIntersecting`,
  `Papers.arxiv_2408_08221.forall_isWordTIntersecting_right_zero_le_iff_isTIntersecting`,
  `Papers.arxiv_2408_08221.card_le_katonaBound_of_isWordTIntersecting_left_zero`,
  `Papers.arxiv_2408_08221.maxTupleTInterCard_two_left_zero`,
  `Papers.arxiv_2408_08221.card_le_katonaBound_of_isWordTIntersecting_right_zero`,
  `Papers.arxiv_2408_08221.maxTupleTInterCard_two_right_zero`: equivalence of `(t, 0)` and
  `(0, t)` with Katona's theorem and exact `Finset.katonaBound` evaluations.
- `Papers.arxiv_2408_08221.exists_case_two_witness`: concrete witness on `Fin 4 → Fin 2`.

## Source correspondence

From `main.tex` (Section 3, *The case $s = 2$*, lines 189–214):

- Lines 192–201 (Claim `lim_{n → ∞} p(n, 2, (t₁, t₂)) = 1 / 4` and construction
  `\mathcal{K}(X₁, X₂, \vec{t})`): `pMax_two_le_one_fourth`,
  `tendsto_card_binaryMajority_div_two_pow`, `tendsto_card_franklBinaryFamily_div_two_pow`,
  `tendsto_pMax_two_atTop`.
- Lines 204–208 (Conjecture `\eqref{eq7}`):
  `franklBinarySequenceConjectureAt_iff_maxTupleTInterCard`,
  `card_le_franklBinaryMax_of_isWordTIntersecting`.
- Line 209 (maximizer parity `#Xᵢ ≡ tᵢ (mod 2)` and `#X₁ + #X₂ ∈ {n, n - 1}`):
  `exists_franklBinaryFamily_eq_franklBinaryMax_parity_sum`.
- Lines 209–211 (cases `min {t₁, t₂} = 1` at `(1, 1)` and `q = n - t₁ - t₂ ∈ {0, 1}`):
  `maxTupleTInterCard_two_one_one`, `maxTupleTInterCard_two_add_zero`,
  `maxTupleTInterCard_two_add_one`.
- Line 213 (equivalence of `(t, 0)` and `(0, t)` with Katona's theorem):
  `forall_isWordTIntersecting_left_zero_le_iff_isTIntersecting`,
  `forall_isWordTIntersecting_right_zero_le_iff_isTIntersecting`,
  `card_le_katonaBound_of_isWordTIntersecting_left_zero`, `maxTupleTInterCard_two_left_zero`,
  `card_le_katonaBound_of_isWordTIntersecting_right_zero`, `maxTupleTInterCard_two_right_zero`.

## Formalization Notes

In `main.tex` (Section 3, line 198, `arXiv:2408.08221`), the
proof of the asymptotic claim introduces blocks `X₁, X₂ ⊆ [n]` with `X₁ ∩ X₂ ≠ ∅` before stating
on line 200 that `|\mathcal{K}(X₁, X₂, \vec{t})| = (1 / 2 + o(1)) ^ 2 · 2 ^ n` as `n₁, n₂ → ∞`.
For independent coordinate majorities on `X₁` (for `0`) and `X₂` (for `1`) to factor with product
density `1 / 4`, the intended condition is `X₁ ∩ X₂ = ∅` (`Disjoint X₁ X₂`); when `X₁` and `X₂`
overlap heavily (for example `X₁ = X₂`), the two majority events on the shared coordinates are
negatively correlated and for `X₁ = X₂` with `t₁, t₂ ≥ 1` the family is empty (see
`README.md#formalization-notes` and `ErrataProofs.lean`). In
`tendsto_card_franklBinaryFamily_div_two_pow` and `Finset.franklBinaryMax`, `X₁ ∩ X₂ ≠ ∅` is
repaired to `Disjoint X₁ X₂`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08221

open Finset

/-! ### 1. Bridges to `Finset.IsBinaryTIntersecting` and `Finset.franklBinaryFamily` -/

section BinaryBridges

/-- For binary word families on `Fin n → Fin 2`, `IsWordTIntersecting ![t₁, t₂]` is equivalent to
`Finset.IsBinaryTIntersecting t₁ t₂`. -/
theorem isWordTIntersecting_fin_two_iff_isBinaryTIntersecting {n t₁ t₂ : ℕ}
    {ℱ : Finset (Fin n → Fin 2)} :
    IsWordTIntersecting ![t₁, t₂] (ℱ : Set (Fin n → Fin 2)) ↔
      Finset.IsBinaryTIntersecting t₁ t₂ ℱ := by
  rw [isWordTIntersecting_iff, Finset.isBinaryTIntersecting_iff]
  refine forall₂_congr fun y _ ↦ forall₂_congr fun z _ ↦ ?_
  rw [Fin.forall_fin_two]
  have hEq : ∀ a : Fin 2, coordLetterSet y a ∩ coordLetterSet z a =
      Finset.univ.filter fun i ↦ y i = a ∧ z i = a := fun a ↦ by
    ext i; simp [mem_coordLetterSet]
  simp [hEq]

/-- Every `Finset.franklBinaryFamily X₁ X₂ t₁ t₂` on `Fin n` is `![t₁, t₂]`-intersecting. -/
theorem isWordTIntersecting_franklBinaryFamily {n : ℕ} (X₁ X₂ : Finset (Fin n)) (t₁ t₂ : ℕ) :
    IsWordTIntersecting ![t₁, t₂]
      (Finset.franklBinaryFamily X₁ X₂ t₁ t₂ : Set (Fin n → Fin 2)) :=
  isWordTIntersecting_fin_two_iff_isBinaryTIntersecting.mpr
    (Finset.franklBinaryFamily_isBinaryTIntersecting X₁ X₂ t₁ t₂)

/-- `Finset.franklBinaryMax n t₁ t₂` is bounded above by `maxTupleTInterCard n 2 ![t₁, t₂]`. -/
theorem franklBinaryMax_le_maxTupleTInterCard (n t₁ t₂ : ℕ) :
    Finset.franklBinaryMax n t₁ t₂ ≤ maxTupleTInterCard n 2 ![t₁, t₂] := by
  obtain ⟨X₁, X₂, _, hmax⟩ := Finset.exists_franklBinaryFamily_eq_franklBinaryMax n t₁ t₂
  exact hmax ▸ card_le_maxTupleTInterCard (isWordTIntersecting_franklBinaryFamily X₁ X₂ t₁ t₂)

end BinaryBridges

/-! ### 2. Block-majority binomial sums and asymptotic density $1 / 4$ -/

section AsymptoticDensity

private def majBinomSum (m t : ℕ) : ℕ :=
  ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ m + t ≤ 2 * k), m.choose k

private lemma majBinomSum_eq_zero_of_lt {m t : ℕ} (h : m < t) : majBinomSum m t = 0 := by
  rw [majBinomSum, Finset.sum_eq_zero]
  intro k hk
  simp only [mem_filter, mem_range] at hk
  omega

private def blockMajFinset {α : Type*} [DecidableEq α] (X : Finset α) (t : ℕ) (c : Fin 2) :
    Finset (X → Fin 2) :=
  Finset.univ.filter fun w ↦ #X + t ≤ 2 * #(Finset.univ.filter fun j : X ↦ w j = c)

private lemma mem_blockMajFinset {α : Type*} [DecidableEq α] {X : Finset α} {t : ℕ} {c : Fin 2}
    {w : X → Fin 2} :
    w ∈ blockMajFinset X t c ↔ #X + t ≤ 2 * #(Finset.univ.filter fun j : X ↦ w j = c) := by
  rw [blockMajFinset, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ _, h⟩⟩

private lemma card_filter_letter_eq_majBinomSum {β : Type*} [Fintype β] [DecidableEq β]
    (t : ℕ) (c : Fin 2) :
    #((Finset.univ : Finset (β → Fin 2)).filter fun w ↦
      Fintype.card β + t ≤ 2 * #(Finset.univ.filter fun j : β ↦ w j = c)) =
      majBinomSum (Fintype.card β) t := by
  classical
  let c' : Fin 2 := if c = 0 then 1 else 0
  have hcc' : c' ≠ c := by fin_cases c <;> decide
  have hbij : #((Finset.univ : Finset (β → Fin 2)).filter fun w ↦
        Fintype.card β + t ≤ 2 * #(Finset.univ.filter fun j : β ↦ w j = c)) =
      #((Finset.univ : Finset (Finset β)).filter fun S ↦ Fintype.card β + t ≤ 2 * #S) := by
    refine Finset.card_bij (fun w _ ↦ Finset.univ.filter fun j : β ↦ w j = c)
      (fun w hw ↦ by simpa using (mem_filter.mp hw).2)
      (fun w₁ _ w₂ _ hEq ↦ funext fun j ↦ by
        have hj : (j ∈ Finset.univ.filter fun i ↦ w₁ i = c) ↔
            (j ∈ Finset.univ.filter fun i ↦ w₂ i = c) := by rw [hEq]
        simp only [mem_filter, mem_univ, true_and] at hj
        fin_cases c <;> rcases (by omega : w₁ j = 0 ∨ w₁ j = 1) with h1 | h1 <;>
          rcases (by omega : w₂ j = 0 ∨ w₂ j = 1) with h2 | h2 <;> simp_all)
      (fun S hS ↦ by
        let w : β → Fin 2 := fun j ↦ if j ∈ S then c else c'
        have hwS : (Finset.univ.filter fun j : β ↦ w j = c) = S := by
          ext j; by_cases hj : j ∈ S <;> simp [w, hj, hcc']
        exact ⟨w, mem_filter.mpr ⟨mem_univ _, by simpa [hwS] using (mem_filter.mp hS).2⟩, hwS⟩)
  rw [hbij]
  let R := (Finset.range (Fintype.card β + 1)).filter fun k ↦ Fintype.card β + t ≤ 2 * k
  rw [Finset.card_eq_sum_card_fiberwise (f := Finset.card) (t := R) fun S hS ↦ by
    have hcard : #S ≤ Fintype.card β := by simpa using S.card_le_univ
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (mem_filter.mp hS).2⟩]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_cond : Fintype.card β + t ≤ 2 * k := (mem_filter.mp hk).2
  have hpow : ((Finset.univ.filter fun S : Finset β ↦ Fintype.card β + t ≤ 2 * #S).filter
      fun S ↦ #S = k) = (Finset.univ : Finset β).powersetCard k := by
    ext S; simp only [mem_filter, mem_univ, mem_powersetCard, subset_univ, true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨by omega, h⟩⟩
  rw [hpow, Finset.card_powersetCard, Finset.card_univ]

private lemma card_blockMajFinset {α : Type*} [DecidableEq α] (X : Finset α) (t : ℕ) (c : Fin 2) :
    #(blockMajFinset X t c) = majBinomSum #X t := by
  rw [blockMajFinset, ← Fintype.card_coe X]
  exact card_filter_letter_eq_majBinomSum (β := X) t c

private lemma card_franklBinaryFamily_of_disjoint {α : Type*} [Fintype α]
    {X₁ X₂ : Finset α} (hdisj : Disjoint X₁ X₂) (t₁ t₂ : ℕ) :
    #(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) =
      majBinomSum #X₁ t₁ * majBinomSum #X₂ t₂ * 2 ^ (Fintype.card α - #X₁ - #X₂) := by
  classical
  have hflt : ∀ (X : Finset α) (y : α → Fin 2) (c : Fin 2),
      #(X.filter fun j ↦ y j = c) = #(Finset.univ.filter fun j : X ↦ y j.1 = c) :=
    fun X y c ↦ Finset.card_bij (fun j hj ↦ ⟨j, (mem_filter.mp hj).1⟩)
      (fun _ hj ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j hj ↦ ⟨j.1, mem_filter.mpr ⟨j.2, (mem_filter.mp hj).2⟩, rfl⟩)
  let P := blockMajFinset X₁ t₁ 0 ×ˢ
    (blockMajFinset X₂ t₂ 1 ×ˢ (Finset.univ : Finset (↥(X₁ ∪ X₂)ᶜ → Fin 2)))
  have hbij : #(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) = #P := by
    refine Finset.card_bij (fun y _ ↦ (fun j ↦ y j.1, fun j ↦ y j.1, fun j ↦ y j.1))
      (fun y hy ↦ ?_) (fun y₁ _ y₂ _ hEq ↦ funext fun i ↦ ?_) (fun p hp ↦ ?_)
    · rw [Finset.mem_franklBinaryFamily, hflt X₁ y 0, hflt X₂ y 1] at hy
      exact mem_product.mpr ⟨mem_blockMajFinset.mpr hy.1,
        mem_product.mpr ⟨mem_blockMajFinset.mpr hy.2, mem_univ _⟩⟩
    · have h1 := Prod.mk.inj hEq; have h2 := Prod.mk.inj h1.2
      by_cases hi₁ : i ∈ X₁
      · exact congr_fun h1.1 ⟨i, hi₁⟩
      · by_cases hi₂ : i ∈ X₂
        · exact congr_fun h2.1 ⟨i, hi₂⟩
        · exact congr_fun h2.2 ⟨i, mem_compl.mpr (by simp [hi₁, hi₂])⟩
    · obtain ⟨hp₁, hp₂₃⟩ := mem_product.mp hp; obtain ⟨hp₂, _⟩ := mem_product.mp hp₂₃
      rw [mem_blockMajFinset] at hp₁ hp₂
      let y : α → Fin 2 := fun i ↦
        if h₁ : i ∈ X₁ then p.1 ⟨i, h₁⟩ else if h₂ : i ∈ X₂ then p.2.1 ⟨i, h₂⟩
        else p.2.2 ⟨i, mem_compl.mpr (by simp [h₁, h₂])⟩
      have hy₁ : (fun j : X₁ ↦ y j.1) = p.1 := funext fun j ↦ by simp [y, j.2]
      have hy₂ : (fun j : X₂ ↦ y j.1) = p.2.1 := funext fun j ↦ by
        simp [y, Finset.disjoint_right.mp hdisj j.2, j.2]
      have hy₃ : (fun j : ↥(X₁ ∪ X₂)ᶜ ↦ y j.1) = p.2.2 := funext fun j ↦ by
        have hj : j.1 ∉ X₁ ∧ j.1 ∉ X₂ := by simpa [mem_compl, mem_union] using j.2
        simp [y, hj.1, hj.2]
      refine ⟨y, ?_, Prod.ext hy₁ (Prod.ext hy₂ hy₃)⟩
      rw [Finset.mem_franklBinaryFamily, hflt X₁ y 0, hflt X₂ y 1]
      exact ⟨by simp_rw [congr_fun hy₁]; exact hp₁, by simp_rw [congr_fun hy₂]; exact hp₂⟩
  rw [hbij, Finset.card_product, Finset.card_product, card_blockMajFinset, card_blockMajFinset,
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Finset.card_compl,
    Finset.card_union_of_disjoint hdisj, Nat.sub_sub, mul_assoc]

private def midBinomSet (m t : ℕ) : Finset ℕ :=
  (Finset.range (m + 1)).filter fun k ↦ m < 2 * k + t ∧ 2 * k < m + t

private lemma card_midBinomSet_le (m t : ℕ) : #(midBinomSet m t) ≤ t := by
  by_cases hmt : m < t
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (by rw [card_range]; omega)
  · push Not at hmt
    let b := (m - t + 2) / 2
    have hsub : midBinomSet m t ⊆ Finset.Ico b (b + t) := fun k hk ↦ by
      simp only [midBinomSet, mem_filter, mem_range, mem_Ico] at hk ⊢; omega
    exact (Finset.card_le_card hsub).trans (by simp)

private lemma two_mul_majBinomSum_add_mid_eq_two_pow (m : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    2 * majBinomSum m t + ∑ k ∈ midBinomSet m t, m.choose k = 2 ^ m := by
  let U := (Finset.range (m + 1)).filter fun k ↦ m + t ≤ 2 * k
  let L := (Finset.range (m + 1)).filter fun k ↦ 2 * k + t ≤ m
  let M := midBinomSet m t
  have hUL : Disjoint U L := by
    rw [Finset.disjoint_left]; intro k hkU hkL; simp only [U, L, mem_filter] at hkU hkL; omega
  have hULM : Disjoint (U ∪ L) M := by
    rw [Finset.disjoint_left]; intro k hkUL hkM
    simp only [U, L, M, midBinomSet, mem_union, mem_filter] at hkUL hkM; omega
  have hunion : U ∪ L ∪ M = Finset.range (m + 1) := by
    ext k; simp only [U, L, M, midBinomSet, mem_union, mem_filter, mem_range]; omega
  have hsymm : ∑ k ∈ L, m.choose k = ∑ k ∈ U, m.choose k :=
    (Finset.sum_bij (fun k _ ↦ m - k)
      (fun k hk ↦ by simp only [U, L, mem_filter, mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ hEq ↦ by simp only [U, mem_filter, mem_range] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨m - j, by simp only [U, L, mem_filter, mem_range] at hj ⊢; omega,
        by simp only [L, mem_filter, mem_range] at hj; omega⟩)
      (fun k hk ↦
        (Nat.choose_symm (by simp only [U, mem_filter, mem_range] at hk; omega)).symm)).symm
  calc 2 * majBinomSum m t + ∑ k ∈ M, m.choose k
      = (∑ k ∈ U, m.choose k + ∑ k ∈ L, m.choose k) + ∑ k ∈ M, m.choose k := by
        rw [hsymm, majBinomSum, two_mul]
    _ = ∑ k ∈ Finset.range (m + 1), m.choose k := by
        rw [← Finset.sum_union hUL, ← Finset.sum_union hULM, hunion]
    _ = 2 ^ m := Nat.sum_range_choose m

private lemma choose_div_two_pow_le_centralBinomHalf (m k : ℕ) :
    (m.choose k : ℝ) / (2 : ℝ) ^ m ≤ Real.centralBinomHalf (m / 2) := by
  let q := m / 2
  have hmid : m.choose k ≤ m.choose q := Nat.choose_le_middle k m
  have hmod : m = 2 * q + m % 2 := (Nat.div_add_mod m 2).symm
  have hcb : m.choose q ≤ 2 ^ (m % 2) * Nat.centralBinom q := by
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · rw [h0] at hmod ⊢; rw [hmod, add_zero, pow_zero, one_mul, Nat.centralBinom_eq_two_mul_choose]
    · rw [h1] at hmod ⊢; rw [hmod, pow_one, Nat.centralBinom_eq_two_mul_choose]
      rcases q with _ | r
      · simp
      · rw [show 2 * (r + 1) + 1 = (2 * (r + 1)) + 1 from rfl, Nat.choose_succ_succ,
          Nat.succ_eq_add_one]
        have hr : (2 * (r + 1)).choose r ≤ (2 * (r + 1)).choose (r + 1) := by
          simpa [Nat.mul_div_right _ (by omega : 0 < 2)] using
            Nat.choose_le_middle r (2 * (r + 1))
        omega
  have hle : (m.choose k : ℝ) ≤ (2 : ℝ) ^ (m % 2) * (Nat.centralBinom q : ℝ) := by
    exact_mod_cast hmid.trans hcb
  have hpow : (2 : ℝ) ^ m = (4 : ℝ) ^ q * (2 : ℝ) ^ (m % 2) := by
    conv_lhs => rw [hmod]; rw [pow_add, pow_mul]; norm_num
  have hpos_mod : (0 : ℝ) < (2 : ℝ) ^ (m % 2) := by positivity
  rw [hpow, Real.centralBinomHalf_def]
  exact (div_le_div_of_nonneg_right hle (by positivity)).trans_eq
    (by rw [mul_comm ((4 : ℝ) ^ q), mul_div_mul_left _ _ hpos_mod.ne'])

private lemma tendsto_majBinomSum_div_two_pow {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto (fun m : ℕ ↦ (majBinomSum m t : ℝ) / (2 : ℝ) ^ m)
      Filter.atTop (nhds (1 / 2)) := by
  have hcb0 : Filter.Tendsto (fun m : ℕ ↦ Real.centralBinomHalf (m / 2))
      Filter.atTop (nhds 0) :=
    Real.tendsto_centralBinomHalf_atTop.comp
      (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun m hm ↦ by omega⟩)
  have hlo_tendsto : Filter.Tendsto
      (fun m : ℕ ↦ (1 / 2 : ℝ) - (t : ℝ) / 2 * Real.centralBinomHalf (m / 2))
      Filter.atTop (nhds (1 / 2)) := by
    simpa using tendsto_const_nhds.sub (hcb0.const_mul ((t : ℝ) / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto tendsto_const_nhds
    (fun m ↦ ?_) (fun m ↦ ?_)
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hid : (2 : ℝ) * (majBinomSum m t : ℝ) + ∑ k ∈ midBinomSet m t, (m.choose k : ℝ) =
        (2 : ℝ) ^ m := by exact_mod_cast two_mul_majBinomSum_add_mid_eq_two_pow m ht
    have hmid_le : (∑ k ∈ midBinomSet m t, (m.choose k : ℝ)) / (2 : ℝ) ^ m ≤
        (t : ℝ) * Real.centralBinomHalf (m / 2) := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      refine (Finset.sum_le_sum (g := fun _ ↦ Real.centralBinomHalf (m / 2)) fun k _ ↦ by
        rw [← div_eq_mul_inv]; exact choose_div_two_pow_le_centralBinomHalf m k).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_midBinomSet_le m t)
        (Real.centralBinomHalf_pos (m / 2)).le
    have hdiv_eq : (2 : ℝ) * ((majBinomSum m t : ℝ) / (2 : ℝ) ^ m) +
        (∑ k ∈ midBinomSet m t, (m.choose k : ℝ)) / (2 : ℝ) ^ m = 1 := by
      field_simp [hpos.ne']; exact hid
    linarith
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hid := two_mul_majBinomSum_add_mid_eq_two_pow m ht
    have h2 : (2 : ℝ) * (majBinomSum m t : ℝ) ≤ (2 : ℝ) ^ m := by
      exact_mod_cast (by omega : 2 * majBinomSum m t ≤ 2 ^ m)
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]; linarith

/-- Universal upper bound for `s = 2` and positive thresholds `t₁, t₂ ≥ 1`:
`pMax n 2 ![t₁, t₂] ≤ 1 / 4`. -/
theorem pMax_two_le_one_fourth {n t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    pMax n 2 ![t₁, t₂] ≤ 1 / 4 := by
  obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard n 2 ![t₁, t₂]
  have h11 : IsWordTIntersecting ![1, 1] (ℱ : Set (Fin n → Fin 2)) :=
    hℱ.anti_left fun a ↦ by fin_cases a <;> simpa using ‹_›
  have h4 : (4 : ℝ) * (#ℱ : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast four_mul_card_le_two_pow_of_isWordTIntersecting_one_one h11
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [pMax_def, ← heq, Nat.cast_ofNat, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 4)]
  linarith

/-- For any fixed `t ≥ 1`, the fraction of binary words `w : Fin m → Fin 2` with at least
`(m + t) / 2` zeros converges to `1 / 2` as `m → ∞`. -/
theorem tendsto_card_binaryMajority_div_two_pow {t : ℕ} (ht : 1 ≤ t) :
    Filter.Tendsto
      (fun m : ℕ ↦
        (#((Finset.univ : Finset (Fin m → Fin 2)).filter fun w ↦
          m + t ≤ 2 * #(Finset.univ.filter fun j : Fin m ↦ w j = 0)) : ℝ) / (2 : ℝ) ^ m)
      Filter.atTop (nhds (1 / 2)) := by
  have hEq : (fun m : ℕ ↦
        (#((Finset.univ : Finset (Fin m → Fin 2)).filter fun w ↦
          m + t ≤ 2 * #(Finset.univ.filter fun j : Fin m ↦ w j = 0)) : ℝ) / (2 : ℝ) ^ m) =
      fun m : ℕ ↦ (majBinomSum m t : ℝ) / (2 : ℝ) ^ m := by
    ext m
    simpa [Fintype.card_fin] using
      congrArg (fun x : ℕ ↦ (x : ℝ) / (2 : ℝ) ^ m)
        (card_filter_letter_eq_majBinomSum (β := Fin m) t 0)
  rw [hEq]
  exact tendsto_majBinomSum_div_two_pow ht

/-- Along any filter `l` where `X₁ k, X₂ k ⊆ Fin (n k)` are eventually disjoint and both
`#(X₁ k)` and `#(X₂ k)` tend to infinity, the uniform density of
`Finset.franklBinaryFamily (X₁ k) (X₂ k) t₁ t₂` converges to `1 / 4` for fixed `t₁, t₂ ≥ 1`. -/
theorem tendsto_card_franklBinaryFamily_div_two_pow {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {X₁ X₂ : ∀ k, Finset (Fin (n k))} {t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (hdisj : ∀ᶠ k in l, Disjoint (X₁ k) (X₂ k))
    (hX₁ : Filter.Tendsto (fun k ↦ #(X₁ k)) l Filter.atTop)
    (hX₂ : Filter.Tendsto (fun k ↦ #(X₂ k)) l Filter.atTop) :
    Filter.Tendsto
      (fun k ↦ (#(Finset.franklBinaryFamily (X₁ k) (X₂ k) t₁ t₂) : ℝ) / (2 : ℝ) ^ (n k))
      l (nhds (1 / 4)) := by
  have hprod : Filter.Tendsto
      (fun k ↦ ((majBinomSum #(X₁ k) t₁ : ℝ) / (2 : ℝ) ^ #(X₁ k)) *
        ((majBinomSum #(X₂ k) t₂ : ℝ) / (2 : ℝ) ^ #(X₂ k)))
      l (nhds (1 / 4)) := by
    rw [show (1 / 4 : ℝ) = (1 / 2) * (1 / 2) by norm_num]
    exact ((tendsto_majBinomSum_div_two_pow ht₁).comp hX₁).mul
      ((tendsto_majBinomSum_div_two_pow ht₂).comp hX₂)
  refine hprod.congr' (hdisj.mono fun k hk ↦ ?_)
  dsimp only
  symm
  have hcard := card_franklBinaryFamily_of_disjoint hk t₁ t₂
  rw [Fintype.card_fin] at hcard
  have hsum_le : #(X₁ k) + #(X₂ k) ≤ n k := by
    rw [← Finset.card_union_of_disjoint hk]
    simpa using (X₁ k ∪ X₂ k).card_le_univ
  have hpow : (2 : ℝ) ^ (n k) =
      (2 : ℝ) ^ #(X₁ k) * (2 : ℝ) ^ #(X₂ k) * (2 : ℝ) ^ (n k - #(X₁ k) - #(X₂ k)) := by
    rw [← pow_add, ← pow_add, show #(X₁ k) + #(X₂ k) + (n k - #(X₁ k) - #(X₂ k)) = n k by omega]
  have hrem_ne : (2 : ℝ) ^ (n k - #(X₁ k) - #(X₂ k)) ≠ 0 := by positivity
  rw [hcard, hpow]
  push_cast
  rw [mul_div_mul_right _ _ hrem_ne, div_mul_div_comm]

/-- **Asymptotic Binary Extremal Density**: for any fixed `t₁, t₂ ≥ 1`,
`lim_{n → ∞} p(n, 2, (t₁, t₂)) = 1 / 4`. -/
theorem tendsto_pMax_two_atTop {t₁ t₂ : ℕ} (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Filter.Tendsto (fun n ↦ pMax n 2 ![t₁, t₂]) Filter.atTop (nhds (1 / 4)) := by
  let X₁ : ∀ n : ℕ, Finset (Fin n) := fun n ↦ Finset.univ.filter fun i ↦ i.val < n / 2
  let X₂ : ∀ n : ℕ, Finset (Fin n) := fun n ↦ (X₁ n)ᶜ
  have hcard₁ : ∀ n : ℕ, #(X₁ n) = n / 2 := fun n ↦ by
    rw [show #(X₁ n) = #(Finset.range (n / 2)) from Finset.card_bij (fun i _ ↦ i.val)
      (fun _ hi ↦ mem_range.mpr (mem_filter.mp hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, by rw [mem_range] at hk; omega⟩,
        mem_filter.mpr ⟨mem_univ _, mem_range.mp hk⟩, rfl⟩), Finset.card_range]
  have hcard₂ : ∀ n : ℕ, #(X₂ n) = n - n / 2 := fun n ↦ by
    rw [Finset.card_compl, Fintype.card_fin, hcard₁]
  have hlo_tendsto := tendsto_card_franklBinaryFamily_div_two_pow
    (n := id) (X₁ := X₁) (X₂ := X₂) ht₁ ht₂
    (Filter.Eventually.of_forall fun _ ↦ disjoint_compl_right)
    (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by rw [hcard₁]; omega⟩)
    (Filter.tendsto_atTop_atTop.mpr fun B ↦ ⟨2 * B, fun n hn ↦ by rw [hcard₂]; omega⟩)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_tendsto tendsto_const_nhds
    (fun n ↦ by
      simpa using card_div_pow_le_pMax (isWordTIntersecting_franklBinaryFamily (X₁ n) (X₂ n) t₁ t₂))
    (fun _ ↦ pMax_two_le_one_fourth ht₁ ht₂)

end AsymptoticDensity

/-! ### 3. Frankl's Binary Sequence Conjecture and maximizer parity/sum structure -/

section FranklConjectureAndMaximizers

/-- For `t₁, t₂ ≥ 1` with `t₁ + t₂ ≤ n`, `Finset.FranklBinarySequenceConjectureAt n t₁ t₂` holds
if and only if `maxTupleTInterCard n 2 ![t₁, t₂] = Finset.franklBinaryMax n t₁ t₂`. -/
theorem franklBinarySequenceConjectureAt_iff_maxTupleTInterCard {n t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ ≤ n) :
    Finset.FranklBinarySequenceConjectureAt n t₁ t₂ ↔
      maxTupleTInterCard n 2 ![t₁, t₂] = Finset.franklBinaryMax n t₁ t₂ := by
  rw [Finset.franklBinarySequenceConjectureAt_iff_isBinaryTIntersecting]
  constructor
  · intro hconj
    refine le_antisymm ?_ (franklBinaryMax_le_maxTupleTInterCard n t₁ t₂)
    obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard n 2 ![t₁, t₂]
    exact heq ▸ hconj ht₁ ht₂ hsum ℱ (isWordTIntersecting_fin_two_iff_isBinaryTIntersecting.mp hℱ)
  · intro heq _ _ _ ℱ hℱ
    exact heq ▸ card_le_maxTupleTInterCard
      (isWordTIntersecting_fin_two_iff_isBinaryTIntersecting.mpr hℱ)

/-- Conditional upper bound under `Finset.FranklBinarySequenceConjectureAt n t₁ t₂` for any
`![t₁, t₂]`-intersecting family `ℱ : Finset (Fin n → Fin 2)`. -/
theorem card_le_franklBinaryMax_of_isWordTIntersecting {n t₁ t₂ : ℕ}
    (hconj : Finset.FranklBinarySequenceConjectureAt n t₁ t₂)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ ≤ n)
    {ℱ : Finset (Fin n → Fin 2)}
    (hℱ : IsWordTIntersecting ![t₁, t₂] (ℱ : Set (Fin n → Fin 2))) :
    #ℱ ≤ Finset.franklBinaryMax n t₁ t₂ := by
  rw [← (franklBinarySequenceConjectureAt_iff_maxTupleTInterCard ht₁ ht₂ hsum).mp hconj]
  exact card_le_maxTupleTInterCard hℱ

private lemma majBinomSum_eq_sum_Icc {m t k N : ℕ} (hk : m + t = 2 * k) (hmN : m ≤ N) :
    majBinomSum m t = ∑ i ∈ Finset.Icc k N, m.choose i := by
  have hflt : (Finset.range (m + 1)).filter (fun i ↦ m + t ≤ 2 * i) = Finset.Icc k m := by
    ext i; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [majBinomSum, hflt]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hmN) fun i hi hnot ↦ ?_
  simp only [mem_Icc] at hi hnot
  exact Nat.choose_eq_zero_of_lt (by omega)

private lemma sum_Icc_shift (a b s : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc a b, f (i + s) = ∑ j ∈ Finset.Icc (a + s) (b + s), f j :=
  Finset.sum_bij (fun i _ ↦ i + s)
    (fun i hi ↦ by simp only [mem_Icc] at hi ⊢; omega)
    (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - s, by simp only [mem_Icc] at hj ⊢; omega,
      by simp only [mem_Icc] at hj; omega⟩)
    (fun _ _ ↦ rfl)

private lemma majBinomSum_succ_le_two_mul {m t : ℕ} (heven : Even (m + t)) :
    majBinomSum (m + 1) t ≤ 2 * majBinomSum m t := by
  obtain ⟨k, hk⟩ := heven
  have hk_eq : m + t = 2 * k := by omega
  have hflt : (Finset.range (m + 2)).filter (fun j ↦ m + 1 + t ≤ 2 * j) =
      Finset.Icc (k + 1) (m + 1) := by
    ext j; simp only [mem_filter, mem_range, mem_Icc]; omega
  rw [majBinomSum, hflt, ← sum_Icc_shift k m 1 (m + 1).choose]
  simp_rw [Nat.choose_succ_succ, Nat.succ_eq_add_one, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.Icc k m, m.choose i = majBinomSum m t :=
    (majBinomSum_eq_sum_Icc hk_eq le_rfl).symm
  have h2 : ∑ i ∈ Finset.Icc k m, m.choose (i + 1) ≤ majBinomSum m t := by
    rw [sum_Icc_shift k m 1 m.choose, majBinomSum_eq_sum_Icc hk_eq (Nat.le_succ m)]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_left (Nat.le_succ k))
  omega

private lemma four_mul_majBinomSum_le_add_two {m t : ℕ} (ht : 1 ≤ t) (heven : Even (m + t)) :
    4 * majBinomSum m t ≤ majBinomSum (m + 2) t := by
  by_cases hmt : m < t
  · rw [majBinomSum_eq_zero_of_lt hmt, mul_zero]; exact Nat.zero_le _
  · push Not at hmt
    obtain ⟨k, hk⟩ := heven
    let r := k - 1
    have hr_eq : m + t = 2 * (r + 1) := by omega
    have hrm : r + 1 ≤ m := by omega
    have hadd2 : majBinomSum (m + 2) t = ∑ i ∈ Finset.Icc r m, (m + 2).choose (i + 2) := by
      rw [majBinomSum_eq_sum_Icc (k := r + 2) (N := m + 2) (by omega) le_rfl,
        ← sum_Icc_shift r m 2 (m + 2).choose]
    have hpas : ∀ i : ℕ, (m + 2).choose (i + 2) =
        m.choose i + 2 * m.choose (i + 1) + m.choose (i + 2) := fun i ↦ by
      rw [show (m + 2).choose (i + 2) = (m + 1).choose (i + 1) + (m + 1).choose (i + 2) from
        Nat.choose_succ_succ (m + 1) (i + 1), Nat.choose_succ_succ, Nat.choose_succ_succ,
        Nat.succ_eq_add_one]
      ring
    have hs0 : ∑ i ∈ Finset.Icc r m, m.choose i = m.choose r + majBinomSum m t := by
      have hins : Finset.Icc r m = insert r (Finset.Icc (r + 1) m) := by
        ext i; simp only [mem_Icc, mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), majBinomSum_eq_sum_Icc hr_eq le_rfl]
    have hs1 : ∑ i ∈ Finset.Icc r m, m.choose (i + 1) = majBinomSum m t := by
      rw [sum_Icc_shift r m 1 m.choose, majBinomSum_eq_sum_Icc hr_eq (Nat.le_succ m)]
    have hs2 : m.choose (r + 1) + ∑ i ∈ Finset.Icc r m, m.choose (i + 2) = majBinomSum m t := by
      have hins : Finset.Icc (r + 1) (m + 2) = insert (r + 1) (Finset.Icc (r + 2) (m + 2)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      rw [sum_Icc_shift r m 2 m.choose, majBinomSum_eq_sum_Icc hr_eq (by omega : m ≤ m + 2),
        hins, Finset.sum_insert (by simp)]
    have hchoose_le : m.choose (r + 1) ≤ m.choose r := by
      have hmul : (r + 1) * m.choose (r + 1) = (m - r) * m.choose r := by
        simpa [mul_comm] using Nat.choose_succ_right_eq m r
      have hmr : m - r ≤ r + 1 := by omega
      have hle_mul : (r + 1) * m.choose (r + 1) ≤ (r + 1) * m.choose r :=
        hmul ▸ Nat.mul_le_mul_right (m.choose r) hmr
      exact Nat.le_of_mul_le_mul_left hle_mul (by omega)
    rw [hadd2]
    simp_rw [hpas, Finset.sum_add_distrib, ← Finset.mul_sum, hs0, hs1]
    omega

private lemma card_franklBinaryFamily_comm {n t₁ t₂ : ℕ} {X₁ X₂ : Finset (Fin n)}
    (hdisj : Disjoint X₁ X₂) :
    #(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) = #(Finset.franklBinaryFamily X₂ X₁ t₂ t₁) := by
  rw [card_franklBinaryFamily_of_disjoint hdisj, card_franklBinaryFamily_of_disjoint hdisj.symm,
    mul_comm (majBinomSum #X₁ t₁), show Fintype.card (Fin n) - #X₁ - #X₂ =
      Fintype.card (Fin n) - #X₂ - #X₁ by omega]

private lemma exists_erase_parity_left {n t₁ t₂ : ℕ} {A₁ A₂ : Finset (Fin n)}
    (hdisj : Disjoint A₁ A₂) (hpos : 1 ≤ #A₁) :
    ∃ B₁ : Finset (Fin n), Disjoint B₁ A₂ ∧ #B₁ % 2 = t₁ % 2 ∧
      #(Finset.franklBinaryFamily A₁ A₂ t₁ t₂) ≤ #(Finset.franklBinaryFamily B₁ A₂ t₁ t₂) := by
  by_cases hp : #A₁ % 2 = t₁ % 2
  · exact ⟨A₁, hdisj, hp, le_rfl⟩
  · obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    let B₁ := A₁.erase x
    have hdisjB : Disjoint B₁ A₂ := hdisj.mono_left (Finset.erase_subset x A₁)
    have hcardB : #A₁ = #B₁ + 1 := by dsimp only [B₁]; rw [Finset.card_erase_of_mem hx]; omega
    have hsumA : #A₁ + #A₂ ≤ n := by
      rw [← Finset.card_union_of_disjoint hdisj]; simpa using (A₁ ∪ A₂).card_le_univ
    have hineq := majBinomSum_succ_le_two_mul (t := t₁) (m := #B₁) (Nat.even_iff.mpr (by omega))
    refine ⟨B₁, hdisjB, by omega, ?_⟩
    rw [card_franklBinaryFamily_of_disjoint hdisj, card_franklBinaryFamily_of_disjoint hdisjB,
      Fintype.card_fin, hcardB, show n - #B₁ - #A₂ = (n - (#B₁ + 1) - #A₂) + 1 by omega, pow_succ']
    calc majBinomSum (#B₁ + 1) t₁ * majBinomSum #A₂ t₂ * 2 ^ (n - (#B₁ + 1) - #A₂)
        ≤ (2 * majBinomSum #B₁ t₁) * majBinomSum #A₂ t₂ * 2 ^ (n - (#B₁ + 1) - #A₂) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hineq)
      _ = majBinomSum #B₁ t₁ * majBinomSum #A₂ t₂ * (2 * 2 ^ (n - (#B₁ + 1) - #A₂)) := by ring

/-- **Maximizer Parity and Sum Structure**: for `t₁, t₂ ≥ 1` with `t₁ + t₂ ≤ n`,
`Finset.franklBinaryMax n t₁ t₂` is unconditionally attained by disjoint subsets
`X₁, X₂ : Finset (Fin n)` satisfying `#X₁ % 2 = t₁ % 2`, `#X₂ % 2 = t₂ % 2`, and
`#X₁ + #X₂ = n ∨ #X₁ + #X₂ = n - 1`. -/
theorem exists_franklBinaryFamily_eq_franklBinaryMax_parity_sum {n t₁ t₂ : ℕ}
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (hsum : t₁ + t₂ ≤ n) :
    ∃ X₁ X₂ : Finset (Fin n),
      Disjoint X₁ X₂ ∧ #X₁ % 2 = t₁ % 2 ∧ #X₂ % 2 = t₂ % 2 ∧
        (#X₁ + #X₂ = n ∨ #X₁ + #X₂ = n - 1) ∧
        #(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) = Finset.franklBinaryMax n t₁ t₂ := by
  classical
  obtain ⟨A₁, A₂, hdisj₀, hmax₀⟩ := Finset.exists_franklBinaryFamily_eq_franklBinaryMax n t₁ t₂
  have hA_pos : 1 ≤ #(Finset.franklBinaryFamily A₁ A₂ t₁ t₂) :=
    hmax₀ ▸ Nat.one_le_two_pow.trans (Finset.two_pow_sub_le_franklBinaryMax hsum)
  have htA₁ : t₁ ≤ #A₁ := by
    by_contra hlt
    rw [card_franklBinaryFamily_of_disjoint hdisj₀,
      majBinomSum_eq_zero_of_lt (Nat.lt_of_not_ge hlt), zero_mul, zero_mul] at hA_pos; omega
  have htA₂ : t₂ ≤ #A₂ := by
    by_contra hlt
    rw [card_franklBinaryFamily_of_disjoint hdisj₀,
      majBinomSum_eq_zero_of_lt (Nat.lt_of_not_ge hlt), mul_zero, zero_mul] at hA_pos; omega
  obtain ⟨B₁, hdisj₁, hpar₁, hle₁⟩ :=
    exists_erase_parity_left (t₁ := t₁) (t₂ := t₂) hdisj₀ (ht₁.trans htA₁)
  have hmax₁ : #(Finset.franklBinaryFamily B₁ A₂ t₁ t₂) = Finset.franklBinaryMax n t₁ t₂ :=
    le_antisymm (Finset.card_franklBinaryFamily_le_franklBinaryMax hdisj₁) (hmax₀ ▸ hle₁)
  obtain ⟨B₂, hdisj₂', hpar₂, hle₂⟩ :=
    exists_erase_parity_left (t₁ := t₂) (t₂ := t₁) hdisj₁.symm (ht₂.trans htA₂)
  have hdisj₂ : Disjoint B₁ B₂ := hdisj₂'.symm
  have hmax₂ : #(Finset.franklBinaryFamily B₁ B₂ t₁ t₂) = Finset.franklBinaryMax n t₁ t₂ := by
    refine le_antisymm (Finset.card_franklBinaryFamily_le_franklBinaryMax hdisj₂) ?_
    rw [card_franklBinaryFamily_comm hdisj₂, ← hmax₁, card_franklBinaryFamily_comm hdisj₁]
    exact hle₂
  suffices ∀ d : ℕ, ∀ Y₁ Y₂ : Finset (Fin n),
      Disjoint Y₁ Y₂ → #Y₁ % 2 = t₁ % 2 → #Y₂ % 2 = t₂ % 2 →
      #(Finset.franklBinaryFamily Y₁ Y₂ t₁ t₂) = Finset.franklBinaryMax n t₁ t₂ →
      n - (#Y₁ + #Y₂) = d →
      ∃ X₁ X₂ : Finset (Fin n), Disjoint X₁ X₂ ∧ #X₁ % 2 = t₁ % 2 ∧ #X₂ % 2 = t₂ % 2 ∧
        (#X₁ + #X₂ = n ∨ #X₁ + #X₂ = n - 1) ∧
        #(Finset.franklBinaryFamily X₁ X₂ t₁ t₂) = Finset.franklBinaryMax n t₁ t₂ from
    this _ B₁ B₂ hdisj₂ hpar₁ hpar₂ hmax₂ rfl
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro Y₁ Y₂ hYdisj hYp₁ hYp₂ hYmax hd
    have hYsum : #Y₁ + #Y₂ ≤ n := by
      rw [← Finset.card_union_of_disjoint hYdisj]; simpa using (Y₁ ∪ Y₂).card_le_univ
    by_cases hd2 : 2 ≤ d
    · have hc_card : 1 < #(Y₁ ∪ Y₂)ᶜ := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hYdisj]; omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc_card
      have hu_not : u ∉ Y₁ ∧ u ∉ Y₂ := by simpa [mem_compl, mem_union] using hu
      have hv_not : v ∉ Y₁ ∧ v ∉ Y₂ := by simpa [mem_compl, mem_union] using hv
      let Y₁' := insert u (insert v Y₁)
      have hY₁'_disj : Disjoint Y₁' Y₂ := by
        rw [Finset.disjoint_insert_left, Finset.disjoint_insert_left]
        exact ⟨hu_not.2, hv_not.2, hYdisj⟩
      have hY₁'_card : #Y₁' = #Y₁ + 2 := by
        rw [Finset.card_insert_of_notMem (by simp [huv, hu_not.1]),
          Finset.card_insert_of_notMem hv_not.1]
      have hineq := four_mul_majBinomSum_le_add_two (m := #Y₁) ht₁ (Nat.even_iff.mpr (by omega))
      have hle_card : #(Finset.franklBinaryFamily Y₁ Y₂ t₁ t₂) ≤
          #(Finset.franklBinaryFamily Y₁' Y₂ t₁ t₂) := by
        rw [card_franklBinaryFamily_of_disjoint hYdisj,
          card_franklBinaryFamily_of_disjoint hY₁'_disj, Fintype.card_fin, hY₁'_card,
          show n - #Y₁ - #Y₂ = (n - (#Y₁ + 2) - #Y₂) + 2 by omega, pow_add]
        calc majBinomSum #Y₁ t₁ * majBinomSum #Y₂ t₂ * (2 ^ (n - (#Y₁ + 2) - #Y₂) * 2 ^ 2)
            = (4 * majBinomSum #Y₁ t₁) * majBinomSum #Y₂ t₂ * 2 ^ (n - (#Y₁ + 2) - #Y₂) := by ring
          _ ≤ majBinomSum (#Y₁ + 2) t₁ * majBinomSum #Y₂ t₂ * 2 ^ (n - (#Y₁ + 2) - #Y₂) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hineq)
      have hup := Finset.card_franklBinaryFamily_le_franklBinaryMax (t₁ := t₁) (t₂ := t₂) hY₁'_disj
      exact ih (d - 2) (by omega) Y₁' Y₂ hY₁'_disj (by rw [hY₁'_card]; omega) hYp₂
        (le_antisymm hup (hYmax ▸ hle_card)) (by rw [hY₁'_card]; omega)
    · exact ⟨Y₁, Y₂, hYdisj, hYp₁, hYp₂, by omega, hYmax⟩

end FranklConjectureAndMaximizers

/-! ### 4. Unconditional base cases ($q = 0, 1$, $(1, 1)$) and Katona equivalence -/

section BaseCasesAndKatona

/-- Exact extremal cardinality at `q = 0` (`n = t₁ + t₂`):
`maxTupleTInterCard (t₁ + t₂) 2 ![t₁, t₂] = 1` for all `t₁, t₂ : ℕ`. -/
theorem maxTupleTInterCard_two_add_zero (t₁ t₂ : ℕ) :
    maxTupleTInterCard (t₁ + t₂) 2 ![t₁, t₂] = 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard (t₁ + t₂) 2 ![t₁, t₂]
    have hsum : IsTupleTIntersecting (t₁ + t₂) (ℱ : Set (Fin (t₁ + t₂) → Fin 2)) := by
      simpa [Fin.sum_univ_two] using hℱ.isTupleTIntersecting_sum
    rw [← heq]
    refine Finset.card_le_one.mpr fun y hy z hz ↦ funext fun i ↦ ?_
    have heq_univ : coordMatchSet y z = Finset.univ :=
      Finset.eq_univ_of_card _ (le_antisymm (by simpa using (coordMatchSet y z).card_le_univ)
        (by simpa [Fintype.card_fin] using isTupleTIntersecting_iff.mp hsum hy hz))
    exact mem_coordMatchSet.mp (heq_univ ▸ mem_univ i)
  · simpa [Finset.franklBinaryMax_add_zero] using
      franklBinaryMax_le_maxTupleTInterCard (t₁ + t₂) t₁ t₂

private lemma exists_unique_diff_of_isTupleTIntersecting_pred {m : ℕ}
    {u v : Fin (m + 1) → Fin 2} (huv : u ≠ v) (hmatch : m ≤ #(coordMatchSet u v)) :
    ∃ i₀ : Fin (m + 1), u i₀ ≠ v i₀ ∧ ∀ i : Fin (m + 1), i ≠ i₀ → u i = v i := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp huv
  have hsub : coordMatchSet u v ⊆ Finset.univ.erase i₀ := fun i hi ↦
    mem_erase.mpr ⟨fun hEq ↦ hi₀ (hEq ▸ mem_coordMatchSet.mp hi), mem_univ i⟩
  have hcard : #(Finset.univ.erase i₀) = m := by simp [card_erase_of_mem (mem_univ i₀)]
  have heq : coordMatchSet u v = Finset.univ.erase i₀ :=
    Finset.eq_of_subset_of_card_le hsub (hcard.symm ▸ hmatch)
  exact ⟨i₀, hi₀, fun i hi ↦ mem_coordMatchSet.mp (heq ▸ mem_erase.mpr ⟨hi, mem_univ i⟩)⟩

/-- Exact extremal cardinality at `q = 1` (`n = t₁ + t₂ + 1`):
`maxTupleTInterCard (t₁ + t₂ + 1) 2 ![t₁, t₂] = 2` for all `t₁, t₂ : ℕ`. -/
theorem maxTupleTInterCard_two_add_one (t₁ t₂ : ℕ) :
    maxTupleTInterCard (t₁ + t₂ + 1) 2 ![t₁, t₂] = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard (t₁ + t₂ + 1) 2 ![t₁, t₂]
    have hsum : IsTupleTIntersecting (t₁ + t₂) (ℱ : Set (Fin (t₁ + t₂ + 1) → Fin 2)) := by
      simpa [Fin.sum_univ_two] using hℱ.isTupleTIntersecting_sum
    rw [← heq]; by_contra hgt
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < #ℱ)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [card_erase_of_mem hy]; omega : 0 < #(ℱ.erase y))
    have hzy : z ≠ y := (mem_erase.mp hz).1
    have hzℱ : z ∈ ℱ := (mem_erase.mp hz).2
    obtain ⟨w, hw⟩ := Finset.card_pos.mp
      (by rw [card_erase_of_mem hz, card_erase_of_mem hy]; omega : 0 < #((ℱ.erase y).erase z))
    have hwz : w ≠ z := (mem_erase.mp hw).1
    have hwy : w ≠ y := (mem_erase.mp (mem_erase.mp hw).2).1
    have hwℱ : w ∈ ℱ := (mem_erase.mp (mem_erase.mp hw).2).2
    obtain ⟨i₀, hi₀_ne, hi₀_eq⟩ := exists_unique_diff_of_isTupleTIntersecting_pred hzy.symm
      (isTupleTIntersecting_iff.mp hsum hy hzℱ)
    obtain ⟨i₁, hi₁_ne, hi₁_eq⟩ := exists_unique_diff_of_isTupleTIntersecting_pred hwy.symm
      (isTupleTIntersecting_iff.mp hsum hy hwℱ)
    have hi_ne : i₀ ≠ i₁ := fun hEq ↦ hwz <| funext fun i ↦ by
      subst hEq
      by_cases hi : i = i₀
      · subst hi
        rcases (by omega : z i = 0 ∨ z i = 1) with hz0 | hz1 <;>
          rcases (by omega : w i = 0 ∨ w i = 1) with hw0 | hw1 <;>
          rcases (by omega : y i = 0 ∨ y i = 1) with hy0 | hy1 <;> simp_all
      · exact (hi₁_eq i hi).symm.trans (hi₀_eq i hi)
    have hzw₀ : z i₀ ≠ w i₀ := by rw [← hi₁_eq i₀ hi_ne]; exact hi₀_ne.symm
    have hzw₁ : z i₁ ≠ w i₁ := by rw [← hi₀_eq i₁ hi_ne.symm]; exact hi₁_ne
    have hzw_le := Finset.card_le_card (s := coordMatchSet z w)
      (t := (Finset.univ.erase i₀).erase i₁) fun i hi ↦
      mem_erase.mpr ⟨fun h ↦ hzw₁ (h ▸ mem_coordMatchSet.mp hi),
        mem_erase.mpr ⟨fun h ↦ hzw₀ (h ▸ mem_coordMatchSet.mp hi), mem_univ i⟩⟩
    rw [card_erase_of_mem (mem_erase.mpr ⟨hi_ne.symm, mem_univ i₁⟩),
      card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin] at hzw_le
    have hge2 : 2 ≤ t₁ + t₂ + 1 := by
      simpa [Finset.card_pair hi_ne] using
        Finset.card_le_card (subset_univ ({i₀, i₁} : Finset (Fin (t₁ + t₂ + 1))))
    have hzw_ge := isTupleTIntersecting_iff.mp hsum hzℱ hwℱ
    omega
  · simpa [Finset.franklBinaryMax_add_one] using
      franklBinaryMax_le_maxTupleTInterCard (t₁ + t₂ + 1) t₁ t₂

/-- Exact extremal cardinality for `(t₁, t₂) = (1, 1)` when `2 ≤ n`:
`maxTupleTInterCard n 2 ![1, 1] = 2 ^ (n - 2)`. -/
theorem maxTupleTInterCard_two_one_one {n : ℕ} (hn : 2 ≤ n) :
    maxTupleTInterCard n 2 ![1, 1] = 2 ^ (n - 2) := by
  rw [(franklBinarySequenceConjectureAt_iff_maxTupleTInterCard le_rfl le_rfl hn).mp
    (Finset.franklBinarySequenceConjectureAt_one_one n), Finset.franklBinaryMax_one_one hn]

private noncomputable def letterSetEquiv (n : ℕ) (c : Fin 2) :
    (Fin n → Fin 2) ≃ Finset (Fin n) :=
  { toFun := fun y ↦ coordLetterSet y c
    invFun := fun A i ↦ if i ∈ A then c else if c = 0 then 1 else 0
    left_inv := fun y ↦ funext fun i ↦ by
      simp only [mem_coordLetterSet]
      fin_cases c <;> rcases (by omega : y i = 0 ∨ y i = 1) with hy | hy <;> simp [hy]
    right_inv := fun A ↦ by
      ext i; by_cases hi : i ∈ A
      · simp [mem_coordLetterSet, hi]
      · fin_cases c <;> simp [mem_coordLetterSet, hi] }

private lemma isWordTIntersecting_single_iff_map {n t : ℕ} (c : Fin 2)
    {ℱ : Finset (Fin n → Fin 2)} :
    IsWordTIntersecting (Pi.single c t) (ℱ : Set (Fin n → Fin 2)) ↔
      ((ℱ.map (letterSetEquiv n c).toEmbedding : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).IsTIntersecting t := by
  rw [isWordTIntersecting_iff, Set.isTIntersecting_iff]
  refine ⟨fun hℱ A hA B hB ↦ ?_, fun h𝒜 y hy z hz a ↦ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := mem_map.mp hA; obtain ⟨z, hz, rfl⟩ := mem_map.mp hB
    simpa [letterSetEquiv] using hℱ hy hz c
  · by_cases ha : a = c
    · subst ha; simpa [letterSetEquiv] using h𝒜 (mem_map_of_mem _ hy) (mem_map_of_mem _ hz)
    · simp [Pi.single_eq_of_ne ha]

private lemma forall_isWordTIntersecting_single_le_iff (n t B : ℕ) (c : Fin 2) :
    (∀ ℱ : Finset (Fin n → Fin 2),
      IsWordTIntersecting (Pi.single c t) (ℱ : Set (Fin n → Fin 2)) → #ℱ ≤ B) ↔
    (∀ 𝒜 : Finset (Finset (Fin n)),
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t → #𝒜 ≤ B) := by
  refine ⟨fun h 𝒜 h𝒜 ↦ ?_, fun h ℱ hℱ ↦ by
    simpa using h _ ((isWordTIntersecting_single_iff_map c).mp hℱ)⟩
  let ℱ := 𝒜.map (letterSetEquiv n c).symm.toEmbedding
  have hmap : ℱ.map (letterSetEquiv n c).toEmbedding = 𝒜 := by ext A; simp [ℱ]
  simpa [ℱ] using h ℱ ((isWordTIntersecting_single_iff_map c).mpr (by rwa [hmap]))

private lemma maxTupleTInterCard_two_single {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) (c : Fin 2) :
    maxTupleTInterCard n 2 (Pi.single c t) = Finset.katonaBound n t := by
  refine le_antisymm ?_ ?_
  · obtain ⟨ℱ, hℱ, heq⟩ := exists_maxTupleTInterCard n 2 (Pi.single c t)
    exact heq ▸ (forall_isWordTIntersecting_single_le_iff n t (Finset.katonaBound n t) c).mpr
      (fun _ h𝒜 ↦ by
        simpa using Finset.card_le_katonaBound_of_isTIntersecting ht (by simpa using htn) h𝒜) ℱ hℱ
  · obtain ⟨𝒜, h𝒜t, h𝒜card⟩ : ∃ 𝒜 : Finset (Finset (Fin n)),
        (𝒜 : Set (Finset (Fin n))).IsTIntersecting t ∧ #𝒜 = Finset.katonaBound n t := by
      rcases Nat.even_or_odd (n + t) with heven | hodd
      · exact ⟨Finset.katonaEvenFamily (Fin n) t,
          Finset.isTIntersecting_katonaEvenFamily (by simpa using heven),
          by rw [Finset.card_katonaEvenFamily, Fintype.card_fin, Finset.katonaBound_of_even heven]⟩
      · let x₀ : Fin n := ⟨0, by omega⟩
        exact ⟨Finset.katonaOddFamily x₀ t,
          Finset.isTIntersecting_katonaOddFamily x₀ (by simpa using hodd),
          by rw [Finset.card_katonaOddFamily, Fintype.card_fin, Finset.katonaBound_of_odd hodd]⟩
    let ℱ := 𝒜.map (letterSetEquiv n c).symm.toEmbedding
    have hmap : ℱ.map (letterSetEquiv n c).toEmbedding = 𝒜 := by ext A; simp [ℱ]
    have hℱ_card : #ℱ = Finset.katonaBound n t := by simp [ℱ, h𝒜card]
    exact hℱ_card ▸
      card_le_maxTupleTInterCard ((isWordTIntersecting_single_iff_map c).mpr (by rwa [hmap]))

private lemma pi_single_zero_eq_vec (t : ℕ) : Pi.single (0 : Fin 2) t = ![t, 0] := by
  ext a; fin_cases a <;> simp

private lemma pi_single_one_eq_vec (t : ℕ) : Pi.single (1 : Fin 2) t = ![0, t] := by
  ext a; fin_cases a <;> simp

/-- Equivalence of the `(t, 0)` binary sequence intersection bound with the `t`-intersecting set
family bound on `Fin n`: every `(t, 0)`-intersecting binary family has size at most `B` if and
only if every `t`-intersecting set family on `Fin n` has size at most `B`. -/
theorem forall_isWordTIntersecting_left_zero_le_iff_isTIntersecting (n t B : ℕ) :
    (∀ ℱ : Finset (Fin n → Fin 2),
      IsWordTIntersecting ![t, 0] (ℱ : Set (Fin n → Fin 2)) → #ℱ ≤ B) ↔
    (∀ 𝒜 : Finset (Finset (Fin n)),
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t → #𝒜 ≤ B) := by
  simpa only [pi_single_zero_eq_vec] using forall_isWordTIntersecting_single_le_iff n t B 0

/-- Equivalence of the `(0, t)` binary sequence intersection bound with the `t`-intersecting set
family bound on `Fin n`: every `(0, t)`-intersecting binary family has size at most `B` if and
only if every `t`-intersecting set family on `Fin n` has size at most `B`. -/
theorem forall_isWordTIntersecting_right_zero_le_iff_isTIntersecting (n t B : ℕ) :
    (∀ ℱ : Finset (Fin n → Fin 2),
      IsWordTIntersecting ![0, t] (ℱ : Set (Fin n → Fin 2)) → #ℱ ≤ B) ↔
    (∀ 𝒜 : Finset (Finset (Fin n)),
      (𝒜 : Set (Finset (Fin n))).IsTIntersecting t → #𝒜 ≤ B) := by
  simpa only [pi_single_one_eq_vec] using forall_isWordTIntersecting_single_le_iff n t B 1

/-- **Katona Bound for `(t, 0)`-Intersecting Binary Sequences**: for `1 ≤ t ≤ n`, every
`![t, 0]`-intersecting family `ℱ : Finset (Fin n → Fin 2)` satisfies
`#ℱ ≤ Finset.katonaBound n t`. -/
theorem card_le_katonaBound_of_isWordTIntersecting_left_zero {n t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) {ℱ : Finset (Fin n → Fin 2)}
    (hℱ : IsWordTIntersecting ![t, 0] (ℱ : Set (Fin n → Fin 2))) :
    #ℱ ≤ Finset.katonaBound n t :=
  (forall_isWordTIntersecting_left_zero_le_iff_isTIntersecting n t (Finset.katonaBound n t)).mpr
    (fun _ h𝒜 ↦ by
      simpa using Finset.card_le_katonaBound_of_isTIntersecting ht (by simpa using htn) h𝒜) ℱ hℱ

/-- Exact extremal cardinality for `(t, 0)`-intersecting binary sequences when `1 ≤ t ≤ n`:
`maxTupleTInterCard n 2 ![t, 0] = Finset.katonaBound n t`. -/
theorem maxTupleTInterCard_two_left_zero {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    maxTupleTInterCard n 2 ![t, 0] = Finset.katonaBound n t := by
  simpa only [pi_single_zero_eq_vec] using maxTupleTInterCard_two_single ht htn 0

/-- **Katona Bound for `(0, t)`-Intersecting Binary Sequences**: for `1 ≤ t ≤ n`, every
`![0, t]`-intersecting family `ℱ : Finset (Fin n → Fin 2)` satisfies
`#ℱ ≤ Finset.katonaBound n t`. -/
theorem card_le_katonaBound_of_isWordTIntersecting_right_zero {n t : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ n) {ℱ : Finset (Fin n → Fin 2)}
    (hℱ : IsWordTIntersecting ![0, t] (ℱ : Set (Fin n → Fin 2))) :
    #ℱ ≤ Finset.katonaBound n t :=
  (forall_isWordTIntersecting_right_zero_le_iff_isTIntersecting n t (Finset.katonaBound n t)).mpr
    (fun _ h𝒜 ↦ by
      simpa using Finset.card_le_katonaBound_of_isTIntersecting ht (by simpa using htn) h𝒜) ℱ hℱ

/-- Exact extremal cardinality for `(0, t)`-intersecting binary sequences when `1 ≤ t ≤ n`:
`maxTupleTInterCard n 2 ![0, t] = Finset.katonaBound n t`. -/
theorem maxTupleTInterCard_two_right_zero {n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    maxTupleTInterCard n 2 ![0, t] = Finset.katonaBound n t := by
  simpa only [pi_single_one_eq_vec] using maxTupleTInterCard_two_single ht htn 1

end BaseCasesAndKatona

/-! ### 5. Non-vacuity and sharpness witness -/

section Witnesses

/-- Concrete non-vacuity and sharpness witness on `Fin 4 → Fin 2` and `Fin 3 → Fin 2` verifying
the `(1, 1)`, `q = 1`, and `(2, 0)` Katona extremal evaluations together with the parity/sum
maximizer structure on `Fin 4`. -/
theorem exists_case_two_witness :
    Nontrivial (Fin 4 → Fin 2) ∧ maxTupleTInterCard 4 2 ![1, 1] = 4 ∧
      pMax 4 2 ![1, 1] = 1 / 4 ∧ maxTupleTInterCard 3 2 ![1, 1] = 2 ∧
      maxTupleTInterCard 4 2 ![2, 0] = Finset.katonaBound 4 2 ∧
      maxTupleTInterCard 4 2 ![0, 2] = Finset.katonaBound 4 2 ∧ Finset.katonaBound 4 2 = 5 ∧
      (∃ X₁ X₂ : Finset (Fin 4),
        Disjoint X₁ X₂ ∧ #X₁ % 2 = 1 ∧ #X₂ % 2 = 1 ∧ (#X₁ + #X₂ = 4 ∨ #X₁ + #X₂ = 3) ∧
          #(Finset.franklBinaryFamily X₁ X₂ 1 1) = Finset.franklBinaryMax 4 1 1) := by
  have h4_11 : maxTupleTInterCard 4 2 ![1, 1] = 4 := by
    simpa using maxTupleTInterCard_two_one_one (by omega : 2 ≤ 4)
  have hkat : Finset.katonaBound 4 2 = 5 := by
    rw [Finset.katonaBound_of_even (by decide : Even (4 + 2))]; decide
  exact ⟨inferInstance, h4_11, by rw [pMax_def, h4_11]; norm_num,
    maxTupleTInterCard_two_add_one 1 1, maxTupleTInterCard_two_left_zero (by omega) (by omega),
    maxTupleTInterCard_two_right_zero (by omega) (by omega), hkat,
    exists_franklBinaryFamily_eq_franklBinaryMax_parity_sum (n := 4) (t₁ := 1) (t₂ := 1)
      le_rfl le_rfl (by omega)⟩

end Witnesses

end Papers.arxiv_2408_08221
