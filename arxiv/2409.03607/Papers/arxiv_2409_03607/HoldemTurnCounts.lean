module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stewart N. Ethier, "Variance reduction in
   Texas hold'em and in video poker", arXiv:2409.03607, https://arxiv.org/abs/2409.03607.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2409_03607.HoldemTurnData
public import Papers.arxiv_2409_03607.HoldemTurnHandClass
public import Papers.arxiv_2409_03607.PokerHands
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Subset-Count Formula, Footnote 1, Errata, and Table 4 Bounds for Example 3

This module formalizes the subset-count win formula `p(m)` for arbitrary subsets `S ⊆ ex2Rem45`,
initial win/loss pair counts (`139 / 990`), Footnote 1 TV-camera probability (`97 / 666`), both
printed-formula errata in Section 2.2 of `arXiv:2409.03607`, the true two-run joint probability
(`38 / 2365`), and the Table 4 rational and 6-decimal standard deviation bounds, under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ex2SubsetCounts`, `ex2TrueWinPairs`, `ex2TrueP`: exact subset-count win-pair formula `p(m)`.
- `ex2_subset_winPairs_card`, `ex2_init_counts_and_winPairs`: exact winning-pair formula for
  every subset `S ⊆ ex2Rem45` and initial evaluation `139 / 990`.
- `ex2TVMucked8`, `ex2TVRem37`, `ex2TVCounts`, `ex2_footnote1_tv_prob`: Footnote 1 verification
  (`97 / 666`).
- `ex2PrintedP`, `ex2_printedP_counterexample`, `ex2PrintedJointProb`,
  `ex2_printedJointProb_counterexample`: counterexamples to both printed formulas in Section 2.2.
- `ex2Sub2Counts`, `ex2TrueJointProb`, `ex2_trueJointProb_eq`: true two-run joint win
  probability (`38 / 2365`).
- `ex2VarFormula`, `table3_mean_bound`, `table3_bounds_one`..`table3_bounds_four`,
  `ex2_fourRuns_zscore_bound`: Table 4 bounds and `3.68` z-score check.

## Axioms and verification

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open Finset

/-! ### Subset-Count Formula `p(m)` for Arbitrary Subsets `S ⊆ ex2Rem45` -/

/-- Vector `v k = (S ∩ ex2Subset k).card` of remaining card counts in the 11 subsets. -/
@[expose]
def ex2SubsetCounts (S : Finset Card) (k : Fin 11) : ℕ :=
  (S ∩ ex2Subset k).card

@[simp]
theorem ex2SubsetCounts_apply (S : Finset Card) (k : Fin 11) :
    ex2SubsetCounts S k = (S ∩ ex2Subset k).card := by
  rfl

/-- True numerator of Player 1's winning-pair count as a function of subset counts `v`. -/
@[expose]
def ex2TrueWinPairs (v : Fin 11 → ℕ) : ℕ :=
  let m := ∑ k : Fin 11, v k
  v 3 * v 5 + Nat.choose (v 2) 2 + v 2 * (m - v 2 - v 8) + Nat.choose (v 7) 2 +
    (Nat.choose (v 3 + v 5 + v 9) 2 - v 3 * v 5) +
    ((v 3 + v 4) * (v 5 + v 6) - v 3 * v 5)

theorem ex2TrueWinPairs_def (v : Fin 11 → ℕ) :
    ex2TrueWinPairs v =
      let m := ∑ k : Fin 11, v k
      v 3 * v 5 + Nat.choose (v 2) 2 + v 2 * (m - v 2 - v 8) + Nat.choose (v 7) 2 +
        (Nat.choose (v 3 + v 5 + v 9) 2 - v 3 * v 5) +
        ((v 3 + v 4) * (v 5 + v 6) - v 3 * v 5) := by
  rfl

/-- True probability `p(v)` that Player 1 wins on a random 2-card draw from subset counts `v`. -/
noncomputable def ex2TrueP (v : Fin 11 → ℕ) : ℝ :=
  let m := ∑ k : Fin 11, v k
  (ex2TrueWinPairs v : ℝ) / (Nat.choose m 2 : ℝ)

theorem ex2TrueP_def (v : Fin 11 → ℕ) :
    ex2TrueP v =
      let m := ∑ k : Fin 11, v k
      (ex2TrueWinPairs v : ℝ) / (Nat.choose m 2 : ℝ) := by
  rfl

private lemma card_eq_sum_ex2SubsetCounts {S : Finset Card} (hS : S ⊆ ex2Rem45) :
    S.card = ∑ k : Fin 11, ex2SubsetCounts S k := by
  have hpart : S = Finset.univ.biUnion (fun k : Fin 11 ↦ S ∩ ex2Subset k) := by
    ext c
    simp only [mem_biUnion, mem_univ, mem_inter, true_and]
    constructor
    · intro hc
      rcases mem_biUnion.mp (ex2Subset_biUnion ▸ hS hc) with ⟨k, _, hck⟩
      exact ⟨k, hc, hck⟩
    · rintro ⟨_, hc, _⟩; exact hc
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 11))
      (fun k ↦ S ∩ ex2Subset k) := fun i _ j _ hij ↦
    (ex2Subset_pairwiseDisjoint (mem_univ i) (mem_univ j) hij).mono inter_subset_right
      inter_subset_right
  conv_lhs => rw [hpart, card_biUnion hdisj]
  rfl

private lemma card_filter_or {α : Type*} (A : Finset α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hdisj : ∀ x ∈ A, ¬ (P x ∧ Q x)) :
    (A.filter (fun x ↦ P x ∨ Q x)).card = (A.filter P).card + (A.filter Q).card := by
  classical
  have hu : A.filter (fun x ↦ P x ∨ Q x) = A.filter P ∪ A.filter Q := by
    ext x; simp only [mem_filter, mem_union]; tauto
  have hd : Disjoint (A.filter P) (A.filter Q) := by
    rw [disjoint_left]
    intro x hxP hxQ
    exact hdisj x (mem_filter.mp hxP).1 ⟨(mem_filter.mp hxP).2, (mem_filter.mp hxQ).2⟩
  rw [hu, card_union_of_disjoint hd]

private lemma ex2Cases_disjoint {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ¬ (ex2CaseA d ∧ (ex2CaseB d ∨ ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d)) ∧
    ¬ (ex2CaseB d ∧ (ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d)) ∧
    ¬ (ex2CaseC d ∧ (ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d)) ∧
    ¬ (ex2CaseD d ∧ (ex2CaseE d ∨ ex2CaseF d)) ∧
    ¬ (ex2CaseE d ∧ ex2CaseF d) := by
  have hdCard : d.card = 2 := (mem_powersetCard.mp hd).2
  have hnot_king_D : ∀ {x : Card}, x ∈ ex2Subset 2 → x ∉ ex2Subset 7 := by decide
  have hnot_king_E : ∀ {x : Card}, x ∈ ex2Subset 2 →
      x ∉ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 := by decide
  have hnot_king_F1 : ∀ {x : Card}, x ∈ ex2Subset 2 →
      x ∉ ex2Subset 3 ∪ ex2Subset 4 := by decide
  have hnot_king_F2 : ∀ {x : Card}, x ∈ ex2Subset 2 →
      x ∉ ex2Subset 5 ∪ ex2Subset 6 := by decide
  have hnot_D_E : ∀ {x : Card}, x ∈ ex2Subset 7 →
      x ∉ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 := by decide
  have hnot_D_F1 : ∀ {x : Card}, x ∈ ex2Subset 7 →
      x ∉ ex2Subset 3 ∪ ex2Subset 4 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ex2CaseA_def, ex2CaseB_def, ex2CaseC_def, ex2CaseD_def, ex2CaseE_def, ex2CaseF_def]
    rintro ⟨rfl, hrest⟩
    rcases hrest with hB | hC | hD | hE | hF
    · revert hB; decide
    · rcases hC with ⟨k, hk, _, _, heq⟩
      have hkm : k ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
        heq ▸ mem_insert_self k _
      rcases mem_insert.mp hkm with rfl | hkm'
      · revert hk; decide
      · rw [mem_singleton.mp hkm'] at hk; revert hk; decide
    · revert hD; decide
    · exact hE.2 rfl
    · exact hF.2 rfl
  · rw [ex2CaseB_def, ex2CaseC_def, ex2CaseD_def, ex2CaseE_def, ex2CaseF_def]
    rintro ⟨rfl, hrest⟩
    rcases hrest with hC | hD | hE | hF
    · rcases hC with ⟨_, _, y, hy, heq⟩
      have hym : y ∈ ({cardDiamond rankKing, cardHeart rankKing} : Finset Card) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self y)
      have hy2 : y ∈ ex2Subset 2 := by
        rcases mem_insert.mp hym with rfl | hym'
        · decide
        · rw [mem_singleton.mp hym']; decide
      exact (mem_sdiff.mp hy).2 (mem_union_left _ hy2)
    · revert hD; decide
    · exact hnot_king_E (by decide : cardDiamond rankKing ∈ ex2Subset 2) (hE.1 (by simp))
    · rcases hF with ⟨⟨q, hq, _, _, heq⟩, _⟩
      have hqm : q ∈ ({cardDiamond rankKing, cardHeart rankKing} : Finset Card) :=
        heq ▸ mem_insert_self q _
      rcases mem_insert.mp hqm with rfl | hqm'
      · revert hq; decide
      · rw [mem_singleton.mp hqm'] at hq; revert hq; decide
  · rw [ex2CaseC_def, ex2CaseD_def, ex2CaseE_def, ex2CaseF_def]
    rintro ⟨⟨k, hk, y, _, rfl⟩, hrest⟩
    have hk_in : k ∈ ({k, y} : Finset Card) := mem_insert_self k {y}
    rcases hrest with hD | hE | hF
    · exact hnot_king_D hk (hD hk_in)
    · exact hnot_king_E hk (hE.1 hk_in)
    · rcases hF with ⟨⟨q, hq, j, hj, heq⟩, _⟩
      have hkm : k ∈ ({q, j} : Finset Card) := heq ▸ hk_in
      rcases mem_insert.mp hkm with rfl | hkm'
      · exact hnot_king_F1 hk hq
      · rw [mem_singleton.mp hkm'] at hk; exact hnot_king_F2 hk hj
  · rw [ex2CaseD_def, ex2CaseE_def, ex2CaseF_def]
    rintro ⟨hD, hrest⟩
    rcases hrest with hE | hF
    · obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < d.card)
      exact hnot_D_E (hD hx) (hE.1 hx)
    · rcases hF with ⟨⟨q, hq, j, hj, rfl⟩, _⟩
      exact hnot_D_F1 (hD (mem_insert_self q {j})) hq
  · rw [ex2CaseE_def, ex2CaseF_def]
    rintro ⟨⟨hE, hne⟩, ⟨⟨q, hq, j, hj, rfl⟩, _⟩⟩
    have hqE : q ∈ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 := hE (mem_insert_self q {j})
    have hjE : j ∈ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 :=
      hE (mem_insert_of_mem (mem_singleton_self j))
    have hinterQ : (ex2Subset 3 ∪ ex2Subset 4) ∩ (ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9) =
        {cardSpade rankQueen} := by decide
    have hinterJ : (ex2Subset 5 ∪ ex2Subset 6) ∩ (ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9) =
        {cardSpade rankJack} := by decide
    have hq_eq : q = cardSpade rankQueen := mem_singleton.mp (hinterQ ▸ mem_inter.mpr ⟨hq, hqE⟩)
    have hj_eq : j = cardSpade rankJack := mem_singleton.mp (hinterJ ▸ mem_inter.mpr ⟨hj, hjE⟩)
    exact hne (by rw [hq_eq, hj_eq])

private lemma card_filter_ex2CaseA (S : Finset Card) [DecidablePred ex2CaseA] :
    ((S.powersetCard 2).filter ex2CaseA).card = ex2SubsetCounts S 3 * ex2SubsetCounts S 5 := by
  let q := cardSpade rankQueen
  let j := cardSpade rankJack
  have hqj : q ≠ j := by decide
  have hs3 : ex2Subset 3 = {q} := ex2Subset_three_def
  have hs5 : ex2Subset 5 = {j} := ex2Subset_five_def
  by_cases hq : q ∈ S
  · by_cases hj : j ∈ S
    · have hfilt : (S.powersetCard 2).filter ex2CaseA = {{q, j}} := by
        ext d
        simp only [mem_filter, mem_powersetCard, ex2CaseA_def, mem_singleton]
        refine ⟨fun h ↦ h.2, ?_⟩
        rintro rfl
        refine ⟨⟨fun x hx ↦ ?_, card_pair hqj⟩, rfl⟩
        rcases mem_insert.mp hx with rfl | hx'
        · exact hq
        · rw [mem_singleton.mp hx']; exact hj
      have h3 : S ∩ ex2Subset 3 = {q} := by rw [hs3]; ext x; simp [hq]
      have h5 : S ∩ ex2Subset 5 = {j} := by rw [hs5]; ext x; simp [hj]
      simp only [hfilt, card_singleton, ex2SubsetCounts_apply, h3, h5]
    · have hfilt : (S.powersetCard 2).filter ex2CaseA = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro d hd hcA
        rw [ex2CaseA_def] at hcA; subst hcA
        exact hj ((mem_powersetCard.mp hd).1 (by simp [j]))
      have h5 : S ∩ ex2Subset 5 = ∅ := by rw [hs5]; ext x; simp [hj]
      simp only [hfilt, card_empty, ex2SubsetCounts_apply, h5, mul_zero]
  · have hfilt : (S.powersetCard 2).filter ex2CaseA = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro d hd hcA
      rw [ex2CaseA_def] at hcA; subst hcA
      exact hq ((mem_powersetCard.mp hd).1 (by simp [q]))
    have h3 : S ∩ ex2Subset 3 = ∅ := by rw [hs3]; ext x; simp [hq]
    simp only [hfilt, card_empty, ex2SubsetCounts_apply, h3, zero_mul]

private lemma card_filter_ex2CaseB (S : Finset Card) [DecidablePred ex2CaseB] :
    ((S.powersetCard 2).filter ex2CaseB).card = Nat.choose (ex2SubsetCounts S 2) 2 := by
  have hfilt : (S.powersetCard 2).filter ex2CaseB = (S ∩ ex2Subset 2).powersetCard 2 := by
    ext d
    simp only [mem_filter, mem_powersetCard, ex2CaseB_def, subset_inter_iff]
    refine ⟨fun ⟨⟨hdS, hdCard⟩, heq⟩ ↦ ⟨⟨hdS, by rw [heq]; decide⟩, hdCard⟩, ?_⟩
    rintro ⟨⟨hdS, hdSub2⟩, hdCard⟩
    refine ⟨⟨hdS, hdCard⟩, eq_of_subset_of_card_le hdSub2 (by rw [hdCard]; decide)⟩
  rw [hfilt, Finset.card_powersetCard, ex2SubsetCounts_apply]

private lemma card_filter_ex2CaseC {S : Finset Card} (hS : S ⊆ ex2Rem45)
    [DecidablePred ex2CaseC] :
    ((S.powersetCard 2).filter ex2CaseC).card =
      ex2SubsetCounts S 2 * (S.card - ex2SubsetCounts S 2 - ex2SubsetCounts S 8) := by
  let K := S ∩ ex2Subset 2
  let Y := S ∩ (ex2Rem45 \ (ex2Subset 2 ∪ ex2Subset 8))
  have hKY_disj : Disjoint K Y := by
    rw [disjoint_left]; intro x hxK hxY
    simp only [K, Y, mem_inter, mem_sdiff, mem_union] at hxK hxY
    exact hxY.2.2 (Or.inl hxK.2)
  have hY_eq : Y = S \ ((S ∩ ex2Subset 2) ∪ (S ∩ ex2Subset 8)) := by
    ext x; simp only [Y, mem_inter, mem_sdiff, mem_union]
    exact ⟨fun ⟨hxS, _, hnot⟩ ↦ ⟨hxS, fun h ↦ hnot (by tauto)⟩,
      fun ⟨hxS, hnot⟩ ↦ ⟨hxS, hS hxS, fun h ↦ hnot (by tauto)⟩⟩
  have h28_disj : Disjoint (S ∩ ex2Subset 2) (S ∩ ex2Subset 8) :=
    (ex2Subset_pairwiseDisjoint (mem_univ (2 : Fin 11)) (mem_univ (8 : Fin 11))
      (by decide)).mono inter_subset_right inter_subset_right
  have hY_card : Y.card = S.card - ex2SubsetCounts S 2 - ex2SubsetCounts S 8 := by
    rw [hY_eq, card_sdiff_of_subset (union_subset inter_subset_left inter_subset_left),
      card_union_of_disjoint h28_disj, Nat.sub_sub]; rfl
  have hbij : (K ×ˢ Y).card = ((S.powersetCard 2).filter ex2CaseC).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset Card)) ?_ ?_ ?_
    · rintro ⟨k, y⟩ hp
      rcases mem_product.mp hp with ⟨hk, hy⟩
      have hne : k ≠ y := fun heq ↦ disjoint_left.mp hKY_disj hk (heq ▸ hy)
      simp only [mem_filter, mem_powersetCard, ex2CaseC_def]
      refine ⟨⟨fun x hx ↦ ?_, card_pair hne⟩, k, (mem_inter.mp hk).2, y, (mem_inter.mp hy).2, rfl⟩
      rcases mem_insert.mp hx with rfl | hx'
      · exact (mem_inter.mp hk).1
      · rw [mem_singleton.mp hx']; exact (mem_inter.mp hy).1
    · rintro ⟨k₁, y₁⟩ hp₁ ⟨k₂, y₂⟩ hp₂ heq
      rcases mem_product.mp hp₁ with ⟨hk₁, hy₁⟩
      rcases mem_product.mp hp₂ with ⟨hk₂, hy₂⟩
      have hk1_mem : k₁ ∈ ({k₂, y₂} : Finset Card) := heq ▸ mem_insert_self k₁ {y₁}
      have hy1_mem : y₁ ∈ ({k₂, y₂} : Finset Card) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self y₁)
      have hk1_eq : k₁ = k₂ := (mem_insert.mp hk1_mem).elim id fun h ↦
        absurd (mem_singleton.mp h ▸ hy₂) (disjoint_left.mp hKY_disj hk₁)
      have hy1_eq : y₁ = y₂ := (mem_insert.mp hy1_mem).elim (fun h ↦
        absurd (h ▸ hk₂) (disjoint_right.mp hKY_disj hy₁)) mem_singleton.mp
      exact Prod.ext hk1_eq hy1_eq
    · intro d hd
      simp only [mem_filter, mem_powersetCard, ex2CaseC_def] at hd
      rcases hd with ⟨⟨hdS, _⟩, k, hk2, y, hyR, rfl⟩
      refine ⟨(k, y), mem_product.mpr ⟨mem_inter.mpr ⟨hdS (by simp), hk2⟩,
        mem_inter.mpr ⟨hdS (by simp), hyR⟩⟩, rfl⟩
  rw [← hbij, card_product, hY_card]; rfl

private lemma card_filter_ex2CaseD (S : Finset Card) [DecidablePred ex2CaseD] :
    ((S.powersetCard 2).filter ex2CaseD).card = Nat.choose (ex2SubsetCounts S 7) 2 := by
  have hfilt : (S.powersetCard 2).filter ex2CaseD = (S ∩ ex2Subset 7).powersetCard 2 := by
    ext d; simp only [mem_filter, mem_powersetCard, ex2CaseD_def, subset_inter_iff]; tauto
  rw [hfilt, Finset.card_powersetCard, ex2SubsetCounts_apply]

private lemma card_filter_ex2CaseE (S : Finset Card) [DecidablePred ex2CaseE] :
    ((S.powersetCard 2).filter ex2CaseE).card =
      Nat.choose (ex2SubsetCounts S 3 + ex2SubsetCounts S 5 + ex2SubsetCounts S 9) 2 -
        ex2SubsetCounts S 3 * ex2SubsetCounts S 5 := by
  let F := S ∩ (ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9)
  let q := cardSpade rankQueen
  let j := cardSpade rankJack
  have hqj : q ≠ j := by decide
  have hs3 : ex2Subset 3 = {q} := ex2Subset_three_def
  have hs5 : ex2Subset 5 = {j} := ex2Subset_five_def
  have hd35 : Disjoint (S ∩ ex2Subset 3) (S ∩ ex2Subset 5) :=
    (ex2Subset_pairwiseDisjoint (mem_univ (3 : Fin 11)) (mem_univ (5 : Fin 11))
      (by decide)).mono inter_subset_right inter_subset_right
  have hd35_9 : Disjoint ((S ∩ ex2Subset 3) ∪ (S ∩ ex2Subset 5)) (S ∩ ex2Subset 9) :=
    disjoint_union_left.mpr ⟨
      (ex2Subset_pairwiseDisjoint (mem_univ (3 : Fin 11)) (mem_univ (9 : Fin 11))
        (by decide)).mono inter_subset_right inter_subset_right,
      (ex2Subset_pairwiseDisjoint (mem_univ (5 : Fin 11)) (mem_univ (9 : Fin 11))
        (by decide)).mono inter_subset_right inter_subset_right⟩
  have hFeq : F = (S ∩ ex2Subset 3) ∪ (S ∩ ex2Subset 5) ∪ (S ∩ ex2Subset 9) := by
    ext x; simp only [F, mem_inter, mem_union]; tauto
  have hFcard : F.card = ex2SubsetCounts S 3 + ex2SubsetCounts S 5 + ex2SubsetCounts S 9 := by
    rw [hFeq, card_union_of_disjoint hd35_9, card_union_of_disjoint hd35]; rfl
  have hfilt : (S.powersetCard 2).filter ex2CaseE = (F.powersetCard 2).erase {q, j} := by
    ext d; simp only [mem_filter, mem_powersetCard, ex2CaseE_def, mem_erase]
    have hsubF : d ⊆ F ↔ d ⊆ S ∧ d ⊆ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 := subset_inter_iff
    rw [hsubF]; tauto
  rw [hfilt]
  by_cases hqj_mem : {q, j} ∈ F.powersetCard 2
  · have hsub_qj : ({q, j} : Finset Card) ⊆ F := (mem_powersetCard.mp hqj_mem).1
    have hqS : q ∈ S := (mem_inter.mp (hsub_qj (mem_insert_self q {j}))).1
    have hjS : j ∈ S := (mem_inter.mp (hsub_qj (mem_insert_of_mem (mem_singleton_self j)))).1
    have h3 : S ∩ ex2Subset 3 = {q} := by rw [hs3]; ext x; simp [hqS]
    have h5 : S ∩ ex2Subset 5 = {j} := by rw [hs5]; ext x; simp [hjS]
    simp only [card_erase_of_mem hqj_mem, Finset.card_powersetCard, hFcard,
      ex2SubsetCounts_apply, h3, h5, card_singleton]
  · rw [erase_eq_of_notMem hqj_mem, Finset.card_powersetCard, hFcard]
    have hzero : ex2SubsetCounts S 3 * ex2SubsetCounts S 5 = 0 := by
      by_cases hqS : q ∈ S
      · have hjS : j ∉ S := fun hjS ↦ hqj_mem (mem_powersetCard.mpr ⟨fun x hx ↦ ?_, card_pair hqj⟩)
        · have h5 : S ∩ ex2Subset 5 = ∅ := by rw [hs5]; ext x; simp [hjS]
          simp only [ex2SubsetCounts_apply, h5, card_empty, mul_zero]
        · rcases mem_insert.mp hx with rfl | hx'
          · exact mem_inter.mpr ⟨hqS, mem_union_left _ (mem_union_left _ (by simp [hs3]))⟩
          · rw [mem_singleton.mp hx']
            exact mem_inter.mpr ⟨hjS, mem_union_left _ (mem_union_right _ (by simp [hs5]))⟩
      · have h3 : S ∩ ex2Subset 3 = ∅ := by rw [hs3]; ext x; simp [hqS]
        simp only [ex2SubsetCounts_apply, h3, card_empty, zero_mul]
    rw [hzero, Nat.sub_zero]

private lemma card_filter_ex2CaseF (S : Finset Card) [DecidablePred ex2CaseF] :
    ((S.powersetCard 2).filter ex2CaseF).card =
      (ex2SubsetCounts S 3 + ex2SubsetCounts S 4) * (ex2SubsetCounts S 5 + ex2SubsetCounts S 6) -
        ex2SubsetCounts S 3 * ex2SubsetCounts S 5 := by
  let Q := S ∩ (ex2Subset 3 ∪ ex2Subset 4)
  let J := S ∩ (ex2Subset 5 ∪ ex2Subset 6)
  let q₀ := cardSpade rankQueen
  let j₀ := cardSpade rankJack
  have hs3 : ex2Subset 3 = {q₀} := ex2Subset_three_def
  have hs5 : ex2Subset 5 = {j₀} := ex2Subset_five_def
  have hQJ_disj : Disjoint Q J := by
    refine disjoint_left.mpr fun x hxQ hxJ ↦ ?_
    have hdisj : Disjoint (ex2Subset 3 ∪ ex2Subset 4) (ex2Subset 5 ∪ ex2Subset 6) := by decide
    exact disjoint_left.mp hdisj (mem_inter.mp hxQ).2 (mem_inter.mp hxJ).2
  have hQcard : Q.card = ex2SubsetCounts S 3 + ex2SubsetCounts S 4 := by
    have hEq : Q = (S ∩ ex2Subset 3) ∪ (S ∩ ex2Subset 4) := by
      ext x; simp only [Q, mem_inter, mem_union]; tauto
    have hd : Disjoint (S ∩ ex2Subset 3) (S ∩ ex2Subset 4) :=
      (ex2Subset_pairwiseDisjoint (mem_univ (3 : Fin 11)) (mem_univ (4 : Fin 11))
        (by decide)).mono inter_subset_right inter_subset_right
    rw [hEq, card_union_of_disjoint hd]; rfl
  have hJcard : J.card = ex2SubsetCounts S 5 + ex2SubsetCounts S 6 := by
    have hEq : J = (S ∩ ex2Subset 5) ∪ (S ∩ ex2Subset 6) := by
      ext x; simp only [J, mem_inter, mem_union]; tauto
    have hd : Disjoint (S ∩ ex2Subset 5) (S ∩ ex2Subset 6) :=
      (ex2Subset_pairwiseDisjoint (mem_univ (5 : Fin 11)) (mem_univ (6 : Fin 11))
        (by decide)).mono inter_subset_right inter_subset_right
    rw [hEq, card_union_of_disjoint hd]; rfl
  have hbij : ((Q ×ˢ J).erase (q₀, j₀)).card = ((S.powersetCard 2).filter ex2CaseF).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset Card)) ?_ ?_ ?_
    · rintro ⟨q, j⟩ hp
      rcases mem_erase.mp hp with ⟨hne_pair, hpQJ⟩
      rcases mem_product.mp hpQJ with ⟨hq, hj⟩
      have hne : q ≠ j := fun heq ↦ disjoint_left.mp hQJ_disj hq (heq ▸ hj)
      simp only [mem_filter, mem_powersetCard, ex2CaseF_def]
      refine ⟨⟨fun x hx ↦ ?_, card_pair hne⟩,
          ⟨q, (mem_inter.mp hq).2, j, (mem_inter.mp hj).2, rfl⟩, ?_⟩
      · rcases mem_insert.mp hx with rfl | hx'
        · exact (mem_inter.mp hq).1
        · rw [mem_singleton.mp hx']; exact (mem_inter.mp hj).1
      · intro heq_set
        have hq_mem : q ∈ ({q₀, j₀} : Finset Card) := heq_set ▸ mem_insert_self q {j}
        have hj_mem : j ∈ ({q₀, j₀} : Finset Card) :=
          heq_set ▸ mem_insert_of_mem (mem_singleton_self j)
        have hq_not_j0 : q ≠ j₀ := by
          intro h; have hm : j₀ ∈ ex2Subset 3 ∪ ex2Subset 4 := h ▸ (mem_inter.mp hq).2
          revert hm; decide
        have hj_not_q0 : j ≠ q₀ := by
          intro h; have hm : q₀ ∈ ex2Subset 5 ∪ ex2Subset 6 := h ▸ (mem_inter.mp hj).2
          revert hm; decide
        have hq_eq : q = q₀ :=
          (mem_insert.mp hq_mem).elim id fun h ↦ absurd (mem_singleton.mp h) hq_not_j0
        have hj_eq : j = j₀ :=
          (mem_insert.mp hj_mem).elim (fun h ↦ absurd h hj_not_q0) mem_singleton.mp
        exact hne_pair (Prod.ext hq_eq hj_eq)
    · rintro ⟨q₁, j₁⟩ hp₁ ⟨q₂, j₂⟩ hp₂ heq
      rcases mem_product.mp (mem_erase.mp hp₁).2 with ⟨hq₁, hj₁⟩
      rcases mem_product.mp (mem_erase.mp hp₂).2 with ⟨hq₂, hj₂⟩
      have hq1_mem : q₁ ∈ ({q₂, j₂} : Finset Card) := heq ▸ mem_insert_self q₁ {j₁}
      have hj1_mem : j₁ ∈ ({q₂, j₂} : Finset Card) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self j₁)
      have hq1_eq : q₁ = q₂ := (mem_insert.mp hq1_mem).elim id fun h ↦
        absurd (mem_singleton.mp h ▸ hj₂) (disjoint_left.mp hQJ_disj hq₁)
      have hj1_eq : j₁ = j₂ := (mem_insert.mp hj1_mem).elim (fun h ↦
        absurd (h ▸ hq₂) (disjoint_right.mp hQJ_disj hj₁)) mem_singleton.mp
      exact Prod.ext hq1_eq hj1_eq
    · intro d hd
      simp only [mem_filter, mem_powersetCard, ex2CaseF_def] at hd
      rcases hd with ⟨⟨hdS, _⟩, ⟨q, hqQ, j, hjJ, rfl⟩, hne_set⟩
      refine ⟨(q, j), mem_erase.mpr ⟨fun hp_eq ↦ ?_,
        mem_product.mpr ⟨mem_inter.mpr ⟨hdS (by simp), hqQ⟩,
          mem_inter.mpr ⟨hdS (by simp), hjJ⟩⟩⟩, rfl⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      exact hne_set rfl
  rw [← hbij]
  by_cases hp_mem : (q₀, j₀) ∈ Q ×ˢ J
  · rcases mem_product.mp hp_mem with ⟨hqQ, hjJ⟩
    have h3 : S ∩ ex2Subset 3 = {q₀} := by rw [hs3]; ext x; simp [(mem_inter.mp hqQ).1]
    have h5 : S ∩ ex2Subset 5 = {j₀} := by rw [hs5]; ext x; simp [(mem_inter.mp hjJ).1]
    simp only [card_erase_of_mem hp_mem, card_product, hQcard, hJcard,
      ex2SubsetCounts_apply, h3, h5, card_singleton]
  · rw [erase_eq_of_notMem hp_mem, card_product, hQcard, hJcard]
    have hzero : ex2SubsetCounts S 3 * ex2SubsetCounts S 5 = 0 := by
      by_cases hqS : q₀ ∈ S
      · have hjS : j₀ ∉ S := fun hjS ↦ hp_mem (mem_product.mpr
          ⟨mem_inter.mpr ⟨hqS, mem_union_left _ (by simp [hs3])⟩,
           mem_inter.mpr ⟨hjS, mem_union_left _ (by simp [hs5])⟩⟩)
        have h5 : S ∩ ex2Subset 5 = ∅ := by rw [hs5]; ext x; simp [hjS]
        simp only [ex2SubsetCounts_apply, h5, card_empty, mul_zero]
      · have h3 : S ∩ ex2Subset 3 = ∅ := by rw [hs3]; ext x; simp [hqS]
        simp only [ex2SubsetCounts_apply, h3, card_empty, zero_mul]
    rw [hzero, Nat.sub_zero]

/-- Exact formula for the number of Player 1 winning pairs in `S.powersetCard 2` for EVERY
subset `S ⊆ ex2Rem45`, in terms of the 11 subset counts `ex2SubsetCounts S`. -/
theorem ex2_subset_winPairs_card {S : Finset Card} (hS : S ⊆ ex2Rem45) :
    ((S.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
      ex2TrueWinPairs (ex2SubsetCounts S) := by
  classical
  have hfilt_eq :
      (S.powersetCard 2).filter
          (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d))) =
        (S.powersetCard 2).filter
          (fun d ↦
            ex2CaseA d ∨ ex2CaseB d ∨ ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d) := by
    refine Finset.filter_congr fun d hd ↦ ?_
    exact (ex2_p1_win_iff d (powersetCard_mono hS hd)).trans (ex2WinCond_def d)
  rw [hfilt_eq]
  have hdisj : ∀ d ∈ S.powersetCard 2,
      ¬ (ex2CaseA d ∧ (ex2CaseB d ∨ ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d)) ∧
      ¬ (ex2CaseB d ∧ (ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d)) ∧
      ¬ (ex2CaseC d ∧ (ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d)) ∧
      ¬ (ex2CaseD d ∧ (ex2CaseE d ∨ ex2CaseF d)) ∧
      ¬ (ex2CaseE d ∧ ex2CaseF d) := fun d hd ↦ ex2Cases_disjoint (powersetCard_mono hS hd)
  rw [card_filter_or _ _ _ (fun d hd ↦ (hdisj d hd).1),
    card_filter_or _ _ _ (fun d hd ↦ (hdisj d hd).2.1),
    card_filter_or _ _ _ (fun d hd ↦ (hdisj d hd).2.2.1),
    card_filter_or _ _ _ (fun d hd ↦ (hdisj d hd).2.2.2.1),
    card_filter_or _ _ _ (fun d hd ↦ (hdisj d hd).2.2.2.2),
    card_filter_ex2CaseA, card_filter_ex2CaseB, card_filter_ex2CaseC hS,
    card_filter_ex2CaseD, card_filter_ex2CaseE, card_filter_ex2CaseF,
    ex2TrueWinPairs_def, card_eq_sum_ex2SubsetCounts hS]
  dsimp only
  omega

/-- Initially (`S = ex2Rem45`), there are `139` winning turn-river pairs and `851` losing pairs
out of `990`, giving win probability `139 / 990`. -/
theorem ex2_init_counts_and_winPairs :
    ex2SubsetCounts ex2Rem45 = ex2InitCounts ∧
      ((ex2Rem45.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
        139 ∧
      ((ex2Rem45.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)))).card =
        851 ∧
      ex2TrueP ex2InitCounts = 139 / 990 := by
  have hsc : ex2SubsetCounts ex2Rem45 = ex2InitCounts := by
    funext k
    rw [ex2SubsetCounts_apply, inter_eq_right.mpr (ex2Subset_subset_ex2Rem45 k), ex2Subset_card]
  have hwin :
      ((ex2Rem45.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
        139 := by
    rw [ex2_subset_winPairs_card Subset.rfl, hsc]
    decide
  have hlose :
      ((ex2Rem45.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)))).card =
        851 := by
    have hcomp :
        (ex2Rem45.powersetCard 2).filter
          (fun d ↦ bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P2 ∪ (ex2Flop ∪ d))) =
        (ex2Rem45.powersetCard 2) \
          ((ex2Rem45.powersetCard 2).filter
            (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))) := by
      ext d
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hd, hlt⟩
        exact ⟨hd, fun h ↦ not_lt.mpr (le_of_lt hlt) h.2⟩
      · rintro ⟨hd, hnot⟩
        have hnt := ex2_no_ties d hd
        have hle : ¬ (bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d))) :=
          fun h ↦ hnot ⟨hd, h⟩
        exact ⟨hd, lt_of_le_of_ne (not_lt.mp hle) hnt⟩
    rw [hcomp, card_sdiff_of_subset (filter_subset _ _),
      ex2Rem45_powersetCard_two_card, hwin]
  have hp : ex2TrueP ex2InitCounts = 139 / 990 := by
    rw [ex2TrueP_def]
    have hm : ∑ k : Fin 11, ex2InitCounts k = 45 := sum_ex2InitCounts
    have hw : ex2TrueWinPairs ex2InitCounts = 139 := by decide
    have hc : Nat.choose 45 2 = 990 := by decide
    dsimp only
    rw [hm, hw, hc]
    norm_num
  exact ⟨hsc, hwin, hlose, hp⟩

/-! ### Footnote 1 (`97 / 666`) and Both Source Discrepancies in Example 3 -/

/-- The eight mucked cards exposed by hole-card cameras in Footnote 1 (`5♣-2♥`, `6♥-5♥`, `6♠-3♠`,
`J♠-10♥`). -/
def ex2TVMucked8 : Finset Card :=
  {cardClub rankFive, cardHeart rankTwo, cardHeart rankSix, cardHeart rankFive,
   cardSpade rankSix, cardSpade rankThree, cardSpade rankJack, cardHeart rankTen}

/-- The `37` remaining unseen cards from the TV audience's perspective in Footnote 1. -/
def ex2TVRem37 : Finset Card :=
  ex2Rem45 \ ex2TVMucked8

/-- Subset counts `(1, 2, 2, 1, 3, 0, 3, 2, 1, 5, 17)` after removing the 8 TV-exposed cards. -/
def ex2TVCounts : Fin 11 → ℕ :=
  ![1, 2, 2, 1, 3, 0, 3, 2, 1, 5, 17]

/-- Footnote 1 verification: removing `{5♣, 2♥, 6♥, 5♥, 6♠, 3♠, J♠, 10♥}` leaves `37` cards with
`97` winning turn-river pairs out of `666` on `bestHand7` (`p(1,2,2,1,3,0,3,2,1,5,17) = 97/666`). -/
theorem ex2_footnote1_tv_prob :
    ex2TVMucked8 ⊆ ex2Rem45 ∧
      ex2TVRem37.card = 37 ∧
      (ex2TVRem37.powersetCard 2).card = 666 ∧
      ex2SubsetCounts ex2TVRem37 = ex2TVCounts ∧
      ((ex2TVRem37.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
        97 ∧
      ex2TrueP ex2TVCounts = 97 / 666 := by
  have hsub : ex2TVMucked8 ⊆ ex2Rem45 := by decide
  have hc37 : ex2TVRem37.card = 37 := by decide
  have hc666 : (ex2TVRem37.powersetCard 2).card = 666 := by
    rw [Finset.card_powersetCard, hc37]
    decide
  have hsc : ex2SubsetCounts ex2TVRem37 = ex2TVCounts := by
    funext k
    fin_cases k <;> decide
  have hsub37 : ex2TVRem37 ⊆ ex2Rem45 := sdiff_subset
  have hwin :
      ((ex2TVRem37.powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
        97 := by
    rw [ex2_subset_winPairs_card hsub37, hsc]
    decide
  have hp : ex2TrueP ex2TVCounts = 97 / 666 := by
    rw [ex2TrueP_def]
    have hm : ∑ k : Fin 11, ex2TVCounts k = 37 := by decide
    have hw : ex2TrueWinPairs ex2TVCounts = 97 := by decide
    have hc : Nat.choose 37 2 = 666 := by decide
    dsimp only
    rw [hm, hw, hc]
    norm_num
  exact ⟨hsub, hc37, hc666, hsc, hwin, hp⟩

/-- Printed numerator of `p(m)` on line 215 of `arXiv:2409.03607`, which prints
`m₁(m - m₃ - m₉)` (`v 0 * (m - v 2 - v 8)`) instead of `m₃(m - m₃ - m₉)`. -/
def ex2PrintedWinPairs (v : Fin 11 → ℕ) : ℕ :=
  let m := ∑ k : Fin 11, v k
  v 3 * v 5 + Nat.choose (v 2) 2 + v 0 * (m - v 2 - v 8) + Nat.choose (v 7) 2 +
    (Nat.choose (v 3 + v 5 + v 9) 2 - v 3 * v 5) +
    ((v 3 + v 4) * (v 5 + v 6) - v 3 * v 5)

/-- Printed formula `p(m)` on lines 213–217 of `arXiv:2409.03607`. -/
noncomputable def ex2PrintedP (v : Fin 11 → ℕ) : ℝ :=
  let m := ∑ k : Fin 11, v k
  (ex2PrintedWinPairs v : ℝ) / (Nat.choose m 2 : ℝ)

/-- Erratum 1 (`arXiv:2409.03607`, line 215): evaluating the printed formula `ex2PrintedP` at
`m = (1, 2, 2, 1, 3, 1, 3, 3, 1, 7, 21)` yields `97 / 990 ≠ 139 / 990`, whereas the true formula
`ex2TrueP` (with `m₃(m - m₃ - m₉)`) yields `139 / 990`. -/
theorem ex2_printedP_counterexample :
    ex2PrintedP ex2InitCounts = 97 / 990 ∧
      ex2PrintedP ex2InitCounts ≠ 139 / 990 ∧
      ex2TrueP ex2InitCounts = 139 / 990 := by
  have hp_print : ex2PrintedP ex2InitCounts = 97 / 990 := by
    rw [ex2PrintedP]
    have hm : ∑ k : Fin 11, ex2InitCounts k = 45 := sum_ex2InitCounts
    have hw : ex2PrintedWinPairs ex2InitCounts = 97 := by decide
    have hc : Nat.choose 45 2 = 990 := by decide
    rw [hm, hw, hc]
    norm_num
  refine ⟨hp_print, ?_, ex2_init_counts_and_winPairs.2.2.2⟩
  rw [hp_print]
  norm_num

/-- Decrement subset counts `v` by one card from subset `i` and one card from subset `j`. -/
@[expose]
def ex2Sub2Counts (v : Fin 11 → ℕ) (i j : Fin 11) : Fin 11 → ℕ :=
  fun k ↦ v k - (if k = i then 1 else 0) - (if k = j then 1 else 0)

theorem ex2Sub2Counts_apply (v : Fin 11 → ℕ) (i j k : Fin 11) :
    ex2Sub2Counts v i j k = v k - (if k = i then 1 else 0) - (if k = j then 1 else 0) := by
  rfl

/-- True two-run joint win probability `\P(R₁ = 1, R₂ = 1)` obtained by conditioning on the 18
subset-pair cases `(a)–(f)` (with `choose m₈ 2 * p(m - 2 e₈)` for event `(d)`). -/
noncomputable def ex2TrueJointProb (v : Fin 11 → ℕ) : ℝ :=
  let m := ∑ k : Fin 11, v k
  ((v 3 * v 5 : ℕ) * ex2TrueP (ex2Sub2Counts v 3 5) +
    (Nat.choose (v 2) 2 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 2) +
    (v 2 * v 0 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 0) +
    (v 2 * v 1 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 1) +
    (v 2 * v 3 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 3) +
    (v 2 * v 4 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 4) +
    (v 2 * v 5 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 5) +
    (v 2 * v 6 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 6) +
    (v 2 * v 7 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 7) +
    (v 2 * v 9 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 9) +
    (v 2 * v 10 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 10) +
    (Nat.choose (v 7) 2 : ℕ) * ex2TrueP (ex2Sub2Counts v 7 7) +
    (v 3 * v 9 : ℕ) * ex2TrueP (ex2Sub2Counts v 3 9) +
    (v 5 * v 9 : ℕ) * ex2TrueP (ex2Sub2Counts v 5 9) +
    (Nat.choose (v 9) 2 : ℕ) * ex2TrueP (ex2Sub2Counts v 9 9) +
    (v 3 * v 6 : ℕ) * ex2TrueP (ex2Sub2Counts v 3 6) +
    (v 4 * v 5 : ℕ) * ex2TrueP (ex2Sub2Counts v 4 5) +
    (v 4 * v 6 : ℕ) * ex2TrueP (ex2Sub2Counts v 4 6)) / (Nat.choose m 2 : ℝ)

/-- Printed formula for `\P(R₁ = 1, R₂ = 1)` on lines 226–232 of `arXiv:2409.03607` (using true
`p`), which duplicates `choose m₁₀ 2 * p(m - 2 e₁₀)` on line 229 in place of
`choose m₈ 2 * p(m - 2 e₈)`. -/
noncomputable def ex2PrintedJointProb (v : Fin 11 → ℕ) : ℝ :=
  let m := ∑ k : Fin 11, v k
  ((v 3 * v 5 : ℕ) * ex2TrueP (ex2Sub2Counts v 3 5) +
    (Nat.choose (v 2) 2 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 2) +
    (v 2 * v 0 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 0) +
    (v 2 * v 1 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 1) +
    (v 2 * v 3 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 3) +
    (v 2 * v 4 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 4) +
    (v 2 * v 5 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 5) +
    (v 2 * v 6 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 6) +
    (v 2 * v 7 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 7) +
    (v 2 * v 9 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 9) +
    (v 2 * v 10 : ℕ) * ex2TrueP (ex2Sub2Counts v 2 10) +
    (Nat.choose (v 9) 2 : ℕ) * ex2TrueP (ex2Sub2Counts v 9 9) +
    (v 3 * v 9 : ℕ) * ex2TrueP (ex2Sub2Counts v 3 9) +
    (v 5 * v 9 : ℕ) * ex2TrueP (ex2Sub2Counts v 5 9) +
    (Nat.choose (v 9) 2 : ℕ) * ex2TrueP (ex2Sub2Counts v 9 9) +
    (v 3 * v 6 : ℕ) * ex2TrueP (ex2Sub2Counts v 3 6) +
    (v 4 * v 5 : ℕ) * ex2TrueP (ex2Sub2Counts v 4 5) +
    (v 4 * v 6 : ℕ) * ex2TrueP (ex2Sub2Counts v 4 6)) / (Nat.choose m 2 : ℝ)

/-- Numerator sum of the 18 subset-pair win-count products for two runs. -/
def ex2TrueJointNum (v : Fin 11 → ℕ) : ℕ :=
  (v 3 * v 5) * ex2TrueWinPairs (ex2Sub2Counts v 3 5) +
    Nat.choose (v 2) 2 * ex2TrueWinPairs (ex2Sub2Counts v 2 2) +
    (v 2 * v 0) * ex2TrueWinPairs (ex2Sub2Counts v 2 0) +
    (v 2 * v 1) * ex2TrueWinPairs (ex2Sub2Counts v 2 1) +
    (v 2 * v 3) * ex2TrueWinPairs (ex2Sub2Counts v 2 3) +
    (v 2 * v 4) * ex2TrueWinPairs (ex2Sub2Counts v 2 4) +
    (v 2 * v 5) * ex2TrueWinPairs (ex2Sub2Counts v 2 5) +
    (v 2 * v 6) * ex2TrueWinPairs (ex2Sub2Counts v 2 6) +
    (v 2 * v 7) * ex2TrueWinPairs (ex2Sub2Counts v 2 7) +
    (v 2 * v 9) * ex2TrueWinPairs (ex2Sub2Counts v 2 9) +
    (v 2 * v 10) * ex2TrueWinPairs (ex2Sub2Counts v 2 10) +
    Nat.choose (v 7) 2 * ex2TrueWinPairs (ex2Sub2Counts v 7 7) +
    (v 3 * v 9) * ex2TrueWinPairs (ex2Sub2Counts v 3 9) +
    (v 5 * v 9) * ex2TrueWinPairs (ex2Sub2Counts v 5 9) +
    Nat.choose (v 9) 2 * ex2TrueWinPairs (ex2Sub2Counts v 9 9) +
    (v 3 * v 6) * ex2TrueWinPairs (ex2Sub2Counts v 3 6) +
    (v 4 * v 5) * ex2TrueWinPairs (ex2Sub2Counts v 4 5) +
    (v 4 * v 6) * ex2TrueWinPairs (ex2Sub2Counts v 4 6)

theorem ex2TrueJointNum_init : ex2TrueJointNum ex2InitCounts = 14364 := by
  decide

private lemma ex2TrueP_sub2_init (i j : Fin 11) (hij : i ≠ j ∨ 2 ≤ ex2InitCounts i) :
    ex2TrueP (ex2Sub2Counts ex2InitCounts i j) =
      (ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts i j) : ℝ) / 903 := by
  rw [ex2TrueP_def]
  have hm : ∑ k : Fin 11, ex2Sub2Counts ex2InitCounts i j k = 43 := by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide
  have hc : Nat.choose 43 2 = 903 := by decide
  dsimp only
  rw [hm, hc]
  norm_num

private lemma ex2TrueJointProb_eq_num_div {v : Fin 11 → ℕ}
    (h43 : ∀ i j : Fin 11, i ≠ j ∨ 2 ≤ v i →
      ex2TrueP (ex2Sub2Counts v i j) = (ex2TrueWinPairs (ex2Sub2Counts v i j) : ℝ) / 903)
    (hv2 : 2 ≤ v 2) (hv7 : 2 ≤ v 7) (hv9 : 2 ≤ v 9) :
    ex2TrueJointProb v =
      ((ex2TrueJointNum v : ℝ) / 903) / (Nat.choose (∑ k : Fin 11, v k) 2 : ℝ) := by
  rw [ex2TrueJointProb, ex2TrueJointNum,
    h43 3 5 (Or.inl (by decide)), h43 2 2 (Or.inr hv2), h43 2 0 (Or.inl (by decide)),
    h43 2 1 (Or.inl (by decide)), h43 2 3 (Or.inl (by decide)), h43 2 4 (Or.inl (by decide)),
    h43 2 5 (Or.inl (by decide)), h43 2 6 (Or.inl (by decide)), h43 2 7 (Or.inl (by decide)),
    h43 2 9 (Or.inl (by decide)), h43 2 10 (Or.inl (by decide)), h43 7 7 (Or.inr hv7),
    h43 3 9 (Or.inl (by decide)), h43 5 9 (Or.inl (by decide)), h43 9 9 (Or.inr hv9),
    h43 3 6 (Or.inl (by decide)), h43 4 5 (Or.inl (by decide)), h43 4 6 (Or.inl (by decide))]
  push_cast
  ring

/-- The true two-run joint win probability equals `38 / 2365` (line 234 of `arXiv:2409.03607`). -/
theorem ex2_trueJointProb_eq : ex2TrueJointProb ex2InitCounts = 38 / 2365 := by
  rw [ex2TrueJointProb_eq_num_div ex2TrueP_sub2_init (by decide) (by decide) (by decide)]
  have hm : ∑ k : Fin 11, ex2InitCounts k = 45 := sum_ex2InitCounts
  have hc : Nat.choose 45 2 = 990 := by decide
  have hnum : (ex2TrueJointNum ex2InitCounts : ℝ) = 14364 := by
    exact_mod_cast ex2TrueJointNum_init
  rw [hm, hc, hnum]
  norm_num

/-- Erratum 2 (`arXiv:2409.03607`, lines 226–232): duplicating `choose m₁₀ 2 * p(m - 2 e₁₀)` on
line 229 in place of `choose m₈ 2 * p(m - 2 e₈)` yields `916 / 49665 ≠ 38 / 2365` (with true `p`),
whereas the true formula `ex2TrueJointProb` yields `38 / 2365`. -/
theorem ex2_printedJointProb_counterexample :
    ex2PrintedJointProb ex2InitCounts = 916 / 49665 ∧
      ex2PrintedJointProb ex2InitCounts ≠ 38 / 2365 ∧
      ex2TrueJointProb ex2InitCounts = 38 / 2365 := by
  have hdiff :
      ex2PrintedJointProb ex2InitCounts - ex2TrueJointProb ex2InitCounts =
        ((Nat.choose (ex2InitCounts 9) 2 : ℕ) * ex2TrueP (ex2Sub2Counts ex2InitCounts 9 9) -
          (Nat.choose (ex2InitCounts 7) 2 : ℕ) * ex2TrueP (ex2Sub2Counts ex2InitCounts 7 7)) /
          (Nat.choose (∑ k : Fin 11, ex2InitCounts k) 2 : ℝ) := by
    rw [ex2PrintedJointProb, ex2TrueJointProb]
    ring
  repeat rw [ex2TrueP_sub2_init _ _ (by decide)] at hdiff
  have hm : ∑ k : Fin 11, ex2InitCounts k = 45 := sum_ex2InitCounts
  have hc : Nat.choose 45 2 = 990 := by decide
  have hw9 : ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts 9 9) = 120 := by decide
  have hw7 : ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts 7 7) = 132 := by decide
  have hc9 : Nat.choose (ex2InitCounts 9) 2 = 21 := by decide
  have hc7 : Nat.choose (ex2InitCounts 7) 2 = 3 := by decide
  rw [hm, hc, hw9, hw7, hc9, hc7, ex2_trueJointProb_eq] at hdiff
  have hp_print : ex2PrintedJointProb ex2InitCounts = 916 / 49665 := by linarith
  refine ⟨hp_print, ?_, ex2_trueJointProb_eq⟩
  rw [hp_print]
  norm_num

/-! ### Table 4 Exact Rational Variance Formula & 6-Decimal Bounds -/

/-- Closed-form variance formula `\eqref{Var-Hellmuth}` for `n` runs (`1 ≤ n`). -/
noncomputable def ex2VarFormula (n : ℕ) : ℝ :=
  (1 : ℝ) / (n : ℝ) * (118289 / 980100) - (1 - 1 / (n : ℝ)) * (153643 / 42144300)

theorem ex2VarFormula_def (n : ℕ) :
    ex2VarFormula n =
      (1 : ℝ) / (n : ℝ) * (118289 / 980100) - (1 - 1 / (n : ℝ)) * (153643 / 42144300) := by
  rfl

private lemma table3_sd_bound {v tab : ℝ} (htab_nn : 1 / 2000000 ≤ tab)
    (hlo : (tab - 1 / 2000000) ^ 2 < v) (hhi : v < (tab + 1 / 2000000) ^ 2) :
    |Real.sqrt v - tab| < 1 / 2000000 := by
  have hv_nn : 0 ≤ v := le_trans (sq_nonneg _) hlo.le
  have ha : tab - 1 / 2000000 < Real.sqrt v := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ tab - 1 / 2000000)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlo
  have hb : Real.sqrt v < tab + 1 / 2000000 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ tab + 1 / 2000000)]
    exact Real.sqrt_lt_sqrt hv_nn hhi
  rw [abs_lt]
  constructor <;> linarith

private lemma table3_row_ok {n : ℕ} {v tabV tabSD : ℝ} (hv : ex2VarFormula n = v)
    (hv_bd : |v - tabV| < 1 / 2000000) (htab_nn : 1 / 2000000 ≤ tabSD)
    (hlo : (tabSD - 1 / 2000000) ^ 2 < v) (hhi : v < (tabSD + 1 / 2000000) ^ 2) :
    ex2VarFormula n = v ∧ |ex2VarFormula n - tabV| < 1 / 2000000 ∧
      |Real.sqrt (ex2VarFormula n) - tabSD| < 1 / 2000000 :=
  ⟨hv, hv ▸ hv_bd, hv ▸ table3_sd_bound htab_nn hlo hhi⟩

theorem table3_mean_bound : |(139 / 990 : ℝ) - 0.140404| < 1 / 2000000 := by
  norm_num

theorem table3_bounds_one :
    ex2VarFormula 1 = 118289 / 980100 ∧
      |ex2VarFormula 1 - 0.120691| < 1 / 2000000 ∧
      |Real.sqrt (ex2VarFormula 1) - 0.347406| < 1 / 2000000 :=
  table3_row_ok (by rw [ex2VarFormula_def]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem table3_bounds_two :
    ex2VarFormula 2 = 616598 / 10536075 ∧
      |ex2VarFormula 2 - 0.058523| < 1 / 2000000 ∧
      |Real.sqrt (ex2VarFormula 2) - 0.241914| < 1 / 2000000 :=
  table3_row_ok (by rw [ex2VarFormula_def]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem table3_bounds_three :
    ex2VarFormula 3 = 1593047 / 42144300 ∧
      |ex2VarFormula 3 - 0.037800| < 1 / 2000000 ∧
      |Real.sqrt (ex2VarFormula 3) - 0.194422| < 1 / 2000000 :=
  table3_row_ok (by rw [ex2VarFormula_def]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem table3_bounds_four :
    ex2VarFormula 4 = 2312749 / 84288600 ∧
      |ex2VarFormula 4 - 0.027438| < 1 / 2000000 ∧
      |Real.sqrt (ex2VarFormula 4) - 0.165646| < 1 / 2000000 :=
  table3_row_ok (by rw [ex2VarFormula_def]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

/-- Z-score bound (`|((3/4 - 139/990) / sqrt(Var)) - 3.68| < 0.01`, line 246 of
`arXiv:2409.03607`). -/
theorem ex2_fourRuns_zscore_bound :
    |(3 / 4 - 139 / 990) / Real.sqrt (ex2VarFormula 4) - 3.68| < 0.01 := by
  rw [table3_bounds_four.1]
  have hsd_lo : (0.1656 : ℝ) < Real.sqrt (2312749 / 84288600) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1656)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
  have hsd_hi : Real.sqrt (2312749 / 84288600) < (0.1657 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.1657)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsd_pos : 0 < Real.sqrt (2312749 / 84288600) := by linarith
  have hnum_pos : (0 : ℝ) < 3 / 4 - 139 / 990 := by norm_num
  have hdiv_lo : (3 / 4 - 139 / 990) / 0.1657 <
      (3 / 4 - 139 / 990) / Real.sqrt (2312749 / 84288600) :=
    div_lt_div_of_pos_left hnum_pos hsd_pos hsd_hi
  have hdiv_hi : (3 / 4 - 139 / 990) / Real.sqrt (2312749 / 84288600) <
      (3 / 4 - 139 / 990) / 0.1656 :=
    div_lt_div_of_pos_left hnum_pos (by norm_num) hsd_lo
  rw [abs_lt]
  constructor <;> linarith

end Papers.arxiv_2409_03607
