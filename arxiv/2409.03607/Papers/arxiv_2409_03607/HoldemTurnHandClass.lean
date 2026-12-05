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

public import Papers.arxiv_2409_03607.HoldemTurnData
public import Papers.arxiv_2409_03607.PokerHands
import Mathlib.Tactic.FinCases

/-!
# Exact `bestHand7` Classification Over All 990 Turn-River Pairs in Example 3

This module completes the structural `bestHand7` classification over all `990` turn-river pairs
in Example 3, proving `ex2_no_ties`, `ex2_p1_win_iff`, and `ex2_actual_four_runs`
from Section 2.2 of `arXiv:2409.03607`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ex2_no_ties`: no turn-river pair in `ex2Rem45.powersetCard 2` yields a tie on `bestHand7`.
- `ex2_p1_win_iff`: Player 1 wins on `bestHand7` iff one of the six events `ex2WinCond` occurs.
- `ex2_actual_four_runs`: verification of the four televised runs (`J♥-A♦` loses; `K♥-3♣`,
  `7♠-8♠`, and `Q♣-K♦` each win).

## Axioms and verification

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open Finset

private lemma ex2_disjoint_sets {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    Disjoint ex2P1 ex2Flop ∧ Disjoint ex2P2 ex2Flop ∧
      Disjoint ex2P1 d ∧ Disjoint ex2P2 d ∧ Disjoint ex2Flop d := by
  have hdSub := (Finset.mem_powersetCard.mp hd).1
  have hrem_disj : ∀ c ∈ d, c ∉ ex2P1 ∧ c ∉ ex2P2 ∧ c ∉ ex2Flop := by
    intro c hc
    have h := Finset.mem_sdiff.mp (ex2Rem45_def ▸ hdSub hc)
    simp only [Finset.mem_union, not_or] at h
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
  refine ⟨by decide, by decide, Finset.disjoint_right.mpr (fun c hc ↦ (hrem_disj c hc).1),
    Finset.disjoint_right.mpr (fun c hc ↦ (hrem_disj c hc).2.1),
    Finset.disjoint_right.mpr (fun c hc ↦ (hrem_disj c hc).2.2)⟩

private lemma ex2_powersetCard_nonempty {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ((ex2P1 ∪ (ex2Flop ∪ d)).powersetCard 5).Nonempty ∧
      ((ex2P2 ∪ (ex2Flop ∪ d)).powersetCard 5).Nonempty := by
  rcases ex2_disjoint_sets hd with ⟨hd1f, hd2f, hd1d, hd2d, hdfd⟩
  have hdCard := (Finset.mem_powersetCard.mp hd).2
  have hc1 : (ex2P1 ∪ (ex2Flop ∪ d)).card = 7 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd1f, hd1d⟩),
      Finset.card_union_of_disjoint hdfd, ex2P1_card, ex2Flop_card, hdCard]
  have hc2 : (ex2P2 ∪ (ex2Flop ∪ d)).card = 7 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd2f, hd2d⟩),
      Finset.card_union_of_disjoint hdfd, ex2P2_card, ex2Flop_card, hdCard]
  exact ⟨Finset.powersetCard_nonempty.mpr (by omega),
    Finset.powersetCard_nonempty.mpr (by omega)⟩

private lemma p2_no_straight_check :
    ∀ r₁ r₂ : Rank,
      (([12, 3, 2, 1, 0] : List ℕ).all
          (fun r ↦ r ∈ ({12, 8, 7, (r₁ : ℕ), (r₂ : ℕ)} : Finset ℕ)) ||
        (List.range 13).any (fun a ↦
          4 ≤ a && ([a, a - 1, a - 2, a - 3, a - 4] : List ℕ).all
            (fun r ↦ r ∈ ({12, 8, 7, (r₁ : ℕ), (r₂ : ℕ)} : Finset ℕ)))) = false := by
  decide

private lemma no_straight_p2 {c₁ c₂ : Card} {s : Finset Card}
    (hs : s ∈ (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5) :
    straightHigh? (sortedRanks s) = none := by
  refine no_straight_of_allowed hs {12, 8, 7, (c₁.2 : ℕ), (c₂.2 : ℕ)} (fun c hc ↦ ?_)
    (p2_no_straight_check c₁.2 c₂.2)
  simp only [ex2P2_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hc ⊢
  rcases hc with (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) <;> simp

private lemma p1_no_straight_check :
    ∀ r₁ r₂ : Rank, ¬ (((r₁ : ℕ) = 10 ∧ (r₂ : ℕ) = 9) ∨ ((r₁ : ℕ) = 9 ∧ (r₂ : ℕ) = 10)) →
      (([12, 3, 2, 1, 0] : List ℕ).all
          (fun r ↦ r ∈ ({11, 8, 7, (r₁ : ℕ), (r₂ : ℕ)} : Finset ℕ)) ||
        (List.range 13).any (fun a ↦
          4 ≤ a && ([a, a - 1, a - 2, a - 3, a - 4] : List ℕ).all
            (fun r ↦ r ∈ ({11, 8, 7, (r₁ : ℕ), (r₂ : ℕ)} : Finset ℕ)))) = false := by
  decide

private lemma no_straight_p1 {c₁ c₂ : Card} {s : Finset Card}
    (hs : s ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5)
    (hnqj : ¬ (((c₁.2 : ℕ) = 10 ∧ (c₂.2 : ℕ) = 9) ∨ ((c₁.2 : ℕ) = 9 ∧ (c₂.2 : ℕ) = 10))) :
    straightHigh? (sortedRanks s) = none := by
  refine no_straight_of_allowed hs {11, 8, 7, (c₁.2 : ℕ), (c₂.2 : ℕ)} (fun c hc ↦ ?_)
    (p1_no_straight_check c₁.2 c₂.2 hnqj)
  simp only [ex2P1_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
    Finset.mem_singleton] at hc ⊢
  rcases hc with (rfl | rfl) | (rfl | rfl | rfl) | (rfl | rfl) <;> simp

private lemma card_pair_of_mem_powersetCard {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ∃ c₁ c₂ : Card, c₁ ∈ ex2Rem45 ∧ c₂ ∈ ex2Rem45 ∧ c₁ ≠ c₂ ∧ d = {c₁, c₂} := by
  rcases Finset.mem_powersetCard.mp hd with ⟨hsub, hcard⟩
  rcases Finset.card_eq_two.mp hcard with ⟨c₁, c₂, hne, rfl⟩
  exact ⟨c₁, c₂, hsub (by simp), hsub (by simp), hne, rfl⟩

private lemma ex2_base_suit_counts :
    (∀ su : Suit, ((ex2P1 ∪ ex2Flop).filter (fun c ↦ c.1 = su)).card ≤
      (if su = .spades then 3 else 1)) ∧
    (∀ su : Suit, ((ex2P2 ∪ ex2Flop).filter (fun c ↦ c.1 = su)).card ≤
      (if su = .spades then 2 else 2)) := by
  constructor <;> intro su <;> cases su <;> decide

private lemma ex2_p2_suit_le_four {d : Finset Card} (hd : d ∈ ex2Rem45.powersetCard 2) :
    ∀ su : Suit, ((ex2P2 ∪ (ex2Flop ∪ d)).filter (fun c ↦ c.1 = su)).card ≤ 4 := by
  intro su
  have hu : ex2P2 ∪ (ex2Flop ∪ d) = (ex2P2 ∪ ex2Flop) ∪ d := (Finset.union_assoc _ _ _).symm
  rw [hu, Finset.filter_union]
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 := ex2_base_suit_counts.2 su
  have h2 : (d.filter (fun c ↦ c.1 = su)).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans (Finset.mem_powersetCard.mp hd).2.le
  split_ifs at h1 <;> omega

private lemma ex2_p1_suit_le_four {c₁ c₂ : Card} (hne : c₁ ≠ c₂)
    (hnot2sp : ¬ (c₁.1 = .spades ∧ c₂.1 = .spades)) :
    ∀ su : Suit, ((ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ c.1 = su)).card ≤ 4 := by
  intro su
  have hu : ex2P1 ∪ (ex2Flop ∪ {c₁, c₂}) = (ex2P1 ∪ ex2Flop) ∪ {c₁, c₂} :=
    (Finset.union_assoc _ _ _).symm
  rw [hu, Finset.filter_union]
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 := ex2_base_suit_counts.1 su
  have hpair : (({c₁, c₂} : Finset Card).filter (fun c ↦ c.1 = su)).card ≤ 2 :=
    (Finset.card_filter_le _ _).trans (Finset.card_pair hne).le
  cases su
  · have h1' : ((ex2P1 ∪ ex2Flop).filter (fun c ↦ c.1 = .clubs)).card ≤ 1 := by simpa using h1
    omega
  · have h1' : ((ex2P1 ∪ ex2Flop).filter (fun c ↦ c.1 = .diamonds)).card ≤ 1 := by simpa using h1
    omega
  · have h1' : ((ex2P1 ∪ ex2Flop).filter (fun c ↦ c.1 = .hearts)).card ≤ 1 := by simpa using h1
    omega
  · have h1' : ((ex2P1 ∪ ex2Flop).filter (fun c ↦ c.1 = .spades)).card ≤ 3 := by simpa using h1
    have h2 : (({c₁, c₂} : Finset Card).filter (fun c ↦ c.1 = .spades)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl
      · rfl
      · exact absurd ⟨ha.2, hb.2⟩ hnot2sp
      · exact absurd ⟨hb.2, ha.2⟩ hnot2sp
      · rfl
    omega

private lemma ex2_base_rank_counts :
    (∀ r : ℕ, ((ex2P1 ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r)).card =
      if r = 11 ∨ r = 7 then 2 else if r = 8 then 1 else 0) ∧
    (∀ r : ℕ, ((ex2P2 ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r)).card =
      if r = 7 then 3 else if r = 12 ∨ r = 8 then 1 else 0) := by
  have h1 : ∀ r : Rank, ((ex2P1 ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r.val)).card =
      if r.val = 11 ∨ r.val = 7 then 2 else if r.val = 8 then 1 else 0 := by
    intro r; fin_cases r <;> decide
  have h2 : ∀ r : Rank, ((ex2P2 ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r.val)).card =
      if r.val = 7 then 3 else if r.val = 12 ∨ r.val = 8 then 1 else 0 := by
    intro r; fin_cases r <;> decide
  constructor <;> intro r <;> by_cases hr : r < 13
  · exact h1 ⟨r, hr⟩
  · have hemp : (ex2P1 ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c _ hc ↦ hr (hc ▸ c.2.isLt)
    rw [hemp, Finset.card_empty]
    split_ifs <;> omega
  · exact h2 ⟨r, hr⟩
  · have hemp : (ex2P2 ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun c _ hc ↦ hr (hc ▸ c.2.isLt)
    rw [hemp, Finset.card_empty]
    split_ifs <;> omega

private lemma ex2_rank_filter_le_add {p d : Finset Card} (r : ℕ) :
    ((p ∪ (ex2Flop ∪ d)).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤
      ((p ∪ ex2Flop).filter (fun c ↦ (c.2 : ℕ) = r)).card +
        (d.filter (fun c ↦ (c.2 : ℕ) = r)).card := by
  have hu : p ∪ (ex2Flop ∪ d) = (p ∪ ex2Flop) ∪ d := (Finset.union_assoc _ _ _).symm
  rw [hu, Finset.filter_union]
  exact Finset.card_union_le _ _

private lemma pair_filter_rank_card_zero {c₁ c₂ : Card} {r : ℕ}
    (h1 : (c₁.2 : ℕ) ≠ r) (h2 : (c₂.2 : ℕ) ≠ r) :
    (({c₁, c₂} : Finset Card).filter (fun c ↦ (c.2 : ℕ) = r)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> [exact h1 hr; exact h2 hr]

private lemma pair_filter_rank_card_le_one {c₁ c₂ : Card} {r : ℕ}
    (hnot_both : ¬ ((c₁.2 : ℕ) = r ∧ (c₂.2 : ℕ) = r)) :
    (({c₁, c₂} : Finset Card).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha.1 with rfl | rfl <;> rcases hb.1 with rfl | rfl
  · rfl
  · exact absurd ⟨ha.2, hb.2⟩ hnot_both
  · exact absurd ⟨hb.2, ha.2⟩ hnot_both
  · rfl

private lemma p2_rank_count_le_three {c₁ c₂ : Card}
    (hnot9 : (c₁.2 : ℕ) ≠ 7 ∧ (c₂.2 : ℕ) ≠ 7)
    (hnot_eq : (c₁.2 : ℕ) = (c₂.2 : ℕ) → (c₁.2 : ℕ) ≠ 12 ∧ (c₁.2 : ℕ) ≠ 8) (r : ℕ) :
    ((ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 3 := by
  have hadd := ex2_rank_filter_le_add (p := ex2P2) (d := {c₁, c₂}) r
  have hb := ex2_base_rank_counts.2 r
  by_cases hr7 : r = 7
  · subst hr7; have := pair_filter_rank_card_zero hnot9.1 hnot9.2; split_ifs at hb <;> omega
  · by_cases hr128 : r = 12 ∨ r = 8
    · have := pair_filter_rank_card_le_one (c₁ := c₁) (c₂ := c₂) (r := r)
        fun ⟨h1, h2⟩ ↦ by
          have hn := hnot_eq (h1.trans h2.symm)
          rw [h1] at hn; rcases hr128 with h | h <;> [exact hn.1 h; exact hn.2 h]
      split_ifs at hb ; omega
    · have := (Finset.card_filter_le ({c₁, c₂} : Finset Card) (fun c ↦ (c.2 : ℕ) = r)).trans
        (Finset.card_le_two)
      split_ifs at hb ; omega

private lemma p2_rank_count_le_one_except9 {c₁ c₂ : Card}
    (hnot9 : (c₁.2 : ℕ) ≠ 7 ∧ (c₂.2 : ℕ) ≠ 7)
    (hnot12 : (c₁.2 : ℕ) ≠ 12 ∧ (c₂.2 : ℕ) ≠ 12)
    (hnot8 : (c₁.2 : ℕ) ≠ 8 ∧ (c₂.2 : ℕ) ≠ 8)
    (hne_rk : (c₁.2 : ℕ) ≠ (c₂.2 : ℕ)) (r : ℕ) :
    ((ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤
      (if r = 7 then 3 else 1) := by
  have hadd := ex2_rank_filter_le_add (p := ex2P2) (d := {c₁, c₂}) r
  have hb := ex2_base_rank_counts.2 r
  by_cases hr7 : r = 7
  · subst hr7; have := pair_filter_rank_card_zero hnot9.1 hnot9.2; split_ifs at hb ⊢ <;> omega
  · by_cases hr12 : r = 12
    · subst hr12; have := pair_filter_rank_card_zero hnot12.1 hnot12.2; split_ifs at hb ⊢ <;> omega
    · by_cases hr8 : r = 8
      · subst hr8; have := pair_filter_rank_card_zero hnot8.1 hnot8.2; split_ifs at hb ⊢ <;> omega
      · have := pair_filter_rank_card_le_one (c₁ := c₁) (c₂ := c₂) (r := r)
          fun ⟨h1, h2⟩ ↦ hne_rk (h1.trans h2.symm)
        split_ifs at hb ⊢ <;> omega

private lemma p1_rank_count_le_two {c₁ c₂ : Card}
    (hnot_k : (c₁.2 : ℕ) ≠ 11 ∧ (c₂.2 : ℕ) ≠ 11)
    (hnot9 : (c₁.2 : ℕ) ≠ 7 ∧ (c₂.2 : ℕ) ≠ 7)
    (hnot_two10 : ¬ ((c₁.2 : ℕ) = 8 ∧ (c₂.2 : ℕ) = 8)) (r : ℕ) :
    ((ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 2 := by
  have hadd := ex2_rank_filter_le_add (p := ex2P1) (d := {c₁, c₂}) r
  have hb := ex2_base_rank_counts.1 r
  by_cases hr11 : r = 11
  · subst hr11; have := pair_filter_rank_card_zero hnot_k.1 hnot_k.2; split_ifs at hb <;> omega
  · by_cases hr7 : r = 7
    · subst hr7; have := pair_filter_rank_card_zero hnot9.1 hnot9.2; split_ifs at hb <;> omega
    · by_cases hr8 : r = 8
      · subst hr8; have := pair_filter_rank_card_le_one hnot_two10; split_ifs at hb <;> omega
      · have := (Finset.card_filter_le ({c₁, c₂} : Finset Card) (fun c ↦ (c.2 : ℕ) = r)).trans
          (Finset.card_le_two)
        split_ifs at hb <;> omega

private lemma ex2_win_caseA :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {cardSpade rankQueen, cardSpade rankJack})) <
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ {cardSpade rankQueen, cardSpade rankJack})) := by
  have hsf : evalHand5 {cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack,
      cardSpade rankTen, cardSpade rankNine} = ⟨.straightFlush, [11]⟩ := by
    rw [evalHand5_eq_evalHandList (l := [cardSpade rankKing, cardSpade rankQueen,
      cardSpade rankJack, cardSpade rankTen, cardSpade rankNine]) (by decide)]; decide
  have hmem : ({cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack,
      cardSpade rankTen, cardSpade rankNine} : Finset Card) ∈
      (ex2P1 ∪ (ex2Flop ∪ {cardSpade rankQueen, cardSpade rankJack})).powersetCard 5 := by
    decide
  have hlow : ∀ s ∈ (ex2P2 ∪ (ex2Flop ∪
      {cardSpade rankQueen, cardSpade rankJack})).powersetCard 5,
      (evalHand5 s).category < .straightFlush := fun s hs ↦
    (evalHand5_cat_lt_fourOfAKind hs (isFlush_eq_false_of_suit_le_four hs (by decide))
      (fun r ↦ p2_rank_count_le_three (by decide) (by decide) r)).trans (by decide)
  exact bestHand7_lt_of_cat_lt (by decide) hlow ⟨_, hmem, by rw [hsf]⟩

private lemma ex2_win_caseB :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {cardDiamond rankKing, cardHeart rankKing})) <
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ {cardDiamond rankKing, cardHeart rankKing})) := by
  have h4k : evalHand5 {cardSpade rankKing, cardClub rankKing, cardDiamond rankKing,
      cardHeart rankKing, cardSpade rankTen} = ⟨.fourOfAKind, [11, 8]⟩ := by
    rw [evalHand5_eq_evalHandList (l := [cardSpade rankKing, cardClub rankKing,
      cardDiamond rankKing, cardHeart rankKing, cardSpade rankTen]) (by decide)]; decide
  have hmem : ({cardSpade rankKing, cardClub rankKing, cardDiamond rankKing,
      cardHeart rankKing, cardSpade rankTen} : Finset Card) ∈
      (ex2P1 ∪ (ex2Flop ∪ {cardDiamond rankKing, cardHeart rankKing})).powersetCard 5 := by
    decide
  have hlow : ∀ s ∈ (ex2P2 ∪ (ex2Flop ∪
      {cardDiamond rankKing, cardHeart rankKing})).powersetCard 5,
      (evalHand5 s).category < .fourOfAKind := fun s hs ↦
    evalHand5_cat_lt_fourOfAKind hs (isFlush_eq_false_of_suit_le_four hs (by decide))
      (fun r ↦ p2_rank_count_le_three (by decide) (by decide) r)
  exact bestHand7_lt_of_cat_lt (by decide) hlow ⟨_, hmem, by rw [h4k]⟩

private lemma ex2_win_caseC {c₁ c₂ : Card} (hd : {c₁, c₂} ∈ ex2Rem45.powersetCard 2)
    (hC : ex2CaseC {c₁, c₂}) :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})) := by
  rw [ex2CaseC_def] at hC
  rcases hC with ⟨k, hk, y, hy, heq⟩
  have h9c : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 7 → c = cardClub rankNine := by
    rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
  have hk_rem : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 11 → c ∈ ex2Subset 2 := by
    rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
  have hy' := Finset.mem_sdiff.mp hy
  have hy2 : y ∉ ex2Subset 2 := fun h ↦ hy'.2 (Finset.mem_union_left _ h)
  have hy8 : y ∉ ex2Subset 8 := fun h ↦ hy'.2 (Finset.mem_union_right _ h)
  have hk_eq : k = cardDiamond rankKing ∨ k = cardHeart rankKing := by
    rcases k with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hk <;> decide
  have hk9 : (k.2 : ℕ) ≠ 7 := by rcases hk_eq with rfl | rfl <;> decide
  have hy9 : (y.2 : ℕ) ≠ 7 := fun h7 ↦ hy8 (by rw [h9c y hy'.1 h7]; decide)
  have hk_rk : (k.2 : ℕ) = 11 := by rcases hk_eq with rfl | rfl <;> decide
  have hy_rk : (y.2 : ℕ) ≠ 11 := fun h11 ↦ hy2 (hk_rem y hy'.1 h11)
  have hp2_ub : bestHand7 (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})) ≤ ⟨.fullHouse, [7, 12]⟩ := by
    refine Finset.sup_le fun s hs ↦ ?_
    have hfl := isFlush_eq_false_of_suit_le_four hs (ex2_p2_suit_le_four hd)
    have h4 : ∀ r : ℕ, ((ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 3 :=
      fun r ↦ heq ▸ p2_rank_count_le_three ⟨hk9, hy9⟩ (fun h ↦ absurd (hk_rk ▸ h.symm) hy_rk) r
    have h3_eq : ∀ r : ℕ, 3 ≤ ((ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).filter
        (fun c ↦ (c.2 : ℕ) = r)).card → r = 7 := by
      intro r h3; by_contra hr7
      have hadd := ex2_rank_filter_le_add (p := ex2P2) (d := {k, y}) r
      have hb := ex2_base_rank_counts.2 r
      rw [heq] at h3
      by_cases hr12 : r = 12
      · subst hr12
        have hky12 : ¬ ((k.2 : ℕ) = 12 ∧ (y.2 : ℕ) = 12) := by
          rintro ⟨h1, _⟩; exact absurd (h1.symm.trans hk_rk) (by decide)
        have hd1' := pair_filter_rank_card_le_one hky12
        split_ifs at hb <;> omega
      · by_cases hr8 : r = 8
        · subst hr8
          have hky8 : ¬ ((k.2 : ℕ) = 8 ∧ (y.2 : ℕ) = 8) := by
            rintro ⟨h1, _⟩; exact absurd (h1.symm.trans hk_rk) (by decide)
          have hd1' := pair_filter_rank_card_le_one hky8
          split_ifs at hb <;> omega
        · have hd2 := (Finset.card_filter_le ({k, y} : Finset Card)
            (fun c ↦ (c.2 : ℕ) = r)).trans Finset.card_le_two
          split_ifs at hb <;> omega
    exact evalHand5_le_fullHouse_seven_twelve hs hfl h4 h3_eq
  have hp1_lb : ⟨.fullHouse, [7, 12]⟩ < bestHand7 (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})) := by
    have hfh_val : evalHand5 {cardSpade rankKing, cardClub rankKing, k,
        cardHeart rankNine, cardSpade rankNine} = ⟨.fullHouse, [11, 7]⟩ := by
      rcases hk_eq with rfl | rfl
      · rw [evalHand5_eq_evalHandList (l := [cardSpade rankKing, cardClub rankKing,
          cardDiamond rankKing, cardHeart rankNine, cardSpade rankNine]) (by decide)]; decide
      · rw [evalHand5_eq_evalHandList (l := [cardSpade rankKing, cardClub rankKing,
          cardHeart rankKing, cardHeart rankNine, cardSpade rankNine]) (by decide)]; decide
    have hk_in : k ∈ ({c₁, c₂} : Finset Card) := heq ▸ Finset.mem_insert_self k {y}
    have hk_cases : k = c₁ ∨ k = c₂ := (Finset.mem_insert.mp hk_in).imp id Finset.mem_singleton.mp
    have hmem : ({cardSpade rankKing, cardClub rankKing, k,
        cardHeart rankNine, cardSpade rankNine} : Finset Card) ∈
        (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5 := by
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
      · simp only [ex2P1_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inr (by rcases hk_cases with h | h <;> simp [h]))
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · rcases hk_eq with rfl | rfl <;> decide
    exact lt_of_lt_of_le (by decide : (⟨.fullHouse, [7, 12]⟩ : HandRank) < ⟨.fullHouse, [11, 7]⟩)
      (hfh_val ▸ evalHand5_le_bestHand7 hmem)
  exact lt_of_le_of_lt hp2_ub hp1_lb

private lemma ex2_win_caseD {c₁ c₂ : Card} (hne : c₁ ≠ c₂)
    (hd : {c₁, c₂} ∈ ex2Rem45.powersetCard 2) (hD : ex2CaseD {c₁, c₂}) :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})) := by
  rw [ex2CaseD_def] at hD
  have hc1_mem7 : c₁ ∈ ex2Subset 7 := hD (Finset.mem_insert_self c₁ {c₂})
  have hc2_mem7 : c₂ ∈ ex2Subset 7 :=
    hD (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))
  have hc1_cases : c₁ = cardClub rankTen ∨ c₁ = cardDiamond rankTen ∨ c₁ = cardHeart rankTen := by
    rcases c₁ with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hc1_mem7 <;> decide
  have hc2_cases : c₂ = cardClub rankTen ∨ c₂ = cardDiamond rankTen ∨ c₂ = cardHeart rankTen := by
    rcases c₂ with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hc2_mem7 <;> decide
  have hc1_8 : (c₁.2 : ℕ) = 8 := by rcases hc1_cases with rfl | rfl | rfl <;> decide
  have hc2_8 : (c₂.2 : ℕ) = 8 := by rcases hc2_cases with rfl | rfl | rfl <;> decide
  have hp2_ub : bestHand7 (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})) ≤ ⟨.fullHouse, [8, 7]⟩ := by
    refine Finset.sup_le fun s hs ↦ ?_
    have hfl := isFlush_eq_false_of_suit_le_four hs (ex2_p2_suit_le_four hd)
    have hcnt : ∀ r : ℕ, ((ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤
        (if r = 7 ∨ r = 8 then 3 else 1) := by
      intro r
      have hadd := ex2_rank_filter_le_add (p := ex2P2) (d := {c₁, c₂}) r
      have hb := ex2_base_rank_counts.2 r
      by_cases hr8 : r = 8
      · subst hr8
        have := (Finset.card_filter_le ({c₁, c₂} : Finset Card)
          (fun c ↦ (c.2 : ℕ) = 8)).trans Finset.card_le_two
        split_ifs at hb ⊢ <;> omega
      · have := pair_filter_rank_card_zero (c₁ := c₁) (c₂ := c₂) (r := r)
          (fun h ↦ hr8 (h ▸ hc1_8)) (fun h ↦ hr8 (h ▸ hc2_8))
        split_ifs at hb ⊢ <;> omega
    refine evalHand5_le_fullHouse_caseD hs hfl (fun r ↦ (hcnt r).trans (by split_ifs <;> omega))
      (fun r hr ↦ by have := hcnt r; split_ifs at this with h78 <;> first | exact h78 | omega)
      (fun r hr ↦ by have := hcnt r; split_ifs at this with h78 <;> first | exact h78 | omega)
  have h10_pair : ({c₁, c₂} : Finset Card) = {cardClub rankTen, cardDiamond rankTen} ∨
      ({c₁, c₂} : Finset Card) = {cardClub rankTen, cardHeart rankTen} ∨
      ({c₁, c₂} : Finset Card) = {cardDiamond rankTen, cardHeart rankTen} := by
    rcases hc1_cases with rfl | rfl | rfl <;> rcases hc2_cases with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (Finset.pair_comm _ _)
    · exact absurd rfl hne
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl (Finset.pair_comm _ _))
    · exact Or.inr (Or.inr (Finset.pair_comm _ _))
    · exact absurd rfl hne
  have hp1_lb : ⟨.fullHouse, [8, 7]⟩ < bestHand7 (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})) := by
    have hfh_ex : ∃ s ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5,
        evalHand5 s = ⟨.fullHouse, [8, 11]⟩ := by
      rcases h10_pair with heq | heq | heq <;> rw [heq]
      · refine ⟨_, (by decide : ({cardSpade rankTen, cardClub rankTen, cardDiamond rankTen,
            cardSpade rankKing, cardClub rankKing} : Finset Card) ∈ _), ?_⟩
        rw [evalHand5_eq_evalHandList (l := [cardSpade rankTen, cardClub rankTen,
          cardDiamond rankTen, cardSpade rankKing, cardClub rankKing]) (by decide)]; decide
      · refine ⟨_, (by decide : ({cardSpade rankTen, cardClub rankTen, cardHeart rankTen,
            cardSpade rankKing, cardClub rankKing} : Finset Card) ∈ _), ?_⟩
        rw [evalHand5_eq_evalHandList (l := [cardSpade rankTen, cardClub rankTen,
          cardHeart rankTen, cardSpade rankKing, cardClub rankKing]) (by decide)]; decide
      · refine ⟨_, (by decide : ({cardSpade rankTen, cardDiamond rankTen, cardHeart rankTen,
            cardSpade rankKing, cardClub rankKing} : Finset Card) ∈ _), ?_⟩
        rw [evalHand5_eq_evalHandList (l := [cardSpade rankTen, cardDiamond rankTen,
          cardHeart rankTen, cardSpade rankKing, cardClub rankKing]) (by decide)]; decide
    rcases hfh_ex with ⟨s, hs, hval⟩
    exact lt_of_lt_of_le (by decide : (⟨.fullHouse, [8, 7]⟩ : HandRank) < ⟨.fullHouse, [8, 11]⟩)
      (hval ▸ evalHand5_le_bestHand7 hs)
  exact lt_of_le_of_lt hp2_ub hp1_lb

private lemma ex2_win_caseE {c₁ c₂ : Card} (hne : c₁ ≠ c₂)
    (hd : {c₁, c₂} ∈ ex2Rem45.powersetCard 2) (hE : ex2CaseE {c₁, c₂}) :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})) := by
  rw [ex2CaseE_def] at hE
  rcases hE with ⟨hsubE, _⟩
  have hne2 := (ex2_powersetCard_nonempty hd).2
  have hc1E := hsubE (Finset.mem_insert_self c₁ {c₂})
  have hc2E := hsubE (Finset.mem_insert_of_mem (Finset.mem_singleton_self c₂))
  have hsp1 : c₁.1 = .spades ∧ (c₁.2 : ℕ) ≠ 12 ∧ (c₁.2 : ℕ) ≠ 11 ∧ (c₁.2 : ℕ) ≠ 8 ∧
      (c₁.2 : ℕ) ≠ 7 := by
    rcases c₁ with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hc1E <;> decide
  have hsp2 : c₂.1 = .spades ∧ (c₂.2 : ℕ) ≠ 12 ∧ (c₂.2 : ℕ) ≠ 11 ∧ (c₂.2 : ℕ) ≠ 8 ∧
      (c₂.2 : ℕ) ≠ 7 := by
    rcases c₂ with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hc2E <;> decide
  have hne_rk : (c₁.2 : ℕ) ≠ (c₂.2 : ℕ) := fun heq ↦
    hne (Prod.ext (hsp1.1.trans hsp2.1.symm) (Fin.ext heq))
  have hlow : ∀ s ∈ (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5,
      (evalHand5 s).category < .flush := by
    intro s hs
    have hcnt := p2_rank_count_le_one_except9 ⟨hsp1.2.2.2.2, hsp2.2.2.2.2⟩
      ⟨hsp1.2.1, hsp2.2.1⟩ ⟨hsp1.2.2.2.1, hsp2.2.2.2.1⟩ hne_rk
    refine lt_of_le_of_lt (evalHand5_cat_le_threeOfAKind hs
      (isFlush_eq_false_of_suit_le_four hs (ex2_p2_suit_le_four hd))
      (fun r ↦ (hcnt r).trans (by split_ifs <;> omega)) (fun r₁ r₂ hr1 hr2 hne12 ↦ ?_)
      (no_straight_p2 hs)) (by decide)
    have h1 := hcnt r₁; have h2 := hcnt r₂; split_ifs at h1 h2 with h17 h27 <;> omega
  let s₅ : Finset Card := {cardSpade rankKing, cardSpade rankTen, cardSpade rankNine, c₁, c₂}
  have hc1_k : c₁ ≠ cardSpade rankKing := fun h ↦ hsp1.2.2.1 (by rw [h]; decide)
  have hc1_t : c₁ ≠ cardSpade rankTen := fun h ↦ hsp1.2.2.2.1 (by rw [h]; decide)
  have hc1_n : c₁ ≠ cardSpade rankNine := fun h ↦ hsp1.2.2.2.2 (by rw [h]; decide)
  have hc2_k : c₂ ≠ cardSpade rankKing := fun h ↦ hsp2.2.2.1 (by rw [h]; decide)
  have hc2_t : c₂ ≠ cardSpade rankTen := fun h ↦ hsp2.2.2.2.1 (by rw [h]; decide)
  have hc2_n : c₂ ≠ cardSpade rankNine := fun h ↦ hsp2.2.2.2.2 (by rw [h]; decide)
  have hdisj : Disjoint
      ({cardSpade rankKing, cardSpade rankTen, cardSpade rankNine} : Finset Card) {c₁, c₂} := by
    rw [Finset.disjoint_left]; intro c hc hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hm
    rcases hm with rfl | rfl <;> rcases hc with rfl | rfl | rfl <;>
      first | exact hc1_k rfl | exact hc1_t rfl | exact hc1_n rfl |
        exact hc2_k rfl | exact hc2_t rfl | exact hc2_n rfl
  have hs5_eq : s₅ = {cardSpade rankKing, cardSpade rankTen, cardSpade rankNine} ∪ {c₁, c₂} := by
    ext x; simp only [s₅, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs5_card : s₅.card = 5 := by
    rw [hs5_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair hne]
    have h3 : ({cardSpade rankKing, cardSpade rankTen,
        cardSpade rankNine} : Finset Card).card = 3 := by decide
    omega
  have hs5_mem : s₅ ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5 := by
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hs5_card⟩
    simp only [s₅, ex2P1_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hfl : isFlush s₅ = true := by
    rw [isFlush_eq_true_iff, allSameSuit_eq_true_iff]
    refine ⟨hs5_card, .spades, fun c hc ↦ ?_⟩
    simp only [s₅, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hsp1.1 | exact hsp2.1
  have hdist : ∀ r : ℕ, (s₅.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 1 := by
    intro r; rw [Finset.card_le_one]; intro a ha b hb
    simp only [s₅, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
    have h1 : a = b ↔ (a.2 : ℕ) = (b.2 : ℕ) := by
      have haS : a.1 = .spades := by
        rcases ha.1 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hsp1.1 | exact hsp2.1
      have hbS : b.1 = .spades := by
        rcases hb.1 with rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact hsp1.1 | exact hsp2.1
      exact ⟨fun h ↦ h ▸ rfl, fun h ↦ Prod.ext (haS.trans hbS.symm) (Fin.ext h)⟩
    exact h1.mpr (ha.2.trans hb.2.symm)
  have hcat := evalHand5_cat_ge_of_distinct_ranks hs5_card hdist (Or.inl hfl)
  rw [hfl, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hcat
  exact bestHand7_lt_of_cat_lt hne2 hlow ⟨_, hs5_mem, hcat⟩

private lemma ex2_win_caseF {c₁ c₂ : Card}
    (hd : {c₁, c₂} ∈ ex2Rem45.powersetCard 2) (hF : ex2CaseF {c₁, c₂}) :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})) := by
  rw [ex2CaseF_def] at hF
  rcases hF with ⟨⟨q, hq, j, hj, heq⟩, _⟩
  have hne2 := (ex2_powersetCard_nonempty hd).2
  have hq_rk : (q.2 : ℕ) = 10 := by
    rcases q with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hq <;> decide
  have hj_rk : (j.2 : ℕ) = 9 := by
    rcases j with ⟨su, rk⟩; cases su <;> fin_cases rk <;> revert hj <;> decide
  have hq_in : q ∈ ({c₁, c₂} : Finset Card) := heq ▸ Finset.mem_insert_self q {j}
  have hj_in : j ∈ ({c₁, c₂} : Finset Card) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hc12_rk : ((c₁.2 : ℕ) = 10 ∧ (c₂.2 : ℕ) = 9) ∨ ((c₁.2 : ℕ) = 9 ∧ (c₂.2 : ℕ) = 10) := by
    rcases Finset.mem_insert.mp hq_in with rfl | hq2
    · rcases Finset.mem_insert.mp hj_in with h1 | h2
      · rw [h1] at hj_rk; omega
      · rw [Finset.mem_singleton.mp h2] at hj_rk; exact Or.inl ⟨hq_rk, hj_rk⟩
    · rw [Finset.mem_singleton.mp hq2] at hq_rk
      rcases Finset.mem_insert.mp hj_in with rfl | h2
      · exact Or.inr ⟨hj_rk, hq_rk⟩
      · rw [Finset.mem_singleton.mp h2] at hj_rk; omega
  have hlow : ∀ s ∈ (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5,
      (evalHand5 s).category < .straight := by
    intro s hs
    have hcnt : ∀ r : ℕ, ((ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).filter (fun c ↦ (c.2 : ℕ) = r)).card ≤
        (if r = 7 then 3 else 1) :=
      fun r ↦ p2_rank_count_le_one_except9 (by rcases hc12_rk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hc12_rk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hc12_rk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        (by rcases hc12_rk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega) r
    refine lt_of_le_of_lt (evalHand5_cat_le_threeOfAKind hs
      (isFlush_eq_false_of_suit_le_four hs (ex2_p2_suit_le_four hd))
      (fun r ↦ (hcnt r).trans (by split_ifs <;> omega)) (fun r₁ r₂ hr1 hr2 hne12 ↦ ?_)
      (no_straight_p2 hs)) (by decide)
    have h1 := hcnt r₁; have h2 := hcnt r₂; split_ifs at h1 h2 with h17 h27 <;> omega
  let s₅ : Finset Card := {cardSpade rankKing, q, j, cardSpade rankTen, cardSpade rankNine}
  have hqj_ne : q ≠ j := fun h ↦ by rw [h] at hq_rk; omega
  have hdisj : Disjoint
      ({cardSpade rankKing, cardSpade rankTen, cardSpade rankNine} : Finset Card) {q, j} := by
    rw [Finset.disjoint_left]; intro c hc hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc hm
    have hcr : (c.2 : ℕ) = 11 ∨ (c.2 : ℕ) = 8 ∨ (c.2 : ℕ) = 7 := by
      rcases hc with rfl | rfl | rfl <;> simp
    rcases hm with rfl | rfl <;> omega
  have hs5_eq : s₅ = {cardSpade rankKing, cardSpade rankTen, cardSpade rankNine} ∪ {q, j} := by
    ext x; simp only [s₅, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hs5_card : s₅.card = 5 := by
    rw [hs5_eq, Finset.card_union_of_disjoint hdisj, Finset.card_pair hqj_ne]
    have h3 : ({cardSpade rankKing, cardSpade rankTen,
        cardSpade rankNine} : Finset Card).card = 3 := by decide
    omega
  have hq_cases : q = c₁ ∨ q = c₂ := (Finset.mem_insert.mp hq_in).imp id Finset.mem_singleton.mp
  have hj_cases : j = c₁ ∨ j = c₂ := (Finset.mem_insert.mp hj_in).imp id Finset.mem_singleton.mp
  have hs5_mem : s₅ ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5 := by
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hs5_card⟩
    simp only [s₅, ex2P1_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inr (by rcases hq_cases with h | h <;> simp [h]))
    · exact Or.inr (Or.inr (by rcases hj_cases with h | h <;> simp [h]))
    · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
  have hsr : sortedRanks s₅ = [11, 10, 9, 8, 7] := by
    have hqk : q ≠ cardSpade rankKing := fun h ↦ by rw [h] at hq_rk; revert hq_rk; decide
    have hqt : q ≠ cardSpade rankTen := fun h ↦ by rw [h] at hq_rk; revert hq_rk; decide
    have hqn : q ≠ cardSpade rankNine := fun h ↦ by rw [h] at hq_rk; revert hq_rk; decide
    have hjk : j ≠ cardSpade rankKing := fun h ↦ by rw [h] at hj_rk; revert hj_rk; decide
    have hjt : j ≠ cardSpade rankTen := fun h ↦ by rw [h] at hj_rk; revert hj_rk; decide
    have hjn : j ≠ cardSpade rankNine := fun h ↦ by rw [h] at hj_rk; revert hj_rk; decide
    have hl_nodup : ([cardSpade rankKing, q, j, cardSpade rankTen, cardSpade rankNine] :
        List Card).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true]
      exact ⟨⟨hqk.symm, hjk.symm, by decide, by decide⟩,
        ⟨hqj_ne, hqt, hqn⟩, ⟨hjt, hjn⟩, by decide⟩
    have hperm_l : (s₅.sort cardLe).Perm
        [cardSpade rankKing, q, j, cardSpade rankTen, cardSpade rankNine] := by
      rw [List.perm_iff_count]; intro x
      have hnd_s : (s₅.sort cardLe).Nodup := Finset.sort_nodup s₅ cardLe
      have hcnt_nd : ∀ {a : Card} {l : List Card}, l.Nodup →
          l.count a = if a ∈ l then 1 else 0 := by
        intro a l hl; split_ifs with hm
        · exact List.count_eq_one_of_mem hl hm
        · exact List.count_eq_zero.mpr hm
      rw [hcnt_nd hnd_s, hcnt_nd hl_nodup]
      simp [s₅]
    have hperm_rk : ((s₅.sort cardLe).map (fun c ↦ (c.2 : ℕ))).Perm [11, 10, 9, 8, 7] := by
      have hm := hperm_l.map (fun c : Card ↦ (c.2 : ℕ))
      have hk_rk : ((cardSpade rankKing).2 : ℕ) = 11 := by decide
      have ht_rk : ((cardSpade rankTen).2 : ℕ) = 8 := by decide
      have hn_rk : ((cardSpade rankNine).2 : ℕ) = 7 := by decide
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        List.map_nil, hk_rk, hq_rk, hj_rk, ht_rk, hn_rk] at hm
      exact hm
    change sortRanksDesc ((s₅.sort cardLe).map (fun c ↦ (c.2 : ℕ))) = [11, 10, 9, 8, 7]
    rw [sortRanksDesc_eq_of_perm hperm_rk]
    decide
  have hdist : ∀ r : ℕ, (s₅.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 1 := by
    intro r; rw [← count_sortedRanks_eq, hsr]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r' <;> simp
  have hsh_ne : straightHigh? (sortedRanks s₅) ≠ none := by rw [hsr]; decide
  have hcat := evalHand5_cat_ge_of_distinct_ranks hs5_card hdist (Or.inr hsh_ne)
  have hst_le : HandCategory.straight ≤ (evalHand5 s₅).category := by
    split_ifs at hcat
    · exact le_trans (by decide) hcat
    · exact hcat
  exact bestHand7_lt_of_cat_lt hne2 hlow ⟨_, hs5_mem, hst_le⟩

private lemma ex2_win_of_case (d : Finset Card) (hd : d ∈ ex2Rem45.powersetCard 2)
    (hw : ex2WinCond d) :
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) := by
  rcases card_pair_of_mem_powersetCard hd with ⟨c₁, c₂, _, _, hne, rfl⟩
  rw [ex2WinCond_def] at hw
  rcases hw with hA | hB | hC | hD | hE | hF
  · rw [ex2CaseA_def] at hA; rw [hA]; exact ex2_win_caseA
  · rw [ex2CaseB_def] at hB; rw [hB]; exact ex2_win_caseB
  · exact ex2_win_caseC hd hC
  · exact ex2_win_caseD hne hd hD
  · exact ex2_win_caseE hne hd hE
  · exact ex2_win_caseF hd hF

private lemma ex2_lose_of_not_case (d : Finset Card) (hd : d ∈ ex2Rem45.powersetCard 2)
    (hnw : ¬ ex2WinCond d) :
    bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) := by
  rcases card_pair_of_mem_powersetCard hd with ⟨c₁, c₂, hc1, hc2, hne, rfl⟩
  have hne1 := (ex2_powersetCard_nonempty hd).1
  rw [ex2WinCond_def] at hnw
  simp only [not_or] at hnw
  rcases hnw with ⟨hnA, hnB, hnC, hnD, hnE, hnF⟩
  have h9_rem : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 7 → c = cardClub rankNine := by
    rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
  have hk_rem : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 11 → c ∈ ex2Subset 2 := by
    rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
  by_cases h9in : cardClub rankNine ∈ ({c₁, c₂} : Finset Card)
  · have h9c : c₁ = cardClub rankNine ∨ c₂ = cardClub rankNine :=
      (Finset.mem_insert.mp h9in).imp Eq.symm (fun h ↦ (Finset.mem_singleton.mp h).symm)
    have h49_s : ({cardDiamond rankNine, cardHeart rankNine, cardSpade rankNine,
        cardClub rankNine, cardHeart rankAce} : Finset Card) ∈
        (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5 := by
      refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by decide⟩
      simp only [ex2P2_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl (Or.inl rfl))
      · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      · exact Or.inr (Or.inr (by rcases h9c with h | h <;> simp [h]))
      · exact Or.inl (Or.inl rfl)
    have h49_cat : HandCategory.fourOfAKind ≤ (evalHand5 {cardDiamond rankNine, cardHeart rankNine,
        cardSpade rankNine, cardClub rankNine, cardHeart rankAce}).category := by
      rw [evalHand5_eq_evalHandList (l := [cardDiamond rankNine, cardHeart rankNine,
        cardSpade rankNine, cardClub rankNine, cardHeart rankAce]) (by decide)]; decide
    have hnot2sp : ¬ (c₁.1 = .spades ∧ c₂.1 = .spades) := by
      rintro ⟨hs1, hs2⟩
      rcases h9c with rfl | rfl
      · revert hs1; decide
      · revert hs2; decide
    have hlow : ∀ s ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5,
        (evalHand5 s).category < .fourOfAKind := by
      intro s hs
      refine evalHand5_cat_lt_fourOfAKind hs (isFlush_eq_false_of_suit_le_four hs
        (ex2_p1_suit_le_four hne hnot2sp)) fun r ↦ ?_
      have hadd := ex2_rank_filter_le_add (p := ex2P1) (d := {c₁, c₂}) r
      have hb := ex2_base_rank_counts.1 r
      by_cases hr7 : r = 7
      · subst hr7
        have hd1 := pair_filter_rank_card_le_one (c₁ := c₁) (c₂ := c₂) (r := 7) fun ⟨h1, h2⟩ ↦
          hne ((h9_rem c₁ hc1 h1).trans (h9_rem c₂ hc2 h2).symm)
        simp only [or_true, ↓reduceIte] at hb; omega
      · by_cases hr11 : r = 11
        · subst hr11
          have hd1 := pair_filter_rank_card_le_one (c₁ := c₁) (c₂ := c₂) (r := 11)
            fun ⟨h1, h2⟩ ↦ by
              rcases h9c with h9 | h9
              · rw [h9] at h1; revert h1; decide
              · rw [h9] at h2; revert h2; decide
          simp only [true_or, ↓reduceIte] at hb; omega
        · have := (Finset.card_filter_le ({c₁, c₂} : Finset Card)
            (fun c ↦ (c.2 : ℕ) = r)).trans Finset.card_le_two
          split_ifs at hb <;> omega
    exact bestHand7_lt_of_cat_lt hne1 hlow ⟨_, h49_s, h49_cat⟩
  · have hno_k : c₁ ∉ ex2Subset 2 ∧ c₂ ∉ ex2Subset 2 := by
      have h8 : ∀ c : Card, c ∈ ex2Subset 8 → c = cardClub rankNine := by
        rintro ⟨su, rk⟩ hc; cases su <;> fin_cases rk <;> revert hc <;> decide
      have hmem2 : ∀ c ∈ ex2Subset 2, c = cardDiamond rankKing ∨ c = cardHeart rankKing := by
        rintro ⟨su, rk⟩ hc; cases su <;> fin_cases rk <;> revert hc <;> decide
      have htwo : ∀ a b : Card, a ∈ ex2Subset 2 → b ∈ ex2Subset 2 → a ≠ b →
          {a, b} = ({cardDiamond rankKing, cardHeart rankKing} : Finset Card) := by
        intro a b ha hb hab
        rcases hmem2 a ha with rfl | rfl <;> rcases hmem2 b hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Finset.pair_comm _ _
        · exact absurd rfl hab
      rw [ex2CaseB_def] at hnB
      rw [ex2CaseC_def] at hnC
      constructor
      · intro hk1; by_cases hk2 : c₂ ∈ ex2Subset 2
        · exact hnB (htwo c₁ c₂ hk1 hk2 hne)
        · exact hnC ⟨c₁, hk1, c₂, Finset.mem_sdiff.mpr ⟨hc2, fun h ↦
            (Finset.mem_union.mp h).elim hk2 fun h' ↦ h9in (h8 c₂ h' ▸ by simp)⟩, rfl⟩
      · intro hk2; by_cases hk1 : c₁ ∈ ex2Subset 2
        · exact hnB (htwo c₁ c₂ hk1 hk2 hne)
        · exact hnC ⟨c₂, hk2, c₁, Finset.mem_sdiff.mpr ⟨hc1, fun h ↦
            (Finset.mem_union.mp h).elim hk1 fun h' ↦ h9in (h8 c₁ h' ▸ by simp)⟩,
            Finset.pair_comm c₁ c₂⟩
    have hno_k11 : (c₁.2 : ℕ) ≠ 11 ∧ (c₂.2 : ℕ) ≠ 11 :=
      ⟨fun h11 ↦ hno_k.1 (hk_rem c₁ hc1 h11), fun h11 ↦ hno_k.2 (hk_rem c₂ hc2 h11)⟩
    have hno_97 : (c₁.2 : ℕ) ≠ 7 ∧ (c₂.2 : ℕ) ≠ 7 :=
      ⟨fun h7 ↦ h9in (h9_rem c₁ hc1 h7 ▸ by simp), fun h7 ↦ h9in (h9_rem c₂ hc2 h7 ▸ by simp)⟩
    have hnqj : ¬ (((c₁.2 : ℕ) = 10 ∧ (c₂.2 : ℕ) = 9) ∨ ((c₁.2 : ℕ) = 9 ∧ (c₂.2 : ℕ) = 10)) := by
      have hq_mem : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 10 → c ∈ ex2Subset 3 ∪ ex2Subset 4 := by
        rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
      have hj_mem : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 9 → c ∈ ex2Subset 5 ∪ ex2Subset 6 := by
        rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
      rw [ex2CaseA_def] at hnA
      rw [ex2CaseF_def] at hnF
      rintro (⟨h10, h9⟩ | ⟨h9, h10⟩)
      · by_cases ha : ({c₁, c₂} : Finset Card) = {cardSpade rankQueen, cardSpade rankJack}
        · exact hnA ha
        · exact hnF ⟨⟨c₁, hq_mem c₁ hc1 h10, c₂, hj_mem c₂ hc2 h9, rfl⟩, ha⟩
      · by_cases ha : ({c₁, c₂} : Finset Card) = {cardSpade rankQueen, cardSpade rankJack}
        · exact hnA ha
        · exact hnF ⟨⟨c₂, hq_mem c₂ hc2 h10, c₁, hj_mem c₁ hc1 h9, Finset.pair_comm c₁ c₂⟩, ha⟩
    by_cases h2sp : c₁.1 = .spades ∧ c₂.1 = .spades
    · have hace : cardSpade rankAce = c₁ ∨ cardSpade rankAce = c₂ := by
        have hsp_rem : ∀ c ∈ ex2Rem45, c.1 = .spades →
            c = cardSpade rankAce ∨ c ∈ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 := by
          rintro ⟨su, rk⟩ hc hsu; cases su <;> fin_cases rk <;> revert hc hsu <;> decide
        by_contra hnone; push Not at hnone
        rw [ex2CaseE_def] at hnE
        rw [ex2CaseA_def] at hnA
        refine hnE ⟨fun x hx ↦ ?_, hnA⟩
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact (hsp_rem x hc1 h2sp.1).resolve_left (Ne.symm hnone.1)
        · rw [Finset.mem_singleton.mp hx']
          exact (hsp_rem c₂ hc2 h2sp.2).resolve_left (Ne.symm hnone.2)
      have hfh_s : ({cardHeart rankAce, cardSpade rankAce, cardDiamond rankNine,
          cardHeart rankNine, cardSpade rankNine} : Finset Card) ∈
          (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5 := by
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by decide⟩
        simp only [ex2P2_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inr (by rcases hace with h | h <;> simp [h]))
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      have hfh_cat : HandCategory.fullHouse ≤ (evalHand5 {cardHeart rankAce, cardSpade rankAce,
          cardDiamond rankNine, cardHeart rankNine, cardSpade rankNine}).category := by
        rw [evalHand5_eq_evalHandList (l := [cardHeart rankAce, cardSpade rankAce,
          cardDiamond rankNine, cardHeart rankNine, cardSpade rankNine]) (by decide)]; decide
      have hne_rk : (c₁.2 : ℕ) ≠ (c₂.2 : ℕ) := fun heq ↦
        hne (Prod.ext (h2sp.1.trans h2sp.2.symm) (Fin.ext heq))
      have hp1_le2 := p1_rank_count_le_two hno_k11 hno_97 (fun ⟨h1, h2⟩ ↦ hne_rk (h1.trans h2.symm))
      have hlow : ∀ s ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5,
          (evalHand5 s).category < .fullHouse := fun s hs ↦
        lt_of_le_of_lt (evalHand5_cat_le_flush hs hp1_le2 (no_straight_p1 hs hnqj)) (by decide)
      exact bestHand7_lt_of_cat_lt hne1 hlow ⟨_, hfh_s, hfh_cat⟩
    · have hnot_two10 : ¬ ((c₁.2 : ℕ) = 8 ∧ (c₂.2 : ℕ) = 8) := by
        rintro ⟨h1, h2⟩
        have h10_mem : ∀ c ∈ ex2Rem45, (c.2 : ℕ) = 8 → c ∈ ex2Subset 7 := by
          rintro ⟨su, rk⟩ hc hrk; cases su <;> fin_cases rk <;> revert hc hrk <;> decide
        rw [ex2CaseD_def] at hnD
        refine hnD fun x hx ↦ ?_
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact h10_mem x hc1 h1
        · rw [Finset.mem_singleton.mp hx']; exact h10_mem c₂ hc2 h2
      have hlow : ∀ s ∈ (ex2P1 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5,
          (evalHand5 s).category < .threeOfAKind := fun s hs ↦
        lt_of_le_of_lt (evalHand5_cat_le_twoPair hs (isFlush_eq_false_of_suit_le_four hs
          (ex2_p1_suit_le_four hne h2sp)) (p1_rank_count_le_two hno_k11 hno_97 hnot_two10)
          (no_straight_p1 hs hnqj)) (by decide)
      have h39_s : ({cardHeart rankAce, cardDiamond rankNine, cardHeart rankNine,
          cardSpade rankTen, cardSpade rankNine} : Finset Card) ∈
          (ex2P2 ∪ (ex2Flop ∪ {c₁, c₂})).powersetCard 5 := by
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, by decide⟩
        simp only [ex2P2_def, ex2Flop_def, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl (Or.inl rfl))
        · exact Or.inr (Or.inl (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inl (Or.inr (Or.inr rfl)))
      have h39_cat : HandCategory.threeOfAKind ≤ (evalHand5 {cardHeart rankAce,
          cardDiamond rankNine, cardHeart rankNine, cardSpade rankTen,
          cardSpade rankNine}).category := by
        rw [evalHand5_eq_evalHandList (l := [cardHeart rankAce, cardDiamond rankNine,
          cardHeart rankNine, cardSpade rankTen, cardSpade rankNine]) (by decide)]; decide
      exact bestHand7_lt_of_cat_lt hne1 hlow ⟨_, h39_s, h39_cat⟩

/-- There is no chance of a tie on any of the `990` turn-river pairs in Example 3. -/
theorem ex2_no_ties :
    ∀ d ∈ ex2Rem45.powersetCard 2,
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) ≠ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) := by
  intro d hd
  by_cases hw : ex2WinCond d
  · exact (ex2_win_of_case d hd hw).ne'
  · exact (ex2_lose_of_not_case d hd hw).ne

/-- Exact `bestHand7` characterization of Player 1 wins over all `990` turn-river pairs:
Player 1 wins iff one of the six events `(a)–(f)` occurs. -/
theorem ex2_p1_win_iff :
    ∀ d ∈ ex2Rem45.powersetCard 2,
      bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)) ↔
        ex2WinCond d := by
  intro d hd
  constructor
  · intro hlt; by_contra hnw; exact lt_asymm hlt (ex2_lose_of_not_case d hd hnw)
  · exact ex2_win_of_case d hd

/-- Verification of the four televised runs in Example 3 (`J♥-A♦` wins for Player 2;
`K♥-3♣`, `7♠-8♠`, and `Q♣-K♦` each win for Player 1). -/
theorem ex2_actual_four_runs :
    bestHand7 (ex2P1 ∪ (ex2Flop ∪ {cardHeart rankJack, cardDiamond rankAce})) <
      bestHand7 (ex2P2 ∪ (ex2Flop ∪ {cardHeart rankJack, cardDiamond rankAce})) ∧
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {cardHeart rankKing, cardClub rankThree})) <
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ {cardHeart rankKing, cardClub rankThree})) ∧
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {cardSpade rankSeven, cardSpade rankEight})) <
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ {cardSpade rankSeven, cardSpade rankEight})) ∧
    bestHand7 (ex2P2 ∪ (ex2Flop ∪ {cardClub rankQueen, cardDiamond rankKing})) <
      bestHand7 (ex2P1 ∪ (ex2Flop ∪ {cardClub rankQueen, cardDiamond rankKing})) := by
  have hmem : ∀ a b : Card, a ∈ ex2Rem45 → b ∈ ex2Rem45 → a ≠ b →
      ({a, b} : Finset Card) ∈ ex2Rem45.powersetCard 2 := fun a b ha hb hne ↦
    Finset.mem_powersetCard.mpr ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb),
      Finset.card_pair hne⟩
  have h1 : ({cardHeart rankJack, cardDiamond rankAce} : Finset Card) ∈
      ex2Rem45.powersetCard 2 := hmem _ _ (by decide) (by decide) (by decide)
  have h2 : ({cardHeart rankKing, cardClub rankThree} : Finset Card) ∈
      ex2Rem45.powersetCard 2 := hmem _ _ (by decide) (by decide) (by decide)
  have h3 : ({cardSpade rankSeven, cardSpade rankEight} : Finset Card) ∈
      ex2Rem45.powersetCard 2 := hmem _ _ (by decide) (by decide) (by decide)
  have h4 : ({cardClub rankQueen, cardDiamond rankKing} : Finset Card) ∈
      ex2Rem45.powersetCard 2 := hmem _ _ (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ex2_lose_of_not_case _ h1 fun hw ↦ ?_
    rw [ex2WinCond_def] at hw
    rcases hw with hA | hB | hC | hD | hE | hF
    · rw [ex2CaseA_def] at hA; revert hA; decide
    · rw [ex2CaseB_def] at hB; revert hB; decide
    · rw [ex2CaseC_def] at hC
      rcases hC with ⟨k, hk, y, _, heq⟩
      have hk1 : k ∈ ({cardHeart rankJack, cardDiamond rankAce} : Finset Card) :=
        heq ▸ Finset.mem_insert_self k {y}
      rcases Finset.mem_insert.mp hk1 with rfl | hk2
      · revert hk; decide
      · rw [Finset.mem_singleton.mp hk2] at hk; revert hk; decide
    · rw [ex2CaseD_def] at hD; revert hD; decide
    · rw [ex2CaseE_def] at hE; exact absurd (hE.1 (Finset.mem_insert_self _ _)) (by decide)
    · rw [ex2CaseF_def] at hF
      rcases hF with ⟨⟨q, hq, j, _, heq⟩, _⟩
      have hq1 : q ∈ ({cardHeart rankJack, cardDiamond rankAce} : Finset Card) :=
        heq ▸ Finset.mem_insert_self q {j}
      rcases Finset.mem_insert.mp hq1 with rfl | hq2
      · revert hq; decide
      · rw [Finset.mem_singleton.mp hq2] at hq; revert hq; decide
  · exact (ex2_p1_win_iff _ h2).mpr ((ex2WinCond_def _).mpr (Or.inr (Or.inr (Or.inl
      ((ex2CaseC_def _).mpr
        ⟨cardHeart rankKing, (by decide), cardClub rankThree, (by decide), rfl⟩)))))
  · exact (ex2_p1_win_iff _ h3).mpr ((ex2WinCond_def _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ((ex2CaseE_def _).mpr ⟨(by decide), (by decide)⟩)))))))
  · exact (ex2_p1_win_iff _ h4).mpr ((ex2WinCond_def _).mpr (Or.inr (Or.inr (Or.inl
      ((ex2CaseC_def _).mpr
        ⟨cardDiamond rankKing, (by decide), cardClub rankQueen, (by decide),
          Finset.pair_comm _ _⟩)))))

end Papers.arxiv_2409_03607
