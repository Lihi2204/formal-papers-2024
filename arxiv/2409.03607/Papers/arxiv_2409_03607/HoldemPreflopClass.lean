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

public import Papers.arxiv_2409_03607.HoldemPreflopData
public import Papers.arxiv_2409_03607.PokerHands
import Mathlib.Tactic.FinCases

/-!
# Complete `bestHand7` Classification for Preflop A♦A♣ vs. A♠A♥

This supporting module proves the exact outcome classification of all `1,712,304` 5-card boards
from `ex5Rem48.powersetCard 5` on actual `bestHand7` in Example 4 (`\label{ex5}`, Section 2.3 of
`arXiv:2409.03607`), without enumerating all boards, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `bestHand7_eq_of_suitCounts_le_three`, `bestHand7_eq_of_suit_card_le_three`: any 5-card board
  with `≤ 3` cards in every suit yields an exact `bestHand7` tie.
- `ex5ClubSFTies7`, `ex5P1SFTies14`, `ex5P2SFTies14`, `ex5_sfTies14_properties`: the 14
  non-King-high straight-flush boards per player (`7` clubs + `7` diamonds for Player 1, `7`
  hearts + `7` spades for Player 2) that tie despite `4 ≤ suitCounts b i`.
- `ex5_actual_outcome_iff`: complete equivalence characterizing when Player 1 wins, Player 2 wins,
  or the two hands tie on actual `bestHand7`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_03607

open Finset

private lemma isFlush_eq_expr (h : Finset Card) :
    isFlush h = (decide (h.card = 5) && allSameSuit h) :=
  rfl

private lemma evalHand5_eq_expr (h : Finset Card) :
    evalHand5 h = evalFromRanksAndFlush (sortedRanks h) (isFlush h) :=
  rfl

private lemma evalFromRanksAndFlush_eq_expr (ranks : List ℕ) (flush : Bool) :
    evalFromRanksAndFlush ranks flush =
      if ranks.length ≠ 5 then ⊥
      else
        match sortGroups (groupRuns ranks) with
        | [(4, rQuad), (1, rKicker)] => ⟨.fourOfAKind, [rQuad, rKicker]⟩
        | [(3, rTrips), (2, rPair)] => ⟨.fullHouse, [rTrips, rPair]⟩
        | [(3, rTrips), (1, k1), (1, k2)] => ⟨.threeOfAKind, [rTrips, k1, k2]⟩
        | [(2, rHi), (2, rLo), (1, rKicker)] => ⟨.twoPair, [rHi, rLo, rKicker]⟩
        | [(2, rPair), (1, k1), (1, k2), (1, k3)] => ⟨.onePair, [rPair, k1, k2, k3]⟩
        | _ =>
          match flush, straightHigh? ranks with
          | true, some hi => ⟨.straightFlush, [hi]⟩
          | true, none => ⟨.flush, ranks⟩
          | false, some hi => ⟨.straight, [hi]⟩
          | false, none => ⟨.highCard, ranks⟩ :=
  rfl

private lemma evalHand5_congr {h₁ h₂ : Finset Card} (hr : sortedRanks h₁ = sortedRanks h₂)
    (hf : isFlush h₁ = isFlush h₂) : evalHand5 h₁ = evalHand5 h₂ := by
  rw [evalHand5_eq_expr h₁, evalHand5_eq_expr h₂, hr, hf]

private lemma bestHand7_le {h : Finset Card} {r : HandRank}
    (hs : ∀ s ∈ h.powersetCard 5, evalHand5 s ≤ r) : bestHand7 h ≤ r :=
  Finset.sup_le hs

private def swapPlayersCard (c : Card) : Card :=
  if c.2 = rankAce then
    match c.1 with
    | .diamonds => cardSpade rankAce
    | .spades => cardDiamond rankAce
    | .clubs => cardHeart rankAce
    | .hearts => cardClub rankAce
  else c

private lemma swapPlayersCard_involutive : Function.Involutive swapPlayersCard := by
  rintro ⟨s, r⟩
  by_cases hr : r = rankAce
  · cases s <;> simp [swapPlayersCard, hr]
  · simp [swapPlayersCard, hr]

private def swapPlayersEquiv : Card ≃ Card :=
  swapPlayersCard_involutive.toPerm swapPlayersCard

private def swapPlayersEmb : Card ↪ Card :=
  swapPlayersEquiv.toEmbedding

private lemma swapPlayersEmb_apply (c : Card) : swapPlayersEmb c = swapPlayersCard c := rfl

private lemma swapPlayersCard_rank (c : Card) : (swapPlayersCard c).2 = c.2 := by
  rcases c with ⟨s, r⟩
  by_cases hr : r = rankAce
  · cases s <;> simp [swapPlayersCard, hr]
  · simp [swapPlayersCard, hr]

private lemma map_swapPlayersEmb_union {b : Finset Card} (hb : b ⊆ ex5Rem48) :
    (ex5P1 ∪ b).map swapPlayersEmb = ex5P2 ∪ b := by
  ext ⟨su, rk⟩
  simp only [mem_map, swapPlayersEmb_apply, mem_union]
  constructor
  · rintro ⟨c, hc₁ | hc₂, hEq⟩
    · left
      rw [ex5P1_def] at hc₁
      rw [ex5P2_def]
      rcases mem_insert.mp hc₁ with hc_eq | hmem
      · rw [hc_eq] at hEq
        change (Suit.spades, rankAce) = (su, rk) at hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp
      · rw [mem_singleton.mp hmem] at hEq
        change (Suit.hearts, rankAce) = (su, rk) at hEq
        rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        simp
    · right
      have hna : c.2 ≠ rankAce := (mem_ex5Rem48_iff c).mp (hb hc₂)
      simpa [swapPlayersCard, hna, ← hEq] using hc₂
  · rintro (hc₁ | hc₂)
    · rw [ex5P2_def] at hc₁
      rcases mem_insert.mp hc₁ with hsp | hhe
      · refine ⟨cardDiamond rankAce, Or.inl ?_, ?_⟩
        · rw [ex5P1_def]; simp
        · simp [hsp, swapPlayersCard]
      · refine ⟨cardClub rankAce, Or.inl ?_, ?_⟩
        · rw [ex5P1_def]; simp
        · simp [mem_singleton.mp hhe, swapPlayersCard]
    · have hna : (su, rk).2 ≠ rankAce := (mem_ex5Rem48_iff (su, rk)).mp (hb hc₂)
      exact ⟨(su, rk), Or.inr hc₂, by simp [swapPlayersCard, hna]⟩

private lemma sortedRanks_map_swapPlayersEmb (s : Finset Card) :
    sortedRanks (s.map swapPlayersEmb) = sortedRanks s := by
  apply sortRanksDesc_eq_of_perm
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe,
    Finset.sort_eq, Finset.sort_eq, Finset.map_val, Multiset.map_map]
  congr 1
  ext x
  simp [swapPlayersEmb_apply, swapPlayersCard_rank]

private lemma isFlush_eq_false_of_max_three {p b h : Finset Card}
    (hp : ∀ s : Suit, (p.filter (fun c => c.1 = s)).card ≤ 1)
    (hb : ∀ i : Fin 4, suitCounts b i ≤ 3)
    (hh : h ∈ (p ∪ b).powersetCard 5) : isFlush h = false := by
  rw [Bool.eq_false_iff]
  intro hfl
  rw [isFlush_eq_expr, Bool.and_eq_true, decide_eq_true_eq, allSameSuit_eq_true_iff] at hfl
  rcases hfl with ⟨hcard, s, hs⟩
  have hsub : h ⊆ (p.filter (fun c => c.1 = s)) ∪ (b.filter (fun c => c.1 = s)) := by
    intro c hc
    have hmem := (mem_powersetCard.mp hh).1 hc
    rcases mem_union.mp hmem with hcp | hcb
    · exact mem_union_left _ (mem_filter.mpr ⟨hcp, hs c hc⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hcb, hs c hc⟩)
  have hb_le : (b.filter (fun c => c.1 = s)).card ≤ 3 := by
    have h0 := hb (suitEquivFin4 s)
    simpa [suitCounts_apply] using h0
  have hcard_le : h.card ≤ (p.filter (fun c => c.1 = s)).card +
      (b.filter (fun c => c.1 = s)).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  have hp_le := hp s
  omega

/-- Necessity half of line 278 on actual `bestHand7`, proved without brute-forcing `choose 48 5`
boards: if every suit has at most 3 cards on a 5-card board `b ⊆ ex5Rem48`, then Player 1
(`A♦-A♣`) and Player 2 (`A♠-A♥`) have identical `bestHand7` values and split the pot. -/
theorem bestHand7_eq_of_suitCounts_le_three {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hmax : ∀ i : Fin 4, suitCounts b i ≤ 3) :
    bestHand7 (ex5P1 ∪ b) = bestHand7 (ex5P2 ∪ b) := by
  have hbSub : b ⊆ ex5Rem48 := (mem_powersetCard.mp hb).1
  have hp1 : ∀ s : Suit, (ex5P1.filter (fun c => c.1 = s)).card ≤ 1 := fun s => by
    rw [ex5P1_def]; cases s <;> decide
  have hp2 : ∀ s : Suit, (ex5P2.filter (fun c => c.1 = s)).card ≤ 1 := fun s => by
    rw [ex5P2_def]; cases s <;> decide
  have hmap : (ex5P1 ∪ b).map swapPlayersEmb = ex5P2 ∪ b := map_swapPlayersEmb_union hbSub
  apply le_antisymm
  · refine bestHand7_le fun s hs => ?_
    have hs' : s.map swapPlayersEmb ∈ (ex5P2 ∪ b).powersetCard 5 := by
      rw [← hmap, powersetCard_map]
      exact mem_map_of_mem _ hs
    have heq : evalHand5 s = evalHand5 (s.map swapPlayersEmb) :=
      evalHand5_congr (sortedRanks_map_swapPlayersEmb s).symm
        (by rw [isFlush_eq_false_of_max_three hp1 hmax hs,
          isFlush_eq_false_of_max_three hp2 hmax hs'])
    rw [heq]
    exact evalHand5_le_bestHand7 hs'
  · refine bestHand7_le fun s' hs' => ?_
    have hs'' : s'.map swapPlayersEmb ∈ (ex5P1 ∪ b).powersetCard 5 := by
      have hmap2 : (ex5P2 ∪ b).map swapPlayersEmb = ex5P1 ∪ b := by
        rw [← hmap, map_map]
        ext c
        simp only [mem_map, Function.Embedding.trans_apply, swapPlayersEmb_apply]
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hidem : swapPlayersCard (swapPlayersCard x) = x := swapPlayersCard_involutive x
          rwa [hidem]
        · intro hc
          exact ⟨c, hc, swapPlayersCard_involutive c⟩
      rw [← hmap2, powersetCard_map]
      exact mem_map_of_mem _ hs'
    have heq : evalHand5 s' = evalHand5 (s'.map swapPlayersEmb) :=
      evalHand5_congr (sortedRanks_map_swapPlayersEmb s').symm
        (by rw [isFlush_eq_false_of_max_three hp2 hmax hs',
          isFlush_eq_false_of_max_three hp1 hmax hs''])
    rw [heq]
    exact evalHand5_le_bestHand7 hs''

/-- Suit-indexed version of `bestHand7_eq_of_suitCounts_le_three`. -/
theorem bestHand7_eq_of_suit_card_le_three {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hmax : ∀ s : Suit, (b.filter (fun c => c.1 = s)).card ≤ 3) :
    bestHand7 (ex5P1 ∪ b) = bestHand7 (ex5P2 ∪ b) :=
  bestHand7_eq_of_suitCounts_le_three hb fun i => by
    rw [suitCounts_apply]
    exact hmax (suitEquivFin4.symm i)

private lemma mem_insertGroupDesc {x : ℕ × ℕ} :
    ∀ {gs : List (ℕ × ℕ)} {p : ℕ × ℕ}, p ∈ insertGroupDesc x gs → p = x ∨ p ∈ gs
  | [], _, hp => by
    simp only [insertGroupDesc, List.mem_singleton] at hp
    exact Or.inl hp
  | y :: ys, p, hp => by
    unfold insertGroupDesc at hp
    split_ifs at hp
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem
    · rcases List.mem_cons.mp hp with rfl | hmem
      · exact Or.inr List.mem_cons_self
      · exact (mem_insertGroupDesc hmem).elim Or.inl fun h => Or.inr (List.mem_cons_of_mem y h)

private lemma mem_sortGroups_iff :
    ∀ {gs : List (ℕ × ℕ)} {p : ℕ × ℕ}, p ∈ sortGroups gs → p ∈ gs
  | [], _, hp => by simp [sortGroups] at hp
  | x :: xs, _, hp => by
    unfold sortGroups at hp
    exact (mem_insertGroupDesc hp).elim (fun h => h ▸ List.mem_cons_self) fun h =>
      List.mem_cons_of_mem x (mem_sortGroups_iff h)

private lemma fst_le_count_of_mem_groupRuns :
    ∀ {l : List ℕ} {p : ℕ × ℕ}, p ∈ groupRuns l → p.1 ≤ l.count p.2 ∧ p.2 ∈ l
  | [], _, hp => by simp [groupRuns] at hp
  | r :: rs, p, hp => by
    unfold groupRuns at hp
    cases hgr : groupRuns rs with
    | nil =>
      rw [hgr] at hp
      rcases List.mem_singleton.mp hp with rfl
      exact ⟨by simp, List.mem_cons_self⟩
    | cons kr rest =>
      obtain ⟨k, r'⟩ := kr
      rw [hgr] at hp
      dsimp only at hp
      have hkr_mem : (k, r') ∈ groupRuns rs := hgr ▸ List.mem_cons_self
      split_ifs at hp with hrr'
      · rcases List.mem_cons.mp hp with rfl | hrest
        · have ih := fst_le_count_of_mem_groupRuns hkr_mem
          rw [← hrr'] at ih
          dsimp only at ih
          exact ⟨by simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]; omega,
            List.mem_cons_self⟩
        · have ih := fst_le_count_of_mem_groupRuns (hgr ▸ List.mem_cons_of_mem _ hrest)
          exact ⟨le_trans ih.1 (by simp [List.count_cons]), List.mem_cons_of_mem _ ih.2⟩
      · rcases List.mem_cons.mp hp with rfl | hrest
        · exact ⟨by simp, List.mem_cons_self⟩
        · have ih := fst_le_count_of_mem_groupRuns (hgr ▸ hrest)
          exact ⟨le_trans ih.1 (by simp [List.count_cons]), List.mem_cons_of_mem _ ih.2⟩

private lemma sortedRanks_length_eq {s : Finset Card} : (sortedRanks s).length = s.card := by
  rw [sortedRanks_eq_of_val_eq (Finset.sort_eq s cardLe).symm, (perm_sortRanksDesc _).length_eq,
    List.length_map, Finset.length_sort]

private lemma mem_sortedRanks_iff {s : Finset Card} {x : ℕ} :
    x ∈ sortedRanks s ↔ ∃ c ∈ s, (c.2 : ℕ) = x := by
  rw [sortedRanks_eq_of_val_eq (Finset.sort_eq s cardLe).symm, (perm_sortRanksDesc _).mem_iff,
    List.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, (Finset.mem_sort cardLe).mp hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨c, (Finset.mem_sort cardLe).mpr hc, rfl⟩

private lemma sortedRanks_count_eq {s : Finset Card} {r : Rank} :
    (sortedRanks s).count (r : ℕ) = (s.filter (fun c => c.2 = r)).card := by
  classical
  rw [sortedRanks_eq_of_val_eq (Finset.sort_eq s cardLe).symm, (perm_sortRanksDesc _).count_eq,
    ← Multiset.coe_count, ← Multiset.map_coe, Finset.sort_eq, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map]
  have hf : s.val.filter ((fun x : ℕ => (r : ℕ) = x) ∘ fun c : Card => (c.2 : ℕ)) =
      s.val.filter (fun c : Card => c.2 = r) := by
    refine Multiset.filter_congr fun c _ => ?_
    simp only [Function.comp_def]
    exact ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩
  rw [hf]
  change (s.val.filter (fun c : Card => c.2 = r)).card = (s.filter (fun c => c.2 = r)).card
  rw [← Finset.filter_val, Finset.card_def]

private lemma evalFromRanksAndFlush_false_lt_flush {ranks : List ℕ}
    (hmax : ∀ p ∈ sortGroups (groupRuns ranks), p.1 ≤ 2) :
    (evalFromRanksAndFlush ranks false).category < .flush := by
  rw [evalFromRanksAndFlush_eq_expr]
  split_ifs
  · decide
  · split
    · next heq =>
      have h4 := hmax _ (heq ▸ List.mem_cons_self)
      dsimp only at h4; omega
    · next heq =>
      have h3 := hmax _ (heq ▸ List.mem_cons_self)
      dsimp only at h3; omega
    · next heq =>
      have h3 := hmax _ (heq ▸ List.mem_cons_self)
      dsimp only at h3; omega
    · dsimp only; decide
    · dsimp only; decide
    · cases straightHigh? ranks <;> dsimp only <;> decide

private lemma evalHand5_cat_lt_flush_of_no_flush_no_trips {s : Finset Card}
    (hnf : isFlush s = false) (hrank : ∀ r : Rank, (s.filter (fun c => c.2 = r)).card ≤ 2) :
    (evalHand5 s).category < .flush := by
  rw [evalHand5_eq_expr, hnf]
  refine evalFromRanksAndFlush_false_lt_flush fun p hp => ?_
  have hp' := fst_le_count_of_mem_groupRuns (mem_sortGroups_iff hp)
  rcases mem_sortedRanks_iff.mp hp'.2 with ⟨c, _, hc⟩
  rw [← hc, sortedRanks_count_eq] at hp'
  exact hp'.1.trans (hrank c.2)

private lemma evalHand5_of_five_sameSuit {fc : Finset Card} (h5 : fc.card = 5) {su : Suit}
    (hsu : ∀ c ∈ fc, c.1 = su) :
    evalHand5 fc = match straightHigh? (sortedRanks fc) with
      | some hi => ⟨.straightFlush, [hi]⟩
      | none => ⟨.flush, sortedRanks fc⟩ := by
  have hfl : isFlush fc = true := by
    rw [isFlush_eq_expr, Bool.and_eq_true, decide_eq_true_eq, allSameSuit_eq_true_iff]
    exact ⟨h5, su, hsu⟩
  have hnodup : (sortedRanks fc).Nodup := by
    rw [sortedRanks_eq_of_val_eq (Finset.sort_eq fc cardLe).symm, (perm_sortRanksDesc _).nodup_iff,
      List.nodup_map_iff_inj_on (Finset.sort_nodup fc cardLe)]
    intro a ha b hb hab
    have ha' := (Finset.mem_sort cardLe).mp ha
    have hb' := (Finset.mem_sort cardLe).mp hb
    exact Prod.ext ((hsu a ha').trans (hsu b hb').symm) (Fin.ext hab)
  have hmax1 : ∀ p ∈ sortGroups (groupRuns (sortedRanks fc)), p.1 ≤ 1 := by
    intro p hp
    have hp' := fst_le_count_of_mem_groupRuns (mem_sortGroups_iff hp)
    have hle1 : (sortedRanks fc).count p.2 ≤ 1 := by
      rw [List.Nodup.count hnodup]; split_ifs <;> omega
    exact hp'.1.trans hle1
  have hlen : (sortedRanks fc).length = 5 := sortedRanks_length_eq.trans h5
  rw [evalHand5_eq_expr, hfl, evalFromRanksAndFlush_eq_expr]
  rw [ite_eq_right_iff.mpr fun h => absurd hlen h]
  split
  · next heq => have h4 := hmax1 _ (heq ▸ List.mem_cons_self); dsimp only at h4; omega
  · next heq => have h3 := hmax1 _ (heq ▸ List.mem_cons_self); dsimp only at h3; omega
  · next heq => have h3 := hmax1 _ (heq ▸ List.mem_cons_self); dsimp only at h3; omega
  · next heq => have h2 := hmax1 _ (heq ▸ List.mem_cons_self); dsimp only at h2; omega
  · next heq => have h2 := hmax1 _ (heq ▸ List.mem_cons_self); dsimp only at h2; omega
  · cases straightHigh? (sortedRanks fc) <;> rfl

private lemma rankCount_ex5P2_union_le_two {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hclubs : 4 ≤ suitCounts b 0) (r : Rank) :
    ((ex5P2 ∪ b).filter (fun c => c.2 = r)).card ≤ 2 := by
  have hbSub := (mem_powersetCard.mp hb).1
  have hbCard := (mem_powersetCard.mp hb).2
  by_cases hr : r = rankAce
  · have hsub : (ex5P2 ∪ b).filter (fun c => c.2 = r) ⊆ ex5P2 := by
      intro c hc
      rcases mem_union.mp (mem_filter.mp hc).1 with hc2 | hcb
      · exact hc2
      · exact absurd ((mem_filter.mp hc).2.trans hr) ((mem_ex5Rem48_iff c).mp (hbSub hcb))
    exact (card_le_card hsub).trans ex5P2_card.le
  · have hsub : (ex5P2 ∪ b).filter (fun c => c.2 = r) ⊆
        {cardClub r} ∪ b.filter (fun c => c.1 ≠ .clubs) := by
      intro c hc
      rcases mem_filter.mp hc with ⟨hcu, hcr⟩
      rcases mem_union.mp hcu with hc2 | hcb
      · rw [ex5P2_def] at hc2
        rcases mem_insert.mp hc2 with rfl | hm
        · exact absurd hcr (Ne.symm hr)
        · rw [mem_singleton.mp hm] at hcr; exact absurd hcr (Ne.symm hr)
      · by_cases hs : c.1 = .clubs
        · exact mem_union_left _ (mem_singleton.mpr (Prod.ext hs hcr))
        · exact mem_union_right _ (mem_filter.mpr ⟨hcb, hs⟩)
    have hnon : (b.filter (fun c => c.1 ≠ .clubs)).card ≤ 1 := by
      have hdisj : Disjoint (b.filter (fun c => c.1 = .clubs))
          (b.filter (fun c => c.1 ≠ .clubs)) := by
        rw [disjoint_left]; intro c hc1 hc2
        exact (mem_filter.mp hc2).2 (mem_filter.mp hc1).2
      have hun : b.filter (fun c => c.1 = .clubs) ∪ b.filter (fun c => c.1 ≠ .clubs) = b := by
        ext c; simp only [mem_union, mem_filter]; tauto
      have hadd := congrArg Finset.card hun
      rw [card_union_of_disjoint hdisj, hbCard] at hadd
      have hc0 : (b.filter (fun c => c.1 = .clubs)).card = suitCounts b 0 := by
        rw [suitCounts_apply]; rfl
      omega
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (by rw [card_singleton]; omega))

private lemma bestHand7_ex5_club_four {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hclubs : suitCounts b 0 = 4) :
    bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) := by
  have hbSub := (mem_powersetCard.mp hb).1
  have hbCard := (mem_powersetCard.mp hb).2
  let fc : Finset Card := insert (cardClub rankAce) (b.filter (fun c => c.1 = .clubs))
  have hca_nmem : cardClub rankAce ∉ b.filter (fun c => c.1 = .clubs) := fun h =>
    (mem_ex5Rem48_iff _).mp (hbSub (mem_filter.mp h).1) rfl
  have hfc_sub : fc ⊆ ex5P1 ∪ b := by
    intro c hc
    rcases mem_insert.mp hc with rfl | hcb
    · exact mem_union_left _ (by rw [ex5P1_def]; simp)
    · exact mem_union_right _ (mem_filter.mp hcb).1
  have hfc_card : fc.card = 5 := by
    rw [card_insert_of_notMem hca_nmem]
    have hc0 : (b.filter (fun c => c.1 = .clubs)).card = 4 := by
      change (b.filter (fun c => c.1 = suitEquivFin4.symm 0)).card = 4
      rwa [← suitCounts_apply]
    omega
  have hfc_su : ∀ c ∈ fc, c.1 = .clubs := fun c hc => by
    rcases mem_insert.mp hc with rfl | hcb
    · rfl
    · exact (mem_filter.mp hcb).2
  have hfc_ge : .flush ≤ (evalHand5 fc).category := by
    rw [evalHand5_of_five_sameSuit hfc_card hfc_su]
    cases straightHigh? (sortedRanks fc) <;> dsimp only <;> decide
  have hfc_le : evalHand5 fc ≤ bestHand7 (ex5P1 ∪ b) :=
    evalHand5_le_bestHand7 (mem_powersetCard.mpr ⟨hfc_sub, hfc_card⟩)
  have hne : ((ex5P2 ∪ b).powersetCard 5).Nonempty :=
    ⟨b, mem_powersetCard.mpr ⟨subset_union_right, hbCard⟩⟩
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup _ hne evalHand5
  have hsup : bestHand7 (ex5P2 ∪ b) = evalHand5 s := hmax
  have hsf : isFlush s = false := by
    rw [Bool.eq_false_iff]
    intro hfl
    rw [isFlush_eq_expr, Bool.and_eq_true, decide_eq_true_eq, allSameSuit_eq_true_iff] at hfl
    rcases hfl with ⟨hs5, su, hsu⟩
    have hsub : s ⊆ (ex5P2.filter (fun c => c.1 = su)) ∪ (b.filter (fun c => c.1 = su)) := by
      intro c hc
      rcases mem_union.mp ((mem_powersetCard.mp hs).1 hc) with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨h, hsu c hc⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨h, hsu c hc⟩)
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    have hdisj : Disjoint (b.filter (fun c => c.1 = .clubs)) (b.filter (fun c => c.1 = su)) →
        (b.filter (fun c => c.1 = su)).card ≤ 1 := fun hd => by
      have hu := card_union_of_disjoint hd
      have hsub_b : b.filter (fun c => c.1 = .clubs) ∪ b.filter (fun c => c.1 = su) ⊆ b :=
        union_subset (filter_subset _ _) (filter_subset _ _)
      have hcard_u := (card_le_card hsub_b).trans_eq hbCard
      have hc0 : (b.filter (fun c => c.1 = .clubs)).card = 4 := by
        change (b.filter (fun c => c.1 = suitEquivFin4.symm 0)).card = 4
        rwa [← suitCounts_apply]
      omega
    cases su
    · have hp : (ex5P2.filter (fun c => c.1 = .clubs)).card = 0 := by rw [ex5P2_def]; decide
      have hb0 : (b.filter (fun c => c.1 = .clubs)).card = 4 := by
        change (b.filter (fun c => c.1 = suitEquivFin4.symm 0)).card = 4
        rwa [← suitCounts_apply]
      omega
    · have hp : (ex5P2.filter (fun c => c.1 = .diamonds)).card = 0 := by rw [ex5P2_def]; decide
      have hbm : (b.filter (fun c => c.1 = .diamonds)).card ≤ 1 := hdisj (by
        rw [disjoint_left]; intro c hc1 hc2
        have := (mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2; cases this)
      omega
    · have hp : (ex5P2.filter (fun c => c.1 = .hearts)).card = 1 := by rw [ex5P2_def]; decide
      have hbm : (b.filter (fun c => c.1 = .hearts)).card ≤ 1 := hdisj (by
        rw [disjoint_left]; intro c hc1 hc2
        have := (mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2; cases this)
      omega
    · have hp : (ex5P2.filter (fun c => c.1 = .spades)).card = 1 := by rw [ex5P2_def]; decide
      have hbm : (b.filter (fun c => c.1 = .spades)).card ≤ 1 := hdisj (by
        rw [disjoint_left]; intro c hc1 hc2
        have := (mem_filter.mp hc1).2.symm.trans (mem_filter.mp hc2).2; cases this)
      omega
  have hlt_cat : (evalHand5 s).category < (evalHand5 fc).category :=
    lt_of_lt_of_le (evalHand5_cat_lt_flush_of_no_flush_no_trips hsf
      fun r => (card_le_card (filter_subset_filter _ (mem_powersetCard.mp hs).1)).trans
        (rankCount_ex5P2_union_le_two hb (by omega) r)) hfc_ge
  rw [hsup]
  exact lt_of_lt_of_le (Prod.Lex.left _ _ hlt_cat) hfc_le

private lemma clubStraightBoard_card_le (k : Fin 8) : (clubStraightBoard k).card ≤ 5 := by
  rw [clubStraightBoard_def]
  exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans
    (Nat.succ_le_succ ((card_insert_le _ _).trans (Nat.succ_le_succ
      ((card_insert_le _ _).trans (Nat.succ_le_succ (card_singleton _).le)))))))

private lemma club_five_straight_eq {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hclubs : suitCounts b 0 = 5) {hi : ℕ} (hsf : straightHigh? (sortedRanks b) = some hi) :
    ∃ k : Fin 8, b = clubStraightBoard k := by
  have hbSub := (mem_powersetCard.mp hb).1
  have hbCard := (mem_powersetCard.mp hb).2
  have hb_clubs : ∀ c ∈ b, c.1 = .clubs := by
    have hfilt : b.filter (fun c => c.1 = .clubs) = b := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      have hc0 : (b.filter (fun c => c.1 = .clubs)).card = 5 := by
        change (b.filter (fun c => c.1 = suitEquivFin4.symm 0)).card = 5
        rwa [← suitCounts_apply]
      omega
    intro c hc; rw [← hfilt] at hc; exact (mem_filter.mp hc).2
  have hlen : (sortedRanks b).length = 5 := sortedRanks_length_eq.trans hbCard
  rcases hsr : sortedRanks b with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | _⟩⟩⟩⟩⟩
  all_goals simp only [hsr, List.length_nil, List.length_cons] at hlen; try omega
  have hlt12 : ∀ r ∈ [r1, r2, r3, r4, r5], r < 12 := fun r hr => by
    rcases mem_sortedRanks_iff.mp (hsr ▸ hr) with ⟨c, hc, rfl⟩
    have hna : c.2 ≠ rankAce := (mem_ex5Rem48_iff c).mp (hbSub hc)
    have := c.2.isLt
    have : (c.2 : ℕ) ≠ 12 := fun h => hna (Fin.ext h)
    omega
  have hr1_lt : r1 < 12 := hlt12 r1 List.mem_cons_self
  rw [hsr] at hsf
  have hsf' : ∀ f : Fin 12, straightHigh? [f.val, r2, r3, r4, r5] =
      if f.val = r2 + 1 ∧ r2 = r3 + 1 ∧ r3 = r4 + 1 ∧ r4 = r5 + 1 then some f.val else none :=
    fun f => by fin_cases f <;> rfl
  have hsf'' := hsf' ⟨r1, hr1_lt⟩
  dsimp only at hsf''
  rw [hsf''] at hsf
  split_ifs at hsf with hstep
  · have hk_lt : r5 < 8 := by omega
    let k : Fin 8 := ⟨r5, hk_lt⟩
    refine ⟨k, eq_of_subset_of_card_le (fun c hc => ?_) ((clubStraightBoard_card_le k).trans_eq
      hbCard.symm)⟩
    have hcs := hb_clubs c hc
    have hcmem : (c.2 : ℕ) ∈ [r1, r2, r3, r4, r5] :=
      hsr ▸ mem_sortedRanks_iff.mpr ⟨c, hc, rfl⟩
    rw [clubStraightBoard_def]
    rcases c with ⟨su, rk⟩
    simp only at hcs hcmem
    subst hcs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
    have hclub : ∀ r : Rank, (cardClub r).2 = r := fun _ => rfl
    rcases hcmem with h | h | h | h | h
    · refine mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem
        (mem_singleton.mpr (Prod.ext rfl (Fin.ext ?_))))))
      rw [hclub]; dsimp [k]; omega
    · simp only [mem_insert, mem_singleton]
      right; right; right; left
      refine Prod.ext rfl (Fin.ext ?_)
      rw [hclub]; dsimp [k]; omega
    · simp only [mem_insert, mem_singleton]
      right; right; left
      refine Prod.ext rfl (Fin.ext ?_)
      rw [hclub]; dsimp [k]; omega
    · simp only [mem_insert, mem_singleton]
      right; left
      refine Prod.ext rfl (Fin.ext ?_)
      rw [hclub]; dsimp [k]; omega
    · simp only [mem_insert, mem_singleton]
      left
      refine Prod.ext rfl (Fin.ext ?_)
      rw [hclub]; dsimp [k]; omega

/-- All 7 non-King-high club straight-flush boards (`6-2` through `Q-8`). -/
def ex5ClubSFTies7 : Finset (Finset Card) :=
  Finset.univ.image (fun k : Fin 7 => clubStraightBoard k.castSucc)

private lemma bestHand7_ex5_club_five_not_sf {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hclubs : suitCounts b 0 = 5) (hnsf : b ∉ ex5ClubSFTies7) :
    bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) := by
  have hbSub := (mem_powersetCard.mp hb).1
  have hbCard := (mem_powersetCard.mp hb).2
  have hb_clubs : ∀ c ∈ b, c.1 = .clubs := by
    have hfilt : b.filter (fun c => c.1 = .clubs) = b := by
      refine eq_of_subset_of_card_le (filter_subset _ _) ?_
      have hc0 : (b.filter (fun c => c.1 = .clubs)).card = 5 := by
        change (b.filter (fun c => c.1 = suitEquivFin4.symm 0)).card = 5
        rwa [← suitCounts_apply]
      omega
    intro c hc; rw [← hfilt] at hc; exact (mem_filter.mp hc).2
  cases hsf : straightHigh? (sortedRanks b) with
  | some hi =>
    obtain ⟨k, rfl⟩ := club_five_straight_eq hb hclubs hsf
    by_cases hk7 : k.val < 7
    · exfalso; apply hnsf
      exact mem_image.mpr ⟨⟨k.val, hk7⟩, mem_univ _, by congr 1⟩
    · have hk_eq : k = 7 := Fin.ext (by omega)
      rw [hk_eq]
      exact bestHand7_clubStraightBoard_seven_lt
  | none =>
    have hev_b : evalHand5 b = ⟨.flush, sortedRanks b⟩ := by
      rw [evalHand5_of_five_sameSuit hbCard hb_clubs, hsf]
    have hp2_eq : bestHand7 (ex5P2 ∪ b) = ⟨.flush, sortedRanks b⟩ := by
      apply le_antisymm
      · refine bestHand7_le fun s hs => ?_
        by_cases hsb : s = b
        · rw [hsb, hev_b]
        · have hnf : isFlush s = false := by
            rw [Bool.eq_false_iff]
            intro hfl
            rw [isFlush_eq_expr, Bool.and_eq_true, decide_eq_true_eq,
              allSameSuit_eq_true_iff] at hfl
            rcases hfl with ⟨hs5, su, hsu⟩
            have hsub : s ⊆ (ex5P2.filter (fun c => c.1 = su)) ∪
                (b.filter (fun c => c.1 = su)) := by
              intro c hc
              rcases mem_union.mp ((mem_powersetCard.mp hs).1 hc) with h | h
              · exact mem_union_left _ (mem_filter.mpr ⟨h, hsu c hc⟩)
              · exact mem_union_right _ (mem_filter.mpr ⟨h, hsu c hc⟩)
            have hle := (card_le_card hsub).trans (card_union_le _ _)
            cases su
            · have hs_sub_b : s ⊆ b := fun c hc => by
                rcases mem_union.mp ((mem_powersetCard.mp hs).1 hc) with h | h
                · have hsc := hsu c hc
                  rw [ex5P2_def] at h
                  rcases mem_insert.mp h with rfl | hm
                  · cases hsc
                  · rw [mem_singleton.mp hm] at hsc; cases hsc
                · exact h
              exact hsb (eq_of_subset_of_card_le hs_sub_b (by omega))
            · have hp : (ex5P2.filter (fun c => c.1 = .diamonds)).card = 0 := by
                rw [ex5P2_def]; decide
              have hbf : (b.filter (fun c => c.1 = .diamonds)).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro c hc hcd; have := hb_clubs c hc; rw [hcd] at this; cases this
              omega
            · have hp : (ex5P2.filter (fun c => c.1 = .hearts)).card = 1 := by
                rw [ex5P2_def]; decide
              have hbf : (b.filter (fun c => c.1 = .hearts)).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro c hc hcd; have := hb_clubs c hc; rw [hcd] at this; cases this
              omega
            · have hp : (ex5P2.filter (fun c => c.1 = .spades)).card = 1 := by
                rw [ex5P2_def]; decide
              have hbf : (b.filter (fun c => c.1 = .spades)).card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro c hc hcd; have := hb_clubs c hc; rw [hcd] at this; cases this
              omega
          have hlt := evalHand5_cat_lt_flush_of_no_flush_no_trips hnf
            fun r => (card_le_card (filter_subset_filter _ (mem_powersetCard.mp hs).1)).trans
              (rankCount_ex5P2_union_le_two hb (by omega) r)
          exact le_of_lt (Prod.Lex.left _ _ hlt)
      · rw [← hev_b]
        exact evalHand5_le_bestHand7 (mem_powersetCard.mpr ⟨subset_union_right, hbCard⟩)
    obtain ⟨c₀, hc₀⟩ := card_pos.mp (by omega : 0 < b.card)
    let fc : Finset Card := insert (cardClub rankAce) (b.erase c₀)
    have hca_nmem : cardClub rankAce ∉ b.erase c₀ := fun h =>
      (mem_ex5Rem48_iff _).mp (hbSub (mem_of_mem_erase h)) rfl
    have hfc_card : fc.card = 5 := by
      rw [card_insert_of_notMem hca_nmem, card_erase_of_mem hc₀, hbCard]
    have hfc_sub : fc ⊆ ex5P1 ∪ b := by
      intro c hc
      rcases mem_insert.mp hc with rfl | hcb
      · exact mem_union_left _ (by rw [ex5P1_def]; simp)
      · exact mem_union_right _ (mem_of_mem_erase hcb)
    have hfc_su : ∀ c ∈ fc, c.1 = .clubs := fun c hc => by
      rcases mem_insert.mp hc with rfl | hcb
      · rfl
      · exact hb_clubs c (mem_of_mem_erase hcb)
    have h12_mem : 12 ∈ sortedRanks fc :=
      mem_sortedRanks_iff.mpr ⟨cardClub rankAce, mem_insert_self _ _, rfl⟩
    have hp_fc := pairwise_sortRanksDesc ((fc.sort cardLe).map (fun c => (c.2 : ℕ)))
    change (sortedRanks fc).Pairwise (· ≥ ·) at hp_fc
    have hlen_fc : (sortedRanks fc).length = 5 := sortedRanks_length_eq.trans hfc_card
    rcases hsr_fc : sortedRanks fc with _ | ⟨f1, tf⟩
    · simp [hsr_fc] at hlen_fc
    · have hf1_eq : f1 = 12 := by
        rw [hsr_fc] at h12_mem hp_fc
        rcases List.mem_cons.mp h12_mem with rfl | htl
        · rfl
        · have hle1 : 12 ≤ f1 := List.rel_of_pairwise_cons hp_fc htl
          rcases mem_sortedRanks_iff.mp (hsr_fc ▸ List.mem_cons_self) with ⟨c, _, hc⟩
          have := c.2.isLt; omega
      have hlt_fc : (⟨.flush, sortedRanks b⟩ : HandRank) < evalHand5 fc := by
        rw [evalHand5_of_five_sameSuit hfc_card hfc_su]
        cases straightHigh? (sortedRanks fc) with
        | some hi => exact Prod.Lex.left _ _ (by dsimp only; decide)
        | none =>
          have hlen_b : (sortedRanks b).length = 5 := sortedRanks_length_eq.trans hbCard
          rcases hsr_b : sortedRanks b with _ | ⟨b1, tb⟩
          · simp [hsr_b] at hlen_b
          · have hb1_lt : b1 < 12 := by
              rcases mem_sortedRanks_iff.mp (hsr_b ▸ List.mem_cons_self) with ⟨c, hc, rfl⟩
              have hna : c.2 ≠ rankAce := (mem_ex5Rem48_iff c).mp (hbSub hc)
              have := c.2.isLt
              have : (c.2 : ℕ) ≠ 12 := fun h => hna (Fin.ext h)
              omega
            rw [hsr_fc, hf1_eq]
            exact Prod.Lex.right HandCategory.flush (List.Lex.rel hb1_lt)
      rw [hp2_eq]
      refine lt_of_lt_of_le hlt_fc ?_
      exact evalHand5_le_bestHand7 (mem_powersetCard.mpr ⟨hfc_sub, hfc_card⟩)

/-- Suit permutation swapping clubs and diamonds (preserving `ex5P1`, `ex5P2`, and `ex5Rem48`). -/
def ex5SwapCD : Equiv.Perm Suit := Equiv.swap .clubs .diamonds

/-- Suit permutation swapping `{clubs, diamonds}` with `{hearts, spades}` (swapping `ex5P1` and
`ex5P2` while preserving `ex5Rem48`). -/
def ex5SwapP1P2 : Equiv.Perm Suit :=
  Equiv.swap .clubs .hearts * Equiv.swap .diamonds .spades

/-- The 14 non-King-high club or diamond straight-flush boards that tie despite `4 ≤ i` or
`4 ≤ j`. -/
def ex5P1SFTies14 : Finset (Finset Card) :=
  ex5ClubSFTies7 ∪ ex5ClubSFTies7.image (fun b => b.map (permuteSuitEmb ex5SwapCD))

/-- The 14 non-King-high heart or spade straight-flush boards that tie despite `4 ≤ k` or
`4 ≤ l`. -/
def ex5P2SFTies14 : Finset (Finset Card) :=
  ex5P1SFTies14.image (fun b => b.map (permuteSuitEmb ex5SwapP1P2))

private lemma powersetCard_ex5Rem48_map_permuteSuit (σ : Equiv.Perm Suit) {b : Finset Card} :
    b.map (permuteSuitEmb σ) ∈ ex5Rem48.powersetCard 5 ↔ b ∈ ex5Rem48.powersetCard 5 := by
  simp only [mem_powersetCard, card_map]
  refine and_congr_left fun _ => ⟨fun h c hc => ?_, fun h c hc => ?_⟩
  · have hc' := (mem_ex5Rem48_iff _).mp (h (mem_map_of_mem _ hc))
    exact (mem_ex5Rem48_iff c).mpr (by simpa using hc')
  · rcases mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
    exact (mem_ex5Rem48_iff _).mpr (by simpa using (mem_ex5Rem48_iff c₀).mp (h hc₀))

private lemma suitCounts_map_permuteSuit (σ : Equiv.Perm Suit) (b : Finset Card) (i : Fin 4) :
    suitCounts (b.map (permuteSuitEmb σ)) i =
      suitCounts b (suitEquivFin4 (σ.symm (suitEquivFin4.symm i))) := by
  simp only [suitCounts_apply]
  refine Finset.card_bij (fun c _ => (σ.symm c.1, c.2)) ?_ ?_ ?_
  · rintro ⟨su, rk⟩ hc
    simp only [mem_filter, mem_map, permuteSuitEmb_apply] at hc ⊢
    rcases hc with ⟨⟨⟨su₀, rk₀⟩, hc₀, hEq⟩, hsu⟩
    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
    exact ⟨by simpa using hc₀, by simp [hsu]⟩
  · rintro ⟨s₁, r₁⟩ _ ⟨s₂, r₂⟩ _ hEq
    rcases Prod.mk.inj hEq with ⟨hs, hr⟩
    exact Prod.ext (σ.symm.injective hs) hr
  · rintro ⟨su₀, rk₀⟩ hc
    simp only [mem_filter] at hc
    refine ⟨(σ su₀, rk₀), mem_filter.mpr ⟨mem_map_of_mem _ hc.1, ?_⟩, Prod.ext (by simp) rfl⟩
    simp [hc.2]

private lemma ex5P1_map_swapCD : ex5P1.map (permuteSuitEmb ex5SwapCD) = ex5P1 := by
  rw [ex5P1_def, Finset.map_insert, Finset.map_singleton]
  have h1 : permuteSuitEmb ex5SwapCD (cardDiamond rankAce) = cardClub rankAce :=
    Prod.ext (by decide) rfl
  have h2 : permuteSuitEmb ex5SwapCD (cardClub rankAce) = cardDiamond rankAce :=
    Prod.ext (by decide) rfl
  rw [h1, h2, Finset.pair_comm]

private lemma ex5P2_map_swapCD : ex5P2.map (permuteSuitEmb ex5SwapCD) = ex5P2 := by
  rw [ex5P2_def, Finset.map_insert, Finset.map_singleton]
  have h1 : permuteSuitEmb ex5SwapCD (cardSpade rankAce) = cardSpade rankAce :=
    Prod.ext (by decide) rfl
  have h2 : permuteSuitEmb ex5SwapCD (cardHeart rankAce) = cardHeart rankAce :=
    Prod.ext (by decide) rfl
  rw [h1, h2]

private lemma ex5P1_map_swapP1P2 : ex5P1.map (permuteSuitEmb ex5SwapP1P2) = ex5P2 := by
  rw [ex5P1_def, ex5P2_def, Finset.map_insert, Finset.map_singleton]
  have h1 : permuteSuitEmb ex5SwapP1P2 (cardDiamond rankAce) = cardSpade rankAce :=
    Prod.ext (by decide) rfl
  have h2 : permuteSuitEmb ex5SwapP1P2 (cardClub rankAce) = cardHeart rankAce :=
    Prod.ext (by decide) rfl
  rw [h1, h2]

private lemma ex5P2_map_swapP1P2 : ex5P2.map (permuteSuitEmb ex5SwapP1P2) = ex5P1 := by
  rw [ex5P2_def, ex5P1_def, Finset.map_insert, Finset.map_singleton]
  have h1 : permuteSuitEmb ex5SwapP1P2 (cardSpade rankAce) = cardDiamond rankAce :=
    Prod.ext (by decide) rfl
  have h2 : permuteSuitEmb ex5SwapP1P2 (cardHeart rankAce) = cardClub rankAce :=
    Prod.ext (by decide) rfl
  rw [h1, h2]

private lemma ex5SwapCD_sq (s : Suit) : ex5SwapCD (ex5SwapCD s) = s := Equiv.swap_apply_self _ _ _
private lemma ex5SwapP1P2_sq (s : Suit) : ex5SwapP1P2 (ex5SwapP1P2 s) = s := by cases s <;> decide

private lemma map_permuteSuit_invol {σ : Equiv.Perm Suit} (hσ : ∀ s, σ (σ s) = s)
    (b : Finset Card) :
    (b.map (permuteSuitEmb σ)).map (permuteSuitEmb σ) = b := by
  ext ⟨su, rk⟩
  simp only [mem_map, permuteSuitEmb_apply]
  exact ⟨fun ⟨_, ⟨c, hc, rfl⟩, hEq2⟩ => by
    rcases Prod.mk.inj hEq2 with ⟨h1, rfl⟩
    simpa [← h1, hσ] using hc,
    fun h => ⟨(σ su, rk), ⟨(su, rk), h, rfl⟩, Prod.ext (hσ su) rfl⟩⟩

private lemma bestHand7_map_swapCD (b : Finset Card) :
    bestHand7 (ex5P1 ∪ b.map (permuteSuitEmb ex5SwapCD)) = bestHand7 (ex5P1 ∪ b) ∧
      bestHand7 (ex5P2 ∪ b.map (permuteSuitEmb ex5SwapCD)) = bestHand7 (ex5P2 ∪ b) := by
  have h1 : (ex5P1 ∪ b).map (permuteSuitEmb ex5SwapCD) =
      ex5P1 ∪ b.map (permuteSuitEmb ex5SwapCD) := by
    rw [Finset.map_union, ex5P1_map_swapCD]
  have h2 : (ex5P2 ∪ b).map (permuteSuitEmb ex5SwapCD) =
      ex5P2 ∪ b.map (permuteSuitEmb ex5SwapCD) := by
    rw [Finset.map_union, ex5P2_map_swapCD]
  exact ⟨h1 ▸ bestHand7_map_permuteSuit ex5SwapCD (ex5P1 ∪ b),
    h2 ▸ bestHand7_map_permuteSuit ex5SwapCD (ex5P2 ∪ b)⟩

private lemma bestHand7_map_swapP1P2 (b : Finset Card) :
    bestHand7 (ex5P1 ∪ b.map (permuteSuitEmb ex5SwapP1P2)) = bestHand7 (ex5P2 ∪ b) ∧
      bestHand7 (ex5P2 ∪ b.map (permuteSuitEmb ex5SwapP1P2)) = bestHand7 (ex5P1 ∪ b) := by
  have h1 : (ex5P2 ∪ b).map (permuteSuitEmb ex5SwapP1P2) =
      ex5P1 ∪ b.map (permuteSuitEmb ex5SwapP1P2) := by
    rw [Finset.map_union, ex5P2_map_swapP1P2]
  have h2 : (ex5P1 ∪ b).map (permuteSuitEmb ex5SwapP1P2) =
      ex5P2 ∪ b.map (permuteSuitEmb ex5SwapP1P2) := by
    rw [Finset.map_union, ex5P1_map_swapP1P2]
  exact ⟨h1 ▸ bestHand7_map_permuteSuit ex5SwapP1P2 (ex5P2 ∪ b),
    h2 ▸ bestHand7_map_permuteSuit ex5SwapP1P2 (ex5P1 ∪ b)⟩

private lemma clubSFTies7_suit0 {b : Finset Card} (hb : b ∈ ex5ClubSFTies7) :
    suitCounts b 0 = 5 ∧ b ∈ ex5Rem48.powersetCard 5 ∧
      bestHand7 (ex5P1 ∪ b) = bestHand7 (ex5P2 ∪ b) := by
  rcases mem_image.mp hb with ⟨k, _, rfl⟩
  exact ⟨suitCounts_clubStraightBoard_zero k.castSucc,
    mem_powersetCard_clubStraightBoard k.castSucc, bestHand7_clubStraightBoard_tie_of_lt_seven k⟩

private lemma mem_p1SFTies14_swapCD {b : Finset Card} :
    b.map (permuteSuitEmb ex5SwapCD) ∈ ex5P1SFTies14 ↔ b ∈ ex5P1SFTies14 := by
  have hmem : ∀ b₀ : Finset Card,
      b₀ ∈ ex5P1SFTies14 → b₀.map (permuteSuitEmb ex5SwapCD) ∈ ex5P1SFTies14 := by
    intro b₀ hb₀
    rcases mem_union.mp hb₀ with hc | hd
    · exact mem_union_right _ (mem_image.mpr ⟨b₀, hc, rfl⟩)
    · rcases mem_image.mp hd with ⟨b₁, hb₁, rfl⟩
      rw [map_permuteSuit_invol ex5SwapCD_sq]
      exact mem_union_left _ hb₁
  exact ⟨fun h => by simpa [map_permuteSuit_invol ex5SwapCD_sq] using hmem _ h, hmem b⟩

private lemma mem_p1SFTies14_tie_and_mem {b : Finset Card} (hb : b ∈ ex5P1SFTies14) :
    b ∈ ex5Rem48.powersetCard 5 ∧ (4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1) ∧
      bestHand7 (ex5P1 ∪ b) = bestHand7 (ex5P2 ∪ b) := by
  rcases mem_union.mp hb with hc | hd
  · rcases clubSFTies7_suit0 hc with ⟨hs0, hmem, htie⟩
    exact ⟨hmem, Or.inl (by omega), htie⟩
  · rcases mem_image.mp hd with ⟨b₀, hb₀, rfl⟩
    rcases clubSFTies7_suit0 hb₀ with ⟨hs0, hmem, htie⟩
    refine ⟨(powersetCard_ex5Rem48_map_permuteSuit ex5SwapCD).mpr hmem, Or.inr ?_, ?_⟩
    · have hsc : suitCounts (b₀.map (permuteSuitEmb ex5SwapCD)) 1 = suitCounts b₀ 0 :=
        suitCounts_map_permuteSuit ex5SwapCD b₀ 1
      omega
    · rw [(bestHand7_map_swapCD b₀).1, (bestHand7_map_swapCD b₀).2, htie]

/-- Exact sizes and containment of `ex5P1SFTies14` and `ex5P2SFTies14`: each contains `14`
boards inside `ex5Rem48.powersetCard 5`. -/
theorem ex5_sfTies14_properties :
    ex5P1SFTies14.card = 14 ∧ ex5P2SFTies14.card = 14 ∧
      (∀ b ∈ ex5P1SFTies14,
        b ∈ ex5Rem48.powersetCard 5 ∧ (4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1)) ∧
      (∀ b ∈ ex5P2SFTies14,
        b ∈ ex5Rem48.powersetCard 5 ∧ (4 ≤ suitCounts b 2 ∨ 4 ≤ suitCounts b 3)) := by
  have h7 : ex5ClubSFTies7.card = 7 := by
    rw [ex5ClubSFTies7, card_image_of_injective _ (fun k₁ k₂ heq => by
      have hev := congrArg evalHand5 heq
      rw [evalHand5_clubStraightBoard, evalHand5_clubStraightBoard] at hev
      have hk := (List.cons.inj (HandRank.mk.inj hev).2).1
      simp only [Fin.val_castSucc] at hk
      exact Fin.ext (by omega)), card_fin]
  have h14_1 : ex5P1SFTies14.card = 14 := by
    have hdisj : Disjoint ex5ClubSFTies7
        (ex5ClubSFTies7.image (fun b => b.map (permuteSuitEmb ex5SwapCD))) := by
      rw [disjoint_left]
      intro b hb1 hb2
      have hs0 := (clubSFTies7_suit0 hb1).1
      rcases mem_image.mp hb2 with ⟨b₀, hb₀, rfl⟩
      have hb0_s0 := (clubSFTies7_suit0 hb₀).1
      have hsc : suitCounts (b₀.map (permuteSuitEmb ex5SwapCD)) 1 = suitCounts b₀ 0 :=
        suitCounts_map_permuteSuit ex5SwapCD b₀ 1
      have hsub : b₀.map (permuteSuitEmb ex5SwapCD) ∈ ex5Rem48.powersetCard 5 :=
        (powersetCard_ex5Rem48_map_permuteSuit ex5SwapCD).mpr (clubSFTies7_suit0 hb₀).2.1
      have hlt : suitCounts (b₀.map (permuteSuitEmb ex5SwapCD)) 0 +
          suitCounts (b₀.map (permuteSuitEmb ex5SwapCD)) 1 ≤ 5 := by
        rw [← (mem_powersetCard.mp hsub).2, suitCounts_apply, suitCounts_apply]
        change ((b₀.map (permuteSuitEmb ex5SwapCD)).filter (fun c => c.1 = .clubs)).card +
            ((b₀.map (permuteSuitEmb ex5SwapCD)).filter (fun c => c.1 = .diamonds)).card ≤ _
        have hd : Disjoint
            ((b₀.map (permuteSuitEmb ex5SwapCD)).filter (fun c => c.1 = .clubs))
            ((b₀.map (permuteSuitEmb ex5SwapCD)).filter (fun c => c.1 = .diamonds)) := by
          rw [disjoint_left]; intro c h1 h2
          have := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2; cases this
        rw [← card_union_of_disjoint hd]
        exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
      omega
    rw [ex5P1SFTies14, card_union_of_disjoint hdisj, h7,
      card_image_of_injective _ (fun b₁ b₂ heq => by
        have := congrArg (fun b => b.map (permuteSuitEmb ex5SwapCD)) heq
        simpa [map_permuteSuit_invol ex5SwapCD_sq] using this), h7]
  have h14_2 : ex5P2SFTies14.card = 14 := by
    rw [ex5P2SFTies14, card_image_of_injective _ (fun b₁ b₂ heq => by
      have := congrArg (fun b => b.map (permuteSuitEmb ex5SwapP1P2)) heq
      simpa [map_permuteSuit_invol ex5SwapP1P2_sq] using this), h14_1]
  refine ⟨h14_1, h14_2, fun b hb => ?_, fun b hb => ?_⟩
  · have h := mem_p1SFTies14_tie_and_mem hb; exact ⟨h.1, h.2.1⟩
  · rcases mem_image.mp hb with ⟨b₀, hb₀, rfl⟩
    have h := mem_p1SFTies14_tie_and_mem hb₀
    refine ⟨(powersetCard_ex5Rem48_map_permuteSuit ex5SwapP1P2).mpr h.1, ?_⟩
    have hs2 : suitCounts (b₀.map (permuteSuitEmb ex5SwapP1P2)) 2 = suitCounts b₀ 0 :=
      suitCounts_map_permuteSuit ex5SwapP1P2 b₀ 2
    have hs3 : suitCounts (b₀.map (permuteSuitEmb ex5SwapP1P2)) 3 = suitCounts b₀ 1 :=
      suitCounts_map_permuteSuit ex5SwapP1P2 b₀ 3
    omega

private lemma p1_wins_of_clubs_or_diamonds {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5)
    (hw : 4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1) (hnt : b ∉ ex5P1SFTies14) :
    bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) := by
  have hbCard := (mem_powersetCard.mp hb).2
  have hle5 : ∀ i : Fin 4, suitCounts b i ≤ 5 := fun i => by
    rw [suitCounts_apply, ← hbCard]; exact card_le_card (filter_subset _ _)
  rcases hw with hc | hd
  · have hnsf : b ∉ ex5ClubSFTies7 := fun h => hnt (mem_union_left _ h)
    by_cases h4 : suitCounts b 0 = 4
    · exact bestHand7_ex5_club_four hb h4
    · have h5 := hle5 0
      exact bestHand7_ex5_club_five_not_sf hb (by omega) hnsf
  · let b' := b.map (permuteSuitEmb ex5SwapCD)
    have hb' : b' ∈ ex5Rem48.powersetCard 5 :=
      (powersetCard_ex5Rem48_map_permuteSuit ex5SwapCD).mpr hb
    have hc' : 4 ≤ suitCounts b' 0 := by
      have : suitCounts b' 0 = suitCounts b 1 := suitCounts_map_permuteSuit ex5SwapCD b 0
      omega
    have hnt' : b' ∉ ex5P1SFTies14 := fun h => hnt (mem_p1SFTies14_swapCD.mp h)
    have hnsf' : b' ∉ ex5ClubSFTies7 := fun h => hnt' (mem_union_left _ h)
    have hwin' : bestHand7 (ex5P2 ∪ b') < bestHand7 (ex5P1 ∪ b') := by
      by_cases h4 : suitCounts b' 0 = 4
      · exact bestHand7_ex5_club_four hb' h4
      · have h5 : suitCounts b' 0 ≤ 5 := by
          rw [suitCounts_apply, ← (mem_powersetCard.mp hb').2]
          exact card_le_card (filter_subset _ _)
        exact bestHand7_ex5_club_five_not_sf hb' (by omega) hnsf'
    rwa [(bestHand7_map_swapCD b).1, (bestHand7_map_swapCD b).2] at hwin'

/-- Complete `bestHand7` classification of all `1,712,304` 5-card boards
`b ∈ ex5Rem48.powersetCard 5`: Player 1 strictly wins iff
`4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1` and `b ∉ ex5P1SFTies14`, Player 2 strictly wins iff
`4 ≤ suitCounts b 2 ∨ 4 ≤ suitCounts b 3` and `b ∉ ex5P2SFTies14`, and all other boards (including
the 28 non-King straight-flush boards) tie. -/
theorem ex5_actual_outcome_iff {b : Finset Card} (hb : b ∈ ex5Rem48.powersetCard 5) :
    (bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) ↔
        (4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1) ∧ b ∉ ex5P1SFTies14) ∧
      (bestHand7 (ex5P1 ∪ b) < bestHand7 (ex5P2 ∪ b) ↔
        (4 ≤ suitCounts b 2 ∨ 4 ≤ suitCounts b 3) ∧ b ∉ ex5P2SFTies14) := by
  have hswap_ties : b.map (permuteSuitEmb ex5SwapP1P2) ∈ ex5P1SFTies14 ↔ b ∈ ex5P2SFTies14 := by
    constructor
    · intro h
      exact mem_image.mpr ⟨_, h, map_permuteSuit_invol ex5SwapP1P2_sq b⟩
    · intro h
      rcases mem_image.mp h with ⟨b₀, hb₀, rfl⟩
      simpa [map_permuteSuit_invol ex5SwapP1P2_sq] using hb₀
  have h1 : bestHand7 (ex5P2 ∪ b) < bestHand7 (ex5P1 ∪ b) ↔
      (4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1) ∧ b ∉ ex5P1SFTies14 := by
    constructor
    · intro hlt
      by_cases hw : 4 ≤ suitCounts b 0 ∨ 4 ≤ suitCounts b 1
      · refine ⟨hw, fun hmem => ?_⟩
        exact absurd (mem_p1SFTies14_tie_and_mem hmem).2.2 (ne_of_gt hlt)
      · exfalso
        by_cases hw2 : 4 ≤ suitCounts b 2 ∨ 4 ≤ suitCounts b 3
        · let b' := b.map (permuteSuitEmb ex5SwapP1P2)
          have hb' : b' ∈ ex5Rem48.powersetCard 5 :=
            (powersetCard_ex5Rem48_map_permuteSuit ex5SwapP1P2).mpr hb
          have h01' : 4 ≤ suitCounts b' 0 ∨ 4 ≤ suitCounts b' 1 := by
            have hs0 : suitCounts b' 0 = suitCounts b 2 :=
              suitCounts_map_permuteSuit ex5SwapP1P2 b 0
            have hs1 : suitCounts b' 1 = suitCounts b 3 :=
              suitCounts_map_permuteSuit ex5SwapP1P2 b 1
            omega
          by_cases ht' : b' ∈ ex5P1SFTies14
          · have htie := (mem_p1SFTies14_tie_and_mem ht').2.2
            rw [(bestHand7_map_swapP1P2 b).1, (bestHand7_map_swapP1P2 b).2] at htie
            exact absurd htie.symm (ne_of_gt hlt)
          · have hwin' := p1_wins_of_clubs_or_diamonds hb' h01' ht'
            rw [(bestHand7_map_swapP1P2 b).1, (bestHand7_map_swapP1P2 b).2] at hwin'
            exact absurd hwin' (asymm hlt)
        · have hle3 : ∀ i : Fin 4, suitCounts b i ≤ 3 := fun i => by
            fin_cases i <;> dsimp <;> omega
          exact absurd (bestHand7_eq_of_suitCounts_le_three hb hle3) (ne_of_gt hlt)
    · rintro ⟨hw, hnt⟩
      exact p1_wins_of_clubs_or_diamonds hb hw hnt
  have h2 : bestHand7 (ex5P1 ∪ b) < bestHand7 (ex5P2 ∪ b) ↔
      (4 ≤ suitCounts b 2 ∨ 4 ≤ suitCounts b 3) ∧ b ∉ ex5P2SFTies14 := by
    let b' := b.map (permuteSuitEmb ex5SwapP1P2)
    have hb' : b' ∈ ex5Rem48.powersetCard 5 :=
      (powersetCard_ex5Rem48_map_permuteSuit ex5SwapP1P2).mpr hb
    have hwin' : bestHand7 (ex5P2 ∪ b') < bestHand7 (ex5P1 ∪ b') ↔
        (4 ≤ suitCounts b' 0 ∨ 4 ≤ suitCounts b' 1) ∧ b' ∉ ex5P1SFTies14 := by
      constructor
      · intro hlt
        by_cases hw : 4 ≤ suitCounts b' 0 ∨ 4 ≤ suitCounts b' 1
        · exact ⟨hw, fun hmem => absurd (mem_p1SFTies14_tie_and_mem hmem).2.2 (ne_of_gt hlt)⟩
        · exfalso
          by_cases hw2 : 4 ≤ suitCounts b' 2 ∨ 4 ≤ suitCounts b' 3
          · have hwin_b := p1_wins_of_clubs_or_diamonds hb (by
              have hs0 : suitCounts b' 2 = suitCounts b 0 :=
                suitCounts_map_permuteSuit ex5SwapP1P2 b 2
              have hs1 : suitCounts b' 3 = suitCounts b 1 :=
                suitCounts_map_permuteSuit ex5SwapP1P2 b 3
              omega) (fun hm => by
                have hs2 := (bestHand7_map_swapP1P2 b).1
                have hs3 := (bestHand7_map_swapP1P2 b).2
                have htie := (mem_p1SFTies14_tie_and_mem hm).2.2
                exact absurd ((hs3.trans htie).trans hs2.symm) (ne_of_lt hlt))
            rw [← (bestHand7_map_swapP1P2 b).1, ← (bestHand7_map_swapP1P2 b).2] at hwin_b
            exact absurd hwin_b (asymm hlt)
          · have hle3 : ∀ i : Fin 4, suitCounts b' i ≤ 3 := fun i => by
              fin_cases i <;> dsimp <;> omega
            exact absurd (bestHand7_eq_of_suitCounts_le_three hb' hle3) (ne_of_gt hlt)
      · rintro ⟨hw, hnt⟩
        exact p1_wins_of_clubs_or_diamonds hb' hw hnt
    rw [(bestHand7_map_swapP1P2 b).1, (bestHand7_map_swapP1P2 b).2] at hwin'
    have hs0 : suitCounts b' 0 = suitCounts b 2 := suitCounts_map_permuteSuit ex5SwapP1P2 b 0
    have hs1 : suitCounts b' 1 = suitCounts b 3 := suitCounts_map_permuteSuit ex5SwapP1P2 b 1
    rw [hs0, hs1, hswap_ties] at hwin'
    exact hwin'
  exact ⟨h1, h2⟩

end Papers.arxiv_2409_03607
