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

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Sort
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Standard 52-Card Deck, Poker Hand Evaluators, and Suit-Permutation Symmetries

This module formalizes the combinatorial foundations of a standard 52-card playing-card deck,
exact 5-card and 7-card Texas hold'em hand rankings, full-pay Deuces Wild 5-card hand rankings,
and suit-permutation symmetries.

## Main declarations

- `Suit`, `Rank`, `Card`, `standardDeck`: standard four-suit, thirteen-rank 52-card deck.
- `HandCategory`, `HandRank`, `evalHand5`, `bestHand7`: exact 5-card poker classification with
  lexicographic tie-breaking kickers and best-5-of-7 Texas hold'em hand selection.
- `permuteSuit`, `permuteSuitEquiv`, `HandEquiv`, `evalHand5_map_permuteSuit`,
  `bestHand7_map_permuteSuit`: suit-permutation symmetry on cards, 5-card hands, and 7-card hands,
  together with the equivalence relation on initial hands under suit permutations.
- `WildHandCategory`, `deucesWildPayout`, `evalDeucesWild5`, `evalDeucesWild5_map_permuteSuit`,
  `DeucesWildHandEquiv`: exact Deuces Wild 5-card evaluator, maximum-bet pay table
  `(800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0)`, and non-deuce suit-permutation equivalence.

## Source correspondence

- Standard 52-card deck, 5-card board / 7-card hand evaluation in Texas hold'em:
  `arXiv:2409.03607`, Section 2 (Texas hold'em, run $n$ times).
- Suit-permutation equivalence classes of 5-card initial hands:
  `arXiv:2409.03607`, Section 3 ($n$-play video poker) and Section 3.1 (Jacks or Better).
- Deuces Wild hand categories, pay table, and non-deuce suit-permutation equivalence:
  `arXiv:2409.03607`, Section 3.2 (Deuces Wild).

## Axioms and verification

All theorems and lemmas in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `sorry`, extra axioms, or `native_decide`.

Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2409_03607

/-! ### Standard 52-Card Deck -/

/-- The four suits of a standard playing-card deck, ordered alphabetically as in the paper. -/
inductive Suit where
  | clubs
  | diamonds
  | hearts
  | spades
  deriving DecidableEq, Ord

/-- Equivalence between `Suit` and `Fin 4`. -/
def suitEquivFin4 : Suit ≃ Fin 4 where
  toFun
    | .clubs => 0
    | .diamonds => 1
    | .hearts => 2
    | .spades => 3
  invFun
    | ⟨0, _⟩ => .clubs
    | ⟨1, _⟩ => .diamonds
    | ⟨2, _⟩ => .hearts
    | ⟨3, _⟩ => .spades
  left_inv s := by cases s <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

/-- Computable linear order on `Suit` induced by `suitEquivFin4`. -/
instance instLinearOrderSuit : LinearOrder Suit :=
  LinearOrder.lift' suitEquivFin4 suitEquivFin4.injective

/-- Finite type instance for `Suit` with cardinality `4`. -/
instance instFintypeSuit : Fintype Suit := Fintype.ofEquiv (Fin 4) suitEquivFin4.symm

/-- There are `4` suits in a standard deck. -/
theorem card_suit : Fintype.card Suit = 4 := by
  rw [Fintype.card_congr suitEquivFin4, Fintype.card_fin]

/-- Card denominations from Two (`0`) up to Ace (`12`). -/
abbrev Rank := Fin 13

/-- Rank of a Two (`0`). -/
abbrev rankTwo : Rank := 0

/-- Rank of a Three (`1`). -/
abbrev rankThree : Rank := 1

/-- Rank of a Four (`2`). -/
abbrev rankFour : Rank := 2

/-- Rank of a Five (`3`). -/
abbrev rankFive : Rank := 3

/-- Rank of a Six (`4`). -/
abbrev rankSix : Rank := 4

/-- Rank of a Seven (`5`). -/
abbrev rankSeven : Rank := 5

/-- Rank of an Eight (`6`). -/
abbrev rankEight : Rank := 6

/-- Rank of a Nine (`7`). -/
abbrev rankNine : Rank := 7

/-- Rank of a Ten (`8`). -/
abbrev rankTen : Rank := 8

/-- Rank of a Jack (`9`). -/
abbrev rankJack : Rank := 9

/-- Rank of a Queen (`10`). -/
abbrev rankQueen : Rank := 10

/-- Rank of a King (`11`). -/
abbrev rankKing : Rank := 11

/-- Rank of an Ace (`12`). -/
abbrev rankAce : Rank := 12

/-- There are `13` ranks in a standard deck. -/
theorem card_rank : Fintype.card Rank = 13 := Fintype.card_fin 13

/-- A playing card identified by its `(Suit, Rank)` pair. -/
abbrev Card := Suit × Rank

/-- Construct a club of the given rank. -/
abbrev cardClub (r : Rank) : Card := (.clubs, r)

/-- Construct a diamond of the given rank. -/
abbrev cardDiamond (r : Rank) : Card := (.diamonds, r)

/-- Construct a heart of the given rank. -/
abbrev cardHeart (r : Rank) : Card := (.hearts, r)

/-- Construct a spade of the given rank. -/
abbrev cardSpade (r : Rank) : Card := (.spades, r)

/-- Canonical numeric index `0..51` of a playing card, used for canonical `Finset.sort`. -/
def cardIndex (c : Card) : ℕ :=
  (suitEquivFin4 c.1).val * 13 + c.2.val

/-- `cardIndex` is injective on `Card`. -/
theorem cardIndex_injective : Function.Injective cardIndex := by
  rintro ⟨s₁, r₁⟩ ⟨s₂, r₂⟩ h
  simp only [cardIndex] at h
  have hr : r₁.val = r₂.val := by omega
  have hs : (suitEquivFin4 s₁).val = (suitEquivFin4 s₂).val := by omega
  exact Prod.ext (suitEquivFin4.injective (Fin.ext hs)) (Fin.ext hr)

/-- Total, antisymmetric, transitive comparison on `Card` via `cardIndex`. -/
def cardLe (a b : Card) : Prop :=
  cardIndex a ≤ cardIndex b

instance instDecidableRelCardLe : DecidableRel cardLe :=
  fun a b => Nat.decLe (cardIndex a) (cardIndex b)

instance instIsTransCardLe : IsTrans Card cardLe where
  trans _ _ _ := Nat.le_trans

instance instStdAntisymmCardLe : Std.Antisymm cardLe where
  antisymm _ _ h₁ h₂ := cardIndex_injective (Nat.le_antisymm h₁ h₂)

instance instStdTotalCardLe : Std.Total cardLe where
  total a b := Nat.le_total (cardIndex a) (cardIndex b)

/-- There are `52` distinct cards in a standard deck. -/
theorem card_card : Fintype.card Card = 52 := by
  rw [Fintype.card_prod, card_suit, card_rank]

/-- The standard 52-card deck as a `Finset Card`. -/
def standardDeck : Finset Card := Finset.univ

/-- The standard deck contains `52` cards. -/
theorem standardDeck_card : standardDeck.card = 52 := by
  rw [standardDeck, Finset.card_univ, card_card]

/-- There are `2,598,960 = Nat.choose 52 5` distinct 5-card hands in the standard deck. -/
theorem card_five_card_hands : (standardDeck.powersetCard 5).card = 2598960 := by
  rw [Finset.card_powersetCard, standardDeck_card]
  decide

/-! ### Standard 5-Card and 7-Card Poker Hand Evaluation -/

/-- The nine standard 5-card poker hand categories in strictly increasing strength. -/
inductive HandCategory where
  | highCard
  | onePair
  | twoPair
  | threeOfAKind
  | straight
  | flush
  | fullHouse
  | fourOfAKind
  | straightFlush
  deriving DecidableEq, Ord

/-- Canonical embedding of `HandCategory` into `Fin 9`. -/
def HandCategory.toFin9 : HandCategory → Fin 9
  | .highCard => 0
  | .onePair => 1
  | .twoPair => 2
  | .threeOfAKind => 3
  | .straight => 4
  | .flush => 5
  | .fullHouse => 6
  | .fourOfAKind => 7
  | .straightFlush => 8

/-- `HandCategory.toFin9` is injective. -/
theorem HandCategory.toFin9_injective : Function.Injective HandCategory.toFin9 := by
  intro a b h
  cases a <;> cases b <;> simp [HandCategory.toFin9] at h <;> rfl

/-- Computable linear order on `HandCategory`. -/
instance instLinearOrderHandCategory : LinearOrder HandCategory :=
  LinearOrder.lift' HandCategory.toFin9 HandCategory.toFin9_injective

/-- Bottom element (`highCard`) for `HandCategory`. -/
instance instOrderBotHandCategory : OrderBot HandCategory where
  bot := .highCard
  bot_le c := by cases c <;> decide

/-- Complete 5-card poker hand value consisting of a category and descending tie-breaking
kickers. -/
structure HandRank where
  /-- Primary hand category. -/
  category : HandCategory
  /-- Canonical tie-breaking rank tuple in descending order of significance. -/
  kickers : List ℕ
  deriving DecidableEq, Ord

/-- Canonical embedding of `HandRank` into `HandCategory ×ₗ List ℕ`. -/
def HandRank.toLexPair (r : HandRank) : HandCategory ×ₗ List ℕ :=
  toLex (r.category, r.kickers)

/-- `HandRank.toLexPair` is injective. -/
theorem HandRank.toLexPair_injective : Function.Injective HandRank.toLexPair := by
  rintro ⟨c₁, k₁⟩ ⟨c₂, k₂⟩ h
  have h' : (c₁, k₁) = (c₂, k₂) := Equiv.injective toLex h
  cases h'
  rfl

/-- Computable lexicographic linear order on `HandRank`. -/
instance instLinearOrderHandRank : LinearOrder HandRank :=
  LinearOrder.lift' HandRank.toLexPair HandRank.toLexPair_injective

/-- Bottom element `⟨.highCard, []⟩` for `HandRank`. -/
instance instOrderBotHandRank : OrderBot HandRank where
  bot := ⟨.highCard, []⟩
  bot_le r := by
    change toLex (HandCategory.highCard, ([] : List ℕ)) ≤ toLex (r.category, r.kickers)
    rcases r with ⟨cat, ks⟩
    by_cases hc : HandCategory.highCard = cat
    · subst hc
      cases ks with
      | nil => exact le_rfl
      | cons k ks' => exact Prod.Lex.right _ (le_of_lt List.Lex.nil)
    · exact Prod.Lex.left _ _ (lt_of_le_of_ne bot_le hc)

/-- Insert a natural number into a descending-sorted list. -/
def insertDesc (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

/-- Computable descending insertion sort on lists of natural numbers. -/
def sortRanksDesc : List ℕ → List ℕ
  | [] => []
  | x :: xs => insertDesc x (sortRanksDesc xs)

/-- `insertDesc x l` is a permutation of `x :: l`. -/
theorem perm_insertDesc (x : ℕ) : ∀ l : List ℕ, (insertDesc x l).Perm (x :: l)
  | [] => List.Perm.refl _
  | y :: ys => by
    unfold insertDesc
    split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insertDesc x ys).cons y).trans (List.Perm.swap x y ys)

/-- `sortRanksDesc l` is a permutation of `l`. -/
theorem perm_sortRanksDesc : ∀ l : List ℕ, (sortRanksDesc l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (perm_insertDesc x (sortRanksDesc xs)).trans ((perm_sortRanksDesc xs).cons x)

/-- `insertDesc x l` preserves `List.Pairwise (· ≥ ·)`. -/
theorem pairwise_insertDesc (x : ℕ) :
    ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) → (insertDesc x l).Pairwise (· ≥ ·)
  | [], _ => List.pairwise_singleton _ x
  | y :: ys, hp => by
    unfold insertDesc
    split_ifs with hxy
    · refine List.Pairwise.cons (fun z hz => ?_) hp
      rcases List.mem_cons.mp hz with rfl | hzMem
      · exact hxy
      · exact le_trans (List.rel_of_pairwise_cons hp hzMem) hxy
    · refine List.Pairwise.cons (fun z hz => ?_) (pairwise_insertDesc x hp.of_cons)
      rcases List.mem_cons.mp ((perm_insertDesc x ys).mem_iff.mp hz) with hzx | hzMem
      · subst hzx
        omega
      · exact List.rel_of_pairwise_cons hp hzMem

/-- `sortRanksDesc l` is sorted in descending order (`List.Pairwise (· ≥ ·)`). -/
theorem pairwise_sortRanksDesc : ∀ l : List ℕ, (sortRanksDesc l).Pairwise (· ≥ ·)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertDesc x (pairwise_sortRanksDesc xs)

/-- Permutation-invariance of `sortRanksDesc`. -/
theorem sortRanksDesc_eq_of_perm {l₁ l₂ : List ℕ} (hperm : l₁.Perm l₂) :
    sortRanksDesc l₁ = sortRanksDesc l₂ := by
  have hpermSort : (sortRanksDesc l₁).Perm (sortRanksDesc l₂) :=
    (perm_sortRanksDesc l₁).trans (hperm.trans (perm_sortRanksDesc l₂).symm)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ hab hba => le_antisymm hba hab)
    (pairwise_sortRanksDesc l₁) (pairwise_sortRanksDesc l₂) hpermSort

/-- Extract the descending list of numeric ranks `0..12` from a `Finset Card`. -/
def sortedRanks (h : Finset Card) : List ℕ :=
  sortRanksDesc ((h.sort cardLe).map (fun c => (c.2 : ℕ)))

/-- Compute `sortedRanks` from a list `l` satisfying `h.val = ↑l`. -/
theorem sortedRanks_eq_of_val_eq {h : Finset Card} {l : List Card} (hl : h.val = ↑l) :
    sortedRanks h = sortRanksDesc (l.map (fun c => (c.2 : ℕ))) := by
  apply sortRanksDesc_eq_of_perm
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe, Finset.sort_eq, hl]

/-- Check whether all cards in a list share a common suit. -/
def listAllSameSuit (l : List Card) : Bool :=
  [Suit.clubs, .diamonds, .hearts, .spades].any
    (fun s => l.all (fun c => decide (c.1 = s)))

/-- Check whether all cards in `h` share a common suit (vacuously `true` when `h` is empty). -/
def allSameSuit (h : Finset Card) : Bool :=
  listAllSameSuit (h.sort cardLe)

/-- Specification of `allSameSuit`: `allSameSuit h = true` iff all cards in `h` have one suit. -/
theorem allSameSuit_eq_true_iff (h : Finset Card) :
    allSameSuit h = true ↔ ∃ s : Suit, ∀ c ∈ h, c.1 = s := by
  simp only [allSameSuit, listAllSameSuit, List.any_eq_true, List.all_eq_true,
    decide_eq_true_eq, Finset.mem_sort]
  constructor
  · rintro ⟨s, _, hs⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_, hs⟩
    cases s <;> simp

/-- Compute `allSameSuit` from a list `l` satisfying `h.val = ↑l`. -/
theorem allSameSuit_eq_of_val_eq {h : Finset Card} {l : List Card} (hl : h.val = ↑l) :
    allSameSuit h = listAllSameSuit l := by
  rw [Bool.eq_iff_iff, allSameSuit_eq_true_iff]
  simp only [listAllSameSuit, List.any_eq_true, List.all_eq_true, decide_eq_true_eq]
  have hmem : ∀ c : Card, c ∈ h ↔ c ∈ l := by
    intro c
    change c ∈ h.val ↔ c ∈ l
    rw [hl, Multiset.mem_coe]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_, fun c hc => hs c ((hmem c).mpr hc)⟩
    cases s <;> simp
  · rintro ⟨s, _, hs⟩
    exact ⟨s, fun c hc => hs c ((hmem c).mp hc)⟩

/-- Check whether `h` is a 5-card hand whose cards all have the same suit. -/
def isFlush (h : Finset Card) : Bool :=
  decide (h.card = 5) && allSameSuit h

/-- Group consecutive equal elements of a sorted rank list into `(count, rank)` pairs. -/
def groupRuns : List ℕ → List (ℕ × ℕ)
  | [] => []
  | r :: rs =>
    match groupRuns rs with
    | (k, r') :: rest => if r = r' then (k + 1, r) :: rest else (1, r) :: (k, r') :: rest
    | [] => [(1, r)]

/-- Insert a `(count, rank)` pair into a descending-sorted group list. -/
def insertGroupDesc (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertGroupDesc x ys

/-- Sort `(count, rank)` groups in descending lexicographic order. -/
def sortGroups : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | x :: xs => insertGroupDesc x (sortGroups xs)

/-- Return the straight high-card rank for a strictly descending 5-element rank list,
recognizing the Ace-low wheel `[12, 3, 2, 1, 0]` as Five-high (`some 3`). -/
def straightHigh? : List ℕ → Option ℕ
  | [12, 3, 2, 1, 0] => some 3
  | [r1, r2, r3, r4, r5] =>
    if r1 = r2 + 1 ∧ r2 = r3 + 1 ∧ r3 = r4 + 1 ∧ r4 = r5 + 1 then some r1 else none
  | _ => none

/-- Evaluate a `HandRank` from a descending rank list and flush indicator. -/
def evalFromRanksAndFlush (ranks : List ℕ) (flush : Bool) : HandRank :=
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
      | false, none => ⟨.highCard, ranks⟩

/-- Evaluate the exact poker `HandRank` of a 5-card `Finset Card`. -/
def evalHand5 (h : Finset Card) : HandRank :=
  evalFromRanksAndFlush (sortedRanks h) (isFlush h)

/-- Computable list-level 5-card hand evaluator corresponding to `evalHand5`. -/
def evalHandList (l : List Card) : HandRank :=
  evalFromRanksAndFlush (sortRanksDesc (l.map (fun c => (c.2 : ℕ))))
    (decide (l.length = 5) && listAllSameSuit l)

/-- `evalHand5` agrees with `evalHandList` on any list representation `h.val = ↑l`. -/
theorem evalHand5_eq_evalHandList {h : Finset Card} {l : List Card} (hl : h.val = ↑l) :
    evalHand5 h = evalHandList l := by
  have hcard : h.card = l.length := by
    rw [Finset.card_def, hl, Multiset.coe_card]
  simp only [evalHand5, evalHandList, isFlush, hcard, sortedRanks_eq_of_val_eq hl,
    allSameSuit_eq_of_val_eq hl]

/-- Evaluate the strongest 5-card poker hand available from a 7-card `Finset Card`. -/
def bestHand7 (h : Finset Card) : HandRank :=
  (h.powersetCard 5).sup evalHand5

/-- Every 5-card subset `s` of `h` has `evalHand5 s ≤ bestHand7 h`. -/
theorem evalHand5_le_bestHand7 {h s : Finset Card} (hs : s ∈ h.powersetCard 5) :
    evalHand5 s ≤ bestHand7 h :=
  Finset.le_sup hs

/-! ### Unit Verification of Standard 5-Card and 7-Card Rankings -/

/-- Sample royal flush (`A♠ K♠ Q♠ J♠ 10♠`). -/
def sampleRoyalFlush : Finset Card :=
  {cardSpade rankAce, cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack,
    cardSpade rankTen}

/-- Sample Nine-high straight flush (`9♥ 8♥ 7♥ 6♥ 5♥`). -/
def sampleStraightFlush : Finset Card :=
  {cardHeart rankNine, cardHeart rankEight, cardHeart rankSeven, cardHeart rankSix,
    cardHeart rankFive}

/-- Sample four of a kind (`K♠ K♥ K♦ K♣ 2♠`). -/
def sampleFourOfAKind : Finset Card :=
  {cardSpade rankKing, cardHeart rankKing, cardDiamond rankKing, cardClub rankKing,
    cardSpade rankTwo}

/-- Sample full house (`Q♠ Q♥ Q♦ J♠ J♣`). -/
def sampleFullHouse : Finset Card :=
  {cardSpade rankQueen, cardHeart rankQueen, cardDiamond rankQueen, cardSpade rankJack,
    cardClub rankJack}

/-- Sample Ace-high flush (`A♦ J♦ 8♦ 5♦ 2♦`). -/
def sampleFlush : Finset Card :=
  {cardDiamond rankAce, cardDiamond rankJack, cardDiamond rankEight, cardDiamond rankFive,
    cardDiamond rankTwo}

/-- Sample Ace-low wheel straight (`A♣ 2♦ 3♥ 4♠ 5♣`). -/
def sampleWheelStraight : Finset Card :=
  {cardClub rankAce, cardDiamond rankTwo, cardHeart rankThree, cardSpade rankFour,
    cardClub rankFive}

/-- Sample three of a kind (`7♠ 7♥ 7♦ A♣ 3♦`). -/
def sampleThreeOfAKind : Finset Card :=
  {cardSpade rankSeven, cardHeart rankSeven, cardDiamond rankSeven, cardClub rankAce,
    cardDiamond rankThree}

/-- Sample two pair (`J♠ J♦ 4♥ 4♣ 9♠`). -/
def sampleTwoPair : Finset Card :=
  {cardSpade rankJack, cardDiamond rankJack, cardHeart rankFour, cardClub rankFour,
    cardSpade rankNine}

/-- Sample one pair (`10♥ 10♣ A♠ 8♦ 3♣`). -/
def sampleOnePair : Finset Card :=
  {cardHeart rankTen, cardClub rankTen, cardSpade rankAce, cardDiamond rankEight,
    cardClub rankThree}

/-- Sample high card (`A♠ Q♦ 9♣ 6♥ 2♠`). -/
def sampleHighCard : Finset Card :=
  {cardSpade rankAce, cardDiamond rankQueen, cardClub rankNine, cardHeart rankSix,
    cardSpade rankTwo}

/-- The Ace-low wheel `A-2-3-4-5` is classified as a Five-high straight (`kickers = [3]`). -/
theorem evalHand5_wheel :
    evalHand5 sampleWheelStraight = ⟨.straight, [3]⟩ := by
  rw [evalHand5_eq_evalHandList (l := [cardClub rankAce, cardDiamond rankTwo,
    cardHeart rankThree, cardSpade rankFour, cardClub rankFive]) (by decide)]
  decide

/-- Strict ordering across all standard poker hand categories from high card to royal flush. -/
theorem standard_hand_hierarchy :
    evalHand5 sampleHighCard < evalHand5 sampleOnePair ∧
    evalHand5 sampleOnePair < evalHand5 sampleTwoPair ∧
    evalHand5 sampleTwoPair < evalHand5 sampleThreeOfAKind ∧
    evalHand5 sampleThreeOfAKind < evalHand5 sampleWheelStraight ∧
    evalHand5 sampleWheelStraight < evalHand5 sampleFlush ∧
    evalHand5 sampleFlush < evalHand5 sampleFullHouse ∧
    evalHand5 sampleFullHouse < evalHand5 sampleFourOfAKind ∧
    evalHand5 sampleFourOfAKind < evalHand5 sampleStraightFlush ∧
    evalHand5 sampleStraightFlush < evalHand5 sampleRoyalFlush := by
  rw [evalHand5_eq_evalHandList (l := [cardSpade rankAce, cardDiamond rankQueen,
        cardClub rankNine, cardHeart rankSix, cardSpade rankTwo]) (by decide),
      evalHand5_eq_evalHandList (l := [cardHeart rankTen, cardClub rankTen,
        cardSpade rankAce, cardDiamond rankEight, cardClub rankThree]) (by decide),
      evalHand5_eq_evalHandList (l := [cardSpade rankJack, cardDiamond rankJack,
        cardHeart rankFour, cardClub rankFour, cardSpade rankNine]) (by decide),
      evalHand5_eq_evalHandList (l := [cardSpade rankSeven, cardHeart rankSeven,
        cardDiamond rankSeven, cardClub rankAce, cardDiamond rankThree]) (by decide),
      evalHand5_eq_evalHandList (l := [cardClub rankAce, cardDiamond rankTwo,
        cardHeart rankThree, cardSpade rankFour, cardClub rankFive]) (by decide),
      evalHand5_eq_evalHandList (l := [cardDiamond rankAce, cardDiamond rankJack,
        cardDiamond rankEight, cardDiamond rankFive, cardDiamond rankTwo]) (by decide),
      evalHand5_eq_evalHandList (l := [cardSpade rankQueen, cardHeart rankQueen,
        cardDiamond rankQueen, cardSpade rankJack, cardClub rankJack]) (by decide),
      evalHand5_eq_evalHandList (l := [cardSpade rankKing, cardHeart rankKing,
        cardDiamond rankKing, cardClub rankKing, cardSpade rankTwo]) (by decide),
      evalHand5_eq_evalHandList (l := [cardHeart rankNine, cardHeart rankEight,
        cardHeart rankSeven, cardHeart rankSix, cardHeart rankFive]) (by decide),
      evalHand5_eq_evalHandList (l := [cardSpade rankAce, cardSpade rankKing,
        cardSpade rankQueen, cardSpade rankJack, cardSpade rankTen]) (by decide)]
  decide

/-- If `l₁` and `l₂` are duplicate-free and sorted with respect to an antisymmetric relation `r`,
then `l₁ ⊆ l₂` implies `l₁.Sublist l₂`. -/
theorem pairwise_sublist_of_subset {α : Type*} {r : α → α → Prop} [Std.Antisymm r] :
    ∀ {l₁ l₂ : List α}, l₁.Nodup → l₂.Nodup → l₁.Pairwise r → l₂.Pairwise r →
      (∀ x ∈ l₁, x ∈ l₂) → l₁.Sublist l₂
  | [], _, _, _, _, _, _ => List.nil_sublist _
  | _ :: _, [], _, _, _, _, hsub => absurd (hsub _ List.mem_cons_self) List.not_mem_nil
  | a :: l₁, b :: l₂, hn₁, hn₂, hp₁, hp₂, hsub => by
    have ha : a = b ∨ a ∈ l₂ := List.mem_cons.mp (hsub a List.mem_cons_self)
    rcases ha with rfl | haMem
    · refine List.Sublist.cons_cons a
        (pairwise_sublist_of_subset hn₁.of_cons hn₂.of_cons hp₁.of_cons hp₂.of_cons ?_)
      intro x hx
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hx)) with rfl | hxMem
      · exact absurd hx (List.nodup_cons.mp hn₁).1
      · exact hxMem
    · refine List.Sublist.cons b
        (pairwise_sublist_of_subset hn₁ hn₂.of_cons hp₁ hp₂.of_cons ?_)
      intro x hx
      rcases List.mem_cons.mp hx with hxa | hxTail
      · exact hxa ▸ haMem
      · rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem a hxTail)) with hxb | hxMem
        · exfalso
          have hba : r b a := List.rel_of_pairwise_cons hp₂ haMem
          have hab : r a b := hxb ▸ List.rel_of_pairwise_cons hp₁ hxTail
          exact (List.nodup_cons.mp hn₂).1 (antisymm hba hab ▸ haMem)
        · exact hxMem

/-- Seven-card evaluation selects the strongest 5-card hand (Example 1a favorite vs flush draw). -/
theorem bestHand7_selects_strongest :
    bestHand7 (sampleFlush ∪ {cardClub rankKing, cardHeart rankQueen}) =
      evalHand5 sampleFlush := by
  let h₇ := sampleFlush ∪ {cardClub rankKing, cardHeart rankQueen}
  let l₇ : List Card :=
    [cardClub rankKing, cardDiamond rankTwo, cardDiamond rankFive, cardDiamond rankEight,
     cardDiamond rankJack, cardDiamond rankAce, cardHeart rankQueen]
  let lFlush : List Card :=
    [cardDiamond rankAce, cardDiamond rankJack, cardDiamond rankEight,
     cardDiamond rankFive, cardDiamond rankTwo]
  have hFlushEq : evalHand5 sampleFlush = evalHandList lFlush :=
    evalHand5_eq_evalHandList (by decide)
  have hallMem : ∀ x ∈ h₇, x ∈ l₇ := by decide
  change bestHand7 h₇ = evalHand5 sampleFlush
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsSub, hsCard⟩
    let l := s.sort cardLe
    have hl : s.val = ↑l := (Finset.sort_eq s cardLe).symm
    rw [evalHand5_eq_evalHandList hl, hFlushEq]
    have hsubList : l.Sublist l₇ := by
      refine pairwise_sublist_of_subset (Finset.sort_nodup s cardLe) (by decide)
        (Finset.pairwise_sort s cardLe) (by decide) fun x hx => ?_
      exact hallMem x (hsSub ((Finset.mem_sort cardLe).mp hx))
    have hmemSub : l ∈ l₇.sublistsLen 5 :=
      List.mem_sublistsLen.mpr ⟨hsubList, by simp [l, hsCard]⟩
    have hall : ∀ l' ∈ l₇.sublistsLen 5, evalHandList l' ≤ evalHandList lFlush := by decide
    exact hall l hmemSub
  · exact evalHand5_le_bestHand7 (by decide)

/-! ### Suit-Permutation Symmetry and Initial-Hand Equivalence -/

/-- Apply a suit permutation `σ : Equiv.Perm Suit` to a card while preserving its rank. -/
def permuteSuit (σ : Equiv.Perm Suit) (c : Card) : Card :=
  (σ c.1, c.2)

/-- `permuteSuit σ` as an equivalence on `Card`. -/
def permuteSuitEquiv (σ : Equiv.Perm Suit) : Card ≃ Card where
  toFun := permuteSuit σ
  invFun := permuteSuit σ.symm
  left_inv c := by simp [permuteSuit]
  right_inv c := by simp [permuteSuit]

/-- `permuteSuitEquiv σ` as an embedding `Card ↪ Card` for `Finset.map`. -/
def permuteSuitEmb (σ : Equiv.Perm Suit) : Card ↪ Card :=
  (permuteSuitEquiv σ).toEmbedding

/-- Evaluation lemma for `permuteSuitEmb`. -/
@[simp]
theorem permuteSuitEmb_apply (σ : Equiv.Perm Suit) (c : Card) :
    permuteSuitEmb σ c = (σ c.1, c.2) :=
  rfl

/-- Suit permutation preserves `allSameSuit`. -/
theorem allSameSuit_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    allSameSuit (h.map (permuteSuitEmb σ)) = allSameSuit h := by
  rw [Bool.eq_iff_iff, allSameSuit_eq_true_iff, allSameSuit_eq_true_iff]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨σ.symm s, fun c hcMem => ?_⟩
    have h1 := hs (permuteSuitEmb σ c) (Finset.mem_map_of_mem _ hcMem)
    simp only [permuteSuitEmb_apply] at h1
    exact (Equiv.eq_symm_apply σ).mpr h1
  · rintro ⟨s, hs⟩
    refine ⟨σ s, fun c hcMem => ?_⟩
    rcases Finset.mem_map.mp hcMem with ⟨c₀, hc₀, rfl⟩
    simp only [permuteSuitEmb_apply]
    exact congrArg σ (hs c₀ hc₀)

/-- Suit permutation preserves the sorted rank list of any card set. -/
theorem sortedRanks_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    sortedRanks (h.map (permuteSuitEmb σ)) = sortedRanks h := by
  apply sortRanksDesc_eq_of_perm
  rw [← Multiset.coe_eq_coe, ← Multiset.map_coe, ← Multiset.map_coe,
    Finset.sort_eq, Finset.sort_eq, Finset.map_val, Multiset.map_map]
  rfl

/-- Suit permutation preserves the flush indicator of any card set. -/
theorem isFlush_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    isFlush (h.map (permuteSuitEmb σ)) = isFlush h := by
  simp [isFlush, allSameSuit_map_permuteSuit]

/-- Permuting suits preserves the 5-card poker evaluation `evalHand5`. -/
theorem evalHand5_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    evalHand5 (h.map (permuteSuitEmb σ)) = evalHand5 h := by
  simp [evalHand5, sortedRanks_map_permuteSuit, isFlush_map_permuteSuit]

/-- Permuting suits preserves the 7-card Texas hold'em hand evaluation `bestHand7`. -/
theorem bestHand7_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    bestHand7 (h.map (permuteSuitEmb σ)) = bestHand7 h := by
  apply le_antisymm
  · refine Finset.sup_le fun s' hs' => ?_
    rcases Finset.mem_powersetCard.mp hs' with ⟨hsSub, hsCard⟩
    let s : Finset Card := s'.map (permuteSuitEmb σ.symm)
    have hsMem : s ∈ h.powersetCard 5 := by
      refine Finset.mem_powersetCard.mpr ⟨?_, by simp [s, hsCard]⟩
      intro c hc
      rcases Finset.mem_map.mp hc with ⟨c', hc', rfl⟩
      rcases Finset.mem_map.mp (hsSub hc') with ⟨c₀, hc₀, hEq⟩
      simp only [permuteSuitEmb_apply] at hEq
      subst hEq
      simpa using hc₀
    have hMapBack : s.map (permuteSuitEmb σ) = s' := by
      ext ⟨su, rk⟩
      simp only [s, Finset.mem_map, permuteSuitEmb_apply]
      constructor
      · rintro ⟨_, ⟨c', hc', rfl⟩, hEq⟩
        simp only [Prod.mk.injEq, Equiv.apply_symm_apply] at hEq
        rcases hEq with ⟨rfl, rfl⟩
        exact hc'
      · intro hc
        exact ⟨(σ.symm su, rk), ⟨(su, rk), hc, rfl⟩, by simp⟩
    calc
      evalHand5 s' = evalHand5 (s.map (permuteSuitEmb σ)) := by rw [hMapBack]
      _ = evalHand5 s := evalHand5_map_permuteSuit σ s
      _ ≤ bestHand7 h := evalHand5_le_bestHand7 hsMem
  · refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsSub, hsCard⟩
    have hsMapMem : s.map (permuteSuitEmb σ) ∈ (h.map (permuteSuitEmb σ)).powersetCard 5 := by
      refine Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr hsSub, by simp [hsCard]⟩
    calc
      evalHand5 s = evalHand5 (s.map (permuteSuitEmb σ)) :=
        (evalHand5_map_permuteSuit σ s).symm
      _ ≤ bestHand7 (h.map (permuteSuitEmb σ)) := evalHand5_le_bestHand7 hsMapMem

/-- Two hands `h₁` and `h₂` are suit-permutation equivalent if some permutation of the four
suits carries `h₁` onto `h₂` (Section 3 of `arXiv:2409.03607`). -/
def HandEquiv (h₁ h₂ : Finset Card) : Prop :=
  ∃ σ : Equiv.Perm Suit, h₁.map (permuteSuitEmb σ) = h₂

/-- `HandEquiv` is an equivalence relation on `Finset Card`. -/
theorem equivalence_handEquiv : Equivalence HandEquiv where
  refl h := ⟨1, by
    ext ⟨su, rk⟩
    simp⟩
  symm := by
    rintro h₁ h₂ ⟨σ, rfl⟩
    refine ⟨σ.symm, ?_⟩
    ext ⟨su, rk⟩
    simp
  trans := by
    rintro h₁ h₂ h₃ ⟨σ₁, rfl⟩ ⟨σ₂, rfl⟩
    refine ⟨σ₂ * σ₁, ?_⟩
    ext ⟨su, rk⟩
    simp [Equiv.Perm.mul_apply]

/-- Suit-permutation equivalent 5-card hands have identical `evalHand5` values. -/
theorem HandEquiv.evalHand5_eq {h₁ h₂ : Finset Card} (heq : HandEquiv h₁ h₂) :
    evalHand5 h₁ = evalHand5 h₂ := by
  rcases heq with ⟨σ, rfl⟩
  exact (evalHand5_map_permuteSuit σ h₁).symm

/-! ### Deuces Wild 5-Card Hand Evaluator (Section 3.2) -/

/-- The eleven hand categories in full-pay Deuces Wild video poker in strictly increasing
payout order, matching the pay table `(800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0)`. -/
inductive WildHandCategory where
  | nothing
  | threeOfAKind
  | straight
  | flush
  | fullHouse
  | fourOfAKind
  | straightFlush
  | fiveOfAKind
  | wildRoyalFlush
  | fourDeuces
  | naturalRoyalFlush
  deriving DecidableEq, Ord

/-- Canonical embedding of `WildHandCategory` into `Fin 11`. -/
def WildHandCategory.toFin11 : WildHandCategory → Fin 11
  | .nothing => 0
  | .threeOfAKind => 1
  | .straight => 2
  | .flush => 3
  | .fullHouse => 4
  | .fourOfAKind => 5
  | .straightFlush => 6
  | .fiveOfAKind => 7
  | .wildRoyalFlush => 8
  | .fourDeuces => 9
  | .naturalRoyalFlush => 10

/-- `WildHandCategory.toFin11` is injective. -/
theorem WildHandCategory.toFin11_injective : Function.Injective WildHandCategory.toFin11 := by
  intro a b h
  cases a <;> cases b <;> simp [WildHandCategory.toFin11] at h <;> rfl

/-- Computable linear order on `WildHandCategory`. -/
instance instLinearOrderWildHandCategory : LinearOrder WildHandCategory :=
  LinearOrder.lift' WildHandCategory.toFin11 WildHandCategory.toFin11_injective

/-- Full-pay Deuces Wild return per unit bet at maximum coins (Section 3.2). -/
def deucesWildPayout : WildHandCategory → ℕ
  | .naturalRoyalFlush => 800
  | .fourDeuces => 200
  | .wildRoyalFlush => 25
  | .fiveOfAKind => 15
  | .straightFlush => 9
  | .fourOfAKind => 5
  | .fullHouse => 3
  | .flush => 2
  | .straight => 2
  | .threeOfAKind => 1
  | .nothing => 0

/-- The descending pay-table vector matches `(800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0)`. -/
theorem deucesWildPayout_table :
    ([.naturalRoyalFlush, .fourDeuces, .wildRoyalFlush, .fiveOfAKind, .straightFlush,
      .fourOfAKind, .fullHouse, .flush, .straight, .threeOfAKind, .nothing].map
        deucesWildPayout) = [800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0] := by
  decide

/-- The ten 5-rank straight windows `A-2-3-4-5` through `10-J-Q-K-A`. -/
def straightWindows : List (List ℕ) :=
  [[12, 0, 1, 2, 3], [0, 1, 2, 3, 4], [1, 2, 3, 4, 5], [2, 3, 4, 5, 6],
   [3, 4, 5, 6, 7], [4, 5, 6, 7, 8], [5, 6, 7, 8, 9], [6, 7, 8, 9, 10],
   [7, 8, 9, 10, 11], [8, 9, 10, 11, 12]]

/-- Check whether a descending list `rs` of `5 - d` non-deuce ranks can be completed by `d`
wild deuces to form a 5-card straight. -/
def canFormStraight (d : ℕ) (rs : List ℕ) : Bool :=
  decide (rs.length + d = 5 ∧ rs.Nodup ∧ ∃ w ∈ straightWindows, ∀ r ∈ rs, r ∈ w)

/-- Maximum multiplicity among grouped `(count, rank)` pairs (or `0` if empty). -/
def maxGroupCount (rs : List ℕ) : ℕ :=
  match sortGroups (groupRuns rs) with
  | (k, _) :: _ => k
  | [] => 0

/-- Number of distinct ranks in a sorted descending rank list. -/
def distinctRankCount (rs : List ℕ) : ℕ :=
  (groupRuns rs).length

/-- Evaluate a Deuces Wild hand category from the deuce count `d`, sorted non-deuce ranks
`rs`, and single-suit indicator `sameSuit` of the non-deuces. -/
def evalDeucesWildAux (d : ℕ) (rs : List ℕ) (sameSuit : Bool) : WildHandCategory :=
  if d + rs.length ≠ 5 then .nothing
  else if d = 0 ∧ sameSuit ∧ rs = [12, 11, 10, 9, 8] then .naturalRoyalFlush
  else if d = 4 then .fourDeuces
  else if 1 ≤ d ∧ sameSuit ∧ rs.Nodup ∧ ∀ r ∈ rs, 8 ≤ r then .wildRoyalFlush
  else if maxGroupCount rs + d = 5 then .fiveOfAKind
  else if sameSuit ∧ canFormStraight d rs then .straightFlush
  else if maxGroupCount rs + d ≥ 4 then .fourOfAKind
  else if distinctRankCount rs ≤ 2 then .fullHouse
  else if sameSuit then .flush
  else if canFormStraight d rs then .straight
  else if maxGroupCount rs + d ≥ 3 then .threeOfAKind
  else .nothing

/-- Evaluate the exact Deuces Wild 5-card hand category of `h : Finset Card`. -/
def evalDeucesWild5 (h : Finset Card) : WildHandCategory :=
  let deuces := h.filter (fun c => c.2 = rankTwo)
  let nonDeuces := h.filter (fun c => c.2 ≠ rankTwo)
  evalDeucesWildAux deuces.card (sortedRanks nonDeuces) (allSameSuit nonDeuces)

/-- Computable list-level Deuces Wild 5-card evaluator corresponding to `evalDeucesWild5`. -/
def evalDeucesWildList (l : List Card) : WildHandCategory :=
  let deuces := l.filter (fun c => decide (c.2 = rankTwo))
  let nonDeuces := l.filter (fun c => decide (c.2 ≠ rankTwo))
  evalDeucesWildAux deuces.length (sortRanksDesc (nonDeuces.map (fun c => (c.2 : ℕ))))
    (listAllSameSuit nonDeuces)

/-- `evalDeucesWild5` agrees with `evalDeucesWildList` on any list representation `h.val = ↑l`. -/
theorem evalDeucesWild5_eq_evalDeucesWildList {h : Finset Card} {l : List Card}
    (hl : h.val = ↑l) : evalDeucesWild5 h = evalDeucesWildList l := by
  have hdVal : (h.filter (fun c => c.2 = rankTwo)).val =
      ↑(l.filter (fun c => decide (c.2 = rankTwo))) := by
    rw [Finset.filter_val, hl, Multiset.filter_coe]
  have hndVal : (h.filter (fun c => c.2 ≠ rankTwo)).val =
      ↑(l.filter (fun c => decide (c.2 ≠ rankTwo))) := by
    rw [Finset.filter_val, hl, Multiset.filter_coe]
  have hdCard : (h.filter (fun c => c.2 = rankTwo)).card =
      (l.filter (fun c => decide (c.2 = rankTwo))).length := by
    rw [Finset.card_def, hdVal, Multiset.coe_card]
  simp only [evalDeucesWild5, evalDeucesWildList, hdCard, sortedRanks_eq_of_val_eq hndVal,
    allSameSuit_eq_of_val_eq hndVal]

/-- Filtering deuces commutes with `Finset.map (permuteSuitEmb σ)`. -/
theorem filter_deuces_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    (h.map (permuteSuitEmb σ)).filter (fun c => c.2 = rankTwo) =
      (h.filter (fun c => c.2 = rankTwo)).map (permuteSuitEmb σ) := by
  ext ⟨su, rk⟩
  simp only [Finset.mem_filter, Finset.mem_map, permuteSuitEmb_apply]
  constructor
  · rintro ⟨⟨⟨s₀, r₀⟩, hc₀, hEq⟩, hr⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨(s₀, r₀), ⟨hc₀, hr⟩, rfl⟩
  · rintro ⟨⟨s₀, r₀⟩, ⟨hc₀, hr⟩, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨(s₀, r₀), hc₀, rfl⟩, hr⟩

/-- Filtering non-deuces commutes with `Finset.map (permuteSuitEmb σ)`. -/
theorem filter_nonDeuces_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    (h.map (permuteSuitEmb σ)).filter (fun c => c.2 ≠ rankTwo) =
      (h.filter (fun c => c.2 ≠ rankTwo)).map (permuteSuitEmb σ) := by
  ext ⟨su, rk⟩
  simp only [Finset.mem_filter, Finset.mem_map, permuteSuitEmb_apply]
  constructor
  · rintro ⟨⟨⟨s₀, r₀⟩, hc₀, hEq⟩, hr⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨(s₀, r₀), ⟨hc₀, hr⟩, rfl⟩
  · rintro ⟨⟨s₀, r₀⟩, ⟨hc₀, hr⟩, hEq⟩
    simp only [Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨(s₀, r₀), hc₀, rfl⟩, hr⟩

/-- Suit permutation preserves `evalDeucesWild5`. -/
theorem evalDeucesWild5_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    evalDeucesWild5 (h.map (permuteSuitEmb σ)) = evalDeucesWild5 h := by
  simp only [evalDeucesWild5, filter_deuces_map_permuteSuit, filter_nonDeuces_map_permuteSuit,
    Finset.card_map, sortedRanks_map_permuteSuit, allSameSuit_map_permuteSuit]

/-- Two Deuces Wild initial hands `h₁, h₂` are equivalent if they have the same multiset of
five denominations and their non-deuce cards have the same suits up to a permutation of
`(♣, ♦, ♥, ♠)` (Section 3.2 of `arXiv:2409.03607`). -/
def DeucesWildHandEquiv (h₁ h₂ : Finset Card) : Prop :=
  h₁.val.map Prod.snd = h₂.val.map Prod.snd ∧
    ∃ σ : Equiv.Perm Suit,
      (h₁.filter (fun c => c.2 ≠ rankTwo)).map (permuteSuitEmb σ) =
        h₂.filter (fun c => c.2 ≠ rankTwo)

/-- `DeucesWildHandEquiv` is an equivalence relation on `Finset Card`. -/
theorem equivalence_deucesWildHandEquiv : Equivalence DeucesWildHandEquiv where
  refl h := ⟨rfl, 1, by
    ext ⟨su, rk⟩
    simp⟩
  symm := by
    rintro h₁ h₂ ⟨hr, σ, hnd⟩
    refine ⟨hr.symm, σ.symm, ?_⟩
    rw [← hnd]
    ext ⟨su, rk⟩
    simp
  trans := by
    rintro h₁ h₂ h₃ ⟨hr₁, σ₁, hnd₁⟩ ⟨hr₂, σ₂, hnd₂⟩
    refine ⟨hr₁.trans hr₂, σ₂ * σ₁, ?_⟩
    rw [← hnd₂, ← hnd₁]
    ext ⟨su, rk⟩
    simp [Equiv.Perm.mul_apply]

/-- Standard suit-permutation equivalence implies Deuces Wild initial-hand equivalence. -/
theorem HandEquiv.toDeucesWildHandEquiv {h₁ h₂ : Finset Card} (heq : HandEquiv h₁ h₂) :
    DeucesWildHandEquiv h₁ h₂ := by
  rcases heq with ⟨σ, rfl⟩
  refine ⟨?_, σ, (filter_nonDeuces_map_permuteSuit σ h₁).symm⟩
  rw [Finset.map_val, Multiset.map_map]
  rfl

/-- Deuces Wild equivalent hands have identical `evalDeucesWild5` values. -/
theorem DeucesWildHandEquiv.evalDeucesWild5_eq {h₁ h₂ : Finset Card}
    (heq : DeucesWildHandEquiv h₁ h₂) : evalDeucesWild5 h₁ = evalDeucesWild5 h₂ := by
  rcases heq with ⟨hr, σ, hnd⟩
  have hdeuceCard :
      (h₁.filter (fun c => c.2 = rankTwo)).card =
        (h₂.filter (fun c => c.2 = rankTwo)).card := by
    have hm1 : (h₁.filter (fun c => c.2 = rankTwo)).val.map Prod.snd =
        (h₁.val.map Prod.snd).filter (· = rankTwo) := by
      rw [Finset.filter_val, Multiset.filter_map]
      rfl
    have hm2 : (h₂.filter (fun c => c.2 = rankTwo)).val.map Prod.snd =
        (h₂.val.map Prod.snd).filter (· = rankTwo) := by
      rw [Finset.filter_val, Multiset.filter_map]
      rfl
    have hcard1 : (h₁.filter (fun c => c.2 = rankTwo)).card =
        ((h₁.filter (fun c => c.2 = rankTwo)).val.map Prod.snd).card :=
      (Multiset.card_map _ _).symm
    have hcard2 : (h₂.filter (fun c => c.2 = rankTwo)).card =
        ((h₂.filter (fun c => c.2 = rankTwo)).val.map Prod.snd).card :=
      (Multiset.card_map _ _).symm
    rw [hcard1, hcard2, hm1, hm2, hr]
  simp only [evalDeucesWild5]
  rw [hdeuceCard, ← hnd, sortedRanks_map_permuteSuit, allSameSuit_map_permuteSuit]

/-- Unit checks for Deuces Wild hand classification (natural royal, four deuces, wild royal,
five of a kind, and wheel straight flush with a deuce). -/
theorem deucesWild_unit_checks :
    evalDeucesWild5 sampleRoyalFlush = .naturalRoyalFlush ∧
    evalDeucesWild5 {cardClub rankTwo, cardDiamond rankTwo, cardHeart rankTwo,
      cardSpade rankTwo, cardSpade rankAce} = .fourDeuces ∧
    evalDeucesWild5 {cardClub rankTwo, cardSpade rankAce, cardSpade rankKing,
      cardSpade rankQueen, cardSpade rankTen} = .wildRoyalFlush ∧
    evalDeucesWild5 {cardClub rankTwo, cardDiamond rankTwo, cardHeart rankAce,
      cardSpade rankAce, cardClub rankAce} = .fiveOfAKind ∧
    evalDeucesWild5 {cardClub rankTwo, cardSpade rankAce, cardSpade rankThree,
      cardSpade rankFour, cardSpade rankFive} = .straightFlush := by
  rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardSpade rankAce, cardSpade rankKing,
        cardSpade rankQueen, cardSpade rankJack, cardSpade rankTen]) (by decide),
      evalDeucesWild5_eq_evalDeucesWildList (l := [cardClub rankTwo, cardDiamond rankTwo,
        cardHeart rankTwo, cardSpade rankTwo, cardSpade rankAce]) (by decide),
      evalDeucesWild5_eq_evalDeucesWildList (l := [cardClub rankTwo, cardSpade rankAce,
        cardSpade rankKing, cardSpade rankQueen, cardSpade rankTen]) (by decide),
      evalDeucesWild5_eq_evalDeucesWildList (l := [cardClub rankTwo, cardDiamond rankTwo,
        cardHeart rankAce, cardSpade rankAce, cardClub rankAce]) (by decide),
      evalDeucesWild5_eq_evalDeucesWildList (l := [cardClub rankTwo, cardSpade rankAce,
        cardSpade rankThree, cardSpade rankFour, cardSpade rankFive]) (by decide)]
  decide

end Papers.arxiv_2409_03607
