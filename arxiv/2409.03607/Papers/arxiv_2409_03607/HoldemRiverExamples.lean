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

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.HoldemRiver
public import Papers.arxiv_2409_03607.PokerHands

/-!
# Section 2.1 Examples and Tables: One Card to Come

This module formalizes Examples 1 and 2 and Tables 1 and 2 of
Stewart N. Ethier, "Variance reduction in Texas hold'em and in video poker" (`arXiv:2409.03607`),
together with exact `bestHand7` verification and explicit counterexamples for both source
discrepancies.

## Main declarations

- `ex1aP1`, `ex1aP2`, `ex1aFlopTurn`, `ex1aUnseen`, `ex1aWinCards`, `ex1aClaimedWinCards`:
  Example 1 (`10♠-10♣` vs `K♥-K♦` on `K♠-Q♠-J♠-7♦`).
- `ex1a_true_counts`, `ex1a_sevenSpades_counterexample`: proof on `bestHand7` that Player 1 has
  `14` true outs (`0` ties, `30` losses) rather than `15`, because `7♠` gives Player 2 a
  `K-K-K-7-7` full house beating Player 1's `K-Q-J-10-7` spade flush.
- `ex1a_table1_values`, `ex1a_table1_decimals`, `ex1a_repaired_mean_variance`,
  `ex1a_repaired_table_values`: exact rationals and 6-decimal bounds for Table 1 (`o = 15`), and
  the repaired `o = 14` values directly on `ex1aReturn`.
- `ex1bP1`, `ex1bP2`, `ex1bFlopTurn`, `ex1bUnseen`, `ex1bWinCards`, `ex1bClaimedTieCards`,
  `ex1bTieCards`: Example 2 (`10♦-10♣` vs `K♥-K♦` on `K♠-Q♠-J♠-A♠`).
- `ex1b_true_counts`, `ex1b_tenHearts_counterexample`: proof on `bestHand7` that Player 2 has
  `10` wins, `10` ties, and `24` losses rather than `(o, t) = (10, 9)`, because `10♥` creates an
  `A-K-Q-J-10` broadway straight tie on the board.
- `ex1b_claimed_mean`, `ex1b_claimed_variance`, `ex1b_table2_values`, `ex1b_table2_decimals`,
  `ex1b_repaired_mean_variance`, `ex1b_repaired_table_values`:
  `\eqref{mean-outs10,ties9}`, `\eqref{var-outs10,ties9}`, Table 2 exact and 6-decimal values,
  and the repaired `(o, t) = (10, 10)` values directly on `ex1bReturn`.

## Axioms and verification

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset

section FastBestHand7

private def insertCard (c : Card) : List Card → List Card
  | [] => [c]
  | x :: xs => if cardLe c x then c :: x :: xs else x :: insertCard c xs

private def sortCards : List Card → List Card
  | [] => []
  | x :: xs => insertCard x (sortCards xs)

private def natListLt : List ℕ → List ℕ → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then natListLt xs ys else decide (x < y)

private def maxHandRank (a b : HandRank) : HandRank :=
  if decide (a.category.toFin9.val < b.category.toFin9.val) then b
  else if decide (b.category.toFin9.val < a.category.toFin9.val) then a
  else if natListLt a.kickers b.kickers then b else a

private def bestHandList (l : List Card) : HandRank :=
  (l.sublistsLen 5).foldl (fun acc s ↦ maxHandRank acc (evalHandList s)) ⟨.highCard, []⟩

private lemma natListLt_iff : ∀ (xs ys : List ℕ), natListLt xs ys = true ↔ xs < ys
  | [], [] => by simp [natListLt]
  | [], y :: ys => by
    simp only [natListLt, true_iff]
    exact List.Lex.nil
  | x :: xs, [] => by
    simp only [natListLt, Bool.false_eq_true, false_iff]
    intro h
    cases h
  | x :: xs, y :: ys => by
    simp only [natListLt, beq_iff_eq]
    split_ifs with hxy
    · subst hxy
      rw [natListLt_iff xs ys]
      constructor
      · exact List.Lex.cons
      · intro h
        cases h with
        | rel hlt => exact absurd hlt (lt_irrefl _)
        | cons htail => exact htail
    · simp only [decide_eq_true_eq]
      constructor
      · exact List.Lex.rel
      · intro h
        cases h with
        | rel hlt => exact hlt
        | cons _ => exact absurd rfl hxy

private lemma maxHandRank_eq_max (a b : HandRank) : maxHandRank a b = max a b := by
  simp only [maxHandRank, decide_eq_true_eq]
  have hcat : ∀ c₁ c₂ : HandCategory, (c₁.toFin9.val < c₂.toFin9.val) ↔ c₁ < c₂ :=
    fun _ _ ↦ Iff.rfl
  split_ifs with h1 h2 h3
  · rw [max_eq_right (le_of_lt (Prod.Lex.left _ _ ((hcat _ _).mp h1)))]
  · rw [max_eq_left (le_of_lt (Prod.Lex.left _ _ ((hcat _ _).mp h2)))]
  · have hce : a.category = b.category :=
      HandCategory.toFin9_injective (Fin.ext (by omega))
    have hlt : a < b := by
      change toLex (a.category, a.kickers) < toLex (b.category, b.kickers)
      rw [hce]
      exact Prod.Lex.right _ ((natListLt_iff _ _).mp h3)
    rw [max_eq_right (le_of_lt hlt)]
  · have hce : a.category = b.category :=
      HandCategory.toFin9_injective (Fin.ext (by omega))
    have hle : b ≤ a := by
      change toLex (b.category, b.kickers) ≤ toLex (a.category, a.kickers)
      rw [hce]
      refine Prod.Lex.right _ (not_lt.mp fun hlt ↦ h3 ((natListLt_iff _ _).mpr hlt))
    rw [max_eq_left hle]

private lemma perm_insertCard (c : Card) : ∀ l : List Card, (insertCard c l).Perm (c :: l)
  | [] => List.Perm.refl _
  | x :: xs => by
    unfold insertCard
    split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insertCard c xs).cons x).trans (List.Perm.swap c x xs)

private lemma perm_sortCards : ∀ l : List Card, (sortCards l).Perm l
  | [] => List.Perm.refl _
  | x :: xs => (perm_insertCard x (sortCards xs)).trans ((perm_sortCards xs).cons x)

private lemma pairwise_insertCard (c : Card) :
    ∀ {l : List Card}, l.Pairwise cardLe → (insertCard c l).Pairwise cardLe
  | [], _ => List.pairwise_singleton _ c
  | x :: xs, hp => by
    unfold insertCard
    split_ifs with hcx
    · refine List.Pairwise.cons (fun z hz ↦ ?_) hp
      rcases List.mem_cons.mp hz with hzc | hzMem
      · rw [hzc]; exact hcx
      · exact IsTrans.trans _ _ _ hcx (List.rel_of_pairwise_cons hp hzMem)
    · refine List.Pairwise.cons (fun z hz ↦ ?_) (pairwise_insertCard c hp.of_cons)
      rcases List.mem_cons.mp ((perm_insertCard c xs).mem_iff.mp hz) with hzc | hzMem
      · rw [hzc]; exact (Std.Total.total (r := cardLe) c x).resolve_left hcx
      · exact List.rel_of_pairwise_cons hp hzMem

private lemma pairwise_sortCards : ∀ l : List Card, (sortCards l).Pairwise cardLe
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertCard x (pairwise_sortCards xs)

private lemma init_le_foldl_max (f : List Card → HandRank) :
    ∀ (ls : List (List Card)) (init : HandRank),
      init ≤ ls.foldl (fun acc x ↦ maxHandRank acc (f x)) init
  | [], _ => le_rfl
  | x :: xs, init => by
    rw [List.foldl_cons, maxHandRank_eq_max]
    exact le_trans (le_max_left init (f x)) (init_le_foldl_max f xs _)

private lemma le_foldl_max (f : List Card → HandRank) :
    ∀ (ls : List (List Card)) (init : HandRank) {s : List Card},
      s ∈ ls → f s ≤ ls.foldl (fun acc x ↦ maxHandRank acc (f x)) init
  | [], _, _, hs => absurd hs List.not_mem_nil
  | x :: xs, init, s, hs => by
    rw [List.foldl_cons, maxHandRank_eq_max]
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact le_trans (le_max_right init (f s)) (init_le_foldl_max f xs _)
    · exact le_foldl_max f xs (max init (f x)) hs'

private lemma foldl_max_le (f : List Card → HandRank) (b : HandRank) :
    ∀ (ls : List (List Card)) (init : HandRank),
      init ≤ b → (∀ s ∈ ls, f s ≤ b) →
        ls.foldl (fun acc x ↦ maxHandRank acc (f x)) init ≤ b
  | [], _, hinit, _ => hinit
  | x :: xs, init, hinit, hall => by
    rw [List.foldl_cons, maxHandRank_eq_max]
    exact foldl_max_le f b xs (max init (f x))
      (max_le hinit (hall x List.mem_cons_self))
      (fun s hs ↦ hall s (List.mem_cons_of_mem x hs))

private lemma bestHand7_eq_bestHandList {h : Finset Card} {l : List Card}
    (hl_nodup : l.Nodup) (hmem : ∀ c, c ∈ h ↔ c ∈ l) :
    bestHand7 h = bestHandList (sortCards l) := by
  let l' := sortCards l
  have hperm : l'.Perm l := perm_sortCards l
  have hl'_nodup : l'.Nodup := hl_nodup.perm hperm.symm
  have hl'_pw : l'.Pairwise cardLe := pairwise_sortCards l
  have hmem' : ∀ c, c ∈ h ↔ c ∈ l' := fun c ↦ (hmem c).trans hperm.mem_iff.symm
  apply le_antisymm
  · refine Finset.sup_le fun s hs ↦ ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsSub, hsCard⟩
    let ls := s.sort cardLe
    have hls_eq : s.val = ↑ls := (Finset.sort_eq s cardLe).symm
    rw [evalHand5_eq_evalHandList hls_eq]
    have hsub : ls.Sublist l' :=
      pairwise_sublist_of_subset (Finset.sort_nodup s cardLe) hl'_nodup
        (Finset.pairwise_sort s cardLe) hl'_pw fun x hx ↦
          (hmem' x).mp (hsSub ((Finset.mem_sort cardLe).mp hx))
    have hmemSub : ls ∈ l'.sublistsLen 5 :=
      List.mem_sublistsLen.mpr ⟨hsub, by rw [Finset.length_sort, hsCard]⟩
    exact le_foldl_max evalHandList (l'.sublistsLen 5) ⟨.highCard, []⟩ hmemSub
  · refine foldl_max_le evalHandList (bestHand7 h) (l'.sublistsLen 5) ⟨.highCard, []⟩
      bot_le fun s' hs' ↦ ?_
    rcases List.mem_sublistsLen.mp hs' with ⟨hsub, hlen⟩
    have hs'_nodup : s'.Nodup := hl'_nodup.sublist hsub
    have hval : s'.toFinset.val = ↑s' := by
      rw [List.toFinset_val, hs'_nodup.dedup]
    rw [← evalHand5_eq_evalHandList hval]
    refine evalHand5_le_bestHand7 (Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩)
    · exact (hmem' x).mpr (hsub.subset (List.mem_toFinset.mp hx))
    · rw [Finset.card_def, hval, Multiset.coe_card, hlen]

end FastBestHand7

section SharedDecimalBounds

private lemma abs_sub_lt_of_bounds {x lo hi c : ℝ} (hlo : lo < x) (hhi : x < hi)
    (h1 : c - 5e-7 ≤ lo) (h2 : hi ≤ c + 5e-7) : |x - c| < 5e-7 := by
  rw [abs_lt]
  constructor <;> linarith

private lemma sqrt_abs_sub_lt_of_bounds {v c : ℝ} (a b : ℝ) (hb : 0 < b)
    (ha2 : a ^ 2 < v) (hb2 : v < b ^ 2) (h1 : c - 5e-7 ≤ a) (h2 : b ≤ c + 5e-7) :
    |Real.sqrt v - c| < 5e-7 := by
  have hlo : a < Real.sqrt v := Real.lt_sqrt_of_sq_lt ha2
  have hhi : Real.sqrt v < b := (Real.sqrt_lt' hb).mpr hb2
  exact abs_sub_lt_of_bounds hlo hhi h1 h2

end SharedDecimalBounds

section Example1

/-- Player 1's hole cards `10♠-10♣` in Example 1. -/
@[expose]
def ex1aP1 : Finset Card := {cardSpade rankTen, cardClub rankTen}

/-- Player 2's hole cards `K♥-K♦` in Example 1. -/
@[expose]
def ex1aP2 : Finset Card := {cardHeart rankKing, cardDiamond rankKing}

/-- Flop and turn cards `K♠-Q♠-J♠-7♦` in Example 1. -/
@[expose]
def ex1aFlopTurn : Finset Card :=
  {cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack, cardDiamond rankSeven}

/-- The `44` unseen river cards before the river in Example 1. -/
@[expose]
def ex1aUnseen : Finset Card := standardDeck \ (ex1aP1 ∪ ex1aP2 ∪ ex1aFlopTurn)

/-- The `14` true winning river cards (outs) for Player 1 in Example 1 (`7♠` excluded). -/
@[expose]
def ex1aWinCards : Finset Card :=
  {cardClub rankAce, cardDiamond rankAce, cardHeart rankAce, cardSpade rankAce,
   cardClub rankNine, cardDiamond rankNine, cardHeart rankNine, cardSpade rankNine,
   cardSpade rankEight, cardSpade rankSix, cardSpade rankFive, cardSpade rankFour,
   cardSpade rankThree, cardSpade rankTwo}

/-- The `15` river cards claimed as outs for Player 1 in Example 1 (incorrectly including
`7♠`). -/
@[expose]
def ex1aClaimedWinCards : Finset Card := insert (cardSpade rankSeven) ex1aWinCards

private def ex1aP1List : List Card :=
  [cardSpade rankTen, cardClub rankTen,
   cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack, cardDiamond rankSeven]

private def ex1aP2List : List Card :=
  [cardHeart rankKing, cardDiamond rankKing,
   cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack, cardDiamond rankSeven]

private def ex1aWinList : List Card :=
  [cardClub rankAce, cardDiamond rankAce, cardHeart rankAce, cardSpade rankAce,
   cardClub rankNine, cardDiamond rankNine, cardHeart rankNine, cardSpade rankNine,
   cardSpade rankEight, cardSpade rankSix, cardSpade rankFive, cardSpade rankFour,
   cardSpade rankThree, cardSpade rankTwo]

private def ex1aUnseenClubs : List Card :=
  [cardClub rankTwo, cardClub rankThree, cardClub rankFour, cardClub rankFive, cardClub rankSix,
   cardClub rankSeven, cardClub rankEight, cardClub rankNine, cardClub rankJack,
   cardClub rankQueen, cardClub rankKing, cardClub rankAce]

private def ex1aUnseenDiamonds : List Card :=
  [cardDiamond rankTwo, cardDiamond rankThree, cardDiamond rankFour, cardDiamond rankFive,
   cardDiamond rankSix, cardDiamond rankEight, cardDiamond rankNine, cardDiamond rankTen,
   cardDiamond rankJack, cardDiamond rankQueen, cardDiamond rankAce]

private def ex1aUnseenHearts : List Card :=
  [cardHeart rankTwo, cardHeart rankThree, cardHeart rankFour, cardHeart rankFive,
   cardHeart rankSix, cardHeart rankSeven, cardHeart rankEight, cardHeart rankNine,
   cardHeart rankTen, cardHeart rankJack, cardHeart rankQueen, cardHeart rankAce]

private def ex1aUnseenSpades : List Card :=
  [cardSpade rankTwo, cardSpade rankThree, cardSpade rankFour, cardSpade rankFive,
   cardSpade rankSix, cardSpade rankSeven, cardSpade rankEight, cardSpade rankNine,
   cardSpade rankAce]

private def ex1aUnseenList : List Card :=
  ex1aUnseenClubs ++ ex1aUnseenDiamonds ++ ex1aUnseenHearts ++ ex1aUnseenSpades

/-- There are `44` unseen cards in Example 1. -/
theorem ex1aUnseen_card : ex1aUnseen.card = 44 := by decide

/-- Player 1 has `14` true winning outs in Example 1, all within `ex1aUnseen`. -/
theorem ex1aWinCards_card : ex1aWinCards.card = 14 := by decide

/-- All `14` true outs of Example 1 lie in `ex1aUnseen`. -/
theorem ex1aWinCards_subset : ex1aWinCards ⊆ ex1aUnseen := by decide

/-- The claimed outs set of Example 1 has `15` cards. -/
theorem ex1aClaimedWinCards_card : ex1aClaimedWinCards.card = 15 := by decide

/-- All `15` claimed outs of Example 1 lie in `ex1aUnseen`. -/
theorem ex1aClaimedWinCards_subset : ex1aClaimedWinCards ⊆ ex1aUnseen := by decide

private lemma ex1aUnseenList_toFinset : ex1aUnseenList.toFinset = ex1aUnseen := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · have hall : ex1aUnseenList.all (fun y ↦ decide (y ∈ ex1aUnseen)) = true := by decide
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) x (List.mem_toFinset.mp hx))
  · have hnodup : ex1aUnseenList.Nodup := by decide
    rw [List.toFinset_card_of_nodup hnodup, ex1aUnseen_card]
    decide

private lemma mem_ex1aUnseenList {c : Card} (hc : c ∈ ex1aUnseen) : c ∈ ex1aUnseenList :=
  List.mem_toFinset.mp (ex1aUnseenList_toFinset.symm ▸ hc)

private lemma mem_ex1aWinList_iff (c : Card) : c ∈ ex1aWinList ↔ c ∈ ex1aWinCards := by
  decide +revert

private def ex1aCheckCard (c : Card) : Bool :=
  let p1 := bestHandList (sortCards (c :: ex1aP1List))
  let p2 := bestHandList (sortCards (c :: ex1aP2List))
  decide (p2 < p1) == decide (c ∈ ex1aWinList) && decide (p1 ≠ p2)

private lemma ex1a_check_clubs : ex1aUnseenClubs.all ex1aCheckCard = true := by decide

private lemma ex1a_check_diamonds : ex1aUnseenDiamonds.all ex1aCheckCard = true := by decide

private lemma ex1a_check_hearts : ex1aUnseenHearts.all ex1aCheckCard = true := by decide

private lemma ex1a_check_spades : ex1aUnseenSpades.all ex1aCheckCard = true := by decide

private lemma ex1a_check_all : ex1aUnseenList.all ex1aCheckCard = true := by
  simp only [ex1aUnseenList, List.all_append, Bool.and_eq_true, ex1a_check_clubs,
    ex1a_check_diamonds, ex1a_check_hearts, ex1a_check_spades, and_self]

private lemma ex1a_p1_eval {c : Card} (hc : c ∈ ex1aUnseen) :
    bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) = bestHandList (sortCards (c :: ex1aP1List)) := by
  refine bestHand7_eq_bestHandList ?_ ?_
  · have hall : ex1aUnseenList.all (fun x ↦ decide (x ∉ ex1aP1List)) = true := by decide
    have hc_nmem : c ∉ ex1aP1List :=
      decide_eq_true_eq.mp ((List.all_eq_true.mp hall) c (mem_ex1aUnseenList hc))
    exact List.nodup_cons.mpr ⟨hc_nmem, by decide⟩
  · intro x
    have hmem : ∀ y, y ∈ (ex1aP1 ∪ ex1aFlopTurn) ↔ y ∈ ex1aP1List := by decide
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (hx1 | rfl | hx2)
      · exact Or.inr ((hmem x).mp (Finset.mem_union_left _ hx1))
      · exact Or.inl rfl
      · exact Or.inr ((hmem x).mp (Finset.mem_union_right _ hx2))
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_union.mp ((hmem x).mpr hx) with hx1 | hx2
        · exact Or.inl hx1
        · exact Or.inr (Or.inr hx2)

private lemma ex1a_p2_eval {c : Card} (hc : c ∈ ex1aUnseen) :
    bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn) = bestHandList (sortCards (c :: ex1aP2List)) := by
  refine bestHand7_eq_bestHandList ?_ ?_
  · have hall : ex1aUnseenList.all (fun x ↦ decide (x ∉ ex1aP2List)) = true := by decide
    have hc_nmem : c ∉ ex1aP2List :=
      decide_eq_true_eq.mp ((List.all_eq_true.mp hall) c (mem_ex1aUnseenList hc))
    exact List.nodup_cons.mpr ⟨hc_nmem, by decide⟩
  · intro x
    have hmem : ∀ y, y ∈ (ex1aP2 ∪ ex1aFlopTurn) ↔ y ∈ ex1aP2List := by decide
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (hx1 | rfl | hx2)
      · exact Or.inr ((hmem x).mp (Finset.mem_union_left _ hx1))
      · exact Or.inl rfl
      · exact Or.inr ((hmem x).mp (Finset.mem_union_right _ hx2))
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_union.mp ((hmem x).mpr hx) with hx1 | hx2
        · exact Or.inl hx1
        · exact Or.inr (Or.inr hx2)

/-- Exact classification of every unseen river card in Example 1 via `bestHand7`: Player 1 wins
iff `c ∈ ex1aWinCards` (`14` outs), and ties are impossible. -/
theorem ex1a_outcome_iff {c : Card} (hc : c ∈ ex1aUnseen) :
    (bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn) < bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) ↔
      c ∈ ex1aWinCards) ∧
    bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) ≠ bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn) := by
  rw [ex1a_p1_eval hc, ex1a_p2_eval hc]
  have hall := (List.all_eq_true.mp ex1a_check_all) c (mem_ex1aUnseenList hc)
  simp only [ex1aCheckCard, Bool.and_eq_true, beq_iff_eq, decide_eq_decide,
    decide_eq_true_eq] at hall
  exact ⟨hall.1.trans (mem_ex1aWinList_iff c), hall.2⟩

/-- True `bestHand7` outcome counts in Example 1: `14` wins for Player 1, `0` ties, and `30`
losses. -/
theorem ex1a_true_counts :
    (ex1aUnseen.filter fun c ↦
      bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn) <
        bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn)).card = 14 ∧
    (ex1aUnseen.filter fun c ↦
      bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) =
        bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn)).card = 0 ∧
    (ex1aUnseen.filter fun c ↦
      bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) <
        bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn)).card = 30 := by
  have hw : (ex1aUnseen.filter fun c ↦
      bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn) <
        bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn)) = ex1aWinCards := by
    ext c
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, hlt⟩
      exact (ex1a_outcome_iff hc).1.mp hlt
    · intro hcw
      have hc : c ∈ ex1aUnseen := ex1aWinCards_subset hcw
      exact ⟨hc, (ex1a_outcome_iff hc).1.mpr hcw⟩
  have ht : (ex1aUnseen.filter fun c ↦
      bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) =
        bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro c hc
    exact (ex1a_outcome_iff hc).2
  have hl : (ex1aUnseen.filter fun c ↦
      bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) <
        bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn)) = ex1aUnseen \ ex1aWinCards := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hc, hlt⟩
      exact ⟨hc, fun hcw ↦ absurd ((ex1a_outcome_iff hc).1.mpr hcw) (not_lt_of_gt hlt)⟩
    · rintro ⟨hc, hcnw⟩
      have hne := (ex1a_outcome_iff hc).2
      have hnot : ¬ bestHand7 (ex1aP2 ∪ insert c ex1aFlopTurn) <
          bestHand7 (ex1aP1 ∪ insert c ex1aFlopTurn) :=
        fun hlt ↦ hcnw ((ex1a_outcome_iff hc).1.mp hlt)
      exact ⟨hc, lt_of_le_of_ne (not_lt.mp hnot) hne⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]; exact ex1aWinCards_card
  · rw [ht, Finset.card_empty]
  · rw [hl, Finset.card_sdiff_of_subset ex1aWinCards_subset, ex1aUnseen_card, ex1aWinCards_card]

/-- Explicit counterexample to Example 1's `15 outs` claim: on `7♠` (`cardSpade rankSeven`),
Player 1 makes a King-high flush, while Player 2 makes `K-K-K-7-7` full house and wins. -/
theorem ex1a_sevenSpades_counterexample :
    cardSpade rankSeven ∈ ex1aUnseen ∧
    cardSpade rankSeven ∈ ex1aClaimedWinCards ∧
    cardSpade rankSeven ∉ ex1aWinCards ∧
    bestHand7 (ex1aP1 ∪ insert (cardSpade rankSeven) ex1aFlopTurn) =
      ⟨.flush, [11, 10, 9, 8, 5]⟩ ∧
    bestHand7 (ex1aP2 ∪ insert (cardSpade rankSeven) ex1aFlopTurn) =
      ⟨.fullHouse, [11, 5]⟩ ∧
    bestHand7 (ex1aP1 ∪ insert (cardSpade rankSeven) ex1aFlopTurn) <
      bestHand7 (ex1aP2 ∪ insert (cardSpade rankSeven) ex1aFlopTurn) := by
  have hc : cardSpade rankSeven ∈ ex1aUnseen := by
    rw [← ex1aUnseenList_toFinset, List.mem_toFinset]; decide
  have hp1 : bestHand7 (ex1aP1 ∪ insert (cardSpade rankSeven) ex1aFlopTurn) =
      ⟨.flush, [11, 10, 9, 8, 5]⟩ := by
    rw [ex1a_p1_eval hc]; decide
  have hp2 : bestHand7 (ex1aP2 ∪ insert (cardSpade rankSeven) ex1aFlopTurn) =
      ⟨.fullHouse, [11, 5]⟩ := by
    rw [ex1a_p2_eval hc]; decide
  refine ⟨hc, by decide, by decide, hp1, hp2, ?_⟩
  rw [hp1, hp2]
  decide

/-- Actual `bestHand7`-evaluated payoff for Player 1 in Example 1 on `n` runs. -/
noncomputable def ex1aReturn (n : ℕ) (i : Fin n) (ω : RiverSample ex1aUnseen n) : ℝ :=
  let p1 := bestHand7 (ex1aP1 ∪ insert (ω.1 i : Card) ex1aFlopTurn)
  let p2 := bestHand7 (ex1aP2 ∪ insert (ω.1 i : Card) ex1aFlopTurn)
  if p2 < p1 then 1 else if p1 = p2 then 1 / 2 else 0

/-- `ex1aReturn` agrees pointwise with `riverReturn` for the `14` true winning outs. -/
theorem ex1aReturn_eq_riverReturn (n : ℕ) :
    ex1aReturn n = riverReturn ex1aUnseen n ex1aWinCards ∅ := by
  ext i ω
  rw [riverReturn_apply, riverPayoff_apply]
  dsimp only [ex1aReturn]
  have ⟨hwin, hne⟩ := ex1a_outcome_iff (ω.1 i).2
  by_cases hc : (ω.1 i : Card) ∈ ex1aWinCards
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hwin.mpr hc) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hc h)]
  · have hnot : ¬ bestHand7 (ex1aP2 ∪ insert (ω.1 i : Card) ex1aFlopTurn) <
        bestHand7 (ex1aP1 ∪ insert (ω.1 i : Card) ex1aFlopTurn) := fun h ↦ hc (hwin.mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hc),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.notMem_empty _))]

/-- Exact Table 1 rational values (`o = 15, t = 0`, `n ∈ {1, 2, 3, 4}`). -/
theorem ex1a_table1_values :
    (∀ n, 1 ≤ n → n ≤ 44 →
      (riverMeasure ex1aUnseen n)[sampleMean (riverReturn ex1aUnseen n ex1aClaimedWinCards ∅)] =
        15 / 44) ∧
    Var[sampleMean (riverReturn ex1aUnseen 1 ex1aClaimedWinCards ∅); riverMeasure ex1aUnseen 1] =
      435 / 1936 ∧
    Var[sampleMean (riverReturn ex1aUnseen 2 ex1aClaimedWinCards ∅); riverMeasure ex1aUnseen 2] =
      9135 / 83248 ∧
    Var[sampleMean (riverReturn ex1aUnseen 3 ex1aClaimedWinCards ∅); riverMeasure ex1aUnseen 3] =
      5945 / 83248 ∧
    Var[sampleMean (riverReturn ex1aUnseen 4 ex1aClaimedWinCards ∅); riverMeasure ex1aUnseen 4] =
      2175 / 41624 := by
  refine ⟨fun n hn1 hn44 ↦ ?_, ?_, ?_, ?_, ?_⟩
  · rw [river_mean_noTies ex1aUnseen ex1aClaimedWinCards ex1aUnseen_card
      ex1aClaimedWinCards_subset hn1 hn44, ex1aClaimedWinCards_card]
    norm_num
  · rw [river_variance_noTies ex1aUnseen ex1aClaimedWinCards ex1aUnseen_card
      ex1aClaimedWinCards_subset (by omega) (by omega), ex1aClaimedWinCards_card]
    norm_num
  · rw [river_variance_noTies ex1aUnseen ex1aClaimedWinCards ex1aUnseen_card
      ex1aClaimedWinCards_subset (by omega) (by omega), ex1aClaimedWinCards_card]
    norm_num
  · rw [river_variance_noTies ex1aUnseen ex1aClaimedWinCards ex1aUnseen_card
      ex1aClaimedWinCards_subset (by omega) (by omega), ex1aClaimedWinCards_card]
    norm_num
  · rw [river_variance_noTies ex1aUnseen ex1aClaimedWinCards ex1aUnseen_card
      ex1aClaimedWinCards_subset (by omega) (by omega), ex1aClaimedWinCards_card]
    norm_num

/-- Six-decimal-place bounds matching Table 1 (`o = 15, t = 0`, `n ∈ {1, 2, 3, 4}`). -/
theorem ex1a_table1_decimals :
    |(15 / 44 : ℝ) - 0.340909| < 5e-7 ∧
    |(435 / 1936 : ℝ) - 0.224690| < 5e-7 ∧
    |Real.sqrt (435 / 1936) - 0.474015| < 5e-7 ∧
    |(9135 / 83248 : ℝ) - 0.109732| < 5e-7 ∧
    |Real.sqrt (9135 / 83248) - 0.331259| < 5e-7 ∧
    |(5945 / 83248 : ℝ) - 0.071413| < 5e-7 ∧
    |Real.sqrt (5945 / 83248) - 0.267232| < 5e-7 ∧
    |(2175 / 41624 : ℝ) - 0.052254| < 5e-7 ∧
    |Real.sqrt (2175 / 41624) - 0.228590| < 5e-7 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · exact sqrt_abs_sub_lt_of_bounds 0.4740146 0.474015 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_abs_sub_lt_of_bounds 0.3312586 0.331259 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_abs_sub_lt_of_bounds 0.267232 0.2672324 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_abs_sub_lt_of_bounds 0.228590 0.2285904 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Repaired Example 1 mean (`7/22`) and variance (`o = 14, t = 0`) on `bestHand7`. -/
theorem ex1a_repaired_mean_variance {n : ℕ} (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (riverMeasure ex1aUnseen n)[sampleMean (ex1aReturn n)] = 7 / 22 ∧
    Var[sampleMean (ex1aReturn n); riverMeasure ex1aUnseen n] =
      (1 / (n : ℝ)) * (105 / 484) * (1 - ((n : ℝ) - 1) / 43) := by
  rw [ex1aReturn_eq_riverReturn,
    river_mean_noTies ex1aUnseen ex1aWinCards ex1aUnseen_card ex1aWinCards_subset hn1 hn44,
    river_variance_noTies ex1aUnseen ex1aWinCards ex1aUnseen_card ex1aWinCards_subset hn1 hn44,
    ex1aWinCards_card]
  constructor
  · norm_num
  · ring

/-- Repaired exact variance values for `n ∈ {1, 2, 3, 4}` in Example 1 (`o = 14, t = 0`). -/
theorem ex1a_repaired_table_values :
    Var[sampleMean (ex1aReturn 1); riverMeasure ex1aUnseen 1] = 105 / 484 ∧
    Var[sampleMean (ex1aReturn 2); riverMeasure ex1aUnseen 2] = 2205 / 20812 ∧
    Var[sampleMean (ex1aReturn 3); riverMeasure ex1aUnseen 3] = 1435 / 20812 ∧
    Var[sampleMean (ex1aReturn 4); riverMeasure ex1aUnseen 4] = 525 / 10406 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [(ex1a_repaired_mean_variance (by omega) (by omega)).2]
    norm_num

end Example1

section Example2

/-- Player 1's hole cards `10♦-10♣` in Example 2. -/
@[expose]
def ex1bP1 : Finset Card := {cardDiamond rankTen, cardClub rankTen}

/-- Player 2's hole cards `K♥-K♦` in Example 2. -/
@[expose]
def ex1bP2 : Finset Card := {cardHeart rankKing, cardDiamond rankKing}

/-- Flop and turn cards `K♠-Q♠-J♠-A♠` in Example 2. -/
@[expose]
def ex1bFlopTurn : Finset Card :=
  {cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack, cardSpade rankAce}

/-- The `44` unseen river cards before the river in Example 2. -/
@[expose]
def ex1bUnseen : Finset Card := standardDeck \ (ex1bP1 ∪ ex1bP2 ∪ ex1bFlopTurn)

/-- The `10` true winning river cards (outs) for Player 2 in Example 2. -/
@[expose]
def ex1bWinCards : Finset Card :=
  {cardClub rankAce, cardDiamond rankAce, cardHeart rankAce, cardClub rankKing,
   cardClub rankQueen, cardDiamond rankQueen, cardHeart rankQueen,
   cardClub rankJack, cardDiamond rankJack, cardHeart rankJack}

/-- The `9` unseen spades claimed as the only tie cards in Example 2 (`10♥` omitted). -/
@[expose]
def ex1bClaimedTieCards : Finset Card :=
  {cardSpade rankTen, cardSpade rankNine, cardSpade rankEight, cardSpade rankSeven,
   cardSpade rankSix, cardSpade rankFive, cardSpade rankFour, cardSpade rankThree,
   cardSpade rankTwo}

/-- The `10` true tie cards in Example 2 (`10♥` plus the `9` unseen spades). -/
@[expose]
def ex1bTieCards : Finset Card := insert (cardHeart rankTen) ex1bClaimedTieCards

private def ex1bP1List : List Card :=
  [cardDiamond rankTen, cardClub rankTen,
   cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack, cardSpade rankAce]

private def ex1bP2List : List Card :=
  [cardHeart rankKing, cardDiamond rankKing,
   cardSpade rankKing, cardSpade rankQueen, cardSpade rankJack, cardSpade rankAce]

private def ex1bWinList : List Card :=
  [cardClub rankAce, cardDiamond rankAce, cardHeart rankAce, cardClub rankKing,
   cardClub rankQueen, cardDiamond rankQueen, cardHeart rankQueen,
   cardClub rankJack, cardDiamond rankJack, cardHeart rankJack]

private def ex1bTieList : List Card :=
  [cardHeart rankTen, cardSpade rankTen, cardSpade rankNine, cardSpade rankEight,
   cardSpade rankSeven, cardSpade rankSix, cardSpade rankFive, cardSpade rankFour,
   cardSpade rankThree, cardSpade rankTwo]

private def ex1bUnseenClubs : List Card :=
  [cardClub rankTwo, cardClub rankThree, cardClub rankFour, cardClub rankFive, cardClub rankSix,
   cardClub rankSeven, cardClub rankEight, cardClub rankNine, cardClub rankJack,
   cardClub rankQueen, cardClub rankKing, cardClub rankAce]

private def ex1bUnseenDiamonds : List Card :=
  [cardDiamond rankTwo, cardDiamond rankThree, cardDiamond rankFour, cardDiamond rankFive,
   cardDiamond rankSix, cardDiamond rankSeven, cardDiamond rankEight, cardDiamond rankNine,
   cardDiamond rankJack, cardDiamond rankQueen, cardDiamond rankAce]

private def ex1bUnseenHearts : List Card :=
  [cardHeart rankTwo, cardHeart rankThree, cardHeart rankFour, cardHeart rankFive,
   cardHeart rankSix, cardHeart rankSeven, cardHeart rankEight, cardHeart rankNine,
   cardHeart rankTen, cardHeart rankJack, cardHeart rankQueen, cardHeart rankAce]

private def ex1bUnseenSpades : List Card :=
  [cardSpade rankTwo, cardSpade rankThree, cardSpade rankFour, cardSpade rankFive,
   cardSpade rankSix, cardSpade rankSeven, cardSpade rankEight, cardSpade rankNine,
   cardSpade rankTen]

private def ex1bUnseenList : List Card :=
  ex1bUnseenClubs ++ ex1bUnseenDiamonds ++ ex1bUnseenHearts ++ ex1bUnseenSpades

/-- There are `44` unseen cards in Example 2. -/
theorem ex1bUnseen_card : ex1bUnseen.card = 44 := by decide

/-- Player 2 has `10` winning outs in Example 2. -/
theorem ex1bWinCards_card : ex1bWinCards.card = 10 := by decide

/-- The claimed tie set in Example 2 has `9` spades. -/
theorem ex1bClaimedTieCards_card : ex1bClaimedTieCards.card = 9 := by decide

/-- There are `10` true tie cards in Example 2. -/
theorem ex1bTieCards_card : ex1bTieCards.card = 10 := by decide

/-- The `10` wins and `9` claimed ties are disjoint inside `ex1bUnseen`. -/
theorem ex1bClaimed_disjoint : Disjoint ex1bWinCards ex1bClaimedTieCards := by decide

/-- The `10` wins and `9` claimed ties are subsets of `ex1bUnseen`. -/
theorem ex1bClaimed_subset : ex1bWinCards ∪ ex1bClaimedTieCards ⊆ ex1bUnseen := by decide

/-- The `10` wins and `10` true ties are disjoint inside `ex1bUnseen`. -/
theorem ex1bTrue_disjoint : Disjoint ex1bWinCards ex1bTieCards := by decide

/-- The `10` wins and `10` true ties are subsets of `ex1bUnseen`. -/
theorem ex1bTrue_subset : ex1bWinCards ∪ ex1bTieCards ⊆ ex1bUnseen := by decide

private lemma ex1bUnseenList_toFinset : ex1bUnseenList.toFinset = ex1bUnseen := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · have hall : ex1bUnseenList.all (fun y ↦ decide (y ∈ ex1bUnseen)) = true := by decide
    exact decide_eq_true_eq.mp ((List.all_eq_true.mp hall) x (List.mem_toFinset.mp hx))
  · have hnodup : ex1bUnseenList.Nodup := by decide
    rw [List.toFinset_card_of_nodup hnodup, ex1bUnseen_card]
    decide

private lemma mem_ex1bUnseenList {c : Card} (hc : c ∈ ex1bUnseen) : c ∈ ex1bUnseenList :=
  List.mem_toFinset.mp (ex1bUnseenList_toFinset.symm ▸ hc)

private lemma mem_ex1bWinList_iff (c : Card) : c ∈ ex1bWinList ↔ c ∈ ex1bWinCards := by
  decide +revert

private lemma mem_ex1bTieList_iff (c : Card) : c ∈ ex1bTieList ↔ c ∈ ex1bTieCards := by
  decide +revert

private def ex1bCheckCard (c : Card) : Bool :=
  let p1 := bestHandList (sortCards (c :: ex1bP1List))
  let p2 := bestHandList (sortCards (c :: ex1bP2List))
  decide (p1 < p2) == decide (c ∈ ex1bWinList) && decide (p1 = p2) == decide (c ∈ ex1bTieList)

private lemma ex1b_check_clubs : ex1bUnseenClubs.all ex1bCheckCard = true := by decide

private lemma ex1b_check_diamonds : ex1bUnseenDiamonds.all ex1bCheckCard = true := by decide

private lemma ex1b_check_hearts : ex1bUnseenHearts.all ex1bCheckCard = true := by decide

private lemma ex1b_check_spades : ex1bUnseenSpades.all ex1bCheckCard = true := by decide

private lemma ex1b_check_all : ex1bUnseenList.all ex1bCheckCard = true := by
  simp only [ex1bUnseenList, List.all_append, Bool.and_eq_true, ex1b_check_clubs,
    ex1b_check_diamonds, ex1b_check_hearts, ex1b_check_spades, and_self]

private lemma ex1b_p1_eval {c : Card} (hc : c ∈ ex1bUnseen) :
    bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) = bestHandList (sortCards (c :: ex1bP1List)) := by
  refine bestHand7_eq_bestHandList ?_ ?_
  · have hall : ex1bUnseenList.all (fun x ↦ decide (x ∉ ex1bP1List)) = true := by decide
    have hc_nmem : c ∉ ex1bP1List :=
      decide_eq_true_eq.mp ((List.all_eq_true.mp hall) c (mem_ex1bUnseenList hc))
    exact List.nodup_cons.mpr ⟨hc_nmem, by decide⟩
  · intro x
    have hmem : ∀ y, y ∈ (ex1bP1 ∪ ex1bFlopTurn) ↔ y ∈ ex1bP1List := by decide
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (hx1 | rfl | hx2)
      · exact Or.inr ((hmem x).mp (Finset.mem_union_left _ hx1))
      · exact Or.inl rfl
      · exact Or.inr ((hmem x).mp (Finset.mem_union_right _ hx2))
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_union.mp ((hmem x).mpr hx) with hx1 | hx2
        · exact Or.inl hx1
        · exact Or.inr (Or.inr hx2)

private lemma ex1b_p2_eval {c : Card} (hc : c ∈ ex1bUnseen) :
    bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) = bestHandList (sortCards (c :: ex1bP2List)) := by
  refine bestHand7_eq_bestHandList ?_ ?_
  · have hall : ex1bUnseenList.all (fun x ↦ decide (x ∉ ex1bP2List)) = true := by decide
    have hc_nmem : c ∉ ex1bP2List :=
      decide_eq_true_eq.mp ((List.all_eq_true.mp hall) c (mem_ex1bUnseenList hc))
    exact List.nodup_cons.mpr ⟨hc_nmem, by decide⟩
  · intro x
    have hmem : ∀ y, y ∈ (ex1bP2 ∪ ex1bFlopTurn) ↔ y ∈ ex1bP2List := by decide
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (hx1 | rfl | hx2)
      · exact Or.inr ((hmem x).mp (Finset.mem_union_left _ hx1))
      · exact Or.inl rfl
      · exact Or.inr ((hmem x).mp (Finset.mem_union_right _ hx2))
    · rintro (rfl | hx)
      · exact Or.inr (Or.inl rfl)
      · rcases Finset.mem_union.mp ((hmem x).mpr hx) with hx1 | hx2
        · exact Or.inl hx1
        · exact Or.inr (Or.inr hx2)

/-- Exact classification of every unseen river card in Example 2 via `bestHand7`: Player 2 wins
iff `c ∈ ex1bWinCards` (`10` cards) and ties iff `c ∈ ex1bTieCards` (`10` cards). -/
theorem ex1b_outcome_iff {c : Card} (hc : c ∈ ex1bUnseen) :
    (bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) < bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) ↔
      c ∈ ex1bWinCards) ∧
    (bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) = bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) ↔
      c ∈ ex1bTieCards) := by
  rw [ex1b_p1_eval hc, ex1b_p2_eval hc]
  have hall := (List.all_eq_true.mp ex1b_check_all) c (mem_ex1bUnseenList hc)
  simp only [ex1bCheckCard, Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hall
  exact ⟨hall.1.trans (mem_ex1bWinList_iff c), hall.2.trans (mem_ex1bTieList_iff c)⟩

/-- True `bestHand7` outcome counts for Player 2 in Example 2: `10` wins, `10` ties, and `24`
losses. -/
theorem ex1b_true_counts :
    (ex1bUnseen.filter fun c ↦
      bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) <
        bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn)).card = 10 ∧
    (ex1bUnseen.filter fun c ↦
      bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) =
        bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn)).card = 10 ∧
    (ex1bUnseen.filter fun c ↦
      bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) <
        bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn)).card = 24 := by
  have hw : (ex1bUnseen.filter fun c ↦
      bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) <
        bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn)) = ex1bWinCards := by
    ext c; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, hlt⟩; exact (ex1b_outcome_iff hc).1.mp hlt
    · intro hcw; exact ⟨ex1bTrue_subset (Finset.mem_union_left _ hcw),
        (ex1b_outcome_iff (ex1bTrue_subset (Finset.mem_union_left _ hcw))).1.mpr hcw⟩
  have ht : (ex1bUnseen.filter fun c ↦
      bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) =
        bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn)) = ex1bTieCards := by
    ext c; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hc, heq⟩; exact (ex1b_outcome_iff hc).2.mp heq
    · intro hct; exact ⟨ex1bTrue_subset (Finset.mem_union_right _ hct),
        (ex1b_outcome_iff (ex1bTrue_subset (Finset.mem_union_right _ hct))).2.mpr hct⟩
  have hl : (ex1bUnseen.filter fun c ↦
      bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) <
        bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn)) =
      ex1bUnseen \ (ex1bWinCards ∪ ex1bTieCards) := by
    ext c; simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hc, hlt⟩
      refine ⟨hc, ?_⟩
      rintro (hcw | hct)
      · exact absurd ((ex1b_outcome_iff hc).1.mpr hcw) (not_lt_of_gt hlt)
      · exact absurd ((ex1b_outcome_iff hc).2.mpr hct) (ne_of_gt hlt)
    · rintro ⟨hc, hcn⟩
      have hnwin : ¬ bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) <
          bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) :=
        fun h ↦ hcn (Or.inl ((ex1b_outcome_iff hc).1.mp h))
      have hntie : bestHand7 (ex1bP1 ∪ insert c ex1bFlopTurn) ≠
          bestHand7 (ex1bP2 ∪ insert c ex1bFlopTurn) :=
        fun h ↦ hcn (Or.inr ((ex1b_outcome_iff hc).2.mp h))
      exact ⟨hc, lt_of_le_of_ne (not_lt.mp hnwin) hntie.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hw]; exact ex1bWinCards_card
  · rw [ht]; exact ex1bTieCards_card
  · rw [hl, Finset.card_sdiff_of_subset ex1bTrue_subset,
      Finset.card_union_of_disjoint ex1bTrue_disjoint, ex1bUnseen_card, ex1bWinCards_card,
      ex1bTieCards_card]

/-- Explicit counterexample to Example 2's `t = 9` claim: on `10♥` (`cardHeart rankTen`), both
players play the Ace-high broadway straight `A-K-Q-J-10` on the board and tie. -/
theorem ex1b_tenHearts_counterexample :
    cardHeart rankTen ∈ ex1bUnseen ∧
    cardHeart rankTen ∉ ex1bClaimedTieCards ∧
    cardHeart rankTen ∈ ex1bTieCards ∧
    bestHand7 (ex1bP1 ∪ insert (cardHeart rankTen) ex1bFlopTurn) = ⟨.straight, [12]⟩ ∧
    bestHand7 (ex1bP2 ∪ insert (cardHeart rankTen) ex1bFlopTurn) = ⟨.straight, [12]⟩ ∧
    bestHand7 (ex1bP1 ∪ insert (cardHeart rankTen) ex1bFlopTurn) =
      bestHand7 (ex1bP2 ∪ insert (cardHeart rankTen) ex1bFlopTurn) := by
  have hc : cardHeart rankTen ∈ ex1bUnseen := by
    rw [← ex1bUnseenList_toFinset, List.mem_toFinset]; decide
  have hp1 : bestHand7 (ex1bP1 ∪ insert (cardHeart rankTen) ex1bFlopTurn) = ⟨.straight, [12]⟩ := by
    rw [ex1b_p1_eval hc]; decide
  have hp2 : bestHand7 (ex1bP2 ∪ insert (cardHeart rankTen) ex1bFlopTurn) = ⟨.straight, [12]⟩ := by
    rw [ex1b_p2_eval hc]; decide
  exact ⟨hc, by decide, by decide, hp1, hp2, hp1.trans hp2.symm⟩

/-- Actual `bestHand7`-evaluated payoff for Player 2 in Example 2 on `n` runs. -/
noncomputable def ex1bReturn (n : ℕ) (i : Fin n) (ω : RiverSample ex1bUnseen n) : ℝ :=
  let p1 := bestHand7 (ex1bP1 ∪ insert (ω.1 i : Card) ex1bFlopTurn)
  let p2 := bestHand7 (ex1bP2 ∪ insert (ω.1 i : Card) ex1bFlopTurn)
  if p1 < p2 then 1 else if p1 = p2 then 1 / 2 else 0

/-- `ex1bReturn` agrees pointwise with `riverReturn` for the `10` wins and `10` true ties. -/
theorem ex1bReturn_eq_riverReturn (n : ℕ) :
    ex1bReturn n = riverReturn ex1bUnseen n ex1bWinCards ex1bTieCards := by
  ext i ω
  rw [riverReturn_apply, riverPayoff_apply]
  dsimp only [ex1bReturn]
  have ⟨hwin, htie⟩ := ex1b_outcome_iff (ω.1 i).2
  by_cases hcw : (ω.1 i : Card) ∈ ex1bWinCards
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hwin.mpr hcw) h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hcw h)]
  · have hnwin : ¬ bestHand7 (ex1bP1 ∪ insert (ω.1 i : Card) ex1bFlopTurn) <
        bestHand7 (ex1bP2 ∪ insert (ω.1 i : Card) ex1bFlopTurn) := fun h ↦ hcw (hwin.mp h)
    by_cases hct : (ω.1 i : Card) ∈ ex1bTieCards
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnwin),
        ite_eq_left_iff.mpr (fun h ↦ absurd (htie.mpr hct) h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcw),
        ite_eq_left_iff.mpr (fun h ↦ absurd hct h)]
    · have hntie : bestHand7 (ex1bP1 ∪ insert (ω.1 i : Card) ex1bFlopTurn) ≠
          bestHand7 (ex1bP2 ∪ insert (ω.1 i : Card) ex1bFlopTurn) := fun h ↦ hct (htie.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnwin),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hntie),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hcw),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hct)]

/-- Paper's claimed mean return in Example 2 (`\eqref{mean-outs10,ties9}`): `29/88` under
`(o, t) = (10, 9)`. -/
theorem ex1b_claimed_mean {n : ℕ} (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (riverMeasure ex1bUnseen n)[
        sampleMean (riverReturn ex1bUnseen n ex1bWinCards ex1bClaimedTieCards)] = 29 / 88 := by
  rw [river_mean_withTies ex1bUnseen ex1bWinCards ex1bClaimedTieCards ex1bUnseen_card
      ex1bClaimed_disjoint ex1bClaimed_subset hn1 hn44,
    ex1bWinCards_card, ex1bClaimedTieCards_card]
  norm_num

/-- Paper's claimed variance formula in Example 2 (`\eqref{var-outs10,ties9}`) under
`(o, t) = (10, 9)`. -/
theorem ex1b_claimed_variance {n : ℕ} (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    Var[sampleMean (riverReturn ex1bUnseen n ex1bWinCards ex1bClaimedTieCards);
        riverMeasure ex1bUnseen n] =
      (1 / (n : ℝ)) * (1315 / 7744) - (1 - 1 / (n : ℝ)) * (1315 / 332992) := by
  rw [river_variance_withTies ex1bUnseen ex1bWinCards ex1bClaimedTieCards ex1bUnseen_card
      ex1bClaimed_disjoint ex1bClaimed_subset hn1 hn44,
    ex1bWinCards_card, ex1bClaimedTieCards_card]
  norm_num; ring

/-- Exact Table 2 rational values (`o = 10, t = 9`, `n ∈ {1, 2, 3, 4}`). -/
theorem ex1b_table2_values :
    Var[sampleMean (riverReturn ex1bUnseen 1 ex1bWinCards ex1bClaimedTieCards);
        riverMeasure ex1bUnseen 1] = 1315 / 7744 ∧
    Var[sampleMean (riverReturn ex1bUnseen 2 ex1bWinCards ex1bClaimedTieCards);
        riverMeasure ex1bUnseen 2] = 27615 / 332992 ∧
    Var[sampleMean (riverReturn ex1bUnseen 3 ex1bWinCards ex1bClaimedTieCards);
        riverMeasure ex1bUnseen 3] = 53915 / 998976 ∧
    Var[sampleMean (riverReturn ex1bUnseen 4 ex1bWinCards ex1bClaimedTieCards);
        riverMeasure ex1bUnseen 4] = 6575 / 166496 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [ex1b_claimed_variance (by omega) (by omega)]
    norm_num

/-- Six-decimal-place bounds matching Table 2 (`o = 10, t = 9`, `n ∈ {1, 2, 3, 4}`). -/
theorem ex1b_table2_decimals :
    |(29 / 88 : ℝ) - 0.329545| < 5e-7 ∧
    |(1315 / 7744 : ℝ) - 0.169809| < 5e-7 ∧
    |Real.sqrt (1315 / 7744) - 0.412079| < 5e-7 ∧
    |(27615 / 332992 : ℝ) - 0.082930| < 5e-7 ∧
    |Real.sqrt (27615 / 332992) - 0.287976| < 5e-7 ∧
    |(53915 / 998976 : ℝ) - 0.053970| < 5e-7 ∧
    |Real.sqrt (53915 / 998976) - 0.232315| < 5e-7 ∧
    |(6575 / 166496 : ℝ) - 0.039490| < 5e-7 ∧
    |Real.sqrt (6575 / 166496) - 0.198722| < 5e-7 := by
  refine ⟨by norm_num, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_, by norm_num, ?_⟩
  · exact sqrt_abs_sub_lt_of_bounds 0.4120786 0.412079 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_abs_sub_lt_of_bounds 0.2879755 0.287976 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_abs_sub_lt_of_bounds 0.232315 0.2323154 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_abs_sub_lt_of_bounds 0.198722 0.1987224 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Repaired Example 2 mean (`15/44`) and variance (`o = 10, t = 10`) on `bestHand7`. -/
theorem ex1b_repaired_mean_variance {n : ℕ} (hn1 : 1 ≤ n) (hn44 : n ≤ 44) :
    (riverMeasure ex1bUnseen n)[sampleMean (ex1bReturn n)] = 15 / 44 ∧
    Var[sampleMean (ex1bReturn n); riverMeasure ex1bUnseen n] =
      (1 / (n : ℝ)) * (325 / 1936) - (1 - 1 / (n : ℝ)) * (325 / 83248) := by
  rw [ex1bReturn_eq_riverReturn,
    river_mean_withTies ex1bUnseen ex1bWinCards ex1bTieCards ex1bUnseen_card
      ex1bTrue_disjoint ex1bTrue_subset hn1 hn44,
    river_variance_withTies ex1bUnseen ex1bWinCards ex1bTieCards ex1bUnseen_card
      ex1bTrue_disjoint ex1bTrue_subset hn1 hn44,
    ex1bWinCards_card, ex1bTieCards_card]
  constructor
  · norm_num
  · norm_num; ring

/-- Repaired exact variance values for `n ∈ {1, 2, 3, 4}` in Example 2 (`o = 10, t = 10`). -/
theorem ex1b_repaired_table_values :
    Var[sampleMean (ex1bReturn 1); riverMeasure ex1bUnseen 1] = 325 / 1936 ∧
    Var[sampleMean (ex1bReturn 2); riverMeasure ex1bUnseen 2] = 6825 / 83248 ∧
    Var[sampleMean (ex1bReturn 3); riverMeasure ex1bUnseen 3] = 13325 / 249744 ∧
    Var[sampleMean (ex1bReturn 4); riverMeasure ex1bUnseen 4] = 1625 / 41624 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [(ex1b_repaired_mean_variance (by omega) (by omega)).2]
    norm_num

end Example2

end Papers.arxiv_2409_03607
