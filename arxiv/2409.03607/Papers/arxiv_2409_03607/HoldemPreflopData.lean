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

public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2409_03607.PokerHands
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import TauCeti.Data.Nat.Choose.Vandermonde

/-!
# Combinatorial and Numerical Data for Preflop A♦A♣ vs. A♠A♥

This supporting module supplies the deck setup, suit-count simplex, concrete club straight-flush
board evaluations on `bestHand7`, Vandermonde-reduced hypergeometric sums for `\eqref{Rdist}` and
`\eqref{jointdist}`, and exact rational inequalities for Table 5 in Section 2.3
(Example 4) of `arXiv:2409.03607`.

## Main declarations

- `ex5P1`, `ex5P2`, `ex5Rem48`: the two hands `A♦-A♣` and `A♠-A♥` and the remaining 48 cards.
- `suitCounts`, `suitCap`, `suitSimplex`, `suitSimplex_card`: suit-count map and 56-element simplex.
- `clubStraightBoard`, `bestHand7_clubStraightBoard_tie_of_lt_seven`,
  `bestHand7_clubStraightBoard_seven_lt`: the 7 non-King-high club straight-flush boards that tie
  and the King-high board that wins for Player 1.
- `suitWeightNat`, `winCount`, `sum_suitSimplex_pair_ge_four`: Vandermonde reductions for
  `\eqref{Rdist}` and `\eqref{jointdist}` plus Table 5 variance and standard-deviation bounds.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2409_03607

open Finset

/-! ### Hands, Remaining 48-Card Deck, and Suit-Count Simplex -/

/-- Player 1's hole cards in Example 4: `A♦-A♣`. -/
def ex5P1 : Finset Card :=
  {cardDiamond rankAce, cardClub rankAce}

theorem ex5P1_def : ex5P1 = {cardDiamond rankAce, cardClub rankAce} := by rfl

/-- Player 2's hole cards in Example 4: `A♠-A♥`. -/
def ex5P2 : Finset Card :=
  {cardSpade rankAce, cardHeart rankAce}

theorem ex5P2_def : ex5P2 = {cardSpade rankAce, cardHeart rankAce} := by rfl

/-- The 48 unseen cards remaining after dealing `A♦-A♣` and `A♠-A♥`. -/
def ex5Rem48 : Finset Card :=
  standardDeck \ (ex5P1 ∪ ex5P2)

theorem ex5Rem48_def : ex5Rem48 = standardDeck \ (ex5P1 ∪ ex5P2) := by rfl

theorem ex5P1_card : ex5P1.card = 2 := by decide

theorem ex5P2_card : ex5P2.card = 2 := by decide

theorem disjoint_ex5P1_ex5P2 : Disjoint ex5P1 ex5P2 := by decide

@[simp]
theorem mem_ex5Rem48_iff (c : Card) : c ∈ ex5Rem48 ↔ c.2 ≠ rankAce := by
  rcases c with ⟨s, r⟩
  have huniv : (s, r) ∈ standardDeck := Finset.mem_univ (s, r)
  simp only [ex5Rem48, ex5P1, ex5P2, mem_sdiff, huniv, true_and, mem_union,
    mem_insert, mem_singleton, Prod.mk.injEq, ne_eq]
  fin_cases r <;> cases s <;> decide

theorem ex5Rem48_card : ex5Rem48.card = 48 := by
  have hsub : ex5P1 ∪ ex5P2 ⊆ standardDeck := subset_univ _
  have hu : (ex5P1 ∪ ex5P2).card = 4 := by
    rw [card_union_of_disjoint disjoint_ex5P1_ex5P2, ex5P1_card, ex5P2_card]
  rw [ex5Rem48_def, card_sdiff_of_subset hsub, standardDeck_card, hu]

theorem ex5Rem48_suit_card (s : Suit) : (ex5Rem48.filter (fun c => c.1 = s)).card = 12 := by
  cases s <;> decide

/-- The number of clubs, diamonds, hearts, and spades on a board `b : Finset Card`. -/
def suitCounts (b : Finset Card) : Fin 4 → ℕ :=
  fun i => (b.filter (fun c => c.1 = suitEquivFin4.symm i)).card

@[simp]
theorem suitCounts_apply (b : Finset Card) (i : Fin 4) :
    suitCounts b i = (b.filter (fun c => c.1 = suitEquivFin4.symm i)).card := by
  rfl

/-- Number of cards of each suit in a subset `S : Finset Card` of the deck. -/
def suitCap (S : Finset Card) (i : Fin 4) : ℕ :=
  (S.filter (fun c => c.1 = suitEquivFin4.symm i)).card

@[simp]
theorem suitCap_apply (S : Finset Card) (i : Fin 4) :
    suitCap S i = (S.filter (fun c => c.1 = suitEquivFin4.symm i)).card := by
  rfl

theorem suitCap_ex5Rem48 (i : Fin 4) : suitCap ex5Rem48 i = 12 :=
  ex5Rem48_suit_card (suitEquivFin4.symm i)

/-- The simplex `D` of 4-tuples `(i, j, k, l)` of nonnegative integers summing to `5`. -/
def suitSimplex : Finset (Fin 4 → ℕ) :=
  Finset.piAntidiag Finset.univ 5

theorem suitSimplex_def : suitSimplex = Finset.piAntidiag Finset.univ 5 := by rfl

@[simp]
theorem mem_suitSimplex_iff (t : Fin 4 → ℕ) : t ∈ suitSimplex ↔ ∑ i : Fin 4, t i = 5 := by
  simp [suitSimplex]

theorem suitSimplex_card : suitSimplex.card = 56 ∧ suitSimplex.card = Nat.choose 8 3 := by
  have h1 : suitSimplex.card = Nat.choose 8 3 := by
    rw [suitSimplex, ← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ,
      Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
    exact show Nat.choose (4 + 5 - 1) 5 = Nat.choose 8 3 by decide
  exact ⟨h1.trans (by decide), h1⟩

/-! ### Concrete Club Straight-Flush Boards and `bestHand7` Verification -/

/-- The eight 5-card club straight-flush boards `k .. k+4` (`k = 0` is `2♣..6♣`, `k = 7` is
`9♣..K♣`) lying inside `ex5Rem48`. -/
def clubStraightBoard (k : Fin 8) : Finset Card :=
  {cardClub ⟨k.val, by omega⟩, cardClub ⟨k.val + 1, by omega⟩,
   cardClub ⟨k.val + 2, by omega⟩, cardClub ⟨k.val + 3, by omega⟩,
   cardClub ⟨k.val + 4, by omega⟩}

theorem clubStraightBoard_def (k : Fin 8) :
    clubStraightBoard k =
      {cardClub ⟨k.val, by omega⟩, cardClub ⟨k.val + 1, by omega⟩,
       cardClub ⟨k.val + 2, by omega⟩, cardClub ⟨k.val + 3, by omega⟩,
       cardClub ⟨k.val + 4, by omega⟩} := by
  rfl

private def clubStraightList (k : Fin 8) : List Card :=
  [cardClub ⟨k.val, by omega⟩, cardClub ⟨k.val + 1, by omega⟩,
   cardClub ⟨k.val + 2, by omega⟩, cardClub ⟨k.val + 3, by omega⟩,
   cardClub ⟨k.val + 4, by omega⟩]

private def p1ClubStraightList (k : Fin 8) : List Card :=
  clubStraightList k ++ [cardClub rankAce, cardDiamond rankAce]

private def p2ClubStraightList (k : Fin 8) : List Card :=
  clubStraightList k ++ [cardHeart rankAce, cardSpade rankAce]

private lemma bestHand7_of_sublist_bound (h₇ : Finset Card) (l₇ : List Card) (b₅ : Finset Card)
    (l₅ : List Card) (hb₅ : b₅ ∈ h₇.powersetCard 5) (hbVal : b₅.val = ↑l₅)
    (hNodup : l₇.Nodup) (hPair : l₇.Pairwise cardLe)
    (hMem : ∀ x ∈ h₇, x ∈ l₇) (hMax : ∀ l' ∈ l₇.sublistsLen 5, evalHandList l' ≤ evalHandList l₅) :
    bestHand7 h₇ = evalHand5 b₅ := by
  apply le_antisymm
  · refine Finset.sup_le fun s hs => ?_
    rcases Finset.mem_powersetCard.mp hs with ⟨hsSub, hsCard⟩
    let l := s.sort cardLe
    have hl : s.val = ↑l := (Finset.sort_eq s cardLe).symm
    rw [evalHand5_eq_evalHandList hl, evalHand5_eq_evalHandList hbVal]
    have hsubList : l.Sublist l₇ :=
      pairwise_sublist_of_subset (Finset.sort_nodup s cardLe) hNodup
        (Finset.pairwise_sort s cardLe) hPair fun x hx =>
        hMem x (hsSub ((Finset.mem_sort cardLe).mp hx))
    exact hMax l (List.mem_sublistsLen.mpr ⟨hsubList, by simp [l, hsCard]⟩)
  · exact evalHand5_le_bestHand7 hb₅

theorem mem_powersetCard_clubStraightBoard (k : Fin 8) :
    clubStraightBoard k ∈ ex5Rem48.powersetCard 5 := by
  refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
  · fin_cases k <;> decide
  · fin_cases k <;> decide

theorem suitCounts_clubStraightBoard_zero (k : Fin 8) :
    suitCounts (clubStraightBoard k) 0 = 5 := by
  fin_cases k <;> decide

theorem evalHand5_clubStraightBoard (k : Fin 8) :
    evalHand5 (clubStraightBoard k) = ⟨.straightFlush, [k.val + 4]⟩ := by
  rw [evalHand5_eq_evalHandList (l := clubStraightList k) (by fin_cases k <;> decide)]
  fin_cases k <;> decide

theorem bestHand7_ex5P2_clubStraightBoard (k : Fin 8) :
    bestHand7 (ex5P2 ∪ clubStraightBoard k) = ⟨.straightFlush, [k.val + 4]⟩ := by
  rw [← evalHand5_clubStraightBoard k]
  refine bestHand7_of_sublist_bound _ (p2ClubStraightList k) _ (clubStraightList k)
    ?_ ?_ ?_ ?_ ?_ ?_
  · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · fin_cases k <;> decide
    · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide

theorem bestHand7_ex5P1_clubStraightBoard_lt_seven (k : Fin 7) :
    bestHand7 (ex5P1 ∪ clubStraightBoard k.castSucc) = ⟨.straightFlush, [k.val + 4]⟩ := by
  have hk := evalHand5_clubStraightBoard k.castSucc
  simp only [Fin.val_castSucc] at hk
  rw [← hk]
  refine bestHand7_of_sublist_bound _ (p1ClubStraightList k.castSucc) _
    (clubStraightList k.castSucc) ?_ ?_ ?_ ?_ ?_ ?_
  · refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · fin_cases k <;> decide
    · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide
  · fin_cases k <;> decide

/-- Every non-King-high club straight-flush board (`6-2` through `Q-8`) yields a tie between
Player 1 (`A♦-A♣`) and Player 2 (`A♠-A♥`), despite having 5 clubs on the board. -/
theorem bestHand7_clubStraightBoard_tie_of_lt_seven (k : Fin 7) :
    bestHand7 (ex5P1 ∪ clubStraightBoard k.castSucc) =
      bestHand7 (ex5P2 ∪ clubStraightBoard k.castSucc) := by
  rw [bestHand7_ex5P1_clubStraightBoard_lt_seven k, bestHand7_ex5P2_clubStraightBoard]
  rfl

/-- On the King-high club straight-flush board (`K♣-Q♣-J♣-10♣-9♣`), Player 1 makes a royal flush
and strictly beats Player 2. -/
theorem bestHand7_clubStraightBoard_seven_lt :
    bestHand7 (ex5P2 ∪ clubStraightBoard 7) < bestHand7 (ex5P1 ∪ clubStraightBoard 7) := by
  have h1 : evalHand5 {cardClub rankAce, cardClub rankKing, cardClub rankQueen,
      cardClub rankJack, cardClub rankTen} ≤ bestHand7 (ex5P1 ∪ clubStraightBoard 7) :=
    evalHand5_le_bestHand7 (by decide)
  have he : evalHand5 {cardClub rankAce, cardClub rankKing, cardClub rankQueen,
      cardClub rankJack, cardClub rankTen} = ⟨.straightFlush, [12]⟩ :=
    (evalHand5_eq_evalHandList
      (l := [cardClub rankAce, cardClub rankKing, cardClub rankQueen,
        cardClub rankJack, cardClub rankTen]) (by decide)).trans (by decide)
  rw [bestHand7_ex5P2_clubStraightBoard 7]
  rw [he] at h1
  exact lt_of_lt_of_le (by decide) h1

/-! ### Vandermonde Reduction for `\eqref{Rdist}` and `\eqref{jointdist}` -/

/-- Unnormalized hypergeometric weight `∏ i, choose (K i) (t i)`. -/
def suitWeightNat (K t : Fin 4 → ℕ) : ℕ :=
  ∏ i : Fin 4, (K i).choose (t i)

theorem suitWeightNat_def (K t : Fin 4 → ℕ) :
    suitWeightNat K t = ∏ i : Fin 4, (K i).choose (t i) := by
  rfl

/-- Exact Vandermonde closed form `choose a 4 * (N - a) + choose a 5` for the sum over
`suitSimplex` where coordinate `a` is at least `4`. -/
def winCount (N a : ℕ) : ℕ :=
  a.choose 4 * (N - a) + a.choose 5

theorem winCount_def (N a : ℕ) : winCount N a = a.choose 4 * (N - a) + a.choose 5 := by
  rfl

lemma sum_suitSimplex_suitWeightNat (K : Fin 4 → ℕ) :
    (∑ t ∈ suitSimplex, suitWeightNat K t) = (∑ i : Fin 4, K i).choose 5 := by
  simpa [suitSimplex, suitWeightNat] using
    Finset.sum_piAntidiag_prod_choose (Finset.univ : Finset (Fin 4)) K 5

lemma sum_suitSimplex_ge_four (K : Fin 4 → ℕ) (a : Fin 4) :
    (∑ t ∈ suitSimplex with 4 ≤ t a, suitWeightNat K t) =
      winCount (∑ i : Fin 4, K i) (K a) := by
  have hsplit : (suitSimplex.filter (fun t => 4 ≤ t a)) =
      (suitSimplex.filter (fun t => t a = 4)) ∪ (suitSimplex.filter (fun t => t a = 5)) := by
    ext t
    simp only [mem_filter, mem_union, mem_suitSimplex_iff]
    constructor
    · rintro ⟨ht, h4⟩
      have hle : t a ≤ ∑ i : Fin 4, t i := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      omega
    · rintro (⟨ht, h4⟩ | ⟨ht, h5⟩) <;> exact ⟨ht, by omega⟩
  have hdisj : Disjoint (suitSimplex.filter (fun t => t a = 4))
      (suitSimplex.filter (fun t => t a = 5)) := by
    rw [disjoint_left]
    intro t ht4 ht5
    simp only [mem_filter] at ht4 ht5
    omega
  rw [hsplit, sum_union hdisj]
  have h4 := Finset.sum_filter_piAntidiag_prod_choose (mem_univ a) K 5 4
  have h5 := Finset.sum_filter_piAntidiag_prod_choose (mem_univ a) K 5 5
  simp only [show (4 : ℕ) ≤ 5 by omega, show (5 : ℕ) ≤ 5 by omega, ↓reduceIte,
    Nat.sub_self, Nat.choose_zero_right, mul_one] at h4 h5
  rw [show (5 - 4 : ℕ) = 1 by omega, Nat.choose_one_right] at h4
  have herase : ∑ j ∈ (univ : Finset (Fin 4)).erase a, K j = (∑ i : Fin 4, K i) - K a := by
    have ha := Finset.add_sum_erase (univ : Finset (Fin 4)) K (mem_univ a)
    omega
  rw [herase] at h4
  change (∑ t ∈ suitSimplex with t a = 4, suitWeightNat K t) +
      (∑ t ∈ suitSimplex with t a = 5, suitWeightNat K t) = _
  simp only [suitSimplex, suitWeightNat] at h4 h5 ⊢
  rw [h4, h5, winCount_def]

lemma sum_suitSimplex_pair_ge_four (K : Fin 4 → ℕ) {a b : Fin 4} (hab : a ≠ b) :
    (∑ t ∈ suitSimplex with (4 ≤ t a ∨ 4 ≤ t b), suitWeightNat K t) =
      winCount (∑ i : Fin 4, K i) (K a) + winCount (∑ i : Fin 4, K i) (K b) := by
  have hsplit : (suitSimplex.filter (fun t => 4 ≤ t a ∨ 4 ≤ t b)) =
      (suitSimplex.filter (fun t => 4 ≤ t a)) ∪ (suitSimplex.filter (fun t => 4 ≤ t b)) := by
    ext t
    simp only [mem_filter, mem_union]
    tauto
  have hdisj : Disjoint (suitSimplex.filter (fun t => 4 ≤ t a))
      (suitSimplex.filter (fun t => 4 ≤ t b)) := by
    rw [disjoint_left]
    intro t hta htb
    simp only [mem_filter, mem_suitSimplex_iff] at hta htb
    have hsum : t a + t b ≤ ∑ i : Fin 4, t i :=
      add_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a) (mem_univ b) hab
    omega
  rw [hsplit, sum_union hdisj, sum_suitSimplex_ge_four, sum_suitSimplex_ge_four]

private lemma sum_ge_four_decomp (a : Fin 4) (f : (Fin 4 → ℕ) → ℕ) :
    (∑ t ∈ suitSimplex with 4 ≤ t a, f t) =
      f (fun i => if i = a then 5 else 0) +
        ∑ e ∈ (univ : Finset (Fin 4)).erase a,
          f (fun i => if i = a then 4 else if i = e then 1 else 0) := by
  let top : Fin 4 → ℕ := fun i => if i = a then 5 else 0
  let four : Fin 4 → Fin 4 → ℕ := fun b i => if i = a then 4 else if i = b then 1 else 0
  have hpart : (suitSimplex.filter (fun t => 4 ≤ t a)) =
      insert top ((univ.erase a).image four) := by
    ext t
    simp only [mem_filter, mem_suitSimplex_iff, mem_insert, mem_image, mem_erase, mem_univ,
      and_true]
    constructor
    · rintro ⟨ht, h4⟩
      rcases Nat.eq_or_lt_of_le h4 with h4' | h5'
      · right
        have hs' : ∑ i ∈ univ.erase a, t i = 1 := by
          have := Finset.add_sum_erase (univ : Finset (Fin 4)) t (mem_univ a)
          omega
        have h_ex : ∃ b ∈ univ.erase a, t b = 1 := by
          by_contra hnone
          push Not at hnone
          have hzero : ∑ i ∈ univ.erase a, t i = 0 := by
            refine sum_eq_zero fun i hi => ?_
            have hle : t i ≤ 1 := by
              have := single_le_sum (f := t) (fun _ _ => Nat.zero_le _) hi
              omega
            have hne := hnone i hi
            omega
          omega
        rcases h_ex with ⟨b, hba, htb⟩
        refine ⟨b, (mem_erase.mp hba).1, ?_⟩
        ext i
        simp only [four]
        by_cases hia : i = a
        · subst hia; simp [← h4']
        · by_cases hib : i = b
          · subst hib; simp [hia, htb]
          · simp only [hia, ↓reduceIte, hib]
            have h2 : t b + t i ≤ ∑ j ∈ univ.erase a, t j :=
              add_le_sum (fun _ _ => Nat.zero_le _) hba (mem_erase.mpr ⟨hia, mem_univ i⟩)
                (Ne.symm hib)
            omega
      · left
        have hta5 : t a = 5 := by
          have := single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (mem_univ a)
          omega
        ext i
        simp only [top]
        by_cases hia : i = a
        · subst hia; simp [hta5]
        · simp only [hia, ↓reduceIte]
          have h2 : t a + t i ≤ ∑ j : Fin 4, t j :=
            add_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a) (mem_univ i) (Ne.symm hia)
          omega
    · rintro (rfl | ⟨b, hba, rfl⟩)
      · refine ⟨?_, by simp [top]⟩
        rw [← Finset.add_sum_erase (univ : Finset (Fin 4)) top (mem_univ a)]
        have hz : ∑ i ∈ (univ : Finset (Fin 4)).erase a, top i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          simp [top, (mem_erase.mp hi).1]
        simp [top, hz]
      · refine ⟨?_, by simp [four]⟩
        have hba' : b ∈ (univ : Finset (Fin 4)).erase a := mem_erase.mpr ⟨hba, mem_univ b⟩
        rw [← Finset.add_sum_erase (univ : Finset (Fin 4)) _ (mem_univ a),
          ← Finset.add_sum_erase ((univ : Finset (Fin 4)).erase a) _ hba']
        have hz : ∑ i ∈ ((univ : Finset (Fin 4)).erase a).erase b, four b i = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hib : i ≠ b := (mem_erase.mp hi).1
          have hia : i ≠ a := (mem_erase.mp (mem_erase.mp hi).2).1
          simp [four, hia, hib]
        simp [four, hba, hz]
  have hnotmem : top ∉ (univ.erase a).image four := by
    simp only [mem_image, mem_erase, mem_univ, and_true, not_exists, not_and]
    intro b _ heq
    have := congr_fun heq a
    simp [top, four] at this
  have hinj : Set.InjOn four (univ.erase a) := by
    intro b₁ hb₁ b₂ hb₂ heq
    have h1 := congr_fun heq b₁
    have h2 : b₁ ≠ a := (mem_erase.mp hb₁).1
    by_contra hne
    simp [four, h2, hne] at h1
  rw [hpart, sum_insert hnotmem, sum_image (fun x hx y hy h => hinj hx hy h)]

lemma sum_pair_ge_four_decomp {a b : Fin 4} (hab : a ≠ b) (f : (Fin 4 → ℕ) → ℕ) :
    (∑ t ∈ suitSimplex with (4 ≤ t a ∨ 4 ≤ t b), f t) =
      (f (fun i => if i = a then 5 else 0) +
        ∑ e ∈ (univ : Finset (Fin 4)).erase a,
          f (fun i => if i = a then 4 else if i = e then 1 else 0)) +
        (f (fun i => if i = b then 5 else 0) +
          ∑ e ∈ (univ : Finset (Fin 4)).erase b,
            f (fun i => if i = b then 4 else if i = e then 1 else 0)) := by
  have hsplit : (suitSimplex.filter (fun t => 4 ≤ t a ∨ 4 ≤ t b)) =
      (suitSimplex.filter (fun t => 4 ≤ t a)) ∪ (suitSimplex.filter (fun t => 4 ≤ t b)) := by
    ext t
    simp only [mem_filter, mem_union]
    tauto
  have hdisj : Disjoint (suitSimplex.filter (fun t => 4 ≤ t a))
      (suitSimplex.filter (fun t => 4 ≤ t b)) := by
    rw [disjoint_left]
    intro t hta htb
    simp only [mem_filter, mem_suitSimplex_iff] at hta htb
    have hsum : t a + t b ≤ ∑ i : Fin 4, t i :=
      add_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a) (mem_univ b) hab
    omega
  rw [hsplit, sum_union hdisj, sum_ge_four_decomp, sum_ge_four_decomp]

private def kap12 : Fin 4 → ℕ := fun _ => 12

private lemma sum_kap12 : ∑ i : Fin 4, kap12 i = 48 := by decide

private def kapRem (t : Fin 4 → ℕ) : Fin 4 → ℕ := fun i => 12 - t i

private lemma sum_kapRem {t : Fin 4 → ℕ} (ht : t ∈ suitSimplex) :
    ∑ i : Fin 4, kapRem t i = 43 := by
  have hsum : ∑ i : Fin 4, t i = 5 := (mem_suitSimplex_iff t).mp ht
  have hle : ∀ i : Fin 4, t i ≤ 12 := fun i =>
    le_trans (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)) (by omega)
  simp only [kapRem, Fin.sum_univ_four] at hsum hle ⊢
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3
  omega

theorem sum_suitSimplex_p1Win :
    (∑ t ∈ suitSimplex with (4 ≤ t 0 ∨ 4 ≤ t 1), suitWeightNat (fun _ => 12) t) = 37224 := by
  change (∑ t ∈ suitSimplex with (4 ≤ t 0 ∨ 4 ≤ t 1), suitWeightNat kap12 t) = 37224
  rw [sum_suitSimplex_pair_ge_four kap12 (by decide), sum_kap12]
  decide

theorem sum_suitSimplex_p2Win :
    (∑ t ∈ suitSimplex with (4 ≤ t 2 ∨ 4 ≤ t 3), suitWeightNat (fun _ => 12) t) = 37224 := by
  change (∑ t ∈ suitSimplex with (4 ≤ t 2 ∨ 4 ≤ t 3), suitWeightNat kap12 t) = 37224
  rw [sum_suitSimplex_pair_ge_four kap12 (by decide), sum_kap12]
  decide

theorem sum_suitSimplex_tie :
    (∑ t ∈ suitSimplex with (∀ i : Fin 4, t i ≤ 3), suitWeightNat (fun _ => 12) t) =
      1637856 := by
  have htot := sum_suitSimplex_suitWeightNat kap12
  rw [sum_kap12] at htot
  have hpart1 : suitSimplex =
      (suitSimplex.filter (fun t => 4 ≤ t 0 ∨ 4 ≤ t 1)) ∪
        ((suitSimplex.filter (fun t => ∀ i : Fin 4, t i ≤ 3)) ∪
          (suitSimplex.filter (fun t => 4 ≤ t 2 ∨ 4 ≤ t 3))) := by
    ext t
    simp only [mem_union, mem_filter, mem_suitSimplex_iff]
    constructor
    · intro ht
      by_cases h1 : 4 ≤ t 0 ∨ 4 ≤ t 1
      · exact Or.inl ⟨ht, h1⟩
      · by_cases h2 : 4 ≤ t 2 ∨ 4 ≤ t 3
        · exact Or.inr (Or.inr ⟨ht, h2⟩)
        · refine Or.inr (Or.inl ⟨ht, fun i => ?_⟩)
          fin_cases i <;> dsimp <;> omega
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
  have hd2 : Disjoint (suitSimplex.filter (fun t => ∀ i : Fin 4, t i ≤ 3))
      (suitSimplex.filter (fun t => 4 ≤ t 2 ∨ 4 ≤ t 3)) := by
    rw [disjoint_left]
    intro t ht1 ht2
    simp only [mem_filter] at ht1 ht2
    rcases ht2.2 with h2 | h3
    · have := ht1.2 2; omega
    · have := ht1.2 3; omega
  have hd1 : Disjoint (suitSimplex.filter (fun t => 4 ≤ t 0 ∨ 4 ≤ t 1))
      ((suitSimplex.filter (fun t => ∀ i : Fin 4, t i ≤ 3)) ∪
        (suitSimplex.filter (fun t => 4 ≤ t 2 ∨ 4 ≤ t 3))) := by
    rw [disjoint_left]
    intro t ht1 ht2
    simp only [mem_union, mem_filter, mem_suitSimplex_iff] at ht1 ht2
    rcases ht2 with ⟨_, ht2⟩ | ⟨_, ht2⟩
    · rcases ht1.2 with h0 | h1
      · have := ht2 0; omega
      · have := ht2 1; omega
    · have hsum : t 0 + t 1 + t 2 + t 3 = 5 := by simpa [Fin.sum_univ_four] using ht1.1
      omega
  have hsum := congrArg (Finset.sum · (suitWeightNat kap12)) hpart1
  rw [sum_union hd1, sum_union hd2, htot] at hsum
  have hw1 : (∑ t ∈ suitSimplex with (4 ≤ t 0 ∨ 4 ≤ t 1), suitWeightNat kap12 t) = 37224 :=
    sum_suitSimplex_p1Win
  have hw2 : (∑ t ∈ suitSimplex with (4 ≤ t 2 ∨ 4 ≤ t 3), suitWeightNat kap12 t) = 37224 :=
    sum_suitSimplex_p2Win
  have h48 : Nat.choose 48 5 = 1712304 := by decide
  change (∑ t ∈ suitSimplex with (∀ i : Fin 4, t i ≤ 3), suitWeightNat kap12 t) = 1637856
  omega

/-- Unnormalized two-run count `suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i)
t₂` summed over `(t₁, t₂)` with `4 ≤ t₁ 0 ∨ 4 ≤ t₁ 1` and `4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1`. -/
theorem sum_joint_one_one :
    (∑ t₁ ∈ suitSimplex with (4 ≤ t₁ 0 ∨ 4 ≤ t₁ 1),
      ∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      631260432 := by
  have hinner : ∀ t₁ ∈ suitSimplex,
      (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      suitWeightNat (fun _ => 12) t₁ *
        (winCount 43 (12 - t₁ 0) + winCount 43 (12 - t₁ 1)) := by
    intro t₁ ht₁
    rw [← mul_sum]
    congr 1
    change (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1), suitWeightNat (kapRem t₁) t₂) = _
    rw [sum_suitSimplex_pair_ge_four (kapRem t₁) (by decide), sum_kapRem ht₁]
    rfl
  rw [sum_congr rfl fun t₁ ht₁ => hinner t₁ (mem_filter.mp ht₁).1,
    sum_pair_ge_four_decomp (by decide)]
  decide

/-- Unnormalized two-run count summed over `(t₁, t₂)` with `4 ≤ t₁ 0 ∨ 4 ≤ t₁ 1` and
`4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3`. -/
theorem sum_joint_one_zero :
    (∑ t₁ ∈ suitSimplex with (4 ≤ t₁ 0 ∨ 4 ≤ t₁ 1),
      ∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      1079834976 := by
  have hinner : ∀ t₁ ∈ suitSimplex,
      (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      suitWeightNat (fun _ => 12) t₁ *
        (winCount 43 (12 - t₁ 2) + winCount 43 (12 - t₁ 3)) := by
    intro t₁ ht₁
    rw [← mul_sum]
    congr 1
    change (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3), suitWeightNat (kapRem t₁) t₂) = _
    rw [sum_suitSimplex_pair_ge_four (kapRem t₁) (by decide), sum_kapRem ht₁]
    rfl
  rw [sum_congr rfl fun t₁ ht₁ => hinner t₁ (mem_filter.mp ht₁).1,
    sum_pair_ge_four_decomp (by decide)]
  decide

/-- Unnormalized two-run count summed over `(t₁, t₂)` with `4 ≤ t₁ 2 ∨ 4 ≤ t₁ 3` and
`4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1`. -/
theorem sum_joint_zero_one :
    (∑ t₁ ∈ suitSimplex with (4 ≤ t₁ 2 ∨ 4 ≤ t₁ 3),
      ∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      1079834976 := by
  have hinner : ∀ t₁ ∈ suitSimplex,
      (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      suitWeightNat (fun _ => 12) t₁ *
        (winCount 43 (12 - t₁ 0) + winCount 43 (12 - t₁ 1)) := by
    intro t₁ ht₁
    rw [← mul_sum]
    congr 1
    change (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 0 ∨ 4 ≤ t₂ 1), suitWeightNat (kapRem t₁) t₂) = _
    rw [sum_suitSimplex_pair_ge_four (kapRem t₁) (by decide), sum_kapRem ht₁]
    rfl
  rw [sum_congr rfl fun t₁ ht₁ => hinner t₁ (mem_filter.mp ht₁).1,
    sum_pair_ge_four_decomp (by decide)]
  decide

/-- Unnormalized two-run count summed over `(t₁, t₂)` with `4 ≤ t₁ 2 ∨ 4 ≤ t₁ 3` and
`4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3`. -/
theorem sum_joint_zero_zero :
    (∑ t₁ ∈ suitSimplex with (4 ≤ t₁ 2 ∨ 4 ≤ t₁ 3),
      ∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      631260432 := by
  have hinner : ∀ t₁ ∈ suitSimplex,
      (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3),
        suitWeightNat (fun _ => 12) t₁ * suitWeightNat (fun i => 12 - t₁ i) t₂) =
      suitWeightNat (fun _ => 12) t₁ *
        (winCount 43 (12 - t₁ 2) + winCount 43 (12 - t₁ 3)) := by
    intro t₁ ht₁
    rw [← mul_sum]
    congr 1
    change (∑ t₂ ∈ suitSimplex with (4 ≤ t₂ 2 ∨ 4 ≤ t₂ 3), suitWeightNat (kapRem t₁) t₂) = _
    rw [sum_suitSimplex_pair_ge_four (kapRem t₁) (by decide), sum_kapRem ht₁]
    rfl
  rw [sum_congr rfl fun t₁ ht₁ => hinner t₁ (mem_filter.mp ht₁).1,
    sum_pair_ge_four_decomp (by decide)]
  decide

/-! ### Table 5 Exact Rational Variance & Standard Deviation Bounds -/

/-- Closed-form variance formula `\eqref{Var-AAvAA}` for `n` runs (`1 ≤ n`). -/
noncomputable def ex5VarFormula (n : ℕ) : ℝ :=
  (1 : ℝ) / (n : ℝ) * (1 / 92) - (1 - 1 / (n : ℝ)) * (94397 / 693712292)

theorem ex5VarFormula_def (n : ℕ) :
    ex5VarFormula n = (1 : ℝ) / (n : ℝ) * (1 / 92) - (1 - 1 / (n : ℝ)) * (94397 / 693712292) := by
  rfl

private lemma table4_sd_bound {v tab : ℝ} (htab_nn : 1 / 2000000 ≤ tab)
    (hlo : (tab - 1 / 2000000) ^ 2 < v) (hhi : v < (tab + 1 / 2000000) ^ 2) :
    |Real.sqrt v - tab| < 1 / 2000000 := by
  have hv_nn : 0 ≤ v := le_trans (sq_nonneg _) hlo.le
  have hlo0 : 0 ≤ tab - 1 / 2000000 := by linarith
  have hhi0 : 0 ≤ tab + 1 / 2000000 := by linarith
  have ha : tab - 1 / 2000000 < Real.sqrt v := by
    rw [← Real.sqrt_sq hlo0]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hlo
  have hb : Real.sqrt v < tab + 1 / 2000000 := by
    rw [← Real.sqrt_sq hhi0]
    exact Real.sqrt_lt_sqrt hv_nn hhi
  rw [abs_lt]
  constructor <;> linarith

theorem table4_bounds_one :
    |ex5VarFormula 1 - 0.010870| < 1 / 2000000 ∧
      |Real.sqrt (ex5VarFormula 1) - 0.104257| < 1 / 2000000 := by
  have hv : ex5VarFormula 1 = 1 / 92 := by rw [ex5VarFormula_def]; norm_num
  rw [hv]
  refine ⟨by norm_num, table4_sd_bound (by norm_num) (by norm_num) (by norm_num)⟩

theorem table4_bounds_two :
    |ex5VarFormula 2 - 0.005367| < 1 / 2000000 ∧
      |Real.sqrt (ex5VarFormula 2) - 0.073258| < 1 / 2000000 := by
  have hv : ex5VarFormula 2 = 3722977 / 693712292 := by rw [ex5VarFormula_def]; norm_num
  rw [hv]
  refine ⟨by norm_num, table4_sd_bound (by norm_num) (by norm_num) (by norm_num)⟩

theorem table4_bounds_three :
    |ex5VarFormula 3 - 0.003532| < 1 / 2000000 ∧
      |Real.sqrt (ex5VarFormula 3) - 0.059435| < 1 / 2000000 := by
  have hv : ex5VarFormula 3 = 2450519 / 693712292 := by rw [ex5VarFormula_def]; norm_num
  rw [hv]
  refine ⟨by norm_num, table4_sd_bound (by norm_num) (by norm_num) (by norm_num)⟩

theorem table4_bounds_four :
    |ex5VarFormula 4 - 0.002615| < 1 / 2000000 ∧
      |Real.sqrt (ex5VarFormula 4) - 0.051140| < 1 / 2000000 := by
  have hv : ex5VarFormula 4 = 907145 / 346856146 := by rw [ex5VarFormula_def]; norm_num
  rw [hv]
  refine ⟨by norm_num, table4_sd_bound (by norm_num) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2409_03607
