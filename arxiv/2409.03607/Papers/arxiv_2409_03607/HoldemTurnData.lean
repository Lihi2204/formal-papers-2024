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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2409_03607.PokerHands
import Mathlib.Tactic.FinCases

/-!
# Example 3 Setup, 11-Subset Partition, and Structural Five-Card Lemmas

This module formalizes the two-cards-to-come pair count (`893970`), burn/muck run-count bound
(`21 - m`), the Example 3 deck setup, the 11-subset partition (`Table 3`), the six disjoint
winning events `(a)–(f)`, and structural five-card
classification lemmas on `evalHand5` and `bestHand7`, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `turnRunItTwiceCount_eq`, `turn_max_runs_bound`: two-run pair count `893970` and burn/muck bound.
- `ex2P1`, `ex2P2`, `ex2Flop`, `ex2Rem45`, `ex2Subset`, `ex2InitCounts`: Example 3 setup and
  11-subset partition of the `45` unseen cards.
- `ex2CaseA`..`ex2CaseF`, `ex2WinCond`: the six disjoint winning events `(a)–(f)`.
- `evalHand5_cat_lt_fourOfAKind`, `evalHand5_cat_le_threeOfAKind`, `evalHand5_cat_le_twoPair`,
  `evalHand5_cat_le_flush`, `evalHand5_le_fullHouse_seven_twelve`, `evalHand5_le_fullHouse_caseD`,
  `evalHand5_cat_ge_of_distinct_ranks`, `bestHand7_lt_of_cat_lt`, `no_straight_of_allowed`,
  `isFlush_eq_false_of_suit_le_four`: structural `evalHand5` and `bestHand7` helpers.

## Axioms and verification

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open Finset

/-! ### Two-Cards-to-Come Run-It-Twice Count and Burn/Muck Bound -/

/-- When running it twice before the turn, the number of ordered pairs of disjoint 2-card
turn-river boards from the `45` unseen cards is `choose 45 2 * choose 43 2 = 990 * 903 = 893970`. -/
theorem turnRunItTwiceCount_eq :
    Nat.choose 45 2 * Nat.choose 43 2 = 990 * 903 ∧
      Nat.choose 45 2 * Nat.choose 43 2 = 893970 := by
  decide

/-- Burn-card and mucked-hand constraint (`1 ≤ n ≤ (45 - (2m + 3)) / 2 = 21 - m`): at most `21`
runs can be dealt, and `2 * n` board cards fit inside the `45` remaining cards. -/
theorem turn_max_runs_bound {m n : ℕ} (hn₁ : 1 ≤ n) (hn₂ : n ≤ (45 - (2 * m + 3)) / 2) :
    (45 - (2 * m + 3)) / 2 = 21 - m ∧ 2 * n ≤ 45 ∧ 2 * n + (2 * m + 3) ≤ 45 ∧ n ≤ 21 := by
  omega

/-! ### Example 3 Setup and 11-Subset Partition -/

/-- Player 1's hole cards `K♠-K♣` in Example 3. -/
@[expose]
def ex2P1 : Finset Card :=
  {cardSpade rankKing, cardClub rankKing}

theorem ex2P1_def : ex2P1 = {cardSpade rankKing, cardClub rankKing} := by rfl

/-- Player 2's hole cards `A♥-9♦` in Example 3. -/
@[expose]
def ex2P2 : Finset Card :=
  {cardHeart rankAce, cardDiamond rankNine}

theorem ex2P2_def : ex2P2 = {cardHeart rankAce, cardDiamond rankNine} := by rfl

/-- The flop `9♥-10♠-9♠` in Example 3. -/
@[expose]
def ex2Flop : Finset Card :=
  {cardHeart rankNine, cardSpade rankTen, cardSpade rankNine}

theorem ex2Flop_def : ex2Flop = {cardHeart rankNine, cardSpade rankTen, cardSpade rankNine} := by
  rfl

/-- The `45` unseen cards remaining after Player 1, Player 2, and the flop in Example 3. -/
@[expose]
def ex2Rem45 : Finset Card :=
  standardDeck \ (ex2P1 ∪ ex2P2 ∪ ex2Flop)

theorem ex2Rem45_def : ex2Rem45 = standardDeck \ (ex2P1 ∪ ex2P2 ∪ ex2Flop) := by rfl

theorem ex2P1_card : ex2P1.card = 2 := by decide

theorem ex2P2_card : ex2P2.card = 2 := by decide

theorem ex2Flop_card : ex2Flop.card = 3 := by decide

theorem ex2Rem45_card : ex2Rem45.card = 45 := by decide

theorem ex2Rem45_powersetCard_two_card : (ex2Rem45.powersetCard 2).card = 990 := by
  rw [Finset.card_powersetCard, ex2Rem45_card]
  decide

/-- The 11 subsets of `ex2Rem45` in Table 3, indexed `0..10` for `1..11`. -/
@[expose]
def ex2Subset : Fin 11 → Finset Card
  | 0 => {cardSpade rankAce}
  | 1 => {cardClub rankAce, cardDiamond rankAce}
  | 2 => {cardDiamond rankKing, cardHeart rankKing}
  | 3 => {cardSpade rankQueen}
  | 4 => {cardClub rankQueen, cardDiamond rankQueen, cardHeart rankQueen}
  | 5 => {cardSpade rankJack}
  | 6 => {cardClub rankJack, cardDiamond rankJack, cardHeart rankJack}
  | 7 => {cardClub rankTen, cardDiamond rankTen, cardHeart rankTen}
  | 8 => {cardClub rankNine}
  | 9 => {cardSpade rankTwo, cardSpade rankThree, cardSpade rankFour,
          cardSpade rankFive, cardSpade rankSix, cardSpade rankSeven,
          cardSpade rankEight}
  | 10 => ex2Rem45.filter (fun c ↦ c.1 ≠ .spades ∧ c.2 ≤ rankEight)

theorem ex2Subset_zero_def : ex2Subset 0 = {cardSpade rankAce} := by rfl
theorem ex2Subset_one_def : ex2Subset 1 = {cardClub rankAce, cardDiamond rankAce} := by rfl
theorem ex2Subset_two_def : ex2Subset 2 = {cardDiamond rankKing, cardHeart rankKing} := by rfl
theorem ex2Subset_three_def : ex2Subset 3 = {cardSpade rankQueen} := by rfl
theorem ex2Subset_four_def :
    ex2Subset 4 = {cardClub rankQueen, cardDiamond rankQueen, cardHeart rankQueen} := by rfl
theorem ex2Subset_five_def : ex2Subset 5 = {cardSpade rankJack} := by rfl
theorem ex2Subset_six_def :
    ex2Subset 6 = {cardClub rankJack, cardDiamond rankJack, cardHeart rankJack} := by rfl
theorem ex2Subset_seven_def :
    ex2Subset 7 = {cardClub rankTen, cardDiamond rankTen, cardHeart rankTen} := by rfl
theorem ex2Subset_eight_def : ex2Subset 8 = {cardClub rankNine} := by rfl

/-- Initial subset cardinalities `m = (1, 2, 2, 1, 3, 1, 3, 3, 1, 7, 21)`. -/
@[expose]
def ex2InitCounts : Fin 11 → ℕ :=
  ![1, 2, 2, 1, 3, 1, 3, 3, 1, 7, 21]

theorem ex2Subset_pairwiseDisjoint :
    Set.PairwiseDisjoint (Finset.univ : Finset (Fin 11)) ex2Subset := by
  intro i _ j _ hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

theorem ex2Subset_biUnion : Finset.univ.biUnion ex2Subset = ex2Rem45 := by
  decide

theorem ex2Subset_subset_ex2Rem45 (k : Fin 11) : ex2Subset k ⊆ ex2Rem45 := by
  rw [← ex2Subset_biUnion]
  exact Finset.subset_biUnion_of_mem ex2Subset (Finset.mem_univ k)

theorem ex2Subset_card (k : Fin 11) : (ex2Subset k).card = ex2InitCounts k := by
  fin_cases k <;> decide

theorem sum_ex2InitCounts : (∑ k : Fin 11, ex2InitCounts k) = 45 := by
  decide

/-! ### Exact `bestHand7` Classification Events `(a)–(f)` -/

/-- Event (a): straight flush via `{Q♠, J♠}`. -/
def ex2CaseA (d : Finset Card) : Prop :=
  d = {cardSpade rankQueen, cardSpade rankJack}

theorem ex2CaseA_def (d : Finset Card) :
    ex2CaseA d ↔ d = {cardSpade rankQueen, cardSpade rankJack} := by rfl

/-- Event (b): four of a kind via `{K♦, K♥}`. -/
def ex2CaseB (d : Finset Card) : Prop :=
  d = {cardDiamond rankKing, cardHeart rankKing}

theorem ex2CaseB_def (d : Finset Card) :
    ex2CaseB d ↔ d = {cardDiamond rankKing, cardHeart rankKing} := by rfl

/-- Event (c): kings full of nines via one red king and one card other than a red king or `9♣`. -/
def ex2CaseC (d : Finset Card) : Prop :=
  ∃ k ∈ ex2Subset 2, ∃ y ∈ ex2Rem45 \ (ex2Subset 2 ∪ ex2Subset 8), d = {k, y}

theorem ex2CaseC_def (d : Finset Card) :
    ex2CaseC d ↔ ∃ k ∈ ex2Subset 2, ∃ y ∈ ex2Rem45 \ (ex2Subset 2 ∪ ex2Subset 8), d = {k, y} := by
  rfl

/-- Event (d): tens full of kings via two of `{10♣, 10♦, 10♥}`. -/
def ex2CaseD (d : Finset Card) : Prop :=
  d ⊆ ex2Subset 7

theorem ex2CaseD_def (d : Finset Card) : ex2CaseD d ↔ d ⊆ ex2Subset 7 := by rfl

/-- Event (e): spade flush via two of the `9` remaining spades excluding `{Q♠, J♠}`. -/
def ex2CaseE (d : Finset Card) : Prop :=
  d ⊆ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 ∧ d ≠ {cardSpade rankQueen, cardSpade rankJack}

theorem ex2CaseE_def (d : Finset Card) :
    ex2CaseE d ↔
      d ⊆ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9 ∧
        d ≠ {cardSpade rankQueen, cardSpade rankJack} := by rfl

/-- Event (f): queen-jack straight excluding `{Q♠, J♠}`. -/
def ex2CaseF (d : Finset Card) : Prop :=
  (∃ q ∈ ex2Subset 3 ∪ ex2Subset 4, ∃ j ∈ ex2Subset 5 ∪ ex2Subset 6, d = {q, j}) ∧
    d ≠ {cardSpade rankQueen, cardSpade rankJack}

theorem ex2CaseF_def (d : Finset Card) :
    ex2CaseF d ↔
      (∃ q ∈ ex2Subset 3 ∪ ex2Subset 4, ∃ j ∈ ex2Subset 5 ∪ ex2Subset 6, d = {q, j}) ∧
        d ≠ {cardSpade rankQueen, cardSpade rankJack} := by rfl

/-- Disjoint union of the six winning events `(a)–(f)` for Player 1. -/
def ex2WinCond (d : Finset Card) : Prop :=
  ex2CaseA d ∨ ex2CaseB d ∨ ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d

theorem ex2WinCond_def (d : Finset Card) :
    ex2WinCond d ↔
      ex2CaseA d ∨ ex2CaseB d ∨ ex2CaseC d ∨ ex2CaseD d ∨ ex2CaseE d ∨ ex2CaseF d := by rfl

/-! ### Structural Five-Card `evalHand5` and `bestHand7` Helpers -/

private lemma perm_sortGroups : ∀ g : List (ℕ × ℕ), (sortGroups g).Perm g
  | [] => List.Perm.refl _
  | x :: xs => by
    have hins : ∀ (a : ℕ × ℕ) (l : List (ℕ × ℕ)), (insertGroupDesc a l).Perm (a :: l) := by
      intro a l
      induction l with
      | nil => exact List.Perm.refl _
      | cons y ys ih =>
        have hdef : insertGroupDesc a (y :: ys) =
            if y ≤ a then a :: y :: ys else y :: insertGroupDesc a ys := rfl
        rw [hdef]
        split_ifs
        · exact List.Perm.refl _
        · exact (ih.cons y).trans (List.Perm.swap a y ys)
    exact (hins x (sortGroups xs)).trans ((perm_sortGroups xs).cons x)

private lemma groupRuns_nil_eq : groupRuns [] = [] := rfl

private lemma groupRuns_cons_eq (r : ℕ) (rs : List ℕ) :
    groupRuns (r :: rs) =
      match groupRuns rs with
      | (k, r') :: rest => if r = r' then (k + 1, r) :: rest else (1, r) :: (k, r') :: rest
      | [] => [(1, r)] := rfl

private lemma groupRuns_spec (l : List ℕ) :
    l.Pairwise (· ≥ ·) →
      ((groupRuns l).map Prod.snd).Nodup ∧
        ∀ p ∈ groupRuns l, 1 ≤ p.1 ∧ p.1 ≤ l.count p.2 := by
  intro hp
  have hmain : ∀ {l : List ℕ}, l.Pairwise (· ≥ ·) →
      ((groupRuns l).map Prod.snd).Nodup ∧
        (∀ p ∈ groupRuns l, 1 ≤ p.1 ∧ p.1 ≤ l.count p.2) ∧
        (∀ k' r' tl, groupRuns l = (k', r') :: tl →
          ∀ r ∈ tl.map Prod.snd, r < r') := by
    intro l
    induction l with
    | nil =>
      intro _
      refine ⟨List.nodup_nil, fun _ h ↦ by simp [groupRuns_nil_eq] at h,
        fun _ _ _ hg ↦ by simp [groupRuns_nil_eq] at hg⟩
    | cons x xs ih =>
      intro hpw
      rcases ih hpw.of_cons with ⟨hnd, hcnt, hhead⟩
      rw [groupRuns_cons_eq]
      cases hgr : groupRuns xs with
      | nil =>
        refine ⟨by simp, fun p hp_in ↦ ?_, fun k' r' tl hg r hr ↦ ?_⟩
        · rcases List.mem_singleton.mp hp_in with rfl
          simp
        · rcases List.cons.inj hg with ⟨_, rfl⟩
          simp at hr
      | cons hd tl' =>
        rcases hd with ⟨k', r'⟩
        have hk'_pos : 1 ≤ k' ∧ k' ≤ xs.count r' := hcnt (k', r') (hgr ▸ List.mem_cons_self)
        have hr'_mem : r' ∈ xs := List.count_pos_iff.mp (by omega)
        have hxr' : r' ≤ x := List.rel_of_pairwise_cons hpw hr'_mem
        dsimp only
        split_ifs with hxr
        · refine ⟨?_, fun p hp_in ↦ ?_, fun k₀ r₀ tl₀ hg r hr ↦ ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            rw [hgr, List.map_cons, List.nodup_cons] at hnd
            refine ⟨fun hx ↦ ?_, hnd.2⟩
            have := hhead k' r' tl' hgr x (by simpa [hxr] using hx)
            omega
          · rcases List.mem_cons.mp hp_in with rfl | hm
            · rw [← hxr] at hk'_pos
              exact ⟨by omega, by simp [hk'_pos.2]⟩
            · have hp' := hcnt p (hgr ▸ List.mem_cons_of_mem (k', r') hm)
              exact ⟨hp'.1, le_trans hp'.2 (by
                rw [List.count_cons]; split_ifs <;> omega)⟩
          · rcases List.cons.inj hg with ⟨hpair, rfl⟩
            rcases Prod.mk.inj hpair with ⟨_, rfl⟩
            exact hxr ▸ hhead k' r' tl' hgr r (by simpa using hr)
        · refine ⟨?_, fun p hp_in ↦ ?_, fun k₀ r₀ tl₀ hg r hr ↦ ?_⟩
          · rw [List.map_cons, List.nodup_cons]
            refine ⟨fun hx ↦ ?_, hgr ▸ hnd⟩
            simp only [List.map_cons, List.mem_cons] at hx
            rcases hx with h1 | h2
            · exact hxr h1
            · have := hhead k' r' tl' hgr x h2
              omega
          · rcases List.mem_cons.mp hp_in with rfl | hm
            · simp
            · have hp' := hcnt p (hgr ▸ hm)
              exact ⟨hp'.1, le_trans hp'.2 (by
                rw [List.count_cons]; split_ifs <;> omega)⟩
          · rcases List.cons.inj hg with ⟨hpair, rfl⟩
            rcases Prod.mk.inj hpair with ⟨_, rfl⟩
            simp only [List.map_cons, List.mem_cons] at hr
            rcases hr with rfl | hr_tl
            · omega
            · exact lt_trans (hhead k' r' tl' hgr r hr_tl) (by omega)
  exact ⟨(hmain hp).1, (hmain hp).2.1⟩

private lemma sortGroups_nodup_snd (s : Finset Card) :
    ((sortGroups (groupRuns (sortedRanks s))).map Prod.snd).Nodup :=
  (groupRuns_spec (sortedRanks s) (pairwise_sortRanksDesc _)).1.perm
    ((perm_sortGroups _).map Prod.snd).symm

theorem count_sortedRanks_eq (s : Finset Card) (r : ℕ) :
    (sortedRanks s).count r = (s.filter (fun c ↦ (c.2 : ℕ) = r)).card := by
  have hp : (sortedRanks s).Perm ((s.sort cardLe).map (fun c ↦ (c.2 : ℕ))) := perm_sortRanksDesc _
  rw [hp.count_eq]
  have hc : ∀ (l : List Card), l.Nodup →
      (l.map (fun c ↦ (c.2 : ℕ))).count r = (l.toFinset.filter (fun c ↦ (c.2 : ℕ) = r)).card := by
    intro l hl
    induction l with
    | nil => simp
    | cons a xs ih =>
      rcases List.nodup_cons.mp hl with ⟨hax, hlx⟩
      rw [List.map_cons, List.count_cons, ih hlx, List.toFinset_cons, Finset.filter_insert]
      have hna : a ∉ xs.toFinset.filter (fun c ↦ (c.2 : ℕ) = r) :=
        fun h ↦ hax (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
      by_cases hcond : (a.2 : ℕ) = r
      · simp [hcond, Finset.card_insert_of_notMem hna]
      · simp [hcond]
  rw [hc (s.sort cardLe) (Finset.sort_nodup s cardLe)]
  congr 2; ext c; simp

private lemma mem_sortGroups_card_le {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    {k r : ℕ} (hmem : (k, r) ∈ sortGroups (groupRuns (sortedRanks s))) :
    k ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card := by
  have h1 := ((groupRuns_spec (sortedRanks s) (pairwise_sortRanksDesc _)).2 (k, r)
    ((perm_sortGroups _).mem_iff.mp hmem)).2
  rw [count_sortedRanks_eq] at h1
  exact le_trans h1 (Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.mem_powersetCard.mp hs).1))

theorem isFlush_eq_true_iff (s : Finset Card) :
    isFlush s = true ↔ s.card = 5 ∧ allSameSuit s = true := by
  change (decide (s.card = 5) && allSameSuit s) = true ↔ _
  simp only [Bool.and_eq_true, decide_eq_true_eq]

theorem isFlush_eq_false_of_suit_le_four {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (hsu : ∀ su : Suit, (h.filter (fun c ↦ c.1 = su)).card ≤ 4) : isFlush s = false := by
  rw [Bool.eq_false_iff]; intro hfl
  have hfl' := (isFlush_eq_true_iff s).mp hfl
  rcases (allSameSuit_eq_true_iff s).mp hfl'.2 with ⟨su, hs_su⟩
  have hsub : s ⊆ h.filter (fun c ↦ c.1 = su) :=
    fun c hc ↦ Finset.mem_filter.mpr ⟨(Finset.mem_powersetCard.mp hs).1 hc, hs_su c hc⟩
  have hc5 := Finset.card_le_card hsub
  have hc4 := hsu su
  omega

private lemma sortedRanks_length_eq_five {s : Finset Card} (hs : s.card = 5) :
    (sortedRanks s).length = 5 := by
  have hdef : sortedRanks s = sortRanksDesc ((s.sort cardLe).map (fun c ↦ (c.2 : ℕ))) := rfl
  rw [hdef, (perm_sortRanksDesc _).length_eq, List.length_map, Finset.length_sort, hs]

private lemma mem_sortedRanks_iff {s : Finset Card} {r : ℕ} :
    r ∈ sortedRanks s ↔ ∃ c ∈ s, (c.2 : ℕ) = r := by
  have hdef : sortedRanks s = sortRanksDesc ((s.sort cardLe).map (fun c ↦ (c.2 : ℕ))) := rfl
  rw [hdef, (perm_sortRanksDesc _).mem_iff, List.mem_map]
  simp only [Finset.mem_sort]

private lemma straightHigh_iff_mem_ranks {l : List ℕ} {hi : ℕ} (hlen : l.length = 5)
    (hs : straightHigh? l = some hi) :
    (∀ x ∈ ([12, 3, 2, 1, 0] : List ℕ), x ∈ l) ∨
      ∃ a : ℕ, 4 ≤ a ∧ ∀ x ∈ ([a, a - 1, a - 2, a - 3, a - 4] : List ℕ), x ∈ l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | xs⟩⟩⟩⟩⟩
  all_goals try (simp at hlen; done)
  by_cases hw : a = 12 ∧ b = 3 ∧ c = 2 ∧ d = 1 ∧ e = 0
  · rcases hw with ⟨rfl, rfl, rfl, rfl, rfl⟩
    left; simp
  · have hs' : straightHigh? [a, b, c, d, e] =
        if a = b + 1 ∧ b = c + 1 ∧ c = d + 1 ∧ d = e + 1 then some a else none := by
      rcases a with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | a' <;>
      rcases b with _ | _ | _ | _ | b' <;>
      rcases c with _ | _ | _ | c' <;>
      rcases d with _ | _ | d' <;>
      rcases e with _ | e' <;>
      first | exact absurd ⟨rfl, rfl, rfl, rfl, rfl⟩ hw | rfl
    rw [hs'] at hs
    split_ifs at hs with hcond
    · rcases hcond with ⟨rfl, rfl, rfl, rfl⟩
      right
      refine ⟨e + 4, by omega, fun x hx ↦ ?_⟩
      simp only [Nat.add_sub_cancel, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      omega

theorem no_straight_of_allowed {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (allowed : Finset ℕ) (hall : ∀ c ∈ h, (c.2 : ℕ) ∈ allowed)
    (hno : (([12, 3, 2, 1, 0] : List ℕ).all (fun r ↦ r ∈ allowed) ||
      (List.range 13).any (fun a ↦
        4 ≤ a && ([a, a - 1, a - 2, a - 3, a - 4] : List ℕ).all (fun r ↦ r ∈ allowed))) = false) :
    straightHigh? (sortedRanks s) = none := by
  cases hsh : straightHigh? (sortedRanks s) with
  | none => rfl
  | some hi =>
    exfalso
    have hs5 := (Finset.mem_powersetCard.mp hs).2
    have hsub := (Finset.mem_powersetCard.mp hs).1
    have hmem_all : ∀ r ∈ sortedRanks s, r ∈ allowed := by
      intro r hr
      rcases mem_sortedRanks_iff.mp hr with ⟨c, hcs, rfl⟩
      exact hall c (hsub hcs)
    have hdisj := straightHigh_iff_mem_ranks (sortedRanks_length_eq_five hs5) hsh
    rw [Bool.eq_false_iff] at hno
    apply hno
    simp only [Bool.or_eq_true, List.all_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.mem_range]
    rcases hdisj with hw | ⟨a, ha4, ha⟩
    · exact Or.inl (fun x hx ↦ hmem_all x (hw x hx))
    · have ha13 : a < 13 := by
        rcases mem_sortedRanks_iff.mp (ha a List.mem_cons_self) with ⟨c, _, rfl⟩
        exact c.2.isLt
      exact Or.inr ⟨a, ha13, ha4, fun x hx ↦ hmem_all x (ha x hx)⟩

private lemma evalHand5_cases {h s : Finset Card} (hs : s ∈ h.powersetCard 5) :
    (∃ r, 4 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ∧
      (evalHand5 s).category = .fourOfAKind) ∨
    (∃ r₁ r₂, r₁ ≠ r₂ ∧ 3 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r₁)).card ∧
      2 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r₂)).card ∧
      evalHand5 s = ⟨.fullHouse, [r₁, r₂]⟩) ∨
    (∃ r, 3 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ∧
      (evalHand5 s).category = .threeOfAKind) ∨
    (∃ r, 2 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ∧
      ((evalHand5 s).category = .twoPair ∨ (evalHand5 s).category = .onePair)) ∨
    ((isFlush s = true ∧ straightHigh? (sortedRanks s) ≠ none ∧
        (evalHand5 s).category = .straightFlush) ∨
      (isFlush s = true ∧ straightHigh? (sortedRanks s) = none ∧
        (evalHand5 s).category = .flush) ∨
      (isFlush s = false ∧ straightHigh? (sortedRanks s) ≠ none ∧
        (evalHand5 s).category = .straight) ∨
      (isFlush s = false ∧ straightHigh? (sortedRanks s) = none ∧
        (evalHand5 s).category = .highCard)) := by
  have hlen := sortedRanks_length_eq_five (Finset.mem_powersetCard.mp hs).2
  have hnd := sortGroups_nodup_snd s
  have heval_def : evalHand5 s =
      match sortGroups (groupRuns (sortedRanks s)) with
      | [(4, rQuad), (1, rKicker)] => ⟨.fourOfAKind, [rQuad, rKicker]⟩
      | [(3, rTrips), (2, rPair)] => ⟨.fullHouse, [rTrips, rPair]⟩
      | [(3, rTrips), (1, k1), (1, k2)] => ⟨.threeOfAKind, [rTrips, k1, k2]⟩
      | [(2, rHi), (2, rLo), (1, rKicker)] => ⟨.twoPair, [rHi, rLo, rKicker]⟩
      | [(2, rPair), (1, k1), (1, k2), (1, k3)] => ⟨.onePair, [rPair, k1, k2, k3]⟩
      | _ =>
        match isFlush s, straightHigh? (sortedRanks s) with
        | true, some hi => ⟨.straightFlush, [hi]⟩
        | true, none => ⟨.flush, sortedRanks s⟩
        | false, some hi => ⟨.straight, [hi]⟩
        | false, none => ⟨.highCard, sortedRanks s⟩ := by
    change evalFromRanksAndFlush (sortedRanks s) (isFlush s) = _
    change (if (sortedRanks s).length ≠ 5 then ⊥ else _) = _
    exact ite_eq_right_iff.mpr (fun h ↦ absurd hlen h)
  have hfallback :
      (evalHand5 s =
        match isFlush s, straightHigh? (sortedRanks s) with
        | true, some hi => ⟨.straightFlush, [hi]⟩
        | true, none => ⟨.flush, sortedRanks s⟩
        | false, some hi => ⟨.straight, [hi]⟩
        | false, none => ⟨.highCard, sortedRanks s⟩) →
      ((isFlush s = true ∧ straightHigh? (sortedRanks s) ≠ none ∧
          (evalHand5 s).category = .straightFlush) ∨
        (isFlush s = true ∧ straightHigh? (sortedRanks s) = none ∧
          (evalHand5 s).category = .flush) ∨
        (isFlush s = false ∧ straightHigh? (sortedRanks s) ≠ none ∧
          (evalHand5 s).category = .straight) ∨
        (isFlush s = false ∧ straightHigh? (sortedRanks s) = none ∧
          (evalHand5 s).category = .highCard)) := by
    intro heq; rw [heq]; cases isFlush s <;> cases straightHigh? (sortedRanks s) <;> simp
  have heval_cases :
      (∀ v1 v2, sortGroups (groupRuns (sortedRanks s)) = [(4, v1), (1, v2)] →
        evalHand5 s = ⟨.fourOfAKind, [v1, v2]⟩) ∧
      (∀ v1 v2, sortGroups (groupRuns (sortedRanks s)) = [(3, v1), (2, v2)] →
        evalHand5 s = ⟨.fullHouse, [v1, v2]⟩) ∧
      (∀ v1 v2 v3, sortGroups (groupRuns (sortedRanks s)) = [(3, v1), (1, v2), (1, v3)] →
        (evalHand5 s).category = .threeOfAKind) ∧
      (∀ v1 v2 v3, sortGroups (groupRuns (sortedRanks s)) = [(2, v1), (2, v2), (1, v3)] →
        (evalHand5 s).category = .twoPair) ∧
      (∀ v1 v2 v3 v4,
        sortGroups (groupRuns (sortedRanks s)) = [(2, v1), (1, v2), (1, v3), (1, v4)] →
          (evalHand5 s).category = .onePair) ∧
      ((∀ k1 v1, (k1, v1) ∈ sortGroups (groupRuns (sortedRanks s)) → k1 ≤ 1) →
        evalHand5 s =
          match isFlush s, straightHigh? (sortedRanks s) with
          | true, some hi => ⟨.straightFlush, [hi]⟩
          | true, none => ⟨.flush, sortedRanks s⟩
          | false, some hi => ⟨.straight, [hi]⟩
          | false, none => ⟨.highCard, sortedRanks s⟩) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v1 v2 hgr; rw [heval_def, hgr]; rfl
    · intro v1 v2 hgr; rw [heval_def, hgr]; rfl
    · intro v1 v2 v3 hgr; rw [heval_def, hgr]; rfl
    · intro v1 v2 v3 hgr; rw [heval_def, hgr]; rfl
    · intro v1 v2 v3 v4 hgr; rw [heval_def, hgr]; rfl
    · intro hle
      rw [heval_def]
      cases hgr : sortGroups (groupRuns (sortedRanks s)) with
      | nil => rfl
      | cons p1 t1 =>
        rcases p1 with ⟨k1, v1⟩
        have hk1 : k1 ≤ 1 := hle k1 v1 (hgr ▸ List.mem_cons_self)
        rcases k1 with _ | _ | k1'
        · rfl
        · rfl
        · omega
  have hfb_le :
      (∀ k1 v1, (k1, v1) ∈ sortGroups (groupRuns (sortedRanks s)) → k1 ≤ 1) →
      (isFlush s = true ∧ straightHigh? (sortedRanks s) ≠ none ∧
          (evalHand5 s).category = .straightFlush) ∨
        (isFlush s = true ∧ straightHigh? (sortedRanks s) = none ∧
          (evalHand5 s).category = .flush) ∨
        (isFlush s = false ∧ straightHigh? (sortedRanks s) ≠ none ∧
          (evalHand5 s).category = .straight) ∨
        (isFlush s = false ∧ straightHigh? (sortedRanks s) = none ∧
          (evalHand5 s).category = .highCard) :=
    fun hle ↦ hfallback (heval_cases.2.2.2.2.2 hle)
  have hsum : ((sortGroups (groupRuns (sortedRanks s))).map Prod.fst).sum = 5 := by
    have hperm := perm_sortGroups (groupRuns (sortedRanks s))
    have hgr_sum : ∀ {l : List ℕ}, ((groupRuns l).map Prod.fst).sum = l.length := by
      intro l
      induction l with
      | nil => simp [groupRuns_nil_eq]
      | cons x xs ih =>
        rw [groupRuns_cons_eq]
        cases hgr : groupRuns xs with
        | nil => rw [hgr] at ih; simp only [List.map_nil, List.sum_nil] at ih; simp [← ih]
        | cons hd tl =>
          rcases hd with ⟨k', r'⟩
          rw [hgr] at ih
          simp only [List.map_cons, List.sum_cons] at ih
          dsimp only
          split_ifs
          · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
          · simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [(hperm.map Prod.fst).sum_eq, hgr_sum, hlen]
  have hpos : ∀ p ∈ sortGroups (groupRuns (sortedRanks s)), 1 ≤ p.1 := by
    intro p hp
    exact ((groupRuns_spec (sortedRanks s) (pairwise_sortRanksDesc _)).2 p
      ((perm_sortGroups _).mem_iff.mp hp)).1
  cases hgr : sortGroups (groupRuns (sortedRanks s)) with
  | nil => simp [hgr] at hsum
  | cons p1 t1 =>
    rcases p1 with ⟨k1, v1⟩
    have hp1_pos := hpos (k1, v1) (hgr ▸ List.mem_cons_self)
    cases t1 with
    | nil =>
      refine Or.inr (Or.inr (Or.inr (Or.inr (hfallback ?_))))
      rw [heval_def, hgr]
      rcases k1 with _ | _ | _ | _ | _ | k1' <;> rfl
    | cons p2 t2 =>
      rcases p2 with ⟨k2, v2⟩
      cases t2 with
      | nil =>
        have h12 : k1 + k2 = 5 := by simp [hgr] at hsum; omega
        have hp2_pos := hpos (k2, v2) (hgr ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        rcases (by omega : (k1 = 4 ∧ k2 = 1) ∨ (k1 = 3 ∧ k2 = 2) ∨
            (k1 = 2 ∧ k2 = 3) ∨ (k1 = 1 ∧ k2 = 4)) with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨v1, mem_sortGroups_card_le hs (hgr ▸ List.mem_cons_self),
            by rw [heval_cases.1 v1 v2 hgr]⟩
        · rw [hgr, List.map_cons, List.map_cons, List.nodup_cons] at hnd
          exact Or.inr (Or.inl ⟨v1, v2, fun h ↦ hnd.1 (h ▸ List.mem_cons_self),
            mem_sortGroups_card_le hs (hgr ▸ List.mem_cons_self),
            mem_sortGroups_card_le hs (hgr ▸ List.mem_cons_of_mem _ List.mem_cons_self),
            heval_cases.2.1 v1 v2 hgr⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hfallback (by rw [heval_def, hgr]; rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (hfallback (by rw [heval_def, hgr]; rfl)))))
      | cons p3 t3 =>
        rcases p3 with ⟨k3, v3⟩
        have hp2_pos := hpos (k2, v2) (hgr ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        have hp3_pos := hpos (k3, v3)
          (hgr ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        cases t3 with
        | nil =>
          have h123 : k1 + k2 + k3 = 5 := by simp [hgr] at hsum; omega
          by_cases hk1_3 : k1 = 3 ∧ k2 = 1 ∧ k3 = 1
          · rcases hk1_3 with ⟨rfl, rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inl ⟨v1,
              mem_sortGroups_card_le hs (hgr ▸ List.mem_cons_self),
              heval_cases.2.2.1 v1 v2 v3 hgr⟩))
          · by_cases hk1_2 : k1 = 2 ∧ k2 = 2 ∧ k3 = 1
            · rcases hk1_2 with ⟨rfl, rfl, rfl⟩
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,
                mem_sortGroups_card_le hs (hgr ▸ List.mem_cons_self),
                Or.inl (heval_cases.2.2.2.1 v1 v2 v3 hgr)⟩)))
            · refine Or.inr (Or.inr (Or.inr (Or.inr (hfallback ?_))))
              rw [heval_def, hgr]
              rcases k1 with _ | _ | _ | _ | k1' <;>
                rcases k2 with _ | _ | _ | k2' <;>
                rcases k3 with _ | _ | k3' <;>
                first | exact absurd ⟨rfl, rfl, rfl⟩ hk1_3 |
                  exact absurd ⟨rfl, rfl, rfl⟩ hk1_2 | rfl | omega
        | cons p4 t4 =>
          rcases p4 with ⟨k4, v4⟩
          have hp4_pos := hpos (k4, v4) (by simp [hgr])
          cases t4 with
          | nil =>
            have h1234 : k1 + k2 + k3 + k4 = 5 := by simp [hgr] at hsum; omega
            by_cases hk1_2 : k1 = 2 ∧ k2 = 1 ∧ k3 = 1 ∧ k4 = 1
            · rcases hk1_2 with ⟨rfl, rfl, rfl, rfl⟩
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v1,
                mem_sortGroups_card_le hs (hgr ▸ List.mem_cons_self),
                Or.inr (heval_cases.2.2.2.2.1 v1 v2 v3 v4 hgr)⟩)))
            · refine Or.inr (Or.inr (Or.inr (Or.inr (hfallback ?_))))
              rw [heval_def, hgr]
              rcases k1 with _ | _ | _ | k1' <;>
                rcases k2 with _ | _ | k2' <;>
                rcases k3 with _ | _ | k3' <;>
                rcases k4 with _ | _ | k4' <;>
                first | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hk1_2 | rfl | omega
          | cons p5 t5 =>
            rcases p5 with ⟨k5, v5⟩
            have hp5_pos := hpos (k5, v5) (by simp [hgr])
            have hsum5 : k1 + k2 + k3 + k4 + k5 + (t5.map Prod.fst).sum = 5 := by
              simp only [hgr, List.map_cons, List.sum_cons] at hsum; omega
            refine Or.inr (Or.inr (Or.inr (Or.inr (hfb_le fun k v hkmem ↦ ?_))))
            rw [hgr] at hkmem
            simp only [List.mem_cons] at hkmem
            rcases hkmem with h | h | h | h | h | h
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
            · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; omega
            · exfalso
              have hp6 := hpos (k, v) (hgr ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))))
              have hle_sum : ∀ {xs : List (ℕ × ℕ)}, (k, v) ∈ xs → k ≤ (xs.map Prod.fst).sum := by
                intro xs hx
                induction xs with
                | nil => cases hx
                | cons y ys ih =>
                  rcases List.mem_cons.mp hx with rfl | hy
                  · simp only [List.map_cons, List.sum_cons]; omega
                  · simp only [List.map_cons, List.sum_cons]; have := ih hy; omega
              have := hle_sum h
              omega

theorem evalHand5_cat_lt_fourOfAKind {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (hfl : isFlush s = false)
    (h4 : ∀ r : ℕ, (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 3) :
    (evalHand5 s).category < .fourOfAKind := by
  rcases evalHand5_cases hs with ⟨r, hr, _⟩ | ⟨_, _, _, _, _, heq⟩ | ⟨_, _, hc⟩ |
      ⟨_, _, hc | hc⟩ | hrem
  · have := h4 r; omega
  · rw [heq]; change HandCategory.fullHouse < HandCategory.fourOfAKind; decide
  · rw [hc]; decide
  · rw [hc]; decide
  · rw [hc]; decide
  · rcases hrem with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hfl (by rw [hf]; decide)
    · rw [hc]; decide
    · rw [hc]; decide

theorem evalHand5_cat_le_threeOfAKind {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (hfl : isFlush s = false)
    (h4 : ∀ r : ℕ, (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 3)
    (hfh : ∀ r₁ r₂ : ℕ, 3 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r₁)).card →
      2 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r₂)).card → r₁ ≠ r₂ → False)
    (hst : straightHigh? (sortedRanks s) = none) :
    (evalHand5 s).category ≤ .threeOfAKind := by
  rcases evalHand5_cases hs with ⟨r, hr, _⟩ | ⟨r₁, r₂, hne, hr1, hr2, _⟩ | ⟨_, _, hc⟩ |
      ⟨_, _, hc | hc⟩ | hrem
  · have := h4 r; omega
  · exact absurd (hfh r₁ r₂ hr1 hr2 hne) id
  · rw [hc]
  · rw [hc]; decide
  · rw [hc]; decide
  · rcases hrem with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hsh, _⟩ | ⟨_, _, hc⟩
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hst hsh
    · rw [hc]; decide

theorem evalHand5_cat_le_twoPair {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (hfl : isFlush s = false)
    (h3 : ∀ r : ℕ, (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 2)
    (hst : straightHigh? (sortedRanks s) = none) :
    (evalHand5 s).category ≤ .twoPair := by
  rcases evalHand5_cases hs with ⟨r, hr, _⟩ | ⟨r₁, _, _, hr, _, _⟩ | ⟨r, hr, _⟩ |
      ⟨_, _, hc | hc⟩ | hrem
  · have := h3 r; omega
  · have := h3 r₁; omega
  · have := h3 r; omega
  · rw [hc]
  · rw [hc]; decide
  · rcases hrem with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, hsh, _⟩ | ⟨_, _, hc⟩
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hst hsh
    · rw [hc]; decide

theorem evalHand5_cat_le_flush {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (h3 : ∀ r : ℕ, (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 2)
    (hst : straightHigh? (sortedRanks s) = none) :
    (evalHand5 s).category ≤ .flush := by
  rcases evalHand5_cases hs with ⟨r, hr, _⟩ | ⟨r₁, _, _, hr, _, _⟩ | ⟨r, hr, _⟩ |
      ⟨_, _, hc | hc⟩ | hrem
  · have := h3 r; omega
  · have := h3 r₁; omega
  · have := h3 r; omega
  · rw [hc]; decide
  · rw [hc]; decide
  · rcases hrem with ⟨_, hsh, _⟩ | ⟨_, _, hc⟩ | ⟨_, hsh, _⟩ | ⟨_, _, hc⟩
    · exact absurd hst hsh
    · rw [hc]
    · exact absurd hst hsh
    · rw [hc]; decide

theorem evalHand5_le_fullHouse_seven_twelve {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (hfl : isFlush s = false)
    (h4 : ∀ r : ℕ, (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 3)
    (h3_eq : ∀ r : ℕ, 3 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card → r = 7) :
    evalHand5 s ≤ ⟨.fullHouse, [7, 12]⟩ := by
  have hcat_lt : ∀ hr : HandRank, hr.category < .fullHouse → hr ≤ ⟨.fullHouse, [7, 12]⟩ :=
    fun hr hlt ↦ le_of_lt (Prod.Lex.left _ _ hlt)
  rcases evalHand5_cases hs with ⟨r, hr, _⟩ | ⟨r₁, r₂, _, hr1, hr2, heq⟩ | ⟨_, _, hc⟩ |
      ⟨_, _, hc | hc⟩ | hrem
  · have := h4 r; omega
  · have hpos2 : 0 < (h.filter (fun c ↦ (c.2 : ℕ) = r₂)).card := by omega
    rcases Finset.card_pos.mp hpos2 with ⟨c, hc⟩
    have hc_lt : r₂ < 13 := (Finset.mem_filter.mp hc).2 ▸ c.2.isLt
    rw [heq, h3_eq r₁ hr1]
    change toLex (HandCategory.fullHouse, [7, r₂]) ≤ toLex (HandCategory.fullHouse, [7, 12])
    refine Prod.Lex.right _ ?_
    by_cases hr12 : r₂ = 12
    · rw [hr12]
    · exact le_of_lt (List.Lex.cons (List.Lex.rel (by omega)))
  · exact hcat_lt _ (by rw [hc]; decide)
  · exact hcat_lt _ (by rw [hc]; decide)
  · exact hcat_lt _ (by rw [hc]; decide)
  · rcases hrem with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hfl (by rw [hf]; decide)
    · exact hcat_lt _ (by rw [hc]; decide)
    · exact hcat_lt _ (by rw [hc]; decide)

theorem evalHand5_le_fullHouse_caseD {h s : Finset Card} (hs : s ∈ h.powersetCard 5)
    (hfl : isFlush s = false)
    (h4 : ∀ r : ℕ, (h.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 3)
    (h3_only : ∀ r : ℕ, 3 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card → r = 7 ∨ r = 8)
    (h2_only : ∀ r : ℕ, 2 ≤ (h.filter (fun c ↦ (c.2 : ℕ) = r)).card → r = 7 ∨ r = 8) :
    evalHand5 s ≤ ⟨.fullHouse, [8, 7]⟩ := by
  have hcat_lt : ∀ hr : HandRank, hr.category < .fullHouse → hr ≤ ⟨.fullHouse, [8, 7]⟩ :=
    fun hr hlt ↦ le_of_lt (Prod.Lex.left _ _ hlt)
  rcases evalHand5_cases hs with ⟨r, hr, _⟩ | ⟨r₁, r₂, hne, hr1, hr2, heq⟩ | ⟨_, _, hc⟩ |
      ⟨_, _, hc | hc⟩ | hrem
  · have := h4 r; omega
  · rw [heq]
    rcases h3_only r₁ hr1 with rfl | rfl <;> rcases h2_only r₂ hr2 with rfl | rfl
    · exact absurd rfl hne
    · decide
    · decide
    · exact absurd rfl hne
  · exact hcat_lt _ (by rw [hc]; decide)
  · exact hcat_lt _ (by rw [hc]; decide)
  · exact hcat_lt _ (by rw [hc]; decide)
  · rcases hrem with ⟨hf, _⟩ | ⟨hf, _⟩ | ⟨_, _, hc⟩ | ⟨_, _, hc⟩
    · exact absurd hfl (by rw [hf]; decide)
    · exact absurd hfl (by rw [hf]; decide)
    · exact hcat_lt _ (by rw [hc]; decide)
    · exact hcat_lt _ (by rw [hc]; decide)

theorem evalHand5_cat_ge_of_distinct_ranks {s : Finset Card} (hs5 : s.card = 5)
    (hdist : ∀ r : ℕ, (s.filter (fun c ↦ (c.2 : ℕ) = r)).card ≤ 1)
    (hfin : isFlush s = true ∨ straightHigh? (sortedRanks s) ≠ none) :
    (if isFlush s = true then HandCategory.flush else HandCategory.straight) ≤
      (evalHand5 s).category := by
  have hself : s ∈ s.powersetCard 5 := Finset.mem_powersetCard.mpr ⟨Subset.rfl, hs5⟩
  rcases evalHand5_cases hself with ⟨r, hr, _⟩ | ⟨r₁, _, _, hr, _, _⟩ | ⟨r, hr, _⟩ |
      ⟨r, hr, _⟩ | hrem
  · have := hdist r; omega
  · have := hdist r₁; omega
  · have := hdist r; omega
  · have := hdist r; omega
  · rcases hrem with ⟨hf, _, hc⟩ | ⟨hf, _, hc⟩ | ⟨hf, hsh, hc⟩ | ⟨hf, hsh, hc⟩
    · rw [hf, hc]; decide
    · rw [hf, hc]; decide
    · cases hfl : isFlush s
      · rw [hc]; simp
      · exfalso; exact Bool.false_ne_true (hf.symm.trans hfl)
    · exfalso
      rcases hfin with hfl | hsh'
      · exact Bool.false_ne_true (hf.symm.trans hfl)
      · exact hsh' hsh

theorem bestHand7_lt_of_cat_lt {h₁ h₂ : Finset Card} {cat : HandCategory}
    (hne : (h₁.powersetCard 5).Nonempty)
    (hlo : ∀ s ∈ h₁.powersetCard 5, (evalHand5 s).category < cat)
    (hhi : ∃ s ∈ h₂.powersetCard 5, cat ≤ (evalHand5 s).category) :
    bestHand7 h₁ < bestHand7 h₂ := by
  rcases hne with ⟨s₁, hs₁⟩
  rcases hhi with ⟨s₂, hs₂, hcat₂⟩
  have hbot_lt : (⊥ : HandRank) < ⟨cat, []⟩ :=
    Prod.Lex.left _ _ (lt_of_le_of_lt bot_le (hlo s₁ hs₁))
  have h1_lt : bestHand7 h₁ < ⟨cat, []⟩ := by
    change (h₁.powersetCard 5).sup evalHand5 < ⟨cat, []⟩
    rw [Finset.sup_lt_iff hbot_lt]
    exact fun s hs ↦ Prod.Lex.left _ _ (hlo s hs)
  have h2_ge : ⟨cat, []⟩ ≤ evalHand5 s₂ := by
    change toLex (cat, ([] : List ℕ)) ≤ toLex ((evalHand5 s₂).category, (evalHand5 s₂).kickers)
    rcases lt_or_eq_of_le hcat₂ with hlt | heq
    · exact le_of_lt (Prod.Lex.left _ _ hlt)
    · rw [← heq]
      cases hk : (evalHand5 s₂).kickers with
      | nil => exact le_rfl
      | cons _ _ => exact le_of_lt (Prod.Lex.right _ List.Lex.nil)
  exact lt_of_lt_of_le h1_lt (h2_ge.trans (evalHand5_le_bestHand7 hs₂))

end Papers.arxiv_2409_03607
