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

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Papers.arxiv_2409_03607.PokerHands
public import Papers.arxiv_2409_03607.VideoPokerModel
public import Papers.arxiv_2409_03607.VideoPokerOrbits

/-!
# Full-Pay Jacks or Better and Deuces Wild Video Poker Games

This module formalizes the game-specific pay tables, exact initial-hand equivalence class counts,
dealt royal flush probability, and optimal hold strategy properties for Sections 3.1 and 3.2 of
Stewart N. Ethier, "Variance reduction in Texas hold'em and in video poker" (`arXiv:2409.03607`),
under standard Lean axioms.

## Main declarations

- `jacksOrBetterPayTable`, `jacksOrBetterPayout`, `jacksOrBetterPayout_unit_checks`,
  `jacksOrBetterPayout_map_permuteSuit`: full-pay 9/6 Jacks or Better maximum-bet pay table
  `(800, 50, 25, 9, 6, 4, 3, 2, 1, 0)` and its suit-permutation invariance.
- `initialHandEquivSetoid`, `card_handEquiv_quotient`: exact count of `134,459` suit-permutation
  equivalence classes of 5-card initial hands via Burnside's lemma on `Equiv.Perm Suit`.
- `dealt_royalFlush_card`, `dealt_royalFlush_prob`: proof that `4` of the `2,598,960` initial hands
  are dealt royal flushes, occurring with probability `4 / 2598960 = 1 / 649740`.
- `exists_optimal_strategy`, `optimal_singlePlayCondMean_invariant`,
  `suitEquivariant_of_unique_optimal_hold`, `job_tied_optimal_holds_example`: existence of an
  optimal deterministic hold strategy maximizing expected $n$-play return, automatic equivalence
  invariance of optimal conditional expected returns for any suit-invariant game, hold-level suit
  equivariance under strict hold uniqueness, and an explicit Jacks or Better hand
  (`10♠-10♥-J♣-Q♦-K♣`) showing tied optimal holds break hold-level suit equivariance while
  preserving conditional moments (`41 / 47`).
- `deucesWildPayTable`, `deucesWildHandPayout`, `deucesWildHandPayout_eq_payTable`,
  `initialDeucesWildSetoid`, `card_deucesWildHandEquiv_quotient`: full-pay Deuces Wild maximum-bet
  pay table `(800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0)` and exact count of `102,359` equivalence
  classes of initial hands.

## Source correspondence

- Full-pay Jacks or Better pay table `(800, 50, 25, 9, 6, 4, 3, 2, 1, 0)`, `134,459` equivalence
  classes, essential uniqueness of optimal strategy (identical conditional return distribution /
  moments across equivalence classes rather than unique holds on every hand), and dealt royal
  flush frequency: `arXiv:2409.03607`, Section 3.1 (Jacks or Better).
- Full-pay Deuces Wild pay table `(800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0)` and `102,359`
  equivalence classes of initial hands: `arXiv:2409.03607`, Section 3.2 (Deuces Wild).

## Axioms and verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `sorry`, extra axioms, or `native_decide`.

Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped MeasureTheory ProbabilityTheory

section JacksOrBetterPayTable

/-- Full-pay 9/6 Jacks or Better maximum-bet pay table vector (Section 3.1). -/
def jacksOrBetterPayTable : List ℕ :=
  [800, 50, 25, 9, 6, 4, 3, 2, 1, 0]

/-- Return per unit bet at maximum coins in full-pay 9/6 Jacks or Better (Section 3.1). -/
def jacksOrBetterPayout (h : Finset Card) : ℕ :=
  match evalHand5 h with
  | ⟨.straightFlush, [12]⟩ => 800
  | ⟨.straightFlush, _⟩ => 50
  | ⟨.fourOfAKind, _⟩ => 25
  | ⟨.fullHouse, _⟩ => 9
  | ⟨.flush, _⟩ => 6
  | ⟨.straight, _⟩ => 4
  | ⟨.threeOfAKind, _⟩ => 3
  | ⟨.twoPair, _⟩ => 2
  | ⟨.onePair, p :: _⟩ => if rankJack.val ≤ p then 1 else 0
  | _ => 0

lemma jacksOrBetterPayout_def (h : Finset Card) :
    jacksOrBetterPayout h =
      match evalHand5 h with
      | ⟨.straightFlush, [12]⟩ => 800
      | ⟨.straightFlush, _⟩ => 50
      | ⟨.fourOfAKind, _⟩ => 25
      | ⟨.fullHouse, _⟩ => 9
      | ⟨.flush, _⟩ => 6
      | ⟨.straight, _⟩ => 4
      | ⟨.threeOfAKind, _⟩ => 3
      | ⟨.twoPair, _⟩ => 2
      | ⟨.onePair, p :: _⟩ => if rankJack.val ≤ p then 1 else 0
      | _ => 0 := by
  unfold jacksOrBetterPayout; rfl

/-- Sample pair of Jacks (`J♠ J♦ 9♣ 4♥ 2♠`), qualifying for the `1`-for-`1` high-pair payout. -/
def sampleJacksOrBetterPair : Finset Card :=
  {cardSpade rankJack, cardDiamond rankJack, cardClub rankNine, cardHeart rankFour,
    cardSpade rankTwo}

/-- Unit checks verifying all 10 outcomes of `jacksOrBetterPayTable` and the `10` vs `J` pair
threshold on concrete 5-card hands. -/
theorem jacksOrBetterPayout_unit_checks :
    ([sampleRoyalFlush, sampleStraightFlush, sampleFourOfAKind, sampleFullHouse,
      sampleFlush, sampleWheelStraight, sampleThreeOfAKind, sampleTwoPair,
      sampleJacksOrBetterPair, sampleOnePair].map jacksOrBetterPayout) =
      jacksOrBetterPayTable ∧
    jacksOrBetterPayout sampleHighCard = 0 := by
  have heval :
      ∀ {h : Finset Card} {l : List Card}, h.val = ↑l →
        jacksOrBetterPayout h =
          match evalHandList l with
          | ⟨.straightFlush, [12]⟩ => 800
          | ⟨.straightFlush, _⟩ => 50
          | ⟨.fourOfAKind, _⟩ => 25
          | ⟨.fullHouse, _⟩ => 9
          | ⟨.flush, _⟩ => 6
          | ⟨.straight, _⟩ => 4
          | ⟨.threeOfAKind, _⟩ => 3
          | ⟨.twoPair, _⟩ => 2
          | ⟨.onePair, p :: _⟩ => if rankJack.val ≤ p then 1 else 0
          | _ => 0 := by
    intro h l hl
    rw [jacksOrBetterPayout_def, evalHand5_eq_evalHandList hl]
    rfl
  have h1 : jacksOrBetterPayout sampleRoyalFlush = 800 := by
    rw [heval (l := [cardSpade rankAce, cardSpade rankKing, cardSpade rankQueen,
      cardSpade rankJack, cardSpade rankTen]) (by decide)]
    decide
  have h2 : jacksOrBetterPayout sampleStraightFlush = 50 := by
    rw [heval (l := [cardHeart rankNine, cardHeart rankEight, cardHeart rankSeven,
      cardHeart rankSix, cardHeart rankFive]) (by decide)]
    decide
  have h3 : jacksOrBetterPayout sampleFourOfAKind = 25 := by
    rw [heval (l := [cardSpade rankKing, cardHeart rankKing, cardDiamond rankKing,
      cardClub rankKing, cardSpade rankTwo]) (by decide)]
    decide
  have h4 : jacksOrBetterPayout sampleFullHouse = 9 := by
    rw [heval (l := [cardSpade rankQueen, cardHeart rankQueen, cardDiamond rankQueen,
      cardSpade rankJack, cardClub rankJack]) (by decide)]
    decide
  have h5 : jacksOrBetterPayout sampleFlush = 6 := by
    rw [heval (l := [cardDiamond rankAce, cardDiamond rankJack, cardDiamond rankEight,
      cardDiamond rankFive, cardDiamond rankTwo]) (by decide)]
    decide
  have h6 : jacksOrBetterPayout sampleWheelStraight = 4 := by
    rw [heval (l := [cardClub rankAce, cardDiamond rankTwo, cardHeart rankThree,
      cardSpade rankFour, cardClub rankFive]) (by decide)]
    decide
  have h7 : jacksOrBetterPayout sampleThreeOfAKind = 3 := by
    rw [heval (l := [cardSpade rankSeven, cardHeart rankSeven, cardDiamond rankSeven,
      cardClub rankAce, cardDiamond rankThree]) (by decide)]
    decide
  have h8 : jacksOrBetterPayout sampleTwoPair = 2 := by
    rw [heval (l := [cardSpade rankJack, cardDiamond rankJack, cardHeart rankFour,
      cardClub rankFour, cardSpade rankNine]) (by decide)]
    decide
  have h9 : jacksOrBetterPayout sampleJacksOrBetterPair = 1 := by
    rw [heval (l := [cardSpade rankJack, cardDiamond rankJack, cardClub rankNine,
      cardHeart rankFour, cardSpade rankTwo]) (by decide)]
    decide
  have h10 : jacksOrBetterPayout sampleOnePair = 0 := by
    rw [heval (l := [cardHeart rankTen, cardClub rankTen, cardSpade rankAce,
      cardDiamond rankEight, cardClub rankThree]) (by decide)]
    decide
  have h11 : jacksOrBetterPayout sampleHighCard = 0 := by
    rw [heval (l := [cardSpade rankAce, cardDiamond rankQueen, cardClub rankNine,
      cardHeart rankSix, cardSpade rankTwo]) (by decide)]
    decide
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, jacksOrBetterPayTable]

/-- Suit permutation preserves `jacksOrBetterPayout`. -/
theorem jacksOrBetterPayout_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    jacksOrBetterPayout (h.map (permuteSuitEmb σ)) = jacksOrBetterPayout h := by
  rw [jacksOrBetterPayout_def, jacksOrBetterPayout_def, evalHand5_map_permuteSuit]

/-- Suit-permutation equivalent hands have identical `jacksOrBetterPayout`. -/
theorem HandEquiv.jacksOrBetterPayout_eq {h₁ h₂ : Finset Card} (heq : HandEquiv h₁ h₂) :
    jacksOrBetterPayout h₁ = jacksOrBetterPayout h₂ := by
  rcases heq with ⟨σ, rfl⟩
  exact (jacksOrBetterPayout_map_permuteSuit σ h₁).symm

end JacksOrBetterPayTable

section EquivalenceClassCounts

/-- Suit-permutation equivalence restricted to the `2,598,960` valid 5-card initial hands. -/
def initialHandEquivSetoid : Setoid ↥initialHands :=
  Setoid.comap Subtype.val handEquivSetoid

private def initialHandsEquivKSubset :
    ↥initialHands ≃ KSubset Rank 5 where
  toFun h := ⟨h.1, mem_initialHands.mp h.2⟩
  invFun S := ⟨S.1, mem_initialHands.mpr S.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma initialHandEquivSetoid_iff_orbitRel (h₁ h₂ : ↥initialHands) :
    initialHandEquivSetoid.r h₁ h₂ ↔
      (MulAction.orbitRel (Equiv.Perm Suit) (KSubset Rank 5)).r
        (initialHandsEquivKSubset h₁) (initialHandsEquivKSubset h₂) := by
  change handEquivSetoid h₁.1 h₂.1 ↔ _
  rw [handEquivSetoid_r, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, Subtype.ext ?_⟩
    rw [smul_KSubset_val]
    have hmap : (initialHandsEquivKSubset h₂).1.map (permSuitOn σ⁻¹).toEmbedding =
        (initialHandsEquivKSubset h₁).1 := by
      dsimp [initialHandsEquivKSubset]
      rw [← hσ]
      ext ⟨s, r⟩
      simp only [Finset.mem_map, Equiv.coe_toEmbedding, permSuitOn_apply, permuteSuitEmb_apply,
        Prod.mk.injEq]
      constructor
      · rintro ⟨c₁, ⟨c₀, hc₀, rfl⟩, rfl, rfl⟩
        simpa using hc₀
      · intro hsr
        exact ⟨(σ s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩
    exact hmap
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    have hval := congrArg Subtype.val hσ
    rw [smul_KSubset_val] at hval
    dsimp [initialHandsEquivKSubset] at hval
    rw [← hval]
    ext ⟨s, r⟩
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, permSuitOn_apply, permuteSuitEmb_apply,
      Prod.mk.injEq]
    constructor
    · rintro ⟨c₁, ⟨c₀, hc₀, rfl⟩, rfl, rfl⟩
      simpa using hc₀
    · intro hsr
      exact ⟨(σ s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩

/-- There are `134,459` suit-permutation equivalence classes of 5-card initial hands
(Section 3.1). -/
theorem card_handEquiv_quotient :
    Nat.card (Quotient initialHandEquivSetoid) = 134459 := by
  let qEquiv : Quotient initialHandEquivSetoid ≃
      Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset Rank 5)) :=
    Quotient.congr initialHandsEquivKSubset fun _ _ ↦ initialHandEquivSetoid_iff_orbitRel _ _
  have hburn := card_orbitRel_KSubset_mul_24 Rank 5
  rw [← Nat.card_congr qEquiv, card_rank, sum_tupleOrbitCount_13_5] at hburn
  omega

/-- Deuces Wild initial-hand equivalence restricted to valid 5-card initial hands. -/
def initialDeucesWildSetoid : Setoid ↥initialHands :=
  Setoid.comap Subtype.val deucesWildHandEquivSetoid

private abbrev NonDeuceRank := {r : Rank // r ≠ rankTwo}

private lemma card_nonDeuceRank : Fintype.card NonDeuceRank = 12 := by decide

private def embedNonDeuce (c : Suit × NonDeuceRank) : Card :=
  (c.1, c.2.1)

private lemma embedNonDeuce_injective : Function.Injective embedNonDeuce := by
  rintro ⟨s₁, r₁, hr₁⟩ ⟨s₂, r₂, hr₂⟩ h
  simp only [embedNonDeuce, Prod.mk.injEq] at h
  exact Prod.ext h.1 (Subtype.ext h.2)

private def embedNonDeuceEmb : (Suit × NonDeuceRank) ↪ Card :=
  ⟨embedNonDeuce, embedNonDeuce_injective⟩

private def projectNonDeuce (h : Finset Card) : Finset (Suit × NonDeuceRank) :=
  Finset.univ.filter (fun x : Suit × NonDeuceRank ↦ embedNonDeuce x ∈ h)

private lemma mem_projectNonDeuce {h : Finset Card} {x : Suit × NonDeuceRank} :
    x ∈ projectNonDeuce h ↔ embedNonDeuce x ∈ h := by
  simp [projectNonDeuce]

private lemma map_embedNonDeuce_projectNonDeuce (h : Finset Card) :
    (projectNonDeuce h).map embedNonDeuceEmb = h.filter (fun c ↦ c.2 ≠ rankTwo) := by
  ext ⟨s, r⟩
  simp only [Finset.mem_map, embedNonDeuceEmb, Function.Embedding.coeFn_mk, mem_projectNonDeuce,
    Finset.mem_filter]
  constructor
  · rintro ⟨⟨s', r', hr'⟩, hx, hEq⟩
    simp only [embedNonDeuce, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨hx, hr'⟩
  · rintro ⟨hc, hr⟩
    exact ⟨(s, ⟨r, hr⟩), hc, rfl⟩

private lemma card_projectNonDeuce (h : Finset Card) :
    (projectNonDeuce h).card = (h.filter (fun c ↦ c.2 ≠ rankTwo)).card := by
  rw [← Finset.card_map embedNonDeuceEmb, map_embedNonDeuce_projectNonDeuce]

private lemma card_deuces_le_four (h : Finset Card) :
    (h.filter (fun c ↦ c.2 = rankTwo)).card ≤ 4 := by
  have hsub : h.filter (fun c ↦ c.2 = rankTwo) ⊆
      Finset.univ.image (fun s : Suit ↦ (s, rankTwo)) := by
    intro ⟨s, r⟩ hc
    rcases Finset.mem_filter.mp hc with ⟨_, hr⟩
    dsimp only at hr; subst hr
    exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩
  exact (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by simp [card_suit]))

private def canonicalDeucesList : ℕ → List Card
  | 0 => []
  | 1 => [(.clubs, rankTwo)]
  | 2 => [(.clubs, rankTwo), (.diamonds, rankTwo)]
  | 3 => [(.clubs, rankTwo), (.diamonds, rankTwo), (.hearts, rankTwo)]
  | _ => [(.clubs, rankTwo), (.diamonds, rankTwo), (.hearts, rankTwo), (.spades, rankTwo)]

private def canonicalDeuces (k : ℕ) : Finset Card :=
  (canonicalDeucesList k).toFinset

private lemma canonicalDeuces_spec {k : ℕ} (hk : k ≤ 4) :
    (canonicalDeuces k).card = k ∧ ∀ c ∈ canonicalDeuces k, c.2 = rankTwo := by
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by decide, by decide⟩

private lemma sigma_heq_ksubset {d₁ d₂ : Fin 5} (hd : d₁ = d₂)
    {q₁ : Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset NonDeuceRank (5 - d₁.val)))}
    {q₂ : Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset NonDeuceRank (5 - d₂.val)))}
    (hq : HEq q₁ q₂) :
    (⟨d₁, q₁⟩ : Σ d : Fin 5, Quotient (MulAction.orbitRel (Equiv.Perm Suit)
      (KSubset NonDeuceRank (5 - d.val)))) = ⟨d₂, q₂⟩ :=
  Sigma.ext hd hq

private lemma quotient_ksubset_heq {d₁ d₂ : Fin 5} (hd : d₁ = d₂)
    (N₁ : KSubset NonDeuceRank (5 - d₁.val))
    (N₂ : KSubset NonDeuceRank (5 - d₂.val))
    (hN : N₁.1 = N₂.1) :
    HEq (Quotient.mk (MulAction.orbitRel (Equiv.Perm Suit)
          (KSubset NonDeuceRank (5 - d₁.val))) N₁)
        (Quotient.mk (MulAction.orbitRel (Equiv.Perm Suit)
          (KSubset NonDeuceRank (5 - d₂.val))) N₂) := by
  subst hd
  exact heq_of_eq (congrArg (Quotient.mk _) (Subtype.ext hN))

private noncomputable def deucesWildQuotientEquiv :
    Quotient initialDeucesWildSetoid ≃
      Σ d : Fin 5,
        Quotient (MulAction.orbitRel (Equiv.Perm Suit) (KSubset NonDeuceRank (5 - d.val))) where
  toFun := Quotient.lift
    (fun h : ↥initialHands ↦
      let dCard := (h.1.filter (fun c ↦ c.2 = rankTwo)).card
      have hd_lt : dCard < 5 := Nat.lt_succ_of_le (card_deuces_le_four h.1)
      have hsum : dCard + (h.1.filter (fun c ↦ c.2 ≠ rankTwo)).card = 5 := by
        rw [Finset.card_filter_add_card_filter_not, mem_initialHands.mp h.2]
      ⟨⟨dCard, hd_lt⟩, Quotient.mk _ ⟨projectNonDeuce h.1, by
        rw [card_projectNonDeuce]
        change (h.1.filter (fun c ↦ c.2 ≠ rankTwo)).card = 5 - dCard
        omega⟩⟩)
    (fun h₁ h₂ heq ↦ by
      change deucesWildHandEquivSetoid h₁.1 h₂.1 at heq
      rw [deucesWildHandEquivSetoid_r] at heq
      rcases heq with ⟨hr, σ, hnd⟩
      have hd_eq : (h₁.1.filter (fun c ↦ c.2 = rankTwo)).card =
          (h₂.1.filter (fun c ↦ c.2 = rankTwo)).card := by
        have hm : ∀ A : Finset Card,
            (A.filter (fun c ↦ c.2 = rankTwo)).val.map Prod.snd =
              (A.val.map Prod.snd).filter (· = rankTwo) := fun A ↦ by
          rw [Finset.filter_val, Multiset.filter_map]; rfl
        simp only [Finset.card_def, ← Multiset.card_map Prod.snd, hm, hr]
      have hd_fin : (⟨(h₁.1.filter (fun c ↦ c.2 = rankTwo)).card,
          Nat.lt_succ_of_le (card_deuces_le_four h₁.1)⟩ : Fin 5) =
          ⟨(h₂.1.filter (fun c ↦ c.2 = rankTwo)).card,
            Nat.lt_succ_of_le (card_deuces_le_four h₂.1)⟩ := Fin.ext hd_eq
      refine sigma_heq_ksubset hd_fin ?_
      have hheq : ∀ (d₁ d₂ : Fin 5) (hd : d₁ = d₂)
          (A : KSubset NonDeuceRank (5 - d₁.val))
          (B : KSubset NonDeuceRank (5 - d₂.val))
          (hAB : A.1.map (permSuitOn σ).toEmbedding = B.1),
          HEq (Quotient.mk (MulAction.orbitRel (Equiv.Perm Suit)
                (KSubset NonDeuceRank (5 - d₁.val))) A)
              (Quotient.mk (MulAction.orbitRel (Equiv.Perm Suit)
                (KSubset NonDeuceRank (5 - d₂.val))) B) := by
        intro d₁ d₂ hd A B hAB
        subst hd
        refine heq_of_eq (Quotient.sound ?_)
        change (MulAction.orbitRel (Equiv.Perm Suit) (KSubset NonDeuceRank (5 - d₁.val))).r A B
        rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
        refine ⟨σ⁻¹, Subtype.ext ?_⟩
        rw [smul_KSubset_val, ← hAB]
        ext ⟨s, r⟩
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, permSuitOn_apply, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨s₀, r₀⟩, ⟨⟨s₁, r₁⟩, h₁, hEq1⟩, hEq2⟩
          rcases hEq1 with ⟨rfl, rfl⟩; rcases hEq2 with ⟨rfl, rfl⟩
          simpa using h₁
        · intro hsr
          exact ⟨(σ s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩
      refine hheq _ _ hd_fin _ _ ?_
      apply Finset.map_injective embedNonDeuceEmb
      have hcomm : ∀ (S : Finset (Suit × NonDeuceRank)),
          (S.map (permSuitOn σ).toEmbedding).map embedNonDeuceEmb =
            (S.map embedNonDeuceEmb).map (permuteSuitEmb σ) := by
        intro S; ext ⟨s, r⟩
        simp only [Finset.mem_map, embedNonDeuceEmb, embedNonDeuce, Function.Embedding.coeFn_mk,
          permSuitOn_apply, permuteSuitEmb_apply, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨s₀, r₀⟩, ⟨⟨s₁, r₁⟩, h₁, hEq1⟩, hEq2⟩
          have hs0 : σ s₁ = s₀ := congrArg Prod.fst hEq1
          have hr0 : r₁ = r₀ := congrArg Prod.snd hEq1
          subst hs0 hr0
          rcases hEq2 with ⟨rfl, rfl⟩
          exact ⟨(s₁, r₁.1), ⟨⟨s₁, r₁⟩, h₁, rfl⟩, rfl, rfl⟩
        · rintro ⟨c, ⟨⟨s₁, r₁, hr₁⟩, h₁, rfl⟩, rfl, rfl⟩
          exact ⟨(σ s₁, ⟨r₁, hr₁⟩), ⟨⟨s₁, r₁, hr₁⟩, h₁, rfl⟩, rfl, rfl⟩
      change ((projectNonDeuce h₁.1).map (permSuitOn σ).toEmbedding).map embedNonDeuceEmb =
        (projectNonDeuce h₂.1).map embedNonDeuceEmb
      rw [hcomm, map_embedNonDeuce_projectNonDeuce, map_embedNonDeuce_projectNonDeuce, hnd])
  invFun p :=
    Quotient.lift
      (fun N : KSubset NonDeuceRank (5 - p.1.val) ↦
        let D := canonicalDeuces p.1.val
        let Ncard := N.1.map embedNonDeuceEmb
        have hD := canonicalDeuces_spec (Nat.le_of_lt_succ p.1.isLt)
        have hdisj : Disjoint D Ncard := by
          refine Finset.disjoint_left.mpr fun c hcD hcN ↦ ?_
          rcases Finset.mem_map.mp hcN with ⟨⟨s, r, hr⟩, _, rfl⟩
          exact hr (hD.2 _ hcD)
        have hcard : (D ∪ Ncard).card = 5 := by
          rw [Finset.card_union_of_disjoint hdisj, hD.1, Finset.card_map, N.2]
          omega
        Quotient.mk initialDeucesWildSetoid ⟨D ∪ Ncard, mem_initialHands.mpr hcard⟩)
      (fun N₁ N₂ heq ↦ by
        have heq' : (MulAction.orbitRel (Equiv.Perm Suit)
            (KSubset NonDeuceRank (5 - p.1.val))).r N₂ N₁ :=
          (MulAction.orbitRel _ _).symm heq
        rcases (MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp heq')) with ⟨σ, hσ⟩
        apply Quotient.sound
        change deucesWildHandEquivSetoid _ _
        rw [deucesWildHandEquivSetoid_r]
        let D := canonicalDeuces p.1.val
        have hD := canonicalDeuces_spec (Nat.le_of_lt_succ p.1.isLt)
        have hnd1 : (D ∪ N₁.1.map embedNonDeuceEmb).filter (fun c ↦ c.2 ≠ rankTwo) =
            N₁.1.map embedNonDeuceEmb := by
          ext ⟨s, r⟩
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hmem | hmem, hr⟩
            · exact absurd (hD.2 _ hmem) hr
            · exact hmem
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨⟨s', r', hr'⟩, _, hEq⟩
            have hsr : r = r' := congrArg Prod.snd hEq.symm
            exact ⟨Or.inr hmem, hsr ▸ hr'⟩
        have hnd2 : (D ∪ N₂.1.map embedNonDeuceEmb).filter (fun c ↦ c.2 ≠ rankTwo) =
            (N₁.1.map embedNonDeuceEmb).map (permuteSuitEmb σ) := by
          rw [← hσ]
          ext ⟨s, r⟩
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨hmem | hmem, hr⟩
            · exact absurd (hD.2 _ hmem) hr
            · rcases Finset.mem_map.mp hmem with ⟨⟨s', r', hr'⟩, hm, hEq⟩
              rw [smul_KSubset_val] at hm
              rcases Finset.mem_map.mp hm with ⟨⟨s₀, r₀⟩, hm₀, hmEq⟩
              simp only [embedNonDeuceEmb, embedNonDeuce, Function.Embedding.coeFn_mk,
                Prod.mk.injEq] at hEq
              rcases hEq with ⟨rfl, rfl⟩
              simp only [Equiv.coe_toEmbedding, permSuitOn_apply, Prod.mk.injEq,
                Subtype.ext_iff] at hmEq
              rcases hmEq with ⟨rfl, hr0eq⟩
              have hr0mem : (s₀, r₀) ∈ N₁.1 := hm₀
              refine Finset.mem_map.mpr ⟨(s₀, r₀.1),
                Finset.mem_map.mpr ⟨⟨s₀, r₀⟩, hr0mem, rfl⟩, ?_⟩
              simp [permuteSuitEmb_apply, hr0eq]
          · intro hmem
            rcases Finset.mem_map.mp hmem with ⟨c₀, hc₀, hEq⟩
            rcases Finset.mem_map.mp hc₀ with ⟨⟨s₀, r₀, hr₀⟩, hm₀, rfl⟩
            simp only [permuteSuitEmb_apply, Prod.mk.injEq] at hEq
            rcases hEq with ⟨rfl, rfl⟩
            refine ⟨Or.inr (Finset.mem_map.mpr ⟨(σ s₀, ⟨r₀, hr₀⟩), ?_, rfl⟩), hr₀⟩
            rw [smul_KSubset_val]
            exact Finset.mem_map.mpr ⟨⟨s₀, ⟨r₀, hr₀⟩⟩, hm₀, rfl⟩
        refine ⟨?_, σ, ?_⟩
        · have hdisj1 : Disjoint D (N₁.1.map embedNonDeuceEmb) := by
            refine Finset.disjoint_left.mpr fun c hcD hcN ↦ ?_
            rcases Finset.mem_map.mp hcN with ⟨⟨s, r, hr⟩, _, rfl⟩
            exact hr (hD.2 _ hcD)
          have hdisj2 : Disjoint D (N₂.1.map embedNonDeuceEmb) := by
            refine Finset.disjoint_left.mpr fun c hcD hcN ↦ ?_
            rcases Finset.mem_map.mp hcN with ⟨⟨s, r, hr⟩, _, rfl⟩
            exact hr (hD.2 _ hcD)
          change (D ∪ N₁.1.map embedNonDeuceEmb).val.map Prod.snd =
            (D ∪ N₂.1.map embedNonDeuceEmb).val.map Prod.snd
          rw [← Finset.disjUnion_eq_union D _ hdisj1,
            ← Finset.disjUnion_eq_union D _ hdisj2,
            Finset.disjUnion_val, Finset.disjUnion_val,
            Multiset.map_add, Multiset.map_add]
          congr 1
          have hN2 : N₂.1 = (σ • N₁).1 := congrArg Subtype.val hσ.symm
          rw [hN2, Finset.map_val, Finset.map_val, Multiset.map_map, Multiset.map_map,
            smul_KSubset_val, Finset.map_val, Multiset.map_map]
          rfl
        · rw [hnd1, hnd2])
      p.2
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h h =>
      apply Quotient.sound
      change deucesWildHandEquivSetoid _ _
      rw [deucesWildHandEquivSetoid_r]
      let dCard := (h.1.filter (fun c ↦ c.2 = rankTwo)).card
      let D := canonicalDeuces dCard
      have hD := canonicalDeuces_spec (card_deuces_le_four h.1)
      have hdisj : Disjoint D (h.1.filter (fun c ↦ c.2 ≠ rankTwo)) := by
        refine Finset.disjoint_left.mpr fun c hcD hcN ↦ ?_
        exact (Finset.mem_filter.mp hcN).2 (hD.2 c hcD)
      have hunion : D ∪ (projectNonDeuce h.1).map embedNonDeuceEmb =
          D ∪ h.1.filter (fun c ↦ c.2 ≠ rankTwo) := by
        rw [map_embedNonDeuce_projectNonDeuce]
      change DeucesWildHandEquiv (D ∪ (projectNonDeuce h.1).map embedNonDeuceEmb) h.1
      rw [hunion]
      refine ⟨?_, 1, ?_⟩
      · have hsplit : h.1.val = (h.1.filter (fun c ↦ c.2 = rankTwo)).val +
            (h.1.filter (fun c ↦ c.2 ≠ rankTwo)).val :=
          (Multiset.filter_add_not (fun c : Card ↦ c.2 = rankTwo) h.1.val).symm
        rw [← Finset.disjUnion_eq_union D _ hdisj, Finset.disjUnion_val,
          Multiset.map_add, hsplit, Multiset.map_add]
        congr 1
        have hD_ranks : D.val.map Prod.snd = Multiset.replicate D.card rankTwo := by
          rw [Multiset.eq_replicate]
          refine ⟨by simp, fun r hr ↦ ?_⟩
          rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
          exact hD.2 c hc
        have hH_ranks : (h.1.filter (fun c ↦ c.2 = rankTwo)).val.map Prod.snd =
            Multiset.replicate dCard rankTwo := by
          rw [Multiset.eq_replicate]
          refine ⟨by simp [dCard, Finset.card_def], fun r hr ↦ ?_⟩
          rcases Multiset.mem_map.mp hr with ⟨c, hc, rfl⟩
          exact (Finset.mem_filter.mp hc).2
        rw [hD_ranks, hH_ranks, hD.1]
      · have hperm1 : permuteSuitEmb 1 = Function.Embedding.refl Card := by
          ext c
          · simp [permuteSuitEmb_apply]
          · simp [permuteSuitEmb_apply]
        rw [hperm1, Finset.map_refl]
        ext c
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hmem | ⟨hc, _⟩, hr1⟩
          · exact absurd (hD.2 _ hmem) hr1
          · exact ⟨hc, hr1⟩
        · rintro ⟨hc, hr⟩
          exact ⟨Or.inr ⟨hc, hr⟩, hr⟩
  right_inv p := by
    rcases p with ⟨d, q⟩
    induction q using Quotient.inductionOn with
    | h N =>
      let D := canonicalDeuces d.val
      let Ncard := N.1.map embedNonDeuceEmb
      have hD := canonicalDeuces_spec (Nat.le_of_lt_succ d.isLt)
      have hd_filt : (D ∪ Ncard).filter (fun c ↦ c.2 = rankTwo) = D := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_union, Ncard, Finset.mem_map, embedNonDeuceEmb,
          embedNonDeuce, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨hcD | ⟨⟨s', r', hr'⟩, _, rfl⟩, hr⟩
          · exact hcD
          · exact absurd hr hr'
        · intro hcD
          exact ⟨Or.inl hcD, hD.2 c hcD⟩
      have hd_eq : ((D ∪ Ncard).filter (fun c ↦ c.2 = rankTwo)).card = d.val := by
        rw [hd_filt, hD.1]
      have hd_fin : (⟨((D ∪ Ncard).filter (fun c ↦ c.2 = rankTwo)).card,
          Nat.lt_succ_of_le (card_deuces_le_four (D ∪ Ncard))⟩ : Fin 5) = d := Fin.ext hd_eq
      refine sigma_heq_ksubset hd_fin (quotient_ksubset_heq hd_fin _ _ ?_)
      apply Finset.map_injective embedNonDeuceEmb
      rw [map_embedNonDeuce_projectNonDeuce]
      ext c
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, embedNonDeuceEmb,
        embedNonDeuce, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hcD | hN, hr⟩
        · exact absurd (hD.2 c hcD) hr
        · exact hN
      · rintro ⟨⟨s', r', hr'⟩, hm, rfl⟩
        exact ⟨Or.inr ⟨⟨s', r', hr'⟩, hm, rfl⟩, hr'⟩

/-- There are `102,359` equivalence classes of initial hands in Deuces Wild (Section 3.2). -/
theorem card_deucesWildHandEquiv_quotient :
    Nat.card (Quotient initialDeucesWildSetoid) = 102359 := by
  classical
  rw [Nat.card_congr deucesWildQuotientEquiv, Nat.card_sigma]
  have hterm : ∀ d : Fin 5,
      Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm Suit)
        (KSubset NonDeuceRank (5 - d.val)))) * 24 =
        ∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 (5 - d.val) t := by
    intro d
    have hb := card_orbitRel_KSubset_mul_24 NonDeuceRank (5 - d.val)
    rw [card_nonDeuceRank] at hb
    exact hb
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := sum_tupleOrbitCount_12
  have hsum : (∑ d : Fin 5, ∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 (5 - d.val) t) =
      102359 * 24 := by
    rw [Fin.sum_univ_five]
    change (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 5 t) +
      (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 4 t) +
      (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 3 t) +
      (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 2 t) +
      (∑ t ∈ allDistinct4Tuples, tupleOrbitCount 12 1 t) = 102359 * 24
    rw [hs5, hs4, hs3, hs2, hs1]
  have hmul : (∑ d : Fin 5,
      Nat.card (Quotient (MulAction.orbitRel (Equiv.Perm Suit)
        (KSubset NonDeuceRank (5 - d.val))))) * 24 = 102359 * 24 := by
    rw [Finset.sum_mul, Finset.sum_congr rfl fun d _ ↦ hterm d]
    exact hsum
  omega

end EquivalenceClassCounts

section RoyalFlushAndOptimalStrategy

private def royalFlushOfSuit (s : Suit) : Finset Card :=
  {(s, rankAce), (s, rankKing), (s, rankQueen), (s, rankJack), (s, rankTen)}

private def allRoyalFlushes : Finset (Finset Card) :=
  Finset.univ.image royalFlushOfSuit

private lemma royalFlushOfSuit_injective : Function.Injective royalFlushOfSuit := by
  intro s₁ s₂ h
  have hm : (s₁, rankAce) ∈ royalFlushOfSuit s₂ := h ▸ (by simp [royalFlushOfSuit])
  simp only [royalFlushOfSuit, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl

private lemma straightHigh?_five_eq_some_twelve {r1 r2 r3 r4 r5 : ℕ}
    (h : straightHigh? [r1, r2, r3, r4, r5] = some 12) :
    r1 = 12 ∧ r2 = 11 ∧ r3 = 10 ∧ r4 = 9 ∧ r5 = 8 := by
  have hst : ¬ (r1 = 12 ∧ r2 = 3 ∧ r3 = 2 ∧ r4 = 1 ∧ r5 = 0) →
      straightHigh? [r1, r2, r3, r4, r5] =
        if r1 = r2 + 1 ∧ r2 = r3 + 1 ∧ r3 = r4 + 1 ∧ r4 = r5 + 1 then some r1 else none := by
    intro hw
    rcases r1 with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r1'
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rcases r2 with _ | _ | _ | _ | r2'
      · rfl
      · rfl
      · rfl
      · rcases r3 with _ | _ | _ | r3'
        · rfl
        · rfl
        · rcases r4 with _ | _ | r4'
          · rfl
          · rcases r5 with _ | r5'
            · exact absurd ⟨rfl, rfl, rfl, rfl, rfl⟩ hw
            · rfl
          · rfl
        · rfl
      · rfl
    · rfl
  by_cases hw : r1 = 12 ∧ r2 = 3 ∧ r3 = 2 ∧ r4 = 1 ∧ r5 = 0
  · rcases hw with ⟨rfl, rfl, rfl, rfl, rfl⟩
    have h3 : straightHigh? [12, 3, 2, 1, 0] = some 3 := rfl
    rw [h3] at h
    cases h
  · rw [hst hw] at h
    split_ifs at h with hstep
    · cases h
      omega

private lemma evalFromRanksAndFlush_straightFlush_imp {rs : List ℕ} {fl : Bool}
    (hlen : rs.length = 5) :
    evalFromRanksAndFlush rs fl = ⟨.straightFlush, [12]⟩ →
    fl = true ∧ straightHigh? rs = some 12 := by
  have hdef : evalFromRanksAndFlush rs fl =
      match sortGroups (groupRuns rs) with
      | [(4, rQuad), (1, rKicker)] => ⟨.fourOfAKind, [rQuad, rKicker]⟩
      | [(3, rTrips), (2, rPair)] => ⟨.fullHouse, [rTrips, rPair]⟩
      | [(3, rTrips), (1, k1), (1, k2)] => ⟨.threeOfAKind, [rTrips, k1, k2]⟩
      | [(2, rHi), (2, rLo), (1, rKicker)] => ⟨.twoPair, [rHi, rLo, rKicker]⟩
      | [(2, rPair), (1, k1), (1, k2), (1, k3)] => ⟨.onePair, [rPair, k1, k2, k3]⟩
      | _ =>
        match fl, straightHigh? rs with
        | true, some hi => ⟨.straightFlush, [hi]⟩
        | true, none => ⟨.flush, rs⟩
        | false, some hi => ⟨.straight, [hi]⟩
        | false, none => ⟨.highCard, rs⟩ := by
    change (if rs.length ≠ 5 then ⊥ else _) = _
    exact ite_eq_right_iff.mpr fun h ↦ absurd hlen h
  intro heval
  rw [hdef] at heval
  split at heval
  · cases (congrArg HandRank.category heval)
  · cases (congrArg HandRank.category heval)
  · cases (congrArg HandRank.category heval)
  · cases (congrArg HandRank.category heval)
  · cases (congrArg HandRank.category heval)
  · cases hfl : fl with
    | false =>
      rw [hfl] at heval
      cases hsh : straightHigh? rs with
      | none => rw [hsh] at heval; cases (congrArg HandRank.category heval)
      | some hi => rw [hsh] at heval; cases (congrArg HandRank.category heval)
    | true =>
      rw [hfl] at heval
      cases hsh : straightHigh? rs with
      | none => rw [hsh] at heval; cases (congrArg HandRank.category heval)
      | some hi =>
        rw [hsh] at heval
        have h12 : hi = 12 := by
          have hk := congrArg HandRank.kickers heval
          simpa using hk
        exact ⟨rfl, h12 ▸ rfl⟩

private lemma mem_initialHands_and_royal_iff {h : Finset Card} :
    (h ∈ initialHands ∧ jacksOrBetterPayout h = 800) ↔ h ∈ allRoyalFlushes := by
  constructor
  · rintro ⟨hh₀, hpay⟩
    simp only [jacksOrBetterPayout] at hpay
    split at hpay
    · rename_i heval
      have hcard : h.card = 5 := mem_initialHands.mp hh₀
      have hsr_eq : sortedRanks h = sortRanksDesc ((h.sort cardLe).map (fun c ↦ (c.2 : ℕ))) := rfl
      have hlen : (sortedRanks h).length = 5 := by
        rw [hsr_eq, (perm_sortRanksDesc _).length_eq, List.length_map, Finset.length_sort, hcard]
      have hsf := evalFromRanksAndFlush_straightFlush_imp hlen heval
      have hsame : allSameSuit h = true := by
        have hfl := hsf.1
        change (decide (h.card = 5) && allSameSuit h) = true at hfl
        rw [Bool.and_eq_true] at hfl
        exact hfl.2
      obtain ⟨s, hs⟩ := (allSameSuit_eq_true_iff h).mp hsame
      have hsr : sortedRanks h = [12, 11, 10, 9, 8] := by
        have hsh := hsf.2
        rcases hsr_eq2 : sortedRanks h with
          _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, _ | ⟨r4, _ | ⟨r5, _ | _⟩⟩⟩⟩⟩ <;>
          simp [hsr_eq2] at hlen
        rw [hsr_eq2] at hsh
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := straightHigh?_five_eq_some_twelve hsh
        rfl
      have hmem_rank : ∀ r ∈ [12, 11, 10, 9, 8], ∃ c ∈ h, (c.2 : ℕ) = r := by
        intro r hr
        have hr' : r ∈ (h.sort cardLe).map (fun c ↦ (c.2 : ℕ)) := by
          rw [← (perm_sortRanksDesc _).mem_iff]
          change r ∈ sortedRanks h
          rw [hsr]
          exact hr
        rcases List.mem_map.mp hr' with ⟨c, hc, rfl⟩
        exact ⟨c, (Finset.mem_sort cardLe).mp hc, rfl⟩
      have hsub : royalFlushOfSuit s ⊆ h := by
        intro c hc
        simp only [royalFlushOfSuit, Finset.mem_insert, Finset.mem_singleton] at hc
        have hcard_mem : ∀ (rk : Rank), (∃ c' ∈ h, (c'.2 : ℕ) = rk.val) → (s, rk) ∈ h := by
          rintro rk ⟨c', hc', hrk⟩
          have hcs : c'.1 = s := hs c' hc'
          have hcr : c'.2 = rk := Fin.ext hrk
          have hceq : c' = (s, rk) := Prod.ext hcs hcr
          exact hceq ▸ hc'
        rcases hc with rfl | rfl | rfl | rfl | rfl
        · exact hcard_mem rankAce (hmem_rank 12 (by simp))
        · exact hcard_mem rankKing (hmem_rank 11 (by simp))
        · exact hcard_mem rankQueen (hmem_rank 10 (by simp))
        · exact hcard_mem rankJack (hmem_rank 9 (by simp))
        · exact hcard_mem rankTen (hmem_rank 8 (by simp))
      have hrf_card : (royalFlushOfSuit s).card = 5 := by
        cases s
        · decide
        · decide
        · decide
        · decide
      have heq : royalFlushOfSuit s = h := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, heq⟩
    · simp at hpay
    · simp at hpay
    · simp at hpay
    · simp at hpay
    · simp at hpay
    · simp at hpay
    · simp at hpay
    · split_ifs at hpay
      · simp at hpay
    · simp at hpay
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨s, _, rfl⟩
    rw [mem_initialHands]
    simp only [jacksOrBetterPayout, royalFlushOfSuit]
    cases s
    · rw [evalHand5_eq_evalHandList (l := [cardClub rankAce, cardClub rankKing,
        cardClub rankQueen, cardClub rankJack, cardClub rankTen]) (by decide)]
      decide
    · rw [evalHand5_eq_evalHandList (l := [cardDiamond rankAce, cardDiamond rankKing,
        cardDiamond rankQueen, cardDiamond rankJack, cardDiamond rankTen]) (by decide)]
      decide
    · rw [evalHand5_eq_evalHandList (l := [cardHeart rankAce, cardHeart rankKing,
        cardHeart rankQueen, cardHeart rankJack, cardHeart rankTen]) (by decide)]
      decide
    · rw [evalHand5_eq_evalHandList (l := [cardSpade rankAce, cardSpade rankKing,
        cardSpade rankQueen, cardSpade rankJack, cardSpade rankTen]) (by decide)]
      decide

/-- Exactly `4` of the `2,598,960` initial 5-card hands are dealt royal flushes (Section 3.1). -/
theorem dealt_royalFlush_card :
    (initialHands.filter (fun h ↦ jacksOrBetterPayout h = 800)).card = 4 := by
  have hfilt : initialHands.filter (fun h ↦ jacksOrBetterPayout h = 800) = allRoyalFlushes := by
    ext h
    rw [Finset.mem_filter, mem_initialHands_and_royal_iff]
  rw [hfilt, allRoyalFlushes, Finset.card_image_of_injective _ royalFlushOfSuit_injective,
    Finset.card_univ, card_suit]

/-- The probability of being dealt a royal flush on the initial deal is `4 / 2598960 = 1 / 649740`
(Section 3.1). -/
theorem dealt_royalFlush_prob (strat : Finset Card → Finset Card) (n : ℕ) :
    (videoPokerMeasure strat n).real {ω : VideoPokerOmega n | jacksOrBetterPayout ω.1 = 800} =
      4 / 2598960 := by
  let S : Set (VideoPokerOmega n) := {ω | jacksOrBetterPayout ω.1 = 800}
  have hm : MeasurableSet S := MeasurableSet.of_discrete
  have hreal : (videoPokerMeasure strat n).real S =
      ∫ ω, S.indicator (fun _ : VideoPokerOmega n ↦ (1 : ℝ)) ω ∂videoPokerMeasure strat n := by
    rw [MeasureTheory.Measure.real_def]
    exact (integral_indicator_one hm).symm
  change (videoPokerMeasure strat n).real S = 4 / 2598960
  rw [hreal]
  have hind : S.indicator (fun _ : VideoPokerOmega n ↦ (1 : ℝ)) =
      fun ω ↦ if jacksOrBetterPayout ω.1 = 800 then (1 : ℝ) else 0 := by
    ext ω
    simp [S, Set.indicator]
  rw [hind, videoPokerMeasure_integral_eq_sum]
  dsimp only
  have hterm : ∀ h₀ ∈ initialHands,
      (∑ _d ∈ validDraws strat n h₀,
        ((2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (strat h₀)).card : ℝ)⁻¹ ^ n) *
          (if jacksOrBetterPayout h₀ = 800 then (1 : ℝ) else 0)) =
      (2598960 : ℝ)⁻¹ * (if jacksOrBetterPayout h₀ = 800 then (1 : ℝ) else 0) := by
    intro h₀ hh₀
    rw [Finset.sum_const, validDraws_card, nsmul_eq_mul, Nat.cast_pow]
    have hc : ((drawCandidates h₀ (strat h₀)).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (strat h₀)).card_pos.ne'
    field_simp
    rw [one_div, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum : (∑ h₀ ∈ initialHands, if jacksOrBetterPayout h₀ = 800 then (1 : ℝ) else 0) = 4 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one,
      dealt_royalFlush_card]
    norm_num
  rw [hsum]
  norm_num

/-- Every payout function admits a deterministic hold strategy maximizing conditional expected
return on every initial hand and therefore maximizing overall expected $n$-play return. -/
theorem exists_optimal_strategy (payout : Finset Card → ℕ) :
    ∃ strat : Finset Card → Finset Card,
      (∀ h₀ ∈ initialHands, strat h₀ ⊆ h₀) ∧
      (∀ h₀ ∈ initialHands, ∀ hold ∈ holdChoices h₀,
        singlePlayCondMean payout (fun _ ↦ hold) h₀ ≤ singlePlayCondMean payout strat h₀) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ (strat' : Finset Card → Finset Card),
        (∀ h₀ ∈ initialHands, strat' h₀ ⊆ h₀) →
        (videoPokerMeasure strat' n)[sampleMean (vpReturn payout strat')] ≤
          (videoPokerMeasure strat n)[sampleMean (vpReturn payout strat)]) := by
  classical
  have hex_h₀ : ∀ h₀ : Finset Card,
      ∃ hold ∈ holdChoices h₀, ∀ hold' ∈ holdChoices h₀,
        singlePlayCondMean payout (fun _ ↦ hold') h₀ ≤
          singlePlayCondMean payout (fun _ ↦ hold) h₀ := by
    intro h₀
    have hne : (holdChoices h₀).Nonempty := ⟨∅, mem_holdChoices.mpr (Finset.empty_subset h₀)⟩
    obtain ⟨hold, hmem, hmax⟩ := Finset.exists_max_image (holdChoices h₀)
      (fun hold ↦ singlePlayCondMean payout (fun _ ↦ hold) h₀) hne
    exact ⟨hold, hmem, hmax⟩
  choose strat hstrat_mem hstrat_max using hex_h₀
  refine ⟨strat, fun h₀ _ ↦ mem_holdChoices.mp (hstrat_mem h₀), ?_, ?_⟩
  · intro h₀ _ hold hhold
    have heq : singlePlayCondMean payout strat h₀ =
        singlePlayCondMean payout (fun _ ↦ strat h₀) h₀ := by
      simp [singlePlayCondMean_def]
    rw [heq]
    exact hstrat_max h₀ hold hhold
  · intro n hn strat' hsub'
    have hmean_eq : ∀ s : Finset Card → Finset Card,
        (videoPokerMeasure s n)[sampleMean (vpReturn payout s)] =
          (2598960 : ℝ)⁻¹ * ∑ h₀ ∈ initialHands, singlePlayCondMean payout s h₀ := by
      intro s
      rw [exchangeable_integral_sampleMean hn (videoPoker_isExchangeable payout s n)
        ((videoPokerMeasure_memLp s n _).integrable one_le_two)]
      rw [← integral_condExp (dealSigma_le n)]
      rw [integral_congr_ae (videoPoker_condExp_vpReturn_dealSigma payout s ⟨0, hn⟩)]
      rw [videoPokerMeasure_integral_eq_sum]
      dsimp only
      have hterm : ∀ h₀ ∈ initialHands,
          (∑ _d ∈ validDraws s n h₀,
            ((2598960 : ℝ)⁻¹ * ((drawCandidates h₀ (s h₀)).card : ℝ)⁻¹ ^ n) *
              singlePlayCondMean payout s h₀) =
          (2598960 : ℝ)⁻¹ * singlePlayCondMean payout s h₀ := by
        intro h₀ hh₀
        rw [Finset.sum_const, validDraws_card, nsmul_eq_mul, Nat.cast_pow]
        have hc : ((drawCandidates h₀ (s h₀)).card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (drawCandidates_nonempty hh₀ (s h₀)).card_pos.ne'
        field_simp
        rw [one_div, ← mul_pow, mul_inv_cancel₀ hc, one_pow, one_mul]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    rw [hmean_eq strat', hmean_eq strat]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h₀ hh₀ ↦ ?_) (by norm_num)
    have hmem' : strat' h₀ ∈ holdChoices h₀ := mem_holdChoices.mpr (hsub' h₀ hh₀)
    have heq' : singlePlayCondMean payout strat' h₀ =
        singlePlayCondMean payout (fun _ ↦ strat' h₀) h₀ := by
      simp [singlePlayCondMean_def]
    have heq : singlePlayCondMean payout strat h₀ =
        singlePlayCondMean payout (fun _ ↦ strat h₀) h₀ := by
      simp [singlePlayCondMean_def]
    rw [heq', heq]
    exact hstrat_max h₀ (strat' h₀) hmem'

private lemma singlePlayCondMean_map_permuteSuit (payout : Finset Card → ℕ)
    (hPay : ∀ σ : Equiv.Perm Suit, ∀ h : Finset Card,
      payout (h.map (permuteSuitEmb σ)) = payout h)
    (σ : Equiv.Perm Suit) (h₀ hold : Finset Card) :
    singlePlayCondMean payout (fun _ ↦ hold.map (permuteSuitEmb σ))
      (h₀.map (permuteSuitEmb σ)) =
    singlePlayCondMean payout (fun _ ↦ hold) h₀ := by
  have hmap_draw : (drawCandidates h₀ hold).map
      (Finset.mapEmbedding (permuteSuitEmb σ)).toEmbedding =
      drawCandidates (h₀.map (permuteSuitEmb σ)) (hold.map (permuteSuitEmb σ)) := by
    ext d'
    simp only [Finset.mem_map, Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding,
      mem_drawCandidates]
    constructor
    · rintro ⟨d, ⟨hdisj, hcard⟩, rfl⟩
      refine ⟨Finset.disjoint_left.mpr fun c hc hc₂ ↦ ?_, by simp [hcard]⟩
      rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      rcases Finset.mem_map.mp hc₂ with ⟨c₁, hc₁, hEq⟩
      have hc01 : c₁ = c₀ := (permuteSuitEmb σ).injective hEq
      exact Finset.disjoint_left.mp hdisj hc₀ (hc01 ▸ hc₁)
    · rintro ⟨hdisj', hcard'⟩
      refine ⟨d'.map (permuteSuitEmb σ.symm), ⟨Finset.disjoint_left.mpr fun c hc hc₁ ↦ ?_,
        by simp [hcard']⟩, by
          ext ⟨s, r⟩
          simp only [Finset.mem_map, permuteSuitEmb_apply]
          exact ⟨fun ⟨⟨s₀, r₀⟩, ⟨⟨s₁, r₁⟩, h₁, h₂⟩, h₃⟩ ↦ by
            simp only [Prod.mk.injEq] at h₂ h₃
            rcases h₂ with ⟨rfl, rfl⟩; rcases h₃ with ⟨rfl, rfl⟩
            simpa using h₁,
            fun hsr ↦ ⟨(σ.symm s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩⟩⟩
      rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, hEq⟩
      have hmem' : permuteSuitEmb σ ((permuteSuitEmb σ.symm) c₀) ∈ h₀.map (permuteSuitEmb σ) := by
        rw [hEq]
        exact Finset.mem_map_of_mem _ hc₁
      have heq_c : permuteSuitEmb σ ((permuteSuitEmb σ.symm) c₀) = c₀ := by
        simp [permuteSuitEmb_apply]
      rw [heq_c] at hmem'
      exact Finset.disjoint_left.mp hdisj' hc₀ hmem'
  have hcard_eq : (drawCandidates (h₀.map (permuteSuitEmb σ)) (hold.map (permuteSuitEmb σ))).card =
      (drawCandidates h₀ hold).card := by
    rw [← hmap_draw, Finset.card_map]
  rw [singlePlayCondMean_def, singlePlayCondMean_def, hcard_eq, ← hmap_draw, Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hun : (hold ∪ d).map (permuteSuitEmb σ) =
      hold.map (permuteSuitEmb σ) ∪ d.map (permuteSuitEmb σ) :=
    Finset.map_union (f := permuteSuitEmb σ) hold d
  simp only [Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding, ← hun, hPay σ]

private lemma singlePlayCondSecondMoment_map_permuteSuit (payout : Finset Card → ℕ)
    (hPay : ∀ σ : Equiv.Perm Suit, ∀ h : Finset Card,
      payout (h.map (permuteSuitEmb σ)) = payout h)
    (σ : Equiv.Perm Suit) (h₀ hold : Finset Card) :
    singlePlayCondSecondMoment payout (fun _ ↦ hold.map (permuteSuitEmb σ))
      (h₀.map (permuteSuitEmb σ)) =
    singlePlayCondSecondMoment payout (fun _ ↦ hold) h₀ := by
  have hmap_draw : (drawCandidates h₀ hold).map
      (Finset.mapEmbedding (permuteSuitEmb σ)).toEmbedding =
      drawCandidates (h₀.map (permuteSuitEmb σ)) (hold.map (permuteSuitEmb σ)) := by
    ext d'
    simp only [Finset.mem_map, Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding,
      mem_drawCandidates]
    constructor
    · rintro ⟨d, ⟨hdisj, hcard⟩, rfl⟩
      refine ⟨Finset.disjoint_left.mpr fun c hc hc₂ ↦ ?_, by simp [hcard]⟩
      rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, rfl⟩
      rcases Finset.mem_map.mp hc₂ with ⟨c₁, hc₁, hEq⟩
      exact Finset.disjoint_left.mp hdisj hc₀ (((permuteSuitEmb σ).injective hEq) ▸ hc₁)
    · rintro ⟨hdisj', hcard'⟩
      refine ⟨d'.map (permuteSuitEmb σ.symm), ⟨Finset.disjoint_left.mpr fun c hc hc₁ ↦ ?_,
        by simp [hcard']⟩, by
          ext ⟨s, r⟩
          simp only [Finset.mem_map, permuteSuitEmb_apply]
          exact ⟨fun ⟨⟨s₀, r₀⟩, ⟨⟨s₁, r₁⟩, h₁, h₂⟩, h₃⟩ ↦ by
            simp only [Prod.mk.injEq] at h₂ h₃
            rcases h₂ with ⟨rfl, rfl⟩; rcases h₃ with ⟨rfl, rfl⟩
            simpa using h₁,
            fun hsr ↦ ⟨(σ.symm s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩⟩⟩
      rcases Finset.mem_map.mp hc with ⟨c₀, hc₀, hEq⟩
      have hmem' : permuteSuitEmb σ ((permuteSuitEmb σ.symm) c₀) ∈ h₀.map (permuteSuitEmb σ) := by
        rw [hEq]; exact Finset.mem_map_of_mem _ hc₁
      have heq_c : permuteSuitEmb σ ((permuteSuitEmb σ.symm) c₀) = c₀ := by
        simp [permuteSuitEmb_apply]
      rw [heq_c] at hmem'
      exact Finset.disjoint_left.mp hdisj' hc₀ hmem'
  have hcard_eq : (drawCandidates (h₀.map (permuteSuitEmb σ)) (hold.map (permuteSuitEmb σ))).card =
      (drawCandidates h₀ hold).card := by
    rw [← hmap_draw, Finset.card_map]
  rw [singlePlayCondSecondMoment_def, singlePlayCondSecondMoment_def, hcard_eq, ← hmap_draw,
    Finset.sum_map]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hun : (hold ∪ d).map (permuteSuitEmb σ) =
      hold.map (permuteSuitEmb σ) ∪ d.map (permuteSuitEmb σ) :=
    Finset.map_union (f := permuteSuitEmb σ) hold d
  simp only [Finset.mapEmbedding_apply, RelEmbedding.coe_toEmbedding, ← hun, hPay σ]

private def jacksOrBetterListPayout (l : List Card) : ℕ :=
  match evalHandList l with
  | ⟨.straightFlush, [12]⟩ => 800
  | ⟨.straightFlush, _⟩ => 50
  | ⟨.fourOfAKind, _⟩ => 25
  | ⟨.fullHouse, _⟩ => 9
  | ⟨.flush, _⟩ => 6
  | ⟨.straight, _⟩ => 4
  | ⟨.threeOfAKind, _⟩ => 3
  | ⟨.twoPair, _⟩ => 2
  | ⟨.onePair, p :: _⟩ => if rankJack.val ≤ p then 1 else 0
  | _ => 0

private lemma jacksOrBetterPayout_eq_listPayout {h : Finset Card} {l : List Card}
    (hl : h.val = ↑l) : jacksOrBetterPayout h = jacksOrBetterListPayout l := by
  rw [jacksOrBetterPayout_def, evalHand5_eq_evalHandList hl]
  rfl

/-- When a suit-invariant game happens to have a strictly unique optimal hold on every initial
hand, any optimal deterministic strategy is automatically suit-equivariant. Note that full-pay
9/6 Jacks or Better (Section 3.1) does *not* satisfy strict hold uniqueness on every hand (see
`job_tied_optimal_holds_example`); rather, Section 3.1 states essential uniqueness of the return
distribution (`R_1`), for which `optimal_singlePlayCondMean_invariant` suffices. -/
theorem suitEquivariant_of_unique_optimal_hold (payout : Finset Card → ℕ)
    (hPay : ∀ σ : Equiv.Perm Suit, ∀ h : Finset Card,
      payout (h.map (permuteSuitEmb σ)) = payout h)
    (strat : Finset Card → Finset Card)
    (hSub : ∀ h₀ ∈ initialHands, strat h₀ ⊆ h₀)
    (hUniq : ∀ h₀ ∈ initialHands, ∀ hold ∈ holdChoices h₀, hold ≠ strat h₀ →
      singlePlayCondMean payout (fun _ ↦ hold) h₀ < singlePlayCondMean payout strat h₀) :
    ∀ (σ : Equiv.Perm Suit) {h₀ : Finset Card}, h₀ ∈ initialHands →
      strat (h₀.map (permuteSuitEmb σ)) = (strat h₀).map (permuteSuitEmb σ) := by
  intro σ h₀ hh₀
  have hh₀' : h₀.map (permuteSuitEmb σ) ∈ initialHands := by
    rw [mem_initialHands, Finset.card_map]
    exact mem_initialHands.mp hh₀
  have hcand_sub : (strat h₀).map (permuteSuitEmb σ) ∈ holdChoices (h₀.map (permuteSuitEmb σ)) := by
    rw [mem_holdChoices]
    exact Finset.map_subset_map.mpr (hSub h₀ hh₀)
  by_contra hne
  have hlt1 := hUniq (h₀.map (permuteSuitEmb σ)) hh₀' ((strat h₀).map (permuteSuitEmb σ))
    hcand_sub (Ne.symm hne)
  let backHold : Finset Card := (strat (h₀.map (permuteSuitEmb σ))).map (permuteSuitEmb σ.symm)
  have hback_map : backHold.map (permuteSuitEmb σ) = strat (h₀.map (permuteSuitEmb σ)) := by
    ext ⟨s, r⟩
    simp only [backHold, Finset.mem_map, permuteSuitEmb_apply]
    exact ⟨fun ⟨⟨s₀, r₀⟩, ⟨⟨s₁, r₁⟩, h₁, h₂⟩, h₃⟩ ↦ by
      simp only [Prod.mk.injEq] at h₂ h₃
      rcases h₂ with ⟨rfl, rfl⟩; rcases h₃ with ⟨rfl, rfl⟩
      simpa using h₁,
      fun hsr ↦ ⟨(σ.symm s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩⟩
  have hback_sub : backHold ∈ holdChoices h₀ := by
    rw [mem_holdChoices]
    intro c hc
    rcases Finset.mem_map.mp hc with ⟨c', hc', rfl⟩
    have hc'' := hSub (h₀.map (permuteSuitEmb σ)) hh₀' hc'
    rcases Finset.mem_map.mp hc'' with ⟨c₀, hc₀, hEq⟩
    simp only [permuteSuitEmb_apply] at hEq
    subst hEq
    simpa [permuteSuitEmb_apply] using hc₀
  have hback_ne : backHold ≠ strat h₀ := by
    intro heq
    apply hne
    rw [← hback_map, heq]
  have hlt2 := hUniq h₀ hh₀ backHold hback_sub hback_ne
  have heq_a : singlePlayCondMean payout (fun _ ↦ (strat h₀).map (permuteSuitEmb σ))
      (h₀.map (permuteSuitEmb σ)) = singlePlayCondMean payout strat h₀ := by
    rw [singlePlayCondMean_map_permuteSuit payout hPay σ h₀ (strat h₀)]
    simp [singlePlayCondMean_def]
  have heq_b : singlePlayCondMean payout strat (h₀.map (permuteSuitEmb σ)) =
      singlePlayCondMean payout (fun _ ↦ backHold) h₀ := by
    have h1 : singlePlayCondMean payout strat (h₀.map (permuteSuitEmb σ)) =
        singlePlayCondMean payout (fun _ ↦ backHold.map (permuteSuitEmb σ))
          (h₀.map (permuteSuitEmb σ)) := by
      simp [singlePlayCondMean_def, hback_map]
    rw [h1, singlePlayCondMean_map_permuteSuit payout hPay σ h₀ backHold]
  linarith

/-- For any suit-invariant game, every EV-maximizing deterministic hold strategy automatically
has `HandEquiv`-invariant single-play conditional expected return (without requiring hold-level
suit-equivariance). -/
theorem optimal_singlePlayCondMean_invariant (payout : Finset Card → ℕ)
    (hPay : ∀ σ : Equiv.Perm Suit, ∀ h : Finset Card,
      payout (h.map (permuteSuitEmb σ)) = payout h)
    (strat : Finset Card → Finset Card)
    (hSub : ∀ h₀ ∈ initialHands, strat h₀ ⊆ h₀)
    (hOpt : ∀ h₀ ∈ initialHands, ∀ hold ∈ holdChoices h₀,
      singlePlayCondMean payout (fun _ ↦ hold) h₀ ≤ singlePlayCondMean payout strat h₀) :
    ∀ h₁ ∈ initialHands, ∀ h₂ ∈ initialHands, handEquivSetoid.r h₁ h₂ →
      singlePlayCondMean payout strat h₁ = singlePlayCondMean payout strat h₂ := by
  intro h₁ hh₁ h₂ hh₂ hr
  rw [handEquivSetoid_r] at hr
  rcases hr with ⟨σ, rfl⟩
  have hcand₁ : (strat h₁).map (permuteSuitEmb σ) ∈
      holdChoices (h₁.map (permuteSuitEmb σ)) := by
    rw [mem_holdChoices]
    exact Finset.map_subset_map.mpr (hSub h₁ hh₁)
  have hle₁ : singlePlayCondMean payout strat h₁ ≤
      singlePlayCondMean payout strat (h₁.map (permuteSuitEmb σ)) := by
    have heq : singlePlayCondMean payout (fun _ ↦ (strat h₁).map (permuteSuitEmb σ))
        (h₁.map (permuteSuitEmb σ)) = singlePlayCondMean payout strat h₁ := by
      rw [singlePlayCondMean_map_permuteSuit payout hPay σ h₁ (strat h₁)]
      simp [singlePlayCondMean_def]
    exact heq ▸ hOpt (h₁.map (permuteSuitEmb σ)) hh₂ ((strat h₁).map (permuteSuitEmb σ)) hcand₁
  let backHold : Finset Card := (strat (h₁.map (permuteSuitEmb σ))).map (permuteSuitEmb σ.symm)
  have hback_map : backHold.map (permuteSuitEmb σ) = strat (h₁.map (permuteSuitEmb σ)) := by
    ext ⟨s, r⟩
    simp only [backHold, Finset.mem_map, permuteSuitEmb_apply]
    exact ⟨fun ⟨⟨s₀, r₀⟩, ⟨⟨s₁, r₁⟩, h₁', h₂'⟩, h₃'⟩ ↦ by
      simp only [Prod.mk.injEq] at h₂' h₃'
      rcases h₂' with ⟨rfl, rfl⟩; rcases h₃' with ⟨rfl, rfl⟩
      simpa using h₁',
      fun hsr ↦ ⟨(σ.symm s, r), ⟨(s, r), hsr, rfl⟩, by simp⟩⟩
  have hback_sub : backHold ∈ holdChoices h₁ := by
    rw [mem_holdChoices]
    intro c hc
    rcases Finset.mem_map.mp hc with ⟨c', hc', rfl⟩
    have hc'' := hSub (h₁.map (permuteSuitEmb σ)) hh₂ hc'
    rcases Finset.mem_map.mp hc'' with ⟨c₀, hc₀, hEq⟩
    simp only [permuteSuitEmb_apply] at hEq
    subst hEq
    simpa [permuteSuitEmb_apply] using hc₀
  have hle₂ : singlePlayCondMean payout strat (h₁.map (permuteSuitEmb σ)) ≤
      singlePlayCondMean payout strat h₁ := by
    have heq : singlePlayCondMean payout strat (h₁.map (permuteSuitEmb σ)) =
        singlePlayCondMean payout (fun _ ↦ backHold) h₁ := by
      have h1 : singlePlayCondMean payout strat (h₁.map (permuteSuitEmb σ)) =
          singlePlayCondMean payout (fun _ ↦ backHold.map (permuteSuitEmb σ))
            (h₁.map (permuteSuitEmb σ)) := by
        simp [singlePlayCondMean_def, hback_map]
      rw [h1, singlePlayCondMean_map_permuteSuit payout hPay σ h₁ backHold]
    exact heq ▸ hOpt h₁ hh₁ backHold hback_sub
  exact le_antisymm hle₁ hle₂

/-- Sample Jacks or Better hand `10♠-10♥-J♣-Q♦-K♣` with tied 4-to-a-straight holds
(counterexample to hold-level uniqueness in Section 3.1). -/
def sampleTiedJobHand : Finset Card :=
  {cardSpade rankTen, cardHeart rankTen, cardClub rankJack, cardDiamond rankQueen,
    cardClub rankKing}

/-- First tied 4-to-a-straight hold `{10♠, J♣, Q♦, K♣}` in `sampleTiedJobHand`. -/
def sampleTiedJobHold1 : Finset Card :=
  {cardSpade rankTen, cardClub rankJack, cardDiamond rankQueen, cardClub rankKing}

/-- Second tied 4-to-a-straight hold `{10♥, J♣, Q♦, K♣}` in `sampleTiedJobHand`. -/
def sampleTiedJobHold2 : Finset Card :=
  {cardHeart rankTen, cardClub rankJack, cardDiamond rankQueen, cardClub rankKing}

/-- Defining equation for `sampleTiedJobHand`. -/
lemma sampleTiedJobHand_def :
    sampleTiedJobHand =
      {cardSpade rankTen, cardHeart rankTen, cardClub rankJack, cardDiamond rankQueen,
        cardClub rankKing} := by
  unfold sampleTiedJobHand; rfl

/-- Defining equation for `sampleTiedJobHold1`. -/
lemma sampleTiedJobHold1_def :
    sampleTiedJobHold1 =
      {cardSpade rankTen, cardClub rankJack, cardDiamond rankQueen, cardClub rankKing} := by
  unfold sampleTiedJobHold1; rfl

/-- Defining equation for `sampleTiedJobHold2`. -/
lemma sampleTiedJobHold2_def :
    sampleTiedJobHold2 =
      {cardHeart rankTen, cardClub rankJack, cardDiamond rankQueen, cardClub rankKing} := by
  unfold sampleTiedJobHold2; rfl

/-- On `10♠-10♥-J♣-Q♦-K♣`, swapping `♠ ↔ ♥` fixes the dealt hand while interchanging the two
4-to-a-straight holds `{10♠, J♣, Q♦, K♣}` and `{10♥, J♣, Q♦, K♣}`; both give identical expected
return `41 / 47` and equal conditional second moments, so any strategy picking either tied hold
breaks hold-level suit-equivariance while preserving conditional moments. -/
theorem job_tied_optimal_holds_example :
    sampleTiedJobHand ∈ initialHands ∧
    sampleTiedJobHold1 ∈ holdChoices sampleTiedJobHand ∧
    sampleTiedJobHold2 ∈ holdChoices sampleTiedJobHand ∧
    sampleTiedJobHold1 ≠ sampleTiedJobHold2 ∧
    sampleTiedJobHand.map (permuteSuitEmb (Equiv.swap .spades .hearts)) = sampleTiedJobHand ∧
    sampleTiedJobHold1.map (permuteSuitEmb (Equiv.swap .spades .hearts)) = sampleTiedJobHold2 ∧
    singlePlayCondMean jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold1) sampleTiedJobHand =
      41 / 47 ∧
    singlePlayCondMean jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold2) sampleTiedJobHand =
      41 / 47 ∧
    singlePlayCondSecondMoment jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold1) sampleTiedJobHand =
      singlePlayCondSecondMoment jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold2)
        sampleTiedJobHand := by
  have hmem : sampleTiedJobHand ∈ initialHands := by
    rw [mem_initialHands]; decide
  have hc1 : sampleTiedJobHold1 ∈ holdChoices sampleTiedJobHand := by
    rw [mem_holdChoices]; decide
  have hc2 : sampleTiedJobHold2 ∈ holdChoices sampleTiedJobHand := by
    rw [mem_holdChoices]; decide
  have hne : sampleTiedJobHold1 ≠ sampleTiedJobHold2 := by decide
  have hfix : sampleTiedJobHand.map (permuteSuitEmb (Equiv.swap .spades .hearts)) =
      sampleTiedJobHand := by
    decide
  have hswap : sampleTiedJobHold1.map (permuteSuitEmb (Equiv.swap .spades .hearts)) =
      sampleTiedJobHold2 := by
    decide
  have hev1 : singlePlayCondMean jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold1)
      sampleTiedJobHand = 41 / 47 := by
    have hdraw_eq : drawCandidates sampleTiedJobHand sampleTiedJobHold1 =
        (remainingDeck sampleTiedJobHand).image (fun c ↦ ({c} : Finset Card)) := by
      rw [drawCandidates_def, show 5 - sampleTiedJobHold1.card = 1 by decide]
      ext d
      simp only [Finset.mem_powersetCard, Finset.mem_image, Finset.card_eq_one]
      constructor
      · rintro ⟨hd, c, rfl⟩; exact ⟨c, hd (Finset.mem_singleton_self c), rfl⟩
      · rintro ⟨c, hc, rfl⟩; exact ⟨Finset.singleton_subset_iff.mpr hc, c, rfl⟩
    have hcard : (drawCandidates sampleTiedJobHand sampleTiedJobHold1).card = 47 := by
      rw [drawCandidates_card hmem, show 5 - sampleTiedJobHold1.card = 1 by decide]
      decide
    let l1 : List Card :=
      [cardSpade rankTen, cardClub rankJack, cardDiamond rankQueen, cardClub rankKing]
    let unseen47 : List Card :=
      ([Suit.clubs, .diamonds, .hearts, .spades].flatMap fun s ↦
        (List.finRange 13).map fun r : Rank ↦ (s, r)).filter
          (fun c ↦ c ∉ [cardSpade rankTen, cardHeart rankTen, cardClub rankJack,
            cardDiamond rankQueen, cardClub rankKing])
    have hl1_toFinset : l1.toFinset = sampleTiedJobHold1 := by decide
    have hl1_nodup : l1.Nodup := by decide
    have hl1_val : sampleTiedJobHold1.val = ↑l1 := by
      rw [← hl1_toFinset, List.toFinset_val, List.dedup_eq_self.mpr hl1_nodup]
    have hunseen_nodup : unseen47.Nodup := by decide
    have hunseen_eq : unseen47.toFinset = remainingDeck sampleTiedJobHand := by
      ext ⟨s, r⟩
      rw [mem_remainingDeck]
      simp only [unseen47, List.mem_toFinset, List.mem_filter, List.mem_flatMap,
        List.mem_map, List.mem_finRange, true_and, decide_eq_true_eq,
        List.mem_cons, List.not_mem_nil, or_false, sampleTiedJobHand,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨s, by cases s <;> simp, ⟨r, rfl⟩⟩, h⟩⟩
    have hsum_nat : (∑ d ∈ drawCandidates sampleTiedJobHand sampleTiedJobHold1,
        jacksOrBetterPayout (sampleTiedJobHold1 ∪ d)) = 41 := by
      rw [hdraw_eq, Finset.sum_image (fun a _ b _ hab ↦ Finset.singleton_injective hab),
        ← hunseen_eq]
      have hcongr : (∑ c ∈ unseen47.toFinset, jacksOrBetterPayout (sampleTiedJobHold1 ∪ {c})) =
          ∑ c ∈ unseen47.toFinset, jacksOrBetterListPayout (c :: l1) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hcr : c ∈ remainingDeck sampleTiedJobHand := hunseen_eq ▸ hc
        have hcn : c ∉ sampleTiedJobHold1 :=
          fun h ↦ (mem_remainingDeck.mp hcr) (mem_holdChoices.mp hc1 h)
        have hval : (sampleTiedJobHold1 ∪ {c}).val = ↑(c :: l1) := by
          rw [Finset.union_singleton, Finset.insert_val_of_notMem hcn, hl1_val]
          rfl
        exact jacksOrBetterPayout_eq_listPayout hval
      rw [hcongr, List.sum_toFinset _ hunseen_nodup]
      decide
    rw [singlePlayCondMean_def, hcard]
    have hsum_real : (∑ d ∈ drawCandidates sampleTiedJobHand sampleTiedJobHold1,
        (jacksOrBetterPayout (sampleTiedJobHold1 ∪ d) : ℝ)) = 41 := by
      exact_mod_cast hsum_nat
    rw [hsum_real]
    norm_num
  have hev_eq : singlePlayCondMean jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold2)
      sampleTiedJobHand =
      singlePlayCondMean jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold1) sampleTiedJobHand := by
    conv_lhs => rw [← hfix, ← hswap]
    exact singlePlayCondMean_map_permuteSuit jacksOrBetterPayout jacksOrBetterPayout_map_permuteSuit
      (Equiv.swap .spades .hearts) sampleTiedJobHand sampleTiedJobHold1
  have hm2_eq : singlePlayCondSecondMoment jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold1)
      sampleTiedJobHand =
      singlePlayCondSecondMoment jacksOrBetterPayout (fun _ ↦ sampleTiedJobHold2)
        sampleTiedJobHand := by
    conv_rhs => rw [← hfix, ← hswap]
    exact (singlePlayCondSecondMoment_map_permuteSuit jacksOrBetterPayout
      jacksOrBetterPayout_map_permuteSuit (Equiv.swap .spades .hearts)
      sampleTiedJobHand sampleTiedJobHold1).symm
  exact ⟨hmem, hc1, hc2, hne, hfix, hswap, hev1, hev_eq.trans hev1, hm2_eq⟩

end RoyalFlushAndOptimalStrategy

section DeucesWildPayTable

/-- Full-pay Deuces Wild maximum-bet pay table vector (Section 3.2). -/
def deucesWildPayTable : List ℕ :=
  [800, 200, 25, 15, 9, 5, 3, 2, 2, 1, 0]

/-- Return per unit bet at maximum coins on a 5-card hand in full-pay Deuces Wild (Section 3.2). -/
def deucesWildHandPayout (h : Finset Card) : ℕ :=
  deucesWildPayout (evalDeucesWild5 h)

lemma deucesWildHandPayout_def (h : Finset Card) :
    deucesWildHandPayout h = deucesWildPayout (evalDeucesWild5 h) := by
  unfold deucesWildHandPayout; rfl

/-- Agreement of `deucesWildHandPayout` across all 11 categories with `deucesWildPayTable`. -/
theorem deucesWildHandPayout_eq_payTable :
    ([sampleRoyalFlush,
      {cardClub rankTwo, cardDiamond rankTwo, cardHeart rankTwo,
        cardSpade rankTwo, cardSpade rankAce},
      {cardClub rankTwo, cardSpade rankAce, cardSpade rankKing,
        cardSpade rankQueen, cardSpade rankTen},
      {cardClub rankTwo, cardDiamond rankTwo, cardHeart rankAce,
        cardSpade rankAce, cardClub rankAce},
      {cardClub rankTwo, cardSpade rankAce, cardSpade rankThree,
        cardSpade rankFour, cardSpade rankFive},
      {cardSpade rankKing, cardHeart rankKing, cardDiamond rankKing,
        cardClub rankKing, cardSpade rankThree},
      sampleFullHouse,
      sampleFlush,
      sampleWheelStraight,
      sampleThreeOfAKind,
      sampleHighCard].map deucesWildHandPayout) = deucesWildPayTable := by
  have hevals :
      [sampleRoyalFlush,
        {cardClub rankTwo, cardDiamond rankTwo, cardHeart rankTwo,
          cardSpade rankTwo, cardSpade rankAce},
        {cardClub rankTwo, cardSpade rankAce, cardSpade rankKing,
          cardSpade rankQueen, cardSpade rankTen},
        {cardClub rankTwo, cardDiamond rankTwo, cardHeart rankAce,
          cardSpade rankAce, cardClub rankAce},
        {cardClub rankTwo, cardSpade rankAce, cardSpade rankThree,
          cardSpade rankFour, cardSpade rankFive},
        {cardSpade rankKing, cardHeart rankKing, cardDiamond rankKing,
          cardClub rankKing, cardSpade rankThree},
        sampleFullHouse,
        sampleFlush,
        sampleWheelStraight,
        sampleThreeOfAKind,
        sampleHighCard].map evalDeucesWild5 =
      [.naturalRoyalFlush, .fourDeuces, .wildRoyalFlush, .fiveOfAKind, .straightFlush,
        .fourOfAKind, .fullHouse, .flush, .straight, .threeOfAKind, .nothing] := by
    have h4 : evalDeucesWild5 {cardSpade rankKing, cardHeart rankKing, cardDiamond rankKing,
        cardClub rankKing, cardSpade rankThree} = .fourOfAKind := by
      rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardSpade rankKing, cardHeart rankKing,
        cardDiamond rankKing, cardClub rankKing, cardSpade rankThree]) (by decide)]
      decide
    have h5 : evalDeucesWild5 sampleFullHouse = .fullHouse := by
      rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardSpade rankQueen, cardHeart rankQueen,
        cardDiamond rankQueen, cardSpade rankJack, cardClub rankJack]) (by decide)]
      decide
    have h6 : evalDeucesWild5 sampleFlush = .flush := by
      rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardDiamond rankAce, cardDiamond rankJack,
        cardDiamond rankEight, cardDiamond rankFive, cardDiamond rankTwo]) (by decide)]
      decide
    have h7 : evalDeucesWild5 sampleWheelStraight = .straight := by
      rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardClub rankAce, cardDiamond rankTwo,
        cardHeart rankThree, cardSpade rankFour, cardClub rankFive]) (by decide)]
      decide
    have h8 : evalDeucesWild5 sampleThreeOfAKind = .threeOfAKind := by
      rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardSpade rankSeven, cardHeart rankSeven,
        cardDiamond rankSeven, cardClub rankAce, cardDiamond rankThree]) (by decide)]
      decide
    have h9 : evalDeucesWild5 sampleHighCard = .nothing := by
      rw [evalDeucesWild5_eq_evalDeucesWildList (l := [cardSpade rankAce, cardDiamond rankQueen,
        cardClub rankNine, cardHeart rankSix, cardSpade rankTwo]) (by decide)]
      decide
    simp [deucesWild_unit_checks.1, deucesWild_unit_checks.2.1, deucesWild_unit_checks.2.2.1,
      deucesWild_unit_checks.2.2.2.1, deucesWild_unit_checks.2.2.2.2, h4, h5, h6, h7, h8, h9]
  have hfn : deucesWildHandPayout = deucesWildPayout ∘ evalDeucesWild5 :=
    funext deucesWildHandPayout_def
  rw [hfn, ← List.map_map, hevals]
  decide

/-- Suit permutation preserves `deucesWildHandPayout`. -/
theorem deucesWildHandPayout_map_permuteSuit (σ : Equiv.Perm Suit) (h : Finset Card) :
    deucesWildHandPayout (h.map (permuteSuitEmb σ)) = deucesWildHandPayout h := by
  simp [deucesWildHandPayout, evalDeucesWild5_map_permuteSuit]

/-- Deuces Wild equivalent hands have identical `deucesWildHandPayout`. -/
theorem DeucesWildHandEquiv.deucesWildHandPayout_eq {h₁ h₂ : Finset Card}
    (heq : DeucesWildHandEquiv h₁ h₂) :
    deucesWildHandPayout h₁ = deucesWildHandPayout h₂ := by
  simp [deucesWildHandPayout, heq.evalDeucesWild5_eq]

end DeucesWildPayTable

end Papers.arxiv_2409_03607
