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

public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2409_03607.ExchangeabilityVariance
public import Papers.arxiv_2409_03607.HoldemTurnCounts
public import Papers.arxiv_2409_03607.HoldemTurnData
public import Papers.arxiv_2409_03607.HoldemTurnHandClass
public import Papers.arxiv_2409_03607.HoldemTurnSpace
public import Papers.arxiv_2409_03607.PokerHands
public import TauCeti.Probability.Exchangeability.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Section 2.2: Two Cards to Come (Example 3 and Table 4)

This module formalizes the two-run joint win probability (`38 / 2365`), strictly negative pairwise
covariance (`-153643 / 42144300 < 0`), `\eqref{mean-Hellmuth}`, `\eqref{Var-Hellmuth}`,
`var_Hellmuth_lt_single`, Table 4 6-decimal approximations for `n ∈ {1, 2, 3, 4}`,
and the `3.68` standard-deviation z-score at `n = 4` in Section 2.2 ("Two cards to come") and
Example 3 of Stewart N. Ethier, "Variance reduction in Texas hold'em and in video
poker" (`arXiv:2409.03607`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `ex2Return_jointWin`, `covariance_ex2Return`: exact two-run joint win probability (`38 / 2365`)
  and strictly negative pairwise covariance (`-153643 / 42144300 < 0`).
- `mean_Hellmuth`, `var_Hellmuth`, `var_Hellmuth_lt_single`, `table3_Hellmuth`,
  `ex2_fourRuns_sd_zscore`: `\eqref{mean-Hellmuth}`, `\eqref{Var-Hellmuth}`, Table 4 6-decimal
  bounds for `n ∈ {1, 2, 3, 4}`, and the `3.68` standard-deviation z-score at `n = 4`.

## Axioms and verification

All declarations in this module are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) without `sorry`, extra axioms, or `native_decide`.
-/

public section

namespace Papers.arxiv_2409_03607

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-! ### Exact Two-Run Joint Win Probability, Covariance, and Table 4 -/

private lemma ex2_subset_pair_count (i j : Fin 11) (hij : i < j) :
    ((ex2Rem45.powersetCard 2).filter
      (fun d ↦ (d ∩ ex2Subset i).card = 1 ∧ (d ∩ ex2Subset j).card = 1)).card =
      ex2InitCounts i * ex2InitCounts j := by
  have hdisj : Disjoint (ex2Subset i) (ex2Subset j) :=
    ex2Subset_pairwiseDisjoint (mem_univ i) (mem_univ j) (ne_of_lt hij)
  have hbij : (ex2Subset i ×ˢ ex2Subset j).card =
      ((ex2Rem45.powersetCard 2).filter
        (fun d ↦ (d ∩ ex2Subset i).card = 1 ∧ (d ∩ ex2Subset j).card = 1)).card := by
    refine Finset.card_bij (fun p _ ↦ ({p.1, p.2} : Finset Card)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ hp
      rcases mem_product.mp hp with ⟨ha, hb⟩
      have hne : a ≠ b := fun heq ↦ disjoint_left.mp hdisj ha (heq ▸ hb)
      have ha_rem : a ∈ ex2Rem45 := ex2Subset_subset_ex2Rem45 i ha
      have hb_rem : b ∈ ex2Rem45 := ex2Subset_subset_ex2Rem45 j hb
      have ha_nj : a ∉ ex2Subset j := fun h ↦ disjoint_left.mp hdisj ha h
      have hb_ni : b ∉ ex2Subset i := fun h ↦ disjoint_right.mp hdisj hb h
      have hi1 : ({a, b} ∩ ex2Subset i : Finset Card) = {a} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · rfl
          · exact absurd hx hb_ni
        · rintro rfl; exact ⟨Or.inl rfl, ha⟩
      have hj1 : ({a, b} ∩ ex2Subset j : Finset Card) = {b} := by
        ext x; simp only [mem_inter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl, hx⟩
          · exact absurd hx ha_nj
          · rfl
        · rintro rfl; exact ⟨Or.inr rfl, hb⟩
      simp only [mem_filter, mem_powersetCard]
      refine ⟨⟨fun x hx ↦ ?_, card_pair hne⟩, by rw [hi1, card_singleton],
        by rw [hj1, card_singleton]⟩
      rcases mem_insert.mp hx with rfl | hx'
      · exact ha_rem
      · rw [mem_singleton.mp hx']; exact hb_rem
    · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
      rcases mem_product.mp hp₁ with ⟨ha₁, hb₁⟩
      rcases mem_product.mp hp₂ with ⟨ha₂, hb₂⟩
      have ha1_mem : a₁ ∈ ({a₂, b₂} : Finset Card) := heq ▸ mem_insert_self a₁ {b₁}
      have hb1_mem : b₁ ∈ ({a₂, b₂} : Finset Card) :=
        heq ▸ mem_insert_of_mem (mem_singleton_self b₁)
      have ha1_eq : a₁ = a₂ := (mem_insert.mp ha1_mem).elim id fun h ↦
        absurd (mem_singleton.mp h ▸ hb₂) (disjoint_left.mp hdisj ha₁)
      have hb1_eq : b₁ = b₂ := (mem_insert.mp hb1_mem).elim (fun h ↦
        absurd (h ▸ ha₂) (disjoint_right.mp hdisj hb₁)) mem_singleton.mp
      exact Prod.ext ha1_eq hb1_eq
    · intro d hd
      simp only [mem_filter, mem_powersetCard] at hd
      rcases card_eq_one.mp hd.2.1 with ⟨a, ha⟩
      rcases card_eq_one.mp hd.2.2 with ⟨b, hb⟩
      have ha_in : a ∈ d ∩ ex2Subset i := ha ▸ mem_singleton_self a
      have hb_in : b ∈ d ∩ ex2Subset j := hb ▸ mem_singleton_self b
      have had : a ∈ d := (mem_inter.mp ha_in).1
      have hbd : b ∈ d := (mem_inter.mp hb_in).1
      have hai : a ∈ ex2Subset i := (mem_inter.mp ha_in).2
      have hbj : b ∈ ex2Subset j := (mem_inter.mp hb_in).2
      have hne : a ≠ b := fun heq ↦ disjoint_left.mp hdisj hai (heq ▸ hbj)
      have hd_eq : d = {a, b} := (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ by
          rcases mem_insert.mp hx with rfl | hx'
          · exact had
          · rw [mem_singleton.mp hx']; exact hbd)
        (by rw [card_pair hne, hd.1.2])).symm
      exact ⟨(a, b), mem_product.mpr ⟨hai, hbj⟩, hd_eq.symm⟩
  rw [← hbij, card_product, ex2Subset_card i, ex2Subset_card j]

private lemma ex2_subset_diag_count (i : Fin 11) :
    ((ex2Rem45.powersetCard 2).filter (fun d ↦ d ⊆ ex2Subset i)).card =
      Nat.choose (ex2InitCounts i) 2 := by
  have hfilt : (ex2Rem45.powersetCard 2).filter (fun d ↦ d ⊆ ex2Subset i) =
      (ex2Subset i).powersetCard 2 := by
    ext d; simp only [mem_filter, mem_powersetCard]
    exact ⟨fun ⟨⟨_, h2⟩, hsub⟩ ↦ ⟨hsub, h2⟩,
      fun ⟨hsub, h2⟩ ↦ ⟨⟨hsub.trans (ex2Subset_subset_ex2Rem45 i), h2⟩, hsub⟩⟩
  rw [hfilt, Finset.card_powersetCard, ex2Subset_card i]

private lemma ex2_subsetCounts_sdiff_pair {c₁ c₂ : Card} (hne : c₁ ≠ c₂)
    {i j : Fin 11} (hc1 : c₁ ∈ ex2Subset i) (hc2 : c₂ ∈ ex2Subset j) :
    ex2SubsetCounts (ex2Rem45 \ {c₁, c₂}) = ex2Sub2Counts ex2InitCounts i j := by
  funext k
  rw [ex2SubsetCounts_apply, ex2Sub2Counts_apply, ← ex2Subset_card k]
  have hinter : (ex2Rem45 \ {c₁, c₂}) ∩ ex2Subset k = (ex2Subset k \ {c₁}) \ {c₂} := by
    ext x; simp only [mem_inter, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨⟨_, hx12⟩, hxk⟩ ↦ ⟨⟨hxk, fun h ↦ hx12 (Or.inl h)⟩, fun h ↦ hx12 (Or.inr h)⟩,
      fun ⟨⟨hxk, hx1⟩, hx2⟩ ↦
        ⟨⟨ex2Subset_subset_ex2Rem45 k hxk, fun h ↦ h.elim hx1 hx2⟩, hxk⟩⟩
  have hk_disj : ∀ {c : Card} {m : Fin 11}, c ∈ ex2Subset m → m ≠ k → c ∉ ex2Subset k :=
    fun hc hm hck ↦
      disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ _) (mem_univ k) hm) hc hck
  rw [hinter]
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; rw [← hkj] at hc2
    have hne_s : c₂ ∈ ex2Subset k \ {c₁} :=
      mem_sdiff.mpr ⟨hc2, fun h ↦ hne (mem_singleton.mp h).symm⟩
    rw [card_sdiff_of_subset (singleton_subset_iff.mpr hne_s), card_singleton,
      card_sdiff_of_subset (singleton_subset_iff.mpr hc1), card_singleton]
    simp [hkj]
  · subst hki
    have hc2_notin : c₂ ∉ ex2Subset k \ {c₁} := fun h ↦ hk_disj hc2 (Ne.symm hkj) (mem_sdiff.mp h).1
    rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hc2_notin,
      card_sdiff_of_subset (singleton_subset_iff.mpr hc1), card_singleton]
    simp [hkj]
  · subst hkj
    have hc1_notin : c₁ ∉ ex2Subset k := hk_disj hc1 (Ne.symm hki)
    have h1_sdiff : ex2Subset k \ {c₁} = ex2Subset k := by
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hc1_notin]
    rw [h1_sdiff, card_sdiff_of_subset (singleton_subset_iff.mpr hc2), card_singleton]
    simp [hki]
  · have hc1_notin : c₁ ∉ ex2Subset k := hk_disj hc1 (Ne.symm hki)
    have hc2_notin : c₂ ∉ ex2Subset k := hk_disj hc2 (Ne.symm hkj)
    have h1_sdiff : ex2Subset k \ {c₁} = ex2Subset k := by
      rw [sdiff_singleton_eq_erase, erase_eq_of_notMem hc1_notin]
    rw [h1_sdiff, sdiff_singleton_eq_erase, erase_eq_of_notMem hc2_notin]
    simp [hki, hkj]

private lemma card_pair_inter_of_mem {c₁ c₂ : Card} (_ : c₁ ≠ c₂) {i j : Fin 11} (hij : i ≠ j)
    (hc1 : c₁ ∈ ex2Subset i) (hc2 : c₂ ∈ ex2Subset j) :
    ({c₁, c₂} ∩ ex2Subset i).card = 1 ∧ ({c₁, c₂} ∩ ex2Subset j).card = 1 := by
  have hc2_ni : c₂ ∉ ex2Subset i := fun h ↦
    disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ i) (mem_univ j) hij) h hc2
  have hc1_nj : c₁ ∉ ex2Subset j := fun h ↦
    disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ i) (mem_univ j) hij) hc1 h
  have hi_eq : ({c₁, c₂} ∩ ex2Subset i : Finset Card) = {c₁} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxi⟩ ↦ hx.elim id (fun h ↦ absurd (h ▸ hxi) hc2_ni),
      fun h ↦ ⟨Or.inl h, h ▸ hc1⟩⟩
  have hj_eq : ({c₁, c₂} ∩ ex2Subset j : Finset Card) = {c₂} := by
    ext x; simp only [mem_inter, mem_insert, mem_singleton]
    exact ⟨fun ⟨hx, hxj⟩ ↦ hx.elim (fun h ↦ absurd (h ▸ hxj) hc1_nj) id,
      fun h ↦ ⟨Or.inr h, h ▸ hc2⟩⟩
  rw [hi_eq, card_singleton, hj_eq, card_singleton]
  exact ⟨rfl, rfl⟩

private lemma mem_ex2Subset3_eq {c : Card} (hc : c ∈ ex2Subset 3) : c = cardSpade rankQueen := by
  have h1 : (ex2Subset 3).card = 1 := by rw [ex2Subset_card]; decide
  have hmem : cardSpade rankQueen ∈ ex2Subset 3 := by decide
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  rw [hx] at hc hmem
  exact (mem_singleton.mp hc).trans (mem_singleton.mp hmem).symm

private lemma mem_ex2Subset5_eq {c : Card} (hc : c ∈ ex2Subset 5) : c = cardSpade rankJack := by
  have h1 : (ex2Subset 5).card = 1 := by rw [ex2Subset_card]; decide
  have hmem : cardSpade rankJack ∈ ex2Subset 5 := by decide
  obtain ⟨x, hx⟩ := card_eq_one.mp h1
  rw [hx] at hc hmem
  exact (mem_singleton.mp hc).trans (mem_singleton.mp hmem).symm

private lemma mem_ex2Subset2_eq {c : Card} (hc : c ∈ ex2Subset 2) :
    c = cardDiamond rankKing ∨ c = cardHeart rankKing := by
  have hsub : ex2Subset 2 = {cardDiamond rankKing, cardHeart rankKing} := by decide
  rw [hsub] at hc
  simpa using hc

private lemma ex2Subset_ne_queen_spade {k : Fin 11} (hk : k ≠ 3) {c : Card}
    (hc : c ∈ ex2Subset k) : c ≠ cardSpade rankQueen := fun h ↦
  disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ k) (mem_univ 3) hk) hc (h ▸ by decide)

private lemma ex2Subset_ne_jack_spade {k : Fin 11} (hk : k ≠ 5) {c : Card}
    (hc : c ∈ ex2Subset k) : c ≠ cardSpade rankJack := fun h ↦
  disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ k) (mem_univ 5) hk) hc (h ▸ by decide)

private lemma ex2_winPairs_block_classify (b₀ : Finset Card)
    (hb₀_mem : b₀ ∈ ex2Rem45.powersetCard 2) (hb₀_win : ex2WinCond b₀) :
    let pairs18 : List (Fin 11 × Fin 11) :=
      [(3, 5), (2, 2), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (2, 10),
       (7, 7), (3, 9), (5, 9), (9, 9), (3, 6), (4, 5), (4, 6)]
    ∃ p ∈ pairs18,
      (if p.1 = p.2 then b₀ ⊆ ex2Subset p.1
       else (b₀ ∩ ex2Subset p.1).card = 1 ∧ (b₀ ∩ ex2Subset p.2).card = 1) ∧
      (((ex2Rem45 \ b₀).powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
          ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts p.1 p.2) := by
  intro pairs18
  classical
  have hsub := (mem_powersetCard.mp hb₀_mem).1
  have hcard := (mem_powersetCard.mp hb₀_mem).2
  rcases card_eq_two.mp hcard with ⟨c₁, c₂, hne, rfl⟩
  have hwin_eq : ∀ {a b : Card} {i j : Fin 11}, a ≠ b →
      a ∈ ex2Subset i → b ∈ ex2Subset j →
      (((ex2Rem45 \ {a, b}).powersetCard 2).filter
        (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) < bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
        ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts i j) := by
    intro a b i j hab ha hb
    rw [ex2_subset_winPairs_card sdiff_subset, ex2_subsetCounts_sdiff_pair hab ha hb]
  have hmem_rem : ∀ {c : Card}, c ∈ ({c₁, c₂} : Finset Card) → ∃ k : Fin 11, c ∈ ex2Subset k := by
    intro c hc
    rcases mem_biUnion.mp (ex2Subset_biUnion ▸ hsub hc) with ⟨k, _, hck⟩
    exact ⟨k, hck⟩
  have h_off : ∀ {i j : Fin 11}, i < j → (i, j) ∈ pairs18 →
      ((c₁ ∈ ex2Subset i ∧ c₂ ∈ ex2Subset j) ∨ (c₁ ∈ ex2Subset j ∧ c₂ ∈ ex2Subset i)) →
      ∃ p ∈ pairs18,
        (if p.1 = p.2 then ({c₁, c₂} : Finset Card) ⊆ ex2Subset p.1
         else (({c₁, c₂} : Finset Card) ∩ ex2Subset p.1).card = 1 ∧
              (({c₁, c₂} : Finset Card) ∩ ex2Subset p.2).card = 1) ∧
        (((ex2Rem45 \ {c₁, c₂}).powersetCard 2).filter
          (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) <
            bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
          ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts p.1 p.2) := by
    intro i j hij hp hcases
    refine ⟨(i, j), hp, ?_, ?_⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hij)]
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact card_pair_inter_of_mem hne (ne_of_lt hij) h1 h2
      · rw [Finset.pair_comm]
        exact card_pair_inter_of_mem hne.symm (ne_of_lt hij) h2 h1
    · rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hwin_eq hne h1 h2
      · rw [Finset.pair_comm c₁ c₂]
        exact hwin_eq hne.symm h2 h1
  have h_diag : ∀ {i : Fin 11}, (i, i) ∈ pairs18 →
      ({c₁, c₂} : Finset Card) ⊆ ex2Subset i →
      ∃ p ∈ pairs18,
        (if p.1 = p.2 then ({c₁, c₂} : Finset Card) ⊆ ex2Subset p.1
         else (({c₁, c₂} : Finset Card) ∩ ex2Subset p.1).card = 1 ∧
              (({c₁, c₂} : Finset Card) ∩ ex2Subset p.2).card = 1) ∧
        (((ex2Rem45 \ {c₁, c₂}).powersetCard 2).filter
          (fun d ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ d)) <
            bestHand7 (ex2P1 ∪ (ex2Flop ∪ d)))).card =
          ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts p.1 p.2) := by
    intro i hp hsub_i
    refine ⟨(i, i), hp, by simp [hsub_i],
      hwin_eq hne (hsub_i (mem_insert_self c₁ {c₂}))
        (hsub_i (mem_insert_of_mem (mem_singleton_self c₂)))⟩
  have hwc := (ex2WinCond_def _).mp hb₀_win
  rcases hwc with hA | hB | hC | hD | hE | hF
  · rw [ex2CaseA_def] at hA
    have hc12 : (c₁ ∈ ex2Subset 3 ∧ c₂ ∈ ex2Subset 5) ∨
        (c₁ ∈ ex2Subset 5 ∧ c₂ ∈ ex2Subset 3) := by
      have h1 : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
        hA ▸ mem_insert_self c₁ {c₂}
      have h2 : c₂ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
        hA ▸ mem_insert_of_mem (mem_singleton_self c₂)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · left; exact ⟨by decide, by decide⟩
      · right; exact ⟨by decide, by decide⟩
      · exact absurd rfl hne
    exact h_off (i := 3) (j := 5) (by decide) (by decide) hc12
  · rw [ex2CaseB_def] at hB
    exact h_diag (i := 2) (by decide) (by rw [hB]; decide)
  · rw [ex2CaseC_def] at hC
    rcases hC with ⟨k, hk, y, hy, heq⟩
    have hy' := mem_sdiff.mp hy
    obtain ⟨m, hm⟩ := hmem_rem (show y ∈ ({c₁, c₂} : Finset Card) from
      heq ▸ mem_insert_of_mem (mem_singleton_self y))
    have hm_ne2 : m ≠ 2 := fun h2 ↦
      hy'.2 (mem_union_left _ (h2 ▸ hm))
    have hm_ne8 : m ≠ 8 := fun h8 ↦
      hy'.2 (mem_union_right _ (h8 ▸ hm))
    have hky : (c₁ = k ∧ c₂ = y) ∨ (c₁ = y ∧ c₂ = k) := by
      have h1 : c₁ ∈ ({k, y} : Finset Card) := heq ▸ mem_insert_self c₁ {c₂}
      have h2 : c₂ ∈ ({k, y} : Finset Card) := heq ▸ mem_insert_of_mem (mem_singleton_self c₂)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
    have hdisj : (c₁ ∈ ex2Subset 2 ∧ c₂ ∈ ex2Subset m) ∨
        (c₁ ∈ ex2Subset m ∧ c₂ ∈ ex2Subset 2) := by
      rcases hky with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; exact ⟨hk, hm⟩
      · right; exact ⟨hm, hk⟩
    fin_cases m
    · exact h_off (i := 0) (j := 2) (by decide) (by decide) hdisj.symm
    · exact h_off (i := 1) (j := 2) (by decide) (by decide) hdisj.symm
    · exact absurd rfl hm_ne2
    · exact h_off (i := 2) (j := 3) (by decide) (by decide) hdisj
    · exact h_off (i := 2) (j := 4) (by decide) (by decide) hdisj
    · exact h_off (i := 2) (j := 5) (by decide) (by decide) hdisj
    · exact h_off (i := 2) (j := 6) (by decide) (by decide) hdisj
    · exact h_off (i := 2) (j := 7) (by decide) (by decide) hdisj
    · exact absurd rfl hm_ne8
    · exact h_off (i := 2) (j := 9) (by decide) (by decide) hdisj
    · exact h_off (i := 2) (j := 10) (by decide) (by decide) hdisj
  · rw [ex2CaseD_def] at hD
    exact h_diag (i := 7) (by decide) hD
  · rw [ex2CaseE_def] at hE
    rcases hE with ⟨hE, hneE⟩
    have hc1E := hE (mem_insert_self c₁ {c₂})
    have hc2E := hE (mem_insert_of_mem (mem_singleton_self c₂))
    have hmemE : ∀ c ∈ ex2Subset 3 ∪ ex2Subset 5 ∪ ex2Subset 9,
        c ∈ ex2Subset 3 ∨ c ∈ ex2Subset 5 ∨ c ∈ ex2Subset 9 := by
      intro c hc
      rcases mem_union.mp hc with hc35 | hc9
      · exact (mem_union.mp hc35).elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      · exact Or.inr (Or.inr hc9)
    rcases hmemE c₁ hc1E with h1_3 | h1_5 | h1_9 <;>
      rcases hmemE c₂ hc2E with h2_3 | h2_5 | h2_9
    · exact absurd ((mem_ex2Subset3_eq h1_3).trans (mem_ex2Subset3_eq h2_3).symm) hne
    · exfalso; apply hneE
      rw [mem_ex2Subset3_eq h1_3, mem_ex2Subset5_eq h2_5]
    · exact h_off (i := 3) (j := 9) (by decide) (by decide) (Or.inl ⟨h1_3, h2_9⟩)
    · exfalso; apply hneE
      rw [mem_ex2Subset5_eq h1_5, mem_ex2Subset3_eq h2_3, Finset.pair_comm]
    · exact absurd ((mem_ex2Subset5_eq h1_5).trans (mem_ex2Subset5_eq h2_5).symm) hne
    · exact h_off (i := 5) (j := 9) (by decide) (by decide) (Or.inl ⟨h1_5, h2_9⟩)
    · exact h_off (i := 3) (j := 9) (by decide) (by decide) (Or.inr ⟨h1_9, h2_3⟩)
    · exact h_off (i := 5) (j := 9) (by decide) (by decide) (Or.inr ⟨h1_9, h2_5⟩)
    · exact h_diag (i := 9) (by decide) (fun x hx ↦ by
        rcases mem_insert.mp hx with rfl | hx'
        · exact h1_9
        · rw [mem_singleton.mp hx']; exact h2_9)
  · rw [ex2CaseF_def] at hF
    rcases hF with ⟨⟨q, hq, j, hj, heq⟩, hneF⟩
    have hqj : (c₁ = q ∧ c₂ = j) ∨ (c₁ = j ∧ c₂ = q) := by
      have h1 : c₁ ∈ ({q, j} : Finset Card) := heq ▸ mem_insert_self c₁ {c₂}
      have h2 : c₂ ∈ ({q, j} : Finset Card) := heq ▸ mem_insert_of_mem (mem_singleton_self c₂)
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hne
      · left; exact ⟨rfl, rfl⟩
      · right; exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
    rcases mem_union.mp hq with hq3 | hq4 <;> rcases mem_union.mp hj with hj5 | hj6
    · exfalso; apply hneF
      rw [heq, mem_ex2Subset3_eq hq3, mem_ex2Subset5_eq hj5]
    · exact h_off (i := 3) (j := 6) (by decide) (by decide) (by
        rcases hqj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hq3, hj6⟩
        · exact Or.inr ⟨hj6, hq3⟩)
    · exact h_off (i := 4) (j := 5) (by decide) (by decide) (by
        rcases hqj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hq4, hj5⟩
        · exact Or.inr ⟨hj5, hq4⟩)
    · exact h_off (i := 4) (j := 6) (by decide) (by decide) (by
        rcases hqj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hq4, hj6⟩
        · exact Or.inr ⟨hj6, hq4⟩)

private lemma card_turnValidRuns_two_win_win :
    ((turnValidRuns 2).filter
        (fun b ↦ ex2BoardReturn (b 0) = 1 ∧ ex2BoardReturn (b 1) = 1)).card =
      14364 := by
  classical
  let W : Finset (Finset Card) := (ex2Rem45.powersetCard 2).filter ex2WinCond
  have hfib : ((turnValidRuns 2).filter
      (fun b ↦ ex2BoardReturn (b 0) = 1 ∧ ex2BoardReturn (b 1) = 1)).card =
      ∑ b₀ ∈ W,
        (((ex2Rem45 \ b₀).powersetCard 2).filter
          (fun b₁ ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ b₁)) <
            bestHand7 (ex2P1 ∪ (ex2Flop ∪ b₁)))).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun b ↦ b 0) (t := W) fun b hb ↦ by
      have hb' := mem_filter.mp hb
      have hb_vr := mem_turnValidRuns_iff.mp hb'.1
      have h0 := hb_vr.1 0
      exact mem_filter.mpr
        ⟨h0, (ex2_p1_win_iff _ h0).mp ((ex2BoardReturn_eq_one_iff h0).mp hb'.2.1)⟩]
    refine Finset.sum_congr rfl fun b₀ hb₀ ↦ ?_
    have hb₀' := mem_filter.mp hb₀
    refine Finset.card_bij (fun b _ ↦ b 1) ?_ ?_ ?_
    · intro b hb
      simp only [mem_filter, mem_turnValidRuns_iff] at hb
      have hb1 := mem_powersetCard.mp (hb.1.1.1 1)
      have hdisj : Disjoint (b 0) (b 1) := hb.1.1.2 0 1 (by decide)
      rw [hb.2] at hdisj
      have hb1_sdiff : b 1 ∈ (ex2Rem45 \ b₀).powersetCard 2 :=
        mem_powersetCard.mpr ⟨subset_sdiff.mpr ⟨hb1.1, hdisj.symm⟩, hb1.2⟩
      exact mem_filter.mpr ⟨hb1_sdiff, (ex2BoardReturn_eq_one_iff (hb.1.1.1 1)).mp hb.1.2.2⟩
    · intro b₁ hb₁ b₂ hb₂ heq
      simp only [mem_filter] at hb₁ hb₂
      funext i
      fin_cases i
      · exact hb₁.2.trans hb₂.2.symm
      · exact heq
    · intro b₁ hb₁
      simp only [mem_filter, mem_powersetCard, subset_sdiff] at hb₁
      have hb1_rem : b₁ ∈ ex2Rem45.powersetCard 2 :=
        mem_powersetCard.mpr ⟨hb₁.1.1.1, hb₁.1.2⟩
      refine ⟨fun i ↦ if i = 0 then b₀ else b₁, mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_turnValidRuns_iff.mpr ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩, ?_⟩, rfl⟩, rfl⟩
      · fin_cases i
        · exact hb₀'.1
        · exact hb1_rem
      · fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hb₁.1.1.2.symm
        · exact hb₁.1.1.2
        · exact absurd rfl hij
      · exact ⟨(ex2BoardReturn_eq_one_iff hb₀'.1).mpr ((ex2_p1_win_iff _ hb₀'.1).mpr hb₀'.2),
          (ex2BoardReturn_eq_one_iff hb1_rem).mpr hb₁.2⟩
  let P (p : Fin 11 × Fin 11) (d : Finset Card) : Prop :=
    if p.1 = p.2 then d ⊆ ex2Subset p.1
    else (d ∩ ex2Subset p.1).card = 1 ∧ (d ∩ ex2Subset p.2).card = 1
  let B (p : Fin 11 × Fin 11) : Finset (Finset Card) :=
    (ex2Rem45.powersetCard 2).filter (P p)
  let pairs18 : List (Fin 11 × Fin 11) :=
    [(3, 5), (2, 2), (0, 2), (1, 2), (2, 3), (2, 4), (2, 5), (2, 6), (2, 7), (2, 9), (2, 10),
     (7, 7), (3, 9), (5, 9), (9, 9), (3, 6), (4, 5), (4, 6)]
  let fval : Fin 11 × Fin 11 → ℕ :=
    fun p ↦ ex2TrueWinPairs (ex2Sub2Counts ex2InitCounts p.1 p.2)
  have hcover : ∀ b₀ ∈ W, ∃ p ∈ pairs18, b₀ ∈ B p ∧
      (((ex2Rem45 \ b₀).powersetCard 2).filter
        (fun b₁ ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ b₁)) <
          bestHand7 (ex2P1 ∪ (ex2Flop ∪ b₁)))).card = fval p := by
    intro b₀ hb₀
    have hb₀' := mem_filter.mp hb₀
    rcases ex2_winPairs_block_classify b₀ hb₀'.1 hb₀'.2 with ⟨p, hp, hP, hcard⟩
    exact ⟨p, hp, mem_filter.mpr ⟨hb₀'.1, hP⟩, hcard⟩
  have hB_sub_W : ∀ p ∈ pairs18, B p ⊆ W := by
    intro p hp d hd
    simp only [B, mem_filter] at hd
    refine mem_filter.mpr ⟨hd.1, (ex2WinCond_def _).mpr ?_⟩
    rcases card_eq_two.mp (mem_powersetCard.mp hd.1).2 with ⟨c₁, c₂, hne, rfl⟩
    have hwin_eq : ∀ {i j : Fin 11}, ({c₁, c₂} : Finset Card) ⊆ ex2Rem45 →
        (({c₁, c₂} : Finset Card) ∩ ex2Subset i).card = 1 →
        (({c₁, c₂} : Finset Card) ∩ ex2Subset j).card = 1 →
        i ≠ j →
        (c₁ ∈ ex2Subset i ∧ c₂ ∈ ex2Subset j) ∨ (c₁ ∈ ex2Subset j ∧ c₂ ∈ ex2Subset i) := by
      intro i j _ hi hj hij
      rcases card_eq_one.mp hi with ⟨a, ha⟩
      rcases card_eq_one.mp hj with ⟨b, hb⟩
      have ha_in : a ∈ ({c₁, c₂} : Finset Card) ∩ ex2Subset i := ha ▸ mem_singleton_self a
      have hb_in : b ∈ ({c₁, c₂} : Finset Card) ∩ ex2Subset j := hb ▸ mem_singleton_self b
      have ha12 := (mem_inter.mp ha_in).1
      have hb12 := (mem_inter.mp hb_in).1
      have hai := (mem_inter.mp ha_in).2
      have hbj := (mem_inter.mp hb_in).2
      have hab_ne : a ≠ b := fun heq ↦
        disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ i) (mem_univ j) hij) hai (heq ▸ hbj)
      simp only [mem_insert, mem_singleton] at ha12 hb12
      rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
      · exact absurd rfl hab_ne
      · left; exact ⟨hai, hbj⟩
      · right; exact ⟨hbj, hai⟩
      · exact absurd rfl hab_ne
    have hc_mem_c : ∀ {i : Fin 11}, c₁ ∈ ex2Subset i → c₂ ∈ ex2Subset 2 →
        i ≠ 2 → i ≠ 8 → ex2CaseC {c₁, c₂} := by
      intro i h1 h2 hi2 hi8
      refine (ex2CaseC_def _).mpr ⟨c₂, h2, c₁, mem_sdiff.mpr ⟨ex2Subset_subset_ex2Rem45 i h1,
        fun hu ↦ by
          have hd2 := ex2Subset_pairwiseDisjoint (mem_univ 2) (mem_univ i) hi2.symm
          have hd8 := ex2Subset_pairwiseDisjoint (mem_univ 8) (mem_univ i) hi8.symm
          rcases mem_union.mp hu with h | h
          · exact disjoint_left.mp hd2 h h1
          · exact disjoint_left.mp hd8 h h1⟩, Finset.pair_comm _ _⟩
    have hc_mem_c' : ∀ {i : Fin 11}, c₁ ∈ ex2Subset 2 → c₂ ∈ ex2Subset i →
        i ≠ 2 → i ≠ 8 → ex2CaseC {c₁, c₂} := by
      intro i h1 h2 hi2 hi8
      refine (ex2CaseC_def _).mpr ⟨c₁, h1, c₂, mem_sdiff.mpr ⟨ex2Subset_subset_ex2Rem45 i h2,
        fun hu ↦ by
          have hd2 := ex2Subset_pairwiseDisjoint (mem_univ 2) (mem_univ i) hi2.symm
          have hd8 := ex2Subset_pairwiseDisjoint (mem_univ 8) (mem_univ i) hi8.symm
          rcases mem_union.mp hu with h | h
          · exact disjoint_left.mp hd2 h h2
          · exact disjoint_left.mp hd8 h h2⟩, rfl⟩
    simp only [pairs18, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 3).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 5).card = 1 := by
        simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ((ex2CaseA_def _).mpr (by rw [mem_ex2Subset3_eq h1, mem_ex2Subset5_eq h2]))
      · exact Or.inl ((ex2CaseA_def _).mpr
          (by rw [mem_ex2Subset5_eq h1, mem_ex2Subset3_eq h2, Finset.pair_comm]))
    · have hP : ({c₁, c₂} : Finset Card) ⊆ ex2Subset 2 := by simpa [P] using hd.2
      have h1 : c₁ ∈ ex2Subset 2 := hP (mem_insert_self _ _)
      have h2 : c₂ ∈ ex2Subset 2 := hP (mem_insert_of_mem (mem_singleton_self _))
      rcases mem_ex2Subset2_eq h1 with rfl | rfl <;> rcases mem_ex2Subset2_eq h2 with rfl | rfl
      · exact absurd rfl hne
      · exact Or.inr (Or.inl ((ex2CaseB_def _).mpr rfl))
      · exact Or.inr (Or.inl ((ex2CaseB_def _).mpr (Finset.pair_comm _ _)))
      · exact absurd rfl hne
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 0).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 1).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 3).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 4).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 5).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 6).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 7).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 9).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 2).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 10).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c' h1 h2 (by decide) (by decide))))
      · exact Or.inr (Or.inr (Or.inl (hc_mem_c h1 h2 (by decide) (by decide))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ((ex2CaseD_def _).mpr (by simpa [P] using hd.2)))))
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 3).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 9).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((ex2CaseE_def _).mpr ⟨fun x hx ↦ ?_,
            fun hq ↦ ?_⟩)))))
        · rcases mem_insert.mp hx with rfl | hx'
          · exact mem_union_left _ (mem_union_left _ h1)
          · rw [mem_singleton.mp hx']; exact mem_union_right _ h2
        · have hm : c₂ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
            hq ▸ mem_insert_of_mem (mem_singleton_self c₂)
          rcases mem_insert.mp hm with hq2 | hj2
          · exact ex2Subset_ne_queen_spade (by decide) h2 hq2
          · exact ex2Subset_ne_jack_spade (by decide) h2 (mem_singleton.mp hj2)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((ex2CaseE_def _).mpr ⟨fun x hx ↦ ?_,
            fun hq ↦ ?_⟩)))))
        · rcases mem_insert.mp hx with rfl | hx'
          · exact mem_union_right _ h1
          · rw [mem_singleton.mp hx']; exact mem_union_left _ (mem_union_left _ h2)
        · have hm : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
            hq ▸ mem_insert_self c₁ {c₂}
          rcases mem_insert.mp hm with hq1 | hj1
          · exact ex2Subset_ne_queen_spade (by decide) h1 hq1
          · exact ex2Subset_ne_jack_spade (by decide) h1 (mem_singleton.mp hj1)
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 5).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 9).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((ex2CaseE_def _).mpr ⟨fun x hx ↦ ?_,
            fun hq ↦ ?_⟩)))))
        · rcases mem_insert.mp hx with rfl | hx'
          · exact mem_union_left _ (mem_union_right _ h1)
          · rw [mem_singleton.mp hx']; exact mem_union_right _ h2
        · have hm : c₂ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
            hq ▸ mem_insert_of_mem (mem_singleton_self c₂)
          rcases mem_insert.mp hm with hq2 | hj2
          · exact ex2Subset_ne_queen_spade (by decide) h2 hq2
          · exact ex2Subset_ne_jack_spade (by decide) h2 (mem_singleton.mp hj2)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((ex2CaseE_def _).mpr ⟨fun x hx ↦ ?_,
            fun hq ↦ ?_⟩)))))
        · rcases mem_insert.mp hx with rfl | hx'
          · exact mem_union_right _ h1
          · rw [mem_singleton.mp hx']; exact mem_union_left _ (mem_union_right _ h2)
        · have hm : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
            hq ▸ mem_insert_self c₁ {c₂}
          rcases mem_insert.mp hm with hq1 | hj1
          · exact ex2Subset_ne_queen_spade (by decide) h1 hq1
          · exact ex2Subset_ne_jack_spade (by decide) h1 (mem_singleton.mp hj1)
    · have hP : ({c₁, c₂} : Finset Card) ⊆ ex2Subset 9 := by simpa [P] using hd.2
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ((ex2CaseE_def _).mpr
          ⟨fun x hx ↦ mem_union_right _ (hP hx), fun hq ↦ ?_⟩)))))
      have h1 : c₁ ∈ ex2Subset 9 := hP (mem_insert_self _ _)
      have hm : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
        hq ▸ mem_insert_self c₁ {c₂}
      rcases mem_insert.mp hm with hq1 | hj1
      · exact ex2Subset_ne_queen_spade (by decide) h1 hq1
      · exact ex2Subset_ne_jack_spade (by decide) h1 (mem_singleton.mp hj1)
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 3).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 6).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ex2CaseF_def _).mpr
            ⟨⟨c₁, mem_union_left _ h1, c₂, mem_union_right _ h2, rfl⟩, fun hq ↦ ?_⟩)))))
        have hm : c₂ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
          hq ▸ mem_insert_of_mem (mem_singleton_self c₂)
        rcases mem_insert.mp hm with hq2 | hj2
        · exact ex2Subset_ne_queen_spade (by decide) h2 hq2
        · exact ex2Subset_ne_jack_spade (by decide) h2 (mem_singleton.mp hj2)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ex2CaseF_def _).mpr
            ⟨⟨c₂, mem_union_left _ h2, c₁, mem_union_right _ h1, Finset.pair_comm _ _⟩,
              fun hq ↦ ?_⟩)))))
        have hm : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
          hq ▸ mem_insert_self c₁ {c₂}
        rcases mem_insert.mp hm with hq1 | hj1
        · exact ex2Subset_ne_queen_spade (by decide) h1 hq1
        · exact ex2Subset_ne_jack_spade (by decide) h1 (mem_singleton.mp hj1)
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 4).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 5).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ex2CaseF_def _).mpr
            ⟨⟨c₁, mem_union_right _ h1, c₂, mem_union_left _ h2, rfl⟩, fun hq ↦ ?_⟩)))))
        have hm : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
          hq ▸ mem_insert_self c₁ {c₂}
        rcases mem_insert.mp hm with hq1 | hj1
        · exact ex2Subset_ne_queen_spade (by decide) h1 hq1
        · exact ex2Subset_ne_jack_spade (by decide) h1 (mem_singleton.mp hj1)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ex2CaseF_def _).mpr
            ⟨⟨c₂, mem_union_right _ h2, c₁, mem_union_left _ h1, Finset.pair_comm _ _⟩,
              fun hq ↦ ?_⟩)))))
        have hm : c₂ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
          hq ▸ mem_insert_of_mem (mem_singleton_self c₂)
        rcases mem_insert.mp hm with hq2 | hj2
        · exact ex2Subset_ne_queen_spade (by decide) h2 hq2
        · exact ex2Subset_ne_jack_spade (by decide) h2 (mem_singleton.mp hj2)
    · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset 4).card = 1 ∧
          (({c₁, c₂} : Finset Card) ∩ ex2Subset 6).card = 1 := by simpa [P] using hd.2
      rcases hwin_eq (mem_powersetCard.mp hd.1).1 hP.1 hP.2 (by decide) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ex2CaseF_def _).mpr
            ⟨⟨c₁, mem_union_right _ h1, c₂, mem_union_right _ h2, rfl⟩, fun hq ↦ ?_⟩)))))
        have hm : c₁ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
          hq ▸ mem_insert_self c₁ {c₂}
        rcases mem_insert.mp hm with hq1 | hj1
        · exact ex2Subset_ne_queen_spade (by decide) h1 hq1
        · exact ex2Subset_ne_jack_spade (by decide) h1 (mem_singleton.mp hj1)
      · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ((ex2CaseF_def _).mpr
            ⟨⟨c₂, mem_union_right _ h2, c₁, mem_union_right _ h1, Finset.pair_comm _ _⟩,
              fun hq ↦ ?_⟩)))))
        have hm : c₂ ∈ ({cardSpade rankQueen, cardSpade rankJack} : Finset Card) :=
          hq ▸ mem_insert_of_mem (mem_singleton_self c₂)
        rcases mem_insert.mp hm with hq2 | hj2
        · exact ex2Subset_ne_queen_spade (by decide) h2 hq2
        · exact ex2Subset_ne_jack_spade (by decide) h2 (mem_singleton.mp hj2)
  have hB_disj : pairs18.Pairwise (fun p q ↦ Disjoint (B p) (B q)) := by
    have hpair_disj : ∀ p q : Fin 11 × Fin 11, p ∈ pairs18 → q ∈ pairs18 → p ≠ q →
        Disjoint (B p) (B q) := by
      intro p q hp hq hpq
      rw [Finset.disjoint_left]
      intro d hdp hdq
      have hcard_d := (mem_powersetCard.mp (mem_filter.mp hdp).1).2
      have hdp' := (mem_filter.mp hdp).2
      have hdq' := (mem_filter.mp hdq).2
      have hsum_d : ∑ k : Fin 11, (d ∩ ex2Subset k).card = 2 := by
        have hpart : d = Finset.univ.biUnion (fun k : Fin 11 ↦ d ∩ ex2Subset k) := by
          ext c; simp only [mem_biUnion, mem_univ, mem_inter, true_and]
          exact ⟨fun hc ↦ let ⟨k, _, hck⟩ := mem_biUnion.mp (ex2Subset_biUnion ▸
            (mem_powersetCard.mp (mem_filter.mp hdp).1).1 hc); ⟨k, hc, hck⟩,
            fun ⟨_, hc, _⟩ ↦ hc⟩
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 11))
            (fun k ↦ d ∩ ex2Subset k) := fun i _ j _ hij ↦
          (ex2Subset_pairwiseDisjoint (mem_univ i) (mem_univ j) hij).mono inter_subset_right
            inter_subset_right
        rw [← hcard_d]
        conv_rhs => rw [hpart]
        rw [card_biUnion hdisj]
      have h_le2 : ∀ k : Fin 11, (d ∩ ex2Subset k).card = 2 →
          ∀ m : Fin 11, m ≠ k → (d ∩ ex2Subset m).card = 0 := by
        intro k hk m hmk
        have hs : (d ∩ ex2Subset k).card + (d ∩ ex2Subset m).card ≤
            ∑ r : Fin 11, (d ∩ ex2Subset r).card := by
          rw [← Finset.add_sum_erase (s := Finset.univ) (fun r ↦ (d ∩ ex2Subset r).card)
            (mem_univ k)]
          exact Nat.add_le_add_left (Finset.single_le_sum (f := fun r ↦ (d ∩ ex2Subset r).card)
            (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hmk, mem_univ m⟩)) _
        omega
      have h_two : ∀ i₁ j₁ : Fin 11, i₁ ≠ j₁ →
          (d ∩ ex2Subset i₁).card = 1 → (d ∩ ex2Subset j₁).card = 1 →
          ∀ k : Fin 11, k ≠ i₁ → k ≠ j₁ → (d ∩ ex2Subset k).card = 0 := by
        intro i₁ j₁ hij h1 h2 k hki hkj
        have hs : (d ∩ ex2Subset i₁).card + ((d ∩ ex2Subset j₁).card +
            (d ∩ ex2Subset k).card) ≤ ∑ r : Fin 11, (d ∩ ex2Subset r).card := by
          rw [← Finset.add_sum_erase (s := Finset.univ) (fun r ↦ (d ∩ ex2Subset r).card)
            (mem_univ i₁)]
          refine Nat.add_le_add_left ?_ _
          rw [← Finset.add_sum_erase (s := Finset.univ.erase i₁)
            (fun r ↦ (d ∩ ex2Subset r).card) (mem_erase.mpr ⟨hij.symm, mem_univ j₁⟩)]
          exact Nat.add_le_add_left (Finset.single_le_sum (f := fun r ↦ (d ∩ ex2Subset r).card)
            (fun _ _ ↦ Nat.zero_le _) (mem_erase.mpr ⟨hkj, mem_erase.mpr ⟨hki, mem_univ k⟩⟩)) _
        omega
      have hp_ord : p.1 ≤ p.2 := by
        simp only [pairs18, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hq_ord : q.1 ≤ q.2 := by
        simp only [pairs18, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rcases eq_or_ne p.1 p.2 with hp_eq | hp_ne <;> rcases eq_or_ne q.1 q.2 with hq_eq | hq_ne
      · have hp' : d ⊆ ex2Subset p.1 := by simpa [P, hp_eq] using hdp'
        have hq' : d ⊆ ex2Subset q.1 := by simpa [P, hq_eq] using hdq'
        have hne1 : p.1 ≠ q.1 := fun h ↦ hpq (Prod.ext h (hp_eq.symm.trans (h.trans hq_eq)))
        have hd_disj := ex2Subset_pairwiseDisjoint (mem_univ p.1) (mem_univ q.1) hne1
        obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < d.card)
        exact disjoint_left.mp hd_disj (hp' hx) (hq' hx)
      · have hp' : d ⊆ ex2Subset p.1 := by simpa [P, hp_eq] using hdp'
        have hq' : (d ∩ ex2Subset q.1).card = 1 ∧ (d ∩ ex2Subset q.2).card = 1 := by
          simpa [P, hq_ne] using hdq'
        have h2p : (d ∩ ex2Subset p.1).card = 2 := by
          rw [inter_eq_left.mpr hp', hcard_d]
        by_cases h1 : q.1 = p.1
        · have hne2 : q.2 ≠ p.1 := h1 ▸ hq_ne.symm
          have := h_le2 p.1 h2p q.2 hne2
          omega
        · have := h_le2 p.1 h2p q.1 h1
          omega
      · have hq' : d ⊆ ex2Subset q.1 := by simpa [P, hq_eq] using hdq'
        have hp' : (d ∩ ex2Subset p.1).card = 1 ∧ (d ∩ ex2Subset p.2).card = 1 := by
          simpa [P, hp_ne] using hdp'
        have h2q : (d ∩ ex2Subset q.1).card = 2 := by
          rw [inter_eq_left.mpr hq', hcard_d]
        by_cases h1 : p.1 = q.1
        · have hne2 : p.2 ≠ q.1 := h1 ▸ hp_ne.symm
          have := h_le2 q.1 h2q p.2 hne2
          omega
        · have := h_le2 q.1 h2q p.1 h1
          omega
      · have hp' : (d ∩ ex2Subset p.1).card = 1 ∧ (d ∩ ex2Subset p.2).card = 1 := by
          simpa [P, hp_ne] using hdp'
        have hq' : (d ∩ ex2Subset q.1).card = 1 ∧ (d ∩ ex2Subset q.2).card = 1 := by
          simpa [P, hq_ne] using hdq'
        have hq1_in : q.1 = p.1 ∨ q.1 = p.2 := by
          by_contra hnot
          push Not at hnot
          have := h_two p.1 p.2 hp_ne hp'.1 hp'.2 q.1 hnot.1 hnot.2
          omega
        have hq2_in : q.2 = p.1 ∨ q.2 = p.2 := by
          by_contra hnot
          push Not at hnot
          have := h_two p.1 p.2 hp_ne hp'.1 hp'.2 q.2 hnot.1 hnot.2
          omega
        have hp_lt : p.1 < p.2 := lt_of_le_of_ne hp_ord hp_ne
        have hq_lt : q.1 < q.2 := lt_of_le_of_ne hq_ord hq_ne
        rcases hq1_in with h1 | h1 <;> rcases hq2_in with h2 | h2
        · exact absurd (h1.trans h2.symm) hq_ne
        · exact hpq (Prod.ext h1 h2).symm
        · omega
        · exact absurd (h1.trans h2.symm) hq_ne
    have hnd : pairs18.Nodup := by decide
    exact hnd.pairwise_of_forall_ne fun p hp q hq hpq ↦ hpair_disj p q hp hq hpq
  have hW_eq : W = (pairs18.map B).foldr (· ∪ ·) ∅ := by
    apply Finset.Subset.antisymm
    · intro b₀ hb₀
      rcases hcover b₀ hb₀ with ⟨p, hp, hbB, _⟩
      have hfold_mem : ∀ l : List (Fin 11 × Fin 11), p ∈ l → b₀ ∈ B p →
          b₀ ∈ (l.map B).foldr (· ∪ ·) ∅ := by
        intro l hl hbp
        induction l with
        | nil => cases hl
        | cons q qs ih =>
          rcases List.mem_cons.mp hl with rfl | hqs
          · exact mem_union_left _ hbp
          · exact mem_union_right _ (ih hqs)
      exact hfold_mem pairs18 hp hbB
    · intro b₀ hb₀
      have hfold_sub : ∀ l : List (Fin 11 × Fin 11), (∀ p ∈ l, B p ⊆ W) →
          b₀ ∈ (l.map B).foldr (· ∪ ·) ∅ → b₀ ∈ W := by
        intro l hl_sub hmem
        induction l with
        | nil => simp at hmem
        | cons q qs ih =>
          rcases mem_union.mp hmem with hq | hqs
          · exact hl_sub q List.mem_cons_self hq
          · exact ih (fun p hp ↦ hl_sub p (List.mem_cons_of_mem q hp)) hqs
      exact hfold_sub pairs18 hB_sub_W hb₀
  have hsum_split : ∑ b₀ ∈ W,
      (((ex2Rem45 \ b₀).powersetCard 2).filter
        (fun b₁ ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ b₁)) <
          bestHand7 (ex2P1 ∪ (ex2Flop ∪ b₁)))).card =
      (pairs18.map (fun p ↦ (B p).card * fval p)).sum := by
    have hfold : ∀ (l : List (Fin 11 × Fin 11)),
        l.Pairwise (fun p q ↦ Disjoint (B p) (B q)) →
        (∀ p ∈ l, ∀ b₀ ∈ B p,
          (((ex2Rem45 \ b₀).powersetCard 2).filter
            (fun b₁ ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ b₁)) <
              bestHand7 (ex2P1 ∪ (ex2Flop ∪ b₁)))).card = fval p) →
        ∑ b₀ ∈ (l.map B).foldr (· ∪ ·) ∅,
          (((ex2Rem45 \ b₀).powersetCard 2).filter
            (fun b₁ ↦ bestHand7 (ex2P2 ∪ (ex2Flop ∪ b₁)) <
              bestHand7 (ex2P1 ∪ (ex2Flop ∪ b₁)))).card =
          (l.map (fun p ↦ (B p).card * fval p)).sum := by
      intro l hl_disj hl_val
      induction l with
      | nil => simp
      | cons p ps ih =>
        rcases List.pairwise_cons.mp hl_disj with ⟨hp_disj, hps_disj⟩
        have hdisj_fold : Disjoint (B p) ((ps.map B).foldr (· ∪ ·) ∅) := by
          rw [Finset.disjoint_left]
          intro d hd hfold_d
          have hex : ∀ r : List (Fin 11 × Fin 11), d ∈ (r.map B).foldr (· ∪ ·) ∅ →
              ∃ q ∈ r, d ∈ B q := by
            intro r hr
            induction r with
            | nil => simp at hr
            | cons r₀ rs ihr =>
              rcases mem_union.mp hr with hr₀ | hrs
              · exact ⟨r₀, List.mem_cons_self, hr₀⟩
              · rcases ihr hrs with ⟨q, hq, hdq⟩
                exact ⟨q, List.mem_cons_of_mem r₀ hq, hdq⟩
          rcases hex ps hfold_d with ⟨q, hq, hdq⟩
          exact disjoint_left.mp (hp_disj q hq) hd hdq
        rw [List.map_cons, List.foldr_cons, Finset.sum_union hdisj_fold, List.map_cons,
          List.sum_cons, ih hps_disj (fun q hq ↦ hl_val q (List.mem_cons_of_mem p hq))]
        congr 1
        rw [Finset.sum_congr rfl fun b₀ hb₀ ↦ hl_val p List.mem_cons_self b₀ hb₀,
          Finset.sum_const, smul_eq_mul]
    rw [hW_eq]
    refine hfold pairs18 hB_disj fun p hp b₀ hb₀ ↦ ?_
    have hb₀W := hB_sub_W p hp hb₀
    rcases mem_filter.mp hb₀W with ⟨hb₀_pow, _⟩
    have hcard := (mem_powersetCard.mp hb₀_pow).2
    rcases card_eq_two.mp hcard with ⟨c₁, c₂, hne, rfl⟩
    have hsub2 : ex2SubsetCounts (ex2Rem45 \ {c₁, c₂}) = ex2Sub2Counts ex2InitCounts p.1 p.2 := by
      rcases eq_or_ne p.1 p.2 with hpeq | hpne
      · have hP : ({c₁, c₂} : Finset Card) ⊆ ex2Subset p.1 := by
          simpa [P, hpeq] using (mem_filter.mp hb₀).2
        have hp21 : p.2 = p.1 := hpeq.symm
        rw [hp21]
        exact ex2_subsetCounts_sdiff_pair hne (hP (mem_insert_self _ _))
          (hP (mem_insert_of_mem (mem_singleton_self _)))
      · have hP : (({c₁, c₂} : Finset Card) ∩ ex2Subset p.1).card = 1 ∧
            (({c₁, c₂} : Finset Card) ∩ ex2Subset p.2).card = 1 := by
          simpa [P, hpne] using (mem_filter.mp hb₀).2
        rcases card_eq_one.mp hP.1 with ⟨a, ha⟩
        rcases card_eq_one.mp hP.2 with ⟨b, hb⟩
        have ha_in := ha ▸ mem_singleton_self a
        have hb_in := hb ▸ mem_singleton_self b
        have hai := (mem_inter.mp ha_in).2
        have hbj := (mem_inter.mp hb_in).2
        have hab_ne : a ≠ b := fun heq ↦
          disjoint_left.mp (ex2Subset_pairwiseDisjoint (mem_univ p.1) (mem_univ p.2) hpne)
            hai (heq ▸ hbj)
        have hd_eq : ({c₁, c₂} : Finset Card) = {a, b} := (Finset.eq_of_subset_of_card_le
          (fun x hx ↦ by
            rcases mem_insert.mp hx with rfl | hx'
            · exact (mem_inter.mp ha_in).1
            · rw [mem_singleton.mp hx']; exact (mem_inter.mp hb_in).1)
          (by rw [card_pair hab_ne, card_pair hne])).symm
        rw [hd_eq]
        exact ex2_subsetCounts_sdiff_pair hab_ne hai hbj
    rw [ex2_subset_winPairs_card sdiff_subset, hsub2]
  have hB_card : ∀ p ∈ pairs18,
      (B p).card = if p.1 = p.2 then Nat.choose (ex2InitCounts p.1) 2
        else ex2InitCounts p.1 * ex2InitCounts p.2 := by
    intro p hp
    by_cases heq : p.1 = p.2
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h)]
      have hfc : (ex2Rem45.powersetCard 2).filter (P p) =
          (ex2Rem45.powersetCard 2).filter (fun d ↦ d ⊆ ex2Subset p.1) :=
        Finset.filter_congr fun d _ ↦ iff_of_eq (by
          dsimp only [P]; exact ite_eq_left_iff.mpr (fun h ↦ absurd heq h))
      change ((ex2Rem45.powersetCard 2).filter (P p)).card = Nat.choose (ex2InitCounts p.1) 2
      rw [hfc]
      convert ex2_subset_diag_count p.1
    · have hlt : p.1 < p.2 := by
        simp only [pairs18, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl heq | decide
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq)]
      have hfc : (ex2Rem45.powersetCard 2).filter (P p) =
          (ex2Rem45.powersetCard 2).filter
            (fun d ↦ (d ∩ ex2Subset p.1).card = 1 ∧ (d ∩ ex2Subset p.2).card = 1) :=
        Finset.filter_congr fun d _ ↦ iff_of_eq (by
          dsimp only [P]; exact ite_eq_right_iff.mpr (fun h ↦ absurd h heq))
      change ((ex2Rem45.powersetCard 2).filter (P p)).card = ex2InitCounts p.1 * ex2InitCounts p.2
      rw [hfc]
      convert ex2_subset_pair_count p.1 p.2 hlt
  rw [hfib, hsum_split, List.map_congr_left fun p hp ↦ by rw [hB_card p hp]]
  dsimp only [pairs18, fval]
  decide

/-- Exact two-run joint win probability `\P(R_i = 1, R_j = 1) = 38 / 2365` for distinct runs
`i ≠ j` (`2 ≤ n`, `2 * n ≤ 45`). -/
theorem ex2Return_jointWin {n : ℕ} (hn : 2 * n ≤ 45) {i j : Fin n} (hij : i ≠ j) :
    (turnRunsMeasure n).real {b | ex2Return n i b = 1 ∧ ex2Return n j b = 1} = 38 / 2365 := by
  classical
  have hm1 : Measurable (fun b : Fin n → Finset Card ↦ (b i, b j)) := measurable_of_countable _
  have hm2 : Measurable (fun b : Fin 2 → Finset Card ↦ (b 0, b 1)) := measurable_of_countable _
  have hs : MeasurableSet {p : Finset Card × Finset Card |
      ex2BoardReturn p.1 = 1 ∧ ex2BoardReturn p.2 = 1} := MeasurableSet.of_discrete
  have hmap := congrArg (fun μ : Measure (Finset Card × Finset Card) ↦
    μ.real {p | ex2BoardReturn p.1 = 1 ∧ ex2BoardReturn p.2 = 1})
    (map_turnRunsMeasure_pair hn hij)
  rw [measureReal_def, Measure.map_apply hm1 hs, measureReal_def, Measure.map_apply hm2 hs] at hmap
  have hred : (turnRunsMeasure n).real {b | ex2Return n i b = 1 ∧ ex2Return n j b = 1} =
      (turnRunsMeasure 2).real {b | ex2BoardReturn (b 0) = 1 ∧ ex2BoardReturn (b 1) = 1} := by
    simpa [measureReal_def, ex2Return_apply] using hmap
  rw [hred, measureReal_def, turnRunsMeasure_def, Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Measure.uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_natCast, turnValidRuns_card_two]
  simp only [Set.mem_ofPred_eq]
  rw [card_turnValidRuns_two_win_win]
  norm_num

/-- Pairwise covariance `Cov(R_i, R_j) = -153643 / 42144300 < 0` for `2 ≤ n`, `2 * n ≤ 45`, and
`i ≠ j`. -/
theorem covariance_ex2Return {n : ℕ} (hn : 2 * n ≤ 45) {i j : Fin n} (hij : i ≠ j) :
    cov[ex2Return n i, ex2Return n j; turnRunsMeasure n] = -153643 / 42144300 := by
  have := isProbabilityMeasure_turnRunsMeasure hn
  have hmi := memLp_ex2Return hn i
  have hmj := memLp_ex2Return hn j
  rw [covariance_eq_sub hmi hmj, integral_ex2Return hn i, integral_ex2Return hn j]
  have hjw := ex2Return_jointWin hn hij
  have hprod : ∀ b ∈ turnValidRuns n,
      ex2Return n i b * ex2Return n j b =
        (1 : ℝ) * (if ex2Return n i b = 1 ∧ ex2Return n j b = 1 then 1 else 0) := by
    intro b hb
    have hbi := (mem_turnValidRuns_iff.mp hb).1 i
    have hbj := (mem_turnValidRuns_iff.mp hb).1 j
    rcases ex2BoardReturn_zero_or_one hbi with hi | hi <;>
      rcases ex2BoardReturn_zero_or_one hbj with hj | hj <;>
      simp [ex2Return_apply, hi, hj]
  have hep : (turnRunsMeasure n)[ex2Return n i * ex2Return n j] = 38 / 2365 := by
    change (turnRunsMeasure n)[fun b ↦ ex2Return n i b * ex2Return n j b] = 38 / 2365
    rw [integral_const_mul_indicator_eq, Finset.sum_congr rfl hprod,
      inv_card_mul_sum_const_indicator]
    linarith [hjw]
  rw [hep]
  norm_num

/-- Mean return `\eqref{mean-Hellmuth}` for `n` runs in Example 3 (`1 ≤ n`, `2 * n ≤ 45`). -/
theorem mean_Hellmuth {n : ℕ} (hn1 : 1 ≤ n) (hn : 2 * n ≤ 45) :
    (turnRunsMeasure n)[sampleMean (ex2Return n)] = 139 / 990 := by
  have := isProbabilityMeasure_turnRunsMeasure hn
  rw [exchangeable_integral_sampleMean hn1 (isExchangeable_ex2Return n)
    ((memLp_ex2Return hn ⟨0, by omega⟩).integrable one_le_two),
    integral_ex2Return hn]

/-- Exact variance `\eqref{Var-Hellmuth}` for `n` runs in Example 3 (`1 ≤ n`, `2 * n ≤ 45`). -/
theorem var_Hellmuth {n : ℕ} (hn1 : 1 ≤ n) (hn : 2 * n ≤ 45) :
    Var[sampleMean (ex2Return n); turnRunsMeasure n] = ex2VarFormula n := by
  have := isProbabilityMeasure_turnRunsMeasure hn
  have hv := exchangeable_variance_sampleMean_of_one_le hn1 (isExchangeable_ex2Return n)
    (memLp_ex2Return hn ⟨0, by omega⟩) (-153643 / 42144300) fun h2 ↦
      (covariance_ex2Return hn (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
        (by intro h; have := congrArg Fin.val h; simp at this)).symm
  rw [hv, variance_ex2Return hn, ex2VarFormula_def]
  ring

/-- Running it `n` times (`2 ≤ n`, `2 * n ≤ 45`) reduces variance strictly below `Var(R_1) / n`. -/
theorem var_Hellmuth_lt_single {n : ℕ} (hn2 : 2 ≤ n) (hn : 2 * n ≤ 45) :
    Var[sampleMean (ex2Return n); turnRunsMeasure n] <
      Var[ex2Return n ⟨0, by omega⟩; turnRunsMeasure n] / (n : ℝ) := by
  have := isProbabilityMeasure_turnRunsMeasure hn
  refine exchangeable_variance_sampleMean_lt hn2 (isExchangeable_ex2Return n)
    (memLp_ex2Return hn ⟨0, by omega⟩) ?_
  rw [covariance_ex2Return hn (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by intro h; have := congrArg Fin.val h; simp at this)]
  norm_num

/-- Table 4 summary for `n ∈ {1, 2, 3, 4}`: exact mean `139 / 990`, exact
rational variances, and 6-decimal approximations (`< 5 × 10⁻⁷`). -/
theorem table3_Hellmuth :
    ((turnRunsMeasure 1)[sampleMean (ex2Return 1)] = 139 / 990 ∧
      |(turnRunsMeasure 1)[sampleMean (ex2Return 1)] - 0.140404| < 1 / 2000000 ∧
      Var[sampleMean (ex2Return 1); turnRunsMeasure 1] = 118289 / 980100 ∧
      |Var[sampleMean (ex2Return 1); turnRunsMeasure 1] - 0.120691| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (ex2Return 1); turnRunsMeasure 1] - 0.347406| < 1 / 2000000) ∧
    ((turnRunsMeasure 2)[sampleMean (ex2Return 2)] = 139 / 990 ∧
      |(turnRunsMeasure 2)[sampleMean (ex2Return 2)] - 0.140404| < 1 / 2000000 ∧
      Var[sampleMean (ex2Return 2); turnRunsMeasure 2] = 616598 / 10536075 ∧
      |Var[sampleMean (ex2Return 2); turnRunsMeasure 2] - 0.058523| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (ex2Return 2); turnRunsMeasure 2] - 0.241914| < 1 / 2000000) ∧
    ((turnRunsMeasure 3)[sampleMean (ex2Return 3)] = 139 / 990 ∧
      |(turnRunsMeasure 3)[sampleMean (ex2Return 3)] - 0.140404| < 1 / 2000000 ∧
      Var[sampleMean (ex2Return 3); turnRunsMeasure 3] = 1593047 / 42144300 ∧
      |Var[sampleMean (ex2Return 3); turnRunsMeasure 3] - 0.037800| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (ex2Return 3); turnRunsMeasure 3] - 0.194422| < 1 / 2000000) ∧
    ((turnRunsMeasure 4)[sampleMean (ex2Return 4)] = 139 / 990 ∧
      |(turnRunsMeasure 4)[sampleMean (ex2Return 4)] - 0.140404| < 1 / 2000000 ∧
      Var[sampleMean (ex2Return 4); turnRunsMeasure 4] = 2312749 / 84288600 ∧
      |Var[sampleMean (ex2Return 4); turnRunsMeasure 4] - 0.027438| < 1 / 2000000 ∧
      |Real.sqrt Var[sampleMean (ex2Return 4); turnRunsMeasure 4] - 0.165646| < 1 / 2000000) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm := mean_Hellmuth (n := 1) (by omega) (by omega)
    rw [var_Hellmuth (n := 1) (by omega) (by omega)]
    exact ⟨hm, hm ▸ table3_mean_bound, table3_bounds_one⟩
  · have hm := mean_Hellmuth (n := 2) (by omega) (by omega)
    rw [var_Hellmuth (n := 2) (by omega) (by omega)]
    exact ⟨hm, hm ▸ table3_mean_bound, table3_bounds_two⟩
  · have hm := mean_Hellmuth (n := 3) (by omega) (by omega)
    rw [var_Hellmuth (n := 3) (by omega) (by omega)]
    exact ⟨hm, hm ▸ table3_mean_bound, table3_bounds_three⟩
  · have hm := mean_Hellmuth (n := 4) (by omega) (by omega)
    rw [var_Hellmuth (n := 4) (by omega) (by omega)]
    exact ⟨hm, hm ▸ table3_mean_bound, table3_bounds_four⟩

/-- Z-score check on `turnRunsMeasure 4`: Player 1's realized 3/4 return is approximately `3.68`
standard deviations above the mean `139 / 990` (line 246 of `arXiv:2409.03607`). -/
theorem ex2_fourRuns_sd_zscore :
    |(3 / 4 - (turnRunsMeasure 4)[sampleMean (ex2Return 4)]) /
      Real.sqrt Var[sampleMean (ex2Return 4); turnRunsMeasure 4] - 3.68| < 0.01 := by
  rw [mean_Hellmuth (n := 4) (by omega) (by omega), var_Hellmuth (n := 4) (by omega) (by omega)]
  exact ex2_fourRuns_zscore_bound

end Papers.arxiv_2409_03607
