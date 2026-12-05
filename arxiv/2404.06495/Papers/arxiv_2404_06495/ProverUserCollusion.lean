module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenhao Wang, Lulu Zhou, Aviv Yaish, Fan
   Zhang, Ben Fisch, Benjamin Livshits, "$Prooφ$: A ZKP Market Mechanism", arXiv:2404.06495,
   https://arxiv.org/abs/2404.06495. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06495.SybilAndCapacity
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Prover–User Collusion Analysis (Proposition 7)

This module formalizes Proposition 7 (`prop:collusion-prover-user`, `main.tex:683-686`) of
*"$Proo\varphi$: A ZKP Market Mechanism"* (`arXiv:2404.06495`), proving that whenever a prover
and a user collude by deviating from their honest bids, there always exist honest bids for the
other provers and users causing the coalition to receive strictly lower joint utility.

## Main results

* `collusion_prover_user_can_lose`: Proposition 7 (`prop:collusion-prover-user`).
-/

public section

namespace Papers.arxiv_2404_06495

open Cslib.GameTheory.SingleParameter
open Cslib.GameTheory.SingleParameter.MultiUnit

private theorem exists_two_other_fin {N : ℕ} (hN : 3 ≤ N) (j : Fin N) :
    ∃ k₁ k₂ : Fin N, k₁ ≠ j ∧ k₂ ≠ j ∧ k₁ ≠ k₂ := by
  classical
  have hcard : 2 ≤ (Finset.univ.erase j : Finset (Fin N)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_fin]
    omega
  obtain ⟨k₁, hk₁, k₂, hk₂, hne⟩ :=
    Finset.one_lt_card.1 (Nat.lt_of_lt_of_le Nat.one_lt_two hcard)
  exact ⟨k₁, k₂, (Finset.mem_erase.1 hk₁).1, (Finset.mem_erase.1 hk₂).1, hne⟩

/-- Helper for user profiles where `K` honest users have fee `v` and the last user `i = ⟨K, _⟩`
has fee `f < v`: user `i` has rank `K` and every rank `r < K` has fee `v`. -/
private theorem lastUser_rank_and_fee {K : ℕ} {v f : ℝ} (hfv : f < v) :
    let i : Fin (K + 1) := ⟨K, Nat.lt_succ_self K⟩
    let u : Fin (K + 1) → ℝ := fun a => if a = i then f else v
    userRank u i = K ∧ (∀ r < K, feeAtRank u r = v) := by
  intro i u
  have hanti : Antitone u := by
    intro a b hab
    simp only [u]
    by_cases ha : a = i <;> by_cases hb : b = i
    · subst ha hb; exact le_rfl
    · exfalso
      have : b.val < K := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 b.isLt)
        (fun h => hb (Fin.ext h))
      have : a.val = K := congrArg Fin.val ha
      omega
    · rw [ite_eq_right ha, ite_eq_left hb]; linarith
    · rw [ite_eq_right ha, ite_eq_right hb]
  refine ⟨userRank_eq_val_of_antitone hanti i, fun r hr => ?_⟩
  rw [feeAtRank_eq_of_antitone hanti (Nat.lt_succ_of_lt hr)]
  have hne : (⟨r, Nat.lt_succ_of_lt hr⟩ : Fin (K + 1)) ≠ i := fun h => by
    have := congrArg Fin.val h; simp [i] at this; omega
  simp [u, hne]

/-- Existential conclusion of Proposition 7 for private case-lemma factoring. -/
private def ProverUserLossWitness {N : ℕ} (j : Fin N) (s s' : ℕ) (p p' f f' : ℝ) : Prop :=
  ∃ (n : ℕ) (i : Fin n) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
    (∀ a, 0 ≤ users a) ∧
    (∀ k, k ≠ j → 1 ≤ (provers k).capacity ∧ 0 ≤ (provers k).cost) ∧
    users i = f ∧
    provers j = ⟨s, p⟩ ∧
    let out₀ := prooPhiOutcome users provers
    let out₁ :=
      prooPhiOutcome (Function.update users i f') (Function.update provers j ⟨s', p'⟩)
    outcomeProverUtility out₁ j p + outcomeUserUtility out₁ i f <
      outcomeProverUtility out₀ j p + outcomeUserUtility out₀ i f

/-- Packages a two-tier prover/user witness for Proposition 7 into the existential conclusion. -/
private theorem mk_prover_user_witness {N n : ℕ} {j k₁ : Fin N} {i : Fin n}
    {s s' : ℕ} {p p' f f' v c₁ M : ℝ}
    (hf : 0 ≤ f) (hv : 0 ≤ v) (hc₁ : 0 ≤ c₁) (hM : 0 ≤ M)
    (hloss :
      let users : Fin n → ℝ := fun a => if a = i then f else v
      let provers : Fin N → ProverBid := fun k =>
        if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, c₁⟩ else ⟨1, M⟩
      let out₀ := prooPhiOutcome users provers
      let out₁ :=
        prooPhiOutcome (Function.update users i f') (Function.update provers j ⟨s', p'⟩)
      outcomeProverUtility out₁ j p + outcomeUserUtility out₁ i f <
        outcomeProverUtility out₀ j p + outcomeUserUtility out₀ i f) :
    ProverUserLossWitness j s s' p p' f f' :=
  ⟨n, i, fun a => if a = i then f else v,
    fun k => if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, c₁⟩ else ⟨1, M⟩,
    fun a => by dsimp only; split_ifs <;> assumption,
    fun k hk => by dsimp only; rw [ite_eq_right hk]; split_ifs <;> exact ⟨le_rfl, by assumption⟩,
    by simp, by simp, hloss⟩

/-! ### Case lemmas for Proposition 7 (`prop:collusion-prover-user`) -/

/-- Case 1 of Proposition 7: prover `j` underreports capacity (`s' < s`). -/
private theorem collusion_prover_user_case_cap_lt {N : ℕ} (hN : 3 ≤ N) (j : Fin N)
    {s s' : ℕ} (hs : 1 ≤ s) (hs_lt : s' < s) {p p' : ℝ} (hp : 0 ≤ p)
    {f f' : ℝ} (hf : 0 ≤ f) :
    ProverUserLossWitness j s s' p p' f f' := by
  classical
  obtain ⟨k₁, _, hk₁j, _, _⟩ := exists_two_other_fin hN j
  set v := max (p + 2) (max f f') + 5
  set M := max v p' + 10
  let K : ℕ := s + 2
  let n : ℕ := K + 1
  let i : Fin n := ⟨K, Nat.lt_succ_self K⟩
  let users : Fin n → ℝ := fun a => if a = i then f else v
  let provers : Fin N → ProverBid := fun k =>
    if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, p + 1⟩ else ⟨1, M⟩
  have hfv : f < v := by
    have : f ≤ max f f' := le_max_left _ _
    have : max f f' ≤ max (p + 2) (max f f') := le_max_right _ _
    linarith
  have hf'v : f' < v := by
    have : f' ≤ max f f' := le_max_right _ _
    have : max f f' ≤ max (p + 2) (max f f') := le_max_right _ _
    linarith
  have hpv : p + 1 < v := by
    have : p + 2 ≤ max (p + 2) (max f f') := le_max_left _ _
    linarith
  have hvM : v < M := by
    have : v ≤ max v p' := le_max_left _ _
    linarith
  have hu_upd : Function.update users i f' = fun a => if a = i then f' else v := by
    ext a; by_cases ha : a = i <;> simp [users, ha]
  obtain ⟨hri0, hfee0⟩ := lastUser_rank_and_fee (K := K) hfv
  obtain ⟨hri1, hfee1⟩ := lastUser_rank_and_fee (K := K) hf'v
  rw [← hu_upd] at hri1 hfee1
  have husers_le : ∀ a : Fin n, users a ≤ v := fun a => by
    dsimp only [users]; split_ifs <;> linarith
  have husers'_le : ∀ a : Fin n, Function.update users i f' a ≤ v := fun a => by
    rw [hu_upd]; dsimp only; split_ifs <;> linarith
  have heval : ∀ (u : Fin n → ℝ) (sVal : ℕ), sVal ≤ s →
      (∀ a, u a ≤ v) → (∀ r < K, feeAtRank u r = v) →
      let q := Function.update provers j ⟨sVal, p⟩
      allocProverCount u q = 1 ∧ proverRank q j = 0 ∧ costAtRank q 1 = p + 1 ∧
        cumCap q 1 = sVal := by
    intro u sVal hsVal hu_le hfee_u q
    have hq_k₁ : (q k₁).cost = p + 1 := by simp [q, provers, hk₁j]
    have hq_j : q j = ⟨sVal, p⟩ := by simp [q]
    have hsep : ∀ k : Fin N, k ≠ k₁ → (q k).cost < p + 1 ∨ v < (q k).cost := fun k hk => by
      by_cases hkj : k = j
      · subst hkj; left; rw [hq_j]; linarith
      · right
        have hqk : q k = ⟨1, M⟩ := by simp [q, provers, hkj, hk]
        rw [hqk]; exact hvM
    have hsep' : ∀ k : Fin N, k ≠ k₁ → (q k).cost < p + 1 ∨ p + 1 < (q k).cost :=
      fun k hk => (hsep k hk).imp id (fun h => by linarith)
    obtain ⟨_, hcostL, hlt_iff, hcapL⟩ := threshold_proverRank_props hq_k₁ hsep'
    have hSlt : (Finset.univ.filter fun k : Fin N => (q k).cost < p + 1) = {j} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlt
        by_contra hkj
        by_cases hk1 : k = k₁
        · subst hk1; linarith
        · have hqk : q k = ⟨1, M⟩ := by simp [q, provers, hkj, hk1]
          rw [hqk] at hlt; dsimp only at hlt; linarith
      · rintro rfl; rw [hq_j]; linarith
    have hL1 : (Finset.univ.filter fun k : Fin N => (q k).cost < p + 1).card = 1 := by
      rw [hSlt]; simp
    have hcum1 : cumCap q 1 = sVal := by
      rw [← hL1, hcapL, hSlt, Finset.sum_singleton, hq_j]
    have hℓ1 : allocProverCount u q = 1 := by
      have h := allocProverCount_threshold_eq hq_k₁ hsep (by linarith) hu_le
        (by convert (show sVal < n by omega) using 1; rw [← hcum1]; congr 1)
        (by
          have heq : cumCap q ((@Finset.filter _ (fun k : Fin N => (q k).cost < p + 1)
              (Classical.decPred _) Finset.univ).card) = sVal := by
            rw [← hcum1]; congr 1
          rw [heq, hfee_u sVal (by omega)]
          linarith)
      rw [h]; convert hL1 using 2
    have hrj0 : proverRank q j = 0 := by
      have := (hlt_iff j).2 (by rw [hq_j]; linarith)
      rw [hL1] at this; omega
    exact ⟨hℓ1, hrj0, hL1 ▸ hcostL, hcum1⟩
  have hprovers_self : Function.update provers j ⟨s, p⟩ = provers := by
    ext k <;> by_cases hk : k = j <;> simp [provers, hk]
  obtain ⟨hℓ₀, hrj₀, hcost₀, hcum₀⟩ := heval users s le_rfl husers_le hfee0
  rw [hprovers_self] at hℓ₀ hrj₀ hcost₀ hcum₀
  set provers' := Function.update provers j ⟨s', p'⟩
  have hℓ₁_le : allocProverCount (Function.update users i f') provers' ≤ 1 := by
    refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
    have hcard_lt : (Finset.univ.filter fun k : Fin N => (provers' k).cost < M).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun k : Fin N => (provers' k).cost < M) ⊆ {j, k₁} := by
        intro k hk
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hpk : provers' k = ⟨1, M⟩ := by simp [provers', provers, hnot.1, hnot.2]
        have hlt := (Finset.mem_filter.1 hk).2
        rw [hpk] at hlt; dsimp only at hlt; linarith
      calc (Finset.univ.filter fun k : Fin N => (provers' k).cost < M).card
          ≤ ({j, k₁} : Finset (Fin N)).card := Finset.card_le_card hsub
        _ ≤ 2 := Finset.card_le_two
    have hM_le : M ≤ costAtRank provers' r :=
      le_costAtRank_of_card_lt hfr.1 (by omega)
    obtain ⟨a, ha⟩ := exists_userRank_eq (Function.update users i f') hfr.2.1
    have hfee_le : feeAtRank (Function.update users i f') (cumCap provers' r) ≤ v := by
      rw [feeAtRank_eq_of_rank ha]; exact husers'_le a
    have := hfr.2.2; linarith
  have hcum₁_le :
      cumCap provers' (allocProverCount (Function.update users i f') provers') < K := by
    rcases Nat.eq_zero_or_pos (allocProverCount (Function.update users i f') provers') with
      h0 | hpos
    · rw [h0, cumCap_zero]; omega
    · have h1 : allocProverCount (Function.update users i f') provers' = 1 := by omega
      rw [h1]
      obtain ⟨x, hx⟩ := exists_proverRank_eq provers' (by omega : 0 < N)
      rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hx, cumCap_zero, zero_add]
      by_cases hxj : x = j
      · subst hxj; simp only [provers', Function.update_self]; omega
      · by_cases hxk₁ : x = k₁
        · subst hxk₁
          have hpk1 : provers' x = ⟨1, p + 1⟩ := by simp [provers', provers, hxj]
          rw [hpk1]; dsimp only; omega
        · have hpx : provers' x = ⟨1, M⟩ := by simp [provers', provers, hxj, hxk₁]
          rw [hpx]; dsimp only; omega
  have hu_i0 : outcomeUserUtility (prooPhiOutcome users provers) i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri0, hℓ₀, hcum₀]; omega)
  have hu_i1 :
      outcomeUserUtility (prooPhiOutcome (Function.update users i f') provers') i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri1]; omega)
  obtain ⟨hℓ_cap, hrj_cap, hcost_cap, _⟩ :=
    heval (Function.update users i f') s' hs_lt.le husers'_le hfee1
  have hpdsic := isProverDSIC_iff.1 prooPhi_isProverDSIC (Function.update users i f') provers' j p
  have hupd_cap : Function.update provers' j ⟨(provers' j).capacity, p⟩ =
      Function.update provers j ⟨s', p⟩ := by
    ext k <;> by_cases hk : k = j <;> simp [provers', hk]
  rw [prooPhiMechanism_run, prooPhiMechanism_run, hupd_cap] at hpdsic
  have hp0 : outcomeProverUtility (prooPhiOutcome users provers) j p = (s : ℝ) := by
    rw [prooPhi_proverUtility_of_lt (by omega), hℓ₀, hcost₀]
    simp only [provers, ite_true]; linarith
  have hp_cap : outcomeProverUtility
      (prooPhiOutcome (Function.update users i f') (Function.update provers j ⟨s', p⟩)) j p =
      (s' : ℝ) := by
    rw [prooPhi_proverUtility_of_lt (by omega), hℓ_cap, hcost_cap]
    simp only [Function.update_self]; linarith
  refine mk_prover_user_witness (j := j) (k₁ := k₁) (i := i) (v := v) (c₁ := p + 1) (M := M)
    hf (by linarith) (by linarith) (by linarith) ?_
  have hlt_s : (s' : ℝ) < (s : ℝ) := Nat.cast_lt.2 hs_lt
  linarith

/-- Case 2a of Proposition 7: prover `j` underreports cost (`p' < p`) with `s ≤ s'`. -/
private theorem collusion_prover_user_case_cost_lt {N : ℕ} (hN : 3 ≤ N) (j : Fin N)
    {s s' : ℕ} (hs : 1 ≤ s) (hs_le : s ≤ s') {p p' : ℝ} (hp' : 0 ≤ p') (hp_lt : p' < p)
    {f f' : ℝ} (hf : 0 ≤ f) :
    ProverUserLossWitness j s s' p p' f f' := by
  classical
  obtain ⟨k₁, _, hk₁j, _, _⟩ := exists_two_other_fin hN j
  let t : ℝ := (p' + p) / 2
  have ht_lo : p' < t := by dsimp only [t]; linarith
  have ht_hi : t < p := by dsimp only [t]; linarith
  set v := max p (max f f') + 5
  set M := v + 10
  let K : ℕ := s' + 2
  let n : ℕ := K + 1
  let i : Fin n := ⟨K, Nat.lt_succ_self K⟩
  let users : Fin n → ℝ := fun a => if a = i then f else v
  let provers : Fin N → ProverBid := fun k =>
    if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, t⟩ else ⟨1, M⟩
  have hfv : f < v := by
    have : f ≤ max f f' := le_max_left _ _
    have : max f f' ≤ max p (max f f') := le_max_right _ _
    linarith
  have hf'v : f' < v := by
    have : f' ≤ max f f' := le_max_right _ _
    have : max f f' ≤ max p (max f f') := le_max_right _ _
    linarith
  have hpv : p < v := by have : p ≤ max p (max f f') := le_max_left _ _; linarith
  have hu_upd : Function.update users i f' = fun a => if a = i then f' else v := by
    ext a; by_cases ha : a = i <;> simp [users, ha]
  obtain ⟨hri0, _⟩ := lastUser_rank_and_fee (K := K) hfv
  obtain ⟨hri1, hfee1⟩ := lastUser_rank_and_fee (K := K) hf'v
  rw [← hu_upd] at hri1 hfee1
  have husers_le : ∀ a : Fin n, users a ≤ v := fun a => by
    dsimp only [users]; split_ifs <;> linarith
  have husers'_le : ∀ a : Fin n, Function.update users i f' a ≤ v := fun a => by
    rw [hu_upd]; dsimp only; split_ifs <;> linarith
  have hrk₁0 : proverRank provers k₁ = 0 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    have hpk1 : (provers k₁).cost = t := by simp [provers, hk₁j]
    simp only [MultiUnit.Beats, hpk1]
    by_cases hkj : k = j
    · subst hkj
      have hpk : (provers k).cost = p := by simp [provers]
      rw [hpk]; rintro (h | ⟨h, _⟩) <;> linarith
    · by_cases hkk₁ : k = k₁
      · subst hkk₁; rw [hpk1]; rintro (h | ⟨_, h⟩)
        · linarith
        · exact lt_irrefl _ h
      · have hpk : (provers k).cost = M := by simp [provers, hkj, hkk₁]
        rw [hpk]; rintro (h | ⟨h, _⟩) <;> linarith
  have hrj0 : 1 ≤ proverRank provers j := by
    have hlt : proverRank provers k₁ < proverRank provers j :=
      proverRank_lt_iff.2 (Or.inl (by simp [provers, hk₁j]; linarith))
    omega
  have hℓ₀_le : allocProverCount users provers ≤ 1 := by
    refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
    have hcard_lt : (Finset.univ.filter fun k : Fin N => (provers k).cost < M).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun k : Fin N => (provers k).cost < M) ⊆ {j, k₁} := by
        intro k hk; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hc := (Finset.mem_filter.1 hk).2
        simp [provers, hnot.1, hnot.2] at hc
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hM_le : M ≤ costAtRank provers r :=
      le_costAtRank_of_card_lt hfr.1 (by omega)
    obtain ⟨a, ha⟩ := exists_userRank_eq users hfr.2.1
    have hfee_le : feeAtRank users (cumCap provers r) ≤ v := by
      rw [feeAtRank_eq_of_rank ha]; exact husers_le a
    have := hfr.2.2; linarith
  have hcum₀_le : cumCap provers (allocProverCount users provers) ≤ 1 := by
    calc cumCap provers (allocProverCount users provers)
        ≤ cumCap provers 1 := cumCap_mono provers hℓ₀_le
      _ = 1 := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hrk₁0, cumCap_zero, zero_add]
          simp [provers, hk₁j]
  set provers' := Function.update provers j ⟨s', p'⟩
  have hq_k₁ : (provers' k₁).cost = t := by simp [provers', provers, hk₁j]
  have hsep : ∀ k : Fin N, k ≠ k₁ → (provers' k).cost < t ∨ v < (provers' k).cost := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; left; simp [provers']; linarith
    · right; simp [provers', provers, hkj, hk]; linarith
  have hsep' : ∀ k : Fin N, k ≠ k₁ → (provers' k).cost < t ∨ t < (provers' k).cost :=
    fun k hk => (hsep k hk).imp id (fun h => by linarith)
  obtain ⟨_, hcostL, hlt_iff, hcapL⟩ := threshold_proverRank_props hq_k₁ hsep'
  have hSlt : (Finset.univ.filter fun k : Fin N => (provers' k).cost < t) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hlt; by_contra hkj
      by_cases hk1 : k = k₁
      · subst hk1; linarith
      · have : (provers' k).cost = M := by simp [provers', provers, hkj, hk1]
        linarith
    · rintro rfl; simp [provers']; linarith
  have hL1 : (Finset.univ.filter fun k : Fin N => (provers' k).cost < t).card = 1 := by
    rw [hSlt]; simp
  have hcum₁ : cumCap provers' 1 = s' := by
    rw [← hL1, hcapL, hSlt, Finset.sum_singleton]; simp [provers']
  have hℓ₁ : allocProverCount (Function.update users i f') provers' = 1 := by
    have h := allocProverCount_threshold_eq (users := Function.update users i f') hq_k₁ hsep
      (by linarith) husers'_le
      (by convert (show s' < n by omega) using 1; rw [← hcum₁]; congr 1)
      (by
        have heq : cumCap provers' ((@Finset.filter _ (fun k : Fin N => (provers' k).cost < t)
            (Classical.decPred _) Finset.univ).card) = s' := by
          rw [← hcum₁]; congr 1
        rw [heq, hfee1 s' (by omega)]; linarith)
    rw [h]; convert hL1 using 2
  have hrj1 : proverRank provers' j = 0 := by
    have := (hlt_iff j).2 (by simp [provers']; linarith)
    rw [hL1] at this; omega
  refine mk_prover_user_witness (j := j) (k₁ := k₁) (i := i) (v := v) (c₁ := t) (M := M)
    hf (by linarith) (by linarith) (by linarith) ?_
  have hp0 : outcomeProverUtility (prooPhiOutcome users provers) j p = 0 :=
    prooPhi_proverUtility_of_not_lt (by omega)
  have hu0 : outcomeUserUtility (prooPhiOutcome users provers) i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri0]; omega)
  have hp1 : outcomeProverUtility (prooPhiOutcome (Function.update users i f') provers') j p =
      (s' : ℝ) * (t - p) := by
    rw [prooPhi_proverUtility_of_lt (by omega), hℓ₁, ← hL1, hcostL]
    simp [provers']
  have hu1 :
      outcomeUserUtility (prooPhiOutcome (Function.update users i f') provers') i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri1, hℓ₁, hcum₁]; omega)
  have hs'_pos : (0 : ℝ) < (s' : ℝ) := by exact_mod_cast (by omega : 0 < s')
  have hneg : (s' : ℝ) * (t - p) < 0 := mul_neg_of_pos_of_neg hs'_pos (by linarith)
  linarith

/-- Case 2b of Proposition 7: prover `j` overreports cost (`p < p'`) with `s ≤ s'`. -/
private theorem collusion_prover_user_case_cost_gt {N : ℕ} (hN : 3 ≤ N) (j : Fin N)
    {s s' : ℕ} (hs : 1 ≤ s) (hs_le : s ≤ s') {p p' : ℝ} (hp : 0 ≤ p) (hp_gt : p < p')
    {f f' : ℝ} (hf : 0 ≤ f) :
    ProverUserLossWitness j s s' p p' f f' := by
  classical
  obtain ⟨k₁, _, hk₁j, _, _⟩ := exists_two_other_fin hN j
  let t : ℝ := (p + p') / 2
  have ht_lo : p < t := by dsimp only [t]; linarith
  have ht_hi : t < p' := by dsimp only [t]; linarith
  set v := max t (max f f') + 5
  set M := max v p' + 10
  let K : ℕ := s' + 2
  let n : ℕ := K + 1
  let i : Fin n := ⟨K, Nat.lt_succ_self K⟩
  let users : Fin n → ℝ := fun a => if a = i then f else v
  let provers : Fin N → ProverBid := fun k =>
    if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, t⟩ else ⟨1, M⟩
  have hfv : f < v := by
    have : f ≤ max f f' := le_max_left _ _
    have : max f f' ≤ max t (max f f') := le_max_right _ _
    linarith
  have hf'v : f' < v := by
    have : f' ≤ max f f' := le_max_right _ _
    have : max f f' ≤ max t (max f f') := le_max_right _ _
    linarith
  have htv : t < v := by have : t ≤ max t (max f f') := le_max_left _ _; linarith
  have hvM : v < M := by have : v ≤ max v p' := le_max_left _ _; linarith
  have hp'M : p' < M := by have : p' ≤ max v p' := le_max_right _ _; linarith
  have hu_upd : Function.update users i f' = fun a => if a = i then f' else v := by
    ext a; by_cases ha : a = i <;> simp [users, ha]
  obtain ⟨hri0, hfee0⟩ := lastUser_rank_and_fee (K := K) hfv
  obtain ⟨hri1, _⟩ := lastUser_rank_and_fee (K := K) hf'v
  rw [← hu_upd] at hri1
  have husers_le : ∀ a : Fin n, users a ≤ v := fun a => by
    dsimp only [users]; split_ifs <;> linarith
  have husers'_le : ∀ a : Fin n, Function.update users i f' a ≤ v := fun a => by
    rw [hu_upd]; dsimp only; split_ifs <;> linarith
  have hp_k₁ : (provers k₁).cost = t := by simp [provers, hk₁j]
  have hsep : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ v < (provers k).cost := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; left; simp [provers]; linarith
    · right; simp [provers, hkj, hk]; linarith
  have hsep' : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < t ∨ t < (provers k).cost :=
    fun k hk => (hsep k hk).imp id (fun h => by linarith)
  obtain ⟨_, hcostL, hlt_iff, hcapL⟩ := threshold_proverRank_props hp_k₁ hsep'
  have hSlt : (Finset.univ.filter fun k : Fin N => (provers k).cost < t) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hlt; by_contra hkj
      by_cases hk1 : k = k₁
      · subst hk1; linarith
      · have : (provers k).cost = M := by simp [provers, hkj, hk1]
        linarith
    · rintro rfl; simp [provers]; linarith
  have hL1 : (Finset.univ.filter fun k : Fin N => (provers k).cost < t).card = 1 := by
    rw [hSlt]; simp
  have hcum₀ : cumCap provers 1 = s := by
    rw [← hL1, hcapL, hSlt, Finset.sum_singleton]; simp [provers]
  have hℓ₀ : allocProverCount users provers = 1 := by
    have h := allocProverCount_threshold_eq hp_k₁ hsep (by linarith) husers_le
      (by convert (show s < n by omega) using 1; rw [← hcum₀]; congr 1)
      (by
        have heq : cumCap provers ((@Finset.filter _ (fun k : Fin N => (provers k).cost < t)
            (Classical.decPred _) Finset.univ).card) = s := by
          rw [← hcum₀]; congr 1
        rw [heq, hfee0 s (by omega)]; linarith)
    rw [h]; convert hL1 using 2
  have hrj0 : proverRank provers j = 0 := by
    have := (hlt_iff j).2 (by simp [provers]; linarith)
    rw [hL1] at this; omega
  set provers' := Function.update provers j ⟨s', p'⟩
  have hrk₁1 : proverRank provers' k₁ = 0 := by
    rw [proverRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro k _
    have hpk1 : (provers' k₁).cost = t := by simp [provers', provers, hk₁j]
    simp only [MultiUnit.Beats, hpk1]
    by_cases hkj : k = j
    · subst hkj
      have hpk : (provers' k).cost = p' := by simp [provers']
      rw [hpk]; rintro (h | ⟨h, _⟩) <;> linarith
    · by_cases hkk₁ : k = k₁
      · subst hkk₁; rw [hpk1]; rintro (h | ⟨_, h⟩)
        · linarith
        · exact lt_irrefl _ h
      · have hpk : (provers' k).cost = M := by simp [provers', provers, hkj, hkk₁]
        rw [hpk]; rintro (h | ⟨h, _⟩) <;> linarith
  have hrj1 : 1 ≤ proverRank provers' j := by
    have hlt : proverRank provers' k₁ < proverRank provers' j :=
      proverRank_lt_iff.2 (Or.inl (by simp [provers', provers, hk₁j]; linarith))
    omega
  have hℓ₁_le : allocProverCount (Function.update users i f') provers' ≤ 1 := by
    refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
    have hcard_lt : (Finset.univ.filter fun k : Fin N => (provers' k).cost < M).card ≤ 2 := by
      have hsub : (Finset.univ.filter fun k : Fin N => (provers' k).cost < M) ⊆ {j, k₁} := by
        intro k hk; by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have hc := (Finset.mem_filter.1 hk).2
        simp [provers', provers, hnot.1, hnot.2] at hc
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hM_le : M ≤ costAtRank provers' r :=
      le_costAtRank_of_card_lt hfr.1 (by omega)
    obtain ⟨a, ha⟩ := exists_userRank_eq (Function.update users i f') hfr.2.1
    have hfee_le : feeAtRank (Function.update users i f') (cumCap provers' r) ≤ v := by
      rw [feeAtRank_eq_of_rank ha]; exact husers'_le a
    have := hfr.2.2; linarith
  have hcum₁_le :
      cumCap provers' (allocProverCount (Function.update users i f') provers') ≤ 1 := by
    calc cumCap provers' (allocProverCount (Function.update users i f') provers')
        ≤ cumCap provers' 1 := cumCap_mono provers' hℓ₁_le
      _ = 1 := by
          rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hrk₁1, cumCap_zero, zero_add]
          simp [provers', provers, hk₁j]
  refine mk_prover_user_witness (j := j) (k₁ := k₁) (i := i) (v := v) (c₁ := t) (M := M)
    hf (by linarith) (by linarith) (by linarith) ?_
  have hp0 : outcomeProverUtility (prooPhiOutcome users provers) j p = (s : ℝ) * (t - p) := by
    rw [prooPhi_proverUtility_of_lt (by omega), hℓ₀, ← hL1, hcostL]
    simp [provers]
  have hu0 : outcomeUserUtility (prooPhiOutcome users provers) i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri0, hℓ₀, hcum₀]; omega)
  have hp1 :
      outcomeProverUtility (prooPhiOutcome (Function.update users i f') provers') j p = 0 :=
    prooPhi_proverUtility_of_not_lt (by omega)
  have hu1 :
      outcomeUserUtility (prooPhiOutcome (Function.update users i f') provers') i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri1]; omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hpos : 0 < (s : ℝ) * (t - p) := mul_pos hs_pos (by linarith)
  linarith

/-- Case 3 of Proposition 7: prover `j` overreports capacity (`s < s'`) at honest cost `p`. -/
private theorem collusion_prover_user_case_cap_gt {N : ℕ} (hN : 3 ≤ N) (j : Fin N)
    {s s' : ℕ} (hs : 1 ≤ s) (hs_gt : s < s') {p : ℝ} (hp : 0 ≤ p)
    {f f' : ℝ} (hf : 0 ≤ f) :
    ProverUserLossWitness j s s' p p f f' := by
  classical
  obtain ⟨k₁, _, hk₁j, _, _⟩ := exists_two_other_fin hN j
  set P := max p (max f f') + 1
  set v := P + 1
  set M := P + 10
  let K : ℕ := s + 1
  let n : ℕ := K + 1
  let i : Fin n := ⟨K, Nat.lt_succ_self K⟩
  let users : Fin n → ℝ := fun a => if a = i then f else v
  let provers : Fin N → ProverBid := fun k =>
    if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, P⟩ else ⟨1, M⟩
  have hpP : p < P := by have : p ≤ max p (max f f') := le_max_left _ _; linarith
  have hfP : f < P := by
    have : f ≤ max f f' := le_max_left _ _
    have : max f f' ≤ max p (max f f') := le_max_right _ _
    linarith
  have hf'P : f' < P := by
    have : f' ≤ max f f' := le_max_right _ _
    have : max f f' ≤ max p (max f f') := le_max_right _ _
    linarith
  have hu_upd : Function.update users i f' = fun a => if a = i then f' else v := by
    ext a; by_cases ha : a = i <;> simp [users, ha]
  obtain ⟨hri0, hfee0⟩ := lastUser_rank_and_fee (K := K) (by linarith : f < v)
  obtain ⟨hri1, _⟩ := lastUser_rank_and_fee (K := K) (by linarith : f' < v)
  rw [← hu_upd] at hri1
  have husers_le : ∀ a : Fin n, users a ≤ v := fun a => by
    dsimp only [users]; split_ifs <;> linarith
  have hp_k₁ : (provers k₁).cost = P := by simp [provers, hk₁j]
  have hsep : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < P ∨ v < (provers k).cost := by
    intro k hk
    by_cases hkj : k = j
    · subst hkj; left; simp [provers]; linarith
    · right; simp [provers, hkj, hk]; linarith
  have hsep' : ∀ k : Fin N, k ≠ k₁ → (provers k).cost < P ∨ P < (provers k).cost :=
    fun k hk => (hsep k hk).imp id (fun h => by linarith)
  obtain ⟨_, hcostL, hlt_iff, hcapL⟩ := threshold_proverRank_props hp_k₁ hsep'
  have hSlt : (Finset.univ.filter fun k : Fin N => (provers k).cost < P) = {j} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hlt; by_contra hkj
      by_cases hk1 : k = k₁
      · subst hk1; linarith
      · have : (provers k).cost = M := by simp [provers, hkj, hk1]
        linarith
    · rintro rfl; simp [provers]; linarith
  have hL1 : (Finset.univ.filter fun k : Fin N => (provers k).cost < P).card = 1 := by
    rw [hSlt]; simp
  have hcum₀ : cumCap provers 1 = s := by
    rw [← hL1, hcapL, hSlt, Finset.sum_singleton]; simp [provers]
  have hℓ₀ : allocProverCount users provers = 1 := by
    have h := allocProverCount_threshold_eq hp_k₁ hsep (by linarith) husers_le
      (by convert (show s < n by omega) using 1; rw [← hcum₀]; congr 1)
      (by
        have heq : cumCap provers ((@Finset.filter _ (fun k : Fin N => (provers k).cost < P)
            (Classical.decPred _) Finset.univ).card) = s := by
          rw [← hcum₀]; congr 1
        rw [heq, hfee0 s (by omega)]; linarith)
    rw [h]; convert hL1 using 2
  have hrj0 : proverRank provers j = 0 := by
    have := (hlt_iff j).2 (by simp [provers]; linarith)
    rw [hL1] at this; omega
  set provers' := Function.update provers j ⟨s', p⟩
  have hcosts_eq : (fun k => -(provers' k).cost) = fun k => -(provers k).cost := by
    ext k; by_cases hk : k = j <;> simp [provers', provers, hk]
  have hrj1 : proverRank provers' j = 0 := by
    rw [proverRank_eq_rank, hcosts_eq, ← proverRank_eq_rank]
    exact hrj0
  have hrk₁1 : proverRank provers' k₁ = 1 := by
    rw [proverRank_eq_rank, hcosts_eq, ← proverRank_eq_rank]
    have h := (threshold_proverRank_props hp_k₁ hsep').1
    rw [hL1] at h
    exact h
  have hcost1 : costAtRank provers' 1 = P := by
    rw [costAtRank_eq_of_rank hrk₁1]
    simp [provers', provers, hk₁j]
  have hcum₁ : cumCap provers' 1 = s' := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hrj1, cumCap_zero, zero_add]
    simp [provers']
  have hℓ₁ : allocProverCount (Function.update users i f') provers' = 0 := by
    rw [allocProverCount_eq_zero_iff]
    rintro ⟨_, hlt_n, hle_fee⟩
    rw [hcum₁] at hlt_n hle_fee
    rw [hcost1] at hle_fee
    have hs'_eq : s' = K := by omega
    have hfee_K : feeAtRank (Function.update users i f') s' = f' := by
      rw [hs'_eq, feeAtRank_eq_of_rank hri1, Function.update_self]
    rw [hfee_K] at hle_fee
    linarith
  refine mk_prover_user_witness (j := j) (k₁ := k₁) (i := i) (v := v) (c₁ := P) (M := M)
    hf (by linarith) (by linarith) (by linarith) ?_
  have hp0 : outcomeProverUtility (prooPhiOutcome users provers) j p = (s : ℝ) * (P - p) := by
    rw [prooPhi_proverUtility_of_lt (by omega), hℓ₀, ← hL1, hcostL]; simp [provers]
  have hu0 : outcomeUserUtility (prooPhiOutcome users provers) i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hri0, hℓ₀, hcum₀]; omega)
  have hp1 :
      outcomeProverUtility (prooPhiOutcome (Function.update users i f') provers') j p = 0 :=
    prooPhi_proverUtility_of_not_lt (by rw [hℓ₁]; omega)
  have hu1 :
      outcomeUserUtility (prooPhiOutcome (Function.update users i f') provers') i f = 0 :=
    prooPhi_userUtility_of_not_selected (by rw [hℓ₁, cumCap_zero]; omega)
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hpos : 0 < (s : ℝ) * (P - p) := mul_pos hs_pos (by linarith)
  linarith

/-- Case 4 of Proposition 7: prover `j` bids honestly (`s' = s`, `p' = p`) while user `i`
misreports (`f' ≠ f`). -/
private theorem collusion_prover_user_case_fee_ne {N : ℕ} (hN : 3 ≤ N) (j : Fin N)
    {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : 0 ≤ p)
    {f f' : ℝ} (hf : 0 ≤ f) (hf' : 0 ≤ f') (hf_ne : f' ≠ f) :
    ProverUserLossWitness j s s p p f f' := by
  classical
  obtain ⟨k₁, k₂, hk₁j, hk₂j, hk₁₂⟩ := exists_two_other_fin hN j
  let t : ℝ := (f + f') / 2
  have ht_eq : t = (f + f') / 2 := rfl
  have ht_pos : 0 < t := by
    rcases lt_or_gt_of_ne hf_ne with h | h <;> linarith
  by_cases htp : t < p
  · -- Subcase 4a: `t < p` — two zero-cost provers `k₁, k₂` ensure prover `j` is never allocated
    set M := max p (max f f') + 10
    let users : Fin 2 → ℝ := ![f, t]
    let provers : Fin N → ProverBid := fun k =>
      if k = j then ⟨s, p⟩ else if k = k₁ ∨ k = k₂ then ⟨1, 0⟩ else ⟨1, M⟩
    have hupd_p : Function.update provers j ⟨s, p⟩ = provers := by
      ext k <;> by_cases hk : k = j <;> simp [provers, hk]
    have hp_k₁ : (provers k₁).cost = 0 := by simp [provers, hk₁j]
    have hp_k₂ : (provers k₂).cost = 0 := by simp [provers, hk₂j]
    have hrank_lt2 : ∀ k : Fin N, proverRank provers k < 2 ↔ k = k₁ ∨ k = k₂ := by
      intro k
      have h0_lt : ∀ x : Fin N, x ≠ k₁ → x ≠ k₂ → 0 < (provers x).cost := fun x h1 h2 => by
        by_cases hxj : x = j
        · subst hxj; simp [provers]; linarith
        · simp [provers, hxj, h1, h2]
          have : p ≤ max p (max f f') := le_max_left _ _; linarith
      constructor
      · intro hlt
        by_contra hnot
        push Not at hnot
        have hsub : ({k₁, k₂} : Finset (Fin N)) ⊆
            Finset.univ.filter fun x => MultiUnit.Beats (fun y => -(provers y).cost) x k := by
          intro x hx
          refine Finset.mem_filter.2 ⟨Finset.mem_univ x, Or.inl ?_⟩
          have hx0 : (provers x).cost = 0 := by
            rcases Finset.mem_insert.1 hx with rfl | hx2
            · exact hp_k₁
            · rw [Finset.mem_singleton.1 hx2]; exact hp_k₂
          have hkpos := h0_lt k hnot.1 hnot.2
          linarith
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hk₁₂, ← MultiUnit.rank_def, ← proverRank_eq_rank] at hc
        omega
      · intro hk12
        have hsub : (Finset.univ.filter fun x =>
            MultiUnit.Beats (fun y => -(provers y).cost) x k) ⊆ {k₁, k₂} := by
          intro x hx
          have hb := (Finset.mem_filter.1 hx).2
          have hle : (provers x).cost ≤ (provers k).cost := by
            have := MultiUnit.le_of_beats hb; linarith
          have hk0 : (provers k).cost = 0 := hk12.elim (· ▸ hp_k₁) (· ▸ hp_k₂)
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have := h0_lt x hnot.1 hnot.2; linarith
        have hnot_self : k ∉ Finset.univ.filter fun x =>
            MultiUnit.Beats (fun y => -(provers y).cost) x k := fun hm =>
          MultiUnit.beats_irrefl _ k (Finset.mem_filter.1 hm).2
        have hssub : (Finset.univ.filter fun x =>
            MultiUnit.Beats (fun y => -(provers y).cost) x k) ⊂ {k₁, k₂} :=
          (Finset.ssubset_iff_of_subset hsub).2
            ⟨k, by rcases hk12 with rfl | rfl <;> simp, hnot_self⟩
        have hc := Finset.card_lt_card hssub
        rw [Finset.card_pair hk₁₂, ← MultiUnit.rank_def, ← proverRank_eq_rank] at hc
        exact hc
    have hcost1 : costAtRank provers 1 = 0 := by
      obtain ⟨x, hx⟩ := exists_proverRank_eq provers (by omega : 1 < N)
      rw [costAtRank_eq_of_rank hx]
      rcases (hrank_lt2 x).1 (by omega) with rfl | rfl <;> assumption
    have hcum1 : cumCap provers 1 = 1 := by
      obtain ⟨x, hx⟩ := exists_proverRank_eq provers (by omega : 0 < N)
      rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hx, cumCap_zero, zero_add]
      rcases (hrank_lt2 x).1 (by omega) with rfl | rfl <;> simp [provers, hk₁j, hk₂j]
    have hcum2 : cumCap provers 2 = 2 := by
      rw [cumCap_eq_sum]
      have hfilt : (Finset.univ.filter fun k : Fin N => proverRank provers k < 2) = {k₁, k₂} := by
        ext k; simp [hrank_lt2]
      rw [hfilt, Finset.sum_pair hk₁₂]
      simp [provers, hk₁j, hk₂j]
    have hℓ_eq : ∀ u : Fin 2 → ℝ, (∀ a, 0 ≤ u a) → allocProverCount u provers = 1 := fun u hu => by
      rw [allocProverCount_eq_iff_of_pos Nat.one_pos]
      refine ⟨⟨by omega, by omega, ?_⟩, fun hf2 => ?_⟩
      · rw [hcost1, hcum1]
        obtain ⟨a, ha⟩ := exists_userRank_eq u (by omega : 1 < 2)
        rw [feeAtRank_eq_of_rank ha]; exact hu a
      · have := hf2.2.1; rw [hcum2] at this; omega
    have hℓ₀ := hℓ_eq users (fun a => by fin_cases a <;> simp [users] <;> linarith)
    have hℓ₁ := hℓ_eq (Function.update users 0 f') (fun a => by
      fin_cases a <;> simp [users] <;> linarith)
    have hrj_ge : 2 ≤ proverRank provers j := by
      by_contra hlt; push Not at hlt
      rcases (hrank_lt2 j).1 hlt with h | h
      · exact hk₁j h.symm
      · exact hk₂j h.symm
    have hp0 : outcomeProverUtility (prooPhiOutcome users provers) j p = 0 :=
      prooPhi_proverUtility_of_not_lt (by omega)
    have hp1 :
        outcomeProverUtility (prooPhiOutcome (Function.update users 0 f') provers) j p = 0 :=
      prooPhi_proverUtility_of_not_lt (by omega)
    refine ⟨2, 0, users, provers, fun a => by fin_cases a <;> simp [users] <;> linarith,
      fun k hk => by
        dsimp only [provers]; rw [ite_eq_right hk]; split_ifs <;>
        exact ⟨le_rfl, by have : p ≤ max p (max f f') := le_max_left _ _; linarith⟩,
      by simp [users], by simp [provers], ?_⟩
    dsimp only
    rw [hupd_p, hp0, hp1, zero_add, zero_add]
    rcases lt_or_gt_of_ne hf_ne with hlt | hgt
    · have hr0_hon : userRank users 0 = 0 := by
        rw [userRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _; fin_cases a <;> simp [MultiUnit.Beats, users]; linarith
      have hr1_hon : userRank users 1 = 1 := by
        have hlt1 : userRank users 0 < userRank users 1 := by
          rw [userRank_eq_rank, userRank_eq_rank]
          exact MultiUnit.beats_iff_rank_lt.1 (Or.inl (by simp [users]; linarith))
        have := userRank_lt users 1; omega
      have hr0_dev : userRank (Function.update users 0 f') 0 = 1 := by
        have hlt1 : userRank (Function.update users 0 f') 1 <
            userRank (Function.update users 0 f') 0 := by
          rw [userRank_eq_rank, userRank_eq_rank]
          exact MultiUnit.beats_iff_rank_lt.1 (Or.inl (by simp [users]; linarith))
        have := userRank_lt (Function.update users 0 f') 0; omega
      have hu0 : outcomeUserUtility (prooPhiOutcome users provers) 0 f = f - t := by
        rw [prooPhi_userUtility_of_selected (by rw [hr0_hon, hℓ₀, hcum1]; omega),
          hℓ₀, hcum1, feeAtRank_eq_of_rank hr1_hon]
        simp [users]
      have hu1 :
          outcomeUserUtility (prooPhiOutcome (Function.update users 0 f') provers) 0 f = 0 :=
        prooPhi_userUtility_of_not_selected (by rw [hr0_dev, hℓ₁, hcum1]; omega)
      linarith
    · have hr0_hon : userRank users 0 = 1 := by
        have hlt1 : userRank users 1 < userRank users 0 := by
          rw [userRank_eq_rank, userRank_eq_rank]
          exact MultiUnit.beats_iff_rank_lt.1 (Or.inl (by simp [users]; linarith))
        have := userRank_lt users 0; omega
      have hr0_dev : userRank (Function.update users 0 f') 0 = 0 := by
        rw [userRank_eq_rank, MultiUnit.rank_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro a _; fin_cases a <;> simp [MultiUnit.Beats, users]; linarith
      have hr1_dev : userRank (Function.update users 0 f') 1 = 1 := by
        have hlt1 : userRank (Function.update users 0 f') 0 <
            userRank (Function.update users 0 f') 1 := by
          rw [userRank_eq_rank, userRank_eq_rank]
          exact MultiUnit.beats_iff_rank_lt.1 (Or.inl (by simp [users]; linarith))
        have := userRank_lt (Function.update users 0 f') 1; omega
      have hu0 : outcomeUserUtility (prooPhiOutcome users provers) 0 f = 0 :=
        prooPhi_userUtility_of_not_selected (by rw [hr0_hon, hℓ₀, hcum1]; omega)
      have hu1 :
          outcomeUserUtility (prooPhiOutcome (Function.update users 0 f') provers) 0 f = f - t := by
        rw [prooPhi_userUtility_of_selected (by rw [hr0_dev, hℓ₁, hcum1]; omega),
          hℓ₁, hcum1, feeAtRank_eq_of_rank hr1_dev]
        simp [users]
      linarith
  · -- Subcase 4b: `p ≤ t` — put `k₁` at `(1, p)`, all others at `M > v`, so `j` always gets 0
    push Not at htp
    set v := max f f' + 2
    set M := v + 10
    let provers : Fin N → ProverBid := fun k =>
      if k = j then ⟨s, p⟩ else if k = k₁ then ⟨1, p⟩ else ⟨1, M⟩
    have hupd_p : Function.update provers j ⟨s, p⟩ = provers := by
      ext k <;> by_cases hk : k = j <;> simp [provers, hk]
    have hfv : f < v := by have : f ≤ max f f' := le_max_left _ _; linarith
    have hf'v : f' < v := by have : f' ≤ max f f' := le_max_right _ _; linarith
    have htv : t < v := by linarith
    have hpv : p < v := by linarith
    have hrank_lt2 : ∀ k : Fin N, proverRank provers k < 2 ↔ k = j ∨ k = k₁ := by
      intro k
      have hp_lt : ∀ x : Fin N, x ≠ j → x ≠ k₁ → p < (provers x).cost := fun x h1 h2 => by
        simp [provers, h1, h2]; linarith
      constructor
      · intro hlt; by_contra hnot; push Not at hnot
        have hsub : ({j, k₁} : Finset (Fin N)) ⊆
            Finset.univ.filter fun x => MultiUnit.Beats (fun y => -(provers y).cost) x k := by
          intro x hx
          refine Finset.mem_filter.2 ⟨Finset.mem_univ x, Or.inl ?_⟩
          have hxp : (provers x).cost = p := by
            rcases Finset.mem_insert.1 hx with rfl | hx2
            · simp [provers]
            · rw [Finset.mem_singleton.1 hx2]; simp [provers, hk₁j]
          have := hp_lt k hnot.1 hnot.2; linarith
        have hc := Finset.card_le_card hsub
        rw [Finset.card_pair hk₁j.symm, ← MultiUnit.rank_def, ← proverRank_eq_rank] at hc
        omega
      · intro hjk
        have hsub : (Finset.univ.filter fun x =>
            MultiUnit.Beats (fun y => -(provers y).cost) x k) ⊆ {j, k₁} := by
          intro x hx
          have hle : (provers x).cost ≤ (provers k).cost := by
            have := MultiUnit.le_of_beats (Finset.mem_filter.1 hx).2; linarith
          have hkp : (provers k).cost = p := by
            rcases hjk with rfl | rfl
            · simp [provers]
            · simp [provers, hk₁j]
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          have := hp_lt x hnot.1 hnot.2; linarith
        have hnot_self : k ∉ Finset.univ.filter fun x =>
            MultiUnit.Beats (fun y => -(provers y).cost) x k := fun hm =>
          MultiUnit.beats_irrefl _ k (Finset.mem_filter.1 hm).2
        have hssub : (Finset.univ.filter fun x =>
            MultiUnit.Beats (fun y => -(provers y).cost) x k) ⊂ {j, k₁} :=
          (Finset.ssubset_iff_of_subset hsub).2
            ⟨k, by rcases hjk with rfl | rfl <;> simp, hnot_self⟩
        have hc := Finset.card_lt_card hssub
        rw [Finset.card_pair hk₁j.symm, ← MultiUnit.rank_def, ← proverRank_eq_rank] at hc
        exact hc
    have hcost1 : costAtRank provers 1 = p := by
      obtain ⟨x, hx⟩ := exists_proverRank_eq provers (by omega : 1 < N)
      rw [costAtRank_eq_of_rank hx]
      rcases (hrank_lt2 x).1 (by omega) with rfl | rfl <;> simp [provers, hk₁j]
    set c : ℕ := cumCap provers 1
    have hc_pos : 1 ≤ c := by
      obtain ⟨x, hx⟩ := exists_proverRank_eq provers (by omega : 0 < N)
      have hceq : c = (provers x).capacity := by
        dsimp only [c]
        rw [show (1 : ℕ) = 0 + 1 from rfl, cumCap_succ_of_rank hx, cumCap_zero, zero_add]
      rw [hceq]
      rcases (hrank_lt2 x).1 (by omega) with rfl | rfl
      · simpa [provers] using hs
      · simp [provers, hk₁j]
    let n : ℕ := c + 1
    let i : Fin n := ⟨c, Nat.lt_succ_self c⟩
    let i_t : Fin n := ⟨c - 1, by omega⟩
    let users : Fin n → ℝ := fun a =>
      if a = i then f else if a = i_t then t else v
    have hℓ_le1 : ∀ u : Fin n → ℝ, (∀ a, u a ≤ v) → allocProverCount u provers ≤ 1 := by
      intro u hu
      refine allocProverCount_le_of_not_feasible fun r hr hfr => ?_
      obtain ⟨x, hx⟩ := exists_proverRank_eq provers hfr.1
      have hnot : ¬ (x = j ∨ x = k₁) := fun h => by
        have := (hrank_lt2 x).2 h; omega
      push Not at hnot
      have hcost_M : costAtRank provers r = M := by
        rw [costAtRank_eq_of_rank hx]; simp [provers, hnot.1, hnot.2]
      obtain ⟨a, ha⟩ := exists_userRank_eq u hfr.2.1
      have hfee_le : feeAtRank u (cumCap provers r) ≤ v := by
        rw [feeAtRank_eq_of_rank ha]; exact hu a
      have := hfr.2.2; linarith
    have hp_zero : ∀ u : Fin n → ℝ, (∀ a, u a ≤ v) →
        outcomeProverUtility (prooPhiOutcome u provers) j p = 0 := by
      intro u hu
      have hle := hℓ_le1 u hu
      by_cases hall : proverRank provers j < allocProverCount u provers
      · have h1 : allocProverCount u provers = 1 := by omega
        rw [prooPhi_proverUtility_of_lt hall, h1, hcost1]; ring
      · rw [prooPhi_proverUtility_of_not_lt hall]
    have husers_le : ∀ a : Fin n, users a ≤ v := fun a => by
      dsimp only [users]; split_ifs <;> linarith
    have husers'_le : ∀ a : Fin n, Function.update users i f' a ≤ v := fun a => by
      by_cases ha : a = i
      · subst ha; simp only [Function.update_self]; linarith
      · rw [Function.update_of_ne ha]; exact husers_le a
    have hpair_ranks : ∀ w : ℝ, w < v → w ≠ t →
        let u := Function.update users i w
        (t < w → userRank u i = c - 1 ∧ userRank u i_t = c) ∧
        (w < t → userRank u i_t = c - 1 ∧ userRank u i = c) := by
      intro w hwv hwt u
      have hui : u i = w := by simp [u]
      have hne_it : i_t ≠ i := fun h => by
        have := congrArg Fin.val h; simp [i_t, i] at this; omega
      have huit : u i_t = t := by simp [u, users, hne_it]
      have hu_other : ∀ a : Fin n, a ≠ i → a ≠ i_t → u a = v := fun a h1 h2 => by
        simp [u, users, h1, h2]
      have hS_other : (Finset.univ.filter fun a : Fin n => a ≠ i ∧ a ≠ i_t).card = c - 1 := by
        have heq : (Finset.univ.filter fun a : Fin n => a ≠ i ∧ a ≠ i_t) =
            (Finset.univ.erase i).erase i_t := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            and_comm]
        rw [heq]
        have hit_mem : i_t ∈ (Finset.univ.erase i : Finset (Fin n)) :=
          Finset.mem_erase.2 ⟨hne_it, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hit_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_fin]
        omega
      constructor
      · intro htw
        have hri : userRank u i = c - 1 := by
          rw [userRank_eq_rank, MultiUnit.rank_def, ← hS_other]
          refine Finset.card_bij (fun a _ => a) (fun a ha => ?_) (fun _ _ _ _ h => h)
            (fun a ha => ⟨a, ?_, rfl⟩)
          · refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
            rcases (Finset.mem_filter.1 ha).2 with h | ⟨heq, hlt⟩
            · refine ⟨fun h1 => by subst h1; linarith, fun h2 => by subst h2; linarith⟩
            · refine ⟨fun h1 => by subst h1; exact lt_irrefl _ hlt,
                fun h2 => by subst h2; linarith⟩
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
            exact Finset.mem_filter.2
              ⟨Finset.mem_univ a, Or.inl (by rw [hui, hu_other a h1 h2]; exact hwv)⟩
        have hrit : userRank u i_t = c := by
          have hlt1 : userRank u i < userRank u i_t := by
            rw [userRank_eq_rank, userRank_eq_rank]
            exact MultiUnit.beats_iff_rank_lt.1 (Or.inl (by rw [hui, huit]; exact htw))
          have := userRank_lt u i_t; omega
        exact ⟨hri, hrit⟩
      · intro hwt'
        have hrit : userRank u i_t = c - 1 := by
          rw [userRank_eq_rank, MultiUnit.rank_def, ← hS_other]
          refine Finset.card_bij (fun a _ => a) (fun a ha => ?_) (fun _ _ _ _ h => h)
            (fun a ha => ⟨a, ?_, rfl⟩)
          · refine Finset.mem_filter.2 ⟨Finset.mem_univ a, ?_⟩
            rcases (Finset.mem_filter.1 ha).2 with h | ⟨heq, hlt⟩
            · refine ⟨fun h1 => by subst h1; linarith, fun h2 => by subst h2; linarith⟩
            · refine ⟨fun h1 => by subst h1; linarith,
                fun h2 => by subst h2; exact lt_irrefl _ hlt⟩
          · obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 ha).2
            exact Finset.mem_filter.2
              ⟨Finset.mem_univ a, Or.inl (by rw [huit, hu_other a h1 h2]; exact htv)⟩
        have hri : userRank u i = c := by
          have hlt1 : userRank u i_t < userRank u i := by
            rw [userRank_eq_rank, userRank_eq_rank]
            exact MultiUnit.beats_iff_rank_lt.1 (Or.inl (by rw [hui, huit]; exact hwt'))
          have := userRank_lt u i; omega
        exact ⟨hrit, hri⟩
    have husers_self : Function.update users i f = users := by
      ext a; by_cases ha : a = i <;> simp [users, ha]
    refine ⟨n, i, users, provers, fun a => by dsimp only [users]; split_ifs <;> linarith,
      fun k hk => by
        dsimp only [provers]; rw [ite_eq_right hk]
        split_ifs <;> exact ⟨le_rfl, by linarith⟩,
      by simp [users], by simp [provers], ?_⟩
    dsimp only
    rw [hupd_p, hp_zero users husers_le, hp_zero (Function.update users i f') husers'_le,
      zero_add, zero_add]
    have hne_it : i_t ≠ i := fun h => by
      have := congrArg Fin.val h; simp [i_t, i] at this; omega
    rcases lt_or_gt_of_ne hf_ne with hlt | hgt
    · have h0 := (hpair_ranks f hfv (by linarith)).1 (by linarith)
      rw [husers_self] at h0
      have h1 := (hpair_ranks f' hf'v (by linarith)).2 (by linarith)
      have hℓ₀ : allocProverCount users provers = 1 := by
        refine le_antisymm (hℓ_le1 users husers_le)
          (le_allocProverCount_of_feasible ⟨by omega, by omega, ?_⟩)
        rw [hcost1, feeAtRank_eq_of_rank h0.2]
        simpa [users, hne_it] using htp
      have hu0 : outcomeUserUtility (prooPhiOutcome users provers) i f = f - t := by
        rw [prooPhi_userUtility_of_selected (by rw [h0.1, hℓ₀]; change c - 1 < c; omega),
          hℓ₀, feeAtRank_eq_of_rank h0.2]
        simp [users, hne_it]
      have hu1 :
          outcomeUserUtility (prooPhiOutcome (Function.update users i f') provers) i f = 0 := by
        refine prooPhi_userUtility_of_not_selected ?_
        have hle := cumCap_mono provers (hℓ_le1 (Function.update users i f') husers'_le)
        rw [h1.2]; omega
      linarith
    · have h0 := (hpair_ranks f hfv (by linarith)).2 (by linarith)
      rw [husers_self] at h0
      have h1 := (hpair_ranks f' hf'v (by linarith)).1 (by linarith)
      have hℓ₁ : allocProverCount (Function.update users i f') provers = 1 := by
        refine le_antisymm (hℓ_le1 (Function.update users i f') husers'_le)
          (le_allocProverCount_of_feasible ⟨by omega, by omega, ?_⟩)
        rw [hcost1, feeAtRank_eq_of_rank h1.2]
        simpa [users, hne_it] using htp
      have hu0 : outcomeUserUtility (prooPhiOutcome users provers) i f = 0 := by
        refine prooPhi_userUtility_of_not_selected ?_
        have hle := cumCap_mono provers (hℓ_le1 users husers_le)
        rw [h0.2]; omega
      have hu1 :
          outcomeUserUtility (prooPhiOutcome (Function.update users i f') provers) i f = f - t := by
        rw [prooPhi_userUtility_of_selected (by rw [h1.1, hℓ₁]; change c - 1 < c; omega),
          hℓ₁, feeAtRank_eq_of_rank h1.2]
        simp [users, hne_it]
      linarith

/-! ### Proposition 7: Prover–User Collusion (`prop:collusion-prover-user`) -/

/-- **Proposition 7 (`prop:collusion-prover-user`, `main.tex:683-686`)**:
For any `N ≥ 3` provers, any prover `j` (`1 ≤ s`, `0 ≤ p`) and user `i` (`0 ≤ f`) who jointly
deviate from their honest bids (`(s', p', f') ≠ (s, p, f)` with `0 ≤ p'`, `0 ≤ f'`), there exist
nonnegative honest bids for all other provers (with positive capacities) and users under which the
coalition receives strictly lower joint utility than if they had bid honestly. -/
theorem collusion_prover_user_can_lose {N : ℕ} (hN : 3 ≤ N) (j : Fin N)
    {s s' : ℕ} (hs : 1 ≤ s) {p p' : ℝ} (hp : 0 ≤ p) (hp' : 0 ≤ p')
    {f f' : ℝ} (hf : 0 ≤ f) (hf' : 0 ≤ f')
    (hdev : s' ≠ s ∨ p' ≠ p ∨ f' ≠ f) :
    ∃ (n : ℕ) (i : Fin n) (users : Fin n → ℝ) (provers : Fin N → ProverBid),
      (∀ a, 0 ≤ users a) ∧
      (∀ k, k ≠ j → 1 ≤ (provers k).capacity ∧ 0 ≤ (provers k).cost) ∧
      users i = f ∧
      provers j = ⟨s, p⟩ ∧
      let out₀ := prooPhiOutcome users provers
      let out₁ :=
        prooPhiOutcome (Function.update users i f') (Function.update provers j ⟨s', p'⟩)
      outcomeProverUtility out₁ j p + outcomeUserUtility out₁ i f <
        outcomeProverUtility out₀ j p + outcomeUserUtility out₀ i f := by
  by_cases hs_lt : s' < s
  · exact collusion_prover_user_case_cap_lt hN j hs hs_lt hp hf
  push Not at hs_lt
  by_cases hp_ne : p' ≠ p
  · rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
    · exact collusion_prover_user_case_cost_lt hN j hs hs_lt hp' hp_lt hf
    · exact collusion_prover_user_case_cost_gt hN j hs hs_lt hp hp_gt hf
  push Not at hp_ne
  rcases hp_ne with rfl
  by_cases hs_gt : s < s'
  · exact collusion_prover_user_case_cap_gt hN j hs hs_gt hp hf
  have hs_eq : s' = s := by omega
  rcases hs_eq with rfl
  have hf_ne : f' ≠ f := by
    rcases hdev with h | h | h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact h
  exact collusion_prover_user_case_fee_ne hN j hs hp hf hf' hf_ne

end Papers.arxiv_2404_06495
