module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Anton Yezhov, Kateryna
   Kuznetsova, Oleksandr Domin, "Probabilistic Analysis and Empirical Validation of Patricia
   Tries in Ethereum State Management", arXiv:2408.14217, https://arxiv.org/abs/2408.14217.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Collision
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2408_14217.Defs

import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Model for Random Ethereum Addresses (Section 4)

This module formalizes Section 4 of Kuznetsov, Yezhov, Kuznetsova, and Domin,
*Probabilistic Analysis and Empirical Validation of Patricia Tries in Ethereum State Management*
(`arXiv:2408.14217`), proving all address-space, nibble-uniformity, sequence-probability,
shared-prefix, and birthday-collision results under standard Lean axioms.

## Main results

- `card_ethAddress`, `ethAddress_card_approx`: the Ethereum address space has cardinality
  `16 ^ 40 = 2 ^ 160 ∈ (1.46 × 10^48, 1.47 × 10^48)` (Section 4.1.1).
- `addrPMF_eq_iid`, `prob_nibble_eq`, `prob_eth_nibble_eq`: uniform addresses have i.i.d. uniform
  nibbles with `P(char = x) = 1 / 16` (Section 4.2.2).
- `prob_specific_sequence`, `prob_contiguous_sequence`, `prob_eth_sequence_a7b`: any fixed
  length-`k` nibble sequence occurs with probability `(1 / 16) ^ k`, and `"a7b"` has probability
  `1 / 4096` (Section 4.2.3).
- `collisionProbability_prefix`, `prob_sharedPrefix`, `prob_eth_sharedPrefix`: two independent
  uniform addresses share a `k`-nibble prefix with probability `(1 / 16) ^ k` (Section 4.2.4).
- `prob_hasCollision_eq`, `prob_hasCollision_lower_exp`, `prob_hasCollision_le_sq`,
  `eth_collision_exact`, `eth_collision_lower_exp`, `eth_collision_upper`,
  `eth_collision_negligible_billion`: exact birthday collision probability and rigorous exponential
  lower / union upper bounds (Section 4.1.4).
-/

public section

namespace Papers.arxiv_2408_14217

/-! ### Address Space Cardinality (Sections 3.2.1, 4.1.1, 4.2.1) -/

/-- The Ethereum address space consists of `16 ^ 40` 40-nibble strings (Section 4.1.1). -/
theorem card_ethAddress_hex : Fintype.card EthAddress = 16 ^ 40 :=
  card_hexKey 40

/-- The Ethereum address space has size `2 ^ 160` (Section 4.1.1). -/
theorem card_ethAddress : Fintype.card EthAddress = 2 ^ 160 := by
  rw [card_ethAddress_hex]
  norm_num

/-- Quantitative verification of `2 ^ 160 ≈ 1.46 × 10 ^ 48` (Section 4.1.1). -/
theorem ethAddress_card_approx :
    (1.46 : ℝ) * 10 ^ 48 < (Fintype.card EthAddress : ℝ) ∧
      (Fintype.card EthAddress : ℝ) < (1.47 : ℝ) * 10 ^ 48 := by
  rw [card_ethAddress]
  norm_num

/-! ### Uniform Distribution of Nibbles and Sequences (Sections 4.2.2–4.2.3) -/

/-- A uniform `L`-nibble key is identically distributed to `L` i.i.d. uniform hexadecimal nibbles
(Section 4.2.2, reusing `Cslib.Probability.PMF.iid_uniformOfFintype`). -/
theorem addrPMF_eq_iid (L : ℕ) :
    addrPMF L = Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype Nibble) L :=
  (Cslib.Probability.PMF.iid_uniformOfFintype L).symm

/-- Pulling back a uniform `L`-nibble key along any `k` distinct positions yields a uniform
`k`-nibble key (reusing `Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding`). -/
theorem addrPMF_map_embedding {L k : ℕ} (pos : Fin k ↪ Fin L) :
    (addrPMF L).map (fun a j ↦ a (pos j)) = addrPMF k :=
  Cslib.Probability.PMF.uniformOfFintype_pi_map_comp_embedding pos

/-- Every coordinate of a uniform `L`-nibble key is uniformly distributed on `Nibble`. -/
theorem addrPMF_map_coord (L : ℕ) (i : Fin L) :
    (addrPMF L).map (fun a ↦ a i) = Cslib.Probability.PMF.uniformOfFintype Nibble := by
  rw [addrPMF_eq_iid, ← Cslib.Probability.PMF.piFin_const]
  exact Cslib.Probability.PMF.piFin_map_eval _ i

/-- For any position `i` and nibble `x`, `P(char = x) = 1 / 16` (Section 4.2.2). -/
theorem prob_nibble_eq (L : ℕ) (i : Fin L) (x : Nibble) :
    (((addrPMF L).map (fun a ↦ a i)) x).toReal = (1 : ℝ) / 16 := by
  rw [addrPMF_map_coord]
  simp [Cslib.Probability.PMF.uniformOfFintype]

/-- Specialization of `prob_nibble_eq` to 40-nibble Ethereum addresses (Section 4.2.2). -/
theorem prob_eth_nibble_eq (i : Fin 40) (x : Nibble) :
    ((ethAddrPMF.map (fun a ↦ a i)) x).toReal = (1 : ℝ) / 16 :=
  prob_nibble_eq 40 i x

/-- Probability of observing a specific sequence `seq` at `k` distinct positions `pos` in a uniform
`L`-nibble key equals `(1 / 16) ^ k` (Section 4.2.3). -/
theorem prob_specific_sequence {L k : ℕ} (pos : Fin k ↪ Fin L) (seq : Fin k → Nibble) :
    ((addrPMF L).toOuterMeasure {a | ∀ j : Fin k, a (pos j) = seq j}).toReal =
      ((1 : ℝ) / 16) ^ k := by
  have hset : {a : HexKey L | ∀ j : Fin k, a (pos j) = seq j} =
      (fun a : HexKey L ↦ fun j : Fin k ↦ a (pos j)) ⁻¹' {seq} := by
    ext a
    simp [funext_iff]
  rw [hset, ← PMF.toOuterMeasure_map_apply, addrPMF_map_embedding pos, addrPMF_eq_uniform]
  simp [Cslib.Probability.PMF.uniformOfFintype]

/-- Probability of observing a specific contiguous length-`k` nibble substring at offset `offset`
(`offset + k ≤ L`) equals `(1 / 16) ^ k` (Section 4.2.3). -/
theorem prob_contiguous_sequence {L offset k : ℕ} (h : offset + k ≤ L) (seq : Fin k → Nibble) :
    ((addrPMF L).toOuterMeasure
        {a | ∀ j : Fin k, a ⟨offset + j.val, by omega⟩ = seq j}).toReal =
      ((1 : ℝ) / 16) ^ k := by
  let pos : Fin k ↪ Fin L :=
    ⟨fun j ↦ ⟨offset + j.val, by omega⟩, fun j₁ j₂ hj ↦ by
      ext
      have hval := congrArg Fin.val hj
      dsimp at hval
      omega⟩
  exact prob_specific_sequence pos seq

/-- Example from Section 4.2.3: the sequence `"a7b"` (nibbles `10, 7, 11`) occurs
at any fixed position `offset` (`offset + 3 ≤ 40`) in an Ethereum address with probability
`1 / 4096`. -/
theorem prob_eth_sequence_a7b {offset : ℕ} (h : offset + 3 ≤ 40) :
    (ethAddrPMF.toOuterMeasure
        {a | a ⟨offset, by omega⟩ = (10 : Nibble) ∧
             a ⟨offset + 1, by omega⟩ = (7 : Nibble) ∧
             a ⟨offset + 2, by omega⟩ = (11 : Nibble)}).toReal =
      (1 : ℝ) / 4096 := by
  let seq : Fin 3 → Nibble := ![10, 7, 11]
  have hset :
      {a : EthAddress |
        a ⟨offset, by omega⟩ = (10 : Nibble) ∧
        a ⟨offset + 1, by omega⟩ = (7 : Nibble) ∧
        a ⟨offset + 2, by omega⟩ = (11 : Nibble)} =
      {a : EthAddress | ∀ j : Fin 3, a ⟨offset + j.val, by omega⟩ = seq j} := by
    ext a
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h0, h1, h2⟩ j
      fin_cases j
      · exact h0
      · exact h1
      · exact h2
    · intro hall
      exact ⟨hall 0, hall 1, hall 2⟩
  rw [hset, ethAddrPMF_eq_addrPMF, prob_contiguous_sequence h seq]
  norm_num

/-! ### Shared Prefix Probabilities (Section 4.2.4) -/

/-- Projection of an `L`-nibble key onto its first `k` nibbles (`k ≤ L`). -/
@[expose] def prefixOf {L : ℕ} (k : ℕ) (hk : k ≤ L) (a : HexKey L) : HexKey k :=
  fun i ↦ a ⟨i.val, lt_of_lt_of_le i.isLt hk⟩

/-- The `k`-nibble prefix of a uniform `L`-nibble key is uniformly distributed on `HexKey k`. -/
theorem addrPMF_map_prefix {L k : ℕ} (hk : k ≤ L) :
    (addrPMF L).map (prefixOf k hk) = addrPMF k := by
  let pos : Fin k ↪ Fin L :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩, fun i₁ i₂ hi ↦ by
      ext
      simpa using congrArg Fin.val hi⟩
  exact addrPMF_map_embedding pos

/-- The `CslibFrontier` collision probability of the `k`-nibble prefix of a uniform `L`-nibble key
equals `(1 / 16) ^ k` (Section 4.2.4). -/
theorem collisionProbability_prefix {L k : ℕ} (hk : k ≤ L) :
    Cslib.Probability.PMF.collisionProbability ((addrPMF L).map (prefixOf k hk)) =
      ((1 : ℝ) / 16) ^ k := by
  rw [addrPMF_map_prefix hk, addrPMF_eq_uniform, Cslib.Probability.PMF.collisionProbability_uniform,
    card_hexKey]
  simp [one_div, inv_pow]

/-- Two independent uniform `L`-nibble keys share a prefix of length `k` (`k ≤ L`) with probability
`(1 / 16) ^ k` (Section 4.2.4). -/
theorem prob_sharedPrefix {L k : ℕ} (hk : k ≤ L) :
    ((trieKeysPMF 2 L).toOuterMeasure {p | sharesPrefix k (p 0) (p 1)}).toReal =
      ((1 : ℝ) / 16) ^ k := by
  classical
  rw [trieKeysPMF_eq_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hfilter :
      (Finset.univ.filter (fun p : Fin 2 → HexKey L ↦ sharesPrefix k (p 0) (p 1))).card =
        16 ^ L * 16 ^ (L - k) := by
    let e : (Fin 2 → HexKey L) ≃ HexKey L × HexKey L :=
      ⟨fun p ↦ (p 0, p 1), fun q i ↦ if i = 0 then q.1 else q.2,
       fun p ↦ by
         funext i
         fin_cases i <;> rfl,
       fun q ↦ by simp⟩
    have hcard_eq :
        (Finset.univ.filter (fun p : Fin 2 → HexKey L ↦ sharesPrefix k (p 0) (p 1))).card =
          (Finset.univ.filter (fun q : HexKey L × HexKey L ↦ sharesPrefix k q.1 q.2)).card := by
      refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
      · intro p hp
        simpa [e] using hp
      · intro p₁ _ p₂ _ h
        exact e.injective h
      · intro q hq
        refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
        simpa [e] using hq
    rw [hcard_eq]
    have hfiber : ∀ a : HexKey L,
        (Finset.univ.filter (fun b : HexKey L ↦ sharesPrefix k a b)).card = 16 ^ (L - k) := by
      intro a
      let S := {i : Fin L // k ≤ i.val}
      let f : {b : HexKey L // sharesPrefix k a b} ≃ (S → Nibble) :=
        ⟨fun b i ↦ b.1 i.1,
         fun g ↦ ⟨fun i ↦ if hi : i.val < k then a i else g ⟨i, Nat.le_of_not_lt hi⟩, by
           intro i hi
           simp [hi]⟩,
         fun b ↦ by
           ext i
           by_cases hi : i.val < k
           · simp [hi, b.2 i hi]
           · simp [hi],
         fun g ↦ by
           funext i
           have hni : ¬ i.1.val < k := Nat.not_lt_of_ge i.2
           simp [hni]⟩
      have hcardS : Fintype.card S = L - k := by
        have hS : Fintype.card S = (Finset.univ.filter (fun i : Fin L ↦ k ≤ i.val)).card :=
          Fintype.card_subtype _
        rw [hS]
        let g : Fin (L - k) ↪ Fin L :=
          ⟨fun j ↦ ⟨k + j.val, by omega⟩, fun j₁ j₂ hj ↦ by
            ext
            have := congrArg Fin.val hj
            dsimp at this
            omega⟩
        have himg : Finset.univ.filter (fun i : Fin L ↦ k ≤ i.val) = Finset.univ.map g := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hik
            refine ⟨⟨i.val - k, by omega⟩, ?_⟩
            ext
            change k + (i.val - k) = i.val
            omega
          · rintro ⟨j, rfl⟩
            change k ≤ k + j.val
            omega
        rw [himg, Finset.card_map, Finset.card_fin]
      rw [← Fintype.card_subtype, Fintype.card_congr f, Fintype.card_fun, card_nibble, hcardS]
    let toProd : ((_ : HexKey L) × HexKey L) ↪ HexKey L × HexKey L :=
      ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
        cases x; cases y; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    have hprod :
        Finset.univ.filter (fun q : HexKey L × HexKey L ↦ sharesPrefix k q.1 q.2) =
          (Finset.univ.sigma (fun a : HexKey L ↦
            Finset.univ.filter (fun b : HexKey L ↦ sharesPrefix k a b))).map toProd := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Sigma.exists]
      constructor
      · intro h
        exact ⟨a, b, h, rfl⟩
      · rintro ⟨a', b', h', heq⟩
        have hpair : (a', b') = (a, b) := heq
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact h'
    rw [hprod, Finset.card_map, Finset.card_sigma]
    simp [hfiber]
  have hden : Fintype.card (Fin 2 → HexKey L) = 16 ^ L * 16 ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, card_hexKey, sq]
  simp only [Set.mem_ofPred_eq]
  rw [hfilter, hden]
  have hpow : (16 : ℝ) ^ L = (16 : ℝ) ^ k * (16 : ℝ) ^ (L - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  push_cast
  rw [hpow, one_div, inv_pow]
  field_simp

/-- Specialization of `prob_sharedPrefix` to 40-nibble Ethereum addresses (Section 4.2.4). -/
theorem prob_eth_sharedPrefix {k : ℕ} (hk : k ≤ 40) :
    ((ethTrieKeysPMF 2).toOuterMeasure {p | sharesPrefix k (p 0) (p 1)}).toReal =
      ((1 : ℝ) / 16) ^ k :=
  prob_sharedPrefix hk

/-! ### Birthday Collision Probability and Bounds (Section 4.1.4) -/

private theorem prod_one_sub_ge_one_sub_sum {n : ℕ} (a : ℕ → ℝ)
    (ha0 : ∀ i < n, 0 ≤ a i) (ha1 : ∀ i < n, a i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, a i ≤ ∏ i ∈ Finset.range n, (1 - a i) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have ihm := ih (fun i hi ↦ ha0 i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ ha1 i (Nat.lt_succ_of_lt hi))
    have ham0 : 0 ≤ a m := ha0 m (Nat.lt_succ_self m)
    have ham1 : a m ≤ 1 := ha1 m (Nat.lt_succ_self m)
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range m, a i :=
      Finset.sum_nonneg fun i hi ↦ ha0 i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hmul : (1 - ∑ i ∈ Finset.range m, a i) * (1 - a m) ≤
        (∏ i ∈ Finset.range m, (1 - a i)) * (1 - a m) :=
      mul_le_mul_of_nonneg_right ihm (by linarith)
    nlinarith

private theorem sum_range_nat_real (N : ℕ) :
    ∑ i ∈ Finset.range N, (i : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact non-collision probability for `N` i.i.d. uniform draws from a finite nonempty type `α`. -/
theorem prob_noCollision_eq (α : Type*) [Fintype α] [Nonempty α] (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) N).toOuterMeasure
        {f | Function.Injective f}).toReal =
      ∏ i ∈ Finset.range N, (1 - (i : ℝ) / Fintype.card α) := by
  classical
  rw [Cslib.Probability.PMF.iid_uniformOfFintype,
    Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_inj :
      (Finset.univ.filter (fun f : Fin N → α ↦ Function.Injective f)).card =
        (Fintype.card α).descFactorial N := by
    rw [← Fintype.card_subtype]
    have heq : Fintype.card {f : Fin N → α // Function.Injective f} =
        Fintype.card (Fin N ↪ α) := by
      refine Fintype.card_congr
        ⟨fun f ↦ ⟨f.1, f.2⟩, fun e ↦ ⟨e.1, e.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [heq, Fintype.card_embedding_eq, Fintype.card_fin]
  have hMpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hMne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hMpos
  simp only [Set.mem_ofPred_eq]
  rw [hcard_inj, Fintype.card_fun, Fintype.card_fin]
  by_cases hNM : N ≤ Fintype.card α
  · have hdesc : ((Fintype.card α).descFactorial N : ℝ) =
        ∏ i ∈ Finset.range N, ((Fintype.card α : ℝ) - i) := by
      rw [Nat.descFactorial_eq_prod_range]
      rw [Nat.cast_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hiM : i ≤ Fintype.card α := le_trans (le_of_lt (Finset.mem_range.mp hi)) hNM
      exact Nat.cast_sub hiM
    have hpowM : (Fintype.card α : ℝ) ^ N = ∏ _i ∈ Finset.range N, (Fintype.card α : ℝ) := by
      simp
    rw [hdesc, Nat.cast_pow, hpowM, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    field_simp
  · have hMN : Fintype.card α < N := Nat.lt_of_not_ge hNM
    rw [Nat.descFactorial_of_lt hMN, Nat.cast_zero, zero_div]
    symm
    refine Finset.prod_eq_zero (Finset.mem_range.mpr hMN) ?_
    simp [hMne]

/-- Exact birthday collision probability for `N` i.i.d. uniform draws from a finite nonempty type
`α` (Section 4.1.4). -/
theorem prob_hasCollision_eq (α : Type*) [Fintype α] [Nonempty α] (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) N).toOuterMeasure
        {f | hasCollision f}).toReal =
      1 - ∏ i ∈ Finset.range N, (1 - (i : ℝ) / Fintype.card α) := by
  have hcompl :
      ({f : Fin N → α | hasCollision f} : Set (Fin N → α)) =
        ({f : Fin N → α | Function.Injective f} : Set (Fin N → α))ᶜ := rfl
  rw [hcompl]
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    (Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) N)
    {f | Function.Injective f}
  have hno := prob_noCollision_eq α N
  linarith

private theorem prod_range_le_prod_range {n : ℕ} (f g : ℕ → ℝ)
    (hf : ∀ i < n, 0 ≤ f i) (hfg : ∀ i < n, f i ≤ g i) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.range m, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))
    have hgm_nonneg : 0 ≤ g m := le_trans (hf m (Nat.lt_succ_self m)) (hfg m (Nat.lt_succ_self m))
    exact mul_le_mul (ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi))) (hfg m (Nat.lt_succ_self m))
      (hf m (Nat.lt_succ_self m)) (le_trans hprod_nonneg
        (ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
          (fun i hi ↦ hfg i (Nat.lt_succ_of_lt hi))))

/-- Rigorous exponential lower bound on the birthday collision probability (Section 4.1.4):
`1 - exp(-N(N - 1) / (2 |α|)) ≤ P(collision)` for all `N ≤ |α|`. -/
theorem prob_hasCollision_lower_exp (α : Type*) [Fintype α] [Nonempty α] {N : ℕ}
    (hN : N ≤ Fintype.card α) :
    1 - Real.exp (-((N : ℝ) * ((N : ℝ) - 1)) / (2 * Fintype.card α)) ≤
      ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) N).toOuterMeasure
        {f | hasCollision f}).toReal := by
  rw [prob_hasCollision_eq]
  have hMpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hprod_le :
      ∏ i ∈ Finset.range N, (1 - (i : ℝ) / Fintype.card α) ≤
        ∏ i ∈ Finset.range N, Real.exp (-((i : ℝ) / Fintype.card α)) := by
    refine prod_range_le_prod_range _ _ ?_ ?_
    · intro i hi
      have hiM : (i : ℝ) ≤ Fintype.card α := by
        exact_mod_cast le_trans (le_of_lt hi) hN
      have hdiv : (i : ℝ) / Fintype.card α ≤ 1 := (div_le_one hMpos).mpr hiM
      linarith
    · intro i _
      have hexp := Real.add_one_le_exp (-((i : ℝ) / Fintype.card α))
      linarith
  have hsum :
      ∏ i ∈ Finset.range N, Real.exp (-((i : ℝ) / Fintype.card α)) =
        Real.exp (-((N : ℝ) * ((N : ℝ) - 1)) / (2 * Fintype.card α)) := by
    rw [← Real.exp_sum]
    congr 1
    simp only [Finset.sum_neg_distrib, ← Finset.sum_div, sum_range_nat_real]
    ring
  linarith

/-- Union upper bound on the birthday collision probability:
`P(collision) ≤ N(N - 1) / (2 |α|)` for all `N : ℕ` (Section 4.1.4). -/
theorem prob_hasCollision_le (α : Type*) [Fintype α] [Nonempty α] (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) N).toOuterMeasure
        {f | hasCollision f}).toReal ≤
      (N : ℝ) * ((N : ℝ) - 1) / (2 * Fintype.card α) := by
  rw [prob_hasCollision_eq]
  have hMpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  by_cases hNM : N ≤ Fintype.card α
  · have hweier :
        1 - ∑ i ∈ Finset.range N, (i : ℝ) / Fintype.card α ≤
          ∏ i ∈ Finset.range N, (1 - (i : ℝ) / Fintype.card α) := by
      refine prod_one_sub_ge_one_sub_sum (fun i ↦ (i : ℝ) / Fintype.card α) ?_ ?_
      · intro i _
        positivity
      · intro i hi
        have hiM : (i : ℝ) ≤ Fintype.card α := by
          exact_mod_cast le_trans (le_of_lt hi) hNM
        exact (div_le_one hMpos).mpr hiM
    have hsum : ∑ i ∈ Finset.range N, (i : ℝ) / Fintype.card α =
        (N : ℝ) * ((N : ℝ) - 1) / (2 * Fintype.card α) := by
      rw [← Finset.sum_div, sum_range_nat_real]
      ring
    linarith
  · have hMN : Fintype.card α < N := Nat.lt_of_not_ge hNM
    have hprod0 : ∏ i ∈ Finset.range N, (1 - (i : ℝ) / Fintype.card α) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_range.mpr hMN) ?_
      have hMne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hMpos
      simp [hMne]
    rw [hprod0, sub_zero]
    have hM1 : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast Fintype.card_pos (α := α)
    have hNge : (Fintype.card α : ℝ) + 1 ≤ N := by exact_mod_cast hMN
    rw [le_div_iff₀ (by positivity)]
    nlinarith

/-- Quadratic upper bound `P(collision) ≤ N ^ 2 / (2 |α|)` for all `N : ℕ` (Section 4.1.4). -/
theorem prob_hasCollision_le_sq (α : Type*) [Fintype α] [Nonempty α] (N : ℕ) :
    ((Cslib.Probability.PMF.iid (Cslib.Probability.PMF.uniformOfFintype α) N).toOuterMeasure
        {f | hasCollision f}).toReal ≤
      (N : ℝ) ^ 2 / (2 * Fintype.card α) := by
  have h1 := prob_hasCollision_le α N
  have hMpos : (0 : ℝ) < 2 * Fintype.card α := by
    have : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have h2 : (N : ℝ) * ((N : ℝ) - 1) / (2 * Fintype.card α) ≤
      (N : ℝ) ^ 2 / (2 * Fintype.card α) := by
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hMpos)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  exact le_trans h1 h2

/-- Exact birthday collision probability for `N` random Ethereum addresses (Section 4.1.4). -/
theorem eth_collision_exact (N : ℕ) :
    ((ethTrieKeysPMF N).toOuterMeasure {f | hasCollision f}).toReal =
      1 - ∏ i ∈ Finset.range N, (1 - (i : ℝ) / (2 : ℝ) ^ 160) := by
  have h := prob_hasCollision_eq EthAddress N
  rw [card_ethAddress, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- Exponential lower bound on Ethereum address collisions (Section 4.1.4). -/
theorem eth_collision_lower_exp {N : ℕ} (hN : N ≤ 2 ^ 160) :
    1 - Real.exp (-((N : ℝ) * ((N : ℝ) - 1)) / (2 * (2 : ℝ) ^ 160)) ≤
      ((ethTrieKeysPMF N).toOuterMeasure {f | hasCollision f}).toReal := by
  have h := prob_hasCollision_lower_exp EthAddress (N := N) (by rw [card_ethAddress]; exact hN)
  rw [card_ethAddress, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- Quadratic upper bound `P(collision) ≤ N ^ 2 / (2 * 2 ^ 160)` for Ethereum addresses
(Section 4.1.4). -/
theorem eth_collision_upper (N : ℕ) :
    ((ethTrieKeysPMF N).toOuterMeasure {f | hasCollision f}).toReal ≤
      (N : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 160) := by
  have h := prob_hasCollision_le_sq EthAddress N
  rw [card_ethAddress, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

/-- Quantitative confirmation of Section 4.1.4: even for `N ≤ 10 ^ 9` random
Ethereum addresses, the collision probability is strictly below `10 ^ (-29)`. -/
theorem eth_collision_negligible_billion {N : ℕ} (hN : N ≤ 10 ^ 9) :
    ((ethTrieKeysPMF N).toOuterMeasure {f | hasCollision f}).toReal < (10 : ℝ)⁻¹ ^ 29 := by
  have h1 := eth_collision_upper N
  have hNreal : (N : ℝ) ≤ (10 : ℝ) ^ 9 := by exact_mod_cast hN
  have hsq : (N : ℝ) ^ 2 ≤ ((10 : ℝ) ^ 9) ^ 2 := by nlinarith
  have h2 : (N : ℝ) ^ 2 / (2 * (2 : ℝ) ^ 160) ≤ ((10 : ℝ) ^ 9) ^ 2 / (2 * (2 : ℝ) ^ 160) :=
    div_le_div_of_nonneg_right hsq (by positivity)
  have h3 : ((10 : ℝ) ^ 9) ^ 2 / (2 * (2 : ℝ) ^ 160) < (10 : ℝ)⁻¹ ^ 29 := by
    norm_num
  linarith

end Papers.arxiv_2408_14217
