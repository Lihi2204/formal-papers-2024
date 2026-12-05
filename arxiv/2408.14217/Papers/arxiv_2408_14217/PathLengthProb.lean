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

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2408_14217.AddressModel
public import Papers.arxiv_2408_14217.PatriciaBuild

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Path Length Probability Distributions, Tail Bounds, and Discrepancy Refutations

This module formalizes Sections 5.2, 5.3, and 6.1 of Kuznetsov, Yezhov, Kuznetsova, and Domin
(`arXiv:2408.14217`), proving unconditionally under standard Lean axioms:

## Main results

- `eventE_antitone`, `event_lcp_eq_sdiff`, `prob_lcp_eq_sub`: exact event decomposition
  `P(A ∩ B) = P(E_{k-1}) - P(E_k)` (Sections 5.2.2–5.2.3).
- `prob_no_prefixMatch_eq`, `prob_prefixMatch_eq`, `prob_lcp_plus_one_eq`,
  `prob_lcp_add_two_eq`, `prob_patricia_pathLength_gt_le`: exact probabilities in the uniform
  i.i.d. key model (`(1 - 16^{-k})^{N-1}`), repairing Section 5.2.4–5.2.5 and linking directly
  to compressed MPT path lengths via `buildKeyTrie`.
- `disproof_sec524_no_match_formula`, `disproof_sec525_mpt_pmf`,
  `disproof_sec61_paperCDF_strictAnti`, `disproof_sec61_paperCDF_tendsto_zero`,
  `disproof_sec61_paperCDF_diff_neg_pmf`, `paperCDF_eq_tsum_tail`: public standard-Lean-axioms
  refutations of the literal formulas in Sections 5.2.4, 5.2.5,
  and 6.1, showing that Section 6.1's `F(k)` is the survival function `P(PL > k)`
  rather than the CDF `P(PL ≤ k)`.
- `repairedPaperCDF_strictMono`, `tendsto_repairedPaperCDF_one`,
  `repairedPaperCDF_sub_eq_paperPMF`, `sum_paperPMF_Icc_one`, `hasSum_paperPMF`,
  `hasSum_exactLcpPlusOnePMF`: repaired monotone CDFs and exact total mass identities.
- `paperCDF_strictMono_N`, `paperCDF_le_mul_geom`, `repairedPaperCDF_le_exp`,
  `exactLcpSurvival_le_mul_geom`, `exactLcpCDF_le_exp`: stochastic dominance in `N` and asymmetric
  tail bounds (double-exponential left tail vs geometric right tail, Sections 5.3.3 and 8.2).
-/

public section

namespace Papers.arxiv_2408_14217

open Filter Topology

/-! ### Event Decomposition (Sections 5.2.2–5.2.3) -/

/-- The prefix-match events `E_k` are decreasing in `k`: matching `k₂` nibbles implies matching
`k₁ ≤ k₂` nibbles. -/
theorem eventE_antitone (N L : ℕ) (i₀ : Fin N) :
    Antitone (eventE N L i₀) := by
  intro k₁ k₂ hk keys hkeys
  rcases hkeys with ⟨j, hji, hsp⟩
  exact ⟨j, hji, fun i hi ↦ hsp i (lt_of_lt_of_le hi hk)⟩

/-- Exact set-theoretic event decomposition (Section 5.2.2–5.2.3): for `2 ≤ N` and `1 ≤ k ≤ L`,
the event `{LCP(key i₀) = k - 1}` equals `E_{k-1} \ E_k`. -/
theorem event_lcp_eq_sdiff {N L : ℕ} (hN : 2 ≤ N) (i₀ : Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkL : k ≤ L) :
    {keys : Fin N → HexKey L | lcpInFamily keys i₀ = k - 1} =
      eventE N L i₀ (k - 1) \ eventE N L i₀ k := by
  ext keys
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, mem_eventE_iff]
  change lcpInFamily keys i₀ = k - 1 ↔
    hasPrefixMatch keys i₀ (k - 1) ∧ ¬ hasPrefixMatch keys i₀ k
  rw [← le_lcpInFamily_iff hN keys i₀ (by omega : k - 1 ≤ L),
      ← le_lcpInFamily_iff hN keys i₀ hkL]
  omega

/-- Complementary-event difference formula (Section 5.2.3): for any `PMF` `μ` on
`N`-tuples of `L`-nibble keys, `2 ≤ N`, and `1 ≤ k ≤ L`,
`P(LCP(key i₀) = k - 1) = P(E_{k-1}) - P(E_k)`. -/
theorem prob_lcp_eq_sub {N L : ℕ} (μ : PMF (Fin N → HexKey L)) (hN : 2 ≤ N) (i₀ : Fin N)
    {k : ℕ} (hk1 : 1 ≤ k) (hkL : k ≤ L) :
    (μ.toOuterMeasure {keys | lcpInFamily keys i₀ = k - 1}).toReal =
      (μ.toOuterMeasure (eventE N L i₀ (k - 1))).toReal -
        (μ.toOuterMeasure (eventE N L i₀ k)).toReal := by
  classical
  rw [event_lcp_eq_sdiff hN i₀ hk1 hkL]
  have hsub : eventE N L i₀ k ⊆ eventE N L i₀ (k - 1) :=
    eventE_antitone N L i₀ (Nat.sub_le k 1)
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      Cslib.Probability.PMF.toOuterMeasure_apply_toReal,
      ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun keys _ ↦ ?_
  by_cases h1 : keys ∈ eventE N L i₀ (k - 1)
  · by_cases h2 : keys ∈ eventE N L i₀ k
    · simp [h1, h2]
    · simp [h1, h2]
  · have h2 : keys ∉ eventE N L i₀ k := fun hk2 ↦ h1 (hsub hk2)
    simp [h1, h2]

/-! ### Exact Probabilities in the Uniform i.i.d. Model (Repaired Section 5.2.4–5.2.5) -/

private theorem card_filter_sharesPrefix {L k : ℕ} (hk : k ≤ L) (a : HexKey L) :
    (Finset.univ.filter (fun b : HexKey L ↦ sharesPrefix k a b)).card = 16 ^ (L - k) := by
  classical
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
    rw [Fintype.card_subtype]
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

private theorem card_filter_not_sharesPrefix {L k : ℕ} (hk : k ≤ L) (a : HexKey L) :
    (Finset.univ.filter (fun b : HexKey L ↦ ¬ sharesPrefix k a b)).card =
      16 ^ L - 16 ^ (L - k) := by
  classical
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl, Fintype.card_subtype,
    card_filter_sharesPrefix hk a, card_hexKey]

/-- Exact complement probability of `E_k` in the uniform i.i.d. model (sharp repair of Section
5.2.4): for `1 ≤ N` and `k ≤ L`,
`P(no other key matches first k nibbles of key i₀) = (1 - (1/16)^k)^(N - 1)`. -/
theorem prob_no_prefixMatch_eq {N L : ℕ} (hN : 1 ≤ N) (i₀ : Fin N) {k : ℕ} (hk : k ≤ L) :
    ((trieKeysPMF N L).toOuterMeasure (eventE N L i₀ k)ᶜ).toReal = exactLcpCDF N k := by
  classical
  rw [trieKeysPMF_eq_uniform, Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype_toReal]
  let J := {j : Fin N // j ≠ i₀}
  have hcardJ : Fintype.card J = N - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  let e : (Fin N → HexKey L) ≃ HexKey L × (J → HexKey L) :=
    ⟨fun keys ↦ (keys i₀, fun j ↦ keys j.1),
     fun p j ↦ if hj : j = i₀ then p.1 else p.2 ⟨j, hj⟩,
     fun keys ↦ by
       funext j
       by_cases hj : j = i₀
       · subst hj; simp
       · simp [hj],
     fun p ↦ Prod.ext (by simp) (by funext j; simp [j.2])⟩
  have hcard_event :
      (Finset.univ.filter (fun keys : Fin N → HexKey L ↦ keys ∈ (eventE N L i₀ k)ᶜ)).card =
        16 ^ L * (16 ^ L - 16 ^ (L - k)) ^ (N - 1) := by
    let P : HexKey L × (J → HexKey L) → Prop :=
      fun p ↦ ∀ j : J, ¬ sharesPrefix k p.1 (p.2 j)
    have hbij :
        (Finset.univ.filter (fun keys : Fin N → HexKey L ↦ keys ∈ (eventE N L i₀ k)ᶜ)).card =
          (Finset.univ.filter P).card := by
      refine Finset.card_bij (fun keys _ ↦ e keys) ?_ ?_ ?_
      · intro keys hkeys
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
          mem_eventE_iff, not_exists, not_and] at hkeys ⊢
        intro j
        exact hkeys j.1 j.2
      · intro k₁ _ k₂ _ h
        exact e.injective h
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_compl_iff,
          mem_eventE_iff, not_exists, not_and] at hp ⊢
        intro j hji
        have hpj := hp ⟨j, hji⟩
        simpa [e, hji] using hpj
    rw [hbij]
    have hfiber : ∀ a : HexKey L,
        (Finset.univ.filter (fun g : J → HexKey L ↦ ∀ j : J, ¬ sharesPrefix k a (g j))).card =
          (16 ^ L - 16 ^ (L - k)) ^ (N - 1) := by
      intro a
      let B := {b : HexKey L // ¬ sharesPrefix k a b}
      let hfun : {g : J → HexKey L // ∀ j : J, ¬ sharesPrefix k a (g j)} ≃ (J → B) :=
        ⟨fun g j ↦ ⟨g.1 j, g.2 j⟩,
         fun f ↦ ⟨fun j ↦ (f j).1, fun j ↦ (f j).2⟩,
         fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [← Fintype.card_subtype, Fintype.card_congr hfun, Fintype.card_fun, hcardJ,
        Fintype.card_subtype, card_filter_not_sharesPrefix hk a]
    let toProd : ((_ : HexKey L) × (J → HexKey L)) ↪ HexKey L × (J → HexKey L) :=
      ⟨fun x ↦ (x.1, x.2), fun x y h ↦ by
        cases x; cases y; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    have hprod :
        Finset.univ.filter P =
          (Finset.univ.sigma fun a : HexKey L ↦
            Finset.univ.filter fun g : J → HexKey L ↦ ∀ j : J, ¬ sharesPrefix k a (g j)).map
            toProd := by
      ext ⟨a, g⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_sigma,
        Sigma.exists, P]
      constructor
      · intro h
        exact ⟨a, g, h, rfl⟩
      · rintro ⟨a', g', h', heq⟩
        have hpair : (a', g') = (a, g) := heq
        rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
        exact h'
    rw [hprod, Finset.card_map, Finset.card_sigma]
    simp [hfiber]
  have hden : Fintype.card (Fin N → HexKey L) = 16 ^ L * (16 ^ L) ^ (N - 1) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_hexKey, ← pow_succ', Nat.sub_add_cancel hN]
  rw [hcard_event, hden, exactLcpCDF_val]
  have hle : 16 ^ (L - k) ≤ 16 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le L k)
  have hcast_sub : ((16 ^ L - 16 ^ (L - k) : ℕ) : ℝ) = (16 : ℝ) ^ L - (16 : ℝ) ^ (L - k) := by
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]
    norm_num
  have hpowL : (16 : ℝ) ^ L = (16 : ℝ) ^ k * (16 : ℝ) ^ (L - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk]
  have hratio : ((16 : ℝ) ^ L - (16 : ℝ) ^ (L - k)) / (16 : ℝ) ^ L = 1 - (1 / 16 : ℝ) ^ k := by
    rw [hpowL, one_div, inv_pow]
    field_simp
  push_cast [hcast_sub]
  rw [mul_div_mul_left _ _ (by positivity), ← div_pow, hratio]

/-- Exact probability of `E_k` in the uniform i.i.d. model (sharp repair of Section 5.2.4):
`P(E_k) = 1 - (1 - (1/16)^k)^(N - 1)`. -/
theorem prob_prefixMatch_eq {N L : ℕ} (hN : 1 ≤ N) (i₀ : Fin N) {k : ℕ} (hk : k ≤ L) :
    ((trieKeysPMF N L).toOuterMeasure (eventE N L i₀ k)).toReal = exactLcpSurvival N k := by
  have hadd := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (trieKeysPMF N L)
    (eventE N L i₀ k)
  have hcomp := prob_no_prefixMatch_eq hN i₀ hk
  rw [exactLcpSurvival_val]
  linarith

/-- Exact PMF of `LCP(key i₀) + 1` in the uniform i.i.d. model (sharp repair of Section 5.2.5):
for `2 ≤ N` and `1 ≤ k ≤ L`,
`P(LCP + 1 = k) = (1 - (1/16)^k)^(N - 1) - (1 - (1/16)^(k-1))^(N - 1)`. -/
theorem prob_lcp_plus_one_eq {N L : ℕ} (hN : 2 ≤ N) (i₀ : Fin N) {k : ℕ} (hk1 : 1 ≤ k)
    (hkL : k ≤ L) :
    ((trieKeysPMF N L).toOuterMeasure {keys | lcpInFamily keys i₀ + 1 = k}).toReal =
      exactLcpPlusOnePMF N k := by
  have hset :
      {keys : Fin N → HexKey L | lcpInFamily keys i₀ + 1 = k} =
        {keys : Fin N → HexKey L | lcpInFamily keys i₀ = k - 1} := by
    ext keys
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset, prob_lcp_eq_sub (trieKeysPMF N L) hN i₀ hk1 hkL,
    prob_prefixMatch_eq (by omega) i₀ (by omega : k - 1 ≤ L),
    prob_prefixMatch_eq (by omega) i₀ hkL,
    exactLcpSurvival_val, exactLcpSurvival_val, exactLcpPlusOnePMF_val]
  ring

/-- Exact PMF of the uncompressed 16-ary trie path length `LCP(key i₀) + 2`:
for `2 ≤ N` and `2 ≤ k ≤ L + 1`,
`P(LCP + 2 = k) = (1 - (1/16)^(k-1))^(N - 1) - (1 - (1/16)^(k-2))^(N - 1)`. -/
theorem prob_lcp_add_two_eq {N L : ℕ} (hN : 2 ≤ N) (i₀ : Fin N) {k : ℕ} (hk2 : 2 ≤ k)
    (hkL : k ≤ L + 1) :
    ((trieKeysPMF N L).toOuterMeasure {keys | lcpInFamily keys i₀ + 2 = k}).toReal =
      exactLcpPlusOnePMF N (k - 1) := by
  have hset :
      {keys : Fin N → HexKey L | lcpInFamily keys i₀ + 2 = k} =
        {keys : Fin N → HexKey L | lcpInFamily keys i₀ + 1 = k - 1} := by
    ext keys
    simp only [Set.mem_ofPred_eq]
    omega
  rw [hset]
  exact prob_lcp_plus_one_eq hN i₀ (by omega) (by omega)

/-- Upper tail bound for the actual compressed Ethereum MPT (`buildKeyTrie`): for `2 ≤ N` and
`2 ≤ k ≤ L + 1`, the probability that `N` random keys are distinct and key `i₀` has compressed
MPT path length strictly exceeding `k` is bounded above by `1 - (1 - (1/16)^(k-1))^(N - 1)`. -/
theorem prob_patricia_pathLength_gt_le {N L : ℕ} (hN : 2 ≤ N) (i₀ : Fin N) {k : ℕ} (hk2 : 2 ≤ k)
    (hkL : k ≤ L + 1) :
    ((trieKeysPMF N L).toOuterMeasure
        {keys | Function.Injective keys ∧
          k < (buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys i₀))}).toReal
      ≤ exactLcpSurvival N (k - 1) := by
  rw [← prob_prefixMatch_eq (by omega) i₀ (by omega : k - 1 ≤ L)]
  refine Cslib.Probability.PMF.toOuterMeasure_toReal_mono (trieKeysPMF N L) ?_
  intro keys ⟨hinj, hgt⟩
  have hpl_le :
      (buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys i₀)) ≤
        lcpInSet (keys i₀) (Finset.univ.image keys) + 2 :=
    pathLength_ofFn_le_lcpInSet_add_two (buildKeyTrie_isValid _) (keys_buildKeyTrie _)
      (Finset.mem_image_of_mem keys (Finset.mem_univ i₀))
  rw [← lcpInFamily_eq_lcpInSet hinj i₀] at hpl_le
  have hge : k - 1 ≤ lcpInFamily keys i₀ := by omega
  exact (le_lcpInFamily_iff hN keys i₀ (by omega : k - 1 ≤ L)).mp hge

/-! ### Formal Disproofs of Literal Source Discrepancies (Sections 5.2.4, 5.2.5, 6.1) -/

/-- Disproof of the literal Section 5.2.4 formula for `P(no match in first k)`:
at `N = 2, k = 1` on 40-nibble Ethereum addresses, the true probability is `15 / 16` whereas the
paper's expression `(1 - (1/16)^1 * (15/16))^2 = (241/256)^2 ≠ 15 / 16`. -/
theorem disproof_sec524_no_match_formula :
    ¬ (∀ (N : ℕ) (hN : 2 ≤ N), ∀ (k : ℕ), 1 ≤ k → k ≤ 40 →
        ((ethTrieKeysPMF N).toOuterMeasure (eventE N 40 ⟨0, by omega⟩ k)ᶜ).toReal =
          (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N) := by
  intro hall
  have h := hall 2 (le_refl 2) 1 (le_refl 1) (by omega)
  have hexact := prob_no_prefixMatch_eq (N := 2) (L := 40) (by omega) ⟨0, by omega⟩ (k := 1)
    (by omega)
  change ((ethTrieKeysPMF 2).toOuterMeasure (eventE 2 40 ⟨0, by omega⟩ 1)ᶜ).toReal =
    exactLcpCDF 2 1 at hexact
  rw [hexact] at h
  rw [exactLcpCDF_val] at h
  norm_num at h

/-- Disproof of the literal Section 5.2.5 / 5.3.1 claim for actual compressed
Ethereum MPT path lengths: for `N = 2`, every pair of distinct keys in a compressed MPT has path
length at most `3` (`buildKeyTrie_pair_pathLength_le_three`), so `P(distinct ∧ PL = 4) = 0`,
whereas `paperPMF 2 4 > 0`. -/
theorem disproof_sec525_mpt_pmf :
    ((ethTrieKeysPMF 2).toOuterMeasure
        {keys | Function.Injective keys ∧
          (buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys 0)) = 4}).toReal
      ≠ paperPMF 2 4 := by
  have hempty :
      {keys : Fin 2 → EthAddress | Function.Injective keys ∧
        (buildKeyTrie (Finset.univ.image keys)).pathLengthNat (List.ofFn (keys 0)) = 4} = ∅ := by
    ext keys
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hinj heq
    have hne : keys 0 ≠ keys 1 := fun h ↦ by
      have := hinj h
      simp at this
    have himg : Finset.univ.image keys = {keys 0, keys 1} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [himg] at heq
    have hle := buildKeyTrie_pair_pathLength_le_three hne
    omega
  rw [hempty, Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
  simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
  have hpos : (0 : ℝ) < paperPMF 2 4 := by
    rw [paperPMF_val]
    norm_num
  exact ne_of_lt hpos

/-- Positivity of `paperPMF N k` for all `N ≥ 1` and `k ≥ 1`. -/
theorem paperPMF_pos {N k : ℕ} (hN : 1 ≤ N) (hk : 1 ≤ k) :
    0 < paperPMF N k := by
  rw [paperPMF_val]
  have hlt : (1 / 16 : ℝ) ^ k < (1 / 16 : ℝ) ^ (k - 1) := by
    have hpow : (1 / 16 : ℝ) ^ k = (1 / 16 : ℝ) ^ (k - 1) * (1 / 16 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have hbase_lt : 1 - (1 / 16 : ℝ) ^ (k - 1) * (15 / 16) <
      1 - (1 / 16 : ℝ) ^ k * (15 / 16) := by linarith
  have hbase_nonneg : 0 ≤ 1 - (1 / 16 : ℝ) ^ (k - 1) * (15 / 16) := by
    have hle1 : (1 / 16 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hpow_lt := pow_lt_pow_left₀ hbase_lt hbase_nonneg (by omega : N ≠ 0)
  linarith

/-- Disproof 1 of Section 6.1: for every `N ≥ 1`, the literal `F(k)` formula
written as `P(PL ≤ k)` is **strictly decreasing** in `k` (hence cannot be a CDF). -/
theorem disproof_sec61_paperCDF_strictAnti {N : ℕ} (hN : 1 ≤ N) :
    StrictAnti (paperCDF N) := by
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hpos : 0 < paperPMF N (k + 1) := paperPMF_pos hN (Nat.succ_pos k)
  rw [paperPMF_val, Nat.add_sub_cancel] at hpos
  rw [paperCDF_val, paperCDF_val]
  linarith

/-- Disproof 2 of Section 6.1: for every `N ≥ 1`, the literal `F(k)` formula
converges to `0` (not `1`) as `k → ∞`. -/
theorem disproof_sec61_paperCDF_tendsto_zero (N : ℕ) :
    Tendsto (paperCDF N) atTop (𝓝 0) := by
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmul : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) ^ k * (15 / 16)) atTop (𝓝 0) := by
    simpa using hgeom.mul_const (15 / 16 : ℝ)
  have hsub : Tendsto (fun k : ℕ ↦ 1 - (1 / 16 : ℝ) ^ k * (15 / 16)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hmul
  have hpow : Tendsto (fun k : ℕ ↦ (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N) atTop (𝓝 1) := by
    simpa using hsub.pow N
  have hres : Tendsto (fun k : ℕ ↦ (1 : ℝ) - (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N) atTop
      (𝓝 (1 - 1)) :=
    tendsto_const_nhds.sub hpow
  rw [sub_self] at hres
  exact hres

/-- Disproof 3 of Section 6.1: the forward difference of the literal `F(k)` is
the **negative** of `paperPMF N k`. -/
theorem disproof_sec61_paperCDF_diff_neg_pmf (N k : ℕ) :
    paperCDF N k - paperCDF N (k - 1) = -paperPMF N k := by
  rw [paperCDF_val, paperCDF_val, paperPMF_val]
  ring

/-! ### Repaired Monotone CDFs, Exact Total Mass, and Tail Asymmetry (Sections 5.3, 6.1, 8.2) -/

/-- Repaired CDF step difference equals `paperPMF N k`. -/
theorem repairedPaperCDF_sub_eq_paperPMF (N k : ℕ) :
    repairedPaperCDF N k - repairedPaperCDF N (k - 1) = paperPMF N k := by
  rw [repairedPaperCDF_val, repairedPaperCDF_val, paperPMF_val]

/-- The repaired CDF `repairedPaperCDF N` is strictly increasing for all `N ≥ 1`. -/
theorem repairedPaperCDF_strictMono {N : ℕ} (hN : 1 ≤ N) :
    StrictMono (repairedPaperCDF N) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos := paperPMF_pos hN (Nat.succ_pos k)
  have hsub := repairedPaperCDF_sub_eq_paperPMF N (k + 1)
  simp only [Nat.add_sub_cancel] at hsub
  linarith

/-- The repaired CDF converges to `1` as `k → ∞`. -/
theorem tendsto_repairedPaperCDF_one (N : ℕ) :
    Tendsto (repairedPaperCDF N) atTop (𝓝 1) := by
  have h := disproof_sec61_paperCDF_tendsto_zero N
  have h1 : Tendsto (fun k ↦ 1 - paperCDF N k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h
  refine h1.congr fun k ↦ ?_
  rw [paperCDF_val, repairedPaperCDF_val]
  ring

/-- Exact telescoping partial sum of `paperPMF` over `1 ≤ j ≤ k`. -/
theorem sum_paperPMF_Icc_one (N k : ℕ) :
    ∑ j ∈ Finset.Icc (1 : ℕ) k, paperPMF N j = repairedPaperCDF N k - (1 / 16 : ℝ) ^ N := by
  induction k with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, repairedPaperCDF_val,
      pow_zero, one_mul]
    norm_num
  | succ m ih =>
    have hIcc : Finset.Icc (1 : ℕ) (m + 1) = insert (m + 1) (Finset.Icc (1 : ℕ) m) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc (1 : ℕ) m := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    have hsub := repairedPaperCDF_sub_eq_paperPMF N (m + 1)
    simp only [Nat.add_sub_cancel] at hsub
    linarith

/-- Exact telescoping partial sum of `paperPMF` over `2 ≤ j ≤ k` (for `1 ≤ k`). -/
theorem sum_paperPMF_Icc_two (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (2 : ℕ) k, paperPMF N j =
      repairedPaperCDF N k - (1 - (15 : ℝ) / 256) ^ N := by
  have hIcc : Finset.Icc (1 : ℕ) k = insert 1 (Finset.Icc (2 : ℕ) k) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : (1 : ℕ) ∉ Finset.Icc (2 : ℕ) k := by simp
  have h1 := sum_paperPMF_Icc_one N k
  rw [hIcc, Finset.sum_insert hnotmem] at h1
  have hp1 : paperPMF N 1 = (1 - (15 : ℝ) / 256) ^ N - (1 / 16 : ℝ) ^ N := by
    rw [paperPMF_val]
    norm_num
  linarith

/-- Exact total mass of `paperPMF N` over `k ≥ 1`: it sums to `1 - (1 / 16) ^ N` (leaving an
atom of mass `(1 / 16) ^ N` at `k = 0`). -/
theorem hasSum_paperPMF (N : ℕ) :
    HasSum (fun k : ℕ ↦ paperPMF N (k + 1)) (1 - (1 / 16 : ℝ) ^ N) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, paperPMF N (i + 1) = repairedPaperCDF N n - (1 / 16 : ℝ) ^ N := by
      intro n
      have hbi : ∑ i ∈ Finset.range n, paperPMF N (i + 1) =
          ∑ j ∈ Finset.Icc (1 : ℕ) n, paperPMF N j := by
        refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_range] at hi
          rw [Finset.mem_Icc]
          omega
        · intro i₁ _ i₂ _ h
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hbi, sum_paperPMF_Icc_one]
    simp_rw [hsum]
    exact (tendsto_repairedPaperCDF_one N).sub tendsto_const_nhds
  · intro k
    cases N with
    | zero => rw [paperPMF_val]; norm_num
    | succ m => exact le_of_lt (paperPMF_pos (Nat.succ_pos m) (Nat.succ_pos k))

/-- Identification of the literal Section 6.1 `paperCDF N k` as the exact **survival function**
`∑_{j > k} paperPMF N j = P(PL > k)`. -/
theorem paperCDF_eq_tsum_tail (N k : ℕ) :
    paperCDF N k = ∑' j : ℕ, paperPMF N (k + 1 + j) := by
  have hhas : HasSum (fun j : ℕ ↦ paperPMF N (k + 1 + j)) (paperCDF N k) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ n : ℕ,
          ∑ j ∈ Finset.range n, paperPMF N (k + 1 + j) =
            repairedPaperCDF N (k + n) - repairedPaperCDF N k := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          rw [Finset.sum_range_succ, ih]
          have hstep := repairedPaperCDF_sub_eq_paperPMF N (k + m + 1)
          have hk1 : k + 1 + m = k + m + 1 := by omega
          have hk2 : k + m + 1 - 1 = k + m := by omega
          rw [hk1, hstep.symm, hk2]
          have hk3 : k + (m + 1) = k + m + 1 := by omega
          rw [hk3]
          ring
      simp_rw [hpart]
      have htend : Tendsto (fun n ↦ repairedPaperCDF N (k + n)) atTop (𝓝 1) := by
        have hcomp := (tendsto_repairedPaperCDF_one N).comp (tendsto_add_atTop_nat k)
        refine hcomp.congr fun n ↦ by simp [Nat.add_comm]
      have hsub := htend.sub (tendsto_const_nhds (x := repairedPaperCDF N k))
      have heq_lim : (1 : ℝ) - repairedPaperCDF N k = paperCDF N k := by
        rw [repairedPaperCDF_val, paperCDF_val]
      rw [heq_lim] at hsub
      exact hsub
    · intro j
      cases N with
      | zero => rw [paperPMF_val]; norm_num
      | succ m => exact le_of_lt (paperPMF_pos (Nat.succ_pos m) (by omega))
  exact hhas.tsum_eq.symm

/-- First-order stochastic dominance in trie size `N` (Section 5.3.3 item 1): for every path length
threshold `k`, the survival probability `P(PL > k)` strictly increases with `N`. -/
theorem paperCDF_strictMono_N (k : ℕ) :
    StrictMono (fun N : ℕ ↦ paperCDF N k) := by
  intro N₁ N₂ hlt
  dsimp only
  rw [paperCDF_val, paperCDF_val]
  have hbase_pos : 0 < 1 - (1 / 16 : ℝ) ^ k * (15 / 16) := by
    have hle1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hbase_lt1 : 1 - (1 / 16 : ℝ) ^ k * (15 / 16) < 1 := by
    have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ k * (15 / 16) := by positivity
    linarith
  have hpow := pow_lt_pow_right_of_lt_one₀ hbase_pos hbase_lt1 hlt
  linarith

private theorem one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ n : ℕ, 1 - (1 - x) ^ n ≤ (n : ℝ) * x
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_pow_le_mul hx0 hx1 n
    have hpow0 : 0 ≤ (1 - x) ^ n := pow_nonneg (by linarith) n
    have hpow1 : (1 - x) ^ n ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [pow_succ]
    push_cast
    nlinarith

/-- Geometric upper bound on the right tail of `paperPMF` ("Rare Long Paths", Section 5.3.3
item 4): `P(PL > k) ≤ N * (15 / 16) * (1 / 16) ^ k`. -/
theorem paperCDF_le_mul_geom (N k : ℕ) :
    paperCDF N k ≤ (N : ℝ) * (15 / 16) * (1 / 16 : ℝ) ^ k := by
  rw [paperCDF_val]
  have hx_nonneg : 0 ≤ (1 / 16 : ℝ) ^ k * (15 / 16) := by positivity
  have hx_le : (1 / 16 : ℝ) ^ k * (15 / 16) ≤ 1 := by
    have hle1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have h := one_sub_pow_le_mul hx_nonneg hx_le N
  linarith

/-- Super-exponential (double-exponential in `log_16 N - k`) upper bound on the left tail of
`repairedPaperCDF` (Sections 5.3.3 and 8.2, establishing concentration and right-skewed tail
asymmetry): `F_rep(N, k) ≤ exp(-N * (15 / 16) * (1 / 16) ^ k)`. -/
theorem repairedPaperCDF_le_exp (N k : ℕ) :
    repairedPaperCDF N k ≤ Real.exp (-(N : ℝ) * (15 / 16) * (1 / 16 : ℝ) ^ k) := by
  rw [repairedPaperCDF_val]
  have hbase_nonneg : 0 ≤ 1 - (1 / 16 : ℝ) ^ k * (15 / 16) := by
    have hle1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have h1 : 1 - (1 / 16 : ℝ) ^ k * (15 / 16) ≤ Real.exp (-((1 / 16 : ℝ) ^ k * (15 / 16))) := by
    have hexp := Real.add_one_le_exp (-((1 / 16 : ℝ) ^ k * (15 / 16)))
    linarith
  calc (1 - (1 / 16 : ℝ) ^ k * (15 / 16)) ^ N
      ≤ (Real.exp (-((1 / 16 : ℝ) ^ k * (15 / 16)))) ^ N :=
        pow_le_pow_left₀ hbase_nonneg h1 N
    _ = Real.exp ((N : ℝ) * -((1 / 16 : ℝ) ^ k * (15 / 16))) := (Real.exp_nat_mul _ N).symm
    _ = Real.exp (-(N : ℝ) * (15 / 16) * (1 / 16 : ℝ) ^ k) := by congr 1; ring

/-! ### Exact Model Distribution Properties (`exactLcpCDF`, `exactLcpPlusOnePMF`) -/

/-- Positivity of `exactLcpPlusOnePMF N k` for all `2 ≤ N` and `1 ≤ k`. -/
theorem exactLcpPlusOnePMF_pos {N k : ℕ} (hN : 2 ≤ N) (hk : 1 ≤ k) :
    0 < exactLcpPlusOnePMF N k := by
  rw [exactLcpPlusOnePMF_val, exactLcpCDF_val, exactLcpCDF_val]
  have hlt : (1 / 16 : ℝ) ^ k < (1 / 16 : ℝ) ^ (k - 1) := by
    have hpow : (1 / 16 : ℝ) ^ k = (1 / 16 : ℝ) ^ (k - 1) * (1 / 16 : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    rw [hpow]
    have hp : (0 : ℝ) < (1 / 16 : ℝ) ^ (k - 1) := by positivity
    nlinarith
  have hbase_lt : 1 - (1 / 16 : ℝ) ^ (k - 1) < 1 - (1 / 16 : ℝ) ^ k := by linarith
  have hbase_nonneg : 0 ≤ 1 - (1 / 16 : ℝ) ^ (k - 1) := by
    have hle1 : (1 / 16 : ℝ) ^ (k - 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hpow := pow_lt_pow_left₀ hbase_lt hbase_nonneg (by omega : N - 1 ≠ 0)
  linarith

/-- Strict monotonicity of the exact CDF `exactLcpCDF N` for `2 ≤ N`. -/
theorem exactLcpCDF_strictMono {N : ℕ} (hN : 2 ≤ N) :
    StrictMono (exactLcpCDF N) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hpos := exactLcpPlusOnePMF_pos hN (by omega : 1 ≤ k + 1)
  rw [exactLcpPlusOnePMF_val, Nat.add_sub_cancel] at hpos
  linarith

/-- The exact CDF converges to `1` as `k → ∞`. -/
theorem tendsto_exactLcpCDF_one (N : ℕ) :
    Tendsto (exactLcpCDF N) atTop (𝓝 1) := by
  have hgeom : Tendsto (fun k : ℕ ↦ (1 / 16 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hsub : Tendsto (fun k : ℕ ↦ 1 - (1 / 16 : ℝ) ^ k) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hgeom
  have hpow : Tendsto (fun k : ℕ ↦ (1 - (1 / 16 : ℝ) ^ k) ^ (N - 1)) atTop (𝓝 (1 ^ (N - 1))) :=
    hsub.pow (N - 1)
  rw [one_pow] at hpow
  exact hpow

/-- For `2 ≤ N`, the exact PMF `exactLcpPlusOnePMF N (k + 1)` sums to `1` over all `k : ℕ` (a
genuine normalized probability distribution on `ℕ≥1` with zero missing mass!). -/
theorem hasSum_exactLcpPlusOnePMF {N : ℕ} (hN : 2 ≤ N) :
    HasSum (fun k : ℕ ↦ exactLcpPlusOnePMF N (k + 1)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        ∑ i ∈ Finset.range n, exactLcpPlusOnePMF N (i + 1) = exactLcpCDF N n := by
      intro n
      induction n with
      | zero =>
        rw [Finset.sum_range_zero, exactLcpCDF_val, pow_zero, sub_self,
          zero_pow (by omega : N - 1 ≠ 0)]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, exactLcpPlusOnePMF_val, Nat.add_sub_cancel]
        ring
    simp_rw [hpart]
    exact tendsto_exactLcpCDF_one N
  · intro k
    exact le_of_lt (exactLcpPlusOnePMF_pos hN (Nat.succ_pos k))

/-- Geometric right-tail upper bound for the exact i.i.d. model:
`P(LCP ≥ k) ≤ (N - 1) * (1 / 16) ^ k`. -/
theorem exactLcpSurvival_le_mul_geom (N k : ℕ) :
    exactLcpSurvival N k ≤ ((N - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ k := by
  rw [exactLcpSurvival_val, exactLcpCDF_val]
  have hx_nonneg : 0 ≤ (1 / 16 : ℝ) ^ k := by positivity
  have hx_le : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact one_sub_pow_le_mul hx_nonneg hx_le (N - 1)

/-- Double-exponential left-tail upper bound for the exact i.i.d. model:
`P(LCP < k) ≤ exp(-(N - 1) * (1 / 16) ^ k)`. -/
theorem exactLcpCDF_le_exp (N k : ℕ) :
    exactLcpCDF N k ≤ Real.exp (-((N - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ k) := by
  rw [exactLcpCDF_val]
  have hbase_nonneg : 0 ≤ 1 - (1 / 16 : ℝ) ^ k := by
    have hle1 : (1 / 16 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have h1 : 1 - (1 / 16 : ℝ) ^ k ≤ Real.exp (-((1 / 16 : ℝ) ^ k)) := by
    have hexp := Real.add_one_le_exp (-((1 / 16 : ℝ) ^ k))
    linarith
  calc (1 - (1 / 16 : ℝ) ^ k) ^ (N - 1)
      ≤ (Real.exp (-((1 / 16 : ℝ) ^ k))) ^ (N - 1) :=
        pow_le_pow_left₀ hbase_nonneg h1 (N - 1)
    _ = Real.exp (((N - 1 : ℕ) : ℝ) * -((1 / 16 : ℝ) ^ k)) := (Real.exp_nat_mul _ (N - 1)).symm
    _ = Real.exp (-((N - 1 : ℕ) : ℝ) * (1 / 16 : ℝ) ^ k) := by congr 1; ring

end Papers.arxiv_2408_14217
