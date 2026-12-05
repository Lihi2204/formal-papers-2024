module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinghao Ma, Jiaxi Su, Dong-Ling Deng,
   "Classical Verification of Quantum Learning Advantages with Noises", arXiv:2411.09210,
   https://arxiv.org/abs/2411.09210. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09210.ErrorRectEvents

import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Classical Error-Rectification for Noisy Quantum Fourier Sampling

This module completes the proof of Theorem 1 (`\label{T noise1}`, `main.tex:159-171`): given
`k = O(log(n / δ) / θ²)` independent samples from the bit-flip-corrupted distribution `p_η` with
`η ≤ θ / 10`, the iterative prefix-extension error-rectification algorithm `errorRectificationPMF`
outputs a set `L` with `|L| ≤ ⌊2 / θ⌋` and `H = {s | p₀(s) ≥ θ} ⊆ L` with probability at least
`1 - δ`.

## Main results

* `Papers.arxiv_2411_09210.errorRectificationPMF_card_le`: every output in the support satisfies
  `|L| ≤ ⌊2 / θ⌋`.
* `Papers.arxiv_2411_09210.noisy_qfs_error_rectification`: Theorem 1,
  establishing success probability `≥ 1 - δ` for all `n : ℕ`, `θ ∈ (0, 1]`, `δ ∈ (0, 1)`, and
  `η ∈ [0, θ / 10]`.
-/

public section

namespace Papers.arxiv_2411_09210

open Cslib Cslib.BitString Cslib.Probability Finset
open scoped BigOperators ENNReal

/-! ### Conditional step-by-step induction given `GoodS ∧ GoodG2 ∧ GoodG3` -/

private theorem step_fail_prob_le_of_Good {n : ℕ} (hn : 2 ≤ n) (p₀ : PMF (BitString n))
    {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {S E : Fin (errorRectSampleCount n θ δ) → BitString n}
    (hGoodS : GoodS n p₀ θ (errorRectSampleCount n θ δ) S)
    (hGoodG2 : GoodG2 n p₀ θ (errorRectSampleCount n θ δ) S E)
    (hGoodG3 : GoodG3 n p₀ θ (errorRectSampleCount n θ δ) S E)
    (m : Fin n) {L_m : Finset (BitString m.1)}
    (hLne : L_m.Nonempty) (hLcard : L_m.card ≤ Nat.floor (2 / θ))
    (hHsub : heavySet (prefixMarginal p₀ (Nat.le_of_succ_le m.2)) θ ⊆ L_m) :
    ((errorRectStepPMF m.2 (fun j => S j + E j) (Nat.floor (2 / θ)) L_m).toOuterMeasure
      {L_next | ¬(heavySet (prefixMarginal p₀ m.2) θ ⊆ L_next)}).toReal ≤
      δ / (6 * (n : ℝ)) := by
  classical
  let k := errorRectSampleCount n θ δ
  let cap := Nat.floor (2 / θ)
  let T : Fin k → BitString n := fun j => S j + E j
  set L' := extendFinset L_m
  have hL'ne : L'.Nonempty := extendFinset_nonempty hLne
  have hL'card : L'.card ≤ 2 * cap := by
    rw [card_extendFinset]
    omega
  have hH_sub_L' : heavySet (prefixMarginal p₀ m.2) θ ⊆ L' :=
    (heavySet_prefixMarginal_subset_extend p₀ m.2 θ).trans fun s hs => by
      rw [mem_extendFinset_iff] at hs ⊢
      exact hHsub hs
  have hk_pos : 0 < k := by
    have hk_ge := errorRectSampleCount_ge hn θ δ
    have hL := log_n_div_delta_gt_half hn hδ0 hδ1
    have hpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_ge
    exact Nat.cast_pos.mp hpos
  let μMatch : PMF (Fin k → BitString (m.1 + 1)) :=
    Probability.PMF.pi fun j : Fin k => nearestMatchPMF L' hL'ne (prefixBits m.2 (T j))
  change ((errorRectStepPMF m.2 T cap L_m).toOuterMeasure
    {L_next | ¬(heavySet (prefixMarginal p₀ m.2) θ ⊆ L_next)}).toReal ≤ δ / (6 * (n : ℝ))
  rw [errorRectStepPMF_of_nonempty m.2 T cap hLne, toOuterMeasure_map_apply_toReal]
  have hcov :
      (fun matched : Fin k → BitString (m.1 + 1) =>
          selectTopCapFinset L'
            (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap) ⁻¹'
        {L_next | ¬(heavySet (prefixMarginal p₀ m.2) θ ⊆ L_next)} ⊆
      ⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
        {matched : Fin k → BitString (m.1 + 1) |
          s ∉ selectTopCapFinset L'
            (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap} := by
    intro matched hnot
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.not_subset] at hnot
    rcases hnot with ⟨s, hs, hsnot⟩
    exact Set.mem_biUnion hs hsnot
  have hsingle : ∀ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
      (μMatch.toOuterMeasure
        {matched : Fin k → BitString (m.1 + 1) |
          s ∉ selectTopCapFinset L'
            (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap}).toReal ≤
      Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) := by
    intro s hs
    have hsL' : s ∈ L' := hH_sub_L' hs
    let J := hitIndices m.2 S s
    have hN_ge : (39 / 40 : ℝ) * θ * k ≤ (J.card : ℝ) := hGoodS.card_ge m hs
    let score : J → BitString (m.1 + 1) → ℝ := fun _ u => if u ≠ s then 1 else 0
    have hscore : ∀ (j : J) (u : BitString (m.1 + 1)),
        u ∈ (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1))).support →
          score j u ∈ Set.Icc 0 1 := by
      intro _ u _
      dsimp only [score]
      split_ifs <;> norm_num
    have hmean_bound :
        (∑ j : J, ∑ u : BitString (m.1 + 1),
          (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u) ≤
        (18 / 40 : ℝ) * (J.card : ℝ) := by
      have hpt : ∀ j : J,
          (∑ u : BitString (m.1 + 1),
            (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u) ≤
          min 1 (∑ s' ∈ L'.erase s, pairWeight (prefixBits m.2 (E j.1)) (s + s')) := by
        intro j
        have hEq_prob :
            (∑ u : BitString (m.1 + 1),
              (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u) =
            ((nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1))).toOuterMeasure
              {u | u ≠ s}).toReal := by
          rw [Probability.PMF.toOuterMeasure_apply_toReal]
          refine Finset.sum_congr rfl fun u _ => ?_
          dsimp only [score]
          by_cases hu : u ≠ s <;> simp [hu]
        rw [hEq_prob]
        have hSj : prefixBits m.2 (S j.1) = s := (mem_hitIndices_iff m.2 S s j.1).mp j.2
        have hTj : prefixBits m.2 (T j.1) = s + prefixBits m.2 (E j.1) := by
          rw [← hSj]; exact prefixBits_add m.2 (S j.1) (E j.1)
        rw [hTj]
        exact nearestMatchPMF_ne_le L' hL'ne hsL' (prefixBits m.2 (E j.1))
      let Bsmall := (L'.erase s).filter fun s' => hammingWeight (s + s') ≤ 19
      let Blarge := (L'.erase s).filter fun s' => 20 ≤ hammingWeight (s + s')
      let A := Bsmall.image fun s' => s + s'
      have hA_mem : A ∈ (smallWeightUniv m.1).powerset.filter (fun A => A.card ≤ 2 * cap) := by
        rw [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_⟩
        · intro u hu
          rcases Finset.mem_image.mp hu with ⟨s', hs', rfl⟩
          rw [Finset.mem_filter, Finset.mem_erase] at hs'
          rw [mem_smallWeightUniv_iff]
          refine ⟨?_, hs'.2⟩
          have hne0 : s + s' ≠ 0 := by
            intro h
            apply hs'.1.1
            funext i
            have hi := congrFun h i
            simp only [Pi.add_apply, Bool.add_eq_xor, Pi.zero_apply, Bool.zero_eq_false] at hi
            cases h1 : s i <;> cases h2 : s' i <;> simp [h1, h2] at hi ⊢
          have hex : ∃ i, (s + s') i = true := by
            by_contra hall
            push Not at hall
            apply hne0
            funext i
            cases h : (s + s') i
            · rfl
            · exact absurd h (hall i)
          rcases hex with ⟨i, hi⟩
          rw [← card_supportFinset_eq_hammingWeight]
          exact Finset.card_pos.mpr ⟨i, (mem_supportFinset (s + s') i).mpr hi⟩
        · calc
            A.card ≤ Bsmall.card := Finset.card_image_le
            _ ≤ (L'.erase s).card := Finset.card_filter_le _ _
            _ ≤ L'.card := Finset.card_erase_le
            _ ≤ 2 * cap := hL'card
      have hsplit_er : ∀ j : J,
          min 1 (∑ s' ∈ L'.erase s, pairWeight (prefixBits m.2 (E j.1)) (s + s')) ≤
            min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j.1)) u) +
            ∑ s' ∈ Blarge, pairWeight (prefixBits m.2 (E j.1)) (s + s') := by
        intro j
        have hdisj : Disjoint Bsmall Blarge :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hunion : L'.erase s = Bsmall ∪ Blarge := by
          ext s'
          simp only [Bsmall, Blarge, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro h; by_cases hle : hammingWeight (s + s') ≤ 19
            · exact Or.inl ⟨h, hle⟩
            · exact Or.inr ⟨h, by omega⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hsum_split :
            (∑ s' ∈ L'.erase s, pairWeight (prefixBits m.2 (E j.1)) (s + s')) =
            (∑ u ∈ A, pairWeight (prefixBits m.2 (E j.1)) u) +
            (∑ s' ∈ Blarge, pairWeight (prefixBits m.2 (E j.1)) (s + s')) := by
          rw [hunion, Finset.sum_union hdisj]
          congr 1
          refine (Finset.sum_image ?_).symm
          intro a _ b _ hab
          funext i
          have hi := congrFun hab i
          simp only [Pi.add_apply, Bool.add_eq_xor] at hi
          cases h1 : s i <;> cases h2 : a i <;> cases h3 : b i <;> simp [h1, h2, h3] at hi ⊢
        rw [hsum_split]
        have hY : 0 ≤ ∑ s' ∈ Blarge, pairWeight (prefixBits m.2 (E j.1)) (s + s') :=
          Finset.sum_nonneg fun _ _ => pairWeight_nonneg _ _
        rcases le_total 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j.1)) u) with h1 | h1
        · rw [min_eq_left h1]
          exact (min_le_left _ _).trans (by linarith)
        · rw [min_eq_right h1]
          exact min_le_right _ _
      have hG2 := hGoodG2.sum_le m hs hA_mem
      have hG3_sum :
          (∑ s' ∈ Blarge, ∑ j ∈ J, pairWeight (prefixBits m.2 (E j)) (s + s')) ≤
            (1 / 40 : ℝ) * (J.card : ℝ) := by
        have hBlarge_card : (Blarge.card : ℝ) ≤ 4 / θ := by
          have hnat : Blarge.card ≤ 2 * cap :=
            ((Finset.card_filter_le _ _).trans Finset.card_erase_le).trans hL'card
          have hreal : (Blarge.card : ℝ) ≤ 2 * (cap : ℝ) := by exact_mod_cast hnat
          have hcap_le : (cap : ℝ) ≤ 2 / θ := Nat.floor_le (by positivity)
          have h2 : 2 * (2 / θ) = 4 / θ := by ring
          linarith
        calc
          _ ≤ ∑ _s' ∈ Blarge, (θ / 160 : ℝ) * (J.card : ℝ) := by
              refine Finset.sum_le_sum fun s' hs' => ?_
              exact hGoodG3.sum_le m hs (Finset.mem_filter.mp hs').2
          _ = (Blarge.card : ℝ) * ((θ / 160 : ℝ) * (J.card : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (4 / θ) * ((θ / 160 : ℝ) * (J.card : ℝ)) :=
              mul_le_mul_of_nonneg_right hBlarge_card (by positivity)
          _ = (1 / 40 : ℝ) * (J.card : ℝ) := by field_simp; ring
      calc
        (∑ j : J, ∑ u : BitString (m.1 + 1),
          (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u)
            ≤ ∑ j : J, (min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j.1)) u) +
                ∑ s' ∈ Blarge, pairWeight (prefixBits m.2 (E j.1)) (s + s')) :=
              Finset.sum_le_sum fun j _ => (hpt j).trans (hsplit_er j)
        _ = (∑ j ∈ J, min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)) +
              (∑ s' ∈ Blarge, ∑ j ∈ J, pairWeight (prefixBits m.2 (E j)) (s + s')) := by
              rw [Finset.sum_add_distrib,
                Finset.sum_coe_sort J
                  (fun j => min 1 (∑ u ∈ A, pairWeight (prefixBits m.2 (E j)) u)),
                Finset.sum_coe_sort J
                  (fun j => ∑ s' ∈ Blarge, pairWeight (prefixBits m.2 (E j)) (s + s')),
                Finset.sum_comm]
        _ ≤ (17 / 40 : ℝ) * (J.card : ℝ) + (1 / 40 : ℝ) * (J.card : ℝ) := add_le_add hG2 hG3_sum
        _ = (18 / 40 : ℝ) * (J.card : ℝ) := by ring
    have hsub_ev :
        {matched : Fin k → BitString (m.1 + 1) |
          matched ∈ μMatch.support ∧
          s ∉ selectTopCapFinset L'
            (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap} ⊆
        (fun matched (j : J) => matched j.1) ⁻¹'
          {ω : J → BitString (m.1 + 1) |
            (∑ j : J, ∑ u : BitString (m.1 + 1),
              (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u) +
              (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤ ∑ j : J, score j (ω j)} := by
      intro matched ⟨hsupp, hnot⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq]
      have htotal :
          ∑ u ∈ L', (Finset.univ.filter fun j : Fin k => matched j = u).card = k := by
        have hmap_in : ∀ j : Fin k, matched j ∈ L' := by
          intro j
          have hj := (Probability.PMF.mem_support_pi_iff _ matched).mp hsupp j
          exact mem_support_nearestMatchPMF L' hL'ne _ _ hj
        have hfib := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin k)))
          (t := L') (f := matched) (fun j _ => hmap_in j)
        simpa [Finset.card_univ, Fintype.card_fin] using hfib.symm
      have hcnt_lt : ((Finset.univ.filter fun j : Fin k => matched j = s).card : ℝ) <
          (1 / 2 : ℝ) * θ * k := by
        by_contra hge
        push Not at hge
        exact hnot (mem_selectTopCapFinset_of_heavy_count hk_pos htotal hθ0 hsL' hge)
      have hJ_eq_le : (J.filter fun j => matched j = s).card ≤
          (Finset.univ.filter fun j : Fin k => matched j = s).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ J))
      have hJ_split :
          (J.filter fun j => matched j = s).card + (J.filter fun j => matched j ≠ s).card =
            J.card := by
        simpa [ne_eq] using Finset.card_filter_add_card_filter_not (s := J) (fun j => matched j = s)
      have hne_ge :
          (19 / 40 : ℝ) * (J.card : ℝ) ≤ ((J.filter fun j => matched j ≠ s).card : ℝ) := by
        have h21 : (1 / 2 : ℝ) * θ * k ≤ (21 / 40 : ℝ) * (J.card : ℝ) := by nlinarith
        have hreal_split :
            ((J.filter fun j => matched j = s).card : ℝ) +
              ((J.filter fun j => matched j ≠ s).card : ℝ) = (J.card : ℝ) := by
          exact_mod_cast hJ_split
        have hreal_le : ((J.filter fun j => matched j = s).card : ℝ) ≤
            ((Finset.univ.filter fun j : Fin k => matched j = s).card : ℝ) := by
          exact_mod_cast hJ_eq_le
        linarith
      have hscore_eq : (∑ j : J, score j (matched j.1)) =
          ((J.filter fun j => matched j ≠ s).card : ℝ) := by
        rw [Finset.sum_coe_sort J (fun j => if matched j ≠ s then (1 : ℝ) else 0),
          Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      rw [hscore_eq, Fintype.card_coe]
      linarith
    have hEq_inter :
        μMatch.toOuterMeasure
          {matched : Fin k → BitString (m.1 + 1) |
            s ∉ selectTopCapFinset L'
              (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap} =
        μMatch.toOuterMeasure
          {matched : Fin k → BitString (m.1 + 1) |
            matched ∈ μMatch.support ∧
            s ∉ selectTopCapFinset L'
              (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap} := by
      refine μMatch.toOuterMeasure_apply_eq_of_inter_support_eq ?_
      ext matched
      simp [and_comm, and_left_comm]
    have hhoeff := Probability.PMF.pi_sum_ge_mean_add_card_mul
      (fun j : J => nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1))) score hscore
      (by norm_num : (0 : ℝ) ≤ 1 / 40)
    have hprob :
        (μMatch.toOuterMeasure
          {matched : Fin k → BitString (m.1 + 1) |
            s ∉ selectTopCapFinset L'
              (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap}).toReal ≤
        Real.exp (-2 * (Fintype.card J : ℝ) * (1 / 40 : ℝ) ^ 2) := by
      rw [hEq_inter]
      calc
        _ ≤ (μMatch.toOuterMeasure
              ((fun matched (j : J) => matched j.1) ⁻¹'
                {ω : J → BitString (m.1 + 1) |
                  (∑ j : J, ∑ u : BitString (m.1 + 1),
                    (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u) +
                    (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤ ∑ j : J, score j (ω j)})).toReal :=
            ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
              (MeasureTheory.measure_mono hsub_ev)
        _ = ((Probability.PMF.pi fun j : J =>
                nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1))).toOuterMeasure
              {ω : J → BitString (m.1 + 1) |
                (∑ j : J, ∑ u : BitString (m.1 + 1),
                  (nearestMatchPMF L' hL'ne (prefixBits m.2 (T j.1)) u).toReal * score j u) +
                  (Fintype.card J : ℝ) * (1 / 40 : ℝ) ≤ ∑ j : J, score j (ω j)}).toReal := by
            rw [← pi_map_restrict_finset
              (fun j : Fin k => nearestMatchPMF L' hL'ne (prefixBits m.2 (T j))) J,
              toOuterMeasure_map_apply_toReal]
        _ ≤ Real.exp (-2 * (Fintype.card J : ℝ) * (1 / 40 : ℝ) ^ 2) := hhoeff
    refine hprob.trans (Real.exp_le_exp.mpr ?_)
    rw [Fintype.card_coe]
    linarith
  have hsum :
      (μMatch.toOuterMeasure
        ((fun matched : Fin k → BitString (m.1 + 1) =>
            selectTopCapFinset L'
              (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card) cap) ⁻¹'
          {L_next | ¬(heavySet (prefixMarginal p₀ m.2) θ ⊆ L_next)})).toReal ≤
      (1 / θ) * Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) := by
    calc
      _ ≤ (μMatch.toOuterMeasure
            (⋃ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
              {matched : Fin k → BitString (m.1 + 1) |
                s ∉ selectTopCapFinset L'
                  (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card)
                  cap})).toReal :=
          ENNReal.toReal_mono (Probability.PMF.toOuterMeasure_ne_top _ _)
            (MeasureTheory.measure_mono hcov)
      _ ≤ ∑ s ∈ heavySet (prefixMarginal p₀ m.2) θ,
            (μMatch.toOuterMeasure
              {matched : Fin k → BitString (m.1 + 1) |
                s ∉ selectTopCapFinset L'
                  (fun u => (Finset.univ.filter fun j : Fin k => matched j = u).card)
                  cap}).toReal :=
          toOuterMeasure_biUnion_finset_toReal_le _ _ _
      _ ≤ ∑ _s ∈ heavySet (prefixMarginal p₀ m.2) θ,
            Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) :=
          Finset.sum_le_sum fun s hs => hsingle s hs
      _ = ((heavySet (prefixMarginal p₀ m.2) θ).card : ℝ) *
            Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (1 / θ) * Real.exp (-(((39 / 40 : ℝ) * θ * k) / 800)) :=
          mul_le_mul_of_nonneg_right (card_heavySet_le _ hθ0) (Real.exp_pos _).le
  refine hsum.trans ?_
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 6 * n)]
  have hmain := n_mul_inv_theta_mul_exp_le hn hθ0 hθ1 hδ0 hδ1
    (A := ((39 / 40 : ℝ) * θ * k) / 800) (by
      have hk_ge := errorRectSampleCount_ge hn θ δ
      have hkt : 200000 * Real.log ((n : ℝ) / δ) / θ ≤ (k : ℝ) * θ := by
        have hmul := mul_le_mul_of_nonneg_right hk_ge hθ0.le
        have heq : 200000 * Real.log ((n : ℝ) / δ) / θ ^ 2 * θ =
            200000 * Real.log ((n : ℝ) / δ) / θ := by field_simp
        linarith
      have hL0 : 0 ≤ Real.log ((n : ℝ) / δ) / θ :=
        div_nonneg (by linarith [log_n_div_delta_gt_half hn hδ0 hδ1]) hθ0.le
      have heq1 : ((39 / 40 : ℝ) * (200000 * Real.log ((n : ℝ) / δ) / θ)) / 800 =
          (39 * 200000 / 32000 : ℝ) * (Real.log ((n : ℝ) / δ) / θ) := by ring
      have heq2 : 10 * Real.log ((n : ℝ) / δ) / θ =
          10 * (Real.log ((n : ℝ) / δ) / θ) := by ring
      nlinarith)
  nlinarith

private theorem iter_fail_prob_le_of_Good {n : ℕ} (hn : 2 ≤ n) (p₀ : PMF (BitString n))
    {θ δ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {S E : Fin (errorRectSampleCount n θ δ) → BitString n}
    (hGoodS : GoodS n p₀ θ (errorRectSampleCount n θ δ) S)
    (hGoodG2 : GoodG2 n p₀ θ (errorRectSampleCount n θ δ) S E)
    (hGoodG3 : GoodG3 n p₀ θ (errorRectSampleCount n θ δ) S E) :
    ∀ (m : ℕ) (hm : m ≤ n),
      ((errorRectIterPMF (fun j => S j + E j) (Nat.floor (2 / θ)) m hm).toOuterMeasure
        {L_m | ¬(heavySet (prefixMarginal p₀ hm) θ ⊆ L_m)}).toReal ≤
      (m : ℝ) * (δ / (6 * (n : ℝ))) := by
  intro m hm
  have hcap1 : 1 ≤ Nat.floor (2 / θ) :=
    Nat.le_floor (by rw [le_div_iff₀ hθ0]; push_cast; linarith)
  induction m with
  | zero =>
      have hzero :
          (errorRectIterPMF (fun j => S j + E j) (Nat.floor (2 / θ)) 0 hm).toOuterMeasure
            {L_0 | ¬(heavySet (prefixMarginal p₀ hm) θ ⊆ L_0)} = 0 := by
        rw [errorRectIterPMF_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
        intro L hsupp hnot
        rw [PMF.mem_support_pure_iff] at hsupp
        subst hsupp
        apply hnot
        intro s _
        rw [Subsingleton.elim s Fin.elim0]
        exact Finset.mem_singleton_self _
      simp [hzero]
  | succ m ih =>
      have hm' : m ≤ n := Nat.le_of_succ_le hm
      rw [errorRectIterPMF_succ]
      have hbind := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
        (errorRectIterPMF (fun j => S j + E j) (Nat.floor (2 / θ)) m hm')
        (fun L_m => errorRectStepPMF hm (fun j => S j + E j) (Nat.floor (2 / θ)) L_m)
        {L_m | heavySet (prefixMarginal p₀ hm') θ ⊆ L_m}
        {L_next | ¬(heavySet (prefixMarginal p₀ hm) θ ⊆ L_next)}
        (by positivity : (0 : ℝ) ≤ δ / (6 * (n : ℝ)))
        (fun L_m hsupp hsub => by
          have hL := errorRectIterPMF_support _ hcap1 m hm' hsupp
          exact step_fail_prob_le_of_Good hn p₀ hθ0 hθ1 hδ0 hδ1 hGoodS hGoodG2 hGoodG3
            ⟨m, hm⟩ hL.1 hL.2 hsub)
      have hih := ih hm'
      have hcompl :
          ({L_m | heavySet (prefixMarginal p₀ hm') θ ⊆ L_m} : Set (Finset (BitString m)))ᶜ =
          {L_m | ¬(heavySet (prefixMarginal p₀ hm') θ ⊆ L_m)} := rfl
      rw [hcompl] at hbind
      push_cast
      linarith

/-! ### Theorem 1 (`\label{T noise1}`, `main.tex:159-171`) -/

/-- The output of `errorRectificationPMF` structurally satisfies `|L| ≤ ⌊2 / θ⌋` on its entire
support for all `θ ∈ (0, 1]`. -/
theorem errorRectificationPMF_card_le {n k : ℕ} (T : Fin k → BitString n) {θ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) {L : Finset (BitString n)}
    (hsupp : L ∈ (errorRectificationPMF T θ).support) :
    L.card ≤ Nat.floor (2 / θ) := by
  have hcap1 : 1 ≤ Nat.floor (2 / θ) :=
    Nat.le_floor (by rw [le_div_iff₀ hθ0]; push_cast; linarith)
  rw [errorRectificationPMF_eq_iter] at hsupp
  exact (errorRectIterPMF_support T hcap1 n le_rfl hsupp).2

/-- **Theorem 1 (`\label{T noise1}`, `main.tex:159-171`)**:
For any distribution `p₀` on `{0, 1}ⁿ`, `(θ, δ) ∈ (0, 1] × (0, 1)`, and independent bit-flip rate
`η ∈ [0, θ / 10]`, running `errorRectificationPMF` on `k = errorRectSampleCount n θ δ` noisy
samples from `p_η` produces a set `L` satisfying `H = {s | p₀(s) ≥ θ} ⊆ L` and `|L| ≤ ⌊2 / θ⌋`
with probability at least `1 - δ`.

Combined with `errorRectSampleCount_le`, `errorRectRunM_time_le`, and `errorRectPeakSpace_le`,
this gives sample complexity `O(log(n / δ) / θ²)`, time complexity `Õ(n² log(n / δ) / θ³)`,
and space complexity `O(n log(n / δ) / θ²)`. -/
theorem noisy_qfs_error_rectification {n : ℕ} (p₀ : PMF (BitString n))
    {θ δ η : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hη0 : 0 ≤ η) (hη : η ≤ θ / 10) :
    have hη1 : η ≤ 1 := by linarith
    1 - δ ≤
      (((Probability.PMF.iid (bitFlipNoiseDist p₀ η hη0 hη1)
          (errorRectSampleCount n θ δ)).bind
        fun T => errorRectificationPMF T θ).toOuterMeasure
        {L | heavySet p₀ θ ⊆ L ∧ L.card ≤ Nat.floor (2 / θ)}).toReal := by
  intro hη1
  let k := errorRectSampleCount n θ δ
  let cap := Nat.floor (2 / θ)
  let μ := (Probability.PMF.iid (bitFlipNoiseDist p₀ η hη0 hη1) k).bind
    fun T => errorRectificationPMF T θ
  have hcap2 : 2 ≤ cap := Nat.le_floor (by rw [le_div_iff₀ hθ0]; push_cast; linarith)
  have hcompl_fail :
      1 - (μ.toOuterMeasure {L | ¬(heavySet p₀ θ ⊆ L ∧ L.card ≤ cap)}).toReal =
        (μ.toOuterMeasure {L | heavySet p₀ θ ⊆ L ∧ L.card ≤ cap}).toReal := by
    have h := Probability.PMF.toOuterMeasure_toReal_add_compl μ
      {L | heavySet p₀ θ ⊆ L ∧ L.card ≤ cap}
    change (μ.toOuterMeasure {L | heavySet p₀ θ ⊆ L ∧ L.card ≤ cap}).toReal +
      (μ.toOuterMeasure {L | ¬(heavySet p₀ θ ⊆ L ∧ L.card ≤ cap)}).toReal = 1 at h
    linarith
  change 1 - δ ≤ (μ.toOuterMeasure {L | heavySet p₀ θ ⊆ L ∧ L.card ≤ cap}).toReal
  rw [← hcompl_fail]
  suffices hfail : (μ.toOuterMeasure {L | ¬(heavySet p₀ θ ⊆ L ∧ L.card ≤ cap)}).toReal ≤ δ by
    linarith
  have hcard_always :
      μ.toOuterMeasure {L | ¬(heavySet p₀ θ ⊆ L ∧ L.card ≤ cap)} =
        μ.toOuterMeasure {L | ¬(heavySet p₀ θ ⊆ L)} := by
    refine μ.toOuterMeasure_apply_eq_of_inter_support_eq ?_
    ext L
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnot, hsupp⟩
      refine ⟨fun hsub => hnot ⟨hsub, ?_⟩, hsupp⟩
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨T, _, hLT⟩
      exact errorRectificationPMF_card_le T hθ0 hθ1 hLT
    · rintro ⟨hnot, hsupp⟩
      exact ⟨fun h => hnot h.1, hsupp⟩
  rw [hcard_always]
  by_cases hn : n ≤ 1
  · have hzero : μ.toOuterMeasure {L | ¬(heavySet p₀ θ ⊆ L)} = 0 := by
      rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
      intro L hsupp hnot
      rw [PMF.mem_support_bind_iff] at hsupp
      rcases hsupp with ⟨T, _, hLT⟩
      rw [errorRectificationPMF_eq_iter] at hLT
      have huniv := errorRectIterPMF_eq_univ_of_le_one hn T hcap2 hLT
      rw [huniv] at hnot
      exact hnot (Finset.subset_univ _)
    rw [hzero, ENNReal.toReal_zero]
    exact hδ0.le
  · have hn2 : 2 ≤ n := by omega
    have hμ_eq : μ =
        (Probability.PMF.iid p₀ k).bind fun S =>
          (Probability.PMF.iid (bitFlipVec n η hη0 hη1) k).bind fun E =>
            errorRectificationPMF (fun j => S j + E j) θ := by
      simp only [μ, iid_bitFlipNoiseDist_eq_bind, PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [hμ_eq]
    have houter := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
      (Probability.PMF.iid p₀ k)
      (fun S => (Probability.PMF.iid (bitFlipVec n η hη0 hη1) k).bind fun E =>
        errorRectificationPMF (fun j => S j + E j) θ)
      {S | GoodS n p₀ θ k S}
      {L | ¬(heavySet p₀ θ ⊆ L)}
      (by positivity : (0 : ℝ) ≤ δ / 2)
      (fun S _ hGoodS => by
        have hinner := Probability.PMF.toOuterMeasure_bind_failure_toReal_le
          (Probability.PMF.iid (bitFlipVec n η hη0 hη1) k)
          (fun E => errorRectificationPMF (fun j => S j + E j) θ)
          {E | GoodG2 n p₀ θ k S E ∧ GoodG3 n p₀ θ k S E}
          {L | ¬(heavySet p₀ θ ⊆ L)}
          (by positivity : (0 : ℝ) ≤ δ / 6)
          (fun E _ ⟨hG2, hG3⟩ => by
            have hiter := iter_fail_prob_le_of_Good hn2 p₀ hθ0 hθ1 hδ0 hδ1 hGoodS hG2 hG3 n le_rfl
            rw [prefixMarginal_refl] at hiter
            have hn_ne : (n : ℝ) ≠ 0 := by positivity
            have hsimp : (n : ℝ) * (δ / (6 * (n : ℝ))) = δ / 6 := by field_simp
            rw [errorRectificationPMF_eq_iter]
            linarith)
        have hG23 :
            ((Probability.PMF.iid (bitFlipVec n η hη0 hη1) k).toOuterMeasure
              ({E | GoodG2 n p₀ θ k S E ∧ GoodG3 n p₀ θ k S E}ᶜ)).toReal ≤ δ / 3 := by
          have hsub : ({E | GoodG2 n p₀ θ k S E ∧ GoodG3 n p₀ θ k S E}ᶜ :
              Set (Fin k → BitString n)) ⊆
              {E | ¬GoodG2 n p₀ θ k S E} ∪ {E | ¬GoodG3 n p₀ θ k S E} := by
            intro E hE
            simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or] at hE
            exact hE
          let μE := Probability.PMF.iid (bitFlipVec n η hη0 hη1) k
          have hle_enn :
              μE.toOuterMeasure ({E | GoodG2 n p₀ θ k S E ∧ GoodG3 n p₀ θ k S E}ᶜ) ≤
                μE.toOuterMeasure {E | ¬GoodG2 n p₀ θ k S E} +
                  μE.toOuterMeasure {E | ¬GoodG3 n p₀ θ k S E} :=
            (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
          have hle :
              (μE.toOuterMeasure ({E | GoodG2 n p₀ θ k S E ∧ GoodG3 n p₀ θ k S E}ᶜ)).toReal ≤
                (μE.toOuterMeasure {E | ¬GoodG2 n p₀ θ k S E}).toReal +
                  (μE.toOuterMeasure {E | ¬GoodG3 n p₀ θ k S E}).toReal :=
            ENNReal.toReal_le_add hle_enn
              (Probability.PMF.toOuterMeasure_ne_top μE {E | ¬GoodG2 n p₀ θ k S E})
              (Probability.PMF.toOuterMeasure_ne_top μE {E | ¬GoodG3 n p₀ θ k S E})
          have h2 := prob_not_GoodG2_le hn2 p₀ hθ0 hθ1 hδ0 hδ1 hη0 hη S hGoodS
          have h3 := prob_not_GoodG3_le hn2 p₀ hθ0 hθ1 hδ0 hδ1 hη0 hη S hGoodS
          linarith
        linarith)
    have hG1 := prob_not_GoodS_le hn2 p₀ hθ0 hθ1 hδ0 hδ1
    have hcomplS : ({S | GoodS n p₀ θ k S} : Set (Fin k → BitString n))ᶜ =
        {S | ¬GoodS n p₀ θ k S} := rfl
    rw [hcomplS] at houter
    linarith

end Papers.arxiv_2411_09210
