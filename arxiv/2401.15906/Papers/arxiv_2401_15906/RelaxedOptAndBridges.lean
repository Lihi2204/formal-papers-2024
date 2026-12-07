module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   Prajjwal Gupta, Aditya Vikram Singh, Novoneel Chakraborty, Abhay Sharma, "Mean Estimation
   with User-Level Privacy for Spatio-Temporal IoT Datasets", arXiv:2401.15906 (v7),
   https://arxiv.org/abs/2401.15906. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Combinatorial.BinPacking.Multiplicity
public import Papers.arxiv_2401_15906.FaithfulnessAndRefutations

import Mathlib.Tactic.FinCases

/-!
# Relaxed OPT-Array-Averaging, Bin-Packing Bridges, and Scaling Characterizations

This sibling leaf module supplements `Grouping.lean`, `Scaling.lean`, and `OptArrayAveraging.lean`
while keeping every file well below the 1,500-line limit:
- `bestFit_full_prefix_split`: exact prefix-split invariant of Algorithm 2 (`alg.tex:24`), showing
  every user before the first `< mUB` threshold occupies bin `s` exclusively (`length = mUB`), while
  all remaining users occupy bins `≥ t`.
- `isListBinPacking_wrapAroundArrays` and `isListBinPacking_bestFitArrays`: canonical
  `Optimization.IsListBinPacking` (`PaperLib.Optimization.BinPacking.Multiplicity`) bridges.
- `setOf_isUbOptimLevy_sampleScaledCounts_eq` and `setOf_isUbOptimLevy_userScaledCounts_eq`:
  full `arg max` set-image characterizations under sample and user scaling (`results.tex:115, 219`).
- `bestFitArrays_length_eq_zero_db`: exact data-independence of `bestFitArrays` fill lengths.
- `optArrayAvgRelaxedThreshold`, `optArrayAvgRelaxedMechanism`, and
  `isUserLevelDP_optArrayAvgRelaxedMechanism`: relaxed `OPT-Array-Averaging` integer threshold
  and DP mechanism (`opt-array-av.tex:30-35`).
- `not_optArrayAvg_step_ii_of_int_q` and `not_optArrayAvg_step_ii_nat_of_int_q`: Case-2 refutations
  of Step `(ii)` (`opt-array-av.tex:60-64`) even when `q = ∑ m_ℓ / m^★` is integral.
-/

@[expose] public section

namespace Papers.arxiv_2401_15906

open MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators

section PrivateUnfoldingHelpers

private lemma bestFitCandidates_eq {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L) :
    bestFitCandidates mUB r bins = Finset.univ.filter fun i ↦ r ≤ mUB - (bins i).length := rfl

private lemma bestFitChooseIdx_eq {L : ℕ} (mUB r : ℕ) (bins : Fin L → BinArray L)
    (hc : (bestFitCandidates mUB r bins).Nonempty) :
    bestFitChooseIdx mUB r bins hc =
      let cands := bestFitCandidates mUB r bins
      (cands.filter fun i ↦ (bins i).length = cands.sup' hc fun i ↦ (bins i).length).min'
        (let ⟨i, hi, hm⟩ := Finset.exists_mem_eq_sup' hc fun i ↦ (bins i).length
         ⟨i, Finset.mem_filter.mpr ⟨hi, hm.symm⟩⟩) := rfl

private lemma bestFitNonEmptyFinset_eq_filter {L : ℕ} {m : Fin L → ℕ}
    (D : UserDatabase m) (mUB : ℕ) :
    bestFitNonEmptyFinset D mUB =
      Finset.univ.filter fun i ↦ 0 < (bestFitFinalBins D mUB i).length := rfl

end PrivateUnfoldingHelpers

section GroupingBinPackingAndSplit

private lemma bestFitBinsPrefix_succ_eq_local {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    (mUB : ℕ) {t : ℕ} (ht_lt : t < L) :
    bestFitBinsPrefix D mUB (t + 1) = bestFitStep mUB (bestFitBinsPrefix D mUB t)
      (clippedUserEntries D mUB (sortedUserPerm m ⟨t, ht_lt⟩)) := by
  have hget : (List.finRange L)[t]? = some ⟨t, ht_lt⟩ := by
    rw [List.getElem?_eq_getElem (by simp [ht_lt])]; simp
  have htake : (List.finRange L).take (t + 1) = (List.finRange L).take t ++ [⟨t, ht_lt⟩] := by
    rw [List.take_add_one, hget]; rfl
  change (((List.finRange L).take (t + 1)).map _).foldl _ _ = _
  rw [htake, List.map_append, List.foldl_append]; rfl

private lemma list_forall₂_append_local {α : Type*} {R : α → α → Prop} {l₁ l₂ m₁ m₂ : List α}
    (hl : List.Forall₂ R l₁ l₂) (hm : List.Forall₂ R m₁ m₂) :
    List.Forall₂ R (l₁ ++ m₁) (l₂ ++ m₂) := by
  induction hl with
  | nil => exact hm
  | cons ha _ ih => exact List.Forall₂.cons ha ih

private lemma list_perm_replicate_of_length_eq {α : Type*} (l : List α) (x : α)
    (h : ∀ y ∈ l, y = x) : l.Perm (List.replicate l.length x) := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha : a = x := h a List.mem_cons_self
    subst ha
    simpa [List.replicate_succ] using
      List.Perm.cons a (ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy))

/-- Prefix split characterization for `BestFit` (`alg.tex:24`): during the initial `t` sorted
users whose clipped sample counts satisfy `min (m (sortedUserPerm m s)) mUB = mUB` (and `0 < mUB`),
user `s` exclusively fills bin `s` (`length = mUB`), while all bins `i ≥ t` remain empty (`[]`).
Hence once the first user `ℓ⋆` with `m (sortedUserPerm m ℓ⋆) < mUB` is reached, all bins
`< ℓ⋆` are completely full (`mUB`) and every subsequent user `s ≥ ℓ⋆` is placed into bins `≥ ℓ⋆`. -/
theorem bestFit_full_prefix_split {L : ℕ} {m : Fin L → ℕ} (hm : ∀ ℓ, 0 < m ℓ)
    (D : UserDatabase m) {mUB : ℕ} (hmUB : 0 < mUB) (t : ℕ) (ht : t ≤ L)
    (hfull : ∀ s : Fin L, s.1 < t → min (m (sortedUserPerm m s)) mUB = mUB) :
    (∀ i : Fin L, i.1 < t →
      (bestFitFinalBins D mUB i).length = mUB ∧
      ∀ e ∈ bestFitFinalBins D mUB i, e.user = sortedUserPerm m i) ∧
    (∀ i : Fin L, t ≤ i.1 →
      ∀ e ∈ bestFitFinalBins D mUB i,
        ∃ s : Fin L, t ≤ s.1 ∧ e.user = sortedUserPerm m s) := by
  have hprefix : ∀ u ≤ L,
      (∀ i : Fin L, i.1 < min u t →
        (bestFitBinsPrefix D mUB u i).length = mUB ∧
        ∀ e ∈ bestFitBinsPrefix D mUB u i, e.user = sortedUserPerm m i) ∧
      (∀ i : Fin L, min u t ≤ i.1 → bestFitBinsPrefix D mUB u i = [] ∨
        (u > min u t ∧ ∀ e ∈ bestFitBinsPrefix D mUB u i,
          ∃ s : Fin L, t ≤ s.1 ∧ e.user = sortedUserPerm m s)) := by
    intro u hu
    induction u with
    | zero =>
      refine ⟨fun i hi ↦ by simp at hi, fun i _ ↦ Or.inl (by rw [bestFitBinsPrefix_zero])⟩
    | succ u ih =>
      have hu_lt : u < L := by omega
      obtain ⟨ih_lt, ih_ge⟩ := ih (Nat.le_of_lt hu_lt)
      set xs := clippedUserEntries D mUB (sortedUserPerm m ⟨u, hu_lt⟩)
      have hxs_user : ∀ e ∈ xs, e.user = sortedUserPerm m ⟨u, hu_lt⟩ := fun e he ↦ by
        rcases List.mem_map.mp he with ⟨_, _, rfl⟩; rfl
      have hinv := bestFitBinsPrefix_inv D mUB (Nat.le_of_lt hu_lt)
      have hne_empty : (Finset.univ.filter fun i : Fin L ↦
          bestFitBinsPrefix D mUB u i = []).Nonempty :=
        Finset.card_pos.mp (by have := hinv.2; omega)
      have hxs_le : xs.length ≤ mUB := by
        rw [length_clippedUserEntries]; exact min_le_right _ _
      have hxs_pos : 0 < xs.length := by
        rw [length_clippedUserEntries]; exact lt_min (hm _) hmUB
      have hc : (bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u)).Nonempty := by
        obtain ⟨i₀, hi₀⟩ := hne_empty
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₀
        exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hi₀, hxs_le]⟩⟩
      set j := bestFitChooseIdx mUB xs.length (bestFitBinsPrefix D mUB u) hc
      have hstep : ∀ i : Fin L, bestFitBinsPrefix D mUB (u + 1) i =
          if i = j then bestFitBinsPrefix D mUB u j ++ xs else bestFitBinsPrefix D mUB u i := by
        intro i
        rw [bestFitBinsPrefix_succ_eq_local D mUB hu_lt]
        exact bestFitStep_eq_of_nonempty _ _ _ hc i
      have hj_best := Finset.min'_mem
        ((bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u)).filter fun i ↦
          (bestFitBinsPrefix D mUB u i).length =
            (bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u)).sup' hc
              fun i ↦ (bestFitBinsPrefix D mUB u i).length)
        (by
          obtain ⟨i, hi, himax⟩ := Finset.exists_mem_eq_sup' hc
            fun i ↦ (bestFitBinsPrefix D mUB u i).length
          exact ⟨i, Finset.mem_filter.mpr ⟨hi, himax.symm⟩⟩)
      have hj_cand : j ∈ bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u) :=
        (Finset.mem_filter.mp hj_best).1
      have hj_max_eq : (bestFitBinsPrefix D mUB u j).length =
          (bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u)).sup' hc
            (fun i ↦ (bestFitBinsPrefix D mUB u i).length) :=
        (Finset.mem_filter.mp hj_best).2
      have hj_fit : xs.length ≤ mUB - (bestFitBinsPrefix D mUB u j).length :=
        (Finset.mem_filter.mp hj_cand).2
      by_cases hut : u < t
      · have hmin_u : min u t = u := min_eq_left hut.le
        have hmin_succ : min (u + 1) t = u + 1 := min_eq_left hut
        have hxs_len : xs.length = mUB := by
          rw [length_clippedUserEntries]; exact hfull ⟨u, hu_lt⟩ hut
        have hj_empty : bestFitBinsPrefix D mUB u j = [] := by
          have hlen0 : (bestFitBinsPrefix D mUB u j).length = 0 := by omega
          exact List.length_eq_zero_iff.mp hlen0
        have hj_eq : j = ⟨u, hu_lt⟩ := by
          have hju_le : u ≤ j.1 := by
            by_contra hlt_j
            have hfull_j := (ih_lt j (by rw [hmin_u]; omega)).1
            rw [hj_empty, List.length_nil] at hfull_j
            omega
          have hu_empty : bestFitBinsPrefix D mUB u ⟨u, hu_lt⟩ = [] :=
            (ih_ge ⟨u, hu_lt⟩ (by rw [hmin_u])).resolve_right (fun ⟨hgt, _⟩ ↦ by omega)
          have hu_cand : (⟨u, hu_lt⟩ : Fin L) ∈
              bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hu_empty, hxs_le]⟩
          have hu_max : (bestFitBinsPrefix D mUB u ⟨u, hu_lt⟩).length =
              (bestFitCandidates mUB xs.length (bestFitBinsPrefix D mUB u)).sup' hc
                (fun i ↦ (bestFitBinsPrefix D mUB u i).length) := by
            rw [← hj_max_eq, hj_empty, hu_empty]
          have hj_le_u : j ≤ ⟨u, hu_lt⟩ :=
            Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨hu_cand, hu_max⟩)
          exact le_antisymm hj_le_u (Fin.mk_le_mk.mpr hju_le)
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ Or.inl ?_⟩
        · rw [hmin_succ] at hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | heq_i
          · have hij : i ≠ j := by rw [hj_eq]; exact Fin.ne_of_lt hi_lt
            rw [hstep i, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
            exact ih_lt i (by rw [hmin_u]; exact hi_lt)
          · have hi_eq : i = ⟨u, hu_lt⟩ := Fin.ext heq_i
            have hij : i = j := hi_eq.trans hj_eq.symm
            have hstep_i : bestFitBinsPrefix D mUB (u + 1) i =
                bestFitBinsPrefix D mUB u j ++ xs := by
              rw [hstep i, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
            rw [hstep_i, hj_empty, List.nil_append]
            refine ⟨hxs_len, fun e he ↦ ?_⟩
            rw [hi_eq]
            exact hxs_user e he
        · rw [hmin_succ] at hi
          have hij : i ≠ j := by
            rw [hj_eq]
            exact Fin.ne_of_gt (by simpa [Fin.lt_def] using hi)
          rw [hstep i, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          exact (ih_ge i (by rw [hmin_u]; omega)).resolve_right (fun ⟨hgt, _⟩ ↦ by omega)
      · have htu : t ≤ u := Nat.le_of_not_lt hut
        have hmin_u : min u t = t := min_eq_right htu
        have hmin_succ : min (u + 1) t = t := min_eq_right (by omega)
        have hjt : t ≤ j.1 := by
          by_contra hjt_lt
          have hjt_lt' : j.1 < t := Nat.lt_of_not_ge hjt_lt
          have hfull_j := (ih_lt j (by rw [hmin_u]; exact hjt_lt')).1
          have hle_j : (bestFitBinsPrefix D mUB u j).length + xs.length ≤ mUB := by omega
          rw [hfull_j] at hle_j
          omega
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ Or.inr ⟨by rw [hmin_succ]; omega, fun e he ↦ ?_⟩⟩
        · rw [hmin_succ] at hi
          have hij : i ≠ j := Fin.ne_of_val_ne (by omega)
          rw [hstep i, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
          exact ih_lt i (by rw [hmin_u]; exact hi)
        · rw [hstep i] at he
          split_ifs at he with hij
          · rw [List.mem_append] at he
            rcases he with he_old | he_new
            · subst hij
              rcases ih_ge j (by rw [hmin_u]; exact hjt) with hj_emp | ⟨_, hj_old⟩
              · rw [hj_emp] at he_old; simp at he_old
              · exact hj_old e he_old
            · exact ⟨⟨u, hu_lt⟩, htu, hxs_user e he_new⟩
          · rcases ih_ge i (by rw [hmin_u]; rw [hmin_succ] at hi; exact hi) with hi_emp | ⟨_,
            hi_old⟩
            · rw [hi_emp] at he; simp at he
            · exact hi_old e he
  rw [bestFitFinalBins_eq_prefix]
  obtain ⟨h1, h2⟩ := hprefix L le_rfl
  rw [min_eq_right ht] at h1 h2
  refine ⟨h1, fun i hi e he ↦ ?_⟩
  rcases h2 i hi with himp | ⟨_, hs⟩
  · rw [himp] at he; simp at he
  · exact hs e he

/-- Canonical `Optimization.IsListBinPacking` bridge (`PaperLib.Optimization.BinPacking`)
for `WrapAround` arrays: representing each slot as unit-weight `1`, the `K` arrays form a valid
`Optimization.IsListBinPacking mUB (List.replicate (K * mUB) 1) ...`. -/
theorem isListBinPacking_wrapAroundArrays {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    {mUB : ℕ} (hmUB : 0 < mUB) :
    let bins : List (List ℕ) :=
      (List.finRange (wrapAroundArrayCount m mUB)).map
        fun i ↦ (wrapAroundArrays D mUB i).map fun _ ↦ 1
    Optimization.IsListBinPacking mUB
      (List.replicate (wrapAroundArrayCount m mUB * mUB) 1) bins := by
  intro bins
  rw [Optimization.isListBinPacking_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    intro hnil
    have hlen : ((wrapAroundArrays D mUB i).map fun _ ↦ 1).length = 0 := by rw [hnil]; rfl
    rw [List.length_map, length_wrapAroundArrays D hmUB i] at hlen
    omega
  · intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    have hmap : ((wrapAroundArrays D mUB i).map fun _ ↦ 1) =
        List.replicate (wrapAroundArrays D mUB i).length 1 :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one, length_wrapAroundArrays D hmUB i]
  · have hlen_flat : bins.flatten.length = wrapAroundArrayCount m mUB * mUB := by
      rw [List.length_flatten]
      have hcongr : (bins.map List.length) =
          List.replicate (wrapAroundArrayCount m mUB) mUB := by
        refine List.ext_getElem (by simp [bins]) fun i hi _ ↦ ?_
        simp only [bins, List.getElem_map, List.getElem_finRange, List.getElem_replicate,
          List.length_map]
        exact length_wrapAroundArrays D hmUB ⟨i, by simpa [bins] using hi⟩
      rw [hcongr, List.sum_replicate, smul_eq_mul]
    rw [← hlen_flat]
    refine list_perm_replicate_of_length_eq bins.flatten 1 fun x hx ↦ ?_
    rw [List.mem_flatten] at hx
    rcases hx with ⟨b, hb, hx_b⟩
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hx_b with ⟨_, _, rfl⟩
    rfl

/-- Canonical `Optimization.IsListBinPacking` bridge (`PaperLib.Optimization.BinPacking`)
for `BestFit` arrays: representing each slot as unit-weight `1`, the `Kbar` non-empty arrays form
a valid `Optimization.IsListBinPacking mUB (List.replicate (clippedSampleSum m mUB) 1) ...`. -/
theorem isListBinPacking_bestFitArrays {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m)
    (mUB : ℕ) :
    let bins : List (List ℕ) :=
      (List.finRange (bestFitArrayCount D mUB)).map
        fun i ↦ (bestFitArrays D mUB i).map fun _ ↦ 1
    Optimization.IsListBinPacking mUB (List.replicate (clippedSampleSum m mUB) 1) bins := by
  intro bins
  rw [Optimization.isListBinPacking_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    intro hnil
    have hlen : ((bestFitArrays D mUB i).map fun _ ↦ 1).length = 0 := by rw [hnil]; rfl
    rw [List.length_map] at hlen
    have hpos := bestFitArrays_fill_pos D mUB i
    omega
  · intro b hb
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    have hmap : ((bestFitArrays D mUB i).map fun _ ↦ 1) =
        List.replicate (bestFitArrays D mUB i).length 1 :=
      List.ext_getElem (by simp) fun _ _ _ ↦ by simp
    rw [hmap, List.sum_replicate, smul_eq_mul, mul_one]
    exact bestFitArrays_fill_le D mUB i
  · have hlen_flat : bins.flatten.length = clippedSampleSum m mUB := by
      rw [List.length_flatten]
      have hsum_bins : (bins.map List.length).sum =
          ∑ i : Fin (bestFitArrayCount D mUB), (bestFitArrays D mUB i).length := by
        dsimp [bins]
        rw [List.map_map, ← Fin.sum_univ_def]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp
      have hsum_ne : ∑ i : Fin (bestFitArrayCount D mUB), (bestFitArrays D mUB i).length =
          ∑ i ∈ bestFitNonEmptyFinset D mUB, (bestFitFinalBins D mUB i).length :=
        Finset.sum_bij
          (fun (i : Fin (bestFitArrayCount D mUB)) _ ↦
            (bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i)
          (fun i _ ↦ Finset.orderEmbOfFin_mem _ _ i)
          (fun _ _ _ _ h ↦ (Finset.orderEmbOfFin _ _).injective h)
          (fun j hj ↦ ⟨((bestFitNonEmptyFinset D mUB).orderIsoOfFin
            (bestFitArrayCount_def D mUB).symm).symm ⟨j, hj⟩, Finset.mem_univ _,
            congrArg Subtype.val (((bestFitNonEmptyFinset D mUB).orderIsoOfFin
              (bestFitArrayCount_def D mUB).symm).apply_symm_apply ⟨j, hj⟩)⟩)
          (fun _ _ ↦ rfl)
      have hsum_all : ∑ i ∈ bestFitNonEmptyFinset D mUB, (bestFitFinalBins D mUB i).length =
          ∑ i : Fin L, (bestFitFinalBins D mUB i).length := by
        refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
        rw [bestFitNonEmptyFinset_eq_filter] at hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
        exact hi
      rw [hsum_bins, hsum_ne, hsum_all, sum_length_bestFitFinalBins D mUB]
    rw [← hlen_flat]
    refine list_perm_replicate_of_length_eq bins.flatten 1 fun x hx ↦ ?_
    rw [List.mem_flatten] at hx
    rcases hx with ⟨b, hb, hx_b⟩
    rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hx_b with ⟨_, _, rfl⟩
    rfl

end GroupingBinPackingAndSplit

section ScalingAndRelaxedOpt

/-- Exact `arg max` set-image characterization under sample scaling (`results.tex:115`): `{mUB'
| IsUbOptimLevy (sampleScaledCounts lam m) mUB'} =
(fun k ↦ lam * k) '' {mUB | IsUbOptimLevy m mUB}`. -/
theorem setOf_isUbOptimLevy_sampleScaledCounts_eq {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {lam : ℕ} (hlam : 0 < lam) :
    {mUB' : ℕ | IsUbOptimLevy (sampleScaledCounts lam m) mUB'} =
      (fun k : ℕ ↦ lam * k) '' {mUB : ℕ | IsUbOptimLevy m mUB} := by
  ext mUB'
  simp only [Set.mem_image]
  change IsUbOptimLevy (sampleScaledCounts lam m) mUB' ↔
    ∃ x : ℕ, IsUbOptimLevy m x ∧ lam * x = mUB'
  rw [isUbOptimLevy_sampleScaledCounts_iff hL hm hlam mUB']
  exact ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.symm⟩, fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, heq.symm⟩⟩

/-- Exact `arg max` set characterization under user scaling (`results.tex:219`): `{mUB' |
IsUbOptimLevy (userScaledCounts lam m) mUB'} =
{mUB | IsUbOptimLevy m mUB}`. -/
theorem setOf_isUbOptimLevy_userScaledCounts_eq {L : ℕ} (hL : 0 < L) {lam : ℕ} (hlam : 0 < lam)
    (m : Fin L → ℕ) :
    {mUB' : ℕ | IsUbOptimLevy (userScaledCounts lam m) mUB'} =
      {mUB : ℕ | IsUbOptimLevy m mUB} := by
  ext mUB'
  exact isUbOptimLevy_userScaledCounts_iff hL hlam m mUB'

/-- Data-independence of `bestFitArrays` fill lengths: for any database `D : UserDatabase m` and
index `i`, `(bestFitArrays D mUB i).length` equals the canonical zero-database length, confirming
that the user-scaling product measure `w` depends solely on sample counts `m`. -/
theorem bestFitArrays_length_eq_zero_db {L : ℕ} {m : Fin L → ℕ} (D : UserDatabase m) (mUB : ℕ)
    (i : Fin (bestFitArrayCount D mUB)) :
    (bestFitArrays D mUB i).length =
      (bestFitArrays (fun _ _ ↦ (0 : ℝ) : UserDatabase m) mUB
        (Fin.cast (bestFitArrayCount_eq_bestFitCount D mUB) i)).length := by
  have hrel_step : ∀ (b₁ b₂ : Fin L → BinArray L) (x₁ x₂ : BinArray L),
      (∀ i, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user) (b₁ i) (b₂ i)) →
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user) x₁ x₂ →
      ∀ i, List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user)
        (bestFitStep mUB b₁ x₁ i) (bestFitStep mUB b₂ x₂ i) := by
    intro b₁ b₂ x₁ x₂ hb hx i
    have hlen_b : ∀ k, (b₁ k).length = (b₂ k).length := fun k ↦ (hb k).length_eq
    have hlen_x : x₁.length = x₂.length := hx.length_eq
    have hcands : bestFitCandidates mUB x₁.length b₁ = bestFitCandidates mUB x₂.length b₂ := by
      ext k
      simp only [bestFitCandidates_eq, Finset.mem_filter, Finset.mem_univ, true_and, hlen_b k,
        hlen_x]
    by_cases hc₁ : (bestFitCandidates mUB x₁.length b₁).Nonempty
    · have hc₂ : (bestFitCandidates mUB x₂.length b₂).Nonempty := hcands ▸ hc₁
      rw [bestFitStep_eq_of_nonempty mUB b₁ x₁ hc₁ i,
        bestFitStep_eq_of_nonempty mUB b₂ x₂ hc₂ i]
      have hj : bestFitChooseIdx mUB x₁.length b₁ hc₁ =
          bestFitChooseIdx mUB x₂.length b₂ hc₂ := by
        rw [bestFitChooseIdx_eq, bestFitChooseIdx_eq]
        dsimp only
        have hsup : (bestFitCandidates mUB x₁.length b₁).sup' hc₁ (fun k ↦ (b₁ k).length) =
            (bestFitCandidates mUB x₂.length b₂).sup' hc₂ (fun k ↦ (b₂ k).length) := by
          simp only [hcands]; exact Finset.sup'_congr hc₂ rfl fun k _ ↦ hlen_b k
        have hfilt :
            (bestFitCandidates mUB x₁.length b₁).filter
              (fun k ↦ (b₁ k).length =
                (bestFitCandidates mUB x₁.length b₁).sup' hc₁ (fun k ↦ (b₁ k).length)) =
            (bestFitCandidates mUB x₂.length b₂).filter
              (fun k ↦ (b₂ k).length =
                (bestFitCandidates mUB x₂.length b₂).sup' hc₂ (fun k ↦ (b₂ k).length)) := by
          ext k; simp only [Finset.mem_filter]; constructor
          · rintro ⟨hk, heq⟩; exact ⟨hcands ▸ hk, (hlen_b k).symm.trans (heq.trans hsup)⟩
          · rintro ⟨hk, heq⟩; exact ⟨hcands.symm ▸ hk, (hlen_b k).trans (heq.trans hsup.symm)⟩
        congr 1
      rw [hj]; split_ifs
      · exact list_forall₂_append_local (hb _) hx
      · exact hb i
    · have hc₂ : ¬ (bestFitCandidates mUB x₂.length b₂).Nonempty := hcands ▸ hc₁
      rw [bestFitStep_eq_of_empty mUB b₁ x₁ hc₁, bestFitStep_eq_of_empty mUB b₂ x₂ hc₂]
      exact hb i
  have hpref : ∀ (D₁ D₂ : UserDatabase m) (t : ℕ), t ≤ L → ∀ j : Fin L,
      List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user)
        (bestFitBinsPrefix D₁ mUB t j) (bestFitBinsPrefix D₂ mUB t j) := by
    intro D₁ D₂ t ht
    induction t with
    | zero => intro j; rw [bestFitBinsPrefix_zero, bestFitBinsPrefix_zero]; simp
    | succ t ih =>
      have ht_lt : t < L := by omega
      rw [bestFitBinsPrefix_succ_eq_local D₁ mUB ht_lt,
        bestFitBinsPrefix_succ_eq_local D₂ mUB ht_lt]
      refine hrel_step _ _ _ _ (ih ht_lt.le) ?_
      change List.Forall₂ (fun e₁ e₂ : ArrayEntry L ↦ e₁.user = e₂.user)
        ((List.finRange _).map _) ((List.finRange _).map _)
      exact List.forall₂_iff_get.mpr ⟨by simp, fun k _ _ ↦ by simp⟩
  let D₀ : UserDatabase m := fun _ _ ↦ 0
  have hfin : ∀ j : Fin L,
      (bestFitFinalBins D mUB j).length = (bestFitFinalBins D₀ mUB j).length := fun j ↦ by
    rw [bestFitFinalBins_eq_prefix, bestFitFinalBins_eq_prefix]
    exact (hpref D D₀ L le_rfl j).length_eq
  have hne : bestFitNonEmptyFinset D mUB = bestFitNonEmptyFinset D₀ mUB := by
    ext j
    simp only [bestFitNonEmptyFinset_eq_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      hfin j]
  have hidx : (bestFitNonEmptyFinset D mUB).orderEmbOfFin (bestFitArrayCount_def D mUB).symm i =
      (bestFitNonEmptyFinset D₀ mUB).orderEmbOfFin (bestFitArrayCount_def D₀ mUB).symm
        (Fin.cast (bestFitArrayCount_eq_bestFitCount D mUB) i) := by
    have hcongr : ∀ {s₁ s₂ : Finset (Fin L)} {k₁ k₂ : ℕ} (hs : s₁ = s₂)
        (h₁ : s₁.card = k₁) (h₂ : s₂.card = k₂) (x : Fin k₁),
        s₁.orderEmbOfFin h₁ x =
          s₂.orderEmbOfFin h₂ (Fin.cast (by subst hs; rw [← h₁, ← h₂]) x) := by
      intro s₁ s₂ k₁ k₂ hs h₁ h₂ x; subst hs; rfl
    exact hcongr hne (bestFitArrayCount_def D mUB).symm (bestFitArrayCount_def D₀ mUB).symm i
  rw [bestFitArrays_apply, bestFitArrays_apply, hidx]
  exact hfin _

/-- Relaxed `OPT-Array-Averaging` integer clipping threshold (`opt-array-av.tex:30-35`,
`exists_nat_minimizer_EBar_Icc`): selects between `⌊EBarOpt m⌋₊` and `⌈EBarOpt m⌉₊` to attain
the exact integer minimum of `\overline{E}` on `[m_⋆, m^★]`. -/
noncomputable def optArrayAvgRelaxedThreshold {L : ℕ} (m : Fin L → ℕ) : ℕ :=
  let k₁ := Nat.floor (EBarOpt m)
  let k₂ := Nat.ceil (EBarOpt m)
  if EBar m (k₁ : ℝ) ≤ EBar m (k₂ : ℝ) then k₁ else k₂

lemma optArrayAvgRelaxedThreshold_mem_and_isMin {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) :
    optArrayAvgRelaxedThreshold m ∈ Finset.Icc (minUserSamples m) (maxUserSamples m) ∧
    ∀ j ∈ Finset.Icc (minUserSamples m) (maxUserSamples m),
      EBar m (optArrayAvgRelaxedThreshold m : ℝ) ≤ EBar m (j : ℝ) := by
  let x := EBarOpt m
  have hx := EBarOpt_mem_Icc hL m
  have hx0 : 0 ≤ x := (Nat.cast_nonneg _).trans hx.1
  let k₁ := Nat.floor x
  let k₂ := Nat.ceil x
  have hconv := (EBar_convexOn_univ m).2.1
  have hmin := (EBarOpt_isMinOn hL hm).1
  have hL1 (j : ℕ) (hj : (j : ℝ) ≤ k₁) : EBar m (k₁ : ℝ) ≤ EBar m (j : ℝ) :=
    (eq_or_lt_of_le (Nat.floor_le hx0)).elim (fun h ↦ h ▸ hmin (mem_univ _)) fun hkx ↦
      hconv.le_left_of_right_le'' (mem_univ _) (mem_univ x) hj hkx (hmin (mem_univ _))
  have hR1 (j : ℕ) (hj : (k₂ : ℝ) ≤ j) : EBar m (k₂ : ℝ) ≤ EBar m (j : ℝ) :=
    (eq_or_lt_of_le (Nat.le_ceil x)).elim (fun h ↦ h.symm ▸ hmin (mem_univ _)) fun hxk ↦
      hconv.le_right_of_left_le'' (mem_univ x) (mem_univ _) hxk hj (hmin (mem_univ _))
  have hpart (j : ℕ) : (j : ℝ) ≤ k₁ ∨ (k₂ : ℝ) ≤ j := (le_or_gt (j : ℝ) x).imp
    (fun h ↦ Nat.cast_le.mpr (Nat.le_floor h)) (fun h ↦ Nat.cast_le.mpr (Nat.ceil_le.mpr h.le))
  dsimp only [optArrayAvgRelaxedThreshold]
  split_ifs with hle
  · exact ⟨Finset.mem_Icc.mpr ⟨Nat.le_floor hx.1, Nat.cast_le.mp ((Nat.floor_le hx0).trans hx.2)⟩,
      fun j _ ↦ (hpart j).elim (hL1 j) (hle.trans <| hR1 j ·)⟩
  · have hlt : EBar m (k₂ : ℝ) ≤ EBar m (k₁ : ℝ) := le_of_not_ge hle
    exact ⟨Finset.mem_Icc.mpr ⟨Nat.cast_le.mp (hx.1.trans (Nat.le_ceil x)), Nat.ceil_le.mpr hx.2⟩,
      fun j _ ↦ (hpart j).elim (hlt.trans <| hL1 j ·) (hR1 j)⟩

/-- Relaxed `OPT-Array-Averaging` mechanism (`opt-array-av.tex:30-35`) using `BestFit` grouping
with the exact integer minimizer `optArrayAvgRelaxedThreshold m` of the convex surrogate
`\overline{E}`. -/
noncomputable def optArrayAvgRelaxedMechanism {L : ℕ} {m : Fin L → ℕ} (U ε : ℝ)
    (D : UserDatabase m) : Measure ℝ :=
  arrayAvgBestMechanism U (optArrayAvgRelaxedThreshold m) ε D

lemma optArrayAvgRelaxedMechanism_def {L : ℕ} {m : Fin L → ℕ} (U ε : ℝ) (D : UserDatabase m) :
    optArrayAvgRelaxedMechanism U ε D =
      arrayAvgBestMechanism U (optArrayAvgRelaxedThreshold m) ε D := rfl

/-- User-level `ε`-DP of `optArrayAvgRelaxedMechanism` (`opt-array-av.tex:30-35`). -/
theorem isUserLevelDP_optArrayAvgRelaxedMechanism {L : ℕ} (hL : 0 < L) {m : Fin L → ℕ}
    (hm : ∀ ℓ, 0 < m ℓ) {U ε : ℝ} (hU : 0 < U) (hε : 0 < ε) :
    UserLevelDP U (optArrayAvgRelaxedMechanism (m := m) U ε) ε := by
  have hmem := (Finset.mem_Icc.mp (optArrayAvgRelaxedThreshold_mem_and_isMin hL hm).1)
  exact isUserLevelDP_arrayAvgBestMechanism hL hm hU hε
    (lt_of_lt_of_le (minUserSamples_pos hL hm) hmem.1) hmem.2

private lemma m_orderPermDesc_one_db6222 :
    let m : Fin 4 → ℕ := ![6, 2, 2, 2]
    m (orderPermDesc m ⟨2 - 1, by decide⟩) = 2 := by
  intro m
  have hidx : (⟨2 - 1, by decide⟩ : Fin 4) = 1 := rfl
  rw [hidx]
  have hcard : (Finset.univ.filter fun j : Fin 4 ↦ 6 ≤ m (orderPermDesc m j)).card = 1 := by
    rw [Finset.card_equiv (orderPermDesc m) (t := Finset.univ.filter fun ℓ : Fin 4 ↦ 6 ≤ m ℓ)
      (fun j ↦ by simp)]
    decide
  have h0 : 6 ≤ m (orderPermDesc m 0) := by
    by_contra hlt
    have hle : ∀ j : Fin 4, ¬ (6 ≤ m (orderPermDesc m j)) := fun j h ↦
      hlt (le_trans h (orderPermDesc_antitone m (Fin.zero_le j)))
    have hemp : (Finset.univ.filter fun j : Fin 4 ↦ 6 ≤ m (orderPermDesc m j)) = ∅ := by
      ext j; simp [hle j]
    rw [hemp, Finset.card_empty] at hcard
    omega
  have hnot1 : ¬ (6 ≤ m (orderPermDesc m 1)) := by
    intro h1
    have hsub : ({0, 1} : Finset (Fin 4)) ⊆
        Finset.univ.filter fun j : Fin 4 ↦ 6 ≤ m (orderPermDesc m j) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
    have h2 : 2 ≤ (Finset.univ.filter fun j : Fin 4 ↦ 6 ≤ m (orderPermDesc m j)).card :=
      (by decide : ({0, 1} : Finset (Fin 4)).card = 2) ▸ Finset.card_le_card hsub
    omega
  have hpos1 : 2 ≤ m (orderPermDesc m 1) := by
    have hge2 : ∀ j : Fin 4, 2 ≤ m j := by decide
    exact hge2 _
  have hvals : m (orderPermDesc m 1) = 6 ∨ m (orderPermDesc m 1) = 2 := by
    generalize orderPermDesc m 1 = x; fin_cases x <;> simp [m]
  omega

/-- Strengthened Case-2 refutation of Step `(ii)` (`opt-array-av.tex:60-64`): even when
`q = ∑ m_ℓ / m^★` IS an integer (`∃ k : ℕ, qRatio m = k`), if `m_q < \overline{m}` so
`IsPaperStationaryCond` fails, the true minimizer can still lie strictly in the interior rather
than at `{m_⋆, m^★}` (witnessed by `m = ![6, 2, 2, 2]` with `q = 2`, `\overline{m} = 3`,
minimizer `x = 3 ∈ (2, 6)`). -/
theorem not_optArrayAvg_step_ii_of_int_q :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → (∃ k : ℕ, qRatio m = (k : ℝ)) →
      (∀ y : ℝ, ¬ IsPaperStationaryCond m y) →
      ∃ x : ℝ, (x = (minUserSamples m : ℝ) ∨ x = (maxUserSamples m : ℝ)) ∧
        IsMinOn (EBar m) (Set.Icc (minUserSamples m : ℝ) (maxUserSamples m : ℝ)) x) := by
  intro h
  let m : Fin 4 → ℕ := ![6, 2, 2, 2]
  have hm : ∀ ℓ : Fin 4, 0 < m ℓ := by decide
  have hanti : Antitone m := by decide
  have hmin : minUserSamples m = 2 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 6 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 12 := by rw [totalSamples_def]; decide
  have hq : qRatio m = 2 := by rw [qRatio_def, htot, hmax]; norm_num
  have hmean : meanUserSamples m = 3 := by rw [meanUserSamples_def, htot]; norm_num
  have hnot : ∀ y : ℝ, ¬ IsPaperStationaryCond m y := by
    rintro y ⟨k, _, _, hkq, hge, _⟩
    have hk2 : k = 2 := Nat.cast_injective (R := ℝ) (by rw [← hkq, hq]; norm_num)
    subst hk2
    have hperm : m (orderPermDesc m ⟨2 - 1, by decide⟩) = 2 := m_orderPermDesc_one_db6222
    rw [hmean, hperm] at hge
    norm_num at hge
  obtain ⟨xb, hxb_eq, hxb_min⟩ := h (by decide) hm hanti (by rw [hmin, hmax]; decide)
    ⟨2, hq⟩ hnot
  have hle : EBar m xb ≤ EBar m 3 := hxb_min (by rw [hmin, hmax, Set.mem_Icc]; norm_num)
  have hE (y : ℝ) : EBar m y =
      1 - (min 6 y + min 2 y + min 2 y + min 2 y) / 12 + max (y / 6) (3 / 6) := by
    rw [EBar_def, E2Bar_def, gammaSumReal_def, Fin.sum_univ_four, htot, hmax, hmean]; simp [m]
  rcases hxb_eq with rfl | rfl
  · rw [hmin, hE, hE] at hle; norm_num at hle
  · rw [hmax, hE, hE] at hle; norm_num at hle

/-- Strengthened Case-2 refutation of Step `(ii)` (`opt-array-av.tex:60-64`) over integer
thresholds `k ∈ Finset.Icc (minUserSamples m) (maxUserSamples m)` even when `q` is an integer. -/
theorem not_optArrayAvg_step_ii_nat_of_int_q :
    ¬ (∀ {L : ℕ}, 0 < L → ∀ {m : Fin L → ℕ}, (∀ ℓ, 0 < m ℓ) → Antitone m →
      minUserSamples m < maxUserSamples m → (∃ k : ℕ, qRatio m = (k : ℝ)) →
      (∀ y : ℝ, ¬ IsPaperStationaryCond m y) →
      ∃ k ∈ Finset.Icc (minUserSamples m) (maxUserSamples m),
        (k = minUserSamples m ∨ k = maxUserSamples m) ∧
        ∀ j ∈ Finset.Icc (minUserSamples m) (maxUserSamples m),
          EBar m (k : ℝ) ≤ EBar m (j : ℝ)) := by
  intro h
  let m : Fin 4 → ℕ := ![6, 2, 2, 2]
  have hm : ∀ ℓ : Fin 4, 0 < m ℓ := by decide
  have hanti : Antitone m := by decide
  have hmin : minUserSamples m = 2 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 6 := by rw [maxUserSamples_pos_def (by decide)]; decide
  have htot : totalSamples m = 12 := by rw [totalSamples_def]; decide
  have hq : qRatio m = 2 := by rw [qRatio_def, htot, hmax]; norm_num
  have hmean : meanUserSamples m = 3 := by rw [meanUserSamples_def, htot]; norm_num
  have hnot : ∀ y : ℝ, ¬ IsPaperStationaryCond m y := by
    rintro y ⟨k, _, _, hkq, hge, _⟩
    have hk2 : k = 2 := Nat.cast_injective (R := ℝ) (by rw [← hkq, hq]; norm_num)
    subst hk2
    have hperm : m (orderPermDesc m ⟨2 - 1, by decide⟩) = 2 := m_orderPermDesc_one_db6222
    rw [hmean, hperm] at hge
    norm_num at hge
  obtain ⟨kb, _, hkb_eq, hkb_min⟩ := h (by decide) hm hanti (by rw [hmin, hmax]; decide)
    ⟨2, hq⟩ hnot
  have hle : EBar m (kb : ℝ) ≤ EBar m (3 : ℝ) :=
    hkb_min 3 (by rw [hmin, hmax, Finset.mem_Icc]; decide)
  have hE (y : ℝ) : EBar m y =
      1 - (min 6 y + min 2 y + min 2 y + min 2 y) / 12 + max (y / 6) (3 / 6) := by
    rw [EBar_def, E2Bar_def, gammaSumReal_def, Fin.sum_univ_four, htot, hmax, hmean]; simp [m]
  rcases hkb_eq with rfl | rfl
  · rw [hmin, hE, hE] at hle; norm_num at hle
  · rw [hmax, hE, hE] at hle; norm_num at hle

/-- Joint standing witness for `optArrayAvgRelaxedMechanism` and `optArrayAvgMechanism`. -/
theorem exists_optArrayAvg_relaxed_witness :
    ∃ (L : ℕ) (m : Fin L → ℕ) (U : ℝ),
      0 < L ∧ (∀ ℓ, 0 < m ℓ) ∧ minUserSamples m < maxUserSamples m ∧ 0 < U ∧
      optArrayAvgRelaxedThreshold m ∈ Finset.Icc (minUserSamples m) (maxUserSamples m) ∧
      UserLevelDP U (optArrayAvgMechanism (m := m) U 1) 1 ∧
      UserLevelDP U (optArrayAvgRelaxedMechanism (m := m) U 1) 1 := by
  let m : Fin 3 → ℕ := ![4, 3, 1]; have hm : ∀ ℓ : Fin 3, 0 < m ℓ := by decide
  have hmin : minUserSamples m = 1 := by rw [minUserSamples_pos_def (by decide)]; decide
  have hmax : maxUserSamples m = 4 := by rw [maxUserSamples_pos_def (by decide)]; decide
  exact ⟨3, m, 65, by decide, hm, by rw [hmin, hmax]; decide, by norm_num,
    (optArrayAvgRelaxedThreshold_mem_and_isMin (by decide) hm).1,
    isUserLevelDP_optArrayAvgMechanism (by decide) hm (by norm_num) one_pos,
    isUserLevelDP_optArrayAvgRelaxedMechanism (by decide) hm (by norm_num) one_pos⟩

end ScalingAndRelaxedOpt

end Papers.arxiv_2401_15906
