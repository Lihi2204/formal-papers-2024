module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jugal Garg, Xin Huang, Erel Segal-Halevi,
   "Improved Maximin Share Approximations for Chores by Bin Packing", arXiv:2411.04391,
   https://arxiv.org/abs/2411.04391. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04391.BinPackingStructure

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bin Packing `11/9` Bound: Shared Weighting Helpers & OPT Verifier (`arXiv:2411.04391`, §3)

This module provides the computable affine-endpoint integer verifier (`optCheckAll` and
`optCheckAll_sound`) together with the shared weighting-contradiction, `A`-bin step-counting,
and FFD transition-bin uniqueness lemmas used in both Case A (`1/5 < v x ≤ 1/4`) and Case B
(`2/11 < v x ≤ 1/5`).

## Main definitions

* `Papers.arxiv_2411_04391.optCheckAll`: computable pruned DFS affine-endpoint verifier for
  optimal-bin weight bounds (discharged via kernel `decide`).

## Main results

* `Papers.arxiv_2411_04391.optCheckAll_sound`: soundness of `optCheckAll` on any valid OPT bin.
* `Papers.arxiv_2411_04391.MinBinPackingCE.master_contradiction`: universal FFD-vs-OPT
  weighting contradiction lemma (`9 * M = 11 * R`).
* `Papers.arxiv_2411_04391.MinBinPackingCE.sum_ite_const_real`: step-indicator sum identity in
  `ℝ` used across the Case A and Case B weighting proofs.
* `Papers.arxiv_2411_04391.MinBinPackingCE.card_Y_gt_third_sub_Z_ge_avoiding`: sharpened
  `|Y_{> 1/3}| - |Z_{> 1/3}|` bound accounting for `N1set` bins holding bonus items.
* `Papers.arxiv_2411_04391.MinBinPackingCE.all_nonA_B_ge_bt2`, `card_single_gt_le_one`,
  `card_Cbg_trans_le_one`: transition-bin uniqueness lemmas for non-`A` FFD bins.
-/

public section

namespace Papers.arxiv_2411_04391

/-! ### Computable affine-endpoint OPT-bin weight verifier (`optCheckAll`) -/

/-- Check whether the integer affine-endpoint lower-bound sum `(sLo, sHi)` strictly exceeds
`denom` on the parameter interval `t ∈ [0, 1]` (or `t ∈ (0, 1]` when `strictLeft = true`). -/
@[expose] def optInfeas (denom : ℕ) (strictLeft : Bool) (sLo sHi : ℕ) (anyStrict : Bool) : Bool :=
  (denom < sLo && denom < sHi) ||
  (anyStrict && denom ≤ sLo && denom ≤ sHi) ||
  (strictLeft && denom ≤ sLo && denom < sHi)

private theorem optInfeas_mono {denom : ℕ} {strictLeft : Bool} {sLo sHi a b : ℕ}
    {anyStrict s : Bool} (h : optInfeas denom strictLeft sLo sHi anyStrict = true) :
    optInfeas denom strictLeft (sLo + a) (sHi + b) (anyStrict || s) = true := by
  simp only [optInfeas, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  rcases h with (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl (Or.inr ⟨⟨Or.inl h1, by omega⟩, by omega⟩)
  · exact Or.inr ⟨⟨h1, by omega⟩, by omega⟩

/-- Pruned DFS over sorted tag lists of length `≤ rem` verifying that every feasible non-excluded
OPT bin satisfies `∑ w ≤ maxW`. -/
@[expose] def optCheckRec {k : ℕ} (denom maxW : ℕ) (strictLeft : Bool)
    (lbLo lbHi w : Fin k → ℕ) (isStrict isUnique : Fin k → Bool)
    (excl : List (Fin k) → Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → Bool → List (Fin k) → Bool
  | 0, _, sLo, sHi, wSum, anyStrict, acc =>
      optInfeas denom strictLeft sLo sHi anyStrict || excl acc || decide (wSum ≤ maxW)
  | rem + 1, start, sLo, sHi, wSum, anyStrict, acc =>
      if optInfeas denom strictLeft sLo sHi anyStrict then true
      else
        (excl acc || decide (wSum ≤ maxW)) &&
        (List.finRange k).all fun i ↦
          if start ≤ i.val then
            let nextStart := if isUnique i then i.val + 1 else i.val
            optCheckRec denom maxW strictLeft lbLo lbHi w isStrict isUnique excl
              rem nextStart (sLo + lbLo i) (sHi + lbHi i) (wSum + w i)
              (anyStrict || isStrict i) (i :: acc)
          else true

/-- Top-level computable OPT-bin weight checker (discharged by kernel `decide`). -/
@[expose] def optCheckAll {k : ℕ} (maxLen denom maxW : ℕ) (strictLeft : Bool)
    (lbLo lbHi w : Fin k → ℕ) (isStrict isUnique : Fin k → Bool)
    (excl : List (Fin k) → Bool := fun _ ↦ false) : Bool :=
  optCheckRec denom maxW strictLeft lbLo lbHi w isStrict isUnique excl maxLen 0 0 0 0 false []

private theorem optCheckRec_sound {k : ℕ} {denom maxW : ℕ} {strictLeft : Bool}
    {lbLo lbHi w : Fin k → ℕ} {isStrict isUnique : Fin k → Bool}
    {excl : List (Fin k) → Bool} :
    ∀ (L : List (Fin k)) (rem start sLo sHi wSum : ℕ) (anyStrict : Bool) (acc : List (Fin k)),
      L.Pairwise (· ≤ ·) →
      L.length ≤ rem →
      (∀ i ∈ L, start ≤ i.val) →
      (∀ i, isUnique i = true → L.count i ≤ 1) →
      optCheckRec denom maxW strictLeft lbLo lbHi w isStrict isUnique excl
        rem start sLo sHi wSum anyStrict acc = true →
      optInfeas denom strictLeft (sLo + (L.map lbLo).sum) (sHi + (L.map lbHi).sum)
        (anyStrict || L.any isStrict) = true ∨
      excl (L.reverse ++ acc) = true ∨
      wSum + (L.map w).sum ≤ maxW
  | [], rem, start, sLo, sHi, wSum, anyStrict, acc, _, _, _, _, hchk => by
      simp only [List.map_nil, List.sum_nil, add_zero, List.any_nil, Bool.or_false,
        List.reverse_nil, List.nil_append]
      cases rem with
      | zero =>
        simp only [optCheckRec, Bool.or_eq_true, decide_eq_true_eq] at hchk
        tauto
      | succ rem' =>
        simp only [optCheckRec] at hchk
        split_ifs at hchk with hinf
        · exact Or.inl hinf
        · simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hchk
          rcases hchk.1 with he | hw
          · exact Or.inr (Or.inl he)
          · exact Or.inr (Or.inr hw)
  | i :: L', rem, start, sLo, sHi, wSum, anyStrict, acc, hpw, hlen, hstart, huniq, hchk => by
      cases rem with
      | zero => simp at hlen
      | succ rem' =>
        simp only [optCheckRec] at hchk
        split_ifs at hchk with hinf
        · left
          simpa only [List.map_cons, List.sum_cons, List.any_cons] using
            optInfeas_mono (a := lbLo i + (L'.map lbLo).sum) (b := lbHi i + (L'.map lbHi).sum)
              (s := isStrict i || L'.any isStrict) hinf
        · simp only [Bool.and_eq_true, List.all_eq_true] at hchk
          have hi_chk := hchk.2 i (List.mem_finRange i)
          have hi_ge : start ≤ i.val := hstart i (List.mem_cons_self ..)
          simp only [hi_ge, ↓reduceIte] at hi_chk
          rw [List.pairwise_cons] at hpw
          have hstart' : ∀ j ∈ L', (if isUnique i then i.val + 1 else i.val) ≤ j.val := by
            intro j hj
            have hij : i ≤ j := hpw.1 j hj
            split_ifs with hu
            · have hc1 := huniq i hu
              rw [List.count_cons_self] at hc1
              have hnot : i ∉ L' := by
                intro hiL
                have := List.count_pos_iff.mpr hiL
                omega
              have hne : i ≠ j := fun heq ↦ hnot (heq ▸ hj)
              have hlt : i.val < j.val := lt_of_le_of_ne hij (fun h ↦ hne (Fin.ext h))
              omega
            · exact hij
          have huniq' : ∀ j, isUnique j = true → L'.count j ≤ 1 := by
            intro j hj
            have := huniq j hj
            rw [List.count_cons] at this
            omega
          have ih := optCheckRec_sound L' rem' (if isUnique i then i.val + 1 else i.val)
            (sLo + lbLo i) (sHi + lbHi i) (wSum + w i) (anyStrict || isStrict i) (i :: acc)
            hpw.2 (by simpa using hlen) hstart' huniq' hi_chk
          simpa only [List.map_cons, List.sum_cons, List.any_cons, List.reverse_cons,
            List.append_assoc, List.cons_append, List.nil_append, add_assoc, Bool.or_assoc]
            using ih

/-- Soundness of `optCheckAll`: if `optCheckAll ... = true`, then any OPT bin `S` of cardinality
`≤ maxLen` and cost `≤ 1` whose tags satisfy the affine-endpoint lower bounds (for some `t ∈ [0, 1]`
or `t ∈ (0, 1]` if `strictLeft`), uniqueness constraints, and non-exclusion has total weight
`∑ u ∈ S, w (tag u) ≤ maxW`. -/
theorem optCheckAll_sound {α : Type*} {k : ℕ}
    {maxLen denom maxW : ℕ} {strictLeft : Bool}
    {lbLo lbHi w : Fin k → ℕ} {isStrict isUnique : Fin k → Bool}
    {excl : List (Fin k) → Bool}
    (hchk : optCheckAll maxLen denom maxW strictLeft lbLo lbHi w isStrict isUnique excl = true)
    (hdenom : 0 < denom) {S : Finset α} (hcard : S.card ≤ maxLen)
    {v : α → ℝ} (hv_sum : ∑ u ∈ S, v u ≤ 1) {tag : α → Fin k}
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ht_strict : strictLeft = true → 0 < t)
    (hlb : ∀ u ∈ S,
      ((1 - t) * (lbLo (tag u) : ℝ) + t * (lbHi (tag u) : ℝ)) / (denom : ℝ) ≤ v u)
    (hlb_strict : ∀ u ∈ S, isStrict (tag u) = true →
      ((1 - t) * (lbLo (tag u) : ℝ) + t * (lbHi (tag u) : ℝ)) / (denom : ℝ) < v u)
    (huniq : ∀ i : Fin k, isUnique i = true → (S.filter fun u ↦ tag u = i).card ≤ 1)
    (hexcl : ∀ L : List (Fin k), L.Perm (S.toList.map tag) → excl L = false) :
    ∑ u ∈ S, w (tag u) ≤ maxW := by
  classical
  let L0 : List (Fin k) := S.toList.map tag
  let L : List (Fin k) := L0.mergeSort (· ≤ ·)
  have hperm : L.Perm L0 := List.mergeSort_perm L0 (· ≤ ·)
  have hpw : L.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) L0
  have hlen : L.length ≤ maxLen := by
    rw [hperm.length_eq, List.length_map, Finset.length_toList]; exact hcard
  have hcount : ∀ i : Fin k, isUnique i = true → L.count i ≤ 1 := by
    intro i hi
    rw [hperm.count_eq]
    have hce : L0.count i = (S.filter fun u ↦ tag u = i).card := by
      rw [← Finset.length_toList (S.filter fun u ↦ tag u = i)]
      have hp : (S.filter fun u ↦ tag u = i).toList.Perm
          (S.toList.filter fun u ↦ decide (tag u = i)) :=
        (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
          ((Finset.nodup_toList S).filter _)).mpr fun u ↦ by simp
      rw [hp.length_eq, List.count_eq_length_filter, List.filter_map, List.length_map]
      congr 1
    rw [hce]; exact huniq i hi
  have hres := optCheckRec_sound L maxLen 0 0 0 0 false []
    hpw hlen (fun _ _ ↦ Nat.zero_le _) hcount hchk
  simp only [zero_add, Bool.false_or, List.append_nil] at hres
  have hsum_map : ∀ f : Fin k → ℕ, (L.map f).sum = ∑ u ∈ S, f (tag u) := fun f ↦ by
    rw [(hperm.map f).sum_eq, List.map_map, Finset.sum_eq_multiset_sum, ← Finset.coe_toList S,
      Multiset.map_coe, Multiset.sum_coe]
    rfl
  rcases hres with hinf | he | hw
  · exfalso
    have hD : (0 : ℝ) < (denom : ℝ) := by exact_mod_cast hdenom
    have hSLo : ((L.map lbLo).sum : ℝ) = ∑ u ∈ S, (lbLo (tag u) : ℝ) := by
      rw [hsum_map]; push_cast; rfl
    have hSHi : ((L.map lbHi).sum : ℝ) = ∑ u ∈ S, (lbHi (tag u) : ℝ) := by
      rw [hsum_map]; push_cast; rfl
    have hsum_le : (1 - t) * ((L.map lbLo).sum : ℝ) + t * ((L.map lbHi).sum : ℝ) ≤
        (denom : ℝ) * ∑ u ∈ S, v u := by
      rw [hSLo, hSHi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have := (div_le_iff₀ hD).mp (hlb u hu); linarith
    have hRHS : (denom : ℝ) * ∑ u ∈ S, v u ≤ (denom : ℝ) := by nlinarith
    simp only [optInfeas, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hinf
    rcases hinf with (⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩) | ⟨⟨h1, h2⟩, h3⟩
    · have h1r : (denom : ℝ) < ((L.map lbLo).sum : ℝ) := by exact_mod_cast h1
      have h2r : (denom : ℝ) < ((L.map lbHi).sum : ℝ) := by exact_mod_cast h2
      by_cases ht0' : t = 0
      · subst ht0'; linarith
      · have : (1 - t) * (denom : ℝ) ≤ (1 - t) * ((L.map lbLo).sum : ℝ) :=
          mul_le_mul_of_nonneg_left h1r.le (by linarith)
        have : t * (denom : ℝ) < t * ((L.map lbHi).sum : ℝ) :=
          mul_lt_mul_of_pos_left h2r (lt_of_le_of_ne ht0 (Ne.symm ht0'))
        linarith
    · rw [List.any_eq_true] at h1
      obtain ⟨i, hiL, his⟩ := h1
      obtain ⟨u₀, hu₀_list, hu₀_eq⟩ := List.mem_map.mp (hperm.subset hiL)
      have hu₀ : u₀ ∈ S := Finset.mem_toList.mp hu₀_list
      have hsum_lt : (1 - t) * ((L.map lbLo).sum : ℝ) + t * ((L.map lbHi).sum : ℝ) <
          (denom : ℝ) * ∑ u ∈ S, v u := by
        rw [hSLo, hSHi, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_lt_sum (fun u hu ↦ ?_) ⟨u₀, hu₀, ?_⟩
        · have := (div_le_iff₀ hD).mp (hlb u hu); linarith
        · have := (div_lt_iff₀ hD).mp (hlb_strict u₀ hu₀ (hu₀_eq ▸ his)); linarith
      have h2r : (denom : ℝ) ≤ ((L.map lbLo).sum : ℝ) := by exact_mod_cast h2
      have h3r : (denom : ℝ) ≤ ((L.map lbHi).sum : ℝ) := by exact_mod_cast h3
      have : (1 - t) * (denom : ℝ) ≤ (1 - t) * ((L.map lbLo).sum : ℝ) :=
        mul_le_mul_of_nonneg_left h2r (by linarith)
      have : t * (denom : ℝ) ≤ t * ((L.map lbHi).sum : ℝ) := mul_le_mul_of_nonneg_left h3r ht0
      linarith
    · have h2r : (denom : ℝ) ≤ ((L.map lbLo).sum : ℝ) := by exact_mod_cast h2
      have h3r : (denom : ℝ) < ((L.map lbHi).sum : ℝ) := by exact_mod_cast h3
      have : (1 - t) * (denom : ℝ) ≤ (1 - t) * ((L.map lbLo).sum : ℝ) :=
        mul_le_mul_of_nonneg_left h2r (by linarith)
      have : t * (denom : ℝ) < t * ((L.map lbHi).sum : ℝ) :=
        mul_lt_mul_of_pos_left h3r (ht_strict h1)
      linarith
  · exfalso
    have he' := hexcl L.reverse ((List.reverse_perm L).trans hperm)
    simp [he] at he'
  · rwa [hsum_map] at hw

namespace MinBinPackingCE

/-! ### Shared weighting-contradiction and `A`-bin accounting helpers -/

/-- Universal FFD-vs-OPT weighting contradiction lemma (`9 * M = 11 * R`). -/
theorem master_contradiction (ce : MinBinPackingCE) {R M D : ℝ}
    (hR : 0 ≤ R) (h911 : 9 * M = 11 * R)
    (w_ffd w_opt : Fin ce.m → ℝ)
    (hOPT : ∀ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤ M)
    (hFFD : (ce.nonAFfdIdx.card : ℝ) * R - D ≤
      ∑ j ∈ ce.nonAFfdIdx, ∑ u ∈ ce.B j, w_ffd u)
    (hA : (∑ z ∈ ce.Zset, w_ffd z) - (∑ y ∈ ce.Yset, w_ffd y) +
      ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) ≤
      (M - R) * (ce.kA : ℝ))
    (hD : D < w_ffd ce.x) : False := by
  have hEq := ce.sum_nonA_ffd_eq_opt w_ffd
  have h11r : (11 : ℝ) * (ce.d : ℝ) ≤ 9 * (ce.n : ℝ) := by exact_mod_cast ce.h11
  have hMR : M * (ce.d : ℝ) ≤ R * (ce.n : ℝ) := by nlinarith
  have hcardF : (ce.nonAFfdIdx.card : ℝ) = (ce.n : ℝ) - (ce.kA : ℝ) := by
    rw [ce.card_nonAFfdIdx, Nat.cast_sub ce.kA_lt_n.le]
  have hcardO : (ce.nonAOptIdx.card : ℝ) = (ce.d : ℝ) - (ce.kA : ℝ) := by
    rw [ce.card_nonAOptIdx, Nat.cast_sub ce.kA_le_d]
  have hsumO : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u ≤
      (ce.nonAOptIdx.card : ℝ) * M := by
    calc ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u
        ≤ ∑ _k ∈ ce.nonAOptIdx, M := Finset.sum_le_sum fun k hk ↦ hOPT k hk
      _ = (ce.nonAOptIdx.card : ℝ) * M := by simp
  have hdiffO : ∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, (w_ffd u - w_opt u) =
      (∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_ffd u) -
      (∑ k ∈ ce.nonAOptIdx, ∑ u ∈ ce.O.bundle k, w_opt u) := by
    simp only [Finset.sum_sub_distrib]
  rw [hcardF] at hFFD
  rw [hcardO] at hsumO
  linarith

/-- Step-indicator sum identity in `ℝ`. -/
theorem sum_ite_const_real {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (c : ℝ) :
    ∑ u ∈ S, (if P u then c else (0 : ℝ)) = c * ((S.filter P).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- When `1/5 < v x`, every OPT bin contains at most `4` items. -/
theorem card_nonAOpt_le_four (ce : MinBinPackingCE) (hx5 : (1 / 5 : ℝ) < ce.v ce.x)
    (k : Fin ce.d) : (ce.O.bundle k).card ≤ 4 := by
  by_contra h5
  have hge : (5 : ℝ) ≤ ((ce.O.bundle k).card : ℝ) := by exact_mod_cast (by omega : 5 ≤ _)
  have hlow : ((ce.O.bundle k).card : ℝ) * ce.v ce.x ≤ bundleCost ce.v (ce.O.bundle k) := by
    rw [bundleCost_eq_sum]
    calc ((ce.O.bundle k).card : ℝ) * ce.v ce.x
        = ∑ _c ∈ ce.O.bundle k, ce.v ce.x := by simp
      _ ≤ ∑ c ∈ ce.O.bundle k, ce.v c := Finset.sum_le_sum fun c _ ↦ ce.hx_min c
  nlinarith [ce.hO_cost k]

/-- Every OPT bin of a minimal counterexample contains at most `5` items (since `2/11 < v x`). -/
theorem card_nonAOpt_le_five (ce : MinBinPackingCE) (k : Fin ce.d) :
    (ce.O.bundle k).card ≤ 5 := by
  by_contra h6
  have hge : (6 : ℝ) ≤ ((ce.O.bundle k).card : ℝ) := by exact_mod_cast (by omega : 6 ≤ _)
  have hlow : ((ce.O.bundle k).card : ℝ) * ce.v ce.x ≤ bundleCost ce.v (ce.O.bundle k) := by
    rw [bundleCost_eq_sum]
    calc ((ce.O.bundle k).card : ℝ) * ce.v ce.x
        = ∑ _c ∈ ce.O.bundle k, ce.v ce.x := by simp
      _ ≤ ∑ c ∈ ce.O.bundle k, ce.v c := Finset.sum_le_sum fun c _ ↦ ce.hx_min c
  nlinarith [ce.hO_cost k, ce.two_elevenths_lt_vx]

/-- Sharpened `|Y_{> 1/3}| - |Z_{> 1/3}|` bound: if `S_avoid ⊆ ce.N1set` satisfies
`|(Zi i).filter (> 1/3)| ≤ |(Yi i).filter (> 1/3)|` on `S_avoid`, then those bins do not
contribute `-1` to `|Y_{> 1/3}| - |Z_{> 1/3}|`. -/
theorem card_Y_gt_third_sub_Z_ge_avoiding (ce : MinBinPackingCE)
    (S_avoid : Finset (Fin ce.kA)) (hsub : S_avoid ⊆ ce.N1set)
    (havoid : ∀ i ∈ S_avoid,
      ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
      ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card) :
    (ce.KbigSet.card : ℤ) + (S_avoid.card : ℤ) - (ce.N1set.card : ℤ) ≤
    ((ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℤ) -
    ((ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℤ) := by
  classical
  have hY : (ce.Yset.filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card =
      ∑ i : Fin ce.kA, ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
    have hEq : ce.Yset.filter (fun y ↦ (1 / 3 : ℝ) < ce.v y) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦
          (ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y := by
      ext u; simp [ce.mem_Yset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Yi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hZ : (ce.Zset.filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card =
      ∑ i : Fin ce.kA, ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card := by
    have hEq : ce.Zset.filter (fun z ↦ (1 / 3 : ℝ) < ce.v z) =
        Finset.univ.biUnion fun i : Fin ce.kA ↦
          (ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z := by
      ext u; simp [ce.mem_Zset]
    rw [hEq, Finset.card_biUnion (fun i _ j _ hij ↦ (ce.Zi_disjoint hij).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hY, hZ]
  push_cast
  have hper : ∀ i : Fin ce.kA,
      (if i ∈ ce.KbigSet then (1 : ℤ) else 0) +
      (if i ∈ S_avoid then (1 : ℤ) else 0) -
      (if i ∈ ce.N1set then (1 : ℤ) else 0) ≤
      (((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card : ℤ) -
      (((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card : ℤ) := by
    intro i
    by_cases hN : i ∈ ce.N1set
    · have hnotKb : i ∉ ce.KbigSet := fun hKb ↦ by
        have h1 : (ce.Zi i).card = 1 := ce.mem_N1set.mp hN
        have h2 : (ce.Zi i).card = 2 := (ce.mem_KbigSet.mp hKb).2.1
        omega
      by_cases hA : i ∈ S_avoid
      · have := havoid i hA
        simp only [hN, hnotKb, hA, ↓reduceIte]; omega
      · have h1 : (ce.Zi i).card = 1 := ce.mem_N1set.mp hN
        have hle := (Finset.card_filter_le (ce.Zi i) (fun z ↦ (1 / 3 : ℝ) < ce.v z)).trans
          (le_of_eq h1)
        simp only [hN, hnotKb, hA, ↓reduceIte]; omega
    · have hnotA : i ∉ S_avoid := fun hA ↦ hN (hsub hA)
      have hZ2 : (ce.Zi i).card = 2 := by
        have := ce.one_le_card_Zi i; have := ce.card_Zi_le_two i
        have hne1 : (ce.Zi i).card ≠ 1 := fun h ↦ hN (ce.mem_N1set.mpr h)
        omega
      have hZ0 : ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro z hz; push Not; exact ce.mem_Zi_le_third_of_card_two i hZ2 hz
      rw [hZ0]
      by_cases hKb : i ∈ ce.KbigSet
      · obtain ⟨_, _, y, hyY, hgt⟩ := ce.mem_KbigSet.mp hKb
        have hpos : 0 < ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card :=
          Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, hgt⟩⟩
        simp only [hN, hnotA, hKb, ↓reduceIte]; omega
      · simp only [hN, hnotA, hKb, ↓reduceIte]; omega
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hper i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  exact hsum

/-- If a non-`A` FFD item `u` with `1/3 < v u` sits in `Zi i`, then `i ∈ N1set` and `Yi i` also
contains an item `> 1/3`. -/
theorem mem_Zi_gt_third_of_nonAFfd (ce : MinBinPackingCE) {j : Fin ce.n} (hj : j ∈ ce.nonAFfdIdx)
    {u : Fin ce.m} (huB : u ∈ ce.B j) (hu3 : (1 / 3 : ℝ) < ce.v u)
    {i : Fin ce.kA} (huZ : u ∈ ce.Zi i) :
    i ∈ ce.N1set ∧
    ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
      ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
  have hN1 : i ∈ ce.N1set := by
    rw [ce.mem_N1set]
    by_contra hne1
    have hZ2 : (ce.Zi i).card = 2 := by
      have := ce.one_le_card_Zi i; have := ce.card_Zi_le_two i; omega
    linarith [ce.mem_Zi_le_third_of_card_two i hZ2 huZ]
  refine ⟨hN1, ?_⟩
  have hZ_le1 : ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤ 1 := by
    have h1 : (ce.Zi i).card = 1 := ce.mem_N1set.mp hN1
    exact (Finset.card_filter_le _ _).trans (le_of_eq h1)
  have hlt_j : (⟨i.val, i.isLt.trans ce.kA_lt_n⟩ : Fin ce.n) < j :=
    Fin.mk_lt_mk.mpr (lt_of_lt_of_le i.isLt (ce.mem_nonAFfdIdx.mp hj))
  have hu_not : ∀ r : Fin ce.n, r ≤ ⟨i.val, i.isLt.trans ce.kA_lt_n⟩ → u ∉ ce.B r :=
    fun r hri hur ↦ Finset.disjoint_left.mp
      (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hlt_j))) hur huB
  have hrej := ce.ffd_reject_of_later hu_not
  have hfit : ce.v (ce.aItem i) + ce.v u ≤ 1 := by
    have hsub : ({ce.aItem i, u} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA i) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA i
      · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp huZ).2
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i))
    rw [bundleCost_insert _ (by simp [(ce.mem_Zi.mp huZ).1.symm]),
      bundleCost_singleton] at hle
    exact hle
  have hex_y : ∃ y ∈ ce.Yi i, ce.v u ≤ ce.v y := by
    by_contra hno
    push Not at hno
    have hfilt_sub : (ce.B ⟨i.val, i.isLt.trans ce.kA_lt_n⟩).filter (fun d ↦ ce.v u ≤ ce.v d) ⊆
        {ce.aItem i} := by
      intro d hd
      obtain ⟨hdB, hdu⟩ := Finset.mem_filter.mp hd
      rw [Finset.mem_singleton]
      by_contra hda
      linarith [hno d (ce.mem_Yi.mpr ⟨hda, hdB⟩)]
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle
    linarith
  obtain ⟨y, hyY, huy⟩ := hex_y
  have hpos : 1 ≤ ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyY, lt_of_lt_of_le hu3 huy⟩⟩
  omega

/-- If an item `u` with `v u ≤ 1/3` and `1/2 < v u + v x` sits in `Zi i`, then `i ∈ N1set` and
`Zi i` contains zero items `> 1/3`. -/
theorem mem_Zi_le_third_avoiding (ce : MinBinPackingCE) {u : Fin ce.m}
    (hu3 : ce.v u ≤ 1 / 3) (hux : (1 / 2 : ℝ) < ce.v u + ce.v ce.x)
    {i : Fin ce.kA} (huZ : u ∈ ce.Zi i) :
    i ∈ ce.N1set ∧
    ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card ≤
      ((ce.Yi i).filter fun y ↦ (1 / 3 : ℝ) < ce.v y).card := by
  have hN1 : i ∈ ce.N1set := by
    rw [ce.mem_N1set]
    by_contra hne1
    have hZ2 : (ce.Zi i).card = 2 := by
      have := ce.one_le_card_Zi i; have := ce.card_Zi_le_two i; omega
    have hrem : ((ce.Zi i).erase u).card = 1 := by
      have := Finset.card_erase_add_one huZ; omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem
    have hwZ : w ∈ ce.Zi i := Finset.mem_of_mem_erase (hw_eq ▸ Finset.mem_singleton_self w)
    have huw : u ≠ w := (Finset.mem_erase.mp (hw_eq ▸ Finset.mem_singleton_self w)).1.symm
    have hsub : ({ce.aItem i, u, w} : Finset (Fin ce.m)) ⊆ ce.O.bundle (ce.optIdxOfA i) := by
      intro c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact ce.aItem_mem_optOfA i
      · rcases Finset.mem_insert.mp hc with rfl | hc
        · exact (ce.mem_Zi.mp huZ).2
        · exact Finset.mem_singleton.mp hc ▸ (ce.mem_Zi.mp hwZ).2
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.hO_cost (ce.optIdxOfA i))
    rw [bundleCost_insert _
        (by simp [(ce.mem_Zi.mp huZ).1.symm, (ce.mem_Zi.mp hwZ).1.symm]),
      bundleCost_insert _ (by simp [huw]), bundleCost_singleton] at hle
    linarith [ce.half_lt_v_aItem i, ce.hx_min w]
  refine ⟨hN1, ?_⟩
  have hZeq : ce.Zi i = {u} := by
    have h1 : (ce.Zi i).card = 1 := ce.mem_N1set.mp hN1
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
    have huz : u = z := Finset.mem_singleton.mp (hz ▸ huZ)
    rw [hz, huz]
  have hZ0 : ((ce.Zi i).filter fun z ↦ (1 / 3 : ℝ) < ce.v z).card = 0 := by
    rw [hZeq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz; rw [Finset.mem_singleton.mp hz]; linarith
  rw [hZ0]; exact Nat.zero_le _

/-- For a 2-item non-`A` FFD bin `{b, c}`, `b` and `c` cannot both lie in a `≥ 3`-item OPT bin. -/
theorem not_pair_in_ge3_opt (ce : MinBinPackingCE) {j : Fin ce.n} {b c : Fin ce.m}
    (hbc : b ≠ c) (hBj : ce.B j = {b, c}) {k : Fin ce.d}
    (hbO : b ∈ ce.O.bundle k) (hcO : c ∈ ce.O.bundle k) (hcard3 : 3 ≤ (ce.O.bundle k).card) :
    False := by
  have hsub : ({b, c} : Finset (Fin ce.m)) ⊆ ce.O.bundle k := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hbO
    · exact Finset.mem_singleton.mp hu ▸ hcO
  have hrem_ne : ((ce.O.bundle k) \ {b, c}).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hbc]
    omega
  obtain ⟨w, hw⟩ := hrem_ne
  obtain ⟨hwO, hwnot⟩ := Finset.mem_sdiff.mp hw
  have hwb : w ≠ b := fun h ↦ hwnot (by simp [h])
  have hwc : w ≠ c := fun h ↦ hwnot (by simp [h])
  have hsub3 : ({b, c, w} : Finset (Fin ce.m)) ⊆ ce.O.bundle k := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hbO
    · rcases Finset.mem_insert.mp hu with rfl | hu
      · exact hcO
      · exact Finset.mem_singleton.mp hu ▸ hwO
  have hle3 := (bundleCost_mono ce.hv.nonneg hsub3).trans (ce.hO_cost k)
  rw [bundleCost_insert _ (by simp [hbc, hwb.symm]),
    bundleCost_insert _ (by simp [hwc.symm]), bundleCost_singleton] at hle3
  have hBgt := ce.B_cost_gt j
  rw [hBj, bundleCost_insert _ (by simp [hbc]), bundleCost_singleton] at hBgt
  linarith [ce.hx_min w]

/-- At most one non-`A` FFD bin has exactly one item `> t`. -/
theorem card_single_gt_le_one (ce : MinBinPackingCE) (t : ℝ) :
    (ce.nonAFfdIdx.filter fun j ↦
      ((ce.B j).filter fun b ↦ t < ce.v b).card = 1).card ≤ 1 := by
  classical
  set P : Fin ce.n → Prop := fun j ↦ ((ce.B j).filter fun b ↦ t < ce.v b).card = 1
  by_contra h2
  have hgt1 : 1 < (ce.nonAFfdIdx.filter P).card := by dsimp only [P]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  obtain ⟨hj₁_nA, hcard₁⟩ := Finset.mem_filter.mp hj₁
  obtain ⟨hj₂_nA, hcard₂⟩ := Finset.mem_filter.mp hj₂
  obtain ⟨b₁, hb₁_eq⟩ := Finset.card_eq_one.mp hcard₁
  obtain ⟨b₂, hb₂_eq⟩ := Finset.card_eq_one.mp hcard₂
  have hb₁_mem : b₁ ∈ (ce.B j₁).filter fun b ↦ t < ce.v b :=
    hb₁_eq ▸ Finset.mem_singleton_self b₁
  have hb₂_mem : b₂ ∈ (ce.B j₂).filter fun b ↦ t < ce.v b :=
    hb₂_eq ▸ Finset.mem_singleton_self b₂
  have hb₁B := (Finset.mem_filter.mp hb₁_mem).1
  have hb₂B := (Finset.mem_filter.mp hb₂_mem).1
  have hb₂_gt : t < ce.v b₂ := (Finset.mem_filter.mp hb₂_mem).2
  have hb₂_not : ∀ r : Fin ce.n, r ≤ j₁ → b₂ ∉ ce.B r := fun r hri hcr ↦
    Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hlt))) hcr hb₂B
  have hrej := ce.ffd_reject_of_later hb₂_not
  have hfilt_sub : (ce.B j₁).filter (fun d ↦ ce.v b₂ ≤ ce.v d) ⊆ {b₁} := by
    intro d hd
    obtain ⟨hdB, hdb⟩ := Finset.mem_filter.mp hd
    rw [← hb₁_eq]
    exact Finset.mem_filter.mpr ⟨hdB, lt_of_lt_of_le hb₂_gt hdb⟩
  have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
  rw [bundleCost_singleton] at hle
  linarith [ce.mem_nonAFfd_le_half hj₁_nA hb₁B, ce.mem_nonAFfd_le_half hj₂_nA hb₂B]

/-- If `j_t2 ∈ nonAFfdIdx` is a 2-item bin `{b_t2, c_0}` with `1/3 < v b_t2` and `v c_0 ≤ 1/3`,
then every non-`A` FFD item `b` with `1/3 < v b` satisfies `v b_t2 ≤ v b`. -/
theorem all_nonA_B_ge_bt2 (ce : MinBinPackingCE) {j_t2 : Fin ce.n}
    (hj_t2 : j_t2 ∈ ce.nonAFfdIdx) {b_t2 c_0 : Fin ce.m}
    (hBj : ce.B j_t2 = {b_t2, c_0}) (hb_gt : (1 / 3 : ℝ) < ce.v b_t2) (hc_le : ce.v c_0 ≤ 1 / 3) :
    ∀ j ∈ ce.nonAFfdIdx, ∀ b ∈ ce.B j, (1 / 3 : ℝ) < ce.v b → ce.v b_t2 ≤ ce.v b := by
  intro j hj b hb hbt
  by_contra hlt
  have hblt : ce.v b < ce.v b_t2 := lt_of_not_ge hlt
  have hne_j : j ≠ j_t2 := by
    rintro rfl
    rw [hBj] at hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · linarith
    · rw [Finset.mem_singleton.mp hb] at hbt; linarith
  rcases lt_or_gt_of_ne hne_j with hlt_j | hgt_j
  · have hbt2_not : ∀ r : Fin ce.n, r ≤ j → b_t2 ∉ ce.B r := fun r hr hmem ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hlt_j))) hmem
        (hBj ▸ Finset.mem_insert_self b_t2 {c_0})
    have hrej := ce.ffd_reject_of_later hbt2_not
    have hcard_ge2 : 2 ≤ ((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).card := by
      by_contra hle1
      have h1 : ((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).card ≤ 1 := by omega
      have hcost_le : bundleCost ce.v ((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d) ≤ 1 / 2 := by
        rw [bundleCost_eq_sum]
        have h1r : (((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).card : ℝ) ≤ 1 := by
          exact_mod_cast h1
        calc ∑ d ∈ (ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d, ce.v d
            ≤ ∑ _d ∈ (ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d, (1 / 2 : ℝ) :=
              Finset.sum_le_sum fun d hd ↦ ce.mem_nonAFfd_le_half hj (Finset.mem_filter.mp hd).1
          _ = (((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).card : ℝ) * (1 / 2 : ℝ) := by simp
          _ ≤ 1 / 2 := by linarith
      linarith [ce.mem_nonAFfd_le_half hj_t2 (hBj ▸ Finset.mem_insert_self b_t2 {c_0})]
    have hb_not : b ∉ (ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d := by
      rw [Finset.mem_filter]; rintro ⟨_, hle⟩; linarith
    have hsub : insert b ((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d) ⊆ ce.B j :=
      Finset.insert_subset hb (Finset.filter_subset _ _)
    have hle := (bundleCost_mono ce.hv.nonneg hsub).trans (ce.B_cost_le j)
    rw [bundleCost_insert _ hb_not] at hle
    have hge2 : (2 : ℝ) * (1 / 3 : ℝ) <
        bundleCost ce.v ((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d) := by
      rw [bundleCost_eq_sum]
      have h2r : (2 : ℝ) ≤ (((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).card : ℝ) := by
        exact_mod_cast hcard_ge2
      have hne_f : ((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).Nonempty :=
        Finset.card_pos.mp (by omega)
      calc (2 : ℝ) * (1 / 3 : ℝ)
          ≤ (((ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d).card : ℝ) * (1 / 3 : ℝ) := by linarith
        _ = ∑ _d ∈ (ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d, (1 / 3 : ℝ) := by simp
        _ < ∑ d ∈ (ce.B j).filter fun d ↦ ce.v b_t2 ≤ ce.v d, ce.v d :=
            Finset.sum_lt_sum_of_nonempty hne_f fun d hd ↦
              lt_of_lt_of_le hb_gt (Finset.mem_filter.mp hd).2
    linarith
  · have hb_not : ∀ r : Fin ce.n, r ≤ j_t2 → b ∉ ce.B r := fun r hr hmem ↦
      Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hr hgt_j))) hmem hb
    have hrej := ce.ffd_reject_of_later hb_not
    have hfilt_sub : (ce.B j_t2).filter (fun d ↦ ce.v b ≤ ce.v d) ⊆ {b_t2} := by
      intro d hd
      obtain ⟨hdB, hdb⟩ := Finset.mem_filter.mp hd
      rw [hBj] at hdB
      rcases Finset.mem_insert.mp hdB with rfl | hdB
      · exact Finset.mem_singleton_self d
      · rw [Finset.mem_singleton.mp hdB] at hdb; linarith
    have hle := bundleCost_mono ce.hv.nonneg hfilt_sub
    rw [bundleCost_singleton] at hle
    linarith [ce.mem_nonAFfd_le_half hj_t2 (hBj ▸ Finset.mem_insert_self b_t2 {c_0}),
      ce.mem_nonAFfd_le_half hj hb]

/-- At most one non-`A` FFD bin has no item `> 1/3`, at least one item `> (1-x)/3`, and at least
one item `≤ (1-x)/3`. -/
theorem card_Cbg_trans_le_one (ce : MinBinPackingCE) :
    (ce.nonAFfdIdx.filter fun j ↦
      (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
      (∃ u ∈ ce.B j, (1 - ce.v ce.x) / 3 < ce.v u) ∧
      (∃ u ∈ ce.B j, ce.v u ≤ (1 - ce.v ce.x) / 3)).card ≤ 1 := by
  classical
  set P : Fin ce.n → Prop := fun j ↦
    (∀ u ∈ ce.B j, ce.v u ≤ 1 / 3) ∧
    (∃ u ∈ ce.B j, (1 - ce.v ce.x) / 3 < ce.v u) ∧
    (∃ u ∈ ce.B j, ce.v u ≤ (1 - ce.v ce.x) / 3)
  by_contra h2
  have hgt1 : 1 < (ce.nonAFfdIdx.filter P).card := by dsimp only [P]; omega
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp hgt1
  wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this j₂ hj₂ j₁ hj₁ hne.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  obtain ⟨_, hall₁, _, ⟨d₁, hd₁B, hd₁_le⟩⟩ := Finset.mem_filter.mp hj₁
  obtain ⟨_, hall₂, ⟨c₂, hc₂B, hc₂_gt⟩, _⟩ := Finset.mem_filter.mp hj₂
  have hc₂_not : ∀ r : Fin ce.n, r ≤ j₁ → c₂ ∉ ce.B r := fun r hri hcr ↦
    Finset.disjoint_left.mp (ce.B_disjoint (ne_of_lt (lt_of_le_of_lt hri hlt))) hcr hc₂B
  have hrej := ce.ffd_reject_of_later hc₂_not
  have hcard_le2 : ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card ≤ 2 := by
    by_contra h3
    have hge3 : (3 : ℝ) ≤ (((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card : ℝ) := by
      exact_mod_cast (by omega : 3 ≤ _)
    have hdisj : Disjoint ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d) {d₁} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_filter]
      rintro ⟨_, hle⟩; linarith
    have hsub_u : ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d) ∪ {d₁} ⊆ ce.B j₁ :=
      Finset.union_subset (Finset.filter_subset _ _) (Finset.singleton_subset_iff.mpr hd₁B)
    have hcost_u := (bundleCost_mono ce.hv.nonneg hsub_u).trans (ce.B_cost_le j₁)
    rw [bundleCost_union ce.v hdisj, bundleCost_singleton] at hcost_u
    have hgt_f : 3 * ((1 - ce.v ce.x) / 3) <
        bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d) := by
      rw [bundleCost_eq_sum]
      have hne_f : ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).Nonempty :=
        Finset.card_pos.mp (by omega)
      calc 3 * ((1 - ce.v ce.x) / 3)
          ≤ (((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card : ℝ) * ((1 - ce.v ce.x) / 3) := by
            nlinarith [ce.cost_le_one ce.x]
        _ = ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d, ((1 - ce.v ce.x) / 3) := by simp
        _ < ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d, ce.v d :=
            Finset.sum_lt_sum_of_nonempty hne_f fun d hd ↦
              lt_of_lt_of_le hc₂_gt (Finset.mem_filter.mp hd).2
    linarith [ce.hx_min d₁]
  have hcost_le : bundleCost ce.v ((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d) ≤ 2 / 3 := by
    rw [bundleCost_eq_sum]
    have h2r : (((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card : ℝ) ≤ 2 := by
      exact_mod_cast hcard_le2
    calc ∑ d ∈ (ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d, ce.v d
        ≤ ∑ _d ∈ (ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d, (1 / 3 : ℝ) :=
          Finset.sum_le_sum fun d hd ↦ hall₁ d (Finset.mem_filter.mp hd).1
      _ = (((ce.B j₁).filter fun d ↦ ce.v c₂ ≤ ce.v d).card : ℝ) * (1 / 3 : ℝ) := by simp
      _ ≤ 2 / 3 := by linarith
  linarith [hall₂ c₂ hc₂B]

end MinBinPackingCE

end Papers.arxiv_2411_04391
