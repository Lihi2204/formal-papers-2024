module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.PeakUpRuns
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Data.List.Rotate
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Cycle Lemma on Dyck Words and Peak Up-Run Enumeration

This module establishes the Cycle Lemma counting identity for Dyck words of semilength $N$ whose
`peakUpRuns` composition satisfies any permutation-invariant predicate `Q`
(`card_dyckWord_filter_mul_add_one`), together with stars-and-bars and multinomial list-counting
equivalences (`compEquivBoolList`, `card_boolList_count`, `card_list_ofList_eq_countPerms`,
`prod_factorial_mul_countPerms`).

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860`,
Section 2, lines 273–296).
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Order TauCeti DyckStep
open scoped Nat

/-! ### Cycle Lemma on token lists and bijection to Dyck words -/

private inductive CycleToken : Type | chunk (c : ℕ) | down deriving DecidableEq
private def tokenWeight : CycleToken → ℤ | .chunk c => (c : ℤ) - 1 | .down => -1
private def chunkVal : CycleToken → Option ℕ | .chunk c => some c | .down => none
private def weightSum (L : List CycleToken) : ℤ := (L.map tokenWeight).sum
private def IsPositiveTokens (L : List CycleToken) : Prop :=
  ∀ t ∈ L, match t with | .chunk c => 1 ≤ c | .down => True
private def IsValidCycleTokenList (L : List CycleToken) : Prop :=
  (∀ k : ℕ, k < L.length → 0 ≤ weightSum (L.take k)) ∧ weightSum L = -1

@[simp] private lemma weightSum_cons (t : CycleToken) (L : List CycleToken) :
    weightSum (t :: L) = tokenWeight t + weightSum L := by simp [weightSum]
@[simp] private lemma weightSum_append (L₁ L₂ : List CycleToken) :
    weightSum (L₁ ++ L₂) = weightSum L₁ + weightSum L₂ := by simp [weightSum]
private lemma weightSum_rotate (L : List CycleToken) (r : ℕ) :
    weightSum (L.rotate r) = weightSum L := ((List.rotate_perm L r).map tokenWeight).sum_eq

private lemma weightSum_eq_sum_sub (L : List CycleToken) :
    weightSum L = ((L.filterMap chunkVal).sum : ℤ) - (L.length : ℤ) := by
  induction L with
  | nil => simp [weightSum]
  | cons t L ih => cases t <;> simp only [weightSum_cons, tokenWeight, List.filterMap_cons,
      chunkVal, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih] <;> omega

private lemma not_valid_rotate_of_lt {L : List CycleToken} (hL : IsValidCycleTokenList L)
    {d : ℕ} (hd0 : 0 < d) (hd : d < L.length) : ¬ IsValidCycleTokenList (L.rotate d) := by
  intro hrot; have h1 := hL.1 d hd
  have h2 := hrot.1 (L.length - d) (by rw [List.length_rotate]; omega)
  have htake : (L.rotate d).take (L.length - d) = L.drop d := by
    rw [List.rotate_eq_drop_append_take hd.le, List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp)]
  have hsplit := congrArg weightSum (List.take_append_drop d L)
  rw [htake] at h2; rw [weightSum_append, hL.2] at hsplit; omega

private lemma isValid_rotate_firstMin {L : List CycleToken} (hw : weightSum L = -1)
    {r : Fin L.length}
    (hr_le : ∀ i : Fin L.length, weightSum (L.take r.val) ≤ weightSum (L.take i.val))
    (hr_lt : ∀ i : Fin L.length, i < r → weightSum (L.take r.val) < weightSum (L.take i.val)) :
    IsValidCycleTokenList (L.rotate r.val) := by
  refine ⟨fun k hk ↦ ?_, (weightSum_rotate L r.val).trans hw⟩
  rw [List.length_rotate] at hk; rw [List.rotate_eq_drop_append_take r.isLt.le]
  by_cases hsum_lt : r.val + k < L.length
  · rw [List.take_append_of_le_length (by simp; omega)]
    have hadd := congrArg weightSum (List.take_add (i := r.val) (j := k) (l := L))
    rw [weightSum_append] at hadd; have := hr_le ⟨r.val + k, hsum_lt⟩; dsimp only at this; omega
  · have htake : (L.drop r.val ++ L.take r.val).take k =
        L.drop r.val ++ L.take (r.val + k - L.length) := by
      rw [List.take_append, List.take_of_length_le (by simp; omega), List.length_drop,
        List.take_take, min_eq_left (by omega)]; congr 2; omega
    have hsplit := congrArg weightSum (List.take_append_drop r.val L)
    rw [weightSum_append, hw] at hsplit
    have hlt := hr_lt ⟨r.val + k - L.length, by omega⟩ (Fin.lt_def.mpr (by dsimp only; omega))
    change weightSum (L.take r.val) < weightSum (L.take (r.val + k - L.length)) at hlt
    rw [htake, weightSum_append]; omega

private theorem exists_unique_valid_rotation {L : List CycleToken} (hpos : 0 < L.length)
    (hw : weightSum L = -1) : ∃! r : Fin L.length, IsValidCycleTokenList (L.rotate r.val) := by
  let s : Fin L.length → ℤ := fun i ↦ weightSum (L.take i.val)
  obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ s ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let S : Finset (Fin L.length) := Finset.univ.filter fun i ↦ ∀ j : Fin L.length, s i ≤ s j
  let r : Fin L.length :=
    S.min' ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j ↦ hm j (by simp)⟩⟩
  have hr_le : ∀ i : Fin L.length, s r ≤ s i := (Finset.mem_filter.mp (Finset.min'_mem S _)).2
  have hr_lt : ∀ i : Fin L.length, i < r → s r < s i := fun i hir ↦ by
    by_contra! hle
    exact hir.not_ge (Finset.min'_le S i (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun j ↦ hle.trans (hr_le j)⟩))
  have hr_val := isValid_rotate_firstMin hw hr_le hr_lt
  have hrot_nv : ∀ {a b : Fin L.length}, IsValidCycleTokenList (L.rotate a.val) → a < b →
      ¬ IsValidCycleTokenList (L.rotate b.val) := fun {a b} ha hab hb ↦ by
    have hrot : (L.rotate a.val).rotate (b.val - a.val) = L.rotate b.val := by
      rw [List.rotate_rotate, Nat.add_sub_cancel' (Fin.le_def.mp hab.le)]
    exact not_valid_rotate_of_lt ha (Nat.sub_pos_of_lt (Fin.lt_def.mp hab))
      (by rw [List.length_rotate]; have := Fin.lt_def.mp hab; omega) (hrot ▸ hb)
  refine ⟨r, hr_val, fun r' hr' ↦ ?_⟩
  rcases lt_trichotomy r' r with hlt | rfl | hgt
  exacts [absurd hr_val (hrot_nv hr' hlt), rfl, absurd hr' (hrot_nv hr_val hgt)]

private noncomputable def cycleRotationEquiv {N : ℕ} (P : List CycleToken → Prop)
    (hLen : ∀ L, P L → L.length = N + 1) (hWt : ∀ L, P L → weightSum L = -1)
    (hRot : ∀ L r, P L → P (L.rotate r)) :
    {L : List CycleToken // P L} ≃
      Fin (N + 1) × {L : List CycleToken // P L ∧ IsValidCycleTokenList L} := by
  classical
  let ex : ∀ L, P L → ∃! r : Fin L.length, IsValidCycleTokenList (L.rotate r.val) :=
    fun L hPL ↦ exists_unique_valid_rotation (by rw [hLen L hPL]; omega) (hWt L hPL)
  let rotIdx : ∀ L, P L → Fin (N + 1) :=
    fun L hPL ↦ finCongr (hLen L hPL) (Classical.choose (ex L hPL))
  exact
    { toFun := fun L ↦ let r := rotIdx L.1 L.2
        (r, ⟨L.1.rotate r.val, hRot L.1 r.val L.2, (Classical.choose_spec (ex L.1 L.2)).1⟩)
      invFun := fun p ↦ ⟨p.2.1.rotate (N + 1 - p.1.val), hRot p.2.1 _ p.2.2.1⟩
      left_inv := fun (L : {L : List CycleToken // P L}) ↦ Subtype.ext <| by
        dsimp only; have hlen := hLen L.1 L.2
        rw [List.rotate_rotate, show (rotIdx L.1 L.2).val + (N + 1 - (rotIdx L.1 L.2).val) =
          L.1.length by omega, List.rotate_length]
      right_inv := fun ⟨r, ⟨L', hPL', hval'⟩⟩ ↦ by
        dsimp only; have hlen' := hLen L' hPL'; set L0 := L'.rotate (N + 1 - r.val)
        have hPL0 := hRot L' (N + 1 - r.val) hPL'; have hlen0 := hLen L0 hPL0
        have hrot_back : L0.rotate r.val = L' := by
          dsimp only [L0]; rw [List.rotate_rotate,
            show N + 1 - r.val + r.val = L'.length by omega, List.rotate_length]
        have hEq : rotIdx L0 hPL0 = r := Fin.ext (congrArg Fin.val ((Classical.choose_spec
          (ex L0 hPL0)).2 ⟨r.val, by omega⟩ (hrot_back ▸ hval'))).symm
        refine Prod.ext hEq (Subtype.ext ?_); dsimp only; rw [hEq]; exact hrot_back }

private def expandToken : CycleToken → List DyckStep
  | .chunk c => List.replicate c U ++ [D] | .down => [D]
private def expandTokens (L : List CycleToken) : List DyckStep := L.flatMap expandToken
private lemma expandTokens_cons (t : CycleToken) (L : List CycleToken) :
    expandTokens (t :: L) = expandToken t ++ expandTokens L := rfl
private def tokensOfStepsAux : ℕ → List DyckStep → List CycleToken
  | 0, [] => [] | c + 1, [] => [.chunk (c + 1)]
  | 0, D :: rest => .down :: tokensOfStepsAux 0 rest
  | c + 1, D :: rest => .chunk (c + 1) :: tokensOfStepsAux 0 rest
  | c, U :: rest => tokensOfStepsAux (c + 1) rest
private lemma count_U_expandTokens (L : List CycleToken) :
    (expandTokens L).count U = (L.filterMap chunkVal).sum := by
  induction L with | nil => rfl | cons t L ih =>
    cases t <;> simp [expandTokens_cons, expandToken, List.filterMap_cons, chunkVal, ih]
private lemma count_D_expandTokens (L : List CycleToken) : (expandTokens L).count D = L.length := by
  induction L with | nil => rfl | cons t L ih =>
    cases t <;> simp [expandTokens_cons, expandToken, List.count_replicate, ih]

private lemma count_D_le_count_U_expandTokens_aux : ∀ (L : List CycleToken) (b : ℕ),
    (∀ k ≤ L.length, (0 : ℤ) ≤ (b : ℤ) + weightSum (L.take k)) →
    ∀ t : ℕ, ((expandTokens L).take t).count D ≤ b + ((expandTokens L).take t).count U
  | [], _, _, _ => by simp [expandTokens]
  | t₀ :: L, b, hbal, t => by
    have hb1 : (0 : ℤ) ≤ (b : ℤ) + tokenWeight t₀ := by simpa [weightSum] using hbal 1 (by simp)
    let b' : ℕ := ((b : ℤ) + tokenWeight t₀).toNat
    have hb' : (b' : ℤ) = (b : ℤ) + tokenWeight t₀ := Int.toNat_of_nonneg hb1
    rw [expandTokens_cons]
    by_cases ht : t < (expandToken t₀).length
    · have h0 : ((expandToken t₀).take t).count D = 0 := by
        cases t₀ with
        | down => rw [show t = 0 by simp [expandToken] at ht; omega]; rfl
        | chunk c =>
          simp only [expandToken, List.length_append, List.length_replicate,
            List.length_singleton] at ht
          rw [expandToken, List.take_append_of_le_length (by simp; omega), List.take_replicate,
            List.count_replicate]; simp
      rw [List.take_append_of_le_length ht.le, h0]; exact Nat.zero_le _
    · rw [List.take_append, List.take_of_length_le (not_lt.mp ht), List.count_append,
        List.count_append]
      have ih_t := count_D_le_count_U_expandTokens_aux L b' (fun k hk ↦ by
        have h := hbal (k + 1) (by simp only [List.length_cons]; omega)
        simp only [List.take_succ_cons, weightSum_cons] at h; omega) (t - (expandToken t₀).length)
      have hdiff : ((expandToken t₀).count U : ℤ) - ((expandToken t₀).count D : ℤ) =
          tokenWeight t₀ := by cases t₀ <;> simp [expandToken, tokenWeight, List.count_replicate]
      omega

private lemma eq_dropLast_append_down {L : List CycleToken} (hpos : IsPositiveTokens L)
    (hval : IsValidCycleTokenList L) :
    L = L.dropLast ++ [.down] ∧
      (∀ k ≤ L.dropLast.length, 0 ≤ weightSum (L.dropLast.take k)) := by
  have hne : L ≠ [] := fun hnil ↦ by have h2 := hval.2; rw [hnil, weightSum] at h2; cases h2
  have hEq : L = L.dropLast ++ [L.getLast hne] := (List.dropLast_append_getLast hne).symm
  have hlen : L.dropLast.length < L.length := by
    rw [List.length_dropLast]; have := List.length_pos_iff.mpr hne; omega
  have hpre : 0 ≤ weightSum L.dropLast :=
    (show L.take L.dropLast.length = L.dropLast from by
      conv_lhs => rw [hEq]; exact List.take_left' (by simp)) ▸ hval.1 L.dropLast.length hlen
  have htot := hval.2; conv_lhs at htot => rw [hEq]
  rw [weightSum_append, weightSum_cons, show weightSum [] = 0 from rfl, add_zero] at htot
  have hlast : L.getLast hne = .down := by
    cases htl : L.getLast hne with
    | down => rfl
    | chunk c =>
      have hc := hpos (.chunk c) (htl ▸ List.getLast_mem hne); dsimp only at hc
      have : tokenWeight (.chunk c) = (c : ℤ) - 1 := rfl; rw [htl] at htot; omega
  rw [hlast] at hEq
  refine ⟨hEq, fun k hk ↦ ?_⟩
  rcases Nat.lt_or_eq_of_le hk with hlt | rfl
  · have h := hval.1 k (lt_trans hlt hlen); conv_rhs at h => rw [hEq]
    rwa [List.take_append_of_le_length hk] at h
  · rwa [List.take_length]

private def peakIndicesAux (offset : ℕ) : List CycleToken → List ℕ
  | [] => [] | .down :: L => peakIndicesAux (offset + 1) L
  | .chunk c :: L => (offset + c - 1) :: peakIndicesAux (offset + c + 1) L

private lemma offset_le_mem_peakIndicesAux : ∀ (offset : ℕ) (L : List CycleToken),
    IsPositiveTokens L → ∀ k ∈ peakIndicesAux offset L, offset ≤ k
  | _, [], _, _, hk => by cases hk
  | offset, .down :: L, hpos, k, hk => by
    have := offset_le_mem_peakIndicesAux (offset + 1) L
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) k hk; omega
  | offset, .chunk c :: L, hpos, k, hk => by
    have hc := hpos (.chunk c) (List.mem_cons_self ..); dsimp only at hc
    rcases List.mem_cons.mp hk with rfl | hm; · omega
    · have := offset_le_mem_peakIndicesAux (offset + c + 1) L
        (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) k hm; omega

private lemma pairwise_lt_peakIndicesAux : ∀ (offset : ℕ) (L : List CycleToken),
    IsPositiveTokens L → (peakIndicesAux offset L).Pairwise (· < ·)
  | _, [], _ => by simp [peakIndicesAux]
  | offset, .down :: L, hpos =>
    pairwise_lt_peakIndicesAux (offset + 1) L (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
  | offset, .chunk c :: L, hpos => by
    have hc := hpos (.chunk c) (List.mem_cons_self ..); dsimp only at hc
    exact List.pairwise_cons.mpr ⟨fun k hk ↦ by
      have := offset_le_mem_peakIndicesAux (offset + c + 1) L
        (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) k hk; omega,
      pairwise_lt_peakIndicesAux (offset + c + 1) L
        (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))⟩

private lemma getElem?_chunk_prefix (pre suf : List DyckStep) (c k : ℕ)
    (hk1 : pre.length ≤ k) (hk2 : k < pre.length + c + 1) :
    ((pre ++ (List.replicate c U ++ [D])) ++ suf)[k]? =
      if k < pre.length + c then some U else some D := by
  rw [List.append_assoc, List.getElem?_append_right hk1,
    List.getElem?_append_left (by simp; omega)]
  split_ifs with h
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
    simp [show k - pre.length < c by omega]
  · rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show k - pre.length - c = 0 by omega]; rfl

private lemma mem_peakIndicesAux_iff : ∀ (L : List CycleToken) (pre : List DyckStep),
    IsPositiveTokens L → ∀ k : ℕ,
    (pre.length ≤ k ∧ (pre ++ expandTokens L)[k]? = some U ∧
      (pre ++ expandTokens L)[k + 1]? = some D) ↔ k ∈ peakIndicesAux pre.length L
  | [], pre, _, k => by
    simp only [expandTokens, List.flatMap_nil, List.append_nil, peakIndicesAux, List.not_mem_nil,
      iff_false, not_and]; intro hk hU; rw [List.getElem?_eq_none hk] at hU; cases hU
  | .down :: L, pre, hpos, k => by
    have ih := mem_peakIndicesAux_iff L (pre ++ [D])
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) k
    simp only [List.length_append, List.length_singleton] at ih
    rw [show pre ++ expandTokens (.down :: L) = (pre ++ [D]) ++ expandTokens L from by
      simp [expandTokens_cons, expandToken, List.append_assoc], peakIndicesAux, ← ih]
    refine ⟨fun ⟨hle, hU, hD⟩ ↦ ⟨?_, hU, hD⟩, fun ⟨hle, hU, hD⟩ ↦ ⟨by omega, hU, hD⟩⟩
    rcases eq_or_lt_of_le hle with rfl | _
    · have hget : ((pre ++ [D]) ++ expandTokens L)[pre.length]? = some D := by
        rw [List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
      rw [hget] at hU; cases hU
    · omega
  | .chunk c :: L, pre, hpos, k => by
    have hc := hpos (.chunk c) (List.mem_cons_self ..); dsimp only at hc
    let pre' := pre ++ (List.replicate c U ++ [D])
    have ih := mem_peakIndicesAux_iff L pre' (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)) k
    rw [show pre'.length = pre.length + c + 1 by simp [pre']; omega] at ih
    rw [show pre ++ expandTokens (.chunk c :: L) = pre' ++ expandTokens L from by
      simp [pre', expandTokens_cons, expandToken, List.append_assoc], peakIndicesAux,
      List.mem_cons, ← ih]
    by_cases hge : pre.length + c + 1 ≤ k
    · exact ⟨fun ⟨_, h⟩ ↦ Or.inr ⟨hge, h⟩, fun h ↦ h.elim (by omega) fun ⟨_, h⟩ ↦ ⟨by omega, h⟩⟩
    · refine ⟨fun ⟨hle, hU, hD⟩ ↦ Or.inl ?_, ?_⟩
      · have g0 := getElem?_chunk_prefix pre (expandTokens L) c k hle (by omega)
        by_cases h0 : k < pre.length + c
        · have g1 := getElem?_chunk_prefix pre (expandTokens L) c (k + 1) (by omega) (by omega)
          by_cases h1 : k + 1 < pre.length + c
          · simp only [h1, ↓reduceIte] at g1
            change (pre' ++ expandTokens L)[k + 1]? = some U at g1; rw [g1] at hD; cases hD
          · omega
        · simp only [h0, ↓reduceIte] at g0
          change (pre' ++ expandTokens L)[k]? = some D at g0; rw [g0] at hU; cases hU
      · rintro (rfl | ⟨_, _, _⟩)
        · exact ⟨by omega,
            by simpa [pre', show pre.length + c - 1 < pre.length + c by omega] using
              getElem?_chunk_prefix pre (expandTokens L) c (pre.length + c - 1) (by omega)
                (by omega),
            by simpa [pre', show ¬ pre.length + c - 1 + 1 < pre.length + c by omega] using
              getElem?_chunk_prefix pre (expandTokens L) c (pre.length + c - 1 + 1) (by omega)
                (by omega)⟩
        · omega

private lemma map_count_U_peakIndicesAux : ∀ (L : List CycleToken) (pre : List DyckStep),
    IsPositiveTokens L →
    (peakIndicesAux pre.length L).map (fun k ↦ ((pre ++ expandTokens L).take (k + 1)).count U) =
      partialSums (pre.count U) (L.filterMap chunkVal)
  | [], _, _ => by simp [peakIndicesAux, chunkVal]
  | .down :: L, pre, hpos => by
    have ih := map_count_U_peakIndicesAux L (pre ++ [D])
      (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
    rw [List.length_append, List.length_singleton,
      show (pre ++ [D]).count U = pre.count U by simp] at ih
    simpa [peakIndicesAux, expandTokens_cons, expandToken, List.append_assoc,
      List.filterMap_cons, chunkVal] using ih
  | .chunk c :: L, pre, hpos => by
    have hc := hpos (.chunk c) (List.mem_cons_self ..); dsimp only at hc
    let pre' := pre ++ (List.replicate c U ++ [D])
    have ih := map_count_U_peakIndicesAux L pre' (fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
    rw [show pre'.length = pre.length + c + 1 by simp [pre']; omega,
      show pre'.count U = pre.count U + c by simp [pre', List.count_append]] at ih
    have hhead : ((pre' ++ expandTokens L).take (pre.length + c - 1 + 1)).count U =
        pre.count U + c := by
      rw [show pre.length + c - 1 + 1 = pre.length + c by omega,
        show pre' ++ expandTokens L = (pre ++ List.replicate c U) ++ (D :: expandTokens L) from by
          simp [pre', List.append_assoc],
        List.take_left' (by simp [List.length_append, List.length_replicate]),
        List.count_append, List.count_replicate]; simp
    rw [show pre ++ expandTokens (.chunk c :: L) = pre' ++ expandTokens L from by
      simp [pre', expandTokens_cons, expandToken, List.append_assoc], peakIndicesAux,
      List.map_cons, List.filterMap_cons, chunkVal, partialSums_cons, hhead, ih]

private lemma peakUpRuns_expandTokens (p : DyckWord) (L₀ : List CycleToken)
    (hpos : IsPositiveTokens L₀) (hp : p.toList = expandTokens L₀) :
    peakUpRuns p = L₀.filterMap chunkVal := by
  have hsort : p.peakFinset.sort (· ≤ ·) = peakIndicesAux 0 L₀ :=
    eq_of_pairwise_lt_ext p.peakFinset.sortedLT_sort.pairwise (pairwise_lt_peakIndicesAux 0 L₀ hpos)
      fun k ↦ by
        rw [Finset.mem_sort, DyckWord.mem_peakFinset, DyckWord.isPeak_def, hp]
        simpa using mem_peakIndicesAux_iff L₀ [] hpos k
  have hmap := map_count_U_peakIndicesAux L₀ [] hpos
  simp only [List.length_nil, List.nil_append, List.count_nil] at hmap
  rw [peakUpRuns_eq_adjDiffs, hsort, hp, hmap, adjDiffs_partialSums]

private def EndsInD (l : List DyckStep) : Prop := ∀ h : l ≠ [], l.getLast h = D
private lemma endsInD_tail {s : DyckStep} {l : List DyckStep} (h : EndsInD (s :: l)) :
    EndsInD l := fun hne ↦ by simpa [List.getLast_cons hne] using h (by simp)

private lemma length_tokensOfStepsAux : ∀ (c : ℕ) (l : List DyckStep),
    (l = [] → c = 0) → EndsInD l → (tokensOfStepsAux c l).length = l.count D
  | 0, [], _, _ => rfl | _ + 1, [], h0, _ => by cases h0 rfl
  | 0, D :: r, _, hl | _ + 1, D :: r, _, hl => by
    simp [tokensOfStepsAux, length_tokensOfStepsAux 0 r (fun _ ↦ rfl) (endsInD_tail hl)]
  | c, U :: r, _, hl => by
    have hne : r ≠ [] := fun h ↦ by subst h; cases hl (by simp)
    simp only [tokensOfStepsAux, List.count_cons, reduceCtorEq, beq_iff_eq]
    simpa using length_tokensOfStepsAux (c + 1) r (fun h ↦ absurd h hne) (endsInD_tail hl)

private lemma isPositiveTokens_tokensOfStepsAux : ∀ (c : ℕ) (l : List DyckStep),
    IsPositiveTokens (tokensOfStepsAux c l)
  | 0, [] => fun _ h ↦ by cases h
  | _ + 1, [] => fun _ ht ↦ by
    rw [tokensOfStepsAux, List.mem_singleton] at ht; subst ht; dsimp; omega
  | 0, D :: r => fun t ht ↦
    (List.mem_cons.mp ht).elim (fun h ↦ h ▸ trivial) (isPositiveTokens_tokensOfStepsAux 0 r t)
  | _ + 1, D :: r => fun t ht ↦ (List.mem_cons.mp ht).elim
    (fun h ↦ by subst h; dsimp; omega) (isPositiveTokens_tokensOfStepsAux 0 r t)
  | c, U :: r => by simpa [tokensOfStepsAux] using isPositiveTokens_tokensOfStepsAux (c + 1) r

private lemma tokensOfStepsAux_replicate_U : ∀ (m k : ℕ) (l : List DyckStep),
    tokensOfStepsAux k (List.replicate m U ++ l) = tokensOfStepsAux (k + m) l
  | 0, _, _ => rfl | m + 1, k, l => by
    rw [List.replicate_succ, List.cons_append, tokensOfStepsAux,
      tokensOfStepsAux_replicate_U m (k + 1) l, show k + 1 + m = k + (m + 1) by omega]

private lemma tokensOfStepsAux_expandTokens : ∀ (L : List CycleToken),
    IsPositiveTokens L → tokensOfStepsAux 0 (expandTokens L) = L
  | [], _ => rfl
  | .down :: L, hpos => by
    simp only [expandTokens_cons, expandToken, List.singleton_append, tokensOfStepsAux]
    exact congrArg _ (tokensOfStepsAux_expandTokens L
      fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))
  | .chunk c :: L, hpos => by
    have hc := hpos (.chunk c) (List.mem_cons_self ..); dsimp only at hc
    obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
    rw [expandTokens_cons]
    change tokensOfStepsAux 0 ((List.replicate (c' + 1) U ++ [D]) ++ expandTokens L) = _
    rw [List.append_assoc, tokensOfStepsAux_replicate_U, Nat.zero_add, List.singleton_append,
      tokensOfStepsAux]
    exact congrArg _ (tokensOfStepsAux_expandTokens L
      fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx))

private lemma expandTokens_tokensOfStepsAux : ∀ (c : ℕ) (l : List DyckStep),
    (l = [] → c = 0) → EndsInD l → expandTokens (tokensOfStepsAux c l) = List.replicate c U ++ l
  | 0, [], _, _ => rfl | _ + 1, [], h0, _ => by cases h0 rfl
  | 0, D :: r, _, hl => by
    simpa [tokensOfStepsAux, expandTokens_cons, expandToken] using
      expandTokens_tokensOfStepsAux 0 r (fun _ ↦ rfl) (endsInD_tail hl)
  | _ + 1, D :: r, _, hl => by
    have ih := expandTokens_tokensOfStepsAux 0 r (fun _ ↦ rfl) (endsInD_tail hl)
    rw [tokensOfStepsAux, expandTokens_cons, expandToken, ih,
      List.replicate_zero, List.nil_append, List.append_assoc, List.singleton_append]
  | c, U :: r, _, hl => by
    have hne : r ≠ [] := fun h ↦ by subst h; cases hl (by simp)
    have ih := expandTokens_tokensOfStepsAux (c + 1) r (fun h ↦ absurd h hne) (endsInD_tail hl)
    rw [tokensOfStepsAux, ih, List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma tokensOfSteps_dyckWord_valid (p : DyckWord) (hp : p.semilength ≠ 0) :
    let L := tokensOfStepsAux 0 p.toList ++ [.down]
    L.length = p.semilength + 1 ∧ IsPositiveTokens L ∧
      (L.filterMap chunkVal).sum = p.semilength ∧ IsValidCycleTokenList L := by
  have hne : p.toList ≠ [] := DyckWord.toList_ne_nil.mpr fun h0 ↦ hp (h0 ▸ DyckWord.semilength_zero)
  set L₀ := tokensOfStepsAux 0 p.toList
  have hlen₀ : L₀.length = p.semilength := by
    rw [length_tokensOfStepsAux 0 p.toList (fun h ↦ absurd h hne) (fun h ↦ p.getLast_eq_D h),
      ← p.semilength_eq_count_D]
  have hexp : expandTokens L₀ = p.toList := by
    simpa using expandTokens_tokensOfStepsAux 0 p.toList (fun h ↦ absurd h hne)
      (fun h ↦ p.getLast_eq_D h)
  have hsum₀ : (L₀.filterMap chunkVal).sum = p.semilength := by
    rw [← count_U_expandTokens, hexp, p.count_U_eq_count_D, ← p.semilength_eq_count_D]
  have hlen : (L₀ ++ [CycleToken.down]).length = p.semilength + 1 := by simp [hlen₀]
  have hsum : ((L₀ ++ [CycleToken.down]).filterMap chunkVal).sum = p.semilength := by
    rw [List.filterMap_append, List.filterMap_cons, chunkVal, List.filterMap_nil, List.sum_append,
      List.sum_nil, add_zero, hsum₀]
  refine ⟨hlen, fun t ht ↦ (List.mem_append.mp ht).elim
      (isPositiveTokens_tokensOfStepsAux 0 p.toList t)
      (fun h ↦ by rw [List.mem_singleton.mp h]; trivial),
    hsum, ⟨fun k hk ↦ ?_, by rw [weightSum_eq_sum_sub, hsum, hlen]; omega⟩⟩
  rw [List.length_append, List.length_singleton] at hk
  rw [List.take_append_of_le_length (by omega)]
  have hsplit : expandTokens L₀ = expandTokens (L₀.take k) ++ expandTokens (L₀.drop k) := by
    simp only [expandTokens, ← List.flatMap_append, List.take_append_drop]
  have ht : p.toList.take (expandTokens (L₀.take k)).length = expandTokens (L₀.take k) := by
    rw [← hexp, hsplit, List.take_left]
  rw [weightSum_eq_sum_sub, ← count_U_expandTokens, ← count_D_expandTokens, ← ht]
  have hle := p.count_D_le_count_U (expandTokens (L₀.take k)).length; omega

private def validTokensEquivDyckWord (N : ℕ) (hN : 1 ≤ N) :
    {L : List CycleToken //
      L.length = N + 1 ∧ IsPositiveTokens L ∧ (L.filterMap chunkVal).sum = N ∧
        IsValidCycleTokenList L} ≃ {p : DyckWord // p.semilength = N} where
  toFun L :=
    let hdrop := eq_dropLast_append_down L.2.2.1 L.2.2.2.2
    have hlen₀ : L.1.dropLast.length = N := by
      have h := congrArg List.length hdrop.1
      simp only [List.length_append, List.length_singleton] at h; have := L.2.1; omega
    have hsum₀ : (L.1.dropLast.filterMap chunkVal).sum = N := by
      have h := L.2.2.2.1
      conv_lhs at h => rw [hdrop.1, List.filterMap_append, List.filterMap_cons, chunkVal]
      simpa using h
    have hU : (expandTokens L.1.dropLast).count U = N := by rw [count_U_expandTokens, hsum₀]
    have hD : (expandTokens L.1.dropLast).count D = N := by rw [count_D_expandTokens, hlen₀]
    ⟨⟨expandTokens L.1.dropLast, hU.trans hD.symm, fun t ↦ by
      simpa using count_D_le_count_U_expandTokens_aux L.1.dropLast 0
        (fun k hk ↦ by simpa using hdrop.2 k hk) t⟩, hU⟩
  invFun p :=
    have hv := tokensOfSteps_dyckWord_valid p.1 (by rw [p.2]; omega)
    ⟨tokensOfStepsAux 0 p.1.toList ++ [.down],
      hv.1.trans (congrArg (· + 1) p.2), hv.2.1, hv.2.2.1.trans p.2, hv.2.2.2⟩
  left_inv L := Subtype.ext <| by
    dsimp only; have hdrop := eq_dropLast_append_down L.2.2.1 L.2.2.2.2
    have hpos₀ : IsPositiveTokens L.1.dropLast := fun t ht ↦
      L.2.2.1 t (hdrop.1 ▸ List.mem_append_left _ ht)
    change tokensOfStepsAux 0 (expandTokens L.1.dropLast) ++ [.down] = L.1
    rw [tokensOfStepsAux_expandTokens L.1.dropLast hpos₀, ← hdrop.1]
  right_inv p := Subtype.ext <| DyckWord.ext <| by
    dsimp only
    have hne : p.1.toList ≠ [] := DyckWord.toList_ne_nil.mpr fun h0 ↦ by
      have hp2 := p.2; rw [h0, DyckWord.semilength_zero] at hp2; omega
    change expandTokens (tokensOfStepsAux 0 p.1.toList ++ [CycleToken.down]).dropLast = p.1.toList
    rw [List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil]
    simpa using expandTokens_tokensOfStepsAux 0 p.1.toList (fun h ↦ absurd h hne) p.1.getLast_eq_D

private lemma peakUpRuns_validTokensEquivDyckWord (N : ℕ) (hN : 1 ≤ N)
    (L : {L : List CycleToken //
      L.length = N + 1 ∧ IsPositiveTokens L ∧ (L.filterMap chunkVal).sum = N ∧
        IsValidCycleTokenList L}) :
    peakUpRuns (validTokensEquivDyckWord N hN L).1 = L.1.filterMap chunkVal := by
  have hdrop := eq_dropLast_append_down L.2.2.1 L.2.2.2.2
  have hpos₀ : IsPositiveTokens L.1.dropLast := fun t ht ↦
    L.2.2.1 t (hdrop.1 ▸ List.mem_append_left _ ht)
  rw [peakUpRuns_expandTokens _ L.1.dropLast hpos₀ rfl]
  conv_rhs => rw [hdrop.1, List.filterMap_append, List.filterMap_cons, chunkVal]
  simp

/-! ### Stars-and-bars, multinomial counts, and the Cycle Lemma identity -/

private lemma card_pos_prod_factorial (μ : Multiset ℕ) :
    0 < ∏ j ∈ μ.toFinset, (μ.count j)! :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- A multiset of positive natural numbers has cardinality at most its sum. -/
lemma card_le_sum_of_one_le {μ : Multiset ℕ} (hpos : ∀ c ∈ μ, 1 ≤ c) : μ.card ≤ μ.sum := by
  induction μ using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hpos a (Multiset.mem_cons_self _ _)
    have hs := ih fun c hc ↦ hpos c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.card_cons, Multiset.sum_cons]; omega

/-- Fixed-length Boolean lists embed injectively into `Fin n → Bool`. -/
lemma boolListInj (n m : ℕ) :
    Function.Injective (fun bs : {bs : List Bool // bs.length = n ∧ bs.count true = m} ↦
      fun i : Fin n ↦ bs.1[i.val]'(bs.2.1.symm ▸ i.isLt)) :=
  fun ⟨_, h1, _⟩ ⟨_, h2, _⟩ heq ↦ Subtype.ext <|
    List.ext_getElem (h1.trans h2.symm) fun i hi1 _ ↦ congrFun heq ⟨i, h1 ▸ hi1⟩

private def boolListSuccEquiv (n m : ℕ) :
    {bs : List Bool // bs.length = n + 1 ∧ bs.count true = m + 1} ≃
      {bs : List Bool // bs.length = n ∧ bs.count true = m + 1} ⊕
        {bs : List Bool // bs.length = n ∧ bs.count true = m} where
  toFun
    | ⟨[], h1, _⟩ => False.elim (by simp at h1)
    | ⟨false :: t, h1, h2⟩ => Sum.inl ⟨t, by simpa using h1, by simpa using h2⟩
    | ⟨true :: t, h1, h2⟩ => Sum.inr ⟨t, by simpa using h1, by simpa using h2⟩
  invFun := Sum.elim (fun ⟨t, h1, h2⟩ ↦ ⟨false :: t, by simp [h1], by simp [h2]⟩)
    (fun ⟨t, h1, h2⟩ ↦ ⟨true :: t, by simp [h1], by simp [h2]⟩)
  left_inv := fun ⟨bs, h1, _⟩ ↦ by cases bs with | nil => simp at h1 | cons b _ => cases b <;> rfl
  right_inv := fun x ↦ by rcases x with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> rfl

/-- The number of `Bool` lists of length `n` with `m` `true` entries is `n.choose m`. -/
lemma card_boolList_count : ∀ (n m : ℕ)
    [Fintype {bs : List Bool // bs.length = n ∧ bs.count true = m}],
    Fintype.card {bs : List Bool // bs.length = n ∧ bs.count true = m} = n.choose m
  | 0, 0, _ => by
    have : Unique {bs : List Bool // bs.length = 0 ∧ bs.count true = 0} :=
      ⟨⟨⟨[], rfl, rfl⟩⟩, fun ⟨bs, h1, _⟩ ↦ Subtype.ext (List.length_eq_zero_iff.mp h1)⟩
    rw [Fintype.card_unique, Nat.choose_zero_right]
  | 0, m + 1, _ => by
    have : IsEmpty {bs : List Bool // bs.length = 0 ∧ bs.count true = m + 1} :=
      ⟨fun ⟨bs, h1, h2⟩ ↦ by rw [List.length_eq_zero_iff.mp h1] at h2; cases h2⟩
    rw [Fintype.card_eq_zero, Nat.choose_zero_succ]
  | n + 1, 0, _ => by
    have : Unique {bs : List Bool // bs.length = n + 1 ∧ bs.count true = 0} :=
      ⟨⟨⟨List.replicate (n + 1) false, List.length_replicate,
          by rw [List.count_replicate]; simp⟩⟩,
        fun ⟨bs, h1, h2⟩ ↦ Subtype.ext <| List.eq_replicate_iff.mpr ⟨h1, fun b hb ↦ by
          cases b with
          | false => rfl
          | true => exact absurd (List.count_pos_iff.mpr hb) (Nat.not_lt.mpr h2.le)⟩⟩
    rw [Fintype.card_unique, Nat.choose_zero_right]
  | n + 1, m + 1, _ => by
    have : Fintype {bs : List Bool // bs.length = n ∧ bs.count true = m + 1} :=
      Fintype.ofInjective _ (boolListInj n (m + 1))
    have : Fintype {bs : List Bool // bs.length = n ∧ bs.count true = m} :=
      Fintype.ofInjective _ (boolListInj n m)
    rw [Fintype.card_congr (boolListSuccEquiv n m), Fintype.card_sum,
      card_boolList_count n (m + 1), card_boolList_count n m, Nat.choose_succ_succ, add_comm]

private def tokIsChunk : CycleToken → Bool | .chunk _ => true | .down => false
private def mergeTokens : List Bool → List ℕ → List CycleToken
  | [], _ => [] | false :: bs, cs => .down :: mergeTokens bs cs
  | true :: bs, [] => .down :: mergeTokens bs []
  | true :: bs, c :: cs => .chunk c :: mergeTokens bs cs

private lemma length_mergeTokens (bs : List Bool) (cs : List ℕ) :
    (mergeTokens bs cs).length = bs.length := by
  induction bs generalizing cs with
  | nil => rfl | cons b bs ih => cases b <;> cases cs <;> simp [mergeTokens, ih]

private lemma map_tokIsChunk_mergeTokens : ∀ (bs : List Bool) (cs : List ℕ),
    bs.count true = cs.length → (mergeTokens bs cs).map tokIsChunk = bs
  | [], _, _ => rfl | true :: _, [], h => by simp at h
  | false :: bs, cs, h => by
    simp [mergeTokens, tokIsChunk, map_tokIsChunk_mergeTokens bs cs (by simpa using h)]
  | true :: bs, c :: cs, h => by
    simp [mergeTokens, tokIsChunk, map_tokIsChunk_mergeTokens bs cs (by simpa using h)]

private lemma filterMap_mergeTokens : ∀ (bs : List Bool) (cs : List ℕ),
    bs.count true = cs.length → (mergeTokens bs cs).filterMap chunkVal = cs
  | [], [], _ => rfl | [], _ :: _, h => by simp at h | true :: _, [], h => by simp at h
  | false :: bs, cs, h => by
    rw [mergeTokens, List.filterMap_cons, chunkVal]
    exact filterMap_mergeTokens bs cs (by simpa using h)
  | true :: bs, c :: cs, h => by
    rw [mergeTokens, List.filterMap_cons, chunkVal]
    exact congrArg (c :: ·) (filterMap_mergeTokens bs cs (by simpa using h))

private lemma mergeTokens_map_filterMap : ∀ (L : List CycleToken),
    mergeTokens (L.map tokIsChunk) (L.filterMap chunkVal) = L
  | [] => rfl
  | .down :: L => by
    rw [List.map_cons, tokIsChunk, List.filterMap_cons, chunkVal, mergeTokens]
    exact congrArg (.down :: ·) (mergeTokens_map_filterMap L)
  | .chunk c :: L => by
    rw [List.map_cons, tokIsChunk, List.filterMap_cons, chunkVal, mergeTokens]
    exact congrArg (.chunk c :: ·) (mergeTokens_map_filterMap L)

private lemma count_true_map_tokIsChunk (L : List CycleToken) :
    (L.map tokIsChunk).count true = (L.filterMap chunkVal).length := by
  induction L with
  | nil => rfl | cons t L ih => cases t <;> simp [tokIsChunk, List.filterMap_cons, chunkVal, ih]

private def tokensFactorEquiv (N m : ℕ) (Q : List ℕ → Prop) (hQ : ∀ cs, Q cs → cs.length = m) :
    {L : List CycleToken // L.length = N + 1 ∧ Q (L.filterMap chunkVal)} ≃
      {bs : List Bool // bs.length = N + 1 ∧ bs.count true = m} × {cs : List ℕ // Q cs} where
  toFun L :=
    (⟨L.1.map tokIsChunk, by simpa using L.2.1,
        by rw [count_true_map_tokIsChunk, hQ _ L.2.2]⟩, ⟨L.1.filterMap chunkVal, L.2.2⟩)
  invFun p :=
    have hcnt : p.1.1.count true = p.2.1.length := by rw [p.1.2.2, hQ _ p.2.2]
    ⟨mergeTokens p.1.1 p.2.1, (length_mergeTokens _ _).trans p.1.2.1,
      by rw [filterMap_mergeTokens _ _ hcnt]; exact p.2.2⟩
  left_inv L := Subtype.ext (mergeTokens_map_filterMap L.1)
  right_inv p := by
    rcases p with ⟨⟨bs, hbs1, hbs2⟩, ⟨cs, hcs⟩⟩
    have hcnt : bs.count true = cs.length := by rw [hbs2, hQ _ hcs]
    exact Prod.ext (Subtype.ext (map_tokIsChunk_mergeTokens bs cs hcnt))
      (Subtype.ext (filterMap_mergeTokens bs cs hcnt))

private def barsToCompAux (cur : ℕ) : List Bool → List ℕ
  | [] => [cur] | false :: bs => barsToCompAux (cur + 1) bs
  | true :: bs => cur :: barsToCompAux 1 bs
private def compToBarsAux : List ℕ → List Bool
  | [] => [] | [c] => List.replicate (c - 1) false
  | c :: d :: rest => List.replicate (c - 1) false ++ true :: compToBarsAux (d :: rest)

private lemma length_barsToCompAux (cur : ℕ) (bs : List Bool) :
    (barsToCompAux cur bs).length = bs.count true + 1 := by
  induction bs generalizing cur with
  | nil => rfl | cons b bs ih => cases b <;> simp [barsToCompAux, ih]

private lemma one_le_mem_barsToCompAux : ∀ (cur : ℕ) (bs : List Bool),
    1 ≤ cur → ∀ c ∈ barsToCompAux cur bs, 1 ≤ c
  | _, [], hcur, _, hc => by rw [barsToCompAux, List.mem_singleton] at hc; omega
  | cur, false :: bs, _, c, hc =>
    one_le_mem_barsToCompAux (cur + 1) bs (by omega) c (by simpa [barsToCompAux] using hc)
  | _, true :: bs, hcur, c, hc =>
    (List.mem_cons.mp hc).elim (· ▸ hcur) (one_le_mem_barsToCompAux 1 bs le_rfl c)

private lemma sum_barsToCompAux (cur : ℕ) (bs : List Bool) :
    (barsToCompAux cur bs).sum = cur + bs.length := by
  induction bs generalizing cur with
  | nil => simp [barsToCompAux] | cons b bs ih => cases b <;> simp [barsToCompAux, ih] <;> omega

private lemma compToBarsAux_barsToCompAux : ∀ (cur : ℕ) (bs : List Bool),
    1 ≤ cur → compToBarsAux (barsToCompAux cur bs) = List.replicate (cur - 1) false ++ bs
  | _, [], _ => by simp [barsToCompAux, compToBarsAux]
  | cur, false :: bs, _ => by
    rw [barsToCompAux, compToBarsAux_barsToCompAux (cur + 1) bs (by omega),
      show cur + 1 - 1 = (cur - 1) + 1 by omega, List.replicate_succ', List.append_assoc,
      List.singleton_append]
  | cur, true :: bs, _ => by
    have hne : barsToCompAux 1 bs ≠ [] := by
      rw [← List.length_pos_iff, length_barsToCompAux]; omega
    have hcons : ∀ a {cs : List ℕ}, cs ≠ [] →
        compToBarsAux (a :: cs) = List.replicate (a - 1) false ++ true :: compToBarsAux cs := by
      intro a cs h; cases cs <;> [contradiction; rfl]
    rw [barsToCompAux, hcons cur hne, compToBarsAux_barsToCompAux 1 bs le_rfl,
      Nat.sub_self, List.replicate_zero, List.nil_append]

private lemma barsToCompAux_replicate_false (k cur : ℕ) (bs : List Bool) :
    barsToCompAux cur (List.replicate k false ++ bs) = barsToCompAux (cur + k) bs := by
  induction k generalizing cur with
  | zero => simp | succ k ih =>
    rw [List.replicate_succ, List.cons_append, barsToCompAux, ih (cur + 1),
      show cur + 1 + k = cur + (k + 1) by omega]

private lemma barsToCompAux_compToBarsAux : ∀ (cs : List ℕ),
    cs ≠ [] → (∀ c ∈ cs, 1 ≤ c) → barsToCompAux 1 (compToBarsAux cs) = cs
  | [], hne, _ => absurd rfl hne
  | [c], _, hpos => by
    have hc := hpos c (List.mem_singleton.mpr rfl)
    rw [compToBarsAux, ← List.append_nil (List.replicate (c - 1) false),
      barsToCompAux_replicate_false, barsToCompAux]; congr 1; omega
  | c :: d :: rest, _, hpos => by
    have hc := hpos c (List.mem_cons_self ..)
    have ih := barsToCompAux_compToBarsAux (d :: rest) (by simp)
      fun x hx ↦ hpos x (List.mem_cons_of_mem _ hx)
    rw [compToBarsAux, barsToCompAux_replicate_false, barsToCompAux, ih,
      show 1 + (c - 1) = c by omega]

/-- Stars-and-bars equivalence between `m`-part positive compositions of `N` and `Bool` lists of
length `N - 1` containing `m - 1` `true` entries. -/
def compEquivBoolList (N m : ℕ) (hN : 1 ≤ N) (hm : 1 ≤ m) :
    {cs : List ℕ // cs.length = m ∧ (∀ c ∈ cs, 1 ≤ c) ∧ cs.sum = N} ≃
      {bs : List Bool // bs.length = N - 1 ∧ bs.count true = m - 1} where
  toFun cs :=
    have hne : cs.1 ≠ [] := by rw [← List.length_pos_iff, cs.2.1]; omega
    have hrt := barsToCompAux_compToBarsAux cs.1 hne cs.2.2.1
    ⟨compToBarsAux cs.1,
      by have hs := sum_barsToCompAux 1 (compToBarsAux cs.1); rw [hrt, cs.2.2.2] at hs; omega,
      by have hl := length_barsToCompAux 1 (compToBarsAux cs.1); rw [hrt, cs.2.1] at hl; omega⟩
  invFun bs :=
    ⟨barsToCompAux 1 bs.1, by rw [length_barsToCompAux, bs.2.2]; omega,
      one_le_mem_barsToCompAux 1 bs.1 le_rfl, by rw [sum_barsToCompAux, bs.2.1]; omega⟩
  left_inv cs := Subtype.ext (barsToCompAux_compToBarsAux cs.1
    (by rw [← List.length_pos_iff, cs.2.1]; omega) cs.2.2.1)
  right_inv bs := Subtype.ext (by simpa using compToBarsAux_barsToCompAux 1 bs.1 le_rfl)

/-- Lists with a fixed multiset `μ` embed injectively into `Fin μ.card → μ.toFinset`. -/
lemma listOfMultisetInj (μ : Multiset ℕ) :
    Function.Injective
      (fun cs : {cs : List ℕ // Multiset.ofList cs = μ} ↦ fun i : Fin μ.card ↦
        have hl : cs.1.length = μ.card := by rw [← Multiset.coe_card, cs.2]
        (⟨cs.1[i.val]'(by omega),
          Multiset.mem_toFinset.mpr (cs.2 ▸ Multiset.mem_coe.mpr (List.getElem_mem ..))⟩ :
          μ.toFinset)) :=
  fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ heq ↦ Subtype.ext <| by
    have hl1 : c₁.length = μ.card := by rw [← Multiset.coe_card, h1]
    have hl2 : c₂.length = μ.card := by rw [← Multiset.coe_card, h2]
    exact List.ext_getElem (hl1.trans hl2.symm) fun i hi1 _ ↦
      congrArg Subtype.val (congrFun heq ⟨i, hl1 ▸ hi1⟩)

private def mergeVal (a : ℕ) : List Bool → List ℕ → List ℕ
  | [], _ | false :: _, [] => []
  | true :: bs, cs => a :: mergeVal a bs cs | false :: bs, c :: cs => c :: mergeVal a bs cs

private lemma count_true_add_false (bs : List Bool) :
    bs.count true + bs.count false = bs.length := by
  induction bs with | nil => rfl | cons b bs ih => cases b <;> simp <;> omega

private lemma ofList_mergeVal (a : ℕ) : ∀ (bs : List Bool) (cs : List ℕ),
    bs.count false = cs.length →
    Multiset.ofList (mergeVal a bs cs) = Multiset.replicate (bs.count true) a + Multiset.ofList cs
  | [], [], _ => rfl | [], _ :: _, h => by simp at h | false :: _, [], h => by simp at h
  | true :: bs, cs, h => by
    rw [mergeVal, ← Multiset.cons_coe, ofList_mergeVal a bs cs (by simpa using h),
      show (true :: bs).count true = bs.count true + 1 by simp, Multiset.replicate_succ,
      Multiset.cons_add]
  | false :: bs, c :: cs, h => by
    rw [mergeVal, ← Multiset.cons_coe, ofList_mergeVal a bs cs (by simpa using h),
      show (false :: bs).count true = bs.count true by simp, ← Multiset.cons_coe,
      Multiset.add_cons]

private lemma map_beq_mergeVal (a : ℕ) : ∀ (bs : List Bool) (cs : List ℕ),
    bs.count false = cs.length → (∀ c ∈ cs, a ≠ c) → (mergeVal a bs cs).map (· == a) = bs
  | [], [], _, _ => rfl | [], _ :: _, h, _ => by simp at h | false :: _, [], h, _ => by simp at h
  | true :: bs, cs, h, hne => by simp [mergeVal, map_beq_mergeVal a bs cs (by simpa using h) hne]
  | false :: bs, c :: cs, h, hne => by
    have hca : (c == a) = false := beq_false_of_ne (hne c (List.mem_cons_self ..)).symm
    simp [mergeVal, hca, map_beq_mergeVal a bs cs (by simpa using h)
      fun x hx ↦ hne x (List.mem_cons_of_mem _ hx)]

private lemma filter_ne_mergeVal (a : ℕ) : ∀ (bs : List Bool) (cs : List ℕ),
    bs.count false = cs.length → (∀ c ∈ cs, a ≠ c) →
    (mergeVal a bs cs).filter (fun x ↦ decide (a ≠ x)) = cs
  | [], [], _, _ => rfl | [], _ :: _, h, _ => by simp at h | false :: _, [], h, _ => by simp at h
  | true :: bs, cs, h, hne => by
    rw [mergeVal, List.filter_cons, ite_eq_right_iff.mpr (by simp)]
    exact filter_ne_mergeVal a bs cs (by simpa using h) hne
  | false :: bs, c :: cs, h, hne => by
    have hac : a ≠ c := hne c (List.mem_cons_self ..)
    rw [mergeVal, List.filter_cons, ite_eq_left_iff.mpr (by simp [hac])]
    exact congrArg (c :: ·) (filter_ne_mergeVal a bs cs (by simpa using h)
      fun x hx ↦ hne x (List.mem_cons_of_mem _ hx))

private lemma mergeVal_map_filter (a : ℕ) : ∀ (cs : List ℕ),
    mergeVal a (cs.map (· == a)) (cs.filter (fun x ↦ decide (a ≠ x))) = cs
  | [] => rfl
  | c :: cs => by
    rw [List.map_cons, List.filter_cons]
    by_cases hca : c = a
    · subst hca
      rw [beq_self_eq_true, ite_eq_right_iff.mpr (by simp), mergeVal, mergeVal_map_filter]
    · rw [beq_false_of_ne hca, ite_eq_left_iff.mpr (by simp [Ne.symm hca]),
        mergeVal, mergeVal_map_filter]

private lemma count_map_beq (a : ℕ) (cs : List ℕ) :
    (cs.map (· == a)).count true = cs.count a := by
  induction cs with | nil => rfl | cons c cs ih => by_cases h : c = a <;> simp [h, ih]

private lemma multiset_replicate_add_filter_ne (a : ℕ) (μ : Multiset ℕ) :
    Multiset.replicate (μ.count a) a + μ.filter (a ≠ ·) = μ := by
  ext x; by_cases h : x = a; · subst h; simp
  · simp [Multiset.count_replicate, Ne.symm h]

private lemma count_false_of_filter {a : ℕ} {μ : Multiset ℕ} {bs : List Bool} {cs' : List ℕ}
    (h1 : bs.length = μ.card) (h2 : bs.count true = μ.count a)
    (h3 : Multiset.ofList cs' = μ.filter (a ≠ ·)) : bs.count false = cs'.length := by
  have hc := count_true_add_false bs
  have hcard : (μ.filter (a ≠ ·)).card = μ.card - μ.count a := by
    have h := congrArg Multiset.card (multiset_replicate_add_filter_ne a μ)
    rw [Multiset.card_add, Multiset.card_replicate] at h; omega
  have hl2 : cs'.length = (μ.filter (a ≠ ·)).card := by rw [← Multiset.coe_card, h3]
  omega

private def permMultisetSplitEquiv (a : ℕ) (μ : Multiset ℕ) :
    {cs : List ℕ // Multiset.ofList cs = μ} ≃
      {bs : List Bool // bs.length = μ.card ∧ bs.count true = μ.count a} ×
        {cs' : List ℕ // Multiset.ofList cs' = μ.filter (a ≠ ·)} where
  toFun cs :=
    (⟨cs.1.map (· == a), by simp [← cs.2], by rw [count_map_beq, ← Multiset.coe_count, cs.2]⟩,
     ⟨cs.1.filter (fun x ↦ decide (a ≠ x)), by rw [← Multiset.filter_coe, cs.2]⟩)
  invFun p :=
    ⟨mergeVal a p.1.1 p.2.1, by
      rw [ofList_mergeVal a p.1.1 p.2.1 (count_false_of_filter p.1.2.1 p.1.2.2 p.2.2),
        p.1.2.2, p.2.2, multiset_replicate_add_filter_ne]⟩
  left_inv cs := Subtype.ext (mergeVal_map_filter a cs.1)
  right_inv p := by
    rcases p with ⟨⟨bs, hbs1, hbs2⟩, ⟨cs', hcs'⟩⟩
    have hbf := count_false_of_filter hbs1 hbs2 hcs'
    have hne : ∀ c ∈ cs', a ≠ c := fun c hc ↦
      (Multiset.mem_filter.mp (hcs' ▸ Multiset.mem_coe.mpr hc)).2
    exact Prod.ext (Subtype.ext (map_beq_mergeVal a bs cs' hbf hne))
      (Subtype.ext (filter_ne_mergeVal a bs cs' hbf hne))

private lemma card_list_ofList_eq_countPerms_aux :
    ∀ (k : ℕ) (μ : Multiset ℕ) (_ : μ.toFinset.card ≤ k)
      [Fintype {cs : List ℕ // Multiset.ofList cs = μ}],
      Fintype.card {cs : List ℕ // Multiset.ofList cs = μ} = μ.countPerms
  | k, μ, hk, _ => by
    by_cases hemp : μ.toFinset = ∅
    · have hμ : μ = 0 := Multiset.toFinset_eq_empty.mp hemp; subst hμ
      have : Unique {cs : List ℕ // Multiset.ofList cs = (0 : Multiset ℕ)} :=
        ⟨⟨⟨[], rfl⟩⟩, fun ⟨cs, h⟩ ↦ Subtype.ext <|
          List.length_eq_zero_iff.mp (by rw [← Multiset.coe_card, h, Multiset.card_zero])⟩
      rw [Fintype.card_unique, Multiset.countPerms_zero]
    · obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := Nat.exists_eq_succ_of_ne_zero (by
        have := Finset.card_pos.mpr ⟨a, ha⟩; omega)
      set μ' := μ.filter (a ≠ ·)
      have htf : μ'.toFinset = μ.toFinset.erase a := by
        ext x; simp only [μ', Multiset.mem_toFinset, Multiset.mem_filter, Finset.mem_erase, ne_comm]
        exact and_comm
      have hle' : μ'.toFinset.card ≤ k' := by rw [htf, Finset.card_erase_of_mem ha]; omega
      have : Fintype {bs : List Bool // bs.length = μ.card ∧ bs.count true = μ.count a} :=
        Fintype.ofInjective _ (boolListInj μ.card (μ.count a))
      have : Fintype {cs' : List ℕ // Multiset.ofList cs' = μ'} :=
        Fintype.ofInjective _ (listOfMultisetInj μ')
      rw [Fintype.card_congr (permMultisetSplitEquiv a μ), Fintype.card_prod,
        card_boolList_count, card_list_ofList_eq_countPerms_aux k' μ' hle',
        ← Multiset.countPerms_filter_ne a μ]

/-- The number of lists realizing multiset `μ` equals `μ.countPerms`. -/
lemma card_list_ofList_eq_countPerms (μ : Multiset ℕ)
    [Fintype {cs : List ℕ // Multiset.ofList cs = μ}] :
    Fintype.card {cs : List ℕ // Multiset.ofList cs = μ} = μ.countPerms :=
  card_list_ofList_eq_countPerms_aux μ.toFinset.card μ le_rfl

/-- Multinomial factorial identity `(∏ j ∈ μ.toFinset, (μ.count j)!) * μ.countPerms = (μ.card)!`.
-/
lemma prod_factorial_mul_countPerms (μ : Multiset ℕ) :
    (∏ j ∈ μ.toFinset, (μ.count j)!) * μ.countPerms = (μ.card)! := by
  have hsupp : μ.toFinsupp.support = μ.toFinset := by ext x; simp
  have hspec := Nat.multinomial_spec μ.toFinsupp.support μ.toFinsupp
  rw [← Finsupp.multinomial_eq] at hspec
  change (∏ j ∈ μ.toFinsupp.support, (μ.toFinsupp j)!) * μ.countPerms =
    (∑ j ∈ μ.toFinsupp.support, μ.toFinsupp j)! at hspec
  simpa [hsupp, Multiset.toFinsupp_apply, Multiset.toFinset_sum_count_eq] using hspec

/-- Cycle Lemma identity for Dyck words: for any permutation-invariant predicate `Q` on `m`-part
positive compositions of `N`, `(N + 1)` times the number of semilength-`N` Dyck words with
`Q (peakUpRuns p)` equals `(N + 1).choose m * Fintype.card {cs : List ℕ // Q cs}`. -/
theorem card_dyckWord_filter_mul_add_one (N m : ℕ) (hN : 1 ≤ N)
    (Q : List ℕ → Prop) [DecidablePred Q] (hQ_len : ∀ cs, Q cs → cs.length = m)
    (hQ_pos : ∀ cs, Q cs → ∀ c ∈ cs, 1 ≤ c) (hQ_sum : ∀ cs, Q cs → cs.sum = N)
    (hQ_perm : ∀ {cs₁ cs₂ : List ℕ}, cs₁.Perm cs₂ → Q cs₁ → Q cs₂)
    (instQ : Fintype {cs : List ℕ // Q cs}) :
    (Finset.univ.filter fun p : {p : DyckWord // p.semilength = N} ↦
        Q (peakUpRuns p.1)).card * (N + 1) =
      (N + 1).choose m * Fintype.card {cs : List ℕ // Q cs} := by
  let P (L : List CycleToken) : Prop := L.length = N + 1 ∧ Q (L.filterMap chunkVal)
  have hLen : ∀ L, P L → L.length = N + 1 := fun _ h ↦ h.1
  have hWt : ∀ L, P L → weightSum L = -1 := fun L h ↦ by
    rw [weightSum_eq_sum_sub, hQ_sum _ h.2, h.1]; omega
  have hRot : ∀ L r, P L → P (L.rotate r) := fun L r h ↦
    ⟨(List.length_rotate L r).trans h.1,
      hQ_perm ((List.rotate_perm L r).symm.filterMap chunkVal) h.2⟩
  have : Fintype {bs : List Bool // bs.length = N + 1 ∧ bs.count true = m} :=
    Fintype.ofInjective _ (boolListInj (N + 1) m)
  have : Fintype {L : List CycleToken // P L} :=
    Fintype.ofEquiv _ (tokensFactorEquiv N m Q hQ_len).symm
  classical
  have : Fintype {L : List CycleToken // P L ∧ IsValidCycleTokenList L} :=
    Fintype.ofEquiv {L : {L : List CycleToken // P L} // IsValidCycleTokenList L.1}
      { toFun := fun L ↦ ⟨L.1.1, L.1.2, L.2⟩, invFun := fun L ↦ ⟨⟨L.1, L.2.1⟩, L.2.2⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hposOf : ∀ L : {L : List CycleToken // P L ∧ IsValidCycleTokenList L},
      IsPositiveTokens L.1 := fun L t ht ↦ match t with
    | .down => trivial
    | .chunk c => hQ_pos _ L.2.1.2 c (List.mem_filterMap.mpr ⟨.chunk c, ht, rfl⟩)
  have eDyck : {L : List CycleToken // P L ∧ IsValidCycleTokenList L} ≃
      {p : {p : DyckWord // p.semilength = N} // Q (peakUpRuns p.1)} :=
    { toFun := fun L ↦
        ⟨validTokensEquivDyckWord N hN ⟨L.1, L.2.1.1, hposOf L, hQ_sum _ L.2.1.2, L.2.2⟩,
          by rw [peakUpRuns_validTokensEquivDyckWord]; exact L.2.1.2⟩
      invFun := fun p ↦
        let L := (validTokensEquivDyckWord N hN).symm p.1
        have hpk := peakUpRuns_validTokensEquivDyckWord N hN L
        ⟨L.1, ⟨L.2.1, by
          rw [(validTokensEquivDyckWord N hN).apply_symm_apply] at hpk
          rw [← hpk]; exact p.2⟩, L.2.2.2.2⟩
      left_inv := fun L ↦ Subtype.ext <| by
        dsimp only
        exact congrArg Subtype.val ((validTokensEquivDyckWord N hN).left_inv
          ⟨L.1, L.2.1.1, hposOf L, hQ_sum _ L.2.1.2, L.2.2⟩)
      right_inv := fun p ↦ Subtype.ext <| (validTokensEquivDyckWord N hN).right_inv p.1 }
  have hcard : Fintype.card {bs : List Bool // bs.length = N + 1 ∧ bs.count true = m} *
      Fintype.card {cs : List ℕ // Q cs} =
      (N + 1) * Fintype.card {p : {p : DyckWord // p.semilength = N} // Q (peakUpRuns p.1)} := by
    calc Fintype.card {bs : List Bool // bs.length = N + 1 ∧ bs.count true = m} *
          Fintype.card {cs : List ℕ // Q cs}
        = Fintype.card {L : List CycleToken // P L} :=
          ((Fintype.card_congr (tokensFactorEquiv N m Q hQ_len)).trans
            (Fintype.card_prod _ _)).symm
      _ = (N + 1) * Fintype.card {L : List CycleToken // P L ∧ IsValidCycleTokenList L} := by
          rw [Fintype.card_congr (cycleRotationEquiv P hLen hWt hRot), Fintype.card_prod,
            Fintype.card_fin]
      _ = (N + 1) * Fintype.card
          {p : {p : DyckWord // p.semilength = N} // Q (peakUpRuns p.1)} := by
          rw [Fintype.card_congr eDyck]
  rw [card_boolList_count, Fintype.card_subtype
    (fun p : {p : DyckWord // p.semilength = N} ↦ Q (peakUpRuns p.1))] at hcard
  linarith

end Papers.arxiv_2410_04860
