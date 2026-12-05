module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "List
   Decoding Bounds for Binary Codes with Noiseless Feedback", arXiv:2410.01951 (v1),
   https://arxiv.org/abs/2410.01951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Papers.arxiv_2410_01951.CoinGame

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gap Inequality and Quadruple Potential Analysis for the Spencer-Winkler Coin Game

This module establishes the two key invariants of the Spencer-Winkler (`SW`) coin game underlying
its `(2, 3/7 - ε)`-list decodability:
1. The order-statistic gap inequality `posc_t(4) - posc_t(3) ≤ posc_t(2) - posc_t(1) + 1` at every
   round `t` of the `SW` game on `K ≥ 4` coins.
2. The derivative quadruple coin game on 4-element coin subsets, the parity-compensating involution
   on strictly increasing 4-tuples of ranks, the exponential potential bound on bijected pairs, and
   the resulting lower bound `(1/2) posc_τ(1) + posc_τ(2) + posc_τ(3) + posc_τ(4) ≥ 3τ/2 - 5εn`.

## Main declarations

* `Papers.arxiv_2410_01951.lem_x2_sub_x1`,
  `Papers.arxiv_2410_01951.lem_x2_sub_x1_playCoinGame`: order-statistic gap inequality between
  the third-to-fourth coin gap and first-to-second coin gap in the `SW` coin game.
* `Papers.arxiv_2410_01951.quadPos`, `Papers.arxiv_2410_01951.quadTupleAt`,
  `Papers.arxiv_2410_01951.topQuadruple`, `Papers.arxiv_2410_01951.swRankMove`,
  `Papers.arxiv_2410_01951.quadStepMove`: quadruple coin positions and single-round increments.
* `Papers.arxiv_2410_01951.quadInvolution`,
  `Papers.arxiv_2410_01951.exists_quadruple_bijection`: explicit parity-compensating involution
  pairing slow-moving quadruples with strictly earlier fast-moving quadruples.
* `Papers.arxiv_2410_01951.quadDeficit`, `Papers.arxiv_2410_01951.quadWeight`,
  `Papers.arxiv_2410_01951.quadPotential`: quadruple potential function and per-coin weights.
* `Papers.arxiv_2410_01951.claim_sum_bijected`,
  `Papers.arxiv_2410_01951.quadPotential_swTrajectory_le`,
  `Papers.arxiv_2410_01951.lem_quadruple`,
  `Papers.arxiv_2410_01951.lem_quadruple_sharp`,
  `Papers.arxiv_2410_01951.lem_quadruple_playCoinGame`: bijected-pair weight bound, potential
  recurrence bound, and weighted lower bound on the first four coins.

## Source correspondence

* `SW-3.7.tex:51-76` → `lem_x2_sub_x1`,
  `lem_x2_sub_x1_playCoinGame`
* `SW-3.7.tex:88-95` (quadruple coin game definitions) → `quadPos`, `quadPos_eq_weighted_sorted`,
  `quadTupleAt`, `quadTupleAtEquiv`, `topQuadruple`, `swRankMove`, `quadStepMove`
* `SW-3.7.tex:96-134` (bijection claim) → `quadInvolution`, `exists_quadruple_bijection`
* `SW-3.7.tex:135-148` (potential function) → `quadDeficit`, `quadWeight`, `quadPotential`
* `SW-3.7.tex:149-207` (`\label{claim:sum-bijected}` and recurrence) → `claim_sum_bijected`,
  `quadPotential_swStep_le`, `quadPotential_swTrajectory_le`
* `SW-3.7.tex:80-85, 209-234` → `lem_quadruple`,
  `lem_quadruple_sharp`, `lem_quadruple_playCoinGame`

## Formalization Notes

In the internal proof of the quadruple bijection claim (`SW-3.7.tex:115, 128, 132`), when only the
minimum coin `i_1` of a quadruple moves, its quadruple position increases by `1/2` rather than `1`;
shifting both `i_3` and `i_4` down by `1` (instead of `i_4` alone) restores the claimed sum bound
`1/2 + 5/2 = 3`, while guarding `j_4 + 1 < K` on the inverse branches preserves totality on `Fin K`.
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Gap Inequality for the Spencer-Winkler Coin Game -/

private def cnt {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) : ℕ :=
  #{x : Fin K | pos x ≤ v}

private def cntPred {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) : ℕ :=
  if v = 0 then 0 else cnt pos (v - 1)

private lemma cnt_le_card {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) : cnt pos v ≤ K := by
  simpa [cnt] using card_filter_le (univ : Finset (Fin K)) (fun x ↦ pos x ≤ v)

private lemma posc_le_iff_lt_cnt {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) (v : ℕ) :
    posc pos i ≤ v ↔ i.val < cnt pos v :=
  posc_le_iff_lt_card_filter pos i v

private lemma cntPred_le_of_not_posc_le {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) :
    cntPred pos (posc pos i) ≤ i.val := by
  unfold cntPred
  split_ifs with h0
  · exact Nat.zero_le _
  · by_contra! hlt
    have := (posc_le_iff_lt_cnt pos i (posc pos i - 1)).mpr hlt
    omega

private lemma filter_fin_lt_succ {K m : ℕ} (hm : m + 1 ≤ K) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun j : Fin K ↦ j.val < m + 1 ∧ P j.val) =
      if P m then insert ⟨m, hm⟩ (univ.filter fun j : Fin K ↦ j.val < m ∧ P j.val)
      else univ.filter fun j : Fin K ↦ j.val < m ∧ P j.val := by
  ext j
  split_ifs with hPm
  · simp only [mem_insert, mem_filter, mem_univ, true_and, Fin.ext_iff]
    refine ⟨fun ⟨hlt, hPj⟩ ↦ ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with hval | hlt'
      · exact Or.inl hval
      · exact Or.inr ⟨hlt', hPj⟩
    · rintro (hval | ⟨hlt', hPj⟩)
      · exact ⟨by omega, hval ▸ hPm⟩
      · exact ⟨by omega, hPj⟩
  · simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun ⟨hlt, hPj⟩ ↦ ⟨?_, hPj⟩, fun ⟨hlt', hPj⟩ ↦ ⟨by omega, hPj⟩⟩
    by_contra! hge
    exact hPm ((by omega : j.val = m) ▸ hPj)

private lemma card_fin_lt_even {K m : ℕ} (hm : m ≤ K) :
    #{j : Fin K | j.val < m ∧ Even j.val} = (m + 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [filter_fin_lt_succ hm Even]
    by_cases he : Even m
    · simp only [he, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih (by omega)]
      have := Nat.even_iff.mp he; omega
    · simp only [he, ↓reduceIte, ih (by omega)]
      have := mt Nat.even_iff.mpr he; omega

private lemma card_fin_lt_not_even {K m : ℕ} (hm : m ≤ K) :
    #{j : Fin K | j.val < m ∧ ¬ Even j.val} = m / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [filter_fin_lt_succ hm (fun a ↦ ¬ Even a)]
    by_cases he : Even m
    · simp only [he, not_true_eq_false, ↓reduceIte, ih (by omega)]
      have := Nat.even_iff.mp he; omega
    · simp only [he, not_false_eq_true, ↓reduceIte]
      rw [card_insert_of_notMem (by simp), ih (by omega)]
      have := mt Nat.even_iff.mpr he; omega

private lemma cnt_reindex {K : ℕ} (pos p : Fin K → ℕ) (v : ℕ) :
    cnt p v = #{j : Fin K | p (coinAt pos j) ≤ v} := by
  unfold cnt
  refine card_bij (fun x _ ↦ (coinAt pos).symm x) ?_
    (fun _ _ _ _ h ↦ (coinAt pos).symm.injective h) ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    rwa [Equiv.apply_symm_apply]
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj
    exact ⟨coinAt pos j, by simpa using hj, by simp⟩

private lemma cnt_swStep_true {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) :
    cnt (swStep pos true) v = (cntPred pos v + 1) / 2 + cnt pos v / 2 := by
  rw [cnt_reindex pos (swStep pos true) v]
  have hsplit :
      (univ.filter fun j : Fin K ↦ swStep pos true (coinAt pos j) ≤ v) =
        (univ.filter fun j : Fin K ↦ j.val < cntPred pos v ∧ Even j.val) ∪
          (univ.filter fun j : Fin K ↦ j.val < cnt pos v ∧ ¬ Even j.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, swStep_coinAt_true]
    by_cases he : Even j.val
    · simp only [he, ↓reduceIte, and_true, not_true_eq_false, and_false, or_false]
      cases v with
      | zero => simp [cntPred]
      | succ w =>
        simp only [cntPred, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← posc_le_iff_lt_cnt]; omega
    · simp only [he, ↓reduceIte, add_zero, and_false, not_false_eq_true, and_true, false_or]
      exact posc_le_iff_lt_cnt pos j v
  have hdisj : Disjoint (univ.filter fun j : Fin K ↦ j.val < cntPred pos v ∧ Even j.val)
      (univ.filter fun j : Fin K ↦ j.val < cnt pos v ∧ ¬ Even j.val) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
  have hcp_le : cntPred pos v ≤ K := by
    unfold cntPred
    split_ifs
    · exact Nat.zero_le K
    · exact cnt_le_card pos (v - 1)
  rw [hsplit, card_union_of_disjoint hdisj, card_fin_lt_even hcp_le,
    card_fin_lt_not_even (cnt_le_card pos v)]

private lemma cnt_swStep_false {K : ℕ} (pos : Fin K → ℕ) (v : ℕ) :
    cnt (swStep pos false) v = cntPred pos v / 2 + (cnt pos v + 1) / 2 := by
  rw [cnt_reindex pos (swStep pos false) v]
  have hsplit :
      (univ.filter fun j : Fin K ↦ swStep pos false (coinAt pos j) ≤ v) =
        (univ.filter fun j : Fin K ↦ j.val < cntPred pos v ∧ ¬ Even j.val) ∪
          (univ.filter fun j : Fin K ↦ j.val < cnt pos v ∧ Even j.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, swStep_coinAt_false]
    by_cases he : Even j.val
    · simp only [he, not_true_eq_false, ↓reduceIte, add_zero, and_false, and_true, false_or]
      exact posc_le_iff_lt_cnt pos j v
    · simp only [he, not_false_eq_true, ↓reduceIte, and_true, and_false, or_false]
      cases v with
      | zero => simp [cntPred]
      | succ w =>
        simp only [cntPred, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [← posc_le_iff_lt_cnt]; omega
  have hdisj : Disjoint (univ.filter fun j : Fin K ↦ j.val < cntPred pos v ∧ ¬ Even j.val)
      (univ.filter fun j : Fin K ↦ j.val < cnt pos v ∧ Even j.val) :=
    disjoint_filter.mpr fun _ _ h1 h2 ↦ h1.2 h2.2
  have hcp_le : cntPred pos v ≤ K := by
    unfold cntPred
    split_ifs
    · exact Nat.zero_le K
    · exact cnt_le_card pos (v - 1)
  rw [hsplit, card_union_of_disjoint hdisj, card_fin_lt_not_even hcp_le,
    card_fin_lt_even (cnt_le_card pos v)]

private lemma swStep_gap_preserved {K : ℕ} (hK : 4 ≤ K) (pos : Fin K → ℕ) (moveOdd : Bool)
    (hgap : (posc pos ⟨3, by omega⟩ : ℤ) - (posc pos ⟨2, by omega⟩ : ℤ) ≤
      (posc pos ⟨1, by omega⟩ : ℤ) - (posc pos ⟨0, by omega⟩ : ℤ) + 1) :
    (posc (swStep pos moveOdd) ⟨3, by omega⟩ : ℤ) -
        (posc (swStep pos moveOdd) ⟨2, by omega⟩ : ℤ) ≤
      (posc (swStep pos moveOdd) ⟨1, by omega⟩ : ℤ) -
        (posc (swStep pos moveOdd) ⟨0, by omega⟩ : ℤ) + 1 := by
  set i0 : Fin K := ⟨0, by omega⟩; set i1 : Fin K := ⟨1, by omega⟩
  set i2 : Fin K := ⟨2, by omega⟩; set i3 : Fin K := ⟨3, by omega⟩
  have hv0 : i0.val = 0 := rfl; have hv1 : i1.val = 1 := rfl
  have hv2 : i2.val = 2 := rfl; have hv3 : i3.val = 3 := rfl
  have hm12 : posc pos i1 ≤ posc pos i2 := posc_monotone pos (Fin.mk_le_mk.mpr (by omega))
  have hm23 : posc pos i2 ≤ posc pos i3 := posc_monotone pos (Fin.mk_le_mk.mpr (by omega))
  have hq01 : posc (swStep pos moveOdd) i0 ≤ posc (swStep pos moveOdd) i1 :=
    posc_monotone (swStep pos moveOdd) (Fin.mk_le_mk.mpr (by omega))
  have hc0 := claim_posc pos (swOddRankedCoins pos) moveOdd i0
  have hc1 := claim_posc pos (swOddRankedCoins pos) moveOdd i1
  have hc2 := claim_posc pos (swOddRankedCoins pos) moveOdd i2
  have hc3 := claim_posc pos (swOddRankedCoins pos) moveOdd i3
  rw [← swStep_def] at hc0 hc1 hc2 hc3
  cases moveOdd with
  | true =>
    by_cases h23_eq : posc pos i2 = posc pos i3
    · omega
    · have h23_lt : posc pos i2 < posc pos i3 := lt_of_le_of_ne hm23 h23_eq
      have hcnt2_le : cnt pos (posc pos i2) ≤ 3 := by
        by_contra! hgt; rw [← hv3, ← posc_le_iff_lt_cnt] at hgt; omega
      have hcp2_le : cntPred pos (posc pos i2) ≤ 2 := by
        simpa [hv2] using cntPred_le_of_not_posc_le pos i2
      have hq2_not_le : ¬ (posc (swStep pos true) i2 ≤ posc pos i2) := by
        rw [posc_le_iff_lt_cnt, hv2, cnt_swStep_true]; omega
      have hcnt3_ge : 4 ≤ cnt pos (posc pos i3) := by
        have := (posc_le_iff_lt_cnt pos i3 (posc pos i3)).mp le_rfl; omega
      have hcp3_ge : 3 ≤ cntPred pos (posc pos i3) := by
        unfold cntPred; split_ifs with hp3_zero
        · omega
        · have hi2_cnt : 3 ≤ cnt pos (posc pos i2) := by
            have := (posc_le_iff_lt_cnt pos i2 (posc pos i2)).mp le_rfl; omega
          refine hi2_cnt.trans (card_le_card fun x hx ↦ ?_)
          simp only [mem_filter, mem_univ, true_and] at hx ⊢; omega
      have hq3_le : posc (swStep pos true) i3 ≤ posc pos i3 := by
        rw [posc_le_iff_lt_cnt, hv3, cnt_swStep_true]; omega
      omega
  | false =>
    have hcnt0_ge : 1 ≤ cnt pos (posc pos i0) := by
      have := (posc_le_iff_lt_cnt pos i0 (posc pos i0)).mp le_rfl; omega
    have hq0_le : posc (swStep pos false) i0 ≤ posc pos i0 := by
      rw [posc_le_iff_lt_cnt, hv0, cnt_swStep_false]; omega
    by_cases h12_eq : posc pos i1 = posc pos i2
    · by_cases h23_eq : posc pos i2 = posc pos i3
      · omega
      · have h23_lt : posc pos i2 < posc pos i3 := lt_of_le_of_ne hm23 h23_eq
        have hcnt1_ge : 3 ≤ cnt pos (posc pos i1) := by
          rw [h12_eq]; have := (posc_le_iff_lt_cnt pos i2 (posc pos i2)).mp le_rfl; omega
        have hq1_le : posc (swStep pos false) i1 ≤ posc pos i1 := by
          rw [posc_le_iff_lt_cnt, hv1, cnt_swStep_false]; omega
        have hcnt2_le : cnt pos (posc pos i2) ≤ 3 := by
          by_contra! hgt; rw [← hv3, ← posc_le_iff_lt_cnt] at hgt; omega
        have hcp2_le : cntPred pos (posc pos i2) ≤ 1 := by
          rw [← h12_eq]; simpa [hv1] using cntPred_le_of_not_posc_le pos i1
        have hq2_not_le : ¬ (posc (swStep pos false) i2 ≤ posc pos i2) := by
          rw [posc_le_iff_lt_cnt, hv2, cnt_swStep_false]; omega
        omega
    · have h12_lt : posc pos i1 < posc pos i2 := lt_of_le_of_ne hm12 h12_eq
      have hcnt1_le : cnt pos (posc pos i1) ≤ 2 := by
        by_contra! hgt; rw [← hv2, ← posc_le_iff_lt_cnt] at hgt; omega
      have hcp1_le : cntPred pos (posc pos i1) ≤ 1 := by
        simpa [hv1] using cntPred_le_of_not_posc_le pos i1
      have hq1_not_le : ¬ (posc (swStep pos false) i1 ≤ posc pos i1) := by
        rw [posc_le_iff_lt_cnt, hv1, cnt_swStep_false]; omega
      omega

/-- At every round `t` of the Spencer-Winkler coin game on `K ≥ 4` coins, the gap between the
fourth and third sorted coin positions is at most `1` plus the gap between the second and first
sorted coin positions. -/
theorem lem_x2_sub_x1 {K : ℕ} (hK : 4 ≤ K) (moveOdd : ℕ → Bool) (t : ℕ) :
    (posc (swTrajectory K moveOdd t) ⟨3, by omega⟩ : ℤ) -
        (posc (swTrajectory K moveOdd t) ⟨2, by omega⟩ : ℤ) ≤
      (posc (swTrajectory K moveOdd t) ⟨1, by omega⟩ : ℤ) -
        (posc (swTrajectory K moveOdd t) ⟨0, by omega⟩ : ℤ) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [swTrajectory_succ]
    exact swStep_gap_preserved hK (swTrajectory K moveOdd t) (moveOdd t) ih

/-- Formulation of `lem_x2_sub_x1` along `playCoinGame (swBobStrategy K n) choices u`. -/
theorem lem_x2_sub_x1_playCoinGame {K n : ℕ} (hK : 4 ≤ K) (choices : Fin n → Bool)
    (u : Fin (n + 1)) :
    (posc (playCoinGame (swBobStrategy K n) choices u) ⟨3, by omega⟩ : ℤ) -
        (posc (playCoinGame (swBobStrategy K n) choices u) ⟨2, by omega⟩ : ℤ) ≤
      (posc (playCoinGame (swBobStrategy K n) choices u) ⟨1, by omega⟩ : ℤ) -
        (posc (playCoinGame (swBobStrategy K n) choices u) ⟨0, by omega⟩ : ℤ) + 1 := by
  rw [playCoinGame_swBobStrategy]
  exact lem_x2_sub_x1 hK _ u.val

/-! ### Section 2: The Quadruple Coin Game and Compensation Involution -/

/-- Position `pos^quad(Q)` of a 4-element coin set `Q` on board `pos`: the sum of the four coin
positions minus half the minimum coin position in `Q`, i.e., `(1/2) pos(x₀) + pos(x₁) + pos(x₂) +
pos(x₃)` when `x₀, x₁, x₂, x₃` are sorted in nondecreasing order of `pos`. -/
noncomputable def quadPos {K : ℕ} (pos : Fin K → ℕ) (Q : {s : Finset (Fin K) // s.card = 4}) :
    ℝ :=
  (∑ x ∈ Q.1, (pos x : ℝ)) -
    ((Q.1.image pos).min' ((card_pos.mp (by omega : 0 < Q.1.card)).image pos) : ℝ) / 2

theorem quadPos_def {K : ℕ} (pos : Fin K → ℕ) (Q : {s : Finset (Fin K) // s.card = 4}) :
    quadPos pos Q =
      (∑ x ∈ Q.1, (pos x : ℝ)) -
        ((Q.1.image pos).min' ((card_pos.mp (by omega : 0 < Q.1.card)).image pos) : ℝ) / 2 := by
  rfl

@[simp]
theorem quadPos_initPos {K : ℕ} (Q : {s : Finset (Fin K) // s.card = 4}) :
    quadPos (initPos K) Q = 0 := by
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (by omega : 0 < Q.1.card)
  have hmin : (Q.1.image (initPos K)).min'
      ((card_pos.mp (by omega : 0 < Q.1.card)).image (initPos K)) = 0 :=
    Nat.eq_zero_of_le_zero (min'_le _ 0 (mem_image.mpr ⟨x₀, hx₀, initPos_apply K x₀⟩))
  rw [quadPos_def, hmin]
  simp

/-- Weighted sorted-sum evaluation of `quadPos`: if `Q` consists of four coins `x₀, x₁, x₂, x₃`
with `pos x₀ ≤ pos x₁ ≤ pos x₂ ≤ pos x₃`, then `quadPos pos Q` equals
`(pos x₀) / 2 + pos x₁ + pos x₂ + pos x₃`. -/
theorem quadPos_eq_weighted_sorted {K : ℕ} (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) {x₀ x₁ x₂ x₃ : Fin K}
    (hQ : Q.1 = {x₀, x₁, x₂, x₃}) (h01 : pos x₀ ≤ pos x₁) (h12 : pos x₁ ≤ pos x₂)
    (h23 : pos x₂ ≤ pos x₃) :
    quadPos pos Q = (pos x₀ : ℝ) / 2 + (pos x₁ : ℝ) + (pos x₂ : ℝ) + (pos x₃ : ℝ) := by
  have hcard : ({x₀, x₁, x₂, x₃} : Finset (Fin K)).card = 4 := hQ ▸ Q.2
  have hc23 : ({x₂, x₃} : Finset (Fin K)).card ≤ 2 := (card_insert_le x₂ {x₃}).trans (by simp)
  have hc123 : ({x₁, x₂, x₃} : Finset (Fin K)).card ≤ 3 :=
    (card_insert_le x₁ {x₂, x₃}).trans (by omega)
  have hx0 : x₀ ∉ ({x₁, x₂, x₃} : Finset (Fin K)) := fun hm ↦ by
    have := card_insert_of_mem hm; omega
  have hc123_eq : ({x₁, x₂, x₃} : Finset (Fin K)).card = 3 := by
    rw [card_insert_of_notMem hx0] at hcard; omega
  have hx1 : x₁ ∉ ({x₂, x₃} : Finset (Fin K)) := fun hm ↦ by
    have := card_insert_of_mem hm; omega
  have hc23_eq : ({x₂, x₃} : Finset (Fin K)).card = 2 := by
    rw [card_insert_of_notMem hx1] at hc123_eq; omega
  have hx2 : x₂ ∉ ({x₃} : Finset (Fin K)) := fun hm ↦ by
    have := card_insert_of_mem hm; simp at this; omega
  have hsum : ∑ x ∈ Q.1, (pos x : ℝ) =
      (pos x₀ : ℝ) + (pos x₁ : ℝ) + (pos x₂ : ℝ) + (pos x₃ : ℝ) := by
    rw [hQ, sum_insert hx0, sum_insert hx1, sum_insert hx2, sum_singleton]; ring
  have hmin : (Q.1.image pos).min' ((card_pos.mp (by omega : 0 < Q.1.card)).image pos) =
      pos x₀ := by
    refine le_antisymm (min'_le _ _ (mem_image.mpr ⟨x₀, by simp [hQ], rfl⟩))
      (le_min' _ _ _ fun y hy ↦ ?_)
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    rw [hQ] at hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  rw [quadPos_def, hsum, hmin]; ring

/-- The 4-element coin set `{c_t(i₀), c_t(i₁), c_t(i₂), c_t(i₃)}` indexed by a strictly increasing
4-tuple `I` of coin ranks on board `pos`. -/
def quadTupleAt {K : ℕ} (pos : Fin K → ℕ)
    (I : {q : Fin 4 → Fin K // StrictMono q}) : {s : Finset (Fin K) // s.card = 4} :=
  ⟨univ.image (coinAt pos ∘ I.1), by
    rw [card_image_of_injective _ ((coinAt pos).injective.comp I.2.injective)]; simp⟩

theorem quadTupleAt_def {K : ℕ} (pos : Fin K → ℕ) (I : {q : Fin 4 → Fin K // StrictMono q}) :
    (quadTupleAt pos I).1 = univ.image (coinAt pos ∘ I.1) := by rfl

/-- Position of the quadruple `quadTupleAt pos I` in terms of the sorted positions `posc pos`. -/
theorem quadPos_quadTupleAt {K : ℕ} (pos : Fin K → ℕ)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    quadPos pos (quadTupleAt pos I) =
      (posc pos (I.1 0) : ℝ) / 2 + (posc pos (I.1 1) : ℝ) +
        (posc pos (I.1 2) : ℝ) + (posc pos (I.1 3) : ℝ) := by
  have heq := quadPos_eq_weighted_sorted pos (quadTupleAt pos I)
    (x₀ := coinAt pos (I.1 0)) (x₁ := coinAt pos (I.1 1))
    (x₂ := coinAt pos (I.1 2)) (x₃ := coinAt pos (I.1 3)) ?_ ?_ ?_ ?_
  · simpa only [pos_coinAt] using heq
  · ext x
    simp only [quadTupleAt_def, mem_image, mem_univ, true_and, Function.comp_apply,
      mem_insert, mem_singleton]
    refine ⟨fun ⟨r, hr⟩ ↦ by subst hr; fin_cases r <;> simp, ?_⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · simpa only [pos_coinAt] using posc_monotone pos (I.2.monotone (by decide))
  · simpa only [pos_coinAt] using posc_monotone pos (I.2.monotone (by decide))
  · simpa only [pos_coinAt] using posc_monotone pos (I.2.monotone (by decide))

/-- Monotonicity of `quadPos pos (quadTupleAt pos I)` with respect to coordinatewise order on rank
4-tuples. -/
theorem quadPos_quadTupleAt_mono {K : ℕ} (pos : Fin K → ℕ)
    {J I : {q : Fin 4 → Fin K // StrictMono q}} (hJI : ∀ r : Fin 4, J.1 r ≤ I.1 r) :
    quadPos pos (quadTupleAt pos J) ≤ quadPos pos (quadTupleAt pos I) := by
  rw [quadPos_quadTupleAt, quadPos_quadTupleAt]
  have h0 : (posc pos (J.1 0) : ℝ) ≤ posc pos (I.1 0) :=
    Nat.cast_le.mpr (posc_monotone pos (hJI 0))
  have h1 : (posc pos (J.1 1) : ℝ) ≤ posc pos (I.1 1) :=
    Nat.cast_le.mpr (posc_monotone pos (hJI 1))
  have h2 : (posc pos (J.1 2) : ℝ) ≤ posc pos (I.1 2) :=
    Nat.cast_le.mpr (posc_monotone pos (hJI 2))
  have h3 : (posc pos (J.1 3) : ℝ) ≤ posc pos (I.1 3) :=
    Nat.cast_le.mpr (posc_monotone pos (hJI 3))
  linarith

/-- The quadruple `{c_t(1), c_t(2), c_t(3), c_t(4)}` of the four smallest-positioned coins on board
`pos` when `4 ≤ K`. -/
def topQuadruple {K : ℕ} (hK : 4 ≤ K) (pos : Fin K → ℕ) :
    {s : Finset (Fin K) // s.card = 4} :=
  quadTupleAt pos ⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ hab ↦ hab⟩

@[simp]
theorem quadPos_topQuadruple {K : ℕ} (hK : 4 ≤ K) (pos : Fin K → ℕ) :
    quadPos pos (topQuadruple hK pos) =
      (posc pos ⟨0, by omega⟩ : ℝ) / 2 + (posc pos ⟨1, by omega⟩ : ℝ) +
        (posc pos ⟨2, by omega⟩ : ℝ) + (posc pos ⟨3, by omega⟩ : ℝ) :=
  quadPos_quadTupleAt pos ⟨fun r ↦ ⟨r.val, by omega⟩, fun _ _ hab ↦ hab⟩

private lemma strictMono_fin4_eq_of_mem {K : ℕ} {f g : Fin 4 → Fin K}
    (hf : StrictMono f) (hg : StrictMono g) (hsub : ∀ r : Fin 4, ∃ s : Fin 4, f r = g s) :
    f = g := by
  have hs : ∀ r : Fin 4, ∃ s : Fin 4, g s = f r := fun r ↦
    let ⟨s, hs⟩ := hsub r; ⟨s, hs.symm⟩
  choose s hs_eq using hs
  have hs_mono : StrictMono s := fun a b hab ↦
    hg.lt_iff_lt.mp (by rw [hs_eq, hs_eq]; exact hf hab)
  have h01 : (s 0).val < (s 1).val := hs_mono (by decide : (0 : Fin 4) < 1)
  have h12 : (s 1).val < (s 2).val := hs_mono (by decide : (1 : Fin 4) < 2)
  have h23 : (s 2).val < (s 3).val := hs_mono (by decide : (2 : Fin 4) < 3)
  have h34 : (s 3).val < 4 := (s 3).isLt
  funext r; rw [← hs_eq r]; congr 1
  fin_cases r <;> ext <;> simp <;> omega

/-- Equivalence between strictly increasing 4-tuples of ranks `Fin 4 → Fin K` and 4-element coin
subsets of `Fin K` induced by the sorting permutation `coinAt pos`. -/
noncomputable def quadTupleAtEquiv {K : ℕ} (pos : Fin K → ℕ) :
    {q : Fin 4 → Fin K // StrictMono q} ≃ {s : Finset (Fin K) // s.card = 4} where
  toFun := quadTupleAt pos
  invFun Q :=
    let T : Finset (Fin K) := Q.1.image (coinAt pos).symm
    have hT : T.card = 4 := by
      rw [card_image_of_injective _ (coinAt pos).symm.injective, Q.2]
    ⟨T.orderEmbOfFin hT, (T.orderEmbOfFin hT).strictMono⟩
  left_inv I := by
    apply Subtype.ext; dsimp only
    let T : Finset (Fin K) := (quadTupleAt pos I).1.image (coinAt pos).symm
    have hT : T.card = 4 := by
      rw [card_image_of_injective _ (coinAt pos).symm.injective, (quadTupleAt pos I).2]
    refine strictMono_fin4_eq_of_mem (T.orderEmbOfFin hT).strictMono I.2 fun r ↦ ?_
    have hmem : T.orderEmbOfFin hT r ∈ T := orderEmbOfFin_mem T hT r
    simp only [T, quadTupleAt_def, mem_image, mem_univ, true_and, Function.comp_apply] at hmem
    obtain ⟨y, ⟨s, rfl⟩, hyeq⟩ := hmem
    rw [Equiv.symm_apply_apply] at hyeq
    exact ⟨s, hyeq.symm⟩
  right_inv Q := by
    ext x
    let T : Finset (Fin K) := Q.1.image (coinAt pos).symm
    have hT : T.card = 4 := by
      rw [card_image_of_injective _ (coinAt pos).symm.injective, Q.2]
    simp only [quadTupleAt_def, mem_image, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨r, rfl⟩
      have hmem : T.orderEmbOfFin hT r ∈ T := orderEmbOfFin_mem T hT r
      simp only [T, mem_image] at hmem
      obtain ⟨y, hy, hy_eq⟩ := hmem
      have hx_eq : coinAt pos (T.orderEmbOfFin hT r) = y := by
        rw [← hy_eq, Equiv.apply_symm_apply]
      rwa [hx_eq]
    · intro hx
      have hmem : (coinAt pos).symm x ∈ T := mem_image_of_mem _ hx
      have hrange : Set.range (T.orderEmbOfFin hT) = (T : Set (Fin K)) := range_orderEmbOfFin T hT
      have hr : (coinAt pos).symm x ∈ Set.range (T.orderEmbOfFin hT) := hrange ▸ hmem
      obtain ⟨r, hr_eq⟩ := hr
      exact ⟨r, by rw [hr_eq, Equiv.apply_symm_apply]⟩

@[simp]
theorem quadTupleAtEquiv_apply {K : ℕ} (pos : Fin K → ℕ)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    quadTupleAtEquiv pos I = quadTupleAt pos I := by rfl

/-- The number of 4-element coin subsets of `Fin K` is `K.choose 4`. -/
theorem card_quadruple {K : ℕ} :
    Fintype.card {s : Finset (Fin K) // s.card = 4} = K.choose 4 := by
  rw [Fintype.card_subtype]
  have hfilt : (univ : Finset (Finset (Fin K))).filter (fun s ↦ s.card = 4) =
      (univ : Finset (Fin K)).powersetCard 4 := by ext s; simp [mem_powersetCard]
  rw [hfilt, card_powersetCard, card_univ, Fintype.card_fin]

/-- Single-round displacement `u_t(j) ∈ {0, 1}` of the coin at sorted rank `j` under `swStep pos
moveOdd`. -/
noncomputable def swRankMove {K : ℕ} (moveOdd : Bool) (j : Fin K) : ℝ :=
  if decide (Even j.val) == moveOdd then 1 else 0

theorem swRankMove_def {K : ℕ} (moveOdd : Bool) (j : Fin K) :
    swRankMove moveOdd j = if decide (Even j.val) == moveOdd then 1 else 0 := by rfl

theorem swRankMove_nonneg {K : ℕ} (moveOdd : Bool) (j : Fin K) :
    0 ≤ swRankMove moveOdd j := by unfold swRankMove; split_ifs <;> norm_num

private lemma swStep_coinAt_eq_add_swRankMove {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (j : Fin K) :
    (swStep pos moveOdd (coinAt pos j) : ℝ) = (posc pos j : ℝ) + swRankMove moveOdd j := by
  cases moveOdd <;> by_cases he : Even j.val <;> simp [swRankMove, he]

/-- Single-round increment `u^quad_t(I)` of the quadruple `quadTupleAt pos I` under `swStep pos
moveOdd`. -/
noncomputable def quadStepMove {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) : ℝ :=
  quadPos (swStep pos moveOdd) (quadTupleAt pos I) - quadPos pos (quadTupleAt pos I)

theorem quadStepMove_def {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    quadStepMove pos moveOdd I =
      quadPos (swStep pos moveOdd) (quadTupleAt pos I) - quadPos pos (quadTupleAt pos I) := by rfl

/-- Linear lower bound on `quadStepMove`: because the minimum coin position after `swStep` is at
most the updated position of `c_t(I 0)`, the quadruple moves by at least
`(1/2) u_t(I 0) + u_t(I 1) + u_t(I 2) + u_t(I 3)`. -/
theorem quadStepMove_ge_linear {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    swRankMove moveOdd (I.1 0) / 2 + swRankMove moveOdd (I.1 1) +
        swRankMove moveOdd (I.1 2) + swRankMove moveOdd (I.1 3) ≤
      quadStepMove pos moveOdd I := by
  set pos' := swStep pos moveOdd
  set Q := quadTupleAt pos I
  have hsum' : ∑ x ∈ Q.1, (pos' x : ℝ) =
      ∑ r : Fin 4, (swStep pos moveOdd (coinAt pos (I.1 r)) : ℝ) := by
    change ∑ x ∈ univ.image (coinAt pos ∘ I.1), (pos' x : ℝ) = _
    rw [sum_image fun a _ b _ hab ↦ ((coinAt pos).injective.comp I.2.injective) hab]
    rfl
  have hsum4 : ∑ r : Fin 4, (swStep pos moveOdd (coinAt pos (I.1 r)) : ℝ) =
      ((posc pos (I.1 0) : ℝ) + swRankMove moveOdd (I.1 0)) +
        ((posc pos (I.1 1) : ℝ) + swRankMove moveOdd (I.1 1)) +
        ((posc pos (I.1 2) : ℝ) + swRankMove moveOdd (I.1 2)) +
        ((posc pos (I.1 3) : ℝ) + swRankMove moveOdd (I.1 3)) := by
    rw [Fin.sum_univ_four]
    simp only [swStep_coinAt_eq_add_swRankMove]
  have hmin_le : ((Q.1.image pos').min' ((card_pos.mp (by omega : 0 < Q.1.card)).image pos') : ℝ) ≤
      (posc pos (I.1 0) : ℝ) + swRankMove moveOdd (I.1 0) := by
    have hmem : coinAt pos (I.1 0) ∈ Q.1 := mem_image_of_mem _ (mem_univ (0 : Fin 4))
    have hle_nat := min'_le (Q.1.image pos') (pos' (coinAt pos (I.1 0)))
      (mem_image_of_mem pos' hmem)
    exact (Nat.cast_le.mpr hle_nat).trans_eq (swStep_coinAt_eq_add_swRankMove pos moveOdd (I.1 0))
  rw [quadStepMove_def, quadPos_quadTupleAt, quadPos_def, hsum', hsum4]
  linarith

theorem quadStepMove_nonneg {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    0 ≤ quadStepMove pos moveOdd I := by
  linarith [quadStepMove_ge_linear pos moveOdd I, swRankMove_nonneg moveOdd (I.1 0),
    swRankMove_nonneg moveOdd (I.1 1), swRankMove_nonneg moveOdd (I.1 2),
    swRankMove_nonneg moveOdd (I.1 3)]

private def moveBit (moveOdd : Bool) (a : ℕ) : Bool :=
  decide (Even a) == moveOdd

private lemma same_moveBit_gap {moveOdd : Bool} {a b : ℕ} (hab : a < b)
    (h : moveBit moveOdd a = moveBit moveOdd b) : a + 2 ≤ b := by
  unfold moveBit at h
  by_cases ha : Even a <;> by_cases hb : Even b
  · have := Nat.even_iff.mp ha; have := Nat.even_iff.mp hb; omega
  · cases moveOdd <;> simp only [ha, hb, decide_true, decide_false] at h <;> cases h
  · cases moveOdd <;> simp only [ha, hb, decide_true, decide_false] at h <;> cases h
  · have := mt Nat.even_iff.mpr ha; have := mt Nat.even_iff.mpr hb; omega

private lemma moveBit_sub_one {moveOdd : Bool} {a : ℕ} (ha : 1 ≤ a) :
    moveBit moveOdd (a - 1) = !(moveBit moveOdd a) := by
  unfold moveBit
  have hiff : Even (a - 1) ↔ ¬ Even a := by rw [Nat.even_iff, Nat.even_iff]; omega
  by_cases he : Even a <;> cases moveOdd <;> simp [hiff, he]

private lemma moveBit_add_one (moveOdd : Bool) (a : ℕ) :
    moveBit moveOdd (a + 1) = !(moveBit moveOdd a) := by
  simpa using (moveBit_sub_one (moveOdd := moveOdd) (a := a + 1) (by omega)).symm

private def mkQuadTuple {K : ℕ} (v₀ v₁ v₂ v₃ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h23 : v₂ < v₃) (h3K : v₃ < K) : {q : Fin 4 → Fin K // StrictMono q} :=
  ⟨![⟨v₀, by omega⟩, ⟨v₁, by omega⟩, ⟨v₂, by omega⟩, ⟨v₃, h3K⟩], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [Fin.lt_def] <;> omega⟩

@[simp]
private lemma mkQuadTuple_val_0 {K : ℕ} (v₀ v₁ v₂ v₃ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h23 : v₂ < v₃) (h3K : v₃ < K) :
    ((mkQuadTuple v₀ v₁ v₂ v₃ h01 h12 h23 h3K).1 0).val = v₀ := rfl

@[simp]
private lemma mkQuadTuple_val_1 {K : ℕ} (v₀ v₁ v₂ v₃ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h23 : v₂ < v₃) (h3K : v₃ < K) :
    ((mkQuadTuple v₀ v₁ v₂ v₃ h01 h12 h23 h3K).1 1).val = v₁ := rfl

@[simp]
private lemma mkQuadTuple_val_2 {K : ℕ} (v₀ v₁ v₂ v₃ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h23 : v₂ < v₃) (h3K : v₃ < K) :
    ((mkQuadTuple v₀ v₁ v₂ v₃ h01 h12 h23 h3K).1 2).val = v₂ := rfl

@[simp]
private lemma mkQuadTuple_val_3 {K : ℕ} (v₀ v₁ v₂ v₃ : ℕ) (h01 : v₀ < v₁) (h12 : v₁ < v₂)
    (h23 : v₂ < v₃) (h3K : v₃ < K) :
    ((mkQuadTuple v₀ v₁ v₂ v₃ h01 h12 h23 h3K).1 3).val = v₃ := rfl

private lemma quadTuple_ext {K : ℕ} {I J : {q : Fin 4 → Fin K // StrictMono q}}
    (h0 : (I.1 0).val = (J.1 0).val) (h1 : (I.1 1).val = (J.1 1).val)
    (h2 : (I.1 2).val = (J.1 2).val) (h3 : (I.1 3).val = (J.1 3).val) : I = J := by
  ext r; fin_cases r <;> assumption

private def tryQuad {K : ℕ} (v₀ v₁ v₂ v₃ : ℕ)
    (fb : {q : Fin 4 → Fin K // StrictMono q}) : {q : Fin 4 → Fin K // StrictMono q} :=
  if h : v₀ < v₁ ∧ v₁ < v₂ ∧ v₂ < v₃ ∧ v₃ < K then
    mkQuadTuple v₀ v₁ v₂ v₃ h.1 h.2.1 h.2.2.1 h.2.2.2
  else fb

private lemma tryQuad_pos {K : ℕ} {v₀ v₁ v₂ v₃ : ℕ}
    {fb : {q : Fin 4 → Fin K // StrictMono q}}
    (h01 : v₀ < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3K : v₃ < K) :
    tryQuad v₀ v₁ v₂ v₃ fb = mkQuadTuple v₀ v₁ v₂ v₃ h01 h12 h23 h3K := by
  simp [tryQuad, h01, h12, h23, h3K]

private lemma tryQuad_neg {K : ℕ} {v₀ v₁ v₂ v₃ : ℕ}
    {fb : {q : Fin 4 → Fin K // StrictMono q}}
    (h : ¬ (v₀ < v₁ ∧ v₁ < v₂ ∧ v₂ < v₃ ∧ v₃ < K)) :
    tryQuad v₀ v₁ v₂ v₃ fb = fb := by
  unfold tryQuad
  exact dite_eq_right_of_eq_false (eq_false h)

private def quadInvolutionMap {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) : {q : Fin 4 → Fin K // StrictMono q} :=
  let i0 := (I.1 0).val; let i1 := (I.1 1).val; let i2 := (I.1 2).val; let i3 := (I.1 3).val
  match moveBit moveOdd i0, moveBit moveOdd i1, moveBit moveOdd i2, moveBit moveOdd i3 with
  | false, false, false, false => tryQuad i0 (i1 - 1) (i2 - 1) (i3 - 1) I
  | false, false, false, true  => tryQuad i0 i1 (i2 - 1) i3 I
  | false, false, true,  false => tryQuad i0 (i1 - 1) i2 i3 I
  | false, true,  false, false => tryQuad i0 i1 i2 (i3 - 1) I
  | true,  false, false, false => tryQuad i0 i1 (i2 - 1) (i3 - 1) I
  | false, true,  true,  true  => tryQuad i0 (i1 + 1) (i2 + 1) (i3 + 1) I
  | false, false, true,  true  => tryQuad i0 i1 (i2 + 1) i3 I
  | false, true,  true,  false => tryQuad i0 (i1 + 1) i2 i3 I
  | false, true,  false, true  => tryQuad i0 i1 i2 (i3 + 1) I
  | true,  false, true,  true  => tryQuad i0 i1 (i2 + 1) (i3 + 1) I
  | _,     _,     _,     _     => I

private lemma quadInvolutionMap_eq {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    quadInvolutionMap moveOdd I =
      match moveBit moveOdd (I.1 0).val, moveBit moveOdd (I.1 1).val,
            moveBit moveOdd (I.1 2).val, moveBit moveOdd (I.1 3).val with
      | false, false, false, false =>
        tryQuad (I.1 0).val ((I.1 1).val - 1) ((I.1 2).val - 1) ((I.1 3).val - 1) I
      | false, false, false, true =>
        tryQuad (I.1 0).val (I.1 1).val ((I.1 2).val - 1) (I.1 3).val I
      | false, false, true, false =>
        tryQuad (I.1 0).val ((I.1 1).val - 1) (I.1 2).val (I.1 3).val I
      | false, true, false, false =>
        tryQuad (I.1 0).val (I.1 1).val (I.1 2).val ((I.1 3).val - 1) I
      | true, false, false, false =>
        tryQuad (I.1 0).val (I.1 1).val ((I.1 2).val - 1) ((I.1 3).val - 1) I
      | false, true, true, true =>
        tryQuad (I.1 0).val ((I.1 1).val + 1) ((I.1 2).val + 1) ((I.1 3).val + 1) I
      | false, false, true, true =>
        tryQuad (I.1 0).val (I.1 1).val ((I.1 2).val + 1) (I.1 3).val I
      | false, true, true, false =>
        tryQuad (I.1 0).val ((I.1 1).val + 1) (I.1 2).val (I.1 3).val I
      | false, true, false, true =>
        tryQuad (I.1 0).val (I.1 1).val (I.1 2).val ((I.1 3).val + 1) I
      | true, false, true, true =>
        tryQuad (I.1 0).val (I.1 1).val ((I.1 2).val + 1) ((I.1 3).val + 1) I
      | _, _, _, _ => I := rfl

private lemma quadInvolutionMap_involutive {K : ℕ} (moveOdd : Bool) :
    Function.Involutive (quadInvolutionMap (K := K) moveOdd) := by
  intro I
  have h01 : (I.1 0).val < (I.1 1).val := I.2 (by decide : (0 : Fin 4) < 1)
  have h12 : (I.1 1).val < (I.1 2).val := I.2 (by decide : (1 : Fin 4) < 2)
  have h23 : (I.1 2).val < (I.1 3).val := I.2 (by decide : (2 : Fin 4) < 3)
  have h3K : (I.1 3).val < K := (I.1 3).isLt
  rw [quadInvolutionMap_eq moveOdd I]
  cases hb0 : moveBit moveOdd (I.1 0).val <;>
    cases hb1 : moveBit moveOdd (I.1 1).val <;>
    cases hb2 : moveBit moveOdd (I.1 2).val <;>
    cases hb3 : moveBit moveOdd (I.1 3).val <;>
    dsimp only
  · have hg01 := same_moveBit_gap h01 (hb0.trans hb1.symm)
    rw [tryQuad_pos (by omega) (by omega) (by omega) (by omega), quadInvolutionMap_eq]
    have hn1 : moveBit moveOdd ((I.1 1).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb1]; rfl
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    have hn3 : moveBit moveOdd ((I.1 3).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb3]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hn1, hn2, hn3]
    rw [tryQuad_pos (by omega) (by omega) (by omega) (by omega)]
    exact quadTuple_ext rfl (by simp; omega) (by simp; omega) (by simp; omega)
  · have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryQuad_pos h01 (by omega) (by omega) h3K, quadInvolutionMap_eq]
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hb1, hn2, hb3]
    rw [tryQuad_pos h01 (by omega) (by omega) h3K]
    exact quadTuple_ext rfl rfl (by simp; omega) rfl
  · have hg01 := same_moveBit_gap h01 (hb0.trans hb1.symm)
    rw [tryQuad_pos (by omega) (by omega) h23 h3K, quadInvolutionMap_eq]
    have hn1 : moveBit moveOdd ((I.1 1).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb1]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hn1, hb2, hb3]
    rw [tryQuad_pos (by omega) (by omega) h23 h3K]
    exact quadTuple_ext rfl (by simp; omega) rfl rfl
  · have hg23 := same_moveBit_gap h23 (hb2.trans hb3.symm)
    rw [tryQuad_pos h01 (by omega) (by omega) h3K, quadInvolutionMap_eq]
    have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hb1, hn2, hb3]
    rw [tryQuad_pos h01 (by omega) (by omega) h3K]
    exact quadTuple_ext rfl rfl (by simp) rfl
  · have hg23 := same_moveBit_gap h23 (hb2.trans hb3.symm)
    rw [tryQuad_pos h01 h12 (by omega) (by omega), quadInvolutionMap_eq]
    have hn3 : moveBit moveOdd ((I.1 3).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb3]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hb1, hb2, hn3]
    rw [tryQuad_pos h01 h12 (by omega) (by omega)]
    exact quadTuple_ext rfl rfl rfl (by simp; omega)
  · by_cases hlt : (I.1 3).val + 1 < K
    · rw [tryQuad_pos h01 h12 (by omega) hlt, quadInvolutionMap_eq]
      have hn3 : moveBit moveOdd ((I.1 3).val + 1) = false := by rw [moveBit_add_one, hb3]; rfl
      simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
        hb0, hb1, hb2, hn3]
      rw [tryQuad_pos h01 h12 (by omega) (by omega)]
      exact quadTuple_ext rfl rfl rfl (by simp)
    · rw [tryQuad_neg (by omega), quadInvolutionMap_eq]
      simp only [hb0, hb1, hb2, hb3]; exact tryQuad_neg (by omega)
  · have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryQuad_pos (by omega) (by omega) h23 h3K, quadInvolutionMap_eq]
    have hn1 : moveBit moveOdd ((I.1 1).val + 1) = false := by rw [moveBit_add_one, hb1]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hn1, hb2, hb3]
    rw [tryQuad_pos (by omega) (by omega) h23 h3K]
    exact quadTuple_ext rfl (by simp) rfl rfl
  · by_cases hlt : (I.1 3).val + 1 < K
    · rw [tryQuad_pos (by omega) (by omega) (by omega) hlt, quadInvolutionMap_eq]
      have hn1 : moveBit moveOdd ((I.1 1).val + 1) = false := by rw [moveBit_add_one, hb1]; rfl
      have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
      have hn3 : moveBit moveOdd ((I.1 3).val + 1) = false := by rw [moveBit_add_one, hb3]; rfl
      simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
        hb0, hn1, hn2, hn3]
      rw [tryQuad_pos (by omega) (by omega) (by omega) (by omega)]
      exact quadTuple_ext rfl (by simp) (by simp) (by simp)
    · rw [tryQuad_neg (by omega), quadInvolutionMap_eq]
      simp only [hb0, hb1, hb2, hb3]; exact tryQuad_neg (by omega)
  · have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryQuad_pos h01 (by omega) (by omega) (by omega), quadInvolutionMap_eq]
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    have hn3 : moveBit moveOdd ((I.1 3).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb3]; rfl
    simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
      hb0, hb1, hn2, hn3]
    rw [tryQuad_pos h01 (by omega) (by omega) (by omega)]
    exact quadTuple_ext rfl rfl (by simp; omega) (by simp; omega)
  · rw [quadInvolutionMap_eq]; simp only [hb0, hb1, hb2, hb3]
  · rw [quadInvolutionMap_eq]; simp only [hb0, hb1, hb2, hb3]
  · by_cases hlt : (I.1 3).val + 1 < K
    · rw [tryQuad_pos h01 (by omega) (by omega) hlt, quadInvolutionMap_eq]
      have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
      have hn3 : moveBit moveOdd ((I.1 3).val + 1) = false := by rw [moveBit_add_one, hb3]; rfl
      simp only [mkQuadTuple_val_0, mkQuadTuple_val_1, mkQuadTuple_val_2, mkQuadTuple_val_3,
        hb0, hb1, hn2, hn3]
      rw [tryQuad_pos h01 (by omega) (by omega) (by omega)]
      exact quadTuple_ext rfl rfl (by simp) (by simp)
    · rw [tryQuad_neg (by omega), quadInvolutionMap_eq]
      simp only [hb0, hb1, hb2, hb3]; exact tryQuad_neg (by omega)
  · rw [quadInvolutionMap_eq]; simp only [hb0, hb1, hb2, hb3]
  · rw [quadInvolutionMap_eq]; simp only [hb0, hb1, hb2, hb3]
  · rw [quadInvolutionMap_eq]; simp only [hb0, hb1, hb2, hb3]
  · rw [quadInvolutionMap_eq]; simp only [hb0, hb1, hb2, hb3]

/-- Explicit parity-compensating involution on strictly increasing 4-tuples of ranks in `Fin K`
pairing every slow-moving quadruple (`quadStepMove < 3 / 2`) with a strictly earlier quadruple so
that the pair's total displacement in round `t + 1` is at least `3`. -/
def quadInvolution {K : ℕ} (moveOdd : Bool) :
    Equiv.Perm {q : Fin 4 → Fin K // StrictMono q} where
  toFun := quadInvolutionMap moveOdd
  invFun := quadInvolutionMap moveOdd
  left_inv := quadInvolutionMap_involutive moveOdd
  right_inv := quadInvolutionMap_involutive moveOdd

@[simp]
theorem quadInvolution_symm {K : ℕ} (moveOdd : Bool) :
    (quadInvolution (K := K) moveOdd).symm = quadInvolution moveOdd := by rfl

@[simp]
theorem quadInvolution_apply_apply {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    quadInvolution moveOdd (quadInvolution moveOdd I) = I :=
  quadInvolutionMap_involutive moveOdd I

private noncomputable def linMove {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) : ℝ :=
  swRankMove moveOdd (I.1 0) / 2 + swRankMove moveOdd (I.1 1) +
    swRankMove moveOdd (I.1 2) + swRankMove moveOdd (I.1 3)

private lemma linMove_eq_bits {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
  linMove moveOdd I =
    (if moveBit moveOdd (I.1 0).val = true then (1 : ℝ) else 0) / 2 +
      (if moveBit moveOdd (I.1 1).val = true then 1 else 0) +
      (if moveBit moveOdd (I.1 2).val = true then 1 else 0) +
      (if moveBit moveOdd (I.1 3).val = true then 1 else 0) := rfl

private lemma linMove_mkQuadTuple {K : ℕ} (moveOdd : Bool) (v₀ v₁ v₂ v₃ : ℕ)
    (h01 : v₀ < v₁) (h12 : v₁ < v₂) (h23 : v₂ < v₃) (h3K : v₃ < K) :
    linMove moveOdd (mkQuadTuple v₀ v₁ v₂ v₃ h01 h12 h23 h3K) =
      (if moveBit moveOdd v₀ = true then (1 : ℝ) else 0) / 2 +
        (if moveBit moveOdd v₁ = true then 1 else 0) +
        (if moveBit moveOdd v₂ = true then 1 else 0) +
        (if moveBit moveOdd v₃ = true then 1 else 0) := rfl

private lemma quadInvolution_lin_props {K : ℕ} (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    3 ≤ linMove moveOdd I + linMove moveOdd (quadInvolution moveOdd I) ∧
      (linMove moveOdd I < 3 / 2 →
        (∀ r : Fin 4, (quadInvolution moveOdd I).1 r ≤ I.1 r) ∧
          quadInvolution moveOdd I ≠ I) := by
  have h01 : (I.1 0).val < (I.1 1).val := I.2 (by decide : (0 : Fin 4) < 1)
  have h12 : (I.1 1).val < (I.1 2).val := I.2 (by decide : (1 : Fin 4) < 2)
  have h23 : (I.1 2).val < (I.1 3).val := I.2 (by decide : (2 : Fin 4) < 3)
  have h3K : (I.1 3).val < K := (I.1 3).isLt
  change 3 ≤ linMove moveOdd I + linMove moveOdd (quadInvolutionMap moveOdd I) ∧
    (linMove moveOdd I < 3 / 2 →
      (∀ r : Fin 4, (quadInvolutionMap moveOdd I).1 r ≤ I.1 r) ∧
        quadInvolutionMap moveOdd I ≠ I)
  rw [quadInvolutionMap_eq moveOdd I]
  cases hb0 : moveBit moveOdd (I.1 0).val <;>
    cases hb1 : moveBit moveOdd (I.1 1).val <;>
    cases hb2 : moveBit moveOdd (I.1 2).val <;>
    cases hb3 : moveBit moveOdd (I.1 3).val <;>
    dsimp only
  · have hg01 := same_moveBit_gap h01 (hb0.trans hb1.symm)
    rw [tryQuad_pos (by omega) (by omega) (by omega) (by omega), linMove_mkQuadTuple,
      linMove_eq_bits]
    have hn1 : moveBit moveOdd ((I.1 1).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb1]; rfl
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    have hn3 : moveBit moveOdd ((I.1 3).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb3]; rfl
    refine ⟨by simp [hb0, hb1, hb2, hb3, hn1, hn2, hn3]; norm_num,
      fun _ ↦ ⟨fun r ↦ by fin_cases r <;> simp [Fin.le_def], fun heq ↦ ?_⟩⟩
    have hv := congr_arg (fun T : {q : Fin 4 → Fin K // StrictMono q} ↦ (T.1 1).val) heq
    simp at hv; omega
  · have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryQuad_pos h01 (by omega) (by omega) h3K, linMove_mkQuadTuple, linMove_eq_bits]
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    refine ⟨by simp [hb0, hb1, hb2, hb3, hn2]; norm_num,
      fun _ ↦ ⟨fun r ↦ by fin_cases r <;> simp [Fin.le_def], fun heq ↦ ?_⟩⟩
    have hv := congr_arg (fun T : {q : Fin 4 → Fin K // StrictMono q} ↦ (T.1 2).val) heq
    simp at hv; omega
  · have hg01 := same_moveBit_gap h01 (hb0.trans hb1.symm)
    rw [tryQuad_pos (by omega) (by omega) h23 h3K, linMove_mkQuadTuple, linMove_eq_bits]
    have hn1 : moveBit moveOdd ((I.1 1).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb1]; rfl
    refine ⟨by simp [hb0, hb1, hb2, hb3, hn1]; norm_num,
      fun _ ↦ ⟨fun r ↦ by fin_cases r <;> simp [Fin.le_def], fun heq ↦ ?_⟩⟩
    have hv := congr_arg (fun T : {q : Fin 4 → Fin K // StrictMono q} ↦ (T.1 1).val) heq
    simp at hv; omega
  · have hg23 := same_moveBit_gap h23 (hb2.trans hb3.symm)
    rw [tryQuad_pos h01 (by omega) (by omega) h3K, linMove_mkQuadTuple, linMove_eq_bits]
    have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
    simp [hb0, hb1, hb2, hb3, hn2]; norm_num
  · have hg23 := same_moveBit_gap h23 (hb2.trans hb3.symm)
    rw [tryQuad_pos h01 h12 (by omega) (by omega), linMove_mkQuadTuple, linMove_eq_bits]
    have hn3 : moveBit moveOdd ((I.1 3).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb3]; rfl
    refine ⟨by simp [hb0, hb1, hb2, hb3, hn3]; norm_num,
      fun _ ↦ ⟨fun r ↦ by fin_cases r <;> simp [Fin.le_def], fun heq ↦ ?_⟩⟩
    have hv := congr_arg (fun T : {q : Fin 4 → Fin K // StrictMono q} ↦ (T.1 3).val) heq
    simp at hv; omega
  · by_cases hlt : (I.1 3).val + 1 < K
    · rw [tryQuad_pos h01 h12 (by omega) hlt, linMove_mkQuadTuple, linMove_eq_bits]
      have hn3 : moveBit moveOdd ((I.1 3).val + 1) = false := by rw [moveBit_add_one, hb3]; rfl
      simp [hb0, hb1, hb2, hb3, hn3]; norm_num
    · rw [tryQuad_neg (by omega), linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryQuad_pos (by omega) (by omega) h23 h3K, linMove_mkQuadTuple, linMove_eq_bits]
    have hn1 : moveBit moveOdd ((I.1 1).val + 1) = false := by rw [moveBit_add_one, hb1]; rfl
    simp [hb0, hb1, hb2, hb3, hn1]; norm_num
  · by_cases hlt : (I.1 3).val + 1 < K
    · rw [tryQuad_pos (by omega) (by omega) (by omega) hlt, linMove_mkQuadTuple, linMove_eq_bits]
      have hn1 : moveBit moveOdd ((I.1 1).val + 1) = false := by rw [moveBit_add_one, hb1]; rfl
      have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
      have hn3 : moveBit moveOdd ((I.1 3).val + 1) = false := by rw [moveBit_add_one, hb3]; rfl
      simp [hb0, hb1, hb2, hb3, hn1, hn2, hn3]; norm_num
    · rw [tryQuad_neg (by omega), linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · have hg12 := same_moveBit_gap h12 (hb1.trans hb2.symm)
    rw [tryQuad_pos h01 (by omega) (by omega) (by omega), linMove_mkQuadTuple, linMove_eq_bits]
    have hn2 : moveBit moveOdd ((I.1 2).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb2]; rfl
    have hn3 : moveBit moveOdd ((I.1 3).val - 1) = true := by
      rw [moveBit_sub_one (by omega), hb3]; rfl
    refine ⟨by simp [hb0, hb1, hb2, hb3, hn2, hn3]; norm_num,
      fun _ ↦ ⟨fun r ↦ by fin_cases r <;> simp [Fin.le_def], fun heq ↦ ?_⟩⟩
    have hv := congr_arg (fun T : {q : Fin 4 → Fin K // StrictMono q} ↦ (T.1 2).val) heq
    simp at hv; omega
  · rw [linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · rw [linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · by_cases hlt : (I.1 3).val + 1 < K
    · rw [tryQuad_pos h01 (by omega) (by omega) hlt, linMove_mkQuadTuple, linMove_eq_bits]
      have hn2 : moveBit moveOdd ((I.1 2).val + 1) = false := by rw [moveBit_add_one, hb2]; rfl
      have hn3 : moveBit moveOdd ((I.1 3).val + 1) = false := by rw [moveBit_add_one, hb3]; rfl
      simp [hb0, hb1, hb2, hb3, hn2, hn3]; norm_num
    · rw [tryQuad_neg (by omega), linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · rw [linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · rw [linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · rw [linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num
  · rw [linMove_eq_bits]; simp [hb0, hb1, hb2, hb3]; norm_num

/-- Properties of `quadInvolution`: every bijected pair of quadruples moves by at least `3` in
total, and every quadruple moving by strictly less than `3 / 2` is mapped to a strictly smaller
rank 4-tuple. -/
theorem quadInvolution_spec {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool)
    (I : {q : Fin 4 → Fin K // StrictMono q}) :
    3 ≤ quadStepMove pos moveOdd I + quadStepMove pos moveOdd (quadInvolution moveOdd I) ∧
      (quadStepMove pos moveOdd I < 3 / 2 →
        (∀ r : Fin 4, (quadInvolution moveOdd I).1 r ≤ I.1 r) ∧
          quadInvolution moveOdd I ≠ I) := by
  have ⟨hsum, hlt_imp⟩ := quadInvolution_lin_props moveOdd I
  have hI := quadStepMove_ge_linear pos moveOdd I
  have hJ := quadStepMove_ge_linear pos moveOdd (quadInvolution moveOdd I)
  exact ⟨by linarith [show linMove moveOdd I ≤ quadStepMove pos moveOdd I from hI,
    show linMove moveOdd (quadInvolution moveOdd I) ≤
      quadStepMove pos moveOdd (quadInvolution moveOdd I) from hJ],
    fun hlt ↦ hlt_imp (lt_of_le_of_lt hI hlt)⟩

/-- Existence of a symmetric bijection (involution) on strictly increasing rank 4-tuples pairing
slow-moving quadruples with strictly earlier fast-moving quadruples so that paired displacements
sum to at least `3`. -/
theorem exists_quadruple_bijection {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool) :
    ∃ φ : Equiv.Perm {q : Fin 4 → Fin K // StrictMono q},
      φ.symm = φ ∧
      ∀ I : {q : Fin 4 → Fin K // StrictMono q},
        3 ≤ quadStepMove pos moveOdd I + quadStepMove pos moveOdd (φ I) ∧
          (quadStepMove pos moveOdd I < 3 / 2 →
            (∀ r : Fin 4, (φ I).1 r ≤ I.1 r) ∧ φ I ≠ I) :=
  ⟨quadInvolution moveOdd, rfl, quadInvolution_spec pos moveOdd⟩

/-! ### Section 3: Potential Function, Bijected-Pair Bound, and Quadruple Position Bound -/

/-- Deficit `d_t(Q) = max(0, 3t/2 - pos^quad_t(Q))` measuring how far quadruple `Q` lags behind
the benchmark `3t / 2` at round `t`. -/
noncomputable def quadDeficit {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) : ℝ :=
  max 0 (3 * (t : ℝ) / 2 - quadPos pos Q)

theorem quadDeficit_def {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) :
    quadDeficit t pos Q = max 0 (3 * (t : ℝ) / 2 - quadPos pos Q) := by rfl

theorem quadDeficit_nonneg {K : ℕ} (t : ℕ) (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) : 0 ≤ quadDeficit t pos Q :=
  le_max_left 0 _

/-- Exponential deficit weight `w_t(Q) = (1 + ε)^(d_t(Q) / 3)` of quadruple `Q` at round `t`. -/
noncomputable def quadWeight {K : ℕ} (ε : ℝ) (t : ℕ) (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) : ℝ :=
  (1 + ε) ^ (quadDeficit t pos Q / 3)

theorem quadWeight_def {K : ℕ} (ε : ℝ) (t : ℕ) (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) :
    quadWeight ε t pos Q = (1 + ε) ^ (quadDeficit t pos Q / 3) := by rfl

theorem one_le_quadWeight {K : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (t : ℕ) (pos : Fin K → ℕ)
    (Q : {s : Finset (Fin K) // s.card = 4}) : 1 ≤ quadWeight ε t pos Q :=
  Real.one_le_rpow (by linarith) (div_nonneg (quadDeficit_nonneg t pos Q) (by norm_num))

/-- Total potential `ψ(t) = ∑_Q w_t(Q)` summed over all `K.choose 4` coin quadruples `Q`. -/
noncomputable def quadPotential {K : ℕ} (ε : ℝ) (t : ℕ) (pos : Fin K → ℕ) : ℝ :=
  ∑ Q : {s : Finset (Fin K) // s.card = 4}, quadWeight ε t pos Q

theorem quadPotential_def {K : ℕ} (ε : ℝ) (t : ℕ) (pos : Fin K → ℕ) :
    quadPotential ε t pos = ∑ Q : {s : Finset (Fin K) // s.card = 4}, quadWeight ε t pos Q := by
  rfl

@[simp]
theorem quadPotential_initPos {K : ℕ} (ε : ℝ) :
    quadPotential ε 0 (initPos K) = (K.choose 4 : ℝ) := by
  rw [quadPotential_def]
  have h1 : ∀ Q : {s : Finset (Fin K) // s.card = 4}, quadWeight ε 0 (initPos K) Q = 1 :=
    fun Q ↦ by simp [quadWeight_def, quadDeficit_def]
  simp only [h1, sum_const, card_univ, nsmul_one, card_quadruple]

private lemma rpow_add_neg_le_add_inv {B α : ℝ} (hB : 1 ≤ B) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    B ^ α + B ^ (-α) ≤ B + B⁻¹ := by
  have hB_pos : 0 < B := by linarith
  set u : ℝ := B ^ α
  have hu1 : 1 ≤ u := Real.one_le_rpow hB hα0
  have huB : u ≤ B := (Real.rpow_le_rpow_of_exponent_le hB hα1).trans_eq (Real.rpow_one B)
  have hu_pos : 0 < u := by linarith
  rw [Real.rpow_neg hB_pos.le]
  have hident : B + B⁻¹ - (u + u⁻¹) = (B - u) * (u * B - 1) / (u * B) := by field_simp; ring
  have hnonneg : 0 ≤ B + B⁻¹ - (u + u⁻¹) :=
    hident ▸ div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

private lemma avg_one_add_inv_le_exp_sq_half {ε : ℝ} (hε : 0 < ε) :
    ((1 + ε) + (1 + ε)⁻¹) / 2 ≤ Real.exp (ε ^ 2 / 2) := by
  have hpos : 0 < 1 + ε := by linarith
  have hident : 1 + ε ^ 2 / 2 - ((1 + ε) + (1 + ε)⁻¹) / 2 = ε ^ 3 / (2 * (1 + ε)) := by
    field_simp; ring
  have h1 : 0 ≤ 1 + ε ^ 2 / 2 - ((1 + ε) + (1 + ε)⁻¹) / 2 := hident ▸ by positivity
  linarith [Real.add_one_le_exp (ε ^ 2 / 2)]

private lemma claim_sum_bijected_of_lt {K : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℕ)
    (pos : Fin K → ℕ) (moveOdd : Bool) (I : {q : Fin 4 → Fin K // StrictMono q})
    (hlt : quadStepMove pos moveOdd I < 3 / 2) :
    quadWeight ε (t + 1) (swStep pos moveOdd) (quadTupleAt pos I) +
        quadWeight ε (t + 1) (swStep pos moveOdd) (quadTupleAt pos (quadInvolution moveOdd I)) ≤
      Real.exp (ε ^ 2 / 2) *
          (quadWeight ε t pos (quadTupleAt pos I) +
            quadWeight ε t pos (quadTupleAt pos (quadInvolution moveOdd I))) + ε := by
  set J := quadInvolution moveOdd I with hJ_def
  set x := quadTupleAt pos I with hx_def
  set y := quadTupleAt pos J with hy_def
  set pos' := swStep pos moveOdd with hpos'_def
  set δ : ℝ := 3 / 2 - quadStepMove pos moveOdd I with hδ_def
  have hmove_nonneg := quadStepMove_nonneg pos moveOdd I
  have hδ_pos : 0 < δ := by linarith
  have hδ_le : δ ≤ 3 / 2 := by linarith
  obtain ⟨hsum_move, hJI_prop⟩ := quadInvolution_spec pos moveOdd I
  have hJI : ∀ r : Fin 4, J.1 r ≤ I.1 r := (hJI_prop hlt).1
  have hmoveJ : 3 / 2 + δ ≤ quadStepMove pos moveOdd J := by rw [← hJ_def] at hsum_move; linarith
  have hpos_yx : quadPos pos y ≤ quadPos pos x := quadPos_quadTupleAt_mono pos hJI
  have hdef_xy : quadDeficit t pos x ≤ quadDeficit t pos y := by
    rw [quadDeficit_def, quadDeficit_def]; exact max_le_max_left 0 (by linarith)
  have hB1 : 1 ≤ 1 + ε := by linarith
  have hB_pos : 0 < 1 + ε := by linarith
  have hw_xy : quadWeight ε t pos x ≤ quadWeight ε t pos y :=
    Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
  have hposx' : quadPos pos' x = quadPos pos x + (3 / 2 - δ) := by
    have h := quadStepMove_def pos moveOdd I
    rw [← hx_def, ← hpos'_def] at h
    linarith
  have hposy' : quadPos pos y + 3 / 2 + δ ≤ quadPos pos' y := by
    have h := quadStepMove_def pos moveOdd J
    rw [← hy_def, ← hpos'_def] at h
    linarith
  have hdef_x' : quadDeficit (t + 1) pos' x ≤ quadDeficit t pos x + δ := by
    rw [quadDeficit_def, Nat.cast_add, Nat.cast_one]
    refine max_le (by linarith [quadDeficit_nonneg t pos x]) ?_
    linarith [show 3 * (t : ℝ) / 2 - quadPos pos x ≤ quadDeficit t pos x from le_max_right 0 _]
  by_cases hdy : δ ≤ quadDeficit t pos y
  · have hdef_y' : quadDeficit (t + 1) pos' y ≤ quadDeficit t pos y - δ := by
      rw [quadDeficit_def, Nat.cast_add, Nat.cast_one]
      refine max_le (by linarith) ?_
      linarith [show 3 * (t : ℝ) / 2 - quadPos pos y ≤ quadDeficit t pos y from le_max_right 0 _]
    set α : ℝ := δ / 3 with hα_def
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := by linarith
    have hwx' : quadWeight ε (t + 1) pos' x ≤ (1 + ε) ^ α * quadWeight ε t pos x := by
      calc
        quadWeight ε (t + 1) pos' x ≤ (1 + ε) ^ ((quadDeficit t pos x + δ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
        _ = (1 + ε) ^ (quadDeficit t pos x / 3 + α) := by rw [add_div]
        _ = (1 + ε) ^ α * quadWeight ε t pos x := by
          rw [Real.rpow_add hB_pos, mul_comm, quadWeight_def]
    have hwy' : quadWeight ε (t + 1) pos' y ≤ (1 + ε) ^ (-α) * quadWeight ε t pos y := by
      calc
        quadWeight ε (t + 1) pos' y ≤ (1 + ε) ^ ((quadDeficit t pos y - δ) / 3) :=
          Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
        _ = (1 + ε) ^ (quadDeficit t pos y / 3 + (-α)) := by congr 1; ring
        _ = (1 + ε) ^ (-α) * quadWeight ε t pos y := by
          rw [Real.rpow_add hB_pos, mul_comm, quadWeight_def]
    have hrpow_le : (1 + ε) ^ (-α) ≤ (1 + ε) ^ α :=
      Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
    have hrearr : (1 + ε) ^ α * quadWeight ε t pos x + (1 + ε) ^ (-α) * quadWeight ε t pos y ≤
        (((1 + ε) ^ α + (1 + ε) ^ (-α)) / 2) * (quadWeight ε t pos x + quadWeight ε t pos y) := by
      nlinarith
    have hcoeff : ((1 + ε) ^ α + (1 + ε) ^ (-α)) / 2 ≤ Real.exp (ε ^ 2 / 2) := by
      linarith [rpow_add_neg_le_add_inv hB1 hα0 hα1, avg_one_add_inv_le_exp_sq_half hε]
    have hw_sum_nonneg : 0 ≤ quadWeight ε t pos x + quadWeight ε t pos y := by
      linarith [one_le_quadWeight hε.le t pos x, one_le_quadWeight hε.le t pos y]
    linarith [mul_le_mul_of_nonneg_right hcoeff hw_sum_nonneg]
  · push Not at hdy
    have hdef_y' : quadDeficit (t + 1) pos' y = 0 := by
      rw [quadDeficit_def, Nat.cast_add, Nat.cast_one, max_eq_left_iff]
      linarith [show 3 * (t : ℝ) / 2 - quadPos pos y ≤ quadDeficit t pos y from le_max_right 0 _]
    have hwy' : quadWeight ε (t + 1) pos' y = 1 := by simp [quadWeight_def, hdef_y']
    have hwx' : quadWeight ε (t + 1) pos' x ≤ 1 + ε :=
      (Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)).trans_eq (Real.rpow_one (1 + ε))
    have hwx1 := one_le_quadWeight hε.le t pos x
    have hwy1 := one_le_quadWeight hε.le t pos y
    have hexp1 : 1 ≤ Real.exp (ε ^ 2 / 2) := Real.one_le_exp (by positivity)
    nlinarith

/-- Bijected-pair potential bound: for any `0 < ε` and any rank 4-tuple `I` paired with
`quadInvolution moveOdd I` along `swStep pos moveOdd`, the sum of weights at round `t + 1` is at
most `exp(ε^2 / 2)` times the sum of weights at round `t`, plus `ε`. -/
theorem claim_sum_bijected {K : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℕ) (pos : Fin K → ℕ)
    (moveOdd : Bool) (I : {q : Fin 4 → Fin K // StrictMono q}) :
    quadWeight ε (t + 1) (swStep pos moveOdd) (quadTupleAt pos I) +
        quadWeight ε (t + 1) (swStep pos moveOdd) (quadTupleAt pos (quadInvolution moveOdd I)) ≤
      Real.exp (ε ^ 2 / 2) *
          (quadWeight ε t pos (quadTupleAt pos I) +
            quadWeight ε t pos (quadTupleAt pos (quadInvolution moveOdd I))) + ε := by
  by_cases hI : quadStepMove pos moveOdd I < 3 / 2
  · exact claim_sum_bijected_of_lt hε t pos moveOdd I hI
  · by_cases hJ : quadStepMove pos moveOdd (quadInvolution moveOdd I) < 3 / 2
    · have hsymm := claim_sum_bijected_of_lt hε t pos moveOdd (quadInvolution moveOdd I) hJ
      rw [quadInvolution_apply_apply] at hsymm
      linarith
    · push Not at hI hJ
      let x := quadTupleAt pos I
      let y := quadTupleAt pos (quadInvolution moveOdd I)
      let pos' := swStep pos moveOdd
      have hB1 : 1 ≤ 1 + ε := by linarith
      have hdx : quadDeficit (t + 1) pos' x ≤ quadDeficit t pos x := by
        rw [quadDeficit_def, Nat.cast_add, Nat.cast_one]
        refine max_le (quadDeficit_nonneg t pos x) ?_
        linarith [quadStepMove_def pos moveOdd I,
          show 3 * (t : ℝ) / 2 - quadPos pos x ≤ quadDeficit t pos x from le_max_right 0 _]
      have hdy : quadDeficit (t + 1) pos' y ≤ quadDeficit t pos y := by
        rw [quadDeficit_def, Nat.cast_add, Nat.cast_one]
        refine max_le (quadDeficit_nonneg t pos y) ?_
        linarith [quadStepMove_def pos moveOdd (quadInvolution moveOdd I),
          show 3 * (t : ℝ) / 2 - quadPos pos y ≤ quadDeficit t pos y from le_max_right 0 _]
      have hwx : quadWeight ε (t + 1) pos' x ≤ quadWeight ε t pos x :=
        Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
      have hwy : quadWeight ε (t + 1) pos' y ≤ quadWeight ε t pos y :=
        Real.rpow_le_rpow_of_exponent_le hB1 (by linarith)
      have hwx1 := one_le_quadWeight hε.le t pos x
      have hwy1 := one_le_quadWeight hε.le t pos y
      have hexp1 : 1 ≤ Real.exp (ε ^ 2 / 2) := Real.one_le_exp (by positivity)
      nlinarith

/-- Single-round recurrence bound on `quadPotential` under `swStep pos moveOdd`. -/
theorem quadPotential_swStep_le {K : ℕ} {ε : ℝ} (hε : 0 < ε) (t : ℕ) (pos : Fin K → ℕ)
    (moveOdd : Bool) :
    quadPotential ε (t + 1) (swStep pos moveOdd) ≤
      Real.exp (ε ^ 2 / 2) * quadPotential ε t pos + ε * (K.choose 4 : ℝ) / 2 := by
  let pos' := swStep pos moveOdd
  let φ := quadInvolution (K := K) moveOdd
  have hsum_pair :
      ∑ I : {q : Fin 4 → Fin K // StrictMono q},
          (quadWeight ε (t + 1) pos' (quadTupleAt pos I) +
            quadWeight ε (t + 1) pos' (quadTupleAt pos (φ I))) ≤
        ∑ I : {q : Fin 4 → Fin K // StrictMono q},
          (Real.exp (ε ^ 2 / 2) *
              (quadWeight ε t pos (quadTupleAt pos I) +
                quadWeight ε t pos (quadTupleAt pos (φ I))) + ε) :=
    sum_le_sum fun I _ ↦ claim_sum_bijected hε t pos moveOdd I
  have hpot_eq : ∀ (u : ℕ) (p : Fin K → ℕ),
      ∑ I : {q : Fin 4 → Fin K // StrictMono q}, quadWeight ε u p (quadTupleAt pos I) =
        quadPotential ε u p := fun u p ↦ by
    rw [quadPotential_def, ← (quadTupleAtEquiv pos).sum_comp]; rfl
  have hpot_phi : ∀ (u : ℕ) (p : Fin K → ℕ),
      ∑ I : {q : Fin 4 → Fin K // StrictMono q}, quadWeight ε u p (quadTupleAt pos (φ I)) =
        quadPotential ε u p := fun u p ↦ by
    rw [Equiv.sum_comp φ (fun I ↦ quadWeight ε u p (quadTupleAt pos I)), hpot_eq]
  have hcardI : Fintype.card {q : Fin 4 → Fin K // StrictMono q} = K.choose 4 := by
    rw [Fintype.card_congr (quadTupleAtEquiv (initPos K)), card_quadruple]
  rw [sum_add_distrib, hpot_eq, hpot_phi, sum_add_distrib, ← mul_sum, sum_add_distrib,
    hpot_eq, hpot_phi, sum_const, card_univ, hcardI, nsmul_eq_mul] at hsum_pair
  linarith

/-- Multi-round potential bound along `swTrajectory K moveOdd τ`. -/
theorem quadPotential_swTrajectory_le {K : ℕ} {ε : ℝ} (hε : 0 < ε) (moveOdd : ℕ → Bool)
    (τ : ℕ) :
    quadPotential ε τ (swTrajectory K moveOdd τ) ≤
      Real.exp ((τ : ℝ) * ε ^ 2 / 2) * (K.choose 4 : ℝ) * (1 + 1 / ε) := by
  let A : ℝ := (K.choose 4 : ℝ)
  have hA_nonneg : 0 ≤ A := Nat.cast_nonneg _
  have hrec : ∀ m : ℕ,
      quadPotential ε m (swTrajectory K moveOdd m) ≤
        Real.exp ((m : ℝ) * ε ^ 2 / 2) * A +
          (Real.exp ((m : ℝ) * ε ^ 2 / 2) - 1) * A / ε := by
    intro m; induction m with
    | zero => simp [A]
    | succ m ih =>
      rw [swTrajectory_succ]
      have hstep := quadPotential_swStep_le hε m (swTrajectory K moveOdd m) (moveOdd m)
      let E : ℝ := Real.exp (ε ^ 2 / 2)
      let Em : ℝ := Real.exp ((m : ℝ) * ε ^ 2 / 2)
      have hE_pos : 0 < E := Real.exp_pos _
      have hE_ge : 1 + ε ^ 2 / 2 ≤ E := by linarith [Real.add_one_le_exp (ε ^ 2 / 2)]
      have hexp_succ : Real.exp (((m + 1 : ℕ) : ℝ) * ε ^ 2 / 2) = E * Em := by
        rw [Nat.cast_add, Nat.cast_one]
        have : ((m : ℝ) + 1) * ε ^ 2 / 2 = ε ^ 2 / 2 + (m : ℝ) * ε ^ 2 / 2 := by ring
        rw [this, Real.exp_add]
      rw [hexp_succ]
      have hmul := mul_le_mul_of_nonneg_left ih hE_pos.le
      have hkey : ε * A / 2 ≤ (E - 1) * A / ε := by
        rw [le_div_iff₀ hε]
        have : ε * A / 2 * ε = (ε ^ 2 / 2) * A := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (by linarith) hA_nonneg
      have halg : E * (Em * A + (Em - 1) * A / ε) + (E - 1) * A / ε =
          E * Em * A + (E * Em - 1) * A / ε := by field_simp; ring
      linarith
  have hτ := hrec τ
  have hsub : (Real.exp ((τ : ℝ) * ε ^ 2 / 2) - 1) * A / ε ≤
      Real.exp ((τ : ℝ) * ε ^ 2 / 2) * (A / ε) := by
    have : 0 ≤ A / ε := div_nonneg hA_nonneg hε.le
    have : (Real.exp ((τ : ℝ) * ε ^ 2 / 2) - 1) * A / ε =
        Real.exp ((τ : ℝ) * ε ^ 2 / 2) * (A / ε) - A / ε := by ring
    linarith
  calc
    quadPotential ε τ (swTrajectory K moveOdd τ) ≤
        Real.exp ((τ : ℝ) * ε ^ 2 / 2) * A +
          (Real.exp ((τ : ℝ) * ε ^ 2 / 2) - 1) * A / ε := hτ
    _ ≤ Real.exp ((τ : ℝ) * ε ^ 2 / 2) * A + Real.exp ((τ : ℝ) * ε ^ 2 / 2) * (A / ε) := by
      linarith
    _ = Real.exp ((τ : ℝ) * ε ^ 2 / 2) * A * (1 + 1 / ε) := by ring

private lemma nat_choose_le_pow : ∀ (r K : ℕ), K.choose r ≤ K ^ r
  | 0, _ => by simp
  | _ + 1, 0 => by simp
  | r + 1, K + 1 => by
    rw [Nat.choose_succ_succ]
    calc
      K.choose r + K.choose (r + 1) ≤ K ^ r + K ^ (r + 1) :=
        Nat.add_le_add (nat_choose_le_pow r K) (nat_choose_le_pow (r + 1) K)
      _ = K ^ r * (K + 1) := by ring
      _ ≤ (K + 1) ^ r * (K + 1) :=
        Nat.mul_le_mul_right (K + 1) (Nat.pow_le_pow_left (Nat.le_succ K) r)
      _ = (K + 1) ^ (r + 1) := by ring

private lemma lem_quadruple_log_bound {k n τ : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε)
    (hε_lt : ε < 3 / 10) (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (moveOdd : ℕ → Bool)
    (hτ : τ ≤ n) :
    let p := swTrajectory (2 ^ k) moveOdd τ
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    3 * (τ : ℝ) / 2 - (3 + ε + 1 / 8) * ε * (n : ℝ) ≤
      (posc p ⟨0, by omega⟩ : ℝ) / 2 + (posc p ⟨1, by omega⟩ : ℝ) +
        (posc p ⟨2, by omega⟩ : ℝ) + (posc p ⟨3, by omega⟩ : ℝ) := by
  intro p h4
  have hτn : (τ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hτ
  let Q₀ := topQuadruple h4 p
  have hQ₀_pos : quadPos p Q₀ =
      (posc p ⟨0, by omega⟩ : ℝ) / 2 + (posc p ⟨1, by omega⟩ : ℝ) +
        (posc p ⟨2, by omega⟩ : ℝ) + (posc p ⟨3, by omega⟩ : ℝ) :=
    quadPos_topQuadruple h4 p
  rw [← hQ₀_pos]
  have hw_le_pot : quadWeight ε τ p Q₀ ≤ quadPotential ε τ p := by
    rw [quadPotential_def]
    exact single_le_sum (fun Q _ ↦ by linarith [one_le_quadWeight hε.le τ p Q]) (mem_univ Q₀)
  have hpot_le := quadPotential_swTrajectory_le (K := 2 ^ k) hε moveOdd τ
  have hchoose_le : (((2 ^ k).choose 4 : ℕ) : ℝ) ≤ (((2 ^ k : ℕ) : ℝ)) ^ 4 := by
    exact_mod_cast nat_choose_le_pow 4 (2 ^ k)
  have hpow_pos : (0 : ℝ) < (((2 ^ k : ℕ) : ℝ)) ^ 4 := by positivity
  have h1_inv_pos : 0 < 1 + 1 / ε := by positivity
  have hexp_pos : 0 < Real.exp ((τ : ℝ) * ε ^ 2 / 2) := Real.exp_pos _
  have hw_upper :
      quadWeight ε τ p Q₀ ≤
        Real.exp ((τ : ℝ) * ε ^ 2 / 2) * (((2 ^ k : ℕ) : ℝ)) ^ 4 * (1 + 1 / ε) :=
    hw_le_pot.trans (hpot_le.trans (by gcongr))
  set d : ℝ := quadDeficit τ p Q₀ with hd_def
  have hd_nonneg : 0 ≤ d := quadDeficit_nonneg τ p Q₀
  have hB_pos : 0 < 1 + ε := by linarith
  have hw_pos : 0 < quadWeight ε τ p Q₀ := by
    rw [quadWeight_def]; exact Real.rpow_pos_of_pos hB_pos _
  have hlog := Real.log_le_log hw_pos hw_upper
  rw [quadWeight_def, ← hd_def, Real.log_rpow hB_pos,
    Real.log_mul (mul_pos hexp_pos hpow_pos).ne' h1_inv_pos.ne',
    Real.log_mul hexp_pos.ne' hpow_pos.ne', Real.log_exp, Real.log_pow,
    Nat.cast_pow, Real.log_pow] at hlog
  push_cast at hlog
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact (Real.log_le_log (by norm_num) h2).trans_eq (Real.log_exp 1)
  have hlog_inv : Real.log (1 + 1 / ε) ≤ 1 / ε := by
    have hle : 1 + 1 / ε ≤ Real.exp (1 / ε) := by linarith [Real.add_one_le_exp (1 / ε)]
    exact (Real.log_le_log h1_inv_pos hle).trans_eq (Real.log_exp (1 / ε))
  have hlog_eps : ε / 2 ≤ Real.log (1 + ε) := by
    have hexp : -Real.log (1 + ε) + 1 ≤ (1 + ε)⁻¹ := by
      have h := Real.add_one_le_exp (-Real.log (1 + ε))
      rwa [Real.exp_neg, Real.exp_log hB_pos] at h
    have hident : 1 - (1 + ε)⁻¹ - ε / 2 = ε * (1 - ε) / (2 * (1 + ε)) := by field_simp; ring
    have hnonneg : 0 ≤ 1 - (1 + ε)⁻¹ - ε / 2 :=
      hident ▸ div_nonneg (mul_nonneg hε.le (by linarith)) (by positivity)
    linarith
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hd_log : d / 3 * (ε / 2) ≤ (n : ℝ) * ε ^ 2 / 2 + 4 * (k : ℝ) + 1 / ε := by
    have h1 : d / 3 * (ε / 2) ≤ d / 3 * Real.log (1 + ε) :=
      mul_le_mul_of_nonneg_left hlog_eps (by positivity)
    have h2 : (τ : ℝ) * ε ^ 2 / 2 ≤ (n : ℝ) * ε ^ 2 / 2 := by gcongr
    have h3 : 4 * ((k : ℝ) * Real.log (2 : ℝ)) ≤ 4 * (k : ℝ) := by nlinarith
    linarith
  have hd_bound : d ≤ 3 * ε * (n : ℝ) + 24 * (k : ℝ) / ε + 6 / ε ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hd_log (by positivity : (0 : ℝ) ≤ 6 / ε)
    have hlhs : 6 / ε * (d / 3 * (ε / 2)) = d := by field_simp; ring
    have hrhs : 6 / ε * ((n : ℝ) * ε ^ 2 / 2 + 4 * (k : ℝ) + 1 / ε) =
        3 * ε * (n : ℝ) + 24 * (k : ℝ) / ε + 6 / ε ^ 2 := by field_simp; ring
    linarith
  have hterm1 : 24 * (k : ℝ) / ε ≤ ε ^ 2 * (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ ε ^ 2)
    have hlhs : ε ^ 2 * (24 * (k : ℝ) / ε ^ 3) = 24 * (k : ℝ) / ε := by field_simp
    linarith
  have hterm2 : 6 / ε ^ 2 ≤ ε / 8 * (n : ℝ) := by
    have hn48 : 48 / ε ^ 3 ≤ (n : ℝ) :=
      (div_le_div_of_nonneg_right (by linarith : 48 ≤ 24 * (k : ℝ)) (by positivity)).trans hn
    have hmul := mul_le_mul_of_nonneg_left hn48 (by positivity : 0 ≤ ε / 8)
    have hlhs : ε / 8 * (48 / ε ^ 3) = 6 / ε ^ 2 := by field_simp; ring
    linarith
  have hd_lt : d ≤ (3 + ε + 1 / 8) * ε * (n : ℝ) := by nlinarith
  have hdef_ge : 3 * (τ : ℝ) / 2 - quadPos p Q₀ ≤ d := le_max_right 0 _
  linarith

/-- At every round `0 ≤ τ ≤ n` of the Spencer-Winkler coin game on `2^k` coins (`2 ≤ k`) with
`0 < ε` and `24k / ε^3 ≤ n`, the weighted sum `(1/2) posc_τ(1) + posc_τ(2) + posc_τ(3) + posc_τ(4)`
of the four smallest coin positions is at least `3τ / 2 - 5εn`. -/
theorem lem_quadruple {k n τ : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (moveOdd : ℕ → Bool) (hτ : τ ≤ n) :
    let p := swTrajectory (2 ^ k) moveOdd τ
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    3 * (τ : ℝ) / 2 - 5 * ε * (n : ℝ) ≤
      (posc p ⟨0, by omega⟩ : ℝ) / 2 + (posc p ⟨1, by omega⟩ : ℝ) +
        (posc p ⟨2, by omega⟩ : ℝ) + (posc p ⟨3, by omega⟩ : ℝ) := by
  intro p h4
  have hτn : (τ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hτ
  have hn_nonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  by_cases hε_big : 3 / 10 ≤ ε
  · have h0 : 0 ≤ (posc p ⟨0, by omega⟩ : ℝ) := Nat.cast_nonneg _
    have h1 : 0 ≤ (posc p ⟨1, by omega⟩ : ℝ) := Nat.cast_nonneg _
    have h2 : 0 ≤ (posc p ⟨2, by omega⟩ : ℝ) := Nat.cast_nonneg _
    have h3 : 0 ≤ (posc p ⟨3, by omega⟩ : ℝ) := Nat.cast_nonneg _
    nlinarith
  · push Not at hε_big
    have hlog := lem_quadruple_log_bound hk hε hε_big hn moveOdd hτ
    have hmul5 : (3 + ε + 1 / 8) * (ε * (n : ℝ)) ≤ 5 * (ε * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε.le hn_nonneg)
    dsimp only at hlog
    linarith

/-- Sharp `- 4εn` form of `lem_quadruple` in the active regime `0 < ε ≤ 3 / 14`:
`(1/2) posc_τ(1) + posc_τ(2) + posc_τ(3) + posc_τ(4) ≥ 3τ / 2 - 4εn`. -/
theorem lem_quadruple_sharp {k n τ : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε) (hε_le : ε ≤ 3 / 14)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (moveOdd : ℕ → Bool) (hτ : τ ≤ n) :
    let p := swTrajectory (2 ^ k) moveOdd τ
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    3 * (τ : ℝ) / 2 - 4 * ε * (n : ℝ) ≤
      (posc p ⟨0, by omega⟩ : ℝ) / 2 + (posc p ⟨1, by omega⟩ : ℝ) +
        (posc p ⟨2, by omega⟩ : ℝ) + (posc p ⟨3, by omega⟩ : ℝ) := by
  intro p h4
  have hlog := lem_quadruple_log_bound hk hε (by linarith) hn moveOdd hτ
  have hmul4 : (3 + ε + 1 / 8) * (ε * (n : ℝ)) ≤ 4 * (ε * (n : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε.le (Nat.cast_nonneg n))
  dsimp only at hlog
  linarith

/-- Formulation of `lem_quadruple` along `playCoinGame (swBobStrategy (2 ^ k) n) choices u`. -/
theorem lem_quadruple_playCoinGame {k n : ℕ} {ε : ℝ} (hk : 2 ≤ k) (hε : 0 < ε)
    (hn : 24 * (k : ℝ) / ε ^ 3 ≤ (n : ℝ)) (choices : Fin n → Bool) (u : Fin (n + 1)) :
    let p := playCoinGame (swBobStrategy (2 ^ k) n) choices u
    have h4 : 4 ≤ 2 ^ k := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk)
    3 * (u.val : ℝ) / 2 - 5 * ε * (n : ℝ) ≤
      (posc p ⟨0, by omega⟩ : ℝ) / 2 + (posc p ⟨1, by omega⟩ : ℝ) +
        (posc p ⟨2, by omega⟩ : ℝ) + (posc p ⟨3, by omega⟩ : ℝ) := by
  intro p h4
  have hp : p = swTrajectory (2 ^ k)
      (fun s ↦ if hs : s < n then choices ⟨s, hs⟩ else false) u.val :=
    playCoinGame_swBobStrategy (2 ^ k) n choices u
  rw [hp]
  exact lem_quadruple hk hε hn _ (Nat.le_of_lt_succ u.isLt)

end Papers.arxiv_2410_01951
