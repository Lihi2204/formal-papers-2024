module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Wästlund, "Billiards, Checkers, and
   Quadratic Reciprocity", arXiv:2401.17135, https://arxiv.org/abs/2401.17135. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17135.BilliardCells

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Crossing-Count Parity and Odd-Grid Checker Solutions

This module formalizes the billiard crossing-count parity identity for single-pebble path
colorings and the explicit regular odd-grid checker pattern solving the combined bottom-row and
leftmost-column pebble puzzle from Johan Wästlund's paper *Billiards, Checkers, and Quadratic
Reciprocity* (`arXiv:2401.17135v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_17135.neg_one_pow_checkerCount_pathPredColoring_lt`: for coprime `m` and
  `n` (`1 < m`, `0 < n`), if the billiard path hits `(2 * k, 0)` (`1 ≤ k`, `2 * k < n`) at time
  `t₀ ∈ (0, m * n)`, then `(-1) ^ checkerCount` of the prefix-path checker configuration equals
  `bottomBounceSign m n (2 * k)`.
* `Papers.arxiv_2401_17135.leftColPuzzle`,
  `Papers.arxiv_2401_17135.leftColPuzzle_eq_bottomRowPuzzle_transpose`: the leftmost-column
  pebble puzzle and its identification with the transposed bottom-row puzzle.
* `Papers.arxiv_2401_17135.bottomAndLeftPuzzle`,
  `Papers.arxiv_2401_17135.bottomAndLeftPuzzle_eq_add`: the combined bottom-row and
  leftmost-column pebble puzzle as the modulo-`2` sum `bottomRowPuzzle m n + leftColPuzzle m n`.
* `Papers.arxiv_2401_17135.oddGridChecker`,
  `Papers.arxiv_2401_17135.isPuzzleSolution_oddGridChecker`,
  `Papers.arxiv_2401_17135.checkerCount_oddGridChecker`: for odd `m` and `n`, placing checkers
  on all dark squares with odd `0`-indexed row and column solves `bottomAndLeftPuzzle m n` with
  `(m - 1) * (n - 1) / 4` checkers.
* `Papers.arxiv_2401_17135.checkerCount_oddGridChecker_seven_eleven`,
  `Papers.arxiv_2401_17135.isPuzzleSolution_oddGridChecker_seven_eleven`,
  `Papers.arxiv_2401_17135.neg_one_pow_checkerCount_seven_eleven_four`: concrete `7 × 11`
  (`6 × 10` checkerboard) witnesses.

## Source correspondence

* `main.tex` (`arXiv:2401.17135v1`): Section 5, proof of Theorem 11, and the parity-checkers
  reciprocity pattern illustrated in the final figure of Section 5.
-/

public section

namespace Papers.arxiv_2401_17135

/-! ### 1. Single-Bounce Crossing-Count Parity -/

private lemma pathPredColoring_eq_ite_stepTime {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (P : ℕ → Prop) [DecidablePred P] (cell : Fin m × Fin n) :
    pathPredColoring hm hn P cell = if P (stepTime hm hn hcop cell) then 1 else 0 := by
  rw [pathPredColoring_apply]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨t, ht, hPt, hcell⟩
    have ht' : t < m * n := by rwa [hcop.lcm_eq_mul] at ht
    rwa [← hcell, stepTime_stepCell hm hn hcop ht']
  · intro hP
    refine ⟨stepTime hm hn hcop cell, ?_, hP, stepCell_stepTime hm hn hcop cell⟩
    rw [hcop.lcm_eq_mul]
    exact stepTime_lt hm hn hcop cell

private lemma natCast_checkerCount_eq_sum {m n : ℕ} (c : CheckerConfig m n) :
    ((checkerCount c : ℕ) : ZMod 2) = ∑ d : DarkSquare m n, c d := by
  rw [checkerCount_def, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs with hd
  · have h1 : c d = 1 := by
      generalize hx : c d = x at hd
      fin_cases x
      · exact absurd rfl hd
      · rfl
    simp [h1]
  · push Not at hd
    simp [hd]

private def crossCell {m n : ℕ} : DarkSquare m n × Bool → Fin m × Fin n
  | (d, a) =>
    (⟨if a then (d.1.1 : ℕ) + 1 else (d.1.1 : ℕ), by cases a <;> simp <;> omega⟩,
     ⟨d.1.2, by have := d.1.2.isLt; omega⟩)

private lemma crossCell_injective {m n : ℕ} :
    Function.Injective (crossCell (m := m) (n := n)) := by
  rintro ⟨d₁, a₁⟩ ⟨d₂, a₂⟩ h
  dsimp only [crossCell] at h
  have h1 : (if a₁ then (d₁.1.1 : ℕ) + 1 else (d₁.1.1 : ℕ)) =
      (if a₂ then (d₂.1.1 : ℕ) + 1 else (d₂.1.1 : ℕ)) :=
    congrArg (fun p ↦ (p.1 : ℕ)) h
  have h2 : (d₁.1.2 : ℕ) = (d₂.1.2 : ℕ) := congrArg (fun p ↦ (p.2 : ℕ)) h
  have hp₁ := d₁.add_mod_two
  have hp₂ := d₂.add_mod_two
  cases a₁ <;> cases a₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1
  · exact Prod.ext (DarkSquare.ext (Prod.ext (Fin.ext h1) (Fin.ext h2))) rfl
  · omega
  · omega
  · have hd : d₁ = d₂ := DarkSquare.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext h2))
    exact Prod.ext hd rfl

private lemma natCast_checkerCount_checkerOfColoring {m n : ℕ} (col : Fin m × Fin n → ZMod 2) :
    ((checkerCount (checkerOfColoring col) : ℕ) : ZMod 2) =
      ∑ p : DarkSquare m n × Bool, col (crossCell p) := by
  rw [natCast_checkerCount_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Fintype.sum_bool, checkerOfColoring_apply, add_comm]
  rfl

private def interiorCrossingTimes (m n : ℕ) : Finset ℕ :=
  (Finset.Ioo 0 (m * n)).filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s)

private lemma interiorCrossingTimes_bounds {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ∈ interiorCrossingTimes m n) :
    0 < s ∧ s < m * n ∧ ¬ m ∣ s ∧ ¬ n ∣ s ∧
      0 < billiardCoord m s ∧ billiardCoord m s < m ∧
      0 < billiardCoord n s ∧ billiardCoord n s < n ∧
      (billiardCoord m s - 1 + (billiardCoord n s - 1)) % 2 = 0 := by
  simp only [interiorCrossingTimes, Finset.mem_filter, Finset.mem_Ioo] at hs
  obtain ⟨⟨hs0, hsmn⟩, hmd, hnd⟩ := hs
  have hm2 : ¬ 2 * m ∣ s := fun h ↦ hmd (dvd_trans ⟨2, by ring⟩ h)
  have hn2 : ¬ 2 * n ∣ s := fun h ↦ hnd (dvd_trans ⟨2, by ring⟩ h)
  have hcm0 : 0 < billiardCoord m s := billiardCoord_pos hm hm2
  have hcm : billiardCoord m s < m := billiardCoord_lt hm hmd
  have hcn0 : 0 < billiardCoord n s := billiardCoord_pos hn hn2
  have hcn : billiardCoord n s < n := billiardCoord_lt hn hnd
  have hpm := billiardCoord_mod_two hm (t := s)
  have hpn := billiardCoord_mod_two hn (t := s)
  exact ⟨hs0, hsmn, hmd, hnd, hcm0, hcm, hcn0, hcn, by omega⟩

private def crossingDarkBool {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (s : ℕ) (hs : s ∈ interiorCrossingTimes m n) : DarkSquare m n × Bool :=
  have hb := interiorCrossingTimes_bounds hm hn hs
  (⟨(⟨billiardCoord m s - 1, by omega⟩, ⟨billiardCoord n s - 1, by omega⟩), by
      rw [Combinatorics.Grid.rectGridParity_def]
      ext
      change (billiardCoord m s - 1 + (billiardCoord n s - 1)) % 2 = 0
      exact hb.2.2.2.2.2.2.2.2⟩,
   decide (billiardDir m s * billiardDir n s ≠ 1))

private def crossingStep (n s : ℕ) : ℕ :=
  if billiardDir n s = 1 then s - 1 else s

private lemma stepCell_crossingStep_eq_crossCell {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs : s ∈ interiorCrossingTimes m n) :
    stepCell hm hn (crossingStep n s) = crossCell (crossingDarkBool hm hn s hs) := by
  have hb := interiorCrossingTimes_bounds hm hn hs
  obtain ⟨hs0, _, _, _, hcm0, hcm, hcn0, hcn, _⟩ := hb
  set r := billiardCoord m s - 1
  set c := billiardCoord n s - 1
  have hr : r + 1 < m := by omega
  have hc : c + 1 < n := by omega
  have hpos : billiardPos m n s = (c + 1, r + 1) := by
    simp only [billiardPos_def, Prod.ext_iff]
    omega
  have hpair := stepCell_at_interior hm hn hs0 hr hc hpos
  rcases billiardDir_eq_one_or_neg_one m s with hdm | hdm <;>
    rcases billiardDir_eq_one_or_neg_one n s with hdn | hdn
  · have hcs : crossingStep n s = s - 1 := by simp [crossingStep, hdn]
    rw [hcs, hpair.2.2.2.2.1]
    ext <;> simp [crossCell, crossingDarkBool, hdm, hdn, r, c]
  · have hcs : crossingStep n s = s := by simp [crossingStep, hdn]
    rw [hcs, hpair.2.2.2.2.2]
    ext <;> simp [crossCell, crossingDarkBool, hdm, hdn, r, c]
  · have hcs : crossingStep n s = s - 1 := by simp [crossingStep, hdn]
    rw [hcs, hpair.2.2.2.2.1]
    ext <;> simp [crossCell, crossingDarkBool, hdm, hdn, r, c]
  · have hcs : crossingStep n s = s := by simp [crossingStep, hdn]
    rw [hcs, hpair.2.2.2.2.2]
    ext <;> simp [crossCell, crossingDarkBool, hdm, hdn, r, c]

private lemma stepTime_crossCell_crossingDarkBool {m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (hs : s ∈ interiorCrossingTimes m n) :
    stepTime hm hn hcop (crossCell (crossingDarkBool hm hn s hs)) = crossingStep n s := by
  have hb := interiorCrossingTimes_bounds hm hn hs
  have hlt : crossingStep n s < m * n := by
    simp only [crossingStep]
    split_ifs <;> omega
  rw [← stepCell_crossingStep_eq_crossCell hm hn hs, stepTime_stepCell hm hn hcop hlt]

private lemma crossingStep_injOn {m n s₁ s₂ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hs₁ : s₁ ∈ interiorCrossingTimes m n) (hs₂ : s₂ ∈ interiorCrossingTimes m n)
    (heq : crossingStep n s₁ = crossingStep n s₂) : s₁ = s₂ := by
  have hb₁ := interiorCrossingTimes_bounds hm hn hs₁
  have hb₂ := interiorCrossingTimes_bounds hm hn hs₂
  simp only [crossingStep] at heq
  by_cases hd₁ : billiardDir n s₁ = 1 <;> by_cases hd₂ : billiardDir n s₂ = 1
  · simp only [hd₁, hd₂, ↓reduceIte] at heq
    omega
  · simp only [hd₁, hd₂, ↓reduceIte] at heq
    have hpred := billiardDir_pred_of_not_dvd hn hb₁.1 hb₁.2.2.2.1
    rw [heq, hd₁] at hpred
    exact absurd hpred hd₂
  · simp only [hd₁, hd₂, ↓reduceIte] at heq
    have hpred := billiardDir_pred_of_not_dvd hn hb₂.1 hb₂.2.2.2.1
    rw [← heq, hd₂] at hpred
    exact absurd hpred hd₁
  · simp only [hd₁, hd₂, ↓reduceIte] at heq
    exact heq

private lemma crossingDarkBool_inj {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    {s₁ s₂ : ℕ} (hs₁ : s₁ ∈ interiorCrossingTimes m n) (hs₂ : s₂ ∈ interiorCrossingTimes m n)
    (h : crossingDarkBool hm hn s₁ hs₁ = crossingDarkBool hm hn s₂ hs₂) :
    s₁ = s₂ := by
  apply crossingStep_injOn hm hn hs₁ hs₂
  rw [← stepTime_crossCell_crossingDarkBool hm hn hcop hs₁,
    ← stepTime_crossCell_crossingDarkBool hm hn hcop hs₂, h]

private lemma crossingDarkBool_surj {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : Nat.Coprime m n)
    (p : DarkSquare m n × Bool) :
    ∃ s, ∃ hs : s ∈ interiorCrossingTimes m n, crossingDarkBool hm hn s hs = p := by
  rcases p with ⟨d, a⟩
  set r := (d.1.1 : ℕ)
  set c := (d.1.2 : ℕ)
  have hr : r + 1 < m := by have := d.1.1.isLt; omega
  have hc : c + 1 < n := by have := d.1.2.isLt; omega
  have hpar : (r + c) % 2 = 0 := d.add_mod_two
  set t := stepTime hm hn hcop (crossCell (d, a))
  have ht : t < Nat.lcm m n := by
    rw [hcop.lcm_eq_mul]
    exact stepTime_lt hm hn hcop (crossCell (d, a))
  have hcell_raw : stepCell hm hn t = crossCell (d, a) :=
    stepCell_stepTime hm hn hcop (crossCell (d, a))
  have hcell : stepCell hm hn t =
      (⟨if a then r + 1 else r, by cases a <;> simp <;> omega⟩,
       ⟨if false then c + 1 else c, by simp; omega⟩) := by
    rw [hcell_raw]
    ext <;> simp [crossCell, r, c]
  obtain ⟨s, hs_ioo, hpos, hcases⟩ := stepCell_interior_partner hm hn ht hr hc hpar a false hcell
  rw [hcop.lcm_eq_mul, Finset.mem_Ioo] at hs_ioo
  have hpair := stepCell_at_interior hm hn hs_ioo.1 hr hc hpos
  have hs : s ∈ interiorCrossingTimes m n := by
    simp only [interiorCrossingTimes, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨hs_ioo, hpair.1, hpair.2.1⟩
  refine ⟨s, hs, crossCell_injective ?_⟩
  rw [← stepCell_crossingStep_eq_crossCell hm hn hs, ← hcell_raw]
  congr 1
  rcases hcases with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · have hpred_eq : stepCell hm hn ((t + 1) - 1) = crossCell (d, a) := by simpa using hcell_raw
    rw [hpair.2.2.2.2.1] at hpred_eq
    have h2 : (if billiardDir n (t + 1) = 1 then c else c + 1) = c :=
      congrArg (fun q ↦ (q.2 : ℕ)) hpred_eq
    have hdn : billiardDir n (t + 1) = 1 := by
      by_contra hne
      simp only [hne, ↓reduceIte] at h2
      omega
    simp [crossingStep, hdn]
  · have hcur_eq : stepCell hm hn t = crossCell (d, a) := hcell_raw
    rw [hpair.2.2.2.2.2] at hcur_eq
    have h2 : (if billiardDir n t = 1 then c + 1 else c) = c :=
      congrArg (fun q ↦ (q.2 : ℕ)) hcur_eq
    have hdn : billiardDir n t ≠ 1 := by
      intro heq
      simp only [heq, ↓reduceIte] at h2
      omega
    simp [crossingStep, hdn]

private lemma card_Icc_filter_dvd {L N : ℕ} (hL : 0 < L) :
    ((Finset.Icc 1 N).filter (L ∣ ·)).card = N / L := by
  have himg : (Finset.Icc 1 N).filter (L ∣ ·) = (Finset.Icc 1 (N / L)).image (L * ·) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hs1, hsN⟩, q, rfl⟩
      refine ⟨q, ⟨by nlinarith, ?_⟩, rfl⟩
      calc
        q = L * q / L := (Nat.mul_div_right q hL).symm
        _ ≤ N / L := Nat.div_le_div_right hsN
    · rintro ⟨q, ⟨hq1, hqN⟩, rfl⟩
      refine ⟨⟨by nlinarith, ?_⟩, dvd_mul_right L q⟩
      calc
        L * q ≤ L * (N / L) := Nat.mul_le_mul_left L hqN
        _ ≤ N := Nat.mul_div_le N L
  rw [himg, Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_left hL h)]
  simp

private lemma card_Icc_eq_crossing_add_bounces {m n t₀ : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hcop : Nat.Coprime m n) (ht₀_lt : t₀ < m * n) :
    t₀ = ((Finset.Icc 1 t₀).filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s)).card +
      (t₀ / m + t₀ / n) := by
  set I := Finset.Icc 1 t₀
  set A := I.filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s)
  set Bm := I.filter (m ∣ ·)
  set Bn := I.filter (n ∣ ·)
  have hdisj_mn : Disjoint Bm Bn := by
    refine Finset.disjoint_filter.mpr fun s hs hms hns ↦ ?_
    have hmn : m * n ∣ s := hcop.lcm_eq_mul ▸ Nat.lcm_dvd hms hns
    rw [Finset.mem_Icc] at hs
    have hle := Nat.le_of_dvd hs.1 hmn
    omega
  have hdisj_A : Disjoint A (Bm ∪ Bn) := by
    rw [Finset.disjoint_union_right]
    exact ⟨Finset.disjoint_filter.mpr fun _ _ ha hm' ↦ ha.1 hm',
      Finset.disjoint_filter.mpr fun _ _ ha hn' ↦ ha.2 hn'⟩
  have hunion : A ∪ (Bm ∪ Bn) = I := by
    ext s
    simp only [A, Bm, Bn, Finset.mem_union, Finset.mem_filter]
    tauto
  have hI : I.card = t₀ := by simp [I]
  nth_rw 1 [← hI]
  rw [← hunion, Finset.card_union_of_disjoint hdisj_A,
    Finset.card_union_of_disjoint hdisj_mn, card_Icc_filter_dvd hm, card_Icc_filter_dvd hn]

private lemma neg_one_pow_eq_of_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  have hpow : ∀ d : ℕ, (-1 : ℤ) ^ d = (-1 : ℤ) ^ (d % 2) := fun d ↦ by
    rcases Nat.even_or_odd' d with ⟨j, rfl | rfl⟩
    · simp [pow_mul]
    · simp [pow_add, pow_mul]
  rw [hpow a, h, ← hpow b]

/-- For coprime dimensions `m` and `n` (`1 < m`, `0 < n`), if the arithmetic billiard trajectory
hits the bottom-side point `(2 * k, 0)` (`1 ≤ k`, `2 * k < n`) at time `t₀ ∈ (0, m * n)`, then the
checker-count sign `(-1) ^ checkerCount` of the prefix-path checker configuration for `[0, t₀]`
equals `bottomBounceSign m n (2 * k)`. -/
theorem neg_one_pow_checkerCount_pathPredColoring_lt {m n k t₀ : ℕ}
    (hm : 1 < m) (hn : 0 < n) (hcop : Nat.Coprime m n) (hk : 1 ≤ k) (hkn : 2 * k < n)
    (ht₀ : t₀ ∈ Finset.Ioo 0 (m * n)) (hpos : billiardPos m n t₀ = (2 * k, 0)) :
    (-1 : ℤ) ^
        checkerCount
          (checkerOfColoring (pathPredColoring (by omega : 0 < m) hn (fun t ↦ t < t₀))) =
      bottomBounceSign m n (2 * k) := by
  have hm0 : 0 < m := by omega
  rw [Finset.mem_Ioo] at ht₀
  obtain ⟨ht₀0, ht₀_lt⟩ := ht₀
  have h2m : 2 * m ∣ t₀ := two_mul_dvd_of_billiardPos_eq_bottom hm0 hpos
  set col := pathPredColoring hm0 hn (fun t ↦ t < t₀)
  have hsum_zmod :
      ((checkerCount (checkerOfColoring col) : ℕ) : ZMod 2) =
        (((Finset.Icc 1 t₀).filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s)).card : ZMod 2) := by
    rw [natCast_checkerCount_checkerOfColoring]
    have hbij :
        ∑ s ∈ interiorCrossingTimes m n, (if s ≤ t₀ then (1 : ZMod 2) else 0) =
          ∑ p ∈ (Finset.univ : Finset (DarkSquare m n × Bool)), col (crossCell p) := by
      refine Finset.sum_bij (fun s hs ↦ crossingDarkBool hm0 hn s hs) ?_ ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_univ _
      · intro s₁ hs₁ s₂ hs₂ heq
        exact crossingDarkBool_inj hm0 hn hcop hs₁ hs₂ heq
      · intro p _
        obtain ⟨s, hs, rfl⟩ := crossingDarkBool_surj hm0 hn hcop p
        exact ⟨s, hs, rfl⟩
      · intro s hs
        dsimp only [col]
        rw [pathPredColoring_eq_ite_stepTime hm0 hn hcop (fun t ↦ t < t₀),
          stepTime_crossCell_crossingDarkBool hm0 hn hcop hs]
        have hb := interiorCrossingTimes_bounds hm0 hn hs
        have hne : s ≠ t₀ := by
          rintro rfl
          exact hb.2.2.1 (dvd_trans ⟨2, by ring⟩ h2m)
        refine if_congr ?_ rfl rfl
        simp only [crossingStep]
        split_ifs <;> omega
    rw [← hbij]
    have hfilter_eq :
        (interiorCrossingTimes m n).filter (· ≤ t₀) =
          (Finset.Icc 1 t₀).filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s) := by
      ext s
      simp only [interiorCrossingTimes, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Icc]
      omega
    rw [← hfilter_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs <;> simp
  have hmod_cross :
      checkerCount (checkerOfColoring col) % 2 =
        ((Finset.Icc 1 t₀).filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s)).card % 2 := by
    have hv := congrArg ZMod.val hsum_zmod
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  have hpart := card_Icc_eq_crossing_add_bounces hm0 hn hcop ht₀_lt
  rcases h2m with ⟨q, hq⟩
  have ht₀_even : t₀ = 2 * (m * q) := by rw [hq]; ring
  have hdiv_m : t₀ / m = 2 * q := by
    rw [hq, show 2 * m * q = m * (2 * q) by ring, Nat.mul_div_right _ hm0]
  have hmod_div :
      ((Finset.Icc 1 t₀).filter (fun s ↦ ¬ m ∣ s ∧ ¬ n ∣ s)).card % 2 = (t₀ / n) % 2 := by
    omega
  have hpow_eq : (-1 : ℤ) ^ checkerCount (checkerOfColoring col) = (-1 : ℤ) ^ (t₀ / n) :=
    neg_one_pow_eq_of_mod_two_eq (hmod_cross.trans hmod_div)
  have hdir_eq : (-1 : ℤ) ^ (t₀ / n) = billiardDir n t₀ := by
    rw [billiardDir_def]
    rcases Nat.even_or_odd' (t₀ / n) with ⟨j, hj | hj⟩ <;> rw [hj]
    · simp [pow_mul]
    · simp [pow_add, pow_mul]
  have hbounce : bottomBounceSign m n (2 * k) = billiardDir n t₀ :=
    bottomBounceSign_eq_billiardDir_of_pos hm0 hn (by omega) hkn ht₀0
      (by rwa [hcop.lcm_eq_mul]) hpos
  rw [hpow_eq, hdir_eq, hbounce]

/-! ### 2. Boundary Puzzles and the Odd-Grid Checker Solution -/

/-- Pebble puzzle placing pebbles on every light square of the leftmost column (`col = 0`). -/
def leftColPuzzle (m n : ℕ) : PebblePuzzle m n :=
  fun u ↦ if (u.1.2 : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `leftColPuzzle`. -/
lemma leftColPuzzle_def (m n : ℕ) :
    leftColPuzzle m n = fun u ↦ if (u.1.2 : ℕ) = 0 then 1 else 0 := by rfl

/-- Evaluation of `leftColPuzzle` at a light square. -/
@[simp, grind =]
lemma leftColPuzzle_apply (m n : ℕ) (u : LightSquare m n) :
    leftColPuzzle m n u = if (u.1.2 : ℕ) = 0 then 1 else 0 := by rfl

/-- The leftmost-column puzzle on an `(m - 1) × (n - 1)` checkerboard equals the transposed
bottom-row puzzle from an `(n - 1) × (m - 1)` checkerboard. -/
lemma leftColPuzzle_eq_bottomRowPuzzle_transpose (m n : ℕ) :
    leftColPuzzle m n = bottomRowPuzzle n m ∘ transposeLightSquare m n := by
  ext u
  simp only [leftColPuzzle_apply, Function.comp_apply, bottomRowPuzzle_apply,
    transposeLightSquare_apply, Prod.fst_swap]
  rfl

/-- Pebble puzzle placing pebbles on every light square of the bottom row (`row = 0`) and every
light square of the leftmost column (`col = 0`). -/
def bottomAndLeftPuzzle (m n : ℕ) : PebblePuzzle m n :=
  fun u ↦ if (u.1.1 : ℕ) = 0 ∨ (u.1.2 : ℕ) = 0 then 1 else 0

/-- Definitional unfolding of `bottomAndLeftPuzzle`. -/
lemma bottomAndLeftPuzzle_def (m n : ℕ) :
    bottomAndLeftPuzzle m n = fun u ↦ if (u.1.1 : ℕ) = 0 ∨ (u.1.2 : ℕ) = 0 then 1 else 0 := by rfl

/-- Evaluation of `bottomAndLeftPuzzle` at a light square. -/
@[simp, grind =]
lemma bottomAndLeftPuzzle_apply (m n : ℕ) (u : LightSquare m n) :
    bottomAndLeftPuzzle m n u = if (u.1.1 : ℕ) = 0 ∨ (u.1.2 : ℕ) = 0 then 1 else 0 := by rfl

/-- Since `(0, 0)` has even parity and cannot be a light square, the bottom-row and
leftmost-column light squares are disjoint, so `bottomAndLeftPuzzle m n` equals the modulo-`2` sum
`bottomRowPuzzle m n + leftColPuzzle m n`. -/
theorem bottomAndLeftPuzzle_eq_add (m n : ℕ) :
    bottomAndLeftPuzzle m n = bottomRowPuzzle m n + leftColPuzzle m n := by
  ext u
  simp only [bottomAndLeftPuzzle_apply, Pi.add_apply, bottomRowPuzzle_apply, leftColPuzzle_apply]
  have hpar := u.add_mod_two
  by_cases hr : (u.1.1 : ℕ) = 0 <;> by_cases hc : (u.1.2 : ℕ) = 0
  · omega
  · simp [hr, hc]
  · simp [hr, hc]
  · simp [hr, hc]

/-- Regular grid checker configuration placing a checker on every dark square `(r, c)` whose
`0`-indexed row `r` and column `c` are both odd. -/
def oddGridChecker (m n : ℕ) : CheckerConfig m n :=
  fun d ↦ if (d.1.1 : ℕ) % 2 = 1 ∧ (d.1.2 : ℕ) % 2 = 1 then 1 else 0

/-- Definitional unfolding of `oddGridChecker`. -/
lemma oddGridChecker_def (m n : ℕ) :
    oddGridChecker m n =
      fun d ↦ if (d.1.1 : ℕ) % 2 = 1 ∧ (d.1.2 : ℕ) % 2 = 1 then 1 else 0 := by rfl

/-- Evaluation of `oddGridChecker` at a dark square. -/
@[simp, grind =]
lemma oddGridChecker_apply (m n : ℕ) (d : DarkSquare m n) :
    oddGridChecker m n d =
      if (d.1.1 : ℕ) % 2 = 1 ∧ (d.1.2 : ℕ) % 2 = 1 then 1 else 0 := by rfl

private lemma oddGridChecker_comp_transpose (m n : ℕ) :
    oddGridChecker m n ∘ transposeDarkSquare n m = oddGridChecker n m := by
  ext d
  simp [and_comm]

private lemma pebbleMap_oddGridChecker_of_even_row {m n : ℕ} (hm : Odd m) {u : LightSquare m n}
    (hr_even : (u.1.1 : ℕ) % 2 = 0) :
    pebbleMap m n (oddGridChecker m n) u = if (u.1.1 : ℕ) = 0 then 1 else 0 := by
  rcases hm with ⟨km, rfl⟩
  have hpar := u.add_mod_two
  have hc_odd : (u.1.2 : ℕ) % 2 = 1 := by omega
  have hr_lt : (u.1.1 : ℕ) < 2 * km := by
    have := u.1.1.isLt
    omega
  have hr_up : (u.1.1 : ℕ) + 1 < 2 * km + 1 - 1 := by omega
  let d_up : DarkSquare (2 * km + 1) n :=
    ⟨(⟨(u.1.1 : ℕ) + 1, hr_up⟩, u.1.2), by
      rw [Combinatorics.Grid.rectGridParity_def]
      ext
      change ((u.1.1 : ℕ) + 1 + (u.1.2 : ℕ)) % 2 = 0
      omega⟩
  have hadj_up : (Combinatorics.Grid.rectGridGraph (2 * km + 1 - 1) (n - 1)).Adj u.1 d_up.1 := by
    rw [Combinatorics.Grid.rectGridGraph_adj_iff]
    exact Or.inr ⟨rfl, Or.inl rfl⟩
  have hval_up : oddGridChecker (2 * km + 1) n d_up = 1 := by
    rw [oddGridChecker_apply]
    have h1 : ((u.1.1 : ℕ) + 1) % 2 = 1 := by omega
    simp [d_up, h1, hc_odd]
  rw [pebbleMap_apply]
  by_cases hr0 : (u.1.1 : ℕ) = 0
  · simp only [hr0, ↓reduceIte]
    rw [Finset.sum_eq_single d_up]
    · simp only [hadj_up, hval_up, ↓reduceIte]
    · intro d _ hne
      split_ifs with hadj
      · rw [oddGridChecker_apply, ite_eq_right_iff]
        rintro ⟨hd_r, _⟩
        exfalso
        rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
        rcases hadj with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩
        · have h1' : (u.1.1 : ℕ) = (d.1.1 : ℕ) := congrArg Fin.val h1
          omega
        · apply hne
          ext
          · simp only [d_up]
            omega
          · exact congrArg Fin.val h2.symm
        · omega
      · rfl
    · intro hmem
      exact absurd (Finset.mem_univ d_up) hmem
  · simp only [hr0, ↓reduceIte]
    let d_dn : DarkSquare (2 * km + 1) n :=
      ⟨(⟨(u.1.1 : ℕ) - 1, by omega⟩, u.1.2), by
        rw [Combinatorics.Grid.rectGridParity_def]
        ext
        change ((u.1.1 : ℕ) - 1 + (u.1.2 : ℕ)) % 2 = 0
        omega⟩
    have hadj_dn :
        (Combinatorics.Grid.rectGridGraph (2 * km + 1 - 1) (n - 1)).Adj u.1 d_dn.1 := by
      rw [Combinatorics.Grid.rectGridGraph_adj_iff]
      refine Or.inr ⟨rfl, Or.inr ?_⟩
      simp only [d_dn]
      omega
    have hval_dn : oddGridChecker (2 * km + 1) n d_dn = 1 := by
      rw [oddGridChecker_apply]
      have h1 : ((u.1.1 : ℕ) - 1) % 2 = 1 := by omega
      simp [d_dn, h1, hc_odd]
    have hne_ud : d_dn ≠ d_up := by
      intro heq
      have hv : ((u.1.1 : ℕ) - 1) = (u.1.1 : ℕ) + 1 := congrArg (fun d ↦ (d.1.1 : ℕ)) heq
      omega
    have hsub : ({d_dn, d_up} : Finset (DarkSquare (2 * km + 1) n)) ⊆ Finset.univ :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_pair hne_ud]
      simp only [hadj_dn, hval_dn, hadj_up, hval_up, ↓reduceIte]
      decide
    · intro d _ hnotmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hnotmem
      push Not at hnotmem
      split_ifs with hadj
      · rw [oddGridChecker_apply, ite_eq_right_iff]
        rintro ⟨hd_r, _⟩
        exfalso
        rw [Combinatorics.Grid.rectGridGraph_adj_iff] at hadj
        rcases hadj with ⟨h1, _⟩ | ⟨h2, h1 | h1⟩
        · have h1' : (u.1.1 : ℕ) = (d.1.1 : ℕ) := congrArg Fin.val h1
          omega
        · apply hnotmem.2
          ext
          · simp only [d_up]
            omega
          · exact congrArg Fin.val h2.symm
        · apply hnotmem.1
          ext
          · simp only [d_dn]
            omega
          · exact congrArg Fin.val h2.symm
      · rfl

/-- When `m` and `n` are both odd, `oddGridChecker m n` solves `bottomAndLeftPuzzle m n`. -/
theorem isPuzzleSolution_oddGridChecker {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    IsPuzzleSolution m n (bottomAndLeftPuzzle m n) (oddGridChecker m n) := by
  rw [isPuzzleSolution_iff]
  ext u
  have hpar := u.add_mod_two
  by_cases hr_even : (u.1.1 : ℕ) % 2 = 0
  · have hc_ne : (u.1.2 : ℕ) ≠ 0 := by omega
    rw [pebbleMap_oddGridChecker_of_even_row hm hr_even, bottomAndLeftPuzzle_apply]
    simp [hc_ne]
  · have hr_ne : (u.1.1 : ℕ) ≠ 0 := by omega
    have hc_even : ((transposeLightSquare m n u).1.1 : ℕ) % 2 = 0 := by
      simp only [transposeLightSquare_apply, Prod.fst_swap]
      omega
    rw [← pebbleMap_transpose (oddGridChecker m n) u, oddGridChecker_comp_transpose,
      pebbleMap_oddGridChecker_of_even_row hn hc_even, bottomAndLeftPuzzle_apply]
    simp only [transposeLightSquare_apply, Prod.fst_swap, hr_ne, false_or]
    rfl

/-- When `m` and `n` are both odd, `oddGridChecker m n` places `(m - 1) * (n - 1) / 4` checkers. -/
theorem checkerCount_oddGridChecker {m n : ℕ} (hm : Odd m) (hn : Odd n) :
    checkerCount (oddGridChecker m n) = (m - 1) * (n - 1) / 4 := by
  rcases hm with ⟨km, rfl⟩
  rcases hn with ⟨kn, rfl⟩
  let f : Fin km × Fin kn → DarkSquare (2 * km + 1) (2 * kn + 1) := fun p ↦
    ⟨(⟨2 * p.1.1 + 1, by omega⟩, ⟨2 * p.2.1 + 1, by omega⟩), by
      rw [Combinatorics.Grid.rectGridParity_def]
      ext
      change (2 * p.1.1 + 1 + (2 * p.2.1 + 1)) % 2 = 0
      omega⟩
  have hinj : Function.Injective f := by
    intro p₁ p₂ heq
    have h1 : 2 * p₁.1.1 + 1 = 2 * p₂.1.1 + 1 := congrArg (fun d ↦ (d.1.1 : ℕ)) heq
    have h2 : 2 * p₁.2.1 + 1 = 2 * p₂.2.1 + 1 := congrArg (fun d ↦ (d.1.2 : ℕ)) heq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have himg :
      (Finset.univ.filter fun d ↦ oddGridChecker (2 * km + 1) (2 * kn + 1) d ≠ 0) =
        (Finset.univ : Finset (Fin km × Fin kn)).image f := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, oddGridChecker_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not, Finset.mem_image]
    constructor
    · rintro ⟨hdr, hdc⟩
      have hlt_r := d.1.1.isLt
      have hlt_c := d.1.2.isLt
      refine ⟨(⟨(d.1.1 : ℕ) / 2, by omega⟩, ⟨(d.1.2 : ℕ) / 2, by omega⟩), ?_⟩
      ext <;> simp only [f] <;> omega
    · rintro ⟨p, rfl⟩
      simp only [f]
      omega
  rw [checkerCount_def, himg, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hmul : (2 * km + 1 - 1) * (2 * kn + 1 - 1) = 4 * (km * kn) := by
    simp
    ring
  rw [hmul, Nat.mul_div_right _ (by decide)]

/-! ### 3. Concrete Witnesses -/

/-- Concrete checker count on the `6 × 10` checkerboard (`m = 7, n = 11`):
`oddGridChecker 7 11` places `15` checkers. -/
theorem checkerCount_oddGridChecker_seven_eleven :
    checkerCount (oddGridChecker 7 11) = 15 := by
  simpa using checkerCount_oddGridChecker (m := 7) (n := 11) ⟨3, rfl⟩ ⟨5, rfl⟩

/-- Concrete puzzle solution on the `6 × 10` checkerboard (`m = 7, n = 11`):
`oddGridChecker 7 11` solves `bottomAndLeftPuzzle 7 11`. -/
theorem isPuzzleSolution_oddGridChecker_seven_eleven :
    IsPuzzleSolution 7 11 (bottomAndLeftPuzzle 7 11) (oddGridChecker 7 11) :=
  isPuzzleSolution_oddGridChecker ⟨3, rfl⟩ ⟨5, rfl⟩

/-- Concrete crossing-count parity witness for `m = 7, n = 11` at the base bounce `(8, 0)`
(`k = 4`, `t₀ = 14`), where `bottomBounceSign 7 11 8 = -1`. -/
theorem neg_one_pow_checkerCount_seven_eleven_four :
    (-1 : ℤ) ^
        checkerCount
          (checkerOfColoring
            (pathPredColoring (by decide : 0 < 7) (by decide : 0 < 11) (fun t ↦ t < 14))) =
      -1 := by
  have hpos : billiardPos 7 11 14 = (2 * 4, 0) := by decide
  rw [neg_one_pow_checkerCount_pathPredColoring_lt (m := 7) (n := 11) (k := 4) (t₀ := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpos]
  rw [bottomBounceSign_eq_billiardDir_of_pos (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) hpos]
  decide

end Papers.arxiv_2401_17135
