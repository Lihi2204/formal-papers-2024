module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2412_07873.LuckySpotPrefix

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Higher Lucky Spots (`j = 3, 4, 5`) and Table 2 Asymptotics

Formalization of the unnumbered displayed case-analysis column-sum formulas and Table 2 asymptotic
probabilities for lucky spots `j = 3, 4, 5` (in 0-indexed coordinates, spots `2, 3, 4`) from
Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats, *Lucky cars
and lucky spots in parking functions* (`lucky.tex`, `arXiv:2412.07873v1`, Section 3).

## Main declarations

- `Papers.arxiv_2412_07873.luckySpotCount_two_rat`,
  `Papers.arxiv_2412_07873.three_mul_luckySpotCount_two`: exact column sum for `j = 3` (`3 ≤ n`).
- `Papers.arxiv_2412_07873.luckySpotCount_three_rat`,
  `Papers.arxiv_2412_07873.eight_mul_luckySpotCount_three`: exact column sum for `j = 4` (`4 ≤ n`).
- `Papers.arxiv_2412_07873.luckySpotCount_four_rat`,
  `Papers.arxiv_2412_07873.thirty_mul_luckySpotCount_four`: exact column sum for `j = 5` (`5 ≤ n`).
- `Papers.arxiv_2412_07873.tendsto_luckySpotProb_two`,
  `Papers.arxiv_2412_07873.tendsto_luckySpotProb_three`,
  `Papers.arxiv_2412_07873.tendsto_luckySpotProb_four`: Table 2 asymptotic probabilities for
  `j = 3, 4, 5`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 3, lines 304–329):
- Unnumbered column sums for `j = 3, 4, 5` (lines 306–311): `luckySpotCount_two_rat`,
  `three_mul_luckySpotCount_two`, `luckySpotCount_three_rat`, `eight_mul_luckySpotCount_three`,
  `luckySpotCount_four_rat`, `thirty_mul_luckySpotCount_four`.
- Table 2 asymptotics for `j = 3, 4, 5` (lines 313–329): `tendsto_luckySpotProb_two`,
  `tendsto_luckySpotProb_three`, `tendsto_luckySpotProb_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics Filter Topology

/-! ### Exact evaluation of `luckyPrefixCount` for `m ≤ 4` via bitmask DP -/

section LuckyPrefixDP

private def dpBit (mask k : ℕ) : Bool := (mask / 2 ^ k) % 2 == 1

private def firstFreeFromFuel (mask : ℕ) : ℕ → ℕ → Option ℕ
  | _, 0 => none
  | j, t + 1 => if dpBit mask j then firstFreeFromFuel mask (j + 1) t else some j

private theorem firstFreeFromFuel_eq_some_iff (mask c t d : ℕ) :
    firstFreeFromFuel mask c t = some d ↔
      c ≤ d ∧ d < c + t ∧ dpBit mask d = false ∧
        ∀ j, c ≤ j → j < d → dpBit mask j = true := by
  induction t generalizing c with
  | zero => simp [firstFreeFromFuel]; omega
  | succ t ih =>
    simp only [firstFreeFromFuel]
    by_cases hbit : dpBit mask c = true
    · simp only [hbit, ↓reduceIte, ih (c + 1)]
      constructor
      · rintro ⟨hc1, hdt, hd, hprev⟩
        refine ⟨by omega, by omega, hd, fun j hcj hjd ↦ ?_⟩
        rcases eq_or_lt_of_le hcj with rfl | hlt
        · exact hbit
        · exact hprev j (by omega) hjd
      · rintro ⟨hcd, hdt, hd, hprev⟩
        have hne : c ≠ d := fun h ↦ by subst h; simp [hbit] at hd
        exact ⟨by omega, by omega, hd, fun j hcj hjd ↦ hprev j (by omega) hjd⟩
    · have hfalse : dpBit mask c = false := Bool.eq_false_iff.mpr hbit
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨le_rfl, by omega, hfalse, fun j hcj hjc ↦ by omega⟩
      · rintro ⟨hcd, _, _, hprev⟩
        by_contra hne
        exact hbit (hprev c le_rfl (lt_of_le_of_ne hcd hne))

private theorem firstFreeFromFuel_eq_none_iff (mask c t : ℕ) :
    firstFreeFromFuel mask c t = none ↔
      ∀ j, c ≤ j → j < c + t → dpBit mask j = true := by
  induction t generalizing c with
  | zero => simp [firstFreeFromFuel]; omega
  | succ t ih =>
    simp only [firstFreeFromFuel]
    by_cases hbit : dpBit mask c = true
    · simp only [hbit, ↓reduceIte, ih (c + 1)]
      constructor
      · intro h j hcj hjt
        rcases eq_or_lt_of_le hcj with rfl | hlt
        · exact hbit
        · exact h j (by omega) (by omega)
      · intro h j hcj hjt; exact h j (by omega) (by omega)
    · have hfalse : dpBit mask c = false := Bool.eq_false_iff.mpr hbit
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff, not_forall]
      exact ⟨c, le_rfl, by omega, hbit⟩

private def occTerm {m : ℕ} (S : Finset (Fin (m + 1))) (k : ℕ) : ℕ :=
  if hk : k < m + 1 then if (⟨k, hk⟩ : Fin (m + 1)) ∈ S then 2 ^ k else 0 else 0

private def encodeOcc {m : ℕ} (S : Finset (Fin (m + 1))) : ℕ :=
  ∑ j : Fin (m + 1), if j ∈ S then 2 ^ j.1 else 0

private theorem sum_two_pow_range (r : ℕ) :
    ∑ k ∈ Finset.range r, 2 ^ k + 1 = 2 ^ r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, pow_succ']; omega

private theorem encodeOcc_eq_sum_range {m : ℕ} (S : Finset (Fin (m + 1))) :
    encodeOcc S = ∑ k ∈ Finset.range (m + 1), occTerm S k := by
  have hcongr : (∑ j : Fin (m + 1), if j ∈ S then 2 ^ j.1 else 0) =
      ∑ j : Fin (m + 1), occTerm S j.1 :=
    Finset.sum_congr rfl fun j _ ↦ by simp [occTerm, j.isLt]
  rw [encodeOcc, hcongr, Fin.sum_univ_eq_sum_range (occTerm S)]

private theorem encodeOcc_lt {m : ℕ} (S : Finset (Fin (m + 1))) :
    encodeOcc S < 2 ^ (m + 1) := by
  rw [encodeOcc_eq_sum_range]
  have hle : ∑ k ∈ Finset.range (m + 1), occTerm S k ≤ ∑ k ∈ Finset.range (m + 1), 2 ^ k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    simp only [occTerm, Finset.mem_range.mp hk, ↓reduceDIte]
    split_ifs <;> simp
  have hsum := sum_two_pow_range (m + 1)
  omega

private theorem dpBit_encodeOcc {m k : ℕ} (hk : k < m + 1) (S : Finset (Fin (m + 1))) :
    dpBit (encodeOcc S) k = true ↔ ⟨k, hk⟩ ∈ S := by
  rw [encodeOcc_eq_sum_range]
  have hsplit : ∑ j ∈ Finset.range (m + 1), occTerm S j =
      ∑ j ∈ Finset.range k, occTerm S j + occTerm S k +
        ∑ j ∈ Finset.Ico (k + 1) (m + 1), occTerm S j := by
    have h1 := Finset.sum_range_add_sum_Ico (occTerm S) (by omega : k ≤ m + 1)
    have h2 : ∑ j ∈ Finset.Ico k (m + 1), occTerm S j =
        occTerm S k + ∑ j ∈ Finset.Ico (k + 1) (m + 1), occTerm S j :=
      Finset.sum_eq_sum_Ico_succ_bot (by omega : k < m + 1) _
    omega
  have hA_lt : ∑ j ∈ Finset.range k, occTerm S j < 2 ^ k := by
    have hle : ∑ j ∈ Finset.range k, occTerm S j ≤ ∑ j ∈ Finset.range k, 2 ^ j := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      simp only [occTerm, (by omega : j < m + 1), ↓reduceDIte]
      split_ifs <;> simp
    have hsum := sum_two_pow_range k
    omega
  have hC_dvd : ∃ Q : ℕ, ∑ j ∈ Finset.Ico (k + 1) (m + 1), occTerm S j = 2 ^ k * (2 * Q) := by
    refine ⟨∑ j ∈ Finset.Ico (k + 1) (m + 1),
        if hj : j < m + 1 then if (⟨j, hj⟩ : Fin (m + 1)) ∈ S then 2 ^ (j - (k + 1)) else 0
        else 0, ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj2 : j < m + 1 := (Finset.mem_Ico.mp hj).2
    simp only [occTerm, hj2, ↓reduceDIte]
    split_ifs
    · have hpow : 2 ^ k * (2 * 2 ^ (j - (k + 1))) = 2 ^ j := by
        rw [← mul_assoc, ← pow_succ, ← pow_add, Nat.add_sub_cancel' hj1]
      exact hpow.symm
    · simp
  obtain ⟨Q, hQ⟩ := hC_dvd
  have hB : occTerm S k = if (⟨k, hk⟩ : Fin (m + 1)) ∈ S then 2 ^ k else 0 := by
    simp [occTerm, hk]
  have hpos : 0 < 2 ^ k := by positivity
  rw [hsplit, hQ, hB]
  by_cases hmem : (⟨k, hk⟩ : Fin (m + 1)) ∈ S
  · simp only [hmem, ↓reduceIte, iff_true, dpBit, beq_iff_eq]
    have hrew : ∑ j ∈ Finset.range k, occTerm S j + 2 ^ k + 2 ^ k * (2 * Q) =
        ∑ j ∈ Finset.range k, occTerm S j + 2 ^ k * (2 * Q + 1) := by ring
    rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hA_lt, zero_add]
    omega
  · simp only [hmem, ↓reduceIte, add_zero, iff_false, dpBit, beq_iff_eq]
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hA_lt, zero_add]
    omega

private theorem encodeOcc_insert {m : ℕ} {S : Finset (Fin (m + 1))} {d : Fin (m + 1)}
    (hd : d ∉ S) : encodeOcc (insert d S) = encodeOcc S + 2 ^ d.1 := by
  rw [encodeOcc, encodeOcc, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ d)]
  have hsum : ∑ j ∈ Finset.univ.erase d, (if j ∈ insert d S then 2 ^ j.1 else 0) =
      ∑ j ∈ Finset.univ.erase d, (if j ∈ S then 2 ^ j.1 else 0) :=
    Finset.sum_congr rfl fun j hj ↦ by
      simp [Finset.mem_insert, (Finset.mem_erase.mp hj).1]
  simp only [Finset.mem_insert_self, ↓reduceIte, hd, hsum]
  omega

private def dpStepState (m s c : ℕ) : ℕ :=
  let mask := s / 2
  let lucky := s % 2 == 1
  match firstFreeFromFuel mask c (m + 1 - c) with
  | none => s
  | some d =>
    let mask' := if dpBit mask d then mask else mask + 2 ^ d
    let lucky' := lucky || (c == m && d == m)
    mask' * 2 + (if lucky' then 1 else 0)

private theorem dpStepState_lt {m s c : ℕ} (hs : s < 2 ^ (m + 2)) (hc : c < m + 1) :
    dpStepState m s c < 2 ^ (m + 2) := by
  dsimp only [dpStepState]
  cases hff : firstFreeFromFuel (s / 2) c (m + 1 - c) with
  | none => exact hs
  | some d =>
    obtain ⟨_, hdt, hbit, _⟩ := (firstFreeFromFuel_eq_some_iff _ _ _ _).mp hff
    have hdm : d ≤ m := by omega
    have hmask_lt : s / 2 < 2 ^ (m + 1) := by
      have : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [pow_succ]
      omega
    have hmod_zero : (s / 2 / 2 ^ d) % 2 = 0 := by
      simp only [dpBit, beq_eq_false_iff_ne, ne_eq] at hbit
      omega
    have hquot_le : s / 2 / 2 ^ (d + 1) ≤ 2 ^ (m - d) - 1 := by
      have hlt : s / 2 / 2 ^ (d + 1) < 2 ^ (m - d) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
          show m - d + (d + 1) = m + 1 by omega]
        exact hmask_lt
      omega
    have hdiv_eq : s / 2 = s / 2 % 2 ^ d + 2 ^ (d + 1) * (s / 2 / 2 ^ (d + 1)) := by
      have h1 := Nat.div_add_mod (s / 2) (2 ^ d)
      have h2 := Nat.div_add_mod (s / 2 / 2 ^ d) 2
      have hdiv2 : s / 2 / 2 ^ d / 2 = s / 2 / 2 ^ (d + 1) := by
        rw [Nat.div_div_eq_div_mul, pow_succ]
      rw [hmod_zero, add_zero, hdiv2] at h2
      calc s / 2 = 2 ^ d * (s / 2 / 2 ^ d) + s / 2 % 2 ^ d := h1.symm
        _ = 2 ^ d * (2 * (s / 2 / 2 ^ (d + 1))) + s / 2 % 2 ^ d := by rw [h2]
        _ = s / 2 % 2 ^ d + 2 ^ (d + 1) * (s / 2 / 2 ^ (d + 1)) := by
            rw [← mul_assoc, ← pow_succ]; omega
    have hrem_lt : s / 2 % 2 ^ d < 2 ^ d := Nat.mod_lt _ (by positivity)
    have hadd_lt : s / 2 + 2 ^ d < 2 ^ (m + 1) := by
      have hmul_le : 2 ^ (d + 1) * (s / 2 / 2 ^ (d + 1)) ≤ 2 ^ (d + 1) * (2 ^ (m - d) - 1) :=
        Nat.mul_le_mul_left _ hquot_le
      have hpow_eq : 2 ^ (d + 1) * (2 ^ (m - d) - 1) + 2 ^ (d + 1) = 2 ^ (m + 1) := by
        have hpos : 1 ≤ 2 ^ (m - d) := Nat.one_le_pow _ _ (by omega)
        calc 2 ^ (d + 1) * (2 ^ (m - d) - 1) + 2 ^ (d + 1)
            = 2 ^ (d + 1) * ((2 ^ (m - d) - 1) + 1) := by ring
          _ = 2 ^ (d + 1) * 2 ^ (m - d) := by rw [Nat.sub_add_cancel hpos]
          _ = 2 ^ (m + 1) := by rw [← pow_add, show d + 1 + (m - d) = m + 1 by omega]
      have h2d : 2 ^ d + 2 ^ d = 2 ^ (d + 1) := by rw [pow_succ']; omega
      omega
    have hbit' : dpBit (s / 2) d = false := hbit
    simp only [hbit', Bool.false_eq_true, ↓reduceIte]
    have hpow2 : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [pow_succ]
    split_ifs <;> omega

private def prefixLucky (m r : ℕ) (w : Fin r → Fin (m + 1)) : Bool :=
  decide (∃ i : Fin r, (w i).1 = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ parkPrefixOccupied w i.1)

private def runEnc (m r : ℕ) (w : Fin r → Fin (m + 1)) : ℕ :=
  encodeOcc (parkPrefixOccupied w r) * 2 + if prefixLucky m r w then 1 else 0

private theorem runEnc_lt (m r : ℕ) (w : Fin r → Fin (m + 1)) :
    runEnc m r w < 2 ^ (m + 2) := by
  have hlt := encodeOcc_lt (parkPrefixOccupied w r)
  have hpow : 2 ^ (m + 2) = 2 ^ (m + 1) * 2 := by rw [pow_succ]
  dsimp [runEnc]
  split_ifs <;> omega

private theorem parkPrefixOccupied_prefix_eq {m r : ℕ} (w : Fin (r + 1) → Fin (m + 1)) :
    let w' : Fin r → Fin (m + 1) := fun i ↦ w ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    ∀ i ≤ r, parkPrefixOccupied w i = parkPrefixOccupied w' i := by
  intro w' i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [parkPrefixOccupied_succ, (by omega : i < r + 1), (by omega : i < r), ↓reduceDIte]
    have hprev := ih (by omega)
    have hpo : parkOutcome w ⟨i, by omega⟩ = parkOutcome w' ⟨i, by omega⟩ := by
      have hw_eq : w ⟨i, by omega⟩ = w' ⟨i, by omega⟩ := rfl
      cases h1 : parkOutcome w ⟨i, by omega⟩ with
      | some k =>
        have hspec := (parkOutcome_eq_some_iff w ⟨i, by omega⟩ k).mp h1
        symm
        rw [parkOutcome_eq_some_iff]
        refine ⟨hprev ▸ hspec.1, hw_eq ▸ hspec.2.1, fun j hle hlt ↦ ?_⟩
        exact hprev ▸ hspec.2.2 j (hw_eq ▸ hle) hlt
      | none =>
        symm; by_contra hne
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
        have hspec := (parkOutcome_eq_some_iff w' ⟨i, by omega⟩ k).mp hk
        have h1' : parkOutcome w ⟨i, by omega⟩ = some k :=
          (parkOutcome_eq_some_iff w ⟨i, by omega⟩ k).mpr
            ⟨hprev.symm ▸ hspec.1, hw_eq.symm ▸ hspec.2.1,
              fun j hle hlt ↦ hprev.symm ▸ hspec.2.2 j (hw_eq.symm ▸ hle) hlt⟩
        rw [h1] at h1'; cases h1'
    rw [hpo, hprev]

private theorem runEnc_succ {m r : ℕ} (w : Fin (r + 1) → Fin (m + 1)) :
    let w' : Fin r → Fin (m + 1) := fun i ↦ w ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩
    runEnc m (r + 1) w = dpStepState m (runEnc m r w') (w ⟨r, Nat.lt_succ_self r⟩).1 := by
  intro w'
  set idx : Fin (r + 1) := ⟨r, Nat.lt_succ_self r⟩
  set c : ℕ := (w idx).1
  have hocc_r : parkPrefixOccupied w r = parkPrefixOccupied w' r :=
    parkPrefixOccupied_prefix_eq w r le_rfl
  set S := parkPrefixOccupied w' r
  set mask := encodeOcc S
  have hdiv2 : runEnc m r w' / 2 = mask := by
    dsimp [runEnc, mask, S]
    split_ifs <;> omega
  have hmod2 : (runEnc m r w' % 2 == 1) = prefixLucky m r w' := by
    dsimp [runEnc]; cases prefixLucky m r w' <;> simp
  have hlucky_split :
      prefixLucky m (r + 1) w =
        (prefixLucky m r w' || decide (c = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ S)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [prefixLucky, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hwi, hnot⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
      · refine Or.inl ⟨⟨i.1, hlt⟩, hwi, ?_⟩
        rwa [← parkPrefixOccupied_prefix_eq w i.1 (le_of_lt hlt)]
      · have hi_eq : i = idx := Fin.ext heq
        have hc_eq : c = m := by dsimp [c]; rw [← hi_eq]; exact hwi
        have hnot' : ⟨m, Nat.lt_succ_self m⟩ ∉ parkPrefixOccupied w r := by
          simpa [heq] using hnot
        exact Or.inr ⟨hc_eq, hocc_r ▸ hnot'⟩
    · rintro (⟨i, hwi, hnot⟩ | ⟨hc_eq, hnot⟩)
      · refine ⟨⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, hwi, ?_⟩
        rwa [parkPrefixOccupied_prefix_eq w i.1 (le_of_lt i.isLt)]
      · exact ⟨idx, hc_eq, by rwa [hocc_r]⟩
  dsimp only [dpStepState]
  rw [hdiv2, hmod2]
  dsimp only [runEnc]
  simp only [parkPrefixOccupied_succ w r, Nat.lt_succ_self r, ↓reduceDIte]
  cases hff : firstFreeFromFuel mask c (m + 1 - c) with
  | none =>
    have hall := (firstFreeFromFuel_eq_none_iff mask c (m + 1 - c)).mp hff
    have hpo_none : parkOutcome w idx = none := by
      by_contra hne
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
      have hspec := (parkOutcome_eq_some_iff w idx d).mp hd
      have hcd : c ≤ d.1 := hspec.2.1
      have hbit := hall d.1 hcd (by omega)
      have hmem : d ∈ S := (dpBit_encodeOcc d.isLt S).mp hbit
      exact hspec.1 (hocc_r.symm ▸ hmem)
    have hpo_none' : parkOutcome w ⟨r, Nat.lt_succ_self r⟩ = none := hpo_none
    rw [hpo_none', hocc_r, hlucky_split]
    have hcm_false : ¬ (c = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ S) := by
      rintro ⟨hc_eq, hnot⟩
      have hbit := hall m (by omega) (by omega)
      exact hnot ((dpBit_encodeOcc (Nat.lt_succ_self m) S).mp hbit)
    simp only [decide_eq_false hcm_false, Bool.or_false]
    rfl
  | some d =>
    obtain ⟨hcd, hdt, hbit_d, hprev⟩ := (firstFreeFromFuel_eq_some_iff mask c (m + 1 - c) d).mp hff
    have hd_lt : d < m + 1 := by omega
    let dfin : Fin (m + 1) := ⟨d, hd_lt⟩
    have hdfin_not : dfin ∉ S := fun hmem ↦ by
      have hbit_true := (dpBit_encodeOcc hd_lt S).mpr hmem
      dsimp only [mask] at hbit_d
      rw [hbit_true] at hbit_d
      exact Bool.noConfusion hbit_d
    have hpo_some : parkOutcome w idx = some dfin := by
      rw [parkOutcome_eq_some_iff]
      refine ⟨hocc_r.symm ▸ hdfin_not, hcd, fun j hxij hjd ↦ ?_⟩
      have hjc : c ≤ j.1 := hxij
      have hbit_j := hprev j.1 hjc hjd
      exact hocc_r.symm ▸ ((dpBit_encodeOcc j.isLt S).mp hbit_j)
    have hlucky_eq : decide (c = m ∧ ⟨m, Nat.lt_succ_self m⟩ ∉ S) = (c == m && d == m) := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨hc_eq, _⟩; exact ⟨hc_eq, by omega⟩
      · rintro ⟨hc_eq, hd_eq⟩
        refine ⟨hc_eq, ?_⟩
        rw [show (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = dfin from Fin.ext hd_eq.symm]
        exact hdfin_not
    have hpo_some' : parkOutcome w ⟨r, Nat.lt_succ_self r⟩ = some dfin := hpo_some
    rw [hpo_some', hocc_r, encodeOcc_insert hdfin_not]
    dsimp only
    rw [hbit_d, hlucky_split, hlucky_eq]
    rfl

private def listAddAt : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | a :: t, 0, v => (a + v) :: t
  | a :: t, n + 1, v => a :: listAddAt t n v

private theorem listAddAt_length (l : List ℕ) (idx v : ℕ) :
    (listAddAt l idx v).length = l.length := by
  induction l generalizing idx with
  | nil => rfl
  | cons a t ih => cases idx <;> simp [listAddAt, ih]

private theorem listAddAt_getD (l : List ℕ) (idx v j : ℕ) :
    (listAddAt l idx v)[j]?.getD 0 =
      l[j]?.getD 0 + (if j < l.length ∧ j = idx then v else 0) := by
  induction l generalizing idx j with
  | nil => simp [listAddAt]
  | cons a t ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => simp [listAddAt]
      | succ j => simp [listAddAt]
    | succ idx =>
      cases j with
      | zero => simp [listAddAt]
      | succ j =>
        simp only [listAddAt, List.getElem?_cons_succ, List.length_cons, ih idx j,
          Nat.succ_lt_succ_iff, Nat.succ.injEq]

private def dpAddChoices (m s cnt : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | c + 1, acc => dpAddChoices m s cnt c (listAddAt acc (dpStepState m s c) cnt)

private theorem dpAddChoices_length (m s cnt k : ℕ) (acc : List ℕ) :
    (dpAddChoices m s cnt k acc).length = acc.length := by
  induction k generalizing acc with
  | zero => rfl
  | succ k ih => simp [dpAddChoices, ih, listAddAt_length]

private theorem dpAddChoices_getD (m s cnt k t : ℕ) (acc : List ℕ)
    (ht : t < acc.length) :
    (dpAddChoices m s cnt k acc)[t]?.getD 0 =
      acc[t]?.getD 0 +
        cnt * (Finset.univ.filter fun c : Fin k ↦ dpStepState m s c.1 = t).card := by
  induction k generalizing acc with
  | zero => simp [dpAddChoices]
  | succ k ih =>
    simp only [dpAddChoices]
    rw [ih _ (by rw [listAddAt_length]; exact ht), listAddAt_getD]
    simp only [ht, true_and]
    have hsplit : (Finset.univ.filter fun c : Fin (k + 1) ↦ dpStepState m s c.1 = t).card =
        (Finset.univ.filter fun c : Fin k ↦ dpStepState m s c.1 = t).card +
          (if dpStepState m s k = t then 1 else 0) := by
      have heq : (Finset.univ.filter fun c : Fin (k + 1) ↦ dpStepState m s c.1 = t).card =
          ∑ c ∈ Finset.range (k + 1), if dpStepState m s c = t then 1 else 0 := by
        rw [Finset.card_filter,
          Fin.sum_univ_eq_sum_range (fun c ↦ if dpStepState m s c = t then 1 else 0)]
      have heq2 : (Finset.univ.filter fun c : Fin k ↦ dpStepState m s c.1 = t).card =
          ∑ c ∈ Finset.range k, if dpStepState m s c = t then 1 else 0 := by
        rw [Finset.card_filter,
          Fin.sum_univ_eq_sum_range (fun c ↦ if dpStepState m s c = t then 1 else 0)]
      rw [heq, heq2, Finset.sum_range_succ]
    rw [hsplit]
    by_cases h1 : t = dpStepState m s k
    · simp only [eq_true h1, eq_true h1.symm, ↓reduceIte]; ring
    · simp only [eq_false h1, eq_false (Ne.symm h1), ↓reduceIte, add_zero]

private def dpStepOne (m s : ℕ) (prev acc : List ℕ) : List ℕ :=
  let cnt := prev[s]?.getD 0
  if cnt = 0 then acc else dpAddChoices m s cnt (m + 1) acc

private def dpStepAux (m : ℕ) : ℕ → List ℕ → List ℕ → List ℕ
  | 0, _, acc => acc
  | s + 1, prev, acc => dpStepAux m s prev (dpStepOne m s prev acc)

private def dpStep8 (m s : ℕ) (prev acc : List ℕ) : List ℕ :=
  dpStepOne m s prev (dpStepOne m (s + 1) prev (dpStepOne m (s + 2) prev
    (dpStepOne m (s + 3) prev (dpStepOne m (s + 4) prev (dpStepOne m (s + 5) prev
      (dpStepOne m (s + 6) prev (dpStepOne m (s + 7) prev acc)))))))

private def dpStep16 (m s : ℕ) (prev acc : List ℕ) : List ℕ :=
  dpStep8 m s prev (dpStep8 m (s + 8) prev acc)

private theorem dpStepAux_8 (m s : ℕ) (prev acc : List ℕ) :
    dpStepAux m (s + 8) prev acc = dpStepAux m s prev (dpStep8 m s prev acc) := rfl

private theorem dpStepAux_16 (m s : ℕ) (prev acc : List ℕ) :
    dpStepAux m (s + 16) prev acc = dpStepAux m s prev (dpStep16 m s prev acc) := rfl

private theorem dpStepAux_length (m K : ℕ) (prev acc : List ℕ) :
    (dpStepAux m K prev acc).length = acc.length := by
  induction K generalizing acc with
  | zero => rfl
  | succ K ih =>
    dsimp [dpStepAux, dpStepOne]
    split_ifs <;> simp [ih, dpAddChoices_length]

private theorem dpStepAux_getD (m K t : ℕ) (prev acc : List ℕ) (ht : t < acc.length) :
    (dpStepAux m K prev acc)[t]?.getD 0 =
      acc[t]?.getD 0 +
        ∑ s ∈ Finset.range K,
          prev[s]?.getD 0 *
            (Finset.univ.filter fun c : Fin (m + 1) ↦ dpStepState m s c.1 = t).card := by
  induction K generalizing acc with
  | zero => simp [dpStepAux]
  | succ K ih =>
    dsimp [dpStepAux, dpStepOne]
    split_ifs with h0
    · rw [ih _ ht, Finset.sum_range_succ, h0, zero_mul, add_zero]
    · rw [ih _ (by rw [dpAddChoices_length]; exact ht),
        dpAddChoices_getD m K _ (m + 1) t acc ht, Finset.sum_range_succ]
      ring

private def dpRun (m : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate (2 ^ (m + 2) - 1) 0
  | r + 1 => dpStepAux m (2 ^ (m + 2)) (dpRun m r) (List.replicate (2 ^ (m + 2)) 0)

private theorem dpRun_getD (m r t : ℕ) (ht : t < 2 ^ (m + 2)) :
    (dpRun m r)[t]?.getD 0 =
      (Finset.univ.filter fun w : Fin r → Fin (m + 1) ↦ runEnc m r w = t).card := by
  induction r generalizing t with
  | zero =>
    have hrun0 : ∀ w : Fin 0 → Fin (m + 1), runEnc m 0 w = 0 := fun w ↦ by
      simp [runEnc, encodeOcc, parkPrefixOccupied_zero, prefixLucky]
    cases t with
    | zero =>
      simp only [dpRun, List.getElem?_cons_zero, Option.getD_some]
      rw [eq_comm, Finset.card_eq_one]
      refine ⟨Fin.elim0, ?_⟩
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ hrun0 w⟩
    | succ t =>
      simp only [dpRun, List.getElem?_cons_succ, List.getElem?_replicate,
        (by omega : t < 2 ^ (m + 2) - 1), ↓reduceIte, Option.getD_some]
      rw [eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _; simp [hrun0 w]
  | succ r ih =>
    have hlen : t < (List.replicate (2 ^ (m + 2)) 0).length := by simp [ht]
    rw [dpRun, dpStepAux_getD m (2 ^ (m + 2)) t (dpRun m r) _ hlen]
    have hzero : (List.replicate (2 ^ (m + 2)) 0)[t]?.getD 0 = 0 := by
      simp [ht]
    rw [hzero, zero_add]
    let e : (Fin (r + 1) → Fin (m + 1)) ≃ (Fin r → Fin (m + 1)) × Fin (m + 1) :=
      { toFun w := (fun i ↦ w ⟨i.1, Nat.lt_succ_of_lt i.isLt⟩, w ⟨r, Nat.lt_succ_self r⟩)
        invFun wc j :=
          if hj : j.1 < r then wc.1 ⟨j.1, hj⟩ else wc.2
        left_inv w := funext fun j ↦ by
          dsimp only; split_ifs with hj
          · rfl
          · congr 1; apply Fin.ext; dsimp only; omega
        right_inv wc := by
          rcases wc with ⟨w', c⟩; ext i
          · dsimp only; simp only [i.isLt, ↓reduceDIte]
          · dsimp only; simp only [lt_irrefl, ↓reduceDIte] }
    have hcard_e :
        (Finset.univ.filter fun w : Fin (r + 1) → Fin (m + 1) ↦ runEnc m (r + 1) w = t).card =
          (Finset.univ.filter fun wc : (Fin r → Fin (m + 1)) × Fin (m + 1) ↦
            dpStepState m (runEnc m r wc.1) wc.2.1 = t).card := by
      refine Finset.card_equiv e fun w ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
      rw [runEnc_succ w]
    rw [hcard_e]
    let T := Finset.univ.filter fun wc : (Fin r → Fin (m + 1)) × Fin (m + 1) ↦
      dpStepState m (runEnc m r wc.1) wc.2.1 = t
    have hfib := Finset.card_eq_sum_card_fiberwise
      (f := fun wc : (Fin r → Fin (m + 1)) × Fin (m + 1) ↦ runEnc m r wc.1)
      (s := T) (t := Finset.range (2 ^ (m + 2)))
      (fun wc _ ↦ Finset.mem_range.mpr (runEnc_lt m r wc.1))
    rw [hfib]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_lt : s < 2 ^ (m + 2) := Finset.mem_range.mp hs
    rw [ih s hs_lt, ← Finset.card_product]
    refine Finset.card_equiv (Equiv.refl _) fun wc ↦ ?_
    simp only [T, Equiv.coe_refl, id_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_product]
    constructor
    · rintro ⟨h1, h2⟩
      rw [← h1] at h2
      exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩
      rw [h2] at h1
      exact ⟨h2, h1⟩

private def dpLuckyCount (m : ℕ) : ℕ :=
  let tbl := dpRun m (m + 1)
  (List.range (2 ^ (m + 1))).foldl (fun acc k ↦ acc + tbl[2 * k + 1]?.getD 0) 0

private theorem foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x ↦ acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x t ih => simp [List.foldl_cons, ih, List.sum_cons]; omega

private theorem listRange_map_sum (N : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).sum = ∑ k ∈ Finset.range N, f k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

private theorem dpLuckyCount_eq (m : ℕ) : dpLuckyCount m = luckyPrefixCount m := by
  rw [dpLuckyCount, foldl_add_eq_sum, zero_add, listRange_map_sum, luckyPrefixCount_eq_card]
  have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [pow_succ']
  have hsum : ∑ k ∈ Finset.range (2 ^ (m + 1)), (dpRun m (m + 1))[2 * k + 1]?.getD 0 =
      ∑ k ∈ Finset.range (2 ^ (m + 1)),
        (Finset.univ.filter fun w : Fin (m + 1) → Fin (m + 1) ↦
          runEnc m (m + 1) w = 2 * k + 1).card := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    exact dpRun_getD m (m + 1) (2 * k + 1) (by omega)
  rw [hsum]
  symm
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun w : Fin (m + 1) → Fin (m + 1) ↦ encodeOcc (parkPrefixOccupied w (m + 1)))
    (s := Finset.univ.filter fun w : Fin (m + 1) → Fin (m + 1) ↦
      hasLuckyLastSpot m (m + 1) w)
    (t := Finset.range (2 ^ (m + 1)))
    (fun w _ ↦ Finset.mem_range.mpr (encodeOcc_lt _))
  rw [hfib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hlucky : hasLuckyLastSpot m (m + 1) w ↔ prefixLucky m (m + 1) w = true := by
    simp only [hasLuckyLastSpot_iff, prefixLucky, decide_eq_true_eq]
  constructor
  · rintro ⟨hw, hocc⟩
    have hpref := hlucky.mp hw
    dsimp [runEnc]
    rw [hocc, hpref]
    simp; omega
  · intro heq
    have hmod : runEnc m (m + 1) w % 2 = 1 := by rw [heq]; omega
    have hpref : prefixLucky m (m + 1) w = true := by
      dsimp [runEnc] at hmod
      by_contra hnot
      have hf : prefixLucky m (m + 1) w = false := Bool.eq_false_iff.mpr hnot
      rw [hf] at hmod
      simp at hmod
    have hocc : encodeOcc (parkPrefixOccupied w (m + 1)) = k := by
      dsimp [runEnc] at heq
      rw [hpref] at heq
      simp at heq
      omega
    exact ⟨hlucky.mpr hpref, hocc⟩

private theorem luckyPrefixCount_zero : luckyPrefixCount 0 = 1 := by
  rw [← dpLuckyCount_eq]; rfl

private theorem luckyPrefixCount_one : luckyPrefixCount 1 = 3 := by
  rw [← dpLuckyCount_eq]; rfl

private theorem luckyPrefixCount_two : luckyPrefixCount 2 = 18 := by
  rw [← dpLuckyCount_eq]; rfl

private theorem luckyPrefixCount_three : luckyPrefixCount 3 = 160 := by
  rw [← dpLuckyCount_eq]; rfl

private theorem dpRun4_0 : dpRun 4 0 =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl

private theorem dpRun4_1 : dpRun 4 1 =
    [0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0,
     1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [dpRun, dpRun4_0]; rfl

private theorem dpRun4_2 : dpRun 4 2 =
    [0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 2, 0, 3, 0, 0, 0,
     0, 0, 2, 0, 2, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 2, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0,
     1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  rw [dpRun, dpRun4_1]; rfl

private theorem dpRun4_3 : dpRun 4 3 =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0,
     0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 9, 0, 16, 0, 0, 0,
     0, 1, 0, 3, 0, 3, 0, 9, 0, 3, 0, 6, 0, 9, 0, 0,
     2, 5, 3, 6, 3, 6, 0, 0, 7, 9, 0, 0, 0, 0, 0, 0] := by
  rw [dpRun, dpRun4_2, show (2 ^ (4 + 2) : ℕ) = 48 + 16 by rfl]
  rw [dpStepAux_16, show dpStep16 4 48 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     2, 4, 1, 2, 1, 2, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0] from rfl]
  rw [show (48 : ℕ) = 32 + 16 by rfl, dpStepAux_16, show dpStep16 4 32 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 3, 0, 3, 0, 6, 0, 3, 0, 4, 0, 6, 0, 0,
     2, 5, 1, 4, 1, 4, 0, 0, 1, 6, 0, 0, 0, 0, 0, 0] from rfl]
  rw [show (32 : ℕ) = 16 + 16 by rfl, dpStepAux_16, show dpStep16 4 16 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 5, 0, 7, 0, 0, 0,
     0, 1, 0, 3, 0, 3, 0, 6, 0, 3, 0, 4, 0, 6, 0, 0,
     2, 5, 3, 6, 3, 6, 0, 0, 7, 9, 0, 0, 0, 0, 0, 0] from rfl]
  rw [show (16 : ℕ) = 0 + 16 by rfl, dpStepAux_16, dpStepAux]
  rfl

private theorem dpRun4_4 : dpRun 4 4 =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 125, 0,
     0, 1, 0, 4, 0, 4, 0, 18, 0, 4, 0, 12, 0, 18, 0, 64,
     4, 11, 8, 20, 8, 20, 18, 36, 23, 38, 28, 36, 61, 64, 0, 0] := by
  rw [dpRun, dpRun4_3, show (2 ^ (4 + 2) : ℕ) = 48 + 16 by rfl]
  rw [dpStepAux_16, show dpStep16 4 48 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     4, 10, 8, 17, 8, 17, 9, 18, 23, 32, 10, 15, 13, 21, 0, 0] from rfl]
  rw [show (48 : ℕ) = 32 + 16 by rfl, dpStepAux_16, show dpStep16 4 32 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 4, 0, 4, 0, 18, 0, 4, 0, 12, 0, 18, 0, 48,
     4, 11, 8, 20, 8, 20, 9, 27, 23, 38, 10, 27, 13, 48, 0, 0] from rfl]
  rw [show (32 : ℕ) = 16 + 16 by rfl, dpStepAux_16, show dpStep16 4 16 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 61, 0,
     0, 1, 0, 4, 0, 4, 0, 18, 0, 4, 0, 12, 0, 18, 0, 48,
     4, 11, 8, 20, 8, 20, 18, 36, 23, 38, 28, 36, 61, 64, 0, 0] from rfl]
  rw [show (16 : ℕ) = 0 + 16 by rfl, dpStepAux_16, dpStepAux]
  rfl

private theorem dpRun4_5 : dpRun 4 5 =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 5, 0, 5, 0, 30, 0, 5, 0, 20, 0, 30, 0, 160,
     8, 23, 20, 55, 20, 55, 60, 150, 73, 133, 115, 190, 283, 388, 671, 625] := by
  rw [dpRun, dpRun4_4, show (2 ^ (4 + 2) : ℕ) = 56 + 8 by rfl]
  rw [dpStepAux_8, show dpStep8 4 56 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 69, 114, 107, 146, 267, 294, 117, 136] from rfl]
  rw [show (56 : ℕ) = 48 + 8 by rfl, dpStepAux_8, show dpStep8 4 48 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     8, 22, 20, 51, 20, 51, 60, 132, 73, 125, 115, 166, 283, 334, 171, 244] from rfl]
  rw [show (48 : ℕ) = 40 + 8 by rfl, dpStepAux_8, show dpStep8 4 40 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 16, 0, 22, 0, 106,
     8, 22, 20, 51, 20, 51, 60, 132, 73, 133, 115, 190, 283, 388, 171, 500] from rfl]
  rw [show (40 : ℕ) = 32 + 8 by rfl, dpStepAux_8, show dpStep8 4 32 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 5, 0, 5, 0, 30, 0, 5, 0, 20, 0, 30, 0, 160,
     8, 23, 20, 55, 20, 55, 60, 150, 73, 133, 115, 190, 283, 388, 171, 500] from rfl]
  rw [show (32 : ℕ) = 16 + 16 by rfl, dpStepAux_16, show dpStep16 4 16 _ _ =
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 1, 0, 5, 0, 5, 0, 30, 0, 5, 0, 20, 0, 30, 0, 160,
     8, 23, 20, 55, 20, 55, 60, 150, 73, 133, 115, 190, 283, 388, 671, 625] from rfl]
  rw [show (16 : ℕ) = 0 + 16 by rfl, dpStepAux_16, dpStepAux]
  rfl

private theorem luckyPrefixCount_four : luckyPrefixCount 4 = 1875 := by
  rw [← dpLuckyCount_eq, dpLuckyCount, dpRun4_5]; rfl

end LuckyPrefixDP

/-! ### Exact column sums for `j = 3, 4, 5` -/

section ConcreteColumnSums

private theorem choose_two_rat {n : ℕ} (hn : 1 ≤ n) :
    (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
  have hnat : 2 * n.choose 2 = n * (n - 1) := by
    have hd := (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
    rw [Nat.descFactorial_succ, Nat.descFactorial_one, Nat.factorial_two] at hd
    linarith
  have hq : (2 : ℚ) * (n.choose 2 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) := by
    have := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at this
    rw [Nat.cast_sub hn] at this
    exact this
  linarith

private theorem choose_three_rat {n : ℕ} (hn : 2 ≤ n) :
    (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 6 := by
  have hnat : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have hd := (Nat.descFactorial_eq_factorial_mul_choose n 3).symm
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hd
    rw [show Nat.factorial 3 = 6 by rfl] at hd
    linarith
  have hq : (6 : ℚ) * (n.choose 3 : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
    have := congrArg (Nat.cast (R := ℚ)) hnat
    push_cast at this
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn] at this
    exact this
  linarith

/-- **Section 3 unnumbered column sum (`j = 3`, rational form)**: for `3 ≤ n`, the number of
parking functions of length `n` for which spot `2` (the third spot) is lucky equals
`(2 / 3) * (n + 1) ^ (n - 1) - (1 / 3) * (2 * n - 1) * (n - 2) ^ (n - 2)`. -/
theorem luckySpotCount_two_rat {n : ℕ} (hn : 3 ≤ n) :
    (luckySpotCount n ⟨2, by omega⟩ : ℚ) =
      (2 / 3 : ℚ) * ((n : ℚ) + 1) ^ (n - 1) -
        (1 / 3 : ℚ) * (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) ^ (n - 2) := by
  have hm := luckySpotCount_master_rat (n := n) (m := 2) hn
  simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hm
  rw [luckyPrefixCount_zero, luckyPrefixCount_one, luckyPrefixCount_two] at hm
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self] at hm
  norm_num at hm
  linarith

/-- **Section 3 unnumbered column sum (`j = 3`, cleared-denominator `ℕ` form)**: for `3 ≤ n`,
`3 * luckySpotCount n ⟨2, _⟩ = 2 * (n + 1) ^ (n - 1) - (2 * n - 1) * (n - 2) ^ (n - 2)`. -/
theorem three_mul_luckySpotCount_two {n : ℕ} (hn : 3 ≤ n) :
    3 * luckySpotCount n ⟨2, by omega⟩ =
      2 * (n + 1) ^ (n - 1) - (2 * n - 1) * (n - 2) ^ (n - 2) := by
  have hq := luckySpotCount_two_rat hn
  have h3 : (3 : ℚ) * (luckySpotCount n ⟨2, by omega⟩ : ℚ) =
      2 * ((n : ℚ) + 1) ^ (n - 1) - (2 * (n : ℚ) - 1) * ((n : ℚ) - 2) ^ (n - 2) := by
    linarith
  have hpos : (0 : ℚ) ≤ 3 * (luckySpotCount n ⟨2, by omega⟩ : ℚ) := by positivity
  have hle : (2 * n - 1) * (n - 2) ^ (n - 2) ≤ 2 * (n + 1) ^ (n - 1) := by
    exact_mod_cast show (((2 * n - 1) * (n - 2) ^ (n - 2) : ℕ) : ℚ) ≤
        ((2 * (n + 1) ^ (n - 1) : ℕ) : ℚ) by
      push_cast
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ n)]
      push_cast; linarith
  have hcast : ((3 * luckySpotCount n ⟨2, by omega⟩ : ℕ) : ℚ) =
      ((2 * (n + 1) ^ (n - 1) - (2 * n - 1) * (n - 2) ^ (n - 2) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast; exact h3
  exact Nat.cast_injective hcast

/-- **Section 3 unnumbered column sum (`j = 4`, rational form)**: for `4 ≤ n`, the number of
parking functions of length `n` for which spot `3` (the fourth spot) is lucky equals
`(5 / 8) * (n + 1) ^ (n - 1) - (1 / 8) * (13 * n ^ 2 - 26 * n + 9) * (n - 3) ^ (n - 3)`. -/
theorem luckySpotCount_three_rat {n : ℕ} (hn : 4 ≤ n) :
    (luckySpotCount n ⟨3, by omega⟩ : ℚ) =
      (5 / 8 : ℚ) * ((n : ℚ) + 1) ^ (n - 1) -
        (1 / 8 : ℚ) * (13 * (n : ℚ) ^ 2 - 26 * (n : ℚ) + 9) * ((n : ℚ) - 3) ^ (n - 3) := by
  have hm := luckySpotCount_master_rat (n := n) (m := 3) hn
  simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hm
  rw [luckyPrefixCount_zero, luckyPrefixCount_one, luckyPrefixCount_two,
    luckyPrefixCount_three] at hm
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    choose_two_rat (by omega : 1 ≤ n)] at hm
  norm_num at hm
  linarith

/-- **Section 3 unnumbered column sum (`j = 4`, cleared-denominator `ℕ` form)**: for `4 ≤ n`,
`8 * luckySpotCount n ⟨3, _⟩ =
  5 * (n + 1) ^ (n - 1) - (13 * n ^ 2 - 26 * n + 9) * (n - 3) ^ (n - 3)`. -/
theorem eight_mul_luckySpotCount_three {n : ℕ} (hn : 4 ≤ n) :
    8 * luckySpotCount n ⟨3, by omega⟩ =
      5 * (n + 1) ^ (n - 1) - (13 * n ^ 2 - 26 * n + 9) * (n - 3) ^ (n - 3) := by
  have hq := luckySpotCount_three_rat hn
  have h8 : (8 : ℚ) * (luckySpotCount n ⟨3, by omega⟩ : ℚ) =
      5 * ((n : ℚ) + 1) ^ (n - 1) -
        (13 * (n : ℚ) ^ 2 - 26 * (n : ℚ) + 9) * ((n : ℚ) - 3) ^ (n - 3) := by
    linarith
  have hpos : (0 : ℚ) ≤ 8 * (luckySpotCount n ⟨3, by omega⟩ : ℚ) := by positivity
  have hsub : 26 * n ≤ 13 * n ^ 2 := by nlinarith
  have hle : (13 * n ^ 2 - 26 * n + 9) * (n - 3) ^ (n - 3) ≤ 5 * (n + 1) ^ (n - 1) := by
    exact_mod_cast show (((13 * n ^ 2 - 26 * n + 9) * (n - 3) ^ (n - 3) : ℕ) : ℚ) ≤
        ((5 * (n + 1) ^ (n - 1) : ℕ) : ℚ) by
      push_cast
      rw [Nat.cast_sub hsub, Nat.cast_sub (by omega : 3 ≤ n)]
      push_cast; linarith
  have hcast : ((8 * luckySpotCount n ⟨3, by omega⟩ : ℕ) : ℚ) =
      ((5 * (n + 1) ^ (n - 1) - (13 * n ^ 2 - 26 * n + 9) * (n - 3) ^ (n - 3) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [Nat.cast_sub hsub, Nat.cast_sub (by omega : 3 ≤ n)]
    push_cast; exact h8
  exact Nat.cast_injective hcast

/-- **Section 3 unnumbered column sum (`j = 5`, rational form)**: for `5 ≤ n`, the number of
parking functions of length `n` for which spot `4` (the fifth spot) is lucky equals
`(3 / 5) * (n + 1) ^ (n - 1) -
  (1 / 30) * (118 * n ^ 3 - 531 * n ^ 2 + 659 * n - 192) * (n - 4) ^ (n - 4)`. -/
theorem luckySpotCount_four_rat {n : ℕ} (hn : 5 ≤ n) :
    (luckySpotCount n ⟨4, by omega⟩ : ℚ) =
      (3 / 5 : ℚ) * ((n : ℚ) + 1) ^ (n - 1) -
        (1 / 30 : ℚ) * (118 * (n : ℚ) ^ 3 - 531 * (n : ℚ) ^ 2 + 659 * (n : ℚ) - 192) *
          ((n : ℚ) - 4) ^ (n - 4) := by
  have hm := luckySpotCount_master_rat (n := n) (m := 4) hn
  simp only [Finset.sum_Ico_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add] at hm
  rw [luckyPrefixCount_zero, luckyPrefixCount_one, luckyPrefixCount_two,
    luckyPrefixCount_three, luckyPrefixCount_four] at hm
  simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self,
    choose_two_rat (by omega : 1 ≤ n), choose_three_rat (by omega : 2 ≤ n)] at hm
  norm_num at hm
  linarith

/-- **Section 3 unnumbered column sum (`j = 5`, cleared-denominator `ℕ` form)**: for `5 ≤ n`,
`30 * luckySpotCount n ⟨4, _⟩ =
  18 * (n + 1) ^ (n - 1) - (118 * n ^ 3 - 531 * n ^ 2 + 659 * n - 192) * (n - 4) ^ (n - 4)`. -/
theorem thirty_mul_luckySpotCount_four {n : ℕ} (hn : 5 ≤ n) :
    30 * luckySpotCount n ⟨4, by omega⟩ =
      18 * (n + 1) ^ (n - 1) -
        (118 * n ^ 3 - 531 * n ^ 2 + 659 * n - 192) * (n - 4) ^ (n - 4) := by
  have hq := luckySpotCount_four_rat hn
  have h30 : (30 : ℚ) * (luckySpotCount n ⟨4, by omega⟩ : ℚ) =
      18 * ((n : ℚ) + 1) ^ (n - 1) -
        (118 * (n : ℚ) ^ 3 - 531 * (n : ℚ) ^ 2 + 659 * (n : ℚ) - 192) *
          ((n : ℚ) - 4) ^ (n - 4) := by
    linarith
  have hpos : (0 : ℚ) ≤ 30 * (luckySpotCount n ⟨4, by omega⟩ : ℚ) := by positivity
  have hsub1 : 531 * n ^ 2 ≤ 118 * n ^ 3 := by nlinarith
  have hsub2 : 192 ≤ 118 * n ^ 3 - 531 * n ^ 2 + 659 * n := by omega
  have hle : (118 * n ^ 3 - 531 * n ^ 2 + 659 * n - 192) * (n - 4) ^ (n - 4) ≤
      18 * (n + 1) ^ (n - 1) := by
    exact_mod_cast show
        (((118 * n ^ 3 - 531 * n ^ 2 + 659 * n - 192) * (n - 4) ^ (n - 4) : ℕ) : ℚ) ≤
        ((18 * (n + 1) ^ (n - 1) : ℕ) : ℚ) by
      push_cast
      rw [Nat.cast_sub hsub2, Nat.cast_add, Nat.cast_sub hsub1, Nat.cast_sub (by omega : 4 ≤ n)]
      push_cast; linarith
  have hcast : ((30 * luckySpotCount n ⟨4, by omega⟩ : ℕ) : ℚ) =
      ((18 * (n + 1) ^ (n - 1) -
        (118 * n ^ 3 - 531 * n ^ 2 + 659 * n - 192) * (n - 4) ^ (n - 4) : ℕ) : ℚ) := by
    rw [Nat.cast_sub hle]
    push_cast
    rw [Nat.cast_sub hsub2, Nat.cast_add, Nat.cast_sub hsub1, Nat.cast_sub (by omega : 4 ≤ n)]
    push_cast; exact h30
  exact Nat.cast_injective hcast

end ConcreteColumnSums

/-! ### Table 2 asymptotics for `j = 3, 4, 5` -/

section HigherSpotAsymptotics

private theorem tendsto_sub_div_pow_exp (d c : ℕ) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + (d : ℝ) + 1)) ^ (n + c))
      atTop (nhds (Real.exp (-(d : ℝ)))) := by
  have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((d : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((1 : ℝ) + ((d : ℝ) + 1) / (n : ℝ)))
      atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero using 1; norm_num
  have hlim_g : Tendsto (fun n : ℕ ↦ (n : ℝ) * ((-(d : ℝ)) / ((n : ℝ) + (d : ℝ) + 1)))
      atTop (nhds (-(d : ℝ))) := by
    have hcongr : (fun n : ℕ ↦ (n : ℝ) * ((-(d : ℝ)) / ((n : ℝ) + (d : ℝ) + 1))) =ᶠ[atTop]
        fun n : ℕ ↦ (-(d : ℝ)) * ((1 : ℝ) / ((1 : ℝ) + ((d : ℝ) + 1) / (n : ℝ))) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hd_ne : (n : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn_ne, hd_ne]; ring
    have hmul := (tendsto_const_nhds (x := -(d : ℝ))).mul hratio
    rw [mul_one] at hmul
    exact hmul.congr' hcongr.symm
  have hexp := Real.tendsto_one_add_pow_exp_of_tendsto hlim_g
  have hbase : Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) / (n + (d : ℝ) + 1))) atTop (nhds 1) := by
    have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (-(d : ℝ)) / ((n : ℝ) + (d : ℝ) + 1))
        atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds))
    refine hadd.congr' ?_
    filter_upwards with n
    have hd_ne : (n : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hd_ne]; ring
  have hpow := (hbase.pow c).mul hexp
  rw [one_pow, one_mul] at hpow
  refine hpow.congr' ?_
  filter_upwards with n
  have hd_ne : (n : ℝ) + (d : ℝ) + 1 ≠ 0 := by positivity
  rw [show (1 : ℝ) + (-(d : ℝ)) / ((n : ℝ) + (d : ℝ) + 1) =
        ((n + 1 : ℝ) / (n + (d : ℝ) + 1)) by field_simp [hd_ne]; ring,
    ← pow_add, add_comm c n]

private lemma tendsto_div_add_inv {num den : ℕ → ℝ} {L : ℝ}
    (hnum : Tendsto num atTop (nhds L)) (hden : Tendsto den atTop (nhds 1))
    {f : ℕ → ℝ} (heq : ∀ n ≥ 1, f n = num n / den n) :
    Tendsto f atTop (nhds L) := by
  have hdiv := hnum.div hden one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (heq n hn).symm

/-- **Table 2 (`j = 3`)**: the asymptotic probability that spot `2` (the third spot) is lucky is
`2 / 3 - (2 / 3) * Real.exp (-3)`. -/
theorem tendsto_luckySpotProb_two :
    Tendsto (fun n : ℕ ↦ (luckySpotCount (n + 3) ⟨2, by omega⟩ : ℝ) / ((n + 4 : ℝ) ^ (n + 2)))
      atTop (nhds (2 / 3 - (2 / 3) * Real.exp (-3))) := by
  have hrewrite :
      (fun n : ℕ ↦ (luckySpotCount (n + 3) ⟨2, by omega⟩ : ℝ) / ((n + 4 : ℝ) ^ (n + 2))) =
        fun n : ℕ ↦ 2 / 3 - (1 / 3) *
          (((2 * ((n : ℝ) + 3) - 1) / ((n : ℝ) + 4)) *
            (((n + 1 : ℝ) / (n + (3 : ℕ) + 1)) ^ (n + 1))) := by
    funext n
    have hq := congrArg (Rat.cast (K := ℝ)) (luckySpotCount_two_rat (n := n + 3) (by omega))
    push_cast at hq
    have hne : (n : ℝ) + 4 ≠ 0 := by positivity
    rw [hq, div_pow, show (n : ℝ) + 3 + 1 = (n : ℝ) + 4 by ring,
      show (n : ℝ) + 3 - 2 = (n : ℝ) + 1 by ring,
      show (n : ℝ) + (3 : ℕ) + 1 = (n : ℝ) + 4 by norm_num; ring,
      show n + 2 = (n + 1) + 1 by omega, pow_succ]
    field_simp [hne]
  rw [hrewrite]
  have hpoly : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 3) - 1) / ((n : ℝ) + 4))
      atTop (nhds 2) := by
    have hnum : Tendsto (fun n : ℕ ↦ (2 : ℝ) + (5 : ℝ) / (n : ℝ)) atTop (nhds 2) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    have hden : Tendsto (fun n : ℕ ↦ (1 : ℝ) + (4 : ℝ) / (n : ℝ)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    refine tendsto_div_add_inv hnum hden fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hd_ne : (n : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hn_ne, hd_ne]; ring
  have hlim := (tendsto_const_nhds (x := (2 / 3 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 / 3 : ℝ))).mul (hpoly.mul (tendsto_sub_div_pow_exp 3 1)))
  rw [show (2 / 3 : ℝ) - (1 / 3 : ℝ) * (2 * Real.exp (-((3 : ℕ) : ℝ))) =
      2 / 3 - (2 / 3) * Real.exp (-3) by norm_num; ring] at hlim
  exact hlim

/-- **Table 2 (`j = 4`)**: the asymptotic probability that spot `3` (the fourth spot) is lucky is
`5 / 8 - (13 / 8) * Real.exp (-4)`. -/
theorem tendsto_luckySpotProb_three :
    Tendsto (fun n : ℕ ↦ (luckySpotCount (n + 4) ⟨3, by omega⟩ : ℝ) / ((n + 5 : ℝ) ^ (n + 3)))
      atTop (nhds (5 / 8 - (13 / 8) * Real.exp (-4))) := by
  have hrewrite :
      (fun n : ℕ ↦ (luckySpotCount (n + 4) ⟨3, by omega⟩ : ℝ) / ((n + 5 : ℝ) ^ (n + 3))) =
        fun n : ℕ ↦ 5 / 8 - (1 / 8) *
          (((13 * ((n : ℝ) + 4) ^ 2 - 26 * ((n : ℝ) + 4) + 9) / ((n : ℝ) + 5) ^ 2) *
            (((n + 1 : ℝ) / (n + (4 : ℕ) + 1)) ^ (n + 1))) := by
    funext n
    have hq := congrArg (Rat.cast (K := ℝ)) (luckySpotCount_three_rat (n := n + 4) (by omega))
    push_cast at hq
    have hne : (n : ℝ) + 5 ≠ 0 := by positivity
    rw [hq, div_pow, show (n : ℝ) + 4 + 1 = (n : ℝ) + 5 by ring,
      show (n : ℝ) + 4 - 3 = (n : ℝ) + 1 by ring,
      show (n : ℝ) + (4 : ℕ) + 1 = (n : ℝ) + 5 by norm_num; ring,
      show n + 3 = (n + 1) + 2 by omega, pow_add]
    field_simp [hne]
  rw [hrewrite]
  have hpoly : Tendsto
      (fun n : ℕ ↦ (13 * ((n : ℝ) + 4) ^ 2 - 26 * ((n : ℝ) + 4) + 9) / ((n : ℝ) + 5) ^ 2)
      atTop (nhds 13) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦
        (13 : ℝ) + 78 * ((1 : ℝ) / (n : ℝ)) + 113 * ((1 : ℝ) / (n : ℝ)) ^ 2)
        atTop (nhds 13) := by
      simpa using ((tendsto_const_nhds (x := (13 : ℝ))).add
        (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul (hinv.pow 2))
    have hden : Tendsto (fun n : ℕ ↦
        (1 : ℝ) + 10 * ((1 : ℝ) / (n : ℝ)) + 25 * ((1 : ℝ) / (n : ℝ)) ^ 2)
        atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul (hinv.pow 2))
    refine tendsto_div_add_inv hnum hden fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hd_ne : (n : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hn_ne, hd_ne]; ring
  have hlim := (tendsto_const_nhds (x := (5 / 8 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 / 8 : ℝ))).mul (hpoly.mul (tendsto_sub_div_pow_exp 4 1)))
  rw [show (5 / 8 : ℝ) - (1 / 8 : ℝ) * (13 * Real.exp (-((4 : ℕ) : ℝ))) =
      5 / 8 - (13 / 8) * Real.exp (-4) by norm_num; ring] at hlim
  exact hlim

/-- **Table 2 (`j = 5`)**: the asymptotic probability that spot `4` (the fifth spot) is lucky is
`3 / 5 - (59 / 15) * Real.exp (-5)`. -/
theorem tendsto_luckySpotProb_four :
    Tendsto (fun n : ℕ ↦ (luckySpotCount (n + 5) ⟨4, by omega⟩ : ℝ) / ((n + 6 : ℝ) ^ (n + 4)))
      atTop (nhds (3 / 5 - (59 / 15) * Real.exp (-5))) := by
  have hrewrite :
      (fun n : ℕ ↦ (luckySpotCount (n + 5) ⟨4, by omega⟩ : ℝ) / ((n + 6 : ℝ) ^ (n + 4))) =
        fun n : ℕ ↦ 3 / 5 - (1 / 30) *
          (((118 * ((n : ℝ) + 5) ^ 3 - 531 * ((n : ℝ) + 5) ^ 2 + 659 * ((n : ℝ) + 5) - 192) /
              ((n : ℝ) + 6) ^ 3) *
            (((n + 1 : ℝ) / (n + (5 : ℕ) + 1)) ^ (n + 1))) := by
    funext n
    have hq := congrArg (Rat.cast (K := ℝ)) (luckySpotCount_four_rat (n := n + 5) (by omega))
    push_cast at hq
    have hne : (n : ℝ) + 6 ≠ 0 := by positivity
    rw [hq, div_pow, show (n : ℝ) + 5 + 1 = (n : ℝ) + 6 by ring,
      show (n : ℝ) + 5 - 4 = (n : ℝ) + 1 by ring,
      show (n : ℝ) + (5 : ℕ) + 1 = (n : ℝ) + 6 by norm_num; ring,
      show n + 4 = (n + 1) + 3 by omega, pow_add]
    field_simp [hne]
  rw [hrewrite]
  have hpoly : Tendsto
      (fun n : ℕ ↦
        (118 * ((n : ℝ) + 5) ^ 3 - 531 * ((n : ℝ) + 5) ^ 2 + 659 * ((n : ℝ) + 5) - 192) /
          ((n : ℝ) + 6) ^ 3)
      atTop (nhds 118) := by
    have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hnum : Tendsto (fun n : ℕ ↦
        (118 : ℝ) + 1239 * ((1 : ℝ) / (n : ℝ)) + 4199 * ((1 : ℝ) / (n : ℝ)) ^ 2 +
          4578 * ((1 : ℝ) / (n : ℝ)) ^ 3)
        atTop (nhds 118) := by
      simpa using (((tendsto_const_nhds (x := (118 : ℝ))).add
        (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul (hinv.pow 2))).add
        (tendsto_const_nhds.mul (hinv.pow 3))
    have hden : Tendsto (fun n : ℕ ↦
        (1 : ℝ) + 18 * ((1 : ℝ) / (n : ℝ)) + 108 * ((1 : ℝ) / (n : ℝ)) ^ 2 +
          216 * ((1 : ℝ) / (n : ℝ)) ^ 3)
        atTop (nhds 1) := by
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.mul hinv)).add (tendsto_const_nhds.mul (hinv.pow 2))).add
        (tendsto_const_nhds.mul (hinv.pow 3))
    refine tendsto_div_add_inv hnum hden fun n hn ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have hd_ne : (n : ℝ) + 6 ≠ 0 := by positivity
    field_simp [hn_ne, hd_ne]; ring
  have hlim := (tendsto_const_nhds (x := (3 / 5 : ℝ))).sub
    ((tendsto_const_nhds (x := (1 / 30 : ℝ))).mul (hpoly.mul (tendsto_sub_div_pow_exp 5 1)))
  rw [show (3 / 5 : ℝ) - (1 / 30 : ℝ) * (118 * Real.exp (-((5 : ℕ) : ℝ))) =
      3 / 5 - (59 / 15) * Real.exp (-5) by norm_num; ring] at hlim
  exact hlim

end HigherSpotAsymptotics

end Papers.arxiv_2412_07873
