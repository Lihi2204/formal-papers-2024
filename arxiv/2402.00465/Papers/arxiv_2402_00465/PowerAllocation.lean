module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milad Abolpour, MohammadJavad Salehi, Soheil Mohajer, Seyed Pooya Shariatpanahi, and Antti Tölli,
"Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node", arXiv:2402.00465 (v1),
https://arxiv.org/abs/2402.00465v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2402_00465/README.md. -/

public import PaperLib.Probability.Independence.IIDSample
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn
public import Papers.arxiv_2402_00465.Defs

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Integration

/-!
# Uplink Power Allocation, Pairwise-Independent Signal Variance, and Equal User Energy

This module formalizes the stage subpacket power allocation, zero-mean unit-energy subpacket
modulation over uniformly i.i.d. subpacket random variables, pairwise-independent superposition
second-moment derivations, stage and total uplink user energy identities (Lemma 1 and Appendix A),
canonical finite product probability space realizations on `Fin f → ZMod 2`, and the `K = 5,
t = 2, L = 3` power-allocation example (Appendix D) for Abolpour, Salehi, Mohajer, Shariatpanahi,
and Tölli, *Coded Multi-User Information Retrieval with a Multi-Antenna Helper Node*
(`arXiv:2402.00465v1`), proved under standard Lean axioms.

## Main declarations

* Stage subpacket power allocation and scheduled subpacket weights:
  `powerAllocDenom`, `powerAllocDenom_pos`, `stageSubpacketPower`,
  `stageSubpacketPower_of_eq_min'`, `stageSubpacketPower_of_ne_min'`,
  `stageSubpacketPower_nonneg`, `stageSubpacketPower_stageOneUsers`,
  `scheduledStageAndUser_ulSubpacketTerm`, `subpacketPowerWeight`,
  `subpacketPowerWeight_ulSubpacketTerm`.
* Zero-mean unit-energy constellations and binary PAM construction:
  `IsZeroMeanUnitEnergyConstellation`, `binaryPamConstellation`,
  `binaryPamConstellation_injective`, `isZeroMeanUnitEnergyConstellation_binaryPamConstellation`,
  `powerAllocatedEnc`.
* Expectation and pairwise-independent variance of UL subpacket and stage signals:
  `integral_norm_sq_ulSubpacketTerm`, `integral_norm_sq_ulSubpacketTerm_stageOneUsers`,
  `swappedSubpacketIdx`, `swappedSubpacketIdx_injOn`, `integral_norm_sq_ulStageSignal_of_notMem`,
  `integral_norm_sq_ulStageSignal_of_mem`.
* Combinatorial transmission counts, stage energy, and Lemma 1:
  `card_stageTransmissions_filter_mem`, `card_stageTransmissions_filter_notMem`,
  `stageUserEnergy`, `stageUserEnergy_of_notMem`, `stageUserEnergy_of_eq_min'`,
  `stageUserEnergy_of_ne_min'`, `stageUserEnergy_of_mem`, `card_allStages_filter_mem`,
  `totalUlUserEnergy`, `totalUlUserEnergy_eq`, `totalUlUserEnergy_eq_totalUlUserEnergy`,
  `totalUlUserEnergy_div_totalTransmissions`.
* Canonical probability space realization and Appendix D specialization (`K = 5, t = 2, L = 3`):
  `CanonicalSubpacketSpace`, `canonicalSubpacketMeasure`, `canonicalSubpacketRV`,
  `isIIDSample_canonicalSubpacketRV`, `totalUlUserEnergy_canonical_eq`,
  `stageSubpacketPower_example_5_2_3`, `integral_norm_sq_ulSubpacketTerm_example_5_2_3`,
  `totalUlUserEnergy_example_5_2_3`.

## Source correspondence

* `main.tex` (`arXiv:2402.00465v1`):
  * Subpacket power allocation (`\label{eq: power allocation A}`, lines 381–395):
    `powerAllocDenom`, `stageSubpacketPower`, `subpacketPowerWeight`,
    `IsZeroMeanUnitEnergyConstellation`, `binaryPamConstellation`, `powerAllocatedEnc`,
    `integral_norm_sq_ulSubpacketTerm`, `integral_norm_sq_ulSubpacketTerm_stageOneUsers`.
  * Lemma 1 (`\label{lemma: power allocation A}`, lines 396–404) and Appendix A
    (`\label{proof: lemma  power allocation}`, lines 685–700):
    `swappedSubpacketIdx_injOn`, `integral_norm_sq_ulStageSignal_of_notMem`,
    `card_stageTransmissions_filter_mem`, `card_stageTransmissions_filter_notMem`,
    `stageUserEnergy_of_eq_min'`, `stageUserEnergy_of_ne_min'`, `stageUserEnergy_of_mem`,
    `card_allStages_filter_mem`, `totalUlUserEnergy_eq`,
    `totalUlUserEnergy_eq_totalUlUserEnergy`, `totalUlUserEnergy_div_totalTransmissions`
    (with `SysModel-MJ.tex`, line 61).
* `ExampleAppendx.tex` (`arXiv:2402.00465v1`, lines 14–26):
  `stageSubpacketPower_example_5_2_3`, `integral_norm_sq_ulSubpacketTerm_example_5_2_3`,
  `totalUlUserEnergy_example_5_2_3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_00465

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Stage subpacket power allocation -/

section StagePower

/-- Combinatorial denominator `(t + L - 2).choose (t - 1) + (t + 1) * (t + L - 2).choose t` in the
subpacket power allocation for non-minimum active users in a stage. -/
def powerAllocDenom (t L : ℕ) : ℕ :=
  (t + L - 2).choose (t - 1) + (t + 1) * (t + L - 2).choose t

/-- Definitional expansion of `powerAllocDenom`. -/
theorem powerAllocDenom_def (t L : ℕ) :
    powerAllocDenom t L = (t + L - 2).choose (t - 1) + (t + 1) * (t + L - 2).choose t := by
  rfl

/-- Strict positivity of `powerAllocDenom t L` when `1 ≤ t` and `1 ≤ L`. -/
theorem powerAllocDenom_pos {t L : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) :
    0 < powerAllocDenom t L := by
  rw [powerAllocDenom_def]
  have hpos : 0 < (t + L - 2).choose (t - 1) := Nat.choose_pos (by omega)
  omega

/-- Allocated expected subpacket power for user `k` in stage `U`: `pUL` for the minimum user
`U.min' hU`, and `pUL * numTransPerStage t L / powerAllocDenom t L` for all other users. -/
noncomputable def stageSubpacketPower (t L : ℕ) (pUL : ℝ) {K : ℕ}
    (U : Finset (Fin K)) (hU : U.Nonempty) (k : Fin K) : ℝ :=
  if k = U.min' hU then pUL
  else pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)

/-- Definitional expansion of `stageSubpacketPower`. -/
theorem stageSubpacketPower_def (t L : ℕ) (pUL : ℝ) {K : ℕ}
    (U : Finset (Fin K)) (hU : U.Nonempty) (k : Fin K) :
    stageSubpacketPower t L pUL U hU k =
      if k = U.min' hU then pUL
      else pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ) := by
  rfl

/-- On the minimum user `k = U.min' hU`, `stageSubpacketPower` equals `pUL`. -/
@[simp]
theorem stageSubpacketPower_of_eq_min' {t L : ℕ} {pUL : ℝ} {K : ℕ}
    {U : Finset (Fin K)} {hU : U.Nonempty} {k : Fin K} (hk : k = U.min' hU) :
    stageSubpacketPower t L pUL U hU k = pUL := by
  rw [stageSubpacketPower_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- On any user `k ≠ U.min' hU`, `stageSubpacketPower` equals
`pUL * numTransPerStage t L / powerAllocDenom t L`. -/
theorem stageSubpacketPower_of_ne_min' {t L : ℕ} {pUL : ℝ} {K : ℕ}
    {U : Finset (Fin K)} {hU : U.Nonempty} {k : Fin K} (hk : k ≠ U.min' hU) :
    stageSubpacketPower t L pUL U hU k =
      pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ) := by
  rw [stageSubpacketPower_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]

/-- Nonnegativity of `stageSubpacketPower` when `0 ≤ pUL`. -/
theorem stageSubpacketPower_nonneg {t L : ℕ} {pUL : ℝ} (hpUL : 0 ≤ pUL) {K : ℕ}
    (U : Finset (Fin K)) (hU : U.Nonempty) (k : Fin K) :
    0 ≤ stageSubpacketPower t L pUL U hU k := by
  rw [stageSubpacketPower_def]
  split_ifs
  · exact hpUL
  · exact div_nonneg (mul_nonneg hpUL (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

/-- Stage 1 evaluation of `stageSubpacketPower` on `stageOneUsers K t L hKL`, where user `0`
(1-indexed user `1`) is the minimum user. -/
theorem stageSubpacketPower_stageOneUsers {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (pUL : ℝ) (k : Fin K)
    (hU : (stageOneUsers K t L hKL).Nonempty := stageOneUsers_nonempty hL hKL) :
    stageSubpacketPower t L pUL (stageOneUsers K t L hKL) hU k =
      if k = ⟨0, by omega⟩ then pUL
      else pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ) := by
  rw [stageSubpacketPower_def, min'_stageOneUsers hL hKL hU]

end StagePower

/-! ### 2. Scheduled stage and transmitting user of each subpacket -/

section SubpacketScheduleWeight

/-- Consistency of `qScheduleEquiv` and `cyclicPrev` with `ulSubpacketTerm`: for any stage `U` of
size `t + L`, `(t + 1)`-subset `Q ⊆ U`, and user `k ∈ Q`, the subpacket `(n, P, q)` with
`n = cyclicNext Q k`, `P = Q.erase n`, and `q = qSchedule K t L hL hKL n P U` satisfies
`insert n P = Q`, recovers `U` under `(qScheduleEquiv ...).symm q`, and recovers `k` as
`cyclicPrev (insert n P) n`. -/
theorem scheduledStageAndUser_ulSubpacketTerm {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {U Q : Finset (Fin K)} {k : Fin K} (hUcard : U.card = t + L) (hQU : Q ⊆ U)
    (hQcard : Q.card = t + 1) (hkQ : k ∈ Q) :
    let n := cyclicNext Q k
    let P := Q.erase n
    let hnP : n ∉ P := Finset.notMem_erase n Q
    let hP : P.card = t := card_erase_cyclicNext hQcard hkQ
    let q := qSchedule K t L hL hKL n P U
    insert n P = Q ∧
      ((qScheduleEquiv K t L hL n P hnP hP).symm q).1 = U ∧
      cyclicPrev (insert n P) n = k := by
  intro n P hnP hP q
  have hins : insert n P = Q := insert_cyclicNext_erase hkQ
  have hsub : insert n P ⊆ U := hins.symm ▸ hQU
  refine ⟨hins, ?_, ?_⟩
  · have hq : q = qScheduleEquiv K t L hL n P hnP hP ⟨U, hUcard, hsub⟩ :=
      qSchedule_apply hnP hP hUcard hsub
    rw [hq, Equiv.symm_apply_apply]
  · rw [hins]
    exact cyclicPrev_cyclicNext hkQ

/-- Power weight assigned to subpacket `(n, P, q)`: when `n ∉ P` and `P.card = t`, this equals the
stage subpacket power of its unique transmitting user `cyclicPrev (insert n P) n` in its unique
scheduled stage `((qScheduleEquiv K t L hL n P _ _).symm q).1` (and `0` outside that domain). -/
noncomputable def subpacketPowerWeight {K t L : ℕ} (hL : 1 ≤ L) (pUL : ℝ)
    (n : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) : ℝ := by
  classical
  exact
    if h : n ∉ P ∧ P.card = t then
      let U := (qScheduleEquiv K t L hL n P h.1 h.2).symm q
      stageSubpacketPower t L pUL U.1 ⟨n, U.2.2 (Finset.mem_insert_self n P)⟩
        (cyclicPrev (insert n P) n)
    else 0

/-- Definitional expansion of `subpacketPowerWeight`. -/
theorem subpacketPowerWeight_def {K t L : ℕ} (hL : 1 ≤ L) (pUL : ℝ)
    (n : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) :
    subpacketPowerWeight hL pUL n P q =
      if h : n ∉ P ∧ P.card = t then
        let U := (qScheduleEquiv K t L hL n P h.1 h.2).symm q
        stageSubpacketPower t L pUL U.1 ⟨n, U.2.2 (Finset.mem_insert_self n P)⟩
          (cyclicPrev (insert n P) n)
      else 0 := by
  rfl

/-- Nonnegativity of `subpacketPowerWeight` when `0 ≤ pUL`. -/
theorem subpacketPowerWeight_nonneg {K t L : ℕ} (hL : 1 ≤ L) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    (n : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) :
    0 ≤ subpacketPowerWeight hL pUL n P q := by
  rw [subpacketPowerWeight_def]
  split_ifs with h
  · exact stageSubpacketPower_nonneg hpUL _ _ _
  · exact le_rfl

/-- On any stage `U` of size `t + L`, `(t + 1)`-subset `Q ⊆ U`, and user `k ∈ Q`, the scheduled
subpacket `(cyclicNext Q k, Q \ {cyclicNext Q k}, qSchedule ... U)` has `subpacketPowerWeight`
equal to `stageSubpacketPower t L pUL U hU k`. -/
theorem subpacketPowerWeight_ulSubpacketTerm {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (pUL : ℝ) {U Q : Finset (Fin K)} (hU : U.Nonempty) {k : Fin K}
    (hUcard : U.card = t + L) (hQU : Q ⊆ U) (hQcard : Q.card = t + 1) (hkQ : k ∈ Q) :
    subpacketPowerWeight hL pUL (cyclicNext Q k) (Q.erase (cyclicNext Q k))
      (qSchedule K t L hL hKL (cyclicNext Q k) (Q.erase (cyclicNext Q k)) U) =
      stageSubpacketPower t L pUL U hU k := by
  let n := cyclicNext Q k
  let P := Q.erase n
  have hnP : n ∉ P := Finset.notMem_erase n Q
  have hP : P.card = t := card_erase_cyclicNext hQcard hkQ
  have hsched := scheduledStageAndUser_ulSubpacketTerm hL hKL hUcard hQU hQcard hkQ
  rw [subpacketPowerWeight_def, dite_eq_left ⟨hnP, hP⟩]
  dsimp only
  have hUeq : ((qScheduleEquiv K t L hL n P hnP hP).symm (qSchedule K t L hL hKL n P U)).1 = U :=
    hsched.2.1
  have hkeq : cyclicPrev (insert n P) n = k := hsched.2.2
  have hmin :
      ((qScheduleEquiv K t L hL n P hnP hP).symm (qSchedule K t L hL hKL n P U)).1.min'
          ⟨n, ((qScheduleEquiv K t L hL n P hnP hP).symm
            (qSchedule K t L hL hKL n P U)).2.2 (Finset.mem_insert_self n P)⟩ =
        U.min' hU := by
    congr 1
  by_cases hkMin : k = U.min' hU
  · have hMinL :
        cyclicPrev (insert n P) n =
          ((qScheduleEquiv K t L hL n P hnP hP).symm (qSchedule K t L hL hKL n P U)).1.min'
            ⟨n, ((qScheduleEquiv K t L hL n P hnP hP).symm
              (qSchedule K t L hL hKL n P U)).2.2 (Finset.mem_insert_self n P)⟩ :=
      hkeq.trans (hkMin.trans hmin.symm)
    rw [stageSubpacketPower_of_eq_min' hMinL, stageSubpacketPower_of_eq_min' hkMin]
  · have hMinL :
        cyclicPrev (insert n P) n ≠
          ((qScheduleEquiv K t L hL n P hnP hP).symm (qSchedule K t L hL hKL n P U)).1.min'
            ⟨n, ((qScheduleEquiv K t L hL n P hnP hP).symm
              (qSchedule K t L hL hKL n P U)).2.2 (Finset.mem_insert_self n P)⟩ := fun h ↦
      hkMin (hkeq.symm.trans (h.trans hmin))
    rw [stageSubpacketPower_of_ne_min' hMinL, stageSubpacketPower_of_ne_min' hkMin]

end SubpacketScheduleWeight

/-! ### 3. Zero-mean unit-energy constellations and i.i.d. subpacket encoding -/

section ConstellationAndEncoding

/-- A modulation map `c₀ : α → ℂ` on a finite alphabet `α` has zero mean and unit average energy
under the uniform distribution on `α`. -/
def IsZeroMeanUnitEnergyConstellation {α : Type*} [Fintype α] (c₀ : α → ℂ) : Prop :=
  (∑ a : α, c₀ a = 0) ∧ (∑ a : α, ‖c₀ a‖ ^ 2) / (Fintype.card α : ℝ) = 1

/-- Definitional expansion of `IsZeroMeanUnitEnergyConstellation`. -/
theorem isZeroMeanUnitEnergyConstellation_def {α : Type*} [Fintype α] (c₀ : α → ℂ) :
    IsZeroMeanUnitEnergyConstellation c₀ =
      ((∑ a : α, c₀ a = 0) ∧ (∑ a : α, ‖c₀ a‖ ^ 2) / (Fintype.card α : ℝ) = 1) := by
  rfl

/-- Logical equivalence for `IsZeroMeanUnitEnergyConstellation`. -/
@[simp, grind =]
theorem isZeroMeanUnitEnergyConstellation_iff {α : Type*} [Fintype α] {c₀ : α → ℂ} :
    IsZeroMeanUnitEnergyConstellation c₀ ↔
      (∑ a : α, c₀ a = 0) ∧ (∑ a : α, ‖c₀ a‖ ^ 2) / (Fintype.card α : ℝ) = 1 := by
  rfl

/-- Unnormalized symmetric PAM coordinate `2 * m - (2 ^ f - 1)` on `Fin (2 ^ f)`. -/
private def pamRaw (f : ℕ) (m : Fin (2 ^ f)) : ℝ :=
  2 * (m.1 : ℝ) - (((2 ^ f : ℕ) : ℝ) - 1)

private lemma pamRaw_rev (f : ℕ) (m : Fin (2 ^ f)) :
    pamRaw f m.rev = -pamRaw f m := by
  have hm : m.1 + 1 ≤ 2 ^ f := m.2
  have hrev : ((m.rev.1 : ℕ) : ℝ) = ((2 ^ f : ℕ) : ℝ) - ((m.1 : ℝ) + 1) := by
    rw [Fin.val_rev, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
  simp only [pamRaw, hrev]
  ring

private lemma sum_pamRaw_eq_zero (f : ℕ) :
    ∑ m : Fin (2 ^ f), pamRaw f m = 0 := by
  have hrev :
      ∑ m : Fin (2 ^ f), pamRaw f m = ∑ m : Fin (2 ^ f), pamRaw f (Fin.revPerm m) :=
    (Equiv.sum_comp Fin.revPerm (pamRaw f)).symm
  have hneg : ∑ m : Fin (2 ^ f), pamRaw f (Fin.revPerm m) = -∑ m : Fin (2 ^ f), pamRaw f m := by
    simp only [Fin.revPerm_apply, pamRaw_rev, Finset.sum_neg_distrib]
  linarith

private lemma sum_sq_pamRaw_pos {f : ℕ} (hf : 1 ≤ f) :
    0 < ∑ m : Fin (2 ^ f), pamRaw f m ^ 2 := by
  let m₀ : Fin (2 ^ f) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
  have hpow : (2 : ℝ) ≤ ((2 ^ f : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hf
  have hm₀ : pamRaw f m₀ < 0 := by
    simp only [pamRaw, m₀, Nat.cast_zero, mul_zero]
    linarith
  have hsq : 0 < pamRaw f m₀ ^ 2 := sq_pos_of_ne_zero (ne_of_lt hm₀)
  exact lt_of_lt_of_le hsq
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg (pamRaw f m)) (Finset.mem_univ m₀))

/-- Canonical `2 ^ f`-PAM constellation on `Fin f → ZMod 2`, normalized to unit average energy. -/
noncomputable def binaryPamConstellation (f : ℕ) (w : Fin f → ZMod 2) : ℂ :=
  let hcard : Fintype.card (Fin f → ZMod 2) = 2 ^ f := by simp
  let e : (Fin f → ZMod 2) ≃ Fin (2 ^ f) := Fintype.equivFinOfCardEq hcard
  let avgSq : ℝ := (∑ m : Fin (2 ^ f), pamRaw f m ^ 2) / ((2 ^ f : ℕ) : ℝ)
  ((pamRaw f (e w) / Real.sqrt avgSq : ℝ) : ℂ)

/-- Definitional expansion of `binaryPamConstellation` in terms of `Fintype.equivFinOfCardEq`. -/
theorem binaryPamConstellation_def (f : ℕ) (w : Fin f → ZMod 2) :
    binaryPamConstellation f w =
      let hcard : Fintype.card (Fin f → ZMod 2) = 2 ^ f := by simp
      let e : (Fin f → ZMod 2) ≃ Fin (2 ^ f) := Fintype.equivFinOfCardEq hcard
      let avgSq : ℝ :=
        (∑ m : Fin (2 ^ f), (2 * (m.1 : ℝ) - (((2 ^ f : ℕ) : ℝ) - 1)) ^ 2) /
          ((2 ^ f : ℕ) : ℝ)
      (((2 * ((e w).1 : ℝ) - (((2 ^ f : ℕ) : ℝ) - 1)) / Real.sqrt avgSq : ℝ) : ℂ) := by
  rfl

/-- For every `1 ≤ f`, `binaryPamConstellation f` is injective on `Fin f → ZMod 2`. -/
theorem binaryPamConstellation_injective {f : ℕ} (hf : 1 ≤ f) :
    Function.Injective (binaryPamConstellation f) := by
  intro w₁ w₂ hEq
  let hcard : Fintype.card (Fin f → ZMod 2) = 2 ^ f := by simp
  let e : (Fin f → ZMod 2) ≃ Fin (2 ^ f) := Fintype.equivFinOfCardEq hcard
  let avgSq : ℝ := (∑ m : Fin (2 ^ f), pamRaw f m ^ 2) / ((2 ^ f : ℕ) : ℝ)
  have h2pos : (0 : ℝ) < ((2 ^ f : ℕ) : ℝ) := by positivity
  have havg_pos : 0 < avgSq := div_pos (sum_sq_pamRaw_pos hf) h2pos
  have hsqrt_ne : Real.sqrt avgSq ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr havg_pos)
  have hreal : pamRaw f (e w₁) / Real.sqrt avgSq = pamRaw f (e w₂) / Real.sqrt avgSq :=
    Complex.ofReal_injective hEq
  have hpam : pamRaw f (e w₁) = pamRaw f (e w₂) :=
    (div_left_inj₀ hsqrt_ne).mp hreal
  have hvalR : ((e w₁).1 : ℝ) = ((e w₂).1 : ℝ) := by
    simp only [pamRaw] at hpam
    linarith
  exact e.injective (Fin.ext (Nat.cast_inj.mp hvalR))

/-- For every `1 ≤ f`, `binaryPamConstellation f` is a zero-mean, unit-energy constellation on
`Fin f → ZMod 2`. -/
theorem isZeroMeanUnitEnergyConstellation_binaryPamConstellation {f : ℕ} (hf : 1 ≤ f) :
    IsZeroMeanUnitEnergyConstellation (binaryPamConstellation f) := by
  let hcard : Fintype.card (Fin f → ZMod 2) = 2 ^ f := by simp
  let e : (Fin f → ZMod 2) ≃ Fin (2 ^ f) := Fintype.equivFinOfCardEq hcard
  let avgSq : ℝ := (∑ m : Fin (2 ^ f), pamRaw f m ^ 2) / ((2 ^ f : ℕ) : ℝ)
  have h2pos : (0 : ℝ) < ((2 ^ f : ℕ) : ℝ) := by positivity
  have havg_pos : 0 < avgSq := div_pos (sum_sq_pamRaw_pos hf) h2pos
  rw [isZeroMeanUnitEnergyConstellation_iff]
  constructor
  · change ∑ w : Fin f → ZMod 2, ((pamRaw f (e w) / Real.sqrt avgSq : ℝ) : ℂ) = 0
    rw [Equiv.sum_comp e (fun m ↦ ((pamRaw f m / Real.sqrt avgSq : ℝ) : ℂ)),
      ← Complex.ofReal_sum, ← Finset.sum_div, sum_pamRaw_eq_zero, zero_div, Complex.ofReal_zero]
  · have hsum :
        ∑ w : Fin f → ZMod 2, ‖binaryPamConstellation f w‖ ^ 2 =
          ∑ m : Fin (2 ^ f), pamRaw f m ^ 2 / avgSq := by
      have hterm :
          (fun w : Fin f → ZMod 2 ↦ ‖binaryPamConstellation f w‖ ^ 2) =
            fun w ↦ ‖((pamRaw f (e w) / Real.sqrt avgSq : ℝ) : ℂ)‖ ^ 2 := rfl
      rw [hterm, Equiv.sum_comp e (fun m ↦ ‖((pamRaw f m / Real.sqrt avgSq : ℝ) : ℂ)‖ ^ 2)]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt (le_of_lt havg_pos)]
    rw [hsum, ← Finset.sum_div, hcard, div_right_comm, div_self (ne_of_gt havg_pos)]

/-- Power-allocated subpacket encoding `S(W^n_{P, q})(ω)` scaling unit-energy modulated symbols
`c₀ (W (n, ⟨P, hP⟩, q) ω)` by `√(subpacketPowerWeight hL pUL n P q)` when `P.card = t`. -/
noncomputable def powerAllocatedEnc {K t L : ℕ} {Ω α : Type*} (hL : 1 ≤ L) (pUL : ℝ)
    (c₀ : α → ℂ) (W : SubpacketIdx K t L → Ω → α) (ω : Ω)
    (n : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) : ℂ :=
  if hP : P.card = t then
    ((Real.sqrt (subpacketPowerWeight hL pUL n P q) : ℝ) : ℂ) * c₀ (W (n, ⟨P, hP⟩, q) ω)
  else 0

/-- Definitional expansion of `powerAllocatedEnc`. -/
theorem powerAllocatedEnc_def {K t L : ℕ} {Ω α : Type*} (hL : 1 ≤ L) (pUL : ℝ)
    (c₀ : α → ℂ) (W : SubpacketIdx K t L → Ω → α) (ω : Ω)
    (n : Fin K) (P : Finset (Fin K)) (q : Fin (numSubpacketsPerPacket K t L)) :
    powerAllocatedEnc hL pUL c₀ W ω n P q =
      if hP : P.card = t then
        ((Real.sqrt (subpacketPowerWeight hL pUL n P q) : ℝ) : ℂ) * c₀ (W (n, ⟨P, hP⟩, q) ω)
      else 0 := by
  rfl

/-- Evaluation of `powerAllocatedEnc` when `P.card = t`. -/
@[simp]
theorem powerAllocatedEnc_of_card_eq {K t L : ℕ} {Ω α : Type*} (hL : 1 ≤ L) (pUL : ℝ)
    (c₀ : α → ℂ) (W : SubpacketIdx K t L → Ω → α) (ω : Ω)
    (n : Fin K) {P : Finset (Fin K)} (hP : P.card = t)
    (q : Fin (numSubpacketsPerPacket K t L)) :
    powerAllocatedEnc hL pUL c₀ W ω n P q =
      ((Real.sqrt (subpacketPowerWeight hL pUL n P q) : ℝ) : ℂ) * c₀ (W (n, ⟨P, hP⟩, q) ω) := by
  rw [powerAllocatedEnc_def, dite_eq_left hP]

end ConstellationAndEncoding

/-! ### 4. Subpacket expectation and pairwise-independent stage signal second moment -/

section SignalMoments

private lemma uniformOn_univ_real_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (a : α) :
    (uniformOn (Set.univ : Set α)).real {a} = (Fintype.card α : ℝ)⁻¹ := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, one_div, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]

private lemma integral_uniformOn_univ_eq {α E : Type*} [Fintype α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : α → E) :
    ∫ a, g a ∂(uniformOn (Set.univ : Set α)) = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, g a := by
  rw [integral_fintype Integrable.of_finite]
  simp only [uniformOn_univ_real_singleton, ← Finset.smul_sum]

private lemma integral_comp_iid_uniformOn {ι Ω α E : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : ι → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ) (idx : ι) (g : α → E) :
    ∫ ω, g (W idx ω) ∂μ = (Fintype.card α : ℝ)⁻¹ • ∑ a : α, g a := by
  rw [← integral_map_of_stronglyMeasurable (hW.measurable idx) StronglyMeasurable.of_discrete,
    hW.map_eq idx, integral_uniformOn_univ_eq]

private lemma integral_scaled_constellation_eq_zero {ι Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {W : ι → Ω → α} {μ : Measure Ω} (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀) (γ : ℂ) (idx : ι) :
    ∫ ω, γ * c₀ (W idx ω) ∂μ = 0 := by
  rw [integral_comp_iid_uniformOn hW idx (fun a ↦ γ * c₀ a), ← Finset.mul_sum,
    (isZeroMeanUnitEnergyConstellation_iff.mp hc₀).1, mul_zero, smul_zero]

private lemma integral_norm_sq_scaled_constellation {ι Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {W : ι → Ω → α} {μ : Measure Ω} (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀) (γ : ℂ) (idx : ι) :
    ∫ ω, ‖γ * c₀ (W idx ω)‖ ^ 2 ∂μ = ‖γ‖ ^ 2 := by
  rw [integral_comp_iid_uniformOn hW idx (fun a ↦ ‖γ * c₀ a‖ ^ 2), smul_eq_mul]
  have hsum : ∑ a : α, ‖γ * c₀ a‖ ^ 2 = (∑ a : α, ‖c₀ a‖ ^ 2) * ‖γ‖ ^ 2 := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_mul, mul_pow, mul_comm]
  rw [hsum, ← mul_assoc, ← div_eq_inv_mul,
    (isZeroMeanUnitEnergyConstellation_iff.mp hc₀).2, one_mul]

private lemma integral_conj_mul_scaled_constellation_of_ne {ι Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {W : ι → Ω → α} {μ : Measure Ω} (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀) (γ₁ γ₂ : ℂ)
    {idx₁ idx₂ : ι} (hne : idx₁ ≠ idx₂) :
    ∫ ω, star (γ₁ * c₀ (W idx₁ ω)) * (γ₂ * c₀ (W idx₂ ω)) ∂μ = 0 := by
  have hind : W idx₁ ⟂ᵢ[μ] W idx₂ := hW.iIndepFun.indepFun hne
  have hprod := hind.integral_fun_comp_mul_comp
    (f := fun a ↦ star (γ₁ * c₀ a)) (g := fun a ↦ γ₂ * c₀ a)
    (hW.measurable idx₁).aemeasurable (hW.measurable idx₂).aemeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable
    StronglyMeasurable.of_discrete.aestronglyMeasurable
  rw [hprod, integral_scaled_constellation_eq_zero hW hc₀ γ₂ idx₂, mul_zero]

private lemma nonempty_of_isZeroMeanUnitEnergyConstellation {α : Type*} [Fintype α]
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀) : Nonempty α := by
  by_contra h
  rw [not_nonempty_iff] at h
  have hcard : Fintype.card α = 0 := Fintype.card_eq_zero
  have h1 := (isZeroMeanUnitEnergyConstellation_iff.mp hc₀).2
  rw [hcard, Nat.cast_zero, div_zero] at h1
  exact zero_ne_one h1

/-- Expected squared norm of `ulSubpacketTerm` under `powerAllocatedEnc`: for any stage `U` of
size `t + L`, `(t + 1)`-subset `Q ⊆ U`, and user `k ∈ Q`, the second moment equals
`stageSubpacketPower t L pUL U hU k`. -/
theorem integral_norm_sq_ulSubpacketTerm {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {U Q : Finset (Fin K)} (hU : U.Nonempty) {k : Fin K}
    (hUcard : U.card = t + L) (hQU : Q ⊆ U) (hQcard : Q.card = t + 1) (hkQ : k ∈ Q) :
    ∫ ω, ‖ulSubpacketTerm hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U Q k‖ ^ 2 ∂μ =
      stageSubpacketPower t L pUL U hU k := by
  have : Nonempty α := nonempty_of_isZeroMeanUnitEnergyConstellation hc₀
  have hP : (Q.erase (cyclicNext Q k)).card = t := card_erase_cyclicNext hQcard hkQ
  have hwt := subpacketPowerWeight_ulSubpacketTerm hL hKL pUL hU hUcard hQU hQcard hkQ
  have hnonneg : 0 ≤ stageSubpacketPower t L pUL U hU k :=
    stageSubpacketPower_nonneg hpUL U hU k
  have hfun :
      (fun ω ↦ ‖ulSubpacketTerm hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U Q k‖ ^ 2) =
        fun ω ↦
          ‖((Real.sqrt (stageSubpacketPower t L pUL U hU k) : ℝ) : ℂ) *
            c₀ (W (cyclicNext Q k, ⟨Q.erase (cyclicNext Q k), hP⟩,
              qSchedule K t L hL hKL (cyclicNext Q k) (Q.erase (cyclicNext Q k)) U) ω)‖ ^ 2 := by
    funext ω
    rw [ulSubpacketTerm_def, powerAllocatedEnc_of_card_eq hL pUL c₀ W ω _ hP, hwt]
  rw [hfun, integral_norm_sq_scaled_constellation hW hc₀, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt hnonneg]

/-- Stage 1 specialization of `integral_norm_sq_ulSubpacketTerm` (`\label{eq: power allocation A}`
verbatim on `U = stageOneUsers K t L hKL`): user `0` (`k = 1` in 1-indexed notation) transmits each
subpacket with expected power `pUL`, while every other active user transmits each subpacket with
expected power `pUL * numTransPerStage t L / powerAllocDenom t L`. -/
theorem integral_norm_sq_ulSubpacketTerm_stageOneUsers {K t L : ℕ} {Ω α : Type*}
    [MeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {Q : Finset (Fin K)} {k : Fin K}
    (hQU : Q ⊆ stageOneUsers K t L hKL) (hQcard : Q.card = t + 1) (hkQ : k ∈ Q) :
    ∫ ω, ‖ulSubpacketTerm hL hKL (powerAllocatedEnc hL pUL c₀ W ω)
        (stageOneUsers K t L hKL) Q k‖ ^ 2 ∂μ =
      if k = ⟨0, by omega⟩ then pUL
      else pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ) := by
  rw [integral_norm_sq_ulSubpacketTerm hL hKL hpUL hc₀ hW (stageOneUsers_nonempty hL hKL)
    (card_stageOneUsers K t L hKL) hQU hQcard hkQ,
    stageSubpacketPower_stageOneUsers hL hKL pUL k]

/-- Subpacket index `(cyclicNext Q_j k, Q_j \ {cyclicNext Q_j k}, qSchedule ... U)` in
`SubpacketIdx K t L` for `Q_j = (insert k S).erase j` when `k ∈ U \ S` and `j ∈ S`. -/
noncomputable def swappedSubpacketIdx {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {U S : Finset (Fin K)} {k : Fin K} (hSU : S ⊆ U) (hScard : S.card = t + 1)
    (hkU : k ∈ U) (hkS : k ∉ S) (j : S) : SubpacketIdx K t L :=
  let Qj := (insert k S).erase j.1
  have hQj := mem_swapped_subset hSU hScard hkU hkS j.2
  (cyclicNext Qj k,
    ⟨Qj.erase (cyclicNext Qj k), card_erase_cyclicNext hQj.2.1 hQj.2.2⟩,
    qSchedule K t L hL hKL (cyclicNext Qj k) (Qj.erase (cyclicNext Qj k)) U)

/-- Definitional expansion of `swappedSubpacketIdx`. -/
theorem swappedSubpacketIdx_def {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {U S : Finset (Fin K)} {k : Fin K} (hSU : S ⊆ U) (hScard : S.card = t + 1)
    (hkU : k ∈ U) (hkS : k ∉ S) (j : S) :
    swappedSubpacketIdx hL hKL hSU hScard hkU hkS j =
      let Qj := (insert k S).erase j.1
      have hQj := mem_swapped_subset hSU hScard hkU hkS j.2
      (cyclicNext Qj k,
        ⟨Qj.erase (cyclicNext Qj k), card_erase_cyclicNext hQj.2.1 hQj.2.2⟩,
        qSchedule K t L hL hKL (cyclicNext Qj k) (Qj.erase (cyclicNext Qj k)) U) := by
  rfl

/-- For `k ∈ U \ S`, the `t + 1` subpacket indices `swappedSubpacketIdx` over `j ∈ S` are pairwise
distinct (`Function.Injective` on `S`). -/
theorem swappedSubpacketIdx_injOn {K t L : ℕ} (hL : 1 ≤ L) (hKL : t + L ≤ K)
    {U S : Finset (Fin K)} {k : Fin K} (hSU : S ⊆ U) (hScard : S.card = t + 1)
    (hkU : k ∈ U) (hkS : k ∉ S) :
    Function.Injective (swappedSubpacketIdx hL hKL hSU hScard hkU hkS) := by
  intro j₁ j₂ hEq
  let Q₁ := (insert k S).erase j₁.1
  let Q₂ := (insert k S).erase j₂.1
  have hQ₁ := mem_swapped_subset hSU hScard hkU hkS j₁.2
  have hQ₂ := mem_swapped_subset hSU hScard hkU hkS j₂.2
  have hn : cyclicNext Q₁ k = cyclicNext Q₂ k := congrArg Prod.fst hEq
  have hP : Q₁.erase (cyclicNext Q₁ k) = Q₂.erase (cyclicNext Q₂ k) :=
    congrArg (fun x ↦ x.2.1.1) hEq
  have hQeq : Q₁ = Q₂ := by
    have h₁ : insert (cyclicNext Q₁ k) (Q₁.erase (cyclicNext Q₁ k)) = Q₁ :=
      insert_cyclicNext_erase hQ₁.2.2
    have h₂ : insert (cyclicNext Q₂ k) (Q₂.erase (cyclicNext Q₂ k)) = Q₂ :=
      insert_cyclicNext_erase hQ₂.2.2
    calc
      Q₁ = insert (cyclicNext Q₁ k) (Q₁.erase (cyclicNext Q₁ k)) := h₁.symm
      _ = insert (cyclicNext Q₁ k) (Q₂.erase (cyclicNext Q₂ k)) := congrArg _ hP
      _ = insert (cyclicNext Q₂ k) (Q₂.erase (cyclicNext Q₂ k)) :=
        congrArg (fun x ↦ insert x (Q₂.erase (cyclicNext Q₂ k))) hn
      _ = Q₂ := h₂
  exact Subtype.ext (swapped_subset_injOn S k j₁.2 j₂.2 hQeq)

private lemma norm_sq_neg_sum_eq_sum_re {ι : Type*} (s : Finset ι) (z : ι → ℂ) :
    ‖-∑ j ∈ s, z j‖ ^ 2 = ∑ i ∈ s, ∑ j ∈ s, (star (z i) * z j).re := by
  rw [norm_neg]
  have hnorm : ∀ w : ℂ, ‖w‖ ^ 2 = (star w * w).re := fun w ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  rw [hnorm, star_sum, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Complex.re_sum]

/-- Pairwise-independent second moment of `ulStageSignal` for an active user `k ∈ U` outside `S`:
because the `t + 1` superposed subpacket indices are pairwise distinct and mean-zero, cross terms
vanish and the expected power equals `(t + 1) * stageSubpacketPower t L pUL U hU k`. -/
theorem integral_norm_sq_ulStageSignal_of_notMem {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {U S : Finset (Fin K)} (hU : U.Nonempty) {k : Fin K}
    (hUcard : U.card = t + L) (hSU : S ⊆ U) (hScard : S.card = t + 1)
    (hkU : k ∈ U) (hkS : k ∉ S) :
    ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ =
      ((t + 1 : ℕ) : ℝ) * stageSubpacketPower t L pUL U hU k := by
  have : Nonempty α := nonempty_of_isZeroMeanUnitEnergyConstellation hc₀
  have : IsProbabilityMeasure μ := hW.isProbabilityMeasure_left
  let γ : ℂ := ((Real.sqrt (stageSubpacketPower t L pUL U hU k) : ℝ) : ℂ)
  let idx : S → SubpacketIdx K t L := swappedSubpacketIdx hL hKL hSU hScard hkU hkS
  have hinj : Function.Injective idx := swappedSubpacketIdx_injOn hL hKL hSU hScard hkU hkS
  let Z : S → Ω → ℂ := fun j ω ↦ γ * c₀ (W (idx j) ω)
  have hterm : ∀ (j : S) (ω : Ω),
      ulSubpacketTerm hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U ((insert k S).erase j.1) k =
        Z j ω := by
    intro j ω
    have hQj := mem_swapped_subset hSU hScard hkU hkS j.2
    have hP : (((insert k S).erase j.1).erase (cyclicNext ((insert k S).erase j.1) k)).card = t :=
      card_erase_cyclicNext hQj.2.1 hQj.2.2
    have hwt := subpacketPowerWeight_ulSubpacketTerm hL hKL pUL hU hUcard hQj.1 hQj.2.1 hQj.2.2
    rw [ulSubpacketTerm_def, powerAllocatedEnc_of_card_eq hL pUL c₀ W ω _ hP, hwt]
    rfl
  have hsig :
      (fun ω ↦ ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2) =
        fun ω ↦ ∑ i : S, ∑ j : S, (star (Z i ω) * Z j ω).re := by
    funext ω
    rw [ulStageSignal_of_mem_of_notMem hkU hkS, ← Finset.sum_attach S, norm_sq_neg_sum_eq_sum_re]
    simp only [hterm, Finset.univ_eq_attach]
  have hintC : ∀ i j : S, Integrable (fun ω ↦ star (Z i ω) * Z j ω) μ := by
    intro i j
    let M : ℝ := ∑ a : α, ‖γ * c₀ a‖
    have hbound : ∀ (s : S) (ω : Ω), ‖Z s ω‖ ≤ M := fun s ω ↦
      Finset.single_le_sum (fun a _ ↦ norm_nonneg (γ * c₀ a)) (Finset.mem_univ (W (idx s) ω))
    have hmeas_i : AEStronglyMeasurable (fun ω ↦ star (Z i ω)) μ :=
      ((StronglyMeasurable.of_discrete (f := fun a ↦ star (γ * c₀ a))).comp_measurable
        (hW.measurable (idx i))).aestronglyMeasurable
    have hmeas_j : AEStronglyMeasurable (Z j) μ :=
      ((StronglyMeasurable.of_discrete (f := fun a ↦ γ * c₀ a)).comp_measurable
        (hW.measurable (idx j))).aestronglyMeasurable
    refine Integrable.of_bound (hmeas_i.mul hmeas_j) (M * M)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (hbound i ω) (hbound j ω) (norm_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hintR : ∀ i j : S, Integrable (fun ω ↦ (star (Z i ω) * Z j ω).re) μ :=
    fun i j ↦ Complex.reCLM.integrable_comp (hintC i j)
  rw [hsig, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hintR i j]
  simp_rw [integral_finsetSum _ fun j _ ↦ hintR _ j]
  have hinner : ∀ i : S,
      (∑ j : S, ∫ ω, (star (Z i ω) * Z j ω).re ∂μ) = stageSubpacketPower t L pUL U hU k := by
    intro i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hdiag : ∫ ω, (star (Z i ω) * Z i ω).re ∂μ = stageSubpacketPower t L pUL U hU k := by
      have hre : (fun ω ↦ (star (Z i ω) * Z i ω).re) = fun ω ↦ ‖Z i ω‖ ^ 2 := by
        funext ω
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hre, integral_norm_sq_scaled_constellation hW hc₀, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt (stageSubpacketPower_nonneg hpUL U hU k)]
    have hoff : ∑ j ∈ Finset.univ.erase i, ∫ ω, (star (Z i ω) * Z j ω).re ∂μ = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hij : idx i ≠ idx j := fun heq ↦
        (Finset.mem_erase.mp hj).1 (hinj heq).symm
      have hre : (∫ ω, (star (Z i ω) * Z j ω).re ∂μ) = (∫ ω, star (Z i ω) * Z j ω ∂μ).re := by
        simpa [Complex.reCLM_apply] using Complex.reCLM.integral_comp_comm (hintC i j)
      rw [hre, integral_conj_mul_scaled_constellation_of_ne hW hc₀ γ γ hij, Complex.zero_re]
    rw [hdiag, hoff, add_zero]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hScard, nsmul_eq_mul]

/-- Expected squared norm of `ulStageSignal` for an active user `k ∈ U` belonging to `S`:
user `k` transmits a single encoded subpacket with expected power
`stageSubpacketPower t L pUL U hU k`. -/
theorem integral_norm_sq_ulStageSignal_of_mem {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {U S : Finset (Fin K)} (hU : U.Nonempty) {k : Fin K}
    (hUcard : U.card = t + L) (hSU : S ⊆ U) (hScard : S.card = t + 1)
    (hkU : k ∈ U) (hkS : k ∈ S) :
    ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ =
      stageSubpacketPower t L pUL U hU k := by
  have hfun :
      (fun ω ↦ ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2) =
        fun ω ↦ ‖ulSubpacketTerm hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 := by
    funext ω
    rw [ulStageSignal_of_mem_of_mem hkU hkS]
  rw [hfun]
  exact integral_norm_sq_ulSubpacketTerm hL hKL hpUL hc₀ hW hU hUcard hSU hScard hkS

end SignalMoments

/-! ### 5. Combinatorial transmission counts, stage energy, and Lemma 1 -/

section StageAndTotalEnergy

/-- Number of stage transmissions `S ∈ stageTransmissions U hU t` containing a non-minimum user
`k ∈ U \ {U.min' hU}` equals `(t + L - 2).choose (t - 1)` when `1 ≤ t` and `U.card = t + L`. -/
theorem card_stageTransmissions_filter_mem {K t L : ℕ} (ht : 1 ≤ t) {U : Finset (Fin K)}
    (hU : U.Nonempty) (hUcard : U.card = t + L) {k : Fin K} (hkU : k ∈ U)
    (hkMin : k ≠ U.min' hU) :
    ((stageTransmissions U hU t).filter fun S ↦ k ∈ S).card = (t + L - 2).choose (t - 1) := by
  let u₀ := U.min' hU
  let U₀ := (U.erase u₀).erase k
  have hkErase : k ∈ U.erase u₀ := Finset.mem_erase.mpr ⟨hkMin, hkU⟩
  have hU₀card : U₀.card = t + L - 2 := by
    rw [Finset.card_erase_of_mem hkErase, Finset.card_erase_of_mem (Finset.min'_mem U hU), hUcard]
    omega
  have hbij :
      ((stageTransmissions U hU t).filter fun S ↦ k ∈ S).card = (U₀.powersetCard (t - 1)).card := by
    refine Finset.card_bij (fun S _ ↦ (S.erase u₀).erase k) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, mem_stageTransmissions] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.erase_subset_erase k (Finset.erase_subset_erase u₀ hS.1.1), ?_⟩
      have hkS_erase : k ∈ S.erase u₀ := Finset.mem_erase.mpr ⟨hkMin, hS.2⟩
      rw [Finset.card_erase_of_mem hkS_erase, Finset.card_erase_of_mem hS.1.2.2, hS.1.2.1]
      rfl
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter, mem_stageTransmissions] at hS₁ hS₂
      have hk₁ : k ∈ S₁.erase u₀ := Finset.mem_erase.mpr ⟨hkMin, hS₁.2⟩
      have hk₂ : k ∈ S₂.erase u₀ := Finset.mem_erase.mpr ⟨hkMin, hS₂.2⟩
      have hEq' : S₁.erase u₀ = S₂.erase u₀ := by
        rw [← Finset.insert_erase hk₁, ← Finset.insert_erase hk₂, hEq]
      rw [← Finset.insert_erase hS₁.1.2.2, ← Finset.insert_erase hS₂.1.2.2, hEq']
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      have hkE : k ∉ E := fun hk ↦ (Finset.mem_erase.mp (hE.1 hk)).1 rfl
      have huE : u₀ ∉ insert k E := by
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hkMin h.symm
        · exact (Finset.mem_erase.mp (Finset.erase_subset k (U.erase u₀) (hE.1 h))).1 rfl
      refine ⟨insert u₀ (insert k E), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_stageTransmissions]
        have hsub : insert u₀ (insert k E) ⊆ U := by
          refine Finset.insert_subset (Finset.min'_mem U hU) (Finset.insert_subset hkU ?_)
          exact hE.1.trans ((Finset.erase_subset k _).trans (Finset.erase_subset u₀ U))
        refine ⟨⟨hsub, ?_, Finset.mem_insert_self u₀ _⟩,
          Finset.mem_insert_of_mem (Finset.mem_insert_self k E)⟩
        rw [Finset.card_insert_of_notMem huE, Finset.card_insert_of_notMem hkE, hE.2]
        omega
      · rw [Finset.erase_insert huE, Finset.erase_insert hkE]
  rw [hbij, Finset.card_powersetCard, hU₀card]

/-- Number of stage transmissions `S ∈ stageTransmissions U hU t` excluding a non-minimum user
`k ∈ U \ {U.min' hU}` equals `(t + L - 2).choose t` when `U.card = t + L`. -/
theorem card_stageTransmissions_filter_notMem {K t L : ℕ} {U : Finset (Fin K)}
    (hU : U.Nonempty) (hUcard : U.card = t + L) {k : Fin K} (hkU : k ∈ U)
    (hkMin : k ≠ U.min' hU) :
    ((stageTransmissions U hU t).filter fun S ↦ k ∉ S).card = (t + L - 2).choose t := by
  let u₀ := U.min' hU
  let U₀ := (U.erase u₀).erase k
  have hkErase : k ∈ U.erase u₀ := Finset.mem_erase.mpr ⟨hkMin, hkU⟩
  have hU₀card : U₀.card = t + L - 2 := by
    rw [Finset.card_erase_of_mem hkErase, Finset.card_erase_of_mem (Finset.min'_mem U hU), hUcard]
    omega
  have hbij :
      ((stageTransmissions U hU t).filter fun S ↦ k ∉ S).card = (U₀.powersetCard t).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase u₀) ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_filter, mem_stageTransmissions] at hS
      rw [Finset.mem_powersetCard]
      refine ⟨?_, by rw [Finset.card_erase_of_mem hS.1.2.2, hS.1.2.1]; rfl⟩
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨fun hxk ↦ hS.2 (hxk ▸ hx'.2),
        Finset.mem_erase.mpr ⟨hx'.1, hS.1.1 hx'.2⟩⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      rw [Finset.mem_filter, mem_stageTransmissions] at hS₁ hS₂
      rw [← Finset.insert_erase hS₁.1.2.2, ← Finset.insert_erase hS₂.1.2.2, hEq]
    · intro E hE
      rw [Finset.mem_powersetCard] at hE
      have hkE : k ∉ E := fun hk ↦ (Finset.mem_erase.mp (hE.1 hk)).1 rfl
      have huE : u₀ ∉ E := fun hu ↦
        (Finset.mem_erase.mp (Finset.erase_subset k (U.erase u₀) (hE.1 hu))).1 rfl
      refine ⟨insert u₀ E, ?_, Finset.erase_insert huE⟩
      rw [Finset.mem_filter, mem_stageTransmissions]
      refine ⟨⟨Finset.insert_subset (Finset.min'_mem U hU)
          (hE.1.trans ((Finset.erase_subset k _).trans (Finset.erase_subset u₀ U))),
          by rw [Finset.card_insert_of_notMem huE, hE.2],
          Finset.mem_insert_self u₀ E⟩, ?_⟩
      rw [Finset.mem_insert]
      rintro (h | h)
      · exact hkMin h
      · exact hkE h
  rw [hbij, Finset.card_powersetCard, hU₀card]

/-- Expected energy consumed by user `k` during stage `U` across all
`S ∈ stageTransmissions U hU t`. -/
noncomputable def stageUserEnergy {K t L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (μ : Measure Ω) (enc : Ω → Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (k : Fin K) : ℝ :=
  ∑ S ∈ stageTransmissions U hU t, ∫ ω, ‖ulStageSignal hL hKL (enc ω) U S k‖ ^ 2 ∂μ

/-- Definitional expansion of `stageUserEnergy`. -/
theorem stageUserEnergy_def {K t L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (μ : Measure Ω) (enc : Ω → Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (U : Finset (Fin K)) (hU : U.Nonempty) (k : Fin K) :
    stageUserEnergy hL hKL μ enc U hU k =
      ∑ S ∈ stageTransmissions U hU t, ∫ ω, ‖ulStageSignal hL hKL (enc ω) U S k‖ ^ 2 ∂μ := by
  rfl

/-- An inactive user `k ∉ U` consumes zero energy in stage `U`. -/
theorem stageUserEnergy_of_notMem {K t L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (μ : Measure Ω) (enc : Ω → Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    {U : Finset (Fin K)} (hU : U.Nonempty) {k : Fin K} (hkU : k ∉ U) :
    stageUserEnergy hL hKL μ enc U hU k = 0 := by
  rw [stageUserEnergy_def]
  refine Finset.sum_eq_zero fun S _ ↦ ?_
  have hfun : (fun ω ↦ ‖ulStageSignal hL hKL (enc ω) U S k‖ ^ 2) = fun _ ↦ (0 : ℝ) := by
    funext ω
    rw [ulStageSignal_of_notMem hkU, norm_zero, sq, mul_zero]
  rw [hfun, integral_zero]

/-- Stage energy of the minimum user `k = U.min' hU` equals `pUL * numTransPerStage t L`. -/
theorem stageUserEnergy_of_eq_min' {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {U : Finset (Fin K)} (hU : U.Nonempty) (hUcard : U.card = t + L)
    {k : Fin K} (hkMin : k = U.min' hU) :
    stageUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) U hU k =
      pUL * (numTransPerStage t L : ℝ) := by
  have hkU : k ∈ U := hkMin ▸ Finset.min'_mem U hU
  rw [stageUserEnergy_def]
  have hsum :
      (∑ S ∈ stageTransmissions U hU t,
          ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ) =
        ∑ _ ∈ stageTransmissions U hU t, pUL := by
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hS' := mem_stageTransmissions.mp hS
    have hkS : k ∈ S := hkMin ▸ hS'.2.2
    rw [integral_norm_sq_ulStageSignal_of_mem hL hKL hpUL hc₀ hW hU hUcard hS'.1 hS'.2.1 hkU hkS,
      stageSubpacketPower_of_eq_min' hkMin]
  rw [hsum, Finset.sum_const, card_stageTransmissions hU hUcard, nsmul_eq_mul, mul_comm]

/-- Stage energy of any active non-minimum user `k ∈ U \ {U.min' hU}` equals
`pUL * numTransPerStage t L` when `1 ≤ t`. -/
theorem stageUserEnergy_of_ne_min' {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {U : Finset (Fin K)} (hU : U.Nonempty) (hUcard : U.card = t + L)
    {k : Fin K} (hkU : k ∈ U) (hkMin : k ≠ U.min' hU) :
    stageUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) U hU k =
      pUL * (numTransPerStage t L : ℝ) := by
  have : Nonempty α := nonempty_of_isZeroMeanUnitEnergyConstellation hc₀
  have hdenom0 : (powerAllocDenom t L : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (ne_of_gt (powerAllocDenom_pos ht hL))
  rw [stageUserEnergy_def, ← Finset.sum_filter_add_sum_filter_not (stageTransmissions U hU t)
    (fun S ↦ k ∈ S)]
  have hmem :
      (∑ S ∈ (stageTransmissions U hU t).filter (fun S ↦ k ∈ S),
          ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ) =
        ((t + L - 2).choose (t - 1) : ℝ) *
          (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)) := by
    have hconst :
        (∑ S ∈ (stageTransmissions U hU t).filter (fun S ↦ k ∈ S),
            ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ) =
          ∑ _ ∈ (stageTransmissions U hU t).filter (fun S ↦ k ∈ S),
            (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hS' := Finset.mem_filter.mp hS
      have hST := mem_stageTransmissions.mp hS'.1
      rw [integral_norm_sq_ulStageSignal_of_mem hL hKL hpUL hc₀ hW hU hUcard hST.1 hST.2.1 hkU
        hS'.2, stageSubpacketPower_of_ne_min' hkMin]
    rw [hconst, Finset.sum_const,
      card_stageTransmissions_filter_mem ht hU hUcard hkU hkMin, nsmul_eq_mul]
  have hnot :
      (∑ S ∈ (stageTransmissions U hU t).filter (fun S ↦ k ∉ S),
          ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ) =
        ((t + L - 2).choose t : ℝ) *
          (((t + 1 : ℕ) : ℝ) *
            (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ))) := by
    have hconst :
        (∑ S ∈ (stageTransmissions U hU t).filter (fun S ↦ k ∉ S),
            ∫ ω, ‖ulStageSignal hL hKL (powerAllocatedEnc hL pUL c₀ W ω) U S k‖ ^ 2 ∂μ) =
          ∑ _ ∈ (stageTransmissions U hU t).filter (fun S ↦ k ∉ S),
            (((t + 1 : ℕ) : ℝ) *
              (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ))) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hS' := Finset.mem_filter.mp hS
      have hST := mem_stageTransmissions.mp hS'.1
      rw [integral_norm_sq_ulStageSignal_of_notMem hL hKL hpUL hc₀ hW hU hUcard hST.1 hST.2.1
        hkU hS'.2, stageSubpacketPower_of_ne_min' hkMin]
    rw [hconst, Finset.sum_const,
      card_stageTransmissions_filter_notMem hU hUcard hkU hkMin, nsmul_eq_mul]
  rw [hmem, hnot]
  have hcast :
      ((t + L - 2).choose (t - 1) : ℝ) + ((t + L - 2).choose t : ℝ) * ((t + 1 : ℕ) : ℝ) =
        (powerAllocDenom t L : ℝ) := by
    rw [powerAllocDenom_def]
    push_cast
    ring
  calc
    ((t + L - 2).choose (t - 1) : ℝ) *
          (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)) +
        ((t + L - 2).choose t : ℝ) *
          (((t + 1 : ℕ) : ℝ) *
            (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)))
      = (((t + L - 2).choose (t - 1) : ℝ) +
          ((t + L - 2).choose t : ℝ) * ((t + 1 : ℕ) : ℝ)) *
          (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)) := by ring
    _ = (powerAllocDenom t L : ℝ) *
          (pUL * (numTransPerStage t L : ℝ) / (powerAllocDenom t L : ℝ)) := by rw [hcast]
    _ = pUL * (numTransPerStage t L : ℝ) := mul_div_cancel₀ _ hdenom0

/-- Every active user `k ∈ U` consumes the same total energy `pUL * numTransPerStage t L` in
stage `U`. -/
theorem stageUserEnergy_of_mem {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ)
    {U : Finset (Fin K)} (hU : U.Nonempty) (hUcard : U.card = t + L)
    {k : Fin K} (hkU : k ∈ U) :
    stageUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) U hU k =
      pUL * (numTransPerStage t L : ℝ) := by
  by_cases hkMin : k = U.min' hU
  · exact stageUserEnergy_of_eq_min' hL hKL hpUL hc₀ hW hU hUcard hkMin
  · exact stageUserEnergy_of_ne_min' ht hL hKL hpUL hc₀ hW hU hUcard hkU hkMin

/-- Each user `k : Fin K` participates in `(K - 1).choose (t + L - 1)` stages of `allStages K t L`
when `1 ≤ L`. -/
theorem card_allStages_filter_mem {K t L : ℕ} (hL : 1 ≤ L) (k : Fin K) :
    ((allStages K t L).filter fun U ↦ k ∈ U).card = (K - 1).choose (t + L - 1) := by
  have heq : allStages K t L = packetSubsets K (t + L) := by
    rw [allStages_def, packetSubsets_def]
  rw [heq]
  exact card_packets_containing_user (by omega) k

/-- Total expected uplink energy `E_k` consumed by user `k` across all stages `U ∈ allStages K t L`
and all `S ∈ stageTransmissions U hU t`. -/
noncomputable def totalUlUserEnergy {K t L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (μ : Measure Ω) (enc : Ω → Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (k : Fin K) : ℝ :=
  ∑ U ∈ (allStages K t L).attach,
    stageUserEnergy hL hKL μ enc U.1 (nonempty_of_mem_allStages hL U.2) k

/-- Definitional expansion of `totalUlUserEnergy`. -/
theorem totalUlUserEnergy_def {K t L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (μ : Measure Ω) (enc : Ω → Fin K → Finset (Fin K) → Fin (numSubpacketsPerPacket K t L) → ℂ)
    (k : Fin K) :
    totalUlUserEnergy hL hKL μ enc k =
      ∑ U ∈ (allStages K t L).attach,
        stageUserEnergy hL hKL μ enc U.1 (nonempty_of_mem_allStages hL U.2) k := by
  rfl

/-- Lemma 1: under the subpacket power allocation
`powerAllocatedEnc`, every user `k : Fin K` consumes total uplink energy
`pUL * numTransPerStage t L * (K - 1).choose (t + L - 1)`. -/
theorem totalUlUserEnergy_eq {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ) (k : Fin K) :
    totalUlUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) k =
      pUL * (numTransPerStage t L : ℝ) * ((K - 1).choose (t + L - 1) : ℝ) := by
  rw [totalUlUserEnergy_def]
  have hsplit := Finset.sum_filter_add_sum_filter_not (allStages K t L).attach
    (fun U ↦ k ∈ U.1) (f := fun U ↦
      stageUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) U.1
        (nonempty_of_mem_allStages hL U.2) k)
  rw [← hsplit]
  have hnot :
      (∑ U ∈ (allStages K t L).attach.filter (fun U ↦ k ∉ U.1),
          stageUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) U.1
            (nonempty_of_mem_allStages hL U.2) k) = 0 :=
    Finset.sum_eq_zero fun U hU ↦
      stageUserEnergy_of_notMem hL hKL μ _ _ (Finset.mem_filter.mp hU).2
  have hmem_term :
      (∑ U ∈ (allStages K t L).attach.filter (fun U ↦ k ∈ U.1),
          stageUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) U.1
            (nonempty_of_mem_allStages hL U.2) k) =
        ∑ _ ∈ (allStages K t L).attach.filter (fun U ↦ k ∈ U.1),
          (pUL * (numTransPerStage t L : ℝ)) := by
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    exact stageUserEnergy_of_mem ht hL hKL hpUL hc₀ hW _ (mem_allStages.mp U.2)
      (Finset.mem_filter.mp hU).2
  have hcard :
      ((allStages K t L).attach.filter (fun U ↦ k ∈ U.1)).card =
        ((allStages K t L).filter (fun U ↦ k ∈ U)).card := by
    refine Finset.card_bij (fun U _ ↦ U.1) ?_ ?_ ?_
    · intro U hU
      have hU' := Finset.mem_filter.mp hU
      exact Finset.mem_filter.mpr ⟨U.2, hU'.2⟩
    · intro U₁ _ U₂ _ hEq
      exact Subtype.ext hEq
    · intro U hU
      have hU' := Finset.mem_filter.mp hU
      exact ⟨⟨U, hU'.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hU'.2⟩, rfl⟩
  rw [hnot, add_zero, hmem_term, Finset.sum_const, hcard, card_allStages_filter_mem hL k,
    nsmul_eq_mul]
  ring

/-- Equal total uplink energy across all users: `E_k₁ = E_k₂` for all `k₁, k₂ : Fin K`. -/
theorem totalUlUserEnergy_eq_totalUlUserEnergy {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ) (k₁ k₂ : Fin K) :
    totalUlUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) k₁ =
      totalUlUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) k₂ := by
  rw [totalUlUserEnergy_eq ht hL hKL hpUL hc₀ hW k₁,
    totalUlUserEnergy_eq ht hL hKL hpUL hc₀ hW k₂]

/-- Average per-transmission transmit power `E_k / N_UL` equals `(t + L) * pUL / K`
(`SysModel-MJ.tex`, line 61). -/
theorem totalUlUserEnergy_div_totalTransmissions {K t L : ℕ} {Ω α : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    {c₀ : α → ℂ} (hc₀ : IsZeroMeanUnitEnergyConstellation c₀)
    {W : SubpacketIdx K t L → Ω → α} {μ : Measure Ω}
    (hW : IsIIDSample W (uniformOn Set.univ) μ) (k : Fin K) :
    totalUlUserEnergy hL hKL μ (powerAllocatedEnc hL pUL c₀ W) k /
        (totalTransmissions K t L : ℝ) =
      ((t + L : ℕ) : ℝ) * pUL / (K : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN0 : (totalTransmissions K t L : ℝ) ≠ 0 := by
    rw [totalTransmissions_def, numStages_def, numTransPerStage_def]
    exact Nat.cast_ne_zero.mpr (ne_of_gt (Nat.mul_pos (Nat.choose_pos hKL) (Nat.choose_pos
      (by omega))))
  have hmul :
      (K : ℝ) * ((K - 1).choose (t + L - 1) : ℝ) =
        ((t + L : ℕ) : ℝ) * (K.choose (t + L) : ℝ) := by
    exact_mod_cast mul_choose_sub_eq (by omega) hKL
  rw [totalUlUserEnergy_eq ht hL hKL hpUL hc₀ hW k, div_eq_div_iff hN0 hK0,
    totalTransmissions_def, numStages_def]
  push_cast
  calc
    pUL * (numTransPerStage t L : ℝ) * ((K - 1).choose (t + L - 1) : ℝ) * (K : ℝ)
      = pUL * (numTransPerStage t L : ℝ) * ((K : ℝ) * ((K - 1).choose (t + L - 1) : ℝ)) := by
        ring
    _ = pUL * (numTransPerStage t L : ℝ) * (((t + L : ℕ) : ℝ) * (K.choose (t + L) : ℝ)) := by
        rw [hmul]
    _ = ((t : ℝ) + (L : ℝ)) * pUL * ((K.choose (t + L) : ℝ) * (numTransPerStage t L : ℝ)) := by
        push_cast
        ring

end StageAndTotalEnergy

/-! ### 6. Canonical finite probability space realization and Appendix D (`K = 5, t = 2, L = 3`) -/

section CanonicalAndExample

/-- Canonical product sample space `SubpacketIdx K t L → (Fin f → ZMod 2)` realizing uniformly
i.i.d. `f`-bit subpackets. -/
abbrev CanonicalSubpacketSpace (K t L f : ℕ) : Type :=
  SubpacketIdx K t L → (Fin f → ZMod 2)

/-- Product probability measure `Measure.infinitePi` of uniform `f`-bit vectors on
`CanonicalSubpacketSpace K t L f`. -/
noncomputable def canonicalSubpacketMeasure (K t L f : ℕ) :
    Measure (CanonicalSubpacketSpace K t L f) :=
  Measure.infinitePi
    (Function.const (SubpacketIdx K t L) (uniformOn (Set.univ : Set (Fin f → ZMod 2))))

/-- Definitional expansion of `canonicalSubpacketMeasure`. -/
theorem canonicalSubpacketMeasure_def (K t L f : ℕ) :
    canonicalSubpacketMeasure K t L f =
      Measure.infinitePi
        (Function.const (SubpacketIdx K t L) (uniformOn (Set.univ : Set (Fin f → ZMod 2)))) := by
  rfl

/-- Coordinate projection random variable extracting subpacket `idx` from
`CanonicalSubpacketSpace K t L f`. -/
def canonicalSubpacketRV (K t L f : ℕ) (idx : SubpacketIdx K t L)
    (ω : CanonicalSubpacketSpace K t L f) : Fin f → ZMod 2 :=
  ω idx

/-- Definitional expansion of `canonicalSubpacketRV`. -/
theorem canonicalSubpacketRV_def (K t L f : ℕ) (idx : SubpacketIdx K t L)
    (ω : CanonicalSubpacketSpace K t L f) :
    canonicalSubpacketRV K t L f idx ω = ω idx := by
  rfl

/-- The coordinate projections `canonicalSubpacketRV K t L f` form a genuine `IsIIDSample`
uniformly distributed on `Fin f → ZMod 2` under `canonicalSubpacketMeasure K t L f`. -/
theorem isIIDSample_canonicalSubpacketRV (K t L f : ℕ) :
    IsIIDSample (canonicalSubpacketRV K t L f) (uniformOn (Set.univ : Set (Fin f → ZMod 2)))
      (canonicalSubpacketMeasure K t L f) := by
  let ν : Measure (Fin f → ZMod 2) := uniformOn Set.univ
  have : IsProbabilityMeasure ν :=
    ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
  exact isIIDSample_eval_infinitePi (ι := SubpacketIdx K t L) ν

/-- Joint intended-domain realization of Lemma 1 on the canonical `f`-bit binary PAM system
(`1 ≤ f`, `1 ≤ t`, `1 ≤ L`, `t + L ≤ K`, `0 ≤ pUL`). -/
theorem totalUlUserEnergy_canonical_eq {K t L f : ℕ} (ht : 1 ≤ t) (hL : 1 ≤ L) (hKL : t + L ≤ K)
    (hf : 1 ≤ f) {pUL : ℝ} (hpUL : 0 ≤ pUL) (k : Fin K) :
    totalUlUserEnergy hL hKL (canonicalSubpacketMeasure K t L f)
        (powerAllocatedEnc hL pUL (binaryPamConstellation f) (canonicalSubpacketRV K t L f)) k =
      pUL * (numTransPerStage t L : ℝ) * ((K - 1).choose (t + L - 1) : ℝ) :=
  totalUlUserEnergy_eq ht hL hKL hpUL (isZeroMeanUnitEnergyConstellation_binaryPamConstellation hf)
    (isIIDSample_canonicalSubpacketRV K t L f) k

/-- Appendix D specialization (`K = 5, t = 2, L = 3`): subpacket power allocation equals `pUL`
for user `0` (`k = 1` in 1-indexed notation) and `pUL / 2` for all other users. -/
theorem stageSubpacketPower_example_5_2_3 (pUL : ℝ) (k : Fin 5) :
    stageSubpacketPower 2 3 pUL (stageOneUsers 5 2 3 le_rfl)
        (stageOneUsers_nonempty (K := 5) (t := 2) (L := 3) (by decide) le_rfl) k =
      if k = 0 then pUL else pUL / 2 := by
  rw [stageSubpacketPower_stageOneUsers (K := 5) (t := 2) (L := 3) (by decide) le_rfl]
  have hnum : (numTransPerStage 2 3 : ℝ) = 6 := by rw [numTransPerStage_def]; norm_num [Nat.choose]
  have hden : (powerAllocDenom 2 3 : ℝ) = 12 := by rw [powerAllocDenom_def]; norm_num [Nat.choose]
  have h0 : (⟨0, by omega⟩ : Fin 5) = 0 := rfl
  rw [h0, hnum, hden]
  split_ifs
  · rfl
  · ring

/-- Appendix D specialization (`K = 5, t = 2, L = 3`): second moment of `ulSubpacketTerm` equals
`pUL` for user `0` and `pUL / 2` for every other user on the canonical `f`-bit PAM system. -/
theorem integral_norm_sq_ulSubpacketTerm_example_5_2_3 {f : ℕ} (hf : 1 ≤ f) {pUL : ℝ}
    (hpUL : 0 ≤ pUL) {Q : Finset (Fin 5)} {k : Fin 5}
    (hQU : Q ⊆ stageOneUsers 5 2 3 le_rfl) (hQcard : Q.card = 3) (hkQ : k ∈ Q) :
    ∫ ω, ‖ulSubpacketTerm (K := 5) (t := 2) (L := 3) (by decide) le_rfl
        (powerAllocatedEnc (by decide) pUL (binaryPamConstellation f)
          (canonicalSubpacketRV 5 2 3 f) ω)
        (stageOneUsers 5 2 3 le_rfl) Q k‖ ^ 2 ∂(canonicalSubpacketMeasure 5 2 3 f) =
      if k = 0 then pUL else pUL / 2 := by
  rw [integral_norm_sq_ulSubpacketTerm (by decide) le_rfl hpUL
      (isZeroMeanUnitEnergyConstellation_binaryPamConstellation hf)
      (isIIDSample_canonicalSubpacketRV 5 2 3 f)
      (stageOneUsers_nonempty (K := 5) (t := 2) (L := 3) (by decide) le_rfl)
      (card_stageOneUsers 5 2 3 le_rfl) hQU hQcard hkQ,
    stageSubpacketPower_example_5_2_3]

/-- Appendix D specialization (`K = 5, t = 2, L = 3`): total uplink energy of every user `k : Fin 5`
on the canonical `f`-bit PAM system equals `6 * pUL`. -/
theorem totalUlUserEnergy_example_5_2_3 {f : ℕ} (hf : 1 ≤ f) {pUL : ℝ} (hpUL : 0 ≤ pUL)
    (k : Fin 5) :
    totalUlUserEnergy (K := 5) (t := 2) (L := 3) (by decide) le_rfl
        (canonicalSubpacketMeasure 5 2 3 f)
        (powerAllocatedEnc (by decide) pUL (binaryPamConstellation f)
          (canonicalSubpacketRV 5 2 3 f)) k =
      6 * pUL := by
  rw [totalUlUserEnergy_canonical_eq (K := 5) (t := 2) (L := 3) (by decide) (by decide) le_rfl
    hf hpUL k]
  have hnum : (numTransPerStage 2 3 : ℝ) = 6 := by rw [numTransPerStage_def]; norm_num [Nat.choose]
  have hch : (((5 - 1).choose (2 + 3 - 1) : ℕ) : ℝ) = 1 := by norm_num [Nat.choose]
  rw [hnum, hch]
  ring

end CanonicalAndExample

end Papers.arxiv_2402_00465
