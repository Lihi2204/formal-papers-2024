module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01805.SpinPauliPolytope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Particle Excitations and Normal-Cone Ray Helpers (`Sec. 4.2–4.3`, App. A.1)

Formalization of the lowest single-particle excitations (`moveOne`, `hwExc`, `excA`, `excB`,
`excA2`, `excA3`, `excB3`, `excB4`, `mkSpinState`), poset covering bounds
(`exists_min_exc1_le`, `exists_min_exc2_le`), and normal-cone ray toolkit (`dualFromDiff`,
`score_sub_hwExc`, `ray_decomp_le`, `two_mul_prefixSum_add_Ico_eq`, `mkSixCoeff`) from
Sections 4.2–4.3 and Appendix A.1 of `arXiv:2412.01805v2`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2412_01805

open Finset Function

section LowestExcitations

private lemma sum_ite_eq_moveOne {d : ℕ} (f : Fin d → ℕ) {a b : Fin d} (hab : a ≠ b)
    (ha : 1 ≤ f a) :
    ∑ i : Fin d, (if i = a then f a - 1 else if i = b then f b + 1 else f i) =
      ∑ i : Fin d, f i := by
  let g : Fin d → ℕ := fun i ↦ if i = a then f a - 1 else if i = b then f b + 1 else f i
  have h1 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase (Finset.univ.erase a) f
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have hg1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have hg2 := Finset.add_sum_erase (Finset.univ.erase a) g
    (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, g x =
      ∑ x ∈ (Finset.univ.erase a).erase b, f x := Finset.sum_congr rfl fun x hx ↦ by
    simp [g, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1, (Finset.mem_erase.mp hx).1]
  rw [← hg1, ← hg2, hrest]; simp only [g, hab.symm, ↓reduceIte]; omega

/-- Move one electron from orbital `a` (`c.occ a ≥ 1`) to orbital `b ≠ a` (`c.occ b ≤ 1`). -/
def moveOne {N d : ℕ} (c : OrbitalConfig N d) (a b : Fin d)
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hab : a ≠ b) : OrbitalConfig N d :=
  OrbitalConfig.ofOcc
    (fun i ↦ if i = a then c.occ a - 1 else if i = b then c.occ b + 1 else c.occ i)
    (fun i ↦ by have := c.occ_le_two a; have := c.occ_le_two i; split_ifs <;> omega)
    (by rw [sum_ite_eq_moveOne c.occ hab ha, c.sum_occ])

/-- Definitional expansion of `moveOne`. -/
theorem moveOne_def {N d : ℕ} (c : OrbitalConfig N d) (a b : Fin d)
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hab : a ≠ b) :
    moveOne c a b ha hb hab = OrbitalConfig.ofOcc
      (fun i ↦ if i = a then c.occ a - 1 else if i = b then c.occ b + 1 else c.occ i)
      (fun i ↦ by have := c.occ_le_two a; have := c.occ_le_two i; split_ifs <;> omega)
      (by rw [sum_ite_eq_moveOne c.occ hab ha, c.sum_occ]) := by
  delta moveOne; rfl

/-- Coordinatewise occupation numbers of `moveOne c a b`. -/
theorem moveOne_occ {N d : ℕ} (c : OrbitalConfig N d) (a b : Fin d)
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hab : a ≠ b) (i : Fin d) :
    (moveOne c a b ha hb hab).occ i =
      if i = a then c.occ a - 1 else if i = b then c.occ b + 1 else c.occ i := by
  rw [moveOne_def c a b ha hb hab]
  exact OrbitalConfig.occ_ofOcc _ _ _ i

/-- Real occupation vector coordinates of `moveOne c a b`. -/
theorem moveOne_occVec {N d : ℕ} (c : OrbitalConfig N d) (a b : Fin d)
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hab : a ≠ b) (i : Fin d) :
    (moveOne c a b ha hb hab).occVec i =
      c.occVec i - (if i = a then 1 else 0) + (if i = b then 1 else 0) := by
  simp only [OrbitalConfig.occVec_apply, moveOne_occ c a b ha hb hab]
  rcases eq_or_ne i a with rfl | hia <;> rcases eq_or_ne i b with rfl | hib
  · exact absurd rfl hab
  · simp only [↓reduceIte, hib, Nat.cast_sub ha]; push_cast; ring
  · simp only [hia, ↓reduceIte]; push_cast; ring
  · simp only [hia, hib, ↓reduceIte]; ring

/-- Real prefix sums of `moveOne c a b`. -/
theorem moveOne_prefixSum {N d : ℕ} (c : OrbitalConfig N d) (a b : Fin d)
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hab : a ≠ b) (m : ℕ) :
    TauCeti.prefixSum m (moveOne c a b ha hb hab).occVec =
      TauCeti.prefixSum m c.occVec - (if a.1 < m then 1 else 0) +
        (if b.1 < m then 1 else 0) := by
  rw [show (moveOne c a b ha hb hab).occVec =
      fun i ↦ c.occVec i - (if i = a then (1 : ℝ) else 0) + (if i = b then 1 else 0) from
    funext (moveOne_occVec c a b ha hb hab)]
  simp only [TauCeti.prefixSum_def, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hsa := prefixSum_single_indicator m a; have hsb := prefixSum_single_indicator m b
  rw [TauCeti.prefixSum_def] at hsa hsb; rw [hsa, hsb]

/-- Natural-number prefix sums of `moveOne` applied to `highestWeightConfig`. -/
theorem moveOne_prefixSum_occ {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : Fin d)
    (ha : 1 ≤ (highestWeightConfig N twoS d hle heven hd).occ a)
    (hb : (highestWeightConfig N twoS d hle heven hd).occ b ≤ 1) (hab : a ≠ b) (m : ℕ) :
    TauCeti.prefixSum m
        (moveOne (highestWeightConfig N twoS d hle heven hd) a b ha hb hab).occ =
      min m ((N - twoS) / 2) + min m ((N + twoS) / 2) -
        (if a.1 < m then 1 else 0) + (if b.1 < m then 1 else 0) := by
  have hreal := moveOne_prefixSum (highestWeightConfig N twoS d hle heven hd) a b ha hb hab m
  rw [highestWeightConfig_occVec_eq, prefixSum_spinPauliVertex hle hd m] at hreal
  have hle_if : a.1 < m → 1 ≤ min m ((N - twoS) / 2) + min m ((N + twoS) / 2) := fun ham ↦ by
    have := ha; rw [highestWeightConfig_occ] at this; split_ifs at this <;> omega
  refine Nat.cast_injective (R := ℝ) ?_
  rw [← prefixSum_nat_cast,
    show (fun i ↦ ((moveOne _ a b ha hb hab).occ i : ℝ)) =
      (moveOne (highestWeightConfig N twoS d hle heven hd) a b ha hb hab).occVec from
      funext fun i ↦ (OrbitalConfig.occVec_apply _ i).symm, hreal]
  by_cases ha_lt : a.1 < m <;> by_cases hb_lt : b.1 < m
  · have hle' := hle_if ha_lt
    simp only [ha_lt, hb_lt, ↓reduceIte, Nat.cast_add, Nat.cast_sub hle', Nat.cast_one]
  · have hle' := hle_if ha_lt
    simp only [ha_lt, hb_lt, ↓reduceIte, Nat.cast_add, Nat.cast_sub hle', Nat.cast_one, add_zero]
  · simp only [ha_lt, hb_lt, ↓reduceIte, Nat.sub_zero, Nat.cast_add, Nat.cast_one, sub_zero]
  · simp only [ha_lt, hb_lt, ↓reduceIte, Nat.sub_zero, Nat.cast_add, sub_zero, add_zero]

/-- `moveOne` preserves `unpairedCount` on `(1, 0)` or `(2, 1)` orbital pairs. -/
theorem moveOne_unpairedCount {N d : ℕ} (c : OrbitalConfig N d) (a b : Fin d)
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hab : a ≠ b)
    (hswap : (c.occ a = 1 ∧ c.occ b = 0) ∨ (c.occ a = 2 ∧ c.occ b = 1)) :
    (moveOne c a b ha hb hab).unpairedCount = c.unpairedCount := by
  have hswap_occ : ∀ k, (moveOne c a b ha hb hab).occ (Equiv.swap a b k) = 1 ↔ c.occ k = 1 := by
    intro k; rw [moveOne_occ]
    rcases eq_or_ne k a with rfl | hka
    · simp only [Equiv.swap_apply_left, hab.symm, ↓reduceIte]
      rcases hswap with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    · rcases eq_or_ne k b with rfl | hkb
      · simp only [Equiv.swap_apply_right, ↓reduceIte]
        rcases hswap with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
      · simp [Equiv.swap_apply_of_ne_of_ne hka hkb, hka, hkb]
  rw [OrbitalConfig.unpairedCount_def, OrbitalConfig.unpairedCount_def]
  refine Finset.card_bij (fun k _ ↦ Equiv.swap a b k) (fun k hk ↦ ?_)
    (fun _ _ _ _ h ↦ (Equiv.swap a b).injective h) (fun k hk ↦ ⟨Equiv.swap a b k, ?_, by simp⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (hswap_occ (Equiv.swap a b k)).mp (by simpa using hk)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact (hswap_occ k).mpr hk

/-- Moving an electron rightward (`a < b`) strictly increases the configuration in the poset. -/
theorem moveOne_lt {N d : ℕ} (c : OrbitalConfig N d) {a b : Fin d}
    (ha : 1 ≤ c.occ a) (hb : c.occ b ≤ 1) (hlt : a < b) :
    c < moveOne c a b ha hb hlt.ne := by
  have hle : c ≤ moveOne c a b ha hb hlt.ne := by
    rw [orbitalConfig_le_iff_forall_prefixSum_occ_ge]; intro m
    have hreal := moveOne_prefixSum c a b ha hb hlt.ne m
    have hle_real : TauCeti.prefixSum m (moveOne c a b ha hb hlt.ne).occVec ≤
        TauCeti.prefixSum m c.occVec := by
      rw [hreal]; have := Fin.lt_def.mp hlt; split_ifs <;> linarith
    have hcast : ∀ x : OrbitalConfig N d,
        ((TauCeti.prefixSum m x.occ : ℕ) : ℝ) = TauCeti.prefixSum m x.occVec := fun x ↦ by
      rw [← prefixSum_nat_cast]
      exact congrArg (TauCeti.prefixSum m) (funext fun i ↦ (OrbitalConfig.occVec_apply x i).symm)
    exact (Nat.cast_le (α := ℝ)).mp (by rw [hcast, hcast]; exact hle_real)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have ha_eq := congrFun (congrArg OrbitalConfig.occ heq) a
  rw [moveOne_occ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at ha_eq; omega

/-- Natural-number prefix sum of `highestWeightConfig`. -/
theorem prefixSum_highestWeight_occ {N twoS d : ℕ} (hle : twoS ≤ N)
    (heven : Even (N - twoS)) (hd : (N + twoS) / 2 ≤ d) (m : ℕ) :
    TauCeti.prefixSum m (highestWeightConfig N twoS d hle heven hd).occ =
      min m ((N - twoS) / 2) + min m ((N + twoS) / 2) := by
  refine Nat.cast_injective (R := ℝ) ?_
  rw [← prefixSum_nat_cast,
    show (fun i ↦ ((highestWeightConfig N twoS d hle heven hd).occ i : ℝ)) =
      (highestWeightConfig N twoS d hle heven hd).occVec from
      funext fun i ↦ (OrbitalConfig.occVec_apply _ i).symm,
    highestWeightConfig_occVec_eq, prefixSum_spinPauliVertex hle hd m]

/-- Sufficient prefix-sum band condition for `moveOne (highestWeightConfig ...) a b ≤ c`. -/
theorem le_moveOne_hw_of {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : Fin d)
    (ha : 1 ≤ (highestWeightConfig N twoS d hle heven hd).occ a)
    (hb : (highestWeightConfig N twoS d hle heven hd).occ b ≤ 1) (hab : a < b)
    {c : OrbitalConfig N d} (hc₀ : highestWeightConfig N twoS d hle heven hd ≤ c)
    (hband : ∀ m : ℕ, a.1 < m → m ≤ b.1 →
      TauCeti.prefixSum m c.occ ≤
        min m ((N - twoS) / 2) + min m ((N + twoS) / 2) - 1) :
    moveOne (highestWeightConfig N twoS d hle heven hd) a b ha hb hab.ne ≤ c := by
  rw [orbitalConfig_le_iff_forall_prefixSum_occ_ge]; intro m
  have hc₀_m := orbitalConfig_le_iff_forall_prefixSum_occ_ge.mp hc₀ m
  rw [prefixSum_highestWeight_occ hle heven hd m] at hc₀_m
  rw [moveOne_prefixSum_occ hle heven hd]
  rcases le_or_gt m a.1 with hma | hma
  · have hnb : ¬ b.1 < m := by have := Fin.lt_def.mp hab; omega
    simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hma)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hnb)]; omega
  · rcases le_or_gt m b.1 with hmb | hmb
    · have h1 := hband m hma hmb
      simp only [ite_eq_left_iff.mpr (fun h ↦ absurd hma h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hmb))]; omega
    · have h1 : a.1 < m := lt_trans (Fin.lt_def.mp hab) hmb
      have hpos : 1 ≤ min m ((N - twoS) / 2) + min m ((N + twoS) / 2) := by
        have := ha; rw [highestWeightConfig_occ] at this; split_ifs at this <;> omega
      simp only [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hmb h)]; omega

/-- Single-electron excitation `a ↦ b` above `highestWeightConfig` in the `(1 ↦ 0)` or `(2 ↦ 1)`
band. -/
noncomputable def hwExc {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : ℕ) (hb_lt : b < d) (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) :
    OrbitalConfig N d :=
  moveOne (highestWeightConfig N twoS d hle heven hd) ⟨a, by omega⟩ ⟨b, hb_lt⟩
    (by simp only [highestWeightConfig_occ]; rcases hpos with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        split_ifs <;> omega)
    (by simp only [highestWeightConfig_occ]; rcases hpos with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
        split_ifs <;> omega)
    (Fin.ne_of_lt (Fin.lt_def.mpr hab))

/-- Definitional expansion of `hwExc`. -/
theorem hwExc_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : ℕ) (hb_lt : b < d) (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) :
    hwExc hle heven hd a b hb_lt hab hpos =
      moveOne (highestWeightConfig N twoS d hle heven hd) ⟨a, by omega⟩ ⟨b, hb_lt⟩
        (by simp only [highestWeightConfig_occ]; rcases hpos with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
            split_ifs <;> omega)
        (by simp only [highestWeightConfig_occ]; rcases hpos with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
            split_ifs <;> omega)
        (Fin.ne_of_lt (Fin.lt_def.mpr hab)) := by
  delta hwExc; rfl

/-- `hwExc` preserves the unpaired electron count `twoS`. -/
theorem hwExc_unpaired {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : ℕ) (hb_lt : b < d) (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) :
    (hwExc hle heven hd a b hb_lt hab hpos).unpairedCount = twoS := by
  rw [hwExc_def, moveOne_unpairedCount]
  · exact highestWeightConfig_unpairedCount N twoS d hle heven hd
  · rcases hpos with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;>
      [left; right] <;> simp only [highestWeightConfig_occ] <;> constructor <;> split_ifs <;> omega

/-- Every `hwExc` lies strictly above `highestWeightConfig` in the configuration poset. -/
theorem hwExc_lt {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : ℕ) (hb_lt : b < d) (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) :
    highestWeightConfig N twoS d hle heven hd < hwExc hle heven hd a b hb_lt hab hpos := by
  rw [hwExc_def]; exact moveOne_lt _ _ _ (Fin.lt_def.mpr hab)

/-- Prefix sums of `(hwExc ...).occVec` drop by `1` on the band `(a, b]`. -/
theorem hwExc_prefixSum_occVec {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : ℕ) (hb_lt : b < d) (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) (m : ℕ) :
    TauCeti.prefixSum m (hwExc hle heven hd a b hb_lt hab hpos).occVec =
      TauCeti.prefixSum m (spinPauliVertex N twoS d) - (if a < m ∧ m ≤ b then 1 else 0) := by
  rw [hwExc_def, moveOne_prefixSum, highestWeightConfig_occVec_eq]; dsimp only
  by_cases ha_lt : a < m <;> by_cases hb_lt' : b < m
  · simp only [ha_lt, hb_lt', show ¬ (m ≤ b) from by omega, and_false, ↓reduceIte]; ring
  · simp only [ha_lt, hb_lt', show m ≤ b from by omega, and_self, ↓reduceIte]; ring
  · exfalso; omega
  · simp only [ha_lt, hb_lt', false_and, ↓reduceIte]; ring

/-- Coordinatewise occupation vector formula for `hwExc`. -/
theorem hwExc_occVec {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : ℕ) (hb_lt : b < d) (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) (i : Fin d) :
    (hwExc hle heven hd a b hb_lt hab hpos).occVec i =
      spinPauliVertex N twoS d i - (if i.1 = a then 1 else 0) + (if i.1 = b then 1 else 0) := by
  rw [hwExc_def, moveOne_occVec, highestWeightConfig_occVec_eq]; simp only [Fin.ext_iff]

/-- Nested excitation intervals `[a₁, b₁] ⊊ [a₂, b₂]` give `hwExc a₁ b₁ < hwExc a₂ b₂`. -/
theorem hwExc_lt_of_band {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) {a₁ b₁ a₂ b₂ : ℕ} (hb₁ : b₁ < d) (hb₂ : b₂ < d)
    (hab₁ : a₁ < b₁) (hab₂ : a₂ < b₂)
    (hpos₁ : ((N - twoS) / 2 ≤ a₁ ∧ a₁ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₁) ∨
      (a₁ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₁ ∧ b₁ < (N + twoS) / 2))
    (hpos₂ : ((N - twoS) / 2 ≤ a₂ ∧ a₂ < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b₂) ∨
      (a₂ < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b₂ ∧ b₂ < (N + twoS) / 2))
    (hsub : a₂ ≤ a₁ ∧ b₁ ≤ b₂) (hne : a₁ ≠ a₂ ∨ b₁ ≠ b₂) :
    hwExc hle heven hd a₁ b₁ hb₁ hab₁ hpos₁ < hwExc hle heven hd a₂ b₂ hb₂ hab₂ hpos₂ := by
  refine lt_of_le_of_ne ?_ fun heq ↦ ?_
  · rw [orbitalConfig_le_iff_forall_prefixSum_occ_ge]; intro m
    have hcast : ∀ x : OrbitalConfig N d,
        ((TauCeti.prefixSum m x.occ : ℕ) : ℝ) = TauCeti.prefixSum m x.occVec := fun x ↦ by
      rw [← prefixSum_nat_cast]
      exact congrArg (TauCeti.prefixSum m) (funext fun i ↦ (OrbitalConfig.occVec_apply x i).symm)
    refine (Nat.cast_le (α := ℝ)).mp (by
      rw [hcast, hcast, hwExc_prefixSum_occVec, hwExc_prefixSum_occVec]
      by_cases h1 : a₁ < m ∧ m ≤ b₁ <;> by_cases h2 : a₂ < m ∧ m ≤ b₂ <;>
        [simp only [h1, h2, le_rfl]; (exfalso; omega);
         (simp only [h1, h2, and_self, ↓reduceIte]; linarith); simp only [h1, h2, le_rfl]])
  · rcases hne with hne_a | hne_b
    · have hp := congrArg (fun c : OrbitalConfig N d ↦ TauCeti.prefixSum (a₂ + 1) c.occVec) heq
      rw [hwExc_prefixSum_occVec, hwExc_prefixSum_occVec] at hp
      simp only [show ¬(a₁ < a₂ + 1 ∧ a₂ + 1 ≤ b₁) by omega,
        show a₂ < a₂ + 1 ∧ a₂ + 1 ≤ b₂ by omega, and_self, ↓reduceIte] at hp; linarith
    · have hp := congrArg (fun c : OrbitalConfig N d ↦ TauCeti.prefixSum (b₁ + 1) c.occVec) heq
      rw [hwExc_prefixSum_occVec, hwExc_prefixSum_occVec] at hp
      simp only [show ¬(a₁ < b₁ + 1 ∧ b₁ + 1 ≤ b₁) by omega,
        show a₂ < b₁ + 1 ∧ b₁ + 1 ≤ b₂ by omega, and_self, ↓reduceIte] at hp; linarith

/-- First generic excitation `E^\dagger_{J+1, J}` (`J - 1 ↦ J`). -/
noncomputable def excA {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (htwoS : 1 ≤ twoS) : OrbitalConfig N d :=
  hwExc hle heven (by omega) ((N + twoS) / 2 - 1) ((N + twoS) / 2) (by omega) (by omega)
    (Or.inl ⟨by obtain ⟨k, hk⟩ := id heven; omega, by omega, le_rfl⟩)

/-- Definitional expansion of `excA`. -/
theorem excA_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (htwoS : 1 ≤ twoS) :
    excA hle heven hd htwoS = hwExc hle heven (by omega) ((N + twoS) / 2 - 1) ((N + twoS) / 2)
      (by omega) (by omega) (Or.inl ⟨by obtain ⟨k, hk⟩ := id heven; omega, by omega, le_rfl⟩) := by
  delta excA; rfl

/-- First generic excitation `E^\dagger_{K+1, K}` (`K - 1 ↦ K`). -/
noncomputable def excB {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS) :
    OrbitalConfig N d :=
  hwExc hle heven (by omega) ((N - twoS) / 2 - 1) ((N - twoS) / 2) (by omega) (by omega)
    (Or.inr ⟨by omega, le_rfl, by obtain ⟨k, hk⟩ := id heven; omega⟩)

/-- Definitional expansion of `excB`. -/
theorem excB_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS) :
    excB hle heven hd hK htwoS = hwExc hle heven (by omega) ((N - twoS) / 2 - 1) ((N - twoS) / 2)
      (by omega) (by omega) (Or.inr ⟨by omega, le_rfl, by obtain ⟨k, hk⟩ := id heven; omega⟩) := by
  delta excB; rfl

/-- Second-level generic excitation `J - 1 ↦ J + 1`. -/
noncomputable def excA2 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 1 ≤ twoS) : OrbitalConfig N d :=
  hwExc hle heven (by omega) ((N + twoS) / 2 - 1) ((N + twoS) / 2 + 1) (by omega) (by omega)
    (Or.inl ⟨by obtain ⟨k, hk⟩ := id heven; omega, by omega, by omega⟩)

/-- Definitional expansion of `excA2`. -/
theorem excA2_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 1 ≤ twoS) :
    excA2 hle heven hd htwoS = hwExc hle heven (by omega) ((N + twoS) / 2 - 1)
      ((N + twoS) / 2 + 1) (by omega) (by omega)
      (Or.inl ⟨by obtain ⟨k, hk⟩ := id heven; omega, by omega, by omega⟩) := by
  delta excA2; rfl

/-- Second-level generic excitation `J - 2 ↦ J`. -/
noncomputable def excA3 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 2 ≤ twoS) : OrbitalConfig N d :=
  hwExc hle heven (by omega) ((N + twoS) / 2 - 2) ((N + twoS) / 2) (by omega) (by omega)
    (Or.inl ⟨by obtain ⟨k, hk⟩ := id heven; omega, by omega, le_rfl⟩)

/-- Definitional expansion of `excA3`. -/
theorem excA3_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (htwoS : 2 ≤ twoS) :
    excA3 hle heven hd htwoS = hwExc hle heven (by omega) ((N + twoS) / 2 - 2) ((N + twoS) / 2)
      (by omega) (by omega) (Or.inl ⟨by obtain ⟨k, hk⟩ := id heven; omega, by omega, le_rfl⟩) := by
  delta excA3; rfl

/-- Second-level generic excitation `K - 1 ↦ K + 1`. -/
noncomputable def excB3 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS) :
    OrbitalConfig N d :=
  hwExc hle heven (by omega) ((N - twoS) / 2 - 1) ((N - twoS) / 2 + 1) (by omega) (by omega)
    (Or.inr ⟨by omega, by omega, by obtain ⟨k, hk⟩ := id heven; omega⟩)

/-- Definitional expansion of `excB3`. -/
theorem excB3_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS) :
    excB3 hle heven hd hK htwoS = hwExc hle heven (by omega) ((N - twoS) / 2 - 1)
      ((N - twoS) / 2 + 1) (by omega) (by omega)
      (Or.inr ⟨by omega, by omega, by obtain ⟨k, hk⟩ := id heven; omega⟩) := by
  delta excB3; rfl

/-- Second-level generic excitation `K - 2 ↦ K`. -/
noncomputable def excB4 {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS) :
    OrbitalConfig N d :=
  hwExc hle heven (by omega) ((N - twoS) / 2 - 2) ((N - twoS) / 2) (by omega) (by omega)
    (Or.inr ⟨by omega, le_rfl, by obtain ⟨k, hk⟩ := id heven; omega⟩)

/-- Definitional expansion of `excB4`. -/
theorem excB4_def {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS) :
    excB4 hle heven hd hK htwoS = hwExc hle heven (by omega) ((N - twoS) / 2 - 2) ((N - twoS) / 2)
      (by omega) (by omega) (Or.inr ⟨by omega, le_rfl, by obtain ⟨k, hk⟩ := id heven; omega⟩) := by
  delta excB4; rfl

/-- Canonical `SpinConfigState` with multiplicity index `0` for `c.unpairedCount = twoS`. -/
noncomputable def mkSpinState {N twoS d : ℕ} (c : OrbitalConfig N d)
    (hu : c.unpairedCount = twoS) : SpinConfigState N twoS d :=
  ⟨⟨c, by rw [OrbitalConfig.isSpinValid_def, hu]; exact ⟨le_rfl, by simp⟩⟩,
    ⟨0, by
      rw [spinMultiplicity_eq_choose_sub (by rw [OrbitalConfig.isSpinValid_def, hu]; simp),
        hu, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact Nat.one_pos⟩⟩

/-- Definitional expansion of `mkSpinState`. -/
theorem mkSpinState_def {N twoS d : ℕ} (c : OrbitalConfig N d) (hu : c.unpairedCount = twoS) :
    mkSpinState c hu =
      ⟨⟨c, by rw [OrbitalConfig.isSpinValid_def, hu]; exact ⟨le_rfl, by simp⟩⟩,
        ⟨0, by
          rw [spinMultiplicity_eq_choose_sub (by rw [OrbitalConfig.isSpinValid_def, hu]; simp),
            hu, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact Nat.one_pos⟩⟩ := by
  show mkSpinState c hu = _
  delta mkSpinState
  rfl

/-- Underlying orbital configuration of `mkSpinState c hu`. -/
@[simp]
theorem mkSpinState_cfg {N twoS d : ℕ} (c : OrbitalConfig N d)
    (hu : c.unpairedCount = twoS) : (mkSpinState c hu).1.1 = c := by
  rw [mkSpinState_def c hu]

/-- Uniqueness of `highestWeightConfig` from prefix saturation up to `J`. -/
theorem eq_hw_of_prefixSum_J_eq {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS)
    (hlow : ∀ i : Fin d, i.1 < (N - twoS) / 2 → c.occ i = 2)
    (hJ : TauCeti.prefixSum ((N + twoS) / 2) c.occ = N) :
    c = highestWeightConfig N twoS d hle heven hd := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  have hc_le_one : ∀ i : Fin d, (N - twoS) / 2 ≤ i.1 → c.occ i ≤ 1 := fun i hi ↦
    occ_le_one_of_forall_lt_eq_two hle heven (by omega) hc hlow hi
  have hK2 := prefixSum_eq_two_mul_of_forall c (show (N - twoS) / 2 ≤ d by omega) hlow
  apply OrbitalConfig.occ_injective; ext i; rw [highestWeightConfig_occ]
  rcases lt_or_ge i.1 ((N - twoS) / 2) with hiK | hiK
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiK h), hlow i hiK]
  · rcases lt_or_ge i.1 ((N + twoS) / 2) with hiJ | hiJ
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiK)),
        ite_eq_left_iff.mpr (fun h ↦ absurd hiJ h)]
      by_contra hne1; have hi0 : c.occ i = 0 := by have := hc_le_one i hiK; omega
      have hsp := prefixSum_split_Ico (show (N - twoS) / 2 ≤ (N + twoS) / 2 by omega) c.occ
      have hle1 := sum_Ico_le_sub_one_of_zero c (show (N - twoS) / 2 ≤ (N + twoS) / 2 by omega) hd
        (fun j hj _ ↦ hc_le_one j hj) hiK hiJ hi0
      omega
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiK)),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiJ))]
      exact occ_tail_zero_of_prefixSum_eq_N c hJ hiJ

/-- Coordinatewise criterion for `c = moveOne (highestWeightConfig ...) a b`. -/
theorem eq_moveOne_hw_of_occ {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d) (a b : Fin d)
    (ha : 1 ≤ (highestWeightConfig N twoS d hle heven hd).occ a)
    (hb : (highestWeightConfig N twoS d hle heven hd).occ b ≤ 1) (hab : a ≠ b)
    {c : OrbitalConfig N d}
    (hc_a : c.occ a = (highestWeightConfig N twoS d hle heven hd).occ a - 1)
    (hc_b : c.occ b = (highestWeightConfig N twoS d hle heven hd).occ b + 1)
    (hc_rest : ∀ i : Fin d, i ≠ a → i ≠ b →
      c.occ i = (highestWeightConfig N twoS d hle heven hd).occ i) :
    c = moveOne (highestWeightConfig N twoS d hle heven hd) a b ha hb hab := by
  apply OrbitalConfig.occ_injective; ext i; rw [moveOne_occ]
  split_ifs with h1 h2 <;> [exact h1 ▸ hc_a; exact h2 ▸ hc_b; exact hc_rest i h1 h2]

/-- Characterization of `excA` by saturated lower orbitals and `J + 1` prefix sum `N`. -/
theorem eq_excA_of_prefixSum_Jp1_eq {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (htwoS : 1 ≤ twoS) {c : OrbitalConfig N d}
    (hlow : ∀ i : Fin d, i.1 < (N - twoS) / 2 → c.occ i = 2)
    (hmid1 : ∀ i : Fin d, (N - twoS) / 2 ≤ i.1 → i.1 < (N + twoS) / 2 - 1 → c.occ i = 1)
    (hc_Jm1 : c.occ ⟨(N + twoS) / 2 - 1, by omega⟩ = 0)
    (hc_J : c.occ ⟨(N + twoS) / 2, by omega⟩ = 1)
    (hJ1 : TauCeti.prefixSum ((N + twoS) / 2 + 1) c.occ = N) :
    c = excA hle heven hd htwoS := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  rw [excA_def, hwExc_def]
  refine eq_moveOne_hw_of_occ hle heven (by omega) _ _ _ _ _ ?_ ?_ fun i h1 h2 ↦ ?_
  · rw [hc_Jm1, highestWeightConfig_occ]; dsimp only; split_ifs <;> omega
  · rw [hc_J, highestWeightConfig_occ]; dsimp only; split_ifs <;> omega
  · have h1v : i.1 ≠ (N + twoS) / 2 - 1 := fun hv ↦ h1 (Fin.ext hv)
    have h2v : i.1 ≠ (N + twoS) / 2 := fun hv ↦ h2 (Fin.ext hv)
    rw [highestWeightConfig_occ]
    rcases lt_or_ge i.1 ((N - twoS) / 2) with hiK | hiK
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiK h), hlow i hiK]
    · rcases lt_or_ge i.1 ((N + twoS) / 2) with hiJ | hiJ
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiK)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hiJ h)]; exact hmid1 i hiK (by omega)
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiK)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiJ))]
        exact occ_tail_zero_of_prefixSum_eq_N c hJ1 (by omega)

/-- Characterization of `excB` by occupations around `K - 1, K` and `J` prefix sum `N`. -/
theorem eq_excB_of_prefixSum_J_eq {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS)
    {c : OrbitalConfig N d} (hlow2 : ∀ i : Fin d, i.1 < (N - twoS) / 2 - 1 → c.occ i = 2)
    (hKm1_1 : c.occ ⟨(N - twoS) / 2 - 1, by omega⟩ = 1)
    (hK_2 : c.occ ⟨(N - twoS) / 2, by omega⟩ = 2)
    (hall1 : ∀ j : Fin d, (N - twoS) / 2 + 1 ≤ j.1 → j.1 < (N + twoS) / 2 → c.occ j = 1)
    (hJ_sum : TauCeti.prefixSum ((N + twoS) / 2) c.occ = N) :
    c = excB hle heven hd hK htwoS := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  rw [excB_def, hwExc_def]
  refine eq_moveOne_hw_of_occ hle heven (by omega) _ _ _ _ _ ?_ ?_ fun i h1 h2 ↦ ?_
  · rw [hKm1_1, highestWeightConfig_occ]; dsimp only; split_ifs <;> omega
  · rw [hK_2, highestWeightConfig_occ]; dsimp only; split_ifs <;> omega
  · have h1v : i.1 ≠ (N - twoS) / 2 - 1 := fun hv ↦ h1 (Fin.ext hv)
    have h2v : i.1 ≠ (N - twoS) / 2 := fun hv ↦ h2 (Fin.ext hv)
    rw [highestWeightConfig_occ]
    rcases lt_or_ge i.1 ((N - twoS) / 2 - 1) with hiKm1 | hiKm1
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : i.1 < (N - twoS) / 2) h),
        hlow2 i hiKm1]
    · rcases lt_or_ge i.1 ((N + twoS) / 2) with hiJ | hiJ
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_left_iff.mpr (fun h ↦ absurd hiJ h)]; exact hall1 i (by omega) hiJ
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hiJ))]
        exact occ_tail_zero_of_prefixSum_eq_N c hJ_sum hiJ

/-- Any spin-valid configuration distinct from `highestWeightConfig` lies above `excA` or
`excB`. -/
theorem exists_min_exc1_le {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 1 ≤ d) (hK : 1 ≤ (N - twoS) / 2) (htwoS : 1 ≤ twoS)
    {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS)
    (hne : c ≠ highestWeightConfig N twoS d hle heven (by omega)) :
    excA hle heven hd htwoS ≤ c ∨ excB hle heven hd hK htwoS ≤ c := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  have hc₀_le := highestWeightConfig_le hle heven (by omega) hc
  by_cases hlow : ∀ i : Fin d, i.1 < (N - twoS) / 2 → c.occ i = 2
  · left
    have hneJ : TauCeti.prefixSum ((N + twoS) / 2) c.occ < N := by
      have hleN := prefixSum_occ_le_N c ((N + twoS) / 2)
      by_contra hnot; exact hne (eq_hw_of_prefixSum_J_eq hle heven (by omega) hc hlow (by omega))
    rw [excA_def, hwExc_def]
    refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
      hc₀_le fun m hm1 hm2 ↦ ?_
    have hmeq : m = (N + twoS) / 2 := by dsimp at hm1 hm2; omega
    subst hmeq; rw [min_eq_right (by omega), min_self]; omega
  · right; push Not at hlow; obtain ⟨i₀, hi₀K, hi₀ne⟩ := hlow
    have hprefK_le := prefixSum_le_two_mul_sub_one_of_lt c (show (N - twoS) / 2 ≤ d by omega) hi₀K
      (by have := c.occ_le_two i₀; omega)
    rw [excB_def, hwExc_def]
    refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
      hc₀_le fun m hm1 hm2 ↦ ?_
    have hmeq : m = (N - twoS) / 2 := by dsimp at hm1 hm2; omega
    subst hmeq; rw [min_self, min_eq_left (by omega)]; omega

/-- Any spin-valid configuration distinct from `highestWeightConfig`, `excA`, and `excB` lies
above one of the four second-level excitations or strictly above both `excA` and `excB`. -/
theorem exists_min_exc2_le {N twoS d : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 + 2 ≤ d) (hK : 2 ≤ (N - twoS) / 2) (htwoS : 2 ≤ twoS)
    {c : OrbitalConfig N d} (hc : c.IsSpinValid twoS)
    (hne0 : c ≠ highestWeightConfig N twoS d hle heven (by omega))
    (hneA : c ≠ excA hle heven (by omega) (by omega))
    (hneB : c ≠ excB hle heven (by omega) (by omega) (by omega)) :
    excA2 hle heven hd (by omega) ≤ c ∨ excA3 hle heven hd htwoS ≤ c ∨
      excB3 hle heven hd hK htwoS ≤ c ∨ excB4 hle heven hd hK htwoS ≤ c ∨
      (excA hle heven (by omega) (by omega) < c ∧
        excB hle heven (by omega) (by omega) (by omega) < c) := by
  obtain ⟨k, hk⟩ := id heven
  have hK_eq : (N - twoS) / 2 = k := by omega
  have hJ_eq : (N + twoS) / 2 = k + twoS := by omega
  have hc₀_le := highestWeightConfig_le hle heven (by omega) hc
  by_cases hlow : ∀ i : Fin d, i.1 < (N - twoS) / 2 → c.occ i = 2
  · have hc_le_one : ∀ i : Fin d, (N - twoS) / 2 ≤ i.1 → c.occ i ≤ 1 := fun i hi ↦
      occ_le_one_of_forall_lt_eq_two hle heven (by omega) hc hlow hi
    have hK2 := prefixSum_eq_two_mul_of_forall c (show (N - twoS) / 2 ≤ d by omega) hlow
    by_cases hmid1 : ∀ i : Fin d, (N - twoS) / 2 ≤ i.1 → i.1 < (N + twoS) / 2 - 1 → c.occ i = 1
    · left
      have hJm1 : TauCeti.prefixSum ((N + twoS) / 2 - 1) c.occ =
          2 * ((N - twoS) / 2) + (twoS - 1) := by
        rw [prefixSum_split_Ico (show (N - twoS) / 2 ≤ (N + twoS) / 2 - 1 by omega) c.occ, hK2,
          sum_Ico_eq_one_mul c (by omega) (by omega) hmid1]; omega
      have hsJm1 := TauCeti.prefixSum_succ (show (N + twoS) / 2 - 1 < d by omega) c.occ
      have hJJ : (N + twoS) / 2 - 1 + 1 = (N + twoS) / 2 := by omega
      rw [hJJ] at hsJm1
      have hsJ := TauCeti.prefixSum_succ (show (N + twoS) / 2 < d by omega) c.occ
      have hc_Jm1 : c.occ ⟨(N + twoS) / 2 - 1, by omega⟩ = 0 := by
        by_contra hne1
        have h1 : c.occ ⟨(N + twoS) / 2 - 1, by omega⟩ = 1 := by
          have := hc_le_one ⟨(N + twoS) / 2 - 1, by omega⟩ (by simp; omega); omega
        exact hne0 (eq_hw_of_prefixSum_J_eq hle heven (by omega) hc hlow (by omega))
      have hc_J : c.occ ⟨(N + twoS) / 2, by omega⟩ = 0 := by
        by_contra hne1
        have h1 : c.occ ⟨(N + twoS) / 2, by omega⟩ = 1 := by
          have := hc_le_one ⟨(N + twoS) / 2, by omega⟩ (by simp; omega); omega
        exact hneA (eq_excA_of_prefixSum_Jp1_eq hle heven (by omega) (by omega) hlow hmid1
          hc_Jm1 h1 (by omega))
      rw [excA2_def, hwExc_def]
      refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
        hc₀_le fun m hm1 hm2 ↦ ?_
      dsimp at hm1 hm2
      rcases show m = (N + twoS) / 2 ∨ m = (N + twoS) / 2 + 1 by omega with rfl | rfl
      · rw [min_eq_right (by omega), min_self]; omega
      · rw [min_eq_right (by omega), min_eq_right (by omega)]; omega
    · right; left; push Not at hmid1; obtain ⟨i₁, hi₁K, hi₁J, hi₁ne⟩ := hmid1
      have hi₁0 : c.occ i₁ = 0 := by have := hc_le_one i₁ hi₁K; omega
      have hJm1_le : TauCeti.prefixSum ((N + twoS) / 2 - 1) c.occ ≤ N - 2 := by
        rw [prefixSum_split_Ico (show (N - twoS) / 2 ≤ (N + twoS) / 2 - 1 by omega) c.occ, hK2]
        have := sum_Ico_le_sub_one_of_zero c (show (N - twoS) / 2 ≤ (N + twoS) / 2 - 1 by omega)
          (by omega) (fun j hj _ ↦ hc_le_one j hj) hi₁K hi₁J hi₁0
        omega
      have hsJ := TauCeti.prefixSum_succ (show (N + twoS) / 2 - 1 < d by omega) c.occ
      have hJJ : (N + twoS) / 2 - 1 + 1 = (N + twoS) / 2 := by omega
      rw [hJJ] at hsJ
      have h1 := hc_le_one ⟨(N + twoS) / 2 - 1, by omega⟩ (by simp; omega)
      rw [excA3_def, hwExc_def]
      refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
        hc₀_le fun m hm1 hm2 ↦ ?_
      dsimp at hm1 hm2
      rcases show m = (N + twoS) / 2 - 1 ∨ m = (N + twoS) / 2 by omega with rfl | rfl
      · rw [min_eq_right (by omega), min_eq_left (by omega)]; omega
      · rw [min_eq_right (by omega), min_self]; omega
  · push Not at hlow
    by_cases hlow2 : ∀ i : Fin d, i.1 < (N - twoS) / 2 - 1 → c.occ i = 2
    · obtain ⟨i₀, hi₀K, hi₀ne⟩ := hlow
      have hi₀_eq : i₀.1 = (N - twoS) / 2 - 1 := by
        by_contra hne; exact hi₀ne (hlow2 i₀ (by omega))
      have hKm1_le1 : c.occ ⟨(N - twoS) / 2 - 1, by omega⟩ ≤ 1 := by
        have heq : (⟨(N - twoS) / 2 - 1, by omega⟩ : Fin d) = i₀ := Fin.ext hi₀_eq.symm
        rw [heq]; have := c.occ_le_two i₀; omega
      have hKm1_sum := prefixSum_eq_two_mul_of_forall c (show (N - twoS) / 2 - 1 ≤ d by omega) hlow2
      have hK_sum : TauCeti.prefixSum ((N - twoS) / 2) c.occ =
          2 * ((N - twoS) / 2 - 1) + c.occ ⟨(N - twoS) / 2 - 1, by omega⟩ := by
        have hs := TauCeti.prefixSum_succ (show (N - twoS) / 2 - 1 < d by omega) c.occ
        have hKK : (N - twoS) / 2 - 1 + 1 = (N - twoS) / 2 := by omega
        rw [hKK, hKm1_sum] at hs; exact hs
      by_cases hB3_cond : c.occ ⟨(N - twoS) / 2 - 1, by omega⟩ = 0 ∨
          c.occ ⟨(N - twoS) / 2, by omega⟩ ≤ 1
      · right; right; left
        have hKp1_sum : TauCeti.prefixSum ((N - twoS) / 2 + 1) c.occ ≤ 2 * ((N - twoS) / 2) := by
          have hs := TauCeti.prefixSum_succ (show (N - twoS) / 2 < d by omega) c.occ
          have := c.occ_le_two ⟨(N - twoS) / 2, by omega⟩; rcases hB3_cond with h0 | h1 <;> omega
        rw [excB3_def, hwExc_def]
        refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
          hc₀_le fun m hm1 hm2 ↦ ?_
        dsimp at hm1 hm2
        rcases show m = (N - twoS) / 2 ∨ m = (N - twoS) / 2 + 1 by omega with rfl | rfl
        · rw [min_self, min_eq_left (by omega)]; omega
        · rw [min_eq_right (by omega), min_eq_left (by omega)]; omega
      · right; right; right; right; push Not at hB3_cond
        have hKm1_1 : c.occ ⟨(N - twoS) / 2 - 1, by omega⟩ = 1 := by omega
        have hK_2 : c.occ ⟨(N - twoS) / 2, by omega⟩ = 2 := by
          have := c.occ_le_two ⟨(N - twoS) / 2, by omega⟩; omega
        have hc_le_one : ∀ i : Fin d, (N - twoS) / 2 + 1 ≤ i.1 → c.occ i ≤ 1 := by
          intro i hi; by_contra hgt
          have hocc2 : c.occ i = 2 := by have := c.occ_le_two i; omega
          let A := insert ⟨(N - twoS) / 2, by omega⟩
            (Finset.univ.filter fun j : Fin d ↦ j.1 < (N - twoS) / 2 - 1)
          have hKA : (⟨(N - twoS) / 2, by omega⟩ : Fin d) ∉
              Finset.univ.filter fun j : Fin d ↦ j.1 < (N - twoS) / 2 - 1 := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          have hiA : i ∉ A := by
            simp only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.ext_iff]; omega
          have hsub : insert i A ⊆ Finset.univ.filter fun j : Fin d ↦ c.occ j = 2 := by
            intro j hj
            simp only [Finset.mem_insert, A, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            rcases hj with rfl | rfl | hjK <;> [exact hocc2; exact hK_2; exact hlow2 j hjK]
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hiA, Finset.card_insert_of_notMem hKA,
            card_filter_lt_eq (by omega)] at hcard
          have := spinValid_card_occ_two_le hle heven hc; omega
        have hKp1_sum : TauCeti.prefixSum ((N - twoS) / 2 + 1) c.occ =
            2 * ((N - twoS) / 2) + 1 := by
          have hs := TauCeti.prefixSum_succ (show (N - twoS) / 2 < d by omega) c.occ; omega
        have hex_zero : ∃ j₀ : Fin d,
            (N - twoS) / 2 + 1 ≤ j₀.1 ∧ j₀.1 < (N + twoS) / 2 ∧ c.occ j₀ = 0 := by
          by_contra hno; push Not at hno
          have hall1 : ∀ j : Fin d, (N - twoS) / 2 + 1 ≤ j.1 → j.1 < (N + twoS) / 2 →
              c.occ j = 1 := fun j h1 h2 ↦ by
            have := hc_le_one j h1; have := hno j h1 h2; omega
          have hJ_sum : TauCeti.prefixSum ((N + twoS) / 2) c.occ = N := by
            rw [prefixSum_split_Ico (show (N - twoS) / 2 + 1 ≤ (N + twoS) / 2 by omega) c.occ,
              hKp1_sum, sum_Ico_eq_one_mul c (by omega) (by omega) hall1]; omega
          exact hneB (eq_excB_of_prefixSum_J_eq hle heven (by omega) (by omega) (by omega)
            hlow2 hKm1_1 hK_2 hall1 hJ_sum)
        obtain ⟨j₀, hj₀K, hj₀J, hj₀0⟩ := hex_zero
        have hleA : excA hle heven (by omega) (by omega) ≤ c := by
          rw [excA_def, hwExc_def]
          refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
            hc₀_le fun m hm1 hm2 ↦ ?_
          have hmeq : m = (N + twoS) / 2 := by dsimp at hm1 hm2; omega
          subst hmeq
          rw [prefixSum_split_Ico (show (N - twoS) / 2 + 1 ≤ (N + twoS) / 2 by omega) c.occ]
          have := sum_Ico_le_sub_one_of_zero c
            (show (N - twoS) / 2 + 1 ≤ (N + twoS) / 2 by omega) (by omega)
            (fun j hj _ ↦ hc_le_one j hj) hj₀K hj₀J hj₀0
          rw [min_eq_right (by omega), min_self]; omega
        have hleB : excB hle heven (by omega) (by omega) (by omega) ≤ c := by
          rw [excB_def, hwExc_def]
          refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
            hc₀_le fun m hm1 hm2 ↦ ?_
          have hmeq : m = (N - twoS) / 2 := by dsimp at hm1 hm2; omega
          subst hmeq; rw [min_self, min_eq_left (by omega)]; omega
        refine ⟨lt_of_le_of_ne hleA fun heq ↦ ?_, lt_of_le_of_ne hleB hneB.symm⟩
        have hKk := congrFun (congrArg OrbitalConfig.occ heq) ⟨(N - twoS) / 2, by omega⟩
        rw [excA_def, hwExc_def, moveOne_occ,
          ite_eq_right_iff.mpr (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
          ite_eq_right_iff.mpr (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega),
          highestWeightConfig_occ, ite_eq_right_iff.mpr (fun h ↦ by dsimp at h; omega),
          ite_eq_left_iff.mpr (fun h ↦ by dsimp at h; omega)] at hKk
        omega
    · right; right; right; left; push Not at hlow2; obtain ⟨i₀, hi₀Km1, hi₀ne⟩ := hlow2
      have hKm1_sum := prefixSum_le_two_mul_sub_one_of_lt c (show (N - twoS) / 2 - 1 ≤ d by omega)
        hi₀Km1 (by have := c.occ_le_two i₀; omega)
      have hK_sum : TauCeti.prefixSum ((N - twoS) / 2) c.occ ≤ 2 * ((N - twoS) / 2) - 1 := by
        have hs := TauCeti.prefixSum_succ (show (N - twoS) / 2 - 1 < d by omega) c.occ
        have hKK : (N - twoS) / 2 - 1 + 1 = (N - twoS) / 2 := by omega
        rw [hKK] at hs; have := c.occ_le_two ⟨(N - twoS) / 2 - 1, by omega⟩; omega
      rw [excB4_def, hwExc_def]
      refine le_moveOne_hw_of hle heven (by omega) _ _ _ _ (Fin.lt_def.mpr (by dsimp; omega))
        hc₀_le fun m hm1 hm2 ↦ ?_
      dsimp at hm1 hm2
      rcases show m = (N - twoS) / 2 - 1 ∨ m = (N - twoS) / 2 by omega with rfl | rfl
      · rw [min_eq_left (by omega), min_eq_left (by omega)]; omega
      · rw [min_self, min_eq_left (by omega)]; omega

/-- Fundamental-chamber dual functional `∑ j, c j • fundamentalDualVec (d' + 1) j.castSucc`. -/
noncomputable def dualFromDiff {d' : ℕ} (c : Fin d' → ℝ) : Fin (d' + 1) → ℝ :=
  ∑ j : Fin d', c j • Convex.fundamentalDualVec (d' + 1) j.castSucc

/-- Definitional expansion of `dualFromDiff`. -/
theorem dualFromDiff_def {d' : ℕ} (c : Fin d' → ℝ) :
    dualFromDiff c = ∑ j : Fin d', c j • Convex.fundamentalDualVec (d' + 1) j.castSucc := by
  delta dualFromDiff; rfl

/-- `dualFromDiff c` is strictly antitone whenever `c j > 0` for all `j`. -/
theorem dualFromDiff_strictAnti {d' : ℕ} {c : Fin d' → ℝ} (hc : ∀ j, 0 < c j) :
    StrictAnti (dualFromDiff c) := by
  intro i₁ i₂ hij
  simp only [dualFromDiff_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  let j₀ : Fin d' := ⟨i₁.1, by have := i₂.2; omega⟩
  refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left
    (Convex.fundamentalDualVec_antitone (d' + 1) j.castSucc hij.le) (hc j).le)
    ⟨j₀, Finset.mem_univ j₀, ?_⟩
  have h1 : Convex.fundamentalDualVec (d' + 1) j₀.castSucc i₁ = 1 := by
    simp [Convex.fundamentalDualVec_apply, j₀]
  have h2 : Convex.fundamentalDualVec (d' + 1) j₀.castSucc i₂ = 0 := by
    simp only [Convex.fundamentalDualVec_apply, j₀]
    exact ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_lt_of_le hij h) (by simp)
  rw [h1, h2, mul_one, mul_zero]; exact hc j₀

/-- Pairing `dualFromDiff c` with `x` equals `∑ j, c j * prefixSum (j.1 + 1) x`. -/
theorem sum_mul_dualFromDiff {d' : ℕ} (c : Fin d' → ℝ) (x : Fin (d' + 1) → ℝ) :
    ∑ i : Fin (d' + 1), dualFromDiff c i * x i =
      ∑ j : Fin d', c j * TauCeti.prefixSum (j.1 + 1) x := by
  simp only [dualFromDiff_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum := Convex.sum_fundamentalDualVec_mul_eq_prefixSum j.castSucc x
  rw [Fin.val_castSucc] at hsum; rw [← hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Score difference between `highestWeightConfig` and `hwExc a b` under `dualFromDiff c`. -/
theorem score_sub_hwExc {N twoS d' : ℕ} (hle : twoS ≤ N) (heven : Even (N - twoS))
    (hd : (N + twoS) / 2 ≤ d' + 1) (c : Fin d' → ℝ) (a b : ℕ) (hb_lt : b < d' + 1)
    (hab : a < b)
    (hpos : ((N - twoS) / 2 ≤ a ∧ a < (N + twoS) / 2 ∧ (N + twoS) / 2 ≤ b) ∨
      (a < (N - twoS) / 2 ∧ (N - twoS) / 2 ≤ b ∧ b < (N + twoS) / 2)) :
    (∑ i : Fin (d' + 1), dualFromDiff c i *
        (highestWeightConfig N twoS (d' + 1) hle heven hd).occVec i) -
      (∑ i : Fin (d' + 1), dualFromDiff c i *
        (hwExc hle heven hd a b hb_lt hab hpos).occVec i) =
      ∑ j : Fin d' with a ≤ j.1 ∧ j.1 < b, c j := by
  rw [sum_mul_dualFromDiff, sum_mul_dualFromDiff, ← Finset.sum_sub_distrib, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hwExc_prefixSum_occVec, highestWeightConfig_occVec_eq]
  split_ifs <;> first | omega | ring

/-- Two-ray decomposition inequality on `Fin d'` with `bad`-index cancellation. -/
theorem ray_decomp_le {d' : ℕ} {c P Q : Fin d' → ℝ} {bad : Finset (Fin d')}
    (hPQ_good : ∀ j, j ∉ bad → P j ≤ Q j)
    {r₁ r₂ : Fin d' → ℝ} {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hrem_nonneg : ∀ j, 0 ≤ c j - (α₁ * r₁ j + α₂ * r₂ j))
    (hrem_bad : ∀ j ∈ bad, c j - (α₁ * r₁ j + α₂ * r₂ j) = 0)
    (hr₁ : ∑ j, r₁ j * P j ≤ ∑ j, r₁ j * Q j)
    (hr₂ : ∑ j, r₂ j * P j ≤ ∑ j, r₂ j * Q j) :
    ∑ j, c j * P j ≤ ∑ j, c j * Q j := by
  let rem : Fin d' → ℝ := fun j ↦ c j - (α₁ * r₁ j + α₂ * r₂ j)
  have hrem_le : ∑ j, rem j * P j ≤ ∑ j, rem j * Q j := Finset.sum_le_sum fun j _ ↦ by
    by_cases hj : j ∈ bad
    · dsimp only [rem]; rw [hrem_bad j hj, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hPQ_good j hj) (hrem_nonneg j)
  have hsum_id : ∀ X : Fin d' → ℝ, ∑ j, c j * X j =
      ∑ j, rem j * X j + α₁ * ∑ j, r₁ j * X j + α₂ * ∑ j, r₂ j * X j := fun X ↦ by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, rem]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_id P, hsum_id Q]
  exact add_le_add (add_le_add hrem_le (mul_le_mul_of_nonneg_left hr₁ hα₁))
    (mul_le_mul_of_nonneg_left hr₂ hα₂)

/-- Equality of `SpinConfigState`s sharing a multiplicity-1 orbital configuration. -/
theorem spinState_eq_of_occ_eq {N twoS d : ℕ} {s₁ s₂ : SpinConfigState N twoS d}
    (hocc : s₁.1.1 = s₂.1.1) (hm : spinMultiplicity twoS s₁.1.1 = 1) : s₁ = s₂ := by
  rcases s₁ with ⟨⟨c₁, hc₁⟩, ⟨m₁, hm₁⟩⟩; rcases s₂ with ⟨⟨c₂, hc₂⟩, ⟨m₂, hm₂⟩⟩
  change c₁ = c₂ at hocc; change spinMultiplicity twoS c₁ = 1 at hm; subst hocc
  have h1 : m₁ < 1 := hm ▸ hm₁; have h2 : m₂ < 1 := hm ▸ hm₂
  exact Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr
    ((Nat.lt_one_iff.mp h1).trans (Nat.lt_one_iff.mp h2).symm))

/-- Algebraic identity `2 ∑_{i < K} x_i + ∑_{K ≤ j < J} x_j = prefixSum K x + prefixSum J x`. -/
theorem two_mul_prefixSum_add_Ico_eq {d K J : ℕ} (hKJ : K ≤ J) (x : Fin d → ℝ) :
    2 * (∑ i : Fin d with i.1 < K, x i) + (∑ j : Fin d with K ≤ j.1 ∧ j.1 < J, x j) =
      TauCeti.prefixSum K x + TauCeti.prefixSum J x := by
  have hsplit : TauCeti.prefixSum J x =
      TauCeti.prefixSum K x + ∑ j : Fin d with K ≤ j.1 ∧ j.1 < J, x j := by
    simp only [TauCeti.prefixSum_def]
    rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    refine Finset.sum_congr (by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega)
      fun _ _ ↦ rfl
  rw [hsplit, ← TauCeti.prefixSum_def]; ring

/-- Six-band increment coefficient vector supported on indices near `K` and `J`. -/
def mkSixCoeff (d' K J : ℕ) (vKm2 vKm1 vK vJm1 vJ : ℝ) : Fin d' → ℝ := fun j ↦
  if j.1 = K - 2 then vKm2 else if j.1 = K - 1 then vKm1
  else if j.1 = K then vK else if j.1 = J - 2 then vK
  else if j.1 = J - 1 then vJm1 else if j.1 = J then vJ else 1

/-- Definitional expansion of `mkSixCoeff`. -/
theorem mkSixCoeff_def (d' K J : ℕ) (vKm2 vKm1 vK vJm1 vJ : ℝ) :
    mkSixCoeff d' K J vKm2 vKm1 vK vJm1 vJ = fun j ↦
      if j.1 = K - 2 then vKm2 else if j.1 = K - 1 then vKm1
      else if j.1 = K then vK else if j.1 = J - 2 then vK
      else if j.1 = J - 1 then vJm1 else if j.1 = J then vJ else 1 := by
  delta mkSixCoeff; rfl

/-- Coordinate evaluation of `mkSixCoeff`. -/
@[simp, grind =]
theorem mkSixCoeff_apply (d' K J : ℕ) (vKm2 vKm1 vK vJm1 vJ : ℝ) (j : Fin d') :
    mkSixCoeff d' K J vKm2 vKm1 vK vJm1 vJ j =
      if j.1 = K - 2 then vKm2 else if j.1 = K - 1 then vKm1
      else if j.1 = K then vK else if j.1 = J - 2 then vK
      else if j.1 = J - 1 then vJm1 else if j.1 = J then vJ else 1 := by
  rw [mkSixCoeff_def]

/-- Positivity of `mkSixCoeff` when all five band parameters are positive. -/
theorem mkSixCoeff_pos {d' K J : ℕ} {vKm2 vKm1 vK vJm1 vJ : ℝ}
    (h1 : 0 < vKm2) (h2 : 0 < vKm1) (h3 : 0 < vK) (h4 : 0 < vJm1) (h5 : 0 < vJ)
    (j : Fin d') : 0 < mkSixCoeff d' K J vKm2 vKm1 vK vJm1 vJ j := by
  rw [mkSixCoeff_apply]
  split_ifs <;> first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact zero_lt_one

end LowestExcitations

end Papers.arxiv_2412_01805
