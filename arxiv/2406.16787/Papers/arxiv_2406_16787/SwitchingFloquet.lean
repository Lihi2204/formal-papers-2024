module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maisha Islam Sejunti, Dane Taylor, Naoki
   Masuda, "A Parrondo paradox in susceptible-infectious-susceptible dynamics over periodic
   temporal networks", arXiv:2406.16787 (v3), https://arxiv.org/abs/2406.16787, DOI:
   https://doi.org/10.1016/j.mbs.2024.109336. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16787.FloquetTheory

import PaperLib.Analysis.ODE.Compartmental
import PaperLib.Analysis.ODE.PiecewiseSmooth
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2406_16787.StaticSIS

/-!
# Floquet Theory for Periodic Switching Linear Systems and SIS Monodromy

Formalization of Appendix B (`\label{sec:flo}`, Remark B.4) and Section 2.3 Eq. (16) of
`manuscript_final.tex` (`arXiv:2406.16787v3`).

## Main declarations

* `stagePrefixProd`, `switchingMonodromy`, `switchingPropagator`: stage prefix products,
  switching monodromy matrix $\tilde{\mathbf{M}} = \prod_{\ell'=\ell}^1 e^{\tau_{\ell'}
  \mathbf{M}^{(\ell')}}$, and fundamental propagator $\mathbf{X}_{\mathrm{switch}}(t)$.
* `eq_switchingPropagator_mulVec`, `eq_switchingPropagator_mul`,
  `floquet_piece_switch_monodromy`: uniqueness of continuous right-differentiable switching
  solutions and Floquet's theorem for switching linear systems
  (Theorem B.3).
* `switching_asymptotic_stability_tfae`: equivalence between asymptotic stability of switching
  linear systems, Schur stability of `switchingMonodromy`, spectral radius `< 1`, and negative
  largest Floquet exponent.
* `staticLinMatrix_switchingMatrix`, `switchingMonodromy_staticLinMatrix_eq`,
  `monodromySwitchMatrix_eq_monodromySwitch`,
  `isTemporalLinearSISSol_eq_switchingPropagator_mulVec`,
  `temporalLinearSISSol_tendsto_zero_iff_largestFloquetExponent_lt_zero`: Remark B.4 factoring
  $e^{-\mu T}$ and exact linearized switching SIS stability characterization.
-/

public section

open Filter Topology
open scoped BigOperators ENNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2406_16787

/-! ### 1. Switching Linear Systems and Monodromy (Theorem B.3, Remark B.4, Eqs. (15)--(16)) -/

section SwitchingFloquet

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Prefix product `exp (tau_{m-1} M_{m-1}) * ... * exp (tau_0 M_0)` of the first `m` stages. -/
noncomputable def stagePrefixProd (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    ℕ → Matrix ι ι ℝ
  | 0 => 1
  | m + 1 =>
    if h : m < k then NormedSpace.exp (tau ⟨m, h⟩ • M ⟨m, h⟩) * stagePrefixProd M tau m
    else stagePrefixProd M tau m

/-- Zero-stage prefix product equals the identity matrix. -/
@[simp]
theorem stagePrefixProd_zero (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    stagePrefixProd M tau 0 = 1 := by rfl

/-- One-step prefix product recursion on stage `l : Fin k`. -/
theorem stagePrefixProd_succ (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (l : Fin k) :
    stagePrefixProd M tau (l.val + 1) =
      NormedSpace.exp (tau l • M l) * stagePrefixProd M tau l.val := by
  have hl : l.val < k := l.isLt
  rw [stagePrefixProd, dite_eq_left hl, show (⟨l.val, hl⟩ : Fin k) = l from Fin.ext rfl]

/-- Step-index beyond `k` keeps `stagePrefixProd` constant. -/
theorem stagePrefixProd_succ_of_le (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    {m : ℕ} (hm : k ≤ m) :
    stagePrefixProd M tau (m + 1) = stagePrefixProd M tau m := by
  rw [stagePrefixProd, dite_eq_right (Nat.not_lt.mpr hm)]

/-- Every prefix product `stagePrefixProd M tau m` is invertible. -/
theorem isUnit_stagePrefixProd (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) (m : ℕ) :
    IsUnit (stagePrefixProd M tau m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < k
    · rw [stagePrefixProd, dite_eq_left hm]; exact (NormedSpace.isUnit_exp _).mul ih
    · rw [stagePrefixProd, dite_eq_right hm]; exact ih

/-- Monodromy matrix `exp(tau_{k-1} M_{k-1}) * ... * exp(tau_0 M_0)`. -/
noncomputable def switchingMonodromy (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    Matrix ι ι ℝ :=
  ((List.ofFn fun l : Fin k ↦ NormedSpace.exp (tau l • M l)).reverse).prod

theorem switchingMonodromy_def (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    switchingMonodromy M tau =
      ((List.ofFn fun l : Fin k ↦ NormedSpace.exp (tau l • M l)).reverse).prod := by rfl

private theorem take_reverse_prod_eq_stagePrefixProd (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (m : ℕ) :
    (((List.ofFn fun l : Fin k ↦ NormedSpace.exp (tau l • M l)).take m).reverse).prod =
      stagePrefixProd M tau m := by
  let L : List (Matrix ι ι ℝ) := List.ofFn fun l : Fin k ↦ NormedSpace.exp (tau l • M l)
  have hlen : L.length = k := List.length_ofFn
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < k
    · have htake : L.take (m + 1) = L.take m ++ [L[m]'(hlen ▸ hm)] :=
        (List.take_concat_get' L m (hlen ▸ hm)).symm
      have hget : L[m]'(hlen ▸ hm) = NormedSpace.exp (tau ⟨m, hm⟩ • M ⟨m, hm⟩) := by simp [L]
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.prod_cons, hget, ih, stagePrefixProd, dite_eq_left hm]
    · have hge : L.length ≤ m := hlen ▸ Nat.le_of_not_lt hm
      change (L.take (m + 1)).reverse.prod = stagePrefixProd M tau (m + 1)
      rw [List.take_of_length_le (hge.trans (Nat.le_succ m))]
      rw [List.take_of_length_le hge] at ih
      rw [ih, stagePrefixProd, dite_eq_right hm]

/-- Full-cycle prefix product equals `switchingMonodromy M tau`. -/
theorem stagePrefixProd_eq_switchingMonodromy (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    stagePrefixProd M tau k = switchingMonodromy M tau := by
  have h := take_reverse_prod_eq_stagePrefixProd M tau k
  rw [List.take_of_length_le (by simp)] at h
  rw [switchingMonodromy_def, h]

/-- The switching monodromy matrix `switchingMonodromy M tau` is invertible. -/
theorem isUnit_switchingMonodromy (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ) :
    IsUnit (switchingMonodromy M tau) := by
  rw [← stagePrefixProd_eq_switchingMonodromy]; exact isUnit_stagePrefixProd M tau k

/-- Fundamental propagator matrix `X_switch(t)` of `X' = switchingMatrix M tau t * X` on `ℝ`. -/
noncomputable def switchingPropagator [NeZero k] (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (t : ℝ) : Matrix ι ι ℝ :=
  let T := switchingPeriod tau
  let n := ⌊t / T⌋
  let rem := t - (n : ℝ) * T
  let l := switchingSlotIndex tau t
  let u := (isUnit_switchingMonodromy M tau).unit
  NormedSpace.exp ((rem - switchingSlotStart tau l) • M l) * stagePrefixProd M tau l.val *
    ((u ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)

theorem switchingPropagator_def [NeZero k] (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (t : ℝ) :
    switchingPropagator M tau t =
      let T := switchingPeriod tau
      let n := ⌊t / T⌋
      let rem := t - (n : ℝ) * T
      let l := switchingSlotIndex tau t
      let u := (isUnit_switchingMonodromy M tau).unit
      NormedSpace.exp ((rem - switchingSlotStart tau l) • M l) * stagePrefixProd M tau l.val *
        ((u ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) := by rfl

private theorem switchingSlotIndex_zero [NeZero k] {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) :
    switchingSlotIndex tau 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  exact switchingSlotIndex_eq_of_Ico htau (by rw [switchingSlotStart_zero])
    (by rw [switchingSlotStart_zero, zero_add]; exact htau 0)

/-- At `t = 0`, `switchingPropagator M tau 0 = 1`. -/
theorem switchingPropagator_zero [NeZero k] (M : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 < tau l) : switchingPropagator M tau 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rw [switchingPropagator_def]; dsimp only
  rw [zero_div, Int.floor_zero, Int.cast_zero, zero_mul, sub_zero, zpow_zero, Units.val_one,
    mul_one, switchingSlotIndex_zero htau, switchingSlotStart_zero, sub_zero, zero_smul,
    NormedSpace.exp_zero, Fin.val_zero, stagePrefixProd_zero, mul_one]

/-- Period-shift monodromy relation `X(t + T) = X(t) * switchingMonodromy M tau`. -/
theorem switchingPropagator_add_period [NeZero k] (M : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 < tau l) (t : ℝ) :
    switchingPropagator M tau (t + switchingPeriod tau) =
      switchingPropagator M tau t * switchingMonodromy M tau := by
  have hT : switchingPeriod tau ≠ 0 := (switchingPeriod_pos htau).ne'
  rw [switchingPropagator_def, switchingPropagator_def]; dsimp only
  have hfl : ⌊(t + switchingPeriod tau) / switchingPeriod tau⌋ =
      ⌊t / switchingPeriod tau⌋ + 1 := by rw [add_div, div_self hT, Int.floor_add_one]
  have hrem : t + switchingPeriod tau -
      ((⌊t / switchingPeriod tau⌋ + 1 : ℤ) : ℝ) * switchingPeriod tau =
      t - (⌊t / switchingPeriod tau⌋ : ℝ) * switchingPeriod tau := by push_cast; ring
  rw [hfl, hrem, switchingSlotIndex_periodic hT t, zpow_add_one, Units.val_mul,
    IsUnit.unit_spec]; simp only [Matrix.mul_assoc]

/-- Evaluation at one full period `T = switchingPeriod tau` yields `switchingMonodromy M tau`. -/
theorem switchingPropagator_period [NeZero k] (M : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 < tau l) :
    switchingPropagator M tau (switchingPeriod tau) = switchingMonodromy M tau := by
  simpa only [zero_add, one_mul] using (switchingPropagator_add_period M htau 0).trans
    (by rw [switchingPropagator_zero M htau, Matrix.one_mul])

/-- Multi-period shift `X(r + n * T) = X(r) * switchingMonodromy M tau ^ n` for `n : ℕ`. -/
theorem switchingPropagator_natCast_mul_add [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℕ) (r : ℝ) :
    switchingPropagator M tau (r + (n : ℝ) * switchingPeriod tau) =
      switchingPropagator M tau r * switchingMonodromy M tau ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [show r + ((m + 1 : ℕ) : ℝ) * switchingPeriod tau =
        (r + (m : ℝ) * switchingPeriod tau) + switchingPeriod tau by push_cast; ring,
      switchingPropagator_add_period M htau, ih, pow_succ, Matrix.mul_assoc]

/-- Pointwise invertibility of `switchingPropagator M tau t`. -/
theorem isUnit_switchingPropagator [NeZero k] (M : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (t : ℝ) : IsUnit (switchingPropagator M tau t) := by
  rw [switchingPropagator_def]; dsimp only
  exact ((NormedSpace.isUnit_exp _).mul (isUnit_stagePrefixProd M tau _)).mul (Units.isUnit _)

private theorem switchingPropagator_eq_on_slot_Ico [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℤ) {l : Fin k} {s : ℝ}
    (hlo : (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l ≤ s)
    (hhi : s < (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l) :
    switchingPropagator M tau s =
      NormedSpace.exp ((s - ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)) • M l) *
        stagePrefixProd M tau l.val *
        (((isUnit_switchingMonodromy M tau).unit ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) := by
  have hT : 0 < switchingPeriod tau := switchingPeriod_pos htau
  have hnonneg : ∀ j, 0 ≤ tau j := fun j ↦ (htau j).le
  have hs0 : 0 ≤ switchingSlotStart tau l := switchingSlotStart_nonneg hnonneg l
  have hsT : switchingSlotStart tau l + tau l ≤ switchingPeriod tau :=
    switchingSlotStart_add_le_switchingPeriod hnonneg l
  have hfl : ⌊s / switchingPeriod tau⌋ = n :=
    Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hT).mpr (by linarith), (div_lt_iff₀ hT).mpr (by nlinarith)⟩
  rw [switchingPropagator_def]; dsimp only
  rw [hfl, switchingSlotIndex_eq_of_mem htau n hlo hhi,
    show s - (n : ℝ) * switchingPeriod tau - switchingSlotStart tau l =
      s - ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) by ring]

private theorem switchingPropagator_eq_at_slot_end [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℤ) (l : Fin k) :
    switchingPropagator M tau
        ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l) =
      NormedSpace.exp (tau l • M l) * stagePrefixProd M tau l.val *
        (((isUnit_switchingMonodromy M tau).unit ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  rcases Fin.eq_or_lt_of_le (Fin.le_last l) with hlast | hlt
  · subst hlast
    have hend : (n : ℝ) * switchingPeriod tau + switchingSlotStart tau (Fin.last m) +
        tau (Fin.last m) = ((n + 1 : ℤ) : ℝ) * switchingPeriod tau := by
      have := switchingSlotStart_last_add (tau := tau); push_cast; linarith
    have hmono : (((isUnit_switchingMonodromy M tau).unit : Matrix ι ι ℝ)) =
        stagePrefixProd M tau (m + 1) :=
      (IsUnit.unit_spec _).trans (stagePrefixProd_eq_switchingMonodromy M tau).symm
    rw [hend, switchingPropagator_eq_on_slot_Ico M htau (n + 1)
        (by rw [switchingSlotStart_zero, add_zero])
        (by rw [switchingSlotStart_zero, add_zero]; exact lt_add_of_pos_right _ (htau 0)),
      switchingSlotStart_zero, add_zero, sub_self, zero_smul, NormedSpace.exp_zero, Fin.val_zero,
      stagePrefixProd_zero, one_mul, one_mul, add_comm n 1, zpow_add, zpow_one, Units.val_mul,
      hmono, show m + 1 = (Fin.last m).val + 1 from rfl, stagePrefixProd_succ, Matrix.mul_assoc]
  · let j : Fin m := ⟨l.val, hlt⟩
    rw [show (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l =
        (n : ℝ) * switchingPeriod tau + switchingSlotStart tau j.succ by
          rw [switchingSlotStart_succ, show j.castSucc = l from Fin.ext rfl]; ring,
      switchingPropagator_eq_on_slot_Ico M htau n le_rfl (lt_add_of_pos_right _ (htau _)),
      sub_self, zero_smul, NormedSpace.exp_zero, one_mul, show j.succ.val = l.val + 1 from rfl,
      stagePrefixProd_succ]

/-- Explicit closed-slot exponential formula for `switchingPropagator` on
`[n * T + start l, n * T + start l + tau l]`. -/
theorem switchingPropagator_eq_on_slot_Icc [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℤ) (l : Fin k) {s : ℝ}
    (hs : s ∈ Set.Icc ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)
      ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l)) :
    switchingPropagator M tau s =
      NormedSpace.exp ((s - ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)) • M l) *
        stagePrefixProd M tau l.val *
        (((isUnit_switchingMonodromy M tau).unit ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ) := by
  rcases lt_or_eq_of_le hs.2 with hlt | rfl
  · exact switchingPropagator_eq_on_slot_Ico M htau n hs.1 hlt
  · rw [show (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l -
        ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) = tau l by ring]
    exact switchingPropagator_eq_at_slot_end M htau n l

private theorem continuousOn_switchingPropagator_period_Icc [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℤ) :
    ContinuousOn (switchingPropagator M tau)
      (Set.Icc ((n : ℝ) * switchingPeriod tau) (((n + 1 : ℤ) : ℝ) * switchingPeriod tau)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let T := switchingPeriod tau
  have hslot_Icc (l : Fin (m + 1)) : ContinuousOn (switchingPropagator M tau)
      (Set.Icc ((n : ℝ) * T + switchingSlotStart tau l)
        ((n : ℝ) * T + switchingSlotStart tau l + tau l)) := by
    let a := (n : ℝ) * T + switchingSlotStart tau l
    have hF : Continuous (fun s : ℝ ↦
        NormedSpace.exp ((s - a) • M l) * stagePrefixProd M tau l.val *
          (((isUnit_switchingMonodromy M tau).unit ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)) :=
      ((NormedSpace.exp_continuous.comp
        ((continuous_id.sub continuous_const).smul continuous_const)).mul
        continuous_const).mul continuous_const
    exact hF.continuousOn.congr fun s hs ↦ switchingPropagator_eq_on_slot_Icc M htau n l hs
  have hslot : ∀ l : Fin (m + 1), ContinuousOn (switchingPropagator M tau)
      (Set.Icc ((n : ℝ) * T) ((n : ℝ) * T + switchingSlotStart tau l + tau l)) := fun l ↦ by
    induction l using Fin.induction with
    | zero => simpa [switchingSlotStart_zero] using hslot_Icc 0
    | succ j ih =>
      have hjoin : (n : ℝ) * T + switchingSlotStart tau j.castSucc + tau j.castSucc =
          (n : ℝ) * T + switchingSlotStart tau j.succ := by rw [switchingSlotStart_succ]; ring
      have h1 : (n : ℝ) * T ≤ (n : ℝ) * T + switchingSlotStart tau j.succ :=
        le_add_of_nonneg_right (switchingSlotStart_nonneg (fun i ↦ (htau i).le) j.succ)
      have h2 : (n : ℝ) * T + switchingSlotStart tau j.succ ≤
          (n : ℝ) * T + switchingSlotStart tau j.succ + tau j.succ :=
        le_add_of_nonneg_right (htau j.succ).le
      have hset : Set.Icc ((n : ℝ) * T) ((n : ℝ) * T + switchingSlotStart tau j.succ + tau j.succ) =
          Set.Icc ((n : ℝ) * T) ((n : ℝ) * T + switchingSlotStart tau j.succ) ∪
          Set.Icc ((n : ℝ) * T + switchingSlotStart tau j.succ)
            ((n : ℝ) * T + switchingSlotStart tau j.succ + tau j.succ) :=
        (Set.Icc_union_Icc_eq_Icc h1 h2).symm
      have ih' : ContinuousOn (switchingPropagator M tau)
          (Set.Icc ((n : ℝ) * T) ((n : ℝ) * T + switchingSlotStart tau j.succ)) := by
        rwa [hjoin] at ih
      rw [hset]
      exact ih'.union_of_isClosed (hslot_Icc j.succ) isClosed_Icc isClosed_Icc
  have hlast_eq : (n : ℝ) * T + switchingSlotStart tau (Fin.last m) + tau (Fin.last m) =
      ((n + 1 : ℤ) : ℝ) * T := by
    have := switchingSlotStart_last_add (tau := tau); push_cast; linarith
  simpa only [hlast_eq] using hslot (Fin.last m)

/-- Global continuity of `switchingPropagator M tau` on `ℝ` when all stage durations are
positive. -/
theorem continuous_switchingPropagator [NeZero k] (M : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ}
    (htau : ∀ l, 0 < tau l) : Continuous (switchingPropagator M tau) := by
  let T := switchingPeriod tau
  have hT : 0 < T := switchingPeriod_pos htau
  rw [continuous_iff_continuousAt]
  intro t
  let n : ℤ := ⌊t / T⌋
  have hn_lo : (n : ℝ) * T ≤ t := by
    have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / T)) hT.le
    rwa [div_mul_cancel₀ t hT.ne'] at h
  have hn_hi : t < ((n + 1 : ℤ) : ℝ) * T := by
    have h := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T)) hT
    rw [add_mul, one_mul, div_mul_cancel₀ t hT.ne'] at h; push_cast; linarith
  rcases lt_or_eq_of_le hn_lo with hlt | h_eq
  · exact (continuousOn_switchingPropagator_period_Icc M htau n).continuousAt
      (Icc_mem_nhds hlt hn_hi)
  · have h1 := continuousOn_switchingPropagator_period_Icc M htau (n - 1)
    rw [show ((n - 1 + 1 : ℤ) : ℝ) * T = (n : ℝ) * T by push_cast; ring] at h1
    have hle1 : ((n - 1 : ℤ) : ℝ) * T ≤ (n : ℝ) * T := by push_cast; linarith
    have hunion : Set.Icc (((n - 1 : ℤ) : ℝ) * T) (((n + 1 : ℤ) : ℝ) * T) =
        Set.Icc (((n - 1 : ℤ) : ℝ) * T) ((n : ℝ) * T) ∪
        Set.Icc ((n : ℝ) * T) (((n + 1 : ℤ) : ℝ) * T) :=
      (Set.Icc_union_Icc_eq_Icc hle1 (h_eq ▸ hn_hi.le)).symm
    have hcont_un : ContinuousOn (switchingPropagator M tau)
        (Set.Icc (((n - 1 : ℤ) : ℝ) * T) (((n + 1 : ℤ) : ℝ) * T)) := by
      rw [hunion]; exact h1.union_of_isClosed (continuousOn_switchingPropagator_period_Icc M htau n)
        isClosed_Icc isClosed_Icc
    rw [← h_eq]
    exact hcont_un.continuousAt (Icc_mem_nhds (by push_cast; linarith) (h_eq ▸ hn_hi))

/-- Right-hand differential equation for `switchingPropagator` on `Set.Ici t`. -/
theorem hasDerivWithinAt_switchingPropagator [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (t : ℝ) :
    HasDerivWithinAt (switchingPropagator M tau)
      (switchingMatrix M tau t * switchingPropagator M tau t) (Set.Ici t) t := by
  let T := switchingPeriod tau
  let n : ℤ := ⌊t / T⌋
  let l : Fin k := switchingSlotIndex tau t
  have hspec := switchingSlotIndex_spec htau t; dsimp only at hspec
  let a : ℝ := (n : ℝ) * T + switchingSlotStart tau l
  let b : ℝ := a + tau l
  have hta : a ≤ t := by dsimp only [a]; linarith [hspec.1]
  have htb : t < b := by dsimp only [a, b]; linarith [hspec.2]
  let F : ℝ → Matrix ι ι ℝ := fun s ↦
    NormedSpace.exp ((s - a) • M l) * stagePrefixProd M tau l.val *
      (((isUnit_switchingMonodromy M tau).unit ^ n : (Matrix ι ι ℝ)ˣ) : Matrix ι ι ℝ)
  have hF_deriv : HasDerivAt F (M l * F t) t := by
    have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((s - a) • M l))
        (M l * NormedSpace.exp ((t - a) • M l)) t := by
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      refine ((Matrix.hasDerivAt_exp_smul_const_apply (M l) (t - a) i j).comp t
        ((hasDerivAt_id t).sub_const a)).congr_deriv ?_
      rw [mul_one, (((Commute.refl (M l)).smul_left (t - a)).exp_left).eq]
    exact ((hexp.mul_const _).mul_const _).congr_deriv (by simp only [F, Matrix.mul_assoc])
  have hev : switchingPropagator M tau =ᶠ[𝓝[Set.Ici t] t] F := by
    rw [eventuallyEq_iff_exists_mem]
    refine ⟨Set.Ici t ∩ Set.Iio b, inter_mem_nhdsWithin _ (Iio_mem_nhds htb), fun s hs ↦ ?_⟩
    exact switchingPropagator_eq_on_slot_Ico M htau n (hta.trans hs.1) hs.2
  have hPt : switchingPropagator M tau t = F t :=
    switchingPropagator_eq_on_slot_Ico M htau n hta htb
  have hMt : switchingMatrix M tau t = M l := by rw [switchingMatrix_def]
  rw [hMt, hPt]
  exact hF_deriv.hasDerivWithinAt.congr_of_eventuallyEq hev hPt

/-- Right-hand vector ODE solution property for `s ↦ switchingPropagator M tau s *ᵥ x₀`. -/
theorem hasDerivWithinAt_switchingPropagator_mulVec [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (x₀ : ι → ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ switchingPropagator M tau s *ᵥ x₀)
      (switchingMatrix M tau t *ᵥ (switchingPropagator M tau t *ᵥ x₀)) (Set.Ici t) t := by
  have hX := hasDerivWithinAt_switchingPropagator M htau t
  rw [hasDerivWithinAt_pi]
  intro i
  have hsum := HasDerivWithinAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    ((hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp hX i) j).mul_const (x₀ j))
  exact hsum.congr_deriv (by
    change ((switchingMatrix M tau t * switchingPropagator M tau t) *ᵥ x₀) i =
      (switchingMatrix M tau t *ᵥ (switchingPropagator M tau t *ᵥ x₀)) i
    rw [Matrix.mulVec_mulVec])

private theorem eq_const_of_continuousOn_Icc_hasDerivWithinAt_Ici_zero {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hgd : ∀ s ∈ Set.Ico a b, HasDerivWithinAt g 0 (Set.Ici s) s)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : g t = g a := by
  have hge := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc (g := fun u ↦ g u - g a)
    (g' := fun _ ↦ 0) (hg.sub continuousOn_const) (by simp)
    (fun s hs ↦ by simpa using (hgd s hs).sub_const (g a)) (fun _ _ _ ↦ le_rfl) t ht
  have hle := ODE.nonneg_of_hasDerivWithinAt_nonneg_when_neg_Icc (g := fun u ↦ g a - g u)
    (g' := fun _ ↦ 0) (continuousOn_const.sub hg) (by simp)
    (fun s hs ↦ by
      simpa only [sub_zero] using (hasDerivWithinAt_const s (Set.Ici s) (g a)).fun_sub (hgd s hs))
    (fun _ _ _ ↦ le_rfl) t ht
  linarith

private theorem eq_exp_smul_mulVec_on_slot_Icc [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) {x : ℝ → ι → ℝ}
    (hcont : ContinuousOn x (Set.Ici 0))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (switchingMatrix M tau t *ᵥ x t) (Set.Ici t) t)
    (n : ℕ) (l : Fin k) {s : ℝ}
    (hs : s ∈ Set.Icc ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)
      ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l)) :
    x s = NormedSpace.exp
        ((s - ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)) • M l) *ᵥ
      x ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) := by
  let a : ℝ := (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l
  have hnonneg : ∀ j, 0 ≤ tau j := fun j ↦ (htau j).le
  have ha0 : 0 ≤ a := add_nonneg (mul_nonneg (Nat.cast_nonneg n) (switchingPeriod_nonneg hnonneg))
    (switchingSlotStart_nonneg hnonneg l)
  let F : ℝ → Matrix ι ι ℝ := fun u ↦ NormedSpace.exp ((a - u) • M l)
  let g : ℝ → ι → ℝ := fun u ↦ F u *ᵥ x u
  have hF_cont : Continuous F := NormedSpace.exp_continuous.comp
    ((continuous_const.sub continuous_id).smul continuous_const)
  have hg_cont : ContinuousOn g (Set.Icc a (a + tau l)) := by
    refine continuousOn_pi.2 fun i ↦ ?_
    have hprod (j : ι) : ContinuousOn (fun u ↦ F u i j * x u j) (Set.Icc a (a + tau l)) :=
      ((continuous_apply_apply i j).comp hF_cont).continuousOn.mul
        ((continuous_apply j).comp_continuousOn (hcont.mono fun _ hu ↦ ha0.trans hu.1))
    change ContinuousOn (fun u ↦ ∑ j : ι, F u i j * x u j) (Set.Icc a (a + tau l))
    fun_prop
  have hg_deriv : ∀ u ∈ Set.Ico a (a + tau l), HasDerivWithinAt g 0 (Set.Ici u) u := by
    intro u hu
    have hx_u : HasDerivWithinAt x (M l *ᵥ x u) (Set.Ici u) u :=
      switchingMatrix_eq_of_mem M htau n hu.1 hu.2 ▸ hderiv u (ha0.trans hu.1)
    simpa only [g, F, sub_self, Matrix.mulVec_zero] using
      hasDerivWithinAt_exp_sub_mulVec (M l) a hx_u
  have hgs : g s = x a := by
    ext i
    have hgi := eq_const_of_continuousOn_Icc_hasDerivWithinAt_Ici_zero
      (continuousOn_pi.1 hg_cont i)
      (fun u hu ↦ by simpa using hasDerivWithinAt_pi.mp (hg_deriv u hu) i) hs
    simpa [g, F, NormedSpace.exp_zero, Matrix.one_mulVec] using hgi
  have hmul := congrArg (NormedSpace.exp ((s - a) • M l) *ᵥ ·) hgs
  have hcomm : Commute ((s - a) • M l) ((a - s) • M l) :=
    ((Commute.refl (M l)).smul_left _).smul_right _
  rw [Matrix.mulVec_mulVec, ← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul,
    show (s - a) + (a - s) = 0 by ring, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at hmul
  exact hmul

private theorem switchingPropagator_mulVec_on_slot_Icc [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℤ) (l : Fin k) {s : ℝ}
    (hs : s ∈ Set.Icc ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)
      ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l)) (v : ι → ℝ) :
    switchingPropagator M tau s *ᵥ v =
      NormedSpace.exp ((s - ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)) • M l) *ᵥ
        (switchingPropagator M tau
          ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) *ᵥ v) := by
  have hstart := switchingPropagator_eq_on_slot_Icc M htau n l ⟨le_rfl, by linarith [htau l]⟩
  rw [sub_self, zero_smul, NormedSpace.exp_zero, one_mul] at hstart
  rw [switchingPropagator_eq_on_slot_Icc M htau n l hs, hstart, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

private theorem switchingPropagator_mulVec_on_slot_nat_Icc [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) (n : ℕ) (l : Fin k) {s : ℝ}
    (hs : s ∈ Set.Icc ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)
      ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l)) (v : ι → ℝ) :
    switchingPropagator M tau s *ᵥ v =
      NormedSpace.exp ((s - ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l)) • M l) *ᵥ
        (switchingPropagator M tau
          ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) *ᵥ v) := by
  simpa only [Int.cast_natCast] using
    switchingPropagator_mulVec_on_slot_Icc M htau (n : ℤ) l
      (by simpa only [Int.cast_natCast] using hs) v

/-- **Uniqueness of continuous right-differentiable switching linear ODE solutions.** -/
theorem eq_switchingPropagator_mulVec [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) {x : ℝ → ι → ℝ}
    (hcont : ContinuousOn x (Set.Ici 0))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x (switchingMatrix M tau t *ᵥ x t) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = switchingPropagator M tau t *ᵥ x 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  have hT : 0 < switchingPeriod tau := switchingPeriod_pos htau
  have hperiod_step : ∀ n : ℕ,
      x ((n : ℝ) * switchingPeriod tau) =
        switchingPropagator M tau ((n : ℝ) * switchingPeriod tau) *ᵥ x 0 →
      ∀ l : Fin (m + 1),
        x ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) =
          switchingPropagator M tau ((n : ℝ) * switchingPeriod tau + switchingSlotStart tau l) *ᵥ
            x 0 := by
    intro n hn l
    induction l using Fin.induction with
    | zero => simpa [switchingSlotStart_zero] using hn
    | succ j ih =>
      rw [show (n : ℝ) * switchingPeriod tau + switchingSlotStart tau j.succ =
          (n : ℝ) * switchingPeriod tau + switchingSlotStart tau j.castSucc + tau j.castSucc by
            rw [switchingSlotStart_succ]; ring,
        eq_exp_smul_mulVec_on_slot_Icc M htau hcont hderiv n j.castSucc
          ⟨by linarith [htau j.castSucc], le_rfl⟩, ih,
        ← switchingPropagator_mulVec_on_slot_nat_Icc M htau n j.castSucc
          ⟨by linarith [htau j.castSucc], le_rfl⟩]
  have hnat : ∀ n : ℕ, x ((n : ℝ) * switchingPeriod tau) =
      switchingPropagator M tau ((n : ℝ) * switchingPeriod tau) *ᵥ x 0 := by
    intro n
    induction n with
    | zero => simp [switchingPropagator_zero M htau, Matrix.one_mulVec]
    | succ n ihn =>
      rw [show ((n + 1 : ℕ) : ℝ) * switchingPeriod tau =
          (n : ℝ) * switchingPeriod tau + switchingSlotStart tau (Fin.last m) +
            tau (Fin.last m) by
            have := switchingSlotStart_last_add (tau := tau); push_cast; linarith,
        eq_exp_smul_mulVec_on_slot_Icc M htau hcont hderiv n (Fin.last m)
          ⟨by linarith [htau (Fin.last m)], le_rfl⟩, hperiod_step n ihn (Fin.last m),
        ← switchingPropagator_mulVec_on_slot_nat_Icc M htau n (Fin.last m)
          ⟨by linarith [htau (Fin.last m)], le_rfl⟩]
  let n : ℕ := ⌊t / switchingPeriod tau⌋₊
  let l : Fin (m + 1) := switchingSlotIndex tau t
  have hspec := switchingSlotIndex_spec htau t; dsimp only at hspec
  have hfl_eq : ((⌊t / switchingPeriod tau⌋ : ℤ) : ℝ) = (n : ℝ) := by
    have h1 : ⌊t / switchingPeriod tau⌋ = (n : ℤ) := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le (div_nonneg ht hT.le),
       by exact_mod_cast Nat.lt_floor_add_one (t / switchingPeriod tau)⟩
    rw [h1, Int.cast_natCast]
  have hlo : (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l ≤ t := by
    have := hspec.1; rw [hfl_eq] at this; linarith
  have hhi : t < (n : ℝ) * switchingPeriod tau + switchingSlotStart tau l + tau l := by
    have := hspec.2; rw [hfl_eq] at this; linarith
  rw [eq_exp_smul_mulVec_on_slot_Icc M htau hcont hderiv n l ⟨hlo, hhi.le⟩,
    hperiod_step n (hnat n) l, ← switchingPropagator_mulVec_on_slot_nat_Icc M htau n l
      ⟨hlo, hhi.le⟩]

/-- Uniqueness of continuous right-differentiable fundamental matrices for switching systems. -/
theorem eq_switchingPropagator_mul [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) {X : ℝ → Matrix ι ι ℝ}
    (hcont : ContinuousOn X (Set.Ici 0))
    (hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt X (switchingMatrix M tau t * X t) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    X t = switchingPropagator M tau t * X 0 := by
  ext i j
  have hcol_cont : ContinuousOn (fun s r ↦ X s r j) (Set.Ici 0) :=
    continuousOn_pi.2 fun r ↦
      (continuous_apply j).comp_continuousOn ((continuous_apply r).comp_continuousOn hcont)
  have hcol_deriv : ∀ s ≥ (0 : ℝ),
      HasDerivWithinAt (fun u r ↦ X u r j) (switchingMatrix M tau s *ᵥ (fun r ↦ X s r j))
        (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_pi.2 fun r ↦
      (hasDerivWithinAt_pi.mp (hasDerivWithinAt_pi.mp (hderiv s hs) r) j).congr_deriv rfl
  exact congrFun (eq_switchingPropagator_mulVec M htau hcol_cont hcol_deriv ht) i

/-- **Floquet's theorem for linear dynamical systems with switching matrices (Appendix B,
Theorem B.3).** -/
theorem floquet_piece_switch_monodromy [NeZero k] (M : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) :
    (∀ (X : ℝ → Matrix ι ι ℝ), ContinuousOn X (Set.Ici 0) →
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt X (switchingMatrix M tau t * X t) (Set.Ici t) t) →
      IsUnit (X 0) →
      let T := switchingPeriod tau
      let Mtilde := (X 0)⁻¹ * X T
      Mtilde = (X 0)⁻¹ * switchingMonodromy M tau * X 0 ∧
        (X 0 = 1 → X T = switchingMonodromy M tau) ∧
        ∀ t ≥ (0 : ℝ), X (t + T) = X t * Mtilde) ∧
    (∀ (x : ℝ → ι → ℝ), ContinuousOn x (Set.Ici 0) →
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (switchingMatrix M tau t *ᵥ x t) (Set.Ici t) t) →
      x (switchingPeriod tau) = switchingMonodromy M tau *ᵥ x 0 ∧
        ∀ n : ℕ, x ((n : ℝ) * switchingPeriod tau) = (switchingMonodromy M tau ^ n) *ᵥ x 0) := by
  have hT_nn : 0 ≤ switchingPeriod tau := (switchingPeriod_pos htau).le
  constructor
  · intro X hXc hXd hX0; dsimp only
    have hXT : X (switchingPeriod tau) = switchingMonodromy M tau * X 0 := by
      rw [eq_switchingPropagator_mul M htau hXc hXd hT_nn, switchingPropagator_period M htau]
    have hX0_mul : X 0 * (X 0)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv (X 0) ((Matrix.isUnit_iff_isUnit_det _).mp hX0)
    have hconj : (X 0)⁻¹ * X (switchingPeriod tau) =
        (X 0)⁻¹ * switchingMonodromy M tau * X 0 := by rw [hXT, Matrix.mul_assoc]
    refine ⟨hconj, fun h1 ↦ by simp [hXT, h1], fun t ht ↦ ?_⟩
    rw [eq_switchingPropagator_mul M htau hXc hXd (add_nonneg ht hT_nn),
      eq_switchingPropagator_mul M htau hXc hXd ht, switchingPropagator_add_period M htau t, hconj]
    calc switchingPropagator M tau t * switchingMonodromy M tau * X 0
        = switchingPropagator M tau t * (X 0 * (X 0)⁻¹) *
            switchingMonodromy M tau * X 0 := by rw [hX0_mul, Matrix.mul_one]
      _ = (switchingPropagator M tau t * X 0) *
            ((X 0)⁻¹ * switchingMonodromy M tau * X 0) := by simp only [Matrix.mul_assoc]
  · intro x hxc hxd
    refine ⟨by rw [eq_switchingPropagator_mulVec M htau hxc hxd hT_nn,
        switchingPropagator_period M htau], fun n ↦ ?_⟩
    rw [eq_switchingPropagator_mulVec M htau hxc hxd (mul_nonneg (Nat.cast_nonneg n) hT_nn)]
    simpa only [zero_add, one_mul, switchingPropagator_zero M htau, Matrix.one_mul] using
      congrArg (· *ᵥ x 0) (switchingPropagator_natCast_mul_add M htau n 0)

/-- **Floquet asymptotic stability equivalence for switching linear systems.** -/
theorem switching_asymptotic_stability_tfae [Nonempty ι] [NeZero k]
    (M : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) :
    let T := switchingPeriod tau
    let Mtilde := switchingMonodromy M tau
    List.TFAE [
      (∀ x : ℝ → ι → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (switchingMatrix M tau t *ᵥ x t) (Set.Ici t) t) →
        Tendsto x atTop (𝓝 0)),
      ∀ x₀ : ι → ℝ, Tendsto (fun t : ℝ ↦ switchingPropagator M tau t *ᵥ x₀) atTop (𝓝 0),
      ∀ x₀ : ι → ℝ, Tendsto (fun n : ℕ ↦ (Mtilde ^ n) *ᵥ x₀) atTop (𝓝 0),
      Tendsto (fun n : ℕ ↦ Mtilde ^ n) atTop (𝓝 0),
      spectralRadius ℂ (Mtilde.map Complex.ofReal) < 1,
      ∀ μ ∈ spectrum ℂ (Mtilde.map Complex.ofReal), ‖μ‖ < 1,
      Real.log (Matrix.perronRoot Mtilde) / T < 0
    ] := by
  intro T Mtilde
  have hT : 0 < T := switchingPeriod_pos htau
  have htail := isSchurStable_tfae_tail (Mtilde := Mtilde) (isUnit_switchingMonodromy M tau) hT
  tfae_have 1 ↔ 2 := by
    refine ⟨fun h x₀ ↦ h _ ((continuous_switchingPropagator M htau).matrix_mulVec
        continuous_const).continuousOn
      (fun t _ ↦ hasDerivWithinAt_switchingPropagator_mulVec M htau x₀ t), fun h x hxc hxd ↦ ?_⟩
    have hev : ∀ᶠ t : ℝ in atTop, x t = switchingPropagator M tau t *ᵥ x 0 :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦ eq_switchingPropagator_mulVec M htau hxc hxd ht
    exact (h (x 0)).congr' (hev.mono fun _ h ↦ h.symm)
  tfae_have 3 ↔ 4 := htail.out 1 2
  tfae_have 4 ↔ 5 := htail.out 2 3
  tfae_have 4 ↔ 6 := htail.out 2 4
  tfae_have 5 ↔ 7 := htail.out 3 5
  tfae_have 2 → 3 := fun h x₀ ↦ by
    refine ((h x₀).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hT)).congr fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hprop : switchingPropagator M tau ((n : ℝ) * T) = Mtilde ^ n := by
      simpa only [zero_add, one_mul] using
        (switchingPropagator_natCast_mul_add M htau n 0).trans
          (by rw [switchingPropagator_zero M htau, Matrix.one_mul])
    rw [hprop]
  tfae_have 5 → 2 := fun hrad x₀ ↦
    tendsto_mulVec_atTop_zero_of_period_pow_lt_one hT
      (continuous_switchingPropagator M htau).continuousOn
      (fun n r ↦ switchingPropagator_natCast_mul_add M htau n r) hrad x₀
  tfae_finish

omit [Fintype ι] in
/-- Switching matrix commutativity with `staticLinMatrix` (Remark B.4). -/
theorem staticLinMatrix_switchingMatrix [NeZero k] (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (beta mu t : ℝ) :
    staticLinMatrix (switchingMatrix A tau t) beta mu =
      switchingMatrix (fun l ↦ staticLinMatrix (A l) beta mu) tau t := by
  rw [staticLinMatrix_def, switchingMatrix_def, switchingMatrix_def, staticLinMatrix_def]

/-- Remark B.4: specializing `switchingMonodromy` gives `monodromySwitchMatrix`. -/
theorem switchingMonodromy_staticLinMatrix_eq (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (beta mu : ℝ) :
    switchingMonodromy (fun l ↦ staticLinMatrix (A l) beta mu) tau =
      monodromySwitchMatrix A tau beta mu := by
  rw [switchingMonodromy_def, monodromySwitchMatrix_def]

private theorem list_prod_smul_eq {M : Type*} [Monoid M] {α : Type*} [CommMonoid α]
    [MulAction α M] [SMulCommClass α M M] [IsScalarTower α M M] (L : List (α × M)) :
    (L.map fun p ↦ p.1 • p.2).prod = (L.map Prod.fst).prod • (L.map Prod.snd).prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.map_cons, List.prod_cons, ih]
    rw [smul_mul_assoc, mul_smul_comm, smul_smul]

/-- Equivalence between `monodromySwitchMatrix` (Eq. (16)) and `monodromySwitch`. -/
theorem monodromySwitchMatrix_eq_monodromySwitch (A : Fin k → Matrix ι ι ℝ) (tau : Fin k → ℝ)
    (beta mu : ℝ) :
    monodromySwitchMatrix A tau beta mu = monodromySwitch A tau beta mu := by
  rw [monodromySwitchMatrix_def, monodromySwitch_def]
  have hfactor (l : Fin k) :
      NormedSpace.exp (tau l • staticLinMatrix (A l) beta mu) =
        Real.exp (-(mu * tau l)) • NormedSpace.exp ((beta * tau l) • A l) := by
    have hsplit : tau l • staticLinMatrix (A l) beta mu =
        (beta * tau l) • A l + (-(mu * tau l)) • (1 : Matrix ι ι ℝ) := by
      rw [staticLinMatrix_def, smul_sub, smul_smul, smul_smul, mul_comm (tau l) beta,
        mul_comm (tau l) mu, sub_eq_add_neg, neg_smul]
    rw [hsplit, Matrix.exp_add_of_commute _ _ ((Commute.one_right _).smul_right _),
      Matrix.exp_smul_one, Matrix.mul_smul, Matrix.mul_one]
  let L : List (ℝ × Matrix ι ι ℝ) :=
    (List.ofFn fun l : Fin k ↦
      (Real.exp (-(mu * tau l)), NormedSpace.exp ((beta * tau l) • A l))).reverse
  have hmap1 :
      (List.ofFn fun l : Fin k ↦ NormedSpace.exp (tau l • staticLinMatrix (A l) beta mu)).reverse =
        L.map fun p ↦ p.1 • p.2 := by
    simp only [L, List.map_reverse, List.map_ofFn]
    exact congrArg List.reverse (congrArg List.ofFn (funext hfactor))
  have hscal : (L.map Prod.fst).prod = Real.exp (-(mu * switchingPeriod tau)) := by
    have hL1 : L.map Prod.fst = (List.ofFn fun l : Fin k ↦ Real.exp (-(mu * tau l))).reverse := by
      simp [L, Function.comp_def]
    rw [hL1, List.prod_reverse, List.prod_ofFn, ← Real.exp_sum, Finset.sum_neg_distrib,
      ← Finset.mul_sum, ← switchingPeriod_def]
  have hmap2 :
      (List.ofFn fun l : Fin k ↦ NormedSpace.exp ((beta * tau l) • A l)).reverse =
        L.map Prod.snd := by
    simp only [L, List.map_reverse, List.map_ofFn]; rfl
  rw [hmap1, list_prod_smul_eq, hmap2, hscal]

/-- Every solution `x` of `IsTemporalLinearSISSol` agrees on `[0, ∞)` with `switchingPropagator`
and maps `0 ↦ T` by `monodromySwitchMatrix` / `monodromySwitch`. -/
theorem isTemporalLinearSISSol_eq_switchingPropagator_mulVec [NeZero k] (A : Fin k → Matrix ι ι ℝ)
    {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l) {beta mu : ℝ} {x : ℝ → ι → ℝ}
    (hx : IsTemporalLinearSISSol A tau beta mu x) :
    (∀ t ≥ (0 : ℝ),
      x t = switchingPropagator (fun l ↦ staticLinMatrix (A l) beta mu) tau t *ᵥ x 0) ∧
    x (switchingPeriod tau) = monodromySwitchMatrix A tau beta mu *ᵥ x 0 ∧
    x (switchingPeriod tau) = monodromySwitch A tau beta mu *ᵥ x 0 := by
  rw [isTemporalLinearSISSol_iff] at hx
  have hderiv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt x
      (switchingMatrix (fun l ↦ staticLinMatrix (A l) beta mu) tau t *ᵥ x t) (Set.Ici t) t :=
    fun t ht ↦ by simpa only [staticLinMatrix_switchingMatrix] using hx.2 t ht
  have hprop : ∀ t ≥ (0 : ℝ),
      x t = switchingPropagator (fun l ↦ staticLinMatrix (A l) beta mu) tau t *ᵥ x 0 :=
    fun t ht ↦ eq_switchingPropagator_mulVec _ htau hx.1 hderiv ht
  have hT := hprop (switchingPeriod tau) (switchingPeriod_pos htau).le
  rw [switchingPropagator_period _ htau, switchingMonodromy_staticLinMatrix_eq] at hT
  exact ⟨hprop, hT, by rwa [monodromySwitchMatrix_eq_monodromySwitch] at hT⟩

/-- **Switching SIS stability characterization (Appendix B + Sec. 2.3).** -/
theorem temporalLinearSISSol_tendsto_zero_iff_largestFloquetExponent_lt_zero [Nonempty ι]
    [NeZero k] (A : Fin k → Matrix ι ι ℝ) {tau : Fin k → ℝ} (htau : ∀ l, 0 < tau l)
    (beta mu : ℝ) :
    (∀ x : ℝ → ι → ℝ, IsTemporalLinearSISSol A tau beta mu x → Tendsto x atTop (𝓝 0)) ↔
      largestFloquetExponent A tau beta mu < 0 := by
  let M : Fin k → Matrix ι ι ℝ := fun l ↦ staticLinMatrix (A l) beta mu
  have htfae := (switching_asymptotic_stability_tfae M htau).out 1 7
  rw [switchingMonodromy_staticLinMatrix_eq, monodromySwitchMatrix_eq_monodromySwitch,
    ← largestFloquetExponent_def] at htfae
  have hiff :
      (∀ x : ℝ → ι → ℝ, IsTemporalLinearSISSol A tau beta mu x → Tendsto x atTop (𝓝 0)) ↔
        ∀ x : ℝ → ι → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ≥ (0 : ℝ), HasDerivWithinAt x (switchingMatrix M tau t *ᵥ x t) (Set.Ici t) t) →
          Tendsto x atTop (𝓝 0) :=
    ⟨fun h x hxc hxd ↦ h x ((isTemporalLinearSISSol_iff A tau beta mu x).2 ⟨hxc, fun t ht ↦ by
        simpa only [staticLinMatrix_switchingMatrix] using hxd t ht⟩),
      fun h x hx ↦ h x ((isTemporalLinearSISSol_iff A tau beta mu x).1 hx).1 fun t ht ↦ by
        simpa only [staticLinMatrix_switchingMatrix] using
          ((isTemporalLinearSISSol_iff A tau beta mu x).1 hx).2 t ht⟩
  exact hiff.trans htfae

end SwitchingFloquet

end Papers.arxiv_2406_16787
