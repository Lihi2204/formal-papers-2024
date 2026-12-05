module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marieke Heidema, Henk van Waarde, Bart
   Besselink, "Learning in memristive electrical circuits", arXiv:2409.15136v1,
   https://arxiv.org/abs/2409.15136v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15136.Memristors

import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
# Reading Memristive Crossbar Arrays via Tri-Phase Voltage Pulses

Formalization of Section III (`Reading/voltageSources.tex`) and the tri-phase pulse waveform used
in Section V.A (`Applications/MatrixProduct.tex`) of H. M. Heidema, H. J. van Waarde, and
B. Besselink, *Learning in Memristive Electrical Circuits* (`arXiv:2409.15136`).

## Main declarations

- **Symmetric tri-phase pulse**: `pulseWave`, `pulseWave_def`, `pulseWave_at_center`,
  `pulseWave_eq_zero_of_lt`, `pulseWave_eq_zero_of_ge`, `pulseWave_eq_indicator_sum`,
  `intervalIntegrable_pulseWave`, `integral_pulseWave_of_le`, `integral_pulseWave_at_center`,
  `integral_pulseWave_of_ge`.
- **Reading schedules and horizon**: `IsReadingSchedule`, `isReadingSchedule_def`,
  `isReadingSchedule_iff`, `isReadingSchedule_of_succ_step`, `canonicalReadingTimes`,
  `isReadingSchedule_canonicalReadingTimes`, `readingHorizon`, `readingHorizon_def`,
  `readingHorizon_nonneg`, `le_readingHorizon`.
- **Reading input and solution to the reading problem**: `readingInput`, `readingInput_def`,
  `readingInput_inl`, `readingInput_inr`, `readingInput_at_sample`,
  `intervalIntegrable_readingInput`, `crossbarFlux_readingInput_at_sample`,
  `crossbarFlux_readingInput_at_horizon`, `readingCurrent_at_sample`,
  `readingInput_consistentMemductances_eq_singleton`, `readingInput_solves_readingProblem`,
  `IsCrossbarMemristorArray.initial_flux_eq_of_consistent_readingInput`.

## Source correspondence

- `Reading/voltageSources.tex`: Eq. `\eqref{eqn: V reading}` (`pulseWave`, `readingInput`),
  reading schedule condition (`IsReadingSchedule`, `isReadingSchedule_of_succ_step`,
  `canonicalReadingTimes`, `readingHorizon`), Eq. `\eqref{eqn: flux property}`
  (`crossbarFlux_readingInput_at_sample`, `crossbarFlux_readingInput_at_horizon`),
  Eq. `\eqref{eqn: reading}` at sample times (`readingCurrent_at_sample`), and
  Theorem `\label{thm: reading}` (`readingInput_consistentMemductances_eq_singleton`,
  `readingInput_solves_readingProblem`,
  `IsCrossbarMemristorArray.initial_flux_eq_of_consistent_readingInput`).
- `Applications/MatrixProduct.tex`: Eq. `\eqref{eqn: application 1}` (`pulseWave` with general
  amplitude `a` and center `s`).

-/

@[expose] public section

namespace Papers.arxiv_2409_15136

open scoped Matrix

/-! ### 1. Symmetric tri-phase pulse -/

/-- Symmetric zero-integral tri-phase pulse of half-width `τ` centered at `s` with peak amplitude
`a`: `-a` on `[s - 2τ, s - τ)`, `a` on `[s - τ, s + τ)`, `-a` on `[s + τ, s + 2τ)`, and `0`
elsewhere. -/
noncomputable def pulseWave (τ s a t : ℝ) : ℝ :=
  if s - 2 * τ ≤ t ∧ t < s - τ then -a
  else if s - τ ≤ t ∧ t < s + τ then a
  else if s + τ ≤ t ∧ t < s + 2 * τ then -a
  else 0

theorem pulseWave_def (τ s a t : ℝ) :
    pulseWave τ s a t =
      if s - 2 * τ ≤ t ∧ t < s - τ then -a
      else if s - τ ≤ t ∧ t < s + τ then a
      else if s + τ ≤ t ∧ t < s + 2 * τ then -a
      else 0 := rfl

@[simp]
theorem pulseWave_at_center {τ s a : ℝ} (hτ : 0 < τ) : pulseWave τ s a s = a := by
  have h : s - τ ≤ s ∧ s < s + τ := ⟨by linarith, by linarith⟩
  simp [pulseWave_def, h]

/-- Outside the left edge `[s - 2τ, ∞)`, the tri-phase pulse vanishes. -/
theorem pulseWave_eq_zero_of_lt {τ s a t : ℝ} (ht : t < s - 2 * τ) :
    pulseWave τ s a t = 0 := by
  rw [pulseWave_def]
  split_ifs <;> linarith

/-- At and beyond `s + 2τ`, the tri-phase pulse vanishes. -/
theorem pulseWave_eq_zero_of_ge {τ s a t : ℝ} (ht : s + 2 * τ ≤ t) :
    pulseWave τ s a t = 0 := by
  rw [pulseWave_def]
  split_ifs <;> linarith

private theorem pulseWave_eq_neg_of_mem_left {τ s a t : ℝ} (h1 : s - 2 * τ ≤ t)
    (h2 : t < s - τ) : pulseWave τ s a t = -a := by
  have h : s - 2 * τ ≤ t ∧ t < s - τ := ⟨h1, h2⟩
  simp [pulseWave_def, h]

private theorem pulseWave_eq_of_mem_center {τ s a t : ℝ} (h1 : s - τ ≤ t)
    (h2 : t < s + τ) : pulseWave τ s a t = a := by
  have hb : s - τ ≤ t ∧ t < s + τ := ⟨h1, h2⟩
  simp [pulseWave_def, hb]

private theorem pulseWave_eq_neg_of_mem_right {τ s a t : ℝ} (h1 : s + τ ≤ t)
    (h2 : t < s + 2 * τ) : pulseWave τ s a t = -a := by
  have hc : s + τ ≤ t ∧ t < s + 2 * τ := ⟨h1, h2⟩
  simp [pulseWave_def, hc]

/-- Decomposition of `pulseWave τ s a` as a sum of three half-open interval indicators. -/
theorem pulseWave_eq_indicator_sum (τ s a : ℝ) :
    pulseWave τ s a =
      Set.indicator (Set.Ico (s - 2 * τ) (s - τ)) (fun _ ↦ -a) +
        Set.indicator (Set.Ico (s - τ) (s + τ)) (fun _ ↦ a) +
        Set.indicator (Set.Ico (s + τ) (s + 2 * τ)) (fun _ ↦ -a) := by
  funext t
  simp only [Pi.add_apply, Set.indicator_apply, Set.mem_Ico, pulseWave_def]
  split_ifs <;> linarith

private theorem intervalIntegrable_indicator_Ico (p q v c d : ℝ) :
    IntervalIntegrable (Set.indicator (Set.Ico p q) (fun _ : ℝ ↦ v))
      MeasureTheory.volume c d :=
  ⟨(intervalIntegrable_const (c := v)).1.indicator measurableSet_Ico,
    (intervalIntegrable_const (c := v)).2.indicator measurableSet_Ico⟩

/-- The tri-phase pulse `pulseWave τ s a` is interval integrable on every real interval. -/
theorem intervalIntegrable_pulseWave (τ s a c d : ℝ) :
    IntervalIntegrable (pulseWave τ s a) MeasureTheory.volume c d := by
  rw [pulseWave_eq_indicator_sum]
  exact ((intervalIntegrable_indicator_Ico (s - 2 * τ) (s - τ) (-a) c d).add
    (intervalIntegrable_indicator_Ico (s - τ) (s + τ) a c d)).add
    (intervalIntegrable_indicator_Ico (s + τ) (s + 2 * τ) (-a) c d)

/-- The integral of `pulseWave τ s a` over `[0, T]` vanishes whenever `0 ≤ T ≤ s - 2τ`. -/
theorem integral_pulseWave_of_le {τ s a T : ℝ} (hT0 : 0 ≤ T) (hT : T ≤ s - 2 * τ) :
    ∫ u in (0 : ℝ)..T, pulseWave τ s a u = 0 := by
  rw [intervalIntegral.integral_congr_Ioo_of_le hT0
    (fun u hu ↦ pulseWave_eq_zero_of_lt (lt_of_lt_of_le hu.2 hT))]
  simp

/-- The integral of `pulseWave τ s a` from `0` to the center `s` vanishes whenever `τ > 0` and
`2τ ≤ s`. -/
theorem integral_pulseWave_at_center {τ s a : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s) :
    ∫ u in (0 : ℝ)..s, pulseWave τ s a u = 0 := by
  have h01 : ∫ u in (0 : ℝ)..(s - 2 * τ), pulseWave τ s a u = 0 :=
    integral_pulseWave_of_le (by linarith) le_rfl
  have h12 : ∫ u in (s - 2 * τ)..(s - τ), pulseWave τ s a u = -(τ * a) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      (fun u hu ↦ pulseWave_eq_neg_of_mem_left hu.1.le hu.2)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h23 : ∫ u in (s - τ)..s, pulseWave τ s a u = τ * a := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      (fun u hu ↦ pulseWave_eq_of_mem_center hu.1.le (lt_trans hu.2 (by linarith)))]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pulseWave τ s a 0 (s - 2 * τ))
    (intervalIntegrable_pulseWave τ s a (s - 2 * τ) (s - τ))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pulseWave τ s a 0 (s - τ))
    (intervalIntegrable_pulseWave τ s a (s - τ) s)
  linarith

/-- The integral of `pulseWave τ s a` over `[0, T]` vanishes whenever `τ > 0`, `2τ ≤ s`, and
`s + 2τ ≤ T`. -/
theorem integral_pulseWave_of_ge {τ s a T : ℝ} (hτ : 0 < τ) (hs : 2 * τ ≤ s)
    (hT : s + 2 * τ ≤ T) :
    ∫ u in (0 : ℝ)..T, pulseWave τ s a u = 0 := by
  have h0s : ∫ u in (0 : ℝ)..s, pulseWave τ s a u = 0 :=
    integral_pulseWave_at_center hτ hs
  have hs1 : ∫ u in s..(s + τ), pulseWave τ s a u = τ * a := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      (fun u hu ↦ pulseWave_eq_of_mem_center (by linarith [hu.1]) hu.2)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h12 : ∫ u in (s + τ)..(s + 2 * τ), pulseWave τ s a u = -(τ * a) := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      (fun u hu ↦ pulseWave_eq_neg_of_mem_right hu.1.le hu.2)]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2T : ∫ u in (s + 2 * τ)..T, pulseWave τ s a u = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hT
      (fun u hu ↦ pulseWave_eq_zero_of_ge hu.1.le)]
    simp
  have ha := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pulseWave τ s a 0 s)
    (intervalIntegrable_pulseWave τ s a s (s + τ))
  have hb := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pulseWave τ s a 0 (s + τ))
    (intervalIntegrable_pulseWave τ s a (s + τ) (s + 2 * τ))
  have hc := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_pulseWave τ s a 0 (s + 2 * τ))
    (intervalIntegrable_pulseWave τ s a (s + 2 * τ) T)
  linarith

/-! ### 2. Reading schedule and time horizon -/

/-- A valid reading pulse schedule with half-width `τ > 0` and sample times `tPts`: every sample
time satisfies `tPts i ≥ 2τ`, and consecutive pulses are separated by at least `4τ`. -/
def IsReadingSchedule {n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) : Prop :=
  0 < τ ∧ (∀ i : Fin n, 2 * τ ≤ tPts i) ∧ (∀ i j : Fin n, i < j → tPts i + 4 * τ ≤ tPts j)

theorem isReadingSchedule_def {n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) :
    IsReadingSchedule τ tPts ↔
      0 < τ ∧ (∀ i : Fin n, 2 * τ ≤ tPts i) ∧
        (∀ i j : Fin n, i < j → tPts i + 4 * τ ≤ tPts j) := Iff.rfl

@[simp, grind =]
theorem isReadingSchedule_iff {n : ℕ} {τ : ℝ} {tPts : Fin n → ℝ} :
    IsReadingSchedule τ tPts ↔
      0 < τ ∧ (∀ i : Fin n, 2 * τ ≤ tPts i) ∧
        (∀ i j : Fin n, i < j → tPts i + 4 * τ ≤ tPts j) := Iff.rfl

namespace IsReadingSchedule
variable {n : ℕ} {τ : ℝ} {tPts : Fin n → ℝ}

theorem pos_tau (h : IsReadingSchedule τ tPts) : 0 < τ := h.1
theorem two_mul_tau_le (h : IsReadingSchedule τ tPts) (i : Fin n) : 2 * τ ≤ tPts i := h.2.1 i
theorem step_le (h : IsReadingSchedule τ tPts) {i j : Fin n} (hij : i < j) :
    tPts i + 4 * τ ≤ tPts j := h.2.2 i j hij

/-- Every sample time in a reading schedule is nonnegative. -/
theorem nonneg_time (h : IsReadingSchedule τ tPts) (i : Fin n) : 0 ≤ tPts i := by
  linarith [h.pos_tau, h.two_mul_tau_le i]

/-- Sample times in a reading schedule are monotone in the column index. -/
theorem le_of_le (h : IsReadingSchedule τ tPts) {i j : Fin n} (hij : i ≤ j) :
    tPts i ≤ tPts j := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · linarith [h.pos_tau, h.step_le hlt]

end IsReadingSchedule

/-- Adjacent-step characterization of a reading schedule on nonempty index sets (`NeZero n`):
`0 < τ`, `2τ ≤ tPts 0`, and `tPts i + 4τ ≤ tPts (i + 1)` for all `i < n - 1` imply
`IsReadingSchedule τ tPts`. -/
theorem isReadingSchedule_of_succ_step {n : ℕ} [NeZero n] {τ : ℝ} {tPts : Fin n → ℝ}
    (hτ : 0 < τ) (h0 : 2 * τ ≤ tPts 0)
    (hstep : ∀ i : Fin (n - 1),
      tPts ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le n 1)⟩ + 4 * τ ≤
        tPts ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩) :
    IsReadingSchedule τ tPts := by
  have hpair : ∀ k (hk : k < n) i (hik : i < k),
      tPts ⟨i, lt_trans hik hk⟩ + 4 * τ ≤ tPts ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _ i hik; exact (Nat.not_lt_zero i hik).elim
    | succ k ih =>
      intro hk i hik
      have hksub : k < n - 1 := Nat.lt_sub_of_add_lt hk
      have hstepk := hstep ⟨k, hksub⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with hlt | rfl
      · have ihk := ih (Nat.lt_of_succ_lt hk) i hlt
        linarith
      · exact hstepk
  refine ⟨hτ, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · by_cases hi0 : i.1 = 0
    · have hieq : i = 0 := Fin.ext hi0
      simpa [hieq] using h0
    · have hpos : 0 < i.1 := Nat.pos_of_ne_zero hi0
      have hp := hpair i.1 i.2 0 hpos
      have hz : (⟨0, i.2.trans_le' (Nat.zero_le _)⟩ : Fin n) = 0 := Fin.ext rfl
      rw [hz] at hp
      linarith
  · exact hpair j.1 j.2 i.1 hij

/-- Canonical evenly spaced reading sample times `t_l = (2 + 4 * l) * τ` (for `0 ≤ l < n`). -/
def canonicalReadingTimes (τ : ℝ) (n : ℕ) (l : Fin n) : ℝ := (2 + 4 * (l : ℝ)) * τ

theorem canonicalReadingTimes_def (τ : ℝ) (n : ℕ) (l : Fin n) :
    canonicalReadingTimes τ n l = (2 + 4 * (l : ℝ)) * τ := rfl

/-- The canonical sample times `canonicalReadingTimes τ n` form a reading schedule for any
`τ > 0`. -/
theorem isReadingSchedule_canonicalReadingTimes (n : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    IsReadingSchedule τ (canonicalReadingTimes τ n) := by
  refine ⟨hτ, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp only [canonicalReadingTimes_def]
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
    nlinarith
  · simp only [canonicalReadingTimes_def]
    have hij_nat : (i : ℕ) + 1 ≤ (j : ℕ) := hij
    have hij_real : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij_nat
    nlinarith

/-- Terminal reading horizon `T = t_{n-1} + 2τ` for a nonempty column index set `[NeZero n]`. -/
def readingHorizon {n : ℕ} [NeZero n] (τ : ℝ) (tPts : Fin n → ℝ) : ℝ :=
  tPts ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ + 2 * τ

theorem readingHorizon_def {n : ℕ} [NeZero n] (τ : ℝ) (tPts : Fin n → ℝ) :
    readingHorizon τ tPts = tPts ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ + 2 * τ := rfl

/-- Under a valid reading schedule, `readingHorizon τ tPts` is nonnegative. -/
theorem readingHorizon_nonneg {n : ℕ} [NeZero n] {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) : 0 ≤ readingHorizon τ tPts := by
  rw [readingHorizon_def]
  linarith [h.pos_tau, h.two_mul_tau_le ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩]

/-- Every pulse support endpoint `tPts l + 2τ` lies at or before `readingHorizon τ tPts`. -/
theorem le_readingHorizon {n : ℕ} [NeZero n] {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) (l : Fin n) :
    tPts l + 2 * τ ≤ readingHorizon τ tPts := by
  rw [readingHorizon_def]
  have hle : l ≤ ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
    change l.1 ≤ n - 1
    exact Nat.le_sub_one_of_lt l.2
  linarith [h.le_of_le hle]

private theorem mem_Icc_readingHorizon {n : ℕ} [NeZero n] {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) (l : Fin n) :
    tPts l ∈ Set.Icc 0 (readingHorizon τ tPts) :=
  ⟨h.nonneg_time l, by linarith [h.pos_tau, le_readingHorizon h l]⟩

/-! ### 3. Reading voltage input and solution to the reading problem -/

/-- Terminal reading voltage vector `P(t) : Fin n ⊕ Fin m → ℝ`: each column `l` receives the unit
tri-phase pulse `pulseWave τ (tPts l) 1 t`, and every row terminal is grounded (`0`). -/
noncomputable def readingInput {m n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) (t : ℝ) : Fin n ⊕ Fin m → ℝ :=
  Sum.elim (fun l ↦ pulseWave τ (tPts l) 1 t) (fun _ ↦ 0)

theorem readingInput_def {m n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) (t : ℝ) :
    readingInput (m := m) τ tPts t =
      Sum.elim (fun l ↦ pulseWave τ (tPts l) 1 t) (fun _ ↦ 0) := rfl

@[simp]
theorem readingInput_inl {m n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) (t : ℝ) (l : Fin n) :
    readingInput (m := m) τ tPts t (Sum.inl l) = pulseWave τ (tPts l) 1 t := rfl

@[simp]
theorem readingInput_inr {m n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) (t : ℝ) (k : Fin m) :
    readingInput (m := m) τ tPts t (Sum.inr k) = 0 := rfl

/-- At sample time `tPts l` of a reading schedule, column `j` has input `1` if `j = l` and `0`
otherwise. -/
theorem readingInput_at_sample {m n : ℕ} {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) (l j : Fin n) :
    readingInput (m := m) τ tPts (tPts l) (Sum.inl j) = if j = l then 1 else 0 := by
  rw [readingInput_inl]
  by_cases hjl : j = l
  · subst hjl
    simp [pulseWave_at_center h.pos_tau]
  · simp only [hjl, ↓reduceIte]
    rcases lt_or_gt_of_ne hjl with hlt | hgt
    · exact pulseWave_eq_zero_of_ge (by linarith [h.pos_tau, h.step_le hlt])
    · exact pulseWave_eq_zero_of_lt (by linarith [h.pos_tau, h.step_le hgt])

/-- The driving term `(crossbarIncidence m n)ᵀ *ᵥ readingInput τ tPts u` is interval integrable
on `[0, T]` for every `T : ℝ`. -/
theorem intervalIntegrable_readingInput {m n : ℕ} (τ : ℝ) (tPts : Fin n → ℝ) (T : ℝ) :
    IntervalIntegrable (fun u ↦ (crossbarIncidence m n)ᵀ *ᵥ readingInput τ tPts u)
      MeasureTheory.volume 0 T := by
  refine ⟨MeasureTheory.integrable_pi_iff.mpr fun lk ↦ ?_,
    MeasureTheory.integrable_pi_iff.mpr fun lk ↦ ?_⟩
  · simp only [crossbarIncidence_transpose_mulVec, readingInput_inl, readingInput_inr, sub_zero]
    exact (intervalIntegrable_pulseWave τ (tPts lk.1) 1 0 T).1
  · simp only [crossbarIncidence_transpose_mulVec, readingInput_inl, readingInput_inr, sub_zero]
    exact (intervalIntegrable_pulseWave τ (tPts lk.1) 1 0 T).2

/-- At every sample time `tPts l` of a reading schedule, all memristor fluxes equal their initial
values `φ₀`. -/
theorem crossbarFlux_readingInput_at_sample {m n : ℕ} {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) (φ₀ : Fin n × Fin m → ℝ) (l : Fin n) :
    crossbarFlux (fun _ ↦ 1) (readingInput τ tPts) φ₀ (tPts l) = φ₀ := by
  ext ⟨j, k⟩
  rw [crossbarFlux_one_apply (intervalIntegrable_readingInput τ tPts (tPts l)) j k]
  simp only [readingInput_inl, readingInput_inr, sub_zero]
  have hint : ∫ u in (0 : ℝ)..(tPts l), pulseWave τ (tPts j) 1 u = 0 := by
    rcases lt_trichotomy j l with hlt | rfl | hgt
    · exact integral_pulseWave_of_ge h.pos_tau (h.two_mul_tau_le j)
        (by linarith [h.pos_tau, h.step_le hlt])
    · exact integral_pulseWave_at_center h.pos_tau (h.two_mul_tau_le j)
    · exact integral_pulseWave_of_le (h.nonneg_time l)
        (by linarith [h.pos_tau, h.step_le hgt])
  rw [hint, add_zero]

/-- At the terminal horizon `readingHorizon τ tPts`, all memristor fluxes return to their initial
values `φ₀`. -/
theorem crossbarFlux_readingInput_at_horizon {m n : ℕ} [NeZero n] {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) (φ₀ : Fin n × Fin m → ℝ) :
    crossbarFlux (fun _ ↦ 1) (readingInput τ tPts) φ₀ (readingHorizon τ tPts) = φ₀ := by
  ext ⟨j, k⟩
  rw [crossbarFlux_one_apply
    (intervalIntegrable_readingInput τ tPts (readingHorizon τ tPts)) j k]
  simp only [readingInput_inl, readingInput_inr, sub_zero]
  rw [integral_pulseWave_of_ge h.pos_tau (h.two_mul_tau_le j) (le_readingHorizon h j), add_zero]

/-- Measuring the negated row-terminal current `-J_k^B(tPts l)` under `readingInput` directly
recovers the initial memductance `memductance (g k l) (φ₀ (l, k))`. -/
theorem readingCurrent_at_sample {m n : ℕ} (g : Fin m → Fin n → ℝ → ℝ)
    {τ : ℝ} {tPts : Fin n → ℝ} (h : IsReadingSchedule τ tPts) (φ₀ : Fin n × Fin m → ℝ)
    (l : Fin n) (k : Fin m) :
    -crossbarCurrent g (fun _ ↦ 1) (readingInput τ tPts) φ₀ (tPts l) (Sum.inr k) =
      memductance (g k l) (φ₀ (l, k)) := by
  rw [crossbarCurrent_inr, neg_neg]
  simp only [Matrix.one_mulVec, memductanceDiag_mulVec, crossbarIncidence_transpose_mulVec,
    readingInput_inr, sub_zero, crossbarFlux_readingInput_at_sample h φ₀ l]
  rw [Finset.sum_eq_single l]
  · simp [readingInput_at_sample h l l]
  · intro j _ hjl
    simp [readingInput_at_sample h l j, hjl]
  · intro hl
    exact (hl (Finset.mem_univ l)).elim

/-- Under a valid reading schedule on a nonempty column set, the set of consistent initial
memductance matrices for `readingInput` is the singleton `{memductanceDiag g φ₀}`. -/
theorem readingInput_consistentMemductances_eq_singleton {m n : ℕ} [NeZero n]
    (g : Fin m → Fin n → ℝ → ℝ) {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) (φ₀ : Fin n × Fin m → ℝ) :
    consistentMemductances g (readingHorizon τ tPts) 1 (readingInput τ tPts)
        (crossbarCurrent g (fun _ ↦ 1) (readingInput τ tPts) φ₀) =
      {memductanceDiag g φ₀} := by
  ext W
  rw [mem_consistentMemductances_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨φ, hsol, rfl⟩
    ext ⟨j, l⟩ ⟨j', l'⟩
    simp only [memductanceDiag_apply]
    split_ifs with hij
    · have hmem : tPts j ∈ Set.Icc 0 (readingHorizon τ tPts) := mem_Icc_readingHorizon h j
      have hrow_sol := isCrossbarSolution_row_current_of_groundedRows_one hsol hmem
        (fun k' ↦ readingInput_inr τ tPts (tPts j) k') l
      have hflux_j : φ (tPts j) = φ 0 := by
        have h1 := hsol.flux_eq_crossbarFlux hmem
        rwa [crossbarFlux_readingInput_at_sample h (φ 0) j] at h1
      have hcur_eq :
          -crossbarCurrent g (fun _ ↦ 1) (readingInput τ tPts) φ₀ (tPts j) (Sum.inr l) =
            ∑ i : Fin n, memductance (g l i) (φ 0 (i, l)) *
              readingInput (m := m) τ tPts (tPts j) (Sum.inl i) := by
        rw [hrow_sol]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hflux_j]
      rw [readingCurrent_at_sample g h φ₀ j l] at hcur_eq
      have hsum :
          ∑ i : Fin n, memductance (g l i) (φ 0 (i, l)) *
              readingInput (m := m) τ tPts (tPts j) (Sum.inl i) =
            memductance (g l j) (φ 0 (j, l)) := by
        rw [Finset.sum_eq_single j]
        · simp [readingInput_at_sample h j j]
        · intro i _ hij_ne
          simp [readingInput_at_sample h j i, hij_ne]
        · intro hj
          exact (hj (Finset.mem_univ j)).elim
      rw [hsum] at hcur_eq
      exact hcur_eq.symm
    · rfl
  · rintro rfl
    exact memductanceDiag_mem_consistentMemductances_of_integrable g
      (readingHorizon_nonneg h) 1 (readingInput τ tPts) φ₀
      (by simpa only [Matrix.one_mulVec] using
        intervalIntegrable_readingInput τ tPts (readingHorizon τ tPts))

/-- For any reading schedule on a nonempty column set,
`(readingHorizon τ tPts, readingInput τ tPts)` solves the reading problem. -/
theorem readingInput_solves_readingProblem {m n : ℕ} [NeZero n]
    (g : Fin m → Fin n → ℝ → ℝ) {τ : ℝ} {tPts : Fin n → ℝ}
    (h : IsReadingSchedule τ tPts) :
    SolvesReadingProblem g (readingHorizon τ tPts) (readingInput τ tPts) := by
  rw [solvesReadingProblem_iff]
  refine ⟨readingHorizon_nonneg h,
    intervalIntegrable_readingInput τ tPts (readingHorizon τ tPts), fun φ₀ ↦ ⟨?_, ?_⟩⟩
  · exact ⟨memductanceDiag g φ₀, readingInput_consistentMemductances_eq_singleton g h φ₀⟩
  · exact crossbarFlux_readingInput_at_horizon h φ₀

/-- On a crossbar memristor array satisfying strict monotonicity of each memductance, any crossbar
solution consistent with the reading input and output generated by `φ₀` must share the initial
flux vector `φ 0 = φ₀`. -/
theorem IsCrossbarMemristorArray.initial_flux_eq_of_consistent_readingInput {m n : ℕ} [NeZero n]
    {g : Fin m → Fin n → ℝ → ℝ} {β τ : ℝ} {tPts : Fin n → ℝ}
    {φ : ℝ → Fin n × Fin m → ℝ} {φ₀ : Fin n × Fin m → ℝ}
    (hg : IsCrossbarMemristorArray g β) (hsched : IsReadingSchedule τ tPts)
    (hsol : IsCrossbarSolution g (readingHorizon τ tPts) (fun _ ↦ 1) (readingInput τ tPts) φ
      (crossbarCurrent g (fun _ ↦ 1) (readingInput τ tPts) φ₀)) :
    φ 0 = φ₀ := by
  have hmem : memductanceDiag g (φ 0) ∈
      consistentMemductances g (readingHorizon τ tPts) 1 (readingInput τ tPts)
        (crossbarCurrent g (fun _ ↦ 1) (readingInput τ tPts) φ₀) :=
    mem_consistentMemductances_iff.mpr ⟨φ, hsol, rfl⟩
  rw [readingInput_consistentMemductances_eq_singleton g hsched φ₀, Set.mem_singleton_iff] at hmem
  exact hg.memductanceDiag_inj.mp hmem

end Papers.arxiv_2409_15136
