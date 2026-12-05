module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eléa Prat, Richard M. Lusby, Juan Miguel
   Morales, Salvador Pineda, Pierre Pinson, "How long is long enough? Finite-horizon
   approximation of energy storage scheduling problems", arXiv:2411.17463,
   https://arxiv.org/abs/2411.17463. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.EnergyStorage.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Step Trajectory Perturbation Operators (Appendix Lemma 1)

Formalizes the four-case complementarity-preserving two-step trajectory perturbation operators
(`decreaseDelta`, `increaseDelta`, `decreaseSegment`, `increaseSegment`), feasibility preservation,
and exact objective variation formulas used in the proof of Lemma 1 (`sections/appendix.tex`
L10--325) of Prat, Lusby, Morales, Pineda, and Pinson (`arXiv:2411.17463`), under standard Lean
axioms.

## Main declarations

- **Two-step perturbation operators**: `Papers.arxiv_2411_17463.decreaseDelta`,
  `Papers.arxiv_2411_17463.increaseDelta`, `Papers.arxiv_2411_17463.decreaseSegment`,
  `Papers.arxiv_2411_17463.increaseSegment`.
- **Feasibility and objective variation**:
  `Papers.arxiv_2411_17463.isFeasibleFrom_decreaseSegment`,
  `Papers.arxiv_2411_17463.isFeasibleFrom_increaseSegment`,
  `Papers.arxiv_2411_17463.objective_decreaseSegment`,
  `Papers.arxiv_2411_17463.objective_increaseSegment`.

## Source correspondence

- `sections/appendix.tex` (`\label{lemma1}`, L10--325).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17463

open EnergyStorage

/-! ### Four-case two-step trajectory perturbation operators -/

/-- Step-`t₁` internal energy decrement induced by `decreaseSegment`. -/
noncomputable def decreaseDelta (dev : Device) {T : ℕ} (x : Schedule T) (t₁ : Fin T)
    (ε : ℝ) : ℝ :=
  if 0 < x.pCharge t₁ then dev.dt * dev.etaCharge * ε else (dev.dt / dev.etaDischarge) * ε

/-- Definitional equation unfolding `decreaseDelta`. -/
theorem decreaseDelta_def (dev : Device) {T : ℕ} (x : Schedule T) (t₁ : Fin T) (ε : ℝ) :
    decreaseDelta dev x t₁ ε =
      if 0 < x.pCharge t₁ then dev.dt * dev.etaCharge * ε
      else (dev.dt / dev.etaDischarge) * ε := by
  rfl

/-- Step-`t₁` internal energy increment induced by `increaseSegment`. -/
noncomputable def increaseDelta (dev : Device) {T : ℕ} (y : Schedule T) (t₁ : Fin T)
    (ε : ℝ) : ℝ :=
  if 0 < y.pDischarge t₁ then (dev.dt / dev.etaDischarge) * ε else dev.dt * dev.etaCharge * ε

/-- Definitional equation unfolding `increaseDelta`. -/
theorem increaseDelta_def (dev : Device) {T : ℕ} (y : Schedule T) (t₁ : Fin T) (ε : ℝ) :
    increaseDelta dev y t₁ ε =
      if 0 < y.pDischarge t₁ then (dev.dt / dev.etaDischarge) * ε
      else dev.dt * dev.etaCharge * ε := by
  rfl

/-- Perturb a schedule `x` downward on `(t₁, t₂]` by amplitude `ε` at step `t₁` while compensating
at step `t₂` to preserve complementarity and all states outside `(t₁, t₂]`. -/
noncomputable def decreaseSegment (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) : Schedule T :=
  let r := dev.rho ^ (t₂.1 - t₁.1)
  let η := dev.etaCharge * dev.etaDischarge
  let δ₁ := decreaseDelta dev x t₁ ε
  { pCharge := fun t ↦
      if t = t₁ then if 0 < x.pCharge t₁ then x.pCharge t₁ - ε else 0
      else if t = t₂ then
        if 0 < x.pDischarge t₂ then 0
        else if 0 < x.pCharge t₁ then x.pCharge t₂ + r * ε else x.pCharge t₂ + (r / η) * ε
      else x.pCharge t
    pDischarge := fun t ↦
      if t = t₁ then if 0 < x.pCharge t₁ then 0 else x.pDischarge t₁ + ε
      else if t = t₂ then
        if 0 < x.pDischarge t₂ then
          if 0 < x.pCharge t₁ then x.pDischarge t₂ - r * η * ε else x.pDischarge t₂ - r * ε
        else 0
      else x.pDischarge t
    state := fun s ↦
      if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then x.state s - dev.rho ^ (s.1 - (t₁.1 + 1)) * δ₁
      else x.state s }

/-- Definitional equation unfolding `decreaseSegment`. -/
theorem decreaseSegment_def (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) :
    decreaseSegment dev x t₁ t₂ ε =
      let r := dev.rho ^ (t₂.1 - t₁.1)
      let η := dev.etaCharge * dev.etaDischarge
      let δ₁ := decreaseDelta dev x t₁ ε
      { pCharge := fun t ↦
          if t = t₁ then if 0 < x.pCharge t₁ then x.pCharge t₁ - ε else 0
          else if t = t₂ then
            if 0 < x.pDischarge t₂ then 0
            else if 0 < x.pCharge t₁ then x.pCharge t₂ + r * ε else x.pCharge t₂ + (r / η) * ε
          else x.pCharge t
        pDischarge := fun t ↦
          if t = t₁ then if 0 < x.pCharge t₁ then 0 else x.pDischarge t₁ + ε
          else if t = t₂ then
            if 0 < x.pDischarge t₂ then
              if 0 < x.pCharge t₁ then x.pDischarge t₂ - r * η * ε else x.pDischarge t₂ - r * ε
            else 0
          else x.pDischarge t
        state := fun s ↦
          if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then x.state s - dev.rho ^ (s.1 - (t₁.1 + 1)) * δ₁
          else x.state s } := by
  rfl

/-- Perturb a schedule `y` upward on `(t₁, t₂]` by amplitude `ε` at step `t₁` while compensating
at step `t₂` to preserve complementarity and all states outside `(t₁, t₂]`. -/
noncomputable def increaseSegment (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) : Schedule T :=
  let r := dev.rho ^ (t₂.1 - t₁.1)
  let η := dev.etaCharge * dev.etaDischarge
  let δ₁ := increaseDelta dev y t₁ ε
  { pCharge := fun t ↦
      if t = t₁ then if 0 < y.pDischarge t₁ then 0 else y.pCharge t₁ + ε
      else if t = t₂ then
        if 0 < y.pCharge t₂ then
          if 0 < y.pDischarge t₁ then y.pCharge t₂ - (r / η) * ε else y.pCharge t₂ - r * ε
        else 0
      else y.pCharge t
    pDischarge := fun t ↦
      if t = t₁ then if 0 < y.pDischarge t₁ then y.pDischarge t₁ - ε else 0
      else if t = t₂ then
        if 0 < y.pCharge t₂ then 0
        else if 0 < y.pDischarge t₁ then y.pDischarge t₂ + r * ε else y.pDischarge t₂ + r * η * ε
      else y.pDischarge t
    state := fun s ↦
      if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then y.state s + dev.rho ^ (s.1 - (t₁.1 + 1)) * δ₁
      else y.state s }

/-- Definitional equation unfolding `increaseSegment`. -/
theorem increaseSegment_def (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) :
    increaseSegment dev y t₁ t₂ ε =
      let r := dev.rho ^ (t₂.1 - t₁.1)
      let η := dev.etaCharge * dev.etaDischarge
      let δ₁ := increaseDelta dev y t₁ ε
      { pCharge := fun t ↦
          if t = t₁ then if 0 < y.pDischarge t₁ then 0 else y.pCharge t₁ + ε
          else if t = t₂ then
            if 0 < y.pCharge t₂ then
              if 0 < y.pDischarge t₁ then y.pCharge t₂ - (r / η) * ε else y.pCharge t₂ - r * ε
            else 0
          else y.pCharge t
        pDischarge := fun t ↦
          if t = t₁ then if 0 < y.pDischarge t₁ then y.pDischarge t₁ - ε else 0
          else if t = t₂ then
            if 0 < y.pCharge t₂ then 0
            else if 0 < y.pDischarge t₁ then y.pDischarge t₂ + r * ε
            else y.pDischarge t₂ + r * η * ε
          else y.pDischarge t
        state := fun s ↦
          if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then y.state s + dev.rho ^ (s.1 - (t₁.1 + 1)) * δ₁
          else y.state s } := by
  rfl

@[simp, grind =]
theorem decreaseSegment_pCharge (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) (t : Fin T) :
    (decreaseSegment dev x t₁ t₂ ε).pCharge t =
      if t = t₁ then if 0 < x.pCharge t₁ then x.pCharge t₁ - ε else 0
      else if t = t₂ then
        if 0 < x.pDischarge t₂ then 0
        else if 0 < x.pCharge t₁ then
          x.pCharge t₂ + dev.rho ^ (t₂.1 - t₁.1) * ε
        else x.pCharge t₂ + (dev.rho ^ (t₂.1 - t₁.1) / (dev.etaCharge * dev.etaDischarge)) * ε
      else x.pCharge t := by
  rfl

@[simp, grind =]
theorem decreaseSegment_pDischarge (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) (t : Fin T) :
    (decreaseSegment dev x t₁ t₂ ε).pDischarge t =
      if t = t₁ then if 0 < x.pCharge t₁ then 0 else x.pDischarge t₁ + ε
      else if t = t₂ then
        if 0 < x.pDischarge t₂ then
          if 0 < x.pCharge t₁ then
            x.pDischarge t₂ - dev.rho ^ (t₂.1 - t₁.1) * (dev.etaCharge * dev.etaDischarge) * ε
          else x.pDischarge t₂ - dev.rho ^ (t₂.1 - t₁.1) * ε
        else 0
      else x.pDischarge t := by
  rfl

@[simp, grind =]
theorem decreaseSegment_state (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) (s : Fin (T + 1)) :
    (decreaseSegment dev x t₁ t₂ ε).state s =
      if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then
        x.state s - dev.rho ^ (s.1 - (t₁.1 + 1)) * decreaseDelta dev x t₁ ε
      else x.state s := by
  rfl

@[simp, grind =]
theorem increaseSegment_pCharge (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) (t : Fin T) :
    (increaseSegment dev y t₁ t₂ ε).pCharge t =
      if t = t₁ then if 0 < y.pDischarge t₁ then 0 else y.pCharge t₁ + ε
      else if t = t₂ then
        if 0 < y.pCharge t₂ then
          if 0 < y.pDischarge t₁ then
            y.pCharge t₂ - (dev.rho ^ (t₂.1 - t₁.1) / (dev.etaCharge * dev.etaDischarge)) * ε
          else y.pCharge t₂ - dev.rho ^ (t₂.1 - t₁.1) * ε
        else 0
      else y.pCharge t := by
  rfl

@[simp, grind =]
theorem increaseSegment_pDischarge (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) (t : Fin T) :
    (increaseSegment dev y t₁ t₂ ε).pDischarge t =
      if t = t₁ then if 0 < y.pDischarge t₁ then y.pDischarge t₁ - ε else 0
      else if t = t₂ then
        if 0 < y.pCharge t₂ then 0
        else if 0 < y.pDischarge t₁ then
          y.pDischarge t₂ + dev.rho ^ (t₂.1 - t₁.1) * ε
        else y.pDischarge t₂ + dev.rho ^ (t₂.1 - t₁.1) * (dev.etaCharge * dev.etaDischarge) * ε
      else y.pDischarge t := by
  rfl

@[simp, grind =]
theorem increaseSegment_state (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) (s : Fin (T + 1)) :
    (increaseSegment dev y t₁ t₂ ε).state s =
      if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then
        y.state s + dev.rho ^ (s.1 - (t₁.1 + 1)) * increaseDelta dev y t₁ ε
      else y.state s := by
  rfl

private lemma sum_eq_add_of_ne {T : ℕ} {t₁ t₂ : Fin T} (ht : t₁ ≠ t₂) (f : Fin T → ℝ)
    (hf : ∀ t, t ≠ t₁ → t ≠ t₂ → f t = 0) :
    ∑ t : Fin T, f t = f t₁ + f t₂ := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ t₁)]
  have ht₂ : t₂ ∈ Finset.univ.erase t₁ := Finset.mem_erase.mpr ⟨ht.symm, Finset.mem_univ t₂⟩
  rw [← Finset.add_sum_erase (Finset.univ.erase t₁) f ht₂]
  have hzero : ∑ t ∈ (Finset.univ.erase t₁).erase t₂, f t = 0 := by
    refine Finset.sum_eq_zero fun t htmem ↦ ?_
    rw [Finset.mem_erase, Finset.mem_erase] at htmem
    exact hf t htmem.2.1 htmem.1
  rw [hzero, add_zero]

private lemma decreaseDelta_nonneg {dev : Device} (hdev : dev.Valid) {T : ℕ} (x : Schedule T)
    (t₁ : Fin T) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ decreaseDelta dev x t₁ ε := by
  simp only [decreaseDelta]
  split_ifs
  · exact mul_nonneg (mul_nonneg hdev.dt_pos.le hdev.etaCharge_pos.le) hε
  · exact mul_nonneg (div_nonneg hdev.dt_pos.le hdev.etaDischarge_pos.le) hε

private lemma increaseDelta_nonneg {dev : Device} (hdev : dev.Valid) {T : ℕ} (y : Schedule T)
    (t₁ : Fin T) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ increaseDelta dev y t₁ ε := by
  simp only [increaseDelta]
  split_ifs
  · exact mul_nonneg (div_nonneg hdev.dt_pos.le hdev.etaDischarge_pos.le) hε
  · exact mul_nonneg (mul_nonneg hdev.dt_pos.le hdev.etaCharge_pos.le) hε

theorem decreaseSegment_state_zero (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) : (decreaseSegment dev x t₁ t₂ ε).state 0 = x.state 0 := by
  simp

theorem increaseSegment_state_zero (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) : (increaseSegment dev y t₁ t₂ ε).state 0 = y.state 0 := by
  simp

theorem decreaseSegment_state_last (dev : Device) {T : ℕ} (x : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) : (decreaseSegment dev x t₁ t₂ ε).state (Fin.last T) = x.state (Fin.last T) := by
  simp

theorem increaseSegment_state_last (dev : Device) {T : ℕ} (y : Schedule T) (t₁ t₂ : Fin T)
    (ε : ℝ) : (increaseSegment dev y t₁ t₂ ε).state (Fin.last T) = y.state (Fin.last T) := by
  simp

theorem decreaseSegment_state_le (dev : Device) (hdev : dev.Valid) {T : ℕ} (x : Schedule T)
    (t₁ t₂ : Fin T) {ε : ℝ} (hε : 0 ≤ ε) (s : Fin (T + 1)) :
    (decreaseSegment dev x t₁ t₂ ε).state s ≤ x.state s := by
  simp only [decreaseSegment]
  split_ifs
  · exact sub_le_self _ (mul_nonneg (pow_nonneg hdev.rho_pos.le _)
      (decreaseDelta_nonneg hdev x t₁ hε))
  · exact le_rfl

theorem le_increaseSegment_state (dev : Device) (hdev : dev.Valid) {T : ℕ} (y : Schedule T)
    (t₁ t₂ : Fin T) {ε : ℝ} (hε : 0 ≤ ε) (s : Fin (T + 1)) :
    y.state s ≤ (increaseSegment dev y t₁ t₂ ε).state s := by
  simp only [increaseSegment]
  split_ifs
  · exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hdev.rho_pos.le _)
      (increaseDelta_nonneg hdev y t₁ hε))
  · exact le_rfl

private noncomputable def netStep (dev : Device) {T : ℕ} (x : Schedule T) (t : Fin T) : ℝ :=
  dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t)

private lemma netStep_decreaseSegment_t1 {dev : Device} {T : ℕ} {s0 : ℝ} {x : Schedule T}
    (hx : IsFeasibleFrom dev s0 T x) (t₁ t₂ : Fin T) (ε : ℝ) :
    netStep dev (decreaseSegment dev x t₁ t₂ ε) t₁ =
      netStep dev x t₁ - decreaseDelta dev x t₁ ε := by
  simp only [netStep, decreaseSegment, decreaseDelta, ↓reduceIte]
  by_cases h1 : 0 < x.pCharge t₁
  · have hd0 : x.pDischarge t₁ = 0 :=
      (mul_eq_zero.mp (hx.complementarity t₁)).resolve_left h1.ne'
    simp only [h1, ↓reduceIte, hd0]; ring
  · have hc0 : x.pCharge t₁ = 0 := le_antisymm (not_lt.mp h1) (hx.pCharge_nonneg t₁)
    simp only [h1, ↓reduceIte]; rw [hc0]; ring

private lemma netStep_decreaseSegment_t2 {dev : Device} (hdev : dev.Valid) {T : ℕ}
    {s0 : ℝ} {x : Schedule T} (hx : IsFeasibleFrom dev s0 T x) {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    (ε : ℝ) :
    netStep dev (decreaseSegment dev x t₁ t₂ ε) t₂ =
      netStep dev x t₂ + dev.rho ^ (t₂.1 - t₁.1) * decreaseDelta dev x t₁ ε := by
  have hc : dev.etaCharge ≠ 0 := hdev.etaCharge_pos.ne'
  have hd : dev.etaDischarge ≠ 0 := hdev.etaDischarge_pos.ne'
  simp only [netStep, decreaseSegment, decreaseDelta, ht.ne', ↓reduceIte]
  by_cases h2 : 0 < x.pDischarge t₂
  · have hc0 : x.pCharge t₂ = 0 :=
      (mul_eq_zero.mp (hx.complementarity t₂)).resolve_right h2.ne'
    simp only [h2, ↓reduceIte]; rw [hc0]
    by_cases h1 : 0 < x.pCharge t₁
    · simp only [h1, ↓reduceIte]; field_simp; ring
    · simp only [h1, ↓reduceIte]; field_simp; ring
  · have hd0 : x.pDischarge t₂ = 0 := le_antisymm (not_lt.mp h2) (hx.pDischarge_nonneg t₂)
    simp only [h2, ↓reduceIte]; rw [hd0]
    by_cases h1 : 0 < x.pCharge t₁
    · simp only [h1, ↓reduceIte]; field_simp; ring
    · simp only [h1, ↓reduceIte]; field_simp; ring

private lemma netStep_increaseSegment_t1 {dev : Device} {T : ℕ} {s0 : ℝ} {y : Schedule T}
    (hy : IsFeasibleFrom dev s0 T y) (t₁ t₂ : Fin T) (ε : ℝ) :
    netStep dev (increaseSegment dev y t₁ t₂ ε) t₁ =
      netStep dev y t₁ + increaseDelta dev y t₁ ε := by
  simp only [netStep, increaseSegment, increaseDelta, ↓reduceIte]
  by_cases h1 : 0 < y.pDischarge t₁
  · have hc0 : y.pCharge t₁ = 0 :=
      (mul_eq_zero.mp (hy.complementarity t₁)).resolve_right h1.ne'
    simp only [h1, ↓reduceIte, hc0]; ring
  · have hd0 : y.pDischarge t₁ = 0 := le_antisymm (not_lt.mp h1) (hy.pDischarge_nonneg t₁)
    simp only [h1, ↓reduceIte]; rw [hd0]; ring

private lemma netStep_increaseSegment_t2 {dev : Device} (hdev : dev.Valid) {T : ℕ}
    {s0 : ℝ} {y : Schedule T} (hy : IsFeasibleFrom dev s0 T y) {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    (ε : ℝ) :
    netStep dev (increaseSegment dev y t₁ t₂ ε) t₂ =
      netStep dev y t₂ - dev.rho ^ (t₂.1 - t₁.1) * increaseDelta dev y t₁ ε := by
  have hc : dev.etaCharge ≠ 0 := hdev.etaCharge_pos.ne'
  have hd : dev.etaDischarge ≠ 0 := hdev.etaDischarge_pos.ne'
  simp only [netStep, increaseSegment, increaseDelta, ht.ne', ↓reduceIte]
  by_cases h2 : 0 < y.pCharge t₂
  · have hd0 : y.pDischarge t₂ = 0 :=
      (mul_eq_zero.mp (hy.complementarity t₂)).resolve_left h2.ne'
    simp only [h2, ↓reduceIte]; rw [hd0]
    by_cases h1 : 0 < y.pDischarge t₁
    · simp only [h1, ↓reduceIte]; field_simp; ring
    · simp only [h1, ↓reduceIte]; field_simp; ring
  · have hc0 : y.pCharge t₂ = 0 := le_antisymm (not_lt.mp h2) (hy.pCharge_nonneg t₂)
    simp only [h2, ↓reduceIte]; rw [hc0]
    by_cases h1 : 0 < y.pDischarge t₁
    · simp only [h1, ↓reduceIte]; field_simp; ring
    · simp only [h1, ↓reduceIte]; field_simp; ring

private lemma state_succ_segment (dev : Device) {T : ℕ} (x x' : Schedule T) {t₁ t₂ : Fin T}
    (ht : t₁ < t₂) (Δ : ℝ)
    (hstate : ∀ s : Fin (T + 1), x'.state s =
      if t₁.1 < s.1 ∧ s.1 ≤ t₂.1 then x.state s + dev.rho ^ (s.1 - (t₁.1 + 1)) * Δ
      else x.state s)
    (hx : ∀ t : Fin T, x.state t.succ = dev.rho * x.state t.castSucc + netStep dev x t)
    (h1 : netStep dev x' t₁ = netStep dev x t₁ + Δ)
    (h2 : netStep dev x' t₂ = netStep dev x t₂ - dev.rho ^ (t₂.1 - t₁.1) * Δ)
    (hother : ∀ t : Fin T, t ≠ t₁ → t ≠ t₂ → netStep dev x' t = netStep dev x t) (t : Fin T) :
    x'.state t.succ = dev.rho * x'.state t.castSucc + netStep dev x' t := by
  rcases eq_or_ne t t₁ with rfl | ht1
  · rw [hstate t.succ, hstate t.castSucc, h1, hx t]
    have hc1 : ¬ (t.1 < t.castSucc.1 ∧ t.castSucc.1 ≤ t₂.1) := by
      simp [Fin.val_castSucc]
    have hs1 : t.1 < t.succ.1 ∧ t.succ.1 ≤ t₂.1 := by
      simp only [Fin.val_succ]; exact ⟨Nat.lt_succ_self _, ht⟩
    rw [ite_eq_right hc1, ite_eq_left hs1,
      show t.succ.1 - (t.1 + 1) = 0 by simp [Fin.val_succ], pow_zero, one_mul]
    ring
  · rcases eq_or_ne t t₂ with rfl | ht2
    · rw [hstate t.succ, hstate t.castSucc, h2, hx t]
      have hc2 : t₁.1 < t.castSucc.1 ∧ t.castSucc.1 ≤ t.1 := by
        simp only [Fin.val_castSucc]; exact ⟨ht, le_rfl⟩
      have hs2 : ¬ (t₁.1 < t.succ.1 ∧ t.succ.1 ≤ t.1) := by
        simp [Fin.val_succ]
      rw [ite_eq_left hc2, ite_eq_right hs2]
      have hpow : dev.rho * (dev.rho ^ (t.castSucc.1 - (t₁.1 + 1)) * Δ) =
          dev.rho ^ (t.1 - t₁.1) * Δ := by
        rw [← mul_assoc, ← pow_succ']
        congr 2
        simp only [Fin.val_castSucc]
        omega
      linarith
    · rw [hstate t.succ, hstate t.castSucc, hother t ht1 ht2, hx t]
      have hne1 : t.1 ≠ t₁.1 := fun h ↦ ht1 (Fin.ext h)
      have hne2 : t.1 ≠ t₂.1 := fun h ↦ ht2 (Fin.ext h)
      have hiff : (t₁.1 < t.succ.1 ∧ t.succ.1 ≤ t₂.1) ↔
          (t₁.1 < t.castSucc.1 ∧ t.castSucc.1 ≤ t₂.1) := by
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      by_cases hA : t₁.1 < t.succ.1 ∧ t.succ.1 ≤ t₂.1
      · have hB := hiff.mp hA
        rw [ite_eq_left hA, ite_eq_left hB]
        have hpow : dev.rho * (dev.rho ^ (t.castSucc.1 - (t₁.1 + 1)) * Δ) =
            dev.rho ^ (t.succ.1 - (t₁.1 + 1)) * Δ := by
          rw [← mul_assoc, ← pow_succ']
          congr 2
          simp only [Fin.val_succ, Fin.val_castSucc] at hA hB ⊢
          omega
        linarith
      · have hB : ¬ (t₁.1 < t.castSucc.1 ∧ t.castSucc.1 ≤ t₂.1) := fun h ↦ hA (hiff.mpr h)
        rw [ite_eq_right hA, ite_eq_right hB]

/-- Feasibility of `decreaseSegment` under step-`t₁`, step-`t₂`, and interior lower state bounds. -/
theorem isFeasibleFrom_decreaseSegment {dev : Device} (hdev : dev.Valid) {s0 : ℝ} {T : ℕ}
    {x : Schedule T} (hx : IsFeasibleFrom dev s0 T x) {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : 0 < x.pCharge t₁ → ε ≤ x.pCharge t₁)
    (h1' : x.pCharge t₁ = 0 → x.pDischarge t₁ + ε ≤ dev.pDischargeMax)
    (h2 : 0 < x.pDischarge t₂ →
      (if 0 < x.pCharge t₁ then dev.rho ^ (t₂.1 - t₁.1) * (dev.etaCharge * dev.etaDischarge) * ε
       else dev.rho ^ (t₂.1 - t₁.1) * ε) ≤ x.pDischarge t₂)
    (h2' : x.pDischarge t₂ = 0 →
      (if 0 < x.pCharge t₁ then x.pCharge t₂ + dev.rho ^ (t₂.1 - t₁.1) * ε
       else x.pCharge t₂ + (dev.rho ^ (t₂.1 - t₁.1) / (dev.etaCharge * dev.etaDischarge)) * ε) ≤
        dev.pChargeMax)
    (hstate : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 →
      dev.sMin ≤ x.state s - dev.rho ^ (s.1 - (t₁.1 + 1)) * decreaseDelta dev x t₁ ε) :
    IsFeasibleFrom dev s0 T (decreaseSegment dev x t₁ t₂ ε) := by
  set x' := decreaseSegment dev x t₁ t₂ ε
  have hrho : 0 ≤ dev.rho ^ (t₂.1 - t₁.1) := pow_nonneg hdev.rho_pos.le _
  have hη : 0 < dev.etaCharge * dev.etaDischarge := hdev.roundTripEff_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [x'] using hx.state_zero
  · refine state_succ_segment dev x x' ht (-decreaseDelta dev x t₁ ε) (fun s ↦ ?_) hx.state_succ ?_
      ?_ (fun t ht1 ht2 ↦ ?_)
    · simp only [x', decreaseSegment]; split_ifs <;> ring
    · rw [netStep_decreaseSegment_t1 hx t₁ t₂ ε]; ring
    · rw [netStep_decreaseSegment_t2 hdev hx ht ε]; ring
    · simp [netStep, x', decreaseSegment, ht1, ht2]
  · intro t
    simp only [x', decreaseSegment]
    split_ifs with hs
    · exact hstate t.succ hs.1 hs.2
    · exact hx.sMin_le_state t
  · intro t
    exact (decreaseSegment_state_le dev hdev x t₁ t₂ hε t.succ).trans (hx.state_le_sMax t)
  · intro t
    simp only [x', decreaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact sub_nonneg.mpr (h1 hp1)
    · exact le_rfl
    · exact le_rfl
    · exact add_nonneg (hx.pCharge_nonneg _) (mul_nonneg hrho hε)
    · exact add_nonneg (hx.pCharge_nonneg _) (mul_nonneg (div_nonneg hrho hη.le) hε)
    · exact hx.pCharge_nonneg _
  · intro t
    simp only [x', decreaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact (sub_le_self _ hε).trans (hx.pCharge_le_max _)
    · exact hdev.pChargeMax_pos.le
    · exact hdev.pChargeMax_pos.le
    · have := h2' (le_antisymm (not_lt.mp hp2) (hx.pDischarge_nonneg _))
      simp only [hp1', ↓reduceIte] at this; exact this
    · have := h2' (le_antisymm (not_lt.mp hp2) (hx.pDischarge_nonneg _))
      simp only [hp1', ↓reduceIte] at this; exact this
    · exact hx.pCharge_le_max _
  · intro t
    simp only [x', decreaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact le_rfl
    · exact add_nonneg (hx.pDischarge_nonneg _) hε
    · have := h2 hp2; simp only [hp1', ↓reduceIte] at this; linarith
    · have := h2 hp2; simp only [hp1', ↓reduceIte] at this; linarith
    · exact le_rfl
    · exact hx.pDischarge_nonneg _
  · intro t
    simp only [x', decreaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact hdev.pDischargeMax_pos.le
    · exact h1' (le_antisymm (not_lt.mp hp1) (hx.pCharge_nonneg _))
    · exact (sub_le_self _ (mul_nonneg (mul_nonneg hrho hη.le) hε)).trans (hx.pDischarge_le_max _)
    · exact (sub_le_self _ (mul_nonneg hrho hε)).trans (hx.pDischarge_le_max _)
    · exact hdev.pDischargeMax_pos.le
    · exact hx.pDischarge_le_max _
  · intro t
    simp only [x', decreaseSegment]
    split_ifs <;> simp [hx.complementarity _]

/-- Feasibility of `increaseSegment` under step-`t₁`, step-`t₂`, and interior upper state bounds. -/
theorem isFeasibleFrom_increaseSegment {dev : Device} (hdev : dev.Valid) {s0 : ℝ} {T : ℕ}
    {y : Schedule T} (hy : IsFeasibleFrom dev s0 T y) {t₁ t₂ : Fin T} (ht : t₁ < t₂)
    {ε : ℝ} (hε : 0 ≤ ε)
    (h1 : 0 < y.pDischarge t₁ → ε ≤ y.pDischarge t₁)
    (h1' : y.pDischarge t₁ = 0 → y.pCharge t₁ + ε ≤ dev.pChargeMax)
    (h2 : 0 < y.pCharge t₂ →
      (if 0 < y.pDischarge t₁ then
        (dev.rho ^ (t₂.1 - t₁.1) / (dev.etaCharge * dev.etaDischarge)) * ε
       else dev.rho ^ (t₂.1 - t₁.1) * ε) ≤ y.pCharge t₂)
    (h2' : y.pCharge t₂ = 0 →
      (if 0 < y.pDischarge t₁ then y.pDischarge t₂ + dev.rho ^ (t₂.1 - t₁.1) * ε
       else y.pDischarge t₂ + dev.rho ^ (t₂.1 - t₁.1) * (dev.etaCharge * dev.etaDischarge) * ε) ≤
        dev.pDischargeMax)
    (hstate : ∀ s : Fin (T + 1), t₁.1 < s.1 → s.1 ≤ t₂.1 →
      y.state s + dev.rho ^ (s.1 - (t₁.1 + 1)) * increaseDelta dev y t₁ ε ≤ dev.sMax) :
    IsFeasibleFrom dev s0 T (increaseSegment dev y t₁ t₂ ε) := by
  set y' := increaseSegment dev y t₁ t₂ ε
  have hrho : 0 ≤ dev.rho ^ (t₂.1 - t₁.1) := pow_nonneg hdev.rho_pos.le _
  have hη : 0 < dev.etaCharge * dev.etaDischarge := hdev.roundTripEff_pos
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [y'] using hy.state_zero
  · refine state_succ_segment dev y y' ht (increaseDelta dev y t₁ ε) (fun s ↦ ?_) hy.state_succ ?_
      ?_ (fun t ht1 ht2 ↦ ?_)
    · simp only [y', increaseSegment_state]
    · rw [netStep_increaseSegment_t1 hy t₁ t₂ ε]
    · rw [netStep_increaseSegment_t2 hdev hy ht ε]
    · simp [netStep, y', increaseSegment, ht1, ht2]
  · intro t
    exact (hy.sMin_le_state t).trans (le_increaseSegment_state dev hdev y t₁ t₂ hε t.succ)
  · intro t
    simp only [y', increaseSegment]
    split_ifs with hs
    · exact hstate t.succ hs.1 hs.2
    · exact hy.state_le_sMax t
  · intro t
    simp only [y', increaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact le_rfl
    · exact add_nonneg (hy.pCharge_nonneg _) hε
    · have := h2 hp2; simp only [hp1', ↓reduceIte] at this; linarith
    · have := h2 hp2; simp only [hp1', ↓reduceIte] at this; linarith
    · exact le_rfl
    · exact hy.pCharge_nonneg _
  · intro t
    simp only [y', increaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact hdev.pChargeMax_pos.le
    · exact h1' (le_antisymm (not_lt.mp hp1) (hy.pDischarge_nonneg _))
    · exact (sub_le_self _ (mul_nonneg (div_nonneg hrho hη.le) hε)).trans (hy.pCharge_le_max _)
    · exact (sub_le_self _ (mul_nonneg hrho hε)).trans (hy.pCharge_le_max _)
    · exact hdev.pChargeMax_pos.le
    · exact hy.pCharge_le_max _
  · intro t
    simp only [y', increaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact sub_nonneg.mpr (h1 hp1)
    · exact le_rfl
    · exact le_rfl
    · exact add_nonneg (hy.pDischarge_nonneg _) (mul_nonneg hrho hε)
    · exact add_nonneg (hy.pDischarge_nonneg _) (mul_nonneg (mul_nonneg hrho hη.le) hε)
    · exact hy.pDischarge_nonneg _
  · intro t
    simp only [y', increaseSegment]
    split_ifs with ht1 hp1 ht2 hp2 hp1'
    · exact (sub_le_self _ hε).trans (hy.pDischarge_le_max _)
    · exact hdev.pDischargeMax_pos.le
    · exact hdev.pDischargeMax_pos.le
    · have := h2' (le_antisymm (not_lt.mp hp2) (hy.pCharge_nonneg _))
      simp only [hp1', ↓reduceIte] at this; exact this
    · have := h2' (le_antisymm (not_lt.mp hp2) (hy.pCharge_nonneg _))
      simp only [hp1', ↓reduceIte] at this; exact this
    · exact hy.pDischarge_le_max _
  · intro t
    simp only [y', increaseSegment]
    split_ifs <;> simp [hy.complementarity _]

/-- Four-case objective variation formula for `decreaseSegment`. -/
theorem objective_decreaseSegment (dev : Device) {s0 : ℝ} {T : ℕ} (price : Fin T → ℝ)
    {x : Schedule T} (hx : IsFeasibleFrom dev s0 T x) {t₁ t₂ : Fin T} (ht : t₁ < t₂) (ε : ℝ) :
    objective dev T price (decreaseSegment dev x t₁ t₂ ε) - objective dev T price x =
      dev.dt * ε * (price t₁ -
        if 0 < x.pCharge t₁ then
          if 0 < x.pDischarge t₂ then
            dev.rho ^ (t₂.1 - t₁.1) * (dev.etaCharge * dev.etaDischarge) * price t₂
          else dev.rho ^ (t₂.1 - t₁.1) * price t₂
        else
          if 0 < x.pDischarge t₂ then dev.rho ^ (t₂.1 - t₁.1) * price t₂
          else (dev.rho ^ (t₂.1 - t₁.1) / (dev.etaCharge * dev.etaDischarge)) * price t₂) := by
  set x' := decreaseSegment dev x t₁ t₂ ε
  simp only [objective_def, ← Finset.sum_sub_distrib]
  rw [sum_eq_add_of_ne ht.ne (fun t ↦ dev.dt * price t * (x'.pDischarge t - x'.pCharge t) -
      dev.dt * price t * (x.pDischarge t - x.pCharge t))
    (fun t ht1 ht2 ↦ by simp [x', decreaseSegment, ht1, ht2])]
  simp only [x', decreaseSegment, ↓reduceIte, ht.ne']
  by_cases h1 : 0 < x.pCharge t₁ <;> by_cases h2 : 0 < x.pDischarge t₂ <;>
    simp only [h1, h2, ↓reduceIte]
  · have hd1 : x.pDischarge t₁ = 0 := (mul_eq_zero.mp (hx.complementarity t₁)).resolve_left h1.ne'
    have hc2 : x.pCharge t₂ = 0 := (mul_eq_zero.mp (hx.complementarity t₂)).resolve_right h2.ne'
    rw [hd1, hc2]; ring
  · have hd1 : x.pDischarge t₁ = 0 := (mul_eq_zero.mp (hx.complementarity t₁)).resolve_left h1.ne'
    have hd2 : x.pDischarge t₂ = 0 := le_antisymm (not_lt.mp h2) (hx.pDischarge_nonneg t₂)
    rw [hd1, hd2]; ring
  · have hc1 : x.pCharge t₁ = 0 := le_antisymm (not_lt.mp h1) (hx.pCharge_nonneg t₁)
    have hc2 : x.pCharge t₂ = 0 := (mul_eq_zero.mp (hx.complementarity t₂)).resolve_right h2.ne'
    rw [hc1, hc2]; ring
  · have hc1 : x.pCharge t₁ = 0 := le_antisymm (not_lt.mp h1) (hx.pCharge_nonneg t₁)
    have hd2 : x.pDischarge t₂ = 0 := le_antisymm (not_lt.mp h2) (hx.pDischarge_nonneg t₂)
    rw [hc1, hd2]; ring

/-- Four-case objective variation formula for `increaseSegment`. -/
theorem objective_increaseSegment (dev : Device) {s0 : ℝ} {T : ℕ} (price : Fin T → ℝ)
    {y : Schedule T} (hy : IsFeasibleFrom dev s0 T y) {t₁ t₂ : Fin T} (ht : t₁ < t₂) (ε : ℝ) :
    objective dev T price (increaseSegment dev y t₁ t₂ ε) - objective dev T price y =
      dev.dt * ε * ((
        if 0 < y.pDischarge t₁ then
          if 0 < y.pCharge t₂ then
            (dev.rho ^ (t₂.1 - t₁.1) / (dev.etaCharge * dev.etaDischarge)) * price t₂
          else dev.rho ^ (t₂.1 - t₁.1) * price t₂
        else
          if 0 < y.pCharge t₂ then dev.rho ^ (t₂.1 - t₁.1) * price t₂
          else dev.rho ^ (t₂.1 - t₁.1) * (dev.etaCharge * dev.etaDischarge) * price t₂) -
        price t₁) := by
  set y' := increaseSegment dev y t₁ t₂ ε
  simp only [objective_def, ← Finset.sum_sub_distrib]
  rw [sum_eq_add_of_ne ht.ne (fun t ↦ dev.dt * price t * (y'.pDischarge t - y'.pCharge t) -
      dev.dt * price t * (y.pDischarge t - y.pCharge t))
    (fun t ht1 ht2 ↦ by simp [y', increaseSegment, ht1, ht2])]
  simp only [y', increaseSegment, ↓reduceIte, ht.ne']
  by_cases h1 : 0 < y.pDischarge t₁ <;> by_cases h2 : 0 < y.pCharge t₂ <;>
    simp only [h1, h2, ↓reduceIte]
  · have hc1 : y.pCharge t₁ = 0 := (mul_eq_zero.mp (hy.complementarity t₁)).resolve_right h1.ne'
    have hd2 : y.pDischarge t₂ = 0 := (mul_eq_zero.mp (hy.complementarity t₂)).resolve_left h2.ne'
    rw [hc1, hd2]; ring
  · have hc1 : y.pCharge t₁ = 0 := (mul_eq_zero.mp (hy.complementarity t₁)).resolve_right h1.ne'
    have hc2 : y.pCharge t₂ = 0 := le_antisymm (not_lt.mp h2) (hy.pCharge_nonneg t₂)
    rw [hc1, hc2]; ring
  · have hd1 : y.pDischarge t₁ = 0 := le_antisymm (not_lt.mp h1) (hy.pDischarge_nonneg t₁)
    have hd2 : y.pDischarge t₂ = 0 := (mul_eq_zero.mp (hy.complementarity t₂)).resolve_left h2.ne'
    rw [hd1, hd2]; ring
  · have hd1 : y.pDischarge t₁ = 0 := le_antisymm (not_lt.mp h1) (hy.pDischarge_nonneg t₁)
    have hc2 : y.pCharge t₂ = 0 := le_antisymm (not_lt.mp h2) (hy.pCharge_nonneg t₂)
    rw [hd1, hc2]; ring


end Papers.arxiv_2411_17463
