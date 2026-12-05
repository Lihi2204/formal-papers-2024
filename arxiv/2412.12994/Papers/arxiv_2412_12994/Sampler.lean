/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Carbajal, José Luis Romero, "Model
   agnostic signal encoding by leaky integrate and fire, performance and uncertainty",
   arXiv:2412.12994, https://arxiv.org/abs/2412.12994, DOI:
   https://doi.org/10.1016/j.acha.2026.101856. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12994.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Leaky Integrate-and-Fire (LIF) Sampler Specification, Existence, Uniqueness, and Witnesses

This module formalizes the recursive leaky integrate-and-fire (LIF) time-encoding machine on
`[0, T]` from Section 2.1 of Carbajal–Romero (`arXiv:2412.12994`):

1. **Specification (`IsLIFOutput`)**: minimal firing times `0 < t_0 < ... < t_{n-1} ≤ T`,
   firing threshold `‖∫_{t_{k-1}}^{t_k} f(x) e^{α(x - t_k)} dx‖ = θ`, strict sub-threshold
   charge on `[t_{k-1}, t_k)` and `[t_last, T]`, and unit-modulus phases `q_k`.
2. **Structural properties**: strict monotonicity, positivity, upper bound `t_k ≤ T`, unit
   phases, spike-count bound `n ≤ 1 + (1 / θ) * ∫_0^T ‖f(x)‖ dx` (`\eqref{eq_bound_n}`),
   uniqueness (`IsLIFOutput.unique`), and dilation invariance (`IsLIFOutput.rescale`).
3. **Constructive existence (`exists_isLIFOutput`)**: well-founded recursion on `[0, T]` with
   step lower bound `θ / (‖f‖_∞ + 1)`.
4. **Sanity witnesses**: concrete zero-signal and constant-signal LIF checks.

## Main declarations

- `Papers.«arxiv-2412.12994».prevTime`, `Papers.«arxiv-2412.12994».lastTime`,
  `Papers.«arxiv-2412.12994».IsLIFOutput`
- `Papers.«arxiv-2412.12994».IsLIFOutput.card_le_integral_div_theta`,
  `Papers.«arxiv-2412.12994».IsLIFOutput.card_le_one_add_integral_div_theta`
- `Papers.«arxiv-2412.12994».IsLIFOutput.unique`, `Papers.«arxiv-2412.12994».IsLIFOutput.rescale`
- `Papers.«arxiv-2412.12994».exists_isLIFOutput`
- `Papers.«arxiv-2412.12994».isLIFOutput_zero`
-/

@[expose] public section

open MeasureTheory Set Filter Topology Real
open scoped BigOperators ENNReal

namespace Papers.arxiv_2412_12994

/-- Preceding time index `t_{k-1}` (with `t_0 = 0`) for a `Fin n` spike vector. -/
def prevTime {n : ℕ} (t : Fin n → ℝ) (k : Fin n) : ℝ :=
  if _h : k.val = 0 then 0 else t ⟨k.val - 1, by omega⟩

theorem prevTime_zero {n : ℕ} (t : Fin n → ℝ) (h0 : 0 < n) :
    prevTime t ⟨0, h0⟩ = 0 := rfl

theorem prevTime_succ {n : ℕ} (t : Fin n → ℝ) {k : ℕ} (hk : k + 1 < n) :
    prevTime t ⟨k + 1, hk⟩ = t ⟨k, Nat.lt_of_succ_lt hk⟩ := by
  simp [prevTime]

/-- Final firing time `t_n` (or `0` when `n = 0`) for a `Fin n` spike vector. -/
def lastTime {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  if h : n = 0 then 0 else t ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one⟩

theorem lastTime_zero (t : Fin 0 → ℝ) : lastTime t = 0 := rfl

theorem lastTime_pos {n : ℕ} (hn : 0 < n) (t : Fin n → ℝ) :
    lastTime t = t ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  simp [lastTime, hn.ne']

/-- Specification predicate for the recursive leaky integrate-and-fire (LIF) sampler on `[0, T]`
with leakage `α > 0` and firing threshold `θ > 0`:
`0 < t_0 < t_1 < ... < t_{n-1} ≤ T`, minimal hitting times `‖∫_{t_{k-1}}^{t_k} ...‖ = θ`,
strict sub-threshold charge on `[t_{k-1}, t_k)` and on `[t_last, T]`, and unit-modulus phases
`q_k = (∫_{t_{k-1}}^{t_k} ...) / ‖∫_{t_{k-1}}^{t_k} ...‖`. -/
def IsLIFOutput (f : ℝ → ℂ) (α θ T : ℝ) (n : ℕ) (t : Fin n → ℝ) (q : Fin n → ℂ) : Prop :=
  0 < α ∧ 0 < θ ∧ 0 ≤ T ∧
    (∀ k : Fin n, prevTime t k < t k) ∧
    lastTime t ≤ T ∧
    (∀ k : Fin n, ‖leakyIntegral f α (prevTime t k) (t k)‖ = θ) ∧
    (∀ k : Fin n, ∀ s ∈ Set.Ico (prevTime t k) (t k),
      ‖leakyIntegral f α (prevTime t k) s‖ < θ) ∧
    (∀ s ∈ Set.Icc (lastTime t) T, ‖leakyIntegral f α (lastTime t) s‖ < θ) ∧
    (∀ k : Fin n, q k = leakyIntegral f α (prevTime t k) (t k) /
      ((‖leakyIntegral f α (prevTime t k) (t k)‖ : ℝ) : ℂ))

theorem isLIFOutput_def (f : ℝ → ℂ) (α θ T : ℝ) (n : ℕ) (t : Fin n → ℝ) (q : Fin n → ℂ) :
    IsLIFOutput f α θ T n t q =
      (0 < α ∧ 0 < θ ∧ 0 ≤ T ∧
        (∀ k : Fin n, prevTime t k < t k) ∧
        lastTime t ≤ T ∧
        (∀ k : Fin n, ‖leakyIntegral f α (prevTime t k) (t k)‖ = θ) ∧
        (∀ k : Fin n, ∀ s ∈ Set.Ico (prevTime t k) (t k),
          ‖leakyIntegral f α (prevTime t k) s‖ < θ) ∧
        (∀ s ∈ Set.Icc (lastTime t) T, ‖leakyIntegral f α (lastTime t) s‖ < θ) ∧
        (∀ k : Fin n, q k = leakyIntegral f α (prevTime t k) (t k) /
          ((‖leakyIntegral f α (prevTime t k) (t k)‖ : ℝ) : ℂ))) := rfl

namespace IsLIFOutput

theorem alpha_pos {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) : 0 < α := h.1

theorem theta_pos {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) : 0 < θ := h.2.1

theorem strictMono_times {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) : StrictMono t := by
  have hstep : ∀ i j : ℕ, ∀ hij : i < j, ∀ hj : j < n,
      t ⟨i, Nat.lt_trans hij hj⟩ < t ⟨j, hj⟩ := by
    intro i j hij
    induction hij with
    | refl =>
      intro hj
      simpa only [prevTime_succ] using h.2.2.2.1 ⟨i + 1, hj⟩
    | step _ ih =>
      intro hj
      have hj' : _ < n := Nat.lt_of_succ_lt hj
      exact (ih hj').trans (by simpa only [prevTime_succ] using h.2.2.2.1 ⟨_, hj⟩)
  intro i j hij
  exact hstep i.val j.val hij j.isLt

theorem times_pos {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) (k : Fin n) : 0 < t k := by
  have : NeZero n := ⟨k.pos.ne'⟩
  have h0 : 0 < t ⟨0, k.pos⟩ := by
    simpa only [prevTime_zero t k.pos] using h.2.2.2.1 ⟨0, k.pos⟩
  rcases eq_or_lt_of_le (Fin.zero_le k) with hk0 | hk0
  · rw [← hk0]
    exact h0
  · exact h0.trans (h.strictMono_times hk0)

theorem times_le_T {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) (k : Fin n) : t k ≤ T := by
  have hlast := h.2.2.2.2.1
  rw [lastTime_pos k.pos] at hlast
  rcases eq_or_lt_of_le (Nat.le_pred_of_lt k.isLt) with hkl | hkl
  · have hk : k = ⟨n - 1, Nat.sub_lt k.pos zero_lt_one⟩ := Fin.ext hkl
    exact hk ▸ hlast
  · exact (h.strictMono_times hkl).le.trans hlast

theorem nonneg_lastTime {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) : 0 ≤ lastTime t := by
  by_cases hn : n = 0
  · subst hn; simp [lastTime]
  · rw [lastTime_pos (Nat.pos_of_ne_zero hn)]
    exact (h.times_pos ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero hn) zero_lt_one⟩).le

theorem norm_leakyIntegral_eq_theta {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ}
    {q : Fin n → ℂ} (h : IsLIFOutput f α θ T n t q) (k : Fin n) :
    ‖leakyIntegral f α (prevTime t k) (t k)‖ = θ :=
  h.2.2.2.2.2.1 k

theorem phase_eq_div_theta {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) (k : Fin n) :
    q k = leakyIntegral f α (prevTime t k) (t k) / (θ : ℂ) := by
  rw [h.2.2.2.2.2.2.2.2 k, h.norm_leakyIntegral_eq_theta k]

theorem leakyIntegral_eq_phase_mul_theta {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ}
    {q : Fin n → ℂ} (h : IsLIFOutput f α θ T n t q) (k : Fin n) :
    leakyIntegral f α (prevTime t k) (t k) = q k * (θ : ℂ) := by
  rw [h.phase_eq_div_theta k, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h.theta_pos.ne')]

theorem norm_phase {f : ℝ → ℂ} {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ}
    (h : IsLIFOutput f α θ T n t q) (k : Fin n) : ‖q k‖ = 1 := by
  rw [h.phase_eq_div_theta k, norm_div, h.norm_leakyIntegral_eq_theta k, Complex.norm_real,
    Real.norm_of_nonneg h.theta_pos.le, div_self h.theta_pos.ne']

/-- Bound on total number of firing times: `n ≤ (1 / θ) * ∫_{0}^{T} ‖f(x)‖ dx`. -/
theorem card_le_integral_div_theta {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ} (h : IsLIFOutput f α θ T n t q) :
    (n : ℝ) ≤ (1 / θ) * ∫ x in Set.Icc 0 T, ‖f x‖ := by
  have hθ := h.theta_pos
  have hsum : (n : ℝ) * θ ≤ ∫ x in Set.Icc 0 T, ‖f x‖ := by
    have hstep : ∀ k : Fin n, θ ≤ ∫ x in Set.Ioc (prevTime t k) (t k), ‖f x‖ := fun k ↦ by
      rw [← h.norm_leakyIntegral_eq_theta k]
      have hle := norm_leakyIntegral_le_integral_norm hf h.alpha_pos.le (h.2.2.2.1 k).le
      rwa [integral_Icc_eq_integral_Ioc] at hle
    have hsum_step : (n : ℝ) * θ ≤ ∑ k : Fin n, ∫ x in Set.Ioc (prevTime t k) (t k), ‖f x‖ := by
      calc
        (n : ℝ) * θ = ∑ _k : Fin n, θ := by simp
        _ ≤ ∑ k : Fin n, ∫ x in Set.Ioc (prevTime t k) (t k), ‖f x‖ :=
          Finset.sum_le_sum fun k _ ↦ hstep k
    have htele : ∀ m : ℕ, ∀ hm : m ≤ n,
        (∑ k : Fin m, ∫ x in Set.Ioc (prevTime t ⟨k.val, lt_of_lt_of_le k.isLt hm⟩)
            (t ⟨k.val, lt_of_lt_of_le k.isLt hm⟩), ‖f x‖) =
          ∫ x in Set.Ioc 0 (if hm0 : m = 0 then (0 : ℝ) else
              t ⟨m - 1, lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hm0) zero_lt_one) hm⟩),
            ‖f x‖ := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hm' : m ≤ n := Nat.le_of_succ_le hm
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc]
        rw [ih hm']
        have hloc : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ ↦ ‖f x‖) volume a b := fun a b ↦
          memLp_top_intervalIntegrable_norm hf a b
        by_cases hm0 : m = 0
        · subst hm0
          simp only [↓reduceDIte, Set.Ioc_self, Measure.restrict_empty, integral_zero_measure,
            zero_add, Fin.val_last, prevTime_zero t hm]
          rfl
        · have h1 : (0 : ℝ) ≤ t ⟨m - 1, by omega⟩ := (h.times_pos _).le
          have h2 : t ⟨m - 1, by omega⟩ ≤ t ⟨m, hm⟩ := by
            have hprev : prevTime t ⟨m, hm⟩ = t ⟨m - 1, by omega⟩ := by simp [prevTime, hm0]
            rw [← hprev]
            exact (h.2.2.2.1 ⟨m, hm⟩).le
          simp only [hm0, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (hloc 0 (t ⟨m - 1, by omega⟩)) (hloc (t ⟨m - 1, by omega⟩) (t ⟨m, hm⟩))
          rw [intervalIntegral.integral_of_le h1, intervalIntegral.integral_of_le h2,
            intervalIntegral.integral_of_le (h1.trans h2)] at hadd
          simp only [Fin.val_last]
          have hprev : prevTime t ⟨m, hm⟩ = t ⟨m - 1, by omega⟩ := by simp [prevTime, hm0]
          rw [hprev]
          exact hadd
    have hfin := htele n le_rfl
    have hsplit_eq : (∑ k : Fin n, ∫ x in Set.Ioc (prevTime t k) (t k), ‖f x‖) =
        ∫ x in Set.Ioc 0 (lastTime t), ‖f x‖ := by
      simpa only [lastTime] using hfin
    refine hsum_step.trans ?_
    rw [hsplit_eq, integral_Icc_eq_integral_Ioc]
    refine setIntegral_mono_set ?_ (ae_of_all _ fun _ ↦ norm_nonneg _) ?_
    · exact memLp_top_integrableOn_Ioc_norm hf 0 T
    · exact Eventually.of_forall fun x hx ↦ ⟨hx.1, hx.2.trans h.2.2.2.2.1⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hθ]
  exact hsum

/-- Paper inequality `\eqref{eq_bound_n}`: `n ≤ 1 + (1 / θ) * ∫_{0}^{T} ‖f(x)‖ dx`. -/
theorem card_le_one_add_integral_div_theta {f : ℝ → ℂ} (hf : MemLp f ∞ volume)
    {α θ T : ℝ} {n : ℕ} {t : Fin n → ℝ} {q : Fin n → ℂ} (h : IsLIFOutput f α θ T n t q) :
    (n : ℝ) ≤ 1 + (1 / θ) * ∫ x in Set.Icc 0 T, ‖f x‖ :=
  (h.card_le_integral_div_theta hf).trans (le_add_of_nonneg_left zero_le_one)

/-- Uniqueness of the LIF output `(n, t, q)` for fixed `(f, α, θ, T)`. -/
theorem unique {f : ℝ → ℂ} {α θ T : ℝ} {n₁ n₂ : ℕ}
    {t₁ : Fin n₁ → ℝ} {q₁ : Fin n₁ → ℂ} {t₂ : Fin n₂ → ℝ} {q₂ : Fin n₂ → ℂ}
    (h₁ : IsLIFOutput f α θ T n₁ t₁ q₁) (h₂ : IsLIFOutput f α θ T n₂ t₂ q₂) :
    n₁ = n₂ ∧
      (∀ (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂), t₁ ⟨k, hk₁⟩ = t₂ ⟨k, hk₂⟩) ∧
      (∀ (k : ℕ) (hk₁ : k < n₁) (hk₂ : k < n₂), q₁ ⟨k, hk₁⟩ = q₂ ⟨k, hk₂⟩) := by
  have hprefix : ∀ k : ℕ, ∀ (hk₁ : k < n₁) (hk₂ : k < n₂),
      t₁ ⟨k, hk₁⟩ = t₂ ⟨k, hk₂⟩ := by
    intro k
    induction k with
    | zero =>
      intro hk₁ hk₂
      have ht₁ := h₁.2.2.2.2.2.1 ⟨0, hk₁⟩
      have ht₂ := h₂.2.2.2.2.2.1 ⟨0, hk₂⟩
      rw [prevTime_zero _ hk₁] at ht₁
      rw [prevTime_zero _ hk₂] at ht₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hm := h₂.2.2.2.2.2.2.1 ⟨0, hk₂⟩ (t₁ ⟨0, hk₁⟩)
          ⟨by simpa only [prevTime_zero] using (h₁.2.2.2.1 ⟨0, hk₁⟩).le, hlt⟩
        rw [prevTime_zero] at hm
        linarith
      · have hm := h₁.2.2.2.2.2.2.1 ⟨0, hk₁⟩ (t₂ ⟨0, hk₂⟩)
          ⟨by simpa only [prevTime_zero] using (h₂.2.2.2.1 ⟨0, hk₂⟩).le, hlt⟩
        rw [prevTime_zero] at hm
        linarith
    | succ k ih =>
      intro hk₁ hk₂
      have heq_prev := ih (Nat.lt_of_succ_lt hk₁) (Nat.lt_of_succ_lt hk₂)
      have hp₁ : prevTime t₁ ⟨k + 1, hk₁⟩ = prevTime t₂ ⟨k + 1, hk₂⟩ := by
        simp only [prevTime_succ, heq_prev]
      have ht₁ := h₁.2.2.2.2.2.1 ⟨k + 1, hk₁⟩
      have ht₂ := h₂.2.2.2.2.2.1 ⟨k + 1, hk₂⟩
      rw [hp₁] at ht₁
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hm := h₂.2.2.2.2.2.2.1 ⟨k + 1, hk₂⟩ (t₁ ⟨k + 1, hk₁⟩)
          ⟨hp₁ ▸ (h₁.2.2.2.1 ⟨k + 1, hk₁⟩).le, hlt⟩
        linarith
      · have hm := h₁.2.2.2.2.2.2.1 ⟨k + 1, hk₁⟩ (t₂ ⟨k + 1, hk₂⟩)
          ⟨hp₁.symm ▸ (h₂.2.2.2.1 ⟨k + 1, hk₂⟩).le, hlt⟩
        rw [hp₁] at hm
        linarith
  have hn : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hstop := h₁.2.2.2.2.2.2.2.1 (t₂ ⟨n₁, hlt⟩)
      have hlast_eq : lastTime t₁ = prevTime t₂ ⟨n₁, hlt⟩ := by
        by_cases hn₁ : n₁ = 0
        · subst hn₁; simp [lastTime, prevTime]
        · simp [lastTime, prevTime, hn₁, hprefix (n₁ - 1) (by omega) (by omega)]
      have hmem : t₂ ⟨n₁, hlt⟩ ∈ Set.Icc (lastTime t₁) T :=
        ⟨hlast_eq ▸ (h₂.2.2.2.1 ⟨n₁, hlt⟩).le, h₂.times_le_T ⟨n₁, hlt⟩⟩
      have hm := hstop hmem
      rw [hlast_eq, h₂.norm_leakyIntegral_eq_theta ⟨n₁, hlt⟩] at hm
      exact lt_irrefl θ hm
    · have hstop := h₂.2.2.2.2.2.2.2.1 (t₁ ⟨n₂, hlt⟩)
      have hlast_eq : lastTime t₂ = prevTime t₁ ⟨n₂, hlt⟩ := by
        by_cases hn₂ : n₂ = 0
        · subst hn₂; simp [lastTime, prevTime]
        · simp [lastTime, prevTime, hn₂, hprefix (n₂ - 1) (by omega) (by omega)]
      have hmem : t₁ ⟨n₂, hlt⟩ ∈ Set.Icc (lastTime t₂) T :=
        ⟨hlast_eq ▸ (h₁.2.2.2.1 ⟨n₂, hlt⟩).le, h₁.times_le_T ⟨n₂, hlt⟩⟩
      have hm := hstop hmem
      rw [hlast_eq, h₁.norm_leakyIntegral_eq_theta ⟨n₂, hlt⟩] at hm
      exact lt_irrefl θ hm
  refine ⟨hn, hprefix, fun k hk₁ hk₂ ↦ ?_⟩
  have ht_eq := hprefix k hk₁ hk₂
  have hp_eq : prevTime t₁ ⟨k, hk₁⟩ = prevTime t₂ ⟨k, hk₂⟩ := by
    by_cases hk0 : k = 0
    · subst hk0; simp [prevTime]
    · simp [prevTime, hk0, hprefix (k - 1) (by omega) (by omega)]
  rw [h₁.phase_eq_div_theta, h₂.phase_eq_div_theta, ht_eq, hp_eq]

/-- Rescaling invariance of the LIF sampler under dilation by `Ω > 0`. -/
theorem rescale {f : ℝ → ℂ} {α θ T Ω : ℝ} (hΩ : 0 < Ω) {n : ℕ}
    {t : Fin n → ℝ} {q : Fin n → ℂ} :
    IsLIFOutput f α θ T n t q ↔
      IsLIFOutput (fun x ↦ (Ω : ℂ)⁻¹ * f (x / Ω)) (α / Ω) θ (Ω * T) n
        (fun k ↦ Ω * t k) q := by
  have hprev (k : Fin n) : prevTime (fun j ↦ Ω * t j) k = Ω * prevTime t k := by
    by_cases hk : k.val = 0
    · simp [prevTime, hk]
    · simp [prevTime, hk]
  have hlast : lastTime (fun j ↦ Ω * t j) = Ω * lastTime t := by
    by_cases hn : n = 0
    · simp [lastTime, hn]
    · simp [lastTime, hn]
  constructor
  · intro h
    refine ⟨div_pos h.1 hΩ, h.2.1, mul_nonneg hΩ.le h.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      rw [hprev k]
      exact mul_lt_mul_of_pos_left (h.2.2.2.1 k) hΩ
    · rw [hlast]
      exact mul_le_mul_of_nonneg_left h.2.2.2.2.1 hΩ.le
    · intro k
      rw [hprev k, leakyIntegral_rescale hΩ]
      exact h.2.2.2.2.2.1 k
    · intro k s hs
      rw [hprev k] at hs ⊢
      have hs' : s / Ω ∈ Set.Ico (prevTime t k) (t k) :=
        ⟨(le_div_iff₀' hΩ).mpr hs.1, (div_lt_iff₀' hΩ).mpr hs.2⟩
      have hres := h.2.2.2.2.2.2.1 k (s / Ω) hs'
      rwa [← leakyIntegral_rescale hΩ, mul_div_cancel₀ _ hΩ.ne'] at hres
    · intro s hs
      rw [hlast] at hs ⊢
      have hs' : s / Ω ∈ Set.Icc (lastTime t) T :=
        ⟨(le_div_iff₀' hΩ).mpr hs.1, (div_le_iff₀' hΩ).mpr hs.2⟩
      have hres := h.2.2.2.2.2.2.2.1 (s / Ω) hs'
      rwa [← leakyIntegral_rescale hΩ, mul_div_cancel₀ _ hΩ.ne'] at hres
    · intro k
      rw [hprev k, leakyIntegral_rescale hΩ]
      exact h.2.2.2.2.2.2.2.2 k
  · intro h
    have hα : 0 < α := by
      have hdiv := h.1
      rw [lt_div_iff₀ hΩ, zero_mul] at hdiv
      exact hdiv
    have hT : 0 ≤ T := nonneg_of_mul_nonneg_right h.2.2.1 hΩ
    refine ⟨hα, h.2.1, hT, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have hk := h.2.2.2.1 k
      rw [hprev k] at hk
      exact lt_of_mul_lt_mul_left hk hΩ.le
    · have hl := h.2.2.2.2.1
      rw [hlast] at hl
      exact le_of_mul_le_mul_left hl hΩ
    · intro k
      have hk := h.2.2.2.2.2.1 k
      rwa [hprev k, leakyIntegral_rescale hΩ] at hk
    · intro k s hs
      have hs' : Ω * s ∈ Set.Ico (prevTime (fun j ↦ Ω * t j) k) (Ω * t k) := by
        rw [hprev k]
        exact ⟨mul_le_mul_of_nonneg_left hs.1 hΩ.le, mul_lt_mul_of_pos_left hs.2 hΩ⟩
      have hk := h.2.2.2.2.2.2.1 k (Ω * s) hs'
      rwa [hprev k, leakyIntegral_rescale hΩ] at hk
    · intro s hs
      have hs' : Ω * s ∈ Set.Icc (lastTime (fun j ↦ Ω * t j)) (Ω * T) := by
        rw [hlast]
        exact ⟨mul_le_mul_of_nonneg_left hs.1 hΩ.le, mul_le_mul_of_nonneg_left hs.2 hΩ.le⟩
      have hl := h.2.2.2.2.2.2.2.1 (Ω * s) hs'
      rwa [hlast, leakyIntegral_rescale hΩ] at hl
    · intro k
      have hk := h.2.2.2.2.2.2.2.2 k
      rwa [hprev k, leakyIntegral_rescale hΩ] at hk

end IsLIFOutput

private def IsLIFListFrom (f : ℝ → ℂ) (α θ T cur : ℝ) : List (ℝ × ℂ) → Prop
  | [] => ∀ s ∈ Set.Icc cur T, ‖leakyIntegral f α cur s‖ < θ
  | (t₀, q₀) :: rest =>
    cur < t₀ ∧ t₀ ≤ T ∧
      ‖leakyIntegral f α cur t₀‖ = θ ∧
      (∀ s ∈ Set.Ico cur t₀, ‖leakyIntegral f α cur s‖ < θ) ∧
      q₀ = leakyIntegral f α cur t₀ / ((‖leakyIntegral f α cur t₀‖ : ℝ) : ℂ) ∧
      IsLIFListFrom f α θ T t₀ rest

private lemma nextFire_spec {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α θ T cur : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (_hcur : cur ≤ T)
    (hne : ({s ∈ Set.Icc cur T | θ ≤ ‖leakyIntegral f α cur s‖}).Nonempty) :
    let s₀ := sInf {s ∈ Set.Icc cur T | θ ≤ ‖leakyIntegral f α cur s‖}
    cur + θ / (linftyNorm f + 1) < s₀ ∧
      s₀ ≤ T ∧
      ‖leakyIntegral f α cur s₀‖ = θ ∧
      ∀ s ∈ Set.Ico cur s₀, ‖leakyIntegral f α cur s‖ < θ := by
  classical
  let S : Set ℝ := {s ∈ Set.Icc cur T | θ ≤ ‖leakyIntegral f α cur s‖}
  have hcont : Continuous (fun s : ℝ ↦ ‖leakyIntegral f α cur s‖) :=
    continuous_norm.comp (continuous_leakyIntegral hf α cur)
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hcont)
  have hS_bdd : BddBelow S := ⟨cur, fun _ hs ↦ hs.1.1⟩
  have hs₀_mem : sInf S ∈ S := hS_closed.csInf_mem hne hS_bdd
  have hlt : ∀ s ∈ Set.Ico cur (sInf S), ‖leakyIntegral f α cur s‖ < θ := by
    intro s hs
    by_contra hge
    push Not at hge
    have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans hs₀_mem.1.2⟩, hge⟩
    exact not_le_of_gt hs.2 (csInf_le hS_bdd hs_mem)
  have heq : ‖leakyIntegral f α cur (sInf S)‖ = θ := by
    refine le_antisymm ?_ hs₀_mem.2
    by_contra hgt
    push Not at hgt
    have h0 : ‖leakyIntegral f α cur cur‖ = 0 := by simp
    have hivt : θ ∈ Set.Icc ‖leakyIntegral f α cur cur‖ ‖leakyIntegral f α cur (sInf S)‖ :=
      ⟨by rw [h0]; exact hθ.le, le_of_lt hgt⟩
    obtain ⟨s₁, hs₁_mem, hs₁_eq⟩ := intermediate_value_Icc hs₀_mem.1.1 hcont.continuousOn hivt
    have hs₁_lt : s₁ < sInf S := by
      rcases eq_or_lt_of_le hs₁_mem.2 with rfl | h1lt
      · linarith
      · exact h1lt
    have hs₁_lt_θ := hlt s₁ ⟨hs₁_mem.1, hs₁_lt⟩
    linarith
  have hstep : cur + θ / (linftyNorm f + 1) < sInf S := by
    have hbd := norm_leakyIntegral_le_linftyNorm hf hα.le hs₀_mem.1.1
    rw [heq] at hbd
    have hM : linftyNorm f < linftyNorm f + 1 := lt_add_one _
    have hMpos : 0 < linftyNorm f + 1 := by linarith [linftyNorm_nonneg f]
    have hpos_diff : 0 ≤ sInf S - cur := sub_nonneg.mpr hs₀_mem.1.1
    have hstrict : θ < (linftyNorm f + 1) * (sInf S - cur) := by
      by_cases hdiff0 : sInf S - cur = 0
      · rw [hdiff0, mul_zero] at hbd
        linarith
      · have hdiff_pos : 0 < sInf S - cur := lt_of_le_of_ne hpos_diff (Ne.symm hdiff0)
        exact hbd.trans_lt (mul_lt_mul_of_pos_right hM hdiff_pos)
    have hdiv : θ / (linftyNorm f + 1) < sInf S - cur := (div_lt_iff₀' hMpos).mpr hstrict
    linarith
  exact ⟨hstep, hs₀_mem.1.2, heq, hlt⟩

private noncomputable def lifListRec {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α θ T : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (hT : 0 ≤ T) (cur : ℝ) (hcur : cur ≤ T) : List (ℝ × ℂ) :=
  let S : Set ℝ := {s ∈ Set.Icc cur T | θ ≤ ‖leakyIntegral f α cur s‖}
  have : Decidable S.Nonempty := Classical.propDecidable _
  if hne : S.Nonempty then
    let s₀ := sInf S
    let q₀ := leakyIntegral f α cur s₀ / ((‖leakyIntegral f α cur s₀‖ : ℝ) : ℂ)
    have hspec := nextFire_spec hf hα hθ hcur hne
    have hs₀_le : s₀ ≤ T := hspec.2.1
    (s₀, q₀) :: lifListRec hf hα hθ hT s₀ hs₀_le
  else
    []
termination_by Nat.floor ((T - cur) / (θ / (linftyNorm f + 1)))
decreasing_by
  have hMpos : 0 < linftyNorm f + 1 := by linarith [linftyNorm_nonneg f]
  set δ : ℝ := θ / (linftyNorm f + 1)
  have hδ : 0 < δ := div_pos hθ hMpos
  have hgap : cur + δ < s₀ := hspec.1
  have hb_nonneg : 0 ≤ (T - s₀) / δ := div_nonneg (sub_nonneg.mpr hs₀_le) hδ.le
  have hle_sub : (T - s₀) / δ + 1 ≤ (T - cur) / δ := by
    have h1 : T - s₀ + δ ≤ T - cur := by linarith
    calc
      (T - s₀) / δ + 1 = (T - s₀ + δ) / δ := by field_simp
      _ ≤ (T - cur) / δ := div_le_div_of_nonneg_right h1 hδ.le
  have hfloor : Nat.floor ((T - s₀) / δ) + 1 ≤ Nat.floor ((T - cur) / δ) := by
    rw [← Nat.floor_add_one hb_nonneg]
    exact Nat.floor_mono hle_sub
  exact Nat.lt_of_succ_le hfloor

private lemma lifListRec_eq {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α θ T : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (hT : 0 ≤ T) (cur : ℝ) (hcur : cur ≤ T) :
    lifListRec hf hα hθ hT cur hcur =
      let S : Set ℝ := {s ∈ Set.Icc cur T | θ ≤ ‖leakyIntegral f α cur s‖}
      have : Decidable S.Nonempty := Classical.propDecidable _
      if hne : S.Nonempty then
        let s₀ := sInf S
        let q₀ := leakyIntegral f α cur s₀ / ((‖leakyIntegral f α cur s₀‖ : ℝ) : ℂ)
        have hspec := nextFire_spec hf hα hθ hcur hne
        (s₀, q₀) :: lifListRec hf hα hθ hT s₀ hspec.2.1
      else
        [] := by
  conv_lhs => unfold lifListRec

private lemma isLIFListFrom_lifListRec {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α θ T : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (hT : 0 ≤ T) (cur : ℝ) (hcur : cur ≤ T) :
    IsLIFListFrom f α θ T cur (lifListRec hf hα hθ hT cur hcur) := by
  classical
  let δ : ℝ := θ / (linftyNorm f + 1)
  have hMpos : 0 < linftyNorm f + 1 := by linarith [linftyNorm_nonneg f]
  have hδ : 0 < δ := div_pos hθ hMpos
  let N : ℕ := Nat.floor ((T - cur) / δ)
  have haux : ∀ (m : ℕ) (c : ℝ) (hc : c ≤ T), Nat.floor ((T - c) / δ) ≤ m →
      IsLIFListFrom f α θ T c (lifListRec hf hα hθ hT c hc) := by
    intro m
    induction m with
    | zero =>
      intro c hc hm
      rw [lifListRec_eq]
      dsimp only
      split_ifs with hne
      · have hspec := nextFire_spec hf hα hθ hc hne
        have hstep : 1 ≤ (T - c) / δ := by
          have : δ ≤ T - c := by linarith [hspec.1, hspec.2.1]
          exact (one_le_div hδ).mpr this
        have hfloor1 : 1 ≤ Nat.floor ((T - c) / δ) := (Nat.one_le_floor_iff _).mpr hstep
        omega
      · intro s hs
        by_contra hge
        push Not at hge
        exact hne ⟨s, hs, hge⟩
    | succ m ih =>
      intro c hc hm
      rw [lifListRec_eq]
      dsimp only
      split_ifs with hne
      · have hspec := nextFire_spec hf hα hθ hc hne
        set s₀ := sInf {s ∈ Set.Icc c T | θ ≤ ‖leakyIntegral f α c s‖}
        have hcur_lt : c < s₀ := lt_trans (lt_add_of_pos_right c hδ) hspec.1
        have hle_sub : (T - s₀) / δ + 1 ≤ (T - c) / δ := by
          have h1 : T - s₀ + δ ≤ T - c := by linarith [hspec.1]
          calc
            (T - s₀) / δ + 1 = (T - s₀ + δ) / δ := by field_simp
            _ ≤ (T - c) / δ := div_le_div_of_nonneg_right h1 hδ.le
        have hb_nonneg : 0 ≤ (T - s₀) / δ := div_nonneg (sub_nonneg.mpr hspec.2.1) hδ.le
        have hfloor : Nat.floor ((T - s₀) / δ) + 1 ≤ Nat.floor ((T - c) / δ) := by
          rw [← Nat.floor_add_one hb_nonneg]
          exact Nat.floor_mono hle_sub
        refine ⟨hcur_lt, hspec.2.1, hspec.2.2.1, hspec.2.2.2, rfl,
          ih s₀ hspec.2.1 (by omega)⟩
      · intro s hs
        by_contra hge
        push Not at hge
        exact hne ⟨s, hs, hge⟩
  exact haux N cur hcur le_rfl

/-- Constructive existence of the unique LIF output `(n, t, q)` for any `f ∈ L^∞(ℝ, ℂ)` with
`α > 0`, `θ > 0`, and `T ≥ 0`. -/
theorem exists_isLIFOutput {f : ℝ → ℂ} (hf : MemLp f ∞ volume) {α θ T : ℝ}
    (hα : 0 < α) (hθ : 0 < θ) (hT : 0 ≤ T) :
    ∃ (n : ℕ) (t : Fin n → ℝ) (q : Fin n → ℂ), IsLIFOutput f α θ T n t q := by
  classical
  let L := lifListRec hf hα hθ hT 0 hT
  have hL := isLIFListFrom_lifListRec hf hα hθ hT 0 hT
  refine ⟨L.length, fun k ↦ (L[k.val]).1, fun k ↦ (L[k.val]).2, ?_⟩
  have hgen : ∀ (L : List (ℝ × ℂ)) (cur : ℝ), cur ≤ T → IsLIFListFrom f α θ T cur L →
      (∀ k : Fin L.length,
        (if _hk0 : k.val = 0 then cur else (L[k.val - 1]).1) < (L[k.val]).1) ∧
      (if hn0 : L.length = 0 then cur else
        (L[L.length - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)).1) ≤ T ∧
      (∀ k : Fin L.length,
        ‖leakyIntegral f α (if _hk0 : k.val = 0 then cur else (L[k.val - 1]).1)
          (L[k.val]).1‖ = θ) ∧
      (∀ k : Fin L.length, ∀ s ∈ Set.Ico
          (if _hk0 : k.val = 0 then cur else (L[k.val - 1]).1) (L[k.val]).1,
        ‖leakyIntegral f α (if _hk0 : k.val = 0 then cur else (L[k.val - 1]).1)
          s‖ < θ) ∧
      (∀ s ∈ Set.Icc (if hn0 : L.length = 0 then cur else
          (L[L.length - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)).1) T,
        ‖leakyIntegral f α (if hn0 : L.length = 0 then cur else
          (L[L.length - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)).1) s‖ < θ) ∧
      (∀ k : Fin L.length, (L[k.val]).2 =
        leakyIntegral f α (if _hk0 : k.val = 0 then cur else (L[k.val - 1]).1)
          (L[k.val]).1 / ((‖leakyIntegral f α
            (if _hk0 : k.val = 0 then cur else (L[k.val - 1]).1)
            (L[k.val]).1‖ : ℝ) : ℂ)) := by
    intro L
    induction L with
    | nil =>
      intro cur hcur hL
      refine ⟨fun k ↦ k.elim0, by simpa using hcur, fun k ↦ k.elim0, fun k ↦ k.elim0,
        by simpa [IsLIFListFrom] using hL, fun k ↦ k.elim0⟩
    | cons hd tl ih =>
      intro cur hcur hL
      obtain ⟨t₀, q₀⟩ := hd
      rcases hL with ⟨hcur_t₀, ht₀_T, hfire, hno_fire, hq_eq, htl⟩
      obtain ⟨ih1, ih2, ih3, ih4, ih5, ih6⟩ := ih t₀ ht₀_T htl
      have hprev_succ : ∀ j : Fin tl.length,
          (if _h : j.succ.val = 0 then cur else ((t₀, q₀) :: tl)[j.succ.val - 1].1) =
            (if _hj0 : j.val = 0 then t₀ else (tl[j.val - 1]).1) := by
        intro j
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, hj0]
          have hcons : (((t₀, q₀) :: tl)[j.val]'(by simp)) =
              tl[j.val - 1]'(Nat.sub_lt hjpos zero_lt_one |>.trans j.isLt) := by
            conv_lhs =>
              arg 2
              rw [← Nat.sub_add_cancel hjpos]
            rfl
          rw [hcons]
      have hlast_eq : (if hn0 : ((t₀, q₀) :: tl).length = 0 then cur
          else (((t₀, q₀) :: tl)[((t₀, q₀) :: tl).length - 1]'(by simp)).1) =
            if hn0' : tl.length = 0 then t₀ else
              (tl[tl.length - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero hn0') zero_lt_one)).1 := by
        by_cases htl0 : tl.length = 0
        · simp [htl0]
        · have htl_pos : 0 < tl.length := Nat.pos_of_ne_zero htl0
          simp only [List.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceDIte, Nat.add_sub_cancel, htl0]
          have hcons : (((t₀, q₀) :: tl)[tl.length]'(by simp)) =
              tl[tl.length - 1]'(Nat.sub_lt htl_pos zero_lt_one) := by
            conv_lhs =>
              arg 2
              rw [← Nat.sub_add_cancel htl_pos]
            rfl
          rw [hcons]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · simpa using hcur_t₀
        · rw [hprev_succ j]
          simpa using ih1 j
      · rw [hlast_eq]
        exact ih2
      · intro k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · simpa using hfire
        · rw [hprev_succ j]
          simpa using ih3 j
      · intro k s hs
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · exact hno_fire s (by simpa using hs)
        · rw [hprev_succ j] at hs ⊢
          simpa using ih4 j s (by simpa using hs)
      · intro s hs
        rw [hlast_eq] at hs ⊢
        exact ih5 s hs
      · intro k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨j, rfl⟩
        · simpa using hq_eq
        · rw [hprev_succ j]
          simpa using ih6 j
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := hgen L 0 hT hL
  refine ⟨hα, hθ, hT, fun k ↦ ?_, ?_, fun k ↦ ?_, fun k s hs ↦ ?_, fun s hs ↦ ?_, fun k ↦ ?_⟩
  · simpa only [prevTime] using h4 k
  · simpa only [lastTime] using h5
  · simpa only [prevTime] using h6 k
  · simpa only [prevTime] using h7 k s (by simpa only [prevTime] using hs)
  · simpa only [lastTime] using h8 s (by simpa only [lastTime] using hs)
  · simpa only [prevTime] using h9 k

/-! ### Sanity Witnesses -/

/-- The zero signal produces `0` LIF spikes for every `α > 0`, `θ > 0`, and `T ≥ 0`. -/
theorem isLIFOutput_zero {α θ T : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hT : 0 ≤ T) :
    IsLIFOutput (fun _ : ℝ ↦ (0 : ℂ)) α θ T 0 Fin.elim0 Fin.elim0 := by
  refine ⟨hα, hθ, hT, fun k ↦ k.elim0, by simp [lastTime, hT], fun k ↦ k.elim0,
    fun k ↦ k.elim0, ?_, fun k ↦ k.elim0⟩
  intro s _
  simpa [leakyIntegral_def] using hθ

end Papers.arxiv_2412_12994
