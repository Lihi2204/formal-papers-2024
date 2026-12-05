module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Golrokh Nouri, Paul Tupper, "Optimal Dosing
   Schedules for Substances Inducing Tolerance", arXiv:2403.10709,
   https://arxiv.org/abs/2403.10709. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_10709.Optimization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimal Caffeine Schedules Across Tolerance Regimes

This module completes the analytical optimization analysis in Nouri and Tupper (`arXiv:2403.10709`)
under standard Lean axioms, deriving closed-form single-pulse response bounds, cross-tolerance
asymmetry, unconstrained unboundedness for both caffeine parameterizations, and Conditions 2–4.

## Main declarations

- `pulseDose`, `pulseEffect`, `responseMatrix_eq_sum_lag`,
  `responseMatrix_caffeineParams_entry_bounds`: single-pulse lag decomposition of
  `responseMatrix` and quantitative exponential Taylor bounds for `caffeineNoToleranceParams` and
  `caffeineParams`.
- `exists_scheduleObjective_gt_caffeineNoToleranceParams`,
  `exists_scheduleObjective_gt_caffeineParams`: unconditional unboundedness of the unconstrained
  objective.
- `responseMatrix_caffeineParams_cross_asymmetry`, `strict_suboptimal_const_two_caffeineParams`:
  cross-day tolerance asymmetry and strict suboptimality of constant maximal dosing in
  Condition 2.

## Source correspondence

- `optimal_consumption.tex` (`arXiv:2403.10709v1`, Section 4):
  - Analytical characterizations of Conditions 2–4 across daily and weekly budget constraints.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_10709

/-! ### 1. Exponential Taylor bounds and single-pulse response decomposition -/

private lemma exp_neg_mem {x lo hi : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlo : lo * ((∑ m ∈ Finset.range 7, x ^ m / m.factorial) +
      x ^ 7 * 8 / (5040 * 7)) ≤ 1)
    (hhi : 1 ≤ hi * ∑ m ∈ Finset.range 7, x ^ m / m.factorial) (hlo_nn : 0 ≤ lo) :
    lo ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ hi := by
  have hsum := Real.sum_le_exp_of_nonneg hx0 7
  have hup := Real.exp_bound' hx0 hx1 (by decide : 0 < 7)
  norm_num [Nat.factorial] at hup
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hmul : Real.exp (-x) * Real.exp x = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hsge : 1 ≤ ∑ m ∈ Finset.range 7, x ^ m / m.factorial := by
    simpa using Finset.single_le_sum (f := fun m ↦ x ^ m / (m.factorial : ℝ))
      (fun _ _ ↦ by positivity) (Finset.mem_range.mpr (by decide : 0 < 7))
  have hhi_nn : 0 ≤ hi := by nlinarith
  exact ⟨le_of_mul_le_mul_right ((mul_le_mul_of_nonneg_left hup hlo_nn).trans (by linarith))
      hexp_pos,
    le_of_mul_le_mul_right (by linarith [mul_le_mul_of_nonneg_left hsum hhi_nn]) hexp_pos⟩

private lemma exp_neg_003 : 0.970445 ≤ Real.exp (-0.03) ∧ Real.exp (-0.03) ≤ 0.970448 :=
  exp_neg_mem (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
private lemma exp_neg_033 : 0.718922 ≤ Real.exp (-0.33) ∧ Real.exp (-0.33) ≤ 0.718925 :=
  exp_neg_mem (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
private lemma exp_neg_036 : 0.69767 ≤ Real.exp (-0.36) ∧ Real.exp (-0.36) ≤ 0.69768 :=
  exp_neg_mem (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
private lemma exp_neg_050 : 0.60653 ≤ Real.exp (-0.5) ∧ Real.exp (-0.5) ≤ 0.60654 :=
  exp_neg_mem (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
private lemma exp_neg_11_192 :
    0.94431 ≤ Real.exp (-(11 / 192 : ℝ)) ∧ Real.exp (-(11 / 192 : ℝ)) ≤ 0.94433 :=
  exp_neg_mem (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
private lemma exp_neg_165_le : Real.exp (-16.5) ≤ (1 : ℝ) / 10 ^ 7 := by
  rw [show (-16.5 : ℝ) = ((33 : ℕ) : ℝ) * (-0.5) by norm_num, Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_050.2 33).trans (by norm_num)

/-- Single 15-minute unit-cup noon pulse starting at time `a`. -/
noncomputable def pulseDose (a t : ℝ) : ℝ :=
  if t ∈ Set.Icc a (a + 15) then (1e5 : ℝ) / 15 else 0
theorem pulseDose_def (a t : ℝ) :
    pulseDose a t = if t ∈ Set.Icc a (a + 15) then (1e5 : ℝ) / 15 else 0 := rfl

/-- Effect at day-lag `d` (165 minutes plus `d` days after the end of a unit pulse). -/
noncomputable def pulseEffect (p : SubstanceParams) (d : ℕ) : ℝ :=
  effect p (evolve p 0 0 (pulseDose 720) (900 + (d : ℝ) * minutesPerDay))
theorem pulseEffect_def (p : SubstanceParams) (d : ℕ) :
    pulseEffect p d =
      effect p (evolve p 0 0 (pulseDose 720) (900 + (d : ℝ) * minutesPerDay)) := rfl

private lemma locallyIntegrable_pulseDose (a : ℝ) : LocallyIntegrable (pulseDose a) volume := by
  classical
  have h : pulseDose a = (Set.Icc a (a + 15)).indicator (fun _ ↦ (1e5 : ℝ) / 15) := by
    ext t; simp [pulseDose_def, Set.indicator_apply]
  rw [h]; exact (locallyIntegrable_const _).indicator measurableSet_Icc

private lemma relaxFlow_eq_of_eqOn_Ioo {k y₀ a b : ℝ} {g₁ g₂ : ℝ → ℝ} (hab : a ≤ b)
    (hg : EqOn g₁ g₂ (Ioo a b)) : relaxFlow k y₀ a g₁ b = relaxFlow k y₀ a g₂ b := by
  rcases eq_or_lt_of_le hab with rfl | _
  · simp [relaxFlow_init]
  · simp only [relaxFlow_apply]; congr 2; refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [ae_iff.mpr (by simp : volume {u : ℝ | ¬ u ≠ b} = 0)] with u hu hmem
    rw [uIoc_of_le hab] at hmem; rw [hg ⟨hmem.1, lt_of_le_of_ne hmem.2 hu⟩]

private lemma evolve_eq_of_eqOn_Ioo {p : SubstanceParams} {y₀ : SubstanceState}
    {a b : ℝ} {D₁ D₂ : ℝ → ℝ} (_hab : a ≤ b) (hD : EqOn D₁ D₂ (Ioo a b)) :
    ∀ s ∈ Icc a b, evolve p y₀ a D₁ s = evolve p y₀ a D₂ s := fun s hs ↦ by
  have hc : ∀ s ∈ Icc a b, (evolve p y₀ a D₁ s).conc = (evolve p y₀ a D₂ s).conc := fun s hs ↦ by
    simp only [evolve_conc]
    exact relaxFlow_eq_of_eqOn_Ioo hs.1 fun u hu ↦ by rw [hD ⟨hu.1, hu.2.trans_le hs.2⟩]
  have hm : ∀ s ∈ Icc a b, (evolve p y₀ a D₁ s).concMem = (evolve p y₀ a D₂ s).concMem :=
    fun s hs ↦ by
      simp only [evolve_concMem]
      exact relaxFlow_congr fun u hu ↦ by
        rw [uIcc_of_le hs.1] at hu; exact hc u ⟨hu.1, hu.2.trans hs.2⟩
  ext
  · exact hc s hs
  · exact hm s hs
  · simp only [evolve_idealEffect]
    exact relaxFlow_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu; exact congrArg (p.k₆ * ·) (hc u ⟨hu.1, hu.2.trans hs.2⟩)
  · simp only [evolve_baselineEffect]
    exact relaxFlow_congr fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu
      exact congrArg (fun m ↦ p.baseline₀ - p.k₄ * m) (hm u ⟨hu.1, hu.2.trans hs.2⟩)

private lemma evolve_pulseDose_after (p : SubstanceParams) (hp : p.baseline₀ = 0)
    (hk₃ : p.k₅ = p.k₃) (hk₅₁ : p.k₅ ≠ p.k₁) (hk₁₂ : p.k₁ ≠ p.k₂) {t : ℝ} (ht : 735 ≤ t) :
    let x₁ := evolve p 0 0 (pulseDose 720) 735
    let Δ := t - 735
    (evolve p 0 0 (pulseDose 720) t).idealEffect = x₁.idealEffect * Real.exp (-p.k₂ * Δ) +
        x₁.conc * (p.k₂ * p.k₆ / (p.k₂ - p.k₁)) * (Real.exp (-p.k₁ * Δ) - Real.exp (-p.k₂ * Δ)) ∧
      (evolve p 0 0 (pulseDose 720) t).baselineEffect = x₁.baselineEffect * Real.exp (-p.k₃ * Δ) -
        p.k₃ * p.k₄ * x₁.concMem * Δ * Real.exp (-p.k₃ * Δ) -
        p.k₃ * p.k₄ * x₁.conc * (p.k₅ / (p.k₁ - p.k₅)) *
          (Δ * Real.exp (-p.k₃ * Δ) -
            (Real.exp (-p.k₃ * Δ) - Real.exp (-p.k₁ * Δ)) / (p.k₁ - p.k₃)) := by
  classical
  let x₁ := evolve p 0 0 (pulseDose 720) 735
  have hsplit : evolve p 0 0 (pulseDose 720) t = evolve p x₁ 735 0 t := by
    rw [← evolve_trans p 0 0 735 t (locallyIntegrable_pulseDose 720)]
    exact evolve_eq_of_eqOn_Ioo (D₂ := 0) ht (fun s hs ↦ by
      simp only [pulseDose_def, Pi.zero_apply]; split_ifs with hm
      · linarith [hm.2, hs.1]
      · rfl) _ ⟨ht, le_rfl⟩
  let y₁ : ℝ → ℝ := fun s ↦ x₁.conc * Real.exp (-p.k₁ * (s - 735))
  let y₂ : ℝ → ℝ := fun s ↦ x₁.concMem * Real.exp (-p.k₅ * (s - 735)) +
    x₁.conc * (p.k₅ / (p.k₁ - p.k₅)) * (Real.exp (-p.k₅ * (s - 735)) - Real.exp (-p.k₁ * (s - 735)))
  let y₃ : ℝ → ℝ := fun s ↦ x₁.idealEffect * Real.exp (-p.k₂ * (s - 735)) +
    x₁.conc * (p.k₂ * p.k₆ / (p.k₂ - p.k₁)) *
      (Real.exp (-p.k₁ * (s - 735)) - Real.exp (-p.k₂ * (s - 735)))
  let y₄ : ℝ → ℝ := fun s ↦ x₁.baselineEffect * Real.exp (-p.k₃ * (s - 735)) -
    p.k₃ * p.k₄ * x₁.concMem * (s - 735) * Real.exp (-p.k₃ * (s - 735)) -
    p.k₃ * p.k₄ * x₁.conc * (p.k₅ / (p.k₁ - p.k₅)) *
      ((s - 735) * Real.exp (-p.k₃ * (s - 735)) -
        (Real.exp (-p.k₃ * (s - 735)) - Real.exp (-p.k₁ * (s - 735))) / (p.k₁ - p.k₃))
  have hd_exp : ∀ (k s : ℝ), HasDerivAt (fun u ↦ Real.exp (-k * (u - 735)))
      (-k * Real.exp (-k * (s - 735))) s := fun k s ↦ by
    simpa [mul_comm] using (((hasDerivAt_id s).sub_const 735).const_mul (-k)).exp
  have hc_eq : (fun s ↦ (evolve p x₁ 735 0 s).conc) = y₁ := by
    ext s; simp [evolve_conc, y₁, mul_comm]
  have hm_eq : (fun s ↦ (evolve p x₁ 735 0 s).concMem) = y₂ := by
    have h := eq_relaxFlow_of_hasDerivAt (g := y₁) (y := y₂) (k := p.k₅) (y₀ := x₁.concMem)
      (t₀ := 735) (by dsimp [y₁]; fun_prop) (by simp [y₂]) fun s ↦ by
        have hd := ((hd_exp p.k₅ s).const_mul x₁.concMem).add
          (((hd_exp p.k₅ s).sub (hd_exp p.k₁ s)).const_mul (x₁.conc * (p.k₅ / (p.k₁ - p.k₅))))
        convert hd using 1; dsimp [y₁, y₂]; field_simp [sub_ne_zero.mpr hk₅₁.symm]; ring
    ext s; rw [evolve_concMem, show (fun u ↦ (evolve p x₁ 735 0 u).conc) = y₁ from hc_eq, ← h]
  have hf_eq : (fun s ↦ (evolve p x₁ 735 0 s).idealEffect) = y₃ := by
    have h := eq_relaxFlow_of_hasDerivAt (g := fun s ↦ p.k₆ * y₁ s) (y := y₃) (k := p.k₂)
      (y₀ := x₁.idealEffect) (t₀ := 735) (by dsimp [y₁]; fun_prop) (by simp [y₃]) fun s ↦ by
        have hd := ((hd_exp p.k₂ s).const_mul x₁.idealEffect).add
          (((hd_exp p.k₁ s).sub (hd_exp p.k₂ s)).const_mul
            (x₁.conc * (p.k₂ * p.k₆ / (p.k₂ - p.k₁))))
        convert hd using 1; dsimp [y₁, y₃]; field_simp [sub_ne_zero.mpr hk₁₂.symm]; ring
    ext s
    rw [evolve_idealEffect, show (fun u ↦ p.k₆ * (evolve p x₁ 735 0 u).conc) =
      fun u ↦ p.k₆ * y₁ u from congrArg (fun f u ↦ p.k₆ * f u) hc_eq, ← h]
  have heb_eq : (fun s ↦ (evolve p x₁ 735 0 s).baselineEffect) = y₄ := by
    have h := eq_relaxFlow_of_hasDerivAt (g := fun s ↦ p.baseline₀ - p.k₄ * y₂ s) (y := y₄)
      (k := p.k₃) (y₀ := x₁.baselineEffect) (t₀ := 735) (by dsimp [y₂]; fun_prop)
      (by simp [y₄]) fun s ↦ by
        have hd_lin : HasDerivAt (fun u ↦ (u - 735) * Real.exp (-p.k₃ * (u - 735)))
            (1 * Real.exp (-p.k₃ * (s - 735)) + (s - 735) * (-p.k₃ * Real.exp (-p.k₃ * (s - 735))))
            s := ((hasDerivAt_id s).sub_const 735).mul (hd_exp p.k₃ s)
        have hd1 := ((hd_exp p.k₃ s).const_mul x₁.baselineEffect).sub
          (hd_lin.const_mul (p.k₃ * p.k₄ * x₁.concMem))
        have hd2 := (hd_lin.sub (((hd_exp p.k₃ s).sub (hd_exp p.k₁ s)).div_const
          (p.k₁ - p.k₃))).const_mul (p.k₃ * p.k₄ * x₁.conc * (p.k₅ / (p.k₁ - p.k₅)))
        convert hd1.sub hd2 using 1
        · ext u; dsimp [y₄]; ring
        · dsimp [y₂, y₄]; rw [hp, zero_sub, ← hk₃]; field_simp [sub_ne_zero.mpr hk₅₁.symm]; ring
    ext s
    rw [evolve_baselineEffect, show (fun u ↦ p.baseline₀ - p.k₄ * (evolve p x₁ 735 0 u).concMem) =
      fun u ↦ p.baseline₀ - p.k₄ * y₂ u from congrArg (fun f u ↦ p.baseline₀ - p.k₄ * f u) hm_eq,
      ← h]
  rw [hsplit]; exact ⟨congrFun hf_eq t, congrFun heb_eq t⟩

private lemma pulseDose_init_bounds (p : SubstanceParams) (hp : p.baseline₀ = 0)
    (hk₁ : 0 ≤ p.k₁) (hk₂ : 0 ≤ p.k₂) (hk₃ : 0 ≤ p.k₃) (hk₄ : 0 ≤ p.k₄)
    (hk₅ : 0 ≤ p.k₅) (hk₆ : 0 ≤ p.k₆) (hk₇ : 0 ≤ p.k₇) :
    let x₁ := evolve p 0 0 (pulseDose 720) 735
    let c₁ := p.k₇ * ((1e5 : ℝ) / 15) * (1 - Real.exp (-p.k₁ * 15))
    x₁.conc = c₁ ∧ 0 ≤ x₁.concMem ∧ x₁.concMem ≤ c₁ * (p.k₅ * 15) ∧
      0 ≤ x₁.idealEffect ∧ x₁.idealEffect ≤ p.k₆ * c₁ ∧
      -(p.k₄ * (c₁ * (p.k₅ * 15)) * (p.k₃ * 15)) ≤ x₁.baselineEffect ∧ x₁.baselineEffect ≤ 0 := by
  have h720 : evolve p 0 0 (pulseDose 720) 720 = 0 := by
    rw [evolve_eq_of_eqOn_Ioo (D₂ := 0) (by norm_num : (0 : ℝ) ≤ 720) (fun u hu ↦ by
      simp only [pulseDose_def, Pi.zero_apply]; split_ifs with hm
      · linarith [hm.1, hu.2]
      · rfl) _ ⟨by norm_num, le_rfl⟩]
    exact evolve_zero_of_baseline₀_zero hp 0 720
  have heq : ∀ s ∈ Icc (720 : ℝ) 735,
      evolve p 0 0 (pulseDose 720) s = evolve p 0 720 (fun _ ↦ (1e5 : ℝ) / 15) s := fun s hs ↦ by
    rw [← evolve_trans p 0 0 720 s (locallyIntegrable_pulseDose 720), h720]
    exact evolve_congr p 0 fun u hu ↦ by
      rw [uIcc_of_le hs.1] at hu; simp only [pulseDose_def]; split_ifs with hm
      · rfl
      · exfalso; exact hm ⟨hu.1, by linarith [hu.2, hs.2]⟩
  let c₁ := p.k₇ * ((1e5 : ℝ) / 15) * (1 - Real.exp (-p.k₁ * 15))
  have hc_eq : (evolve p 0 0 (pulseDose 720) 735).conc = c₁ := by
    rw [heq 735 ⟨by norm_num, le_rfl⟩, evolve_conc, relaxFlow_const, zero_conc, zero_sub]
    dsimp [c₁]; ring_nf
  have hc_le : ∀ s ∈ Icc (720 : ℝ) 735, 0 ≤ (evolve p 0 0 (pulseDose 720) s).conc ∧
      (evolve p 0 0 (pulseDose 720) s).conc ≤ c₁ := fun s hs ↦ by
    rw [heq s hs, evolve_conc, relaxFlow_const, zero_conc, zero_sub]
    have hexp : Real.exp (-p.k₁ * 15) ≤ Real.exp (-p.k₁ * (s - 720)) ∧
        Real.exp (-p.k₁ * (s - 720)) ≤ 1 :=
      ⟨Real.exp_le_exp.mpr (by nlinarith [hs.2]), Real.exp_le_one_iff.mpr (by nlinarith [hs.1])⟩
    have hnn : 0 ≤ p.k₇ * ((1e5 : ℝ) / 15) := by positivity
    dsimp [c₁]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hexp.2 hnn],
      by nlinarith [mul_le_mul_of_nonneg_left hexp.1 hnn]⟩
  have hc₁_nn : 0 ≤ c₁ :=
    (hc_le 720 ⟨le_rfl, by norm_num⟩).1.trans (hc_le 720 ⟨le_rfl, by norm_num⟩).2
  have hc_loc : LocallyIntegrable (fun s ↦ (evolve p 0 0 (pulseDose 720) s).conc) volume :=
    (continuous_evolve_conc p 0 0 (locallyIntegrable_pulseDose 720)).locallyIntegrable
  have hm_le_s : ∀ s ∈ Icc (720 : ℝ) 735, 0 ≤ (evolve p 0 0 (pulseDose 720) s).concMem ∧
      (evolve p 0 0 (pulseDose 720) s).concMem ≤ c₁ * (p.k₅ * 15) := fun s hs ↦ by
    have hm_s : (evolve p 0 0 (pulseDose 720) s).concMem =
        relaxFlow p.k₅ 0 720 (fun u ↦ (evolve p 0 0 (pulseDose 720) u).conc) s := by
      rw [← evolve_trans p 0 0 720 s (locallyIntegrable_pulseDose 720), h720, evolve_concMem]
      exact relaxFlow_congr fun u hu ↦ by
        rw [uIcc_of_le hs.1] at hu
        rw [← evolve_trans p 0 0 720 u (locallyIntegrable_pulseDose 720), h720]
    rw [hm_s]
    refine ⟨relaxFlow_nonneg hk₅ le_rfl hs.1 fun u hu ↦ (hc_le u ⟨hu.1, hu.2.trans hs.2⟩).1, ?_⟩
    have hmo := relaxFlow_mono_of_locallyIntegrable (y₁ := 0) (y₂ := 0) hk₅ le_rfl hs.1 hc_loc
      (locallyIntegrable_const c₁) fun u hu ↦ (hc_le u ⟨hu.1, hu.2.trans hs.2⟩).2
    rw [relaxFlow_const, show c₁ + (0 - c₁) * Real.exp (-p.k₅ * (s - 720)) =
      c₁ * (1 - Real.exp (-p.k₅ * (s - 720))) by ring] at hmo
    have h1e : 1 - Real.exp (-p.k₅ * (s - 720)) ≤ p.k₅ * 15 := by
      linarith [Real.add_one_le_exp (-p.k₅ * (s - 720)),
        show p.k₅ * (s - 720) ≤ p.k₅ * 15 by nlinarith [hs.2]]
    exact hmo.trans (mul_le_mul_of_nonneg_left h1e hc₁_nn)
  have hf_bd : 0 ≤ (evolve p 0 0 (pulseDose 720) 735).idealEffect ∧
      (evolve p 0 0 (pulseDose 720) 735).idealEffect ≤ p.k₆ * c₁ := by
    have hf_s : (evolve p 0 0 (pulseDose 720) 735).idealEffect =
        relaxFlow p.k₂ 0 720 (fun u ↦ p.k₆ * (evolve p 0 0 (pulseDose 720) u).conc) 735 := by
      rw [← evolve_trans p 0 0 720 735 (locallyIntegrable_pulseDose 720), h720, evolve_idealEffect]
      exact relaxFlow_congr fun u hu ↦ by
        rw [uIcc_of_le (by norm_num : (720 : ℝ) ≤ 735)] at hu
        rw [← evolve_trans p 0 0 720 u (locallyIntegrable_pulseDose 720), h720]
    rw [hf_s]
    refine ⟨relaxFlow_nonneg hk₂ le_rfl (by norm_num) fun u hu ↦
      mul_nonneg hk₆ (hc_le u hu).1, ?_⟩
    have hmo := relaxFlow_mono_of_locallyIntegrable (y₁ := 0) (y₂ := 0) hk₂ le_rfl
      (by norm_num : (720 : ℝ) ≤ 735) (hc_loc.smul p.k₆) (locallyIntegrable_const (p.k₆ * c₁))
      fun u hu ↦ mul_le_mul_of_nonneg_left (hc_le u hu).2 hk₆
    rw [relaxFlow_const, show p.k₆ * c₁ + (0 - p.k₆ * c₁) * Real.exp (-p.k₂ * (735 - 720)) =
      p.k₆ * c₁ * (1 - Real.exp (-p.k₂ * (735 - 720))) by ring] at hmo
    exact hmo.trans (mul_le_of_le_one_right (mul_nonneg hk₆ hc₁_nn)
      (by linarith [Real.exp_pos (-p.k₂ * (735 - 720))]))
  have heb_bd : -(p.k₄ * (c₁ * (p.k₅ * 15)) * (p.k₃ * 15)) ≤
      (evolve p 0 0 (pulseDose 720) 735).baselineEffect ∧
      (evolve p 0 0 (pulseDose 720) 735).baselineEffect ≤ 0 := by
    have heb_s : (evolve p 0 0 (pulseDose 720) 735).baselineEffect =
        relaxFlow p.k₃ 0 720 (fun s ↦ -(p.k₄ * (evolve p 0 0 (pulseDose 720) s).concMem)) 735 := by
      rw [← evolve_trans p 0 0 720 735 (locallyIntegrable_pulseDose 720), h720,
        evolve_baselineEffect]
      exact relaxFlow_congr fun u hu ↦ by
        rw [uIcc_of_le (by norm_num : (720 : ℝ) ≤ 735)] at hu
        rw [← evolve_trans p 0 0 720 u (locallyIntegrable_pulseDose 720), h720, hp, zero_sub]
    rw [heb_s]
    have hloc_eb : LocallyIntegrable
        (fun s ↦ -(p.k₄ * (evolve p 0 0 (pulseDose 720) s).concMem)) volume :=
      (continuous_const.mul
        (continuous_evolve_concMem p 0 0 (locallyIntegrable_pulseDose 720))).neg.locallyIntegrable
    have hlo := relaxFlow_mono_of_locallyIntegrable (y₁ := 0) (y₂ := 0) hk₃ le_rfl
      (by norm_num : (720 : ℝ) ≤ 735) (locallyIntegrable_const (-(p.k₄ * (c₁ * (p.k₅ * 15)))))
      hloc_eb fun s hs ↦ by linarith [mul_le_mul_of_nonneg_left (hm_le_s s hs).2 hk₄]
    have hhi := relaxFlow_mono_of_locallyIntegrable (y₁ := 0) (y₂ := 0) hk₃ le_rfl
      (by norm_num : (720 : ℝ) ≤ 735) hloc_eb (locallyIntegrable_const 0) fun s hs ↦ by
        linarith [mul_nonneg hk₄ (hm_le_s s hs).1]
    rw [relaxFlow_const] at hlo hhi
    rw [show -(p.k₄ * (c₁ * (p.k₅ * 15))) +
      (0 - -(p.k₄ * (c₁ * (p.k₅ * 15)))) * Real.exp (-p.k₃ * (735 - 720)) =
      -(p.k₄ * (c₁ * (p.k₅ * 15)) * (1 - Real.exp (-p.k₃ * (735 - 720)))) by ring] at hlo
    rw [show 0 + (0 - 0) * Real.exp (-p.k₃ * (735 - 720)) = (0 : ℝ) by ring] at hhi
    have h1e : 1 - Real.exp (-p.k₃ * (735 - 720)) ≤ p.k₃ * 15 := by
      linarith [Real.add_one_le_exp (-p.k₃ * (735 - 720))]
    have hmul : p.k₄ * (c₁ * (p.k₅ * 15)) * (1 - Real.exp (-p.k₃ * (735 - 720))) ≤
        p.k₄ * (c₁ * (p.k₅ * 15)) * (p.k₃ * 15) := mul_le_mul_of_nonneg_left h1e (by positivity)
    exact ⟨by linarith, hhi⟩
  have hm735 := hm_le_s 735 ⟨by norm_num, le_rfl⟩
  exact ⟨hc_eq, hm735.1, hm735.2, hf_bd.1, hf_bd.2, heb_bd.1, heb_bd.2⟩

/-- Exact lag-sum decomposition of `responseMatrix p i j` into shifted 15-minute noon pulses. -/
theorem responseMatrix_eq_sum_lag {p : SubstanceParams} (hp : p.baseline₀ = 0)
    (hc : p.cHalf = ⊤) (i j : Fin 7) :
    responseMatrix p i j = ∑ w ∈ Finset.range 3,
      if 7 * w + j.val ≤ 14 + i.val then pulseEffect p (14 + i.val - (7 * w + j.val)) else 0 := by
  classical
  have hbasis_eq : dayWindowBasis j = ∑ w ∈ Finset.range 3,
      fun t ↦ pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) t := by
    ext t; simp only [dayWindowBasis_def, pulseDose_def, Finset.sum_apply, minutesPerDay_eq]
    refine Finset.sum_congr rfl fun w _ ↦ if_congr ?_ rfl rfl
    simp [Set.mem_Icc, add_assoc]; norm_num
  have hev_sum : ∀ s : Finset ℕ,
      evolve p 0 0 (∑ w ∈ s, fun t ↦ pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) t)
        (week3Time i) =
      ∑ w ∈ s, evolve p 0 0 (pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720))
        (week3Time i) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [evolve_zero_of_baseline₀_zero hp]
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      have hloc₁ := locallyIntegrable_pulseDose (((7 * a + j.val : ℕ) : ℝ) * minutesPerDay + 720)
      have hloc₂ : LocallyIntegrable
          (∑ w ∈ s, fun t ↦ pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) t)
          volume := by
        rw [show (∑ w ∈ s, fun t ↦ pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) t) =
          fun t ↦ ∑ w ∈ s, pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720) t by
          ext; simp]
        exact locallyIntegrable_finsetSum s fun w _ ↦
          locallyIntegrable_pulseDose (((7 * w + j.val : ℕ) : ℝ) * minutesPerDay + 720)
      have hadd := evolve_add_of_baseline₀_zero hp 0 0 0 hloc₁ hloc₂ (week3Time i)
      simp only [zero_add] at hadd; rw [hadd, ih]
  have heff : ∀ s : Finset ℕ, ∀ f : ℕ → SubstanceState,
      (∑ w ∈ s, f w).baselineEffect + (∑ w ∈ s, f w).idealEffect =
        ∑ w ∈ s, ((f w).baselineEffect + (f w).idealEffect) := fun s f ↦ by
    induction s using Finset.induction with
    | empty => simp
    | @insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, add_baselineEffect, add_idealEffect, ← ih]
      ring
  simp only [responseMatrix_def, week3Alertness_def, effect_of_cHalf_top hc]
  rw [show weeklyScheduleDose (Pi.single j 1) = dayWindowBasis j from
    funext (weeklyScheduleDose_pi_single j), hbasis_eq, hev_sum, heff]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  let δ : ℝ := ((7 * w + j.val : ℕ) : ℝ) * minutesPerDay
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  by_cases hle : 7 * w + j.val ≤ 14 + i.val
  · simp only [hle, ite_true, pulseEffect_def]
    have hzero : evolve p 0 0 (pulseDose (δ + 720)) δ = 0 := by
      rw [evolve_eq_of_eqOn_Ioo (D₂ := 0) hδ (fun u hu ↦ by
        simp only [pulseDose_def, Pi.zero_apply]; split_ifs with hm
        · linarith [hm.1, hu.2]
        · rfl) _ ⟨hδ, le_rfl⟩]
      exact evolve_zero_of_baseline₀_zero hp 0 δ
    have htr := evolve_trans p 0 0 δ (week3Time i) (locallyIntegrable_pulseDose (δ + 720))
    rw [hzero] at htr
    have hcongr : evolve p 0 (0 + δ) (fun u ↦ pulseDose 720 (u - δ))
        ((900 + ((14 + i.val - (7 * w + j.val) : ℕ) : ℝ) * minutesPerDay) + δ) =
        evolve p 0 0 (pulseDose (δ + 720)) (week3Time i) := by
      rw [← htr, zero_add, show (900 + ((14 + i.val - (7 * w + j.val) : ℕ) : ℝ) * minutesPerDay) +
        δ = week3Time i by rw [week3Time_def]; dsimp [δ]; rw [Nat.cast_sub hle]; push_cast; ring]
      exact evolve_congr p 0 fun u _ ↦ by
        simp only [pulseDose_def, Set.mem_Icc]
        exact if_congr ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩,
          fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩ rfl rfl
    have hsh := evolve_shift p 0 0 δ (pulseDose 720)
      (900 + ((14 + i.val - (7 * w + j.val) : ℕ) : ℝ) * minutesPerDay)
    rw [hcongr] at hsh; rw [hsh, effect_of_cHalf_top hc]
  · simp only [hle, ite_false]
    have hlt : week3Time i < δ + 720 := by
      have hi1 : (14 + i.val) + 1 ≤ 7 * w + j.val := Nat.lt_of_not_ge hle
      have hi2 : ((14 + i.val : ℕ) : ℝ) + 1 ≤ ((7 * w + j.val : ℕ) : ℝ) := by exact_mod_cast hi1
      rw [week3Time_eq]; dsimp [δ]; nlinarith
    have hz : evolve p 0 0 (pulseDose (δ + 720)) (week3Time i) = 0 := by
      rw [evolve_eq_of_eqOn_Ioo (D₂ := 0) (by rw [week3Time_eq]; positivity) (fun u hu ↦ by
        simp only [pulseDose_def, Pi.zero_apply]; split_ifs with hm
        · linarith [hm.1, hu.2, hlt]
        · rfl) _ ⟨by rw [week3Time_eq]; positivity, le_rfl⟩]
      exact evolve_zero_of_baseline₀_zero hp 0 (week3Time i)
    rw [hz]; simp

/-! ### 2. Quantitative pulse bounds, matrix asymmetry, and unboundedness -/

private lemma exp_lag_bounds (d : ℕ) :
    let Δ := (165 : ℝ) + 1440 * d
    (0.718922 * 0.69767 ^ (8 * d) ≤ Real.exp (-0.002 * Δ) ∧
        Real.exp (-0.002 * Δ) ≤ 0.718925 * 0.69768 ^ (8 * d)) ∧
      (0 < Real.exp (-0.1 * Δ) ∧ Real.exp (-0.1 * Δ) ≤ (1 : ℝ) / 10 ^ 7) ∧
      (0.94431 * 0.60653 ^ d ≤ Real.exp (-(0.5 / 1440) * Δ) ∧
        Real.exp (-(0.5 / 1440) * Δ) ≤ 0.94433 * 0.60654 ^ d) ∧
      Real.exp (-0.1 * Δ) ≤ 2e-7 * Real.exp (-(0.5 / 1440) * Δ) := by
  intro Δ
  have he1 : Real.exp (-0.002 * Δ) = Real.exp (-0.33) * (Real.exp (-0.36)) ^ (8 * d) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [Δ]; push_cast; ring
  have he2 : Real.exp (-0.1 * Δ) = Real.exp (-16.5) * Real.exp (-144 * d) := by
    rw [← Real.exp_add]; congr 1; dsimp [Δ]; ring
  have he3 : Real.exp (-(0.5 / 1440) * Δ) = Real.exp (-(11 / 192 : ℝ)) * (Real.exp (-0.5)) ^ d := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; dsimp [Δ]; ring
  have h1 := mul_le_mul exp_neg_033.1 (pow_le_pow_left₀ (by norm_num) exp_neg_036.1 (8 * d))
    (by positivity) (by positivity)
  have h2 := mul_le_mul exp_neg_033.2 (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_036.2 (8 * d))
    (by positivity) (by positivity)
  have h3 := mul_le_mul exp_neg_11_192.1 (pow_le_pow_left₀ (by norm_num) exp_neg_050.1 d)
    (by positivity) (by positivity)
  have h4 := mul_le_mul exp_neg_11_192.2 (pow_le_pow_left₀ (Real.exp_pos _).le exp_neg_050.2 d)
    (by positivity) (by positivity)
  have h2le : Real.exp (-0.1 * Δ) ≤ (1 : ℝ) / 10 ^ 7 := by
    rw [he2]
    exact (mul_le_of_le_one_right (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (by nlinarith))).trans exp_neg_165_le
  have he2_e3 : Real.exp (-0.1 * Δ) ≤ 2e-7 * Real.exp (-(0.5 / 1440) * Δ) := by
    have hpow : Real.exp (-144 * (d : ℝ)) ≤ (Real.exp (-0.5)) ^ d := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hmul : Real.exp (-16.5) * Real.exp (-144 * (d : ℝ)) ≤
        ((1 : ℝ) / 10 ^ 7) * (Real.exp (-0.5)) ^ d :=
      mul_le_mul exp_neg_165_le hpow (Real.exp_pos _).le (by norm_num)
    have h192 : (1 : ℝ) / 10 ^ 7 * (Real.exp (-0.5)) ^ d ≤
        2e-7 * (Real.exp (-(11 / 192 : ℝ)) * (Real.exp (-0.5)) ^ d) := by
      nlinarith [exp_neg_11_192.1, show (0 : ℝ) ≤ (Real.exp (-0.5)) ^ d by positivity]
    rw [he2, he3]; exact hmul.trans h192
  exact ⟨⟨by linarith [he1], by linarith [he1]⟩, ⟨Real.exp_pos _, h2le⟩,
    ⟨by linarith [he3], by linarith [he3]⟩, he2_e3⟩

private lemma pulseEffect_caffeineNoToleranceParams_bounds (d : ℕ) :
    let e1 := Real.exp (-0.002 * (165 + 1440 * (d : ℝ)))
    let e2 := Real.exp (-0.1 * (165 + 1440 * (d : ℝ)))
    2.46266 * (20 / 49) * (e1 - e2) ≤ pulseEffect caffeineNoToleranceParams d ∧
      pulseEffect caffeineNoToleranceParams d ≤ 2.46292 * (20 / 49) * e1 + 0.4 * 2.46292 * e2 := by
  have hi := pulseDose_init_bounds caffeineNoToleranceParams rfl
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  simp only [caffeineNoToleranceParams_k₁, caffeineNoToleranceParams_k₃,
    caffeineNoToleranceParams_k₄, caffeineNoToleranceParams_k₅, caffeineNoToleranceParams_k₆,
    caffeineNoToleranceParams_k₇] at hi
  have ha := evolve_pulseDose_after caffeineNoToleranceParams rfl (by simp) (by simp; norm_num)
    (by simp; norm_num) (t := 900 + (d : ℝ) * minutesPerDay) (by
      rw [minutesPerDay_eq]; linarith [show (0 : ℝ) ≤ (d : ℝ) * 1440 by positivity])
  have hc1 : 2.46266 ≤ (evolve caffeineNoToleranceParams 0 0 (pulseDose 720) 735).conc ∧
      (evolve caffeineNoToleranceParams 0 0 (pulseDose 720) 735).conc ≤ 2.46292 := by
    rw [hi.1]; constructor <;> nlinarith [exp_neg_003.1, exp_neg_003.2]
  have he12 : 0 ≤ Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) -
      Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith : -0.1 * (165 + 1440 * (d : ℝ)) ≤
      -0.002 * (165 + 1440 * (d : ℝ)))]
  have hpe : pulseEffect caffeineNoToleranceParams d =
      (evolve caffeineNoToleranceParams 0 0 (pulseDose 720)
        (900 + (d : ℝ) * minutesPerDay)).idealEffect := by
    rw [pulseEffect_def, effect_of_cHalf_top caffeineNoToleranceParams_cHalf,
      evolve_baselineEffect_eq_baseline₀ _ 0 0 _ _ (Or.inl caffeineNoToleranceParams_k₄)
        (by simp [caffeineNoToleranceParams_baseline₀]),
      caffeineNoToleranceParams_baseline₀, zero_add]
  rw [hpe, ha.1]
  simp only [caffeineNoToleranceParams_k₁, caffeineNoToleranceParams_k₂,
    caffeineNoToleranceParams_k₆, minutesPerDay_eq]
  rw [show 900 + (d : ℝ) * 1440 - 735 = 165 + 1440 * (d : ℝ) by ring,
    show (0.1 : ℝ) * 0.4 / (0.1 - 0.002) = 20 / 49 by norm_num]
  have hf_nn : 0 ≤ (evolve caffeineNoToleranceParams 0 0 (pulseDose 720) 735).idealEffect :=
    hi.2.2.2.1
  have hf_le : (evolve caffeineNoToleranceParams 0 0 (pulseDose 720) 735).idealEffect ≤
      0.4 * 2.46292 := by
    have := hi.2.2.2.2.1; rw [← hi.1] at this; linarith [hc1.2]
  have he2_nn : 0 ≤ Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) := (Real.exp_pos _).le
  refine ⟨?_, ?_⟩
  · nlinarith [mul_nonneg hf_nn he2_nn]
  · nlinarith [mul_le_mul_of_nonneg_right hf_le he2_nn]

private lemma pulseEffect_caffeineParams_bounds (d : ℕ) :
    let Δ := (165 : ℝ) + 1440 * d
    let e1 := Real.exp (-0.002 * Δ)
    let e2 := Real.exp (-0.1 * Δ)
    let e3 := Real.exp (-(0.5 / 1440) * Δ)
    let eb_base := -(375 / 28322 : ℝ) *
      (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
      (((119 / 72000 : ℝ) * Δ - 1) * e3 + e1)
    2.46266 * (20 / 49) * (e1 - e2) + eb_base -
        (0.3 * (2.46292 / 192) / 192) * e3 - (1 / 9600 : ℝ) * (2.46292 / 192) * Δ * e3 ≤
        pulseEffect caffeineParams d ∧
      pulseEffect caffeineParams d ≤ 2.46292 * (20 / 49) * e1 + 0.4 * 2.46292 * e2 + eb_base := by
  have hi := pulseDose_init_bounds caffeineParams rfl
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
  simp only [caffeineParams_k₁, caffeineParams_k₃, caffeineParams_k₄, caffeineParams_k₅,
    caffeineParams_k₆, caffeineParams_k₇] at hi
  have ha := evolve_pulseDose_after caffeineParams rfl (by simp) (by simp; norm_num)
    (by simp; norm_num) (t := 900 + (d : ℝ) * minutesPerDay) (by
      rw [minutesPerDay_eq]; linarith [show (0 : ℝ) ≤ (d : ℝ) * 1440 by positivity])
  have hc1 : 2.46266 ≤ (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ∧
      (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ≤ 2.46292 := by
    rw [hi.1]; constructor <;> nlinarith [exp_neg_003.1, exp_neg_003.2]
  have hm1_hi : (evolve caffeineParams 0 0 (pulseDose 720) 735).concMem ≤ 2.46292 / 192 := by
    have := hi.2.2.1; rw [← hi.1] at this; nlinarith [hc1.2]
  have heb1_lo : -(0.3 * (2.46292 / 192) / 192) ≤
      (evolve caffeineParams 0 0 (pulseDose 720) 735).baselineEffect := by
    have := hi.2.2.2.2.2.1; rw [← hi.1] at this; nlinarith [hc1.2]
  have hf_hi : (evolve caffeineParams 0 0 (pulseDose 720) 735).idealEffect ≤ 0.4 * 2.46292 := by
    have := hi.2.2.2.2.1; rw [← hi.1] at this; nlinarith [hc1.2]
  have hpe : pulseEffect caffeineParams d =
      (evolve caffeineParams 0 0 (pulseDose 720) (900 + (d : ℝ) * minutesPerDay)).baselineEffect +
      (evolve caffeineParams 0 0 (pulseDose 720) (900 + (d : ℝ) * minutesPerDay)).idealEffect := by
    rw [pulseEffect_def, effect_of_cHalf_top caffeineParams_cHalf]
  rw [hpe, ha.1, ha.2]
  simp only [caffeineParams_k₁, caffeineParams_k₂, caffeineParams_k₃, caffeineParams_k₄,
    caffeineParams_k₅, caffeineParams_k₆, minutesPerDay_eq]
  rw [show 900 + (d : ℝ) * 1440 - 735 = 165 + 1440 * (d : ℝ) by ring]
  have he12 : 0 ≤ Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) -
      Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) := by
    linarith [Real.exp_le_exp.mpr (by nlinarith : -0.1 * (165 + 1440 * (d : ℝ)) ≤
      -0.002 * (165 + 1440 * (d : ℝ)))]
  have he2_nn : 0 ≤ Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) := (Real.exp_pos _).le
  have he3_nn : 0 ≤ Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) := (Real.exp_pos _).le
  have hΔ_nn : 0 ≤ (165 : ℝ) + 1440 * d := by positivity
  have h_eb_eq : 0.5 / 1440 * 0.3 * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
      (0.5 / 1440 / (0.002 - 0.5 / 1440)) * ((165 + 1440 * (d : ℝ)) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) -
        (Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) -
          Real.exp (-0.002 * (165 + 1440 * (d : ℝ)))) / (0.002 - 0.5 / 1440)) =
      (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        (((119 / 72000 : ℝ) * (165 + 1440 * (d : ℝ)) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) +
          Real.exp (-0.002 * (165 + 1440 * (d : ℝ)))) := by ring
  have hcof : (0.1 : ℝ) * 0.4 / (0.1 - 0.002) = 20 / 49 := by norm_num
  rw [hcof]
  have hΔe3_nn : 0 ≤ (165 + 1440 * (d : ℝ)) * Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) :=
    mul_nonneg hΔ_nn he3_nn
  refine ⟨?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hc1.1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20 / 49) he12)
    have h2 : 0 ≤ (evolve caffeineParams 0 0 (pulseDose 720) 735).idealEffect *
        Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) := mul_nonneg hi.2.2.2.1 he2_nn
    have h3 : -(0.3 * (2.46292 / 192) / 192) * Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) ≤
        (evolve caffeineParams 0 0 (pulseDose 720) 735).baselineEffect *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) :=
      mul_le_mul_of_nonneg_right heb1_lo he3_nn
    have h4 : (0.5 / 1440 : ℝ) * 0.3 *
        (evolve caffeineParams 0 0 (pulseDose 720) 735).concMem *
        ((165 + 1440 * (d : ℝ)) * Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ)))) ≤
        (1 / 9600 : ℝ) * (2.46292 / 192) * (165 + 1440 * (d : ℝ)) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) := by
      nlinarith [hi.2.1]
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hc1.2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20 / 49) he12)
    have h2 := mul_le_mul_of_nonneg_right hf_hi he2_nn
    have h3 : (evolve caffeineParams 0 0 (pulseDose 720) 735).baselineEffect *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hi.2.2.2.2.2.2 he3_nn
    have h4 : 0 ≤ (0.5 / 1440 : ℝ) * 0.3 *
        (evolve caffeineParams 0 0 (pulseDose 720) 735).concMem * (165 + 1440 * (d : ℝ)) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) := by
      nlinarith [hi.2.1]
    linarith

private lemma pulseEffect_nt_gen (d : ℕ) :
    0 ≤ pulseEffect caffeineNoToleranceParams d ∧
      0.72258 * 0.69767 ^ (8 * d) - 1e-6 ≤ pulseEffect caffeineNoToleranceParams d ∧
      pulseEffect caffeineNoToleranceParams d ≤ 0.723 * 0.69768 ^ (8 * d) + 1e-6 := by
  have hb := pulseEffect_caffeineNoToleranceParams_bounds d
  have he := exp_lag_bounds d
  have h1p : 0 ≤ (0.69767 : ℝ) ^ (8 * d) := by positivity
  have h2p : 0 ≤ (0.69768 : ℝ) ^ (8 * d) := by positivity
  have he2_hi : Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) ≤ 1e-7 := he.2.1.2.trans (by norm_num)
  have hlo1 : 2.46266 * (20 / 49) * (0.718922 * (0.69767 : ℝ) ^ (8 * d) - 1e-7) ≤
      2.46266 * (20 / 49) * (Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) -
        Real.exp (-0.1 * (165 + 1440 * (d : ℝ)))) :=
    mul_le_mul_of_nonneg_left (by linarith [he.1.1]) (by norm_num)
  have hlo2 : 0.72258 * (0.69767 : ℝ) ^ (8 * d) - 1e-6 ≤
      2.46266 * (20 / 49) * (0.718922 * (0.69767 : ℝ) ^ (8 * d) - 1e-7) := by
    have hmul : 0.72258 * (0.69767 : ℝ) ^ (8 * d) ≤
        (2.46266 * (20 / 49) * 0.718922) * (0.69767 : ℝ) ^ (8 * d) :=
      mul_le_mul_of_nonneg_right (by norm_num) h1p
    linarith [show 2.46266 * (20 / 49) * (0.718922 * (0.69767 : ℝ) ^ (8 * d) - 1e-7) =
      (2.46266 * (20 / 49) * 0.718922) * (0.69767 : ℝ) ^ (8 * d) -
        2.46266 * (20 / 49) * 1e-7 by ring]
  have hhi1 : 2.46292 * (20 / 49) * Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) ≤
      2.46292 * (20 / 49) * (0.718925 * (0.69768 : ℝ) ^ (8 * d)) :=
    mul_le_mul_of_nonneg_left he.1.2 (by norm_num)
  have hhi2 : 2.46292 * (20 / 49) * (0.718925 * (0.69768 : ℝ) ^ (8 * d)) ≤
      0.723 * (0.69768 : ℝ) ^ (8 * d) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) h2p
  have hhi3 : 0.4 * 2.46292 * Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) ≤ 0.4 * 2.46292 * 1e-7 :=
    mul_le_mul_of_nonneg_left he2_hi (by norm_num)
  have h0_nn : 0 ≤ pulseEffect caffeineNoToleranceParams d := by
    have hexp_le : Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) ≤
        Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) :=
      Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ 165 + 1440 * (d : ℝ) by positivity])
    have hmul_nn : 0 ≤ 2.46266 * (20 / 49) *
        (Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) -
          Real.exp (-0.1 * (165 + 1440 * (d : ℝ)))) :=
      mul_nonneg (by norm_num) (sub_nonneg.mpr hexp_le)
    linarith [hb.1]
  exact ⟨h0_nn, by linarith [hb.1], by linarith [hb.2]⟩

private lemma pulseEffect_nt_d0 :
    0.72257 ≤ pulseEffect caffeineNoToleranceParams 0 ∧
      pulseEffect caffeineNoToleranceParams 0 ≤ 0.72301 := by
  have h := pulseEffect_nt_gen 0
  simp only [mul_zero, pow_zero, mul_one] at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

private lemma pulseEffect_nt_d1 :
    0.04050 ≤ pulseEffect caffeineNoToleranceParams 1 ∧
      pulseEffect caffeineNoToleranceParams 1 ≤ 0.04070 := by
  have h := pulseEffect_nt_gen 1
  norm_num at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

private lemma pulseEffect_nt_d2 :
    0.00227 ≤ pulseEffect caffeineNoToleranceParams 2 ∧
      pulseEffect caffeineNoToleranceParams 2 ≤ 0.00230 := by
  have h := pulseEffect_nt_gen 2
  norm_num at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

private lemma pulseEffect_nt_d3 :
    0.000126 ≤ pulseEffect caffeineNoToleranceParams 3 ∧
      pulseEffect caffeineNoToleranceParams 3 ≤ 0.000131 := by
  have h := pulseEffect_nt_gen 3
  norm_num at h
  exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩

private lemma pulseEffect_nt_ge_four {d : ℕ} (hd : 4 ≤ d) :
    pulseEffect caffeineNoToleranceParams d ≤ 0.0000085 := by
  have hpow : (0.69768 : ℝ) ^ (8 * d) ≤ 0.69768 ^ 32 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [(pulseEffect_nt_gen d).2.2, hpow]

private lemma pulseEffect_nt_ge_seven {d : ℕ} (hd : 7 ≤ d) :
    pulseEffect caffeineNoToleranceParams d ≤ 0.0000015 := by
  have hpow : (0.69768 : ℝ) ^ (8 * d) ≤ 0.69768 ^ 56 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  linarith [(pulseEffect_nt_gen d).2.2, hpow]

/-- Quantitative entry bounds for `responseMatrix caffeineNoToleranceParams`. -/
theorem responseMatrix_nt_bounds :
    (0.72257 ≤ responseMatrix caffeineNoToleranceParams 0 0 ∧
        responseMatrix caffeineNoToleranceParams 0 0 ≤ 0.72303) ∧
      responseMatrix caffeineNoToleranceParams 6 0 ≤ 0.00002 ∧
      responseMatrix caffeineNoToleranceParams 6 3 ≤ 0.00014 ∧
      responseMatrix caffeineNoToleranceParams 0 3 ≤ 0.00002 ∧
      responseMatrix caffeineNoToleranceParams 3 0 ≤ 0.00014 ∧
      0.04050 ≤ responseMatrix caffeineNoToleranceParams 1 0 ∧
      0.00227 ≤ responseMatrix caffeineNoToleranceParams 2 0 ∧
      0.04050 ≤ responseMatrix caffeineNoToleranceParams 4 3 ∧
      0.00227 ≤ responseMatrix caffeineNoToleranceParams 5 3 ∧
      ∀ i j : Fin 7, i ≠ j → responseMatrix caffeineNoToleranceParams i j ≤ 0.0408 := by
  have hnn : ∀ d, 0 ≤ pulseEffect caffeineNoToleranceParams d := fun d ↦ (pulseEffect_nt_gen d).1
  have hlag := responseMatrix_eq_sum_lag caffeineNoToleranceParams_baseline₀
    caffeineNoToleranceParams_cHalf
  have hsum3 : ∀ f : ℕ → ℝ, ∑ w ∈ Finset.range 3, f w = f 0 + f 1 + f 2 := fun f ↦ by
    simp [Finset.sum_range_succ, add_assoc]
  have h00 : 0.72257 ≤ responseMatrix caffeineNoToleranceParams 0 0 ∧
      responseMatrix caffeineNoToleranceParams 0 0 ≤ 0.72303 := by
    rw [hlag 0 0, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    constructor <;> linarith [pulseEffect_nt_d0.1, pulseEffect_nt_d0.2, hnn 14, hnn 7,
      pulseEffect_nt_ge_seven (d := 14) (by decide), pulseEffect_nt_ge_seven (d := 7) (by decide)]
  have h60 : responseMatrix caffeineNoToleranceParams 6 0 ≤ 0.00002 := by
    rw [hlag 6 0, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_ge_seven (d := 20) (by decide),
      pulseEffect_nt_ge_seven (d := 13) (by decide), pulseEffect_nt_ge_four (d := 6) (by decide)]
  have h63 : responseMatrix caffeineNoToleranceParams 6 3 ≤ 0.00014 := by
    rw [hlag 6 3, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_ge_seven (d := 17) (by decide),
      pulseEffect_nt_ge_seven (d := 10) (by decide), pulseEffect_nt_d3.2]
  have h03 : responseMatrix caffeineNoToleranceParams 0 3 ≤ 0.00002 := by
    rw [hlag 0 3, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_ge_seven (d := 11) (by decide),
      pulseEffect_nt_ge_four (d := 4) (by decide)]
  have h30 : responseMatrix caffeineNoToleranceParams 3 0 ≤ 0.00014 := by
    rw [hlag 3 0, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_ge_seven (d := 17) (by decide),
      pulseEffect_nt_ge_seven (d := 10) (by decide), pulseEffect_nt_d3.2]
  have h10 : 0.04050 ≤ responseMatrix caffeineNoToleranceParams 1 0 := by
    rw [hlag 1 0, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_d1.1, hnn 15, hnn 8]
  have h20 : 0.00227 ≤ responseMatrix caffeineNoToleranceParams 2 0 := by
    rw [hlag 2 0, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_d2.1, hnn 16, hnn 9]
  have h43 : 0.04050 ≤ responseMatrix caffeineNoToleranceParams 4 3 := by
    rw [hlag 4 3, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_d1.1, hnn 15, hnn 8]
  have h53 : 0.00227 ≤ responseMatrix caffeineNoToleranceParams 5 3 := by
    rw [hlag 5 3, hsum3]; norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_nt_d2.1, hnn 16, hnn 9]
  have hoff : ∀ i j : Fin 7, i ≠ j → responseMatrix caffeineNoToleranceParams i j ≤ 0.0408 := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rw [hlag i j, hsum3]
    have h0 : (if 7 * 0 + j.val ≤ 14 + i.val then
        pulseEffect caffeineNoToleranceParams (14 + i.val - (7 * 0 + j.val)) else 0) ≤
        0.000009 := by
      split_ifs with h
      · have hge := pulseEffect_nt_ge_four (d := 14 + i.val - (7 * 0 + j.val)) (by omega)
        linarith
      · norm_num
    have h1 : (if 7 * 1 + j.val ≤ 14 + i.val then
        pulseEffect caffeineNoToleranceParams (14 + i.val - (7 * 1 + j.val)) else 0) ≤
        0.04070 := by
      split_ifs with h
      · have hd1 : 1 ≤ 14 + i.val - (7 * 1 + j.val) := by omega
        rcases eq_or_lt_of_le hd1 with hd_eq | hd_gt
        · rw [← hd_eq]; exact pulseEffect_nt_d1.2
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_gt) with hd2 | hd2_gt
          · rw [← hd2]; linarith [pulseEffect_nt_d2.2]
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2_gt) with hd3 | hd4
            · rw [← hd3]; linarith [pulseEffect_nt_d3.2]
            · linarith [pulseEffect_nt_ge_four (Nat.succ_le_of_lt hd4)]
      · norm_num
    have h2 : (if 7 * 2 + j.val ≤ 14 + i.val then
        pulseEffect caffeineNoToleranceParams (14 + i.val - (7 * 2 + j.val)) else 0) ≤
        if j.val < i.val then 0.04070 else 0 := by
      split_ifs with h hji <;> norm_num
      · have hd1 : 1 ≤ 14 + i.val - (7 * 2 + j.val) := by omega
        rcases eq_or_lt_of_le hd1 with hd_eq | hd_gt
        · rw [← hd_eq]; linarith [pulseEffect_nt_d1.2]
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_gt) with hd2 | hd2_gt
          · rw [← hd2]; linarith [pulseEffect_nt_d2.2]
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd2_gt) with hd3 | hd4
            · rw [← hd3]; linarith [pulseEffect_nt_d3.2]
            · linarith [pulseEffect_nt_ge_four (Nat.succ_le_of_lt hd4)]
      · exfalso; omega
    by_cases hji : j.val < i.val
    · have h1_small : (if 7 * 1 + j.val ≤ 14 + i.val then
          pulseEffect caffeineNoToleranceParams (14 + i.val - (7 * 1 + j.val)) else 0) ≤
          0.000009 := by
        split_ifs with h
        · linarith [pulseEffect_nt_ge_four (d := 14 + i.val - (7 * 1 + j.val)) (by omega)]
        · norm_num
      simp only [hji, ite_true] at h2; linarith
    · simp only [hji, ite_false] at h2; linarith
  exact ⟨h00, h60, h63, h03, h30, h10, h20, h43, h53, hoff⟩

private lemma pulseEffect_tol_d0 :
    0.72136 ≤ pulseEffect caffeineParams 0 ∧ pulseEffect caffeineParams 0 ≤ 0.72167 := by
  have hb := pulseEffect_caffeineParams_bounds 0
  have he := exp_lag_bounds 0
  have hi := pulseDose_init_bounds caffeineParams rfl (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num)
  simp only [caffeineParams_k₁, caffeineParams_k₇] at hi
  have hc1 : 2.46266 ≤ (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ∧
      (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ≤ 2.46292 := by
    rw [hi.1]; constructor <;> nlinarith [exp_neg_003.1, exp_neg_003.2]
  norm_num at he hb
  have heb_in_lo : (119 / 72000 * 165 - 1) * Real.exp (-(0.5 / 1440) * 165) +
      Real.exp (-0.002 * 165) ≥
      (119 / 72000 * 165 - 1) * 0.94433 + 0.718922 := by nlinarith [he.2.2.2, he.1.1]
  have heb_in_hi : (119 / 72000 * 165 - 1) * Real.exp (-(0.5 / 1440) * 165) +
      Real.exp (-0.002 * 165) ≤
      (119 / 72000 * 165 - 1) * 0.94431 + 0.718925 := by nlinarith [he.2.2.1, he.1.2]
  constructor
  · have hmul : (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        ((119 / 72000 * 165 - 1) * Real.exp (-(0.5 / 1440) * 165) +
          Real.exp (-0.002 * 165)) ≤
        (375 / 28322 : ℝ) * 2.46292 * ((119 / 72000 * 165 - 1) * 0.94431 + 0.718925) := by
      nlinarith [hc1.2, heb_in_hi]
    nlinarith [hb.1, he.1.1, he.2.1.2, he.2.2.2]
  · have hmul : (375 / 28322 : ℝ) * 2.46266 * ((119 / 72000 * 165 - 1) * 0.94433 + 0.718922) ≤
        (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        ((119 / 72000 * 165 - 1) * Real.exp (-(0.5 / 1440) * 165) +
          Real.exp (-0.002 * 165)) := by
      nlinarith [hc1.1, heb_in_lo]
    nlinarith [hb.2, he.1.2, he.2.1.2]

private lemma pulseEffect_tol_ge_one_interval {d : ℕ} (hd : 1 ≤ d) {e1l e1h e3l e3h lo hi : ℝ}
    (he1l_nn : 0 ≤ e1l) (he3l_nn : 0 ≤ e3l)
    (he1l : e1l ≤ 0.718922 * 0.69767 ^ (8 * d))
    (he1h : 0.718925 * 0.69768 ^ (8 * d) ≤ e1h)
    (he3l : e3l ≤ 0.94431 * 0.60653 ^ d) (he3h : 0.94433 * 0.60654 ^ d ≤ e3h)
    (hlo : lo ≤ 2.46266 * (20 / 49) * (e1l - 1e-7) -
      (375 / 28322 : ℝ) * 2.46292 * (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3h + e1h) -
      (0.3 * (2.46292 / 192) / 192) * e3h -
      (1 / 9600 : ℝ) * (2.46292 / 192) * (165 + 1440 * d) * e3h)
    (hhi : 2.46292 * (20 / 49) * e1h + 0.4 * 2.46292 * 1e-7 -
      (375 / 28322 : ℝ) * 2.46266 * (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3l + e1l) ≤
      hi) :
    lo ≤ pulseEffect caffeineParams d ∧ pulseEffect caffeineParams d ≤ hi := by
  have hb := pulseEffect_caffeineParams_bounds d
  have he := exp_lag_bounds d
  have hi_init := pulseDose_init_bounds caffeineParams rfl (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num)
  simp only [caffeineParams_k₁, caffeineParams_k₇] at hi_init
  have hc1 : 2.46266 ≤ (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ∧
      (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ≤ 2.46292 := by
    rw [hi_init.1]; constructor <;> nlinarith [exp_neg_003.1, exp_neg_003.2]
  have hd_real : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hA : 0 ≤ (119 / 72000 : ℝ) * (165 + 1440 * d) - 1 := by nlinarith
  have he1_b : e1l ≤ Real.exp (-0.002 * (165 + 1440 * d)) ∧
      Real.exp (-0.002 * (165 + 1440 * d)) ≤ e1h := ⟨he1l.trans he.1.1, he.1.2.trans he1h⟩
  have he3_b : e3l ≤ Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ∧
      Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤ e3h :=
    ⟨he3l.trans he.2.2.1.1, he.2.2.1.2.trans he3h⟩
  have he3_nn : 0 ≤ Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) := (Real.exp_pos _).le
  have he1_nn : 0 ≤ Real.exp (-0.002 * (165 + 1440 * d)) := (Real.exp_pos _).le
  have hin_lo : ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3l + e1l ≤
      ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d)) :=
    add_le_add (mul_le_mul_of_nonneg_left he3_b.1 hA) he1_b.1
  have hin_hi : ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
      Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d)) ≤
      ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3h + e1h :=
    add_le_add (mul_le_mul_of_nonneg_left he3_b.2 hA) he1_b.2
  have hin_nn : 0 ≤ ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
      Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d)) :=
    add_nonneg (mul_nonneg hA he3_nn) he1_nn
  have hebl_nn : 0 ≤ ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3l + e1l :=
    add_nonneg (mul_nonneg hA he3l_nn) he1l_nn
  have hebh_nn : 0 ≤ ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3h + e1h := hin_nn.trans hin_hi
  have hterm_lo : (375 / 28322 : ℝ) * 2.46266 *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3l + e1l) ≤
      (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d))) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc1.1 (by norm_num)) hin_lo hebl_nn
      (mul_nonneg (by norm_num) (by linarith [hc1.1]))
  have hterm_hi : (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d))) ≤
      (375 / 28322 : ℝ) * 2.46292 *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) * e3h + e1h) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hc1.2 (by norm_num)) hin_hi hin_nn
      (mul_nonneg (by norm_num) (by linarith [hc1.1]))
  have he3_le_h : Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤ e3h := he3_b.2
  have he3h_nn : 0 ≤ e3h := he3_nn.trans he3_le_h
  have herr3 : (0.3 * (2.46292 / 192) / 192) * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤
      (0.3 * (2.46292 / 192) / 192) * e3h :=
    mul_le_mul_of_nonneg_left he3_le_h (by norm_num)
  have herr4 : (1 / 9600 : ℝ) * (2.46292 / 192) * (165 + 1440 * d) *
      Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤
      (1 / 9600 : ℝ) * (2.46292 / 192) * (165 + 1440 * d) * e3h :=
    mul_le_mul_of_nonneg_left he3_le_h (by positivity)
  have he12_lo : e1l - 1e-7 ≤
      Real.exp (-0.002 * (165 + 1440 * d)) - Real.exp (-0.1 * (165 + 1440 * d)) := by
    linarith [he1_b.1, he.2.1.2]
  have he2_hi : Real.exp (-0.1 * (165 + 1440 * d)) ≤ 1e-7 := he.2.1.2.trans (by norm_num)
  have hm_lo : 2.46266 * (20 / 49) * (e1l - 1e-7) ≤ 2.46266 * (20 / 49) *
      (Real.exp (-0.002 * (165 + 1440 * d)) - Real.exp (-0.1 * (165 + 1440 * d))) :=
    mul_le_mul_of_nonneg_left he12_lo (by norm_num)
  have hm_hi1 : 2.46292 * (20 / 49) * Real.exp (-0.002 * (165 + 1440 * d)) ≤
      2.46292 * (20 / 49) * e1h := mul_le_mul_of_nonneg_left he1_b.2 (by norm_num)
  have hm_hi2 : 0.4 * 2.46292 * Real.exp (-0.1 * (165 + 1440 * d)) ≤ 0.4 * 2.46292 * 1e-7 :=
    mul_le_mul_of_nonneg_left he2_hi (by norm_num)
  constructor
  · linarith [hb.1]
  · linarith [hb.2]

private lemma pulseEffect_tol_d1 :
    0.0070 ≤ pulseEffect caffeineParams 1 ∧ pulseEffect caffeineParams 1 ≤ 0.0085 :=
  pulseEffect_tol_ge_one_interval (d := 1) (e1l := 0.04035) (e1h := 0.04036) (e3l := 0.57275)
    (e3h := 0.57278) (lo := 0.0070) (hi := 0.0085) le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pulseEffect_tol_d2 :
    -0.0450 ≤ pulseEffect caffeineParams 2 ∧ pulseEffect caffeineParams 2 ≤ -0.0434 :=
  pulseEffect_tol_ge_one_interval (d := 2) (e1l := 0.002265) (e1h := 0.002266) (e3l := 0.34739)
    (e3h := 0.34742) (lo := -0.0450) (hi := -0.0434) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pow_069768_mul8_le {k : ℕ} {bound : ℝ} (hbound : (0.06 : ℝ) ^ k ≤ bound) :
    0.718925 * (0.69768 : ℝ) ^ (8 * k) ≤ bound := by
  have h8 : (0.69768 : ℝ) ^ 8 ≤ 0.06 := by norm_num
  have hpow : (0.69768 : ℝ) ^ (8 * k) ≤ (0.06 : ℝ) ^ k := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) h8 k
  exact (mul_le_of_le_one_left (by positivity) (by norm_num : (0.718925 : ℝ) ≤ 1)).trans
    (hpow.trans hbound)

private lemma pulseEffect_tol_d3 :
    -0.0454 ≤ pulseEffect caffeineParams 3 ∧ pulseEffect caffeineParams 3 ≤ -0.0439 :=
  pulseEffect_tol_ge_one_interval (d := 3) (e1l := 0) (e1h := 1.3e-4) (e3l := 0.21070)
    (e3h := 0.21072) (lo := -0.0454) (hi := -0.0439) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pulseEffect_tol_d4 :
    -0.0379 ≤ pulseEffect caffeineParams 4 ∧ pulseEffect caffeineParams 4 ≤ -0.0366 :=
  pulseEffect_tol_ge_one_interval (d := 4) (e1l := 0) (e1h := 1e-5) (e3l := 0.12779)
    (e3h := 0.12781) (lo := -0.0379) (hi := -0.0366) (by decide) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pulseEffect_tol_d5 :
    -0.0292 ≤ pulseEffect caffeineParams 5 ∧ pulseEffect caffeineParams 5 ≤ -0.0282 :=
  pulseEffect_tol_ge_one_interval (d := 5) (e1l := 0) (e1h := 1e-6) (e3l := 0.0775)
    (e3h := 0.0776) (lo := -0.0292) (hi := -0.0282) (by decide) (by norm_num) (by norm_num)
    (by positivity) (pow_069768_mul8_le (k := 5) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pulseEffect_tol_d6 :
    -0.0215 ≤ pulseEffect caffeineParams 6 ∧ pulseEffect caffeineParams 6 ≤ -0.0207 :=
  pulseEffect_tol_ge_one_interval (d := 6) (e1l := 0) (e1h := 1e-7) (e3l := 0.0470)
    (e3h := 0.0471) (lo := -0.0215) (hi := -0.0207) (by decide) (by norm_num) (by norm_num)
    (by positivity) (pow_069768_mul8_le (k := 6) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pulseEffect_tol_d7 :
    -0.0155 ≤ pulseEffect caffeineParams 7 ∧ pulseEffect caffeineParams 7 ≤ -0.0145 :=
  pulseEffect_tol_ge_one_interval (d := 7) (e1l := 0) (e1h := 1e-8) (e3l := 0.0285)
    (e3h := 0.0286) (lo := -0.0155) (hi := -0.0145) (by decide) (by norm_num) (by norm_num)
    (by positivity) (pow_069768_mul8_le (k := 7) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma pow_060654_le_geom {k : ℕ} (hk : 7 ≤ k) :
    (0.60654 : ℝ) ^ k ≤ 0.60654 ^ 7 * (0.61 : ℝ) ^ (k - 7) := by
  have hsub : k = 7 + (k - 7) := (Nat.add_sub_of_le hk).symm
  conv_lhs => rw [hsub, pow_add]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num) (by norm_num : (0.60654 : ℝ) ≤ 0.61) (k - 7)) (by norm_num)

private lemma nat_mul_061_pow_le (m : ℕ) : (m : ℝ) * (0.61 : ℝ) ^ m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · norm_num
    · rcases m with _ | m
      · norm_num
      · have hm2 : (2 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        have hratio : ((m + 3 : ℕ) : ℝ) * 0.61 ≤ ((m + 2 : ℕ) : ℝ) := by
          push_cast; linarith
        calc ((m + 3 : ℕ) : ℝ) * (0.61 : ℝ) ^ (m + 3)
            = (((m + 3 : ℕ) : ℝ) * 0.61) * (0.61 : ℝ) ^ (m + 2) := by rw [pow_succ]; ring
          _ ≤ ((m + 2 : ℕ) : ℝ) * (0.61 : ℝ) ^ (m + 2) :=
              mul_le_mul_of_nonneg_right hratio (by positivity)
          _ ≤ 1 := ih

private lemma pulseEffect_tol_ge_seven {d : ℕ} (hd : 7 ≤ d) :
    -0.019 ≤ pulseEffect caffeineParams d ∧ pulseEffect caffeineParams d ≤ 0 := by
  have he := exp_lag_bounds d
  have hb := pulseEffect_caffeineParams_bounds d
  have hi_init := pulseDose_init_bounds caffeineParams rfl (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num)
    (by simp; norm_num)
  simp only [caffeineParams_k₁, caffeineParams_k₇] at hi_init
  have hc1 : 2.46266 ≤ (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ∧
      (evolve caffeineParams 0 0 (pulseDose 720) 735).conc ≤ 2.46292 := by
    rw [hi_init.1]; constructor <;> nlinarith [exp_neg_003.1, exp_neg_003.2]
  have hd_real : (7 : ℝ) ≤ d := by exact_mod_cast hd
  have hA15 : 15 ≤ (119 / 72000 : ℝ) * (165 + 1440 * d) - 1 := by nlinarith
  have hd_eq : (d : ℝ) = ((d - 7 : ℕ) : ℝ) + 7 := by
    have := Nat.sub_add_cancel hd; exact_mod_cast this.symm
  have hde3 : (165 + 1440 * (d : ℝ)) * (0.94433 * (0.60654 : ℝ) ^ d) ≤ 340 := by
    have h0 := mul_le_mul_of_nonneg_left (pow_060654_le_geom hd) (by norm_num : (0 : ℝ) ≤ 0.94433)
    have h0' := mul_le_mul_of_nonneg_right
      (by norm_num : (0.94433 : ℝ) * 0.60654 ^ 7 ≤ 0.0286)
      (by positivity : (0 : ℝ) ≤ (0.61 : ℝ) ^ (d - 7))
    have h1 : (0.94433 : ℝ) * (0.60654 : ℝ) ^ d ≤ 0.0286 * (0.61 : ℝ) ^ (d - 7) := by linarith
    have h2 : (165 + 1440 * (d : ℝ)) * (0.94433 * (0.60654 : ℝ) ^ d) ≤
        (10245 + 1440 * ((d - 7 : ℕ) : ℝ)) * (0.0286 * (0.61 : ℝ) ^ (d - 7)) := by
      refine mul_le_mul ?_ h1 (by positivity) (by positivity)
      rw [hd_eq]; linarith
    have h3 : ((d - 7 : ℕ) : ℝ) * (0.61 : ℝ) ^ (d - 7) ≤ 1 := nat_mul_061_pow_le (d - 7)
    have h4 : (0.61 : ℝ) ^ (d - 7) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have he3_hi : Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) ≤ 0.030 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_060654_le_geom hd) (by norm_num : (0 : ℝ) ≤ 0.94433)
    have h2 : (0.94433 * 0.60654 ^ 7) * (0.61 : ℝ) ^ (d - 7) ≤ 0.94433 * 0.60654 ^ 7 :=
      mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num : (0.61 : ℝ) ≤ 1))
    linarith [he.2.2.1.2]
  have he1_hi : Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) ≤ 1e-8 := by
    have hp : (0.69768 : ℝ) ^ (8 * d) ≤ 0.69768 ^ 56 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    nlinarith [he.1.2]
  have he1_nn : 0 ≤ Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) := (Real.exp_pos _).le
  have he2_nn : 0 ≤ Real.exp (-0.1 * (165 + 1440 * (d : ℝ))) := (Real.exp_pos _).le
  have he3_nn : 0 ≤ Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) := (Real.exp_pos _).le
  have he1_le_e3 : Real.exp (-0.002 * (165 + 1440 * (d : ℝ))) ≤
      Real.exp (-(0.5 / 1440) * (165 + 1440 * (d : ℝ))) := by
    have hpow8 : (0.69768 : ℝ) ^ (8 * d) ≤ (0.60653 : ℝ) ^ d := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by norm_num : (0.69768 : ℝ) ^ 8 ≤ 0.60653) d
    have hcmp : 0.718925 * (0.69768 : ℝ) ^ (8 * d) ≤ 0.94431 * (0.60653 : ℝ) ^ d :=
      mul_le_mul (by norm_num) hpow8 (by positivity) (by norm_num)
    exact he.1.2.trans (hcmp.trans he.2.2.1.1)
  dsimp only at hb
  constructor
  · have hA_nn : 0 ≤ (119 / 72000 : ℝ) * (165 + 1440 * d) - 1 := by linarith
    have hin_nn : 0 ≤ ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d)) :=
      add_nonneg (mul_nonneg hA_nn he3_nn) he1_nn
    have hm1 : ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤
        (119 / 72000 : ℝ) * ((165 + 1440 * d) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d))) := by
      have hpos1 : 0 ≤ (119 / 72000 : ℝ) * (165 + 1440 * d) := by positivity
      linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 1) he3_nn,
        show ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
            Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) =
          (119 / 72000 : ℝ) * ((165 + 1440 * d) *
            Real.exp (-(0.5 / 1440) * (165 + 1440 * d))) -
            Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) by ring]
    have hm2 : (165 + 1440 * (d : ℝ)) * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤ 340 :=
      (mul_le_mul_of_nonneg_left he.2.2.1.2 (by positivity)).trans hde3
    have hin_hi : ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d)) ≤
        (119 / 72000 : ℝ) * 340 + 1e-8 := by
      linarith [mul_le_mul_of_nonneg_left hm2 (by norm_num : (0 : ℝ) ≤ 119 / 72000)]
    have hterm : (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d))) ≤
        (375 / 28322 : ℝ) * 2.46292 * ((119 / 72000 : ℝ) * 340 + 1e-8) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1.2 (by norm_num)) hin_hi hin_nn
        (mul_nonneg (by norm_num) (by linarith [hc1.1]))
    have herr3 : (0.3 * (2.46292 / 192) / 192) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤ (0.3 * (2.46292 / 192) / 192) * 0.030 :=
      mul_le_mul_of_nonneg_left he3_hi (by norm_num)
    have herr4 : (1 / 9600 : ℝ) * (2.46292 / 192) * (165 + 1440 * d) *
        Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤
        (1 / 9600 : ℝ) * (2.46292 / 192) * 340 := by
      have hassoc : (1 / 9600 : ℝ) * (2.46292 / 192) * (165 + 1440 * d) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) =
          ((1 / 9600 : ℝ) * (2.46292 / 192)) *
            ((165 + 1440 * d) * Real.exp (-(0.5 / 1440) * (165 + 1440 * d))) := by ring
      rw [hassoc]
      exact mul_le_mul_of_nonneg_left hm2 (by norm_num)
    have he12 : -(1e-7 : ℝ) ≤
        Real.exp (-0.002 * (165 + 1440 * d)) - Real.exp (-0.1 * (165 + 1440 * d)) := by
      linarith [he.2.1.2]
    have hm12 : 2.46266 * (20 / 49) * (-(1e-7 : ℝ)) ≤ 2.46266 * (20 / 49) *
        (Real.exp (-0.002 * (165 + 1440 * d)) - Real.exp (-0.1 * (165 + 1440 * d))) :=
      mul_le_mul_of_nonneg_left he12 (by norm_num)
    have hneg_assoc : -(375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d))) =
        -((375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
          (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
            Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) +
            Real.exp (-0.002 * (165 + 1440 * d)))) := by
      ring
    linarith [hb.1]
  · have hin_ge : 15 * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) ≤
        ((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d)) := by
      linarith [mul_le_mul_of_nonneg_right hA15 he3_nn]
    have hterm : (375 / 28322 : ℝ) * 2.46266 *
        (15 * Real.exp (-(0.5 / 1440) * (165 + 1440 * d))) ≤
        (375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
          (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
            Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) +
            Real.exp (-0.002 * (165 + 1440 * d))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc1.1 (by norm_num)) hin_ge (by positivity)
        (mul_nonneg (by norm_num) (by linarith [hc1.1]))
    have he1_le_1e7_e3 : Real.exp (-0.002 * (165 + 1440 * d)) ≤
        1e-7 * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) := by
      have hexp06 : Real.exp (-0.06 : ℝ) ≤ 1 / 1.06 := by
        have h1 : (1.06 : ℝ) ≤ Real.exp 0.06 := by linarith [Real.add_one_le_exp (0.06 : ℝ)]
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (by positivity) (by norm_num)).mpr h1
      have hexp1692 : Real.exp (-16.92 : ℝ) ≤ 1e-7 := by
        have h282 : Real.exp (-16.92 : ℝ) = ((Real.exp (-0.06 : ℝ)) ^ 47) ^ 6 := by
          rw [← pow_mul, ← Real.exp_nat_mul]; norm_num
        have h47 : (Real.exp (-0.06 : ℝ)) ^ 47 ≤ 65 / 1000 :=
          (pow_le_pow_left₀ (Real.exp_nonneg _) hexp06 47).trans (by norm_num)
        rw [h282]
        exact (pow_le_pow_left₀ (by positivity) h47 6).trans (by norm_num)
      have hdiff : -(0.002 : ℝ) * (165 + 1440 * d) ≤
          -16.92 + -(0.5 / 1440) * (165 + 1440 * d) := by linarith
      calc Real.exp (-0.002 * (165 + 1440 * d))
          ≤ Real.exp (-16.92 + -(0.5 / 1440) * (165 + 1440 * d)) := Real.exp_le_exp.mpr hdiff
        _ = Real.exp (-16.92) * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) := Real.exp_add _ _
        _ ≤ 1e-7 * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) :=
          mul_le_mul_of_nonneg_right hexp1692 he3_nn
    have hm_e1 : 2.46292 * (20 / 49) * Real.exp (-0.002 * (165 + 1440 * d)) ≤
        (2.46292 * (20 / 49) * 1e-7) * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) := by
      conv_rhs => rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he1_le_1e7_e3 (by norm_num)
    have hm_e2 : 0.4 * 2.46292 * Real.exp (-0.1 * (165 + 1440 * d)) ≤
        (0.4 * 2.46292 * 2e-7) * Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) := by
      conv_rhs => rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left he.2.2.2 (by norm_num : (0 : ℝ) ≤ 0.4 * 2.46292)
    have hneg_assoc : -(375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
        (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
          Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) + Real.exp (-0.002 * (165 + 1440 * d))) =
        -((375 / 28322 : ℝ) * (evolve caffeineParams 0 0 (pulseDose 720) 735).conc *
          (((119 / 72000 : ℝ) * (165 + 1440 * d) - 1) *
            Real.exp (-(0.5 / 1440) * (165 + 1440 * d)) +
            Real.exp (-0.002 * (165 + 1440 * d)))) := by
      ring
    linarith [hb.2]

private lemma pulseEffect_tol_d8 :
    -0.019 ≤ pulseEffect caffeineParams 8 ∧ pulseEffect caffeineParams 8 ≤ -0.0100 :=
  ⟨(pulseEffect_tol_ge_seven (d := 8) (by decide)).1,
    (pulseEffect_tol_ge_one_interval (d := 8) (e1l := 0) (e1h := 1e-9) (e3l := 0.0172)
      (e3h := 0.0174) (lo := -0.019) (hi := -0.0100) (by decide) (by norm_num) (by norm_num)
      (by positivity) (pow_069768_mul8_le (k := 8) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2⟩

private lemma pulseEffect_tol_d10_hi : pulseEffect caffeineParams 10 ≤ -0.0046 :=
  (pulseEffect_tol_ge_one_interval (d := 10) (e1l := 0) (e1h := 1e-9) (e3l := 0.0063)
    (e3h := 0.0064) (lo := -0.019) (hi := -0.0046) (by decide) (by norm_num) (by norm_num)
    (by positivity) (pow_069768_mul8_le (k := 10) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

private lemma pulseEffect_tol_d11_lo : -0.0036 ≤ pulseEffect caffeineParams 11 :=
  (pulseEffect_tol_ge_one_interval (d := 11) (e1l := 0) (e1h := 1e-9) (e3l := 0.0038)
    (e3h := 0.0040) (lo := -0.0036) (hi := 0) (by decide) (by norm_num) (by norm_num)
    (by positivity) (pow_069768_mul8_le (k := 11) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma pulseEffect_tol_d14_lo : -0.0011 ≤ pulseEffect caffeineParams 14 :=
  (pulseEffect_tol_ge_one_interval (d := 14) (e1l := 0) (e1h := 1e-9) (e3l := 0.0008)
    (e3h := 0.0009) (lo := -0.0011) (hi := 0) (by decide) (by norm_num) (by norm_num)
    (by positivity) (pow_069768_mul8_le (k := 14) (by norm_num))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1

private lemma responseMatrix_caffeineParams_bounds :
    (∀ i : Fin 7, 0.7047 ≤ responseMatrix caffeineParams i i ∧
        responseMatrix caffeineParams i i ≤ 0.7072) ∧
      (∀ i j : Fin 7, i ≠ j → -0.084 ≤ responseMatrix caffeineParams i j ∧
        responseMatrix caffeineParams i j ≤ -0.0015) ∧
      (responseMatrix caffeineParams 3 0 ≤ -0.0485 ∧
        -0.0415 ≤ responseMatrix caffeineParams 0 3) ∧
      (responseMatrix caffeineParams 1 3 ≤ -0.0282 ∧
        responseMatrix caffeineParams 2 0 ≤ -0.0434 ∧
        responseMatrix caffeineParams 2 3 ≤ -0.0207 ∧
        responseMatrix caffeineParams 4 0 ≤ -0.0366 ∧
        responseMatrix caffeineParams 5 0 ≤ -0.0282 ∧
        responseMatrix caffeineParams 5 3 ≤ -0.0434 ∧
        responseMatrix caffeineParams 6 0 ≤ -0.0207 ∧
        responseMatrix caffeineParams 6 3 ≤ -0.0439) := by
  have hlag := responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf
  have hsum3 : ∀ f : ℕ → ℝ, ∑ w ∈ Finset.range 3, f w = f 0 + f 1 + f 2 := fun f ↦ by
    simp [Finset.sum_range_succ, add_assoc]
  have h00 : 0.7047 ≤ responseMatrix caffeineParams 0 0 ∧
      responseMatrix caffeineParams 0 0 ≤ 0.7072 := by
    rw [hlag 0 0, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    constructor <;> linarith [pulseEffect_tol_d0.1, pulseEffect_tol_d0.2,
      pulseEffect_tol_d7.1, pulseEffect_tol_d7.2,
      pulseEffect_tol_d14_lo, (pulseEffect_tol_ge_seven (d := 14) (by decide)).2]
  have hdiag : ∀ i : Fin 7, 0.7047 ≤ responseMatrix caffeineParams i i ∧
      responseMatrix caffeineParams i i ≤ 0.7072 := fun i ↦ by
    rw [responseMatrix_diag_eq caffeineParams_baseline₀ i]; exact h00
  have h30 : responseMatrix caffeineParams 3 0 ≤ -0.0485 := by
    rw [hlag 3 0, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d3.2, pulseEffect_tol_d10_hi,
      (pulseEffect_tol_ge_seven (d := 17) (by decide)).2]
  have h03 : -0.0415 ≤ responseMatrix caffeineParams 0 3 := by
    rw [hlag 0 3, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d4.1, pulseEffect_tol_d11_lo]
  have h13 : responseMatrix caffeineParams 1 3 ≤ -0.0282 := by
    rw [hlag 1 3, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d5.2, (pulseEffect_tol_ge_seven (d := 12) (by decide)).2]
  have h20 : responseMatrix caffeineParams 2 0 ≤ -0.0434 := by
    rw [hlag 2 0, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d2.2, (pulseEffect_tol_ge_seven (d := 9) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 16) (by decide)).2]
  have h23 : responseMatrix caffeineParams 2 3 ≤ -0.0207 := by
    rw [hlag 2 3, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d6.2, (pulseEffect_tol_ge_seven (d := 13) (by decide)).2]
  have h40 : responseMatrix caffeineParams 4 0 ≤ -0.0366 := by
    rw [hlag 4 0, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d4.2, (pulseEffect_tol_ge_seven (d := 11) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 18) (by decide)).2]
  have h50 : responseMatrix caffeineParams 5 0 ≤ -0.0282 := by
    rw [hlag 5 0, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d5.2, (pulseEffect_tol_ge_seven (d := 12) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 19) (by decide)).2]
  have h53 : responseMatrix caffeineParams 5 3 ≤ -0.0434 := by
    rw [hlag 5 3, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d2.2, (pulseEffect_tol_ge_seven (d := 9) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 16) (by decide)).2]
  have h60 : responseMatrix caffeineParams 6 0 ≤ -0.0207 := by
    rw [hlag 6 0, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d6.2, (pulseEffect_tol_ge_seven (d := 13) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 20) (by decide)).2]
  have h63 : responseMatrix caffeineParams 6 3 ≤ -0.0439 := by
    rw [hlag 6 3, hsum3]
    norm_num [Fin.val_zero, Fin.val_one]
    linarith [pulseEffect_tol_d3.2, (pulseEffect_tol_ge_seven (d := 10) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 17) (by decide)).2]
  have hoff : ∀ i j : Fin 7, i ≠ j → -0.084 ≤ responseMatrix caffeineParams i j ∧
      responseMatrix caffeineParams i j ≤ -0.0015 := by
    intro i j hij
    have hpe_1_6 : ∀ {d : ℕ}, 1 ≤ d → d ≤ 6 →
        -0.0454 ≤ pulseEffect caffeineParams d ∧ pulseEffect caffeineParams d ≤ 0.0085 := by
      intro d hd1 hd6
      interval_cases d
      · exact ⟨by linarith [pulseEffect_tol_d1.1], pulseEffect_tol_d1.2⟩
      · exact ⟨by linarith [pulseEffect_tol_d2.1], by linarith [pulseEffect_tol_d2.2]⟩
      · exact ⟨pulseEffect_tol_d3.1, by linarith [pulseEffect_tol_d3.2]⟩
      · exact ⟨by linarith [pulseEffect_tol_d4.1], by linarith [pulseEffect_tol_d4.2]⟩
      · exact ⟨by linarith [pulseEffect_tol_d5.1], by linarith [pulseEffect_tol_d5.2]⟩
      · exact ⟨by linarith [pulseEffect_tol_d6.1], by linarith [pulseEffect_tol_d6.2]⟩
    have hpe_2_6 : ∀ {d : ℕ}, 2 ≤ d → d ≤ 6 → pulseEffect caffeineParams d ≤ -0.0207 := by
      intro d hd2 hd6
      interval_cases d
      · linarith [pulseEffect_tol_d2.2]
      · linarith [pulseEffect_tol_d3.2]
      · linarith [pulseEffect_tol_d4.2]
      · linarith [pulseEffect_tol_d5.2]
      · exact pulseEffect_tol_d6.2
    have hpe_8_13 : ∀ {d : ℕ}, 8 ≤ d → d ≤ 13 → -0.019 ≤ pulseEffect caffeineParams d :=
      fun hd8 _ ↦ (pulseEffect_tol_ge_seven (by omega)).1
    have hpe_15_20 : ∀ {d : ℕ}, 15 ≤ d → d ≤ 20 → -0.019 ≤ pulseEffect caffeineParams d :=
      fun hd15 _ ↦ (pulseEffect_tol_ge_seven (by omega)).1
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rw [hlag i j, hsum3]
    by_cases hji : j.val < i.val
    · have hc0 : 7 * 0 + j.val ≤ 14 + i.val := by omega
      have hc1 : 7 * 1 + j.val ≤ 14 + i.val := by omega
      have hc2 : 7 * 2 + j.val ≤ 14 + i.val := by omega
      simp only [hc0, hc1, hc2, ite_true]
      set d0 := 14 + i.val - (7 * 0 + j.val)
      set d1 := 14 + i.val - (7 * 1 + j.val)
      set d2 := 14 + i.val - (7 * 2 + j.val)
      have hd0 : 15 ≤ d0 ∧ d0 ≤ 20 := by omega
      have hd1 : 8 ≤ d1 ∧ d1 ≤ 13 := by omega
      have hd2 : 1 ≤ d2 ∧ d2 ≤ 6 := by omega
      have hhi : pulseEffect caffeineParams d0 + pulseEffect caffeineParams d1 +
          pulseEffect caffeineParams d2 ≤ -0.0015 := by
        have h0_le : pulseEffect caffeineParams d0 ≤ 0 :=
          (pulseEffect_tol_ge_seven (by omega)).2
        by_cases hd2_eq : d2 = 1
        · have hd1_eq : d1 = 8 := by omega
          rw [hd2_eq, hd1_eq]; linarith [pulseEffect_tol_d1.2, pulseEffect_tol_d8.2]
        · have h1_le : pulseEffect caffeineParams d1 ≤ 0 :=
            (pulseEffect_tol_ge_seven (by omega)).2
          linarith [hpe_2_6 (by omega) hd2.2]
      refine ⟨?_, hhi⟩
      by_cases hd2_eq : d2 = 1
      · have hd1_eq : d1 = 8 := by omega
        rw [hd2_eq, hd1_eq]
        linarith [pulseEffect_tol_d1.1, pulseEffect_tol_d8.1, hpe_15_20 hd0.1 hd0.2]
      · linarith [(hpe_1_6 hd2.1 hd2.2).1, hpe_8_13 hd1.1 hd1.2, hpe_15_20 hd0.1 hd0.2]
    · have hc0 : 7 * 0 + j.val ≤ 14 + i.val := by omega
      have hc1 : 7 * 1 + j.val ≤ 14 + i.val := by omega
      have hc2 : ¬ (7 * 2 + j.val ≤ 14 + i.val) := by omega
      simp only [hc0, hc1, hc2, ite_true, ite_false, add_zero]
      set d0 := 14 + i.val - (7 * 0 + j.val)
      set d1 := 14 + i.val - (7 * 1 + j.val)
      have hd0 : 8 ≤ d0 ∧ d0 ≤ 13 := by omega
      have hd1 : 1 ≤ d1 ∧ d1 ≤ 6 := by omega
      have hhi : pulseEffect caffeineParams d0 + pulseEffect caffeineParams d1 ≤ -0.0015 := by
        by_cases hd1_eq : d1 = 1
        · have hd0_eq : d0 = 8 := by omega
          rw [hd1_eq, hd0_eq]; linarith [pulseEffect_tol_d1.2, pulseEffect_tol_d8.2]
        · have h0_le : pulseEffect caffeineParams d0 ≤ 0 :=
            (pulseEffect_tol_ge_seven (by omega)).2
          linarith [hpe_2_6 (by omega) hd1.2]
      refine ⟨?_, hhi⟩
      by_cases hd1_eq : d1 = 1
      · have hd0_eq : d0 = 8 := by omega
        rw [hd1_eq, hd0_eq]; linarith [pulseEffect_tol_d1.1, pulseEffect_tol_d8.1]
      · linarith [(hpe_1_6 hd1.1 hd1.2).1, hpe_8_13 hd0.1 hd0.2]
  exact ⟨hdiag, hoff, ⟨h30, h03⟩, h13, h20, h23, h40, h50, h53, h60, h63⟩

/-! ### 3. Unboundedness without constraints and Condition 2 -/

/-- Unboundedness of `scheduleObjective` over nonnegative schedules without dose caps for
`caffeineNoToleranceParams`. -/
theorem exists_scheduleObjective_gt_caffeineNoToleranceParams (M : ℝ) :
    ∃ d : Fin 7 → ℝ, (∀ i, 0 ≤ d i) ∧
      M < scheduleObjective caffeineNoToleranceParams caffeineWeights d := by
  refine exists_scheduleObjective_gt caffeineNoToleranceParams_baseline₀
    caffeineNoToleranceParams_cHalf ?_ M
  refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, ?_⟩
  have hR := responseMatrix_nt_bounds
  have hpos : ∀ i, 0 < week3Alertness caffeineNoToleranceParams (fun _ ↦ 1) i := fun i ↦ by
    rw [week3Alertness_eq_sum caffeineNoToleranceParams_baseline₀ caffeineNoToleranceParams_cHalf]
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ responseMatrix caffeineNoToleranceParams i j * 1 :=
      fun j _ ↦ mul_nonneg (responseMatrix_nonneg_of_hasNoTolerance
        caffeineNoToleranceParams_baseline₀ hasNoTolerance_caffeineNoToleranceParams
        (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) (by simp; norm_num) i j)
        zero_le_one
    have hdiag : 0 < responseMatrix caffeineNoToleranceParams i i * 1 := by
      rw [mul_one, responseMatrix_diag_eq caffeineNoToleranceParams_baseline₀ i]; linarith [hR.1.1]
    exact Finset.sum_pos' hnn ⟨i, Finset.mem_univ i, hdiag⟩
  simp only [scheduleObjective_def, dosingObjective_of_nonneg _ (fun i ↦ (hpos i).le)]
  exact Finset.sum_pos (fun i _ ↦ mul_pos (caffeineWeights_pos i) (Real.sqrt_pos.mpr (hpos i)))
    Finset.univ_nonempty

/-- Unboundedness of `scheduleObjective` over nonnegative schedules without dose caps for
`caffeineParams`. -/
theorem exists_scheduleObjective_gt_caffeineParams (M : ℝ) :
    ∃ d : Fin 7 → ℝ, (∀ i, 0 ≤ d i) ∧
      M < scheduleObjective caffeineParams caffeineWeights d := by
  refine exists_scheduleObjective_gt caffeineParams_baseline₀ caffeineParams_cHalf ?_ M
  let d₀ : Fin 7 → ℝ := ![5, 0, 0, 5, 0, 0, 0]
  have hd₀_nn : ∀ i, 0 ≤ d₀ i := fun i ↦ by fin_cases i <;> norm_num [d₀]
  have hR := responseMatrix_caffeineParams_bounds
  have he0 : 3.30 ≤ week3Alertness caffeineParams d₀ 0 := by
    rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]
    simp only [d₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero]
    linarith [(hR.1 0).1, hR.2.2.1.2]
  refine ⟨d₀, hd₀_nn, ?_⟩
  simp only [scheduleObjective_def, dosingObjective_def]
  have hnonneg : ∀ i ∈ Finset.univ, 0 ≤ caffeineWeights i *
      Real.sqrt (max (week3Alertness caffeineParams d₀ i) 0) :=
    fun i _ ↦ mul_nonneg (caffeineWeights_pos i).le (Real.sqrt_nonneg _)
  have h0pos : 0 < caffeineWeights 0 *
      Real.sqrt (max (week3Alertness caffeineParams d₀ 0) 0) := by
    rw [caffeineWeights_zero, max_eq_left (by linarith)]
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))
  exact Finset.sum_pos' hnonneg ⟨0, Finset.mem_univ 0, h0pos⟩

/-- Under `caffeineParams`, all diagonal entries of `responseMatrix caffeineParams` are positive
while all off-diagonal entries are strictly negative, producing cross-day tolerance suppression. -/
theorem responseMatrix_caffeineParams_cross_asymmetry :
    (∀ i : Fin 7, 0 < responseMatrix caffeineParams i i) ∧
      (∀ i j : Fin 7, i ≠ j → responseMatrix caffeineParams i j < 0) :=
  ⟨fun i ↦ by linarith [(responseMatrix_caffeineParams_bounds.1 i).1],
    fun i j hij ↦ by linarith [(responseMatrix_caffeineParams_bounds.2.1 i j hij).2]⟩

/-- Quantitative entry bounds for `responseMatrix caffeineParams` used across daily and weekly
schedule optimization. -/
theorem responseMatrix_caffeineParams_entry_bounds :
    (∀ i : Fin 7, 0.7047 ≤ responseMatrix caffeineParams i i ∧
        responseMatrix caffeineParams i i ≤ 0.7072) ∧
      (∀ i j : Fin 7, i ≠ j → -0.084 ≤ responseMatrix caffeineParams i j ∧
        responseMatrix caffeineParams i j ≤ -0.0015) ∧
      (responseMatrix caffeineParams 3 0 ≤ -0.0485 ∧
        -0.0415 ≤ responseMatrix caffeineParams 0 3) ∧
      (responseMatrix caffeineParams 1 3 ≤ -0.0282 ∧
        responseMatrix caffeineParams 2 0 ≤ -0.0434 ∧
        responseMatrix caffeineParams 2 3 ≤ -0.0207 ∧
        responseMatrix caffeineParams 4 0 ≤ -0.0366 ∧
        responseMatrix caffeineParams 5 0 ≤ -0.0282 ∧
        responseMatrix caffeineParams 5 3 ≤ -0.0434 ∧
        responseMatrix caffeineParams 6 0 ≤ -0.0207 ∧
        responseMatrix caffeineParams 6 3 ≤ -0.0439) :=
  responseMatrix_caffeineParams_bounds

/-- **Condition 2**: Under `caffeineParams` with daily dose cap `2`, the constant maximal schedule
`fun _ ↦ 2` is strictly suboptimal on `dailyConstraintSet 2`. -/
theorem strict_suboptimal_const_two_caffeineParams :
    ¬ IsMaxOn (scheduleObjective caffeineParams caffeineWeights)
      (dailyConstraintSet 2) (fun _ ↦ 2) := by
  intro hmax
  have hR := responseMatrix_caffeineParams_bounds
  let d₁ : Fin 7 → ℝ := ![2, 0, 0, 2, 0, 0, 0]
  have hd₁_mem : d₁ ∈ dailyConstraintSet 2 := fun i ↦ by
    fin_cases i <;> simp [d₁]
  have h_all2_off : ∀ i : Fin 7, week3Alertness caffeineParams (fun _ ↦ 2) i ≤ 1.42 := fun i ↦ by
    rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf]
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ responseMatrix caffeineParams i j * (2 : ℝ)) (Finset.mem_univ i)
    have hoff_hi : ∑ j ∈ Finset.univ.erase i, responseMatrix caffeineParams i j * 2 ≤ 0 :=
      Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
        ((hR.2.1 i j (Finset.ne_of_mem_erase hj).symm).2.trans (by norm_num)) (by norm_num)
    linarith [(hR.1 i).2]
  have hR31 : responseMatrix caffeineParams 3 1 ≤ -0.0434 := by
    rw [responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf 3 1,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    linarith [pulseEffect_tol_d2.2, (pulseEffect_tol_ge_seven (d := 9) (by decide)).2,
      (pulseEffect_tol_ge_seven (d := 16) (by decide)).2]
  have hR04 : responseMatrix caffeineParams 0 4 ≤ -0.0434 := by
    rw [responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf 0 4,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    linarith [pulseEffect_tol_d3.2, (pulseEffect_tol_ge_seven (d := 10) (by decide)).2]
  have hR05 : responseMatrix caffeineParams 0 5 ≤ -0.0434 := by
    rw [responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf 0 5,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    linarith [pulseEffect_tol_d2.2, (pulseEffect_tol_ge_seven (d := 9) (by decide)).2]
  have hR36 : responseMatrix caffeineParams 3 6 ≤ -0.0366 := by
    rw [responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf 3 6,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    linarith [pulseEffect_tol_d4.2, (pulseEffect_tol_ge_seven (d := 11) (by decide)).2]
  have hR02 : responseMatrix caffeineParams 0 2 ≤ -0.0282 := by
    rw [responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf 0 2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    linarith [pulseEffect_tol_d5.2, (pulseEffect_tol_ge_seven (d := 12) (by decide)).2]
  have hR35 : responseMatrix caffeineParams 3 5 ≤ -0.0282 := by
    rw [responseMatrix_eq_sum_lag caffeineParams_baseline₀ caffeineParams_cHalf 3 5,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
    linarith [pulseEffect_tol_d5.2, (pulseEffect_tol_ge_seven (d := 12) (by decide)).2]
  have h_all2_peaks : week3Alertness caffeineParams (fun _ ↦ 2) 0 ≤ 1.18 ∧
      week3Alertness caffeineParams (fun _ ↦ 2) 3 ≤ 1.11 := by
    constructor
    · rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]
      linarith [(hR.1 0).2, (hR.2.1 0 1 (by decide)).2, hR02,
        (hR.2.1 0 3 (by decide)).2, hR04, hR05, (hR.2.1 0 6 (by decide)).2]
    · rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]
      linarith [(hR.1 3).2, hR.2.2.1.1, hR31,
        (hR.2.1 3 2 (by decide)).2, (hR.2.1 3 4 (by decide)).2,
        hR35, hR36]
  have hd₁_peaks : 1.32 ≤ week3Alertness caffeineParams d₁ 0 ∧
      1.24 ≤ week3Alertness caffeineParams d₁ 3 := by
    constructor
    · rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]
      simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, add_zero]
      linarith [(hR.1 0).1, hR.2.2.1.2]
    · rw [week3Alertness_eq_sum caffeineParams_baseline₀ caffeineParams_cHalf, Fin.sum_univ_seven]
      simp only [d₁, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, add_zero]
      linarith [(hR.1 3).1, (hR.2.1 3 0 (by decide)).1]
  have hsq142 : Real.sqrt 1.42 ≤ 1.192 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq118 : Real.sqrt 1.18 ≤ 1.087 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq111 : Real.sqrt 1.11 ≤ 1.054 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsq132 : 1.148 ≤ Real.sqrt 1.32 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsq124 : 1.1135 ≤ Real.sqrt 1.24 := Real.le_sqrt_of_sq_le (by norm_num)
  have hobj_all2 : scheduleObjective caffeineParams caffeineWeights (fun _ ↦ 2) ≤ 22.61 := by
    simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
      caffeineWeights_apply]
    norm_num
    have h0 : Real.sqrt (max (week3Alertness caffeineParams (fun _ ↦ 2) 0) 0) ≤ 1.087 :=
      (Real.sqrt_le_sqrt (max_le h_all2_peaks.1 (by norm_num))).trans hsq118
    have h3 : Real.sqrt (max (week3Alertness caffeineParams (fun _ ↦ 2) 3) 0) ≤ 1.054 :=
      (Real.sqrt_le_sqrt (max_le h_all2_peaks.2 (by norm_num))).trans hsq111
    have hle : ∀ i : Fin 7,
        Real.sqrt (max (week3Alertness caffeineParams (fun _ ↦ 2) i) 0) ≤ 1.192 :=
      fun i ↦ (Real.sqrt_le_sqrt (max_le (h_all2_off i) (by norm_num))).trans hsq142
    linarith [hle 1, hle 2, hle 4, hle 5, hle 6]
  have hobj_d₁ : 22.615 ≤ scheduleObjective caffeineParams caffeineWeights d₁ := by
    simp only [scheduleObjective_def, dosingObjective_def, Fin.sum_univ_seven,
      caffeineWeights_apply]
    norm_num
    have h0 : 1.148 ≤ Real.sqrt (max (week3Alertness caffeineParams d₁ 0) 0) :=
      hsq132.trans (Real.sqrt_le_sqrt (le_max_of_le_left hd₁_peaks.1))
    have h3 : 1.1135 ≤ Real.sqrt (max (week3Alertness caffeineParams d₁ 3) 0) :=
      hsq124.trans (Real.sqrt_le_sqrt (le_max_of_le_left hd₁_peaks.2))
    have hnn : ∀ i : Fin 7, 0 ≤ Real.sqrt (max (week3Alertness caffeineParams d₁ i) 0) :=
      fun _ ↦ Real.sqrt_nonneg _
    linarith [hnn 1, hnn 2, hnn 4, hnn 5, hnn 6]
  have hle_max : scheduleObjective caffeineParams caffeineWeights d₁ ≤
      scheduleObjective caffeineParams caffeineWeights (fun _ ↦ 2) := hmax hd₁_mem
  linarith

end Papers.arxiv_2403_10709
