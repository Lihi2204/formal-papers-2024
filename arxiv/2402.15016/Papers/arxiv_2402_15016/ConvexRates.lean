/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nitesh Kumar Singh, Ion Necoara, "A
   stochastic moving ball approximation method for smooth convex constrained minimization",
   arXiv:2402.15016 (v1), https://arxiv.org/abs/2402.15016, DOI:
   https://doi.org/10.1007/s10589-024-00612-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2402_15016.ConvexConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stepsize Schedules and Explicit Sublinear Rates for Convex SMBA

This module formalizes the two decaying stepsize schedules from Section 4.1 of the paper together
with their mean-value-theorem sum bounds, explicit finite-iteration constants, and asymptotic
sublinear convergence rates (`\mathcal{O}(\ln(k + 3) / √(k + 1))` and
`\mathcal{O}(1 / √(k + 1) + \ln(k + 1) / √(k + 1))`).

## Main declarations

- `smbaStepSqrtLog`, `smbaStepSqrtLogShift`: stepsize rule `α₀ / (√(k + 2) ln(k + 2))`
  and its zero-based shifted schedule `α₀ / (√(k + 3) ln(k + 3))`.
- `sum_smbaStepSqrtLog_ge`, `sum_smbaStepSqrtLog_sq_le`: linear sum lower bound and
  repaired MVT squared-sum upper bound `α₀^2 * (1 / (3 ln 3 ^ 2) + 1 / ln 3)`.
- `th_convex_case2SMBA_sqrtLog_explicit`, `th_convex_case2SMBA_sqrtLog_rate`: explicit
  and `O(ln(k + 3) / √(k + 1))` convergence rates for Schedule 1.
- `smbaStepInvSqrt`, `smbaStepInvSqrtShift`: stepsize rule `α₀ / √k` and its shifted
  schedule `α₀ / √(k + 1)`.
- `sum_smbaStepInvSqrt_ge`, `sum_smbaStepInvSqrt_sq_le`: linear sum lower bound and
  harmonic logarithmic upper bound.
- `th_convex_case2SMBA_invSqrt_explicit`, `th_convex_case2SMBA_invSqrt_rate`: explicit
  and `O(1 / √(k + 1) + ln(k + 1) / √(k + 1))` convergence rates for Schedule 2.

## Source correspondence

Anchored to `Revision3_Sept24.tex` (`arXiv:2402.15016v1`),
Section 4.1:

- Stepsize choice (1), `α_k = α₀ / (√(k + 2) ln(k + 2))`: `smbaStepSqrtLog`,
  `smbaStepSqrtLogShift`, `sum_smbaStepSqrtLog_ge`, `sum_smbaStepSqrtLog_sq_le`,
  `th_convex_case2SMBA_sqrtLog_explicit`, `th_convex_case2SMBA_sqrtLog_rate`.
- Stepsize choice (2), `α_k = α₀ / √k`: `smbaStepInvSqrt`, `smbaStepInvSqrtShift`,
  `sum_smbaStepInvSqrt_ge`, `sum_smbaStepInvSqrt_sq_le`,
  `th_convex_case2SMBA_invSqrt_explicit`, `th_convex_case2SMBA_invSqrt_rate`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set Topology ProbabilityTheory
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2402_15016

variable {E Ω S : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [MeasurableSpace Ω] [MeasurableSpace S]

private lemma smbaWeightSum_shift_eq (g : ℕ → ℝ) (k : ℕ) :
    smbaWeightSum (fun t ↦ g (t + 1)) (k + 1) = ∑ t ∈ Finset.Icc 1 (k + 1), g t := by
  rw [smbaWeightSum_def, Finset.range_eq_Ico, Finset.sum_Ico_add' g 0 (k + 1) 1,
    zero_add, Finset.Ico_add_one_right_eq_Icc]

private lemma smbaWeightSqSum_shift_eq (g : ℕ → ℝ) (k : ℕ) :
    smbaWeightSqSum (fun t ↦ g (t + 1)) (k + 1) = ∑ t ∈ Finset.Icc 1 (k + 1), g t ^ 2 := by
  rw [smbaWeightSqSum_def, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun t ↦ g t ^ 2) 0 (k + 1) 1,
    zero_add, Finset.Ico_add_one_right_eq_Icc]

private lemma inv_sqrt_le_sqrt_two_mul_inv_sqrt_succ {k : ℕ} (hk : 1 ≤ k) :
    1 / Real.sqrt (k : ℝ) ≤ Real.sqrt 2 / Real.sqrt ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hsq : Real.sqrt ((k : ℝ) + 1) ≤ Real.sqrt 2 * Real.sqrt (k : ℝ) := by
    rw [← Real.sqrt_mul zero_le_two]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : k + 1 ≤ 2 * k))
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hk_pos) (Real.sqrt_pos.mpr (by positivity))]
  simpa [one_mul] using hsq

/-! ### Square-root-logarithmic stepsize schedule -/

section SqrtLogSchedule

/-- Square-root-logarithmic stepsize rule `α_k = α₀ / (√(k + 2) ln(k + 2))`. -/
def smbaStepSqrtLog (α₀ : ℝ) (k : ℕ) : ℝ :=
  α₀ / (Real.sqrt (k + 2 : ℝ) * Real.log (k + 2 : ℝ))

/-- Definitional equality for `smbaStepSqrtLog`. -/
theorem smbaStepSqrtLog_def (α₀ : ℝ) (k : ℕ) :
    smbaStepSqrtLog α₀ k = α₀ / (Real.sqrt (k + 2 : ℝ) * Real.log (k + 2 : ℝ)) :=
  rfl

/-- Zero-based shifted version `α_k = α₀ / (√(k + 3) ln(k + 3))` indexing `1 ≤ t ≤ k + 1`
over `t ∈ Finset.range (k + 1)`. -/
def smbaStepSqrtLogShift (α₀ : ℝ) (k : ℕ) : ℝ :=
  smbaStepSqrtLog α₀ (k + 1)

/-- Definitional equality for `smbaStepSqrtLogShift`. -/
theorem smbaStepSqrtLogShift_def (α₀ : ℝ) (k : ℕ) :
    smbaStepSqrtLogShift α₀ k = α₀ / (Real.sqrt ((k + 1 : ℕ) + 2 : ℝ) *
      Real.log ((k + 1 : ℕ) + 2 : ℝ)) := by
  simp only [smbaStepSqrtLogShift, smbaStepSqrtLog_def, Nat.cast_add, Nat.cast_one]

/-- Strict positivity of `smbaStepSqrtLog` whenever `0 < α₀`. -/
theorem smbaStepSqrtLog_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ) : 0 < smbaStepSqrtLog α₀ k := by
  rw [smbaStepSqrtLog_def]
  have hgt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_pos hα₀ (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.log_pos hgt1))

/-- Antitonicity of `smbaStepSqrtLog` whenever `0 < α₀`. -/
theorem smbaStepSqrtLog_antitone {α₀ : ℝ} (hα₀ : 0 < α₀) : Antitone (smbaStepSqrtLog α₀) := by
  intro i j hij
  rw [smbaStepSqrtLog_def, smbaStepSqrtLog_def]
  have hle : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hij 2
  have hgt1i : (1 : ℝ) < (i : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsq : Real.sqrt (i + 2 : ℝ) ≤ Real.sqrt (j + 2 : ℝ) := Real.sqrt_le_sqrt hle
  have hlg : Real.log (i + 2 : ℝ) ≤ Real.log (j + 2 : ℝ) :=
    Real.log_le_log (by positivity) hle
  have hden_pos : 0 < Real.sqrt (i + 2 : ℝ) * Real.log (i + 2 : ℝ) :=
    mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.log_pos hgt1i)
  have hprod : Real.sqrt (i + 2 : ℝ) * Real.log (i + 2 : ℝ) ≤
      Real.sqrt (j + 2 : ℝ) * Real.log (j + 2 : ℝ) :=
    mul_le_mul hsq hlg (Real.log_pos hgt1i).le (Real.sqrt_nonneg _)
  exact div_le_div_of_nonneg_left hα₀.le hden_pos hprod

/-- Strict positivity of `smbaStepSqrtLogShift` whenever `0 < α₀`. -/
theorem smbaStepSqrtLogShift_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ) :
    0 < smbaStepSqrtLogShift α₀ k :=
  smbaStepSqrtLog_pos hα₀ (k + 1)

/-- Antitonicity of `smbaStepSqrtLogShift` whenever `0 < α₀`. -/
theorem smbaStepSqrtLogShift_antitone {α₀ : ℝ} (hα₀ : 0 < α₀) :
    Antitone (smbaStepSqrtLogShift α₀) :=
  fun _ _ hij ↦ smbaStepSqrtLog_antitone hα₀ (Nat.add_le_add_right hij 1)

private lemma exists_inv_log_slope {n : ℕ} (hn : 2 ≤ n) :
    ∃ u ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      1 / (u * Real.log u ^ 2) = 1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
  let g : ℝ → ℝ := fun x ↦ -(Real.log x)⁻¹
  let g' : ℝ → ℝ := fun x ↦ 1 / (x * Real.log x ^ 2)
  have hgt1 : ∀ x ∈ Icc (n : ℝ) ((n : ℝ) + 1), 1 < x := fun x hx ↦ by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hx.1]
  have hlog_ne : ∀ x ∈ Icc (n : ℝ) ((n : ℝ) + 1), Real.log x ≠ 0 :=
    fun x hx ↦ (Real.log_pos (hgt1 x hx)).ne'
  have hg_cont : ContinuousOn g (Icc (n : ℝ) ((n : ℝ) + 1)) := fun x hx ↦ by
    have hlog_c := (Real.continuousOn_log.mono
      (fun y hy ↦ (by linarith [hgt1 y hy] : y ≠ 0))).continuousWithinAt hx
    exact (hlog_c.inv₀ (hlog_ne x hx)).neg
  have hg_deriv : ∀ x ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt g (g' x) x := fun x hx ↦ by
    have hx_ne : x ≠ 0 := by linarith [hgt1 x (Ioo_subset_Icc_self hx)]
    have hlg_ne : Real.log x ≠ 0 := hlog_ne x (Ioo_subset_Icc_self hx)
    refine ((Real.hasDerivAt_log hx_ne).inv hlg_ne).neg.congr_deriv ?_
    ring
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope g g' (by linarith : (n : ℝ) < (n : ℝ) + 1)
    hg_cont hg_deriv
  have hsl : (g ((n : ℝ) + 1) - g (n : ℝ)) / (((n : ℝ) + 1) - (n : ℝ)) =
      1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
    dsimp only [g]
    rw [add_sub_cancel_left, div_one, one_div, one_div]
    ring
  exact ⟨u, hu, heq.trans hsl⟩

/-- Mean-value-theorem upper step for `1 / (x (ln x)^2)`: for every integer `n ≥ 2`,
`1 / ((n + 1) (ln(n + 1))^2) ≤ 1 / ln n - 1 / ln(n + 1)`. -/
theorem one_div_succ_mul_log_sq_le {n : ℕ} (hn : 2 ≤ n) :
    1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2) ≤
      1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) := by
  obtain ⟨u, hu, heq⟩ := exists_inv_log_slope hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hu_pos : 0 < u := lt_trans hn_pos hu.1
  have hu1 : 1 < u := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hu.1]
  have hlg_u : 0 < Real.log u := Real.log_pos hu1
  have hlg_le : Real.log u ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hu_pos hu.2.le
  have hden : u * Real.log u ^ 2 ≤ ((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2 :=
    mul_le_mul hu.2.le (pow_le_pow_left₀ hlg_u.le hlg_le 2) (sq_nonneg _) (by positivity)
  rw [← heq]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hu_pos (sq_pos_of_pos hlg_u)) hden

/-- Mean-value-theorem lower step for `1 / (x (ln x)^2)`: for every integer `n ≥ 2`,
`1 / ln n - 1 / ln(n + 1) ≤ 1 / (n (ln n)^2)`. -/
theorem inv_log_sub_inv_log_succ_le {n : ℕ} (hn : 2 ≤ n) :
    1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1) ≤ 1 / ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by
  obtain ⟨u, hu, heq⟩ := exists_inv_log_slope hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlg_n : 0 < Real.log (n : ℝ) := Real.log_pos h1n
  have hlg_le : Real.log (n : ℝ) ≤ Real.log u := Real.log_le_log hn_pos hu.1.le
  have hden : (n : ℝ) * Real.log (n : ℝ) ^ 2 ≤ u * Real.log u ^ 2 :=
    mul_le_mul hu.1.le (pow_le_pow_left₀ hlg_n.le hlg_le 2) (sq_nonneg _)
      (lt_trans hn_pos hu.1).le
  rw [← heq]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos hn_pos (sq_pos_of_pos hlg_n)) hden

/-- Linear sum lower bound for `smbaStepSqrtLog`:
`α₀ (k + 1) / (√(k + 3) ln(k + 3)) ≤ ∑_{t=1}^{k+1} α_t`. -/
theorem sum_smbaStepSqrtLog_ge {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ) :
    α₀ * ((k : ℝ) + 1) / (Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3)) ≤
      ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepSqrtLog α₀ t := by
  have hterm : ∀ t ∈ Finset.Icc 1 (k + 1),
      smbaStepSqrtLog α₀ (k + 1) ≤ smbaStepSqrtLog α₀ t := fun t ht ↦
    smbaStepSqrtLog_antitone hα₀ (Finset.mem_Icc.mp ht).2
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul,
    smbaStepSqrtLog_def] at hsum
  refine le_trans ?_ hsum
  have heq1 : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
  rw [heq1]
  have heq2 : ((k + 1 : ℕ) : ℝ) * (α₀ / (Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3))) =
      α₀ * ((k : ℝ) + 1) / (Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3)) := by
    push_cast; ring
  exact heq2.symm.le

/-- Repaired squared-sum upper bound for `smbaStepSqrtLog`:
`∑_{t=1}^{k+1} α_t^2 ≤ α₀^2 * (1 / (3 ln 3 ^ 2) + 1 / ln 3)`. -/
theorem sum_smbaStepSqrtLog_sq_le (α₀ : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepSqrtLog α₀ t ^ 2 ≤
      α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3) := by
  have hsplit : ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepSqrtLog α₀ t ^ 2 =
      smbaStepSqrtLog α₀ 1 ^ 2 +
        ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1 + 1),
      show (1 : ℕ) + 1 = 2 by rfl, Finset.Ico_add_one_right_eq_Icc]
  have h1sq : smbaStepSqrtLog α₀ 1 ^ 2 = α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2)) := by
    rw [smbaStepSqrtLog_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    norm_num
    ring
  have htail : ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 ≤
      α₀ ^ 2 * (1 / Real.log 3) := by
    have hrewrite : ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 =
        α₀ ^ 2 * ∑ t ∈ Finset.Icc 2 (k + 1),
          1 / (((t : ℝ) + 2) * Real.log ((t : ℝ) + 2) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smbaStepSqrtLog_def, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring
    rw [hrewrite]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α₀)
    have hshift :
        ∑ t ∈ Finset.Icc 2 (k + 1), 1 / (((t : ℝ) + 2) * Real.log ((t : ℝ) + 2) ^ 2) =
          ∑ n ∈ Finset.Ico 3 (k + 3),
            1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2) := by
      rw [← Finset.Ico_add_one_right_eq_Icc,
        show (3 : ℕ) = 2 + 1 by rfl, show k + 3 = k + 1 + 1 + 1 by omega,
        ← Finset.sum_Ico_add' (fun n : ℕ ↦
          1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2)) 2 (k + 1 + 1) 1]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have ht : ((t + 1 : ℕ) : ℝ) + 1 = (t : ℝ) + 2 := by push_cast; ring
      rw [ht]
    rw [hshift]
    have htel : ∑ n ∈ Finset.Ico 3 (k + 3),
        1 / (((n : ℝ) + 1) * Real.log ((n : ℝ) + 1) ^ 2) ≤
        ∑ n ∈ Finset.Ico 3 (k + 3),
          (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) :=
      Finset.sum_le_sum fun n hn ↦ one_div_succ_mul_log_sq_le
        (by have := (Finset.mem_Ico.mp hn).1; omega)
    have hsum_tel : ∀ m : ℕ, 3 ≤ m →
        ∑ n ∈ Finset.Ico 3 m, (1 / Real.log (n : ℝ) - 1 / Real.log ((n : ℝ) + 1)) =
          1 / Real.log (3 : ℝ) - 1 / Real.log (m : ℝ) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ j hj ih =>
        rw [Finset.sum_Ico_succ_top hj, ih]
        have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
        rw [hj1]
        ring
    refine htel.trans ?_
    rw [hsum_tel (k + 3) (by omega)]
    have hk_log : 0 ≤ 1 / Real.log ((k + 3 : ℕ) : ℝ) := by
      refine div_nonneg zero_le_one (Real.log_nonneg ?_)
      exact_mod_cast (by omega : 1 ≤ k + 3)
    linarith
  calc
    ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepSqrtLog α₀ t ^ 2
      = smbaStepSqrtLog α₀ 1 ^ 2 +
          ∑ t ∈ Finset.Icc 2 (k + 1), smbaStepSqrtLog α₀ t ^ 2 := hsplit
    _ ≤ smbaStepSqrtLog α₀ 1 ^ 2 + α₀ ^ 2 * (1 / Real.log 3) := add_le_add (le_refl _) htail
    _ = α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3) := by
      rw [h1sq]
      ring

/-- Explicit non-asymptotic `O(ln(k + 3) / √(k + 1))` convergence bounds for the shifted
square-root-logarithmic stepsize schedule `α_t = α₀ / (√(t + 3) ln(t + 3))`. -/
theorem th_convex_case2SMBA_sqrtLog_explicit {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α₀ β : ℝ} (hα₀ : 0 < α₀) {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
      (smbaStepSqrtLogShift α₀) β x₀ ξ B_f_bar B_f B_h M_h)
    (hL_max : ∀ η : Ω, L η ≤ L_max) (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    let A := ‖x₀ - hilbertProj (optSet X f) hneXStar
      (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
      (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 +
      smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
        (α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3))
    let A_feas := ‖x₀ - hilbertProj (optSet X f) hneXStar
      (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
      (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 +
      smbaHatConst c B_h M_h L_max B_f B_f_bar β *
        (α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3))
    let r : ℝ := Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1)
    ∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStepSqrtLogShift α₀) β
          (smbaStepSqrtLogShift α₀) x₀ (fun t ↦ ξ t s) (k + 1)) - optVal X f) ∂μ ≤
        (Real.sqrt 3 / (2 * α₀)) * A * r ∧
      ∫ s, Metric.infDist
          (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStepSqrtLogShift α₀) β
            (smbaStepSqrtLogShift α₀) x₀ (fun t ↦ ξ t s) (k + 1)) X ^ 2 ∂μ ≤
        ((2 * smbaStepSqrtLogShift α₀ 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
          (Real.sqrt 3 / α₀) * A_feas) * r := by
  intro A A_feas r
  have hXY : X ⊆ Y := hX ▸ feasibleSet_subset_left Y h
  have hclXStar : IsClosed (optSet X f) := isClosed_optSet_feasible hclX hXY hsF hneXStar
  have hconvXStar : Convex ℝ (optSet X f) := convex_optSet_feasible hconvY hconvX hXY hsF
  have hthm := th_convex_case2SMBA hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
    (smbaStepSqrtLogShift_pos hα₀) (smbaStepSqrtLogShift_antitone hα₀)
    hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos (k := k + 1) (Nat.succ_pos k)
  have hS_ge : α₀ * ((k : ℝ) + 1) / (Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3)) ≤
      smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1) := by
    change _ ≤ smbaWeightSum (fun t ↦ smbaStepSqrtLog α₀ (t + 1)) (k + 1)
    rw [smbaWeightSum_shift_eq]
    exact sum_smbaStepSqrtLog_ge hα₀ k
  have hS_pos : 0 < smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1) :=
    smbaWeightSum_pos_of_pos (smbaStepSqrtLogShift_pos hα₀) (Nat.succ_pos k)
  have hsq_le : smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1) ≤
      α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3) := by
    change smbaWeightSqSum (fun t ↦ smbaStepSqrtLog α₀ (t + 1)) (k + 1) ≤ _
    rw [smbaWeightSqSum_shift_eq]
    exact sum_smbaStepSqrtLog_sq_le α₀ k
  have hinv_S : (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ ≤
      (Real.sqrt 3 / α₀) * r := by
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk3_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hlog3_pos : 0 < Real.log ((k : ℝ) + 3) := Real.log_pos (by linarith)
    have hlow_pos : 0 < α₀ * ((k : ℝ) + 1) /
        (Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3)) :=
      div_pos (mul_pos hα₀ hk1_pos) (mul_pos (Real.sqrt_pos.mpr hk3_pos) hlog3_pos)
    have h1 : (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ ≤
        (Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3)) / (α₀ * ((k : ℝ) + 1)) := by
      have hi := one_div_le_one_div_of_le hlow_pos hS_ge
      rwa [one_div, one_div, inv_div] at hi
    have h3 : Real.sqrt ((k : ℝ) + 3) ≤ Real.sqrt 3 * Real.sqrt ((k : ℝ) + 1) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmul : Real.sqrt ((k : ℝ) + 3) * Real.log ((k : ℝ) + 3) ≤
        Real.sqrt 3 * Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right h3 hlog3_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul (mul_pos hα₀ hk1_pos).le
    have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
      Real.mul_self_sqrt hk1_pos.le
    have heq : Real.sqrt 3 * Real.sqrt ((k : ℝ) + 1) * Real.log ((k : ℝ) + 3) /
          (α₀ * ((k : ℝ) + 1)) =
        (Real.sqrt 3 / α₀) * r := by
      dsimp only [r]
      conv_lhs => rhs; rw [← hsqrt_sq]
      field_simp [hα₀.ne', (Real.sqrt_pos.mpr hk1_pos).ne']
    exact h1.trans (hdiv.trans_eq heq)
  have hS_inv_pos : 0 ≤ (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ :=
    inv_nonneg.mpr hS_pos.le
  have hconv_nn : 0 ≤ smbaConvConst c B_h M_h L_max β * B_f ^ 2 :=
    mul_nonneg (smbaConvConst_nonneg hr.pos_c.le hβ0.le hβ1.le) (sq_nonneg _)
  have hhat_nn : 0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β :=
    smbaHatConst_nonneg hr.pos_c.le hβ0.le hβ1.le
  have hA_nn : 0 ≤ A := add_nonneg (sq_nonneg _)
    (mul_nonneg hconv_nn (smbaWeightSqSum_nonneg _ _ |>.trans hsq_le))
  have hAf_nn : 0 ≤ A_feas := add_nonneg (sq_nonneg _)
    (mul_nonneg hhat_nn (smbaWeightSqSum_nonneg _ _ |>.trans hsq_le))
  refine ⟨?_, ?_⟩
  · have hopt1 :
        ‖x₀ - hilbertProj (optSet X f) hneXStar hclXStar hconvXStar x₀‖ ^ 2 /
            (2 * smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1)) +
          smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
            (smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1) /
              (2 * smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))) ≤
        A * (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ / 2 := by
      have hterm := mul_le_mul_of_nonneg_left hsq_le hconv_nn
      dsimp only [A]
      calc
        ‖x₀ - _‖ ^ 2 / (2 * smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1)) +
            smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
              (smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1) /
                (2 * smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1)))
          = (‖x₀ - _‖ ^ 2 + smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
              smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1)) *
              (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ / 2 := by
            ring
        _ ≤ _ := by gcongr
    have hopt2 : A * (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ / 2 ≤
        (Real.sqrt 3 / (2 * α₀)) * A * r := by
      calc
        A * (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ / 2
          = (A / 2) * (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ := by ring
        _ ≤ (A / 2) * ((Real.sqrt 3 / α₀) * r) :=
          mul_le_mul_of_nonneg_left hinv_S (div_nonneg hA_nn zero_le_two)
        _ = (Real.sqrt 3 / (2 * α₀)) * A * r := by ring
    exact hthm.1.trans (hopt1.trans hopt2)
  · have hcoeff_nn : 0 ≤ 2 * smbaStepSqrtLogShift α₀ 0 * c * smbaBhSq B_h M_h L_max /
        (β * (1 - β)) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (smbaStepSqrtLogShift_pos hα₀ 0).le) hr.pos_c.le) hBh_pos.le)
        (mul_pos hβ0 (sub_pos.mpr hβ1)).le
    have hfeas1 :
        ‖x₀ - hilbertProj (optSet X f) hneXStar hclXStar hconvXStar x₀‖ ^ 2 /
            smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1) +
          smbaHatConst c B_h M_h L_max B_f B_f_bar β *
            (smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1) /
              smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1)) ≤
        A_feas * (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ := by
      have hterm := mul_le_mul_of_nonneg_left hsq_le hhat_nn
      dsimp only [A_feas]
      calc
        ‖x₀ - _‖ ^ 2 / smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1) +
            smbaHatConst c B_h M_h L_max B_f B_f_bar β *
              (smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1) /
                smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))
          = (‖x₀ - _‖ ^ 2 + smbaHatConst c B_h M_h L_max B_f B_f_bar β *
              smbaWeightSqSum (smbaStepSqrtLogShift α₀) (k + 1)) *
              (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ := by
            ring
        _ ≤ _ := by gcongr
    have hfeas2 : A_feas * (smbaWeightSum (smbaStepSqrtLogShift α₀) (k + 1))⁻¹ ≤
        (Real.sqrt 3 / α₀) * A_feas * r :=
      (mul_le_mul_of_nonneg_left hinv_S hAf_nn).trans_eq (by ring)
    calc
      ∫ s, Metric.infDist _ X ^ 2 ∂μ
        ≤ _ := hthm.2
      _ ≤ (2 * smbaStepSqrtLogShift α₀ 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
          ((Real.sqrt 3 / α₀) * A_feas * r) :=
          mul_le_mul_of_nonneg_left (hfeas1.trans hfeas2) hcoeff_nn
      _ = ((2 * smbaStepSqrtLogShift α₀ 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
          (Real.sqrt 3 / α₀) * A_feas) * r := by ring

/-- Asymptotic `O(ln(k + 3) / √(k + 1))` optimality and feasibility convergence rates for the
shifted square-root-logarithmic stepsize schedule. -/
theorem th_convex_case2SMBA_sqrtLog_rate {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α₀ β : ℝ} (hα₀ : 0 < α₀) {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
      (smbaStepSqrtLogShift α₀) β x₀ ξ B_f_bar B_f B_h M_h)
    (hL_max : ∀ η : Ω, L η ≤ L_max) (hBh_pos : 0 < smbaBhSq B_h M_h L_max) :
    (fun k : ℕ ↦ max (∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepSqrtLogShift α₀) β (smbaStepSqrtLogShift α₀) x₀ (fun t ↦ ξ t s) k) -
        optVal X f) ∂μ) 0)
      =O[atTop] (fun k : ℕ ↦ Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1)) ∧
    (fun k : ℕ ↦ ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepSqrtLogShift α₀) β (smbaStepSqrtLogShift α₀) x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ)
      =O[atTop] (fun k : ℕ ↦ Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1)) := by
  have hexp := fun k ↦ th_convex_case2SMBA_sqrtLog_explicit hneY hclY hconvY hneXStar hsF hα₀ hx₀
    hξ hX hs hh hr hβ0 hβ1 hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos k
  have hr_shift : ∀ k ≥ 1,
      Real.log (((k - 1 : ℕ) : ℝ) + 3) / Real.sqrt (((k - 1 : ℕ) : ℝ) + 1) ≤
        Real.sqrt 2 * (Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1)) := fun k hk ↦ by
    have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have hk3 : (((k - 1 : ℕ) : ℝ) + 3) ≤ (k : ℝ) + 3 := by
      exact_mod_cast (by omega : k - 1 + 3 ≤ k + 3)
    have hlog : Real.log (((k - 1 : ℕ) : ℝ) + 3) ≤ Real.log ((k : ℝ) + 3) :=
      Real.log_le_log (by positivity) hk3
    have hdiv1 := inv_sqrt_le_sqrt_two_mul_inv_sqrt_succ hk
    rw [hk1]
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 3) := Real.log_nonneg (by linarith)
    calc
      Real.log (((k - 1 : ℕ) : ℝ) + 3) / Real.sqrt (k : ℝ)
        ≤ Real.log ((k : ℝ) + 3) * (1 / Real.sqrt (k : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right hlog (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ Real.log ((k : ℝ) + 3) * (Real.sqrt 2 / Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv1 hlog_nn
      _ = Real.sqrt 2 * (Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1)) := by ring
  set C₁ := Real.sqrt 3 / (2 * α₀) *
      (‖x₀ - hilbertProj (optSet X f) hneXStar (isClosed_optSet_feasible hclX
        (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
        (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
          (α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3)))
  set C₂ := 2 * smbaStepSqrtLogShift α₀ 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β)) *
      (Real.sqrt 3 / α₀) *
      (‖x₀ - hilbertProj (optSet X f) hneXStar (isClosed_optSet_feasible hclX
        (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
        (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2 +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β *
          (α₀ ^ 2 * (1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3)))
  have hC₁ : 0 ≤ C₁ := by
    have h3 : 0 ≤ Real.sqrt 3 / (2 * α₀) := by positivity
    have hc : 0 ≤ smbaConvConst c B_h M_h L_max β := smbaConvConst_nonneg hr.pos_c.le hβ0.le hβ1.le
    have hl : 0 ≤ 1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3 := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      positivity
    dsimp only [C₁]
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have hsc : 0 ≤ 2 * smbaStepSqrtLogShift α₀ 0 * c * smbaBhSq B_h M_h L_max / (β * (1 - β)) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two
        (smbaStepSqrtLogShift_pos hα₀ 0).le) hr.pos_c.le) hBh_pos.le)
        (mul_pos hβ0 (sub_pos.mpr hβ1)).le
    have hc : 0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β :=
      smbaHatConst_nonneg hr.pos_c.le hβ0.le hβ1.le
    have hl : 0 ≤ 1 / (3 * Real.log 3 ^ 2) + 1 / Real.log 3 := by
      have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      positivity
    dsimp only [C₂]
    positivity
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨Real.sqrt 2 * C₁, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨Real.sqrt 2 * C₂, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩⟩
  · have hbound := (hexp (k - 1)).1
    rw [Nat.sub_add_cancel hk] at hbound
    change _ ≤ C₁ * (Real.log (((k - 1 : ℕ) : ℝ) + 3) /
      Real.sqrt (((k - 1 : ℕ) : ℝ) + 1)) at hbound
    have hrk_nn : 0 ≤ Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1) :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    have hupper : max (∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepSqrtLogShift α₀) β (smbaStepSqrtLogShift α₀) x₀ (fun t ↦ ξ t s) k) -
        optVal X f) ∂μ) 0 ≤
        Real.sqrt 2 * C₁ * (Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1)) :=
      max_le (hbound.trans ((mul_le_mul_of_nonneg_left (hr_shift k hk) hC₁).trans_eq (by ring)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁) hrk_nn)
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg hrk_nn]
    exact hupper
  · have hbound := (hexp (k - 1)).2
    rw [Nat.sub_add_cancel hk] at hbound
    change _ ≤ C₂ * (Real.log (((k - 1 : ℕ) : ℝ) + 3) /
      Real.sqrt (((k - 1 : ℕ) : ℝ) + 1)) at hbound
    have hrk_nn : 0 ≤ Real.log ((k : ℝ) + 3) / Real.sqrt ((k : ℝ) + 1) :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    have hdist_nn : 0 ≤ ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepSqrtLogShift α₀) β (smbaStepSqrtLogShift α₀) x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hdist_nn, Real.norm_of_nonneg hrk_nn]
    exact hbound.trans ((mul_le_mul_of_nonneg_left (hr_shift k hk) hC₂).trans_eq (by ring))

end SqrtLogSchedule

/-! ### Inverse square-root stepsize schedule -/

section InvSqrtSchedule

/-- Inverse square-root stepsize rule `α_k = α₀ / √k` (totalized at `k = 0`). -/
def smbaStepInvSqrt (α₀ : ℝ) (k : ℕ) : ℝ :=
  α₀ / Real.sqrt (k : ℝ)

/-- Definitional equality for `smbaStepInvSqrt`. -/
theorem smbaStepInvSqrt_def (α₀ : ℝ) (k : ℕ) :
    smbaStepInvSqrt α₀ k = α₀ / Real.sqrt (k : ℝ) :=
  rfl

/-- Zero-based shifted version `α_k = α₀ / √(k + 1)` indexing `1 ≤ t ≤ k + 1` over
`t ∈ Finset.range (k + 1)`. -/
def smbaStepInvSqrtShift (α₀ : ℝ) (k : ℕ) : ℝ :=
  smbaStepInvSqrt α₀ (k + 1)

/-- Definitional equality for `smbaStepInvSqrtShift`. -/
theorem smbaStepInvSqrtShift_def (α₀ : ℝ) (k : ℕ) :
    smbaStepInvSqrtShift α₀ k = α₀ / Real.sqrt ((k : ℝ) + 1) := by
  simp only [smbaStepInvSqrtShift, smbaStepInvSqrt_def, Nat.cast_add, Nat.cast_one]

/-- Strict positivity of `smbaStepInvSqrtShift` whenever `0 < α₀`. -/
theorem smbaStepInvSqrtShift_pos {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ) :
    0 < smbaStepInvSqrtShift α₀ k := by
  rw [smbaStepInvSqrtShift_def]
  exact div_pos hα₀ (Real.sqrt_pos.mpr (by positivity))

/-- Antitonicity of `smbaStepInvSqrtShift` whenever `0 < α₀`. -/
theorem smbaStepInvSqrtShift_antitone {α₀ : ℝ} (hα₀ : 0 < α₀) :
    Antitone (smbaStepInvSqrtShift α₀) := by
  intro i j hij
  rw [smbaStepInvSqrtShift_def, smbaStepInvSqrtShift_def]
  have hle : (i : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hij 1
  exact div_le_div_of_nonneg_left hα₀.le (Real.sqrt_pos.mpr (by positivity))
    (Real.sqrt_le_sqrt hle)

/-- Mean-value-theorem bound `1 / (n + 1) ≤ ln(n + 1) - ln n` for every integer `n ≥ 1`. -/
theorem inv_succ_le_log_succ_sub_log {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcont : ContinuousOn Real.log (Icc (n : ℝ) ((n : ℝ) + 1)) :=
    Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (lt_of_lt_of_le hn_pos hx.1)
  have hderiv : ∀ x ∈ Ioo (n : ℝ) ((n : ℝ) + 1), HasDerivAt Real.log x⁻¹ x :=
    fun x hx ↦ Real.hasDerivAt_log (by linarith [hx.1])
  obtain ⟨u, hu, heq⟩ := exists_hasDerivAt_eq_slope Real.log Inv.inv
    (by linarith : (n : ℝ) < (n : ℝ) + 1) hcont hderiv
  rw [add_sub_cancel_left, div_one] at heq
  rw [← heq, one_div]
  exact inv_anti₀ (lt_trans hn_pos hu.1) hu.2.le

/-- Linear sum lower bound for `smbaStepInvSqrt`: `α₀ √(k + 1) ≤ ∑_{t=1}^{k+1} α₀ / √t`. -/
theorem sum_smbaStepInvSqrt_ge {α₀ : ℝ} (hα₀ : 0 < α₀) (k : ℕ) :
    α₀ * Real.sqrt ((k : ℝ) + 1) ≤ ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepInvSqrt α₀ t := by
  have hterm : ∀ t ∈ Finset.Icc 1 (k + 1),
      α₀ / Real.sqrt ((k : ℝ) + 1) ≤ smbaStepInvSqrt α₀ t := fun t ht ↦ by
    rw [smbaStepInvSqrt_def]
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htk : (t : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (Finset.mem_Icc.mp ht).2
    exact div_le_div_of_nonneg_left hα₀.le
      (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < t)))
      (Real.sqrt_le_sqrt htk)
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, show k + 1 + 1 - 1 = k + 1 by omega, nsmul_eq_mul] at hsum
  refine le_trans ?_ hsum
  have hsqrt : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  have heq : ((k + 1 : ℕ) : ℝ) * (α₀ / Real.sqrt ((k : ℝ) + 1)) =
      α₀ * Real.sqrt ((k : ℝ) + 1) := by
    push_cast
    conv_lhs => lhs; rw [← hsqrt]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (k : ℝ) + 1)).ne']
  exact heq.symm.le

/-- Logarithmic harmonic upper bound for `smbaStepInvSqrt`:
`∑_{t=1}^{k+1} (α₀ / √t)^2 ≤ α₀^2 * (1 + ln(k + 1))`. -/
theorem sum_smbaStepInvSqrt_sq_le (α₀ : ℝ) (k : ℕ) :
    ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepInvSqrt α₀ t ^ 2 ≤
      α₀ ^ 2 * (1 + Real.log ((k : ℝ) + 1)) := by
  have hrewrite : ∑ t ∈ Finset.Icc 1 (k + 1), smbaStepInvSqrt α₀ t ^ 2 =
      α₀ ^ 2 * ∑ t ∈ Finset.Icc 1 (k + 1), (1 / (t : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht0 : (0 : ℝ) ≤ t := by exact_mod_cast Nat.zero_le t
    rw [smbaStepInvSqrt_def, div_pow, Real.sq_sqrt ht0]
    ring
  rw [hrewrite]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α₀)
  have hsplit : ∑ t ∈ Finset.Icc 1 (k + 1), (1 / (t : ℝ)) =
      1 + ∑ t ∈ Finset.Icc 2 (k + 1), (1 / (t : ℝ)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k + 1 + 1),
      show (1 : ℕ) + 1 = 2 by rfl, Finset.Ico_add_one_right_eq_Icc]
    norm_num
  have hshift : ∑ t ∈ Finset.Icc 2 (k + 1), (1 / (t : ℝ)) =
      ∑ n ∈ Finset.Ico 1 (k + 1), (1 / ((n : ℝ) + 1)) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, show (2 : ℕ) = 1 + 1 by rfl,
      ← Finset.sum_Ico_add' (fun n : ℕ ↦ 1 / (n : ℝ)) 1 (k + 1) 1]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    push_cast
    rfl
  have htel : ∑ n ∈ Finset.Ico 1 (k + 1), (1 / ((n : ℝ) + 1)) ≤
      ∑ n ∈ Finset.Ico 1 (k + 1), (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
    Finset.sum_le_sum fun n hn ↦ inv_succ_le_log_succ_sub_log (Finset.mem_Ico.mp hn).1
  have hsum_tel : ∀ m : ℕ, 1 ≤ m →
      ∑ n ∈ Finset.Ico 1 m, (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) =
        Real.log (m : ℝ) - Real.log 1 := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      rw [Finset.sum_Ico_succ_top hj, ih]
      have hj1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hj1]
      ring
  have heq : Real.log ((k + 1 : ℕ) : ℝ) - Real.log 1 = Real.log ((k : ℝ) + 1) := by
    rw [Real.log_one, sub_zero]
    push_cast
    rfl
  rw [hsplit, hshift]
  have hbound := htel.trans_eq (hsum_tel (k + 1) (Nat.succ_pos k) |>.trans heq)
  linarith

/-- Explicit non-asymptotic convergence bounds at iteration `k + 1` for the shifted inverse
square-root stepsize schedule `α_t = α₀ / √(t + 1)`. -/
theorem th_convex_case2SMBA_invSqrt_explicit {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α₀ β : ℝ} (hα₀ : 0 < α₀) {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
      (smbaStepInvSqrtShift α₀) β x₀ ξ B_f_bar B_f B_h M_h)
    (hL_max : ∀ η : Ω, L η ≤ L_max) (hBh_pos : 0 < smbaBhSq B_h M_h L_max) (k : ℕ) :
    let D0 := ‖x₀ - hilbertProj (optSet X f) hneXStar
      (isClosed_optSet_feasible hclX (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
      (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2
    let Copt := D0 / (2 * α₀) + smbaConvConst c B_h M_h L_max β * B_f ^ 2 * α₀ / 2
    let Cfeas := (2 * α₀ * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
      (D0 / α₀ + smbaHatConst c B_h M_h L_max B_f B_f_bar β * α₀)
    let r : ℝ := 1 / Real.sqrt ((k : ℝ) + 1) + Real.log ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1)
    ∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStepInvSqrtShift α₀) β
          (smbaStepInvSqrtShift α₀) x₀ (fun t ↦ ξ t s) (k + 1)) - optVal X f) ∂μ ≤
        Copt * r ∧
      ∫ s, Metric.infDist
          (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L (smbaStepInvSqrtShift α₀) β
            (smbaStepInvSqrtShift α₀) x₀ (fun t ↦ ξ t s) (k + 1)) X ^ 2 ∂μ ≤
        Cfeas * r := by
  intro D0 Copt Cfeas r
  have hthm := th_convex_case2SMBA hneY hclY hconvY hneXStar hsF hx₀ hξ hX hs hh hr hβ0 hβ1
    (smbaStepInvSqrtShift_pos hα₀) (smbaStepInvSqrtShift_antitone hα₀)
    hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos (k := k + 1) (Nat.succ_pos k)
  have hα0_eq : smbaStepInvSqrtShift α₀ 0 = α₀ := by
    rw [smbaStepInvSqrtShift_def]
    norm_num
  rw [hα0_eq] at hthm
  have hS_ge : α₀ * Real.sqrt ((k : ℝ) + 1) ≤
      smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1) := by
    change _ ≤ smbaWeightSum (fun t ↦ smbaStepInvSqrt α₀ (t + 1)) (k + 1)
    rw [smbaWeightSum_shift_eq]
    exact sum_smbaStepInvSqrt_ge hα₀ k
  have hsq_le : smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) ≤
      α₀ ^ 2 * (1 + Real.log ((k : ℝ) + 1)) := by
    change smbaWeightSqSum (fun t ↦ smbaStepInvSqrt α₀ (t + 1)) (k + 1) ≤ _
    rw [smbaWeightSqSum_shift_eq]
    exact sum_smbaStepInvSqrt_sq_le α₀ k
  have hrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hlow_pos : 0 < α₀ * Real.sqrt ((k : ℝ) + 1) := mul_pos hα₀ hrt_pos
  have hS_pos : 0 < smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1) :=
    hlow_pos.trans_le hS_ge
  have hinv_S : (smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1))⁻¹ ≤
      (α₀ * Real.sqrt ((k : ℝ) + 1))⁻¹ :=
    inv_anti₀ hlow_pos hS_ge
  have hlog_nn : 0 ≤ 1 + Real.log ((k : ℝ) + 1) := by
    have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    linarith
  have hr_eq : r = (1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1) := by
    dsimp only [r]; ring
  have hratio_sq : smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
      smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1) ≤ α₀ * r := by
    calc
      smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
          smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)
        = smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) *
            (smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1))⁻¹ := div_eq_mul_inv _ _
      _ ≤ (α₀ ^ 2 * (1 + Real.log ((k : ℝ) + 1))) * (α₀ * Real.sqrt ((k : ℝ) + 1))⁻¹ :=
          mul_le_mul hsq_le hinv_S (inv_nonneg.mpr hS_pos.le)
            (mul_nonneg (sq_nonneg α₀) hlog_nn)
      _ = α₀ * r := by
          rw [hr_eq]
          field_simp [hα₀.ne', hrt_pos.ne']
  have h1_le_r : 1 / Real.sqrt ((k : ℝ) + 1) ≤ r := by
    dsimp only [r]
    have : 0 ≤ Real.log ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1) :=
      div_nonneg (Real.log_nonneg (by linarith)) hrt_pos.le
    linarith
  have hD_inv : D0 * (smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1))⁻¹ ≤ (D0 / α₀) * r := by
    have hD0_nn : 0 ≤ D0 := sq_nonneg _
    have hm := mul_le_mul_of_nonneg_left hinv_S hD0_nn
    have hL : D0 * (α₀ * Real.sqrt ((k : ℝ) + 1))⁻¹ =
        (D0 / α₀) * (1 / Real.sqrt ((k : ℝ) + 1)) := by
      field_simp [hα₀.ne', hrt_pos.ne']
    have hr_mul : (D0 / α₀) * (1 / Real.sqrt ((k : ℝ) + 1)) ≤ (D0 / α₀) * r :=
      mul_le_mul_of_nonneg_left h1_le_r (div_nonneg hD0_nn hα₀.le)
    linarith
  have hconv_nn : 0 ≤ smbaConvConst c B_h M_h L_max β * B_f ^ 2 :=
    mul_nonneg (smbaConvConst_nonneg hr.pos_c.le hβ0.le hβ1.le) (sq_nonneg _)
  have hhat_nn : 0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β :=
    smbaHatConst_nonneg hr.pos_c.le hβ0.le hβ1.le
  refine ⟨?_, ?_⟩
  · have hD1 : D0 / (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) ≤
        (D0 / (2 * α₀)) * r := by
      have heq1 : D0 / (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) =
          (1 / 2 : ℝ) * (D0 * (smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1))⁻¹) := by ring
      have heq2 : (D0 / (2 * α₀)) * r = (1 / 2 : ℝ) * ((D0 / α₀) * r) := by ring
      linarith
    have hD2 : smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
        (smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
          (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1))) ≤
        (smbaConvConst c B_h M_h L_max β * B_f ^ 2 * α₀ / 2) * r := by
      have hsq_half : smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
          (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) ≤ (α₀ / 2) * r := by
        have hm := mul_le_mul_of_nonneg_left hratio_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have heq1 : smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
            (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) =
            (1 / 2 : ℝ) * (smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
              smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) := by ring
        have heq2 : (α₀ / 2) * r = (1 / 2 : ℝ) * (α₀ * r) := by ring
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsq_half hconv_nn
      linarith
    have hadd : D0 / (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) +
        smbaConvConst c B_h M_h L_max β * B_f ^ 2 *
          (smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
            (2 * smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1))) ≤ Copt * r := by
      dsimp only [Copt]
      linarith
    exact hthm.1.trans hadd
  · have hcoeff_nn : 0 ≤ 2 * α₀ * c * smbaBhSq B_h M_h L_max / (β * (1 - β)) :=
      div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα₀.le) hr.pos_c.le) hBh_pos.le)
        (mul_pos hβ0 (sub_pos.mpr hβ1)).le
    have hD1 : D0 / smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1) ≤ (D0 / α₀) * r := by
      simpa only [div_eq_mul_inv] using hD_inv
    have hD2 : smbaHatConst c B_h M_h L_max B_f B_f_bar β *
        (smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
          smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) ≤
        (smbaHatConst c B_h M_h L_max B_f B_f_bar β * α₀) * r := by
      have hmul := mul_le_mul_of_nonneg_left hratio_sq hhat_nn
      linarith
    have hsum : D0 / smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1) +
        smbaHatConst c B_h M_h L_max B_f B_f_bar β *
          (smbaWeightSqSum (smbaStepInvSqrtShift α₀) (k + 1) /
            smbaWeightSum (smbaStepInvSqrtShift α₀) (k + 1)) ≤
        (D0 / α₀ + smbaHatConst c B_h M_h L_max B_f B_f_bar β * α₀) * r := by
      linarith
    have hmul_c := mul_le_mul_of_nonneg_left hsum hcoeff_nn
    have hCfeas : Cfeas * r = (2 * α₀ * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
        ((D0 / α₀ + smbaHatConst c B_h M_h L_max B_f B_f_bar β * α₀) * r) := by
      dsimp only [Cfeas]
      ring
    exact hthm.2.trans (hmul_c.trans_eq hCfeas.symm)

/-- Asymptotic `O(1 / √(k + 1) + ln(k + 1) / √(k + 1))` optimality and feasibility convergence
rates for the shifted inverse square-root stepsize schedule. -/
theorem th_convex_case2SMBA_invSqrt_rate {Y X : Set E} {hneX : X.Nonempty}
    {hclX : IsClosed X} {hconvX : Convex ℝ X} (hneY : Y.Nonempty) (hclY : IsClosed Y)
    (hconvY : Convex ℝ Y) {f : E → ℝ} (hneXStar : (optSet X f).Nonempty) {gf : E → E}
    (hsF : IsStrongSubgradOn Y 0 f gf) {h : E → Ω → ℝ} {gh : E → Ω → E} {L : Ω → ℝ}
    {α₀ β : ℝ} (hα₀ : 0 < α₀) {x₀ : E} (hx₀ : x₀ ∈ Y) {ξ : ℕ → S → Ω} {P : Measure Ω}
    {μ : Measure S} (hξ : IsIIDSample ξ P μ) (hX : X = feasibleSet Y h)
    (hs : IsSmoothConstraint Y h gh L) (hh : ∀ η : Ω, ConvexOn ℝ Y (fun z ↦ h z η))
    {c : ℝ} (hr : IsLinearRegular Y X P h c) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hm_f : Measurable f) (hm_gf : Measurable gf) (hm_h : Measurable (Function.uncurry h))
    (hm_gh : Measurable (Function.uncurry gh)) (hm_L : Measurable L)
    {B_f_bar B_f B_h M_h L_max : ℝ}
    (hb : IsBoundedSMBA Y X hneX hclX hconvX hneY hclY hconvY gf h gh L
      (smbaStepInvSqrtShift α₀) β x₀ ξ B_f_bar B_f B_h M_h)
    (hL_max : ∀ η : Ω, L η ≤ L_max) (hBh_pos : 0 < smbaBhSq B_h M_h L_max) :
    (fun k : ℕ ↦ max (∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepInvSqrtShift α₀) β (smbaStepInvSqrtShift α₀) x₀ (fun t ↦ ξ t s) k) -
        optVal X f) ∂μ) 0)
      =O[atTop] (fun k : ℕ ↦
        1 / Real.sqrt ((k : ℝ) + 1) + Real.log ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1)) ∧
    (fun k : ℕ ↦ ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepInvSqrtShift α₀) β (smbaStepInvSqrtShift α₀) x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ)
      =O[atTop] (fun k : ℕ ↦
        1 / Real.sqrt ((k : ℝ) + 1) + Real.log ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1)) := by
  have hexp := fun k ↦ th_convex_case2SMBA_invSqrt_explicit hneY hclY hconvY hneXStar hsF hα₀ hx₀
    hξ hX hs hh hr hβ0 hβ1 hm_f hm_gf hm_h hm_gh hm_L hb hL_max hBh_pos k
  let rate : ℕ → ℝ := fun k ↦
    1 / Real.sqrt ((k : ℝ) + 1) + Real.log ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 1)
  have hrate_nn : ∀ k : ℕ, 0 ≤ rate k := fun k ↦ by
    have hlog : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
    exact add_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      (div_nonneg hlog (Real.sqrt_nonneg _))
  have hr_shift : ∀ k ≥ 1, rate (k - 1) ≤ Real.sqrt 2 * rate k := fun k hk ↦ by
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1 : (((k - 1 : ℕ) : ℝ) + 1) = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have hlog : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_le_log hk_pos (by linarith)
    have hnum_nn : 0 ≤ 1 + Real.log ((k : ℝ) + 1) := by
      have : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
      linarith
    have hdiv1 := inv_sqrt_le_sqrt_two_mul_inv_sqrt_succ hk
    have hrk_minus : rate (k - 1) = (1 + Real.log (k : ℝ)) / Real.sqrt (k : ℝ) := by
      dsimp only [rate]
      rw [hk1]
      ring
    have hrk : rate k = (1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1) := by
      dsimp only [rate]
      ring
    rw [hrk_minus, hrk]
    calc
      (1 + Real.log (k : ℝ)) / Real.sqrt (k : ℝ)
        ≤ (1 + Real.log ((k : ℝ) + 1)) * (1 / Real.sqrt (k : ℝ)) := by
          rw [div_eq_mul_one_div]
          exact mul_le_mul_of_nonneg_right (by linarith) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
      _ ≤ (1 + Real.log ((k : ℝ) + 1)) * (Real.sqrt 2 / Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hdiv1 hnum_nn
      _ = Real.sqrt 2 * ((1 + Real.log ((k : ℝ) + 1)) / Real.sqrt ((k : ℝ) + 1)) := by ring
  set D0 := ‖x₀ - hilbertProj (optSet X f) hneXStar (isClosed_optSet_feasible hclX
    (hX ▸ feasibleSet_subset_left Y h) hsF hneXStar)
    (convex_optSet_feasible hconvY hconvX (hX ▸ feasibleSet_subset_left Y h) hsF) x₀‖ ^ 2
  set C₁ := D0 / (2 * α₀) + smbaConvConst c B_h M_h L_max β * B_f ^ 2 * α₀ / 2
  set C₂ := (2 * α₀ * c * smbaBhSq B_h M_h L_max / (β * (1 - β))) *
      (D0 / α₀ + smbaHatConst c B_h M_h L_max B_f B_f_bar β * α₀)
  have hC₁ : 0 ≤ C₁ := by
    have hD0 : 0 ≤ D0 := sq_nonneg _
    have hc : 0 ≤ smbaConvConst c B_h M_h L_max β := smbaConvConst_nonneg hr.pos_c.le hβ0.le hβ1.le
    dsimp only [C₁]
    positivity
  have hC₂ : 0 ≤ C₂ := by
    have hD0 : 0 ≤ D0 := sq_nonneg _
    have hc : 0 ≤ smbaHatConst c B_h M_h L_max B_f B_f_bar β :=
      smbaHatConst_nonneg hr.pos_c.le hβ0.le hβ1.le
    have h1mb : 0 ≤ 1 - β := (sub_pos.mpr hβ1).le
    have hpos_c : 0 ≤ c := hr.pos_c.le
    have hbh : 0 ≤ smbaBhSq B_h M_h L_max := hBh_pos.le
    dsimp only [C₂]
    positivity
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨Real.sqrt 2 * C₁, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩,
    Asymptotics.isBigO_iff.mpr ⟨Real.sqrt 2 * C₂, eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩⟩⟩
  · have hbound := (hexp (k - 1)).1
    rw [Nat.sub_add_cancel hk] at hbound
    change _ ≤ C₁ * rate (k - 1) at hbound
    have hupper : max (∫ s, (f (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepInvSqrtShift α₀) β (smbaStepInvSqrtShift α₀) x₀ (fun t ↦ ξ t s) k) -
        optVal X f) ∂μ) 0 ≤ Real.sqrt 2 * C₁ * rate k :=
      max_le (hbound.trans ((mul_le_mul_of_nonneg_left (hr_shift k hk) hC₁).trans_eq (by ring)))
        (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hC₁) (hrate_nn k))
    rw [Real.norm_of_nonneg (le_max_right _ _), Real.norm_of_nonneg (hrate_nn k)]
    exact hupper
  · have hbound := (hexp (k - 1)).2
    rw [Nat.sub_add_cancel hk] at hbound
    change _ ≤ C₂ * rate (k - 1) at hbound
    have hdist_nn : 0 ≤ ∫ s, Metric.infDist (smbaWeightedAvgX Y hneY hclY hconvY gf h gh L
        (smbaStepInvSqrtShift α₀) β (smbaStepInvSqrtShift α₀) x₀ (fun t ↦ ξ t s) k) X ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hdist_nn, Real.norm_of_nonneg (hrate_nn k)]
    exact hbound.trans ((mul_le_mul_of_nonneg_left (hr_shift k hk) hC₂).trans_eq (by ring))

end InvSqrtSchedule

end Papers.arxiv_2402_15016

end
