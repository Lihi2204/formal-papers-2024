module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenia Franco, Juan J. L. Velázquez, "A
   stochastic version of the Hopfield-Ninio kinetic proofreading model", arXiv:2405.10580,
   https://arxiv.org/abs/2405.10580v1, DOI: https://doi.org/10.1137/24m1664861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Probability.Distributions.Gamma

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Single-Trial Kinetic Proofreading ODEs, Erlang Response Time, and Delay Comparison

This module formalizes the constant-rate single-trial ODE theory, conditional response-time
distribution, and delay-model comparison of the stochastic Hopfield-Ninio kinetic proofreading
(KPR) model from Franco and Velázquez (`arXiv:2405.10580`, DOI `10.1137/24m1664861`):

1. Constant-rate single-trial KPR ODE system, its explicit solution and uniqueness, and the
   resulting single-trial, multi-trial, and multi-ligand response probabilities.
2. Conditional single-trial response-time density, identified with the Erlang distribution, and
   its integrability, normalization, and mean.
3. Single-trial large-`N` asymptotics and comparison against a two-state delay model for both
   single-trial and large-`M` regimes.

## Main declarations

* `Papers.arxiv_2405_10580.constantRateKprState`,
  `Papers.arxiv_2405_10580.constantRateKprResponse`,
  `Papers.arxiv_2405_10580.IsConstantRateKprOdeSol`: constant-rate KPR ODE system, explicit
  solution (`isConstantRateKprOdeSol_constantRateKpr`), and uniqueness
  (`constantRateKpr_eq_of_isConstantRateKprOdeSol`).
* `Papers.arxiv_2405_10580.singleTrialProb`, `Papers.arxiv_2405_10580.multiTrialProb`,
  `Papers.arxiv_2405_10580.multiLigandProb`: constant-rate response probabilities and basic API.
* `Papers.arxiv_2405_10580.integral_Ioi_constantRateKprState_last_eq_singleTrialProb`,
  `Papers.arxiv_2405_10580.integral_Ioi_of_isConstantRateKprOdeSol`,
  `Papers.arxiv_2405_10580.tendsto_constantRateKprResponse_eq_singleTrialProb`,
  `Papers.arxiv_2405_10580.tendsto_of_isConstantRateKprOdeSol`: computation of the single-trial
  response probability from the KPR ODE.
* `Papers.arxiv_2405_10580.erlangPDF`, `Papers.arxiv_2405_10580.condResponseDensity`: Erlang
  density identification, integrability, normalization, and mean of the conditional response time.
* `Papers.arxiv_2405_10580.tendsto_singleTrialProb_mul_self`: single-trial `N → ∞` limit.
* `Papers.arxiv_2405_10580.IsDelayOdeSol`, `Papers.arxiv_2405_10580.delayStateOne`,
  `Papers.arxiv_2405_10580.delayStateTwo`, `Papers.arxiv_2405_10580.delayProb`,
  `Papers.arxiv_2405_10580.delayMultiProb`, `Papers.arxiv_2405_10580.delayCriticalTime`:
  delay model ODE solution, uniqueness, response probability, and large-`N`/`M` asymptotics.

## Source correspondence

Compiled source: `arXiv:2405.10580` (`main.tex`):
* `\label{lem:solution ODE}`: `isConstantRateKprOdeSol_constantRateKpr`,
  `constantRateKpr_eq_of_isConstantRateKprOdeSol`.
* Unlabelled proposition following `\label{lem:solution ODE}`:
  `integral_Ioi_constantRateKprState_last_eq_singleTrialProb`,
  `integral_Ioi_of_isConstantRateKprOdeSol`,
  `tendsto_constantRateKprResponse_eq_singleTrialProb`,
  `tendsto_of_isConstantRateKprOdeSol`.
* `\label{lem:KPR time}`: `condResponseDensity_eq_erlangPDF`,
  `integral_Ioi_condResponseDensity`, `integral_Ioi_mul_condResponseDensity`.
* `\label{prop: M=1}`: `tendsto_singleTrialProb_mul_self`.
* `\label{prob delay}`: `isDelayOdeSol_delayState`, `delayState_eq_of_isDelayOdeSol`,
  `tendsto_delayStateTwo_eq_delayProb`, `not_integrableOn_delayStateTwo_and_integral_ne`.
* `\label{prop: M=1 delay}`: `tendsto_delayProb_mul_self`.
* `\label{prop: M large delay}`: `tendsto_delayCriticalTime_of_div_tendsto_one`,
  `tendsto_delayMultiProb_of_div_tendsto_one`, `prop_delay_large_literal_counterexample`,
  `tendsto_delayCriticalTime_of_div_exp_tendsto_one`,
  `tendsto_delayMultiProb_of_log_div_tendsto`,
  `tendsto_delayCriticalTime_mul_sub_one`, `tendsto_delayMultiProb_of_tendsto_atTop`.

## Formalization Notes

* In `\label{prob delay}`, the source writes `∫_0^∞ n_2(t) dt` instead of
  `lim_{t → ∞} n_2(t) = ∫_0^∞ n_2'(t) dt = ∫_0^∞ (1/N) n_1(t) dt`. Because `n_2` increases to
  the strictly positive limit `τ / (τ + N)`, it is not integrable on `(0, ∞)`; see
  `not_integrableOn_delayStateTwo_and_integral_ne`.
* In `\label{prop: M large delay}`, the logarithmic hypothesis `log(M_N) / N → b > 0` does not
  pin down the multiplicative constant of `M_N / exp(b * N)`, so
  `(exp(b * N) - 1) * delayCriticalTime N (M_N) / N` need not converge to `1`; see
  `prop_delay_large_literal_counterexample`. The sharpened statements
  `tendsto_delayCriticalTime_of_div_exp_tendsto_one` and
  `tendsto_delayMultiProb_of_tendsto_atTop` hold under `M_N / exp(b * N) → 1` and `M_N → ∞`
  respectively.
-/

@[expose] public section

namespace Papers.arxiv_2405_10580

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Topology

/-! ### Private ODE and calculus helpers -/

private lemma hasDerivAt_exp_neg_mul (a t : ℝ) :
    HasDerivAt (fun s ↦ Real.exp (-(a * s))) (-a * Real.exp (-(a * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -(a * s)) (-a) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (-a) * s) (-a) t := by
      simpa using (hasDerivAt_id t).const_mul (-a)
    convert h1 using 1; ext s; ring
  convert hlin.exp using 1; ring

private lemma eq_zero_of_hasDerivAt_linear {a : ℝ} {f : ℝ → ℝ}
    (hf0 : f 0 = 0) (hderiv : ∀ t, HasDerivAt f (-a * f t) t) : ∀ t, f t = 0 := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (a * t) * f t
  have hg_deriv : ∀ t, HasDerivAt g 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (a * s)) (Real.exp (a * t) * a) t := by
      simpa using ((hasDerivAt_id t).const_mul a).exp
    convert h1.mul (hderiv t) using 1; ring
  have hg_const : ∀ t, g t = g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  intro t
  have hgt : Real.exp (a * t) * f t = 0 := by simpa [g, hf0] using hg_const t
  exact (mul_eq_zero.mp hgt).resolve_left (Real.exp_ne_zero _)

private lemma eq_of_hasDerivAt_same {f g f' : ℝ → ℝ} (h0 : f 0 = g 0)
    (hf : ∀ t, HasDerivAt f (f' t) t) (hg : ∀ t, HasDerivAt g (f' t) t) : ∀ t, f t = g t := by
  have hsub : ∀ t, HasDerivAt (fun s ↦ f s - g s) 0 t := fun t ↦ by
    have h := (hf t).sub (hg t)
    rw [sub_self] at h
    exact h
  have hconst : ∀ t, f t - g t = f 0 - g 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hsub s).differentiableAt)
      (fun s ↦ (hsub s).deriv) t 0
  intro t; linarith [hconst t]

private lemma eq_of_hasDerivAt_linear_same {a : ℝ} {f g h : ℝ → ℝ} (h0 : f 0 = g 0)
    (hf : ∀ t, HasDerivAt f (h t - a * f t) t) (hg : ∀ t, HasDerivAt g (h t - a * g t) t) :
    ∀ t, f t = g t := by
  have hdiff : ∀ t, f t - g t = 0 :=
    eq_zero_of_hasDerivAt_linear (a := a) (f := fun t ↦ f t - g t) (by linarith) fun t ↦ by
      convert (hf t).sub (hg t) using 1; ring
  intro t; linarith [hdiff t]

private lemma tendsto_one_add_div_mul_pow_exp {a : ℝ} {u : ℕ → ℝ} {v : ℕ → ℕ}
    (hv : Tendsto (fun n ↦ (v n : ℝ)) atTop atTop)
    (hu : Tendsto (fun n ↦ (v n : ℝ) * u n) atTop (𝓝 a)) :
    Tendsto (fun n ↦ (1 + u n) ^ (v n)) atTop (𝓝 (Real.exp a)) := by
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have hprod := (tendsto_inv_atTop_zero.comp hv).mul hu
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with n hn
    dsimp only [Function.comp_apply, Pi.mul_apply]
    field_simp [hn.ne']
  have hlog : Tendsto (fun n ↦ (v n : ℝ) * Real.log (1 + u n)) atTop (𝓝 a) := by
    have hdlog : HasDerivAt (fun x ↦ Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add 1
      simpa using h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hslope : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
      refine hdlog.tendsto_slope_zero.congr fun x ↦ ?_
      simp only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul]
      ring
    have hratio : Tendsto (fun n ↦ if u n = 0 then (1 : ℝ) else Real.log (1 + u n) / u n)
        atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds] at hslope ⊢
      intro ε hε
      have hmem : {x : ℝ | dist (Real.log (1 + x) / x) 1 < ε} ∈ 𝓝[≠] (0 : ℝ) := hslope ε hε
      rcases Metric.mem_nhdsWithin_iff.mp hmem with ⟨δ, hδ, hsub⟩
      filter_upwards [(Metric.tendsto_nhds.mp hu0) δ hδ] with n hn
      by_cases h0 : u n = 0
      · simp [h0, hε]
      · simp only [h0, ↓reduceIte]
        exact hsub ⟨hn, h0⟩
    have hmul := hu.mul hratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards with n
    by_cases h0 : u n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]; field_simp [h0]
  have hexp : Tendsto (fun n ↦ Real.exp ((v n : ℝ) * Real.log (1 + u n)))
      atTop (𝓝 (Real.exp a)) :=
    Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [hu0.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with n hn
  have hpos : 0 < 1 + u n := by linarith
  rw [← Real.log_pow, Real.exp_log (pow_pos hpos _)]

/-! ### Section 1: Constant-rate single-trial KPR ODE & response probability -/

/-- State probability `n_{k+1}(t) = t^k / k! * exp(-t * (1 + τ) / τ)` of reaching
phosphorylation state `k + 1` (0-indexed by `k`) in the constant-rate KPR model. -/
noncomputable def constantRateKprState (τ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  t ^ k / (k.factorial : ℝ) * Real.exp (-(t * ((1 + τ) / τ)))

theorem constantRateKprState_def (τ : ℝ) (k : ℕ) (t : ℝ) :
    constantRateKprState τ k t =
      t ^ k / (k.factorial : ℝ) * Real.exp (-(t * ((1 + τ) / τ))) := rfl

@[simp, grind =]
theorem constantRateKprState_zero_step (τ t : ℝ) :
    constantRateKprState τ 0 t = Real.exp (-(t * ((1 + τ) / τ))) := by
  simp [constantRateKprState_def]

@[simp, grind =]
theorem constantRateKprState_at_zero (τ : ℝ) (k : ℕ) :
    constantRateKprState τ k 0 = if k = 0 then 1 else 0 := by
  cases k <;> simp [constantRateKprState_def]

theorem constantRateKprState_nonneg {τ : ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ constantRateKprState τ k t := by
  rw [constantRateKprState_def]; positivity

theorem continuous_constantRateKprState (τ : ℝ) (k : ℕ) :
    Continuous (constantRateKprState τ k) := by
  unfold constantRateKprState; fun_prop

/-- Cumulative response probability `R(t) = ∫_0^t n_N(s) ds` for the constant-rate KPR model. -/
noncomputable def constantRateKprResponse (N : ℕ) (τ t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, constantRateKprState τ (N - 1) s

theorem constantRateKprResponse_def (N : ℕ) (τ t : ℝ) :
    constantRateKprResponse N τ t = ∫ s in (0 : ℝ)..t, constantRateKprState τ (N - 1) s := rfl

@[simp, grind =]
theorem constantRateKprResponse_zero (N : ℕ) (τ : ℝ) :
    constantRateKprResponse N τ 0 = 0 := by
  simp [constantRateKprResponse_def]

/-- Predicate characterizing solutions `(n, R)` of the rescaled constant-rate KPR ODE system
with `N ≥ 1` phosphorylation states and unbinding time `τ`. -/
def IsConstantRateKprOdeSol (N : ℕ) (hN : 1 ≤ N) (τ : ℝ) (n : ℝ → Fin N → ℝ)
    (R : ℝ → ℝ) : Prop :=
  (n 0 = Pi.single ⟨0, hN⟩ 1) ∧
  (R 0 = 0) ∧
  (∀ t, HasDerivAt (fun s ↦ n s ⟨0, hN⟩) (-((1 + τ) / τ) * n t ⟨0, hN⟩) t) ∧
  (∀ t (k : Fin N), 0 < k.1 →
    HasDerivAt (fun s ↦ n s k)
      (n t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ -
        ((1 + τ) / τ) * n t k) t) ∧
  (∀ t, HasDerivAt R (n t ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) t)

theorem isConstantRateKprOdeSol_iff (N : ℕ) (hN : 1 ≤ N) (τ : ℝ) (n : ℝ → Fin N → ℝ)
    (R : ℝ → ℝ) :
    IsConstantRateKprOdeSol N hN τ n R ↔
      (n 0 = Pi.single ⟨0, hN⟩ 1) ∧
      (R 0 = 0) ∧
      (∀ t, HasDerivAt (fun s ↦ n s ⟨0, hN⟩) (-((1 + τ) / τ) * n t ⟨0, hN⟩) t) ∧
      (∀ t (k : Fin N), 0 < k.1 →
        HasDerivAt (fun s ↦ n s k)
          (n t ⟨k.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ -
            ((1 + τ) / τ) * n t k) t) ∧
      (∀ t, HasDerivAt R (n t ⟨N - 1, Nat.sub_lt hN Nat.zero_lt_one⟩) t) := Iff.rfl

/-- Explicit solution of the rescaled constant-rate KPR ODE system. -/
theorem isConstantRateKprOdeSol_constantRateKpr {N : ℕ} (hN : 1 ≤ N) (τ : ℝ) :
    IsConstantRateKprOdeSol N hN τ (fun t k ↦ constantRateKprState τ k.1 t)
      (constantRateKprResponse N τ) := by
  refine ⟨?_, constantRateKprResponse_zero N τ, ?_, ?_, ?_⟩
  · ext k
    dsimp only
    rw [constantRateKprState_at_zero]
    by_cases hk : k = ⟨0, hN⟩
    · subst hk; simp
    · have hk0 : k.1 ≠ 0 := fun h ↦ hk (Fin.ext h)
      simp [hk, hk0]
  · intro t
    have hfun : (fun s ↦ constantRateKprState τ 0 s) =
        fun s ↦ Real.exp (-(((1 + τ) / τ) * s)) := by
      ext s; rw [constantRateKprState_zero_step]; congr 1; ring
    change HasDerivAt (fun s ↦ constantRateKprState τ 0 s) _ t
    rw [hfun]
    convert hasDerivAt_exp_neg_mul ((1 + τ) / τ) t using 1
    dsimp only
    rw [constantRateKprState_zero_step]; congr 2; ring
  · intro t k hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / ((m + 1).factorial : ℝ))
        (t ^ m / (m.factorial : ℝ)) t := by
      convert (hasDerivAt_pow (m + 1) t).div_const (((m + 1).factorial : ℝ)) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hm1, hmf]
    have hexp := hasDerivAt_exp_neg_mul ((1 + τ) / τ) t
    have hfun : (fun s ↦ constantRateKprState τ k.1 s) =
        fun s ↦ s ^ (m + 1) / ((m + 1).factorial : ℝ) * Real.exp (-(((1 + τ) / τ) * s)) := by
      ext s; rw [constantRateKprState_def, hm]; congr 2; ring
    change HasDerivAt (fun s ↦ constantRateKprState τ k.1 s) _ t
    rw [hfun]
    convert hpow.mul hexp using 1
    dsimp only
    simp only [constantRateKprState_def, hm, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have harg : -(t * ((1 + τ) / τ)) = -(((1 + τ) / τ) * t) := by ring
    rw [harg]; ring
  · intro t
    have hcont := continuous_constantRateKprState τ (N - 1)
    exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
      hcont.stronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt

/-- Uniqueness of solutions to the rescaled constant-rate KPR ODE system: every solution agrees
pointwise on `ℝ` with `constantRateKprState` and `constantRateKprResponse`. -/
theorem constantRateKpr_eq_of_isConstantRateKprOdeSol {N : ℕ} (hN : 1 ≤ N) {τ : ℝ}
    {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ} (hsol : IsConstantRateKprOdeSol N hN τ n R) :
    (∀ t (k : Fin N), n t k = constantRateKprState τ k.1 t) ∧
      (∀ t, R t = constantRateKprResponse N τ t) := by
  have href := isConstantRateKprOdeSol_constantRateKpr hN τ
  have hstate : ∀ (j : ℕ) (hj : j < N) (t : ℝ),
      n t ⟨j, hj⟩ = constantRateKprState τ j t := by
    intro j
    induction j with
    | zero =>
      intro hj t
      have h0 : n 0 ⟨0, hj⟩ = constantRateKprState τ 0 0 := by
        simpa using congr_fun hsol.1 ⟨0, hj⟩
      exact eq_of_hasDerivAt_linear_same (a := (1 + τ) / τ) (f := fun s ↦ n s ⟨0, hj⟩)
        (g := constantRateKprState τ 0) (h := fun _ ↦ 0) h0
        (fun s ↦ by convert hsol.2.2.1 s using 1; ring)
        (fun s ↦ by convert href.2.2.1 s using 1; ring) t
    | succ j ih =>
      intro hj t
      have hj' : j < N := Nat.lt_of_succ_lt hj
      have h0 : n 0 ⟨j + 1, hj⟩ = constantRateKprState τ (j + 1) 0 := by
        have hne : (⟨j + 1, hj⟩ : Fin N) ≠ ⟨0, hN⟩ := fun h ↦ by
          have := congr_arg Fin.val h; exact Nat.succ_ne_zero j this
        simpa [hne] using congr_fun hsol.1 ⟨j + 1, hj⟩
      refine eq_of_hasDerivAt_linear_same (a := (1 + τ) / τ) (f := fun s ↦ n s ⟨j + 1, hj⟩)
        (g := constantRateKprState τ (j + 1)) (h := fun s ↦ constantRateKprState τ j s) h0 ?_ ?_ t
      · intro s
        have hprev : n s ⟨j, hj'⟩ = constantRateKprState τ j s := ih hj' s
        simpa [hprev] using hsol.2.2.2.1 s ⟨j + 1, hj⟩ (Nat.succ_pos j)
      · intro s; simpa using href.2.2.2.1 s ⟨j + 1, hj⟩ (Nat.succ_pos j)
  refine ⟨fun t k ↦ hstate k.1 k.2 t, ?_⟩
  refine eq_of_hasDerivAt_same (by rw [hsol.2.1, href.2.1]) ?_ href.2.2.2.2
  intro s
  have hlast := hstate (N - 1) (Nat.sub_lt hN Nat.zero_lt_one) s
  simpa [hlast] using hsol.2.2.2.2 s

/-- Single-trial response probability `p(τ) = (τ / (1 + τ)) ^ N` in the constant-rate KPR model. -/
noncomputable def singleTrialProb (τ : ℝ) (N : ℕ) : ℝ :=
  (τ / (1 + τ)) ^ N

theorem singleTrialProb_def (τ : ℝ) (N : ℕ) :
    singleTrialProb τ N = (τ / (1 + τ)) ^ N := rfl

@[simp, grind =]
theorem singleTrialProb_zero_steps (τ : ℝ) : singleTrialProb τ 0 = 1 := by
  simp [singleTrialProb_def]

@[simp, grind =]
theorem singleTrialProb_zero_time {N : ℕ} (hN : 1 ≤ N) : singleTrialProb 0 N = 0 := by
  rw [singleTrialProb_def, zero_div, zero_pow (Nat.ne_of_gt hN)]

theorem singleTrialProb_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) : 0 ≤ singleTrialProb τ N := by
  rw [singleTrialProb_def]; positivity

theorem singleTrialProb_pos {τ : ℝ} (hτ : 0 < τ) (N : ℕ) : 0 < singleTrialProb τ N := by
  rw [singleTrialProb_def]; positivity

theorem singleTrialProb_lt_one {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 1 ≤ N) :
    singleTrialProb τ N < 1 := by
  rw [singleTrialProb_def]
  have hlt : τ / (1 + τ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  exact pow_lt_one₀ (by positivity) hlt (Nat.ne_of_gt hN)

theorem singleTrialProb_le_one {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) : singleTrialProb τ N ≤ 1 := by
  cases N with
  | zero => simp
  | succ m => exact (singleTrialProb_lt_one hτ (Nat.succ_pos m)).le

/-- Strict monotonicity of `τ ↦ singleTrialProb τ N` on `[0, ∞)` for `N ≥ 1`. -/
theorem strictMonoOn_singleTrialProb {N : ℕ} (hN : 1 ≤ N) :
    StrictMonoOn (fun τ ↦ singleTrialProb τ N) (Set.Ici 0) := by
  intro τ₁ hτ₁ τ₂ hτ₂ hlt
  have hτ₁' : 0 ≤ τ₁ := hτ₁
  have hτ₂' : 0 ≤ τ₂ := hτ₂
  simp only [singleTrialProb_def]
  have hbase : τ₁ / (1 + τ₁) < τ₂ / (1 + τ₂) := by
    rw [div_lt_div_iff₀ (by linarith : 0 < 1 + τ₁) (by linarith : 0 < 1 + τ₂)]
    nlinarith
  exact pow_lt_pow_left₀ hbase (by positivity) (Nat.ne_of_gt hN)

/-- Limit of the single-trial probability as `τ → ∞` for fixed `N`. -/
theorem tendsto_singleTrialProb_atTop (N : ℕ) :
    Tendsto (fun τ ↦ singleTrialProb τ N) atTop (𝓝 1) := by
  have hbase : Tendsto (fun τ : ℝ ↦ τ / (1 + τ)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun τ : ℝ ↦ (1 + τ⁻¹)⁻¹) atTop (𝓝 ((1 + 0)⁻¹)) :=
      (tendsto_const_nhds.add tendsto_inv_atTop_zero).inv₀ (by norm_num)
    rw [add_zero, inv_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
    have h1τ : 1 + τ ≠ 0 := by linarith
    field_simp [hτ.ne', h1τ]; ring
  simpa [singleTrialProb_def] using hbase.pow N

/-- Multi-trial response probability `p_M(τ) = 1 - (1 - p(τ)) ^ M` for a single ligand with `M`
independent trials. -/
noncomputable def multiTrialProb (τ : ℝ) (N M : ℕ) : ℝ :=
  1 - (1 - singleTrialProb τ N) ^ M

theorem multiTrialProb_def (τ : ℝ) (N M : ℕ) :
    multiTrialProb τ N M = 1 - (1 - singleTrialProb τ N) ^ M := rfl

@[simp, grind =]
theorem multiTrialProb_zero_trials (τ : ℝ) (N : ℕ) : multiTrialProb τ N 0 = 0 := by
  simp [multiTrialProb_def]

@[simp, grind =]
theorem multiTrialProb_one_trial (τ : ℝ) (N : ℕ) :
    multiTrialProb τ N 1 = singleTrialProb τ N := by
  simp [multiTrialProb_def]

theorem multiTrialProb_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) : 0 ≤ multiTrialProb τ N M := by
  rw [multiTrialProb_def]
  have hle : 1 - singleTrialProb τ N ≤ 1 := by linarith [singleTrialProb_nonneg hτ N]
  have hnn : 0 ≤ 1 - singleTrialProb τ N := by linarith [singleTrialProb_le_one hτ N]
  linarith [pow_le_one₀ hnn hle (n := M)]

theorem multiTrialProb_le_one {τ : ℝ} (hτ : 0 ≤ τ) (N M : ℕ) : multiTrialProb τ N M ≤ 1 := by
  rw [multiTrialProb_def]
  have hnn : 0 ≤ 1 - singleTrialProb τ N := by linarith [singleTrialProb_le_one hτ N]
  linarith [pow_nonneg hnn M]

/-- Multi-ligand response probability `p_{M,L}(τ) = 1 - (1 - p(τ)) ^ (M * L)` for `L` independent
ligands each making `M` trials. -/
noncomputable def multiLigandProb (τ : ℝ) (N M L : ℕ) : ℝ :=
  1 - (1 - singleTrialProb τ N) ^ (M * L)

theorem multiLigandProb_def (τ : ℝ) (N M L : ℕ) :
    multiLigandProb τ N M L = 1 - (1 - singleTrialProb τ N) ^ (M * L) := rfl

@[simp, grind =]
theorem multiLigandProb_eq_multiTrialProb (τ : ℝ) (N M L : ℕ) :
    multiLigandProb τ N M L = multiTrialProb τ N (M * L) := rfl

theorem multiLigandProb_one_ligand (τ : ℝ) (N M : ℕ) :
    multiLigandProb τ N M 1 = multiTrialProb τ N M := by
  simp [multiTrialProb_def]

/-- Relation between the terminal state `n_N(t)` and the Gamma/Erlang density
`gammaPDFReal N ((1 + τ) / τ) t` for `0 ≤ t`. -/
theorem constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal {N : ℕ} (hN : 1 ≤ N)
    {τ t : ℝ} (hτ : 0 < τ) (ht : 0 ≤ t) :
    constantRateKprState τ (N - 1) t =
      singleTrialProb τ N * gammaPDFReal N ((1 + τ) / τ) t := by
  rw [TauCeti.Probability.gammaPDFReal_nat_eq hN ht, constantRateKprState_def, singleTrialProb_def]
  have h1τ : 1 + τ ≠ 0 := by linarith
  have hpow : (τ / (1 + τ)) ^ N * ((1 + τ) / τ) ^ N = 1 := by
    rw [← mul_pow]
    have hmul : τ / (1 + τ) * ((1 + τ) / τ) = 1 := by field_simp [hτ.ne', h1τ]
    rw [hmul, one_pow]
  have hexp : -(t * ((1 + τ) / τ)) = -((1 + τ) / τ * t) := by ring
  rw [hexp]
  calc
    t ^ (N - 1) / ((N - 1).factorial : ℝ) * Real.exp (-((1 + τ) / τ * t))
        = ((τ / (1 + τ)) ^ N * ((1 + τ) / τ) ^ N) *
            (t ^ (N - 1) / ((N - 1).factorial : ℝ) * Real.exp (-((1 + τ) / τ * t))) := by
          rw [hpow, one_mul]
    _ = (τ / (1 + τ)) ^ N *
          (((1 + τ) / τ) ^ N / ((N - 1).factorial : ℝ) * t ^ (N - 1) *
            Real.exp (-((1 + τ) / τ * t))) := by ring

/-- Integrability of the terminal state `n_N(t)` on `(0, ∞)` for `N ≥ 1` and `τ > 0`. -/
theorem integrableOn_Ioi_constantRateKprState_last {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (constantRateKprState τ (N - 1)) (Set.Ioi 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrate : 0 < (1 + τ) / τ := by positivity
  have hgam : IntegrableOn (fun t ↦ singleTrialProb τ N * gammaPDFReal N ((1 + τ) / τ) t)
      (Set.Ioi 0) :=
    ((TauCeti.Probability.integrable_gammaPDFReal hNpos hrate).const_mul _).integrableOn
  refine hgam.congr_fun ?_ measurableSet_Ioi
  intro t ht
  exact (constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal hN hτ ht.le).symm

/-- Single-trial response probability via improper integral of `n_N(t)` over `(0, ∞)`. -/
theorem integral_Ioi_constantRateKprState_last_eq_singleTrialProb {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), constantRateKprState τ (N - 1) t = singleTrialProb τ N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrate : 0 < (1 + τ) / τ := by positivity
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), constantRateKprState τ (N - 1) t =
      ∫ t in Set.Ioi (0 : ℝ), singleTrialProb τ N * gammaPDFReal N ((1 + τ) / τ) t :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal hN hτ ht.le
  have hgam_one : ∫ t in Set.Ioi (0 : ℝ), gammaPDFReal N ((1 + τ) / τ) t = 1 := by
    have h1 := TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hNpos hrate
      (fun _ : ℝ ↦ (1 : ℝ))
    have : IsProbabilityMeasure (gammaMeasure N ((1 + τ) / τ)) :=
      isProbabilityMeasure_gammaMeasure hNpos hrate
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
    rw [setIntegral_congr_fun measurableSet_Ioi fun t ht ↦
      TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
    exact h1.symm
  rw [hcongr, integral_const_mul, hgam_one, mul_one]

/-- Unlabelled proposition in Section 2 (`main.tex:577-581`): for any solution `(n, R)` of the
rescaled constant-rate KPR ODE system with `N ≥ 1` and `τ > 0`, the improper integral of the
terminal state `n_N(t)` over `(0, ∞)` equals `singleTrialProb τ N`. -/
theorem integral_Ioi_of_isConstantRateKprOdeSol {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ} (hsol : IsConstantRateKprOdeSol N hN τ n R) :
    (∫ t in Set.Ioi (0 : ℝ), n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) = singleTrialProb τ N := by
  have hn : (fun t ↦ n t ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) =
      constantRateKprState τ (N - 1) :=
    funext fun t ↦
      (constantRateKpr_eq_of_isConstantRateKprOdeSol hN hsol).1 t
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  rw [hn]
  exact integral_Ioi_constantRateKprState_last_eq_singleTrialProb hN hτ

/-- The cumulative response probability `R(t)` converges to `singleTrialProb τ N` as `t → ∞`. -/
theorem tendsto_constantRateKprResponse_eq_singleTrialProb {N : ℕ} (hN : 1 ≤ N)
    {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (constantRateKprResponse N τ) atTop (𝓝 (singleTrialProb τ N)) := by
  have hlim := intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_Ioi_constantRateKprState_last hN hτ) tendsto_id
  rw [integral_Ioi_constantRateKprState_last_eq_singleTrialProb hN hτ] at hlim
  exact hlim

/-- Companion limit for the unlabelled proposition in Section 2 (`main.tex:577-581`): for any
solution `(n, R)` of the rescaled constant-rate KPR ODE system with `N ≥ 1` and `τ > 0`, the
cumulative response `R(t)` converges to `singleTrialProb τ N` as `t → ∞`. -/
theorem tendsto_of_isConstantRateKprOdeSol {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {n : ℝ → Fin N → ℝ} {R : ℝ → ℝ} (hsol : IsConstantRateKprOdeSol N hN τ n R) :
    Tendsto R atTop (𝓝 (singleTrialProb τ N)) := by
  have hR : R = constantRateKprResponse N τ :=
    funext (constantRateKpr_eq_of_isConstantRateKprOdeSol hN hsol).2
  rw [hR]
  exact tendsto_constantRateKprResponse_eq_singleTrialProb hN hτ

/-! ### Section 2: Single-trial conditional response time (Erlang distribution) -/

/-- Erlang probability density function with shape `N` and rate `θ`. -/
noncomputable def erlangPDF (N : ℕ) (θ t : ℝ) : ℝ :=
  if 0 ≤ t then θ ^ N * t ^ (N - 1) * Real.exp (-(θ * t)) / ((N - 1).factorial : ℝ) else 0

theorem erlangPDF_def (N : ℕ) (θ t : ℝ) :
    erlangPDF N θ t =
      if 0 ≤ t then θ ^ N * t ^ (N - 1) * Real.exp (-(θ * t)) / ((N - 1).factorial : ℝ)
      else 0 := rfl

@[simp, grind =]
theorem erlangPDF_of_nonneg {N : ℕ} {θ t : ℝ} (ht : 0 ≤ t) :
    erlangPDF N θ t = θ ^ N * t ^ (N - 1) * Real.exp (-(θ * t)) / ((N - 1).factorial : ℝ) := by
  simp [erlangPDF_def, ht]

@[simp, grind =]
theorem erlangPDF_of_neg {N : ℕ} {θ t : ℝ} (ht : t < 0) : erlangPDF N θ t = 0 := by
  simp [erlangPDF_def, not_le.mpr ht]

/-- Identification of `erlangPDF N θ` with Mathlib's `gammaPDFReal N θ` for `N ≥ 1`. -/
theorem erlangPDF_eq_gammaPDFReal {N : ℕ} (hN : 1 ≤ N) (θ t : ℝ) :
    erlangPDF N θ t = gammaPDFReal N θ t := by
  by_cases ht : 0 ≤ t
  · rw [erlangPDF_of_nonneg ht, TauCeti.Probability.gammaPDFReal_nat_eq hN ht]; ring
  · rw [erlangPDF_of_neg (lt_of_not_ge ht), gammaPDFReal, ite_eq_right ht]

/-- Conditional single-trial response-time probability density `Ψ_R(t) = n_N(t) / p(τ)` on
`[0, ∞)`, extended by `0` on `(-∞, 0)`. -/
noncomputable def condResponseDensity (N : ℕ) (τ t : ℝ) : ℝ :=
  if 0 ≤ t then constantRateKprState τ (N - 1) t / singleTrialProb τ N else 0

theorem condResponseDensity_def (N : ℕ) (τ t : ℝ) :
    condResponseDensity N τ t =
      if 0 ≤ t then constantRateKprState τ (N - 1) t / singleTrialProb τ N else 0 := rfl

@[simp, grind =]
theorem condResponseDensity_of_nonneg {N : ℕ} {τ t : ℝ} (ht : 0 ≤ t) :
    condResponseDensity N τ t = constantRateKprState τ (N - 1) t / singleTrialProb τ N := by
  simp [condResponseDensity_def, ht]

@[simp, grind =]
theorem condResponseDensity_of_neg {N : ℕ} {τ t : ℝ} (ht : t < 0) :
    condResponseDensity N τ t = 0 := by
  simp [condResponseDensity_def, not_le.mpr ht]

/-- Conditional response-time density equals the Erlang density with parameters `N` and
`(1 + τ) / τ`. -/
theorem condResponseDensity_eq_erlangPDF {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) (t : ℝ) :
    condResponseDensity N τ t = erlangPDF N ((1 + τ) / τ) t := by
  by_cases ht : 0 ≤ t
  · rw [condResponseDensity_of_nonneg ht, erlangPDF_eq_gammaPDFReal hN,
      constantRateKprState_last_eq_singleTrialProb_mul_gammaPDFReal hN hτ ht,
      mul_div_cancel_left₀ _ (singleTrialProb_pos hτ N).ne']
  · rw [condResponseDensity_of_neg (lt_of_not_ge ht), erlangPDF_of_neg (lt_of_not_ge ht)]

/-- Integrability of the conditional response-time density on `(0, ∞)`. -/
theorem integrableOn_Ioi_condResponseDensity {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (condResponseDensity N τ) (Set.Ioi 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrate : 0 < (1 + τ) / τ := by positivity
  refine (TauCeti.Probability.integrable_gammaPDFReal hNpos hrate).integrableOn.congr_fun ?_
    measurableSet_Ioi
  intro t _
  rw [← erlangPDF_eq_gammaPDFReal hN, condResponseDensity_eq_erlangPDF hN hτ]

/-- Normalization of the conditional response-time density: `∫_0^∞ Ψ_R(t) dt = 1`. -/
theorem integral_Ioi_condResponseDensity {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), condResponseDensity N τ t = 1 := by
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), condResponseDensity N τ t =
      ∫ t in Set.Ioi (0 : ℝ), constantRateKprState τ (N - 1) t / singleTrialProb τ N :=
    setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ condResponseDensity_of_nonneg ht.le
  rw [hcongr, integral_div, integral_Ioi_constantRateKprState_last_eq_singleTrialProb hN hτ,
    div_self (singleTrialProb_pos hτ N).ne']

/-- Integrability of `t * Ψ_R(t)` on `(0, ∞)`. -/
theorem integrableOn_Ioi_mul_condResponseDensity {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    IntegrableOn (fun t ↦ t * condResponseDensity N τ t) (Set.Ioi 0) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrate : 0 < (1 + τ) / τ := by positivity
  have hpow := TauCeti.Probability.integrable_pow_gammaMeasure hNpos hrate 1
  rw [TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hNpos hrate] at hpow
  refine hpow.congr_fun ?_ measurableSet_Ioi
  intro t ht
  simp only [pow_one, smul_eq_mul]
  rw [condResponseDensity_eq_erlangPDF hN hτ, erlangPDF_eq_gammaPDFReal hN,
    TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
  ring

/-- Mean conditional response time: `∫_0^∞ t * Ψ_R(t) dt = N * τ / (1 + τ)`. -/
theorem integral_Ioi_mul_condResponseDensity {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    ∫ t in Set.Ioi (0 : ℝ), t * condResponseDensity N τ t = (N : ℝ) * τ / (1 + τ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrate : 0 < (1 + τ) / τ := by positivity
  have hmean := TauCeti.Probability.integral_id_gammaMeasure hNpos hrate
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hNpos hrate] at hmean
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), t * condResponseDensity N τ t =
      ∫ t in Set.Ioi (0 : ℝ),
        (((1 + τ) / τ) ^ (N : ℝ) / Real.Gamma N * t ^ ((N : ℝ) - 1) *
          Real.exp (-((1 + τ) / τ * t))) • t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    simp only [smul_eq_mul]
    rw [condResponseDensity_eq_erlangPDF hN hτ, erlangPDF_eq_gammaPDFReal hN,
      TauCeti.Probability.gammaPDFReal_of_nonneg ht.le]
    ring
  rw [hcongr, hmean]
  have h1τ : 1 + τ ≠ 0 := by linarith
  field_simp [hτ.ne', h1τ]

/-! ### Section 3: `M = 1` limit and Delay model comparison -/

/-- Single-trial KPR scaling limit: `p(x * N) → exp(-1 / x)` as `N → ∞` for `x > 0`. -/
theorem tendsto_singleTrialProb_mul_self {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ singleTrialProb (x * N) N) atTop (𝓝 (Real.exp (-x⁻¹))) := by
  have hinv := (Real.tendsto_one_add_div_pow_exp x⁻¹).inv₀ (Real.exp_ne_zero _)
  rw [← Real.exp_neg] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : 1 + x * (N : ℝ) ≠ 0 := by positivity
  rw [singleTrialProb_def, ← inv_pow]
  congr 1; field_simp [hx.ne', hN', h1]; ring

/-- First state `n₁(t)` of the two-state delay model. -/
noncomputable def delayStateOne (N : ℕ) (τ t : ℝ) : ℝ :=
  Real.exp (-(((N : ℝ) + τ) / (τ * N) * t))

theorem delayStateOne_def (N : ℕ) (τ t : ℝ) :
    delayStateOne N τ t = Real.exp (-(((N : ℝ) + τ) / (τ * N) * t)) := rfl

@[simp, grind =]
theorem delayStateOne_zero (N : ℕ) (τ : ℝ) : delayStateOne N τ 0 = 1 := by
  simp [delayStateOne_def]

/-- Second state `n₂(t)` (cumulative response probability) of the two-state delay model. -/
noncomputable def delayStateTwo (N : ℕ) (τ t : ℝ) : ℝ :=
  τ / (τ + N) * (1 - Real.exp (-(((N : ℝ) + τ) / (τ * N) * t)))

theorem delayStateTwo_def (N : ℕ) (τ t : ℝ) :
    delayStateTwo N τ t = τ / (τ + N) * (1 - Real.exp (-(((N : ℝ) + τ) / (τ * N) * t))) := rfl

@[simp, grind =]
theorem delayStateTwo_zero (N : ℕ) (τ : ℝ) : delayStateTwo N τ 0 = 0 := by
  simp [delayStateTwo_def]

/-- Predicate characterizing solutions `(n₁, n₂)` of the two-state delay model ODE system. -/
def IsDelayOdeSol (N : ℕ) (τ : ℝ) (n₁ n₂ : ℝ → ℝ) : Prop :=
  n₁ 0 = 1 ∧
  n₂ 0 = 0 ∧
  (∀ t, HasDerivAt n₁ (-(((N : ℝ) + τ) / (τ * N)) * n₁ t) t) ∧
  (∀ t, HasDerivAt n₂ ((N : ℝ)⁻¹ * n₁ t) t)

theorem isDelayOdeSol_iff (N : ℕ) (τ : ℝ) (n₁ n₂ : ℝ → ℝ) :
    IsDelayOdeSol N τ n₁ n₂ ↔
      n₁ 0 = 1 ∧
      n₂ 0 = 0 ∧
      (∀ t, HasDerivAt n₁ (-(((N : ℝ) + τ) / (τ * N)) * n₁ t) t) ∧
      (∀ t, HasDerivAt n₂ ((N : ℝ)⁻¹ * n₁ t) t) := Iff.rfl

/-- Explicit solution of the two-state delay model ODE system for `N ≥ 1` and `τ > 0`. -/
theorem isDelayOdeSol_delayState {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    IsDelayOdeSol N τ (delayStateOne N τ) (delayStateTwo N τ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum' : τ + (N : ℝ) ≠ 0 := by linarith
  refine ⟨delayStateOne_zero N τ, delayStateTwo_zero N τ, ?_, ?_⟩
  · intro t
    exact hasDerivAt_exp_neg_mul (((N : ℝ) + τ) / (τ * N)) t
  · intro t
    have hsub := (hasDerivAt_exp_neg_mul (((N : ℝ) + τ) / (τ * N)) t).const_sub 1
    change HasDerivAt
      (fun s ↦ τ / (τ + N) * (1 - Real.exp (-(((N : ℝ) + τ) / (τ * N) * s)))) _ t
    convert hsub.const_mul (τ / (τ + N)) using 1
    rw [delayStateOne_def]
    field_simp [hτ.ne', hNpos.ne', hsum']; ring

/-- Uniqueness of solutions to the two-state delay model ODE system. -/
theorem delayState_eq_of_isDelayOdeSol {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ)
    {n₁ n₂ : ℝ → ℝ} (hsol : IsDelayOdeSol N τ n₁ n₂) :
    (∀ t, n₁ t = delayStateOne N τ t) ∧ (∀ t, n₂ t = delayStateTwo N τ t) := by
  have href := isDelayOdeSol_delayState hN hτ
  have h1 : ∀ t, n₁ t = delayStateOne N τ t :=
    eq_of_hasDerivAt_linear_same (a := ((N : ℝ) + τ) / (τ * N)) (h := fun _ ↦ 0)
      (by rw [hsol.1, href.1])
      (fun s ↦ by simpa using hsol.2.2.1 s) (fun s ↦ by simpa using href.2.2.1 s)
  refine ⟨h1, eq_of_hasDerivAt_same (by rw [hsol.2.1, href.2.1]) ?_ href.2.2.2⟩
  intro s; simpa [h1 s] using hsol.2.2.2 s

/-- Single-trial response probability `p̄(τ) = τ / (τ + N)` in the two-state delay model. -/
noncomputable def delayProb (τ : ℝ) (N : ℕ) : ℝ := τ / (τ + N)

theorem delayProb_def (τ : ℝ) (N : ℕ) : delayProb τ N = τ / (τ + N) := rfl

@[simp, grind =]
theorem delayProb_zero_time (N : ℕ) : delayProb 0 N = 0 := by simp [delayProb_def]

theorem delayProb_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (N : ℕ) : 0 ≤ delayProb τ N := by
  rw [delayProb_def]; positivity

theorem delayProb_lt_one {τ : ℝ} (hτ : 0 ≤ τ) {N : ℕ} (hN : 1 ≤ N) : delayProb τ N < 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [delayProb_def, div_lt_one (by linarith)]; linarith

/-- Multi-trial response probability `p̄_M(τ) = 1 - (1 - p̄(τ)) ^ M` in the delay model. -/
noncomputable def delayMultiProb (τ : ℝ) (N M : ℕ) : ℝ := 1 - (1 - delayProb τ N) ^ M

theorem delayMultiProb_def (τ : ℝ) (N M : ℕ) :
    delayMultiProb τ N M = 1 - (1 - delayProb τ N) ^ M := rfl

@[simp, grind =]
theorem delayMultiProb_zero_trials (τ : ℝ) (N : ℕ) : delayMultiProb τ N 0 = 0 := by
  simp [delayMultiProb_def]

@[simp, grind =]
theorem delayMultiProb_one_trial (τ : ℝ) (N : ℕ) : delayMultiProb τ N 1 = delayProb τ N := by
  simp [delayMultiProb_def]

/-- Critical unbinding time `τ̄_c = N / (M - 1)` for the delay model. -/
noncomputable def delayCriticalTime (N M : ℕ) : ℝ := (N : ℝ) / ((M : ℝ) - 1)

theorem delayCriticalTime_def (N M : ℕ) : delayCriticalTime N M = (N : ℝ) / ((M : ℝ) - 1) := rfl

theorem delayCriticalTime_pos {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) :
    0 < delayCriticalTime N M := by
  rw [delayCriticalTime_def]
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM' : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
  exact div_pos hN' (sub_pos.mpr hM')

/-- The critical time satisfies `M * delayProb (delayCriticalTime N M) N = 1` for `N ≥ 1`,
`M ≥ 2`. -/
theorem mul_delayProb_delayCriticalTime {N M : ℕ} (hN : 1 ≤ N) (hM : 2 ≤ M) :
    (M : ℝ) * delayProb (delayCriticalTime N M) N = 1 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < M := by exact_mod_cast (by omega : 1 < M)
    linarith
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [delayProb_def, delayCriticalTime_def]
  field_simp [hM1, hN', hM0]; ring

/-- Limit of `delayStateTwo N τ t` as `t → ∞` and equality with `∫_0^∞ (1/N) n₁(t) dt`. -/
theorem tendsto_delayStateTwo_eq_delayProb {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (delayStateTwo N τ) atTop (𝓝 (delayProb τ N)) ∧
      ∫ t in Set.Ioi (0 : ℝ), (N : ℝ)⁻¹ * delayStateOne N τ t = delayProb τ N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrate : 0 < ((N : ℝ) + τ) / (τ * N) := by positivity
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(((N : ℝ) + τ) / (τ * N) * t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
  have hlim : Tendsto (delayStateTwo N τ) atTop (𝓝 (delayProb τ N)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).const_mul (τ / (τ + N))
    rw [sub_zero, mul_one] at h
    exact h
  refine ⟨hlim, ?_⟩
  have hsol := isDelayOdeSol_delayState hN hτ
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := delayStateTwo N τ) (g' := fun t ↦ (N : ℝ)⁻¹ * delayStateOne N τ t) (a := 0)
    (fun t _ ↦ hsol.2.2.2 t) (fun t _ ↦ by rw [delayStateOne_def]; positivity) hlim
  simpa [delayStateTwo_zero] using hint

/-- Erratum counterexample for the literal integral `∫_0^∞ n₂(t) dt` in `\label{prob delay}`:
for `N = 1, τ = 1`, `n₂(t) = (1 / 2) * (1 - exp (-2 * t))` is not integrable on `(0, ∞)`,
so its Bochner integral over `(0, ∞)` is `0 ≠ delayProb 1 1 = 1 / 2`, while the partial
integrals `∫ t in 0..T, n₂(t)` diverge to `+∞`. -/
theorem not_integrableOn_delayStateTwo_and_integral_ne :
    ¬ IntegrableOn (delayStateTwo 1 1) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), delayStateTwo 1 1 t) ≠ delayProb 1 1 ∧
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, delayStateTwo 1 1 t) atTop atTop := by
  have hformula : ∀ t : ℝ, delayStateTwo 1 1 t = (1 / 2 : ℝ) * (1 - Real.exp (-(2 * t))) := by
    intro t; rw [delayStateTwo_def]; norm_num
  have hpart : ∀ T : ℝ, ∫ t in (0 : ℝ)..T, delayStateTwo 1 1 t =
      (1 / 2 : ℝ) * T + (1 / 4 : ℝ) * (Real.exp (-(2 * T)) - 1) := by
    intro T
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
        HasDerivAt (fun s ↦ (1 / 2 : ℝ) * s + (1 / 4 : ℝ) * (Real.exp (-(2 * s)) - 1))
          (delayStateTwo 1 1 t) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s) (1 / 2) t := by
        simpa using (hasDerivAt_id t).const_mul (1 / 2 : ℝ)
      have h3 := ((hasDerivAt_exp_neg_mul 2 t).sub_const 1).const_mul (1 / 4 : ℝ)
      convert h1.add h3 using 1; rw [hformula]; ring
    have hcont : Continuous (delayStateTwo 1 1) := by
      rw [show delayStateTwo 1 1 = fun t ↦ (1 / 2 : ℝ) * (1 - Real.exp (-(2 * t))) from
        funext hformula]
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 T)]
    norm_num
  have hdiv : Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, delayStateTwo 1 1 t) atTop atTop := by
    simp_rw [hpart]
    have hlin : Tendsto (fun T : ℝ ↦ (1 / 2 : ℝ) * T) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    have htail : Tendsto (fun T : ℝ ↦ (1 / 4 : ℝ) * (Real.exp (-(2 * T)) - 1)) atTop
        (𝓝 (-(1 / 4 : ℝ))) := by
      have he : Tendsto (fun T : ℝ ↦ Real.exp (-(2 * T))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by norm_num))
      simpa using (he.sub_const (1 : ℝ)).const_mul (1 / 4 : ℝ)
    exact Filter.Tendsto.atTop_add hlin htail
  have hnotint : ¬ IntegrableOn (delayStateTwo 1 1) (Set.Ioi 0) := fun hint ↦
    not_tendsto_nhds_of_tendsto_atTop hdiv _
      (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id)
  refine ⟨hnotint, ?_, hdiv⟩
  rw [integral_undef hnotint, delayProb_def]; norm_num

/-- Delay model `M = 1` scaling limit: `p̄(ξ * N) → ξ / (1 + ξ)` as `N → ∞` for `ξ > 0`. -/
theorem tendsto_delayProb_mul_self {ξ : ℝ} (hξ : 0 < ξ) :
    Tendsto (fun N : ℕ ↦ delayProb (ξ * N) N) atTop (𝓝 (ξ / (1 + ξ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h1 : 1 + ξ ≠ 0 := by linarith
  rw [delayProb_def]; field_simp [hN', h1]; ring

/-- Exact identity `((M N : ℝ) - 1) * delayCriticalTime N (M N) / N = 1` once `N ≥ 1` and
`M N ≥ 2`. -/
theorem tendsto_delayCriticalTime_mul_sub_one {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) :
    ∀ᶠ N : ℕ in atTop, ((M N : ℝ) - 1) * delayCriticalTime N (M N) / (N : ℝ) = 1 := by
  filter_upwards [eventually_gt_atTop 0, hM.eventually_gt_atTop 1] with N hN hMN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM1 : (M N : ℝ) - 1 ≠ 0 := by linarith
  rw [delayCriticalTime_def]; field_simp [hN', hM1]

/-- General large-`M` limit for the delay model: whenever `M N → ∞`,
`delayMultiProb (x * delayCriticalTime N (M N)) N (M N) → 1 - exp (-x)` for every `x > 0`. -/
theorem tendsto_delayMultiProb_of_tendsto_atTop {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ delayMultiProb (x * delayCriticalTime N (M N)) N (M N))
      atTop (𝓝 (1 - Real.exp (-x))) := by
  have hu : Tendsto (fun N : ℕ ↦ (M N : ℝ) * (-(x / ((M N : ℝ) - 1 + x)))) atTop (𝓝 (-x)) := by
    have hden : Tendsto (fun N : ℕ ↦ 1 + (x - 1) / (M N : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_inv_atTop_zero.comp hM).const_mul (x - 1))
      simpa [div_eq_mul_inv] using h
    have h1 : Tendsto (fun N : ℕ ↦ -x / (1 + (x - 1) / (M N : ℝ))) atTop (𝓝 (-x)) := by
      have h := tendsto_const_nhds (x := -x) |>.div hden one_ne_zero
      rw [div_one] at h; exact h
    refine h1.congr' ?_
    filter_upwards [hM.eventually_gt_atTop 1] with N hMN
    have hM0 : (M N : ℝ) ≠ 0 := by linarith
    have hden0 : (M N : ℝ) - 1 + x ≠ 0 := by linarith
    have hden1 : 1 + (x - 1) / (M N : ℝ) = ((M N : ℝ) - 1 + x) / (M N : ℝ) := by
      field_simp [hM0]; ring
    rw [hden1]
    field_simp [hM0, hden0]
  have hsub := (tendsto_one_add_div_mul_pow_exp hM hu).const_sub 1
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hM.eventually_gt_atTop 1] with N hN hMN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM1 : (M N : ℝ) - 1 ≠ 0 := by linarith
  have hden0 : (M N : ℝ) - 1 + x ≠ 0 := by linarith
  rw [delayMultiProb_def, delayProb_def, delayCriticalTime_def]
  congr 2; field_simp [hN', hM1, hden0]; ring

/-- Part 1 of the large-`M` delay proposition (critical time): if `M N / N → 1`, then
`(M N / N) * delayCriticalTime N (M N) → 1`. -/
theorem tendsto_delayCriticalTime_of_div_tendsto_one {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ) / N) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (M N : ℝ) / N * delayCriticalTime N (M N)) atTop (𝓝 1) := by
  have hMtop : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop := by
    refine (hM.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN']
  have hrat : Tendsto (fun N : ℕ ↦ (1 - ((M N : ℝ))⁻¹)⁻¹) atTop (𝓝 1) := by
    have hsub : Tendsto (fun N : ℕ ↦ 1 - ((M N : ℝ))⁻¹) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hMtop)
    rw [sub_zero] at hsub
    simpa using hsub.inv₀ one_ne_zero
  refine hrat.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hMtop.eventually_gt_atTop 1] with N hN hMN
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hM0 : (M N : ℝ) ≠ 0 := by linarith
  have hM1 : (M N : ℝ) - 1 ≠ 0 := by linarith
  rw [delayCriticalTime_def]; field_simp [hN', hM0, hM1]

/-- Part 1 of the large-`M` delay proposition (response probability): if `M N / N → 1`, then
`delayMultiProb (x * delayCriticalTime N (M N)) N (M N) → 1 - exp (-x)` for `x > 0`. -/
theorem tendsto_delayMultiProb_of_div_tendsto_one {M : ℕ → ℕ}
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ) / N) atTop (𝓝 1)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ delayMultiProb (x * delayCriticalTime N (M N)) N (M N))
      atTop (𝓝 (1 - Real.exp (-x))) := by
  have hMtop : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop := by
    refine (hM.pos_mul_atTop zero_lt_one tendsto_natCast_atTop_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN']
  exact tendsto_delayMultiProb_of_tendsto_atTop hMtop hx

/-- Erratum counterexample for the literal exponential-regime statement in
`\label{prop: M large delay}`: for `b = log 2 > 0` and `M N = 2 * 2 ^ N`, we have
`log (M N) / N → b`, yet `(exp (b * N) - 1) * delayCriticalTime N (M N) / N → 1 / 2 ≠ 1`. -/
theorem prop_delay_large_literal_counterexample :
    let b : ℝ := Real.log 2
    let M : ℕ → ℕ := fun N ↦ 2 * 2 ^ N
    0 < b ∧
      Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b) ∧
      Tendsto (fun N : ℕ ↦ (Real.exp (b * N) - 1) * delayCriticalTime N (M N) / N)
        atTop (𝓝 (1 / 2 : ℝ)) ∧
      ¬ Tendsto (fun N : ℕ ↦ (Real.exp (b * N) - 1) * delayCriticalTime N (M N) / N)
        atTop (𝓝 1) := by
  dsimp only
  have hb : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog : Tendsto (fun N : ℕ ↦ Real.log ((2 * 2 ^ N : ℕ) : ℝ) / N) atTop (𝓝 (Real.log 2)) := by
    have h : Tendsto (fun N : ℕ ↦ Real.log 2 / (N : ℝ) + Real.log 2) atTop (𝓝 (Real.log 2)) := by
      have h0 : Tendsto (fun N : ℕ ↦ Real.log 2 * ((N : ℝ))⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (Real.log 2)
      simpa [div_eq_mul_inv] using h0.add_const (Real.log 2)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hcast : ((2 * 2 ^ N : ℕ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ N := by push_cast; ring
    rw [hcast, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    field_simp [hN']
  have hexp_eq : ∀ N : ℕ, Real.exp (Real.log 2 * N) = (2 : ℝ) ^ N := fun N ↦ by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log zero_lt_two]
  have hpow_top : Tendsto (fun N : ℕ ↦ (2 : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hlim : Tendsto
      (fun N : ℕ ↦ (Real.exp (Real.log 2 * N) - 1) * delayCriticalTime N (2 * 2 ^ N) / N)
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv := tendsto_inv_atTop_zero.comp hpow_top
    have h1 : Tendsto (fun N : ℕ ↦ 1 - ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have h2 : Tendsto (fun N : ℕ ↦ 2 - ((2 : ℝ) ^ N)⁻¹) atTop (𝓝 2) := by
      simpa using tendsto_const_nhds.sub hinv
    refine (h1.div h2 two_ne_zero).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    dsimp only [Pi.div_apply]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
    have hge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have hden1 : (2 : ℝ) * (2 : ℝ) ^ N - 1 ≠ 0 := by linarith
    have hden2 : 2 - ((2 : ℝ) ^ N)⁻¹ ≠ 0 := by
      have : ((2 : ℝ) ^ N)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hge
      linarith
    have hcast : ((2 * 2 ^ N : ℕ) : ℝ) = (2 : ℝ) * (2 : ℝ) ^ N := by push_cast; ring
    rw [hexp_eq, delayCriticalTime_def, hcast]
    field_simp [hN', h2N, hden1, hden2]
  refine ⟨hb, hlog, hlim, fun h1 ↦ ?_⟩
  have heq := tendsto_nhds_unique hlim h1
  norm_num at heq

/-- Sharpened Part 2 of the large-`M` delay proposition: if `M N / exp (b * N) → 1` with `b > 0`,
then `(exp (b * N) - 1) * delayCriticalTime N (M N) / N → 1`. -/
theorem tendsto_delayCriticalTime_of_div_exp_tendsto_one {M : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hM : Tendsto (fun N : ℕ ↦ (M N : ℝ) / Real.exp (b * N)) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ ↦ (Real.exp (b * N) - 1) * delayCriticalTime N (M N) / N)
      atTop (𝓝 1) := by
  have hexp_top : Tendsto (fun N : ℕ ↦ Real.exp (b * N)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hb)
  have hinv_exp : Tendsto (fun N : ℕ ↦ (Real.exp (b * N))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hexp_top
  have hnum : Tendsto (fun N : ℕ ↦ 1 - (Real.exp (b * N))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv_exp
  have hden : Tendsto (fun N : ℕ ↦ (M N : ℝ) / Real.exp (b * N) - (Real.exp (b * N))⁻¹)
      atTop (𝓝 1) := by
    simpa using hM.sub hinv_exp
  have hdiv : Tendsto (fun N : ℕ ↦ (1 - (Real.exp (b * N))⁻¹) /
      ((M N : ℝ) / Real.exp (b * N) - (Real.exp (b * N))⁻¹)) atTop (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h; exact h
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hden.eventually (Ioi_mem_nhds zero_lt_one)] with N hN hpos
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he : Real.exp (b * N) ≠ 0 := Real.exp_ne_zero _
  have hM1 : (M N : ℝ) - 1 ≠ 0 := by
    have hmul : 0 < ((M N : ℝ) / Real.exp (b * N) - (Real.exp (b * N))⁻¹) * Real.exp (b * N) :=
      mul_pos hpos (Real.exp_pos _)
    have heq : ((M N : ℝ) / Real.exp (b * N) - (Real.exp (b * N))⁻¹) * Real.exp (b * N) =
        (M N : ℝ) - 1 := by field_simp [he]
    linarith
  rw [delayCriticalTime_def]; field_simp [hN', he, hM1, hpos.ne']

/-- Part 2 of the large-`M` delay proposition (response probability): if `log (M N) / N → b > 0`,
then `delayMultiProb (x * delayCriticalTime N (M N)) N (M N) → 1 - exp (-x)` for `x > 0`. -/
theorem tendsto_delayMultiProb_of_log_div_tendsto {M : ℕ → ℕ} {b : ℝ} (hb : 0 < b)
    (hlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ) / N) atTop (𝓝 b)) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun N : ℕ ↦ delayMultiProb (x * delayCriticalTime N (M N)) N (M N))
      atTop (𝓝 (1 - Real.exp (-x))) := by
  have hMlog : Tendsto (fun N : ℕ ↦ Real.log (M N : ℝ)) atTop atTop := by
    refine ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_pos hb hlog).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    field_simp [(Nat.cast_pos.mpr hN).ne']
  have hMtop : Tendsto (fun N : ℕ ↦ (M N : ℝ)) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp hMlog).congr' ?_
    filter_upwards [hMlog.eventually_gt_atTop 0] with N hpos
    have hMpos : (0 : ℝ) < M N := by
      by_contra! hle
      have h0 : M N = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hle)
      simp [h0] at hpos
    exact Real.exp_log hMpos
  exact tendsto_delayMultiProb_of_tendsto_atTop hMtop hx

end Papers.arxiv_2405_10580
