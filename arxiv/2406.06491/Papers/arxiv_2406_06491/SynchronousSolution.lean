module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordan Culp, Wilten Nicola, "Input Driven
   Synchronization of Chaotic Neural Networks with Analyticaly Determined Conditional Lyapunov
   Exponents", arXiv:2406.06491 (v1), https://arxiv.org/abs/2406.06491v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2406_06491.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Synchronous Solutions and Time-Average Bounds for Common-Input RNNs

This module formalizes Section 2 of `arXiv:2406.06491v1`: reduction of common-input recurrent
neural networks along synchronous states $x_i(t) = x_s(t)$ under exact row-balance
$\sum_{j=1}^N \omega_{ij} = 0$, variation-of-constants existence and uniqueness, zero-input
autonomous decay, sinusoidal steady-state asymptotics, and bounds and convergence properties of the
Cesàro slope average $q^*(T) = \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$.

## Main declarations

* `Papers.arxiv_2406_06491.IsRowBalanced.rnnCommonField_syncVec`,
  `Papers.arxiv_2406_06491.hasDerivAt_syncVec_rnnCommonField_iff`,
  `Papers.arxiv_2406_06491.hasDerivWithinAt_syncVec_rnnCommonField_iff`: synchronous ODE
  reduction to $\dot{x}_s = -x_s + c(t)$.
* `Papers.arxiv_2406_06491.syncSol_eq_exp_neg_mul`,
  `Papers.arxiv_2406_06491.hasDerivAt_syncSol`,
  `Papers.arxiv_2406_06491.hasDerivWithinAt_syncSol_Ici`,
  `Papers.arxiv_2406_06491.eq_syncSol_of_hasDerivAt`,
  `Papers.arxiv_2406_06491.eq_syncSol_on_Ici`,
  `Papers.arxiv_2406_06491.hasDerivAt_rnnCommonField_syncSol`,
  `Papers.arxiv_2406_06491.hasDerivWithinAt_rnnCommonField_syncSol_Ici`: variation-of-constants
  existence, uniqueness, and network lifting.
* `Papers.arxiv_2406_06491.syncSol_zero_input`,
  `Papers.arxiv_2406_06491.hasDerivAt_syncSol_zero_input`,
  `Papers.arxiv_2406_06491.tendsto_syncSol_zero_input`,
  `Papers.arxiv_2406_06491.hasTimeAvgDeriv_of_tendsto`,
  `Papers.arxiv_2406_06491.hasTimeAvgDeriv_syncSol_zero_input`: zero-input decay and Cesàro
  convergence to $\phi'(0)$.
* `Papers.arxiv_2406_06491.syncSol_cos_eq`,
  `Papers.arxiv_2406_06491.tendsto_syncSol_cos_sub_steadyState`,
  `Papers.arxiv_2406_06491.not_tendsto_syncSol_cos_sub_unscaledSteadyState`: sinusoidal response,
  repaired steady state, and discrepancy witness at $\nu = 1/20$.
* `Papers.arxiv_2406_06491.timeAvgDeriv_mem_Icc_of_intervalIntegrable`,
  `Papers.arxiv_2406_06491.timeAvgDeriv_mem_Icc_of_deriv_mem_Icc`,
  `Papers.arxiv_2406_06491.mem_Icc_of_hasTimeAvgDeriv`,
  `Papers.arxiv_2406_06491.exists_contOn_input_tanh_not_exists_hasTimeAvgDeriv`: squeeze bounds
  on $q^*(T)$ and $q$, and a continuous-input non-convergence witness for $\phi = \tanh$.

## Source correspondence

* `manuscript.tex` (`arXiv:2406.06491v1`):
  - Synchronous ODE reduction (lines 69–74) and variation-of-constants solution (lines 75–77).
  - Sinusoidal steady state (line 79) and zero-input autonomous decay `\label{t0}` (lines 80–82).
  - Cesàro slope-average bounds and existence discussion (lines 86–98).

## Formalization Notes

* Line 79 (`arXiv:2406.06491v1`) writes $(2\sin(2\pi\nu t) + \cos(2\pi\nu t)) / (4\pi^2\nu^2 + 1)$,
  omitting $\pi\nu$ on $\sin(2\pi\nu t)$ (`tendsto_syncSol_cos_sub_steadyState`,
  `not_tendsto_syncSol_cos_sub_unscaledSteadyState`).
* Lines 96–98 (`arXiv:2406.06491v1`) state that $0 \le \phi'(x) \le M$ implies existence of
  $q = \lim_{T \to \infty} \frac{1}{T}\int_0^T \phi'(x_s(s))\,ds$ via the squeeze theorem;
  `exists_contOn_input_tanh_not_exists_hasTimeAvgDeriv` constructs a continuous input for
  $\phi = \tanh$ whose Cesàro average fails to converge. See `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06491

open Filter MeasureTheory
open scoped Topology

/-! ### Synchronous ODE reduction under exact row-balance -/

/-- Under exact row-balance $\sum_{j=1}^N \omega_{ij} = 0$, evaluating the common-input RNN vector
field at a spatially homogeneous state $(s, \dots, s)$ yields $(-s + c(t), \dots, -s + c(t))$. -/
theorem IsRowBalanced.rnnCommonField_syncVec {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ c : ℝ → ℝ) (t s : ℝ) :
    rnnCommonField ω φ c t (syncVec N s) = syncVec N (-s + c t) := by
  ext i
  simp only [rnnCommonField_apply, syncVec_apply, ← Finset.sum_mul, hω.sum_eq_zero i, zero_mul,
    add_zero]

/-- For a nonempty row-balanced network ($N \neq 0$), a spatially homogeneous curve
$t \mapsto \mathrm{syncVec}\,N\,(x_s(t))$ solves the common-input RNN at $t$ if and only if $x_s$
satisfies $\dot{x}_s(t) = -x_s(t) + c(t)$. -/
theorem hasDerivAt_syncVec_rnnCommonField_iff {N : ℕ} [NeZero N]
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω : IsRowBalanced ω) (φ c x_s : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ syncVec N (x_s s)) (rnnCommonField ω φ c t (syncVec N (x_s t))) t ↔
      HasDerivAt x_s (-x_s t + c t) t := by
  rw [hω.rnnCommonField_syncVec, hasDerivAt_pi]
  simp only [syncVec_apply]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-- Within any domain $S \subseteq \mathbb{R}$, a spatially homogeneous curve of a nonempty
row-balanced network solves the common-input RNN within $S$ at $t$ if and only if $x_s$ satisfies
$\dot{x}_s(t) = -x_s(t) + c(t)$ within $S$ at $t$. -/
theorem hasDerivWithinAt_syncVec_rnnCommonField_iff {N : ℕ} [NeZero N]
    {ω : Matrix (Fin N) (Fin N) ℝ} (hω : IsRowBalanced ω) (φ c x_s : ℝ → ℝ)
    (S : Set ℝ) (t : ℝ) :
    HasDerivWithinAt (fun s ↦ syncVec N (x_s s))
        (rnnCommonField ω φ c t (syncVec N (x_s t))) S t ↔
      HasDerivWithinAt x_s (-x_s t + c t) S t := by
  rw [hω.rnnCommonField_syncVec, hasDerivWithinAt_pi]
  simp only [syncVec_apply]
  exact ⟨fun h ↦ h 0, fun h _ ↦ h⟩

/-! ### Variation-of-constants formula, existence, and uniqueness -/

/-- Integrating-factor factorization
$\mathrm{syncSol}(c, x_0, t) = e^{-t}\bigl(\int_0^t e^s c(s)\,ds + x_0\bigr)$. -/
theorem syncSol_eq_exp_neg_mul (c : ℝ → ℝ) (x₀ t : ℝ) :
    syncSol c x₀ t = Real.exp (-t) * ((∫ s in 0..t, Real.exp s * c s) + x₀) := by
  rw [syncSol_def]
  have hint : (∫ s in 0..t, Real.exp (s - t) * c s) =
      Real.exp (-t) * ∫ s in 0..t, Real.exp s * c s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [sub_eq_neg_add, Real.exp_add, mul_assoc]
  rw [hint]; ring

private lemma hasDerivAt_exp_neg (t : ℝ) :
    HasDerivAt (fun u ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
  have hn : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := by convert (hasDerivAt_id t).neg using 1; rfl
  exact hn.exp.congr_deriv (by ring)

/-- For continuous $c : \mathbb{R} \to \mathbb{R}$, `syncSol c x₀` solves
$\dot{x}_s(t) = -x_s(t) + c(t)$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_syncSol {c : ℝ → ℝ} (hc : Continuous c) (x₀ t : ℝ) :
    HasDerivAt (syncSol c x₀) (-syncSol c x₀ t + c t) t := by
  have hint : HasDerivAt (fun u ↦ (∫ s in 0..u, Real.exp s * c s) + x₀) (Real.exp t * c t) t := by
    simpa using (((Real.continuous_exp.mul hc).integral_hasStrictDerivAt 0 t).hasDerivAt).add_const
      x₀
  have hprod : HasDerivAt (syncSol c x₀)
      (-Real.exp (-t) * ((∫ s in 0..t, Real.exp s * c s) + x₀) +
        Real.exp (-t) * (Real.exp t * c t)) t := by
    convert (hasDerivAt_exp_neg t).mul hint using 1
    ext u; exact syncSol_eq_exp_neg_mul c x₀ u
  refine hprod.congr_deriv ?_
  rw [syncSol_eq_exp_neg_mul, ← mul_assoc (Real.exp (-t)), ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_mul]
  ring

/-- For $c \in C[0, \infty)$, `syncSol c x₀` solves $\dot{x}_s(t) = -x_s(t) + c(t)$ within
$[0, \infty)$ at every $t \ge 0$. -/
theorem hasDerivWithinAt_syncSol_Ici {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (syncSol c x₀) (-syncSol c x₀ t + c t) (Set.Ici 0) t := by
  let c' : ℝ → ℝ := fun s ↦ c (max s 0)
  have hc' : Continuous c' :=
    hc.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  have heq : ∀ u ∈ Set.Ici (0 : ℝ), syncSol c x₀ u = syncSol c' x₀ u := by
    intro u hu
    rw [syncSol_def, syncSol_def]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu] at hs
    simp [c', max_eq_left hs.1]
  have hderiv := (hasDerivAt_syncSol hc' x₀ t).hasDerivWithinAt (s := Set.Ici 0)
  rw [← heq t ht, show c' t = c t by simp [c', max_eq_left (Set.mem_Ici.mp ht)]] at hderiv
  exact hderiv.congr (fun u hu ↦ heq u hu) (heq t ht)

private lemma eq_syncSol_on_convex {c x_s : ℝ → ℝ} {x₀ : ℝ} {S : Set ℝ} (hS : Convex ℝ S)
    (h0 : (0 : ℝ) ∈ S) (hx₀ : x_s 0 = x₀)
    (hsol : ∀ s ∈ S, HasDerivWithinAt (syncSol c x₀) (-syncSol c x₀ s + c s) S s)
    (hx : ∀ s ∈ S, HasDerivWithinAt x_s (-x_s s + c s) S s) {t : ℝ} (ht : t ∈ S) :
    x_s t = syncSol c x₀ t := by
  let g : ℝ → ℝ := fun s ↦ (x_s s - syncSol c x₀ s) * Real.exp s
  have hg : ∀ s ∈ S, HasDerivWithinAt g 0 S s := fun s hs ↦ by
    have hm : HasDerivWithinAt g
        (((-x_s s + c s) - (-syncSol c x₀ s + c s)) * Real.exp s +
          (x_s s - syncSol c x₀ s) * Real.exp s) S s := by
      convert ((hx s hs).sub (hsol s hs)).mul (Real.hasDerivAt_exp s).hasDerivWithinAt using 1
    exact hm.congr_deriv (by ring)
  have hnorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg
    (C := 0) (fun _ _ ↦ by simp) hS h0 ht
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, g, hx₀, syncSol_at_zero, sub_self] at hnorm
  exact sub_eq_zero.mp ((mul_eq_zero.mp hnorm).resolve_right (Real.exp_ne_zero t))

/-- Forward-time uniqueness on $[0, \infty)$ for $\dot{x}_s = -x_s + c(t)$ with $x_s(0) = x_0$. -/
theorem eq_syncSol_on_Ici {c x_s : ℝ → ℝ} {x₀ : ℝ} (hc : ContinuousOn c (Set.Ici 0))
    (hx₀ : x_s 0 = x₀)
    (hx : ∀ t ∈ Set.Ici 0, HasDerivWithinAt x_s (-x_s t + c t) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    x_s t = syncSol c x₀ t :=
  eq_syncSol_on_convex (convex_Ici 0) (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx₀
    (fun _ hs ↦ hasDerivWithinAt_syncSol_Ici hc x₀ hs) hx ht

/-- Global uniqueness on $\mathbb{R}$ for $\dot{x}_s = -x_s + c(t)$ with $x_s(0) = x_0$. -/
theorem eq_syncSol_of_hasDerivAt {c x_s : ℝ → ℝ} {x₀ : ℝ} (hc : Continuous c)
    (hx₀ : x_s 0 = x₀) (hx : ∀ t : ℝ, HasDerivAt x_s (-x_s t + c t) t) (t : ℝ) :
    x_s t = syncSol c x₀ t :=
  eq_syncSol_on_convex convex_univ (Set.mem_univ 0) hx₀
    (fun s _ ↦ (hasDerivAt_syncSol hc x₀ s).hasDerivWithinAt)
    (fun s _ ↦ (hx s).hasDerivWithinAt) (Set.mem_univ t)

/-- Under exact row-balance and continuous $c$,
$t \mapsto \mathrm{syncVec}\,N\,(\mathrm{syncSol}\,c\,x_0\,t)$ solves the full $N$-neuron nonlinear
common-input RNN on $\mathbb{R}$. -/
theorem hasDerivAt_rnnCommonField_syncSol {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ : ℝ → ℝ) {c : ℝ → ℝ} (hc : Continuous c) (x₀ t : ℝ) :
    HasDerivAt (fun s ↦ syncVec N (syncSol c x₀ s))
      (rnnCommonField ω φ c t (syncVec N (syncSol c x₀ t))) t := by
  rw [hω.rnnCommonField_syncVec, hasDerivAt_pi]
  exact fun _ ↦ by simpa only [syncVec_apply] using hasDerivAt_syncSol hc x₀ t

/-- Under exact row-balance and $c \in C[0, \infty)$,
$t \mapsto \mathrm{syncVec}\,N\,(\mathrm{syncSol}\,c\,x_0\,t)$ solves the full $N$-neuron nonlinear
common-input RNN within $[0, \infty)$ for all $t \ge 0$. -/
theorem hasDerivWithinAt_rnnCommonField_syncSol_Ici {N : ℕ} {ω : Matrix (Fin N) (Fin N) ℝ}
    (hω : IsRowBalanced ω) (φ : ℝ → ℝ) {c : ℝ → ℝ} (hc : ContinuousOn c (Set.Ici 0))
    (x₀ : ℝ) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    HasDerivWithinAt (fun s ↦ syncVec N (syncSol c x₀ s))
      (rnnCommonField ω φ c t (syncVec N (syncSol c x₀ t))) (Set.Ici 0) t := by
  rw [hω.rnnCommonField_syncVec, hasDerivWithinAt_pi]
  exact fun _ ↦ by simpa only [syncVec_apply] using hasDerivWithinAt_syncSol_Ici hc x₀ ht

/-! ### Zero-input autonomous decay and Cesàro convergence -/

/-- When $c = 0$, the synchronous trajectory reduces to $x_s(t) = x_0 e^{-t}$. -/
theorem syncSol_zero_input (x₀ t : ℝ) : syncSol 0 x₀ t = x₀ * Real.exp (-t) := by
  rw [syncSol_def]; simp

/-- Under $c = 0$, `syncSol 0 x₀` satisfies the autonomous equation $\dot{x}_s(t) = -x_s(t)$. -/
theorem hasDerivAt_syncSol_zero_input (x₀ t : ℝ) :
    HasDerivAt (syncSol 0 x₀) (-syncSol 0 x₀ t) t := by
  simpa using hasDerivAt_syncSol (continuous_zero : Continuous (0 : ℝ → ℝ)) x₀ t

/-- Under $c = 0$, `syncSol 0 x₀ t` decays asymptotically to $0$ as $t \to \infty$. -/
theorem tendsto_syncSol_zero_input (x₀ : ℝ) : Tendsto (syncSol 0 x₀) atTop (𝓝 0) := by
  rw [funext (syncSol_zero_input x₀)]
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Continuous-time Cesàro mean theorem: if $s \mapsto \phi'(x_s(s))$ is continuous on $[0, \infty)$
and tends to $q$ as $s \to \infty$, then `timeAvgDeriv φ x_s T` tends to $q$ as $T \to \infty$. -/
theorem hasTimeAvgDeriv_of_tendsto {φ x_s : ℝ → ℝ} {q : ℝ}
    (hcont : ContinuousOn (fun s ↦ deriv φ (x_s s)) (Set.Ici 0))
    (htend : Tendsto (fun s ↦ deriv φ (x_s s)) atTop (𝓝 q)) :
    HasTimeAvgDeriv φ x_s q := by
  rw [hasTimeAvgDeriv_iff, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := (Metric.tendsto_atTop.mp htend) (ε / 2) (half_pos hε)
  let M₀ : ℝ := max T₀ 0
  have hM₀ : 0 ≤ M₀ := le_max_right T₀ 0
  let I₀ : ℝ := |∫ s in 0..M₀, (deriv φ (x_s s) - q)|
  refine ⟨max (M₀ + 1) (2 * I₀ / ε + 1), fun T hT ↦ ?_⟩
  have hMT : M₀ < T := by linarith [le_max_left (M₀ + 1) (2 * I₀ / ε + 1)]
  have hT_pos : 0 < T := hM₀.trans_lt hMT
  have hint : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun s ↦ deriv φ (x_s s)) volume a b := fun a b ha hab ↦
    (hcont.mono (fun _ hs ↦ ha.trans hs.1 : Set.Icc a b ⊆ Set.Ici 0)).intervalIntegrable_of_Icc hab
  have hint_0M := (hint 0 M₀ le_rfl hM₀).sub (intervalIntegrable_const (c := q))
  have hint_MT := (hint M₀ T hM₀ hMT.le).sub (intervalIntegrable_const (c := q))
  have hdiff : timeAvgDeriv φ x_s T - q = T⁻¹ * ∫ s in 0..T, (deriv φ (x_s s) - q) := by
    rw [timeAvgDeriv_def, intervalIntegral.integral_sub (hint 0 T le_rfl hT_pos.le)
      intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hT_pos.ne']
  have htail : |∫ s in M₀..T, (deriv φ (x_s s) - q)| ≤ (T - M₀) * (ε / 2) := by
    refine (intervalIntegral.abs_integral_le_integral_abs hMT.le).trans ?_
    have hmono := intervalIntegral.integral_mono_on hMT.le hint_MT.abs intervalIntegrable_const
      fun s hs ↦ Real.dist_eq (deriv φ (x_s s)) q ▸ (hT₀ s ((le_max_left T₀ 0).trans hs.1)).le
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  rw [Real.dist_eq, hdiff, abs_mul, abs_of_pos (inv_pos.mpr hT_pos),
    ← intervalIntegral.integral_add_adjacent_intervals hint_0M hint_MT]
  have htri : |(∫ s in 0..M₀, (deriv φ (x_s s) - q)) + ∫ s in M₀..T, (deriv φ (x_s s) - q)| ≤
      I₀ + T * (ε / 2) := by
    have h1 := abs_add_le (∫ s in 0..M₀, (deriv φ (x_s s) - q))
      (∫ s in M₀..T, (deriv φ (x_s s) - q))
    have h2 := mul_le_mul_of_nonneg_right (sub_le_self T hM₀) (half_pos hε).le
    dsimp only [I₀]; linarith
  have hs1 : T⁻¹ * |(∫ s in 0..M₀, (deriv φ (x_s s) - q)) +
      ∫ s in M₀..T, (deriv φ (x_s s) - q)| ≤ T⁻¹ * I₀ + ε / 2 := by
    have hm := mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hT_pos.le)
    rwa [mul_add, ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hm
  have hs2 : T⁻¹ * I₀ < ε / 2 := by
    have hT_gt : 2 * I₀ / ε < T := by linarith [le_max_right (M₀ + 1) (2 * I₀ / ε + 1)]
    have hm := mul_lt_mul_of_pos_left
      (by linarith [(div_lt_iff₀ hε).mp hT_gt] : I₀ < T * (ε / 2)) (inv_pos.mpr hT_pos)
    rwa [← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hm
  linarith

/-- For any transfer function $\phi$ with continuous derivative $\phi'$, the zero-input synchronous
trajectory `syncSol 0 x₀` has asymptotic slope average $q = \phi'(0)$. -/
theorem hasTimeAvgDeriv_syncSol_zero_input {φ : ℝ → ℝ} (hφ' : Continuous (deriv φ)) (x₀ : ℝ) :
    HasTimeAvgDeriv φ (syncSol 0 x₀) (deriv φ 0) := by
  have hcont_sol : Continuous (syncSol 0 x₀) := by
    rw [funext (syncSol_zero_input x₀)]
    exact continuous_const.mul (Real.continuous_exp.comp continuous_neg)
  exact hasTimeAvgDeriv_of_tendsto (hφ'.comp hcont_sol).continuousOn
    (hφ'.continuousAt.tendsto.comp (tendsto_syncSol_zero_input x₀))

/-! ### Cosine input steady-state and Line 79 discrepancy analysis -/

/-- Exact closed-form synchronous solution for sinusoidal common input $c(t) = \cos(2\pi\nu t)$. -/
theorem syncSol_cos_eq (ν x₀ t : ℝ) :
    syncSol (fun s ↦ Real.cos (2 * Real.pi * ν * s)) x₀ t =
      (2 * Real.pi * ν * Real.sin (2 * Real.pi * ν * t) + Real.cos (2 * Real.pi * ν * t)) /
          (4 * Real.pi ^ 2 * ν ^ 2 + 1) +
        (x₀ - 1 / (4 * Real.pi ^ 2 * ν ^ 2 + 1)) * Real.exp (-t) := by
  let α : ℝ := 2 * Real.pi * ν
  let d : ℝ := 4 * Real.pi ^ 2 * ν ^ 2 + 1
  have hd : 0 < d := by positivity
  let f : ℝ → ℝ := fun u ↦
    (α * Real.sin (α * u) + Real.cos (α * u)) / d + (x₀ - 1 / d) * Real.exp (-u)
  have hf0 : f 0 = x₀ := by
    simp only [f, mul_zero, Real.sin_zero, Real.cos_zero, zero_add, Real.exp_zero, neg_zero,
      mul_one]; ring
  have hfd : ∀ u : ℝ, HasDerivAt f (-f u + Real.cos (α * u)) u := by
    intro u
    have hlin : HasDerivAt (fun s ↦ α * s) α u := by simpa using (hasDerivAt_id u).const_mul α
    have hsum : HasDerivAt f
        ((α * (Real.cos (α * u) * α) + (-Real.sin (α * u) * α)) / d +
          (x₀ - 1 / d) * (-Real.exp (-u))) u := by
      convert (((hlin.sin.const_mul α).add hlin.cos).div_const d).add
        ((hasDerivAt_exp_neg u).const_mul (x₀ - 1 / d)) using 1
    refine hsum.congr_deriv ?_
    simp only [f, α, d]; field_simp [hd.ne']; ring
  exact (eq_syncSol_of_hasDerivAt
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)) hf0 hfd t).symm

/-- Repaired asymptotic steady state for $c(t) = \cos(2\pi\nu t)$: the transient difference between
`syncSol` and $(2\pi\nu\sin(2\pi\nu t) + \cos(2\pi\nu t)) / (4\pi^2\nu^2 + 1)$ decays to $0$. -/
theorem tendsto_syncSol_cos_sub_steadyState (ν x₀ : ℝ) :
    Tendsto (fun t ↦
      syncSol (fun s ↦ Real.cos (2 * Real.pi * ν * s)) x₀ t -
        (2 * Real.pi * ν * Real.sin (2 * Real.pi * ν * t) +
          Real.cos (2 * Real.pi * ν * t)) / (4 * Real.pi ^ 2 * ν ^ 2 + 1))
      atTop (𝓝 0) := by
  have heq : (fun t ↦
      syncSol (fun s ↦ Real.cos (2 * Real.pi * ν * s)) x₀ t -
        (2 * Real.pi * ν * Real.sin (2 * Real.pi * ν * t) +
          Real.cos (2 * Real.pi * ν * t)) / (4 * Real.pi ^ 2 * ν ^ 2 + 1)) =
      fun t ↦ (x₀ - 1 / (4 * Real.pi ^ 2 * ν ^ 2 + 1)) * Real.exp (-t) := by
    ext t; rw [syncSol_cos_eq]; ring
  rw [heq]
  simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Discrepancy witness for line 79 of `arXiv:2406.06491v1`: at $\nu = 1/20$ and $x_0 = 0$, the
unscaled formula $(2\sin(2\pi\nu t) + \cos(2\pi\nu t)) / (4\pi^2\nu^2 + 1)$ is not asymptotic to
`syncSol`. -/
theorem not_tendsto_syncSol_cos_sub_unscaledSteadyState :
    ¬ Tendsto (fun t ↦
      syncSol (fun s ↦ Real.cos (2 * Real.pi * (1 / 20) * s)) 0 t -
        (2 * Real.sin (2 * Real.pi * (1 / 20) * t) +
          Real.cos (2 * Real.pi * (1 / 20) * t)) /
          (4 * Real.pi ^ 2 * (1 / 20 : ℝ) ^ 2 + 1))
      atTop (𝓝 0) := by
  intro hbad
  have hdiff : Tendsto (fun t ↦
      (2 * Real.pi * (1 / 20) - 2) * Real.sin (2 * Real.pi * (1 / 20) * t) /
        (4 * Real.pi ^ 2 * (1 / 20 : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
    have hsub := hbad.sub (tendsto_syncSol_cos_sub_steadyState (1 / 20) 0)
    rw [sub_zero] at hsub
    exact hsub.congr fun _ ↦ by ring
  let seq : ℕ → ℝ := fun n ↦ 5 + 20 * (n : ℝ)
  have hcomp := hdiff.comp (tendsto_atTop_add_const_left atTop 5
    (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 20) tendsto_natCast_atTop_atTop))
  let val : ℝ := (2 * Real.pi * (1 / 20) - 2) / (4 * Real.pi ^ 2 * (1 / 20 : ℝ) ^ 2 + 1)
  have hconst : (fun n : ℕ ↦
      (2 * Real.pi * (1 / 20) - 2) * Real.sin (2 * Real.pi * (1 / 20) * seq n) /
        (4 * Real.pi ^ 2 * (1 / 20 : ℝ) ^ 2 + 1)) = fun _ ↦ val := by
    ext n
    rw [show 2 * Real.pi * (1 / 20) * seq n = Real.pi / 2 + (n : ℝ) * (2 * Real.pi) by
      simp only [seq]; ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, mul_one]
  change Tendsto (fun n : ℕ ↦
      (2 * Real.pi * (1 / 20) - 2) * Real.sin (2 * Real.pi * (1 / 20) * seq n) /
        (4 * Real.pi ^ 2 * (1 / 20 : ℝ) ^ 2 + 1)) atTop (𝓝 0) at hcomp
  rw [hconst] at hcomp
  have hdenom : 0 < 4 * Real.pi ^ 2 * (1 / 20 : ℝ) ^ 2 + 1 := by positivity
  have hnum : 2 * Real.pi * (1 / 20) - 2 < 0 := by linarith [Real.pi_lt_four]
  exact (div_neg_of_neg_of_pos hnum hdenom).ne (tendsto_nhds_unique tendsto_const_nhds hcomp)

/-! ### Time-average squeeze bounds and Line 97 counterexample -/

/-- Finite-horizon squeeze bound under interval integrability: if $0 \le \phi'(x) \le M$ everywhere
and $s \mapsto \phi'(x_s(s))$ is interval-integrable on $[0, T]$ with $T > 0$, then
`timeAvgDeriv φ x_s T ∈ [0, M]`. -/
theorem timeAvgDeriv_mem_Icc_of_intervalIntegrable {φ x_s : ℝ → ℝ} {M T : ℝ}
    (hint : IntervalIntegrable (fun s ↦ deriv φ (x_s s)) volume 0 T)
    (hφ' : ∀ x : ℝ, deriv φ x ∈ Set.Icc 0 M) (hT : 0 < T) :
    timeAvgDeriv φ x_s T ∈ Set.Icc 0 M := by
  rw [timeAvgDeriv_def, Set.mem_Icc]
  refine ⟨mul_nonneg (inv_nonneg.mpr hT.le)
    (intervalIntegral.integral_nonneg_of_forall hT.le fun s ↦ (hφ' (x_s s)).1), ?_⟩
  have hle : (∫ s in 0..T, deriv φ (x_s s)) ≤ ∫ _ in 0..T, M :=
    intervalIntegral.integral_mono hT.le hint intervalIntegrable_const fun s ↦ (hφ' (x_s s)).2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  have hm := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hT.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul] at hm

/-- Finite-horizon squeeze bound under continuity on $[0, \infty)$: if $0 \le \phi'(x) \le M$
everywhere and $s \mapsto \phi'(x_s(s))$ is continuous on $[0, \infty)$, then
`timeAvgDeriv φ x_s T ∈ [0, M]` for all $T > 0$. -/
theorem timeAvgDeriv_mem_Icc_of_deriv_mem_Icc {φ x_s : ℝ → ℝ} {M T : ℝ}
    (hcont : ContinuousOn (fun s ↦ deriv φ (x_s s)) (Set.Ici 0))
    (hφ' : ∀ x : ℝ, deriv φ x ∈ Set.Icc 0 M) (hT : 0 < T) :
    timeAvgDeriv φ x_s T ∈ Set.Icc 0 M :=
  timeAvgDeriv_mem_Icc_of_intervalIntegrable
    ((hcont.mono (fun _ hs ↦ hs.1 : Set.Icc 0 T ⊆ Set.Ici 0)).intervalIntegrable_of_Icc hT.le)
    hφ' hT

/-- Asymptotic squeeze bound: if $0 \le \phi'(x) \le M$, $s \mapsto \phi'(x_s(s))$ is continuous on
$[0, \infty)$, and `HasTimeAvgDeriv φ x_s q` holds, then $q \in [0, M]$. -/
theorem mem_Icc_of_hasTimeAvgDeriv {φ x_s : ℝ → ℝ} {M q : ℝ}
    (hcont : ContinuousOn (fun s ↦ deriv φ (x_s s)) (Set.Ici 0))
    (hφ' : ∀ x : ℝ, deriv φ x ∈ Set.Icc 0 M) (hq : HasTimeAvgDeriv φ x_s q) :
    q ∈ Set.Icc 0 M :=
  isClosed_Icc.mem_of_tendsto (hasTimeAvgDeriv_iff.mp hq)
    ((eventually_gt_atTop (0 : ℝ)).mono fun _ hT ↦
      timeAvgDeriv_mem_Icc_of_deriv_mem_Icc hcont hφ' hT)

private lemma deriv_tanh_mem_Icc_zero_one (x : ℝ) : deriv Real.tanh x ∈ Set.Icc 0 1 := by
  rw [Real.deriv_tanh, Set.mem_Icc]
  exact ⟨by positivity, by rw [← Real.one_sub_tanh_sq]; linarith [sq_nonneg (Real.tanh x)]⟩

private def oscArg (t : ℝ) : ℝ := 2⁻¹ * Real.cos (Real.log (t + 1))

private lemma oscArg_mem_Ioo (t : ℝ) : oscArg t ∈ Set.Ioo (-1 : ℝ) 1 := by
  have habs : |oscArg t| ≤ 2⁻¹ := by
    rw [oscArg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    linarith [Real.abs_cos_le_one (Real.log (t + 1))]
  exact Set.mem_Ioo.mpr (abs_lt.mp (habs.trans_lt (by norm_num)))

private lemma one_sub_oscArg_sq_pos (t : ℝ) : 0 < 1 - oscArg t ^ 2 := by
  obtain ⟨hl, hu⟩ := Set.mem_Ioo.mp (oscArg_mem_Ioo t); nlinarith

private def oscTraj (t : ℝ) : ℝ := Real.artanh (oscArg t)

private def oscInputRaw (t : ℝ) : ℝ :=
  oscTraj t + (1 - oscArg t ^ 2)⁻¹ * (2⁻¹ * (-Real.sin (Real.log (t + 1)) * (t + 1)⁻¹))

private def oscInput (t : ℝ) : ℝ := oscInputRaw (max t 0)

private lemma continuous_oscInput : Continuous oscInput := by
  have hadd1 : Continuous fun t : ℝ ↦ max t 0 + 1 :=
    (continuous_id.max continuous_const).add continuous_const
  have hpos : ∀ t : ℝ, max t 0 + 1 ≠ 0 := fun t ↦ by linarith [le_max_right t 0]
  have hlog : Continuous fun t : ℝ ↦ Real.log (max t 0 + 1) := hadd1.log hpos
  have harg : Continuous fun t : ℝ ↦ oscArg (max t 0) :=
    continuous_const.mul (Real.continuous_cos.comp hlog)
  exact (Real.continuousOn_artanh.comp_continuous harg fun t ↦ oscArg_mem_Ioo (max t 0)).add
    (((continuous_const.sub (harg.pow 2)).inv₀
      fun t ↦ (one_sub_oscArg_sq_pos (max t 0)).ne').mul
      (continuous_const.mul ((Real.continuous_sin.comp hlog).neg.mul (hadd1.inv₀ hpos))))

private lemma hasDerivAt_oscTraj {t : ℝ} (ht : -1 < t) :
    HasDerivAt oscTraj (-oscTraj t + oscInputRaw t) t := by
  have ht1 : 0 < t + 1 := by linarith
  have hlog : HasDerivAt (fun s ↦ Real.log (s + 1)) (t + 1)⁻¹ t := by
    simpa using ((hasDerivAt_id t).add_const 1).log ht1.ne'
  exact (HasDerivAt.artanh (hlog.cos.const_mul 2⁻¹) (oscArg_mem_Ioo t)).congr_deriv
    (by simp only [oscInputRaw, oscArg]; ring)

private lemma syncSol_oscInput_eq_oscTraj {t : ℝ} (ht : t ∈ Set.Ici 0) :
    syncSol oscInput (oscTraj 0) t = oscTraj t := by
  refine (eq_syncSol_on_Ici continuous_oscInput.continuousOn rfl ?_ ht).symm
  intro s hs
  rw [show oscInput s = oscInputRaw s by simp [oscInput, max_eq_left (Set.mem_Ici.mp hs)]]
  exact (hasDerivAt_oscTraj (by linarith [Set.mem_Ici.mp hs])).hasDerivWithinAt

private lemma deriv_tanh_oscTraj (s : ℝ) :
    deriv Real.tanh (oscTraj s) = 7 / 8 - 8⁻¹ * Real.cos (2 * Real.log (s + 1)) := by
  rw [Real.deriv_tanh, ← Real.one_sub_tanh_sq, oscTraj, Real.tanh_artanh (oscArg_mem_Ioo s),
    oscArg, Real.cos_two_mul]; ring

private def cosTwoLogPrim (s : ℝ) : ℝ :=
  (s + 1) / 5 * (Real.cos (2 * Real.log (s + 1)) + 2 * Real.sin (2 * Real.log (s + 1)))

private lemma cosTwoLogPrim_exp_sub_one (θ : ℝ) :
    cosTwoLogPrim (Real.exp θ - 1) =
      Real.exp θ / 5 * (Real.cos (2 * θ) + 2 * Real.sin (2 * θ)) := by
  simp only [cosTwoLogPrim, sub_add_cancel, Real.log_exp]

private lemma hasDerivAt_cosTwoLogPrim {s : ℝ} (hs : -1 < s) :
    HasDerivAt cosTwoLogPrim (Real.cos (2 * Real.log (s + 1))) s := by
  have hs1 : 0 < s + 1 := by linarith
  have hadd : HasDerivAt (fun u ↦ u + 1) 1 s := by simpa using (hasDerivAt_id s).add_const 1
  have hlin : HasDerivAt (fun u ↦ (u + 1) / 5) (1 / 5) s := by convert hadd.div_const 5 using 1
  have hlog2 : HasDerivAt (fun u ↦ 2 * Real.log (u + 1)) (2 * (s + 1)⁻¹) s :=
    (show HasDerivAt (fun u ↦ Real.log (u + 1)) (s + 1)⁻¹ s by
      simpa using hadd.log hs1.ne').const_mul 2
  have hprod : HasDerivAt cosTwoLogPrim
      (1 / 5 * (Real.cos (2 * Real.log (s + 1)) + 2 * Real.sin (2 * Real.log (s + 1))) +
        (s + 1) / 5 * (-Real.sin (2 * Real.log (s + 1)) * (2 * (s + 1)⁻¹) +
          2 * (Real.cos (2 * Real.log (s + 1)) * (2 * (s + 1)⁻¹)))) s := by
    convert hlin.mul (hlog2.cos.add (hlog2.sin.const_mul 2)) using 1; ext u; rfl
  exact hprod.congr_deriv (by field_simp [hs1.ne']; ring)

private lemma integral_deriv_tanh_oscTraj {T : ℝ} (hT : 0 ≤ T) :
    (∫ s in 0..T, deriv Real.tanh (oscTraj s)) =
      7 / 8 * T - 8⁻¹ * (cosTwoLogPrim T - 1 / 5) := by
  simp_rw [deriv_tanh_oscTraj]
  have hint_cos : IntervalIntegrable (fun s ↦ Real.cos (2 * Real.log (s + 1))) volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    refine Real.continuous_cos.comp_continuousOn (continuousOn_const.mul ?_)
    exact (continuousOn_id.add continuousOn_const).log fun s hs ↦
      ne_of_gt (by dsimp; linarith [hs.1])
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hint_cos.const_mul 8⁻¹),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_cosTwoLogPrim (by rw [Set.uIcc_of_le hT] at hs; linarith [hs.1]))
      hint_cos,
    show cosTwoLogPrim 0 = 1 / 5 by simp [cosTwoLogPrim]]
  ring

/-- Counterexample to the unconditional existence claim on lines 96–98 of `arXiv:2406.06491v1`:
for $\phi = \tanh$ ($0 \le \phi'(x) \le 1$), there exist a continuous input
$c : \mathbb{R} \to \mathbb{R}$ and initial value $x_0$ such that
$\mathrm{syncSol}(c, x_0, t) = \mathrm{artanh}\bigl(\frac{1}{2}\cos(\log(t + 1))\bigr)$ for all
$t \ge 0$ and `timeAvgDeriv Real.tanh (syncSol c x₀)` has no limit as $T \to \infty$. -/
theorem exists_contOn_input_tanh_not_exists_hasTimeAvgDeriv :
    (∀ x : ℝ, deriv Real.tanh x ∈ Set.Icc 0 1) ∧
      ∃ (c : ℝ → ℝ) (x₀ : ℝ),
        Continuous c ∧
        ContinuousOn c (Set.Ici 0) ∧
        (∀ t ∈ Set.Ici 0,
          syncSol c x₀ t = Real.artanh (2⁻¹ * Real.cos (Real.log (t + 1)))) ∧
        ¬ ∃ q : ℝ, HasTimeAvgDeriv Real.tanh (syncSol c x₀) q := by
  refine ⟨deriv_tanh_mem_Icc_zero_one, oscInput, oscTraj 0, continuous_oscInput,
    continuous_oscInput.continuousOn, fun t ht ↦ syncSol_oscInput_eq_oscTraj ht, ?_⟩
  rintro ⟨q, hq⟩
  rw [hasTimeAvgDeriv_iff] at hq
  have havg : ∀ T : ℝ, 0 < T →
      timeAvgDeriv Real.tanh (syncSol oscInput (oscTraj 0)) T =
        T⁻¹ * (7 / 8 * T - 8⁻¹ * (cosTwoLogPrim T - 1 / 5)) := fun T hT ↦ by
    have hcongr : (∫ s in 0..T, deriv Real.tanh (syncSol oscInput (oscTraj 0) s)) =
        ∫ s in 0..T, deriv Real.tanh (oscTraj s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le hT.le] at hs
        rw [syncSol_oscInput_eq_oscTraj (Set.mem_Ici.mpr hs.1)]
    rw [timeAvgDeriv_def, hcongr, integral_deriv_tanh_oscTraj hT.le]
  let a : ℕ → ℝ := fun n ↦ Real.exp (((n : ℝ) + 1) * Real.pi) - 1
  let b : ℕ → ℝ := fun n ↦ Real.exp (Real.pi / 2 + (n : ℝ) * Real.pi) - 1
  have ha_top : Tendsto a atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (Real.tendsto_exp_atTop.comp
      (Tendsto.atTop_mul_const Real.pi_pos
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)))
  have hb_top : Tendsto b atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) (Real.tendsto_exp_atTop.comp
      (tendsto_atTop_add_const_left atTop (Real.pi / 2)
        (Tendsto.atTop_mul_const Real.pi_pos tendsto_natCast_atTop_atTop)))
  have ha_val : ∀ n : ℕ,
      timeAvgDeriv Real.tanh (syncSol oscInput (oscTraj 0)) (a n) = 17 / 20 := fun n ↦ by
    have han_pos : 0 < a n :=
      sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by positivity) Real.pi_pos))
    have hprim : cosTwoLogPrim (a n) = (a n + 1) / 5 := by
      rw [cosTwoLogPrim_exp_sub_one, show 2 * (((n : ℝ) + 1) * Real.pi) =
        0 + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_zero, Real.sin_zero]
      simp only [a]; ring
    rw [havg (a n) han_pos, hprim]; field_simp [han_pos.ne']; ring
  have hb_ge : ∀ n : ℕ,
      9 / 10 ≤ timeAvgDeriv Real.tanh (syncSol oscInput (oscTraj 0)) (b n) := fun n ↦ by
    have hbn_pos : 0 < b n := sub_pos.mpr (Real.one_lt_exp_iff.mpr
      (by linarith [Real.pi_pos, mul_nonneg (Nat.cast_nonneg n) Real.pi_pos.le]))
    have hprim : cosTwoLogPrim (b n) = -(b n + 1) / 5 := by
      rw [cosTwoLogPrim_exp_sub_one,
        show 2 * (Real.pi / 2 + (n : ℝ) * Real.pi) = Real.pi + (n : ℝ) * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi, Real.cos_pi, Real.sin_pi]
      simp only [b]; ring
    rw [havg (b n) hbn_pos, hprim,
      show (b n)⁻¹ * (7 / 8 * b n - 8⁻¹ * (-(b n + 1) / 5 - 1 / 5)) = 9 / 10 + (20 * b n)⁻¹ by
        field_simp [hbn_pos.ne']; ring]
    linarith [show 0 ≤ (20 * b n)⁻¹ by positivity]
  have ha_tend := hq.comp ha_top
  rw [show (timeAvgDeriv Real.tanh (syncSol oscInput (oscTraj 0)) ∘ a) = fun _ ↦ (17 / 20 : ℝ)
    from funext ha_val] at ha_tend
  linarith [tendsto_nhds_unique ha_tend tendsto_const_nhds, ge_of_tendsto' (hq.comp hb_top) hb_ge]

end Papers.arxiv_2406_06491
