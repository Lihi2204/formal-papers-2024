module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunlong Yang, Yanwen Zhao, Jianbo Fang,
   Yanlong Zhang, "On length-preserving and area-preserving inverse curvature flow of planar
   curves with singularities", arXiv:2404.11872, https://arxiv.org/abs/2404.11872, DOI:
   https://doi.org/10.1016/j.jde.2025.113517. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PlanarCurve.LegendreSupport
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Smooth Half-Line Heat Cutoff, Rapid Fourier Decay, and Heat-Tail Series (`arXiv:2404.11872`)

Global `C^∞` Fourier heat-mode series infrastructure on `ℝ × ℝ` for solving the support-function
heat equation `p_t = p_{θθ} + p - λ(t)` on `[0, +∞) × ℝ` with `2π`-periodic smooth initial data,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `heatCutoff`: smooth half-line exponential cutoff agreeing with `exp (-s)` for `s ≥ 0` and
  vanishing for `s ≤ -1`, with global `C^∞` smoothness and uniform derivative bounds.
* `norm_supportCoeff_le`: superpolynomial decay of real trigonometric Fourier coefficients
  `supportCosCoeff`, `supportSinCoeff` for smooth `2π`-periodic functions.
* `fourierHeatMode`, `fourierHeatTail`: global `C^∞` Fourier heat tail on `ℝ × ℝ` with
  `2π`-periodicity in `θ`, Fourier inversion at `t = 0`, global time derivative on `[0, +∞)`,
  vanishing mean and first harmonics, Parseval `L²` formula for `tail + tail''`, and uniform
  exponential decay of all spatial derivatives on `[0, +∞) × ℝ`.
-/

public section

namespace Papers.arxiv_2404_11872

open Geometry MeasureTheory Set Filter intervalIntegral
open scoped ContDiff Topology

/-! ### 1. Smooth half-line exponential cutoff -/

/-- Smooth half-line exponential cutoff `Real.smoothTransition (s + 1) * Real.exp (-s)`, equal to
`Real.exp (-s)` for `s ≥ 0` and `0` for `s ≤ -1`. -/
noncomputable def heatCutoff (s : ℝ) : ℝ :=
  Real.smoothTransition (s + 1) * Real.exp (-s)

theorem heatCutoff_def (s : ℝ) :
    heatCutoff s = Real.smoothTransition (s + 1) * Real.exp (-s) := by rfl

@[simp, grind =] theorem heatCutoff_apply (s : ℝ) :
    heatCutoff s = Real.smoothTransition (s + 1) * Real.exp (-s) := by rfl

/-- `heatCutoff` is globally `C^∞` smooth on `ℝ`. -/
theorem contDiff_heatCutoff : ContDiff ℝ ∞ heatCutoff :=
  ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.add contDiff_const)).mul
    (Real.contDiff_exp.comp contDiff_neg)

/-- `heatCutoff` is nonnegative everywhere on `ℝ`. -/
theorem heatCutoff_nonneg (s : ℝ) : 0 ≤ heatCutoff s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.exp_pos _).le

/-- On `[0, +∞)`, `heatCutoff s` equals `Real.exp (-s)`. -/
theorem heatCutoff_eq_exp {s : ℝ} (hs : 0 ≤ s) : heatCutoff s = Real.exp (-s) := by
  rw [heatCutoff_apply, Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem heatCutoff_zero : heatCutoff 0 = 1 := by
  rw [heatCutoff_eq_exp le_rfl, neg_zero, Real.exp_zero]

/-- On `(-∞, -1]`, `heatCutoff s` vanishes. -/
theorem heatCutoff_eq_zero {s : ℝ} (hs : s ≤ -1) : heatCutoff s = 0 := by
  rw [heatCutoff_apply, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

private lemma hasDerivAt_smoothTransition_add_one_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt (fun x ↦ Real.smoothTransition (x + 1)) 0 s := by
  have hd_st : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (s + 1)) (s + 1) :=
    ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable
      (by simp)).differentiableAt.hasDerivAt
  have hd_within : HasDerivWithinAt Real.smoothTransition 0 (Set.Ici 1) (s + 1) :=
    (hasDerivWithinAt_const (s + 1) (Set.Ici (1 : ℝ)) (1 : ℝ)).congr
      (fun x hx ↦ Real.smoothTransition.one_of_one_le (Set.mem_Ici.mp hx))
      (Real.smoothTransition.one_of_one_le (x := s + 1) (by linarith))
  have hderiv0 : deriv Real.smoothTransition (s + 1) = 0 :=
    UniqueDiffWithinAt.eq_deriv (Set.Ici (1 : ℝ))
      (uniqueDiffOn_Ici (1 : ℝ) (s + 1) (Set.mem_Ici.mpr (by linarith)))
      hd_st.hasDerivWithinAt hd_within
  rw [hderiv0] at hd_st
  change HasDerivAt (Real.smoothTransition ∘ fun x ↦ x + 1) 0 s
  simpa using hd_st.comp s ((hasDerivAt_id s).add_const 1)

/-- At every `s ≥ 0`, `heatCutoff` has two-sided derivative `-Real.exp (-s)`. -/
theorem hasDerivAt_heatCutoff_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt heatCutoff (-Real.exp (-s)) s := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
    change HasDerivAt (Real.exp ∘ Neg.neg) (-Real.exp (-s)) s
    simpa using (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg
  have hmul := (hasDerivAt_smoothTransition_add_one_of_nonneg hs).mul hexp
  rwa [Real.smoothTransition.one_of_one_le (by linarith), zero_mul, zero_add, one_mul] at hmul

/-- On `[0, +∞)`, `iteratedDeriv j heatCutoff s = (-1)^j * Real.exp (-s)`. -/
theorem iteratedDeriv_heatCutoff_eq_of_nonneg (j : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    iteratedDeriv j heatCutoff s = (-1 : ℝ) ^ j * Real.exp (-s) := by
  have heq : Set.EqOn (iteratedDeriv j heatCutoff)
      (fun u ↦ (-1 : ℝ) ^ j * Real.exp (-u)) (Set.Ioi 0) := fun u hu ↦ by
    have hev : heatCutoff =ᶠ[𝓝 u] fun x ↦ Real.exp (-1 * x) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun x hx ↦ by
        dsimp only
        rw [heatCutoff_eq_exp hx.le, neg_one_mul]
    rw [(hev.iteratedDeriv j).eq_of_nhds]
    simpa only [neg_one_mul] using congrFun (iteratedDeriv_exp_const_mul j (-1)) u
  exact (heq.closure (contDiff_heatCutoff.continuous_iteratedDeriv j (by simp))
    (by fun_prop : Continuous fun u ↦ (-1 : ℝ) ^ j * Real.exp (-u)))
    (by rw [closure_Ioi]; exact hs)

/-- Every derivative of `heatCutoff` is uniformly bounded on `ℝ`. -/
theorem exists_bound_iteratedDeriv_heatCutoff (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℝ, |iteratedDeriv j heatCutoff s| ≤ M := by
  have hcont : Continuous (fun s ↦ |iteratedDeriv j heatCutoff s|) :=
    (contDiff_heatCutoff.continuous_iteratedDeriv j (by simp)).abs
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M₀ 1, le_trans zero_le_one (le_max_right _ _), fun s ↦ ?_⟩
  rcases lt_or_ge s (-1) with hlt | hge1
  · have hev : heatCutoff =ᶠ[𝓝 s] 0 :=
      Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x hx ↦ heatCutoff_eq_zero hx.le
    rw [(hev.iteratedDeriv j).eq_of_nhds, iteratedDeriv_const_zero, abs_zero]
    exact le_trans zero_le_one (le_max_right _ _)
  · rcases le_or_gt s 0 with hle0 | hpos
    · have hbd := hM₀ s ⟨hge1, hle0⟩
      rw [Real.norm_eq_abs, abs_abs] at hbd
      exact le_trans hbd (le_max_left _ _)
    · rw [iteratedDeriv_heatCutoff_eq_of_nonneg j hpos.le, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul, abs_of_pos (Real.exp_pos _)]
      exact le_trans (Real.exp_le_one_iff.mpr (by linarith)) (le_max_right _ _)

/-! ### 2. Real Fourier coefficients and superpolynomial decay -/

private lemma fourierCoeffOn_two_pi_ofReal_eq (p : ℝ → ℝ) (hp : Continuous p) (s : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) s =
      (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          p θ * Real.cos (s * θ) : ℝ) : ℂ) -
        (((1 / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          p θ * Real.sin (s * θ) : ℝ) : ℂ) * Complex.I := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hker : ∀ θ : ℝ, fourier (-s) (θ : AddCircle (2 * Real.pi - 0)) • (p θ : ℂ) =
      ((p θ * Real.cos (s * θ) : ℝ) : ℂ) - ((p θ * Real.sin (s * θ) : ℝ) : ℂ) * Complex.I :=
    fun θ ↦ by
      rw [smul_eq_mul, fourier_coe_apply]
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (-s : ℤ) * (θ : ℂ) /
          ((2 * Real.pi - 0 : ℝ) : ℂ) = ((-(s * θ) : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]; ring
      rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
  rw [fourierCoeffOn_eq_integral]
  simp_rw [hker]
  rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun θ : ℝ ↦ ((p θ * Real.cos (s * θ) : ℝ) : ℂ)).intervalIntegrable
        _ _)
      ((by fun_prop : Continuous fun θ : ℝ ↦ ((p θ * Real.sin (s * θ) : ℝ) : ℂ) *
        Complex.I).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, sub_zero, Complex.real_smul]
  push_cast; ring

private lemma fourierCoeffOn_two_pi_ofReal_nat (p : ℝ → ℝ) (hp : Continuous p) (k : ℕ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) (k : ℤ) =
      (supportCosCoeff p k : ℂ) / 2 - (supportSinCoeff p k : ℂ) / 2 * Complex.I := by
  rw [fourierCoeffOn_two_pi_ofReal_eq p hp k, supportCosCoeff_def, supportSinCoeff_def]
  push_cast; ring

private lemma fourierCoeffOn_two_pi_ofReal_neg_nat (p : ℝ → ℝ) (hp : Continuous p) (k : ℕ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (p θ : ℂ)) (-(k : ℤ)) =
      (supportCosCoeff p k : ℂ) / 2 + (supportSinCoeff p k : ℂ) / 2 * Complex.I := by
  rw [fourierCoeffOn_two_pi_ofReal_eq p hp (-k), supportCosCoeff_def, supportSinCoeff_def]
  simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg, Real.sin_neg, mul_neg,
    intervalIntegral.integral_neg]
  push_cast; ring

private lemma fourierCoeffOn_cos_sin_combination (a b : ℝ) (m : ℕ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos
        (fun θ ↦ ((a * Real.cos (m * θ) + b * Real.sin (m * θ) : ℝ) : ℂ)) n =
      (Pi.single (m : ℤ) (((a : ℂ) - Complex.I * b) / 2) : ℤ → ℂ) n +
        (Pi.single (-(m : ℤ)) (((a : ℂ) + Complex.I * b) / 2) : ℤ → ℂ) n := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have heval (s : ℤ) (θ : ℝ) : fourier s (θ : AddCircle (2 * Real.pi - 0)) =
      (Real.cos (s * θ) : ℂ) + (Real.sin (s * θ) : ℂ) * Complex.I := by
    rw [fourier_coe_apply]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * s * (θ : ℂ) /
        ((2 * Real.pi - 0 : ℝ) : ℂ) = ((s * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; field_simp [hpi]; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have heq : (fun θ : ℝ ↦ ((a * Real.cos (m * θ) + b * Real.sin (m * θ) : ℝ) : ℂ)) =
      fun θ : ℝ ↦ (((a : ℂ) - Complex.I * b) / 2) *
          fourier (m : ℤ) (θ : AddCircle (2 * Real.pi - 0)) +
        (((a : ℂ) + Complex.I * b) / 2) *
          fourier (-(m : ℤ)) (θ : AddCircle (2 * Real.pi - 0)) := funext fun θ ↦ by
    rw [heval (m : ℤ) θ, heval (-(m : ℤ)) θ]
    simp only [Int.cast_natCast, Int.cast_neg, neg_mul, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination ((Real.sin (m * θ) : ℂ) * (b : ℂ)) * Complex.I_sq
  have hf (s : ℤ) : IntervalIntegrable
      (fun θ : ℝ ↦ fourier s (θ : AddCircle (2 * Real.pi - 0))) volume 0 (2 * Real.pi) :=
    ((fourier s).continuous.comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _
  rw [heq, TauCeti.fourierCoeffOn_add Real.two_pi_pos ((hf _).const_mul _) ((hf _).const_mul _),
    fourierCoeffOn.const_mul, fourierCoeffOn.const_mul,
    TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (m : ℤ) n,
    TauCeti.fourierCoeffOn_fourier Real.two_pi_pos (-(m : ℤ)) n]
  simp only [Pi.single_apply]
  split_ifs <;> ring

private lemma single_pair_small (k : ℕ) {n : ℤ} (hn : n = 0 ∨ n = 1 ∨ n = -1) (u v : ℂ) :
    (Pi.single ((k + 2 : ℕ) : ℤ) u : ℤ → ℂ) n +
      (Pi.single (-((k + 2 : ℕ) : ℤ)) v : ℤ → ℂ) n = 0 := by
  have hk2 : (2 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  rcases hn with rfl | rfl | rfl <;>
    rw [Pi.single_eq_of_ne (by linarith), Pi.single_eq_of_ne (by linarith), add_zero]

private lemma single_pair_natCast (k m : ℕ) (u v : ℂ) :
    (Pi.single ((k + 2 : ℕ) : ℤ) u : ℤ → ℂ) ((m + 2 : ℕ) : ℤ) +
      (Pi.single (-((k + 2 : ℕ) : ℤ)) v : ℤ → ℂ) ((m + 2 : ℕ) : ℤ) =
      if k = m then u else 0 := by
  have hk2 : (2 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  have hm2 : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
  rw [Pi.single_eq_of_ne (by linarith : ((m + 2 : ℕ) : ℤ) ≠ -((k + 2 : ℕ) : ℤ)), add_zero]
  by_cases h : k = m
  · subst h; simp
  · have hne : ((m + 2 : ℕ) : ℤ) ≠ ((k + 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : m + 2 ≠ k + 2)
    rw [Pi.single_eq_of_ne hne, ite_eq_right_iff.mpr fun hm ↦ absurd hm h]

private lemma single_pair_neg_natCast (k m : ℕ) (u v : ℂ) :
    (Pi.single ((k + 2 : ℕ) : ℤ) u : ℤ → ℂ) (-((m + 2 : ℕ) : ℤ)) +
      (Pi.single (-((k + 2 : ℕ) : ℤ)) v : ℤ → ℂ) (-((m + 2 : ℕ) : ℤ)) =
      if k = m then v else 0 := by
  have hk2 : (2 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
  have hm2 : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
  rw [Pi.single_eq_of_ne (by linarith : -((m + 2 : ℕ) : ℤ) ≠ ((k + 2 : ℕ) : ℤ)), zero_add]
  by_cases h : k = m
  · subst h; simp
  · have hne : -((m + 2 : ℕ) : ℤ) ≠ -((k + 2 : ℕ) : ℤ) := by
      exact_mod_cast (by omega : -((m + 2 : ℕ) : ℤ) ≠ -((k + 2 : ℕ) : ℤ))
    rw [Pi.single_eq_of_ne hne, ite_eq_right_iff.mpr fun hm ↦ absurd hm h]

/-- Superpolynomial decay of real Fourier coefficients for any smooth `2π`-periodic function. -/
theorem norm_supportCoeff_le {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ k : ℕ, 1 ≤ k → |supportCosCoeff p₀ k| + |supportSinCoeff p₀ k| ≤ C / (k : ℝ) ^ M := by
  let f : ℝ → ℂ := fun θ ↦ (p₀ θ : ℂ)
  have hf : ContDiff ℝ M f := Complex.ofRealCLM.contDiff.comp (hp.of_le (by simp))
  have hfper : Function.Periodic f (2 * Real.pi) := fun θ ↦ by simp [f, hper θ]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    (hf.continuous_iteratedDeriv M le_rfl).norm.continuousOn
  have hB_nonneg : 0 ≤ B := le_trans (norm_nonneg _) (hB 0 ⟨le_rfl, Real.two_pi_pos.le⟩)
  refine ⟨4 * B, mul_nonneg (by norm_num) hB_nonneg, fun k hk ↦ ?_⟩
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hderiv := TauCeti.fourierCoeffOn_iteratedDeriv hf hfper 0 (k : ℤ) (j := M) le_rfl
  have hbound : ‖fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) (iteratedDeriv M f)
      (k : ℤ)‖ ≤ B :=
    TauCeti.norm_fourierCoeffOn_le (lt_add_of_pos_right 0 Real.two_pi_pos) (fun x hx ↦ by
      rw [zero_add] at hx; simpa using hB x ⟨hx.1.le, hx.2⟩) (k : ℤ)
  rw [hderiv, norm_mul, norm_pow] at hbound
  have hfreq : ‖(2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) /
      (2 * (Real.pi : ℂ)))‖ = (k : ℝ) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) / (2 * (Real.pi : ℂ)) =
        Complex.I * (k : ℝ) by push_cast; field_simp [hpi],
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_natCast]
  have hcoeff_eq : fourierCoeffOn (lt_add_of_pos_right 0 Real.two_pi_pos) f (k : ℤ) =
      fourierCoeffOn Real.two_pi_pos f (k : ℤ) := by
    simp only [fourierCoeffOn_eq_integral, zero_add, sub_zero]
  rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) from by push_cast; ring] at hbound
  rw [hfreq, hcoeff_eq] at hbound
  have hk_pos : (0 : ℝ) < (k : ℝ) ^ M :=
    pow_pos (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)) M
  have hfc_le : ‖fourierCoeffOn Real.two_pi_pos f (k : ℤ)‖ ≤ B / (k : ℝ) ^ M :=
    (le_div_iff₀' hk_pos).mpr hbound
  have heval := fourierCoeffOn_two_pi_ofReal_nat p₀ hp.continuous k
  have hre : (fourierCoeffOn Real.two_pi_pos f (k : ℤ)).re = supportCosCoeff p₀ k / 2 := by
    dsimp only [f]; rw [heval]; simp
  have him : (fourierCoeffOn Real.two_pi_pos f (k : ℤ)).im = -supportSinCoeff p₀ k / 2 := by
    dsimp only [f]; rw [heval]; simp; ring
  have hcos : |supportCosCoeff p₀ k| ≤ 2 * ‖fourierCoeffOn Real.two_pi_pos f (k : ℤ)‖ := by
    calc |supportCosCoeff p₀ k| = 2 * |(fourierCoeffOn Real.two_pi_pos f (k : ℤ)).re| := by
          rw [hre, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 2 * ‖fourierCoeffOn Real.two_pi_pos f (k : ℤ)‖ := by
          gcongr; exact Complex.abs_re_le_norm _
  have hsin : |supportSinCoeff p₀ k| ≤ 2 * ‖fourierCoeffOn Real.two_pi_pos f (k : ℤ)‖ := by
    calc |supportSinCoeff p₀ k| = 2 * |(fourierCoeffOn Real.two_pi_pos f (k : ℤ)).im| := by
          rw [him, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ 2 * ‖fourierCoeffOn Real.two_pi_pos f (k : ℤ)‖ := by
          gcongr; exact Complex.abs_im_le_norm _
  linarith [show 4 * ‖fourierCoeffOn Real.two_pi_pos f (k : ℤ)‖ ≤ 4 * (B / (k : ℝ) ^ M) by gcongr,
    show 4 * (B / (k : ℝ) ^ M) = 4 * B / (k : ℝ) ^ M by ring]

/-! ### 3. Fourier heat modes and the smooth heat tail -/

/-- The `k`-th Fourier heat mode for support function `p₀` with smooth half-line cutoff in time. -/
noncomputable def fourierHeatMode (p₀ : ℝ → ℝ) (k : ℕ) (t θ : ℝ) : ℝ :=
  heatCutoff (((k : ℝ) ^ 2 - 1) * t) *
    (supportCosCoeff p₀ k * Real.cos (k * θ) + supportSinCoeff p₀ k * Real.sin (k * θ))

theorem fourierHeatMode_def (p₀ : ℝ → ℝ) (k : ℕ) (t θ : ℝ) :
    fourierHeatMode p₀ k t θ = heatCutoff (((k : ℝ) ^ 2 - 1) * t) *
      (supportCosCoeff p₀ k * Real.cos (k * θ) + supportSinCoeff p₀ k * Real.sin (k * θ)) := by
  rfl

@[simp, grind =] theorem fourierHeatMode_apply (p₀ : ℝ → ℝ) (k : ℕ) (t θ : ℝ) :
    fourierHeatMode p₀ k t θ = heatCutoff (((k : ℝ) ^ 2 - 1) * t) *
      (supportCosCoeff p₀ k * Real.cos (k * θ) + supportSinCoeff p₀ k * Real.sin (k * θ)) := by
  rfl

/-- Higher-frequency (`k ≥ 2`) Fourier heat tail solving `u_t = u_{θθ} + u` on `[0, +∞) × ℝ` and
extending smoothly to all of `ℝ × ℝ`. -/
noncomputable def fourierHeatTail (p₀ : ℝ → ℝ) (t θ : ℝ) : ℝ :=
  ∑' k : ℕ, fourierHeatMode p₀ (k + 2) t θ

theorem fourierHeatTail_def (p₀ : ℝ → ℝ) (t θ : ℝ) :
    fourierHeatTail p₀ t θ = ∑' k : ℕ, fourierHeatMode p₀ (k + 2) t θ := by rfl

@[simp, grind =] theorem fourierHeatTail_apply (p₀ : ℝ → ℝ) (t θ : ℝ) :
    fourierHeatTail p₀ t θ = ∑' k : ℕ, fourierHeatMode p₀ (k + 2) t θ := by rfl

private lemma summable_mode_weight {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (M : ℕ) :
    Summable fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ M *
      (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by
  obtain ⟨C, _, hC⟩ := norm_supportCoeff_le hp hper (M + 2)
  have hsum_inv : Summable fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective (fun _ _ h ↦ by omega)
  have hsum : Summable fun k : ℕ ↦ C / ((k + 2 : ℕ) : ℝ) ^ 2 :=
    (hsum_inv.mul_left C).congr fun k ↦ (div_eq_mul_inv C (((k + 2 : ℕ) : ℝ) ^ 2)).symm
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hsum
  have hkpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  calc ((k + 2 : ℕ) : ℝ) ^ M * (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)
      ≤ ((k + 2 : ℕ) : ℝ) ^ M * (C / ((k + 2 : ℕ) : ℝ) ^ (M + 2)) := by
        gcongr; exact hC (k + 2) (by omega)
    _ = C / ((k + 2 : ℕ) : ℝ) ^ 2 := by rw [pow_add]; field_simp [hkpos.ne']

private lemma contDiff_fourierHeatMode (p₀ : ℝ → ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (fourierHeatMode p₀ k)) :=
  (contDiff_heatCutoff.comp (contDiff_const.mul contDiff_fst)).mul
    ((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd))))

private lemma abs_iteratedDeriv_angleFactor_le (p₀ : ℝ → ℝ) (k j : ℕ) (θ : ℝ) :
    |iteratedDeriv j (fun u ↦ supportCosCoeff p₀ k * Real.cos (k * u) +
        supportSinCoeff p₀ k * Real.sin (k * u)) θ| ≤
      (k : ℝ) ^ j * (|supportCosCoeff p₀ k| + |supportSinCoeff p₀ k|) := by
  have h1 : ContDiffAt ℝ j (fun u ↦ supportCosCoeff p₀ k * Real.cos ((k : ℝ) * u)) θ :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have h2 : ContDiffAt ℝ j (fun u ↦ supportSinCoeff p₀ k * Real.sin ((k : ℝ) * u)) θ :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffAt
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul Real.contDiff_cos, iteratedDeriv_comp_const_mul Real.contDiff_sin]
  have hc := Real.abs_iteratedDeriv_cos_le_one j (k * θ)
  have hs := Real.abs_iteratedDeriv_sin_le_one j (k * θ)
  have hk_abs : |(k : ℝ)| = (k : ℝ) := abs_of_nonneg (Nat.cast_nonneg k)
  calc |supportCosCoeff p₀ k * ((k : ℝ) ^ j * iteratedDeriv j Real.cos (k * θ)) +
          supportSinCoeff p₀ k * ((k : ℝ) ^ j * iteratedDeriv j Real.sin (k * θ))|
      ≤ |supportCosCoeff p₀ k * ((k : ℝ) ^ j * iteratedDeriv j Real.cos (k * θ))| +
          |supportSinCoeff p₀ k * ((k : ℝ) ^ j * iteratedDeriv j Real.sin (k * θ))| :=
        abs_add_le _ _
    _ = |supportCosCoeff p₀ k| * ((k : ℝ) ^ j * |iteratedDeriv j Real.cos (k * θ)|) +
          |supportSinCoeff p₀ k| * ((k : ℝ) ^ j * |iteratedDeriv j Real.sin (k * θ)|) := by
        simp only [abs_mul, abs_pow, hk_abs]
    _ ≤ |supportCosCoeff p₀ k| * ((k : ℝ) ^ j * 1) +
          |supportSinCoeff p₀ k| * ((k : ℝ) ^ j * 1) := by gcongr
    _ = (k : ℝ) ^ j * (|supportCosCoeff p₀ k| + |supportSinCoeff p₀ k|) := by ring

private lemma iteratedDeriv_two_angleFactor (a b : ℝ) (m : ℕ) (θ : ℝ) :
    iteratedDeriv 2 (fun u ↦ a * Real.cos (m * u) + b * Real.sin (m * u)) θ =
      -((m : ℝ) ^ 2) * (a * Real.cos (m * θ) + b * Real.sin (m * θ)) := by
  have h1 : ContDiffAt ℝ 2 (fun u ↦ a * Real.cos ((m : ℝ) * u)) θ :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have h2 : ContDiffAt ℝ 2 (fun u ↦ b * Real.sin ((m : ℝ) * u)) θ :=
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).contDiffAt
  have hd2_cos : deriv (deriv Real.cos) = -Real.cos := by
    ext x
    rw [show deriv Real.cos = fun u ↦ -Real.sin u from funext fun u ↦ Real.deriv_cos]
    exact ((Real.hasDerivAt_sin x).neg).deriv
  have hd2_sin : deriv (deriv Real.sin) = -Real.sin := by
    ext x; rw [Real.deriv_sin, Real.deriv_cos]; rfl
  rw [iteratedDeriv_fun_add h1 h2, iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_const_mul Real.contDiff_cos, iteratedDeriv_comp_const_mul Real.contDiff_sin,
    iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    hd2_cos, hd2_sin]
  simp only [Pi.neg_apply]; ring

private lemma norm_iteratedFDeriv_proj_le (L : ℝ × ℝ →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (i : ℕ) (q : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ i (g ∘ L) q‖ ≤ |iteratedDeriv i g (L q)| := by
  rw [L.iteratedFDeriv_comp_right (hg.of_le (by simp)) q (i := i) le_rfl]
  calc ‖(iteratedFDeriv ℝ i g (L q)).compContinuousLinearMap (fun _ ↦ L)‖
      ≤ ‖iteratedFDeriv ℝ i g (L q)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ ‖iteratedFDeriv ℝ i g (L q)‖ * ∏ _ : Fin i, (1 : ℝ) := by gcongr
    _ = |iteratedDeriv i g (L q)| := by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]

private lemma exists_bound_iteratedFDeriv_fourierHeatMode (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (p₀ : ℝ → ℝ) (k : ℕ) (q : ℝ × ℝ),
      ‖iteratedFDeriv ℝ j (Function.uncurry (fourierHeatMode p₀ (k + 2))) q‖ ≤
        M * ((k + 2 : ℕ) : ℝ) ^ (2 * j) *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by
  choose B hB_nonneg hB using exists_bound_iteratedDeriv_heatCutoff
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i,
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (hB_nonneg i), fun p₀ k q ↦ ?_⟩
  let c : ℝ := ((k + 2 : ℕ) : ℝ) ^ 2 - 1
  let f : ℝ → ℝ := fun t ↦ heatCutoff (c * t)
  let g : ℝ → ℝ := fun θ ↦ supportCosCoeff p₀ (k + 2) * Real.cos ((k + 2 : ℕ) * θ) +
    supportSinCoeff p₀ (k + 2) * Real.sin ((k + 2 : ℕ) * θ)
  have hf : ContDiff ℝ ∞ f := contDiff_heatCutoff.comp (contDiff_const.mul contDiff_id)
  have hg : ContDiff ℝ ∞ g :=
    (contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)))
  have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      change ‖p.1‖ ≤ 1 * ‖p‖; rw [one_mul]; exact norm_fst_le p
  have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      change ‖p.2‖ ≤ 1 * ‖p‖; rw [one_mul]; exact norm_snd_le p
  have hc_nonneg : 0 ≤ c := by
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    nlinarith
  have hk_ge_one : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
  have hmul := norm_iteratedFDeriv_mul_le (hf.comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff)
    (hg.comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff) q (n := j) (by simp)
  have hterm : ∀ i ∈ Finset.range (j + 1),
      (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) q‖ *
          ‖iteratedFDeriv ℝ (j - i) (g ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) q‖ ≤
        (j.choose i : ℝ) * B i * ((k + 2 : ℕ) : ℝ) ^ (2 * j) *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by
    intro i hi
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hBi := hB_nonneg i
    have h1 : ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) q‖ ≤
        ((k + 2 : ℕ) : ℝ) ^ (2 * i) * B i := by
      refine (norm_iteratedFDeriv_proj_le _ hfst hf i q).trans ?_
      change |iteratedDeriv i (fun t ↦ heatCutoff (c * t)) q.1| ≤ _
      rw [iteratedDeriv_comp_const_mul (contDiff_heatCutoff.of_le (by simp)), abs_mul, abs_pow,
        abs_of_nonneg hc_nonneg]
      calc c ^ i * |iteratedDeriv i heatCutoff (c * q.1)|
          ≤ (((k + 2 : ℕ) : ℝ) ^ 2) ^ i * B i := by
            gcongr
            · exact (by dsimp only [c]; linarith)
            · exact hB i (c * q.1)
        _ = ((k + 2 : ℕ) : ℝ) ^ (2 * i) * B i := by rw [← pow_mul]
    have h2 : ‖iteratedFDeriv ℝ (j - i) (g ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) q‖ ≤
        ((k + 2 : ℕ) : ℝ) ^ (2 * (j - i)) *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by
      refine (norm_iteratedFDeriv_proj_le _ hsnd hg (j - i) q).trans ?_
      refine (abs_iteratedDeriv_angleFactor_le p₀ (k + 2) (j - i) q.2).trans ?_
      gcongr; omega
    have hpow : ((k + 2 : ℕ) : ℝ) ^ (2 * i) * ((k + 2 : ℕ) : ℝ) ^ (2 * (j - i)) =
        ((k + 2 : ℕ) : ℝ) ^ (2 * j) := by
      rw [← pow_add, show 2 * i + 2 * (j - i) = 2 * j by omega]
    calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) q‖ *
            ‖iteratedFDeriv ℝ (j - i) (g ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) q‖
        ≤ (j.choose i : ℝ) * (((k + 2 : ℕ) : ℝ) ^ (2 * i) * B i) *
            (((k + 2 : ℕ) : ℝ) ^ (2 * (j - i)) *
              (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) := by gcongr
      _ = (j.choose i : ℝ) * B i *
            (((k + 2 : ℕ) : ℝ) ^ (2 * i) * ((k + 2 : ℕ) : ℝ) ^ (2 * (j - i))) *
            (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by ring
      _ = (j.choose i : ℝ) * B i * ((k + 2 : ℕ) : ℝ) ^ (2 * j) *
            (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by rw [hpow]
  calc ‖iteratedFDeriv ℝ j (Function.uncurry (fourierHeatMode p₀ (k + 2))) q‖
      = ‖iteratedFDeriv ℝ j (fun p ↦ (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) p *
          (g ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) p) q‖ := rfl
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f ∘ ContinuousLinearMap.fst ℝ ℝ ℝ) q‖ *
            ‖iteratedFDeriv ℝ (j - i) (g ∘ ContinuousLinearMap.snd ℝ ℝ ℝ) q‖ := hmul
    _ ≤ ∑ i ∈ Finset.range (j + 1),
          (j.choose i : ℝ) * B i * ((k + 2 : ℕ) : ℝ) ^ (2 * j) *
            (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) :=
        Finset.sum_le_sum hterm
    _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B i) * ((k + 2 : ℕ) : ℝ) ^ (2 * j) *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]

/-- `Function.uncurry (fourierHeatTail p₀)` is globally `C^∞` smooth on `ℝ × ℝ`, and every
derivative `iteratedFDeriv ℝ j` is uniformly bounded on `ℝ × ℝ`. -/
theorem contDiff_and_bound_fourierHeatTail {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) :
    ContDiff ℝ ∞ (Function.uncurry (fourierHeatTail p₀)) ∧
      ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × ℝ,
        ‖iteratedFDeriv ℝ j (Function.uncurry (fourierHeatTail p₀)) q‖ ≤ C := by
  choose M hM_nonneg hM using exists_bound_iteratedFDeriv_fourierHeatMode
  let v : ℕ → ℕ → ℝ := fun j k ↦ M j * ((k + 2 : ℕ) : ℝ) ^ (2 * j) *
    (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)
  have hv : ∀ j : ℕ, Summable (v j) := fun j ↦ by
    simpa only [v, mul_assoc] using (summable_mode_weight hp hper (2 * j)).mul_left (M j)
  refine ⟨contDiff_tsum (N := (⊤ : ℕ∞)) (fun k ↦ contDiff_fourierHeatMode p₀ (k + 2))
      (fun j _ ↦ hv j) (fun j k q _ ↦ hM j p₀ k q),
    fun j ↦ ⟨∑' k, v j k, tsum_nonneg fun k ↦ by
      have hMj := hM_nonneg j; dsimp only [v]; positivity, fun q ↦ ?_⟩⟩
  have heq := iteratedFDeriv_tsum_apply (N := (⊤ : ℕ∞))
    (fun k ↦ contDiff_fourierHeatMode p₀ (k + 2))
    (fun m _ ↦ hv m) (fun m k p _ ↦ hM m p₀ k p) (k := j) (by simp) q
  change ‖iteratedFDeriv ℝ j (fun p ↦ ∑' k : ℕ,
      Function.uncurry (fourierHeatMode p₀ (k + 2)) p) q‖ ≤ ∑' k, v j k
  rw [heq]
  have hsum_norm : Summable fun k ↦
      ‖iteratedFDeriv ℝ j (Function.uncurry (fourierHeatMode p₀ (k + 2))) q‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hM j p₀ k q) (hv j)
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    (hsum_norm.tsum_le_tsum (fun k ↦ hM j p₀ k q) (hv j))

/-- Global `C^∞` smoothness of `Function.uncurry (fourierHeatTail p₀)` on `ℝ × ℝ`. -/
theorem contDiff_fourierHeatTail {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) :
    ContDiff ℝ ∞ (Function.uncurry (fourierHeatTail p₀)) :=
  (contDiff_and_bound_fourierHeatTail hp hper).1

/-- `fourierHeatTail p₀ t` is `2π`-periodic in `θ` for every `t : ℝ`. -/
theorem periodic_fourierHeatTail (p₀ : ℝ → ℝ) (t : ℝ) :
    Function.Periodic (fourierHeatTail p₀ t) (2 * Real.pi) := fun θ ↦ by
  simp only [fourierHeatTail_apply, fourierHeatMode_apply]
  congr 1 with k
  have harg : ((k + 2 : ℕ) : ℝ) * (θ + 2 * Real.pi) =
      ((k + 2 : ℕ) : ℝ) * θ + (k + 2 : ℕ) * (2 * Real.pi) := by ring
  rw [harg, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

private lemma fourierCoeffOn_tsum_two_pi {f : ℕ → ℝ → ℝ} {M : ℕ → ℝ}
    (hf : ∀ k, Continuous (f k)) (hM : Summable M) (hbd : ∀ k θ, |f k θ| ≤ M k) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ ((∑' k : ℕ, f k θ : ℝ) : ℂ)) n =
      ∑' k : ℕ, fourierCoeffOn Real.two_pi_pos (fun θ ↦ (f k θ : ℂ)) n := by
  let F : ℕ → ℝ → ℂ := fun k θ ↦
    fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • (f k θ : ℂ)
  have hF_meas : ∀ k, AEStronglyMeasurable (F k)
      (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := fun k ↦
    (((fourier (-n)).continuous.comp (AddCircle.continuous_mk' _)).smul
      (Complex.continuous_ofReal.comp (hf k))).aestronglyMeasurable
  have h_bound : ∀ k, ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) → ‖F k θ‖ ≤ M k := fun k ↦
    Filter.Eventually.of_forall fun θ _ ↦ by
      dsimp only [F]
      rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hbd k θ
  have h_lim : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc 0 (2 * Real.pi) →
      HasSum (fun k ↦ F k θ)
        (fourier (-n) (θ : AddCircle (2 * Real.pi - 0)) • ((∑' k : ℕ, f k θ : ℝ) : ℂ)) :=
    Filter.Eventually.of_forall fun θ _ ↦ by
      have hs : Summable fun k : ℕ ↦ f k θ :=
        Summable.of_norm_bounded hM fun k ↦ by simpa only [Real.norm_eq_abs] using hbd k θ
      simpa only [F, smul_eq_mul, Complex.ofRealCLM_apply] using
        (Complex.ofRealCLM.hasSum hs.hasSum).mul_left
          (fourier (-n) (θ : AddCircle (2 * Real.pi - 0)))
  have hint := intervalIntegral.hasSum_integral_of_dominated_convergence (fun k _ ↦ M k) hF_meas
    h_bound (Filter.Eventually.of_forall fun _ _ ↦ hM) intervalIntegrable_const h_lim
  have hsmul : HasSum (fun k ↦ fourierCoeffOn Real.two_pi_pos (fun θ ↦ (f k θ : ℂ)) n)
      (fourierCoeffOn Real.two_pi_pos (fun θ ↦ ((∑' k : ℕ, f k θ : ℝ) : ℂ)) n) := by
    simpa only [fourierCoeffOn_eq_integral] using hint.const_smul (1 / (2 * Real.pi - 0 : ℝ))
  exact hsmul.tsum_eq.symm

private lemma fourierCoeffOn_fourierHeatTail {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (t : ℝ) (n : ℤ) :
    fourierCoeffOn Real.two_pi_pos (fun θ ↦ (fourierHeatTail p₀ t θ : ℂ)) n =
      ∑' k : ℕ, ((heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t) : ℝ) : ℂ) *
        ((Pi.single ((k + 2 : ℕ) : ℤ) (((supportCosCoeff p₀ (k + 2) : ℂ) -
            Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) : ℤ → ℂ) n +
          (Pi.single (-((k + 2 : ℕ) : ℤ)) (((supportCosCoeff p₀ (k + 2) : ℂ) +
            Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) : ℤ → ℂ) n) := by
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_iteratedDeriv_heatCutoff 0
  have htsum := fourierCoeffOn_tsum_two_pi
    (f := fun k θ ↦ fourierHeatMode p₀ (k + 2) t θ)
    (M := fun k ↦ B * (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|))
    (fun k ↦ (contDiff_fourierHeatMode p₀ (k + 2)).continuous.comp
      (continuous_const.prodMk continuous_id))
    (by simpa using (summable_mode_weight hp hper 0).mul_left B)
    (fun k θ ↦ by
      have h0 : |heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)| ≤ B := by
        simpa only [iteratedDeriv_zero] using hB ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)
      have h1 := abs_iteratedDeriv_angleFactor_le p₀ (k + 2) 0 θ
      simp only [iteratedDeriv_zero, pow_zero, one_mul] at h1
      rw [fourierHeatMode_apply, abs_mul]
      exact mul_le_mul h0 h1 (abs_nonneg _) hB_nonneg) n
  simp_rw [fourierHeatTail_apply]
  rw [htsum]
  congr 1 with k
  let c : ℝ := heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)
  have heq : (fun θ ↦ (fourierHeatMode p₀ (k + 2) t θ : ℂ)) = fun θ ↦
      (((c * supportCosCoeff p₀ (k + 2)) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
        (c * supportSinCoeff p₀ (k + 2)) * Real.sin (((k + 2 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
    funext θ; simp only [c, fourierHeatMode_apply]; congr 1; ring
  rw [heq, fourierCoeffOn_cos_sin_combination (c * supportCosCoeff p₀ (k + 2))
    (c * supportSinCoeff p₀ (k + 2)) (k + 2) n]
  simp only [c, Pi.single_apply, Complex.ofReal_mul]
  split_ifs <;> ring

private lemma summable_fourierHeatTail_slice {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (t θ : ℝ) :
    Summable fun k : ℕ ↦ fourierHeatMode p₀ (k + 2) t θ := by
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_iteratedDeriv_heatCutoff 0
  refine Summable.of_norm_bounded (by simpa using (summable_mode_weight hp hper 0).mul_left B)
    fun k ↦ ?_
  have h0 : |heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)| ≤ B := by
    simpa only [iteratedDeriv_zero] using hB ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)
  have h1 := abs_iteratedDeriv_angleFactor_le p₀ (k + 2) 0 θ
  simp only [iteratedDeriv_zero, pow_zero, one_mul] at h1
  rw [Real.norm_eq_abs, fourierHeatMode_apply, abs_mul]
  exact mul_le_mul h0 h1 (abs_nonneg _) hB_nonneg

/-- Fourier inversion at `t = 0`: `a₀ + a₁ cos θ + b₁ sin θ + fourierHeatTail p₀ 0 θ = p₀ θ`. -/
theorem fourierHeatTail_at_zero {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (θ : ℝ) :
    supportMean p₀ + supportCosCoeff p₀ 1 * Real.cos θ +
        supportSinCoeff p₀ 1 * Real.sin θ + fourierHeatTail p₀ 0 θ = p₀ θ := by
  let q_low : ℝ → ℝ := fun u ↦ supportMean p₀ + supportCosCoeff p₀ 1 * Real.cos u +
    supportSinCoeff p₀ 1 * Real.sin u
  let q : ℝ → ℝ := fun u ↦ q_low u + fourierHeatTail p₀ 0 u
  have htail_cont : Continuous (fourierHeatTail p₀ 0) :=
    ((contDiff_fourierHeatTail hp hper).comp (contDiff_const.prodMk contDiff_id)).continuous
  have hq_cont : Continuous q := (by fun_prop : Continuous q_low).add htail_cont
  have hq_per : Function.Periodic q (2 * Real.pi) := fun u ↦ by
    dsimp only [q, q_low]
    rw [Real.cos_add_two_pi, Real.sin_add_two_pi, periodic_fourierHeatTail p₀ 0 u]
  have hcoeff : ∀ n : ℤ, fourierCoeffOn Real.two_pi_pos (fun u ↦ (q u : ℂ)) n =
      fourierCoeffOn Real.two_pi_pos (fun u ↦ (p₀ u : ℂ)) n := fun n ↦ by
    have hq_split : fourierCoeffOn Real.two_pi_pos (fun u ↦ (q u : ℂ)) n =
        fourierCoeffOn Real.two_pi_pos (fun u ↦ (q_low u : ℂ)) n +
          fourierCoeffOn Real.two_pi_pos (fun u ↦ (fourierHeatTail p₀ 0 u : ℂ)) n := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ (q_low u : ℂ)) volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous fun u : ℝ ↦ (q_low u : ℂ)).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun u : ℝ ↦ (fourierHeatTail p₀ 0 u : ℂ))
          volume 0 (2 * Real.pi) :=
        (Complex.continuous_ofReal.comp htail_cont).intervalIntegrable _ _
      simpa only [q, Complex.ofReal_add] using
        TauCeti.fourierCoeffOn_add Real.two_pi_pos h1 h2 n
    have hlow_eval : fourierCoeffOn Real.two_pi_pos (fun u ↦ (q_low u : ℂ)) n =
        (Pi.single (0 : ℤ) (supportMean p₀ : ℂ) : ℤ → ℂ) n +
          (Pi.single (1 : ℤ) (((supportCosCoeff p₀ 1 : ℂ) -
            Complex.I * (supportSinCoeff p₀ 1 : ℂ)) / 2) : ℤ → ℂ) n +
          (Pi.single (-1 : ℤ) (((supportCosCoeff p₀ 1 : ℂ) +
            Complex.I * (supportSinCoeff p₀ 1 : ℂ)) / 2) : ℤ → ℂ) n := by
      have h0 : fourierCoeffOn Real.two_pi_pos (fun _ : ℝ ↦ (supportMean p₀ : ℂ)) n =
          (Pi.single (0 : ℤ) (supportMean p₀ : ℂ) : ℤ → ℂ) n := by
        simpa using TauCeti.fourierCoeffOn_const_add_mul_fourier Real.two_pi_pos
          (supportMean p₀ : ℂ) 0 0 n
      have h1 := fourierCoeffOn_cos_sin_combination (supportCosCoeff p₀ 1)
        (supportSinCoeff p₀ 1) 1 n
      simp only [Nat.cast_one] at h1
      have hqlow_eq : (fun u : ℝ ↦ (q_low u : ℂ)) = fun u : ℝ ↦ (supportMean p₀ : ℂ) +
          ((supportCosCoeff p₀ 1 * Real.cos ((1 : ℕ) * u) +
            supportSinCoeff p₀ 1 * Real.sin ((1 : ℕ) * u) : ℝ) : ℂ) :=
        funext fun u ↦ by simp only [q_low, Nat.cast_one, one_mul, Complex.ofReal_add]; ring
      have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (supportMean p₀ : ℂ)) volume 0 (2 * Real.pi) :=
        continuous_const.intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun u : ℝ ↦
          ((supportCosCoeff p₀ 1 * Real.cos ((1 : ℕ) * u) +
            supportSinCoeff p₀ 1 * Real.sin ((1 : ℕ) * u) : ℝ) : ℂ))
          volume 0 (2 * Real.pi) :=
        (by fun_prop : Continuous fun u : ℝ ↦
          ((supportCosCoeff p₀ 1 * Real.cos ((1 : ℕ) * u) +
            supportSinCoeff p₀ 1 * Real.sin ((1 : ℕ) * u) : ℝ) : ℂ)).intervalIntegrable _ _
      rw [hqlow_eq, TauCeti.fourierCoeffOn_add Real.two_pi_pos hc1 hc2 n, h0]
      simp only [Nat.cast_one] at h1 ⊢
      rw [h1, add_assoc]
    have htail_eval : fourierCoeffOn Real.two_pi_pos (fun u ↦ (fourierHeatTail p₀ 0 u : ℂ)) n =
        ∑' k : ℕ, ((Pi.single ((k + 2 : ℕ) : ℤ) (((supportCosCoeff p₀ (k + 2) : ℂ) -
            Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) : ℤ → ℂ) n +
          (Pi.single (-((k + 2 : ℕ) : ℤ)) (((supportCosCoeff p₀ (k + 2) : ℂ) +
            Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) : ℤ → ℂ) n) := by
      rw [fourierCoeffOn_fourierHeatTail hp hper 0 n]
      congr 1 with k
      rw [mul_zero, heatCutoff_zero, Complex.ofReal_one, one_mul]
    rw [hq_split, hlow_eval, htail_eval]
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rcases m with _ | _ | m
      · rw [Nat.cast_zero]
        rw [tsum_congr fun k ↦ single_pair_small k (Or.inl rfl) _ _, tsum_zero]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ 1),
          Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ -1), add_zero, add_zero, add_zero,
          fourierCoeffOn_eq_integral, supportMean_def]
        simp [sub_zero, Complex.real_smul, intervalIntegral.integral_ofReal]
      · rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
        rw [tsum_congr fun k ↦ single_pair_small k (Or.inr (Or.inl rfl)) _ _, tsum_zero]
        have hnat1 := fourierCoeffOn_two_pi_ofReal_nat p₀ hp.continuous 1
        rw [Nat.cast_one] at hnat1
        rw [show (Pi.single (0 : ℤ) (supportMean p₀ : ℂ) : ℤ → ℂ) 1 = 0 by simp,
          show (Pi.single (-1 : ℤ) _ : ℤ → ℂ) 1 = 0 by simp,
          Pi.single_eq_same, zero_add, add_zero, add_zero, hnat1]
        ring
      · have hm2 : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        change _ = fourierCoeffOn Real.two_pi_pos (fun u ↦ (p₀ u : ℂ)) ((m + 2 : ℕ) : ℤ)
        rw [tsum_congr fun k ↦ single_pair_natCast k m _ _, tsum_ite_eq,
          Pi.single_eq_of_ne (by linarith : ((m + 2 : ℕ) : ℤ) ≠ 0),
          Pi.single_eq_of_ne (by linarith : ((m + 2 : ℕ) : ℤ) ≠ 1),
          Pi.single_eq_of_ne (by linarith : ((m + 2 : ℕ) : ℤ) ≠ -1),
          zero_add, zero_add, zero_add, fourierCoeffOn_two_pi_ofReal_nat p₀ hp.continuous (m + 2)]
        ring
    · rcases m with _ | _ | m
      · rw [Nat.cast_zero, neg_zero]
        rw [tsum_congr fun k ↦ single_pair_small k (Or.inl rfl) _ _, tsum_zero]
        rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ 1),
          Pi.single_eq_of_ne (by decide : (0 : ℤ) ≠ -1), add_zero, add_zero, add_zero,
          fourierCoeffOn_eq_integral, supportMean_def]
        simp [sub_zero, Complex.real_smul, intervalIntegral.integral_ofReal]
      · rw [show (-((0 + 1 : ℕ) : ℤ)) = -1 from rfl]
        rw [tsum_congr fun k ↦ single_pair_small k (Or.inr (Or.inr rfl)) _ _, tsum_zero]
        have hneg1 := fourierCoeffOn_two_pi_ofReal_neg_nat p₀ hp.continuous 1
        rw [Nat.cast_one] at hneg1
        rw [show (Pi.single (0 : ℤ) (supportMean p₀ : ℂ) : ℤ → ℂ) (-1) = 0 by simp,
          show (Pi.single (1 : ℤ) _ : ℤ → ℂ) (-1) = 0 by simp,
          Pi.single_eq_same, zero_add, zero_add, add_zero, hneg1]
        ring
      · have hm2 : (2 : ℤ) ≤ ((m + 2 : ℕ) : ℤ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        change _ = fourierCoeffOn Real.two_pi_pos (fun u ↦ (p₀ u : ℂ)) (-((m + 2 : ℕ) : ℤ))
        rw [tsum_congr fun k ↦ single_pair_neg_natCast k m _ _, tsum_ite_eq,
          Pi.single_eq_of_ne (by linarith : -((m + 2 : ℕ) : ℤ) ≠ 0),
          Pi.single_eq_of_ne (by linarith : -((m + 2 : ℕ) : ℤ) ≠ 1),
          Pi.single_eq_of_ne (by linarith : -((m + 2 : ℕ) : ℤ) ≠ -1),
          zero_add, zero_add, zero_add,
          fourierCoeffOn_two_pi_ofReal_neg_nat p₀ hp.continuous (m + 2)]
        ring
  have heq_Icc := TauCeti.eqOn_Icc_of_fourierCoeffOn_eq Real.two_pi_pos
    (Complex.continuous_ofReal.comp hq_cont).continuousOn
    (Complex.continuous_ofReal.comp hp.continuous).continuousOn hcoeff
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  have hmem : θ - m • (2 * Real.pi) ∈ Set.Icc 0 (2 * Real.pi) := by
    rw [zsmul_eq_mul]
    have hfl := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) Real.two_pi_pos.le
    have hceil := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi)))
      Real.two_pi_pos
    rw [div_mul_cancel₀ _ Real.two_pi_pos.ne'] at hfl hceil
    exact ⟨by linarith, by linarith⟩
  have hres := congrArg Complex.re (heq_Icc hmem)
  simp only [Function.comp_apply, Complex.ofReal_re] at hres
  rwa [hq_per.sub_zsmul_eq m, hper.sub_zsmul_eq m] at hres

private lemma iterDeriv_fourierHeatTail_eq {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (t : ℝ) (j : ℕ) :
    (iteratedDeriv j (fourierHeatTail p₀ t)) = fun θ ↦
      ∑' k : ℕ, iteratedDeriv j (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ := by
  obtain ⟨B, hB_nonneg, hB⟩ := exists_bound_iteratedDeriv_heatCutoff 0
  have hbd : ∀ (m k : ℕ) (u : ℝ),
      ‖iteratedDeriv m (fun x ↦ fourierHeatMode p₀ (k + 2) t x) u‖ ≤
        B * ((k + 2 : ℕ) : ℝ) ^ m *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := fun m k u ↦ by
    have h0 : |heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)| ≤ B := by
      simpa only [iteratedDeriv_zero] using hB ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)
    have h1 := abs_iteratedDeriv_angleFactor_le p₀ (k + 2) m u
    rw [Real.norm_eq_abs, show (fun x ↦ fourierHeatMode p₀ (k + 2) t x) = fun x ↦
        heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t) *
          (supportCosCoeff p₀ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * x) +
            supportSinCoeff p₀ (k + 2) * Real.sin (((k + 2 : ℕ) : ℝ) * x)) from rfl,
      iteratedDeriv_const_mul_field, abs_mul]
    calc |heatCutoff _| * _ ≤ B * (((k + 2 : ℕ) : ℝ) ^ m *
            (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) :=
          mul_le_mul h0 h1 (abs_nonneg _) hB_nonneg
      _ = _ := by ring
  induction j with
  | zero => funext θ; simp [fourierHeatTail_apply]
  | succ j ih =>
    funext θ
    rw [iteratedDeriv_succ, ih]
    let g : ℕ → ℝ → ℝ := fun k u ↦ iteratedDeriv j (fun x ↦ fourierHeatMode p₀ (k + 2) t x) u
    have hcd : ∀ k : ℕ, ContDiff ℝ ∞ (fun x ↦ fourierHeatMode p₀ (k + 2) t x) := fun k ↦
      (contDiff_fourierHeatMode p₀ (k + 2)).comp (contDiff_const.prodMk contDiff_id)
    have hderiv_eq : deriv (fun θ ↦ ∑' k : ℕ, g k θ) θ = ∑' k : ℕ, deriv (g k) θ :=
      deriv_tsum_apply
        (by simpa only [mul_assoc] using (summable_mode_weight hp hper (j + 1)).mul_left B)
        (fun k ↦ (hcd k).differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j))
        (fun k u ↦ by
          change ‖deriv (iteratedDeriv j (fun x ↦ fourierHeatMode p₀ (k + 2) t x)) u‖ ≤ _
          rw [← iteratedDeriv_succ, show B * (((k + 2 : ℕ) : ℝ) ^ (j + 1) *
              (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) =
            B * ((k + 2 : ℕ) : ℝ) ^ (j + 1) *
              (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) by ring]
          exact hbd (j + 1) k u)
        (Summable.of_norm_bounded
          (by simpa only [mul_assoc] using (summable_mode_weight hp hper j).mul_left B)
          (fun k ↦ hbd j k 0)) θ
    rw [hderiv_eq]
    congr 1 with k
    exact (congrFun iteratedDeriv_succ θ).symm

/-- For every `t ≥ 0` and `θ : ℝ`, `fourierHeatTail p₀` solves `u_t = u_{θθ} + u`. -/
theorem hasDerivAt_fourierHeatTail_time {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) :
    HasDerivAt (fun s ↦ fourierHeatTail p₀ s θ)
      (deriv (deriv (fourierHeatTail p₀ t)) θ + fourierHeatTail p₀ t θ) t := by
  obtain ⟨B₁, _, hB₁⟩ := exists_bound_iteratedDeriv_heatCutoff 1
  let g : ℕ → ℝ → ℝ := fun k s ↦ fourierHeatMode p₀ (k + 2) s θ
  let g' : ℕ → ℝ → ℝ := fun k s ↦
    ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * deriv heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * s)) *
      (supportCosCoeff p₀ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
        supportSinCoeff p₀ (k + 2) * Real.sin (((k + 2 : ℕ) : ℝ) * θ))
  have hg : ∀ k s, HasDerivAt (g k) (g' k s) s := fun k s ↦ by
    have hdc : HasDerivAt (fun x ↦ ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * x))
        ((((k + 2 : ℕ) : ℝ) ^ 2 - 1)) s := by simpa using (hasDerivAt_id s).const_mul _
    have hdh : HasDerivAt heatCutoff (deriv heatCutoff (((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * s)))
        (((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * s)) :=
      ((contDiff_heatCutoff.differentiable (by simp)).differentiableAt).hasDerivAt
    exact ((hdh.scomp s hdc).mul_const _).congr_deriv (by simp only [g']; ring)
  have hg' : ∀ k s, ‖g' k s‖ ≤ B₁ * ((k + 2 : ℕ) : ℝ) ^ 2 *
      (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := fun k s ↦ by
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hc_nonneg : 0 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 - 1 := by nlinarith
    have hc_le : ((k + 2 : ℕ) : ℝ) ^ 2 - 1 ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by linarith
    have h1 : |deriv heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * s)| ≤ B₁ := by
      simpa only [iteratedDeriv_one] using hB₁ ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * s)
    have h2 := abs_iteratedDeriv_angleFactor_le p₀ (k + 2) 0 θ
    simp only [iteratedDeriv_zero, pow_zero, one_mul] at h2
    rw [Real.norm_eq_abs]; dsimp only [g']; rw [abs_mul, abs_mul, abs_of_nonneg hc_nonneg]
    calc _ ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * B₁ *
            (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|) := by gcongr
      _ = _ := by ring
  have htsum := hasDerivAt_tsum
    (by simpa only [mul_assoc] using (summable_mode_weight hp hper 2).mul_left B₁)
    hg hg' (summable_fourierHeatTail_slice hp hper 0 θ) t
  have h2 : deriv (deriv (fourierHeatTail p₀ t)) θ =
      ∑' k : ℕ, iteratedDeriv 2 (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ := by
    rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
    exact congrFun (iterDeriv_fourierHeatTail_eq hp hper t 2) θ
  obtain ⟨B₀, hB₀_nonneg, hB₀⟩ := exists_bound_iteratedDeriv_heatCutoff 0
  have hs_mode : Summable fun k : ℕ ↦
      iteratedDeriv 2 (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ :=
    Summable.of_norm_bounded
      (by simpa only [mul_assoc] using (summable_mode_weight hp hper 2).mul_left B₀) fun k ↦ by
      have h0 : |heatCutoff ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)| ≤ B₀ := by
        simpa only [iteratedDeriv_zero] using hB₀ ((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)
      rw [Real.norm_eq_abs]
      simp_rw [fourierHeatMode_apply]
      rw [iteratedDeriv_const_mul_field, abs_mul]
      calc |heatCutoff _| * _ ≤ B₀ * (((k + 2 : ℕ) : ℝ) ^ 2 *
              (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) :=
            mul_le_mul h0 (abs_iteratedDeriv_angleFactor_le p₀ (k + 2) 2 θ)
              (abs_nonneg _) hB₀_nonneg
        _ = _ := by ring
  have h_eq : ∑' k : ℕ, g' k t =
      deriv (deriv (fourierHeatTail p₀ t)) θ + fourierHeatTail p₀ t θ := by
    rw [h2, fourierHeatTail_apply, ← hs_mode.tsum_add (summable_fourierHeatTail_slice hp hper t θ)]
    congr 1 with k
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hct : 0 ≤ (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t := mul_nonneg (by nlinarith) ht
    dsimp only [g']
    simp_rw [fourierHeatMode_apply]
    rw [(hasDerivAt_heatCutoff_of_nonneg hct).deriv, iteratedDeriv_const_mul_field,
      heatCutoff_eq_exp hct, iteratedDeriv_two_angleFactor]
    ring
  rwa [h_eq] at htsum

/-- Uniform exponential decay of all spatial derivatives of `fourierHeatTail p₀` on `[0, +∞) × ℝ`.
-/
theorem abs_iteratedDeriv_fourierHeatTail_le {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ t ≥ 0, ∀ θ : ℝ, |iteratedDeriv j (fourierHeatTail p₀ t) θ| ≤ C * Real.exp (-3 * t) := by
  refine ⟨∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ j *
      (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|),
    tsum_nonneg fun k ↦ by positivity, fun t ht θ ↦ ?_⟩
  rw [congrFun (iterDeriv_fourierHeatTail_eq hp hper t j) θ]
  have hterm : ∀ k : ℕ, ‖iteratedDeriv j (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ‖ ≤
      (((k + 2 : ℕ) : ℝ) ^ j *
        (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) * Real.exp (-3 * t) := by
    intro k
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hct : 0 ≤ (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t := mul_nonneg (by nlinarith) ht
    have h3t : 3 * t ≤ (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t :=
      mul_le_mul_of_nonneg_right (by nlinarith) ht
    rw [Real.norm_eq_abs]
    simp_rw [fourierHeatMode_apply]
    rw [iteratedDeriv_const_mul_field, abs_mul, heatCutoff_eq_exp hct,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)) * _
        ≤ Real.exp (-3 * t) * (((k + 2 : ℕ) : ℝ) ^ j *
            (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) :=
          mul_le_mul (Real.exp_le_exp.mpr (by linarith))
            (abs_iteratedDeriv_angleFactor_le p₀ (k + 2) j θ) (abs_nonneg _) (Real.exp_pos _).le
      _ = _ := by ring
  have hsum_maj : Summable fun k : ℕ ↦ (((k + 2 : ℕ) : ℝ) ^ j *
      (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) * Real.exp (-3 * t) :=
    (summable_mode_weight hp hper j).mul_right (Real.exp (-3 * t))
  have hsum_lhs : Summable fun k : ℕ ↦
      iteratedDeriv j (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ :=
    Summable.of_norm_bounded hsum_maj hterm
  rw [← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, iteratedDeriv j (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ‖
      ≤ ∑' k : ℕ, ‖iteratedDeriv j (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ‖ :=
        norm_tsum_le_tsum_norm hsum_lhs.norm
    _ ≤ ∑' k : ℕ, (((k + 2 : ℕ) : ℝ) ^ j *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) * Real.exp (-3 * t) :=
        hsum_lhs.norm.tsum_le_tsum hterm hsum_maj
    _ = _ := tsum_mul_right

/-- `fourierHeatTail p₀ t` has vanishing mean and first harmonics for every `t : ℝ`. -/
theorem fourierHeatTail_supportMean_and_firstHarmonics_zero {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (t : ℝ) :
    supportMean (fourierHeatTail p₀ t) = 0 ∧
      supportCosCoeff (fourierHeatTail p₀ t) 1 = 0 ∧
      supportSinCoeff (fourierHeatTail p₀ t) 1 = 0 := by
  have htail_cont : Continuous (fourierHeatTail p₀ t) :=
    ((contDiff_fourierHeatTail hp hper).comp (contDiff_const.prodMk contDiff_id)).continuous
  have h0_c : fourierCoeffOn Real.two_pi_pos (fun θ ↦ (fourierHeatTail p₀ t θ : ℂ)) 0 = 0 := by
    rw [fourierCoeffOn_fourierHeatTail hp hper t 0]
    simp_rw [single_pair_small _ (Or.inl rfl) _ _, mul_zero, tsum_zero]
  have h1_c : fourierCoeffOn Real.two_pi_pos (fun θ ↦ (fourierHeatTail p₀ t θ : ℂ)) 1 = 0 := by
    rw [fourierCoeffOn_fourierHeatTail hp hper t 1]
    simp_rw [single_pair_small _ (Or.inr (Or.inl rfl)) _ _, mul_zero, tsum_zero]
  have h0' : (supportMean (fourierHeatTail p₀ t) : ℂ) = 0 := by
    rw [← h0_c, fourierCoeffOn_eq_integral, supportMean_def]
    simp [sub_zero, Complex.real_smul, intervalIntegral.integral_ofReal]
  have h1' : (supportCosCoeff (fourierHeatTail p₀ t) 1 : ℂ) / 2 -
      (supportSinCoeff (fourierHeatTail p₀ t) 1 : ℂ) / 2 * Complex.I = 0 := by
    simpa only [Nat.cast_one, h1_c] using
      (fourierCoeffOn_two_pi_ofReal_nat (fourierHeatTail p₀ t) htail_cont 1).symm
  have hre : supportCosCoeff (fourierHeatTail p₀ t) 1 / 2 = 0 := by
    simpa using congrArg Complex.re h1'
  have him : -(supportSinCoeff (fourierHeatTail p₀ t) 1 / 2) = 0 := by
    simpa using congrArg Complex.im h1'
  exact ⟨by exact_mod_cast h0', by linarith, by linarith⟩

/-- Parseval `L²` series identity for `fourierHeatTail p₀ t + (fourierHeatTail p₀ t)''` at `t ≥ 0`.
-/
theorem integral_sq_add_deriv_deriv_fourierHeatTail {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ Real.pi * (1 - ((k + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        Real.exp (-2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t) *
        (supportCosCoeff p₀ (k + 2) ^ 2 + supportSinCoeff p₀ (k + 2) ^ 2))
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ) ^ 2) := by
  let q : ℝ → ℝ := fun θ ↦ fourierHeatTail p₀ t θ + deriv (deriv (fourierHeatTail p₀ t)) θ
  have htail_cd : ContDiff ℝ ∞ (fourierHeatTail p₀ t) :=
    (contDiff_fourierHeatTail hp hper).comp (contDiff_const.prodMk contDiff_id)
  have hq_cont : Continuous q :=
    htail_cd.continuous.add ((htail_cd.continuous_iteratedDeriv 2 (by simp)).congr
      (fun θ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]))
  have hqL2 : MemLp (fun θ ↦ (q θ : ℂ)) 2 (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    (memLp_two_iff_integrable_sq_norm
      (Complex.continuous_ofReal.comp hq_cont).aestronglyMeasurable).mpr
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).mp
        (((Complex.continuous_ofReal.comp hq_cont).norm.pow 2).intervalIntegrable 0 (2 * Real.pi)))
  have hP : HasSum (fun n : ℤ ↦
        2 * Real.pi * ‖fourierCoeffOn Real.two_pi_pos (fun θ ↦ (q θ : ℂ)) n‖ ^ 2)
      (∫ θ in (0 : ℝ)..(2 * Real.pi), q θ ^ 2) := by
    convert (hasSum_sq_fourierCoeffOn Real.two_pi_pos hqL2).mul_left (2 * Real.pi) using 1
    simp [smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp [Real.pi_ne_zero]
  let w : ℕ → ℝ := fun k ↦
    (1 - ((k + 2 : ℕ) : ℝ) ^ 2) * Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t))
  let term : ℕ → ℝ → ℝ := fun k θ ↦ w k *
    (supportCosCoeff p₀ (k + 2) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
      supportSinCoeff p₀ (k + 2) * Real.sin (((k + 2 : ℕ) : ℝ) * θ))
  have hq_eq : ∀ θ, q θ = ∑' k : ℕ, term k θ := fun θ ↦ by
    have h2 : deriv (deriv (fourierHeatTail p₀ t)) θ =
        ∑' k : ℕ, iteratedDeriv 2 (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      exact congrFun (iterDeriv_fourierHeatTail_eq hp hper t 2) θ
    have hs_mode : Summable fun k : ℕ ↦
        iteratedDeriv 2 (fun u ↦ fourierHeatMode p₀ (k + 2) t u) θ :=
      Summable.of_norm_bounded (summable_mode_weight hp hper 2) fun k ↦ by
        have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
        have hct : 0 ≤ (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t := mul_nonneg (by nlinarith) ht
        rw [Real.norm_eq_abs]
        simp_rw [fourierHeatMode_apply]
        rw [iteratedDeriv_const_mul_field, abs_mul, heatCutoff_eq_exp hct,
          abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t)) * _
            ≤ 1 * (((k + 2 : ℕ) : ℝ) ^ 2 *
                (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|)) :=
              mul_le_mul (Real.exp_le_one_iff.mpr (by linarith))
                (abs_iteratedDeriv_angleFactor_le p₀ (k + 2) 2 θ) (abs_nonneg _) zero_le_one
          _ = _ := one_mul _
    dsimp only [q]
    rw [fourierHeatTail_apply, h2, ← (summable_fourierHeatTail_slice hp hper t θ).tsum_add hs_mode]
    congr 1 with k
    have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
    have hct : 0 ≤ (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t := mul_nonneg (by nlinarith) ht
    simp_rw [fourierHeatMode_apply]
    rw [iteratedDeriv_const_mul_field, heatCutoff_eq_exp hct, iteratedDeriv_two_angleFactor]
    dsimp only [term, w]; ring
  have hcoeff_q (n : ℤ) : fourierCoeffOn Real.two_pi_pos (fun θ ↦ (q θ : ℂ)) n =
      ∑' k : ℕ, (w k : ℂ) *
        ((Pi.single ((k + 2 : ℕ) : ℤ) (((supportCosCoeff p₀ (k + 2) : ℂ) -
            Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) : ℤ → ℂ) n +
          (Pi.single (-((k + 2 : ℕ) : ℤ)) (((supportCosCoeff p₀ (k + 2) : ℂ) +
            Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) : ℤ → ℂ) n) := by
    rw [show (fun θ ↦ (q θ : ℂ)) = fun θ ↦ ((∑' k : ℕ, term k θ : ℝ) : ℂ) from
        funext fun θ ↦ by rw [hq_eq θ],
      fourierCoeffOn_tsum_two_pi (M := fun k ↦ ((k + 2 : ℕ) : ℝ) ^ 2 *
          (|supportCosCoeff p₀ (k + 2)| + |supportSinCoeff p₀ (k + 2)|))
        (fun k ↦ by dsimp only [term]; fun_prop) (summable_mode_weight hp hper 2) (fun k θ ↦ by
          have hk2 : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k + 2)
          have hct : 0 ≤ (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t := mul_nonneg (by nlinarith) ht
          have h1_le : |w k| ≤ ((k + 2 : ℕ) : ℝ) ^ 2 := by
            dsimp only [w]
            rw [abs_mul, abs_of_nonpos (by nlinarith), neg_sub, abs_of_pos (Real.exp_pos _)]
            calc (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t))
                ≤ ((k + 2 : ℕ) : ℝ) ^ 2 * 1 :=
                  mul_le_mul (by linarith) (Real.exp_le_one_iff.mpr (by linarith))
                    (Real.exp_pos _).le (by positivity)
              _ = _ := mul_one _
          have h2_le := abs_iteratedDeriv_angleFactor_le p₀ (k + 2) 0 θ
          simp only [iteratedDeriv_zero, pow_zero, one_mul] at h2_le
          dsimp only [term]; rw [abs_mul]
          exact mul_le_mul h1_le h2_le (abs_nonneg _) (by positivity)) n]
    congr 1 with k
    have hteq : (fun θ ↦ (term k θ : ℂ)) = fun θ ↦
        (((w k * supportCosCoeff p₀ (k + 2)) * Real.cos (((k + 2 : ℕ) : ℝ) * θ) +
          (w k * supportSinCoeff p₀ (k + 2)) * Real.sin (((k + 2 : ℕ) : ℝ) * θ) : ℝ) : ℂ) := by
      funext θ; dsimp only [term]; congr 1; ring
    rw [hteq, fourierCoeffOn_cos_sin_combination (w k * supportCosCoeff p₀ (k + 2))
      (w k * supportSinCoeff p₀ (k + 2)) (k + 2) n]
    simp only [Pi.single_apply, Complex.ofReal_mul]
    split_ifs <;> ring
  let g : ℤ → ℝ := fun n ↦ 2 * Real.pi * ‖fourierCoeffOn Real.two_pi_pos (fun θ ↦ (q θ : ℂ)) n‖ ^ 2
  obtain ⟨hpos, hneg⟩ := summable_int_iff_summable_nat_and_neg.mp hP.summable
  have hS : (∑' k : ℕ, g k) + (∑' k : ℕ, g (-k)) - g 0 = ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ ^ 2 :=
    (hpos.hasSum.of_nat_of_neg hneg.hasSum).unique hP
  have hs1 : HasSum (fun k : ℕ ↦ g ((k + 2 : ℕ) : ℤ)) ((∑' k : ℕ, g k) - (g 0 + g 1)) := by
    rw [hasSum_nat_add_iff (f := fun k : ℕ ↦ g (k : ℤ)) 2, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, sub_add_cancel]
    exact hpos.hasSum
  have hs2 : HasSum (fun k : ℕ ↦ g (-((k + 2 : ℕ) : ℤ)))
      ((∑' k : ℕ, g (-k)) - (g 0 + g (-1))) := by
    rw [hasSum_nat_add_iff (f := fun k : ℕ ↦ g (-k)) 2, Finset.sum_range_succ,
      Finset.sum_range_one, Nat.cast_zero, neg_zero, Nat.cast_one, sub_add_cancel]
    exact hneg.hasSum
  have hq0 : g 0 = 0 := by
    simp only [g, hcoeff_q 0]
    simp_rw [single_pair_small _ (Or.inl rfl) _ _, mul_zero, tsum_zero, norm_zero, sq, mul_zero]
  have hq1 : g 1 = 0 := by
    simp only [g, hcoeff_q 1]
    simp_rw [single_pair_small _ (Or.inr (Or.inl rfl)) _ _, mul_zero, tsum_zero, norm_zero, sq,
      mul_zero]
  have hqm1 : g (-1) = 0 := by
    simp only [g, hcoeff_q (-1)]
    simp_rw [single_pair_small _ (Or.inr (Or.inr rfl)) _ _, mul_zero, tsum_zero, norm_zero, sq,
      mul_zero]
  have hnorm_sub (x y : ℝ) : ‖((x : ℂ) - Complex.I * (y : ℂ)) / 2‖ ^ 2 = (x ^ 2 + y ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, show ((x : ℂ) - Complex.I * (y : ℂ)) / 2 =
        ⟨x / 2, -y / 2⟩ by apply Complex.ext <;> simp [div_eq_mul_inv], Complex.normSq_mk]
    ring
  have hnorm_add (x y : ℝ) : ‖((x : ℂ) + Complex.I * (y : ℂ)) / 2‖ ^ 2 = (x ^ 2 + y ^ 2) / 4 := by
    rw [← Complex.normSq_eq_norm_sq, show ((x : ℂ) + Complex.I * (y : ℂ)) / 2 =
        ⟨x / 2, y / 2⟩ by apply Complex.ext <;> simp [div_eq_mul_inv], Complex.normSq_mk]
    ring
  convert hs1.add hs2 using 1
  · funext k
    have hc_pos : fourierCoeffOn Real.two_pi_pos (fun θ ↦ (q θ : ℂ)) ((k + 2 : ℕ) : ℤ) =
        (w k : ℂ) * (((supportCosCoeff p₀ (k + 2) : ℂ) -
          Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) := by
      rw [hcoeff_q ((k + 2 : ℕ) : ℤ)]
      simp_rw [single_pair_natCast _ k, mul_ite, mul_zero, tsum_ite_eq]
    have hc_neg : fourierCoeffOn Real.two_pi_pos (fun θ ↦ (q θ : ℂ)) (-((k + 2 : ℕ) : ℤ)) =
        (w k : ℂ) * (((supportCosCoeff p₀ (k + 2) : ℂ) +
          Complex.I * (supportSinCoeff p₀ (k + 2) : ℂ)) / 2) := by
      rw [hcoeff_q (-((k + 2 : ℕ) : ℤ))]
      simp_rw [single_pair_neg_natCast _ k, mul_ite, mul_zero, tsum_ite_eq]
    dsimp only [g]
    rw [hc_pos, hc_neg, norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, hnorm_sub, hnorm_add]
    have hw_sq : w k ^ 2 = (1 - ((k + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        Real.exp (-2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t) := by
      dsimp only [w]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    rw [hw_sq]; ring
  · linarith [hS, hq0, hq1, hqm1]

/-- Parseval `L²` formula for `β(t, θ) = p(t, θ) + p_{θθ}(t, θ)` when `p(t, θ) = a₀(t) +
a₁ cos θ + b₁ sin θ + fourierHeatTail p₀ t θ`. -/
theorem integral_sq_beta_fourierHeat {p₀ : ℝ → ℝ} (hp : ContDiff ℝ ∞ p₀)
    (hper : Function.Periodic p₀ (2 * Real.pi)) (a₀ : ℝ → ℝ) (a₁ b₁ : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun k : ℕ ↦ Real.pi * (1 - ((k + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        Real.exp (-2 * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * t) *
        (supportCosCoeff p₀ (k + 2) ^ 2 + supportSinCoeff p₀ (k + 2) ^ 2))
      ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          (let p := fun u ↦ a₀ t + a₁ * Real.cos u + b₁ * Real.sin u + fourierHeatTail p₀ t u
           p θ + deriv (deriv p) θ) ^ 2) - 2 * Real.pi * (a₀ t) ^ 2) := by
  let tail := fourierHeatTail p₀ t
  let q : ℝ → ℝ := fun θ ↦ tail θ + deriv (deriv tail) θ
  have htail_cd : ContDiff ℝ ∞ tail :=
    (contDiff_fourierHeatTail hp hper).comp (contDiff_const.prodMk contDiff_id)
  have htail_per : Function.Periodic tail (2 * Real.pi) := periodic_fourierHeatTail p₀ t
  have hq_cont : Continuous q :=
    htail_cd.continuous.add ((htail_cd.continuous_iteratedDeriv 2 (by simp)).congr
      (fun θ ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one]))
  have hmean_q : ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ = 0 := by
    have hmean_tail := (fourierHeatTail_supportMean_and_firstHarmonics_zero hp hper t).1
    rw [supportMean_def] at hmean_tail
    have h0_tail : ∫ θ in (0 : ℝ)..(2 * Real.pi), tail θ = 0 :=
      (mul_eq_zero.mp hmean_tail).resolve_left (by positivity)
    obtain ⟨_, htail'⟩ := contDiff_infty_iff_deriv.mp htail_cd
    obtain ⟨hdtail', htail''⟩ := contDiff_infty_iff_deriv.mp htail'
    have h0_d2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), deriv (deriv tail) θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ ↦ (hdtail' θ).hasDerivAt)
        (htail''.continuous.intervalIntegrable _ _),
        show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, htail_per.deriv 0, sub_self]
    simp_rw [q]
    rw [intervalIntegral.integral_add (htail_cd.continuous.intervalIntegrable _ _)
      (htail''.continuous.intervalIntegrable _ _), h0_tail, h0_d2, add_zero]
  have hp_eq : ∀ θ, (let p := fun u ↦ a₀ t + a₁ * Real.cos u + b₁ * Real.sin u + tail u
      p θ + deriv (deriv p) θ) = a₀ t + q θ := fun θ ↦ by
    dsimp only
    let h₁ : ℝ → ℝ := fun u ↦ a₀ t + a₁ * Real.cos u + b₁ * Real.sin u
    have hh1 : ContDiff ℝ ∞ h₁ := by fun_prop
    have hd1 : deriv (fun u ↦ h₁ u + tail u) = fun u ↦ deriv h₁ u + deriv tail u := funext fun u ↦
      deriv_add (hh1.differentiable (by simp) u) (htail_cd.differentiable (by simp) u)
    have hd2 : deriv (deriv (fun u ↦ h₁ u + tail u)) θ =
        deriv (deriv h₁) θ + deriv (deriv tail) θ := by
      rw [hd1]
      exact deriv_add ((contDiff_infty_iff_deriv.mp hh1).2.differentiable (by simp) θ)
        ((contDiff_infty_iff_deriv.mp htail_cd).2.differentiable (by simp) θ)
    have hd_h1 : ∀ u, HasDerivAt h₁ (-a₁ * Real.sin u + b₁ * Real.cos u) u := fun u ↦
      (((hasDerivAt_const u (a₀ t)).add ((Real.hasDerivAt_cos u).const_mul a₁)).add
        ((Real.hasDerivAt_sin u).const_mul b₁)).congr_deriv (by ring)
    have hh1_d1 : deriv h₁ = fun u ↦ -a₁ * Real.sin u + b₁ * Real.cos u :=
      funext fun u ↦ (hd_h1 u).deriv
    have hh1_d2 : deriv (deriv h₁) θ = -(a₁ * Real.cos θ + b₁ * Real.sin θ) := by
      rw [hh1_d1]
      exact ((((Real.hasDerivAt_sin θ).const_mul (-a₁)).add
        ((Real.hasDerivAt_cos θ).const_mul b₁)).congr_deriv (by ring)).deriv
    rw [hd2, hh1_d2]; dsimp only [h₁, q]; ring
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (let p := fun u ↦ a₀ t + a₁ * Real.cos u + b₁ * Real.sin u + tail u
       p θ + deriv (deriv p) θ) ^ 2 =
      2 * Real.pi * (a₀ t) ^ 2 + ∫ θ in (0 : ℝ)..(2 * Real.pi), q θ ^ 2 := by
    simp_rw [hp_eq]
    rw [show (fun θ ↦ (a₀ t + q θ) ^ 2) =
        fun θ ↦ (a₀ t ^ 2 + 2 * a₀ t * q θ) + q θ ^ 2 from funext fun _ ↦ by ring,
      intervalIntegral.integral_add (f := fun θ ↦ a₀ t ^ 2 + 2 * a₀ t * q θ) (g := fun θ ↦ q θ ^ 2)
        ((by fun_prop : Continuous fun θ ↦ a₀ t ^ 2 + 2 * a₀ t * q θ).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ ↦ q θ ^ 2).intervalIntegrable _ _),
      intervalIntegral.integral_add (f := fun _ ↦ a₀ t ^ 2) (g := fun θ ↦ 2 * a₀ t * q θ)
        (continuous_const.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ ↦ 2 * a₀ t * q θ).intervalIntegrable _ _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hmean_q]
    simp only [sub_zero, smul_eq_mul, mul_zero, add_zero]
  rw [hint_eq, add_sub_cancel_left]
  exact integral_sq_add_deriv_deriv_fourierHeatTail hp hper ht

end Papers.arxiv_2404_11872
