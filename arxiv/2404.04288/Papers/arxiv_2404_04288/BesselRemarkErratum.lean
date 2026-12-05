module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Glenn Bruda, "On the convergence of Newton
   series and the asymptotics of finite differences", arXiv:2404.04288,
   https://arxiv.org/abs/2404.04288. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero
public import Papers.arxiv_2404_04288.FiniteDifferenceDefs
public import Papers.arxiv_2404_04288.LaplaceDefs
public import Papers.arxiv_2404_04288.LaplaceAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral

/-!
# Bessel $J_0$ Laplace Transform and Refutation of the Section 2 Remark

Establishes the improper integral convergence $\int_0^\infty J_0(t)\,dt = 1$, proves
$0 \in \mathcal{C}_L(J_0)$ and the explicit Laplace transform evaluation
$\mathcal{L}[J_0](k) = (k^2 + 1)^{-1/2}$ for $k \in \mathbb{N}$, deduces via Theorem 1's
conditional-convergence extension (`tendsto_forwardDiff_laplaceCondIntegral_zero`) that
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} \to 0$, and refutes the Section 2
remark claiming a divergent $O((\log n)^{-1/2})$ asymptotic formula, all under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2404_04288.besselJ_zero_eq_integral`: integral representation
  $J_0(t) = \frac{2}{\pi} \int_0^{\pi/2} \cos(t \sin \theta)\,d\theta$.
- `Papers.arxiv_2404_04288.tendsto_integral_besselJ_zero_atTop`: improper integral
  $\int_0^\infty J_0(t)\,dt = 1$.
- `Papers.arxiv_2404_04288.besselJ_zero_mem_laplaceCondConvSet`:
  $0 \in \mathcal{C}_L(J_0)$.
- `Papers.arxiv_2404_04288.laplaceCondIntegral_besselJ_zero`:
  $\mathcal{L}[J_0](k) = (k^2 + 1)^{-1/2}$ for $k \in \mathbb{N}$.
- `Papers.arxiv_2404_04288.tendsto_bessel_alternating_binom_sum_zero`:
  $\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} \to 0$.
- `Papers.arxiv_2404_04288.not_remark_bessel_asymptotic`: refutation of the Section 2 Bessel
  asymptotic formula.

## Source correspondence

In `manuscript.tex`:
- Section 2 Remark (`manuscript.tex:265-269`): `besselJ_zero_eq_integral`,
  `tendsto_integral_besselJ_zero_atTop`, `besselJ_zero_mem_laplaceCondConvSet`,
  `laplaceCondIntegral_besselJ_zero`, `tendsto_bessel_alternating_binom_sum_zero`,
  `not_remark_bessel_asymptotic` (see errata).

## Formalization Notes

The remark at `manuscript.tex:265-269` is refuted in its Bessel example: for
$f(z) = \mathcal{L}[J_0](z) = (1 + z^2)^{-1/2}$, we prove $0 \in \mathcal{C}_L(J_0)$ and
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} \to 0$, contradicting the claimed
asymptotic formula $1 + c_1 \sqrt{\log n} \cos(\log n + c_2) + O((\log n)^{-1/2})$.
-/

public section

namespace Papers.arxiv_2404_04288

open Complex Filter Finset MeasureTheory Set TopologicalSpace Asymptotics
open scoped Topology

/-! ### Bessel $J_0$ integral representation and improper integral -/

/-- Integral representation $J_0(t) = \frac{2}{\pi} \int_0^{\pi/2} \cos(t \sin \theta)\,d\theta$
derived from `Real.integral_exp_I_mul_cos_sub`. -/
theorem besselJ_zero_eq_integral (t : ℝ) :
    Real.besselJ 0 t =
      (2 / Real.pi) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.sin θ) := by
  have hjac := Real.integral_exp_I_mul_cos_sub t 0
  have hint_c : IntervalIntegrable (fun θ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * Real.cos θ))
      volume 0 (2 * Real.pi) := Continuous.intervalIntegrable (by fun_prop) _ _
  have hre := congrArg Complex.re (by simpa only [sub_zero] using hjac)
  rw [← Complex.reCLM_apply, ← Complex.reCLM.intervalIntegral_comp_comm hint_c] at hre
  have hintegrand :
      (fun θ : ℝ ↦ Complex.reCLM (Complex.exp (Complex.I * (t : ℂ) * Real.cos θ))) =
        fun θ : ℝ ↦ Real.cos (t * Real.cos θ) := by
    ext θ
    have harg : Complex.I * (t : ℂ) * Real.cos θ = ((t * Real.cos θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I_re]
  rw [hintegrand] at hre
  have hrh : (2 * (Real.pi : ℂ) * (Real.besselJ 0 t : ℂ)).re = 2 * Real.pi * Real.besselJ 0 t := by
    norm_cast
  rw [hrh] at hre
  have hint_r : ∀ a b : ℝ,
      IntervalIntegrable (fun θ : ℝ ↦ Real.cos (t * Real.cos θ)) volume a b := fun a b ↦
    Continuous.intervalIntegrable (by fun_prop) a b
  have h02pi : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (t * Real.cos θ) =
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ)) +
        ∫ θ in Real.pi..(2 * Real.pi), Real.cos (t * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_r 0 Real.pi)
      (hint_r Real.pi (2 * Real.pi))).symm
  have hpi2pi : ∫ θ in Real.pi..(2 * Real.pi), Real.cos (t * Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.cos (t * Real.cos θ)) (2 * Real.pi) (a := Real.pi) (b := 2 * Real.pi)
    simp only [sub_self, show 2 * Real.pi - Real.pi = Real.pi by ring] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_two_pi_sub]
  have h0pi : ∫ θ in (0 : ℝ)..Real.pi, Real.cos (t * Real.cos θ) =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.cos θ)) +
        ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (t * Real.cos θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint_r 0 (Real.pi / 2))
      (hint_r (Real.pi / 2) Real.pi)).symm
  have hfirst : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.sin θ) := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun θ : ℝ ↦ Real.cos (t * Real.cos θ)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    simp only [sub_self, sub_zero] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_pi_div_two_sub]
  have hsecond : ∫ θ in (Real.pi / 2)..Real.pi, Real.cos (t * Real.cos θ) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.sin θ) := by
    have hadd := intervalIntegral.integral_comp_add_right
      (fun θ : ℝ ↦ Real.cos (t * Real.cos θ)) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    simp only [zero_add, add_halves] at hadd
    rw [← hadd]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.cos_add_pi_div_two, mul_neg, Real.cos_neg]
  have h4 : 2 * Real.pi * Real.besselJ 0 t =
      4 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos (t * Real.sin θ) := by
    rw [← hre, h02pi, hpi2pi, h0pi, hfirst, hsecond]; ring
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at h4 ⊢
  linarith

private lemma integral_Ioc_exp_neg_mul_besselJ_zero {z R : ℝ} (hR : 0 < R) :
    ∫ t in Set.Ioc (0 : ℝ) R, Real.exp (-z * t) * Real.besselJ 0 t =
      (2 / Real.pi) *
        ∫ θ in (0 : ℝ)..(Real.pi / 2),
          ∫ t in (0 : ℝ)..R, Real.exp (-z * t) * Real.cos (t * Real.sin θ) := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) R)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
  have hμ₁ : IsFiniteMeasure μ₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hμ₂ : IsFiniteMeasure μ₂ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-z * p.1) * Real.cos (p.1 * Real.sin p.2)
  have hF_int : Integrable F (μ₁.prod μ₂) := by
    have hcont : Continuous F := by fun_prop
    rw [show μ₁.prod μ₂ =
        (volume.prod volume).restrict (Set.Ioc 0 R ×ˢ Set.Ioc 0 (Real.pi / 2)) from
      Measure.prod_restrict _ _]
    have hsub : Set.Ioc (0 : ℝ) R ×ˢ Set.Ioc (0 : ℝ) (Real.pi / 2) ⊆
        Set.Icc ((0 : ℝ), (0 : ℝ)) (R, Real.pi / 2) := by
      rw [← Set.Icc_prod_Icc]
      exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self
    exact (hcont.continuousOn.integrableOn_Icc (a := (0, 0)) (b := (R, Real.pi / 2))).mono_set
      hsub
  have hswap := (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
  have hlhs : ∫ t, (∫ θ, F (t, θ) ∂μ₂) ∂μ₁ =
      (Real.pi / 2) * ∫ t in Set.Ioc (0 : ℝ) R, Real.exp (-z * t) * Real.besselJ 0 t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    dsimp only [F, μ₂]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / 2)]
    rw [besselJ_zero_eq_integral]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hrhs : ∫ θ, (∫ t, F (t, θ) ∂μ₁) ∂μ₂ =
      ∫ θ in (0 : ℝ)..(Real.pi / 2),
        ∫ t in (0 : ℝ)..R, Real.exp (-z * t) * Real.cos (t * Real.sin θ) := by
    rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / 2)]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    dsimp only [F, μ₁]
    rw [← intervalIntegral.integral_of_le hR.le]
  rw [hlhs, hrhs] at hswap
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi] at hswap ⊢
  linarith

private lemma tendsto_integral_sin_sin_mul_tan_half_zero :
    Tendsto (fun R : ℝ ↦
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (ε / 2) (Real.pi / 4)
  have hδ0 : 0 < δ := lt_min (half_pos hε) (by positivity)
  have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
  have hδ_le2 : δ ≤ Real.pi / 4 := min_le_right _ _
  let b : ℝ := Real.pi / 2 - δ
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith [Real.pi_pos]
  have hb_lt : b < Real.pi / 2 := by dsimp only [b]; linarith
  let v : ℝ → ℝ := fun θ ↦ Real.tan (θ / 2) / Real.cos θ
  let v' : ℝ → ℝ := fun θ ↦
    ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2) * Real.cos θ +
      Real.tan (θ / 2) * Real.sin θ) / Real.cos θ ^ 2
  have hcos_pos : ∀ θ ∈ Set.Icc (0 : ℝ) b, 0 < Real.cos θ := fun θ hθ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], by linarith [hθ.2]⟩
  have hcos_half_pos : ∀ θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < Real.cos (θ / 2) := fun θ hθ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩
  have hv_deriv : ∀ θ ∈ Set.uIcc 0 b, HasDerivAt v (v' θ) θ := fun θ hθ ↦ by
    rw [Set.uIcc_of_le hb0] at hθ
    have hc1 : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    have hc2 : Real.cos (θ / 2) ≠ 0 :=
      (hcos_half_pos θ ⟨hθ.1, hθ.2.trans hb_lt.le⟩).ne'
    have htan :
        HasDerivAt (fun x ↦ Real.tan (x / 2)) ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
      have harg : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id' θ).div_const (2 : ℝ)
      simpa [Function.comp_def] using (Real.hasDerivAt_tan hc2).comp θ harg
    have hcosd : HasDerivAt Real.cos (-Real.sin θ) θ := Real.hasDerivAt_cos θ
    convert htan.div hcosd hc1 using 1
    dsimp only [v']
    ring
  have hv'_cont : ContinuousOn v' (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb0]
    have htan_cont : ContinuousOn (fun θ : ℝ ↦ Real.tan (θ / 2)) (Set.Icc 0 b) :=
      Real.continuousOn_tan.comp (by fun_prop) fun θ hθ ↦
        (hcos_half_pos θ ⟨hθ.1, hθ.2.trans hb_lt.le⟩).ne'
    have hcos_half_sq : ContinuousOn (fun θ : ℝ ↦ 1 / Real.cos (θ / 2) ^ 2) (Set.Icc 0 b) :=
      ContinuousOn.div continuousOn_const (ContinuousOn.pow (by fun_prop) 2) fun θ hθ ↦
        pow_ne_zero 2 (hcos_half_pos θ ⟨hθ.1, hθ.2.trans hb_lt.le⟩).ne'
    refine ContinuousOn.div ?_ (ContinuousOn.pow (by fun_prop) 2) fun θ hθ ↦
      pow_ne_zero 2 (hcos_pos θ hθ).ne'
    exact ((hcos_half_sq.mul continuousOn_const).mul (by fun_prop)).add
      (htan_cont.mul (by fun_prop))
  let C : ℝ := |v b| + |v 0| + ∫ θ in (0 : ℝ)..b, |v' θ|
  have hC0 : 0 ≤ C := by
    have hnn : 0 ≤ ∫ θ in (0 : ℝ)..b, |v' θ| :=
      intervalIntegral.integral_nonneg hb0 fun _ _ ↦ abs_nonneg _
    have := abs_nonneg (v b)
    have := abs_nonneg (v 0)
    linarith
  let R₀ : ℝ := max 1 ((C + 1) / (ε / 2))
  refine ⟨R₀, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have hcont_full :
      ContinuousOn (fun θ : ℝ ↦ Real.sin (R * Real.sin θ) * Real.tan (θ / 2))
        (Set.Icc 0 (Real.pi / 2)) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact Real.continuousOn_tan.comp (by fun_prop) fun θ hθ ↦
      (hcos_half_pos θ hθ).ne'
  have hint_0b : IntervalIntegrable (fun θ : ℝ ↦ Real.sin (R * Real.sin θ) * Real.tan (θ / 2))
      volume 0 b :=
    (hcont_full.mono (Set.Icc_subset_Icc_right hb_lt.le)).intervalIntegrable_of_Icc hb0
  have hint_bpi : IntervalIntegrable (fun θ : ℝ ↦ Real.sin (R * Real.sin θ) * Real.tan (θ / 2))
      volume b (Real.pi / 2) :=
    (hcont_full.mono (Set.Icc_subset_Icc_left hb0)).intervalIntegrable_of_Icc hb_lt.le
  have hsplit : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2) =
      (∫ θ in (0 : ℝ)..b, Real.sin (R * Real.sin θ) * Real.tan (θ / 2)) +
        ∫ θ in b..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_0b hint_bpi).symm
  let u : ℝ → ℝ := fun θ ↦ -Real.cos (R * Real.sin θ) / R
  let u' : ℝ → ℝ := fun θ ↦ Real.sin (R * Real.sin θ) * Real.cos θ
  have hu_deriv : ∀ θ ∈ Set.uIcc 0 b, HasDerivAt u (u' θ) θ := fun θ _ ↦ by
    have h1 : HasDerivAt (fun x ↦ R * Real.sin x) (R * Real.cos θ) θ := by
      simpa using (Real.hasDerivAt_sin θ).const_mul R
    have h2 : HasDerivAt (fun x ↦ Real.cos (R * Real.sin x))
        (-Real.sin (R * Real.sin θ) * (R * Real.cos θ)) θ :=
      (Real.hasDerivAt_cos _).comp θ h1
    convert (h2.neg.div_const R) using 1
    dsimp only [u']
    field_simp [hR_pos.ne']
  have hu'_int : IntervalIntegrable u' volume 0 b :=
    Continuous.intervalIntegrable (by fun_prop) 0 b
  have hv'_int : IntervalIntegrable v' volume 0 b := hv'_cont.intervalIntegrable
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub hu_deriv hv_deriv hu'_int hv'_int
  have huv'_int : IntervalIntegrable (fun θ ↦ u' θ * v θ) volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb0]
    have htan_cont : ContinuousOn (fun θ : ℝ ↦ Real.tan (θ / 2)) (Set.Icc 0 b) :=
      Real.continuousOn_tan.comp (by fun_prop) fun θ hθ ↦
        (hcos_half_pos θ ⟨hθ.1, hθ.2.trans hb_lt.le⟩).ne'
    have hv_cont : ContinuousOn v (Set.Icc 0 b) :=
      htan_cont.div (by fun_prop) fun θ hθ ↦ (hcos_pos θ hθ).ne'
    exact (by fun_prop : Continuous u').continuousOn.mul hv_cont
  have huv'_int2 : IntervalIntegrable (fun θ ↦ u θ * v' θ) volume 0 b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hb0]
    exact (by fun_prop : Continuous u).continuousOn.mul (by
      rw [Set.uIcc_of_le hb0] at hv'_cont; exact hv'_cont)
  have hpart1_eq : ∫ θ in (0 : ℝ)..b, Real.sin (R * Real.sin θ) * Real.tan (θ / 2) =
      (u b * v b - u 0 * v 0) - ∫ θ in (0 : ℝ)..b, u θ * v' θ := by
    rw [← hibp, intervalIntegral.integral_add huv'_int huv'_int2, add_sub_cancel_right]
    refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
    rw [Set.uIcc_of_le hb0] at hθ
    have hc : Real.cos θ ≠ 0 := (hcos_pos θ hθ).ne'
    dsimp only [u', v]
    field_simp [hc]
  have hpart1_le : |∫ θ in (0 : ℝ)..b, Real.sin (R * Real.sin θ) * Real.tan (θ / 2)| ≤ C / R := by
    have hu_le : ∀ θ : ℝ, |u θ| ≤ 1 / R := fun θ ↦ by
      dsimp only [u]
      rw [abs_div, abs_neg, abs_of_pos hR_pos]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hR_pos.le
    have hint_uv'_le : |∫ θ in (0 : ℝ)..b, u θ * v' θ| ≤ (∫ θ in (0 : ℝ)..b, |v' θ|) / R := by
      have hint2 : IntervalIntegrable (fun θ ↦ (1 / R) * |v' θ|) volume 0 b :=
        (hv'_int.norm).const_mul (1 / R)
      rw [← Real.norm_eq_abs]
      calc ‖∫ θ in (0 : ℝ)..b, u θ * v' θ‖
          ≤ ∫ θ in (0 : ℝ)..b, ‖u θ * v' θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm hb0
        _ ≤ ∫ θ in (0 : ℝ)..b, (1 / R) * |v' θ| := by
            refine intervalIntegral.integral_mono_on hb0 huv'_int2.norm hint2 fun θ _ ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hu_le θ) (abs_nonneg _)
        _ = (1 / R) * ∫ θ in (0 : ℝ)..b, |v' θ| := intervalIntegral.integral_const_mul _ _
        _ = (∫ θ in (0 : ℝ)..b, |v' θ|) / R := by ring
    rw [hpart1_eq]
    calc |(u b * v b - u 0 * v 0) - ∫ θ in (0 : ℝ)..b, u θ * v' θ|
        ≤ |u b * v b - u 0 * v 0| + |∫ θ in (0 : ℝ)..b, u θ * v' θ| := abs_sub _ _
      _ ≤ (|u b * v b| + |u 0 * v 0|) + (∫ θ in (0 : ℝ)..b, |v' θ|) / R := by
          gcongr; exact abs_sub _ _
      _ = (|u b| * |v b| + |u 0| * |v 0|) + (∫ θ in (0 : ℝ)..b, |v' θ|) / R := by
          rw [abs_mul, abs_mul]
      _ ≤ ((1 / R) * |v b| + (1 / R) * |v 0|) + (∫ θ in (0 : ℝ)..b, |v' θ|) / R := by
          gcongr
          · exact hu_le b
          · exact hu_le 0
      _ = C / R := by dsimp only [C]; ring
  have hpart1_lt : |∫ θ in (0 : ℝ)..b, Real.sin (R * Real.sin θ) * Real.tan (θ / 2)| < ε / 2 := by
    have hR2 : (C + 1) / (ε / 2) ≤ R := (le_max_right _ _).trans hR
    have hdiv_lt : C / R < ε / 2 := by
      rw [div_lt_iff₀ hR_pos]
      have h1 : C + 1 ≤ R * (ε / 2) := (div_le_iff₀ (half_pos hε)).mp hR2
      linarith
    exact hpart1_le.trans_lt hdiv_lt
  have hpart2_le : |∫ θ in b..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2)| ≤ δ := by
    have hle : ∀ θ ∈ Set.Icc b (Real.pi / 2),
        ‖Real.sin (R * Real.sin θ) * Real.tan (θ / 2)‖ ≤ 1 := fun θ hθ ↦ by
      have hθ0 : 0 ≤ θ / 2 := by linarith [hb0, hθ.1]
      have hθpi : θ / 2 ≤ Real.pi / 4 := by linarith [hθ.2]
      have htan_nn : 0 ≤ Real.tan (θ / 2) :=
        Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ0 (by linarith [Real.pi_pos])
      have htan_le : Real.tan (θ / 2) ≤ 1 := by
        have hm := Real.strictMonoOn_tan.monotoneOn
          (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
            θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
          (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
            Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) hθpi
        simpa [Real.tan_pi_div_four] using hm
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htan_nn]
      exact (mul_le_of_le_one_left htan_nn (Real.abs_sin_le_one _)).trans htan_le
    rw [← Real.norm_eq_abs]
    calc ‖∫ θ in b..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2)‖
        ≤ ∫ θ in b..(Real.pi / 2), ‖Real.sin (R * Real.sin θ) * Real.tan (θ / 2)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hb_lt.le
      _ ≤ ∫ _ in b..(Real.pi / 2), (1 : ℝ) :=
          intervalIntegral.integral_mono_on hb_lt.le hint_bpi.norm intervalIntegrable_const hle
      _ = Real.pi / 2 - b := by simp [smul_eq_mul]
      _ = δ := by dsimp only [b]; ring
  rw [Real.dist_eq, sub_zero, hsplit]
  calc |(∫ θ in (0 : ℝ)..b, Real.sin (R * Real.sin θ) * Real.tan (θ / 2)) +
          ∫ θ in b..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2)|
      ≤ |∫ θ in (0 : ℝ)..b, Real.sin (R * Real.sin θ) * Real.tan (θ / 2)| +
          |∫ θ in b..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2)| := abs_add_le _ _
    _ < ε / 2 + δ := add_lt_add_of_lt_of_le hpart1_lt hpart2_le
    _ ≤ ε / 2 + ε / 2 := by gcongr
    _ = ε := add_halves ε

/-- Improper integral convergence $\lim_{R \to \infty} \int_0^R J_0(t)\,dt = 1$. -/
theorem tendsto_integral_besselJ_zero_atTop :
    Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioc (0 : ℝ) R, Real.besselJ 0 t) atTop (𝓝 1) := by
  have hrew : ∀ R > (0 : ℝ), ∫ t in Set.Ioc (0 : ℝ) R, Real.besselJ 0 t =
      (2 / Real.pi) * ((∫ v in (0 : ℝ)..R, Real.sinc v) +
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2)) := by
    intro R hR
    have h1 := integral_Ioc_exp_neg_mul_besselJ_zero (z := 0) hR
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at h1
    rw [h1]
    congr 1
    have hinner : ∀ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
        ∫ t in (0 : ℝ)..R, Real.cos (t * Real.sin θ) =
          R * Real.sinc (R * Real.sin θ) * Real.cos θ +
            Real.sin (R * Real.sin θ) * Real.tan (θ / 2) := fun θ hθ ↦ by
      have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_mem_Ioo ⟨hθ.1, hθ.2.trans (by linarith [Real.pi_pos])⟩
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) R,
          HasDerivAt (fun x : ℝ ↦ Real.sin (x * Real.sin θ) / Real.sin θ)
            (Real.cos (t * Real.sin θ)) t := fun t _ ↦ by
        have hm : HasDerivAt (fun x : ℝ ↦ x * Real.sin θ) (1 * Real.sin θ) t :=
          (hasDerivAt_id' t).mul_const (Real.sin θ)
        have hs := (Real.hasDerivAt_sin (t * Real.sin θ)).comp t hm
        convert hs.div_const (Real.sin θ) using 1
        · simp
        · field_simp [hsin_pos.ne']
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 R)]
      simp only [zero_mul, Real.sin_zero, zero_div, sub_zero]
      have hne : R * Real.sin θ ≠ 0 := mul_ne_zero hR.ne' hsin_pos.ne'
      rw [Real.sinc_of_ne_zero hne]
      have htan : Real.tan (θ / 2) = (1 - Real.cos θ) / Real.sin θ := by
        have hc2 : Real.cos (θ / 2) ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
            by linarith [Real.pi_pos, hθ.2]⟩).ne'
        rw [Real.tan_eq_sin_div_cos]
        have hsin2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
          simpa [two_mul] using Real.sin_two_mul (θ / 2)
        have hcos2 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
          have h1 := Real.cos_two_mul' (θ / 2)
          have h2 := Real.sin_sq_add_cos_sq (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at h1
          linarith
        rw [hsin2, hcos2]
        field_simp [hc2, show Real.sin (θ / 2) ≠ 0 by
          exact (Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1],
            by linarith [Real.pi_pos, hθ.2]⟩).ne']
        ring
      rw [htan]
      field_simp [hR.ne', hsin_pos.ne']
      ring
    have hae : ∀ᵐ θ ∂volume, θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) →
        (∫ t in (0 : ℝ)..R, Real.cos (t * Real.sin θ)) =
          R * Real.sinc (R * Real.sin θ) * Real.cos θ +
            Real.sin (R * Real.sin θ) * Real.tan (θ / 2) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (Real.pi / 2))] with θ hne hθ
      rw [Set.uIoc_of_le (by positivity)] at hθ
      exact hinner θ ⟨hθ.1, lt_of_le_of_ne hθ.2 hne⟩
    rw [intervalIntegral.integral_congr_ae hae]
    have hcont1 : Continuous (fun θ : ℝ ↦ R * Real.sinc (R * Real.sin θ) * Real.cos θ) :=
      (continuous_const.mul
        (Real.continuous_sinc.comp (continuous_const.mul Real.continuous_sin))).mul
        Real.continuous_cos
    have hcont2 : ContinuousOn (fun θ : ℝ ↦ Real.sin (R * Real.sin θ) * Real.tan (θ / 2))
        (Set.Icc 0 (Real.pi / 2)) := by
      refine ContinuousOn.mul (by fun_prop) ?_
      exact Real.continuousOn_tan.comp (by fun_prop) fun θ hθ ↦
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1],
          by linarith [Real.pi_pos, hθ.2]⟩).ne'
    rw [intervalIntegral.integral_add (hcont1.intervalIntegrable 0 (Real.pi / 2))
      (hcont2.intervalIntegrable_of_Icc (by positivity))]
    congr 1
    have hsub : ∫ θ in (0 : ℝ)..(Real.pi / 2), (fun u ↦ R * Real.sinc (R * u)) (Real.sin θ) *
          Real.cos θ = ∫ u in (Real.sin 0)..(Real.sin (Real.pi / 2)), R * Real.sinc (R * u) :=
      intervalIntegral.integral_comp_mul_deriv (fun θ _ ↦ Real.hasDerivAt_sin θ)
        Real.continuous_cos.continuousOn (continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul continuous_id)))
    simp only [Real.sin_zero, Real.sin_pi_div_two] at hsub
    have hsub2 : ∫ u in (0 : ℝ)..1, R * Real.sinc (R * u) = ∫ v in (0 : ℝ)..R, Real.sinc v := by
      have hc := intervalIntegral.integral_comp_mul_left Real.sinc hR.ne' (a := 0) (b := 1)
      simp only [mul_zero, mul_one, smul_eq_mul] at hc
      rw [intervalIntegral.integral_const_mul, hc, ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    exact hsub.trans hsub2
  have htend : Tendsto (fun R : ℝ ↦ (2 / Real.pi) * ((∫ v in (0 : ℝ)..R, Real.sinc v) +
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.sin (R * Real.sin θ) * Real.tan (θ / 2)))
      atTop (𝓝 ((2 / Real.pi) * (Real.pi / 2 + 0))) :=
    tendsto_const_nhds.mul
      (TauCeti.Contour.tendsto_integral_sinc_atTop.add tendsto_integral_sin_sin_mul_tan_half_zero)
  have hlim : (2 / Real.pi) * (Real.pi / 2 + 0) = 1 := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
    ring
  rw [hlim] at htend
  refine Tendsto.congr' ?_ htend
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  exact (hrew R hR).symm

/-! ### Conditional Laplace transform of $J_0$ and refutation of the Bessel remark -/

/-- Conditional convergence of the Laplace transform of $J_0$ at $z = 0$:
$0 \in \mathcal{C}_L(J_0)$. -/
theorem besselJ_zero_mem_laplaceCondConvSet :
    (0 : ℂ) ∈ laplaceCondConvSet (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ)) := by
  have hbess : Continuous (Real.besselJ 0) := by
    simpa using Real.continuous_besselJ_natCast 0
  rw [mem_laplaceCondConvSet_iff]
  refine ⟨fun R hR ↦ ?_, (1 : ℂ), ?_⟩
  · have hcont : Continuous (fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ)) * (Real.besselJ 0 t : ℂ)) :=
      (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-0 * (t : ℂ))).mul
        (Complex.continuous_ofReal.comp hbess)
    exact hcont.integrableOn_Ioc
  · have htend := tendsto_integral_besselJ_zero_atTop.ofReal
    refine htend.congr fun R ↦ ?_
    simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
    exact (integral_ofReal (𝕜 := ℂ)).symm

/-- Explicit Laplace transform evaluation $\mathcal{L}[J_0](k) = (k^2 + 1)^{-1/2}$ for all
$k \in \mathbb{N}$ via the conditional Laplace integral. -/
theorem laplaceCondIntegral_besselJ_zero (k : ℕ) :
    laplaceCondIntegral (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ)) (k : ℂ) =
      ((Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)⁻¹ := by
  rcases k with _ | k
  · have htend : Tendsto (fun R : ℝ ↦
        ∫ t in Set.Ioc (0 : ℝ) R, Complex.exp (-(0 : ℂ) * (t : ℂ)) * (Real.besselJ 0 t : ℂ))
        atTop (𝓝 1) := by
      refine tendsto_integral_besselJ_zero_atTop.ofReal.congr fun R ↦ ?_
      simp only [neg_zero, zero_mul, Complex.exp_zero, one_mul]
      exact (integral_ofReal (𝕜 := ℂ)).symm
    rw [laplaceCondIntegral_apply, Nat.cast_zero, htend.limUnder_eq]
    norm_num
  · let z : ℝ := ((k + 1 : ℕ) : ℝ)
    have hz_pos : 0 < z := by positivity
    have hbess : Continuous (Real.besselJ 0) := by
      simpa using Real.continuous_besselJ_natCast 0
    have hmem_abs : (z : ℂ) ∈ laplaceAbsConvSet (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ)) := by
      rw [mem_laplaceAbsConvSet_iff]
      refine ((integrableOn_exp_mul_Ioi (a := -z) (neg_lt_zero.mpr hz_pos) 0).integrable.mono
        ((by fun_prop :
            Continuous fun t : ℝ ↦ Complex.exp (-(z : ℂ) * (t : ℂ))).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp hbess).aestronglyMeasurable)
        ?_)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have hre : (-(z : ℂ) * (t : ℂ)).re = -z * t := by simp [Complex.mul_re]
      rw [norm_mul, Complex.norm_exp, hre, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
      exact by
        simpa using
          mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_besselJ_natCast_le_one 0 t)
    have heq_func : laplaceCondIntegral (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ)) (z : ℂ) =
        laplaceFunc (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ)) (z : ℂ) :=
      laplaceCondIntegral_eq_laplaceFunc_of_mem_abs hmem_abs
    have hfunc_real : laplaceFunc (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ)) (z : ℂ) =
        ((∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * t) * Real.besselJ 0 t : ℝ) : ℂ) := by
      rw [laplaceFunc_apply]
      have hsub :
          (fun t : ℝ ↦ Complex.exp (-(z : ℂ) * (t : ℂ)) * (Real.besselJ 0 t : ℂ)) =
            fun t : ℝ ↦ ((Real.exp (-z * t) * Real.besselJ 0 t : ℝ) : ℂ) := by
        ext t
        rw [show (-(z : ℂ) * (t : ℂ)) = ((-z * t : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, ← Complex.ofReal_mul]
      rw [hsub]
      exact integral_ofReal
    have hfubini : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * t) * Real.besselJ 0 t =
        (2 / Real.pi) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * t) * Real.cos (t * Real.sin θ) := by
      let μ₁ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
      let μ₂ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 2))
      have hμ₂ : IsFiniteMeasure μ₂ :=
        ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      let F : ℝ × ℝ → ℝ := fun p ↦ Real.exp (-z * p.1) * Real.cos (p.1 * Real.sin p.2)
      have hF_int : Integrable F (μ₁.prod μ₂) := by
        have hdom : Integrable (fun p : ℝ × ℝ ↦ Real.exp (-z * p.1) * (1 : ℝ)) (μ₁.prod μ₂) :=
          (integrableOn_exp_mul_Ioi (a := -z) (neg_lt_zero.mpr hz_pos) 0).mul_prod
            (integrableOn_const (hs := by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        refine hdom.mono (Continuous.aestronglyMeasurable (by fun_prop)) ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_one, mul_one,
          abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
      have hswap := (integral_prod F hF_int).symm.trans (integral_prod_symm F hF_int)
      have hlhs : ∫ t, (∫ θ, F (t, θ) ∂μ₂) ∂μ₁ =
          (Real.pi / 2) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * t) * Real.besselJ 0 t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
        dsimp only [F, μ₂]
        rw [integral_const_mul, ← intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / 2),
          besselJ_zero_eq_integral]
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp [hpi]
      have hrhs : ∫ θ, (∫ t, F (t, θ) ∂μ₁) ∂μ₂ =
          ∫ θ in (0 : ℝ)..(Real.pi / 2),
            ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * t) * Real.cos (t * Real.sin θ) := by
        rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ Real.pi / 2)]
      rw [hlhs, hrhs] at hswap
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi] at hswap ⊢
      exact hswap
    have hinner : ∀ θ : ℝ,
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-z * t) * Real.cos (t * Real.sin θ) =
          z / (z ^ 2 + Real.sin θ ^ 2) := fun θ ↦ by
      let a : ℂ := -(z : ℂ) + Complex.I * (Real.sin θ : ℂ)
      have ha_re : a.re < 0 := by simp [a, hz_pos]
      have hint_c : IntegrableOn (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) (Set.Ioi (0 : ℝ)) :=
        integrableOn_exp_mul_complex_Ioi ha_re 0
      have heval := integral_exp_mul_complex_Ioi ha_re 0
      have hre := congrArg Complex.re heval
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c] at hre
      have hleft : (fun t : ℝ ↦ Complex.reCLM (Complex.exp (a * (t : ℂ)))) =
          fun t : ℝ ↦ Real.exp (-z * t) * Real.cos (t * Real.sin θ) := by
        ext t
        have hmul : a * (t : ℂ) =
            ((-z * t : ℝ) : ℂ) + ((t * Real.sin θ : ℝ) : ℂ) * Complex.I := by
          dsimp only [a]; push_cast; ring
        rw [Complex.reCLM_apply, hmul, Complex.exp_add, Complex.mul_re,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hright : (-Complex.exp (a * (0 : ℝ)) / a).re = z / (z ^ 2 + Real.sin θ ^ 2) := by
        have h0 : -Complex.exp (a * (0 : ℝ)) / a = ((z : ℂ) + Complex.I * (Real.sin θ : ℂ)) /
            ((z ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) := by
          have ha_ne : a ≠ 0 := by
            intro h; have := congrArg Complex.re h; simp [a] at this; linarith
          have hden_ne : ((z ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (by positivity : 0 < z ^ 2 + Real.sin θ ^ 2).ne'
          simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          field_simp [ha_ne, hden_ne]
          dsimp only [a]
          push_cast
          ring_nf
          rw [Complex.I_sq]
          ring
        rw [h0]
        have hcast : ((z : ℂ) + Complex.I * (Real.sin θ : ℂ)) /
            ((z ^ 2 + Real.sin θ ^ 2 : ℝ) : ℂ) =
            ((z / (z ^ 2 + Real.sin θ ^ 2) : ℝ) : ℂ) +
              ((Real.sin θ / (z ^ 2 + Real.sin θ ^ 2) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hcast]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      rw [hleft, hright] at hre
      exact hre
    have houter : ∫ θ in (0 : ℝ)..(Real.pi / 2), z / (z ^ 2 + Real.sin θ ^ 2) =
        (Real.pi / 2) * (Real.sqrt (z ^ 2 + 1))⁻¹ := by
      let r : ℝ := Real.sqrt (z ^ 2 + 1)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
      have hr_sq : r ^ 2 = z ^ 2 + 1 := Real.sq_sqrt (by positivity)
      let F : ℝ → ℝ := fun θ ↦ r⁻¹ * Real.arctan (r / z * Real.tan θ)
      have hF_eval : ∀ b ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
          ∫ θ in (0 : ℝ)..b, z / (z ^ 2 + Real.sin θ ^ 2) = F b := fun b hb ↦ by
        have hderiv : ∀ θ ∈ Set.uIcc 0 b,
            HasDerivAt F (z / (z ^ 2 + Real.sin θ ^ 2)) θ := fun θ hθ ↦ by
          rw [Set.uIcc_of_le hb.1] at hθ
          have hcos_pos : 0 < Real.cos θ :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2.trans_lt hb.2⟩
          have htan := Real.hasDerivAt_tan hcos_pos.ne'
          have harg := htan.const_mul (r / z)
          have harc : HasDerivAt (fun y ↦ Real.arctan (r / z * Real.tan y))
              (1 / (1 + (r / z * Real.tan θ) ^ 2) * (r / z * (1 / Real.cos θ ^ 2))) θ :=
            (Real.hasDerivAt_arctan _).comp θ harg
          have hmul := harc.const_mul r⁻¹
          dsimp only [F]
          convert hmul using 1
          have hden1 : 0 < z ^ 2 + Real.sin θ ^ 2 := by positivity
          have hden2 : 0 < 1 + (r / z * Real.tan θ) ^ 2 := by positivity
          rw [Real.tan_eq_sin_div_cos] at hden2 ⊢
          field_simp [hr_pos.ne', hz_pos.ne', hcos_pos.ne', hden1.ne', hden2.ne']
          have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
          rw [hr_sq]
          nlinarith [hsc]
        have hcont : ContinuousOn (fun θ : ℝ ↦ z / (z ^ 2 + Real.sin θ ^ 2)) (Set.uIcc 0 b) :=
          Continuous.continuousOn (Continuous.div continuous_const (by fun_prop)
            fun θ ↦ (by positivity : 0 < z ^ 2 + Real.sin θ ^ 2).ne')
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
        simp [F]
      have hlhs_tend :
          Tendsto (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, z / (z ^ 2 + Real.sin θ ^ 2))
            (𝓝[<] (Real.pi / 2))
            (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), z / (z ^ 2 + Real.sin θ ^ 2))) := by
        have hcont :
            Continuous (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, z / (z ^ 2 + Real.sin θ ^ 2)) :=
          intervalIntegral.continuous_primitive (fun a c ↦
            (Continuous.div continuous_const (by fun_prop)
              fun θ ↦ (by positivity : 0 < z ^ 2 + Real.sin θ ^ 2).ne').intervalIntegrable a c) 0
        exact hcont.continuousWithinAt
      have hrhs_tend : Tendsto F (𝓝[<] (Real.pi / 2)) (𝓝 ((Real.pi / 2) * r⁻¹)) := by
        have htan : Tendsto (fun b : ℝ ↦ r / z * Real.tan b) (𝓝[<] (Real.pi / 2)) atTop :=
          Tendsto.const_mul_atTop (by positivity : 0 < r / z) Real.tendsto_tan_pi_div_two
        have harc : Tendsto (fun b : ℝ ↦ Real.arctan (r / z * Real.tan b))
            (𝓝[<] (Real.pi / 2)) (𝓝 (Real.pi / 2)) :=
          (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp htan
        simpa [F, mul_comm] using harc.const_mul r⁻¹
      have hF_tend : Tendsto F (𝓝[<] (Real.pi / 2))
          (𝓝 (∫ θ in (0 : ℝ)..(Real.pi / 2), z / (z ^ 2 + Real.sin θ ^ 2))) := by
        refine hlhs_tend.congr' ?_
        filter_upwards [Ico_mem_nhdsLT (by positivity : (0 : ℝ) < Real.pi / 2)] with b hb
        exact hF_eval b hb
      exact tendsto_nhds_unique hF_tend hrhs_tend
    simp_rw [hinner] at hfubini
    have hz_cast : ((k + 1 : ℕ) : ℂ) = (z : ℂ) := by dsimp only [z]; push_cast; rfl
    rw [hz_cast, heq_func, hfunc_real, hfubini, houter]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    dsimp only [z]
    push_cast
    rfl

/-- Convergence to zero of the alternating Bessel-like binomial sum:
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} \to 0$ as $n \to \infty$. -/
theorem tendsto_bessel_alternating_binom_sum_zero :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-1 : ℝ) ^ k / Real.sqrt ((k : ℝ) ^ 2 + 1)) atTop (𝓝 0) := by
  have hcond := tendsto_forwardDiff_laplaceCondIntegral_zero besselJ_zero_mem_laplaceCondConvSet
    zero_lt_one
  have hrew : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * (-1 : ℝ) ^ k / Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) =
      ((-1 : ℂ) ^ n * forwardDiff 1 n
        (laplaceCondIntegral (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ))) 0).re := by
    intro n
    rw [forwardDiff_eq_sum, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have harg : (0 : ℂ) + (k : ℂ) * (1 : ℝ) = (k : ℂ) := by simp
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ k := by
      rw [← pow_add]
      have h2n : (-1 : ℂ) ^ (n + (n - k)) * (-1 : ℂ) ^ k = (-1 : ℂ) ^ (2 * n) := by
        rw [← pow_add, show n + (n - k) + k = 2 * n by omega]
      calc (-1 : ℂ) ^ (n + (n - k))
          = (-1 : ℂ) ^ (n + (n - k)) * ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) := by
            rw [← pow_add, ← two_mul, pow_mul]; simp
        _ = ((-1 : ℂ) ^ (n + (n - k)) * (-1 : ℂ) ^ k) * (-1 : ℂ) ^ k := by ring
        _ = (-1 : ℂ) ^ k := by rw [h2n, pow_mul]; simp
    rw [harg, laplaceCondIntegral_besselJ_zero k]
    have hterm : (-1 : ℂ) ^ n *
          ((n.choose k : ℂ) * ((Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)⁻¹ * (-1 : ℂ) ^ (n - k)) =
        ((((n.choose k : ℝ) * (-1 : ℝ) ^ k / Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)) := by
      calc (-1 : ℂ) ^ n * ((n.choose k : ℂ) * ((Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)⁻¹ *
            (-1 : ℂ) ^ (n - k))
          = (n.choose k : ℂ) * ((-1 : ℂ) ^ n * (-1 : ℂ) ^ (n - k)) *
              ((Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)⁻¹ := by ring
        _ = (n.choose k : ℂ) * (-1 : ℂ) ^ k * ((Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)⁻¹ := by
              rw [hsign]
        _ = ((((n.choose k : ℝ) * (-1 : ℝ) ^ k / Real.sqrt ((k : ℝ) ^ 2 + 1) : ℝ) : ℂ)) := by
              push_cast; rw [div_eq_mul_inv]
    rw [hterm, Complex.ofReal_re]
  simp_rw [hrew]
  rw [tendsto_zero_iff_norm_tendsto_zero] at hcond ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hcond
  rw [Real.norm_eq_abs]
  calc |((-1 : ℂ) ^ n * forwardDiff 1 n
          (laplaceCondIntegral (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ))) 0).re|
      ≤ ‖(-1 : ℂ) ^ n * forwardDiff 1 n
          (laplaceCondIntegral (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ))) 0‖ :=
        Complex.abs_re_le_norm _
    _ = ‖forwardDiff 1 n (laplaceCondIntegral (fun t : ℝ ↦ (Real.besselJ 0 t : ℂ))) 0‖ := by
        rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- There exist no real constants $c_1, c_2$ such that
$\sum_{k=0}^n \binom{n}{k} \frac{(-1)^k}{\sqrt{k^2 + 1}} =
1 + c_1 \sqrt{\log n} \cos(\log n + c_2) + O((\log n)^{-1/2})$ as $n \to \infty$. -/
theorem not_remark_bessel_asymptotic :
    ¬ ∃ c₁ c₂ : ℝ, ∃ Oterm : ℕ → ℝ,
      Oterm =O[atTop] (fun n : ℕ ↦ (Real.log n) ^ (-1 / 2 : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) * (-1 : ℝ) ^ k / Real.sqrt ((k : ℝ) ^ 2 + 1)) =
          1 + c₁ * Real.sqrt (Real.log n) * Real.cos (Real.log n + c₂) + Oterm n := by
  rintro ⟨c₁, c₂, Oterm, hO, heq⟩
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_zero : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hlog_atTop
    simpa only [Function.comp_def, neg_div] using h
  have hO_zero : Tendsto Oterm atTop (𝓝 0) := by
    obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hO
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hc ?_)
    simpa [mul_zero] using tendsto_const_nhds.mul hpow_zero.norm
  have hsum_zero := tendsto_bessel_alternating_binom_sum_zero
  rcases eq_or_ne c₁ 0 with rfl | hc₁
  · have h1 : Tendsto (fun n : ℕ ↦ 1 + (0 : ℝ) * Real.sqrt (Real.log n) *
        Real.cos (Real.log n + c₂) + Oterm n) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hO_zero
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique (hsum_zero.congr' heq) h1
    norm_num at h01
  · let seq : ℕ → ℕ := fun k ↦ Nat.ceil (Real.exp (2 * Real.pi * (k : ℝ) - c₂))
    have hseq_atTop : Tendsto seq atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro M
      obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((Real.log (max M 1) + c₂) / (2 * Real.pi))
      refine ⟨k₀, fun k hk ↦ ?_⟩
      have harg : Real.log (max (M : ℝ) 1) < 2 * Real.pi * (k : ℝ) - c₂ := by
        have hk0' : (Real.log (max M 1) + c₂) / (2 * Real.pi) < k :=
          hk₀.trans_le (Nat.cast_le.mpr hk)
        have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hk0'
        linarith
      have hexp : (M : ℝ) ≤ Real.exp (2 * Real.pi * (k : ℝ) - c₂) :=
        (le_max_left (M : ℝ) 1).trans (by
          calc (max (M : ℝ) 1) = Real.exp (Real.log (max (M : ℝ) 1)) :=
                (Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).symm
            _ ≤ Real.exp (2 * Real.pi * (k : ℝ) - c₂) := Real.exp_le_exp.mpr harg.le)
      exact Nat.cast_le.mp (hexp.trans (Nat.le_ceil _))
    have hdelta_zero : Tendsto (fun k : ℕ ↦
        Real.log (seq k : ℝ) - (2 * Real.pi * (k : ℝ) - c₂)) atTop (𝓝 0) := by
      have harg_atTop : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) - c₂) atTop atTop := by
        have h1 : Tendsto (fun k : ℕ ↦ 2 * Real.pi * (k : ℝ) + (-c₂)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.const_mul_atTop
            (by positivity : 0 < 2 * Real.pi)).atTop_add (tendsto_const_nhds (x := -c₂))
        simpa only [sub_eq_add_neg] using h1
      have hlog1p : Tendsto (fun k : ℕ ↦
          Real.log (1 + Real.exp (-(2 * Real.pi * (k : ℝ) - c₂)))) atTop (𝓝 0) := by
        have hexp0 :
            Tendsto (fun k : ℕ ↦ Real.exp (-(2 * Real.pi * (k : ℝ) - c₂))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp harg_atTop)
        simpa only [Function.comp_def, add_zero, Real.log_one] using
          (Real.continuousAt_log (by norm_num)).tendsto.comp
            ((tendsto_const_nhds (x := (1 : ℝ))).add hexp0)
      refine squeeze_zero' (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
        hlog1p
      · rw [sub_nonneg]
        calc 2 * Real.pi * (k : ℝ) - c₂
            = Real.log (Real.exp (2 * Real.pi * (k : ℝ) - c₂)) := (Real.log_exp _).symm
          _ ≤ Real.log (seq k : ℝ) :=
              Real.log_le_log (Real.exp_pos _) (Nat.le_ceil _)
      · have hceil : (seq k : ℝ) < Real.exp (2 * Real.pi * (k : ℝ) - c₂) + 1 :=
          Nat.ceil_lt_add_one (Real.exp_pos _).le
        have hpos : 0 < (seq k : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (Nat.le_ceil _)
        calc Real.log (seq k : ℝ) - (2 * Real.pi * (k : ℝ) - c₂)
            ≤ Real.log (Real.exp (2 * Real.pi * (k : ℝ) - c₂) + 1) -
                (2 * Real.pi * (k : ℝ) - c₂) := by
              gcongr
          _ = Real.log (Real.exp (2 * Real.pi * (k : ℝ) - c₂) *
                (1 + Real.exp (-(2 * Real.pi * (k : ℝ) - c₂)))) -
                (2 * Real.pi * (k : ℝ) - c₂) := by
              congr 2; rw [mul_add, mul_one, ← Real.exp_add]; simp
          _ = Real.log (1 + Real.exp (-(2 * Real.pi * (k : ℝ) - c₂))) := by
              rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
              ring
    have hcos_one : Tendsto (fun k : ℕ ↦ Real.cos (Real.log (seq k : ℝ) + c₂)) atTop (𝓝 1) := by
      have hrew : ∀ k : ℕ, Real.cos (Real.log (seq k : ℝ) + c₂) =
          Real.cos (Real.log (seq k : ℝ) - (2 * Real.pi * (k : ℝ) - c₂)) := fun k ↦ by
        have hadd : Real.log (seq k : ℝ) + c₂ =
            (Real.log (seq k : ℝ) - (2 * Real.pi * (k : ℝ) - c₂)) + (k : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [hadd, Real.cos_add_int_mul_two_pi]
      simp_rw [hrew]
      simpa only [Function.comp_def, Real.cos_zero] using
        Real.continuous_cos.continuousAt.tendsto.comp hdelta_zero
    have hsub_zero : Tendsto (fun k : ℕ ↦
        1 + c₁ * Real.sqrt (Real.log (seq k : ℝ)) * Real.cos (Real.log (seq k : ℝ) + c₂) +
          Oterm (seq k)) atTop (𝓝 0) :=
      (hsum_zero.congr' heq).comp hseq_atTop
    have hdiv_zero : Tendsto (fun k : ℕ ↦
        c₁ * Real.sqrt (Real.log (seq k : ℝ)) * Real.cos (Real.log (seq k : ℝ) + c₂))
        atTop (𝓝 (-1)) := by
      have hsub1 : Tendsto (fun k : ℕ ↦ 1 + Oterm (seq k)) atTop (𝓝 1) := by
        simpa only [add_zero, Function.comp_def] using
          (tendsto_const_nhds (x := (1 : ℝ))).add (hO_zero.comp hseq_atTop)
      have hlim := hsub_zero.sub hsub1
      rw [zero_sub] at hlim
      exact hlim.congr fun k ↦ by ring
    have hsqrt_atTop : Tendsto (fun k : ℕ ↦ Real.sqrt (Real.log (seq k : ℝ))) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (hlog_atTop.comp hseq_atTop)
    have hnorm_atTop : Tendsto (fun k : ℕ ↦
        |c₁ * Real.sqrt (Real.log (seq k : ℝ)) * Real.cos (Real.log (seq k : ℝ) + c₂)|)
        atTop atTop := by
      have hpos : Tendsto (fun k : ℕ ↦
          |c₁| * Real.sqrt (Real.log (seq k : ℝ)) * |Real.cos (Real.log (seq k : ℝ) + c₂)|)
          atTop atTop := by
        have hc_pos : 0 < |c₁| := abs_pos.mpr hc₁
        have h1 : Tendsto (fun k : ℕ ↦ |c₁| * Real.sqrt (Real.log (seq k : ℝ))) atTop atTop :=
          Tendsto.const_mul_atTop hc_pos hsqrt_atTop
        exact h1.atTop_mul_pos zero_lt_one (by simpa only [abs_one] using hcos_one.abs)
      refine hpos.congr fun k ↦ ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hnorm_lim : Tendsto (fun k : ℕ ↦
        |c₁ * Real.sqrt (Real.log (seq k : ℝ)) * Real.cos (Real.log (seq k : ℝ) + c₂)|)
        atTop (𝓝 1) := by simpa using hdiv_zero.abs
    exact not_tendsto_atTop_of_tendsto_nhds hnorm_lim hnorm_atTop

end Papers.arxiv_2404_04288
