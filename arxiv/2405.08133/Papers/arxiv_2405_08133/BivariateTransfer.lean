module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torin Greenwood, Tristan Larson,
   "Asymptotics of bivariate algebraico-logarithmic generating functions", arXiv:2405.08133,
   https://arxiv.org/abs/2405.08133. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_08133.ImplicitCurve
public import Papers.arxiv_2405_08133.UnivariateIntegrals
public import Papers.arxiv_2405_08133.VSaddleIntegral

import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import PaperLib.Combinatorics.Analytic.LogarithmicSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.CircleIntegral
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Uniform Bivariate Algebraico-Logarithmic Transfer

Uniform bivariate coefficient extraction for `A(x, y) * logHIntegrand H α β x y` under
`SmoothMinimalCritical H p q lam R₁ R₂` and its `A = 1` specialization, proved under standard
Lean axioms by combining Cauchy reduction to the `y`-circle `sphere 0 q`, off-arc exponential
bounds, uniform Cauchy-product logarithmic transfer in `x` along `implicitCritX`, and uniform
Fourier–Laplace saddle-point integration in `v`.

## Main declarations

- `SmoothMinimalCritical.bivarCoeff_mul_logHIntegrand_eq_circleIntegral`: Cauchy reduction of
  `bivarCoeff (fun x y ↦ A x y * logHIntegrand H α β x y) r s` to the `y`-circle integral over
  `[-π, π]`.
- `SmoothMinimalCritical.bivarCoeff_mul_logHIntegrand_asymptotic`: uniform asymptotic transfer
  with analytic amplitude `A(x, y)` for `|r - λ s| ≤ B`.
- `SmoothMinimalCritical.bivarCoeff_logHIntegrand_asymptotic`: `A = 1` specialization for
  `logHIntegrand H α β`.

## Source correspondence

- Section 3 (`\label{sec:bivariate}`, `FPSAC-Logarithmic-arXiv.tex`): Steps 1–4 and core engine
  of `\label{thm:logH}`.

## Formalization Notes

- None in this module (the standing `SmoothMinimalCritical` hypotheses and normalized
  `errCoeffDivGamma` exponents are inherited from `Defs.lean`).
-/

public section

namespace Papers.arxiv_2405_08133

open Complex Filter MeasureTheory Metric Set Topology
open scoped Nat

namespace SmoothMinimalCritical

variable {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}

/-! ### Shared radial logarithm helpers -/

private theorem eq_of_exp_eq_one_on_ball {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hdiff : DifferentiableOn ℂ f (ball 0 r)) (hf0 : f 0 = 0)
    (hexp : ∀ x ∈ ball (0 : ℂ) r, Complex.exp (f x) = 1) :
    ∀ x ∈ ball (0 : ℂ) r, f x = 0 := by
  have hfderiv : ∀ z ∈ ball (0 : ℂ) r, fderivWithin ℂ f (ball 0 r) z = 0 := fun z hz ↦ by
    have h0 := ((hdiff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.cexp
      ).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) fun x hx ↦
        (hexp x hx).symm) |>.unique (hasDerivAt_const z (1 : ℂ))
    rw [fderivWithin_of_isOpen isOpen_ball hz]; ext
    exact (mul_eq_zero.mp h0).resolve_left (Complex.exp_ne_zero _)
  exact fun x hx ↦ ((convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero hdiff hfderiv hx
    (mem_ball_self hr)).trans hf0

private theorem ofReal_mul_mem_ball' {t r : ℝ} {z : ℂ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hz : z ∈ ball (0 : ℂ) r) : (t : ℂ) * z ∈ ball (0 : ℂ) r := by
  rw [mem_ball, dist_zero_right, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht1).trans_lt (by simpa [dist_zero_right] using hz)

private theorem mul_one_add_div_lt' {a r : ℝ} (ha : 0 ≤ a) (har : a < r) :
    (1 + (r - a) / (2 * r)) * a < r := by
  have hdiv : a / (2 * r) ≤ 1 / 2 :=
    (div_le_div_iff₀ (mul_pos two_pos (ha.trans_lt har)) two_pos).mpr (by linarith)
  linarith [mul_le_mul_of_nonneg_left hdiv (sub_nonneg.mpr har.le),
    show (r - a) / (2 * r) * a = (r - a) * (a / (2 * r)) by ring]

private lemma mem_ball_of_sub_mem_ball {q δ S : ℝ} {v : ℂ} (hq : 0 < q) (hS : q + δ ≤ S)
    (hv : v ∈ ball (q : ℂ) δ) : v ∈ ball (0 : ℂ) S := by
  rw [mem_ball, dist_zero_right]; rw [mem_ball, dist_eq_norm] at hv
  have h1 := norm_add_le (v - (q : ℂ)) (q : ℂ)
  rw [sub_add_cancel, norm_real, Real.norm_of_nonneg hq.le] at h1; linarith

private theorem exists_branchLogH_analyticOnNhd_half
    (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ η_q > 0, q + η_q < R₂ ∧
      (∀ x ∈ ball (0 : ℂ) (p / 2), ∀ y ∈ ball (0 : ℂ) (q + η_q), H x y ≠ 0) ∧
      (∀ x ∈ ball (0 : ℂ) (p / 2), ∀ y ∈ ball (0 : ℂ) (q + η_q),
        Complex.exp (branchLogH H x y) = H x y) ∧
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ branchLogH H z.1 z.2)
        (ball 0 (p / 2) ×ˢ ball 0 (q + η_q)) := by
  let U₀ : Set (ℂ × ℂ) := {z | z ∈ ball 0 R₁ ×ˢ ball 0 R₂ ∧ H z.1 z.2 ≠ 0}
  have hU₀_open : IsOpen U₀ := isOpen_iff_mem_nhds.mpr fun z hz ↦ Filter.inter_mem
    ((isOpen_ball.prod isOpen_ball).mem_nhds hz.1)
    ((h.analyticOn z hz.1).continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hz.2))
  have hK_sub : closedBall (0 : ℂ) (p / 2) ×ˢ closedBall (0 : ℂ) q ⊆ U₀ :=
    fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ⟨⟨closedBall_subset_ball ((half_lt_self h.p_pos).trans h.p_lt) hx,
      closedBall_subset_ball h.q_lt hy⟩, h.H_ne_zero_of_mem_closedBall
      (closedBall_subset_closedBall (half_lt_self h.p_pos).le hx) hy fun heq ↦ by
        have hxn := mem_closedBall.mp hx
        rw [dist_zero_right, congrArg Prod.fst heq, norm_real, Real.norm_of_nonneg h.p_pos.le]
          at hxn; linarith [h.p_pos]⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := ((isCompact_closedBall (0 : ℂ) (p / 2)).prod
    (isCompact_closedBall (0 : ℂ) q)).exists_thickening_subset_open hU₀_open hK_sub
  let η_q : ℝ := min (δ / 2) ((R₂ - q) / 2)
  have hη_pos : 0 < η_q := lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr h.q_lt))
  have hη_lt : q + η_q < R₂ := by linarith [min_le_right (δ / 2) ((R₂ - q) / 2), h.q_lt]
  let U : Set (ℂ × ℂ) := ball (0 : ℂ) (p / 2) ×ˢ ball (0 : ℂ) (q + η_q)
  have hU_sub : U ⊆ U₀ := fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ hδ_sub <| mem_thickening_iff.mpr <| by
    rw [mem_ball, dist_zero_right] at hy
    rcases le_or_gt ‖y‖ q with hyq | hyq
    · exact ⟨(x, y), ⟨ball_subset_closedBall hx, mem_closedBall.mpr (by simpa using hyq)⟩,
        by simpa using hδ_pos⟩
    · have hy_pos : 0 < ‖y‖ := h.q_pos.trans hyq
      refine ⟨(x, ((q / ‖y‖ : ℝ) : ℂ) * y), ⟨ball_subset_closedBall hx, mem_closedBall.mpr ?_⟩, ?_⟩
      · simp [dist_zero_right, abs_of_pos h.q_pos, div_mul_cancel₀ q hy_pos.ne']
      · rw [Prod.dist_eq, dist_self]; refine max_lt hδ_pos ?_
        rw [dist_eq_norm, show y - ((q / ‖y‖ : ℝ) : ℂ) * y = ((1 - q / ‖y‖ : ℝ) : ℂ) * y by
            push_cast; ring, norm_mul, norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
            ((div_le_one hy_pos).mpr hyq.le)), show (1 - q / ‖y‖) * ‖y‖ = ‖y‖ - q by
            field_simp [hy_pos.ne']]
        linarith [min_le_left (δ / 2) ((R₂ - q) / 2)]
  have hH_ne : ∀ x ∈ ball (0 : ℂ) (p / 2), ∀ y ∈ ball (0 : ℂ) (q + η_q), H x y ≠ 0 :=
    fun x hx y hy ↦ (hU_sub (a := (x, y)) ⟨hx, hy⟩).2
  have hexp : ∀ x ∈ ball (0 : ℂ) (p / 2), ∀ y ∈ ball (0 : ℂ) (q + η_q),
      Complex.exp (branchLogH H x y) = H x y := fun x hx y hy ↦ by
    rw [mem_ball, dist_zero_right] at hx hy
    have hp2 : 0 < p / 2 := half_pos h.p_pos; have hqη : 0 < q + η_q := add_pos h.q_pos hη_pos
    let d : ℝ := 1 + min ((p / 2 - ‖x‖) / (2 * (p / 2))) ((q + η_q - ‖y‖) / (2 * (q + η_q)))
    have hd1 : 1 < d := by
      dsimp [d]; linarith [lt_min (div_pos (sub_pos.mpr hx) (mul_pos two_pos hp2))
        (div_pos (sub_pos.mpr hy) (mul_pos two_pos hqη))]
    have hmul_b : ∀ {S : ℝ} {z w : ℂ}, ‖z‖ < S → ‖w‖ < 1 + (S - ‖z‖) / (2 * S) →
        w * z ∈ ball (0 : ℂ) S := fun hz hw ↦ by
      rw [mem_ball, dist_zero_right, norm_mul]
      exact (mul_le_mul_of_nonneg_right hw.le (norm_nonneg _)).trans_lt
        (mul_one_add_div_lt' (norm_nonneg _) hz)
    have hmem : ∀ w ∈ ball (0 : ℂ) d, w * x ∈ ball 0 (p / 2) ∧ w * y ∈ ball 0 (q + η_q) :=
      fun w hw ↦ by rw [mem_ball, dist_zero_right] at hw; exact
        ⟨hmul_b hx (hw.trans_le (add_le_add le_rfl (min_le_left _ _))),
         hmul_b hy (hw.trans_le (add_le_add le_rfl (min_le_right _ _)))⟩
    have hQ_diff : DifferentiableOn ℂ (fun w ↦ H (w * x) (w * y)) (ball 0 d) := fun w hw ↦
      ((h.analyticOn _ (hU_sub (hmem w hw)).1).comp_of_eq ((analyticAt_id.mul analyticAt_const).prod
        (analyticAt_id.mul analyticAt_const)) rfl).differentiableAt.differentiableWithinAt
    have hexp1 := Complex.exp_holomorphicLogOnBall hQ_diff
      (fun w hw ↦ hH_ne _ (hmem w hw).1 _ (hmem w hw).2)
      (by simpa using Complex.exp_log h.H_zero_zero_ne_zero)
      (by rw [mem_ball, dist_zero_right, norm_one]; exact hd1)
    simp only [one_mul] at hexp1; rwa [branchLogH_apply]
  have hU_open : IsOpen U := isOpen_ball.prod isOpen_ball
  have hU_ball : U ⊆ ball 0 R₁ ×ˢ ball 0 R₂ := fun _ hz ↦ (hU_sub hz).1
  let L : ℂ × ℂ → ℂ := fun z ↦ branchLogH H z.1 z.2
  have hL_cont : ContinuousOn L U := by
    rw [continuousOn_iff_continuous_domRestrict]
    let proj := projIcc (0 : ℝ) 1 zero_le_one
    let F : U → ℝ → ℂ := fun z t ↦ fderiv ℂ (fun w : ℂ × ℂ ↦ H w.1 w.2)
      (((proj t : ℝ) : ℂ) * z.1.1, ((proj t : ℝ) : ℂ) * z.1.2) z.1 /
      H (((proj t : ℝ) : ℂ) * z.1.1) (((proj t : ℝ) : ℂ) * z.1.2)
    have hF_mem : ∀ w : U × ℝ,
        (((proj w.2 : ℝ) : ℂ) * w.1.1.1, ((proj w.2 : ℝ) : ℂ) * w.1.1.2) ∈ U := fun w ↦
      ⟨ofReal_mul_mem_ball' (proj w.2).2.1 (proj w.2).2.2 w.1.2.1,
        ofReal_mul_mem_ball' (proj w.2).2.1 (proj w.2).2.2 w.1.2.2⟩
    have hF_cont : Continuous F.uncurry := by
      have hproj : Continuous (fun w : U × ℝ ↦ ((proj w.2 : ℝ) : ℂ)) := continuous_ofReal.comp
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
      have hmap : Continuous (fun w : U × ℝ ↦
          (((proj w.2 : ℝ) : ℂ) * w.1.1.1, ((proj w.2 : ℝ) : ℂ) * w.1.1.2)) :=
        (hproj.mul (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (hproj.mul (continuous_snd.comp (continuous_subtype_val.comp continuous_fst)))
      have hfderiv_cont : ContinuousOn (fderiv ℂ (fun w : ℂ × ℂ ↦ H w.1 w.2)) U := fun z hz ↦
        (h.analyticOn.fderiv z (hU_ball hz)).continuousAt.continuousWithinAt
      exact ((hfderiv_cont.comp_continuous hmap hF_mem).clm_apply
          (continuous_subtype_val.comp continuous_fst)).div
        ((h.analyticOn.mono hU_ball).continuousOn.comp_continuous hmap hF_mem)
        fun w ↦ hH_ne _ (hF_mem w).1 _ (hF_mem w).2
    have hL_eq : U.domRestrict L = fun z ↦ Complex.log (H 0 0) + ∫ t in (0 : ℝ)..1, F z t :=
      funext fun z ↦ by
        dsimp only [domRestrict_apply, L]; rw [branchLogH_apply, holomorphicLogOnBall_def]
        refine congrArg (_ + ·) (intervalIntegral.integral_congr fun t ht ↦ ?_)
        rw [uIcc_of_le zero_le_one] at ht
        have hline : HasDerivAt (fun w : ℂ ↦ (w * z.1.1, w * z.1.2)) z.1 (t : ℂ) := by
          simpa using (((hasDerivAt_id (t : ℂ)).mul_const z.1.1).hasFDerivAt.prodMk
            ((hasDerivAt_id (t : ℂ)).mul_const z.1.2).hasFDerivAt).hasDerivAt
        have hder : deriv (fun w : ℂ ↦ H (w * z.1.1) (w * z.1.2)) (t : ℂ) =
            fderiv ℂ (fun w : ℂ × ℂ ↦ H w.1 w.2) ((t : ℂ) * z.1.1, (t : ℂ) * z.1.2) z.1 :=
          ((h.analyticOn _ (hU_ball ⟨ofReal_mul_mem_ball' ht.1 ht.2 z.2.1,
            ofReal_mul_mem_ball' ht.1 ht.2 z.2.2⟩)).differentiableAt.hasFDerivAt.comp_hasDerivAt
            (t : ℂ) hline).deriv
        simp only [F, proj, projIcc_of_mem zero_le_one ht, mul_one, one_mul, hder]
    rw [hL_eq]; exact continuous_const.add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hF_cont 0 1)
  refine ⟨η_q, hη_pos, hη_lt, hH_ne, hexp, fun ⟨x₀, y₀⟩ ⟨hx₀, hy₀⟩ ↦ ?_⟩
  have hstrip : ∀ᶠ z in 𝓝 (x₀, y₀), |(L z - L (x₀, y₀)).im| < Real.pi :=
    ((continuous_abs.comp continuous_im).continuousAt.comp
      ((hL_cont.continuousAt (hU_open.mem_nhds ⟨hx₀, hy₀⟩)).sub continuousAt_const))
      (Iio_mem_nhds (by simpa [L] using Real.pi_pos))
  have hev_eq : L =ᶠ[𝓝 (x₀, y₀)] fun z ↦ L (x₀, y₀) + Complex.log (H z.1 z.2 / H x₀ y₀) := by
    filter_upwards [hstrip, hU_open.mem_nhds ⟨hx₀, hy₀⟩] with z hz_im ⟨hzx, hzy⟩
    have h_abs := abs_lt.mp hz_im
    rw [← show Complex.exp (L z - L (x₀, y₀)) = H z.1 z.2 / H x₀ y₀ by
        rw [Complex.exp_sub, hexp _ hzx _ hzy, hexp _ hx₀ _ hy₀],
      Complex.log_exp h_abs.1 h_abs.2.le]; ring
  refine (analyticAt_const.add (((h.analyticOn (x₀, y₀) (hU_ball ⟨hx₀, hy₀⟩)).div
    analyticAt_const (hH_ne _ hx₀ _ hy₀)).clog ?_)).congr hev_eq.symm
  rw [Pi.div_apply, div_self (hH_ne x₀ hx₀ y₀ hy₀)]; exact one_mem_slitPlane

/-! ### Step 1: Cauchy reduction to the `y`-circle `sphere 0 q` -/

private theorem analyticOnNhd_cauchy_coeff {G : ℂ → ℂ → ℂ} {a b r : ℝ} (hr : 0 < r) (hra : r < a)
    (hG : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ G z.1 z.2) (ball 0 a ×ˢ ball 0 b)) (k : ℕ) :
    AnalyticOnNhd ℂ (fun y ↦ iteratedDeriv k (fun x ↦ G x y) 0 / (k ! : ℂ)) (ball 0 b) ∧
      ∀ y ∈ ball (0 : ℂ) b,
        iteratedDeriv k (fun x ↦ G x y) 0 / (k ! : ℂ) =
          (2 * Real.pi * Complex.I)⁻¹ * ∮ x in C(0, r), (1 / x ^ (k + 1)) * G x y := by
  have heq : ∀ y ∈ ball (0 : ℂ) b,
      iteratedDeriv k (fun x ↦ G x y) 0 / (k ! : ℂ) =
        (2 * Real.pi * Complex.I)⁻¹ * ∮ x in C(0, r), (1 / x ^ (k + 1)) * G x y := fun y hy ↦ by
    have hdiff : DifferentiableOn ℂ (fun x ↦ G x y) (closedBall 0 r) := fun x hx ↦
      ((hG (x, y) ⟨closedBall_subset_ball hra hx, hy⟩).comp₂
        analyticAt_id analyticAt_const).differentiableAt.differentiableWithinAt
    have hc := hdiff.circleIntegral_one_div_sub_center_pow_smul hr k
    simp only [sub_zero, smul_eq_mul] at hc; rw [hc]
    field_simp [two_pi_I_ne_zero, (Nat.cast_ne_zero.mpr k.factorial_ne_zero : (k ! : ℂ) ≠ 0)]
  have hker : AnalyticOnNhd ℂ (fun w : ℂ × ℂ ↦ (1 / (w.2 - 0) ^ (k + 1)) • G w.2 w.1)
      (ball (0 : ℂ) b ×ˢ sphere (0 : ℂ) |r|) := fun w hw ↦ by
    have hw₂ : ‖w.2‖ = r := by simpa [mem_sphere, dist_zero_right, abs_of_pos hr] using hw.2
    exact ((((analyticAt_snd.sub analyticAt_const).pow (k + 1)).inv
      (pow_ne_zero _ (sub_ne_zero.mpr (norm_ne_zero_iff.mp (hw₂ ▸ hr.ne'))))).mul
      ((hG (w.2, w.1) ⟨by rw [mem_ball, dist_zero_right, hw₂]; exact hra, hw.1⟩).comp_of_eq
        (analyticAt_snd.prod analyticAt_fst) rfl)).congr
      (Filter.Eventually.of_forall fun _ ↦ by simp [smul_eq_mul, one_div])
  refine ⟨fun y hy ↦ (analyticAt_const.mul (TauCeti.analyticOnNhd_circleIntegral hker y hy)).congr
    (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) fun v hv ↦ by
      simp only [sub_zero, smul_eq_mul]; exact (heq v hv).symm), heq⟩

private theorem double_cauchy_coeff {G : ℂ → ℂ → ℂ} {a b r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    (hr₁a : r₁ < a) (hr₂ : 0 < r₂) (hr₂b : r₂ < b)
    (hG : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ G z.1 z.2) (ball 0 a ×ˢ ball 0 b)) (k₁ k₂ : ℕ) :
    iteratedDeriv k₁ (fun u ↦ iteratedDeriv k₂ (fun v ↦ G u v) 0) 0 / ((k₁ ! : ℂ) * (k₂ ! : ℂ)) =
      (2 * Real.pi * Complex.I)⁻¹ ^ 2 * ∮ u in C(0, r₁), ∮ v in C(0, r₂),
        (1 / u ^ (k₁ + 1)) * ((1 / v ^ (k₂ + 1)) * G u v) := by
  obtain ⟨hf_an, hf_eq⟩ := analyticOnNhd_cauchy_coeff (G := fun v u ↦ G u v) hr₂ hr₂b
    (fun z hz ↦ (hG (z.2, z.1) ⟨hz.2, hz.1⟩).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl) k₂
  have hpull : iteratedDeriv k₁ (fun u ↦ iteratedDeriv k₂ (fun v ↦ G u v) 0 / (k₂ ! : ℂ)) 0 =
      iteratedDeriv k₁ (fun u ↦ iteratedDeriv k₂ (fun v ↦ G u v) 0) 0 / (k₂ ! : ℂ) := by
    rw [show (fun u ↦ iteratedDeriv k₂ (fun v ↦ G u v) 0 / (k₂ ! : ℂ)) =
        fun u ↦ (k₂ ! : ℂ)⁻¹ * iteratedDeriv k₂ (fun v ↦ G u v) 0 by ext; rw [div_eq_inv_mul],
      iteratedDeriv_const_mul_field, inv_mul_eq_div]
  have hdiff : DifferentiableOn ℂ (fun u ↦ iteratedDeriv k₂ (fun v ↦ G u v) 0 / (k₂ ! : ℂ))
      (closedBall (0 : ℂ) r₁) := fun u hu ↦
    (hf_an u (closedBall_subset_ball hr₁a hu)).differentiableAt.differentiableWithinAt
  have hci := hdiff.circleIntegral_one_div_sub_center_pow_smul hr₁ k₁
  simp only [sub_zero, smul_eq_mul] at hci
  have hc : iteratedDeriv k₁ (fun u ↦ iteratedDeriv k₂ (fun v ↦ G u v) 0) 0 /
      ((k₁ ! : ℂ) * (k₂ ! : ℂ)) = (2 * Real.pi * Complex.I)⁻¹ *
      ∮ u in C(0, r₁), (1 / u ^ (k₁ + 1)) * (iteratedDeriv k₂ (fun v ↦ G u v) 0 / (k₂ ! : ℂ)) := by
    rw [mul_comm (k₁ ! : ℂ), ← div_div, ← hpull, hci]
    field_simp [two_pi_I_ne_zero, (Nat.cast_ne_zero.mpr k₁.factorial_ne_zero : (k₁ ! : ℂ) ≠ 0)]
  rw [hc, sq, mul_assoc (2 * Real.pi * Complex.I)⁻¹]; congr 1
  rw [← circleIntegral.integral_const_mul]
  refine circleIntegral.integral_congr hr₁.le fun u hu ↦ ?_
  rw [hf_eq u (by simpa [mem_sphere, mem_ball, dist_zero_right, abs_of_pos hr₁] using
    lt_of_eq_of_lt (by simpa [dist_zero_right, abs_of_pos hr₁] using hu) hr₁a),
    mul_left_comm, ← circleIntegral.integral_const_mul]

private theorem analyticOnNhd_xCoeff_logHIntegrand (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {A : ℂ → ℂ → ℂ} (hA : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ A z.1 z.2)
      (ball 0 R₁ ×ˢ ball 0 R₂)) (α : ℂ) (β r : ℕ) :
    ∃ η_q > 0, q + η_q < R₂ ∧ AnalyticOnNhd ℂ
      (fun y ↦ iteratedDeriv r (fun x ↦ A x y * logHIntegrand H α β x y) 0 / (r ! : ℂ))
      (ball 0 (q + η_q)) := by
  obtain ⟨η_q, hη_pos, hη_lt, _, _, hL_an⟩ := exists_branchLogH_analyticOnNhd_half h
  have hF_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ A z.1 z.2 * logHIntegrand H α β z.1 z.2)
      (ball 0 (p / 2) ×ˢ ball 0 (q + η_q)) := fun z hz ↦
    (hA z ⟨ball_subset_ball ((half_lt_self h.p_pos).trans h.p_lt).le hz.1,
      ball_subset_ball hη_lt.le hz.2⟩).mul
      ((((analyticAt_const.mul (hL_an z hz)).cexp).mul ((hL_an z hz).pow β)).congr
        (Filter.Eventually.of_forall fun w ↦ (logHIntegrand_apply H α β w.1 w.2).symm))
  exact ⟨η_q, hη_pos, hη_lt, (analyticOnNhd_cauchy_coeff
    (by positivity [h.p_pos] : 0 < p / 4) (by linarith [h.p_pos]) hF_an r).1⟩

/-- **Cauchy reduction to the `y`-circle `sphere 0 q`**: for `A` jointly analytic on
`Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂`, the bivariate Taylor coefficient `[x^r y^s] A(x, y) *
logHIntegrand H α β x y` equals `(2π)⁻¹ q^{-s} ∫_{-π}^π e^{-i s θ} [x^r] (A * logHIntegrand)
(·, q e^{iθ}) dθ`. -/
theorem bivarCoeff_mul_logHIntegrand_eq_circleIntegral
    {H A : ℂ → ℂ → ℂ} {p q lam R₁ R₂ : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    (hA : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ A z.1 z.2)
      (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (α : ℂ) (β r s : ℕ) :
    bivarCoeff (fun x y ↦ A x y * logHIntegrand H α β x y) r s =
      (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) *
        ∫ θ in (-Real.pi)..Real.pi,
          Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
            (iteratedDeriv r (fun x ↦ A x ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
              logHIntegrand H α β x ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 /
              (r ! : ℂ)) := by
  let F : ℂ → ℂ → ℂ := fun x y ↦ A x y * logHIntegrand H α β x y
  let xCoeff : ℂ → ℂ := fun y ↦ iteratedDeriv r (fun x ↦ F x y) 0 / (r ! : ℂ)
  obtain ⟨η_q, _, _, hxCoeff_an⟩ := analyticOnNhd_xCoeff_logHIntegrand h hA α β r
  let r_x : ℝ := p / 4; let r_y : ℝ := q / 2
  have hr_x : 0 < r_x := by positivity [h.p_pos]
  have hr_x_lt : r_x < p := by dsimp [r_x]; linarith [h.p_pos]
  have hr_y : 0 < r_y := half_pos h.q_pos; have hr_y_lt : r_y < q := half_lt_self h.q_pos
  have hF_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ F z.1 z.2) (ball 0 p ×ˢ ball 0 q) := fun z hz ↦
    (hA z ⟨ball_subset_ball h.p_lt.le hz.1, ball_subset_ball h.q_lt.le hz.2⟩).mul
      (h.analyticOnNhd_logHIntegrand α β z hz)
  have hbivar_eq : bivarCoeff F r s = iteratedDeriv s xCoeff 0 / (s ! : ℂ) := by
    have hLHS_int : iteratedDeriv s xCoeff 0 / (s ! : ℂ) =
        (2 * Real.pi * Complex.I)⁻¹ ^ 2 * ∮ y in C(0, r_y), ∮ x in C(0, r_x),
          (1 / y ^ (s + 1)) * ((1 / x ^ (r + 1)) * F x y) := by
      have hpull : iteratedDeriv s xCoeff 0 =
          iteratedDeriv s (fun y ↦ iteratedDeriv r (fun x ↦ F x y) 0) 0 / (r ! : ℂ) := by
        rw [show xCoeff = fun y ↦ (r ! : ℂ)⁻¹ * iteratedDeriv r (fun x ↦ F x y) 0 from
          funext fun _ ↦ div_eq_inv_mul _ _, iteratedDeriv_const_mul_field, inv_mul_eq_div]
      rw [hpull, div_div, mul_comm (r ! : ℂ) (s ! : ℂ)]
      exact double_cauchy_coeff (G := fun y x ↦ F x y) hr_y hr_y_lt hr_x hr_x_lt (fun z hz ↦
        (hF_an (z.2, z.1) ⟨hz.2, hz.1⟩).comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl) s r
    have hRHS_int : bivarCoeff F r s = (2 * Real.pi * Complex.I)⁻¹ ^ 2 *
        ∮ x in C(0, r_x), ∮ y in C(0, r_y), (1 / x ^ (r + 1)) * ((1 / y ^ (s + 1)) * F x y) := by
      rw [bivarCoeff_apply]; exact double_cauchy_coeff hr_x hr_x_lt hr_y hr_y_lt hF_an r s
    let K : ℝ → ℝ → ℂ := fun θ t ↦
      deriv (circleMap 0 r_y) θ * (1 / (circleMap 0 r_y θ) ^ (s + 1)) *
        (deriv (circleMap 0 r_x) t * (1 / (circleMap 0 r_x t) ^ (r + 1)) *
          F (circleMap 0 r_x t) (circleMap 0 r_y θ))
    have hc_ne : ∀ {ρ : ℝ} (hρ : 0 < ρ) (u : ℝ), circleMap 0 ρ u ≠ 0 := fun hρ u ↦
      norm_ne_zero_iff.mp (by simpa [dist_zero_right] using
        (circleMap_mem_sphere (0 : ℂ) hρ.le u).symm ▸ hρ.ne')
    have hK_cont : Continuous (Function.uncurry K) := by
      have hdc : ∀ ρ : ℝ, Continuous (deriv (circleMap 0 ρ)) := fun ρ ↦ by
        rw [funext (deriv_circleMap 0 ρ)]; fun_prop
      have hF_comp : Continuous (fun w : ℝ × ℝ ↦ F (circleMap 0 r_x w.2) (circleMap 0 r_y w.1)) :=
        continuous_iff_continuousAt.mpr fun w ↦ (hF_an _ ⟨by simpa [dist_zero_right] using
          (circleMap_mem_sphere (0 : ℂ) hr_x.le w.2).le.trans_lt hr_x_lt,
          by simpa [dist_zero_right] using
            (circleMap_mem_sphere (0 : ℂ) hr_y.le w.1).le.trans_lt hr_y_lt⟩
          ).continuousAt.comp_of_eq (((continuous_circleMap 0 r_x).comp continuous_snd).prodMk
            ((continuous_circleMap 0 r_y).comp continuous_fst)).continuousAt rfl
      exact (((hdc r_y).comp continuous_fst).mul (continuous_const.div
        (((continuous_circleMap 0 r_y).comp continuous_fst).pow _)
        fun w ↦ pow_ne_zero _ (hc_ne hr_y w.1))).mul
        ((((hdc r_x).comp continuous_snd).mul (continuous_const.div
          (((continuous_circleMap 0 r_x).comp continuous_snd).pow _)
          fun w ↦ pow_ne_zero _ (hc_ne hr_x w.2))).mul hF_comp)
    let μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    have hK_int : Integrable (Function.uncurry K) (μ.prod μ) := by
      rw [show μ.prod μ = volume.restrict (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 (2 * Real.pi)) by
        simp [μ, Measure.prod_restrict, ← Measure.volume_eq_prod]]
      exact (hK_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hswap1 :
        (∮ y in C(0, r_y), ∮ x in C(0, r_x), (1 / y ^ (s + 1)) * ((1 / x ^ (r + 1)) * F x y)) =
          ∫ θ : ℝ, ∫ t : ℝ, K θ t ∂μ ∂μ := by
      simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ (integral_const_mul _ _).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by dsimp [K]; ring)
    have hswap2 :
        (∮ x in C(0, r_x), ∮ y in C(0, r_y), (1 / x ^ (r + 1)) * ((1 / y ^ (s + 1)) * F x y)) =
          ∫ t : ℝ, ∫ θ : ℝ, K θ t ∂μ ∂μ := by
      simp only [circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ (integral_const_mul _ _).symm.trans
        (setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ by dsimp [K]; ring)
    rw [hLHS_int, hRHS_int, hswap1, hswap2, integral_integral_swap hK_int]
  have hdiff_q : DifferentiableOn ℂ xCoeff (closedBall 0 q) := fun y hy ↦
    (hxCoeff_an y (closedBall_subset_ball (by linarith) hy)).differentiableAt.differentiableWithinAt
  have hq_ne : (q : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.q_pos.ne'
  have hcirc_eq : (∮ y in C(0, q), (1 / (y - 0) ^ (s + 1)) • xCoeff y) =
      Complex.I * (q : ℂ) ^ (-(s : ℤ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
          xCoeff ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    let w : ℂ := (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    have hcmap : circleMap 0 q θ = w := by simp [w, circleMap, mul_comm]
    have hdcmap : deriv (circleMap 0 q) θ = Complex.I * w := by rw [deriv_circleMap, hcmap]; ring
    have hpow_id : w * (w ^ (s + 1))⁻¹ =
        (q : ℂ) ^ (-(s : ℤ)) * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) := by
      rw [pow_succ', mul_inv, ← mul_assoc,
        mul_inv_cancel₀ (mul_ne_zero hq_ne (Complex.exp_ne_zero _)), one_mul]
      dsimp only [w]; rw [mul_pow, mul_inv, ← zpow_natCast (q : ℂ) s, ← zpow_neg,
        ← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 2; ring
    simp only [smul_eq_mul, sub_zero, one_div, hcmap, hdcmap]
    rw [show Complex.I * w * ((w ^ (s + 1))⁻¹ * xCoeff w) =
        Complex.I * (w * (w ^ (s + 1))⁻¹) * xCoeff w by ring, hpow_id]; ring
  have hper : Function.Periodic (fun θ : ℝ ↦ Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
      xCoeff ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) (2 * Real.pi) := fun θ ↦ by
    have he1 : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add,
        show Complex.I * (2 * (Real.pi : ℂ)) = 2 * (Real.pi : ℂ) * Complex.I by ring,
        exp_two_pi_mul_I, mul_one]
    have he2 : Complex.exp (-(s : ℂ) * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) := by
      push_cast; rw [mul_add, Complex.exp_add, show -(s : ℂ) * Complex.I * (2 * (Real.pi : ℂ)) =
        ((-s : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, exp_two_pi_mul_I, one_zpow, mul_one]
    simp only [he1, he2]
  have hint_per := hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hint_per
  have hLHS' : iteratedDeriv s xCoeff 0 / (s ! : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ * ∮ y in C(0, q), (1 / (y - 0) ^ (s + 1)) • xCoeff y := by
    rw [hdiff_q.circleIntegral_one_div_sub_center_pow_smul h.q_pos s, smul_eq_mul]
    field_simp [two_pi_I_ne_zero, (Nat.cast_ne_zero.mpr s.factorial_ne_zero : (s ! : ℂ) ≠ 0)]
  rw [hbivar_eq, hLHS', hcirc_eq, hint_per, ← mul_assoc, ← mul_assoc _ Complex.I]; congr 2
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]

/-! ### Step 2: Off-arc exponential bound -/

private lemma norm_exp_I_mul_sub_one_eq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, sub_zero,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at this
      linarith [Real.sin_sq_add_cos_sq (θ / 2)]
    rw [hcos, mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq (θ / 2)]
  have h1 := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1

private lemma norm_q_exp_I_sub_q_le {q : ℝ} (hq : 0 < q) (θ : ℝ) :
    ‖(q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)‖ ≤ q * |θ| := by
  rw [show (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ) =
      (q : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) by ring,
    norm_mul, norm_real, Real.norm_of_nonneg hq.le, norm_exp_I_mul_sub_one_eq]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_two] at hsin; nlinarith [hq]

private theorem norm_q_exp_I_sub_q_ge_of_abs_ge {q δ θ : ℝ} (hq : 0 < q) (hθpi : |θ| ≤ Real.pi)
    (hθδ : δ ≤ |θ|) :
    2 * q / Real.pi * δ ≤ ‖(q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ)‖ := by
  have hsin_eq : |Real.sin (θ / 2)| = Real.sin (|θ| / 2) := by
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by linarith [abs_of_nonneg h0]))]
    · have hsn : Real.sin (θ / 2) ≤ 0 := by
        rw [← neg_nonneg, ← Real.sin_neg]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [abs_of_neg h0])
      rw [abs_of_neg h0, abs_of_nonpos hsn, neg_div, Real.sin_neg]
  have hsin_ge : |θ| / Real.pi ≤ |Real.sin (θ / 2)| := by
    rw [hsin_eq]; exact (le_of_eq (by field_simp [Real.pi_ne_zero])).trans
      (Real.mul_le_sin (by positivity : 0 ≤ |θ| / 2) (by linarith : |θ| / 2 ≤ Real.pi / 2))
  rw [show (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) - (q : ℂ) =
      (q : ℂ) * (Complex.exp (Complex.I * (θ : ℂ)) - 1) by ring,
    norm_mul, norm_real, Real.norm_of_nonneg hq.le, norm_exp_I_mul_sub_one_eq]
  nlinarith [hq, hθδ, hsin_ge, Real.pi_pos,
    show 2 * q / Real.pi * δ ≤ 2 * q / Real.pi * |θ| by gcongr,
    show 2 * q / Real.pi * |θ| = q * (2 * (|θ| / Real.pi)) by ring]

private theorem exists_off_arc_xCoeff_bound (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {A : ℂ → ℂ → ℂ} (hA : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ A z.1 z.2)
      (ball 0 R₁ ×ˢ ball 0 R₂)) (α : ℂ) (β : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η_off > 0, ∃ C_off ≥ 0,
      ∀ θ ∈ Icc (-Real.pi) Real.pi, δ ≤ |θ| → ∀ r : ℕ,
        ‖iteratedDeriv r (fun x ↦ A x ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
          logHIntegrand H α β x ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) 0 / (r ! : ℂ)‖ ≤
          C_off * (p + η_off) ^ (-(r : ℤ)) := by
  let δ_q : ℝ := q / Real.pi * δ
  have hδq : 0 < δ_q := by positivity [h.q_pos, Real.pi_pos]
  obtain ⟨η₁, hη₁, hη₁_lt, hH_ne_off⟩ := h.exists_H_ne_zero_off_q hδq
  obtain ⟨η_q, _, hηq_lt, _, hexp_b, hL_an⟩ := exists_branchLogH_analyticOnNhd_half h
  let R_off : ℝ := p + η₁ / 2; have hR_off_pos : 0 < R_off := by positivity [h.p_pos]
  have hR_off_lt : R_off < p + η₁ := by dsimp [R_off]; linarith
  let K_y : Set ℂ := closedBall (0 : ℂ) q \ ball (q : ℂ) δ_q
  let L_off : ℂ → ℂ → ℂ := fun x y ↦ holomorphicLogOnBall (fun z ↦ H z y) (branchLogH H 0 y) x
  have hHy_diff : ∀ y ∈ K_y, DifferentiableOn ℂ (fun z ↦ H z y) (ball 0 (p + η₁)) :=
    fun y hy z hz ↦ ((h.analyticOn (z, y) ⟨ball_subset_ball hη₁_lt.le hz,
      closedBall_subset_ball h.q_lt hy.1⟩).comp₂ analyticAt_id
      analyticAt_const).differentiableAt.differentiableWithinAt
  have hHy_ne : ∀ y ∈ K_y, ∀ z ∈ ball (0 : ℂ) (p + η₁), H z y ≠ 0 := fun y hy z hz ↦
    hH_ne_off z (ball_subset_closedBall hz) y hy
  have hL₀_exp : ∀ y ∈ K_y, Complex.exp (branchLogH H 0 y) = H 0 y := fun y hy ↦
    hexp_b 0 (mem_ball_self (half_pos h.p_pos)) y (closedBall_subset_ball (by linarith) hy.1)
  have hL_off_eq : ∀ y ∈ K_y, ∀ x ∈ ball (0 : ℂ) (p / 2), L_off x y = branchLogH H x y :=
    fun y hy x hx ↦ sub_eq_zero.mp (eq_of_exp_eq_one_on_ball (half_pos h.p_pos)
      (((differentiableOn_holomorphicLogOnBall (hHy_diff y hy) (hHy_ne y hy) (hL₀_exp y hy)).mono
        (ball_subset_ball (by linarith))).sub fun z hz ↦
          ((hL_an (z, y) ⟨hz, closedBall_subset_ball (by linarith) hy.1⟩).comp₂
            analyticAt_id analyticAt_const).differentiableAt.differentiableWithinAt)
      (by simp) (fun z hz ↦ by
        have hz' : z ∈ ball (0 : ℂ) (p + η₁) := ball_subset_ball (by linarith) hz
        rw [Pi.sub_apply, id_eq, Complex.exp_sub, exp_holomorphicLogOnBall (hHy_diff y hy)
          (hHy_ne y hy) (hL₀_exp y hy) hz', hexp_b z hz y (closedBall_subset_ball (by linarith)
          hy.1), div_self (hHy_ne y hy z hz')]) x hx)
  let K_off : Set (ℂ × ℂ) := closedBall (0 : ℂ) R_off ×ˢ K_y
  have hL_off_cont : ContinuousOn (fun p' : ℂ × ℂ ↦ L_off p'.1 p'.2) K_off := by
    rw [continuousOn_iff_continuous_domRestrict]
    let proj := projIcc (0 : ℝ) 1 zero_le_one
    let G_i : K_off → ℝ → ℂ := fun p' t ↦ p'.1.1 *
      partialX H (((proj t : ℝ) : ℂ) * p'.1.1) p'.1.2 / H (((proj t : ℝ) : ℂ) * p'.1.1) p'.1.2
    have hG_mem : ∀ w : K_off × ℝ, (((proj w.2 : ℝ) : ℂ) * w.1.1.1, w.1.1.2) ∈ K_off := fun w ↦
      ⟨by rw [mem_closedBall, dist_zero_right, norm_mul, norm_real,
            Real.norm_of_nonneg (proj w.2).2.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) (proj w.2).2.2).trans
            (by simpa [mem_closedBall, dist_zero_right] using w.1.2.1), w.1.2.2⟩
    have hG_sub : ∀ w : K_off × ℝ,
        (((proj w.2 : ℝ) : ℂ) * w.1.1.1, w.1.1.2) ∈ ball 0 R₁ ×ˢ ball 0 R₂ := fun w ↦
      ⟨closedBall_subset_ball (by linarith) (hG_mem w).1,
        closedBall_subset_ball h.q_lt (hG_mem w).2.1⟩
    have hG_cont : Continuous G_i.uncurry := by
      have hmap : Continuous (fun w : K_off × ℝ ↦ (((proj w.2 : ℝ) : ℂ) * w.1.1.1, w.1.1.2)) :=
        ((continuous_ofReal.comp (continuous_subtype_val.comp
          (continuous_projIcc.comp continuous_snd))).mul (continuous_fst.comp
          (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))
      exact ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).mul
        (h.analyticOn_partialX.continuousOn.comp_continuous hmap hG_sub)).div
        (h.analyticOn.continuousOn.comp_continuous hmap hG_sub) fun w ↦
          hH_ne_off _ (closedBall_subset_closedBall hR_off_lt.le (hG_mem w).1) _ (hG_mem w).2
    have hL0_cont : Continuous (fun p' : K_off ↦ branchLogH H 0 p'.1.2) :=
      hL_an.continuousOn.comp_continuous (continuous_const.prodMk
        (continuous_snd.comp continuous_subtype_val))
        fun p' ↦ ⟨mem_ball_self (half_pos h.p_pos), closedBall_subset_ball (by linarith) p'.2.2.1⟩
    have hL_eq : K_off.domRestrict (fun p' : ℂ × ℂ ↦ L_off p'.1 p'.2) =
        fun p' : K_off ↦ branchLogH H 0 p'.1.2 + ∫ t in (0 : ℝ)..1, G_i p' t := funext fun p' ↦ by
      dsimp only [domRestrict_apply, L_off, holomorphicLogOnBall_def]
      refine congrArg (_ + ·) (intervalIntegral.integral_congr fun t ht ↦ ?_)
      rw [uIcc_of_le zero_le_one] at ht
      simp only [G_i, proj, projIcc_of_mem zero_le_one ht, partialX_apply]
    rw [hL_eq]; exact hL0_cont.add
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (μ := volume) hG_cont 0 1)
  let G_off : ℂ → ℂ → ℂ := fun x y ↦ A x y * (Complex.exp (-α * L_off x y) * (L_off x y) ^ β)
  have hG_cont : ContinuousOn (fun p' : ℂ × ℂ ↦ G_off p'.1 p'.2) K_off :=
    (hA.continuousOn.mono (t := K_off) fun p' hp' ↦ ⟨closedBall_subset_ball
      (by linarith : R_off < R₁) hp'.1, closedBall_subset_ball h.q_lt hp'.2.1⟩).mul
      (((continuousOn_const.mul hL_off_cont).cexp).mul (hL_off_cont.pow β))
  obtain ⟨M₀, hM₀⟩ := (((isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).diff isOpen_ball)).image_of_continuousOn hG_cont.norm).bddAbove
  let C_off : ℝ := max M₀ 0
  refine ⟨η₁ / 2, half_pos hη₁, C_off, le_max_right _ _, fun θ hθI hθδ r ↦ ?_⟩
  let y : ℂ := (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hy_mem : y ∈ K_y := ⟨by
      rw [mem_closedBall, dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg h.q_pos.le]
      simp [mul_comm Complex.I], fun hy_ball ↦ by
      have hge := norm_q_exp_I_sub_q_ge_of_abs_ge h.q_pos (abs_le.mpr hθI) hθδ
      rw [mem_ball, dist_eq_norm] at hy_ball
      linarith [hδq, show 2 * q / Real.pi * δ = 2 * δ_q by dsimp [δ_q]; ring]⟩
  have hev_eq : (fun x ↦ A x y * logHIntegrand H α β x y) =ᶠ[𝓝 (0 : ℂ)] fun x ↦ G_off x y :=
    Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) (half_pos h.p_pos)) fun x hx ↦ by
      simp only [G_off, logHIntegrand_apply, hL_off_eq y hy_mem x hx]
  have hA_diff : DifferentiableOn ℂ (fun x ↦ A x y) (ball 0 (p + η₁)) := fun x hx ↦
    ((hA (x, y) ⟨ball_subset_ball hη₁_lt.le hx, closedBall_subset_ball h.q_lt hy_mem.1⟩).comp₂
      analyticAt_id analyticAt_const).differentiableAt.differentiableWithinAt
  have hL_diff :=
    differentiableOn_holomorphicLogOnBall (hHy_diff y hy_mem) (hHy_ne y hy_mem) (hL₀_exp y hy_mem)
  have hG_diff : DifferentiableOn ℂ (fun x ↦ G_off x y) (ball 0 (p + η₁)) :=
    hA_diff.mul (((differentiableOn_const (-α)).mul hL_diff).cexp.mul (hL_diff.pow β))
  have hG_diffCl : DiffContOnCl ℂ (fun x ↦ G_off x y) (ball 0 R_off) :=
    ⟨hG_diff.mono (ball_subset_ball hR_off_lt.le), hG_diff.continuousOn.mono
      (closure_ball_subset_closedBall.trans (closedBall_subset_ball hR_off_lt))⟩
  rw [hev_eq.iteratedDeriv_eq r, norm_div, Complex.norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr r.factorial_pos)]
  calc ‖iteratedDeriv r (fun x ↦ G_off x y) 0‖
      ≤ (r ! : ℝ) * C_off / R_off ^ r :=
        norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le r hR_off_pos hG_diffCl fun x hx ↦
          (hM₀ ⟨(x, y), ⟨sphere_subset_closedBall hx, hy_mem⟩, rfl⟩).trans (le_max_left _ _)
    _ = C_off * (p + η₁ / 2) ^ (-(r : ℤ)) * (r ! : ℝ) := by
        rw [zpow_neg, zpow_natCast]; dsimp [R_off]; ring

/-! ### Step 3: Near-arc local factorization and uniform `x`-transfer -/

private noncomputable def critLogFactor (H : ℂ → ℂ → ℂ) (p q : ℝ) (x v : ℂ) : ℂ :=
  holomorphicLogOnBall
    (simpleZeroQuotient (fun z ↦ H z v) (implicitCritX H p q v)) (branchLogH H 0 v) x

private noncomputable def nearArcFactor
    (A H : ℂ → ℂ → ℂ) (p q : ℝ) (α : ℂ) (β m : ℕ) (x v : ℂ) : ℂ :=
  A x v * Complex.exp (-α * critLogFactor H p q x v) * (-critLogFactor H p q x v) ^ (β - m)

private theorem exists_near_arc_critLogFactor (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    ∃ δ₁ > 0, ∃ η > 0, q + δ₁ < R₂ ∧ p + η < R₁ ∧
      (∀ v ∈ ball (q : ℂ) δ₁, p / 2 < ‖implicitCritX H p q v‖ ∧
        ‖implicitCritX H p q v‖ ≤ p + η / 4) ∧
      (∀ v ∈ ball (q : ℂ) δ₁, AnalyticAt ℂ (implicitCritX H p q) v) ∧
      AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ critLogFactor H p q z.1 z.2)
        (ball 0 (p + 3 * η / 4) ×ˢ ball (q : ℂ) δ₁) ∧
      (∀ v ∈ ball (q : ℂ) δ₁, ∀ x ∈ ball (0 : ℂ) (p / 2),
        branchLogH H x v = Complex.log (1 - x / implicitCritX H p q v) + critLogFactor H p q x v) ∧
      critLogFactor H p q (p : ℂ) (q : ℂ) = Complex.log (-(p : ℂ) * partialX H p q) := by
  let ρ : ℂ → ℂ := implicitCritX H p q
  obtain ⟨δ_u, hδu_pos, η, hη_pos, hδu_lt, hη_lt, _, hHρ0, hpXρ_ne, huniq⟩ :=
    h.exists_unique_zero_implicitCritX
  obtain ⟨δ_a, hδa_pos, hδa_an⟩ :=
    Metric.eventually_nhds_iff.mp h.analyticAt_implicitCritX.eventually_analyticAt
  obtain ⟨δ_c, hδc_pos, hδc_sub⟩ := continuousAt_iff.mp h.analyticAt_implicitCritX.continuousAt
    (min (η / 4) (p / 4)) (lt_min (by positivity) (by positivity [h.p_pos]))
  obtain ⟨η_b0, hηb0_pos, _, _, hexp_b0, hb0_an⟩ := h.analyticOnNhd_branchLogH_zero_left
  obtain ⟨η_q, hηq_pos, _, hH_ne_b, hexp_b, hb_an⟩ := exists_branchLogH_analyticOnNhd_half h
  let δ₁ : ℝ := min δ_u (min δ_a (min δ_c (min η_b0 η_q)))
  have hδ₁_pos : 0 < δ₁ :=
    lt_min hδu_pos (lt_min hδa_pos (lt_min hδc_pos (lt_min hηb0_pos hηq_pos)))
  have hδ₁_u : δ₁ ≤ δ_u := min_le_left _ _
  have hδ₁_a : δ₁ ≤ δ_a := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₁_c : δ₁ ≤ δ_c := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₁_b0 : δ₁ ≤ η_b0 := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ₁_q : δ₁ ≤ η_q := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ_norm : ∀ v ∈ ball (q : ℂ) δ₁, p / 2 < ‖ρ v‖ ∧ ‖ρ v‖ ≤ p + η / 4 := fun v hv ↦ by
    have hdist : ‖ρ v - (p : ℂ)‖ < min (η / 4) (p / 4) := by
      rw [← h.implicitCritX_self, ← dist_eq_norm]; exact hδc_sub ((mem_ball.mp hv).trans_le hδ₁_c)
    have h1 := norm_add_le (ρ v - (p : ℂ)) (p : ℂ); have h2 := norm_sub_norm_le (p : ℂ) (ρ v)
    simp only [sub_add_cancel, norm_real, Real.norm_of_nonneg h.p_pos.le] at h1 h2
    rw [norm_sub_rev (p : ℂ)] at h2
    exact ⟨by linarith [hdist.trans_le (min_le_right _ _)],
      by linarith [hdist.le.trans (min_le_left _ _)]⟩
  let r : ℝ := p + 3 * η / 4
  have hr_lt_pη : r < p + η := by dsimp [r]; linarith
  let C' : ℂ → ℂ → ℂ := fun z w ↦ H z (w - 1 + (q : ℂ))
  let ρ' : ℂ → ℂ := fun w ↦ ρ (w - 1 + (q : ℂ))
  let L₀' : ℂ → ℂ := fun w ↦ branchLogH H 0 (w - 1 + (q : ℂ))
  have hw_shift : ∀ {w : ℂ}, w ∈ ball (1 : ℂ) δ₁ → w - 1 + (q : ℂ) ∈ ball (q : ℂ) δ₁ :=
    fun hw ↦ by simpa [mem_ball, dist_eq_norm] using hw
  have hC'_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ C' z.1 z.2) (ball 0 r ×ˢ ball 1 δ₁) := fun z hz ↦
    (h.analyticOn (z.1, z.2 - 1 + (q : ℂ)) ⟨ball_subset_ball (hr_lt_pη.trans hη_lt).le hz.1,
      mem_ball_of_sub_mem_ball h.q_pos (by linarith) (hw_shift hz.2)⟩).comp_of_eq
      (analyticAt_fst.prod ((analyticAt_snd.sub analyticAt_const).add analyticAt_const)) rfl
  have hρ'_an : AnalyticOnNhd ℂ ρ' (ball 1 δ₁) := fun w hw ↦
    (hδa_an ((mem_ball.mp (hw_shift hw)).trans_le hδ₁_a)).comp_of_eq
      ((analyticAt_id.sub analyticAt_const).add analyticAt_const) rfl
  have hρ'_mem : ∀ w ∈ ball (1 : ℂ) δ₁, ρ' w ∈ ball 0 r ∧ ρ' w ≠ 0 ∧ C' (ρ' w) w = 0 :=
    fun w hw ↦ let hv := hw_shift hw; let hn := hρ_norm _ hv
    ⟨by rw [mem_ball, dist_zero_right]; dsimp only [r]; linarith [hn.2],
      norm_pos_iff.mp (lt_trans (half_pos h.p_pos) hn.1), hHρ0 _ (ball_subset_ball hδ₁_u hv)⟩
  have hQ'_an := Combinatorics.Analytic.analyticOnNhd_simpleZeroQuotient_prod hC'_an hρ'_an hρ'_mem
  have hQ'_ne : ∀ w ∈ ball (1 : ℂ) δ₁, ∀ z ∈ ball (0 : ℂ) r,
      simpleZeroQuotient (fun u ↦ C' u w) (ρ' w) z ≠ 0 := fun w hw z hz ↦ by
    have hvu := ball_subset_ball hδ₁_u (hw_shift hw)
    refine simpleZeroQuotient_ne_zero (hρ'_mem w hw).2.1 ?_ (fun u hu hC0 ↦ (huniq _ hvu u
      ((closedBall_subset_closedBall hr_lt_pη.le) (ball_subset_closedBall hu))).mp hC0) hz
    rw [show deriv (fun u ↦ C' u w) (ρ' w) = partialX H (ρ (w - 1 + (q : ℂ))) (w - 1 + (q : ℂ)) by
      dsimp only [C', ρ']; rw [partialX_apply]]
    exact hpXρ_ne _ hvu
  have hL₀'_an : AnalyticOnNhd ℂ L₀' (ball 1 δ₁) := fun w hw ↦
    (hb0_an _ (mem_ball_of_sub_mem_ball h.q_pos (by linarith) (hw_shift hw))).comp_of_eq
      ((analyticAt_id.sub analyticAt_const).add analyticAt_const) rfl
  have hL₀'_exp : ∀ w ∈ ball (1 : ℂ) δ₁,
      Complex.exp (L₀' w) = simpleZeroQuotient (fun u ↦ C' u w) (ρ' w) 0 := fun w hw ↦ by
    rw [simpleZeroQuotient_zero (hρ'_mem w hw).2.1]
    exact hexp_b0 _ (mem_ball_of_sub_mem_ball h.q_pos (by linarith) (hw_shift hw))
  have hL_prod_an :=
    Combinatorics.Analytic.analyticOnNhd_holomorphicLogOnBall_prod hQ'_an hQ'_ne hL₀'_an hL₀'_exp
  have hcrit_an : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ critLogFactor H p q z.1 z.2)
      (ball 0 r ×ˢ ball (q : ℂ) δ₁) := fun ⟨x, v⟩ ⟨hx, hv⟩ ↦
    ((hL_prod_an (x, v - (q : ℂ) + 1) ⟨hx, by simpa [mem_ball, dist_eq_norm] using hv⟩).comp_of_eq
      (analyticAt_fst.prod ((analyticAt_snd.sub analyticAt_const).add analyticAt_const))
      rfl).congr (Filter.Eventually.of_forall fun ⟨_, _⟩ ↦ by simp [critLogFactor, C', ρ', L₀', ρ])
  have hbranch_eq : ∀ v ∈ ball (q : ℂ) δ₁, ∀ x ∈ ball (0 : ℂ) (p / 2),
      branchLogH H x v = Complex.log (1 - x / ρ v) + critLogFactor H p q x v := fun v hv x hx ↦ by
    have hv' : v - (q : ℂ) + 1 ∈ ball (1 : ℂ) δ₁ := by simpa [mem_ball, dist_eq_norm] using hv
    have hvy : v ∈ ball (0 : ℂ) (q + η_q) := mem_ball_of_sub_mem_ball h.q_pos (by linarith) hv
    have hQ_diff : DifferentiableOn ℂ (simpleZeroQuotient (fun z ↦ H z v) (ρ v)) (ball 0 r) :=
      fun z hz ↦ (((hQ'_an _ ⟨hz, hv'⟩).comp₂ analyticAt_id analyticAt_const).congr
        (Filter.Eventually.of_forall fun _ ↦ by
          simp [C', ρ', ρ])).differentiableAt.differentiableWithinAt
    have hQ_ne : ∀ z ∈ ball (0 : ℂ) r, simpleZeroQuotient (fun u ↦ H u v) (ρ v) z ≠ 0 :=
      fun z hz ↦ by simpa [C', ρ', ρ] using hQ'_ne (v - (q : ℂ) + 1) hv' z hz
    have hL₀_v : Complex.exp (branchLogH H 0 v) = simpleZeroQuotient (fun u ↦ H u v) (ρ v) 0 := by
      dsimp only [L₀', C', ρ'] at hL₀'_exp
      simpa [sub_add_cancel] using hL₀'_exp (v - (q : ℂ) + 1) hv'
    have hr_sub : ball (0 : ℂ) (p / 2) ⊆ ball (0 : ℂ) r :=
      ball_subset_ball (by dsimp [r]; linarith [h.p_pos])
    have hρv_ne : ρ v ≠ 0 := norm_pos_iff.mp (lt_trans (half_pos h.p_pos) (hρ_norm v hv).1)
    have h1_slit : ∀ z ∈ ball (0 : ℂ) (p / 2), 1 - z / ρ v ∈ slitPlane := fun z hz ↦ by
      rw [mem_ball, dist_zero_right] at hz
      have hdiv : ‖z / ρ v‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hρv_ne)]; exact hz.trans (hρ_norm v hv).1
      exact mem_slitPlane_iff.mpr (Or.inl <| by
        simpa [sub_re] using sub_pos.mpr ((re_le_norm (z / ρ v)).trans_lt hdiv))
    have hdiff_sub : DifferentiableOn ℂ (fun z ↦
        branchLogH H z v - (Complex.log (1 - z / ρ v) + critLogFactor H p q z v))
        (ball 0 (p / 2)) := fun z hz ↦
      (((hb_an (z, v) ⟨hz, hvy⟩).comp₂ analyticAt_id analyticAt_const).sub
        (((analyticAt_const.sub (analyticAt_id.div analyticAt_const hρv_ne)).clog
          (h1_slit z hz)).add ((hcrit_an (z, v) ⟨hr_sub hz, hv⟩).comp₂
            analyticAt_id analyticAt_const))).differentiableAt.differentiableWithinAt
    have hexp1 : ∀ z ∈ ball (0 : ℂ) (p / 2), Complex.exp
        (branchLogH H z v - (Complex.log (1 - z / ρ v) + critLogFactor H p q z v)) = 1 :=
      fun z hz ↦ by
        dsimp only [critLogFactor]
        rw [Complex.exp_sub, Complex.exp_add, hexp_b z hz v hvy,
          Complex.exp_log (slitPlane_ne_zero (h1_slit z hz)),
          exp_holomorphicLogOnBall hQ_diff hQ_ne hL₀_v (hr_sub hz),
          one_sub_div_mul_simpleZeroQuotient hρv_ne (hHρ0 v (ball_subset_ball hδ₁_u hv)),
          div_self (hH_ne_b z hz v hvy)]
    exact sub_eq_zero.mp (eq_of_exp_eq_one_on_ball (half_pos h.p_pos) hdiff_sub
      (by simp [critLogFactor, holomorphicLogOnBall_zero]) hexp1 x hx)
  have hval_pq : critLogFactor H p q (p : ℂ) (q : ℂ) = Complex.log (-(p : ℂ) * partialX H p q) := by
    let Q₀ : ℂ → ℂ := simpleZeroQuotient (fun z ↦ H z (q : ℂ)) (p : ℂ)
    have hQ₀_an : ∀ z ∈ ball (0 : ℂ) r, AnalyticAt ℂ Q₀ z := fun z hz ↦
      ((hQ'_an (z, 1) ⟨hz, mem_ball_self hδ₁_pos⟩).comp₂
        analyticAt_id analyticAt_const).congr (Filter.Eventually.of_forall fun u ↦ by
        dsimp only [Q₀, C', ρ', ρ]; rw [sub_self, zero_add, h.implicitCritX_self]; rfl)
    have htp_mem : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * (p : ℂ) ∈ ball (0 : ℂ) r := fun t ht ↦ by
      rw [mem_ball, dist_zero_right, norm_mul, norm_real, norm_real, Real.norm_of_nonneg ht.1,
        Real.norm_of_nonneg h.p_pos.le]; dsimp [r]; nlinarith [ht.2, h.p_pos, hη_pos]
    have hQ₀_slit : ∀ t ∈ Icc (0 : ℝ) 1, Q₀ ((t : ℂ) * (p : ℂ)) ∈ slitPlane := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · rw [show Q₀ ((1 : ℝ) * (p : ℂ)) = -(p : ℂ) * partialX H p q by
          simp only [ofReal_one, one_mul, Q₀, simpleZeroQuotient_self, partialX_apply]]
        exact mem_slitPlane_iff.mpr (Or.inl h.neg_p_mul_partialX_pos.1)
      · have htp_ne : (t : ℂ) * (p : ℂ) ≠ (p : ℂ) := by
          rw [← ofReal_mul, Ne, ofReal_inj]
          exact fun heq ↦ ht1.ne ((mul_eq_right₀ h.p_pos.ne').mp heq)
        have hHpos := h.H_pos_of_real_nonneg (mul_nonneg ht.1 h.p_pos.le)
          (mul_le_of_le_one_left h.p_pos.le ht.2) h.q_pos.le le_rfl
          fun heq ↦ (mul_lt_of_lt_one_left h.p_pos ht1).ne (congrArg Prod.fst heq)
        have hQ_eq : Q₀ ((t : ℂ) * (p : ℂ)) =
            (((H ((t * p : ℝ) : ℂ) (q : ℂ)).re / (1 - t) : ℝ) : ℂ) := by
          dsimp only [Q₀]; rw [simpleZeroQuotient_of_ne htp_ne,
            show 1 - (t : ℂ) * (p : ℂ) / (p : ℂ) = ((1 - t : ℝ) : ℂ) by
              push_cast; field_simp [ofReal_ne_zero.mpr h.p_pos.ne'],
            show (t : ℂ) * (p : ℂ) = ((t * p : ℝ) : ℂ) by push_cast; rfl]
          conv_lhs => rw [show H ((t * p : ℝ) : ℂ) (q : ℂ) = ((H ((t * p : ℝ) : ℂ) (q : ℂ)).re : ℂ)
            from Complex.ext rfl hHpos.2]
          rw [← ofReal_div]
        rw [hQ_eq, mem_slitPlane_iff, ofReal_re]; exact Or.inl (div_pos hHpos.1 (sub_pos.mpr ht1))
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Complex.log (Q₀ ((s : ℂ) * (p : ℂ))))
          ((p : ℂ) * deriv Q₀ ((t : ℂ) * (p : ℂ)) / Q₀ ((t : ℂ) * (p : ℂ))) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      have hlinC : HasDerivAt (fun z : ℂ ↦ z * (p : ℂ)) (p : ℂ) (t : ℂ) := by
        simpa using (hasDerivAt_id (t : ℂ)).mul_const (p : ℂ)
      have hQ0d := (hQ₀_an _ (htp_mem t ht)).differentiableAt.hasDerivAt
      simpa [Function.comp_def, div_eq_inv_mul, mul_comm, mul_left_comm, mul_assoc] using
        (hasDerivAt_log (hQ₀_slit t ht)).comp t ((hQ0d.comp (t : ℂ) hlinC).comp_ofReal)
    have hint : IntervalIntegrable (fun t : ℝ ↦
        (p : ℂ) * deriv Q₀ ((t : ℂ) * (p : ℂ)) / Q₀ ((t : ℂ) * (p : ℂ))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le zero_le_one]; intro t ht
      have hmap : ContinuousAt (fun s : ℝ ↦ (s : ℂ) * (p : ℂ)) t :=
        (continuous_ofReal.mul_const (p : ℂ)).continuousAt
      exact ((continuousAt_const.mul ((hQ₀_an _ (htp_mem t ht)).deriv.continuousAt.comp_of_eq hmap
        rfl)).div ((hQ₀_an _ (htp_mem t ht)).continuousAt.comp_of_eq hmap rfl)
        (slitPlane_ne_zero (hQ₀_slit t ht))).continuousWithinAt
    have hL₀q : branchLogH H 0 (q : ℂ) = Complex.log (Q₀ 0) := by
      dsimp only [Q₀]; rw [h.branchLogH_zero_left_eq_log h.q_pos.le le_rfl,
        simpleZeroQuotient_zero (ofReal_ne_zero.mpr h.p_pos.ne')]
    rw [show critLogFactor H p q (p : ℂ) (q : ℂ) =
        holomorphicLogOnBall Q₀ (Complex.log (Q₀ 0)) (p : ℂ) by
        dsimp only [critLogFactor]; rw [h.implicitCritX_self, hL₀q],
      holomorphicLogOnBall_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Q₀, simpleZeroQuotient_self, partialX_apply]
  exact ⟨δ₁, hδ₁_pos, η, hη_pos, by linarith, hη_lt, hρ_norm,
    fun v hv ↦ hδa_an ((mem_ball.mp hv).trans_le hδ₁_a), hcrit_an, hbranch_eq, hval_pq⟩

private theorem exists_near_arc_xCoeff_transfer (h : SmoothMinimalCritical H p q lam R₁ R₂)
    {A : ℂ → ℂ → ℂ} (hA : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ A z.1 z.2)
      (ball 0 R₁ ×ˢ ball 0 R₂)) (α : ℂ) (β : ℕ) {δ_e : ℝ} (hδ_e : 0 < δ_e) :
    ∃ δ₁ > 0, ∃ η > 0, ∃ C_x > 0, ∃ N_x : ℕ,
      q + δ₁ < R₂ ∧ p + η < R₁ ∧
      (∀ v ∈ ball (q : ℂ) δ₁, p / 2 < ‖implicitCritX H p q v‖ ∧
        ‖implicitCritX H p q v‖ ≤ p + η / 4) ∧
      (∀ v ∈ ball (q : ℂ) δ₁, AnalyticAt ℂ (implicitCritX H p q) v) ∧
      (∀ m ∈ Finset.range (β + 1),
        AnalyticOnNhd ℂ (fun v ↦ nearArcFactor A H p q α β m (implicitCritX H p q v) v)
          (ball (q : ℂ) δ₁)) ∧
      (∀ m ∈ Finset.range (β + 1),
        nearArcFactor A H p q α β m (p : ℂ) (q : ℂ) =
          A (p : ℂ) (q : ℂ) * (-(p : ℂ) * partialX H p q) ^ (-α) *
            (Complex.log (-1 / ((p : ℂ) * partialX H p q))) ^ (β - m)) ∧
      (∀ v ∈ closedBall (q : ℂ) (δ₁ / 2), ∀ r ≥ N_x,
        ‖iteratedDeriv r (fun x ↦ A x v * logHIntegrand H α β x v) 0 / (r ! : ℂ) -
          (-1 : ℂ) ^ β * (implicitCritX H p q v ^ r)⁻¹ *
            ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) *
              nearArcFactor A H p q α β m (implicitCritX H p q v) v *
              iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Gamma t)⁻¹) α‖ ≤
          C_x * (‖implicitCritX H p q v‖ ^ r)⁻¹ * (r : ℝ) ^ (α.re - 2 + δ_e)) := by
  let ρ : ℂ → ℂ := implicitCritX H p q
  obtain ⟨δ₁, hδ₁_pos, η, hη_pos, hδ₁_lt, hη_lt, hρ_norm, hρ_an, hcrit_an, hbranch_eq, hval_pq⟩ :=
    exists_near_arc_critLogFactor h
  let R_x : ℝ := p + η / 2; have hRx_pos : 0 < R_x := by positivity [h.p_pos]
  have hRx_lt : R_x < p + 3 * η / 4 := by dsimp [R_x]; linarith
  have hgm_an : ∀ m : ℕ, AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ nearArcFactor A H p q α β m z.1 z.2)
      (ball 0 (p + 3 * η / 4) ×ˢ ball (q : ℂ) δ₁) := fun m z hz ↦
    ((hA z ⟨ball_subset_ball (by linarith) hz.1,
      mem_ball_of_sub_mem_ball h.q_pos (by linarith) hz.2⟩).mul
      ((analyticAt_const.mul (hcrit_an z hz)).cexp)).mul (((hcrit_an z hz).neg).pow (β - m))
  let K : Set (ℂ × ℂ) := closedBall 0 R_x ×ˢ closedBall (q : ℂ) (δ₁ / 2)
  have hK_sub : K ⊆ ball 0 (p + 3 * η / 4) ×ˢ ball (q : ℂ) δ₁ :=
    prod_mono (closedBall_subset_ball hRx_lt) (closedBall_subset_ball (half_lt_self hδ₁_pos))
  have hM_exists : ∀ m : ℕ, ∃ M_m ≥ 0, ∀ z ∈ K, ‖nearArcFactor A H p q α β m z.1 z.2‖ ≤ M_m :=
    fun m ↦ let ⟨M₀, hM₀⟩ := (((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
        ).image_of_continuousOn ((hgm_an m).continuousOn.mono hK_sub).norm).bddAbove
      ⟨max M₀ 0, le_max_right _ _, fun z hz ↦ (hM₀ ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  let M_fun : ℕ → ℝ := fun m ↦ Classical.choose (hM_exists m)
  let M : ℝ := (Finset.range (β + 1)).sup' Finset.nonempty_range_add_one M_fun
  have hM_nn : 0 ≤ M := (Classical.choose_spec (hM_exists 0)).1.trans
    (Finset.le_sup' M_fun (Finset.mem_range.mpr (Nat.zero_lt_succ β)))
  have hM_bd : ∀ m ∈ Finset.range (β + 1), ∀ z ∈ K, ‖nearArcFactor A H p q α β m z.1 z.2‖ ≤ M :=
    fun m hm z hz ↦ ((Classical.choose_spec (hM_exists m)).2 z hz).trans (Finset.le_sup' M_fun hm)
  let q₀ : ℝ := (p + η / 4) / (p + η / 2)
  have hcp_bd := fun m ↦ Combinatorics.Analytic.norm_cauchyProd_cpow_log_pow_sub_le
    hM_nn (by positivity [h.p_pos] : 0 < q₀)
    ((div_lt_one (by positivity [h.p_pos])).mpr (by linarith)) α m hδ_e
  let C_m : ℕ → ℝ := fun m ↦ Classical.choose (hcp_bd m)
  let N_m : ℕ → ℕ := fun m ↦ Classical.choose (Classical.choose_spec (hcp_bd m)).2
  let N_x : ℕ := (Finset.range (β + 1)).sup N_m
  let C_x : ℝ := 1 + ∑ m ∈ Finset.range (β + 1), (β.choose m : ℝ) * C_m m * M
  have hCx_pos : 0 < C_x := lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (Finset.sum_nonneg
    fun m _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Classical.choose_spec (hcp_bd m)).1.le) hM_nn))
  refine ⟨δ₁, hδ₁_pos, η, hη_pos, C_x, hCx_pos, N_x, hδ₁_lt, hη_lt, hρ_norm, hρ_an, ?_, ?_, ?_⟩
  · exact fun m _ v hv ↦ (hgm_an m (ρ v, v) ⟨by
      rw [mem_ball, dist_zero_right]; linarith [(hρ_norm v hv).2], hv⟩).comp_of_eq
        ((hρ_an v hv).prod analyticAt_id) rfl
  · intro m _; dsimp only [nearArcFactor]; rw [hval_pq]
    have hneg_pos := h.neg_p_mul_partialX_pos
    have ha_eq : -(p : ℂ) * partialX H p q = ((-(p : ℂ) * partialX H p q).re : ℂ) :=
      Complex.ext rfl hneg_pos.2
    rw [cpow_def_of_ne_zero (ha_eq ▸ ofReal_ne_zero.mpr hneg_pos.1.ne'), mul_comm (-α), ha_eq,
      show -1 / ((p : ℂ) * partialX H p q) = (((-(p : ℂ) * partialX H p q).re⁻¹ : ℝ) : ℂ) by
        conv_lhs => rw [neg_div, one_div, ← inv_neg, ← neg_mul, ha_eq, ← ofReal_inv],
      ← ofReal_log hneg_pos.1.le, ← ofReal_log (inv_pos.mpr hneg_pos.1).le, Real.log_inv,
      ofReal_neg]
  · intro v hv_cb r hr
    have hv_ball : v ∈ ball (q : ℂ) δ₁ := closedBall_subset_ball (half_lt_self hδ₁_pos) hv_cb
    have hρ_lo := (hρ_norm v hv_ball).1; have hρ_hi := (hρ_norm v hv_ball).2
    let f_m : ℕ → ℂ → ℂ := fun m x ↦ (β.choose m : ℂ) *
      (nearArcFactor A H p q α β m x v * (1 - x / ρ v) ^ (-α) * (-Complex.log (1 - x / ρ v)) ^ m)
    have hev : (fun x ↦ A x v * logHIntegrand H α β x v) =ᶠ[𝓝 (0 : ℂ)]
        fun x ↦ (-1 : ℂ) ^ β * ∑ m ∈ Finset.range (β + 1), f_m m x := by
      filter_upwards [ball_mem_nhds (0 : ℂ) (half_pos h.p_pos)] with x hx
      have h1_slit : 1 - x / ρ v ∈ slitPlane := by
        rw [mem_ball, dist_zero_right] at hx
        have hdiv : ‖x / ρ v‖ < 1 := by
          rw [norm_div, div_lt_one (lt_trans (half_pos h.p_pos) hρ_lo)]; exact hx.trans hρ_lo
        exact mem_slitPlane_iff.mpr (Or.inl <| by
          simpa [sub_re] using sub_pos.mpr ((re_le_norm (x / ρ v)).trans_lt hdiv))
      have hpow_log : (Complex.log (1 - x / ρ v) + critLogFactor H p q x v) ^ β =
          (-1 : ℂ) ^ β * ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) *
            (-critLogFactor H p q x v) ^ (β - m) * (-Complex.log (1 - x / ρ v)) ^ m := by
        rw [show Complex.log (1 - x / ρ v) + critLogFactor H p q x v =
            (-1 : ℂ) * (-Complex.log (1 - x / ρ v) + -critLogFactor H p q x v) by ring,
          mul_pow, add_pow]
        congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
      rw [logHIntegrand_apply, hbranch_eq v hv_ball x hx, mul_add, Complex.exp_add,
        show Complex.exp (-α * Complex.log (1 - x / ρ v)) = (1 - x / ρ v) ^ (-α) by
          rw [cpow_def_of_ne_zero (slitPlane_ne_zero h1_slit), mul_comm], hpow_log]
      simp only [Finset.mul_sum, f_m, nearArcFactor]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    have hfm_an : ∀ m ∈ Finset.range (β + 1), ContDiffAt ℂ (r : ℕ∞) (f_m m) 0 := fun m _ ↦ by
      have hgm0 : AnalyticAt ℂ (fun x ↦ nearArcFactor A H p q α β m x v) 0 :=
        (hgm_an m (0, v) ⟨mem_ball_self (by positivity [h.p_pos]), hv_ball⟩).comp₂
          analyticAt_id analyticAt_const
      have h1z : AnalyticAt ℂ (fun x : ℂ ↦ 1 - x / ρ v) 0 := analyticAt_const.sub
        (analyticAt_id.div analyticAt_const (norm_pos_iff.mp (lt_trans (half_pos h.p_pos) hρ_lo)))
      have h10 : (1 - (0 : ℂ) / ρ v) ∈ slitPlane := by simp [one_mem_slitPlane]
      exact (analyticAt_const.mul ((hgm0.mul (h1z.cpow analyticAt_const h10)).mul
        ((h1z.clog h10).neg.pow m))).contDiffAt
    let S : ℕ → ℂ := fun m ↦ iteratedDeriv r (f_m m) 0 / (r ! : ℂ)
    let T : ℕ → ℂ := fun m ↦ (β.choose m : ℂ) * nearArcFactor A H p q α β m (ρ v) v *
      (ρ v ^ r)⁻¹ * iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Gamma t)⁻¹) α
    have hderiv_eq : iteratedDeriv r (fun x ↦ A x v * logHIntegrand H α β x v) 0 / (r ! : ℂ) =
        (-1 : ℂ) ^ β * ∑ m ∈ Finset.range (β + 1), S m := by
      rw [hev.iteratedDeriv_eq r, iteratedDeriv_const_mul_field,
        iteratedDeriv_fun_sum hfm_an, mul_div_assoc, Finset.sum_div]
    have hmain_eq : (-1 : ℂ) ^ β * (ρ v ^ r)⁻¹ * ∑ m ∈ Finset.range (β + 1),
          (β.choose m : ℂ) * nearArcFactor A H p q α β m (ρ v) v *
            iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Gamma t)⁻¹) α =
        (-1 : ℂ) ^ β * ∑ m ∈ Finset.range (β + 1), T m := by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by dsimp [T]; ring
    rw [hderiv_eq, hmain_eq, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← Finset.sum_sub_distrib]
    calc ‖∑ m ∈ Finset.range (β + 1), (S m - T m)‖
        ≤ ∑ m ∈ Finset.range (β + 1), ‖S m - T m‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.range (β + 1),
            (β.choose m : ℝ) * C_m m * M * (‖ρ v‖ ^ r)⁻¹ * (r : ℝ) ^ (α.re - 2 + δ_e) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          rw [show S m = (β.choose m : ℂ) * (iteratedDeriv r (fun x ↦ nearArcFactor A H p q α β
                m x v * (1 - x / ρ v) ^ (-α) * (-Complex.log (1 - x / ρ v)) ^ m) 0 / (r ! : ℂ)) by
              dsimp only [S, f_m]; rw [iteratedDeriv_const_mul_field, mul_div_assoc],
            show T m = (β.choose m : ℂ) * (nearArcFactor A H p q α β m (ρ v) v * (ρ v ^ r)⁻¹ *
                iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Gamma t)⁻¹) α) by
              dsimp only [T]; ring, ← mul_sub, norm_mul, Complex.norm_natCast]
          have hdiff_m : DifferentiableOn ℂ (fun x ↦ nearArcFactor A H p q α β m x v)
              (closedBall 0 R_x) := fun x hx ↦ ((hgm_an m (x, v) (hK_sub ⟨hx, hv_cb⟩)).comp₂
                analyticAt_id analyticAt_const).differentiableAt.differentiableWithinAt
          have hq₀ : ‖ρ v‖ ≤ q₀ * R_x := by
            dsimp only [q₀, R_x]; rw [div_mul_cancel₀ _ (add_pos h.p_pos (half_pos hη_pos)).ne']
            exact hρ_hi
          have hcp := (Classical.choose_spec (Classical.choose_spec (hcp_bd m)).2)
            hRx_pos (hdiff_m.diffContOnCl_ball Subset.rfl)
            (fun x hx ↦ hM_bd m hm (x, v) ⟨hx, hv_cb⟩)
            (lt_trans (half_pos h.p_pos) hρ_lo) hq₀ r ((Finset.le_sup hm : N_m m ≤ N_x).trans hr)
          exact (mul_le_mul_of_nonneg_left hcp (Nat.cast_nonneg _)).trans_eq (by ring)
      _ ≤ C_x * (‖ρ v‖ ^ r)⁻¹ * (r : ℝ) ^ (α.re - 2 + δ_e) := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right (by dsimp only [C_x]; linarith) (by positivity)

/-! ### Step 4: Near-arc saddle integration and uniform bivariate transfer -/

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    {a b : ℝ} (hF : ∀ m ∈ s, IntervalIntegrable (F m) volume a b) :
    (∫ θ in a..b, ∑ m ∈ s, F m θ) = ∑ m ∈ s, ∫ θ in a..b, F m θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegral.integral_zero]
  | insert m s hm ih =>
    have hadd := intervalIntegral.integral_add (hF m (Finset.mem_insert_self m s))
      (IntervalIntegrable.sum s fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))
    simp only [Finset.sum_apply] at hadd
    rw [Finset.sum_insert hm, intervalIntegral.integral_congr fun θ _ ↦ Finset.sum_insert hm,
      hadd, ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk)]

private theorem deriv_implicitCritX_jet (h : SmoothMinimalCritical H p q lam R₁ R₂) :
    let g : ℂ → ℂ := fun v ↦ implicitCritX H p q v / (p : ℂ)
    AnalyticAt ℂ g (q : ℂ) ∧ g (q : ℂ) = 1 ∧
      deriv g (q : ℂ) = -chi1 H (p : ℂ) (q : ℂ) / (p : ℂ) ∧
      deriv (deriv g) (q : ℂ) = -2 * chi2 H (p : ℂ) (q : ℂ) / (p : ℂ) := by
  let u : ℂ → ℂ := implicitCritU H p q; let phi : ℂ → ℂ := fun z ↦ u ((q : ℂ) + z) - (p : ℂ)
  have hphi_an : AnalyticAt ℂ phi 0 :=
    (h.analyticAt_implicitCritU.comp_of_eq (analyticAt_const.add analyticAt_id)
      (by simp)).sub analyticAt_const
  obtain ⟨r_u, hr_u_pos, hr_u_an⟩ := Metric.eventually_nhds_iff.mp hphi_an.eventually_analyticAt
  obtain ⟨δ, hδ_pos, C, hC_pos, hu_le⟩ := h.exists_norm_implicitCritU_sub_p_le
  have hphi_jet : ∀ n ≤ 2, iteratedDeriv n phi 0 = 0 := fun n hn ↦ by
    by_contra hne
    let ε : ℝ := ‖iteratedDeriv n phi 0‖; have hε_pos : 0 < ε := norm_pos_iff.mpr hne
    let R : ℝ := min 1 (min (r_u / 2) (min (δ / 2) (ε / (4 * C + 1))))
    have hR_pos : 0 < R := lt_min one_pos (lt_min (half_pos hr_u_pos)
      (lt_min (half_pos hδ_pos) (div_pos hε_pos (by positivity))))
    have hR_ru : R < r_u :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_u_pos)
    have hR_δ : R < δ := ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hδ_pos)
    have hdiffCl : DiffContOnCl ℂ phi (ball 0 R) :=
      ⟨fun z hz ↦ (hr_u_an ((mem_ball.mp hz).trans hR_ru)).differentiableAt.differentiableWithinAt,
        fun z hz ↦ (hr_u_an ((mem_closedBall.mp
          (closure_ball_subset_closedBall hz)).trans_lt hR_ru)).continuousAt.continuousWithinAt⟩
    have hsp : ∀ z ∈ sphere (0 : ℂ) R, ‖phi z‖ ≤ C * R ^ 3 := fun z hz ↦ by
      have hzR : ‖z‖ = R := by simpa [mem_sphere, dist_zero_right, abs_of_pos hR_pos] using hz
      simpa [phi, u, hzR] using
        hu_le ((q : ℂ) + z) (by simpa [mem_ball, dist_eq_norm, hzR] using hR_δ)
    have hc := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiffCl hsp
    have hbd1 : (n ! : ℝ) * (C * R ^ 3) / R ^ n ≤ 2 * C * R := by
      have hfac : (n ! : ℝ) ≤ 2 := by interval_cases n <;> norm_num
      have hpow : R ^ 3 ≤ R ^ n * R := by
        rw [← pow_succ]; exact pow_le_pow_of_le_one hR_pos.le (min_le_left _ _) (by omega)
      rw [div_le_iff₀ (pow_pos hR_pos n)]
      exact (mul_le_mul_of_nonneg_right hfac (by positivity)).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hC_pos.le)
          two_pos.le).trans_eq (by ring))
    have hbd2 : 2 * C * R < ε := (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)).trans_lt <| by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : 0 < 4 * C + 1)]; nlinarith [hε_pos, hC_pos]
    exact absurd (hc.trans_lt (hbd1.trans_lt hbd2)) (lt_irrefl _)
  have hp_ne : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.p_pos.ne'
  let c₁ : ℂ := chi1 H (p : ℂ) (q : ℂ) / (p : ℂ); let c₂ : ℂ := chi2 H (p : ℂ) (q : ℂ) / (p : ℂ)
  let P : ℂ → ℂ := fun z ↦ 1 - c₁ * z - c₂ * z ^ 2
  have hg_shift : (fun z ↦ implicitCritX H p q ((q : ℂ) + z) / (p : ℂ)) =
      fun z ↦ (p : ℂ)⁻¹ * phi z + P z := funext fun z ↦ by
    dsimp only [P, phi, u, c₁, c₂]; rw [implicitCritU_apply]; field_simp [hp_ne]; ring
  have hP_der : ∀ z : ℂ, HasDerivAt P (-c₁ - 2 * c₂ * z) z := fun z ↦
    (((hasDerivAt_const z (1 : ℂ)).sub ((hasDerivAt_id z).const_mul c₁)).sub
      ((hasDerivAt_pow 2 z).const_mul c₂)).congr_deriv (by norm_num; ring)
  have hg_cd : ∀ n : ℕ, iteratedDeriv n (fun v ↦ implicitCritX H p q v / (p : ℂ)) (q : ℂ) =
      (p : ℂ)⁻¹ * iteratedDeriv n phi 0 + iteratedDeriv n P 0 := fun n ↦ by
    have hP_an : AnalyticAt ℂ P 0 := by fun_prop
    have hsh : iteratedDeriv n (fun z ↦ implicitCritX H p q ((q : ℂ) + z) / (p : ℂ)) 0 =
        iteratedDeriv n (fun v ↦ implicitCritX H p q v / (p : ℂ)) (q : ℂ) := by
      simpa using congrFun
        (iteratedDeriv_comp_const_add n (fun v ↦ implicitCritX H p q v / (p : ℂ)) (q : ℂ)) 0
    have hmul_an : AnalyticAt ℂ (fun z ↦ (p : ℂ)⁻¹ * phi z) 0 := analyticAt_const.mul hphi_an
    rw [← hsh, hg_shift, iteratedDeriv_fun_add hmul_an.contDiffAt hP_an.contDiffAt,
      iteratedDeriv_const_mul_field]
  refine ⟨h.analyticAt_implicitCritX.div_const (c := (p : ℂ)),
    by dsimp only; rw [h.implicitCritX_self, div_self hp_ne], ?_, ?_⟩
  · have hcd1 := hg_cd 1
    simp only [iteratedDeriv_one, hphi_jet 1 (by omega), mul_zero, zero_add,
      (hP_der 0).deriv, sub_zero] at hcd1
    simpa [c₁, neg_div] using hcd1
  · have hP2 : deriv (deriv P) 0 = -2 * c₂ := by
      rw [show deriv P = fun z ↦ -c₁ - 2 * c₂ * z from funext fun z ↦ (hP_der z).deriv]
      exact (((hasDerivAt_const (0 : ℂ) (-c₁)).sub
        ((hasDerivAt_id 0).const_mul (2 * c₂))).congr_deriv (by ring)).deriv
    have hcd2 := hg_cd 2
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hphi_jet 2 (by omega), mul_zero,
      zero_add, hP2] at hcd2
    simpa [c₂, mul_div_assoc'] using hcd2

private lemma exists_norm_iteratedDeriv_cpow_inv_gamma_le (α : ℂ) (β : ℕ) {δ_e : ℝ}
    (hδ_e : 0 < δ_e) :
    ∃ C_D > 0, ∃ N_D : ℕ, 2 ≤ N_D ∧ ∀ m ∈ Finset.range (β + 1), ∀ r ≥ N_D,
      ‖iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α‖ ≤
        C_D * (r : ℝ) ^ (α.re - 1 + δ_e) := by
  let G : ℕ → ℝ := fun m ↦ ∑ j ∈ Finset.range (m + 1),
    (m.choose j : ℝ) * ‖iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α‖
  let C_D : ℝ := 1 + (Finset.range (β + 1)).sup' Finset.nonempty_range_add_one G
  have hCD_pos : 0 < C_D := by
    have hG0 : 0 ≤ G 0 := Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith [Finset.le_sup' G (Finset.mem_range.mpr (Nat.zero_lt_succ β))]
  obtain ⟨N_log, hN_log⟩ := eventually_atTop.mp (((isLittleO_log_rpow_rpow_atTop
    (β : ℝ) hδ_e).comp_tendsto tendsto_natCast_atTop_atTop).bound zero_lt_one)
  let N_e : ℕ := Nat.ceil (Real.exp 1) + 2
  refine ⟨C_D, hCD_pos, max N_e N_log, le_trans (by omega : 2 ≤ N_e) (le_max_left _ _),
    fun m hm r hr ↦ ?_⟩
  have hr_Ne : N_e ≤ r := (le_max_left _ _).trans hr; have hr1 : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
  have hlog_ge1 : 1 ≤ Real.log (r : ℝ) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1)
      ((Nat.le_ceil (Real.exp 1)).trans (by exact_mod_cast (by omega : Nat.ceil (Real.exp 1) ≤ r)))
  have hlog_bd : (Real.log (r : ℝ)) ^ β ≤ (r : ℝ) ^ δ_e := by
    have hb := hN_log r ((le_max_right _ _).trans hr); dsimp only [Function.comp_def] at hb
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_natCast, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _)] at hb
  rw [Complex.iteratedDeriv_cpow_mul_inv_gamma α m hr1, norm_mul,
    show (r : ℂ) = ((r : ℝ) : ℂ) from rfl, Complex.norm_cpow_eq_rpow_re_of_pos hr_pos,
    sub_re, one_re]
  have hmβ : m ≤ β := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsum_bd : ‖∑ j ∈ Finset.range (m + 1), (m.choose j : ℂ) * (Real.log r : ℂ) ^ (m - j) *
        iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α‖ ≤ C_D * (r : ℝ) ^ δ_e :=
    calc ‖∑ j ∈ Finset.range (m + 1), _‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖(m.choose j : ℂ) * (Real.log r : ℂ) ^ (m - j) *
            iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (Real.log (r : ℝ)) ^ β *
            ‖iteratedDeriv j (fun t : ℂ ↦ (Complex.Gamma t)⁻¹) α‖ := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_real,
            Real.norm_of_nonneg (by linarith)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hlog_ge1 (by omega)) (Nat.cast_nonneg _)) (norm_nonneg _)
      _ = G m * (Real.log (r : ℝ)) ^ β := by
          dsimp only [G]; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ C_D * (r : ℝ) ^ δ_e := mul_le_mul
          (by have := Finset.le_sup' G hm; dsimp only [C_D]; linarith)
          hlog_bd (pow_nonneg (by positivity) β) hCD_pos.le
  exact (mul_le_mul_of_nonneg_left hsum_bd (Real.rpow_nonneg hr_pos.le _)).trans_eq
    (by rw [mul_left_comm, ← Real.rpow_add hr_pos])

/-- **Amplitude-weighted uniform bivariate algebraico-logarithmic transfer.** -/
theorem bivarCoeff_mul_logHIntegrand_asymptotic
    {H A : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B δ_e : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    (hA : AnalyticOnNhd ℂ (fun z : ℂ × ℂ ↦ A z.1 z.2)
      (Metric.ball 0 R₁ ×ˢ Metric.ball 0 R₂))
    (α : ℂ) (β : ℕ) (hB : 0 ≤ B) (hδ_e : 0 < δ_e) :
    ∃ C > 0, ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖bivarCoeff (fun x y ↦ A x y * logHIntegrand H α β x y) r s -
          A (p : ℂ) (q : ℂ) * (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
            (r : ℂ) ^ (α - 1) /
              Complex.sqrt
                (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) *
            (p : ℂ) ^ (-(r : ℤ)) * (q : ℂ) ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β *
            ∑ j ∈ Finset.range (β + 1),
              errCoeffDivGamma H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j‖ ≤
          C * (p : ℝ) ^ (-(r : ℤ)) * (q : ℝ) ^ (-(s : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ_e) := by
  let ρ : ℂ → ℂ := implicitCritX H p q; let M : ℂ := saddleM H p q lam
  let g : ℂ → ℂ := fun v ↦ ρ v / (p : ℂ)
  let A_m : ℕ → ℂ → ℂ := fun m v ↦ nearArcFactor A H p q α β m (ρ v) v
  let D : ℕ → ℕ → ℂ := fun m r ↦
    iteratedDeriv m (fun t : ℂ ↦ (r : ℂ) ^ (t - 1) * (Complex.Gamma t)⁻¹) α
  let xCoeff : ℕ → ℂ → ℂ := fun r y ↦
    iteratedDeriv r (fun x ↦ A x y * logHIntegrand H α β x y) 0 / (r ! : ℂ)
  obtain ⟨δ₁, hδ₁_pos, _, _, C_x, hCx_pos, N_x, _, _, _, hρ_an, hAm_an, hAm_pq, hx_trans⟩ :=
    exists_near_arc_xCoeff_transfer h hA α β hδ_e
  obtain ⟨δ_gt, hδgt_pos, hρ_gt⟩ := h.norm_implicitCritX_gt_p
  obtain ⟨hg_an, hg0, hg1, hg2⟩ := deriv_implicitCritX_jet h
  obtain ⟨C_D, hCD_pos, N_D, hND_ge2, hD_bd⟩ := exists_norm_iteratedDeriv_cpow_inv_gamma_le α β hδ_e
  have hsaddle : ∀ m ∈ Finset.range (β + 1), ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀,
      ∃ C_err > 0, ∃ r₀ : ℕ, 1 ≤ r₀ ∧ ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖(∫ θ in (-δ)..δ, A_m m ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
            Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
            (g ((q : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))) ^ (-(r : ℤ))) -
          A_m m (q : ℂ) * Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)))‖ ≤
          C_err / (r : ℝ) := fun m hm ↦
    uniform_vSaddle_of_curve h.p_pos h.q_pos h.lam_pos hB h.chi1_eq
      (saddleM_apply H (p : ℂ) (q : ℂ) (lam : ℂ)) h.saddleM_im h.saddleM_re_neg
      hg_an hg0 hg1 hg2 (hAm_an m hm (q : ℂ) (mem_ball_self hδ₁_pos))
  let δ₀_m : ℕ → ℝ := fun m ↦ if hm : m ∈ Finset.range (β + 1) then
    Classical.choose (hsaddle m hm) else 1
  have hδ₀_pos : ∀ m : ℕ, 0 < δ₀_m m := fun m ↦ by
    dsimp [δ₀_m]; split_ifs with hm
    exacts [(Classical.choose_spec (hsaddle m hm)).1, one_pos]
  let δ_s : ℝ := (Finset.range (β + 1)).inf' Finset.nonempty_range_add_one δ₀_m
  have hδs_pos : 0 < δ_s := (Finset.lt_inf'_iff _).mpr fun m _ ↦ hδ₀_pos m
  let δ : ℝ := (1 / 2) * min (Real.pi / 2) (min (δ₁ / (2 * q)) (min (δ_gt / q) δ_s))
  have hδ_pos : 0 < δ := by positivity [Real.pi_pos, h.q_pos]
  have hδ_pi : δ ≤ Real.pi / 4 := by
    dsimp only [δ]
    linarith [min_le_left (Real.pi / 2) (min (δ₁ / (2 * q)) (min (δ_gt / q) δ_s))]
  have hδ_δ₁ : q * δ ≤ δ₁ / 4 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans (min_le_left _ _)) (by positivity)) h.q_pos.le).trans_eq
    (by field_simp [h.q_pos.ne']; ring)
  have hδ_δgt : q * δ ≤ δ_gt / 2 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by positivity))
    h.q_pos.le).trans_eq (by field_simp [h.q_pos.ne'])
  have hδ_mem : ∀ m (hm : m ∈ Finset.range (β + 1)),
      δ ∈ Ioo 0 (Classical.choose (hsaddle m hm)) := fun m hm ↦ ⟨hδ_pos, by
    have h1 : δ ≤ (1 / 2) * δ_s := mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
    linarith [show δ_s ≤ Classical.choose (hsaddle m hm) by
      simpa only [δ₀_m, dite_eq_left hm] using Finset.inf'_le δ₀_m hm]⟩
  let hS_spec := fun m hm ↦ (Classical.choose_spec (hsaddle m hm)).2 δ (hδ_mem m hm)
  let C_s : ℕ → ℝ := fun m ↦ if hm : m ∈ Finset.range (β + 1) then
    Classical.choose (hS_spec m hm) else 0
  let r_s : ℕ → ℕ := fun m ↦ if hm : m ∈ Finset.range (β + 1) then
    Classical.choose (Classical.choose_spec (hS_spec m hm)).2 else 0
  have hCs_nn : ∀ m : ℕ, 0 ≤ C_s m := fun m ↦ by
    dsimp [C_s]; split_ifs with hm
    exacts [(Classical.choose_spec (hS_spec m hm)).1.le, le_rfl]
  obtain ⟨η_off, hηoff_pos, C_off, hCoff_nn, hoff_bd⟩ := exists_off_arc_xCoeff_bound h hA α β hδ_pos
  let b_off : ℝ := Real.log ((p + η_off) / p)
  have hb_off_pos : 0 < b_off := Real.log_pos ((one_lt_div h.p_pos).mpr (by linarith))
  obtain ⟨N_off, hN_off⟩ := eventually_atTop.mp (((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (2 - α.re - δ_e) b_off hb_off_pos).comp tendsto_natCast_atTop_atTop).eventually
    (ge_mem_nhds zero_lt_one))
  let r_s_max : ℕ := (Finset.range (β + 1)).sup r_s
  let r₀ : ℕ := max N_D (max N_x (max N_off r_s_max))
  let C_v_err : ℝ := ∑ m ∈ Finset.range (β + 1), (β.choose m : ℝ) * C_D * C_s m
  have hCv_nn : 0 ≤ C_v_err := Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (hCs_nn m)
  let C : ℝ := 1 + (2 * Real.pi)⁻¹ * (2 * C_off * Real.pi + 2 * δ * C_x + C_v_err)
  refine ⟨C, by positivity [Real.pi_pos], r₀, le_trans hND_ge2 (le_max_left _ _),
    fun r s hr hrs ↦ ?_⟩
  have hr_ND : N_D ≤ r := (le_max_left _ _).trans hr
  have hr_Nx : N_x ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr_Noff : N_off ≤ r := by dsimp [r₀] at hr; omega
  have hr_ge2 : 2 ≤ r := hND_ge2.trans hr_ND; have hr_pos : (0 : ℝ) < r := by positivity
  let v : ℝ → ℂ := fun θ ↦ (q : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hv_cb0 : ∀ θ : ℝ, v θ ∈ closedBall (0 : ℂ) q := fun θ ↦ by
    rw [mem_closedBall, dist_zero_right, norm_mul, norm_real, Real.norm_of_nonneg h.q_pos.le,
      show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring, norm_exp_ofReal_mul_I, mul_one]
  have hv_dist : ∀ θ ∈ Icc (-δ) δ, ‖v θ - (q : ℂ)‖ ≤ q * δ := fun θ hθ ↦
    (norm_q_exp_I_sub_q_le h.q_pos θ).trans (mul_le_mul_of_nonneg_left (abs_le.mpr hθ) h.q_pos.le)
  have hv_cb1 : ∀ θ ∈ Icc (-δ) δ, v θ ∈ closedBall (q : ℂ) (δ₁ / 2) :=
    fun θ hθ ↦ mem_closedBall.mpr ((dist_eq_norm _ _).trans_le ((hv_dist θ hθ).trans (by linarith)))
  have hv_bgt : ∀ θ ∈ Icc (-δ) δ, v θ ∈ ball (q : ℂ) δ_gt :=
    fun θ hθ ↦ mem_ball.mpr ((dist_eq_norm _ _).trans_lt ((hv_dist θ hθ).trans_lt (by linarith)))
  have hv_b1 : ∀ θ ∈ Icc (-δ) δ, v θ ∈ ball (q : ℂ) δ₁ :=
    fun θ hθ ↦ closedBall_subset_ball (half_lt_self hδ₁_pos) (hv_cb1 θ hθ)
  have hρv_ge : ∀ θ ∈ Icc (-δ) δ, p ≤ ‖ρ (v θ)‖ := fun θ hθ ↦ by
    by_cases hvq : v θ = (q : ℂ)
    · rw [hvq, show ρ (q : ℂ) = (p : ℂ) from h.implicitCritX_self, norm_real,
        Real.norm_of_nonneg h.p_pos.le]
    · exact (hρ_gt (v θ) (hv_cb0 θ) hvq (hv_bgt θ hθ)).le
  have hp_ne : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr h.p_pos.ne'
  have hnorm_z : ∀ {a : ℝ} (_ : 0 ≤ a) (k : ℤ), ‖(a : ℂ) ^ k‖ = a ^ k := fun ha k ↦ by
    rw [norm_zpow, norm_real, Real.norm_of_nonneg ha]
  have hnorm_2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, ← ofReal_ofNat, ← ofReal_mul, norm_real, Real.norm_of_nonneg (by positivity)]
  let K_circ : ℝ → ℂ := fun θ ↦ Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) * xCoeff r (v θ)
  let K_sad : ℕ → ℝ → ℂ := fun m θ ↦
    A_m m (v θ) * Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) * (g (v θ)) ^ (-(r : ℤ))
  let E_pr : ℝ := (p : ℝ) ^ (-(r : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ_e)
  have hF_circ_int : ∀ a b : ℝ, IntervalIntegrable K_circ volume a b := fun a b ↦ by
    obtain ⟨_, _, _, hx_an⟩ := analyticOnNhd_xCoeff_logHIntegrand h hA α β r
    have hv_cont : Continuous v := continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))
    have hx_cont : Continuous (fun θ : ℝ ↦ xCoeff r (v θ)) := continuous_iff_continuousAt.mpr
      fun θ ↦ (hx_an (v θ) (by
        have hvn := hv_cb0 θ; rw [mem_closedBall, dist_zero_right] at hvn
        rw [mem_ball, dist_zero_right]; linarith)).continuousAt.comp hv_cont.continuousAt
    exact ((Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).mul
      hx_cont).intervalIntegrable a b
  have hS_int : ∀ m ∈ Finset.range (β + 1), IntervalIntegrable (K_sad m) volume (-δ) δ :=
    fun m hm ↦ by
      refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le (by linarith)]; intro θ hθ
      have hv_cont : ContinuousAt v θ := (continuous_const.mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal))).continuousAt
      have hg_ne : g (v θ) ≠ 0 :=
        div_ne_zero (norm_pos_iff.mp (lt_of_lt_of_le h.p_pos (hρv_ge θ hθ))) hp_ne
      exact ((((hAm_an m hm (v θ) (hv_b1 θ hθ)).continuousAt.comp_of_eq hv_cont rfl).mul
        (Complex.continuous_exp.comp (continuous_const.mul continuous_ofReal)).continuousAt).mul
        ((((hρ_an (v θ) (hv_b1 θ hθ)).div_const (c := (p : ℂ))).continuousAt.comp_of_eq
          hv_cont rfl).zpow₀ _ (Or.inl hg_ne))).continuousWithinAt
  let sq : ℂ := Complex.sqrt (2 * (Real.pi : ℂ) / (-(q : ℂ) ^ 2 * M * (r : ℂ)))
  let T_main : ℂ :=
    A (p : ℂ) (q : ℂ) * (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
      (r : ℂ) ^ (α - 1) / Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * M * (r : ℂ)) *
      (p : ℂ) ^ (-(r : ℤ)) * (q : ℂ) ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β *
      ∑ j ∈ Finset.range (β + 1), errCoeffDivGamma H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j
  have hsqrt_id : (2 * (Real.pi : ℂ))⁻¹ * sq =
      (Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * M * (r : ℂ)))⁻¹ := by
    have hMpos := h.neg_q_sq_mul_saddleM_pos
    let a : ℝ := (-((q : ℂ) ^ 2) * M).re; have ha_pos : 0 < a := hMpos.1
    have ha_eq : -(q : ℂ) ^ 2 * M = (a : ℂ) := Complex.ext rfl hMpos.2; have h2pi := Real.two_pi_pos
    have hsq1 : sq = ((Real.sqrt (2 * Real.pi / (a * (r : ℝ))) : ℝ) : ℂ) := by
      rw [show sq = Complex.sqrt (((2 * Real.pi / (a * (r : ℝ)) : ℝ) : ℂ)) by
          dsimp [sq]; rw [ha_eq]; push_cast; ring,
        Complex.sqrt_of_nonneg (zero_le_real.mpr (by positivity))]; rfl
    have hsq2 : Complex.sqrt (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * M * (r : ℂ)) =
        ((Real.sqrt (2 * Real.pi * a * (r : ℝ)) : ℝ) : ℂ) := by
      rw [show -2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * M * (r : ℂ) =
            2 * (Real.pi : ℂ) * (-(q : ℂ) ^ 2 * M) * (r : ℂ) by ring, ha_eq,
        show 2 * (Real.pi : ℂ) * (a : ℂ) * (r : ℂ) = ((2 * Real.pi * a * (r : ℝ) : ℝ) : ℂ) by
          push_cast; ring,
        Complex.sqrt_of_nonneg (zero_le_real.mpr (by positivity))]; rfl
    have hprod : Real.sqrt (2 * Real.pi / (a * r)) * Real.sqrt (2 * Real.pi * a * r) =
        2 * Real.pi := by
      rw [← Real.sqrt_mul (div_nonneg h2pi.le (mul_pos ha_pos hr_pos).le),
        show 2 * Real.pi / (a * r) * (2 * Real.pi * a * r) = (2 * Real.pi) ^ 2 by
          field_simp [ha_pos.ne', hr_pos.ne'], Real.sqrt_sq h2pi.le]
    rw [hsq1, hsq2]; norm_cast
    have hs2 : Real.sqrt (2 * Real.pi * a * r) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [Real.pi_pos.ne', hs2]; linarith [hprod]
  have hT_eq : T_main = (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) *
      ((-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ)) *
        ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * D m r * (A_m m (q : ℂ) * sq)) := by
    have hsum_A : ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * D m r * (A_m m (q : ℂ) * sq) =
        A (p : ℂ) (q : ℂ) * (-(p : ℂ) * partialX H p q) ^ (-α) * sq *
          ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) *
            (Complex.log (-1 / ((p : ℂ) * partialX H p q))) ^ (β - m) * D m r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      dsimp only [A_m, ρ]; rw [h.implicitCritX_self, hAm_pq m hm]; ring
    rw [hsum_A, sum_choose_errCoeffDivGamma H (p : ℂ) (q : ℂ) α β hr_ge2]
    dsimp only [T_main]; rw [div_eq_mul_inv _ (Complex.sqrt _), ← hsqrt_id]; ring
  let S_v : ℂ := (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) *
    ((-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ)) *
      ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * D m r * ∫ θ in (-δ)..δ, K_sad m θ)
  let inner_x : ℝ → ℂ := fun θ ↦ Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
    ((-1 : ℂ) ^ β * (ρ (v θ) ^ r)⁻¹ *
      ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * A_m m (v θ) * D m r)
  have hinner_pt : ∀ θ : ℝ, inner_x θ = (-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ)) *
      ∑ m ∈ Finset.range (β + 1), ((β.choose m : ℂ) * D m r) * K_sad m θ := fun θ ↦ by
    have hpg : (p : ℂ) ^ (-(r : ℤ)) * (g (v θ)) ^ (-(r : ℤ)) = (ρ (v θ) ^ r)⁻¹ := by
      dsimp only [g]; simp only [zpow_neg, zpow_natCast, div_pow, inv_div]
      rw [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero r hp_ne), one_mul]
    dsimp only [inner_x, K_sad]; simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [← hpg]; ring
  have hinner_int : IntervalIntegrable inner_x volume (-δ) δ :=
    ((IntervalIntegrable.sum (Finset.range (β + 1)) fun m hm ↦ (hS_int m hm).const_mul
      ((β.choose m : ℂ) * D m r)).const_mul _).congr
      (fun θ _ ↦ by simpa only [Finset.sum_apply] using (hinner_pt θ).symm)
  have hSx_eq : (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) * ∫ θ in (-δ)..δ, inner_x θ = S_v := by
    rw [intervalIntegral.integral_congr fun θ _ ↦ hinner_pt θ,
      intervalIntegral.integral_const_mul,
      intervalIntegral_finset_sum _ _ fun m hm ↦ (hS_int m hm).const_mul _]
    dsimp only [S_v]; congr 2; congr 1; ext m; exact intervalIntegral.integral_const_mul _ _
  have hsplit : (∫ θ in (-Real.pi)..Real.pi, K_circ θ) = (∫ θ in (-Real.pi)..(-δ), K_circ θ) +
      (∫ θ in (-δ)..δ, K_circ θ) + (∫ θ in δ..Real.pi, K_circ θ) :=
    (intervalIntegral.integral_add_adjacent_intervals (hF_circ_int (-Real.pi) (-δ))
      (hF_circ_int (-δ) δ)).symm ▸ (intervalIntegral.integral_add_adjacent_intervals
      (hF_circ_int (-Real.pi) δ) (hF_circ_int δ Real.pi)).symm
  have hoff_exp : (p + η_off) ^ (-(r : ℤ)) ≤ E_pr := by
    have h1 := hN_off r hr_Noff; dsimp only [Function.comp_def] at h1
    have h2 : Real.exp (-b_off * (r : ℝ)) ≤ (r : ℝ) ^ (α.re - 2 + δ_e) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hr_pos.le (α.re - 2 + δ_e))
      rwa [mul_one, ← mul_assoc, ← Real.rpow_add hr_pos,
        show (α.re - 2 + δ_e) + (2 - α.re - δ_e) = 0 by ring, Real.rpow_zero, one_mul] at hmul
    have hexp_eq : Real.exp (-b_off * (r : ℝ)) = (p / (p + η_off)) ^ r := by
      rw [show -b_off * (r : ℝ) = (r : ℝ) * (-b_off) by ring, Real.exp_nat_mul]; congr 1
      dsimp only [b_off]
      rw [Real.exp_neg, Real.exp_log (div_pos (by linarith [h.p_pos]) h.p_pos), inv_div]
    rw [show (p + η_off) ^ (-(r : ℤ)) = (p : ℝ) ^ (-(r : ℤ)) * Real.exp (-b_off * (r : ℝ)) by
      rw [hexp_eq, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, div_pow]
      field_simp [h.p_pos.ne', (by linarith [h.p_pos] : p + η_off ≠ 0)]]
    exact mul_le_mul_of_nonneg_left h2 (zpow_nonneg h.p_pos.le _)
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ))‖ = 1 := fun θ ↦ by
    rw [show -(s : ℂ) * Complex.I * (θ : ℂ) = ((-(s : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, norm_exp_ofReal_mul_I]
  have hoff_seg : ∀ {a b : ℝ}, -Real.pi ≤ a → a ≤ b → b ≤ Real.pi → b - a ≤ Real.pi →
      (∀ θ ∈ uIoc a b, δ ≤ |θ|) → ‖∫ θ in a..b, K_circ θ‖ ≤ C_off * Real.pi * E_pr := by
    intro a b ha hab hb _ hθδ
    have hpt : ∀ θ ∈ uIoc a b, ‖K_circ θ‖ ≤ C_off * (p + η_off) ^ (-(r : ℤ)) := fun θ hθ ↦ by
      have hθ' := hθ; rw [uIoc_of_le hab] at hθ
      dsimp only [K_circ]; rw [norm_mul, hexp_norm, one_mul]
      exact hoff_bd θ ⟨ha.trans hθ.1.le, hθ.2.trans hb⟩ (hθδ θ hθ') r
    have hba : |b - a| ≤ Real.pi := by rwa [abs_of_nonneg (sub_nonneg.mpr hab)]
    calc ‖∫ θ in a..b, K_circ θ‖ ≤ (C_off * (p + η_off) ^ (-(r : ℤ))) * |b - a| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hpt
      _ ≤ C_off * Real.pi * (p + η_off) ^ (-(r : ℤ)) := (mul_le_mul_of_nonneg_left hba
          (mul_nonneg hCoff_nn
            (zpow_nonneg (add_pos h.p_pos hηoff_pos).le _))).trans_eq (by ring)
      _ ≤ C_off * Real.pi * E_pr :=
          mul_le_mul_of_nonneg_left hoff_exp (mul_nonneg hCoff_nn Real.pi_pos.le)
  have hoff_L := hoff_seg (a := -Real.pi) (b := -δ) le_rfl (by linarith) (by linarith) (by linarith)
    fun θ hθ ↦ by
      rw [uIoc_of_le (by linarith)] at hθ; rw [abs_of_neg (by linarith [hθ.2])]; linarith [hθ.2]
  have hoff_R := hoff_seg (a := δ) (b := Real.pi) (by linarith) (by linarith) le_rfl (by linarith)
    fun θ hθ ↦ by
      rw [uIoc_of_le (by linarith)] at hθ; rw [abs_of_pos (by linarith [hθ.1])]; exact hθ.1.le
  have hx_err : ‖(∫ θ in (-δ)..δ, K_circ θ) - ∫ θ in (-δ)..δ, inner_x θ‖ ≤
      2 * δ * C_x * E_pr := by
    rw [← intervalIntegral.integral_sub (hF_circ_int (-δ) δ) hinner_int]
    have hpt : ∀ θ ∈ uIoc (-δ) δ, ‖K_circ θ - inner_x θ‖ ≤ C_x * E_pr := fun θ hθ ↦ by
      rw [uIoc_of_le (by linarith)] at hθ
      have hθI : θ ∈ Icc (-δ) δ := ⟨hθ.1.le, hθ.2⟩
      rw [show K_circ θ - inner_x θ = Complex.exp (-(s : ℂ) * Complex.I * (θ : ℂ)) *
          (xCoeff r (v θ) - (-1 : ℂ) ^ β * (ρ (v θ) ^ r)⁻¹ *
            ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * A_m m (v θ) * D m r) by
          dsimp only [K_circ, inner_x]; ring, norm_mul, hexp_norm, one_mul]
      have hρ_inv : (‖ρ (v θ)‖ ^ r)⁻¹ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact inv_anti₀ (pow_pos h.p_pos r) (pow_le_pow_left₀ h.p_pos.le (hρv_ge θ hθI) r)
      exact (hx_trans (v θ) (hv_cb1 θ hθI) r hr_Nx).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_inv hCx_pos.le)
          (Real.rpow_nonneg hr_pos.le _)).trans_eq (by dsimp only [E_pr]; ring))
    exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq <| by
      rw [abs_of_nonneg (by linarith)]; dsimp only [E_pr]; ring
  have hv_err : ‖S_v - T_main‖ ≤ (2 * Real.pi)⁻¹ * C_v_err * E_pr * (q : ℝ) ^ (-(s : ℤ)) := by
    rw [hT_eq]
    have hdiff_eq : S_v - (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) *
        ((-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ)) *
          ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * D m r * (A_m m (q : ℂ) * sq)) =
        (2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)) * ((-1 : ℂ) ^ β * (p : ℂ) ^ (-(r : ℤ))) *
          ∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * D m r *
            ((∫ θ in (-δ)..δ, K_sad m θ) - A_m m (q : ℂ) * sq) := by
      dsimp only [S_v]; rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
        ← mul_assoc ((2 * Real.pi : ℂ)⁻¹ * (q : ℂ) ^ (-(s : ℤ)))]
      congr 1; exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdiff_eq, norm_mul, norm_mul, norm_mul, hnorm_2pi, hnorm_z h.q_pos.le (-(s : ℤ)),
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_z h.p_pos.le (-(r : ℤ))]
    have hsum_bd : ‖∑ m ∈ Finset.range (β + 1), (β.choose m : ℂ) * D m r *
          ((∫ θ in (-δ)..δ, K_sad m θ) - A_m m (q : ℂ) * sq)‖ ≤
        C_v_err * (r : ℝ) ^ (α.re - 2 + δ_e) :=
      calc ‖∑ m ∈ Finset.range (β + 1), _‖ ≤ ∑ m ∈ Finset.range (β + 1), ‖_‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range (β + 1),
              (β.choose m : ℝ) * (C_D * (r : ℝ) ^ (α.re - 1 + δ_e)) * (C_s m / (r : ℝ)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hsad := (Classical.choose_spec (Classical.choose_spec (hS_spec m hm)).2).2
              r s (by simpa only [r_s, dite_eq_left hm] using ((Finset.le_sup hm :
                r_s m ≤ r_s_max).trans (le_max_right _ _)).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans hr))) hrs
            rw [norm_mul, norm_mul, Complex.norm_natCast]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hD_bd m hm r hr_ND) (Nat.cast_nonneg _))
              (by simpa only [C_s, dite_eq_left hm, v, M, sq, K_sad] using hsad)
              (norm_nonneg _) (by positivity)
        _ = C_v_err * (r : ℝ) ^ (α.re - 2 + δ_e) := by
            dsimp only [C_v_err]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_
            have hr_pow : (r : ℝ) ^ (α.re - 1 + δ_e) / (r : ℝ) = (r : ℝ) ^ (α.re - 2 + δ_e) := by
              rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hr_pos]; congr 1; ring
            rw [← hr_pow]; ring
    exact (mul_le_mul_of_nonneg_left hsum_bd
      (by positivity [Real.pi_pos, h.q_pos, h.p_pos])).trans_eq (by dsimp only [E_pr]; ring)
  have hx_total : ‖bivarCoeff (fun x y ↦ A x y * logHIntegrand H α β x y) r s - S_v‖ ≤
      (2 * Real.pi)⁻¹ * (2 * C_off * Real.pi + 2 * δ * C_x) * E_pr * (q : ℝ) ^ (-(s : ℤ)) := by
    rw [h.bivarCoeff_mul_logHIntegrand_eq_circleIntegral hA α β r s, hsplit, ← hSx_eq, ← mul_sub,
      norm_mul, norm_mul, hnorm_2pi, hnorm_z h.q_pos.le (-(s : ℤ)),
      show (∫ θ in (-Real.pi)..(-δ), K_circ θ) + (∫ θ in (-δ)..δ, K_circ θ) +
          (∫ θ in δ..Real.pi, K_circ θ) - ∫ θ in (-δ)..δ, inner_x θ =
        (∫ θ in (-Real.pi)..(-δ), K_circ θ) + (∫ θ in δ..Real.pi, K_circ θ) +
          ((∫ θ in (-δ)..δ, K_circ θ) - ∫ θ in (-δ)..δ, inner_x θ) by ring]
    exact (mul_le_mul_of_nonneg_left
      (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        ((add_le_add (add_le_add hoff_L hoff_R) hx_err).trans_eq
          (by ring : C_off * Real.pi * E_pr + C_off * Real.pi * E_pr + 2 * δ * C_x * E_pr =
            (2 * C_off * Real.pi + 2 * δ * C_x) * E_pr)))
      (by positivity [Real.pi_pos, h.q_pos])).trans_eq (by ring)
  calc ‖bivarCoeff (fun x y ↦ A x y * logHIntegrand H α β x y) r s - T_main‖
      ≤ ‖bivarCoeff (fun x y ↦ A x y * logHIntegrand H α β x y) r s - S_v‖ + ‖S_v - T_main‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ S_v _
    _ ≤ ((2 * Real.pi)⁻¹ * (2 * C_off * Real.pi + 2 * δ * C_x) + (2 * Real.pi)⁻¹ * C_v_err) *
          (E_pr * (q : ℝ) ^ (-(s : ℤ))) := (add_le_add hx_total hv_err).trans_eq (by ring)
    _ ≤ C * (p : ℝ) ^ (-(r : ℤ)) * (q : ℝ) ^ (-(s : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ_e) :=
        (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith :
          (2 * Real.pi)⁻¹ * (2 * C_off * Real.pi + 2 * δ * C_x) + (2 * Real.pi)⁻¹ * C_v_err ≤ C)
          (mul_nonneg (mul_nonneg (zpow_nonneg h.p_pos.le _) (Real.rpow_nonneg hr_pos.le _))
            (zpow_nonneg h.q_pos.le _))).trans_eq (by ring)

/-- **Uniform bivariate algebraico-logarithmic transfer (`A = 1`, core of `thm:logH`).** -/
theorem bivarCoeff_logHIntegrand_asymptotic
    {H : ℂ → ℂ → ℂ} {p q lam R₁ R₂ B δ_e : ℝ}
    (h : SmoothMinimalCritical H p q lam R₁ R₂)
    (α : ℂ) (β : ℕ) (hB : 0 ≤ B) (hδ_e : 0 < δ_e) :
    ∃ C > 0, ∃ r₀ : ℕ, 2 ≤ r₀ ∧
      ∀ (r s : ℕ), r₀ ≤ r → |(r : ℝ) - lam * (s : ℝ)| ≤ B →
        ‖bivarCoeff (logHIntegrand H α β) r s -
          (-1 : ℂ) ^ β * (-(p : ℂ) * partialX H p q) ^ (-α) *
            (r : ℂ) ^ (α - 1) /
              Complex.sqrt
                (-2 * (Real.pi : ℂ) * (q : ℂ) ^ 2 * saddleM H p q lam * (r : ℂ)) *
            (p : ℂ) ^ (-(r : ℤ)) * (q : ℂ) ^ (-(s : ℤ)) * (Real.log (r : ℝ) : ℂ) ^ β *
            ∑ j ∈ Finset.range (β + 1),
              errCoeffDivGamma H p q α β j / (Real.log (r : ℝ) : ℂ) ^ j‖ ≤
          C * (p : ℝ) ^ (-(r : ℤ)) * (q : ℝ) ^ (-(s : ℤ)) * (r : ℝ) ^ (α.re - 2 + δ_e) := by
  simpa only [one_mul] using
    h.bivarCoeff_mul_logHIntegrand_asymptotic (A := fun _ _ ↦ 1) analyticOnNhd_const α β hB hδ_e

end SmoothMinimalCritical

end Papers.arxiv_2405_08133
