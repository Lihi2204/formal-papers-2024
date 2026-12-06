module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mümün Can, Levent Kargın, Mehmet Cenkci,
   Ayhan Dil, "On certain harmonic zeta functions", arXiv:2403.07123,
   https://arxiv.org/abs/2403.07123. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_07123.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Analytic Continuation and Special Values of $\eta_H(s, a)$ and $\eta_{H^-}(s, a)$

Formalizes the analytic properties, Dirichlet series, special values, Taylor coefficients, and
parameter-shift identities of the alternating harmonic zeta functions $\eta_H(s, a)$ and
$\eta_{H^-}(s, a)$ from `C_H_Zeta.tex` (§1, §4, §5).

## Main declarations

- `etaHKernelC`, `etaHKernelC_def`, `etaHKernel_eq_etaHKernelC`: complex strip extension of
  `etaHKernel a` to $\{w \in \mathbb{C} : |\mathrm{Im}(w)| < \pi / 2\}$.
- `differentiableOn_etaHKernelC`, `analyticOnNhd_etaHKernelC`, `contDiff_etaHKernelC_ofReal`,
  `iteratedDeriv_etaHKernel_eq`, `norm_iteratedDeriv_etaHKernel_le`: holomorphy of
  `etaHKernelC a`, smooth extension to $0$, and Cauchy-estimate exponential decay of
  `iteratedDeriv N (etaHKernel a)`.
- `etaH_eq_iteratedDeriv_integral`, `etaH_eq_gamma_inv_integral`, `differentiable_etaH`,
  `analyticOnNhd_etaH`, `hasSum_etaH`, `etaH_two_eq`: $N$-independence of the Mellin integral for
  $\eta_H(s, a)$, entirety, Dirichlet series representation on $\mathrm{Re}(s) > 1$, and
  $\eta_H(s, 2) = \eta(s) - \eta_H(s, 1)$.
- `etaHKernel_one_eq_log_div`, `etaHKernelC_one_eq_log_div`, `etaH_zero_one`,
  `etaH_neg_nat_one`, `etaH_neg_two_mul_one`, `iteratedDeriv_etaH_one`,
  `etaH_one_hasSum_taylor`: closed-form kernel at $a = 1$, values at $s = 0$ and negative integers
  $-k$ and $-2m$, and Taylor series at $s = 1$ in terms of `gammaHTilde`.
- `integrableOn_etaHMinus`, `analyticOnNhd_etaHMinus_re_pos`, `hasSum_etaHMinus`: Mellin
  integrability and holomorphy of $\eta_{H^-}(s, a)$ on $\mathrm{Re}(s) > 0$, and Dirichlet series
  representation on $\mathrm{Re}(s) > 1$.

## Source correspondence (`C_H_Zeta.tex`)

- Eq. `(11)` (L1478–1482): `integrableOn_etaHMinus`, `analyticOnNhd_etaHMinus_re_pos`,
  `hasSum_etaHMinus`.
- L1553–1564 & L625–626: `iteratedDeriv_etaH_one`, `etaH_one_hasSum_taylor`.
- L1671–1672: `etaH_two_eq`.
- L1782 & L1799–1810: `etaH_zero_one`, `etaH_neg_nat_one`, `etaH_neg_two_mul_one`.
-/

public section

open Complex Real Filter MeasureTheory Finset PaperLib.DirichletEta
open scoped Topology

namespace Papers.arxiv_2403_07123

/-! ### Complex Strip Extension and Cauchy Decay of `etaHKernel` -/

/-- Complex strip extension of `etaHKernel a` to
$\{w \in \mathbb{C} : |\mathrm{Im}(w)| < \pi / 2\}$. -/
noncomputable def etaHKernelC (a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-(a : ℂ) * w) / (1 + Complex.exp (-w)) *
    ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-(a : ℂ) * (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ)))

/-- Definitional unfolding of `etaHKernelC`. -/
lemma etaHKernelC_def (a : ℝ) (w : ℂ) :
    etaHKernelC a w =
      Complex.exp (-(a : ℂ) * w) / (1 + Complex.exp (-w)) *
        ∫ u in Set.Ioi (0 : ℝ),
          Complex.exp (-(a : ℂ) * (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ))) := by rfl

private lemma isOpen_strip : IsOpen {w : ℂ | |w.im| < Real.pi / 2} :=
  isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const

private lemma isPreconnected_strip : IsPreconnected {w : ℂ | |w.im| < Real.pi / 2} := by
  have hEq : {w : ℂ | |w.im| < Real.pi / 2} =
      {w : ℂ | -(Real.pi / 2) < w.im} ∩ {w : ℂ | w.im < Real.pi / 2} := by
    ext w; simp [abs_lt]
  rw [hEq]
  exact ((convex_halfSpace_im_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected

private lemma neg_mem_strip {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    |(-w).im| < Real.pi / 2 := by
  simpa [Complex.neg_im, abs_neg] using hw

private lemma one_add_exp_strip_props {w : ℂ} (hw : |w.im| < Real.pi / 2) (u : ℝ) :
    0 < (Complex.exp (-w - (u : ℂ))).re ∧
      1 + Complex.exp (-w - (u : ℂ)) ≠ 0 ∧
      1 ≤ ‖1 + Complex.exp (-w - (u : ℂ))‖ ∧
      ‖Complex.exp (-w - (u : ℂ))‖ ≤ ‖1 + Complex.exp (-w - (u : ℂ))‖ ∧
      1 + Complex.exp (-w - (u : ℂ)) ∈ Complex.slitPlane := by
  have him : (-w - (u : ℂ)).im = -w.im := by simp
  have hcos : 0 < Real.cos (-w.im) := by
    rw [Real.cos_neg]; exact Real.cos_pos_of_mem_Ioo (abs_lt.mp hw)
  have hre : 0 < (Complex.exp (-w - (u : ℂ))).re := by
    rw [Complex.exp_re, him]; exact mul_pos (Real.exp_pos _) hcos
  have hre1 : 1 < (1 + Complex.exp (-w - (u : ℂ))).re := by
    rw [Complex.add_re, Complex.one_re]; linarith
  have hne : 1 + Complex.exp (-w - (u : ℂ)) ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [Complex.zero_re] at this; linarith
  have hnorm1 : 1 ≤ ‖1 + Complex.exp (-w - (u : ℂ))‖ := hre1.le.trans (Complex.re_le_norm _)
  have hnorm_le : ‖Complex.exp (-w - (u : ℂ))‖ ≤ ‖1 + Complex.exp (-w - (u : ℂ))‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.add_im,
      Complex.one_im, zero_add]
    nlinarith
  exact ⟨hre, hne, hnorm1, hnorm_le, Complex.mem_slitPlane_iff.mpr (.inl (by linarith))⟩

private lemma one_add_exp_neg_strip_props {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    1 + Complex.exp (-w) ≠ 0 ∧ 1 ≤ ‖1 + Complex.exp (-w)‖ ∧
      1 + Complex.exp (-w) ∈ Complex.slitPlane := by
  have h := one_add_exp_strip_props hw 0
  simp only [Complex.ofReal_zero, sub_zero] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩

private lemma neg_exp_ofReal_props {x : ℝ} (hx : 0 ≤ x) :
    ‖-Complex.exp (-(x : ℂ))‖ ≤ 1 ∧ -Complex.exp (-(x : ℂ)) ≠ 1 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [norm_neg, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (by linarith)
  · have hre := congrArg Complex.re h
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.neg_re, Complex.ofReal_re,
      Complex.one_re] at hre
    linarith [Real.exp_pos (-x)]

private lemma differentiableOn_log_one_add_exp_neg :
    DifferentiableOn ℂ (fun z : ℂ ↦ Complex.log (1 + Complex.exp (-z)))
      {w : ℂ | |w.im| < Real.pi / 2} := fun z hz ↦
  ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + Complex.exp (-w)) z).clog
    (one_add_exp_neg_strip_props hz).2.2).differentiableWithinAt

private lemma differentiableOn_one_add_exp_inv :
    DifferentiableOn ℂ (fun z : ℂ ↦ (1 + Complex.exp z)⁻¹)
      {w : ℂ | |w.im| < Real.pi / 2} := fun z hz ↦ by
  have hp := one_add_exp_neg_strip_props (neg_mem_strip hz)
  simp only [neg_neg] at hp
  exact (((differentiableAt_const (1 : ℂ)).add Complex.differentiableAt_exp).inv
    hp.1).differentiableWithinAt

private lemma norm_exp_div_one_add_exp_sq_le {w : ℂ} (hw : |w.im| < Real.pi / 2) (u : ℝ) :
    ‖Complex.exp (-w - (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ))) ^ 2‖ ≤ 1 := by
  have h := one_add_exp_strip_props hw u
  rw [norm_div, norm_pow, sq, ← div_div]
  have h1 : ‖Complex.exp (-w - (u : ℂ))‖ / ‖1 + Complex.exp (-w - (u : ℂ))‖ ≤ 1 :=
    (div_le_one (by linarith [h.2.2.1])).mpr h.2.2.2.1
  calc ‖Complex.exp (-w - (u : ℂ))‖ / ‖1 + Complex.exp (-w - (u : ℂ))‖ /
        ‖1 + Complex.exp (-w - (u : ℂ))‖
      ≤ 1 / ‖1 + Complex.exp (-w - (u : ℂ))‖ :=
        div_le_div_of_nonneg_right h1 (norm_nonneg _)
    _ ≤ 1 := div_le_one_of_le₀ h.2.2.1 (norm_nonneg _)

private lemma norm_exp_neg_mul_ofReal {a u : ℝ} :
    ‖Complex.exp (-(a : ℂ) * (u : ℂ))‖ = Real.exp (-a * u) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

private lemma integrableOn_etaHKernelC_inner {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hw : |w.im| < Real.pi / 2) :
    IntegrableOn
      (fun u : ℝ ↦ Complex.exp (-(a : ℂ) * (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ))))
      (Set.Ioi 0) := by
  have hcont : ContinuousOn
      (fun u : ℝ ↦ Complex.exp (-(a : ℂ) * (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ))))
      (Set.Ioi 0) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun u _ ↦ (one_add_exp_strip_props hw u).2.1
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
  rw [norm_div, norm_exp_neg_mul_ofReal]
  exact div_le_self (Real.exp_pos _).le (one_add_exp_strip_props hw u).2.2.1

/-- For `a > 0` and `x ≥ 0`, `etaHKernel a x` coincides with `etaHKernelC a (x : ℂ)`. -/
theorem etaHKernel_eq_etaHKernelC {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    etaHKernel a x = etaHKernelC a (x : ℂ) := by
  rw [etaHKernel_def, etaHKernelC_def]
  have ⟨hz_norm, hz1⟩ := neg_exp_ofReal_props hx
  have hphi := Complex.hurwitzLerchPhi_eq_gamma_inv_mul_integral
    (z := -Complex.exp (-(x : ℂ))) (s := 1) (a := (a : ℂ)) hz_norm hz1
    (by simpa using ha) (by simp)
  rw [hphi, Complex.Gamma_one, inv_one, one_mul]
  congr 1
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [sub_self, Complex.cpow_zero, one_mul, neg_mul, sub_neg_eq_add]
  rw [← Complex.exp_add, sub_eq_add_neg]

/-- `etaHKernelC a` is complex differentiable on the open strip `{w : ℂ | |w.im| < π / 2}` for
`a > 0`. -/
theorem differentiableOn_etaHKernelC {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (etaHKernelC a) {w : ℂ | |w.im| < Real.pi / 2} := by
  let S : Set ℂ := {w : ℂ | |w.im| < Real.pi / 2}
  intro w₀ hw₀
  have hpre : DifferentiableAt ℂ
      (fun w : ℂ ↦ Complex.exp (-(a : ℂ) * w) / (1 + Complex.exp (-w))) w₀ :=
    DifferentiableAt.div (by fun_prop) (by fun_prop) (one_add_exp_neg_strip_props hw₀).1
  let F : ℂ → ℝ → ℂ := fun w u ↦
    Complex.exp (-(a : ℂ) * (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    Complex.exp (-(a : ℂ) * (u : ℂ)) *
      (Complex.exp (-w - (u : ℂ)) / (1 + Complex.exp (-w - (u : ℂ))) ^ 2)
  have hS_nhds : S ∈ 𝓝 w₀ := isOpen_strip.mem_nhds hw₀
  have hF_meas : ∀ᶠ w in 𝓝 w₀,
      AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi (0 : ℝ))) := by
    filter_upwards [hS_nhds] with w hw
    exact (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u _ ↦ (one_add_exp_strip_props hw u).2.1).aestronglyMeasurable measurableSet_Ioi
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u _ ↦ pow_ne_zero 2 (one_add_exp_strip_props hw₀ u).2.1)).aestronglyMeasurable
      measurableSet_Ioi
  have h_bound : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ w ∈ S, ‖F' w u‖ ≤ Real.exp (-a * u) := by
    filter_upwards with u w hw
    dsimp only [F']; rw [norm_mul, norm_exp_neg_mul_ofReal]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (norm_exp_div_one_add_exp_sq_le hw u)
  have h_diff : ∀ᵐ u : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      ∀ w ∈ S, HasDerivAt (F · u) (F' w u) w := by
    filter_upwards with u w hw
    have hexp : HasDerivAt (fun z : ℂ ↦ 1 + Complex.exp (-z - (u : ℂ)))
        (-Complex.exp (-w - (u : ℂ))) w :=
      (((hasDerivAt_neg w).sub_const (u : ℂ)).cexp.const_add 1).congr_deriv (by ring)
    have hinv := (hexp.inv (one_add_exp_strip_props hw u).2.1).const_mul
      (Complex.exp (-(a : ℂ) * (u : ℂ)))
    refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
    · simp [F, div_eq_mul_inv]
    · simp [F', div_eq_mul_inv]
  have hint_diff : DifferentiableAt ℂ (fun w : ℂ ↦ ∫ u in Set.Ioi (0 : ℝ), F w u) w₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le hS_nhds hF_meas
      (integrableOn_etaHKernelC_inner ha hw₀) hF'_meas h_bound
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) h_diff).2.differentiableAt
  exact ((hpre.mul hint_diff).congr_of_eventuallyEq
    (Eventually.of_forall fun w ↦ (etaHKernelC_def a w).symm)).differentiableWithinAt

/-- `etaHKernelC a` is complex analytic on `{w : ℂ | |w.im| < π / 2}` for `a > 0`. -/
theorem analyticOnNhd_etaHKernelC {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (etaHKernelC a) {w : ℂ | |w.im| < Real.pi / 2} :=
  (differentiableOn_etaHKernelC ha).analyticOnNhd isOpen_strip

private lemma iteratedDeriv_comp_ofReal_eq_of_isOpen {g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hg : DifferentiableOn ℂ g S) (hreal : ∀ t : ℝ, (t : ℂ) ∈ S) :
    ∀ (N : ℕ) (t : ℝ),
      iteratedDeriv N (fun u : ℝ ↦ g (u : ℂ)) t = iteratedDeriv N g (t : ℂ) := by
  have hdiff_iter : ∀ n : ℕ, DifferentiableOn ℂ (iteratedDeriv n g) S := fun n ↦ by
    induction n with
    | zero => simpa [iteratedDeriv_zero] using hg
    | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hS
  intro N
  induction N with
  | zero => intro t; simp [iteratedDeriv_zero]
  | succ N ih =>
    intro t
    have heq : iteratedDeriv N (fun u : ℝ ↦ g (u : ℂ)) = fun u : ℝ ↦ iteratedDeriv N g (u : ℂ) :=
      funext ih
    rw [iteratedDeriv_succ, heq, iteratedDeriv_succ]
    exact (((hdiff_iter N).differentiableAt (hS.mem_nhds (hreal t))).hasDerivAt.comp_ofReal).deriv

/-- For `a > 0`, the real restriction `t ↦ etaHKernelC a (t : ℂ)` is smooth on all of `ℝ`,
providing the smooth extension of `etaHKernel a` to `t = 0`. -/
theorem contDiff_etaHKernelC_ofReal {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ etaHKernelC a (t : ℂ)) :=
  contDiffOn_univ.mp
    ((((differentiableOn_etaHKernelC ha).contDiffOn isOpen_strip).restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff.contDiffOn fun t _ ↦ by simp [Real.pi_pos])

/-- For `a > 0` and every `N : ℕ`, `iteratedDeriv N (etaHKernel a)` agrees on `Set.Ioi 0` with
`iteratedDeriv N (fun u : ℝ ↦ etaHKernelC a (u : ℂ))`. -/
theorem iteratedDeriv_etaHKernel_eq {a : ℝ} (ha : 0 < a) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv N (etaHKernel a) t = iteratedDeriv N (fun u : ℝ ↦ etaHKernelC a (u : ℂ)) t :=
  Set.EqOn.iteratedDeriv_of_isOpen (fun _ hx ↦ etaHKernel_eq_etaHKernelC ha (le_of_lt hx))
    isOpen_Ioi N ht

private lemma closedBall_ofReal_half_subset_strip (t : ℝ) :
    Metric.closedBall (t : ℂ) (1 / 2) ⊆ {w : ℂ | |w.im| < Real.pi / 2} := by
  intro z hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have him : |z.im| ≤ 1 / 2 := by
    simpa [Complex.sub_im, Complex.ofReal_im, sub_zero] using
      (Complex.abs_im_le_norm (z - (t : ℂ))).trans hz
  change |z.im| < Real.pi / 2; linarith [Real.pi_gt_three]

private lemma norm_etaHKernelC_le_on_ball {a : ℝ} (ha : 0 < a) (t : ℝ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (t : ℂ) (1 / 2)) :
    ‖etaHKernelC a z‖ ≤ Real.exp (a / 2) * a⁻¹ * Real.exp (-a * t) := by
  have hzS : |z.im| < Real.pi / 2 := closedBall_ofReal_half_subset_strip t hz
  rw [Metric.mem_closedBall, Complex.dist_eq] at hz
  have hre : t - z.re ≤ 1 / 2 := by
    have h1 := (Complex.abs_re_le_norm (z - (t : ℂ))).trans hz
    rw [Complex.sub_re, Complex.ofReal_re] at h1
    linarith [(neg_le_abs (z.re - t)).trans h1]
  have hexp_z : ‖Complex.exp (-(a : ℂ) * z)‖ ≤ Real.exp (a / 2) * Real.exp (-a * t) := by
    rw [Complex.norm_exp, show (-(a : ℂ) * z).re = -a * z.re by simp [Complex.mul_re],
      ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  let I : ℂ := ∫ u in Set.Ioi (0 : ℝ),
    Complex.exp (-(a : ℂ) * (u : ℂ)) / (1 + Complex.exp (-z - (u : ℂ)))
  have hint_le : ‖I‖ ≤ a⁻¹ := by
    calc ‖I‖ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * u) := by
          refine MeasureTheory.norm_integral_le_of_norm_le
            (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
          rw [norm_div, norm_exp_neg_mul_ofReal]
          exact div_le_self (Real.exp_pos _).le (one_add_exp_strip_props hzS u).2.2.1
      _ = a⁻¹ := by
          rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0, mul_zero, Real.exp_zero,
            neg_div_neg_eq, one_div]
  rw [etaHKernelC_def, norm_mul, norm_div]
  change (‖Complex.exp (-(a : ℂ) * z)‖ / ‖1 + Complex.exp (-z)‖) * ‖I‖ ≤ _
  calc (‖Complex.exp (-(a : ℂ) * z)‖ / ‖1 + Complex.exp (-z)‖) * ‖I‖
      ≤ ‖Complex.exp (-(a : ℂ) * z)‖ * a⁻¹ :=
        mul_le_mul (div_le_self (norm_nonneg _) (one_add_exp_neg_strip_props hzS).2.1)
          hint_le (norm_nonneg _) (norm_nonneg _)
    _ ≤ Real.exp (a / 2) * a⁻¹ * Real.exp (-a * t) :=
        (mul_le_mul_of_nonneg_right hexp_z (inv_nonneg.mpr ha.le)).trans_eq (by ring)

private lemma norm_iteratedDeriv_etaHKernelC_ofReal_le {a : ℝ} (ha : 0 < a) (N : ℕ) (t : ℝ) :
    ‖iteratedDeriv N (fun u : ℝ ↦ etaHKernelC a (u : ℂ)) t‖ ≤
      ((N.factorial : ℝ) * 2 ^ N * Real.exp (a / 2) * a⁻¹) * Real.exp (-a * t) := by
  rw [iteratedDeriv_comp_ofReal_eq_of_isOpen isOpen_strip (differentiableOn_etaHKernelC ha)
    (fun u ↦ by simp [Real.pi_pos]) N t]
  have hdiff : DifferentiableOn ℂ (etaHKernelC a) (Metric.closedBall (t : ℂ) (1 / 2)) :=
    (differentiableOn_etaHKernelC ha).mono (closedBall_ofReal_half_subset_strip t)
  have hcf := hdiff.circleIntegral_one_div_sub_center_pow_smul (by norm_num : (0 : ℝ) < 1 / 2) N
  let M : ℝ := Real.exp (a / 2) * a⁻¹ * Real.exp (-a * t)
  have hinv : 1 / (1 / 2 : ℝ) ^ (N + 1) = 2 ^ (N + 1) := by
    rw [one_div, one_div, inv_pow, inv_inv]
  have hcirc := circleIntegral.norm_integral_le_of_norm_le_const (c := (t : ℂ))
    (R := (1 / 2 : ℝ)) (f := fun z ↦ (1 / (z - (t : ℂ)) ^ (N + 1)) • etaHKernelC a z)
    (C := 2 ^ (N + 1) * M) (by norm_num) fun z hz ↦ by
      have hz_ball : z ∈ Metric.closedBall (t : ℂ) (1 / 2) := Metric.sphere_subset_closedBall hz
      rw [Metric.mem_sphere, Complex.dist_eq] at hz
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz, hinv]
      exact mul_le_mul_of_nonneg_left (norm_etaHKernelC_le_on_ball ha t hz_ball) (by positivity)
  rw [hcf, smul_eq_mul, norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
    Complex.norm_natCast] at hcirc
  have hNf : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hrhs : 2 * Real.pi * (1 / 2 : ℝ) * (2 ^ (N + 1) * M) =
      (2 * Real.pi / (N.factorial : ℝ)) *
        ((N.factorial : ℝ) * 2 ^ N * Real.exp (a / 2) * a⁻¹ * Real.exp (-a * t)) := by
    rw [pow_succ]; dsimp only [M]; field_simp [hNf]
  exact le_of_mul_le_mul_left (hcirc.trans_eq hrhs) (by positivity)

/-- Exponential decay bound for all derivatives of `etaHKernel a` on `(0, ∞)`, proved via Cauchy
estimates on disks of radius `1 / 2`. -/
theorem norm_iteratedDeriv_etaHKernel_le {a : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Ioi (0 : ℝ),
      ‖iteratedDeriv N (etaHKernel a) t‖ ≤ C * Real.exp (-a * t) := by
  refine ⟨(N.factorial : ℝ) * 2 ^ N * Real.exp (a / 2) * a⁻¹, by positivity, fun t ht ↦ ?_⟩
  rw [iteratedDeriv_etaHKernel_eq ha N ht]
  exact norm_iteratedDeriv_etaHKernelC_ofReal_le ha N t

/-! ### Mellin Integral Infrastructure, Entirety, and Dirichlet Series of `etaH` -/

private lemma abs_log_le_rpow_add {η : ℝ} (hη : 0 < η) {t : ℝ} (ht : 0 < t) :
    |Real.log t| ≤ η⁻¹ * t ^ (-η) + t := by
  by_cases ht1 : t ≤ 1
  · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1), ← Real.log_inv]
    have h1 : η * Real.log t⁻¹ ≤ t⁻¹ ^ η := by
      rw [← Real.log_rpow (inv_pos.mpr ht)]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr ht) _)).trans
        (sub_le_self _ zero_le_one)
    rw [Real.inv_rpow ht.le, ← Real.rpow_neg ht.le] at h1
    have h2 : Real.log t⁻¹ ≤ η⁻¹ * t ^ (-η) := by
      calc Real.log t⁻¹ = η⁻¹ * (η * Real.log t⁻¹) := by field_simp [hη.ne']
        _ ≤ η⁻¹ * t ^ (-η) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hη.le)
    linarith [ht.le]
  · push Not at ht1
    rw [abs_of_pos (Real.log_pos ht1)]
    exact le_add_of_nonneg_of_le (by positivity)
      ((Real.log_le_sub_one_of_pos ht).trans (sub_le_self _ zero_le_one))

private lemma integrableOn_rpow_mul_log_dom (a σ₁ σ₂ K₁ K₂ : ℝ) (ha : 0 < a) (hσ₁ : 0 < σ₁)
    (hσ₁₂ : σ₁ ≤ σ₂) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) :
    ∃ dom : ℝ → ℝ, IntegrableOn dom (Set.Ioi 0) ∧
      ∀ {s t : ℝ}, σ₁ < s → s < σ₂ → 0 < t →
        t ^ (s - 1) * (K₁ * |Real.log t| + K₂ * |Real.log t| ^ 2) * Real.exp (-a * t) ≤
          dom t := by
  let η : ℝ := σ₁ / 4
  have hη : 0 < η := by positivity
  let dom : ℝ → ℝ := fun t ↦
    (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) *
      (K₁ * (η⁻¹ * t ^ (-η) + t) + 2 * K₂ * ((η⁻¹) ^ 2 * t ^ (-(2 * η)) + t ^ 2)) *
      Real.exp (-a * t)
  refine ⟨dom, ?_, fun {s t} hs1 hs2 ht ↦ ?_⟩
  · have int_pair : ∀ c : ℝ, 0 < σ₁ + c →
        IntegrableOn (fun t : ℝ ↦ (t ^ (σ₁ - 1) + t ^ (σ₂ - 1)) * t ^ c * Real.exp (-a * t))
          (Set.Ioi 0) := fun c hc ↦ by
      have i1 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hc ha
      have i2 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < σ₂ + c) ha
      refine (i1.add i2).congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      rw [Set.mem_Ioi] at ht; simp only [Pi.add_apply, add_mul]
      rw [← Real.rpow_add ht, ← Real.rpow_add ht, neg_mul]
      congr 1 <;> congr 1 <;> ring_nf
    have iA := (int_pair (-η) (by dsimp [η]; linarith)).const_mul (K₁ * η⁻¹)
    have iB := (int_pair 1 (by linarith)).const_mul K₁
    have iC := (int_pair (-(2 * η)) (by dsimp [η]; linarith)).const_mul (2 * K₂ * (η⁻¹) ^ 2)
    have iD := (int_pair 2 (by linarith)).const_mul (2 * K₂)
    refine (((iA.add iB).add iC).add iD).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Set.mem_Ioi] at ht; simp only [Pi.add_apply, dom]
    rw [Real.rpow_one, show t ^ (2 : ℝ) = t ^ (2 : ℕ) by simp]; ring
  · have hpow : t ^ (s - 1) ≤ t ^ (σ₁ - 1) + t ^ (σ₂ - 1) := by
      by_cases ht1 : t ≤ 1
      · exact le_add_of_le_of_nonneg
          (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)) (Real.rpow_nonneg ht.le _)
      · push Not at ht1
        exact le_add_of_nonneg_of_le (Real.rpow_nonneg ht.le _)
          (Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith))
    have hlog1 := abs_log_le_rpow_add hη ht
    have hlog2 : |Real.log t| ^ 2 ≤ 2 * ((η⁻¹) ^ 2 * t ^ (-(2 * η)) + t ^ 2) := by
      have hsq : |Real.log t| ^ 2 ≤ (η⁻¹ * t ^ (-η) + t) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlog1 2
      have htwo := two_mul_le_add_sq (η⁻¹ * t ^ (-η)) t
      have hrp : (t ^ (-η)) ^ 2 = t ^ (-(2 * η)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring
      nlinarith [mul_pow (η⁻¹) (t ^ (-η)) 2]
    have hmid : K₁ * |Real.log t| + K₂ * |Real.log t| ^ 2 ≤
        K₁ * (η⁻¹ * t ^ (-η) + t) + 2 * K₂ * ((η⁻¹) ^ 2 * t ^ (-(2 * η)) + t ^ 2) := by
      linarith [mul_le_mul_of_nonneg_left hlog1 hK₁, mul_le_mul_of_nonneg_left hlog2 hK₂]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hpow hmid (by positivity) (by positivity)) (Real.exp_pos _).le

private lemma integrableOn_mellin_of_log_exp_bound {a K₁ K₂ : ℝ} (ha : 0 < a) (hK₂ : 0 ≤ K₂)
    {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖g t‖ ≤ (K₁ + K₂ * |Real.log t|) * Real.exp (-a * t))
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * g t) (Set.Ioi 0) := by
  have hbase := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs ha).const_mul K₁
  obtain ⟨dom, hdom_int, hdom_le⟩ := integrableOn_rpow_mul_log_dom a (s.re / 2) (s.re + 1)
    K₂ 0 ha (half_pos hs) (by linarith) hK₂ le_rfl
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * g t)
      (volume.restrict (Set.Ioi 0)) :=
    (ContinuousOn.mul (fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t (s - 1)
      (.inr (ne_of_gt ht))).continuousWithinAt) hg_cont).aestronglyMeasurable measurableSet_Ioi
  refine (hbase.add hdom_int).mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Set.mem_Ioi] at ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.sub_re, Complex.one_re]
  have hdom_t := hdom_le (half_lt_self hs) (lt_add_one s.re) ht
  calc t ^ (s.re - 1) * ‖g t‖
      ≤ t ^ (s.re - 1) * ((K₁ + K₂ * |Real.log t|) * Real.exp (-a * t)) :=
        mul_le_mul_of_nonneg_left (hg_bound t ht) (Real.rpow_nonneg ht.le _)
    _ = K₁ * (t ^ (s.re - 1) * Real.exp (-(a * t))) +
          t ^ (s.re - 1) * (K₂ * |Real.log t| + 0 * |Real.log t| ^ 2) * Real.exp (-a * t) := by
        rw [neg_mul]; ring
    _ ≤ ((fun x ↦ K₁ * (x ^ (s.re - 1) * Real.exp (-(a * x)))) + dom) t :=
        add_le_add_right hdom_t _

private lemma differentiableAt_mellin_of_log_exp_bound {a K₁ K₂ : ℝ} (ha : 0 < a) (hK₁ : 0 ≤ K₁)
    (hK₂ : 0 ≤ K₂) {g : ℝ → ℂ} (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_bound : ∀ t ∈ Set.Ioi (0 : ℝ), ‖g t‖ ≤ (K₁ + K₂ * |Real.log t|) * Real.exp (-a * t))
    {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t) s₀ := by
  let σ₁ : ℝ := s₀.re / 2
  let σ₂ : ℝ := s₀.re + 1
  let V : Set ℂ := {s : ℂ | σ₁ < s.re ∧ s.re < σ₂}
  have hV_nhds : V ∈ 𝓝 s₀ := IsOpen.mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))
    ⟨half_lt_self hs₀, by simp [σ₂]⟩
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * g t) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    Eventually.of_forall fun s ↦ (ContinuousOn.mul (fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (s - 1)
        (.inr (ne_of_gt ht))).continuousWithinAt) hg_cont).aestronglyMeasurable measurableSet_Ioi
  have hF_int := integrableOn_mellin_of_log_exp_bound ha hK₂ hg_cont hg_bound hs₀
  let F' : ℂ → ℝ → ℂ := fun s t ↦ (t : ℂ) ^ (s - 1) * (Real.log t : ℂ) * g t
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (ContinuousOn.mul (ContinuousOn.mul (fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (s₀ - 1)
        (.inr (ne_of_gt ht))).continuousWithinAt)
      (fun t ht ↦ (Complex.continuous_ofReal.continuousAt.comp
        (Real.continuousAt_log (ne_of_gt ht))).continuousWithinAt))
      hg_cont).aestronglyMeasurable measurableSet_Ioi
  obtain ⟨dom, hdom_int, hdom_le⟩ := integrableOn_rpow_mul_log_dom a σ₁ σ₂ K₁ K₂ ha
    (half_pos hs₀) (by dsimp [σ₁, σ₂]; linarith) hK₁ hK₂
  have h_bound : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ s ∈ V, ‖F' s t‖ ≤ dom t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    rw [Set.mem_Ioi] at ht; dsimp only [F']
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_real,
      Real.norm_eq_abs, Complex.sub_re, Complex.one_re]
    calc t ^ (s.re - 1) * |Real.log t| * ‖g t‖
        ≤ t ^ (s.re - 1) * |Real.log t| * ((K₁ + K₂ * |Real.log t|) * Real.exp (-a * t)) :=
          mul_le_mul_of_nonneg_left (hg_bound t ht)
            (mul_nonneg (Real.rpow_nonneg ht.le _) (abs_nonneg _))
      _ = t ^ (s.re - 1) * (K₁ * |Real.log t| + K₂ * |Real.log t| ^ 2) * Real.exp (-a * t) := by
          ring
      _ ≤ dom t := hdom_le hs.1 hs.2 ht
  have h_diff : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)), ∀ s ∈ V,
      HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1) * g t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    rw [Set.mem_Ioi] at ht
    have hlog : (t : ℂ).log = (Real.log t : ℂ) := (Complex.ofReal_log ht.le).symm
    have h1 : HasDerivAt (fun w : ℂ ↦ w - 1) 1 s := by
      simpa using (differentiableAt_id.sub_const (1 : ℂ)).hasDerivAt
    have hcp : HasDerivAt (fun w : ℂ ↦ (t : ℂ) ^ (w - 1))
        ((t : ℂ) ^ (s - 1) * (Real.log t : ℂ)) s := by
      simpa [hlog] using h1.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ht.ne'))
    exact hcp.mul_const (g t)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV_nhds hF_meas hF_int hF'_meas
    h_bound hdom_int h_diff).2.differentiableAt

private lemma differentiableAt_inv_gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (fun w : ℂ ↦ (Complex.Gamma w)⁻¹) z := by
  have hnotneg : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ by
    have hre := congrArg Complex.re hm; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  exact (Complex.differentiableAt_Gamma z hnotneg).inv (Complex.Gamma_ne_zero_of_re_pos hz)

private lemma integrableOn_cpow_mul_iteratedDeriv_etaHKernelR {a : ℝ} (ha : 0 < a) {w : ℂ}
    (hw : 0 < w.re) (N : ℕ) :
    IntegrableOn
      (fun t : ℝ ↦ (t : ℂ) ^ (w - 1) * iteratedDeriv N (fun u : ℝ ↦ etaHKernelC a (u : ℂ)) t)
      (Set.Ioi 0) :=
  integrableOn_mellin_of_log_exp_bound ha
    (K₁ := (N.factorial : ℝ) * 2 ^ N * Real.exp (a / 2) * a⁻¹) (K₂ := 0) le_rfl
    ((contDiff_etaHKernelC_ofReal ha).continuous_iteratedDeriv N (by simp)).continuousOn
    (fun t _ ↦ by simpa using norm_iteratedDeriv_etaHKernelC_ofReal_le ha N t) hw

private lemma etaH_ibp_step {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.re) (N : ℕ) :
    (Complex.Gamma w)⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (w - 1) * iteratedDeriv N (fun u : ℝ ↦ etaHKernelC a (u : ℂ)) t =
      -(Complex.Gamma (w + 1))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((w + 1) - 1) *
            iteratedDeriv (N + 1) (fun u : ℝ ↦ etaHKernelC a (u : ℂ)) t := by
  let g : ℝ → ℂ := fun u ↦ etaHKernelC a (u : ℂ)
  let C : ℝ := (N.factorial : ℝ) * 2 ^ N * Real.exp (a / 2) * a⁻¹
  have hC : 0 ≤ C := by positivity
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
  have hdiff_g : ∀ t : ℝ, HasDerivAt (iteratedDeriv N g) (iteratedDeriv (N + 1) g t) t :=
    fun t ↦ by
      rw [iteratedDeriv_succ]
      exact (((contDiff_etaHKernelC_ofReal ha).differentiable_iteratedDeriv
        N (by simp)) t).hasDerivAt
  let F : ℝ → ℂ := fun t ↦ if t = 0 then 0 else (t : ℂ) ^ w * iteratedDeriv N g t
  let F' : ℝ → ℂ := fun t ↦ w * (t : ℂ) ^ (w - 1) * iteratedDeriv N g t +
    (t : ℂ) ^ w * iteratedDeriv (N + 1) g t
  have hF0 : F 0 = 0 := ite_eq_left rfl
  have hF_cont : ContinuousWithinAt F (Set.Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, hF0, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    refine ⟨(ε / (C + 1)) ^ (1 / w.re), Real.rpow_pos_of_pos (div_pos hε (by linarith)) _,
      fun t ht hdist ↦ ?_⟩
    rw [Set.mem_Ioi] at ht; rw [Real.dist_eq, sub_zero, abs_of_pos ht] at hdist
    simp only [F, ite_eq_right ht.ne', dist_zero_right, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ht]
    have htr : t ^ w.re < ε / (C + 1) := by
      calc t ^ w.re < ((ε / (C + 1)) ^ (1 / w.re)) ^ w.re :=
            Real.rpow_lt_rpow ht.le hdist hw
        _ = ε / (C + 1) := by
            rw [← Real.rpow_mul (div_nonneg hε.le (by linarith)), one_div_mul_cancel hw.ne',
              Real.rpow_one]
    calc t ^ w.re * ‖iteratedDeriv N g t‖
        ≤ t ^ w.re * (C * Real.exp (-a * t)) :=
          mul_le_mul_of_nonneg_left (norm_iteratedDeriv_etaHKernelC_ofReal_le ha N t)
            (Real.rpow_nonneg ht.le _)
      _ ≤ t ^ w.re * C := mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
            (Real.rpow_nonneg ht.le _)
      _ ≤ (ε / (C + 1)) * C := mul_le_mul_of_nonneg_right htr.le hC
      _ < (ε / (C + 1)) * (C + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by linarith))
      _ = ε := div_mul_cancel₀ ε (by linarith)
  have hF_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt F (F' t) t := fun t ht ↦ by
    rw [Set.mem_Ioi] at ht
    have hcpow : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ w) (w * (t : ℂ) ^ (w - 1)) t := by
      have hslit : ((t : ℝ) : ℂ) ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (.inl (by exact_mod_cast ht))
      simpa using (differentiableAt_id.hasDerivAt.cpow_const (c := w) hslit).comp_ofReal
    refine (hcpow.mul (hdiff_g t)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds ht.ne'] with u hu; simp [F, hu]
  have h1 := (integrableOn_cpow_mul_iteratedDeriv_etaHKernelR ha hw N).const_mul w
  have h2 := integrableOn_cpow_mul_iteratedDeriv_etaHKernelR ha (w := w + 1)
    (by simpa [Complex.add_re, Complex.one_re] using add_pos hw zero_lt_one) (N + 1)
  have hF'_int : IntegrableOn F' (Set.Ioi 0) :=
    (h1.add h2).congr (ae_of_all _ fun t ↦ by
      simp only [Pi.add_apply, F', g, add_sub_cancel_right, mul_assoc])
  have hF_top : Tendsto F atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ (by
      simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero w.re a ha).const_mul C))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp only [F, ite_eq_right ht.ne', norm_mul, norm_norm,
      Complex.norm_cpow_eq_rpow_re_of_pos ht, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    calc t ^ w.re * ‖iteratedDeriv N g t‖
        ≤ t ^ w.re * (C * Real.exp (-a * t)) :=
          mul_le_mul_of_nonneg_left (norm_iteratedDeriv_etaHKernelC_ofReal_le ha N t)
            (Real.rpow_nonneg ht.le _)
      _ = C * (t ^ w.re * Real.exp (-(a * t))) := by rw [neg_mul]; ring
  have hibp := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hF_cont hF_deriv hF'_int hF_top
  have hsplit : ∫ t in Set.Ioi (0 : ℝ), F' t =
      (w * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) * iteratedDeriv N g t) +
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((w + 1) - 1) * iteratedDeriv (N + 1) g t := by
    calc ∫ t in Set.Ioi (0 : ℝ), F' t
        = ∫ t in Set.Ioi (0 : ℝ), (w * ((t : ℂ) ^ (w - 1) * iteratedDeriv N g t) +
            (t : ℂ) ^ ((w + 1) - 1) * iteratedDeriv (N + 1) g t) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
            simp only [F', add_sub_cancel_right, mul_assoc]
      _ = _ := by
          dsimp only [g]
          rw [MeasureTheory.integral_add h1 h2, MeasureTheory.integral_const_mul]
  rw [hF0, sub_self, hsplit] at hibp
  have hint_eq := congrArg (w⁻¹ * ·) (eq_neg_of_add_eq_zero_left hibp)
  dsimp only [g] at hint_eq
  rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul, mul_neg] at hint_eq
  rw [hint_eq, Complex.Gamma_add_one w hw0, mul_inv]; ring

private lemma etaH_ibp_iterated {a : ℝ} (ha : 0 < a) {s : ℂ} {n : ℕ} (hn : 0 < (s + (n : ℂ)).re)
    (k : ℕ) :
    (-1 : ℂ) ^ n * (Complex.Gamma (s + (n : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (n : ℂ) - 1) * iteratedDeriv n (etaHKernel a) t =
      (-1 : ℂ) ^ (n + k) * (Complex.Gamma (s + ((n + k : ℕ) : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + ((n + k : ℕ) : ℂ) - 1) *
          iteratedDeriv (n + k) (etaHKernel a) t := by
  have hcongr : ∀ m : ℕ,
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) * iteratedDeriv m (etaHKernel a) t =
        ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (m : ℂ) - 1) *
          iteratedDeriv m (fun u : ℝ ↦ etaHKernelC a (u : ℂ)) t := fun m ↦
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [iteratedDeriv_etaHKernel_eq ha m ht]
  rw [hcongr n, hcongr (n + k)]
  induction k with
  | zero => simp
  | succ k ih =>
    have hnk : 0 < (s + ((n + k : ℕ) : ℂ)).re := by
      simp only [Complex.add_re, Complex.natCast_re] at hn ⊢; push_cast; linarith
    have hstep := etaH_ibp_step ha hnk (n + k)
    rw [show n + (k + 1) = (n + k) + 1 by omega, pow_succ (-1 : ℂ) (n + k),
      show s + (((n + k) + 1 : ℕ) : ℂ) = s + ((n + k : ℕ) : ℂ) + 1 by push_cast; ring]
    linear_combination ih + (-1 : ℂ) ^ (n + k) * hstep

/-- For any `N : ℕ` with `0 < (s + N).re` and `a > 0`, `etaH s a` equals the `N`-fold
integrated-by-parts Mellin integral. -/
theorem etaH_eq_iteratedDeriv_integral {a : ℝ} (ha : 0 < a) {s : ℂ} {N : ℕ}
    (hN : 0 < (s + (N : ℂ)).re) :
    etaH s a =
      (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s + (N : ℂ) - 1) * iteratedDeriv N (etaHKernel a) t := by
  rw [etaH_def]
  set N₀ := Nat.floor (max 0 (1 - s.re)) + 1
  have hN₀ : 0 < (s + (N₀ : ℂ)).re := by
    have hle : max 0 (1 - s.re) < (N₀ : ℝ) := by
      simpa [N₀] using Nat.lt_floor_add_one (max 0 (1 - s.re))
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [le_max_left (0 : ℝ) (1 - s.re), le_max_right (0 : ℝ) (1 - s.re)]
  rcases le_total N₀ N with hle | hle
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]; exact etaH_ibp_iterated ha hN₀ k
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
    rw [hk]; exact (etaH_ibp_iterated ha hN k).symm

/-- Mellin integral representation of `etaH s a` on `0 < s.re` for `a > 0`. -/
theorem etaH_eq_gamma_inv_integral {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    etaH s a =
      (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * etaHKernel a t := by
  simpa [iteratedDeriv_zero] using etaH_eq_iteratedDeriv_integral ha (N := 0) (by simpa using hs)

/-- For every `a > 0`, `s ↦ etaH s a` is entire (complex differentiable on all of `ℂ`). -/
theorem differentiable_etaH {a : ℝ} (ha : 0 < a) : Differentiable ℂ (fun s ↦ etaH s a) := by
  intro s₀
  obtain ⟨N, hN⟩ := exists_nat_gt (-s₀.re)
  have hs₀N : 0 < (s₀ + (N : ℂ)).re := by simp; linarith
  have hU_open : IsOpen {s : ℂ | 0 < (s + (N : ℂ)).re} := isOpen_lt continuous_const
    (Complex.continuous_re.comp (continuous_id.add continuous_const))
  let g := iteratedDeriv N (fun u : ℝ ↦ etaHKernelC a (u : ℂ))
  have hev : (fun s : ℂ ↦ (-1 : ℂ) ^ N * (Complex.Gamma (s + (N : ℂ)))⁻¹ *
      ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) * g t) =ᶠ[𝓝 s₀]
      fun s : ℂ ↦ etaH s a := by
    filter_upwards [hU_open.mem_nhds hs₀N] with s hs
    rw [etaH_eq_iteratedDeriv_integral ha hs]
    congr 1
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [iteratedDeriv_etaHKernel_eq ha N ht]
  have hGamma : DifferentiableAt ℂ (fun s : ℂ ↦ (Complex.Gamma (s + (N : ℂ)))⁻¹) s₀ := by
    simpa [Function.comp_def] using
      (differentiableAt_inv_gamma_of_re_pos hs₀N).comp s₀ (differentiableAt_id.add_const (N : ℂ))
  have hint : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s + (N : ℂ) - 1) * g t) s₀ := by
    have hbase := differentiableAt_mellin_of_log_exp_bound ha
      (K₁ := (N.factorial : ℝ) * 2 ^ N * Real.exp (a / 2) * a⁻¹) (K₂ := 0) (by positivity) le_rfl
      ((contDiff_etaHKernelC_ofReal ha).continuous_iteratedDeriv N (by simp)).continuousOn
      (fun t _ ↦ by simpa using norm_iteratedDeriv_etaHKernelC_ofReal_le ha N t) hs₀N
    simpa [Function.comp_def, add_sub_assoc] using
      hbase.comp s₀ (differentiableAt_id.add_const (N : ℂ))
  exact ((hGamma.const_mul ((-1 : ℂ) ^ N)).mul hint).congr_of_eventuallyEq hev.symm

/-- For every `a > 0`, `s ↦ etaH s a` is complex analytic on all of `ℂ`. -/
theorem analyticOnNhd_etaH {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (fun s ↦ etaH s a) Set.univ :=
  (differentiable_etaH ha).differentiableOn.analyticOnNhd isOpen_univ

private lemma summable_genHarmonic_add_div_rpow {a σ : ℝ} (ha : 0 < a) (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (a⁻¹ + Harmonic.genHarmonic n 1) / ((n : ℝ) + a) ^ σ) := by
  let δ : ℝ := min (1 / 2 : ℝ) ((σ - 1) / 2)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδσ : δ ≤ (σ - 1) / 2 := min_le_right _ _
  have hsum_rpow : ∀ r : ℝ, 1 < r → Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + a) ^ r) := fun r hr ↦ by
    refine (summable_nat_add_iff 1).mp (((Real.summable_one_div_nat_rpow.mpr hr).comp_injective
      (add_left_injective 1)).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_)
    exact one_div_le_one_div_of_le (by positivity)
      (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) (by linarith))
  refine (((hsum_rpow σ hσ).mul_left a⁻¹).add
    ((hsum_rpow (σ - δ) (by linarith)).mul_left δ⁻¹)).of_nonneg_of_le (fun n ↦ div_nonneg
      (add_nonneg (inv_nonneg.mpr ha.le) (Harmonic.genHarmonic_nonneg n 1)) (by positivity))
    fun n ↦ ?_
  have hna : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hgh : Harmonic.genHarmonic n 1 ≤ (n : ℝ) ^ δ / δ := by
    calc Harmonic.genHarmonic n 1
        ≤ Harmonic.genHarmonic n (1 - δ) := Harmonic.genHarmonic_anti_right n (by linarith)
      _ ≤ (n : ℝ) ^ (1 - (1 - δ)) / (1 - (1 - δ)) :=
          Harmonic.genHarmonic_le_rpow_div_one_sub n (by linarith) (by linarith)
      _ = (n : ℝ) ^ δ / δ := by ring_nf
  have hrpow : (n : ℝ) ^ δ ≤ ((n : ℝ) + a) ^ δ :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by linarith) hδ0.le
  have hdiv2 : Harmonic.genHarmonic n 1 / ((n : ℝ) + a) ^ σ ≤
      δ⁻¹ * (1 / ((n : ℝ) + a) ^ (σ - δ)) := by
    calc Harmonic.genHarmonic n 1 / ((n : ℝ) + a) ^ σ
        ≤ ((n : ℝ) ^ δ / δ) / ((n : ℝ) + a) ^ σ := div_le_div_of_nonneg_right hgh (by positivity)
      _ ≤ (((n : ℝ) + a) ^ δ / δ) / ((n : ℝ) + a) ^ σ :=
          div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hrpow hδ0.le) (by positivity)
      _ = δ⁻¹ * (1 / ((n : ℝ) + a) ^ (σ - δ)) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, one_mul, mul_assoc,
            eq_mul_inv_iff_mul_eq₀ (by positivity)]
          calc ((n : ℝ) + a) ^ δ * (δ⁻¹ * (((n : ℝ) + a) ^ σ)⁻¹) * ((n : ℝ) + a) ^ (σ - δ)
              = δ⁻¹ * ((((n : ℝ) + a) ^ δ * ((n : ℝ) + a) ^ (σ - δ)) *
                  (((n : ℝ) + a) ^ σ)⁻¹) := by ring
            _ = δ⁻¹ := by
                rw [← Real.rpow_add hna, show δ + (σ - δ) = σ by ring,
                  mul_inv_cancel₀ (by positivity), mul_one]
  rw [add_div, show a⁻¹ / ((n : ℝ) + a) ^ σ = a⁻¹ * (1 / ((n : ℝ) + a) ^ σ) by ring]
  exact add_le_add_right hdiv2 _

private lemma hasSum_gamma_inv_mul_integral_tsum {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re)
    {c : ℕ → ℂ} {g : ℝ → ℂ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ a⁻¹ + Harmonic.genHarmonic n 1)
    (hsum_g : ∀ t : ℝ, 0 < t →
      g t = ∑' n : ℕ, c n * Complex.exp (-((n : ℂ) + (a : ℂ)) * (t : ℂ))) :
    HasSum (fun n : ℕ ↦ c n / ((n : ℂ) + (a : ℂ)) ^ s)
      ((Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t) := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  let F : ℕ → ℝ → ℂ := fun n t ↦
    (t : ℂ) ^ (s - 1) * (c n * Complex.exp (-((n : ℂ) + (a : ℂ)) * (t : ℂ)))
  have hF_norm : ∀ (n : ℕ) {t : ℝ}, 0 < t →
      ‖F n t‖ = ‖c n‖ * (t ^ (s.re - 1) * Real.exp (-(((n : ℝ) + a) * t))) := fun n {t} ht ↦ by
    have hre : (-((n : ℂ) + (a : ℂ)) * (t : ℂ)).re = -(((n : ℝ) + a) * t) := by
      simp [Complex.mul_re]; ring
    dsimp only [F]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp,
      Complex.sub_re, Complex.one_re, hre]; ring
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioi (0 : ℝ))) := fun n ↦ by
    have hna : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
    refine ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hs0 hna).const_mul ‖c n‖).mono'
      (ContinuousOn.aestronglyMeasurable (fun t ht ↦
        ((Complex.continuousAt_ofReal_cpow_const t (s - 1) (.inr (ne_of_gt ht))).mul
          (by fun_prop)).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hF_norm n ht).le
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) := by
    have hEq : (fun n : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖) =
        fun n : ℕ ↦ Real.Gamma s.re * (‖c n‖ / ((n : ℝ) + a) ^ s.re) := funext fun n ↦ by
      have hna : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖F n t‖ =
          ∫ t in Set.Ioi (0 : ℝ),
            ‖c n‖ * (t ^ (s.re - 1) * Real.exp (-(((n : ℝ) + a) * t))) :=
        MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ hF_norm n ht
      rw [hcongr, MeasureTheory.integral_const_mul,
        Real.integral_rpow_mul_exp_neg_mul_Ioi (a := s.re) (r := (n : ℝ) + a) hs0 hna,
        Real.div_rpow zero_le_one hna.le, Real.one_rpow]; ring
    rw [hEq]
    refine ((summable_genHarmonic_add_div_rpow ha hs).mul_left (Real.Gamma s.re)).of_nonneg_of_le
      (fun n ↦ mul_nonneg (Real.Gamma_nonneg_of_nonneg hs0.le) (by positivity)) fun n ↦
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hc n) (by positivity))
        (Real.Gamma_nonneg_of_nonneg hs0.le)
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_norm_sum
  have hint_congr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * g t =
      ∫ t in Set.Ioi (0 : ℝ), ∑' n : ℕ, F n t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [hsum_g t ht, tsum_mul_left]
  rw [hint_congr, ← htsum_int]
  have hterm : ∀ n : ℕ,
      (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F n t = c n / ((n : ℂ) + (a : ℂ)) ^ s :=
    fun n ↦ by
    have hna : 0 < (n : ℝ) + a := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), F n t =
        c n * ∫ t in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ (s - 1) * Complex.exp (-((((n : ℝ) + a : ℝ) : ℂ) * (t : ℂ))) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]; push_cast; ring_nf
    rw [hcongr, Complex.integral_cpow_mul_exp_neg_mul_Ioi hs0 hna]
    have hr_ne : (((n : ℝ) + a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hna.ne'
    have hpow_ne : (((n : ℝ) + a : ℝ) : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hr_ne)
    have h1_div : (1 / (((n : ℝ) + a : ℝ) : ℂ)) ^ s = ((((n : ℝ) + a : ℝ) : ℂ) ^ s)⁻¹ := by
      have hmul : (1 / (((n : ℝ) + a : ℝ) : ℂ)) ^ s * (((n : ℝ) + a : ℝ) : ℂ) ^ s = 1 := by
        rw [one_div, ← Complex.ofReal_inv,
          ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hna.le) hna.le s,
          ← Complex.ofReal_mul, inv_mul_cancel₀ hna.ne', Complex.ofReal_one, Complex.one_cpow]
      exact mul_right_cancel₀ hpow_ne (hmul.trans (inv_mul_cancel₀ hpow_ne).symm)
    rw [h1_div]; push_cast; field_simp [Complex.Gamma_ne_zero_of_re_pos hs0]
  have hsum_int : Summable (fun n : ℕ ↦ (Complex.Gamma s)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), F n t) :=
    (Summable.of_norm (hF_norm_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      fun n ↦ by simpa using norm_integral_le_integral_norm (F n))).mul_left (Complex.Gamma s)⁻¹
  simpa only [← hterm, ← tsum_mul_left] using hsum_int.hasSum

private lemma norm_signed_sum_add_inv_le {a : ℝ} (ha : 0 < a) (n : ℕ) {ε : ℂ} (hε : ‖ε‖ = 1) :
    ‖∑ k ∈ Finset.range (n + 1), ε ^ k / ((k : ℂ) + (a : ℂ))‖ ≤
      a⁻¹ + Harmonic.genHarmonic n 1 := by
  rw [Finset.sum_range_succ', add_comm _ (ε ^ 0 / (((0 : ℕ) : ℂ) + (a : ℂ)))]
  simp only [Nat.cast_zero, zero_add, pow_zero, one_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  · refine (norm_sum_le _ _).trans ?_
    rw [Harmonic.genHarmonic_eq_sum_range]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_eq : (((k + 1 : ℕ) : ℂ) + (a : ℂ)) = (((k : ℝ) + 1 + a : ℝ) : ℂ) := by
      push_cast; ring
    rw [norm_div, norm_pow, hε, one_pow, hk_eq, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by positivity) (by linarith)

private lemma cauchy_prod_one_add_exp_mul_hurwitz {a t : ℝ} (ha : 0 < a) (ht : 0 < t) (ε : ℂ)
    (hε : ε = 1 ∨ ε = -1) :
    Complex.exp (-(a : ℂ) * (t : ℂ)) / (1 + Complex.exp (-(t : ℂ))) *
        Complex.hurwitzLerchPhi (ε * Complex.exp (-(t : ℂ))) 1 (a : ℂ) =
      ∑' n : ℕ,
        (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (ε ^ (n - k) / (((n - k : ℕ) : ℂ) + a))) *
          Complex.exp (-((n : ℂ) + (a : ℂ)) * (t : ℂ)) := by
  have he_norm : ‖Complex.exp (-(t : ℂ))‖ < 1 := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  have hε_norm : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hζ_norm : ‖ε * Complex.exp (-(t : ℂ))‖ < 1 := by
    rw [norm_mul, hε_norm, one_mul]; exact he_norm
  have hne : ∀ j : ℕ, (j : ℂ) + (a : ℂ) ≠ 0 := fun j h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one hζ_norm 1 hne,
    hurwitzLerchZeta_of_forall_add_ne_zero _ _ hne]
  let f : ℕ → ℂ := fun k ↦ (-1 : ℂ) ^ k * Complex.exp (-(k : ℂ) * (t : ℂ))
  let g : ℕ → ℂ := fun j ↦ (ε ^ j / ((j : ℂ) + a)) * Complex.exp (-(j : ℂ) * (t : ℂ))
  have hf_sum : (1 + Complex.exp (-(t : ℂ)))⁻¹ = ∑' k : ℕ, f k := by
    have hgeom := (hasSum_geometric_of_norm_lt_one (ξ := -Complex.exp (-(t : ℂ)))
      (by simpa using he_norm)).tsum_eq.symm
    rw [show 1 + Complex.exp (-(t : ℂ)) = 1 - (-Complex.exp (-(t : ℂ))) by ring, hgeom]
    refine tsum_congr fun k ↦ ?_; dsimp only [f]
    rw [show -Complex.exp (-(t : ℂ)) = (-1 : ℂ) * Complex.exp (-(t : ℂ)) by ring, mul_pow,
      ← Complex.exp_nat_mul]
    congr 2; ring
  have hf_norm : Summable (fun k : ℕ ↦ ‖f k‖) := by
    refine (summable_geometric_of_lt_one (norm_nonneg _) he_norm).congr fun k ↦ ?_
    have hexp : Complex.exp (-(k : ℂ) * (t : ℂ)) = Complex.exp (-(t : ℂ)) ^ k := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    dsimp only [f]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hexp, norm_pow]
  have hg_sum : (∑' j : ℕ, (ε * Complex.exp (-(t : ℂ))) ^ j / ((j : ℂ) + a) ^ (1 : ℂ)) =
      ∑' j : ℕ, g j :=
    tsum_congr fun j ↦ by simp only [g, Complex.cpow_one, mul_pow, ← Complex.exp_nat_mul]; ring_nf
  have hg_norm : Summable (fun j : ℕ ↦ ‖g j‖) := by
    refine ((summable_geometric_of_lt_one (norm_nonneg _) he_norm).mul_left a⁻¹).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    have hja : a ≤ ‖(j : ℂ) + (a : ℂ)‖ := by
      have heq : (j : ℂ) + (a : ℂ) = (((j : ℝ) + a : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hexp : Complex.exp (-(j : ℂ) * (t : ℂ)) = Complex.exp (-(t : ℂ)) ^ j := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [norm_mul, norm_div, norm_pow, hε_norm, one_pow, hexp, norm_pow, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ ha hja) (pow_nonneg (norm_nonneg _) _)
  rw [div_eq_mul_inv, mul_assoc, hf_sum, hg_sum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f i * g j) n]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      f k * g (n - k) = ((-1 : ℂ) ^ k * (ε ^ (n - k) / (((n - k : ℕ) : ℂ) + a))) *
        Complex.exp (-(n : ℂ) * (t : ℂ)) := fun k hk ↦ by
    have hkn : (k : ℂ) + ((n - k : ℕ) : ℂ) = (n : ℂ) := by
      exact_mod_cast Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    dsimp only [f, g]
    rw [mul_mul_mul_comm, ← Complex.exp_add]
    congr 2; linear_combination -hkn * (t : ℂ)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← mul_assoc, mul_comm (Complex.exp _),
    mul_assoc]
  congr 1; rw [← Complex.exp_add]; congr 1; ring

/-- Dirichlet series representation of `etaH s a` for `a > 0` and `1 < s.re`:
$$\eta_H(s, a) = \sum_{n=0}^\infty \frac{(-1)^n H_n(a)}{(n + a)^s}.$$ -/
theorem hasSum_etaH {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * shiftedHarmonic n (a : ℂ) / ((n : ℂ) + (a : ℂ)) ^ s)
      (etaH s a) := by
  rw [etaH_eq_gamma_inv_integral ha (zero_lt_one.trans hs)]
  refine hasSum_gamma_inv_mul_integral_tsum ha hs
    (fun n ↦ by
      simpa [norm_mul, norm_pow, shiftedHarmonic_def] using
        norm_signed_sum_add_inv_le ha n (ε := 1) norm_one)
    fun t ht ↦ ?_
  rw [etaHKernel_def, show (-Complex.exp (-(t : ℂ))) = (-1 : ℂ) * Complex.exp (-(t : ℂ)) by ring,
    cauchy_prod_one_add_exp_mul_hurwitz ha ht (-1) (.inr rfl)]
  refine tsum_congr fun n ↦ ?_
  congr 1
  have hterm : ∑ k ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (n - k) / (((n - k : ℕ) : ℂ) + (a : ℂ))) =
      (-1 : ℂ) ^ n * ∑ k ∈ Finset.range (n + 1), (((n - k : ℕ) : ℂ) + (a : ℂ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + (n - k) = n :=
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [mul_div_assoc', ← pow_add, hkn, div_eq_mul_inv]
  have hrefl := Finset.sum_range_reflect (fun k ↦ ((k : ℂ) + (a : ℂ))⁻¹) (n + 1)
  simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at hrefl
  rw [hterm, hrefl, shiftedHarmonic_def]

/-- Parameter-shift identity $\eta_H(s, 2) = \eta(s) - \eta_H(s, 1)$ for all
$s \in \mathbb{C}$. -/
theorem etaH_two_eq (s : ℂ) : etaH s 2 = dirichletEta s - etaH s 1 := by
  have h_lhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ etaH w 2) Set.univ := analyticOnNhd_etaH (by norm_num)
  have h_rhs : AnalyticOnNhd ℂ (fun w : ℂ ↦ dirichletEta w - etaH w 1) Set.univ :=
    analyticOnNhd_dirichletEta.sub (analyticOnNhd_etaH zero_lt_one)
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), etaH w 2 = dirichletEta w - etaH w 1 := by
    have hmem : {w : ℂ | 1 < w.re} ∈ 𝓝[≠] (2 : ℂ) :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
    refine Filter.Eventually.frequently ?_
    filter_upwards [hmem] with w hw
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    have heta_phi := hasSum_dirichletEtaTerm_hurwitzLerchZeta hw
    rw [hurwitzLerchZeta_neg_one_one_eq_riemannZeta hw,
      ← dirichletEta_eq_of_ne_one hw1] at heta_phi
    have hadd := (hasSum_etaH (by norm_num : (0 : ℝ) < 2) hw).add
      ((hasSum_nat_add_iff' 1).mpr (hasSum_etaH zero_lt_one hw))
    have heta_shift := (hasSum_nat_add_iff' 1).mpr heta_phi
    have heq_fun : (fun n : ℕ ↦
        (-1 : ℂ) ^ n * shiftedHarmonic n ((2 : ℝ) : ℂ) / ((n : ℂ) + ((2 : ℝ) : ℂ)) ^ w +
          (-1 : ℂ) ^ (n + 1) * shiftedHarmonic (n + 1) ((1 : ℝ) : ℂ) /
            (((n + 1 : ℕ) : ℂ) + ((1 : ℝ) : ℂ)) ^ w) =
        fun n : ℕ ↦ dirichletEtaTerm w (n + 1) := by
      ext n
      have hsh : shiftedHarmonic (n + 1) 1 = 1 + shiftedHarmonic n 2 := by
        rw [shiftedHarmonic_def, Finset.sum_range_succ', shiftedHarmonic_def]
        simp only [Nat.cast_zero, zero_add, inv_one, add_comm (1 : ℂ)]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; ring
      simp only [Complex.ofReal_one, Complex.ofReal_ofNat] at hsh ⊢
      rw [hsh, dirichletEtaTerm_def, pow_succ (-1 : ℂ) n]; push_cast; ring_nf
    rw [heq_fun] at hadd
    have hu := hadd.unique heta_shift
    simp only [Finset.sum_range_one, pow_zero, one_mul, shiftedHarmonic_zero,
      Complex.ofReal_one, inv_one, Nat.cast_zero, zero_add, Complex.one_cpow, div_one,
      dirichletEtaTerm_zero] at hu
    linear_combination hu
  exact h_lhs.eqOn_of_preconnected_of_frequently_eq h_rhs isPreconnected_univ
    (Set.mem_univ 2) hfreq (Set.mem_univ s)

/-! ### Special Values and Taylor Expansion of `etaH · 1` -/

/-- Closed form `etaHKernel 1 t = log (1 + e^{-t}) / (1 + e^{-t})` for `0 < t`. -/
theorem etaHKernel_one_eq_log_div {t : ℝ} (ht : 0 < t) :
    etaHKernel 1 t = Complex.log (1 + Complex.exp (-(t : ℂ))) / (1 + Complex.exp (-(t : ℂ))) := by
  rw [etaHKernel_def, Complex.ofReal_one]
  have ⟨hnorm, hne1⟩ := neg_exp_ofReal_props ht.le
  rw [Complex.hurwitzLerchPhi_one_eq_log hnorm (neg_ne_zero.mpr (Complex.exp_ne_zero _)) hne1,
    neg_one_mul, sub_neg_eq_add]
  field_simp [Complex.exp_ne_zero _]

/-- Complex closed form `etaHKernelC 1 w = log (1 + e^{-w}) / (1 + e^{-w})` on the open strip
`{w : ℂ | |w.im| < π / 2}`. -/
theorem etaHKernelC_one_eq_log_div {w : ℂ} (hw : |w.im| < Real.pi / 2) :
    etaHKernelC 1 w = Complex.log (1 + Complex.exp (-w)) / (1 + Complex.exp (-w)) := by
  have h1 : Differentiable ℂ (fun ζ : ℂ ↦ 1 + Complex.exp (-ζ)) := fun _ ↦ by fun_prop
  have h_rhs : AnalyticOnNhd ℂ
      (fun z : ℂ ↦ Complex.log (1 + Complex.exp (-z)) / (1 + Complex.exp (-z)))
      {z : ℂ | |z.im| < Real.pi / 2} :=
    (differentiableOn_log_one_add_exp_neg.div h1.differentiableOn
      fun z hz ↦ (one_add_exp_neg_strip_props hz).1).analyticOnNhd isOpen_strip
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ),
      etaHKernelC 1 z = Complex.log (1 + Complex.exp (-z)) / (1 + Complex.exp (-z)) := by
    have htend : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact_mod_cast (ne_of_gt ht)
    refine htend.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [← etaHKernel_eq_etaHKernelC zero_lt_one ht0.le, etaHKernel_one_eq_log_div ht0]
  exact (analyticOnNhd_etaHKernelC zero_lt_one).eqOn_of_preconnected_of_frequently_eq h_rhs
    isPreconnected_strip (by simp [Real.pi_pos]) hfreq hw

private lemma etaHKernelC_one_ofReal (t : ℝ) :
    etaHKernelC 1 (t : ℂ) =
      (Real.log (1 + Real.exp (-t)) : ℂ) / (1 + (Real.exp (-t) : ℂ)) := by
  rw [etaHKernelC_one_eq_log_div (by simp [Real.pi_pos]), ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
    ← Complex.ofReal_log (by positivity)]

/-- At $s = -k$ ($k \in \mathbb{N}$),
$$\eta_H(-k, 1) = (-1)^k \left.\frac{d^k}{dt^k}\left(\frac{\log(1 + e^{-t})}{1 + e^{-t}}\right)
\right|_{t=0}.$$ -/
theorem etaH_neg_nat_one (k : ℕ) :
    etaH (-(k : ℂ)) 1 =
      (-1 : ℂ) ^ k *
        iteratedDeriv k (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t)) : ℝ → ℂ)
          0 := by
  have hN : 0 < (-(k : ℂ) + ((k + 1 : ℕ) : ℂ)).re := by simp
  rw [etaH_eq_iteratedDeriv_integral zero_lt_one (N := k + 1) hN]
  have hk_eq : (-(k : ℂ) + ((k + 1 : ℕ) : ℂ)) = 1 := by push_cast; ring
  rw [hk_eq, Complex.Gamma_one, inv_one, mul_one]
  let g : ℝ → ℂ := fun t ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t))
  have hg_eq : g = fun t : ℝ ↦ etaHKernelC 1 (t : ℂ) := by
    ext t; exact (etaHKernelC_one_ofReal t).symm
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((1 : ℂ) - 1) *
      iteratedDeriv (k + 1) (etaHKernel 1) t =
      ∫ t in Set.Ioi (0 : ℝ), deriv (iteratedDeriv k g) t :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [sub_self, Complex.cpow_zero, one_mul,
        iteratedDeriv_etaHKernel_eq zero_lt_one (k + 1) ht, hg_eq, iteratedDeriv_succ]
  have hg_cont : ContinuousWithinAt (iteratedDeriv k g) (Set.Ici 0) 0 := by
    rw [hg_eq]
    exact ((contDiff_etaHKernelC_ofReal zero_lt_one).continuous_iteratedDeriv k
      (by simp)).continuousAt.continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt (iteratedDeriv k g)
      (deriv (iteratedDeriv k g) t) t := fun t _ ↦ by
    rw [hg_eq]
    exact (((contDiff_etaHKernelC_ofReal zero_lt_one).differentiable_iteratedDeriv k
      (by simp)) t).hasDerivAt
  have hg'_int : IntegrableOn (deriv (iteratedDeriv k g)) (Set.Ioi 0) := by
    have h1 := integrableOn_cpow_mul_iteratedDeriv_etaHKernelR zero_lt_one
      (by norm_num : (0 : ℝ) < (1 : ℂ).re) (k + 1)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [hg_eq, iteratedDeriv_succ]
  have hg_top : Tendsto (iteratedDeriv k g) atTop (𝓝 0) := by
    let C : ℝ := (k.factorial : ℝ) * 2 ^ k * Real.exp (1 / 2) * (1 : ℝ)⁻¹
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero_norm' ?_ (by
      simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop zero_lt_one)).const_mul C))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t _
    simpa [norm_norm, hg_eq, C] using norm_iteratedDeriv_etaHKernelC_ofReal_le zero_lt_one k t
  rw [hcongr, MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv hg'_int hg_top,
    zero_sub, pow_succ]
  ring

/-- Special value $\eta_H(0, 1) = \frac{\log 2}{2}$. -/
theorem etaH_zero_one : etaH 0 1 = (Real.log 2 : ℂ) / 2 := by
  have h := etaH_neg_nat_one 0
  rw [Nat.cast_zero, neg_zero, pow_zero, one_mul, iteratedDeriv_zero] at h
  rw [h]; norm_num

private lemma exp_neg_div_one_add_exp_neg {w : ℂ} (h1 : 1 + Complex.exp w ≠ 0)
    (h2 : 1 + Complex.exp (-w) ≠ 0) :
    Complex.exp (-w) / (1 + Complex.exp (-w)) = (1 + Complex.exp w)⁻¹ := by
  have h1w : 1 + (Complex.exp w)⁻¹ ≠ 0 := by rw [← Complex.exp_neg]; exact h2
  rw [div_eq_iff h2, eq_comm, inv_mul_eq_div, div_eq_iff h1, Complex.exp_neg]
  calc 1 + (Complex.exp w)⁻¹ = (Complex.exp w)⁻¹ * Complex.exp w + (Complex.exp w)⁻¹ := by
        rw [inv_mul_cancel₀ (Complex.exp_ne_zero w)]
    _ = (Complex.exp w)⁻¹ * (1 + Complex.exp w) := by ring

private lemma log_one_add_exp_symm {z : ℂ} (hz : |z.im| < Real.pi / 2) :
    Complex.log (1 + Complex.exp z) = z + Complex.log (1 + Complex.exp (-z)) := by
  let F : ℂ → ℂ := fun w ↦
    Complex.log (1 + Complex.exp w) - w - Complex.log (1 + Complex.exp (-w))
  have hF_deriv : ∀ w ∈ {w : ℂ | |w.im| < Real.pi / 2}, HasDerivAt F 0 w := fun w hw ↦ by
    have hp := one_add_exp_neg_strip_props (neg_mem_strip hw)
    simp only [neg_neg] at hp
    have hn := one_add_exp_neg_strip_props hw
    have d1 : HasDerivAt (fun ζ : ℂ ↦ Complex.log (1 + Complex.exp ζ))
        (Complex.exp w / (1 + Complex.exp w)) w :=
      ((Complex.hasDerivAt_exp w).const_add (1 : ℂ)).clog hp.2.2
    have d2 : HasDerivAt (fun ζ : ℂ ↦ Complex.log (1 + Complex.exp (-ζ)))
        (-Complex.exp (-w) / (1 + Complex.exp (-w))) w :=
      (((hasDerivAt_neg w).cexp.const_add (1 : ℂ)).congr_deriv (by ring)).clog hn.2.2
    refine ((d1.sub (hasDerivAt_id w)).sub d2).congr_deriv ?_
    rw [neg_div, exp_neg_div_one_add_exp_neg hp.1 hn.1, div_eq_mul_inv, sub_neg_eq_add]
    calc Complex.exp w * (1 + Complex.exp w)⁻¹ - 1 + (1 + Complex.exp w)⁻¹
        = (1 + Complex.exp w) * (1 + Complex.exp w)⁻¹ - 1 := by ring
      _ = 0 := by rw [mul_inv_cancel₀ hp.1, sub_self]
  have h0 : (0 : ℂ) ∈ {w : ℂ | |w.im| < Real.pi / 2} := by simp [Real.pi_pos]
  have hconst := isOpen_strip.is_const_of_deriv_eq_zero isPreconnected_strip
    (fun w hw ↦ (hF_deriv w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hF_deriv w hw).deriv) hz h0
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hconst
  dsimp only [F] at hconst
  linear_combination hconst

private lemma deriv_log_one_add_exp_neg_eq {z : ℂ} (hz : |z.im| < Real.pi / 2) :
    deriv (fun w : ℂ ↦ Complex.log (1 + Complex.exp (-w))) z = -(1 + Complex.exp z)⁻¹ := by
  have hn := one_add_exp_neg_strip_props hz
  have hp := one_add_exp_neg_strip_props (neg_mem_strip hz)
  simp only [neg_neg] at hp
  have ha : HasDerivAt (fun w : ℂ ↦ 1 + Complex.exp (-w)) (-Complex.exp (-z)) z :=
    ((hasDerivAt_neg z).cexp.const_add (1 : ℂ)).congr_deriv (by ring)
  rw [(ha.clog hn.2.2).deriv, neg_div, exp_neg_div_one_add_exp_neg hp.1 hn.1]

private lemma iteratedDeriv_one_add_exp_inv_even_sub_one {m : ℕ} (hm : 1 ≤ m) :
    iteratedDeriv (2 * m - 1) (fun z : ℂ ↦ (1 + Complex.exp z)⁻¹) 0 =
      (1 - (2 : ℂ) ^ (2 * m)) * ((bernoulli (2 * m) : ℚ) : ℂ) / (2 * (m : ℂ)) := by
  let q : ℂ → ℂ := fun z ↦ (1 + Complex.exp z)⁻¹
  let P : PowerSeries ℂ := TauCeti.taylorSeries q 0
  have hq_an : AnalyticAt ℂ q 0 :=
    differentiableOn_one_add_exp_inv.analyticAt (isOpen_strip.mem_nhds (by simp [Real.pi_pos]))
  have hexp_an : AnalyticAt ℂ ((fun _ : ℂ ↦ (1 : ℂ)) + Complex.exp) 0 :=
    analyticAt_const.add (Complex.differentiable_exp.analyticAt 0)
  have hexp_ts : TauCeti.taylorSeries Complex.exp 0 = PowerSeries.exp ℂ := by
    refine PowerSeries.exp_unique_of_derivative_eq_self ?_ ?_
    · obtain ⟨p, r, hp⟩ := Complex.differentiable_exp.analyticAt 0
      have hderiv : HasFPowerSeriesOnBall Complex.exp
          ((ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).compFormalMultilinearSeries p.derivSeries) 0
          r := by
        simpa [Function.comp_def, Complex.deriv_exp] using
          (ContinuousLinearMap.apply ℂ ℂ (1 : ℂ)).comp_hasFPowerSeriesOnBall hp.fderiv
      ext n
      rw [PowerSeries.coeff_derivative, hp.hasFPowerSeriesAt.coeff_taylorSeries,
        hderiv.hasFPowerSeriesAt.coeff_taylorSeries]
      change p.coeff (n + 1) * ((n : ℂ) + 1) = (p.derivSeries.coeff n) 1
      rw [p.derivSeries_coeff_one, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
    · simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hmul_nhds : (q * ((fun _ : ℂ ↦ (1 : ℂ)) + Complex.exp)) =ᶠ[𝓝 0] fun _ ↦ (1 : ℂ) := by
    filter_upwards [isOpen_strip.mem_nhds (by simp [Real.pi_pos])] with z hz
    have hp := one_add_exp_neg_strip_props (neg_mem_strip hz)
    simp only [neg_neg] at hp
    simp [q, inv_mul_cancel₀ hp.1]
  have hP_eq : P * (1 + PowerSeries.exp ℂ) = 1 := by
    have hts1 := TauCeti.taylorSeries_congr hmul_nhds
    rw [TauCeti.taylorSeries_mul hq_an hexp_an,
      TauCeti.taylorSeries_add analyticAt_const (Complex.differentiable_exp.analyticAt 0),
      TauCeti.taylorSeries_const, hexp_ts] at hts1
    simpa only [map_one] using hts1
  let B : PowerSeries ℂ := bernoulliPowerSeries ℂ
  have hB1 : B * (PowerSeries.exp ℂ - 1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℂ
  have hB2 : PowerSeries.rescale (2 : ℂ) B * (PowerSeries.exp ℂ ^ 2 - 1) =
      PowerSeries.C (2 : ℂ) * PowerSeries.X := by
    have hr := congrArg (PowerSeries.rescale (2 : ℂ)) hB1
    rwa [map_mul, map_sub, map_one, PowerSeries.rescale_X,
      show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, ← PowerSeries.exp_pow_eq_rescale_exp] at hr
  have hB_diff : (B - PowerSeries.rescale (2 : ℂ) B) * (PowerSeries.exp ℂ + 1) *
      (PowerSeries.exp ℂ - 1) = PowerSeries.X * (PowerSeries.exp ℂ - 1) := by
    calc (B - PowerSeries.rescale (2 : ℂ) B) * (PowerSeries.exp ℂ + 1) * (PowerSeries.exp ℂ - 1)
        = B * (PowerSeries.exp ℂ - 1) * (PowerSeries.exp ℂ + 1) -
            PowerSeries.rescale (2 : ℂ) B * (PowerSeries.exp ℂ ^ 2 - 1) := by ring
      _ = PowerSeries.X * (PowerSeries.exp ℂ + 1) - PowerSeries.C (2 : ℂ) * PowerSeries.X := by
          rw [hB1, hB2]
      _ = PowerSeries.X * (PowerSeries.exp ℂ - 1) := by
          rw [show PowerSeries.C (2 : ℂ) = (2 : PowerSeries ℂ) by rfl]; ring
  have hexp_ne : PowerSeries.exp ℂ - 1 ≠ 0 := fun h ↦ by
    have h1 := congrArg (PowerSeries.coeff 1) h; simp [PowerSeries.coeff_exp] at h1
  have hXP : B - PowerSeries.rescale (2 : ℂ) B = PowerSeries.X * P := by
    calc B - PowerSeries.rescale (2 : ℂ) B
        = ((B - PowerSeries.rescale (2 : ℂ) B) * (PowerSeries.exp ℂ + 1)) * P := by
          rw [mul_assoc, add_comm (PowerSeries.exp ℂ) 1, mul_comm (1 + PowerSeries.exp ℂ) P,
            hP_eq, mul_one]
      _ = PowerSeries.X * P := by rw [mul_right_cancel₀ hexp_ne hB_diff]
  have hcoeff := congrArg (PowerSeries.coeff (2 * m)) hXP
  rw [show 2 * m = (2 * m - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    hq_an.hasFPowerSeriesAt.coeff_taylorSeries, FormalMultilinearSeries.coeff_ofScalars,
    map_sub, PowerSeries.coeff_rescale, show (2 * m - 1) + 1 = 2 * m by omega,
    show PowerSeries.coeff (2 * m) B = ((bernoulli (2 * m) : ℚ) : ℂ) / ((2 * m).factorial : ℂ)
      by simp [B, bernoulliPowerSeries]] at hcoeff
  have hfact_eq : ((2 * m).factorial : ℂ) = (2 * (m : ℂ)) * ((2 * m - 1).factorial : ℂ) := by
    have h1 : 2 * m = (2 * m - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    push_cast; rw [show ((2 * m - 1 : ℕ) : ℂ) + 1 = 2 * (m : ℂ) by exact_mod_cast h1.symm]
  have hfact_ne1 : ((2 * m - 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfact_eq] at hcoeff
  rw [eq_div_iff (mul_ne_zero two_ne_zero hm0)]
  have hmul := congrArg (· * (2 * (m : ℂ) * ((2 * m - 1).factorial : ℂ))) hcoeff
  field_simp [hfact_ne1, hm0] at hmul
  linear_combination -hmul

/-- Evaluation at negative even integers $-2m$ ($m \ge 1$):
$$\eta_H(-2m, 1) = \frac{1}{2}(2^{2m} - 1) B_{2m} \left(\frac{1}{2m} - 1\right).$$ -/
theorem etaH_neg_two_mul_one {m : ℕ} (hm : 1 ≤ m) :
    etaH (-(2 * (m : ℂ))) 1 =
      (1 / 2 : ℂ) * ((2 : ℂ) ^ (2 * m) - 1) * ((bernoulli (2 * m) : ℚ) : ℂ) *
        (1 / (2 * (m : ℂ)) - 1) := by
  have heta := etaH_neg_nat_one (2 * m)
  rw [show -((2 * m : ℕ) : ℂ) = -(2 * (m : ℂ)) by push_cast; ring,
    show (-1 : ℂ) ^ (2 * m) = 1 by rw [pow_mul, neg_one_sq, one_pow], one_mul] at heta
  rw [heta]
  let f : ℂ → ℂ := fun z ↦ Complex.log (1 + Complex.exp (-z)) / (1 + Complex.exp (-z))
  let q : ℂ → ℂ := fun z ↦ (1 + Complex.exp z)⁻¹
  let L : ℂ → ℂ := fun z ↦ Complex.log (1 + Complex.exp (-z))
  let S : Set ℂ := {w : ℂ | |w.im| < Real.pi / 2}
  have hS_nhds : S ∈ 𝓝 (0 : ℂ) := isOpen_strip.mem_nhds (by simp [Real.pi_pos])
  have hf_diff : DifferentiableOn ℂ f S := fun z hz ↦ by
    have hn := one_add_exp_neg_strip_props hz
    have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ 1 + Complex.exp (-w)) z := by fun_prop
    exact ((h1.clog hn.2.2).div h1 hn.1).differentiableWithinAt
  have hf_eq : iteratedDeriv (2 * m)
      (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t)) : ℝ → ℂ) 0 =
      iteratedDeriv (2 * m) f 0 := by
    have hg : (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)) / (1 + Real.exp (-t)) : ℝ → ℂ) =
        fun t : ℝ ↦ f (t : ℂ) := by
      ext t; dsimp only [f]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.ofReal_log (by positivity)]
    rw [hg]
    exact iteratedDeriv_comp_ofReal_eq_of_isOpen isOpen_strip hf_diff
      (fun t ↦ by simp [Real.pi_pos]) (2 * m) 0
  rw [hf_eq]
  have hsum_ev : (fun z : ℂ ↦ f z + f (-z)) =ᶠ[𝓝 0] fun z : ℂ ↦ L z + z * q z := by
    filter_upwards [hS_nhds] with z hz
    have hn := one_add_exp_neg_strip_props hz
    have hp := one_add_exp_neg_strip_props (neg_mem_strip hz)
    simp only [neg_neg] at hp
    have hinv_sum : (1 + Complex.exp (-z))⁻¹ + (1 + Complex.exp z)⁻¹ = 1 := by
      rw [← exp_neg_div_one_add_exp_neg hp.1 hn.1, ← one_div, ← add_div, div_self hn.1]
    dsimp only [f, q, L]
    rw [neg_neg, log_one_add_exp_symm hz, div_eq_mul_inv, div_eq_mul_inv]
    linear_combination (L z) * hinv_sum
  have hf_cd : ContDiffAt ℂ (2 * m) f 0 := (hf_diff.analyticAt hS_nhds).contDiffAt
  have hf_neg_cd : ContDiffAt ℂ (2 * m) (fun z : ℂ ↦ f (-z)) 0 :=
    ContDiffAt.comp (0 : ℂ) (by simpa using hf_cd) contDiff_neg.contDiffAt
  have hL_cd : ContDiffAt ℂ (2 * m) L 0 :=
    (differentiableOn_log_one_add_exp_neg.analyticAt hS_nhds).contDiffAt
  have hq_cd : ContDiffAt ℂ (2 * m) q 0 :=
    (differentiableOn_one_add_exp_inv.analyticAt hS_nhds).contDiffAt
  have hlhs_deriv : iteratedDeriv (2 * m) (fun z : ℂ ↦ f z + f (-z)) 0 =
      2 * iteratedDeriv (2 * m) f 0 := by
    have hneg : (-1 : ℂ) ^ (2 * m) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [iteratedDeriv_fun_add hf_cd hf_neg_cd, iteratedDeriv_comp_neg (2 * m) f 0, neg_zero,
      smul_eq_mul, hneg, one_mul, ← two_mul (iteratedDeriv (2 * m) f 0)]
  have hL_deriv : iteratedDeriv (2 * m) L 0 = -iteratedDeriv (2 * m - 1) q 0 := by
    rw [show 2 * m = (2 * m - 1) + 1 by omega, iteratedDeriv_succ']
    have hev : deriv L =ᶠ[𝓝 0] fun z : ℂ ↦ -q z := by
      filter_upwards [hS_nhds] with z hz; exact deriv_log_one_add_exp_neg_eq hz
    rw [hev.iteratedDeriv_eq (2 * m - 1), iteratedDeriv_fun_neg, Nat.add_sub_cancel]
  have hzq_deriv : iteratedDeriv (2 * m) (fun z : ℂ ↦ z * q z) 0 =
      (2 * (m : ℂ)) * iteratedDeriv (2 * m - 1) q 0 := by
    rw [iteratedDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := q) contDiffAt_id hq_cd,
      Finset.sum_eq_single 1]
    · simp only [iteratedDeriv_fun_id_zero, ite_true, Nat.choose_one_right, Nat.cast_mul,
        Nat.cast_ofNat, mul_one]
    · intro i _ hi; simp [iteratedDeriv_fun_id_zero, hi]
    · intro hnot; simp [Finset.mem_range] at hnot; omega
  have hrhs_deriv : iteratedDeriv (2 * m) (fun z : ℂ ↦ L z + z * q z) 0 =
      (2 * (m : ℂ) - 1) * iteratedDeriv (2 * m - 1) q 0 := by
    rw [iteratedDeriv_fun_add (f := L) (g := fun z : ℂ ↦ z * q z) hL_cd
      (contDiffAt_id.mul hq_cd), hL_deriv, hzq_deriv]
    ring
  have hcomb : 2 * iteratedDeriv (2 * m) f 0 =
      (2 * (m : ℂ) - 1) * ((1 - (2 : ℂ) ^ (2 * m)) * ((bernoulli (2 * m) : ℚ) : ℂ) /
        (2 * (m : ℂ))) := by
    rw [← hlhs_deriv, hsum_ev.iteratedDeriv_eq (2 * m), hrhs_deriv,
      iteratedDeriv_one_add_exp_inv_even_sub_one hm]
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← mul_right_inj' (two_ne_zero : (2 : ℂ) ≠ 0), hcomb]
  field_simp [hm0]; ring

/-- Taylor derivative identity at $s = 1$:
$\eta_H^{(v)}(1, 1) = (-1)^v \gamma_{\widetilde{H}}(v)$. -/
theorem iteratedDeriv_etaH_one (v : ℕ) :
    iteratedDeriv v (fun s ↦ etaH s 1) 1 = (-1 : ℂ) ^ v * gammaHTilde v := by
  have hcont : ContinuousAt (fun s ↦ etaH s 1) 1 :=
    (differentiable_etaH zero_lt_one 1).continuousAt
  have hlim : limUnder (𝓝[≠] (1 : ℂ))
      (fun z ↦ etaH z 1 - 0 / (z - 1) ^ 2 - 0 / (z - 1)) = etaH 1 1 := by
    simpa only [zero_div, sub_zero] using (hcont.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  have hfn : (fun s : ℂ ↦
      if s = 1 then limUnder (𝓝[≠] (1 : ℂ)) (fun z ↦ etaH z 1 - 0 / (z - 1) ^ 2 - 0 / (z - 1))
      else etaH s 1 - 0 / (s - 1) ^ 2 - 0 / (s - 1)) = fun s : ℂ ↦ etaH s 1 := by
    ext s; split_ifs with hs
    · subst hs; exact hlim
    · simp
  rw [gammaHTilde_def, laurentCoeffAtOne_def, hfn, ← mul_assoc, ← pow_add, ← two_mul,
    pow_mul, neg_one_sq, one_pow, one_mul]

/-- Global Taylor series of $\eta_H(s, 1)$ around $s = 1$:
$$\eta_H(s, 1) = \sum_{v=0}^\infty (-1)^v \frac{\gamma_{\widetilde{H}}(v)}{v!} (s - 1)^v.$$ -/
theorem etaH_one_hasSum_taylor (s : ℂ) :
    HasSum (fun v : ℕ ↦ (-1 : ℂ) ^ v * gammaHTilde v / (v.factorial : ℂ) * (s - 1) ^ v)
      (etaH s 1) := by
  have h := Complex.hasSum_taylorSeries_of_entire (differentiable_etaH zero_lt_one) 1 s
  refine h.congr_fun fun v ↦ ?_
  rw [smul_eq_mul, smul_eq_mul, iteratedDeriv_etaH_one v]; ring

/-! ### Mellin Integrability, Holomorphy, and Dirichlet Series of `etaHMinus` -/

private lemma norm_hurwitzLerchPhi_exp_neg_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ‖Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)‖ ≤
      a⁻¹ - Real.log (1 - Real.exp (-x)) := by
  have he_lt : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
  have he_norm : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
    rwa [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have hne : ∀ n : ℕ, (n : ℂ) + (a : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one he_norm 1 hne,
    hurwitzLerchZeta_of_forall_add_ne_zero _ _ hne,
    (summable_hurwitzLerchTerm_of_norm_lt_one he_norm 1 hne).tsum_eq_zero_add]
  simp only [pow_zero, Nat.cast_zero, zero_add, Complex.cpow_one, one_div]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  · have hz_ball : ‖(Real.exp (-x) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; exact he_lt
    have hlog_sum := Complex.hasSum_taylorSeries_neg_log' hz_ball
    have hlog_real : HasSum (fun n : ℕ ↦ (Real.exp (-x)) ^ (n + 1) / ((n : ℝ) + 1))
        (-Real.log (1 - Real.exp (-x))) := by
      have hre := Complex.reCLM.hasSum hlog_sum
      rw [Complex.reCLM_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_log (sub_pos.mpr he_lt).le, Complex.neg_re, Complex.ofReal_re] at hre
      refine hre.congr_fun fun n ↦ ?_
      simp only [Complex.reCLM_apply]; norm_cast
    have hle_tail : ∀ n : ℕ,
        ‖Complex.exp (-(x : ℂ)) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) + (a : ℂ))‖ ≤
          (Real.exp (-x)) ^ (n + 1) / ((n : ℝ) + 1) := fun n ↦ by
      have hcast : (((n + 1 : ℕ) : ℂ) + (a : ℂ)) = (((n : ℝ) + 1 + a : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_div, norm_pow, ← Complex.ofReal_neg, Complex.norm_exp_ofReal, hcast,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_left (pow_nonneg (Real.exp_pos _).le _) (by positivity)
        (by linarith)
    have hnorm_summ := Summable.of_norm_bounded
      (f := fun n : ℕ ↦ Complex.exp (-(x : ℂ)) ^ (n + 1) / (((n + 1 : ℕ) : ℂ) + (a : ℂ)))
      hlog_real.summable hle_tail
    exact ((norm_tsum_le_tsum_norm hnorm_summ.norm).trans
      (hnorm_summ.norm.tsum_le_tsum hle_tail hlog_real.summable)).trans_eq hlog_real.tsum_eq

private lemma neg_log_one_sub_exp_neg_le {x : ℝ} (hx : 0 < x) :
    -Real.log (1 - Real.exp (-x)) ≤ Real.log 2 - Real.log (1 - Real.exp (-1)) + |Real.log x| := by
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hl1e : 0 ≤ -Real.log (1 - Real.exp (-1)) :=
    neg_nonneg.mpr (Real.log_nonpos h1e.le (by linarith [Real.exp_pos (-1)]))
  have hl2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
  by_cases hx1 : x ≤ 1
  · have h_exp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
    have h_sub : x / 2 ≤ 1 - Real.exp (-x) := by
      have h1 : x / (1 + x) = 1 - (1 + x)⁻¹ := by field_simp; ring
      have h2 : x / 2 ≤ x / (1 + x) :=
        div_le_div_of_nonneg_left hx.le (by positivity) (by linarith)
      linarith
    have hlog := Real.log_le_log (half_pos hx) h_sub
    rw [Real.log_div hx.ne' two_ne_zero] at hlog
    linarith [neg_le_abs (Real.log x)]
  · push Not at hx1
    have hle : 1 - Real.exp (-1) ≤ 1 - Real.exp (-x) := by
      linarith [Real.exp_le_exp.mpr (by linarith : -x ≤ -1)]
    linarith [neg_le_neg (Real.log_le_log h1e hle), abs_nonneg (Real.log x)]

private lemma norm_etaHMinus_kernel_le {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    ‖((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
        Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)‖ ≤
      (a⁻¹ + Real.log 2 - Real.log (1 - Real.exp (-1)) + |Real.log x|) * Real.exp (-a * x) := by
  have hpre : ‖((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ)‖ ≤ Real.exp (-a * x) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-x)])
  have hphi : ‖Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)‖ ≤
      a⁻¹ + Real.log 2 - Real.log (1 - Real.exp (-1)) + |Real.log x| := by
    linarith [norm_hurwitzLerchPhi_exp_neg_le ha hx, neg_log_one_sub_exp_neg_le hx]
  rw [norm_mul]
  exact (mul_le_mul hpre hphi (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

private lemma continuousOn_etaHMinus_kern {a : ℝ} (ha : 0 < a) :
    ContinuousOn (fun x : ℝ ↦ ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
      Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)) (Set.Ioi 0) := by
  have hne : ∀ n : ℕ, (n : ℂ) + (a : ℂ) ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont_phi : ContinuousOn
      (fun x : ℝ ↦ Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)) (Set.Ioi 0) := by
    have hcomp : ContinuousOn
        (fun x : ℝ ↦ hurwitzLerchZeta (Complex.exp (-(x : ℂ))) 1 (a : ℂ)) (Set.Ioi 0) :=
      (analyticOnNhd_hurwitzLerchZeta_left 1 hne).continuousOn.comp (by fun_prop) fun x hx ↦ by
        rw [Set.mem_Ioi] at hx
        rw [Metric.mem_ball, dist_zero_right, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
        exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)
    refine hcomp.congr fun x hx ↦ ?_
    have he : ‖Complex.exp (-(x : ℂ))‖ < 1 := by
      rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
      exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (Set.mem_Ioi.mp hx))
    exact Complex.hurwitzLerchPhi_eq_hurwitzLerchZeta_of_norm_lt_one he 1 hne
  have hcont_pre : ContinuousOn
      (fun x : ℝ ↦ ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ)) (Set.Ioi 0) :=
    fun _ _ ↦ (Complex.continuous_ofReal.continuousAt.comp (((continuousAt_id.const_mul
      (-a)).rexp.div ((continuousAt_id.neg.rexp).const_add 1)
      (by positivity)))).continuousWithinAt
  exact hcont_pre.mul hcont_phi

private lemma etaHMinus_const_nonneg {a : ℝ} (ha : 0 < a) :
    0 ≤ a⁻¹ + Real.log 2 - Real.log (1 - Real.exp (-1)) := by
  have h1e : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hl1e : Real.log (1 - Real.exp (-1)) ≤ 0 :=
    Real.log_nonpos h1e.le (by linarith [Real.exp_pos (-1)])
  linarith [inv_pos.mpr ha, (Real.log_pos one_lt_two).le]

/-- Integrability of the Mellin integrand of `etaHMinus s a` on `Set.Ioi 0` for `a > 0` and
`0 < s.re`. -/
theorem integrableOn_etaHMinus {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) *
      ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
      Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)) (Set.Ioi 0) := by
  have h := integrableOn_mellin_of_log_exp_bound ha one_pos.le
    (continuousOn_etaHMinus_kern ha) (fun x hx ↦ by simpa using norm_etaHMinus_kernel_le ha hx) hs
  refine h.congr_fun (fun x _ ↦ by ring) measurableSet_Ioi

/-- For every `a > 0`, `s ↦ etaHMinus s a` is complex analytic on `{s : ℂ | 0 < s.re}`. -/
theorem analyticOnNhd_etaHMinus_re_pos {a : ℝ} (ha : 0 < a) :
    AnalyticOnNhd ℂ (fun s ↦ etaHMinus s a) {s : ℂ | 0 < s.re} := by
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let kern : ℝ → ℂ := fun x ↦
    ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
      Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)
  have h_eq : Set.EqOn (fun s ↦ etaHMinus s a)
      (fun s ↦ (Complex.Gamma s)⁻¹ * ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * kern x) U :=
    fun s hs ↦ by
      dsimp only
      rw [etaHMinus_def, ite_eq_left (show 0 < s.re from hs)]
      congr 1
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
        dsimp only [kern]; ring
  refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ ↦ ?_) hU_open
  have hs₀_re : 0 < s₀.re := hs₀
  have hint : DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * kern x) s₀ :=
    differentiableAt_mellin_of_log_exp_bound ha (etaHMinus_const_nonneg ha) one_pos.le
      (continuousOn_etaHMinus_kern ha) (fun x hx ↦ by simpa using norm_etaHMinus_kernel_le ha hx)
      hs₀_re
  have hev : (fun s ↦ (Complex.Gamma s)⁻¹ *
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * kern x) =ᶠ[𝓝 s₀]
      (fun s ↦ etaHMinus s a) := by
    filter_upwards [hU_open.mem_nhds hs₀] with s hs; exact (h_eq hs).symm
  exact (((differentiableAt_inv_gamma_of_re_pos hs₀_re).mul hint).congr_of_eventuallyEq
    hev.symm).differentiableWithinAt

/-- Dirichlet series representation of `etaHMinus s a` for `a > 0` and `1 < s.re`:
$$\eta_{H^-}(s, a) = \sum_{n=0}^\infty \frac{(-1)^n H_n^-(a)}{(n + a)^s}.$$ -/
theorem hasSum_etaHMinus {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * shiftedSkewHarmonic n (a : ℂ) / ((n : ℂ) + (a : ℂ)) ^ s)
      (etaHMinus s a) := by
  rw [etaHMinus_def, ite_eq_left (zero_lt_one.trans hs)]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
      ((Real.exp (-a * x) / (1 + Real.exp (-x)) : ℝ) : ℂ) *
      Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ) =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) *
        (Complex.exp (-(a : ℂ) * (x : ℂ)) / (1 + Complex.exp (-(x : ℂ))) *
          Complex.hurwitzLerchPhi (Complex.exp (-(x : ℂ))) 1 (a : ℂ)) :=
    MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by push_cast; ring
  rw [hcongr]
  refine hasSum_gamma_inv_mul_integral_tsum ha hs
    (fun n ↦ by
      simpa [norm_mul, norm_pow, shiftedSkewHarmonic_def] using
        norm_signed_sum_add_inv_le ha n (ε := -1) (by simp))
    fun x hx ↦ ?_
  nth_rw 2 [← one_mul (Complex.exp (-(x : ℂ)))]
  rw [cauchy_prod_one_add_exp_mul_hurwitz ha hx 1 (.inl rfl)]
  refine tsum_congr fun n ↦ ?_
  congr 1
  simp only [one_pow, one_div]
  have hrefl := Finset.sum_range_reflect
    (fun k ↦ (-1 : ℂ) ^ (n - k) * ((k : ℂ) + (a : ℂ))⁻¹) (n + 1)
  have hkn_sum : ∑ j ∈ Finset.range (n + 1),
      (-1 : ℂ) ^ (n - (n + 1 - 1 - j)) * (((n + 1 - 1 - j : ℕ) : ℂ) + (a : ℂ))⁻¹ =
      ∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k * (((n - k : ℕ) : ℂ) + (a : ℂ))⁻¹ := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : n - (n - k) = k := Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero, hkn]
  rw [← hkn_sum, hrefl, shiftedSkewHarmonic_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : n - k + k = n := Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hpow : (-1 : ℂ) ^ (n - k) = (-1 : ℂ) ^ n * (-1 : ℂ) ^ k := by
    conv_rhs => rw [← hkn, pow_add, mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
      one_pow, mul_one]
  rw [div_eq_mul_inv, ← mul_assoc, hpow]

end Papers.arxiv_2403_07123
