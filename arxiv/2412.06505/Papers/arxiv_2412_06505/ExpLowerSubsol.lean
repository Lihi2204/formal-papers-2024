module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Emeric Bouin, Jérôme Coville, Xi Zhang,
"Acceleration or finite speed propagation in integro-differential equations with logarithmic Allee
effect", arXiv:2412.06505 (v1), https://arxiv.org/abs/2412.06505.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2412.06505/README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2412_06505.ExpLowerODE

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponential-Acceleration Lower-Bound Cutoff and Subsolution

This module establishes level-set asymptotics and separation for $x_\Lambda(t)$, constructs the
smooth $C^2$ cutoff $g_\varepsilon$ with curvature bound $C_\varepsilon$, and defines and analyzes
the composite subsolution $\Phi(t, x)$ for the exponential-acceleration lower bound in
`arXiv:2412.06505v1` (Section 4.2.1 and Appendix B.2, Lemmas `\ref{eslbl2}` and `\ref{ge}` and
`\eqref{eslbPhit}`--`\eqref{Phixx}`).

## Main declarations

- `Papers.«arxiv-2412.06505».ExpLower.xLevel_le_const_mul_exp`,
  `Papers.«arxiv-2412.06505».ExpLower.xLevel_bounds_exp`,
  `Papers.«arxiv-2412.06505».ExpLower.isTheta_xLevel`,
  `Papers.«arxiv-2412.06505».ExpLower.tendsto_xLevel_sub_xLevel_atTop`: level-set comparability,
  $\Theta$-asymptotics, and level separation.
- `Papers.«arxiv-2412.06505».ExpLower.gEpsPhase`, `Papers.«arxiv-2412.06505».ExpLower.gEps`,
  `Papers.«arxiv-2412.06505».ExpLower.cEps`,
  `Papers.«arxiv-2412.06505».ExpLower.exists_cutoff_gEps`: smooth $C^2$
  cutoff $g_\varepsilon$ and its derivative and second-derivative estimates.
- `Papers.«arxiv-2412.06505».ExpLower.subsolPhi`,
  `Papers.«arxiv-2412.06505».ExpLower.contDiff_subsolPhi_x`,
  `Papers.«arxiv-2412.06505».ExpLower.hasDerivAt_subsolPhi_t_of_lt`,
  `Papers.«arxiv-2412.06505».ExpLower.hasDerivAt_subsolPhi_t_of_ge`,
  `Papers.«arxiv-2412.06505».ExpLower.antitone_subsolPhi_x`,
  `Papers.«arxiv-2412.06505».ExpLower.subsolPhi_eq_phi_of_ge`,
  `Papers.«arxiv-2412.06505».ExpLower.convexOn_subsolPhi_Ici`,
  `Papers.«arxiv-2412.06505».ExpLower.convexOn_subsolPhi_Ioi`,
  `Papers.«arxiv-2412.06505».ExpLower.deriv_subsolPhi_t_le_phi`,
  `Papers.«arxiv-2412.06505».ExpLower.deriv_subsolPhi_t_le_subsolPhi`,
  `Papers.«arxiv-2412.06505».ExpLower.deriv_subsolPhi_x_ge`,
  `Papers.«arxiv-2412.06505».ExpLower.deriv2_subsolPhi_x_ge`: composite $C^2$ subsolution $\Phi(t,
  x)$ and
  its regularity, monotonicity, tail convexity, and derivative bounds.

## Source correspondence

- Lemma `\ref{eslbl2}`: `xLevel_le_const_mul_exp`, `xLevel_bounds_exp`, `isTheta_xLevel`,
  `tendsto_xLevel_sub_xLevel_atTop`.
- Lemma `\ref{ge}` and `\eqref{nb}`: `gEps`, `cEps`, `contDiff_gEps`, `gEps_of_le`, `gEps_of_ge`,
  `gEps_le_self`, `deriv_gEps_mul_le`, `deriv_gEps_nonneg`, `deriv_gEps_le_one`,
  `neg_cEps_le_deriv2_gEps`, `exists_cutoff_gEps`.
- Subsolution $\Phi$ and `\eqref{eslbPhit}`--`\eqref{Phixx}`: `subsolPhi`,
  `contDiff_subsolPhi_x`, `hasDerivAt_subsolPhi_t_of_lt`, `hasDerivAt_subsolPhi_t_of_ge`,
  `antitone_subsolPhi_x`, `subsolPhi_eq_phi_of_ge`, `convexOn_subsolPhi_Ici`,
  `convexOn_subsolPhi_Ioi`, `deriv_subsolPhi_t_eq`, `deriv_subsolPhi_t_le_phi`,
  `deriv_subsolPhi_t_le_subsolPhi`, `deriv_subsolPhi_x_eq`, `deriv_subsolPhi_x_ge`,
  `deriv2_subsolPhi_x_eq`, `deriv2_subsolPhi_x_ge`.
-/

public section

noncomputable section

open Real Filter Set Topology

namespace Papers.arxiv_2412_06505.ExpLower

/-! ### Level-Set Asymptotics and Separation (Lemma `\ref{eslbl2}`) -/

private lemma add_rpow_le_rpow_add_aux {a b q : ℝ} (ha : 0 < a) (hb : 0 < b) (hq : 1 ≤ q) :
    a ^ q + b ^ q ≤ (a + b) ^ q := by
  have hab : 0 < a + b := by linarith
  have h1 : (a / (a + b)) ^ q ≤ a / (a + b) :=
    Real.rpow_le_self_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) hab.le) hq
  have h2 : (b / (a + b)) ^ q ≤ b / (a + b) :=
    Real.rpow_le_self_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) hab.le) hq
  rw [Real.div_rpow ha.le hab.le] at h1
  rw [Real.div_rpow hb.le hab.le] at h2
  refine (div_le_one (by positivity)).mp ?_
  rw [add_div]; linarith [add_div a b (a + b), div_self hab.ne']

/-- Explicit upper bound $x_\Lambda(t) \le (e / \Lambda)^{1/(2s)}
e^{\frac{1}{2s} (r (\alpha + 1) t)^{1/(\alpha + 1)}}$ for $\Lambda \in (0, e)$ and
$t \ge t_0$. -/
theorem xLevel_le_const_mul_exp {α r s p κ Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 (Real.exp 1))
    (ht : t0 α r ≤ t) :
    xLevel α r s p κ Λ t ≤
      (Real.exp 1 / Λ) ^ (1 / (2 * s)) *
        Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
  have ht_pos : 0 < t := (t0_pos hα hr).trans_le ht
  let a := (r * (α + 1) * t) ^ (1 / (α + 1))
  let C := (Real.exp 1 / Λ) ^ (1 / (2 * s))
  let x_up := C * Real.exp ((1 / (2 * s)) * a)
  have hC_gt1 : 1 < C := Real.one_lt_rpow ((one_lt_div hΛ.1).mpr hΛ.2) (by positivity)
  have hx_up_gt : Y0 α r s t < x_up := by
    rw [Y0_def]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    exact (Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (by positivity))).trans
      hC_gt1
  have h2s_log : 2 * s * Real.log x_up = (1 - Real.log Λ) + a := by
    have hC_pos : 0 < C := zero_lt_one.trans hC_gt1
    simp only [x_up, C]
    rw [Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_rpow (div_pos (Real.exp_pos _) hΛ.1),
      Real.log_div (Real.exp_pos _).ne' hΛ.1.ne', Real.log_exp, Real.log_exp]
    field_simp [hs.ne']
  have hw_pos : 0 < 1 - Real.log Λ := by
    linarith [(Real.log_exp 1) ▸ Real.log_lt_log hΛ.1 hΛ.2]
  have ha_pos : 0 < a := by positivity
  have ha_pow : a ^ (α + 1) = r * (α + 1) * t := by
    simp only [a]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
  have hphi_up : (1 - Real.log Λ) ^ (α + 1) < phiLog α r s p κ t x_up := by
    have h1 := add_rpow_le_rpow_add_aux hw_pos ha_pos (by linarith : 1 ≤ α + 1)
    have h2 : ((1 - Real.log Λ) + a) ^ (α + 1) < (1 + 2 * s * Real.log x_up) ^ (α + 1) := by
      rw [h2s_log]; exact Real.rpow_lt_rpow (by positivity) (by linarith) (by linarith)
    have hh_pos := hFun_pos (α := α) (r := r) (s := s) (p := p) hκ0 ht_pos
      ((Y0_pos α r s t).trans hx_up_gt)
    rw [phiLog_def]
    linarith [mul_pos (mul_pos hr (by linarith : 0 < α + 1)) hh_pos]
  have hΛc : Λ ∈ Set.Ioc 0 (Real.exp 1) := ⟨hΛ.1, hΛ.2.le⟩
  rw [← phiLog_xLevel hα hr hs hp hκ0 hκ hΛc ht] at hphi_up
  exact ((strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht).lt_iff_lt
    (Y0_lt_xLevel hα hr hs hp hκ0 hκ hΛc ht).le hx_up_gt.le).mp hphi_up |>.le

/-- Two-sided comparability $x_\Lambda(t) \asymp_\Lambda
e^{\frac{1}{2s} (r (\alpha + 1) t)^{1/(\alpha + 1)}}$ on $[\tilde t, \infty)$ for
$\Lambda \in (0, 1)$. -/
theorem xLevel_bounds_exp {α r s p κ Λ : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 1) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ t ≥ tTilde α r s p,
      c₁ * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) ≤
        xLevel α r s p κ Λ t ∧
      xLevel α r s p κ Λ t ≤
        c₂ * Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1))) := by
  have hΛe : Λ ∈ Set.Ioo 0 (Real.exp 1) := ⟨hΛ.1, hΛ.2.trans (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  refine ⟨Real.exp (-1 / s), Real.exp_pos _, (Real.exp 1 / Λ) ^ (1 / (2 * s)),
    Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hΛ.1) _, fun t ht ↦ ?_⟩
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  rw [← Y0_def]
  exact ⟨(Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨hΛe.1, hΛe.2.le⟩ ht0).le,
    xLevel_le_const_mul_exp hα hr hs hp hκ0 hκ hΛe ht0⟩

/-- Asymptotic $\Theta$-equivalence $x_\Lambda(t) = \Theta(e^{\frac{1}{2s}
(r (\alpha + 1) t)^{1/(\alpha + 1)}})$ as $t \to \infty$ for $\Lambda \in (0, 1)$. -/
theorem isTheta_xLevel {α r s p κ Λ : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s) (hp : 0 < p)
    (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ : Λ ∈ Set.Ioo 0 1) :
    Asymptotics.IsTheta Filter.atTop (xLevel α r s p κ Λ)
      (fun t ↦ Real.exp ((1 / (2 * s)) * (r * (α + 1) * t) ^ (1 / (α + 1)))) := by
  obtain ⟨c₁, hc₁, c₂, _, hb⟩ := xLevel_bounds_exp hα hr hs hp hκ0 hκ hΛ
  refine ⟨Asymptotics.IsBigO.of_bound c₂ ?_, Asymptotics.IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [eventually_ge_atTop (tTilde α r s p)] with t ht
    have hx_pos : 0 ≤ xLevel α r s p κ Λ t := le_trans (by positivity) (hb t ht).1
    simp only [Real.norm_eq_abs, abs_of_nonneg hx_pos, abs_of_pos (Real.exp_pos _)]
    exact (hb t ht).2
  · filter_upwards [eventually_ge_atTop (tTilde α r s p)] with t ht
    have hx_pos : 0 ≤ xLevel α r s p κ Λ t := le_trans (by positivity) (hb t ht).1
    simp only [Real.norm_eq_abs, abs_of_nonneg hx_pos, abs_of_pos (Real.exp_pos _)]
    exact (le_inv_mul_iff₀ hc₁).mpr (hb t ht).1

/-- Level-set separation $x_{\Lambda_1}(t) - x_{\Lambda_2}(t) \to +\infty$ as $t \to \infty$ for
$0 < \Lambda_1 < \Lambda_2 < 1$. -/
theorem tendsto_xLevel_sub_xLevel_atTop {α r s p κ Λ₁ Λ₂ : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hΛ₁ : 0 < Λ₁)
    (hlt : Λ₁ < Λ₂) (hΛ₂ : Λ₂ < 1) :
    Tendsto (fun t ↦ xLevel α r s p κ Λ₁ t - xLevel α r s p κ Λ₂ t) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro M
  let B := max M 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let η := (Λ₂ - Λ₁) / B
  obtain ⟨T, hT_til, hT⟩ := tendsto_deriv_phi_xLevel_uniform hα hr hs hp hκ0 hκ η
    (div_pos (sub_pos.mpr hlt) hB_pos)
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht_til : tTilde α r s p ≤ t := hT_til.trans ht
  have ht0 := (t0_le_tTilde s p hα hr).trans ht_til
  have h1e : Λ₁ ∈ Set.Ioc 0 (Real.exp 1) :=
    ⟨hΛ₁, (hlt.trans hΛ₂).le.trans (Real.one_lt_exp_iff.mpr zero_lt_one).le⟩
  have h2e : Λ₂ ∈ Set.Ioo 0 (Real.exp 1) :=
    ⟨hΛ₁.trans hlt, hΛ₂.trans (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  let x₁ := xLevel α r s p κ Λ₁ t
  let x₂ := xLevel α r s p κ Λ₂ t
  have hx₂₁ : x₂ < x₁ := strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht0 h1e ⟨h2e.1, h2e.2.le⟩ hlt
  have hxe : xLevel α r s p κ (Real.exp 1) t < x₂ :=
    xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h2e ht0
  have hdiff : DifferentiableOn ℝ (phi α r s p κ t) (Set.Icc x₂ x₁) := fun y hy ↦
    ((contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 (hxe.trans_le hy.1)).differentiableAt
      (by norm_num)).differentiableWithinAt
  obtain ⟨ξ, hξ, h_mvt⟩ := exists_deriv_eq_slope (phi α r s p κ t) hx₂₁ hdiff.continuousOn
    (hdiff.mono Ioo_subset_Icc_self)
  rw [phi_xLevel hα hr hs hp hκ0 hκ h1e ht0,
    phi_xLevel hα hr hs hp hκ0 hκ ⟨h2e.1, h2e.2.le⟩ ht0] at h_mvt
  have h_dmono :
      MonotoneOn (deriv (phi α r s p κ t)) (Set.Ioi (xLevel α r s p κ (Real.exp 1) t)) := by
    have hc2 : ContDiffOn ℝ 2 (phi α r s p κ t) (Set.Ioi (xLevel α r s p κ (Real.exp 1) t)) :=
      fun y hy ↦ (contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hy).contDiffWithinAt
    have hd_diff := (hc2.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).differentiableOn
      (by norm_num)
    refine monotoneOn_of_deriv_nonneg (convex_Ioi _) hd_diff.continuousOn
      (hd_diff.mono interior_subset) fun y hy ↦ ?_
    exact deriv2_phi_x_nonneg hα hr hs hp hκ0 hκ ht_til (interior_subset hy)
  have hd_ξ_neg : deriv (phi α r s p κ t) ξ < 0 :=
    deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 (hxe.trans hξ.1)
  have hd_x₂_le : deriv (phi α r s p κ t) x₂ ≤ deriv (phi α r s p κ t) ξ :=
    h_dmono hxe (hxe.trans hξ.1) hξ.1.le
  have h_abs := hT t ht Λ₂ ⟨hΛ₁.trans hlt, hΛ₂⟩
  rw [abs_of_neg (deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 hxe)] at h_abs
  have h_neg_ξ : -deriv (phi α r s p κ t) ξ < η := by linarith
  have h_eq_diff : x₁ - x₂ = (Λ₂ - Λ₁) / (-deriv (phi α r s p κ t) ξ) := by
    have hne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx₂₁.ne'
    have hd_ne : -deriv (phi α r s p κ t) ξ ≠ 0 := by linarith
    rw [eq_div_iff hne] at h_mvt
    rw [eq_div_iff hd_ne]; linarith
  have hB_lt : B < x₁ - x₂ := by
    rw [h_eq_diff, lt_div_iff₀ (by linarith)]
    have hmul := mul_lt_mul_of_pos_left h_neg_ξ hB_pos
    have hηB : B * η = Λ₂ - Λ₁ := mul_div_cancel₀ _ hB_pos.ne'
    linarith
  exact (le_max_left M 1).trans hB_lt.le

/-! ### Smooth $C^2$ Cutoff $g_\varepsilon$ and Bound $C_\varepsilon$ (Lemma `\ref{ge}`) -/

private def sClamp (ε s : ℝ) : ℝ :=
  max (ε / 8) (min s 2)

private def fLogPow (α y : ℝ) : ℝ :=
  (1 - Real.log y) ^ (α + 1)

private def gEpsSlope (α ε s : ℝ) : ℝ :=
  (α + 1) * (1 - Real.log (sClamp ε s)) ^ α / sClamp ε s

private def chi0 (ε s : ℝ) : ℝ :=
  Real.smoothTransition ((3 / 4 * ε - s) / (ε / 4))

private def chi1 (ε s : ℝ) : ℝ :=
  Real.smoothTransition ((3 / 2 * ε - s) / (ε / 4))

private def int0 (α ε : ℝ) : ℝ :=
  ∫ s in (ε / 2)..(3 / 2 * ε), chi0 ε s * gEpsSlope α ε s

private def int1 (α ε : ℝ) : ℝ :=
  ∫ s in (ε / 2)..(3 / 2 * ε), chi1 ε s * gEpsSlope α ε s

private def thetaEps (α ε : ℝ) : ℝ :=
  (fLogPow α (ε / 2) - fLogPow α ε - int0 α ε) / (int1 α ε - int0 α ε)

private def gEpsCutoff (α ε s : ℝ) : ℝ :=
  (1 - thetaEps α ε) * chi0 ε s + thetaEps α ε * chi1 ε s

/-- Smooth logarithmic phase $Q_{\alpha, \varepsilon}(y)$ interpolating $(1 - \ln y)^{\alpha + 1}$
on $(0, \varepsilon / 2]$ to $(1 - \ln \varepsilon)^{\alpha + 1}$ on
$[\frac{3}{2} \varepsilon, \infty)$. -/
def gEpsPhase (α ε y : ℝ) : ℝ :=
  fLogPow α (ε / 2) - ∫ s in (ε / 2)..y, gEpsCutoff α ε s * gEpsSlope α ε s

/-- Smooth $C^2$ cutoff $g_\varepsilon : \mathbb{R} \to \mathbb{R}$ equal to $y$ on
$(-\infty, \varepsilon / 2]$ and $\varepsilon$ on $[\frac{3}{2} \varepsilon, \infty)$, interpolated
by $\exp(1 - Q_{\alpha, \varepsilon}(y)^{1 / (\alpha + 1)})$ on
$(\varepsilon / 2, \frac{3}{2} \varepsilon)$. -/
def gEps (α ε y : ℝ) : ℝ :=
  if y ≤ ε / 2 then y
  else if 3 / 2 * ε ≤ y then ε
  else Real.exp (1 - (gEpsPhase α ε y) ^ (1 / (α + 1)))

theorem gEps_def (α ε y : ℝ) :
    gEps α ε y =
      if y ≤ ε / 2 then y
      else if 3 / 2 * ε ≤ y then ε
      else Real.exp (1 - (gEpsPhase α ε y) ^ (1 / (α + 1))) := by
  unfold gEps; rfl

/-- Positive curvature bound $C_\varepsilon > 0$ such that
$g_\varepsilon''(y) \ge -C_\varepsilon$. -/
def cEps (α ε : ℝ) : ℝ :=
  max 1 (sSup ((fun y ↦ |deriv (deriv (gEps α ε)) y|) '' Set.Icc 0 1))

theorem cEps_def (α ε : ℝ) :
    cEps α ε = max 1 (sSup ((fun y ↦ |deriv (deriv (gEps α ε)) y|) '' Set.Icc 0 1)) := by
  unfold cEps; rfl

/-- Strict positivity of `cEps`. -/
theorem cEps_pos (α ε : ℝ) : 0 < cEps α ε := by
  rw [cEps_def]; exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)

/-- Identity $g_\varepsilon(y) = y$ on $(-\infty, \varepsilon / 2]$ (in particular on
$[0, \varepsilon / 2]$). -/
@[simp, grind =]
theorem gEps_of_le {α ε y : ℝ} (hy : y ≤ ε / 2) : gEps α ε y = y := by
  rw [gEps_def, ite_eq_left_iff.mpr fun h ↦ absurd hy h]

/-- Constant value $g_\varepsilon(y) = \varepsilon$ on $[\frac{3}{2} \varepsilon, \infty)$ for
$\varepsilon > 0$ (in particular on $[\frac{3}{2} \varepsilon, 1]$). -/
theorem gEps_of_ge {α ε y : ℝ} (hε : 0 < ε) (hy : 3 / 2 * ε ≤ y) : gEps α ε y = ε := by
  rw [gEps_def, ite_eq_right_iff.mpr fun h ↦ by linarith,
    ite_eq_left_iff.mpr fun h ↦ absurd hy h]

private lemma two_lt_exp_one : (2 : ℝ) < Real.exp 1 := by
  linarith [Real.add_one_lt_exp one_ne_zero]

private lemma sClamp_pos {ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 < sClamp ε s :=
  (by positivity : 0 < ε / 8).trans_le (le_max_left _ _)

private lemma sClamp_le_two {ε : ℝ} (hε : ε < 2 / 3) (s : ℝ) : sClamp ε s ≤ 2 :=
  max_le (by linarith) (min_le_right _ _)

private lemma one_sub_log_sClamp_pos {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (2 / 3)) (s : ℝ) :
    0 < 1 - Real.log (sClamp ε s) := by
  have hlt : sClamp ε s < Real.exp 1 := (sClamp_le_two hε.2 s).trans_lt two_lt_exp_one
  linarith [(Real.log_exp 1) ▸ Real.log_lt_log (sClamp_pos hε.1 s) hlt]

private lemma continuous_gEpsSlope {α ε : ℝ} (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    Continuous (gEpsSlope α ε) := by
  have hc_cl : Continuous (sClamp ε) := continuous_const.max (continuous_id.min continuous_const)
  have hc_lg : Continuous (fun s ↦ 1 - Real.log (sClamp ε s)) :=
    continuous_const.sub (Real.continuousOn_log.comp_continuous hc_cl fun s ↦
      (sClamp_pos hε.1 s).ne')
  exact (continuous_const.mul (hc_lg.rpow_const fun s ↦
    Or.inl (one_sub_log_sClamp_pos hε s).ne')).div hc_cl fun s ↦ (sClamp_pos hε.1 s).ne'

private lemma gEpsSlope_pos {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (s : ℝ) :
    0 < gEpsSlope α ε s :=
  div_pos (mul_pos (by linarith) (Real.rpow_pos_of_pos (one_sub_log_sClamp_pos hε s) _))
    (sClamp_pos hε.1 s)

private lemma gEpsSlope_eq_of_mem {α ε s : ℝ} (hs1 : ε / 8 ≤ s) (hs2 : s ≤ 2) :
    gEpsSlope α ε s = (α + 1) * (1 - Real.log s) ^ α / s := by
  have hcl : sClamp ε s = s := by simp [sClamp, min_eq_left hs2, max_eq_right hs1]
  rw [gEpsSlope, hcl]

private lemma hasDerivAt_fLogPow {α s : ℝ} (hs0 : 0 < s) (hse : s < Real.exp 1) :
    HasDerivAt (fLogPow α) (-((α + 1) * (1 - Real.log s) ^ α / s)) s := by
  have h1 : 0 < 1 - Real.log s := by linarith [(Real.log_exp 1) ▸ Real.log_lt_log hs0 hse]
  have hd := ((hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_log hs0.ne')).rpow_const
    (p := α + 1) (Or.inl h1.ne')
  refine hd.congr_deriv ?_
  rw [add_sub_cancel_right]; ring

private lemma integral_gEpsSlope {α ε a b : ℝ} (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ha : a ∈ Set.Icc (ε / 8) 2) (hb : b ∈ Set.Icc (ε / 8) 2) :
    (∫ s in a..b, gEpsSlope α ε s) = fLogPow α a - fLogPow α b := by
  have hderiv : ∀ s ∈ Set.uIcc a b, HasDerivAt (fun z ↦ -fLogPow α z) (gEpsSlope α ε s) s := by
    intro s hs
    have hs1 : ε / 8 ≤ s := (le_min ha.1 hb.1).trans hs.1
    have hs2 : s ≤ 2 := hs.2.trans (max_le ha.2 hb.2)
    rw [gEpsSlope_eq_of_mem hs1 hs2]
    exact (hasDerivAt_fLogPow ((by linarith [hε.1] : 0 < ε / 8).trans_le hs1)
      (hs2.trans_lt two_lt_exp_one)).neg.congr_deriv (neg_neg _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_gEpsSlope hε).intervalIntegrable a b)]
  ring

private lemma strictAntiOn_fLogPow {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (fLogPow α) (Set.Ioo 0 (Real.exp 1)) := by
  intro x hx y hy hxy
  have hy1 : 0 < 1 - Real.log y := by linarith [(Real.log_exp 1) ▸ Real.log_lt_log hy.1 hy.2]
  have hlog := Real.log_lt_log hx.1 hxy
  exact Real.rpow_lt_rpow hy1.le (by linarith) (by linarith)

private lemma continuous_chi0 (ε : ℝ) : Continuous (chi0 ε) :=
  Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const _)

private lemma continuous_chi1 (ε : ℝ) : Continuous (chi1 ε) :=
  Real.smoothTransition.continuous.comp ((continuous_const.sub continuous_id).div_const _)

private lemma thetaEps_mem_Ioo {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    thetaEps α ε ∈ Set.Ioo 0 1 := by
  have hcS := continuous_gEpsSlope (α := α) hε
  have hc0 : Continuous (fun s ↦ chi0 ε s * gEpsSlope α ε s) := (continuous_chi0 ε).mul hcS
  have hc1 : Continuous (fun s ↦ chi1 ε s * gEpsSlope α ε s) := (continuous_chi1 ε).mul hcS
  have h_i0 : int0 α ε < fLogPow α (ε / 2) - fLogPow α ε := by
    rw [int0, ← intervalIntegral.integral_add_adjacent_intervals
      (hc0.intervalIntegrable (ε / 2) (3 / 4 * ε))
      (hc0.intervalIntegrable (3 / 4 * ε) (3 / 2 * ε))]
    have hz : (∫ s in (3 / 4 * ε)..(3 / 2 * ε), chi0 ε s * gEpsSlope α ε s) = 0 := by
      refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
        intervalIntegral.integral_zero
      rw [Set.uIcc_of_le (by linarith [hε.1])] at hs
      have hnonpos : (3 / 4 * ε - s) / (ε / 4) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hs.1]) (by linarith [hε.1])
      simp [chi0, Real.smoothTransition.zero_of_nonpos hnonpos]
    have hle : (∫ s in (ε / 2)..(3 / 4 * ε), chi0 ε s * gEpsSlope α ε s) ≤
        ∫ s in (ε / 2)..(3 / 4 * ε), gEpsSlope α ε s :=
      intervalIntegral.integral_mono_on (by linarith [hε.1]) (hc0.intervalIntegrable _ _)
        (hcS.intervalIntegrable _ _) fun s _ ↦
        (mul_le_of_le_one_left (gEpsSlope_pos hα hε s).le (Real.smoothTransition.le_one _))
    rw [hz, add_zero]
    rw [integral_gEpsSlope hε ⟨by linarith [hε.1], by linarith [hε.2]⟩
      ⟨by linarith [hε.1], by linarith [hε.2]⟩] at hle
    have hlt := strictAntiOn_fLogPow hα ⟨by linarith [hε.1],
      (by linarith [hε.2] : 3 / 4 * ε < 2).trans two_lt_exp_one⟩
      ⟨hε.1, (by linarith [hε.2] : ε < 2).trans two_lt_exp_one⟩ (by linarith [hε.1])
    linarith
  have h_i1 : fLogPow α (ε / 2) - fLogPow α ε < int1 α ε := by
    rw [int1, ← intervalIntegral.integral_add_adjacent_intervals
      (hc1.intervalIntegrable (ε / 2) (5 / 4 * ε))
      (hc1.intervalIntegrable (5 / 4 * ε) (3 / 2 * ε))]
    have hone : (∫ s in (ε / 2)..(5 / 4 * ε), chi1 ε s * gEpsSlope α ε s) =
        ∫ s in (ε / 2)..(5 / 4 * ε), gEpsSlope α ε s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (by linarith [hε.1])] at hs
      have hge1 : 1 ≤ (3 / 2 * ε - s) / (ε / 4) := by
        rw [le_div_iff₀ (by linarith [hε.1])]; linarith [hs.2]
      simp [chi1, Real.smoothTransition.one_of_one_le hge1]
    have hnn : 0 ≤ ∫ s in (5 / 4 * ε)..(3 / 2 * ε), chi1 ε s * gEpsSlope α ε s :=
      intervalIntegral.integral_nonneg (by linarith [hε.1]) fun s _ ↦
        mul_nonneg (Real.smoothTransition.nonneg _) (gEpsSlope_pos hα hε s).le
    rw [hone, integral_gEpsSlope hε ⟨by linarith [hε.1], by linarith [hε.2]⟩
      ⟨by linarith [hε.1], by linarith [hε.2]⟩]
    have hlt := strictAntiOn_fLogPow hα ⟨hε.1, (by linarith [hε.2] : ε < 2).trans two_lt_exp_one⟩
      ⟨by linarith [hε.1], (by linarith [hε.2] : 5 / 4 * ε < 2).trans two_lt_exp_one⟩
      (by linarith [hε.1])
    linarith
  rw [thetaEps]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma gEpsCutoff_mem_Icc {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (s : ℝ) :
    gEpsCutoff α ε s ∈ Set.Icc 0 1 := by
  have hθ := thetaEps_mem_Ioo hα hε
  have h00 : 0 ≤ chi0 ε s := Real.smoothTransition.nonneg _
  have h01 : chi0 ε s ≤ 1 := Real.smoothTransition.le_one _
  have h10 : 0 ≤ chi1 ε s := Real.smoothTransition.nonneg _
  have h11 : chi1 ε s ≤ 1 := Real.smoothTransition.le_one _
  rw [gEpsCutoff]
  exact ⟨by nlinarith [hθ.1, hθ.2], by nlinarith [hθ.1, hθ.2]⟩

private lemma gEpsCutoff_of_le {α ε s : ℝ} (hε : 0 < ε) (hs : s ≤ ε / 2) :
    gEpsCutoff α ε s = 1 := by
  have h0 : 1 ≤ (3 / 4 * ε - s) / (ε / 4) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1 : 1 ≤ (3 / 2 * ε - s) / (ε / 4) := by rw [le_div_iff₀ (by positivity)]; linarith
  simp [gEpsCutoff, chi0, chi1, Real.smoothTransition.one_of_one_le h0,
    Real.smoothTransition.one_of_one_le h1]

private lemma gEpsCutoff_of_ge {α ε s : ℝ} (hε : 0 < ε) (hs : 3 / 2 * ε ≤ s) :
    gEpsCutoff α ε s = 0 := by
  have h0 : (3 / 4 * ε - s) / (ε / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have h1 : (3 / 2 * ε - s) / (ε / 4) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  simp [gEpsCutoff, chi0, chi1, Real.smoothTransition.zero_of_nonpos h0,
    Real.smoothTransition.zero_of_nonpos h1]

private lemma contDiff_gEpsCutoff {n : ℕ∞} (α ε : ℝ) :
    ContDiff ℝ n (gEpsCutoff α ε) := by
  unfold gEpsCutoff chi0 chi1
  exact (contDiff_const.mul ((Real.smoothTransition.contDiff (n := n)).comp
    ((contDiff_const.sub contDiff_id).div_const _))).add
    (contDiff_const.mul ((Real.smoothTransition.contDiff (n := n)).comp
      ((contDiff_const.sub contDiff_id).div_const _)))

private lemma hasDerivAt_gEpsPhase {α ε : ℝ} (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    HasDerivAt (gEpsPhase α ε) (-(gEpsCutoff α ε y * gEpsSlope α ε y)) y := by
  have hc : Continuous (fun s ↦ gEpsCutoff α ε s * gEpsSlope α ε s) :=
    (contDiff_gEpsCutoff (n := 0) α ε).continuous.mul (continuous_gEpsSlope (α := α) hε)
  exact ((hasDerivAt_const y (fLogPow α (ε / 2))).fun_sub
    (hc.integral_hasStrictDerivAt (ε / 2) y).hasDerivAt).congr_deriv (zero_sub _)

private lemma antitone_gEpsPhase {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    Antitone (gEpsPhase α ε) := by
  refine antitone_of_deriv_nonpos (fun y ↦ (hasDerivAt_gEpsPhase hε y).differentiableAt) fun y ↦ ?_
  rw [(hasDerivAt_gEpsPhase hε y).deriv]
  exact neg_nonpos.mpr
    (mul_nonneg (gEpsCutoff_mem_Icc hα hε y).1 (gEpsSlope_pos hα hε y).le)

private lemma gEpsPhase_of_mem_left {α ε y : ℝ} (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hy1 : ε / 8 ≤ y) (hy2 : y ≤ ε / 2) :
    gEpsPhase α ε y = fLogPow α y := by
  have hcongr : (∫ s in (ε / 2)..y, gEpsCutoff α ε s * gEpsSlope α ε s) =
      ∫ s in (ε / 2)..y, gEpsSlope α ε s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_ge hy2] at hs
    rw [gEpsCutoff_of_le hε.1 hs.2, one_mul]
  rw [gEpsPhase, hcongr, integral_gEpsSlope hε ⟨by linarith [hε.1], by linarith [hε.2]⟩
    ⟨hy1, by linarith [hε.2]⟩]
  ring

private lemma gEpsPhase_of_ge {α ε y : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hy : 3 / 2 * ε ≤ y) :
    gEpsPhase α ε y = fLogPow α ε := by
  have hcS := continuous_gEpsSlope (α := α) hε
  have hc0 : Continuous (fun s ↦ chi0 ε s * gEpsSlope α ε s) := (continuous_chi0 ε).mul hcS
  have hc1 : Continuous (fun s ↦ chi1 ε s * gEpsSlope α ε s) := (continuous_chi1 ε).mul hcS
  have hc : Continuous (fun s ↦ gEpsCutoff α ε s * gEpsSlope α ε s) :=
    (contDiff_gEpsCutoff (n := 0) α ε).continuous.mul hcS
  have h_mid : (∫ s in (ε / 2)..(3 / 2 * ε), gEpsCutoff α ε s * gEpsSlope α ε s) =
      fLogPow α (ε / 2) - fLogPow α ε := by
    have hsplit : (fun s ↦ gEpsCutoff α ε s * gEpsSlope α ε s) =
        fun s ↦ (1 - thetaEps α ε) * (chi0 ε s * gEpsSlope α ε s) +
          thetaEps α ε * (chi1 ε s * gEpsSlope α ε s) := funext fun s ↦ by rw [gEpsCutoff]; ring
    rw [hsplit, intervalIntegral.integral_add ((hc0.const_mul _).intervalIntegrable _ _)
      ((hc1.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← int0, ← int1]
    have hθ := thetaEps_mem_Ioo hα hε
    have hne : int1 α ε - int0 α ε ≠ 0 := fun h ↦ by
      rw [thetaEps, h, div_zero] at hθ; exact hθ.1.ne rfl
    rw [thetaEps]; field_simp [hne]; ring
  have h_tail : (∫ s in (3 / 2 * ε)..y, gEpsCutoff α ε s * gEpsSlope α ε s) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ ?_).trans
      intervalIntegral.integral_zero
    rw [Set.uIcc_of_le hy] at hs
    rw [gEpsCutoff_of_ge hε.1 hs.1, zero_mul]
  rw [gEpsPhase, ← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (ε / 2) (3 / 2 * ε)) (hc.intervalIntegrable (3 / 2 * ε) y),
    h_mid, h_tail, add_zero]
  ring

private lemma gEpsPhase_pos {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    0 < gEpsPhase α ε y := by
  have hfe : 0 < fLogPow α ε := by
    have h1 : 0 < 1 - Real.log ε := by
      linarith [(Real.log_exp 1) ▸ Real.log_lt_log hε.1
        ((by linarith [hε.2] : ε < 2).trans two_lt_exp_one)]
    exact Real.rpow_pos_of_pos h1 _
  rcases le_or_gt (3 / 2 * ε) y with hge | hlt
  · rwa [gEpsPhase_of_ge hα hε hge]
  · exact hfe.trans_le (gEpsPhase_of_ge hα hε le_rfl ▸ antitone_gEpsPhase hα hε hlt.le)

private lemma fLogPow_le_gEpsPhase {α ε y : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hy1 : ε / 2 ≤ y) (hy2 : y ≤ 7 / 4 * ε) :
    fLogPow α y ≤ gEpsPhase α ε y := by
  let D : ℝ → ℝ := fun z ↦ gEpsPhase α ε z - fLogPow α z
  have hd : ∀ z ∈ Set.Icc (ε / 2) (7 / 4 * ε),
      HasDerivAt D ((1 - gEpsCutoff α ε z) * gEpsSlope α ε z) z := by
    intro z hz
    have hz0 : 0 < z := by linarith [hε.1, hz.1]
    have hze : z < Real.exp 1 := (by linarith [hε.2, hz.2] : z < 2).trans two_lt_exp_one
    refine ((hasDerivAt_gEpsPhase hε z).fun_sub (hasDerivAt_fLogPow hz0 hze)).congr_deriv ?_
    rw [gEpsSlope_eq_of_mem (by linarith [hε.1, hz.1]) (by linarith [hε.2, hz.2])]; ring
  have hmono : MonotoneOn D (Set.Icc (ε / 2) (7 / 4 * ε)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz ↦ (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hd z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    rw [(hd z (interior_subset hz)).deriv]
    exact mul_nonneg (by linarith [(gEpsCutoff_mem_Icc hα hε z).2]) (gEpsSlope_pos hα hε z).le
  have hD0 : D (ε / 2) = 0 := by
    simp [D, gEpsPhase_of_mem_left hε (by linarith [hε.1]) le_rfl]
  have hle := hmono ⟨le_rfl, by linarith [hε.1]⟩ ⟨hy1, hy2⟩ hy1
  dsimp only [D] at hD0 hle; linarith

private lemma gEps_eq_exp_on_mid {α ε y : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hy : y ∈ Set.Ioo (ε / 4) (7 / 4 * ε)) :
    gEps α ε y = Real.exp (1 - (gEpsPhase α ε y) ^ (1 / (α + 1))) := by
  have hexp_inv : ∀ z ∈ Set.Ioo 0 (Real.exp 1),
      Real.exp (1 - (fLogPow α z) ^ (1 / (α + 1))) = z := fun z hz ↦ by
    have h1 : 0 ≤ 1 - Real.log z := by linarith [(Real.log_exp 1) ▸ Real.log_lt_log hz.1 hz.2]
    rw [fLogPow, ← Real.rpow_mul h1, mul_one_div_cancel (by linarith), Real.rpow_one,
      sub_sub_cancel, Real.exp_log hz.1]
  rw [gEps_def]
  split_ifs with h1 h2
  · rw [gEpsPhase_of_mem_left hε (by linarith [hε.1, hy.1]) h1,
      hexp_inv y ⟨by linarith [hε.1, hy.1], (by linarith [hε.2, h1] : y < 2).trans two_lt_exp_one⟩]
  · rw [gEpsPhase_of_ge hα hε h2,
      hexp_inv ε ⟨hε.1, (by linarith [hε.2] : ε < 2).trans two_lt_exp_one⟩]
  · rfl

/-- Regularity $C^2$ of $g_\varepsilon$ on $\mathbb{R}$ for $\alpha > 0$ and
$\varepsilon \in (0, 2/3)$. -/
theorem contDiff_gEps {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    ContDiff ℝ 2 (gEps α ε) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  rcases lt_or_ge y (ε / 2) with hlt | hge
  · refine contDiffAt_id.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with z hz using gEps_of_le hz.le
  · rcases lt_or_ge (3 / 2 * ε) y with hgt | hle
    · refine (contDiffAt_const (c := ε)).congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hgt] with z hz using gEps_of_ge hε.1 hz.le
    · let U := Set.Ioo (ε / 4) (7 / 4 * ε)
      have hyU : y ∈ U := ⟨by linarith [hε.1], by linarith [hε.1]⟩
      have hc2_phase : ContDiffOn ℝ 2 (gEpsPhase α ε) U := by
        rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl,
          contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        refine ⟨fun z _ ↦ (hasDerivAt_gEpsPhase hε z).differentiableAt.differentiableWithinAt,
          by simp, ?_⟩
        refine ContDiffOn.congr (f := fun z ↦ -(gEpsCutoff α ε z *
            ((α + 1) * (1 - Real.log z) ^ α / z))) ?_ fun z hz ↦ ?_
        · intro z hz
          have hz0 : 0 < z := by linarith [hε.1, hz.1]
          have h1log : 0 < 1 - Real.log z := by
            linarith [(Real.log_exp 1) ▸ Real.log_lt_log hz0
              ((by linarith [hε.2, hz.2] : z < 2).trans two_lt_exp_one)]
          have hc_pow : ContDiffAt ℝ 1 (fun w ↦ (1 - Real.log w) ^ α) z :=
            (contDiffAt_const.sub (Real.contDiffAt_log.mpr hz0.ne')).rpow_const_of_ne h1log.ne'
          exact (((contDiff_gEpsCutoff (n := 1) α ε).contDiffAt.mul
            ((contDiffAt_const.mul hc_pow).div contDiffAt_id hz0.ne')).neg).contDiffWithinAt
        · rw [(hasDerivAt_gEpsPhase hε z).deriv,
            gEpsSlope_eq_of_mem (by linarith [hε.1, hz.1]) (by linarith [hε.2, hz.2])]
      have hc_at : ContDiffAt ℝ 2 (fun z ↦ Real.exp (1 - (gEpsPhase α ε z) ^ (1 / (α + 1)))) y :=
        Real.contDiff_exp.contDiffAt.comp y (contDiffAt_const.sub
          ((hc2_phase.contDiffAt (Ioo_mem_nhds hyU.1 hyU.2)).rpow_const_of_ne
            (gEpsPhase_pos hα hε y).ne'))
      refine hc_at.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hyU.1 hyU.2] with z hz using gEps_eq_exp_on_mid hα hε hz

private lemma hasDerivAt_gEps_mid {α ε y : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hy : y ∈ Set.Ioo (ε / 4) (7 / 4 * ε)) :
    HasDerivAt (gEps α ε)
      (gEpsCutoff α ε y * (gEps α ε y / (1 - Real.log (gEps α ε y)) ^ α) *
        ((1 - Real.log y) ^ α / y)) y := by
  have hy0 : 0 < y := by linarith [hε.1, hy.1]
  have hQ_pos := gEpsPhase_pos hα hε y
  have hd_pow := (hasDerivAt_gEpsPhase hε y).rpow_const (p := 1 / (α + 1)) (Or.inl hQ_pos.ne')
  have hd_exp := (hd_pow.const_sub (1 : ℝ)).exp
  have hev : gEps α ε =ᶠ[𝓝 y] fun z ↦ Real.exp (1 - (gEpsPhase α ε z) ^ (1 / (α + 1))) := by
    filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz using gEps_eq_exp_on_mid hα hε hz
  refine (hd_exp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hg_eq := gEps_eq_exp_on_mid hα hε hy
  have h1log_g : 1 - Real.log (gEps α ε y) = (gEpsPhase α ε y) ^ (1 / (α + 1)) := by
    rw [hg_eq, Real.log_exp]; ring
  have hw_pos : 0 < 1 - Real.log (gEps α ε y) := by rw [h1log_g]; positivity
  have hα1 : α + 1 ≠ 0 := by linarith
  have hpow_eq : (gEpsPhase α ε y) ^ (1 / (α + 1) - 1) =
      ((1 - Real.log (gEps α ε y)) ^ α)⁻¹ := by
    rw [h1log_g, ← Real.rpow_mul hQ_pos.le, ← Real.rpow_neg hQ_pos.le]
    congr 1; field_simp [hα1]; ring
  change Real.exp (1 - gEpsPhase α ε y ^ (1 / (α + 1))) * _ = _
  rw [← hg_eq, hpow_eq, gEpsSlope_eq_of_mem (by linarith [hε.1, hy.1]) (by linarith [hε.2, hy.2])]
  field_simp [hw_pos.ne', hy0.ne', hα1]

/-- Pointwise comparison $g_\varepsilon(y) \le y$ for all $y \in \mathbb{R}$. -/
theorem gEps_le_self {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    gEps α ε y ≤ y := by
  rcases le_or_gt y (ε / 2) with hle | hgt
  · rw [gEps_of_le hle]
  · rcases le_or_gt (3 / 2 * ε) y with hge | hlt
    · rw [gEps_of_ge hε.1 hge]; linarith [hε.1]
    · have hyU : y ∈ Set.Ioo (ε / 4) (7 / 4 * ε) := ⟨by linarith [hε.1], by linarith [hε.1]⟩
      have hy0 : 0 < y := by linarith [hε.1]
      have h1log : 0 ≤ 1 - Real.log y := by
        linarith [(Real.log_exp 1) ▸ Real.log_lt_log hy0
          ((by linarith [hε.2] : y < 2).trans two_lt_exp_one)]
      have hQ := fLogPow_le_gEpsPhase hα hε hgt.le (by linarith [hε.1])
      have hpow : 1 - Real.log y ≤ (gEpsPhase α ε y) ^ (1 / (α + 1)) := by
        calc 1 - Real.log y = (fLogPow α y) ^ (1 / (α + 1)) := by
              rw [fLogPow, ← Real.rpow_mul h1log, mul_one_div_cancel (by linarith), Real.rpow_one]
          _ ≤ (gEpsPhase α ε y) ^ (1 / (α + 1)) :=
              Real.rpow_le_rpow (Real.rpow_nonneg h1log _) hQ (by positivity)
      rw [gEps_eq_exp_on_mid hα hε hyU]
      nth_rw 2 [← Real.exp_log hy0]
      exact Real.exp_le_exp.mpr (by linarith)

/-- Strict positivity $0 < g_\varepsilon(y)$ for $y > 0$. -/
theorem gEps_pos {α ε y : ℝ} (hε : 0 < ε) (hy : 0 < y) : 0 < gEps α ε y := by
  rw [gEps_def]
  split_ifs
  · exact hy
  · exact hε
  · exact Real.exp_pos _

/-- Nonnegativity $0 \le g_\varepsilon(y)$ for $y \ge 0$. -/
theorem gEps_nonneg {α ε y : ℝ} (hε : 0 < ε) (hy : 0 ≤ y) : 0 ≤ gEps α ε y := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · rw [gEps_of_le (by positivity)]
  · exact (gEps_pos hε hpos).le

/-- Nonnegativity $0 \le g_\varepsilon'(y)$ for all $y \in \mathbb{R}$. -/
theorem deriv_gEps_nonneg {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    0 ≤ deriv (gEps α ε) y := by
  rcases lt_or_ge y (ε / 2) with hlt | hge
  · have hd : HasDerivAt (gEps α ε) 1 y :=
      (hasDerivAt_id y).congr_of_eventuallyEq
        (by filter_upwards [gt_mem_nhds hlt] with z hz using gEps_of_le hz.le)
    rw [hd.deriv]; exact zero_le_one
  · rcases lt_or_ge (3 / 2 * ε) y with hgt | hle
    · have hd : HasDerivAt (gEps α ε) 0 y :=
        (hasDerivAt_const y ε).congr_of_eventuallyEq
          (by filter_upwards [lt_mem_nhds hgt] with z hz using gEps_of_ge hε.1 hz.le)
      rw [hd.deriv]
    · have hyU : y ∈ Set.Ioo (ε / 4) (7 / 4 * ε) := ⟨by linarith [hε.1], by linarith [hε.1]⟩
      rw [(hasDerivAt_gEps_mid hα hε hyU).deriv]
      have hy0 : 0 < y := by linarith [hε.1]
      have hg_pos := gEps_pos (α := α) hε.1 hy0
      have hg_lt1 : gEps α ε y < 1 := (gEps_le_self hα hε y).trans_lt (by linarith [hε.2])
      have h1g : 0 < 1 - Real.log (gEps α ε y) := by linarith [Real.log_neg hg_pos hg_lt1]
      have h1y : 0 < 1 - Real.log y := by
        linarith [Real.log_neg hy0 (by linarith [hε.2] : y < 1)]
      exact mul_nonneg (mul_nonneg (gEpsCutoff_mem_Icc hα hε y).1 (by positivity)) (by positivity)

/-- Monotonicity of $g_\varepsilon$ on $\mathbb{R}$. -/
theorem monotone_gEps {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    Monotone (gEps α ε) :=
  monotone_of_deriv_nonneg ((contDiff_gEps hα hε).differentiable (by norm_num))
    (deriv_gEps_nonneg hα hε)

/-- Upper range bound $g_\varepsilon(y) \le \varepsilon$ for all $y \in \mathbb{R}$. -/
theorem gEps_le_eps {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    gEps α ε y ≤ ε := by
  rcases le_or_gt y (3 / 2 * ε) with hle | hgt
  · exact (monotone_gEps hα hε hle).trans_eq (gEps_of_ge hε.1 le_rfl)
  · rw [gEps_of_ge hε.1 hgt.le]

/-- Nonlinear ODE comparison $g_\varepsilon'(y) \frac{y}{(1 - \ln y)^\alpha} \le
\frac{g_\varepsilon(y)}{(1 - \ln g_\varepsilon(y))^\alpha}$ for $y \in (0, 1)$. -/
theorem deriv_gEps_mul_le {α ε y : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hy : y ∈ Set.Ioo 0 1) :
    deriv (gEps α ε) y * (y / (1 - Real.log y) ^ α) ≤
      gEps α ε y / (1 - Real.log (gEps α ε y)) ^ α := by
  rcases lt_or_ge y (ε / 2) with hlt | hge
  · have hd : HasDerivAt (gEps α ε) 1 y :=
      (hasDerivAt_id y).congr_of_eventuallyEq
        (by filter_upwards [gt_mem_nhds hlt] with z hz using gEps_of_le hz.le)
    rw [hd.deriv, gEps_of_le hlt.le, one_mul]
  · rcases lt_or_ge (3 / 2 * ε) y with hgt | hle
    · have hd : HasDerivAt (gEps α ε) 0 y :=
        (hasDerivAt_const y ε).congr_of_eventuallyEq
          (by filter_upwards [lt_mem_nhds hgt] with z hz using gEps_of_ge hε.1 hz.le)
      have h1ε_pow : 0 < (1 - Real.log ε) ^ α :=
        Real.rpow_pos_of_pos (by linarith [Real.log_neg hε.1 (by linarith [hε.2] : ε < 1)]) _
      rw [hd.deriv, zero_mul, gEps_of_ge hε.1 hgt.le]
      exact div_nonneg hε.1.le h1ε_pow.le
    · have hyU : y ∈ Set.Ioo (ε / 4) (7 / 4 * ε) := ⟨by linarith [hε.1], by linarith [hε.1]⟩
      rw [(hasDerivAt_gEps_mid hα hε hyU).deriv]
      have h1y : 0 < (1 - Real.log y) ^ α :=
        Real.rpow_pos_of_pos (by linarith [Real.log_neg hy.1 hy.2]) _
      have hg_pos := gEps_pos (α := α) hε.1 hy.1
      have hg_lt1 : gEps α ε y < 1 := (gEps_le_self hα hε y).trans_lt hy.2
      have h1g : 0 < (1 - Real.log (gEps α ε y)) ^ α :=
        Real.rpow_pos_of_pos (by linarith [Real.log_neg hg_pos hg_lt1]) _
      have hcancel : ((1 - Real.log y) ^ α / y) * (y / (1 - Real.log y) ^ α) = 1 := by
        field_simp [hy.1.ne', h1y.ne']
      rw [mul_assoc, hcancel, mul_one]
      exact mul_le_of_le_one_left (div_nonneg hg_pos.le h1g.le) (gEpsCutoff_mem_Icc hα hε y).2

/-- Slope upper bound $g_\varepsilon'(y) \le 1$ for all $y \in \mathbb{R}$. -/
theorem deriv_gEps_le_one {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    deriv (gEps α ε) y ≤ 1 := by
  rcases lt_or_ge y (ε / 2) with hlt | hge
  · have hd : HasDerivAt (gEps α ε) 1 y :=
      (hasDerivAt_id y).congr_of_eventuallyEq
        (by filter_upwards [gt_mem_nhds hlt] with z hz using gEps_of_le hz.le)
    rw [hd.deriv]
  · rcases lt_or_ge (3 / 2 * ε) y with hgt | hle
    · have hd : HasDerivAt (gEps α ε) 0 y :=
        (hasDerivAt_const y ε).congr_of_eventuallyEq
          (by filter_upwards [lt_mem_nhds hgt] with z hz using gEps_of_ge hε.1 hz.le)
      rw [hd.deriv]; exact zero_le_one
    · have hy : y ∈ Set.Ioo 0 1 := ⟨by linarith [hε.1], by linarith [hε.2]⟩
      have hmul := deriv_gEps_mul_le hα hε hy
      have hg_pos := gEps_pos (α := α) hε.1 hy.1
      have hg_le := gEps_le_self hα hε y
      have h1y_pos : 0 < 1 - Real.log y := by linarith [Real.log_neg hy.1 hy.2]
      have h1y_pow : 0 < (1 - Real.log y) ^ α := Real.rpow_pos_of_pos h1y_pos _
      have h1y_le_1g : 1 - Real.log y ≤ 1 - Real.log (gEps α ε y) := by
        linarith [Real.log_le_log hg_pos hg_le]
      have hpow_le : (1 - Real.log y) ^ α ≤ (1 - Real.log (gEps α ε y)) ^ α :=
        Real.rpow_le_rpow h1y_pos.le h1y_le_1g hα.le
      have hfrac_le : gEps α ε y / (1 - Real.log (gEps α ε y)) ^ α ≤
          y / (1 - Real.log y) ^ α :=
        div_le_div₀ hy.1.le hg_le h1y_pow hpow_le
      have hfac_pos : 0 < y / (1 - Real.log y) ^ α := div_pos hy.1 h1y_pow
      exact le_of_mul_le_mul_right (hmul.trans (hfrac_le.trans_eq (one_mul _).symm)) hfac_pos

/-- Uniform lower bound $g_\varepsilon''(y) \ge -C_\varepsilon$ for all $y \in \mathbb{R}$. -/
theorem neg_cEps_le_deriv2_gEps {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) (y : ℝ) :
    -cEps α ε ≤ deriv (deriv (gEps α ε)) y := by
  by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
  · have hc2 := contDiff_gEps hα hε
    have hc_dd : Continuous (fun z ↦ |deriv (deriv (gEps α ε)) z|) :=
      continuous_abs.comp (hc2.continuous_iteratedDeriv 2 le_rfl |>.congr fun z ↦ by
        simp [iteratedDeriv_succ, iteratedDeriv_zero])
    have hbdd : BddAbove ((fun z ↦ |deriv (deriv (gEps α ε)) z|) '' Set.Icc 0 1) :=
      (isCompact_Icc.image hc_dd).bddAbove
    have habs : |deriv (deriv (gEps α ε)) y| ≤ cEps α ε := by
      rw [cEps_def]
      exact (le_csSup hbdd ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    linarith [neg_abs_le (deriv (deriv (gEps α ε)) y)]
  · rcases lt_or_ge y 0 with hlt0 | hge0
    · have hlt : y < ε / 2 := by linarith [hε.1]
      have hev1 : deriv (gEps α ε) =ᶠ[𝓝 y] fun _ ↦ (1 : ℝ) := by
        filter_upwards [gt_mem_nhds hlt] with z hz
        exact ((hasDerivAt_id z).congr_of_eventuallyEq
          (by filter_upwards [gt_mem_nhds hz] with w hw using gEps_of_le hw.le)).deriv
      rw [((hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev1).deriv]
      linarith [cEps_pos α ε]
    · have hgt1 : 1 < y := lt_of_not_ge fun hle1 ↦ hy ⟨hge0, hle1⟩
      have hgt : 3 / 2 * ε < y := by linarith [hε.2]
      have hev0 : deriv (gEps α ε) =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [lt_mem_nhds hgt] with z hz
        exact ((hasDerivAt_const z ε).congr_of_eventuallyEq
          (by filter_upwards [lt_mem_nhds hz] with w hw using gEps_of_ge hε.1 hw.le)).deriv
      rw [((hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev0).deriv]
      linarith [cEps_pos α ε]

/-- Existential formulation of Lemma `\ref{ge}` and `\eqref{nb}` for any $\alpha > 0$ and
$\varepsilon \in (0, 2/3)$. -/
theorem exists_cutoff_gEps {α ε : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    ∃ g : ℝ → ℝ, ∃ C > 0,
      ContDiff ℝ 2 g ∧
      Set.MapsTo g (Set.Icc 0 1) (Set.Icc 0 ε) ∧
      (∀ y ∈ Set.Icc 0 (ε / 2), g y = y) ∧
      (∀ y ∈ Set.Icc (3 / 2 * ε) 1, g y = ε) ∧
      ∀ y ∈ Set.Ioo 0 1,
        g y ≤ y ∧
        deriv g y * (y / (1 - Real.log y) ^ α) ≤ g y / (1 - Real.log (g y)) ^ α ∧
        0 ≤ deriv g y ∧
        deriv g y ≤ 1 ∧
        -C ≤ deriv (deriv g) y :=
  ⟨gEps α ε, cEps α ε, cEps_pos α ε, contDiff_gEps hα hε,
    fun y hy ↦ ⟨gEps_nonneg hε.1 hy.1, gEps_le_eps hα hε y⟩,
    fun _ hy ↦ gEps_of_le hy.2,
    fun _ hy ↦ gEps_of_ge hε.1 hy.1,
    fun y hy ↦ ⟨gEps_le_self hα hε y, deriv_gEps_mul_le hα hε hy, deriv_gEps_nonneg hα hε y,
      deriv_gEps_le_one hα hε y, neg_cEps_le_deriv2_gEps hα hε y⟩⟩

/-! ### Composite $C^2$ Subsolution $\Phi(t, x)$ (`\eqref{eslbPhit}`--`\eqref{Phixx}`) -/

/-- Composite $C^2$ subsolution $\Phi(t, x)$ equal to $\varepsilon$ for
$x < x_{\frac{3}{2}\varepsilon}(t)$ and $g_\varepsilon(\varphi(t, x))$ for
$x \ge x_{\frac{3}{2}\varepsilon}(t)$. -/
def subsolPhi (α r s p κ ε t x : ℝ) : ℝ :=
  if x < xLevel α r s p κ (3 / 2 * ε) t then ε
  else gEps α ε (phi α r s p κ t x)

theorem subsolPhi_def (α r s p κ ε t x : ℝ) :
    subsolPhi α r s p κ ε t x =
      if x < xLevel α r s p κ (3 / 2 * ε) t then ε
      else gEps α ε (phi α r s p κ t x) := by
  unfold subsolPhi; rfl

/-- Value $\Phi(t, x) = \varepsilon$ for $x < x_{\frac{3}{2}\varepsilon}(t)$. -/
@[simp, grind =]
theorem subsolPhi_of_lt {α r s p κ ε t x : ℝ} (hx : x < xLevel α r s p κ (3 / 2 * ε) t) :
    subsolPhi α r s p κ ε t x = ε := by
  rw [subsolPhi_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Value $\Phi(t, x) = g_\varepsilon(\varphi(t, x))$ for
$x \ge x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem subsolPhi_of_ge {α r s p κ ε t x : ℝ} (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    subsolPhi α r s p κ ε t x = gEps α ε (phi α r s p κ t x) := by
  rw [subsolPhi_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- Strict positivity $0 < \Phi(t, x)$ for $\varepsilon > 0$. -/
theorem subsolPhi_pos {α r s p κ ε t x : ℝ} (hε : 0 < ε) :
    0 < subsolPhi α r s p κ ε t x := by
  rw [subsolPhi_def]
  split_ifs
  · exact hε
  · exact gEps_pos hε (phi_pos α r s p κ t x)

/-- Global upper bound $\Phi(t, x) \le \varepsilon$. -/
theorem subsolPhi_le_eps {α r s p κ ε t x : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    subsolPhi α r s p κ ε t x ≤ ε := by
  rw [subsolPhi_def]
  split_ifs
  · exact le_rfl
  · exact gEps_le_eps hα hε _

/-- Comparison $\Phi(t, x) \le \varphi(t, x)$ for $x \ge x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem subsolPhi_le_phi {α r s p κ ε t x : ℝ} (hα : 0 < α) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    subsolPhi α r s p κ ε t x ≤ phi α r s p κ t x := by
  rw [subsolPhi_of_ge hx]; exact gEps_le_self hα hε _

private lemma three_half_eps_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (2 / 3)) :
    3 / 2 * ε ∈ Set.Ioo 0 (Real.exp 1) :=
  ⟨by linarith [hε.1], (by linarith [hε.2] : 3 / 2 * ε < 1).trans
    (Real.one_lt_exp_iff.mpr zero_lt_one)⟩

private lemma subsolPhi_eq_comp_of_gt_xLevel_exp_one {α r s p κ ε t x : ℝ} (hα : 0 < α)
    (hr : 0 < r) (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : t0 α r ≤ t)
    (hx : xLevel α r s p κ (Real.exp 1) t < x) :
    subsolPhi α r s p κ ε t x = gEps α ε (phi α r s p κ t x) := by
  rcases lt_or_ge x (xLevel α r s p κ (3 / 2 * ε) t) with hlt | hge
  · rw [subsolPhi_of_lt hlt]
    have h32 := three_half_eps_mem_Ioo hε
    have hphi_gt : 3 / 2 * ε < phi α r s p κ t x := by
      rw [← phi_xLevel hα hr hs hp hκ0 hκ ⟨h32.1, h32.2.le⟩ ht]
      exact strictAntiOn_phi hα hr hs hp hκ0 hκ ht hx.le (hx.trans hlt).le hlt
    exact (gEps_of_ge hε.1 hphi_gt.le).symm
  · exact subsolPhi_of_ge hge

/-- Global $C^2$ spatial regularity of $x \mapsto \Phi(t, x)$ on $\mathbb{R}$ for
$t \ge \tilde t$. -/
theorem contDiff_subsolPhi_x {α r s p κ ε t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) :
    ContDiff ℝ 2 (subsolPhi α r s p κ ε t) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  rw [contDiff_iff_contDiffAt]
  intro x
  rcases lt_or_ge x (xLevel α r s p κ (3 / 2 * ε) t) with hlt | hge
  · refine (contDiffAt_const (c := ε)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with y hy using subsolPhi_of_lt hy
  · have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
      (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hge
    have hc : ContDiffAt ℝ 2 (fun y ↦ gEps α ε (phi α r s p κ t y)) x :=
      (contDiff_gEps hα hε).contDiffAt.comp x (contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hxe)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hxe] with y hy
    exact subsolPhi_eq_comp_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ hε ht0 hy

/-- Zero time derivative $\partial_t \Phi(t, x) = 0$ for $t \ge \tilde t$ and
$x < x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem hasDerivAt_subsolPhi_t_of_lt {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : x < xLevel α r s p κ (3 / 2 * ε) t) :
    HasDerivAt (fun τ ↦ subsolPhi α r s p κ ε τ x) 0 t := by
  have ht0_lt : t0 α r < t := (t0_lt_tTilde s p hα hr).trans_le ht
  have ht_pos : 0 < t := (t0_pos hα hr).trans ht0_lt
  have h32 := three_half_eps_mem_Ioo hε
  have h32c : 3 / 2 * ε ∈ Set.Ioc 0 (Real.exp 1) := ⟨h32.1, h32.2.le⟩
  refine (hasDerivAt_const t ε).congr_of_eventuallyEq ?_
  rcases lt_or_ge x (Y0 α r s t) with hxY_lt | hxY_ge
  · have hevY : ∀ᶠ τ in 𝓝 t, x < Y0 α r s τ :=
      (continuous_Y0 r s hα).continuousAt.eventually (lt_mem_nhds hxY_lt)
    filter_upwards [hevY, lt_mem_nhds ht0_lt] with τ hτY hτ0
    exact subsolPhi_of_lt (hτY.trans (Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c hτ0.le))
  · have hL_lt : phiLog α r s p κ t x < (1 - Real.log (3 / 2 * ε)) ^ (α + 1) := by
      rw [← phiLog_xLevel hα hr hs hp hκ0 hκ h32c ht0_lt.le]
      exact strictMonoOn_phiLog hα hr hs hp hκ0 hκ ht0_lt.le hxY_ge
        (Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c ht0_lt.le).le hx
    have hevL : ∀ᶠ τ in 𝓝 t, phiLog α r s p κ τ x < (1 - Real.log (3 / 2 * ε)) ^ (α + 1) :=
      (continuousAt_phiLog_t (s := s) (p := p) (κ := κ) (x := x) hα hr ht_pos).eventually
        (gt_mem_nhds hL_lt)
    filter_upwards [hevL, lt_mem_nhds ht0_lt] with τ hτL hτ0
    rcases le_or_gt x (Y0 α r s τ) with hleY | hgtY
    · exact subsolPhi_of_lt (hleY.trans_lt (Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c hτ0.le))
    · rw [← phiLog_xLevel hα hr hs hp hκ0 hκ h32c hτ0.le] at hτL
      exact subsolPhi_of_lt ((strictMonoOn_phiLog hα hr hs hp hκ0 hκ hτ0.le).lt_iff_lt
        hgtY.le (Y0_lt_xLevel hα hr hs hp hκ0 hκ h32c hτ0.le).le |>.mp hτL)

/-- Time derivative of $\Phi(\cdot, x)$ at $(t, x)$ for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$ (`\eqref{eslbPhit}`). -/
theorem hasDerivAt_subsolPhi_t_of_ge {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    HasDerivAt (fun τ ↦ subsolPhi α r s p κ ε τ x)
      (deriv (gEps α ε) (phi α r s p κ t x) *
        (phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
          (r - r * deriv (fun τ ↦ hFun α r s p κ τ x) t)) t := by
  have ht0_lt : t0 α r < t := (t0_lt_tTilde s p hα hr).trans_le ht
  have ht_pos : 0 < t := (t0_pos hα hr).trans ht0_lt
  have h32 := three_half_eps_mem_Ioo hε
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h32 ht0_lt.le).trans_le hx
  have hxY_lt : Y0 α r s t < x :=
    (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ ht0_lt.le).trans hxe
  have hL_pos := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0_lt.le hxe
  have hevY : ∀ᶠ τ in 𝓝 t, Y0 α r s τ < x :=
    (continuous_Y0 r s hα).continuousAt.eventually (gt_mem_nhds hxY_lt)
  have hevL : ∀ᶠ τ in 𝓝 t, 0 < phiLog α r s p κ τ x :=
    (continuousAt_phiLog_t (s := s) (p := p) (κ := κ) (x := x) hα hr ht_pos).eventually
      (lt_mem_nhds hL_pos)
  have hev : (fun τ ↦ subsolPhi α r s p κ ε τ x) =ᶠ[𝓝 t]
      fun τ ↦ gEps α ε (phi α r s p κ τ x) := by
    filter_upwards [hevY, hevL, lt_mem_nhds ht0_lt] with τ hτY hτL hτ0
    have hτ_xe : xLevel α r s p κ (Real.exp 1) τ < x := by
      have h0 : phiLog α r s p κ τ (xLevel α r s p κ (Real.exp 1) τ) = 0 := by
        rw [phiLog_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ hτ0.le, Real.log_exp,
          sub_self, Real.zero_rpow (by linarith)]
      rw [← h0] at hτL
      exact (strictMonoOn_phiLog hα hr hs hp hκ0 hκ hτ0.le).lt_iff_lt
        (Y0_lt_xLevel hα hr hs hp hκ0 hκ ⟨Real.exp_pos 1, le_rfl⟩ hτ0.le).le hτY.le |>.mp hτL
    exact subsolPhi_eq_comp_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ hε hτ0.le hτ_xe
  have hd_g : HasDerivAt (gEps α ε) (deriv (gEps α ε) (phi α r s p κ t x))
      (phi α r s p κ t x) :=
    ((contDiff_gEps hα hε).differentiable (by norm_num) _).hasDerivAt
  refine ((hd_g.comp t (hasDerivAt_phi_t hα hr ht_pos hL_pos)).congr_of_eventuallyEq
    hev).congr_deriv ?_
  ring

/-- Time-derivative identity `\eqref{eslbPhit}` for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem deriv_subsolPhi_t_eq {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t =
      deriv (gEps α ε) (phi α r s p κ t x) *
        (phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
          (r - r * deriv (fun τ ↦ hFun α r s p κ τ x) t) :=
  (hasDerivAt_subsolPhi_t_of_ge hα hr hs hp hκ0 hκ hε ht hx).deriv

/-- Upper bound $\partial_t \Phi \le \frac{r \varphi}{(1 - \ln \varphi)^\alpha}
(1 - \tilde\gamma_1 \kappa \varphi^p)$ for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$ (`\eqref{eslbPhit}`). -/
theorem deriv_subsolPhi_t_le_phi {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t ≤
      (r * phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
        (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hx
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hxe
  have h_prod : deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t =
      deriv (gEps α ε) (phi α r s p κ t x) * deriv (fun τ ↦ phi α r s p κ τ x) t := by
    rw [deriv_subsolPhi_t_eq hα hr hs hp hκ0 hκ hε ht hx, (hasDerivAt_phi_t hα hr ht_pos hL).deriv]
    ring
  rw [h_prod]
  exact (mul_le_of_le_one_left (deriv_phi_t_pos hα hr hs hp hκ0 hκ ht hxe).le
    (deriv_gEps_le_one hα hε _)).trans (deriv_phi_t_le hα hr hs hp hκ0 hκ ht0 hxe)

/-- Upper bound $\partial_t \Phi \le \frac{r \Phi}{(1 - \ln \Phi)^\alpha}
(1 - \tilde\gamma_1 \kappa \varphi^p)$ for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$ (combining `\eqref{nb}` and `\eqref{eslbPhit}`). -/
theorem deriv_subsolPhi_t_le_subsolPhi {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r)
    (hs : 0 < s) (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p)
    (hε : ε ∈ Set.Ioo 0 (2 / 3)) (ht : tTilde α r s p ≤ t)
    (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t ≤
      (r * subsolPhi α r s p κ ε t x / (1 - Real.log (subsolPhi α r s p κ ε t x)) ^ α) *
        (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have ht_pos : 0 < t := (tTilde_pos s p hα hr).trans_le ht
  have h32 := three_half_eps_mem_Ioo hε
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h32 ht0).trans_le hx
  have hL := phiLog_pos_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ ht0 hxe
  have hφ_pos := phi_pos α r s p κ t x
  have hφ_le : phi α r s p κ t x ≤ 3 / 2 * ε := by
    rw [← phi_xLevel hα hr hs hp hκ0 hκ ⟨h32.1, h32.2.le⟩ ht0]
    exact (strictAntiOn_phi hα hr hs hp hκ0 hκ ht0).antitoneOn
      (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h32 ht0).le hxe.le hx
  have hφ_Ioo : phi α r s p κ t x ∈ Set.Ioo 0 1 := ⟨hφ_pos, by linarith [hε.2]⟩
  have h_dt_pos := deriv_phi_t_pos hα hr hs hp hκ0 hκ ht hxe
  have h_dt_le := deriv_phi_t_le hα hr hs hp hκ0 hκ ht0 hxe
  have h1φ_pos : 0 < (1 - Real.log (phi α r s p κ t x)) ^ α :=
    Real.rpow_pos_of_pos (by linarith [Real.log_neg hφ_Ioo.1 hφ_Ioo.2]) _
  have h_br_pos : 0 < 1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p :=
    pos_of_mul_pos_right (h_dt_pos.trans_le h_dt_le) (by positivity)
  have h_prod : deriv (fun τ ↦ subsolPhi α r s p κ ε τ x) t =
      deriv (gEps α ε) (phi α r s p κ t x) * deriv (fun τ ↦ phi α r s p κ τ x) t := by
    rw [deriv_subsolPhi_t_eq hα hr hs hp hκ0 hκ hε ht hx, (hasDerivAt_phi_t hα hr ht_pos hL).deriv]
    ring
  rw [h_prod, subsolPhi_of_ge hx]
  calc deriv (gEps α ε) (phi α r s p κ t x) * deriv (fun τ ↦ phi α r s p κ τ x) t
      ≤ deriv (gEps α ε) (phi α r s p κ t x) *
          ((r * phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α) *
            (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p)) :=
        mul_le_mul_of_nonneg_left h_dt_le (deriv_gEps_nonneg hα hε _)
    _ = r * (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p) *
          (deriv (gEps α ε) (phi α r s p κ t x) *
            (phi α r s p κ t x / (1 - Real.log (phi α r s p κ t x)) ^ α)) := by ring
    _ ≤ r * (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p) *
          (gEps α ε (phi α r s p κ t x) /
            (1 - Real.log (gEps α ε (phi α r s p κ t x))) ^ α) :=
        mul_le_mul_of_nonneg_left (deriv_gEps_mul_le hα hε hφ_Ioo) (by positivity)
    _ = (r * gEps α ε (phi α r s p κ t x) /
          (1 - Real.log (gEps α ε (phi α r s p κ t x))) ^ α) *
            (1 - tildeGamma1 α r p * κ * (phi α r s p κ t x) ^ p) := by ring

/-- Spatial-derivative identity `\eqref{Phix}` for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem deriv_subsolPhi_x_eq {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    deriv (subsolPhi α r s p κ ε t) x =
      deriv (gEps α ε) (phi α r s p κ t x) * deriv (phi α r s p κ t) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hx
  have hd_g :=
    ((contDiff_gEps hα hε).differentiable (by norm_num) (phi α r s p κ t x)).hasDerivAt
  have hd_φ := ((contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hxe).differentiableAt
    (by norm_num)).hasDerivAt
  have hev : subsolPhi α r s p κ ε t =ᶠ[𝓝 x] fun y ↦ gEps α ε (phi α r s p κ t y) := by
    filter_upwards [lt_mem_nhds hxe] with y hy
    exact subsolPhi_eq_comp_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ hε ht0 hy
  exact ((hd_g.comp x hd_φ).congr_of_eventuallyEq hev).deriv

/-- Spatial-derivative lower bound $\partial_x \Phi(t, x) \ge \partial_x \varphi(t, x)$ for
$t \ge \tilde t$ and $x \ge x_{\frac{3}{2}\varepsilon}(t)$ (`\eqref{Phix}`). -/
theorem deriv_subsolPhi_x_ge {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    deriv (phi α r s p κ t) x ≤ deriv (subsolPhi α r s p κ ε t) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hx
  rw [deriv_subsolPhi_x_eq hα hr hs hp hκ0 hκ hε ht hx]
  nlinarith [deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 hxe,
    deriv_gEps_le_one hα hε (phi α r s p κ t x)]

/-- Zero spatial derivative $\partial_x \Phi(t, x) = 0$ for
$x < x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem deriv_subsolPhi_x_of_lt {α r s p κ ε t x : ℝ}
    (hx : x < xLevel α r s p κ (3 / 2 * ε) t) :
    deriv (subsolPhi α r s p κ ε t) x = 0 :=
  ((hasDerivAt_const x ε).congr_of_eventuallyEq
    (by filter_upwards [gt_mem_nhds hx] with y hy using subsolPhi_of_lt hy)).deriv

/-- Spatial antitonicity of $x \mapsto \Phi(t, x)$ on $\mathbb{R}$ for $t \ge \tilde t$. -/
theorem antitone_subsolPhi_x {α r s p κ ε t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) :
    Antitone (subsolPhi α r s p κ ε t) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  refine antitone_of_deriv_nonpos
    ((contDiff_subsolPhi_x hα hr hs hp hκ0 hκ hε ht).differentiable (by norm_num)) fun x ↦ ?_
  rcases lt_or_ge x (xLevel α r s p κ (3 / 2 * ε) t) with hlt | hge
  · rw [deriv_subsolPhi_x_of_lt hlt]
  · rw [deriv_subsolPhi_x_eq hα hr hs hp hκ0 hκ hε ht hge]
    have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
      (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hge
    exact mul_nonpos_of_nonneg_of_nonpos (deriv_gEps_nonneg hα hε _)
      (deriv_phi_x_neg hα hr hs hp hκ0 hκ ht0 hxe).le

/-- Tail identity $\Phi(t, x) = \varphi(t, x)$ for $t \ge \tilde t$ and
$x \ge x_{\varepsilon / 2}(t)$. -/
theorem subsolPhi_eq_phi_of_ge {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (ε / 2) t ≤ x) :
    subsolPhi α r s p κ ε t x = phi α r s p κ t x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have h32 := three_half_eps_mem_Ioo hε
  have h12 : ε / 2 ∈ Set.Ioo 0 (Real.exp 1) :=
    ⟨by linarith [hε.1], (by linarith [hε.2] : ε / 2 < 1).trans
      (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hx32 : xLevel α r s p κ (3 / 2 * ε) t < xLevel α r s p κ (ε / 2) t :=
    strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht0 ⟨h12.1, h12.2.le⟩ ⟨h32.1, h32.2.le⟩
      (by linarith [hε.1])
  have hxe := xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h12 ht0
  have hφ_le : phi α r s p κ t x ≤ ε / 2 := by
    rw [← phi_xLevel hα hr hs hp hκ0 hκ ⟨h12.1, h12.2.le⟩ ht0]
    exact (strictAntiOn_phi hα hr hs hp hκ0 hκ ht0).antitoneOn hxe.le (hxe.trans_le hx).le hx
  rw [subsolPhi_of_ge (hx32.le.trans hx), gEps_of_le hφ_le]

/-- Convexity of $x \mapsto \Phi(t, x)$ on $[x_\Lambda(t), \infty)$ for any
$\Lambda \in (0, \varepsilon / 2]$ and $t \ge \tilde t$. -/
theorem convexOn_subsolPhi_Ici {α r s p κ ε Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hΛ : Λ ∈ Set.Ioc 0 (ε / 2)) (ht : tTilde α r s p ≤ t) :
    ConvexOn ℝ (Set.Ici (xLevel α r s p κ Λ t)) (subsolPhi α r s p κ ε t) := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have h12 : ε / 2 ∈ Set.Ioo 0 (Real.exp 1) :=
    ⟨by linarith [hε.1], (by linarith [hε.2] : ε / 2 < 1).trans
      (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hΛe : Λ ∈ Set.Ioo 0 (Real.exp 1) := ⟨hΛ.1, hΛ.2.trans_lt h12.2⟩
  have hx12 : xLevel α r s p κ (ε / 2) t ≤ xLevel α r s p κ Λ t :=
    (strictAntiOn_xLevel hα hr hs hp hκ0 hκ ht0).antitoneOn ⟨hΛe.1, hΛe.2.le⟩ ⟨h12.1, h12.2.le⟩
      hΛ.2
  exact (convexOn_phi_Ici hα hr hs hp hκ0 hκ hΛe ht).congr fun x hx ↦
    (subsolPhi_eq_phi_of_ge hα hr hs hp hκ0 hκ hε ht (hx12.trans hx)).symm

/-- Convexity of $x \mapsto \Phi(t, x)$ on $(x_\Lambda(t), \infty)$ for any
$\Lambda \in (0, \varepsilon / 2]$ and $t \ge \tilde t$. -/
theorem convexOn_subsolPhi_Ioi {α r s p κ ε Λ t : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (hΛ : Λ ∈ Set.Ioc 0 (ε / 2)) (ht : tTilde α r s p ≤ t) :
    ConvexOn ℝ (Set.Ioi (xLevel α r s p κ Λ t)) (subsolPhi α r s p κ ε t) :=
  (convexOn_subsolPhi_Ici hα hr hs hp hκ0 hκ hε hΛ ht).subset Set.Ioi_subset_Ici_self (convex_Ioi _)

/-- Second spatial-derivative identity `\eqref{Phixx}` for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem deriv2_subsolPhi_x_eq {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    deriv (deriv (subsolPhi α r s p κ ε t)) x =
      deriv (deriv (gEps α ε)) (phi α r s p κ t x) * (deriv (phi α r s p κ t) x) ^ 2 +
        deriv (gEps α ε) (phi α r s p κ t x) * deriv (deriv (phi α r s p κ t)) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hx
  have hc2_g := contDiff_gEps hα hε
  have hc1_dg : ContDiff ℝ 1 (deriv (gEps α ε)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) (gEps α ε) from hc2_g)).2.2
  have hc2_φ : ContDiffOn ℝ 2 (phi α r s p κ t) (Set.Ioi (xLevel α r s p κ (Real.exp 1) t)) :=
    fun y hy ↦ (contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hy).contDiffWithinAt
  have hd_g' : HasDerivAt (deriv (gEps α ε)) (deriv (deriv (gEps α ε)) (phi α r s p κ t x))
      (phi α r s p κ t x) :=
    (hc1_dg.differentiable one_ne_zero (phi α r s p κ t x)).hasDerivAt
  have hd_φ : HasDerivAt (phi α r s p κ t) (deriv (phi α r s p κ t) x) x :=
    ((contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hxe).differentiableAt (by norm_num)).hasDerivAt
  have hd_dφ : HasDerivAt (deriv (phi α r s p κ t)) (deriv (deriv (phi α r s p κ t)) x) x :=
    (((hc2_φ.deriv_of_isOpen isOpen_Ioi (m := 1) (by norm_num)).contDiffAt
      (Ioi_mem_nhds hxe)).differentiableAt (by norm_num)).hasDerivAt
  have hev_d : deriv (subsolPhi α r s p κ ε t) =ᶠ[𝓝 x]
      fun y ↦ deriv (gEps α ε) (phi α r s p κ t y) * deriv (phi α r s p κ t) y := by
    filter_upwards [lt_mem_nhds hxe] with y hy
    have hd_gy := (hc2_g.differentiable (by norm_num) (phi α r s p κ t y)).hasDerivAt
    have hd_φy := ((contDiffAt_phi_x hα hr hs hp hκ0 hκ ht0 hy).differentiableAt
      (by norm_num)).hasDerivAt
    have hev_y : subsolPhi α r s p κ ε t =ᶠ[𝓝 y] fun z ↦ gEps α ε (phi α r s p κ t z) := by
      filter_upwards [lt_mem_nhds hy] with z hz
      exact subsolPhi_eq_comp_of_gt_xLevel_exp_one hα hr hs hp hκ0 hκ hε ht0 hz
    exact ((hd_gy.comp y hd_φy).congr_of_eventuallyEq hev_y).deriv
  refine (((hd_g'.comp x hd_φ).fun_mul hd_dφ).congr_of_eventuallyEq hev_d).deriv.trans ?_
  simp only [Function.comp_apply]; ring

/-- Zero second spatial derivative $\partial_{xx} \Phi(t, x) = 0$ for
$x < x_{\frac{3}{2}\varepsilon}(t)$. -/
theorem deriv2_subsolPhi_x_of_lt {α r s p κ ε t x : ℝ}
    (hx : x < xLevel α r s p κ (3 / 2 * ε) t) :
    deriv (deriv (subsolPhi α r s p κ ε t)) x = 0 := by
  have hev : deriv (subsolPhi α r s p κ ε t) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [gt_mem_nhds hx] with y hy using deriv_subsolPhi_x_of_lt hy
  exact ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv

/-- Second spatial-derivative lower bound $\partial_{xx} \Phi(t, x) \ge
-C_\varepsilon (\partial_x \varphi(t, x))^2$ for $t \ge \tilde t$ and
$x \ge x_{\frac{3}{2}\varepsilon}(t)$ (`\eqref{Phixx}`). -/
theorem deriv2_subsolPhi_x_ge {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (3 / 2 * ε) t ≤ x) :
    -cEps α ε * (deriv (phi α r s p κ t) x) ^ 2 ≤
      deriv (deriv (subsolPhi α r s p κ ε t)) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ (three_half_eps_mem_Ioo hε) ht0).trans_le hx
  rw [deriv2_subsolPhi_x_eq hα hr hs hp hκ0 hκ hε ht hx]
  have h1 := mul_le_mul_of_nonneg_right (neg_cEps_le_deriv2_gEps hα hε (phi α r s p κ t x))
    (sq_nonneg (deriv (phi α r s p κ t) x))
  have h2 := mul_nonneg (deriv_gEps_nonneg hα hε (phi α r s p κ t x))
    (deriv2_phi_x_nonneg hα hr hs hp hκ0 hκ ht hxe)
  linarith

/-- Nonnegativity $\partial_{xx} \Phi(t, x) \ge 0$ on the tail $(x_{\varepsilon / 2}(t), \infty)$
for $t \ge \tilde t$. -/
theorem deriv2_subsolPhi_x_nonneg {α r s p κ ε t x : ℝ} (hα : 0 < α) (hr : 0 < r) (hs : 0 < s)
    (hp : 0 < p) (hκ0 : 0 < κ) (hκ : κ ≤ kappa0 α r s p) (hε : ε ∈ Set.Ioo 0 (2 / 3))
    (ht : tTilde α r s p ≤ t) (hx : xLevel α r s p κ (ε / 2) t < x) :
    0 ≤ deriv (deriv (subsolPhi α r s p κ ε t)) x := by
  have ht0 := (t0_le_tTilde s p hα hr).trans ht
  have h12 : ε / 2 ∈ Set.Ioo 0 (Real.exp 1) :=
    ⟨by linarith [hε.1], (by linarith [hε.2] : ε / 2 < 1).trans
      (Real.one_lt_exp_iff.mpr zero_lt_one)⟩
  have hxe : xLevel α r s p κ (Real.exp 1) t < x :=
    (xLevel_exp_one_lt_xLevel hα hr hs hp hκ0 hκ h12 ht0).trans hx
  have hev : subsolPhi α r s p κ ε t =ᶠ[𝓝 x] phi α r s p κ t := by
    filter_upwards [lt_mem_nhds hx] with y hy
    exact subsolPhi_eq_phi_of_ge hα hr hs hp hκ0 hκ hε ht hy.le
  have hev_d : deriv (subsolPhi α r s p κ ε t) =ᶠ[𝓝 x] deriv (phi α r s p κ t) := hev.deriv
  rw [hev_d.deriv_eq]
  exact deriv2_phi_x_nonneg hα hr hs hp hκ0 hκ ht hxe

end Papers.arxiv_2412_06505.ExpLower

end
