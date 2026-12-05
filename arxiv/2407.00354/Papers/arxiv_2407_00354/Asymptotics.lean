module

public import Papers.arxiv_2407_00354.Defs
import Papers.arxiv_2407_00354.WellPosedness
import Papers.arxiv_2407_00354.Lyapunov
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-Time Selection Asymptotics and Dirac Concentration (`arXiv:2407.00354`)

Establishes the asymptotic selection principle (`\label{th1}`, `\label{0519}`, `\label{05191}`)
and boundary concentration (`\label{th2}`) for the nonlocal phenotype-structured Cauchy problem of
Shen Bian and Jiale Bu, *On selection dynamics for a nonlocal phenotype-structured model*
(`main.tex`, `arXiv:2407.00354`).

## Main declarations

- `Papers.arxiv_2407_00354.asymptoticBehaviour`: main selection principle under `\label{assume1}`–
  `\label{assume5}` and positive quadratic roots, using `(densityMeasure u₀).support` as the
  sharp measure-theoretic support domain: uniform mass bounds, `totalMass u t → \bar{ρ}`, weak
  Borel convergence `solFiniteMeasure hu t → scaledDiracFiniteMeasure \bar{ρ} \bar{x}`, and
  pointwise decay away from `\bar{x}` on `(densityMeasure u₀).support`.
- `Papers.arxiv_2407_00354.asymptoticBehaviour_of_open_pos_closure`: open-positivity specialization
  where `\bar{x}` is the unique maximizer of `b / d` on `closure {x | 0 < u₀ x}`, including
  pointwise decay for every `x ≠ \bar{x}`.
- `Papers.arxiv_2407_00354.boundary_concentration`: boundary peak specialization (`\bar{x} ∈ ∂Ω`),
  establishing weak convergence to `\bar{ρ} δ_{\bar{x}}`, `Ω ∩ B(\bar{x}, δ)` mass saturation,
  and pointwise extinction for all `x ≠ \bar{x}`.
- `Papers.arxiv_2407_00354.blowup_near_peak`: infinite-time `L^\infty` blowup inside every punctured
  neighborhood `B(\bar{x}, δ) \ {\bar{x}}` whenever `u(t) ⇀ \bar{ρ} δ_{\bar{x}}` (`\bar{ρ} > 0`).
- `not_tendstoUniformlyOn_of_dirac_concentration`: failure of uniform convergence
  on any set containing a punctured neighborhood of `\bar{x}` where `u(t, x) → 0`.
- `boundary_blowup`: when `Ω` is open and `\bar{x} ∈ ∂Ω`, combines everywhere
  pointwise extinction `u(t, x) → 0` for all `x ∈ ℝ` with infinite-time blowup inside
  `Ω ∩ B(\bar{x}, δ)` and failure of uniform convergence off `{\bar{x}}`.

## Source correspondence

`main.tex` (Abstract line 120, Section 1 line 142, Section 2):
- `\label{th1}`, `\label{0519}`, `\label{05191}` (lines 198–216, Steps 4–6 lines 312–345):
  `Papers.arxiv_2407_00354.asymptoticBehaviour`,
  `Papers.arxiv_2407_00354.asymptoticBehaviour_of_open_pos_closure`,
  `Papers.arxiv_2407_00354.blowup_near_peak`,
  `Papers.arxiv_2407_00354.not_tendstoUniformlyOn_of_dirac_concentration`.
- `\label{th2}`, Abstract, and Item (iii) (lines 120, 142, 347–349):
  `Papers.arxiv_2407_00354.boundary_concentration`, `Papers.arxiv_2407_00354.boundary_blowup`.
-/

@[expose] public section

open BoundedContinuousFunction Filter MeasureTheory Set
open scoped intervalIntegral Topology

namespace Papers.arxiv_2407_00354

/-! ### 1. Peak Identification, Tail Escape, Weak Dirac Limit, and Pointwise Extinction -/

section PeakAndDiracLimit

private lemma ball_integral_pos_of_mass_le {b d : ℝ → ℝ} {b_M d_M ρ_M barX r t₀ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_abs : ∀ x, |b x| ≤ b_M) (hd_abs : ∀ x, |d x| ≤ d_M) (hd0 : 0 ≤ d_M)
    (h_barX : barX ∈ (densityMeasure u₀).support) (hr_pos : 0 < r)
    (ht₀_nn : 0 ≤ t₀) (hρ_bnd : ∀ s ∈ Icc 0 t₀, totalMass u s ≤ ρ_M) :
    0 < ∫ x in Metric.ball barX r, u t₀ x := by
  have hu0_ball : 0 < ∫ x in Metric.ball barX r, u₀ x :=
    setIntegral_pos_of_mem_support_densityMeasure hu.nonneg_initial hu.integrable_initial
      h_barX Metric.isOpen_ball (Metric.mem_ball_self hr_pos)
  have hpt : ∀ x, u₀ x * Real.exp (-(b_M + d_M * ρ_M) * t₀) ≤ u t₀ x := fun x ↦ by
    rw [semiExplicit_formula zero_le_one hu t₀ ht₀_nn x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hu.nonneg_initial x)
    have hsub : uIcc 0 t₀ ⊆ Ici 0 := by rw [uIcc_of_le ht₀_nn]; exact Icc_subset_Ici_self
    have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
    have hg_cont : ContinuousOn (fun s ↦ fitness b d 1 x (totalMass u s)) (Ici 0) := by
      have heq : (fun s ↦ fitness b d 1 x (totalMass u s)) =
          fun s ↦ b x / (1 + 1 * totalMass u s) - d x * totalMass u s :=
        funext fun s ↦ fitness_def b d 1 x (totalMass u s)
      rw [heq]
      exact (continuousOn_const.div (continuousOn_const.add
        (continuousOn_const.mul hρ_cont)) fun s hs ↦ by
          dsimp; nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp hs))]).sub
        (continuousOn_const.mul hρ_cont)
    have hint : ∫ _ in (0 : ℝ)..t₀, -(b_M + d_M * ρ_M) ≤
        ∫ s in 0..t₀, fitness b d 1 x (totalMass u s) := by
      refine intervalIntegral.integral_mono_on ht₀_nn intervalIntegrable_const
        (hg_cont.mono hsub).intervalIntegrable fun s hs ↦ ?_
      have habs := abs_fitness_le_of_bounds (d_M := d_M) zero_le_one
        (totalMass_nonneg (hu.nonneg hs.1)) (hb_abs x) (hd_abs x)
      have hbnd := habs.trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hρ_bnd s hs) hd0))
      linarith [(abs_le.mp hbnd).1]
    rwa [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_comm t₀ (-(b_M + d_M * ρ_M))] at hint
  have hmono := setIntegral_mono_on (hu.integrable_initial.mul_const _).integrableOn
    (hu.integrable ht₀_nn).integrableOn
    (Metric.isOpen_ball (x := barX) (ε := r)).measurableSet fun x _ ↦ hpt x
  rw [integral_mul_const] at hmono
  exact (mul_pos hu0_ball (Real.exp_pos _)).trans_le hmono

private lemma limit_eq_barRho {b d : ℝ → ℝ}
    {b_m b_M d_m d_M barX barRho ρ_m ρ_M ρ_star : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (h_barX : barX ∈ (densityMeasure u₀).support)
    (h_max : ∀ x ∈ (densityMeasure u₀).support, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho_pos : 0 < barRho) (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (hρ_m_pos : 0 < ρ_m) (hρ_bnd : ∀ t ≥ 0, ρ_m ≤ totalMass u t ∧ totalMass u t ≤ ρ_M)
    (hρ_mem : ρ_star ∈ Icc ρ_m ρ_M) (hρ_tend : Tendsto (totalMass u) atTop (𝓝 ρ_star))
    (h_star_zero : Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ ρ_star| * u t x)
      atTop (𝓝 0)) :
    ρ_star = barRho := by
  obtain ⟨hb_abs, _, hd_nn, _, hdM_le, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  have hρ_star_pos : 0 < ρ_star := hρ_m_pos.trans_le hρ_mem.1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hfit_barX_pos : 0 < fitness b d 1 barX ρ_star := by
      have hid := one_add_mul_fitness_unit (d := d) (b := b)
        (hdm.trans (hd_lower barX)).ne' (by linarith : 1 + ρ_star ≠ 0)
      have hdiff : 0 < b barX / d barX - (ρ_star ^ 2 + ρ_star) := by
        rw [← h_rho]; nlinarith [hρ_star_pos, hlt]
      have hpos := mul_pos (hdm.trans (hd_lower barX)) hdiff
      rw [← hid] at hpos
      exact (mul_pos_iff.mp hpos).elim (fun h ↦ h.2) fun h ↦ False.elim (by linarith)
    set η := fitness b d 1 barX ρ_star / 2
    have hη_pos : 0 < η := half_pos hfit_barX_pos
    have hfit_cont_x : Continuous (fun x ↦ fitness b d 1 x ρ_star) := by
      have heq : (fun x ↦ fitness b d 1 x ρ_star) = fun x ↦ b x / (1 + 1 * ρ_star) - d x * ρ_star :=
        funext fun x ↦ fitness_def b d 1 x ρ_star
      rw [heq]; exact (hb_cont.div_const _).sub (hd_cont.mul_const _)
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp
      (hfit_cont_x.continuousAt (x := barX)) (η / 2) (half_pos hη_pos)
    have hr_ge : ∀ x ∈ Metric.ball barX r, (3 / 2 : ℝ) * η ≤ fitness b d 1 x ρ_star := fun x hx ↦ by
      have hlt' := hr hx
      rw [Real.dist_eq, abs_lt] at hlt'
      dsimp [η] at *; linarith
    have hd_abs : ∀ x, |d x| ≤ d_M := fun x ↦ by
      rw [abs_of_nonneg (hd_nn x)]; exact hdM_le x
    have hb0 : 0 ≤ b_M := (abs_nonneg _).trans (hb_abs 0)
    have hd0 : 0 ≤ d_M := (hd_nn 0).trans (hdM_le 0)
    obtain ⟨t₀₀, ht₀₀⟩ := Metric.tendsto_atTop.mp hρ_tend (η / (2 * (b_M + d_M + 1)))
      (div_pos hη_pos (by linarith))
    set t₀ := max t₀₀ 0
    have ht₀_nn : 0 ≤ t₀ := le_max_right _ _
    have hfit_ge : ∀ s ∈ Icc t₀ (t₀ + (ρ_M / (∫ x in Metric.ball barX r, u t₀ x) + 1) / η),
        ∀ x ∈ Metric.ball barX r, η ≤ fitness b d 1 x (totalMass u s) := by
      intro s hs x hx
      have hs_nn : 0 ≤ s := ht₀_nn.trans hs.1
      have hdiff_r := abs_fitness_sub_le zero_le_one (totalMass_nonneg (hu.nonneg hs_nn))
        hρ_star_pos.le (hb_abs x) (hd_abs x)
      have hs_dist := ht₀₀ s ((le_max_left _ _).trans hs.1)
      rw [Real.dist_eq] at hs_dist
      have hle_half : (1 * b_M + d_M) * |totalMass u s - ρ_star| ≤ η / 2 := by
        calc (1 * b_M + d_M) * |totalMass u s - ρ_star|
            ≤ (b_M + d_M + 1) * (η / (2 * (b_M + d_M + 1))) :=
              mul_le_mul (by linarith) hs_dist.le (abs_nonneg _) (by linarith)
          _ = η / 2 := by
              have hne_den : b_M + d_M + 1 ≠ 0 := by linarith
              field_simp [hne_den]
      have habs_fit := hdiff_r.trans hle_half
      rw [abs_le] at habs_fit
      linarith [hr_ge x hx]
    have hm₀_pos : 0 < ∫ x in Metric.ball barX r, u t₀ x :=
      ball_integral_pos_of_mass_le hu hb_abs hd_abs hd0 h_barX hr_pos ht₀_nn
        fun s hs ↦ (hρ_bnd s hs.1).2
    set m₀ := ∫ x in Metric.ball barX r, u t₀ x
    set t := t₀ + (ρ_M / m₀ + 1) / η
    have hρM_pos : 0 < ρ_M := hρ_m_pos.trans_le ((hρ_bnd 0 le_rfl).1.trans (hρ_bnd 0 le_rfl).2)
    have ht_ge : t₀ ≤ t := le_add_of_nonneg_right (div_nonneg (by positivity) hη_pos.le)
    have hexp_ge := exp_mul_setIntegral_le_of_fitness_ge hu Metric.isOpen_ball.measurableSet
      ht₀_nn ht_ge hfit_ge
    have hball_le : ∫ x in Metric.ball barX r, u t x ≤ ρ_M := by
      have ht_nn : 0 ≤ t := ht₀_nn.trans ht_ge
      refine (setIntegral_le_integral (hu.integrable ht_nn)
        (Eventually.of_forall (hu.nonneg ht_nn))).trans ?_
      rw [← totalMass_def]
      exact (hρ_bnd t ht_nn).2
    have h_mul_eq : η * (t - t₀) = ρ_M / m₀ + 1 := by
      dsimp [t]; rw [add_sub_cancel_left, mul_div_cancel₀ _ hη_pos.ne']
    have hexp_lb : ρ_M / m₀ + 2 ≤ Real.exp (η * (t - t₀)) := by
      have h := Real.add_one_le_exp (η * (t - t₀))
      linarith
    have hm_gt : ρ_M < m₀ * Real.exp (η * (t - t₀)) := by
      have h1 := mul_le_mul_of_nonneg_left hexp_lb hm₀_pos.le
      have h2 : m₀ * (ρ_M / m₀ + 2) = ρ_M + 2 * m₀ := by
        rw [mul_add, mul_div_cancel₀ _ hm₀_pos.ne']; ring
      linarith [h1, h2]
    linarith [hexp_ge, hball_le, hm_gt]
  · set c := lyapunovQ ρ_star - lyapunovQ barRho
    have hc_pos : 0 < c := by dsimp [c]; rw [lyapunovQ_def, lyapunovQ_def]; nlinarith
    have hbd_barX : b barX / d barX = lyapunovQ barRho := by rw [lyapunovQ_def]; linarith [h_rho]
    have hsupp_meas : MeasurableSet (densityMeasure u₀).support :=
      Measure.isClosed_support.measurableSet
    have h_ev : ∀ᶠ t in atTop, c * totalMass u t ≤ ∫ x, |b x / d x - lyapunovQ ρ_star| * u t x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have h_compl : ∫ x in (densityMeasure u₀).supportᶜ, u t x = 0 := by
        have h0 := setIntegral_compl_support_eq_zero (g := fun _ ↦ (1 : ℝ)) zero_le_one hu ht
          hsupp_meas.compl Subset.rfl
        simpa only [one_mul] using h0
      have h_add := integral_add_compl hsupp_meas (hu.integrable ht)
      rw [h_compl, add_zero, ← totalMass_def] at h_add
      have hint_q : Integrable (fun x ↦ |b x / d x - lyapunovQ ρ_star| * u t x) volume :=
        integrable_mul_sol hu
          (hbd_cont.sub (continuous_const (y := lyapunovQ ρ_star))).abs.aestronglyMeasurable
          (M_ψ := b_M / d_m + |lyapunovQ ρ_star|)
          (fun x ↦ by
            rw [abs_abs]
            exact (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht
      have hmono : ∫ x in (densityMeasure u₀).support, c * u t x ≤
          ∫ x in (densityMeasure u₀).support, |b x / d x - lyapunovQ ρ_star| * u t x := by
        refine setIntegral_mono_on ((hu.integrable ht).const_mul c).integrableOn
          hint_q.integrableOn hsupp_meas fun x hx ↦ mul_le_mul_of_nonneg_right ?_
            (hu.nonneg ht x)
        have hle_bar : b x / d x ≤ lyapunovQ barRho := by
          rw [← hbd_barX]
          rcases eq_or_ne x barX with rfl | hnex
          · exact le_rfl
          · exact (h_max x hx hnex).le
        have hsub : c ≤ lyapunovQ ρ_star - b x / d x := by dsimp [c]; linarith
        exact hsub.trans (le_trans (le_abs_self _) (by rw [abs_sub_comm]))
      rw [integral_const_mul, h_add] at hmono
      exact hmono.trans (setIntegral_le_integral hint_q
        (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (hu.nonneg ht x)))
    have hle_lim : c * ρ_star ≤ 0 := le_of_tendsto_of_tendsto (hρ_tend.const_mul c) h_star_zero h_ev
    linarith [mul_pos hc_pos hρ_star_pos]

private lemma compact_compl_ball_integral_tendsto_zero {b d : ℝ → ℝ}
    {b_m b_M d_m d_M barX barRho R δ : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (h_max : ∀ x ∈ (densityMeasure u₀).support, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_star_zero : Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ barRho| * u t x) atTop (𝓝 0))
    (hδ : 0 < δ) :
    Tendsto (fun t ↦
      ∫ x in (densityMeasure u₀).support ∩ (Metric.ball barX δ)ᶜ ∩ Metric.closedBall 0 R, u t x)
      atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, _, hbd_cont, hbd_bdd⟩ :=
    assume1_ratio_props hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
  set K : Set ℝ := (densityMeasure u₀).support ∩ (Metric.ball barX δ)ᶜ ∩ Metric.closedBall 0 R
  have hK_closed : IsClosed K :=
    (Measure.isClosed_support.inter Metric.isOpen_ball.isClosed_compl).inter
      Metric.isClosed_closedBall
  have hK_comp : IsCompact K :=
    (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset hK_closed inter_subset_right
  rcases K.eq_empty_or_nonempty with hK_emp | hK_ne
  · simp only [hK_emp, setIntegral_empty, tendsto_const_nhds_iff]
  · obtain ⟨x_m, hx_m, h_isMax⟩ := hK_comp.exists_isMaxOn hK_ne hbd_cont.continuousOn
    have hx_m_supp : x_m ∈ (densityMeasure u₀).support := hx_m.1.1
    have hx_m_ne : x_m ≠ barX := fun heq ↦ hx_m.1.2 (heq ▸ Metric.mem_ball_self hδ)
    have hlt : b x_m / d x_m < lyapunovQ barRho := by
      have hq : lyapunovQ barRho = b barX / d barX := by rw [lyapunovQ_def, ← h_rho]; ring
      rw [hq]
      exact h_max x_m hx_m_supp hx_m_ne
    set η := lyapunovQ barRho - b x_m / d x_m
    have hη_pos : 0 < η := sub_pos.mpr hlt
    have h_ev : ∀ᶠ t in atTop,
        0 ≤ ∫ x in K, u t x ∧
          ∫ x in K, u t x ≤ (1 / η) * ∫ x, |b x / d x - lyapunovQ barRho| * u t x := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      refine ⟨setIntegral_nonneg hK_closed.measurableSet fun x _ ↦ hu.nonneg ht x, ?_⟩
      have hint_q : Integrable (fun x ↦ |b x / d x - lyapunovQ barRho| * u t x) volume :=
        integrable_mul_sol hu
          (hbd_cont.sub (continuous_const (y := lyapunovQ barRho))).abs.aestronglyMeasurable
          (M_ψ := b_M / d_m + |lyapunovQ barRho|)
          (fun x ↦ by
            rw [abs_abs]
            exact (abs_sub _ _).trans (add_le_add (hbd_bdd x) le_rfl)) ht
      have hmono : ∫ x in K, η * u t x ≤
          ∫ x in K, |b x / d x - lyapunovQ barRho| * u t x := by
        refine setIntegral_mono_on ((hu.integrable ht).const_mul η).integrableOn
          hint_q.integrableOn hK_closed.measurableSet fun x hx ↦ mul_le_mul_of_nonneg_right ?_
            (hu.nonneg ht x)
        have hxmax : b x / d x ≤ b x_m / d x_m := h_isMax hx
        have hsub : η ≤ lyapunovQ barRho - b x / d x := by dsimp [η]; linarith
        exact hsub.trans (le_trans (le_abs_self _) (by rw [abs_sub_comm]))
      rw [integral_const_mul] at hmono
      have hle_full := hmono.trans (setIntegral_le_integral hint_q
        (Eventually.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (hu.nonneg ht x)))
      calc ∫ x in K, u t x
          = (1 / η) * (η * ∫ x in K, u t x) := by field_simp [hη_pos.ne']
        _ ≤ (1 / η) * ∫ x, |b x / d x - lyapunovQ barRho| * u t x :=
            mul_le_mul_of_nonneg_left hle_full (by positivity)
    refine squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2) ?_
    simpa only [mul_zero] using h_star_zero.const_mul (1 / η)

private lemma ball_compl_integral_tendsto_zero {b d : ℝ → ℝ}
    {b_m b_M d_m d_M barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (h_max : ∀ x ∈ (densityMeasure u₀).support, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_tail : ¬ Bornology.IsBounded (densityMeasure u₀).support →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α)
    (hρ_tend : Tendsto (totalMass u) atTop (𝓝 barRho))
    (h_star_zero : Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ barRho| * u t x) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun t ↦ ∫ x in (Metric.ball barX δ)ᶜ, u t x) atTop (𝓝 0) := by
  by_cases h_bdd : Bornology.IsBounded (densityMeasure u₀).support
  · obtain ⟨R, _, hR⟩ := h_bdd.subset_closedBall_lt (0 : ℝ) 0
    have hK_tend := compact_compl_ball_integral_tendsto_zero (R := R) hu hb_cont hd_cont
      hbm hb_lower hb_upper hdm hd_lower hd_upper h_max h_rho h_star_zero hδ
    refine hK_tend.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    set K : Set ℝ := (densityMeasure u₀).support ∩ (Metric.ball barX δ)ᶜ ∩ Metric.closedBall 0 R
    set S₂ : Set ℝ := (Metric.ball barX δ)ᶜ ∩ (densityMeasure u₀).supportᶜ
    have hunion : (Metric.ball barX δ)ᶜ = K ∪ S₂ := by
      ext x
      simp only [K, S₂, mem_union, mem_inter_iff, mem_compl_iff]
      tauto
    have hdisj : Disjoint K S₂ := by
      rw [disjoint_left]
      intro x hx1 hx2
      exact hx2.2 hx1.1.1
    have hS₂_meas : MeasurableSet S₂ :=
      Metric.isOpen_ball.isClosed_compl.measurableSet.inter
        Measure.isClosed_support.isOpen_compl.measurableSet
    have h_zero : ∫ x in S₂, u t x = 0 := by
      have h0 := setIntegral_compl_support_eq_zero (g := fun _ ↦ (1 : ℝ)) zero_le_one hu ht
        hS₂_meas inter_subset_right
      simpa only [one_mul] using h0
    rw [hunion, setIntegral_union hdisj hS₂_meas
      (hu.integrable ht).integrableOn (hu.integrable ht).integrableOn, h_zero, add_zero]
  · obtain ⟨R, hR_pos, δ₀, hδ₀_pos, α, hα_neg, hfit_tail⟩ := h_tail h_bdd
    have hK_tend := compact_compl_ball_integral_tendsto_zero (R := R) hu hb_cont hd_cont
      hbm hb_lower hb_upper hdm hd_lower hd_upper h_max h_rho h_star_zero hδ
    obtain ⟨t₀₀, ht₀₀⟩ := Metric.tendsto_atTop.mp hρ_tend δ₀ hδ₀_pos
    set t₀ := max t₀₀ 0
    have ht₀_nn : 0 ≤ t₀ := le_max_right _ _
    have htail_tend : Tendsto (fun t ↦ ∫ x in (Metric.closedBall (0 : ℝ) R)ᶜ, u t x)
        atTop (𝓝 0) := by
      set M₀ := ∫ x in (Metric.closedBall (0 : ℝ) R)ᶜ, u t₀ x
      have h_ev : ∀ᶠ t in atTop,
          0 ≤ ∫ x in (Metric.closedBall (0 : ℝ) R)ᶜ, u t x ∧
            ∫ x in (Metric.closedBall (0 : ℝ) R)ᶜ, u t x ≤ M₀ * Real.exp (α * (t - t₀)) := by
        filter_upwards [eventually_ge_atTop t₀] with t ht
        refine ⟨setIntegral_nonneg Metric.isClosed_closedBall.isOpen_compl.measurableSet
          fun x _ ↦ hu.nonneg (ht₀_nn.trans ht) x, ?_⟩
        refine setIntegral_le_exp_of_fitness_le hu
          Metric.isClosed_closedBall.isOpen_compl.measurableSet ht₀_nn ht fun s hs x hx ↦ ?_
        have hs_dist : |totalMass u s - barRho| < δ₀ := by
          simpa only [Real.dist_eq] using ht₀₀ s ((le_max_left _ _).trans hs.1)
        have hs_ioo : totalMass u s ∈ Ioo (barRho - δ₀) (barRho + δ₀) := by
          rw [abs_lt] at hs_dist; exact ⟨by linarith, by linarith⟩
        have hx_le : R ≤ |x| := by
          simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
          exact hx.le
        exact hfit_tail (totalMass u s) hs_ioo x hx_le
      have h_exp : Tendsto (fun t ↦ M₀ * Real.exp (α * (t - t₀))) atTop (𝓝 0) := by
        have h_atBot : Tendsto (fun t : ℝ ↦ α * (t - t₀)) atTop atBot := by
          rw [tendsto_atBot]
          intro B
          filter_upwards [eventually_ge_atTop (t₀ + (B - 1) / α)] with t ht
          have hmul : α * (t - t₀) ≤ α * ((B - 1) / α) :=
            mul_le_mul_of_nonpos_left (by linarith) hα_neg.le
          rw [mul_div_cancel₀ _ hα_neg.ne] at hmul
          linarith
        simpa only [Function.comp_def, mul_zero] using
          (Real.tendsto_exp_atBot.comp h_atBot).const_mul M₀
      exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2) h_exp
    have h_sum_zero : Tendsto (fun t ↦
        (∫ x in (densityMeasure u₀).support ∩ (Metric.ball barX δ)ᶜ ∩
          Metric.closedBall 0 R, u t x) +
        (∫ x in (Metric.closedBall (0 : ℝ) R)ᶜ, u t x)) atTop (𝓝 0) := by
      simpa only [add_zero] using hK_tend.add htail_tend
    refine squeeze_zero' ?_ ?_ h_sum_zero
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact setIntegral_nonneg Metric.isOpen_ball.isClosed_compl.measurableSet
        fun x _ ↦ hu.nonneg ht x
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      set K : Set ℝ := (densityMeasure u₀).support ∩ (Metric.ball barX δ)ᶜ ∩ Metric.closedBall 0 R
      set B₁ : Set ℝ := (Metric.ball barX δ)ᶜ ∩ Metric.closedBall 0 R
      set B₂ : Set ℝ := (Metric.ball barX δ)ᶜ ∩ (Metric.closedBall 0 R)ᶜ
      set S₂ : Set ℝ := B₁ ∩ (densityMeasure u₀).supportᶜ
      have hunion1 : (Metric.ball barX δ)ᶜ = B₁ ∪ B₂ := by
        ext x; simp only [B₁, B₂, mem_union, mem_inter_iff, mem_compl_iff]; tauto
      have hdisj1 : Disjoint B₁ B₂ := by
        rw [disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.2
      have hB₂_meas : MeasurableSet B₂ :=
        Metric.isOpen_ball.isClosed_compl.measurableSet.inter
          Metric.isClosed_closedBall.isOpen_compl.measurableSet
      have hunion2 : B₁ = K ∪ S₂ := by
        ext x; simp only [B₁, K, S₂, mem_union, mem_inter_iff, mem_compl_iff]; tauto
      have hdisj2 : Disjoint K S₂ := by
        rw [disjoint_left]; intro x hx1 hx2; exact hx2.2 hx1.1.1
      have hS₂_meas : MeasurableSet S₂ :=
        (Metric.isOpen_ball.isClosed_compl.measurableSet.inter
          Metric.isClosed_closedBall.measurableSet).inter
            Measure.isClosed_support.isOpen_compl.measurableSet
      have h_zero : ∫ x in S₂, u t x = 0 := by
        have h0 := setIntegral_compl_support_eq_zero (g := fun _ ↦ (1 : ℝ)) zero_le_one hu ht
          hS₂_meas inter_subset_right
        simpa only [one_mul] using h0
      rw [hunion1, setIntegral_union hdisj1 hB₂_meas
        (hu.integrable ht).integrableOn (hu.integrable ht).integrableOn,
        hunion2, setIntegral_union hdisj2 hS₂_meas
        (hu.integrable ht).integrableOn (hu.integrable ht).integrableOn, h_zero, add_zero]
      refine add_le_add le_rfl (setIntegral_mono_set (hu.integrable ht).integrableOn
        (Eventually.of_forall (hu.nonneg ht)) inter_subset_right.eventuallySubset)

private lemma weak_tendsto_scaledDirac {b d : ℝ → ℝ}
    {b_m b_M d_m d_M barX barRho ρ_M : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (h_max : ∀ x ∈ (densityMeasure u₀).support, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho_pos : 0 < barRho) (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_tail : ¬ Bornology.IsBounded (densityMeasure u₀).support →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α)
    (hρ_M_pos : 0 < ρ_M) (hρ_hi : ∀ t ≥ 0, totalMass u t ≤ ρ_M)
    (hρ_tend : Tendsto (totalMass u) atTop (𝓝 barRho))
    (h_star_zero : Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ barRho| * u t x) atTop (𝓝 0)) :
    Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure barRho barX)) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro φ
  have hcongr : (fun t ↦ ∫ x, φ x ∂(solFiniteMeasure hu t : Measure ℝ)) =ᶠ[atTop]
      fun t ↦ ∫ x, φ x * u t x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact integral_solFiniteMeasure_of_nonneg hu ht φ
  rw [tendsto_congr' hcongr, integral_scaledDiracFiniteMeasure h_rho_pos.le barX φ,
    Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    (φ.continuous.continuousAt (x := barX)) (ε / (4 * ρ_M + 1)) (div_pos hε (by linarith))
  have hcompl := ball_compl_integral_tendsto_zero hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper h_max h_rho h_tail hρ_tend h_star_zero hδ_pos
  obtain ⟨t₁, ht₁⟩ := Metric.tendsto_atTop.mp hcompl
    (ε / (4 * (2 * ‖φ‖ + 1))) (div_pos hε (by linarith [norm_nonneg φ]))
  obtain ⟨t₂, ht₂⟩ := Metric.tendsto_atTop.mp hρ_tend
    (ε / (4 * (|φ barX| + 1))) (div_pos hε (by positivity))
  refine ⟨max (max t₁ t₂) 0, fun t ht ↦ ?_⟩
  have ht_nn : 0 ≤ t := (le_max_right _ _).trans ht
  have ht_t1 : t₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht_t2 : t₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have hint_diff : Integrable (fun x ↦ (φ x - φ barX) * u t x) volume :=
    integrable_mul_sol hu (φ.continuous.sub continuous_const).aestronglyMeasurable
      (M_ψ := 2 * ‖φ‖) (fun x ↦ by
        calc |φ x - φ barX| ≤ |φ x| + |φ barX| := abs_sub _ _
          _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm x) (φ.norm_coe_le_norm barX)
          _ = 2 * ‖φ‖ := by ring) ht_nn
  have hsplit_main : (∫ x, φ x * u t x) - barRho * φ barX =
      (∫ x, (φ x - φ barX) * u t x) + φ barX * (totalMass u t - barRho) := by
    have hint_c : Integrable (fun x ↦ φ barX * u t x) volume := (hu.integrable ht_nn).const_mul _
    have hadd := integral_add hint_diff hint_c
    have heq : (fun x ↦ φ x * u t x) = fun x ↦ (φ x - φ barX) * u t x + φ barX * u t x := by
      ext x; ring
    rw [heq]
    rw [hadd, integral_const_mul, ← totalMass_def]
    ring
  have hsplit_ball : ∫ x, (φ x - φ barX) * u t x =
      (∫ x in Metric.ball barX δ, (φ x - φ barX) * u t x) +
        ∫ x in (Metric.ball barX δ)ᶜ, (φ x - φ barX) * u t x :=
    (integral_add_compl Metric.isOpen_ball.measurableSet hint_diff).symm
  have hT1 : |∫ x in Metric.ball barX δ, (φ x - φ barX) * u t x| < ε / 4 := by
    have hnorm : |∫ x in Metric.ball barX δ, (φ x - φ barX) * u t x| ≤
        ∫ x in Metric.ball barX δ, |(φ x - φ barX) * u t x| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have hmono : ∫ x in Metric.ball barX δ, |(φ x - φ barX) * u t x| ≤
        ∫ x in Metric.ball barX δ, (ε / (4 * ρ_M + 1)) * u t x := by
      refine setIntegral_mono_on hint_diff.abs.integrableOn
        ((hu.integrable ht_nn).const_mul _).integrableOn Metric.isOpen_ball.measurableSet
        fun x hx ↦ ?_
      rw [abs_mul, abs_of_nonneg (hu.nonneg ht_nn x)]
      exact mul_le_mul_of_nonneg_right (le_of_lt (by simpa only [Real.dist_eq] using hδ hx))
        (hu.nonneg ht_nn x)
    have hle_full : ∫ x in Metric.ball barX δ, (ε / (4 * ρ_M + 1)) * u t x ≤
        (ε / (4 * ρ_M + 1)) * ρ_M := by
      rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε.le (by linarith))
      exact (setIntegral_le_integral (hu.integrable ht_nn)
        (Eventually.of_forall (hu.nonneg ht_nn))).trans ((totalMass_def u t).symm ▸ hρ_hi t ht_nn)
    have hstrict : (ε / (4 * ρ_M + 1)) * ρ_M < ε / 4 := by
      rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by linarith) zero_lt_four]
      nlinarith
    exact hnorm.trans (hmono.trans hle_full) |>.trans_lt hstrict
  have hT2 : |∫ x in (Metric.ball barX δ)ᶜ, (φ x - φ barX) * u t x| < ε / 4 := by
    have hnorm : |∫ x in (Metric.ball barX δ)ᶜ, (φ x - φ barX) * u t x| ≤
        ∫ x in (Metric.ball barX δ)ᶜ, |(φ x - φ barX) * u t x| := by
      simp_rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    have hmono : ∫ x in (Metric.ball barX δ)ᶜ, |(φ x - φ barX) * u t x| ≤
        ∫ x in (Metric.ball barX δ)ᶜ, (2 * ‖φ‖ + 1) * u t x := by
      refine setIntegral_mono_on hint_diff.abs.integrableOn
        ((hu.integrable ht_nn).const_mul _).integrableOn
        Metric.isOpen_ball.isClosed_compl.measurableSet fun x _ ↦ ?_
      rw [abs_mul, abs_of_nonneg (hu.nonneg ht_nn x)]
      refine mul_le_mul_of_nonneg_right ?_ (hu.nonneg ht_nn x)
      calc |φ x - φ barX| ≤ |φ x| + |φ barX| := abs_sub _ _
        _ ≤ ‖φ‖ + ‖φ‖ := add_le_add (φ.norm_coe_le_norm x) (φ.norm_coe_le_norm barX)
        _ ≤ 2 * ‖φ‖ + 1 := by linarith
    have hc_dist := ht₁ t ht_t1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
      Metric.isOpen_ball.isClosed_compl.measurableSet fun x _ ↦ hu.nonneg ht_nn x)] at hc_dist
    rw [integral_const_mul] at hmono
    have hmul : (2 * ‖φ‖ + 1) * ∫ x in (Metric.ball barX δ)ᶜ, u t x <
        (2 * ‖φ‖ + 1) * (ε / (4 * (2 * ‖φ‖ + 1))) :=
      mul_lt_mul_of_pos_left hc_dist (by linarith [norm_nonneg φ])
    have heq4 : (2 * ‖φ‖ + 1) * (ε / (4 * (2 * ‖φ‖ + 1))) = ε / 4 := by
      have hne : 2 * ‖φ‖ + 1 ≠ 0 := by linarith [norm_nonneg φ]
      field_simp [hne]
    exact (hnorm.trans hmono).trans_lt (hmul.trans_eq heq4)
  have hT3 : |φ barX * (totalMass u t - barRho)| < ε / 4 := by
    have hρ_dist := ht₂ t ht_t2
    rw [Real.dist_eq] at hρ_dist
    rw [abs_mul]
    calc |φ barX| * |totalMass u t - barRho|
        ≤ (|φ barX| + 1) * |totalMass u t - barRho| :=
          mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (|φ barX| + 1) * (ε / (4 * (|φ barX| + 1))) :=
          mul_lt_mul_of_pos_left hρ_dist (by positivity)
      _ = ε / 4 := by
          have hne : |φ barX| + 1 ≠ 0 := by positivity
          field_simp [hne]
  rw [Real.dist_eq, hsplit_main, hsplit_ball]
  have htri : |(∫ x in Metric.ball barX δ, (φ x - φ barX) * u t x) +
      (∫ x in (Metric.ball barX δ)ᶜ, (φ x - φ barX) * u t x) +
      φ barX * (totalMass u t - barRho)| ≤
      |∫ x in Metric.ball barX δ, (φ x - φ barX) * u t x| +
        |∫ x in (Metric.ball barX δ)ᶜ, (φ x - φ barX) * u t x| +
        |φ barX * (totalMass u t - barRho)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma pointwise_decay_of_lt {b d : ℝ → ℝ} {barX barRho x : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hd_pos : 0 < d x) (h_rho_pos : 0 < barRho)
    (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_lt : b x / d x < b barX / d barX)
    (hρ_tend : Tendsto (totalMass u) atTop (𝓝 barRho)) :
    Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  have hfit_neg : fitness b d 1 x barRho < 0 := by
    have hid := one_add_mul_fitness_unit (d := d) (b := b) hd_pos.ne' (by linarith : 1 + barRho ≠ 0)
    have hq : barRho ^ 2 + barRho = b barX / d barX := by linarith [h_rho]
    have hdiff : b x / d x - (barRho ^ 2 + barRho) < 0 := by rw [hq]; linarith
    have hneg := mul_neg_of_pos_of_neg hd_pos hdiff
    rw [← hid] at hneg
    exact (mul_neg_iff.mp hneg).elim (fun h ↦ h.2) fun h ↦ False.elim (by linarith)
  set β := fitness b d 1 x barRho / 2
  have hβ_neg : β < 0 := div_neg_of_neg_of_pos hfit_neg zero_lt_two
  have hfit_tend : Tendsto (fun s ↦ fitness b d 1 x (totalMass u s)) atTop
      (𝓝 (fitness b d 1 x barRho)) := by
    have heq : (fun s ↦ fitness b d 1 x (totalMass u s)) =
        fun s ↦ b x / (1 + 1 * totalMass u s) - d x * totalMass u s :=
      funext fun s ↦ fitness_def b d 1 x (totalMass u s)
    rw [heq, fitness_def]
    exact ((continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by dsimp; linarith)).sub (continuousAt_const.mul continuousAt_id)).tendsto.comp hρ_tend
  obtain ⟨t₀₀, ht₀₀⟩ := Metric.tendsto_atTop.mp hfit_tend (-β) (by linarith)
  set t₀ := max t₀₀ 0
  have ht₀_nn : 0 ≤ t₀ := le_max_right _ _
  have h_ev : ∀ᶠ t in atTop, 0 ≤ u t x ∧ u t x ≤ u t₀ x * Real.exp (β * (t - t₀)) := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    refine ⟨hu.nonneg (ht₀_nn.trans ht) x, ?_⟩
    rw [semiExplicit_shift hu ht₀_nn ht x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hu.nonneg ht₀_nn x)
    have hsub : uIcc t₀ t ⊆ Ici 0 := by
      rw [uIcc_of_le ht]; exact fun _ h ↦ ht₀_nn.trans h.1
    have hρ_cont : ContinuousOn (totalMass u) (Ici 0) := hu.continuousOn_totalMass
    have hg_cont : ContinuousOn (fun s ↦ fitness b d 1 x (totalMass u s)) (Ici 0) := by
      have heq : (fun s ↦ fitness b d 1 x (totalMass u s)) =
          fun s ↦ b x / (1 + 1 * totalMass u s) - d x * totalMass u s :=
        funext fun s ↦ fitness_def b d 1 x (totalMass u s)
      rw [heq]
      exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul hρ_cont))
        fun s hs ↦ by dsimp; nlinarith [totalMass_nonneg (hu.nonneg (mem_Ici.mp hs))]).sub
        (continuousOn_const.mul hρ_cont)
    have hint := intervalIntegral.integral_mono_on ht (hg_cont.mono hsub).intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := β)) fun s hs ↦ by
        have hs_dist := ht₀₀ s ((le_max_left _ _).trans hs.1)
        rw [Real.dist_eq, abs_lt] at hs_dist
        dsimp [β] at *; linarith
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - t₀) β] at hint
  have h_exp : Tendsto (fun t ↦ u t₀ x * Real.exp (β * (t - t₀))) atTop (𝓝 0) := by
    have h_atBot : Tendsto (fun t : ℝ ↦ β * (t - t₀)) atTop atBot := by
      rw [tendsto_atBot]
      intro B
      filter_upwards [eventually_ge_atTop (t₀ + (B - 1) / β)] with t ht
      have hmul : β * (t - t₀) ≤ β * ((B - 1) / β) :=
        mul_le_mul_of_nonpos_left (by linarith) hβ_neg.le
      rw [mul_div_cancel₀ _ hβ_neg.ne] at hmul
      linarith
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp h_atBot).const_mul (u t₀ x)
  exact squeeze_zero' (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2) h_exp

/-- **Selection principle and Dirac concentration** (`\label{th1}`, `\label{0519}`,
`\label{05191}`): under `\label{assume0}` (`0 < totalMass u 0`), `\label{assume1}` (`b, d`
continuous and uniformly bounded between positive constants), `\label{assume3}` (`\bar{x}` is the
unique strict maximizer of `b / d` on `(densityMeasure u₀).support`), `\label{assume2}`
(`barRho > 0` solves `barRho * (1 + barRho) = b barX / d barX`), `\label{assume5}` (uniform
negative fitness at infinity near `barRho` when `(densityMeasure u₀).support` is unbounded), and
positive roots `r_m, r_M > 0`:
1. `min r_m (totalMass u 0) ≤ totalMass u t ≤ max r_M (totalMass u 0)` for all `t ≥ 0`;
2. `totalMass u t → barRho` as `t → ∞`;
3. `solFiniteMeasure hu t → scaledDiracFiniteMeasure barRho barX` weakly in `FiniteMeasure ℝ`;
4. `u t x → 0` pointwise for every `x ∈ (densityMeasure u₀).support \ {barX}`. -/
theorem asymptoticBehaviour {b d : ℝ → ℝ}
    {b_m b_M d_m d_M r_m r_M barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hrm_pos : 0 < r_m) (hrm : r_m * (1 + r_m) = b_m / d_M)
    (hrM_pos : 0 < r_M) (hrM : r_M * (1 + r_M) = b_M / d_m)
    (hρ0 : 0 < totalMass u 0)
    (h_barX : barX ∈ (densityMeasure u₀).support)
    (h_max : ∀ x ∈ (densityMeasure u₀).support, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho_pos : 0 < barRho) (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_tail : ¬ Bornology.IsBounded (densityMeasure u₀).support →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α) :
    (∀ t ≥ 0, min r_m (totalMass u 0) ≤ totalMass u t ∧
        totalMass u t ≤ max r_M (totalMass u 0)) ∧
      Tendsto (totalMass u) atTop (𝓝 barRho) ∧
      Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure barRho barX)) ∧
      ∀ x ∈ (densityMeasure u₀).support \ {barX}, Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  have h_bnd := totalMass_mem_Icc hu hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
    hrm_pos hrm hrM_pos hrM hρ0
  set ρ_m := min r_m (totalMass u 0)
  set ρ_M := max r_M (totalMass u 0)
  have hρ_m_pos : 0 < ρ_m := lt_min hrm_pos hρ0
  have hρ_M_pos : 0 < ρ_M := lt_of_lt_of_le hrM_pos (le_max_left _ _)
  obtain ⟨ρ_star, hρ_mem, hρ_tend, h_star_zero⟩ := exists_tendsto_totalMass hu hb_cont hd_cont
    hbm hb_lower hb_upper hdm hd_lower hd_upper hρ_m_pos h_bnd
  have h_eq : ρ_star = barRho := limit_eq_barRho hu hb_cont hd_cont hbm hb_lower hb_upper hdm
    hd_lower hd_upper h_barX h_max h_rho_pos h_rho hρ_m_pos h_bnd hρ_mem hρ_tend h_star_zero
  subst h_eq
  refine ⟨h_bnd, hρ_tend, ?_, ?_⟩
  · exact weak_tendsto_scaledDirac hu hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
      h_max h_rho_pos h_rho h_tail hρ_M_pos (fun t ht ↦ (h_bnd t ht).2) hρ_tend h_star_zero
  · intro x hx
    exact pointwise_decay_of_lt hu (hdm.trans (hd_lower x)) h_rho_pos h_rho
      (h_max x hx.1 hx.2) hρ_tend

/-- **Selection principle on open positivity domains** (`\label{th1}`, `\label{0519}`,
`\label{05191}`): when `Ω := {x | 0 < u₀ x}` is open and `\bar{x}` is the unique strict
maximizer of `b / d` on `closure Ω`, including pointwise extinction `u t x → 0` for every
`x ≠ \bar{x}` on `ℝ`. -/
theorem asymptoticBehaviour_of_open_pos_closure {b d : ℝ → ℝ}
    {b_m b_M d_m d_M r_m r_M barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hrm_pos : 0 < r_m) (hrm : r_m * (1 + r_m) = b_m / d_M)
    (hrM_pos : 0 < r_M) (hrM : r_M * (1 + r_M) = b_M / d_m)
    (hρ0 : 0 < totalMass u 0)
    (hΩ_open : IsOpen {x : ℝ | 0 < u₀ x})
    (h_barX : barX ∈ closure {x : ℝ | 0 < u₀ x})
    (h_max : ∀ x ∈ closure {x : ℝ | 0 < u₀ x}, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho_pos : 0 < barRho) (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_tail : ¬ Bornology.IsBounded {x : ℝ | 0 < u₀ x} →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α) :
    (∀ t ≥ 0, min r_m (totalMass u 0) ≤ totalMass u t ∧
        totalMass u t ≤ max r_M (totalMass u 0)) ∧
      Tendsto (totalMass u) atTop (𝓝 barRho) ∧
      Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure barRho barX)) ∧
      ∀ x, x ≠ barX → Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  have hsupp_eq : (densityMeasure u₀).support = closure {x : ℝ | 0 < u₀ x} :=
    support_densityMeasure_eq_closure hu.integrable_initial.aemeasurable hΩ_open
  have h_tail' : ¬ Bornology.IsBounded (densityMeasure u₀).support →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α :=
    fun h_unbdd ↦ h_tail fun h_bdd ↦
      h_unbdd (h_bdd.closure.subset (support_densityMeasure_subset_closure u₀))
  obtain ⟨h_bnd, hρ_tend, hweak, hpt⟩ := asymptoticBehaviour hu hb_cont hd_cont
    hbm hb_lower hb_upper hdm hd_lower hd_upper hrm_pos hrm hrM_pos hrM hρ0
    (hsupp_eq ▸ h_barX) (fun x hx hne ↦ h_max x (hsupp_eq ▸ hx) hne) h_rho_pos h_rho h_tail'
  refine ⟨h_bnd, hρ_tend, hweak, fun x hne ↦ ?_⟩
  by_cases hx_cl : x ∈ closure {x : ℝ | 0 < u₀ x}
  · exact hpt x ⟨hsupp_eq ▸ hx_cl, hne⟩
  · have hx_zero : u₀ x = 0 := by
      refine le_antisymm ?_ (hu.nonneg_initial x)
      by_contra hlt
      exact hx_cl (subset_closure (not_le.mp hlt))
    have hu_ev : (fun t ↦ u t x) =ᶠ[atTop] fun _ ↦ 0 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [semiExplicit_formula zero_le_one hu t ht x, hx_zero, zero_mul]
    exact tendsto_const_nhds.congr' hu_ev.symm

/-- **Boundary concentration** (`\label{th2}`): when `Ω := {x | 0 < u₀ x}` is open and the unique
maximizer `\bar{x}` of `b / d` on `closure Ω` lies on the boundary `\bar{x} ∈ frontier Ω`, the
solution `u` converges weakly in `FiniteMeasure ℝ` to `barRho δ_{\bar{x}}`, saturates the mass
inside `Ω ∩ Metric.ball \bar{x} δ` to `barRho` for every `δ > 0`, and decays pointwise to `0` at
every `x ≠ \bar{x}`. -/
theorem boundary_concentration {b d : ℝ → ℝ}
    {b_m b_M d_m d_M barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hΩ_open : IsOpen {x : ℝ | 0 < u₀ x})
    (h_barX_front : barX ∈ frontier {x : ℝ | 0 < u₀ x})
    (h_max : ∀ x ∈ closure {x : ℝ | 0 < u₀ x}, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho_pos : 0 < barRho) (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_tail : ¬ Bornology.IsBounded {x : ℝ | 0 < u₀ x} →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α) :
    Tendsto (totalMass u) atTop (𝓝 barRho) ∧
      Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure barRho barX)) ∧
      (∀ δ > 0, Tendsto (fun t ↦ ∫ x in {x : ℝ | 0 < u₀ x} ∩ Metric.ball barX δ, u t x)
        atTop (𝓝 barRho)) ∧
      ∀ x, x ≠ barX → Tendsto (fun t ↦ u t x) atTop (𝓝 0) := by
  have h_barX_cl : barX ∈ closure {x : ℝ | 0 < u₀ x} := frontier_subset_closure h_barX_front
  have hsupp_eq : (densityMeasure u₀).support = closure {x : ℝ | 0 < u₀ x} :=
    support_densityMeasure_eq_closure hu.integrable_initial.aemeasurable hΩ_open
  have hρ0 : 0 < totalMass u 0 := by
    have hpos := setIntegral_pos_of_mem_support_densityMeasure hu.nonneg_initial
      hu.integrable_initial (hsupp_eq ▸ h_barX_cl) isOpen_univ (mem_univ barX)
    rw [setIntegral_univ] at hpos
    have hinit : ∫ x, u₀ x = totalMass u 0 := by
      rw [totalMass_def]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ (hu.initial x).symm)
    linarith
  have hdM_pos : 0 < d_M := (hdm.trans (hd_lower 0)).trans (hd_upper 0)
  have hbM_pos : 0 < b_M := (hbm.trans (hb_lower 0)).trans (hb_upper 0)
  obtain ⟨_, hρ_tend, hweak, hpt⟩ := asymptoticBehaviour_of_open_pos_closure hu hb_cont hd_cont
    hbm hb_lower hb_upper hdm hd_lower hd_upper (posQuadRoot_pos (div_pos hbm hdM_pos))
    (posQuadRoot_mul_one_add (div_pos hbm hdM_pos).le)
    (posQuadRoot_pos (div_pos hbM_pos hdm)) (posQuadRoot_mul_one_add (div_pos hbM_pos hdm).le)
    hρ0 hΩ_open h_barX_cl h_max h_rho_pos h_rho h_tail
  refine ⟨hρ_tend, hweak, fun δ hδ ↦ ?_, hpt⟩
  have h_tail' : ¬ Bornology.IsBounded (densityMeasure u₀).support →
      ∃ R > 0, ∃ δ₀ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ₀) (barRho + δ₀), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α :=
    fun h_unbdd ↦ h_tail fun h_bdd ↦
      h_unbdd (h_bdd.closure.subset (support_densityMeasure_subset_closure u₀))
  have h_star_zero : Tendsto (fun t ↦ ∫ x, |b x / d x - lyapunovQ barRho| * u t x)
      atTop (𝓝 0) := by
    have h_bnd := totalMass_mem_Icc hu hb_cont hd_cont hbm hb_lower hb_upper hdm hd_lower hd_upper
      (posQuadRoot_pos (div_pos hbm hdM_pos)) (posQuadRoot_mul_one_add (div_pos hbm hdM_pos).le)
      (posQuadRoot_pos (div_pos hbM_pos hdm)) (posQuadRoot_mul_one_add (div_pos hbM_pos hdm).le)
      hρ0
    set ρ_m := min (posQuadRoot (b_m / d_M)) (totalMass u 0)
    have hρ_m_pos : 0 < ρ_m := lt_min (posQuadRoot_pos (div_pos hbm hdM_pos)) hρ0
    obtain ⟨ρ_star, _, hρ_tend', h_sz⟩ := exists_tendsto_totalMass hu hb_cont hd_cont
      hbm hb_lower hb_upper hdm hd_lower hd_upper hρ_m_pos h_bnd
    have heq : ρ_star = barRho := tendsto_nhds_unique hρ_tend' hρ_tend
    exact heq ▸ h_sz
  have hcompl := ball_compl_integral_tendsto_zero hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper (fun x hx hne ↦ h_max x (hsupp_eq ▸ hx) hne) h_rho h_tail' hρ_tend
    h_star_zero hδ
  have hball_tend : Tendsto (fun t ↦ ∫ x in Metric.ball barX δ, u t x) atTop (𝓝 barRho) := by
    have hdiff : Tendsto (fun t ↦ totalMass u t - ∫ x in (Metric.ball barX δ)ᶜ, u t x)
        atTop (𝓝 (barRho - 0)) := hρ_tend.sub hcompl
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have h_add := integral_add_compl
      (Metric.isOpen_ball (x := barX) (ε := δ)).measurableSet (hu.integrable ht)
    rw [← totalMass_def] at h_add
    linarith
  refine hball_tend.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  set Ω := {x : ℝ | 0 < u₀ x}
  have hunion : Metric.ball barX δ = (Ω ∩ Metric.ball barX δ) ∪ (Ωᶜ ∩ Metric.ball barX δ) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  have hdisj : Disjoint (Ω ∩ Metric.ball barX δ) (Ωᶜ ∩ Metric.ball barX δ) := by
    rw [disjoint_left]; intro x hx1 hx2; exact hx2.1 hx1.1
  have hΩc_meas : MeasurableSet (Ωᶜ ∩ Metric.ball barX δ) :=
    hΩ_open.isClosed_compl.measurableSet.inter
      (Metric.isOpen_ball (x := barX) (ε := δ)).measurableSet
  have hzero : ∫ x in Ωᶜ ∩ Metric.ball barX δ, u t x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have hx0 : u₀ x = 0 := le_antisymm (not_lt.mp hx.1) (hu.nonneg_initial x)
    rw [semiExplicit_formula zero_le_one hu t ht x, hx0, zero_mul]
  conv_lhs => rw [hunion]
  rw [setIntegral_union hdisj hΩc_meas (hu.integrable ht).integrableOn
    (hu.integrable ht).integrableOn, hzero, add_zero]

/-- **Infinite-time blowup near a Dirac concentration peak**: whenever `solFiniteMeasure hu t`
converges weakly in `FiniteMeasure ℝ` to `barRho • δ_{barX}` with `0 < barRho`, `u t` must
exceed every threshold `M` somewhere inside every punctured ball `Metric.ball barX δ \ {barX}`
for all sufficiently large `t`. -/
theorem blowup_near_peak {b d : ℝ → ℝ} {c₀ barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u)
    (h_rho_pos : 0 < barRho)
    (hweak : Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure barRho barX))) :
    ∀ δ > 0, ∀ M : ℝ, ∀ᶠ t in atTop,
      ∃ x ∈ Metric.ball barX δ \ {barX}, M < u t x := by
  intro δ hδ M
  set M₀ := max M 0 + 1
  have hM₀_pos : 0 < M₀ := by positivity
  have hM_lt : M < M₀ := by dsimp [M₀]; linarith [le_max_left M 0]
  set δ' := min (δ / 2) (barRho / (4 * M₀))
  have hδ'_pos : 0 < δ' := lt_min (half_pos hδ) (div_pos h_rho_pos (by positivity))
  have hδ'_lt : δ' < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let f : ℝ → ℝ := fun x ↦ max 0 (1 - |x - barX| / δ')
  have hf_cont : Continuous f :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const _))
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ le_max_left _ _
  have hf_le1 : ∀ x, f x ≤ 1 := fun x ↦
    max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _) hδ'_pos.le))
  let φ : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ 1 fun x y ↦ by
    change |f x - f y| ≤ 1
    rw [abs_le]
    constructor <;> linarith [hf_nn x, hf_nn y, hf_le1 x, hf_le1 y]
  have hφ_at : φ barX = 1 := by simp [φ, f, abs_zero, zero_div]
  have hφ_compl : ∀ x ∉ Metric.ball barX δ', φ x = 0 := fun x hx ↦ by
    have hge : δ' ≤ |x - barX| := by
      simpa only [Metric.mem_ball, Real.dist_eq, not_lt] using hx
    have hdiv : 1 ≤ |x - barX| / δ' := (one_le_div hδ'_pos).mpr hge
    simp only [φ, f, BoundedContinuousFunction.mkOfBound_coe, ContinuousMap.coe_mk,
      max_eq_left_iff]
    linarith
  have h_lim := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) φ
  have hcongr : (fun t ↦ ∫ x, φ x ∂(solFiniteMeasure hu t : Measure ℝ)) =ᶠ[atTop]
      fun t ↦ ∫ x, φ x * u t x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact integral_solFiniteMeasure_of_nonneg hu ht φ
  rw [tendsto_congr' hcongr, integral_scaledDiracFiniteMeasure h_rho_pos.le barX φ,
    hφ_at, mul_one] at h_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    h_lim.eventually (lt_mem_nhds (half_lt_self h_rho_pos))] with t ht hgt
  by_contra hno
  have hle_pt : ∀ x ∈ Metric.ball barX δ' \ {barX}, φ x * u t x ≤ M₀ := fun x hx ↦ by
    have hx' : x ∈ Metric.ball barX δ \ {barX} :=
      ⟨Metric.ball_subset_ball hδ'_lt.le hx.1, hx.2⟩
    have hu_le : u t x ≤ M := not_lt.mp fun hlt ↦ hno ⟨x, hx', hlt⟩
    calc φ x * u t x ≤ 1 * u t x := mul_le_mul_of_nonneg_right (hf_le1 x) (hu.nonneg ht x)
      _ = u t x := one_mul _
      _ ≤ M₀ := hu_le.trans hM_lt.le
  have hφ_int : Integrable (fun x ↦ φ x * u t x) volume :=
    (hu.integrable ht).bdd_mul φ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        have hfx : φ x = f x := rfl
        rw [Real.norm_eq_abs, hfx, abs_of_nonneg (hf_nn x)]
        exact hf_le1 x)
  have hint_eq : ∫ x, φ x * u t x = ∫ x in Metric.ball barX δ' \ {barX}, φ x * u t x := by
    have h1 : ∫ x in Metric.ball barX δ', φ x * u t x = ∫ x, φ x * u t x :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
        rw [hφ_compl x hx, zero_mul]
    have hunion : Metric.ball barX δ' = (Metric.ball barX δ' \ {barX}) ∪ {barX} := by
      ext x
      simp only [mem_union, Set.mem_sdiff, mem_singleton_iff]
      constructor
      · intro hx; exact by_cases (fun heq ↦ Or.inr heq) (fun hne ↦ Or.inl ⟨hx, hne⟩)
      · rintro (⟨hx, _⟩ | rfl); exacts [hx, Metric.mem_ball_self hδ'_pos]
    have hzero : ∫ x in ({barX} : Set ℝ), φ x * u t x = 0 := by
      have hμ : volume.restrict ({barX} : Set ℝ) = 0 :=
        Measure.restrict_eq_zero.mpr (measure_singleton barX)
      simp [hμ]
    rw [← h1]
    conv_lhs => rw [hunion]
    rw [setIntegral_union disjoint_sdiff_self_left (measurableSet_singleton _)
      hφ_int.integrableOn hφ_int.integrableOn, hzero, add_zero]
  have hS_meas : MeasurableSet (Metric.ball barX δ' \ {barX}) :=
    Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _)
  have hS_fin : volume (Metric.ball barX δ' \ {barX}) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
      (measure_mono Set.sdiff_subset)
  have hmono : ∫ x in Metric.ball barX δ' \ {barX}, φ x * u t x ≤
      ∫ _ in Metric.ball barX δ' \ {barX}, M₀ :=
    setIntegral_mono_on hφ_int.integrableOn (integrableOn_const hS_fin) hS_meas hle_pt
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
  have hvol : (volume.real (Metric.ball barX δ' \ {barX})) ≤ 2 * δ' := by
    have hm := measureReal_mono
      (Set.sdiff_subset : Metric.ball barX δ' \ {barX} ⊆ Metric.ball barX δ')
      (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)
    rw [measureReal_def, measureReal_def, Real.volume_ball, ENNReal.toReal_ofReal (by linarith)]
      at hm
    exact hm
  have hle_half : ∫ x, φ x * u t x ≤ barRho / 2 := by
    calc ∫ x, φ x * u t x = ∫ x in Metric.ball barX δ' \ {barX}, φ x * u t x := hint_eq
      _ ≤ M₀ * volume.real (Metric.ball barX δ' \ {barX}) := hmono
      _ ≤ M₀ * (2 * δ') := mul_le_mul_of_nonneg_left hvol hM₀_pos.le
      _ ≤ M₀ * (2 * (barRho / (4 * M₀))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
            hM₀_pos.le
      _ = barRho / 2 := by field_simp [hM₀_pos.ne']; ring
  linarith

/-- **Failure of uniform convergence under Dirac concentration**: if `solFiniteMeasure hu t`
converges weakly to `barRho • δ_{barX}` (`0 < barRho`) and `u t x → 0` pointwise on a punctured
ball `Metric.ball barX δ₀ \ {barX} ⊆ s`, then `u t` cannot converge uniformly on `s` to any limit
function `g : ℝ → ℝ`. -/
theorem not_tendstoUniformlyOn_of_dirac_concentration {b d : ℝ → ℝ} {c₀ barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d c₀ u₀ u)
    (h_rho_pos : 0 < barRho)
    (hweak : Tendsto (solFiniteMeasure hu) atTop (𝓝 (scaledDiracFiniteMeasure barRho barX)))
    {s : Set ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hs : Metric.ball barX δ₀ \ {barX} ⊆ s)
    (hpt : ∀ x ∈ Metric.ball barX δ₀ \ {barX}, Tendsto (fun t ↦ u t x) atTop (𝓝 0))
    (g : ℝ → ℝ) :
    ¬ TendstoUniformlyOn (fun t x ↦ u t x) g atTop s := by
  intro hg
  have hg_zero : ∀ x ∈ Metric.ball barX δ₀ \ {barX}, g x = 0 := fun x hx ↦
    tendsto_nhds_unique (hg.tendsto_at (hs hx)) (hpt x hx)
  have hunif := (Metric.tendstoUniformlyOn_iff.mp hg) 1 zero_lt_one
  have hblow := blowup_near_peak hu h_rho_pos hweak δ₀ hδ₀ 1
  obtain ⟨_, hx, hgt⟩ := (hunif.and hblow).exists
  obtain ⟨x, hx_mem, hux_gt⟩ := hgt
  have hdist := hx x (hs hx_mem)
  rw [hg_zero x hx_mem, Real.dist_eq, zero_sub, abs_neg, abs_lt] at hdist
  linarith

/-- **Boundary blowup and everywhere extinction** (`\label{th2}`, Abstract, Item (iii)): when
`Ω := {x | 0 < u₀ x}` is open and the unique strict maximizer `barX` of `b / d` on `closure Ω`
lies on `frontier Ω`:
1. `u t x → 0` pointwise for every `x ∈ ℝ` (including `x = barX`, since `barX ∉ Ω`);
2. for every `δ > 0` and `M : ℝ`, `u t` eventually exceeds `M` inside `Ω ∩ Metric.ball barX δ`;
3. `u t` fails to converge uniformly on `{x : ℝ | x ≠ barX}` to any function `g : ℝ → ℝ`. -/
theorem boundary_blowup {b d : ℝ → ℝ}
    {b_m b_M d_m d_M barX barRho : ℝ}
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hu : IsSelectionSolution b d 1 u₀ u)
    (hb_cont : Continuous b) (hd_cont : Continuous d)
    (hbm : 0 < b_m) (hb_lower : ∀ x, b_m < b x) (hb_upper : ∀ x, b x < b_M)
    (hdm : 0 < d_m) (hd_lower : ∀ x, d_m < d x) (hd_upper : ∀ x, d x < d_M)
    (hΩ_open : IsOpen {x : ℝ | 0 < u₀ x})
    (h_barX_front : barX ∈ frontier {x : ℝ | 0 < u₀ x})
    (h_max : ∀ x ∈ closure {x : ℝ | 0 < u₀ x}, x ≠ barX → b x / d x < b barX / d barX)
    (h_rho_pos : 0 < barRho) (h_rho : barRho * (1 + barRho) = b barX / d barX)
    (h_tail : ¬ Bornology.IsBounded {x : ℝ | 0 < u₀ x} →
      ∃ R > 0, ∃ δ > 0, ∃ α < 0,
        ∀ r ∈ Ioo (barRho - δ) (barRho + δ), ∀ x, R ≤ |x| → fitness b d 1 x r ≤ α) :
    (∀ x : ℝ, Tendsto (fun t ↦ u t x) atTop (𝓝 0)) ∧
      (∀ δ > 0, ∀ M : ℝ, ∀ᶠ t in atTop,
        ∃ x ∈ {x : ℝ | 0 < u₀ x} ∩ Metric.ball barX δ, M < u t x) ∧
      ∀ g : ℝ → ℝ, ¬ TendstoUniformlyOn (fun t x ↦ u t x) g atTop {x : ℝ | x ≠ barX} := by
  obtain ⟨_, hweak, _, hpt⟩ := boundary_concentration hu hb_cont hd_cont hbm hb_lower hb_upper
    hdm hd_lower hd_upper hΩ_open h_barX_front h_max h_rho_pos h_rho h_tail
  refine ⟨fun x ↦ ?_, fun δ hδ M ↦ ?_, ?_⟩
  · rcases eq_or_ne x barX with heq | hne
    · subst x
      have hnot : barX ∉ {x : ℝ | 0 < u₀ x} := fun hmem ↦
        (mem_interior_iff_notMem_frontier hmem).mp (hΩ_open.interior_eq.symm ▸ hmem) h_barX_front
      have hu0 : u₀ barX = 0 := le_antisymm (not_lt.mp hnot) (hu.nonneg_initial barX)
      have hu_ev : (fun t ↦ u t barX) =ᶠ[atTop] fun _ ↦ 0 := by
        filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        rw [semiExplicit_formula zero_le_one hu t ht barX, hu0, zero_mul]
      exact tendsto_const_nhds.congr' hu_ev.symm
    · exact hpt x hne
  · filter_upwards [eventually_ge_atTop (0 : ℝ),
      blowup_near_peak hu h_rho_pos hweak δ hδ (max M 0)] with t ht ⟨x, hx_ball, hgt⟩
    have hpos : 0 < u t x := lt_of_le_of_lt (le_max_right M 0) hgt
    have hx_supp : x ∈ {x : ℝ | 0 < u₀ x} := by
      have hcons := support_conservation zero_le_one hu t ht
      change x ∈ {x : ℝ | 0 < u t x} at hpos
      rwa [hcons] at hpos
    exact ⟨x, ⟨hx_supp, hx_ball.1⟩, lt_of_le_of_lt (le_max_left M 0) hgt⟩
  · exact not_tendstoUniformlyOn_of_dirac_concentration hu h_rho_pos hweak zero_lt_one
      (fun _ hx ↦ hx.2) (fun x hx ↦ hpt x hx.2)

end PeakAndDiracLimit

end Papers.arxiv_2407_00354
