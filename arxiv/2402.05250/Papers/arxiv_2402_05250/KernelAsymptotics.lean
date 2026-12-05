module

/- Source paper attribution (adapted work):
Title: Time-fractional Allen-Cahn equations versus powers of the mean curvature
Authors: Serena Dipierro, Matteo Novaga, Enrico Valdinoci
Source: arXiv:2402.05250v2 (2024-03-28), https://arxiv.org/abs/2402.05250
Copyright: Copyright (c) 2024 Serena Dipierro, Matteo Novaga, Enrico Valdinoci
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_05250.SphereEvolution

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Time-Fractional Kernel Integral Asymptotics

Formalization of the Caputo-type time-fractional kernel integral along the shrinking spherical
layer profile $v_\varepsilon(r, t) = \gamma((r - \varphi_0(t)) / \varepsilon)$,
$$I_\varepsilon(r, t) = \int_0^t \frac{\dot\varphi_0(\tau)}{(t - \tau)^\alpha}
  \gamma'\!\left(\frac{r - \varphi_0(\tau)}{\varepsilon}\right) d\tau,$$
its integrability on $(0, t)$ for $0 \le t < T_*$ and $\alpha \in (0, 1)$, the $\varepsilon^\mu$
transition window $\mathcal{I} = \{\tau \in (0, t) \mid |\varphi_0(\tau) - r| < \varepsilon^\mu\}$,
and the three-regime asymptotic expansion as $\varepsilon \to 0^+$:
1. $r < \varphi_0(t)$: exponential decay and super-polynomial smallness $\mathcal{R}_\varepsilon$;
2. $r > \varphi_0(t)$: localization to the transition window up to $\mathcal{R}_\varepsilon$ and
   $O(\varepsilon^\mu)$ bound for every $\mu \in (0, 1)$;
3. $r = \varphi_0(t)$: change of variables $\sigma = (\varphi_0(t) - \varphi_0(\tau)) / \varepsilon$
   and matched asymptotic formula $-c_\alpha \varepsilon^{1 - \alpha} |\dot\varphi_0(t)|^\alpha +
   O(\varepsilon)$.

## Main declarations

- `Papers.arxiv_2402_05250.timeFracKernelIntegral`: the kernel integral on $(0, t)$, with
  `timeFracKernelIntegral_def`, `integrableOn_timeFracKernel`, and
  `timeFracKernelIntegral_eq_intervalIntegral`.
- `Papers.arxiv_2402_05250.transitionWindow`: the $\varepsilon^\mu$-transition window inside
  $(0, t)$, with `transitionWindow_def`, `mem_transitionWindow_iff`, and
  `transitionWindow_eq_Ioo_inv`.
- Sub-interface regime ($r < \varphi_0(t)$): `timeFracKernelIntegral_lt_exp_bound` and
  `isSuperPolySmall_timeFracKernelIntegral_of_lt`.
- Super-interface regime ($r > \varphi_0(t)$):
  `isSuperPolySmall_timeFracKernelIntegral_sub_transitionWindow` and
  `timeFracKernelIntegral_gt_isBigO`.
- Matched-interface regime ($r = \varphi_0(t)$): `timeFracKernelIntegral_eq_change_of_variables`
  and `timeFracKernelIntegral_eq_isBigO`.

## Source correspondence

* `main.tex` (`arXiv:2402.05250v2`, 2024-03-28):
  - Kernel integral asymptotic expansion Eq. (2.5) (lines 214-283):
    `timeFracKernelIntegral`, `integrableOn_timeFracKernel`, `timeFracKernelIntegral_lt_exp_bound`,
    `isSuperPolySmall_timeFracKernelIntegral_of_lt`, `timeFracKernelIntegral_gt_isBigO`,
    `timeFracKernelIntegral_eq_change_of_variables`, `timeFracKernelIntegral_eq_isBigO`.
  - Transition-window localization Eq. (2.6) (lines 227-243): `transitionWindow`,
    `transitionWindow_eq_Ioo_inv`, `isSuperPolySmall_timeFracKernelIntegral_sub_transitionWindow`.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2402_05250

section KernelDefinitionAndIntegrability

/-- The Caputo-type time-fractional kernel integral along the shrinking spherical layer:
$\int_0^t \frac{\dot\varphi_0(\tau)}{(t - \tau)^\alpha}
\gamma'\!\left(\frac{r - \varphi_0(\tau)}{\varepsilon}\right) d\tau$. -/
noncomputable def timeFracKernelIntegral (n : ℕ) (α r t ε : ℝ) : ℝ :=
  ∫ τ in Set.Ioo 0 t,
    (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
      deriv standingWave ((r - sphereRadius n α τ) / ε)

/-- Unfolding identity for `Papers.arxiv_2402_05250.timeFracKernelIntegral`. -/
lemma timeFracKernelIntegral_def (n : ℕ) (α r t ε : ℝ) :
    timeFracKernelIntegral n α r t ε =
      ∫ τ in Set.Ioo 0 t,
        (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε) :=
  rfl

private lemma continuous_deriv_standingWave : Continuous (deriv standingWave) := by
  rw [show deriv standingWave = fun x ↦ (Real.sqrt 2)⁻¹ * (1 - standingWave x ^ 2) from
    funext deriv_standingWave]
  exact continuous_const.mul
    (continuous_const.sub ((contDiff_standingWave (n := 0)).continuous.pow 2))

private lemma integrableOn_sub_rpow_Ioo {t α : ℝ} (ht0 : 0 < t) (hα1 : α < 1) :
    MeasureTheory.IntegrableOn (fun τ ↦ (t - τ) ^ (-α)) (Set.Ioo 0 t) := by
  have h1 : MeasureTheory.IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Set.Ioo 0 t) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff ht0).mpr (by linarith)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ x ^ (-α)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mpr h1
  have h3 : IntervalIntegrable (fun τ : ℝ ↦ (t - τ) ^ (-α)) volume (t - 0) (t - t) :=
    h2.comp_sub_left t
  rw [sub_zero, sub_self] at h3
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le ht0.le).mp h3.symm

private lemma abs_deriv_sphereRadius_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {τ t : ℝ} (hτt : τ ≤ t) (ht : t < extinctionTime n α) :
    |deriv (sphereRadius n α) τ| ≤ |deriv (sphereRadius n α) t| := by
  have hτ : τ < extinctionTime n α := hτt.trans_lt ht
  have hC : 0 < structuralSpeedConstant n α := structuralSpeedConstant_pos hn hα1
  have hφt_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  have hφτ_pos : 0 < sphereRadius n α τ := sphereRadius_pos hn hα0 hα1 hτ
  have hφ_le : sphereRadius n α t ≤ sphereRadius n α τ :=
    (strictAntiOn_sphereRadius hn hα0 hα1).antitoneOn
      (Set.mem_Iic.mpr hτ.le) (Set.mem_Iic.mpr ht.le) hτt
  have hpow_le : sphereRadius n α t ^ (1 / α) ≤ sphereRadius n α τ ^ (1 / α) :=
    Real.rpow_le_rpow hφt_pos.le hφ_le (div_nonneg zero_le_one hα0.le)
  have hpow_pos : 0 < sphereRadius n α t ^ (1 / α) := Real.rpow_pos_of_pos hφt_pos _
  have hpowτ_pos : 0 < sphereRadius n α τ ^ (1 / α) := Real.rpow_pos_of_pos hφτ_pos _
  rw [deriv_sphereRadius_eq_ode hn hα0 hα1 hτ, deriv_sphereRadius_eq_ode hn hα0 hα1 ht,
    neg_div, neg_div, abs_neg, abs_neg, abs_of_pos (div_pos hC hpowτ_pos),
    abs_of_pos (div_pos hC hpow_pos)]
  exact div_le_div_of_nonneg_left hC.le hpow_pos hpow_le

private lemma continuousOn_deriv_sphereRadius {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) :
    ContinuousOn (deriv (sphereRadius n α)) (Set.Iic t) := by
  have hcont_phi : ContinuousOn (sphereRadius n α) (Set.Iic t) :=
    (continuousOn_sphereRadius hn hα0 hα1).mono (Set.Iic_subset_Iic.mpr ht.le)
  have hcont_rhs : ContinuousOn
      (fun τ ↦ -structuralSpeedConstant n α / sphereRadius n α τ ^ (1 / α)) (Set.Iic t) := by
    refine continuousOn_const.div (hcont_phi.rpow_const fun τ hτ ↦ Or.inl ?_) fun τ hτ ↦ ?_
    · exact (sphereRadius_pos hn hα0 hα1 ((Set.mem_Iic.mp hτ).trans_lt ht)).ne'
    · exact (Real.rpow_pos_of_pos
        (sphereRadius_pos hn hα0 hα1 ((Set.mem_Iic.mp hτ).trans_lt ht)) _).ne'
  refine hcont_rhs.congr fun τ hτ ↦ ?_
  exact deriv_sphereRadius_eq_ode hn hα0 hα1 ((Set.mem_Iic.mp hτ).trans_lt ht)

private lemma integrableOn_deriv_sphereRadius_div_sub_rpow {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) :
    MeasureTheory.IntegrableOn
      (fun τ ↦ deriv (sphereRadius n α) τ / (t - τ) ^ α) (Set.Ioo 0 t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [MeasureTheory.integrableOn_empty]
  · have hcont_deriv : ContinuousOn (deriv (sphereRadius n α)) (Set.Ioo 0 t) :=
      (continuousOn_deriv_sphereRadius hn hα0 hα1 ht).mono fun _ h ↦ h.2.le
    have hcont_den : ContinuousOn (fun τ ↦ (t - τ) ^ α) (Set.Ioo 0 t) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const fun τ hτ ↦
        Or.inl (sub_pos.mpr (Set.mem_Ioo.mp hτ).2).ne'
    have hcont : ContinuousOn (fun τ ↦ deriv (sphereRadius n α) τ / (t - τ) ^ α)
        (Set.Ioo 0 t) := by
      refine hcont_deriv.div hcont_den fun τ hτ ↦ ?_
      exact (Real.rpow_pos_of_pos (sub_pos.mpr (Set.mem_Ioo.mp hτ).2) α).ne'
    have hdom : MeasureTheory.IntegrableOn
        (fun τ ↦ |deriv (sphereRadius n α) t| * (t - τ) ^ (-α)) (Set.Ioo 0 t) :=
      (integrableOn_sub_rpow_Ioo ht_pos hα1).const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hsub_pos : 0 < t - τ := sub_pos.mpr hτ.2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hsub_pos α), div_eq_mul_inv,
      ← Real.rpow_neg hsub_pos.le]
    exact mul_le_mul_of_nonneg_right (abs_deriv_sphereRadius_le hn hα0 hα1 hτ.2.le ht)
      (Real.rpow_nonneg hsub_pos.le (-α))

/-- Integrability of the time-fractional kernel integrand on $(0, t)$ for $n \ge 2$,
$\alpha \in (0, 1)$, and $0 \le t < T_*$. -/
lemma integrableOn_timeFracKernel {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) (r ε : ℝ) :
    MeasureTheory.IntegrableOn
      (fun τ ↦ (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
        deriv standingWave ((r - sphereRadius n α τ) / ε))
      (Set.Ioo 0 t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [MeasureTheory.integrableOn_empty]
  · have hcont_phi : ContinuousOn (sphereRadius n α) (Set.Ioo 0 t) :=
      (continuousOn_sphereRadius hn hα0 hα1).mono fun _ h ↦ le_trans h.2.le ht.le
    have hcont_deriv : ContinuousOn (deriv (sphereRadius n α)) (Set.Ioo 0 t) :=
      (continuousOn_deriv_sphereRadius hn hα0 hα1 ht).mono fun _ h ↦ h.2.le
    have hcont_den : ContinuousOn (fun τ ↦ (t - τ) ^ α) (Set.Ioo 0 t) :=
      (continuous_const.sub continuous_id).continuousOn.rpow_const fun τ hτ ↦
        Or.inl (sub_pos.mpr (Set.mem_Ioo.mp hτ).2).ne'
    have hcont_sw : ContinuousOn (fun τ ↦ deriv standingWave ((r - sphereRadius n α τ) / ε))
        (Set.Ioo 0 t) :=
      continuous_deriv_standingWave.comp_continuousOn
        ((continuousOn_const.sub hcont_phi).div_const ε)
    have hcont : ContinuousOn
        (fun τ ↦ (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε))
        (Set.Ioo 0 t) :=
      (hcont_deriv.div hcont_den fun τ hτ ↦
        (Real.rpow_pos_of_pos (sub_pos.mpr (Set.mem_Ioo.mp hτ).2) α).ne').mul hcont_sw
    have hdom : MeasureTheory.IntegrableOn
        (fun τ ↦ deriv standingWave 0 * ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖)
        (Set.Ioo 0 t) :=
      (integrableOn_deriv_sphereRadius_div_sub_rpow hn hα0 hα1 ht_pos.le ht).norm.const_mul _
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ _
    rw [norm_mul, Real.norm_of_nonneg (deriv_standingWave_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (deriv_standingWave_le_zero _) (norm_nonneg _)

/-- Equivalence between the $(0, t)$ set-integral and interval-integral formulations of
`Papers.arxiv_2402_05250.timeFracKernelIntegral` for $0 \le t$. -/
lemma timeFracKernelIntegral_eq_intervalIntegral (n : ℕ) (α r : ℝ) {t : ℝ} (ht0 : 0 ≤ t)
    (ε : ℝ) :
    timeFracKernelIntegral n α r t ε =
      ∫ τ in (0 : ℝ)..t,
        (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε) := by
  rw [timeFracKernelIntegral_def, intervalIntegral.integral_of_le ht0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

end KernelDefinitionAndIntegrability

section TransitionWindow

/-- The $\varepsilon^\mu$-transition window inside $(0, t)$ around the radius $r$:
$\mathcal{I} = \{\tau \in (0, t) \mid |\varphi_0(\tau) - r| < \varepsilon^\mu\}$. -/
def transitionWindow (n : ℕ) (α r t μ ε : ℝ) : Set ℝ :=
  {τ ∈ Set.Ioo 0 t | |sphereRadius n α τ - r| < ε ^ μ}

/-- Unfolding identity for `Papers.arxiv_2402_05250.transitionWindow`. -/
lemma transitionWindow_def (n : ℕ) (α r t μ ε : ℝ) :
    transitionWindow n α r t μ ε = {τ ∈ Set.Ioo 0 t | |sphereRadius n α τ - r| < ε ^ μ} :=
  rfl

/-- Membership characterization for `Papers.arxiv_2402_05250.transitionWindow`. -/
@[simp, grind =]
lemma mem_transitionWindow_iff (n : ℕ) (α r t μ ε τ : ℝ) :
    τ ∈ transitionWindow n α r t μ ε ↔
      0 < τ ∧ τ < t ∧ |sphereRadius n α τ - r| < ε ^ μ := by
  rw [transitionWindow_def]
  simp only [Set.mem_ofPred_eq, Set.mem_Ioo, and_assoc]

private lemma measurableSet_transitionWindow {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) (r μ ε : ℝ) :
    MeasurableSet (transitionWindow n α r t μ ε) := by
  have hcont_phi : ContinuousOn (sphereRadius n α) (Set.Ioo 0 t) :=
    (continuousOn_sphereRadius hn hα0 hα1).mono fun _ h ↦ le_trans h.2.le ht.le
  have hcont : ContinuousOn (fun τ ↦ |sphereRadius n α τ - r|) (Set.Ioo 0 t) :=
    (hcont_phi.sub continuousOn_const).abs
  have hopen : IsOpen (transitionWindow n α r t μ ε) := by
    rw [show transitionWindow n α r t μ ε =
        Set.Ioo 0 t ∩ (fun τ ↦ |sphereRadius n α τ - r|) ⁻¹' Set.Iio (ε ^ μ) from rfl]
    exact hcont.isOpen_inter_preimage isOpen_Ioo isOpen_Iio
  exact hopen.measurableSet

private lemma tendsto_rpow_nhdsGT_zero {μ : ℝ} (hμ : 0 < μ) :
    Filter.Tendsto (fun ε : ℝ ↦ ε ^ μ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hca : ContinuousAt (fun ε : ℝ ↦ ε ^ μ) 0 := continuousAt_id.rpow_const (Or.inr hμ.le)
  have htend : Filter.Tendsto (fun ε : ℝ ↦ ε ^ μ) (nhds 0) (nhds ((0 : ℝ) ^ μ)) := hca.tendsto
  rw [Real.zero_rpow hμ.ne'] at htend
  exact htend.mono_left nhdsWithin_le_nhds

/-- For $0 < t < T_*$, $\varphi_0(t) < r < 1$, and $\mu > 0$, the transition window agrees
eventually as $\varepsilon \to 0^+$ with the inverse-radius open interval
$(\psi_0(r + \varepsilon^\mu), \psi_0(r - \varepsilon^\mu))$. -/
lemma transitionWindow_eq_Ioo_inv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {r : ℝ} (hr_lo : sphereRadius n α t < r)
    (hr_hi : r < 1) {μ : ℝ} (hμ : 0 < μ) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
      transitionWindow n α r t μ ε =
        Set.Ioo (sphereRadiusInv n α (r + ε ^ μ)) (sphereRadiusInv n α (r - ε ^ μ)) := by
  let δ : ℝ := min (r - sphereRadius n α t) (1 - r)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hr_lo) (sub_pos.mpr hr_hi)
  have hev := (tendsto_rpow_nhdsGT_zero hμ).eventually (Iio_mem_nhds hδ)
  filter_upwards [hev, self_mem_nhdsWithin] with ε hε_lt (hε_pos : 0 < ε)
  have hpow_pos : 0 < ε ^ μ := Real.rpow_pos_of_pos hε_pos μ
  have h_lo : sphereRadius n α t < r - ε ^ μ := by
    have := lt_of_lt_of_le hε_lt (min_le_left _ _)
    linarith
  have h_hi : r + ε ^ μ < 1 := by
    have := lt_of_lt_of_le hε_lt (min_le_right _ _)
    linarith
  have hφt_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  have hr_sub_pos : 0 < r - ε ^ μ := hφt_pos.trans h_lo
  have hanti_inv := strictAntiOn_sphereRadiusInv hn hα0 hα1
  have hanti_phi := strictAntiOn_sphereRadius hn hα0 hα1
  have hinv_1 : sphereRadiusInv n α 1 = 0 := by
    rw [← sphereRadius_zero n α]
    exact sphereRadiusInv_sphereRadius hn hα0 hα1 le_rfl (extinctionTime_pos hn hα0 hα1).le
  have hinv_t : sphereRadiusInv n α (sphereRadius n α t) = t :=
    sphereRadiusInv_sphereRadius hn hα0 hα1 ht0.le ht.le
  ext τ
  rw [mem_transitionWindow_iff, Set.mem_Ioo]
  constructor
  · rintro ⟨hτ0, hτt, hdist⟩
    rw [abs_sub_lt_iff] at hdist
    have hτ_inv : sphereRadiusInv n α (sphereRadius n α τ) = τ :=
      sphereRadiusInv_sphereRadius hn hα0 hα1 hτ0.le (hτt.le.trans ht.le)
    have hφτ_pos : 0 < sphereRadius n α τ := sphereRadius_pos hn hα0 hα1 (hτt.trans ht)
    refine ⟨?_, ?_⟩
    · rw [← hτ_inv]
      exact hanti_inv (Set.mem_Ici.mpr hφτ_pos.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
    · rw [← hτ_inv]
      exact hanti_inv (Set.mem_Ici.mpr hr_sub_pos.le) (Set.mem_Ici.mpr hφτ_pos.le)
        (by linarith)
  · rintro ⟨h1, h2⟩
    have h_zero_lt : 0 < sphereRadiusInv n α (r + ε ^ μ) := by
      rw [← hinv_1]
      exact hanti_inv (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr zero_le_one) h_hi
    have h_lt_t : sphereRadiusInv n α (r - ε ^ μ) < t := by
      rw [← hinv_t]
      exact hanti_inv (Set.mem_Ici.mpr hφt_pos.le) (Set.mem_Ici.mpr hr_sub_pos.le) h_lo
    have hτ0 : 0 < τ := h_zero_lt.trans h1
    have hτt : τ < t := h2.trans h_lt_t
    have hinv_hi_mem : sphereRadiusInv n α (r + ε ^ μ) ∈ Set.Iic (extinctionTime n α) :=
      Set.mem_Iic.mpr ((h1.trans hτt).le.trans ht.le)
    have hinv_lo_mem : sphereRadiusInv n α (r - ε ^ μ) ∈ Set.Iic (extinctionTime n α) :=
      Set.mem_Iic.mpr (h_lt_t.le.trans ht.le)
    have hτ_mem : τ ∈ Set.Iic (extinctionTime n α) := Set.mem_Iic.mpr (hτt.le.trans ht.le)
    have h_phi_lo : r - ε ^ μ < sphereRadius n α τ := by
      have hsub := hanti_phi hτ_mem hinv_lo_mem h2
      rwa [sphereRadius_sphereRadiusInv hn hα0 hα1 hr_sub_pos.le (by linarith)] at hsub
    have h_phi_hi : sphereRadius n α τ < r + ε ^ μ := by
      have hsub := hanti_phi hinv_hi_mem hτ_mem h1
      rwa [sphereRadius_sphereRadiusInv hn hα0 hα1 (by linarith) h_hi.le] at hsub
    refine ⟨hτ0, hτt, ?_⟩
    rw [abs_sub_lt_iff]
    constructor <;> linarith

end TransitionWindow

section SubInterfaceRegime

/-- Sub-interface ($r < \varphi_0(t)$) exponential decay bound for the time-fractional kernel
integral: there exists $C \ge 0$ such that
$|I_\varepsilon(r, t)| \le C \exp(-(\varphi_0(t) - r) / (\sqrt{2}\,\varepsilon))$ for all
$\varepsilon > 0$. -/
theorem timeFracKernelIntegral_lt_exp_bound {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {r : ℝ}
    (hr : r < sphereRadius n α t) :
    ∃ C ≥ 0, ∀ ε > 0,
      |timeFracKernelIntegral n α r t ε| ≤
        C * Real.exp (-(sphereRadius n α t - r) / (Real.sqrt 2 * ε)) := by
  let K : ℝ := ∫ τ in Set.Ioo 0 t, ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖
  have hK_int : MeasureTheory.IntegrableOn
      (fun τ ↦ ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖) (Set.Ioo 0 t) :=
    (integrableOn_deriv_sphereRadius_div_sub_rpow hn hα0 hα1 ht0.le ht).norm
  have hK_nonneg : 0 ≤ K := MeasureTheory.integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨2 * Real.sqrt 2 * K, by positivity, fun ε hε ↦ ?_⟩
  let a₀ : ℝ := sphereRadius n α t - r
  have ha₀ : 0 < a₀ := sub_pos.mpr hr
  have h_int := integrableOn_timeFracKernel hn hα0 hα1 ht0.le ht r ε
  have h_bound : ∀ τ ∈ Set.Ioo 0 t,
      ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε)‖ ≤
        ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
          (2 * Real.sqrt 2 * Real.exp (-a₀ / (Real.sqrt 2 * ε))) := by
    intro τ hτ
    have hφ_lt : sphereRadius n α t < sphereRadius n α τ :=
      (sphereRadius_order_chain hn hα0 hα1 hτ.1 hτ.2 ht).2.2.1
    have hneg : (r - sphereRadius n α τ) / ε < -(a₀ / ε) := by
      rw [← neg_div]
      refine div_lt_div_of_pos_right ?_ hε
      dsimp [a₀]
      linarith
    have habs_ge : a₀ / ε ≤ |(r - sphereRadius n α τ) / ε| := by
      have harg_neg : (r - sphereRadius n α τ) / ε < 0 :=
        hneg.trans (neg_lt_zero.mpr (div_pos ha₀ hε))
      rw [abs_of_neg harg_neg]
      linarith
    have hexp_arg : -|(r - sphereRadius n α τ) / ε| / Real.sqrt 2 ≤ -a₀ / (Real.sqrt 2 * ε) := by
      have h1 : -(a₀ / ε) / Real.sqrt 2 = -a₀ / (Real.sqrt 2 * ε) := by
        ring
      rw [← h1]
      exact div_le_div_of_nonneg_right (neg_le_neg habs_ge) (Real.sqrt_nonneg 2)
    have hsw : deriv standingWave ((r - sphereRadius n α τ) / ε) ≤
        2 * Real.sqrt 2 * Real.exp (-a₀ / (Real.sqrt 2 * ε)) := by
      refine (deriv_standingWave_le_exp_div_sqrt _).trans ?_
      gcongr
    rw [norm_mul, Real.norm_of_nonneg (deriv_standingWave_pos _).le]
    exact mul_le_mul_of_nonneg_left hsw (norm_nonneg _)
  have hnorm_le : |timeFracKernelIntegral n α r t ε| ≤
      ∫ τ in Set.Ioo 0 t,
        ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε)‖ := by
    rw [timeFracKernelIntegral_def, ← Real.norm_eq_abs]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hmono : (∫ τ in Set.Ioo 0 t,
        ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε)‖) ≤
      ∫ τ in Set.Ioo 0 t,
        ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
          (2 * Real.sqrt 2 * Real.exp (-a₀ / (Real.sqrt 2 * ε))) := by
    refine MeasureTheory.setIntegral_mono_on h_int.norm (hK_int.mul_const _) measurableSet_Ioo
      h_bound
  have hrhs : (∫ τ in Set.Ioo 0 t,
        ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
          (2 * Real.sqrt 2 * Real.exp (-a₀ / (Real.sqrt 2 * ε)))) =
      (2 * Real.sqrt 2 * K) * Real.exp (-a₀ / (Real.sqrt 2 * ε)) := by
    rw [MeasureTheory.integral_mul_const]
    dsimp [K]
    ring
  exact hnorm_le.trans (hmono.trans_eq hrhs)

/-- Sub-interface ($r < \varphi_0(t)$) super-polynomial smallness:
$\varepsilon \mapsto I_\varepsilon(r, t)$ belongs to $\mathcal{R}_\varepsilon$ as
$\varepsilon \to 0^+$. -/
theorem isSuperPolySmall_timeFracKernelIntegral_of_lt {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) {r : ℝ}
    (hr : r < sphereRadius n α t) :
    IsSuperPolySmall (timeFracKernelIntegral n α r t) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hzero : timeFracKernelIntegral n α r 0 = fun _ ↦ 0 := by
      ext ε
      simp [timeFracKernelIntegral_def]
    rw [hzero]
    exact isSuperPolySmall_zero
  · obtain ⟨C, _, hC⟩ := timeFracKernelIntegral_lt_exp_bound hn hα0 hα1 ht_pos ht hr
    have hc : 0 < (sphereRadius n α t - r) / Real.sqrt 2 :=
      div_pos (sub_pos.mpr hr) (Real.sqrt_pos.mpr zero_lt_two)
    have hdom : IsSuperPolySmall
        (fun ε ↦ C * Real.exp (-((sphereRadius n α t - r) / Real.sqrt 2) * ε ^ (-1 : ℝ))) :=
      (isSuperPolySmall_exp_neg_rpow_inv hc one_pos).const_mul C
    refine hdom.of_norm_le ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.norm_eq_abs]
    refine (hC ε hε).trans_eq ?_
    rw [Real.rpow_neg_one]
    ring_nf

end SubInterfaceRegime

section SuperInterfaceRegime

/-- Transition-window localization: for every $\mu < 1$ and $0 \le t < T_*$ (in particular in
the super-interface regime $r > \varphi_0(t)$ with $\mu \in (0, 1)$), the remainder outside the
$\varepsilon^\mu$-transition window is super-polynomially small as $\varepsilon \to 0^+$. -/
theorem isSuperPolySmall_timeFracKernelIntegral_sub_transitionWindow {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t < extinctionTime n α) (r : ℝ) {μ : ℝ} (hμ1 : μ < 1) :
    IsSuperPolySmall (fun ε ↦ timeFracKernelIntegral n α r t ε -
      ∫ τ in transitionWindow n α r t μ ε,
        (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε)) := by
  let K : ℝ := 2 * Real.sqrt 2 *
    ∫ τ in Set.Ioo 0 t, ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖
  have hK_int : MeasureTheory.IntegrableOn
      (fun τ ↦ ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖) (Set.Ioo 0 t) :=
    (integrableOn_deriv_sphereRadius_div_sub_rpow hn hα0 hα1 ht0 ht).norm
  have hp : 0 < 1 - μ := sub_pos.mpr hμ1
  have hdom : IsSuperPolySmall (fun ε ↦ K * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ)))) :=
    (isSuperPolySmall_exp_neg_rpow_inv (Real.sqrt_pos.mpr zero_lt_two) hp).const_mul K
  refine hdom.of_norm_le ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have h_int := integrableOn_timeFracKernel hn hα0 hα1 ht0 ht r ε
  have h_meas := measurableSet_transitionWindow hn hα0 hα1 ht r μ ε
  have h_sub : transitionWindow n α r t μ ε ⊆ Set.Ioo 0 t := by
    intro τ hτ
    rw [mem_transitionWindow_iff] at hτ
    exact ⟨hτ.1, hτ.2.1⟩
  have h_sdiff :
      timeFracKernelIntegral n α r t ε -
          ∫ τ in transitionWindow n α r t μ ε,
            (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
              deriv standingWave ((r - sphereRadius n α τ) / ε) =
        ∫ τ in Set.Ioo 0 t \ transitionWindow n α r t μ ε,
          (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((r - sphereRadius n α τ) / ε) := by
    rw [timeFracKernelIntegral_def]
    exact (MeasureTheory.setIntegral_sdiff h_meas h_int h_sub).symm
  rw [h_sdiff]
  have hnorm_le :
      ‖∫ τ in Set.Ioo 0 t \ transitionWindow n α r t μ ε,
          (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((r - sphereRadius n α τ) / ε)‖ ≤
        ∫ τ in Set.Ioo 0 t \ transitionWindow n α r t μ ε,
          ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((r - sphereRadius n α τ) / ε)‖ :=
    MeasureTheory.norm_integral_le_integral_norm _
  have h_out : ∀ τ ∈ Set.Ioo 0 t \ transitionWindow n α r t μ ε,
      ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε)‖ ≤
        ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
          (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ)))) := by
    intro τ hτ
    have hτ_Ioo : τ ∈ Set.Ioo 0 t := hτ.1
    have hτ_not : τ ∉ transitionWindow n α r t μ ε := hτ.2
    rw [mem_transitionWindow_iff] at hτ_not
    have h_ge : ε ^ μ ≤ |r - sphereRadius n α τ| := by
      have : ¬ |sphereRadius n α τ - r| < ε ^ μ := fun hlt ↦ hτ_not ⟨hτ_Ioo.1, hτ_Ioo.2, hlt⟩
      rw [abs_sub_comm]
      exact le_of_not_gt this
    have harg_ge : ε ^ (-(1 - μ)) ≤ |(r - sphereRadius n α τ) / ε| := by
      have hpow_eq : ε ^ (-(1 - μ)) = ε ^ μ / ε := by
        rw [show -(1 - μ) = μ + (-1 : ℝ) by ring, Real.rpow_add hε, Real.rpow_neg_one,
          div_eq_mul_inv]
      rw [hpow_eq, abs_div, abs_of_pos hε]
      exact div_le_div_of_nonneg_right h_ge hε.le
    have hexp_le : Real.exp (-Real.sqrt 2 * |(r - sphereRadius n α τ) / ε|) ≤
        Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ))) := by
      rw [Real.exp_le_exp]
      exact mul_le_mul_of_nonpos_left harg_ge (neg_nonpos.mpr (Real.sqrt_nonneg 2))
    have hsw : deriv standingWave ((r - sphereRadius n α τ) / ε) ≤
        2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ))) :=
      (deriv_standingWave_le_exp _).trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    rw [norm_mul, Real.norm_of_nonneg (deriv_standingWave_pos _).le]
    exact mul_le_mul_of_nonneg_left hsw (norm_nonneg _)
  have hmono1 :
      (∫ τ in Set.Ioo 0 t \ transitionWindow n α r t μ ε,
          ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((r - sphereRadius n α τ) / ε)‖) ≤
        ∫ τ in Set.Ioo 0 t \ transitionWindow n α r t μ ε,
          ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
            (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ)))) := by
    refine MeasureTheory.setIntegral_mono_on (h_int.mono_set Set.sdiff_subset).norm
      ((hK_int.mono_set Set.sdiff_subset).mul_const _)
      (measurableSet_Ioo.diff h_meas) h_out
  have hmono2 :
      (∫ τ in Set.Ioo 0 t \ transitionWindow n α r t μ ε,
          ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
            (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ))))) ≤
        ∫ τ in Set.Ioo 0 t,
          ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
            (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ)))) := by
    refine MeasureTheory.setIntegral_mono_set (hK_int.mul_const _) ?_
      Set.sdiff_subset.eventuallySubset
    refine ae_of_all _ fun τ ↦ mul_nonneg (norm_nonneg _) (by positivity)
  have hrhs :
      (∫ τ in Set.Ioo 0 t,
          ‖deriv (sphereRadius n α) τ / (t - τ) ^ α‖ *
            (2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ))))) =
        K * Real.exp (-Real.sqrt 2 * ε ^ (-(1 - μ))) := by
    rw [MeasureTheory.integral_mul_const]
    dsimp [K]
    ring
  exact hnorm_le.trans (hmono1.trans (hmono2.trans_eq hrhs))

private lemma sphereRadius_sub_ge_speed_mul {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ t) :
    structuralSpeedConstant n α * (b - a) ≤ sphereRadius n α a - sphereRadius n α b := by
  let C : ℝ := structuralSpeedConstant n α
  let h : ℝ → ℝ := fun τ ↦ sphereRadius n α τ + C * τ
  have hcont_phi : ContinuousOn (sphereRadius n α) (Set.Icc 0 t) :=
    (continuousOn_sphereRadius hn hα0 hα1).mono fun _ hx ↦ le_trans hx.2 ht.le
  have hcont : ContinuousOn h (Set.Icc 0 t) :=
    hcont_phi.add (continuous_const.mul continuous_id).continuousOn
  have hderiv : DifferentiableOn ℝ h (interior (Set.Icc 0 t)) := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hτ_ext : τ < extinctionTime n α := lt_trans hτ.2 ht
    have hphi_d : DifferentiableAt ℝ (sphereRadius n α) τ :=
      (hasDerivAt_sphereRadius hn hα0 hα1 hτ_ext).differentiableAt
    exact (hphi_d.add (differentiableAt_id.const_mul C)).differentiableWithinAt
  have hnonpos : ∀ τ ∈ interior (Set.Icc 0 t), deriv h τ ≤ 0 := by
    intro τ hτ
    rw [interior_Icc] at hτ
    have hτ_ext : τ < extinctionTime n α := lt_trans hτ.2 ht
    have hphi_d : DifferentiableAt ℝ (sphereRadius n α) τ :=
      (hasDerivAt_sphereRadius hn hα0 hα1 hτ_ext).differentiableAt
    have hline : HasDerivAt (fun s ↦ C * s) C τ := by
      simpa using (hasDerivAt_id τ).const_mul C
    have hsum : HasDerivAt h (deriv (sphereRadius n α) τ + C) τ := hphi_d.hasDerivAt.add hline
    rw [hsum.deriv]
    have hle := deriv_sphereRadius_le_neg_speed hn hα0 hα1 hτ.1.le hτ_ext
    linarith
  have hanti : AntitoneOn h (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hcont hderiv hnonpos
  have hle := hanti ⟨ha0, hab.trans hb⟩ ⟨ha0.trans hab, hb⟩ hab
  dsimp [h] at hle
  linarith

private lemma transitionWindow_measureReal_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {r μ ε : ℝ}
    (hnonempty : (transitionWindow n α r t μ ε).Nonempty) :
    volume (transitionWindow n α r t μ ε) < ⊤ ∧
      volume.real (transitionWindow n α r t μ ε) ≤
        2 / structuralSpeedConstant n α * ε ^ μ := by
  rcases hnonempty with ⟨τ₀, hτ₀⟩
  rw [mem_transitionWindow_iff] at hτ₀
  have hφt_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
  have hinv_t : sphereRadiusInv n α (sphereRadius n α t) = t :=
    sphereRadiusInv_sphereRadius hn hα0 hα1 ht0.le ht.le
  let l : ℝ := max (sphereRadius n α t) (r - ε ^ μ)
  let u : ℝ := min 1 (r + ε ^ μ)
  have hφτ₀_bounds : l < sphereRadius n α τ₀ ∧ sphereRadius n α τ₀ < u := by
    have h1 : sphereRadius n α t < sphereRadius n α τ₀ :=
      (sphereRadius_order_chain hn hα0 hα1 hτ₀.1 hτ₀.2.1 ht).2.2.1
    have h2 : sphereRadius n α τ₀ < 1 :=
      sphereRadius_lt_one hn hα0 hα1 hτ₀.1 (hτ₀.2.1.le.trans ht.le)
    have h3 := abs_sub_lt_iff.mp hτ₀.2.2
    constructor <;> dsimp [l, u] <;> simp only [lt_min_iff, max_lt_iff] <;> constructor <;> linarith
  have hl_pos : 0 < l := hφt_pos.trans_le (le_max_left _ _)
  have hu_le : u ≤ 1 := min_le_left _ _
  have hlu : l < u := hφτ₀_bounds.1.trans hφτ₀_bounds.2
  have hsub_win : transitionWindow n α r t μ ε ⊆
      Set.Icc (sphereRadiusInv n α u) (sphereRadiusInv n α l) := by
    intro τ hτ
    rw [mem_transitionWindow_iff] at hτ
    have hτ_inv : sphereRadiusInv n α (sphereRadius n α τ) = τ :=
      sphereRadiusInv_sphereRadius hn hα0 hα1 hτ.1.le (hτ.2.1.le.trans ht.le)
    have hφτ_pos : 0 < sphereRadius n α τ := sphereRadius_pos hn hα0 hα1 (hτ.2.1.trans ht)
    have hφτ_lt1 : sphereRadius n α τ < 1 :=
      sphereRadius_lt_one hn hα0 hα1 hτ.1 (hτ.2.1.le.trans ht.le)
    have hφτ_gtt : sphereRadius n α t < sphereRadius n α τ :=
      (sphereRadius_order_chain hn hα0 hα1 hτ.1 hτ.2.1 ht).2.2.1
    have hdist := abs_sub_lt_iff.mp hτ.2.2
    have hl_le : l ≤ sphereRadius n α τ := max_le hφτ_gtt.le (by linarith)
    have hu_ge : sphereRadius n α τ ≤ u := le_min hφτ_lt1.le (by linarith)
    have hanti := (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
    constructor
    · rw [← hτ_inv]
      exact hanti (Set.mem_Ici.mpr hφτ_pos.le) (Set.mem_Ici.mpr (hl_pos.trans hlu).le) hu_ge
    · rw [← hτ_inv]
      exact hanti (Set.mem_Ici.mpr hl_pos.le) (Set.mem_Ici.mpr hφτ_pos.le) hl_le
  have hinv_1 : sphereRadiusInv n α 1 = 0 := by
    rw [← sphereRadius_zero n α]
    exact sphereRadiusInv_sphereRadius hn hα0 hα1 le_rfl (extinctionTime_pos hn hα0 hα1).le
  have hψu_nonneg : 0 ≤ sphereRadiusInv n α u := by
    rw [← hinv_1]
    exact (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
      (Set.mem_Ici.mpr (hl_pos.trans hlu).le) (Set.mem_Ici.mpr zero_le_one) hu_le
  have hψl_le_t : sphereRadiusInv n α l ≤ t := by
    rw [← hinv_t]
    exact (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
      (Set.mem_Ici.mpr hφt_pos.le) (Set.mem_Ici.mpr hl_pos.le) (le_max_left _ _)
  have hψ_le : sphereRadiusInv n α u ≤ sphereRadiusInv n α l :=
    (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
      (Set.mem_Ici.mpr hl_pos.le) (Set.mem_Ici.mpr (hl_pos.trans hlu).le) hlu.le
  let C_α : ℝ := structuralSpeedConstant n α
  have hC_α : 0 < C_α := structuralSpeedConstant_pos hn hα1
  have hwidth : sphereRadiusInv n α l - sphereRadiusInv n α u ≤ 2 / C_α * ε ^ μ := by
    have hdiff := sphereRadius_sub_ge_speed_mul hn hα0 hα1 ht hψu_nonneg hψ_le hψl_le_t
    rw [sphereRadius_sphereRadiusInv hn hα0 hα1 (hl_pos.trans hlu).le hu_le,
      sphereRadius_sphereRadiusInv hn hα0 hα1 hl_pos.le (hlu.le.trans hu_le)] at hdiff
    have hu_l_le : u - l ≤ 2 * ε ^ μ := by
      have h1 : u ≤ r + ε ^ μ := min_le_right _ _
      have h2 : r - ε ^ μ ≤ l := le_max_right _ _
      linarith
    calc sphereRadiusInv n α l - sphereRadiusInv n α u
      _ ≤ (2 * ε ^ μ) / C_α := (le_div_iff₀' hC_α).mpr (hdiff.trans hu_l_le)
      _ = 2 / C_α * ε ^ μ := by ring
  refine ⟨(measure_mono hsub_win).trans_lt measure_Icc_lt_top, ?_⟩
  calc volume.real (transitionWindow n α r t μ ε)
    _ ≤ volume.real (Set.Icc (sphereRadiusInv n α u) (sphereRadiusInv n α l)) :=
      measureReal_mono hsub_win measure_Icc_lt_top.ne
    _ = sphereRadiusInv n α l - sphereRadiusInv n α u := Real.volume_real_Icc_of_le hψ_le
    _ ≤ 2 / C_α * ε ^ μ := hwidth

private lemma transitionWindow_integral_isBigO {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {r : ℝ}
    (hr : sphereRadius n α t < r) {μ : ℝ} (hμ0 : 0 < μ) :
    (fun ε ↦ ∫ τ in transitionWindow n α r t μ ε,
        (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
          deriv standingWave ((r - sphereRadius n α τ) / ε))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ μ) := by
  let η : ℝ := (r - sphereRadius n α t) / 2
  have hη : 0 < η := div_pos (sub_pos.mpr hr) zero_lt_two
  have hev := (tendsto_rpow_nhdsGT_zero hμ0).eventually (Iio_mem_nhds hη)
  by_cases hr_eta : 1 ≤ r - η
  · refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε_lt (_ : 0 < ε)
    have h_emp : transitionWindow n α r t μ ε = ∅ := by
      ext τ
      simp only [Set.mem_empty_iff_false, iff_false, mem_transitionWindow_iff]
      rintro ⟨hτ0, hτt, hdist⟩
      rw [abs_sub_lt_iff] at hdist
      have hlt1 : sphereRadius n α τ < 1 :=
        sphereRadius_lt_one hn hα0 hα1 hτ0 (hτt.le.trans ht.le)
      linarith
    simp only [h_emp, MeasureTheory.setIntegral_empty, norm_zero, Real.norm_eq_abs, zero_mul,
      le_refl]
  · push Not at hr_eta
    let τ_star : ℝ := sphereRadiusInv n α (r - η)
    have hφt_pos : 0 < sphereRadius n α t := sphereRadius_pos hn hα0 hα1 ht
    have hr_eta_gt : sphereRadius n α t < r - η := by
      dsimp [η]
      linarith
    have hinv_t : sphereRadiusInv n α (sphereRadius n α t) = t :=
      sphereRadiusInv_sphereRadius hn hα0 hα1 ht0.le ht.le
    have hτ_star_lt : τ_star < t := by
      dsimp [τ_star]
      rw [← hinv_t]
      exact (strictAntiOn_sphereRadiusInv hn hα0 hα1) (Set.mem_Ici.mpr hφt_pos.le)
        (Set.mem_Ici.mpr (hφt_pos.trans hr_eta_gt).le) hr_eta_gt
    have hsub_star_pos : 0 < t - τ_star := sub_pos.mpr hτ_star_lt
    let M₀ : ℝ := |deriv (sphereRadius n α) t| * (t - τ_star) ^ (-α) * deriv standingWave 0
    have hM₀ : 0 ≤ M₀ := by
      dsimp [M₀]
      positivity [deriv_standingWave_pos 0]
    let C_α : ℝ := structuralSpeedConstant n α
    have hC_α : 0 < C_α := structuralSpeedConstant_pos hn hα1
    refine Asymptotics.IsBigO.of_bound (M₀ * (2 / C_α)) ?_
    filter_upwards [hev, self_mem_nhdsWithin] with ε hε_lt (hε_pos : 0 < ε)
    have hpow_pos : 0 < ε ^ μ := Real.rpow_pos_of_pos hε_pos μ
    rcases (transitionWindow n α r t μ ε).eq_empty_or_nonempty with h_emp | h_ne
    · simp only [h_emp, MeasureTheory.setIntegral_empty, norm_zero]
      positivity
    · obtain ⟨hvol_lt_top, hvol_real⟩ := transitionWindow_measureReal_le hn hα0 hα1 ht0 ht h_ne
      have hpt : ∀ τ ∈ transitionWindow n α r t μ ε,
          ‖(deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((r - sphereRadius n α τ) / ε)‖ ≤ M₀ := by
        intro τ hτ
        rw [mem_transitionWindow_iff] at hτ
        have hdist := abs_sub_lt_iff.mp hτ.2.2
        have hφτ_gt : r - η < sphereRadius n α τ := by linarith
        have hτ_inv : sphereRadiusInv n α (sphereRadius n α τ) = τ :=
          sphereRadiusInv_sphereRadius hn hα0 hα1 hτ.1.le (hτ.2.1.le.trans ht.le)
        have hτ_le_star : τ ≤ τ_star := by
          dsimp [τ_star]
          rw [← hτ_inv]
          exact (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
            (Set.mem_Ici.mpr (hφt_pos.trans hr_eta_gt).le)
            (Set.mem_Ici.mpr (sphereRadius_pos hn hα0 hα1 (hτ.2.1.trans ht)).le) hφτ_gt.le
        have hsub_ge : t - τ_star ≤ t - τ := by linarith
        have hsub_pos : 0 < t - τ := sub_pos.mpr hτ.2.1
        have hrpow_le : (t - τ) ^ (-α) ≤ (t - τ_star) ^ (-α) :=
          Real.rpow_le_rpow_of_nonpos hsub_star_pos hsub_ge (neg_nonpos.mpr hα0.le)
        have hder_le := abs_deriv_sphereRadius_le hn hα0 hα1 hτ.2.1.le ht
        rw [norm_mul, Real.norm_eq_abs, abs_div,
          abs_of_pos (Real.rpow_pos_of_pos hsub_pos α), div_eq_mul_inv,
          ← Real.rpow_neg hsub_pos.le, Real.norm_of_nonneg (deriv_standingWave_pos _).le]
        have h1 : |deriv (sphereRadius n α) τ| * (t - τ) ^ (-α) ≤
            |deriv (sphereRadius n α) t| * (t - τ_star) ^ (-α) :=
          mul_le_mul hder_le hrpow_le (Real.rpow_nonneg hsub_pos.le _) (abs_nonneg _)
        exact mul_le_mul h1 (deriv_standingWave_le_zero _)
          (deriv_standingWave_pos _).le (by positivity)
      have hnorm_I := MeasureTheory.norm_setIntegral_le_of_norm_le_const hvol_lt_top hpt
      rw [Real.norm_eq_abs] at hnorm_I
      rw [Real.norm_of_nonneg hpow_pos.le]
      calc ‖∫ τ in transitionWindow n α r t μ ε,
              (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
                deriv standingWave ((r - sphereRadius n α τ) / ε)‖
        _ ≤ M₀ * volume.real (transitionWindow n α r t μ ε) := hnorm_I
        _ ≤ M₀ * (2 / C_α * ε ^ μ) := mul_le_mul_of_nonneg_left hvol_real hM₀
        _ = (M₀ * (2 / C_α)) * ε ^ μ := by ring

/-- Super-interface ($r > \varphi_0(t)$) $O(\varepsilon^\mu)$ asymptotic bound for every
$\mu \in (0, 1)$: $I_\varepsilon(r, t) = O(\varepsilon^\mu)$ as $\varepsilon \to 0^+$. -/
theorem timeFracKernelIntegral_gt_isBigO {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) {r : ℝ}
    (hr : sphereRadius n α t < r) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    timeFracKernelIntegral n α r t =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε ^ μ) := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · have hzero : timeFracKernelIntegral n α r 0 = fun _ ↦ 0 := by
      ext ε
      simp [timeFracKernelIntegral_def]
    rw [hzero]
    exact Asymptotics.isBigO_zero _ _
  · have hR := (isSuperPolySmall_timeFracKernelIntegral_sub_transitionWindow
      hn hα0 hα1 ht0 ht r hμ1).isBigO_rpow μ
    have hI := transitionWindow_integral_isBigO hn hα0 hα1 ht_pos ht hr hμ0
    have heq : timeFracKernelIntegral n α r t = fun ε ↦
        (∫ τ in transitionWindow n α r t μ ε,
          (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
            deriv standingWave ((r - sphereRadius n α τ) / ε)) +
        (timeFracKernelIntegral n α r t ε -
          ∫ τ in transitionWindow n α r t μ ε,
            (deriv (sphereRadius n α) τ / (t - τ) ^ α) *
              deriv standingWave ((r - sphereRadius n α τ) / ε)) := by
      ext ε
      ring
    rw [heq]
    exact hI.add hR

end SuperInterfaceRegime

section MatchedInterfaceRegime

/-- Change-of-variables identity on the moving interface $r = \varphi_0(t)$:
$I_\varepsilon(\varphi_0(t), t) = -\varepsilon \int_{(\varphi_0(t) - 1)/\varepsilon}^0
\frac{\gamma'(\sigma)}{(t - \psi_0(\varphi_0(t) - \varepsilon \sigma))^\alpha}\,d\sigma$
for $0 \le t < T_*$ and $\varepsilon > 0$. -/
lemma timeFracKernelIntegral_eq_change_of_variables {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 ≤ t) (ht : t < extinctionTime n α) {ε : ℝ} (hε : 0 < ε) :
    timeFracKernelIntegral n α (sphereRadius n α t) t ε =
      -ε * ∫ σ in ((sphereRadius n α t - 1) / ε)..(0 : ℝ),
        deriv standingWave σ /
          (t - sphereRadiusInv n α (sphereRadius n α t - ε * σ)) ^ α := by
  let f : ℝ → ℝ := fun τ ↦ (sphereRadius n α t - sphereRadius n α τ) / ε
  let f' : ℝ → ℝ := fun τ ↦ -deriv (sphereRadius n α) τ / ε
  let g : ℝ → ℝ := fun σ ↦
    deriv standingWave σ / (t - sphereRadiusInv n α (sphereRadius n α t - ε * σ)) ^ α
  have hf_cont : ContinuousOn f [[0, t]] := by
    rw [Set.uIcc_of_le ht0]
    have hphi : ContinuousOn (sphereRadius n α) (Set.Icc 0 t) :=
      (continuousOn_sphereRadius hn hα0 hα1).mono fun _ hx ↦ le_trans hx.2 ht.le
    exact (continuousOn_const.sub hphi).div_const ε
  have hff' : ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), HasDerivAt f (f' τ) τ := by
    intro τ hτ
    rw [min_eq_left ht0, max_eq_right ht0] at hτ
    have hτ_ext : τ < extinctionTime n α := lt_trans hτ.2 ht
    have hphi_d : HasDerivAt (sphereRadius n α) (deriv (sphereRadius n α) τ) τ :=
      (hasDerivAt_sphereRadius hn hα0 hα1 hτ_ext).differentiableAt.hasDerivAt
    have hnum : HasDerivAt (fun s ↦ sphereRadius n α t - sphereRadius n α s)
        (-deriv (sphereRadius n α) τ) τ := by
      convert (hasDerivAt_const τ (sphereRadius n α t)).sub hphi_d using 1
      ring
    exact hnum.div_const ε
  have hf'_nonneg : ∀ τ ∈ Set.Ioo (min 0 t) (max 0 t), 0 ≤ f' τ := by
    intro τ hτ
    rw [min_eq_left ht0, max_eq_right ht0] at hτ
    have hneg := deriv_sphereRadius_neg hn hα0 hα1 (lt_trans hτ.2 ht)
    dsimp [f']
    exact div_nonneg (neg_nonneg.mpr hneg.le) hε.le
  have hcomp := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg (g := g)
    hf_cont hff' hf'_nonneg
  have hf0 : f 0 = (sphereRadius n α t - 1) / ε := by
    dsimp [f]
    rw [sphereRadius_zero]
  have hft : f t = 0 := by
    dsimp [f]
    rw [sub_self, zero_div]
  rw [hf0, hft] at hcomp
  rw [← hcomp, timeFracKernelIntegral_eq_intervalIntegral n α (sphereRadius n α t) ht0 ε]
  rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
  have hτ_inv : sphereRadiusInv n α (sphereRadius n α τ) = τ :=
    sphereRadiusInv_sphereRadius hn hα0 hα1 hτ.1.le (hτ.2.le.trans ht.le)
  have harg : sphereRadius n α t - ε * f τ = sphereRadius n α τ := by
    dsimp [f]
    field_simp [hε.ne']
    ring
  dsimp [g, f', Function.comp_apply]
  rw [harg, hτ_inv]
  dsimp [f]
  field_simp [hε.ne']

private lemma integral_deriv_standingWave_le_two (a b : ℝ) :
    ∫ σ in a..b, deriv standingWave σ ≤ 2 := by
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt standingWave (deriv standingWave x) x := by
    intro x _
    exact (hasDerivAt_standingWave x).congr_deriv (deriv_standingWave x).symm
  have hint : IntervalIntegrable (deriv standingWave) volume a b :=
    continuous_deriv_standingWave.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have ha := standingWave_mem_Icc a
  have hb := standingWave_mem_Icc b
  linarith [ha.1, hb.2]

private lemma integrableOn_outer_interval {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : sphereRadius n α t + δ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable
      (fun σ ↦ deriv standingWave σ /
        (t - sphereRadiusInv n α (sphereRadius n α t - ε * σ)) ^ α)
      volume ((sphereRadius n α t - 1) / ε) (-δ / ε) := by
  let y₀ : ℝ := sphereRadius n α t
  have hy₀_pos : 0 < y₀ := sphereRadius_pos hn hα0 hα1 ht
  have hle : (y₀ - 1) / ε ≤ -δ / ε :=
    div_le_div_of_nonneg_right (by linarith [hδ1]) hε.le
  have hinv_t : sphereRadiusInv n α y₀ = t :=
    sphereRadiusInv_sphereRadius hn hα0 hα1 ht0.le ht.le
  have hcδ : 0 < t - sphereRadiusInv n α (y₀ + δ) := by
    rw [← hinv_t, sub_pos]
    exact (strictAntiOn_sphereRadiusInv hn hα0 hα1)
      (Set.mem_Ici.mpr hy₀_pos.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hmaps : Set.MapsTo (fun σ ↦ y₀ - ε * σ) (Set.Icc ((y₀ - 1) / ε) (-δ / ε))
      (Set.Icc (y₀ + δ) 1) := by
    intro σ hσ
    have h1 := mul_le_mul_of_nonneg_left hσ.1 hε.le
    have h2 := mul_le_mul_of_nonneg_left hσ.2 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hsub_pos_on : ∀ σ ∈ Set.Icc ((y₀ - 1) / ε) (-δ / ε),
      0 < t - sphereRadiusInv n α (y₀ - ε * σ) := by
    intro σ hσ
    have hlo : y₀ + δ ≤ y₀ - ε * σ := (hmaps hσ).1
    have hanti := (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
      (Set.mem_Ici.mpr (by linarith : 0 ≤ y₀ + δ))
      (Set.mem_Ici.mpr (by linarith : 0 ≤ y₀ - ε * σ)) hlo
    exact hcδ.trans_le (sub_le_sub_left hanti t)
  have hcont_inv : ContinuousOn (sphereRadiusInv n α) (Set.Icc (y₀ + δ) 1) := by
    intro y hy
    exact (hasDerivAt_sphereRadiusInv hn hα0 hα1
      (by linarith [hy.1])).continuousAt.continuousWithinAt
  have hcont_arg : ContinuousOn (fun σ ↦ y₀ - ε * σ) (Set.Icc ((y₀ - 1) / ε) (-δ / ε)) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hcont_den : ContinuousOn (fun σ ↦ (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α)
      (Set.Icc ((y₀ - 1) / ε) (-δ / ε)) :=
    (continuousOn_const.sub (hcont_inv.comp hcont_arg hmaps)).rpow_const
      fun σ hσ ↦ Or.inl (hsub_pos_on σ hσ).ne'
  have hcont_g : ContinuousOn
      (fun σ ↦ deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α)
      (Set.Icc ((y₀ - 1) / ε) (-δ / ε)) :=
    continuous_deriv_standingWave.continuousOn.div hcont_den
      fun σ hσ ↦ (Real.rpow_pos_of_pos (hsub_pos_on σ hσ) α).ne'
  rw [← Set.uIcc_of_le hle] at hcont_g
  exact hcont_g.intervalIntegrable

private lemma integrableOn_tan_interval {α d δ ε : ℝ} (hα1 : α < 1) (hd : 0 < d) (hδ : 0 < δ)
    (hε : 0 < ε) :
    IntervalIntegrable (fun σ ↦ deriv standingWave σ / (ε * |σ| / d) ^ α) volume (-δ / ε) 0 := by
  have hle : -δ / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hε.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
  have heq_tan : MeasureTheory.IntegrableOn
      (fun σ ↦ (ε / d) ^ (-α) * (deriv standingWave σ / |σ| ^ α)) (Set.Ioo (-δ / ε) 0) :=
    ((integrableOn_deriv_standingWave_div_rpow hα1).mono_set Set.Ioo_subset_Iio_self).const_mul _
  refine heq_tan.congr_fun (fun σ hσ ↦ ?_) measurableSet_Ioo
  have hσ_abs : 0 < |σ| := abs_pos.mpr hσ.2.ne
  rw [show ε * |σ| / d = (ε / d) * |σ| by ring,
    Real.mul_rpow (div_nonneg hε.le hd.le) hσ_abs.le, ← div_div,
    div_eq_mul_inv (deriv standingWave σ), ← Real.rpow_neg (div_nonneg hε.le hd.le)]
  ring

private lemma integrableOn_inv_sub_sphereRadiusInv {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht : t < extinctionTime n α) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) :
    IntervalIntegrable
      (fun σ ↦ deriv standingWave σ /
        (t - sphereRadiusInv n α (sphereRadius n α t - ε * σ)) ^ α)
      volume (-δ / ε) 0 := by
  have hle : -δ / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hε.le
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hle]
  let y₀ : ℝ := sphereRadius n α t
  let d : ℝ := |deriv (sphereRadius n α) t|
  have hd : 0 < d := abs_pos.mpr (deriv_sphereRadius_neg hn hα0 hα1 ht).ne
  have hy₀_pos : 0 < y₀ := sphereRadius_pos hn hα0 hα1 ht
  have hcont_inv : ContinuousOn (sphereRadiusInv n α) (Set.Icc y₀ (y₀ + δ)) := by
    intro y hy
    have hy_pos : 0 < y := hy₀_pos.trans_le hy.1
    exact (hasDerivAt_sphereRadiusInv hn hα0 hα1 hy_pos).continuousAt.continuousWithinAt
  have hcont_arg : ContinuousOn (fun σ ↦ y₀ - ε * σ) (Set.Ioo (-δ / ε) 0) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hmaps : Set.MapsTo (fun σ ↦ y₀ - ε * σ) (Set.Ioo (-δ / ε) 0) (Set.Icc y₀ (y₀ + δ)) := by
    intro σ hσ
    have h1 : -δ < ε * σ := by
      have := mul_lt_mul_of_pos_left hσ.1 hε
      rwa [mul_div_cancel₀ _ hε.ne'] at this
    have h2 : ε * σ < 0 := mul_neg_of_pos_of_neg hε hσ.2
    exact ⟨by linarith, by linarith⟩
  have hsub_pos_on : ∀ σ ∈ Set.Ioo (-δ / ε) 0, 0 < t - sphereRadiusInv n α (y₀ - ε * σ) := by
    intro σ hσ
    have hh : 0 ≤ -ε * σ := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε.le) hσ.2.le
    have htan := sub_sphereRadiusInv_ge_tangent hn hα0 hα1 ht hh
    have h_pos_tan : 0 < (-ε * σ) / d :=
      div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε) hσ.2) hd
    have heq : y₀ + (-ε * σ) = y₀ - ε * σ := by ring
    rw [← heq]
    exact h_pos_tan.trans_le htan
  have hcont_den : ContinuousOn
      (fun σ ↦ (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α) (Set.Ioo (-δ / ε) 0) :=
    (continuousOn_const.sub (hcont_inv.comp hcont_arg hmaps)).rpow_const
      fun σ hσ ↦ Or.inl (hsub_pos_on σ hσ).ne'
  have hcont : ContinuousOn
      (fun σ ↦ deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α)
      (Set.Ioo (-δ / ε) 0) :=
    continuous_deriv_standingWave.continuousOn.div hcont_den
      fun σ hσ ↦ (Real.rpow_pos_of_pos (hsub_pos_on σ hσ) α).ne'
  have hdom : MeasureTheory.IntegrableOn
      (fun σ ↦ (ε / d) ^ (-α) * (deriv standingWave σ / |σ| ^ α)) (Set.Ioo (-δ / ε) 0) :=
    ((integrableOn_deriv_standingWave_div_rpow hα1).mono_set Set.Ioo_subset_Iio_self).const_mul _
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with σ hσ
  have hσ_neg : σ < 0 := hσ.2
  have hh_pos : 0 < -ε * σ := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε) hσ_neg
  have htan := sub_sphereRadiusInv_ge_tangent hn hα0 hα1 ht hh_pos.le
  have heq_arg : y₀ + (-ε * σ) = y₀ - ε * σ := by ring
  rw [heq_arg] at htan
  have htan_pos : 0 < (-ε * σ) / d := div_pos hh_pos hd
  have hsub_pos : 0 < t - sphereRadiusInv n α (y₀ - ε * σ) := htan_pos.trans_le htan
  have hnonneg : 0 ≤ deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α :=
    div_nonneg (deriv_standingWave_pos σ).le (Real.rpow_pos_of_pos hsub_pos α).le
  rw [Real.norm_of_nonneg hnonneg, div_eq_mul_inv, ← Real.rpow_neg hsub_pos.le]
  have hrpow_le : (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ (-α) ≤ ((-ε * σ) / d) ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos htan_pos htan (neg_nonpos.mpr hα0.le)
  have hsplit : ((-ε * σ) / d) ^ (-α) = (ε / d) ^ (-α) * |σ| ^ (-α) := by
    have heq_mul : (-ε * σ) / d = (ε / d) * |σ| := by
      rw [abs_of_neg hσ_neg]
      ring
    rw [heq_mul, Real.mul_rpow (div_nonneg hε.le hd.le) (abs_nonneg σ)]
  calc deriv standingWave σ * (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ (-α)
    _ ≤ deriv standingWave σ * ((-ε * σ) / d) ^ (-α) :=
      mul_le_mul_of_nonneg_left hrpow_le (deriv_standingWave_pos σ).le
    _ = (ε / d) ^ (-α) * (deriv standingWave σ / |σ| ^ α) := by
      rw [hsplit, div_eq_mul_inv, Real.rpow_neg (abs_nonneg σ)]
      ring

private lemma sub_rpow_neg_sub_le {α M d h : ℝ} (hα : 0 < α) (hM : 0 ≤ M) (hd : 0 < d)
    (hh : 0 < h) {u : ℝ} (hvu : h / d ≤ u) (hdiff : u - h / d ≤ M * h ^ 2) :
    |u ^ (-α) - (h / d) ^ (-α)| ≤ α * M * d ^ (α + 1) * h ^ (1 - α) := by
  let v : ℝ := h / d
  have hv_pos : 0 < v := div_pos hh hd
  have hpow_simp : v ^ (-α - 1) * h ^ 2 = d ^ (α + 1) * h ^ (1 - α) := by
    dsimp [v]
    rw [Real.div_rpow hh.le hd.le, ← Real.rpow_natCast h 2]
    have hd_eq : (d ^ (-α - 1))⁻¹ = d ^ (α + 1) := by
      rw [← Real.rpow_neg hd.le]
      congr 1
      ring
    have hh_eq : h ^ (-α - 1) * h ^ ((2 : ℕ) : ℝ) = h ^ (1 - α) := by
      rw [← Real.rpow_add hh]
      congr 1
      norm_num
      ring
    calc h ^ (-α - 1) / d ^ (-α - 1) * h ^ ((2 : ℕ) : ℝ)
      _ = (d ^ (-α - 1))⁻¹ * (h ^ (-α - 1) * h ^ ((2 : ℕ) : ℝ)) := by ring
      _ = d ^ (α + 1) * h ^ (1 - α) := by rw [hd_eq, hh_eq]
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · rw [sub_self, abs_zero]
    positivity
  · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (Set.Icc v u) := by
      refine continuousOn_id.rpow_const fun x hx ↦ Or.inl ?_
      exact (hv_pos.trans_le hx.1).ne'
    have hderiv : ∀ x ∈ Set.Ioo v u,
        HasDerivAt (fun x : ℝ ↦ x ^ (-α)) (1 * (-α) * x ^ (-α - 1)) x := by
      intro x hx
      exact (hasDerivAt_id x).rpow_const (Or.inl (hv_pos.trans hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (-α))
      (fun x ↦ 1 * (-α) * x ^ (-α - 1)) hlt hcont hderiv
    have hξ_pos : 0 < ξ := hv_pos.trans hξ.1
    have h_eq : u ^ (-α) - v ^ (-α) = -α * ξ ^ (-α - 1) * (u - v) := by
      have hne : u - v ≠ 0 := sub_ne_zero.mpr hlt.ne'
      calc u ^ (-α) - v ^ (-α)
        _ = ((u ^ (-α) - v ^ (-α)) / (u - v)) * (u - v) := by field_simp [hne]
        _ = (1 * (-α) * ξ ^ (-α - 1)) * (u - v) := by rw [← hslope]
        _ = -α * ξ ^ (-α - 1) * (u - v) := by ring
    have hrpow_le : ξ ^ (-α - 1) ≤ v ^ (-α - 1) :=
      Real.rpow_le_rpow_of_nonpos hv_pos hξ.1.le (by linarith)
    have h_abs : |u ^ (-α) - v ^ (-α)| = α * ξ ^ (-α - 1) * (u - v) := by
      rw [h_eq, abs_mul, abs_mul, abs_neg, abs_of_pos hα,
        abs_of_nonneg (Real.rpow_nonneg hξ_pos.le _), abs_of_nonneg (sub_nonneg.mpr hvu)]
    calc |u ^ (-α) - v ^ (-α)|
      _ = α * ξ ^ (-α - 1) * (u - v) := h_abs
      _ ≤ α * v ^ (-α - 1) * (M * h ^ 2) := by
        gcongr
      _ = α * M * (v ^ (-α - 1) * h ^ 2) := by ring
      _ = α * M * d ^ (α + 1) * h ^ (1 - α) := by
        rw [hpow_simp]
        ring

private lemma matched_outer_isBigO {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : sphereRadius n α t + δ ≤ 1) :
    (fun ε ↦ -ε * ∫ σ in ((sphereRadius n α t - 1) / ε)..(-δ / ε),
        deriv standingWave σ /
          (t - sphereRadiusInv n α (sphereRadius n α t - ε * σ)) ^ α)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε) := by
  let y₀ : ℝ := sphereRadius n α t
  have hy₀_pos : 0 < y₀ := sphereRadius_pos hn hα0 hα1 ht
  have hinv_t : sphereRadiusInv n α y₀ = t :=
    sphereRadiusInv_sphereRadius hn hα0 hα1 ht0.le ht.le
  have hcδ : 0 < t - sphereRadiusInv n α (y₀ + δ) := by
    rw [← hinv_t, sub_pos]
    exact (strictAntiOn_sphereRadiusInv hn hα0 hα1)
      (Set.mem_Ici.mpr hy₀_pos.le) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  refine Asymptotics.IsBigO.of_bound (2 * (t - sphereRadiusInv n α (y₀ + δ)) ^ (-α)) ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hle : (y₀ - 1) / ε ≤ -δ / ε :=
    div_le_div_of_nonneg_right (by linarith [hδ1]) hε.le
  have hpt : ∀ σ ∈ Set.Icc ((y₀ - 1) / ε) (-δ / ε),
      0 ≤ deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α ∧
      deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α ≤
        (t - sphereRadiusInv n α (y₀ + δ)) ^ (-α) * deriv standingWave σ := by
    intro σ hσ
    have hlo : y₀ + δ ≤ y₀ - ε * σ := by
      have hmul := mul_le_mul_of_nonneg_left hσ.2 hε.le
      rw [mul_div_cancel₀ _ hε.ne'] at hmul
      linarith
    have hsub_ge : t - sphereRadiusInv n α (y₀ + δ) ≤ t - sphereRadiusInv n α (y₀ - ε * σ) := by
      have hanti := (strictAntiOn_sphereRadiusInv hn hα0 hα1).antitoneOn
        (Set.mem_Ici.mpr (by linarith : 0 ≤ y₀ + δ))
        (Set.mem_Ici.mpr (by linarith : 0 ≤ y₀ - ε * σ)) hlo
      linarith
    have hsub_pos : 0 < t - sphereRadiusInv n α (y₀ - ε * σ) := hcδ.trans_le hsub_ge
    have hrpow_le : (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ (-α) ≤
        (t - sphereRadiusInv n α (y₀ + δ)) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hcδ hsub_ge (neg_nonpos.mpr hα0.le)
    refine ⟨div_nonneg (deriv_standingWave_pos σ).le (Real.rpow_pos_of_pos hsub_pos α).le, ?_⟩
    rw [div_eq_mul_inv, ← Real.rpow_neg hsub_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hrpow_le (deriv_standingWave_pos σ).le
  have hint_g := integrableOn_outer_interval hn hα0 hα1 ht0 ht hδ hδ1 hε
  have hint_sw : IntervalIntegrable
      (fun σ ↦ (t - sphereRadiusInv n α (y₀ + δ)) ^ (-α) * deriv standingWave σ)
      volume ((y₀ - 1) / ε) (-δ / ε) :=
    (continuous_const.mul continuous_deriv_standingWave).intervalIntegrable _ _
  have h_nonneg : 0 ≤ ∫ σ in ((y₀ - 1) / ε)..(-δ / ε),
      deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α :=
    intervalIntegral.integral_nonneg hle fun σ hσ ↦ (hpt σ hσ).1
  have h_le : (∫ σ in ((y₀ - 1) / ε)..(-δ / ε),
        deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α) ≤
      (t - sphereRadiusInv n α (y₀ + δ)) ^ (-α) * 2 := by
    have hm := intervalIntegral.integral_mono_on hle hint_g hint_sw fun σ hσ ↦ (hpt σ hσ).2
    rw [intervalIntegral.integral_const_mul] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left
      (integral_deriv_standingWave_le_two ((y₀ - 1) / ε) (-δ / ε))
      (Real.rpow_nonneg hcδ.le _))
  rw [norm_mul, norm_neg, Real.norm_of_nonneg hε.le, Real.norm_of_nonneg h_nonneg]
  calc ε * ∫ σ in ((y₀ - 1) / ε)..(-δ / ε),
        deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α
    _ ≤ ε * ((t - sphereRadiusInv n α (y₀ + δ)) ^ (-α) * 2) :=
      mul_le_mul_of_nonneg_left h_le hε.le
    _ = 2 * (t - sphereRadiusInv n α (y₀ + δ)) ^ (-α) * ε := by ring

private lemma matched_inner_isBigO {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) {δ : ℝ} (hδ : 0 < δ) :
    (fun ε ↦ -ε * ∫ σ in (-δ / ε)..(0 : ℝ),
        (deriv standingWave σ / (t - sphereRadiusInv n α (sphereRadius n α t - ε * σ)) ^ α -
          deriv standingWave σ / (ε * |σ| / |deriv (sphereRadius n α) t|) ^ α))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε) := by
  let y₀ : ℝ := sphereRadius n α t
  let d : ℝ := |deriv (sphereRadius n α) t|
  have hd : 0 < d := abs_pos.mpr (deriv_sphereRadius_neg hn hα0 hα1 ht).ne
  obtain ⟨M, hM, hM_bound⟩ := sub_sphereRadiusInv_sub_tangent_le hn hα0 hα1 ht0.le ht hδ
  let I_p : ℝ := ∫ σ in Set.Iio 0, deriv standingWave σ * |σ| ^ (1 - α)
  have hIp_int : MeasureTheory.IntegrableOn (fun σ ↦ deriv standingWave σ * |σ| ^ (1 - α))
      (Set.Iio 0) :=
    integrableOn_deriv_standingWave_mul_rpow (p := 1 - α) (by linarith)
  have hIp_nonneg : 0 ≤ I_p := MeasureTheory.integral_nonneg fun σ ↦
    mul_nonneg (deriv_standingWave_pos σ).le (Real.rpow_nonneg (abs_nonneg σ) _)
  let K₂ : ℝ := α * M * d ^ (α + 1) * I_p
  refine Asymptotics.IsBigO.of_bound K₂ ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε ⟨hε0, hε1⟩
  have hle : -δ / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hε0.le
  have hint_g := integrableOn_inv_sub_sphereRadiusInv hn hα0 hα1 ht hδ hε0
  have hint_tan := integrableOn_tan_interval hα1 hd hδ hε0
  have hint_diff : IntervalIntegrable
      (fun σ ↦ deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
        deriv standingWave σ / (ε * |σ| / d) ^ α) volume (-δ / ε) 0 :=
    hint_g.sub hint_tan
  have hpt : ∀ σ ∈ Set.Ioo (-δ / ε) 0,
      ‖deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
          deriv standingWave σ / (ε * |σ| / d) ^ α‖ ≤
        (α * M * d ^ (α + 1) * ε ^ (1 - α)) * (deriv standingWave σ * |σ| ^ (1 - α)) := by
    intro σ hσ
    have hσ_neg : σ < 0 := hσ.2
    let h : ℝ := -ε * σ
    have hh_pos : 0 < h := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hε0) hσ_neg
    have hh_le : h ≤ δ := by
      have hmul := mul_lt_mul_of_pos_left hσ.1 hε0
      rw [mul_div_cancel₀ _ hε0.ne'] at hmul
      dsimp [h]
      linarith
    have hmb := hM_bound h ⟨hh_pos.le, hh_le⟩
    have heq_arg : y₀ + h = y₀ - ε * σ := by
      dsimp [h]
      ring
    have heq_tan : ε * |σ| / d = h / d := by
      dsimp [h]
      rw [abs_of_neg hσ_neg]
      ring
    have hsub_pos : 0 < t - sphereRadiusInv n α (y₀ - ε * σ) := by
      rw [← heq_arg]
      exact (div_pos hh_pos hd).trans_le (sub_sphereRadiusInv_ge_tangent hn hα0 hα1 ht hh_pos.le)
    have htan_pos : 0 < h / d := div_pos hh_pos hd
    have hdiff_eq :
        deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
          deriv standingWave σ / (ε * |σ| / d) ^ α =
        deriv standingWave σ *
          ((t - sphereRadiusInv n α (y₀ - ε * σ)) ^ (-α) - (h / d) ^ (-α)) := by
      rw [heq_tan, div_eq_mul_inv, div_eq_mul_inv, ← Real.rpow_neg hsub_pos.le,
        ← Real.rpow_neg htan_pos.le, mul_sub]
    rw [hdiff_eq, norm_mul, Real.norm_of_nonneg (deriv_standingWave_pos σ).le, Real.norm_eq_abs]
    rw [heq_arg] at hmb
    have hrpow_diff := sub_rpow_neg_sub_le hα0 hM hd hh_pos (sub_nonneg.mp hmb.1) hmb.2
    have hh_rpow : h ^ (1 - α) = ε ^ (1 - α) * |σ| ^ (1 - α) := by
      have heq_h : h = ε * |σ| := by
        dsimp [h]
        rw [abs_of_neg hσ_neg]
        ring
      rw [heq_h, Real.mul_rpow hε0.le (abs_nonneg σ)]
    rw [hh_rpow] at hrpow_diff
    calc deriv standingWave σ *
          |(t - sphereRadiusInv n α (y₀ - ε * σ)) ^ (-α) - (h / d) ^ (-α)|
      _ ≤ deriv standingWave σ * (α * M * d ^ (α + 1) * (ε ^ (1 - α) * |σ| ^ (1 - α))) :=
        mul_le_mul_of_nonneg_left hrpow_diff (deriv_standingWave_pos σ).le
      _ = α * M * d ^ (α + 1) * ε ^ (1 - α) * (deriv standingWave σ * |σ| ^ (1 - α)) := by
        ring
  have hnorm_int :
      ‖∫ σ in (-δ / ε)..0,
          (deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
            deriv standingWave σ / (ε * |σ| / d) ^ α)‖ ≤
        (α * M * d ^ (α + 1) * ε ^ (1 - α)) * I_p := by
    rw [intervalIntegral.integral_of_le hle, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hn_le : ‖∫ σ in Set.Ioo (-δ / ε) 0,
          (deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
            deriv standingWave σ / (ε * |σ| / d) ^ α)‖ ≤
        ∫ σ in Set.Ioo (-δ / ε) 0,
          ‖deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
            deriv standingWave σ / (ε * |σ| / d) ^ α‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hint_Ioo : MeasureTheory.IntegrableOn
        (fun σ ↦ deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
          deriv standingWave σ / (ε * |σ| / d) ^ α) (Set.Ioo (-δ / ε) 0) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mp hint_diff
    have hmono1 :
        (∫ σ in Set.Ioo (-δ / ε) 0,
            ‖deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
              deriv standingWave σ / (ε * |σ| / d) ^ α‖) ≤
          ∫ σ in Set.Ioo (-δ / ε) 0,
            (α * M * d ^ (α + 1) * ε ^ (1 - α)) * (deriv standingWave σ * |σ| ^ (1 - α)) :=
      MeasureTheory.setIntegral_mono_on hint_Ioo.norm
        ((hIp_int.mono_set Set.Ioo_subset_Iio_self).const_mul _) measurableSet_Ioo hpt
    have hmono2 :
        (∫ σ in Set.Ioo (-δ / ε) 0,
            (α * M * d ^ (α + 1) * ε ^ (1 - α)) * (deriv standingWave σ * |σ| ^ (1 - α))) ≤
          ∫ σ in Set.Iio 0,
            (α * M * d ^ (α + 1) * ε ^ (1 - α)) * (deriv standingWave σ * |σ| ^ (1 - α)) := by
      refine MeasureTheory.setIntegral_mono_set (hIp_int.const_mul _) ?_
        Set.Ioo_subset_Iio_self.eventuallySubset
      refine ae_of_all _ fun σ ↦
        mul_nonneg (by positivity) (mul_nonneg (deriv_standingWave_pos σ).le
          (Real.rpow_nonneg (abs_nonneg σ) _))
    have heq_rhs :
        (∫ σ in Set.Iio 0,
            (α * M * d ^ (α + 1) * ε ^ (1 - α)) * (deriv standingWave σ * |σ| ^ (1 - α))) =
          (α * M * d ^ (α + 1) * ε ^ (1 - α)) * I_p := by
      rw [MeasureTheory.integral_const_mul]
    exact hn_le.trans (hmono1.trans (hmono2.trans_eq heq_rhs))
  have hrpow_le_one : ε ^ (1 - α) ≤ 1 :=
    Real.rpow_le_one hε0.le hε1.le (sub_nonneg.mpr hα1.le)
  rw [norm_mul, norm_neg, Real.norm_of_nonneg hε0.le]
  rw [Real.norm_eq_abs] at hnorm_int
  calc ε * ‖∫ σ in (-δ / ε)..0,
          (deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
            deriv standingWave σ / (ε * |σ| / d) ^ α)‖
    _ ≤ ε * ((α * M * d ^ (α + 1) * ε ^ (1 - α)) * I_p) :=
      mul_le_mul_of_nonneg_left hnorm_int hε0.le
    _ ≤ ε * ((α * M * d ^ (α + 1) * 1) * I_p) := by
      gcongr
    _ = K₂ * ε := by
      dsimp [K₂]
      ring

private lemma matched_tail_isBigO (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    (fun ε ↦ ε ^ (1 - α) * |deriv (sphereRadius n α) t| ^ α *
        ∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε) := by
  let d : ℝ := |deriv (sphereRadius n α) t|
  let a : ℝ := Real.sqrt 2 / 2
  have ha : 0 < a := by positivity
  have hexp_int : MeasureTheory.IntegrableOn (fun σ ↦ Real.exp (a * σ)) (Set.Iic 0) :=
    integrableOn_exp_mul_Iic ha 0
  let I_exp : ℝ := ∫ σ in Set.Iic 0, Real.exp (a * σ)
  have hI_nonneg : 0 ≤ I_exp := MeasureTheory.integral_nonneg fun _ ↦ (Real.exp_pos _).le
  let K₃ : ℝ := 2 * Real.sqrt 2 * d ^ α * I_exp
  have hsuper : IsSuperPolySmall
      (fun ε ↦ K₃ * (ε ^ (1 - α) * Real.exp (-(a * δ) * ε ^ (-1 : ℝ)))) :=
    ((isSuperPolySmall_exp_neg_rpow_inv (mul_pos ha hδ) one_pos).rpow_mul (1 - α)).const_mul K₃
  have hbound : IsSuperPolySmall (fun ε ↦ ε ^ (1 - α) * d ^ α *
      ∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α) := by
    refine hsuper.of_norm_le ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε ⟨hε0, hεδ⟩
    have hle_neg1 : -δ / ε ≤ -1 := by
      rw [div_le_iff₀ hε0]
      linarith
    have hsub_Iic : Set.Iic (-δ / ε) ⊆ Set.Iic (0 : ℝ) := Set.Iic_subset_Iic.mpr (by linarith)
    have h_int_tail : MeasureTheory.IntegrableOn (fun σ ↦ deriv standingWave σ / |σ| ^ α)
        (Set.Iic (-δ / ε)) :=
      (integrableOn_deriv_standingWave_div_rpow hα1).mono_set
        (Set.Iic_subset_Iio.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hε0))
    have hpt : ∀ σ ∈ Set.Iic (-δ / ε),
        deriv standingWave σ / |σ| ^ α ≤
          (2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ))) * Real.exp (a * σ) := by
      intro σ hσ
      have hσ_le_neg1 : σ ≤ -1 := hσ.trans hle_neg1
      have hσ_nonpos : σ ≤ 0 := by linarith
      have h_abs_ge : 1 ≤ |σ| := by
        rw [abs_of_nonpos hσ_nonpos]
        linarith
      have hrpow_ge : 1 ≤ |σ| ^ α := Real.one_le_rpow h_abs_ge hα0.le
      have hdiv_le : deriv standingWave σ / |σ| ^ α ≤ deriv standingWave σ :=
        div_le_self (deriv_standingWave_pos σ).le hrpow_ge
      have hder := deriv_standingWave_le_exp σ
      have hexp_split : Real.exp (-Real.sqrt 2 * |σ|) = Real.exp (a * σ) * Real.exp (a * σ) := by
        rw [← Real.exp_add, abs_of_nonpos hσ_nonpos]
        congr 1
        dsimp [a]
        ring
      have hexp_le : Real.exp (a * σ) ≤ Real.exp (-(a * δ) * ε ^ (-1 : ℝ)) := by
        rw [Real.exp_le_exp, Real.rpow_neg_one]
        have h1 : a * σ ≤ a * (-δ / ε) := mul_le_mul_of_nonneg_left hσ ha.le
        exact h1.trans_eq (by ring)
      calc deriv standingWave σ / |σ| ^ α
        _ ≤ deriv standingWave σ := hdiv_le
        _ ≤ 2 * Real.sqrt 2 * Real.exp (-Real.sqrt 2 * |σ|) := hder
        _ = 2 * Real.sqrt 2 * (Real.exp (a * σ) * Real.exp (a * σ)) := by rw [hexp_split]
        _ ≤ 2 * Real.sqrt 2 * (Real.exp (-(a * δ) * ε ^ (-1 : ℝ)) * Real.exp (a * σ)) := by
          gcongr
        _ = (2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ))) * Real.exp (a * σ) := by ring
    have hmono1 : (∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α) ≤
        ∫ σ in Set.Iic (-δ / ε),
          (2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ))) * Real.exp (a * σ) :=
      MeasureTheory.setIntegral_mono_on h_int_tail ((hexp_int.mono_set hsub_Iic).const_mul _)
        measurableSet_Iic hpt
    have hmono2 : (∫ σ in Set.Iic (-δ / ε),
          (2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ))) * Real.exp (a * σ)) ≤
        ∫ σ in Set.Iic 0,
          (2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ))) * Real.exp (a * σ) := by
      refine MeasureTheory.setIntegral_mono_set (hexp_int.const_mul _) ?_ hsub_Iic.eventuallySubset
      exact ae_of_all _ fun σ ↦ by positivity
    have hint_nonneg : 0 ≤ ∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α :=
      MeasureTheory.integral_nonneg fun σ ↦
        div_nonneg (deriv_standingWave_pos σ).le (Real.rpow_nonneg (abs_nonneg σ) α)
    have h_all_nonneg : 0 ≤ ε ^ (1 - α) * d ^ α *
        ∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hε0.le _) (Real.rpow_nonneg (abs_nonneg _) _))
        hint_nonneg
    rw [Real.norm_of_nonneg h_all_nonneg]
    have h_tail_le : (∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α) ≤
        2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ)) * I_exp := by
      refine hmono1.trans (hmono2.trans_eq ?_)
      rw [MeasureTheory.integral_const_mul]
    calc ε ^ (1 - α) * d ^ α * ∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α
      _ ≤ ε ^ (1 - α) * d ^ α *
          (2 * Real.sqrt 2 * Real.exp (-(a * δ) * ε ^ (-1 : ℝ)) * I_exp) :=
        mul_le_mul_of_nonneg_left h_tail_le (by positivity)
      _ = K₃ * (ε ^ (1 - α) * Real.exp (-(a * δ) * ε ^ (-1 : ℝ))) := by
        dsimp [K₃]
        ring
  simpa using hbound.isBigO_rpow 1

/-- Matched-interface ($r = \varphi_0(t)$) asymptotic expansion:
$I_\varepsilon(\varphi_0(t), t) + c_\alpha \varepsilon^{1 - \alpha} |\dot\varphi_0(t)|^\alpha =
O(\varepsilon)$ as $\varepsilon \to 0^+$ for $n \ge 2$, $\alpha \in (0, 1)$, and
$0 < t < T_*$. -/
theorem timeFracKernelIntegral_eq_isBigO {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) {t : ℝ} (ht0 : 0 < t) (ht : t < extinctionTime n α) :
    (fun ε ↦ timeFracKernelIntegral n α (sphereRadius n α t) t ε +
      structuralConstantC α * ε ^ (1 - α) * |deriv (sphereRadius n α) t| ^ α)
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε) := by
  let y₀ : ℝ := sphereRadius n α t
  let δ : ℝ := (1 - y₀) / 2
  let d : ℝ := |deriv (sphereRadius n α) t|
  have hy₀_lt1 : y₀ < 1 := sphereRadius_lt_one hn hα0 hα1 ht0 ht.le
  have hδ : 0 < δ := div_pos (sub_pos.mpr hy₀_lt1) zero_lt_two
  have hδ1 : y₀ + δ ≤ 1 := by
    dsimp [δ]
    linarith
  have hd : 0 < d := abs_pos.mpr (deriv_sphereRadius_neg hn hα0 hα1 ht).ne
  have h1 := matched_outer_isBigO hn hα0 hα1 ht0 ht hδ hδ1
  have h2 := matched_inner_isBigO hn hα0 hα1 ht0 ht hδ
  have h3 := matched_tail_isBigO n hα0 hα1 t hδ
  have hsum : (fun ε ↦
      (-ε * ∫ σ in ((y₀ - 1) / ε)..(-δ / ε),
          deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α) +
      (-ε * ∫ σ in (-δ / ε)..(0 : ℝ),
          (deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α -
            deriv standingWave σ / (ε * |σ| / d) ^ α)) +
      (ε ^ (1 - α) * d ^ α * ∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α))
      =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε ↦ ε) :=
    (h1.add h2).add h3
  refine hsum.congr' ?_ Filter.EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hcov := timeFracKernelIntegral_eq_change_of_variables hn hα0 hα1 ht0.le ht hε
  have h_le2 : -δ / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hε.le
  have hint_out := integrableOn_outer_interval hn hα0 hα1 ht0 ht hδ hδ1 hε
  have hint_in := integrableOn_inv_sub_sphereRadiusInv hn hα0 hα1 ht hδ hε
  have hint_tan := integrableOn_tan_interval hα1 hd hδ hε
  have h_split_cov :
      (∫ σ in ((y₀ - 1) / ε)..0,
          deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α) =
        (∫ σ in ((y₀ - 1) / ε)..(-δ / ε),
          deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α) +
        (∫ σ in (-δ / ε)..0,
          deriv standingWave σ / (t - sphereRadiusInv n α (y₀ - ε * σ)) ^ α) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_out hint_in).symm
  have h_split_c :
      structuralConstantC α =
        (∫ σ in Set.Iic (-δ / ε), deriv standingWave σ / |σ| ^ α) +
        (∫ σ in Set.Ioo (-δ / ε) 0, deriv standingWave σ / |σ| ^ α) := by
    have hIio_eq : Set.Iio (0 : ℝ) = Set.Iic (-δ / ε) ∪ Set.Ioo (-δ / ε) 0 := by
      ext σ
      simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
      constructor
      · intro hσ
        rcases le_or_gt σ (-δ / ε) with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h', hσ⟩
      · rintro (h' | ⟨_, h'⟩)
        · exact h'.trans_lt (div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hε)
        · exact h'
    have hdisj : Disjoint (Set.Iic (-δ / ε)) (Set.Ioo (-δ / ε) 0) :=
      Set.disjoint_left.mpr fun _ h1' h2' ↦ not_lt_of_ge h1' h2'.1
    rw [structuralConstantC_def, hIio_eq]
    exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioo
      ((integrableOn_deriv_standingWave_div_rpow hα1).mono_set
        (Set.Iic_subset_Iio.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hδ) hε)))
      ((integrableOn_deriv_standingWave_div_rpow hα1).mono_set Set.Ioo_subset_Iio_self)
  have h_tan_eq :
      ε * (∫ σ in (-δ / ε)..0, deriv standingWave σ / (ε * |σ| / d) ^ α) =
        ε ^ (1 - α) * d ^ α * (∫ σ in Set.Ioo (-δ / ε) 0, deriv standingWave σ / |σ| ^ α) := by
    rw [intervalIntegral.integral_of_le h_le2, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hcongr :
        (∫ σ in Set.Ioo (-δ / ε) 0, deriv standingWave σ / (ε * |σ| / d) ^ α) =
          ∫ σ in Set.Ioo (-δ / ε) 0,
            (ε ^ (-α) * d ^ α) * (deriv standingWave σ / |σ| ^ α) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun σ hσ ↦ ?_
      have hσ_abs : 0 < |σ| := abs_pos.mpr hσ.2.ne
      rw [show ε * |σ| / d = ε * |σ| * d⁻¹ by ring,
        Real.mul_rpow (mul_nonneg hε.le hσ_abs.le) (inv_nonneg.mpr hd.le),
        Real.mul_rpow hε.le hσ_abs.le, Real.inv_rpow hd.le,
        div_eq_mul_inv, mul_inv, mul_inv, inv_inv,
        ← Real.rpow_neg hε.le, div_eq_mul_inv]
      ring
    rw [hcongr, MeasureTheory.integral_const_mul,
      show ε * (ε ^ (-α) * d ^ α *
        ∫ σ in Set.Ioo (-δ / ε) 0, deriv standingWave σ / |σ| ^ α) =
        (ε ^ (1 : ℝ) * ε ^ (-α)) * d ^ α *
          ∫ σ in Set.Ioo (-δ / ε) 0, deriv standingWave σ / |σ| ^ α by
        rw [Real.rpow_one]
        ring,
      ← Real.rpow_add hε, show (1 : ℝ) + -α = 1 - α by ring]
  rw [hcov, h_split_cov, intervalIntegral.integral_sub hint_in hint_tan, h_split_c]
  dsimp [y₀, δ, d] at h_tan_eq ⊢
  linarith [h_tan_eq]

end MatchedInterfaceRegime

end Papers.arxiv_2402_05250
