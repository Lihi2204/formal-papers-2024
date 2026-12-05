module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00709.DriverCalculus
public import Papers.arxiv_2404_00709.ODEEstimates

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Expectation Continuity and Volterra ODE Comparison in $x = \tilde\lambda(s)^2$

Analytical and stochastic-expectation infrastructure shared by the moment bounds of Section 3
(`\label{sec:proofs}`) of Morfe–Otto–Wagner:
1. `continuous_integral_of_isMultiItoProcess`: continuity of $s \mapsto \mathbb{E}[Z_s]$ for any
   `IsMultiItoProcess` on `MultiWienerSpace κ` via dominated convergence and running-supremum
   $L^2$ bounds (`IsMultiItoProcess.memLp_sSup_abs_Icc`).
2. `integral_sub_eq_of_isMultiItoProcess`: increment formula
   $\mathbb{E}[Z_t] - \mathbb{E}[Z_s] = \int_{(s, t]} \mathbb{E}[a_v]\,dv$ for $0 \le s \le t$.
3. `setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le`: conversion from $\mathbb{R}_{\ge 0}$
   set integrals over `Set.Ioc s t` to real interval integrals $\int_s^t g(x)\,dx$.
4. `rpow_ode_integral_eq_bound` and `rpow_ode_integral_le_bound`: change-of-variables ODE
   comparison in $x = \tilde\lambda(s)^2 = 1 + \varepsilon^2 s \ge 1$ for integral equations and
   integral inequalities.
5. `integral_pow_seven_div_mul_exp_le`: explicit kernel estimate
   $\int_1^x (x / y)^7 e^{\alpha(y - x)}\,dy \le 758\,\alpha^{-1}$ for $\alpha \ge 4$, $x \ge 1$.

## Main declarations

* `Papers.«arxiv-2404.00709».continuous_integral_of_isMultiItoProcess`,
  `Papers.«arxiv-2404.00709».integral_sub_eq_of_isMultiItoProcess`,
  `Papers.«arxiv-2404.00709».setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le`,
  `Papers.«arxiv-2404.00709».rpow_ode_integral_eq_bound`,
  `Papers.«arxiv-2404.00709».rpow_ode_integral_le_bound`,
  `Papers.«arxiv-2404.00709».integral_pow_seven_div_mul_exp_le`.

## Source correspondence

* `7009527.tex`: Section 3 (`\label{adda02}`, `\label{adda05}`,
  `\label{eqn4mb}`, and `\label{adda10}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

section ODEComparisonHelpers

/-- The expectation $s \mapsto \mathbb{E}[Z_s]$ of any `IsMultiItoProcess` on
`MultiWienerSpace κ` is continuous on $\mathbb{R}_{\ge 0}$ by dominated convergence with the
running supremum $L^2$ bound `IsMultiItoProcess.memLp_sSup_abs_Icc`. -/
theorem continuous_integral_of_isMultiItoProcess {κ : Type*} [Fintype κ]
    {Z : ℝ≥0 → MultiWienerSpace κ → ℝ} {Z₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hZ : IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) Z Z₀ a b) :
    Continuous (fun s : ℝ≥0 ↦ ∫ ω, Z s ω ∂multiWienerMeasure κ) := by
  let P := multiWienerMeasure κ
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun t ↦ multiWienerCoord k t ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hcont_on (T : ℝ≥0) : ContinuousOn (fun s : ℝ≥0 ↦ ∫ ω, Z s ω ∂P) (Icc 0 T) := by
    let bound : MultiWienerSpace κ → ℝ := fun ω ↦ sSup ((fun s ↦ |Z s ω|) '' Icc 0 T)
    have hbound_int : Integrable bound P :=
      (hZ.memLp_sSup_abs_Icc hW_cont T).integrable one_le_two
    refine continuousOn_of_dominated
      (fun s _ ↦ (hZ.memLp_X s).aestronglyMeasurable)
      (fun s hs ↦ ?_)
      hbound_int
      (by
        filter_upwards [hZ.ae_continuous_X] with ω hω
        exact hω.continuousOn)
    filter_upwards [hZ.ae_continuous_X] with ω hω
    rw [Real.norm_eq_abs]
    have hbdd : BddAbove ((fun r ↦ |Z r ω|) '' Icc 0 T) :=
      (isCompact_Icc.image hω.abs).bddAbove
    exact le_csSup hbdd ⟨s, hs, rfl⟩
  rw [continuous_iff_continuousAt]
  intro s
  have hnhds : Icc (0 : ℝ≥0) (s + 1) ∈ 𝓝 s := by
    have heq : Icc (0 : ℝ≥0) (s + 1) = Iic (s + 1) := by
      ext x; simp [zero_le]
    rw [heq]
    exact Iic_mem_nhds (lt_add_of_pos_right s zero_lt_one)
  exact (hcont_on (s + 1)).continuousAt hnhds

/-- For any `IsMultiItoProcess` $Z$ and $0 \le s \le t$,
$\mathbb{E}[Z_t] - \mathbb{E}[Z_s] = \int_{(s, t]} \mathbb{E}[a_v]\,dv$. -/
theorem integral_sub_eq_of_isMultiItoProcess {κ : Type*} [Fintype κ]
    {Z : ℝ≥0 → MultiWienerSpace κ → ℝ} {Z₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hZ : IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) Z Z₀ a b)
    {s t : ℝ≥0} (hst : s ≤ t) :
    (∫ ω, Z t ω ∂multiWienerMeasure κ) - (∫ ω, Z s ω ∂multiWienerMeasure κ) =
      ∫ v in Ioc s t, (∫ ω, a v ω ∂multiWienerMeasure κ) ∂nnvolume := by
  let P := multiWienerMeasure κ
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun r ↦ multiWienerCoord k r ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have ht := hZ.integral_eq hW_cont t
  have hs := hZ.integral_eq hW_cont s
  have hint : IntegrableOn (fun v : ℝ≥0 ↦ ∫ ω, a v ω ∂P) (Ioc 0 t) nnvolume := by
    have hm := (hZ.brownianIntegrable_drift.memLp_timeMeasure t).integrable one_le_two
    rw [timeMeasure_eq_nnvolume_restrict] at hm
    exact hm.integral_prod_left
  have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc zero_le hst
  have hdisj : Disjoint (Ioc (0 : ℝ≥0) s) (Ioc s t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsplit := setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (Ioc_subset_Ioc_right hst))
    (hint.mono_set (Ioc_subset_Ioc_left zero_le))
  rw [hunion] at hsplit
  linarith [ht, hs, hsplit]

/-- Convert a set integral over `Set.Ioc s t` in `ℝ≥0` against `nnvolume` to a real interval
integral `∫ x in (s : ℝ)..(t : ℝ), g x` for $s \le t$ and $g$ continuous on $[0, t]$. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral_of_le {s t : ℝ≥0} (hst : s ≤ t) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (0 : ℝ) (t : ℝ))) :
    (∫ v in Ioc s t, g (v : ℝ) ∂nnvolume) = ∫ x in (s : ℝ)..(t : ℝ), g x := by
  have hst_r : (s : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr hst
  have hint_t : IntervalIntegrable g volume 0 (t : ℝ) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le t.coe_nonneg).mpr hg.integrableOn_Icc
  have hint_0s : IntervalIntegrable g volume 0 (s : ℝ) :=
    hint_t.mono_set (by
      rw [uIcc_of_le t.coe_nonneg, uIcc_of_le s.coe_nonneg]
      exact Icc_subset_Icc_right hst_r)
  have hint_st : IntervalIntegrable g volume (s : ℝ) (t : ℝ) :=
    hint_t.mono_set (by
      rw [uIcc_of_le t.coe_nonneg, uIcc_of_le hst_r]
      exact Icc_subset_Icc_left s.coe_nonneg)
  have hadj := intervalIntegral.integral_add_adjacent_intervals hint_0s hint_st
  have h0t := setIntegral_Ioc_nnvolume_eq_intervalIntegral t hg
  have h0s := setIntegral_Ioc_nnvolume_eq_intervalIntegral s
    (hg.mono (Icc_subset_Icc_right hst_r))
  have hg_int : IntegrableOn (fun v : ℝ≥0 ↦ g (v : ℝ)) (Ioc 0 t) nnvolume := by
    have hcont_nn : ContinuousOn (fun v : ℝ≥0 ↦ g (v : ℝ)) (Icc 0 t) :=
      hg.comp NNReal.continuous_coe.continuousOn fun v hv ↦
        ⟨v.coe_nonneg, NNReal.coe_le_coe.mpr hv.2⟩
    exact hcont_nn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hunion : Ioc (0 : ℝ≥0) s ∪ Ioc s t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc zero_le hst
  have hdisj : Disjoint (Ioc (0 : ℝ≥0) s) (Ioc s t) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2.1
  have hsplit := setIntegral_union hdisj measurableSet_Ioc
    (hg_int.mono_set (Ioc_subset_Ioc_right hst))
    (hg_int.mono_set (Ioc_subset_Ioc_left zero_le))
  rw [hunion] at hsplit
  linarith [hadj, h0t, h0s, hsplit]

/-- Integrating-factor comparison for an exact Volterra integral identity
$M(t) = \int_0^t \big(\frac{\alpha \varepsilon^2}{1 + \varepsilon^2 v} M(v) + R(v)\big)\,dv$:
for $\varepsilon \ne 0$ and $x = \tilde\lambda(s)^2 = 1 + \varepsilon^2 s \ge 1$,
$$M(s) \le x^\alpha \int_1^x y^{-\alpha} \frac{1}{\varepsilon^2}
  R\!\left(\frac{y - 1}{\varepsilon^2}\right) dy.$$ -/
theorem rpow_ode_integral_eq_bound {M R : ℝ → ℝ} {ε α : ℝ} (hε : ε ≠ 0)
    (hM_cont : ContinuousOn M (Ici 0)) (hR_cont : ContinuousOn R (Ici 0))
    (hM_eq : ∀ t : ℝ, 0 ≤ t →
      M t = ∫ v in (0 : ℝ)..t, (α * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v))
    (s : ℝ) (hs : 0 ≤ s) :
    M s ≤ ((effDiffProxy ε s) ^ 2) ^ α *
      ∫ y in (1 : ℝ)..((effDiffProxy ε s) ^ 2),
        y ^ (-α) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  let g_s (v : ℝ) : ℝ := α * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v
  have hg_s_cont : ContinuousOn g_s (Ici 0) := by
    refine ((continuousOn_const.div ?_ fun v hv ↦
      (one_add_sq_mul_pos hv).ne').mul hM_cont).add hR_cont
    fun_prop
  have hM_deriv : ∀ t : ℝ, 0 < t → HasDerivAt M (g_s t) t := by
    intro t ht
    have hint : IntervalIntegrable g_s volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
        ((hg_s_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hprim : HasDerivAt (fun r : ℝ ↦ ∫ v in (0 : ℝ)..r, g_s v) (g_s t) t :=
      intervalIntegral.integral_hasDerivAt_right hint
        (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ hz ↦
          hg_s_cont.continuousAt (Ici_mem_nhds hz)) t ht)
        (hg_s_cont.continuousAt (Ici_mem_nhds ht))
    refine hprim.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with r hr
    exact hM_eq r hr.le
  let b : ℝ := (effDiffProxy ε s) ^ 2
  have hb : 1 ≤ b := one_le_effDiffProxy_sq hs
  let u (x : ℝ) : ℝ := M ((x - 1) / ε ^ 2)
  let g (x : ℝ) : ℝ := (ε ^ 2)⁻¹ * R ((x - 1) / ε ^ 2)
  have hmap_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ (x - 1) / ε ^ 2 := fun x hx ↦
    div_nonneg (sub_nonneg.mpr hx) hε2_pos.le
  have hu_cont : ContinuousOn u (Icc 1 b) :=
    hM_cont.comp (by fun_prop) fun x hx ↦ hmap_nonneg x hx.1
  have hg_cont : ContinuousOn g (Icc 1 b) :=
    continuousOn_const.mul (hR_cont.comp (by fun_prop) fun x hx ↦ hmap_nonneg x hx.1)
  have hu_diff : ∀ x ∈ Ioo 1 b, DifferentiableAt ℝ u x := by
    intro x hx
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε ^ 2) (ε ^ 2)⁻¹ x :=
      (((hasDerivAt_id x).sub_const (1 : ℝ)).div_const (ε ^ 2)).congr_deriv (by simp)
    have ht_pos : 0 < (x - 1) / ε ^ 2 := div_pos (sub_pos.mpr hx.1) hε2_pos
    exact ((hM_deriv _ ht_pos).comp x hinner).differentiableAt
  have hineq : ∀ x ∈ Ioo 1 b, deriv u x - α / x * u x ≤ g x := by
    intro x hx
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε ^ 2) (ε ^ 2)⁻¹ x :=
      (((hasDerivAt_id x).sub_const (1 : ℝ)).div_const (ε ^ 2)).congr_deriv (by simp)
    have ht_pos : 0 < (x - 1) / ε ^ 2 := div_pos (sub_pos.mpr hx.1) hε2_pos
    change deriv (M ∘ fun y : ℝ ↦ (y - 1) / ε ^ 2) x - α / x * u x ≤ g x
    rw [((hM_deriv _ ht_pos).comp x hinner).deriv]
    have hx_eq : 1 + ε ^ 2 * ((x - 1) / ε ^ 2) = x := by
      field_simp [hε2_pos.ne']; ring
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    dsimp only [g_s, u, g]
    rw [hx_eq]
    have hcancel : (α * ε ^ 2 / x * M ((x - 1) / ε ^ 2) + R ((x - 1) / ε ^ 2)) * (ε ^ 2)⁻¹ -
        α / x * M ((x - 1) / ε ^ 2) = (ε ^ 2)⁻¹ * R ((x - 1) / ε ^ 2) := by
      field_simp [hε2_pos.ne', hx_pos.ne']
      ring
    linarith [hcancel]
  have hcomp := le_rpow_mul_add_integral_of_deriv_sub_le hb hu_cont hu_diff hg_cont hineq
    (right_mem_Icc.mpr hb)
  have hu1 : u 1 = 0 := by
    dsimp only [u]; simp [hM_eq 0 le_rfl]
  have hub : u b = M s := by
    dsimp only [u, b]
    rw [effDiffProxy_sq hs]
    congr 1
    field_simp [hε2_pos.ne']
    ring
  rw [hub, hu1, mul_zero, zero_add] at hcomp
  exact hcomp

/-- Integrating-factor comparison for an integral inequality
$M(t) - M(s) \le
\int_s^t \big(\frac{\alpha \varepsilon^2}{1 + \varepsilon^2 v} M(v) + R(v)\big)\,dv$
for all $0 \le s \le t$ with $M(0) = 0$ and $\alpha \ge 0$, obtained by applying
`le_rpow_mul_add_integral_of_deriv_sub_le` to the smooth upper barrier
$W(t) := \int_0^t \big(\frac{\alpha \varepsilon^2}{1 + \varepsilon^2 v} M(v) + R(v)\big)\,dv$. -/
theorem rpow_ode_integral_le_bound {M R : ℝ → ℝ} {ε α : ℝ} (hε : ε ≠ 0) (hα : 0 ≤ α)
    (hM0 : M 0 = 0) (hM_cont : ContinuousOn M (Ici 0)) (hR_cont : ContinuousOn R (Ici 0))
    (hM_le : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
      M t - M s ≤ ∫ v in s..t, (α * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v))
    (s : ℝ) (hs : 0 ≤ s) :
    M s ≤ ((effDiffProxy ε s) ^ 2) ^ α *
      ∫ y in (1 : ℝ)..((effDiffProxy ε s) ^ 2),
        y ^ (-α) * ((ε ^ 2)⁻¹ * R ((y - 1) / ε ^ 2)) := by
  have hε2_pos : 0 < ε ^ 2 := sq_pos_of_ne_zero hε
  let g_s (v : ℝ) : ℝ := α * ε ^ 2 / (1 + ε ^ 2 * v) * M v + R v
  have hg_s_cont : ContinuousOn g_s (Ici 0) := by
    refine ((continuousOn_const.div ?_ fun v hv ↦
      (one_add_sq_mul_pos hv).ne').mul hM_cont).add hR_cont
    fun_prop
  let W (t : ℝ) : ℝ := ∫ v in (0 : ℝ)..t, g_s v
  have hMW (t : ℝ) (ht : 0 ≤ t) : M t ≤ W t := by
    have h0 := hM_le 0 t le_rfl ht
    rw [hM0, sub_zero] at h0
    exact h0
  have hW_cont : ContinuousOn W (Ici 0) := by
    intro t ht
    rw [Set.mem_Ici] at ht
    have hint : IntervalIntegrable g_s volume 0 (t + 1) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : (0 : ℝ) ≤ t + 1)).mpr
        ((hg_s_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    have hc2 := intervalIntegral.continuousOn_primitive_interval' hint
      (left_mem_uIcc (a := 0) (b := t + 1))
    rw [uIcc_of_le (by linarith : (0 : ℝ) ≤ t + 1)] at hc2
    exact (hc2 t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, by simp, fun x hx ↦ ⟨hx.2, le_of_lt hx.1⟩⟩)
  have hW_deriv : ∀ t : ℝ, 0 < t → HasDerivAt W (g_s t) t := by
    intro t ht
    have hint : IntervalIntegrable g_s volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
        ((hg_s_cont.mono Icc_subset_Ici_self).integrableOn_Icc)
    exact intervalIntegral.integral_hasDerivAt_right hint
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun _ hz ↦
        hg_s_cont.continuousAt (Ici_mem_nhds hz)) t ht)
      (hg_s_cont.continuousAt (Ici_mem_nhds ht))
  let b : ℝ := (effDiffProxy ε s) ^ 2
  have hb : 1 ≤ b := one_le_effDiffProxy_sq hs
  let u (x : ℝ) : ℝ := W ((x - 1) / ε ^ 2)
  let g (x : ℝ) : ℝ := (ε ^ 2)⁻¹ * R ((x - 1) / ε ^ 2)
  have hmap_nonneg : ∀ x : ℝ, 1 ≤ x → 0 ≤ (x - 1) / ε ^ 2 := fun x hx ↦
    div_nonneg (sub_nonneg.mpr hx) hε2_pos.le
  have hu_cont : ContinuousOn u (Icc 1 b) :=
    hW_cont.comp (by fun_prop) fun x hx ↦ hmap_nonneg x hx.1
  have hg_cont : ContinuousOn g (Icc 1 b) :=
    continuousOn_const.mul (hR_cont.comp (by fun_prop) fun x hx ↦ hmap_nonneg x hx.1)
  have hu_diff : ∀ x ∈ Ioo 1 b, DifferentiableAt ℝ u x := by
    intro x hx
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε ^ 2) (ε ^ 2)⁻¹ x :=
      (((hasDerivAt_id x).sub_const (1 : ℝ)).div_const (ε ^ 2)).congr_deriv (by simp)
    have ht_pos : 0 < (x - 1) / ε ^ 2 := div_pos (sub_pos.mpr hx.1) hε2_pos
    exact ((hW_deriv _ ht_pos).comp x hinner).differentiableAt
  have hineq : ∀ x ∈ Ioo 1 b, deriv u x - α / x * u x ≤ g x := by
    intro x hx
    have hinner : HasDerivAt (fun y : ℝ ↦ (y - 1) / ε ^ 2) (ε ^ 2)⁻¹ x :=
      (((hasDerivAt_id x).sub_const (1 : ℝ)).div_const (ε ^ 2)).congr_deriv (by simp)
    have ht_pos : 0 < (x - 1) / ε ^ 2 := div_pos (sub_pos.mpr hx.1) hε2_pos
    change deriv (W ∘ fun y : ℝ ↦ (y - 1) / ε ^ 2) x - α / x * u x ≤ g x
    rw [((hW_deriv _ ht_pos).comp x hinner).deriv]
    have hx_eq : 1 + ε ^ 2 * ((x - 1) / ε ^ 2) = x := by
      field_simp [hε2_pos.ne']; ring
    have hx_pos : 0 < x := zero_lt_one.trans hx.1
    have hle_MW : M ((x - 1) / ε ^ 2) ≤ W ((x - 1) / ε ^ 2) := hMW _ ht_pos.le
    dsimp only [g_s, u, g]
    rw [hx_eq]
    have hcoeff_nn : 0 ≤ α * ε ^ 2 / x := div_nonneg (mul_nonneg hα hε2_pos.le) hx_pos.le
    have hstep1 : (α * ε ^ 2 / x * M ((x - 1) / ε ^ 2) + R ((x - 1) / ε ^ 2)) * (ε ^ 2)⁻¹ ≤
        (α * ε ^ 2 / x * W ((x - 1) / ε ^ 2) + R ((x - 1) / ε ^ 2)) * (ε ^ 2)⁻¹ := by
      gcongr
    have hcancel : (α * ε ^ 2 / x * W ((x - 1) / ε ^ 2) + R ((x - 1) / ε ^ 2)) * (ε ^ 2)⁻¹ -
        α / x * W ((x - 1) / ε ^ 2) = (ε ^ 2)⁻¹ * R ((x - 1) / ε ^ 2) := by
      field_simp [hε2_pos.ne', hx_pos.ne']
      ring
    linarith [hstep1, hcancel]
  have hcomp := le_rpow_mul_add_integral_of_deriv_sub_le hb hu_cont hu_diff hg_cont hineq
    (right_mem_Icc.mpr hb)
  have hu1 : u 1 = 0 := by
    dsimp only [u, W]; simp
  have hub : u b = W s := by
    dsimp only [u, b]
    rw [effDiffProxy_sq hs]
    congr 1
    field_simp [hε2_pos.ne']
    ring
  rw [hub, hu1, mul_zero, zero_add] at hcomp
  exact (hMW s hs).trans hcomp

/-- Exponential-kernel bound $\int_1^x (x / y)^7 e^{\alpha(y - x)}\,dy \le 758 \alpha^{-1}$ for
$\alpha \ge 4$ and $x \ge 1$ (`\label{eqn4mb}`). -/
theorem integral_pow_seven_div_mul_exp_le {α x : ℝ} (hα : 4 ≤ α) (hx : 1 ≤ x) :
    ∫ y in (1 : ℝ)..x, (x / y) ^ 7 * Real.exp (α * (y - x)) ≤ 758 * α⁻¹ := by
  have hα_pos : 0 < α := by linarith
  have hexp_int {a b : ℝ} (hab : a ≤ b) :
      ∫ y in a..b, Real.exp (α * (y - x)) ≤ α⁻¹ * Real.exp (α * (b - x)) := by
    have hderiv : ∀ y ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ α⁻¹ * Real.exp (α * (t - x))) (Real.exp (α * (y - x))) y := by
      intro y _
      have hlin : HasDerivAt (fun t : ℝ ↦ α * (t - x)) α y := by
        simpa only [id_eq, mul_one] using (((hasDerivAt_id y).sub_const x).const_mul α)
      refine ((hlin.exp).const_mul α⁻¹).congr_deriv ?_
      field_simp [hα_pos.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) a b)]
    have hnn : 0 ≤ α⁻¹ * Real.exp (α * (a - x)) :=
      mul_nonneg (inv_nonneg.mpr hα_pos.le) (Real.exp_pos _).le
    have _ := hab
    linarith
  have hcont : ContinuousOn (fun y : ℝ ↦ (x / y) ^ 7 * Real.exp (α * (y - x))) (Icc 1 x) := by
    intro y hy
    exact (((continuousAt_const.div continuousAt_id (zero_lt_one.trans_le hy.1).ne').pow 7).mul
      (by fun_prop)).continuousWithinAt
  have hint : IntervalIntegrable (fun y : ℝ ↦ (x / y) ^ 7 * Real.exp (α * (y - x))) volume 1 x := by
    rw [← uIcc_of_le hx] at hcont; exact hcont.intervalIntegrable
  rcases le_or_gt x 2 with hx2 | hx2
  · have hmono : ∫ y in (1 : ℝ)..x, (x / y) ^ 7 * Real.exp (α * (y - x)) ≤
        ∫ y in (1 : ℝ)..x, 128 * Real.exp (α * (y - x)) := by
      refine intervalIntegral.integral_mono_on hx hint
        (Continuous.intervalIntegrable (by fun_prop) 1 x) fun y hy ↦ ?_
      have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
      have hdiv_le : x / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by linarith [hy.1, hy.2, hx2])
      have hdiv_nn : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
      have hpow : (x / y) ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ hdiv_nn hdiv_le 7
      norm_num at hpow
      exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    rw [intervalIntegral.integral_const_mul] at hmono
    have he := hexp_int hx
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at he
    linarith [inv_nonneg.mpr hα_pos.le]
  · set m : ℝ := x / 2
    have hm1 : 1 ≤ m := by dsimp [m]; linarith
    have hmx : m ≤ x := by dsimp [m]; linarith
    have hint1 : IntervalIntegrable (fun y : ℝ ↦ (x / y) ^ 7 * Real.exp (α * (y - x))) volume 1 m :=
      hint.mono_set (by rw [uIcc_of_le hx, uIcc_of_le hm1]; exact Icc_subset_Icc_right hmx)
    have hint2 : IntervalIntegrable (fun y : ℝ ↦ (x / y) ^ 7 * Real.exp (α * (y - x))) volume m x :=
      hint.mono_set (by rw [uIcc_of_le hx, uIcc_of_le hmx]; exact Icc_subset_Icc_left hm1)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hleft : ∫ y in (1 : ℝ)..m, (x / y) ^ 7 * Real.exp (α * (y - x)) ≤ 630 * α⁻¹ := by
      have hm_le : ∫ y in (1 : ℝ)..m, (x / y) ^ 7 * Real.exp (α * (y - x)) ≤
          ∫ y in (1 : ℝ)..m, x ^ 7 * Real.exp (α * (m - x)) := by
        refine intervalIntegral.integral_mono_on hm1 hint1 intervalIntegrable_const fun y hy ↦ ?_
        have hy_pos : 0 < y := zero_lt_one.trans_le hy.1
        have hdiv : x / y ≤ x := div_le_self (by linarith) hy.1
        have hdiv_nn : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
        have hpow : (x / y) ^ 7 ≤ x ^ 7 := pow_le_pow_left₀ hdiv_nn hdiv 7
        have hexp : Real.exp (α * (y - x)) ≤ Real.exp (α * (m - x)) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hy.2]) hα_pos.le)
        exact mul_le_mul hpow hexp (Real.exp_pos _).le (pow_nonneg (by linarith) 7)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm_le
      have hlen : m - 1 ≤ x := by dsimp [m]; linarith
      have h8 : (m - 1) * (x ^ 7 * Real.exp (α * (m - x))) ≤ x ^ 8 * Real.exp (α * (m - x)) := by
        have hpos : 0 ≤ x ^ 7 * Real.exp (α * (m - x)) :=
          mul_nonneg (pow_nonneg (by linarith) 7) (Real.exp_pos _).le
        nlinarith [show x ^ 8 = x * x ^ 7 by ring]
      have ht_pos : 0 < m := zero_lt_one.trans_le hm1
      have hz_nn : 0 ≤ α * m := mul_nonneg hα_pos.le ht_pos.le
      have hexp_ge : (α * m) ^ 8 / 40320 ≤ Real.exp (α * m) := by
        have hsum := Real.sum_le_exp_of_nonneg hz_nn 9
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
        norm_num at hsum
        have hpos_terms : 0 ≤ 1 + α * m + (α * m) ^ 2 / 2 + (α * m) ^ 3 / 6 +
            (α * m) ^ 4 / 24 + (α * m) ^ 5 / 120 + (α * m) ^ 6 / 720 + (α * m) ^ 7 / 5040 := by
          positivity
        linarith
      have harg : α * (m - x) = -(α * m) := by dsimp [m]; ring
      rw [harg, Real.exp_neg] at h8 hm_le
      have hden_pos : 0 < Real.exp (α * m) := Real.exp_pos _
      have hx8_eq : x ^ 8 = 256 * m ^ 8 := by dsimp [m]; ring
      have hα8_pos : 0 < α ^ 8 := pow_pos hα_pos 8
      have hm8_le : m ^ 8 ≤ 40320 * Real.exp (α * m) / α ^ 8 := by
        rw [le_div_iff₀ hα8_pos]
        nlinarith [show α ^ 8 * m ^ 8 = (α * m) ^ 8 by ring]
      have hcoeff_le : 256 * 40320 / α ^ 8 ≤ 630 * α⁻¹ := by
        rw [div_le_iff₀ hα8_pos, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ hα_pos]
        have hα7 : (4 : ℝ) ^ 7 ≤ α ^ 7 := pow_le_pow_left₀ (by norm_num) hα 7
        norm_num at hα7
        nlinarith [show α ^ 8 = α * α ^ 7 by ring]
      have htail : x ^ 8 * (Real.exp (α * m))⁻¹ ≤ 630 * α⁻¹ := by
        calc x ^ 8 * (Real.exp (α * m))⁻¹ = 256 * m ^ 8 * (Real.exp (α * m))⁻¹ := by rw [hx8_eq]
          _ ≤ 256 * (40320 * Real.exp (α * m) / α ^ 8) * (Real.exp (α * m))⁻¹ := by gcongr
          _ = (256 * 40320 / α ^ 8) * (Real.exp (α * m) * (Real.exp (α * m))⁻¹) := by ring
          _ = 256 * 40320 / α ^ 8 := by field_simp [hden_pos.ne']
          _ ≤ 630 * α⁻¹ := hcoeff_le
      exact hm_le.trans (h8.trans htail)
    have hright : ∫ y in m..x, (x / y) ^ 7 * Real.exp (α * (y - x)) ≤ 128 * α⁻¹ := by
      have hm_le : ∫ y in m..x, (x / y) ^ 7 * Real.exp (α * (y - x)) ≤
          ∫ y in m..x, 128 * Real.exp (α * (y - x)) := by
        refine intervalIntegral.integral_mono_on hmx hint2
          (Continuous.intervalIntegrable (by fun_prop) m x) fun y hy ↦ ?_
        have hy_pos : 0 < y := (zero_lt_one.trans_le hm1).trans_le hy.1
        have hdiv : x / y ≤ 2 := (div_le_iff₀ hy_pos).mpr (by dsimp [m] at hy; linarith [hy.1])
        have hdiv_nn : 0 ≤ x / y := div_nonneg (by linarith) hy_pos.le
        have hpow : (x / y) ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ hdiv_nn hdiv 7
        norm_num at hpow
        exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      rw [intervalIntegral.integral_const_mul] at hm_le
      have he := hexp_int hmx
      rw [sub_self, mul_zero, Real.exp_zero, mul_one] at he
      linarith [inv_nonneg.mpr hα_pos.le]
    linarith

end ODEComparisonHelpers

end Papers.arxiv_2404_00709
