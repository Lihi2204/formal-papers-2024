module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rand Asswad, Eugenio Cinquemani, Jean-Luc
   Gouzé, "Kalman-based approaches for online estimation of bioreactor dynamics from fluorescent
   reporter measurements", arXiv:2404.16649, https://arxiv.org/abs/2404.16649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16649.MonodAndEquilibria

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Global Asymptotic Stability and Observability Reduction

This module formalizes the global asymptotic stability theorems of Subsection 2.2 and the
continuous-time observer and observability reduction of Section 3 of Asswad, Cinquemani, and Gouzé
(`arXiv:2404.16649`):

1. **Global asymptotic stability**:
   - `tendsto_washout_of_ge`: global asymptotic attractivity of `washoutEquilibrium` on
     `\Omega = \mathbb{R}_+^3` whenever `\mu(s_{\mathrm{in}}) \le d / (1 - \alpha)`.
   - `not_tendsto_washout_of_lt`: instability of `washoutEquilibrium` on
     `\Omega \setminus \{e = 0\}` whenever `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`.
   - `tendsto_coexistence_of_lt`: global asymptotic attractivity of `coexistenceEquilibrium` on
     `\Omega \setminus \{e = 0\}` whenever `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`.
2. **Continuous-time observers and observability reduction**:
   - `IsContinuousObserver`, `IsGlobalContinuousObserver`, output matrix `fluoOutputMat`.
   - Differential elimination `reducedOutput_eq_of_isFluoSolution` recovering
     `z = (d \cdot y + \dot{y}) / \alpha = \mu(x, t) e` from `y = C x = f`.
   - Lie-derivative Jacobian `lieObservabilityJac` and determinant `lieObservabilityDet` for
     Monod kinetics, proving local observability away from the singular manifold
     (`lieObservabilityDet_ne_zero`).

## Main declarations

- `Papers.arxiv_2404_16649.tendsto_washout_of_ge`,
  `Papers.arxiv_2404_16649.not_tendsto_washout_of_lt`,
  `Papers.arxiv_2404_16649.tendsto_coexistence_of_lt`.
- `Papers.arxiv_2404_16649.IsContinuousObserver`,
  `Papers.arxiv_2404_16649.IsGlobalContinuousObserver`,
  `Papers.arxiv_2404_16649.fluoOutputMat`,
  `Papers.arxiv_2404_16649.reducedOutput_eq_of_isFluoSolution`,
  `Papers.arxiv_2404_16649.monodSecondDeriv`,
  `Papers.arxiv_2404_16649.lieObservabilityJac`,
  `Papers.arxiv_2404_16649.lieObservabilityDet`,
  `Papers.arxiv_2404_16649.lieObservabilityDet_eq`,
  `Papers.arxiv_2404_16649.lieObservabilityDet_ne_zero`.

## Source correspondence

Compiled TeX `main.tex` (`arXiv:2404.16649`):
- : `tendsto_washout_of_ge`, `not_tendsto_washout_of_lt`,
  `tendsto_coexistence_of_lt`.
- , : `IsContinuousObserver`,
  `IsGlobalContinuousObserver`, `fluoOutputMat`, `reducedOutput_eq_of_isFluoSolution`,
  `lieObservabilityJac`, `lieObservabilityDet`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory
open scoped Topology Matrix

namespace Papers.arxiv_2404_16649

noncomputable section

/-! ### 1. Global Asymptotic Stability of Steady States -/

section GlobalStability

private lemma biomass_bound_on_Icc {mu : ℝ → ℝ} {alpha sin gamma d t₁ t₂ : ℝ}
    {x : ℝ → Fin 3 → ℝ} (hx : IsFluoSolution (fun y _ ↦ mu (y 0)) alpha sin gamma d (Set.Ici t₁) x)
    {c : ℝ} (ht : t₁ ≤ t₂) (he_pos : ∀ s ∈ Set.Icc t₁ t₂, 0 ≤ x s 1)
    (hrate : ∀ s ∈ Set.Icc t₁ t₂, (1 - alpha) * mu (x s 0) - d ≤ c) :
    x t₂ 1 ≤ x t₁ 1 * Real.exp (c * (t₂ - t₁)) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (-c * (s - t₁)) * x s 1
  have hg_deriv : ∀ s ∈ Set.Icc t₁ t₂, HasDerivAt g
      (Real.exp (-c * (s - t₁)) * (((1 - alpha) * mu (x s 0) - d - c) * x s 1)) s := by
    intro s hs
    have he_d : HasDerivAt (fun u ↦ x u 1) (((1 - alpha) * mu (x s 0) - d) * x s 1) s := by
      convert (hasDerivAt_pi.mp (hx s hs.1)) 1 using 1
      simp only [fluoRhs_one]; ring
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (-c * (u - t₁)))
        (Real.exp (-c * (s - t₁)) * (-c)) s := by
      simpa using ((hasDerivAt_id s).sub_const t₁ |>.const_mul (-c)).exp
    convert hexp_d.mul he_d using 1
    ring
  have hg_anti : AntitoneOn g (Set.Icc t₁ t₂) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₁ t₂) ?_ ?_ ?_
    · exact fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : s ∈ Set.Icc t₁ t₂ := interior_subset hs
      rw [(hg_deriv s hs').deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hrate s hs')) (he_pos s hs'))
  have hle : g t₂ ≤ g t₁ := hg_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  have hgt1 : g t₁ = x t₁ 1 := by simp [g]
  rw [hgt1] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (c * (t₂ - t₁))).le
  dsimp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, show c * (t₂ - t₁) + -c * (t₂ - t₁) = 0 by ring,
    Real.exp_zero, one_mul, mul_comm] at hmul
  exact hmul

private lemma tendsto_atTop_of_antitoneOn {w : ℝ → ℝ} {t₀ : ℝ}
    (hw_anti : AntitoneOn w (Set.Ici t₀)) (hw_bdd : BddBelow (w '' Set.Ici t₀)) :
    Tendsto w atTop (𝓝 (sInf (w '' Set.Ici t₀))) := by
  have hne : (w '' Set.Ici t₀).Nonempty := ⟨w t₀, t₀, le_rfl, rfl⟩
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [eventually_ge_atTop t₀] with t ht
    exact ha.trans_le (csInf_le hw_bdd ⟨t, ht, rfl⟩)
  · obtain ⟨_, ⟨T, hT, rfl⟩, hTb⟩ := exists_lt_of_csInf_lt hne hb
    filter_upwards [eventually_ge_atTop T] with t ht
    exact (hw_anti hT (hT.trans ht) ht).trans_lt hTb

/-- **Global attractivity of `washoutEquilibrium` when `\mu(s_{\mathrm{in}}) \le
d / (1 - \alpha)`**: every solution starting in `\Omega = \mathbb{R}_+^3` converges to
`(s_{\mathrm{in}}, 0, 0)ᵀ`. -/
theorem tendsto_washout_of_ge {mumax ks alpha sin gamma d t₀ : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hsin : 0 < sin) (hgamma : 0 < gamma) (hd : 0 < d)
    (hge : monodRate mumax ks sin ≤ d / (1 - alpha))
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution (fun y _ ↦ monodRate mumax ks (y 0)) alpha sin gamma d (Set.Ici t₀) x)
    (hs₀ : 0 ≤ x t₀ 0) (he₀ : 0 ≤ x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) :
    Tendsto x atTop (𝓝 (washoutEquilibrium sin)) := by
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  obtain ⟨hnn, _⟩ := fluoSolution_monod_nonneg hmumax hks halpha0.le hsin hd hx hs₀ he₀ hf₀
  have he_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le he₀ with he_zero | he_pos
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t₀] with t ht
      have hrate_le : ∀ s ∈ Set.Icc t₀ t,
          (1 - alpha) * monodRate mumax ks (x s 0) - d ≤ (1 - alpha) * mumax - d := by
        intro s hs
        have hlt := monodRate_lt_mumax hmumax hks (hnn s hs.1).1
        nlinarith
      have hub := biomass_bound_on_Icc hx ht (fun s hs ↦ (hnn s hs.1).2.1) hrate_le
      rw [← he_zero, zero_mul] at hub
      exact (le_antisymm hub (hnn t ht).2.1).symm
    · have hcons1 := fun t (ht : t₀ ≤ t) ↦
        (fluoSolution_conservation_components halpha0.ne' hgamma.ne' hx ht).1
      let C₁ := |x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin|
      have hs_ub : ∀ t ≥ t₀, x t 0 ≤ sin + C₁ * Real.exp (-d * (t - t₀)) := by
        intro t ht
        have hc := hcons1 t ht
        have hf_nn := (hnn t ht).2.2
        have hcoeff_nn : 0 ≤ 1 / (alpha * gamma) := by positivity
        have hres : x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin ≤ C₁ := le_abs_self _
        have hexp_nn : 0 ≤ Real.exp (-d * (t - t₀)) := (Real.exp_pos _).le
        nlinarith
      have hL : ∀ t ≥ t₀,
          (1 - alpha) * monodRate mumax ks (x t 0) - d ≤
            (1 - alpha) * (mumax / ks) * C₁ * Real.exp (-d * (t - t₀)) := by
        intro t ht
        have hs0_nn := (hnn t ht).1
        have hlip := monodRate_sub_le_lipschitz hmumax.le hks hs0_nn hsin.le
        have hmu_sin : (1 - alpha) * monodRate mumax ks sin ≤ d := by
          rwa [le_div_iff₀ h1a, mul_comm] at hge
        have hdiff_le : monodRate mumax ks (x t 0) - monodRate mumax ks sin ≤
            (mumax / ks) * (C₁ * Real.exp (-d * (t - t₀))) := by
          rcases le_total (x t 0) sin with hle_s | hge_s
          · have hmono : monodRate mumax ks (x t 0) ≤ monodRate mumax ks sin := by
              rcases eq_or_lt_of_le hle_s with heq | hlt_s
              · rw [heq]
              · exact (strictMonoOn_monodRate hmumax hks hs0_nn hsin.le hlt_s).le
            have hnonneg : 0 ≤ (mumax / ks) * (C₁ * Real.exp (-d * (t - t₀))) := by positivity
            linarith
          · calc monodRate mumax ks (x t 0) - monodRate mumax ks sin
                ≤ |monodRate mumax ks (x t 0) - monodRate mumax ks sin| := le_abs_self _
              _ ≤ (mumax / ks) * |x t 0 - sin| := hlip
              _ = (mumax / ks) * (x t 0 - sin) := by rw [abs_of_nonneg (sub_nonneg.mpr hge_s)]
              _ ≤ (mumax / ks) * (C₁ * Real.exp (-d * (t - t₀))) :=
                  mul_le_mul_of_nonneg_left (by linarith [hs_ub t ht]) (by positivity)
        nlinarith
      let K : ℝ := (1 - alpha) * (mumax / ks) * C₁ / d
      let w : ℝ → ℝ := fun t ↦ x t 1 * Real.exp (K * Real.exp (-d * (t - t₀)))
      have hw_deriv : ∀ t ≥ t₀, HasDerivAt w
          (x t 1 * Real.exp (K * Real.exp (-d * (t - t₀))) *
            ((1 - alpha) * monodRate mumax ks (x t 0) - d -
              (1 - alpha) * (mumax / ks) * C₁ * Real.exp (-d * (t - t₀)))) t := by
        intro t ht
        have he_d : HasDerivAt (fun u ↦ x u 1)
            (((1 - alpha) * monodRate mumax ks (x t 0) - d) * x t 1) t := by
          convert (hasDerivAt_pi.mp (hx t ht)) 1 using 1
          simp only [fluoRhs_one]; ring
        have hexp1 : HasDerivAt (fun u ↦ Real.exp (-d * (u - t₀)))
            (Real.exp (-d * (t - t₀)) * (-d)) t := by
          simpa using ((hasDerivAt_id t).sub_const t₀ |>.const_mul (-d)).exp
        have hexp2 : HasDerivAt (fun u ↦ Real.exp (K * Real.exp (-d * (u - t₀))))
            (Real.exp (K * Real.exp (-d * (t - t₀))) *
              (K * (Real.exp (-d * (t - t₀)) * (-d)))) t :=
          (hexp1.const_mul K).exp
        convert he_d.mul hexp2 using 1
        dsimp [K]
        field_simp [hd.ne']
        ring
      have hw_anti : AntitoneOn w (Set.Ici t₀) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) ?_ ?_ ?_
        · exact fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
        · exact fun t ht ↦ (hw_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ici t₀ := interior_subset ht
          rw [(hw_deriv t ht').deriv]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (hnn t ht').2.1 (Real.exp_pos _).le)
            (sub_nonpos.mpr (hL t ht'))
      have hw_bdd : BddBelow (w '' Set.Ici t₀) :=
        ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact mul_nonneg (hnn t ht).2.1 (Real.exp_pos _).le⟩
      let w_lim := sInf (w '' Set.Ici t₀)
      have hw_lim : Tendsto w atTop (𝓝 w_lim) := tendsto_atTop_of_antitoneOn hw_anti hw_bdd
      have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-d * (t - t₀))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
          (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
      have hfactor_lim : Tendsto (fun t : ℝ ↦ Real.exp (-(K * Real.exp (-d * (t - t₀)))))
          atTop (𝓝 1) := by
        have h0 : Tendsto (fun t : ℝ ↦ -(K * Real.exp (-d * (t - t₀)))) atTop (𝓝 0) := by
          simpa using (hexp_zero.const_mul K).neg
        have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-(K * Real.exp (-d * (t - t₀)))))
            atTop (𝓝 (Real.exp 0)) :=
          (Real.continuous_exp.tendsto 0).comp h0
        rwa [Real.exp_zero] at h1
      have he_conv : Tendsto (fun t ↦ x t 1) atTop (𝓝 w_lim) := by
        have hmul := hw_lim.mul hfactor_lim
        rw [mul_one] at hmul
        refine hmul.congr fun t ↦ ?_
        dsimp [w]
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hw_nonneg : 0 ≤ w_lim :=
        ge_of_tendsto he_conv (by
          filter_upwards [eventually_ge_atTop t₀] with t ht
          exact (hnn t ht).2.1)
      have hw_zero : w_lim = 0 := by
        refine le_antisymm ?_ hw_nonneg
        by_contra hpos_w
        push Not at hpos_w
        have hx_lim := tendsto_state_of_tendsto_biomass halpha0.ne' h1a.ne' hgamma.ne' hd hx he_conv
        have hs_conv : Tendsto (fun t ↦ x t 0) atTop
            (𝓝 (sin - (1 / (gamma * (1 - alpha))) * w_lim)) := by
          simpa using (tendsto_pi_nhds.mp hx_lim) 0
        let s_inf := sin - (1 / (gamma * (1 - alpha))) * w_lim
        have hs_inf_nn : 0 ≤ s_inf :=
          ge_of_tendsto hs_conv (by
            filter_upwards [eventually_ge_atTop t₀] with t ht
            exact (hnn t ht).1)
        have hs_inf_lt : s_inf < sin := by
          have : 0 < (1 / (gamma * (1 - alpha))) * w_lim := by positivity
          dsimp [s_inf]; linarith
        have hmu_lt : monodRate mumax ks s_inf < monodRate mumax ks sin :=
          strictMonoOn_monodRate hmumax hks hs_inf_nn hsin.le hs_inf_lt
        have hmu_sin : (1 - alpha) * monodRate mumax ks sin ≤ d := by
          rwa [le_div_iff₀ h1a, mul_comm] at hge
        have hrate_neg : (1 - alpha) * monodRate mumax ks s_inf - d < 0 := by nlinarith
        let δ := (d - (1 - alpha) * monodRate mumax ks s_inf) / 2
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hmu_conv : Tendsto (fun t ↦ (1 - alpha) * monodRate mumax ks (x t 0) - d) atTop
            (𝓝 ((1 - alpha) * monodRate mumax ks s_inf - d)) := by
          have hcont_mu : ContinuousAt (monodRate mumax ks) s_inf :=
            (hasDerivAt_monodRate mumax ks (by linarith)).continuousAt
          exact (tendsto_const_nhds.mul (hcont_mu.tendsto.comp hs_conv)).sub tendsto_const_nhds
        obtain ⟨T, hT⟩ := eventually_atTop.mp
          ((hmu_conv.eventually (Iio_mem_nhds
            (show (1 - alpha) * monodRate mumax ks s_inf - d < -δ by dsimp [δ]; linarith))).and
            (eventually_ge_atTop t₀))
        have he_decay : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
          have hdecay : Tendsto (fun t ↦ x T 1 * Real.exp (-δ * (t - T))) atTop (𝓝 0) := by
            have h0 := tendsto_const_nhds (x := x T 1) |>.mul (Real.tendsto_exp_atBot.comp
              (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hδ)
                (tendsto_atTop_add_const_right atTop (-T) tendsto_id)))
            simpa [sub_eq_add_neg] using h0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
            hdecay ?_ ?_
          · filter_upwards [eventually_ge_atTop t₀] with t ht
            exact (hnn t ht).2.1
          · filter_upwards [eventually_ge_atTop T] with t ht
            exact biomass_bound_on_Icc
              (fun u hu ↦ hx u ((hT T le_rfl).2.trans hu)) ht
              (fun u hu ↦ (hnn u ((hT T le_rfl).2.trans hu.1)).2.1)
              (fun u hu ↦ (hT u hu.1).1.le)
        have heq_w : w_lim = 0 := tendsto_nhds_unique he_conv he_decay
        linarith
      rwa [hw_zero] at he_conv
  have hx_lim := tendsto_state_of_tendsto_biomass halpha0.ne' h1a.ne' hgamma.ne' hd hx he_lim
  convert hx_lim using 1
  congr 1
  funext i
  fin_cases i <;> simp [washoutEquilibrium_def]

/-- **Instability of `washoutEquilibrium` when `d / (1 - \alpha) < \mu(s_{\mathrm{in}})`**:
no solution starting in `\Omega` with positive biomass `e(t_0) > 0` can converge to
`washoutEquilibrium sin`. -/
theorem not_tendsto_washout_of_lt {mumax ks alpha sin gamma d t₀ : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha0 : 0 ≤ alpha) (halpha1 : alpha < 1)
    (hsin : 0 < sin) (hd : 0 < d)
    (hlt : d / (1 - alpha) < monodRate mumax ks sin)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution (fun y _ ↦ monodRate mumax ks (y 0)) alpha sin gamma d (Set.Ici t₀) x)
    (hs₀ : 0 ≤ x t₀ 0) (he₀ : 0 < x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) :
    ¬ Tendsto x atTop (𝓝 (washoutEquilibrium sin)) := by
  intro hconv
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  obtain ⟨hnn, hpos_e⟩ := fluoSolution_monod_nonneg hmumax hks halpha0 hsin hd hx hs₀ he₀.le hf₀
  have hs_lim : Tendsto (fun t ↦ x t 0) atTop (𝓝 sin) := by
    simpa [washoutEquilibrium_def] using (tendsto_pi_nhds.mp hconv) 0
  have he_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 0) := by
    simpa [washoutEquilibrium_def] using (tendsto_pi_nhds.mp hconv) 1
  have hmu_sin : d < (1 - alpha) * monodRate mumax ks sin := by
    rwa [div_lt_iff₀ h1a, mul_comm] at hlt
  let δ := ((1 - alpha) * monodRate mumax ks sin - d) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hmu_conv : Tendsto (fun t ↦ (1 - alpha) * monodRate mumax ks (x t 0) - d) atTop
      (𝓝 ((1 - alpha) * monodRate mumax ks sin - d)) := by
    have hcont_mu : ContinuousAt (monodRate mumax ks) sin :=
      (hasDerivAt_monodRate mumax ks (by linarith)).continuousAt
    exact (tendsto_const_nhds.mul (hcont_mu.tendsto.comp hs_lim)).sub tendsto_const_nhds
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hmu_conv.eventually (Ioi_mem_nhds
      (show δ < (1 - alpha) * monodRate mumax ks sin - d by dsimp [δ]; linarith))).and
      (eventually_ge_atTop t₀))
  have hT_ge : t₀ ≤ T := (hT T le_rfl).2
  have he_T_pos : 0 < x T 1 := hpos_e he₀ T hT_ge
  let g : ℝ → ℝ := fun t ↦ x t 1 * Real.exp (-δ * (t - T))
  have hg_deriv : ∀ t ≥ T, HasDerivAt g
      (x t 1 * Real.exp (-δ * (t - T)) *
        ((1 - alpha) * monodRate mumax ks (x t 0) - d - δ)) t := by
    intro t ht
    have ht₀ : t₀ ≤ t := hT_ge.trans ht
    have he_d : HasDerivAt (fun u ↦ x u 1)
        (((1 - alpha) * monodRate mumax ks (x t 0) - d) * x t 1) t := by
      convert (hasDerivAt_pi.mp (hx t ht₀)) 1 using 1
      simp only [fluoRhs_one]; ring
    have hexp_d : HasDerivAt (fun u ↦ Real.exp (-δ * (u - T)))
        (Real.exp (-δ * (t - T)) * (-δ)) t := by
      simpa using ((hasDerivAt_id t).sub_const T |>.const_mul (-δ)).exp
    convert he_d.mul hexp_d using 1
    ring
  have hg_mono : MonotoneOn g (Set.Ici T) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici T) ?_ ?_ ?_
    · exact fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ici T := interior_subset ht
      rw [(hg_deriv t ht').deriv]
      exact mul_nonneg (mul_nonneg (hnn t (hT_ge.trans ht')).2.1 (Real.exp_pos _).le)
        (sub_nonneg.mpr (hT t ht').1.le)
  have he_lb : ∀ t ≥ T, x T 1 * Real.exp (δ * (t - T)) ≤ x t 1 := by
    intro t ht
    have hle : g T ≤ g t := hg_mono le_rfl ht ht
    dsimp [g] at hle
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (δ * (t - T))).le
    calc x T 1 * Real.exp (δ * (t - T))
        = Real.exp (δ * (t - T)) * x T 1 := mul_comm _ _
      _ ≤ Real.exp (δ * (t - T)) * (x t 1 * Real.exp (-δ * (t - T))) := hmul
      _ = x t 1 * Real.exp (δ * (t - T) + -δ * (t - T)) := by
          rw [Real.exp_add]; ring
      _ = x t 1 := by
          rw [show δ * (t - T) + -δ * (t - T) = 0 by ring, Real.exp_zero, mul_one]
  have h_inf : Tendsto (fun t ↦ x T 1 * Real.exp (δ * (t - T))) atTop atTop :=
    Tendsto.const_mul_atTop he_T_pos (Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop hδ (tendsto_atTop_add_const_right atTop (-T) tendsto_id)))
  have he_atTop : Tendsto (fun t ↦ x t 1) atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_ge_atTop T] with t ht; exact he_lb t ht) h_inf
  exact not_tendsto_atTop_of_tendsto_nhds he_lim he_atTop

/-- **Global asymptotic attractivity of `coexistenceEquilibrium` when
`d / (1 - \alpha) < \mu(s_{\mathrm{in}})`**: every solution starting in `\Omega \setminus \{e = 0\}`
converges to `coexistenceEquilibrium mumax ks alpha sin gamma d`. -/
theorem tendsto_coexistence_of_lt {mumax ks alpha sin gamma d t₀ : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (halpha0 : 0 < alpha) (halpha1 : alpha < 1)
    (hsin : 0 < sin) (hgamma : 0 < gamma) (hd : 0 < d)
    (hlt : d / (1 - alpha) < monodRate mumax ks sin)
    {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution (fun y _ ↦ monodRate mumax ks (y 0)) alpha sin gamma d (Set.Ici t₀) x)
    (hs₀ : 0 ≤ x t₀ 0) (he₀ : 0 < x t₀ 1) (hf₀ : 0 ≤ x t₀ 2) :
    Tendsto x atTop (𝓝 (coexistenceEquilibrium mumax ks alpha sin gamma d)) := by
  have h1a : 0 < 1 - alpha := sub_pos.mpr halpha1
  obtain ⟨hnn, hpos_e⟩ := fluoSolution_monod_nonneg hmumax hks halpha0.le hsin hd hx hs₀ he₀.le hf₀
  obtain ⟨hsStar_pos, heStar_pos, _⟩ :=
    (coexistenceEquilibrium_pos_iff hmumax hks halpha0 halpha1 hsin hgamma hd).mpr hlt
  let sStar := coexistenceSubstrate mumax ks alpha d
  let eStar := gamma * (1 - alpha) * (sin - sStar)
  change 0 < sStar at hsStar_pos
  change 0 < eStar at heStar_pos
  have hmu_sStar : (1 - alpha) * monodRate mumax ks sStar = d := by
    have hlt_m : d / (1 - alpha) < mumax :=
      hlt.trans (monodRate_lt_mumax hmumax hks hsin.le)
    have hrate := monodRate_monodInv hks (div_nonneg hd.le h1a.le) hlt_m
    change monodRate mumax ks sStar = d / (1 - alpha) at hrate
    rw [hrate, mul_div_cancel₀ _ h1a.ne']
  have hcons := fun t (ht : t₀ ≤ t) ↦
    fluoSolution_conservation_components halpha0.ne' hgamma.ne' hx ht
  let R₀ := (x t₀ 0 + (1 / (alpha * gamma)) * x t₀ 2 - sin) +
    (x t₀ 1 - ((1 - alpha) / alpha) * x t₀ 2) / (gamma * (1 - alpha))
  have hcomb : ∀ t ≥ t₀,
      x t 0 + x t 1 / (gamma * (1 - alpha)) = sin + Real.exp (-d * (t - t₀)) * R₀ := by
    intro t ht
    obtain ⟨hc1, hc2⟩ := hcons t ht
    dsimp [R₀]
    field_simp [halpha0.ne', hgamma.ne', h1a.ne'] at hc1 hc2 ⊢
    nlinarith
  let C := |R₀|
  have hcomb_diff : ∀ t ≥ t₀,
      |x t 0 - (sStar - (x t 1 - eStar) / (gamma * (1 - alpha)))| ≤
        C * Real.exp (-d * (t - t₀)) := by
    intro t ht
    have hc := hcomb t ht
    have hdiff : x t 0 - (sStar - (x t 1 - eStar) / (gamma * (1 - alpha))) =
        Real.exp (-d * (t - t₀)) * R₀ := by
      dsimp [eStar]
      field_simp [hgamma.ne', h1a.ne'] at hc ⊢
      linarith
    rw [hdiff, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
  let Me := gamma * (1 - alpha) * (sin + C)
  have hMe_nn : 0 ≤ Me := by dsimp [Me, C]; positivity
  have he_ub : ∀ t ≥ t₀, x t 1 ≤ Me := by
    intro t ht
    have hc := hcomb t ht
    have hs0 := (hnn t ht).1
    have hexp_le : Real.exp (-d * (t - t₀)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
        (sub_nonneg.mpr ht))
    have hR0_le : Real.exp (-d * (t - t₀)) * R₀ ≤ C := by
      calc Real.exp (-d * (t - t₀)) * R₀
          ≤ |Real.exp (-d * (t - t₀)) * R₀| := le_abs_self _
        _ = Real.exp (-d * (t - t₀)) * |R₀| := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)
        _ = C := one_mul C
    have hdiv_le : x t 1 / (gamma * (1 - alpha)) ≤ sin + C := by linarith
    rw [div_le_iff₀ (mul_pos hgamma h1a)] at hdiv_le
    dsimp [Me]; linarith
  let phi : ℝ → ℝ := fun u ↦ monodRate mumax ks (max 0 u)
  have hphi_mono : Monotone phi := fun a b hab ↦ by
    rcases eq_or_lt_of_le (max_le_max_left 0 hab) with heq | hlt_m
    · simp [phi, heq]
    · exact (strictMonoOn_monodRate hmumax hks (le_max_left 0 a) (le_max_left 0 b) hlt_m).le
  have hphi_lip : ∀ a b : ℝ, |phi a - phi b| ≤ (mumax / ks) * |a - b| := by
    intro a b
    refine (monodRate_sub_le_lipschitz hmumax.le hks (le_max_left 0 a) (le_max_left 0 b)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]
    constructor <;> cases le_total 0 a <;> cases le_total 0 b <;>
      simp [*] <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hphi_of_nonneg : ∀ {s : ℝ}, 0 ≤ s → phi s = monodRate mumax ks s := fun hs ↦ by
    simp [phi, max_eq_right hs]
  let V : ℝ → ℝ := fun e ↦ e - eStar - eStar * Real.log (e / eStar)
  have hV_nonneg : ∀ {e : ℝ}, 0 < e → 0 ≤ V e := by
    intro e he
    have hlog := Real.log_le_sub_one_of_pos (div_pos he heStar_pos)
    dsimp [V]
    rw [div_sub_one heStar_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog heStar_pos.le
    rw [mul_div_cancel₀ _ heStar_pos.ne'] at hmul
    linarith
  have hV_deriv : ∀ {e : ℝ}, 0 < e → HasDerivAt V (1 - eStar / e) e := by
    intro e he
    have hdiv : HasDerivAt (fun z ↦ z / eStar) (1 / eStar) e := by
      simpa using (hasDerivAt_id e).div_const eStar
    have hlog : HasDerivAt (fun z ↦ Real.log (z / eStar)) ((1 / eStar) / (e / eStar)) e :=
      HasDerivAt.log hdiv (div_pos he heStar_pos).ne'
    have hsub := ((hasDerivAt_id e).sub_const eStar).sub (hlog.const_mul eStar)
    convert hsub using 1
    · funext z
      rfl
    · field_simp [he.ne', heStar_pos.ne']
  let L := (1 - alpha) * (Me + eStar) * (mumax / ks) * C
  let W : ℝ → ℝ := fun t ↦ V (x t 1) + (L / d) * Real.exp (-d * (t - t₀))
  let uOf : ℝ → ℝ := fun e ↦ sStar - (e - eStar) / (gamma * (1 - alpha))
  have hW_deriv : ∀ t ≥ t₀, HasDerivAt W
      ((1 - alpha) * (x t 1 - eStar) * (phi (uOf (x t 1)) - phi sStar) +
        ((1 - alpha) * (x t 1 - eStar) * (phi (x t 0) - phi (uOf (x t 1))) -
          L * Real.exp (-d * (t - t₀)))) t := by
    intro t ht
    have he_pos : 0 < x t 1 := hpos_e he₀ t ht
    have he_d : HasDerivAt (fun z ↦ x z 1)
        (((1 - alpha) * monodRate mumax ks (x t 0) - d) * x t 1) t := by
      convert (hasDerivAt_pi.mp (hx t ht)) 1 using 1
      simp only [fluoRhs_one]; ring
    have hV_t : HasDerivAt (fun z ↦ V (x z 1))
        ((1 - eStar / x t 1) * (((1 - alpha) * monodRate mumax ks (x t 0) - d) * x t 1)) t :=
      HasDerivAt.comp t (hV_deriv he_pos) he_d
    have hexp_t : HasDerivAt (fun z ↦ (L / d) * Real.exp (-d * (z - t₀)))
        ((L / d) * (Real.exp (-d * (t - t₀)) * (-d))) t := by
      simpa using (((hasDerivAt_id t).sub_const t₀ |>.const_mul (-d)).exp).const_mul (L / d)
    convert hV_t.add hexp_t using 1
    rw [hphi_of_nonneg (hnn t ht).1, hphi_of_nonneg hsStar_pos.le]
    have hd_sub : (1 - alpha) * monodRate mumax ks (x t 0) - d =
        (1 - alpha) * (monodRate mumax ks (x t 0) - monodRate mumax ks sStar) := by
      linarith [hmu_sStar]
    rw [hd_sub]
    field_simp [he_pos.ne', hd.ne']
    ring
  have hmain_nonpos : ∀ e : ℝ, (1 - alpha) * (e - eStar) * (phi (uOf e) - phi sStar) ≤ 0 := by
    intro e
    rcases le_total e eStar with hle | hge_e
    · have hu_ge : sStar ≤ uOf e := by
        dsimp [uOf]
        have : (e - eStar) / (gamma * (1 - alpha)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (mul_pos hgamma h1a).le
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos h1a.le (sub_nonpos.mpr hle))
        (sub_nonneg.mpr (hphi_mono hu_ge))
    · have hu_le : uOf e ≤ sStar := by
        dsimp [uOf]
        have : 0 ≤ (e - eStar) / (gamma * (1 - alpha)) :=
          div_nonneg (sub_nonneg.mpr hge_e) (mul_pos hgamma h1a).le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg h1a.le (sub_nonneg.mpr hge_e))
        (sub_nonpos.mpr (hphi_mono hu_le))
  have hpert_nonpos : ∀ t ≥ t₀,
      (1 - alpha) * (x t 1 - eStar) * (phi (x t 0) - phi (uOf (x t 1))) -
        L * Real.exp (-d * (t - t₀)) ≤ 0 := by
    intro t ht
    have he_b : |x t 1 - eStar| ≤ Me + eStar := by
      rw [abs_le]
      exact ⟨by linarith [(hnn t ht).2.1, hMe_nn], by linarith [he_ub t ht, heStar_pos]⟩
    have hphi_b : |phi (x t 0) - phi (uOf (x t 1))| ≤
        (mumax / ks) * (C * Real.exp (-d * (t - t₀))) :=
      (hphi_lip _ _).trans (mul_le_mul_of_nonneg_left (hcomb_diff t ht) (by positivity))
    have hprod_b : |(1 - alpha) * (x t 1 - eStar) * (phi (x t 0) - phi (uOf (x t 1)))| ≤
        L * Real.exp (-d * (t - t₀)) := by
      rw [abs_mul, abs_mul, abs_of_pos h1a]
      calc (1 - alpha) * |x t 1 - eStar| * |phi (x t 0) - phi (uOf (x t 1))|
          ≤ (1 - alpha) * (Me + eStar) * ((mumax / ks) * (C * Real.exp (-d * (t - t₀)))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left he_b h1a.le) hphi_b (abs_nonneg _)
              (mul_nonneg h1a.le (by positivity))
        _ = L * Real.exp (-d * (t - t₀)) := by dsimp [L]; ring
    linarith [le_abs_self ((1 - alpha) * (x t 1 - eStar) * (phi (x t 0) - phi (uOf (x t 1))))]
  have hW_anti : AntitoneOn W (Set.Ici t₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici t₀) ?_ ?_ ?_
    · exact fun t ht ↦ (hW_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hW_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Set.Ici t₀ := interior_subset ht
      rw [(hW_deriv t ht').deriv]
      linarith [hmain_nonpos (x t 1), hpert_nonpos t ht']
  have hW_nonneg : ∀ t ≥ t₀, 0 ≤ W t := fun t ht ↦
    add_nonneg (hV_nonneg (hpos_e he₀ t ht))
      (mul_nonneg (div_nonneg (by dsimp [L]; positivity) hd.le) (Real.exp_pos _).le)
  have hW_bdd : BddBelow (W '' Set.Ici t₀) := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hW_nonneg t ht⟩
  let W_lim := sInf (W '' Set.Ici t₀)
  have hW_lim : Tendsto W atTop (𝓝 W_lim) := tendsto_atTop_of_antitoneOn hW_anti hW_bdd
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-d * (t - t₀))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hd)
      (tendsto_atTop_add_const_right atTop (-t₀) tendsto_id))
  have hV_lim : Tendsto (fun t ↦ V (x t 1)) atTop (𝓝 W_lim) := by
    have hsub := hW_lim.sub ((tendsto_const_nhds (x := L / d)).mul hexp_zero)
    simpa [W] using hsub
  have hW_lim_nn : 0 ≤ W_lim :=
    ge_of_tendsto hW_lim (by
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact hW_nonneg t ht)
  have hW_lim_zero : W_lim = 0 := by
    refine le_antisymm ?_ hW_lim_nn
    by_contra hpos_W
    push Not at hpos_W
    have hV_cont_eStar : ContinuousAt V eStar := (hV_deriv heStar_pos).continuousAt
    have hV_eStar : V eStar = 0 := by simp [V, div_self heStar_pos.ne']
    obtain ⟨η, hη_pos, hη⟩ := Metric.eventually_nhds_iff.mp
      (hV_cont_eStar.eventually (Iio_mem_nhds (show V eStar < W_lim / 2 by linarith)))
    let η' := min η (eStar / 2)
    have hη'_pos : 0 < η' := lt_min hη_pos (half_pos heStar_pos)
    have hstep_pos : 0 < η' / (gamma * (1 - alpha)) := div_pos hη'_pos (mul_pos hgamma h1a)
    let m1 := phi sStar - phi (sStar - η' / (gamma * (1 - alpha)))
    let m2 := phi (sStar + η' / (gamma * (1 - alpha))) - phi sStar
    have hm1_pos : 0 < m1 := by
      have harg_lt : max 0 (sStar - η' / (gamma * (1 - alpha))) < sStar :=
        max_lt hsStar_pos (sub_lt_self _ hstep_pos)
      have := strictMonoOn_monodRate hmumax hks (le_max_left 0 _) hsStar_pos.le harg_lt
      dsimp [m1, phi]; rw [max_eq_right hsStar_pos.le]; linarith
    have hm2_pos : 0 < m2 := by
      have harg_gt : sStar < sStar + η' / (gamma * (1 - alpha)) :=
        lt_add_of_pos_right _ hstep_pos
      have harg_nn : 0 ≤ sStar + η' / (gamma * (1 - alpha)) := by linarith
      have := strictMonoOn_monodRate hmumax hks hsStar_pos.le harg_nn harg_gt
      dsimp [m2, phi]; rw [max_eq_right hsStar_pos.le, max_eq_right harg_nn]; linarith
    let c₀ := (1 - alpha) * η' * min m1 m2
    have hc₀_pos : 0 < c₀ := mul_pos (mul_pos h1a hη'_pos) (lt_min hm1_pos hm2_pos)
    have hpos_half : L * 0 < c₀ / 2 := by simpa using half_pos hc₀_pos
    obtain ⟨T, hT⟩ := eventually_atTop.mp
      ((hV_lim.eventually (Ioi_mem_nhds (half_lt_self hpos_W))).and
        ((hexp_zero.const_mul L).eventually (Iio_mem_nhds hpos_half)) |>.and
        (eventually_ge_atTop t₀))
    have hT_ge : t₀ ≤ T := (hT T le_rfl).2
    have hW_deriv_neg : ∀ t ≥ T, HasDerivAt W (deriv W t) t ∧ deriv W t ≤ -(c₀ / 2) := by
      intro t ht
      have ht₀ : t₀ ≤ t := hT_ge.trans ht
      have hdW := hW_deriv t ht₀
      have hT1 := (hT t ht).1
      have he_far : η' ≤ |x t 1 - eStar| := by
        by_contra hnear
        push Not at hnear
        have hlt_η : dist (x t 1) eStar < η := by
          rw [Real.dist_eq]
          exact hnear.trans_le (min_le_left _ _)
        have hV_small := hη hlt_η
        linarith [hT1.1]
      have hdiss : -(1 - alpha) * (x t 1 - eStar) * (phi (uOf (x t 1)) - phi sStar) ≥ c₀ := by
        rcases le_total (x t 1) eStar with hle | hge_e
        · have he_diff : η' ≤ eStar - x t 1 := by
            rw [abs_of_nonpos (sub_nonpos.mpr hle)] at he_far; linarith
          have he_diff_nn : 0 ≤ eStar - x t 1 := by linarith
          have hu_ge : sStar + η' / (gamma * (1 - alpha)) ≤ uOf (x t 1) := by
            dsimp [uOf]
            have hdiv_le : η' / (gamma * (1 - alpha)) ≤ (eStar - x t 1) / (gamma * (1 - alpha)) :=
              div_le_div_of_nonneg_right he_diff (mul_pos hgamma h1a).le
            have hu_eq : sStar - (x t 1 - eStar) / (gamma * (1 - alpha)) =
                sStar + (eStar - x t 1) / (gamma * (1 - alpha)) := by ring
            linarith
          have hphi_ge : m2 ≤ phi (uOf (x t 1)) - phi sStar := by
            dsimp [m2]; linarith [hphi_mono hu_ge]
          calc -(1 - alpha) * (x t 1 - eStar) * (phi (uOf (x t 1)) - phi sStar)
              = (1 - alpha) * (eStar - x t 1) * (phi (uOf (x t 1)) - phi sStar) := by ring
            _ ≥ (1 - alpha) * η' * m2 :=
                mul_le_mul (mul_le_mul_of_nonneg_left he_diff h1a.le) hphi_ge hm2_pos.le
                  (mul_nonneg h1a.le he_diff_nn)
            _ ≥ c₀ := mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg h1a.le hη'_pos.le)
        · have he_diff : η' ≤ x t 1 - eStar := by
            rw [abs_of_nonneg (sub_nonneg.mpr hge_e)] at he_far; linarith
          have he_diff_nn : 0 ≤ x t 1 - eStar := by linarith
          have hu_le : uOf (x t 1) ≤ sStar - η' / (gamma * (1 - alpha)) := by
            dsimp [uOf]
            have : η' / (gamma * (1 - alpha)) ≤ (x t 1 - eStar) / (gamma * (1 - alpha)) :=
              div_le_div_of_nonneg_right he_diff (mul_pos hgamma h1a).le
            linarith
          have hphi_le : m1 ≤ phi sStar - phi (uOf (x t 1)) := by
            dsimp [m1]; linarith [hphi_mono hu_le]
          calc -(1 - alpha) * (x t 1 - eStar) * (phi (uOf (x t 1)) - phi sStar)
              = (1 - alpha) * (x t 1 - eStar) * (phi sStar - phi (uOf (x t 1))) := by ring
            _ ≥ (1 - alpha) * η' * m1 :=
                mul_le_mul (mul_le_mul_of_nonneg_left he_diff h1a.le) hphi_le hm1_pos.le
                  (mul_nonneg h1a.le he_diff_nn)
            _ ≥ c₀ := mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg h1a.le hη'_pos.le)
      refine ⟨hdW.deriv ▸ hdW, ?_⟩
      rw [hdW.deriv]
      have hL_small := hT1.2
      linarith [hpert_nonpos t ht₀]
    let G : ℝ → ℝ := fun t ↦ W t + (c₀ / 2) * (t - T)
    have hG_anti : AntitoneOn G (Set.Ici T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici T) ?_ ?_ ?_
      · exact fun t ht ↦ ((hW_deriv_neg t ht).1.add
          (((hasDerivAt_id t).sub_const T).const_mul (c₀ / 2))).continuousAt.continuousWithinAt
      · exact fun t ht ↦ ((hW_deriv_neg t (interior_subset ht)).1.add
          (((hasDerivAt_id t).sub_const T).const_mul
            (c₀ / 2))).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht' : t ∈ Set.Ici T := interior_subset ht
        have hdG : HasDerivAt G (deriv W t + (c₀ / 2) * 1) t :=
          (hW_deriv_neg t ht').1.add (((hasDerivAt_id t).sub_const T).const_mul (c₀ / 2))
        rw [hdG.deriv]
        linarith [(hW_deriv_neg t ht').2]
    let t_bad := T + (2 * W T / c₀ + 1)
    have ht_bad_ge : T ≤ t_bad := by
      dsimp [t_bad]
      have hWT : 0 ≤ W T := hW_nonneg T hT_ge
      have hstep : 0 ≤ 2 * W T / c₀ + 1 := by positivity
      linarith
    have hG_le := hG_anti le_rfl ht_bad_ge ht_bad_ge
    dsimp [G] at hG_le
    rw [sub_self, mul_zero, add_zero] at hG_le
    have hW_bad_nn := hW_nonneg t_bad (hT_ge.trans ht_bad_ge)
    have hcancel : (c₀ / 2) * (t_bad - T) = W T + c₀ / 2 := by
      dsimp [t_bad]
      field_simp [hc₀_pos.ne']
      ring
    linarith
  rw [hW_lim_zero] at hV_lim
  have he_lim : Tendsto (fun t ↦ x t 1) atTop (𝓝 eStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let ε' := min ε (eStar / 2)
    have hε'_pos : 0 < ε' := lt_min hε (half_pos heStar_pos)
    have hV_lb : 0 < min (V (eStar - ε')) (V (eStar + ε')) := by
      refine lt_min ?_ ?_
      · have hpos1 : 0 < eStar - ε' := by
          have : ε' ≤ eStar / 2 := min_le_right _ _; linarith
        have hne1 : eStar - ε' ≠ eStar := by linarith
        rcases eq_or_lt_of_le (hV_nonneg hpos1) with heq | hgt
        · exfalso
          have hdiv_ne : (eStar - ε') / eStar ≠ 1 := by
            rw [ne_eq, div_eq_one_iff_eq heStar_pos.ne']; exact hne1
          have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos1 heStar_pos) hdiv_ne
          dsimp [V] at heq
          rw [div_sub_one heStar_pos.ne'] at hlog
          have := mul_lt_mul_of_pos_left hlog heStar_pos
          rw [mul_div_cancel₀ _ heStar_pos.ne'] at this
          linarith
        · exact hgt
      · have hpos2 : 0 < eStar + ε' := by linarith
        have hne2 : eStar + ε' ≠ eStar := by linarith
        rcases eq_or_lt_of_le (hV_nonneg hpos2) with heq | hgt
        · exfalso
          have hdiv_ne : (eStar + ε') / eStar ≠ 1 := by
            rw [ne_eq, div_eq_one_iff_eq heStar_pos.ne']; exact hne2
          have hlog := Real.log_lt_sub_one_of_pos (div_pos hpos2 heStar_pos) hdiv_ne
          dsimp [V] at heq
          rw [div_sub_one heStar_pos.ne'] at hlog
          have := mul_lt_mul_of_pos_left hlog heStar_pos
          rw [mul_div_cancel₀ _ heStar_pos.ne'] at this
          linarith
        · exact hgt
    have hV_anti_left : AntitoneOn V (Set.Ioc 0 eStar) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 eStar) ?_ ?_ ?_
      · exact fun e he ↦ (hV_deriv he.1).continuousAt.continuousWithinAt
      · exact fun e he ↦ (hV_deriv (interior_subset he).1).differentiableAt.differentiableWithinAt
      · intro e he
        have he' := interior_subset he
        rw [(hV_deriv he'.1).deriv]
        have : 1 ≤ eStar / e := (one_le_div he'.1).mpr he'.2
        linarith
    have hV_mono_right : MonotoneOn V (Set.Ici eStar) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici eStar) ?_ ?_ ?_
      · exact fun e he ↦ (hV_deriv (heStar_pos.trans_le he)).continuousAt.continuousWithinAt
      · exact fun e he ↦
          (hV_deriv (heStar_pos.trans_le
            (interior_subset he))).differentiableAt.differentiableWithinAt
      · intro e he
        have he' : eStar ≤ e := interior_subset he
        rw [(hV_deriv (heStar_pos.trans_le he')).deriv]
        have : eStar / e ≤ 1 := (div_le_one (heStar_pos.trans_le he')).mpr he'
        linarith
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((hV_lim.eventually (Iio_mem_nhds hV_lb)).and (eventually_ge_atTop t₀))
    refine ⟨N, fun t ht ↦ ?_⟩
    rw [Real.dist_eq]
    have ht₀ : t₀ ≤ t := (hN t ht).2
    have he_pos := hpos_e he₀ t ht₀
    have hV_lt := (hN t ht).1
    have hε'_le_half : ε' ≤ eStar / 2 := min_le_right _ _
    have hε'_le_ε : ε' ≤ ε := min_le_left _ _
    rw [abs_lt]
    constructor
    · by_contra hle_left
      push Not at hle_left
      have h1 : eStar - ε' ∈ Set.Ioc 0 eStar := ⟨by linarith, by linarith⟩
      have h2 : x t 1 ∈ Set.Ioc 0 eStar := ⟨he_pos, by linarith⟩
      have hV_ge := hV_anti_left h2 h1 (by linarith)
      linarith [min_le_left (V (eStar - ε')) (V (eStar + ε'))]
    · by_contra hge_right
      push Not at hge_right
      have h1 : eStar + ε' ∈ Set.Ici eStar := by simp only [Set.mem_Ici]; linarith
      have h2 : x t 1 ∈ Set.Ici eStar := by simp only [Set.mem_Ici]; linarith
      have hV_ge := hV_mono_right h1 h2 (by linarith)
      linarith [min_le_right (V (eStar - ε')) (V (eStar + ε'))]
  have hx_lim := tendsto_state_of_tendsto_biomass halpha0.ne' h1a.ne' hgamma.ne' hd hx he_lim
  have heq : ![sin - 1 / (gamma * (1 - alpha)) * eStar, eStar, alpha / (1 - alpha) * eStar] =
      coexistenceEquilibrium mumax ks alpha sin gamma d := by
    ext i
    fin_cases i <;> simp [coexistenceEquilibrium_def, sStar, eStar] <;>
      field_simp [halpha0.ne', h1a.ne', hgamma.ne']; ring
  rwa [heq] at hx_lim

end GlobalStability

/-! ### 2. Continuous Observers and Observability -/

section Observability

/-- A **continuous-time state observer** on an invariant set `\Omega` for
an autonomous vector field `f : (Fin n → ℝ) → Fin n → ℝ` with output `h : (Fin n → ℝ) → Fin p → ℝ`
is an auxiliary system `\dot{\hat{x}} = \hat{f}(\hat{x}, y)` whose copy-dynamics
`\hat{f}(x, h(x)) = f(x)` preserve trajectories and achieve asymptotic convergence
`\hat{x}(t) - x(t) \to 0` as `t \to \infty` on `\Omega`. -/
def IsContinuousObserver {n p : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (h : (Fin n → ℝ) → Fin p → ℝ) (fhat : (Fin n → ℝ) → (Fin p → ℝ) → Fin n → ℝ)
    (Omega : Set (Fin n → ℝ)) : Prop :=
  (∀ x ∈ Omega, fhat x (h x) = f x) ∧
  (∀ (x xhat : ℝ → Fin n → ℝ) (t₀ : ℝ),
    (∀ t ≥ t₀, x t ∈ Omega ∧ HasDerivAt x (f (x t)) t) →
    (∀ t ≥ t₀, xhat t ∈ Omega ∧ HasDerivAt xhat (fhat (xhat t) (h (x t))) t) →
    Tendsto (fun t ↦ xhat t - x t) atTop (𝓝 0))

/-- A continuous-time observer is **global** when it converges on all of `Set.univ`. -/
def IsGlobalContinuousObserver {n p : ℕ} (f : (Fin n → ℝ) → Fin n → ℝ)
    (h : (Fin n → ℝ) → Fin p → ℝ) (fhat : (Fin n → ℝ) → (Fin p → ℝ) → Fin n → ℝ) : Prop :=
  IsContinuousObserver f h fhat Set.univ

/-- Output matrix `C = (0, 0, 1)` measuring fluorescent reporter concentration `y = C x = f`. -/
def fluoOutputMat : Matrix (Fin 1) (Fin 3) ℝ :=
  !![0, 0, 1]

/-- Definitional formula for `fluoOutputMat`. -/
theorem fluoOutputMat_def : fluoOutputMat = !![0, 0, 1] := rfl

/-- Evaluation of `fluoOutputMat *ᵥ x` yields `![x 2]`. -/
@[simp, grind =]
lemma fluoOutputMat_mulVec (x : Fin 3 → ℝ) :
    fluoOutputMat *ᵥ x = ![x 2] := by
  ext i
  fin_cases i
  simp [fluoOutputMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- **Observability output reduction**: along any solution `x` of
(`\eqref{eq:fluo}`), the fluorescence measurement `y(t) = (C x(t))_0 = x_2(t)` satisfies
`\dot{y}(t) = \alpha \mu(x(t), t) e(t) - d y(t)`, so for `\alpha \neq 0` the differential
combination `z(t) = (d y(t) + \dot{y}(t)) / \alpha` recovers the reduced `(s, e)` output
`z(t) = \mu(x(t), t) e(t)`. -/
theorem reducedOutput_eq_of_isFluoSolution {mu : (Fin 3 → ℝ) → ℝ → ℝ}
    {alpha sin gamma d : ℝ} (halpha : alpha ≠ 0) {S : Set ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : IsFluoSolution mu alpha sin gamma d S x) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun u ↦ (fluoOutputMat *ᵥ x u) 0)
      (alpha * mu (x t) t * x t 1 - d * (fluoOutputMat *ᵥ x t) 0) t ∧
    (d * (fluoOutputMat *ᵥ x t) 0 +
      deriv (fun u ↦ (fluoOutputMat *ᵥ x u) 0) t) / alpha = mu (x t) t * x t 1 := by
  have hy : (fun u ↦ (fluoOutputMat *ᵥ x u) 0) = fun u ↦ x u 2 := by
    ext u; simp
  have hyt : (fluoOutputMat *ᵥ x t) 0 = x t 2 := by simp
  have hd : HasDerivAt (fun u ↦ x u 2) (alpha * mu (x t) t * x t 1 - d * x t 2) t := by
    simpa using (hasDerivAt_pi.mp (hx t ht)) 2
  simp only [hy, hyt]
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  field_simp [halpha]
  ring

/-- Second derivative `\mu''(s) = -\frac{2 \mu_{\max} k_s}{(k_s + s)^3}` of the Monod
growth rate. -/
def monodSecondDeriv (mumax ks s : ℝ) : ℝ :=
  -(2 * mumax * ks / (ks + s) ^ 3)

/-- Reduced `(s, e)` observability Jacobian `J_{\Phi_{\mathrm{red}}}(s, e)` of
`(s, e) \mapsto (z, \dot{z}) = (\mu(s) e, L_f(\mu(s) e))` for Monod kinetics
(`\eqref{eq:monod}`). -/
def lieObservabilityJac (mumax ks alpha sin gamma d s e : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let sdot := -(1 / gamma) * monodRate mumax ks s * e + d * (sin - s)
  let edot := ((1 - alpha) * monodRate mumax ks s - d) * e
  !![monodDeriv mumax ks s * e, monodRate mumax ks s;
     monodSecondDeriv mumax ks s * sdot * e +
       monodDeriv mumax ks s * (-(1 / gamma) * monodDeriv mumax ks s * e - d) * e +
       monodDeriv mumax ks s * edot +
       monodRate mumax ks s * (1 - alpha) * monodDeriv mumax ks s * e,
     -(2 / gamma) * monodDeriv mumax ks s * monodRate mumax ks s * e +
       d * (sin - s) * monodDeriv mumax ks s +
       monodRate mumax ks s * ((1 - alpha) * monodRate mumax ks s - d)]

/-- Determinant of `lieObservabilityJac`, measuring local observability of the reduced `(s, e)`
subsystem from `z = \mu(s) e` and `\dot{z}`. -/
def lieObservabilityDet (mumax ks alpha sin gamma d s e : ℝ) : ℝ :=
  (lieObservabilityJac mumax ks alpha sin gamma d s e).det

/-- **Closed-form Lie-derivative observability determinant**:
`\det J_{\Phi_{\mathrm{red}}}(s, e)` equals
`e \big[((\mu'(s))^2 - \mu(s)\mu''(s))\dot{s} + \mu(s)\mu'(s)(d - (1-\alpha)\mu(s))\big]`. -/
theorem lieObservabilityDet_eq (mumax ks alpha sin gamma d s e : ℝ) :
    lieObservabilityDet mumax ks alpha sin gamma d s e =
      e * (((monodDeriv mumax ks s) ^ 2 -
          monodRate mumax ks s * monodSecondDeriv mumax ks s) *
        (-(1 / gamma) * monodRate mumax ks s * e + d * (sin - s)) +
        monodRate mumax ks s * monodDeriv mumax ks s *
          (d - (1 - alpha) * monodRate mumax ks s)) := by
  simp only [lieObservabilityDet, lieObservabilityJac, Matrix.det_fin_two_of]
  ring

/-- **Local observability away from the singular manifold**: whenever `s > 0`, `e > 0`,
`\dot{s} \ge 0`, and `(1 - \alpha)\mu(s) < d`, the reduced Lie-derivative observability
determinant is strictly non-zero. -/
theorem lieObservabilityDet_ne_zero {mumax ks alpha sin gamma d s e : ℝ}
    (hmumax : 0 < mumax) (hks : 0 < ks) (hs : 0 < s) (he : 0 < e)
    (hsdot : 0 ≤ -(1 / gamma) * monodRate mumax ks s * e + d * (sin - s))
    (hsub : (1 - alpha) * monodRate mumax ks s < d) :
    lieObservabilityDet mumax ks alpha sin gamma d s e ≠ 0 := by
  rw [lieObservabilityDet_eq]
  have hden : 0 < ks + s := by linarith
  have hmu_pos : 0 < monodRate mumax ks s := monodRate_pos hmumax hks hs
  have hmup_pos : 0 < monodDeriv mumax ks s := by
    rw [monodDeriv_def]; positivity
  have hcomb_pos : 0 < (monodDeriv mumax ks s) ^ 2 -
      monodRate mumax ks s * monodSecondDeriv mumax ks s := by
    rw [monodRate_def, monodDeriv_def, monodSecondDeriv]
    have hdiff : (mumax * ks / (ks + s) ^ 2) ^ 2 -
        mumax * (s / (ks + s)) * (-(2 * mumax * ks / (ks + s) ^ 3)) =
        mumax ^ 2 * ks * (ks + 2 * s) / (ks + s) ^ 4 := by
      field_simp [hden.ne']
      ring
    rw [hdiff]
    positivity
  have hterm1 : 0 ≤ ((monodDeriv mumax ks s) ^ 2 -
      monodRate mumax ks s * monodSecondDeriv mumax ks s) *
      (-(1 / gamma) * monodRate mumax ks s * e + d * (sin - s)) :=
    mul_nonneg hcomb_pos.le hsdot
  have hterm2 : 0 < monodRate mumax ks s * monodDeriv mumax ks s *
      (d - (1 - alpha) * monodRate mumax ks s) :=
    mul_pos (mul_pos hmu_pos hmup_pos) (sub_pos.mpr hsub)
  exact (mul_pos he (by linarith)).ne'

end Observability

end

end Papers.arxiv_2404_16649
