module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ancona, Mohamed Bentaibi, Francesco
   Rossi, "On the continuum limit of the Follow-the-Leader model and its stability",
   arXiv:2403.11526, https://arxiv.org/abs/2403.11526, DOI:
   https://doi.org/10.3934/dcds.2024132. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_11526.DiscreteEntropyResidual

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Basic.Real.Sign
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kružkov Entropy Limit Passage under `(H1)` and `(H2)`

This module completes the Kružkov entropy limit passage for Follow-the-Leader Eulerian densities in
Ancona, Bentaibi, and Rossi (`arXiv:2403.11526v1`), upgrading any subsequence limit
$\rho_{\mathrm{lim}}$ of $\rho^{E,N}$ from distributional weak consistency (`IsLWRWeakSolution`) to
the unique global Kružkov boundary entropy solution (`IsLWREntropySolution`):

## Main declarations

* `isLWRWeakSolution_of_subseq_l1_limit`: distributional weak consistency (`IsLWRWeakSolution`)
  along any $L^1_{\mathrm{loc}}$-convergent subsequence of $\rho^{E,N}$ when
  $\rho^{E,N}(0) \rightharpoonup^* \bar{\rho}$ in $L^\infty(\mathbb{R})$.
* `isLWREntropySolution_of_init_tv_bdd_limit`: under uniform initial total-variation boundedness
  $\mathrm{TV}(\rho^{E,N}(0); \mathbb{R}) < C$ (Case `(H1)`), Helly selection upgrades initial
  weak-$\star$ convergence to $L^1(\mathbb{R})$ along a further subsequence, and discrete BV
  contraction yields all global boundary Kružkov entropy inequalities at $t_1 = 0$ under standard
  Lean axioms with **zero** megatheorems.
* `isLWREntropySolution_of_isVelocityV2_limit`: under strictly concave flux regularity
  `IsVelocityV2 v` (Case `(H2)`), the positive-time Oleinik velocity-TV estimate yields all interior
  Kružkov entropy inequalities on $(0, +\infty) \times \mathbb{R}$, and the localized
  Chen--Rascle--Panov strong-trace theorem upgrades $\rho_{\mathrm{lim}}$ to
  `IsLWREntropySolution v barRho ρ_lim`.

## Source correspondence (`arXiv:2403.11526v1`)

* Step 2 of `\label{thm:micromacrointro}` (`main.tex` lines 2124--2143) and
  `\label{thm:enttrace}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_11526

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ContDiff NNReal ENNReal Topology

private lemma deriv_fst_eq_fderiv_ep {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun s ↦ φ (s, p.2)) p.1 = fderiv ℝ φ p (1, 0) := by
  have harg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 := by
    simpa using ((hasFDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1 harg).deriv

private lemma deriv_snd_eq_fderiv_ep {φ : ℝ × ℝ → ℝ} (h1 : ContDiff ℝ 1 φ) (p : ℝ × ℝ) :
    deriv (fun y ↦ φ (p.1, y)) p.2 = fderiv ℝ φ p (0, 1) := by
  have harg : HasDerivAt (fun y : ℝ ↦ (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 := by
    simpa using ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk (hasFDerivAt_id p.2)).hasDerivAt
  exact ((h1.differentiable one_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2 harg).deriv

private lemma toReal_eLpNorm_one_eq_integral_abs_ep {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf_m : AEStronglyMeasurable f μ)
    (hf : Integrable (fun x ↦ |f x|) μ) :
    (eLpNorm f 1 μ).toReal = ∫ x, |f x| ∂μ := by
  have heq : eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_m,
      ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact lintegral_congr fun x ↦ Real.eNorm_eq_ofReal_abs (f x)
  rw [heq, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]

private lemma setIntegral_Icc_prod_univ_eq_box {t₁ T : ℝ} {F : ℝ × ℝ → ℝ}
    (hF0 : ∀ p : ℝ × ℝ, T ≤ |p.2| → F p = 0) :
    (∫ p in Icc t₁ T ×ˢ (univ : Set ℝ), F p) = ∫ p in Icc t₁ T ×ˢ Icc (-T) T, F p := by
  have hind : indicator (Icc t₁ T ×ˢ (univ : Set ℝ)) F =
      indicator (Icc t₁ T ×ˢ Icc (-T) T) F := funext fun p ↦ by
    by_cases hp : p ∈ Icc t₁ T ×ˢ Icc (-T) T
    · have hp_u : p ∈ Icc t₁ T ×ˢ (univ : Set ℝ) := ⟨hp.1, trivial⟩
      rw [indicator_of_mem hp_u, indicator_of_mem hp]
    · by_cases hp1 : p.1 ∈ Icc t₁ T
      · have hp2 : T ≤ |p.2| := by
          by_contra hno; exact hp ⟨hp1, abs_le.mp (not_le.mp hno).le⟩
        have hp_u : p ∈ Icc t₁ T ×ˢ (univ : Set ℝ) := ⟨hp1, trivial⟩
        rw [indicator_of_mem hp_u, indicator_of_notMem hp, hF0 p hp2]
      · have hp_u : p ∉ Icc t₁ T ×ˢ (univ : Set ℝ) := fun h ↦ hp1 h.1
        rw [indicator_of_notMem hp_u, indicator_of_notMem hp]
  rw [← integral_indicator (measurableSet_Icc.prod MeasurableSet.univ), hind,
    integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]

/-- If a subsequence $\rho^{E,\varphi(k)}$ of Follow-the-Leader Eulerian densities with uniformly
bounded initial support converges in $L^1_{\mathrm{loc}}([0, +\infty) \times \mathbb{R})$ to
$\rho_{\mathrm{lim}}$ and $\rho^{E,N}(0) \rightharpoonup^* \bar{\rho}$ in $L^\infty(\mathbb{R})$,
then $\rho_{\mathrm{lim}}$ satisfies `IsLWRWeakSolution v barRho ρ_lim`. -/
theorem isLWRWeakSolution_of_subseq_l1_limit {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    {φ_seq : ℕ → ℕ} (hφ_mono : StrictMono φ_seq) (hφ_pos : ∀ k, 0 < φ_seq k)
    {ρ_lim : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ_lim))
    (hρ_bds : ∀ t ξ, ρ_lim t ξ ∈ Icc (0 : ℝ) 1)
    (hρ_l1loc : TendstoL1LocSpaceTime
      (fun k ↦ eulerianDensity (φ_seq k) (x (φ_seq k))) ρ_lim) :
    IsLWRWeakSolution v barRho ρ_lim := by
  rw [isLWRWeakSolution_iff, ScalarConservation.isWeakCauchySolution_iff]
  have hρ_top : MemLp (Function.uncurry ρ_lim) ∞ (volume.restrict (Ioi (0 : ℝ) ×ˢ univ)) :=
    memLp_top_of_bound hρ_meas.aestronglyMeasurable.restrict 1
      (Eventually.of_forall fun p ↦ by
        dsimp only [Function.uncurry]
        rw [Real.norm_eq_abs, abs_of_nonneg (hρ_bds p.1 p.2).1]; exact (hρ_bds p.1 p.2).2)
  let fExt := ScalarConservation.quadConcaveExt (lwrFlux v) 0 1
  have hfl_lip := lipschitzOnWith_lwrFlux hv1
  have hfExt_lip : LocallyLipschitz fExt :=
    ScalarConservation.quadConcaveExt_locallyLipschitz zero_le_one hfl_lip
  have hf_eq : lwrFlux v ∘ Function.uncurry ρ_lim = fExt ∘ Function.uncurry ρ_lim := funext
    fun p ↦ (ScalarConservation.quadConcaveExt_eqOn (lwrFlux v) 0 1 (hρ_bds p.1 p.2)).symm
  have hflux_loc : LocallyIntegrableOn (lwrFlux v ∘ Function.uncurry ρ_lim)
      (Ioi (0 : ℝ) ×ˢ univ) volume := by
    rw [hf_eq]
    exact ScalarConservation.locallyIntegrableOn_flux_of_locallyLipschitz hfExt_lip hρ_top
  refine ⟨hρ_top, hbar_lp.locallyIntegrable le_top, hflux_loc, fun ψ hψ ↦ ?_⟩
  obtain ⟨T, M, hT, hlip_ψ, hlip_dt, hlip_dx, hb_ψ, hvan⟩ := spacetimeTest_c2_bounds hψ
  have h0T : 0 ≤ T := by linarith
  let dtψ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ ψ (s, p.2)) p.1
  let dxψ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ ψ (p.1, y)) p.2
  let I_k : ℕ → ℝ := fun k ↦
    (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 * dtψ p +
        lwrFlux v (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2) * dxψ p)) +
    ∫ ξ : ℝ, eulerianDensity (φ_seq k) (x (φ_seq k)) 0 ξ * ψ (0, ξ)
  obtain ⟨hK_bdd, hK_mem⟩ := (hasUniformBoundedInitialSupport_iff x K).mp hK
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℝ)
  let D₀ : ℝ := 2 * max R 0
  have hspan_le : ∀ k : ℕ, x (φ_seq k) 0 (Fin.last (φ_seq k)) - x (φ_seq k) 0 0 ≤ D₀ := fun k ↦ by
    have hlast := hR (hK_mem (φ_seq k) (hφ_pos k) (Fin.last (φ_seq k)))
    have hzero := hR (hK_mem (φ_seq k) (hφ_pos k) 0)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hlast hzero
    dsimp only [D₀]; linarith [le_max_left R 0]
  have hIk_zero : Tendsto I_k atTop (𝓝 0) := by
    let C_res : ℝ := (M : ℝ) * (D₀ + T * (1 + vmax v) * (D₀ + T * vmax v))
    have hres_lim : Tendsto (fun k : ℕ ↦ C_res / (φ_seq k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hres_lim
    rw [Real.norm_eq_abs]
    refine (discrete_weak_lwr_residual_le hv1 (hx (φ_seq k) (hφ_pos k)) hψ hT hlip_ψ hlip_dt
      hlip_dx hb_ψ hvan).trans ?_
    dsimp only [C_res]; rw [mul_div_right_comm]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg M.coe_nonneg (Nat.cast_nonneg _))
    have hs := hspan_le k
    have hcoef : 0 ≤ T * (1 + vmax v) := mul_nonneg h0T (by linarith [hv1.vmax_pos])
    exact add_le_add hs (mul_le_mul_of_nonneg_left (add_le_add_left hs _) hcoef)
  have hφ0_int : Integrable (fun ξ : ℝ ↦ ψ (0, ξ)) volume :=
    integrable_slice_of_vanish (hlip_ψ.continuous.comp (continuous_const.prodMk continuous_id))
      fun ξ hξ ↦ (hvan (0, ξ) (Or.inr hξ)).1
  have hbdry_conv : Tendsto
      (fun k ↦ ∫ ξ : ℝ, eulerianDensity (φ_seq k) (x (φ_seq k)) 0 ξ * ψ (0, ξ))
      atTop (𝓝 (∫ ξ : ℝ, barRho ξ * ψ (0, ξ))) := by
    have hws := ((tendstoWeakStarLInf_iff _ _).mp hws0).2.2 (fun ξ ↦ ψ (0, ξ)) hφ0_int
    have hcomp := hws.comp hφ_mono.tendsto_atTop
    have hrhs : (∫ ξ : ℝ, ψ (0, ξ) * barRho ξ) = ∫ ξ : ℝ, barRho ξ * ψ (0, ξ) :=
      integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)
    rw [hrhs] at hcomp
    exact hcomp.congr fun k ↦ integral_congr_ae (Eventually.of_forall fun ξ ↦ mul_comm _ _)
  let box : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-T) T
  have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
  have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hbox_eq : ∀ {F : ℝ × ℝ → ℝ}, (∀ p : ℝ × ℝ, T ≤ |p.2| → F p = 0) →
      (∫ p in Icc 0 T ×ˢ (univ : Set ℝ), F p) = ∫ p in box, F p :=
    fun {F} hF0 ↦ setIntegral_Icc_prod_univ_eq_box hF0
  have hlim_int : Integrable (fun p : ℝ × ℝ ↦ ρ_lim p.1 p.2 * dtψ p +
      lwrFlux v (ρ_lim p.1 p.2) * dxψ p) volume := by
    let rect : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
    have hdom : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ (1 + vmax v) * (M : ℝ)) volume :=
      (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
        (measurableSet_Icc.prod measurableSet_Icc)
    have hfl_m : Measurable (fun p : ℝ × ℝ ↦ lwrFlux v (ρ_lim p.1 p.2)) := by
      change Measurable (lwrFlux v ∘ Function.uncurry ρ_lim)
      rw [hf_eq]; exact hfExt_lip.continuous.measurable.comp hρ_meas
    refine hdom.mono' ((hρ_meas.mul hlip_dt.continuous.measurable).add
      (hfl_m.mul hlip_dx.continuous.measurable)).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ rect
    · rw [indicator_of_mem hp, Real.norm_eq_abs]
      have hb := hρ_bds p.1 p.2; have hvb := hv1.bounds hb
      have h1 : |ρ_lim p.1 p.2 * dtψ p| ≤ 1 * (M : ℝ) := by
        rw [abs_mul, abs_of_nonneg hb.1]
        exact mul_le_mul hb.2 (hb_ψ p).2.1 (abs_nonneg _) zero_le_one
      have h2 : |lwrFlux v (ρ_lim p.1 p.2) * dxψ p| ≤ vmax v * (M : ℝ) := by
        rw [abs_mul, lwrFlux_apply, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hvb.1]
        exact mul_le_mul ((mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2)
          (hb_ψ p).2.2 (abs_nonneg _) hv1.vmax_pos.le
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
    · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
        by_contra hno; push Not at hno
        exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
      have hv := hvan p hout
      dsimp only [dtψ, dxψ]; rw [indicator_of_notMem hp, hv.2.1, hv.2.2]; simp
  have hst_conv : Tendsto
      (fun k ↦ ∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 * dtψ p +
          lwrFlux v (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2) * dxψ p))
      atTop (𝓝 (∫ p in Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
        (ρ_lim p.1 p.2 * dtψ p + lwrFlux v (ρ_lim p.1 p.2) * dxψ p))) := by
    let C_lip : ℝ := (M : ℝ) * (1 + ((L : ℝ) + vmax v))
    have hbox_l1 : Tendsto
        (fun k ↦ C_lip * (eLpNorm (fun p : ℝ × ℝ ↦
          eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2) 1
          (volume.restrict box)).toReal) atTop (𝓝 0) := by
      have he := (tendstoL1LocSpaceTime_iff _ _).mp hρ_l1loc T h0T (Icc (-T) T) isCompact_Icc
      have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
      simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_def] using hr.const_mul C_lip
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hbox_l1
    obtain ⟨_, hi_ρ_icc⟩ := integrableOn_eulerianDensity_comp_mul
      (hx (φ_seq k) (hφ_pos k)) continuousOn_id hlip_dt.continuous (t₁ := 0) le_rfl
      (fun p ↦ (hb_ψ p).2.1) (fun p hp ↦ (hvan p hp).2.1)
    obtain ⟨_, hi_f_icc⟩ := integrableOn_eulerianDensity_comp_mul
      (hx (φ_seq k) (hφ_pos k)) hfl_lip.continuousOn hlip_dx.continuous (t₁ := 0) le_rfl
      (fun p ↦ (hb_ψ p).2.2) (fun p hp ↦ (hvan p hp).2.2)
    have hi_k_box : IntegrableOn
        (fun p : ℝ × ℝ ↦ eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 * dtψ p +
          lwrFlux v (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2) * dxψ p)
        box volume :=
      (hi_ρ_icc.add hi_f_icc).mono_set (prod_mono le_rfl (subset_univ _))
    rw [setIntegral_Ioi_prod_eq_Icc_prod_of_vanish le_rfl
          (fun _ hp1 hp0 ↦ absurd (hp1.trans_le hp0) (lt_irrefl 0))
          (fun p hp ↦ by
            have hv := hvan p (Or.inl (hp.le.trans (le_abs_self p.1)))
            dsimp only [dtψ, dxψ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero]),
        setIntegral_Ioi_prod_eq_Icc_prod_of_vanish le_rfl
          (fun _ hp1 hp0 ↦ absurd (hp1.trans_le hp0) (lt_irrefl 0))
          (fun p hp ↦ by
            have hv := hvan p (Or.inl (hp.le.trans (le_abs_self p.1)))
            dsimp only [dtψ, dxψ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero]),
        hbox_eq (fun p hp ↦ by
          have hv := hvan p (Or.inr hp)
          dsimp only [dtψ, dxψ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero]),
        hbox_eq (fun p hp ↦ by
          have hv := hvan p (Or.inr hp)
          dsimp only [dtψ, dxψ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero]),
        ← integral_sub hi_k_box hlim_int.integrableOn, Real.norm_eq_abs]
    have hm_box : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2)
        (volume.restrict box) :=
      ((measurable_if_eulerianDensity hx (hφ_pos k)).sub hρ_meas).aestronglyMeasurable.restrict
        |>.congr ((ae_restrict_mem hbox_meas).mono fun p hp ↦ by
          dsimp only [Pi.sub_apply, Function.uncurry]; rw [ite_eq_left hp.1.1])
    have hint_box : IntegrableOn
        (fun p : ℝ × ℝ ↦ |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2|)
        box volume := by
      refine Integrable.mono' (integrableOn_const (C := 1) hbox_comp.measure_lt_top.ne)
        hm_box.norm ?_
      filter_upwards [ae_restrict_mem hbox_meas] with p hp
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hb1 := eulerianDensity_mem_Icc (hφ_pos k)
        ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ_seq k) (hφ_pos k)).gap_ge hp.1.1)) p.2
      have hb2 := hρ_bds p.1 p.2
      exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
    rw [toReal_eLpNorm_one_eq_integral_abs_ep hm_box hint_box, ← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
      (((hi_ρ_icc.add hi_f_icc).mono_set (prod_mono le_rfl (subset_univ _))).sub
        hlim_int.integrableOn).abs
      (hint_box.const_mul C_lip) hbox_meas fun p hp ↦ ?_)
    have hb1 := eulerianDensity_mem_Icc (hφ_pos k)
      ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ_seq k) (hφ_pos k)).gap_ge hp.1.1)) p.2
    have hb2 := hρ_bds p.1 p.2
    have hfl_d := hfl_lip.dist_le_mul _ hb1 _ hb2
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add,
      Real.coe_toNNReal (vmax v) hv1.vmax_pos.le] at hfl_d
    have heq_p :
        (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 * dtψ p +
          lwrFlux v (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2) * dxψ p) -
        (ρ_lim p.1 p.2 * dtψ p + lwrFlux v (ρ_lim p.1 p.2) * dxψ p) =
        (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2) * dtψ p +
          (lwrFlux v (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2) -
            lwrFlux v (ρ_lim p.1 p.2)) * dxψ p := by ring
    rw [heq_p]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hA : |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2| * |dtψ p| ≤
        |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2| * (M : ℝ) :=
      mul_le_mul_of_nonneg_left (hb_ψ p).2.1 (abs_nonneg _)
    have hB : |lwrFlux v (eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2) -
          lwrFlux v (ρ_lim p.1 p.2)| * |dxψ p| ≤
        (((L : ℝ) + vmax v) *
          |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2|) * (M : ℝ) :=
      mul_le_mul hfl_d (hb_ψ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
    dsimp only [C_lip]
    linarith [show |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2| * (M : ℝ) +
        (((L : ℝ) + vmax v) *
          |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2|) * (M : ℝ) =
        (M : ℝ) * (1 + ((L : ℝ) + vmax v)) *
          |eulerianDensity (φ_seq k) (x (φ_seq k)) p.1 p.2 - ρ_lim p.1 p.2| by ring]
  exact tendsto_nhds_unique (hst_conv.add hbdry_conv) hIk_zero

private lemma kruzkov_boundary_eq_zero_of_notMem_Icc {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    {ρ : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ))
    (hρ_bds : ∀ t ξ, ρ t ξ ∈ Icc (0 : ℝ) 1)
    (hweak : IsLWRWeakSolution v barRho ρ)
    {k : ℝ} (hk : k ∉ Icc (0 : ℝ) 1)
    {φ : ℝ × ℝ → ℝ} (hφ : ScalarConservation.IsSpacetimeTest φ) :
    (∫ p in Ioi (0 : ℝ) ×ˢ univ,
      (|ρ p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
        Real.sign (ρ p.1 p.2 - k) * (lwrFlux v (ρ p.1 p.2) - lwrFlux v k) *
          deriv (fun y ↦ φ (p.1, y)) p.2)) +
      (∫ x : ℝ, |barRho x - k| * φ (0, x)) = 0 := by
  let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
  let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
  obtain ⟨T, M, _, hlip_φ, hlip_dt, hlip_dx, hb_φ, hvan⟩ := spacetimeTest_c2_bounds hφ
  let rect : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
  have hdom_rect : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ (M : ℝ)) volume :=
    (integrableOn_const (C := (M : ℝ))
      (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc.prod measurableSet_Icc)
  have hdt_int : IntegrableOn dtφ (Ioi (0 : ℝ) ×ˢ univ) volume :=
    (hdom_rect.mono' hlip_dt.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ rect
        · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hb_φ p).2.1
        · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
            by_contra hno; push Not at hno
            exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
          rw [indicator_of_notMem hp, (hvan p hout).2.1, norm_zero]))
      |>.integrableOn
  have hdx_int : IntegrableOn dxφ (Ioi (0 : ℝ) ×ˢ univ) volume :=
    (hdom_rect.mono' hlip_dx.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        by_cases hp : p ∈ rect
        · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hb_φ p).2.2
        · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
            by_contra hno; push Not at hno
            exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
          rw [indicator_of_notMem hp, (hvan p hout).2.2, norm_zero]))
      |>.integrableOn
  have hwk_int : IntegrableOn
      (fun p : ℝ × ℝ ↦ ρ p.1 p.2 * dtφ p + lwrFlux v (ρ p.1 p.2) * dxφ p)
      (Ioi (0 : ℝ) ×ˢ univ) volume := by
    let fExt := ScalarConservation.quadConcaveExt (lwrFlux v) 0 1
    have hfExt_lip : LocallyLipschitz fExt :=
      ScalarConservation.quadConcaveExt_locallyLipschitz zero_le_one (lipschitzOnWith_lwrFlux hv1)
    have hf_eq : lwrFlux v ∘ Function.uncurry ρ = fExt ∘ Function.uncurry ρ := funext fun p ↦
      (ScalarConservation.quadConcaveExt_eqOn (lwrFlux v) 0 1 (hρ_bds p.1 p.2)).symm
    have hfl_m : Measurable (fun p : ℝ × ℝ ↦ lwrFlux v (ρ p.1 p.2)) := by
      change Measurable (lwrFlux v ∘ Function.uncurry ρ)
      rw [hf_eq]; exact hfExt_lip.continuous.measurable.comp hρ_meas
    refine ((hdt_int.const_mul 1).mono
      (hρ_meas.mul hlip_dt.continuous.measurable).aestronglyMeasurable.restrict
      (Eventually.of_forall fun p ↦ by
        have hb := hρ_bds p.1 p.2
        dsimp only [Pi.mul_apply, Function.uncurry]
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_nonneg hb.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hb.2)).add
      ((hdx_int.const_mul (vmax v)).mono
        (hfl_m.mul hlip_dx.continuous.measurable).aestronglyMeasurable.restrict
        (Eventually.of_forall fun p ↦ by
          have hb := hρ_bds p.1 p.2; have hvb := hv1.bounds hb
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, lwrFlux_apply, abs_mul,
            abs_of_nonneg hb.1, abs_of_nonneg hvb.1, abs_of_nonneg hv1.vmax_pos.le]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2) (abs_nonneg _)))
  have hφ0_int : Integrable (fun x : ℝ ↦ φ (0, x)) volume :=
    integrable_slice_of_vanish (hlip_φ.continuous.comp (continuous_const.prodMk continuous_id))
      fun x hx ↦ (hvan (0, x) (Or.inr hx)).1
  have hbar_φ0_int : Integrable (fun x : ℝ ↦ barRho x * φ (0, x)) volume := by
    refine (hφ0_int.const_mul 1).mono
      (hbar_lp.aestronglyMeasurable.mul hφ0_int.aestronglyMeasurable) (hbar_mem.mono fun x hx ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_of_nonneg hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  have hwk_eq := (isLWRWeakSolution_iff.mp hweak).weak_eq hφ
  have hdt_zero := hφ.setIntegral_deriv_t
  have hdx_zero := hφ.setIntegral_deriv_x
  rw [mem_Icc, not_and_or, not_le, not_le] at hk
  rcases hk with hk_neg | hk_gt1
  · have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|ρ p.1 p.2 - k| * dtφ p +
            Real.sign (ρ p.1 p.2 - k) * (lwrFlux v (ρ p.1 p.2) - lwrFlux v k) * dxφ p) =
        (∫ p in Ioi (0 : ℝ) ×ˢ univ, (ρ p.1 p.2 * dtφ p + lwrFlux v (ρ p.1 p.2) * dxφ p)) -
          k * (∫ p in Ioi (0 : ℝ) ×ˢ univ, dtφ p) -
          lwrFlux v k * (∫ p in Ioi (0 : ℝ) ×ˢ univ, dxφ p) := by
      have hc : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * dtφ p +
            Real.sign (ρ p.1 p.2 - k) * (lwrFlux v (ρ p.1 p.2) - lwrFlux v k) * dxφ p) =
          fun p ↦ (ρ p.1 p.2 * dtφ p + lwrFlux v (ρ p.1 p.2) * dxφ p) -
            k * dtφ p - lwrFlux v k * dxφ p := funext fun p ↦ by
        have hpos : 0 < ρ p.1 p.2 - k := by linarith [(hρ_bds p.1 p.2).1]
        rw [abs_of_pos hpos, Real.sign_of_pos hpos]; ring
      have h12_int : IntegrableOn
          (fun p : ℝ × ℝ ↦ (ρ p.1 p.2 * dtφ p + lwrFlux v (ρ p.1 p.2) * dxφ p) - k * dtφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hwk_int.sub (hdt_int.const_mul k)
      have hdxk_int : IntegrableOn (fun p : ℝ × ℝ ↦ lwrFlux v k * dxφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hdx_int.const_mul (lwrFlux v k)
      have hdtk_int : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hdt_int.const_mul k
      rw [hc, integral_sub h12_int hdxk_int, integral_sub hwk_int hdtk_int,
        integral_const_mul, integral_const_mul]
    have h2 : (∫ x : ℝ, |barRho x - k| * φ (0, x)) =
        (∫ x : ℝ, barRho x * φ (0, x)) - k * ∫ x : ℝ, φ (0, x) := by
      rw [← integral_const_mul, ← integral_sub hbar_φ0_int (hφ0_int.const_mul k)]
      refine integral_congr_ae (hbar_mem.mono fun x hx ↦ ?_)
      dsimp only
      rw [abs_of_pos (by linarith [hx.1] : 0 < barRho x - k)]; ring
    rw [h1, h2]; dsimp only [dtφ, dxφ]
    rw [hdt_zero, hdx_zero]; linarith [hwk_eq]
  · have h1 : ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|ρ p.1 p.2 - k| * dtφ p +
            Real.sign (ρ p.1 p.2 - k) * (lwrFlux v (ρ p.1 p.2) - lwrFlux v k) * dxφ p) =
        k * (∫ p in Ioi (0 : ℝ) ×ˢ univ, dtφ p) +
          lwrFlux v k * (∫ p in Ioi (0 : ℝ) ×ˢ univ, dxφ p) -
          ∫ p in Ioi (0 : ℝ) ×ˢ univ, (ρ p.1 p.2 * dtφ p + lwrFlux v (ρ p.1 p.2) * dxφ p) := by
      have hc : (fun p : ℝ × ℝ ↦ |ρ p.1 p.2 - k| * dtφ p +
            Real.sign (ρ p.1 p.2 - k) * (lwrFlux v (ρ p.1 p.2) - lwrFlux v k) * dxφ p) =
          fun p ↦ (k * dtφ p + lwrFlux v k * dxφ p) -
            (ρ p.1 p.2 * dtφ p + lwrFlux v (ρ p.1 p.2) * dxφ p) := funext fun p ↦ by
        have hneg : ρ p.1 p.2 - k < 0 := by linarith [(hρ_bds p.1 p.2).2]
        rw [abs_of_neg hneg, Real.sign_of_neg hneg]; ring
      have hdtk_int : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hdt_int.const_mul k
      have hdxk_int : IntegrableOn (fun p : ℝ × ℝ ↦ lwrFlux v k * dxφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hdx_int.const_mul (lwrFlux v k)
      have hk_int : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p + lwrFlux v k * dxφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hdtk_int.add hdxk_int
      rw [hc, integral_sub hk_int hwk_int, integral_add hdtk_int hdxk_int,
        integral_const_mul, integral_const_mul]
    have h2 : (∫ x : ℝ, |barRho x - k| * φ (0, x)) =
        k * (∫ x : ℝ, φ (0, x)) - ∫ x : ℝ, barRho x * φ (0, x) := by
      rw [← integral_const_mul, ← integral_sub (hφ0_int.const_mul k) hbar_φ0_int]
      refine integral_congr_ae (hbar_mem.mono fun x hx ↦ ?_)
      dsimp only
      rw [abs_of_neg (by linarith [hx.2] : barRho x - k < 0)]; ring
    rw [h1, h2]; dsimp only [dtφ, dxφ]
    rw [hdt_zero, hdx_zero]; linarith [hwk_eq]

/-- Kružkov entropy limit passage under uniform initial total-variation boundedness
$\mathrm{TV}(\rho^{E,N}(0); \mathbb{R}) < C$ (proved under standard Lean axioms with **zero**
megatheorems): if $\rho^{E,N}(0) \rightharpoonup^* \bar{\rho}$ in $L^\infty(\mathbb{R})$, then
Helly selection upgrades initial convergence to $L^1(\mathbb{R})$ along a further subsequence, and
passing to the limit in `discrete_kruzkov_entropy_residual_le` at $t_1 = 0$ yields
`IsLWREntropySolution v barRho ρ_lim`. -/
theorem isLWREntropySolution_of_init_tv_bdd_limit {v : ℝ → ℝ} {L : ℝ≥0} (hv1 : IsVelocityV1 v L)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    {C : ℝ} (hC_tv : ∀ N, 0 < N → discreteTotalVariation N (x N) 0 < C)
    {φ_seq : ℕ → ℕ} (hφ_mono : StrictMono φ_seq) (hφ_pos : ∀ m, 0 < φ_seq m)
    {ρ_lim : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ_lim))
    (hρ_bds : ∀ t ξ, ρ_lim t ξ ∈ Icc (0 : ℝ) 1)
    (hρ_l1loc : TendstoL1LocSpaceTime
      (fun m ↦ eulerianDensity (φ_seq m) (x (φ_seq m))) ρ_lim) :
    IsLWREntropySolution v barRho ρ_lim := by
  have hweak : IsLWRWeakSolution v barRho ρ_lim :=
    isLWRWeakSolution_of_subseq_l1_limit hv1 hK hx hbar_lp hws0 hφ_mono hφ_pos hρ_meas
      hρ_bds hρ_l1loc
  obtain ⟨hK_bdd, _⟩ := (hasUniformBoundedInitialSupport_iff x K).mp hK
  let a₀ : ℝ := sInf (closure K); let b₀ : ℝ := sSup (closure K)
  have hK_sub : K ⊆ Icc a₀ b₀ := fun y hy ↦
    ⟨csInf_le hK_bdd.closure.bddBelow (subset_closure hy),
      le_csSup hK_bdd.closure.bddAbove (subset_closure hy)⟩
  let f0 : ℕ → ℝ → ℝ := fun m ξ ↦ eulerianDensity (φ_seq m) (x (φ_seq m)) 0 ξ
  have hf0_b : ∀ m ξ, f0 m ξ ∈ Icc (0 : ℝ) 1 := fun m ξ ↦
    eulerianDensity_mem_Icc (hφ_pos m)
      ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ_seq m) (hφ_pos m)).gap_ge le_rfl)) ξ
  have hf0_out : ∀ m, ∀ ξ ∉ Icc a₀ b₀, f0 m ξ = 0 := fun m ξ hξ ↦
    hK.eulerianDensity_eq_zero_of_notMem_Icc hv1 hx hK_sub (hφ_pos m)
      (T := 0) ⟨le_rfl, le_rfl⟩ (by simpa only [zero_mul, add_zero] using hξ)
  have hM0 : ∀ m, ‖f0 m 0‖ ≤ (1 : ℝ) := fun m ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf0_b m 0).1]; exact (hf0_b m 0).2
  have hV_le : ∀ m, eVariationOn (f0 m) univ ≤ Real.toNNReal C := fun m ↦ by
    dsimp only [f0]
    rw [eVariationOn_eulerianDensity_univ (hφ_pos m) ((hx _ (hφ_pos m)).strictMono le_rfl),
      ← discreteTotalVariation_of_pos (hφ_pos m)]
    exact ENNReal.ofReal_le_ofReal (hC_tv _ (hφ_pos m)).le
  obtain ⟨ψ, g0, hψ_mono, _, hconv_pt, _, _⟩ :=
    BoundedVariationOn.exists_subseq_tendsto_univ (x₀ := 0) hM0 hV_le
  have hg0_meas : Measurable g0 := measurable_of_tendsto_metrizable
    (fun r ↦ measurable_eulerianDensity_slice (φ_seq (ψ r)) _ 0) (tendsto_pi_nhds.mpr hconv_pt)
  have hg0_b : ∀ ξ, g0 ξ ∈ Icc (0 : ℝ) 1 := fun ξ ↦
    isClosed_Icc.mem_of_tendsto (hconv_pt ξ) (Eventually.of_forall fun r ↦ hf0_b (ψ r) ξ)
  have hg0_out : ∀ ξ ∉ Icc a₀ b₀, g0 ξ = 0 := fun ξ hξ ↦
    tendsto_nhds_unique (hconv_pt ξ)
      (tendsto_const_nhds.congr fun r ↦ (hf0_out (ψ r) ξ hξ).symm)
  have hl1_g0 : Tendsto (fun r ↦ ∫ ξ, |f0 (ψ r) ξ - g0 ξ|) atTop (𝓝 0) := by
    let dom : ℝ → ℝ := indicator (Icc a₀ b₀) (fun _ ↦ (1 : ℝ))
    have hdom_int : Integrable dom volume :=
      (integrableOn_const isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
    have hdct := tendsto_integral_of_dominated_convergence
      (F := fun r ξ ↦ |f0 (ψ r) ξ - g0 ξ|) dom
      (fun r ↦ (continuous_abs.measurable.comp
        ((measurable_eulerianDensity_slice (φ_seq (ψ r)) (x (φ_seq (ψ r))) 0).sub
          hg0_meas)).aestronglyMeasurable)
      hdom_int
      (fun r ↦ Eventually.of_forall fun ξ ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        by_cases hξ : ξ ∈ Icc a₀ b₀
        · rw [show dom ξ = 1 from indicator_of_mem hξ _]
          exact abs_sub_le_iff.mpr
            ⟨by linarith [(hf0_b (ψ r) ξ).2, (hg0_b ξ).1],
             by linarith [(hg0_b ξ).2, (hf0_b (ψ r) ξ).1]⟩
        · rw [show dom ξ = 0 from indicator_of_notMem hξ _, hf0_out (ψ r) ξ hξ,
            hg0_out ξ hξ, sub_self, abs_zero])
      (Eventually.of_forall fun ξ ↦ by
        exact ((hconv_pt ξ).sub tendsto_const_nhds).abs)
    simpa only [sub_self, abs_zero, integral_zero] using hdct
  have hg0_ae_bar : ∀ R_b : ℝ, ∀ᵐ ξ ∂volume.restrict (Icc (-R_b) R_b), g0 ξ = barRho ξ :=
    fun R_b ↦ by
      let bar_m := hbar_lp.aestronglyMeasurable.mk barRho
      have hbar_mk : barRho =ᵐ[volume] bar_m := hbar_lp.aestronglyMeasurable.ae_eq_mk
      let θ : ℝ → ℝ := indicator (Icc (-R_b) R_b)
        (fun ξ ↦ if bar_m ξ ≤ g0 ξ then (1 : ℝ) else -1)
      have hθ_meas : Measurable θ :=
        (Measurable.ite (measurableSet_le hbar_lp.aestronglyMeasurable.measurable_mk hg0_meas)
          measurable_const measurable_const).indicator measurableSet_Icc
      have hθ_int : Integrable θ volume := by
        refine ((integrableOn_const (C := (1 : ℝ))
          (isCompact_Icc (a := -R_b) (b := R_b)).measure_lt_top.ne)
          |>.integrable_indicator measurableSet_Icc).mono' hθ_meas.aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ ?_)
        dsimp only [θ]
        by_cases hξ : ξ ∈ Icc (-R_b) R_b
        · rw [indicator_of_mem hξ, indicator_of_mem hξ, Real.norm_eq_abs]; split_ifs <;> norm_num
        · rw [indicator_of_notMem hξ, indicator_of_notMem hξ, norm_zero]
      have hlim1 : Tendsto (fun r ↦ ∫ ξ, θ ξ * f0 (ψ r) ξ) atTop (𝓝 (∫ ξ, θ ξ * barRho ξ)) :=
        (((tendstoWeakStarLInf_iff _ _).mp hws0).2.2 θ hθ_int).comp
          (hφ_mono.comp hψ_mono).tendsto_atTop
      have hlim2 : Tendsto (fun r ↦ ∫ ξ, θ ξ * f0 (ψ r) ξ) atTop (𝓝 (∫ ξ, θ ξ * g0 ξ)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
          squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hl1_g0
        have hi_f : Integrable (fun ξ ↦ θ ξ * f0 (ψ r) ξ) volume :=
          hθ_int.mono (hθ_meas.mul (measurable_eulerianDensity_slice _ _ 0)).aestronglyMeasurable
            (Eventually.of_forall fun ξ ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hf0_b (ψ r) ξ).1]
              exact mul_le_of_le_one_right (abs_nonneg _) (hf0_b (ψ r) ξ).2)
        have hi_g : Integrable (fun ξ ↦ θ ξ * g0 ξ) volume :=
          hθ_int.mono (hθ_meas.mul hg0_meas).aestronglyMeasurable
            (Eventually.of_forall fun ξ ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg0_b ξ).1]
              exact mul_le_of_le_one_right (abs_nonneg _) (hg0_b ξ).2)
        rw [Real.norm_eq_abs, ← integral_sub hi_f hi_g]
        have hg0_int : Integrable g0 volume :=
          ((integrableOn_const (C := (1 : ℝ))
            (isCompact_Icc (a := a₀) (b := b₀)).measure_lt_top.ne)
            |>.integrable_indicator measurableSet_Icc).mono' hg0_meas.aestronglyMeasurable
            (Eventually.of_forall fun ξ ↦ by
              by_cases hξ : ξ ∈ Icc a₀ b₀
              · rw [indicator_of_mem hξ, Real.norm_eq_abs, abs_of_nonneg (hg0_b ξ).1]
                exact (hg0_b ξ).2
              · rw [indicator_of_notMem hξ, hg0_out ξ hξ, norm_zero])
        refine abs_integral_le_integral_abs.trans
          (integral_mono (hi_f.sub hi_g).abs
            (((integrable_eulerianDensity _ _ 0).sub hg0_int).abs) fun ξ ↦ ?_)
        dsimp only [Pi.sub_apply]; rw [← mul_sub, abs_mul]
        have hθ1 : |θ ξ| ≤ 1 := by
          dsimp only [θ]
          by_cases hξ : ξ ∈ Icc (-R_b) R_b
          · rw [indicator_of_mem hξ]; split_ifs <;> norm_num
          · rw [indicator_of_notMem hξ, abs_zero]; norm_num
        exact (mul_le_mul_of_nonneg_right hθ1 (abs_nonneg _)).trans_eq (one_mul _)
      have heq_θ : ∫ ξ, θ ξ * g0 ξ = ∫ ξ, θ ξ * barRho ξ := tendsto_nhds_unique hlim2 hlim1
      have hi_θg : Integrable (fun ξ ↦ θ ξ * g0 ξ) volume :=
        hθ_int.mono (hθ_meas.mul hg0_meas).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg (hg0_b ξ).1]
            exact mul_le_of_le_one_right (abs_nonneg _) (hg0_b ξ).2)
      have hi_θb : Integrable (fun ξ ↦ θ ξ * barRho ξ) volume :=
        hθ_int.mono (hθ_meas.aestronglyMeasurable.mul hbar_lp.aestronglyMeasurable)
          (hbar_mem.mono fun ξ hξ ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_of_nonneg hξ.1]
            exact mul_le_of_le_one_right (abs_nonneg _) hξ.2)
      have hint_abs0 : ∫ ξ in Icc (-R_b) R_b, |g0 ξ - barRho ξ| = 0 := by
        rw [← integral_indicator measurableSet_Icc]
        have hae_c : indicator (Icc (-R_b) R_b) (fun ξ ↦ |g0 ξ - barRho ξ|) =ᵐ[volume]
            fun ξ ↦ θ ξ * g0 ξ - θ ξ * barRho ξ := by
          filter_upwards [hbar_mk] with ξ hmk
          dsimp only [θ]
          by_cases hξ : ξ ∈ Icc (-R_b) R_b
          · rw [indicator_of_mem hξ, indicator_of_mem hξ, hmk]
            split_ifs with hle
            · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
            · rw [abs_of_neg (sub_neg.mpr (not_le.mp hle))]; ring
          · rw [indicator_of_notMem hξ, indicator_of_notMem hξ]; simp
        rw [integral_congr_ae hae_c, integral_sub hi_θg hi_θb, heq_θ, sub_self]
      have hint_on : IntegrableOn (fun ξ ↦ |g0 ξ - barRho ξ|) (Icc (-R_b) R_b) volume := by
        refine Integrable.mono' (integrableOn_const (C := 1) isCompact_Icc.measure_lt_top.ne)
          (hg0_meas.aestronglyMeasurable.sub hbar_lp.aestronglyMeasurable).norm.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hbar_mem]
          with ξ _ hbx
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact abs_sub_le_iff.mpr ⟨by linarith [(hg0_b ξ).2, hbx.1],
          by linarith [hbx.2, (hg0_b ξ).1]⟩
      filter_upwards
        [(integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hint_on).mp hint_abs0]
        with ξ hξ
      linarith [abs_eq_zero.mp hξ]
  rw [isLWREntropySolution_iff, ScalarConservation.isBoundaryEntropySolution_iff]
  have hwk' := isLWRWeakSolution_iff.mp hweak
  refine ⟨hwk'.memLp_top, hwk'.locallyIntegrable_init, hwk'.locallyIntegrableOn_flux,
    fun k φ hφ ↦ ?_⟩
  by_cases hk : k ∈ Icc (0 : ℝ) 1
  · obtain ⟨T, M, hT, hlip_φ, hlip_dt, hlip_dx, hb_φ, hvan⟩ :=
      spacetimeTest_c2_bounds hφ.isSpacetimeTest
    have h0T : 0 ≤ T := by linarith
    let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
    let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
    let η_k : ℝ → ℝ := fun u ↦ |u - k| - k
    let q_k : ℝ → ℝ := fun u ↦ Real.sign (u - k) * (lwrFlux v u - lwrFlux v k) - lwrFlux v k
    let ν : ℕ → ℕ := fun r ↦ φ_seq (ψ r)
    have hν_pos : ∀ r, 0 < ν r := fun r ↦ hφ_pos (ψ r)
    let J_r : ℕ → ℝ := fun r ↦
      (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        (η_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dtφ p +
          q_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dxφ p)) +
      ∫ ξ : ℝ, η_k (eulerianDensity (ν r) (x (ν r)) 0 ξ) * φ (0, ξ)
    let J_lim : ℝ :=
      (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
        (η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p)) +
      ∫ ξ : ℝ, η_k (barRho ξ) * φ (0, ξ)
    have hJr_lb : ∀ r : ℕ, -(((M : ℝ) / ν r) * (T * ((L : ℝ) * C))) ≤ J_r r := fun r ↦ by
      have hres := discrete_kruzkov_entropy_residual_le hv1 (hx (ν r) (hν_pos r)) hk hφ hT
        hlip_φ hlip_dt hlip_dx hb_φ hvan le_rfl h0T
      refine (neg_le_neg ?_).trans hres
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg M.coe_nonneg (Nat.cast_nonneg _))
      have htv_cont : ContinuousOn (fun t ↦ discreteVelTotalVariation v (ν r) (x (ν r)) t)
          (Icc 0 T) :=
        (continuousOn_discreteVelTotalVariation hv1 (hx (ν r) (hν_pos r))).mono Icc_subset_Ici_self
      have htv_le : ∀ t ∈ Icc 0 T,
          discreteVelTotalVariation v (ν r) (x (ν r)) t ≤ (L : ℝ) * C := fun t ht ↦ by
        have h1_v : discreteVelTotalVariation v (ν r) (x (ν r)) t ≤
            (L : ℝ) * discreteTotalVariation (ν r) (x (ν r)) t := by
          rw [discreteVelTotalVariation_of_pos v (hν_pos r),
            discreteTotalVariation_of_pos (hν_pos r)]
          have hlip_v := fun {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) ↦ by
            simpa [Real.dist_eq] using hv1.lipschitzOnWith.dist_le_mul a ha b hb
          have h0_m := (hx (ν r) (hν_pos r)).discreteDensity_mem_Ioc ht.1 ⟨0, hν_pos r⟩
          have hl_m := (hx (ν r) (hν_pos r)).discreteDensity_mem_Ioc ht.1
            ⟨ν r - 1, Nat.sub_lt (hν_pos r) zero_lt_one⟩
          have hb0 : |v (discreteDensity (ν r) (x (ν r)) t ⟨0, hν_pos r⟩) - v 0| ≤
              (L : ℝ) * discreteDensity (ν r) (x (ν r)) t ⟨0, hν_pos r⟩ := by
            simpa only [sub_zero, abs_of_pos h0_m.1] using
              hlip_v (Ioc_subset_Icc_self h0_m) ⟨le_rfl, zero_le_one⟩
          have hbl : |v (discreteDensity (ν r) (x (ν r)) t
                ⟨ν r - 1, Nat.sub_lt (hν_pos r) zero_lt_one⟩) - v 0| ≤
              (L : ℝ) * discreteDensity (ν r) (x (ν r)) t
                ⟨ν r - 1, Nat.sub_lt (hν_pos r) zero_lt_one⟩ := by
            simpa only [sub_zero, abs_of_pos hl_m.1] using
              hlip_v (Ioc_subset_Icc_self hl_m) ⟨le_rfl, zero_le_one⟩
          have hbm : ∑ i : Fin (ν r - 1),
                |v (discreteDensity (ν r) (x (ν r)) t ⟨i.val + 1, by omega⟩) -
                  v (discreteDensity (ν r) (x (ν r)) t ⟨i.val, by omega⟩)| ≤
              (L : ℝ) * ∑ i : Fin (ν r - 1),
                |discreteDensity (ν r) (x (ν r)) t ⟨i.val + 1, by omega⟩ -
                  discreteDensity (ν r) (x (ν r)) t ⟨i.val, by omega⟩| := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦ hlip_v
              (Ioc_subset_Icc_self ((hx (ν r) (hν_pos r)).discreteDensity_mem_Ioc ht.1 _))
              (Ioc_subset_Icc_self ((hx (ν r) (hν_pos r)).discreteDensity_mem_Ioc ht.1 _))
          linarith
        exact h1_v.trans (mul_le_mul_of_nonneg_left
          ((discreteTotalVariation_le_init hv1 (hx (ν r) (hν_pos r)) ht.1).trans
            (hC_tv (ν r) (hν_pos r)).le) L.coe_nonneg)
      exact (setIntegral_mono_on htv_cont.integrableOn_Icc
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc htv_le).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Icc, sub_zero, max_eq_left h0T, smul_eq_mul])
    have hq_lip : LipschitzOnWith (L + Real.toNNReal (vmax v)) q_k (Icc 0 1) :=
      lipschitzOnWith_shiftedKruzkovFlux hv1 hk
    let box : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-T) T
    have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
    have hbox_comp : IsCompact box := isCompact_Icc.prod isCompact_Icc
    have hbox_eq : ∀ {F : ℝ × ℝ → ℝ}, (∀ p : ℝ × ℝ, T ≤ |p.2| → F p = 0) →
        (∫ p in Icc 0 T ×ˢ (univ : Set ℝ), F p) = ∫ p in box, F p :=
      fun {F} hF0 ↦ setIntegral_Icc_prod_univ_eq_box hF0
    have hJr_st_conv : Tendsto
        (fun r ↦ ∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          (η_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dtφ p +
            q_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dxφ p))
        atTop (𝓝 (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
          (η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p))) := by
      let C_lip : ℝ := (M : ℝ) * (1 + ((L : ℝ) + vmax v))
      have hbox_l1 : Tendsto
          (fun r ↦ C_lip * (eLpNorm (fun p : ℝ × ℝ ↦
            eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2) 1
            (volume.restrict box)).toReal) atTop (𝓝 0) := by
        have he := ((tendstoL1LocSpaceTime_iff _ _).mp hρ_l1loc T h0T (Icc (-T) T)
          isCompact_Icc).comp hψ_mono.tendsto_atTop
        have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
        simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_def] using hr.const_mul C_lip
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) hbox_l1
      obtain ⟨_, hi_η_r⟩ := integrableOn_eulerianDensity_comp_mul (hx (ν r) (hν_pos r)) (H := η_k)
        (((continuous_id.sub continuous_const).abs.sub continuous_const).continuousOn)
        hlip_dt.continuous (t₁ := 0) le_rfl (fun p ↦ (hb_φ p).2.1) (fun p hp ↦ (hvan p hp).2.1)
      obtain ⟨_, hi_q_r⟩ := integrableOn_eulerianDensity_comp_mul (hx (ν r) (hν_pos r))
        hq_lip.continuousOn hlip_dx.continuous (t₁ := 0) le_rfl
        (fun p ↦ (hb_φ p).2.2) (fun p hp ↦ (hvan p hp).2.2)
      have hi_lim_box : IntegrableOn
          (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p)
          box volume := by
        have hq_cl : Continuous (fun u : ℝ ↦ q_k (max 0 (min 1 u))) :=
          hq_lip.continuousOn.comp_continuous
            (continuous_const.max (continuous_const.min continuous_id))
            fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
        have hm_lim : Measurable
            (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p) := by
          have heq : (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p +
              q_k (ρ_lim p.1 p.2) * dxφ p) =
              fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p +
                q_k (max 0 (min 1 (ρ_lim p.1 p.2))) * dxφ p := by
            ext p
            have hb := hρ_bds p.1 p.2
            rw [min_eq_right hb.2, max_eq_right hb.1]
          rw [heq]
          exact (((continuous_id.sub continuous_const).abs.sub continuous_const).measurable.comp
            hρ_meas |>.mul hlip_dt.continuous.measurable).add
            ((hq_cl.measurable.comp hρ_meas).mul hlip_dx.continuous.measurable)
        refine Integrable.mono'
          (integrableOn_const (C := (1 + 3 * vmax v) * (M : ℝ)) hbox_comp.measure_lt_top.ne)
          hm_lim.aestronglyMeasurable.restrict (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hb := hρ_bds p.1 p.2; have hvb := hv1.bounds hb; have hvk := hv1.bounds hk
        have h1_b : |η_k (ρ_lim p.1 p.2)| ≤ 1 := by
          dsimp only [η_k]
          rcases le_total (ρ_lim p.1 p.2) k with hle | hge
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
            exact abs_le.mpr ⟨by linarith [hb.1, hk.2], by linarith [hb.2, hk.1]⟩
        have h2_b : |q_k (ρ_lim p.1 p.2)| ≤ 3 * vmax v := by
          dsimp only [q_k]
          simp only [lwrFlux_apply]
          have hf1 : |ρ_lim p.1 p.2 * v (ρ_lim p.1 p.2)| ≤ vmax v := by
            rw [abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hvb.1]
            exact (mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2
          have hf2 : |k * v k| ≤ vmax v := by
            rw [abs_mul, abs_of_nonneg hk.1, abs_of_nonneg hvk.1]
            exact (mul_le_of_le_one_left hvk.1 hk.2).trans hvk.2
          have hs1 : |Real.sign (ρ_lim p.1 p.2 - k)| ≤ 1 := by
            rcases lt_trichotomy (ρ_lim p.1 p.2 - k) 0 with h1 | h2 | h3
            · rw [Real.sign_of_neg h1]; norm_num
            · rw [h2, Real.sign_zero]; norm_num
            · rw [Real.sign_of_pos h3]; norm_num
          have hp_le : |Real.sign (ρ_lim p.1 p.2 - k) *
              (ρ_lim p.1 p.2 * v (ρ_lim p.1 p.2) - k * v k)| ≤ 2 * vmax v := by
            rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans
              ((abs_sub _ _).trans (by linarith))
          exact (abs_sub _ _).trans (by linarith)
        have ha1 : |η_k (ρ_lim p.1 p.2) * dtφ p| ≤ 1 * (M : ℝ) := by
          rw [abs_mul]; exact mul_le_mul h1_b (hb_φ p).2.1 (abs_nonneg _) zero_le_one
        have ha2 : |q_k (ρ_lim p.1 p.2) * dxφ p| ≤ (3 * vmax v) * (M : ℝ) := by
          rw [abs_mul]
          exact mul_le_mul h2_b (hb_φ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
        exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
      have hi_r_box : IntegrableOn
          (fun p : ℝ × ℝ ↦ η_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dtφ p +
            q_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dxφ p)
          box volume :=
        (hi_η_r.add hi_q_r).mono_set (prod_mono le_rfl (subset_univ _))
      rw [hbox_eq fun p hp ↦ by
            have hv := hvan p (Or.inr hp)
            dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero],
          hbox_eq fun p hp ↦ by
            have hv := hvan p (Or.inr hp)
            dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero],
          ← integral_sub hi_r_box hi_lim_box, Real.norm_eq_abs]
      have hm_box : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2)
          (volume.restrict box) :=
        ((measurable_if_eulerianDensity hx (hν_pos r)).sub hρ_meas).aestronglyMeasurable.restrict
          |>.congr ((ae_restrict_mem hbox_meas).mono fun p hp ↦ by
            dsimp only [Pi.sub_apply, Function.uncurry]; rw [ite_eq_left hp.1.1])
      have hint_box : IntegrableOn
          (fun p : ℝ × ℝ ↦ |eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2|)
          box volume := by
        refine Integrable.mono' (integrableOn_const (C := 1) hbox_comp.measure_lt_top.ne)
          hm_box.norm ?_
        filter_upwards [ae_restrict_mem hbox_meas] with p hp
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hb1 := eulerianDensity_mem_Icc (hν_pos r)
          ((isInitialVehicleConfig_iff _ _).mpr ((hx (ν r) (hν_pos r)).gap_ge hp.1.1)) p.2
        have hb2 := hρ_bds p.1 p.2
        exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
      rw [toReal_eLpNorm_one_eq_integral_abs_ep hm_box hint_box, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (setIntegral_mono_on
        (hi_r_box.sub hi_lim_box).abs
        (hint_box.const_mul C_lip) hbox_meas fun p hp ↦ ?_)
      have hb1 := eulerianDensity_mem_Icc (hν_pos r)
        ((isInitialVehicleConfig_iff _ _).mpr ((hx (ν r) (hν_pos r)).gap_ge hp.1.1)) p.2
      have hb2 := hρ_bds p.1 p.2
      have hqd := hq_lip.dist_le_mul _ hb1 _ hb2
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add,
        Real.coe_toNNReal (vmax v) hv1.vmax_pos.le] at hqd
      have hηd : |η_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) - η_k (ρ_lim p.1 p.2)| ≤
          |eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2| := by
        dsimp only [η_k]
        rw [show (|eulerianDensity (ν r) (x (ν r)) p.1 p.2 - k| - k) -
            (|ρ_lim p.1 p.2 - k| - k) =
            |eulerianDensity (ν r) (x (ν r)) p.1 p.2 - k| - |ρ_lim p.1 p.2 - k| by ring]
        exact (abs_abs_sub_abs_le_abs_sub (eulerianDensity (ν r) (x (ν r)) p.1 p.2 - k)
          (ρ_lim p.1 p.2 - k)).trans_eq (congrArg abs (sub_sub_sub_cancel_right _ _ _))
      rw [show (η_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dtφ p +
            q_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) * dxφ p) -
          (η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p) =
          (η_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) - η_k (ρ_lim p.1 p.2)) * dtφ p +
          (q_k (eulerianDensity (ν r) (x (ν r)) p.1 p.2) - q_k (ρ_lim p.1 p.2)) * dxφ p by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hA := mul_le_mul hηd (hb_φ p).2.1 (abs_nonneg _) (abs_nonneg _)
      have hB := mul_le_mul hqd (hb_φ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
      dsimp only [C_lip]
      linarith [show |eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2| * (M : ℝ) +
          (((L : ℝ) + vmax v) *
            |eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2|) * (M : ℝ) =
          (M : ℝ) * (1 + ((L : ℝ) + vmax v)) *
            |eulerianDensity (ν r) (x (ν r)) p.1 p.2 - ρ_lim p.1 p.2| by ring]
    have hJr_0_conv : Tendsto
        (fun r ↦ ∫ ξ : ℝ, η_k (eulerianDensity (ν r) (x (ν r)) 0 ξ) * φ (0, ξ))
        atTop (𝓝 (∫ ξ : ℝ, η_k (barRho ξ) * φ (0, ξ))) := by
      have hg0_eq_bar : (∫ ξ : ℝ, η_k (g0 ξ) * φ (0, ξ)) = ∫ ξ : ℝ, η_k (barRho ξ) * φ (0, ξ) := by
        have h1_c : ∀ {h : ℝ → ℝ},
            (∫ ξ : ℝ, η_k (h ξ) * φ (0, ξ)) = ∫ ξ in Icc (-T) T, η_k (h ξ) * φ (0, ξ) :=
          fun {h} ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero fun ξ hξ ↦ by
            have habs : T ≤ |ξ| := by
              by_contra hno; exact hξ (abs_le.mp (not_le.mp hno).le)
            rw [(hvan (0, ξ) (Or.inr habs)).1, mul_zero]).symm
        rw [h1_c, h1_c]
        exact integral_congr_ae ((hg0_ae_bar T).mono fun ξ hξ ↦ by dsimp only; rw [hξ])
      rw [← hg0_eq_bar]
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) (by
          simpa only [mul_zero] using hl1_g0.const_mul (M : ℝ))
      have hφ0_m : Measurable (fun ξ : ℝ ↦ φ (0, ξ)) :=
        (hlip_φ.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hφ0_int : Integrable (fun ξ : ℝ ↦ φ (0, ξ)) volume :=
        integrable_slice_of_vanish (hlip_φ.continuous.comp (continuous_const.prodMk continuous_id))
          fun ξ hξ ↦ (hvan (0, ξ) (Or.inr hξ)).1
      have hi1 : Integrable (fun ξ : ℝ ↦ η_k (f0 (ψ r) ξ) * φ (0, ξ)) volume :=
        (hφ0_int.const_mul 2).mono
          ((((continuous_id.sub continuous_const).abs.sub continuous_const).measurable.comp
            (measurable_eulerianDensity_slice _ _ 0)).mul hφ0_m).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            dsimp only [η_k]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have hb := hf0_b (ψ r) ξ
            have h1_s : |f0 (ψ r) ξ - k| ≤ 1 :=
              abs_sub_le_iff.mpr ⟨by linarith [hb.2, hk.1], by linarith [hk.2, hb.1]⟩
            have hηb : |(|f0 (ψ r) ξ - k| - k)| ≤ 2 :=
              (abs_sub _ _).trans (by rw [abs_abs, abs_of_nonneg hk.1]; linarith [hk.2])
            exact mul_le_mul_of_nonneg_right hηb (abs_nonneg _))
      have hi2 : Integrable (fun ξ : ℝ ↦ η_k (g0 ξ) * φ (0, ξ)) volume :=
        (hφ0_int.const_mul 2).mono
          ((((continuous_id.sub continuous_const).abs.sub continuous_const).measurable.comp
            hg0_meas).mul hφ0_m).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            dsimp only [η_k]
            rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            have hb := hg0_b ξ
            have h1_s : |g0 ξ - k| ≤ 1 :=
              abs_sub_le_iff.mpr ⟨by linarith [hb.2, hk.1], by linarith [hk.2, hb.1]⟩
            have hηb : |(|g0 ξ - k| - k)| ≤ 2 :=
              (abs_sub _ _).trans (by rw [abs_abs, abs_of_nonneg hk.1]; linarith [hk.2])
            exact mul_le_mul_of_nonneg_right hηb (abs_nonneg _))
      have hg0_int : Integrable g0 volume :=
        ((integrableOn_const (C := (1 : ℝ))
          (isCompact_Icc (a := a₀) (b := b₀)).measure_lt_top.ne)
          |>.integrable_indicator measurableSet_Icc).mono' hg0_meas.aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            by_cases hξ : ξ ∈ Icc a₀ b₀
            · rw [indicator_of_mem hξ, Real.norm_eq_abs, abs_of_nonneg (hg0_b ξ).1]
              exact (hg0_b ξ).2
            · rw [indicator_of_notMem hξ, hg0_out ξ hξ, norm_zero])
      rw [Real.norm_eq_abs, ← integral_sub hi1 hi2, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono (hi1.sub hi2).abs
        (((integrable_eulerianDensity _ _ 0).sub hg0_int).abs.const_mul (M : ℝ)) fun ξ ↦ ?_)
      dsimp only [Pi.sub_apply, η_k]
      rw [← sub_mul, abs_mul,
        show (|f0 (ψ r) ξ - k| - k) - (|g0 ξ - k| - k) = |f0 (ψ r) ξ - k| - |g0 ξ - k| by ring]
      have h1_d := (abs_abs_sub_abs_le_abs_sub (f0 (ψ r) ξ - k) (g0 ξ - k)).trans_eq
        (congrArg abs (sub_sub_sub_cancel_right _ _ _))
      exact (mul_le_mul h1_d (hb_φ (0, ξ)).1 (abs_nonneg _) (abs_nonneg _)).trans_eq (mul_comm _ _)
    have hlb_lim : Tendsto (fun r : ℕ ↦ -(((M : ℝ) / ν r) * (T * ((L : ℝ) * C)))) atTop (𝓝 0) := by
      have hd : Tendsto (fun r : ℕ ↦ ((M : ℝ) * (T * ((L : ℝ) * C))) / (ν r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (hφ_mono.comp hψ_mono).tendsto_atTop)
      simpa only [neg_zero] using (hd.congr fun r ↦ by ring).neg
    have hJ_lim_nonneg : 0 ≤ J_lim :=
      le_of_tendsto_of_tendsto hlb_lim (hJr_st_conv.add hJr_0_conv) (Eventually.of_forall hJr_lb)
    have hshift_eq :
        ((∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|ρ_lim p.1 p.2 - k| * dtφ p +
            Real.sign (ρ_lim p.1 p.2 - k) * (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p)) +
          ∫ x : ℝ, |barRho x - k| * φ (0, x)) = J_lim := by
      let rect : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
      have hdom1 : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ (M : ℝ)) volume :=
        (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
          |>.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
      have hdt_int : Integrable dtφ volume := hdom1.mono' hlip_dt.continuous.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ rect
          · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hb_φ p).2.1
          · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
              by_contra hno; push Not at hno
              exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
            rw [indicator_of_notMem hp]; dsimp only [dtφ]; rw [(hvan p hout).2.1, norm_zero])
      have hdx_int : Integrable dxφ volume := hdom1.mono' hlip_dx.continuous.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ rect
          · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hb_φ p).2.2
          · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
              by_contra hno; push Not at hno
              exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
            rw [indicator_of_notMem hp]; dsimp only [dxφ]; rw [(hvan p hout).2.2, norm_zero])
      have hkr_int : Integrable
          (fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
            Real.sign (ρ_lim p.1 p.2 - k) * (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p)
          volume := by
        let q_cl : ℝ → ℝ := fun u ↦ q_k (max 0 (min 1 u)) + lwrFlux v k
        have hq_cl_c : Continuous q_cl :=
          (hq_lip.continuousOn.comp_continuous
            (continuous_const.max (continuous_const.min continuous_id))
            fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩).add continuous_const
        have hm_kr : Measurable
            (fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
              Real.sign (ρ_lim p.1 p.2 - k) * (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p) :=
          by
            have heq : (fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
                Real.sign (ρ_lim p.1 p.2 - k) *
                  (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p) =
                fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
                  q_cl (ρ_lim p.1 p.2) * dxφ p := by
              ext p
              have hb := hρ_bds p.1 p.2
              dsimp only [q_cl, q_k]
              rw [min_eq_right hb.2, max_eq_right hb.1, sub_add_cancel]
            rw [heq]
            exact (((continuous_id.sub continuous_const).abs.measurable.comp hρ_meas).mul
              hlip_dt.continuous.measurable).add
              ((hq_cl_c.measurable.comp hρ_meas).mul hlip_dx.continuous.measurable)
        refine (hdom1.const_mul (1 + 2 * vmax v)).mono' hm_kr.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ rect
        · rw [indicator_of_mem hp, Real.norm_eq_abs]
          have hb := hρ_bds p.1 p.2; have hvb := hv1.bounds hb; have hvk := hv1.bounds hk
          have ha1 : |(|ρ_lim p.1 p.2 - k| * dtφ p)| ≤ 1 * (M : ℝ) := by
            rw [abs_mul, abs_abs]
            exact mul_le_mul (abs_sub_le_iff.mpr ⟨by linarith [hb.2, hk.1],
              by linarith [hk.2, hb.1]⟩) (hb_φ p).2.1 (abs_nonneg _) zero_le_one
          have ha2 : |Real.sign (ρ_lim p.1 p.2 - k) *
              (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p| ≤ (2 * vmax v) * (M : ℝ) := by
            rw [abs_mul, abs_mul]
            have hs1 : |Real.sign (ρ_lim p.1 p.2 - k)| ≤ 1 := by
              rcases lt_trichotomy (ρ_lim p.1 p.2 - k) 0 with h1 | h2 | h3
              · rw [Real.sign_of_neg h1]; norm_num
              · rw [h2, Real.sign_zero]; norm_num
              · rw [Real.sign_of_pos h3]; norm_num
            have hf12 : |lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k| ≤ 2 * vmax v := by
              rw [lwrFlux_apply, lwrFlux_apply]
              exact (abs_sub _ _).trans (by
                rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hvb.1,
                  abs_of_nonneg hk.1, abs_of_nonneg hvk.1]
                linarith [(mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2,
                  (mul_le_of_le_one_left hvk.1 hk.2).trans hvk.2])
            exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hs1).trans hf12)
              (hb_φ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
          exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
        · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
            by_contra hno; push Not at hno
            exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
          have hv := hvan p hout
          dsimp only [dtφ, dxφ]; rw [indicator_of_notMem hp, hv.2.1, hv.2.2]; simp
      have hφ0_int : Integrable (fun x : ℝ ↦ φ (0, x)) volume :=
        integrable_slice_of_vanish (hlip_φ.continuous.comp (continuous_const.prodMk continuous_id))
          fun x hx ↦ (hvan (0, x) (Or.inr hx)).1
      have hbar_kr_int : Integrable (fun x : ℝ ↦ |barRho x - k| * φ (0, x)) volume :=
        (hφ0_int.const_mul 1).mono
          (((continuous_id.sub continuous_const).abs.comp_aestronglyMeasurable
            hbar_lp.aestronglyMeasurable).mul hφ0_int.aestronglyMeasurable)
          (hbar_mem.mono fun x hx ↦ by
            rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_mul, abs_abs]
            exact mul_le_of_le_one_left (abs_nonneg _)
              (abs_sub_le_iff.mpr ⟨by linarith [hx.2, hk.1], by linarith [hk.2, hx.1]⟩))
      dsimp only [J_lim]
      have hst_split : (∫ p in Icc 0 T ×ˢ (univ : Set ℝ),
            (η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p)) =
          (∫ p in Ioi (0 : ℝ) ×ˢ univ,
            (|ρ_lim p.1 p.2 - k| * dtφ p +
              Real.sign (ρ_lim p.1 p.2 - k) * (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p)) +
          k * ∫ x : ℝ, φ (0, x) := by
        rw [← setIntegral_Ioi_prod_eq_Icc_prod_of_vanish le_rfl
          (fun _ hp1 hp0 ↦ absurd (hp1.trans_le hp0) (lt_irrefl 0))
          (fun p hp ↦ by
            have hv := hvan p (Or.inl (hp.le.trans (le_abs_self p.1)))
            dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2]; ring)]
        have hfn_eq :
            (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p) =
            fun p ↦ (|ρ_lim p.1 p.2 - k| * dtφ p +
              Real.sign (ρ_lim p.1 p.2 - k) * (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p) -
              (k * dtφ p + lwrFlux v k * dxφ p) := funext fun p ↦ by
          dsimp only [η_k, q_k]; ring
        have hdtk_i : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p)
            (Ioi (0 : ℝ) ×ˢ univ) volume := (hdt_int.const_mul k).integrableOn
        have hdxk_i : IntegrableOn (fun p : ℝ × ℝ ↦ lwrFlux v k * dxφ p)
            (Ioi (0 : ℝ) ×ˢ univ) volume := (hdx_int.const_mul (lwrFlux v k)).integrableOn
        have hsum_i : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p + lwrFlux v k * dxφ p)
            (Ioi (0 : ℝ) ×ˢ univ) volume := hdtk_i.add hdxk_i
        rw [hfn_eq, integral_sub hkr_int.integrableOn hsum_i,
          integral_add hdtk_i hdxk_i, integral_const_mul, integral_const_mul]
        dsimp only [dtφ, dxφ]
        rw [hφ.isSpacetimeTest.setIntegral_deriv_t, hφ.isSpacetimeTest.setIntegral_deriv_x]
        ring
      have hbdry_split : (∫ ξ : ℝ, η_k (barRho ξ) * φ (0, ξ)) =
          (∫ x : ℝ, |barRho x - k| * φ (0, x)) - k * ∫ x : ℝ, φ (0, x) := by
        have hfn0 : (fun ξ : ℝ ↦ η_k (barRho ξ) * φ (0, ξ)) =
            fun ξ ↦ |barRho ξ - k| * φ (0, ξ) - k * φ (0, ξ) := funext fun ξ ↦ by
          dsimp only [η_k]; ring
        rw [hfn0, integral_sub hbar_kr_int (hφ0_int.const_mul k), integral_const_mul]
      rw [hst_split, hbdry_split]; ring
    rw [hshift_eq]; exact hJ_lim_nonneg
  · exact (kruzkov_boundary_eq_zero_of_notMem_Icc hv1 hbar_lp hbar_mem hρ_meas hρ_bds hweak hk
      hφ.isSpacetimeTest).symm.le

/-- Kružkov entropy limit passage under strictly concave flux regularity (`IsVelocityV1` and
`IsVelocityV2`): the positive-time Oleinik velocity-TV estimate yields all interior Kružkov entropy
inequalities on $(0, +\infty) \times \mathbb{R}$, and the localized Chen--Rascle--Panov strong-trace
theorem (`isLWREntropySolution_of_weak_and_interiorEntropy`) upgrades $\rho_{\mathrm{lim}}$ to
`IsLWREntropySolution v barRho ρ_lim`. -/
theorem isLWREntropySolution_of_isVelocityV2_limit {v : ℝ → ℝ} {L : ℝ≥0}
    (hv1 : IsVelocityV1 v L) (hv2 : IsVelocityV2 v)
    {x : (N : ℕ) → ℝ → Fin (N + 1) → ℝ} {K : Set ℝ}
    (hK : HasUniformBoundedInitialSupport x K)
    (hx : ∀ N, 0 < N → IsFtLSolution v N (x N 0) (x N))
    {barRho : ℝ → ℝ} (hbar_lp : MemLp barRho ∞ volume)
    (hbar_mem : ∀ᵐ x ∂volume, barRho x ∈ Icc (0 : ℝ) 1)
    (hws0 : TendstoWeakStarLInf (fun N ξ ↦ eulerianDensity N (x N) 0 ξ) barRho)
    {φ_seq : ℕ → ℕ} (hφ_mono : StrictMono φ_seq) (hφ_pos : ∀ m, 0 < φ_seq m)
    {ρ_lim : ℝ → ℝ → ℝ} (hρ_meas : Measurable (Function.uncurry ρ_lim))
    (hρ_bds : ∀ t ξ, ρ_lim t ξ ∈ Icc (0 : ℝ) 1)
    (hρ_l1loc : TendstoL1LocSpaceTime
      (fun m ↦ eulerianDensity (φ_seq m) (x (φ_seq m))) ρ_lim) :
    IsLWREntropySolution v barRho ρ_lim := by
  have hweak : IsLWRWeakSolution v barRho ρ_lim :=
    isLWRWeakSolution_of_subseq_l1_limit hv1 hK hx hbar_lp hws0 hφ_mono hφ_pos hρ_meas
      hρ_bds hρ_l1loc
  have hwk' := isLWRWeakSolution_iff.mp hweak
  have hρ_ae : ∀ᵐ p ∂volume.restrict (Ioi (0 : ℝ) ×ˢ univ), ρ_lim p.1 p.2 ∈ Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun p ↦ hρ_bds p.1 p.2
  refine isLWREntropySolution_of_weak_and_interiorEntropy hv1 hv2 hbar_lp hbar_mem hρ_ae hweak ?_
  have hloc_u : LocallyIntegrableOn (Function.uncurry ρ_lim) (Ioi (0 : ℝ) ×ˢ univ) volume := by
    intro p hp
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioi.prod isOpen_univ) p hp
    let B := Metric.closedBall p (r / 2)
    have hB_sub : B ⊆ Ioi (0 : ℝ) ×ˢ univ :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
    have hB_comp : IsCompact B := isCompact_closedBall p (r / 2)
    have hmB : MemLp (Function.uncurry ρ_lim) ∞ (volume.restrict B) := by
      rw [← Measure.restrict_restrict_of_subset hB_sub]; exact hwk'.memLp_top.restrict B
    have : IsFiniteMeasure (volume.restrict B) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hB_comp.measure_lt_top⟩
    exact ⟨B, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds p (half_pos hr_pos)),
      hmB.integrable le_top⟩
  refine ⟨hloc_u, hwk'.locallyIntegrableOn_flux, fun k φ hφ_on ↦ ?_⟩
  have hφ : ScalarConservation.IsNonnegSpacetimeTest φ := .of_isNonnegSmoothCompactTestOn hφ_on
  have hφ0 : ∀ x : ℝ, φ (0, x) = 0 := fun x ↦
    eq_zero_of_notMem_tsupport fun hm ↦
      lt_irrefl (0 : ℝ) (hφ_on.isSmoothCompactTestOn.tsupport_subset hm).1
  by_cases hk : k ∈ Icc (0 : ℝ) 1
  · have hex_t1 : ∃ t₁ : ℝ, 0 < t₁ ∧ t₁ ≤ 1 / 2 ∧
        ∀ p : ℝ × ℝ, p.1 ≤ t₁ →
          φ p = 0 ∧ deriv (fun s ↦ φ (s, p.2)) p.1 = 0 ∧ deriv (fun y ↦ φ (p.1, y)) p.2 = 0 := by
      have h1 : ContDiff ℝ 1 φ := hφ.isSpacetimeTest.contDiff.of_le (by simp)
      rcases Set.eq_empty_or_nonempty (tsupport φ) with hemp | hne
      · refine ⟨1 / 2, by norm_num, le_rfl, fun p _ ↦ ?_⟩
        have hzero : φ = fun _ ↦ (0 : ℝ) := funext fun q ↦
          eq_zero_of_notMem_tsupport fun hm ↦ Set.eq_empty_iff_forall_notMem.mp hemp q hm
        rw [hzero]; simp
      · obtain ⟨p₀, hp₀_mem, hp₀_min⟩ :=
          hφ_on.isSmoothCompactTestOn.hasCompactSupport.isCompact.exists_isMinOn hne
            continuous_fst.continuousOn
        have hp₀_pos : 0 < p₀.1 := (hφ_on.isSmoothCompactTestOn.tsupport_subset hp₀_mem).1
        let t₁ : ℝ := min (p₀.1 / 2) (1 / 2)
        refine ⟨t₁, lt_min (half_pos hp₀_pos) (by norm_num), min_le_right _ _, fun p hp ↦ ?_⟩
        have hlt : p.1 < p₀.1 := by linarith [min_le_left (p₀.1 / 2) (1 / 2)]
        have hev : φ =ᶠ[𝓝 p] fun _ ↦ (0 : ℝ) := Filter.eventuallyEq_of_mem
          ((isOpen_lt continuous_fst continuous_const).mem_nhds hlt) fun q hq ↦
          eq_zero_of_notMem_tsupport fun hm ↦ not_lt_of_ge (hp₀_min hm) hq
        have hfd : fderiv ℝ φ p = 0 :=
          ((hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq hev).fderiv
        rw [deriv_fst_eq_fderiv_ep h1 p, deriv_snd_eq_fderiv_ep h1 p, hfd]
        exact ⟨hev.eq_of_nhds, rfl, rfl⟩
    obtain ⟨t₁, ht₁_pos, ht₁_half, hvan_lo⟩ := hex_t1
    obtain ⟨T, M, hT, hlip_φ, hlip_dt, hlip_dx, hb_φ, hvan⟩ :=
      spacetimeTest_c2_bounds hφ.isSpacetimeTest
    have ht₁T : t₁ ≤ T := by linarith
    have h0T : 0 ≤ T := by linarith
    let dtφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ φ (s, p.2)) p.1
    let dxφ : ℝ × ℝ → ℝ := fun p ↦ deriv (fun y ↦ φ (p.1, y)) p.2
    let η_k : ℝ → ℝ := fun u ↦ |u - k| - k
    let q_k : ℝ → ℝ := fun u ↦ Real.sign (u - k) * (lwrFlux v u - lwrFlux v k) - lwrFlux v k
    obtain ⟨hK_bdd, hK_mem⟩ := (hasUniformBoundedInitialSupport_iff x K).mp hK
    obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : ℝ)
    let D₀ : ℝ := 2 * max R 0
    let C_vel : ℝ := 4 * vmax v + 2 * D₀ / t₁
    have htv_unif : ∀ (m : ℕ), ∀ t ∈ Icc t₁ T,
        discreteVelTotalVariation v (φ_seq m) (x (φ_seq m)) t ≤ C_vel := fun m t ht ↦ by
      have ht_pos : 0 < t := ht₁_pos.trans_le ht.1
      have hole := discreteVelTotalVariation_le_two_mul_vmax_add hv1 hv2 (hx _ (hφ_pos m)) ht_pos
      have hlast := hR (hK_mem (φ_seq m) (hφ_pos m) (Fin.last (φ_seq m)))
      have hzero := hR (hK_mem (φ_seq m) (hφ_pos m) 0)
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hlast hzero
      have hsp : x (φ_seq m) 0 (Fin.last (φ_seq m)) - x (φ_seq m) 0 0 ≤ D₀ := by
        dsimp only [D₀]; linarith [le_max_left R 0]
      have hdiv : 2 * (x (φ_seq m) 0 (Fin.last (φ_seq m)) - x (φ_seq m) 0 0) / t ≤
          2 * D₀ / t₁ := by
        have h1 : 2 * (x (φ_seq m) 0 (Fin.last (φ_seq m)) - x (φ_seq m) 0 0) / t ≤
            2 * D₀ / t := div_le_div_of_nonneg_right (by linarith) ht_pos.le
        have h2 : 2 * D₀ / t ≤ 2 * D₀ / t₁ :=
          div_le_div_of_nonneg_left (by dsimp only [D₀]; positivity) ht₁_pos ht.1
        exact h1.trans h2
      dsimp only [C_vel]; linarith [hv1.vmax_pos]
    let J_m : ℕ → ℝ := fun m ↦ ∫ p in Icc t₁ T ×ˢ (univ : Set ℝ),
      (η_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) * dtφ p +
        q_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) * dxφ p)
    let J_lim : ℝ := ∫ p in Icc t₁ T ×ˢ (univ : Set ℝ),
      (η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p)
    have hJm_lb : ∀ m : ℕ, -(((M : ℝ) / φ_seq m) * ((T - t₁) * C_vel)) ≤ J_m m := fun m ↦ by
      have hres := discrete_kruzkov_entropy_residual_le hv1 (hx (φ_seq m) (hφ_pos m)) hk hφ hT
        hlip_φ hlip_dt hlip_dx hb_φ hvan ht₁_pos.le ht₁T
      have ht1_zero : ∫ ξ : ℝ,
          η_k (eulerianDensity (φ_seq m) (x (φ_seq m)) t₁ ξ) * φ (t₁, ξ) = 0 := by
        have hφ_t1 : ∀ ξ : ℝ, φ (t₁, ξ) = 0 := fun ξ ↦ (hvan_lo (t₁, ξ) le_rfl).1
        simp_rw [hφ_t1, mul_zero, integral_zero]
      dsimp only at hres
      rw [ht1_zero, add_zero] at hres
      refine (neg_le_neg ?_).trans hres
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg M.coe_nonneg (Nat.cast_nonneg _))
      have htv_cont : ContinuousOn
          (fun t ↦ discreteVelTotalVariation v (φ_seq m) (x (φ_seq m)) t) (Icc t₁ T) :=
        (continuousOn_discreteVelTotalVariation hv1 (hx _ (hφ_pos m))).mono
          fun s hs ↦ ht₁_pos.le.trans hs.1
      exact (setIntegral_mono_on htv_cont.integrableOn_Icc
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
        (htv_unif m)).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (sub_nonneg.mpr ht₁T),
          smul_eq_mul])
    have hq_lip : LipschitzOnWith (L + Real.toNNReal (vmax v)) q_k (Icc 0 1) :=
      lipschitzOnWith_shiftedKruzkovFlux hv1 hk
    let box_t1 : Set (ℝ × ℝ) := Icc t₁ T ×ˢ Icc (-T) T
    let box_0 : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc (-T) T
    have hbox_t1_meas : MeasurableSet box_t1 := measurableSet_Icc.prod measurableSet_Icc
    have hbox_0_meas : MeasurableSet box_0 := measurableSet_Icc.prod measurableSet_Icc
    have hbox_0_comp : IsCompact box_0 := isCompact_Icc.prod isCompact_Icc
    have hbox_sub : box_t1 ⊆ box_0 := prod_mono (Icc_subset_Icc_left ht₁_pos.le) le_rfl
    have hbox_t1_eq : ∀ {F : ℝ × ℝ → ℝ}, (∀ p : ℝ × ℝ, T ≤ |p.2| → F p = 0) →
        (∫ p in Icc t₁ T ×ˢ (univ : Set ℝ), F p) = ∫ p in box_t1, F p :=
      fun {F} hF0 ↦ setIntegral_Icc_prod_univ_eq_box hF0
    have hJm_conv : Tendsto J_m atTop (𝓝 J_lim) := by
      let C_lip : ℝ := (M : ℝ) * (1 + ((L : ℝ) + vmax v))
      have hbox_l1 : Tendsto
          (fun m ↦ C_lip * (eLpNorm (fun p : ℝ × ℝ ↦
            eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2) 1
            (volume.restrict box_0)).toReal) atTop (𝓝 0) := by
        have he := (tendstoL1LocSpaceTime_iff _ _).mp hρ_l1loc T h0T (Icc (-T) T) isCompact_Icc
        have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
        simpa only [ENNReal.toReal_zero, mul_zero, Function.comp_def] using hr.const_mul C_lip
      refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
        squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hbox_l1
      obtain ⟨_, hi_η_m⟩ := integrableOn_eulerianDensity_comp_mul (hx (φ_seq m) (hφ_pos m))
        (((continuous_id.sub continuous_const).abs.sub continuous_const).continuousOn)
        hlip_dt.continuous ht₁_pos.le (fun p ↦ (hb_φ p).2.1) (fun p hp ↦ (hvan p hp).2.1)
      obtain ⟨_, hi_q_m⟩ := integrableOn_eulerianDensity_comp_mul (hx (φ_seq m) (hφ_pos m))
        hq_lip.continuousOn hlip_dx.continuous ht₁_pos.le
        (fun p ↦ (hb_φ p).2.2) (fun p hp ↦ (hvan p hp).2.2)
      have hi_lim_t1 : IntegrableOn
          (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p)
          box_t1 volume := by
        have hq_cl : Continuous (fun u : ℝ ↦ q_k (max 0 (min 1 u))) :=
          hq_lip.continuousOn.comp_continuous
            (continuous_const.max (continuous_const.min continuous_id))
            fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
        have hm_lim : Measurable
            (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p) := by
          have heq : (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p +
              q_k (ρ_lim p.1 p.2) * dxφ p) =
              fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p +
                q_k (max 0 (min 1 (ρ_lim p.1 p.2))) * dxφ p := by
            ext p
            have hb := hρ_bds p.1 p.2
            rw [min_eq_right hb.2, max_eq_right hb.1]
          rw [heq]
          exact (((continuous_id.sub continuous_const).abs.sub continuous_const).measurable.comp
            hρ_meas |>.mul hlip_dt.continuous.measurable).add
            ((hq_cl.measurable.comp hρ_meas).mul hlip_dx.continuous.measurable)
        refine Integrable.mono'
          (integrableOn_const (C := (1 + 3 * vmax v) * (M : ℝ))
            (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
          hm_lim.aestronglyMeasurable.restrict (Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs]
        have hb := hρ_bds p.1 p.2; have hvb := hv1.bounds hb; have hvk := hv1.bounds hk
        have h1_b : |η_k (ρ_lim p.1 p.2)| ≤ 1 := by
          dsimp only [η_k]
          rcases le_total (ρ_lim p.1 p.2) k with hle | hge
          · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
            exact abs_le.mpr ⟨by linarith [hb.2], by linarith [hb.1]⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
            exact abs_le.mpr ⟨by linarith [hb.1, hk.2], by linarith [hb.2, hk.1]⟩
        have h2_b : |q_k (ρ_lim p.1 p.2)| ≤ 3 * vmax v := by
          dsimp only [q_k]
          simp only [lwrFlux_apply]
          have hf1 : |ρ_lim p.1 p.2 * v (ρ_lim p.1 p.2)| ≤ vmax v := by
            rw [abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hvb.1]
            exact (mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2
          have hf2 : |k * v k| ≤ vmax v := by
            rw [abs_mul, abs_of_nonneg hk.1, abs_of_nonneg hvk.1]
            exact (mul_le_of_le_one_left hvk.1 hk.2).trans hvk.2
          have hs1 : |Real.sign (ρ_lim p.1 p.2 - k)| ≤ 1 := by
            rcases lt_trichotomy (ρ_lim p.1 p.2 - k) 0 with h1 | h2 | h3
            · rw [Real.sign_of_neg h1]; norm_num
            · rw [h2, Real.sign_zero]; norm_num
            · rw [Real.sign_of_pos h3]; norm_num
          have hp_le : |Real.sign (ρ_lim p.1 p.2 - k) *
              (ρ_lim p.1 p.2 * v (ρ_lim p.1 p.2) - k * v k)| ≤ 2 * vmax v := by
            rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans
              ((abs_sub _ _).trans (by linarith))
          exact (abs_sub _ _).trans (by linarith)
        have ha1 : |η_k (ρ_lim p.1 p.2) * dtφ p| ≤ 1 * (M : ℝ) := by
          rw [abs_mul]; exact mul_le_mul h1_b (hb_φ p).2.1 (abs_nonneg _) zero_le_one
        have ha2 : |q_k (ρ_lim p.1 p.2) * dxφ p| ≤ (3 * vmax v) * (M : ℝ) := by
          rw [abs_mul]
          exact mul_le_mul h2_b (hb_φ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
        exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
      have hi_m_box : IntegrableOn
          (fun p : ℝ × ℝ ↦ η_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) * dtφ p +
            q_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) * dxφ p)
          box_t1 volume :=
        (hi_η_m.add hi_q_m).mono_set (prod_mono le_rfl (subset_univ _))
      dsimp only [J_m, J_lim]
      rw [hbox_t1_eq fun p hp ↦ by
            have hv := hvan p (Or.inr hp)
            dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero],
          hbox_t1_eq fun p hp ↦ by
            have hv := hvan p (Or.inr hp)
            dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2, mul_zero, mul_zero, add_zero],
          ← integral_sub hi_m_box hi_lim_t1, Real.norm_eq_abs]
      have hm_box0 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2)
          (volume.restrict box_0) :=
        ((measurable_if_eulerianDensity hx (hφ_pos m)).sub hρ_meas).aestronglyMeasurable.restrict
          |>.congr ((ae_restrict_mem hbox_0_meas).mono fun p hp ↦ by
            dsimp only [Pi.sub_apply, Function.uncurry]; rw [ite_eq_left hp.1.1])
      have hint_box0 : IntegrableOn
          (fun p : ℝ × ℝ ↦ |eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2|)
          box_0 volume := by
        refine Integrable.mono' (integrableOn_const (C := 1) hbox_0_comp.measure_lt_top.ne)
          hm_box0.norm ?_
        filter_upwards [ae_restrict_mem hbox_0_meas] with p hp
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        have hb1 := eulerianDensity_mem_Icc (hφ_pos m)
          ((isInitialVehicleConfig_iff _ _).mpr ((hx (φ_seq m) (hφ_pos m)).gap_ge hp.1.1)) p.2
        have hb2 := hρ_bds p.1 p.2
        exact abs_sub_le_iff.mpr ⟨by linarith [hb1.2, hb2.1], by linarith [hb2.2, hb1.1]⟩
      rw [toReal_eLpNorm_one_eq_integral_abs_ep hm_box0 hint_box0, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans ((setIntegral_mono_on
        (hi_m_box.sub hi_lim_t1).abs
        ((hint_box0.mono_set hbox_sub).const_mul C_lip) hbox_t1_meas fun p hp ↦ ?_).trans
        (setIntegral_mono_set (hint_box0.const_mul C_lip)
          (Eventually.of_forall fun _ ↦
            mul_nonneg (by dsimp only [C_lip]; positivity [hv1.vmax_pos])
            (abs_nonneg _)) hbox_sub.eventuallySubset))
      have hb1 := eulerianDensity_mem_Icc (hφ_pos m)
        ((isInitialVehicleConfig_iff _ _).mpr
          ((hx (φ_seq m) (hφ_pos m)).gap_ge (ht₁_pos.le.trans hp.1.1))) p.2
      have hb2 := hρ_bds p.1 p.2
      have hqd := hq_lip.dist_le_mul _ hb1 _ hb2
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_add,
        Real.coe_toNNReal (vmax v) hv1.vmax_pos.le] at hqd
      have hηd : |η_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) - η_k (ρ_lim p.1 p.2)| ≤
          |eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2| := by
        dsimp only [η_k]
        rw [show (|eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - k| - k) -
            (|ρ_lim p.1 p.2 - k| - k) =
            |eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - k| - |ρ_lim p.1 p.2 - k| by ring]
        exact (abs_abs_sub_abs_le_abs_sub (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - k)
          (ρ_lim p.1 p.2 - k)).trans_eq (congrArg abs (sub_sub_sub_cancel_right _ _ _))
      dsimp only [Pi.sub_apply]
      rw [show (η_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) * dtφ p +
            q_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) * dxφ p) -
          (η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p) =
          (η_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) - η_k (ρ_lim p.1 p.2)) * dtφ p +
          (q_k (eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2) - q_k (ρ_lim p.1 p.2)) * dxφ p
          by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have hA := mul_le_mul hηd (hb_φ p).2.1 (abs_nonneg _) (abs_nonneg _)
      have hB := mul_le_mul hqd (hb_φ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
      dsimp only [C_lip]
      linarith [show |eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2| * (M : ℝ) +
          (((L : ℝ) + vmax v) *
            |eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2|) * (M : ℝ) =
          (M : ℝ) * (1 + ((L : ℝ) + vmax v)) *
            |eulerianDensity (φ_seq m) (x (φ_seq m)) p.1 p.2 - ρ_lim p.1 p.2| by ring]
    have hlb_lim : Tendsto
        (fun m : ℕ ↦ -(((M : ℝ) / φ_seq m) * ((T - t₁) * C_vel))) atTop (𝓝 0) := by
      have hd : Tendsto
          (fun m : ℕ ↦ ((M : ℝ) * ((T - t₁) * C_vel)) / (φ_seq m : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      simpa only [neg_zero] using (hd.congr fun m ↦ by ring).neg
    have hJ_lim_nonneg : 0 ≤ J_lim :=
      le_of_tendsto_of_tendsto hlb_lim hJm_conv (Eventually.of_forall hJm_lb)
    have hint_eq : (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|Function.uncurry ρ_lim p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux (lwrFlux v) k (Function.uncurry ρ_lim p) *
            deriv (fun y ↦ φ (p.1, y)) p.2)) = J_lim := by
      let rect : Set (ℝ × ℝ) := Icc (-T) T ×ˢ Icc (-T) T
      have hdom1 : Integrable (rect.indicator fun _ : ℝ × ℝ ↦ (M : ℝ)) volume :=
        (integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)
          |>.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
      have hdt_int : Integrable dtφ volume := hdom1.mono' hlip_dt.continuous.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ rect
          · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hb_φ p).2.1
          · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
              by_contra hno; push Not at hno
              exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
            rw [indicator_of_notMem hp]; dsimp only [dtφ]; rw [(hvan p hout).2.1, norm_zero])
      have hdx_int : Integrable dxφ volume := hdom1.mono' hlip_dx.continuous.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ by
          by_cases hp : p ∈ rect
          · rw [indicator_of_mem hp, Real.norm_eq_abs]; exact (hb_φ p).2.2
          · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
              by_contra hno; push Not at hno
              exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
            rw [indicator_of_notMem hp]; dsimp only [dxφ]; rw [(hvan p hout).2.2, norm_zero])
      have hkr_int : Integrable
          (fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
            TauCeti.PDE.kruzkovFlux (lwrFlux v) k (ρ_lim p.1 p.2) * dxφ p) volume := by
        let q_cl : ℝ → ℝ := fun u ↦ q_k (max 0 (min 1 u)) + lwrFlux v k
        have hq_cl_c : Continuous q_cl :=
          (hq_lip.continuousOn.comp_continuous
            (continuous_const.max (continuous_const.min continuous_id))
            fun _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩).add continuous_const
        have hm_kr : Measurable
            (fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
              TauCeti.PDE.kruzkovFlux (lwrFlux v) k (ρ_lim p.1 p.2) * dxφ p) := by
          have heq : (fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
              TauCeti.PDE.kruzkovFlux (lwrFlux v) k (ρ_lim p.1 p.2) * dxφ p) =
              fun p : ℝ × ℝ ↦ |ρ_lim p.1 p.2 - k| * dtφ p +
                q_cl (ρ_lim p.1 p.2) * dxφ p := by
            ext p
            have hb := hρ_bds p.1 p.2
            dsimp only [q_cl, q_k]
            rw [min_eq_right hb.2, max_eq_right hb.1, sub_add_cancel,
              TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
          rw [heq]
          exact (((continuous_id.sub continuous_const).abs.measurable.comp hρ_meas).mul
            hlip_dt.continuous.measurable).add
            ((hq_cl_c.measurable.comp hρ_meas).mul hlip_dx.continuous.measurable)
        refine (hdom1.const_mul (1 + 2 * vmax v)).mono' hm_kr.aestronglyMeasurable
          (Eventually.of_forall fun p ↦ ?_)
        by_cases hp : p ∈ rect
        · rw [indicator_of_mem hp, Real.norm_eq_abs,
            ← TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
          have hb := hρ_bds p.1 p.2; have hvb := hv1.bounds hb; have hvk := hv1.bounds hk
          have ha1 : |(|ρ_lim p.1 p.2 - k| * dtφ p)| ≤ 1 * (M : ℝ) := by
            rw [abs_mul, abs_abs]
            exact mul_le_mul (abs_sub_le_iff.mpr ⟨by linarith [hb.2, hk.1],
              by linarith [hk.2, hb.1]⟩) (hb_φ p).2.1 (abs_nonneg _) zero_le_one
          have ha2 : |Real.sign (ρ_lim p.1 p.2 - k) *
              (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) * dxφ p| ≤ (2 * vmax v) * (M : ℝ) := by
            rw [abs_mul, abs_mul]
            have hs1 : |Real.sign (ρ_lim p.1 p.2 - k)| ≤ 1 := by
              rcases lt_trichotomy (ρ_lim p.1 p.2 - k) 0 with h1 | h2 | h3
              · rw [Real.sign_of_neg h1]; norm_num
              · rw [h2, Real.sign_zero]; norm_num
              · rw [Real.sign_of_pos h3]; norm_num
            have hf12 : |lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k| ≤ 2 * vmax v := by
              rw [lwrFlux_apply, lwrFlux_apply]
              exact (abs_sub _ _).trans (by
                rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hvb.1,
                  abs_of_nonneg hk.1, abs_of_nonneg hvk.1]
                linarith [(mul_le_of_le_one_left hvb.1 hb.2).trans hvb.2,
                  (mul_le_of_le_one_left hvk.1 hk.2).trans hvk.2])
            exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hs1).trans hf12)
              (hb_φ p).2.2 (abs_nonneg _) (by positivity [hv1.vmax_pos])
          exact (abs_add_le _ _).trans ((add_le_add ha1 ha2).trans_eq (by ring))
        · have hout : T ≤ |p.1| ∨ T ≤ |p.2| := by
            by_contra hno; push Not at hno
            exact hp ⟨abs_le.mp hno.1.le, abs_le.mp hno.2.le⟩
          have hv := hvan p hout
          dsimp only [dtφ, dxφ]; rw [indicator_of_notMem hp, hv.2.1, hv.2.2]; simp
      dsimp only [J_lim, Function.uncurry]
      rw [← setIntegral_Ioi_prod_eq_Icc_prod_of_vanish ht₁_pos.le
        (fun p _ hp1 ↦ by
          have hv := hvan_lo p hp1
          dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2]; ring)
        (fun p hp ↦ by
          have hv := hvan p (Or.inl (hp.le.trans (le_abs_self p.1)))
          dsimp only [dtφ, dxφ]; rw [hv.2.1, hv.2.2]; ring)]
      have hfn_eq :
          (fun p : ℝ × ℝ ↦ η_k (ρ_lim p.1 p.2) * dtφ p + q_k (ρ_lim p.1 p.2) * dxφ p) =
          fun p ↦ (|ρ_lim p.1 p.2 - k| * dtφ p +
            TauCeti.PDE.kruzkovFlux (lwrFlux v) k (ρ_lim p.1 p.2) * dxφ p) -
            (k * dtφ p + lwrFlux v k * dxφ p) := funext fun p ↦ by
        dsimp only [η_k, q_k]; rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]; ring
      have hdtk_i : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := (hdt_int.const_mul k).integrableOn
      have hdxk_i : IntegrableOn (fun p : ℝ × ℝ ↦ lwrFlux v k * dxφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := (hdx_int.const_mul (lwrFlux v k)).integrableOn
      have hsum_i : IntegrableOn (fun p : ℝ × ℝ ↦ k * dtφ p + lwrFlux v k * dxφ p)
          (Ioi (0 : ℝ) ×ˢ univ) volume := hdtk_i.add hdxk_i
      rw [hfn_eq, integral_sub hkr_int.integrableOn hsum_i,
        integral_add hdtk_i hdxk_i, integral_const_mul, integral_const_mul]
      dsimp only [dtφ, dxφ]
      rw [hφ.isSpacetimeTest.setIntegral_deriv_t, hφ.isSpacetimeTest.setIntegral_deriv_x]
      simp_rw [hφ0, integral_zero, neg_zero, mul_zero, add_zero, sub_zero]
    rw [hint_eq]; exact hJ_lim_nonneg
  · have heq0 := kruzkov_boundary_eq_zero_of_notMem_Icc hv1 hbar_lp hbar_mem hρ_meas hρ_bds
      hweak hk hφ.isSpacetimeTest
    simp_rw [hφ0, mul_zero, integral_zero, add_zero] at heq0
    have hcongr : (∫ p in Ioi (0 : ℝ) ×ˢ univ,
        (|Function.uncurry ρ_lim p - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
          TauCeti.PDE.kruzkovFlux (lwrFlux v) k (Function.uncurry ρ_lim p) *
            deriv (fun y ↦ φ (p.1, y)) p.2)) =
        ∫ p in Ioi (0 : ℝ) ×ˢ univ,
          (|ρ_lim p.1 p.2 - k| * deriv (fun s ↦ φ (s, p.2)) p.1 +
            Real.sign (ρ_lim p.1 p.2 - k) * (lwrFlux v (ρ_lim p.1 p.2) - lwrFlux v k) *
              deriv (fun y ↦ φ (p.1, y)) p.2) := by
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only [Function.uncurry]
      rw [TauCeti.PDE.real_sign_mul_sub_eq_kruzkovFlux]
    rw [hcongr, heq0]

end Papers.arxiv_2403_11526
