module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Ashrafyan, Diogo Gomes, "A
   Fully-discrete Semi-Lagrangian scheme for a price formation MFG model", arXiv:2403.02785 (v2),
   https://arxiv.org/abs/2403.02785. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_02785.AnalyticalBenchmarks
public import Papers.arxiv_2403_02785.Monotonicity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Smooth Weak-to-Classical Recovery for Continuous Minty Weak MFG Solutions

Formalizes Section 7 (`\label{monotonicity}`, lines 1116–1131) of `arXiv:2403.02785v2` under
standard Lean axioms: directional linearization of the Minty variational inequality as `ε → 0⁺`,
pointwise recovery of the Fokker–Planck and balance equations on `[0, T]` and of the
Hamilton–Jacobi equation on `{m > 0}`, sharpness outside `{m > 0}`, and a non-degenerate witness.

## Main declarations & source correspondence

* Section `\label{monotonicity}`, lines 1116–1131: `linearized_continuousWeakPairing_nonneg`,
  `continuousFPResidual_eq_zero_of_smooth_weak`, `continuousBalResidual_eq_zero_of_smooth_weak`,
  `continuousHJResidual_eq_zero_of_smooth_weak_of_pos`,
  `classical_on_pos_of_isContinuousWeakMFGSolution`,
  `exists_smooth_weak_hjResidual_ne_zero_outside_support`,
  `exists_nondegenerate_continuousWeakMFGSolution`. Source discrepancies: None in this module.
-/

public section

namespace Papers.arxiv_2403_02785

open MeasureTheory
open scoped ENNReal

/-! ### Section 1: Measure-Density and Parameterized Residual Continuity Helpers -/

private lemma lt_abs_of_notMem_Ioc {B x : ℝ} (hB : 0 ≤ B) (hx : x ∉ Set.Ioc (-B - 1) (B + 1)) :
    B < |x| := by
  simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx; rcases hx with hle | hgt
  · rw [abs_of_neg (by linarith)]; linarith
  · exact (by linarith : B < x).trans_le (le_abs_self x)
private theorem integral_real_eq_intervalIntegral_of_support {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ}
    (hf_supp : ∀ x : ℝ, B < |x| → f x = 0) : (∫ x : ℝ, f x) = ∫ x in (-B - 1)..(B + 1), f x := by
  rw [intervalIntegral.integral_of_le (by linarith)]; exact
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hf_supp x (lt_abs_of_notMem_Ioc hB hx)).symm
private lemma integrable_of_support {B : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hsupp : ∀ x, B < |x| → f x = 0) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.intro (K := Set.Icc (-B) B) isCompact_Icc
    fun x hx ↦ hsupp x (not_le.mp fun hle ↦ hx (abs_le.mp hle)))
private theorem continuousFPResidual_eq_zero_of_gt {H : ℝ → ℝ → ℝ} {R : ℝ} {m u : ℝ → ℝ → ℝ}
    {ϖ : ℝ → ℝ} (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0) (t x : ℝ) (hx : R < |x|) :
    continuousFPResidual H m u ϖ x t = 0 := by
  rw [continuousFPResidual_apply]; have hfx : Filter.EventuallyEq (nhds x)
      (fun y ↦ deriv (H y) (ϖ t + deriv (fun z ↦ u z t) y) * m y t) (fun _ ↦ 0) := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hx] with y hy
    rw [hm_supp t y hy, mul_zero]
  rw [show (fun s ↦ m x s) = fun _ ↦ 0 from funext fun s ↦ hm_supp s x hx, deriv_const,
    hfx.deriv_eq, deriv_const, sub_self]

private theorem integral_spacetimeDensityMeasure_eq {T R : ℝ} {m : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hR : 0 < R) (hm_cont : Continuous (Function.uncurry m))
    (hm_nn : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, 0 ≤ m x t) (hm_supp : ∀ t x : ℝ, R < |x| → m x t = 0)
    {g : ℝ × ℝ → ℝ} (hg_cont : Continuous g) : (∫ z : ℝ × ℝ, g z ∂spacetimeDensityMeasure T m) =
      ∫ t in (0 : ℝ)..T, ∫ x : ℝ, g (x, t) * m x t := by
  rw [spacetimeDensityMeasure_def]; let K : Set (ℝ × ℝ) := Set.Ioc (-R - 1) (R + 1) ×ˢ Set.Ioc 0 T
  have hae_nn : ∀ᵐ z ∂volume.restrict (Set.univ ×ˢ Set.Ioc 0 T), 0 ≤ m z.1 z.2 :=
    (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)).mpr
      (Filter.Eventually.of_forall fun z hz ↦ hm_nn z.2 (Set.Ioc_subset_Icc_self hz.2) z.1)
  have hmeas_m : Measurable (fun z : ℝ × ℝ ↦ ENNReal.ofReal (m z.1 z.2)) :=
    (ENNReal.continuous_ofReal.comp hm_cont).measurable
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_m.aemeasurable
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    integral_congr_ae (hae_nn.mono fun z hz ↦ by
      rw [ENNReal.toReal_ofReal hz, smul_eq_mul, mul_comm]),
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero (t := Set.univ ×ˢ Set.Ioc 0 T) (s := K)
      (MeasurableSet.univ.prod measurableSet_Ioc).nullMeasurableSet
      (Set.prod_mono (Set.subset_univ _) le_rfl) (Filter.Eventually.of_forall fun z ⟨hu, hnK⟩ ↦ by
        rw [hm_supp z.2 z.1 (lt_abs_of_notMem_Ioc hR.le fun hx ↦ hnK ⟨hx, hu.2⟩), mul_zero])]
  have hint_K : IntegrableOn (fun z : ℝ × ℝ ↦ g z * m z.1 z.2) K volume :=
    ((hg_cont.mul hm_cont).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hint_K ⊢; rw [setIntegral_prod _ hint_K]
  simp_rw [← intervalIntegral.integral_of_le hT.le,
    ← intervalIntegral.integral_of_le (by linarith : -R - 1 ≤ R + 1)]
  have hc : Continuous (Function.uncurry fun x t : ℝ ↦ g (x, t) * m x t) :=
    (hg_cont.comp (continuous_fst.prodMk continuous_snd)).mul hm_cont
  rw [intervalIntegral_intervalIntegral_swap ((hc.continuousOn.integrableOn_compact
    (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))]
  exact intervalIntegral.integral_congr fun t _ ↦ (integral_real_eq_intervalIntegral_of_support
    hR.le fun x hx ↦ by rw [hm_supp t x hx, mul_zero]).symm

private abbrev linPert (w dw : ℝ → ℝ → ℝ) (q : ℝ × (ℝ × ℝ)) : ℝ :=
  w q.2.1 q.2.2 + q.1 * dw q.2.1 q.2.2
private lemma contDiff_linPert {w dw : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w))
    (hdw : ContDiff ℝ 2 (Function.uncurry dw)) : ContDiff ℝ 2 (linPert w dw) :=
  (hw.comp contDiff_snd).add (contDiff_fst.mul (hdw.comp contDiff_snd))
private lemma contDiff_fderiv_linPert {w dw : ℝ → ℝ → ℝ} (hw : ContDiff ℝ 2 (Function.uncurry w))
    (hdw : ContDiff ℝ 2 (Function.uncurry dw)) (v : ℝ × (ℝ × ℝ)) :
    ContDiff ℝ 1 (fun q ↦ fderiv ℝ (linPert w dw) q v) :=
  ((contDiff_linPert hw hdw).fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
private theorem deriv_param_x_eq_fderiv {G : ℝ × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (ε x t : ℝ) :
    deriv (fun y ↦ G (ε, (y, t))) x = fderiv ℝ G (ε, (x, t)) (0, (1, 0)) :=
  ((hG.differentiable (by decide) (ε, (x, t))).hasFDerivAt.comp_hasDerivAt x (HasDerivAt.prodMk
    (hasDerivAt_const x ε) (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x t)))).deriv
private theorem deriv_param_t_eq_fderiv {G : ℝ × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ 1 G) (ε x t : ℝ) :
    deriv (fun s ↦ G (ε, (x, s))) t = fderiv ℝ G (ε, (x, t)) (0, (0, 1)) :=
  ((hG.differentiable (by decide) (ε, (x, t))).hasFDerivAt.comp_hasDerivAt t (HasDerivAt.prodMk
    (hasDerivAt_const t ε) (HasDerivAt.prodMk (hasDerivAt_const t x) (hasDerivAt_id t)))).deriv
private theorem continuous_param_intervalIntegral {α : Type*} [SeminormedAddCommGroup α]
    [ProperSpace α] {F : α → ℝ → ℝ} {a b : ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous (fun p : α ↦ ∫ x in a..b, F p x) := by
  rw [continuous_iff_continuousAt]; intro p₀
  obtain ⟨M, hM⟩ := ((isCompact_closedBall p₀ 1).prod
    isCompact_uIcc).exists_bound_of_continuousOn hF.continuousOn
  refine intervalIntegral.continuousAt_of_dominated_interval (x₀ := p₀) (bound := fun _ ↦ M)
    (Filter.Eventually.of_forall fun p ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) ?_
    intervalIntegrable_const (Filter.Eventually.of_forall fun x _ ↦
      (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)
  filter_upwards [Metric.closedBall_mem_nhds p₀ zero_lt_one] with p hp
  exact Filter.Eventually.of_forall fun x hx ↦ hM (p, x) ⟨hp, Set.uIoc_subset_uIcc hx⟩
private lemma continuous_param_space_integral {α : Type*} [SeminormedAddCommGroup α]
    [ProperSpace α] {B : ℝ} (hB : 0 ≤ B) {G : α → ℝ → ℝ} (hG : Continuous (Function.uncurry G))
    (hsupp : ∀ p x, B < |x| → G p x = 0) : Continuous (fun p : α ↦ ∫ x : ℝ, G p x) := by
  rw [show (fun p : α ↦ ∫ x : ℝ, G p x) = fun p ↦ ∫ x in (-B - 1)..(B + 1), G p x from
    funext fun p ↦ integral_real_eq_intervalIntegral_of_support hB (hsupp p)]
  exact continuous_param_intervalIntegral hG

section SmoothRecovery
variable {l₀ V Q mBar uBar : ℝ → ℝ} {H : ℝ → ℝ → ℝ} {κ θ C_H T R : ℝ}
  {m u dm du : ℝ → ℝ → ℝ} {ϖ dϖ : ℝ → ℝ}

private theorem continuous_param_hj (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hV_c1 : ContDiff ℝ 1 V)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hdu : ContDiff ℝ 2 (Function.uncurry du))
    (hϖ : ContDiff ℝ 1 ϖ) (hdϖ : ContDiff ℝ 1 dϖ) : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      continuousHJResidual H (fun x t ↦ u x t + q.1 * du x t) (fun t ↦ ϖ t + q.1 * dϖ t)
        q.2.1 q.2.2) := by
  have hU1 := (contDiff_linPert hu hdu).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)
  suffices h : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ fderiv ℝ (linPert u du) q (0, (0, 1)) -
      (H 0 (ϖ q.2.2 + q.1 * dϖ q.2.2 + fderiv ℝ (linPert u du) q (0, (1, 0))) - V q.2.1 + V 0)) by
    convert h using 1; ext q; rw [continuousHJResidual_apply,
      deriv_param_t_eq_fderiv hU1 q.1 q.2.1 q.2.2, deriv_param_x_eq_fderiv hU1 q.1 q.2.1 q.2.2,
      hLeg.2.2 q.2.1 _, hLeg.2.2 0 _, hLeg.1.legendreHamiltonian_eq V q.2.1 _,
      hLeg.1.legendreHamiltonian_eq V 0 _]; ring
  exact (contDiff_fderiv_linPert hu hdu (0, (0, 1))).continuous.sub
    ((((hH.2.2.1 0).continuous.comp (((hϖ.continuous.comp (continuous_snd.comp continuous_snd)).add
      (continuous_fst.mul (hdϖ.continuous.comp (continuous_snd.comp continuous_snd)))).add
      (contDiff_fderiv_linPert hu hdu (0, (1, 0))).continuous)).sub
      (hV_c1.continuous.comp (continuous_fst.comp continuous_snd))).add continuous_const)
private theorem contDiff_param_flux (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hm : ContDiff ℝ 2 (Function.uncurry m))
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hdm : ContDiff ℝ 2 (Function.uncurry dm))
    (hdu : ContDiff ℝ 2 (Function.uncurry du)) (hϖ : ContDiff ℝ 1 ϖ) (hdϖ : ContDiff ℝ 1 dϖ) :
    ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ deriv (H q.2.1)
      (ϖ q.2.2 + q.1 * dϖ q.2.2 + deriv (fun z ↦ u z q.2.2 + q.1 * du z q.2.2) q.2.1) *
      linPert m dm q) := by
  have hU1 := (contDiff_linPert hu hdu).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)
  have hdp : ContDiff ℝ 1 (deriv (H 0)) := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp
    ((hH.2.2.1 0).of_le (by norm_cast))).2.2.of_le (by norm_cast)
  suffices h : ContDiff ℝ 1 (fun q : ℝ × (ℝ × ℝ) ↦ deriv (H 0)
      (ϖ q.2.2 + q.1 * dϖ q.2.2 + fderiv ℝ (linPert u du) q (0, (1, 0))) * linPert m dm q) by
    convert h using 1; ext q
    rw [hLeg.deriv_p_indep_x q.2.1 0, deriv_param_x_eq_fderiv hU1 q.1 q.2.1 q.2.2]
  exact (hdp.comp (((hϖ.comp (contDiff_snd.comp contDiff_snd)).add
    (contDiff_fst.mul (hdϖ.comp (contDiff_snd.comp contDiff_snd)))).add
    (contDiff_fderiv_linPert hu hdu (0, (1, 0))))).mul
    ((contDiff_linPert hm hdm).of_le (by norm_cast))
private theorem continuous_param_fp (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hm : ContDiff ℝ 2 (Function.uncurry m))
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hdm : ContDiff ℝ 2 (Function.uncurry dm))
    (hdu : ContDiff ℝ 2 (Function.uncurry du)) (hϖ : ContDiff ℝ 1 ϖ) (hdϖ : ContDiff ℝ 1 dϖ) :
    Continuous (fun q : ℝ × (ℝ × ℝ) ↦ continuousFPResidual H (fun x t ↦ m x t + q.1 * dm x t)
      (fun x t ↦ u x t + q.1 * du x t) (fun t ↦ ϖ t + q.1 * dϖ t) q.2.1 q.2.2) := by
  let Flux3 : ℝ × (ℝ × ℝ) → ℝ := fun q ↦ deriv (H q.2.1)
    (ϖ q.2.2 + q.1 * dϖ q.2.2 + deriv (fun z ↦ u z q.2.2 + q.1 * du z q.2.2) q.2.1) *
    linPert m dm q
  have hM1 := (contDiff_linPert hm hdm).of_le (by norm_cast : (1 : WithTop ℕ∞) ≤ 2)
  have hFl3 : ContDiff ℝ 1 Flux3 := contDiff_param_flux hLeg hH hm hu hdm hdu hϖ hdϖ
  suffices h : Continuous (fun q : ℝ × (ℝ × ℝ) ↦
      fderiv ℝ (linPert m dm) q (0, (0, 1)) - fderiv ℝ Flux3 q (0, (1, 0))) by
    convert h using 1; ext q; rw [continuousFPResidual_apply,
      deriv_param_t_eq_fderiv hM1 q.1 q.2.1 q.2.2, ← deriv_param_x_eq_fderiv hFl3 q.1 q.2.1 q.2.2]
  exact (contDiff_fderiv_linPert hm hdm (0, (0, 1))).continuous.sub
    ((hFl3.continuous_fderiv (by decide)).clm_apply continuous_const)
private theorem continuous_hjResidual (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hV_c1 : ContDiff ℝ 1 V)
    (hu : ContDiff ℝ 2 (Function.uncurry u)) (hϖ : ContDiff ℝ 1 ϖ) :
    Continuous (fun z : ℝ × ℝ ↦ continuousHJResidual H u ϖ z.1 z.2) := by
  convert (continuous_param_hj hLeg hH hV_c1 hu (du := fun _ _ ↦ 0) contDiff_const hϖ
    (dϖ := fun _ ↦ 0) contDiff_const).comp
    ((continuous_const (y := (0 : ℝ))).prodMk continuous_id) using 1
  ext z; simp only [Function.comp_apply, zero_mul, add_zero, id_eq]

/-! ### Section 2: Linearized Minty Variational Inequality (`ε → 0⁺`) -/

/-- **Linearized Minty Variational Inequality**: for any smooth compactly supported Minty weak
solution `(m, u, ϖ)` and smooth compactly supported perturbation `(dm, du, dϖ)` with `dm(·, 0) = 0`,
`du(·, T) = 0`, and `m + ε dm ≥ 0` on `[0, T]` for `ε ∈ (0, ε₀)`, testing with `w + ε dw`, dividing
by `ε > 0`, and sending `ε → 0⁺` yields `0 ≤ ⟨𝒜[w], dw⟩`. -/
theorem linearized_continuousWeakPairing_nonneg (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hV_c1 : ContDiff ℝ 1 V)
    (hQ_int : IntervalIntegrable Q volume 0 T) (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hweak : IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ)
    (hdm_c2 : ContDiff ℝ 2 (Function.uncurry dm)) (hdu_c2 : ContDiff ℝ 2 (Function.uncurry du))
    (hdϖ_c1 : ContDiff ℝ 1 dϖ) (hdm_init : ∀ x : ℝ, dm x 0 = 0) (hdu_term : ∀ x : ℝ, du x T = 0)
    (hdm_supp : ∃ R_d > 0, ∀ t x : ℝ, R_d < |x| → dm x t = 0)
    (hdm_adm : ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      0 ≤ m x t + ε * dm x t) :
    0 ≤ (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H u ϖ x t * dm x t) +
        (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * du x t) +
        (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * dϖ t) := by
  obtain ⟨R_d, _, hdm_out⟩ := hdm_supp; obtain ⟨ε₀, hε₀, hadm⟩ := hdm_adm
  let B : ℝ := max R R_d; have hB : 0 < B := lt_of_lt_of_le hw.2.1 (le_max_left R R_d)
  have hm_B : ∀ t x, B < |x| → m x t = 0 := fun t x hx ↦
    hw.2.2.2.2.2.2.2.2 t x ((le_max_left R R_d).trans_lt hx)
  have hdm_B : ∀ t x, B < |x| → dm x t = 0 := fun t x hx ↦
    hdm_out t x ((le_max_right R R_d).trans_lt hx)
  let mE : ℝ → ℝ → ℝ → ℝ := fun ε x t ↦ m x t + ε * dm x t
  let uE : ℝ → ℝ → ℝ → ℝ := fun ε x t ↦ u x t + ε * du x t
  let ϖE : ℝ → ℝ → ℝ := fun ε t ↦ ϖ t + ε * dϖ t
  have hmE_B : ∀ ε t x, B < |x| → mE ε x t = 0 := fun ε t x hx ↦ by
    dsimp only [mE]; rw [hm_B t x hx, hdm_B t x hx]; ring
  have hmE_c2 : ∀ ε, ContDiff ℝ 2 (Function.uncurry (mE ε)) := fun _ ↦
    hw.2.2.1.add (contDiff_const.mul hdm_c2)
  have huE_c2 : ∀ ε, ContDiff ℝ 2 (Function.uncurry (uE ε)) := fun _ ↦
    hw.2.2.2.1.add (contDiff_const.mul hdu_c2)
  have hϖE_c1 : ∀ ε, ContDiff ℝ 1 (ϖE ε) := fun _ ↦ hw.2.2.2.2.1.add (contDiff_const.mul hdϖ_c1)
  let F : ℝ → ℝ := fun ε ↦
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousHJResidual H (uE ε) (ϖE ε) x t * dm x t) +
    (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H (mE ε) (uE ε) (ϖE ε) x t * du x t) +
    (∫ t in (0 : ℝ)..T, continuousBalResidual H Q (mE ε) (uE ε) (ϖE ε) t * dϖ t)
  suffices h0 : 0 ≤ F 0 by
    dsimp only [F] at h0; rwa [show mE 0 = m by ext; simp [mE], show uE 0 = u by ext; simp [uE],
      show ϖE 0 = ϖ by ext; simp [ϖE]] at h0
  have hF_nonneg : ∀ ε ∈ Set.Ioo 0 ε₀, 0 ≤ F ε := fun ε hε ↦ by
    have hwE : IsSmoothCompactTestTriple mBar uBar T B (mE ε) (uE ε) (ϖE ε) :=
      ⟨hw.1, hB, hmE_c2 ε, huE_c2 ε, hϖE_c1 ε,
        fun x ↦ by dsimp only [mE]; rw [hw.2.2.2.2.2.1 x, hdm_init x, mul_zero, add_zero],
        fun x ↦ by dsimp only [uE]; rw [hw.2.2.2.2.2.2.1 x, hdu_term x, mul_zero, add_zero],
        hadm ε hε, hmE_B ε⟩
    have hpair_nn := hweak.2.2.2.2.2.2.2.2 B (mE ε) (uE ε) (ϖE ε) hwE
    have hc_hjE := continuous_hjResidual hLeg hH hV_c1 (huE_c2 ε) (hϖE_c1 ε)
    rw [continuousWeakPairing_def, integral_spacetimeDensityMeasure_eq hw.1 hB hw.2.2.1.continuous
      hw.2.2.2.2.2.2.2.1 hm_B hc_hjE] at hpair_nn; dsimp only at hpair_nn
    have hij : ∀ (w : ℝ → ℝ → ℝ), ContDiff ℝ 2 (Function.uncurry w) →
        (∀ t x, B < |x| → w x t = 0) →
        (∀ t, Integrable (fun x ↦ continuousHJResidual H (uE ε) (ϖE ε) x t * w x t)) ∧
        IntervalIntegrable (fun t ↦ ∫ x : ℝ, continuousHJResidual H (uE ε) (ϖE ε) x t * w x t)
          volume 0 T := fun w hwc hwb ↦
      ⟨fun t ↦ integrable_of_support ((hc_hjE.comp (continuous_id.prodMk continuous_const)).mul
          (hwc.continuous.comp (continuous_id.prodMk continuous_const))) fun x hx ↦ by
            rw [hwb t x hx, mul_zero], (continuous_param_space_integral hB.le
          (G := fun t x ↦ continuousHJResidual H (uE ε) (ϖE ε) x t * w x t)
          ((hc_hjE.comp continuous_swap).mul (hwc.continuous.comp continuous_swap))
          fun t x hx ↦ by rw [hwb t x hx, mul_zero]).intervalIntegrable 0 T⟩
    suffices hεF : 0 ≤ ε * F ε from nonneg_of_mul_nonneg_right hεF hε.1
    convert hpair_nn using 1; dsimp only [F]; rw [mul_add, mul_add]
    congr 1
    · congr 1
      · rw [← intervalIntegral.integral_sub (hij (mE ε) (hmE_c2 ε) (hmE_B ε)).2
          (hij m hw.2.2.1 hm_B).2, ← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).symm
        rw [← integral_sub ((hij (mE ε) (hmE_c2 ε) (hmE_B ε)).1 t) ((hij m hw.2.2.1 hm_B).1 t),
          ← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by dsimp only [mE]; ring)
      · rw [← intervalIntegral.integral_const_mul]
        refine (intervalIntegral.integral_congr fun t _ ↦ ?_).symm
        simp_rw [show ∀ x, continuousFPResidual H (mE ε) (uE ε) (ϖE ε) x t * (uE ε x t - u x t) =
          ε * (continuousFPResidual H (mE ε) (uE ε) (ϖE ε) x t * du x t) from fun _ ↦ by
            dsimp only [uE]; ring, integral_const_mul]
    · rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [ϖE]; ring).symm
  have hF_cont : Continuous F := by
    have hxt : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2)) :=
      continuous_snd.prodMk (continuous_snd.comp continuous_fst)
    have hsw : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, (q.2, q.1.2))) :=
      (continuous_fst.comp continuous_fst).prodMk hxt
    have hHJ3 := continuous_param_hj hLeg hH hV_c1 hw.2.2.2.1 hdu_c2 hw.2.2.2.2.1 hdϖ_c1
    have hFP3 := continuous_param_fp hLeg hH hw.2.2.1 hw.2.2.2.1 hdm_c2 hdu_c2 hw.2.2.2.2.1 hdϖ_c1
    have hFl3 := (contDiff_param_flux hLeg hH hw.2.2.1 hw.2.2.2.1 hdm_c2 hdu_c2 hw.2.2.2.2.1
      hdϖ_c1).continuous
    have hc1 := continuous_param_intervalIntegral (a := 0) (b := T)
      (F := fun ε t ↦ ∫ x : ℝ, continuousHJResidual H (uE ε) (ϖE ε) x t * dm x t)
      (continuous_param_space_integral hB.le
        (G := fun (p : ℝ × ℝ) x ↦ continuousHJResidual H (uE p.1) (ϖE p.1) x p.2 * dm x p.2)
        ((hHJ3.comp hsw).mul (hdm_c2.continuous.comp hxt))
        fun p x hx ↦ by rw [hdm_B p.2 x hx, mul_zero])
    have hc2 := continuous_param_intervalIntegral (a := 0) (b := T)
      (F := fun ε t ↦ ∫ x : ℝ, continuousFPResidual H (mE ε) (uE ε) (ϖE ε) x t * du x t)
      (continuous_param_space_integral hB.le (G := fun (p : ℝ × ℝ) x ↦
          continuousFPResidual H (mE p.1) (uE p.1) (ϖE p.1) x p.2 * du x p.2)
        ((hFP3.comp hsw).mul (hdu_c2.continuous.comp hxt))
        fun p x hx ↦ by rw [continuousFPResidual_eq_zero_of_gt (hmE_B p.1) p.2 x hx, zero_mul])
    let fl2 : ℝ → ℝ → ℝ := fun ε t ↦
      (∫ x : ℝ, deriv (H x) (ϖE ε t + deriv (fun z ↦ uE ε z t) x) * mE ε x t) * dϖ t
    have hfl2 : Continuous (Function.uncurry fl2) := (continuous_param_space_integral hB.le
      (G := fun (p : ℝ × ℝ) x ↦
        deriv (H x) (ϖE p.1 p.2 + deriv (fun z ↦ uE p.1 z p.2) x) * mE p.1 x p.2)
      (hFl3.comp hsw) fun p x hx ↦ by rw [hmE_B p.1 p.2 x hx, mul_zero]).mul
      (hdϖ_c1.continuous.comp continuous_snd)
    have hc3 : Continuous (fun ε : ℝ ↦
        ∫ t in (0 : ℝ)..T, continuousBalResidual H Q (mE ε) (uE ε) (ϖE ε) t * dϖ t) := by
      suffices h : Continuous (fun ε : ℝ ↦
          (∫ t in (0 : ℝ)..T, fl2 ε t) + ∫ t in (0 : ℝ)..T, Q t * dϖ t) by
        convert h using 1; ext ε
        have hfl_int : IntervalIntegrable (fun t ↦ fl2 ε t) volume 0 T :=
          (hfl2.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T
        rw [show (fun t ↦ continuousBalResidual H Q (mE ε) (uE ε) (ϖE ε) t * dϖ t) =
            fun t ↦ fl2 ε t + Q t * dϖ t from funext fun t ↦ by
              dsimp only [fl2]; rw [continuousBalResidual_apply]; ring,
          intervalIntegral.integral_add hfl_int
            (hQ_int.mul_continuousOn hdϖ_c1.continuous.continuousOn)]
      exact (continuous_param_intervalIntegral (a := 0) (b := T) (F := fl2) hfl2).add
        continuous_const
    exact (hc1.add hc2).add hc3
  by_contra hlt; push Not at hlt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
    (hF_cont.continuousAt.eventually (Iio_mem_nhds hlt))
  let ε₁ : ℝ := min (ε₀ / 2) (δ / 2); have hε₁ : 0 < ε₁ := lt_min (half_pos hε₀) (half_pos hδ_pos)
  linarith [hF_nonneg ε₁ ⟨hε₁, (min_le_left _ _).trans_lt (half_lt_self hε₀)⟩,
    show F ε₁ < 0 from hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hε₁]; exact
      (min_le_right _ _).trans_lt (half_lt_self hδ_pos))]

/-! ### Section 3: Compactly Supported $C^2$ Bump Calculus and Classical Recovery on `{m > 0}` -/

private noncomputable abbrev scaledBump (c δ y : ℝ) : ℝ := bumpDensity ((y - c) / δ)
private lemma contDiff_two_scaledBump (c δ : ℝ) : ContDiff ℝ 2 (scaledBump c δ) :=
  contDiff_two_bumpDensity.comp ((contDiff_id.sub contDiff_const).div_const δ)
private lemma scaledBump_nonneg (c δ y : ℝ) : 0 ≤ scaledBump c δ y :=
  isCompactlySupportedProbDensity_bumpDensity.2.1 ((y - c) / δ)
private lemma scaledBump_le (c δ y : ℝ) : scaledBump c δ y ≤ 35 / 32 := by
  dsimp only [scaledBump]; rw [bumpDensity_apply]; split_ifs with hlt
  · linarith [show (1 - ((y - c) / δ) ^ 2) ^ 3 ≤ 1 from
      pow_le_one₀ (by nlinarith [abs_lt.mp hlt]) (by nlinarith [sq_nonneg ((y - c) / δ)])]
  · norm_num
private lemma scaledBump_eq_zero_of_le_abs {c δ y : ℝ} (hδ : 0 < δ) (hy : δ ≤ |y - c|) :
    scaledBump c δ y = 0 := by
  dsimp only [scaledBump]; rw [bumpDensity_apply]
  refine ite_eq_right_iff.mpr fun hlt ↦ absurd hlt ?_
  rw [abs_div, abs_of_pos hδ, not_lt]; exact (one_le_div hδ).mpr hy
private lemma support_mul_scaledBump (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (f : ℝ → ℝ) :
    Function.support (fun y ↦ f y * scaledBump c δ y) ⊆ Set.Ioc (c - δ) (c + δ) := fun y hy ↦ by
  have hlt : |y - c| < δ := by
    by_contra hge; exact Function.mem_support.mp hy
      (by rw [scaledBump_eq_zero_of_le_abs hδ (not_lt.mp hge)]; ring)
  rw [abs_lt] at hlt; exact ⟨by linarith, by linarith⟩
private lemma eq_zero_of_scaledBump_test {a b c r₀ : ℝ} {f : ℝ → ℝ} (hc : c ∈ Set.Ioo a b)
    (hr₀ : 0 < r₀) (hf : ContinuousOn f (Set.Icc a b))
    (htest : ∀ s : ℝ, |s| = 1 → ∀ δ > 0, δ < r₀ → a < c - δ → c + δ < b →
      0 ≤ ∫ y in a..b, f y * (s * scaledBump c δ y)) : f c = 0 := by
  by_contra hne; have hab : a < b := hc.1.trans hc.2; let s : ℝ := if 0 < f c then -1 else 1
  have hs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hsc : s * f c < 0 := by
    dsimp only [s]; split_ifs with hp <;> [linarith; linarith [lt_of_le_of_ne (not_lt.mp hp) hne]]
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
    (((continuousOn_const.mul hf).continuousAt (Icc_mem_nhds hc.1 hc.2)).eventually
      (Iio_mem_nhds (by linarith : s * f c < (s * f c) / 2)))
  let δ : ℝ := min (min ((c - a) / 2) ((b - c) / 2)) (min (r₀ / 2) (r / 2))
  have hδ : 0 < δ := lt_min (lt_min (by linarith [hc.1]) (by linarith [hc.2]))
    (lt_min (half_pos hr₀) (half_pos hr_pos))
  have hlo : a < c - δ := by linarith [hc.1, (min_le_left _ _ : δ ≤ _).trans (min_le_left _ _)]
  have hhi : c + δ < b := by linarith [hc.2, (min_le_left _ _ : δ ≤ _).trans (min_le_right _ _)]
  have hδ_r₀ : δ < r₀ :=
    ((min_le_right _ _ : δ ≤ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₀)
  have hδ_r : δ < r :=
    ((min_le_right _ _ : δ ≤ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_pos)
  have hint1 : IntervalIntegrable (fun y ↦ f y * (s * scaledBump c δ y)) volume a b :=
    (hf.mul (continuousOn_const.mul
      (contDiff_two_scaledBump c δ).continuous.continuousOn)).intervalIntegrable_of_Icc hab.le
  have hint2 : IntervalIntegrable (fun y ↦ ((s * f c) / 2) * scaledBump c δ y) volume a b :=
    ((contDiff_two_scaledBump c δ).continuous.const_mul _).intervalIntegrable a b
  have hle := intervalIntegral.integral_mono_on hab.le hint1 hint2 fun y _ ↦ by
    by_cases hin : |y - c| < δ
    · nlinarith [scaledBump_nonneg c δ y,
        show s * f y < (s * f c) / 2 from hr (by rw [Real.dist_eq]; exact hin.trans hδ_r)]
    · rw [scaledBump_eq_zero_of_le_abs hδ (not_lt.mp hin), mul_zero, mul_zero, mul_zero]
  rw [intervalIntegral.integral_const_mul] at hle
  have hpos : 0 < ∫ y in a..b, scaledBump c δ y :=
    intervalIntegral.integral_pos hab (contDiff_two_scaledBump c δ).continuous.continuousOn
      (fun y _ ↦ scaledBump_nonneg c δ y) ⟨c, Set.Ioo_subset_Icc_self hc, by
        dsimp only [scaledBump]; rw [sub_self, zero_div, bumpDensity_apply]; norm_num⟩
  nlinarith [htest s hs δ hδ hδ_r₀ hlo hhi]
private noncomputable abbrev spacetimeBump (x₀ t₀ δ₁ δ₂ x t : ℝ) : ℝ :=
  scaledBump x₀ δ₁ x * scaledBump t₀ δ₂ t
private lemma contDiff_two_spacetimeBump (x₀ t₀ δ₁ δ₂ : ℝ) :
    ContDiff ℝ 2 (Function.uncurry (spacetimeBump x₀ t₀ δ₁ δ₂)) :=
  ((contDiff_two_scaledBump x₀ δ₁).comp contDiff_fst).mul
    ((contDiff_two_scaledBump t₀ δ₂).comp contDiff_snd)
private lemma spacetimeBump_eq_zero_of_outside {x₀ t₀ δ₁ δ₂ x t : ℝ} (hδ₁ : 0 < δ₁)
    (hδ₂ : 0 < δ₂) (hout : ¬ (|x - x₀| < δ₁ ∧ |t - t₀| < δ₂)) :
    spacetimeBump x₀ t₀ δ₁ δ₂ x t = 0 := by
  dsimp only [spacetimeBump]; rw [not_and_or, not_lt, not_lt] at hout; rcases hout with hx | ht
  · rw [scaledBump_eq_zero_of_le_abs hδ₁ hx, zero_mul]
  · rw [scaledBump_eq_zero_of_le_abs hδ₂ ht, mul_zero]
private lemma eq_zero_of_spacetimeBump_test {T x₀ t₀ r₀ : ℝ} {g : ℝ → ℝ → ℝ}
    (ht₀ : t₀ ∈ Set.Ioo 0 T) (hr₀ : 0 < r₀) (hg_cont : Continuous (Function.uncurry g))
    (htest : ∀ s : ℝ, |s| = 1 → ∀ δ₁ > 0, δ₁ < r₀ → ∀ δ₂ > 0, δ₂ < r₀ → 0 < t₀ - δ₂ →
      t₀ + δ₂ < T → 0 ≤ ∫ t in (0 : ℝ)..T, ∫ x : ℝ, g x t * (s * spacetimeBump x₀ t₀ δ₁ δ₂ x t)) :
    g x₀ t₀ = 0 := by
  refine eq_zero_of_scaledBump_test (a := x₀ - r₀) (b := x₀ + r₀) (c := x₀) (f := fun x ↦ g x t₀)
    ⟨by linarith, by linarith⟩ hr₀
    (hg_cont.comp (continuous_id.prodMk (continuous_const (y := t₀)))).continuousOn
    fun s₁ hs₁ δ₁ hδ₁ hδ₁_r hlo_x hhi_x ↦ ?_
  let G : ℝ → ℝ := fun t ↦ ∫ x : ℝ, g x t * (s₁ * scaledBump x₀ δ₁ x)
  have hG_cont : Continuous G := continuous_param_space_integral (B := |x₀| + δ₁) (by positivity)
    (G := fun t x ↦ g x t * (s₁ * scaledBump x₀ δ₁ x)) ((hg_cont.comp continuous_swap).mul
      (continuous_const.mul ((contDiff_two_scaledBump x₀ δ₁).continuous.comp continuous_snd)))
    fun t x hx ↦ by
      rw [scaledBump_eq_zero_of_le_abs hδ₁ (by linarith [abs_sub_abs_le_abs_sub x x₀])]; ring
  have hG0 : G t₀ = 0 := eq_zero_of_scaledBump_test ht₀ hr₀ hG_cont.continuousOn
    fun s₂ hs₂ δ₂ hδ₂ hδ₂_r ht_lo ht_hi ↦ by
      have hnn := htest (s₁ * s₂) (by rw [abs_mul, hs₁, hs₂, mul_one])
        δ₁ hδ₁ hδ₁_r δ₂ hδ₂ hδ₂_r ht_lo ht_hi
      rwa [intervalIntegral.integral_congr fun t _ ↦ show
        (∫ x : ℝ, g x t * ((s₁ * s₂) * spacetimeBump x₀ t₀ δ₁ δ₂ x t)) =
          G t * (s₂ * scaledBump t₀ δ₂ t) by
          dsimp only [G, spacetimeBump]
          simp_rw [show ∀ x, g x t * ((s₁ * s₂) * (scaledBump x₀ δ₁ x * scaledBump t₀ δ₂ t)) =
            (g x t * (s₁ * scaledBump x₀ δ₁ x)) * (s₂ * scaledBump t₀ δ₂ t) from fun _ ↦ by ring]
          exact integral_mul_const _ _] at hnn
  have hsub := (support_mul_scaledBump x₀ hδ₁ fun x ↦ s₁ * g x t₀).trans
    (Set.Ioc_subset_Ioc hlo_x.le hhi_x.le)
  rw [show (∫ x in (x₀ - r₀)..(x₀ + r₀), g x t₀ * (s₁ * scaledBump x₀ δ₁ x)) = G t₀ by
    dsimp only [G]; simp_rw [show ∀ x, g x t₀ * (s₁ * scaledBump x₀ δ₁ x) =
      (s₁ * g x t₀) * scaledBump x₀ δ₁ x from fun _ ↦ by ring]
    exact intervalIntegral.integral_eq_integral_of_support_subset hsub, hG0]
private lemma eq_zero_on_Icc_of_Ioo {T : ℝ} {f : ℝ → ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Set.Icc 0 T)) (hIoo : ∀ s ∈ Set.Ioo 0 T, f s = 0) :
    ∀ t ∈ Set.Icc 0 T, f t = 0 := fun t ht ↦ by
  by_contra hne
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hf t ht |f t| (abs_pos.mpr hne)
  obtain ⟨s, hs_Ioo, hs_dist⟩ := Metric.mem_closure_iff.mp
    (by rwa [closure_Ioo hT.ne] : t ∈ closure (Set.Ioo 0 T)) r hr_pos
  have hbd := hr s (Set.Ioo_subset_Icc_self hs_Ioo) (by rwa [dist_comm])
  rw [Real.dist_eq, hIoo s hs_Ioo, zero_sub, abs_neg] at hbd; exact lt_irrefl _ hbd
private lemma zero_dm_pairing_nonneg (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hV_c1 : ContDiff ℝ 1 V)
    (hQ_int : IntervalIntegrable Q volume 0 T) (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hweak : IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ)
    (hdu_c2 : ContDiff ℝ 2 (Function.uncurry du)) (hdϖ_c1 : ContDiff ℝ 1 dϖ)
    (hdu_term : ∀ x : ℝ, du x T = 0) :
    0 ≤ (∫ t in (0 : ℝ)..T, ∫ x : ℝ, continuousFPResidual H m u ϖ x t * du x t) +
        (∫ t in (0 : ℝ)..T, continuousBalResidual H Q m u ϖ t * dϖ t) := by
  simpa using linearized_continuousWeakPairing_nonneg hLeg hH hV_c1 hQ_int hw hweak
    (dm := fun _ _ ↦ 0) contDiff_const hdu_c2 hdϖ_c1 (fun _ ↦ rfl) hdu_term
    ⟨1, zero_lt_one, fun _ _ _ ↦ rfl⟩
    ⟨1, zero_lt_one, fun _ _ t ht x ↦ by simp [hw.2.2.2.2.2.2.2.1 t ht x]⟩

/-- **Fokker–Planck Classical Recovery**: every smooth compactly supported Minty weak solution
satisfies `continuousFPResidual H m u ϖ x t = 0` everywhere on `ℝ × [0, T]`. -/
theorem continuousFPResidual_eq_zero_of_smooth_weak (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hV_c1 : ContDiff ℝ 1 V)
    (hQ_int : IntervalIntegrable Q volume 0 T) (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hweak : IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, continuousFPResidual H m u ϖ x t = 0 := by
  let g : ℝ → ℝ → ℝ := continuousFPResidual H m u ϖ
  have hg_cont : Continuous (Function.uncurry g) := by
    convert (continuous_param_fp hLeg hH hw.2.2.1 hw.2.2.2.1 (dm := fun _ _ ↦ 0)
      (du := fun _ _ ↦ 0) contDiff_const contDiff_const hw.2.2.2.2.1 (dϖ := fun _ ↦ 0)
      contDiff_const).comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_id) using 1
    ext ⟨x, t⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, zero_mul, add_zero,
      id_eq]; rfl
  have hIoo : ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ : ℝ, g x₀ t₀ = 0 := fun t₀ ht₀ x₀ ↦
    eq_zero_of_spacetimeBump_test ht₀ zero_lt_one hg_cont fun s _ δ₁ hδ₁ _ δ₂ hδ₂ _ _ ht_hi ↦ by
      simpa [g] using zero_dm_pairing_nonneg hLeg hH hV_c1 hQ_int hw hweak
        (du := fun x t ↦ s * spacetimeBump x₀ t₀ δ₁ δ₂ x t) (dϖ := fun _ ↦ 0)
        (contDiff_const.mul (contDiff_two_spacetimeBump x₀ t₀ δ₁ δ₂)) contDiff_const fun x ↦ by
          rw [spacetimeBump_eq_zero_of_outside hδ₁ hδ₂ fun ⟨_, ht⟩ ↦ by
            rw [abs_of_pos (by linarith)] at ht; linarith, mul_zero]
  exact fun t ht x ↦ eq_zero_on_Icc_of_Ioo hw.1 (f := fun s ↦ g x s)
    (hg_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    (fun s hs ↦ hIoo s hs x) t ht

/-- **Market-Clearing Balance Recovery**: for any supply `Q` continuous on `[0, T]`, every smooth
compactly supported Minty weak solution satisfies `continuousBalResidual H Q m u ϖ t = 0` on
`[0, T]`. -/
theorem continuousBalResidual_eq_zero_of_smooth_weak (hLeg : IsLegendreMFGHamiltonian l₀ V H κ)
    (hH : HasHamiltonianDerivBounds H θ C_H) (hV_c1 : ContDiff ℝ 1 V)
    (hQ_cont : ContinuousOn Q (Set.Icc 0 T)) (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hweak : IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ) :
    ∀ t ∈ Set.Icc 0 T, continuousBalResidual H Q m u ϖ t = 0 := by
  have hQ_int : IntervalIntegrable Q volume 0 T := hQ_cont.intervalIntegrable_of_Icc hw.1.le
  let b : ℝ → ℝ := continuousBalResidual H Q m u ϖ
  have hfl_cont : Continuous (Function.uncurry fun t x : ℝ ↦
      deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t) := by
    convert (contDiff_param_flux hLeg hH hw.2.2.1 hw.2.2.2.1 (dm := fun _ _ ↦ 0)
      (du := fun _ _ ↦ 0) contDiff_const contDiff_const hw.2.2.2.2.1 (dϖ := fun _ ↦ 0)
      contDiff_const).continuous.comp ((continuous_const (y := (0 : ℝ))).prodMk continuous_swap)
      using 1; ext ⟨t, x⟩; simp only [Function.uncurry_apply_pair, Function.comp_apply, linPert,
      zero_mul, add_zero, Prod.swap_prod_mk]
  have hb_cont : ContinuousOn b (Set.Icc 0 T) := by
    rw [show b = fun t ↦ (∫ x : ℝ, deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t) + Q t from
      funext fun t ↦ continuousBalResidual_apply H Q m u ϖ t]
    exact (continuous_param_space_integral hw.2.1.le
      (G := fun t x ↦ deriv (H x) (ϖ t + deriv (fun z ↦ u z t) x) * m x t) hfl_cont
      fun t x hx ↦ by rw [hw.2.2.2.2.2.2.2.2 t x hx, mul_zero]).continuousOn.add hQ_cont
  refine eq_zero_on_Icc_of_Ioo hw.1 hb_cont fun t₀ ht₀ ↦
    eq_zero_of_scaledBump_test ht₀ zero_lt_one hb_cont fun s _ δ _ _ _ _ ↦ by
      simpa [b] using zero_dm_pairing_nonneg hLeg hH hV_c1 hQ_int hw hweak
        (du := fun _ _ ↦ 0) (dϖ := fun t ↦ s * scaledBump t₀ δ t) contDiff_const
        (contDiff_const.mul ((contDiff_two_scaledBump t₀ δ).of_le one_le_two)) fun _ ↦ rfl

/-- **Hamilton–Jacobi Classical Recovery on `{m > 0}`**: every smooth compactly supported Minty weak
solution satisfies `continuousHJResidual H u ϖ x t = 0` at every `(x, t) ∈ ℝ × [0, T]` with
`0 < m x t`. -/
theorem continuousHJResidual_eq_zero_of_smooth_weak_of_pos
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hH : HasHamiltonianDerivBounds H θ C_H)
    (hV_c1 : ContDiff ℝ 1 V) (hQ_int : IntervalIntegrable Q volume 0 T)
    (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hweak : IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, 0 < m x t → continuousHJResidual H u ϖ x t = 0 := by
  let g : ℝ → ℝ → ℝ := continuousHJResidual H u ϖ
  have hg_cont := continuous_hjResidual hLeg hH hV_c1 hw.2.2.2.1 hw.2.2.2.2.1
  have hm_cont : Continuous (Function.uncurry m) := hw.2.2.1.continuous
  have hIoo : ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ : ℝ, 0 < m x₀ t₀ → g x₀ t₀ = 0 := fun t₀ ht₀ x₀ hm_pos ↦ by
    obtain ⟨r_m, hrm_pos, hrm⟩ := Metric.eventually_nhds_iff.mp (hm_cont.continuousAt.eventually
      (Ioi_mem_nhds (by simp; linarith : m x₀ t₀ / 2 < Function.uncurry m (x₀, t₀))))
    refine eq_zero_of_spacetimeBump_test ht₀ hrm_pos hg_cont
      fun s hs δ₁ hδ₁ hδ₁_rm δ₂ hδ₂ hδ₂_rm ht_lo _ ↦ ?_
    have hadm : ∀ ε ∈ Set.Ioo 0 (m x₀ t₀ / 4), ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
        0 ≤ m x t + ε * (s * spacetimeBump x₀ t₀ δ₁ δ₂ x t) := fun ε hε t ht x ↦ by
      by_cases hin : |x - x₀| < δ₁ ∧ |t - t₀| < δ₂
      · have hdist : dist (x, t) (x₀, t₀) < r_m := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
          exact max_lt (hin.1.trans hδ₁_rm) (hin.2.trans hδ₂_rm)
        have hb_le : spacetimeBump x₀ t₀ δ₁ δ₂ x t ≤ 2 := by
          nlinarith [scaledBump_le x₀ δ₁ x, scaledBump_le t₀ δ₂ t,
            scaledBump_nonneg x₀ δ₁ x, scaledBump_nonneg t₀ δ₂ t]
        have hsb : -2 ≤ s * spacetimeBump x₀ t₀ δ₁ δ₂ x t := by
          nlinarith [(abs_le.mp hs.le).1, hb_le,
            mul_nonneg (scaledBump_nonneg x₀ δ₁ x) (scaledBump_nonneg t₀ δ₂ t)]
        nlinarith [hsb, (show m x₀ t₀ / 2 < m x t from hrm hdist).le, hε.1, hε.2]
      · rw [spacetimeBump_eq_zero_of_outside hδ₁ hδ₂ hin, mul_zero, mul_zero, add_zero]
        exact hw.2.2.2.2.2.2.2.1 t ht x
    simpa [g] using linearized_continuousWeakPairing_nonneg hLeg hH hV_c1 hQ_int hw hweak
      (dm := fun x t ↦ s * spacetimeBump x₀ t₀ δ₁ δ₂ x t) (du := fun _ _ ↦ 0) (dϖ := fun _ ↦ 0)
      (contDiff_const.mul (contDiff_two_spacetimeBump x₀ t₀ δ₁ δ₂)) contDiff_const contDiff_const
      (fun x ↦ by rw [spacetimeBump_eq_zero_of_outside hδ₁ hδ₂ fun ⟨_, ht⟩ ↦ by
        rw [zero_sub, abs_neg, abs_of_pos ht₀.1] at ht; linarith, mul_zero]) (fun _ ↦ rfl)
      ⟨|x₀| + δ₁ + 1, by positivity, fun t x hx ↦ by
        rw [spacetimeBump_eq_zero_of_outside hδ₁ hδ₂ fun ⟨hx_in, _⟩ ↦ by
          linarith [abs_sub_abs_le_abs_sub x x₀], mul_zero]⟩ ⟨m x₀ t₀ / 4, by positivity, hadm⟩
  intro t ht x hm_pos
  have hmg : m x t * g x t = 0 := eq_zero_on_Icc_of_Ioo hw.1 (f := fun s ↦ m x s * g x s)
    (((hm_cont.comp (continuous_const.prodMk continuous_id)).mul
      (hg_cont.comp (continuous_const.prodMk continuous_id))).continuousOn) (fun s hs ↦ by
      by_cases hp : 0 < m x s
      · rw [hIoo s hs x hp, mul_zero]
      · rw [le_antisymm (not_lt.mp hp) (hw.2.2.2.2.2.2.2.1 s (Set.Ioo_subset_Icc_self hs) x),
          zero_mul]) t ht
  exact (mul_eq_zero.mp hmg).resolve_left hm_pos.ne'

/-- **Smooth Weak-to-Classical Recovery on `{m > 0}`**: for regular Legendre Hamiltonian `H`,
$C^1$ potential `V`, supply `Q` continuous on `[0, T]`, and smooth compactly supported triple
`(m, u, ϖ) ∈ D_+^b`, if `(spacetimeDensityMeasure T m, u, ϖ)` is a continuous Minty weak solution,
then the Hamilton–Jacobi equation holds on `{m > 0}` while the Fokker–Planck equation and
market-clearing balance hold everywhere on `[0, T]`. -/
theorem classical_on_pos_of_isContinuousWeakMFGSolution
    (hLeg : IsLegendreMFGHamiltonian l₀ V H κ) (hH : HasHamiltonianDerivBounds H θ C_H)
    (hV_c1 : ContDiff ℝ 1 V) (hQ_cont : ContinuousOn Q (Set.Icc 0 T))
    (hw : IsSmoothCompactTestTriple mBar uBar T R m u ϖ)
    (hweak : IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ) :
    (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, 0 < m x t → continuousHJResidual H u ϖ x t = 0) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ x : ℝ, continuousFPResidual H m u ϖ x t = 0) ∧
    (∀ t ∈ Set.Icc 0 T, continuousBalResidual H Q m u ϖ t = 0) :=
  have hQ_int : IntervalIntegrable Q volume 0 T := hQ_cont.intervalIntegrable_of_Icc hw.1.le
  ⟨continuousHJResidual_eq_zero_of_smooth_weak_of_pos hLeg hH hV_c1 hQ_int hw hweak,
    continuousFPResidual_eq_zero_of_smooth_weak hLeg hH hV_c1 hQ_int hw hweak,
    continuousBalResidual_eq_zero_of_smooth_weak hLeg hH hV_c1 hQ_cont hw hweak⟩
end SmoothRecovery

/-! ### Section 4: Sharpness Outside `{m > 0}` and Non-Degenerate Witness -/

private lemma exists_sq_deriv_bumpDensity_bound :
    ∃ M : ℝ, 0 < M ∧ ∀ z : ℝ, (deriv bumpDensity z) ^ 2 ≤ M := by
  have hdc : Continuous (deriv bumpDensity) :=
    ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp contDiff_two_bumpDensity).2.2.continuous
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) (hdc.pow 2).continuousOn
  refine ⟨max M₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1), fun z ↦ ?_⟩
  by_cases hz : |z| ≤ 1
  · exact (le_abs_self _).trans
      ((Real.norm_eq_abs _ ▸ hM₀ z (abs_le.mp hz)).trans (le_max_left M₀ 1))
  · have hev : Filter.EventuallyEq (nhds z) bumpDensity (fun _ ↦ 0) := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (not_le.mp hz)] with y hy; simp [bumpDensity_apply, not_lt.mpr hy.le]
    rw [hev.deriv_eq, deriv_const, zero_pow two_ne_zero]
    exact zero_le_one.trans (le_max_right M₀ 1)

/-- **Sharpness of `0 < m x t` in Smooth Weak-to-Classical Recovery**: on genuine quadratic
standing-assumption carriers (`quadTradingCost 1`, `quadPotential 0 0`, `bumpDensity`, `T = 1`),
there exists a smooth compactly supported Minty weak solution `(m, u, ϖ)` and a point
`(x₀, t₀) ∈ ℝ × [0, T]` with `m x₀ t₀ = 0` at which `continuousHJResidual H u ϖ x₀ t₀ ≠ 0`. -/
theorem exists_smooth_weak_hjResidual_ne_zero_outside_support :
    ∃ (l₀ V Q mBar uBar : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ θ C_H T R : ℝ) (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
      (x₀ t₀ : ℝ), IsLegendreMFGHamiltonian l₀ V H κ ∧ HasHamiltonianDerivBounds H θ C_H ∧
      ContDiff ℝ 1 V ∧ ContinuousOn Q (Set.Icc 0 T) ∧ IsCompactlySupportedProbDensity mBar R ∧
      IsSmoothCompactTestTriple mBar uBar T R m u ϖ ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ ∧
      t₀ ∈ Set.Icc 0 T ∧ m x₀ t₀ = 0 ∧ continuousHJResidual H u ϖ x₀ t₀ ≠ 0 := by
  obtain ⟨M, hM_pos, hM_bd⟩ := exists_sq_deriv_bumpDensity_bound
  let c : ℝ := 1 / (2 * M); have hc_pos : 0 < c := by positivity
  let H : ℝ → ℝ → ℝ := quadBenchmarkHamiltonian 1 0 0; let m : ℝ → ℝ → ℝ := fun x _ ↦ bumpDensity x
  let u : ℝ → ℝ → ℝ := fun x t ↦ (t - 1) * (c * (bumpDensity (x - 2)) ^ 2)
  let ϖ : ℝ → ℝ := fun _ ↦ 0; let Q : ℝ → ℝ := fun _ ↦ 0
  have hLeg := isLegendreMFGHamiltonian_quadBenchmark (c := 1) (η := 0) zero_lt_one le_rfl 0
  have hH := hasHamiltonianDerivBounds_quadBenchmark (c := 1) zero_lt_one 0 0
  have hV_c1 : ContDiff ℝ 1 (quadPotential 0 0) := by rw [quadPotential_def]; fun_prop
  have hm_c2 : ContDiff ℝ 2 (Function.uncurry m) := contDiff_two_bumpDensity.comp contDiff_fst
  have hu_c2 : ContDiff ℝ 2 (Function.uncurry u) := (contDiff_snd.sub contDiff_const).mul
    (contDiff_const.mul ((contDiff_two_bumpDensity.comp (contDiff_fst.sub contDiff_const)).pow 2))
  have hm_supp : ∀ t x : ℝ, 1 < |x| → m x t = 0 := fun _ x hx ↦ by
    simp [m, bumpDensity_apply, not_lt.mpr hx.le]
  have hw : IsSmoothCompactTestTriple bumpDensity (fun _ ↦ 0) 1 1 m u ϖ :=
    ⟨zero_lt_one, zero_lt_one, hm_c2, hu_c2, contDiff_const, fun _ ↦ rfl, fun _ ↦ by simp [u],
      fun _ _ x ↦ isCompactlySupportedProbDensity_bumpDensity.2.1 x, hm_supp⟩
  have hw0 : IsSmoothCompactTestTriple bumpDensity (fun _ ↦ 0) 1 1 m (fun _ _ ↦ 0) ϖ :=
    ⟨zero_lt_one, zero_lt_one, hm_c2, contDiff_const, contDiff_const, fun _ ↦ rfl, fun _ ↦ rfl,
      fun _ _ x ↦ isCompactlySupportedProbDensity_bumpDensity.2.1 x, hm_supp⟩
  have h0_fl : ∀ t, (fun y ↦ deriv (H y) (ϖ t + deriv (fun _ : ℝ ↦ (0 : ℝ)) y) * m y t) =
      fun _ ↦ 0 := fun t ↦ by ext y; simp [H, ϖ, deriv_quadBenchmarkHamiltonian_p]
  have hweak0 := isContinuousWeakMFGSolution_of_classical hLeg hH hV_c1
    (hQ_int := (intervalIntegrable_const : IntervalIntegrable Q volume 0 1)) hw0
    (fun _ _ _ ↦ by simp [ϖ]) (fun t _ x ↦ by rw [continuousFPResidual_apply, h0_fl t]; simp [m])
    (fun t _ ↦ by rw [continuousBalResidual_apply, h0_fl t]; simp)
  have hut (x t : ℝ) : deriv (fun s ↦ u x s) t = c * (bumpDensity (x - 2)) ^ 2 := by
    dsimp only [u]; rw [deriv_mul_const (differentiableAt_id.sub_const 1), deriv_sub_const]; simp
  have hux : ∀ x t : ℝ, deriv (fun y ↦ u y t) x =
      (t - 1) * (c * (2 * bumpDensity (x - 2) * deriv bumpDensity (x - 2))) := fun x t ↦ by
    have hb := (contDiff_two_bumpDensity.differentiable (by decide) (x - 2)).hasDerivAt.comp x
      ((hasDerivAt_id x).sub_const 2)
    rw [((((hb.pow 2).const_mul c).const_mul (t - 1)).congr_of_eventuallyEq
      (f₁ := fun y ↦ u y t) (Filter.Eventually.of_forall fun _ ↦ rfl)).deriv, Nat.cast_ofNat]
    simp only [Function.comp_apply, id_eq]; ring
  have hdisj (x : ℝ) : bumpDensity (x - 2) * bumpDensity x = 0 := by
    by_cases hx : |x| < 1
    · have hgt : 1 ≤ |x - 2| := by rw [abs_lt] at hx; rw [abs_of_neg (by linarith)]; linarith
      simp [not_lt.mpr hgt]
    · simp [hx]
  have hflux_zero (y t : ℝ) : deriv (H y) (ϖ t + deriv (fun z ↦ u z t) y) * m y t = 0 := by
    dsimp only [H, ϖ, m]; rw [deriv_quadBenchmarkHamiltonian_p, zero_add, div_one, hux]
    linear_combination (t - 1) * c * 2 * deriv bumpDensity (y - 2) * hdisj y
  have hfp (t x : ℝ) : continuousFPResidual H m u ϖ x t = 0 := by
    rw [continuousFPResidual_apply]; simp_rw [hflux_zero]; simp [m]
  have hbal (t : ℝ) : continuousBalResidual H Q m u ϖ t = 0 := by simp [hflux_zero, Q]
  have hhj_eq : ∀ x t : ℝ, continuousHJResidual H u ϖ x t = c * (bumpDensity (x - 2)) ^ 2 *
      (1 - 2 * c * (t - 1) ^ 2 * (deriv bumpDensity (x - 2)) ^ 2) := fun x t ↦ by
    rw [continuousHJResidual_apply, hut x t, hux x t]; dsimp only [H, ϖ]
    rw [zero_add, quadBenchmarkHamiltonian_apply, quadPotential_apply]; ring
  have hcM : 2 * c * M = 1 := by dsimp only [c]; field_simp
  have hhj_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x : ℝ, 0 ≤ continuousHJResidual H u ϖ x t := by
    intro t ht x; rw [hhj_eq x t]; refine mul_nonneg (by positivity) ?_
    have h1 : (t - 1) ^ 2 * (deriv bumpDensity (x - 2)) ^ 2 ≤ M :=
      (mul_le_mul_of_nonneg_right (by nlinarith [ht.1, ht.2] : (t - 1) ^ 2 ≤ 1)
        (sq_nonneg _)).trans (by linarith [hM_bd (x - 2)])
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * c), hcM]
  have hhj_compl (t x : ℝ) : continuousHJResidual H u ϖ x t * m x t = 0 := by
    rw [hhj_eq x t]; dsimp only [m]; linear_combination c * bumpDensity (x - 2) *
      (1 - 2 * c * (t - 1) ^ 2 * (deriv bumpDensity (x - 2)) ^ 2) * hdisj x
  have hweak : IsContinuousWeakMFGSolution H Q bumpDensity (fun _ ↦ 0) 1 1
      (spacetimeDensityMeasure 1 m) u ϖ := by
    refine ⟨zero_lt_one, zero_lt_one, hweak0.2.2.1, hweak0.2.2.2.1, hu_c2.continuous.measurable,
      fun K _ ↦ ?_, measurable_const, ⟨0, fun _ _ ↦ by simp [ϖ]⟩, fun R_T mT uT ϖT hwT ↦ ?_⟩
    · obtain ⟨M_u, hM_u⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
        (s := Set.Icc (-K) K ×ˢ Set.Icc 0 1) hu_c2.continuous.continuousOn
      exact ⟨M_u, fun x hx t ht ↦ hM_u (x, t) ⟨hx, ht⟩⟩
    · have hmon := continuousMFG_monotone hLeg hH hV_c1
        (hQ_int := (intervalIntegrable_const : IntervalIntegrable Q volume 0 1)) hw hwT
      have hw_le : continuousWeakPairing H Q 1 (spacetimeDensityMeasure 1 mT) uT ϖT m u ϖ ≤ 0 := by
        rw [continuousWeakPairing_def, integral_spacetimeDensityMeasure_eq zero_lt_one hwT.2.1
          hwT.2.2.1.continuous hwT.2.2.2.2.2.2.2.1 hwT.2.2.2.2.2.2.2.2
          (continuous_hjResidual hLeg hH hV_c1 hu_c2 (contDiff_const : ContDiff ℝ 1 ϖ))]; dsimp only
        have hz0 : ∀ {G : ℝ → ℝ}, (∀ t ∈ Set.Icc (0 : ℝ) 1, G t = 0) →
            (∫ t in (0 : ℝ)..1, G t) = 0 := fun hG ↦ by
          rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ hG t
            (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ ht), intervalIntegral.integral_zero]
        have ht2 : 0 ≤ ∫ t in (0 : ℝ)..1, ∫ x : ℝ, continuousHJResidual H u ϖ x t * mT x t :=
          intervalIntegral.integral_nonneg zero_le_one fun t ht ↦
            integral_nonneg fun x ↦ mul_nonneg (hhj_nn t ht x) (hwT.2.2.2.2.2.2.2.1 t ht x)
        linarith [ht2, hz0 (G := fun t ↦ ∫ x : ℝ, continuousHJResidual H u ϖ x t * m x t)
            fun t _ ↦ by simp_rw [hhj_compl t, integral_zero],
          hz0 (G := fun t ↦ ∫ x : ℝ, continuousFPResidual H m u ϖ x t * (u x t - uT x t))
            fun t _ ↦ by simp_rw [hfp t, zero_mul, integral_zero],
          hz0 (G := fun t ↦ continuousBalResidual H Q m u ϖ t * (ϖ t - ϖT t))
            fun t _ ↦ by rw [hbal t, zero_mul]]
      linarith
  refine ⟨quadTradingCost 1, quadPotential 0 0, Q, bumpDensity, fun _ ↦ 0, H, 1, 1 / (2 * 1), 1,
    1, 1, m, u, ϖ, 2, 1, hLeg, hH, hV_c1, continuousOn_const,
    isCompactlySupportedProbDensity_bumpDensity, hw, hweak, by constructor <;> norm_num,
    by dsimp only [m]; rw [bumpDensity_apply]; norm_num, ?_⟩
  rw [hhj_eq 2 1, sub_self, sub_self, bumpDensity_apply]; norm_num [hc_pos.ne']

/-- **Non-Degenerate Continuous Minty Weak Solution Witness**: there exist non-constant supply `Q`
(`Q 0 ≠ Q (T / 2)`), compactly supported $C^2$ initial density `mBar`, non-constant terminal cost
`uBar` (`uBar 0 ≠ uBar 1`), regular quadratic Legendre Hamiltonian `H`, and a smooth compactly
supported triple `(m, u, ϖ)` that is a continuous Minty weak solution with nonempty `{m > 0}`
interior locus on which `classical_on_pos_of_isContinuousWeakMFGSolution` applies non-vacuously. -/
theorem exists_nondegenerate_continuousWeakMFGSolution :
    ∃ (l₀ V Q mBar uBar : ℝ → ℝ) (H : ℝ → ℝ → ℝ) (κ θ C_H T R : ℝ) (m u : ℝ → ℝ → ℝ) (ϖ : ℝ → ℝ)
      (x₀ t₀ : ℝ), Q 0 ≠ Q (T / 2) ∧ uBar 0 ≠ uBar 1 ∧ m 0 0 ≠ m 2 0 ∧
      IsLegendreMFGHamiltonian l₀ V H κ ∧ HasHamiltonianDerivBounds H θ C_H ∧ ContDiff ℝ 1 V ∧
      ContinuousOn Q (Set.Icc 0 T) ∧ IsCompactlySupportedProbDensity mBar 1 ∧
      IsSmoothCompactTestTriple mBar uBar T R m u ϖ ∧
      IsContinuousWeakMFGSolution H Q mBar uBar T R (spacetimeDensityMeasure T m) u ϖ ∧
      t₀ ∈ Set.Ioo 0 T ∧ 0 < m x₀ t₀ := by
  let Q : ℝ → ℝ := sinSupply; let uBar : ℝ → ℝ := affineTerminal 0 1
  let H : ℝ → ℝ → ℝ := quadBenchmarkHamiltonian 1 0 0; let ϖ : ℝ → ℝ := fun t ↦ -1 * Q t - 1
  let m : ℝ → ℝ → ℝ := fun x t ↦ quarticBenchmarkDensity Q bumpDensity (x, t)
  let u : ℝ → ℝ → ℝ := fun x t ↦ -(∫ s in t..(1 : ℝ), 1 * (Q s) ^ 2 / 2) + uBar x
  have hLeg := isLegendreMFGHamiltonian_quadBenchmark (c := 1) (η := 0) zero_lt_one le_rfl 0
  have hH := hasHamiltonianDerivBounds_quadBenchmark (c := 1) zero_lt_one 0 0
  have hV_c1 : ContDiff ℝ 1 (quadPotential 0 0) := by rw [quadPotential_def]; fun_prop
  have hQ_cont : Continuous Q := by dsimp only [Q]; rw [sinSupply_def]; exact Real.continuous_sin
  have hsin_int : ∀ t : ℝ, (∫ s in (0 : ℝ)..t, Q s) = 1 - Real.cos t := fun t ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := -Real.cos) (f' := Q)
      (a := 0) (b := t) (fun s _ ↦ by simpa [Q, sinSupply_apply] using (Real.hasDerivAt_cos s).neg)
      (hQ_cont.intervalIntegrable 0 t); simp only [Pi.neg_apply, Real.cos_zero] at hftc; linarith
  have hm_c2 : ContDiff ℝ 2 (Function.uncurry m) := by
    rw [show Function.uncurry m = fun z : ℝ × ℝ ↦ bumpDensity (z.1 - (1 - Real.cos z.2)) by
      ext z; dsimp only [m]; rw [Function.uncurry_apply_pair, quarticBenchmarkDensity_apply,
        hsin_int z.2]]; exact contDiff_two_bumpDensity.comp
      (contDiff_fst.sub (contDiff_const.sub (Real.contDiff_cos.comp contDiff_snd)))
  let q2 : ℝ → ℝ := fun s ↦ 1 * (Real.sin s) ^ 2 / 2
  have hq2 : ContDiff ℝ 1 q2 := by dsimp only [q2]; fun_prop
  have hd : ∀ t, HasDerivAt (fun r ↦ ∫ s in (1 : ℝ)..r, q2 s) (q2 t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hq2.continuous.intervalIntegrable 1 t)
      (hq2.continuous.stronglyMeasurableAtFilter _ _) hq2.continuous.continuousAt
  have hg_c2 : ContDiff ℝ 2 (fun t : ℝ ↦ ∫ s in (1 : ℝ)..t, q2 s) :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr ⟨fun t ↦ (hd t).differentiableAt,
      fun h ↦ absurd h (by decide), by
      rwa [show deriv (fun t ↦ ∫ s in (1 : ℝ)..t, q2 s) = q2 from funext fun t ↦ (hd t).deriv]⟩
  have hu_c2 : ContDiff ℝ 2 (Function.uncurry u) := by
    suffices h : ContDiff ℝ 2 (fun z : ℝ × ℝ ↦ (∫ s in (1 : ℝ)..z.2, q2 s) + z.1) by
      convert h using 1; ext ⟨x, t⟩; dsimp only [Function.uncurry_apply_pair, u, uBar, q2, Q]
      simp_rw [sinSupply_apply, affineTerminal_apply, intervalIntegral.integral_symm 1 t]; ring
    exact (hg_c2.comp contDiff_snd).add contDiff_fst
  have hϖ_c1 : ContDiff ℝ 1 ϖ := by dsimp only [ϖ, Q]; rw [sinSupply_def]; fun_prop
  have hw : IsSmoothCompactTestTriple bumpDensity uBar 1 3 m u ϖ := by
    refine ⟨zero_lt_one, by norm_num, hm_c2, hu_c2, hϖ_c1,
      quarticBenchmarkDensity_initial Q bumpDensity, fun x ↦ by simp [u],
      fun _ _ _ ↦ isCompactlySupportedProbDensity_bumpDensity.2.1 _, fun t x hx ↦ ?_⟩
    dsimp only [m]; rw [quarticBenchmarkDensity_apply, hsin_int t, bumpDensity_apply]
    refine ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr ?_)
    have hc := abs_le.mp (Real.abs_cos_le_one t)
    linarith [abs_sub_abs_le_abs_sub x (1 - Real.cos t),
      show |1 - Real.cos t| ≤ 2 from abs_le.mpr ⟨by linarith, by linarith⟩]
  rcases isCompactlySupportedProbDensity_bumpDensity with ⟨_, hm_nn, _, hm_int, hm_mass⟩
  have hclass := isClassicalMFGSolution_quadBenchmark_zero_eta (Q := Q) (mBar := bumpDensity)
    (c := 1) (τ := 0) (aBar₀ := 0) (aBar₁ := 1) (T := 1) zero_lt_one zero_lt_one hQ_cont
    (contDiff_two_bumpDensity.of_le one_le_two) hm_nn hm_int hm_mass
  rw [isClassicalMFGSolution_iff] at hclass
  have hweak := isContinuousWeakMFGSolution_of_classical hLeg hH hV_c1
    (hQ_cont.intervalIntegrable 0 1) hw
    (fun t ht x ↦ by rw [continuousHJResidual_apply]; linarith [hclass.2.2.1 x t ht])
    (fun t ht x ↦ by rw [continuousFPResidual_apply]; exact hclass.2.2.2.1 x t ht)
    (fun t ht ↦ by rw [continuousBalResidual_apply]; linarith [(hclass.2.2.2.2.1 t ht).2])
  refine ⟨quadTradingCost 1, quadPotential 0 0, Q, bumpDensity, uBar, H, 1, 1 / (2 * 1), 1, 1, 3,
    m, u, ϖ, 1 - Real.cos (1 / 2), 1 / 2, ?_, by dsimp only [uBar]; norm_num, ?_, hLeg, hH, hV_c1,
    hQ_cont.continuousOn, isCompactlySupportedProbDensity_bumpDensity, hw, hweak,
    by constructor <;> norm_num, ?_⟩
  · dsimp only [Q]; rw [sinSupply_apply, sinSupply_apply, Real.sin_zero]
    exact (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])).ne
  · simp [m, quarticBenchmarkDensity_initial]
  · dsimp only [m]
    rw [quarticBenchmarkDensity_apply, hsin_int (1 / 2), sub_self, bumpDensity_apply]; norm_num

end Papers.arxiv_2403_02785
