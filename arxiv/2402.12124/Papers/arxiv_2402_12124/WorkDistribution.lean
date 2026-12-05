module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex V. Plyukhin, "Brownian oscillator with
   time-dependent strength: a delta function protocol", arXiv:2402.12124 (v1),
   https://arxiv.org/abs/2402.12124v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12124.Defs
public import Papers.arxiv_2402_12124.BromwichAndHankel
public import PaperLib.Analysis.LaplaceTransform.ExponentialConvex.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Papers.arxiv_2402_12124.EquilibriumWork

/-!
# Closed-Form Bessel-$K_0$ Work Distribution, Uniqueness, and Asymptotics (`arXiv:2402.12124v1`)

Formalization of Section 2 (Eqs. 20–29) and Appendix Eq. (A1) of Alex V. Plyukhin,
*Brownian oscillator with time-dependent strength: A delta function protocol*
(`arXiv:2402.12124v1`):

## Main declarations

- `integrable_and_bilateralLaplace_dimensionlessWorkPDF`,
  `bilateralLaplace_dimensionlessWorkPDF`: bilateral Laplace transform of $f(w)$ on the strip
  $(t_1, t_2)$ (Eqs. 21, A3).
- `integral_dimensionlessWorkPDF_eq_one`, `integral_deltaWorkPDF_eq_one`,
  `jarzynski_dimensionlessWorkPDF`, `jarzynski_deltaWorkPDF`,
  `map_deltaMicroWork_eqPhaseMeasure_eq`, `integral_pow_mul_deltaWorkPDF_eq`,
  `integral_pow_one_mul_deltaWorkPDF_eq` through `integral_pow_four_mul_deltaWorkPDF_eq`:
  probability normalization, Jarzynski equality evaluated against $f(w)$ and $f(W)$,
  distributional uniqueness via `eq_of_bilateralLaplace_eq_on_Ioo`, and PDF moment recovery of
  Eq. (17) (Eqs. 22–25, A1).
- `tendsto_besselK_zero_nhdsWithin_zero_atTop`, `tendsto_deltaWorkPDF_nhdsWithin_zero_atTop`,
  `deltaWorkPDF_neg_eq`, `deltaWorkPDF_neg_lt_pos`, `tendsto_besselK_zero_asymp`,
  `tendsto_deltaWorkPDF_div_asympPos`, `tendsto_deltaWorkPDF_div_asympNeg`,
  `tendsto_deltaParam_abs_atTop`, `tendsto_deltaParam_sub_one_mul_sq_abs_atTop`,
  `tendsto_deltaWorkAsympPos_div_largeAlphaPos`, `deltaWorkLargeAlphaPos_eq_quenchWorkPDF`,
  `tendsto_deltaWorkAsympNeg_div_largeAlphaNeg`:
  two-sided origin divergence as $W \to 0$, fluctuation asymmetry $f(-W) = e^{-W/T}f(W)$,
  large-$|W|$ asymptotics, large-$|\alpha|$ limit to the $\chi^2_1$ quench work distribution,
  and equality with `quenchWorkPDF` (Eqs. 26–29).

## Source correspondence

- Section 2 (`main.tex` lines 249–331, `figure1.eps`): Eqs. (`aux1`), (`BL`), (`df1`), (`df`),
  Jarzynski integral identity, and asymptotic formulas (`asymp3`)–(29).
- Appendix (`main.tex` lines 969–979): Eq. (`w1`).

## Formalization Notes

- Eqs. (26)–(27) (`main.tex:299-312`) print $\alpha$ rather than $|\alpha|$ in the denominator
  prefactor; `deltaWorkAsympPos` and `deltaWorkAsympNeg` formalize the $|\alpha|$-corrected forms
  proved here, while `Counterexamples.lean` refutes the literal printed expressions.
-/

namespace Papers.arxiv_2402_12124

open Filter MeasureTheory Set
open scoped ENNReal Interval Topology

public section

private lemma sinh_pos_of_pos' {u : ℝ} (hu : 0 < u) : 0 < Real.sinh u := by
  rw [Real.sinh_eq]; have : 1 < Real.exp u := Real.one_lt_exp_iff.mpr hu
  have : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith); linarith

/-! ### 4. Bilateral Laplace Transform & Distributional Uniqueness (Eqs. 21–25, A1) -/

private lemma integrableOn_and_integral_Ioi_exp_neg_mul {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) ∧
      ∫ x in Ioi (0 : ℝ), Real.exp (-a * x) = 1 / a := by
  let F : ℝ → ℝ := fun x ↦ -(1 / a) * Real.exp (-a * x)
  have hlim : Tendsto F atTop (nhds 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))
    simpa [F] using h0.const_mul (-(1 / a))
  have hderiv : ∀ x : ℝ, HasDerivAt F (Real.exp (-a * x)) x := fun x ↦
    ((hasDerivAt_id x).const_mul (-a)).exp.const_mul (-(1 / a)) |>.congr_deriv
      (by dsimp; field_simp [ha.ne'])
  have hint : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * x)) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun x _ ↦ hderiv x) (fun x _ ↦ Real.exp_nonneg _) hlim
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hint hlim
  dsimp [F] at hftc; simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_neg] at hftc
  exact ⟨hint, hftc⟩

private lemma integrable_and_integral_exp_neg_mul_sub_mul_abs {s b : ℝ} (hb : |s| < b) :
    Integrable (fun w : ℝ ↦ Real.exp (-s * w - b * |w|)) ∧
      ∫ w : ℝ, Real.exp (-s * w - b * |w|) = 2 * b / (b ^ 2 - s ^ 2) := by
  have hpos_rate : 0 < b + s := by linarith [neg_abs_le s]
  have hneg_rate : 0 < b - s := by linarith [le_abs_self s]
  obtain ⟨hint_pos, hval_pos⟩ := integrableOn_and_integral_Ioi_exp_neg_mul hpos_rate
  obtain ⟨hint_neg, hval_neg⟩ := integrableOn_and_integral_Ioi_exp_neg_mul hneg_rate
  have hIoi : IntegrableOn (fun w : ℝ ↦ Real.exp (-s * w - b * |w|)) (Ioi 0) :=
    hint_pos.congr_fun (fun w (hw : 0 < w) ↦ by
      rw [abs_of_pos hw, show -s * w - b * w = -(b + s) * w by ring]) measurableSet_Ioi
  have hIic : IntegrableOn (fun w : ℝ ↦ Real.exp (-s * w - b * |w|)) (Iic 0) := by
    have hIci : IntegrableOn (fun w : ℝ ↦ Real.exp (-(b - s) * w)) (Ici 0) :=
      hint_neg.congr_set_ae Ioi_ae_eq_Ici.symm
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simp only [Function.comp_def, neg_preimage, neg_Iic, neg_zero]
    refine hIci.congr_fun (fun w (hw : 0 ≤ w) ↦ ?_) measurableSet_Ici
    rw [abs_neg, abs_of_nonneg hw, show -s * -w - b * w = -(b - s) * w by ring]
  have hint : Integrable (fun w : ℝ ↦ Real.exp (-s * w - b * |w|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]; exact hIic.union hIoi
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, Iic_union_Ioi.symm, setIntegral_union
    (Set.disjoint_iff.mpr fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1 h2) measurableSet_Ioi hIic hIoi]
  have hIoi_val : ∫ w in Ioi (0 : ℝ), Real.exp (-s * w - b * |w|) = 1 / (b + s) := by
    rw [← hval_pos]; refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    rw [abs_of_pos hw, show -s * w - b * w = -(b + s) * w by ring]
  have hIic_val : ∫ w in Iic (0 : ℝ), Real.exp (-s * w - b * |w|) = 1 / (b - s) := by
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (Homeomorph.neg ℝ).measurableEmbedding _ (Iic 0)]
    simp only [neg_preimage, neg_Iic, neg_zero]
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, ← hval_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
    rw [abs_neg, abs_of_pos hw, show -s * -w - b * w = -(b - s) * w by ring]
  rw [hIic_val, hIoi_val, one_div_add_one_div hneg_rate.ne' hpos_rate.ne']; congr 1 <;> ring

private lemma integral_cosh_div_sq_sub_sq {s b : ℝ} (hb : |s| < b) :
    IntegrableOn (fun u : ℝ ↦ 2 * b * Real.cosh u / ((b * Real.cosh u) ^ 2 - s ^ 2)) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), 2 * b * Real.cosh u / ((b * Real.cosh u) ^ 2 - s ^ 2) =
        Real.pi / Real.sqrt (b ^ 2 - s ^ 2) := by
  have hb_pos : 0 < b := lt_of_le_of_lt (abs_nonneg s) hb
  have hdiff_pos : 0 < b ^ 2 - s ^ 2 := by
    have : s ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hb_pos]); linarith
  set A : ℝ := Real.sqrt (b ^ 2 - s ^ 2)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr hdiff_pos
  have hA_sq : A ^ 2 = b ^ 2 - s ^ 2 := Real.sq_sqrt hdiff_pos.le
  let F : ℝ → ℝ := fun u ↦ (2 / A) * Real.arctan (b * Real.sinh u / A)
  let F' : ℝ → ℝ := fun u ↦ 2 * b * Real.cosh u / ((b * Real.cosh u) ^ 2 - s ^ 2)
  have hden_pos : ∀ u : ℝ, 0 < (b * Real.cosh u) ^ 2 - s ^ 2 := fun u ↦ by
    have hbc : b ≤ b * Real.cosh u := le_mul_of_one_le_right hb_pos.le (Real.one_le_cosh u)
    nlinarith
  have hderiv : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ b * Real.sinh t / A) (b * Real.cosh u / A) u :=
      (((Real.hasDerivAt_sinh u).const_mul b).div_const A).congr_deriv (by ring)
    have h2 := (Real.hasDerivAt_arctan (b * Real.sinh u / A)).comp u h1
    refine (h2.const_mul (2 / A)).congr_deriv ?_; dsimp [F']
    have hden_eq : A ^ 2 * (1 + (b * Real.sinh u / A) ^ 2) = (b * Real.cosh u) ^ 2 - s ^ 2 := by
      have h1' : A ^ 2 * (1 + (b * Real.sinh u / A) ^ 2) = A ^ 2 + b ^ 2 * Real.sinh u ^ 2 := by
        field_simp [hA_pos.ne']
      rw [h1', hA_sq]; linear_combination -b ^ 2 * Real.cosh_sq_sub_sinh_sq u
    rw [← hden_eq]; field_simp [hA_pos.ne', (by positivity : 0 < 1 + (b * Real.sinh u / A) ^ 2)]
  have hlim : Tendsto F atTop (nhds (Real.pi / A)) := by
    have hsinh_top : Tendsto Real.sinh atTop atTop := by
      rw [tendsto_atTop]; intro M; filter_upwards [eventually_ge_atTop (2 * max M 0 + 2)] with u hu
      have h1 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
      have h2 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [le_max_right M 0])
      rw [Real.sinh_eq]; linarith [le_max_left M 0]
    have harctan : Tendsto (fun u : ℝ ↦ Real.arctan (b * Real.sinh u / A)) atTop
        (nhds (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.comp
        ((hsinh_top.const_mul_atTop hb_pos).atTop_div_const hA_pos)).mono_right nhdsWithin_le_nhds
    have hval : (2 / A) * (Real.pi / 2) = Real.pi / A := by field_simp [hA_pos.ne']
    have hmul := harctan.const_mul (2 / A); rwa [hval] at hmul
  have hint_pos : IntegrableOn F' (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun u _ ↦ hderiv u) (fun u _ ↦ div_nonneg (by positivity) (hden_pos u).le) hlim
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hderiv u) hint_pos hlim
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0, sub_zero] at hftc; exact ⟨hint_pos, hftc⟩

/-- Bilateral Laplace transform and integrability of the dimensionless work density $f(w)$ on the
open strip $(t_1, t_2)$: $\int_{-\infty}^\infty e^{-t w} f(w)\,dw =
(1 + \alpha^2(t - t^2))^{-1/2}$ for $\alpha \ne 0$ and $t \in (t_1, t_2)$ (Eqs. 21, A3). -/
theorem integrable_and_bilateralLaplace_dimensionlessWorkPDF {α t : ℝ} (hα : α ≠ 0)
    (ht : t ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    Integrable (fun w : ℝ ↦ Real.exp (-t * w) * dimensionlessWorkPDF α w) ∧
      ∫ w : ℝ, Real.exp (-t * w) * dimensionlessWorkPDF α w =
        1 / Real.sqrt (1 + α ^ 2 * (t - t ^ 2)) := by
  set s : ℝ := t - 1 / 2; set b : ℝ := deltaParam α / 2
  have hb_pos : 0 < b := half_pos (deltaParam_pos α)
  have hs_lt : |s| < b := by
    rw [abs_lt]; have ht1 := ht.1; have ht2 := ht.2
    have hm1 := bromwichLowerRoot_add_half_deltaParam α
    have hm2 := bromwichUpperRoot_sub_half_deltaParam α
    refine ⟨?_, ?_⟩ <;> dsimp [s, b] <;> linarith
  let μ_u : Measure ℝ := volume.restrict (Ioi 0)
  let G : ℝ × ℝ → ℝ := fun wu ↦ Real.exp (-s * wu.1 - b * |wu.1| * Real.cosh wu.2)
  have hinner : ∀ u : ℝ, Integrable (fun w : ℝ ↦ G (w, u)) ∧
      ∫ w : ℝ, G (w, u) = 2 * b * Real.cosh u / ((b * Real.cosh u) ^ 2 - s ^ 2) := by
    intro u
    have hbu : |s| < b * Real.cosh u := lt_of_lt_of_le hs_lt
      (le_mul_of_one_le_right hb_pos.le (Real.one_le_cosh u))
    have heq : (fun w : ℝ ↦ G (w, u)) =
        fun w : ℝ ↦ Real.exp (-s * w - (b * Real.cosh u) * |w|) := by
      ext w; dsimp [G]; congr 1; ring
    rw [heq]; obtain ⟨h1, h2⟩ := integrable_and_integral_exp_neg_mul_sub_mul_abs hbu
    rw [← mul_assoc] at h2; exact ⟨h1, h2⟩
  obtain ⟨houter_int, houter_val⟩ := integral_cosh_div_sq_sub_sq hs_lt
  have hprod_int : Integrable G (volume.prod μ_u) := by
    rw [integrable_prod_iff' (by fun_prop : Continuous G).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun u ↦ (hinner u).1, houter_int.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi⟩
    have hnorm_eq : (fun w : ℝ ↦ ‖G (w, u)‖) = fun w : ℝ ↦ G (w, u) := by
      ext w; exact Real.norm_of_nonneg (Real.exp_nonneg _)
    rw [hnorm_eq, (hinner u).2]
  have hae_slice : ∀ᵐ w ∂volume,
      ∫ u in Ioi (0 : ℝ), G (w, u) = Real.exp (-s * w) * Real.besselK 0 (b * |w|) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with w _
    have hcongr : ∫ u in Ioi (0 : ℝ), G (w, u) = ∫ u in Ioi (0 : ℝ),
        Real.exp (-s * w) * (Real.exp (-(b * |w|) * Real.cosh u) * Real.cosh (0 * u)) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
        dsimp [G]; rw [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add]; congr 1; ring
    rw [hcongr, integral_const_mul, ← Real.besselK_def]
  have hF_eq_ae : (fun w : ℝ ↦ Real.exp (-t * w) * dimensionlessWorkPDF α w) =ᵐ[volume]
      fun w : ℝ ↦ (1 / (Real.pi * |α|)) * ∫ u in Ioi (0 : ℝ), G (w, u) := by
    filter_upwards [hae_slice] with w hw
    rw [hw, dimensionlessWorkPDF_def]; dsimp [s, b]
    have hexp : Real.exp (-t * w) * Real.exp (w / 2) = Real.exp (-(t - 1 / 2) * w) := by
      rw [← Real.exp_add]; congr 1; ring
    calc Real.exp (-t * w) * (1 / (Real.pi * |α|) * Real.exp (w / 2) *
            Real.besselK 0 (deltaParam α / 2 * |w|))
      _ = (1 / (Real.pi * |α|)) * ((Real.exp (-t * w) * Real.exp (w / 2)) *
            Real.besselK 0 (deltaParam α / 2 * |w|)) := by ring
      _ = (1 / (Real.pi * |α|)) * (Real.exp (-(t - 1 / 2) * w) *
            Real.besselK 0 (deltaParam α / 2 * |w|)) := by rw [hexp]
  refine ⟨(hprod_int.integral_prod_left.const_mul (1 / (Real.pi * |α|))).congr hF_eq_ae.symm, ?_⟩
  rw [integral_congr_ae hF_eq_ae, integral_const_mul, integral_integral_swap hprod_int]
  have hswap_inner : (∫ u in Ioi (0 : ℝ), ∫ w : ℝ, G (w, u)) =
      ∫ u in Ioi (0 : ℝ), 2 * b * Real.cosh u / ((b * Real.cosh u) ^ 2 - s ^ 2) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ (hinner u).2
  rw [hswap_inner, houter_val]
  have hdiff_pos : 0 < b ^ 2 - s ^ 2 := by
    have : s ^ 2 < b ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hb_pos]); linarith
  have hsq_eq : |α| * Real.sqrt (b ^ 2 - s ^ 2) = Real.sqrt (1 + α ^ 2 * (t - t ^ 2)) := by
    rw [(Real.sqrt_sq_eq_abs α).symm, ← Real.sqrt_mul (sq_nonneg α)]; congr 1
    have hΔsq := sq_deltaParam α; dsimp [b, s]
    have h1' : α ^ 2 * ((deltaParam α / 2) ^ 2 - (t - 1 / 2) ^ 2) =
        α ^ 2 * (deltaParam α ^ 2) / 4 - α ^ 2 * (t - 1 / 2) ^ 2 := by ring
    rw [h1', hΔsq]; field_simp [hα]; ring
  rw [← hsq_eq]
  field_simp [Real.pi_pos.ne', (abs_pos.mpr hα).ne', (Real.sqrt_pos.mpr hdiff_pos).ne']

/-- Bilateral Laplace transform of the dimensionless work density $f(w)$ on $(t_1, t_2)$
(Eqs. 21, A3). -/
theorem bilateralLaplace_dimensionlessWorkPDF {α t : ℝ} (hα : α ≠ 0)
    (ht : t ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α)) :
    ∫ w : ℝ, Real.exp (-t * w) * dimensionlessWorkPDF α w =
      1 / Real.sqrt (1 + α ^ 2 * (t - t ^ 2)) :=
  (integrable_and_bilateralLaplace_dimensionlessWorkPDF hα ht).2

private lemma deltaWorkPDF_nonneg (p : DeltaProtocolParams) (W : ℝ) : 0 ≤ deltaWorkPDF p W := by
  have := p.hT; rw [deltaWorkPDF_def]
  have hb : 0 ≤ Real.besselK 0 (p.Δ / (2 * p.T) * |W|) := by
    rw [Real.besselK_def]; exact setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_nonneg _)) hb

private lemma measurable_deltaWorkPDF (p : DeltaProtocolParams) : Measurable (deltaWorkPDF p) := by
  have hm_bessel : Measurable (Real.besselK 0) := by
    refine measurable_of_restrict_of_restrict_compl measurableSet_Ioi
      (Real.contDiffOn_besselK_Ioi 0).continuousOn.domRestrict.measurable ?_
    have hconst : (Ioi (0 : ℝ))ᶜ.domRestrict (Real.besselK 0) = fun _ ↦ 0 := by
      ext ⟨x, hx⟩; rw [Set.domRestrict_apply, Real.besselK_def]
      exact integral_undef (Real.not_integrableOn_exp_neg_mul_cosh_mul_cosh_of_nonpos 0
        (not_lt.mp hx))
    rw [hconst]; exact measurable_const
  rw [funext (deltaWorkPDF_def p)]; fun_prop

private lemma DeltaProtocolParams.alpha_ne_zero (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    p.α ≠ 0 :=
  div_ne_zero ha (mul_ne_zero p.hm.ne' (Real.sqrt_pos.mpr (div_pos p.hk₀ p.hm)).ne')

private lemma deltaWorkPDF_scale_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) (β w : ℝ) :
    p.T * (Real.exp (-(β / p.T) * (p.T * w)) * deltaWorkPDF p (p.T * w)) =
      Real.exp (-β * w) * dimensionlessWorkPDF p.α w := by
  have hα := p.alpha_ne_zero ha; have hT := p.hT
  rw [deltaWorkPDF_def, DeltaProtocolParams.Δ_def, dimensionlessWorkPDF_def, abs_mul, abs_of_pos hT]
  rw [show -(β / p.T) * (p.T * w) = -β * w by field_simp [hT.ne'],
    show p.T * w / (2 * p.T) = w / 2 by field_simp [hT.ne'],
    show deltaParam p.α / (2 * p.T) * (p.T * |w|) = deltaParam p.α / 2 * |w| by
      field_simp [hT.ne'] ]
  field_simp [hT.ne', Real.pi_pos.ne', (abs_pos.mpr hα).ne']

private lemma integrable_and_integral_exp_neg_mul_deltaWorkPDF (p : DeltaProtocolParams)
    (ha : p.a ≠ 0) {β : ℝ} (hβ : β ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α)) :
    Integrable (fun W : ℝ ↦ Real.exp (-(β / p.T) * W) * deltaWorkPDF p W) ∧
      ∫ W : ℝ, Real.exp (-(β / p.T) * W) * deltaWorkPDF p W =
        1 / Real.sqrt (1 + p.α ^ 2 * (β - β ^ 2)) := by
  have hT := p.hT
  obtain ⟨hint_w, hval_w⟩ :=
    integrable_and_bilateralLaplace_dimensionlessWorkPDF (p.alpha_ne_zero ha) hβ
  have hint_W : Integrable (fun W : ℝ ↦ Real.exp (-(β / p.T) * W) * deltaWorkPDF p W) := by
    refine ((hint_w.const_mul p.T⁻¹).comp_mul_left' (inv_ne_zero hT.ne')).congr
      (ae_of_all _ fun W ↦ ?_)
    dsimp only [Function.comp_def]
    have hscale := deltaWorkPDF_scale_eq p ha β (p.T⁻¹ * W)
    rw [mul_inv_cancel_left₀ hT.ne'] at hscale; rw [← hscale]; field_simp [hT.ne']
  refine ⟨hint_W, ?_⟩
  have hcomp_int := Measure.integral_comp_mul_left
    (fun W : ℝ ↦ Real.exp (-(β / p.T) * W) * deltaWorkPDF p W) p.T
  rw [abs_of_pos (inv_pos.mpr hT), smul_eq_mul] at hcomp_int
  have hmul_T : ∫ w : ℝ, p.T * (Real.exp (-(β / p.T) * (p.T * w)) * deltaWorkPDF p (p.T * w)) =
      ∫ W : ℝ, Real.exp (-(β / p.T) * W) * deltaWorkPDF p W := by
    rw [integral_const_mul, hcomp_int]; field_simp [hT.ne']
  rw [← hmul_T, integral_congr_ae (ae_of_all _ fun w ↦ deltaWorkPDF_scale_eq p ha β w), hval_w]

/-- Probability normalization $\int_{-\infty}^\infty f(w)\,dw = 1$ for $\alpha \ne 0$ (Eq. 22). -/
theorem integral_dimensionlessWorkPDF_eq_one {α : ℝ} (hα : α ≠ 0) :
    ∫ w : ℝ, dimensionlessWorkPDF α w = 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α) :=
    ⟨bromwichLowerRoot_neg hα, bromwichUpperRoot_pos α⟩
  simpa using bilateralLaplace_dimensionlessWorkPDF hα h0

/-- Probability normalization $\int_{-\infty}^\infty f(W)\,dW = 1$ for $a \ne 0$ (Eq. 24). -/
theorem integral_deltaWorkPDF_eq_one (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∫ W : ℝ, deltaWorkPDF p W = 1 := by
  have hα := p.alpha_ne_zero ha
  have h0 : (0 : ℝ) ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α) :=
    ⟨bromwichLowerRoot_neg hα, bromwichUpperRoot_pos p.α⟩
  simpa using (integrable_and_integral_exp_neg_mul_deltaWorkPDF p ha h0).2

/-- **Jarzynski equality** $\int_{-\infty}^\infty e^{-w} f(w)\,dw = 1$ for the dimensionless work
distribution $f(w)$ when $\alpha \ne 0$ (Eq. 25). -/
theorem jarzynski_dimensionlessWorkPDF {α : ℝ} (hα : α ≠ 0) :
    ∫ w : ℝ, Real.exp (-w) * dimensionlessWorkPDF α w = 1 := by
  have h1_mem : (1 : ℝ) ∈ Ioo (bromwichLowerRoot α) (bromwichUpperRoot α) :=
    ⟨(bromwichLowerRoot_neg hα).trans zero_lt_one,
      by linarith [bromwichLowerRoot_neg hα, bromwichLowerRoot_add_upperRoot α]⟩
  have h := bilateralLaplace_dimensionlessWorkPDF hα h1_mem
  have heq : (fun w : ℝ ↦ Real.exp (-(1 : ℝ) * w) * dimensionlessWorkPDF α w) =
      fun w : ℝ ↦ Real.exp (-w) * dimensionlessWorkPDF α w := by ext w; congr 2; ring
  rw [heq] at h; norm_num at h; exact h

/-- **Jarzynski equality** $\langle e^{-W/T} \rangle = \int_{-\infty}^\infty e^{-W/T} f(W)\,dW = 1$
for the delta protocol with $a \ne 0$ (Eq. 25). -/
theorem jarzynski_deltaWorkPDF (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∫ W : ℝ, Real.exp (-W / p.T) * deltaWorkPDF p W = 1 := by
  have hα := p.alpha_ne_zero ha
  have h1_mem : (1 : ℝ) ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α) :=
    ⟨(bromwichLowerRoot_neg hα).trans zero_lt_one,
      by linarith [bromwichLowerRoot_neg hα, bromwichLowerRoot_add_upperRoot p.α]⟩
  have h := (integrable_and_integral_exp_neg_mul_deltaWorkPDF p ha h1_mem).2
  have heq : (fun W : ℝ ↦ Real.exp (-(1 / p.T) * W) * deltaWorkPDF p W) =
      fun W : ℝ ↦ Real.exp (-W / p.T) * deltaWorkPDF p W := by ext W; congr 2; ring
  rw [heq] at h; norm_num at h; exact h

private lemma eqPhaseDensity_integrable_and_bilateralLaplace (p : DeltaProtocolParams)
    {β : ℝ} (hβ : 0 < 1 + p.α ^ 2 * (β - β ^ 2)) :
    Integrable (fun qv : ℝ × ℝ ↦
        Real.exp (-(β / p.T) * deltaMicroWork p qv.1 qv.2) *
          eqPhaseDensity p.toOscillatorParams qv) ∧
      ∫ qv : ℝ × ℝ,
        Real.exp (-(β / p.T) * deltaMicroWork p qv.1 qv.2) *
          eqPhaseDensity p.toOscillatorParams qv =
        1 / Real.sqrt (1 + p.α ^ 2 * (β - β ^ 2)) := by
  have hm := p.hm; have hk₀ := p.hk₀; have hT := p.hT
  set bv : ℝ := p.m / (2 * p.T)
  set bq : ℝ := p.k₀ * (1 + p.α ^ 2 * (β - β ^ 2)) / (2 * p.T)
  have hbv : 0 < bv := div_pos hm (mul_pos zero_lt_two hT)
  have hbq : 0 < bq := div_pos (mul_pos hk₀ hβ) (mul_pos zero_lt_two hT)
  set Z : ℝ := partitionFunction p.toOscillatorParams
  have hZ : 0 < Z := by
    rw [show Z = partitionFunction p.toOscillatorParams from rfl, partitionFunction_def]; positivity
  let H : ℝ × ℝ → ℝ := fun qv ↦
    Z⁻¹ * Real.exp (-bq * qv.1 ^ 2) * Real.exp (-bv * (qv.2 - β * p.a / p.m * qv.1) ^ 2)
  have hH_eq : (fun qv : ℝ × ℝ ↦
      Real.exp (-(β / p.T) * deltaMicroWork p qv.1 qv.2) *
        eqPhaseDensity p.toOscillatorParams qv) = H := by
    ext ⟨q, v⟩; rw [deltaMicroWork_def, eqPhaseDensity_def]; dsimp [H, bv, bq]
    have hα_sq : p.α ^ 2 = p.a ^ 2 / (p.m * p.k₀) := by
      rw [DeltaProtocolParams.α_def, OscillatorParams.ω₀_def, div_pow, mul_pow,
        Real.sq_sqrt (div_pos hk₀ hm).le]; field_simp [hm.ne', hk₀.ne']
    have h1 : p.k₀ * (1 + p.α ^ 2 * (β - β ^ 2)) = p.k₀ + p.a ^ 2 / p.m * (β - β ^ 2) := by
      rw [hα_sq]; field_simp [hm.ne', hk₀.ne']
    have hexp_sum : -(β / p.T) * (p.a ^ 2 / (2 * p.m) * q ^ 2 - p.a * q * v) +
        (-p.m * v ^ 2 / (2 * p.T) - p.k₀ * q ^ 2 / (2 * p.T)) =
        -(p.k₀ * (1 + p.α ^ 2 * (β - β ^ 2)) / (2 * p.T)) * q ^ 2 +
          -(p.m / (2 * p.T)) * (v - β * p.a / p.m * q) ^ 2 := by
      rw [h1]; field_simp [hm.ne', hT.ne']; ring
    rw [show (partitionFunction p.toOscillatorParams)⁻¹ = Z⁻¹ from rfl,
      mul_left_comm, ← Real.exp_add, hexp_sum, Real.exp_add, ← mul_assoc]
  rw [hH_eq]
  have hinner_v : ∀ q : ℝ, Integrable (fun v : ℝ ↦ H (q, v)) ∧
      ∫ v : ℝ, H (q, v) = Z⁻¹ * Real.exp (-bq * q ^ 2) * Real.sqrt (Real.pi / bv) := by
    intro q
    refine ⟨((integrable_exp_neg_mul_sq hbv).comp_sub_right (β * p.a / p.m * q)).const_mul
      (Z⁻¹ * Real.exp (-bq * q ^ 2)), ?_⟩
    dsimp [H]
    rw [integral_const_mul, integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-bv * v ^ 2)),
      integral_gaussian]
  have houter_q :
      Integrable (fun q : ℝ ↦ Z⁻¹ * Real.exp (-bq * q ^ 2) * Real.sqrt (Real.pi / bv)) :=
    ((integrable_exp_neg_mul_sq hbq).const_mul Z⁻¹).mul_const _
  have hint_prod : Integrable H volume := by
    rw [Measure.volume_eq_prod,
      integrable_prod_iff (by fun_prop : Continuous H).aestronglyMeasurable]
    refine ⟨ae_of_all _ fun q ↦ (hinner_v q).1, houter_q.congr (ae_of_all _ fun q ↦ ?_)⟩
    have hnorm : (fun v : ℝ ↦ ‖H (q, v)‖) = fun v : ℝ ↦ H (q, v) := by
      ext v; exact Real.norm_of_nonneg (by dsimp [H]; positivity)
    dsimp only; rw [hnorm, (hinner_v q).2]
  refine ⟨hint_prod, ?_⟩
  rw [Measure.volume_eq_prod, integral_prod H hint_prod]
  have hcongr_q : (fun q : ℝ ↦ ∫ v : ℝ, H (q, v)) =
      fun q : ℝ ↦ (Z⁻¹ * Real.sqrt (Real.pi / bv)) * Real.exp (-bq * q ^ 2) := by
    ext q; rw [(hinner_v q).2]; ring
  rw [hcongr_q, integral_const_mul, integral_gaussian]
  have h1 : Real.sqrt (Real.pi / bv) * Real.sqrt (Real.pi / bq) =
      Real.sqrt (Real.pi / bv * (Real.pi / bq)) :=
    (Real.sqrt_mul (by positivity) (Real.pi / bq)).symm
  have hquot : Real.pi / bv * (Real.pi / bq) = Z ^ 2 / (1 + p.α ^ 2 * (β - β ^ 2)) := by
    dsimp [bv, bq]
    rw [show Z = partitionFunction p.toOscillatorParams from rfl, partitionFunction_def]
    field_simp [hm.ne', hk₀.ne', hT.ne', hβ.ne']; rw [Real.sq_sqrt (mul_pos hm hk₀).le]
  rw [mul_assoc Z⁻¹, h1, hquot, Real.sqrt_div (sq_nonneg Z), Real.sqrt_sq hZ.le]
  field_simp [hZ.ne', (Real.sqrt_pos.mpr hβ).ne']

/-- **Distributional uniqueness theorem** (Eqs. 21–24, A1): for $a \ne 0$, the pushforward of the
canonical phase-space Boltzmann–Gibbs equilibrium measure $\rho_0(q, v)\,dq\,dv$ under the
delta-protocol microscopic work observable $W(q, v) = \frac{a^2}{2m}q^2 - a q v$ equals the
absolutely continuous Borel measure on $\mathbb{R}$ with density $f(W)$. -/
theorem map_deltaMicroWork_eqPhaseMeasure_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    (eqPhaseMeasure p.toOscillatorParams).map (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) =
      volume.withDensity fun W : ℝ ↦ ENNReal.ofReal (deltaWorkPDF p W) := by
  have hm := p.hm; have hk₀ := p.hk₀; have hT := p.hT; have hα := p.alpha_ne_zero ha
  set μ : Measure ℝ :=
    (eqPhaseMeasure p.toOscillatorParams).map (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2)
  set ν : Measure ℝ := volume.withDensity fun W : ℝ ↦ ENNReal.ofReal (deltaWorkPDF p W)
  have hW_meas : Measurable (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) := by
    rw [show (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) =
      fun qv : ℝ × ℝ ↦ p.a ^ 2 / (2 * p.m) * qv.1 ^ 2 - p.a * qv.1 * qv.2 from
      funext fun qv ↦ deltaMicroWork_def p qv.1 qv.2]; fun_prop
  have hρ_nonneg : ∀ qv : ℝ × ℝ, 0 ≤ eqPhaseDensity p.toOscillatorParams qv := fun qv ↦ by
    rw [eqPhaseDensity_def, partitionFunction_def]; positivity
  have hρ_meas : Measurable (fun qv : ℝ × ℝ ↦
      ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)) := by
    refine Measurable.ennreal_ofReal ?_
    rw [funext (eqPhaseDensity_def p.toOscillatorParams)]; fun_prop
  have hf_meas : Measurable (fun W : ℝ ↦ ENNReal.ofReal (deltaWorkPDF p W)) :=
    (measurable_deltaWorkPDF p).ennreal_ofReal
  have hμ_lap : ∀ β ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α),
      Integrable (fun W : ℝ ↦ Real.exp (-(β / p.T) * W)) μ ∧
        ∫ W : ℝ, Real.exp (-(β / p.T) * W) ∂μ = 1 / Real.sqrt (1 + p.α ^ 2 * (β - β ^ 2)) := by
    intro β hβ
    obtain ⟨hint_qv, hval_qv⟩ := eqPhaseDensity_integrable_and_bilateralLaplace p
      ((one_add_sq_mul_sub_sq_pos_iff hα β).mpr hβ)
    have hcont_exp : Continuous (fun W : ℝ ↦ Real.exp (-(β / p.T) * W)) := by fun_prop
    have hcongr_fn : (fun qv : ℝ × ℝ ↦
        (ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)).toReal •
          Real.exp (-(β / p.T) * deltaMicroWork p qv.1 qv.2)) =
        fun qv : ℝ × ℝ ↦ Real.exp (-(β / p.T) * deltaMicroWork p qv.1 qv.2) *
          eqPhaseDensity p.toOscillatorParams qv := by
      ext qv; rw [smul_eq_mul, ENNReal.toReal_ofReal (hρ_nonneg qv), mul_comm]
    refine ⟨?_, ?_⟩
    · rw [show μ = (eqPhaseMeasure p.toOscillatorParams).map
          (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) from rfl,
        eqPhaseMeasure_def,
        integrable_map_measure hcont_exp.aestronglyMeasurable hW_meas.aemeasurable,
        integrable_withDensity_iff_integrable_smul' hρ_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hint_qv.congr (ae_of_all _ fun qv ↦ (congrFun hcongr_fn qv).symm)
    · rw [show μ = (eqPhaseMeasure p.toOscillatorParams).map
          (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) from rfl,
        eqPhaseMeasure_def,
        integral_map hW_meas.aemeasurable hcont_exp.aestronglyMeasurable,
        integral_withDensity_eq_integral_toReal_smul hρ_meas
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr_fn, hval_qv]
  have hν_lap : ∀ β ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α),
      Integrable (fun W : ℝ ↦ Real.exp (-(β / p.T) * W)) ν ∧
        ∫ W : ℝ, Real.exp (-(β / p.T) * W) ∂ν = 1 / Real.sqrt (1 + p.α ^ 2 * (β - β ^ 2)) := by
    intro β hβ
    obtain ⟨hint_W, hval_W⟩ := integrable_and_integral_exp_neg_mul_deltaWorkPDF p ha hβ
    have hcongr_fn : (fun W : ℝ ↦ (ENNReal.ofReal (deltaWorkPDF p W)).toReal •
        Real.exp (-(β / p.T) * W)) =
        fun W : ℝ ↦ Real.exp (-(β / p.T) * W) * deltaWorkPDF p W := by
      ext W; rw [smul_eq_mul, ENNReal.toReal_ofReal (deltaWorkPDF_nonneg p W), mul_comm]
    refine ⟨?_, ?_⟩
    · dsimp [ν]; rw [integrable_withDensity_iff_integrable_smul' hf_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr_fn]; exact hint_W
    · dsimp [ν]; rw [integral_withDensity_eq_integral_toReal_smul hf_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr_fn, hval_W]
  set β₁ : ℝ := bromwichLowerRoot p.α / 2; set β₂ : ℝ := bromwichUpperRoot p.α / 2
  have h1_neg := bromwichLowerRoot_neg hα; have h2_pos := bromwichUpperRoot_pos p.α
  have hβ₁_mem : β₁ ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α) :=
    ⟨by dsimp [β₁]; linarith, by dsimp [β₁]; linarith⟩
  have hβ₂_mem : β₂ ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α) :=
    ⟨by dsimp [β₂]; linarith, by dsimp [β₂]; linarith⟩
  have hab : β₁ / p.T < β₂ / p.T := div_lt_div_of_pos_right (by dsimp [β₁, β₂]; linarith) hT
  refine eq_of_bilateralLaplace_eq_on_Ioo hab (hμ_lap β₁ hβ₁_mem).1 (hμ_lap β₂ hβ₂_mem).1
    (hν_lap β₁ hβ₁_mem).1 (hν_lap β₂ hβ₂_mem).1 fun t ht ↦ ?_
  have htT_mem : t * p.T ∈ Ioo (bromwichLowerRoot p.α) (bromwichUpperRoot p.α) :=
    ⟨by have h1 : β₁ < t * p.T := (div_lt_iff₀ hT).mp ht.1; dsimp [β₁] at h1; linarith,
     by have h2 : t * p.T < β₂ := (lt_div_iff₀ hT).mp ht.2; dsimp [β₂] at h2; linarith⟩
  rw [show t = (t * p.T) / p.T by field_simp [hT.ne'],
    (hμ_lap (t * p.T) htT_mem).2, (hν_lap (t * p.T) htT_mem).2]

/-- General $n$-th moment recovery $\mu_n = \int_{-\infty}^\infty W^n f(W)\,dW =
T^n \frac{d^n}{dt^n} M_w(t)\big|_{t=0}$ from the work PDF $f(W)$ for $a \ne 0$
(Section 2, lines 282–283 of `arXiv:2402.12124v1`). -/
theorem integral_pow_mul_deltaWorkPDF_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) (n : ℕ) :
    Integrable (fun W : ℝ ↦ W ^ n * deltaWorkPDF p W) ∧
      ∫ W : ℝ, W ^ n * deltaWorkPDF p W = p.T ^ n * iteratedDeriv n (workMGF p.α) 0 := by
  obtain ⟨hint_qv, hval_qv⟩ := integral_deltaMicroWork_pow_eq p n
  have hW_meas : Measurable (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) := by
    rw [show (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2) =
      fun qv : ℝ × ℝ ↦ p.a ^ 2 / (2 * p.m) * qv.1 ^ 2 - p.a * qv.1 * qv.2 from
      funext fun qv ↦ deltaMicroWork_def p qv.1 qv.2]; fun_prop
  have hρ_meas : Measurable (fun qv : ℝ × ℝ ↦
      ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)) :=
    (measurable_eqPhaseDensity p.toOscillatorParams).ennreal_ofReal
  have hf_meas : Measurable (fun W : ℝ ↦ ENNReal.ofReal (deltaWorkPDF p W)) :=
    (measurable_deltaWorkPDF p).ennreal_ofReal
  have hcongr_qv : (fun qv : ℝ × ℝ ↦
      (ENNReal.ofReal (eqPhaseDensity p.toOscillatorParams qv)).toReal •
        deltaMicroWork p qv.1 qv.2 ^ n) =
      fun qv ↦ deltaMicroWork p qv.1 qv.2 ^ n * eqPhaseDensity p.toOscillatorParams qv := by
    ext qv
    rw [smul_eq_mul, ENNReal.toReal_ofReal (eqPhaseDensity_nonneg p.toOscillatorParams qv),
      mul_comm]
  have hcongr_W : (fun W : ℝ ↦ (ENNReal.ofReal (deltaWorkPDF p W)).toReal • (W ^ n)) =
      fun W ↦ W ^ n * deltaWorkPDF p W := by
    ext W; rw [smul_eq_mul, ENNReal.toReal_ofReal (deltaWorkPDF_nonneg p W), mul_comm]
  have hmap := map_deltaMicroWork_eqPhaseMeasure_eq p ha
  have hpow_cont : Continuous (fun W : ℝ ↦ W ^ n) := continuous_pow n
  have hint_map : Integrable (fun W : ℝ ↦ W ^ n)
      ((eqPhaseMeasure p.toOscillatorParams).map
        (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2)) := by
    rw [integrable_map_measure hpow_cont.aestronglyMeasurable hW_meas.aemeasurable,
      eqPhaseMeasure_def, integrable_withDensity_iff_integrable_smul' hρ_meas
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simpa only [Function.comp_def, hcongr_qv] using hint_qv
  rw [hmap, integrable_withDensity_iff_integrable_smul' hf_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), hcongr_W] at hint_map
  refine ⟨hint_map, ?_⟩
  calc ∫ W : ℝ, W ^ n * deltaWorkPDF p W
    _ = ∫ W : ℝ, (ENNReal.ofReal (deltaWorkPDF p W)).toReal • (W ^ n) := by
          rw [← hcongr_W]
    _ = ∫ W : ℝ, W ^ n ∂(volume.withDensity fun W : ℝ ↦ ENNReal.ofReal (deltaWorkPDF p W)) :=
          (integral_withDensity_eq_integral_toReal_smul hf_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun W : ℝ ↦ W ^ n)).symm
    _ = ∫ W : ℝ, W ^ n ∂((eqPhaseMeasure p.toOscillatorParams).map
          (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2)) := by rw [← hmap]
    _ = ∫ qv : ℝ × ℝ, deltaMicroWork p qv.1 qv.2 ^ n ∂(eqPhaseMeasure p.toOscillatorParams) :=
          integral_map hW_meas.aemeasurable hpow_cont.aestronglyMeasurable
    _ = ∫ qv : ℝ × ℝ, deltaMicroWork p qv.1 qv.2 ^ n * eqPhaseDensity p.toOscillatorParams qv := by
          rw [eqPhaseMeasure_def, integral_withDensity_eq_integral_toReal_smul hρ_meas
            (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)
            (fun qv : ℝ × ℝ ↦ deltaMicroWork p qv.1 qv.2 ^ n), hcongr_qv]
    _ = p.T ^ n * iteratedDeriv n (workMGF p.α) 0 := hval_qv

/-- Recovery of the first work moment $\int_{-\infty}^\infty W f(W)\,dW = \mu_1 = \mu$ from
$f(W)$ (Section 2, lines 282–283 and Eq. 17a). -/
theorem integral_pow_one_mul_deltaWorkPDF_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∫ W : ℝ, W ^ 1 * deltaWorkPDF p W = deltaMeanWork p :=
  (integral_pow_mul_deltaWorkPDF_eq p ha 1).2.trans (delta_moment_one_eq p)

/-- Recovery of the second work moment $\int_{-\infty}^\infty W^2 f(W)\,dW = \mu_2 =
2 T \mu + 3\mu^2$ from $f(W)$ (Section 2, lines 282–283 and Eq. 17b). -/
theorem integral_pow_two_mul_deltaWorkPDF_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∫ W : ℝ, W ^ 2 * deltaWorkPDF p W = (p.α ^ 2 + 3 / 4 * p.α ^ 4) * p.T ^ 2 ∧
      ∫ W : ℝ, W ^ 2 * deltaWorkPDF p W = 2 * p.T * deltaMeanWork p + 3 * deltaMeanWork p ^ 2 := by
  have h := (integral_pow_mul_deltaWorkPDF_eq p ha 2).2
  exact ⟨h.trans (delta_moment_two_eq p).1, h.trans ((delta_moment_two_eq p).1.trans
    (delta_moment_two_eq p).2)⟩

/-- Recovery of the third work moment $\int_{-\infty}^\infty W^3 f(W)\,dW = \mu_3 =
18 T \mu^2 + 15\mu^3$ from $f(W)$ (Section 2, lines 282–283 and Eq. 17c). -/
theorem integral_pow_three_mul_deltaWorkPDF_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∫ W : ℝ, W ^ 3 * deltaWorkPDF p W = (9 / 2 * p.α ^ 4 + 15 / 8 * p.α ^ 6) * p.T ^ 3 ∧
      ∫ W : ℝ, W ^ 3 * deltaWorkPDF p W =
        18 * p.T * deltaMeanWork p ^ 2 + 15 * deltaMeanWork p ^ 3 := by
  have h := (integral_pow_mul_deltaWorkPDF_eq p ha 3).2
  exact ⟨h.trans (delta_moment_three_eq p).1, h.trans ((delta_moment_three_eq p).1.trans
    (delta_moment_three_eq p).2)⟩

/-- Recovery of the fourth work moment $\int_{-\infty}^\infty W^4 f(W)\,dW = \mu_4 =
36 T^2\mu^2 + 180 T\mu^3 + 105\mu^4$ from $f(W)$ (Section 2, lines 282–283 and Eq. 17d). -/
theorem integral_pow_four_mul_deltaWorkPDF_eq (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    ∫ W : ℝ, W ^ 4 * deltaWorkPDF p W =
        (9 * p.α ^ 4 + 45 / 2 * p.α ^ 6 + 105 / 16 * p.α ^ 8) * p.T ^ 4 ∧
      ∫ W : ℝ, W ^ 4 * deltaWorkPDF p W =
        36 * p.T ^ 2 * deltaMeanWork p ^ 2 + 180 * p.T * deltaMeanWork p ^ 3 +
          105 * deltaMeanWork p ^ 4 := by
  have h := (integral_pow_mul_deltaWorkPDF_eq p ha 4).2
  exact ⟨h.trans (delta_moment_four_eq p).1, h.trans ((delta_moment_four_eq p).1.trans
    (delta_moment_four_eq p).2)⟩

/-! ### 5. Origin Singularity, Asymmetry & Asymptotic Tails (Eqs. 26–29) -/

/-- Divergence $K_0(x) \to +\infty$ as $x \to 0^+$. -/
theorem tendsto_besselK_zero_nhdsWithin_zero_atTop :
    Tendsto (Real.besselK 0) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]; intro M
  set L : ℝ := max M 0 + 1; have hL : 0 < L := by dsimp [L]; linarith [le_max_right M 0]
  have hlim : Tendsto (fun x : ℝ ↦ L * Real.exp (-x * Real.cosh L)) (nhdsWithin 0 (Ioi 0))
      (nhds L) := by
    simpa using ((by fun_prop : Continuous fun x : ℝ ↦ L * Real.exp (-x * Real.cosh L)).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [hlim (Ioi_mem_nhds (by dsimp [L]; linarith [le_max_left M 0] : M < L)),
    self_mem_nhdsWithin] with x hxM (hx0 : 0 < x)
  have hint_Ioi : IntegrableOn (fun u : ℝ ↦ Real.exp (-x * Real.cosh u)) (Ioi 0) := by
    simpa using Real.integrableOn_exp_neg_mul_cosh_mul_cosh 0 hx0
  have hmono : ∀ u ∈ Ioo (0 : ℝ) L, Real.exp (-x * Real.cosh L) ≤ Real.exp (-x * Real.cosh u) := by
    intro u hu; refine Real.exp_le_exp.mpr ?_
    have he1 : Real.exp L * Real.exp (-(u + L)) = Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; ring
    have he2 : Real.exp u * Real.exp (-(u + L)) = Real.exp (-L) := by
      rw [← Real.exp_add]; congr 1; ring
    have hdiff : Real.cosh L - Real.cosh u =
        (Real.exp L - Real.exp u) * (1 - Real.exp (-(u + L))) / 2 := by
      rw [Real.cosh_eq, Real.cosh_eq]; linear_combination (he1 - he2) / 2
    have h1 : 0 ≤ Real.exp L - Real.exp u := sub_nonneg.mpr (Real.exp_le_exp.mpr hu.2.le)
    have h2 : 0 ≤ 1 - Real.exp (-(u + L)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [hu.1, hL]))
    nlinarith [mul_nonneg h1 h2]
  have hint_sub : ∫ u in Ioo (0 : ℝ) L, Real.exp (-x * Real.cosh u) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-x * Real.cosh u) :=
    setIntegral_mono_set hint_Ioi (ae_of_all _ fun u ↦ Real.exp_nonneg _)
      (Eventually.of_forall fun u hu ↦ hu.1)
  have hconst : ∫ _ in Ioo (0 : ℝ) L, Real.exp (-x * Real.cosh L) =
      L * Real.exp (-x * Real.cosh L) := by
    rw [setIntegral_const, smul_eq_mul]; simp [Measure.real, Real.volume_Ioo, hL.le]
  have h1 : L * Real.exp (-x * Real.cosh L) ≤
      ∫ u in Ioo (0 : ℝ) L, Real.exp (-x * Real.cosh u) := by
    rw [← hconst]; exact setIntegral_mono_on (integrableOn_const (by simp))
      (hint_Ioi.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo hmono
  have hlow : L * Real.exp (-x * Real.cosh L) ≤ Real.besselK 0 x := by
    rw [Real.besselK_def]; simp only [zero_mul, Real.cosh_zero, mul_one]; exact h1.trans hint_sub
  linarith [mem_Ioi.mp hxM]

/-- Two-sided origin singularity $f(W) \to +\infty$ as $W \to 0$ ($W \ne 0$, Section 2,
Fig. 1). -/
theorem tendsto_deltaWorkPDF_nhdsWithin_zero_atTop (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    Tendsto (fun W : ℝ ↦ deltaWorkPDF p W) (nhdsWithin 0 {0}ᶜ) atTop := by
  have hα := p.alpha_ne_zero ha
  have hc : 0 < p.Δ / (2 * p.T) := div_pos (deltaParam_pos p.α) (mul_pos zero_lt_two p.hT)
  have harg : Tendsto (fun W : ℝ ↦ p.Δ / (2 * p.T) * |W|) (nhdsWithin 0 {0}ᶜ)
      (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using ((by fun_prop : Continuous fun W : ℝ ↦ p.Δ / (2 * p.T) * |W|).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with W (hW : W ≠ 0)
      rw [mem_Ioi]; exact mul_pos hc (abs_pos.mpr hW)
  have hpref : Tendsto (fun W : ℝ ↦ (1 / (Real.pi * |p.α| * p.T)) * Real.exp (W / (2 * p.T)))
      (nhdsWithin 0 {0}ᶜ) (nhds (1 / (Real.pi * |p.α| * p.T))) := by
    simpa using ((by fun_prop : Continuous fun W : ℝ ↦
      (1 / (Real.pi * |p.α| * p.T)) * Real.exp (W / (2 * p.T))).continuousAt
      (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpref_pos : 0 < 1 / (Real.pi * |p.α| * p.T) :=
    div_pos one_pos (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr hα)) p.hT)
  exact (hpref.pos_mul_atTop hpref_pos (tendsto_besselK_zero_nhdsWithin_zero_atTop.comp harg)).congr
    fun W ↦ by rw [deltaWorkPDF_def]; rfl

/-- Exact fluctuation asymmetry $f(-W) = e^{-W/T} f(W)$ for all $W \in \mathbb{R}$. -/
theorem deltaWorkPDF_neg_eq (p : DeltaProtocolParams) (W : ℝ) :
    deltaWorkPDF p (-W) = Real.exp (-W / p.T) * deltaWorkPDF p W := by
  rw [deltaWorkPDF_def, deltaWorkPDF_def, abs_neg]
  have hexp : Real.exp (-W / (2 * p.T)) = Real.exp (-W / p.T) * Real.exp (W / (2 * p.T)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Strict asymmetry $f(-W) < f(W)$ for all $W > 0$ when $a \ne 0$. -/
theorem deltaWorkPDF_neg_lt_pos (p : DeltaProtocolParams) (ha : p.a ≠ 0) {W : ℝ} (hW : 0 < W) :
    deltaWorkPDF p (-W) < deltaWorkPDF p W := by
  have hα := p.alpha_ne_zero ha
  have hf_pos : 0 < deltaWorkPDF p W := by
    rw [deltaWorkPDF_def]
    refine mul_pos (mul_pos ?_ (Real.exp_pos _)) (Real.besselK_pos 0 ?_)
    · exact div_pos one_pos (mul_pos (mul_pos Real.pi_pos (abs_pos.mpr hα)) p.hT)
    · exact mul_pos (div_pos (deltaParam_pos p.α) (mul_pos zero_lt_two p.hT)) (abs_pos.mpr hW.ne')
  rw [deltaWorkPDF_neg_eq]
  have hexp_lt : Real.exp (-W / p.T) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_lt_zero.mpr hW) p.hT)
  nlinarith

private noncomputable def besselAsympSub (x u : ℝ) : ℝ := Real.sqrt (2 * x) * Real.sinh (u / 2)

private lemma besselAsympSub_image_Ioi {x : ℝ} (hx : 0 < x) :
    besselAsympSub x '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
  ext y; simp only [mem_image, mem_Ioi, besselAsympSub]
  have hsx : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (mul_pos zero_lt_two hx)
  constructor
  · rintro ⟨u, hu, rfl⟩; exact mul_pos hsx (sinh_pos_of_pos' (half_pos hu))
  · intro hy
    set s : ℝ := y / Real.sqrt (2 * x); have hs : 0 < s := div_pos hy hsx
    set z : ℝ := s + Real.sqrt (s ^ 2 + 1)
    have hsq1 : 1 < Real.sqrt (s ^ 2 + 1) := Real.lt_sqrt_of_sq_lt (by nlinarith)
    have hz1 : 1 < z := by dsimp [z]; linarith
    refine ⟨2 * Real.log z, mul_pos zero_lt_two (Real.log_pos hz1), ?_⟩
    have hz_pos : 0 < z := zero_lt_one.trans hz1
    have hinv : z⁻¹ = Real.sqrt (s ^ 2 + 1) - s := by
      refine inv_eq_of_mul_eq_one_right ?_; dsimp [z]
      calc (s + Real.sqrt (s ^ 2 + 1)) * (Real.sqrt (s ^ 2 + 1) - s)
        _ = Real.sqrt (s ^ 2 + 1) ^ 2 - s ^ 2 := by ring
        _ = (s ^ 2 + 1) - s ^ 2 := by rw [Real.sq_sqrt (by positivity)]
        _ = 1 := by ring
    have hsinh : Real.sinh (2 * Real.log z / 2) = s := by
      rw [mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_eq, Real.exp_neg, Real.exp_log hz_pos, hinv]
      dsimp [z]; ring
    rw [hsinh]; dsimp [s]; field_simp [hsx.ne']

private lemma besselAsympSub_injOn {x : ℝ} (hx : 0 < x) :
    InjOn (besselAsympSub x) (Ioi (0 : ℝ)) := by
  intro u₁ _ u₂ _ h; unfold besselAsympSub at h
  have hsx : Real.sqrt (2 * x) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos zero_lt_two hx)).ne'
  linarith [Real.sinh_injective (mul_left_cancel₀ hsx h)]

private lemma hasDerivAt_besselAsympSub (x u : ℝ) :
    HasDerivAt (besselAsympSub x) (Real.sqrt (2 * x) / 2 * Real.cosh (u / 2)) u := by
  unfold besselAsympSub
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (t / 2)) (Real.cosh (u / 2) * (1 / 2)) u :=
    (Real.hasDerivAt_sinh (u / 2)).comp (h := fun t : ℝ ↦ t / 2) u ((hasDerivAt_id u).div_const 2)
  exact (hd.const_mul (Real.sqrt (2 * x))).congr_deriv (by ring)

private lemma cosh_sub_one_eq_two_mul_sq_sinh (u : ℝ) :
    Real.cosh u - 1 = 2 * Real.sinh (u / 2) ^ 2 := by
  have h1 : Real.cosh u = Real.cosh (u / 2 + u / 2) := by ring_nf
  rw [h1, Real.cosh_add]; linear_combination Real.cosh_sq_sub_sinh_sq (u / 2)

private lemma exp_mul_besselK_zero_eq_integral {x : ℝ} (hx : 0 < x) :
    Real.exp x * Real.besselK 0 x = Real.sqrt (2 / x) *
      ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) / Real.sqrt (1 + y ^ 2 / (2 * x)) := by
  have hint0 : Real.exp x * Real.besselK 0 x =
      ∫ u in Ioi (0 : ℝ), Real.exp (-x * (Real.cosh u - 1)) := by
    rw [Real.besselK_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [zero_mul, Real.cosh_zero, mul_one, ← Real.exp_add]; congr 1; ring
  have hsub : ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) / Real.sqrt (1 + y ^ 2 / (2 * x)) =
      ∫ u in Ioi (0 : ℝ), |(Real.sqrt (2 * x) / 2 * Real.cosh (u / 2))| •
        (Real.exp (-besselAsympSub x u ^ 2) /
          Real.sqrt (1 + besselAsympSub x u ^ 2 / (2 * x))) := by
    have himg := integral_image_eq_integral_abs_deriv_smul
      (f := besselAsympSub x) (f' := fun u ↦ Real.sqrt (2 * x) / 2 * Real.cosh (u / 2))
      (g := fun y ↦ Real.exp (-y ^ 2) / Real.sqrt (1 + y ^ 2 / (2 * x)))
      measurableSet_Ioi (fun u _ ↦ (hasDerivAt_besselAsympSub x u).hasDerivWithinAt)
      (besselAsympSub_injOn hx)
    rwa [besselAsympSub_image_Ioi hx] at himg
  rw [hint0, hsub, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  have hsx : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (mul_pos zero_lt_two hx)
  have hd_pos : 0 < Real.sqrt (2 * x) / 2 * Real.cosh (u / 2) :=
    mul_pos (half_pos hsx) (Real.cosh_pos _)
  rw [smul_eq_mul, abs_of_pos hd_pos]
  have hy_sq : besselAsympSub x u ^ 2 / (2 * x) = Real.sinh (u / 2) ^ 2 := by
    unfold besselAsympSub; rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two hx).le]
    field_simp [hx.ne']
  have hsqrt_cosh : Real.sqrt (1 + besselAsympSub x u ^ 2 / (2 * x)) = Real.cosh (u / 2) := by
    rw [hy_sq, show 1 + Real.sinh (u / 2) ^ 2 = Real.cosh (u / 2) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (u / 2)], Real.sqrt_sq (Real.cosh_pos _).le]
  have hexp_arg : -besselAsympSub x u ^ 2 = -x * (Real.cosh u - 1) := by
    unfold besselAsympSub
    rw [mul_pow, Real.sq_sqrt (mul_pos zero_lt_two hx).le, cosh_sub_one_eq_two_mul_sq_sinh]; ring
  rw [hsqrt_cosh, hexp_arg]; field_simp [(Real.cosh_pos _).ne']
  calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq zero_le_two).symm
    _ = Real.sqrt (2 / x * (x * 2)) := by congr 1; field_simp [hx.ne']
    _ = Real.sqrt (2 / x) * Real.sqrt (x * 2) := Real.sqrt_mul (by positivity) _

/-- Large-argument asymptotic $K_0(x) / (\sqrt{\pi / (2 x)}\, e^{-x}) \to 1$ as $x \to +\infty$
(Section 2). -/
theorem tendsto_besselK_zero_asymp :
    Tendsto (fun x : ℝ ↦ Real.besselK 0 x / (Real.sqrt (Real.pi / (2 * x)) * Real.exp (-x)))
      atTop (nhds 1) := by
  let I : ℝ → ℝ := fun x ↦
    ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) / Real.sqrt (1 + y ^ 2 / (2 * x))
  have hint_gauss : ∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  have hdom_univ : Integrable (fun y : ℝ ↦ Real.exp (-y ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have htend_int : Tendsto I atTop (nhds (∫ y in Ioi (0 : ℝ), Real.exp (-y ^ 2))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun y : ℝ ↦ Real.exp (-y ^ 2)) ?_ ?_ hdom_univ.integrableOn ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hne : ∀ y : ℝ, Real.sqrt (1 + y ^ 2 / (2 * x)) ≠ 0 := fun y ↦ by
        have hpos : 0 < 1 + y ^ 2 / (2 * x) := by positivity
        exact (Real.sqrt_pos.mpr hpos).ne'
      exact ((Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).div
        ((continuous_const.add ((continuous_pow 2).div_const (2 * x))).sqrt)
        hne).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      refine ae_of_all _ fun y ↦ ?_
      have hge1 : 1 ≤ Real.sqrt (1 + y ^ 2 / (2 * x)) :=
        Real.one_le_sqrt.mpr (by linarith [div_nonneg (sq_nonneg y) (mul_pos zero_lt_two hx).le])
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _))]
      exact div_le_self (Real.exp_nonneg _) hge1
    · refine ae_of_all _ fun y ↦ ?_
      have hdiv : Tendsto (fun x : ℝ ↦ y ^ 2 / (2 * x)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop zero_lt_two)
      have h1 : Tendsto (fun x : ℝ ↦ Real.sqrt (1 + y ^ 2 / (2 * x))) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hdiv).sqrt
      simpa [Pi.div_def] using tendsto_const_nhds.div h1 one_ne_zero
  have hscaled : Tendsto (fun x : ℝ ↦ (2 / Real.sqrt Real.pi) * I x) atTop (nhds 1) := by
    have hmul := htend_int.const_mul (2 / Real.sqrt Real.pi); rw [hint_gauss] at hmul
    have h1 : (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) = 1 := by
      field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    rwa [h1] at hmul
  refine hscaled.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx; dsimp [I]
  rw [Real.exp_neg, div_mul_eq_div_div, div_inv_eq_mul, mul_comm _ (Real.exp x),
    ← mul_div_assoc, exp_mul_besselK_zero_eq_integral hx]
  have hpref : Real.sqrt (2 / x) / Real.sqrt (Real.pi / (2 * x)) = 2 / Real.sqrt Real.pi := by
    rw [← Real.sqrt_div (by positivity),
      show (2 / x) / (Real.pi / (2 * x)) = 2 ^ 2 / Real.pi by field_simp [hx.ne', Real.pi_pos.ne'],
      Real.sqrt_div (by positivity), Real.sqrt_sq zero_le_two]
  rw [← hpref]; ring

/-- Large positive-$W$ asymptotic tail $f(W) / f_{\mathrm{asymp},+}(W) \to 1$ as $W \to +\infty$
(Eq. 26). -/
theorem tendsto_deltaWorkPDF_div_asympPos (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    Tendsto (fun W : ℝ ↦ deltaWorkPDF p W / deltaWorkAsympPos p W) atTop (nhds 1) := by
  have hα := p.alpha_ne_zero ha
  have hΔ : 0 < p.Δ := deltaParam_pos p.α; have hπ := Real.pi_pos; have hT := p.hT
  have hc : 0 < p.Δ / (2 * p.T) := div_pos hΔ (mul_pos zero_lt_two hT)
  refine (tendsto_besselK_zero_asymp.comp (tendsto_id.const_mul_atTop hc)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with W hW
  dsimp [Function.comp_def]; rw [deltaWorkPDF_def, deltaWorkAsympPos_def, abs_of_pos hW]
  have hexp : Real.exp (W / (2 * p.T)) / Real.exp (-(p.Δ - 1) / (2 * p.T) * W) =
      (Real.exp (-(p.Δ / (2 * p.T) * W)))⁻¹ := by
    rw [Real.exp_neg, inv_inv, ← Real.exp_sub]; congr 1; ring
  have hsqrt : Real.sqrt (p.Δ * Real.pi * p.T * W) / (Real.pi * p.T) =
      (Real.sqrt (Real.pi / (2 * (p.Δ / (2 * p.T) * W))))⁻¹ := by
    have hpos : 0 < Real.pi * p.T := mul_pos hπ hT
    rw [(Real.sqrt_sq hpos.le).symm, ← Real.sqrt_div (by positivity), ← Real.sqrt_inv]
    congr 1; field_simp [hpos.ne', hΔ.ne', hW.ne', hT.ne']
  have hsq_pos : 0 < p.Δ * Real.pi * p.T * W := by positivity
  calc Real.besselK 0 (p.Δ / (2 * p.T) * W) /
        (Real.sqrt (Real.pi / (2 * (p.Δ / (2 * p.T) * W))) * Real.exp (-(p.Δ / (2 * p.T) * W)))
    _ = (Real.sqrt (p.Δ * Real.pi * p.T * W) / (Real.pi * p.T)) *
          (Real.exp (W / (2 * p.T)) / Real.exp (-(p.Δ - 1) / (2 * p.T) * W)) *
          Real.besselK 0 (p.Δ / (2 * p.T) * W) := by rw [hsqrt, hexp]; ring
    _ = (1 / (Real.pi * |p.α| * p.T)) * Real.exp (W / (2 * p.T)) *
          Real.besselK 0 (p.Δ / (2 * p.T) * W) /
          ((1 / (|p.α| * Real.sqrt (p.Δ * Real.pi * p.T * W))) *
            Real.exp (-(p.Δ - 1) / (2 * p.T) * W)) := by
          field_simp [(abs_pos.mpr hα).ne', hπ.ne', hT.ne', (Real.sqrt_pos.mpr hsq_pos).ne']

/-- Large negative-$W$ asymptotic tail $f(W) / f_{\mathrm{asymp},-}(W) \to 1$ as $W \to -\infty$
(Eq. 27). -/
theorem tendsto_deltaWorkPDF_div_asympNeg (p : DeltaProtocolParams) (ha : p.a ≠ 0) :
    Tendsto (fun W : ℝ ↦ deltaWorkPDF p W / deltaWorkAsympNeg p W) atBot (nhds 1) := by
  refine ((tendsto_deltaWorkPDF_div_asympPos p ha).comp tendsto_neg_atBot_atTop).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with W hW
  dsimp [Function.comp_def]
  rw [deltaWorkPDF_def, deltaWorkPDF_def, deltaWorkAsympPos_def, deltaWorkAsympNeg_def,
    abs_neg, abs_of_neg hW]
  have hα_pos : 0 < |p.α| := abs_pos.mpr (p.alpha_ne_zero ha)
  have hΔ : 0 < p.Δ := deltaParam_pos p.α; have hT := p.hT
  have hpos : 0 < p.Δ * Real.pi * p.T * -W :=
    mul_pos (mul_pos (mul_pos hΔ Real.pi_pos) hT) (neg_pos.mpr hW)
  have hden1 : 1 / (|p.α| * Real.sqrt (p.Δ * Real.pi * p.T * -W)) ≠ 0 :=
    one_div_ne_zero (mul_ne_zero hα_pos.ne' (Real.sqrt_pos.mpr hpos).ne')
  field_simp [hden1, Real.exp_ne_zero _]
  have hexp : Real.exp (-(W / (p.T * 2))) * Real.exp (W * (p.Δ + 1) / (p.T * 2)) =
      Real.exp (W * (p.Δ - 1) / (p.T * 2)) * Real.exp (W / (p.T * 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination Real.besselK 0 (-(W * p.Δ / (p.T * 2))) *
    Real.sqrt (-(Real.pi * p.T * W * p.Δ)) * hexp

private lemma tendsto_abs_comap :
    Tendsto (abs : ℝ → ℝ) (comap abs atTop) atTop := tendsto_comap

private lemma eventually_abs_pos_comap :
    ∀ᶠ a : ℝ in comap abs atTop, 0 < |a| :=
  tendsto_abs_comap.eventually (eventually_gt_atTop (0 : ℝ))

/-- Large-perturbation parameter limit $\Delta(a / (m\omega_0)) \to 1$ as $|a| \to \infty$
(Eq. 28). -/
theorem tendsto_deltaParam_abs_atTop (p : OscillatorParams) :
    Tendsto (fun a : ℝ ↦ deltaParam (a / (p.m * p.ω₀))) (comap abs atTop) (nhds 1) := by
  have hmω : 0 < p.m * p.ω₀ := mul_pos p.hm (Real.sqrt_pos.mpr (div_pos p.hk₀ p.hm))
  have hsq_abs : Tendsto (fun a : ℝ ↦ (|a| / (p.m * p.ω₀)) ^ 2) (comap abs atTop) atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_abs_comap.atTop_div_const hmω)
  have hsq : Tendsto (fun a : ℝ ↦ (a / (p.m * p.ω₀)) ^ 2) (comap abs atTop) atTop :=
    hsq_abs.congr fun a ↦ by rw [div_pow, div_pow, sq_abs]
  have hinv : Tendsto (fun a : ℝ ↦ 4 / (a / (p.m * p.ω₀)) ^ 2 + 1)
      (comap abs atTop) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ)).div_atTop hsq).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  rw [funext (fun a ↦ deltaParam_def (a / (p.m * p.ω₀)))]
  simpa using hinv.sqrt

/-- Large-perturbation second-order limit $(\Delta - 1)\alpha^2 \to 2$ as $|a| \to \infty$
(Eq. 28). -/
theorem tendsto_deltaParam_sub_one_mul_sq_abs_atTop (p : OscillatorParams) :
    Tendsto (fun a : ℝ ↦ (deltaParam (a / (p.m * p.ω₀)) - 1) * (a / (p.m * p.ω₀)) ^ 2)
      (comap abs atTop) (nhds 2) := by
  have hmω : 0 < p.m * p.ω₀ := mul_pos p.hm (Real.sqrt_pos.mpr (div_pos p.hk₀ p.hm))
  have h4 : Tendsto (fun a : ℝ ↦ 4 / (deltaParam (a / (p.m * p.ω₀)) + 1))
      (comap abs atTop) (nhds 2) := by
    have h := (tendsto_const_nhds (x := (4 : ℝ))).div
      ((tendsto_deltaParam_abs_atTop p).add (tendsto_const_nhds (x := (1 : ℝ)))) (by norm_num)
    rw [show (4 : ℝ) / (1 + 1) = 2 by norm_num] at h
    exact h
  refine h4.congr' ?_
  filter_upwards [eventually_abs_pos_comap] with a ha
  set α : ℝ := a / (p.m * p.ω₀)
  have hα : α ≠ 0 := div_ne_zero (abs_pos.mp ha) hmω.ne'
  have hΔ_pos : 0 < deltaParam α := deltaParam_pos α
  have hdiff : (deltaParam α - 1) * (deltaParam α + 1) = 4 / α ^ 2 := by
    linear_combination sq_deltaParam α
  calc 4 / (deltaParam α + 1)
    _ = (4 / α ^ 2) * α ^ 2 / (deltaParam α + 1) := by field_simp [hα]
    _ = ((deltaParam α - 1) * (deltaParam α + 1)) * α ^ 2 / (deltaParam α + 1) := by rw [hdiff]
    _ = (deltaParam α - 1) * α ^ 2 := by field_simp [(by linarith : deltaParam α + 1 ≠ 0)]

/-- Large-$|\alpha|$ convergence of the positive-$W$ asymptotic density to the quench form:
$f_{\mathrm{asymp},+}(W) / f_{\mathrm{large},+}(W) \to 1$ as $|a| \to \infty$ for fixed $W > 0$
(Eq. 28 of `arXiv:2402.12124v1`). -/
theorem tendsto_deltaWorkAsympPos_div_largeAlphaPos (p : OscillatorParams) {W : ℝ} (hW : 0 < W) :
    Tendsto (fun a : ℝ ↦
        let pa : DeltaProtocolParams := { p with a := a }
        deltaWorkAsympPos pa W / deltaWorkLargeAlphaPos pa W)
      (comap abs atTop) (nhds 1) := by
  have hm := p.hm; have hk₀ := p.hk₀; have hT := p.hT
  have hmω : 0 < p.m * p.ω₀ := by rw [OscillatorParams.ω₀_def]; positivity
  have hpref : Tendsto (fun a : ℝ ↦ 1 / Real.sqrt (deltaParam (a / (p.m * p.ω₀))))
      (comap abs atTop) (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_deltaParam_abs_atTop p).sqrt
      (by simp : Real.sqrt 1 ≠ 0)
    rw [Real.sqrt_one, div_one] at h
    exact h
  have hexp_arg : Tendsto (fun a : ℝ ↦
      (-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) +
        1 / ((a / (p.m * p.ω₀)) ^ 2 * p.T)) * W) (comap abs atTop) (nhds 0) := by
    have hinv : Tendsto (fun a : ℝ ↦
        (1 - (deltaParam (a / (p.m * p.ω₀)) - 1) * (a / (p.m * p.ω₀)) ^ 2 / 2) /
          ((a / (p.m * p.ω₀)) ^ 2 * p.T)) (comap abs atTop) (nhds 0) := by
      have hnum : Tendsto (fun a : ℝ ↦
          1 - (deltaParam (a / (p.m * p.ω₀)) - 1) * (a / (p.m * p.ω₀)) ^ 2 / 2)
          (comap abs atTop) (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_deltaParam_sub_one_mul_sq_abs_atTop p).div_const 2)
      have hden_abs : Tendsto (fun a : ℝ ↦ (|a| / (p.m * p.ω₀)) ^ 2 * p.T)
          (comap abs atTop) atTop :=
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          (tendsto_abs_comap.atTop_div_const hmω)).atTop_mul_const hT
      have hden : Tendsto (fun a : ℝ ↦ (a / (p.m * p.ω₀)) ^ 2 * p.T)
          (comap abs atTop) atTop :=
        hden_abs.congr fun a ↦ by rw [div_pow, div_pow, sq_abs]
      exact hnum.div_atTop hden
    have h0 := hinv.mul_const W
    rw [zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [eventually_abs_pos_comap] with a ha
    have ha0 : a ≠ 0 := abs_pos.mp ha
    have hω : p.ω₀ ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk₀ hm)).ne'
    field_simp [ha0, hT.ne', hm.ne', hω]
    ring
  have hexp : Tendsto (fun a : ℝ ↦ Real.exp
      ((-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) +
        1 / ((a / (p.m * p.ω₀)) ^ 2 * p.T)) * W)) (comap abs atTop) (nhds 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp hexp_arg
    rw [Real.exp_zero] at h
    exact h
  have hprod : Tendsto (fun a : ℝ ↦ (1 / Real.sqrt (deltaParam (a / (p.m * p.ω₀)))) *
      Real.exp ((-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) +
        1 / ((a / (p.m * p.ω₀)) ^ 2 * p.T)) * W)) (comap abs atTop) (nhds 1) := by
    simpa using hpref.mul hexp
  refine hprod.congr' ?_
  filter_upwards [eventually_abs_pos_comap] with a ha
  dsimp only
  set pa : DeltaProtocolParams := { p with a := a }
  have hα : pa.α = a / (p.m * p.ω₀) := rfl
  have hα0 : pa.α ≠ 0 := by rw [hα]; exact div_ne_zero (abs_pos.mp ha) hmω.ne'
  have hα_abs : 0 < |pa.α| := abs_pos.mpr hα0
  have hΔ : pa.Δ = deltaParam (a / (p.m * p.ω₀)) := rfl
  have hΔ_pos : 0 < deltaParam (a / (p.m * p.ω₀)) := deltaParam_pos _
  have hpaT : pa.T = p.T := rfl
  have hmean_eq : deltaMeanWork pa = |pa.α| ^ 2 / 2 * p.T := by
    rw [deltaMeanWork_def, sq_abs, hα, OscillatorParams.ω₀_def]
    have hsq : Real.sqrt (p.k₀ / p.m) ^ 2 = p.k₀ / p.m := Real.sq_sqrt (div_pos hk₀ hm).le
    calc a ^ 2 * p.T / (2 * p.m * p.k₀)
      _ = (a ^ 2 / (p.m ^ 2 * (p.k₀ / p.m))) / 2 * p.T := by field_simp [hm.ne', hk₀.ne']
      _ = (a / (p.m * Real.sqrt (p.k₀ / p.m))) ^ 2 / 2 * p.T := by rw [div_pow, mul_pow, hsq]
  rw [deltaWorkAsympPos_def, deltaWorkLargeAlphaPos_def, hΔ, hmean_eq, hpaT]
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq1 : Real.sqrt (2 * Real.pi * (|pa.α| ^ 2 / 2 * p.T) * W) =
      |pa.α| * Real.sqrt (Real.pi * p.T * W) := by
    have heq : 2 * Real.pi * (|pa.α| ^ 2 / 2 * p.T) * W =
        |pa.α| ^ 2 * (Real.pi * p.T * W) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα_abs.le]
  have hsq2 : Real.sqrt (deltaParam (a / (p.m * p.ω₀)) * Real.pi * p.T * W) =
      Real.sqrt (deltaParam (a / (p.m * p.ω₀))) * Real.sqrt (Real.pi * p.T * W) := by
    have heq : deltaParam (a / (p.m * p.ω₀)) * Real.pi * p.T * W =
        deltaParam (a / (p.m * p.ω₀)) * (Real.pi * p.T * W) := by ring
    rw [heq, Real.sqrt_mul hΔ_pos.le]
  have hω : p.ω₀ ≠ 0 := (Real.sqrt_pos.mpr (div_pos hk₀ hm)).ne'
  have hexp_eq : Real.exp (-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) * W) /
      Real.exp (-W / (2 * (|pa.α| ^ 2 / 2 * p.T))) =
      Real.exp ((-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) +
        1 / ((a / (p.m * p.ω₀)) ^ 2 * p.T)) * W) := by
    rw [← Real.exp_sub]; congr 1; rw [sq_abs, hα]; field_simp [hα0, hT.ne', hm.ne', hω]; ring
  rw [hsq1, hsq2]
  have hsr1 : Real.sqrt (Real.pi * p.T * W) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsr2 : Real.sqrt (deltaParam (a / (p.m * p.ω₀))) ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
  have hquot :
      (1 / (|pa.α| * (Real.sqrt (deltaParam (a / (p.m * p.ω₀))) *
          Real.sqrt (Real.pi * p.T * W))) *
        Real.exp (-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) * W)) /
      (1 / (|pa.α| * Real.sqrt (Real.pi * p.T * W)) *
        Real.exp (-W / (2 * (|pa.α| ^ 2 / 2 * p.T)))) =
      (1 / Real.sqrt (deltaParam (a / (p.m * p.ω₀)))) *
      (Real.exp (-(deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T) * W) /
        Real.exp (-W / (2 * (|pa.α| ^ 2 / 2 * p.T)))) := by
    field_simp [hα_abs.ne', hsr1, hsr2]
  rw [hquot, hexp_eq]

/-- Exact coincidence of the large-$|\alpha|$ positive-$W$ asymptotic density (Eq. 28) with the
instantaneous quench work distribution (Eq. 9) whenever the mean works match
($\langle W\rangle_{\mathrm{delta}} = \langle W\rangle_{\mathrm{quench}}$) and $W > 0$
(Eqs. 9, 28 of `arXiv:2402.12124v1`). -/
theorem deltaWorkLargeAlphaPos_eq_quenchWorkPDF (p : DeltaProtocolParams) (q : QuenchProtocolParams)
    (hmean : deltaMeanWork p = quenchMeanWork q) (hpos : 0 < quenchMeanWork q) {W : ℝ}
    (hW : 0 < W) :
    deltaWorkLargeAlphaPos p W = quenchWorkPDF q W := by
  rw [deltaWorkLargeAlphaPos_def, quenchWorkPDF_def, hmean]
  dsimp only
  rw [ite_eq_left (div_pos hW hpos)]

/-- Large-$|\alpha|$ convergence of the negative-$W$ asymptotic density:
$f_{\mathrm{asymp},-}(W) / f_{\mathrm{large},-}(W) \to 1$ as $|a| \to \infty$ for fixed $W < 0$
(Eq. 29 of `arXiv:2402.12124v1`). -/
theorem tendsto_deltaWorkAsympNeg_div_largeAlphaNeg (p : OscillatorParams) {W : ℝ} (hW : W < 0) :
    Tendsto (fun a : ℝ ↦
        let pa : DeltaProtocolParams := { p with a := a }
        deltaWorkAsympNeg pa W / deltaWorkLargeAlphaNeg pa W)
      (comap abs atTop) (nhds 1) := by
  have hm := p.hm; have hk₀ := p.hk₀; have hT := p.hT
  have hmω : 0 < p.m * p.ω₀ := by rw [OscillatorParams.ω₀_def]; positivity
  have hpref : Tendsto (fun a : ℝ ↦ 1 / Real.sqrt (deltaParam (a / (p.m * p.ω₀))))
      (comap abs atTop) (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).div (tendsto_deltaParam_abs_atTop p).sqrt
      (by simp : Real.sqrt 1 ≠ 0)
    rw [Real.sqrt_one, div_one] at h
    exact h
  have hexp : Tendsto (fun a : ℝ ↦
      Real.exp (((deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T)) * W))
      (comap abs atTop) (nhds 1) := by
    have h0 : Tendsto (fun a : ℝ ↦ ((deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T)) * W)
        (comap abs atTop) (nhds 0) := by
      simpa using
        (((tendsto_deltaParam_abs_atTop p).sub_const 1).div_const (2 * p.T)).mul_const W
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h
    exact h
  have hprod : Tendsto (fun a : ℝ ↦ (1 / Real.sqrt (deltaParam (a / (p.m * p.ω₀)))) *
      Real.exp (((deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T)) * W))
      (comap abs atTop) (nhds 1) := by
    simpa using hpref.mul hexp
  refine hprod.congr' ?_
  filter_upwards [eventually_abs_pos_comap] with a ha
  dsimp only
  set pa : DeltaProtocolParams := { p with a := a }
  have hα : pa.α = a / (p.m * p.ω₀) := rfl
  have hα0 : pa.α ≠ 0 := by rw [hα]; exact div_ne_zero (abs_pos.mp ha) hmω.ne'
  have hα_abs : 0 < |pa.α| := abs_pos.mpr hα0
  have hΔ : pa.Δ = deltaParam (a / (p.m * p.ω₀)) := rfl
  have hΔ_pos : 0 < deltaParam (a / (p.m * p.ω₀)) := deltaParam_pos _
  have hpaT : pa.T = p.T := rfl
  have hmean_eq : deltaMeanWork pa = |pa.α| ^ 2 / 2 * p.T := by
    rw [deltaMeanWork_def, sq_abs, hα, OscillatorParams.ω₀_def]
    have hsq : Real.sqrt (p.k₀ / p.m) ^ 2 = p.k₀ / p.m := Real.sq_sqrt (div_pos hk₀ hm).le
    calc a ^ 2 * p.T / (2 * p.m * p.k₀)
      _ = (a ^ 2 / (p.m ^ 2 * (p.k₀ / p.m))) / 2 * p.T := by field_simp [hm.ne', hk₀.ne']
      _ = (a / (p.m * Real.sqrt (p.k₀ / p.m))) ^ 2 / 2 * p.T := by rw [div_pow, mul_pow, hsq]
  rw [deltaWorkAsympNeg_def, deltaWorkLargeAlphaNeg_def, hΔ, hmean_eq, hpaT]
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos; have habsW : 0 < |W| := abs_pos.mpr hW.ne
  have hsq1 : Real.sqrt (2 * Real.pi * (|pa.α| ^ 2 / 2 * p.T) * |W|) =
      |pa.α| * Real.sqrt (Real.pi * p.T * |W|) := by
    have heq : 2 * Real.pi * (|pa.α| ^ 2 / 2 * p.T) * |W| =
        |pa.α| ^ 2 * (Real.pi * p.T * |W|) := by ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hα_abs.le]
  have hsq2 : Real.sqrt (deltaParam (a / (p.m * p.ω₀)) * Real.pi * p.T * |W|) =
      Real.sqrt (deltaParam (a / (p.m * p.ω₀))) * Real.sqrt (Real.pi * p.T * |W|) := by
    have heq : deltaParam (a / (p.m * p.ω₀)) * Real.pi * p.T * |W| =
        deltaParam (a / (p.m * p.ω₀)) * (Real.pi * p.T * |W|) := by ring
    rw [heq, Real.sqrt_mul hΔ_pos.le]
  have hexp_eq : Real.exp ((deltaParam (a / (p.m * p.ω₀)) + 1) / (2 * p.T) * W) /
      Real.exp (W / p.T) =
      Real.exp (((deltaParam (a / (p.m * p.ω₀)) - 1) / (2 * p.T)) * W) := by
    rw [← Real.exp_sub]; congr 1; field_simp [hT.ne']; ring
  rw [hsq1, hsq2]
  have hsr1 : Real.sqrt (Real.pi * p.T * |W|) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsr2 : Real.sqrt (deltaParam (a / (p.m * p.ω₀))) ≠ 0 := (Real.sqrt_pos.mpr hΔ_pos).ne'
  have hquot :
      (1 / (|pa.α| * (Real.sqrt (deltaParam (a / (p.m * p.ω₀))) *
          Real.sqrt (Real.pi * p.T * |W|))) *
        Real.exp ((deltaParam (a / (p.m * p.ω₀)) + 1) / (2 * p.T) * W)) /
      (1 / (|pa.α| * Real.sqrt (Real.pi * p.T * |W|)) *
        Real.exp (W / p.T)) =
      (1 / Real.sqrt (deltaParam (a / (p.m * p.ω₀)))) *
      (Real.exp ((deltaParam (a / (p.m * p.ω₀)) + 1) / (2 * p.T) * W) /
        Real.exp (W / p.T)) := by
    field_simp [hα_abs.ne', hsr1, hsr2]
  rw [hquot, hexp_eq]

end

end Papers.arxiv_2402_12124

