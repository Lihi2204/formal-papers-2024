module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Curcio, G. Dattoli, E. Di Palma, P.
   Natalini, P. E. Ricci, "Nearly cosine series and generalized trigonometric functions",
   arXiv:2410.22850 (v1), https://arxiv.org/abs/2410.22850. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22850.Defs
public import PaperLib.Analysis.Complex.HilbertTransform.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.TwoVariableHermite
public import PaperLib.Analysis.SpecialFunctions.TrigPrincipalValue

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_22850.BesselHypergeometric
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.MeasureTheory.Integral.OddSymmetric

/-!
# Appendices A and B: Kramers–Kronig Relations and Second-Moment Divergence

Formalization of Appendices A and B and Figure 6 (`main.tex:583-692`) of Curcio, Dattoli, Di
Palma, Natalini, and Ricci (`arXiv:2410.22850v1`):

1. **Appendix A — Elementary Lorentzian Hilbert transform pair (Eq 43, `main.tex:626-633`)**:
   `lorentzianSymm`, `lorentzianAsymm`, `hilbertTransformPV_lorentzianSymm`, and
   `hilbertTransformPV_lorentzianAsymm`.
2. **Appendix A — Kramers–Kronig relations for `nearlyCos` and `nearlySin` (Eq 40a,
   `main.tex:589-593`)**: proofs for all `0 < m` (`hilbertTransformPV_nearlyCos`,
   `hilbertTransformPV_nearlySin`, `tendsto_cauchyPV_nearlyCos`, `tendsto_cauchyPV_nearlySin`),
   disproof of the literal sign in Eq (40a) line 2 (`eq40a_line2_literal_disproof`), repaired
   sign identities (`neg_hilbertTransformPV_nearlySin`, `tendsto_cauchyPV_nearlySin_repaired`),
   and the `m = 0` classical limits (`hasImproperTailIntegral_folded_nearlyCos_zero`,
   `hasImproperTailIntegral_folded_nearlySin_zero`, `improperCauchyPV_nearlyCos_zero`,
   `improperCauchyPV_nearlySin_zero`).
3. **Appendix B — Non-integrability and improper divergence of the second moment (Eq 36,
   `main.tex:636-646`)**: `not_integrable_sq_mul_nearlyCos` for all `0 ≤ m`, together with
   `sq_mul_nearlyCos_of_two_lt`, `tendsto_integral_sq_mul_nearlyCos_atTop`, and
   `not_tendsto_integral_sq_mul_nearlyCos`.
4. **Appendix B — Gaussian second moment and Gamma analytic continuation (Eqs 37–39,
   `main.tex:650-691`)**: `integral_sq_mul_exp_neg_sq`, `integral_sq_mul_exp_neg_mul_sq`,
   `gamma_neg_one_half`, `eq39_gamma_cancellation`, and
   `not_integrableOn_exp_neg_mul_rpow_neg_three_halves`.

## Source correspondence

* `main.tex` (`arXiv:2410.22850v1`, lines 583–692):
  `\label{GrindEQ__43_}` (`lorentzianSymm`, `lorentzianAsymm`,
  `hilbertTransformPV_lorentzianSymm`, `hilbertTransformPV_lorentzianAsymm`),
  `\label{GrindEQ__40a_}`–`\label{GrindEQ__42_}` (`hilbertTransformPV_nearlyCos`,
  `hilbertTransformPV_nearlySin`, `eq40a_line2_literal_disproof`,
  `neg_hilbertTransformPV_nearlySin`, `hasImproperTailIntegral_folded_nearlyCos_zero`,
  `improperCauchyPV_nearlyCos_zero`, `improperCauchyPV_nearlySin_zero`),
  `\label{GrindEQ__36_}` (`not_integrable_sq_mul_nearlyCos`,
  `tendsto_integral_sq_mul_nearlyCos_atTop`, `not_tendsto_integral_sq_mul_nearlyCos`),
  `\label{GrindEQ__37_}`–`\label{GrindEQ__39_}` (`integral_sq_mul_exp_neg_sq`,
  `integral_sq_mul_exp_neg_mul_sq`, `gamma_neg_one_half`, `eq39_gamma_cancellation`,
  `not_integrableOn_exp_neg_mul_rpow_neg_three_halves`).

## Formalization Notes

* Equation `\label{GrindEQ__40a_}` line 2 (`main.tex:590`) writes `-1 / π` in place of `+1 / π`
  for the inverse Hilbert transform of `nearlySin m` (for all `0 < m`,
  `Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) 0 = -1` whereas
  `nearlyCos m 0 = 1`); refuted by `eq40a_line2_literal_disproof` and repaired by
  `neg_hilbertTransformPV_nearlySin` and `tendsto_cauchyPV_nearlySin_repaired`.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_22850

open Filter MeasureTheory Set Topology
open scoped Interval

/-! ### 1. Private Helpers for Cauchy Integrability, Folding, and Dirichlet Sine Integrals -/

private lemma integrableOn_rpow_decay_cauchy {u : ℝ → ℝ} {C p ω δ : ℝ} (hC : 0 ≤ C)
    (hp : 0 < p) (hδ : 0 < δ) (hu_cont : Continuous u)
    (hu_bd : ∀ ω' : ℝ, |u ω'| ≤ C * (1 + |ω'|) ^ (-p)) :
    IntegrableOn (fun ω' : ℝ ↦ u ω' / (ω - ω')) {ω' : ℝ | δ ≤ |ω - ω'|} := by
  have hint : Integrable (fun ω' : ℝ ↦ (1 + |ω'|) ^ (-(1 + p))) := by
    simpa [Real.norm_eq_abs] using
      integrable_one_add_norm (E := ℝ) (μ := volume) (r := 1 + p) (by simpa using hp)
  have hmeas : MeasurableSet {ω' : ℝ | δ ≤ |ω - ω'|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hcontOn : ContinuousOn (fun ω' : ℝ ↦ u ω' / (ω - ω')) {ω' : ℝ | δ ≤ |ω - ω'|} :=
    hu_cont.continuousOn.div (continuous_const.sub continuous_id).continuousOn fun _ hmem ↦
      abs_pos.mp (hδ.trans_le hmem)
  refine (hint.const_mul (C * ((1 + |ω|) * δ⁻¹ + 1))).integrableOn.mono'
    (hcontOn.aestronglyMeasurable hmeas) ?_
  filter_upwards [ae_restrict_mem hmeas] with ω' (hω' : δ ≤ |ω - ω'|)
  have h1ω' : 0 < 1 + |ω'| := by positivity
  have htri : |ω'| ≤ |ω| + |ω - ω'| := by
    have := abs_add_le ω (ω' - ω); rwa [add_sub_cancel, abs_sub_comm] at this
  have h1 : 1 + |ω| ≤ (1 + |ω|) * δ⁻¹ * |ω - ω'| := by
    rw [mul_assoc, ← div_eq_inv_mul]
    exact le_mul_of_one_le_right (by positivity) ((one_le_div hδ).mpr hω')
  have hinv : |ω - ω'|⁻¹ ≤ ((1 + |ω|) * δ⁻¹ + 1) * (1 + |ω'|) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, ← inv_inv ((1 + |ω|) * δ⁻¹ + 1), ← mul_inv]
    exact inv_anti₀ (by positivity)
      (by rw [← div_eq_inv_mul, div_le_iff₀ (by positivity)]; linarith)
  rw [Real.norm_eq_abs, abs_div, div_eq_mul_inv]
  calc |u ω'| * |ω - ω'|⁻¹
      ≤ (C * (1 + |ω'|) ^ (-p)) * (((1 + |ω|) * δ⁻¹ + 1) * (1 + |ω'|) ^ (-1 : ℝ)) :=
        mul_le_mul (hu_bd ω') hinv (by positivity) (by positivity)
    _ = C * ((1 + |ω|) * δ⁻¹ + 1) * ((1 + |ω'|) ^ (-1 : ℝ) * (1 + |ω'|) ^ (-p)) := by ring
    _ = C * ((1 + |ω|) * δ⁻¹ + 1) * (1 + |ω'|) ^ (-(1 + p)) := by
        rw [← Real.rpow_add h1ω', show (-1 : ℝ) + -p = -(1 + p) by ring]

private lemma integrableOn_one_sub_rpow_Ioo {m : ℝ} (hm : 0 < m) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (m - 1)) (Set.Ioo 0 1) := by
  rw [← integrableOn_Ioc_iff_integrableOn_Ioo,
    ← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  simpa only [sub_self, sub_zero] using
    ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (by linarith : -1 < m - 1)).comp_sub_left 1).symm

private lemma cauchy_complement_eq_union (ω δ : ℝ) :
    {ω' : ℝ | δ ≤ |ω - ω'|} = Set.Iic (ω - δ) ∪ Set.Ici (ω + δ) := by
  ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iic, Set.mem_Ici, le_abs]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith

private lemma cauchy_complement_disjoint (ω δ : ℝ) (hδ : 0 < δ) :
    Disjoint (Set.Iic (ω - δ)) (Set.Ici (ω + δ)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [Set.mem_Iic.mp h1, Set.mem_Ici.mp h2]

private lemma integral_cauchy_trunc_eq_folded {u : ℝ → ℝ} {ω δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn (fun ω' : ℝ ↦ u ω' / (ω - ω')) {ω' : ℝ | δ ≤ |ω - ω'|}) :
    IntegrableOn (fun t : ℝ ↦ (u (ω - t) - u (ω + t)) / t) (Set.Ioi δ) ∧
      (∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, u ω' / (ω - ω')) =
        ∫ t in Set.Ioi δ, (u (ω - t) - u (ω + t)) / t := by
  have hset := cauchy_complement_eq_union ω δ
  have hint_L : IntegrableOn (fun ω' : ℝ ↦ u ω' / (ω - ω')) (Set.Iic (ω - δ)) :=
    hint.mono_set (hset ▸ Set.subset_union_left)
  have hint_R : IntegrableOn (fun ω' : ℝ ↦ u ω' / (ω - ω')) (Set.Ici (ω + δ)) :=
    hint.mono_set (hset ▸ Set.subset_union_right)
  have heq_L : (fun t : ℝ ↦
      (Set.Iic (ω - δ)).indicator (fun ω' : ℝ ↦ u ω' / (ω - ω')) (ω - t)) =
      (Set.Ici δ).indicator (fun t : ℝ ↦ u (ω - t) / t) := funext fun t ↦ by
    by_cases ht : δ ≤ t
    · rw [Set.indicator_of_mem (by change ω - t ≤ ω - δ; linarith), Set.indicator_of_mem ht,
        sub_sub_cancel]
    · rw [Set.indicator_of_notMem (by change ¬(ω - t ≤ ω - δ); linarith),
        Set.indicator_of_notMem ht]
  have hf_L : IntegrableOn (fun t : ℝ ↦ u (ω - t) / t) (Set.Ici δ) := by
    have := (hint_L.integrable_indicator measurableSet_Iic).comp_sub_left ω
    rwa [← integrable_indicator_iff measurableSet_Ici, ← heq_L]
  have heq_R : (fun t : ℝ ↦
      (Set.Ici (ω + δ)).indicator (fun ω' : ℝ ↦ u ω' / (ω - ω')) (ω + t)) =
      (Set.Ici δ).indicator (fun t : ℝ ↦ -(u (ω + t) / t)) := funext fun t ↦ by
    by_cases ht : δ ≤ t
    · rw [Set.indicator_of_mem (by change ω + δ ≤ ω + t; linarith), Set.indicator_of_mem ht,
        sub_add_cancel_left, div_neg]
    · rw [Set.indicator_of_notMem (by change ¬(ω + δ ≤ ω + t); linarith),
        Set.indicator_of_notMem ht]
  have hf_R : IntegrableOn (fun t : ℝ ↦ -(u (ω + t) / t)) (Set.Ici δ) := by
    have := (hint_R.integrable_indicator measurableSet_Ici).comp_add_left ω
    rwa [← integrable_indicator_iff measurableSet_Ici, ← heq_R]
  have hsum_int : IntegrableOn (fun t : ℝ ↦ (u (ω - t) - u (ω + t)) / t) (Set.Ioi δ) := by
    rw [integrableOn_congr_set_ae Ioi_ae_eq_Ici]
    exact (hf_L.add hf_R).congr_fun
      (fun _ _ ↦ by dsimp only [Pi.add_apply]; ring) measurableSet_Ici
  refine ⟨hsum_int, ?_⟩
  have hI_L : (∫ ω' in Set.Iic (ω - δ), u ω' / (ω - ω')) = ∫ t in Set.Ici δ, u (ω - t) / t := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← heq_L, MeasureTheory.integral_sub_left_eq_self]
  have hI_R : (∫ ω' in Set.Ici (ω + δ), u ω' / (ω - ω')) =
      ∫ t in Set.Ici δ, -(u (ω + t) / t) := by
    rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici,
      ← heq_R, MeasureTheory.integral_add_left_eq_self]
  rw [hset, setIntegral_union (cauchy_complement_disjoint ω δ hδ) measurableSet_Ici
      hint_L hint_R, hI_L, hI_R, ← integral_add hf_L hf_R, setIntegral_congr_set Ioi_ae_eq_Ici]
  exact setIntegral_congr_fun measurableSet_Ici fun _ _ ↦ by ring

private lemma setIntegral_ofReal_div_sub (u : ℝ → ℝ) (ω : ℝ) (s : Set ℝ) :
    (∫ ω' in s, (u ω' : ℂ) / ((ω - ω' : ℝ) : ℂ)) =
      ((∫ ω' in s, u ω' / (ω - ω') : ℝ) : ℂ) := by
  have hfun : (fun ω' : ℝ ↦ (u ω' : ℂ) / ((ω - ω' : ℝ) : ℂ)) =
      fun ω' ↦ ((u ω' / (ω - ω') : ℝ) : ℂ) := funext fun ω' ↦ by push_cast; rfl
  rw [hfun, integral_complex_ofReal]

private lemma hilbertTransformPV_ofReal_eq {u : ℝ → ℝ} {ω L : ℝ}
    (h : Tendsto (fun δ : ℝ ↦ (Real.pi)⁻¹ *
      ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, u ω' / (ω - ω')) (𝓝[>] 0) (𝓝 L)) :
    Complex.hilbertTransformPV (fun ω' ↦ (u ω' : ℂ)) ω = (L : ℂ) := by
  rw [Complex.hilbertTransformPV_def]
  refine (((Complex.continuous_ofReal.tendsto L).comp h).congr fun δ ↦ ?_).limUnder_eq
  dsimp only [Function.comp_def]
  rw [setIntegral_ofReal_div_sub u ω, ← Complex.ofReal_inv, ← Complex.ofReal_mul]

private def sincIntegral (v : ℝ) : ℝ := ∫ s in (0 : ℝ)..v, Real.sinc s

private lemma continuous_sincIntegral : Continuous sincIntegral :=
  intervalIntegral.continuous_primitive (fun a b ↦ Real.continuous_sinc.intervalIntegrable a b) 0

private lemma abs_sincIntegral_le_of_nonneg :
    ∃ B > 0, ∀ v : ℝ, 0 ≤ v → |sincIntegral v| ≤ B := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (TauCeti.Contour.tendsto_integral_sinc_atTop.eventually (Metric.ball_mem_nhds _ one_pos))
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max M 0)).exists_bound_of_continuousOn
    continuous_sincIntegral.continuousOn
  refine ⟨max K (Real.pi / 2 + 1), lt_max_of_lt_right (by positivity), fun v hv ↦ ?_⟩
  rcases le_or_gt v (max M 0) with hle | hgt
  · exact (hK v ⟨hv, hle⟩).trans (le_max_left _ _)
  · have hball := hM v ((le_max_left M 0).trans hgt.le)
    rw [Real.dist_eq] at hball
    change |sincIntegral v - Real.pi / 2| < 1 at hball
    exact (show |sincIntegral v| ≤ Real.pi / 2 + 1 by
      linarith [abs_sub_abs_le_abs_sub (sincIntegral v) (Real.pi / 2),
        abs_of_pos (half_pos Real.pi_pos)]).trans (le_max_right _ _)

private lemma integral_sin_mul_div_eq_sincIntegral {δ R t : ℝ} (ht : 0 < t) :
    ∫ y in δ..R, Real.sin (y * t) / y = sincIntegral (R * t) - sincIntegral (δ * t) := by
  have heq : ∫ y in δ..R, Real.sin (y * t) / y = ∫ y in δ..R, t * Real.sinc (y * t) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with y hy _
    rw [Real.sinc_of_ne_zero (mul_ne_zero (by simpa using hy) ht.ne')]; field_simp [ht.ne']
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_right Real.sinc ht.ne', smul_eq_mul,
    mul_inv_cancel_left₀ ht.ne', sincIntegral, sincIntegral,
    ← intervalIntegral.integral_add_adjacent_intervals
      (Real.continuous_sinc.intervalIntegrable 0 (δ * t))
      (Real.continuous_sinc.intervalIntegrable (δ * t) (R * t))]
  ring

private lemma tendsto_folded_beta_hilbert {m ω : ℝ} (hm : 0 < m) {u g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_bd : ∀ t : ℝ, |g t| ≤ 1)
    (hfold : ∀ y : ℝ, 0 < y → (u (ω - y) - u (ω + y)) / y =
      2 * m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * g t * (Real.sin (y * t) / y))
    (hint : ∀ δ > 0, IntegrableOn (fun ω' : ℝ ↦ u ω' / (ω - ω')) {ω' : ℝ | δ ≤ |ω - ω'|}) :
    Tendsto (fun δ : ℝ ↦ (Real.pi)⁻¹ *
        ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, u ω' / (ω - ω')) (𝓝[>] 0)
      (𝓝 (m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * g t)) := by
  obtain ⟨B, _, hB⟩ := abs_sincIntegral_le_of_nonneg
  have hbase_on := integrableOn_one_sub_rpow_Ioo hm
  have hm_base : Measurable (fun t : ℝ ↦ (1 - t) ^ (m - 1)) :=
    (measurable_const.sub measurable_id).pow_const _
  have h1_int : ∀ δ : ℝ, 0 < δ → (∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, u ω' / (ω - ω')) =
      2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (m - 1) * g t * (Real.pi / 2 - sincIntegral (δ * t)) := by
    intro δ hδ
    obtain ⟨hfold_int, hfold_eq⟩ := integral_cauchy_trunc_eq_folded hδ (hint δ hδ)
    rw [hfold_eq]
    have hR_lim : Tendsto (fun R : ℝ ↦ ∫ y in δ..R, (u (ω - y) - u (ω + y)) / y) atTop
        (𝓝 (∫ y in Set.Ioi δ, (u (ω - y) - u (ω + y)) / y)) :=
      intervalIntegral_tendsto_integral_Ioi δ hfold_int tendsto_id
    have hR_fubini : ∀ R : ℝ, δ ≤ R →
        (∫ y in δ..R, (u (ω - y) - u (ω + y)) / y) = 2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) ^ (m - 1) * g t * (sincIntegral (R * t) - sincIntegral (δ * t)) := by
      intro R hR
      let F : ℝ × ℝ → ℝ := fun p ↦ (1 - p.2) ^ (m - 1) * g p.2 * (Real.sin (p.1 * p.2) / p.1)
      have hF_meas : Measurable F :=
        (((measurable_const.sub measurable_snd).pow_const (m - 1)).mul
          (hg_cont.measurable.comp measurable_snd)).mul
          ((Real.continuous_sin.measurable.comp (measurable_fst.mul measurable_snd)).div
            measurable_fst)
      have hF_int : Integrable F
          ((volume.restrict (Set.Ioc δ R)).prod (volume.restrict (Set.Ioo 0 1))) := by
        refine ((integrableOn_const (C := δ⁻¹) (hs := measure_Ioc_lt_top.ne)).mul_prod
          hbase_on).mono' hF_meas.aestronglyMeasurable ?_
        rw [MeasureTheory.Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp
        have hp1 : 0 < p.1 := hδ.trans_le hp.1.1.le
        have h1t : 0 ≤ (1 - p.2) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr hp.2.2.le) _
        have hsin : |Real.sin (p.1 * p.2) / p.1| ≤ δ⁻¹ := by
          rw [abs_div, abs_of_pos hp1, div_eq_mul_inv]
          exact (mul_le_mul (Real.abs_sin_le_one _) (inv_anti₀ hδ hp.1.1.le)
            (by positivity) zero_le_one).trans_eq (one_mul _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1t]
        exact (by gcongr; exact hg_bd p.2 :
          (1 - p.2) ^ (m - 1) * |g p.2| * |Real.sin (p.1 * p.2) / p.1| ≤
            (1 - p.2) ^ (m - 1) * 1 * δ⁻¹).trans_eq (by ring)
      have hpt : ∫ y in δ..R, (u (ω - y) - u (ω + y)) / y =
          2 * m * ∫ y in Set.Ioc δ R, ∫ t in Set.Ioo (0 : ℝ) 1, F (y, t) := by
        rw [intervalIntegral.integral_of_le hR, ← MeasureTheory.integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
        rw [hfold y (hδ.trans_le hy.1.le), intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
      rw [hpt, MeasureTheory.integral_integral_swap (f := fun y t ↦ F (y, t)) hF_int]
      congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [F]; simp_rw [mul_assoc, MeasureTheory.integral_const_mul,
        ← intervalIntegral.integral_of_le hR, integral_sin_mul_div_eq_sincIntegral ht.1]
    have hR_rhs : Tendsto (fun R : ℝ ↦ 2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) ^ (m - 1) * g t * (sincIntegral (R * t) - sincIntegral (δ * t))) atTop
        (𝓝 (2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
          (1 - t) ^ (m - 1) * g t * (Real.pi / 2 - sincIntegral (δ * t)))) := by
      refine Tendsto.const_mul (2 * m) (tendsto_integral_filter_of_dominated_convergence
        (fun t ↦ 2 * B * (1 - t) ^ (m - 1)) ?_ ?_ (hbase_on.const_mul (2 * B)) ?_)
      · filter_upwards with R
        have hsc : Measurable (fun t : ℝ ↦ sincIntegral (R * t) - sincIntegral (δ * t)) :=
          ((continuous_sincIntegral.comp (by fun_prop)).sub
            (continuous_sincIntegral.comp (by fun_prop))).measurable
        exact (hm_base.mul hg_cont.measurable |>.mul hsc).aestronglyMeasurable
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
        have hs1 := hB _ (mul_nonneg hR ht.1.le)
        have hs2 := hB _ (mul_nonneg hδ.le ht.1.le)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1t]
        exact (by gcongr; exacts [hg_bd t, (abs_sub _ _).trans (by linarith)] :
          (1 - t) ^ (m - 1) * |g t| * |sincIntegral (R * t) - sincIntegral (δ * t)| ≤
            (1 - t) ^ (m - 1) * 1 * (2 * B)).trans_eq (by ring)
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ((TauCeti.Contour.tendsto_integral_sinc_atTop.comp
          (tendsto_id.atTop_mul_const ht.1)).sub_const _).const_mul _
    exact tendsto_nhds_unique hR_lim (hR_rhs.congr'
      (by filter_upwards [eventually_ge_atTop δ] with R hR using (hR_fubini R hR).symm))
  have hδ_rhs : Tendsto (fun δ : ℝ ↦ (Real.pi)⁻¹ * (2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (m - 1) * g t * (Real.pi / 2 - sincIntegral (δ * t)))) (𝓝[>] 0)
      (𝓝 ((Real.pi)⁻¹ * (2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (m - 1) * g t * (Real.pi / 2)))) := by
    refine ((Tendsto.const_mul (2 * m) (tendsto_integral_filter_of_dominated_convergence
      (fun t ↦ (Real.pi / 2 + B) * (1 - t) ^ (m - 1)) ?_ ?_
      (hbase_on.const_mul (Real.pi / 2 + B)) ?_)).const_mul (Real.pi)⁻¹)
    · filter_upwards with δ
      have hsc : Measurable (fun t : ℝ ↦ Real.pi / 2 - sincIntegral (δ * t)) :=
        (continuous_const.sub (continuous_sincIntegral.comp (by fun_prop))).measurable
      exact (hm_base.mul hg_cont.measurable |>.mul hsc).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _
      have hs := hB _ (mul_nonneg hδ.le ht.1.le)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1t]
      exact (by gcongr; exacts [hg_bd t,
          (abs_sub _ _).trans (by rw [abs_of_pos (half_pos Real.pi_pos)]; linarith)] :
        (1 - t) ^ (m - 1) * |g t| * |Real.pi / 2 - sincIntegral (δ * t)| ≤
          (1 - t) ^ (m - 1) * 1 * (Real.pi / 2 + B)).trans_eq (by ring)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t _
      have hδt : Tendsto (fun δ : ℝ ↦ δ * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul_const t
      have hs0 : sincIntegral 0 = 0 := by simp [sincIntegral]
      have hlim : Tendsto (fun δ : ℝ ↦ Real.pi / 2 - sincIntegral (δ * t)) (𝓝[>] 0)
          (𝓝 (Real.pi / 2)) := by
        simpa [hs0] using
          tendsto_const_nhds.sub (continuous_sincIntegral.continuousAt.tendsto.comp hδt)
      exact hlim.const_mul _
  have hval : (Real.pi)⁻¹ * (2 * m * ∫ t in Set.Ioo (0 : ℝ) 1,
        (1 - t) ^ (m - 1) * g t * (Real.pi / 2)) =
      m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * g t := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    simp_rw [MeasureTheory.integral_mul_const]; field_simp [Real.pi_ne_zero]
  rw [hval] at hδ_rhs
  exact hδ_rhs.congr' (by filter_upwards [self_mem_nhdsWithin] with δ hδ; rw [h1_int δ hδ])

/-! ### 2. Appendix A: Lorentzian Pair (Eq 43) and Kramers–Kronig Relations (Eq 40a) -/

/-- Symmetric Lorentzian line shape `l_s(x) = 1 / (1 + x ^ 2)` (Eq 43, `main.tex:629`). -/
def lorentzianSymm (x : ℝ) : ℝ := 1 / (1 + x ^ 2)

/-- Defining formula for `lorentzianSymm`. -/
theorem lorentzianSymm_def (x : ℝ) : lorentzianSymm x = 1 / (1 + x ^ 2) := by rfl

/-- Antisymmetric dispersion line shape `l_a(x) = x / (1 + x ^ 2)` (Eq 43, `main.tex:630`). -/
def lorentzianAsymm (x : ℝ) : ℝ := x / (1 + x ^ 2)

/-- Defining formula for `lorentzianAsymm`. -/
theorem lorentzianAsymm_def (x : ℝ) : lorentzianAsymm x = x / (1 + x ^ 2) := by rfl

@[simp] theorem lorentzianSymm_zero : lorentzianSymm 0 = 1 := by simp [lorentzianSymm_def]
@[simp] theorem lorentzianSymm_neg (x : ℝ) : lorentzianSymm (-x) = lorentzianSymm x := by
  simp [lorentzianSymm_def]
@[simp] theorem lorentzianAsymm_zero : lorentzianAsymm 0 = 0 := by simp [lorentzianAsymm_def]
@[simp] theorem lorentzianAsymm_neg (x : ℝ) : lorentzianAsymm (-x) = -lorentzianAsymm x := by
  simp [lorentzianAsymm_def, neg_div]

private def lorentzianComb (a b x : ℝ) : ℝ := (a * x + b) / (1 + x ^ 2)

private lemma continuous_lorentzianComb (a b : ℝ) : Continuous (lorentzianComb a b) := by
  unfold lorentzianComb
  exact ((continuous_const.mul continuous_id).add continuous_const).div
    (continuous_const.add (continuous_pow 2)) fun _ ↦ by positivity

private lemma integrableOn_lorentzianComb_cauchy (a b ω : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    IntegrableOn (fun y : ℝ ↦ lorentzianComb a b y / (ω - y)) {y : ℝ | δ ≤ |ω - y|} := by
  have hmeas : MeasurableSet {y : ℝ | δ ≤ |ω - y|} :=
    measurableSet_le measurable_const
      (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
  have hcont : ContinuousOn (fun y : ℝ ↦ lorentzianComb a b y / (ω - y))
      {y : ℝ | δ ≤ |ω - y|} :=
    (continuous_lorentzianComb a b).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun _ hy ↦ abs_pos.mp (hδ.trans_le hy)
  let C : ℝ := max ((|a| * (2 * |ω| + 1) + |b|) * δ⁻¹) (2 * (|a| + |b|))
  refine (integrable_inv_one_add_sq.const_mul C).integrableOn.mono'
    (hcont.aestronglyMeasurable hmeas) ?_
  filter_upwards [ae_restrict_mem hmeas] with y (hy : δ ≤ |ω - y|)
  rw [Real.norm_eq_abs, lorentzianComb, abs_div, abs_div,
    abs_of_pos (by positivity : 0 < 1 + y ^ 2), div_right_comm, div_eq_mul_inv _ (1 + y ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have hnum : |a * y + b| ≤ |a| * |y| + |b| := (abs_add_le _ _).trans (by rw [abs_mul])
  rcases le_or_gt |y| (2 * |ω| + 1) with hle | hgt
  · refine (div_le_div₀ (by positivity)
      (hnum.trans (by gcongr : |a| * |y| + |b| ≤ |a| * (2 * |ω| + 1) + |b|)) hδ hy).trans ?_
    rw [div_eq_mul_inv]; exact le_max_left _ _
  · have htri : |y| / 2 ≤ |ω - y| := by
      have := abs_sub_abs_le_abs_sub y ω; rw [abs_sub_comm] at this; linarith
    have hnum2 : |a * y + b| ≤ (|a| + |b|) * |y| := by
      have h1y : 1 ≤ |y| := by linarith [abs_nonneg ω]
      nlinarith [abs_nonneg b]
    exact ((div_le_iff₀ (hδ.trans_le hy)).mpr
      (by nlinarith [abs_nonneg a, abs_nonneg b])).trans (le_max_right _ _)

private lemma integral_cauchy_set_eq_limit {f : ℝ → ℝ} (ω : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn f {y : ℝ | δ ≤ |ω - y|}) :
    Tendsto (fun R : ℝ ↦ (∫ y in (-R)..(ω - δ), f y) + ∫ y in (ω + δ)..R, f y) atTop
      (𝓝 (∫ y in {y : ℝ | δ ≤ |ω - y|}, f y)) := by
  have hset := cauchy_complement_eq_union ω δ
  have hint_L : IntegrableOn f (Set.Iic (ω - δ)) := hint.mono_set (hset ▸ Set.subset_union_left)
  have hint_R : IntegrableOn f (Set.Ici (ω + δ)) := hint.mono_set (hset ▸ Set.subset_union_right)
  have hlim_R : Tendsto (fun R : ℝ ↦ ∫ y in (ω + δ)..R, f y) atTop
      (𝓝 (∫ y in Set.Ici (ω + δ), f y)) := by
    rw [← setIntegral_congr_set Ioi_ae_eq_Ici]
    exact intervalIntegral_tendsto_integral_Ioi (ω + δ)
      (hint_R.mono_set Ioi_subset_Ici_self) tendsto_id
  rw [hset, setIntegral_union (cauchy_complement_disjoint ω δ hδ) measurableSet_Ici hint_L hint_R]
  exact (intervalIntegral_tendsto_integral_Iic (ω - δ) hint_L tendsto_neg_atTop_atBot).add hlim_R

private lemma tendsto_log_ratio_atTop (ω : ℝ) :
    Tendsto (fun R : ℝ ↦ Real.log ((ω + R) / (R - ω))) atTop (𝓝 0) := by
  have hquot : Tendsto (fun R : ℝ ↦ (ω / R + 1) / (1 - ω / R)) atTop (𝓝 ((0 + 1) / (1 - 0))) :=
    (((tendsto_const_nhds (x := ω)).div_atTop (tendsto_id : Tendsto id atTop atTop)).add_const
      1).div (tendsto_const_nhds.sub
        ((tendsto_const_nhds (x := ω)).div_atTop (tendsto_id : Tendsto id atTop atTop)))
      (by norm_num)
  rw [show ((0 + 1) / (1 - 0) : ℝ) = 1 by norm_num] at hquot
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop |ω|] with R hR
  have hR0 : R ≠ 0 := (by linarith [abs_nonneg ω] : 0 < R).ne'
  dsimp only [Function.comp_def]; congr 1; field_simp [hR0]

private lemma intervalIntegral_lorentzianComb (a b ω : ℝ) {δ R : ℝ} (hδ : 0 < δ)
    (hR : |ω| + δ < R) :
    (∫ y in (-R)..(ω - δ), lorentzianComb a b y / (ω - y)) +
        (∫ y in (ω + δ)..R, lorentzianComb a b y / (ω - y)) =
      (1 + ω ^ 2)⁻¹ * ((b * ω - a) * (Real.arctan R - Real.arctan (-R)) +
        (a * ω + b) * Real.log ((ω + R) / (R - ω)) +
        (b * ω - a) * (Real.arctan (ω - δ) - Real.arctan (ω + δ)) +
        ((a * ω + b) / 2) * (Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2))) := by
  let H : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.log (1 + t ^ 2) - Real.log (ω - t)
  let F : ℝ → ℝ := fun t ↦ (1 + ω ^ 2)⁻¹ * ((a * ω + b) * H t + (b * ω - a) * Real.arctan t)
  have hneL : ∀ y ∈ uIcc (-R) (ω - δ), y ≠ ω := fun y hy ↦ by
    rw [uIcc_of_le (by linarith [neg_abs_le ω])] at hy; linarith [hy.2]
  have hneR : ∀ y ∈ uIcc (ω + δ) R, y ≠ ω := fun y hy ↦ by
    rw [uIcc_of_le (by linarith [le_abs_self ω])] at hy; linarith [hy.1]
  have hdH : ∀ y : ℝ, y ≠ ω → HasDerivAt H (y / (1 + y ^ 2) + 1 / (ω - y)) y := fun y hy ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 + t ^ 2)) (y / (1 + y ^ 2)) y :=
      ((((hasDerivAt_pow 2 y).const_add 1).log (by positivity)).const_mul
        (1 / 2 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (ω - t)) (-(1 / (ω - y))) y :=
      (((hasDerivAt_id y).const_sub ω).log (sub_ne_zero.mpr hy.symm)).congr_deriv
        (by dsimp only [id]; ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hdF : ∀ y : ℝ, y ≠ ω → HasDerivAt F (lorentzianComb a b y / (ω - y)) y := fun y hy ↦ by
    refine ((((hdH y hy).const_mul (a * ω + b)).add
      ((Real.hasDerivAt_arctan' y).const_mul (b * ω - a))).const_mul (1 + ω ^ 2)⁻¹).congr_deriv ?_
    rw [lorentzianComb]
    have hwy : ω - y ≠ 0 := sub_ne_zero.mpr hy.symm
    have hpos : (1 + y ^ 2 : ℝ) ≠ 0 ∧ (1 + ω ^ 2 : ℝ) ≠ 0 := ⟨by positivity, by positivity⟩
    field_simp [hpos.1, hpos.2, hwy]; ring
  have hcont_on {u v : ℝ} (hne : ∀ y ∈ uIcc u v, y ≠ ω) :
      IntervalIntegrable (fun y ↦ lorentzianComb a b y / (ω - y)) volume u v :=
    ((continuous_lorentzianComb a b).continuousOn.div
      (continuous_const.sub continuous_id).continuousOn fun y hy ↦
        sub_ne_zero.mpr (hne y hy).symm).intervalIntegrable
  have hH_R : H R - H (-R) = Real.log ((ω + R) / (R - ω)) := by
    have hRw : 0 < R - ω := by linarith [le_abs_self ω]
    have hwR : 0 < ω + R := by linarith [neg_abs_le ω]
    dsimp only [H]
    rw [neg_sq, show ω - -R = ω + R by ring, show ω - R = -(R - ω) by ring,
      Real.log_neg_eq_log (R - ω), Real.log_div hwR.ne' hRw.ne']; ring
  have hH_d : H (ω - δ) - H (ω + δ) =
      (1 / 2 : ℝ) * (Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2)) := by
    dsimp only [H]
    rw [show ω - (ω - δ) = δ by ring, show ω - (ω + δ) = -δ by ring, Real.log_neg_eq_log]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hdF y (hneL y hy)) (hcont_on hneL),
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y hy ↦ hdF y (hneR y hy)) (hcont_on hneR)]
  dsimp only [F]; linear_combination (1 + ω ^ 2)⁻¹ * (a * ω + b) * (hH_R + hH_d)

private lemma hilbertTransformPV_lorentzianComb (a b ω : ℝ) :
    Complex.hilbertTransformPV (fun x ↦ (lorentzianComb a b x : ℂ)) ω =
      (((b * ω - a) / (1 + ω ^ 2) : ℝ) : ℂ) := by
  have harc : Tendsto (fun R : ℝ ↦ Real.arctan R - Real.arctan (-R)) atTop (𝓝 Real.pi) := by
    simpa [sub_neg_eq_add, add_halves] using
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).sub
        ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp
          tendsto_neg_atTop_atBot)
  have htrunc : ∀ δ : ℝ, 0 < δ → (∫ y in {y : ℝ | δ ≤ |ω - y|}, lorentzianComb a b y / (ω - y)) =
      (1 + ω ^ 2)⁻¹ * ((b * ω - a) * Real.pi +
        (b * ω - a) * (Real.arctan (ω - δ) - Real.arctan (ω + δ)) +
        ((a * ω + b) / 2) * (Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2))) := by
    intro δ hδ
    have hlim1 := integral_cauchy_set_eq_limit ω hδ (integrableOn_lorentzianComb_cauchy a b ω hδ)
    have hlim2 : Tendsto (fun R : ℝ ↦ (1 + ω ^ 2)⁻¹ *
          ((b * ω - a) * (Real.arctan R - Real.arctan (-R)) +
          (a * ω + b) * Real.log ((ω + R) / (R - ω)) +
          (b * ω - a) * (Real.arctan (ω - δ) - Real.arctan (ω + δ)) +
          ((a * ω + b) / 2) * (Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2)))) atTop
        (𝓝 ((1 + ω ^ 2)⁻¹ * ((b * ω - a) * Real.pi +
          (b * ω - a) * (Real.arctan (ω - δ) - Real.arctan (ω + δ)) +
          ((a * ω + b) / 2) * (Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2))))) := by
      have h0 := (harc.const_mul (b * ω - a)).add
        ((tendsto_log_ratio_atTop ω).const_mul (a * ω + b))
      simpa only [mul_zero, add_zero] using ((h0.add_const _).add_const _).const_mul (1 + ω ^ 2)⁻¹
    exact tendsto_nhds_unique hlim1 (hlim2.congr'
      (by filter_upwards [eventually_gt_atTop (|ω| + δ)] with R hR
          exact (intervalIntegral_lorentzianComb a b ω hδ hR).symm))
  have ha1 : Tendsto (fun δ : ℝ ↦ Real.arctan (ω - δ) - Real.arctan (ω + δ)) (𝓝[>] 0) (𝓝 0) :=
    by simpa using ((by fun_prop : Continuous fun δ ↦ Real.arctan (ω - δ) - Real.arctan (ω + δ))
      |>.tendsto 0).mono_left nhdsWithin_le_nhds
  have ha2 : Tendsto (fun δ : ℝ ↦ Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun δ : ℝ ↦ Real.log (1 + (ω - δ) ^ 2) - Real.log (1 + (ω + δ) ^ 2) :=
      (Continuous.log (by fun_prop) fun _ ↦ by positivity).sub
        (Continuous.log (by fun_prop) fun _ ↦ by positivity)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hreal : Tendsto (fun δ : ℝ ↦
        (Real.pi)⁻¹ * ∫ y in {y : ℝ | δ ≤ |ω - y|}, lorentzianComb a b y / (ω - y))
      (𝓝[>] 0) (𝓝 ((b * ω - a) / (1 + ω ^ 2))) := by
    have h0 := (((tendsto_const_nhds (x := (b * ω - a) * Real.pi)).add
      (ha1.const_mul (b * ω - a))).add (ha2.const_mul ((a * ω + b) / 2))).const_mul
      (1 + ω ^ 2)⁻¹ |>.const_mul (Real.pi)⁻¹
    have hval : (Real.pi)⁻¹ * ((1 + ω ^ 2)⁻¹ * ((b * ω - a) * Real.pi +
        (b * ω - a) * 0 + (a * ω + b) / 2 * 0)) = (b * ω - a) / (1 + ω ^ 2) := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hval] at h0
    exact h0.congr' (by filter_upwards [self_mem_nhdsWithin] with δ hδ; rw [htrunc δ hδ])
  exact hilbertTransformPV_ofReal_eq hreal

/-- **Eq (43) part 1 (`main.tex:629, 633`)**: the principal-value Hilbert transform of
`lorentzianSymm` equals `lorentzianAsymm`. -/
theorem hilbertTransformPV_lorentzianSymm (ω : ℝ) :
    Complex.hilbertTransformPV (fun x ↦ (lorentzianSymm x : ℂ)) ω = (lorentzianAsymm ω : ℂ) := by
  have heq : (fun x : ℝ ↦ (lorentzianSymm x : ℂ)) = fun x ↦ (lorentzianComb 0 1 x : ℂ) := by
    ext x; simp [lorentzianSymm_def, lorentzianComb]
  rw [heq, hilbertTransformPV_lorentzianComb 0 1 ω, lorentzianAsymm_def]; congr 1; ring

/-- **Eq (43) part 2 (`main.tex:630, 633`)**: the principal-value Hilbert transform of
`lorentzianAsymm` equals `-lorentzianSymm`. -/
theorem hilbertTransformPV_lorentzianAsymm (ω : ℝ) :
    Complex.hilbertTransformPV (fun x ↦ (lorentzianAsymm x : ℂ)) ω = -(lorentzianSymm ω : ℂ) := by
  have heq : (fun x : ℝ ↦ (lorentzianAsymm x : ℂ)) = fun x ↦ (lorentzianComb 1 0 x : ℂ) := by
    ext x; simp [lorentzianAsymm_def, lorentzianComb]
  rw [heq, hilbertTransformPV_lorentzianComb 1 0 ω, lorentzianSymm_def, ← Complex.ofReal_neg]
  congr 1; ring

private lemma add_one_add_natCast_ne_zero_of_pos {m : ℝ} (hm : 0 < m) (k : ℕ) :
    m + 1 + (k : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]

private lemma intervalIntegrable_one_sub_rpow_mul_cont {m : ℝ} (hm : 0 < m) {h : ℝ → ℝ}
    (hh : Continuous h) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (m - 1) * h t) volume 0 1 := by
  have hbase : IntervalIntegrable (fun t : ℝ ↦ (1 - t) ^ (m - 1)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (by linarith : -1 < m - 1)).comp_sub_left 1).symm
  exact hbase.mul_continuousOn hh.continuousOn

private lemma tendsto_cauchyPV_nearlyCos_aux {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Tendsto (fun δ : ℝ ↦
        (Real.pi)⁻¹ * ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, nearlyCos m ω' / (ω - ω'))
      (𝓝[>] 0) (𝓝 (nearlySin m ω)) := by
  obtain ⟨C, hCpos, hC⟩ := abs_nearlyCos_le_of_pos hm
  have hfold : ∀ y : ℝ, 0 < y → (nearlyCos m (ω - y) - nearlyCos m (ω + y)) / y =
      2 * m * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (m - 1) * Real.sin (ω * t) * (Real.sin (y * t) / y) := by
    intro y hy
    rw [nearlyCos_eq_integral hm, nearlyCos_eq_integral hm, ← mul_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_one_sub_rpow_mul_cont hm (by fun_prop))
        (intervalIntegrable_one_sub_rpow_mul_cont hm (by fun_prop)),
      mul_div_assoc, mul_comm 2 m, mul_assoc m 2 _]
    congr 1; rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul (2 : ℝ)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have htrig : Real.cos ((ω - y) * t) - Real.cos ((ω + y) * t) =
        2 * Real.sin (ω * t) * Real.sin (y * t) := by
      rw [sub_mul, add_mul, Real.cos_sub, Real.cos_add]; ring
    rw [← mul_sub, htrig]; ring
  have hint : ∀ δ > 0, IntegrableOn (fun ω' : ℝ ↦ nearlyCos m ω' / (ω - ω'))
      {ω' : ℝ | δ ≤ |ω - ω'|} := fun δ hδ ↦
    integrableOn_rpow_decay_cauchy hCpos.le (lt_min hm zero_lt_one) hδ
      (continuous_nearlyCos (add_one_add_natCast_ne_zero_of_pos hm)) hC
  have hlim := tendsto_folded_beta_hilbert hm
    (by fun_prop : Continuous fun t : ℝ ↦ Real.sin (ω * t))
    (fun t ↦ Real.abs_sin_le_one _) hfold hint
  rwa [← nearlySin_eq_integral hm ω] at hlim

/-- **Eq (40a) line 1 (`Tendsto` form, `main.tex:589`)**: for `0 < m` and `ω : ℝ`,
`-(1 / π) * ∫_{|ω - ω'| ≥ δ} cos_m(ω') / (ω' - ω) dω' → sin_m(ω)` as `δ → 0⁺`. -/
theorem tendsto_cauchyPV_nearlyCos {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Tendsto (fun δ : ℝ ↦
        -(1 / Real.pi) * ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, nearlyCos m ω' / (ω' - ω))
      (𝓝[>] 0) (𝓝 (nearlySin m ω)) := by
  refine (tendsto_cauchyPV_nearlyCos_aux hm ω).congr fun δ ↦ ?_
  have hneg : (fun ω' : ℝ ↦ nearlyCos m ω' / (ω - ω')) =
      fun ω' ↦ -(nearlyCos m ω' / (ω' - ω)) := funext fun ω' ↦ by rw [← div_neg, neg_sub]
  rw [hneg, integral_neg]; ring

/-- **Eq (40a) line 1 (`hilbertTransformPV` form, `main.tex:589`)**: for `0 < m` and `ω : ℝ`,
`Complex.hilbertTransformPV (fun ω' ↦ (nearlyCos m ω' : ℂ)) ω = (nearlySin m ω : ℂ)`. -/
theorem hilbertTransformPV_nearlyCos {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Complex.hilbertTransformPV (fun ω' ↦ (nearlyCos m ω' : ℂ)) ω = (nearlySin m ω : ℂ) :=
  hilbertTransformPV_ofReal_eq (tendsto_cauchyPV_nearlyCos_aux hm ω)

private lemma tendsto_cauchyPV_nearlySin_aux {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Tendsto (fun δ : ℝ ↦
        (Real.pi)⁻¹ * ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, nearlySin m ω' / (ω - ω'))
      (𝓝[>] 0) (𝓝 (-nearlyCos m ω)) := by
  obtain ⟨C, hCpos, hC⟩ := abs_nearlySin_le_of_pos hm
  have hfold : ∀ y : ℝ, 0 < y → (nearlySin m (ω - y) - nearlySin m (ω + y)) / y =
      2 * m * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (m - 1) * (-Real.cos (ω * t)) * (Real.sin (y * t) / y) := by
    intro y hy
    rw [nearlySin_eq_integral hm, nearlySin_eq_integral hm, ← mul_sub,
      ← intervalIntegral.integral_sub
        (intervalIntegrable_one_sub_rpow_mul_cont hm (by fun_prop))
        (intervalIntegrable_one_sub_rpow_mul_cont hm (by fun_prop)),
      mul_div_assoc, mul_comm 2 m, mul_assoc m 2 _]
    congr 1; rw [div_eq_inv_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul (2 : ℝ)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have htrig : Real.sin ((ω - y) * t) - Real.sin ((ω + y) * t) =
        2 * (-Real.cos (ω * t)) * Real.sin (y * t) := by
      rw [sub_mul, add_mul, Real.sin_sub, Real.sin_add]; ring
    rw [← mul_sub, htrig]; ring
  have hint : ∀ δ > 0, IntegrableOn (fun ω' : ℝ ↦ nearlySin m ω' / (ω - ω'))
      {ω' : ℝ | δ ≤ |ω - ω'|} := fun δ hδ ↦
    integrableOn_rpow_decay_cauchy hCpos.le (lt_min hm zero_lt_one) hδ
      (continuous_nearlySin (add_one_add_natCast_ne_zero_of_pos hm)) hC
  have hlim := tendsto_folded_beta_hilbert hm
    (by fun_prop : Continuous fun t : ℝ ↦ -Real.cos (ω * t))
    (fun t ↦ by rw [abs_neg]; exact Real.abs_cos_le_one _) hfold hint
  have heq : m * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * (-Real.cos (ω * t)) =
      -nearlyCos m ω := by
    rw [nearlyCos_eq_integral hm, ← mul_neg, ← intervalIntegral.integral_neg]
    congr 1; exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rwa [heq] at hlim

/-- **True Cauchy principal value for `nearlySin` (`Tendsto` form)**: for `0 < m` and `ω : ℝ`,
`-(1 / π) * ∫_{|ω - ω'| ≥ δ} sin_m(ω') / (ω' - ω) dω' → -cos_m(ω)` as `δ → 0⁺`. -/
theorem tendsto_cauchyPV_nearlySin {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Tendsto (fun δ : ℝ ↦
        -(1 / Real.pi) * ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, nearlySin m ω' / (ω' - ω))
      (𝓝[>] 0) (𝓝 (-nearlyCos m ω)) := by
  refine (tendsto_cauchyPV_nearlySin_aux hm ω).congr fun δ ↦ ?_
  have hneg : (fun ω' : ℝ ↦ nearlySin m ω' / (ω - ω')) =
      fun ω' ↦ -(nearlySin m ω' / (ω' - ω)) := funext fun ω' ↦ by rw [← div_neg, neg_sub]
  rw [hneg, integral_neg]; ring

/-- **True Hilbert transform for `nearlySin` (`hilbertTransformPV` form)**: for `0 < m` and
`ω : ℝ`, `Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) ω = -(nearlyCos m ω : ℂ)`. -/
theorem hilbertTransformPV_nearlySin {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) ω = -(nearlyCos m ω : ℂ) := by
  simpa [Complex.ofReal_neg] using
    hilbertTransformPV_ofReal_eq (tendsto_cauchyPV_nearlySin_aux hm ω)

/-- **Eq (40a) line 2 erratum disproof (`main.tex:590`)**: at `ω = 0` for any `0 < m`,
`(Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) 0).re = -1 ≠ 1 = nearlyCos m 0`. -/
theorem eq40a_line2_literal_disproof {m : ℝ} (hm : 0 < m) :
    (Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) 0).re ≠ nearlyCos m 0 := by
  rw [hilbertTransformPV_nearlySin hm 0, nearlyCos_zero_arg, Complex.neg_re, Complex.ofReal_one,
    Complex.one_re]
  norm_num

/-- **Repaired Eq (40a) line 2 (`hilbertTransformPV` form)**: for `0 < m` and `ω : ℝ`,
`-(Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) ω) = (nearlyCos m ω : ℂ)`. -/
theorem neg_hilbertTransformPV_nearlySin {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    -(Complex.hilbertTransformPV (fun ω' ↦ (nearlySin m ω' : ℂ)) ω) = (nearlyCos m ω : ℂ) := by
  rw [hilbertTransformPV_nearlySin hm ω, neg_neg]

/-- **Repaired Eq (40a) line 2 (`Tendsto` form)**: for `0 < m` and `ω : ℝ`,
`+(1 / π) * ∫_{|ω - ω'| ≥ δ} sin_m(ω') / (ω' - ω) dω' → cos_m(ω)` as `δ → 0⁺`. -/
theorem tendsto_cauchyPV_nearlySin_repaired {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    Tendsto (fun δ : ℝ ↦
        (1 / Real.pi) * ∫ ω' in {ω' : ℝ | δ ≤ |ω - ω'|}, nearlySin m ω' / (ω' - ω))
      (𝓝[>] 0) (𝓝 (nearlyCos m ω)) := by
  simpa only [neg_mul, neg_neg] using (tendsto_cauchyPV_nearlySin hm ω).neg

/-- Classical `m = 0` folded improper integral for `nearlyCos 0 = Real.cos`. -/
theorem hasImproperTailIntegral_folded_nearlyCos_zero (ω : ℝ) :
    MeasureTheory.HasImproperTailIntegral
      (fun t : ℝ ↦ (nearlyCos 0 (ω - t) - nearlyCos 0 (ω + t)) / t) 0
      (Real.pi * nearlySin 0 ω) := by
  have hfun : (fun t : ℝ ↦ (nearlyCos 0 (ω - t) - nearlyCos 0 (ω + t)) / t) =
      fun t : ℝ ↦ (2 * Real.sin ω) * (Real.sin (t * 1) / t) := funext fun t ↦ by
    rw [nearlyCos_zero_param, nearlyCos_zero_param, Real.cos_sub, Real.cos_add, mul_one]; ring
  rw [hfun, nearlySin_zero_param,
    show Real.pi * Real.sin ω = (2 * Real.sin ω) * (Real.pi / 2 * Real.sign 1) by
      simp [Real.sign_one]; ring]
  exact (Real.hasImproperTailIntegral_sin_mul_div 1).const_mul (2 * Real.sin ω)

/-- Classical `m = 0` folded improper integral for `nearlySin 0 = Real.sin`. -/
theorem hasImproperTailIntegral_folded_nearlySin_zero (ω : ℝ) :
    MeasureTheory.HasImproperTailIntegral
      (fun t : ℝ ↦ (nearlySin 0 (ω - t) - nearlySin 0 (ω + t)) / t) 0
      (-Real.pi * nearlyCos 0 ω) := by
  have hfun : (fun t : ℝ ↦ (nearlySin 0 (ω - t) - nearlySin 0 (ω + t)) / t) =
      fun t : ℝ ↦ (-2 * Real.cos ω) * (Real.sin (t * 1) / t) := funext fun t ↦ by
    rw [nearlySin_zero_param, nearlySin_zero_param, Real.sin_sub, Real.sin_add, mul_one]; ring
  rw [hfun, nearlyCos_zero_param,
    show -Real.pi * Real.cos ω = (-2 * Real.cos ω) * (Real.pi / 2 * Real.sign 1) by
      simp [Real.sign_one]; ring]
  exact (Real.hasImproperTailIntegral_sin_mul_div 1).const_mul (-2 * Real.cos ω)

/-- Classical `m = 0` half-line Kramers–Kronig relation for `nearlyCos 0 = Real.cos` (`0 < ω`). -/
theorem improperCauchyPV_nearlyCos_zero {ω : ℝ} (hω : 0 < ω) :
    -(2 * ω / Real.pi) *
        MeasureTheory.improperCauchyPV (fun ω' ↦ nearlyCos 0 ω' / (ω' ^ 2 - ω ^ 2)) ω =
      nearlySin 0 ω := by
  have h := Real.improperCauchyPV_cos_div_sq_sub_sq hω 1
  simp only [one_mul, Real.sign_one, mul_one] at h
  have hcongr : (fun ω' : ℝ ↦ nearlyCos 0 ω' / (ω' ^ 2 - ω ^ 2)) =
      fun ω' ↦ Real.cos ω' / (ω' ^ 2 - ω ^ 2) := funext fun ω' ↦ by rw [nearlyCos_zero_param]
  rw [hcongr, h, nearlySin_zero_param]; field_simp [Real.pi_ne_zero, hω.ne']

/-- Classical `m = 0` half-line Kramers–Kronig relation for `nearlySin 0 = Real.sin` (`0 < ω`). -/
theorem improperCauchyPV_nearlySin_zero {ω : ℝ} (hω : 0 < ω) :
    2 / Real.pi *
        MeasureTheory.improperCauchyPV (fun ω' ↦ ω' / (ω' ^ 2 - ω ^ 2) * nearlySin 0 ω') ω =
      nearlyCos 0 ω := by
  have h := Real.two_div_pi_mul_improperCauchyPV_sin hω 1
  simp only [mul_one, Real.sign_one] at h
  have hcongr : (fun ω' : ℝ ↦ ω' / (ω' ^ 2 - ω ^ 2) * nearlySin 0 ω') =
      fun ω' ↦ ω' / (ω' ^ 2 - ω ^ 2) * Real.sin ω' := funext fun ω' ↦ by rw [nearlySin_zero_param]
  rwa [hcongr, nearlyCos_zero_param]

/-! ### 3. Appendix B: Second-Moment Divergence and Non-Integrability (Eq 36) -/

private lemma hasDerivAt_sin_div {ω : ℝ} (hω : ω ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t :=
  (((Real.hasDerivAt_sin (ω * t)).comp t
    (by simpa using (hasDerivAt_id t).const_mul ω)).div_const ω).congr_deriv
    (by field_simp [hω])

/-- Two-step integration-by-parts identity for `2 < m`:
`ω ^ 2 * nearlyCos m ω = m * (m - 1) * (1 - nearlyCos (m - 2) ω)`. -/
theorem sq_mul_nearlyCos_of_two_lt {m : ℝ} (hm : 2 < m) (ω : ℝ) :
    ω ^ 2 * nearlyCos m ω = m * (m - 1) * (1 - nearlyCos (m - 2) ω) := by
  rcases eq_or_ne ω 0 with rfl | hω
  · simp
  · have hm0 : 0 < m := by linarith
    have hm1 : 0 < m - 1 := by linarith
    have hm2 : 0 < m - 2 := by linarith
    have hibp1 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 1) * Real.cos (ω * t) =
        (m - 1) / ω * ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 2) * Real.sin (ω * t) := by
      have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m - 1)) (-(m - 1) * (1 - t) ^ (m - 2)) t :=
        fun t _ ↦ ((Real.hasDerivAt_rpow_const (p := m - 1)
          (Or.inr (by linarith : 1 ≤ m - 1))).comp t
          (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by ring_nf)
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
        (fun t _ ↦ hasDerivAt_sin_div hω t)
        (((intervalIntegrable_one_sub_rpow_mul_cont hm1 continuous_const).congr
          fun _ _ ↦ by rw [show m - 2 = (m - 1) - 1 by ring, mul_one]).const_mul (-(m - 1)))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (ω * t)).intervalIntegrable 0 1)
      rw [sub_self, Real.zero_rpow hm1.ne', zero_mul, mul_zero, Real.sin_zero, zero_div,
        mul_zero, sub_zero, zero_sub] at h1
      rw [h1, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hibp2 : ∫ t in (0 : ℝ)..1, (1 - t) ^ (m - 2) * Real.sin (ω * t) =
        1 / ω - (m - 2) / ω * ∫ t in (0 : ℝ)..1, (1 - t) ^ ((m - 2) - 1) * Real.cos (ω * t) := by
      have hu : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
          HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (m - 2)) (-(m - 2) * (1 - t) ^ (m - 3)) t :=
        fun t ht ↦ by
          rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at ht
          exact ((Real.hasDerivAt_rpow_const (p := m - 2)
            (Or.inl (sub_pos.mpr ht.2).ne')).comp t
            (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by ring_nf)
      have hv : ∀ t ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
          HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * t)) t := fun t _ ↦
        ((((Real.hasDerivAt_cos (ω * t)).comp t
          (by simpa using (hasDerivAt_id t).const_mul ω)).neg).div_const ω).congr_deriv
          (by field_simp [hω])
      have hu_cont : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (m - 2)) (Set.uIcc 0 1) :=
        ((Real.continuous_rpow_const hm2.le).comp
          (continuous_const.sub continuous_id)).continuousOn
      have h2 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu_cont
        (by fun_prop : Continuous fun t : ℝ ↦ -Real.cos (ω * t) / ω).continuousOn hu hv
        (((intervalIntegrable_one_sub_rpow_mul_cont hm2 continuous_const).congr
          fun _ _ ↦ by rw [show m - 3 = (m - 2) - 1 by ring, mul_one]).const_mul (-(m - 2)))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.sin (ω * t)).intervalIntegrable 0 1)
      rw [sub_self, Real.zero_rpow hm2.ne', zero_mul, sub_zero, Real.one_rpow, one_mul,
        mul_zero, Real.cos_zero, zero_sub, neg_div, neg_neg] at h2
      rw [h2]; congr 1; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by
        rw [show m - 3 = (m - 2) - 1 by ring]; ring
    rw [nearlyCos_eq_integral hm0, hibp1, hibp2, nearlyCos_eq_integral hm2]
    field_simp [hω, hm2.ne']

/-- **Improper divergence for `2 ≤ m`**: `∫ ω in (-R)..R, ω ^ 2 * nearlyCos m ω → +∞` as
`R → +∞`. -/
theorem tendsto_integral_sq_mul_nearlyCos_atTop {m : ℝ} (hm : 2 ≤ m) :
    Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R, ω ^ 2 * nearlyCos m ω) atTop atTop := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have heval : ∀ R : ℝ,
        ∫ ω in (-R)..R, ω ^ 2 * nearlyCos 2 ω = 4 * (R - Real.sin R) := fun R ↦ by
      simp_rw [sq_mul_nearlyCos_two, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub intervalIntegrable_const
          (Real.continuous_cos.intervalIntegrable (-R) R),
        intervalIntegral.integral_const, integral_cos, Real.sin_neg, smul_eq_mul]; ring
    simp_rw [heval]
    have hR1 : Tendsto (fun R : ℝ ↦ R - 1) atTop atTop :=
      ((tendsto_id : Tendsto id atTop atTop).atTop_add
        (tendsto_const_nhds (x := (-1 : ℝ)))).congr (fun R ↦ (sub_eq_add_neg R 1).symm)
    exact tendsto_atTop_mono (f := fun R : ℝ ↦ 4 * (R - 1))
      (fun R ↦ by linarith [Real.sin_le_one R]) (hR1.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  · have hm0 : 0 < m := by linarith
    have hmm1 : 0 < m * (m - 1) := mul_pos hm0 (by linarith only [hm2])
    have hm2_pos : 0 < m - 2 := sub_pos.mpr hm2
    obtain ⟨C, _, hC⟩ := abs_nearlyCos_le_of_pos hm2_pos
    have h1R : Tendsto (fun R : ℝ ↦ 1 + R) atTop atTop :=
      ((tendsto_id : Tendsto id atTop atTop).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ)))).congr (fun R ↦ add_comm R 1)
    have hpow0 : Tendsto (fun R : ℝ ↦ C * (1 + R) ^ (-min (m - 2) 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        ((tendsto_rpow_neg_atTop (lt_min hm2_pos zero_lt_one)).comp h1R).const_mul C
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
      (hpow0.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    let R₁ : ℝ := max R₀ 0
    let c : ℝ := m * (m - 1) / 2
    have hge : ∀ ω : ℝ, R₁ ≤ |ω| → c ≤ ω ^ 2 * nearlyCos m ω := fun ω hω ↦ by
      have h1 : |nearlyCos (m - 2) ω| ≤ 1 / 2 := (hC ω).trans <| by
        simpa [neg_neg] using hR₀ |ω| ((le_max_left R₀ 0).trans hω)
      rw [sq_mul_nearlyCos_of_two_lt hm2]; dsimp only [c]; nlinarith only [hmm1, (abs_le.mp h1).2]
    have hcont : Continuous (fun ω : ℝ ↦ ω ^ 2 * nearlyCos m ω) :=
      (continuous_pow 2).mul (continuous_nearlyCos (add_one_add_natCast_ne_zero_of_pos hm0))
    have heven : ∀ R : ℝ, ∫ ω in (-R)..R, ω ^ 2 * nearlyCos m ω =
        2 * ∫ ω in (0 : ℝ)..R, ω ^ 2 * nearlyCos m ω := fun R ↦ by
      have hc := intervalIntegral.integral_comp_neg (fun ω ↦ ω ^ 2 * nearlyCos m ω)
        (a := (0 : ℝ)) (b := R)
      simp only [neg_sq, nearlyCos_neg, neg_zero] at hc
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R), hc.symm]; ring
    have hlower : ∀ R : ℝ, R₁ ≤ R →
        (∫ ω in (0 : ℝ)..R₁, ω ^ 2 * nearlyCos m ω) + c * (R - R₁) ≤
          ∫ ω in (0 : ℝ)..R, ω ^ 2 * nearlyCos m ω := fun R hR ↦ by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 R₁) (hcont.intervalIntegrable R₁ R)]
      gcongr
      calc c * (R - R₁) = ∫ _ in R₁..R, c := by simp [smul_eq_mul, mul_comm]
        _ ≤ ∫ ω in R₁..R, ω ^ 2 * nearlyCos m ω :=
          intervalIntegral.integral_mono_on hR intervalIntegrable_const
            (hcont.intervalIntegrable R₁ R) fun ω hω ↦ hge ω (hω.1.trans (le_abs_self ω))
    have hR1' : Tendsto (fun R : ℝ ↦ R - R₁) atTop atTop :=
      ((tendsto_id : Tendsto id atTop atTop).atTop_add
        (tendsto_const_nhds (x := -R₁))).congr (fun R ↦ (sub_eq_add_neg R R₁).symm)
    have hlin : Tendsto (fun R : ℝ ↦ (∫ ω in (0 : ℝ)..R₁, ω ^ 2 * nearlyCos m ω) +
        c * (R - R₁)) atTop atTop :=
      ((hR1'.const_mul_atTop (div_pos hmm1 two_pos)).atTop_add tendsto_const_nhds).congr
        (fun R ↦ add_comm _ _)
    exact tendsto_atTop_mono' atTop ((eventually_ge_atTop R₁).mono fun R hR ↦ by
      dsimp only; rw [heven R]; exact mul_le_mul_of_nonneg_left (hlower R hR) zero_le_two)
      (hlin.const_mul_atTop two_pos)

/-- **Improper divergence for `m = 0`, `m = 1`, and `2 ≤ m`**: the symmetric integrals
`∫ ω in (-R)..R, ω ^ 2 * nearlyCos m ω` do not converge to any finite limit as `R → +∞`. -/
theorem not_tendsto_integral_sq_mul_nearlyCos {m : ℝ} (hm : m = 0 ∨ m = 1 ∨ 2 ≤ m) :
    ¬ ∃ L : ℝ, Tendsto (fun R : ℝ ↦ ∫ ω in (-R)..R, ω ^ 2 * nearlyCos m ω) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  rcases hm with rfl | rfl | hm2
  · have heval : ∀ R : ℝ, ∫ ω in (-R)..R, ω ^ 2 * nearlyCos 0 ω =
        2 * ((R ^ 2 - 2) * Real.sin R + 2 * R * Real.cos R) := fun R ↦ by
      simp_rw [nearlyCos_zero_param]
      have hd : ∀ ω : ℝ, HasDerivAt (fun t ↦ (t ^ 2 - 2) * Real.sin t + 2 * t * Real.cos t)
          (ω ^ 2 * Real.cos ω) ω := fun ω ↦
        (((hasDerivAt_pow 2 ω).sub_const 2).mul (Real.hasDerivAt_sin ω) |>.add
          (((hasDerivAt_id ω).const_mul 2).mul (Real.hasDerivAt_cos ω))).congr_deriv
          (by dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ω _ ↦ hd ω)
        ((continuous_pow 2).mul Real.continuous_cos |>.intervalIntegrable (-R) R),
        neg_sq, Real.sin_neg, Real.cos_neg]; ring
    let a : ℕ → ℝ := fun k ↦ 2 * (k : ℝ) * Real.pi + Real.pi / 2
    have ha_top : Tendsto a atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_mul_const
        Real.pi_pos).atTop_add tendsto_const_nhds
    have hp : Tendsto (fun k : ℕ ↦ (a k) ^ 2 - 2) atTop atTop :=
      (((tendsto_pow_atTop two_ne_zero).comp ha_top).atTop_add
        (tendsto_const_nhds (x := (-2 : ℝ)))).congr (fun k ↦ (sub_eq_add_neg ((a k) ^ 2) 2).symm)
    exact not_tendsto_atTop_of_tendsto_nhds ((hL.comp ha_top).congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [heval, show a k = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) by dsimp only [a]; ring,
        Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_two,
        Real.cos_pi_div_two]; ring) (hp.const_mul_atTop two_pos)
  · have h1 : ∀ ω : ℝ, ω ^ 2 * nearlyCos 1 ω = ω * Real.sin ω := fun ω ↦ by
      rcases eq_or_ne ω 0 with rfl | hω
      · simp
      · rw [nearlyCos_eq_integral one_pos]
        have heq : ∫ t in (0 : ℝ)..1, (1 - t) ^ ((1 : ℝ) - 1) * Real.cos (ω * t) =
            Real.sin ω / ω := by
          have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω)
              ((1 - t) ^ ((1 : ℝ) - 1) * Real.cos (ω * t)) t := fun t ht ↦ by
            simpa only [sub_self, Real.rpow_zero, one_mul] using hasDerivAt_sin_div hω t
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
            (intervalIntegrable_one_sub_rpow_mul_cont one_pos (by fun_prop)),
            mul_one, mul_zero, Real.sin_zero, zero_div, sub_zero]
        rw [one_mul, heq]; field_simp [hω]
    have heval : ∀ R : ℝ, ∫ ω in (-R)..R, ω ^ 2 * nearlyCos 1 ω =
        2 * (Real.sin R - R * Real.cos R) := fun R ↦ by
      simp_rw [h1]
      have hd : ∀ ω : ℝ, HasDerivAt (fun t : ℝ ↦ Real.sin t - t * Real.cos t)
          (ω * Real.sin ω) ω := fun ω ↦
        ((Real.hasDerivAt_sin ω).sub ((hasDerivAt_id ω).mul (Real.hasDerivAt_cos ω))).congr_deriv
          (by dsimp only [id]; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ω _ ↦ hd ω)
        ((continuous_id.mul Real.continuous_sin).intervalIntegrable (-R) R),
        Real.sin_neg, Real.cos_neg]; ring
    let a : ℕ → ℝ := fun k ↦ (2 * (k : ℝ) + 1) * Real.pi
    have ha_top : Tendsto a atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add
        tendsto_const_nhds).atTop_mul_const Real.pi_pos
    exact not_tendsto_atTop_of_tendsto_nhds ((hL.comp ha_top).congr fun k ↦ by
      dsimp only [Function.comp_def]
      rw [heval, show a k = Real.pi + (k : ℝ) * (2 * Real.pi) by dsimp only [a]; ring,
        Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi, Real.cos_pi]; ring)
      (ha_top.const_mul_atTop two_pos)
  · exact not_tendsto_atTop_of_tendsto_nhds hL (tendsto_integral_sq_mul_nearlyCos_atTop hm2)

private lemma tendsto_mul_cos_exp_zero {ε s : ℝ} (hε : 0 < ε) (l : Filter ℝ)
    (hl : Tendsto abs l atTop) :
    Tendsto (fun ω : ℝ ↦ ω * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa [mul_inv, mul_comm] using
    (tendsto_inv_atTop_zero.comp hl).const_mul ε⁻¹ : Tendsto (fun ω : ℝ ↦ (ε * |ω|)⁻¹) l (𝓝 0))
  filter_upwards [hl.eventually_gt_atTop (0 : ℝ)] with ω hω
  have hexp : ε * ω ^ 2 ≤ Real.exp (ε * ω ^ 2) := by linarith [Real.add_one_le_exp (ε * ω ^ 2)]
  have hω2 : 0 < ε * ω ^ 2 := mul_pos hε (sq_pos_iff.mpr (abs_pos.mp hω))
  rw [Real.norm_eq_abs, abs_mul, abs_mul, neg_mul, Real.exp_neg,
    abs_of_pos (inv_pos.mpr (Real.exp_pos _)), ← div_eq_mul_inv]
  calc |ω| * |Real.cos (ω * s)| / Real.exp (ε * ω ^ 2)
      ≤ |ω| * 1 / (ε * ω ^ 2) :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
          (abs_nonneg _)) hω2 hexp
    _ = (ε * |ω|)⁻¹ := by rw [← sq_abs ω]; field_simp [hε.ne', hω.ne']

private lemma integral_sq_mul_cos_mul_exp {ε s : ℝ} (hε : 0 < ε) :
    ∫ ω : ℝ, ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) =
      Real.sqrt (Real.pi / ε) * (1 / (2 * ε) - s ^ 2 / (4 * ε ^ 2)) *
        Real.exp (-s ^ 2 / (4 * ε)) := by
  have hint0 : Integrable (fun ω : ℝ ↦ Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) :=
    (integrable_exp_neg_mul_sq hε).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))
  have hint1 : Integrable (fun ω : ℝ ↦ ω * Real.sin (ω * s) * Real.exp (-ε * ω ^ 2)) :=
    (integrable_mul_exp_neg_mul_sq hε).abs.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (abs_nonneg ω) (Real.abs_sin_le_one _)) (Real.exp_pos _).le)
  have hint2 : Integrable (fun ω : ℝ ↦ ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) := by
    have h2 : Integrable (fun ω : ℝ ↦ ω ^ 2 * Real.exp (-ε * ω ^ 2)) := by
      simpa using Real.integrable_pow_mul_exp_neg_sub_sq hε 2 0
    refine h2.mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ω),
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg ω) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
  have hI0 : ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) =
      Real.sqrt (Real.pi / ε) * Real.exp (-s ^ 2 / (4 * ε)) := by
    have hre := congrArg Complex.re
      (fourierIntegral_gaussian (b := (ε : ℂ)) (by simpa using hε) (s : ℂ))
    have hc_int : Integrable (fun ω : ℝ ↦ Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) *
        Complex.exp (-(ε : ℂ) * (ω : ℂ) ^ 2)) := by
      refine (integrable_exp_neg_mul_sq hε).mono' (by fun_prop) (Eventually.of_forall fun ω ↦ ?_)
      rw [norm_mul, show Complex.I * (s : ℂ) * (ω : ℂ) = ((s * ω : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul, norm_cexp_neg_mul_sq,
        Complex.ofReal_re]
    have hpt : (fun ω : ℝ ↦ (Complex.exp (Complex.I * (s : ℂ) * (ω : ℂ)) *
        Complex.exp (-(ε : ℂ) * (ω : ℂ) ^ 2)).re) =
        fun ω : ℝ ↦ Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) := funext fun ω ↦ by
      rw [show Complex.I * (s : ℂ) * (ω : ℂ) = ((ω * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show -(ε : ℂ) * (ω : ℂ) ^ 2 = ((-ε * ω ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.exp_ofReal_mul_I, ← Complex.ofReal_exp]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    have hpow : ((Real.pi : ℂ) / (ε : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / ε) : ℂ) := by
      rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
      push_cast; rfl
    have hexp : Complex.exp (-(s : ℂ) ^ 2 / (4 * (ε : ℂ))) =
        (Real.exp (-s ^ 2 / (4 * ε)) : ℂ) := by
      rw [show -(s : ℂ) ^ 2 / (4 * (ε : ℂ)) = ((-s ^ 2 / (4 * ε) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
    have hcomm := Complex.reCLM.integral_comp_comm hc_int
    simp only [Complex.reCLM_apply] at hcomm
    rwa [← hcomm, hpt, hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
  have hws (ω : ℝ) : HasDerivAt (fun t : ℝ ↦ t * s) s ω := by
    simpa using (hasDerivAt_id ω).mul_const s
  have hI1 : ∫ ω : ℝ, ω * Real.sin (ω * s) * Real.exp (-ε * ω ^ 2) =
      s / (2 * ε) * ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) := by
    let F : ℝ → ℝ := fun ω ↦ Real.sin (ω * s) * Real.exp (-ε * ω ^ 2)
    have hFd : ∀ ω : ℝ, HasDerivAt F (s * (Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) -
        2 * ε * (ω * Real.sin (ω * s) * Real.exp (-ε * ω ^ 2))) ω := fun ω ↦
      (((Real.hasDerivAt_sin (ω * s)).comp ω (hws ω)).mul
        ((hasDerivAt_pow 2 ω).const_mul (-ε)).exp).congr_deriv
        (by dsimp only [Function.comp_def]; ring)
    have hF_lim (l : Filter ℝ) (hl : Tendsto (fun ω : ℝ ↦ ω ^ 2) l atTop) :
        Tendsto F l (𝓝 0) :=
      squeeze_zero_norm (fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_sin_le_one _))
        (Real.tendsto_exp_atBot.comp (hl.const_mul_atTop_of_neg (neg_lt_zero.mpr hε)))
    have h0 := integral_of_hasDerivAt_of_tendsto hFd
      ((hint0.const_mul s).sub (hint1.const_mul (2 * ε)))
      (hF_lim atBot (((tendsto_pow_atTop two_ne_zero).comp tendsto_abs_atBot_atTop).congr
        (fun ω ↦ sq_abs ω))) (hF_lim atTop (tendsto_pow_atTop two_ne_zero))
    rw [sub_self, integral_sub (hint0.const_mul s) (hint1.const_mul (2 * ε)),
      integral_const_mul, integral_const_mul] at h0
    have hsolve := eq_of_sub_eq_zero h0
    calc ∫ ω : ℝ, ω * Real.sin (ω * s) * Real.exp (-ε * ω ^ 2)
        = (2 * ε)⁻¹ * (2 * ε * ∫ ω : ℝ, ω * Real.sin (ω * s) * Real.exp (-ε * ω ^ 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hε.ne'), one_mul]
      _ = (2 * ε)⁻¹ * (s * ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) := by rw [← hsolve]
      _ = s / (2 * ε) * ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) := by ring
  have hI2 : ∫ ω : ℝ, ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) =
      (1 / (2 * ε) - s ^ 2 / (4 * ε ^ 2)) *
        ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) := by
    let G : ℝ → ℝ := fun ω ↦ ω * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)
    have hGd : ∀ ω : ℝ, HasDerivAt G (Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) -
        s * (ω * Real.sin (ω * s) * Real.exp (-ε * ω ^ 2)) -
        2 * ε * (ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2))) ω := fun ω ↦
      (((hasDerivAt_id ω).mul ((Real.hasDerivAt_cos (ω * s)).comp ω (hws ω))).mul
        ((hasDerivAt_pow 2 ω).const_mul (-ε)).exp).congr_deriv
        (by dsimp only [id, Function.comp_def, Pi.mul_apply]; ring)
    have h0 := integral_of_hasDerivAt_of_tendsto hGd
      ((hint0.sub (hint1.const_mul s)).sub (hint2.const_mul (2 * ε)))
      (tendsto_mul_cos_exp_zero hε atBot tendsto_abs_atBot_atTop)
      (tendsto_mul_cos_exp_zero hε atTop tendsto_abs_atTop_atTop)
    have hsub1 := integral_sub (hint0.sub (hint1.const_mul s)) (hint2.const_mul (2 * ε))
    have hsub2 := integral_sub hint0 (hint1.const_mul s)
    simp only [Pi.sub_apply] at hsub1 hsub2
    rw [sub_self, hsub1, hsub2, integral_const_mul, integral_const_mul, hI1] at h0
    have hI2' : 2 * ε * ∫ ω : ℝ, ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) =
        (1 - s * (s / (2 * ε))) * ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) := by
      linarith only [eq_of_sub_eq_zero h0]
    calc ∫ ω : ℝ, ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)
        = (2 * ε)⁻¹ * (2 * ε * ∫ ω : ℝ, ω ^ 2 * Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hε.ne'), one_mul]
      _ = (2 * ε)⁻¹ * ((1 - s * (s / (2 * ε))) *
          ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2)) := by rw [hI2']
      _ = (1 / (2 * ε) - s ^ 2 / (4 * ε ^ 2)) *
          ∫ ω : ℝ, Real.cos (ω * s) * Real.exp (-ε * ω ^ 2) := by
          rw [← mul_assoc]; congr 1; field_simp [hε.ne']; ring
  rw [hI2, hI0]; ring

private lemma exp_neg_div_sixteen_le {s : ℝ} (hs : 0 < s) :
    Real.exp (-(s ^ 2 / 16)) ≤ 6 * 16 ^ 3 / s ^ 6 := by
  have hterm : (s ^ 2 / 16) ^ 3 / (Nat.factorial 3 : ℝ) ≤
      ∑ i ∈ Finset.range 4, (s ^ 2 / 16) ^ i / (Nat.factorial i : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ ↦ (s ^ 2 / 16) ^ i / (Nat.factorial i : ℝ))
      (fun _ _ ↦ by positivity) (by decide : 3 ∈ Finset.range 4)
  have hle : s ^ 6 / (6 * 16 ^ 3) ≤ Real.exp (s ^ 2 / 16) := by
    have he := hterm.trans (Real.sum_le_exp_of_nonneg (show 0 ≤ s ^ 2 / 16 by positivity) 4)
    rw [show (Nat.factorial 3 : ℝ) = 6 by norm_num, div_pow, div_div,
      show (s ^ 2) ^ 3 = s ^ 6 by ring, mul_comm (16 ^ 3) 6] at he
    exact he
  rw [Real.exp_neg, le_div_iff₀ (by positivity)]
  calc (Real.exp (s ^ 2 / 16))⁻¹ * s ^ 6 ≤ (s ^ 6 / (6 * 16 ^ 3))⁻¹ * s ^ 6 := by gcongr
    _ = 6 * 16 ^ 3 := by field_simp [hs.ne']

private def gMomKer (ε t : ℝ) : ℝ :=
  Real.sqrt (Real.pi / ε) * (1 / (2 * ε) - t ^ 2 / (4 * ε ^ 2)) * Real.exp (-t ^ 2 / (4 * ε))

private def gMomAnti (ε t : ℝ) : ℝ :=
  Real.sqrt (Real.pi / ε) * (t / (2 * ε)) * Real.exp (-t ^ 2 / (4 * ε))

private lemma hasDerivAt_gMomAnti {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (gMomAnti ε) (gMomKer ε t) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x / (2 * ε)) (1 / (2 * ε)) t := by
    simpa using (hasDerivAt_id t).div_const (2 * ε)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x ^ 2 / (4 * ε)))
      (Real.exp (-t ^ 2 / (4 * ε)) * (-2 * t / (4 * ε))) t :=
    (((hasDerivAt_pow 2 t).neg).div_const (4 * ε)).exp.congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  exact ((h1.const_mul (Real.sqrt (Real.pi / ε))).mul h2).congr_deriv
    (by dsimp only [gMomKer]; field_simp [hε.ne']; ring)

private lemma integral_sq_mul_nearlyCos_mul_exp {m ε : ℝ} (hm0 : 0 < m) (hε : 0 < ε) :
    ∫ ω : ℝ, ω ^ 2 * nearlyCos m ω * Real.exp (-ε * ω ^ 2) =
      m * ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (m - 1) * gMomKer ε t := by
  let F : ℝ × ℝ → ℝ := fun p ↦
    (1 - p.2) ^ (m - 1) * (p.1 ^ 2 * Real.cos (p.1 * p.2) * Real.exp (-ε * p.1 ^ 2))
  have hω_int : Integrable (fun ω : ℝ ↦ ω ^ 2 * Real.exp (-ε * ω ^ 2)) := by
    simpa using Real.integrable_pow_mul_exp_neg_sub_sq hε 2 0
  have hF_meas : Measurable F :=
    ((measurable_const.sub measurable_snd).pow_const (m - 1)).mul
      (((measurable_fst.pow_const 2).mul
        (Real.continuous_cos.measurable.comp (measurable_fst.mul measurable_snd))).mul
        (Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_fst.pow_const 2))))
  have hF_int : Integrable F ((volume : Measure ℝ).prod (volume.restrict (Set.Ioo 0 1))) := by
    refine (hω_int.mul_prod (integrableOn_one_sub_rpow_Ioo hm0)).mono'
      hF_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂((volume : Measure ℝ).prod (volume.restrict (Set.Ioo 0 1))),
        p.2 ∈ Set.Ioo (0 : ℝ) 1 :=
      (MeasureTheory.Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.preimage measurable_snd)).mpr
        (Eventually.of_forall fun _ ↦ ae_restrict_mem measurableSet_Ioo)
    filter_upwards [hae] with p hp
    have h1t : 0 ≤ (1 - p.2) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr hp.2.le) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t, abs_mul, abs_mul,
      abs_of_nonneg (sq_nonneg p.1), abs_of_pos (Real.exp_pos _)]
    exact (by gcongr; exact Real.abs_cos_le_one _ :
      (1 - p.2) ^ (m - 1) * (p.1 ^ 2 * |Real.cos (p.1 * p.2)| * Real.exp (-ε * p.1 ^ 2)) ≤
        (1 - p.2) ^ (m - 1) * (p.1 ^ 2 * 1 * Real.exp (-ε * p.1 ^ 2))).trans_eq (by ring)
  have hpt : ∫ ω : ℝ, ω ^ 2 * nearlyCos m ω * Real.exp (-ε * ω ^ 2) =
      m * ∫ ω : ℝ, ∫ t in Set.Ioo (0 : ℝ) 1, F (ω, t) := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [nearlyCos_eq_integral hm0, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo,
      show ω ^ 2 * (m * ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (m - 1) * Real.cos (ω * t)) *
          Real.exp (-ε * ω ^ 2) =
        m * (ω ^ 2 * Real.exp (-ε * ω ^ 2) *
          ∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (m - 1) * Real.cos (ω * t)) by ring]
    congr 1; rw [← MeasureTheory.integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by dsimp only [F]; ring
  rw [hpt, MeasureTheory.integral_integral_swap (f := fun ω t ↦ F (ω, t)) hF_int]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  rw [show (fun ω : ℝ ↦ F (ω, t)) =
      fun ω ↦ (1 - t) ^ (m - 1) * (ω ^ 2 * Real.cos (ω * t) * Real.exp (-ε * ω ^ 2)) from rfl,
    MeasureTheory.integral_const_mul, integral_sq_mul_cos_mul_exp hε, gMomKer]

private lemma integrableOn_rpow_mul_gMomKer {m ε : ℝ} (hm0 : 0 < m) (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (m - 1) * gMomKer ε t) (Set.Ioc 0 1) := by
  have hcont : Continuous (gMomKer ε) := by unfold gMomKer; fun_prop
  refine (((integrableOn_one_sub_rpow_Ioo hm0).congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul
    (Real.sqrt (Real.pi / ε) * (1 / (2 * ε) + 1 / (4 * ε ^ 2)))).mono'
    (((measurable_const.sub measurable_id).pow_const (m - 1)).mul
      hcont.measurable).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
  have hJ : |gMomKer ε t| ≤ Real.sqrt (Real.pi / ε) * (1 / (2 * ε) + 1 / (4 * ε ^ 2)) := by
    rw [gMomKer, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos (Real.exp_pos _)]
    have hmid : |1 / (2 * ε) - t ^ 2 / (4 * ε ^ 2)| ≤ 1 / (2 * ε) + 1 / (4 * ε ^ 2) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
      gcongr; nlinarith only [ht.1, ht.2]
    have hexp1 : Real.exp (-t ^ 2 / (4 * ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
    exact (by gcongr : Real.sqrt (Real.pi / ε) * |1 / (2 * ε) - t ^ 2 / (4 * ε ^ 2)| *
        Real.exp (-t ^ 2 / (4 * ε)) ≤
      Real.sqrt (Real.pi / ε) * (1 / (2 * ε) + 1 / (4 * ε ^ 2)) * 1).trans_eq (by ring)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
  exact (mul_le_mul_of_nonneg_left hJ h1t).trans_eq (by ring)

private lemma abs_gMomAnti_half_le {s : ℝ} (hs : 4 ≤ s) :
    |gMomAnti (s ^ 2)⁻¹ (1 / 2)| ≤ 3 / 2 * 16 ^ 3 * Real.sqrt Real.pi := by
  have hs0 : 0 < s := by linarith only [hs]
  have hexp : Real.exp (-(1 / 2 : ℝ) ^ 2 / (4 * (s ^ 2)⁻¹)) ≤ 6 * 16 ^ 3 / s ^ 6 := by
    rw [show -(1 / 2 : ℝ) ^ 2 / (4 * (s ^ 2)⁻¹) = -(s ^ 2 / 16) by field_simp [hs0.ne']; ring]
    exact exp_neg_div_sixteen_le hs0
  rw [gMomAnti, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (by positivity),
    abs_of_pos (Real.exp_pos _), div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le,
    Real.sqrt_sq hs0.le,
    show (1 / 2 : ℝ) / (2 * (s ^ 2)⁻¹) = s ^ 2 / 4 by field_simp [hs0.ne']; ring]
  calc Real.sqrt Real.pi * s * (s ^ 2 / 4) * Real.exp (-(1 / 2 : ℝ) ^ 2 / (4 * (s ^ 2)⁻¹))
      ≤ Real.sqrt Real.pi * s * (s ^ 2 / 4) * (6 * 16 ^ 3 / s ^ 6) := by gcongr
    _ = 3 / 2 * 16 ^ 3 * Real.sqrt Real.pi / s ^ 3 := by field_simp [hs0.ne']; ring
    _ ≤ 3 / 2 * 16 ^ 3 * Real.sqrt Real.pi :=
        div_le_self (by positivity) (one_le_pow₀ (by linarith only [hs]))

private lemma abs_gMomKer_le_of_half_le {s t : ℝ} (hs : 4 ≤ s) (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1) :
    |gMomKer (s ^ 2)⁻¹ t| ≤ 6 * 16 ^ 3 * Real.sqrt Real.pi := by
  have hs0 : 0 < s := by linarith only [hs]
  have hs1 : 1 ≤ s ^ 2 := one_le_pow₀ (by linarith only [hs])
  have hexp : Real.exp (-t ^ 2 / (4 * (s ^ 2)⁻¹)) ≤ 6 * 16 ^ 3 / s ^ 6 := by
    have hle : -t ^ 2 / (4 * (s ^ 2)⁻¹) ≤ -(s ^ 2 / 16) := by
      have ht_sq : 1 / 4 ≤ t ^ 2 := by nlinarith only [ht1]
      calc -t ^ 2 / (4 * (s ^ 2)⁻¹) = -(t ^ 2 * s ^ 2 / 4) := by field_simp [hs0.ne']
        _ ≤ -(1 / 4 * s ^ 2 / 4) := by gcongr
        _ = -(s ^ 2 / 16) := by ring
    exact (Real.exp_le_exp.mpr hle).trans (exp_neg_div_sixteen_le hs0)
  have hmid : |1 / (2 * (s ^ 2)⁻¹) - t ^ 2 / (4 * ((s ^ 2)⁻¹) ^ 2)| ≤ s ^ 4 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos (by positivity), abs_of_nonneg (by positivity)]
    have ht_sq : t ^ 2 ≤ 1 := by nlinarith only [ht1, ht2]
    have hs24 : s ^ 2 ≤ s ^ 4 := by nlinarith only [hs, hs1]
    calc 1 / (2 * (s ^ 2)⁻¹) + t ^ 2 / (4 * ((s ^ 2)⁻¹) ^ 2)
        = s ^ 2 / 2 + t ^ 2 * s ^ 4 / 4 := by field_simp [hs0.ne']
      _ ≤ s ^ 4 / 2 + 1 * s ^ 4 / 4 := by gcongr
      _ ≤ s ^ 4 := by linarith only [show 0 ≤ s ^ 4 by positivity]
  rw [gMomKer, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos (Real.exp_pos _),
    div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hs0.le]
  calc Real.sqrt Real.pi * s * |1 / (2 * (s ^ 2)⁻¹) - t ^ 2 / (4 * ((s ^ 2)⁻¹) ^ 2)| *
        Real.exp (-t ^ 2 / (4 * (s ^ 2)⁻¹))
      ≤ Real.sqrt Real.pi * s * s ^ 4 * (6 * 16 ^ 3 / s ^ 6) := by gcongr
    _ = 6 * 16 ^ 3 * Real.sqrt Real.pi / s := by field_simp [hs0.ne']
    _ ≤ 6 * 16 ^ 3 * Real.sqrt Real.pi := div_le_self (by positivity) (by linarith only [hs])

private lemma gMomAnti_integral_ge {m s : ℝ} (hs : 4 ≤ s) (hm2 : m ≤ 2) :
    (Real.sqrt Real.pi * Real.exp (-1) / 2) * s ≤
      ∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 2) * gMomAnti (s ^ 2)⁻¹ t := by
  have hs0 : 0 < s := by linarith only [hs]
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (m - 2) * gMomAnti (s ^ 2)⁻¹ t
  have hK_cont : Continuous (gMomAnti (s ^ 2)⁻¹) := by unfold gMomAnti; fun_prop
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) :=
    (continuousOn_of_forall_continuousAt fun t ht ↦
      (Real.continuousAt_rpow_const (1 - t) (m - 2)
        (Or.inl (by linarith only [ht.2] : 1 - t ≠ 0))).comp
        (continuousAt_const.sub continuousAt_id)).mul hK_cont.continuousOn
  have hab1 : s⁻¹ ≤ 2 * s⁻¹ := by linarith only [inv_pos.mpr hs0]
  have hb2 : 2 * s⁻¹ ≤ 1 / 2 := by rw [← div_eq_mul_inv, div_le_iff₀ hs0]; linarith only [hs]
  have hg_ii {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
      IntervalIntegrable g volume a b :=
    (hg_cont.mono (Set.Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hg_nn {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) : 0 ≤ ∫ t in a..b, g t :=
    intervalIntegral.integral_nonneg hab fun t ht ↦ by
      have ht0 : 0 ≤ t := ha.trans ht.1
      exact mul_nonneg (Real.rpow_nonneg (by linarith only [ht.2, hb]) _)
        (by dsimp only [gMomAnti]; positivity)
  have hii0a := hg_ii le_rfl (inv_nonneg.mpr hs0.le) (hab1.trans hb2)
  have hiiab := hg_ii (inv_nonneg.mpr hs0.le) hab1 hb2
  have hiib2 := hg_ii ((inv_nonneg.mpr hs0.le).trans hab1) hb2 le_rfl
  have hsplit_g : ∫ t in (0 : ℝ)..(1 / 2), g t =
      ((∫ t in (0 : ℝ)..s⁻¹, g t) + ∫ t in s⁻¹..(2 * s⁻¹), g t) +
        ∫ t in (2 * s⁻¹)..(1 / 2), g t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii0a.trans hiiab) hiib2,
      ← intervalIntegral.integral_add_adjacent_intervals hii0a hiiab]
  have hconst_le : ∫ t in s⁻¹..(2 * s⁻¹), (Real.sqrt Real.pi * Real.exp (-1) / 2 * s ^ 2) ≤
      ∫ t in s⁻¹..(2 * s⁻¹), g t := by
    refine intervalIntegral.integral_mono_on hab1 intervalIntegrable_const hiiab fun t ht ↦ ?_
    have hpow_ge : 1 ≤ (1 - t) ^ (m - 2) := by
      simpa using Real.rpow_le_rpow_of_nonpos (by linarith only [ht.2, hb2] : 0 < 1 - t)
        (by linarith only [ht.1, inv_pos.mpr hs0] : 1 - t ≤ 1)
        (by linarith only [hm2] : m - 2 ≤ 0)
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-t ^ 2 / (4 * (s ^ 2)⁻¹)) := by
      refine Real.exp_le_exp.mpr ?_
      have hts : t * s ≤ 2 :=
        (mul_le_mul_of_nonneg_right ht.2 hs0.le).trans_eq (by field_simp [hs0.ne'])
      have hts0 : 0 ≤ t * s := mul_nonneg (ht.1.trans' (inv_nonneg.mpr hs0.le)) hs0.le
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by positivity)]
      calc t ^ 2 = (t * s) ^ 2 * (s ^ 2)⁻¹ := by field_simp [hs0.ne']
        _ ≤ 4 * (s ^ 2)⁻¹ := by gcongr; nlinarith only [hts0, hts]
        _ = 1 * (4 * (s ^ 2)⁻¹) := (one_mul _).symm
    have hK_ge : Real.sqrt Real.pi * Real.exp (-1) / 2 * s ^ 2 ≤ gMomAnti (s ^ 2)⁻¹ t := by
      have ht0 : 0 ≤ t := (inv_nonneg.mpr hs0.le).trans ht.1
      rw [gMomAnti, div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hs0.le,
        (show t / (2 * (s ^ 2)⁻¹) = t * s ^ 2 / 2 by field_simp [hs0.ne'])]
      calc Real.sqrt Real.pi * Real.exp (-1) / 2 * s ^ 2
          = Real.sqrt Real.pi * s * (s⁻¹ * s ^ 2 / 2) * Real.exp (-1) := by field_simp [hs0.ne']
        _ ≤ Real.sqrt Real.pi * s * (t * s ^ 2 / 2) * Real.exp (-t ^ 2 / (4 * (s ^ 2)⁻¹)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by gcongr; exact ht.1) (by positivity))
              hexp_ge (Real.exp_pos _).le (by positivity)
    simpa only [one_mul] using mul_le_mul hpow_ge hK_ge (by positivity) (by positivity)
  have hconst_val : ∫ _ in s⁻¹..(2 * s⁻¹), (Real.sqrt Real.pi * Real.exp (-1) / 2 * s ^ 2) =
      (Real.sqrt Real.pi * Real.exp (-1) / 2) * s := by
    simp only [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hs0.ne']; ring
  linarith only [hsplit_g, hg_nn le_rfl (inv_nonneg.mpr hs0.le) (hab1.trans hb2),
    hg_nn ((inv_nonneg.mpr hs0.le).trans hab1) hb2 le_rfl, hconst_le, hconst_val]

private lemma not_integrable_sq_mul_nearlyCos_of_pos_le_two {m : ℝ} (hm0 : 0 < m)
    (hm2 : m ≤ 2) (hm1 : m ≠ 1) : ¬ Integrable (fun ω : ℝ ↦ ω ^ 2 * nearlyCos m ω) := by
  intro hint
  let M : ℝ := ∫ ω : ℝ, |ω ^ 2 * nearlyCos m ω|
  let Ψ : ℝ → ℝ := fun ε ↦ ∫ ω : ℝ, ω ^ 2 * nearlyCos m ω * Real.exp (-ε * ω ^ 2)
  have hΨ_bd : ∀ ε : ℝ, 0 < ε → |Ψ ε| ≤ M := fun ε hε ↦ by
    have hpt : ∀ ω : ℝ, ‖ω ^ 2 * nearlyCos m ω * Real.exp (-ε * ω ^ 2)‖ ≤
        |ω ^ 2 * nearlyCos m ω| := fun ω ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (abs_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith only [hε, sq_nonneg ω]))
    have hΨ_meas : Measurable fun ω : ℝ ↦ ω ^ 2 * nearlyCos m ω * Real.exp (-ε * ω ^ 2) :=
      ((measurable_id.pow_const 2).mul
        (continuous_nearlyCos (add_one_add_natCast_ne_zero_of_pos hm0)).measurable).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id.pow_const 2)))
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono (hint.abs.mono' hΨ_meas.aestronglyMeasurable (Eventually.of_forall hpt)).norm
        hint.abs hpt)
  let C_tail := (6 * 16 ^ 3 * Real.sqrt Real.pi) *
    ∫ t in Set.Ioc (1 / 2 : ℝ) 1, (1 - t) ^ (m - 1)
  let C_rem := (1 / 2 : ℝ) ^ (m - 1) * (3 / 2 * 16 ^ 3 * Real.sqrt Real.pi) + C_tail
  let A := |m - 1| * (Real.sqrt Real.pi * Real.exp (-1) / 2)
  have hA : 0 < A := mul_pos (abs_pos.mpr (sub_ne_zero.mpr hm1)) (by positivity)
  let s : ℝ := max 4 ((M / m + C_rem + 1) / A)
  have hs4 : 4 ≤ s := le_max_left _ _
  let ε : ℝ := (s ^ 2)⁻¹
  have hε : 0 < ε := by positivity
  have hIoc_int := integrableOn_rpow_mul_gMomKer hm0 hε
  have hsplit : (∫ t in Set.Ioo (0 : ℝ) 1, (1 - t) ^ (m - 1) * gMomKer ε t) =
      (∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 1) * gMomKer ε t) +
        ∫ t in Set.Ioc (1 / 2 : ℝ) 1, (1 - t) ^ (m - 1) * gMomKer ε t := by
    rw [← integral_Ioc_eq_integral_Ioo,
      (Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).symm,
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hIoc_int.mono_set (Set.Ioc_subset_Ioc_right (by norm_num)))
        (hIoc_int.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))),
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hibp : ∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 1) * gMomKer ε t =
      (1 / 2 : ℝ) ^ (m - 1) * gMomAnti ε (1 / 2) +
        (m - 1) * ∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 2) * gMomAnti ε t := by
    have h1t_ne : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2), 1 - t ≠ 0 := fun t ht ↦ by
      rw [uIcc_of_le (by norm_num)] at ht; linarith only [ht.2]
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
        HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (m - 1)) (-(m - 1) * (1 - t) ^ (m - 2)) t :=
      fun t ht ↦ ((Real.hasDerivAt_rpow_const (p := m - 1) (Or.inl (h1t_ne t ht))).comp t
        (by simpa using (hasDerivAt_id t).const_sub (1 : ℝ))).congr_deriv (by ring_nf)
    have hI := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
      (fun t _ ↦ hasDerivAt_gMomAnti hε t)
      (continuousOn_const.mul (continuousOn_of_forall_continuousAt fun t ht ↦
        (Real.continuousAt_rpow_const (1 - t) (m - 2) (Or.inl (h1t_ne t ht))).comp
          (continuousAt_const.sub continuousAt_id))).intervalIntegrable
      ((by unfold gMomKer; fun_prop : Continuous (gMomKer ε)).intervalIntegrable 0 (1 / 2))
    rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, sub_zero, Real.one_rpow,
      show gMomAnti ε 0 = 0 by simp [gMomAnti], mul_zero, sub_zero] at hI
    rw [hI, sub_eq_add_neg, ← intervalIntegral.integral_neg,
      ← intervalIntegral.integral_const_mul]
    congr 1; exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have htail_bd : |∫ t in Set.Ioc (1 / 2 : ℝ) 1, (1 - t) ^ (m - 1) * gMomKer ε t| ≤ C_tail := by
    have hbase_tail := ((integrableOn_one_sub_rpow_Ioo hm0).congr_set_ae
      Ioo_ae_eq_Ioc.symm).mono_set (Set.Ioc_subset_Ioc_left (by norm_num : (0 : ℝ) ≤ 1 / 2))
    refine (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_on (hIoc_int.mono_set (Set.Ioc_subset_Ioc_left (by norm_num))).norm
        (hbase_tail.const_mul (6 * 16 ^ 3 * Real.sqrt Real.pi))
        measurableSet_Ioc fun t ht ↦ ?_).trans_eq (by rw [MeasureTheory.integral_const_mul])
    have h1t : 0 ≤ (1 - t) ^ (m - 1) := Real.rpow_nonneg (sub_nonneg.mpr ht.2) _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1t]
    exact (mul_le_mul_of_nonneg_left (abs_gMomKer_le_of_half_le hs4 ht.1.le ht.2) h1t).trans_eq
      (mul_comm _ _)
  have hΨ_rel := integral_sq_mul_nearlyCos_mul_exp hm0 hε
  change Ψ ε = _ at hΨ_rel
  rw [hsplit, hibp] at hΨ_rel
  have heq : (m - 1) * ∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 2) * gMomAnti ε t =
      Ψ ε / m - ((1 / 2 : ℝ) ^ (m - 1) * gMomAnti ε (1 / 2) +
        ∫ t in Set.Ioc (1 / 2 : ℝ) 1, (1 - t) ^ (m - 1) * gMomKer ε t) := by
    field_simp [hm0.ne'] at hΨ_rel ⊢; linarith only [hΨ_rel]
  have htri : |m - 1| * |∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 2) * gMomAnti ε t| ≤
      |Ψ ε| / m + |(1 / 2 : ℝ) ^ (m - 1) * gMomAnti ε (1 / 2)| +
        |∫ t in Set.Ioc (1 / 2 : ℝ) 1, (1 - t) ^ (m - 1) * gMomKer ε t| := by
    rw [← abs_mul, heq]
    have hdiv : |Ψ ε / m| = |Ψ ε| / m := by rw [abs_div, abs_of_pos hm0]
    exact hdiv ▸ ((abs_sub (Ψ ε / m) _).trans (add_le_add le_rfl (abs_add_le _ _))).trans_eq
      (add_assoc _ _ _).symm
  have hrem1 : |(1 / 2 : ℝ) ^ (m - 1) * gMomAnti ε (1 / 2)| ≤
      (1 / 2 : ℝ) ^ (m - 1) * (3 / 2 * 16 ^ 3 * Real.sqrt Real.pi) := by
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    exact mul_le_mul_of_nonneg_left (abs_gMomAnti_half_le hs4) (Real.rpow_nonneg (by norm_num) _)
  have hge := gMomAnti_integral_ge hs4 hm2
  have hleft : A * s ≤ |m - 1| * |∫ t in (0 : ℝ)..(1 / 2), (1 - t) ^ (m - 2) * gMomAnti ε t| := by
    rw [abs_of_nonneg ((by positivity : 0 ≤ Real.sqrt Real.pi * Real.exp (-1) / 2 * s).trans hge),
      show A * s = |m - 1| * (Real.sqrt Real.pi * Real.exp (-1) / 2 * s) by dsimp only [A]; ring]
    exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)
  have hψ := div_le_div_of_nonneg_right (hΨ_bd ε hε) hm0.le
  have hs_ge : M / m + C_rem + 1 ≤ A * s :=
    (show M / m + C_rem + 1 = A * ((M / m + C_rem + 1) / A) by
      field_simp [hA.ne']).symm ▸ mul_le_mul_of_nonneg_left (le_max_right _ _) hA.le
  dsimp only [C_rem] at hs_ge; linarith only [htri, hleft, hψ, hrem1, htail_bd, hs_ge]

/-- **Eq (36) (`main.tex:640-646`)**: the second-moment integrand `ω ↦ ω ^ 2 * nearlyCos m ω` is
not Lebesgue integrable on `ℝ` for any `m ≥ 0`. -/
theorem not_integrable_sq_mul_nearlyCos {m : ℝ} (hm : 0 ≤ m) :
    ¬ Integrable (fun ω : ℝ ↦ ω ^ 2 * nearlyCos m ω) := by
  by_cases hcase : m = 0 ∨ m = 1 ∨ 2 ≤ m
  · intro hint
    exact not_tendsto_integral_sq_mul_nearlyCos hcase ⟨_, intervalIntegral_tendsto_integral hint
      tendsto_neg_atTop_atBot tendsto_id⟩
  · push Not at hcase
    exact not_integrable_sq_mul_nearlyCos_of_pos_le_two
      (lt_of_le_of_ne hm (Ne.symm hcase.1)) hcase.2.2.le hcase.2.1

/-! ### 4. Appendix B: Gaussian Second Moment and Gamma Analytic Continuation (Eqs 37–39) -/

/-- **Eq (38a) (`main.tex:658-660`)**: standard Gaussian second moment via `TwoVariableHermite`:
`∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2`. -/
theorem integral_sq_mul_exp_neg_sq :
    ∫ x : ℝ, x ^ 2 * Real.exp (-x ^ 2) = Real.sqrt Real.pi / 2 := by
  have h := Real.integral_pow_mul_exp_neg_sub_sq one_pos 2 0
  simp only [neg_one_mul, sub_zero, div_one, mul_one, Polynomial.twoVarHermite_two,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
  rw [h]; ring

/-- **Eq (39) inner Gaussian integral (`main.tex:671`)**: for `0 < a`,
`∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt Real.pi / 2 * a ^ (-3 / 2 : ℝ)`. -/
theorem integral_sq_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-a * x ^ 2) = Real.sqrt Real.pi / 2 * a ^ (-3 / 2 : ℝ) := by
  have h := Real.integral_pow_mul_exp_neg_sub_sq ha 2 0
  simp only [sub_zero, Polynomial.twoVarHermite_two, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_add] at h
  rw [h, Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow a]
  have hpow : (a ^ (1 / 2 : ℝ))⁻¹ * a⁻¹ = a ^ (-3 / 2 : ℝ) := by
    rw [← Real.rpow_neg ha.le, ← Real.rpow_neg_one, ← Real.rpow_add ha]; norm_num
  rw [← hpow]; field_simp [ha.ne']; ring

/-- Exact Gamma evaluation `Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi`
(`main.tex:671, 678`). -/
theorem gamma_neg_one_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h; linarith

/-- **Eq (39) analytic-continuation Gamma cancellation (`main.tex:678-680`)**:
`(Real.sqrt Real.pi / (2 * Real.Gamma (-1 / 2))) * Real.Gamma (-1 / 2) =
Real.sqrt Real.pi / 2`. -/
theorem eq39_gamma_cancellation :
    (Real.sqrt Real.pi / (2 * Real.Gamma (-1 / 2))) * Real.Gamma (-1 / 2) =
      Real.sqrt Real.pi / 2 := by
  have hne : Real.Gamma (-1 / 2) ≠ 0 := by
    rw [gamma_neg_one_half]; exact mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne'
  calc (Real.sqrt Real.pi / (2 * Real.Gamma (-1 / 2))) * Real.Gamma (-1 / 2)
      = Real.sqrt Real.pi / 2 * (Real.Gamma (-1 / 2) / Real.Gamma (-1 / 2)) := by ring
    _ = Real.sqrt Real.pi / 2 := by rw [div_self hne, mul_one]

/-- **Divergence of the real integral in Eq (39) (`main.tex:678, 683-691`)**: the formal umbral
integral `∫ s in Ioi 0, Real.exp (-s) * s ^ (-3 / 2 : ℝ)` does not exist as a Lebesgue integral
because of the non-integrable singularity at `s = 0`, explaining why Eq (39) relies on Gamma
analytic continuation. -/
theorem not_integrableOn_exp_neg_mul_rpow_neg_three_halves :
    ¬ IntegrableOn (fun s : ℝ ↦ Real.exp (-s) * s ^ (-3 / 2 : ℝ)) (Set.Ioi 0) := by
  intro hint
  have hIoo : IntegrableOn (fun s : ℝ ↦ s ^ (-3 / 2 : ℝ)) (Set.Ioo 0 1) := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ (-3 / 2 : ℝ)) (Set.Ioo 0 1) :=
      continuousOn_of_forall_continuousAt fun s hs ↦
        Real.continuousAt_rpow_const s (-3 / 2) (Or.inl hs.1.ne')
    refine ((hint.mono_set Set.Ioo_subset_Ioi_self).const_mul (Real.exp 1)).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have h0 : 0 ≤ s ^ (-3 / 2 : ℝ) := Real.rpow_nonneg hs.1.le _
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    calc s ^ (-3 / 2 : ℝ) = (Real.exp 1 * Real.exp (-1)) * s ^ (-3 / 2 : ℝ) := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ (Real.exp 1 * Real.exp (-s)) * s ^ (-3 / 2 : ℝ) := by gcongr; exact hs.2.le
      _ = Real.exp 1 * (Real.exp (-s) * s ^ (-3 / 2 : ℝ)) := by ring
  have hlt := (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hIoo
  norm_num at hlt

end Papers.arxiv_2410_22850

end
