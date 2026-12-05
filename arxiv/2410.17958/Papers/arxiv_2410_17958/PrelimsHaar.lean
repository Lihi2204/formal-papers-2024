module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Anindya De, Shivam Nadimpalli,
   Rocco A. Servedio, Erik Waingarten, "Lower Bounds for Convexity Testing", arXiv:2410.17958,
   https://arxiv.org/abs/2410.17958. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
public import CslibFrontier.Foundations.Probability.Gaussian.Correlated
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Papers.arxiv_2410_17958.Prelims
public import TauCeti.MeasureTheory.Measure.Haar.Unique
public import TauCeti.Topology.Algebra.UnitaryGroup

import CslibFrontier.Foundations.Probability.Gaussian.CDF
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Bivariate Gaussian Tail (Willink), Chi-Squared Subintervals, and Haar Orthogonal Transformations

This module formalizes the remaining probabilistic and Haar-measure preliminaries for
`arXiv:2410.17958`:

* **Proposition 31 (`prop:bivariate-gaussian-tail`, `anindya-indistinguishability.tex:253-265`)**:
  `millsRatio`, `antitone_millsRatio`, `bivariate_gaussian_tail`, and `stdGaussian_bivariate_tail`
  (Willink's 2005 upper bound for $\rho$-correlated standard Gaussians).
* **Chi-squared subinterval anti-concentration**: `chiSquared_subinterval_prob_ge` — any subinterval
  $[a, b] \subseteq [k - 4\sqrt{k}, k]$ ($k \ge 100$) has $\chi^2(k)$ probability
  $\Omega((b - a) / \sqrt{k})$.
* **Haar random orthogonal transformations & subspace projections**: normalized Haar probability
  measure `haarOrthogonal m` on $O(m)$, its action `orthAct` on $\mathbb{R}^m$, uniform-sphere
  pushforward `haarOrthogonal_map_unit`, and subspace projection concentration
  `haarOrthogonal_proj_concentration`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Metric Finset
open scoped ENNReal NNReal RealInnerProductSpace Topology Nat Matrix

namespace Papers.arxiv_2410_17958

/-! ### Proposition 31 (`prop:bivariate-gaussian-tail`, Willink 2005): bivariate Gaussian tail -/

/-- Mills' ratio $R(x) := \frac{\Phi(-x)}{\varphi(x)}$ of the standard Gaussian. -/
@[expose]
noncomputable def millsRatio (x : ℝ) : ℝ :=
  stdPhi (-x) / stdPdf x

theorem antitone_millsRatio : Antitone millsRatio := by
  have hderiv : ∀ x : ℝ, HasDerivAt millsRatio (x * millsRatio x - 1) x := fun x ↦ by
    have hd_num : HasDerivAt (fun y : ℝ ↦ stdPhi (-y)) (-stdPdf x) x :=
      ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-x)).comp x
        (hasDerivAt_neg x)).congr_deriv (by rw [← stdPdf_eq_gaussianPDFReal, stdPdf_neg]; ring)
    have hpdf_ne : stdPdf x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    refine (hd_num.div (hasDerivAt_stdPdf x) hpdf_ne).congr_deriv ?_
    dsimp [millsRatio]
    field_simp
    ring
  have hanti : AntitoneOn millsRatio univ := by
    refine antitoneOn_of_deriv_nonpos convex_univ
      (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt) fun x _ ↦ ?_
    rw [(hderiv x).deriv]
    have hpdf_pos : 0 < stdPdf x := gaussianPDFReal_pos 0 1 x one_ne_zero
    rcases le_or_gt x 0 with hx | hx
    · have hphi_nonneg : 0 ≤ stdPhi (-x) := cdf_nonneg (gaussianReal 0 1) (-x)
      have hm_nonneg : 0 ≤ millsRatio x := div_nonneg hphi_nonneg hpdf_pos.le
      nlinarith
    · have htail := gaussian_tail_le_mills hx
      have hneg : stdPhi (-x) = 1 - stdPhi x := cdf_gaussianReal_neg one_ne_zero x
      have hm_le : millsRatio x ≤ 1 / x := by
        rw [millsRatio, div_le_iff₀ hpdf_pos, hneg, stdPdf_eq]
        calc 1 - stdPhi x ≤ (√(2 * π))⁻¹ * (1 / x) * Real.exp (-x ^ 2 / 2) := htail
          _ = 1 / x * ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) := by ring
      have := mul_le_mul_of_nonneg_left hm_le hx.le
      rw [mul_one_div_cancel hx.ne'] at this
      linarith
  exact fun x y hxy ↦ hanti trivial trivial hxy

/-- **Proposition 31 (`prop:bivariate-gaussian-tail`, `anindya-indistinguishability.tex:253-265`,
Willink 2005, Eq. (2.11))**:
for $(Z_1, Z_2) \sim N(0, \Sigma)$ with $\Sigma = \begin{bmatrix} 1 & \rho \\ \rho & 1
\end{bmatrix}$ ($0 < \rho < 1$) and any thresholds $h, k \in \mathbb{R}$ (in particular $h, k > 0$),
$\Pr[Z_1 > h \wedge Z_2 > k] \le \Phi(-h)\left(\Phi\left(\frac{\rho h - k}{\sqrt{1 - \rho^2}}\right)
+ \rho e^{(h^2 - k^2) / 2} \Phi\left(\frac{\rho k - h}{\sqrt{1 - \rho^2}}\right)\right)$. -/
theorem bivariate_gaussian_tail {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (h k : ℝ) :
    (correlatedGaussian ρ).real {p : ℝ × ℝ | h < p.1 ∧ k < p.2} ≤
      stdPhi (-h) * (stdPhi ((ρ * h - k) / √(1 - ρ ^ 2)) +
        ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPhi ((ρ * k - h) / √(1 - ρ ^ 2))) := by
  set σ : ℝ := √(1 - ρ ^ 2)
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  have hσ_pos : 0 < σ := Real.sqrt_pos.2 h1ρ
  have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  have hS : MeasurableSet {p : ℝ × ℝ | h < p.1 ∧ k < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hfub : (correlatedGaussian ρ).real {p : ℝ × ℝ | h < p.1 ∧ k < p.2} =
      ∫ x in Ioi h, stdPdf x * stdPhi ((ρ * x - k) / σ) := by
    have hcond : ∀ x : ℝ, (gaussianReal 0 1).real {y : ℝ | k < ρ * x + σ * y} =
        stdPhi ((ρ * x - k) / σ) := fun x ↦ by
      have hset : {y : ℝ | k < ρ * x + σ * y} = (Set.Iic ((k - ρ * x) / σ))ᶜ := by
        ext y
        simp only [mem_ofPred_eq, Set.mem_compl_iff, Set.mem_Iic, not_le, div_lt_iff₀ hσ_pos]
        constructor <;> intro hy <;> linarith
      rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
        ← cdf_gaussianReal_neg one_ne_zero]
      congr 1
      ring
    rw [measureReal_def, correlatedGaussian_def, Measure.map_apply (by fun_prop) hS,
      Measure.prod_apply (hS.preimage (by fun_prop))]
    have hslice : ∀ x : ℝ, (gaussianReal 0 1) {y : ℝ | h < x ∧ k < ρ * x + σ * y} =
        (Set.Ioi h).indicator (fun z ↦ ENNReal.ofReal (stdPhi ((ρ * z - k) / σ))) x := fun x ↦ by
      by_cases hx : h < x
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hx), ← hcond x, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
        congr 1
        ext y
        simp [hx]
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_Ioi] using hx)]
        have hemp : {y : ℝ | h < x ∧ k < ρ * x + σ * y} = ∅ := by
          ext y
          simp [hx]
        rw [hemp, measure_empty]
    have hl_eq :
        (∫⁻ x, (gaussianReal 0 1)
          (Prod.mk x ⁻¹' ((fun g : ℝ × ℝ ↦ (g.1, ρ * g.1 + √(1 - ρ ^ 2) * g.2)) ⁻¹'
            {p | h < p.1 ∧ k < p.2})) ∂gaussianReal 0 1) =
        ∫⁻ x, (Set.Ioi h).indicator
          (fun z ↦ ENNReal.ofReal (stdPhi ((ρ * z - k) / σ))) x ∂gaussianReal 0 1 :=
      lintegral_congr fun x ↦ hslice x
    rw [hl_eq,
      lintegral_indicator measurableSet_Ioi, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      restrict_withDensity measurableSet_Ioi,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
        (by fun_prop)]
    have hint_prod : IntegrableOn (fun x : ℝ ↦ stdPdf x * stdPhi ((ρ * x - k) / σ)) (Ioi h) := by
      refine Integrable.mono' (integrable_gaussianPDFReal 0 1).integrableOn ?_
        (ae_of_all _ fun x ↦ ?_)
      · exact ((continuous_gaussianPDFReal 0 1).mul
          ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
            (((continuous_id.const_mul ρ).sub continuous_const).div_const σ))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 x),
          abs_of_nonneg (cdf_nonneg _ _)]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 x) (cdf_le_one _ _)
    have hlint_eq :
        ∫⁻ x in Ioi h,
            (gaussianPDF 0 1 * fun a ↦ ENNReal.ofReal (stdPhi ((ρ * a - k) / σ))) x =
          ENNReal.ofReal (∫ x in Ioi h, stdPdf x * stdPhi ((ρ * x - k) / σ)) := by
      refine (setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_).trans
        (ofReal_integral_eq_lintegral_ofReal hint_prod
          (ae_of_all _ fun x ↦ mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _))).symm
      simp [Pi.mul_apply, gaussianPDF, stdPdf_eq_gaussianPDFReal,
        ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)]
    rw [hlint_eq, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _))]
  let G : ℝ → ℝ := fun x ↦
    -(stdPhi (-x) * stdPhi ((ρ * x - k) / σ) +
      stdPhi (-h) * ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPhi ((ρ * k - x) / σ))
  let G' : ℝ → ℝ := fun x ↦
    stdPdf x * stdPhi ((ρ * x - k) / σ) -
      stdPhi (-x) * (ρ / σ) * stdPdf ((ρ * x - k) / σ) +
      stdPhi (-h) * (ρ / σ) * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPdf ((ρ * k - x) / σ)
  have hgauss_sq : ∀ x : ℝ, (stdPhi (-h) / stdPdf h) * stdPdf x * stdPdf ((ρ * x - k) / σ) =
      stdPhi (-h) * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPdf ((ρ * k - x) / σ) := fun x ↦ by
    have hpdf_h_ne : (√(2 * π))⁻¹ * Real.exp (-h ^ 2 / 2) ≠ 0 := by positivity
    simp only [stdPdf_eq]
    have hexp : -x ^ 2 / 2 + -((ρ * x - k) / σ) ^ 2 / 2 - (-h ^ 2 / 2) =
        (h ^ 2 - k ^ 2) / 2 + -((ρ * k - x) / σ) ^ 2 / 2 := by
      rw [div_pow, div_pow, hσ_sq]
      field_simp
      ring
    calc stdPhi (-h) / ((√(2 * π))⁻¹ * Real.exp (-h ^ 2 / 2)) *
          ((√(2 * π))⁻¹ * Real.exp (-x ^ 2 / 2)) *
          ((√(2 * π))⁻¹ * Real.exp (-((ρ * x - k) / σ) ^ 2 / 2))
        = stdPhi (-h) * (√(2 * π))⁻¹ *
            (Real.exp (-x ^ 2 / 2) * Real.exp (-((ρ * x - k) / σ) ^ 2 / 2) /
              Real.exp (-h ^ 2 / 2)) := by
          field_simp
      _ = stdPhi (-h) * (√(2 * π))⁻¹ *
            Real.exp (-x ^ 2 / 2 + -((ρ * x - k) / σ) ^ 2 / 2 - (-h ^ 2 / 2)) := by
          rw [← Real.exp_add, ← Real.exp_sub]
      _ = stdPhi (-h) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
            ((√(2 * π))⁻¹ * Real.exp (-((ρ * k - x) / σ) ^ 2 / 2)) := by
          rw [hexp, Real.exp_add]
          ring
  have hG_deriv : ∀ x ∈ Set.Ioi h, HasDerivAt G (G' x) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun y : ℝ ↦ stdPhi (-y)) (-stdPdf x) x :=
      ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-x)).comp x
        (hasDerivAt_neg x)).congr_deriv (by rw [← stdPdf_eq_gaussianPDFReal, stdPdf_neg]; ring)
    have hd2 : HasDerivAt (fun y : ℝ ↦ stdPhi ((ρ * y - k) / σ))
        (stdPdf ((ρ * x - k) / σ) * (ρ / σ)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (ρ * y - k) / σ) (ρ / σ) x :=
        ((((hasDerivAt_id x).const_mul ρ).sub_const k).div_const σ).congr_deriv (by ring)
      exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
        ((ρ * x - k) / σ)).comp x hlin
    have hd3 : HasDerivAt (fun y : ℝ ↦ stdPhi ((ρ * k - y) / σ))
        (stdPdf ((ρ * k - x) / σ) * (-1 / σ)) x := by
      have hlin : HasDerivAt (fun y : ℝ ↦ (ρ * k - y) / σ) (-1 / σ) x :=
        (((hasDerivAt_const x (ρ * k)).sub (hasDerivAt_id x)).div_const σ).congr_deriv (by ring)
      exact (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero
        ((ρ * k - x) / σ)).comp x hlin
    refine (((hd1.mul hd2).add
      (hd3.const_mul (stdPhi (-h) * ρ * Real.exp ((h ^ 2 - k ^ 2) / 2)))).neg).congr_deriv ?_
    dsimp [G']
    ring
  have hG'_ge : ∀ x ∈ Set.Ioi h, stdPdf x * stdPhi ((ρ * x - k) / σ) ≤ G' x := fun x hx ↦ by
    have hmills : stdPhi (-x) ≤ (stdPhi (-h) / stdPdf h) * stdPdf x := by
      have hle := antitone_millsRatio hx.out.le
      rwa [millsRatio, millsRatio, div_le_iff₀ (gaussianPDFReal_pos 0 1 x one_ne_zero)] at hle
    have hterm : stdPhi (-x) * (ρ / σ) * stdPdf ((ρ * x - k) / σ) ≤
        stdPhi (-h) * (ρ / σ) * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPdf ((ρ * k - x) / σ) := by
      calc stdPhi (-x) * (ρ / σ) * stdPdf ((ρ * x - k) / σ)
          ≤ ((stdPhi (-h) / stdPdf h) * stdPdf x) * (ρ / σ) * stdPdf ((ρ * x - k) / σ) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmills (by positivity))
              (gaussianPDFReal_nonneg 0 1 _)
        _ = (ρ / σ) * ((stdPhi (-h) / stdPdf h) * stdPdf x * stdPdf ((ρ * x - k) / σ)) := by ring
        _ = stdPhi (-h) * (ρ / σ) * Real.exp ((h ^ 2 - k ^ 2) / 2) *
              stdPdf ((ρ * k - x) / σ) := by
            rw [hgauss_sq x]
            ring
    dsimp [G']
    linarith
  have hG_tend : Tendsto G atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ stdPhi (-x) * stdPhi ((ρ * x - k) / σ)) atTop (𝓝 0) := by
      have hneg_bot : Tendsto (fun x : ℝ ↦ -x) atTop atBot := tendsto_neg_atTop_atBot
      have hphi0 : Tendsto (fun x : ℝ ↦ stdPhi (-x)) atTop (𝓝 0) :=
        (tendsto_cdf_atBot (gaussianReal 0 1)).comp hneg_bot
      refine squeeze_zero (fun x ↦ mul_nonneg (cdf_nonneg _ _) (cdf_nonneg _ _))
        (fun x ↦ mul_le_of_le_one_right (cdf_nonneg _ _) (cdf_le_one _ _)) hphi0
    have ht2 : Tendsto (fun x : ℝ ↦ stdPhi ((ρ * k - x) / σ)) atTop (𝓝 0) := by
      have hlin_bot : Tendsto (fun x : ℝ ↦ (ρ * k - x) / σ) atTop atBot := by
        have h1 : Tendsto (fun x : ℝ ↦ ρ * k - x) atTop atBot :=
          (tendsto_const_nhds.add_atBot tendsto_neg_atTop_atBot).congr
            fun x ↦ (sub_eq_add_neg (ρ * k) x).symm
        exact h1.atBot_div_const hσ_pos
      exact (tendsto_cdf_atBot (gaussianReal 0 1)).comp hlin_bot
    simpa [G] using (ht1.add (ht2.const_mul
      (stdPhi (-h) * ρ * Real.exp ((h ^ 2 - k ^ 2) / 2)))).neg
  have hG_cont : Continuous G := by
    have hc := continuous_cdf_gaussianReal 0 one_ne_zero
    exact (((hc.comp continuous_neg).mul
      (hc.comp (((continuous_id.const_mul ρ).sub continuous_const).div_const σ))).add
      (continuous_const.mul
        (hc.comp ((continuous_const.sub continuous_id).div_const σ)))).neg
  have hint_G' : IntegrableOn G' (Ioi h) := by
    refine integrableOn_Ioi_deriv_of_nonneg hG_cont.continuousWithinAt hG_deriv (fun x hx ↦ ?_)
      hG_tend
    exact (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _)).trans (hG'_ge x hx)
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ stdPdf x * stdPhi ((ρ * x - k) / σ)) (Ioi h) := by
    refine Integrable.mono' hint_G' ?_ ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    · exact ((continuous_gaussianPDFReal 0 1).mul
        ((continuous_cdf_gaussianReal 0 one_ne_zero).comp
          (((continuous_id.const_mul ρ).sub continuous_const).div_const σ))).aestronglyMeasurable
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 x) (cdf_nonneg _ _))]
      exact hG'_ge x hx
  have hval : ∫ x in Ioi h, G' x = 0 - G h :=
    integral_Ioi_of_hasDerivAt_of_tendsto hG_cont.continuousWithinAt hG_deriv hint_G' hG_tend
  rw [hfub]
  calc ∫ x in Ioi h, stdPdf x * stdPhi ((ρ * x - k) / σ)
      ≤ ∫ x in Ioi h, G' x := setIntegral_mono_on hint_lhs hint_G' measurableSet_Ioi hG'_ge
    _ = -G h := by linarith [hval]
    _ = stdPhi (-h) * (stdPhi ((ρ * h - k) / σ) +
          ρ * Real.exp ((h ^ 2 - k ^ 2) / 2) * stdPhi ((ρ * k - h) / σ)) := by
        dsimp [G]
        ring

/-- Projection version of **Proposition 31 (`prop:bivariate-gaussian-tail`)** for unit directions
$u, v \in \mathbb{R}^n$ with $0 < \langle u, v \rangle < 1$ under $\boldsymbol{g} \sim N(0, I_n)$
(`anindya-indistinguishability.tex:267-277`). -/
theorem stdGaussian_bivariate_tail {n : ℕ} {u v : Euc n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hρ0 : 0 < ⟪u, v⟫) (hρ1 : ⟪u, v⟫ < 1) (h k : ℝ) :
    (gaussianMeasure n).real {g : Euc n | h < ⟪u, g⟫ ∧ k < ⟪v, g⟫} ≤
      stdPhi (-h) * (stdPhi ((⟪u, v⟫ * h - k) / √(1 - ⟪u, v⟫ ^ 2)) +
        ⟪u, v⟫ * Real.exp ((h ^ 2 - k ^ 2) / 2) *
          stdPhi ((⟪u, v⟫ * k - h) / √(1 - ⟪u, v⟫ ^ 2))) := by
  have hS : MeasurableSet {p : ℝ × ℝ | h < p.1 ∧ k < p.2} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hmap := stdGaussian_map_inner_prod_eq_correlatedGaussian hu hv
  have hpre : {g : Euc n | h < ⟪u, g⟫ ∧ k < ⟪v, g⟫} =
      (fun g : Euc n ↦ (⟪u, g⟫, ⟪v, g⟫)) ⁻¹' {p : ℝ × ℝ | h < p.1 ∧ k < p.2} := rfl
  rw [gaussianMeasure_eq_stdGaussian, hpre, ← map_measureReal_apply (by fun_prop) hS, hmap]
  exact bivariate_gaussian_tail hρ0 hρ1 h k

/-! ### Chi-squared subinterval density ratio -/

/-- Any subinterval $[a, b] \subseteq [k - 4\sqrt{k}, k]$ ($k \ge 100$) has $\chi^2(k)$ probability
at least $c \cdot \frac{b - a}{\sqrt{k}}$ via comparison with the mode $k - 2$ and
`chiSquared_lower_window_prob_ge`. -/
theorem chiSquared_subinterval_prob_ge {k : ℕ} (hk : 100 ≤ k) {a b : ℝ}
    (hab : a ≤ b) (ha : (k : ℝ) - 4 * √(k : ℝ) ≤ a) (hb : b ≤ (k : ℝ)) :
    ((b - a) / √(k : ℝ)) * (Real.exp (-20) / (144 * 10368)) ≤
      (TauCeti.Probability.chiSquaredMeasure k).real (Icc a b) := by
  set m : ℝ := (k : ℝ)
  have hk1 : 1 ≤ k := by omega
  have hm_pos : 0 < m := Nat.cast_pos.2 hk1
  have hm100 : (100 : ℝ) ≤ k := by exact_mod_cast hk
  have hsm_ge10 : 10 ≤ √m := by rw [Real.le_sqrt (by norm_num) hm_pos.le]; linarith
  have ha_pos : m / 2 ≤ a := by
    have hsn2 : √m * √m = m := Real.mul_self_sqrt hm_pos.le
    nlinarith
  let h : ℝ → ℝ := fun y ↦ (m / 2 - 1) * Real.log y - y / 2
  have hderiv : ∀ y > 0, HasDerivAt h ((m - 2) / (2 * y) - 1 / 2) y := fun y hy ↦ by
    refine (((hasDerivAt_log hy.ne').const_mul (m / 2 - 1)).sub
      ((hasDerivAt_id y).div_const 2)).congr_deriv ?_
    field_simp
  have h_le_mode : ∀ y > 0, h y ≤ h (m - 2) := fun y hy ↦ by
    rcases le_total y (m - 2) with hle | hge
    · have hmono : MonotoneOn h (Icc y (m - 2)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ fun z hz ↦ ?_
        · intro z hz
          exact (hderiv z (hy.trans_le hz.1)).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          exact (hderiv z (hy.trans hz.1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hz
          have hz_pos : 0 < z := hy.trans hz.1
          rw [(hderiv z hz_pos).deriv, sub_nonneg, div_le_div_iff₀ two_pos (by positivity)]
          linarith [hz.2]
      exact hmono (left_mem_Icc.2 hle) (right_mem_Icc.2 hle) hle
    · have hanti : AntitoneOn h (Icc (m - 2) y) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ fun z hz ↦ ?_
        · intro z hz
          exact (hderiv z (by linarith [hz.1])).continuousAt.continuousWithinAt
        · intro z hz
          rw [interior_Icc] at hz
          exact (hderiv z (by linarith [hz.1])).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at hz
          have hz_pos : 0 < z := by linarith [hz.1]
          rw [(hderiv z hz_pos).deriv, sub_nonpos, div_le_div_iff₀ (by positivity) two_pos]
          linarith [hz.1]
      exact hanti (left_mem_Icc.2 hge) (right_mem_Icc.2 hge) hge
  have h_ge_sub20 : ∀ y ∈ Icc a b, h (m - 2) - 20 ≤ h y := fun y hy ↦ by
    have hy_ge : m / 2 ≤ y := ha_pos.trans hy.1
    have hy_pos : 0 < y := by linarith
    rcases le_or_gt y (m - 2) with hle | hgt
    · have hlog : Real.log ((m - 2) / y) ≤ (m - 2 - y) / y := by
        have := Real.add_one_le_exp ((m - 2 - y) / y)
        have heq : (m - 2 - y) / y + 1 = (m - 2) / y := by field_simp; ring
        rw [heq] at this
        have hlg := Real.log_le_log (div_pos (by linarith) hy_pos) this
        rwa [Real.log_exp] at hlg
      have hdiff : h (m - 2) - h y ≤ 16 := by
        dsimp [h]
        have hlg_sub : Real.log (m - 2) - Real.log y = Real.log ((m - 2) / y) :=
          (Real.log_div (by linarith) hy_pos.ne').symm
        have hstep : (m / 2 - 1) * (Real.log (m - 2) - Real.log y) - ((m - 2) - y) / 2 ≤
            ((m - 2 - y) ^ 2) / (2 * y) := by
          rw [hlg_sub]
          have hm1 : (m / 2 - 1) * Real.log ((m - 2) / y) ≤ (m / 2 - 1) * ((m - 2 - y) / y) :=
            mul_le_mul_of_nonneg_left hlog (by linarith)
          have hid : (m / 2 - 1) * ((m - 2 - y) / y) - ((m - 2) - y) / 2 =
              ((m - 2 - y) ^ 2) / (2 * y) := by field_simp
          linarith
        have hgap : m - 2 - y ≤ 4 * √m := by linarith [ha.trans hy.1]
        have hsq : (m - 2 - y) ^ 2 ≤ 16 * m := by
          have := mul_self_le_mul_self (by linarith) hgap
          have hsn2 : √m * √m = m := Real.mul_self_sqrt hm_pos.le
          nlinarith
        have hdiv : (m - 2 - y) ^ 2 / (2 * y) ≤ 16 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
      linarith
    · dsimp [h]
      have hlg : Real.log (m - 2) ≤ Real.log y := Real.log_le_log (by linarith) hgt.le
      have hm_mul := mul_le_mul_of_nonneg_left hlg (by linarith : 0 ≤ m / 2 - 1)
      have hy_ub : y ≤ m := hy.2.trans hb
      linarith
  set D : ℝ := 2 ^ (m / 2) * Real.Gamma (m / 2)
  have hD_pos : 0 < D :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))
  have hpdf_eq : ∀ y > 0, TauCeti.Probability.chiSquaredPDFReal m y = Real.exp (h y) / D := by
    intro y hy
    rw [TauCeti.Probability.chiSquaredPDFReal_of_nonneg hy.le]
    dsimp [h, D]
    rw [Real.rpow_def_of_pos hy, mul_comm (Real.log y), Real.exp_sub,
      div_eq_mul_inv (Real.exp _)]
    congr 1
    rw [← Real.exp_neg]; congr 2; ring
  set M_peak : ℝ := TauCeti.Probability.chiSquaredPDFReal m (m - 2)
  have hM_pos : 0 < M_peak := by
    dsimp [M_peak]; rw [hpdf_eq (m - 2) (by linarith)]; positivity
  have hwin_lb := chiSquared_lower_window_prob_ge hk1
  have hwin_ub : (TauCeti.Probability.chiSquaredMeasure k).real
      {y | m - 144 * √m ≤ y ∧ y ≤ m} ≤ 144 * √m * M_peak := by
    have hset : {y : ℝ | m - 144 * √m ≤ y ∧ y ≤ m} = Icc (m - 144 * √m) m := rfl
    rw [hset, measureReal_def, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hm_pos,
      withDensity_apply _ measurableSet_Icc]
    have hle_const : ∀ y ∈ Icc (m - 144 * √m) m,
        TauCeti.Probability.chiSquaredPDF m y ≤ ENNReal.ofReal M_peak := by
      intro y hy
      rcases le_or_gt y 0 with hy0 | hy_pos
      · rcases hy0.eq_or_lt with rfl | hneg
        · rw [TauCeti.Probability.chiSquaredPDF_of_nonneg le_rfl,
            Real.zero_rpow (by linarith), zero_mul, zero_div]
          simp
        · rw [TauCeti.Probability.chiSquaredPDF_of_neg hneg]
          simp
      · rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
        apply ENNReal.ofReal_le_ofReal
        rw [hpdf_eq y hy_pos,
          show M_peak = Real.exp (h (m - 2)) / D from hpdf_eq (m - 2) (by linarith)]
        exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (h_le_mode y hy_pos)) hD_pos.le
    have hlint := (setLIntegral_mono' (μ := volume) measurableSet_Icc hle_const).trans_eq
      (setLIntegral_const (μ := volume) (Icc (m - 144 * √m) m) (ENNReal.ofReal M_peak))
    have hfin : ENNReal.ofReal M_peak * volume (Icc (m - 144 * √m) m) ≠ ⊤ := by
      rw [Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have htr := ENNReal.toReal_mono hfin hlint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [Real.sqrt_nonneg m])] at htr
    linarith
  have hab_lb : (b - a) * (Real.exp (-20) * M_peak) ≤
      (TauCeti.Probability.chiSquaredMeasure k).real (Icc a b) := by
    rw [measureReal_def, TauCeti.Probability.chiSquaredMeasure_eq_withDensity hm_pos,
      withDensity_apply _ measurableSet_Icc]
    have hge_const : ∀ y ∈ Icc a b,
        ENNReal.ofReal (Real.exp (-20) * M_peak) ≤ TauCeti.Probability.chiSquaredPDF m y := by
      intro y hy
      have hy_pos : 0 < y := lt_of_lt_of_le (by linarith) hy.1
      rw [TauCeti.Probability.chiSquaredPDF_eq_ofReal]
      apply ENNReal.ofReal_le_ofReal
      rw [hpdf_eq y hy_pos,
        show M_peak = Real.exp (h (m - 2)) / D from hpdf_eq (m - 2) (by linarith),
        mul_div_assoc', ← Real.exp_add, show -20 + h (m - 2) = h (m - 2) - 20 by ring]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (h_ge_sub20 y hy)) hD_pos.le
    have hlint :=
      (setLIntegral_const (μ := volume) (Icc a b)
        (ENNReal.ofReal (Real.exp (-20) * M_peak))).symm.trans_le
        (setLIntegral_mono' (μ := volume) measurableSet_Icc hge_const)
    have hfin : (∫⁻ y in Icc a b, TauCeti.Probability.chiSquaredPDF m y) ≠ ⊤ := by
      rw [← withDensity_apply _ measurableSet_Icc,
        ← TauCeti.Probability.chiSquaredMeasure_eq_withDensity hm_pos]
      have := TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hm_pos.le
      exact measure_ne_top _ _
    have htr := ENNReal.toReal_mono hfin hlint
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hab)] at htr
    linarith
  have hM_lb : (1 / (144 * 10368 * √m)) ≤ M_peak := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  calc ((b - a) / √m) * (Real.exp (-20) / (144 * 10368))
      = (b - a) * (Real.exp (-20) * (1 / (144 * 10368 * √m))) := by field_simp
    _ ≤ (b - a) * (Real.exp (-20) * M_peak) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM_lb (Real.exp_pos _).le) (sub_nonneg.2 hab)
    _ ≤ _ := hab_lb

/-! ### Haar measure on the orthogonal group $O(m)$ and subspace projection concentration -/

/-- The real orthogonal group $O(m) = \{U \in \mathbb{R}^{m \times m} : U^\top U = I_m\}$ on
`Fin m`. -/
abbrev OrthogonalGroup (m : ℕ) : Type :=
  Matrix.unitaryGroup (Fin m) ℝ

/-- Orthogonal action of $U \in O(m)$ on $\mathbb{R}^m$ as a linear isometric equivalence. -/
noncomputable def orthAct {m : ℕ} (U : OrthogonalGroup m) : Euc m ≃ₗᵢ[ℝ] Euc m :=
  LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap :=
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (U : Matrix (Fin m) (Fin m) ℝ)).toLinearMap
      norm_map' := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM
        (U : Matrix (Fin m) (Fin m) ℝ)).mp U.2 }
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
      (((U⁻¹ : OrthogonalGroup m) : Matrix (Fin m) (Fin m) ℝ))).toLinearMap
    (LinearMap.ext fun x ↦ by
      change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (U : Matrix (Fin m) (Fin m) ℝ) *
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (((U⁻¹ : OrthogonalGroup m) : Matrix (Fin m) (Fin m) ℝ))) x = x
      rw [← map_mul]
      have hmul : (U : Matrix (Fin m) (Fin m) ℝ) *
          (((U⁻¹ : OrthogonalGroup m) : Matrix (Fin m) (Fin m) ℝ)) = 1 :=
        congrArg Subtype.val (mul_inv_cancel U)
      rw [hmul, map_one]
      rfl)
    (LinearMap.ext fun x ↦ by
      change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)
          (((U⁻¹ : OrthogonalGroup m) : Matrix (Fin m) (Fin m) ℝ)) *
        Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (U : Matrix (Fin m) (Fin m) ℝ)) x = x
      rw [← map_mul]
      have hmul : (((U⁻¹ : OrthogonalGroup m) : Matrix (Fin m) (Fin m) ℝ)) *
          (U : Matrix (Fin m) (Fin m) ℝ) = 1 :=
        congrArg Subtype.val (inv_mul_cancel U)
      rw [hmul, map_one]
      rfl)

theorem orthAct_apply {m : ℕ} (U : OrthogonalGroup m) (x : Euc m) :
    orthAct U x =
      Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) (U : Matrix (Fin m) (Fin m) ℝ) x := by
  unfold orthAct
  rfl

@[simp]
theorem orthAct_one {m : ℕ} (x : Euc m) : orthAct (1 : OrthogonalGroup m) x = x := by
  simp [orthAct_apply]

theorem orthAct_mul {m : ℕ} (U V : OrthogonalGroup m) (x : Euc m) :
    orthAct (U * V) x = orthAct U (orthAct V x) := by
  simp [orthAct_apply, Submonoid.coe_mul, map_mul]

@[simp]
theorem orthAct_symm {m : ℕ} (U : OrthogonalGroup m) :
    (orthAct U).symm = orthAct U⁻¹ :=
  LinearIsometryEquiv.ext fun x ↦ by
    apply (orthAct U).injective
    rw [(orthAct U).apply_symm_apply, ← orthAct_mul, mul_inv_cancel, orthAct_one]

@[fun_prop]
theorem continuous_orthAct_uncurry (m : ℕ) :
    Continuous fun p : OrthogonalGroup m × Euc m ↦ orthAct p.1 p.2 := by
  have heq : (fun p : OrthogonalGroup m × Euc m ↦ orthAct p.1 p.2) =
      fun p ↦ WithLp.toLp 2 (fun i : Fin m ↦
        ∑ j : Fin m, (p.1 : Matrix (Fin m) (Fin m) ℝ) i j * p.2.ofLp j) := by
    funext p
    ext i
    rw [orthAct_apply, Matrix.ofLp_toEuclideanCLM]
    simp [Matrix.mulVec, dotProduct]
  rw [heq]
  have hsum : ∀ (i : Fin m) (s : Finset (Fin m)),
      Continuous fun p : OrthogonalGroup m × Euc m ↦
        ∑ j ∈ s, (p.1 : Matrix (Fin m) (Fin m) ℝ) i j * p.2.ofLp j := fun i s ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons j s hj ih =>
        simp_rw [Finset.sum_cons]
        exact (((continuous_apply j).comp ((continuous_apply i).comp
          ((continuous_induced_dom :
              Continuous fun U : OrthogonalGroup m ↦ (U : Matrix (Fin m) (Fin m) ℝ)).comp
            (continuous_fst (X := OrthogonalGroup m) (Y := Euc m))))).mul
          ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
            (continuous_snd (X := OrthogonalGroup m) (Y := Euc m))))).add ih
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hsum i Finset.univ)

theorem measurePreserving_orthAct_gaussian {m : ℕ} (U : OrthogonalGroup m) :
    MeasurePreserving (orthAct U) (gaussianMeasure m) (gaussianMeasure m) :=
  ⟨(orthAct U).continuous.measurable, stdGaussian_map (orthAct U)⟩

/-- Positive-compact universal carrier of the compact orthogonal group $O(m)$. -/
@[expose]
def orthogonalUnivCompacts (m : ℕ) : TopologicalSpace.PositiveCompacts (OrthogonalGroup m) where
  carrier := univ
  isCompact' := isCompact_univ
  interior_nonempty' := by rw [interior_univ]; exact univ_nonempty

/-- Normalized Haar probability measure on the compact orthogonal group $O(m)$. -/
@[expose]
noncomputable def haarOrthogonal (m : ℕ) : Measure (OrthogonalGroup m) :=
  Measure.haarMeasure (orthogonalUnivCompacts m)

instance isHaarMeasure_haarOrthogonal (m : ℕ) :
    Measure.IsHaarMeasure (haarOrthogonal m) :=
  Measure.isHaarMeasure_haarMeasure (orthogonalUnivCompacts m)

instance isProbabilityMeasure_haarOrthogonal (m : ℕ) :
    IsProbabilityMeasure (haarOrthogonal m) where
  measure_univ := Measure.haarMeasure_self (K₀ := orthogonalUnivCompacts m)

instance isMulRightInvariant_haarOrthogonal (m : ℕ) :
    Measure.IsMulRightInvariant (haarOrthogonal m) :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarOrthogonal m)

instance isInvInvariant_haarOrthogonal (m : ℕ) :
    Measure.IsInvInvariant (haarOrthogonal m) :=
  Measure.isInvInvariant_of_isHaarMeasure_of_isFiniteMeasure (haarOrthogonal m)

/-- Every linear isometric equivalence of $\mathbb{R}^m$ is realized as `orthAct U` for some
$U \in O(m)$. -/
theorem exists_orthAct_eq {m : ℕ} (L : Euc m ≃ₗᵢ[ℝ] Euc m) :
    ∃ U : OrthogonalGroup m, orthAct U = L := by
  let M : Matrix (Fin m) (Fin m) ℝ :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).symm L.toContinuousLinearMap
  have hM_apply : Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ) M = L.toContinuousLinearMap :=
    (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℝ)).apply_symm_apply L.toContinuousLinearMap
  have hM_mem : M ∈ Matrix.unitaryGroup (Fin m) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM, hM_apply]
    exact L.norm_map
  refine ⟨⟨M, hM_mem⟩, LinearIsometryEquiv.ext fun x ↦ ?_⟩
  rw [orthAct_apply, hM_apply]
  rfl

/-- $O(m)$ acts transitively on the unit sphere $\mathbb{S}^{m-1}$. -/
theorem exists_orthAct_unit_eq {m : ℕ} (hm : 1 ≤ m) (u w : sphere (0 : Euc m) 1) :
    ∃ U : OrthogonalGroup m, orthAct U (u : Euc m) = (w : Euc m) := by
  have hfin : Module.finrank ℝ (Euc m) = m := finrank_euclideanSpace_fin
  let i0 : Fin (Module.finrank ℝ (Euc m)) := ⟨0, by omega⟩
  obtain ⟨fu, hfu⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (u : Euc m) i0
  obtain ⟨fw, hfw⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval (w : Euc m) i0
  let e : Euc (Module.finrank ℝ (Euc m)) := EuclideanSpace.single i0 1
  have hfu_eq : fu (u : Euc m) = e := by
    apply ext_inner_right ℝ
    intro y
    rw [← fu.apply_symm_apply y, fu.inner_map_map, fu.apply_symm_apply, hfu (fu.symm y),
      fu.apply_symm_apply, norm_eq_of_mem_sphere u, one_mul, EuclideanSpace.inner_single_left]
    simp
  have hfw_eq : fw (w : Euc m) = e := by
    apply ext_inner_right ℝ
    intro y
    rw [← fw.apply_symm_apply y, fw.inner_map_map, fw.apply_symm_apply, hfw (fw.symm y),
      fw.apply_symm_apply, norm_eq_of_mem_sphere w, one_mul, EuclideanSpace.inner_single_left]
    simp
  obtain ⟨U, hU⟩ := exists_orthAct_eq (fu.trans fw.symm)
  refine ⟨U, ?_⟩
  rw [hU]
  simp [hfu_eq, ← hfw_eq]

/-- Pushing any unit vector $v \in \mathbb{S}^{m-1}$ ($m \ge 1$) forward by the Haar probability
measure on $O(m)$ yields the uniform probability measure on $\mathbb{S}^{m-1}$. -/
theorem haarOrthogonal_map_unit {m : ℕ} (hm : 1 ≤ m) (v : sphere (0 : Euc m) 1) :
    (haarOrthogonal m).map
      (fun U : OrthogonalGroup m ↦
        (⟨orthAct U (v : Euc m),
          by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map,
               norm_eq_of_mem_sphere v]⟩ :
          sphere (0 : Euc m) 1)) =
      TauCeti.Probability.uniformSphereMeasure (Euc m) := by
  let act : OrthogonalGroup m → sphere (0 : Euc m) 1 → sphere (0 : Euc m) 1 :=
    fun U u ↦ ⟨orthAct U (u : Euc m),
      by rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere u]⟩
  have hact_cont : Continuous fun p : OrthogonalGroup m × sphere (0 : Euc m) 1 ↦ act p.1 p.2 :=
    Continuous.subtype_mk
      ((continuous_orthAct_uncurry m).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) _
  have hact_m : Measurable fun U : OrthogonalGroup m ↦ act U v :=
    (hact_cont.comp (continuous_id.prodMk continuous_const)).measurable
  set σ := TauCeti.Probability.uniformSphereMeasure (Euc m)
  have : Nontrivial (Euc m) := ⟨⟨v, 0, ne_zero_of_mem_sphere one_ne_zero v⟩⟩
  ext S hS
  rw [Measure.map_apply hact_m hS]
  let E : Set (OrthogonalGroup m × sphere (0 : Euc m) 1) := {p | act p.1 p.2 ∈ S}
  have hEm : MeasurableSet E := hS.preimage hact_cont.measurable
  have hprod1 : ((haarOrthogonal m).prod σ) E = σ S := by
    rw [Measure.prod_apply hEm]
    have hinner : ∀ U : OrthogonalGroup m, σ {w | act U w ∈ S} = σ S := fun U ↦ by
      have hm_act : Measurable (act U) :=
        Continuous.measurable (Continuous.subtype_mk
          ((orthAct U).continuous.comp continuous_subtype_val) _)
      change σ (act U ⁻¹' S) = σ S
      rw [← Measure.map_apply hm_act hS]
      have heq_sub : act U = Subtype.map (orthAct U) (fun x hx ↦ by
          rw [mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; simpa using hx) := rfl
      rw [heq_sub]
      exact Measure.ext_iff.1 (orthAct U).map_uniformSphereMeasure S hS
    rw [lintegral_congr (show ∀ U, σ (Prod.mk U ⁻¹' E) = σ S from hinner),
      lintegral_const, measure_univ, mul_one]
  have hprod2 : ((haarOrthogonal m).prod σ) E =
      (haarOrthogonal m) ((fun U ↦ act U v) ⁻¹' S) := by
    rw [Measure.prod_apply_symm hEm]
    have hinner : ∀ w : sphere (0 : Euc m) 1,
        (haarOrthogonal m) {U | act U w ∈ S} =
          (haarOrthogonal m) ((fun U ↦ act U v) ⁻¹' S) := fun w ↦ by
      obtain ⟨R, hR⟩ := exists_orthAct_unit_eq hm v w
      have hmul_act : ∀ U : OrthogonalGroup m, act U w = act (U * R) v := fun U ↦
        Subtype.ext (by simp [act, ← hR, orthAct_mul])
      simp_rw [hmul_act]
      have hpre : {U : OrthogonalGroup m | act (U * R) v ∈ S} =
          (· * R) ⁻¹' ((fun U ↦ act U v) ⁻¹' S) := rfl
      rw [hpre, ← Measure.map_apply (measurable_mul_const R) (hS.preimage hact_m),
        map_mul_right_eq_self (haarOrthogonal m) R]
    rw [lintegral_congr
      (show ∀ w, (haarOrthogonal m) ((fun U ↦ (U, w)) ⁻¹' E) =
        (haarOrthogonal m) ((fun U ↦ act U v) ⁻¹' S) from hinner),
      lintegral_const, measure_univ, mul_one]
  exact hprod2.symm.trans hprod1

/-- **Subspace projection concentration under Haar-random orthogonal transformations**:
for $1 \le k \le m$, any vector $z \in \mathbb{R}^m$, and any $t > 0$,
under $U \sim \mathrm{haarOrthogonal}(m)$ the squared norm of the projection onto the first $k$
coordinates concentrates around $\frac{k}{m} \|z\|^2$. -/
theorem haarOrthogonal_proj_concentration {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (z : Euc m)
    {t : ℝ} (ht : 0 < t) :
    (haarOrthogonal m).real
      {U : OrthogonalGroup m |
        ‖projFirst hkm (orthAct U z)‖ ^ 2 <
          (((k : ℝ) - 2 * √((k : ℝ) * t)) /
            ((m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t)) * ‖z‖ ^ 2} ≤
      2 * Real.exp (-t) := by
  have hm : 1 ≤ m := hk.trans hkm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rcases eq_or_ne z 0 with rfl | hz
  · have hemp : {U : OrthogonalGroup m |
        ‖projFirst hkm (orthAct U (0 : Euc m))‖ ^ 2 <
          (((k : ℝ) - 2 * √((k : ℝ) * t)) /
            ((m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t)) * ‖(0 : Euc m)‖ ^ 2} = ∅ := by
      ext U
      simp
    rw [hemp, measureReal_empty]
    positivity
  have hnz : 0 < ‖z‖ := norm_pos_iff.2 hz
  let v : sphere (0 : Euc m) 1 := ⟨‖z‖⁻¹ • z, by simp [norm_smul, hnz.ne']⟩
  have hz_eq : z = ‖z‖ • (v : Euc m) := by simp [v, smul_smul, mul_inv_cancel₀ hnz.ne']
  set r_ratio : ℝ :=
    ((k : ℝ) - 2 * √((k : ℝ) * t)) / ((m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t)
  let S_sph : Set (sphere (0 : Euc m) 1) :=
    {u | ‖projFirst hkm (u : Euc m)‖ ^ 2 < r_ratio}
  have hSm : MeasurableSet S_sph := measurableSet_lt (by fun_prop) measurable_const
  have hred1 : (haarOrthogonal m).real
      {U : OrthogonalGroup m | ‖projFirst hkm (orthAct U z)‖ ^ 2 < r_ratio * ‖z‖ ^ 2} =
      (TauCeti.Probability.uniformSphereMeasure (Euc m)).real S_sph := by
    rw [← haarOrthogonal_map_unit hm v, map_measureReal_apply (by fun_prop) hSm]
    congr 1
    ext U
    simp only [mem_ofPred_eq, Set.mem_preimage, S_sph]
    have heq_norm : ‖projFirst hkm (orthAct U z)‖ ^ 2 =
        ‖projFirst hkm (orthAct U (v : Euc m))‖ ^ 2 * ‖z‖ ^ 2 := by
      conv_lhs =>
        rw [hz_eq, map_smul]
        change ‖projFirstLM hkm (‖z‖ • orthAct U (v : Euc m))‖ ^ 2
        rw [map_smul, norm_smul, Real.norm_of_nonneg hnz.le, mul_pow, mul_comm (‖z‖ ^ 2)]
      rfl
    rw [heq_norm]
    exact mul_lt_mul_iff_left₀ (sq_pos_of_pos hnz)
  rw [hred1, ← TauCeti.Probability.stdGaussian_map_sphereDirection v,
    map_measureReal_apply (TauCeti.measurable_sphereDirection v) hSm]
  have hae_ne : ∀ᵐ x ∂stdGaussian (Euc m), x ≠ 0 := by
    let i0 : Fin m := ⟨0, hm⟩
    have hmp := measurePreserving_toLp_pi_gaussianReal (Fin m)
    have hnull : (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) {y | y i0 = 0} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
      change (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1) (Function.eval i0 ⁻¹' {0}) = 0
      rw [(measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i0).measure_preimage
        (measurableSet_singleton 0).nullMeasurableSet]
      exact measure_singleton 0
    rw [ae_iff]
    have hzero : stdGaussian (Euc m) {0} = 0 := by
      rw [← hmp.map_eq, Measure.map_apply hmp.measurable (measurableSet_singleton 0)]
      refine measure_mono_null (fun y hy ↦ ?_) hnull
      have hy0 : WithLp.toLp 2 y = 0 := hy
      exact congrFun (congrArg WithLp.ofLp hy0) i0
    simpa using hzero
  let E1 : Set (Euc m) := {x | ‖projFirst hkm x‖ ^ 2 - (k : ℝ) ≤ -2 * √((k : ℝ) * t)}
  let E2 : Set (Euc m) := {x | 2 * √((m : ℝ) * t) + 2 * t ≤ ‖x‖ ^ 2 - (m : ℝ)}
  have hE1m : MeasurableSet E1 := measurableSet_le (by fun_prop) measurable_const
  have hE2m : MeasurableSet E2 := measurableSet_le measurable_const (by fun_prop)
  have hsub : (TauCeti.sphereDirection v ⁻¹' S_sph) \ {0} ⊆ E1 ∪ E2 := fun x ⟨hxS, hx0⟩ ↦ by
    have hx_ne : x ≠ 0 := hx0
    have hnx_pos : 0 < ‖x‖ ^ 2 := sq_pos_iff.2 (norm_ne_zero_iff.2 hx_ne)
    have hdir : ‖projFirst hkm (TauCeti.sphereDirection v x : Euc m)‖ ^ 2 =
        ‖projFirst hkm x‖ ^ 2 / ‖x‖ ^ 2 := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero v hx_ne]
      have hnx : ‖projFirst hkm x‖ = ‖x‖ * ‖projFirst hkm (NormedSpace.normalize x)‖ := by
        conv_lhs => rw [← NormedSpace.norm_smul_normalize x]
        change ‖projFirstLM hkm (‖x‖ • NormedSpace.normalize x)‖ = _
        rw [map_smul, norm_smul, Real.norm_of_nonneg (norm_nonneg x)]
        rfl
      rw [hnx, mul_pow, mul_div_cancel_left₀ _ hnx_pos.ne']
    change ‖projFirst hkm (TauCeti.sphereDirection v x : Euc m)‖ ^ 2 < r_ratio at hxS
    rw [hdir, div_lt_iff₀ hnx_pos] at hxS
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have h1 : (k : ℝ) - 2 * √((k : ℝ) * t) < ‖projFirst hkm x‖ ^ 2 := by
      dsimp [E1] at hnot
      linarith [hnot.1]
    have h2 : ‖x‖ ^ 2 < (m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t := by
      dsimp [E2] at hnot
      linarith [hnot.2]
    rcases le_or_gt r_ratio 0 with hr_le | hr_pos
    · have : 0 ≤ ‖projFirst hkm x‖ ^ 2 := sq_nonneg _
      nlinarith
    · have hden_pos : 0 < (m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t := by positivity
      have hk_pos : 0 < (k : ℝ) - 2 * √((k : ℝ) * t) :=
        (div_pos_iff_of_pos_right hden_pos).1 hr_pos
      have hmul : r_ratio * ‖x‖ ^ 2 < r_ratio * ((m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t) :=
        mul_lt_mul_of_pos_left h2 hr_pos
      have hrc : r_ratio * ((m : ℝ) + 2 * √((m : ℝ) * t) + 2 * t) =
          (k : ℝ) - 2 * √((k : ℝ) * t) := div_mul_cancel₀ _ hden_pos.ne'
      linarith
  have hdiff_eq : (stdGaussian (Euc m)).real (TauCeti.sphereDirection v ⁻¹' S_sph) =
      (stdGaussian (Euc m)).real ((TauCeti.sphereDirection v ⁻¹' S_sph) \ {0}) := by
    refine measureReal_congr (Filter.eventuallyEqSet_iff.2 (hae_ne.mono fun x hx ↦ ?_))
    simp [hx]
  have hb1 : (stdGaussian (Euc m)).real E1 ≤ Real.exp (-t) := by
    have hlaw1 : (stdGaussian (Euc m)).map (fun x ↦ ‖projFirst hkm x‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure k := by
      have hcomp : (fun x : Euc m ↦ ‖projFirst hkm x‖ ^ 2) =
          (fun y : Euc k ↦ ‖y‖ ^ 2) ∘ projFirst hkm := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), ← gaussianMeasure_eq_stdGaussian,
        (measurePreserving_projFirst hkm).map_eq, gaussianMeasure_eq_stdGaussian,
        TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]
    have hpre1 : E1 = (fun x : Euc m ↦ ‖projFirst hkm x‖ ^ 2) ⁻¹'
        {y : ℝ | y - (k : ℝ) ≤ -2 * √((k : ℝ) * t)} := rfl
    rw [hpre1, ← map_measureReal_apply (by fun_prop)
      (measurableSet_le (by fun_prop) measurable_const), hlaw1]
    exact chiSquared_lower_tail hk ht
  have hb2 : (stdGaussian (Euc m)).real E2 ≤ Real.exp (-t) := by
    have hlaw2 : (stdGaussian (Euc m)).map (fun x ↦ ‖x‖ ^ 2) =
        TauCeti.Probability.chiSquaredMeasure m := by
      rw [TauCeti.Probability.stdGaussian_map_norm_sq, finrank_euclideanSpace_fin]
    have hpre2 : E2 = (fun x : Euc m ↦ ‖x‖ ^ 2) ⁻¹'
        {y : ℝ | 2 * √((m : ℝ) * t) + 2 * t ≤ y - (m : ℝ)} := rfl
    rw [hpre2, ← map_measureReal_apply (by fun_prop)
      (measurableSet_le measurable_const (by fun_prop)), hlaw2]
    exact chiSquared_upper_tail hm ht
  rw [hdiff_eq]
  calc (stdGaussian (Euc m)).real ((TauCeti.sphereDirection v ⁻¹' S_sph) \ {0})
      ≤ (stdGaussian (Euc m)).real (E1 ∪ E2) := measureReal_mono hsub
    _ ≤ (stdGaussian (Euc m)).real E1 + (stdGaussian (Euc m)).real E2 :=
        measureReal_union_le E1 E2
    _ ≤ Real.exp (-t) + Real.exp (-t) := add_le_add hb1 hb2
    _ = 2 * Real.exp (-t) := by ring

end Papers.arxiv_2410_17958
