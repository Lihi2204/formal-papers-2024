module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinzi Zhang, Ashok Cutkosky, "Random
   Scaling and Momentum for Non-smooth Non-convex Optimization", arXiv:2405.09742 (v1),
   https://arxiv.org/abs/2405.09742. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2405_09742.Defs

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exponential Scaling Identity and Variance Regularization (`Lemma \ref{lem:exp-scaling}`,
`Proposition \ref{prop:variance-regularizer}`, `Proposition \ref{prop:tech-lam-t:N}`, and
`Lemma \ref{lem:variance-regularizer}`)

This module formalizes Section 3's two core analytic building blocks for Exponentiated O2NC:
1. **Exponential random scaling (`Lemma \ref{lem:exp-scaling}`)**: for `s ~ Exp(λ)` (`λ > 0`) and
   any differentiable `G`-Lipschitz objective `F`,
   `𝔼_s[F(x + s • Δ) - F(x)] = (∫ s, ⟪gradient F (x + s • Δ), Δ⟫_ℝ ∂expMeasure λ) / λ`.
2. **Variance regularization (`Proposition \ref{prop:variance-regularizer}`,
   `Proposition \ref{prop:tech-lam-t:N}`, and `Lemma \ref{lem:variance-regularizer}`)**:
   the variance coefficients `λ_{n,t}`, the column-sum bound
   `∑_{n=t}^{N-1} λ_{n,t} ≤ 12 / (1 - β)^2`, and the single-step and cumulative expected
   variance bounds under i.i.d. `Exp(1)` scalings.

## Main declarations

- `integral_expMeasure_eq_setIntegral_Ioi`: density integral representation for `expMeasure`.
- `integral_expMeasure_one_sq`: second moment `𝔼_{s ~ Exp(1)}[s ^ 2] = 2`.
- `integral_expMeasure_sub_eq_div`: exponential scaling identity (`Lemma \ref{lem:exp-scaling}`).
- `expO2NCVarianceCoeff`: variance coefficient `λ_{n,t}` from `\eqref{eq:def-lambda}`.
- `expO2NCVarianceCoeff_le`: closed-form upper bound
  `expO2NCVarianceCoeff β n t ≤ 4 * ((n - t : ℕ) : ℝ) * β ^ (n - t) / (1 - β ^ (n + 1))`.
- `sum_expO2NCVarianceCoeff_le`: column-sum bound `∑ n ∈ Ico t N, λ_{n,t} ≤ 12 / (1 - β)^2`
  (`Proposition \ref{prop:tech-lam-t:N}`).
- `expO2NCOutputDist_variance_le_pointwise`: deterministic trajectory inequality underlying
  `Proposition \ref{prop:variance-regularizer}`.
- `expO2NCOutputDist_variance_le`: single-step expected variance bound under `Exp(1)` scalings
  (`Proposition \ref{prop:variance-regularizer}`).
- `sum_expO2NCOutputDist_variance_le`: cumulative expected variance bound
  (`Lemma \ref{lem:variance-regularizer}`).

## Source correspondence

- `o2nc.tex`: `\label{lem:exp-scaling}`, `\label{lem:variance-regularizer}`.
- `appendix/design_proof.tex`: `\label{prop:variance-regularizer}`, `\label{eq:def-lambda}`,
  `\label{prop:tech-lam-t:N}`, and proofs of `lem:variance-regularizer` and `lem:exp-scaling`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2405_09742

/-! ### Exponential density integration and `Lemma \ref{lem:exp-scaling}` -/

section ExpScaling

/-- Integral of any real-valued function under `ProbabilityTheory.expMeasure lam` (`lam > 0`) as a
Lebesgue integral on `Ioi 0` against `s ↦ lam * Real.exp (-lam * s)`. -/
theorem integral_expMeasure_eq_setIntegral_Ioi {lam : ℝ} (hlam : 0 < lam) (h : ℝ → ℝ) :
    ∫ s : ℝ, h s ∂(ProbabilityTheory.expMeasure lam) =
      ∫ s in Ioi (0 : ℝ), (lam * Real.exp (-lam * s)) * h s := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have hpdf : ProbabilityTheory.expMeasure lam =
      volume.withDensity (fun s ↦ ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal lam s)) :=
    rfl
  rw [hpdf, integral_withDensity_eq_integral_toReal_smul
    (ProbabilityTheory.measurable_exponentialPDFReal lam).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpoint : (fun s : ℝ ↦
      (ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal lam s)).toReal • h s) =
      (Ici (0 : ℝ)).indicator (fun s : ℝ ↦ (lam * Real.exp (-lam * s)) * h s) := by
    ext s
    by_cases hs : 0 ≤ s
    · have hnn : 0 ≤ lam * Real.exp (-(lam * s)) := by positivity
      have heval : ProbabilityTheory.exponentialPDF lam s =
          ENNReal.ofReal (lam * Real.exp (-(lam * s))) :=
        ProbabilityTheory.exponentialPDF_of_nonneg hs
      change (ProbabilityTheory.exponentialPDF lam s).toReal • h s = _
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), heval,
        ENNReal.toReal_ofReal hnn, smul_eq_mul, neg_mul]
    · have hlt : s < 0 := lt_of_not_ge hs
      have heval : ProbabilityTheory.exponentialPDF lam s = 0 :=
        ProbabilityTheory.exponentialPDF_of_neg hlt
      change (ProbabilityTheory.exponentialPDF lam s).toReal • h s = _
      rw [Set.indicator_of_notMem (fun hmem : s ∈ Ici 0 ↦ hs hmem),
        heval, ENNReal.toReal_zero, zero_smul]
  rw [hpoint, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

/-- Integrability characterization for bounded measurable functions under `expMeasure lam`. -/
theorem integrable_expMeasure_of_bound {lam C : ℝ} (hlam : 0 < lam) {h : ℝ → ℝ}
    (hmeas : Measurable h) (hbd : ∀ s : ℝ, 0 ≤ s → |h s| ≤ C) :
    Integrable h (ProbabilityTheory.expMeasure lam) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  refine (integrable_const C).mono' hmeas.aestronglyMeasurable ?_
  have hpdf : ProbabilityTheory.expMeasure lam =
      volume.withDensity (fun s ↦ ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal lam s)) :=
    rfl
  rw [hpdf, ae_withDensity_iff (ProbabilityTheory.measurable_exponentialPDFReal lam).ennreal_ofReal]
  refine Eventually.of_forall fun s hs ↦ ?_
  have hs_nn : 0 ≤ s := by
    by_contra hneg
    have hlt : s < 0 := lt_of_not_ge hneg
    exact hs (ProbabilityTheory.exponentialPDF_of_neg hlt)
  simpa [Real.norm_eq_abs] using hbd s hs_nn

/-- Integrability of `s ↦ s ^ 2` under `expMeasure 1`. -/
theorem integrable_sq_expMeasure_one :
    Integrable (fun s : ℝ ↦ s ^ 2) (ProbabilityTheory.expMeasure 1) := by
  have hpdf : ProbabilityTheory.expMeasure 1 =
      volume.withDensity (fun s ↦ ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal 1 s)) :=
    rfl
  rw [hpdf, integrable_withDensity_iff_integrable_smul'
    (ProbabilityTheory.measurable_exponentialPDFReal 1).ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpoint : (fun s : ℝ ↦
      (ENNReal.ofReal (ProbabilityTheory.exponentialPDFReal 1 s)).toReal • s ^ 2) =
      (Ici (0 : ℝ)).indicator (fun s : ℝ ↦ Real.exp (-s) * s ^ ((3 : ℝ) - 1)) := by
    ext s
    by_cases hs : 0 ≤ s
    · have heval : ProbabilityTheory.exponentialPDF 1 s =
          ENNReal.ofReal (1 * Real.exp (-(1 * s))) :=
        ProbabilityTheory.exponentialPDF_of_nonneg hs
      change (ProbabilityTheory.exponentialPDF 1 s).toReal • s ^ 2 = _
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr hs), heval,
        ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
      simp [one_mul]
    · have heval : ProbabilityTheory.exponentialPDF 1 s = 0 :=
        ProbabilityTheory.exponentialPDF_of_neg (lt_of_not_ge hs)
      change (ProbabilityTheory.exponentialPDF 1 s).toReal • s ^ 2 = _
      rw [Set.indicator_of_notMem (fun hmem : s ∈ Ici 0 ↦ hs hmem),
        heval, ENNReal.toReal_zero, zero_smul]
  rw [hpoint, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact Real.GammaIntegral_convergent (s := 3) (by norm_num)

/-- Second moment of `Exp(1)`: `∫ s, s ^ 2 ∂(expMeasure 1) = 2`. -/
theorem integral_expMeasure_one_sq :
    ∫ s : ℝ, s ^ 2 ∂(ProbabilityTheory.expMeasure 1) = 2 := by
  rw [integral_expMeasure_eq_setIntegral_Ioi zero_lt_one]
  have hcongr : EqOn (fun s : ℝ ↦ (1 * Real.exp (-1 * s)) * s ^ 2)
      (fun s : ℝ ↦ s ^ ((3 : ℝ) - 1) * Real.exp (-(1 * s))) (Ioi 0) := by
    intro s _
    dsimp only
    rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
    simp only [one_mul, neg_one_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := 1) (by norm_num) zero_lt_one]
  have hgamma3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [hgamma3]; norm_num

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3.1 (`\label{lem:exp-scaling}`):**
If `s ~ Exp(λ)` (`λ > 0`) and `F : E → ℝ` is differentiable and `G`-Lipschitz, then
`∫ s, (F (x + s • Δ) - F x) ∂(ProbabilityTheory.expMeasure λ) =
  (∫ s, ⟪gradient F (x + s • Δ), Δ⟫_ℝ ∂(ProbabilityTheory.expMeasure λ)) / λ`. -/
theorem integral_expMeasure_sub_eq_div [CompleteSpace E]
    {G lam : ℝ} {F : E → ℝ} (hF : Differentiable ℝ F) (hG : IsLipschitzObjective G F)
    (hlam : 0 < lam) (x Δ : E) :
    ∫ s : ℝ, (F (x + s • Δ) - F x) ∂(ProbabilityTheory.expMeasure lam) =
      (∫ s : ℝ, ⟪gradient F (x + s • Δ), Δ⟫_ℝ ∂(ProbabilityTheory.expMeasure lam)) / lam := by
  let g : ℝ → ℝ := fun t ↦ ⟪gradient F (x + t • Δ), Δ⟫_ℝ
  let φ : ℝ → ℝ := fun t ↦ F (x + t • Δ)
  have hderiv : ∀ t : ℝ, HasDerivAt φ (g t) t := fun t ↦ by
    have hfd : HasFDerivAt F (innerSL ℝ (gradient F (x + t • Δ))) (x + t • Δ) := by
      have h0 := (hF (x + t • Δ)).hasGradientAt.hasFDerivAt
      have heq : InnerProductSpace.toDual ℝ E (gradient F (x + t • Δ)) =
          innerSL ℝ (gradient F (x + t • Δ)) := by
        ext y
        simp [innerSL_apply_apply]
      rwa [heq] at h0
    have hline : HasDerivAt (fun u : ℝ ↦ x + u • Δ) Δ t := by
      simpa using ((hasDerivAt_id t).smul_const Δ).const_add x
    simpa [φ, g, Function.comp_def] using hfd.comp_hasDerivAt t hline
  have hg_meas : Measurable g := by
    have hdeq : g = deriv φ := funext fun t ↦ (hderiv t).deriv.symm
    rw [hdeq]
    exact measurable_deriv φ
  have hg_bd : ∀ t : ℝ, |g t| ≤ G * ‖Δ‖ := fun t ↦ by
    calc |⟪gradient F (x + t • Δ), Δ⟫_ℝ|
        ≤ ‖gradient F (x + t • Δ)‖ * ‖Δ‖ := abs_real_inner_le_norm _ _
      _ ≤ G * ‖Δ‖ := mul_le_mul_of_nonneg_right (hG.norm_gradient_le hF _) (norm_nonneg _)
  rw [integral_expMeasure_eq_setIntegral_Ioi hlam,
    integral_expMeasure_eq_setIntegral_Ioi hlam]
  have hftc_pos : ∀ s > (0 : ℝ), F (x + s • Δ) - F x = ∫ t in Ioc 0 s, g t := by
    intro s hs
    have hint : IntervalIntegrable g volume 0 s :=
      (intervalIntegrable_const (c := G * ‖Δ‖)).mono_fun' hg_meas.aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hg_bd t)
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint
    rw [intervalIntegral.integral_of_le hs.le] at h1
    simpa [φ] using h1.symm
  let μIoi : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 ≤ p.1 then (lam * Real.exp (-lam * p.1)) * g p.2 else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_le measurable_snd measurable_fst) ?_ measurable_const
    exact ((measurable_const.mul ((measurable_const.mul measurable_fst).exp)).mul
      (hg_meas.comp measurable_snd))
  have hs_exp_int : Integrable
      (fun s : ℝ ↦ s * (lam * Real.exp (-lam * s) * (G * ‖Δ‖))) μIoi := by
    have hgamma2 : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-u) * u ^ ((2 : ℝ) - 1)) (Ioi (lam * 0)) := by
      rw [mul_zero]
      exact Real.GammaIntegral_convergent (s := 2) (by norm_num)
    have hscaled : IntegrableOn (fun s : ℝ ↦ Real.exp (-(lam * s)) * (lam * s) ^ ((2 : ℝ) - 1))
        (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-u) * u ^ ((2 : ℝ) - 1)) 0 hlam).mpr hgamma2
    have hmul : IntegrableOn
        (fun s : ℝ ↦ (G * ‖Δ‖) * (Real.exp (-(lam * s)) * (lam * s) ^ ((2 : ℝ) - 1))) (Ioi 0) :=
      hscaled.const_mul (G * ‖Δ‖)
    refine hmul.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, neg_mul]
    ring
  have hK_int : Integrable K (μIoi.prod μIoi) := by
    rw [integrable_prod_iff hK_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · have hsupp : EqOn (fun t : ℝ ↦ K (s, t))
          ((Iic s).indicator fun t : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) (Ioi 0) :=
        fun t _ ↦ by
          dsimp only [K]
          by_cases hts : t ≤ s
          · simp [Set.mem_Iic, hts]
          · simp [Set.mem_Iic, hts]
      rw [Integrable,
        aestronglyMeasurable_congr (ae_restrict_of_forall_mem measurableSet_Ioi hsupp)]
      refine ⟨(((measurable_const.mul hg_meas).indicator measurableSet_Iic).aestronglyMeasurable),
        ?_⟩
      by_cases hs : 0 < s
      · have hsub : (Ioc 0 s : Set ℝ) = Iic s ∩ Ioi 0 := Set.inter_comm (Ioi 0) (Iic s)
        have hdom_t : Integrable ((Iic s).indicator fun _ : ℝ ↦
            |lam * Real.exp (-lam * s)| * (G * ‖Δ‖)) μIoi := by
          rw [integrable_indicator_iff measurableSet_Iic]
          change IntegrableOn (fun _ : ℝ ↦ |lam * Real.exp (-lam * s)| * (G * ‖Δ‖))
            (Iic s) (volume.restrict (Ioi 0))
          rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic, ← hsub]
          exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hint_ind : Integrable
            ((Iic s).indicator fun t : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) μIoi := by
          refine hdom_t.mono'
            (((measurable_const.mul hg_meas).indicator measurableSet_Iic).aestronglyMeasurable) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          by_cases hts : t ≤ s
          · simp only [Set.mem_Iic, hts, Set.indicator_of_mem, Real.norm_eq_abs, abs_mul]
            have habs_nn : 0 ≤ |lam| * |Real.exp (-lam * s)| := by positivity
            exact mul_le_mul_of_nonneg_left (hg_bd t) habs_nn
          · simp [Set.mem_Iic, hts]
        exact hint_ind.hasFiniteIntegral
      · have hempty : ∀ᵐ t ∂μIoi,
            ((Iic s).indicator fun t : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) t = 0 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hgt : s < t := lt_of_le_of_lt (le_of_not_gt hs) ht
          simp [Set.mem_Iic, not_le_of_gt hgt]
        exact ((integrable_zero ℝ ℝ μIoi).congr (hempty.mono fun _ h ↦ h.symm)).hasFiniteIntegral
    · refine hs_exp_int.mono' ?_ ?_
      · exact hK_meas.norm.aestronglyMeasurable.integral_prod_right'
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        have hs_pos : 0 < s := hs
        have hlam_exp_nn : 0 ≤ lam * Real.exp (-lam * s) := by positivity
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        have hle_ind : ∀ t ∈ Ioi (0 : ℝ),
            ‖K (s, t)‖ ≤ (Iic s).indicator (fun _ ↦ (lam * Real.exp (-lam * s)) * (G * ‖Δ‖)) t := by
          intro t _
          dsimp only [K]
          by_cases hts : t ≤ s
          · simp only [hts, ↓reduceIte, Set.mem_Iic, Set.indicator_of_mem, Real.norm_eq_abs,
              abs_mul, abs_of_nonneg hlam_exp_nn]
            exact mul_le_mul_of_nonneg_left (hg_bd t) hlam_exp_nn
          · simp [Set.mem_Iic, hts]
        have hind_int : Integrable
            ((Iic s).indicator fun _ : ℝ ↦ (lam * Real.exp (-lam * s)) * (G * ‖Δ‖)) μIoi := by
          rw [integrable_indicator_iff measurableSet_Iic]
          change IntegrableOn (fun _ : ℝ ↦ (lam * Real.exp (-lam * s)) * (G * ‖Δ‖))
            (Iic s) (volume.restrict (Ioi 0))
          rw [IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
          exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have h1 : ∫ t, ‖K (s, t)‖ ∂μIoi ≤
            ∫ t, (Iic s).indicator (fun _ ↦ (lam * Real.exp (-lam * s)) * (G * ‖Δ‖)) t ∂μIoi := by
          refine setIntegral_mono_on ?_ hind_int measurableSet_Ioi hle_ind
          refine hind_int.mono'
            (hK_meas.comp (measurable_const.prodMk measurable_id)).norm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hle_ind t ht
        have h2 : ∫ t, (Iic s).indicator
            (fun _ ↦ (lam * Real.exp (-lam * s)) * (G * ‖Δ‖)) t ∂μIoi =
            s * (lam * Real.exp (-lam * s) * (G * ‖Δ‖)) := by
          rw [integral_indicator measurableSet_Iic]
          change ∫ t in Iic s, (lam * Real.exp (-lam * s)) * (G * ‖Δ‖)
            ∂(volume.restrict (Ioi 0)) = _
          rw [Measure.restrict_restrict measurableSet_Iic, Set.inter_comm]
          change ∫ _t in Ioc (0 : ℝ) s, (lam * Real.exp (-lam * s)) * (G * ‖Δ‖) = _
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal hs_pos.le]
        exact h1.trans_eq h2
  have hlhs : ∫ s, (∫ t, K (s, t) ∂μIoi) ∂μIoi =
      ∫ s in Ioi (0 : ℝ), (lam * Real.exp (-lam * s)) * (F (x + s • Δ) - F x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    rw [hftc_pos s hs_pos]
    have hcongr_t : EqOn (fun t : ℝ ↦ K (s, t))
        ((Iic s).indicator fun t : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) (Ioi 0) :=
      fun t _ ↦ by
        dsimp only [K]
        by_cases hts : t ≤ s
        · simp [Set.mem_Iic, hts]
        · simp [Set.mem_Iic, hts]
    change ∫ t in Ioi (0 : ℝ), K (s, t) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr_t,
      ← integral_indicator measurableSet_Ioi]
    have hind_eq : (Ioi (0 : ℝ)).indicator
        ((Iic s).indicator fun t : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) =
        (Ioc 0 s).indicator (fun t : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) := by
      ext t
      by_cases ht0 : 0 < t <;> by_cases hts : t ≤ s <;>
        simp [Set.mem_Ioi, Set.mem_Iic, Set.mem_Ioc, ht0, hts]
    rw [hind_eq, integral_indicator measurableSet_Ioc, integral_const_mul]
  have hrhs : ∫ t, (∫ s, K (s, t) ∂μIoi) ∂μIoi =
      (∫ t in Ioi (0 : ℝ), (lam * Real.exp (-lam * t)) * g t) / lam := by
    have hinner_s : EqOn (fun t : ℝ ↦ ∫ s, K (s, t) ∂μIoi)
        (fun t : ℝ ↦ ((lam * Real.exp (-lam * t)) * g t) / lam) (Ioi 0) := by
      intro t ht
      have ht_pos : 0 < t := ht
      have hcongr_s : EqOn (fun s : ℝ ↦ K (s, t))
          ((Ici t).indicator fun s : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) (Ioi 0) :=
        fun s _ ↦ by
          dsimp only [K]
          by_cases hts : t ≤ s
          · simp [Set.mem_Ici, hts]
          · simp [Set.mem_Ici, hts]
      change ∫ s in Ioi (0 : ℝ), K (s, t) = _
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr_s,
        ← integral_indicator measurableSet_Ioi]
      have hind_eq : (Ioi (0 : ℝ)).indicator
          ((Ici t).indicator fun s : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) =
          (Ici t).indicator (fun s : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) := by
        ext s
        by_cases hts : t ≤ s
        · have hs0 : 0 < s := ht_pos.trans_le hts
          simp [Set.mem_Ioi, Set.mem_Ici, hts, hs0]
        · simp [Set.mem_Ici, hts]
      rw [hind_eq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have hfactor : (fun s : ℝ ↦ (lam * Real.exp (-lam * s)) * g t) =
          fun s : ℝ ↦ (lam * g t) * Real.exp (-lam * s) := funext fun _ ↦ by ring
      rw [hfactor, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t]
      field_simp [hlam.ne']
    change ∫ t in Ioi (0 : ℝ), (∫ s, K (s, t) ∂μIoi) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hinner_s, integral_div]
  have hfub := integral_integral_swap (f := fun s t ↦ K (s, t)) hK_int
  rw [← hlhs, hfub, hrhs]

end ExpScaling

/-! ### Variance coefficients and `Proposition \ref{prop:tech-lam-t:N}` -/

section VarianceCoefficients

/-- Variance coefficient `λ_{n, t}` (`0`-indexed: `0 ≤ t ≤ n`, corresponding to `1`-indexed
`1 ≤ t_1 ≤ n_1` in `\eqref{eq:def-lambda}`, `appendix/design_proof.tex:16`):
`λ_{n, t} = 4 * ∑ i ∈ Icc t n, ∑ i' ∈ range t, p_{n, i} * p_{n, i'} * (i - i')`.
Notice that when `t = 0`, `range 0 = ∅` so `expO2NCVarianceCoeff β n 0 = 0` (matching `1`-indexed
`t_1 = 1` where `\sum_{i'=1}^0 = 0`), while for `1 ≤ t ≤ n`, `t` indexes the step
`x_t - x_{t-1} = s_t • Δ_t` between `x_{i'+1}` and `x_{i+1}`. Specifically, in our `0`-indexed
convention where `xSeq i = x_{i+1}` for `i ∈ range (n + 1)` and
`x_{i+1} - x_{i'+1} = ∑ t ∈ Ioc i' i, s_t • Δ_t`, the step `t` (`1 ≤ t ≤ n`) appears when
`0 ≤ i' < t ≤ i ≤ n`, i.e., `i ∈ Icc t n` and `i' ∈ range t`. -/
def expO2NCVarianceCoeff (β : ℝ) (n t : ℕ) : ℝ :=
  if t ≤ n then
    4 * ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
      expO2NCWeight β n i * expO2NCWeight β n i' * ((i - i' : ℕ) : ℝ)
  else 0

/-- Definitional unfolding of `expO2NCVarianceCoeff`. -/
theorem expO2NCVarianceCoeff_def (β : ℝ) (n t : ℕ) :
    expO2NCVarianceCoeff β n t =
      if t ≤ n then
        4 * ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
          expO2NCWeight β n i * expO2NCWeight β n i' * ((i - i' : ℕ) : ℝ)
      else 0 := by
  unfold expO2NCVarianceCoeff; rfl

@[simp]
theorem expO2NCVarianceCoeff_zero (β : ℝ) (n : ℕ) :
    expO2NCVarianceCoeff β n 0 = 0 := by
  simp [expO2NCVarianceCoeff]

theorem expO2NCVarianceCoeff_nonneg {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (n t : ℕ) :
    0 ≤ expO2NCVarianceCoeff β n t := by
  rw [expO2NCVarianceCoeff_def]
  split_ifs with ht
  · refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun i' _ ↦ ?_)
    exact mul_nonneg (mul_nonneg (expO2NCWeight_nonneg hβ0 hβ1 n i)
      (expO2NCWeight_nonneg hβ0 hβ1 n i')) (Nat.cast_nonneg _)
  · exact le_refl 0

private lemma arith_geom_sum_identity (β : ℝ) (m : ℕ) :
    (1 - β) ^ 2 * ∑ k ∈ Finset.range m, (k : ℝ) * β ^ k =
      β - (m : ℝ) * β ^ m + ((m : ℝ) - 1) * β ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma arith_geom_sum_Ico_identity (β : ℝ) {p q : ℕ} (hpq : p ≤ q) :
    (1 - β) ^ 2 * ∑ j ∈ Finset.Ico p q, (j : ℝ) * β ^ j =
      ((p : ℝ) * β ^ p - ((p : ℝ) - 1) * β ^ (p + 1)) -
        ((q : ℝ) * β ^ q - ((q : ℝ) - 1) * β ^ (q + 1)) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun j : ℕ ↦ (j : ℝ) * β ^ j) hpq
  have hsub : ∑ j ∈ Finset.Ico p q, (j : ℝ) * β ^ j =
      (∑ j ∈ Finset.range q, (j : ℝ) * β ^ j) - ∑ j ∈ Finset.range p, (j : ℝ) * β ^ j :=
    eq_sub_of_add_eq' hsplit
  rw [hsub, mul_sub, arith_geom_sum_identity β q, arith_geom_sum_identity β p]
  ring

private lemma double_sum_closed_form (β : ℝ) {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    (1 - β) ^ 2 * (∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
        β ^ (n - i) * β ^ (n - i') * ((i - i' : ℕ) : ℝ)) =
      ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) * (1 - β ^ (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * β ^ (n + 1) * (1 - β ^ (n - t + 1)) := by
  -- Reindex outer sum via `k = n - i` (`i = n - k`, `k ∈ range (n - t + 1)`),
  -- and inner sum via `j = i - i'` (`j ∈ Ico (i - t + 1) (i + 1)`).
  have houter : ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
        β ^ (n - i) * β ^ (n - i') * ((i - i' : ℕ) : ℝ) =
      ∑ k ∈ Finset.range (n - t + 1),
        β ^ (2 * k) * ∑ j ∈ Finset.Ico (n - k - t + 1) (n - k + 1), (j : ℝ) * β ^ j := by
    -- Bijection `i ↦ n - i` between `Icc t n` and `range (n - t + 1)`
    refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_Icc] at hi
      rw [Finset.mem_range]
      omega
    · intro i₁ hi₁ i₂ hi₂ heq
      rw [Finset.mem_Icc] at hi₁ hi₂
      omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨n - k, ?_, ?_⟩
      · rw [Finset.mem_Icc]; omega
      · omega
    · intro i hi
      rw [Finset.mem_Icc] at hi
      have hni : n - (n - i) = i := by omega
      rw [hni, Finset.mul_sum]
      -- Bijection `i' ↦ i - i'` between `range t` and `Ico (i - t + 1) (i + 1)`
      refine Finset.sum_bij (fun i' _ ↦ i - i') ?_ ?_ ?_ ?_
      · intro i' hi'
        rw [Finset.mem_range] at hi'
        rw [Finset.mem_Ico]
        omega
      · intro a ha b hb heq
        rw [Finset.mem_range] at ha hb
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        refine ⟨i - j, ?_, ?_⟩
        · rw [Finset.mem_range]; omega
        · omega
      · intro i' hi'
        rw [Finset.mem_range] at hi'
        have hexp : (n - i) + (n - i') = 2 * (n - i) + (i - i') := by omega
        calc β ^ (n - i) * β ^ (n - i') * ((i - i' : ℕ) : ℝ)
            = (β ^ (n - i) * β ^ (n - i')) * ((i - i' : ℕ) : ℝ) := rfl
          _ = β ^ ((n - i) + (n - i')) * ((i - i' : ℕ) : ℝ) := by rw [← pow_add]
          _ = β ^ (2 * (n - i) + (i - i')) * ((i - i' : ℕ) : ℝ) := by rw [hexp]
          _ = β ^ (2 * (n - i)) * (((i - i' : ℕ) : ℝ) * β ^ (i - i')) := by
              rw [pow_add]; ring
  rw [houter, Finset.mul_sum]
  set a : ℕ := n - t + 1
  set b : ℕ := n + 1
  have hab : a ≤ b := by omega
  -- Simplify each `k`-term using `arith_geom_sum_Ico_identity`
  have hterm_eq : ∀ k ∈ Finset.range a,
      (1 - β) ^ 2 * (β ^ (2 * k) * ∑ j ∈ Finset.Ico (n - k - t + 1) (n - k + 1), (j : ℝ) * β ^ j) =
        ((a : ℝ) * β ^ a - ((a : ℝ) - 1) * β ^ (a + 1) -
          ((b : ℝ) * β ^ b - ((b : ℝ) - 1) * β ^ (b + 1))) * β ^ k -
        (1 - β) * (β ^ a - β ^ b) * ((k : ℝ) * β ^ k) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have hp_eq : n - k - t + 1 = a - k := by omega
    have hq_eq : n - k + 1 = b - k := by omega
    have hpq : a - k ≤ b - k := by omega
    have h1 : (1 - β) ^ 2 *
        (β ^ (2 * k) * ∑ j ∈ Finset.Ico (n - k - t + 1) (n - k + 1), (j : ℝ) * β ^ j) =
        β ^ (2 * k) * ((1 - β) ^ 2 * ∑ j ∈ Finset.Ico (a - k) (b - k), (j : ℝ) * β ^ j) := by
      rw [hp_eq, hq_eq]; ring
    rw [h1, arith_geom_sum_Ico_identity β hpq]
    have hak : k ≤ a := by omega
    have hbk : k ≤ b := by omega
    have hcast_a : ((a - k : ℕ) : ℝ) = (a : ℝ) - (k : ℝ) := Nat.cast_sub hak
    have hcast_b : ((b - k : ℕ) : ℝ) = (b : ℝ) - (k : ℝ) := Nat.cast_sub hbk
    have hpow_a : β ^ (2 * k) * β ^ (a - k) = β ^ a * β ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_a1 : β ^ (2 * k) * β ^ (a - k + 1) = β ^ (a + 1) * β ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_b : β ^ (2 * k) * β ^ (b - k) = β ^ b * β ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have hpow_b1 : β ^ (2 * k) * β ^ (b - k + 1) = β ^ (b + 1) * β ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hcast_a, hcast_b]
    calc β ^ (2 * k) *
          ((((a : ℝ) - k) * β ^ (a - k) - ((a : ℝ) - k - 1) * β ^ (a - k + 1)) -
            (((b : ℝ) - k) * β ^ (b - k) - ((b : ℝ) - k - 1) * β ^ (b - k + 1)))
        = ((a : ℝ) - k) * (β ^ (2 * k) * β ^ (a - k)) -
            ((a : ℝ) - k - 1) * (β ^ (2 * k) * β ^ (a - k + 1)) -
            ((b : ℝ) - k) * (β ^ (2 * k) * β ^ (b - k)) +
            ((b : ℝ) - k - 1) * (β ^ (2 * k) * β ^ (b - k + 1)) := by ring
      _ = ((a : ℝ) - k) * (β ^ a * β ^ k) -
            ((a : ℝ) - k - 1) * (β ^ (a + 1) * β ^ k) -
            ((b : ℝ) - k) * (β ^ b * β ^ k) +
            ((b : ℝ) - k - 1) * (β ^ (b + 1) * β ^ k) := by
          rw [hpow_a, hpow_a1, hpow_b, hpow_b1]
      _ = ((a : ℝ) * β ^ a - ((a : ℝ) - 1) * β ^ (a + 1) -
            ((b : ℝ) * β ^ b - ((b : ℝ) - 1) * β ^ (b + 1))) * β ^ k -
            (1 - β) * (β ^ a - β ^ b) * ((k : ℝ) * β ^ k) := by ring
  rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  -- Multiply by `(1 - β)`? Wait: if `β = 1`, both sides of `double_sum_closed_form` are `0`!
  by_cases hβ1 : β = 1
  · subst hβ1; simp
  · have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ1)
    have hgeom : (1 - β) * ∑ k ∈ Finset.range a, β ^ k = 1 - β ^ a := by
      have h := geom_sum_mul β a
      linarith
    have harith := arith_geom_sum_identity β a
    -- Multiply equality by `(1 - β)` and cancel `1 - β ≠ 0`
    apply mul_left_cancel₀ h1β
    calc (1 - β) *
          (((a : ℝ) * β ^ a - ((a : ℝ) - 1) * β ^ (a + 1) -
              ((b : ℝ) * β ^ b - ((b : ℝ) - 1) * β ^ (b + 1))) *
              ∑ x ∈ Finset.range a, β ^ x -
            (1 - β) * (β ^ a - β ^ b) * ∑ x ∈ Finset.range a, (x : ℝ) * β ^ x)
        = ((a : ℝ) * β ^ a - ((a : ℝ) - 1) * β ^ (a + 1) -
              ((b : ℝ) * β ^ b - ((b : ℝ) - 1) * β ^ (b + 1))) *
              ((1 - β) * ∑ x ∈ Finset.range a, β ^ x) -
            (β ^ a - β ^ b) * ((1 - β) ^ 2 * ∑ x ∈ Finset.range a, (x : ℝ) * β ^ x) := by ring
      _ = ((a : ℝ) * β ^ a - ((a : ℝ) - 1) * β ^ (a + 1) -
              ((b : ℝ) * β ^ b - ((b : ℝ) - 1) * β ^ (b + 1))) * (1 - β ^ a) -
            (β ^ a - β ^ b) * (β - (a : ℝ) * β ^ a + ((a : ℝ) - 1) * β ^ (a + 1)) := by
          rw [hgeom, harith]
      _ = (1 - β) *
            ((a : ℝ) * β ^ a * (1 - β ^ b) - (b : ℝ) * β ^ b * (1 - β ^ a)) := by
          simp only [pow_succ]
          ring

/-- Exact closed-form identity for `expO2NCVarianceCoeff β n t` when `1 ≤ t ≤ n` and `0 ≤ β < 1`
(`appendix/design_proof.tex:97`). -/
theorem expO2NCVarianceCoeff_eq_closed_form {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    expO2NCVarianceCoeff β n t =
      4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) * (1 - β ^ (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * β ^ (n + 1) * (1 - β ^ (n - t + 1))) /
        (1 - β ^ (n + 1)) ^ 2 := by
  have hpow : 1 - β ^ (n + 1) ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero n)))
  rw [expO2NCVarianceCoeff_def, ite_eq_left htn]
  have hweights : ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
        expO2NCWeight β n i * expO2NCWeight β n i' * ((i - i' : ℕ) : ℝ) =
      ((1 - β) ^ 2 / (1 - β ^ (n + 1)) ^ 2) *
        ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
          β ^ (n - i) * β ^ (n - i') * ((i - i' : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    rw [Finset.mem_range] at hi'
    have hi'_le : i' ≤ n := by omega
    rw [expO2NCWeight_of_le β hi.2, expO2NCWeight_of_le β hi'_le]
    field_simp [hpow]
  rw [hweights]
  have hclosed := double_sum_closed_form β ht1 htn
  calc 4 * (((1 - β) ^ 2 / (1 - β ^ (n + 1)) ^ 2) *
        ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
          β ^ (n - i) * β ^ (n - i') * ((i - i' : ℕ) : ℝ))
      = 4 * ((1 - β) ^ 2 * ∑ i ∈ Finset.Icc t n, ∑ i' ∈ Finset.range t,
          β ^ (n - i) * β ^ (n - i') * ((i - i' : ℕ) : ℝ)) / (1 - β ^ (n + 1)) ^ 2 := by ring
    _ = 4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) * (1 - β ^ (n + 1)) -
          ((n + 1 : ℕ) : ℝ) * β ^ (n + 1) * (1 - β ^ (n - t + 1))) /
          (1 - β ^ (n + 1)) ^ 2 := by rw [hclosed]

/-- Upper bound `λ_{n, t} ≤ 4 * (n - t + 1) * β ^ (n - t + 1) / (1 - β ^ (n + 1))` for `1 ≤ t ≤ n`
(`appendix/design_proof.tex:105`). -/
theorem expO2NCVarianceCoeff_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {n t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) :
    expO2NCVarianceCoeff β n t ≤
      4 * ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n + 1)) := by
  have hpos : 0 < 1 - β ^ (n + 1) :=
    sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (Nat.succ_ne_zero n))
  have hsub_nn : 0 ≤ ((n + 1 : ℕ) : ℝ) * β ^ (n + 1) * (1 - β ^ (n - t + 1)) := by
    have hpow_le : β ^ (n - t + 1) ≤ 1 := pow_le_one₀ hβ0 hβ1.le
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _)) (sub_nonneg.mpr hpow_le)
  rw [expO2NCVarianceCoeff_eq_closed_form hβ0 hβ1 ht1 htn]
  calc 4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) * (1 - β ^ (n + 1)) -
        ((n + 1 : ℕ) : ℝ) * β ^ (n + 1) * (1 - β ^ (n - t + 1))) /
        (1 - β ^ (n + 1)) ^ 2
      ≤ 4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) * (1 - β ^ (n + 1))) /
          (1 - β ^ (n + 1)) ^ 2 := by
        gcongr
        linarith
    _ = 4 * ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n + 1)) := by
        field_simp [hpos.ne']

private lemma nat_mul_pow_le_div_one_sub {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (m : ℕ) :
    (m : ℝ) * β ^ m / (1 - β ^ m) ≤ 1 / (1 - β) := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero, zero_mul, zero_div]
    exact div_nonneg zero_le_one (sub_nonneg.mpr hβ1.le)
  · have h1β : 0 < 1 - β := sub_pos.mpr hβ1
    have h1βm : 0 < 1 - β ^ m := sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 hm)
    rw [div_le_div_iff₀ h1βm h1β]
    have hgeom : 1 - β ^ m = (∑ k ∈ Finset.range m, β ^ k) * (1 - β) := by
      have h := geom_sum_mul β m
      linarith
    have hsum_le : (m : ℝ) * β ^ m ≤ ∑ k ∈ Finset.range m, β ^ k := by
      calc (m : ℝ) * β ^ m
          = ∑ _k ∈ Finset.range m, β ^ m := by simp [nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range m, β ^ k := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            exact pow_le_pow_of_le_one hβ0 hβ1.le hk.le
    rw [hgeom, one_mul]
    exact mul_le_mul_of_nonneg_right hsum_le h1β.le

private lemma inv_one_sub_pow_le_two {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    {m : ℕ} (hm : 1 / (1 - β) ≤ (m : ℝ)) :
    1 / (1 - β ^ m) ≤ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hm_pos : 0 < m := by
    have hpos : (0 : ℝ) < m := (div_pos zero_lt_one h1β).trans_le hm
    exact Nat.cast_pos.mp hpos
  have h1βm : 0 < 1 - β ^ m := sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 hm_pos.ne')
  rw [div_le_iff₀ h1βm]
  by_cases hβ_zero : β = 0
  · subst hβ_zero
    rw [zero_pow hm_pos.ne']
    norm_num
  · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hβ_zero)
    have hm_mul : 1 ≤ (m : ℝ) * (1 - β) := (div_le_iff₀ h1β).mp hm
    have hx_ge : (-2 : ℝ) ≤ (1 - β) / β := by
      have : 0 ≤ (1 - β) / β := by positivity
      linarith
    have hbern := one_add_mul_le_pow hx_ge m
    have hbase : 1 + (1 - β) / β = β⁻¹ := by
      field_simp [hβ_pos.ne']
      ring
    rw [hbase, inv_pow] at hbern
    have hge2 : (2 : ℝ) ≤ (β ^ m)⁻¹ := by
      have h1 : 1 ≤ (m : ℝ) * ((1 - β) / β) := by
        rw [← mul_div_assoc, le_div_iff₀ hβ_pos]
        nlinarith [hβ1.le, hm_mul]
      linarith
    have hpow_pos : 0 < β ^ m := pow_pos hβ_pos m
    have hpow_le : β ^ m ≤ 1 / 2 := by
      have hmul := mul_le_mul_of_nonneg_right hge2 hpow_pos.le
      rw [inv_mul_cancel₀ hpow_pos.ne'] at hmul
      linarith
    linarith

private lemma sum_nat_mul_pow_Icc_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * β ^ k ≤ 1 / (1 - β) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hrange : ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * β ^ k =
      ∑ k ∈ Finset.range (M + 1), (k : ℝ) * β ^ k := by
    rw [Finset.range_eq_Ico]
    have hsplit : Finset.Ico 0 (M + 1) = insert 0 (Finset.Icc 1 M) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; simp
  rw [hrange, le_div_iff₀ (sq_pos_of_pos h1β), mul_comm, arith_geom_sum_identity β (M + 1)]
  have hrew : β - ((M + 1 : ℕ) : ℝ) * β ^ (M + 1) + (((M + 1 : ℕ) : ℝ) - 1) * β ^ (M + 1 + 1) =
      β - β ^ (M + 1) - (M : ℝ) * β ^ (M + 1) * (1 - β) := by
    push_cast; simp only [pow_succ]; ring
  rw [hrew]
  have hnn1 : 0 ≤ β ^ (M + 1) := pow_nonneg hβ0 _
  have hnn2 : 0 ≤ (M : ℝ) * β ^ (M + 1) * (1 - β) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg M) hnn1) h1β.le
  linarith

/-- **Proposition B.2 (`\label{prop:tech-lam-t:N}`, `appendix/design_proof.tex:48`):**
For every `0 ≤ β < 1`, horizon `N : ℕ`, and step index `t : ℕ`,
`∑ n ∈ Finset.Ico t N, expO2NCVarianceCoeff β n t ≤ 12 / (1 - β) ^ 2`.
(Recall `0`-indexed `n ∈ Ico t N` corresponds to `1`-indexed `n_1 = n + 1 ∈ [t_1, N]`.) -/
theorem sum_expO2NCVarianceCoeff_le {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (N t : ℕ) :
    ∑ n ∈ Finset.Ico t N, expO2NCVarianceCoeff β n t ≤ 12 / (1 - β) ^ 2 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  by_cases ht0 : t = 0
  · subst ht0
    simp only [expO2NCVarianceCoeff_zero, Finset.sum_const_zero]
    positivity
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    let K : ℕ := Nat.ceil (1 / (1 - β))
    have hK_pos : 1 ≤ K := by
      have hgt0 : 0 < 1 / (1 - β) := div_pos zero_lt_one h1β
      exact Nat.lt_ceil.mpr (by simpa using hgt0)
    have hK_pred_le : ((K - 1 : ℕ) : ℝ) < 1 / (1 - β) := by
      by_cases hK1 : K = 1
      · rw [hK1, Nat.sub_self, Nat.cast_zero]
        exact div_pos zero_lt_one h1β
      · have hlt := Nat.ceil_lt_add_one (div_nonneg zero_le_one h1β.le)
        have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - (1 : ℕ) := Nat.cast_sub hK_pos
        rw [Nat.cast_one] at hcast
        linarith
    have hK_ge : 1 / (1 - β) ≤ (K : ℝ) := Nat.le_ceil _
    let S₁ := (Finset.Ico t N).filter (fun n ↦ n + 1 < K)
    let S₂ := (Finset.Ico t N).filter (fun n ↦ K ≤ n + 1)
    have hsplit : ∑ n ∈ Finset.Ico t N, expO2NCVarianceCoeff β n t =
        (∑ n ∈ S₁, expO2NCVarianceCoeff β n t) + ∑ n ∈ S₂, expO2NCVarianceCoeff β n t := by
      have hcomp : S₂ = (Finset.Ico t N).filter (fun n ↦ ¬(n + 1 < K)) := by
        ext n; simp [S₂]
      rw [hcomp, Finset.sum_filter_add_sum_filter_not]
    rw [hsplit]
    have hsum1 : ∑ n ∈ S₁, expO2NCVarianceCoeff β n t ≤ 4 / (1 - β) ^ 2 := by
      have hterm1 : ∀ n ∈ S₁, expO2NCVarianceCoeff β n t ≤ 4 / (1 - β) := by
        intro n hn
        have htn : t ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        have hle1 := expO2NCVarianceCoeff_le hβ0 hβ1 ht1 htn
        have hm_le : n - t + 1 ≤ n + 1 := by omega
        have hpow_le : β ^ (n + 1) ≤ β ^ (n - t + 1) :=
          pow_le_pow_of_le_one hβ0 hβ1.le hm_le
        have hden1 : 0 < 1 - β ^ (n - t + 1) :=
          sub_pos.mpr (pow_lt_one₀ hβ0 hβ1 (by omega))
        have hden2 : 1 - β ^ (n - t + 1) ≤ 1 - β ^ (n + 1) := by linarith
        calc expO2NCVarianceCoeff β n t
            ≤ 4 * ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n + 1)) := hle1
          _ ≤ 4 * ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n - t + 1)) :=
              div_le_div_of_nonneg_left
                (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (pow_nonneg hβ0 _))
                hden1 hden2
          _ = 4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n - t + 1))) := by ring
          _ ≤ 4 * (1 / (1 - β)) :=
              mul_le_mul_of_nonneg_left (nat_mul_pow_le_div_one_sub hβ0 hβ1 _) (by norm_num)
          _ = 4 / (1 - β) := by ring
      have hcard : S₁.card ≤ K - 1 := by
        have hsub : S₁ ⊆ Finset.range (K - 1) := fun n hn ↦ by
          have hnK : n + 1 < K := (Finset.mem_filter.mp hn).2
          rw [Finset.mem_range]; omega
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
      calc ∑ n ∈ S₁, expO2NCVarianceCoeff β n t
          ≤ ∑ _n ∈ S₁, (4 / (1 - β)) := Finset.sum_le_sum hterm1
        _ = (S₁.card : ℝ) * (4 / (1 - β)) := by simp [nsmul_eq_mul]
        _ ≤ ((K - 1 : ℕ) : ℝ) * (4 / (1 - β)) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
        _ ≤ (1 / (1 - β)) * (4 / (1 - β)) :=
            mul_le_mul_of_nonneg_right hK_pred_le.le (by positivity)
        _ = 4 / (1 - β) ^ 2 := by field_simp [h1β.ne']
    have hsum2 : ∑ n ∈ S₂, expO2NCVarianceCoeff β n t ≤ 8 / (1 - β) ^ 2 := by
      have hterm2 : ∀ n ∈ S₂,
          expO2NCVarianceCoeff β n t ≤ 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) := by
        intro n hn
        have htn : t ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        have hnK : K ≤ n + 1 := (Finset.mem_filter.mp hn).2
        have hle1 := expO2NCVarianceCoeff_le hβ0 hβ1 ht1 htn
        have hn_ge : 1 / (1 - β) ≤ ((n + 1 : ℕ) : ℝ) :=
          hK_ge.trans (Nat.cast_le.mpr hnK)
        have hinv2 := inv_one_sub_pow_le_two hβ0 hβ1 hn_ge
        calc expO2NCVarianceCoeff β n t
            ≤ 4 * ((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1) / (1 - β ^ (n + 1)) := hle1
          _ = (4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1))) * (1 / (1 - β ^ (n + 1))) := by ring
          _ ≤ (4 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1))) * 2 :=
              mul_le_mul_of_nonneg_left hinv2
                (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _)))
          _ = 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) := by ring
      have hsub_ico : S₂ ⊆ Finset.Ico t N := Finset.filter_subset _ _
      have hsum_le_ico : ∑ n ∈ S₂, 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) ≤
          ∑ n ∈ Finset.Ico t N, 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_ico fun n _ _ ↦
          mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hβ0 _))
      have hreindex : ∑ n ∈ Finset.Ico t N, 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) =
          8 * ∑ k ∈ Finset.Icc 1 (N - t), (k : ℝ) * β ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ ↦ n - t + 1) ?_ ?_ ?_ ?_
        · intro n hn
          rw [Finset.mem_Ico] at hn
          rw [Finset.mem_Icc]; omega
        · intro n₁ hn₁ n₂ hn₂ heq
          rw [Finset.mem_Ico] at hn₁ hn₂; omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨t + k - 1, ?_, ?_⟩
          · rw [Finset.mem_Ico]; omega
          · omega
        · intro _ _; rfl
      calc ∑ n ∈ S₂, expO2NCVarianceCoeff β n t
          ≤ ∑ n ∈ S₂, 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) := Finset.sum_le_sum hterm2
        _ ≤ ∑ n ∈ Finset.Ico t N, 8 * (((n - t + 1 : ℕ) : ℝ) * β ^ (n - t + 1)) := hsum_le_ico
        _ = 8 * ∑ k ∈ Finset.Icc 1 (N - t), (k : ℝ) * β ^ k := hreindex
        _ ≤ 8 * (1 / (1 - β) ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_nat_mul_pow_Icc_le hβ0 hβ1 (N - t)) (by norm_num)
        _ = 8 / (1 - β) ^ 2 := by ring
    calc (∑ n ∈ S₁, expO2NCVarianceCoeff β n t) + ∑ n ∈ S₂, expO2NCVarianceCoeff β n t
        ≤ 4 / (1 - β) ^ 2 + 8 / (1 - β) ^ 2 := add_le_add hsum1 hsum2
      _ = 12 / (1 - β) ^ 2 := by ring

end VarianceCoefficients

/-! ### `Proposition \ref{prop:variance-regularizer}` and `Lemma \ref{lem:variance-regularizer}` -/

section VarianceRegularizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma norm_sum_smul_sq_le {α : Type*} (s : Finset α) {p : α → ℝ}
    (hp0 : ∀ a ∈ s, 0 ≤ p a) (hp1 : ∑ a ∈ s, p a = 1) (v : α → E) :
    ‖∑ a ∈ s, p a • v a‖ ^ 2 ≤ ∑ a ∈ s, p a * ‖v a‖ ^ 2 := by
  set m : ℝ := ∑ a ∈ s, p a * ‖v a‖
  have hm_nn : 0 ≤ m := Finset.sum_nonneg fun a ha ↦ mul_nonneg (hp0 a ha) (norm_nonneg _)
  have hnorm_le : ‖∑ a ∈ s, p a • v a‖ ≤ m := by
    calc ‖∑ a ∈ s, p a • v a‖
        ≤ ∑ a ∈ s, ‖p a • v a‖ := norm_sum_le _ _
      _ = ∑ a ∈ s, p a * ‖v a‖ := by
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hp0 a ha)]
  have hsq1 : ‖∑ a ∈ s, p a • v a‖ ^ 2 ≤ m ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ a ∈ s, p a • v a)]) hnorm_le
  have hvar : 0 ≤ ∑ a ∈ s, p a * (‖v a‖ - m) ^ 2 :=
    Finset.sum_nonneg fun a ha ↦ mul_nonneg (hp0 a ha) (sq_nonneg _)
  have hexp : ∑ a ∈ s, p a * (‖v a‖ - m) ^ 2 =
      (∑ a ∈ s, p a * ‖v a‖ ^ 2) - 2 * m * (∑ a ∈ s, p a * ‖v a‖) + m ^ 2 * ∑ a ∈ s, p a := by
    have hcongr : ∀ a ∈ s, p a * (‖v a‖ - m) ^ 2 =
        p a * ‖v a‖ ^ 2 - 2 * m * (p a * ‖v a‖) + m ^ 2 * p a := fun a _ ↦ by ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hp1] at hexp
  change ∑ a ∈ s, p a * (‖v a‖ - m) ^ 2 =
    (∑ a ∈ s, p a * ‖v a‖ ^ 2) - 2 * m * m + m ^ 2 * 1 at hexp
  linarith

private lemma norm_sum_sq_le_card_mul_sum {α : Type*} (s : Finset α) (v : α → E) :
    ‖∑ a ∈ s, v a‖ ^ 2 ≤ (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
  by_cases hne : s.Nonempty
  · have hpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hne.card_pos
    have hp0 : ∀ a ∈ s, 0 ≤ (s.card : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hpos.le
    have hp1 : ∑ _a ∈ s, (s.card : ℝ)⁻¹ = 1 := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne']
    have h := norm_sum_smul_sq_le s hp0 hp1 v
    rw [← Finset.smul_sum, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      mul_pow, ← Finset.mul_sum] at h
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (s.card : ℝ))
    calc ‖∑ a ∈ s, v a‖ ^ 2
        = (s.card : ℝ) ^ 2 * ((s.card : ℝ)⁻¹ ^ 2 * ‖∑ a ∈ s, v a‖ ^ 2) := by
          field_simp [hpos.ne']
      _ ≤ (s.card : ℝ) ^ 2 * ((s.card : ℝ)⁻¹ * ∑ a ∈ s, ‖v a‖ ^ 2) := hmul
      _ = (s.card : ℝ) * ∑ a ∈ s, ‖v a‖ ^ 2 := by
          field_simp [hpos.ne']
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Deterministic trajectory inequality underlying Proposition B.1
(`appendix/design_proof.tex:25-36`): for any step sequence `s` and `Δ` with
`x_{t+1} = x_t + s_t • Δ_t`, the variance of `y_n ~ P_n` around
`x̄_n = ∑_{i=0}^n p_{n,i} x_{i+1}` satisfies
`∫ y, ‖y - x̄_n‖^2 ∂P_n ≤ ∑_{t=1}^n (λ_{n,t} / 2) * s_t^2 * ‖Δ_t‖^2`. -/
theorem expO2NCOutputDist_variance_le_pointwise [MeasurableSpace E] [MeasurableSingletonClass E]
    {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E)
    (x₀ : E) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (s : ℕ → ℝ) (z : ℕ → Z) (n : ℕ) :
    let xSeq : ℕ → E := fun i ↦ expO2NCIterate ocoStep gradEst x₀ s z (i + 1)
    let xBar : E := expO2NCAvg ocoStep gradEst x₀ β s z n
    ∫ y : E, ‖y - xBar‖ ^ 2 ∂(expO2NCOutputDist xSeq β n) ≤
      ∑ t ∈ Finset.range (n + 1),
        (expO2NCVarianceCoeff β n t / 2) *
          ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) := by
  intro xSeq xBar
  rw [integral_expO2NCOutputDist xSeq hβ0 hβ1 n]
  simp only [smul_eq_mul]
  have hp0 : ∀ j ∈ Finset.range (n + 1), 0 ≤ expO2NCWeight β n j :=
    fun j _ ↦ expO2NCWeight_nonneg hβ0 hβ1 n j
  have hp1 : ∑ j ∈ Finset.range (n + 1), expO2NCWeight β n j = 1 :=
    sum_expO2NCWeight hβ0 hβ1 n
  -- Step 1: `xSeq i - xBar = ∑ j ≤ n, p_{n, j} • (xSeq i - xSeq j)` and Jensen on `‖·‖^2`
  have hstep1 : ∑ i ∈ Finset.range (n + 1), expO2NCWeight β n i * ‖xSeq i - xBar‖ ^ 2 ≤
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hdiff : xSeq i - xBar =
        ∑ j ∈ Finset.range (n + 1), expO2NCWeight β n j • (xSeq i - xSeq j) := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hp1, one_smul]
      dsimp only [xBar]
      rw [expO2NCAvg_def]
    have hjensen := norm_sum_smul_sq_le (Finset.range (n + 1)) hp0 hp1 (fun j ↦ xSeq i - xSeq j)
    rw [← hdiff] at hjensen
    calc expO2NCWeight β n i * ‖xSeq i - xBar‖ ^ 2
        ≤ expO2NCWeight β n i * ∑ j ∈ Finset.range (n + 1),
            expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hjensen (hp0 i hi)
      _ = ∑ j ∈ Finset.range (n + 1),
            expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  -- Step 2: symmetry folds `(i, j)` onto `j < i` with factor `2`
  have hstep2 : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
        expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 =
      2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
        expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 := by
    have hsplit_inner : ∀ i ∈ Finset.range (n + 1),
        ∑ j ∈ Finset.range (n + 1),
          expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 =
        (∑ j ∈ Finset.range i,
          expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2) +
        (∑ j ∈ Finset.Ico (i + 1) (n + 1),
          expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2) := by
      intro i hi
      have hi_le : i + 1 ≤ n + 1 := Finset.mem_range.mp hi
      rw [← Finset.sum_range_add_sum_Ico _ hi_le, Finset.sum_range_succ]
      simp
    rw [Finset.sum_congr rfl hsplit_inner, Finset.sum_add_distrib]
    have hswap : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.Ico (i + 1) (n + 1),
          expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 =
        ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range j,
          expO2NCWeight β n j * expO2NCWeight β n i * ‖xSeq j - xSeq i‖ ^ 2 := by
      trans ∑ p ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter (fun p ↦ p.1 < p.2),
          expO2NCWeight β n p.1 * expO2NCWeight β n p.2 * ‖xSeq p.1 - xSeq p.2‖ ^ 2
      · rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfilter_eq : (Finset.range (n + 1)).filter (fun j ↦ i < j) =
            Finset.Ico (i + 1) (n + 1) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter, hfilter_eq]
      · rw [Finset.sum_filter, Finset.sum_product_right]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hfilter_eq : (Finset.range (n + 1)).filter (fun i ↦ i < j) = Finset.range j := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (Finset.mem_range.mp hj), h⟩⟩
        rw [← Finset.sum_filter, hfilter_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_sub_rev]
        ring
    rw [hswap]
    ring
  -- Step 3: for `j < i`, `xSeq i - xSeq j = ∑ t ∈ Ioc j i, s t • Δ t`, so Cauchy-Schwarz gives
  -- `‖xSeq i - xSeq j‖^2 ≤ (i - j) * ∑ t ∈ Ioc j i, s_t^2 ‖Δ_t‖^2`
  have htel : ∀ j i : ℕ, j ≤ i →
      xSeq i - xSeq j =
        ∑ t ∈ Finset.Ico (j + 1) (i + 1),
          s t • expO2NCAction ocoStep gradEst x₀ s z t := by
    intro j i hji
    induction i with
    | zero =>
        have hj0 : j = 0 := Nat.eq_zero_of_le_zero hji
        subst hj0; simp
    | succ i ih =>
        by_cases hjeq : j = i + 1
        · subst hjeq; simp
        · have hj_le_i : j ≤ i := by omega
          have hstep : xSeq (i + 1) = xSeq i +
              s (i + 1) • expO2NCAction ocoStep gradEst x₀ s z (i + 1) :=
            expO2NCIterate_succ ocoStep gradEst x₀ s z (i + 1)
          have hico : Finset.Ico (j + 1) (i + 1 + 1) =
              insert (i + 1) (Finset.Ico (j + 1) (i + 1)) := by
            ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hico, Finset.sum_insert (by simp), ← ih hj_le_i, hstep]
          abel
  have hstep3 : 2 * ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
        expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2 ≤
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i, ∑ t ∈ Finset.Ico (j + 1) (i + 1),
        (2 * expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) *
          ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_lt_i : j < i := Finset.mem_range.mp hj
    have hi_lt : i < n + 1 := Finset.mem_range.mp hi
    have hj_lt : j < n + 1 := hj_lt_i.trans hi_lt
    have hcs := norm_sum_sq_le_card_mul_sum (Finset.Ico (j + 1) (i + 1))
      (fun t ↦ s t • expO2NCAction ocoStep gradEst x₀ s z t)
    rw [← htel j i hj_lt_i.le, Nat.card_Ico] at hcs
    have hcard_eq : (i + 1) - (j + 1) = i - j := by omega
    rw [hcard_eq] at hcs
    have hnorm_smul : ∑ t ∈ Finset.Ico (j + 1) (i + 1),
        ‖s t • expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2 =
        ∑ t ∈ Finset.Ico (j + 1) (i + 1),
          (s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2 := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnorm_smul] at hcs
    have hw_nn : 0 ≤ 2 * (expO2NCWeight β n i * expO2NCWeight β n j) :=
      mul_nonneg (by norm_num)
        (mul_nonneg (hp0 i hi) (hp0 j (Finset.mem_range.mpr hj_lt)))
    calc 2 * (expO2NCWeight β n i * expO2NCWeight β n j * ‖xSeq i - xSeq j‖ ^ 2)
        = (2 * (expO2NCWeight β n i * expO2NCWeight β n j)) * ‖xSeq i - xSeq j‖ ^ 2 := by ring
      _ ≤ (2 * (expO2NCWeight β n i * expO2NCWeight β n j)) *
            (((i - j : ℕ) : ℝ) * ∑ t ∈ Finset.Ico (j + 1) (i + 1),
              (s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs hw_nn
      _ = ∑ t ∈ Finset.Ico (j + 1) (i + 1),
            (2 * expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) *
              ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
  -- Step 4: triple summation swap `0 ≤ j < t ≤ i ≤ n` equals `∑ t ≤ n, (λ_{n,t} / 2) * ...`
  have hstep4 : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i, ∑ t ∈ Finset.Ico (j + 1) (i + 1),
        (2 * expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) *
          ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) =
      ∑ t ∈ Finset.range (n + 1),
        (expO2NCVarianceCoeff β n t / 2) *
          ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) := by
    let term : ℕ → ℕ → ℕ → ℝ := fun i j t ↦
      (2 * expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) *
        ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2)
    let L := (Finset.range (n + 1)).sigma fun i ↦
      (Finset.range i).sigma fun j ↦ Finset.Ico (j + 1) (i + 1)
    let R := (Finset.range (n + 1)).sigma fun t ↦
      (Finset.Icc t n).sigma fun _ ↦ Finset.range t
    have hlhs_L : ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range i,
          ∑ t ∈ Finset.Ico (j + 1) (i + 1), term i j t =
        ∑ p ∈ L, term p.1 p.2.1 p.2.2 := by
      simp only [L, Finset.sum_sigma]
    have hrhs_R : ∑ t ∈ Finset.range (n + 1),
          (expO2NCVarianceCoeff β n t / 2) *
            ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) =
        ∑ q ∈ R, term q.2.1 q.2.2 q.1 := by
      have hsum_R : ∑ q ∈ R, term q.2.1 q.2.2 q.1 =
          ∑ t ∈ Finset.range (n + 1), ∑ i ∈ Finset.Icc t n, ∑ j ∈ Finset.range t, term i j t := by
        simp only [R, Finset.sum_sigma]
      rw [hsum_R]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have ht_le : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [expO2NCVarianceCoeff_def, ite_eq_left ht_le]
      calc (4 * ∑ i ∈ Finset.Icc t n, ∑ j ∈ Finset.range t,
              expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) / 2 *
            ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2)
          = (∑ i ∈ Finset.Icc t n, ∑ j ∈ Finset.range t,
              2 * expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) *
              ((s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ s z t‖ ^ 2) := by
            congr 1
            have hhalf : (4 * ∑ i ∈ Finset.Icc t n, ∑ j ∈ Finset.range t,
                expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ)) / 2 =
                2 * ∑ i ∈ Finset.Icc t n, ∑ j ∈ Finset.range t,
                  expO2NCWeight β n i * expO2NCWeight β n j * ((i - j : ℕ) : ℝ) := by ring
            rw [hhalf, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ i ∈ Finset.Icc t n, ∑ j ∈ Finset.range t, term i j t := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]
    rw [hlhs_L, hrhs_R]
    refine Finset.sum_nbij (fun p : Σ _ : ℕ, Σ _ : ℕ, ℕ ↦
        (⟨p.2.2, ⟨p.1, p.2.1⟩⟩ : Σ _ : ℕ, Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨i, ⟨j, t⟩⟩
      dsimp only [L] at hp
      rw [Finset.mem_sigma, Finset.mem_sigma] at hp
      rcases hp with ⟨hiL, hjL, htL⟩
      simp only [Finset.mem_range, Finset.mem_Ico] at hiL hjL htL
      dsimp only [R]
      rw [Finset.mem_sigma, Finset.mem_sigma]
      simp only [Finset.mem_range, Finset.mem_Icc]
      omega
    · intro p₁ _ p₂ _ heq
      rcases p₁ with ⟨i₁, ⟨j₁, t₁⟩⟩
      rcases p₂ with ⟨i₂, ⟨j₂, t₂⟩⟩
      simp only [Sigma.mk.inj_iff] at heq
      rcases heq with ⟨rfl, hrest⟩
      have hrest' := eq_of_heq hrest
      simp only [Sigma.mk.inj_iff] at hrest'
      rcases hrest' with ⟨rfl, hrest2⟩
      cases eq_of_heq hrest2
      rfl
    · intro q hq
      rcases q with ⟨t, ⟨i, j⟩⟩
      dsimp only [R] at hq
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sigma] at hq
      rcases hq with ⟨htR, hiR, hjR⟩
      simp only [Finset.mem_range, Finset.mem_Icc] at htR hiR hjR
      refine ⟨⟨i, ⟨j, t⟩⟩, ?_, rfl⟩
      dsimp only [L]
      rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_sigma]
      simp only [Finset.mem_range, Finset.mem_Ico]
      omega
    · intro _ _; rfl
  exact hstep1.trans (hstep2.trans_le (hstep3.trans_eq hstep4))

/-- Simultaneous measurability of `expO2NCIterate` and `expO2NCAction` as functions of
`s : Fin N → ℝ` whenever every OCO step map and gradient oracle evaluation map are measurable. -/
theorem measurable_expO2NCIterate_and_action_fin
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*}
    (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (z : ℕ → Z)
    (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hgrad : ∀ t : ℕ, Measurable (fun x : E ↦ gradEst x (z t))) (N : ℕ) :
    ∀ t : ℕ,
      Measurable (fun s : Fin N → ℝ ↦
        expO2NCIterate ocoStep gradEst x₀ (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z t) ∧
      Measurable (fun s : Fin N → ℝ ↦
        expO2NCAction ocoStep gradEst x₀ (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z t)
  | 0 => by
      refine ⟨?_, ?_⟩
      · simp only [expO2NCIterate_zero]
        exact measurable_const
      · have hconst : (fun s : Fin N → ℝ ↦
            expO2NCAction ocoStep gradEst x₀
              (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z 0) =
            fun _ ↦ expO2NCAction ocoStep gradEst x₀ (fun _ ↦ 0) z 0 := by
          ext s
          exact expO2NCAction_congr_lt ocoStep gradEst x₀ fun _ hi ↦ (Nat.not_lt_zero _ hi).elim
        rw [hconst]
        exact measurable_const
  | t + 1 => by
      have ih := measurable_expO2NCIterate_and_action_fin ocoStep gradEst x₀ z hoco hgrad N t
      have hs_t : Measurable (fun s : Fin N → ℝ ↦ if ht : t < N then s ⟨t, ht⟩ else 0) := by
        by_cases ht : t < N
        · simpa [ht] using measurable_pi_apply (⟨t, ht⟩ : Fin N)
        · simp [ht]
      have hiter_succ : Measurable (fun s : Fin N → ℝ ↦
          expO2NCIterate ocoStep gradEst x₀
            (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z (t + 1)) := by
        simp only [expO2NCIterate_succ]
        exact ih.1.add (hs_t.smul ih.2)
      have hhist_succ : Measurable (fun s : Fin N → ℝ ↦
          (expO2NCTrace ocoStep gradEst x₀
            (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z (t + 1)).2) := by
        rw [measurable_pi_iff]
        intro i
        simp only [expO2NCTrace_snd_apply]
        simp_rw [expO2NCGrad_def]
        have hi_le : i.1 + 1 ≤ t + 1 := i.2
        have hiter_i : Measurable (fun s : Fin N → ℝ ↦
            expO2NCIterate ocoStep gradEst x₀
              (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z (i.1 + 1)) := by
          rcases Nat.eq_or_lt_of_le hi_le with heq | hlt
          · rw [heq]; exact hiter_succ
          · exact (measurable_expO2NCIterate_and_action_fin ocoStep gradEst x₀ z hoco hgrad N
              (i.1 + 1)).1
        exact (hgrad i.1).comp hiter_i
      have hact_succ : Measurable (fun s : Fin N → ℝ ↦
          expO2NCAction ocoStep gradEst x₀
            (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z (t + 1)) := by
        simp_rw [expO2NCAction_def]
        exact (hoco (t + 1)).comp hhist_succ
      exact ⟨hiter_succ, hact_succ⟩

/-- Measurability of `expO2NCAction` as a function of `s : Fin N → ℝ`. -/
theorem measurable_expO2NCAction_fin
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*}
    (ocoStep : (t : ℕ) → (Fin t → E) → E)
    (gradEst : E → Z → E) (x₀ : E) (z : ℕ → Z)
    (hoco : ∀ t : ℕ, Measurable (ocoStep t))
    (hgrad : ∀ t : ℕ, Measurable (fun x : E ↦ gradEst x (z t))) (N t : ℕ) :
    Measurable (fun s : Fin N → ℝ ↦
      expO2NCAction ocoStep gradEst x₀ (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z t) :=
  (measurable_expO2NCIterate_and_action_fin ocoStep gradEst x₀ z hoco hgrad N t).2

/-- Coordinate-product expectation splitting for `(s t)^2 * ‖Δ_t(s)‖^2` under i.i.d. `Exp(1)`
scalings: since `Δ_t` depends only on `s i` for `i < t`, `𝔼[(s_t)^2 * ‖Δ_t‖^2] = 2 * 𝔼‖Δ_t‖^2`. -/
theorem integral_sq_mul_expO2NCAction_sq_expMeasure_pi
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {Z : Type*}
    (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E) (z : ℕ → Z)
    (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    (hgrad : ∀ k : ℕ, Measurable (fun x : E ↦ gradEst x (z k)))
    {N t : ℕ} (htN : t < N)
    (hint : Integrable (fun s : Fin N → ℝ ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z t‖ ^ 2)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)) :
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    Integrable (fun s : Fin N → ℝ ↦
      (s ⟨t, htN⟩) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2) μS ∧
    ∫ s : Fin N → ℝ,
      (s ⟨t, htN⟩) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS =
      2 * ∫ s : Fin N → ℝ,
        ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS := by
  intro μS sExt
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  obtain ⟨M, hMN⟩ : ∃ M : ℕ, N = M + 1 :=
    ⟨N - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))).symm⟩
  subst hMN
  let j₀ : Fin (M + 1) := ⟨t, htN⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ ℝ) j₀
  have he : MeasurePreserving e μS
      ((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ ProbabilityTheory.expMeasure 1) j₀
  let gRest : (Fin M → ℝ) → ℝ := fun u ↦
    ‖expO2NCAction ocoStep gradEst x₀ (sExt (e.symm (0, u))) z t‖ ^ 2
  have hg_eq : ∀ s : Fin (M + 1) → ℝ,
      ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 = gRest (e s).2 := by
    intro s
    dsimp only [gRest]
    congr 2
    refine expO2NCAction_congr_lt ocoStep gradEst x₀ fun k hk ↦ ⟨?_, rfl⟩
    by_cases hkM : k < M + 1
    · dsimp only [sExt]
      rw [dite_eq_left hkM, dite_eq_left hkM]
      have hne : (⟨k, hkM⟩ : Fin (M + 1)) ≠ j₀ := by
        intro h
        have hval := congrArg Fin.val h
        change k = t at hval
        omega
      rcases Fin.exists_succAbove_eq hne with ⟨j, hj⟩
      have hes : (e s).2 j = s (j₀.succAbove j) := rfl
      rw [← hj]
      calc s (j₀.succAbove j) = (e s).2 j := hes.symm
        _ = (e.symm (0, (e s).2)) (j₀.succAbove j) := by
            simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · dsimp only [sExt]
      rw [dite_eq_right (fun h ↦ absurd h hkM), dite_eq_right (fun h ↦ absurd h hkM)]
  have hprod_eq : (fun p : ℝ × (Fin M → ℝ) ↦ (p.1) ^ 2 * gRest p.2) ∘ e =
      fun s : Fin (M + 1) → ℝ ↦
        (s j₀) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 := by
    ext s
    have hfst : (e s).1 = s j₀ := rfl
    rw [Function.comp_apply, hfst, hg_eq s]
  have hg_meas : Measurable gRest := by
    have hm1 : Measurable (fun u : Fin M → ℝ ↦ e.symm (0, u)) :=
      e.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hm2 := measurable_expO2NCAction_fin ocoStep gradEst x₀ z hoco hgrad (M + 1) t
    exact Measurable.pow_const ((hm2.comp hm1).norm) 2
  have hg_int : Integrable gRest (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1) := by
    have hinter : Integrable (fun p : ℝ × (Fin M → ℝ) ↦ gRest p.2)
        ((ProbabilityTheory.expMeasure 1).prod
          (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1)) := by
      have hcomp_eq : (fun p : ℝ × (Fin M → ℝ) ↦ gRest p.2) ∘ e = fun s ↦
          ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 := by
        ext s; exact (hg_eq s).symm
      rwa [← hcomp_eq, he.integrable_comp_emb e.measurableEmbedding] at hint
    exact hinter.of_comp_snd (IsProbabilityMeasure.ne_zero _)
  have hint_prod : Integrable (fun p : ℝ × (Fin M → ℝ) ↦ (p.1) ^ 2 * gRest p.2)
      ((ProbabilityTheory.expMeasure 1).prod
        (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1)) :=
    integrable_sq_expMeasure_one.mul_prod hg_int
  have hint_final : Integrable (fun s : Fin (M + 1) → ℝ ↦
      (s j₀) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2) μS := by
    rw [← hprod_eq]
    exact (he.integrable_comp_emb e.measurableEmbedding).mpr hint_prod
  refine ⟨hint_final, ?_⟩
  calc ∫ s : Fin (M + 1) → ℝ,
        (s j₀) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS
      = ∫ s : Fin (M + 1) → ℝ, ((fun p : ℝ × (Fin M → ℝ) ↦ (p.1) ^ 2 * gRest p.2) ∘ e) s ∂μS := by
          rw [hprod_eq]
    _ = ∫ p : ℝ × (Fin M → ℝ), (p.1) ^ 2 * gRest p.2
          ∂((ProbabilityTheory.expMeasure 1).prod
            (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1)) :=
          he.integral_comp e.measurableEmbedding (fun p : ℝ × (Fin M → ℝ) ↦ (p.1) ^ 2 * gRest p.2)
    _ = (∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.expMeasure 1)) *
          ∫ u : Fin M → ℝ, gRest u
            ∂(Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1) :=
          integral_prod_mul (fun x : ℝ ↦ x ^ 2) gRest
    _ = 2 * ∫ p : ℝ × (Fin M → ℝ), gRest p.2
          ∂((ProbabilityTheory.expMeasure 1).prod
            (Measure.pi fun _ : Fin M ↦ ProbabilityTheory.expMeasure 1)) := by
          rw [integral_expMeasure_one_sq, integral_fun_snd (f := gRest)]
          simp [Measure.real]
    _ = 2 * ∫ s : Fin (M + 1) → ℝ,
          ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS := by
          have hint_eq := he.integral_comp e.measurableEmbedding
            (fun p : ℝ × (Fin M → ℝ) ↦ gRest p.2)
          simp_rw [← hg_eq] at hint_eq
          exact congrArg (2 * ·) hint_eq.symm

/-- **Proposition B.1 (`\label{prop:variance-regularizer}`, `appendix/design_proof.tex:12-20`):**
For i.i.d. exponential scalings `s ~ Exp(1)^N` and any `n < N`,
`𝔼_s[𝔼_{y ~ P_n} ‖y - x̄_n‖^2] ≤ ∑ t ≤ n, expO2NCVarianceCoeff β n t * 𝔼_s[‖Δ_t‖^2]`. -/
theorem expO2NCOutputDist_variance_le
    [MeasurableSpace E] [MeasurableSingletonClass E] [BorelSpace E] [SecondCountableTopology E]
    {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : ℕ → Z) {N n : ℕ} (hnN : n < N)
    (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    (hgrad : ∀ k : ℕ, Measurable (fun x : E ↦ gradEst x (z k)))
    (hint : ∀ t < N, Integrable (fun s : Fin N → ℝ ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z t‖ ^ 2)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)) :
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    ∫ s : Fin N → ℝ, (∫ y : E, ‖y - expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n‖ ^ 2
      ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate ocoStep gradEst x₀ (sExt s) z (i + 1)) β n))
      ∂μS ≤
      ∑ t ∈ Finset.range (n + 1),
        expO2NCVarianceCoeff β n t *
          ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS := by
  intro μS sExt
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  let lhsFn : (Fin N → ℝ) → ℝ := fun s ↦
    ∫ y : E, ‖y - expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n‖ ^ 2
      ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate ocoStep gradEst x₀ (sExt s) z (i + 1)) β n)
  let rhsTerm : ℕ → (Fin N → ℝ) → ℝ := fun t s ↦
    (expO2NCVarianceCoeff β n t / 2) *
      ((sExt s t) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2)
  have hlhs_eq : lhsFn = fun s ↦ ∑ i ∈ Finset.range (n + 1),
      expO2NCWeight β n i * ‖expO2NCIterate ocoStep gradEst x₀ (sExt s) z (i + 1) -
        expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n‖ ^ 2 := by
    ext s
    change ∫ y : E, ‖y - expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n‖ ^ 2
      ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate ocoStep gradEst x₀ (sExt s) z (i + 1)) β n) = _
    rw [integral_expO2NCOutputDist _ hβ0 hβ1 n]
    simp only [smul_eq_mul]
  have hmeas_iter : ∀ i : ℕ, Measurable (fun s : Fin N → ℝ ↦
      expO2NCIterate ocoStep gradEst x₀ (sExt s) z i) := fun i ↦
    (measurable_expO2NCIterate_and_action_fin ocoStep gradEst x₀ z hoco hgrad N i).1
  have hmeas_avg : Measurable (fun s : Fin N → ℝ ↦
      expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n) := by
    simp_rw [expO2NCAvg_def]
    exact Finset.measurable_sum _ fun i _ ↦ (hmeas_iter (i + 1)).const_smul _
  have hmeas_lhs : Measurable lhsFn := by
    rw [hlhs_eq]
    exact Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (Measurable.pow_const ((hmeas_iter (i + 1)).sub hmeas_avg).norm 2)
  have hint_term : ∀ t ∈ Finset.range (n + 1), Integrable (rhsTerm t) μS := by
    intro t ht
    have htN : t < N := (Finset.mem_range.mp ht).trans_le hnN
    have hsplit := integral_sq_mul_expO2NCAction_sq_expMeasure_pi ocoStep gradEst x₀ z hoco hgrad
      htN (hint t htN)
    have hcongr : rhsTerm t = fun s : Fin N → ℝ ↦
        (expO2NCVarianceCoeff β n t / 2) *
          ((s ⟨t, htN⟩) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2) := by
      ext s
      dsimp only [rhsTerm, sExt]
      rw [dite_eq_left htN]
    rw [hcongr]
    exact hsplit.1.const_mul _
  have hsub : ∀ S : Finset ℕ, (∀ t ∈ S, Integrable (rhsTerm t) μS) →
      Integrable (fun s ↦ ∑ t ∈ S, rhsTerm t s) μS := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact integrable_zero _ _ _
    | @insert a S ha ih =>
        intro hS
        have h1 := hS a (Finset.mem_insert_self a S)
        have h2 := ih fun t ht ↦ hS t (Finset.mem_insert_of_mem ht)
        simp_rw [Finset.sum_insert ha]
        exact h1.add h2
  have hint_sum : Integrable (fun s ↦ ∑ t ∈ Finset.range (n + 1), rhsTerm t s) μS :=
    hsub _ hint_term
  have hpt : ∀ s : Fin N → ℝ, lhsFn s ≤ ∑ t ∈ Finset.range (n + 1), rhsTerm t s := fun s ↦
    expO2NCOutputDist_variance_le_pointwise ocoStep gradEst x₀ hβ0 hβ1 (sExt s) z n
  have hint_lhs : Integrable lhsFn μS := by
    refine hint_sum.mono' hmeas_lhs.aestronglyMeasurable (Eventually.of_forall fun s ↦ ?_)
    have hnn : 0 ≤ lhsFn s := by
      dsimp only [lhsFn]
      exact integral_nonneg fun _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnn]
    exact hpt s
  have hint_swap : ∀ S : Finset ℕ, (∀ t ∈ S, Integrable (rhsTerm t) μS) →
      ∫ s : Fin N → ℝ, ∑ t ∈ S, rhsTerm t s ∂μS = ∑ t ∈ S, ∫ s : Fin N → ℝ, rhsTerm t s ∂μS := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | @insert a S ha ih =>
        intro hS
        have h1 := hS a (Finset.mem_insert_self a S)
        have h2_int := hsub S fun t ht ↦ hS t (Finset.mem_insert_of_mem ht)
        simp_rw [Finset.sum_insert ha]
        rw [integral_add h1 h2_int, ih fun t ht ↦ hS t (Finset.mem_insert_of_mem ht)]
  calc ∫ s : Fin N → ℝ, lhsFn s ∂μS
      ≤ ∫ s : Fin N → ℝ, ∑ t ∈ Finset.range (n + 1), rhsTerm t s ∂μS :=
          integral_mono hint_lhs hint_sum hpt
    _ = ∑ t ∈ Finset.range (n + 1), ∫ s : Fin N → ℝ, rhsTerm t s ∂μS :=
          hint_swap _ hint_term
    _ = ∑ t ∈ Finset.range (n + 1),
          expO2NCVarianceCoeff β n t *
            ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have htN : t < N := (Finset.mem_range.mp ht).trans_le hnN
          have hsplit := integral_sq_mul_expO2NCAction_sq_expMeasure_pi ocoStep gradEst x₀ z hoco
            hgrad htN (hint t htN)
          have hcongr : rhsTerm t = fun s : Fin N → ℝ ↦
              (expO2NCVarianceCoeff β n t / 2) *
                ((s ⟨t, htN⟩) ^ 2 * ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2) := by
            ext s
            dsimp only [rhsTerm, sExt]
            rw [dite_eq_left htN]
          rw [hcongr, integral_const_mul, hsplit.2]
          ring

/-- **Lemma 3.2 (`\label{lem:variance-regularizer}`, `o2nc.tex:147-152`):**
Summing Proposition B.1 over `n ∈ range N` and applying Proposition B.2 gives
`𝔼_s[∑_{n=0}^{N-1} 𝔼_{y ~ P_n} ‖y - x̄_n‖^2] ≤ ∑_{t=0}^{N-1} (12 / (1 - β)^2) * 𝔼_s[‖Δ_t‖^2]`. -/
theorem sum_expO2NCOutputDist_variance_le
    [MeasurableSpace E] [MeasurableSingletonClass E] [BorelSpace E] [SecondCountableTopology E]
    {Z : Type*} (ocoStep : (t : ℕ) → (Fin t → E) → E) (gradEst : E → Z → E) (x₀ : E)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) (z : ℕ → Z) (N : ℕ)
    (hoco : ∀ k : ℕ, Measurable (ocoStep k))
    (hgrad : ∀ k : ℕ, Measurable (fun x : E ↦ gradEst x (z k)))
    (hint : ∀ t < N, Integrable (fun s : Fin N → ℝ ↦
      ‖expO2NCAction ocoStep gradEst x₀
        (fun k ↦ if hk : k < N then s ⟨k, hk⟩ else 0) z t‖ ^ 2)
      (Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1)) :
    let μS : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
    let sExt : (Fin N → ℝ) → ℕ → ℝ := fun s k ↦ if hk : k < N then s ⟨k, hk⟩ else 0
    ∑ n ∈ Finset.range N,
      ∫ s : Fin N → ℝ, (∫ y : E, ‖y - expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n‖ ^ 2
        ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate ocoStep gradEst x₀ (sExt s) z (i + 1)) β n))
        ∂μS ≤
      ∑ t ∈ Finset.range N,
        (12 / (1 - β) ^ 2) *
          ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS := by
  intro μS sExt
  have hstep_n : ∑ n ∈ Finset.range N,
        ∫ s : Fin N → ℝ, (∫ y : E, ‖y - expO2NCAvg ocoStep gradEst x₀ β (sExt s) z n‖ ^ 2
          ∂(expO2NCOutputDist (fun i ↦ expO2NCIterate ocoStep gradEst x₀ (sExt s) z (i + 1)) β n))
          ∂μS ≤
      ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        expO2NCVarianceCoeff β n t *
          ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS :=
    Finset.sum_le_sum fun n hn ↦
      expO2NCOutputDist_variance_le ocoStep gradEst x₀ hβ0 hβ1 z (Finset.mem_range.mp hn)
        hoco hgrad hint
  -- Swap `n ∈ range N` and `t ∈ range (n + 1)` into `t ∈ range N` and `n ∈ Ico t N`
  have hswap : ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1),
        expO2NCVarianceCoeff β n t *
          ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS =
      ∑ t ∈ Finset.range N,
        (∑ n ∈ Finset.Ico t N, expO2NCVarianceCoeff β n t) *
          ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS := by
    let term : ℕ → ℕ → ℝ := fun n t ↦
      expO2NCVarianceCoeff β n t *
        ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS
    let Tset := (Finset.range N ×ˢ Finset.range N).filter (fun p ↦ p.2 ≤ p.1)
    have hlhs_T : ∑ n ∈ Finset.range N, ∑ t ∈ Finset.range (n + 1), term n t =
        ∑ p ∈ Tset, term p.1 p.2 := by
      simp only [Tset, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnN : n < N := Finset.mem_range.mp hn
      have hfilt : (Finset.range N).filter (fun t ↦ t ≤ n) = Finset.range (n + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [← Finset.sum_filter, hfilt]
    have hrhs_T : ∑ t ∈ Finset.range N, (∑ n ∈ Finset.Ico t N, expO2NCVarianceCoeff β n t) *
          ∫ s : Fin N → ℝ, ‖expO2NCAction ocoStep gradEst x₀ (sExt s) z t‖ ^ 2 ∂μS =
        ∑ p ∈ Tset, term p.1 p.2 := by
      have hswap_prod : ∑ p ∈ Tset, term p.1 p.2 =
          ∑ t ∈ Finset.range N, ∑ n ∈ Finset.Ico t N, term n t := by
        simp only [Tset, Finset.sum_filter, Finset.sum_product]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hfilt : (Finset.range N).filter (fun n ↦ t ≤ n) = Finset.Ico t N := by
          ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
        rw [← Finset.sum_filter, hfilt]
      rw [hswap_prod]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [Finset.sum_mul]
    rw [hlhs_T, hrhs_T]
  refine hstep_n.trans (hswap ▸ Finset.sum_le_sum fun t _ ↦ ?_)
  refine mul_le_mul_of_nonneg_right (sum_expO2NCVarianceCoeff_le hβ0 hβ1 N t) ?_
  exact integral_nonneg fun _ ↦ sq_nonneg _

end VarianceRegularizer
end Papers.arxiv_2405_09742
end
end
