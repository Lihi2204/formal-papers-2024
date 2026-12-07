module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
   Zhang, George Em Karniadakis, "Tackling the Curse of Dimensionality in Fractional and
   Tempered Fractional PDEs with Physics-Informed Neural Networks", arXiv:2406.11708,
   https://arxiv.org/abs/2406.11708, DOI: https://doi.org/10.1016/j.cma.2024.117448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.Substantial
public import PaperLib.Analysis.OrthogonalPolynomials.JacobiQuadrature
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Time-Fractional and Time-Tempered Caputo Operators, Beta Expectations, and Gauss–Jacobi Quadrature

Develops the time-fractional and time-tempered Caputo calculus, integration-by-parts Beta
expectation representations, rescaled Gauss–Jacobi quadrature rules, and inverse-problem importance
sampling and logistic-sigmoid order parameterization from Zheyuan Hu, Kenji Kawaguchi, Zhongqiang
Zhang, and George Em Karniadakis, *Tackling the Curse of Dimensionality in Fractional and Tempered
Fractional PDEs with Physics-Informed Neural Networks* (`arXiv:2406.11708v1`), in Lean under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_11708.temperedCaputoIntegral`,
  `Papers.arxiv_2406_11708.temperedCaputoConj`,
  `Papers.arxiv_2406_11708.ofReal_temperedCaputoConj`,
  `Papers.arxiv_2406_11708.temperedCaputoConj_eq_re_caputoSubstantialDeriv`,
  `Papers.arxiv_2406_11708.temperedCaputoIntegral_lam_zero`,
  `Papers.arxiv_2406_11708.temperedCaputoConj_lam_zero`,
  `Papers.arxiv_2406_11708.temperedCaputoConj_eq_temperedCaputoIntegral_add`,
  `Papers.arxiv_2406_11708.temperedCaputoIntegral_lt_temperedCaputoConj_id`,
  `Papers.arxiv_2406_11708.temperedCaputoIntegral_ne_temperedCaputoConj`,
  `Papers.arxiv_2406_11708.temperedCaputoIntegral_ne_temperedCaputoConj_half`.
- `Papers.arxiv_2406_11708.one_lt_gamma_of_mem_Ioo`,
  `Papers.arxiv_2406_11708.unnormalizedCaputoExpectation`,
  `Papers.arxiv_2406_11708.unnormalizedCaputoIntegral`,
  `Papers.arxiv_2406_11708.unnormalizedCaputoExpectation_eq_unnormalizedCaputoIntegral`,
  `Papers.arxiv_2406_11708.caputoDeriv_ne_unnormalizedCaputoExpectation`,
  `Papers.arxiv_2406_11708.caputoDeriv_ne_unnormalizedCaputoIntegral`,
  `Papers.arxiv_2406_11708.caputoDeriv_eq_div_gamma_mul_integral_Ioo`,
  `Papers.arxiv_2406_11708.caputoDeriv_eq_div_gamma_mul_unit_integral`,
  `Papers.arxiv_2406_11708.caputoDeriv_eq_betaMeasure_expectation`.
- `Papers.arxiv_2406_11708.caputoQuadNode`, `Papers.arxiv_2406_11708.caputoQuadWeight`,
  `Papers.arxiv_2406_11708.caputoGaussJacobiApprox`,
  `Papers.arxiv_2406_11708.caputoQuadNode_mem_Ioo`,
  `Papers.arxiv_2406_11708.caputoQuadWeight_pos`,
  `Papers.arxiv_2406_11708.sum_caputoQuadWeight`,
  `Papers.arxiv_2406_11708.integral_Ioo_rpow_neg_mul_poly_eq_sum_caputoQuad`,
  `Papers.arxiv_2406_11708.caputoGaussJacobiApprox_poly_eq_caputoDeriv`.
- `Papers.arxiv_2406_11708.caputoDeriv_eq_importanceSampling_betaMeasure`,
  `Papers.arxiv_2406_11708.caputoDeriv_sigmoidOrderParam_eq_importanceSampling`,
  `Papers.arxiv_2406_11708.logisticSigmoid`, `Papers.arxiv_2406_11708.sigmoidOrderParam`,
  `Papers.arxiv_2406_11708.sigmoidOrderParam_mem_Ioo`,
  `Papers.arxiv_2406_11708.strictMono_sigmoidOrderParam`,
  `Papers.arxiv_2406_11708.bijOn_sigmoidOrderParam`,
  `Papers.arxiv_2406_11708.contDiff_sigmoidOrderParam`,
  `Papers.arxiv_2406_11708.sigmoidOrderParam_zero`.

## Source correspondence

- Eq. (4) (`0_main_tfPINN.tex`, lines 173–178, 343):
  `temperedCaputoIntegral`, `temperedCaputoConj`, `ofReal_temperedCaputoConj`,
  `temperedCaputoIntegral_lam_zero`, `temperedCaputoConj_lam_zero`,
  `temperedCaputoConj_eq_temperedCaputoIntegral_add`,
  `temperedCaputoIntegral_ne_temperedCaputoConj`.
- Eq. (17) (`0_main_tfPINN.tex`, lines 297–307):
  `one_lt_gamma_of_mem_Ioo`, `unnormalizedCaputoExpectation`,
  `caputoDeriv_ne_unnormalizedCaputoExpectation`, `caputoDeriv_eq_betaMeasure_expectation`.
- Eq. (24) (`0_main_tfPINN.tex`, lines 377–382):
  `unnormalizedCaputoIntegral`, `caputoDeriv_ne_unnormalizedCaputoIntegral`,
  `caputoDeriv_eq_div_gamma_mul_integral_Ioo`, `caputoDeriv_eq_div_gamma_mul_unit_integral`.
- Eq. (25) (`0_main_tfPINN.tex`, lines 383–385):
  `caputoQuadNode`, `caputoQuadWeight`, `caputoGaussJacobiApprox`, `caputoQuadNode_mem_Ioo`,
  `caputoQuadWeight_pos`, `sum_caputoQuadWeight`,
  `integral_Ioo_rpow_neg_mul_poly_eq_sum_caputoQuad`,
  `caputoGaussJacobiApprox_poly_eq_caputoDeriv`.
- Appendix B.1 (`0_main_tfPINN.tex`, lines 691–719):
  `caputoDeriv_eq_importanceSampling_betaMeasure`, `logisticSigmoid`, `sigmoidOrderParam`,
  `sigmoidOrderParam_mem_Ioo`, `strictMono_sigmoidOrderParam`, `bijOn_sigmoidOrderParam`,
  `contDiff_sigmoidOrderParam`, `sigmoidOrderParam_zero`,
  `caputoDeriv_sigmoidOrderParam_eq_importanceSampling`.

## Formalization Notes

Two statement discrepancies in `arXiv:2406.11708v1` (`0_main_tfPINN.tex`) are documented with
compiling counterexamples and repaired identities:

1. **Missing $\lambda$-shift term in Eq. (4) (lines 175
   and 343)**: differentiating $\tau \mapsto \mathrm{e}^{\lambda \tau} f(\tau)$ inside
   $\mathrm{e}^{-\lambda t} \, {}^C D_{0^+}^\gamma(\mathrm{e}^{\lambda \cdot} f)(t)$ adds
   $\frac{\lambda}{\Gamma(1 - \gamma)} \int_0^t \mathrm{e}^{-\lambda(t - \tau)}
   (t - \tau)^{-\gamma} f(\tau)\,\mathrm{d}\tau$
   (`temperedCaputoConj_eq_temperedCaputoIntegral_add`), which is nonzero on $f = \mathrm{id}$
   ($f(0) = 0$) for $\gamma < 1$, $\lambda > 0$, $t > 0$
   (`temperedCaputoIntegral_ne_temperedCaputoConj`).
2. **Omitted $\Gamma(1 - \gamma)^{-1}$ normalization in Eq. (17), Eqs. (24)–(25),
   and Appendix B.1 (lines 300, 380–383, 700–712)**: since
   $1 < \Gamma(1 - \gamma)$ for $0 < \gamma < 1$ (`one_lt_gamma_of_mem_Ioo`), the unnormalized
   expressions disagree with `MeasureTheory.caputoDeriv` on $f = \mathrm{id}$
   (`caputoDeriv_ne_unnormalizedCaputoExpectation`, `caputoDeriv_ne_unnormalizedCaputoIntegral`);
   restoring $\Gamma(1 - \gamma)^{-1}$ yields `caputoDeriv_eq_betaMeasure_expectation`,
   `caputoDeriv_eq_div_gamma_mul_unit_integral`, `caputoGaussJacobiApprox_poly_eq_caputoDeriv`,
   and `caputoDeriv_eq_importanceSampling_betaMeasure`.
-/

public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set
open scoped ContDiff ENNReal Topology

namespace Papers.arxiv_2406_11708

/-! ### Section 1: Time-Tempered Caputo Fractional Derivatives and Leibniz Shift -/

/-- Direct time-tempered Caputo fractional integral-differential operator
$\frac{1}{\Gamma(1 - \gamma)} \int_{(0, t)} \mathrm{e}^{-\lambda(t - \tau)} (t - \tau)^{-\gamma}
f'(\tau)\,\mathrm{d}\tau$. -/
noncomputable def temperedCaputoIntegral (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - γ))⁻¹ *
    ∫ τ in Ioo 0 t, Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * deriv f τ
lemma temperedCaputoIntegral_def (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoIntegral γ lam f t = (Real.Gamma (1 - γ))⁻¹ *
      ∫ τ in Ioo 0 t, Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * deriv f τ := by
  unfold temperedCaputoIntegral; rfl

/-- Exponentially conjugated Caputo substantial derivative
$\mathrm{e}^{-\lambda t} \, ({}^C D_{0^+}^\gamma (\tau \mapsto
\mathrm{e}^{\lambda \tau} f(\tau)))(t)$ for real-valued profiles. -/
noncomputable def temperedCaputoConj (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-lam * t) * caputoDeriv γ 0 (fun τ ↦ Real.exp (lam * τ) * f τ) t
lemma temperedCaputoConj_def (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoConj γ lam f t =
      Real.exp (-lam * t) * caputoDeriv γ 0 (fun τ ↦ Real.exp (lam * τ) * f τ) t := by
  unfold temperedCaputoConj; rfl

@[grind =] theorem temperedCaputoIntegral_of_le {γ lam t : ℝ} (ht : t ≤ 0) (f : ℝ → ℝ) :
    temperedCaputoIntegral γ lam f t = 0 := by
  rw [temperedCaputoIntegral_def, Ioo_eq_empty_of_le ht, setIntegral_empty, mul_zero]
@[simp, grind =] theorem temperedCaputoIntegral_at_zero (γ lam : ℝ) (f : ℝ → ℝ) :
    temperedCaputoIntegral γ lam f 0 = 0 := temperedCaputoIntegral_of_le le_rfl f
@[simp] theorem temperedCaputoIntegral_const (γ lam c t : ℝ) :
    temperedCaputoIntegral γ lam (fun _ ↦ c) t = 0 := by simp [temperedCaputoIntegral_def]
@[simp, grind =] theorem temperedCaputoIntegral_zero (γ lam t : ℝ) :
    temperedCaputoIntegral γ lam 0 t = 0 := temperedCaputoIntegral_const γ lam 0 t
@[simp, grind =] theorem temperedCaputoIntegral_const_smul (γ lam c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoIntegral γ lam (c • f) t = c * temperedCaputoIntegral γ lam f t := by
  rw [temperedCaputoIntegral_def, temperedCaputoIntegral_def]
  have hd : deriv (c • f) = fun τ ↦ c * deriv f τ := funext fun _ ↦ deriv_const_mul_field c
  have hcongr : (fun τ ↦ Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * deriv (c • f) τ) =
      fun τ ↦ c * (Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * deriv f τ) := by
    ext τ; rw [hd]; ring
  rw [hcongr, integral_const_mul]; ring
@[simp, grind =] theorem temperedCaputoIntegral_neg (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoIntegral γ lam (-f) t = -temperedCaputoIntegral γ lam f t := by
  simpa using temperedCaputoIntegral_const_smul γ lam (-1) f t

/-- At zero tempering $\lambda = 0$, `temperedCaputoIntegral` reduces unconditionally to
`MeasureTheory.caputoDeriv`. -/
@[simp, grind =] theorem temperedCaputoIntegral_lam_zero (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoIntegral γ 0 f t = caputoDeriv γ 0 f t := by
  rw [temperedCaputoIntegral_def, caputoDeriv_def, riemannLiouvilleIntegral_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, smul_eq_mul, show 1 - γ - 1 = -γ by ring]
  ring

@[grind =] theorem temperedCaputoConj_of_le {γ lam t : ℝ} (ht : t ≤ 0) (f : ℝ → ℝ) :
    temperedCaputoConj γ lam f t = 0 := by
  rw [temperedCaputoConj_def, caputoDeriv_def, riemannLiouvilleIntegral_of_le ht, mul_zero]
@[simp, grind =] theorem temperedCaputoConj_at_zero (γ lam : ℝ) (f : ℝ → ℝ) :
    temperedCaputoConj γ lam f 0 = 0 := temperedCaputoConj_of_le le_rfl f
@[simp, grind =] theorem temperedCaputoConj_zero (γ lam t : ℝ) :
    temperedCaputoConj γ lam 0 t = 0 := by
  rw [temperedCaputoConj_def, show (fun τ : ℝ ↦ Real.exp (lam * τ) * (0 : ℝ → ℝ) τ) = fun _ ↦ 0
    from funext fun _ ↦ mul_zero _, caputoDeriv_const, mul_zero]
@[simp, grind =] theorem temperedCaputoConj_const_smul (γ lam c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoConj γ lam (c • f) t = c * temperedCaputoConj γ lam f t := by
  rw [temperedCaputoConj_def, temperedCaputoConj_def, caputoDeriv_def, caputoDeriv_def]
  have hfn : (fun τ : ℝ ↦ Real.exp (lam * τ) * (c • f) τ) =
      fun τ : ℝ ↦ c * (Real.exp (lam * τ) * f τ) := funext fun _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hd : deriv (fun τ : ℝ ↦ c * (Real.exp (lam * τ) * f τ)) =
      c • deriv (fun τ : ℝ ↦ Real.exp (lam * τ) * f τ) := funext fun _ ↦ deriv_const_mul_field c
  rw [hfn, hd, riemannLiouvilleIntegral_const_smul, smul_eq_mul]; ring
@[simp, grind =] theorem temperedCaputoConj_neg (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoConj γ lam (-f) t = -temperedCaputoConj γ lam f t := by
  simpa using temperedCaputoConj_const_smul γ lam (-1) f t

/-- At zero tempering $\lambda = 0$, `temperedCaputoConj` reduces unconditionally to
`MeasureTheory.caputoDeriv`. -/
@[simp, grind =] theorem temperedCaputoConj_lam_zero (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoConj γ 0 f t = caputoDeriv γ 0 f t := by simp [temperedCaputoConj_def]
/-- `temperedCaputoConj` annihilates exponentially tempered constants $\tau \mapsto
\mathrm{e}^{-\lambda \tau} c$. -/
@[simp] theorem temperedCaputoConj_exp_neg_mul (γ lam c t : ℝ) :
    temperedCaputoConj γ lam (fun τ ↦ Real.exp (-(lam * τ)) * c) t = 0 := by
  rw [temperedCaputoConj_def]
  have hfn : (fun τ : ℝ ↦ Real.exp (lam * τ) * (Real.exp (-(lam * τ)) * c)) = fun _ ↦ c := by
    ext τ
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  rw [hfn, caputoDeriv_const, mul_zero]

private lemma deriv_complex_ofReal (g : ℝ → ℝ) (s : ℝ) :
    deriv (fun u : ℝ ↦ (g u : ℂ)) s = Complex.ofReal (deriv g s) := by
  by_cases hd : DifferentiableAt ℝ g s
  · exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt).deriv
  · have hnd : ¬ DifferentiableAt ℝ (fun u : ℝ ↦ (g u : ℂ)) s := fun hc ↦
      hd (Complex.reCLM.differentiableAt.comp s hc)
    rw [deriv_zero_of_not_differentiableAt hnd, deriv_zero_of_not_differentiableAt hd,
      Complex.ofReal_zero]

/-- Exact complexification bridge from `temperedCaputoConj` to
`MeasureTheory.caputoSubstantialDeriv`. -/
theorem ofReal_temperedCaputoConj (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    (temperedCaputoConj γ lam f t : ℂ) =
      caputoSubstantialDeriv γ (lam : ℂ) (fun τ ↦ (f τ : ℂ)) t := by
  rw [temperedCaputoConj_def, caputoSubstantialDeriv_def, caputoDeriv_def, caputoDeriv_def,
    riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hfn : (fun s : ℝ ↦ Complex.exp ((lam : ℂ) * (s : ℂ)) * (f s : ℂ)) =
      fun s : ℝ ↦ ((Real.exp (lam * s) * f s : ℝ) : ℂ) := by ext s; simp [Complex.ofReal_exp]
  rw [hfn, funext (deriv_complex_ofReal (fun u ↦ Real.exp (lam * u) * f u))]
  have hint : (∫ s in Ioo 0 t, (((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) •
          Complex.ofReal (deriv (fun u : ℝ ↦ Real.exp (lam * u) * f u) s))) =
      Complex.ofReal (∫ s in Ioo 0 t, ((t - s) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) •
          deriv (fun u : ℝ ↦ Real.exp (lam * u) * f u) s) := by
    rw [← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      simp [Complex.real_smul, smul_eq_mul]
  rw [hint, Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring

/-- Real-part projection bridge from `MeasureTheory.caputoSubstantialDeriv` to
`temperedCaputoConj`. -/
theorem temperedCaputoConj_eq_re_caputoSubstantialDeriv (γ lam : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    temperedCaputoConj γ lam f t =
      (caputoSubstantialDeriv γ (lam : ℂ) (fun τ ↦ (f τ : ℂ)) t).re := by
  rw [← ofReal_temperedCaputoConj, Complex.ofReal_re]

private lemma integrableOn_exp_rpow_mul_of_continuousOn {γ lam t : ℝ} {g : ℝ → ℝ}
    (hγ1 : γ < 1) (hg : ContinuousOn g (Icc 0 t)) :
    IntegrableOn (fun τ ↦ Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * g τ) (Ioo 0 t) := by
  have hexp : ContinuousOn (fun τ : ℝ ↦ Real.exp (-lam * (t - τ)) * g τ) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
      ).continuousOn.mul hg
  have hrl := (riemannLiouvilleIntegrable_iff.mp <|
    ContinuousOn.riemannLiouvilleIntegrable (α := 1 - γ) (a := 0) (x := t) (by linarith) hexp)
  have hG : Real.Gamma (1 - γ) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  refine IntegrableOn.congr_fun (hrl.const_mul (Real.Gamma (1 - γ)))
    (fun τ _ ↦ ?_) measurableSet_Ioo
  simp only [smul_eq_mul, show 1 - γ - 1 = -γ by ring]; field_simp [hG]

/-- **Repaired tempered Caputo Leibniz relation**: for $\gamma < 1$, $t > 0$, and
$f \in C^1([0, t])$, `temperedCaputoConj` equals `temperedCaputoIntegral` plus the lower-order
tempering shift $\frac{\lambda}{\Gamma(1 - \gamma)} \int_{(0, t)} \mathrm{e}^{-\lambda(t - \tau)}
(t - \tau)^{-\gamma} f(\tau)\,\mathrm{d}\tau$. -/
theorem temperedCaputoConj_eq_temperedCaputoIntegral_add {γ lam t : ℝ} {f : ℝ → ℝ}
    (hγ1 : γ < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    temperedCaputoConj γ lam f t = temperedCaputoIntegral γ lam f t +
      lam / Real.Gamma (1 - γ) *
        ∫ τ in Ioo 0 t, Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * f τ := by
  let g : ℝ → ℝ := derivWithin f (Icc 0 t)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
  have hg_eq : ∀ τ ∈ Ioo 0 t, g τ = deriv f τ := fun τ hτ ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)
  have hf_diff : ∀ τ ∈ Ioo 0 t, DifferentiableAt ℝ f τ := fun τ hτ ↦
    (hf.contDiffAt (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt one_ne_zero
  have hint_g : IntegrableOn
      (fun τ ↦ Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * deriv f τ) (Ioo 0 t) :=
    (integrableOn_exp_rpow_mul_of_continuousOn (lam := lam) hγ1 hg_cont).congr_fun
      (fun τ hτ ↦ by dsimp only; rw [hg_eq τ hτ]) measurableSet_Ioo
  have hint_f : IntegrableOn
      (fun τ ↦ Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * f τ) (Ioo 0 t) :=
    integrableOn_exp_rpow_mul_of_continuousOn hγ1 hf.continuousOn
  rw [temperedCaputoConj_def, caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
  have hcongr : ∫ τ in Ioo 0 t, Real.exp (-lam * t) *
        (((t - τ) ^ (1 - γ - 1) / Real.Gamma (1 - γ)) •
          deriv (fun u ↦ Real.exp (lam * u) * f u) τ) =
      ∫ τ in Ioo 0 t,
        ((Real.Gamma (1 - γ))⁻¹ * (Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * deriv f τ) +
        lam / Real.Gamma (1 - γ) * (Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * f τ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (lam * u)) (lam * Real.exp (lam * τ)) τ := by
      simpa [mul_comm, mul_one] using ((hasDerivAt_id τ).const_mul lam).exp
    have hprod_d : deriv (fun u : ℝ ↦ Real.exp (lam * u) * f u) τ =
        lam * Real.exp (lam * τ) * f τ + Real.exp (lam * τ) * deriv f τ :=
      (hexp_d.mul (hf_diff τ hτ).hasDerivAt).deriv
    have hexp_sub : Real.exp (-lam * t) * Real.exp (lam * τ) = Real.exp (-lam * (t - τ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hprod_d, smul_eq_mul, show 1 - γ - 1 = -γ by ring]
    calc Real.exp (-lam * t) * ((t - τ) ^ (-γ) / Real.Gamma (1 - γ) *
            (lam * Real.exp (lam * τ) * f τ + Real.exp (lam * τ) * deriv f τ))
        = (Real.Gamma (1 - γ))⁻¹ *
            ((Real.exp (-lam * t) * Real.exp (lam * τ)) * (t - τ) ^ (-γ) * deriv f τ) +
          lam / Real.Gamma (1 - γ) *
            ((Real.exp (-lam * t) * Real.exp (lam * τ)) * (t - τ) ^ (-γ) * f τ) := by ring
      _ = _ := by rw [hexp_sub]
  rw [hcongr, integral_add (hint_g.const_mul _) (hint_f.const_mul _),
    integral_const_mul, integral_const_mul, ← temperedCaputoIntegral_def]

/-- Strict inequality on $f = \mathrm{id}$: for $\gamma < 1$, $\lambda > 0$, and $t > 0$,
`temperedCaputoIntegral γ lam id t < temperedCaputoConj γ lam id t`. -/
theorem temperedCaputoIntegral_lt_temperedCaputoConj_id {γ lam t : ℝ}
    (hγ1 : γ < 1) (hlam : 0 < lam) (ht : 0 < t) :
    temperedCaputoIntegral γ lam id t < temperedCaputoConj γ lam id t := by
  rw [temperedCaputoConj_eq_temperedCaputoIntegral_add hγ1 ht contDiffOn_id, lt_add_iff_pos_right]
  refine mul_pos (div_pos hlam (Real.Gamma_pos_of_pos (by linarith))) ?_
  let φ : ℝ → ℝ := fun τ ↦ Real.exp (-lam * (t - τ)) * (t - τ) ^ (-γ) * τ
  have hφ_int : IntegrableOn φ (Ioo 0 t) :=
    integrableOn_exp_rpow_mul_of_continuousOn hγ1 continuousOn_id
  have hφ_pos : ∀ τ ∈ Ioo 0 t, 0 < φ τ := fun τ hτ ↦
    mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (sub_pos.mpr hτ.2) _)) hτ.1
  have hφ_nn : 0 ≤ᵐ[volume.restrict (Ioo 0 t)] φ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ using (hφ_pos τ hτ).le
  change 0 < ∫ τ in Ioo 0 t, φ τ
  rw [setIntegral_pos_iff_support_of_nonneg_ae hφ_nn hφ_int,
    inter_eq_right.mpr fun τ hτ ↦ Function.mem_support.mpr (hφ_pos τ hτ).ne',
    Real.volume_Ioo, sub_zero]
  exact ENNReal.ofReal_pos.mpr ht

/-- Non-equivalence of direct and conjugated time-tempered Caputo operators: for $\gamma < 1$,
$\lambda > 0$, and $t > 0$, the smooth profile $f = \mathrm{id}$ satisfies $f(0) = 0$ yet
`temperedCaputoIntegral γ lam id t ≠ temperedCaputoConj γ lam id t`. -/
theorem temperedCaputoIntegral_ne_temperedCaputoConj {γ lam t : ℝ}
    (hγ1 : γ < 1) (hlam : 0 < lam) (ht : 0 < t) :
    temperedCaputoIntegral γ lam id t ≠ temperedCaputoConj γ lam id t :=
  (temperedCaputoIntegral_lt_temperedCaputoConj_id hγ1 hlam ht).ne

/-- Concrete specialization at $\gamma = 1 / 2$, $\lambda = 1$, $t = 1$:
`temperedCaputoIntegral (1 / 2) 1 id 1 ≠ temperedCaputoConj (1 / 2) 1 id 1`. -/
theorem temperedCaputoIntegral_ne_temperedCaputoConj_half :
    temperedCaputoIntegral (1 / 2) 1 id 1 ≠ temperedCaputoConj (1 / 2) 1 id 1 :=
  temperedCaputoIntegral_ne_temperedCaputoConj (by norm_num) zero_lt_one zero_lt_one

/-! ### Section 2: Gamma Bound on `(0, 1)`, Integration by Parts, and Beta Expectations -/

/-- For every $x \in (0, 1)$, $1 < \Gamma(x)$. -/
theorem one_lt_gamma_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 1 < Real.Gamma x := by
  simpa only [Real.Gamma_one] using
    Real.Gamma_strictAntiOn_Ioc ⟨hx0, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1

/-- Literal unnormalized $\mathrm{Beta}(1 - \gamma, 1)$ expectation expression
$\frac{\gamma}{1 - \gamma} t^{1 - \gamma} \int \frac{f(t) - f(t - t\tau)}{t\tau}\,
\mathrm{d}\mathrm{Beta}(1 - \gamma, 1)(\tau) + \frac{f(t) - f(0)}{t^\gamma}$. -/
noncomputable def unnormalizedCaputoExpectation (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ / (1 - γ) * t ^ (1 - γ) *
    (∫ τ, (f t - f (t - t * τ)) / (t * τ) ∂betaMeasure (1 - γ) 1) + (f t - f 0) / t ^ γ
lemma unnormalizedCaputoExpectation_def (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoExpectation γ f t = γ / (1 - γ) * t ^ (1 - γ) *
      (∫ τ, (f t - f (t - t * τ)) / (t * τ) ∂betaMeasure (1 - γ) 1) + (f t - f 0) / t ^ γ := by
  unfold unnormalizedCaputoExpectation; rfl

/-- Literal unnormalized unit-interval integral expression
$\gamma t^{1 - \gamma} \int_{(0, 1)} \tau^{-\gamma} \frac{f(t) - f(t - t\tau)}{t\tau}\,
\mathrm{d}\tau + \frac{f(t) - f(0)}{t^\gamma}$. -/
noncomputable def unnormalizedCaputoIntegral (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  γ * t ^ (1 - γ) *
    (∫ τ in Ioo 0 1, τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ))) + (f t - f 0) / t ^ γ
lemma unnormalizedCaputoIntegral_def (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoIntegral γ f t = γ * t ^ (1 - γ) *
      (∫ τ in Ioo 0 1, τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ))) + (f t - f 0) / t ^ γ := by
  unfold unnormalizedCaputoIntegral; rfl

@[simp] theorem unnormalizedCaputoExpectation_const (γ c t : ℝ) :
    unnormalizedCaputoExpectation γ (fun _ ↦ c) t = 0 := by simp [unnormalizedCaputoExpectation_def]
@[simp, grind =] theorem unnormalizedCaputoExpectation_zero (γ t : ℝ) :
    unnormalizedCaputoExpectation γ 0 t = 0 := unnormalizedCaputoExpectation_const γ 0 t
@[simp, grind =] theorem unnormalizedCaputoExpectation_const_smul (γ c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoExpectation γ (c • f) t = c * unnormalizedCaputoExpectation γ f t := by
  rw [unnormalizedCaputoExpectation_def, unnormalizedCaputoExpectation_def]
  have hfn : (fun τ : ℝ ↦ ((c • f) t - (c • f) (t - t * τ)) / (t * τ)) =
      fun τ : ℝ ↦ c * ((f t - f (t - t * τ)) / (t * τ)) := by
    ext τ; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, integral_const_mul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem unnormalizedCaputoExpectation_neg (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoExpectation γ (-f) t = -unnormalizedCaputoExpectation γ f t := by
  simpa using unnormalizedCaputoExpectation_const_smul γ (-1) f t
@[simp] theorem unnormalizedCaputoIntegral_const (γ c t : ℝ) :
    unnormalizedCaputoIntegral γ (fun _ ↦ c) t = 0 := by simp [unnormalizedCaputoIntegral_def]
@[simp, grind =] theorem unnormalizedCaputoIntegral_zero (γ t : ℝ) :
    unnormalizedCaputoIntegral γ 0 t = 0 := unnormalizedCaputoIntegral_const γ 0 t
@[simp, grind =] theorem unnormalizedCaputoIntegral_const_smul (γ c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoIntegral γ (c • f) t = c * unnormalizedCaputoIntegral γ f t := by
  rw [unnormalizedCaputoIntegral_def, unnormalizedCaputoIntegral_def]
  have hfn : (fun τ : ℝ ↦ τ ^ (-γ) * (((c • f) t - (c • f) (t - t * τ)) / (t * τ))) =
      fun τ : ℝ ↦ c * (τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ))) := by
    ext τ; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, integral_const_mul]; simp only [Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem unnormalizedCaputoIntegral_neg (γ : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    unnormalizedCaputoIntegral γ (-f) t = -unnormalizedCaputoIntegral γ f t := by
  simpa using unnormalizedCaputoIntegral_const_smul γ (-1) f t

private lemma beta_sub_one_right {γ : ℝ} (hγ1 : γ < 1) :
    ProbabilityTheory.beta (1 - γ) 1 = 1 / (1 - γ) := by
  have hpos : 0 < 1 - γ := by linarith
  have hG : Real.Gamma (1 - γ) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hpos.ne']
  field_simp [hpos.ne', hG]

private lemma integral_betaMeasure_sub_one_right {γ : ℝ} (hγ1 : γ < 1) (g : ℝ → ℝ) :
    ∫ τ, g τ ∂betaMeasure (1 - γ) 1 = (1 - γ) * ∫ τ in Ioo 0 1, τ ^ (-γ) * g τ := by
  have hpos : 0 < 1 - γ := by linarith
  have hmeas : Measurable (betaPDF (1 - γ) 1) :=
    ENNReal.measurable_ofReal.comp (measurable_betaPDFReal (1 - γ) 1)
  rw [betaMeasure, integral_withDensity_eq_integral_toReal_smul hmeas
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hpt : (fun τ : ℝ ↦ (betaPDF (1 - γ) 1 τ).toReal • g τ) =
      (Ioo 0 1).indicator (fun τ ↦ (1 - γ) * (τ ^ (-γ) * g τ)) := by
    ext τ; simp only [smul_eq_mul, betaPDF, betaPDFReal]
    by_cases hτ : τ ∈ Ioo (0 : ℝ) 1
    · have hcond : 0 < τ ∧ τ < 1 := hτ
      have hpdf_nn : 0 ≤ 1 / ProbabilityTheory.beta (1 - γ) 1 * τ ^ (1 - γ - 1) *
          (1 - τ) ^ ((1 : ℝ) - 1) := by
        have hbp := betaPDFReal_pos hτ.1 hτ.2 hpos zero_lt_one
        rw [betaPDFReal, ite_eq_left hcond] at hbp; exact hbp.le
      rw [ite_eq_left hcond, indicator_of_mem hτ, ENNReal.toReal_ofReal hpdf_nn,
        beta_sub_one_right hγ1, one_div_one_div, show 1 - γ - 1 = -γ by ring,
        sub_self, Real.rpow_zero, mul_one, mul_assoc]
    · have hcond : ¬ (0 < τ ∧ τ < 1) := hτ
      rw [ite_eq_right hcond, indicator_of_notMem hτ, ENNReal.ofReal_zero, ENNReal.toReal_zero,
        zero_mul]
  rw [hpt, integral_indicator measurableSet_Ioo, integral_const_mul]

/-- For $\gamma < 1$, `unnormalizedCaputoExpectation` and `unnormalizedCaputoIntegral` agree
identically for every $f : \mathbb{R} \to \mathbb{R}$ and $t \in \mathbb{R}$. -/
theorem unnormalizedCaputoExpectation_eq_unnormalizedCaputoIntegral {γ : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hγ1 : γ < 1) : unnormalizedCaputoExpectation γ f t = unnormalizedCaputoIntegral γ f t := by
  have hne : 1 - γ ≠ 0 := by linarith
  rw [unnormalizedCaputoExpectation_def, unnormalizedCaputoIntegral_def,
    integral_betaMeasure_sub_one_right hγ1]
  congr 1; field_simp [hne]

/-- Closed-form evaluation of `unnormalizedCaputoIntegral` on $f = \mathrm{id}$ for $\gamma < 1$
and $t > 0$. -/
theorem unnormalizedCaputoIntegral_id {γ t : ℝ} (hγ1 : γ < 1) (ht : 0 < t) :
    unnormalizedCaputoIntegral γ id t = t ^ (1 - γ) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  rw [unnormalizedCaputoIntegral_def]
  have hint : ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * ((id t - id (t - t * τ)) / (t * τ)) =
      1 / (1 - γ) := by
    have hcongr : ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * ((id t - id (t - t * τ)) / (t * τ)) =
        ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) :=
      setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        dsimp only [id]; rw [sub_sub_self, div_self (mul_ne_zero ht.ne' hτ.1.ne'), mul_one]
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring, Real.one_rpow,
      Real.zero_rpow h1γ.ne', sub_zero]
  have htpow : (id t - id 0) / t ^ γ = t ^ (1 - γ) := by
    dsimp only [id]; rw [sub_zero, div_eq_mul_inv, ← Real.rpow_neg ht.le]
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, show (1 : ℝ) + -γ = 1 - γ by ring]
  rw [hint, htpow]; field_simp [h1γ.ne']; ring

/-- Closed-form evaluation of `unnormalizedCaputoExpectation` on $f = \mathrm{id}$ for $\gamma < 1$
and $t > 0$. -/
theorem unnormalizedCaputoExpectation_id {γ t : ℝ} (hγ1 : γ < 1) (ht : 0 < t) :
    unnormalizedCaputoExpectation γ id t = t ^ (1 - γ) / (1 - γ) := by
  rw [unnormalizedCaputoExpectation_eq_unnormalizedCaputoIntegral hγ1,
    unnormalizedCaputoIntegral_id hγ1 ht]

/-- Closed-form evaluation of `MeasureTheory.caputoDeriv` on $f = \mathrm{id}$ for $\gamma < 1$
and $t > 0$. -/
theorem caputoDeriv_id {γ t : ℝ} (hγ1 : γ < 1) (ht : 0 < t) :
    caputoDeriv γ 0 id t = t ^ (1 - γ) / ((1 - γ) * Real.Gamma (1 - γ)) := by
  have h1γ : 0 < 1 - γ := by linarith
  rw [caputoDeriv_def, show deriv (id : ℝ → ℝ) = fun _ ↦ (1 : ℝ) from funext fun _ ↦ deriv_id _,
    riemannLiouvilleIntegral_const h1γ ht.le 1, sub_zero, smul_eq_mul, mul_one,
    Real.Gamma_add_one h1γ.ne']

/-- Strict inequality on $f = \mathrm{id}$: for $0 < \gamma < 1$ and $t > 0$,
`MeasureTheory.caputoDeriv γ 0 id t < unnormalizedCaputoIntegral γ id t`. -/
theorem caputoDeriv_lt_unnormalizedCaputoIntegral_id {γ t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t) :
    caputoDeriv γ 0 id t < unnormalizedCaputoIntegral γ id t := by
  have h1γ : 0 < 1 - γ := by linarith
  rw [caputoDeriv_id hγ1 ht, unnormalizedCaputoIntegral_id hγ1 ht]
  exact div_lt_div_of_pos_left (Real.rpow_pos_of_pos ht _) h1γ
    (lt_mul_of_one_lt_right h1γ (one_lt_gamma_of_mem_Ioo h1γ (by linarith)))
/-- Discrepancy between `MeasureTheory.caputoDeriv` and `unnormalizedCaputoIntegral`: for all
$0 < \gamma < 1$ and $t > 0$, $f = \mathrm{id}$ ($f(0) = 0$) satisfies
`MeasureTheory.caputoDeriv γ 0 id t ≠ unnormalizedCaputoIntegral γ id t`. -/
theorem caputoDeriv_ne_unnormalizedCaputoIntegral {γ t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t) :
    caputoDeriv γ 0 id t ≠ unnormalizedCaputoIntegral γ id t :=
  (caputoDeriv_lt_unnormalizedCaputoIntegral_id hγ0 hγ1 ht).ne
/-- Strict inequality on $f = \mathrm{id}$: for $0 < \gamma < 1$ and $t > 0$,
`MeasureTheory.caputoDeriv γ 0 id t < unnormalizedCaputoExpectation γ id t`. -/
theorem caputoDeriv_lt_unnormalizedCaputoExpectation_id {γ t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t) :
    caputoDeriv γ 0 id t < unnormalizedCaputoExpectation γ id t := by
  rw [unnormalizedCaputoExpectation_eq_unnormalizedCaputoIntegral hγ1]
  exact caputoDeriv_lt_unnormalizedCaputoIntegral_id hγ0 hγ1 ht
/-- Discrepancy between `MeasureTheory.caputoDeriv` and `unnormalizedCaputoExpectation`: for all
$0 < \gamma < 1$ and $t > 0$, $f = \mathrm{id}$ ($f(0) = 0$) satisfies
`MeasureTheory.caputoDeriv γ 0 id t ≠ unnormalizedCaputoExpectation γ id t`. -/
theorem caputoDeriv_ne_unnormalizedCaputoExpectation {γ t : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (ht : 0 < t) :
    caputoDeriv γ 0 id t ≠ unnormalizedCaputoExpectation γ id t :=
  (caputoDeriv_lt_unnormalizedCaputoExpectation_id hγ0 hγ1 ht).ne

private lemma exists_lipschitz_sub_bound_of_contDiffOn {t : ℝ} {f : ℝ → ℝ}
    (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    ∃ M ≥ 0, ∀ s ∈ Icc 0 t, ‖f t - f (t - s)‖ ≤ M * s := by
  let g : ℝ → ℝ := derivWithin f (Icc 0 t)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl)
  refine ⟨M, (norm_nonneg (g 0)).trans (hM 0 ⟨le_rfl, ht.le⟩), fun s hs ↦ ?_⟩
  have hftc := intervalIntegral.integral_deriv_of_contDiffOn_Icc
    (hf.mono (Icc_subset_Icc (by linarith [hs.2]) le_rfl)) (by linarith [hs.1] : t - s ≤ t)
  rw [intervalIntegral.integral_of_le (by linarith [hs.1]), integral_Ioc_eq_integral_Ioo] at hftc
  rw [← hftc]
  have hvol : M * volume.real (Ioo (t - s) t) = M * s := by
    rw [Measure.real, Real.volume_Ioo, show t - (t - s) = s by ring, ENNReal.toReal_ofReal hs.1]
  refine (norm_setIntegral_le_of_norm_le_const measure_Ioo_lt_top fun u hu ↦ ?_).trans_eq hvol
  have hu_mem : u ∈ Ioo 0 t := ⟨by linarith [hs.2, hu.1], hu.2⟩
  rw [← derivWithin_of_mem_nhds (s := Icc 0 t) (Icc_mem_nhds hu_mem.1 hu_mem.2)]
  exact hM u (Ioo_subset_Icc_self hu_mem)

/-- **Repaired Caputo integration-by-parts representation on $(0, t)$**: for $\gamma < 1$,
$t > 0$, and $f \in C^1([0, t])$,
${}^C D_{0^+}^\gamma f(t) = \frac{1}{\Gamma(1 - \gamma)} \left(\gamma \int_{(0, t)} s^{-\gamma}
\frac{f(t) - f(t - s)}{s}\,\mathrm{d}s + \frac{f(t) - f(0)}{t^\gamma}\right)$. -/
theorem caputoDeriv_eq_div_gamma_mul_integral_Ioo {γ t : ℝ} {f : ℝ → ℝ}
    (hγ1 : γ < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv γ 0 f t = (Real.Gamma (1 - γ))⁻¹ *
      (γ * (∫ s in Ioo 0 t, s ^ (-γ) * ((f t - f (t - s)) / s)) + (f t - f 0) / t ^ γ) := by
  obtain ⟨M, _, hlip⟩ := exists_lipschitz_sub_bound_of_contDiffOn ht hf
  let g : ℝ → ℝ := derivWithin f (Icc 0 t)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc ht) le_rfl
  have hg_eq : ∀ u ∈ Ioo 0 t, g u = deriv f u := fun u hu ↦
    derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)
  have hf_diff : ∀ u ∈ Ioo 0 t, DifferentiableAt ℝ f u := fun u hu ↦
    (hf.contDiffAt (Icc_mem_nhds hu.1 hu.2)).differentiableAt one_ne_zero
  have hrpow_int : IntegrableOn (fun s : ℝ ↦ s ^ (-γ)) (Ioo 0 t) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hts_cont : Continuous (fun s : ℝ ↦ t - s) := continuous_const.sub continuous_id
  let φ₁ : ℝ → ℝ := fun s ↦ s ^ (-γ) * deriv f (t - s)
  let φ₂ : ℝ → ℝ := fun s ↦ s ^ (-γ) * ((f t - f (t - s)) / s)
  have hφ₁_int : IntegrableOn φ₁ (Ioo 0 t) := by
    have hg_sub : ContinuousOn (fun s : ℝ ↦ s ^ (-γ) * g (t - s)) (Ioo 0 t) :=
      ((continuousOn_id' (Ioo 0 t)).rpow_const fun s hs ↦ Or.inl hs.1.ne').mul
        (hg_cont.comp hts_cont.continuousOn fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    refine IntegrableOn.congr_fun
      ((hrpow_int.const_mul K).mono' (hg_sub.aestronglyMeasurable measurableSet_Ioo) ?_)
      (fun s hs ↦ by dsimp only [φ₁]; rw [hg_eq (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩])
      measurableSet_Ioo
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (hK (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩) (Real.rpow_nonneg hs.1.le _)
  have hφ₂_int : IntegrableOn φ₂ (Ioo 0 t) := by
    have hφ₂_cont : ContinuousOn φ₂ (Ioo 0 t) :=
      ((continuousOn_id' (Ioo 0 t)).rpow_const fun s hs ↦ Or.inl hs.1.ne').mul
        ((continuousOn_const.sub (hf.continuousOn.comp hts_cont.continuousOn
          fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩)).div
          (continuousOn_id' (Ioo 0 t)) fun _ hs ↦ hs.1.ne')
    refine (hrpow_int.const_mul M).mono' (hφ₂_cont.aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hdq : ‖(f t - f (t - s)) / s‖ ≤ M := by
      rw [norm_div, Real.norm_of_nonneg hs.1.le, div_le_iff₀ hs.1]
      exact hlip s (Ioo_subset_Icc_self hs)
    dsimp only [φ₂]; rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _), mul_comm]
    exact mul_le_mul_of_nonneg_right hdq (Real.rpow_nonneg hs.1.le _)
  let H : ℝ → ℝ := fun s ↦ s ^ (-γ) * (f t - f (t - s))
  let H' : ℝ → ℝ := fun s ↦ φ₁ s - γ * φ₂ s
  have hH_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt H (H' s) s := by
    intro s hs
    have hd_rpow : HasDerivAt (fun u : ℝ ↦ u ^ (-γ)) (-γ * s ^ (-γ - 1)) s := by
      simpa using Real.hasDerivAt_rpow_const (x := s) (p := -γ) (Or.inl hs.1.ne')
    have hd_sub : HasDerivAt (fun u : ℝ ↦ f t - f (t - u)) (deriv f (t - s)) s := by
      simpa using ((hf_diff (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).hasDerivAt.comp s
        ((hasDerivAt_id' s).const_sub t)).const_sub (f t)
    refine (hd_rpow.mul hd_sub).congr_deriv ?_
    dsimp only [H', φ₁, φ₂]; rw [Real.rpow_sub_one hs.1.ne' (-γ)]; ring
  have hH_zero : Tendsto H (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun s : ℝ ↦ M * s ^ (1 - γ)) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      dsimp only [H]; rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      calc s ^ (-γ) * ‖f t - f (t - s)‖
          ≤ s ^ (-γ) * (M * s) := mul_le_mul_of_nonneg_left (hlip s (Ioo_subset_Icc_self hs))
              (Real.rpow_nonneg hs.1.le _)
        _ = M * (s ^ (-γ) * s ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = M * s ^ (1 - γ) := by rw [← Real.rpow_add hs.1, show -γ + 1 = 1 - γ by ring]
    · have hcont0 : ContinuousAt (fun s : ℝ ↦ M * s ^ (1 - γ)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 (1 - γ) (Or.inr (by linarith)))
      simpa [Real.zero_rpow (by linarith : (1 : ℝ) - γ ≠ 0)] using
        hcont0.tendsto.mono_left nhdsWithin_le_nhds
  have hH_t : Tendsto H (𝓝[<] t) (𝓝 ((f t - f 0) / t ^ γ)) := by
    have hH_cont : ContinuousOn H (Ioc 0 t) :=
      ((continuousOn_id' (Ioc 0 t)).rpow_const fun s hs ↦ Or.inl hs.1.ne').mul
        (continuousOn_const.sub (hf.continuousOn.comp hts_cont.continuousOn
          fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩))
    have htend : Tendsto H (𝓝[<] t) (𝓝 (H t)) := (hH_cont t ⟨ht, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds tendsto_id,
        by filter_upwards [Ioo_mem_nhdsLT ht] with s hs using ⟨hs.1, hs.2.le⟩⟩)
    have hHt : H t = (f t - f 0) / t ^ γ := by
      dsimp only [H]; rw [sub_self, Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm]
    rwa [hHt] at htend
  have hH'_int : IntervalIntegrable H' volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr (hφ₁_int.sub (hφ₂_int.const_mul γ))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hH_deriv hH'_int
    hH_zero hH_t
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo, sub_zero] at hftc
  have hsplit : ∫ s in Ioo 0 t, H' s = (∫ s in Ioo 0 t, φ₁ s) - γ * ∫ s in Ioo 0 t, φ₂ s := by
    dsimp only [H']; rw [integral_sub hφ₁_int (hφ₂_int.const_mul γ), integral_const_mul]
  rw [hsplit] at hftc
  have hcap_pull : caputoDeriv γ 0 f t =
      (Real.Gamma (1 - γ))⁻¹ * ∫ τ in Ioo 0 t, (t - τ) ^ (-γ) * deriv f τ := by
    rw [caputoDeriv_def, riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
    simp only [smul_eq_mul, show 1 - γ - 1 = -γ by ring]; ring
  have hflip : ∫ τ in Ioo 0 t, (t - τ) ^ (-γ) * deriv f τ = ∫ s in Ioo 0 t, φ₁ s := by
    have hsub := intervalIntegral.integral_comp_sub_left φ₁ t (a := 0) (b := t)
    simp only [sub_self, sub_zero] at hsub
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_of_le ht.le, ← hsub]
    exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [φ₁]; rw [sub_sub_cancel]
  rw [hcap_pull, hflip, show ∫ s in Ioo 0 t, φ₁ s =
    γ * (∫ s in Ioo 0 t, φ₂ s) + (f t - f 0) / t ^ γ by linarith]

/-- **Repaired unit-interval Caputo integral representation**: for $\gamma < 1$, $t > 0$, and
$f \in C^1([0, t])$,
${}^C D_{0^+}^\gamma f(t) = \frac{1}{\Gamma(1 - \gamma)} \left(\gamma t^{1 - \gamma}
\int_{(0, 1)} \tau^{-\gamma} \frac{f(t) - f(t - t\tau)}{t\tau}\,\mathrm{d}\tau +
\frac{f(t) - f(0)}{t^\gamma}\right)$. -/
theorem caputoDeriv_eq_div_gamma_mul_unit_integral {γ t : ℝ} {f : ℝ → ℝ}
    (hγ1 : γ < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv γ 0 f t = (Real.Gamma (1 - γ))⁻¹ *
      (γ * t ^ (1 - γ) * (∫ τ in Ioo 0 1, τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ))) +
        (f t - f 0) / t ^ γ) := by
  rw [caputoDeriv_eq_div_gamma_mul_integral_Ioo hγ1 ht hf]; congr 1; congr 1
  have hscale : ∫ s in Ioo 0 t, s ^ (-γ) * ((f t - f (t - s)) / s) =
      t ^ (1 - γ) * ∫ τ in Ioo 0 1, τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have hmul := intervalIntegral.integral_comp_mul_left
      (fun s ↦ s ^ (-γ) * ((f t - f (t - s)) / s)) (a := (0 : ℝ)) (b := 1) ht.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hmul
    have hmul' : ∫ s in (0 : ℝ)..t, s ^ (-γ) * ((f t - f (t - s)) / s) =
        t * ∫ τ in (0 : ℝ)..1, (t * τ) ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ)) := by
      rw [hmul, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hmul', intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    have hcongr : ∫ τ in Ioo (0 : ℝ) 1, (t * τ) ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ)) =
        t ^ (-γ) * ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ)) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
        rw [Real.mul_rpow ht.le hτ.1.le, mul_assoc]
    rw [hcongr, ← mul_assoc]; congr 1; nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, show (1 : ℝ) + -γ = 1 - γ by ring]
  rw [hscale, ← mul_assoc]

/-- Relation between `caputoDeriv` and `unnormalizedCaputoIntegral` on $C^1([0, t])$. -/
theorem caputoDeriv_eq_inv_gamma_mul_unnormalizedCaputoIntegral {γ t : ℝ} {f : ℝ → ℝ}
    (hγ1 : γ < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv γ 0 f t = (Real.Gamma (1 - γ))⁻¹ * unnormalizedCaputoIntegral γ f t := by
  rw [unnormalizedCaputoIntegral_def]; exact caputoDeriv_eq_div_gamma_mul_unit_integral hγ1 ht hf

/-- **Repaired $\mathrm{Beta}(1 - \gamma, 1)$ expectation representation**: for $\gamma < 1$,
$t > 0$, and $f \in C^1([0, t])$, ${}^C D_{0^+}^\gamma f(t) = \frac{1}{\Gamma(1 - \gamma)}
\left(\frac{\gamma}{1 - \gamma} t^{1 - \gamma} \int \frac{f(t) - f(t - t\tau)}{t\tau}\,
\mathrm{d}\mathrm{Beta}(1 - \gamma, 1)(\tau) + \frac{f(t) - f(0)}{t^\gamma}\right)$. -/
theorem caputoDeriv_eq_betaMeasure_expectation {γ t : ℝ} {f : ℝ → ℝ}
    (hγ1 : γ < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv γ 0 f t = (Real.Gamma (1 - γ))⁻¹ * (γ / (1 - γ) * t ^ (1 - γ) *
      (∫ τ, (f t - f (t - t * τ)) / (t * τ) ∂betaMeasure (1 - γ) 1) + (f t - f 0) / t ^ γ) := by
  rw [caputoDeriv_eq_inv_gamma_mul_unnormalizedCaputoIntegral hγ1 ht hf,
    ← unnormalizedCaputoExpectation_eq_unnormalizedCaputoIntegral hγ1,
    unnormalizedCaputoExpectation_def]

/-- Relation between `MeasureTheory.caputoDeriv` and `unnormalizedCaputoExpectation` on
$C^1([0, t])$. -/
theorem caputoDeriv_eq_inv_gamma_mul_unnormalizedCaputoExpectation {γ t : ℝ} {f : ℝ → ℝ}
    (hγ1 : γ < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv γ 0 f t = (Real.Gamma (1 - γ))⁻¹ * unnormalizedCaputoExpectation γ f t := by
  rw [unnormalizedCaputoExpectation_eq_unnormalizedCaputoIntegral hγ1]
  exact caputoDeriv_eq_inv_gamma_mul_unnormalizedCaputoIntegral hγ1 ht hf

/-! ### Section 3: Rescaled Gauss–Jacobi Quadrature for Caputo Derivatives -/

/-- The $i$-th rescaled Gauss–Jacobi quadrature node
$\tau_i = \frac{1}{2}(x_i^{(0, -\gamma)} + 1) \in (0, 1)$ for $\tau^{-\gamma}$. -/
noncomputable def caputoQuadNode (γ : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (jacobiZero 0 (-γ) N i + 1) / 2
lemma caputoQuadNode_def (γ : ℝ) (N : ℕ) (i : Fin N) :
    caputoQuadNode γ N i = (jacobiZero 0 (-γ) N i + 1) / 2 := by
  unfold caputoQuadNode; rfl
/-- The $i$-th rescaled Gauss–Jacobi quadrature weight
$w_i = (1 / 2)^{1 - \gamma} W_i^{(0, -\gamma)}$ on $(0, 1)$. -/
noncomputable def caputoQuadWeight (γ : ℝ) (N : ℕ) (i : Fin N) : ℝ :=
  (1 / 2 : ℝ) ^ (1 - γ) * gaussJacobiWeight 0 (-γ) N i
lemma caputoQuadWeight_def (γ : ℝ) (N : ℕ) (i : Fin N) :
    caputoQuadWeight γ N i = (1 / 2 : ℝ) ^ (1 - γ) * gaussJacobiWeight 0 (-γ) N i := by
  unfold caputoQuadWeight; rfl
/-- $N$-node Gauss–Jacobi quadrature approximation of ${}^C D_{0^+}^\gamma f(t)$ with repaired
$\Gamma(1 - \gamma)^{-1}$ normalization. -/
noncomputable def caputoGaussJacobiApprox (γ : ℝ) (N : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Real.Gamma (1 - γ))⁻¹ * (γ * t ^ (1 - γ) * (∑ i : Fin N, caputoQuadWeight γ N i *
    ((f t - f (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i))) + (f t - f 0) / t ^ γ)
lemma caputoGaussJacobiApprox_def (γ : ℝ) (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoGaussJacobiApprox γ N f t = (Real.Gamma (1 - γ))⁻¹ *
      (γ * t ^ (1 - γ) * (∑ i : Fin N, caputoQuadWeight γ N i *
        ((f t - f (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i))) +
        (f t - f 0) / t ^ γ) := by
  unfold caputoGaussJacobiApprox; rfl

@[simp] theorem caputoGaussJacobiApprox_const (γ : ℝ) (N : ℕ) (c t : ℝ) :
    caputoGaussJacobiApprox γ N (fun _ ↦ c) t = 0 := by simp [caputoGaussJacobiApprox_def]
@[simp, grind =] theorem caputoGaussJacobiApprox_zero (γ : ℝ) (N : ℕ) (t : ℝ) :
    caputoGaussJacobiApprox γ N 0 t = 0 := caputoGaussJacobiApprox_const γ N 0 t
@[simp, grind =] theorem caputoGaussJacobiApprox_const_smul (γ : ℝ) (N : ℕ) (c : ℝ) (f : ℝ → ℝ)
    (t : ℝ) : caputoGaussJacobiApprox γ N (c • f) t = c * caputoGaussJacobiApprox γ N f t := by
  rw [caputoGaussJacobiApprox_def, caputoGaussJacobiApprox_def]
  have hsum : (∑ i : Fin N, caputoQuadWeight γ N i *
        (((c • f) t - (c • f) (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i))) =
      c * ∑ i : Fin N, caputoQuadWeight γ N i *
        ((f t - f (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsum]; simp only [Pi.smul_apply, smul_eq_mul]; ring
@[simp, grind =] theorem caputoGaussJacobiApprox_neg (γ : ℝ) (N : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    caputoGaussJacobiApprox γ N (-f) t = -caputoGaussJacobiApprox γ N f t := by
  simpa using caputoGaussJacobiApprox_const_smul γ N (-1) f t
/-- Additivity of `caputoGaussJacobiApprox` in the input profile `f`. -/
theorem caputoGaussJacobiApprox_add (γ : ℝ) (N : ℕ) (f g : ℝ → ℝ) (t : ℝ) :
    caputoGaussJacobiApprox γ N (f + g) t =
      caputoGaussJacobiApprox γ N f t + caputoGaussJacobiApprox γ N g t := by
  rw [caputoGaussJacobiApprox_def, caputoGaussJacobiApprox_def, caputoGaussJacobiApprox_def]
  have hsum : (∑ i : Fin N, caputoQuadWeight γ N i *
        (((f + g) t - (f + g) (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i))) =
      (∑ i : Fin N, caputoQuadWeight γ N i *
        ((f t - f (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i))) +
      (∑ i : Fin N, caputoQuadWeight γ N i *
        ((g t - g (t - t * caputoQuadNode γ N i)) / (t * caputoQuadNode γ N i))) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring
  rw [hsum]; simp only [Pi.add_apply]; ring

/-- Strict monotonicity of `caputoQuadNode γ N` in $i \in \mathrm{Fin}\,N$ for $\gamma < 1$. -/
theorem strictMono_caputoQuadNode {γ : ℝ} (N : ℕ) (hγ1 : γ < 1) :
    StrictMono (caputoQuadNode γ N) := fun _ _ hij ↦ by
  have hlt := strictMono_jacobiZero (α := 0) (β := -γ) (by norm_num) (by linarith) N hij
  rw [caputoQuadNode_def, caputoQuadNode_def]; linarith
/-- Every rescaled Caputo Gauss–Jacobi node lies strictly inside $(0, 1)$ for $\gamma < 1$. -/
theorem caputoQuadNode_mem_Ioo {γ : ℝ} {N : ℕ} (hγ1 : γ < 1) (i : Fin N) :
    caputoQuadNode γ N i ∈ Ioo (0 : ℝ) 1 := by
  have hx := jacobiZero_mem_Ioo (α := 0) (β := -γ) (by norm_num) (by linarith) N i
  rw [caputoQuadNode_def]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
/-- Strict positivity of `caputoQuadNode γ N i` for $\gamma < 1$. -/
theorem caputoQuadNode_pos {γ : ℝ} {N : ℕ} (hγ1 : γ < 1) (i : Fin N) : 0 < caputoQuadNode γ N i :=
  (caputoQuadNode_mem_Ioo hγ1 i).1
/-- Upper bound `caputoQuadNode γ N i < 1` for $\gamma < 1$. -/
theorem caputoQuadNode_lt_one {γ : ℝ} {N : ℕ} (hγ1 : γ < 1) (i : Fin N) :
    caputoQuadNode γ N i < 1 := (caputoQuadNode_mem_Ioo hγ1 i).2
/-- Explicit single-node evaluation `caputoQuadNode γ 1 0 = (1 - γ) / (2 - γ)` for $\gamma < 1$. -/
theorem caputoQuadNode_one_zero {γ : ℝ} (hγ1 : γ < 1) :
    caputoQuadNode γ 1 0 = (1 - γ) / (2 - γ) := by
  have hz : jacobiZero 0 (-γ) 1 0 = -γ / (2 - γ) := by
    have h1 := jacobiLargestZero_one (α := 0) (β := -γ) (by norm_num) (by linarith)
    simp only [jacobiLargestZero_def, Nat.zero_lt_one, ↓reduceDIte, Nat.sub_self] at h1
    rw [show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 from rfl] at h1; rw [h1]; congr 1 <;> ring
  rw [caputoQuadNode_def, hz]; field_simp [show 2 - γ ≠ 0 by linarith]; ring
/-- Strict positivity of every rescaled Caputo Gauss–Jacobi quadrature weight for $\gamma < 1$. -/
theorem caputoQuadWeight_pos {γ : ℝ} {N : ℕ} (hγ1 : γ < 1) (i : Fin N) :
    0 < caputoQuadWeight γ N i :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (gaussJacobiWeight_pos (by norm_num) (by linarith) N i)
/-- Nonvanishing of `caputoQuadWeight γ N i` for $\gamma < 1$. -/
theorem caputoQuadWeight_ne_zero {γ : ℝ} {N : ℕ} (hγ1 : γ < 1) (i : Fin N) :
    caputoQuadWeight γ N i ≠ 0 := (caputoQuadWeight_pos hγ1 i).ne'

/-- For $\gamma < 1$ and $N \ge 1$, the rescaled Caputo Gauss–Jacobi weights sum to the exact
kernel mass $\int_0^1 \tau^{-\gamma}\,\mathrm{d}\tau = \frac{1}{1 - \gamma}$. -/
theorem sum_caputoQuadWeight {γ : ℝ} {N : ℕ} (hγ1 : γ < 1) (hN : 1 ≤ N) :
    ∑ i : Fin N, caputoQuadWeight γ N i = 1 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := by linarith
  have hG : Real.Gamma (1 - γ) ≠ 0 := (Real.Gamma_pos_of_pos h1γ).ne'
  simp_rw [caputoQuadWeight_def, ← Finset.mul_sum]
  rw [sum_gaussJacobiWeight (by norm_num) (by linarith) (Nat.pos_of_ne_zero (by omega)),
    jacobiNormSq_zero_eq (by norm_num) (by linarith),
    show (0 : ℝ) + -γ + 1 = 1 - γ by ring, show (0 : ℝ) + 1 = 1 by ring,
    show -γ + 1 = 1 - γ by ring, ProbabilityTheory.beta, Real.Gamma_one, one_mul,
    show (1 : ℝ) + (1 - γ) = (1 - γ) + 1 by ring, Real.Gamma_add_one h1γ.ne',
    ← mul_assoc, ← Real.mul_rpow (by norm_num) two_pos.le]
  norm_num; field_simp [h1γ.ne', hG]

/-- Explicit single-node weight `caputoQuadWeight γ 1 0 = 1 / (1 - γ)` for $\gamma < 1$. -/
theorem caputoQuadWeight_one_zero {γ : ℝ} (hγ1 : γ < 1) :
    caputoQuadWeight γ 1 0 = 1 / (1 - γ) := by
  simpa only [Fin.sum_univ_one] using sum_caputoQuadWeight hγ1 le_rfl

private lemma degree_comp_lt_of_degree_lt {P L : ℝ[X]} {m : ℕ} (hL : L.natDegree ≤ 1)
    (hP : P.degree < (m : ℕ)) : (P.comp L).degree < (m : ℕ) := by
  by_cases hP0 : P = 0
  · rw [hP0, zero_comp, degree_zero]; exact WithBot.bot_lt_coe m
  · rw [degree_eq_natDegree hP0] at hP
    have hP_lt : P.natDegree < m := by exact_mod_cast hP
    refine degree_le_natDegree.trans_lt ?_
    have hle : (P.comp L).natDegree ≤ P.natDegree := by
      rw [natDegree_comp]; exact (Nat.mul_le_mul_left _ hL).trans_eq (Nat.mul_one _)
    exact_mod_cast hle.trans_lt hP_lt

/-- **Rescaled Gauss–Jacobi quadrature exactness on $(0, 1)$**: for $\gamma < 1$ and any
polynomial $P \in \mathbb{R}[X]$ with $\deg P < 2 N$,
$\int_{(0, 1)} \tau^{-\gamma} P(\tau)\,\mathrm{d}\tau = \sum_{i = 0}^{N - 1} w_i P(\tau_i)$. -/
theorem integral_Ioo_rpow_neg_mul_poly_eq_sum_caputoQuad {γ : ℝ} {N : ℕ} {P : ℝ[X]}
    (hγ1 : γ < 1) (hP : P.degree < (2 * N : ℕ)) :
    ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * P.eval τ =
      ∑ i : Fin N, caputoQuadWeight γ N i * P.eval (caputoQuadNode γ N i) := by
  let L : ℝ[X] := C (1 / 2 : ℝ) * X + C (1 / 2 : ℝ)
  let Q : ℝ[X] := P.comp L
  have hL_deg : L.natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (by simp)) (by simp))
  have hquad := integral_jacobiWeight_mul_eq_sum_gaussJacobiWeight (α := 0) (β := -γ)
    (by norm_num) (by linarith) N (degree_comp_lt_of_degree_lt hL_deg hP)
  have hcov : ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * P.eval τ =
      (1 / 2 : ℝ) ^ (1 - γ) * ∫ x in (-1 : ℝ)..1, jacobiWeight 0 (-γ) x * Q.eval x := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hcomp := intervalIntegral.integral_comp_mul_add (fun τ ↦ τ ^ (-γ) * P.eval τ)
      (a := (-1 : ℝ)) (b := 1) (by norm_num : (1 / 2 : ℝ) ≠ 0) (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (-1) + 1 / 2 = 0 by norm_num,
      show (1 / 2 : ℝ) * 1 + 1 / 2 = 1 by norm_num, smul_eq_mul] at hcomp
    have hcomp' : ∫ τ in (0 : ℝ)..1, τ ^ (-γ) * P.eval τ =
        (1 / 2 : ℝ) * ∫ x in (-1 : ℝ)..1,
          (1 / 2 * x + 1 / 2) ^ (-γ) * P.eval (1 / 2 * x + 1 / 2) := by rw [hcomp]; norm_num; ring
    rw [hcomp', intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    have hpt : ∫ x in Ioo (-1 : ℝ) 1, (1 / 2 * x + 1 / 2) ^ (-γ) * P.eval (1 / 2 * x + 1 / 2) =
        (1 / 2 : ℝ) ^ (-γ) * ∫ x in Ioo (-1 : ℝ) 1, jacobiWeight 0 (-γ) x * Q.eval x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
      have hx1 : 0 < 1 + x := by linarith [hx.1]
      have hQev : Q.eval x = P.eval ((1 / 2 : ℝ) * x + 1 / 2) := by simp [Q, L, eval_comp]
      rw [hQev, show (1 / 2 : ℝ) * x + 1 / 2 = (1 / 2 : ℝ) * (1 + x) by ring,
        Real.mul_rpow (by norm_num) hx1.le, jacobiWeight_def, Real.rpow_zero, one_mul, mul_assoc]
    rw [hpt, ← mul_assoc]; congr 1
    nth_rw 1 [← Real.rpow_one (1 / 2 : ℝ)]
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), show (1 : ℝ) + -γ = 1 - γ by ring]
  rw [hcov, hquad, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hQnode : Q.eval (jacobiZero 0 (-γ) N i) = P.eval (caputoQuadNode γ N i) := by
    simp only [Q, L, eval_comp, eval_add, eval_mul, eval_C, eval_X, caputoQuadNode_def]
    congr 1; ring
  rw [hQnode, caputoQuadWeight_def, mul_assoc]

/-- **Exact Caputo quadrature on polynomials**: for $\gamma < 1$, $t > 0$, $N \in \mathbb{N}$, and
any polynomial $P \in \mathbb{R}[X]$ of degree $\le 2 N$, the $N$-point rescaled Gauss–Jacobi
approximation `caputoGaussJacobiApprox` recovers `MeasureTheory.caputoDeriv` identically. -/
theorem caputoGaussJacobiApprox_poly_eq_caputoDeriv {γ t : ℝ} {N : ℕ} {P : ℝ[X]}
    (hγ1 : γ < 1) (ht : 0 < t) (hP : P.natDegree ≤ 2 * N) :
    caputoGaussJacobiApprox γ N (fun s ↦ P.eval s) t = caputoDeriv γ 0 (fun s ↦ P.eval s) t := by
  let R : ℝ[X] := C (P.eval t) - P.comp (C t - X)
  have hR_root : IsRoot R 0 := by simp [R, IsRoot.def, eval_comp]
  obtain ⟨S, hRS⟩ := dvd_iff_isRoot.mpr (by simpa using hR_root)
  simp only [C_0, sub_zero] at hRS
  have hR_deg : R.natDegree ≤ 2 * N := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    have hlin : (C t - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
    rw [natDegree_comp]; exact ((Nat.mul_le_mul_left _ hlin).trans_eq (Nat.mul_one _)).trans hP
  have hS_deg : S.degree < (2 * N : ℕ) := by
    by_cases hS0 : S = 0
    · rw [hS0, degree_zero]; exact WithBot.bot_lt_coe (2 * N)
    · have hR_eq : R.natDegree = 1 + S.natDegree := by
        rw [hRS, natDegree_mul X_ne_zero hS0, natDegree_X]
      rw [degree_eq_natDegree hS0]; exact_mod_cast (by omega : S.natDegree < 2 * N)
  let Q : ℝ[X] := S.comp (C t * X)
  have hQ_deg : Q.degree < (2 * N : ℕ) :=
    degree_comp_lt_of_degree_lt ((natDegree_C_mul_le _ _).trans (by simp)) hS_deg
  have hQ_dq : ∀ τ : ℝ, τ ≠ 0 → (P.eval t - P.eval (t - t * τ)) / (t * τ) = Q.eval τ := by
    intro τ hτ
    have hev := congrArg (eval (t * τ)) hRS
    simp only [R, eval_sub, eval_C, eval_comp, eval_X, eval_mul] at hev
    rw [hev, show Q.eval τ = S.eval (t * τ) by simp [Q, eval_comp],
      mul_div_cancel_left₀ _ (mul_ne_zero ht.ne' hτ)]
  have hP_c1 : ContDiffOn ℝ 1 (fun s ↦ P.eval s) (Icc 0 t) := by
    rw [show (fun s : ℝ ↦ P.eval s) =
      fun s : ℝ ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * s ^ i from
        funext fun s ↦ P.eval_eq_sum_range s]
    exact (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)).contDiffOn
  rw [caputoDeriv_eq_div_gamma_mul_unit_integral hγ1 ht hP_c1, caputoGaussJacobiApprox_def]
  congr 1; congr 1; congr 1
  have hint_Q : ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * ((P.eval t - P.eval (t - t * τ)) / (t * τ)) =
      ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * Q.eval τ :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by rw [hQ_dq τ hτ.1.ne']
  rw [hint_Q, integral_Ioo_rpow_neg_mul_poly_eq_sum_caputoQuad hγ1 hQ_deg]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [hQ_dq (caputoQuadNode γ N i) (caputoQuadNode_pos hγ1 i).ne']

/-! ### Section 4: Inverse-Problem Importance Sampling and Sigmoid Order Parameterization -/

/-- **Repaired importance-sampling Caputo expectation**: for $\gamma \in (\gamma_L, \gamma_H)$,
$\gamma_H < 1$, $t > 0$, and $f \in C^1([0, t])$, the Caputo derivative of order $\gamma$ can be
evaluated as an expectation under `ProbabilityTheory.betaMeasure (1 - γ_H) 1` with weight
$\tau^{\gamma_H - \gamma}$. -/
theorem caputoDeriv_eq_importanceSampling_betaMeasure {γ_L γ_H γ t : ℝ} {f : ℝ → ℝ}
    (hγ : γ ∈ Ioo γ_L γ_H) (hγH : γ_H < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv γ 0 f t = (Real.Gamma (1 - γ))⁻¹ *
      (γ / (1 - γ_H) * t ^ (1 - γ) *
          (∫ τ, τ ^ (γ_H - γ) * ((f t - f (t - t * τ)) / (t * τ)) ∂betaMeasure (1 - γ_H) 1) +
        (f t - f 0) / t ^ γ) := by
  have hγ1 : γ < 1 := hγ.2.trans hγH
  have h1γH : 1 - γ_H ≠ 0 := by linarith
  rw [caputoDeriv_eq_div_gamma_mul_unit_integral hγ1 ht hf,
    integral_betaMeasure_sub_one_right hγH]
  have hint : ∫ τ in Ioo (0 : ℝ) 1,
        τ ^ (-γ_H) * (τ ^ (γ_H - γ) * ((f t - f (t - t * τ)) / (t * τ))) =
      ∫ τ in Ioo (0 : ℝ) 1, τ ^ (-γ) * ((f t - f (t - t * τ)) / (t * τ)) :=
    setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ by
      rw [← mul_assoc, ← Real.rpow_add hτ.1, show -γ_H + (γ_H - γ) = -γ by ring]
  rw [hint]; congr 1; congr 1; field_simp [h1γH]

/-- Standard logistic sigmoid $\sigma(x) = (1 + \mathrm{e}^{-x})^{-1}$. -/
noncomputable def logisticSigmoid (x : ℝ) : ℝ := (1 + Real.exp (-x))⁻¹
lemma logisticSigmoid_def (x : ℝ) : logisticSigmoid x = (1 + Real.exp (-x))⁻¹ := by
  unfold logisticSigmoid; rfl
lemma logisticSigmoid_eq_sigmoid (x : ℝ) : logisticSigmoid x = Real.sigmoid x := by
  unfold logisticSigmoid Real.sigmoid; rfl
@[simp, grind =] theorem logisticSigmoid_zero : logisticSigmoid 0 = 1 / 2 := by
  norm_num [logisticSigmoid_def]
/-- Strict positivity $0 < \sigma(x)$ for all $x \in \mathbb{R}$. -/
theorem logisticSigmoid_pos (x : ℝ) : 0 < logisticSigmoid x := by
  rw [logisticSigmoid_eq_sigmoid]; exact Real.sigmoid_pos x
/-- Upper bound $\sigma(x) < 1$ for all $x \in \mathbb{R}$. -/
theorem logisticSigmoid_lt_one (x : ℝ) : logisticSigmoid x < 1 := by
  rw [logisticSigmoid_eq_sigmoid]; exact Real.sigmoid_lt_one x
/-- Membership $\sigma(x) \in (0, 1)$ for all $x \in \mathbb{R}$. -/
theorem logisticSigmoid_mem_Ioo (x : ℝ) : logisticSigmoid x ∈ Ioo (0 : ℝ) 1 :=
  ⟨logisticSigmoid_pos x, logisticSigmoid_lt_one x⟩
@[simp, grind =] theorem logisticSigmoid_neg (x : ℝ) :
    logisticSigmoid (-x) = 1 - logisticSigmoid x := by
  simp only [logisticSigmoid_eq_sigmoid, Real.sigmoid_neg]
/-- Strict monotonicity of `logisticSigmoid` on $\mathbb{R}$. -/
theorem strictMono_logisticSigmoid : StrictMono logisticSigmoid := by
  intro a b hab
  simp only [logisticSigmoid_eq_sigmoid]
  exact Real.sigmoid_strictMono hab

/-- `logisticSigmoid` is a bijection from $\mathbb{R}$ onto $(0, 1)$. -/
theorem bijOn_logisticSigmoid : BijOn logisticSigmoid univ (Ioo (0 : ℝ) 1) := by
  refine ⟨fun x _ ↦ logisticSigmoid_mem_Ioo x, strictMono_logisticSigmoid.injective.injOn, ?_⟩
  intro y hy
  rcases (by rwa [Real.range_sigmoid] : y ∈ range Real.sigmoid) with ⟨x, rfl⟩
  exact ⟨x, mem_univ x, logisticSigmoid_eq_sigmoid x⟩

/-- Arbitrary-order smoothness (`ContDiff ℝ n`) of `logisticSigmoid` on $\mathbb{R}$. -/
theorem contDiff_logisticSigmoid {n : WithTop ℕ∞} : ContDiff ℝ n logisticSigmoid := by
  rw [show logisticSigmoid = fun x : ℝ ↦ (1 + Real.exp (-x))⁻¹ from funext logisticSigmoid_def]
  exact (contDiff_const.add (Real.contDiff_exp.comp contDiff_neg)).inv fun x ↦
    (by positivity : 0 < 1 + Real.exp (-x)).ne'

/-- Affine-rescaled logistic-sigmoid parameterization
$\gamma(x) = \sigma(x) (\gamma_H - \gamma_L) + \gamma_L$ mapping $x \in \mathbb{R}$ onto
$(\gamma_L, \gamma_H)$. -/
noncomputable def sigmoidOrderParam (γ_L γ_H x : ℝ) : ℝ :=
  logisticSigmoid x * (γ_H - γ_L) + γ_L
lemma sigmoidOrderParam_def (γ_L γ_H x : ℝ) :
    sigmoidOrderParam γ_L γ_H x = logisticSigmoid x * (γ_H - γ_L) + γ_L := by
  unfold sigmoidOrderParam; rfl
/-- At $x = 0$, `sigmoidOrderParam` initializes at the midpoint $(\gamma_H + \gamma_L) / 2$. -/
@[simp, grind =] theorem sigmoidOrderParam_zero (γ_L γ_H : ℝ) :
    sigmoidOrderParam γ_L γ_H 0 = (γ_H + γ_L) / 2 := by
  rw [sigmoidOrderParam_def, logisticSigmoid_zero]; ring
@[simp, grind =] theorem sigmoidOrderParam_same (γ x : ℝ) : sigmoidOrderParam γ γ x = γ := by
  simp [sigmoidOrderParam_def]

/-- Whenever $\gamma_L < \gamma_H$, `sigmoidOrderParam γ_L γ_H x` lies in $(\gamma_L, \gamma_H)$
for every $x \in \mathbb{R}$. -/
theorem sigmoidOrderParam_mem_Ioo {γ_L γ_H : ℝ} (h : γ_L < γ_H) (x : ℝ) :
    sigmoidOrderParam γ_L γ_H x ∈ Ioo γ_L γ_H := by
  have hpos : 0 < γ_H - γ_L := sub_pos.mpr h
  have hs := logisticSigmoid_mem_Ioo x
  rw [sigmoidOrderParam_def]; exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
/-- Strict monotonicity of `sigmoidOrderParam γ_L γ_H` whenever $\gamma_L < \gamma_H$. -/
theorem strictMono_sigmoidOrderParam {γ_L γ_H : ℝ} (h : γ_L < γ_H) :
    StrictMono (sigmoidOrderParam γ_L γ_H) := fun _ _ hab ↦ by
  have hpos : 0 < γ_H - γ_L := sub_pos.mpr h
  have hs := strictMono_logisticSigmoid hab
  rw [sigmoidOrderParam_def, sigmoidOrderParam_def]; nlinarith
/-- Whenever $\gamma_L < \gamma_H$, `sigmoidOrderParam γ_L γ_H` is a bijection from $\mathbb{R}$
onto $(\gamma_L, \gamma_H)$. -/
theorem bijOn_sigmoidOrderParam {γ_L γ_H : ℝ} (h : γ_L < γ_H) :
    BijOn (sigmoidOrderParam γ_L γ_H) univ (Ioo γ_L γ_H) := by
  have hpos : 0 < γ_H - γ_L := sub_pos.mpr h
  refine ⟨fun x _ ↦ sigmoidOrderParam_mem_Ioo h x,
    (strictMono_sigmoidOrderParam h).injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨x, -, hx⟩ := bijOn_logisticSigmoid.surjOn
    ⟨div_pos (sub_pos.mpr hy.1) hpos, (div_lt_one hpos).mpr (by linarith [hy.2])⟩
  exact ⟨x, mem_univ x, by rw [sigmoidOrderParam_def, hx, div_mul_cancel₀ _ hpos.ne',
    sub_add_cancel]⟩
/-- Arbitrary-order smoothness (`ContDiff ℝ n`, including $n = \top$) of
`sigmoidOrderParam γ_L γ_H` on $\mathbb{R}$. -/
theorem contDiff_sigmoidOrderParam {n : WithTop ℕ∞} (γ_L γ_H : ℝ) :
    ContDiff ℝ n (sigmoidOrderParam γ_L γ_H) := by
  rw [show sigmoidOrderParam γ_L γ_H = fun x : ℝ ↦ logisticSigmoid x * (γ_H - γ_L) + γ_L from rfl]
  exact (contDiff_logisticSigmoid.mul contDiff_const).add contDiff_const
/-- Explicit derivative of `sigmoidOrderParam γ_L γ_H` at $x \in \mathbb{R}$. -/
theorem hasDerivAt_sigmoidOrderParam (γ_L γ_H x : ℝ) :
    HasDerivAt (sigmoidOrderParam γ_L γ_H)
      (logisticSigmoid x * (1 - logisticSigmoid x) * (γ_H - γ_L)) x :=
  ((Real.hasDerivAt_sigmoid x).mul_const (γ_H - γ_L)).add_const γ_L

/-- Combined inverse-problem Caputo representation: for $\gamma_L < \gamma_H < 1$, $t > 0$,
$f \in C^1([0, t])$, and any unconstrained parameter $x \in \mathbb{R}$, the Caputo derivative of
order `sigmoidOrderParam γ_L γ_H x` equals its importance-sampled expectation over
`ProbabilityTheory.betaMeasure (1 - γ_H) 1`. -/
theorem caputoDeriv_sigmoidOrderParam_eq_importanceSampling {γ_L γ_H x t : ℝ} {f : ℝ → ℝ}
    (hL : γ_L < γ_H) (hH : γ_H < 1) (ht : 0 < t) (hf : ContDiffOn ℝ 1 f (Icc 0 t)) :
    caputoDeriv (sigmoidOrderParam γ_L γ_H x) 0 f t =
      (Real.Gamma (1 - sigmoidOrderParam γ_L γ_H x))⁻¹ *
        (sigmoidOrderParam γ_L γ_H x / (1 - γ_H) *
            t ^ (1 - sigmoidOrderParam γ_L γ_H x) *
            (∫ τ, τ ^ (γ_H - sigmoidOrderParam γ_L γ_H x) *
              ((f t - f (t - t * τ)) / (t * τ)) ∂betaMeasure (1 - γ_H) 1) +
          (f t - f 0) / t ^ sigmoidOrderParam γ_L γ_H x) :=
  caputoDeriv_eq_importanceSampling_betaMeasure (sigmoidOrderParam_mem_Ioo hL x) hH ht hf

end Papers.arxiv_2406_11708
