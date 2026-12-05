module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah M. MacKay, "Non-Equilibrium Noise in
   V-Shape Linear Well Profiles", arXiv:2406.16117 (v1), https://arxiv.org/abs/2406.16117.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16117.MittagLefflerAsymptotics

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Stretched-Exponential Normalization and Probability Density ($1 < \alpha \le 2$)

Formalizes the normalization procedure, boundary limits ($\alpha \to 1^+$ and $\alpha = 2$),
central spike monotonicity (`\label{fig:linwell}`), and normalization constant comparison in
Section 3 ("Normalizing the Mittag--Leffler Function for $1<\alpha<2$", `\label{normal}`,
`\label{alphapdf}`, Eqs. 21–23) of Noah M. MacKay, *Non-Equilibrium Noise in V-Shape Linear Well
Profiles* (`arXiv:2406.16117v1`).

## Main declarations

- `stretchedExpProfile`, `stretchedExpNormConst`, `stretchedExpApproxPDF`, `paperAlphaPDF`:
  stretched-exponential profile
  $f_{\mathrm{approx}}(x) = \exp(-(F/(\sigma^\alpha \Gamma(\alpha))) |x|^{\alpha - 1})$,
  exact normalization constant $Z_{\mathrm{approx}}(F, \sigma, \alpha)$, exact normalized density
  $\rho_\alpha^{\mathrm{norm}}(x)$, and the paper's Eq. (`\label{alphapdf}`) density
  $\rho_\alpha(x)$.
- `not_integrable_paperAlphaPDF`: non-integrability of `paperAlphaPDF F σ α` on $\mathbb{R}$ for
  $1 < \alpha < 2$ and $F, \sigma > 0$.
- `integral_paperRescaledStretchedExp`, `integrable_stretchedExpProfile`,
  `integral_stretchedExpProfile`, `integral_stretchedExpApproxPDF`,
  `integral_mul_stretchedExpApproxPDF`: exact rescaled $b$-integral (Eq. 23), exact
  normalization $Z_{\mathrm{approx}}(F, \sigma, \alpha)$, unit integral
  $\int \rho_\alpha^{\mathrm{norm}} = 1$, and zero mean $\langle x \rangle = 0$.
- `strictAntiOn_stretchedExpApproxPDF_Ici`, `stretchedExpApproxPDF_lt_zero`,
  `strictAntiOn_paperAlphaPDF_Ici`, `paperAlphaPDF_lt_zero`: strict monotone decay away from the
  equilibrium corner node $x_0 = 0$ (`\label{fig:linwell}`).
- `paperAlphaPDF_two_eq_gaussianLaplacePDF`, `stretchedExpApproxPDF_two_eq_gaussianLaplacePDF`,
  `tendsto_paperAlphaPDF_one_right`, `tendsto_stretchedExpApproxPDF_one_right`: exact boundary
  reductions at $\alpha = 2$ (Eq. 25b) and $\alpha \to 1^+$ (Eq. 25a).
- `stretchedExpApproxPDF_zero_lt_paperAlphaPDF_zero_fig4`,
  `paperAlphaPDF_zero_ne_stretchedExpApproxPDF_zero_fig4`,
  `paperAlphaPDF_fig4_alpha_two_zero`, `paperAlphaPDF_fig4_alpha_three_halves_zero`: comparison
  between Eq. (`\label{alphapdf}`, Eq. 24) and exact stretched-exponential normalization at the
  Figure 4 benchmark $(F, \sigma) = (3/4, 5/4)$, plus closed-form peak evaluations.

## Source correspondence

- `main.tex` (`\label{normal}`, `\label{alphapdf}`,
  `\label{fig:linwell}`, Eqs. 23–25).
-/

public section

open Filter MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2406_16117

/-! ### Even Integrals on $\mathbb{R}$ -/

private lemma integral_eq_two_mul_Ioi_of_even' {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ x : ℝ, f (-x) = f x) :
    ∫ x : ℝ, f x = 2 * ∫ x in Ioi (0 : ℝ), f x := by
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hf
  rw [compl_Iic] at hsplit
  have hneg : ∫ x in Iic (0 : ℝ), f x = ∫ x in Ioi (0 : ℝ), f x := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ heven x
  linarith

private lemma integrable_of_even_Ioi' {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (heven : ∀ x : ℝ, f (-x) = f x) : Integrable f := by
  have hcomp : IntegrableOn (fun x : ℝ ↦ f (-x)) (Ioi (0 : ℝ)) :=
    hf.congr_fun (fun x _ ↦ (heven x).symm) measurableSet_Ioi
  have hIic : IntegrableOn f (Iic (0 : ℝ)) := by
    have hpre : Neg.neg ⁻¹' Iic (0 : ℝ) = Ici (0 : ℝ) := by
      ext x
      simp
    have hcomp' : IntegrableOn (f ∘ Neg.neg) (Neg.neg ⁻¹' Iic (0 : ℝ)) := by
      rw [hpre]
      exact hcomp.congr_set_ae Ioi_ae_eq_Ici.symm
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp'
  rw [← integrableOn_univ, ← Iic_union_Ioi]
  exact hIic.union hf

/-! ### Stretched-Exponential Normalization and Densities (`\label{alphapdf}`) -/

/-- Small-$t$ stretched-exponential profile
$f_{\mathrm{approx}}(x) =
\exp\!\left(-\frac{F}{\sigma^\alpha \Gamma(\alpha)}|x|^{\alpha - 1}\right)$
obtained by replacing $E_{\alpha - 1}(-t^{\alpha - 1})$ with $e_{\alpha - 1}^0(t)$. -/
noncomputable def stretchedExpProfile (F σ α x : ℝ) : ℝ :=
  Real.exp (-(F / (σ ^ α * Real.Gamma α)) * |x| ^ (α - 1))

/-- Definitional unfolding of `stretchedExpProfile`. -/
lemma stretchedExpProfile_def (F σ α x : ℝ) :
    stretchedExpProfile F σ α x =
      Real.exp (-(F / (σ ^ α * Real.Gamma α)) * |x| ^ (α - 1)) := by
  rw [stretchedExpProfile]

/-- Exact normalization integral
$Z_{\mathrm{approx}}(F, \sigma, \alpha) = \frac{2 \sigma^{\alpha/(\alpha - 1)}
\Gamma(\alpha)^{1 / (\alpha - 1)} \Gamma(\alpha / (\alpha - 1))}{F^{1 / (\alpha - 1)}}$
of `stretchedExpProfile` on $\mathbb{R}$ for $\alpha > 1$ and $F, \sigma > 0$. -/
noncomputable def stretchedExpNormConst (F σ α : ℝ) : ℝ :=
  2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) * Real.Gamma (α / (α - 1)) /
    F ^ (1 / (α - 1))

/-- Definitional unfolding of `stretchedExpNormConst`. -/
lemma stretchedExpNormConst_def (F σ α : ℝ) :
    stretchedExpNormConst F σ α =
      2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) * Real.Gamma (α / (α - 1)) /
        F ^ (1 / (α - 1)) := by
  rw [stretchedExpNormConst]

/-- Exact normalized stretched-exponential probability density function
$\rho_\alpha^{\mathrm{norm}}(x) = Z_{\mathrm{approx}}(F, \sigma, \alpha)^{-1}
\exp\!\left(-\frac{F}{\sigma^\alpha \Gamma(\alpha)}|x|^{\alpha - 1}\right)$. -/
noncomputable def stretchedExpApproxPDF (F σ α x : ℝ) : ℝ :=
  (F ^ (1 / (α - 1)) /
      (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) * Real.Gamma (α / (α - 1)))) *
    stretchedExpProfile F σ α x

/-- Definitional unfolding of `stretchedExpApproxPDF`. -/
lemma stretchedExpApproxPDF_def (F σ α x : ℝ) :
    stretchedExpApproxPDF F σ α x =
      (F ^ (1 / (α - 1)) /
          (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) * Real.Gamma (α / (α - 1)))) *
        stretchedExpProfile F σ α x := by
  rw [stretchedExpApproxPDF]

/-- Paper's literal probability density formula in `\label{alphapdf}` (Eq. 24):
$\rho_\alpha(x) = \frac{F}{2\sigma^\alpha} \frac{\Gamma(\alpha)^{1/(\alpha - 1)}}
{\Gamma(\alpha / (\alpha - 1))} E_{\alpha - 1}(-(F / \sigma^\alpha)|x|^{\alpha - 1})$. -/
noncomputable def paperAlphaPDF (F σ α x : ℝ) : ℝ :=
  (F / (2 * σ ^ α)) *
    (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1))) *
      steadyMittagLefflerProfile F σ α x

/-- Definitional unfolding of `paperAlphaPDF`. -/
lemma paperAlphaPDF_def (F σ α x : ℝ) :
    paperAlphaPDF F σ α x =
      (F / (2 * σ ^ α)) *
        (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1))) *
          steadyMittagLefflerProfile F σ α x := by
  rw [paperAlphaPDF]

/-- Spatial symmetry $\rho_\alpha^{\mathrm{norm}}(-x) = \rho_\alpha^{\mathrm{norm}}(x)$. -/
theorem stretchedExpApproxPDF_neg (F σ α x : ℝ) :
    stretchedExpApproxPDF F σ α (-x) = stretchedExpApproxPDF F σ α x := by
  rw [stretchedExpApproxPDF_def, stretchedExpApproxPDF_def, stretchedExpProfile_def,
    stretchedExpProfile_def, abs_neg]

/-- Spatial symmetry $\rho_\alpha(-x) = \rho_\alpha(x)$. -/
theorem paperAlphaPDF_neg (F σ α x : ℝ) :
    paperAlphaPDF F σ α (-x) = paperAlphaPDF F σ α x := by
  rw [paperAlphaPDF_def, paperAlphaPDF_def, steadyMittagLefflerProfile_neg]

/-- Peak value of `paperAlphaPDF` at the equilibrium corner node $x = 0$ (`\label{fig:linwell}`). -/
theorem paperAlphaPDF_zero (F σ : ℝ) {α : ℝ} (hα : 1 < α) :
    paperAlphaPDF F σ α 0 =
      (F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1))) := by
  rw [paperAlphaPDF_def, steadyMittagLefflerProfile_zero F σ hα, mul_one]

/-- Because `steadyMittagLefflerProfile F σ α` has a non-integrable $|x|^{-(\alpha - 1)}$ tail
for $1 < \alpha < 2$, `paperAlphaPDF F σ α` is not Lebesgue integrable on $\mathbb{R}$. -/
theorem not_integrable_paperAlphaPDF {F σ α : ℝ}
    (hF : 0 < F) (hσ : 0 < σ) (hα1 : 1 < α) (hα2 : α < 2) :
    ¬ Integrable (paperAlphaPDF F σ α) := by
  intro hint
  have ha0 : 0 < α - 1 := sub_pos.mpr hα1
  have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (α / (α - 1)) := Real.Gamma_pos_of_pos (div_pos (by linarith) ha0)
  let C : ℝ := (F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1)))
  have hC : C ≠ 0 := by dsimp only [C]; positivity
  have hfn : steadyMittagLefflerProfile F σ α = fun x : ℝ ↦ C⁻¹ * paperAlphaPDF F σ α x := by
    ext x
    rw [paperAlphaPDF_def]
    change steadyMittagLefflerProfile F σ α x = C⁻¹ * (C * steadyMittagLefflerProfile F σ α x)
    rw [inv_mul_cancel_left₀ hC]
  have hint' : Integrable (steadyMittagLefflerProfile F σ α) := by
    rw [hfn]
    exact hint.const_mul C⁻¹
  exact not_integrable_steadyMittagLefflerProfile hF hσ hα1 hα2 hint'

/-- Evaluation of the rescaled $b$-integral in Eq. (23):
$2 c^{1/a} \int_0^\infty \exp(-c b^a / \Gamma(1 + a))\,db =
2 \Gamma(1 + 1/a) \Gamma(1 + a)^{1/a}$ for $a > 0, c > 0$. -/
theorem integral_paperRescaledStretchedExp {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    2 * c ^ (1 / a) * ∫ b in Ioi (0 : ℝ), Real.exp (-c * b ^ a / Real.Gamma (1 + a)) =
      2 * Real.Gamma (1 + 1 / a) * Real.Gamma (1 + a) ^ (1 / a) := by
  have hG : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have hκ : 0 < c / Real.Gamma (1 + a) := by positivity
  have hcongr : ∫ b in Ioi (0 : ℝ), Real.exp (-c * b ^ a / Real.Gamma (1 + a)) =
      ∫ b in Ioi (0 : ℝ), Real.exp (-(c / Real.Gamma (1 + a)) * b ^ a) :=
    setIntegral_congr_fun measurableSet_Ioi fun b _ ↦ by ring_nf
  rw [hcongr, integral_exp_neg_mul_rpow ha hκ, add_comm (1 / a) 1]
  have hpow : (c / Real.Gamma (1 + a)) ^ (-1 / a) =
      Real.Gamma (1 + a) ^ (1 / a) / c ^ (1 / a) := by
    rw [neg_div, Real.rpow_neg hκ.le, Real.div_rpow hc.le hG.le, inv_div]
  rw [hpow]
  have hc_ne : c ^ (1 / a) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  field_simp [hc_ne]

/-- Integrability of `stretchedExpProfile F σ α` on $\mathbb{R}$ for $\alpha > 1$ and
$F, \sigma > 0$. -/
theorem integrable_stretchedExpProfile {F σ α : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hα : 1 < α) :
    Integrable (stretchedExpProfile F σ α) := by
  have ha : 0 < α - 1 := by linarith
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 < F / (σ ^ α * Real.Gamma α) := by positivity
  have hint_pos : IntegrableOn (fun x : ℝ ↦ Real.exp (-(F / (σ ^ α * Real.Gamma α)) * x ^ (α - 1)))
      (Ioi (0 : ℝ)) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := α - 1) (s := 0)
      (b := F / (σ ^ α * Real.Gamma α)) (by norm_num) ha hb
  refine integrable_of_even_Ioi' ?_ fun x ↦ by
    rw [stretchedExpProfile_def, stretchedExpProfile_def, abs_neg]
  exact hint_pos.congr_fun (fun x hx ↦ by
    rw [stretchedExpProfile_def, abs_of_pos hx]) measurableSet_Ioi

/-- Exact normalization integral of the stretched-exponential profile on $\mathbb{R}$:
$\int_{-\infty}^\infty \exp\!\left(-\frac{F}{\sigma^\alpha \Gamma(\alpha)}|x|^{\alpha - 1}\right)dx
= Z_{\mathrm{approx}}(F, \sigma, \alpha)$ (correcting the missing $\sigma$ and inverted scaling
exponent in Eqs. 23–24). -/
theorem integral_stretchedExpProfile {F σ α : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hα : 1 < α) :
    ∫ x : ℝ, stretchedExpProfile F σ α x = stretchedExpNormConst F σ α := by
  have ha : 0 < α - 1 := by linarith
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  let κ : ℝ := F / (σ ^ α * Real.Gamma α)
  have hκ : 0 < κ := by positivity
  rw [integral_eq_two_mul_Ioi_of_even' (integrable_stretchedExpProfile hF hσ hα) fun x ↦ by
    rw [stretchedExpProfile_def, stretchedExpProfile_def, abs_neg]]
  have hcongr : ∫ x in Ioi (0 : ℝ), stretchedExpProfile F σ α x =
      ∫ x in Ioi (0 : ℝ), Real.exp (-κ * x ^ (α - 1)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
      rw [stretchedExpProfile_def, abs_of_pos hx]
  rw [hcongr, integral_exp_neg_mul_rpow ha hκ]
  have hidx : 1 / (α - 1) + 1 = α / (α - 1) := by
    field_simp [ha.ne']
    ring
  rw [hidx, stretchedExpNormConst_def]
  have hκ_pow : κ ^ (-1 / (α - 1)) =
      (σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1))) / F ^ (1 / (α - 1)) := by
    rw [neg_div, Real.rpow_neg hκ.le, Real.div_rpow hF.le (by positivity), inv_div,
      Real.mul_rpow (Real.rpow_nonneg hσ.le _) hG.le, ← Real.rpow_mul hσ.le,
      show α * (1 / (α - 1)) = α / (α - 1) by ring]
  rw [hκ_pow]
  ring

/-- `stretchedExpApproxPDF F σ α` integrates to $1$ on $\mathbb{R}$ for every $\alpha > 1$ and
$F, \sigma > 0$. -/
theorem integral_stretchedExpApproxPDF {F σ α : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hα : 1 < α) :
    ∫ x : ℝ, stretchedExpApproxPDF F σ α x = 1 := by
  have ha : 0 < α - 1 := by linarith
  have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (α / (α - 1)) := Real.Gamma_pos_of_pos (div_pos (by linarith) ha)
  have hden : 2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
      Real.Gamma (α / (α - 1)) ≠ 0 := by positivity
  have hnum : F ^ (1 / (α - 1)) ≠ 0 := by positivity
  have hfn : stretchedExpApproxPDF F σ α =
      fun x : ℝ ↦ (F ^ (1 / (α - 1)) /
        (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) * Real.Gamma (α / (α - 1)))) *
          stretchedExpProfile F σ α x :=
    funext (stretchedExpApproxPDF_def F σ α)
  rw [hfn, integral_const_mul, integral_stretchedExpProfile hF hσ hα, stretchedExpNormConst_def]
  field_simp [hden, hnum]

/-- Mean position under `stretchedExpApproxPDF` vanishes: $\langle x \rangle = 0$. -/
theorem integral_mul_stretchedExpApproxPDF {F σ α : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hα : 1 < α) :
    ∫ x : ℝ, x * stretchedExpApproxPDF F σ α x = 0 := by
  have ha : 0 < α - 1 := by linarith
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hb : 0 < F / (σ ^ α * Real.Gamma α) := by positivity
  have hint_pos : IntegrableOn
      (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-(F / (σ ^ α * Real.Gamma α)) * x ^ (α - 1)))
      (Ioi (0 : ℝ)) :=
    integrableOn_rpow_mul_exp_neg_mul_rpow (p := α - 1) (s := 1)
      (b := F / (σ ^ α * Real.Gamma α)) (by norm_num) ha hb
  have hint_even : Integrable (fun x : ℝ ↦ |x| * stretchedExpProfile F σ α x) := by
    refine integrable_of_even_Ioi' ?_ fun x ↦ by
      rw [abs_neg, stretchedExpProfile_def, stretchedExpProfile_def, abs_neg]
    exact hint_pos.congr_fun (fun x hx ↦ by
      dsimp only
      rw [abs_of_pos hx, Real.rpow_one, stretchedExpProfile_def, abs_of_pos hx])
      measurableSet_Ioi
  have hint_odd : Integrable (fun x : ℝ ↦ x * stretchedExpApproxPDF F σ α x) := by
    have hG2 : 0 < Real.Gamma (α / (α - 1)) := Real.Gamma_pos_of_pos (div_pos (by linarith) ha)
    refine (hint_even.const_mul
      (F ^ (1 / (α - 1)) /
        (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
          Real.Gamma (α / (α - 1))))).mono'
      (Continuous.aestronglyMeasurable ?_) ?_
    · have hfn : (fun x : ℝ ↦ x * stretchedExpApproxPDF F σ α x) =
          fun x : ℝ ↦ x * ((F ^ (1 / (α - 1)) /
            (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
              Real.Gamma (α / (α - 1)))) *
            Real.exp (-(F / (σ ^ α * Real.Gamma α)) * |x| ^ (α - 1))) := by
        ext x
        rw [stretchedExpApproxPDF_def, stretchedExpProfile_def]
      rw [hfn]
      fun_prop
    · filter_upwards with x
      have hpref_nn : 0 ≤ F ^ (1 / (α - 1)) /
          (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
            Real.Gamma (α / (α - 1))) := by positivity
      have hprof_pos : 0 < stretchedExpProfile F σ α x := by
        rw [stretchedExpProfile_def]; exact Real.exp_pos _
      rw [Real.norm_eq_abs, stretchedExpApproxPDF_def, abs_mul, abs_mul,
        abs_of_nonneg hpref_nn, abs_of_pos hprof_pos]
      ring_nf
      rfl
  have hsplit := integral_add_compl (measurableSet_Iic : MeasurableSet (Iic (0 : ℝ))) hint_odd
  rw [compl_Iic] at hsplit
  have hneg : ∫ x in Iic (0 : ℝ), x * stretchedExpApproxPDF F σ α x =
      -(∫ x in Ioi (0 : ℝ), x * stretchedExpApproxPDF F σ α x) := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [stretchedExpApproxPDF_neg]
    ring
  linarith

/-! ### Monotone Decay Away from the Equilibrium Corner Node (`\label{fig:linwell}`) -/

/-- Strict monotone decay of `stretchedExpApproxPDF F σ α` on $[0, \infty)$ for $F, \sigma > 0$
and $\alpha > 1$ (`\label{fig:linwell}`). -/
theorem strictAntiOn_stretchedExpApproxPDF_Ici {F σ α : ℝ}
    (hF : 0 < F) (hσ : 0 < σ) (hα : 1 < α) :
    StrictAntiOn (stretchedExpApproxPDF F σ α) (Ici 0) := by
  intro x hx y hy hxy
  have ha : 0 < α - 1 := sub_pos.mpr hα
  have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (α / (α - 1)) := Real.Gamma_pos_of_pos (div_pos (by linarith) ha)
  have hpref : 0 < F ^ (1 / (α - 1)) /
      (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
        Real.Gamma (α / (α - 1))) := by positivity
  have hκ : 0 < F / (σ ^ α * Real.Gamma α) := by positivity
  rw [stretchedExpApproxPDF_def, stretchedExpApproxPDF_def, stretchedExpProfile_def,
    stretchedExpProfile_def, abs_of_nonneg hx, abs_of_nonneg hy]
  refine mul_lt_mul_of_pos_left ?_ hpref
  rw [Real.exp_lt_exp]
  have hrp : x ^ (α - 1) < y ^ (α - 1) := Real.rpow_lt_rpow hx hxy ha
  nlinarith

/-- Strict peak at the equilibrium corner node $x_0 = 0$ for `stretchedExpApproxPDF`
(`\label{fig:linwell}`): for $F, \sigma > 0$, $\alpha > 1$, and $x \ne 0$,
$\rho_\alpha^{\mathrm{norm}}(x) < \rho_\alpha^{\mathrm{norm}}(0)$. -/
theorem stretchedExpApproxPDF_lt_zero {F σ α x : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hα : 1 < α)
    (hx : x ≠ 0) :
    stretchedExpApproxPDF F σ α x < stretchedExpApproxPDF F σ α 0 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [← stretchedExpApproxPDF_neg]
    exact strictAntiOn_stretchedExpApproxPDF_Ici hF hσ hα le_rfl
      (mem_Ici.mpr (neg_pos.mpr hneg).le) (neg_pos.mpr hneg)
  · exact strictAntiOn_stretchedExpApproxPDF_Ici hF hσ hα le_rfl (mem_Ici.mpr hpos.le) hpos

/-- Strict monotone decay of `paperAlphaPDF F σ α` on $[0, \infty)$ for $F, \sigma > 0$ and
$1 < \alpha \le 2$ (`\label{fig:linwell}`). -/
theorem strictAntiOn_paperAlphaPDF_Ici {F σ α : ℝ}
    (hF : 0 < F) (hσ : 0 < σ) (hα1 : 1 < α) (hα2 : α ≤ 2) :
    StrictAntiOn (paperAlphaPDF F σ α) (Ici 0) := by
  have ha0 : 0 < α - 1 := sub_pos.mpr hα1
  have ha1 : α - 1 ≤ 1 := by linarith
  have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (α / (α - 1)) := Real.Gamma_pos_of_pos (div_pos (by linarith) ha0)
  have hpref : 0 < (F / (2 * σ ^ α)) *
      (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1))) := by positivity
  have hcont : ContinuousOn (paperAlphaPDF F σ α) (Ici 0) := by
    have hfn : paperAlphaPDF F σ α = fun s : ℝ ↦
        ((F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1)))) *
          Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * |s| ^ (α - 1)) := by
      ext s
      rw [paperAlphaPDF_def, steadyMittagLefflerProfile_def]
    rw [hfn]
    exact (continuous_const.mul ((Real.contDiff_mittagLefflerOne ha0).continuous.comp
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr ha0.le)))).continuousOn
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) hcont fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  have hev : steadyMittagLefflerProfile F σ α =ᶠ[𝓝 x]
      fun s : ℝ ↦ Real.mittagLefflerOne (α - 1) (-(F / σ ^ α) * s ^ (α - 1)) := by
    filter_upwards [eventually_gt_nhds hx0] with s hs
    rw [steadyMittagLefflerProfile_def, abs_of_pos hs]
  have hd_ml :=
    (Real.hasDerivAt_mittagLefflerOne_mul_rpow ha0 (-(F / σ ^ α)) hx0).congr_of_eventuallyEq hev
  have hd_pdf : HasDerivAt (paperAlphaPDF F σ α)
      (((F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1)))) *
        (-(F / σ ^ α) * x ^ ((α - 1) - 1) *
          Real.mittagLeffler (α - 1) (α - 1) (-(F / σ ^ α) * x ^ (α - 1)))) x := by
    have hfun : paperAlphaPDF F σ α = fun s : ℝ ↦
        ((F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1)))) *
          steadyMittagLefflerProfile F σ α s :=
      funext (paperAlphaPDF_def F σ α)
    rw [hfun]
    exact hd_ml.const_mul _
  rw [hd_pdf.deriv]
  have hml_pos : 0 < Real.mittagLeffler (α - 1) (α - 1) (-(F / σ ^ α) * x ^ (α - 1)) := by
    have h1 := Real.mittagLeffler_neg_pos ha0 ha1 le_rfl
      (by positivity : 0 ≤ (F / σ ^ α) * x ^ (α - 1))
    simpa only [neg_mul] using h1
  have hxr : 0 < x ^ ((α - 1) - 1) := Real.rpow_pos_of_pos hx0 _
  have hκ : 0 < F / σ ^ α := by positivity
  have hneg_prod :
      ((F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1)))) *
        (-(F / σ ^ α) * x ^ ((α - 1) - 1) *
          Real.mittagLeffler (α - 1) (α - 1) (-(F / σ ^ α) * x ^ (α - 1))) =
      -(((F / (2 * σ ^ α)) * (Real.Gamma α ^ (1 / (α - 1)) / Real.Gamma (α / (α - 1)))) *
        ((F / σ ^ α) * x ^ ((α - 1) - 1) *
          Real.mittagLeffler (α - 1) (α - 1) (-(F / σ ^ α) * x ^ (α - 1)))) := by
    ring
  rw [hneg_prod]
  exact neg_lt_zero.mpr (by positivity)

/-- Strict peak at the equilibrium corner node $x_0 = 0$ for `paperAlphaPDF`
(`\label{fig:linwell}`): for $F, \sigma > 0$, $1 < \alpha \le 2$, and $x \ne 0$,
$\rho_\alpha(x) < \rho_\alpha(0)$. -/
theorem paperAlphaPDF_lt_zero {F σ α x : ℝ} (hF : 0 < F) (hσ : 0 < σ) (hα1 : 1 < α)
    (hα2 : α ≤ 2) (hx : x ≠ 0) :
    paperAlphaPDF F σ α x < paperAlphaPDF F σ α 0 := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · rw [← paperAlphaPDF_neg]
    exact strictAntiOn_paperAlphaPDF_Ici hF hσ hα1 hα2 le_rfl
      (mem_Ici.mpr (neg_pos.mpr hneg).le) (neg_pos.mpr hneg)
  · exact strictAntiOn_paperAlphaPDF_Ici hF hσ hα1 hα2 le_rfl (mem_Ici.mpr hpos.le) hpos

/-! ### Boundary Reductions at $\alpha = 2$ and $\alpha \to 1^+$ (Eq. 25) -/

/-- Boundary reduction at $\alpha = 2$ (Eq. 25b): `paperAlphaPDF F σ 2` reduces identically to
the Laplace density `gaussianLaplacePDF F σ`. -/
theorem paperAlphaPDF_two_eq_gaussianLaplacePDF (F σ x : ℝ) :
    paperAlphaPDF F σ 2 x = gaussianLaplacePDF F σ x := by
  have hσ2 : σ ^ (2 : ℝ) = σ ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [paperAlphaPDF_def, steadyProfile_alpha_two, gaussianLaplacePDF_def,
    show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num,
    Real.Gamma_two, div_one, Real.one_rpow, hσ2]
  ring

/-- Boundary reduction of `stretchedExpApproxPDF` at $\alpha = 2$. -/
theorem stretchedExpApproxPDF_two_eq_gaussianLaplacePDF (F σ x : ℝ) :
    stretchedExpApproxPDF F σ 2 x = gaussianLaplacePDF F σ x := by
  have hσ2 : σ ^ (2 : ℝ) = σ ^ 2 := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  rw [stretchedExpApproxPDF_def, stretchedExpProfile_def, gaussianLaplacePDF_def,
    show (2 : ℝ) - 1 = 1 by norm_num, show (2 : ℝ) / 1 = 2 by norm_num, div_one,
    Real.rpow_one, Real.rpow_one, Real.rpow_one, Real.Gamma_two, hσ2]
  simp only [mul_one]

private lemma tendsto_inv_Gamma_atTop :
    Tendsto (fun y : ℝ ↦ (Real.Gamma y)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop.mpr fun B ↦ ?_)
  obtain ⟨N, hN⟩ := exists_nat_ge (max 2 B)
  have h2N : (2 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
  have hBN : B ≤ N := le_trans (le_max_right _ _) hN
  refine eventually_atTop.mpr ⟨(N + 1 : ℝ), fun y hy ↦ ?_⟩
  have h2y : (2 : ℝ) ≤ y := by linarith
  have hmono : Real.Gamma (N + 1 : ℝ) ≤ Real.Gamma y :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn
      (mem_Ici.mpr (by linarith)) (mem_Ici.mpr h2y) hy
  have hnat : (Nat.factorial N : ℝ) = Real.Gamma (N + 1 : ℝ) :=
    (Real.Gamma_nat_eq_factorial N).symm
  have hle_fac : (N : ℝ) ≤ (Nat.factorial N : ℝ) := by
    exact_mod_cast Nat.self_le_factorial N
  linarith

private lemma tendsto_inv_Gamma_div_sub_one_right :
    Tendsto (fun α : ℝ ↦ (Real.Gamma (α / (α - 1)))⁻¹) (𝓝[>] 1) (𝓝 0) := by
  have hdiv : Tendsto (fun α : ℝ ↦ α / (α - 1)) (𝓝[>] 1) atTop := by
    have hinv : Tendsto (fun α : ℝ ↦ (α - 1)⁻¹) (𝓝[>] 1) atTop := by
      refine Tendsto.inv_tendsto_nhdsGT_zero ?_
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hc : Continuous (fun α : ℝ ↦ α - 1) := continuous_id.sub continuous_const
        simpa only [sub_self] using
          hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (1 : ℝ) ≤ 𝓝 1)
      · filter_upwards [self_mem_nhdsWithin] with α hα
        exact sub_pos.mpr hα
    have heq : (fun α : ℝ ↦ α / (α - 1)) =ᶠ[𝓝[>] 1] fun α : ℝ ↦ (α - 1)⁻¹ + 1 := by
      filter_upwards [self_mem_nhdsWithin] with α hα
      have hne : α - 1 ≠ 0 := (sub_pos.mpr hα).ne'
      field_simp [hne]
      ring
    exact Tendsto.congr' heq.symm (hinv.atTop_add tendsto_const_nhds)
  exact tendsto_inv_Gamma_atTop.comp hdiv

private lemma Gamma_le_one_of_Ioo_one_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    Real.Gamma α ≤ 1 := by
  have hG1_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hconv := Real.convexOn_log_Gamma
  have hw1 : 0 ≤ 2 - α := by linarith
  have hw2 : 0 ≤ α - 1 := by linarith
  have hwsum : (2 - α) + (α - 1) = 1 := by ring
  have hcomb : (2 - α) • (1 : ℝ) + (α - 1) • (2 : ℝ) = α := by
    simp only [smul_eq_mul]; ring
  have hineq := hconv.2 zero_lt_one zero_lt_two hw1 hw2 hwsum
  rw [hcomb] at hineq
  simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_one, Real.Gamma_two,
    Real.log_one, mul_zero, add_zero] at hineq
  simpa only [Real.exp_zero] using (Real.log_le_iff_le_exp hG1_pos).mp hineq

private lemma inv_Gamma_rpow_le_pi_of_Ioo_one_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    (Real.Gamma α ^ (1 / (α - 1)))⁻¹ ≤ Real.pi := by
  have ha0 : 0 < α - 1 := sub_pos.mpr hα1
  have hden : 0 < α - 1 / 2 := by linarith
  have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hGhalf : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  have hconv := Real.convexOn_log_Gamma
  have hw1 : 0 ≤ (α - 1) / (α - 1 / 2) := by positivity
  have hw2 : 0 ≤ (1 / 2) / (α - 1 / 2) := by positivity
  have hwsum : (α - 1) / (α - 1 / 2) + (1 / 2) / (α - 1 / 2) = 1 := by
    calc (α - 1) / (α - 1 / 2) + (1 / 2) / (α - 1 / 2)
        = (α - 1 / 2) * (α - 1 / 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden.ne'
  have hcomb : ((α - 1) / (α - 1 / 2)) • (1 / 2 : ℝ) +
      ((1 / 2) / (α - 1 / 2)) • α = 1 := by
    simp only [smul_eq_mul]
    calc (α - 1) / (α - 1 / 2) * (1 / 2) + (1 / 2) / (α - 1 / 2) * α
        = (α - 1 / 2) * (α - 1 / 2)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ hden.ne'
  have hineq := hconv.2 (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : (0 : ℝ) < α)
    hw1 hw2 hwsum
  rw [hcomb] at hineq
  simp only [smul_eq_mul, Function.comp_apply, Real.Gamma_one, Real.log_one] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq (by linarith : 0 ≤ 2 * (α - 1 / 2))
  have hrhs : 2 * (α - 1 / 2) *
      ((α - 1) / (α - 1 / 2) * Real.log (Real.Gamma (1 / 2)) +
        (1 / 2) / (α - 1 / 2) * Real.log (Real.Gamma α)) =
      (α - 1) * (2 * Real.log (Real.Gamma (1 / 2))) + Real.log (Real.Gamma α) := by
    calc 2 * (α - 1 / 2) *
          ((α - 1) / (α - 1 / 2) * Real.log (Real.Gamma (1 / 2)) +
            (1 / 2) / (α - 1 / 2) * Real.log (Real.Gamma α))
        = ((α - 1) * (2 * Real.log (Real.Gamma (1 / 2))) + Real.log (Real.Gamma α)) *
            ((α - 1 / 2) * (α - 1 / 2)⁻¹) := by ring
      _ = (α - 1) * (2 * Real.log (Real.Gamma (1 / 2))) + Real.log (Real.Gamma α) := by
          rw [mul_inv_cancel₀ hden.ne', mul_one]
  rw [mul_zero, hrhs, Real.Gamma_one_half_eq] at hmul
  have hlogpi : 2 * Real.log (Real.sqrt Real.pi) = Real.log Real.pi := by
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, ← Real.log_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [hlogpi] at hmul
  have hdiv : -Real.log Real.pi ≤ Real.log (Real.Gamma α) / (α - 1) := by
    rw [le_div_iff₀ ha0]
    linarith
  rw [← Real.log_inv, div_eq_mul_inv, mul_comm, ← Real.log_rpow hGα,
    Real.log_le_log_iff (inv_pos.mpr Real.pi_pos) (Real.rpow_pos_of_pos hGα _)] at hdiv
  rw [one_div]
  exact inv_le_of_inv_le₀ Real.pi_pos hdiv

/-- Boundary limit as $\alpha \to 1^+$ (Eq. 25a, `\label{fig:linwell}`): for every $F > 0,
$\sigma > 0$, and $x \in \mathbb{R}$, `paperAlphaPDF F σ α x → 0` as $\alpha \to 1^+$. -/
theorem tendsto_paperAlphaPDF_one_right {F σ : ℝ} (hF : 0 < F) (hσ : 0 < σ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ paperAlphaPDF F σ α x) (𝓝[>] 1) (𝓝 0) := by
  have hpref : Tendsto (fun α : ℝ ↦ F / (2 * σ ^ α)) (𝓝[>] 1) (𝓝 (F / (2 * σ ^ (1 : ℝ)))) := by
    have hpow : Tendsto (fun α : ℝ ↦ σ ^ α) (𝓝[>] 1) (𝓝 (σ ^ (1 : ℝ))) :=
      (Real.continuousAt_const_rpow hσ.ne').tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.div (tendsto_const_nhds.mul hpow) (by positivity)
  have hupper : Tendsto (fun α : ℝ ↦ (F / (2 * σ ^ α)) * (Real.Gamma (α / (α - 1)))⁻¹)
      (𝓝[>] 1) (𝓝 0) := by
    simpa only [mul_zero] using hpref.mul tendsto_inv_Gamma_div_sub_one_right
  have hIoo : Ioo (1 : ℝ) 2 ∈ 𝓝[>] 1 := Ioo_mem_nhdsGT one_lt_two
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hIoo] with α hα
    have ha0 : 0 < α - 1 := sub_pos.mpr hα.1
    have ha1 : α - 1 ≤ 1 := by linarith [hα.2]
    have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith [hα.1])
    have hG2 : 0 < Real.Gamma (α / (α - 1)) :=
      Real.Gamma_pos_of_pos (div_pos (by linarith [hα.1]) ha0)
    have hml_nonneg : 0 ≤ steadyMittagLefflerProfile F σ α x := by
      rw [steadyMittagLefflerProfile_def, Real.mittagLefflerOne_def]
      simpa only [neg_mul] using (Real.mittagLeffler_neg_pos (β := 1) ha0 ha1 ha1
        (by positivity : 0 ≤ (F / σ ^ α) * |x| ^ (α - 1))).le
    rw [paperAlphaPDF_def]
    positivity
  · filter_upwards [hIoo] with α hα
    have ha0 : 0 < α - 1 := sub_pos.mpr hα.1
    have ha1 : α - 1 ≤ 1 := by linarith [hα.2]
    have hG1_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith [hα.1])
    have hG2_pos : 0 < Real.Gamma (α / (α - 1)) :=
      Real.Gamma_pos_of_pos (div_pos (by linarith [hα.1]) ha0)
    have hG1_pow_le : Real.Gamma α ^ (1 / (α - 1)) ≤ 1 :=
      Real.rpow_le_one hG1_pos.le (Gamma_le_one_of_Ioo_one_two hα.1 hα.2) (by positivity)
    have hml_le : steadyMittagLefflerProfile F σ α x ≤ 1 := by
      rw [steadyMittagLefflerProfile_def, Real.mittagLefflerOne_def]
      have hle := Real.mittagLeffler_neg_le_inv_Gamma (β := 1) ha0 ha1 ha1
        (by positivity : 0 ≤ (F / σ ^ α) * |x| ^ (α - 1))
      rw [Real.Gamma_one, inv_one] at hle
      simpa only [neg_mul] using hle
    have hml_nonneg : 0 ≤ steadyMittagLefflerProfile F σ α x := by
      rw [steadyMittagLefflerProfile_def, Real.mittagLefflerOne_def]
      simpa only [neg_mul] using (Real.mittagLeffler_neg_pos (β := 1) ha0 ha1 ha1
        (by positivity : 0 ≤ (F / σ ^ α) * |x| ^ (α - 1))).le
    rw [paperAlphaPDF_def, div_eq_mul_inv]
    have h1 : Real.Gamma α ^ (1 / (α - 1)) * (Real.Gamma (α / (α - 1)))⁻¹ ≤
        1 * (Real.Gamma (α / (α - 1)))⁻¹ :=
      mul_le_mul_of_nonneg_right hG1_pow_le (inv_nonneg.mpr hG2_pos.le)
    have h2 : (Real.Gamma α ^ (1 / (α - 1)) * (Real.Gamma (α / (α - 1)))⁻¹) *
        steadyMittagLefflerProfile F σ α x ≤ (Real.Gamma (α / (α - 1)))⁻¹ * 1 := by
      calc (Real.Gamma α ^ (1 / (α - 1)) * (Real.Gamma (α / (α - 1)))⁻¹) *
            steadyMittagLefflerProfile F σ α x
          ≤ (1 * (Real.Gamma (α / (α - 1)))⁻¹) * 1 :=
            mul_le_mul h1 hml_le hml_nonneg (by positivity)
        _ = (Real.Gamma (α / (α - 1)))⁻¹ * 1 := by ring
    have hpref_pos : 0 ≤ F / (2 * σ ^ α) := by positivity
    calc F / (2 * σ ^ α) * (Real.Gamma α ^ (1 / (α - 1)) * (Real.Gamma (α / (α - 1)))⁻¹) *
          steadyMittagLefflerProfile F σ α x
        = (F / (2 * σ ^ α)) * ((Real.Gamma α ^ (1 / (α - 1)) * (Real.Gamma (α / (α - 1)))⁻¹) *
            steadyMittagLefflerProfile F σ α x) := by ring
      _ ≤ (F / (2 * σ ^ α)) * ((Real.Gamma (α / (α - 1)))⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left h2 hpref_pos
      _ = F / (2 * σ ^ α) * (Real.Gamma (α / (α - 1)))⁻¹ := by ring

/-- Boundary limit as $\alpha \to 1^+$ for `stretchedExpApproxPDF` under the Lévy regime
$0 < F < \sigma$: $\rho_\alpha^{\mathrm{norm}}(x) \to 0$ as $\alpha \to 1^+$. -/
theorem tendsto_stretchedExpApproxPDF_one_right {F σ : ℝ} (hF : 0 < F) (hFσ : F < σ) (x : ℝ) :
    Tendsto (fun α : ℝ ↦ stretchedExpApproxPDF F σ α x) (𝓝[>] 1) (𝓝 0) := by
  have hσ : 0 < σ := lt_trans hF hFσ
  have hupper : Tendsto (fun α : ℝ ↦ (Real.pi / (2 * σ)) * (Real.Gamma (α / (α - 1)))⁻¹)
      (𝓝[>] 1) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul tendsto_inv_Gamma_div_sub_one_right
  have hIoo : Ioo (1 : ℝ) 2 ∈ 𝓝[>] 1 := Ioo_mem_nhdsGT one_lt_two
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α hα
    have ha0 : 0 < α - 1 := sub_pos.mpr hα
    have hG1 : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
    have hG2 : 0 < Real.Gamma (α / (α - 1)) :=
      Real.Gamma_pos_of_pos (div_pos (by linarith) ha0)
    rw [stretchedExpApproxPDF_def, stretchedExpProfile_def]
    positivity
  · filter_upwards [hIoo] with α hα
    have ha0 : 0 < α - 1 := sub_pos.mpr hα.1
    have hG1_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith [hα.1])
    have hG2_pos : 0 < Real.Gamma (α / (α - 1)) :=
      Real.Gamma_pos_of_pos (div_pos (by linarith [hα.1]) ha0)
    have hG1_inv_le : (Real.Gamma α ^ (1 / (α - 1)))⁻¹ ≤ Real.pi :=
      inv_Gamma_rpow_le_pi_of_Ioo_one_two hα.1 hα.2
    have hq_le1 : F / σ ≤ 1 := (div_le_one hσ).mpr hFσ.le
    have hq_pow_le : (F / σ) ^ (1 / (α - 1)) ≤ 1 :=
      Real.rpow_le_one (div_nonneg hF.le hσ.le) hq_le1 (by positivity)
    have hσ_split : σ ^ (α / (α - 1)) = σ ^ (1 / (α - 1)) * σ := by
      nth_rw 3 [← Real.rpow_one σ]
      rw [← Real.rpow_add hσ]
      congr 1
      field_simp [ha0.ne']
      ring
    have hexp_le : stretchedExpProfile F σ α x ≤ 1 := by
      rw [stretchedExpProfile_def, Real.exp_le_one_iff]
      have hnonneg : 0 ≤ (F / (σ ^ α * Real.Gamma α)) * |x| ^ (α - 1) := by positivity
      linarith
    have hexp_nn : 0 ≤ stretchedExpProfile F σ α x := by
      rw [stretchedExpProfile_def]
      positivity
    have hratio : F ^ (1 / (α - 1)) / (2 * σ ^ (α / (α - 1))) =
        (F / σ) ^ (1 / (α - 1)) * (1 / (2 * σ)) := by
      rw [Real.div_rpow hF.le hσ.le, hσ_split]
      ring
    have hsplit_pref :
        F ^ (1 / (α - 1)) /
          (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
            Real.Gamma (α / (α - 1))) =
        (F ^ (1 / (α - 1)) / (2 * σ ^ (α / (α - 1)))) *
          (Real.Gamma α ^ (1 / (α - 1)))⁻¹ * (Real.Gamma (α / (α - 1)))⁻¹ := by
      ring
    rw [stretchedExpApproxPDF_def]
    calc (F ^ (1 / (α - 1)) /
          (2 * σ ^ (α / (α - 1)) * Real.Gamma α ^ (1 / (α - 1)) *
            Real.Gamma (α / (α - 1)))) *
            stretchedExpProfile F σ α x
        = ((F / σ) ^ (1 / (α - 1)) * (1 / (2 * σ))) *
            ((Real.Gamma α ^ (1 / (α - 1)))⁻¹ * (Real.Gamma (α / (α - 1)))⁻¹) *
              stretchedExpProfile F σ α x := by
          rw [hsplit_pref, hratio]
          ring
      _ ≤ (1 * (1 / (2 * σ))) * (Real.pi * (Real.Gamma (α / (α - 1)))⁻¹) * 1 := by
          gcongr
      _ = (Real.pi / (2 * σ)) * (Real.Gamma (α / (α - 1)))⁻¹ := by ring

/-! ### Prefactor Comparison and Figure 4 Benchmark Evaluations (`\label{fig:linwell}`) -/

/-- Exact Figure 4 (`\label{fig:linwell}`) Gaussian-boundary peak height at $F = 0.75$,
$\sigma = 1.25$, $\alpha = 2$: $\rho_2(0) = 6/25 = 0.24$. -/
theorem paperAlphaPDF_fig4_alpha_two_zero :
    paperAlphaPDF (3 / 4) (5 / 4) 2 0 = 6 / 25 := by
  rw [paperAlphaPDF_two_eq_gaussianLaplacePDF, gaussianLaplacePDF_def]
  norm_num

/-- Exact Figure 4 (`\label{fig:linwell}`) peak height at $F = 0.75$, $\sigma = 1.25$, and
$\alpha = 1.50$: $\rho_{3/2}(0) = 3\pi / (40\sqrt{5})$. -/
theorem paperAlphaPDF_fig4_alpha_three_halves_zero :
    paperAlphaPDF (3 / 4) (5 / 4) (3 / 2) 0 = 3 * Real.pi / (40 * Real.sqrt 5) := by
  rw [paperAlphaPDF_zero (3 / 4) (5 / 4) (by norm_num),
    show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
    show (3 : ℝ) / 2 / (1 / 2) = 3 by norm_num,
    show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_two, mul_one]
  have hsig : ((5 : ℝ) / 4) ^ ((3 : ℝ) / 2) = 5 * Real.sqrt 5 / 8 := by
    have hsplit : ((5 : ℝ) / 4) ^ ((3 : ℝ) / 2) =
        ((5 : ℝ) / 4) ^ (1 : ℝ) * ((5 : ℝ) / 4) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add (by norm_num)]
      norm_num
    rw [hsplit, Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div (by norm_num)]
    have hsq4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq4]
    ring
  rw [hG32, hG3, hsig, div_pow, Real.sq_sqrt Real.pi_pos.le]
  have hsq5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp [hsq5]
  ring

/-- Source discrepancy in `\label{normal}` (Eqs. 23–24) at the Figure 4 (`\label{fig:linwell}`)
Lévy benchmark $(F, \sigma, \alpha) = (3/4, 5/4, 3/2)$: the exact normalized peak density
$\rho_{3/2}^{\mathrm{norm}}(0) = 36 / (125\pi)$ is strictly smaller than the paper's unnormalized
prefactor $\rho_{3/2}(0) = 3\pi / (40\sqrt{5})$. -/
theorem stretchedExpApproxPDF_zero_lt_paperAlphaPDF_zero_fig4 :
    stretchedExpApproxPDF (3 / 4) (5 / 4) (3 / 2) 0 <
      paperAlphaPDF (3 / 4) (5 / 4) (3 / 2) 0 := by
  rw [paperAlphaPDF_fig4_alpha_three_halves_zero, stretchedExpApproxPDF_def,
    stretchedExpProfile_def, abs_zero, Real.zero_rpow (by norm_num), mul_zero, Real.exp_zero,
    mul_one, show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num,
    show (3 : ℝ) / 2 / (1 / 2) = 3 by norm_num,
    show (1 : ℝ) / (1 / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast]
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hG3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_two, mul_one]
  have hG32sq : (Real.sqrt Real.pi / 2) ^ (2 : ℕ) = Real.pi / 4 := by
    rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
    norm_num
  rw [hG32, hG3, Real.rpow_natCast, hG32sq]
  have hpi : (3 : ℝ) < Real.pi := by
    have hsin := Real.sin_lt (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 6))
    rw [Real.sin_pi_div_six] at hsin
    linarith
  have hsq5 : Real.sqrt 5 < 9 / 4 := by
    rw [show (9 : ℝ) / 4 = Real.sqrt ((9 / 4) ^ 2) by
      rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Non-equality of the peak normalization prefactors in `\label{alphapdf}` (Eq. 24) and
`stretchedExpApproxPDF` at the Figure 4 (`\label{fig:linwell}`) Lévy benchmark
$(F, \sigma, \alpha) = (3/4, 5/4, 3/2)$. -/
theorem paperAlphaPDF_zero_ne_stretchedExpApproxPDF_zero_fig4 :
    paperAlphaPDF (3 / 4) (5 / 4) (3 / 2) 0 ≠
      stretchedExpApproxPDF (3 / 4) (5 / 4) (3 / 2) 0 :=
  stretchedExpApproxPDF_zero_lt_paperAlphaPDF_zero_fig4.ne'

end Papers.arxiv_2406_16117

end
