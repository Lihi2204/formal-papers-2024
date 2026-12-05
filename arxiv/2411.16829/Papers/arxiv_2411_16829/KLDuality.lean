module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charita Dellaporta, Patrick O'Hara,
   Theodoros Damoulas, "Decision Making under the Exponential Family: Distributionally Robust
   Optimisation with Bayesian Ambiguity Sets", arXiv:2411.16829 (v1),
   https://arxiv.org/abs/2411.16829. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_16829.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Relative-Entropy Convex Conjugate, Unconditional KL-DRO Strong Duality, and Worst-Case Laws

This module formalizes the relative-entropy duality and worst-case distribution theory of
*Decision Making under the Exponential Family: Distributionally Robust Optimisation with Bayesian
Ambiguity Sets* (`arXiv:2411.16829v1`) under standard Lean axioms:

1. **Convex Conjugate of Relative Entropy (Appendix B.1)**:
   - Gibbs–Fenchel variational identity `integral_sub_toReal_klDiv_eq`, upper bound
     `integral_sub_toReal_klDiv_le_log_integral_exp`, unique attainment at `ν.tilted h`,
     supremum identity `klConjugate_eq_log_integral_exp`, and temperature-scaled versions.
2. **Unconditional KL-DRO Strong Duality and $\mathrm{BAS}_{\mathrm{PP}}$ Reformulation
   (Section 3.1, Appendix B.1)**:
   - Weak duality `worstCaseRisk_klBall_le_sInf_klDualObj`, tilted-attainment strong duality,
     and unconditional strong duality `worstCaseRisk_klBall_eq_sInf_klDualObj` for any
     probability measure `ν`, radius `0 ≤ ε`, and loss `L` with finite positive exponential
     moment (zero optimal-multiplier binder), plus automatic-integrability corollaries and
     $\mathrm{BAS}_{\mathrm{PP}}$ strong duality (`basPPRisk_eq_sInf_klDualObj`).
   - Multiplier convention: `klDualDomain` restricts $\gamma$ to $(0, \infty)$ so Lean's
     totalized $L(\xi)/0 = 0$ does not make `klDualObj ν ε L 0 = 0`; the $\gamma = 0$ case in
     Eqs. (7) and (12) corresponds to the limit $\gamma \to 0^+$.
3. **$\mathrm{BAS}_{\mathrm{PE}}$ Dual Upper Bound and BDRO Two-Stage Dual (Section 3.2,
   Appendix B.2, Appendix C)**:
   - Two-stage Lagrangian and Jensen upper bound (`basPERisk_le_sInf_basPEDualUpperObj`),
     comparison `bdroRisk_le_basPEDualUpperObj`, and two-stage BDRO strong duality
     `bdroRisk_eq_integral_sInf_klDualObj`.
4. **Worst-Case Tilted Distributions and Non-Vacuity Witness (Section 3.6)**:
   - Properties and attainment of `worstCaseTilted ν L γ`, plus the concrete Bernoulli
     non-vacuity witness `exists_bernoulli_bas_strong_duality_witness`.

## Main declarations

- `Papers.arxiv_2411_16829.klDiv_tilted_self_ne_top`,
  `Papers.arxiv_2411_16829.toReal_klDiv_tilted_self`,
  `Papers.arxiv_2411_16829.integral_sub_toReal_klDiv_le_log_integral_exp`,
  `Papers.arxiv_2411_16829.integral_sub_toReal_klDiv_eq`,
  `Papers.arxiv_2411_16829.klConjugate_eq_log_integral_exp`,
  `Papers.arxiv_2411_16829.integral_sub_mul_toReal_klDiv_eq`.
- `Papers.arxiv_2411_16829.worstCaseRisk_klBall_le_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.worstCaseRisk_klBall_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le`,
  `Papers.arxiv_2411_16829.worstCaseRisk_klBall_eq_sInf_klDualObj_of_pos_neg_mgf`,
  `Papers.arxiv_2411_16829.basPPRisk_eq_sInf_klDualObj`,
  `Papers.arxiv_2411_16829.basPPRisk_eq_sInf_klDualObj_of_ae_le`.
- `Papers.arxiv_2411_16829.basPERisk_le_sInf_basPEDualUpperObj`,
  `Papers.arxiv_2411_16829.bdroRisk_le_basPEDualUpperObj`,
  `Papers.arxiv_2411_16829.bdroRisk_eq_integral_sInf_klDualObj`.
- `Papers.arxiv_2411_16829.worstCaseRisk_klBall_eq_integral_worstCaseTilted`,
  `Papers.arxiv_2411_16829.exists_bernoulli_bas_strong_duality_witness`.

## Source correspondence

- `\label{lem:kl-conjugate}` (Lemma B.2): `integral_sub_toReal_klDiv_le_log_integral_exp`,
  `integral_sub_toReal_klDiv_eq`, `integral_tilted_sub_toReal_klDiv_eq`,
  `integral_sub_toReal_klDiv_eq_log_integral_exp_iff`, `klConjugate_eq_log_integral_exp`,
  `integral_sub_mul_toReal_klDiv_eq`, `integral_sub_mul_toReal_klDiv_le`,
  `integral_tilted_sub_mul_toReal_klDiv_eq`.
- `\label{prp:pp}` (Proposition 3.2) & `\label{eq:dual-pp}` (Eq. 7):
  `worstCaseRisk_klBall_eq_sInf_klDualObj`, `basPPRisk_le_sInf_klDualObj`,
  `basPPRisk_eq_sInf_klDualObj`, `basPPRisk_eq_sInf_klDualObj_of_ae_le`,
  `basPPRisk_eq_klDualObj_of_tilted_klDiv_eq`, `basPPRisk_eq_sInf_klDualObj_of_tilted_klDiv_eq`.
- `\label{prop:kl-upper-bound}` (Proposition 3.3) & `\label{eq:kl-upper-bound}` (Eq. 12):
  `integral_le_lagrangian_of_mem_basPE`, `lagrangian_le_integral_log_exp_of_mem_basPE`,
  `integral_le_basPEDualUpperObj_of_mem_basPE`, `basPERisk_le_basPEDualUpperObj`,
  `basPERisk_le_sInf_basPEDualUpperObj`, `bdroRisk_le_basPEDualUpperObj`.
- `\label{eq:first-stage}` & `\label{eq:second-stage}` (Appendix C):
  `bdroRisk_eq_integral_sInf_klDualObj`.
- Section 3.6: `worstCaseTilted_eq_withDensity`, `worstCaseTilted_absolutelyContinuous`,
  `absolutelyContinuous_worstCaseTilted`, `isProbabilityMeasure_worstCaseTilted`,
  `integral_worstCaseTilted`, `worstCaseTilted_mem_klBall_of_klDiv_eq`,
  `integral_le_integral_worstCaseTilted_of_mem_klBall`,
  `worstCaseRisk_klBall_eq_integral_worstCaseTilted`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_16829

/-! ### 1. Convex Conjugate of Relative Entropy -/

section KLConjugate

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- For a probability measure $\nu$ and potential $h : \Xi \to \mathbb{R}$ with $\exp \circ h \in
L^1(\nu)$ and $h \in L^1(\nu.\mathrm{tilted}(h))$, $d_{\mathrm{KL}}(\nu.\mathrm{tilted}(h) \Vert
\nu) \ne \infty$. -/
theorem klDiv_tilted_self_ne_top {ν : Measure Ξ} [IsProbabilityMeasure ν] {h : Ξ → ℝ}
    (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν) (hht : Integrable h (ν.tilted h)) :
    klDiv (ν.tilted h) ν ≠ ∞ := by
  have : IsProbabilityMeasure (ν.tilted h) := isProbabilityMeasure_tilted hexp
  have hac : ν.tilted h ≪ ν := tilted_absolutelyContinuous ν h
  have hllr : llr (ν.tilted h) ν =ᵐ[ν.tilted h]
      fun ξ ↦ h ξ - Real.log (∫ ζ, Real.exp (h ζ) ∂ν) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hexp)
  exact klDiv_ne_top hac ((integrable_congr hllr).mpr (hht.sub (integrable_const _)))

/-- Exact formula for $(d_{\mathrm{KL}}(\nu.\mathrm{tilted}(h) \Vert \nu)).\mathrm{toReal}$:
$\mathbb{E}_{\nu.\mathrm{tilted}(h)}[h] - \ln \int_\Xi e^{h(\xi)}\,d\nu(\xi)$. -/
theorem toReal_klDiv_tilted_self {ν : Measure Ξ} [IsProbabilityMeasure ν] {h : Ξ → ℝ}
    (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν) (hht : Integrable h (ν.tilted h)) :
    (klDiv (ν.tilted h) ν).toReal =
      ∫ ξ, h ξ ∂(ν.tilted h) - Real.log (∫ ξ, Real.exp (h ξ) ∂ν) := by
  have : IsProbabilityMeasure (ν.tilted h) := isProbabilityMeasure_tilted hexp
  have hac : ν.tilted h ≪ ν := tilted_absolutelyContinuous ν h
  have hllr : llr (ν.tilted h) ν =ᵐ[ν.tilted h]
      fun ξ ↦ h ξ - Real.log (∫ ζ, Real.exp (h ζ) ∂ν) :=
    hac.ae_le (log_rnDeriv_tilted_left_self hexp)
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr,
    integral_sub hht (integrable_const _)]
  simp

/-- Finiteness of $d_{\mathrm{KL}}(\mu \Vert \nu.\mathrm{tilted}(h))$ under $h \in L^1(\mu)$,
$\exp \circ h \in L^1(\nu)$, and $d_{\mathrm{KL}}(\mu \Vert \nu) \ne \infty$. -/
theorem klDiv_tilted_right_ne_top {μ ν : Measure Ξ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {h : Ξ → ℝ} (hhμ : Integrable h μ)
    (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν) (hkl : klDiv μ ν ≠ ∞) :
    klDiv μ (ν.tilted h) ≠ ∞ := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hkl
  exact klDiv_ne_top (hμν.trans (absolutelyContinuous_tilted hexp))
    (integrable_llr_tilted_right hμν hhμ hllr hexp)

/-- **Fenchel–Legendre variational upper bound for relative entropy**: for probability measures
$\mu, \nu$ with $d_{\mathrm{KL}}(\mu \Vert \nu) \ne \infty$ and $h \in L^1(\mu)$ with
$\exp \circ h \in L^1(\nu)$,
$\int_\Xi h\,d\mu - (d_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal} \le
\ln \int_\Xi e^{h(\xi)}\,d\nu(\xi)$. -/
theorem integral_sub_toReal_klDiv_le_log_integral_exp {μ ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : Ξ → ℝ}
    (hhμ : Integrable h μ) (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν)
    (hkl : klDiv μ ν ≠ ∞) :
    ∫ ξ, h ξ ∂μ - (klDiv μ ν).toReal ≤ Real.log (∫ ξ, Real.exp (h ξ) ∂ν) := by
  have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
    (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hhμ hexp)
  linarith

/-- **Exact Gibbs–Fenchel variational decomposition for relative entropy**:
$\int_\Xi h\,d\mu - (d_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal} =
\ln \int_\Xi e^{h(\xi)}\,d\nu(\xi) -
(d_{\mathrm{KL}}(\mu \Vert \nu.\mathrm{tilted}(h))).\mathrm{toReal}$. -/
theorem integral_sub_toReal_klDiv_eq {μ ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : Ξ → ℝ}
    (hhμ : Integrable h μ) (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν)
    (hkl : klDiv μ ν ≠ ∞) :
    ∫ ξ, h ξ ∂μ - (klDiv μ ν).toReal =
      Real.log (∫ ξ, Real.exp (h ξ) ∂ν) - (klDiv μ (ν.tilted h)).toReal := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp hkl
  have : IsProbabilityMeasure (ν.tilted h) := isProbabilityMeasure_tilted hexp
  have hμt : μ ≪ ν.tilted h := hμν.trans (absolutelyContinuous_tilted hexp)
  have hid : (klDiv μ (ν.tilted h)).toReal =
      (klDiv μ ν).toReal - ∫ ξ, h ξ ∂μ + Real.log (∫ ξ, Real.exp (h ξ) ∂ν) := by
    rw [toReal_klDiv_of_measure_eq hμt (by simp), toReal_klDiv_of_measure_eq hμν (by simp)]
    exact integral_llr_tilted_right hμν hhμ hexp hllr
  linarith

/-- **Attainment of the relative-entropy convex conjugate at the tilted measure**:
$\mu^\star = \nu.\mathrm{tilted}(h)$ attains
$\int_\Xi h\,d\mu^\star - (d_{\mathrm{KL}}(\mu^\star \Vert \nu)).\mathrm{toReal} =
\ln \int_\Xi e^{h(\xi)}\,d\nu(\xi)$. -/
theorem integral_tilted_sub_toReal_klDiv_eq {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {h : Ξ → ℝ} (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν)
    (hht : Integrable h (ν.tilted h)) :
    ∫ ξ, h ξ ∂(ν.tilted h) - (klDiv (ν.tilted h) ν).toReal =
      Real.log (∫ ξ, Real.exp (h ξ) ∂ν) := by
  rw [toReal_klDiv_tilted_self hexp hht]; ring

/-- **Uniqueness of the relative-entropy conjugate maximizer**: among probability measures $\mu$
with $d_{\mathrm{KL}}(\mu \Vert \nu) \ne \infty$ and $h \in L^1(\mu)$, equality holds if and only
if $\mu = \nu.\mathrm{tilted}(h)$. -/
theorem integral_sub_toReal_klDiv_eq_log_integral_exp_iff {μ ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {h : Ξ → ℝ}
    (hhμ : Integrable h μ) (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν)
    (hkl : klDiv μ ν ≠ ∞) :
    ∫ ξ, h ξ ∂μ - (klDiv μ ν).toReal = Real.log (∫ ξ, Real.exp (h ξ) ∂ν) ↔
      μ = ν.tilted h := by
  have : IsProbabilityMeasure (ν.tilted h) := isProbabilityMeasure_tilted hexp
  have hne : klDiv μ (ν.tilted h) ≠ ∞ := klDiv_tilted_right_ne_top hhμ hexp hkl
  rw [integral_sub_toReal_klDiv_eq hhμ hexp hkl, sub_eq_self, ENNReal.toReal_eq_zero_iff]
  simp only [hne, or_false, klDiv_eq_zero_iff]

/-- **Convex conjugate of relative entropy over probability measures**:
$\sup_{\mu \in \mathcal{P}(\Xi),\,d_{\mathrm{KL}}(\mu \Vert \nu) < \infty,\,h \in L^1(\mu)}
\bigl\{\int_\Xi h\,d\mu - (d_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal}\bigr\} =
\ln \int_\Xi e^{h(\xi)}\,d\nu(\xi)$. -/
theorem klConjugate_eq_log_integral_exp {ν : Measure Ξ} [IsProbabilityMeasure ν] {h : Ξ → ℝ}
    (hexp : Integrable (fun ξ ↦ Real.exp (h ξ)) ν) (hht : Integrable h (ν.tilted h)) :
    sSup ((fun μ : Measure Ξ ↦ ∫ ξ, h ξ ∂μ - (klDiv μ ν).toReal) ''
      {μ | IsProbabilityMeasure μ ∧ klDiv μ ν ≠ ∞ ∧ Integrable h μ}) =
      Real.log (∫ ξ, Real.exp (h ξ) ∂ν) := by
  have hmem : ν.tilted h ∈ {μ : Measure Ξ |
      IsProbabilityMeasure μ ∧ klDiv μ ν ≠ ∞ ∧ Integrable h μ} :=
    ⟨isProbabilityMeasure_tilted hexp, klDiv_tilted_self_ne_top hexp hht, hht⟩
  have hbd : ∀ y ∈ (fun μ : Measure Ξ ↦ ∫ ξ, h ξ ∂μ - (klDiv μ ν).toReal) ''
      {μ | IsProbabilityMeasure μ ∧ klDiv μ ν ≠ ∞ ∧ Integrable h μ},
      y ≤ Real.log (∫ ξ, Real.exp (h ξ) ∂ν) := by
    rintro _ ⟨μ, ⟨hμ, hklμ, hhμ⟩, rfl⟩
    exact integral_sub_toReal_klDiv_le_log_integral_exp hhμ hexp hklμ
  refine le_antisymm (csSup_le ⟨_, mem_image_of_mem _ hmem⟩ hbd) ?_
  rw [← integral_tilted_sub_toReal_klDiv_eq hexp hht]
  exact le_csSup ⟨_, hbd⟩ (mem_image_of_mem _ hmem)

/-- **Temperature-scaled variational decomposition** for $\gamma > 0$:
$\int_\Xi L\,d\mu - \gamma (d_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal} =
\gamma \ln \int_\Xi e^{L(\xi)/\gamma}\,d\nu(\xi) -
\gamma (d_{\mathrm{KL}}(\mu \Vert \nu.\mathrm{tilted}(L/\gamma))).\mathrm{toReal}$. -/
theorem integral_sub_mul_toReal_klDiv_eq {μ ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : Ξ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hLμ : Integrable L μ)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) (hkl : klDiv μ ν ≠ ∞) :
    ∫ ξ, L ξ ∂μ - γ * (klDiv μ ν).toReal =
      γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν) -
        γ * (klDiv μ (ν.tilted (fun ξ ↦ L ξ / γ))).toReal := by
  have hmul := congrArg (fun z ↦ γ * z) (integral_sub_toReal_klDiv_eq (hLμ.div_const γ) hexp hkl)
  change γ * (∫ ξ, L ξ / γ ∂μ - (klDiv μ ν).toReal) =
    γ * (Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν) -
      (klDiv μ (ν.tilted (fun ξ ↦ L ξ / γ))).toReal) at hmul
  rw [integral_div, mul_sub, mul_div_cancel₀ _ hγ.ne', mul_sub] at hmul
  exact hmul

/-- **Temperature-scaled variational upper bound** for $\gamma > 0$:
$\int_\Xi L\,d\mu - \gamma (d_{\mathrm{KL}}(\mu \Vert \nu)).\mathrm{toReal} \le
\gamma \ln \int_\Xi e^{L(\xi)/\gamma}\,d\nu(\xi)$. -/
theorem integral_sub_mul_toReal_klDiv_le {μ ν : Measure Ξ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {L : Ξ → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hLμ : Integrable L μ)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) (hkl : klDiv μ ν ≠ ∞) :
    ∫ ξ, L ξ ∂μ - γ * (klDiv μ ν).toReal ≤
      γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν) := by
  rw [integral_sub_mul_toReal_klDiv_eq hγ hLμ hexp hkl]
  linarith [mul_nonneg hγ.le (ENNReal.toReal_nonneg (a := klDiv μ (ν.tilted (fun ξ ↦ L ξ / γ))))]

/-- **Attainment of the temperature-scaled variational bound** at
$\mu^\star = \nu.\mathrm{tilted}(\xi \mapsto L(\xi)/\gamma)$ for $\gamma > 0$. -/
theorem integral_tilted_sub_mul_toReal_klDiv_eq {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ξ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hLt : Integrable L (ν.tilted (fun ξ ↦ L ξ / γ))) :
    ∫ ξ, L ξ ∂(ν.tilted (fun ξ ↦ L ξ / γ)) -
        γ * (klDiv (ν.tilted (fun ξ ↦ L ξ / γ)) ν).toReal =
      γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂ν) := by
  have : IsProbabilityMeasure (ν.tilted (fun ξ ↦ L ξ / γ)) := isProbabilityMeasure_tilted hexp
  have hkl : klDiv (ν.tilted (fun ξ ↦ L ξ / γ)) ν ≠ ∞ :=
    klDiv_tilted_self_ne_top hexp (hLt.div_const γ)
  rw [integral_sub_mul_toReal_klDiv_eq hγ hLt hexp hkl, klDiv_self, ENNReal.toReal_zero,
    mul_zero, sub_zero]

end KLConjugate

/-! ### 2. Unconditional KL-DRO Strong Duality and $\mathrm{BAS}_{\mathrm{PP}}$ Reformulation -/

section KLDROStrongDuality

variable {Θ X Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- **Pointwise weak duality on a KL ball**: for every $Q \in \mathcal{B}_\epsilon(\nu)$ and
$\gamma > 0$ with $L \in L^1(Q)$ and $\exp(L/\gamma) \in L^1(\nu)$,
$\int_\Xi L\,dQ \le \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem integral_le_klDualObj_of_mem_klBall {ν Q : Measure Ξ} [IsProbabilityMeasure ν]
    {ε γ : ℝ} {L : Ξ → ℝ} (hQ : Q ∈ klBall ν ε) (hγ : 0 < γ)
    (hLQ : Integrable L Q) (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) :
    ∫ ξ, L ξ ∂Q ≤ klDualObj ν ε L γ := by
  obtain ⟨hQprob, hkl, hε⟩ := (mem_klBall_iff).mp hQ
  have hvar := integral_sub_mul_toReal_klDiv_le hγ hLQ hexp hkl
  have hmul : γ * (klDiv Q ν).toReal ≤ γ * ε := mul_le_mul_of_nonneg_left hε hγ.le
  rw [klDualObj_apply]
  linarith

/-- Whenever $\exp(L/\gamma) \in L^1(\nu)$ for some $\gamma > 0$ and $L$ is integrable under all
$Q \in \mathcal{B}_\epsilon(\nu)$, the expected risk image over $\mathcal{B}_\epsilon(\nu)$ is
bounded above. -/
theorem bddAbove_image_integral_klBall {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ε γ : ℝ} {L : Ξ → ℝ} (hγ : 0 < γ)
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) :
    BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' klBall ν ε) := by
  refine ⟨klDualObj ν ε L γ, ?_⟩
  rintro _ ⟨Q, hQ, rfl⟩
  exact integral_le_klDualObj_of_mem_klBall hQ hγ (hL Q hQ) hexp

/-- **Weak duality for a KL ball**: for $\epsilon \ge 0$ and $\gamma > 0$,
$\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) \le \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem worstCaseRisk_klBall_le_klDualObj {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ε γ : ℝ} {L : Ξ → ℝ} (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) :
    worstCaseRisk (klBall ν ε) L ≤ klDualObj ν ε L γ :=
  worstCaseRisk_le_of_forall_le (klBall_nonempty ν hε) fun Q hQ ↦
    integral_le_klDualObj_of_mem_klBall hQ hγ (hL Q hQ) hexp

/-- **Infimum weak duality for a KL ball**: for any nonempty set
$S \subseteq \mathrm{klDualDomain}\,\nu\,L$, $\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) \le
\inf_{\gamma \in S} \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem worstCaseRisk_klBall_le_sInf_klDualObj_of_subset {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ε : ℝ} {L : Ξ → ℝ} {S : Set ℝ} (hε : 0 ≤ ε) (hS_ne : S.Nonempty)
    (hS : S ⊆ klDualDomain ν L) (hL : ∀ Q ∈ klBall ν ε, Integrable L Q) :
    worstCaseRisk (klBall ν ε) L ≤ sInf (klDualObj ν ε L '' S) := by
  refine le_csInf (hS_ne.image _) ?_
  rintro _ ⟨γ, hγS, rfl⟩
  obtain ⟨hγ_pos, hexp⟩ := (mem_klDualDomain_iff).mp (hS hγS)
  exact worstCaseRisk_klBall_le_klDualObj hε hγ_pos hL hexp

/-- **Infimum weak duality over the full effective multiplier domain**:
$\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) \le
\inf_{\gamma \in \mathrm{klDualDomain}\,\nu\,L} \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem worstCaseRisk_klBall_le_sInf_klDualObj {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ε : ℝ} {L : Ξ → ℝ} (hε : 0 ≤ ε) (hne : (klDualDomain ν L).Nonempty)
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q) :
    worstCaseRisk (klBall ν ε) L ≤ sInf (klDualObj ν ε L '' klDualDomain ν L) :=
  worstCaseRisk_klBall_le_sInf_klDualObj_of_subset hε hne Subset.rfl hL

/-- If $Q^\star = \nu.\mathrm{tilted}(L/\gamma)$ has
$(d_{\mathrm{KL}}(Q^\star \Vert \nu)).\mathrm{toReal} \le \epsilon$, then
$Q^\star \in \mathcal{B}_\epsilon(\nu)$. -/
theorem tilted_mem_klBall_of_toReal_klDiv_le {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ξ → ℝ} {γ ε : ℝ} (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hLt : Integrable L (ν.tilted (fun ξ ↦ L ξ / γ)))
    (hle : (klDiv (ν.tilted (fun ξ ↦ L ξ / γ)) ν).toReal ≤ ε) :
    ν.tilted (fun ξ ↦ L ξ / γ) ∈ klBall ν ε := by
  rw [mem_klBall_iff]
  exact ⟨isProbabilityMeasure_tilted hexp, klDiv_tilted_self_ne_top hexp (hLt.div_const γ), hle⟩

/-- When $\gamma > 0$ satisfies
$(d_{\mathrm{KL}}(\nu.\mathrm{tilted}(L/\gamma) \Vert \nu)).\mathrm{toReal} = \epsilon$,
$\int_\Xi L\,d(\nu.\mathrm{tilted}(L/\gamma)) = \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem integral_tilted_eq_klDualObj_of_toReal_klDiv_eq {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {L : Ξ → ℝ} {γ ε : ℝ} (hγ : 0 < γ)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hLt : Integrable L (ν.tilted (fun ξ ↦ L ξ / γ)))
    (hkl_eq : (klDiv (ν.tilted (fun ξ ↦ L ξ / γ)) ν).toReal = ε) :
    ∫ ξ, L ξ ∂(ν.tilted (fun ξ ↦ L ξ / γ)) = klDualObj ν ε L γ := by
  have hid := integral_tilted_sub_mul_toReal_klDiv_eq hγ hexp hLt
  rw [hkl_eq] at hid; rw [klDualObj_apply]; linarith

/-- **Strong duality for a KL ball at an attaining tilted multiplier**: when $\gamma^\star > 0$
satisfies $(d_{\mathrm{KL}}(\nu.\mathrm{tilted}(L/\gamma^\star) \Vert \nu)).\mathrm{toReal} =
\epsilon$, $\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) =
\mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma^\star$. -/
theorem worstCaseRisk_klBall_eq_klDualObj_of_tilted_klDiv_eq {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {L : Ξ → ℝ} {γstar ε : ℝ} (hγ : 0 < γstar)
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γstar)) ν)
    (hLt : Integrable L (ν.tilted (fun ξ ↦ L ξ / γstar)))
    (hkl_eq : (klDiv (ν.tilted (fun ξ ↦ L ξ / γstar)) ν).toReal = ε) :
    worstCaseRisk (klBall ν ε) L = klDualObj ν ε L γstar := by
  have hε : 0 ≤ ε := hkl_eq ▸ ENNReal.toReal_nonneg
  have hmem := tilted_mem_klBall_of_toReal_klDiv_le hexp hLt hkl_eq.le
  refine le_antisymm (worstCaseRisk_klBall_le_klDualObj hε hγ hL hexp) ?_
  rw [← integral_tilted_eq_klDualObj_of_toReal_klDiv_eq hγ hexp hLt hkl_eq]
  exact le_worstCaseRisk L hmem (bddAbove_image_integral_klBall hγ hL hexp)

/-- **Strong infimum duality for a KL ball at an attaining tilted multiplier**: when
$\gamma^\star \in S \subseteq \mathrm{klDualDomain}\,\nu\,L$ satisfies
$(d_{\mathrm{KL}}(\nu.\mathrm{tilted}(L/\gamma^\star) \Vert \nu)).\mathrm{toReal} = \epsilon$,
$\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) =
\inf_{\gamma \in S} \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem worstCaseRisk_klBall_eq_sInf_klDualObj_of_tilted_klDiv_eq {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {L : Ξ → ℝ} {S : Set ℝ} {γstar ε : ℝ}
    (hγS : γstar ∈ S) (hS : S ⊆ klDualDomain ν L)
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hLt : Integrable L (ν.tilted (fun ξ ↦ L ξ / γstar)))
    (hkl_eq : (klDiv (ν.tilted (fun ξ ↦ L ξ / γstar)) ν).toReal = ε) :
    worstCaseRisk (klBall ν ε) L = sInf (klDualObj ν ε L '' S) := by
  have hε : 0 ≤ ε := hkl_eq ▸ ENNReal.toReal_nonneg
  obtain ⟨hγ, hexpγ⟩ := (mem_klDualDomain_iff).mp (hS hγS)
  refine le_antisymm
    (worstCaseRisk_klBall_le_sInf_klDualObj_of_subset hε ⟨γstar, hγS⟩ hS hL) ?_
  rw [worstCaseRisk_klBall_eq_klDualObj_of_tilted_klDiv_eq hγ hL hexpγ hLt hkl_eq]
  refine csInf_le ⟨worstCaseRisk (klBall ν ε) L, ?_⟩ (mem_image_of_mem _ hγS)
  rintro _ ⟨γ, hγ', rfl⟩
  obtain ⟨hγ'_pos, hexpγ'⟩ := (mem_klDualDomain_iff).mp (hS hγ')
  exact worstCaseRisk_klBall_le_klDualObj hε hγ'_pos hL hexpγ'

/-! #### Auxiliary Analytic Lemmas for Unconditional Strong Duality -/

private lemma klDualObj_inv_eq {ν : Measure Ξ} {ε : ℝ} {L : Ξ → ℝ} {t : ℝ} :
    klDualObj ν ε L t⁻¹ = (ε + cgf L ν t) / t := by
  have hmul : (fun ξ ↦ Real.exp (L ξ / t⁻¹)) = fun ξ ↦ Real.exp (t * L ξ) := by
    ext ξ; rw [div_inv_eq_mul, mul_comm]
  rw [klDualObj_apply, hmul, cgf, mgf, ← mul_add, inv_mul_eq_div]

private lemma inv_mem_klDualDomain_iff {ν : Measure Ξ} {L : Ξ → ℝ} {t : ℝ} :
    t⁻¹ ∈ klDualDomain ν L ↔ 0 < t ∧ t ∈ integrableExpSet L ν := by
  rw [mem_klDualDomain_iff, inv_pos]
  have hmul : (fun ξ ↦ Real.exp (L ξ / t⁻¹)) = fun ξ ↦ Real.exp (t * L ξ) := by
    ext ξ; rw [div_inv_eq_mul, mul_comm]
  rw [hmul, integrableExpSet, mem_ofPred_eq]

private lemma abs_exp_sub_one_div_le {t t₀ x : ℝ} (ht : 0 < t) (htt₀ : t ≤ t₀) :
    |(Real.exp (t * x) - 1) / t| ≤ |x| + (Real.exp (t₀ * x) + 1) / t₀ := by
  have ht₀ : 0 < t₀ := ht.trans_le htt₀
  rw [abs_div, abs_of_pos ht]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg (by linarith [Real.one_le_exp (mul_nonneg ht.le hx)])]
    have ha : 0 ≤ 1 - t / t₀ := sub_nonneg.mpr ((div_le_one ht₀).mpr htt₀)
    have hpt : (1 - t / t₀) * 0 + (t / t₀) * (t₀ * x) = t * x := by
      rw [mul_zero, zero_add, ← mul_assoc, div_mul_cancel₀ _ ht₀.ne']
    have h1 := convexOn_exp.2 (mem_univ 0) (mem_univ (t₀ * x)) ha (div_nonneg ht.le ht₀.le)
      (sub_add_cancel _ _)
    simp only [smul_eq_mul, hpt, Real.exp_zero, mul_one] at h1
    have h2 : (Real.exp (t * x) - 1) / t ≤ (Real.exp (t₀ * x) - 1) / t₀ := by
      rw [div_le_div_iff₀ ht ht₀]
      have hmul := mul_le_mul_of_nonneg_right (show Real.exp (t * x) - 1 ≤
        (t / t₀) * (Real.exp (t₀ * x) - 1) by linarith) ht₀.le
      rw [mul_right_comm, div_mul_cancel₀ _ ht₀.ne'] at hmul
      linarith
    have h3 : (Real.exp (t₀ * x) - 1) / t₀ ≤ (Real.exp (t₀ * x) + 1) / t₀ :=
      div_le_div_of_nonneg_right (by linarith) ht₀.le
    linarith [abs_nonneg x]
  · have hexp_le : Real.exp (t * x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht.le hx)
    rw [abs_of_nonpos (by linarith), neg_sub]
    have h2 : (1 - Real.exp (t * x)) / t ≤ |x| := by
      rw [div_le_iff₀ ht, abs_of_nonpos hx]; linarith [Real.add_one_le_exp (t * x)]
    linarith [show (0 : ℝ) ≤ (Real.exp (t₀ * x) + 1) / t₀ by positivity]

private lemma tendsto_cgf_div_nhdsGT_zero {ν : Measure Ξ} [IsProbabilityMeasure ν] {L : Ξ → ℝ}
    {t₀ : ℝ} (ht₀ : 0 < t₀) (hL_int : Integrable L ν)
    (ht₀_int : Integrable (fun ξ ↦ Real.exp (t₀ * L ξ)) ν) :
    Tendsto (fun t ↦ cgf L ν t / t) (𝓝[>] 0) (𝓝 (∫ ξ, L ξ ∂ν)) := by
  have hmeas_L : AEMeasurable L ν := hL_int.aemeasurable
  have hdom : Integrable (fun ξ ↦ |L ξ| + (Real.exp (t₀ * L ξ) + 1) / t₀) ν :=
    hL_int.abs.add ((ht₀_int.add (integrable_const 1)).div_const t₀)
  have hmgf_slope : Tendsto (fun t ↦ (mgf L ν t - 1) / t) (𝓝[>] 0) (𝓝 (∫ ξ, L ξ ∂ν)) := by
    have heq : ∀ᶠ t in 𝓝[>] 0,
        (mgf L ν t - 1) / t = ∫ ξ, (Real.exp (t * L ξ) - 1) / t ∂ν := by
      filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
      have ht_int := integrable_exp_mul_of_nonneg_of_le ht₀_int ht.1.le ht.2.le
      rw [integral_div, integral_sub ht_int (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, one_mul, mgf]
    refine (tendsto_integral_filter_of_dominated_convergence
      (fun ξ ↦ |L ξ| + (Real.exp (t₀ * L ξ) + 1) / t₀) ?_ ?_ hdom ?_).congr'
      (heq.mono fun _ h ↦ h.symm)
    · filter_upwards [Ioo_mem_nhdsGT ht₀] with t _
      exact (((hmeas_L.const_mul t).exp.sub aemeasurable_const).div_const t).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT ht₀] with t ht
      refine ae_of_all _ fun ξ ↦ ?_
      rw [Real.norm_eq_abs]
      exact abs_exp_sub_one_div_le ht.1 ht.2.le
    · refine ae_of_all _ fun ξ ↦ ?_
      have hd : HasDerivAt (fun t : ℝ ↦ Real.exp (t * L ξ)) (L ξ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L ξ)).exp
      simpa [smul_eq_mul, inv_mul_eq_div] using hd.tendsto_slope_zero_right
  have hmgf_one : Tendsto (mgf L ν) (𝓝[>] 0) (𝓝 1) := by
    have hmul : Tendsto (fun t ↦ (mgf L ν t - 1) / t * t) (𝓝[>] 0) (𝓝 0) := by
      simpa using hmgf_slope.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
    have hsub : Tendsto (fun t ↦ mgf L ν t - 1) (𝓝[>] 0) (𝓝 0) :=
      hmul.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
                      exact div_mul_cancel₀ _ ht.ne')
    simpa using hsub.add_const 1
  have hlog : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
  have hlog_sl : Tendsto (fun u : ℝ ↦ Real.log u / (u - 1)) (𝓝[≠] 1) (𝓝 1) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hlog).congr fun u ↦ ?_
    simp [slope, Real.log_one, div_eq_inv_mul]
  have haux : Tendsto (fun u : ℝ ↦ if u = 1 then (1 : ℝ) else Real.log u / (u - 1))
      (𝓝 1) (𝓝 1) := by
    rw [Metric.tendsto_nhds] at hlog_sl ⊢
    intro δ hδ
    rcases eventually_nhdsWithin_iff.mp (hlog_sl δ hδ) |> Metric.eventually_nhds_iff.mp with
      ⟨r, hr, hball⟩
    refine Metric.eventually_nhds_iff.mpr ⟨r, hr, fun u hu ↦ ?_⟩
    by_cases hu1 : u = 1
    · simp [hu1, hδ]
    · simpa [hu1] using hball hu hu1
  have hcomp : Tendsto (fun t ↦ (if mgf L ν t = 1 then (1 : ℝ)
      else Real.log (mgf L ν t) / (mgf L ν t - 1)) * ((mgf L ν t - 1) / t))
      (𝓝[>] 0) (𝓝 (∫ ξ, L ξ ∂ν)) := by
    simpa using (haux.comp hmgf_one).mul hmgf_slope
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  dsimp [cgf]
  by_cases h1 : mgf L ν t = 1
  · simp [h1]
  · rw [ite_eq_right h1]; field_simp [sub_ne_zero.mpr h1, ht.ne']

private lemma klDiv_condProb_eq {ν : Measure Ξ} [IsProbabilityMeasure ν] {A : Set Ξ}
    (hA : MeasurableSet A) (hpos : 0 < ν A) :
    let μ := (ν A)⁻¹ • ν.restrict A
    IsProbabilityMeasure μ ∧ klDiv μ ν ≠ ∞ ∧ (klDiv μ ν).toReal = -Real.log (ν.real A) := by
  intro μ
  have hne : ν A ≠ 0 := hpos.ne'
  have hlt : ν A ≠ ∞ := measure_ne_top ν A
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hne hlt]
  have hμν : μ ≪ ν := (Measure.restrict_le_self.absolutelyContinuous).smul_left _
  have hdens : μ = ν.withDensity (A.indicator fun _ ↦ (ν A)⁻¹) := by
    ext s hs
    simp only [μ, withDensity_apply _ hs, lintegral_indicator hA, setLIntegral_const,
      smul_apply, smul_eq_mul, Measure.restrict_apply hA, Measure.restrict_apply hs,
      Set.inter_comm]
  have hrn : μ.rnDeriv ν =ᵐ[ν] A.indicator (fun _ ↦ (ν A)⁻¹) := by
    rw [hdens]; exact Measure.rnDeriv_withDensity ν (measurable_const.indicator hA)
  have hμA : ∀ᵐ ξ ∂μ, ξ ∈ A := by
    rw [ae_iff]; change μ Aᶜ = 0; simp [μ, Measure.restrict_apply hA.compl]
  have hllr : llr μ ν =ᵐ[μ] fun _ ↦ -Real.log (ν.real A) := by
    filter_upwards [hμν.ae_le hrn, hμA] with ξ hξ hξA
    rw [llr, hξ, Set.indicator_of_mem hξA, ENNReal.toReal_inv, Real.log_inv, measureReal_def]
  have hint : Integrable (llr μ ν) μ := (integrable_const _).congr hllr.symm
  refine ⟨hprob, klDiv_ne_top hμν hint, ?_⟩
  rw [toReal_klDiv_of_measure_eq hμν (by simp), integral_congr_ae hllr, integral_const,
    probReal_univ, smul_eq_mul, one_mul]

private lemma worstCaseRisk_klBall_ge_unbounded {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) {L : Ξ → ℝ} (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hL_meas : AEMeasurable L ν)
    (hbdd_risk : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' klBall ν ε))
    (hIoi : Ioi (0 : ℝ) ⊆ interior (integrableExpSet L ν) ∩ Ioi 0)
    (hreach : ∀ t ∈ interior (integrableExpSet L ν) ∩ Ioi 0,
      t * deriv (cgf L ν) t - cgf L ν t < ε)
    (hψ_anti : AntitoneOn (fun t ↦ (ε + cgf L ν t) / t) (interior (integrableExpSet L ν) ∩ Ioi 0))
    (hdcgf_mono : MonotoneOn (deriv (cgf L ν)) (interior (integrableExpSet L ν) ∩ Ioi 0)) :
    sInf (klDualObj ν ε L '' klDualDomain ν L) ≤ worstCaseRisk (klBall ν ε) L := by
  set I := integrableExpSet L ν
  set U := interior I ∩ Ioi (0 : ℝ)
  set ψ : ℝ → ℝ := fun t ↦ (ε + cgf L ν t) / t
  set M := sInf (klDualObj ν ε L '' klDualDomain ν L)
  set L' := hL_meas.mk L
  have hL'_meas : Measurable L' := hL_meas.measurable_mk
  have hL_ae_L' : L =ᵐ[ν] L' := hL_meas.ae_eq_mk
  have hdom_ne : (klDualDomain ν L).Nonempty :=
    ⟨1⁻¹, inv_mem_klDualDomain_iff.mpr ⟨zero_lt_one, interior_subset (hIoi zero_lt_one).1⟩⟩
  have hψ_bdd : BddBelow (ψ '' Ioi 0) := by
    refine ⟨worstCaseRisk (klBall ν ε) L, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    change worstCaseRisk (klBall ν ε) L ≤ (ε + cgf L ν t) / t
    rw [← klDualObj_inv_eq]
    have ht_dom := (mem_klDualDomain_iff).mp
      (inv_mem_klDualDomain_iff.mpr ⟨ht, interior_subset (hIoi ht).1⟩)
    exact worstCaseRisk_klBall_le_klDualObj hε.le ht_dom.1 hL ht_dom.2
  have hM_eq_inf : M = sInf (ψ '' Ioi 0) := by
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨ψ 1, mem_image_of_mem _ zero_lt_one⟩ ?_
      rintro _ ⟨t, ht, rfl⟩
      change M ≤ (ε + cgf L ν t) / t
      rw [← klDualObj_inv_eq]
      refine csInf_le ⟨worstCaseRisk (klBall ν ε) L, ?_⟩
        (mem_image_of_mem _ (inv_mem_klDualDomain_iff.mpr ⟨ht, interior_subset (hIoi ht).1⟩))
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨hγp, he⟩ := (mem_klDualDomain_iff).mp hγ
      exact worstCaseRisk_klBall_le_klDualObj hε.le hγp hL he
    · refine le_csInf (hdom_ne.image _) ?_
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨hγp, _⟩ := (mem_klDualDomain_iff).mp hγ
      rw [← inv_inv γ, klDualObj_inv_eq]
      exact csInf_le hψ_bdd (mem_image_of_mem _ (inv_pos.mpr hγp))
  have hψ_tendsto_M : Tendsto ψ atTop (𝓝 M) := by
    rw [hM_eq_inf, Metric.tendsto_atTop]
    intro η hη
    obtain ⟨_, ⟨T₀, hT₀_pos, rfl⟩, hT₀_lt⟩ := exists_lt_of_csInf_lt
      ⟨ψ 1, mem_image_of_mem _ zero_lt_one⟩ (lt_add_of_pos_right (sInf (ψ '' Ioi 0)) hη)
    refine ⟨T₀, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := hT₀_pos.trans_le ht
    have hle1 : sInf (ψ '' Ioi 0) ≤ ψ t := csInf_le hψ_bdd (mem_image_of_mem _ ht_pos)
    have hle2 : ψ t ≤ ψ T₀ := hψ_anti (hIoi hT₀_pos) (hIoi ht_pos) ht
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  have hL'_le_M : ∀ᵐ ξ ∂ν, L' ξ ≤ M := by
    have hstep : ∀ n : ℕ, ν {ξ | M + 1 / (n + 1 : ℝ) ≤ L' ξ} = 0 := by
      intro n
      set δ : ℝ := 1 / (n + 1 : ℝ)
      have hδ : 0 < δ := by positivity
      obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
        (hψ_tendsto_M.eventually (Iio_mem_nhds (by linarith : M < M + δ / 2)))
      have hlim0 : Tendsto (fun t : ℝ ↦ Real.exp (-t * (δ / 2))) atTop (𝓝 0) := by
        have hneg : Tendsto (fun t : ℝ ↦ -(δ / 2) * t) atTop atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        refine (Real.tendsto_exp_atBot.comp hneg).congr fun t ↦ ?_
        dsimp [Function.comp_def]; congr 1; ring
      have hreal0 : ν.real {ξ | M + δ ≤ L' ξ} ≤ 0 := by
        refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_
        filter_upwards [eventually_ge_atTop (max T₁ 1)] with t ht
        have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T₁ 1).trans ht)
        have ht_I : t ∈ I := interior_subset (hIoi ht_pos).1
        have hch := measure_ge_le_exp_cgf (μ := ν) (X := L') (M + δ) ht_pos.le
          (ht_I.congr (hL_ae_L'.mono fun ξ hξ ↦ by simp only [hξ]))
        have hcgf_eq : cgf L' ν t = cgf L ν t := by rw [cgf, cgf, mgf_congr hL_ae_L'.symm]
        rw [hcgf_eq] at hch
        have hcgf_lt : cgf L ν t < t * (M + δ / 2) := by
          have := (div_lt_iff₀ ht_pos).mp (hT₁ t ((le_max_left T₁ 1).trans ht)); linarith
        exact hch.trans (Real.exp_le_exp.mpr (by nlinarith))
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        (le_antisymm hreal0 measureReal_nonneg)
    rw [ae_iff]
    refine measure_mono_null (fun ξ (hξ : ¬ L' ξ ≤ M) ↦ ?_) (measure_iUnion_null hstep)
    push Not at hξ
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hξ)
    exact mem_iUnion.mpr ⟨n, show M + 1 / ((n : ℝ) + 1) ≤ L' ξ by linarith⟩
  have hderiv_tendsto_M : Tendsto (deriv (cgf L ν)) atTop (𝓝 M) := by
    have hcgf_div_M : Tendsto (fun t ↦ cgf L ν t / t) atTop (𝓝 M) := by
      have hsub := hψ_tendsto_M.sub (tendsto_const_nhds.div_atTop tendsto_id (a := ε))
      simp only [sub_zero] at hsub
      exact hsub.congr fun t ↦ by dsimp [ψ]; ring
    have hlow : Tendsto (fun t : ℝ ↦ (cgf L ν t - cgf L ν (t / 2)) / (t / 2)) atTop (𝓝 M) := by
      have h1 := (hcgf_div_M.const_mul 2).sub
        (hcgf_div_M.comp (tendsto_id.atTop_div_const two_pos))
      have hval : 2 * M - M = M := by ring
      rw [hval] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      dsimp [Function.comp_def]; field_simp [ht.ne']
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hψ_tendsto_M ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hIcc_U : Icc (t / 2) t ⊆ U := fun s hs ↦ hIoi ((half_pos ht).trans_le hs.1)
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (cgf L ν) (half_lt_self ht)
        (fun s hs ↦
          (analyticAt_cgf (hIcc_U hs).1).differentiableAt.continuousAt.continuousWithinAt)
        (fun s hs ↦ (analyticAt_cgf
          (hIcc_U (Ioo_subset_Icc_self hs)).1).differentiableAt.differentiableWithinAt)
      have hle := hdcgf_mono (hIcc_U (Ioo_subset_Icc_self hc)) (hIoi ht) hc.2.le
      rw [hmv, show t - t / 2 = t / 2 by ring] at hle; exact hle
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [le_div_iff₀ ht]; linarith [hreach t (hIoi ht)]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  set A := {ξ | M - δ ≤ L' ξ}
  have hAm : MeasurableSet A := measurableSet_le measurable_const hL'_meas
  have hνA_ge : Real.exp (-ε) ≤ ν.real A := by
    have hQt_le : ∀ t > 0, (ν.tilted (fun ξ ↦ t * L ξ)).real A ≤ ν.real A * Real.exp ε := by
      intro t ht
      have htI : t ∈ I := interior_subset (hIoi ht).1
      rw [measureReal_def, tilted_mul_apply_eq_ofReal_integral_cgf' hAm htI,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
      have hbd_ae : ∀ᵐ ξ ∂(ν.restrict A), Real.exp (t * L ξ - cgf L ν t) ≤ Real.exp ε := by
        filter_upwards [ae_restrict_of_ae (hL_ae_L'.and hL'_le_M)] with ξ ⟨hξeq, hξle⟩
        have hMle : M ≤ ψ t := hM_eq_inf ▸ csInf_le hψ_bdd (mem_image_of_mem _ ht)
        have h1 : t * M - cgf L ν t ≤ ε := by
          have := (le_div_iff₀ ht).mp hMle; linarith
        exact Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_left (hξeq.symm ▸ hξle) ht.le])
      have hint_A : IntegrableOn (fun ξ ↦ Real.exp (t * L ξ - cgf L ν t)) A ν := by
        have : (fun ξ ↦ Real.exp (t * L ξ - cgf L ν t)) =
            fun ξ ↦ Real.exp (t * L ξ) * Real.exp (-cgf L ν t) := by
          ext ξ; rw [sub_eq_add_neg, Real.exp_add]
        rw [this]; exact (htI.mul_const _).integrableOn
      calc ∫ ξ in A, Real.exp (t * L ξ - cgf L ν t) ∂ν
          ≤ ∫ _ in A, Real.exp ε ∂ν := integral_mono_ae hint_A (integrable_const _) hbd_ae
        _ = ν.real A * Real.exp ε := by simp [smul_eq_mul]
    have hQt_ge : ∀ t > 0,
        1 - (M - deriv (cgf L ν) t) / δ ≤ (ν.tilted (fun ξ ↦ t * L ξ)).real A := by
      intro t ht
      set Qt := ν.tilted (fun ξ ↦ t * L ξ)
      have htU : t ∈ U := hIoi ht
      have : IsProbabilityMeasure Qt := isProbabilityMeasure_tilted (interior_subset htU.1)
      have hL_Qt : Integrable L Qt := (memLp_tilted_mul htU.1 1).integrable le_rfl
      have hL_le_ae : ∀ᵐ ξ ∂Qt, L ξ ≤
          A.indicator (fun _ ↦ M) ξ + Aᶜ.indicator (fun _ ↦ M - δ) ξ := by
        filter_upwards [(tilted_absolutelyContinuous ν _).ae_le (hL_ae_L'.and hL'_le_M)] with
          ξ ⟨hξeq, hξle⟩
        by_cases hξA : ξ ∈ A
        · rw [Set.indicator_of_mem hξA,
            Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hξA), add_zero]
          exact hξeq.symm ▸ hξle
        · rw [Set.indicator_of_notMem hξA,
            Set.indicator_of_mem (Set.mem_compl hξA), zero_add]
          have hlt : L' ξ < M - δ := lt_of_not_ge hξA
          linarith [hξeq]
      have hmean : deriv (cgf L ν) t ≤ M * Qt.real A + (M - δ) * (1 - Qt.real A) := by
        rw [← integral_tilted_mul_self htU.1]
        calc ∫ ξ, L ξ ∂Qt
            ≤ ∫ ξ, (A.indicator (fun _ ↦ M) ξ + Aᶜ.indicator (fun _ ↦ M - δ) ξ) ∂Qt :=
              integral_mono_ae hL_Qt (((integrable_const M).indicator hAm).add
                ((integrable_const (M - δ)).indicator hAm.compl)) hL_le_ae
          _ = Qt.real A * M + Qt.real Aᶜ * (M - δ) := by
              rw [integral_add ((integrable_const M).indicator hAm)
                ((integrable_const (M - δ)).indicator hAm.compl),
                integral_indicator_const _ hAm, integral_indicator_const _ hAm.compl,
                smul_eq_mul, smul_eq_mul]
          _ = M * Qt.real A + (M - δ) * (1 - Qt.real A) := by
              rw [probReal_compl_eq_one_sub hAm]; ring
      have hdiv : 1 - Qt.real A ≤ (M - deriv (cgf L ν) t) / δ :=
        (le_div_iff₀' hδ).mpr (by linarith)
      linarith
    have hlim : Tendsto (fun t : ℝ ↦ 1 - (M - deriv (cgf L ν) t) / δ) atTop (𝓝 1) := by
      have h0 : Tendsto (fun t : ℝ ↦ (M - deriv (cgf L ν) t) / δ) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds.sub hderiv_tendsto_M (a := M)).div_const δ
      simpa using tendsto_const_nhds.sub h0 (a := (1 : ℝ))
    have h1_le : 1 ≤ ν.real A * Real.exp ε := le_of_tendsto_of_tendsto hlim tendsto_const_nhds
      (eventually_atTop.mpr ⟨1, fun t ht ↦
        (hQt_ge t (by linarith)).trans (hQt_le t (by linarith))⟩)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos ε)]; linarith
  have hνA_pos : 0 < ν A := by
    have hrp : 0 < ν.real A := (Real.exp_pos _).trans_le hνA_ge
    by_contra h0; push Not at h0
    simp [measureReal_def, nonpos_iff_eq_zero.mp h0] at hrp
  set Q_δ := (ν A)⁻¹ • ν.restrict A
  obtain ⟨hQδ_prob, hQδ_ne_top, hQδ_kl⟩ := klDiv_condProb_eq hAm hνA_pos
  have hQδ_mem : Q_δ ∈ klBall ν ε := by
    refine (mem_klBall_iff).mpr ⟨hQδ_prob, hQδ_ne_top, ?_⟩
    rw [hQδ_kl]
    have hlog := Real.log_le_log (Real.exp_pos (-ε)) hνA_ge
    rw [Real.log_exp] at hlog; linarith
  have hQδ_A : ∀ᵐ ξ ∂Q_δ, ξ ∈ A := by
    rw [ae_iff]; change Q_δ Aᶜ = 0; simp [Q_δ, Measure.restrict_apply hAm.compl]
  have hint_Qδ : M - δ ≤ ∫ ξ, L ξ ∂Q_δ := by
    calc M - δ = ∫ _, (M - δ) ∂Q_δ := by simp
      _ ≤ ∫ ξ, L ξ ∂Q_δ := by
          refine integral_mono_ae (integrable_const _) (hL Q_δ hQδ_mem) ?_
          have hQδ_ac : Q_δ ≪ ν :=
            (Measure.restrict_le_self.absolutelyContinuous).smul_left _
          filter_upwards [hQδ_A, hQδ_ac.ae_le hL_ae_L'] with ξ hξ hLξ
          rw [hLξ]; exact hξ
  linarith [le_worstCaseRisk L hQδ_mem hbdd_risk]

private lemma worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le_const {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {ε B : ℝ} (hε : 0 < ε) {L : Ξ → ℝ}
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q) (hLB : ∀ᵐ ξ ∂ν, L ξ ≤ B) :
    worstCaseRisk (klBall ν ε) L = sInf (klDualObj ν ε L '' klDualDomain ν L) := by
  have hL_intν : Integrable L ν := hL ν (self_mem_klBall ν hε.le)
  set I := integrableExpSet L ν
  set U := interior I ∩ Ioi (0 : ℝ)
  set ψ : ℝ → ℝ := fun t ↦ (ε + cgf L ν t) / t
  set k : ℝ → ℝ := fun t ↦ t * deriv (cgf L ν) t - cgf L ν t
  have hIci : Ici (0 : ℝ) ⊆ I := fun t (ht : 0 ≤ t) ↦
    integrable_exp_mul_of_le t B ht hL_intν.aemeasurable hLB
  have hIoi_U : Ioi (0 : ℝ) ⊆ U := fun t ht ↦
    ⟨interior_mono hIci (by simpa [interior_Ici] using ht), ht⟩
  have ht₁_int : Integrable (fun ξ ↦ Real.exp (1 * L ξ)) ν := hIci zero_le_one
  have hdom_ne : (klDualDomain ν L).Nonempty :=
    ⟨1⁻¹, inv_mem_klDualDomain_iff.mpr ⟨zero_lt_one, ht₁_int⟩⟩
  refine le_antisymm (worstCaseRisk_klBall_le_sInf_klDualObj hε.le hdom_ne hL) ?_
  have hbdd_risk : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' klBall ν ε) :=
    bddAbove_image_integral_klBall (inv_pos.mpr zero_lt_one) hL
      (by simpa [div_inv_eq_mul, mul_comm] using ht₁_int)
  have hU_conv : Convex ℝ U := convex_integrableExpSet.interior.inter (convex_Ioi 0)
  have hk_eq : ∀ t ∈ U, (klDiv (ν.tilted (t * L ·)) ν).toReal = k t := fun t ht ↦ by
    have hLt : Integrable L (ν.tilted (t * L ·)) := (memLp_tilted_mul ht.1 1).integrable le_rfl
    have h1 := toReal_klDiv_tilted_self (h := fun ξ ↦ t * L ξ) (interior_subset ht.1)
      (hLt.const_mul t)
    rw [integral_const_mul, integral_tilted_mul_self ht.1] at h1
    simpa [k, cgf, mgf] using h1
  have hcgf_diff : ∀ t ∈ U, DifferentiableAt ℝ (cgf L ν) t :=
    fun t ht ↦ (analyticAt_cgf ht.1).differentiableAt
  have hdcgf_diff : ∀ t ∈ U, DifferentiableAt ℝ (deriv (cgf L ν)) t :=
    fun t ht ↦ (analyticAt_cgf ht.1).deriv.differentiableAt
  have hdcgf_mono : MonotoneOn (deriv (cgf L ν)) U := by
    refine monotoneOn_of_deriv_nonneg hU_conv
      (fun t ht ↦ (hdcgf_diff t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hdcgf_diff t (interior_subset ht)).differentiableWithinAt) fun t ht ↦ ?_
    have hvar := variance_tilted_mul (interior_subset ht).1
    rw [iteratedDeriv_succ, iteratedDeriv_one] at hvar
    rw [← hvar]; exact variance_nonneg _ _
  have hψ_hasDeriv : ∀ t ∈ U, HasDerivAt ψ ((k t - ε) / t ^ 2) t := fun t ht ↦ by
    have hdiv := (((hcgf_diff t ht).hasDerivAt).const_add ε).div (hasDerivAt_id t) ht.2.ne'
    refine hdiv.congr_deriv ?_
    simp only [k, id_eq]; ring
  have hk_cont : ContinuousOn k U := fun t ht ↦
    ((continuousAt_id.mul (hdcgf_diff t ht).continuousAt).sub
      (hcgf_diff t ht).continuousAt).continuousWithinAt
  have hk_tendsto_zero : Tendsto k (𝓝[>] 0) (𝓝 0) := by
    have hcgf_zero : Tendsto (cgf L ν) (𝓝[>] 0) (𝓝 0) := by
      have hmul : Tendsto (fun t ↦ cgf L ν t / t * t) (𝓝[>] 0) (𝓝 0) := by
        simpa using (tendsto_cgf_div_nhdsGT_zero zero_lt_one hL_intν ht₁_int).mul
          (tendsto_id.mono_left nhdsWithin_le_nhds)
      exact hmul.congr' (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
                            exact div_mul_cancel₀ _ ht.ne')
    have h2 : Tendsto (fun t ↦ cgf L ν (2 * t) - 2 * cgf L ν t) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝 0) (𝓝 0) := by
        simpa using ((show Continuous fun t : ℝ ↦ 2 * t by fun_prop).tendsto 0)
      have h2t : Tendsto (fun t : ℝ ↦ 2 * t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun t : ℝ ↦ 2 * t)
          (hc2.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact mul_pos two_pos ht)
      simpa using (hcgf_zero.comp h2t).sub (hcgf_zero.const_mul 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      rw [← hk_eq t (hIoi_U ht)]; exact ENNReal.toReal_nonneg
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have hIcc_sub : Icc t (2 * t) ⊆ U := fun s hs ↦ hIoi_U (ht.trans_le hs.1)
      obtain ⟨c, hc, hmv⟩ := exists_deriv_eq_slope (cgf L ν) (by linarith : t < 2 * t)
        (fun s hs ↦ (hcgf_diff s (hIcc_sub hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hcgf_diff s (hIcc_sub (Ioo_subset_Icc_self hs))).differentiableWithinAt)
      have h1 := hdcgf_mono (hIoi_U ht) (hIcc_sub (Ioo_subset_Icc_self hc)) hc.1.le
      rw [hmv, show 2 * t - t = t by ring] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 ht.le
      rw [mul_div_cancel₀ _ ht.ne'] at hmul; simp only [k]; linarith
  by_cases hreach : ∃ t₁ ∈ U, ε ≤ k t₁
  · obtain ⟨t₁, ht₁U, ht₁_ge⟩ := hreach
    obtain ⟨tₐ, htₐ_lt, htₐ_Ioo⟩ := ((hk_tendsto_zero.eventually (Iio_mem_nhds hε)).and
      (Ioo_mem_nhdsGT ht₁U.2)).exists
    have hIcc_U : Icc tₐ t₁ ⊆ U := hU_conv.ordConnected.out (hIoi_U htₐ_Ioo.1) ht₁U
    obtain ⟨tstar, htstar_Icc, htstar_eq⟩ := intermediate_value_Icc
      htₐ_Ioo.2.le (hk_cont.mono hIcc_U) ⟨htₐ_lt.le, ht₁_ge⟩
    have htstar_U : tstar ∈ U := hIcc_U htstar_Icc
    have hγstar_dom : tstar⁻¹ ∈ klDualDomain ν L :=
      inv_mem_klDualDomain_iff.mpr ⟨htstar_U.2, interior_subset htstar_U.1⟩
    have hfn_eq : (fun ξ ↦ L ξ / tstar⁻¹) = fun ξ ↦ tstar * L ξ := by
      ext ξ; rw [div_inv_eq_mul, mul_comm]
    have hLt : Integrable L (ν.tilted (fun ξ ↦ L ξ / tstar⁻¹)) := by
      rw [hfn_eq]; exact (memLp_tilted_mul htstar_U.1 1).integrable le_rfl
    have hkl_eq : (klDiv (ν.tilted (fun ξ ↦ L ξ / tstar⁻¹)) ν).toReal = ε := by
      rw [hfn_eq, hk_eq tstar htstar_U, htstar_eq]
    exact (worstCaseRisk_klBall_eq_sInf_klDualObj_of_tilted_klDiv_eq hγstar_dom Subset.rfl hL hLt
      hkl_eq).ge
  · push Not at hreach
    have hψ_anti : AntitoneOn ψ U := by
      refine antitoneOn_of_deriv_nonpos hU_conv
        (fun t ht ↦ (hψ_hasDeriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ_hasDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [(hψ_hasDeriv t (interior_subset ht)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hreach t (interior_subset ht)).le) (sq_nonneg t)
    exact worstCaseRisk_klBall_ge_unbounded hε hL hL_intν.aemeasurable hbdd_risk hIoi_U hreach
      hψ_anti hdcgf_mono

private lemma worstCaseRisk_klBall_eq_sInf_klDualObj_pos {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {ε : ℝ} (hε : 0 < ε) {L : Ξ → ℝ} (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hmgf : ∃ t > 0, Integrable (fun ξ ↦ Real.exp (t * L ξ)) ν) :
    worstCaseRisk (klBall ν ε) L = sInf (klDualObj ν ε L '' klDualDomain ν L) := by
  obtain ⟨t₀, ht₀_pos, ht₀_int⟩ := hmgf
  have hdom_ne : (klDualDomain ν L).Nonempty :=
    ⟨t₀⁻¹, inv_mem_klDualDomain_iff.mpr ⟨ht₀_pos, ht₀_int⟩⟩
  set R := worstCaseRisk (klBall ν ε) L
  refine le_antisymm (worstCaseRisk_klBall_le_sInf_klDualObj hε.le hdom_ne hL) ?_
  have hL_intν : Integrable L ν := hL ν (self_mem_klBall ν hε.le)
  have hbdd_risk : BddAbove ((fun Q : Measure Ξ ↦ ∫ ξ, L ξ ∂Q) '' klBall ν ε) :=
    bddAbove_image_integral_klBall (inv_pos.mpr ht₀_pos) hL
      (by simpa [div_inv_eq_mul, mul_comm] using ht₀_int)
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  set c' := R + η
  set δ := η / 2
  have hδ : 0 < δ := half_pos hη
  have hc'δ : R + δ = c' - δ := by dsimp [c', δ]; ring
  by_cases hL_le : ∀ᵐ ξ ∂ν, L ξ ≤ c'
  · rw [← worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le_const hε hL hL_le]; linarith
  · set p₀ := ν.real {ξ | c' ≤ L ξ}
    have hp₀_pos : 0 < p₀ := by
      have hne0 : ν {ξ | c' ≤ L ξ} ≠ 0 := fun h0 ↦ hL_le (by
        rw [ae_iff]
        exact measure_mono_null (fun ξ hξ ↦ (not_le.mp hξ).le) h0)
      exact ENNReal.toReal_pos hne0 (measure_ne_top _ _)
    set N₀ : ℕ := Nat.ceil (max c' 0)
    set L_tr : ℕ → Ξ → ℝ := fun n ξ ↦ min (L ξ) ((N₀ + n : ℕ) : ℝ)
    have hLtr_int : ∀ n, ∀ Q ∈ klBall ν ε, Integrable (L_tr n) Q := fun n Q hQ ↦ by
      have : IsProbabilityMeasure Q := ((mem_klBall_iff).mp hQ).1
      have hLQ := hL Q hQ
      refine (hLQ.abs.add (integrable_const ((N₀ + n : ℕ) : ℝ))).mono'
        ((hLQ.aemeasurable.min aemeasurable_const).aestronglyMeasurable) (ae_of_all _ fun ξ ↦ ?_)
      simp only [Real.norm_eq_abs, Pi.add_apply, L_tr, min_def]
      split_ifs
      · linarith [Nat.cast_nonneg (α := ℝ) (N₀ + n)]
      · rw [abs_of_nonneg (Nat.cast_nonneg (N₀ + n))]; linarith [abs_nonneg (L ξ)]
    have hLtr_risk : ∀ n, worstCaseRisk (klBall ν ε) (L_tr n) ≤ R := fun n ↦
      worstCaseRisk_le_of_forall_le (klBall_nonempty ν hε.le) fun Q hQ ↦
        (integral_mono (hLtr_int n Q hQ) (hL Q hQ) fun ξ ↦ min_le_left _ _).trans
          (le_worstCaseRisk L hQ hbdd_risk)
    have hex_t : ∀ n : ℕ, ∃ t > 0, cgf (L_tr n) ν t < t * (c' - δ) - ε := fun n ↦ by
      have hsd := worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le_const hε (hLtr_int n)
        (ae_of_all _ fun ξ ↦ min_le_right _ _)
      have hLn_am := (hLtr_int n ν (self_mem_klBall ν hε.le)).aemeasurable
      have hne_n : (klDualDomain ν (L_tr n) |>.image (klDualObj ν ε (L_tr n))).Nonempty :=
        ⟨_, mem_image_of_mem _ (inv_mem_klDualDomain_iff.mpr ⟨zero_lt_one,
          integrable_exp_mul_of_le 1 _ zero_le_one hLn_am
            (ae_of_all _ fun _ ↦ min_le_right _ _)⟩)⟩
      have hlt : sInf (klDualObj ν ε (L_tr n) '' klDualDomain ν (L_tr n)) < c' - δ := by
        rw [← hsd, ← hc'δ]; linarith [hLtr_risk n]
      obtain ⟨_, ⟨γ, hγ, rfl⟩, hγ_lt⟩ := exists_lt_of_csInf_lt hne_n hlt
      obtain ⟨hγ_pos, _⟩ := (mem_klDualDomain_iff).mp hγ
      refine ⟨γ⁻¹, inv_pos.mpr hγ_pos, ?_⟩
      rw [← inv_inv γ, klDualObj_inv_eq, div_lt_iff₀ (inv_pos.mpr hγ_pos)] at hγ_lt
      linarith
    choose tseq htseq_pos htseq_cgf using hex_t
    set m₀ := ∫ ξ, |L ξ| ∂ν
    have hdenom_pos : ∀ n, ε < tseq n * (c' - δ + m₀) := fun n ↦ by
      have hLn_int : Integrable (L_tr n) ν := hLtr_int n ν (self_mem_klBall ν hε.le)
      have hgt_m : -m₀ ≤ ∫ ξ, L_tr n ξ ∂ν := by
        rw [← integral_neg]
        refine integral_mono hL_intν.abs.neg hLn_int fun ξ ↦ ?_
        simp only [L_tr, min_def]
        split_ifs
        · exact neg_abs_le (L ξ)
        · linarith [abs_nonneg (L ξ), Nat.cast_nonneg (α := ℝ) (N₀ + n)]
      have hexp_n : Integrable (fun ξ ↦ Real.exp (L_tr n ξ / (tseq n)⁻¹)) ν := by
        have h1 := integrable_exp_mul_of_le (tseq n) ((N₀ + n : ℕ) : ℝ) (htseq_pos n).le
          hLn_int.aemeasurable (ae_of_all _ fun _ ↦ min_le_right _ _)
        exact h1.congr (ae_of_all _ fun ξ ↦ by dsimp only; rw [div_inv_eq_mul, mul_comm])
      have hjens := integral_le_klDualObj_of_mem_klBall (self_mem_klBall ν le_rfl)
        (inv_pos.mpr (htseq_pos n)) hLn_int hexp_n
      rw [klDualObj_inv_eq, zero_add, le_div_iff₀ (htseq_pos n)] at hjens
      have := mul_le_mul_of_nonneg_right hgt_m (htseq_pos n).le
      linarith [htseq_cgf n]
    have hc_pos : 0 < c' - δ + m₀ :=
      pos_of_mul_pos_right (hε.trans (hdenom_pos 0)) (htseq_pos 0).le
    set a := ε / (c' - δ + m₀)
    have ha_pos : 0 < a := div_pos hε hc_pos
    set B := max a (-Real.log p₀ / δ)
    have htseq_Icc : ∀ n, tseq n ∈ Icc a B := fun n ↦ by
      refine ⟨(div_le_iff₀ hc_pos).mpr (hdenom_pos n).le, ?_⟩
      have hc'_le : c' ≤ ((N₀ + n : ℕ) : ℝ) := by
        calc c' ≤ max c' 0 := le_max_left _ _
          _ ≤ (N₀ : ℝ) := Nat.le_ceil _
          _ ≤ ((N₀ + n : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N₀ n
      have hsub_set : {ξ | c' ≤ L ξ} ⊆ {ξ | c' ≤ L_tr n ξ} :=
        fun ξ (hξ : c' ≤ L ξ) ↦ le_min hξ hc'_le
      have hLn_int : Integrable (L_tr n) ν := hLtr_int n ν (self_mem_klBall ν hε.le)
      have hch := (measureReal_mono hsub_set).trans
        (measure_ge_le_exp_cgf c' (htseq_pos n).le
          (integrable_exp_mul_of_le (tseq n) _ (htseq_pos n).le hLn_int.aemeasurable
            (ae_of_all _ fun _ ↦ min_le_right _ _)))
      have hexp_le : p₀ ≤ Real.exp (-tseq n * δ) :=
        hch.trans (Real.exp_le_exp.mpr (by linarith [htseq_cgf n, hε]))
      have hlog := Real.log_le_log hp₀_pos hexp_le
      rw [Real.log_exp] at hlog
      exact ((le_div_iff₀ hδ).mpr (by linarith)).trans (le_max_right _ _)
    obtain ⟨tstar, htstar_Icc, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq htseq_Icc
    have htstar_pos : 0 < tstar := ha_pos.trans_le htstar_Icc.1
    have hpt_lim : ∀ ξ, Tendsto (fun k ↦ ‖Real.exp (tseq (φ k) * L_tr (φ k) ξ)‖ₑ) atTop
        (𝓝 ‖Real.exp (tstar * L ξ)‖ₑ) := fun ξ ↦ by
      have hcont : Tendsto (fun k ↦ ‖Real.exp ((tseq ∘ φ) k * L ξ)‖ₑ) atTop
          (𝓝 ‖Real.exp (tstar * L ξ)‖ₑ) :=
        ((show Continuous (fun s : ℝ ↦ ‖Real.exp (s * L ξ)‖ₑ) by fun_prop).tendsto tstar).comp
          hφ_lim
      refine hcont.congr' ?_
      obtain ⟨K, hK⟩ := exists_nat_ge (L ξ)
      filter_upwards [eventually_ge_atTop K] with k hk
      have hle_φ : L ξ ≤ ((N₀ + φ k : ℕ) : ℝ) :=
        hK.trans (by exact_mod_cast hk.trans ((hφ_mono.id_le k).trans (Nat.le_add_left _ _)))
      dsimp only [Function.comp_def, L_tr]
      rw [min_eq_left hle_φ]
    have hfatou : ∫⁻ ξ, ‖Real.exp (tstar * L ξ)‖ₑ ∂ν ≤
        ENNReal.ofReal (Real.exp (tstar * (c' - δ) - ε)) := by
      have h1 : ∫⁻ ξ, ‖Real.exp (tstar * L ξ)‖ₑ ∂ν ≤
          liminf (fun k ↦ ∫⁻ ξ, ‖Real.exp (tseq (φ k) * L_tr (φ k) ξ)‖ₑ ∂ν) atTop := by
        have heq_lim : ∀ ξ, ‖Real.exp (tstar * L ξ)‖ₑ =
            liminf (fun k ↦ ‖Real.exp (tseq (φ k) * L_tr (φ k) ξ)‖ₑ) atTop :=
          fun ξ ↦ (hpt_lim ξ).liminf_eq.symm
        simp_rw [heq_lim]
        exact lintegral_liminf_le' fun k ↦
          ((((hLtr_int (φ k) ν (self_mem_klBall ν hε.le)).aemeasurable.const_mul
            (tseq (φ k))).exp).aestronglyMeasurable).eNorm
      have hupp : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp ((tseq ∘ φ) k * (c' - δ) - ε)))
          atTop (𝓝 (ENNReal.ofReal (Real.exp (tstar * (c' - δ) - ε)))) :=
        ((ENNReal.continuous_ofReal.comp
          (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (s * (c' - δ) - ε))).tendsto tstar).comp
          hφ_lim
      refine h1.trans (hupp.liminf_eq ▸ liminf_le_liminf (Eventually.of_forall fun k ↦ ?_))
      have hint_k := integrable_exp_mul_of_le (tseq (φ k)) ((N₀ + φ k : ℕ) : ℝ)
        (htseq_pos (φ k)).le (hLtr_int (φ k) ν (self_mem_klBall ν hε.le)).aemeasurable
        (ae_of_all _ fun _ ↦ min_le_right _ _)
      have hconv : ∫⁻ ξ, ‖Real.exp (tseq (φ k) * L_tr (φ k) ξ)‖ₑ ∂ν =
          ENNReal.ofReal (mgf (L_tr (φ k)) ν (tseq (φ k))) := by
        rw [mgf, ofReal_integral_eq_lintegral_ofReal hint_k
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal (Real.exp_pos _).le
      rw [hconv, ← exp_cgf hint_k]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (htseq_cgf (φ k)).le)
    have htstar_int : Integrable (fun ξ ↦ Real.exp (tstar * L ξ)) ν :=
      ⟨((hL_intν.aemeasurable.const_mul tstar).exp).aestronglyMeasurable,
        hfatou.trans_lt ENNReal.ofReal_lt_top⟩
    have hmgf_le : mgf L ν tstar ≤ Real.exp (tstar * (c' - δ) - ε) := by
      have hconv : ENNReal.ofReal (mgf L ν tstar) = ∫⁻ ξ, ‖Real.exp (tstar * L ξ)‖ₑ ∂ν := by
        rw [mgf, ofReal_integral_eq_lintegral_ofReal htstar_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        exact lintegral_congr fun _ ↦ (Real.eNorm_eq_ofReal (Real.exp_pos _).le).symm
      exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp (hconv ▸ hfatou)
    have hcgf_le : cgf L ν tstar ≤ tstar * (c' - δ) - ε := by
      have hlog := Real.log_le_log (mgf_pos htstar_int) hmgf_le
      rwa [Real.log_exp] at hlog
    have hmem_dom : tstar⁻¹ ∈ klDualDomain ν L :=
      inv_mem_klDualDomain_iff.mpr ⟨htstar_pos, htstar_int⟩
    have hdual_le : klDualObj ν ε L tstar⁻¹ ≤ R + η := by
      rw [klDualObj_inv_eq, div_le_iff₀ htstar_pos]
      have hle_c' : c' - δ ≤ R + η := by dsimp [c', δ]; linarith
      linarith [mul_le_mul_of_nonneg_left hle_c' htstar_pos.le]
    refine (csInf_le ⟨R, ?_⟩ (mem_image_of_mem _ hmem_dom)).trans hdual_le
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγp, he⟩ := (mem_klDualDomain_iff).mp hγ
    exact worstCaseRisk_klBall_le_klDualObj hε.le hγp hL he

/-- **Unconditional KL-DRO strong duality**: for any probability measure $\nu$, any radius
$\epsilon \ge 0$, and any loss $L : \Xi \to \mathbb{R}$ integrable on $\mathcal{B}_\epsilon(\nu)$
with finite positive exponential moment under $\nu$,
$\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) =
\inf_{\gamma \in \mathrm{klDualDomain}\,\nu\,L} \mathrm{klDualObj}\,\nu\,\epsilon\,L\,\gamma$. -/
theorem worstCaseRisk_klBall_eq_sInf_klDualObj
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε) {L : Ξ → ℝ}
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hmgf : ∃ t > 0, Integrable (fun ξ ↦ Real.exp (t * L ξ)) ν) :
    worstCaseRisk (klBall ν ε) L = sInf (klDualObj ν ε L '' klDualDomain ν L) := by
  rcases hε.eq_or_lt with rfl | hε_pos
  · obtain ⟨t₀, ht₀_pos, ht₀_int⟩ := hmgf
    have hdom_ne : (klDualDomain ν L).Nonempty :=
      ⟨t₀⁻¹, inv_mem_klDualDomain_iff.mpr ⟨ht₀_pos, ht₀_int⟩⟩
    refine le_antisymm (worstCaseRisk_klBall_le_sInf_klDualObj le_rfl hdom_ne hL) ?_
    rw [worstCaseRisk_klBall_zero]
    refine ge_of_tendsto (tendsto_cgf_div_nhdsGT_zero ht₀_pos (hL ν (self_mem_klBall ν le_rfl))
      ht₀_int) ?_
    filter_upwards [Ioo_mem_nhdsGT ht₀_pos] with t ht
    have hmem : t⁻¹ ∈ klDualDomain ν L := inv_mem_klDualDomain_iff.mpr
      ⟨ht.1, integrable_exp_mul_of_nonneg_of_le ht₀_int ht.1.le ht.2.le⟩
    rw [show cgf L ν t / t = klDualObj ν 0 L t⁻¹ by rw [klDualObj_inv_eq, zero_add]]
    refine csInf_le ⟨∫ ξ, L ξ ∂ν, ?_⟩ (mem_image_of_mem _ hmem)
    rintro _ ⟨γ, hγ, rfl⟩
    obtain ⟨hγp, he⟩ := (mem_klDualDomain_iff).mp hγ
    simpa [worstCaseRisk_klBall_zero] using worstCaseRisk_klBall_le_klDualObj le_rfl hγp hL he
  · exact worstCaseRisk_klBall_eq_sInf_klDualObj_pos hε_pos hL hmgf

/-- **Unconditional KL-DRO strong duality for lower-bounded losses**: when $L$ is bounded below
$\nu$-almost everywhere and has a finite positive exponential moment, integrability over
$\mathcal{B}_\epsilon(\nu)$ is discharged automatically. -/
theorem worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε) {L : Ξ → ℝ}
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂ν, c ≤ L ξ)
    (hmgf : ∃ t > 0, Integrable (fun ξ ↦ Real.exp (t * L ξ)) ν) :
    worstCaseRisk (klBall ν ε) L = sInf (klDualObj ν ε L '' klDualDomain ν L) := by
  obtain ⟨c, hcb⟩ := hc
  obtain ⟨t, ht, hexp⟩ := hmgf
  refine worstCaseRisk_klBall_eq_sInf_klDualObj hε (fun Q hQ ↦ ?_) ⟨t, ht, hexp⟩
  obtain ⟨hQprob, hkl, _⟩ := (mem_klBall_iff).mp hQ
  exact integrable_of_klDiv_ne_top_of_ae_le_of_integrable_exp hkl hcb ht hexp

/-- **Unconditional KL-DRO strong duality under two-sided exponential moments**: when $\exp(\delta
L)$ and $\exp(-\delta L)$ are both $\nu$-integrable for some $\delta > 0$, integrability over
$\mathcal{B}_\epsilon(\nu)$ is discharged automatically. -/
theorem worstCaseRisk_klBall_eq_sInf_klDualObj_of_pos_neg_mgf
    {ν : Measure Ξ} [IsProbabilityMeasure ν] {ε : ℝ} (hε : 0 ≤ ε) {L : Ξ → ℝ}
    (hmgf : ∃ δ > 0, Integrable (fun ξ ↦ Real.exp (δ * L ξ)) ν ∧
      Integrable (fun ξ ↦ Real.exp (-δ * L ξ)) ν) :
    worstCaseRisk (klBall ν ε) L = sInf (klDualObj ν ε L '' klDualDomain ν L) := by
  obtain ⟨δ, hδ, hpos, hneg⟩ := hmgf
  refine worstCaseRisk_klBall_eq_sInf_klDualObj hε (fun Q hQ ↦ ?_) ⟨δ, hδ, hpos⟩
  obtain ⟨hQprob, hkl, _⟩ := (mem_klBall_iff).mp hQ
  exact integrable_of_klDiv_ne_top_of_integrable_exp_pos_neg hkl hδ hpos hneg

/-- **Weak duality for $\mathrm{BAS}_{\mathrm{PP}}$**: for $\epsilon \ge 0$ and
$\gamma > 0$, $\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(L) \le
\mathrm{klDualObj}\,(\mathrm{posteriorPredictive}\,P\,\rho)\,\epsilon\,L\,\gamma$. -/
theorem basPPRisk_le_klDualObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε γ : ℝ} {L : Ξ → ℝ}
    (hε : 0 ≤ ε) (hγ : 0 < γ) (hL : ∀ Q ∈ basPP P ρ ε, Integrable L Q)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (posteriorPredictive P ρ)) :
    basPPRisk P ρ ε L ≤ klDualObj (posteriorPredictive P ρ) ε L γ := by
  rw [basPPRisk_def, basPP_def]
  rw [basPP_def] at hL
  exact worstCaseRisk_klBall_le_klDualObj hε hγ hL hexp

/-- **Infimum weak duality for $\mathrm{BAS}_{\mathrm{PP}}$**: for $\epsilon \ge 0$ and nonempty
$S \subseteq \mathrm{klDualDomain}\,(\mathrm{posteriorPredictive}\,P\,\rho)\,L$,
$\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(L) \le
\inf_{\gamma \in S} \mathrm{klDualObj}\,\mathbb{P}_n\,\epsilon\,L\,\gamma$. -/
theorem basPPRisk_le_sInf_klDualObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} {L : Ξ → ℝ} {S : Set ℝ}
    (hε : 0 ≤ ε) (hS_ne : S.Nonempty) (hS : S ⊆ klDualDomain (posteriorPredictive P ρ) L)
    (hL : ∀ Q ∈ basPP P ρ ε, Integrable L Q) :
    basPPRisk P ρ ε L ≤ sInf (klDualObj (posteriorPredictive P ρ) ε L '' S) := by
  rw [basPPRisk_def, basPP_def]
  rw [basPP_def] at hL
  exact worstCaseRisk_klBall_le_sInf_klDualObj_of_subset hε hS_ne hS hL

/-- **Unconditional strong duality for $\mathrm{BAS}_{\mathrm{PP}}$**: under the finite-MGF
property `HasFiniteMGF (posteriorPredictive P ρ) f` and $\epsilon > 0$,
$\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(f_x) =
\inf_{\gamma \in \mathrm{klDualDomain}\,\mathbb{P}_n\,f_x}
\mathrm{klDualObj}\,\mathbb{P}_n\,\epsilon\,f_x\,\gamma$. -/
theorem basPPRisk_eq_sInf_klDualObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} (hε : 0 < ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (posteriorPredictive P ρ) f)
    (hL : ∀ Q ∈ basPP P ρ ε, Integrable (f x) Q) :
    basPPRisk P ρ ε (f x) =
      sInf (klDualObj (posteriorPredictive P ρ) ε (f x) ''
        klDualDomain (posteriorPredictive P ρ) (f x)) := by
  rw [basPPRisk_def, basPP_def]
  rw [basPP_def] at hL
  rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj hε.le hL (hmgf x)

/-- **Unconditional strong duality for $\mathrm{BAS}_{\mathrm{PP}}$ with lower-bounded loss**:
under `HasFiniteMGF (posteriorPredictive P ρ) f`, $\epsilon > 0$, and an a.e. lower bound on
$f_x$, integrability over $\mathcal{B}_\epsilon(\mathbb{P}_n)$ is automatic. -/
theorem basPPRisk_eq_sInf_klDualObj_of_ae_le {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} (hε : 0 < ε) {f : X → Ξ → ℝ} (x : X)
    (hmgf : HasFiniteMGF (posteriorPredictive P ρ) f)
    (hc : ∃ c : ℝ, ∀ᵐ ξ ∂(posteriorPredictive P ρ), c ≤ f x ξ) :
    basPPRisk P ρ ε (f x) =
      sInf (klDualObj (posteriorPredictive P ρ) ε (f x) ''
        klDualDomain (posteriorPredictive P ρ) (f x)) := by
  rw [basPPRisk_def, basPP_def]
  rw [hasFiniteMGF_def] at hmgf
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_ae_le hε.le hc (hmgf x)

/-- **Strong duality for $\mathrm{BAS}_{\mathrm{PP}}$ at optimal multiplier $\gamma^\star > 0$**
when the tilted posterior predictive measure achieves KL divergence $\epsilon$. -/
theorem basPPRisk_eq_klDualObj_of_tilted_klDiv_eq {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {L : Ξ → ℝ} {γstar ε : ℝ}
    (hγ : 0 < γstar) (hL : ∀ Q ∈ basPP P ρ ε, Integrable L Q)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γstar)) (posteriorPredictive P ρ))
    (hLt : Integrable L ((posteriorPredictive P ρ).tilted (fun ξ ↦ L ξ / γstar)))
    (hkl_eq : (klDiv ((posteriorPredictive P ρ).tilted (fun ξ ↦ L ξ / γstar))
      (posteriorPredictive P ρ)).toReal = ε) :
    basPPRisk P ρ ε L = klDualObj (posteriorPredictive P ρ) ε L γstar := by
  rw [basPPRisk_def, basPP_def]
  rw [basPP_def] at hL
  exact worstCaseRisk_klBall_eq_klDualObj_of_tilted_klDiv_eq hγ hL hexp hLt hkl_eq

/-- **Strong infimum duality for $\mathrm{BAS}_{\mathrm{PP}}$ at an attaining tilted multiplier**:
$\mathcal{R}_{\mathcal{B}_\epsilon(\mathbb{P}_n)}(L) =
\inf_{\gamma \in S} \mathrm{klDualObj}\,\mathbb{P}_n\,\epsilon\,L\,\gamma$. -/
theorem basPPRisk_eq_sInf_klDualObj_of_tilted_klDiv_eq {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {L : Ξ → ℝ} {S : Set ℝ} {γstar ε : ℝ}
    (hγS : γstar ∈ S) (hS : S ⊆ klDualDomain (posteriorPredictive P ρ) L)
    (hL : ∀ Q ∈ basPP P ρ ε, Integrable L Q)
    (hLt : Integrable L ((posteriorPredictive P ρ).tilted (fun ξ ↦ L ξ / γstar)))
    (hkl_eq : (klDiv ((posteriorPredictive P ρ).tilted (fun ξ ↦ L ξ / γstar))
      (posteriorPredictive P ρ)).toReal = ε) :
    basPPRisk P ρ ε L = sInf (klDualObj (posteriorPredictive P ρ) ε L '' S) := by
  rw [basPPRisk_def, basPP_def]
  rw [basPP_def] at hL
  exact worstCaseRisk_klBall_eq_sInf_klDualObj_of_tilted_klDiv_eq hγS hS hL hLt hkl_eq

end KLDROStrongDuality

/-! ### 3. $\mathrm{BAS}_{\mathrm{PE}}$ Dual Upper Bound and BDRO Two-Stage Dual -/

section BASPEDualUpperBound

variable {Θ Ξ : Type*} [MeasurableSpace Θ] [MeasurableSpace Ξ]

/-- **First-stage Lagrangian relaxation bound for $\mathrm{BAS}_{\mathrm{PE}}$**: for any
$Q \in \mathcal{A}_\epsilon(\rho)$ and $\gamma > 0$,
$\int_\Xi L\,dQ \le \gamma \epsilon + \gamma \bigl(\int_\Xi \frac{L(\xi)}{\gamma}\,dQ(\xi) -
\int_\Theta (d_{\mathrm{KL}}(Q \Vert P_\theta)).\mathrm{toReal}\,d\rho(\theta)\bigr)$. -/
theorem integral_le_lagrangian_of_mem_basPE {P : Kernel Θ Ξ} {ρ : Measure Θ} {Q : Measure Ξ}
    {ε γ : ℝ} {L : Ξ → ℝ} (hQ : Q ∈ basPE P ρ ε) (hγ : 0 < γ)
    (hmeas : AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ) :
    ∫ ξ, L ξ ∂Q ≤
      γ * ε + γ * (∫ ξ, (L ξ / γ) ∂Q - ∫ θ, (klDiv Q (P θ)).toReal ∂ρ) := by
  obtain ⟨_, hfin, hle⟩ := (mem_basPE_iff).mp hQ
  rw [← expectedKLReal_eq_integral_toReal hmeas hfin, integral_div, mul_sub,
    mul_div_cancel₀ _ hγ.ne']
  linarith [mul_le_mul_of_nonneg_left hle hγ.le]

/-- **Second-stage Jensen conjugate bound for $\mathrm{BAS}_{\mathrm{PE}}$**:
$\gamma \bigl(\int_\Xi \frac{L(\xi)}{\gamma}\,dQ(\xi) -
\int_\Theta (d_{\mathrm{KL}}(Q \Vert P_\theta)).\mathrm{toReal}\,d\rho(\theta)\bigr) \le
\int_\Theta \gamma \ln \bigl(\int_\Xi e^{L(\xi)/\gamma}\,dP_\theta(\xi)\bigr)\,d\rho(\theta)$. -/
theorem lagrangian_le_integral_log_exp_of_mem_basPE {P : Kernel Θ Ξ} {ρ : Measure Θ}
    {Q : Measure Ξ} [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε γ : ℝ} {L : Ξ → ℝ}
    (hQ : Q ∈ basPE P ρ ε) (hγ : 0 < γ) (hLQ : Integrable L Q)
    (hmeas : AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ)
    (hexp : ∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ))
    (hlog_int : Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ) :
    γ * (∫ ξ, (L ξ / γ) ∂Q - ∫ θ, (klDiv Q (P θ)).toReal ∂ρ) ≤
      ∫ θ, γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) ∂ρ := by
  obtain ⟨hQprob, hfin, _⟩ := (mem_basPE_iff).mp hQ
  rw [expectedKL_def] at hfin
  have hkl_int : Integrable (fun θ ↦ (klDiv Q (P θ)).toReal) ρ :=
    integrable_toReal_of_lintegral_ne_top hmeas hfin
  have hkl_ae : ∀ᵐ θ ∂ρ, klDiv Q (P θ) ≠ ∞ := (ae_lt_top' hmeas hfin).mono fun _ hlt ↦ hlt.ne
  have hpt : ∀ᵐ θ ∂ρ, ∫ ξ, L ξ ∂Q - γ * (klDiv Q (P θ)).toReal ≤
      γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) := by
    filter_upwards [hexp, hkl_ae] with θ hexpθ hklθ
    exact integral_sub_mul_toReal_klDiv_le hγ hLQ hexpθ hklθ
  have hmono : ∫ θ, (∫ ξ, L ξ ∂Q - γ * (klDiv Q (P θ)).toReal) ∂ρ ≤
      ∫ θ, γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) ∂ρ :=
    integral_mono_ae ((integrable_const _).sub (hkl_int.const_mul γ)) hlog_int hpt
  rw [integral_sub (integrable_const _) (hkl_int.const_mul γ), integral_const, probReal_univ,
    smul_eq_mul, one_mul, integral_const_mul] at hmono
  rw [integral_div, mul_sub, mul_div_cancel₀ _ hγ.ne']
  exact hmono

/-- **Pointwise dual upper bound on $\mathrm{BAS}_{\mathrm{PE}}$**: for every
$Q \in \mathcal{A}_\epsilon(\rho)$ and $\gamma > 0$,
$\int_\Xi L\,dQ \le \mathrm{basPEDualUpperObj}\,P\,\rho\,\epsilon\,L\,\gamma$. -/
theorem integral_le_basPEDualUpperObj_of_mem_basPE {P : Kernel Θ Ξ} {ρ : Measure Θ}
    {Q : Measure Ξ} [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε γ : ℝ} {L : Ξ → ℝ}
    (hQ : Q ∈ basPE P ρ ε) (hγ : 0 < γ) (hLQ : Integrable L Q)
    (hmeas : AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ)
    (hexp : ∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ))
    (hlog_int : Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ) :
    ∫ ξ, L ξ ∂Q ≤ basPEDualUpperObj P ρ ε L γ := by
  have h1 := integral_le_lagrangian_of_mem_basPE (L := L) hQ hγ hmeas
  have h2 := lagrangian_le_integral_log_exp_of_mem_basPE hQ hγ hLQ hmeas hexp hlog_int
  rw [basPEDualUpperObj_apply]; linarith

/-- **Worst-case risk upper bound for $\mathrm{BAS}_{\mathrm{PE}}$**:
$\mathcal{R}_{\mathcal{A}_\epsilon(\rho)}(L) \le
\mathrm{basPEDualUpperObj}\,P\,\rho\,\epsilon\,L\,\gamma$. -/
theorem basPERisk_le_basPEDualUpperObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε γ : ℝ} {L : Ξ → ℝ}
    (hne : (basPE P ρ ε).Nonempty) (hγ : 0 < γ)
    (hL : ∀ Q ∈ basPE P ρ ε, Integrable L Q)
    (hmeas : ∀ Q ∈ basPE P ρ ε, AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ)
    (hexp : ∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ))
    (hlog_int : Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ) :
    basPERisk P ρ ε L ≤ basPEDualUpperObj P ρ ε L γ := by
  rw [basPERisk_def]
  exact worstCaseRisk_le_of_forall_le hne fun Q hQ ↦
    integral_le_basPEDualUpperObj_of_mem_basPE hQ hγ (hL Q hQ) (hmeas Q hQ) hexp hlog_int

/-- **Infimum dual upper bound for $\mathrm{BAS}_{\mathrm{PE}}$ over a multiplier set $S$**:
$\mathcal{R}_{\mathcal{A}_\epsilon(\rho)}(L) \le
\inf_{\gamma \in S} \mathrm{basPEDualUpperObj}\,P\,\rho\,\epsilon\,L\,\gamma$. -/
theorem basPERisk_le_sInf_basPEDualUpperObj_of_subset {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} {L : Ξ → ℝ} {S : Set ℝ}
    (hne : (basPE P ρ ε).Nonempty) (hS_ne : S.Nonempty) (hS_pos : ∀ γ ∈ S, 0 < γ)
    (hL : ∀ Q ∈ basPE P ρ ε, Integrable L Q)
    (hmeas : ∀ Q ∈ basPE P ρ ε, AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ)
    (hexp : ∀ γ ∈ S, ∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ))
    (hlog_int : ∀ γ ∈ S, Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ) :
    basPERisk P ρ ε L ≤ sInf (basPEDualUpperObj P ρ ε L '' S) := by
  refine le_csInf (hS_ne.image _) ?_
  rintro _ ⟨γ, hγS, rfl⟩
  exact basPERisk_le_basPEDualUpperObj hne (hS_pos γ hγS) hL hmeas (hexp γ hγS) (hlog_int γ hγS)

/-- **Infimum dual upper bound for $\mathrm{BAS}_{\mathrm{PE}}$ over the full effective domain**:
$\mathcal{R}_{\mathcal{A}_\epsilon(\rho)}(L) \le \inf_{\gamma}
\mathrm{basPEDualUpperObj}\,P\,\rho\,\epsilon\,L\,\gamma$, where the infimum ranges over all
$\gamma > 0$ for which the inner exponential moment and outer log-MGF are integrable. -/
theorem basPERisk_le_sInf_basPEDualUpperObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε : ℝ} {L : Ξ → ℝ}
    (hne : (basPE P ρ ε).Nonempty)
    (hdom_ne : {γ : ℝ | 0 < γ ∧
      (∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ)) ∧
      Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ}.Nonempty)
    (hL : ∀ Q ∈ basPE P ρ ε, Integrable L Q)
    (hmeas : ∀ Q ∈ basPE P ρ ε, AEMeasurable (fun θ ↦ klDiv Q (P θ)) ρ) :
    basPERisk P ρ ε L ≤ sInf (basPEDualUpperObj P ρ ε L ''
      {γ : ℝ | 0 < γ ∧
        (∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ)) ∧
        Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ}) :=
  basPERisk_le_sInf_basPEDualUpperObj_of_subset hne hdom_ne
    (fun _ h ↦ h.1) hL hmeas (fun _ h ↦ h.2.1) (fun _ h ↦ h.2.2)

/-- **Comparison between `bdroRisk` and `basPEDualUpperObj`**: for every $\gamma > 0$ and
$\epsilon \ge 0$, `bdroRisk P ρ ε L ≤ basPEDualUpperObj P ρ ε L γ`. -/
theorem bdroRisk_le_basPEDualUpperObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] [IsProbabilityMeasure ρ] {ε γ : ℝ} {L : Ξ → ℝ}
    (hε : 0 ≤ ε) (hγ : 0 < γ)
    (hL : ∀ᵐ θ ∂ρ, ∀ Q ∈ klBall (P θ) ε, Integrable L Q)
    (hexp : ∀ᵐ θ ∂ρ, Integrable (fun ξ ↦ Real.exp (L ξ / γ)) (P θ))
    (hw_int : Integrable (fun θ ↦ worstCaseRisk (klBall (P θ) ε) L) ρ)
    (hlog_int : Integrable (fun θ ↦ γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ) :
    bdroRisk P ρ ε L ≤ basPEDualUpperObj P ρ ε L γ := by
  rw [bdroRisk_def, basPEDualUpperObj_apply]
  have hpt : ∀ᵐ θ ∂ρ, worstCaseRisk (klBall (P θ) ε) L ≤
      γ * ε + γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ)) := by
    filter_upwards [hL, hexp] with θ hLθ hexpθ
    simpa [klDualObj_apply] using worstCaseRisk_klBall_le_klDualObj hε hγ hLθ hexpθ
  have hrhs_int : Integrable (fun θ ↦ γ * ε + γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ρ :=
    (integrable_const (γ * ε)).add hlog_int
  have hmono : ∫ θ, worstCaseRisk (klBall (P θ) ε) L ∂ρ ≤
      ∫ θ, (γ * ε + γ * Real.log (∫ ξ, Real.exp (L ξ / γ) ∂(P θ))) ∂ρ :=
    integral_mono_ae hw_int hrhs_int hpt
  rw [integral_add (integrable_const (γ * ε)) hlog_int, integral_const, probReal_univ,
    smul_eq_mul, one_mul] at hmono
  exact hmono

/-- **Two-stage BDRO strong duality**: under $\epsilon \ge 0$ and $\rho$-a.e. finite positive
exponential moments under $P_\theta$, `bdroRisk P ρ ε L` equals the posterior expectation of the
inner single-stage KL-DRO dual value. -/
theorem bdroRisk_eq_integral_sInf_klDualObj {P : Kernel Θ Ξ} {ρ : Measure Θ}
    [IsMarkovKernel P] {ε : ℝ} (hε : 0 ≤ ε) {L : Ξ → ℝ}
    (hL : ∀ᵐ θ ∂ρ, ∀ Q ∈ klBall (P θ) ε, Integrable L Q)
    (hmgf : ∀ᵐ θ ∂ρ, ∃ t > 0, Integrable (fun ξ ↦ Real.exp (t * L ξ)) (P θ)) :
    bdroRisk P ρ ε L =
      ∫ θ, sInf (klDualObj (P θ) ε L '' klDualDomain (P θ) L) ∂ρ := by
  rw [bdroRisk_def]
  refine integral_congr_ae ?_
  filter_upwards [hL, hmgf] with θ hLθ hmgfθ
  exact worstCaseRisk_klBall_eq_sInf_klDualObj hε hLθ hmgfθ

end BASPEDualUpperBound

/-! ### 4. Worst-Case Tilted Distributions and Non-Vacuity Witness -/

section WorstCaseDistributions

variable {Ξ : Type*} [MeasurableSpace Ξ]

/-- Explicit `withDensity` representation of `worstCaseTilted ν L γ`. -/
theorem worstCaseTilted_eq_withDensity (ν : Measure Ξ) (L : Ξ → ℝ) (γ : ℝ) :
    worstCaseTilted ν L γ =
      ν.withDensity (fun ξ ↦
        ENNReal.ofReal (Real.exp (L ξ / γ) / ∫ ζ, Real.exp (L ζ / γ) ∂ν)) := by
  rw [worstCaseTilted_def, Measure.tilted]

/-- `worstCaseTilted ν L γ` is absolutely continuous with respect to $\nu$. -/
theorem worstCaseTilted_absolutelyContinuous (ν : Measure Ξ) (L : Ξ → ℝ) (γ : ℝ) :
    worstCaseTilted ν L γ ≪ ν := by
  rw [worstCaseTilted_def]; exact tilted_absolutelyContinuous ν _

/-- When $\exp(L/\gamma) \in L^1(\nu)$, $\nu \ll \mathrm{worstCaseTilted}\,\nu\,L\,\gamma$. -/
theorem absolutelyContinuous_worstCaseTilted {ν : Measure Ξ} {L : Ξ → ℝ} {γ : ℝ}
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) :
    ν ≪ worstCaseTilted ν L γ := by
  rw [worstCaseTilted_def]; exact absolutelyContinuous_tilted hexp

/-- `worstCaseTilted ν L γ` is a probability measure whenever $\nu \ne 0$ and
$\exp(L/\gamma) \in L^1(\nu)$. -/
theorem isProbabilityMeasure_worstCaseTilted {ν : Measure Ξ} [NeZero ν] {L : Ξ → ℝ} {γ : ℝ}
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν) :
    IsProbabilityMeasure (worstCaseTilted ν L γ) := by
  rw [worstCaseTilted_def]; exact isProbabilityMeasure_tilted hexp

/-- Integration against `worstCaseTilted ν L γ` reweights by the normalized Boltzmann density. -/
theorem integral_worstCaseTilted (ν : Measure Ξ) (L : Ξ → ℝ) (γ : ℝ) (g : Ξ → ℝ) :
    ∫ ξ, g ξ ∂(worstCaseTilted ν L γ) =
      ∫ ξ, (Real.exp (L ξ / γ) / ∫ ζ, Real.exp (L ζ / γ) ∂ν) * g ξ ∂ν := by
  rw [worstCaseTilted_def]
  simpa [smul_eq_mul] using integral_tilted (μ := ν) (fun ξ ↦ L ξ / γ) g

/-- `worstCaseTilted ν L γ` belongs to the KL ball around $\nu$ of radius
$(d_{\mathrm{KL}}(\mathrm{worstCaseTilted}\,\nu\,L\,\gamma \Vert \nu)).\mathrm{toReal}$. -/
theorem worstCaseTilted_mem_klBall_self {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ξ → ℝ} {γ : ℝ} (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hLt : Integrable (fun ξ ↦ L ξ / γ) (worstCaseTilted ν L γ)) :
    worstCaseTilted ν L γ ∈ klBall ν (klDiv (worstCaseTilted ν L γ) ν).toReal := by
  rw [worstCaseTilted_def] at hLt ⊢
  exact mem_klBall_iff.mpr
    ⟨isProbabilityMeasure_tilted hexp, klDiv_tilted_self_ne_top hexp hLt, le_rfl⟩

/-- When $(d_{\mathrm{KL}}(\mathrm{worstCaseTilted}\,\nu\,L\,\gamma \Vert \nu)).\mathrm{toReal} =
\epsilon$, `worstCaseTilted ν L γ` belongs to `klBall ν ε`. -/
theorem worstCaseTilted_mem_klBall_of_klDiv_eq {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {L : Ξ → ℝ} {γ ε : ℝ} (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hLt : Integrable L (worstCaseTilted ν L γ))
    (hkl_eq : (klDiv (worstCaseTilted ν L γ) ν).toReal = ε) :
    worstCaseTilted ν L γ ∈ klBall ν ε := by
  rw [worstCaseTilted_def] at hLt hkl_eq ⊢
  exact tilted_mem_klBall_of_toReal_klDiv_le hexp hLt hkl_eq.le

/-- **Optimality of the worst-case tilted distribution**: `worstCaseTilted ν L γ` maximizes
$\int_\Xi L\,dQ$ over all $Q \in \mathcal{B}_\epsilon(\nu)$. -/
theorem integral_le_integral_worstCaseTilted_of_mem_klBall {ν Q : Measure Ξ}
    [IsProbabilityMeasure ν] {L : Ξ → ℝ} {γ ε : ℝ} (hγ : 0 < γ)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hLt : Integrable L (worstCaseTilted ν L γ))
    (hkl_eq : (klDiv (worstCaseTilted ν L γ) ν).toReal = ε)
    (hQ : Q ∈ klBall ν ε) (hLQ : Integrable L Q) :
    ∫ ξ, L ξ ∂Q ≤ ∫ ξ, L ξ ∂(worstCaseTilted ν L γ) := by
  rw [worstCaseTilted_def] at hLt hkl_eq ⊢
  rw [integral_tilted_eq_klDualObj_of_toReal_klDiv_eq hγ hexp hLt hkl_eq]
  exact integral_le_klDualObj_of_mem_klBall hQ hγ hLQ hexp

/-- **Worst-case risk attainment by `worstCaseTilted ν L γ`**:
$\mathcal{R}_{\mathcal{B}_\epsilon(\nu)}(L) =
\int_\Xi L\,d(\mathrm{worstCaseTilted}\,\nu\,L\,\gamma)$. -/
theorem worstCaseRisk_klBall_eq_integral_worstCaseTilted {ν : Measure Ξ}
    [IsProbabilityMeasure ν] {L : Ξ → ℝ} {γ ε : ℝ} (hγ : 0 < γ)
    (hexp : Integrable (fun ξ ↦ Real.exp (L ξ / γ)) ν)
    (hL : ∀ Q ∈ klBall ν ε, Integrable L Q)
    (hLt : Integrable L (worstCaseTilted ν L γ))
    (hkl_eq : (klDiv (worstCaseTilted ν L γ) ν).toReal = ε) :
    worstCaseRisk (klBall ν ε) L = ∫ ξ, L ξ ∂(worstCaseTilted ν L γ) := by
  rw [worstCaseTilted_def] at hLt hkl_eq ⊢
  rw [worstCaseRisk_klBall_eq_klDualObj_of_tilted_klDiv_eq hγ hL hexp hLt hkl_eq,
    integral_tilted_eq_klDualObj_of_toReal_klDiv_eq hγ hexp hLt hkl_eq]

end WorstCaseDistributions

section NonVacuity

private noncomputable def bernoulliHalf : Measure Bool :=
  (2⁻¹ : ℝ≥0) • Measure.dirac false + (2⁻¹ : ℝ≥0) • Measure.dirac true

private instance : IsProbabilityMeasure bernoulliHalf := by
  constructor
  simp [bernoulliHalf, add_apply, smul_apply, ENNReal.inv_two_add_inv_two]

private def boolLoss (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma integrable_bool_of_isFiniteMeasure (μ : Measure Bool) [IsFiniteMeasure μ]
    (g : Bool → ℝ) : Integrable g μ :=
  Integrable.of_finite

private lemma bernoulliHalf_ne_tilted_boolLoss :
    bernoulliHalf.tilted boolLoss ≠ bernoulliHalf := by
  intro heq
  have h1 := integral_tilted_sub_toReal_klDiv_eq (ν := bernoulliHalf) (h := boolLoss)
    (integrable_bool_of_isFiniteMeasure _ _) (integrable_bool_of_isFiniteMeasure _ _)
  rw [heq, klDiv_self, ENNReal.toReal_zero, sub_zero] at h1
  have hint_l : ∫ b, boolLoss b ∂bernoulliHalf = 0 := by
    simp [bernoulliHalf, boolLoss, integral_add_measure, integral_smul_nnreal_measure]
  have hint_exp : ∫ b, Real.exp (boolLoss b) ∂bernoulliHalf =
      (2⁻¹ : ℝ) * Real.exp (-1) + (2⁻¹ : ℝ) * Real.exp 1 := by
    simp [bernoulliHalf, boolLoss, integral_add_measure, integral_smul_nnreal_measure,
      NNReal.smul_def, smul_eq_mul]
  have hgt : 1 < (2⁻¹ : ℝ) * Real.exp (-1) + (2⁻¹ : ℝ) * Real.exp 1 := by
    have hsq : 0 < (Real.exp 1 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr (by simp))
    have hid : (2⁻¹ : ℝ) * Real.exp (-1) + (2⁻¹ : ℝ) * Real.exp 1 - 1 =
        (Real.exp 1 - 1) ^ 2 / (2 * Real.exp 1) := by
      rw [Real.exp_neg]; field_simp; ring
    linarith [div_pos hsq (mul_pos zero_lt_two (Real.exp_pos 1))]
  have hlog_pos : 0 < Real.log (∫ b, Real.exp (boolLoss b) ∂bernoulliHalf) := by
    rw [hint_exp]; exact Real.log_pos hgt
  linarith

/-- **Concrete non-vacuity theorem**: on `Bool` with uniform Bernoulli kernel $P_\theta =
\mathrm{Bernoulli}(1/2)$, uniform posterior $\rho = \mathrm{Bernoulli}(1/2)$, and loss
$L(b) = \pm 1$, there exists $\epsilon^\star > 0$ such that `HasFiniteMGF` holds,
$\mathcal{A}_{\epsilon^\star}(\rho)$ is nonempty and contained in
$\mathcal{B}_{\epsilon^\star}(\mathbb{P}_n)$, and strong duality
$\mathcal{R}_{\mathcal{B}_{\epsilon^\star}(\mathbb{P}_n)}(L) =
\mathrm{klDualObj}\,\mathbb{P}_n\,\epsilon^\star\,L\,1 =
\int_\Xi L\,d(\mathrm{worstCaseTilted}\,\mathbb{P}_n\,L\,1)$ holds. -/
theorem exists_bernoulli_bas_strong_duality_witness :
    ∃ (P : Kernel Bool Bool) (ρ : Measure Bool) (_ : IsMarkovKernel P)
      (_ : IsProbabilityMeasure ρ) (L : Bool → ℝ) (εstar : ℝ),
      0 < εstar ∧
      HasFiniteMGF (posteriorPredictive P ρ) (fun _ : Unit ↦ L) ∧
      (basPE P ρ εstar).Nonempty ∧
      basPE P ρ εstar ⊆ basPP P ρ εstar ∧
      basPPRisk P ρ εstar L = klDualObj (posteriorPredictive P ρ) εstar L 1 ∧
      basPPRisk P ρ εstar L =
        ∫ ξ, L ξ ∂(worstCaseTilted (posteriorPredictive P ρ) L 1) := by
  let P : Kernel Bool Bool := Kernel.const Bool bernoulliHalf
  let ρ : Measure Bool := bernoulliHalf
  have hpp : posteriorPredictive P ρ = bernoulliHalf := by
    rw [posteriorPredictive_def]
    simp only [P, ρ, Measure.const_comp, measure_univ, one_smul]
  let Qstar : Measure Bool := worstCaseTilted (posteriorPredictive P ρ) boolLoss 1
  have hQstar_eq : Qstar = bernoulliHalf.tilted boolLoss := by
    simp [Qstar, worstCaseTilted_def, hpp]
  have hexp : Integrable (fun ξ ↦ Real.exp (boolLoss ξ / 1)) (posteriorPredictive P ρ) :=
    integrable_bool_of_isFiniteMeasure _ _
  have hQstar_prob : IsProbabilityMeasure Qstar :=
    isProbabilityMeasure_worstCaseTilted hexp
  have hkl_ne : klDiv Qstar (posteriorPredictive P ρ) ≠ ∞ := by
    rw [show Qstar = (posteriorPredictive P ρ).tilted (fun ξ ↦ boolLoss ξ / 1) from
      worstCaseTilted_def _ _ _]
    exact klDiv_tilted_self_ne_top hexp (integrable_bool_of_isFiniteMeasure _ _)
  have hkl_ne' : klDiv Qstar bernoulliHalf ≠ ∞ := hpp ▸ hkl_ne
  have hkl_pos : 0 < (klDiv Qstar (posteriorPredictive P ρ)).toReal := by
    refine ENNReal.toReal_pos ?_ hkl_ne
    rw [ne_eq, klDiv_eq_zero_iff, hQstar_eq, hpp]
    exact bernoulliHalf_ne_tilted_boolLoss
  let εstar : ℝ := (klDiv Qstar (posteriorPredictive P ρ)).toReal
  have hεstar : εstar = (klDiv Qstar bernoulliHalf).toReal := by simp [εstar, hpp]
  have hQstar_pe : Qstar ∈ basPE P ρ εstar := by
    rw [mem_basPE_iff]
    refine ⟨hQstar_prob, ?_, ?_⟩
    · rw [expectedKL_def]
      simp only [P, Kernel.const_apply, lintegral_const, measure_univ, mul_one,
        ne_eq, hkl_ne', not_false_eq_true]
    · rw [expectedKLReal_def, expectedKL_def]
      simp only [P, Kernel.const_apply, lintegral_const, measure_univ, mul_one, hεstar, le_rfl]
  have hint_ball : ∀ Q ∈ basPP P ρ εstar, Integrable boolLoss Q := by
    intro Q hQ
    have : IsProbabilityMeasure Q := (mem_basPP_iff.mp hQ).1
    exact integrable_bool_of_isFiniteMeasure Q boolLoss
  refine ⟨P, ρ, inferInstance, inferInstance, boolLoss, εstar, hkl_pos, ?_, ⟨Qstar, hQstar_pe⟩,
    basPE_subset_basPP P ρ εstar, ?_, ?_⟩
  · rw [hasFiniteMGF_def]
    intro _
    exact ⟨1, zero_lt_one, integrable_bool_of_isFiniteMeasure _ _⟩
  · exact basPPRisk_eq_klDualObj_of_tilted_klDiv_eq zero_lt_one hint_ball hexp
      (integrable_bool_of_isFiniteMeasure _ _) (by simp [εstar, Qstar, worstCaseTilted_def])
  · rw [basPPRisk_def, basPP_def]
    rw [basPP_def] at hint_ball
    exact worstCaseRisk_klBall_eq_integral_worstCaseTilted zero_lt_one hexp hint_ball
      (integrable_bool_of_isFiniteMeasure _ _) rfl

end NonVacuity

end Papers.arxiv_2411_16829
