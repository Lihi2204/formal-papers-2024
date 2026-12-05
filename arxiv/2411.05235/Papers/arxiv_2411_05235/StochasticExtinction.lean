module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Builes, Jhoana P Romero-Leiton,
   Leon A. Valencia, "A comparative study of three mathematical approaches applied to the
   reversal of AMR", arXiv:2411.05235, https://arxiv.org/abs/2411.05235v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.LocalAdditiveSDE
public import Papers.arxiv_2411_05235.Model

import PaperLib.Probability.StochasticCalculus.ItoIntegral.MartingaleStrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Stochastic AMR Reversal Dynamics: Logarithmic Itô Formula and Subthreshold Extinction

Formalizes the logarithmic Itô calculus, Lamperti coordinate well-posedness, and subthreshold
almost-sure extinction for the stochastic antimicrobial resistance (AMR) plasmid-reversal model of
Builes, Romero-Leiton, and Valencia (`arXiv:2411.05235v1`, Section 3.3, `main.tex:314-353`,
`383-390`):

1. **Auxiliary saturation ratio, quadratic generator profile, and logarithmic Itô formula**:
   `stochPhi` ($\varphi(R) = (N - R) / (1 + \epsilon R)$), `stochLogQuadratic`
   ($f(u) = \beta u - (\gamma + \mu) - \frac{1}{2}\sigma^2 u^2$), the generator identity
   `stochLyapunovOp_log`, the pathwise simultaneous logarithmic Itô decomposition `stoch_log_ito`,
   and the martingale strong-law limit `stoch_log_ito_martingale_div_tendsto_zero` (under standard
   Lean axioms).
2. **Lamperti coordinates and non-explosive $(0, N)$-valued SDE well-posedness**:
   `stochVolatility_pos_on_Ioo`, `stochVolatility_hasDerivAt`, `stochVolatility_contDiffOn`,
   `stochLamperti_tendsto_zero`, `stochLamperti_tendsto_N`, `stochReducedDrift` and its global
   $C^2(\mathbb{R})$ regularity and endpoint limits (`stochReducedDrift_contDiff`,
   `stochReducedDrift_lamperti`, `stochReducedDrift_tendsto_atBot`,
   `stochReducedDrift_tendsto_atTop`), yielding `stoch_existsSDESolutionOn_Ioo` (under standard
   Lean axioms).
3. **Subthreshold stochastic extinction**: `stochLogQuadratic_le_at_N`,
   `stoch_extinction_of_itoProcess`, and `stoch_extinction`, establishing almost-sure exponential
   decay $\limsup_{t \to \infty} \frac{1}{t}\ln R(t) \le (\gamma + \mu)(\mathcal{K}_0^s - 1) < 0$
   and $\mathbb{P}(\lim_{t \to \infty} R(t) = 0) = 1$ when $\mathcal{K}_0^s < 1$ and
   $\sigma^2 N \le \beta$ (under standard Lean axioms).

## Main declarations

* `Papers.arxiv_2411_05235.stochPhi`, `Papers.arxiv_2411_05235.stochLogQuadratic`,
  `Papers.arxiv_2411_05235.stochLyapunovOp_log`
* `Papers.arxiv_2411_05235.stoch_log_ito`,
  `Papers.arxiv_2411_05235.stoch_log_ito_martingale_div_tendsto_zero`
* `Papers.arxiv_2411_05235.stochReducedDrift`,
  `Papers.arxiv_2411_05235.stoch_existsSDESolutionOn_Ioo`
* `Papers.arxiv_2411_05235.stochLogQuadratic_le_at_N`,
  `Papers.arxiv_2411_05235.stoch_extinction_of_itoProcess`,
  `Papers.arxiv_2411_05235.stoch_extinction`

## Source correspondence

`main.tex` (`arXiv:2411.05235v1`, Section 3.3):
* Auxiliary ratio, quadratic profile, and logarithmic Itô decomposition
  (`main.tex:329-342, 383-390`): `stochPhi`, `stochLogQuadratic`, `stochLyapunovOp_log`,
  `stoch_log_ito`, `stoch_log_ito_martingale_div_tendsto_zero`.
* Extinction theorem and proof (`main.tex:319-353`): `stochLogQuadratic_le_at_N`,
  `stoch_extinction_of_itoProcess`, `stoch_extinction`.

## Formalization Notes

* In `main.tex:329-340`, the proof display for extinction writes $\varphi(R) := (N - R)/(1 + R)$,
  omitting the plasmid-saturation factor $\epsilon$ from `\eqref{model-stoc}` (which is retained in
  `main.tex:384-387` as $\varphi(R) := (N - R)/(1 + \epsilon R)$); `stochPhi N ε R` uses
  $(N - R)/(1 + \epsilon R)$, which satisfies $\varphi(R) \in (0, N)$ for all $\epsilon \ge 0$ and
  $R \in (0, N)$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_05235

/-! ### 1. Saturation Ratio, Quadratic Generator Profile, and Logarithmic Itô Formula -/

section LogarithmicIto

private lemma prob_eq_one_of_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {p : Ω → Prop} (h : ∀ᵐ ω ∂P, p ω) :
    P {ω | p ω} = 1 := by
  have hcompl : P {ω | p ω}ᶜ = 0 := ae_iff.mp h
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
    _ = P ({ω | p ω} ∪ {ω | p ω}ᶜ) := by rw [union_compl_self]
    _ ≤ P {ω | p ω} + P {ω | p ω}ᶜ := measure_union_le _ _
    _ = P {ω | p ω} := by rw [hcompl, add_zero]

/-- Saturation-adjusted susceptible ratio $\varphi(R) := \frac{N - R}{1 + \epsilon R}$. -/
def stochPhi (N ε R : ℝ) : ℝ :=
  (N - R) / (1 + ε * R)

/-- Definitional unfolding of `stochPhi`. -/
lemma stochPhi_def (N ε : ℝ) :
    stochPhi N ε = fun R ↦ (N - R) / (1 + ε * R) := by rfl

/-- Evaluation formula for `stochPhi`. -/
@[simp, grind =]
lemma stochPhi_apply (N ε R : ℝ) :
    stochPhi N ε R = (N - R) / (1 + ε * R) := by rfl

/-- At $R = 0$, `stochPhi N ε 0 = N`. -/
lemma stochPhi_zero (N ε : ℝ) : stochPhi N ε 0 = N := by
  simp [stochPhi_apply]

/-- At $R = N$, `stochPhi N ε N = 0`. -/
lemma stochPhi_at_N (N ε : ℝ) : stochPhi N ε N = 0 := by
  simp [stochPhi_apply]

private lemma hasDerivAt_stochPhi_aux {N ε R : ℝ} (hpole : 1 + ε * R ≠ 0) :
    HasDerivAt (stochPhi N ε) (-(1 + ε * N) / (1 + ε * R) ^ 2) R := by
  have hnum : HasDerivAt (fun x : ℝ ↦ N - x) (-1) R := by
    simpa using (hasDerivAt_id R).const_sub N
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ε * x) ε R := by
    simpa using ((hasDerivAt_id R).const_mul ε).const_add 1
  rw [stochPhi_def]
  exact (hnum.div hden hpole).congr_deriv (by ring)

/-- Derivative formula $\varphi'(R) = -(1 + \epsilon N) / (1 + \epsilon R)^2$ away from the pole
$1 + \epsilon R = 0$. -/
theorem stochPhi_deriv {N ε R : ℝ} (hpole : 1 + ε * R ≠ 0) :
    deriv (stochPhi N ε) R = -(1 + ε * N) / (1 + ε * R) ^ 2 :=
  (hasDerivAt_stochPhi_aux hpole).deriv

/-- Strict negativity $\varphi'(R) < 0$ whenever $N > 0$, $\epsilon \ge 0$, and
$1 + \epsilon R \ne 0$. -/
theorem stochPhi_deriv_neg {N ε R : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hpole : 1 + ε * R ≠ 0) :
    deriv (stochPhi N ε) R < 0 := by
  rw [stochPhi_deriv hpole]
  have hnum : -(1 + ε * N) < 0 := by nlinarith
  have hden : 0 < (1 + ε * R) ^ 2 := sq_pos_of_ne_zero hpole
  exact div_neg_of_neg_of_pos hnum hden

/-- Strict antitonicity of `stochPhi N ε` on $[0, N]$ for $N > 0$ and $\epsilon \ge 0$. -/
theorem stochPhi_strictAntiOn_Icc {N ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) :
    StrictAntiOn (stochPhi N ε) (Icc 0 N) := by
  have hdiff : ∀ x ∈ Icc 0 N, DifferentiableAt ℝ (stochPhi N ε) x := fun x hx ↦
    (hasDerivAt_stochPhi_aux (by nlinarith [hx.1])).differentiableAt
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 N)
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := (interior_subset hx).1
  exact stochPhi_deriv_neg hN hε (by nlinarith)

/-- Strict antitonicity of `stochPhi N ε` on $(0, N)$ for $N > 0$ and $\epsilon \ge 0$. -/
theorem stochPhi_strictAntiOn {N ε : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) :
    StrictAntiOn (stochPhi N ε) (Ioo 0 N) :=
  (stochPhi_strictAntiOn_Icc hN hε).mono Ioo_subset_Icc_self

/-- For $\epsilon \ge 0$ and $R \in (0, N)$, `stochPhi N ε R` lies strictly in $(0, N)$. -/
theorem stochPhi_mem_Ioo {N ε R : ℝ} (hε : 0 ≤ ε) (hR : R ∈ Ioo 0 N) :
    stochPhi N ε R ∈ Ioo 0 N := by
  have hN : 0 < N := hR.1.trans hR.2
  have hanti := stochPhi_strictAntiOn_Icc hN hε
  have hlo : stochPhi N ε N < stochPhi N ε R :=
    hanti ⟨hR.1.le, hR.2.le⟩ ⟨hN.le, le_rfl⟩ hR.2
  have hhi : stochPhi N ε R < stochPhi N ε 0 :=
    hanti ⟨le_rfl, hN.le⟩ ⟨hR.1.le, hR.2.le⟩ hR.1
  rw [stochPhi_at_N] at hlo
  rw [stochPhi_zero] at hhi
  exact ⟨hlo, hhi⟩

/-- Quadratic logarithmic generator profile
$f(u) := \beta u - (\gamma + \mu) - \frac{1}{2}\sigma^2 u^2$. -/
def stochLogQuadratic (μ γ β σ u : ℝ) : ℝ :=
  β * u - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u ^ 2

/-- Definitional unfolding of `stochLogQuadratic`. -/
lemma stochLogQuadratic_def (μ γ β σ : ℝ) :
    stochLogQuadratic μ γ β σ =
      fun u ↦ β * u - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 := by rfl

/-- Evaluation formula for `stochLogQuadratic`. -/
@[simp, grind =]
lemma stochLogQuadratic_apply (μ γ β σ u : ℝ) :
    stochLogQuadratic μ γ β σ u = β * u - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u ^ 2 := by rfl

/-- Evaluation of `stochLogQuadratic` at $u = 0$. -/
lemma stochLogQuadratic_zero (μ γ β σ : ℝ) :
    stochLogQuadratic μ γ β σ 0 = -(γ + μ) := by
  simp [stochLogQuadratic_apply]

/-- Relation between `stochLogQuadratic` at $u = N$ and `stochThreshold`:
$f(N) = (\gamma + \mu)(\mathcal{K}_0^s - 1)$ whenever $\gamma + \mu \ne 0$. -/
theorem stochLogQuadratic_at_N {N μ γ β σ : ℝ} (hgm : γ + μ ≠ 0) :
    stochLogQuadratic μ γ β σ N = (γ + μ) * (stochThreshold N μ γ β σ - 1) := by
  rw [stochLogQuadratic_apply, stochThreshold_def]
  field_simp [hgm]
  ring

/-- Strict monotonicity of `stochLogQuadratic μ γ β σ` on $(-\infty, \beta / \sigma^2]$ for
$\sigma > 0$. -/
theorem stochLogQuadratic_strictMonoOn {μ γ β σ : ℝ} (hσ : 0 < σ) :
    StrictMonoOn (stochLogQuadratic μ γ β σ) (Iic (β / σ ^ 2)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hu₁' : σ ^ 2 * u₁ < β := by
    have hle : σ ^ 2 * u₂ ≤ β := (le_div_iff₀' hσ2).mp hu₂
    nlinarith
  have hu₂' : σ ^ 2 * u₂ ≤ β := (le_div_iff₀' hσ2).mp hu₂
  rw [stochLogQuadratic_apply, stochLogQuadratic_apply]
  have hdiff :
      (β * u₂ - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u₂ ^ 2) -
        (β * u₁ - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u₁ ^ 2) =
      (u₂ - u₁) * (β - (1 / 2 : ℝ) * (σ ^ 2 * u₁ + σ ^ 2 * u₂)) := by ring
  nlinarith

/-- Strict antitonicity of `stochLogQuadratic μ γ β σ` on $[\beta / \sigma^2, \infty)$ for
$\sigma > 0$. -/
theorem stochLogQuadratic_strictAntiOn {μ γ β σ : ℝ} (hσ : 0 < σ) :
    StrictAntiOn (stochLogQuadratic μ γ β σ) (Ici (β / σ ^ 2)) := by
  intro u₁ hu₁ u₂ hu₂ hlt
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hu₁' : β ≤ σ ^ 2 * u₁ := (div_le_iff₀' hσ2).mp hu₁
  have hu₂' : β < σ ^ 2 * u₂ := by nlinarith
  rw [stochLogQuadratic_apply, stochLogQuadratic_apply]
  have hdiff :
      (β * u₂ - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u₂ ^ 2) -
        (β * u₁ - (γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * u₁ ^ 2) =
      (u₂ - u₁) * (β - (1 / 2 : ℝ) * (σ ^ 2 * u₁ + σ ^ 2 * u₂)) := by ring
  nlinarith

/-- Exact representation of the stochastic Lyapunov operator on `Real.log`: for $R \ne 0$,
$(L_s \ln)(R) = f(\varphi(R))$. -/
theorem stochLyapunovOp_log {N μ γ β ε σ R : ℝ} (hR : R ≠ 0) :
    stochLyapunovOp N μ γ β ε σ Real.log R =
      stochLogQuadratic μ γ β σ (stochPhi N ε R) := by
  have hd2 : deriv (deriv Real.log) R = -(R ^ 2)⁻¹ := by
    rw [Real.deriv_log', deriv_inv]
  rw [stochLyapunovOp_apply, detLyapunovOp_apply, hd2, Real.deriv_log, amrDrift_apply,
    amrVolatility_apply, stochLogQuadratic_apply, stochPhi_apply]
  field_simp [hR]
  ring

private lemma deriv_log_mul_amrVolatility {N ε σ R : ℝ} (hR : R ≠ 0) :
    deriv Real.log R * amrVolatility N ε σ R = σ * stochPhi N ε R := by
  rw [Real.deriv_log, amrVolatility_apply, stochPhi_apply]
  field_simp [hR]

/-- Almost-sure simultaneous logarithmic Itô formula for any $(0, N)$-valued `IsItoProcess`
solution $R$ of
$\mathrm{d}R_t = b(R_t)\,\mathrm{d}t + \sigma_{\mathrm{diff}}(R_t)\,\mathrm{d}W_t$. -/
theorem stoch_log_ito {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.log (R t ω) =
        Real.log (R 0 ω) +
          (∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume) +
          hR.isFilteredPreBrownian.localItoIntegral
            (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω := by
  have hlog_c2 : ContDiffOn ℝ 2 Real.log (Ioo 0 N) :=
    (Real.contDiffOn_log.mono fun _ (hx : _ ∈ Ioo 0 N) ↦ hx.1.ne').of_le le_top
  filter_upwards [hR.comp_contDiffOn_indist isOpen_Ioo hlog_c2 hR_Ioo, hR_Ioo] with ω hito hmem t
  rw [hito t]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hs := hmem s
  have heq := stochLyapunovOp_log (N := N) (μ := μ) (γ := γ) (β := β) (ε := ε) (σ := σ) hs.1.ne'
  rw [stochLyapunovOp_apply, detLyapunovOp_apply] at heq
  linarith

/-- Strong law of large numbers for the martingale term in the logarithmic Itô decomposition: on
$(0, N)$, $|V'(R_s)\,\sigma_{\mathrm{diff}}(R_s)| = |\sigma\,\varphi(R_s)| \le |\sigma|\,N$, so the
localized Itô integral divided by $t$ converges to $0$ almost surely as $t \to \infty$. -/
theorem stoch_log_ito_martingale_div_tendsto_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    ∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦
      hR.isFilteredPreBrownian.localItoIntegral
        (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω / (t : ℝ))
      atTop (𝓝 0) := by
  have hpred_dlog : IsStronglyPredictable ℱ (fun s ω ↦ deriv Real.log (R s ω)) :=
    ((measurable_deriv Real.log).comp hR.isStronglyPredictable_X.measurable).stronglyMeasurable
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ deriv Real.log (R s ω) * amrVolatility N ε σ (R s ω)) :=
    hpred_dlog.mul hR.locallyBrownianIntegrable_diff.isStronglyPredictable
  have hbd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      |deriv Real.log (R t ω) * amrVolatility N ε σ (R t ω)| ≤ |σ| * N := by
    filter_upwards [hR_Ioo] with ω hmem t
    have ht := hmem t
    have hphi := stochPhi_mem_Ioo hε ht
    rw [deriv_log_mul_amrVolatility ht.1.ne', abs_mul, abs_of_pos hphi.1]
    exact mul_le_mul_of_nonneg_left hphi.2.le (abs_nonneg σ)
  exact hR.isFilteredPreBrownian.ae_tendsto_nnreal_localItoIntegral_div_zero_of_ae_bound
    hR.ae_continuous_W hpred (mul_nonneg (abs_nonneg σ) hN.le) hbd

/-- Pathwise integrability on $(0, t]$ of the logarithmic generator integrand along any continuous
$(0, N)$-valued trajectory. -/
theorem stochLogQuadratic_integrableOn_Ioc {N μ γ β ε σ : ℝ}
    (hε : 0 ≤ ε) {r : ℝ≥0 → ℝ} (hr_cont : Continuous r) (hr_mem : ∀ t : ℝ≥0, r t ∈ Ioo 0 N)
    (t : ℝ≥0) :
    IntegrableOn (fun s ↦ stochLogQuadratic μ γ β σ (stochPhi N ε (r s))) (Ioc 0 t) nnvolume := by
  have hphi_cont : Continuous (fun s ↦ stochPhi N ε (r s)) := by
    unfold stochPhi
    refine (continuous_const.sub hr_cont).div
      (continuous_const.add (continuous_const.mul hr_cont)) fun s ↦ ?_
    nlinarith [(hr_mem s).1]
  have hcont : Continuous (fun s ↦ stochLogQuadratic μ γ β σ (stochPhi N ε (r s))) := by
    unfold stochLogQuadratic
    exact ((continuous_const.mul hphi_cont).sub continuous_const).sub
      (continuous_const.mul (hphi_cont.pow 2))
  exact hcont.integrableOn_Ioc

end LogarithmicIto

/-! ### 2. Lamperti Coordinates and Non-Explosive Well-Posedness on $(0, N)$ -/

section LampertiWellPosedness

/-- Strict positivity of `amrVolatility N ε σ x` for $x \in (0, N)$, $\epsilon \ge 0$, and
$\sigma > 0$. -/
theorem stochVolatility_pos_on_Ioo {N ε σ x : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) (hx : x ∈ Ioo 0 N) :
    0 < amrVolatility N ε σ x := by
  rw [amrVolatility_apply]
  have hden : 0 < 1 + ε * x := by nlinarith [hx.1]
  have hNR : 0 < N - x := sub_pos.mpr hx.2
  exact mul_pos (mul_pos hσ (div_pos hx.1 hden)) hNR

/-- Derivative of `amrVolatility N ε σ` away from the rational pole $1 + \epsilon x = 0$. -/
theorem stochVolatility_hasDerivAt {N ε σ x : ℝ} (hpole : 1 + ε * x ≠ 0) :
    HasDerivAt (amrVolatility N ε σ)
      (σ * (N - 2 * x - ε * x ^ 2) / (1 + ε * x) ^ 2) x := by
  have hnum1 : HasDerivAt (fun z : ℝ ↦ z) 1 x := hasDerivAt_id x
  have hden : HasDerivAt (fun z : ℝ ↦ 1 + ε * z) ε x := by
    simpa using ((hasDerivAt_id x).const_mul ε).const_add 1
  have hquot : HasDerivAt (fun z : ℝ ↦ z / (1 + ε * z)) (1 / (1 + ε * x) ^ 2) x :=
    (hnum1.div hden hpole).congr_deriv (by ring)
  have hsub : HasDerivAt (fun z : ℝ ↦ N - z) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub N
  rw [amrVolatility_def]
  refine (((hquot.const_mul σ).mul hsub)).congr_deriv ?_
  field_simp [hpole]
  ring

/-- `ContDiffOn ℝ n` regularity of `amrVolatility N ε σ` on $(0, N)$ when $\epsilon \ge 0$. -/
theorem stochVolatility_contDiffOn {N ε σ : ℝ} (hε : 0 ≤ ε) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (amrVolatility N ε σ) (Ioo 0 N) := by
  rw [amrVolatility_def]
  refine ((contDiffOn_const.mul (contDiffOn_id.div
    (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) ?_)).mul
    (contDiffOn_const.sub contDiffOn_id))
  intro x hx
  nlinarith [hx.1]

private def lampertiAntideriv (N ε σ x : ℝ) : ℝ :=
  (Real.log x - (1 + ε * N) * Real.log (N - x)) / (σ * N)

private lemma hasDerivAt_lampertiAntideriv {N ε σ x : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx : x ∈ Ioo 0 N) :
    HasDerivAt (lampertiAntideriv N ε σ) ((amrVolatility N ε σ x)⁻¹) x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hNx_pos : 0 < N - x := sub_pos.mpr hx.2
  have hNx_ne : N - x ≠ 0 := hNx_pos.ne'
  have hpole : 1 + ε * x ≠ 0 := by nlinarith [hx.1]
  have hσN : σ * N ≠ 0 := (mul_pos hσ hN).ne'
  have hd1 : HasDerivAt Real.log (x⁻¹) x := Real.hasDerivAt_log hx_ne
  have hd2 : HasDerivAt (fun z : ℝ ↦ Real.log (N - z)) (-(N - x)⁻¹) x := by
    have hsub : HasDerivAt (fun z : ℝ ↦ N - z) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub N
    exact ((Real.hasDerivAt_log hNx_ne).comp x hsub).congr_deriv (by ring)
  have hd : HasDerivAt (lampertiAntideriv N ε σ)
      ((x⁻¹ - (1 + ε * N) * (-(N - x)⁻¹)) / (σ * N)) x := by
    unfold lampertiAntideriv
    exact (hd1.sub (hd2.const_mul (1 + ε * N))).div_const (σ * N)
  refine hd.congr_deriv ?_
  rw [amrVolatility_apply]
  field_simp [hx_ne, hNx_ne, hpole, hσN]
  ring

private lemma lampertiTransform_vol_eq {N ε σ x₀ x : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) (hx : x ∈ Ioo 0 N) :
    lampertiTransform (amrVolatility N ε σ) x₀ x =
      lampertiAntideriv N ε σ x - lampertiAntideriv N ε σ x₀ := by
  have huIcc : uIcc x₀ x ⊆ Ioo 0 N :=
    fun z hz ↦ ⟨(lt_min hx₀.1 hx.1).trans_le hz.1, hz.2.trans_lt (max_lt hx₀.2 hx.2)⟩
  have hinv_cont : ContinuousOn (fun u ↦ (amrVolatility N ε σ u)⁻¹) (Ioo 0 N) :=
    (stochVolatility_contDiffOn hε 0).continuousOn.inv₀
      fun u hu ↦ (stochVolatility_pos_on_Ioo hε hσ hu).ne'
  have hint : IntervalIntegrable (fun u ↦ (amrVolatility N ε σ u)⁻¹) volume x₀ x :=
    (hinv_cont.mono huIcc).intervalIntegrable
  rw [lampertiTransform_apply]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ hasDerivAt_lampertiAntideriv hN hε hσ (huIcc hz)) hint

/-- Left endpoint limit `lampertiTransform (amrVolatility N ε σ) x₀ x → -∞` as $x \to 0^+$. -/
theorem stochLamperti_tendsto_zero {N ε σ x₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Tendsto (lampertiTransform (amrVolatility N ε σ) x₀) (𝓝[>] 0) atBot := by
  have hIoo_mem : Ioo 0 N ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hN)
  have heq : lampertiTransform (amrVolatility N ε σ) x₀ =ᶠ[𝓝[>] (0 : ℝ)]
      fun x ↦ lampertiAntideriv N ε σ x - lampertiAntideriv N ε σ x₀ := by
    filter_upwards [hIoo_mem] with x hx
    exact lampertiTransform_vol_eq hN hε hσ hx₀ hx
  rw [tendsto_congr' heq]
  have hrest : Tendsto (fun x : ℝ ↦ -(1 + ε * N) * Real.log (N - x))
      (𝓝[>] 0) (𝓝 (-(1 + ε * N) * Real.log N)) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ -(1 + ε * N) * Real.log (N - x)) 0 := by
      refine continuousAt_const.mul ?_
      exact (Real.continuousAt_log (by linarith)).comp (continuousAt_const.sub continuousAt_id)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x : ℝ ↦ Real.log x + (-(1 + ε * N) * Real.log (N - x)))
      (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.atBot_add hrest
  have hdiv : Tendsto (fun x : ℝ ↦ lampertiAntideriv N ε σ x) (𝓝[>] 0) atBot := by
    have h1 := hnum.atBot_div_const (mul_pos hσ hN)
    refine h1.congr fun x ↦ ?_
    unfold lampertiAntideriv
    ring
  exact hdiv.atBot_add tendsto_const_nhds

/-- Right endpoint limit `lampertiTransform (amrVolatility N ε σ) x₀ x → +∞` as $x \to N^-$. -/
theorem stochLamperti_tendsto_N {N ε σ x₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Tendsto (lampertiTransform (amrVolatility N ε σ) x₀) (𝓝[<] N) atTop := by
  have hIoo_mem : Ioo 0 N ∈ 𝓝[<] N :=
    inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hN)) self_mem_nhdsWithin
  have heq : lampertiTransform (amrVolatility N ε σ) x₀ =ᶠ[𝓝[<] N]
      fun x ↦ lampertiAntideriv N ε σ x - lampertiAntideriv N ε σ x₀ := by
    filter_upwards [hIoo_mem] with x hx
    exact lampertiTransform_vol_eq hN hε hσ hx₀ hx
  rw [tendsto_congr' heq]
  have hsub : Tendsto (fun x : ℝ ↦ N - x) (𝓝[<] N) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Tendsto (fun x : ℝ ↦ N - x) (𝓝 N) (𝓝 (N - N)) :=
        (continuousAt_const.sub continuousAt_id).tendsto
      simpa only [sub_self] using hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : x < N)
      exact sub_pos.mpr hx
  have hlog_sub : Tendsto (fun x : ℝ ↦ Real.log (N - x)) (𝓝[<] N) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hsub
  have hmul : Tendsto (fun x : ℝ ↦ -(1 + ε * N) * Real.log (N - x)) (𝓝[<] N) atTop :=
    hlog_sub.const_mul_atBot_of_neg (by nlinarith)
  have hlog_x : Tendsto Real.log (𝓝[<] N) (𝓝 (Real.log N)) :=
    (Real.continuousAt_log hN.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hnum : Tendsto (fun x : ℝ ↦ Real.log x + (-(1 + ε * N) * Real.log (N - x)))
      (𝓝[<] N) atTop :=
    hlog_x.add_atTop hmul
  have hdiv : Tendsto (fun x : ℝ ↦ lampertiAntideriv N ε σ x) (𝓝[<] N) atTop := by
    have h1 := hnum.atTop_div_const (mul_pos hσ hN)
    refine h1.congr fun x ↦ ?_
    unfold lampertiAntideriv
    ring
  exact hdiv.atTop_add tendsto_const_nhds

private def reducedDriftFormula (N μ γ β ε σ x : ℝ) : ℝ :=
  β / σ - (γ + μ) * (1 + ε * x) / (σ * (N - x)) -
    (1 / 2 : ℝ) * σ * (N - 2 * x - ε * x ^ 2) / (1 + ε * x) ^ 2

private lemma reducedDriftFormula_eq_on_Ioo {N μ γ β ε σ x : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hx : x ∈ Ioo 0 N) :
    reducedDriftFormula N μ γ β ε σ x =
      amrDrift N μ γ β ε x / amrVolatility N ε σ x -
        (1 / 2 : ℝ) * deriv (amrVolatility N ε σ) x := by
  have hx_ne : x ≠ 0 := hx.1.ne'
  have hNx_ne : N - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hpole : 1 + ε * x ≠ 0 := by nlinarith [hx.1]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  rw [(stochVolatility_hasDerivAt (N := N) (ε := ε) (σ := σ) hpole).deriv, reducedDriftFormula,
    amrDrift_apply, amrVolatility_apply]
  field_simp [hx_ne, hNx_ne, hpole, hσ_ne]

private lemma contDiffOn_reducedDriftFormula {N μ γ β ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) :
    ContDiffOn ℝ 2 (reducedDriftFormula N μ γ β ε σ) (Ioo 0 N) := by
  unfold reducedDriftFormula
  have hden1 : ∀ x ∈ Ioo 0 N, σ * (N - x) ≠ 0 := fun x hx ↦
    (mul_pos hσ (sub_pos.mpr hx.2)).ne'
  have hden2 : ∀ x ∈ Ioo 0 N, (1 + ε * x) ^ 2 ≠ 0 := fun x hx ↦
    pow_ne_zero 2 (by nlinarith [hx.1])
  have ht1 : ContDiffOn ℝ 2
      (fun x : ℝ ↦ (γ + μ) * (1 + ε * x) / (σ * (N - x))) (Ioo 0 N) :=
    (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))).div
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)) hden1
  have ht2 : ContDiffOn ℝ 2
      (fun x : ℝ ↦ (1 / 2 : ℝ) * σ * (N - 2 * x - ε * x ^ 2) / (1 + ε * x) ^ 2) (Ioo 0 N) :=
    (contDiffOn_const.mul
      ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sub
        (contDiffOn_const.mul (contDiffOn_id.pow 2)))).div
      ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).pow 2) hden2
  exact (contDiffOn_const.sub ht1).sub ht2

/-- Reduced drift in Lamperti coordinates on $(0, N)$:
$\tilde{b}(y) = b(\Psi(y)) / \sigma_{\mathrm{diff}}(\Psi(y)) -
\frac{1}{2}\sigma_{\mathrm{diff}}'(\Psi(y))$, where $\Psi$ is `boundedIntervalLampertiInv 0 N
(amrVolatility N ε σ) x₀`. -/
def stochReducedDrift (N μ γ β ε σ x₀ y : ℝ) : ℝ :=
  reducedDriftFormula N μ γ β ε σ
    (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y)

/-- Definitional unfolding of `stochReducedDrift`. -/
lemma stochReducedDrift_def (N μ γ β ε σ x₀ : ℝ) :
    stochReducedDrift N μ γ β ε σ x₀ = fun y ↦
      β / σ -
        (γ + μ) * (1 + ε * boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) /
          (σ * (N - boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y)) -
        (1 / 2 : ℝ) * σ *
          (N - 2 * boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y -
            ε * (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) ^ 2) /
          (1 + ε * boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) ^ 2 := by
  rfl

/-- Evaluation formula for `stochReducedDrift`. -/
@[simp, grind =]
lemma stochReducedDrift_apply (N μ γ β ε σ x₀ y : ℝ) :
    stochReducedDrift N μ γ β ε σ x₀ y =
      β / σ -
        (γ + μ) * (1 + ε * boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) /
          (σ * (N - boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y)) -
        (1 / 2 : ℝ) * σ *
          (N - 2 * boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y -
            ε * (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) ^ 2) /
          (1 + ε * boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) ^ 2 := by
  rfl

private lemma stochReducedDrift_eq_formula (N μ γ β ε σ x₀ y : ℝ) :
    stochReducedDrift N μ γ β ε σ x₀ y =
      reducedDriftFormula N μ γ β ε σ
        (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) := rfl

/-- Global $C^2(\mathbb{R})$ regularity of `stochReducedDrift N μ γ β ε σ x₀`. -/
theorem stochReducedDrift_contDiff {N μ γ β ε σ x₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    ContDiff ℝ 2 (stochReducedDrift N μ γ β ε σ x₀) := by
  have hΨ : ContDiff ℝ 2 (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀) :=
    contDiff_boundedIntervalLampertiInv hx₀ (stochVolatility_contDiffOn hε 1)
      (fun _ hx ↦ stochVolatility_pos_on_Ioo hε hσ hx)
      (stochLamperti_tendsto_zero hN hε hσ hx₀) (stochLamperti_tendsto_N hN hε hσ hx₀)
  have hg := contDiffOn_reducedDriftFormula (N := N) (μ := μ) (γ := γ) (β := β) hε hσ
  rw [contDiff_iff_contDiffAt]
  intro y
  have hmem := boundedIntervalLampertiInv_mem_Ioo hx₀ (amrVolatility N ε σ) y
  exact (hg.contDiffAt (isOpen_Ioo.mem_nhds hmem)).comp y hΨ.contDiffAt

/-- Composition of `stochReducedDrift` with `lampertiTransform (amrVolatility N ε σ) x₀` on
$(0, N)$ recovers $b(x)/\sigma_{\mathrm{diff}}(x) - \frac{1}{2}\sigma_{\mathrm{diff}}'(x)$. -/
theorem stochReducedDrift_lamperti {N μ γ β ε σ x₀ x : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) (hx : x ∈ Ioo 0 N) :
    stochReducedDrift N μ γ β ε σ x₀ (lampertiTransform (amrVolatility N ε σ) x₀ x) =
      amrDrift N μ γ β ε x / amrVolatility N ε σ x -
        (1 / 2 : ℝ) * deriv (amrVolatility N ε σ) x := by
  rw [stochReducedDrift_eq_formula]
  rw [boundedIntervalLampertiInv_lampertiTransform hx₀
    (stochVolatility_contDiffOn hε 0).continuousOn
    (fun _ hu ↦ stochVolatility_pos_on_Ioo hε hσ hu) hx]
  exact reducedDriftFormula_eq_on_Ioo hε hσ hx

private lemma tendsto_lampertiInv_atBot {N ε σ x₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Tendsto (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀) atBot (𝓝[>] 0) := by
  let σ_d := amrVolatility N ε σ
  let Ψ := boundedIntervalLampertiInv 0 N σ_d x₀
  have hσ_cont := (stochVolatility_contDiffOn (N := N) (σ := σ) hε 0).continuousOn
  have hσ_pos : ∀ u ∈ Ioo 0 N, 0 < σ_d u := fun _ hu ↦ stochVolatility_pos_on_Ioo hε hσ hu
  have hbot := stochLamperti_tendsto_zero hN hε hσ hx₀
  have htop := stochLamperti_tendsto_N hN hε hσ hx₀
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_,
    Eventually.of_forall fun y ↦ (boundedIntervalLampertiInv_mem_Ioo hx₀ σ_d y).1⟩
  let a : ℝ := min (δ / 2) (N / 2)
  have ha : a ∈ Ioo 0 N := ⟨lt_min (half_pos hδ) (half_pos hN),
    (min_le_right _ _).trans_lt (half_lt_self hN)⟩
  filter_upwards [eventually_le_atBot (lampertiTransform σ_d x₀ a)] with y hy
  have hmem := boundedIntervalLampertiInv_mem_Ioo hx₀ σ_d y
  have hle : Ψ y ≤ a := by
    by_contra! hlt
    have hmono := strictMonoOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos ha hmem hlt
    rw [lampertiTransform_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop y] at hmono
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
  exact hle.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

private lemma tendsto_lampertiInv_atTop {N ε σ x₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Tendsto (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀) atTop (𝓝[<] N) := by
  let σ_d := amrVolatility N ε σ
  let Ψ := boundedIntervalLampertiInv 0 N σ_d x₀
  have hσ_cont := (stochVolatility_contDiffOn (N := N) (σ := σ) hε 0).continuousOn
  have hσ_pos : ∀ u ∈ Ioo 0 N, 0 < σ_d u := fun _ hu ↦ stochVolatility_pos_on_Ioo hε hσ hu
  have hbot := stochLamperti_tendsto_zero hN hε hσ hx₀
  have htop := stochLamperti_tendsto_N hN hε hσ hx₀
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_,
    Eventually.of_forall fun y ↦ (boundedIntervalLampertiInv_mem_Ioo hx₀ σ_d y).2⟩
  let c : ℝ := max (N - δ / 2) (N / 2)
  have hc : c ∈ Ioo 0 N := ⟨(half_pos hN).trans_le (le_max_right _ _),
    max_lt (by linarith) (half_lt_self hN)⟩
  filter_upwards [eventually_ge_atTop (lampertiTransform σ_d x₀ c)] with y hy
  have hmem := boundedIntervalLampertiInv_mem_Ioo hx₀ σ_d y
  have hge : c ≤ Ψ y := by
    by_contra! hlt
    have hmono := strictMonoOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos hmem hc hlt
    rw [lampertiTransform_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop y] at hmono
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hmem.2)]
  have hc' : N - δ / 2 ≤ Ψ y := (le_max_left _ _).trans hge
  linarith

/-- Limit of `stochReducedDrift` at $-\infty$:
$\tilde{b}(y) \to (\gamma + \mu)(\mathcal{K}_0^s - 1)/(\sigma N)$. -/
theorem stochReducedDrift_tendsto_atBot {N μ γ β ε σ x₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Tendsto (stochReducedDrift N μ γ β ε σ x₀) atBot
      (𝓝 ((γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N))) := by
  have hgm : γ + μ ≠ 0 := by linarith
  have hσN : σ * N ≠ 0 := (mul_pos hσ hN).ne'
  have h0_eq : reducedDriftFormula N μ γ β ε σ 0 =
      (γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N) := by
    rw [reducedDriftFormula, stochThreshold_def]
    field_simp [hgm, hσN, hσ.ne', hN.ne']
    ring
  have hcont0 : ContinuousAt (reducedDriftFormula N μ γ β ε σ) 0 := by
    unfold reducedDriftFormula
    have hd1 : ContinuousAt (fun x : ℝ ↦ (γ + μ) * (1 + ε * x) / (σ * (N - x))) 0 :=
      (continuousAt_const.mul (continuousAt_const.add
        (continuousAt_const.mul continuousAt_id))).div
        (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) (by simpa using hσN)
    have hd2 : ContinuousAt
        (fun x : ℝ ↦ (1 / 2 : ℝ) * σ * (N - 2 * x - ε * x ^ 2) / (1 + ε * x) ^ 2) 0 :=
      (continuousAt_const.mul ((continuousAt_const.sub
        (continuousAt_const.mul continuousAt_id)).sub
        (continuousAt_const.mul (continuousAt_id.pow 2)))).div
        ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2) (by norm_num)
    exact (continuousAt_const.sub hd1).sub hd2
  have hfun : stochReducedDrift N μ γ β ε σ x₀ =
      fun y ↦ reducedDriftFormula N μ γ β ε σ
        (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) :=
    funext (stochReducedDrift_eq_formula N μ γ β ε σ x₀)
  rw [hfun, ← h0_eq]
  exact (hcont0.tendsto.mono_left nhdsWithin_le_nhds).comp
    (tendsto_lampertiInv_atBot hN hε hσ hx₀)

/-- Limit of `stochReducedDrift` at $+\infty$: $\tilde{b}(y) \to -\infty$. -/
theorem stochReducedDrift_tendsto_atTop {N μ γ β ε σ x₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    Tendsto (stochReducedDrift N μ γ β ε σ x₀) atTop atBot := by
  have hgm : 0 < γ + μ := by linarith
  have hpole : Tendsto (fun x : ℝ ↦ -(γ + μ) * (1 + ε * x) / (σ * (N - x))) (𝓝[<] N) atBot := by
    have hsub_pos : Tendsto (fun x : ℝ ↦ σ * (N - x)) (𝓝[<] N) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Tendsto (fun x : ℝ ↦ σ * (N - x)) (𝓝 N) (𝓝 (σ * (N - N))) :=
          continuous_const.mul (continuous_const.sub continuous_id) |>.tendsto N
        simpa using hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : x < N)
        exact mul_pos hσ (sub_pos.mpr hx)
    have hinv_top : Tendsto (fun x : ℝ ↦ (σ * (N - x))⁻¹) (𝓝[<] N) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsub_pos
    have hnum_neg : Tendsto (fun x : ℝ ↦ -(γ + μ) * (1 + ε * x)) (𝓝[<] N)
        (𝓝 (-(γ + μ) * (1 + ε * N))) :=
      ((continuous_const.mul (continuous_const.add
        (continuous_const.mul continuous_id))).tendsto N).mono_left nhdsWithin_le_nhds
    have hneg_val : -(γ + μ) * (1 + ε * N) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by positivity)
    exact (hnum_neg.neg_mul_atTop hneg_val hinv_top).congr fun x ↦ (div_eq_mul_inv _ _).symm
  have hrest_fin : Tendsto
      (fun x : ℝ ↦ β / σ - (1 / 2 : ℝ) * σ * (N - 2 * x - ε * x ^ 2) / (1 + ε * x) ^ 2)
      (𝓝[<] N)
      (𝓝 (β / σ - (1 / 2 : ℝ) * σ * (N - 2 * N - ε * N ^ 2) / (1 + ε * N) ^ 2)) := by
    have hden : (1 + ε * N) ^ 2 ≠ 0 := pow_ne_zero 2 (by positivity)
    have hc : ContinuousAt
        (fun x : ℝ ↦ β / σ - (1 / 2 : ℝ) * σ * (N - 2 * x - ε * x ^ 2) / (1 + ε * x) ^ 2) N :=
      continuousAt_const.sub <|
        (continuousAt_const.mul ((continuousAt_const.sub
          (continuousAt_const.mul continuousAt_id)).sub
          (continuousAt_const.mul (continuousAt_id.pow 2)))).div
          ((continuousAt_const.add (continuousAt_const.mul continuousAt_id)).pow 2) hden
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hform : Tendsto (reducedDriftFormula N μ γ β ε σ) (𝓝[<] N) atBot := by
    refine (hrest_fin.add_atBot hpole).congr fun x ↦ ?_
    unfold reducedDriftFormula
    ring
  have hfun : stochReducedDrift N μ γ β ε σ x₀ =
      fun y ↦ reducedDriftFormula N μ γ β ε σ
        (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) x₀ y) :=
    funext (stochReducedDrift_eq_formula N μ γ β ε σ x₀)
  rw [hfun]
  exact hform.comp (tendsto_lampertiInv_atTop hN hε hσ hx₀)

/-- Global existence of a $(0, N)$-valued Brownian `IsItoProcess` solution of the stochastic AMR
equation starting at $x_0 \in (0, N)$ under standard Lean axioms. -/
theorem stoch_existsSDESolutionOn_Ioo {N μ γ β ε σ x₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hx₀ : x₀ ∈ Ioo 0 N) :
    ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ioo 0 N) x₀ := by
  let b_t := stochReducedDrift N μ γ β ε σ x₀
  have hb_c2 : ContDiff ℝ 2 b_t := stochReducedDrift_contDiff hN hε hσ hx₀
  have hb_cont : Continuous b_t := hb_c2.continuous
  have hb_lip : LocallyLipschitz b_t := (hb_c2.of_le one_le_two).locallyLipschitz
  let L₀ : ℝ := (γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N)
  have hbot_bt : Tendsto b_t atBot (𝓝 L₀) :=
    stochReducedDrift_tendsto_atBot hN hμ hγ hε hσ hx₀
  have htop_bt : Tendsto b_t atTop atBot :=
    stochReducedDrift_tendsto_atTop hN hμ hγ hε hσ hx₀
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot_bt.eventually (Ioo_mem_nhds (sub_one_lt L₀)
    (lt_add_one L₀)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htop_bt.eventually_le_atBot 0)
  have h_hi : ∃ C_hi : ℝ, ∀ y : ℝ, b_t y ≤ C_hi := by
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc A (max A B))).exists_bound_of_continuousOn
      hb_cont.continuousOn
    refine ⟨max (L₀ + 1) (max M 0), fun y ↦ ?_⟩
    by_cases hyA : y ≤ A
    · exact (hA y hyA).2.le.trans (le_max_left _ _)
    · by_cases hyB : B ≤ y
      · exact (hB y hyB).trans ((le_max_right M 0).trans (le_max_right _ _))
      · have hmem : y ∈ Icc A (max A B) :=
          ⟨le_of_not_ge hyA, (le_of_not_ge hyB).trans (le_max_right A B)⟩
        exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM y hmem).trans
          ((le_max_left M 0).trans (le_max_right _ _)))
  have h_lo : ∀ B₀ : ℝ, ∃ C_lo : ℝ, ∀ y : ℝ, y ≤ B₀ → C_lo ≤ b_t y := fun B₀ ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc A (max A B₀))).exists_bound_of_continuousOn
      hb_cont.continuousOn
    refine ⟨min (L₀ - 1) (-max M 0), fun y hy ↦ ?_⟩
    by_cases hyA : y ≤ A
    · exact (min_le_left _ _).trans (hA y hyA).1.le
    · have hmem : y ∈ Icc A (max A B₀) := ⟨le_of_not_ge hyA, hy.trans (le_max_right A B₀)⟩
      have habs : |b_t y| ≤ max M 0 :=
        (Real.norm_eq_abs _ ▸ hM y hmem).trans (le_max_left M 0)
      exact (min_le_right _ _).trans (neg_le_of_abs_le habs)
  let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  obtain ⟨X, hX_mem, hX0, _, hX_ito⟩ :=
    exists_boundedInterval_itoProcess_of_bddAbove_bddBelow_Iic hW continuous_gluedWienerProcess
      hx₀ (stochVolatility_contDiffOn hε 1) (fun _ hx ↦ stochVolatility_pos_on_Ioo hε hσ hx)
      (stochLamperti_tendsto_zero hN hε hσ hx₀) (stochLamperti_tendsto_N hN hε hσ hx₀)
      hb_lip h_hi h_lo (fun _ hx ↦ stochReducedDrift_lamperti hε hσ hx₀ hx)
  rw [existsSDESolutionOn_def]
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, Filtration.natural gluedWienerProcess hm,
    stdWienerInfinitePi, inferInstance, gluedWienerProcess, X, hX_mem, hX0, hX_ito⟩

end LampertiWellPosedness

/-! ### 3. Subthreshold Stochastic Extinction -/

section Extinction

/-- Under $\sigma > 0$, $\sigma^2 N \le \beta$, and $\epsilon \ge 0$, `stochLogQuadratic` along
`stochPhi N ε R` for $R \in (0, N)$ is bounded above by its endpoint value at $N$. -/
theorem stochLogQuadratic_le_at_N {N μ γ β ε σ R : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hβσ : σ ^ 2 * N ≤ β) (hR : R ∈ Ioo 0 N) :
    stochLogQuadratic μ γ β σ (stochPhi N ε R) ≤ stochLogQuadratic μ γ β σ N := by
  have hphi : stochPhi N ε R ∈ Ioo 0 N := stochPhi_mem_Ioo hε hR
  have hN_le : N ≤ β / σ ^ 2 := (le_div_iff₀' (sq_pos_of_pos hσ)).mpr hβσ
  exact (stochLogQuadratic_strictMonoOn hσ (hphi.2.le.trans hN_le) hN_le hphi.2).le

private lemma stochLogQuadratic_lower_bound {N μ γ β ε σ R : ℝ}
    (hβ : 0 ≤ β) (hε : 0 ≤ ε) (hR : R ∈ Ioo 0 N) :
    -(γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 ≤
      stochLogQuadratic μ γ β σ (stochPhi N ε R) := by
  have hphi : stochPhi N ε R ∈ Ioo 0 N := stochPhi_mem_Ioo hε hR
  have hsq : (stochPhi N ε R) ^ 2 ≤ N ^ 2 :=
    pow_le_pow_left₀ hphi.1.le hphi.2.le 2
  have h1 : (1 / 2 : ℝ) * σ ^ 2 * (stochPhi N ε R) ^ 2 ≤ (1 / 2 : ℝ) * σ ^ 2 * N ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  have h2 : 0 ≤ β * stochPhi N ε R := mul_nonneg hβ hphi.1.le
  rw [stochLogQuadratic_apply]
  linarith

/-- Subthreshold almost-sure extinction along any $(0, N)$-valued `IsItoProcess` solution of the
stochastic AMR equation when $\mathcal{K}_0^s < 1$ and $\sigma^2 N \le \beta$: the asymptotic
logarithmic growth rate is bounded above by $(\gamma + \mu)(\mathcal{K}_0^s - 1) < 0$ almost
surely, $R_t \to 0$ almost surely, and $\mathbb{P}(\lim_{t \to \infty} R_t = 0) = 1$. -/
theorem stoch_extinction_of_itoProcess
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W R : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : stochThreshold N μ γ β σ < 1) (hβσ : σ ^ 2 * N ≤ β)
    (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
      (fun t ω ↦ amrVolatility N ε σ (R t ω)))
    (hR_Ioo : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) :
    (∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 ↦ Real.log (R t ω) / (t : ℝ)) atTop ≤
      (γ + μ) * (stochThreshold N μ γ β σ - 1)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0)) ∧
    P {ω | Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0)} = 1 := by
  have : IsProbabilityMeasure P := (hR.isFilteredPreBrownian.hasLaw_eval 0).isProbabilityMeasure
  have hgm : 0 < γ + μ := by linarith
  have hβ : 0 < β := lt_of_lt_of_le (mul_pos (sq_pos_of_pos hσ) hN) hβσ
  let rate : ℝ := (γ + μ) * (stochThreshold N μ γ β σ - 1)
  have hrate_neg : rate < 0 := mul_neg_of_pos_of_neg hgm (sub_neg.mpr hK)
  have hrate_eq : stochLogQuadratic μ γ β σ N = rate :=
    stochLogQuadratic_at_N hgm.ne'
  have hboth : ∀ᵐ ω ∂P,
      Filter.limsup (fun t : ℝ≥0 ↦ Real.log (R t ω) / (t : ℝ)) atTop ≤ rate ∧
      Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0) := by
    filter_upwards [stoch_log_ito hR hR_Ioo,
      stoch_log_ito_martingale_div_tendsto_zero hN hε hR hR_Ioo,
      hR.ae_continuous_X, hR_Ioo] with ω hito hm_lim hcR hmem
    let M : ℝ≥0 → ℝ := fun t ↦ hR.isFilteredPreBrownian.localItoIntegral
      (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω
    let c_lo : ℝ := -(γ + μ) - (1 / 2 : ℝ) * σ ^ 2 * N ^ 2
    have hlog0_div : Tendsto (fun t : ℝ≥0 ↦ Real.log (R 0 ω) / (t : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    have hsum_zero : Tendsto (fun t : ℝ≥0 ↦ Real.log (R 0 ω) / (t : ℝ) + M t / (t : ℝ))
        atTop (𝓝 0) := by
      simpa only [add_zero] using hlog0_div.add hm_lim
    have hdiv_bounds : ∀ t : ℝ≥0, (0 : ℝ≥0) < t →
        Real.log (R 0 ω) / (t : ℝ) + c_lo + M t / (t : ℝ) ≤ Real.log (R t ω) / (t : ℝ) ∧
        Real.log (R t ω) / (t : ℝ) ≤ Real.log (R 0 ω) / (t : ℝ) + rate + M t / (t : ℝ) := by
      intro t ht
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
      have hfin : nnvolume (Ioc 0 t) ≠ ∞ := by simp [nnvolume_Ioc]
      have hint := stochLogQuadratic_integrableOn_Ioc (μ := μ) (γ := γ) (β := β) (σ := σ)
        hε hcR hmem t
      have hupp : ∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume ≤
          rate * (t : ℝ) := by
        calc ∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume
            ≤ ∫ _ in Ioc 0 t, rate ∂nnvolume :=
              setIntegral_mono_on hint (integrableOn_const (hs := hfin)) measurableSet_Ioc
                fun s _ ↦ hrate_eq ▸ stochLogQuadratic_le_at_N hε hσ hβσ (hmem s)
          _ = rate * (t : ℝ) := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
      have hlow : c_lo * (t : ℝ) ≤
          ∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume := by
        calc c_lo * (t : ℝ)
            = ∫ _ in Ioc 0 t, c_lo ∂nnvolume := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
                ENNReal.coe_toReal, mul_comm]
          _ ≤ ∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume :=
              setIntegral_mono_on (integrableOn_const (hs := hfin)) hint measurableSet_Ioc
                fun s _ ↦ stochLogQuadratic_lower_bound hβ.le hε (hmem s)
      have heq_t := hito t
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ ht_pos]
        have h1 : (Real.log (R 0 ω) / (t : ℝ) + c_lo + M t / (t : ℝ)) * (t : ℝ) =
            Real.log (R 0 ω) + c_lo * (t : ℝ) + M t := by field_simp [ht_pos.ne']
        linarith
      · rw [div_le_iff₀ ht_pos]
        have h1 : (Real.log (R 0 ω) / (t : ℝ) + rate + M t / (t : ℝ)) * (t : ℝ) =
            Real.log (R 0 ω) + rate * (t : ℝ) + M t := by field_simp [ht_pos.ne']
        linarith
    have hcobdd : IsCoboundedUnder (· ≤ ·) atTop (fun t : ℝ≥0 ↦ Real.log (R t ω) / (t : ℝ)) := by
      refine isCoboundedUnder_le_of_eventually_le atTop (x := c_lo - 1) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0),
        hsum_zero.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0))] with t ht hgt
      have hb := (hdiv_bounds t ht).1
      have hgt' : -1 < Real.log (R 0 ω) / (t : ℝ) + M t / (t : ℝ) := hgt
      linarith
    have hlimsup : Filter.limsup (fun t : ℝ≥0 ↦ Real.log (R t ω) / (t : ℝ)) atTop ≤ rate := by
      refine le_of_forall_pos_le_add fun η hη ↦ Filter.limsup_le_of_le hcobdd ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0),
        hsum_zero.eventually (Iio_mem_nhds hη)] with t ht hlt
      have hb := (hdiv_bounds t ht).2
      have hlt' : Real.log (R 0 ω) / (t : ℝ) + M t / (t : ℝ) < η := hlt
      linarith
    have htend0 : Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0) := by
      have hhalf_pos : 0 < -rate / 2 := by linarith
      have hexp0 : Tendsto (fun t : ℝ≥0 ↦ Real.exp ((rate / 2) * (t : ℝ))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop_of_neg (by linarith))
      refine squeeze_zero' (Eventually.of_forall fun t ↦ (hmem t).1.le) ?_ hexp0
      filter_upwards [eventually_gt_atTop (0 : ℝ≥0),
        hsum_zero.eventually (Iio_mem_nhds hhalf_pos)] with t ht hlt
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr ht
      have hb := (hdiv_bounds t ht).2
      have hlt' : Real.log (R 0 ω) / (t : ℝ) + M t / (t : ℝ) < -rate / 2 := hlt
      have hdiv_le : Real.log (R t ω) / (t : ℝ) ≤ rate / 2 := by linarith
      have hlog_le : Real.log (R t ω) ≤ (rate / 2) * (t : ℝ) :=
        (div_le_iff₀ ht_pos).mp hdiv_le
      simpa only [Real.exp_log (hmem t).1] using Real.exp_le_exp.mpr hlog_le
    exact ⟨hlimsup, htend0⟩
  exact ⟨hboth.mono fun _ h ↦ h.1, hboth.mono fun _ h ↦ h.2,
    prob_eq_one_of_ae (hboth.mono fun _ h ↦ h.2)⟩

/-- Subthreshold stochastic extinction for $R_0 \in (0, N)$ when $\mathcal{K}_0^s < 1$ and
$\sigma^2 N \le \beta$: a global $(0, N)$-valued Brownian Itô solution starting at $R_0$ exists,
and every $(0, N)$-valued `IsItoProcess` solution starting almost surely at $R_0$ satisfies the
pathwise logarithmic supermartingale bound anchored at $\ln R_0$,
$\limsup_{t \to \infty} \frac{1}{t}\ln R_t \le (\gamma + \mu)(\mathcal{K}_0^s - 1) < 0$ almost
surely, and $\mathbb{P}(\lim_{t \to \infty} R_t = 0) = 1$. -/
theorem stoch_extinction.{u} {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : stochThreshold N μ γ β σ < 1) (hβσ : σ ^ 2 * N ≤ β) (hR₀ : R₀ ∈ Ioo 0 N) :
    ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ioo 0 N) R₀ ∧
    ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {W R : ℝ≥0 → Ω → ℝ}
      (hR : IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
        (fun t ω ↦ amrVolatility N ε σ (R t ω))),
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω ∈ Ioo 0 N) →
      (∀ᵐ ω ∂P, R 0 ω = R₀) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        Real.log (R t ω) ≤
          Real.log R₀ + (γ + μ) * (stochThreshold N μ γ β σ - 1) * (t : ℝ) +
            hR.isFilteredPreBrownian.localItoIntegral
              (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω) ∧
      (∀ᵐ ω ∂P, Filter.limsup (fun t : ℝ≥0 ↦ Real.log (R t ω) / (t : ℝ)) atTop ≤
        (γ + μ) * (stochThreshold N μ γ β σ - 1)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0)) ∧
      P {ω | Tendsto (fun t : ℝ≥0 ↦ R t ω) atTop (𝓝 0)} = 1 := by
  refine ⟨stoch_existsSDESolutionOn_Ioo hN hμ hγ hε hσ hR₀,
    fun {Ω mΩ ℱ P W R} hR hR_Ioo hR0 ↦ ?_⟩
  have hgm : 0 < γ + μ := by linarith
  have hrate_eq : stochLogQuadratic μ γ β σ N = (γ + μ) * (stochThreshold N μ γ β σ - 1) :=
    stochLogQuadratic_at_N hgm.ne'
  have hlog_le : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      Real.log (R t ω) ≤
        Real.log R₀ + (γ + μ) * (stochThreshold N μ γ β σ - 1) * (t : ℝ) +
          hR.isFilteredPreBrownian.localItoIntegral
            (fun s ω' ↦ deriv Real.log (R s ω') * amrVolatility N ε σ (R s ω')) t ω := by
    filter_upwards [stoch_log_ito hR hR_Ioo, hR.ae_continuous_X, hR_Ioo, hR0]
      with ω hito hcR hmem h0 t
    have hfin : nnvolume (Ioc 0 t) ≠ ∞ := by simp [nnvolume_Ioc]
    have hint := stochLogQuadratic_integrableOn_Ioc (μ := μ) (γ := γ) (β := β) (σ := σ)
      hε hcR hmem t
    have hupp : ∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume ≤
        (γ + μ) * (stochThreshold N μ γ β σ - 1) * (t : ℝ) := by
      calc ∫ s in Ioc 0 t, stochLogQuadratic μ γ β σ (stochPhi N ε (R s ω)) ∂nnvolume
          ≤ ∫ _ in Ioc 0 t, (γ + μ) * (stochThreshold N μ γ β σ - 1) ∂nnvolume :=
            setIntegral_mono_on hint (integrableOn_const (hs := hfin)) measurableSet_Ioc
              fun s _ ↦ hrate_eq ▸ stochLogQuadratic_le_at_N hε hσ hβσ (hmem s)
        _ = (γ + μ) * (stochThreshold N μ γ β σ - 1) * (t : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Ioc, tsub_zero,
              ENNReal.coe_toReal, mul_comm]
    have heq := hito t
    rw [h0] at heq
    linarith
  exact ⟨hlog_le, stoch_extinction_of_itoProcess hN hμ hγ hε hσ hK hβσ hR hR_Ioo⟩

end Extinction

end Papers.arxiv_2411_05235

end
