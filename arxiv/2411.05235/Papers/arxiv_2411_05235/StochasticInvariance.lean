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

public import Papers.arxiv_2411_05235.Model
public import PaperLib.Probability.Diffusion.LocalAdditiveSDE

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.ItoIntegral.MartingaleStrongLaw
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Stochastic AMR Model: Lamperti Diffeomorphism, `(0, N)` Invariance, and Asymptotic Stability

Formalizes global well-posedness, `(0, N)`-invariance, boundary dichotomy on `[0, N)`, and
asymptotic stability in probability of `R = 0` for the stochastic AMR model `\eqref{model-stoc}` of
Builes, Romero-Leiton, and Valencia (`arXiv:2411.05235v1`, Section 3.3, Theorems 3.5 and 3.6):

* **Closed-form Lamperti diffeomorphism and reduced drift on `(0, N)`**: `amrLamperti`,
  `lampertiTransform_amrVolatility_eq`, `amrReducedDriftOnIoo`, and `amrReducedDrift`, with global
  $C^2(\mathbb{R})$ regularity, non-explosion bounds, and boundary limits at $\pm\infty$.
* **Global existence, `(0, N)`-invariance, and pathwise uniqueness (Theorem 3.5,
  `main.tex:289-296`)**: `stoch_invariance_on_driver`, `existsSDESolutionOn_amr_Ioo`,
  `existsSDESolutionOn_amr_Ico`, `stoch_pathwise_uniqueness_Ioo`, `stoch_eq_zero_of_zero`,
  `stoch_mem_Ioo_of_mem_Ico`, and `stoch_invariance`.
* **Asymptotic stability in probability of `R = 0` when $\mathcal{K}_0^s < 1$ (Theorem 3.6,
  `main.tex:304-311`)**: `stoch_stable_in_prob` and `stoch_asymptotic_stability`.

## Source correspondence & errata

`main.tex` (`arXiv:2411.05235v1`), `\eqref{model-stoc}`
(`main.tex:105-109, 277`), Theorem 3.5 (`main.tex:289-296`), and Theorem 3.6 (`main.tex:304-311`).
Source discrepancies in Theorems 3.5 and 3.6: None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2411_05235

/-! ### 1. Volatility Regularity, Closed-Form Lamperti Transform, and Reduced Drift -/

section LampertiAndReducedDrift

/-- Strict positivity of `amrVolatility N ε σ R` on `Ioo 0 N` when `0 ≤ ε` and `0 < σ`. -/
theorem amrVolatility_pos {N ε σ R : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ) (hR : R ∈ Ioo 0 N) :
    0 < amrVolatility N ε σ R := by
  obtain ⟨hR0, hRN⟩ := hR
  have hNR : 0 < N - R := sub_pos.mpr hRN
  rw [amrVolatility_apply]; positivity

/-- Smoothness of `amrVolatility N ε σ` on the open half-line `{x : ℝ | -1 < ε * x}`. -/
theorem contDiffOn_amrVolatility_pole (N ε σ : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (amrVolatility N ε σ) {x : ℝ | -1 < ε * x} := by
  rw [amrVolatility_def]
  have hden : ∀ x ∈ {x : ℝ | -1 < ε * x}, 1 + ε * x ≠ 0 := fun x hx ↦ by
    rw [mem_ofPred_eq] at hx; linarith
  have hquot : ContDiffOn ℝ n (fun R : ℝ ↦ R / (1 + ε * R)) {x : ℝ | -1 < ε * x} :=
    contDiffOn_id.div (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)) hden
  exact (contDiffOn_const.mul hquot).mul (contDiffOn_const.sub contDiffOn_id)

/-- Smoothness (`ContDiffOn ℝ n` for all `n`) of `amrVolatility N ε σ` on `Ioo 0 N` when `0 ≤ ε`. -/
theorem contDiffOn_amrVolatility {N ε σ : ℝ} (hε : 0 ≤ ε) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (amrVolatility N ε σ) (Ioo 0 N) :=
  (contDiffOn_amrVolatility_pole N ε σ n).mono fun _ hx ↦ by rw [mem_ofPred_eq]; nlinarith [hx.1]

/-- Derivative of `amrVolatility N ε σ` away from the rational pole `1 + ε * R = 0`. -/
theorem hasDerivAt_amrVolatility {N ε σ R : ℝ} (hpole : 1 + ε * R ≠ 0) :
    HasDerivAt (amrVolatility N ε σ) (σ * (N - 2 * R - ε * R ^ 2) / (1 + ε * R) ^ 2) R := by
  rw [amrVolatility_def]
  have hden : HasDerivAt (fun x : ℝ ↦ 1 + ε * x) ε R := by
    simpa using ((hasDerivAt_id' R).const_mul ε).const_add 1
  have hquot : HasDerivAt (fun x : ℝ ↦ x / (1 + ε * x)) (1 / (1 + ε * R) ^ 2) R :=
    ((hasDerivAt_id' R).div hden hpole).congr_deriv (by ring)
  have hsub : HasDerivAt (fun x : ℝ ↦ N - x) (-1) R := by simpa using (hasDerivAt_id' R).const_sub N
  exact ((hquot.const_mul σ).mul hsub).congr_deriv (by field_simp [hpole]; ring)

/-- Pointwise derivative formula for `amrVolatility N ε σ` on `Ioo 0 N`. -/
theorem deriv_amrVolatility {N ε σ R : ℝ} (hε : 0 ≤ ε) (hR : R ∈ Ioo 0 N) :
    deriv (amrVolatility N ε σ) R = σ * (N - 2 * R - ε * R ^ 2) / (1 + ε * R) ^ 2 :=
  (hasDerivAt_amrVolatility (by nlinarith [hR.1])).deriv

/-- Closed-form globally Borel-measurable Lamperti coordinate map on `(0, N)`:
$$\Lambda(R) = \frac{1}{\sigma N}\left(\ln\frac{R}{R_0}
  - (1 + \epsilon N)\ln\frac{N - R}{N - R_0}\right).$$ -/
def amrLamperti (N ε σ R₀ R : ℝ) : ℝ :=
  (1 / (σ * N)) * (Real.log (R / R₀) - (1 + ε * N) * Real.log ((N - R) / (N - R₀)))

/-- Definitional unfolding of `amrLamperti`. -/
lemma amrLamperti_def (N ε σ R₀ : ℝ) :
    amrLamperti N ε σ R₀ = fun R ↦
      (1 / (σ * N)) * (Real.log (R / R₀) - (1 + ε * N) * Real.log ((N - R) / (N - R₀))) := by rfl

/-- Evaluation formula for `amrLamperti`. -/
@[simp, grind =]
lemma amrLamperti_apply (N ε σ R₀ R : ℝ) :
    amrLamperti N ε σ R₀ R =
      (1 / (σ * N)) * (Real.log (R / R₀) - (1 + ε * N) * Real.log ((N - R) / (N - R₀))) := by rfl

/-- At the basepoint `R₀ ∈ Ioo 0 N`, `amrLamperti N ε σ R₀ R₀ = 0`. -/
lemma amrLamperti_self {N ε σ R₀ : ℝ} (hR₀ : R₀ ∈ Ioo 0 N) :
    amrLamperti N ε σ R₀ R₀ = 0 := by
  simp [amrLamperti_apply, div_self hR₀.1.ne', div_self (sub_pos.mpr hR₀.2).ne']

/-- Global Borel measurability of `amrLamperti N ε σ R₀` on `ℝ`. -/
theorem measurable_amrLamperti (N ε σ R₀ : ℝ) : Measurable (amrLamperti N ε σ R₀) := by
  rw [amrLamperti_def]; fun_prop

/-- Smoothness (`ContDiffOn ℝ n` for all `n`) of `amrLamperti N ε σ R₀` on `Ioo 0 N`. -/
theorem contDiffOn_amrLamperti {N ε σ R₀ : ℝ} (hR₀ : R₀ ∈ Ioo 0 N) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (amrLamperti N ε σ R₀) (Ioo 0 N) := by
  rw [amrLamperti_def]
  have hlog1 : ContDiffOn ℝ n (fun R : ℝ ↦ Real.log (R / R₀)) (Ioo 0 N) :=
    (contDiffOn_id.div_const R₀).log fun _ hR ↦ (div_pos hR.1 hR₀.1).ne'
  have hlog2 : ContDiffOn ℝ n (fun R : ℝ ↦ Real.log ((N - R) / (N - R₀))) (Ioo 0 N) :=
    ((contDiffOn_const.sub contDiffOn_id).div_const (N - R₀)).log fun _ hR ↦
      (div_pos (sub_pos.mpr hR.2) (sub_pos.mpr hR₀.2)).ne'
  exact contDiffOn_const.mul (hlog1.sub (contDiffOn_const.mul hlog2))

/-- Partial-fraction decomposition of `(amrVolatility N ε σ R)⁻¹` on `Ioo 0 N`. -/
theorem inv_amrVolatility_eq {N ε σ R : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR : R ∈ Ioo 0 N) :
    (amrVolatility N ε σ R)⁻¹ = (1 / (σ * N)) * (1 / R + (1 + ε * N) / (N - R)) := by
  have hpole : 1 + ε * R ≠ 0 := by nlinarith [hR.1]
  rw [amrVolatility_apply]
  field_simp [hR.1.ne', (sub_pos.mpr hR.2).ne', hpole, hσ.ne', hN.ne']; ring

/-- Pointwise derivative `(amrVolatility N ε σ R)⁻¹` of `amrLamperti N ε σ R₀` on `Ioo 0 N`. -/
theorem hasDerivAt_amrLamperti {N ε σ R₀ R : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₀ : R₀ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    HasDerivAt (amrLamperti N ε σ R₀) ((amrVolatility N ε σ R)⁻¹) R := by
  have hR₀0 := hR₀.1.ne'; have hNR₀ := (sub_pos.mpr hR₀.2).ne'
  have hR0 := hR.1.ne'; have hNR := (sub_pos.mpr hR.2).ne'
  have hd1 : HasDerivAt (fun x : ℝ ↦ Real.log (x / R₀)) (1 / R) R := by
    have hq : HasDerivAt (fun x : ℝ ↦ x / R₀) (1 / R₀) R := by
      simpa [one_div] using (hasDerivAt_id R).div_const R₀
    exact (hq.log (div_ne_zero hR0 hR₀0)).congr_deriv (by field_simp [hR0, hR₀0])
  have hd2 : HasDerivAt (fun x : ℝ ↦ Real.log ((N - x) / (N - R₀))) (-(1 / (N - R))) R := by
    have hq : HasDerivAt (fun x : ℝ ↦ (N - x) / (N - R₀)) (-1 / (N - R₀)) R :=
      (((hasDerivAt_id R).const_sub N).div_const (N - R₀)).congr_deriv (by ring)
    exact (hq.log (div_ne_zero hNR hNR₀)).congr_deriv (by field_simp [hNR, hNR₀])
  rw [amrLamperti_def, inv_amrVolatility_eq hN hε hσ hR]
  exact ((hd1.sub (hd2.const_mul (1 + ε * N))).const_mul (1 / (σ * N))).congr_deriv (by ring)

/-- Coincidence of `ProbabilityTheory.lampertiTransform (amrVolatility N ε σ) R₀` with the closed
form `amrLamperti N ε σ R₀` throughout `Ioo 0 N`. -/
theorem lampertiTransform_amrVolatility_eq {N ε σ R₀ R : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    lampertiTransform (amrVolatility N ε σ) R₀ R = amrLamperti N ε σ R₀ R := by
  rw [lampertiTransform_apply]
  have hsub : uIcc R₀ R ⊆ Ioo 0 N := Icc_subset_Ioo (lt_min hR₀.1 hR.1) (max_lt hR₀.2 hR.2)
  have hcont : ContinuousOn (fun u ↦ (amrVolatility N ε σ u)⁻¹) (uIcc R₀ R) :=
    ((contDiffOn_amrVolatility hε 1).continuousOn.inv₀
      fun _ hu ↦ (amrVolatility_pos hε hσ hu).ne').mono hsub
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun _ hu ↦ hasDerivAt_amrLamperti hN hε hσ hR₀ (hsub hu)) hcont.intervalIntegrable,
    amrLamperti_self hR₀, sub_zero]

/-- Strict monotonicity of `amrLamperti N ε σ R₀` on `Ioo 0 N`. -/
theorem strictMonoOn_amrLamperti {N ε σ R₀ : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₀ : R₀ ∈ Ioo 0 N) : StrictMonoOn (amrLamperti N ε σ R₀) (Ioo 0 N) := fun _ hx _ hy hxy ↦ by
  rw [← lampertiTransform_amrVolatility_eq hN hε hσ hR₀ hx,
    ← lampertiTransform_amrVolatility_eq hN hε hσ hR₀ hy]
  exact strictMonoOn_lampertiTransform_Ioo hR₀ (contDiffOn_amrVolatility hε 1).continuousOn
    (fun _ hu ↦ amrVolatility_pos hε hσ hu) hx hy hxy

/-- Left-endpoint divergence `amrLamperti N ε σ R₀ R → -∞` as `R → 0⁺`. -/
theorem tendsto_amrLamperti_nhdsGT_zero {N σ R₀ : ℝ} (ε : ℝ) (hN : 0 < N)
    (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (amrLamperti N ε σ R₀) (𝓝[>] 0) atBot := by
  have hc0 : ContinuousAt (fun R : ℝ ↦ R / R₀) 0 := (continuous_id.div_const R₀).continuousAt
  have hq1 : Tendsto (fun R : ℝ ↦ R / R₀) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hR : 0 < _) ↦ div_pos hR hR₀.1⟩
  have hpos : (N - (0 : ℝ)) / (N - R₀) ≠ 0 := by
    rw [sub_zero]; exact (div_pos hN (sub_pos.mpr hR₀.2)).ne'
  have hcont2 : ContinuousAt (fun R : ℝ ↦ -((1 + ε * N) * Real.log ((N - R) / (N - R₀)))) 0 :=
    ((((continuous_const.sub continuous_id).div_const (N - R₀)).continuousAt.log hpos).const_mul
      (1 + ε * N)).neg
  have hsum : Tendsto (fun R : ℝ ↦ Real.log (R / R₀) - (1 + ε * N) * Real.log ((N - R) / (N - R₀)))
      (𝓝[>] 0) atBot := by
    simpa [sub_eq_add_neg] using (Real.tendsto_log_nhdsGT_zero.comp hq1).atBot_add
      (hcont2.tendsto.mono_left nhdsWithin_le_nhds)
  rw [amrLamperti_def]; exact hsum.const_mul_atBot (by positivity)

/-- Right-endpoint divergence `amrLamperti N ε σ R₀ R → +∞` as `R → N⁻`. -/
theorem tendsto_amrLamperti_nhdsLT_N {N ε σ R₀ : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (amrLamperti N ε σ R₀) (𝓝[<] N) atTop := by
  have hcont1 : ContinuousAt (fun R : ℝ ↦ Real.log (R / R₀)) N :=
    (continuous_id.div_const R₀).continuousAt.log (div_pos hN hR₀.1).ne'
  have hcN : ContinuousAt (fun R : ℝ ↦ (N - R) / (N - R₀)) N :=
    ((continuous_const.sub continuous_id).div_const (N - R₀)).continuousAt
  have hq2 : Tendsto (fun R : ℝ ↦ (N - R) / (N - R₀)) (𝓝[<] N) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa [sub_self] using hcN.tendsto.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun _ (hR : _ < N) ↦
        div_pos (sub_pos.mpr hR) (sub_pos.mpr hR₀.2)⟩
  have hmul2 : Tendsto (fun R : ℝ ↦ -(1 + ε * N) * Real.log ((N - R) / (N - R₀))) (𝓝[<] N) atTop :=
    (Real.tendsto_log_nhdsGT_zero.comp hq2).const_mul_atBot_of_neg (by nlinarith)
  have hsum : Tendsto (fun R : ℝ ↦ Real.log (R / R₀) - (1 + ε * N) * Real.log ((N - R) / (N - R₀)))
      (𝓝[<] N) atTop :=
    ((hcont1.tendsto.mono_left nhdsWithin_le_nhds).add_atTop hmul2).congr fun _ ↦ by ring
  rw [amrLamperti_def]; exact hsum.const_mul_atTop (by positivity)

/-- Left-endpoint divergence of `lampertiTransform (amrVolatility N ε σ) R₀` as `R → 0⁺`. -/
theorem tendsto_lampertiTransform_amrVolatility_nhdsGT_zero {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (lampertiTransform (amrVolatility N ε σ) R₀) (𝓝[>] 0) atBot :=
  (tendsto_amrLamperti_nhdsGT_zero ε hN hσ hR₀).congr'
    (eventually_of_mem (Ioo_mem_nhdsGT hN) fun _ hR ↦
      (lampertiTransform_amrVolatility_eq hN hε hσ hR₀ hR).symm)

/-- Right-endpoint divergence of `lampertiTransform (amrVolatility N ε σ) R₀` as `R → N⁻`. -/
theorem tendsto_lampertiTransform_amrVolatility_nhdsLT_N {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (lampertiTransform (amrVolatility N ε σ) R₀) (𝓝[<] N) atTop :=
  (tendsto_amrLamperti_nhdsLT_N hN hε hσ hR₀).congr'
    (eventually_of_mem (Ioo_mem_nhdsLT hN) fun _ hR ↦
      (lampertiTransform_amrVolatility_eq hN hε hσ hR₀ hR).symm)

/-- Rational pre-Lamperti reduced drift on `(0, N)`:
$$\tilde b_{\mathrm{Ioo}}(R) = \frac{\beta}{\sigma}
  - \frac{(\gamma + \mu)(1 + \epsilon R)}{\sigma(N - R)}
  - \frac{\sigma(N - 2R - \epsilon R^2)}{2(1 + \epsilon R)^2}.$$ -/
def amrReducedDriftOnIoo (N μ γ β ε σ R : ℝ) : ℝ :=
  β / σ - (γ + μ) * (1 + ε * R) / (σ * (N - R)) -
    σ * (N - 2 * R - ε * R ^ 2) / (2 * (1 + ε * R) ^ 2)

/-- Definitional unfolding of `amrReducedDriftOnIoo`. -/
lemma amrReducedDriftOnIoo_def (N μ γ β ε σ : ℝ) :
    amrReducedDriftOnIoo N μ γ β ε σ = fun R ↦
      β / σ - (γ + μ) * (1 + ε * R) / (σ * (N - R)) -
        σ * (N - 2 * R - ε * R ^ 2) / (2 * (1 + ε * R) ^ 2) := by rfl

/-- Evaluation formula for `amrReducedDriftOnIoo`. -/
@[simp, grind =]
lemma amrReducedDriftOnIoo_apply (N μ γ β ε σ R : ℝ) :
    amrReducedDriftOnIoo N μ γ β ε σ R =
      β / σ - (γ + μ) * (1 + ε * R) / (σ * (N - R)) -
        σ * (N - 2 * R - ε * R ^ 2) / (2 * (1 + ε * R) ^ 2) := by rfl

/-- Exact Itô–Lamperti drift identity on `Ioo 0 N`:
`amrReducedDriftOnIoo N μ γ β ε σ R = b(R) / σ_diff(R) - (1 / 2) σ_diff'(R)`. -/
theorem amrReducedDriftOnIoo_eq {N μ γ β ε σ R : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR : R ∈ Ioo 0 N) :
    amrReducedDriftOnIoo N μ γ β ε σ R =
      amrDrift N μ γ β ε R / amrVolatility N ε σ R -
        (1 / 2 : ℝ) * deriv (amrVolatility N ε σ) R := by
  have hpole : 1 + ε * R ≠ 0 := by nlinarith [hR.1]
  rw [amrReducedDriftOnIoo_apply, amrDrift_apply, amrVolatility_apply, deriv_amrVolatility hε hR]
  field_simp [hR.1.ne', (sub_pos.mpr hR.2).ne', hσ.ne', hpole]

private lemma contDiffOn_amrReducedDriftOnIoo {N μ γ β ε σ : ℝ} (hε : 0 ≤ ε) (hσ : 0 < σ)
    (n : WithTop ℕ∞) : ContDiffOn ℝ n (amrReducedDriftOnIoo N μ γ β ε σ) (Ioo 0 N) := by
  rw [amrReducedDriftOnIoo_def]
  have hden1 : ∀ R ∈ Ioo 0 N, σ * (N - R) ≠ 0 := fun _ hR ↦
    mul_ne_zero hσ.ne' (sub_pos.mpr hR.2).ne'
  have hden2 : ∀ R ∈ Ioo 0 N, 2 * (1 + ε * R) ^ 2 ≠ 0 := fun R hR ↦ by
    have hp : 0 < 1 + ε * R := by nlinarith [hR.1]
    positivity
  have hterm2 : ContDiffOn ℝ n (fun R : ℝ ↦ (γ + μ) * (1 + ε * R) / (σ * (N - R))) (Ioo 0 N) :=
    (contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id))).div
      (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)) hden1
  have hterm3 : ContDiffOn ℝ n
      (fun R : ℝ ↦ σ * (N - 2 * R - ε * R ^ 2) / (2 * (1 + ε * R) ^ 2)) (Ioo 0 N) :=
    (contDiffOn_const.mul
      ((contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).sub
        (contDiffOn_const.mul (contDiffOn_id.pow 2)))).div
      (contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)).pow 2))
      hden2
  exact (contDiffOn_const.sub hterm2).sub hterm3

/-- Reduced Lamperti drift on `ℝ`, obtained by pulling back `amrReducedDriftOnIoo` along the
bounded-interval Lamperti inverse `boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀`. -/
def amrReducedDrift (N μ γ β ε σ R₀ y : ℝ) : ℝ :=
  amrReducedDriftOnIoo N μ γ β ε σ (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀ y)

/-- Definitional unfolding of `amrReducedDrift`. -/
lemma amrReducedDrift_def (N μ γ β ε σ R₀ : ℝ) :
    amrReducedDrift N μ γ β ε σ R₀ = fun y ↦
      amrReducedDriftOnIoo N μ γ β ε σ
        (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀ y) := by rfl

/-- Evaluation formula for `amrReducedDrift`. -/
@[simp, grind =]
lemma amrReducedDrift_apply (N μ γ β ε σ R₀ y : ℝ) :
    amrReducedDrift N μ γ β ε σ R₀ y =
      amrReducedDriftOnIoo N μ γ β ε σ
        (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀ y) := by rfl

/-- Composition of `amrReducedDrift` with `lampertiTransform (amrVolatility N ε σ) R₀` on
`Ioo 0 N` recovers `b / σ_diff - (1 / 2) σ_diff'`. -/
theorem amrReducedDrift_lampertiTransform {N μ γ β ε σ R₀ R : ℝ}
    (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    amrReducedDrift N μ γ β ε σ R₀ (lampertiTransform (amrVolatility N ε σ) R₀ R) =
      amrDrift N μ γ β ε R / amrVolatility N ε σ R -
        (1 / 2 : ℝ) * deriv (amrVolatility N ε σ) R := by
  rw [amrReducedDrift_apply, boundedIntervalLampertiInv_lampertiTransform hR₀
    (contDiffOn_amrVolatility hε 1).continuousOn (fun _ hu ↦ amrVolatility_pos hε hσ hu) hR,
    amrReducedDriftOnIoo_eq hε hσ hR]

/-- Composition of `amrReducedDrift` with `amrLamperti N ε σ R₀` on `Ioo 0 N`. -/
theorem amrReducedDrift_amrLamperti {N μ γ β ε σ R₀ R : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    amrReducedDrift N μ γ β ε σ R₀ (amrLamperti N ε σ R₀ R) =
      amrReducedDriftOnIoo N μ γ β ε σ R := by
  rw [← lampertiTransform_amrVolatility_eq hN hε hσ hR₀ hR, amrReducedDrift_apply,
    boundedIntervalLampertiInv_lampertiTransform hR₀
      (contDiffOn_amrVolatility hε 1).continuousOn (fun _ hu ↦ amrVolatility_pos hε hσ hu) hR]

/-- Global $C^2(\mathbb{R})$ smoothness of `amrReducedDrift N μ γ β ε σ R₀`. -/
theorem contDiff_amrReducedDrift {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    ContDiff ℝ 2 (amrReducedDrift N μ γ β ε σ R₀) := by
  have hΨ := contDiff_boundedIntervalLampertiInv hR₀ (contDiffOn_amrVolatility hε 1)
    (fun _ hu ↦ amrVolatility_pos hε hσ hu)
    (tendsto_lampertiTransform_amrVolatility_nhdsGT_zero hN hε hσ hR₀)
    (tendsto_lampertiTransform_amrVolatility_nhdsLT_N hN hε hσ hR₀)
  rw [amrReducedDrift_def, contDiff_iff_contDiffAt]
  exact fun y ↦ ((contDiffOn_amrReducedDriftOnIoo hε hσ 2).contDiffAt
    (isOpen_Ioo.mem_nhds (boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y))).comp
      y hΨ.contDiffAt

/-- Local Lipschitz continuity of `amrReducedDrift N μ γ β ε σ R₀` on `ℝ`. -/
theorem locallyLipschitz_amrReducedDrift {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    LocallyLipschitz (amrReducedDrift N μ γ β ε σ R₀) :=
  ((contDiff_amrReducedDrift hN hε hσ hR₀).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2))
    |>.locallyLipschitz

private lemma abs_volatility_deriv_term_le {N ε σ R : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR : R ∈ Ioo 0 N) :
    |σ * (N - 2 * R - ε * R ^ 2) / (2 * (1 + ε * R) ^ 2)| ≤
      (σ / 2) * (3 * N + ε * N ^ 2) := by
  obtain ⟨hR0, hRN⟩ := hR
  have hden_ge : 2 ≤ 2 * (1 + ε * R) ^ 2 := by
    have h1 : 1 ≤ 1 + ε * R := by nlinarith
    nlinarith
  have hR2_le : R ^ 2 ≤ N ^ 2 := (sq_le_sq₀ hR0.le hN.le).mpr hRN.le
  have hnum_abs : |N - 2 * R - ε * R ^ 2| ≤ 3 * N + ε * N ^ 2 :=
    abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_left hR2_le hε],
      by nlinarith [mul_nonneg hε (sq_nonneg R)]⟩
  rw [abs_div, abs_mul, abs_of_pos hσ, abs_of_pos (by linarith : 0 < 2 * (1 + ε * R) ^ 2)]
  calc σ * |N - 2 * R - ε * R ^ 2| / (2 * (1 + ε * R) ^ 2)
      ≤ σ * (3 * N + ε * N ^ 2) / 2 :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_abs hσ.le) (by norm_num) hden_ge
    _ = (σ / 2) * (3 * N + ε * N ^ 2) := by ring

/-- Global upper bound on `amrReducedDrift` across all `y : ℝ`. -/
theorem amrReducedDrift_le {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₀ : R₀ ∈ Ioo 0 N) (y : ℝ) :
    amrReducedDrift N μ γ β ε σ R₀ y ≤ β / σ + (σ / 2) * (3 * N + ε * N ^ 2) := by
  let R := boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀ y
  have hR : R ∈ Ioo 0 N := boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y
  change amrReducedDriftOnIoo N μ γ β ε σ R ≤ β / σ + (σ / 2) * (3 * N + ε * N ^ 2)
  rw [amrReducedDriftOnIoo_apply]
  have hmid_nn : 0 ≤ (γ + μ) * (1 + ε * R) / (σ * (N - R)) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith [hR.1]))
      (mul_nonneg hσ.le (sub_pos.mpr hR.2).le)
  linarith [neg_le_of_abs_le (abs_volatility_deriv_term_le hN hε hσ hR)]

private def amrLampertiOrderIso {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) : Ioo 0 N ≃o ℝ :=
  boundedIntervalLampertiOrderIso hR₀ (contDiffOn_amrVolatility hε 1).continuousOn
    (fun _ hu ↦ amrVolatility_pos hε hσ hu)
    (tendsto_lampertiTransform_amrVolatility_nhdsGT_zero hN hε hσ hR₀)
    (tendsto_lampertiTransform_amrVolatility_nhdsLT_N hN hε hσ hR₀)

private lemma amrLampertiInv_eq_orderIso_symm {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) (y : ℝ) :
    boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀ y =
      ((amrLampertiOrderIso hN hε hσ hR₀).symm y).1 :=
  boundedIntervalLampertiInv_eq_orderIso_symm hR₀ (contDiffOn_amrVolatility hε 1).continuousOn
    (fun _ hu ↦ amrVolatility_pos hε hσ hu)
    (tendsto_lampertiTransform_amrVolatility_nhdsGT_zero hN hε hσ hR₀)
    (tendsto_lampertiTransform_amrVolatility_nhdsLT_N hN hε hσ hR₀) y

private lemma monotone_boundedIntervalLampertiInv_amrVolatility {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Monotone (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀) := fun y₁ y₂ hy ↦ by
  rw [amrLampertiInv_eq_orderIso_symm hN hε hσ hR₀ y₁,
    amrLampertiInv_eq_orderIso_symm hN hε hσ hR₀ y₂]
  exact (amrLampertiOrderIso hN hε hσ hR₀).symm.monotone hy

/-- Downward half-line lower bound on `amrReducedDrift` on every `(-∞, B]`. -/
theorem exists_lower_bound_amrReducedDrift_Iic {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₀ : R₀ ∈ Ioo 0 N) (B : ℝ) :
    ∃ C_lo : ℝ, ∀ y ≤ B, C_lo ≤ amrReducedDrift N μ γ β ε σ R₀ y := by
  let Ψ := boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀
  have hΨB : Ψ B ∈ Ioo 0 N := boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) B
  refine ⟨β / σ - (γ + μ) * (1 + ε * N) / (σ * (N - Ψ B)) -
    (σ / 2) * (3 * N + ε * N ^ 2), fun y hy ↦ ?_⟩
  have hΨy : Ψ y ∈ Ioo 0 N := boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y
  have hle_B : Ψ y ≤ Ψ B := monotone_boundedIntervalLampertiInv_amrVolatility hN hε hσ hR₀ hy
  have hgm : 0 < γ + μ := by linarith
  have hmid_le : (γ + μ) * (1 + ε * Ψ y) / (σ * (N - Ψ y)) ≤
      (γ + μ) * (1 + ε * N) / (σ * (N - Ψ B)) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith [hΨy.2]) hgm.le)
      (mul_pos hσ (sub_pos.mpr hΨB.2)) (mul_le_mul_of_nonneg_left (by linarith) hσ.le)
  change _ ≤ amrReducedDriftOnIoo N μ γ β ε σ (Ψ y)
  rw [amrReducedDriftOnIoo_apply]
  linarith [(le_abs_self _).trans (abs_volatility_deriv_term_le hN hε hσ hΨy)]

private lemma tendsto_lampertiInv_amrVolatility_atBot {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀) atBot (𝓝[>] 0) := by
  let Ψ := boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀
  let Λ_iso := amrLampertiOrderIso hN hε hσ hR₀
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_,
    .of_forall fun y ↦ (boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y).1⟩
  let r : ℝ := min (δ / 2) (N / 2)
  have hr : r ∈ Ioo 0 N :=
    ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  refine eventually_atBot.mpr ⟨Λ_iso ⟨r, hr⟩, fun y hy ↦ ?_⟩
  have hΨ_mem : Ψ y ∈ Ioo 0 N := boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y
  have hΨ_le : Ψ y ≤ r := by
    rw [show Ψ y = (Λ_iso.symm y).1 from amrLampertiInv_eq_orderIso_symm hN hε hσ hR₀ y]
    exact Subtype.mk_le_mk.mp (Λ_iso.symm_apply_le.mpr hy)
  rw [Real.dist_eq, sub_zero, abs_of_pos hΨ_mem.1]
  exact hΨ_le.trans_lt ((min_le_left _ _).trans_lt (by linarith))

private lemma tendsto_lampertiInv_amrVolatility_atTop {N ε σ R₀ : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀) atTop (𝓝[<] N) := by
  let Ψ := boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) R₀
  let Λ_iso := amrLampertiOrderIso hN hε hσ hR₀
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_,
    .of_forall fun y ↦ (boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y).2⟩
  let r : ℝ := max (N - δ / 2) (N / 2)
  have hr : r ∈ Ioo 0 N :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_right _ _), max_lt (by linarith) (by linarith)⟩
  refine eventually_atTop.mpr ⟨Λ_iso ⟨r, hr⟩, fun y hy ↦ ?_⟩
  have hΨ_mem : Ψ y ∈ Ioo 0 N := boundedIntervalLampertiInv_mem_Ioo hR₀ (amrVolatility N ε σ) y
  have hr_le : r ≤ Ψ y := by
    rw [show Ψ y = (Λ_iso.symm y).1 from amrLampertiInv_eq_orderIso_symm hN hε hσ hR₀ y]
    exact Subtype.mk_le_mk.mp (Λ_iso.le_symm_apply.mpr hy)
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hΨ_mem.2)]
  linarith [le_max_left (N - δ / 2) (N / 2)]

/-- Left-tail asymptotic limit of `amrReducedDrift`:
$$\lim_{y \to -\infty} \tilde b(y) = \frac{(\gamma + \mu)(\mathcal{K}_0^s - 1)}{\sigma N}.$$ -/
theorem tendsto_amrReducedDrift_atBot {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (amrReducedDrift N μ γ β ε σ R₀) atBot
      (𝓝 ((γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N))) := by
  have hσ0 := hσ.ne'; have hN0 := hN.ne'; have hgm : γ + μ ≠ 0 := by linarith
  have hcont0 : ContinuousAt (amrReducedDriftOnIoo N μ γ β ε σ) 0 := by
    rw [amrReducedDriftOnIoo_def]
    have hd1 : σ * (N - (0 : ℝ)) ≠ 0 := by simpa using mul_ne_zero hσ0 hN0
    have hd2 : 2 * (1 + ε * (0 : ℝ)) ^ 2 ≠ 0 := by norm_num
    fun_prop (disch := assumption)
  have hval0 : amrReducedDriftOnIoo N μ γ β ε σ 0 =
      (γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N) := by
    rw [amrReducedDriftOnIoo_apply, stochThreshold_def]; field_simp [hgm, hσ0, hN0]; ring
  rw [amrReducedDrift_def, ← hval0]
  exact hcont0.tendsto.comp
    ((tendsto_lampertiInv_amrVolatility_atBot hN hε hσ hR₀).mono_right nhdsWithin_le_nhds)

/-- Right-tail divergence `amrReducedDrift N μ γ β ε σ R₀ y → -∞` as `y → +∞`. -/
theorem tendsto_amrReducedDrift_atTop {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₀ : R₀ ∈ Ioo 0 N) :
    Tendsto (amrReducedDrift N μ γ β ε σ R₀) atTop atBot := by
  have hgm : 0 < γ + μ := by linarith
  have hcN : ContinuousAt (fun R : ℝ ↦ σ * (N - R)) N :=
    (continuous_const.mul (continuous_const.sub continuous_id)).continuousAt
  have hden : Tendsto (fun R : ℝ ↦ σ * (N - R)) (𝓝[<] N) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨by simpa [sub_self] using hcN.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ (hR : _ < N) ↦ mul_pos hσ (sub_pos.mpr hR)⟩
  have hmid_top : Tendsto (fun R : ℝ ↦ (γ + μ) * (1 + ε * R) / (σ * (N - R))) (𝓝[<] N) atTop := by
    refine tendsto_atTop_mono' _ ?_ ((tendsto_inv_nhdsGT_zero.comp hden).const_mul_atTop hgm)
    filter_upwards [Ioo_mem_nhdsLT hN] with R hR
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hgm.le (by nlinarith [hR.1]))
      (inv_nonneg.mpr (mul_pos hσ (sub_pos.mpr hR.2)).le)
  have hIoo_bot : Tendsto (amrReducedDriftOnIoo N μ γ β ε σ) (𝓝[<] N) atBot := by
    refine tendsto_atBot.mpr fun A ↦ ?_
    filter_upwards [Ioo_mem_nhdsLT hN, hmid_top.eventually_ge_atTop
      (β / σ + (σ / 2) * (3 * N + ε * N ^ 2) - A)] with R hR hge
    rw [amrReducedDriftOnIoo_apply]
    linarith [neg_le_of_abs_le (abs_volatility_deriv_term_le hN hε hσ hR)]
  rw [amrReducedDrift_def]
  exact hIoo_bot.comp (tendsto_lampertiInv_amrVolatility_atTop hN hε hσ hR₀)

end LampertiAndReducedDrift

/-! ### 2. Global Existence, `(0, N)`-Invariance, Boundary Dichotomy, and Uniqueness -/

section InvarianceAndUniqueness

private lemma setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal (t : ℝ≥0) (g : ℝ≥0 → ℝ) :
    ∫ s in Ioc (0 : ℝ≥0) t, g s ∂nnvolume = ∫ u in (0 : ℝ)..(t : ℝ), g u.toNNReal := by
  let F : ℝ → ℝ := fun u ↦ g u.toNNReal
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  have hrestr : (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (t : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc (0 : ℝ) (t : ℝ)) := by
    rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr fun _ (hx : _ ∈ Ioc _ _) ↦ hx.1.le]
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc (0 : ℝ≥0) t := by ext x; simp [mem_Ioc]
  change ∫ s in Ioc (0 : ℝ≥0) t, g s ∂nnvolume = ∫ u in Ioc (0 : ℝ) (t : ℝ), F u
  rw [setIntegral_congr_fun measurableSet_Ioc (fun s _ ↦ (by simp [F] : g s = F (s : ℝ))),
    ← hpre, ← he.setIntegral_map F (Ioc (0 : ℝ) (t : ℝ)), ← hrestr]

private lemma brownianIntegrable_one {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] :
    BrownianIntegrable ℱ P 1 :=
  brownianIntegrable_of_ae_bound stronglyMeasurable_const zero_le_one
    (.of_forall fun _ _ ↦ by norm_num)

/-- Strong global existence and `(0, N)`-invariance of `\eqref{model-stoc}` on any filtered
probability space carrying a continuous Brownian motion `W`. -/
theorem stoch_invariance_on_driver {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hW_cont : ∀ ω, Continuous (fun t ↦ W t ω))
    {N μ γ β ε σ R₀ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε)
    (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    ∃ R : ℝ≥0 → Ω → ℝ,
      (∀ t ω, R t ω ∈ Ioo 0 N) ∧ (∀ ω, R 0 ω = R₀) ∧
      (∀ ω, SolvesPathwiseAdditiveSDE (amrReducedDrift N μ γ β ε σ R₀) 0 (fun s ↦ W s ω)
        (fun t ↦ amrLamperti N ε σ R₀ (R t ω))) ∧
      IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
        (fun t ω ↦ amrVolatility N ε σ (R t ω)) := by
  obtain ⟨R, hR_mem, hR_zero, hR_sol, hR_ito⟩ :=
    exists_boundedInterval_itoProcess_of_bddAbove_bddBelow_Iic hW hW_cont hR₀
      (contDiffOn_amrVolatility hε 1) (fun _ hu ↦ amrVolatility_pos hε hσ hu)
      (tendsto_lampertiTransform_amrVolatility_nhdsGT_zero hN hε hσ hR₀)
      (tendsto_lampertiTransform_amrVolatility_nhdsLT_N hN hε hσ hR₀)
      (locallyLipschitz_amrReducedDrift hN hε hσ hR₀)
      ⟨β / σ + (σ / 2) * (3 * N + ε * N ^ 2), amrReducedDrift_le hN hμ hγ hε hσ hR₀⟩
      (exists_lower_bound_amrReducedDrift_Iic hN hμ hγ hε hσ hR₀)
      (fun _ hu ↦ amrReducedDrift_lampertiTransform hε hσ hR₀ hu)
  exact ⟨R, hR_mem, hR_zero, fun ω ↦ (hR_sol ω).congr (fun _ ↦ rfl) (fun _ ↦ rfl) fun t ↦
    lampertiTransform_amrVolatility_eq hN hε hσ hR₀ (hR_mem t ω), hR_ito⟩

/-- Canonical global `(0, N)`-valued Brownian Itô solution existence for `\eqref{model-stoc}` from
any `R₀ ∈ Ioo 0 N`. -/
theorem existsSDESolutionOn_amr_Ioo {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ioo 0 N) R₀ := by
  rw [existsSDESolutionOn_def]
  have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
    fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
  obtain ⟨R, hR_mem, hR_zero, -, hR_ito⟩ := stoch_invariance_on_driver
    (isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm)
    continuous_gluedWienerProcess hN hμ hγ hε hσ hR₀
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, Filtration.natural gluedWienerProcess hm,
    stdWienerInfinitePi, inferInstance, gluedWienerProcess, R, hR_mem, hR_zero, hR_ito⟩

/-- Canonical global `[0, N)`-valued Brownian Itô solution existence for `\eqref{model-stoc}` from
any `R₀ ∈ Ico 0 N` (including the absorbing extinction state `R₀ = 0`). -/
theorem existsSDESolutionOn_amr_Ico {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ico 0 N) :
    ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ico 0 N) R₀ := by
  rw [existsSDESolutionOn_def]
  rcases hR₀.1.eq_or_lt with rfl | hpos
  · have hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
    have hconst : IsItoProcess (Filtration.natural gluedWienerProcess hm) gluedWienerProcess
        stdWienerInfinitePi (fun _ _ ↦ (0 : ℝ)) 0 0 :=
      IsItoProcess.const hW (.of_forall continuous_gluedWienerProcess) stronglyMeasurable_const
    have hb0 : (fun (_ : ℝ≥0) (_ : ℕ → C(unitInterval, ℝ)) ↦ amrDrift N μ γ β ε 0) = 0 :=
      funext fun _ ↦ funext fun _ ↦ amrDrift_zero N μ γ β ε
    have hσ0 : (fun (_ : ℝ≥0) (_ : ℕ → C(unitInterval, ℝ)) ↦ amrVolatility N ε σ 0) = 0 :=
      funext fun _ ↦ funext fun _ ↦ amrVolatility_zero N ε σ
    exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, Filtration.natural gluedWienerProcess hm,
      stdWienerInfinitePi, inferInstance, gluedWienerProcess, fun _ _ ↦ 0,
      fun _ _ ↦ ⟨le_rfl, hN⟩, fun _ ↦ rfl, hb0 ▸ hσ0 ▸ hconst⟩
  · obtain ⟨Ω, mΩ, ℱ, P, hprob, W, R, hR_mem, hR_zero, hR_ito⟩ :=
      (existsSDESolutionOn_def _ _ _ _).mp
        (existsSDESolutionOn_amr_Ioo (μ := μ) (γ := γ) (β := β) hN hμ hγ hε hσ ⟨hpos, hR₀.2⟩)
    exact ⟨Ω, mΩ, ℱ, P, hprob, W, R, fun t ω ↦ Ioo_subset_Ico_self (hR_mem t ω), hR_zero, hR_ito⟩

private lemma deriv_and_second_amrLamperti {N ε σ R₀ R : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    deriv (amrLamperti N ε σ R₀) R = (amrVolatility N ε σ R)⁻¹ ∧
    deriv (deriv (amrLamperti N ε σ R₀)) R =
      -deriv (amrVolatility N ε σ) R / (amrVolatility N ε σ R) ^ 2 := by
  have hev : deriv (amrLamperti N ε σ R₀) =ᶠ[𝓝 R] fun u ↦ (amrVolatility N ε σ u)⁻¹ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hR) fun _ hu ↦
      (hasDerivAt_amrLamperti hN hε hσ hR₀ hu).deriv
  have hd_vol := hasDerivAt_amrVolatility (N := N) (σ := σ) (by nlinarith [hR.1] : 1 + ε * R ≠ 0)
  have hd_inv : HasDerivAt (fun u ↦ (amrVolatility N ε σ u)⁻¹)
      (-deriv (amrVolatility N ε σ) R / (amrVolatility N ε σ R) ^ 2) R := by
    rw [hd_vol.deriv]; exact hd_vol.inv (amrVolatility_pos hε hσ hR).ne'
  exact ⟨(hasDerivAt_amrLamperti hN hε hσ hR₀ hR).deriv, hev.deriv_eq.trans hd_inv.deriv⟩

private lemma drift_comp_amrLamperti_eq {N μ γ β ε σ R₀ R : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) (hR : R ∈ Ioo 0 N) :
    deriv (amrLamperti N ε σ R₀) R * amrDrift N μ γ β ε R +
      (1 / 2) * deriv (deriv (amrLamperti N ε σ R₀)) R * (amrVolatility N ε σ R) ^ 2 =
      amrReducedDrift N μ γ β ε σ R₀ (amrLamperti N ε σ R₀ R) := by
  obtain ⟨hd1, hd2⟩ := deriv_and_second_amrLamperti hN hε hσ hR₀ hR
  have hne : amrVolatility N ε σ R ≠ 0 := (amrVolatility_pos hε hσ hR).ne'
  rw [hd1, hd2, amrReducedDrift_amrLamperti hN hε hσ hR₀ hR, amrReducedDriftOnIoo_eq hε hσ hR]
  field_simp [hne]; ring

/-- Any `(0, N)`-valued `IsItoProcess` solution of `\eqref{model-stoc}` transforms under
`amrLamperti N ε σ R_base` into an almost-sure pathwise solution of the unit-diffusion additive SDE
with drift `amrReducedDrift N μ γ β ε σ R_base`. -/
theorem stoch_ae_solvesPathwiseAdditiveSDE_of_mem_Ioo
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W X : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ R_base : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR_base : R_base ∈ Ioo 0 N)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ amrDrift N μ γ β ε (X t ω))
      (fun t ω ↦ amrVolatility N ε σ (X t ω)))
    (hXU : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Ioo 0 N) :
    ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE (amrReducedDrift N μ γ β ε σ R_base)
      (amrLamperti N ε σ R_base (X 0 ω)) (fun t ↦ W t ω)
      (fun t ↦ amrLamperti N ε σ R_base (X t ω)) := by
  let F := amrLamperti N ε σ R_base
  have hW := hX.isFilteredPreBrownian
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hFX_ito := hX.comp_contDiffOn isOpen_Ioo (contDiffOn_amrLamperti hR_base 2)
    (measurable_amrLamperti N ε σ R_base) hXU
  let H : ℝ≥0 → Ω → ℝ := fun s ω ↦ deriv F (X s ω) * amrVolatility N ε σ (X s ω)
  have hH_eq_one : hW.localItoIntegral H ≡ᵐ[P] hW.localItoIntegral 1 :=
    hW.localItoIntegral_congr_indist hX.ae_continuous_W hFX_ito.locallyBrownianIntegrable_diff
      stronglyMeasurable_const fun _ ↦ hXU.mono fun ω hω ↦ .of_forall fun s ↦ by
        dsimp only [H, F, Pi.one_apply]
        rw [(deriv_and_second_amrLamperti hN hε hσ hR_base (hω s)).1]
        exact inv_mul_cancel₀ (amrVolatility_pos hε hσ (hω s)).ne'
  filter_upwards [hFX_ito.ae_continuous_X, hFX_ito.eq_indist, hXU, hH_eq_one,
    hW.localItoIntegral_one_indist hX.ae_continuous_W, hW.eval_zero_ae_eq_zero]
    with ω hY_cont hY_eq hωU hH1 h1W hW0
  refine ⟨hY_cont, fun t ↦ ?_⟩
  have hdr : ∫ s in Ioc 0 t,
      (deriv F (X s ω) * amrDrift N μ γ β ε (X s ω) +
        (1 / 2) * deriv (deriv F) (X s ω) * (amrVolatility N ε σ (X s ω)) ^ 2) ∂nnvolume =
      ∫ u in (0 : ℝ)..(t : ℝ), amrReducedDrift N μ γ β ε σ R_base (F (X u.toNNReal ω)) := by
    rw [← setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal t
      (fun s ↦ amrReducedDrift N μ γ β ε σ R_base (F (X s ω)))]
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      drift_comp_amrLamperti_eq hN hε hσ hR_base (hωU s)
  have hstoch : hW.localItoIntegral H t ω = W t ω - W 0 ω := by rw [hH1 t, h1W t, hW0, sub_zero]
  have hYt := hY_eq t
  dsimp only [H] at hstoch; rw [hdr, hstoch] at hYt; exact hYt

/-- Pathwise uniqueness up to `P`-indistinguishability for `(0, N)`-valued `IsItoProcess` solutions
of `\eqref{model-stoc}` sharing the same Brownian driver `W` and initial value `R₁ 0 =ᵐ[P] R₂ 0`. -/
theorem stoch_pathwise_uniqueness_Ioo
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W R₁ R₂ : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ} (hN : 0 < N) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hR₁ : IsItoProcess ℱ W P R₁ (fun t ω ↦ amrDrift N μ γ β ε (R₁ t ω))
      (fun t ω ↦ amrVolatility N ε σ (R₁ t ω)))
    (hR₂ : IsItoProcess ℱ W P R₂ (fun t ω ↦ amrDrift N μ γ β ε (R₂ t ω))
      (fun t ω ↦ amrVolatility N ε σ (R₂ t ω)))
    (hR₁_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₁ t ω ∈ Ioo 0 N)
    (hR₂_mem : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₂ t ω ∈ Ioo 0 N)
    (h0_eq : R₁ 0 =ᵐ[P] R₂ 0) : R₁ ≡ᵐ[P] R₂ := by
  have hbase : N / 2 ∈ Ioo 0 N := ⟨by linarith, by linarith⟩
  have hlip := locallyLipschitz_amrReducedDrift (μ := μ) (γ := γ) (β := β) hN hε hσ hbase
  have hinj := (strictMonoOn_amrLamperti hN hε hσ hbase).injOn
  filter_upwards [hR₁_mem, hR₂_mem, h0_eq,
    stoch_ae_solvesPathwiseAdditiveSDE_of_mem_Ioo hN hε hσ hbase hR₁ hR₁_mem,
    stoch_ae_solvesPathwiseAdditiveSDE_of_mem_Ioo hN hε hσ hbase hR₂ hR₂_mem]
    with _ hm₁ hm₂ h0 hs₁ hs₂ t
  rw [h0] at hs₁
  exact hinj (hm₁ t) (hm₂ t)
    (congrFun (eq_of_solvesPathwiseAdditiveSDE_of_locallyLipschitz hlip hs₁ hs₂) t)

private lemma deriv_sq_and_second :
    deriv (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ 2 * x) ∧
    deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := funext fun _ ↦ by simp
  exact ⟨hd1, hd1 ▸ funext fun x ↦ by simp [((hasDerivAt_id' x).const_mul (2 : ℝ)).deriv]⟩

/-- Absorbing boundary uniqueness at `R = 0`: any `[0, N)`-valued `IsItoProcess` solution of
`\eqref{model-stoc}` starting `P`-almost surely at `0` vanishes identically for all `t ≥ 0`
`P`-almost surely. -/
theorem stoch_eq_zero_of_zero
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W X : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ} (hN : 0 < N) (hε : 0 ≤ ε)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ amrDrift N μ γ β ε (X t ω))
      (fun t ω ↦ amrVolatility N ε σ (X t ω)))
    (hXI : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Ico 0 N) (hX0 : ∀ᵐ ω ∂P, X 0 ω = 0) :
    X ≡ᵐ[P] 0 := by
  have hW := hX.isFilteredPreBrownian
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨hd1, hd2⟩ := deriv_sq_and_second
  have hsq_ito := hX.comp_contDiff ((contDiff_fun_id (𝕜 := ℝ)).pow 2)
  let σ₂ : ℝ≥0 → Ω → ℝ := fun t ω ↦ deriv (fun x : ℝ ↦ x ^ 2) (X t ω) * amrVolatility N ε σ (X t ω)
  let Bσ : ℝ := 2 * |σ| * N ^ 3
  have hσ₂_bd : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, |σ₂ t ω| ≤ Bσ := by
    filter_upwards [hXI] with ω hω t
    obtain ⟨hx0, hxN⟩ := hω t
    have h1 : 1 ≤ 1 + ε * X t ω := by nlinarith
    simp only [σ₂, hd1, amrVolatility_apply]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos two_pos, abs_of_nonneg hx0,
      abs_of_pos (by linarith : 0 < 1 + ε * X t ω), abs_of_pos (sub_pos.mpr hxN)]
    have hq : X t ω / (1 + ε * X t ω) ≤ N := (div_le_self hx0 h1).trans hxN.le
    calc 2 * X t ω * (|σ| * (X t ω / (1 + ε * X t ω)) * (N - X t ω))
        ≤ 2 * N * (|σ| * N * N) := by gcongr; linarith
      _ = Bσ := by dsimp [Bσ]; ring
  have hσ₂_bi : BrownianIntegrable ℱ P σ₂ :=
    brownianIntegrable_of_ae_bound hsq_ito.locallyBrownianIntegrable_diff.isStronglyPredictable
      (by positivity) hσ₂_bd
  let C : ℝ := 2 * (|β| * N + |γ + μ|) + (|σ| * N) ^ 2
  have hC_nn : 0 ≤ C := by positivity
  have hdrift_le : ∀ x ∈ Ico 0 N,
      deriv (fun z : ℝ ↦ z ^ 2) x * amrDrift N μ γ β ε x +
        (1 / 2) * deriv (deriv (fun z : ℝ ↦ z ^ 2)) x * (amrVolatility N ε σ x) ^ 2 ≤
      C * x ^ 2 := fun x ⟨hx0, hxN⟩ ↦ by
    rw [hd2, hd1, amrDrift_apply, amrVolatility_apply]
    have h1 : 1 ≤ 1 + ε * x := by nlinarith
    have h1_pos : 0 < 1 + ε * x := by linarith
    have hNR_pos : 0 < N - x := sub_pos.mpr hxN
    have hq_le : (N - x) / (1 + ε * x) ≤ N := (div_le_self hNR_pos.le h1).trans (by linarith)
    have hterm1 : 2 * x * (β * (x / (1 + ε * x)) * (N - x) - (γ + μ) * x) ≤
        2 * (|β| * N + |γ + μ|) * x ^ 2 := by
      have heq : 2 * x * (β * (x / (1 + ε * x)) * (N - x) - (γ + μ) * x) =
          2 * x ^ 2 * (β * ((N - x) / (1 + ε * x)) - (γ + μ)) := by ring
      have hβ1 := mul_le_mul_of_nonneg_right (le_abs_self β) (div_nonneg hNR_pos.le h1_pos.le)
      have hβ2 := mul_le_mul_of_nonneg_left hq_le (abs_nonneg β)
      rw [heq]; nlinarith [sq_nonneg x, neg_le_abs (γ + μ)]
    have hterm2 : (1 / 2 : ℝ) * 2 * (σ * (x / (1 + ε * x)) * (N - x)) ^ 2 ≤
        (|σ| * N) ^ 2 * x ^ 2 := by
      have hv_abs : |σ * (x / (1 + ε * x)) * (N - x)| ≤ |σ| * N * x := by
        rw [abs_mul, abs_mul, abs_div, abs_of_nonneg hx0, abs_of_pos h1_pos, abs_of_pos hNR_pos]
        calc |σ| * (x / (1 + ε * x)) * (N - x) = |σ| * ((N - x) / (1 + ε * x)) * x := by ring
          _ ≤ |σ| * N * x := by gcongr
      linarith [sq_le_sq.mpr (hv_abs.trans_eq (abs_of_nonneg (by positivity)).symm)]
    dsimp [C]; linarith
  have hX_sm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω ↦ (X t ω) ^ 2) := fun t ↦
    ((hX.stronglyAdapted_X t).mono (ℱ.le t)).pow 2
  have hX_bd : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, ‖(X t ω) ^ 2‖ ≤ N ^ 2 := fun t ↦ hXI.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (hω t).1 hN.le).mpr (hω t).2.le
  have hX_int : ∀ t : ℝ≥0, Integrable (fun ω ↦ (X t ω) ^ 2) P := fun t ↦
    Integrable.mono' (integrable_const (N ^ 2)) (hX_sm t).aestronglyMeasurable (hX_bd t)
  let g : ℝ → ℝ := fun r ↦ ∫ ω, (X r.toNNReal ω) ^ 2 ∂P
  have hg_cont : Continuous g := MeasureTheory.continuous_of_dominated
    (fun r ↦ (hX_sm r.toNNReal).aestronglyMeasurable) (fun r ↦ hX_bd r.toNNReal)
    (integrable_const (N ^ 2))
    (hX.ae_continuous_X.mono fun _ hcX ↦ (hcX.pow 2).comp continuous_real_toNNReal)
  have hg_le : ∀ t : ℝ≥0, g (t : ℝ) ≤ 0 + C * ∫ u in (0 : ℝ)..(t : ℝ), g u := fun t ↦ by
    let μt : Measure ℝ≥0 := nnvolume.restrict (Ioc 0 t)
    have hμt_lt : nnvolume (Ioc (0 : ℝ≥0) t) < ⊤ := by
      rw [nnvolume_def, Measure.comap_apply _ NNReal.coe_injective
        (fun _ hs ↦ NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image.mpr hs)
        _ measurableSet_Ioc]
      have himg : ((↑) : ℝ≥0 → ℝ) '' Ioc (0 : ℝ≥0) t = Ioc (0 : ℝ) (t : ℝ) := by
        ext x
        exact ⟨fun ⟨u, hu, hux⟩ ↦ hux ▸ ⟨NNReal.coe_pos.mpr hu.1, NNReal.coe_le_coe.mpr hu.2⟩,
          fun hx ↦ ⟨⟨x, hx.1.le⟩, ⟨hx.1, hx.2⟩, rfl⟩⟩
      rw [himg, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
    have : Fact (nnvolume (Ioc (0 : ℝ≥0) t) < ⊤) := ⟨hμt_lt⟩
    have hprod_sm : StronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2) ^ 2) :=
      (hX.isStronglyPredictable_X.mono (Filtration.predictable_le_prod ℱ)).pow 2
    have hprod_ae : ∀ᵐ p : ℝ≥0 × Ω ∂(μt.prod P), ‖(X p.1 p.2) ^ 2‖ ≤ N ^ 2 := by
      have hnull : (μt.prod P) ((univ : Set ℝ≥0) ×ˢ {ω | ¬ ∀ s : ℝ≥0, X s ω ∈ Ico 0 N}) = 0 := by
        rw [Measure.prod_prod, ae_iff.mp hXI, mul_zero]
      rw [ae_iff]; refine measure_mono_null ?_ hnull; intro p hp
      refine mem_prod.mpr ⟨mem_univ _, fun hω ↦ hp ?_⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (sq_le_sq₀ (hω p.1).1 hN.le).mpr (hω p.1).2.le
    have hprod_int : Integrable (fun p : ℝ≥0 × Ω ↦ (X p.1 p.2) ^ 2) (μt.prod P) :=
      Integrable.mono' (integrable_const (N ^ 2)) hprod_sm.aestronglyMeasurable hprod_ae
    have hfub : ∫ ω, (∫ s in Ioc 0 t, (X s ω) ^ 2 ∂nnvolume) ∂P =
        ∫ u in (0 : ℝ)..(t : ℝ), g u := by
      change ∫ ω, (∫ s, (X s ω) ^ 2 ∂μt) ∂P = _
      rw [← integral_prod_symm _ hprod_int, integral_prod _ hprod_int]
      exact setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal t (fun s ↦ ∫ ω, (X s ω) ^ 2 ∂P)
    have hito_int := (hW.memLp_itoIntegral hX.ae_continuous_W hσ₂_bi t).integrable one_le_two
    have hptwise : (fun ω ↦ (X t ω) ^ 2) ≤ᵐ[P]
        fun ω ↦ C * (∫ s in Ioc 0 t, (X s ω) ^ 2 ∂nnvolume) + hW.itoIntegral σ₂ t ω := by
      filter_upwards [hsq_ito.eq_indist, hX0, hXI, hX.ae_continuous_X,
        hsq_ito.ae_integrableOn_drift,
        hW.localItoIntegral_eq_itoIntegral_indist hX.ae_continuous_W hσ₂_bi]
        with ω heq hx0 hωI hcX hdr_int hloc_ito
      have heqt := heq t
      have hloc_t : hW.localItoIntegral σ₂ t ω = hW.itoIntegral σ₂ t ω := hloc_ito t
      dsimp only [σ₂] at hloc_t
      rw [hx0, zero_pow two_ne_zero, zero_add, hloc_t] at heqt
      have hdr_mono : ∫ s in Ioc 0 t,
          (deriv (fun x : ℝ ↦ x ^ 2) (X s ω) * amrDrift N μ γ β ε (X s ω) +
            (1 / 2) * deriv (deriv (fun x : ℝ ↦ x ^ 2)) (X s ω) *
              (amrVolatility N ε σ (X s ω)) ^ 2) ∂nnvolume ≤
          C * ∫ s in Ioc 0 t, (X s ω) ^ 2 ∂nnvolume := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on (hdr_int t) (((hcX.pow 2).const_mul C).integrableOn_Ioc)
          measurableSet_Ioc fun s _ ↦ hdrift_le (X s ω) (hωI s)
      linarith
    have h1_int : Integrable (fun ω ↦ C * ∫ s in Ioc 0 t, (X s ω) ^ 2 ∂nnvolume) P :=
      hprod_int.integral_prod_right.const_mul C
    have hint_le : ∫ ω, (X t ω) ^ 2 ∂P ≤
        ∫ ω, (C * (∫ s in Ioc 0 t, (X s ω) ^ 2 ∂nnvolume) + hW.itoIntegral σ₂ t ω) ∂P :=
      integral_mono_ae (hX_int t) (Integrable.add h1_int hito_int) hptwise
    rw [integral_add h1_int hito_int, integral_const_mul,
      hW.integral_itoIntegral_eq_zero hX.ae_continuous_W hσ₂_bi t, add_zero, hfub] at hint_le
    simpa [g] using hint_le
  change X ≡ᵐ[P] fun _ _ ↦ 0
  rw [indist_iff_forall_ae_eq hX.ae_continuous_X (.of_forall fun _ ↦ continuous_const)]
  intro T
  have hgT_le : g (T : ℝ) ≤ 0 :=
    (TauCeti.le_mul_exp_of_le_add_mul_integral hg_cont.continuousOn hC_nn
      (fun r hr ↦ by have h := hg_le r.toNNReal; rwa [Real.coe_toNNReal r hr.1] at h)
      (T : ℝ) ⟨T.coe_nonneg, le_rfl⟩).trans_eq (zero_mul _)
  have hgT_zero : ∫ ω, (X T ω) ^ 2 ∂P = 0 := by
    have : g (T : ℝ) = 0 :=
      le_antisymm hgT_le (by simpa [g] using integral_nonneg fun _ ↦ sq_nonneg _)
    simpa [g] using this
  exact ((MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
    (hX_int T)).mp hgT_zero).mono fun _ hω ↦ sq_eq_zero_iff.mp hω

private def smoothLogAbove (δ x : ℝ) : ℝ :=
  if δ ≤ x then Real.log x else Real.log δ + (x - δ) / δ - (x - δ) ^ 2 / (2 * δ ^ 2)

private def smoothLogAboveDeriv (δ x : ℝ) : ℝ :=
  if δ ≤ x then x⁻¹ else δ⁻¹ - (x - δ) / δ ^ 2

private lemma hasDerivAt_smoothLogAbove {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothLogAbove δ) (smoothLogAboveDeriv δ x) x := by
  rcases lt_trichotomy x δ with hlt | hx_eq | hgt
  · have hev : smoothLogAbove δ =ᶠ[𝓝 x]
        fun y ↦ Real.log δ + (y - δ) / δ - (y - δ) ^ 2 / (2 * δ ^ 2) :=
      eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun _ (hy : _ < δ) ↦ by
        simp [smoothLogAbove, not_le.mpr hy]
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - δ) / δ) (1 / δ) x :=
      ((hasDerivAt_id' x).sub_const δ).div_const δ
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - δ) ^ 2 / (2 * δ ^ 2)) (2 * (x - δ) / (2 * δ ^ 2)) x := by
      simpa using (((hasDerivAt_id' x).sub_const δ).pow 2).div_const (2 * δ ^ 2)
    have hδ0 : δ ≠ 0 := hδ.ne'
    have hd : HasDerivAt (fun y ↦ Real.log δ + (y - δ) / δ - (y - δ) ^ 2 / (2 * δ ^ 2))
        (δ⁻¹ - (x - δ) / δ ^ 2) x :=
      ((h1.const_add (Real.log δ)).sub h2).congr_deriv (by field_simp [hδ0])
    simpa only [smoothLogAboveDeriv, not_le.mpr hlt, ↓reduceIte] using hd.congr_of_eventuallyEq hev
  · rw [hx_eq]
    have h_right : HasDerivWithinAt (smoothLogAbove δ) δ⁻¹ (Ici δ) δ :=
      (Real.hasDerivAt_log hδ.ne').hasDerivWithinAt.congr
        (fun y (hy : δ ≤ y) ↦ by simp [smoothLogAbove, hy]) (by simp [smoothLogAbove])
    have h_left : HasDerivWithinAt (smoothLogAbove δ) δ⁻¹ (Iic δ) δ := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - δ) / δ) (1 / δ) δ :=
        ((hasDerivAt_id' δ).sub_const δ).div_const δ
      have h2 : HasDerivAt (fun y : ℝ ↦ (y - δ) ^ 2 / (2 * δ ^ 2)) 0 δ := by
        simpa using (((hasDerivAt_id' δ).sub_const δ).pow 2).div_const (2 * δ ^ 2)
      exact (((h1.const_add (Real.log δ)).sub h2).congr_deriv (by ring)).hasDerivWithinAt.congr
        (fun y (hy : y ≤ δ) ↦ by
          rcases hy.eq_or_lt with hy_eq | hlt
          · rw [hy_eq]; simp [smoothLogAbove]
          · simp [smoothLogAbove, not_le.mpr hlt]) (by simp [smoothLogAbove])
    have hu : Iic δ ∪ Ici δ = univ := Iic_union_Ici
    simpa [smoothLogAboveDeriv] using hasDerivWithinAt_univ.mp (hu ▸ h_left.union h_right)
  · have hev : smoothLogAbove δ =ᶠ[𝓝 x] Real.log :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ (hy : δ < _) ↦ by
        simp [smoothLogAbove, hy.le]
    simpa only [smoothLogAboveDeriv, hgt.le, ↓reduceIte] using
      (Real.hasDerivAt_log (hδ.trans hgt).ne').congr_of_eventuallyEq hev

private lemma hasDerivAt_smoothLogAboveDeriv {δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    HasDerivAt (smoothLogAboveDeriv δ) (-((max δ x) ^ 2)⁻¹) x := by
  rcases lt_trichotomy x δ with hlt | hx_eq | hgt
  · have hev : smoothLogAboveDeriv δ =ᶠ[𝓝 x] fun y ↦ δ⁻¹ - (y - δ) / δ ^ 2 :=
      eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun _ (hy : _ < δ) ↦ by
        simp [smoothLogAboveDeriv, not_le.mpr hy]
    have hd : HasDerivAt (fun y : ℝ ↦ δ⁻¹ - (y - δ) / δ ^ 2) (-(δ ^ 2)⁻¹) x :=
      ((((hasDerivAt_id' x).sub_const δ).div_const (δ ^ 2)).const_sub δ⁻¹).congr_deriv (by ring)
    rw [max_eq_left hlt.le]; exact hd.congr_of_eventuallyEq hev
  · rw [hx_eq]
    have h_right : HasDerivWithinAt (smoothLogAboveDeriv δ) (-(δ ^ 2)⁻¹) (Ici δ) δ :=
      (((hasDerivAt_id' δ).inv hδ.ne').congr_deriv (by ring)).hasDerivWithinAt.congr
        (fun y (hy : δ ≤ y) ↦ by simp [smoothLogAboveDeriv, hy]) (by simp [smoothLogAboveDeriv])
    have h_left : HasDerivWithinAt (smoothLogAboveDeriv δ) (-(δ ^ 2)⁻¹) (Iic δ) δ :=
      (((((hasDerivAt_id' δ).sub_const δ).div_const (δ ^ 2)).const_sub δ⁻¹).congr_deriv
        (by ring)).hasDerivWithinAt.congr
        (fun y (hy : y ≤ δ) ↦ by
          rcases hy.eq_or_lt with hy_eq | hlt
          · rw [hy_eq]; simp [smoothLogAboveDeriv]
          · simp [smoothLogAboveDeriv, not_le.mpr hlt]) (by simp [smoothLogAboveDeriv])
    have hu : Iic δ ∪ Ici δ = univ := Iic_union_Ici
    rw [max_self]; exact hasDerivWithinAt_univ.mp (hu ▸ h_left.union h_right)
  · have hev : smoothLogAboveDeriv δ =ᶠ[𝓝 x] fun y ↦ y⁻¹ :=
      eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun _ (hy : δ < _) ↦ by
        simp [smoothLogAboveDeriv, hy.le]
    rw [max_eq_right hgt.le]
    exact (((hasDerivAt_id' x).inv (hδ.trans hgt).ne').congr_deriv
      (by ring)).congr_of_eventuallyEq hev

private lemma contDiff_smoothLogAbove {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ 2 (smoothLogAbove δ) := by
  have hd1_eq : deriv (smoothLogAbove δ) = smoothLogAboveDeriv δ :=
    funext fun x ↦ (hasDerivAt_smoothLogAbove hδ x).deriv
  have hd2_eq : deriv (smoothLogAboveDeriv δ) = fun x ↦ -((max δ x) ^ 2)⁻¹ :=
    funext fun x ↦ (hasDerivAt_smoothLogAboveDeriv hδ x).deriv
  have hc2 : Continuous (fun x : ℝ ↦ -((max δ x) ^ 2)⁻¹) :=
    Continuous.neg (Continuous.inv₀ ((continuous_const.max continuous_id).pow 2) fun x ↦ by
      have hm : 0 < max δ x := lt_of_lt_of_le hδ (le_max_left δ x); positivity)
  have hcd1 : ContDiff ℝ 1 (smoothLogAboveDeriv δ) :=
    contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_smoothLogAboveDeriv hδ x).differentiableAt,
      hd2_eq ▸ hc2⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (hasDerivAt_smoothLogAbove hδ x).differentiableAt, by simp, hd1_eq ▸ hcd1⟩

private def amrLampertiCutoff (N ε σ R₀ δ R : ℝ) : ℝ :=
  (1 / (σ * N)) * (smoothLogAbove (δ / R₀) (R / R₀) -
    (1 + ε * N) * smoothLogAbove (δ / (N - R₀)) ((N - R) / (N - R₀)))

private lemma contDiff_amrLampertiCutoff {N ε σ R₀ δ : ℝ}
    (hR₀ : R₀ ∈ Ioo 0 N) (hδ : 0 < δ) : ContDiff ℝ 2 (amrLampertiCutoff N ε σ R₀ δ) := by
  have h1 : ContDiff ℝ 2 (fun R : ℝ ↦ smoothLogAbove (δ / R₀) (R / R₀)) :=
    (contDiff_smoothLogAbove (div_pos hδ hR₀.1)).comp ((contDiff_fun_id (𝕜 := ℝ)).div_const R₀)
  have h2 : ContDiff ℝ 2 (fun R : ℝ ↦ smoothLogAbove (δ / (N - R₀)) ((N - R) / (N - R₀))) :=
    (contDiff_smoothLogAbove (div_pos hδ (sub_pos.mpr hR₀.2))).comp
      (((contDiff_const (c := N)).sub (contDiff_fun_id (𝕜 := ℝ))).div_const (N - R₀))
  unfold amrLampertiCutoff; exact contDiff_const.mul (h1.sub (contDiff_const.mul h2))

private lemma amrLampertiCutoff_eventuallyEq_of_mem_Ioo {N ε σ R₀ δ x : ℝ}
    (hR₀ : R₀ ∈ Ioo 0 N) (hx : x ∈ Ioo δ (N - δ)) :
    amrLampertiCutoff N ε σ R₀ δ =ᶠ[𝓝 x] amrLamperti N ε σ R₀ := by
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  have h1 : δ / R₀ ≤ y / R₀ := div_le_div_of_nonneg_right hy.1.le hR₀.1.le
  have h2 : δ / (N - R₀) ≤ (N - y) / (N - R₀) :=
    div_le_div_of_nonneg_right (by linarith [hy.2]) (sub_pos.mpr hR₀.2).le
  simp only [amrLampertiCutoff, amrLamperti_apply, smoothLogAbove, h1, h2, ↓reduceIte]

/-- Boundary non-attainment at `R = 0`: any `[0, N)`-valued `IsItoProcess` solution of
`\eqref{model-stoc}` whose initial value lies in `(0, N)` `P`-almost surely never hits `0`,
remaining strictly inside `(0, N)` for all `t ≥ 0` `P`-almost surely. -/
theorem stoch_mem_Ioo_of_mem_Ico
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W X : ℝ≥0 → Ω → ℝ} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hX : IsItoProcess ℱ W P X (fun t ω ↦ amrDrift N μ γ β ε (X t ω))
      (fun t ω ↦ amrVolatility N ε σ (X t ω)))
    (hXI : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Ico 0 N) (hX0 : ∀ᵐ ω ∂P, X 0 ω ∈ Ioo 0 N) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Ioo 0 N := by
  have hW := hX.isFilteredPreBrownian
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Rb : ℝ := N / 2
  have hRb : Rb ∈ Ioo 0 N := ⟨by dsimp [Rb]; linarith, by dsimp [Rb]; linarith⟩
  let δn : ℕ → ℝ := fun n ↦ N / ((n : ℝ) + 3)
  let Fn : ℕ → ℝ → ℝ := fun n ↦ amrLampertiCutoff N ε σ Rb (δn n)
  have hFn_ito : ∀ n, IsItoProcess ℱ W P (fun t ω ↦ Fn n (X t ω))
      (fun t ω ↦ deriv (Fn n) (X t ω) * amrDrift N μ γ β ε (X t ω) +
        (1 / 2) * deriv (deriv (Fn n)) (X t ω) * (amrVolatility N ε σ (X t ω)) ^ 2)
      (fun t ω ↦ deriv (Fn n) (X t ω) * amrVolatility N ε σ (X t ω)) :=
    fun n ↦ hX.comp_contDiff (contDiff_amrLampertiCutoff hRb (div_pos hN (by positivity)))
  let Hn : ℕ → ℝ≥0 → Ω → ℝ := fun n s ω ↦ deriv (Fn n) (X s ω) * amrVolatility N ε σ (X s ω)
  have hHn_loc : ∀ n, LocallyBrownianIntegrable ℱ P (Hn n) :=
    fun n ↦ (hFn_ito n).locallyBrownianIntegrable_diff
  have hloc_rat : ∀ᵐ ω ∂P, ∀ (n : ℕ) (q : ℚ), 0 ≤ q →
      (∀ s ∈ Ioc 0 (q : ℝ).toNNReal, Hn n s ω = 1) →
      hW.localItoIntegral (Hn n) (q : ℝ).toNNReal ω = W (q : ℝ).toNNReal ω := by
    rw [ae_all_iff]; intro n; rw [ae_all_iff]; intro q
    by_cases hq : 0 ≤ q
    · filter_upwards [hW.localItoIntegral_eq_itoIntegral_on_event_ae hX.ae_continuous_W
          (hHn_loc n) brownianIntegrable_one (q : ℝ).toNNReal,
        hW.itoIntegral_one_indist hX.ae_continuous_W] with ω hev h1W _ hcond
      exact (hev hcond).trans (h1W (q : ℝ).toNNReal)
    · exact .of_forall fun _ hq' ↦ (hq hq').elim
  filter_upwards [hXI, hX0, hX.ae_continuous_X, hX.ae_continuous_W, hW.eval_zero_ae_eq_zero,
    ae_all_iff.mpr (fun n ↦ (hFn_ito n).eq_indist),
    ae_all_iff.mpr (fun n ↦ hW.ae_continuous_localItoIntegral hX.ae_continuous_W (hHn_loc n)),
    ae_all_iff.mpr (fun n ↦ hW.localItoIntegral_zero_time_ae_eq hX.ae_continuous_W (hHn_loc n)),
    hloc_rat] with ω hωI hω0 hcX hcW hW0 hFn_eq hc_loc hz_loc hrat T
  obtain ⟨hx0_nn, hxT_lt⟩ := hωI T
  refine ⟨?_, hxT_lt⟩
  by_contra hnot_pos
  have hXT0 : X T ω = 0 := le_antisymm (not_lt.mp hnot_pos) hx0_nn
  let Z : Set ℝ≥0 := {t ∈ Icc 0 T | X t ω = 0}
  have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1.1⟩
  let tstar : ℝ≥0 := sInf Z
  have htstar_mem : tstar ∈ Z :=
    (isClosed_Icc.inter (isClosed_eq hcX continuous_const)).csInf_mem
      ⟨T, ⟨zero_le, le_rfl⟩, hXT0⟩ hZ_bdd
  have htstar_pos : 0 < tstar := lt_of_le_of_ne zero_le fun h0 ↦ hω0.1.ne' (h0 ▸ htstar_mem.2)
  have hpos_before : ∀ s < tstar, X s ω ∈ Ioo 0 N := fun s hs ↦
    ⟨lt_of_le_of_ne (hωI s).1 fun h0 ↦ (not_le_of_gt hs)
      (csInf_le hZ_bdd ⟨⟨zero_le, hs.le.trans htstar_mem.1.2⟩, h0.symm⟩), (hωI s).2⟩
  let bt := amrReducedDrift N μ γ β ε σ Rb
  have hbt_lip := locallyLipschitz_amrReducedDrift (μ := μ) (γ := γ) (β := β) hN hε hσ hRb
  let y₀ : ℝ := amrLamperti N ε σ Rb (X 0 ω)
  let Y : ℝ≥0 → ℝ := localAdditiveSDESolution bt y₀ (fun u ↦ W u ω)
  have hY_sol : SolvesPathwiseAdditiveSDE bt y₀ (fun u ↦ W u ω) Y :=
    solvesPathwiseAdditiveSDE_localAdditiveSDESolution_of_bddAbove_bddBelow_Iic hbt_lip
      ⟨β / σ + (σ / 2) * (3 * N + ε * N ^ 2), amrReducedDrift_le hN hμ hγ hε hσ hRb⟩
      (exists_lower_bound_amrReducedDrift_Iic hN hμ hγ hε hσ hRb) y₀ hcW
  let Ψ := boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) Rb
  have heq_before : ∀ t₁ < tstar, X t₁ ω = Ψ (Y t₁) := fun t₁ ht₁ ↦ by
    have hK_ne : (Icc (0 : ℝ≥0) t₁).Nonempty := ⟨0, le_rfl, zero_le⟩
    obtain ⟨s_min, hs_min, hmin_le⟩ := isCompact_Icc.exists_isMinOn hK_ne hcX.continuousOn
    obtain ⟨s_max, hs_max, hmax_ge⟩ := isCompact_Icc.exists_isMaxOn hK_ne hcX.continuousOn
    let η : ℝ := min (X s_min ω) (N - X s_max ω)
    have hη_pos : 0 < η := lt_min (hpos_before s_min (hs_min.2.trans_lt ht₁)).1
      (sub_pos.mpr (hpos_before s_max (hs_max.2.trans_lt ht₁)).2)
    obtain ⟨n, hn⟩ := exists_nat_gt (N / η)
    have hδn_lt : δn n < η := by
      dsimp [δn]; rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ hη_pos).mp (hn.trans (by linarith : (n : ℝ) < (n : ℝ) + 3))]
    have hmem_δn : ∀ s ≤ t₁, X s ω ∈ Ioo (δn n) (N - δn n) := fun s hs ↦ by
      have h1 : δn n < N - X s_max ω := hδn_lt.trans_le (min_le_right _ _)
      have h2 : X s ω ≤ X s_max ω := hmax_ge ⟨zero_le, hs⟩
      exact ⟨(hδn_lt.trans_le (min_le_left _ _)).trans_le (hmin_le ⟨zero_le, hs⟩), by linarith⟩
    have hev_on : ∀ s ≤ t₁,
        Fn n (X s ω) = amrLamperti N ε σ Rb (X s ω) ∧
        deriv (Fn n) (X s ω) = deriv (amrLamperti N ε σ Rb) (X s ω) ∧
        deriv (deriv (Fn n)) (X s ω) = deriv (deriv (amrLamperti N ε σ Rb)) (X s ω) := fun s hs ↦ by
      have hev := amrLampertiCutoff_eventuallyEq_of_mem_Ioo (ε := ε) (σ := σ) hRb (hmem_δn s hs)
      have hev' : deriv (Fn n) =ᶠ[𝓝 (X s ω)] deriv (amrLamperti N ε σ Rb) :=
        eventually_of_mem (isOpen_Ioo.mem_nhds (hmem_δn s hs)) fun _ hz ↦
          (amrLampertiCutoff_eventuallyEq_of_mem_Ioo hRb hz).deriv_eq
      exact ⟨hev.self_of_nhds, hev.deriv_eq, hev'.deriv_eq⟩
    have hstoch_eq : ∀ r ≤ t₁, hW.localItoIntegral (Hn n) r ω = W r ω := fun r hr ↦ by
      rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ r) with rfl | hr_pos
      · exact (hz_loc n).trans hW0.symm
      · by_contra hne
        let d : ℝ := |hW.localItoIntegral (Hn n) r ω - W r ω|
        obtain ⟨δr, hδr_pos, hball⟩ := Metric.mem_nhds_iff.mp
          (((hc_loc n).sub hcW).continuousAt.preimage_mem_nhds
            (Metric.ball_mem_nhds _ (abs_pos.mpr (sub_ne_zero.mpr hne))))
        obtain ⟨q, hqa, hqr⟩ := exists_rat_btwn
          (max_lt (NNReal.coe_pos.mpr hr_pos) (by linarith : (r : ℝ) - δr / 2 < (r : ℝ)))
        have hq_nn : 0 ≤ q := Rat.cast_nonneg.mp ((le_max_left 0 _).trans_lt hqa).le
        let tq : ℝ≥0 := (q : ℝ).toNNReal
        have htq_coe : (tq : ℝ) = (q : ℝ) := Real.coe_toNNReal _ (Rat.cast_nonneg.mpr hq_nn)
        have htq_le : tq ≤ t₁ := (NNReal.coe_le_coe.mp (htq_coe.trans_le hqr.le)).trans hr
        have hHn_one : ∀ s ∈ Ioc 0 tq, Hn n s ω = 1 := fun s hs ↦ by
          have hs_t₁ : s ≤ t₁ := hs.2.trans htq_le
          have hs_Ioo : X s ω ∈ Ioo 0 N := hpos_before s (hs_t₁.trans_lt ht₁)
          simp only [Hn, (hev_on s hs_t₁).2.1, (deriv_and_second_amrLamperti hN hε hσ hRb hs_Ioo).1]
          exact inv_mul_cancel₀ (amrVolatility_pos hε hσ hs_Ioo).ne'
        have hq_eq : hW.localItoIntegral (Hn n) tq ω - W tq ω = 0 :=
          sub_eq_zero.mpr (hrat n q hq_nn hHn_one)
        have htq_ball : tq ∈ Metric.ball r δr := by
          rw [Metric.mem_ball, NNReal.dist_eq, htq_coe, abs_lt]
          exact ⟨by linarith [le_max_right (0 : ℝ) ((r : ℝ) - δr / 2)], by linarith⟩
        have hlt_d := hball htq_ball
        simp only [mem_preimage, Pi.sub_apply, Metric.mem_ball, Real.dist_eq, hq_eq, zero_sub,
          abs_neg] at hlt_d
        exact lt_irrefl d hlt_d
    let Z₁ : ℝ → ℝ := fun r ↦ amrLamperti N ε σ Rb (X (min r.toNNReal t₁) ω)
    have hZ₁_cont : Continuous Z₁ :=
      (contDiffOn_amrLamperti (N := N) (ε := ε) (σ := σ) hRb 1).continuousOn.comp_continuous
        (hcX.comp (continuous_real_toNNReal.min continuous_const))
        fun _ ↦ hpos_before _ ((min_le_right _ _).trans_lt ht₁)
    have hZ₁_eq : ∀ r ∈ Icc (0 : ℝ) (t₁ : ℝ),
        Z₁ r = y₀ + (∫ u in (0 : ℝ)..r, bt (Z₁ u)) + (W r.toNNReal ω - W 0 ω) :=
      fun r ⟨hr0, hrt₁⟩ ↦ by
        let nr : ℝ≥0 := r.toNNReal
        have hnr_le : nr ≤ t₁ := Real.toNNReal_le_iff_le_coe.mpr hrt₁
        have hdr_eq : ∫ s in Ioc 0 nr,
            (deriv (Fn n) (X s ω) * amrDrift N μ γ β ε (X s ω) +
              (1 / 2) * deriv (deriv (Fn n)) (X s ω) * (amrVolatility N ε σ (X s ω)) ^ 2)
            ∂nnvolume = ∫ u in (0 : ℝ)..r, bt (Z₁ u) := by
          rw [← Real.coe_toNNReal r hr0, ← setIntegral_Ioc_nnvolume_eq_intervalIntegral_toNNReal nr
            (fun s ↦ bt (amrLamperti N ε σ Rb (X (min s t₁) ω)))]
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
          have hs_le : s ≤ t₁ := hs.2.trans hnr_le
          rw [min_eq_left hs_le, (hev_on s hs_le).2.1, (hev_on s hs_le).2.2]
          exact drift_comp_amrLamperti_eq hN hε hσ hRb (hpos_before s (hs_le.trans_lt ht₁))
        have heq_nr := hFn_eq n nr
        dsimp only [Hn] at hstoch_eq
        rw [(hev_on nr hnr_le).1, (hev_on 0 zero_le).1, hdr_eq, hstoch_eq nr hnr_le] at heq_nr
        dsimp only [Z₁, y₀]
        rw [show r.toNNReal = nr from rfl, min_eq_left hnr_le, heq_nr, hW0, sub_zero]
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (t₁ : ℝ)))
      |>.exists_bound_of_continuousOn hZ₁_cont.continuousOn
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) t₁))
      |>.exists_bound_of_continuousOn hY_sol.continuous.continuousOn
    obtain ⟨K, hK⟩ := LocallyLipschitz.lipschitzOnWith_of_isCompact hbt_lip
      (isCompact_Icc : IsCompact (Icc (-max M₁ M₂) (max M₁ M₂)))
    let diff : ℝ → ℝ := fun r ↦ |Z₁ r - Y r.toNNReal|
    have hdiff_cont : Continuous diff :=
      (hZ₁_cont.sub (hY_sol.continuous.comp continuous_real_toNNReal)).abs
    have hbtZ_cont : Continuous (fun u ↦ bt (Z₁ u)) := hbt_lip.continuous.comp hZ₁_cont
    have hbtY_cont : Continuous (fun u : ℝ ↦ bt (Y u.toNNReal)) :=
      hbt_lip.continuous.comp (hY_sol.continuous.comp continuous_real_toNNReal)
    have hdiff_le : ∀ r ∈ Icc (0 : ℝ) (t₁ : ℝ),
        diff r ≤ 0 + (K : ℝ) * ∫ u in (0 : ℝ)..r, diff u := fun r ⟨hr0, hrt₁⟩ ↦ by
      have hYr := hY_sol.eq_at r.toNNReal; rw [Real.coe_toNNReal r hr0] at hYr
      have hsub_eq : Z₁ r - Y r.toNNReal = ∫ u in (0 : ℝ)..r, (bt (Z₁ u) - bt (Y u.toNNReal)) := by
        linarith [hZ₁_eq r ⟨hr0, hrt₁⟩, intervalIntegral.integral_sub
          (hbtZ_cont.intervalIntegrable (μ := volume) 0 r)
          (hbtY_cont.intervalIntegrable (μ := volume) 0 r)]
      calc diff r = |∫ u in (0 : ℝ)..r, (bt (Z₁ u) - bt (Y u.toNNReal))| := congrArg abs hsub_eq
        _ ≤ ∫ u in (0 : ℝ)..r, |bt (Z₁ u) - bt (Y u.toNNReal)| :=
            intervalIntegral.abs_integral_le_integral_abs hr0
        _ ≤ ∫ u in (0 : ℝ)..r, (K : ℝ) * diff u := by
            refine intervalIntegral.integral_mono_on hr0
              ((hbtZ_cont.sub hbtY_cont).abs.intervalIntegrable 0 r)
              ((hdiff_cont.const_mul (K : ℝ)).intervalIntegrable 0 r) fun u hu ↦ ?_
            have hu_mem : u ∈ Icc (0 : ℝ) (t₁ : ℝ) := ⟨hu.1, hu.2.trans hrt₁⟩
            have hZu_bd : Z₁ u ∈ Icc (-max M₁ M₂) (max M₁ M₂) :=
              abs_le.mp ((Real.norm_eq_abs _ ▸ hM₁ u hu_mem).trans (le_max_left M₁ M₂))
            have hYu_bd : Y u.toNNReal ∈ Icc (-max M₁ M₂) (max M₁ M₂) :=
              abs_le.mp ((Real.norm_eq_abs _ ▸ hM₂ u.toNNReal
                ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hu_mem.2⟩).trans (le_max_right M₁ M₂))
            simpa only [Real.dist_eq] using hK.dist_le_mul (Z₁ u) hZu_bd (Y u.toNNReal) hYu_bd
        _ = 0 + (K : ℝ) * ∫ u in (0 : ℝ)..r, diff u := by
            rw [intervalIntegral.integral_const_mul, zero_add]
    have hdiff_t₁_le := TauCeti.le_mul_exp_of_le_add_mul_integral
      hdiff_cont.continuousOn K.coe_nonneg hdiff_le (t₁ : ℝ) ⟨t₁.coe_nonneg, le_rfl⟩
    have hZ_eq_Y : amrLamperti N ε σ Rb (X t₁ ω) = Y t₁ := by
      have h0 : diff (t₁ : ℝ) = 0 := le_antisymm (by simpa using hdiff_t₁_le) (abs_nonneg _)
      dsimp only [Z₁, diff] at h0; rw [Real.toNNReal_coe, min_self] at h0
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    have ht₁_Ioo : X t₁ ω ∈ Ioo 0 N := hpos_before t₁ ht₁
    rw [← hZ_eq_Y, ← lampertiTransform_amrVolatility_eq hN hε hσ hRb ht₁_Ioo]
    exact (boundedIntervalLampertiInv_lampertiTransform hRb
      (contDiffOn_amrVolatility hε 1).continuousOn
      (fun _ hu ↦ amrVolatility_pos hε hσ hu) ht₁_Ioo).symm
  let sk : ℕ → ℝ≥0 := fun k ↦ tstar * (((k : ℝ≥0) + 1) / ((k : ℝ≥0) + 2))
  have hsk_lt : ∀ k, sk k < tstar := fun k ↦ by
    have hq_lt : ((k : ℝ≥0) + 1) / ((k : ℝ≥0) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_self (k + 1))
    simpa [sk] using mul_lt_mul_of_pos_left hq_lt htstar_pos
  have hsk_lim : Tendsto sk atTop (𝓝 tstar) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ (tstar : ℝ) * (1 - ((k : ℝ) + 2)⁻¹)) atTop (𝓝 (tstar : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (tstar : ℝ))).mul
        ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    refine NNReal.tendsto_coe.mp (h1.congr fun k ↦ ?_)
    have hd : (k : ℝ) + 2 ≠ 0 := by positivity
    simp only [sk, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one, NNReal.coe_ofNat]
    field_simp [hd]; ring
  have hΨ_cont : Continuous Ψ :=
    continuous_boundedIntervalLampertiInv hRb (contDiffOn_amrVolatility hε 1).continuousOn
      (fun _ hu ↦ amrVolatility_pos hε hσ hu)
      (tendsto_lampertiTransform_amrVolatility_nhdsGT_zero hN hε hσ hRb)
      (tendsto_lampertiTransform_amrVolatility_nhdsLT_N hN hε hσ hRb)
  have hXtstar_eq : X tstar ω = Ψ (Y tstar) :=
    tendsto_nhds_unique (hcX.continuousAt.tendsto.comp hsk_lim)
      (((hΨ_cont.comp hY_sol.continuous).continuousAt.tendsto.comp hsk_lim).congr
        fun k ↦ (heq_before (sk k) (hsk_lt k)).symm)
  have hΨ_pos := (boundedIntervalLampertiInv_mem_Ioo hRb (amrVolatility N ε σ) (Y tstar)).1
  linarith [htstar_mem.2]

/-- **Theorem 3.5 (Stochastic Invariance and Uniqueness, `main.tex:289-296`)**: for any initial
resistant population `R₀ ∈ (0, N)`, the stochastic AMR model `\eqref{model-stoc}` admits a global
`(0, N)`-invariant Brownian Itô solution (both canonically via `ExistsSDESolutionOn` and strongly on
every continuous-path filtered Brownian space), and every `[0, N)`-valued Itô solution starting
almost surely at `R₀` remains strictly inside `(0, N)` for all `t ≥ 0` almost surely and is unique
up to `P`-indistinguishability. -/
theorem stoch_invariance.{u} {N μ γ β ε σ R₀ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ) (hR₀ : R₀ ∈ Ioo 0 N) :
    ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ioo 0 N) R₀ ∧
    (∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {W : ℝ≥0 → Ω → ℝ},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (fun t ↦ W t ω)) →
      ∃ R : ℝ≥0 → Ω → ℝ, (∀ t ω, R t ω ∈ Ioo 0 N) ∧ (∀ ω, R 0 ω = R₀) ∧
        IsItoProcess ℱ W P R (fun t ω ↦ amrDrift N μ γ β ε (R t ω))
          (fun t ω ↦ amrVolatility N ε σ (R t ω))) ∧
    (∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
      {W R₁ R₂ : ℝ≥0 → Ω → ℝ},
      IsItoProcess ℱ W P R₁ (fun t ω ↦ amrDrift N μ γ β ε (R₁ t ω))
        (fun t ω ↦ amrVolatility N ε σ (R₁ t ω)) →
      IsItoProcess ℱ W P R₂ (fun t ω ↦ amrDrift N μ γ β ε (R₂ t ω))
        (fun t ω ↦ amrVolatility N ε σ (R₂ t ω)) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₁ t ω ∈ Ico 0 N) → (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₂ t ω ∈ Ico 0 N) →
      (∀ᵐ ω ∂P, R₁ 0 ω = R₀) → (∀ᵐ ω ∂P, R₂ 0 ω = R₀) →
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₁ t ω ∈ Ioo 0 N) ∧ R₁ ≡ᵐ[P] R₂) := by
  refine ⟨existsSDESolutionOn_amr_Ioo hN hμ hγ hε hσ hR₀, ?_, ?_⟩
  · intro Ω mΩ ℱ P W hW hW_cont
    obtain ⟨R, hR_mem, hR_zero, -, hR_ito⟩ :=
      stoch_invariance_on_driver hW hW_cont hN hμ hγ hε hσ hR₀
    exact ⟨R, hR_mem, hR_zero, hR_ito⟩
  · intro Ω mΩ ℱ P W R₁ R₂ hR₁ hR₂ hR₁_Ico hR₂_Ico hR₁0 hR₂0
    have hR₁_Ioo :=
      stoch_mem_Ioo_of_mem_Ico hN hμ hγ hε hσ hR₁ hR₁_Ico (hR₁0.mono fun _ h ↦ h ▸ hR₀)
    have hR₂_Ioo :=
      stoch_mem_Ioo_of_mem_Ico hN hμ hγ hε hσ hR₂ hR₂_Ico (hR₂0.mono fun _ h ↦ h ▸ hR₀)
    have h0_eq : R₁ 0 =ᵐ[P] R₂ 0 := hR₁0.mp (hR₂0.mono fun _ h2 h1 ↦ h1.trans h2.symm)
    exact ⟨hR₁_Ioo, stoch_pathwise_uniqueness_Ioo hN hε hσ hR₁ hR₂ hR₁_Ioo hR₂_Ioo h0_eq⟩

end InvarianceAndUniqueness

/-! ### 3. Asymptotic Stability in Probability of `R = 0` (Theorem 3.6) -/

section AsymptoticStabilityInProb

private lemma ofReal_one_sub_le_measure_of_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {r : ℝ} (hr : r ∈ Ioo 0 1)
    {E B : Set Ω} (hsub : Eᶜ ⊆ B) (hB : P B ≤ ENNReal.ofReal r) :
    ENNReal.ofReal (1 - r) ≤ P E := by
  have huniv : (1 : ℝ≥0∞) ≤ P E + ENNReal.ofReal r :=
    (measure_univ.symm.trans_le (MeasureTheory.measure_univ_le_add_compl E)).trans
      (add_le_add le_rfl ((measure_mono hsub).trans hB))
  have h1 : (1 : ℝ≥0∞) = ENNReal.ofReal (1 - r) + ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_add (by linarith [hr.2]) hr.1.le, sub_add_cancel, ENNReal.ofReal_one]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp (h1 ▸ huniv)

private lemma exists_brownian_linear_drift_sup_bound.{u} {κ r : ℝ} (hκ : 0 < κ)
    (hr : r ∈ Ioo 0 1) :
    ∃ M > 0, ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
      {P : Measure Ω} [IsProbabilityMeasure P] {W : ℝ≥0 → Ω → ℝ},
      IsFilteredPreBrownianReal ℱ W P → (∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) →
      P {ω | ¬ ∀ t : ℝ≥0, (W t ω - W 0 ω) - κ * (t : ℝ) < M} ≤ ENNReal.ofReal r := by
  have hr_pos : 0 < r := hr.1
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).eventually_gt_atTop
    (32 / (κ ^ 2 * r))).exists
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have htail_lt : 16 / (κ ^ 2 * (2 : ℝ) ^ K) < r / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ (by positivity : 0 < κ ^ 2 * r)).mp hK]
  let M : ℝ := max 1 (Real.sqrt (8 * (2 : ℝ) ^ K / r) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hhead_lt : 4 * (2 : ℝ) ^ K / M ^ 2 < r / 2 := by
    have hsq_gt : 8 * (2 : ℝ) ^ K / r < M ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm.trans_lt
        ((sq_lt_sq₀ (Real.sqrt_nonneg _) hM_pos.le).mpr
          ((lt_add_one _).trans_le (le_max_right 1 _)))
    rw [div_lt_iff₀ (sq_pos_of_pos hM_pos)]; linarith [(div_lt_iff₀ hr_pos).mp hsq_gt]
  refine ⟨M, hM_pos, fun {Ω mΩ ℱ P _ W} hW hc ↦ ?_⟩
  have h1_bi : BrownianIntegrable ℱ P 1 := brownianIntegrable_one
  let I : ℝ≥0 → Ω → ℝ := hW.itoIntegral 1
  have hM_mart : Martingale I ℱ P := hW.martingale_itoIntegral hc h1_bi
  have hI_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ I t ω) := hW.ae_continuous_itoIntegral hc h1_bi
  have hI_lp : ∀ T : ℝ≥0, MemLp (I T) 2 P := hW.memLp_itoIntegral hc h1_bi
  have hI_sq : ∀ T : ℝ≥0, ∫ ω, (I T ω) ^ 2 ∂P ≤ (T : ℝ) := fun T ↦ by
    rw [hW.integral_sq_itoIntegral hc h1_bi T]
    simpa using h1_bi.integral_sq_timeMeasure_prod_le_of_ae_bound zero_le_one
      (.of_forall fun _ _ ↦ by norm_num) T
  let S : ℝ≥0 → Ω → ℝ := fun T ω ↦ sSup ((fun t ↦ |I t ω|) '' Icc 0 T)
  have hdoob : ∀ (T : ℝ≥0) {a : ℝ}, 0 < a →
      P {ω | a ≤ S T ω} ≤ ENNReal.ofReal (4 * (T : ℝ) / a ^ 2) := fun T {a} ha ↦ by
    have hS_lp : MemLp (S T) 2 P := hM_mart.memLp_sSup_abs_Icc hI_cont T (hI_lp T)
    have hS_nn : ∀ ω, 0 ≤ S T ω := fun ω ↦ Real.sSup_nonneg fun _ ⟨_, _, hy⟩ ↦ hy ▸ abs_nonneg _
    have hA_eq : {ω | a ≤ S T ω} = {ω | a ^ 2 ≤ (S T ω) ^ 2} :=
      Set.ext fun ω ↦ (sq_le_sq₀ ha.le (hS_nn ω)).symm
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (.of_forall fun ω ↦ sq_nonneg (S T ω)) hS_lp.integrable_sq (a ^ 2)
    have hint_le : ∫ ω, (S T ω) ^ 2 ∂P ≤ 4 * (T : ℝ) :=
      (hM_mart.integral_sq_sSup_abs_Icc_le hI_cont T (hI_lp T)).trans
        (mul_le_mul_of_nonneg_left (hI_sq T) (by norm_num))
    rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
    exact ENNReal.ofReal_le_ofReal
      (hA_eq ▸ (le_div_iff₀' (sq_pos_of_pos ha)).mpr (hmk.trans hint_le))
  let E₀ : Set Ω := {ω | Continuous (fun t ↦ I t ω) ∧ ∀ t : ℝ≥0, I t ω = W t ω - W 0 ω}
  have hE₀_null : P E₀ᶜ = 0 := ae_iff.mp <| by
    filter_upwards [hI_cont, hW.itoIntegral_one_indist hc, hW.eval_zero_ae_eq_zero]
      with _ hcI hIW hW0
    exact ⟨hcI, fun t ↦ by simp only [I, hIW t, hW0, sub_zero]⟩
  let B₀ : Set Ω := {ω | M ≤ S ((2 : ℝ≥0) ^ K) ω}
  let Bt : ℕ → Set Ω := fun j ↦ {ω | κ * (2 : ℝ) ^ (K + j) ≤ S ((2 : ℝ≥0) ^ (K + j + 1)) ω}
  have hsub : {ω | ¬ ∀ t : ℝ≥0, (W t ω - W 0 ω) - κ * (t : ℝ) < M} ⊆
      E₀ᶜ ∪ (B₀ ∪ ⋃ j : ℕ, Bt j) := fun ω hbad ↦ by
    by_cases hωE : ω ∈ E₀
    · right; push Not at hbad; obtain ⟨t, ht⟩ := hbad; obtain ⟨hcI, hIW⟩ := hωE
      have hIt_ge : M + κ * (t : ℝ) ≤ |I t ω| :=
        (by linarith [hIW t] : M + κ * (t : ℝ) ≤ I t ω).trans (le_abs_self _)
      by_cases htK : t ≤ (2 : ℝ≥0) ^ K
      · exact Or.inl <| (by linarith [mul_nonneg hκ.le t.coe_nonneg] : M ≤ M + κ * (t : ℝ)).trans
          (hIt_ge.trans (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨t, ⟨zero_le, htK⟩, rfl⟩))
      · right
        have ht_gt : (2 : ℝ) ^ K < (t : ℝ) := by exact_mod_cast not_le.mp htK
        let m : ℕ := ⌊(t : ℝ)⌋₊
        let k : ℕ := Nat.log 2 m
        have hm_ge : 2 ^ K ≤ m := Nat.le_floor (by exact_mod_cast ht_gt.le)
        have hm_ne : m ≠ 0 := Nat.ne_zero_of_lt (lt_of_lt_of_le (pow_pos (by decide) K) hm_ge)
        have hk_ge : K ≤ k := Nat.le_log_of_pow_le one_lt_two hm_ge
        have hk_low : (2 : ℝ) ^ k ≤ (t : ℝ) :=
          (by exact_mod_cast Nat.pow_log_le_self 2 hm_ne : (2 ^ k : ℝ) ≤ (m : ℝ)).trans
            (Nat.floor_le t.coe_nonneg)
        have hk_high : t ≤ (2 : ℝ≥0) ^ (k + 1) := by
          have h1 : m + 1 ≤ 2 ^ (k + 1) := Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self one_lt_two m)
          exact NNReal.coe_le_coe.mp
            ((Nat.lt_floor_add_one (t : ℝ)).le.trans (by exact_mod_cast h1))
        refine mem_iUnion.mpr ⟨k - K, ?_⟩
        dsimp only [Bt]; rw [Nat.add_sub_of_le hk_ge]
        exact (by nlinarith : κ * (2 : ℝ) ^ k ≤ M + κ * (t : ℝ)).trans (hIt_ge.trans
          (le_csSup (isCompact_Icc.image hcI.abs).bddAbove ⟨t, ⟨zero_le, hk_high⟩, rfl⟩))
    · exact Or.inl hωE
  have hPB₀ : P B₀ ≤ ENNReal.ofReal (r / 2) :=
    (hdoob ((2 : ℝ≥0) ^ K) hM_pos).trans <| ENNReal.ofReal_le_ofReal <|
      (by simp : (((2 : ℝ≥0) ^ K : ℝ≥0) : ℝ) = (2 : ℝ) ^ K) ▸ hhead_lt.le
  have hPBt : ∀ j : ℕ,
      P (Bt j) ≤ ENNReal.ofReal (8 / (κ ^ 2 * (2 : ℝ) ^ K)) * (2⁻¹ : ℝ≥0∞) ^ j := fun j ↦ by
    have h1 := hdoob ((2 : ℝ≥0) ^ (K + j + 1)) (by positivity : 0 < κ * (2 : ℝ) ^ (K + j))
    have hrew : 4 * (((2 : ℝ≥0) ^ (K + j + 1) : ℝ≥0) : ℝ) / (κ * (2 : ℝ) ^ (K + j)) ^ 2 =
        (8 / (κ ^ 2 * (2 : ℝ) ^ K)) * (2⁻¹ : ℝ) ^ j := by
      push_cast; rw [pow_add, pow_add, pow_one, inv_pow]
      field_simp [hκ.ne', pow_ne_zero K two_ne_zero, pow_ne_zero j two_ne_zero]; ring
    rwa [hrew, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat] at h1
  have hP_tail : P (⋃ j : ℕ, Bt j) ≤ ENNReal.ofReal (r / 2) := by
    calc P (⋃ j : ℕ, Bt j) ≤ ∑' j : ℕ, P (Bt j) := measure_iUnion_le Bt
      _ ≤ ∑' j : ℕ, ENNReal.ofReal (8 / (κ ^ 2 * (2 : ℝ) ^ K)) * (2⁻¹ : ℝ≥0∞) ^ j :=
          tsum_le_tsum hPBt
      _ = ENNReal.ofReal (16 / (κ ^ 2 * (2 : ℝ) ^ K)) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
      _ ≤ ENNReal.ofReal (r / 2) := ENNReal.ofReal_le_ofReal htail_lt.le
  calc P {ω | ¬ ∀ t : ℝ≥0, (W t ω - W 0 ω) - κ * (t : ℝ) < M}
      ≤ P (E₀ᶜ ∪ (B₀ ∪ ⋃ j : ℕ, Bt j)) := measure_mono hsub
    _ ≤ P E₀ᶜ + P (B₀ ∪ ⋃ j : ℕ, Bt j) := measure_union_le _ _
    _ ≤ 0 + (P B₀ + P (⋃ j : ℕ, Bt j)) := by rw [hE₀_null]; gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (r / 2) + ENNReal.ofReal (r / 2) := by rw [zero_add]; gcongr
    _ = ENNReal.ofReal r := by rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]

private lemma stoch_stability_event_bound.{u} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : stochThreshold N μ γ β σ < 1) {ε₀ r : ℝ} (hε₀ : 0 < ε₀) (hr : r ∈ Ioo 0 1) :
    ∃ δ > 0, ∀ x₀ ∈ Ico 0 N, |x₀ - 0| < δ →
      ExistsSDESolutionOn (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ico 0 N) x₀ ∧
      ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        [IsProbabilityMeasure P] {W X : ℝ≥0 → Ω → ℝ},
        IsItoProcess ℱ W P X (fun t ω ↦ amrDrift N μ γ β ε (X t ω))
          (fun t ω ↦ amrVolatility N ε σ (X t ω)) →
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω ∈ Ico 0 N) → (∀ᵐ ω ∂P, X 0 ω = x₀) →
        ENNReal.ofReal (1 - r) ≤
          P {ω | (∀ t : ℝ≥0, |X t ω - 0| < ε₀) ∧ Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)} := by
  let Rb : ℝ := N / 2
  have hRb : Rb ∈ Ioo 0 N := ⟨by dsimp [Rb]; linarith, by dsimp [Rb]; linarith⟩
  let bt := amrReducedDrift N μ γ β ε σ Rb
  have hbt_cont : Continuous bt := (contDiff_amrReducedDrift hN hε hσ hRb).continuous
  have hgm : 0 < γ + μ := by linarith
  let κ : ℝ := (γ + μ) * (1 - stochThreshold N μ γ β σ) / (2 * σ * N)
  have hκ_pos : 0 < κ := div_pos (mul_pos hgm (sub_pos.mpr hK)) (by positivity)
  have hL_lt : (γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N) < -κ := by
    have hrew : (γ + μ) * (stochThreshold N μ γ β σ - 1) / (σ * N) = -2 * κ := by
      dsimp [κ]; field_simp [hσ.ne', hN.ne']; ring
    linarith
  obtain ⟨A, hA⟩ := eventually_atBot.mp
    ((tendsto_amrReducedDrift_atBot (β := β) hN hμ hγ hε hσ hRb).eventually
      (isOpen_Iio.mem_nhds hL_lt))
  obtain ⟨M, hM_pos, hBM_bound⟩ := exists_brownian_linear_drift_sup_bound.{u} hκ_pos hr
  let r_cap : ℝ := min (ε₀ / 2) (N / 2)
  have hr_cap_mem : r_cap ∈ Ioo 0 N :=
    ⟨lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩
  have hr_cap_lt : r_cap < ε₀ := (min_le_left _ _).trans_lt (by linarith)
  let B_tgt : ℝ := min A (amrLamperti N ε σ Rb r_cap) - 1
  have hBA : B_tgt < A := (sub_lt_self _ zero_lt_one).trans_le (min_le_left _ _)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := Metric.mem_nhdsWithin_iff.mp
    ((tendsto_amrLamperti_nhdsGT_zero ε hN hσ hRb).eventually_lt_atBot (B_tgt - M))
  let δ : ℝ := min δ₁ r_cap
  refine ⟨δ, lt_min hδ₁_pos hr_cap_mem.1, fun x₀ hx₀ hx₀_lt ↦
    ⟨existsSDESolutionOn_amr_Ico hN hμ hγ hε hσ hx₀, ?_⟩⟩
  intro Ω mΩ ℱ P _ W X hX hXI hX0
  rcases hx₀.1.eq_or_lt with rfl | hx₀_pos
  · have hz_null : P {ω | ¬ ∀ t : ℝ≥0, X t ω = 0} = 0 :=
      ae_iff.mp (stoch_eq_zero_of_zero hN hε hX hXI hX0)
    exact ofReal_one_sub_le_measure_of_compl_le (B := {ω | ¬ ∀ t : ℝ≥0, X t ω = 0}) hr
      (fun _ hnot hzero ↦ hnot ⟨fun t ↦ by simp [hzero t, hε₀],
        tendsto_const_nhds.congr fun t ↦ (hzero t).symm⟩) (hz_null.le.trans zero_le)
  · have hx₀_Ioo : x₀ ∈ Ioo 0 N := ⟨hx₀_pos, hx₀.2⟩
    have hx₀_abs : x₀ < δ := by rwa [sub_zero, abs_of_pos hx₀_pos] at hx₀_lt
    have hy₀_lt : amrLamperti N ε σ Rb x₀ < B_tgt - M := by
      refine hδ₁_spec ⟨?_, hx₀_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx₀_pos]
      exact hx₀_abs.trans_le (min_le_left _ _)
    have hX_Ioo := stoch_mem_Ioo_of_mem_Ico hN hμ hγ hε hσ hX hXI (hX0.mono fun _ h ↦ h ▸ hx₀_Ioo)
    have hW := hX.isFilteredPreBrownian
    let y₀ : ℝ := amrLamperti N ε σ Rb x₀
    let E_ae : Set Ω := {ω | (∀ t : ℝ≥0, X t ω ∈ Ioo 0 N) ∧
      SolvesPathwiseAdditiveSDE bt y₀ (fun t ↦ W t ω) (fun t ↦ amrLamperti N ε σ Rb (X t ω)) ∧
      W 0 ω = 0 ∧ Tendsto (fun t : ℝ≥0 ↦ W t ω / (t : ℝ)) atTop (𝓝 0)}
    have hE_null : P E_aeᶜ = 0 := ae_iff.mp <| by
      filter_upwards [hX_Ioo, stoch_ae_solvesPathwiseAdditiveSDE_of_mem_Ioo hN hε hσ hRb hX hX_Ioo,
        hX0, hW.eval_zero_ae_eq_zero, hW.ae_tendsto_nnreal_div_zero hX.ae_continuous_W]
        with _ hm hsol hx0 hW0 hslln
      rw [hx0] at hsol; exact ⟨hm, hsol, hW0, hslln⟩
    let G_bad : Set Ω := {ω | ¬ ∀ t : ℝ≥0, (W t ω - W 0 ω) - κ * (t : ℝ) < M}
    have hbad_le : P (E_aeᶜ ∪ G_bad) ≤ ENNReal.ofReal r :=
      (measure_union_le _ _).trans
        (by rw [hE_null, zero_add]; exact hBM_bound hW hX.ae_continuous_W)
    refine ofReal_one_sub_le_measure_of_compl_le hr (fun ω hnot ↦ ?_) hbad_le
    by_cases hωE : ω ∈ E_ae
    · by_cases hωG : ω ∈ G_bad
      · exact Or.inr hωG
      · exfalso; apply hnot
        have hW_lt : ∀ t : ℝ≥0, (W t ω - W 0 ω) - κ * (t : ℝ) < M := not_not.mp hωG
        obtain ⟨hm, hY_sol, hW0, hslln⟩ := hωE
        let Y : ℝ≥0 → ℝ := fun t ↦ amrLamperti N ε σ Rb (X t ω)
        have hY_lt : ∀ t : ℝ≥0, Y t < y₀ + M := fun T ↦ by
          by_contra hge; push Not at hge
          let D : Set ℝ≥0 := {t ∈ Icc 0 T | y₀ + M ≤ Y t}
          have hD_bdd : BddBelow D := ⟨0, fun _ ht ↦ ht.1.1⟩
          let tstar : ℝ≥0 := sInf D
          have htstar_mem : tstar ∈ D :=
            (isClosed_Icc.inter (isClosed_le continuous_const hY_sol.continuous)).csInf_mem
              ⟨T, ⟨zero_le, le_rfl⟩, hge⟩ hD_bdd
          have htstar_ne : tstar ≠ 0 := fun h0 ↦ by
            have hY0 : Y 0 = y₀ := hY_sol.apply_zero; linarith [h0 ▸ htstar_mem.2]
          have htstar_pos : 0 < (tstar : ℝ) :=
            NNReal.coe_pos.mpr (lt_of_le_of_ne zero_le htstar_ne.symm)
          have hint_le : ∫ u in (0 : ℝ)..(tstar : ℝ), bt (Y u.toNNReal) ≤ -κ * (tstar : ℝ) := by
            have hconst_int : ∫ _ in (0 : ℝ)..(tstar : ℝ), (-κ) = -κ * (tstar : ℝ) := by
              simp [mul_comm]
            rw [← hconst_int, intervalIntegral.integral_of_le htstar_pos.le,
              intervalIntegral.integral_of_le htstar_pos.le]
            refine integral_mono_ae
              ((hbt_cont.comp (hY_sol.continuous.comp continuous_real_toNNReal)).integrableOn_Ioc)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
            rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
            refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
            have hu_lt : u.toNNReal < tstar :=
              NNReal.coe_lt_coe.mp (by rw [Real.coe_toNNReal u hu.1.le]; exact hu.2)
            have hnotD : u.toNNReal ∉ D := fun hmem ↦ (not_le_of_gt hu_lt) (csInf_le hD_bdd hmem)
            have hYu_lt : Y u.toNNReal < y₀ + M :=
              lt_of_not_ge fun hle ↦ hnotD ⟨⟨zero_le, hu_lt.le.trans htstar_mem.1.2⟩, hle⟩
            exact (hA _ (by linarith)).le
          linarith [hY_sol.eq_at tstar, htstar_mem.2, hW_lt tstar]
        refine ⟨fun t ↦ ?_, ?_⟩
        · have hB_lt : B_tgt < amrLamperti N ε σ Rb r_cap :=
            (sub_lt_self _ zero_lt_one).trans_le (min_le_right _ _)
          have hlam_lt : amrLamperti N ε σ Rb (X t ω) < amrLamperti N ε σ Rb r_cap :=
            (hY_lt t).trans (by linarith)
          have hxt_lt : X t ω < r_cap := by
            by_contra hge
            exact not_le_of_gt hlam_lt
              ((strictMonoOn_amrLamperti hN hε hσ hRb).monotoneOn hr_cap_mem (hm t) (not_lt.mp hge))
          rw [sub_zero, abs_of_pos (hm t).1]; exact hxt_lt.trans hr_cap_lt
        · have hY_upper : ∀ t : ℝ≥0, Y t ≤ y₀ - κ * (t : ℝ) + W t ω := fun t ↦ by
            have hint_le : ∫ u in (0 : ℝ)..(t : ℝ), bt (Y u.toNNReal) ≤ -κ * (t : ℝ) :=
              (intervalIntegral.integral_mono_on t.coe_nonneg
                ((hbt_cont.comp (hY_sol.continuous.comp
                  continuous_real_toNNReal)).intervalIntegrable 0 (t : ℝ))
                intervalIntegrable_const
                fun u _ ↦ (hA _ ((hY_lt u.toNNReal).trans (by linarith)).le).le).trans_eq
                (by simp [mul_comm])
            linarith [hY_sol.eq_at t, hW0]
          have hlin_bot : Tendsto (fun t : ℝ≥0 ↦ y₀ - κ * (t : ℝ) + W t ω) atTop atBot := by
            have hprod := Filter.Tendsto.atTop_mul_neg (by linarith : 0 - κ < 0)
              (NNReal.tendsto_coe_atTop.mpr tendsto_id) (hslln.sub tendsto_const_nhds)
            refine ((tendsto_const_nhds (x := y₀)).add_atBot hprod).congr' ?_
            filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with t ht
            dsimp only [id_eq]; field_simp [(NNReal.coe_pos.mpr ht).ne']; ring
          have hΨ_bot : Tendsto (boundedIntervalLampertiInv 0 N (amrVolatility N ε σ) Rb)
              atBot (𝓝 0) :=
            (tendsto_lampertiInv_amrVolatility_atBot hN hε hσ hRb).mono_right nhdsWithin_le_nhds
          refine (hΨ_bot.comp (tendsto_atBot_mono hY_upper hlin_bot)).congr fun t ↦ ?_
          dsimp only [Function.comp_apply, Y]
          rw [← lampertiTransform_amrVolatility_eq hN hε hσ hRb (hm t)]
          exact boundedIntervalLampertiInv_lampertiTransform hRb
            (contDiffOn_amrVolatility hε 1).continuousOn
            (fun _ hu ↦ amrVolatility_pos hε hσ hu) (hm t)
    · exact Or.inl hωE

/-- Lyapunov stability in probability of the disease-free / plasmid-free equilibrium `R = 0` on
`[0, N)` when `stochThreshold N μ γ β σ < 1`. -/
theorem stoch_stable_in_prob.{u} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : stochThreshold N μ γ β σ < 1) :
    IsSDEStableInProb.{u} (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ico 0 N) 0 := by
  rw [isSDEStableInProb_def]
  refine ⟨isSDEEquilibrium_iff.mpr ⟨⟨le_rfl, hN⟩, amrDrift_zero N μ γ β ε,
    amrVolatility_zero N ε σ⟩, fun ε₀ hε₀ r hr ↦ ?_⟩
  obtain ⟨δ, hδ, hspec⟩ := stoch_stability_event_bound.{u} hN hμ hγ hε hσ hK hε₀ hr
  exact ⟨δ, hδ, fun x₀ hx₀ hx₀_lt ↦ let ⟨hex, hprob⟩ := hspec x₀ hx₀ hx₀_lt
    ⟨hex, fun hX hXI hX0 ↦ (hprob hX hXI hX0).trans (measure_mono fun _ h ↦ h.1)⟩⟩

/-- **Theorem 3.6 (Stochastic Asymptotic Stability in Probability, `main.tex:304-311`)**: if
$\mathcal{K}_0^s < 1$, then $R = 0$ is an asymptotically stable equilibrium point in probability of
the stochastic AMR model `\eqref{model-stoc}` on `[0, N)`. -/
theorem stoch_asymptotic_stability.{u} {N μ γ β ε σ : ℝ}
    (hN : 0 < N) (hμ : 0 < μ) (hγ : 0 ≤ γ) (hε : 0 ≤ ε) (hσ : 0 < σ)
    (hK : stochThreshold N μ γ β σ < 1) :
    IsSDEAsymptoticallyStableInProb.{u} (amrDrift N μ γ β ε) (amrVolatility N ε σ) (Ico 0 N) 0 := by
  rw [isSDEAsymptoticallyStableInProb_def]
  refine ⟨stoch_stable_in_prob.{u} hN hμ hγ hε hσ hK, fun r hr ↦ ?_⟩
  obtain ⟨δ, hδ, hspec⟩ := stoch_stability_event_bound.{u} hN hμ hγ hε hσ hK zero_lt_one hr
  exact ⟨δ, hδ, fun x₀ hx₀ hx₀_lt ↦ let ⟨hex, hprob⟩ := hspec x₀ hx₀ hx₀_lt
    ⟨hex, fun hX hXI hX0 ↦ (hprob hX hXI hX0).trans (measure_mono fun _ h ↦ h.2)⟩⟩

end AsymptoticStabilityInProb

end Papers.arxiv_2411_05235

end
end
