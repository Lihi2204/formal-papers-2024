module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yumeng Zhang, Xiaodan Shao, Hongyu Li,
   Bruno Clerckx, Rui Zhang, "Full-Space Wireless Sensing Enabled by Multi-Sector Intelligent
   Surfaces", arXiv:2406.15945 (v1), https://arxiv.org/abs/2406.15945. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.CramerRao
public import PaperLib.InformationTheory.FisherInformation.Score.ProperComplexGaussian
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import Papers.arxiv_2406_15945.PeriodicDftKronecker

import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Statistical Cramér–Rao Theory for Multi-Sector IS Self-Sensing

This module grounds Section III.A of `arXiv:2406.15945v1` in canonical `TauCeti.Probability` and
`PaperLib.InformationTheory.FisherInformation` carriers under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence & errata

* Section III.A: `\label{eq_LogL}`,
  `\label{eq_CRB_conclusion}`.
* Erratum 7 (`\label{eq_LogL}`, `arXiv:2406.15945v1`): the source prints
  $-(N_{\mathrm{I}} N_{\mathrm{S}})^2 \log(\pi \sigma^2)$ (`printedLogLikelihoodSqTypo`) instead
  of $-N_{\mathrm{I}} N_{\mathrm{S}} \log(\pi \sigma^2)$ (`logLikelihood`).
-/

public section

namespace Papers.arxiv_2406_15945

open Filter MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace Matrix ComplexConjugate Topology

/-! ### Private Algebraic, Calculus, and Measure Helpers -/

private lemma ae_eq_of_measure_eq {Ω : Type*} [MeasurableSpace Ω] {M₁ M₂ : Measure Ω}
    (hM : M₁ = M₂) {f g : Ω → ℝ} (hf : f =ᵐ[M₂] g) : f =ᵐ[M₁] g := by subst hM; exact hf

private lemma lp_norm_sq_eq_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {M₁ M₂ : Measure Ω}
    (hM : M₁ = M₂) (u₁ : Lp ℝ 2 M₁) (u₂ : Lp ℝ 2 M₂) (hu : (u₁ : Ω → ℝ) =ᵐ[M₁] u₂) :
    ‖u₁‖ ^ 2 = ‖u₂‖ ^ 2 := by subst hM; rw [Lp.ext hu]

private lemma sqrt_sq_ofReal {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ((Real.sqrt σ_sq : ℂ) ^ 2) = (σ_sq : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hσ.le]

private lemma coeFn_sum_smul_lp {Ω κ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset κ) (c : κ → ℝ) (u : κ → Lp ℝ 2 μ) :
    ((∑ k ∈ s, c k • u k : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ k ∈ s, c k * (u k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω; simpa using hω
  | insert k t hk ih =>
      simp_rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (c k • u k) (∑ j ∈ t, c j • u j),
        Lp.coeFn_smul (c k) (u k), ih] with ω ha hs ht
      rw [ha, Pi.add_apply, hs, Pi.smul_apply, smul_eq_mul, ht]

private lemma dqmRemainderSq_congr_left {Ω : Type*} [MeasurableSpace Ω]
    {M₁ M₂ N : Measure Ω} (hM : M₁ = M₂) {t : ℝ} {u₁ : Lp ℝ 2 M₁} {u₂ : Lp ℝ 2 M₂}
    (hu : (u₁ : Ω → ℝ) =ᵐ[M₁] u₂) :
    MeasureTheory.dqmRemainderSq M₁ N t u₁ = MeasureTheory.dqmRemainderSq M₂ N t u₂ := by
  subst hM; congr 1; exact Lp.ext hu

private lemma hasDirectionalScoreAt_of_hasScoreAt {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : E → Measure Ω} {θ v : E}
    {Q : ℝ → Measure Ω} {uQ : Lp ℝ 2 (Q 0)} {u : Lp ℝ 2 (P θ)}
    (hQ : InformationTheory.HasScoreAt Q 0 uQ)
    (hPQ : Q =ᶠ[𝓝 (0 : ℝ)] fun t ↦ P (θ + t • v)) (h0 : Q 0 = P θ)
    (hu : (uQ : Ω → ℝ) =ᵐ[Q 0] u) : InformationTheory.HasDirectionalScoreAt P θ v u := by
  have hQ' := InformationTheory.hasScoreAt_iff.mp hQ
  rw [InformationTheory.hasDirectionalScoreAt_iff]
  refine ⟨h0 ▸ hQ'.1, ?_, ?_⟩
  · filter_upwards [hQ'.2.1, hPQ] with t ht hpt; rw [zero_add, hpt] at ht; exact ht
  · refine hQ'.2.2.congr' ?_
    filter_upwards [nhdsWithin_le_nhds hPQ, self_mem_nhdsWithin] with t hpt _
    rw [zero_add, hpt, dqmRemainderSq_congr_left h0 hu]

private lemma deriv_eq_of_hasScoreAt_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {M : Measure Ω} {P_line R : ℝ → Measure Ω} (hR0 : M = R 0) (hPR : R =ᶠ[𝓝 (0 : ℝ)] P_line)
    {u : Lp ℝ 2 M} (hprob : IsProbabilityMeasure M)
    (hprob_ev : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure (P_line t))
    (hrem : Tendsto (fun t : ℝ ↦ t⁻¹ ^ 2 * MeasureTheory.dqmRemainderSq M (P_line t) t u)
      (𝓝[≠] 0) (𝓝 0))
    {f : Ω → ℝ} (hf_meas : Measurable f) (hf_lp : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp f 2 (P_line t))
    (hf_cont : ContinuousAt (fun t : ℝ ↦ ∫ z, f z ^ 2 ∂P_line t) 0)
    {d : ℝ} (hderiv : HasDerivAt (fun t : ℝ ↦ ∫ z, f z ∂P_line t) d 0) :
    d = ∫ z, (f z - ∫ y, f y ∂M) * u z ∂M := by
  subst hR0
  have hscore : InformationTheory.HasScoreAt R 0 u := by
    rw [InformationTheory.hasScoreAt_iff]
    refine ⟨hprob, ?_, ?_⟩
    · filter_upwards [hprob_ev, hPR] with t ht hpt; rw [zero_add, hpt]; exact ht
    · refine hrem.congr' ?_
      filter_upwards [nhdsWithin_le_nhds hPR, self_mem_nhdsWithin] with t hpt _
      simp only [zero_add, hpt]
  have hcontR : ContinuousAt (fun t : ℝ ↦ ∫ z, f z ^ 2 ∂R t) 0 :=
    hf_cont.congr (hPR.symm.mono fun t hpt ↦ by dsimp only; rw [hpt])
  have hderivR : HasDerivAt (fun t : ℝ ↦ ∫ z, f z ∂R t) d 0 :=
    hderiv.congr_of_eventuallyEq (hPR.mono fun t hpt ↦ by dsimp only; rw [hpt])
  have hlpR : ∀ᶠ t in 𝓝 (0 : ℝ), MemLp f 2 (R t) := by
    filter_upwards [hf_lp, hPR] with t ht hpt; rw [hpt]; exact ht
  simpa [hderivR.deriv] using
    hscore.deriv_eq_of_integral_eventuallyEq hf_meas hlpR hcontR EventuallyEq.rfl

/-! ### Section III.A: Complex Gaussian Density and Log-Likelihood -/

/-- For positive variance $\sigma^2 > 0$, $\sigma^2 \mathbf{I}_\iota$ is positive definite. -/
theorem posDef_ofReal_smul_one {ι : Type*} [DecidableEq ι] {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)).PosDef :=
  (Matrix.PosDef.one (n := ι) (R := ℂ)).smul (Complex.zero_lt_real.mpr hσ)

/-- Closed-form real density of $\mathcal{CN}(\mathbf{m}, \sigma^2 \mathbf{I}_\iota)$. -/
theorem properComplexGaussianPDFReal_isotropic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m y : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    TauCeti.Probability.properComplexGaussianPDFReal m ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) y =
      Real.exp (-(∑ i : ι, ‖y i - m i‖ ^ 2) / σ_sq) / (Real.pi * σ_sq) ^ Fintype.card ι := by
  rw [TauCeti.Probability.properComplexGaussianPDFReal_of_posDef m y (posDef_ofReal_smul_one hσ)]
  have hinv : ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ = ((σ_sq⁻¹ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul]
  have hdet : (((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)).det).re = σ_sq ^ Fintype.card ι := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hquad : (star (y - m) ⬝ᵥ ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ))⁻¹ *ᵥ (y - m)).re =
      (∑ i : ι, ‖y i - m i‖ ^ 2) / σ_sq := by
    rw [hinv, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
    simp_rw [Pi.star_apply, Pi.sub_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [star_sub, RCLike.star_def, Complex.mul_re, Complex.sub_re, Complex.conj_re,
      Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Finset.sum_sub_distrib, inv_mul_eq_div]
    rw [← Finset.sum_sub_distrib]; congr 2; ext x; ring
  rw [hquad, hdet, ← mul_pow, neg_div]

/-- With-density characterization of $\mathcal{CN}(\mathbf{m}, \sigma^2 \mathbf{I}_\iota)$. -/
theorem properComplexGaussianMeasure_eq_withDensity_isotropic
    {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℂ) {σ_sq : ℝ} (hσ : 0 < σ_sq) :
    TauCeti.Probability.properComplexGaussianMeasure m ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) =
      MeasureTheory.volume.withDensity
        (TauCeti.Probability.properComplexGaussianPDF m ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ))) :=
  TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity m
    (posDef_ofReal_smul_one (ι := ι) hσ)

/-- Exact identity between `Real.log` of the proper complex Gaussian PDF and `logLikelihood`. -/
theorem log_properComplexGaussianPDFReal_eq_logLikelihood {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N_I N_S : ℕ) (hcard : Fintype.card ι = N_I * N_S) {σ_sq : ℝ} (hσ : 0 < σ_sq)
    (y μ : ι → ℂ) (α : ℂ) :
    Real.log (TauCeti.Probability.properComplexGaussianPDFReal
        (fun i ↦ α * μ i) ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) y) =
      logLikelihood N_I N_S σ_sq y μ α := by
  rw [properComplexGaussianPDFReal_isotropic (fun i ↦ α * μ i) y hσ, logLikelihood_def,
    mlResidualNormSq_def]
  have hpi : 0 < (Real.pi * σ_sq) ^ Fintype.card ι := pow_pos (mul_pos Real.pi_pos hσ) _
  rw [Real.log_div (Real.exp_pos _).ne' hpi.ne', Real.log_exp, Real.log_pow, hcard]
  push_cast; ring

/-- Erratum 7 witness against the proper complex Gaussian density on $\mathbb{C}^2$. -/
theorem log_properComplexGaussianPDFReal_ne_printedLogLikelihoodSqTypo (y μ : Fin 2 → ℂ) (α : ℂ) :
    Real.log (TauCeti.Probability.properComplexGaussianPDFReal
        (fun i ↦ α * μ i) ((1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) y) ≠
      printedLogLikelihoodSqTypo 2 1 1 y μ α := by
  have hlog := log_properComplexGaussianPDFReal_eq_logLikelihood (ι := Fin 2) 2 1
    (by simp) zero_lt_one y μ α
  rw [Complex.ofReal_one] at hlog
  rw [hlog, logLikelihood_def, printedLogLikelihoodSqTypo_def]
  have hpi_pos : 0 < Real.log (Real.pi * 1) := by
    rw [mul_one]; exact Real.log_pos (by linarith [Real.two_le_pi])
  intro heq; push_cast at heq; linarith

/-- Erratum 7 ground-point witness at $(N_{\mathrm{I}}, N_{\mathrm{S}}, \sigma^2) = (2, 1, 1)$. -/
theorem logLikelihood_ne_printedLogLikelihoodSqTypo_witness :
    logLikelihood 2 1 1 (0 : Fin 2 → ℂ) 0 1 ≠
      printedLogLikelihoodSqTypo 2 1 1 (0 : Fin 2 → ℂ) 0 1 := by
  have h := log_properComplexGaussianPDFReal_ne_printedLogLikelihoodSqTypo 0 0 1
  have hlog := log_properComplexGaussianPDFReal_eq_logLikelihood (ι := Fin 2) 2 1
    (by simp) zero_lt_one (0 : Fin 2 → ℂ) 0 1
  rw [Complex.ofReal_one] at hlog; rwa [← hlog]

/-! ### Section III.A: 3-Parameter Statistical Model and FIM -/

/-- Three-parameter complex Gaussian observation law at
$\boldsymbol{\zeta} = (\theta, \mathfrak{R}\alpha, \mathfrak{I}\alpha)$. -/
@[expose] noncomputable def signalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (μ_fn : ℝ → ι → ℂ) (ζ : Fin 3 → ℝ) : Measure (ι → ℂ) :=
  TauCeti.Probability.properComplexGaussianMeasure
    (fun i ↦ signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i) ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ))

/-- Definitional expansion of `signalMeasure`. -/
theorem signalMeasure_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (μ_fn : ℝ → ι → ℂ) (ζ : Fin 3 → ℝ) :
    signalMeasure σ_sq μ_fn ζ =
      TauCeti.Probability.properComplexGaussianMeasure
        (fun i ↦ signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)
        ((σ_sq : ℂ) • (1 : Matrix ι ι ℂ)) := rfl

instance instIsProbabilityMeasureSignalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (μ_fn : ℝ → ι → ℂ) (ζ : Fin 3 → ℝ) :
    IsProbabilityMeasure (signalMeasure σ_sq μ_fn ζ) := by
  rw [signalMeasure_def]; infer_instance

/-- Directional derivative of $\boldsymbol{\zeta} \mapsto \alpha \boldsymbol{\mu}(\theta)$ along
$\mathbf{v} \in \mathbb{R}^3$. -/
@[expose] noncomputable def signalDirectionalDeriv {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ)
    (ζ v : Fin 3 → ℝ) (i : ι) : ℂ :=
  (v 0 : ℂ) * (((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) * dμ i) +
    ((v 1 : ℂ) + Complex.I * (v 2 : ℂ)) * μ_fn (ζ 0) i

/-- Definitional expansion of `signalDirectionalDeriv`. -/
theorem signalDirectionalDeriv_def {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) :
    signalDirectionalDeriv μ_fn dμ ζ v =
      fun i ↦ (v 0 : ℂ) * (((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) * dμ i) +
        ((v 1 : ℂ) + Complex.I * (v 2 : ℂ)) * μ_fn (ζ 0) i := rfl

/-- Coordinate evaluation of `signalDirectionalDeriv`. -/
@[simp]
theorem signalDirectionalDeriv_apply {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ)
    (ζ v : Fin 3 → ℝ) (i : ι) :
    signalDirectionalDeriv μ_fn dμ ζ v i =
      (v 0 : ℂ) * (((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) * dμ i) +
        ((v 1 : ℂ) + Complex.I * (v 2 : ℂ)) * μ_fn (ζ 0) i := rfl

/-- Matrix-vector product identification of `signalDirectionalDeriv` with `signalJacobian`. -/
theorem signalDirectionalDeriv_eq_sum_signalJacobian {ι : Type*}
    (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) (i : ι) :
    signalDirectionalDeriv μ_fn dμ ζ v i =
      ∑ k : Fin 3, signalJacobian ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ i k *
        (v k : ℂ) := by
  have hv2 : ∀ a b c : ℂ, ![a, b, c] (2 : Fin 3) = c := fun _ _ _ ↦ rfl
  rw [signalDirectionalDeriv_apply, Fin.sum_univ_three, signalJacobian_def]
  simp only [Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, hv2]; ring

private lemma signalDirectionalDeriv_add {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ)
    (ζ v₁ v₂ : Fin 3 → ℝ) (i : ι) :
    signalDirectionalDeriv μ_fn dμ ζ (v₁ + v₂) i =
      signalDirectionalDeriv μ_fn dμ ζ v₁ i + signalDirectionalDeriv μ_fn dμ ζ v₂ i := by
  simp only [signalDirectionalDeriv_apply, Pi.add_apply, Complex.ofReal_add]; ring

private lemma signalDirectionalDeriv_smul {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ)
    (ζ : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) (i : ι) :
    signalDirectionalDeriv μ_fn dμ ζ (c • v) i =
      (c : ℂ) * signalDirectionalDeriv μ_fn dμ ζ v i := by
  simp only [signalDirectionalDeriv_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]; ring

/-- Pointwise quadratic-mean directional score function of the $3$-parameter signal model. -/
@[expose] noncomputable def signalScoreFun {ι : Type*} [Fintype ι] (σ_sq : ℝ)
    (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) (z : ι → ℂ) : ℝ :=
  (2 / σ_sq) * ∑ i : ι,
    (star (signalDirectionalDeriv μ_fn dμ ζ v i) *
      (z i - signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)).re

/-- Definitional expansion of `signalScoreFun`. -/
theorem signalScoreFun_def {ι : Type*} [Fintype ι] (σ_sq : ℝ)
    (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) :
    signalScoreFun σ_sq μ_fn dμ ζ v = fun z ↦
      (2 / σ_sq) * ∑ i : ι,
        (star (signalDirectionalDeriv μ_fn dμ ζ v i) *
          (z i - signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)).re := rfl

/-- Pointwise evaluation of `signalScoreFun`. -/
@[simp]
theorem signalScoreFun_apply {ι : Type*} [Fintype ι] (σ_sq : ℝ)
    (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) (z : ι → ℂ) :
    signalScoreFun σ_sq μ_fn dμ ζ v z =
      (2 / σ_sq) * ∑ i : ι,
        (star (signalDirectionalDeriv μ_fn dμ ζ v i) *
          (z i - signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)).re := rfl

private lemma signalScoreFun_add {ι : Type*} [Fintype ι] (σ_sq : ℝ)
    (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v₁ v₂ : Fin 3 → ℝ) (z : ι → ℂ) :
    signalScoreFun σ_sq μ_fn dμ ζ (v₁ + v₂) z =
      signalScoreFun σ_sq μ_fn dμ ζ v₁ z + signalScoreFun σ_sq μ_fn dμ ζ v₂ z := by
  simp only [signalScoreFun_apply, signalDirectionalDeriv_add, star_add, add_mul,
    Complex.add_re, Finset.sum_add_distrib, mul_add]

private lemma signalScoreFun_smul {ι : Type*} [Fintype ι] (σ_sq : ℝ)
    (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ : Fin 3 → ℝ) (c : ℝ) (v : Fin 3 → ℝ) (z : ι → ℂ) :
    signalScoreFun σ_sq μ_fn dμ ζ (c • v) z = c * signalScoreFun σ_sq μ_fn dμ ζ v z := by
  have hterm : ∀ i : ι, (star (signalDirectionalDeriv μ_fn dμ ζ (c • v) i) *
      (z i - signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)).re = c *
      (star (signalDirectionalDeriv μ_fn dμ ζ v i) *
        (z i - signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)).re := fun i ↦ by
    rw [signalDirectionalDeriv_smul, star_mul, Complex.star_def, Complex.conj_ofReal,
      mul_comm _ (c : ℂ), mul_assoc, Complex.re_ofReal_mul]
  rw [signalScoreFun_apply, signalScoreFun_apply]; simp_rw [hterm, ← Finset.mul_sum]; ring

/-- For $\sigma^2 > 0$, `signalScoreFun` belongs to $L^2(P_{\boldsymbol{\zeta}})$. -/
theorem memLp_signalScoreFun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) :
    MemLp (signalScoreFun σ_sq μ_fn dμ ζ v) 2 (signalMeasure σ_sq μ_fn ζ) := by
  have hmem := InformationTheory.memLp_properComplexGaussianScoreFun
    (fun i ↦ signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)
    (signalDirectionalDeriv μ_fn dμ ζ v) (Real.sqrt σ_sq)
  have hmeas : TauCeti.Probability.properComplexGaussianMeasure
      (fun i ↦ signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)
      (((Real.sqrt σ_sq : ℂ) ^ 2) • (1 : Matrix ι ι ℂ)) = signalMeasure σ_sq μ_fn ζ := by
    rw [sqrt_sq_ofReal hσ, signalMeasure_def]
  have hfun : InformationTheory.properComplexGaussianScoreFun
      (fun i ↦ signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i)
      (signalDirectionalDeriv μ_fn dμ ζ v) (Real.sqrt σ_sq) =
      signalScoreFun σ_sq μ_fn dμ ζ v := by
    ext z; rw [InformationTheory.properComplexGaussianScoreFun_apply, signalScoreFun_apply,
      Real.sq_sqrt hσ.le]
  rwa [hmeas, hfun] at hmem

/-- Continuous linear quadratic-mean score operator for the $3$-parameter signal model. -/
noncomputable def signalScoreOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) →L[ℝ] Lp ℝ 2 (signalMeasure σ_sq μ_fn ζ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ v).toLp (signalScoreFun σ_sq μ_fn dμ ζ v)
      map_add' := fun v₁ v₂ ↦ Lp.ext <| by
        have h := fun v ↦ (memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ v).coeFn_toLp
        filter_upwards [h (v₁ + v₂), Lp.coeFn_add ((memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ
          v₁).toLp _) ((memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ v₂).toLp _), h v₁, h v₂] with
          z h0 ha h1 h2
        rw [h0, ha, Pi.add_apply, h1, h2, signalScoreFun_add]
      map_smul' := fun c v ↦ Lp.ext <| by
        have h := fun v ↦ (memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ v).coeFn_toLp
        filter_upwards [h (c • v), Lp.coeFn_smul c ((memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ
          v).toLp _), h v] with z h0 hs h1
        rw [h0, RingHom.id_apply, hs, Pi.smul_apply, smul_eq_mul, h1, signalScoreFun_smul] }

/-- Almost-everywhere evaluation of `signalScoreOp` against `signalScoreFun`. -/
theorem coeFn_signalScoreOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) :
    (signalScoreOp σ_sq hσ μ_fn dμ ζ v : (ι → ℂ) → ℝ) =ᵐ[signalMeasure σ_sq μ_fn ζ]
      signalScoreFun σ_sq μ_fn dμ ζ v :=
  (memLp_signalScoreFun σ_sq hσ μ_fn dμ ζ v).coeFn_toLp

/-- Directional derivative of the $3$-parameter signal mean
$t \mapsto \alpha(t)\boldsymbol{\mu}(\theta(t))$ along $\boldsymbol{\zeta} + t\mathbf{v}$ at
$t = 0$. -/
theorem hasDerivAt_signalParamMean_line {ι : Type*} (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ)
    (ζ v : Fin 3 → ℝ) (i : ι) (hμ : HasDerivAt (fun t ↦ μ_fn t i) (dμ i) (ζ 0)) :
    HasDerivAt
      (fun t : ℝ ↦ signalParamMean μ_fn ((ζ + t • v) 0) ((ζ + t • v) 1) ((ζ + t • v) 2) i)
      ((v 0 : ℂ) * (((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) * dμ i) +
        ((v 1 : ℂ) + Complex.I * (v 2 : ℂ)) * μ_fn (ζ 0) i) 0 := by
  have hcoord : ∀ k : Fin 3, HasDerivAt (fun t : ℝ ↦ (ζ + t • v) k) (v k) 0 := fun k ↦ by
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using
      ((hasDerivAt_id (0 : ℝ)).mul_const (v k)).const_add (ζ k)
  have hμ0 : HasDerivAt (fun t : ℝ ↦ μ_fn t i) (dμ i) ((ζ + (0 : ℝ) • v) 0) := by simpa using hμ
  have hμ_comp : HasDerivAt (fun t : ℝ ↦ μ_fn ((ζ + t • v) 0) i) ((v 0 : ℂ) * dμ i) 0 := by
    have h1 := HasDerivAt.scomp (0 : ℝ) hμ0 (hcoord 0)
    exact h1.congr_deriv (by simp [Complex.real_smul])
  have hα := (hcoord 1).ofReal_comp.add (((hcoord 2).ofReal_comp).const_mul Complex.I)
  have hprod := hα.mul hμ_comp
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, zero_smul, add_zero] at hprod
  convert hprod using 1
  · ext t; exact (signalParamMean_def _ _ _ _ _).symm
  · ring

/-- Linear quadratic-mean differentiability (`HasLinearScoreOpAt`) of `signalMeasure`. -/
theorem hasLinearScoreOpAt_signalMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ : Fin 3 → ℝ)
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ_fn t i) (dμ i) (ζ 0)) :
    InformationTheory.HasLinearScoreOpAt (signalMeasure σ_sq μ_fn) ζ
      (signalScoreOp σ_sq hσ μ_fn dμ ζ) := by
  rw [InformationTheory.hasLinearScoreOpAt_iff]; intro v
  set σ := Real.sqrt σ_sq
  have hline : ∀ i : ι, HasDerivAt
      (fun t : ℝ ↦ signalParamMean μ_fn ((ζ + t • v) 0) ((ζ + t • v) 1) ((ζ + t • v) 2) i)
      (signalDirectionalDeriv μ_fn dμ ζ v i) 0 :=
    fun i ↦ hasDerivAt_signalParamMean_line μ_fn dμ ζ v i (hμ i)
  have hscore := InformationTheory.hasScoreAt_properComplexGaussianMeasure_isotropic
    hline (Real.sqrt_pos.mpr hσ).ne'
  have hP : (fun t : ℝ ↦ TauCeti.Probability.properComplexGaussianMeasure
        (fun i ↦ signalParamMean μ_fn ((ζ + t • v) 0) ((ζ + t • v) 1) ((ζ + t • v) 2) i)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ))) =ᶠ[𝓝 (0 : ℝ)]
      fun t : ℝ ↦ signalMeasure σ_sq μ_fn (ζ + t • v) :=
    Eventually.of_forall fun t ↦ by dsimp only; rw [sqrt_sq_ofReal hσ, signalMeasure_def]
  have h0 : TauCeti.Probability.properComplexGaussianMeasure
      (fun i ↦ signalParamMean μ_fn ((ζ + (0 : ℝ) • v) 0) ((ζ + (0 : ℝ) • v) 1)
        ((ζ + (0 : ℝ) • v) 2) i) ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) =
      signalMeasure σ_sq μ_fn ζ := by
    dsimp [σ]; simp [← Complex.ofReal_pow, Real.sq_sqrt hσ.le, signalMeasure_def]
  refine hasDirectionalScoreAt_of_hasScoreAt hscore hP h0 ?_
  filter_upwards [InformationTheory.coeFn_properComplexGaussianScore _ _ σ,
    ae_eq_of_measure_eq h0 (coeFn_signalScoreOp σ_sq hσ μ_fn dμ ζ v)] with z hz1 hz2
  rw [hz1, hz2]; dsimp [σ]; simp [Real.sq_sqrt hσ.le]

/-- Squared $L^2$ norm of the directional score `signalScoreOp` along
$\mathbf{v} \in \mathbb{R}^3$. -/
theorem norm_signalScoreOp_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ v : Fin 3 → ℝ) :
    ‖signalScoreOp σ_sq hσ μ_fn dμ ζ v‖ ^ 2 =
      (2 / σ_sq) * ∑ i : ι, ‖signalDirectionalDeriv μ_fn dμ ζ v i‖ ^ 2 := by
  set σ := Real.sqrt σ_sq
  set m₀ := fun i ↦ signalParamMean μ_fn (ζ 0) (ζ 1) (ζ 2) i
  set m' := signalDirectionalDeriv μ_fn dμ ζ v
  have h_aff : ∀ i : ι, HasDerivAt (fun t : ℝ ↦ m₀ i + (t : ℂ) * m' i) (m' i) 0 := fun i ↦ by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (m' i)).const_add (m₀ i)
  have hfi := (InformationTheory.hasScoreAt_properComplexGaussianMeasure_isotropic
    h_aff (Real.sqrt_pos.mpr hσ).ne').toReal_fisherInfo
  rw [InformationTheory.toReal_fisherInfo_properComplexGaussianMeasure_isotropic
    h_aff (Real.sqrt_pos.mpr hσ).ne', Real.sq_sqrt hσ.le] at hfi
  have hmeas : signalMeasure σ_sq μ_fn ζ =
      TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ m₀ i + (0 : ℂ) * m' i)
        ((σ ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := by
    dsimp [σ]; simp [m₀, signalMeasure_def, ← Complex.ofReal_pow, Real.sq_sqrt hσ.le]
  have hu : (signalScoreOp σ_sq hσ μ_fn dμ ζ v : (ι → ℂ) → ℝ) =ᵐ[signalMeasure σ_sq μ_fn ζ]
      InformationTheory.properComplexGaussianScore (fun i ↦ m₀ i + (0 : ℂ) * m' i) m' σ := by
    filter_upwards [coeFn_signalScoreOp σ_sq hσ μ_fn dμ ζ v, ae_eq_of_measure_eq hmeas
      (InformationTheory.coeFn_properComplexGaussianScore _ m' σ)] with z hz1 hz2
    rw [hz1, hz2]; dsimp [σ]; simp [m₀, m', Real.sq_sqrt hσ.le]
  rw [lp_norm_sq_eq_of_ae_eq hmeas _ _ hu]; dsimp [σ]
  simp only [Complex.ofReal_zero] at hfi; rw [← hfi]

/-- $L^2$ inner product of directional scores `signalScoreOp` along $\mathbf{u}$ and
$\mathbf{v}$. -/
theorem inner_signalScoreOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ u v : Fin 3 → ℝ) :
    ⟪signalScoreOp σ_sq hσ μ_fn dμ ζ u, signalScoreOp σ_sq hσ μ_fn dμ ζ v⟫_ℝ =
      (2 / σ_sq) * ∑ i : ι,
        (star (signalDirectionalDeriv μ_fn dμ ζ u i) *
          signalDirectionalDeriv μ_fn dμ ζ v i).re := by
  set S := signalScoreOp σ_sq hσ μ_fn dμ ζ
  have hpol : ⟪S u, S v⟫_ℝ = (‖S (u + v)‖ ^ 2 - ‖S (u - v)‖ ^ 2) / 4 := by
    rw [map_add, map_sub]; linarith [norm_add_sq_real (S u) (S v), norm_sub_sq_real (S u) (S v)]
  have hre : ∀ a b : ℂ, (star a * b).re = (‖a + b‖ ^ 2 - ‖a - b‖ ^ 2) / 4 := fun a b ↦ by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im]; ring
  have hsub : ∀ i : ι, signalDirectionalDeriv μ_fn dμ ζ (u - v) i =
      signalDirectionalDeriv μ_fn dμ ζ u i - signalDirectionalDeriv μ_fn dμ ζ v i := fun i ↦ by
    rw [sub_eq_add_neg, signalDirectionalDeriv_add, show -v = (-1 : ℝ) • v by simp,
      signalDirectionalDeriv_smul]; push_cast; ring
  rw [hpol, norm_signalScoreOp_sq, norm_signalScoreOp_sq]
  simp_rw [signalDirectionalDeriv_add, hsub, hre, sub_div, Finset.sum_sub_distrib,
    ← Finset.sum_div]; ring

/-- Exact identification of `fisherMatrix (signalScoreOp ...)` with `fimMatrix`. -/
theorem fisherMatrix_signalScoreOp_eq_fimMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ_sq : ℝ) (hσ : 0 < σ_sq) (μ_fn : ℝ → ι → ℂ) (dμ : ι → ℂ) (ζ : Fin 3 → ℝ) :
    InformationTheory.fisherMatrix (signalScoreOp σ_sq hσ μ_fn dμ ζ) =
      fimMatrix σ_sq ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ := by
  rw [← slepianBangsFim_eq_fimMatrix σ_sq ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ]
  ext r s
  rw [InformationTheory.fisherMatrix_apply, Matrix.of_apply, Matrix.mul_apply,
    inner_signalScoreOp_eq, Complex.re_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_apply, signalDirectionalDeriv_eq_sum_signalJacobian,
    signalDirectionalDeriv_eq_sum_signalJacobian]
  have hcol : ∀ k : Fin 3,
      (∑ j : Fin 3, signalJacobian ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ i j *
        ((Pi.single k (1 : ℝ) : Fin 3 → ℝ) j : ℂ)) =
      signalJacobian ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ i k := fun k ↦ by
    simp [Pi.single_apply, apply_ite ((↑) : ℝ → ℂ)]
  rw [hcol r, hcol s]

/-- Strict positive-definiteness of `fimMatrix` under non-degenerate signal and Schur info. -/
theorem posDef_fimMatrix {ι : Type*} [Fintype ι] (σ_sq : ℝ) (hσ : 0 < σ_sq) (α : ℂ)
    (μ dμ : ι → ℂ) (hα : α ≠ 0) (hμ : (∑ i : ι, ‖μ i‖ ^ 2) ≠ 0)
    (h_info : (∑ i : ι, ‖dμ i‖ ^ 2) -
      ‖∑ i : ι, star (dμ i) * μ i‖ ^ 2 / (∑ i : ι, ‖μ i‖ ^ 2) ≠ 0) :
    (fimMatrix σ_sq α μ dμ).PosDef := by
  classical
  let ζ : Fin 3 → ℝ := ![0, α.re, α.im]
  let S := signalScoreOp σ_sq hσ (fun _ ↦ μ) dμ ζ
  have hmat : InformationTheory.fisherMatrix S = fimMatrix σ_sq α μ dμ := by
    rw [fisherMatrix_signalScoreOp_eq_fimMatrix]; simp [ζ, mul_comm Complex.I]
  rw [← hmat, InformationTheory.posDef_fisherMatrix_iff_injective, injective_iff_map_eq_zero]
  intro v hv; ext k
  have h0 : v ⬝ᵥ (fimMatrix σ_sq α μ dμ *ᵥ (fimMatrixInv σ_sq α μ dμ *ᵥ Pi.single k 1)) = 0 := by
    rw [← hmat, InformationTheory.dotProduct_mulVec_fisherMatrix,
      InformationTheory.fisherBilin_apply, hv, inner_zero_left]
  rw [Matrix.mulVec_mulVec, fimMatrix_mul_fimMatrixInv σ_sq α μ dμ hσ.ne' hα hμ h_info,
    Matrix.one_mulVec] at h0
  simpa using h0

/-! ### Section III.A: Statistical Cramér–Rao Lower Bounds -/

/-- Multivariate statistical Cramér–Rao bound for $\theta$-estimation in `signalMeasure`. -/
theorem cramerRaoBoundGeneral_le_variance_of_hasDerivAt
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ_sq : ℝ} (hσ : 0 < σ_sq) {μ_fn : ℝ → ι → ℂ} {dμ : ι → ℂ} {ζ : Fin 3 → ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ_fn t i) (dμ i) (ζ 0))
    (hα : (ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ) ≠ 0)
    (hμ_norm : ∑ i : ι, ‖μ_fn (ζ 0) i‖ ^ 2 ≠ 0)
    (h_info : (∑ i : ι, ‖dμ i‖ ^ 2) -
      ‖∑ i : ι, star (dμ i) * μ_fn (ζ 0) i‖ ^ 2 / (∑ i : ι, ‖μ_fn (ζ 0) i‖ ^ 2) ≠ 0)
    {T : (ι → ℂ) → Fin 3 → ℝ} (hT_meas : ∀ a : Fin 3, Measurable (fun z ↦ T z a))
    (hT_lp : ∀ a k : Fin 3, ∀ᶠ t in 𝓝 (0 : ℝ),
      MemLp (fun z ↦ T z a) 2 (signalMeasure σ_sq μ_fn (ζ + t • Pi.single k 1)))
    (hT_cont : ∀ a k : Fin 3, ContinuousAt
      (fun t : ℝ ↦ ∫ z, T z a ^ 2 ∂signalMeasure σ_sq μ_fn (ζ + t • Pi.single k 1)) 0)
    (hT_deriv : ∀ a k : Fin 3, HasDerivAt
      (fun t : ℝ ↦ ∫ z, T z a ∂signalMeasure σ_sq μ_fn (ζ + t • Pi.single k 1))
      (if a = k then 1 else 0) 0) :
    cramerRaoBoundGeneral σ_sq ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ ≤
      ProbabilityTheory.variance (fun z ↦ T z 0) (signalMeasure σ_sq μ_fn ζ) := by
  let P := signalMeasure σ_sq μ_fn ζ
  let S := signalScoreOp σ_sq hσ μ_fn dμ ζ
  have hlin := hasLinearScoreOpAt_signalMeasure σ_sq hσ μ_fn dμ ζ hμ
  have hmat := fisherMatrix_signalScoreOp_eq_fimMatrix σ_sq hσ μ_fn dμ ζ
  have hpos : (InformationTheory.fisherMatrix S).PosDef := by
    rw [hmat]; exact posDef_fimMatrix σ_sq hσ _ (μ_fn (ζ 0)) dμ hα hμ_norm h_info
  have hT_lp0 : ∀ a : Fin 3, MemLp (fun z ↦ T z a) 2 P := fun a ↦ by
    simpa [P] using (hT_lp a 0).self_of_nhds
  have hbasis : ∀ a k : Fin 3, (if a = k then (1 : ℝ) else 0) =
      ∫ z, (T z a - ∫ y, T y a ∂P) * (S (Pi.single k 1)) z ∂P := fun a k ↦ by
    have hdir := InformationTheory.hasDirectionalScoreAt_iff.mp
      ((InformationTheory.hasLinearScoreOpAt_iff.mp hlin) (Pi.single k 1))
    let R : ℝ → Measure (ι → ℂ) :=
      fun t ↦ if t = 0 then P else signalMeasure σ_sq μ_fn (ζ + t • Pi.single k 1)
    exact deriv_eq_of_hasScoreAt_eq_zero (show P = R 0 by simp [R])
      (Eventually.of_forall fun t ↦ by by_cases ht : t = 0 <;> simp [R, ht, P])
      hdir.1 hdir.2.1 hdir.2.2 (hT_meas a) (hT_lp a k) (hT_cont a k) (hT_deriv a k)
  have hcov : ∀ v w : Fin 3 → ℝ, w ⬝ᵥ ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
      ∫ z, (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂P)) * (S v) z ∂P := by
    intro v w
    have hv : S v = ∑ k : Fin 3, v k • S (Pi.single k 1) := by
      have hv0 : v = ∑ k : Fin 3, v k • Pi.single k 1 := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hv0]
      simp_rw [map_sum, map_smul]
    have hae : (fun z ↦ (w ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂P)) * (S v) z) =ᵐ[P]
        fun z ↦ ∑ a : Fin 3, ∑ k : Fin 3,
          (w a * v k) * ((T z a - ∫ y, T y a ∂P) * (S (Pi.single k 1)) z) := by
      filter_upwards [hv ▸ coeFn_sum_smul_lp P Finset.univ v (fun k ↦ S (Pi.single k 1))]
        with z hz
      rw [hz, dotProduct]; simp_rw [Pi.sub_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint : ∀ a k : Fin 3, Integrable
        (fun z ↦ (w a * v k) * ((T z a - ∫ y, T y a ∂P) * (S (Pi.single k 1)) z)) P :=
      fun a k ↦ (((hT_lp0 a).sub (memLp_const _)).integrable_mul
        (Lp.memLp (S (Pi.single k 1)))).const_mul _
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hint a k]
    simp_rw [integral_finsetSum Finset.univ fun k _ ↦ hint _ k, integral_const_mul, ← hbasis]
    simp [Matrix.one_mulVec, dotProduct]
  have hcr := InformationTheory.dotProduct_mulVec_fisherMatrix_inv_le_integral
    hpos hT_lp0 hcov (Pi.single 0 1)
  have hlhs : (Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) * (InformationTheory.fisherMatrix S)⁻¹ * 1ᵀ) *ᵥ
        (Pi.single 0 1)) =
      cramerRaoBoundGeneral σ_sq ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ := by
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one, hmat]
    simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using
      fimMatrix_inv_zero_zero σ_sq ((ζ 1 : ℂ) + Complex.I * (ζ 2 : ℂ)) (μ_fn (ζ 0)) dμ
        hσ.ne' hα hμ_norm h_info
  have hrhs : ∫ z, ((Pi.single 0 1 : Fin 3 → ℝ) ⬝ᵥ (T z - fun a ↦ ∫ y, T y a ∂P)) ^ 2 ∂P =
      ProbabilityTheory.variance (fun z ↦ T z 0) P := by
    rw [ProbabilityTheory.variance_eq_integral (hT_lp0 0).aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by simp [dotProduct, Pi.single_apply])
  rwa [hlhs, hrhs] at hcr

/-- One-dimensional known-nuisance Cramér–Rao variance lower bound for `signalMeasure`. -/
theorem inv_slepianBangs_le_variance_of_unbiased_signal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (α : ℂ) {μ_fn : ℝ → ι → ℂ} {dμ : ι → ℂ} {θ : ℝ}
    (hμ : ∀ i : ι, HasDerivAt (fun t ↦ μ_fn t i) (dμ i) θ)
    {T : (ι → ℂ) → ℝ} (hT_meas : Measurable T)
    (hT_lp : ∀ᶠ t in 𝓝 θ, MemLp T 2 (signalMeasure σ_sq μ_fn ![t, α.re, α.im]))
    (hT_cont : ContinuousAt
      (fun t ↦ ∫ z, T z ^ 2 ∂signalMeasure σ_sq μ_fn ![t, α.re, α.im]) θ)
    (hunb : ∀ᶠ t in 𝓝 θ, ∫ z, T z ∂signalMeasure σ_sq μ_fn ![t, α.re, α.im] = t) :
    ((2 / σ_sq) * (‖α‖ ^ 2 * ∑ i : ι, ‖dμ i‖ ^ 2))⁻¹ ≤
      ProbabilityTheory.variance T (signalMeasure σ_sq μ_fn ![θ, α.re, α.im]) := by
  have hfam : ∀ t : ℝ, signalMeasure σ_sq μ_fn ![t, α.re, α.im] =
      TauCeti.Probability.properComplexGaussianMeasure (fun i ↦ α * μ_fn t i)
        (((Real.sqrt σ_sq) ^ 2 : ℂ) • (1 : Matrix ι ι ℂ)) := fun t ↦ by
    rw [signalMeasure_def, sqrt_sq_ofReal hσ]
    congr 1; ext i; simp [signalParamMean_def, mul_comm Complex.I]
  simp_rw [hfam] at hT_lp hT_cont hunb ⊢
  have hcr := InformationTheory.inv_slepianBangs_le_variance_of_unbiased
    (fun i ↦ (hμ i).const_mul α) (Real.sqrt_pos.mpr hσ).ne' hT_meas hT_lp hT_cont hunb
  have hsum : ∑ i : ι, ‖α * dμ i‖ ^ 2 = ‖α‖ ^ 2 * ∑ i : ι, ‖dμ i‖ ^ 2 := by
    simp_rw [norm_mul, mul_pow, ← Finset.mul_sum]
  rwa [Real.sq_sqrt hσ.le, hsum] at hcr

end Papers.arxiv_2406_15945
