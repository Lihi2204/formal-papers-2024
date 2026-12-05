module
/-
Source paper attribution (adapted work):
- Authors: Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler, Wolfgang Utschick
- Title: "A Statistical Characterization of Wireless Channels Conditioned on Side Information"
- Source: arXiv:2406.04282 (v1), https://arxiv.org/abs/2406.04282v1
- Copyright: Copyright © 2024 Benedikt Böck, Michael Baur, Nurettin Turan, Dominik Semmler,
  Wolfgang Utschick (retained under CC BY 4.0)
- License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided "AS IS" without warranty of any kind; see Section 5 of the
  CC BY 4.0 Legal Code.
- Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
  paper; changes were made by translating the informal mathematical text into formal Lean 4 code.
- Non-endorsement: Neither the authors nor any attribution parties endorse this formalization or
  its use.
-/

public import Papers.arxiv_2406_04282.PhaseStatistics

/-!
# Section III: Theorem 1 — Conditional Channel Mean & Four-Domain Toeplitz Covariance

This module formalizes the conditional channel moments and **Theorem 1** (,
equations , , and )
of `arXiv:2406.04282v1`:

1. **Conditional channel mean & second-moment matrix** (`condChannelMean`, `condChannelCov`,
   `eventChannelMean`, `eventChannelCov`):
   $$\mathbb{E}[\bm{H} \mid \bm{z}] \quad \text{and} \quad
   \mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}],$$
   formulated both as MeasureTheory conditional expectations given $\sigma(\bm{z})$ and as
   event-conditioned Bochner expectations under the conditioned measure $P[|\bm{z}^{-1}(A)]$.
2. **Tower-law decomposition** (`condExp_channelVec_eq_tower`, ):
   $$\mathbb{E}[\bm{H} \mid \bm{z}] =
   \mathbb{E}_{\bm{\Xi}\mid\bm{z}}[\mathbb{E}_{\bm{\beta}\mid(\bm{\Xi},\bm{z})}[\bm{H}]].$$
3. **Conditional mean vanishing** (`condChannelMean_ae_eq_zero`, `eventChannelMean_eq_zero`,
   ): under marginal conditional phase uniformity
   `HasMarginalCondUniformPhases β Ξ z P`, $\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0}$ almost
   everywhere and $\mathbb{E}[\bm{H} \mid \bm{z} \in A] = \bm{0}$ for every measurable event
   $A \subseteq \mathcal{Z}$.
4. **Conditional second-moment reduction to diagonal path sum**
   (`condChannelCov_ae_eq_condExp_diagonalChannelCov`, `isFourDomainToeplitz_condChannelCov_ae`,
   `posSemidef_condChannelCov_ae`, `mem_fourDomainToeplitzCovSet_condChannelCov_ae`,
   `mem_fourDomainToeplitzCovSet_eventChannelCov`, ): under joint
   conditional phase uniformity `HasJointCondUniformPhases β Ξ z P`, all off-diagonal cross-path
   terms ($\ell \neq \ell'$) vanish in conditional expectation given $\bm{z}$, reducing
   $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}]$ to the conditional expectation of
   `diagonalChannelCov` and placing both $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}]$ a.e.
   and $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z} \in A]$ inside the four-domain Toeplitz
   covariance cone $\bar{\mathcal{C}}_{\mathcal{T}}$.
5. **Theorem 1** (`beta_main`, `beta_main_eventCov`, ,
   ).
-/

@[expose] public section

namespace Papers.arxiv_2406_04282

open MeasureTheory ProbabilityTheory Complex Matrix
open scoped Matrix ComplexConjugate ENNReal ProbabilityTheory ComplexOrder

section ConditionalMoments

variable {Ω 𝓩 : Type*} [MeasurableSpace Ω] [m𝓩 : MeasurableSpace 𝓩]
variable {P : Measure Ω}

/-- The conditional mean vector $\mathbb{E}[\bm{H} \mid \bm{z}](\omega) \in
\mathbb{C}^{M_{\mathrm{SC}} \times M_{\mathrm{SN}} \times M_{\mathrm{R}} \times M_{\mathrm{T}}}$ of
the channel $\bm{H}$ given side information $\bm{z}$. -/
noncomputable def condChannelMean (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) (P : Measure Ω)
    (ω : Ω) : ChannelIndex M_SC M_SN M_R M_T → ℂ :=
  fun i ↦ P[fun ω' ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω') i | m𝓩.comap z] ω

/-- Definitional expansion of `condChannelMean`. -/
theorem condChannelMean_def (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) (P : Measure Ω)
    (ω : Ω) (i : ChannelIndex M_SC M_SN M_R M_T) :
    condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i =
      P[fun ω' ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω') i | m𝓩.comap z] ω := rfl

/-- The conditional second-moment (covariance) matrix
$\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}](\omega)$ of the channel $\bm{H}$ given side
information $\bm{z}$. -/
noncomputable def condChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) (P : Measure Ω)
    (ω : Ω) :
    Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
  Matrix.of fun i j ↦
    P[fun ω' ↦
      vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω'))
        (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω')) i j | m𝓩.comap z] ω

/-- Definitional expansion of `condChannelCov`. -/
theorem condChannelCov_apply (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) (P : Measure Ω)
    (ω : Ω) (i j : ChannelIndex M_SC M_SN M_R M_T) :
    condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i j =
      P[fun ω' ↦
        vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω'))
          (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') (β ω')) i j | m𝓩.comap z] ω := rfl

/-- Event-conditioned channel mean vector $\mathbb{E}[\bm{H} \mid \bm{z} \in A]$ over a measurable
side-information event $A \subseteq \mathcal{Z}$ under the conditioned probability measure
$P[|z^{-1}(A)]$. -/
noncomputable def eventChannelMean (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) (P : Measure Ω)
    (A : Set 𝓩) : ChannelIndex M_SC M_SN M_R M_T → ℂ :=
  fun i ↦ ∫ ω, channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i ∂(P[|z ⁻¹' A])

/-- Event-conditioned channel second-moment (covariance) matrix
$\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z} \in A]$ over a measurable side-information event
$A \subseteq \mathcal{Z}$ under the conditioned probability measure $P[|z^{-1}(A)]$. -/
noncomputable def eventChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (β : Ω → Fin L → ℝ) (z : Ω → 𝓩) (P : Measure Ω)
    (A : Set 𝓩) :
    Matrix (ChannelIndex M_SC M_SN M_R M_T) (ChannelIndex M_SC M_SN M_R M_T) ℂ :=
  Matrix.of fun i j ↦
    ∫ ω, vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
      (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) i j ∂(P[|z ⁻¹' A])

private lemma stronglyMeasurable_pathSteeringVec_apply (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ)
    (i : ChannelIndex M_SC M_SN M_R M_T) :
    StronglyMeasurable (fun ξ : PathParams ↦ pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ i) := by
  rcases i with ⟨i_f, i_t, i_R, i_T⟩
  simp only [pathSteeringVec_def, fourDomainVec_apply, freqSteeringVec_apply,
    timeSteeringVec_apply, rxSteeringVec_apply, txSteeringVec_apply]
  have hτ := measurable_pathParams_τ
  have hν := measurable_pathParams_ν
  have hR := measurable_pathParams_θ_R
  have hT := measurable_pathParams_θ_T
  fun_prop

private lemma norm_pathSteeringVec_apply_eq_one (M_SC M_SN M_R M_T : ℕ) (Δf ΔT : ℝ)
    (ξ : PathParams) (i : ChannelIndex M_SC M_SN M_R M_T) :
    ‖pathSteeringVec M_SC M_SN M_R M_T Δf ΔT ξ i‖ = 1 := by
  rcases i with ⟨i_f, i_t, i_R, i_T⟩
  rw [pathSteeringVec_def, fourDomainVec_apply, freqSteeringVec_def, timeSteeringVec_def,
    rxSteeringVec_def, txSteeringVec_def]
  simp only [norm_mul, norm_ulaSteeringVec_apply, mul_one]

private lemma integrable_sqrt_mul_pathSteeringVec (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} (hΞ : Measurable Ξ)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (ℓ : Fin L) (i : ChannelIndex M_SC M_SN M_R M_T) :
    Integrable (fun ω ↦
      (Real.sqrt (Ξ ω ℓ).p : ℂ) * pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i) P := by
  have hf : AEStronglyMeasurable
      (fun ω ↦ pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i) P :=
    ((stronglyMeasurable_pathSteeringVec_apply M_SC M_SN M_R M_T Δf ΔT i).comp_measurable
      ((measurable_pi_apply ℓ).comp hΞ)).aestronglyMeasurable
  have hfb : ∀ᵐ ω ∂P, ‖pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun ω ↦ (norm_pathSteeringVec_apply_eq_one M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i).le
  exact (Integrable.bdd_mul (c := 1) (hp_int ℓ).ofReal hf hfb).congr
    (ae_of_all _ fun ω ↦ mul_comm _ _)

private lemma integrable_pathTerm (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} (hβ : Measurable β) (hΞ : Measurable Ξ)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (ℓ : Fin L) (i : ChannelIndex M_SC M_SN M_R M_T) :
    Integrable (fun ω ↦ (Real.sqrt (Ξ ω ℓ).p : ℂ) *
      Complex.exp (-Complex.I * (β ω ℓ : ℂ)) *
      pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i) P := by
  have hg := integrable_sqrt_mul_pathSteeringVec M_SC M_SN M_R M_T L Δf ΔT hΞ hp_int ℓ i
  have hf : AEStronglyMeasurable (fun ω ↦ Complex.exp (-Complex.I * (β ω ℓ : ℂ))) P := by
    have hβℓ := (measurable_pi_apply ℓ).comp hβ
    fun_prop
  have hfb : ∀ᵐ ω ∂P, ‖Complex.exp (-Complex.I * (β ω ℓ : ℂ))‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun ω ↦ by
      rw [show -Complex.I * (β ω ℓ : ℂ) = ((-β ω ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  exact (Integrable.bdd_mul (c := 1) hg hf hfb).congr (ae_of_all _ fun ω ↦ by dsimp; ring)

private lemma integrable_gPair (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} (hΞ : Measurable Ξ)
    (hp_int : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (ℓ ℓ' : Fin L) (i j : ChannelIndex M_SC M_SN M_R M_T) :
    Integrable (fun ω ↦ (Real.sqrt (Ξ ω ℓ).p : ℂ) * (Real.sqrt (Ξ ω ℓ').p : ℂ) *
      pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) (Ξ ω ℓ') i j) P := by
  have hbase : Integrable (fun ω ↦
      ((Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p : ℝ) : ℂ)) P :=
    (hp_int ℓ ℓ').ofReal
  have hcross_meas : AEStronglyMeasurable
      (fun ω ↦ pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) (Ξ ω ℓ') i j) P := by
    have h3 : StronglyMeasurable
        (fun ω ↦ pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i) :=
      (stronglyMeasurable_pathSteeringVec_apply M_SC M_SN M_R M_T Δf ΔT i).comp_measurable
        ((measurable_pi_apply ℓ).comp hΞ)
    have h4 : StronglyMeasurable
        (fun ω ↦ star (pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ') j)) :=
      ((stronglyMeasurable_pathSteeringVec_apply M_SC M_SN M_R M_T Δf ΔT j).comp_measurable
        ((measurable_pi_apply ℓ').comp hΞ)).star
    exact (h3.mul h4).aestronglyMeasurable
  have hcross_norm : ∀ᵐ ω ∂P,
      ‖pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) (Ξ ω ℓ') i j‖ ≤ (1 : ℝ) :=
    ae_of_all _ fun ω ↦ by
      simp only [pathCrossMatrix_def, vecOuter_apply, norm_mul, norm_star,
        norm_pathSteeringVec_apply_eq_one, mul_one, le_refl]
  exact (Integrable.bdd_mul (c := 1) hbase hcross_meas hcross_norm).congr
    (ae_of_all _ fun ω ↦ by push_cast; ring)

/-- Tower-law decomposition of the conditional mean (,
`letter_arxiv.tex:272-273`): $\mathbb{E}[\bm{H} \mid \bm{z}] =
\mathbb{E}_{\bm{\Xi}\mid\bm{z}}[\mathbb{E}_{\bm{\beta}\mid(\bm{\Xi},\bm{z})}[\bm{H}]]$. -/
theorem condExp_channelVec_eq_tower (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hΞ : Measurable Ξ) (hz : Measurable z)
    (i : ChannelIndex M_SC M_SN M_R M_T) :
    P[fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i | m𝓩.comap z] =ᵐ[P]
      P[P[fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i |
        (inferInstance : MeasurableSpace (ChannelParams L × 𝓩)).comap
          (fun ω ↦ (Ξ ω, z ω))] | m𝓩.comap z] := by
  have hm₁₂ : m𝓩.comap z ≤
      (inferInstance : MeasurableSpace (ChannelParams L × 𝓩)).comap (fun ω ↦ (Ξ ω, z ω)) := by
    change m𝓩.comap (Prod.snd ∘ fun ω ↦ (Ξ ω, z ω)) ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_snd.comap_le
  exact (condExp_condExp_of_le hm₁₂ (hΞ.prodMk hz).comap_le).symm

/-- **Theorem 1 — Conditional Mean Vanishing** (, equation
, `letter_arxiv.tex:212, 272-273`): under marginal conditional phase
uniformity , every coordinate of the conditional mean
$\mathbb{E}[\bm{H} \mid \bm{z}]$ vanishes almost everywhere. -/
theorem condChannelMean_ae_eq_zero (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hcond : HasMarginalCondUniformPhases β Ξ z P)
    (i : ChannelIndex M_SC M_SN M_R M_T) :
    (fun ω ↦ condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i) =ᵐ[P] 0 := by
  have hterm (ℓ : Fin L) :
      P[fun ω ↦ ((Real.sqrt (Ξ ω ℓ).p : ℂ) *
          pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i) *
        Complex.exp (-Complex.I * (β ω ℓ : ℂ)) | m𝓩.comap z] =ᵐ[P] 0 := by
    have hg_meas : StronglyMeasurable (fun p : ChannelParams L × 𝓩 ↦
        (Real.sqrt (p.1 ℓ).p : ℂ) * pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (p.1 ℓ) i) := by
      have hp1 : Measurable fun p : ChannelParams L × 𝓩 ↦ p.1 ℓ :=
        (measurable_pi_apply ℓ).comp measurable_fst
      have h1 : StronglyMeasurable fun p : ChannelParams L × 𝓩 ↦ (Real.sqrt (p.1 ℓ).p : ℂ) :=
        (Complex.continuous_ofReal.comp Real.continuous_sqrt).stronglyMeasurable.comp_measurable
          (measurable_pathParams_p.comp hp1)
      have h2 : StronglyMeasurable fun p : ChannelParams L × 𝓩 ↦
          pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (p.1 ℓ) i :=
        (stronglyMeasurable_pathSteeringVec_apply M_SC M_SN M_R M_T Δf ΔT i).comp_measurable hp1
      exact h1.mul h2
    have hg_int := integrable_sqrt_mul_pathSteeringVec M_SC M_SN M_R M_T L Δf ΔT hΞ hp_int ℓ i
    have hmul := condExp_mul_of_hasCondDistrib_const (hΞ.prodMk hz)
      ((measurable_pi_apply ℓ).comp hβ) (hcond ℓ) hg_meas hg_int
      (h := fun θ : ℝ ↦ Complex.exp (-Complex.I * (θ : ℂ))) (by fun_prop)
      (fun θ ↦ by
        rw [show -Complex.I * (θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
      (π := Prod.snd) measurable_snd
    simpa [integral_exp_neg_I_mul_uniformTwoPiMeasure] using hmul
  have hsum := condExp_finsetSum (μ := P) (m := m𝓩.comap z) (s := (Finset.univ : Finset (Fin L)))
    (f := fun ℓ ω ↦ (Real.sqrt (Ξ ω ℓ).p : ℂ) *
      Complex.exp (-Complex.I * (β ω ℓ : ℂ)) *
      pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i)
    (fun ℓ _ ↦ integrable_pathTerm M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hp_int ℓ i)
  have hzero : (∑ ℓ : Fin L, P[fun ω ↦ (Real.sqrt (Ξ ω ℓ).p : ℂ) *
      Complex.exp (-Complex.I * (β ω ℓ : ℂ)) *
      pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i | m𝓩.comap z]) =ᵐ[P] 0 := by
    have hall : ∀ ℓ ∈ (Finset.univ : Finset (Fin L)),
        P[fun ω ↦ (Real.sqrt (Ξ ω ℓ).p : ℂ) *
          Complex.exp (-Complex.I * (β ω ℓ : ℂ)) *
          pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i | m𝓩.comap z] =ᵐ[P] 0 := by
      intro ℓ _
      refine (condExp_congr_ae (ae_of_all _ fun ω ↦ by ring)).trans (hterm ℓ)
    filter_upwards [ae_ball_iff (Finset.countable_toSet Finset.univ) |>.mpr hall] with ω hω
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact Finset.sum_eq_zero fun ℓ hℓ ↦ hω ℓ hℓ
  have hfn : (fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i) =
      ∑ ℓ : Fin L, fun ω ↦ (Real.sqrt (Ξ ω ℓ).p : ℂ) *
        Complex.exp (-Complex.I * (β ω ℓ : ℂ)) *
        pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (Ξ ω ℓ) i := by
    ext ω
    simp [channelVec_apply, Finset.sum_apply]
  change P[fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i | m𝓩.comap z] =ᵐ[P] 0
  rw [hfn]
  exact hsum.trans hzero

/-- Event-conditioned corollary of `condChannelMean_ae_eq_zero`: for every measurable
side-information event $A \subseteq \mathcal{Z}$, $\mathbb{E}[\bm{H} \mid \bm{z} \in A] = \bm{0}$.
-/
theorem eventChannelMean_eq_zero (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_int : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hcond : HasMarginalCondUniformPhases β Ξ z P)
    {A : Set 𝓩} (hA : MeasurableSet A) :
    eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A = 0 := by
  ext i
  simp only [eventChannelMean, Pi.zero_apply, ProbabilityTheory.cond, integral_smul_measure]
  have hH_int : Integrable (fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i) P := by
    simp only [channelVec_apply]
    exact integrable_finsetSum _ fun ℓ _ ↦
      integrable_pathTerm M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hp_int ℓ i
  have hm : MeasurableSet[m𝓩.comap z] (z ⁻¹' A) := ⟨A, hA, rfl⟩
  rw [← setIntegral_condExp hz.comap_le hH_int hm]
  have hae :
      P[fun ω ↦ channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω) i | m𝓩.comap z] =ᵐ[P] 0 :=
    condChannelMean_ae_eq_zero M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_int hcond i
  rw [setIntegral_congr_ae (hz hA) (hae.mono fun ω hω _ ↦ hω)]
  simp

/-- **Theorem 1 — Conditional Second-Moment Reduction to Diagonal Path Sum**
(, `letter_arxiv.tex:275, 292`): under joint conditional phase
uniformity `HasJointCondUniformPhases β Ξ z P`, all off-diagonal cross-path terms $\ell \neq \ell'$
vanish in conditional expectation given $\bm{z}$, reducing $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}}
\mid \bm{z}]$ almost everywhere to
$\mathbb{E}[\mathrm{diagonalChannelCov}(\bm{\Xi}) \mid \bm{z}]$. -/
theorem condChannelCov_ae_eq_condExp_diagonalChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_int : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P)
    (i j : ChannelIndex M_SC M_SN M_R M_T) :
    (fun ω ↦ condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i j) =ᵐ[P]
      P[fun ω ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) i j | m𝓩.comap z] := by
  let gPair (ℓ ℓ' : Fin L) (p : ChannelParams L × 𝓩) : ℂ :=
    (Real.sqrt (p.1 ℓ).p : ℂ) * (Real.sqrt (p.1 ℓ').p : ℂ) *
      pathCrossMatrix M_SC M_SN M_R M_T Δf ΔT (p.1 ℓ) (p.1 ℓ') i j
  let hPair (ℓ ℓ' : Fin L) (b : Fin L → ℝ) : ℂ :=
    Complex.exp (-Complex.I * (b ℓ : ℂ)) * Complex.exp (Complex.I * (b ℓ' : ℂ))
  have hg_meas (ℓ ℓ' : Fin L) : StronglyMeasurable (gPair ℓ ℓ') := by
    have hpℓ : Measurable fun p : ChannelParams L × 𝓩 ↦ p.1 ℓ :=
      (measurable_pi_apply ℓ).comp measurable_fst
    have hpℓ' : Measurable fun p : ChannelParams L × 𝓩 ↦ p.1 ℓ' :=
      (measurable_pi_apply ℓ').comp measurable_fst
    have h1 : StronglyMeasurable fun p : ChannelParams L × 𝓩 ↦ (Real.sqrt (p.1 ℓ).p : ℂ) :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).stronglyMeasurable.comp_measurable
        (measurable_pathParams_p.comp hpℓ)
    have h2 : StronglyMeasurable fun p : ChannelParams L × 𝓩 ↦ (Real.sqrt (p.1 ℓ').p : ℂ) :=
      (Complex.continuous_ofReal.comp Real.continuous_sqrt).stronglyMeasurable.comp_measurable
        (measurable_pathParams_p.comp hpℓ')
    have h3 : StronglyMeasurable fun p : ChannelParams L × 𝓩 ↦
        pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (p.1 ℓ) i :=
      (stronglyMeasurable_pathSteeringVec_apply M_SC M_SN M_R M_T Δf ΔT i).comp_measurable hpℓ
    have h4 : StronglyMeasurable fun p : ChannelParams L × 𝓩 ↦
        star (pathSteeringVec M_SC M_SN M_R M_T Δf ΔT (p.1 ℓ') j) :=
      ((stronglyMeasurable_pathSteeringVec_apply M_SC M_SN M_R M_T Δf ΔT j).comp_measurable
        hpℓ').star
    exact (h1.mul h2).mul (h3.mul h4)
  have hg_int (ℓ ℓ' : Fin L) : Integrable (fun ω ↦ gPair ℓ ℓ' (Ξ ω, z ω)) P :=
    integrable_gPair M_SC M_SN M_R M_T L Δf ΔT hΞ hp_int ℓ ℓ' i j
  have hh_meas (ℓ ℓ' : Fin L) : StronglyMeasurable (hPair ℓ ℓ') := by
    dsimp [hPair]; fun_prop
  have hh_bdd (ℓ ℓ' : Fin L) (b : Fin L → ℝ) : ‖hPair ℓ ℓ' b‖ ≤ 1 := by
    simp only [hPair, norm_mul,
      show -Complex.I * (b ℓ : ℂ) = ((-b ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (b ℓ' : ℂ) = ((b ℓ' : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  have hterm (ℓ ℓ' : Fin L) :
      P[fun ω ↦ gPair ℓ ℓ' (Ξ ω, z ω) * hPair ℓ ℓ' (β ω) | m𝓩.comap z] =ᵐ[P]
        if ℓ = ℓ' then P[fun ω ↦ gPair ℓ ℓ (Ξ ω, z ω) | m𝓩.comap z] else 0 := by
    have hmul := condExp_mul_of_hasCondDistrib_const (hΞ.prodMk hz) hβ hcond
      (hg_meas ℓ ℓ') (hg_int ℓ ℓ') (hh_meas ℓ ℓ') (hh_bdd ℓ ℓ') (π := Prod.snd) measurable_snd
    rw [show (∫ y, hPair ℓ ℓ' y ∂uniformPhaseVecMeasure L) = if ℓ = ℓ' then 1 else 0 from
      integral_exp_phase_pair_uniformPhaseVecMeasure L ℓ ℓ'] at hmul
    by_cases h : ℓ = ℓ'
    · subst h; simpa using hmul
    · simpa [h] using hmul
  have hprod_int (ℓ ℓ' : Fin L) :
      Integrable (fun ω ↦ gPair ℓ ℓ' (Ξ ω, z ω) * hPair ℓ ℓ' (β ω)) P :=
    (Integrable.bdd_mul (c := 1) (hg_int ℓ ℓ')
      ((hh_meas ℓ ℓ').comp_measurable hβ).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ hh_bdd ℓ ℓ' (β ω))).congr (ae_of_all _ fun ω ↦ mul_comm _ _)
  have houter_eq : (fun ω ↦ vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
      (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) i j) =
      ∑ p : Fin L × Fin L, fun ω ↦ gPair p.1 p.2 (Ξ ω, z ω) * hPair p.1 p.2 (β ω) := by
    ext ω
    rw [vecOuter_channelVec_self, ← Finset.sum_product']
    simp only [Finset.univ_product_univ, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_apply, gPair, hPair]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hdiag_eq : (fun ω ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) i j) =
      ∑ ℓ : Fin L, fun ω ↦ gPair ℓ ℓ (Ξ ω, z ω) := by
    ext ω
    simp only [diagonalChannelCov_def, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, Finset.sum_apply, gPair, pathCovMatrix_def]
  change P[fun ω ↦ vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
      (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) i j | m𝓩.comap z] =ᵐ[P] _
  rw [houter_eq, hdiag_eq]
  have hsum₁ := condExp_finsetSum (μ := P) (m := m𝓩.comap z)
    (s := (Finset.univ : Finset (Fin L × Fin L)))
    (f := fun p ω ↦ gPair p.1 p.2 (Ξ ω, z ω) * hPair p.1 p.2 (β ω))
    (fun p _ ↦ hprod_int p.1 p.2)
  have hsum₂ := condExp_finsetSum (μ := P) (m := m𝓩.comap z)
    (s := (Finset.univ : Finset (Fin L)))
    (f := fun ℓ ω ↦ gPair ℓ ℓ (Ξ ω, z ω))
    (fun ℓ _ ↦ hg_int ℓ ℓ)
  refine hsum₁.trans (Filter.EventuallyEq.trans ?_ hsum₂.symm)
  have hall : ∀ p ∈ (Finset.univ : Finset (Fin L × Fin L)),
      P[fun ω ↦ gPair p.1 p.2 (Ξ ω, z ω) * hPair p.1 p.2 (β ω) | m𝓩.comap z] =ᵐ[P]
        if p.1 = p.2 then P[fun ω ↦ gPair p.1 p.1 (Ξ ω, z ω) | m𝓩.comap z] else 0 :=
    fun p _ ↦ hterm p.1 p.2
  filter_upwards [ae_ball_iff (Finset.countable_toSet Finset.univ) |>.mpr hall] with ω hω
  simp only [Finset.sum_apply]
  rw [Finset.sum_congr rfl fun p hp ↦ hω p hp]
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp [apply_ite (fun g : Ω → ℂ ↦ g ω)]

/-- Pointwise four-domain Toeplitz structure of the conditional expectation of
`diagonalChannelCov`: for every $\omega \in \Omega$, the matrix of conditional expectations
$(i, j) \mapsto P[\omega' \mapsto \mathrm{diagonalChannelCov}(\bm{\Xi}(\omega'))_{i, j} \mid
\sigma(\bm{z})](\omega)$ is four-domain Toeplitz. -/
theorem isFourDomainToeplitz_condExp_diagonalChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    (Ξ : Ω → ChannelParams L) (z : Ω → 𝓩) (P : Measure Ω) (ω : Ω) :
    IsFourDomainToeplitz (Matrix.of fun i j ↦
      P[fun ω' ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') i j | m𝓩.comap z] ω) := by
  rw [isFourDomainToeplitz_iff_forall_channelLag_eq]
  intro i j i' j' hlag
  simp only [Matrix.of_apply]
  have hfun : (fun ω' ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') i j) =
      (fun ω' ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') i' j') := by
    ext ω'
    exact (isFourDomainToeplitz_iff_forall_channelLag_eq.mp
      (isFourDomainToeplitzCov_diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω')).1)
      i j i' j' hlag
  rw [hfun]

/-- For any measure $\mu$ on $\Omega$, the entrywise conditional expectation of a
positive-semidefinite matrix-valued integrable random variable
$M : \Omega \to \mathrm{Matrix}\ \iota\ \iota\ \mathbb{C}$ is almost everywhere positive
semidefinite. -/
theorem posSemidef_condExp_matrix_ae {ι : Type*} [Finite ι]
    (μ : Measure Ω) (m : MeasurableSpace Ω) (M : Ω → Matrix ι ι ℂ)
    (hM_int : ∀ i j : ι, Integrable (fun ω ↦ M ω i j) μ)
    (hM_psd : ∀ ω, (M ω).PosSemidef) :
    ∀ᵐ ω ∂μ, (Matrix.of fun i j ↦ μ[fun ω' ↦ M ω' i j | m] ω).PosSemidef := by
  classical
  cases nonempty_fintype ι
  let C (ω : Ω) : Matrix ι ι ℂ := Matrix.of fun i j ↦ μ[fun ω' ↦ M ω' i j | m] ω
  have hHerm : ∀ᵐ ω ∂μ, (C ω).IsHermitian := by
    have hall : ∀ p ∈ (Finset.univ : Finset (ι × ι)),
        (fun ω ↦ star (C ω p.2 p.1)) =ᵐ[μ] fun ω ↦ C ω p.1 p.2 := by
      intro p _
      have hconj := (Complex.conjCLE.toContinuousLinearMap.comp_condExp_comm
        (m := m) (hM_int p.2 p.1)).symm
      have hstar : (fun ω' ↦ (Complex.conjCLE : ℂ → ℂ) (M ω' p.2 p.1)) =
          fun ω' ↦ M ω' p.1 p.2 := by
        ext ω'
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hM_psd ω').1 p.1) p.2
      filter_upwards [hconj] with ω hω
      change star (μ[fun ω' ↦ M ω' p.2 p.1 | m] ω) = μ[fun ω' ↦ M ω' p.1 p.2 | m] ω
      rw [← hstar]
      exact hω.symm
    filter_upwards [ae_ball_iff (Finset.countable_toSet Finset.univ) |>.mpr hall] with ω hω
    ext i j
    exact hω (i, j) (Finset.mem_univ _)
  let toC : ℚ × ℚ → ℂ := fun p ↦ Complex.equivRealProdCLM.symm ((p.1 : ℝ), (p.2 : ℝ))
  let toVec : (ι → ℚ × ℚ) → (ι → ℂ) := Pi.map (fun _ ↦ toC)
  have hq : ∀ᵐ ω ∂μ, ∀ q : ι → ℚ × ℚ, 0 ≤ star (toVec q) ⬝ᵥ (C ω *ᵥ toVec q) := by
    rw [ae_all_iff]
    intro q
    let x : ι → ℂ := toVec q
    have hquad_int : Integrable (fun ω' ↦ star x ⬝ᵥ (M ω' *ᵥ x)) μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hM_int i j).mul_const (x j)).const_mul (star (x i))
    have hquad_ce :
        μ[fun ω' ↦ star x ⬝ᵥ (M ω' *ᵥ x) | m] =ᵐ[μ] fun ω ↦ star x ⬝ᵥ (C ω *ᵥ x) := by
      have hfn : (fun ω' ↦ star x ⬝ᵥ (M ω' *ᵥ x)) =
          ∑ p : ι × ι, fun ω' ↦ (star (x p.1) * x p.2) • M ω' p.1 p.2 := by
        ext ω'
        rw [← Finset.univ_product_univ, Finset.sum_product]
        simp only [dotProduct, mulVec, Finset.sum_apply, smul_eq_mul, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hsum := condExp_finsetSum (μ := μ) (m := m) (s := (Finset.univ : Finset (ι × ι)))
        (f := fun p ω' ↦ (star (x p.1) * x p.2) • M ω' p.1 p.2)
        (fun p _ ↦ (hM_int p.1 p.2).const_mul _)
      have hterm (p : ι × ι) :
          μ[fun ω' ↦ (star (x p.1) * x p.2) • M ω' p.1 p.2 | m] =ᵐ[μ]
            fun ω ↦ (star (x p.1) * x p.2) • C ω p.1 p.2 :=
        condExp_smul (star (x p.1) * x p.2) (fun ω' ↦ M ω' p.1 p.2) m
      have hsum_ae :
          (∑ p : ι × ι, μ[fun ω' ↦ (star (x p.1) * x p.2) • M ω' p.1 p.2 | m]) =ᵐ[μ]
            fun ω ↦ star x ⬝ᵥ (C ω *ᵥ x) := by
        filter_upwards [ae_ball_iff (Finset.countable_toSet Finset.univ) |>.mpr
          (fun p _ ↦ hterm p)] with ω hω
        simp only [Finset.sum_apply]
        rw [Finset.sum_congr rfl fun p hp ↦ hω p hp]
        rw [← Finset.univ_product_univ, Finset.sum_product]
        simp only [C, dotProduct, mulVec, Matrix.of_apply, smul_eq_mul, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hfn]
      exact hsum.trans hsum_ae
    have hre : 0 ≤ᵐ[μ] fun ω ↦ (star x ⬝ᵥ (C ω *ᵥ x)).re := by
      have hnonneg : 0 ≤ᵐ[μ] fun ω' ↦ (star x ⬝ᵥ (M ω' *ᵥ x)).re :=
        ae_of_all _ fun ω' ↦ (Complex.nonneg_iff.mp ((hM_psd ω').dotProduct_mulVec_nonneg x)).1
      have hcomm := Complex.reCLM.comp_condExp_comm (m := m) hquad_int
      filter_upwards [condExp_nonneg hnonneg, hcomm, hquad_ce] with ω h1 h2 h3
      have h2' : (μ[fun ω' ↦ star x ⬝ᵥ (M ω' *ᵥ x) | m] ω).re =
          μ[fun ω' ↦ (star x ⬝ᵥ (M ω' *ᵥ x)).re | m] ω := h2
      rw [← h3, h2']
      exact h1
    have him : (fun ω ↦ (star x ⬝ᵥ (C ω *ᵥ x)).im) =ᵐ[μ] 0 := by
      have him0 : (fun ω' ↦ (star x ⬝ᵥ (M ω' *ᵥ x)).im) = (0 : Ω → ℝ) := by
        ext ω'
        exact (Complex.nonneg_iff.mp ((hM_psd ω').dotProduct_mulVec_nonneg x)).2.symm
      have hcomm := Complex.imCLM.comp_condExp_comm (m := m) hquad_int
      filter_upwards [hcomm, hquad_ce] with ω h2 h3
      have h2' : (μ[fun ω' ↦ star x ⬝ᵥ (M ω' *ᵥ x) | m] ω).im =
          μ[fun ω' ↦ (star x ⬝ᵥ (M ω' *ᵥ x)).im | m] ω := h2
      change (star x ⬝ᵥ (C ω *ᵥ x)).im = 0
      rw [← h3, h2', him0, condExp_zero]
      rfl
    filter_upwards [hre, him] with ω hre_ω him_ω
    exact Complex.nonneg_iff.mpr ⟨hre_ω, him_ω.symm⟩
  have hd_C : DenseRange toC :=
    Complex.equivRealProdCLM.symm.surjective.denseRange.comp
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
      Complex.equivRealProdCLM.symm.continuous
  have hd_vec : DenseRange toVec := DenseRange.piMap fun _ ↦ hd_C
  filter_upwards [hHerm, hq] with ω hHerm_ω hq_ω
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm_ω, fun x ↦ ?_⟩
  have hcl : IsClosed {y : ι → ℂ | 0 ≤ star y ⬝ᵥ (C ω *ᵥ y)} := by
    refine isClosed_le continuous_const ?_
    simp only [dotProduct, mulVec]
    fun_prop
  have hsub : Set.range toVec ⊆ {y : ι → ℂ | 0 ≤ star y ⬝ᵥ (C ω *ᵥ y)} := by
    rintro _ ⟨q, rfl⟩
    exact hq_ω q
  exact hcl.closure_subset_iff.mpr hsub (hd_vec.closure_range ▸ Set.mem_univ x)

/-- Under joint conditional phase uniformity `HasJointCondUniformPhases β Ξ z P`, the conditional
second-moment matrix $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}](\omega)$ is four-domain
Toeplitz for $P$-almost every $\omega \in \Omega$. -/
theorem isFourDomainToeplitz_condChannelCov_ae (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_int : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P) :
    ∀ᵐ ω ∂P, IsFourDomainToeplitz (condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω) := by
  have hall : ∀ p ∈ (Finset.univ : Finset
      (ChannelIndex M_SC M_SN M_R M_T × ChannelIndex M_SC M_SN M_R M_T)),
      (fun ω ↦ condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω p.1 p.2) =ᵐ[P]
        P[fun ω ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) p.1 p.2 | m𝓩.comap z] :=
    fun p _ ↦ condChannelCov_ae_eq_condExp_diagonalChannelCov
      M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_int hcond p.1 p.2
  filter_upwards [ae_ball_iff (Finset.countable_toSet Finset.univ) |>.mpr hall] with ω hω
  have hmat : condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω =
      Matrix.of fun i j ↦
        P[fun ω' ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω') i j | m𝓩.comap z] ω := by
    ext i j
    exact hω (i, j) (Finset.mem_univ _)
  rw [hmat]
  exact isFourDomainToeplitz_condExp_diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ z P ω

/-- For any measurable $\bm{H}$ with integrable square-root power products, the conditional
second-moment matrix $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}](\omega)$ is positive
semidefinite for $P$-almost every $\omega \in \Omega$. -/
theorem posSemidef_condChannelCov_ae (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    (hβ : Measurable β) (hΞ : Measurable Ξ)
    (hp_int : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P) :
    ∀ᵐ ω ∂P, (condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω).PosSemidef := by
  refine posSemidef_condExp_matrix_ae P (m𝓩.comap z)
    (fun ω ↦ vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
      (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)))
    (fun i j ↦ ?_) (fun ω ↦ posSemidef_vecOuter_self _)
  simp only [vecOuter_channelVec_self, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine integrable_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun ℓ' _ ↦ ?_
  have hg := integrable_gPair M_SC M_SN M_R M_T L Δf ΔT hΞ hp_int ℓ ℓ' i j
  have hf : AEStronglyMeasurable (fun ω ↦
      Complex.exp (-Complex.I * (β ω ℓ : ℂ)) * Complex.exp (Complex.I * (β ω ℓ' : ℂ))) P := by
    have hβℓ := (measurable_pi_apply ℓ).comp hβ
    have hβℓ' := (measurable_pi_apply ℓ').comp hβ
    fun_prop
  have hfb : ∀ᵐ ω ∂P,
      ‖Complex.exp (-Complex.I * (β ω ℓ : ℂ)) * Complex.exp (Complex.I * (β ω ℓ' : ℂ))‖ ≤
        (1 : ℝ) :=
    ae_of_all _ fun ω ↦ by
      simp only [norm_mul,
        show -Complex.I * (β ω ℓ : ℂ) = ((-β ω ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (β ω ℓ' : ℂ) = ((β ω ℓ' : ℝ) : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
  exact (Integrable.bdd_mul (c := 1) hg hf hfb).congr (ae_of_all _ fun ω ↦ by dsimp; ring)

/-- Under joint conditional phase uniformity `HasJointCondUniformPhases β Ξ z P`, the conditional
second-moment matrix $\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}](\omega)$ belongs to the
four-domain Toeplitz covariance cone $\bar{\mathcal{C}}_{\mathcal{T}}$ for $P$-almost every
$\omega \in \Omega$, directly matching equation . -/
theorem mem_fourDomainToeplitzCovSet_condChannelCov_ae (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_int : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P) :
    ∀ᵐ ω ∂P, condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω ∈
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T := by
  filter_upwards [isFourDomainToeplitz_condChannelCov_ae M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz
      hp_int hcond,
    posSemidef_condChannelCov_ae M_SC M_SN M_R M_T L Δf ΔT (z := z) hβ hΞ hp_int]
    with ω htoep hpsd
  exact ⟨htoep, hpsd⟩

/-- For any measure $\mu$ on $\Omega$, integrating a family of positive-semidefinite matrices
$M : \Omega \to \mathrm{Matrix}\ \iota\ \iota\ \mathbb{C}$ entrywise produces a
positive-semidefinite matrix. -/
theorem posSemidef_matrix_integral {ι : Type*} [Finite ι]
    (μ : Measure Ω) (M : Ω → Matrix ι ι ℂ)
    (hM_int : ∀ i j : ι, Integrable (fun ω ↦ M ω i j) μ)
    (hM_psd : ∀ ω, (M ω).PosSemidef) :
    (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ).PosSemidef := by
  cases nonempty_fintype ι
  refine (Matrix.posSemidef_iff_dotProduct_mulVec).mpr ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hM_psd ω).1 i) j
  · have hquad_int : Integrable (fun ω ↦ star x ⬝ᵥ (M ω *ᵥ x)) μ := by
      simp only [dotProduct, mulVec, Finset.mul_sum]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
        ((hM_int i j).mul_const (x j)).const_mul (star (x i))
    have hquad : star x ⬝ᵥ ((Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ) *ᵥ x) =
        ∫ ω, star x ⬝ᵥ (M ω *ᵥ x) ∂μ := by
      simp only [dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum, Pi.star_apply]
      refine Eq.trans ?_ (integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          ((hM_int i j).mul_const (x j)).const_mul (star (x i))).symm
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Eq.trans ?_ (integral_finsetSum Finset.univ fun j _ ↦
        ((hM_int i j).mul_const (x j)).const_mul (star (x i))).symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_mul_const]
    rw [hquad, Complex.nonneg_iff]
    have hre : (∫ ω, star x ⬝ᵥ (M ω *ᵥ x) ∂μ).re =
        ∫ ω, (star x ⬝ᵥ (M ω *ᵥ x)).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hquad_int).symm
    have him : (∫ ω, star x ⬝ᵥ (M ω *ᵥ x) ∂μ).im =
        ∫ ω, (star x ⬝ᵥ (M ω *ᵥ x)).im ∂μ :=
      (Complex.imCLM.integral_comp_comm hquad_int).symm
    rw [hre, him]
    refine ⟨integral_nonneg fun ω ↦ ?_, ?_⟩
    · exact (Complex.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd ω)).2 x)).1
    · have hzero : (fun ω ↦ (star x ⬝ᵥ (M ω *ᵥ x)).im) = 0 := by
        ext ω
        exact (Complex.nonneg_iff.mp
          ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hM_psd ω)).2 x)).2.symm
      simp [hzero]

/-- For every measurable side-information event $A \subseteq \mathcal{Z}$, under joint conditional
phase uniformity `HasJointCondUniformPhases β Ξ z P`, the event-conditioned covariance matrix
$\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z} \in A]$ equals the event-conditioned expectation
of `diagonalChannelCov` and belongs to the four-domain Toeplitz covariance cone
$\bar{\mathcal{C}}_{\mathcal{T}}$. -/
theorem mem_fourDomainToeplitzCovSet_eventChannelCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_int : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P)
    {A : Set 𝓩} (hA : MeasurableSet A) :
    eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A ∈
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T := by
  have hdiag_int (i j : ChannelIndex M_SC M_SN M_R M_T) :
      Integrable (fun ω ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) i j) P := by
    simp only [diagonalChannelCov_def, Matrix.sum_apply, Matrix.smul_apply,
      Complex.real_smul, Complex.ofReal_mul, pathCovMatrix_def]
    exact integrable_finsetSum _ fun ℓ _ ↦
      integrable_gPair M_SC M_SN M_R M_T L Δf ΔT hΞ hp_int ℓ ℓ i j
  have heq : eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A =
      Matrix.of fun i j ↦
        ∫ ω, diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) i j ∂(P[|z ⁻¹' A]) := by
    ext i j
    simp only [eventChannelCov, Matrix.of_apply, ProbabilityTheory.cond, integral_smul_measure]
    congr 1
    have hm : MeasurableSet[m𝓩.comap z] (z ⁻¹' A) := ⟨A, hA, rfl⟩
    have houter_int : Integrable (fun ω ↦
        vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
          (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) i j) P := by
      simp only [vecOuter_channelVec_self, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      refine integrable_finsetSum _ fun ℓ _ ↦ integrable_finsetSum _ fun ℓ' _ ↦ ?_
      have hg := integrable_gPair M_SC M_SN M_R M_T L Δf ΔT hΞ hp_int ℓ ℓ' i j
      have hf : AEStronglyMeasurable (fun ω ↦
          Complex.exp (-Complex.I * (β ω ℓ : ℂ)) * Complex.exp (Complex.I * (β ω ℓ' : ℂ))) P := by
        have hβℓ := (measurable_pi_apply ℓ).comp hβ
        have hβℓ' := (measurable_pi_apply ℓ').comp hβ
        fun_prop
      have hfb : ∀ᵐ ω ∂P,
          ‖Complex.exp (-Complex.I * (β ω ℓ : ℂ)) * Complex.exp (Complex.I * (β ω ℓ' : ℂ))‖ ≤
            (1 : ℝ) :=
        ae_of_all _ fun ω ↦ by
          simp only [norm_mul,
            show -Complex.I * (β ω ℓ : ℂ) = ((-β ω ℓ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            show Complex.I * (β ω ℓ' : ℂ) = ((β ω ℓ' : ℝ) : ℂ) * Complex.I by ring,
            Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
      exact (Integrable.bdd_mul (c := 1) hg hf hfb).congr (ae_of_all _ fun ω ↦ by dsimp; ring)
    rw [← setIntegral_condExp hz.comap_le houter_int hm,
      ← setIntegral_condExp hz.comap_le (hdiag_int i j) hm]
    have hae : P[fun ω ↦ vecOuter (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω))
        (channelVec M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) (β ω)) i j | m𝓩.comap z] =ᵐ[P]
        P[fun ω ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω) i j | m𝓩.comap z] :=
      condChannelCov_ae_eq_condExp_diagonalChannelCov
        M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_int hcond i j
    exact setIntegral_congr_ae (hz hA) (hae.mono fun ω hω _ ↦ hω)
  rw [mem_fourDomainToeplitzCovSet_iff, heq]
  refine ⟨?_, ?_⟩
  · rw [isFourDomainToeplitz_iff_forall_channelLag_eq]
    intro i j i' j' hlag
    simp only [Matrix.of_apply]
    congr 1; ext ω
    exact (isFourDomainToeplitz_iff_forall_channelLag_eq.mp
      (isFourDomainToeplitzCov_diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω)).1)
      i j i' j' hlag
  · refine posSemidef_matrix_integral (P[|z ⁻¹' A])
      (fun ω ↦ diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω)) (fun i j ↦ ?_)
      (fun ω ↦ (isFourDomainToeplitzCov_diagonalChannelCov M_SC M_SN M_R M_T L Δf ΔT (Ξ ω)).2)
    rw [ProbabilityTheory.cond]
    by_cases h0 : P (z ⁻¹' A) = 0
    · simp [Measure.restrict_eq_zero.mpr h0]
    · exact (hdiag_int i j).restrict.smul_measure (ENNReal.inv_ne_top.mpr h0)

/-- **Theorem 1** (, equation ,
`letter_arxiv.tex:202-215`): for the multi-path channel $\bm{H}$ defined by
 with steering vectors –, if
conditional phase uniformity  (`HasJointCondUniformPhases β Ξ z P`)
holds given $(\bm{\Xi}, \bm{z})$, then for every measurable side-information event $A \subseteq
\mathcal{Z}$ (and almost everywhere as a conditional expectation given $\sigma(\bm{z})$),
$$\mathbb{E}[\bm{H} \mid \bm{z}] = \bm{0} \quad \text{and} \quad
\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z}] \in \bar{\mathcal{C}}_{\mathcal{T}}.$$ -/
theorem beta_main (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_sqrt : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hp_prod : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P) :
    (∀ i : ChannelIndex M_SC M_SN M_R M_T,
      (fun ω ↦ condChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω i) =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, condChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P ω ∈
      fourDomainToeplitzCovSet M_SC M_SN M_R M_T) ∧
    (∀ ⦃A : Set 𝓩⦄, MeasurableSet A →
      eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A = 0 ∧
      eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A ∈
        fourDomainToeplitzCovSet M_SC M_SN M_R M_T) :=
  ⟨fun i ↦ condChannelMean_ae_eq_zero M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_sqrt
      hcond.toMarginal i,
    mem_fourDomainToeplitzCovSet_condChannelCov_ae M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz
      hp_prod hcond,
    fun _ hA ↦ ⟨eventChannelMean_eq_zero M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_sqrt
        hcond.toMarginal hA,
      mem_fourDomainToeplitzCovSet_eventChannelCov M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz
        hp_prod hcond hA⟩⟩

/-- Event-conditioned form of Theorem 1 (, equation ):
for every measurable side-information event $A \subseteq \mathcal{Z}$ (including $A = \mathcal{Z}$
for the unconditioned channel), $\mathbb{E}[\bm{H} \mid \bm{z} \in A] = \bm{0}$ and
$\mathbb{E}[\bm{H}\bm{H}^{\mathrm{H}} \mid \bm{z} \in A] \in \bar{\mathcal{C}}_{\mathcal{T}}$. -/
theorem beta_main_eventCov (M_SC M_SN M_R M_T L : ℕ) (Δf ΔT : ℝ)
    {Ξ : Ω → ChannelParams L} {β : Ω → Fin L → ℝ} {z : Ω → 𝓩} {P : Measure Ω}
    [IsProbabilityMeasure P] (hβ : Measurable β) (hΞ : Measurable Ξ) (hz : Measurable z)
    (hp_sqrt : ∀ ℓ : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p) P)
    (hp_prod : ∀ ℓ ℓ' : Fin L, Integrable (fun ω ↦ Real.sqrt (Ξ ω ℓ).p * Real.sqrt (Ξ ω ℓ').p) P)
    (hcond : HasJointCondUniformPhases β Ξ z P)
    {A : Set 𝓩} (hA : MeasurableSet A) :
    eventChannelMean M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A = 0 ∧
      eventChannelCov M_SC M_SN M_R M_T L Δf ΔT Ξ β z P A ∈
        fourDomainToeplitzCovSet M_SC M_SN M_R M_T :=
  (beta_main M_SC M_SN M_R M_T L Δf ΔT hβ hΞ hz hp_sqrt hp_prod hcond).2.2 hA

end ConditionalMoments

end Papers.arxiv_2406_04282
