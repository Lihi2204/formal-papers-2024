module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, Vitaly Volpert,
   "Existence of stationary solutions for some integro-differential equations with the double
   scale anomalous diffusion", arXiv:2411.19383, https://arxiv.org/abs/2411.19383. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19383/README.md.
-/

public import Papers.arxiv_2411_19383.Defs
public import TauCeti.MeasureTheory.Function.Lp.Convolution

/-!
# Convolution Fourier Identities, Fractional Laplacian Propagation, and Resolvent Bounds in ℝ³

For an integrable kernel `K ∈ L¹(ℝ³)` and a source `G ∈ L¹(ℝ³) ∩ L²(ℝ³)`, this module develops
the Fourier-analytic and `H²(ℝ³)` resolvent estimates for the convolution `(K ⋆ G)(x) =
∫ y, K(y) G(x - y) dy` used in the fixed-point analysis of the double-scale anomalous diffusion
equation `[(-Δ)^{s₁} + (-Δ)^{s₂}] u = K ⋆ G` in `ℝ³` (`1/4 < s₁ < 3/4`, `s₁ < s₂ < 1`):

1. **`L¹ ∩ L²` membership and Bochner–Fourier product identity** (`integrable_convolution_r3`,
   `memLp_two_convolution_r3`, `bochnerFourier_convolution_r3`,
   `bochnerPlancherel_convolution_ae_r3`): `(K ⋆ G)ˆ(p) = (2π)^{3/2} K̂(p) Ĝ(p)`.
2. **Spectral fractional Laplacian propagation under convolution**
   (`hasSpectralFracLaplacianL2_convolution_r3`): if `(-Δ)^s K ∈ L²(ℝ³)` for `0 ≤ s`, then
   `(-Δ)^s (K ⋆ G) ∈ L²(ℝ³)` with `‖(-Δ)^s (K ⋆ G)‖_{L²} ≤ ‖G‖_{L¹} ‖(-Δ)^s K‖_{L²}`.
3. **`H²(ℝ³)` resolvent existence, uniqueness, and radial-splitting bounds**
   (`existsUnique_doubleScale_convolution_H2`, `norm_toLp_sq_doubleScale_convolution_le`,
   `norm_weakLaplacianLp_doubleScale_convolution_le`).

## Main declarations

* `Papers.arxiv_2411_19383.integrable_convolution_r3`,
  `Papers.arxiv_2411_19383.memLp_two_convolution_r3`,
  `Papers.arxiv_2411_19383.bochnerFourier_convolution_r3`,
  `Papers.arxiv_2411_19383.bochnerPlancherel_convolution_ae_r3`.
* `Papers.arxiv_2411_19383.hasSpectralFracLaplacianL2_convolution_r3`.
* `Papers.arxiv_2411_19383.existsUnique_doubleScale_convolution_H2`,
  `Papers.arxiv_2411_19383.norm_toLp_sq_doubleScale_convolution_le`,
  `Papers.arxiv_2411_19383.norm_weakLaplacianLp_doubleScale_convolution_le`.

## Source correspondence

* `main.tex` (`arXiv:2411.19383v1`):
  * Fourier transform & `L^∞` bound (`\label{f}`, lines `591–607`, `766–773`,
    `974–981`): `bochnerFourier_convolution_r3`, `bochnerPlancherel_convolution_ae_r3`.
  * Radial-splitting `L²` resolvent estimate (`\label{ub1}`,
    lines `611–645`, `775–795`, `983–1005`): `norm_toLp_sq_doubleScale_convolution_le`.
  * Laplacian `L²` bound via `(-Δ)^{1-s₁}` (`\label{32}`, lines `700–712`,
    `852–868`, `1071–1099`): `hasSpectralFracLaplacianL2_convolution_r3`,
    `existsUnique_doubleScale_convolution_H2`, `norm_weakLaplacianLp_doubleScale_convolution_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_19383

open ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev
open PaperLib PaperLib.RealFracSobolev
open scoped ContDiff Convolution ENNReal FourierTransform InnerProductSpace Real Topology

section ConvolutionL1L2

/-- Convolution `K ⋆ G` of two `L¹(ℝ³)` functions belongs to `L¹(ℝ³)`. -/
theorem integrable_convolution_r3 {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) :
    Integrable (K ⋆[lsmul ℝ ℝ, volume] G) volume :=
  hK.integrable_convolution (lsmul ℝ ℝ) hG

/-- Young `L¹ * L² → L²` regularity on `ℝ³`: if `K ∈ L¹(ℝ³)` and `G ∈ L²(ℝ³)`, then
`K ⋆ G ∈ L²(ℝ³)`. -/
theorem memLp_two_convolution_r3 {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG₂ : MemLp G 2 volume) :
    MemLp (K ⋆[lsmul ℝ ℝ, volume] G) 2 volume :=
  (Lp.memLp (convolutionLp ENNReal.ofNat_ne_top K volume (hG₂.toLp G))).ae_eq
    (convolutionLp_ae_eq_convolution ENNReal.ofNat_ne_top hK hG₂)

private lemma bochnerFourier_ofReal_r3_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ)) p =
      ((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (f x : ℂ) := by
  rw [MeasureTheory.bochnerFourier_apply, finrank_euclideanSpace_fin, Nat.cast_ofNat]
  simp only [smul_eq_mul]

private lemma integrable_exp_mul_convolution_integrand
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) (p : EuclideanSpace ℝ (Fin 3)) :
    Integrable (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((K y : ℂ) * (G (x - y) : ℂ)))
      (volume.prod volume) := by
  have hreal := hK.convolution_integrand (lsmul ℝ ℝ) hG
  have hmeas : AEStronglyMeasurable
      (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((K y : ℂ) * (G (x - y) : ℂ)))
      (volume.prod volume) := by
    have hexp : Continuous fun q : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-(⟪q.1, p⟫_ℝ : ℂ) * Complex.I) := by
      fun_prop
    have hprod_meas : AEStronglyMeasurable
        (Function.uncurry fun x y : EuclideanSpace ℝ (Fin 3) ↦ ((K y : ℂ) * (G (x - y) : ℂ)))
        (volume.prod volume) := by
      have h1 := Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hK.aestronglyMeasurable.convolution_integrand (lsmul ℝ ℝ) hG.aestronglyMeasurable)
      refine h1.congr (.of_forall fun ⟨x, y⟩ ↦ ?_)
      simp [Function.uncurry_apply_pair, lsmul_apply, smul_eq_mul]
    exact hexp.aestronglyMeasurable.mul hprod_meas
  refine hreal.norm.mono' hmeas (.of_forall fun ⟨x, y⟩ ↦ ?_)
  dsimp only [Function.uncurry_apply_pair, lsmul_apply, smul_eq_mul]
  rw [norm_mul, norm_mul, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Complex.norm_real]

/-- Bochner–Fourier convolution product identity `(K ⋆ G)ˆ(p) = (2π)^{3/2} K̂(p) Ĝ(p)` on `ℝ³`
for `K, G ∈ L¹(ℝ³)`. -/
theorem bochnerFourier_convolution_r3 {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) (p : EuclideanSpace ℝ (Fin 3)) :
    MeasureTheory.bochnerFourier (fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) p =
      ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
        (MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p *
          MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p) := by
  rw [bochnerFourier_ofReal_r3_apply, bochnerFourier_ofReal_r3_apply,
    bochnerFourier_ofReal_r3_apply]
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hconst : ((2 * Real.pi) ^ ((3 : ℝ) / 2)) *
      (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2))) =
        (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_add h2pi_pos, ← Real.rpow_add h2pi_pos]
    congr 1
    ring
  have hconv_eq :
      (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) =
      (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (K x : ℂ)) *
      (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (G x : ℂ)) := by
    have hstep1 :
        (∫ x : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) =
        ∫ x : EuclideanSpace ℝ (Fin 3), ∫ y : EuclideanSpace ℝ (Fin 3),
          Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((K y : ℂ) * (G (x - y) : ℂ)) := by
      refine integral_congr_ae ?_
      filter_upwards [(hK.convolution_integrand (lsmul ℝ ℝ) hG).prod_right_ae] with x hint_y
      rw [convolution_lsmul]
      change Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) *
          Complex.ofRealCLM (∫ y, K y • G (x - y)) = _
      simp only [lsmul_apply] at hint_y
      rw [← Complex.ofRealCLM.integral_comp_comm hint_y, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp only [Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [hstep1, integral_integral_swap (integrable_exp_mul_convolution_integrand hK hG p)]
    have hinner :
        (fun y : EuclideanSpace ℝ (Fin 3) ↦
          ∫ x : EuclideanSpace ℝ (Fin 3),
            Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * ((K y : ℂ) * (G (x - y) : ℂ))) =
        fun y : EuclideanSpace ℝ (Fin 3) ↦
          (Complex.exp (-(⟪y, p⟫_ℝ : ℂ) * Complex.I) * (K y : ℂ)) *
            ∫ x : EuclideanSpace ℝ (Fin 3),
              Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (G x : ℂ) := by
      ext y
      rw [← integral_add_right_eq_self _ y]
      have hshift :
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            Complex.exp (-(⟪x + y, p⟫_ℝ : ℂ) * Complex.I) *
              ((K y : ℂ) * (G (x + y - y) : ℂ))) =
          fun x : EuclideanSpace ℝ (Fin 3) ↦
            (Complex.exp (-(⟪y, p⟫_ℝ : ℂ) * Complex.I) * (K y : ℂ)) *
              (Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (G x : ℂ)) := by
        ext x
        rw [add_sub_cancel_right, inner_add_left, Complex.ofReal_add]
        have hexp_eq : Complex.exp (-((⟪x, p⟫_ℝ : ℂ) + (⟪y, p⟫_ℝ : ℂ)) * Complex.I) =
            Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) *
              Complex.exp (-(⟪y, p⟫_ℝ : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          ring
        rw [hexp_eq]
        ring
      rw [hshift, integral_const_mul]
    rw [hinner, integral_mul_const]
  rw [hconv_eq, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  calc (((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
        ((∫ x, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (K x : ℂ)) *
          (∫ x, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (G x : ℂ)))
      = ((((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          (((2 * Real.pi) ^ (-(3 : ℝ) / 2)) * ((2 * Real.pi) ^ (-(3 : ℝ) / 2)))) : ℝ) : ℂ) *
          ((∫ x, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (K x : ℂ)) *
            (∫ x, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (G x : ℂ))) := by
        rw [hconst]
    _ = (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
              (∫ x, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (K x : ℂ)) *
            ((((2 * Real.pi) ^ (-(3 : ℝ) / 2) : ℝ) : ℂ) *
              (∫ x, Complex.exp (-(⟪x, p⟫_ℝ : ℂ) * Complex.I) * (G x : ℂ)))) := by
        push_cast
        ring

private lemma memLp_ofReal_comp_r3 {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf₂ : MemLp f 2 volume) :
    ∃ hf₂_ℂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 2 volume,
      Complex.ofRealCLM.compLp (hf₂.toLp f) =
        hf₂_ℂ.toLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) := by
  have hf₂_ℂ : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (f x : ℂ)) 2 volume :=
    (Lp.memLp (Complex.ofRealCLM.compLp (hf₂.toLp f))).ae_eq <| by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      rfl
  refine ⟨hf₂_ℂ, Lp.ext ?_⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp,
    hf₂_ℂ.coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- Almost-everywhere unitary Bochner–Plancherel representation of `K ⋆ G` on `ℝ³`:
`(K ⋆ G)ˆ(p) = (2π)^{3/2} K̂(p) Ĝ(p)` a.e. -/
theorem bochnerPlancherel_convolution_ae_r3 {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp
          ((memLp_two_convolution_r3 hK hG₂).toLp (K ⋆[lsmul ℝ ℝ, volume] G))) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
          (MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p *
            MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p) := by
  have hconv := integrable_convolution_r3 hK hG
  have hconv₂ := memLp_two_convolution_r3 hK hG₂
  have hconv_ℂ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) volume :=
    Complex.ofRealCLM.integrable_comp hconv
  obtain ⟨hconv₂_ℂ, heq⟩ := memLp_ofReal_comp_r3 hconv₂
  rw [heq]
  filter_upwards [hconv_ℂ.coeFn_bochnerPlancherelEquiv_toLp hconv₂_ℂ] with p hp
  rw [hp, bochnerFourier_convolution_r3 hK hG p]

end ConvolutionL1L2

section FractionalLaplacianConvolution

private lemma norm_bochnerFourier_ofReal_r3_le (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ)) p‖ ≤
      (2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin 3), |f x| := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [MeasureTheory.bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin, Nat.cast_ofNat,
    norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _)]
  gcongr
  exact (Real.norm_fourier_le_integral_norm (fun x ↦ (f x : ℂ)) _).trans_eq
    (integral_congr_ae (.of_forall fun x ↦ Complex.norm_real (f x)))

private lemma norm_bochnerFourier_ofReal_r3_sq_le (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ)) p‖ ^ 2 ≤
      (2 * Real.pi) ^ (-(3 : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin 3), |f x|) ^ 2 := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_bochnerFourier_ofReal_r3_le f p) 2
  have hrpow : ((2 * Real.pi) ^ (-(3 : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (-(3 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]
    congr 1
    push_cast
    ring
  rwa [mul_pow, hrpow] at hsq

private lemma norm_rpow_smul_bochnerFourier_convolution_le {s : ℝ}
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) (p : EuclideanSpace ℝ (Fin 3)) :
    ‖(‖p‖ ^ (2 * s) : ℝ) •
      MeasureTheory.bochnerFourier (fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) p‖ ≤
      (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) *
        ‖(‖p‖ ^ (2 * s) : ℝ) • MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  rw [bochnerFourier_convolution_r3 hK hG p, norm_smul, norm_smul, norm_mul, norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _),
    Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _)]
  have hG_bound : (2 * Real.pi) ^ ((3 : ℝ) / 2) *
      ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ≤
        ∫ x : EuclideanSpace ℝ (Fin 3), |G x| := by
    calc (2 * Real.pi) ^ ((3 : ℝ) / 2) *
          ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖
        ≤ (2 * Real.pi) ^ ((3 : ℝ) / 2) *
            ((2 * Real.pi) ^ (-(3 : ℝ) / 2) * ∫ x : EuclideanSpace ℝ (Fin 3), |G x|) := by
          gcongr
          exact norm_bochnerFourier_ofReal_r3_le G p
      _ = ((2 * Real.pi) ^ ((3 : ℝ) / 2) * (2 * Real.pi) ^ (-(3 : ℝ) / 2)) *
            ∫ x : EuclideanSpace ℝ (Fin 3), |G x| := by ring
      _ = ∫ x : EuclideanSpace ℝ (Fin 3), |G x| := by
          rw [← Real.rpow_add h2pi_pos]
          norm_num
  calc ‖p‖ ^ (2 * s) * ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
        (‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ *
          ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖))
      = ((2 * Real.pi) ^ ((3 : ℝ) / 2) *
          ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖) *
          (‖p‖ ^ (2 * s) * ‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖) := by ring
    _ ≤ (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) *
          (‖p‖ ^ (2 * s) * ‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖) :=
        mul_le_mul_of_nonneg_right hG_bound (by positivity)

/-- Fractional Laplacian propagation under convolution on `ℝ³`: if `0 ≤ s`, `K ∈ L¹(ℝ³)` has
spectral fractional Laplacian `g_K = (-Δ)^s K ∈ L²(ℝ³)`, and `G ∈ L¹(ℝ³) ∩ L²(ℝ³)`, then
`K ⋆ G` admits a spectral fractional Laplacian `g_conv ∈ L²(ℝ³)` satisfying
`‖g_conv‖ ≤ ‖G‖_{L¹} ‖g_K‖`. -/
theorem hasSpectralFracLaplacianL2_convolution_r3 {s : ℝ} (hs : 0 ≤ s)
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ} (hK : Integrable K volume)
    {g_K : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hg_K : HasSpectralFracLaplacianL2 s K g_K)
    (hG : Integrable G volume) (_hG₂ : MemLp G 2 volume) :
    ∃ g_conv : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))),
      HasSpectralFracLaplacianL2 s (K ⋆[lsmul ℝ ℝ, volume] G) g_conv ∧
        ‖g_conv‖ ≤ (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) * ‖g_K‖ := by
  have hconv := integrable_convolution_r3 hK hG
  have hmK := (hasSpectralFracLaplacianL2_iff_memLp_bochnerFourier_of_integrable hs hK).mp
    ⟨g_K, hg_K⟩
  set f_ℂ : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)
  have hconv_ℂ : Integrable f_ℂ volume := Complex.ofRealCLM.integrable_comp hconv
  have hBF_cont : Continuous (MeasureTheory.bochnerFourier f_ℂ) := by
    rw [show MeasureTheory.bochnerFourier f_ℂ = fun p : EuclideanSpace ℝ (Fin 3) ↦
        ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2) : ℝ) •
          𝓕 f_ℂ ((2 * Real.pi)⁻¹ • p) from
      funext (MeasureTheory.bochnerFourier_eq_smul_fourier f_ℂ)]
    exact (hconv_ℂ.continuous_fourier.comp (continuous_id.const_smul (2 * Real.pi)⁻¹)).const_smul
      ((2 * Real.pi) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) / 2))
  have hrpow_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ (2 * s)) := by
    fun_prop
  have hasm : AEStronglyMeasurable (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 * s) : ℝ) •
        MeasureTheory.bochnerFourier (fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) p) volume :=
    hrpow_cont.aestronglyMeasurable.smul hBF_cont.aestronglyMeasurable
  have hm_conv : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 * s) : ℝ) •
        MeasureTheory.bochnerFourier (fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) p) 2 volume :=
    hmK.of_le_mul (c := ∫ x : EuclideanSpace ℝ (Fin 3), |G x|) hasm
      (.of_forall (norm_rpow_smul_bochnerFourier_convolution_le hK hG))
  obtain ⟨g_conv, hg_conv⟩ :=
    (hasSpectralFracLaplacianL2_iff_memLp_bochnerFourier_of_integrable hs hconv).mpr hm_conv
  refine ⟨g_conv, hg_conv, ?_⟩
  have hG_int_nn : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 3), |G x| :=
    integral_nonneg fun _ ↦ abs_nonneg _
  have hsq_le : ‖g_conv‖ ^ 2 ≤ ((∫ x : EuclideanSpace ℝ (Fin 3), |G x|) * ‖g_K‖) ^ 2 := by
    rw [hg_conv.norm_sq_eq_integral_bochnerFourier_of_integrable hconv,
      mul_pow, hg_K.norm_sq_eq_integral_bochnerFourier_of_integrable hK, ← integral_const_mul]
    have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖p‖ ^ (4 * s) *
          ‖MeasureTheory.bochnerFourier
            (fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) p‖ ^ 2) volume := by
      have hlp := (Lp.memLp (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp g_conv))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      refine hlp.congr ?_
      filter_upwards [hg_conv.bochnerPlancherel_ae_of_integrable hconv] with p hp
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hp, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p)]
      congr 2
      push_cast
      ring
    have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2 *
          (‖p‖ ^ (4 * s) * ‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ ^ 2)) volume := by
      have hlp := (Lp.memLp (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp g_K))).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      refine (hlp.const_mul ((∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2)).congr ?_
      filter_upwards [hg_K.bochnerPlancherel_ae_of_integrable hK] with p hp
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, hp, norm_smul,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p)]
      congr 3
      push_cast
      ring
    refine integral_mono hint1 hint2 fun p ↦ ?_
    have hpt := pow_le_pow_left₀ (norm_nonneg _)
      (norm_rpow_smul_bochnerFourier_convolution_le (s := s) hK hG p) 2
    have hpow_rewrite (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
        ‖(‖p‖ ^ (2 * s) : ℝ) • MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ)) p‖ ^ 2 =
          ‖p‖ ^ (4 * s) * ‖MeasureTheory.bochnerFourier (fun x ↦ (f x : ℂ)) p‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _), mul_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p)]
      congr 2
      push_cast
      ring
    rw [hpow_rewrite, mul_pow, hpow_rewrite] at hpt
    exact hpt
  nlinarith [norm_nonneg g_conv, norm_nonneg g_K, mul_nonneg hG_int_nn (norm_nonneg g_K)]

end FractionalLaplacianConvolution

section DoubleScaleResolventBounds

private lemma ae_ne_zero_r3' : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume, p ≠ 0 :=
  compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 3)))

private lemma doubleScaleMultiplier_le_rpow_neg {s₁ s₂ : ℝ} {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ≠ 0) :
    doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (-(2 * s₁)) := by
  have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have h1_pos : 0 < ‖p‖ ^ (2 * s₁) := Real.rpow_pos_of_pos hp_norm _
  have hle : ‖p‖ ^ (2 * s₁) ≤ ‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂) := by
    linarith [Real.rpow_nonneg hp_norm.le (2 * s₂)]
  rw [doubleScaleMultiplier_apply, Real.rpow_neg hp_norm.le]
  exact inv_anti₀ h1_pos hle

private lemma rpow_two_mul_doubleScaleMultiplier_le_rpow_two_sub {s₁ s₂ : ℝ}
    (p : EuclideanSpace ℝ (Fin 3)) :
    ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p ≤ ‖p‖ ^ (2 * (1 - s₁)) := by
  by_cases hp : p = 0
  · subst hp
    simp [doubleScaleMultiplier_apply, Real.rpow_nonneg]
  · have hp_norm : 0 < ‖p‖ := norm_pos_iff.mpr hp
    calc ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p
        ≤ ‖p‖ ^ (2 : ℝ) * ‖p‖ ^ (-(2 * s₁)) :=
          mul_le_mul_of_nonneg_left (doubleScaleMultiplier_le_rpow_neg hp)
            (Real.rpow_nonneg hp_norm.le _)
      _ = ‖p‖ ^ (2 + -(2 * s₁)) := (Real.rpow_add hp_norm _ _).symm
      _ = ‖p‖ ^ (2 * (1 - s₁)) := by congr 1; ring

private lemma norm_sq_bochnerPlancherel_ofReal_eq
    (g : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
    ‖g‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin 3),
      ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
        (Complex.ofRealCLM.compLp g) :
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2 := by
  let G_bp := Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
    (Complex.ofRealCLM.compLp g)
  have hnorm_ofReal : ‖Complex.ofRealCLM.compLp g‖ = ‖g‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp g] with x hx
    simp [hx]
  rw [← hnorm_ofReal, ← Lp.norm_bochnerPlancherelEquiv (Complex.ofRealCLM.compLp g),
    norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ p, ⟪G_bp p, G_bp p⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner G_bp G_bp)]
  dsimp only [G_bp]
  exact integral_congr_ae (.of_forall fun p ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])

private lemma aestronglyMeasurable_doubleScaleMultiplier (s₁ s₂ : ℝ) :
    AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ doubleScaleMultiplier s₁ s₂ p) volume := by
  have hmeas : Measurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (‖p‖ ^ (2 * s₁) + ‖p‖ ^ (2 * s₂))⁻¹) :=
    ((continuous_norm.measurable.pow_const _).add
      (continuous_norm.measurable.pow_const _)).inv
  refine hmeas.aestronglyMeasurable.congr (.of_forall fun p ↦ ?_)
  dsimp only
  rw [doubleScaleMultiplier_apply]

private lemma memLp_doubleScaleMultiplier_convolution
    {s₁ s₂ : ℝ} (hs₁_gt : 1 / 4 < s₁) (hs₁_lt : s₁ < 3 / 4)
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume) (hG : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp
            ((memLp_two_convolution_r3 hK hG₂).toLp (K ⋆[lsmul ℝ ℝ, volume] G))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume := by
  have hs₁_pos : 0 < s₁ := by linarith
  have hconv₂ := memLp_two_convolution_r3 hK hG₂
  let F_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hconv₂.toLp (K ⋆[lsmul ℝ ℝ, volume] G)))
  have hasm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ (doubleScaleMultiplier s₁ s₂ p : ℝ) • F_bp p) volume :=
    (aestronglyMeasurable_doubleScaleMultiplier s₁ s₂).smul (Lp.aestronglyMeasurable F_bp)
  rw [memLp_two_iff_integrable_sq_norm hasm, ← integrableOn_univ,
    ← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)]
  refine IntegrableOn.union ?_ ?_
  · set C : ℝ := ((2 * Real.pi) ^ (-(3 : ℝ) / 2) *
        ∫ x : EuclideanSpace ℝ (Fin 3), |(K ⋆[lsmul ℝ ℝ, volume] G) x|) ^ 2
    have hdom_ball : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ C * ‖p‖ ^ (-4 * s₁))
        (ball 0 1) volume :=
      (integrableOn_norm_rpow_ball_r3 (by linarith : -3 < -4 * s₁) 1).const_mul C
    refine hdom_ball.mono' (hasm.norm.pow 2).restrict ?_
    rw [ae_restrict_iff' isOpen_ball.measurableSet]
    filter_upwards [bochnerPlancherel_convolution_ae_r3 hK hG hG₂, ae_ne_zero_r3'] with
      p hp_bp hp0 _
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), mul_pow]
    have hmult_sq : (doubleScaleMultiplier s₁ s₂ p) ^ 2 ≤ ‖p‖ ^ (-4 * s₁) := by
      have h1 := pow_le_pow_left₀ (doubleScaleMultiplier_nonneg s₁ s₂ p)
        (doubleScaleMultiplier_le_rpow_neg (s₂ := s₂) hp0) 2
      have hrpow : (‖p‖ ^ (-(2 * s₁))) ^ 2 = ‖p‖ ^ (-4 * s₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p)]
        congr 1
        push_cast
        ring
      rwa [hrpow] at h1
    have hF_sq : ‖F_bp p‖ ^ 2 ≤ C := by
      have hp_eq : F_bp p =
          MeasureTheory.bochnerFourier (fun x ↦ ((K ⋆[lsmul ℝ ℝ, volume] G) x : ℂ)) p :=
        hp_bp.trans (bochnerFourier_convolution_r3 hK hG p).symm
      rw [hp_eq]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (norm_bochnerFourier_ofReal_r3_le (K ⋆[lsmul ℝ ℝ, volume] G) p) 2
    calc (doubleScaleMultiplier s₁ s₂ p) ^ 2 * ‖F_bp p‖ ^ 2
        ≤ ‖p‖ ^ (-4 * s₁) * C :=
          mul_le_mul hmult_sq hF_sq (sq_nonneg _) (Real.rpow_nonneg (norm_nonneg p) _)
      _ = C * ‖p‖ ^ (-4 * s₁) := by ring
  · have hF_sq_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖F_bp p‖ ^ 2) volume := by
      simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
        (Lp.memLp F_bp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    refine hF_sq_int.integrableOn.mono' (hasm.norm.pow 2).restrict ?_
    rw [ae_restrict_iff' isOpen_ball.measurableSet.compl]
    refine .of_forall fun p hp ↦ ?_
    have hp1 : 1 ≤ ‖p‖ := by simpa [mem_ball_zero_iff] using hp
    have hp0 : p ≠ 0 := by
      intro h0
      subst h0
      simp at hp1
      linarith
    have hmult_le1 : doubleScaleMultiplier s₁ s₂ p ≤ 1 := by
      refine (doubleScaleMultiplier_le_rpow_neg hp0).trans ?_
      rw [Real.rpow_neg (norm_nonneg p)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hp1 (by positivity))
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul,
      Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p), mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (doubleScaleMultiplier_nonneg s₁ s₂ p) hmult_le1)

private lemma memLp_rpow_two_doubleScaleMultiplier_convolution
    {s₁ s₂ : ℝ} (hs₁_lt : s₁ < 1)
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume)
    {g_K : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hg_K : HasSpectralFracLaplacianL2 (1 - s₁) K g_K)
    (hG : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
          (Complex.ofRealCLM.compLp
            ((memLp_two_convolution_r3 hK hG₂).toLp (K ⋆[lsmul ℝ ℝ, volume] G))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p) 2 volume := by
  have h1s₁ : 0 ≤ 1 - s₁ := by linarith
  have hconv := integrable_convolution_r3 hK hG
  have hconv₂ := memLp_two_convolution_r3 hK hG₂
  obtain ⟨g_conv, hg_conv, _⟩ :=
    hasSpectralFracLaplacianL2_convolution_r3 h1s₁ hK hg_K hG hG₂
  let F_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hconv₂.toLp (K ⋆[lsmul ℝ ℝ, volume] G)))
  let G_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp g_conv)
  have hdom : MemLp (fun p : EuclideanSpace ℝ (Fin 3) ↦
      (‖p‖ ^ (2 * (1 - s₁)) : ℝ) • F_bp p) 2 volume := by
    refine (Lp.memLp G_bp).ae_eq ?_
    filter_upwards [hg_conv.bochnerPlancherel_ae_of_integrable hconv,
      bochnerPlancherel_convolution_ae_r3 hK hG hG₂] with p h1 h2
    rw [h1, h2, bochnerFourier_convolution_r3 hK hG p]
  have hrpow_asm : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ (2 : ℝ)) volume :=
    (by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ (2 : ℝ)).aestronglyMeasurable
  have hmeas_mult : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖p‖ ^ (2 : ℝ) * doubleScaleMultiplier s₁ s₂ p) volume :=
    hrpow_asm.mul (aestronglyMeasurable_doubleScaleMultiplier s₁ s₂)
  refine hdom.of_le_mul (c := 1)
    (hmeas_mult.smul (Lp.aestronglyMeasurable F_bp)) (.of_forall fun p ↦ ?_)
  rw [one_mul, norm_smul, norm_smul,
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg p) _)
      (doubleScaleMultiplier_nonneg s₁ s₂ p)),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _)]
  exact mul_le_mul_of_nonneg_right (rpow_two_mul_doubleScaleMultiplier_le_rpow_two_sub p)
    (norm_nonneg _)

/-- Existence and uniqueness in `H²(ℝ³)` of the solution to
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = K ⋆ G` when `1/4 < s₁ < 3/4`, `s₁ < s₂ < 1`, `K ∈ L¹(ℝ³)`,
`(-Δ)^{1 - s₁} K ∈ L²(ℝ³)`, and `G ∈ L¹(ℝ³) ∩ L²(ℝ³)`. -/
theorem existsUnique_doubleScale_convolution_H2
    {s₁ s₂ : ℝ} (hs₁_gt : 1 / 4 < s₁) (hs₁_lt : s₁ < 3 / 4)
    (hs₁₂ : s₁ < s₂) (hs₂_lt : s₂ < 1)
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume)
    {g_K : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hg_K : HasSpectralFracLaplacianL2 (1 - s₁) K g_K)
    (hG : Integrable G volume) (hG₂ : MemLp G 2 volume) :
    ∃! u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2,
      IsLinearDoubleScaleSolution s₁ s₂ (K ⋆[lsmul ℝ ℝ, volume] G)
        (mono (by linarith : 2 * s₂ ≤ 2) u) := by
  have hs₁_pos : 0 < s₁ := by linarith
  have hconv₂ := memLp_two_convolution_r3 hK hG₂
  have hm := memLp_doubleScaleMultiplier_convolution (s₂ := s₂) hs₁_gt hs₁_lt hK hG hG₂
  have hm2 := memLp_rpow_two_doubleScaleMultiplier_convolution (s₂ := s₂)
    (by linarith : s₁ < 1) hK hg_K hG hG₂
  refine ⟨ofMultiplierMemLpH2 hconv₂ hm hm2,
    isLinearDoubleScaleSolution_mono_ofMultiplierMemLpH2 hs₁_pos.le hs₂_lt hs₁₂.le hconv₂ hm hm2,
    fun u' hu' ↦ ?_⟩
  have hmono_eq := hu'.unique
    (isLinearDoubleScaleSolution_mono_ofMultiplierMemLpH2 hs₁_pos.le hs₂_lt hs₁₂.le hconv₂ hm hm2)
  have hlp_eq : u'.toLp = (ofMultiplierMemLpH2 hconv₂ hm hm2).toLp := by
    simpa only [mono_toLp] using congrArg RealFracSobolev.toLp hmono_eq
  exact toLp_injective hlp_eq

/-- Radial-splitting `L²(ℝ³)` upper bound (`R > 0`) for the `H²(ℝ³)` solution of
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = K ⋆ G`:
`‖u‖_{L²}² ≤ ‖K‖_{L¹}² ((1 / (2π²)) ‖G‖_{L¹}² R^{3 - 4 s₁} / (3 - 4 s₁) + ‖G‖_{L²}² / R^{4 s₁})`. -/
theorem norm_toLp_sq_doubleScale_convolution_le
    {s₁ s₂ : ℝ} (hs₁_gt : 1 / 4 < s₁) (hs₁_lt : s₁ < 3 / 4)
    (hs₁₂ : s₁ < s₂) (_hs₂_lt : s₂ < 1)
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume)
    (hG : Integrable G volume) (hG₂ : MemLp G 2 volume)
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu : IsLinearDoubleScaleSolution s₁ s₂ (K ⋆[lsmul ℝ ℝ, volume] G)
      (mono (by linarith : 2 * s₂ ≤ 2) u))
    {R : ℝ} (hR : 0 < R) :
    ‖u.toLp‖ ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
        ((1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁)) +
          ‖hG₂.toLp G‖ ^ 2 / R ^ (4 * s₁)) := by
  have hs₁_pos : 0 < s₁ := by linarith
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hconv₂ := memLp_two_convolution_r3 hK hG₂
  let U_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (Complex.ofRealCLM.compLp u.toLp)
  let F_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hconv₂.toLp (K ⋆[lsmul ℝ ℝ, volume] G)))
  have hu_bp : (U_bp : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦ (doubleScaleMultiplier s₁ s₂ p : ℝ) • F_bp p := by
    simpa only [mono_toLp] using
      (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁_pos.le hs₁₂.le hconv₂).mp hu
  have hU_sq : ‖u.toLp‖ ^ 2 = ∫ p : EuclideanSpace ℝ (Fin 3), ‖U_bp p‖ ^ 2 :=
    norm_sq_bochnerPlancherel_ofReal_eq u.toLp
  have hint_U_sq : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖U_bp p‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp U_bp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hsplit : ∫ p : EuclideanSpace ℝ (Fin 3), ‖U_bp p‖ ^ 2 =
      (∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖U_bp p‖ ^ 2) +
        ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ‖U_bp p‖ ^ 2 := by
    rw [← setIntegral_union disjoint_compl_right isOpen_ball.measurableSet.compl
      hint_U_sq.integrableOn hint_U_sq.integrableOn, union_compl_self, Measure.restrict_univ]
  have h2pi_three_sq : ((2 * Real.pi) ^ ((3 : ℝ) / 2)) ^ 2 = (2 * Real.pi) ^ (3 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h2pi_pos.le]
    congr 1
    push_cast
    ring
  have h2pi_cancel : (2 * Real.pi) ^ (3 : ℝ) * (2 * Real.pi) ^ (-(3 : ℝ)) = 1 := by
    rw [← Real.rpow_add h2pi_pos, add_neg_cancel, Real.rpow_zero]
  have hpt_ae : ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume,
      ‖U_bp p‖ ^ 2 ≤ (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
        (‖p‖ ^ (-4 * s₁) * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) := by
    filter_upwards [hu_bp, bochnerPlancherel_convolution_ae_r3 hK hG hG₂, ae_ne_zero_r3'] with
      p hU hF hp0
    rw [hU, hF, norm_smul, norm_smul, norm_mul,
      Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p),
      Real.norm_of_nonneg (Real.rpow_nonneg h2pi_pos.le _), mul_pow, mul_pow, mul_pow,
      h2pi_three_sq]
    have hmult_sq : (doubleScaleMultiplier s₁ s₂ p) ^ 2 ≤ ‖p‖ ^ (-4 * s₁) := by
      have h1 := pow_le_pow_left₀ (doubleScaleMultiplier_nonneg s₁ s₂ p)
        (doubleScaleMultiplier_le_rpow_neg (s₂ := s₂) hp0) 2
      have hrpow : (‖p‖ ^ (-(2 * s₁))) ^ 2 = ‖p‖ ^ (-4 * s₁) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg p)]
        congr 1
        push_cast
        ring
      rwa [hrpow] at h1
    have hK_sq := norm_bochnerFourier_ofReal_r3_sq_le K p
    have h1 : (doubleScaleMultiplier s₁ s₂ p) ^ 2 * ((2 * Real.pi) ^ (3 : ℝ) *
        (‖MeasureTheory.bochnerFourier (fun x ↦ (K x : ℂ)) p‖ ^ 2 *
          ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2)) ≤
        ‖p‖ ^ (-4 * s₁) * ((2 * Real.pi) ^ (3 : ℝ) *
          (((2 * Real.pi) ^ (-(3 : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2) *
            ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2)) := by
      gcongr
    refine h1.trans_eq ?_
    calc ‖p‖ ^ (-4 * s₁) * ((2 * Real.pi) ^ (3 : ℝ) *
          (((2 * Real.pi) ^ (-(3 : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2) *
            ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2))
        = ((2 * Real.pi) ^ (3 : ℝ) * (2 * Real.pi) ^ (-(3 : ℝ))) *
            ((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
              (‖p‖ ^ (-4 * s₁) *
                ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2)) := by ring
      _ = (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
            (‖p‖ ^ (-4 * s₁) *
              ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) := by
          rw [h2pi_cancel, one_mul]
  have hlow : ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖U_bp p‖ ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
        ((1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2 *
          (R ^ (3 - 4 * s₁) / (3 - 4 * s₁))) := by
    set C_low : ℝ := (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
      ((2 * Real.pi) ^ (-(3 : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2)
    have hdom : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) ↦ C_low * ‖p‖ ^ (-4 * s₁))
        (ball 0 R) volume :=
      (integrableOn_norm_rpow_ball_r3 (by linarith : -3 < -4 * s₁) R).const_mul C_low
    have hmono : ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) R, ‖U_bp p‖ ^ 2 ≤
        ∫ p in ball (0 : EuclideanSpace ℝ (Fin 3)) R, C_low * ‖p‖ ^ (-4 * s₁) := by
      refine setIntegral_mono_ae_restrict hint_U_sq.integrableOn hdom ?_
      change ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume.restrict (ball 0 R),
        ‖U_bp p‖ ^ 2 ≤ C_low * ‖p‖ ^ (-4 * s₁)
      rw [ae_restrict_iff' isOpen_ball.measurableSet]
      filter_upwards [hpt_ae] with p hp _
      refine hp.trans ?_
      have hG_sq := norm_bochnerFourier_ofReal_r3_sq_le G p
      have hmul : (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
          (‖p‖ ^ (-4 * s₁) * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) ≤
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
            (‖p‖ ^ (-4 * s₁) *
              ((2 * Real.pi) ^ (-(3 : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2)) := by
        gcongr
      refine hmul.trans_eq ?_
      dsimp only [C_low]
      ring
    refine hmono.trans_eq ?_
    rw [integral_const_mul, integral_norm_rpow_ball_r3 (by linarith : -3 < -4 * s₁) hR.le]
    have hpi_const : (2 * Real.pi) ^ (-(3 : ℝ)) * (4 * Real.pi) = 1 / (2 * Real.pi ^ 2) := by
      rw [Real.rpow_neg h2pi_pos.le,
        show (2 * Real.pi) ^ (3 : ℝ) = (2 * Real.pi) ^ (3 : ℕ) from by norm_cast]
      field_simp [Real.pi_ne_zero]
      ring
    dsimp only [C_low]
    have hexp_eq : 3 + -4 * s₁ = 3 - 4 * s₁ := by ring
    rw [hexp_eq]
    calc ((∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
          ((2 * Real.pi) ^ (-(3 : ℝ)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2)) *
          (4 * Real.pi * R ^ (3 - 4 * s₁) / (3 - 4 * s₁))
        = (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
            (((2 * Real.pi) ^ (-(3 : ℝ)) * (4 * Real.pi)) *
              (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2 *
                (R ^ (3 - 4 * s₁) / (3 - 4 * s₁))) := by ring
      _ = (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
            ((1 / (2 * Real.pi ^ 2)) * (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) ^ 2 *
              (R ^ (3 - 4 * s₁) / (3 - 4 * s₁))) := by rw [hpi_const]
  have hhigh : ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ‖U_bp p‖ ^ 2 ≤
      (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 * (‖hG₂.toLp G‖ ^ 2 / R ^ (4 * s₁)) := by
    have hG_ℂ : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (G x : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp hG
    obtain ⟨hG₂_ℂ, heq_G⟩ := memLp_ofReal_comp_r3 hG₂
    have hint_GBF : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦
        ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm
        (hG_ℂ.memLp_bochnerFourier_two hG₂_ℂ).aestronglyMeasurable).mp
        (hG_ℂ.memLp_bochnerFourier_two hG₂_ℂ)
    set C_high : ℝ := (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 * (R ^ (4 * s₁))⁻¹
    have hmono : ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ‖U_bp p‖ ^ 2 ≤
        ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
          C_high * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2 := by
      refine setIntegral_mono_ae_restrict hint_U_sq.integrableOn
        (hint_GBF.const_mul C_high).integrableOn ?_
      change ∀ᵐ p : EuclideanSpace ℝ (Fin 3) ∂volume.restrict (ball 0 R)ᶜ,
        ‖U_bp p‖ ^ 2 ≤ C_high * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2
      rw [ae_restrict_iff' isOpen_ball.measurableSet.compl]
      filter_upwards [hpt_ae] with p hp hp_ball
      have hpR : R ≤ ‖p‖ := by simpa [mem_ball_zero_iff] using hp_ball
      have hR_le : R ^ (4 * s₁) ≤ ‖p‖ ^ (4 * s₁) :=
        Real.rpow_le_rpow hR.le hpR (by positivity)
      have hrpow_le : ‖p‖ ^ (-4 * s₁) ≤ (R ^ (4 * s₁))⁻¹ := by
        rw [show (-4 * s₁ : ℝ) = -(4 * s₁) by ring, Real.rpow_neg (norm_nonneg p)]
        exact inv_anti₀ (Real.rpow_pos_of_pos hR _) hR_le
      refine hp.trans ?_
      have hmul : (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
          (‖p‖ ^ (-4 * s₁) * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) ≤
          (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 *
            ((R ^ (4 * s₁))⁻¹ * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2) := by
        gcongr
      refine hmul.trans_eq ?_
      dsimp only [C_high]
      ring
    have hGBF_int_eq : ∫ p : EuclideanSpace ℝ (Fin 3),
        ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2 = ‖hG₂.toLp G‖ ^ 2 := by
      rw [hG_ℂ.integral_norm_sq_bochnerFourier_eq hG₂_ℂ]
      have hG_lp := norm_sq_bochnerPlancherel_ofReal_eq (hG₂.toLp G)
      rw [heq_G] at hG_lp
      have hpl := hG_ℂ.integral_norm_sq_bochnerFourier_eq hG₂_ℂ
      have hcoe : ∫ p : EuclideanSpace ℝ (Fin 3),
          ‖(Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
            (hG₂_ℂ.toLp (fun x ↦ (G x : ℂ))) :
              Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) p‖ ^ 2 =
          ∫ p : EuclideanSpace ℝ (Fin 3),
            ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hG_ℂ.coeFn_bochnerPlancherelEquiv_toLp hG₂_ℂ] with p hp
        rw [hp]
      rw [hG_lp, hcoe, hpl]
    calc ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ, ‖U_bp p‖ ^ 2
        ≤ ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
            C_high * ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2 := hmono
      _ = C_high * ∫ p in (ball (0 : EuclideanSpace ℝ (Fin 3)) R)ᶜ,
            ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2 := integral_const_mul _ _
      _ ≤ C_high * ∫ p : EuclideanSpace ℝ (Fin 3),
            ‖MeasureTheory.bochnerFourier (fun x ↦ (G x : ℂ)) p‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint_GBF (.of_forall fun _ ↦ sq_nonneg _))
            (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Real.rpow_nonneg hR.le _)))
      _ = (∫ x : EuclideanSpace ℝ (Fin 3), |K x|) ^ 2 * (‖hG₂.toLp G‖ ^ 2 / R ^ (4 * s₁)) := by
          rw [hGBF_int_eq]
          dsimp only [C_high, div_eq_mul_inv]
          ring
  rw [hU_sq, hsplit, mul_add]
  exact add_le_add hlow hhigh

/-- `L²(ℝ³)` bound on the weak Laplacian `Δ u` of the `H²(ℝ³)` solution to
`[(-Δ)^{s₁} + (-Δ)^{s₂}] u = K ⋆ G`: `‖Δ u‖_{L²} ≤ ‖G‖_{L¹} ‖(-Δ)^{1 - s₁} K‖_{L²}`. -/
theorem norm_weakLaplacianLp_doubleScale_convolution_le
    {s₁ s₂ : ℝ} (hs₁_gt : 1 / 4 < s₁) (_hs₁_lt : s₁ < 3 / 4)
    (hs₁₂ : s₁ < s₂) (_hs₂_lt : s₂ < 1)
    {K G : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hK : Integrable K volume)
    {g_K : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))}
    (hg_K : HasSpectralFracLaplacianL2 (1 - s₁) K g_K)
    (hG : Integrable G volume) (hG₂ : MemLp G 2 volume)
    {u : RealFracSobolev (EuclideanSpace ℝ (Fin 3)) 2}
    (hu : IsLinearDoubleScaleSolution s₁ s₂ (K ⋆[lsmul ℝ ℝ, volume] G)
      (mono (by linarith : 2 * s₂ ≤ 2) u)) :
    ‖weakLaplacianLp u‖ ≤ (∫ x : EuclideanSpace ℝ (Fin 3), |G x|) * ‖g_K‖ := by
  have hs₁_pos : 0 < s₁ := by linarith
  have h1s₁ : 0 ≤ 1 - s₁ := by linarith
  have hconv := integrable_convolution_r3 hK hG
  have hconv₂ := memLp_two_convolution_r3 hK hG₂
  obtain ⟨g_conv, hg_conv, hg_conv_le⟩ :=
    hasSpectralFracLaplacianL2_convolution_r3 h1s₁ hK hg_K hG hG₂
  suffices hle_conv : ‖weakLaplacianLp u‖ ≤ ‖g_conv‖ from hle_conv.trans hg_conv_le
  suffices hsq_le : ‖weakLaplacianLp u‖ ^ 2 ≤ ‖g_conv‖ ^ 2 by
    nlinarith [norm_nonneg (weakLaplacianLp u), norm_nonneg g_conv]
  let W_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (weakLaplacianLp u))
  let U_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (Complex.ofRealCLM.compLp u.toLp)
  let F_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ
      (Complex.ofRealCLM.compLp (hconv₂.toLp (K ⋆[lsmul ℝ ℝ, volume] G)))
  let G_bp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) :=
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin 3)) ℂ (Complex.ofRealCLM.compLp g_conv)
  have hu_bp : (U_bp : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦ (doubleScaleMultiplier s₁ s₂ p : ℝ) • F_bp p := by
    simpa only [mono_toLp] using
      (isLinearDoubleScaleSolution_iff_bochnerPlancherel hs₁_pos.le hs₁₂.le hconv₂).mp hu
  have hg_bp : (G_bp : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun p : EuclideanSpace ℝ (Fin 3) ↦ (‖p‖ ^ (2 * (1 - s₁)) : ℝ) • F_bp p := by
    filter_upwards [hg_conv.bochnerPlancherel_ae_of_integrable hconv,
      bochnerPlancherel_convolution_ae_r3 hK hG hG₂] with p h1 h2
    rw [h1, h2, bochnerFourier_convolution_r3 hK hG p]
  have hint_W : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖W_bp p‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp W_bp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hint_G : Integrable (fun p : EuclideanSpace ℝ (Fin 3) ↦ ‖G_bp p‖ ^ 2) volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using
      (Lp.memLp G_bp).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  rw [norm_sq_bochnerPlancherel_ofReal_eq (weakLaplacianLp u),
    norm_sq_bochnerPlancherel_ofReal_eq g_conv]
  refine integral_mono_ae hint_W hint_G ?_
  filter_upwards [bochnerPlancherel_weakLaplacianLp_ae u, hu_bp, hg_bp] with p hW hU hG'
  rw [hW, hU, hG', norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (doubleScaleMultiplier_nonneg s₁ s₂ p),
    Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _),
    ← Real.rpow_natCast ‖p‖ 2, Nat.cast_ofNat, ← mul_assoc]
  exact pow_le_pow_left₀
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg p) _)
      (doubleScaleMultiplier_nonneg s₁ s₂ p)) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (rpow_two_mul_doubleScaleMultiplier_le_rpow_two_sub p)
      (norm_nonneg _)) 2

end DoubleScaleResolventBounds

end Papers.arxiv_2411_19383
