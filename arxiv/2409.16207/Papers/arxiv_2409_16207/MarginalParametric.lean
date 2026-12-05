module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16207.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2409_16207.DesignSpectral
import Papers.arxiv_2409_16207.LAN
import Papers.arxiv_2409_16207.MarginalParametricFlat
import Papers.arxiv_2409_16207.PriorBernstein
import Papers.arxiv_2409_16207.SpectralSpace
import Papers.arxiv_2409_16207.ToeplitzWhittle
import Papers.arxiv_2409_16207.UniformGaussianSup
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Marginal Parametric Posterior Contraction Under a Proper Prior (Lemma 8)

Formalizes Lemma 8 (`\label{lemma:marginalParametric}`) of Claudia Kirch, Alexander Meier, Renate
Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with nonparametrically
modelled time series innovations"* (`arXiv:2409.16207v1`), proved under standard Lean axioms.

Rather than passing through the flat-prior normalization typos at `BvM.tex` L1085/1117, we factor
the joint Whittle pseudo-posterior directly in `ℝ≥0∞` via Tonelli's theorem, the bounded
continuous positive prior density `g` near `θ₀`, and the Gaussian completion-of-square identity
from `MarginalParametricFlat`, then discharge both the uniform-in-`f ∈ ℋ_n` Gaussian design tail
bound and the uniform-in-`f ∈ ℋ_n` neighborhood lower bound via `UniformGaussianSup` and
Chebyshev's inequality.

## Main declarations

- `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_marginalParametric_whittleLaw`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_marginalParametric_whittleLaw_of_setup`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_marginalParametric_trueObsLaw`,
  `Papers.«arxiv-2409.16207».tendsto_whittleJointPosterior_marginalParametric_trueObsLaw_of_setup`:
  concentration of `whittleJointPosterior` on `{θ | ‖X_n (θ - θ₀)‖ < M_n} ×ˢ ℋ_n` in
  `whittleLinearLaw`- and `trueObsLaw`-probability for any `M_n → ∞`.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`, L1074–1152):
  `\label{lemma:marginalParametric}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace
open scoped Topology

/-! ### 1. Matrix, Slice-Evidence, and Posterior Ratio Helpers -/

section Lemma8

private lemma toEuclideanLin_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma toEuclideanLin_smul {m n : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (c • A).toEuclideanLin x = c • A.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (Matrix.smul_mulVec c A x.ofLp)

private lemma toEuclideanLin_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x :=
  WithLp.ofLp_injective 2 (Matrix.sub_mulVec A B x.ofLp)

private lemma specFun_le_of_mem {τ₀ τ₁ : ℝ} {f : SpecFun} (hf : f ∈ specTruncSet τ₀ τ₁)
    (ω : SpecDom) : τ₀ ≤ f ω ∧ f ω ≤ τ₁ :=
  ⟨(mem_specTruncSet_iff.mp hf).2.1 ω, (le_abs_self _).trans <|
    (Real.norm_eq_abs _ ▸ f.norm_coe_le_norm ω).trans <|
      (norm_le_specLipNorm f).trans (mem_specTruncSet_iff.mp hf).2.2⟩

private lemma whittleAsympCov_trace_le {n r : ℕ} [NeZero r] (X : Matrix (Fin n) (Fin r) ℝ)
    {f : SpecFun} {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hgram : (Xᵀ * X).PosDef)
    (hf : ∀ ω : SpecDom, τ₀ ≤ f ω ∧ f ω ≤ τ₁) :
    (whittleAsympCov X f).trace ≤
      (r : ℝ) * ((2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹) := by
  have hS := whittlePrecision_posDef hgram (fun ω ↦ hτ₀.trans_le (hf ω).1)
  have hHerm := isHermitian_whittleAsympCov X hS
  rw [hHerm.trace_eq_sum_eigenvalues]
  calc ∑ i : Fin r, hHerm.eigenvalues i
      ≤ ∑ _i : Fin r, hHerm.maxEigenvalue :=
        Finset.sum_le_sum fun i _ ↦ hHerm.eigenvalues_le_maxEigenvalue i
    _ = (r : ℝ) * hHerm.maxEigenvalue := by simp
    _ ≤ (r : ℝ) * ((2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹) :=
        mul_le_mul_of_nonneg_left (maxEigenvalue_whittleAsympCov_le X hτ₀ hgram hf hS)
          (Nat.cast_nonneg r)

private lemma whittleJointPosterior_prod_le_of_slice_bounds {n r : ℕ}
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r))
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (hπθ_prob : IsProbabilityMeasure πθ)
    (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ : ℝ}
    (hτ₀ : 0 < τ₀) (hτ : τ₀ < τ₁) (hGP : IsGammaProcessAssump α β)
    (hp : IsDegreePriorAssump p) (hgram : (Xᵀ * X).PosDef)
    {g : EuclideanSpace ℝ (Fin r) → ℝ} {C c_g ε_g : ℝ}
    (hg_meas : Measurable g) (hC_pos : 0 < C) (hg_bd : ∀ θ, 0 ≤ g θ ∧ g θ ≤ C)
    (hπθ_eq : πθ = volume.withDensity (fun θ ↦ ENNReal.ofReal (g θ)))
    (hc_g_pos : 0 < c_g) (hg_ball : ∀ θ ∈ Metric.ball θ₀ ε_g, c_g ≤ g θ)
    {E_θ : Set (EuclideanSpace ℝ (Fin r))} (hE_meas : MeasurableSet E_θ)
    {H_n : Set SpecFun} (hH_meas : MeasurableSet H_n) (hH_sub : H_n ⊆ specTruncSet τ₀ τ₁)
    {z : EuclideanSpace ℝ (Fin n)} {ε₁ δ : ℝ} (hε₁ : 0 ≤ ε₁)
    (h_num : ∀ f ∈ H_n,
      (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real E_θ ≤ ε₁)
    (h_den : ∀ f ∈ H_n, (1 / 2 : ℝ) ≤
      (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real
        (Metric.ball θ₀ ε_g))
    (hδ_ge : 2 * C / c_g * ε₁ < δ) :
    (whittleJointPosterior X πθ α β p τ₀ τ₁ z).real (E_θ ×ˢ H_n) < δ := by
  let πf := truncBernsteinGammaPrior α β p τ₀ τ₁
  let : IsProbabilityMeasure πf := isProbabilityMeasure_truncBernsteinGammaPrior hGP hp hτ₀ hτ
  let : IsProbabilityMeasure πθ := hπθ_prob
  let μ := πθ.prod πf
  let L : EuclideanSpace ℝ (Fin r) × SpecFun → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (whittleLinearPDFReal X q.1 q.2 z)
  have hL_meas : Measurable L := (measurable_whittleLinearPDFReal_prod X z).ennreal_ofReal
  let G : EuclideanSpace ℝ (Fin r) → ℝ≥0∞ := fun θ ↦ ENNReal.ofReal (g θ)
  have hG_meas : Measurable G := ENNReal.measurable_ofReal.comp hg_meas
  let E_int : SpecFun → ℝ≥0∞ := fun f ↦ ∫⁻ θ, L (θ, f) ∂volume
  let D_H : ℝ≥0∞ := ∫⁻ f in H_n, E_int f ∂πf
  have h_withDens : ∀ (S_θ : Set (EuclideanSpace ℝ (Fin r))), MeasurableSet S_θ →
      ∀ f : SpecFun, ∫⁻ θ in S_θ, L (θ, f) ∂πθ = ∫⁻ θ in S_θ, G θ * L (θ, f) ∂volume := by
    intro S_θ hS_meas f
    rw [hπθ_eq]
    exact MeasureTheory.setLIntegral_withDensity_eq_setLIntegral_mul volume hG_meas
      (hL_meas.comp (measurable_id.prodMk measurable_const)) hS_meas
  have hslice_up : ∀ f ∈ H_n, ∫⁻ θ in E_θ, L (θ, f) ∂πθ ≤
      ENNReal.ofReal (C * ε₁) * E_int f := fun f hfH ↦ by
    have hf_pos : ∀ ω : SpecDom, 0 < f ω :=
      fun ω ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp (hH_sub hfH)).2.1 ω)
    have hSf := whittlePrecision_posDef hgram hf_pos
    have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hSf.inv
    have : IsProbabilityMeasure (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) :=
      inferInstance
    rw [h_withDens E_θ hE_meas f]
    calc ∫⁻ θ in E_θ, G θ * L (θ, f) ∂volume
        ≤ ∫⁻ θ in E_θ, ENNReal.ofReal C * L (θ, f) ∂volume :=
          MeasureTheory.setLIntegral_mono' hE_meas fun θ _ ↦ by
            gcongr; exact ENNReal.ofReal_le_ofReal (hg_bd θ).2
      _ = ENNReal.ofReal C * ∫⁻ θ in E_θ, L (θ, f) ∂volume :=
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal C * (E_int f *
            (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) E_θ) := by
          dsimp only [E_int, L]
          rw [setLIntegral_whittleLinearPDFReal_volume X hf_pos hSf z E_θ,
            lintegral_whittleLinearPDFReal_volume X hf_pos hSf z]
      _ ≤ ENNReal.ofReal C * (E_int f * ENNReal.ofReal ε₁) := by
          gcongr
          rw [← MeasureTheory.ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (h_num f hfH)
      _ = ENNReal.ofReal (C * ε₁) * E_int f := by
          rw [ENNReal.ofReal_mul hC_pos.le]; ring
  have hslice_lo : ∀ f ∈ H_n, ENNReal.ofReal (c_g * (1 / 2)) * E_int f ≤
      ∫⁻ θ in Metric.ball θ₀ ε_g, L (θ, f) ∂πθ := fun f hfH ↦ by
    have hf_pos : ∀ ω : SpecDom, 0 < f ω :=
      fun ω ↦ hτ₀.trans_le ((mem_specTruncSet_iff.mp (hH_sub hfH)).2.1 ω)
    have hSf := whittlePrecision_posDef hgram hf_pos
    have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hSf.inv
    have : IsProbabilityMeasure (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) :=
      inferInstance
    rw [h_withDens (Metric.ball θ₀ ε_g) Metric.isOpen_ball.measurableSet f]
    calc ENNReal.ofReal (c_g * (1 / 2)) * E_int f
        = ENNReal.ofReal c_g * (E_int f * ENNReal.ofReal (1 / 2)) := by
          rw [ENNReal.ofReal_mul hc_g_pos.le]; ring
      _ ≤ ENNReal.ofReal c_g * (E_int f *
            (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f))
              (Metric.ball θ₀ ε_g)) := by
          gcongr
          rw [← MeasureTheory.ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (h_den f hfH)
      _ = ENNReal.ofReal c_g * ∫⁻ θ in Metric.ball θ₀ ε_g, L (θ, f) ∂volume := by
          dsimp only [E_int, L]
          rw [setLIntegral_whittleLinearPDFReal_volume X hf_pos hSf z (Metric.ball θ₀ ε_g),
            lintegral_whittleLinearPDFReal_volume X hf_pos hSf z]
      _ = ∫⁻ θ in Metric.ball θ₀ ε_g, ENNReal.ofReal c_g * L (θ, f) ∂volume :=
          (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ θ in Metric.ball θ₀ ε_g, G θ * L (θ, f) ∂volume :=
          MeasureTheory.setLIntegral_mono' Metric.isOpen_ball.measurableSet fun θ hθ ↦ by
            gcongr; exact ENNReal.ofReal_le_ofReal (hg_ball θ hθ)
  have hNum_le : ∫⁻ q in E_θ ×ˢ H_n, L q ∂μ ≤ ENNReal.ofReal (C * ε₁) * D_H := by
    rw [setLIntegral_prod_symm L hL_meas.aemeasurable]
    calc ∫⁻ f in H_n, ∫⁻ θ in E_θ, L (θ, f) ∂πθ ∂πf
        ≤ ∫⁻ f in H_n, ENNReal.ofReal (C * ε₁) * E_int f ∂πf :=
          MeasureTheory.setLIntegral_mono' hH_meas hslice_up
      _ = ENNReal.ofReal (C * ε₁) * D_H :=
          MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hD_tot_ge : ENNReal.ofReal (c_g * (1 / 2)) * D_H ≤ ∫⁻ q, L q ∂μ := by
    calc ENNReal.ofReal (c_g * (1 / 2)) * D_H
        = ∫⁻ f in H_n, ENNReal.ofReal (c_g * (1 / 2)) * E_int f ∂πf :=
          (MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ f in H_n, ∫⁻ θ in Metric.ball θ₀ ε_g, L (θ, f) ∂πθ ∂πf :=
          MeasureTheory.setLIntegral_mono' hH_meas hslice_lo
      _ = ∫⁻ q in Metric.ball θ₀ ε_g ×ˢ H_n, L q ∂μ :=
          (setLIntegral_prod_symm L hL_meas.aemeasurable).symm
      _ ≤ ∫⁻ q, L q ∂μ := setLIntegral_le_lintegral _ _
  set a : ℝ≥0∞ := ENNReal.ofReal (c_g * (1 / 2))
  set b : ℝ≥0∞ := ENNReal.ofReal (C * ε₁)
  have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have ha_top : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmeas_post : (whittleJointPosterior X πθ α β p τ₀ τ₁ z) (E_θ ×ˢ H_n) ≤
      ENNReal.ofReal (2 * C / c_g * ε₁) := by
    rw [whittleJointPosterior_def, jointTruncPrior_def, densityPosterior_def, smul_apply,
      smul_eq_mul, MeasureTheory.withDensity_apply _ (hE_meas.prod hH_meas)]
    calc (∫⁻ q, L q ∂μ)⁻¹ * ∫⁻ q in E_θ ×ˢ H_n, L q ∂μ
        ≤ (a * D_H)⁻¹ * (b * D_H) :=
          mul_le_mul' (ENNReal.inv_le_inv.mpr hD_tot_ge) hNum_le
      _ = (a⁻¹ * D_H⁻¹) * (b * D_H) := by
          rw [ENNReal.mul_inv (.inl ha0) (.inl ha_top)]
      _ = (a⁻¹ * b) * (D_H⁻¹ * D_H) := by ring
      _ ≤ (a⁻¹ * b) * 1 := by gcongr; exact ENNReal.inv_mul_le_one D_H
      _ = a⁻¹ * b := mul_one _
      _ = ENNReal.ofReal (2 * C / c_g * ε₁) := by
          rw [← ENNReal.ofReal_inv_of_pos (by positivity : 0 < c_g * (1 / 2)),
            ← ENNReal.ofReal_mul (by positivity : 0 ≤ (c_g * (1 / 2))⁻¹)]
          congr 1; field_simp [hc_g_pos.ne']
  rw [measureReal_def]
  have hreal_le : ((whittleJointPosterior X πθ α β p τ₀ τ₁ z) (E_θ ×ˢ H_n)).toReal ≤
      2 * C / c_g * ε₁ := by
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * C / c_g * ε₁)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_post
  exact hreal_le.trans_lt hδ_ge

/-! ### 2. Deterministic Gaussian Slice Bounds and Shared Weight Convergence -/

private lemma slice_gaussian_design_tail_lt {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    {τ₀ τ₁ c ε₁ M : ℝ} (hτ₀ : 0 < τ₀) (hc : 0 < c) (hε₁ : 0 < ε₁)
    (hn : 0 < n) (hM : 0 < M) (hgram : (Xᵀ * X).PosDef)
    (hmin_ge : c * (n : ℝ) ≤ (isHermitian_gram X).minEigenvalue)
    (htr_le : (2 * Real.pi * (r : ℝ) * τ₁) / M ^ 2 ≤ ε₁ / 3)
    {W : SpecFun → Matrix (Fin r) (Fin n) ℝ}
    {ξloc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW_eq : ∀ f, W f = ((Real.sqrt (n : ℝ))⁻¹ * M⁻¹) • ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹))
    {A : ℝ} (hA : 0 ≤ A)
    (hW_lip : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    (hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁) (hn1 : 1 ≤ n) {z : EuclideanSpace ℝ (Fin n)}
    (hs0 : ‖(W f₀).toEuclideanLin (ξloc z)‖ <
      Real.sqrt (ε₁ / (3 * (2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹))))
    (hsup : nuisanceLinSup τ₀ τ₁ f₀ W ξloc z <
      Real.sqrt (ε₁ / (3 * (2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹))))
    (hξ_eq : ξloc z = freqObs z - (freqDesign X).toEuclideanLin θ₀) :
    ∀ f ∈ nuisanceConcSet τ₀ τ₁ f₀ n,
      (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real
        {θ | M ≤ ‖X.toEuclideanLin (θ - θ₀)‖} ≤ ε₁ := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((specFun_le_of_mem hf₀_spec zeroSpecDom).1.trans
    (specFun_le_of_mem hf₀_spec zeroSpecDom).2)
  set K₁ := 2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹; have hK₁_pos : 0 < K₁ := by positivity
  set s₀ := ‖(W f₀).toEuclideanLin (ξloc z)‖; set supz := nuisanceLinSup τ₀ τ₁ f₀ W ξloc z
  have hH_sub : nuisanceConcSet τ₀ τ₁ f₀ n ⊆ specTruncSet τ₀ τ₁ :=
    fun _ hf ↦ (mem_nuisanceConcSet_iff.mp hf).1
  have hsup_nn : 0 ≤ supz := by
    have hf₀_H : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := mem_nuisanceConcSet_iff.mpr ⟨hf₀_spec, by
      rw [sub_self, norm_zero]; exact one_div_nonneg.mpr (Real.log_nonneg (by exact_mod_cast hn1))⟩
    dsimp only [supz]; rw [nuisanceLinSup_apply]
    exact (norm_nonneg _).trans (le_csSup (bddAbove_nuisanceLinSet ξloc hf₀_spec hA hW_lip z)
      ⟨f₀, hf₀_H, rfl⟩)
  set B := (2 * Real.pi * (r : ℝ) * τ₁) / M ^ 2 + K₁ * (s₀ ^ 2 + supz ^ 2)
  have hB_lt : B < ε₁ := by
    have hsq1 := pow_lt_pow_left₀ hs0 (norm_nonneg _) two_ne_zero
    have hsq2 := pow_lt_pow_left₀ hsup hsup_nn two_ne_zero
    have h23 : K₁ * (Real.sqrt (ε₁ / (3 * K₁)) ^ 2 + Real.sqrt (ε₁ / (3 * K₁)) ^ 2) =
        2 * ε₁ / 3 := by
      rw [Real.sq_sqrt (by positivity)]; field_simp [hK₁_pos.ne']; ring
    linarith [mul_lt_mul_of_pos_left (add_lt_add hsq1 hsq2) hK₁_pos]
  intro f hf
  have hf_b := specFun_le_of_mem (hH_sub hf)
  have hf_pos : ∀ ω : SpecDom, 0 < f ω := fun ω ↦ hτ₀.trans_le (hf_b ω).1
  have hS := whittlePrecision_posDef hgram hf_pos
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  have hcheb := multivariateGaussian_design_norm_ge_le X θ₀ (whittlePMLE X f z)
    hCov_pd.posSemidef hM
  have htr := trace_freqDesign_mul_whittleAsympCov_le X hf_pos (fun ω ↦ (hf_b ω).2) hS
  have hproj := norm_sq_freqDesign_whittlePMLE_sub_le X θ₀ hτ₀ hgram hf_b z
  have hW_tri : ‖(W f).toEuclideanLin (ξloc z)‖ ^ 2 ≤ 2 * (s₀ ^ 2 + supz ^ 2) := by
    have hsup_ge : ‖(W f - W f₀).toEuclideanLin (ξloc z)‖ ≤ supz := by
      dsimp only [supz]; rw [nuisanceLinSup_apply]
      exact le_csSup (bddAbove_nuisanceLinSet ξloc hf₀_spec hA hW_lip z) ⟨f, hf, rfl⟩
    have hsum : (W f).toEuclideanLin (ξloc z) =
        (W f₀).toEuclideanLin (ξloc z) + (W f - W f₀).toEuclideanLin (ξloc z) := by
      rw [toEuclideanLin_sub]; abel
    have hns := (hsum ▸ norm_add_le _ _).trans (add_le_add_right hsup_ge _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hns 2).trans (by linarith [sq_nonneg (s₀ - supz)])
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_inv := inv_anti₀ (mul_pos hc hn_pos) hmin_ge
  have hW_split : ((Real.sqrt (n : ℝ))⁻¹ * M⁻¹) ^ 2 *
      ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2 =
      ‖(W f).toEuclideanLin (ξloc z)‖ ^ 2 := by
    rw [hW_eq f, toEuclideanLin_smul, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hquad_le : ‖X.toEuclideanLin (whittlePMLE X f z - θ₀)‖ ^ 2 / M ^ 2 ≤
      K₁ * (s₀ ^ 2 + supz ^ 2) := by
    calc _ ≤ ((2 * Real.pi * τ₁) ^ 2 * ((isHermitian_gram X).minEigenvalue)⁻¹ *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2) / M ^ 2 := by
          rw [hξ_eq]; exact div_le_div_of_nonneg_right hproj (sq_nonneg _)
      _ ≤ ((2 * Real.pi * τ₁) ^ 2 * (c * (n : ℝ))⁻¹ *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2) / M ^ 2 := by
          gcongr
      _ = (2 * Real.pi * τ₁) ^ 2 * c⁻¹ * (((Real.sqrt (n : ℝ))⁻¹ * M⁻¹) ^ 2 *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ ^ 2) := by
          rw [mul_inv, mul_pow ((Real.sqrt (n : ℝ))⁻¹), inv_pow, inv_pow, Real.sq_sqrt hn_pos.le]
          field_simp [hc.ne', hn_pos.ne', hM.ne']
      _ = ((2 * Real.pi * τ₁) ^ 2 * c⁻¹) * ‖(W f).toEuclideanLin (ξloc z)‖ ^ 2 := by rw [hW_split]
      _ ≤ K₁ * (s₀ ^ 2 + supz ^ 2) := by
          dsimp only [K₁]
          exact (mul_le_mul_of_nonneg_left hW_tri (by positivity)).trans_eq (by ring)
  refine (hcheb.trans ?_).trans hB_lt.le
  rw [add_div]
  exact add_le_add (div_le_div_of_nonneg_right htr (sq_nonneg _)) hquad_le

private lemma slice_gaussian_ball_ge_half {n r : ℕ} [NeZero r]
    (X : Matrix (Fin n) (Fin r) ℝ) (θ₀ : EuclideanSpace ℝ (Fin r)) (f₀ : SpecFun)
    {τ₀ τ₁ c ε_g : ℝ} (hτ₀ : 0 < τ₀) (hc : 0 < c) (hεg : 0 < ε_g)
    (hn : 0 < n) (hgram : (Xᵀ * X).PosDef)
    (hmin_ge : c * (n : ℝ) ≤ (isHermitian_gram X).minEigenvalue)
    (htr_ball : (r : ℝ) * ((2 * Real.pi * τ₁) * (c * (n : ℝ))⁻¹) / (ε_g / 2) ^ 2 ≤ 1 / 2)
    {W : SpecFun → Matrix (Fin r) (Fin n) ℝ}
    {ξloc : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hW_eq : ∀ f, W f = (n : ℝ)⁻¹ • ((freqDesign X)ᵀ * (whittleDiag n f)⁻¹))
    {A : ℝ} (hA : 0 ≤ A)
    (hW_lip : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    (hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁) {z : EuclideanSpace ℝ (Fin n)}
    (hs0 : ‖(W f₀).toEuclideanLin (ξloc z)‖ < ε_g / (4 * (2 * Real.pi * τ₁ * c⁻¹)))
    (hsup : nuisanceLinSup τ₀ τ₁ f₀ W ξloc z < ε_g / (4 * (2 * Real.pi * τ₁ * c⁻¹)))
    (hξ_eq : ξloc z = freqObs z - (freqDesign X).toEuclideanLin θ₀) :
    ∀ f ∈ nuisanceConcSet τ₀ τ₁ f₀ n,
      (1 / 2 : ℝ) ≤ (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real
        (Metric.ball θ₀ ε_g) := by
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le ((specFun_le_of_mem hf₀_spec zeroSpecDom).1.trans
    (specFun_le_of_mem hf₀_spec zeroSpecDom).2)
  set K₂ := 2 * Real.pi * τ₁ * c⁻¹; have hK₂_pos : 0 < K₂ := by positivity
  have hH_sub : nuisanceConcSet τ₀ τ₁ f₀ n ⊆ specTruncSet τ₀ τ₁ :=
    fun _ hf ↦ (mem_nuisanceConcSet_iff.mp hf).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlam_inv := inv_anti₀ (mul_pos hc hn_pos) hmin_ge
  intro f hf
  have hf_b := specFun_le_of_mem (hH_sub hf)
  have hf_pos : ∀ ω : SpecDom, 0 < f ω := fun ω ↦ hτ₀.trans_le (hf_b ω).1
  have hS := whittlePrecision_posDef hgram hf_pos
  have hCov_pd : (whittleAsympCov X f).PosDef := by rw [whittleAsympCov_def]; exact hS.inv
  have : IsProbabilityMeasure (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)) :=
    inferInstance
  have hW_tri : ‖(W f).toEuclideanLin (ξloc z)‖ < ε_g / (2 * K₂) := by
    have hsup_ge : ‖(W f - W f₀).toEuclideanLin (ξloc z)‖ ≤ nuisanceLinSup τ₀ τ₁ f₀ W ξloc z := by
      rw [nuisanceLinSup_apply]
      exact le_csSup (bddAbove_nuisanceLinSet ξloc hf₀_spec hA hW_lip z) ⟨f, hf, rfl⟩
    have hsum : (W f).toEuclideanLin (ξloc z) =
        (W f₀).toEuclideanLin (ξloc z) + (W f - W f₀).toEuclideanLin (ξloc z) := by
      rw [toEuclideanLin_sub]; abel
    have hns := (hsum ▸ norm_add_le _ _).trans (add_le_add_right hsup_ge _)
    have hlt := hns.trans_lt (add_lt_add hs0 hsup)
    exact hlt.trans_eq (by ring)
  have hpmle_lt : ‖whittlePMLE X f z - θ₀‖ < ε_g / 2 := by
    have hW_norm : (n : ℝ)⁻¹ * ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin
        (ξloc z)‖ = ‖(W f).toEuclideanLin (ξloc z)‖ := by
      rw [hW_eq f, toEuclideanLin_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc ‖whittlePMLE X f z - θ₀‖
        ≤ (2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹ *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ := by
          rw [hξ_eq]; exact norm_whittlePMLE_sub_le X θ₀ hτ₀ hgram hf_b z
      _ ≤ (2 * Real.pi * τ₁) * (c * (n : ℝ))⁻¹ *
            ‖((freqDesign X)ᵀ * (whittleDiag n f)⁻¹).toEuclideanLin (ξloc z)‖ := by gcongr
      _ = K₂ * ‖(W f).toEuclideanLin (ξloc z)‖ := by
          rw [← hW_norm, mul_inv]; dsimp only [K₂]; ring
      _ < K₂ * (ε_g / (2 * K₂)) := mul_lt_mul_of_pos_left hW_tri hK₂_pos
      _ = ε_g / 2 := by field_simp [hK₂_pos.ne']
  have hcompl_sub : (Metric.ball θ₀ ε_g)ᶜ ⊆
      {θ | ε_g / 2 ≤ ‖θ - whittlePMLE X f z‖} := fun θ hθ ↦ by
    have hge : ε_g ≤ ‖θ - θ₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hθ
    have htri : ‖θ - θ₀‖ ≤ ‖θ - whittlePMLE X f z‖ + ‖whittlePMLE X f z - θ₀‖ := by
      rw [show θ - θ₀ = (θ - whittlePMLE X f z) + (whittlePMLE X f z - θ₀) by abel]
      exact norm_add_le _ _
    change ε_g / 2 ≤ ‖θ - whittlePMLE X f z‖
    linarith
  have hcompl_le : (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real
      (Metric.ball θ₀ ε_g)ᶜ ≤ 1 / 2 := by
    calc (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real
          (Metric.ball θ₀ ε_g)ᶜ
        ≤ (multivariateGaussian (whittlePMLE X f z) (whittleAsympCov X f)).real
            {θ | ε_g / 2 ≤ ‖θ - whittlePMLE X f z‖} :=
          measureReal_mono hcompl_sub (measure_ne_top _ _)
      _ ≤ (whittleAsympCov X f).trace / (ε_g / 2) ^ 2 :=
          multivariateGaussian_norm_sub_ge_le (whittlePMLE X f z) hCov_pd.posSemidef (by positivity)
      _ ≤ ((r : ℝ) * ((2 * Real.pi * τ₁) * ((isHermitian_gram X).minEigenvalue)⁻¹)) /
            (ε_g / 2) ^ 2 :=
          div_le_div_of_nonneg_right (whittleAsympCov_trace_le X hτ₀ hgram hf_b) (sq_nonneg _)
      _ ≤ ((r : ℝ) * ((2 * Real.pi * τ₁) * (c * (n : ℝ))⁻¹)) / (ε_g / 2) ^ 2 := by gcongr
      _ ≤ 1 / 2 := htr_ball
  rw [MeasureTheory.probReal_compl_eq_one_sub Metric.isOpen_ball.measurableSet] at hcompl_le
  linarith

private lemma tendsto_whittle_linSup_and_f₀_of_scale {r : ℕ} [NeZero r]
    {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ} (θ₀ : EuclideanSpace ℝ (Fin r))
    {f₀ : SpecFun} {τ₀ τ₁ C : ℝ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hC_pos : 0 < C)
    (hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω) (hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁) {N₀ : ℕ}
    (hX_bd : ∀ n, N₀ ≤ n → 0 < n ∧ ((X n)ᵀ * X n).PosDef ∧
      (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ))
    (s : ℕ → ℝ) (hs_nn : ∀ n, 0 ≤ s n) (hs_le1 : ∀ n, N₀ ≤ n → s n * Real.sqrt (n : ℝ) ≤ 1)
    (hs_lim : Tendsto (fun n : ℕ ↦ (s n) ^ 2 * (n : ℝ)) atTop (𝓝 0))
    {c₀ : ℝ} (hc₀_pos : 0 < c₀) :
    let X' : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ := fun n ↦ if N₀ ≤ n then X n else 0
    let W : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ := fun n g ↦
      s n • ((freqDesign (X' n))ᵀ * (whittleDiag n g)⁻¹)
    let A : ℕ → ℝ := fun n ↦
      Real.sqrt ((r : ℝ) * C) / (2 * Real.pi * τ₀ ^ 2) * (s n * Real.sqrt (n : ℝ))
    let ξloc : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
      fun n w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀
    (∀ n, 0 ≤ A n) ∧
      (∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W n f - W n g‖ ≤ A n * ‖f - g‖) ∧
      Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
        {z | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξloc n) z}) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
        {z | c₀ ≤ ‖(W n f₀).toEuclideanLin (ξloc n z)‖}) atTop (𝓝 0) := by
  intro X' W A ξloc
  have hA_nn : ∀ n, 0 ≤ A n := fun n ↦ by
    dsimp only [A]
    exact mul_nonneg (by positivity) (mul_nonneg (hs_nn n) (Real.sqrt_nonneg _))
  have hW : ∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
      ‖W n f - W n g‖ ≤ A n * ‖f - g‖ := fun n f hf g hg ↦ by
    by_cases hn : N₀ ≤ n
    · obtain ⟨_, _, hmax_le⟩ := hX_bd n hn
      have hX'_eq : X' n = X n := ite_eq_left_iff.mpr fun h ↦ absurd hn h
      have hsqrt_le : Real.sqrt ((X' n)ᵀ * X' n).trace ≤
          Real.sqrt ((r : ℝ) * C) * Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_mul (by positivity)]; refine Real.sqrt_le_sqrt ?_
        rw [hX'_eq]; exact (gram_trace_le_card_mul_maxEigenvalue (X n)).trans <|
          (mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans_eq (by ring)
      have hfrob := frobenius_norm_freqDesign_transpose_mul_whittleDiag_inv_sub_le (X' n) hτ₀
        (fun ω ↦ (mem_specTruncSet_iff.mp hf).2.1 ω)
        (fun ω ↦ (mem_specTruncSet_iff.mp hg).2.1 ω)
      rw [show W n f - W n g = s n • ((freqDesign (X' n))ᵀ * (whittleDiag n f)⁻¹ -
            (freqDesign (X' n))ᵀ * (whittleDiag n g)⁻¹) from by dsimp only [W]; rw [smul_sub],
        norm_smul, Real.norm_of_nonneg (hs_nn n)]
      calc s n * ‖(freqDesign (X' n))ᵀ * (whittleDiag n f)⁻¹ -
              (freqDesign (X' n))ᵀ * (whittleDiag n g)⁻¹‖
          ≤ s n * (Real.sqrt ((X' n)ᵀ * X' n).trace / (2 * Real.pi * τ₀ ^ 2) * ‖f - g‖) :=
            mul_le_mul_of_nonneg_left hfrob (hs_nn n)
        _ ≤ s n * ((Real.sqrt ((r : ℝ) * C) * Real.sqrt (n : ℝ)) /
              (2 * Real.pi * τ₀ ^ 2) * ‖f - g‖) := by gcongr; exact hs_nn n
        _ = A n * ‖f - g‖ := by dsimp only [A]; ring
    · have hW0 : ∀ h : SpecFun, W n h = 0 := fun h ↦ by
        dsimp only [W, X']
        rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hn, freqDesign_def, Matrix.mul_zero,
          Matrix.transpose_zero, Matrix.zero_mul, smul_zero]
      rw [hW0 f, hW0 g, sub_self, norm_zero]
      exact mul_nonneg (hA_nn n) (norm_nonneg _)
  let Ω := (n : ℕ) → EuclideanSpace ℝ (Fin n)
  have hprob : ∀ n, IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) := fun n ↦ by
    rw [whittleLinearLaw_def]; infer_instance
  let P : Measure Ω := Measure.infinitePi (fun n ↦ whittleLinearLaw (X n) θ₀ f₀)
  let ξ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n) := fun n ω ↦ ξloc n (ω n)
  let σSq : (n : ℕ) → Fin n → ℝ≥0 := fun n j ↦
    ⟨2 * Real.pi * f₀ (whittleFreq n j), mul_nonneg (by positivity) (hf₀_pos _).le⟩
  have hσ : ∀ n j, (σSq n j : ℝ) ≤ 2 * Real.pi * τ₁ := fun n j ↦
    mul_le_mul_of_nonneg_left (specFun_le_of_mem hf₀_spec _).2 (by positivity)
  have hξloc_meas : ∀ n, Measurable (ξloc n) := fun n ↦ by
    dsimp only [ξloc]; rw [freqObs_def]
    exact ((LinearMap.continuous_of_finiteDimensional _).sub continuous_const).measurable
  have hξ_law : ∀ n, HasLaw (ξ n)
      (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq n j : ℝ))) P := fun n ↦
    ⟨((hξloc_meas n).comp (measurable_pi_apply n)).aemeasurable, by
      rw [show ξ n = ξloc n ∘ (fun ω : Ω ↦ ω n) from rfl,
        ← Measure.map_map (hξloc_meas n) (measurable_pi_apply n), Measure.infinitePi_map_eval]
      have hm := map_whittleLinearLaw_weight_sub (X n) θ₀ hf₀_pos (1 : Matrix (Fin n) (Fin n) ℝ)
      simp only [toEuclideanLin_one, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
        whittleDiag_def] at hm
      exact hm.trans rfl⟩
  have hA_lim : Tendsto (fun n : ℕ ↦ A n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) := by
    have hlog_lim : Tendsto (fun n : ℕ ↦ (Real.sqrt ((r : ℝ) * C) / (2 * Real.pi * τ₀ ^ 2)) /
        Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_atTop.mpr fun b ↦ ?_)
      obtain ⟨N, hN⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp
        tendsto_natCast_atTop_atTop).eventually_ge_atTop (max b 0 ^ 2))
      exact ⟨N, fun n hn ↦ (le_max_left b 0).trans (Real.le_sqrt_of_sq_le (hN n hn))⟩
    refine squeeze_zero' (Eventually.of_forall fun n ↦ div_nonneg (hA_nn n) (Real.sqrt_nonneg _))
      ?_ hlog_lim
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [A]; rw [mul_div_right_comm]
    exact mul_le_of_le_one_right (by positivity) (hs_le1 n hn)
  have hτ₁_pos : 0 < τ₁ := hτ₀.trans_le hτ₀₁
  have hsup_whittle : Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξloc n) z}) atTop (𝓝 0) := by
    have hsup_conv := tendsto_measureReal_nuisanceLinSup_ge W ξ σSq A hτ₀ hτ₀₁ (by positivity)
      hf₀_spec hσ hA_nn hξ_law hW hA_lim hc₀_pos
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsup_conv
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hmeas_sup := measurable_nuisanceLinSup hn2 hτ₀ hτ₀₁ hf₀_spec (hA_nn n) (hW n)
      (hξloc_meas n)
    have hlaw_eval : HasLaw (fun ω : Ω ↦ ω n) (whittleLinearLaw (X n) θ₀ f₀) P :=
      ⟨(measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_eval _ n⟩
    rw [show {ω : Ω | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω} =
        {ω : Ω | c₀ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξloc n) (ω n)} by
      ext ω; simp only [Set.mem_ofPred_eq, nuisanceLinSup_apply, ξ]]
    simpa only [Set.mem_Ici] using (hlaw_eval.measureReal_eq
      (hmeas_sup (measurableSet_Ici : MeasurableSet (Set.Ici c₀)))).symm.le
  have hf₀_term : Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | c₀ ≤ ‖(W n f₀).toEuclideanLin (ξloc n z)‖}) atTop (𝓝 0) := by
    have hcheb_lim : Tendsto (fun n ↦ (τ₁ / (2 * Real.pi * τ₀ ^ 2) * ((r : ℝ) * C)) *
        ((s n) ^ 2 * (n : ℝ)) / c₀ ^ 2) atTop (𝓝 0) := by
      simpa using ((hs_lim.const_mul _).div_const (c₀ ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hcheb_lim
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨_, _, hmax_le⟩ := hX_bd n hn
    have hX'_eq : X' n = X n := ite_eq_left_iff.mpr fun h ↦ absurd hn h
    have hW_psd : ((W n f₀) * whittleDiag n f₀ * (W n f₀)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (whittleDiag_posDef n hf₀_pos).posSemidef.mul_mul_conjTranspose_same (W n f₀)
    have hmeas_W : Measurable (fun z ↦ (W n f₀).toEuclideanLin (ξloc n z)) :=
      (LinearMap.continuous_of_finiteDimensional _).measurable.comp (hξloc_meas n)
    have hmap_real : (whittleLinearLaw (X n) θ₀ f₀).real
        {z | c₀ ≤ ‖(W n f₀).toEuclideanLin (ξloc n z)‖} =
        (multivariateGaussian 0 ((W n f₀) * whittleDiag n f₀ * (W n f₀)ᵀ)).real
          {y | c₀ ≤ ‖y‖} := by
      rw [← map_whittleLinearLaw_weight_sub (X n) θ₀ hf₀_pos (W n f₀), measureReal_def,
        measureReal_def, Measure.map_apply hmeas_W
          (isClosed_le continuous_const continuous_norm).measurableSet]; rfl
    rw [hmap_real]
    refine (multivariateGaussian_zero_norm_ge_le hW_psd hc₀_pos).trans
      (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    have htr_le := trace_scaled_whittleWeight_mul_diag_le (X n) (s n) hτ₀
      (fun ω ↦ (specFun_le_of_mem hf₀_spec ω).1) (fun ω ↦ (hf₀_pos ω).le)
      (fun ω ↦ (specFun_le_of_mem hf₀_spec ω).2)
    dsimp only at htr_le
    rw [show W n f₀ = s n • ((freqDesign (X n))ᵀ * (whittleDiag n f₀)⁻¹) from by
      dsimp only [W]; rw [hX'_eq]]
    have htrX : ((X n)ᵀ * X n).trace ≤ (r : ℝ) * C * (n : ℝ) :=
      (gram_trace_le_card_mul_maxEigenvalue (X n)).trans <|
        (mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans_eq (by ring)
    calc _ ≤ (s n) ^ 2 * (τ₁ / (2 * Real.pi * τ₀ ^ 2)) * ((X n)ᵀ * X n).trace := htr_le
      _ ≤ (s n) ^ 2 * (τ₁ / (2 * Real.pi * τ₀ ^ 2)) * ((r : ℝ) * C * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left htrX (by positivity)
      _ = _ := by ring
  exact ⟨hA_nn, hW, hsup_whittle, hf₀_term⟩

/-! ### 3. Marginal Parametric Posterior Contraction Under a Proper Prior (Lemma 8) -/

/-- **Lemma 8 (`\label{lemma:marginalParametric}`)**: under the design, spectral, truncation, and
proper prior assumptions, `whittleJointPosterior` concentrates on
`{θ | ‖X_n (θ - θ₀)‖ < M_n} ×ˢ ℋ_n` in `whittleLinearLaw`-probability for any `M_n → ∞`. -/
theorem tendsto_whittleJointPosterior_marginalParametric_whittleLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} {a : ℝ}
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ : ℝ}
    (hX : IsDesignMatrixAssump X) (hf₀ : IsSpectralModelAssump f₀ a)
    (hτ₀ : 0 < τ₀) (hτ₀_lt : ∀ ω : SpecDom, τ₀ < f₀ ω) (hf₀_lip : specLipNorm f₀ < τ₁)
    (hθ : IsThetaPriorAssump πθ θ₀) (hGP : IsGammaProcessAssump α β)
    (hp : IsDegreePriorAssump p)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | δ ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) := by
  have hf₀_pos : ∀ ω : SpecDom, 0 < f₀ ω := fun ω ↦ hτ₀.trans (hτ₀_lt ω)
  have hf₀_spec : f₀ ∈ specTruncSet τ₀ τ₁ :=
    mem_specTruncSet_iff.mpr ⟨hf₀.isSpecC1, fun ω ↦ (hτ₀_lt ω).le, hf₀_lip.le⟩
  have hτ₀₁_lt : τ₀ < τ₁ :=
    (hτ₀_lt zeroSpecDom).trans_le (specFun_le_of_mem hf₀_spec zeroSpecDom).2
  have hτ₁ : 0 < τ₁ := hτ₀.trans hτ₀₁_lt
  obtain ⟨hπθ_prob, _, g, C_g, U, hg_meas, hC_g_pos, hg_bd, hπθ_eq, hU_open, hθ₀_U, hg_cont,
      hg_pos⟩ := isThetaPriorAssump_def πθ θ₀ ▸ hθ
  set c_g := g θ₀ / 2
  have hc_g_pos : 0 < c_g := half_pos (hg_pos θ₀ hθ₀_U)
  obtain ⟨ε_g, hεg_pos, hε_c_bd⟩ := Metric.continuousAt_iff.mp
    ((hg_cont θ₀ hθ₀_U).continuousAt (hU_open.mem_nhds hθ₀_U)) c_g hc_g_pos
  have hg_ball : ∀ θ ∈ Metric.ball θ₀ ε_g, c_g ≤ g θ := fun θ hθ ↦ by
    have hdiff := hε_c_bd (Metric.mem_ball.mp hθ)
    rw [Real.dist_eq, abs_sub_lt_iff] at hdiff
    dsimp only [c_g] at hdiff ⊢; linarith [hdiff.2]
  set ε₁ := min (δ * c_g / (4 * C_g)) 1
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) zero_lt_one
  have hδ_ge : 2 * C_g / c_g * ε₁ < δ := by
    have h1 : 2 * C_g / c_g * ε₁ ≤ 2 * C_g / c_g * (δ * c_g / (4 * C_g)) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    have h2 : 2 * C_g / c_g * (δ * c_g / (4 * C_g)) = δ / 2 := by
      field_simp [hc_g_pos.ne', hC_g_pos.ne']; ring
    linarith
  obtain ⟨c, C, hc, hcC, hev_X⟩ := isDesignMatrixAssump_iff_eventually_bounds.mp hX
  have hC_pos : 0 < C := hc.trans_le hcC
  have hball_tr_lim : Tendsto (fun n : ℕ ↦
      (r : ℝ) * ((2 * Real.pi * τ₁) * (c * (n : ℝ))⁻¹) / (ε_g / 2) ^ 2) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ (c * (n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.pos_mul_atTop hc tendsto_natCast_atTop_atTop)
    simpa using (((hinv.const_mul _).const_mul (r : ℝ)).div_const ((ε_g / 2) ^ 2))
  have hev_all : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ (0 < n ∧ (X n).rank = r ∧ ((X n)ᵀ * X n).PosDef ∧
      c * (n : ℝ) ≤ (isHermitian_gram (X n)).minEigenvalue ∧
      (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ)) ∧
      1 ≤ M n ∧ (2 * Real.pi * (r : ℝ) * τ₁) / (M n) ^ 2 ≤ ε₁ / 3 ∧
      (r : ℝ) * ((2 * Real.pi * τ₁) * (c * (n : ℝ))⁻¹) / (ε_g / 2) ^ 2 ≤ 1 / 2 :=
    (eventually_ge_atTop 2).and <| hev_X.and <| (hM_lim.eventually_ge_atTop 1).and <|
      ((tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop two_ne_zero).comp hM_lim)).eventually_le_const (by linarith)).and
      (hball_tr_lim.eventually_le_const (by linarith))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  have hN₀_2 : 2 ≤ N₀ := (hN₀ N₀ le_rfl).1
  have hX_bd : ∀ n, N₀ ≤ n → 0 < n ∧ ((X n)ᵀ * X n).PosDef ∧
      (isHermitian_gram (X n)).maxEigenvalue ≤ C * (n : ℝ) := fun n hn ↦
    ⟨(hN₀ n hn).2.1.1, (hN₀ n hn).2.1.2.2.1, (hN₀ n hn).2.1.2.2.2.2⟩
  let Mpos : ℕ → ℝ := fun n ↦ max (M n) 1
  let s₁ : ℕ → ℝ := fun n ↦ (Real.sqrt (n : ℝ))⁻¹ * (Mpos n)⁻¹
  let s₂ : ℕ → ℝ := fun n ↦ (max (n : ℝ) 1)⁻¹
  have hs₁_nn : ∀ n, 0 ≤ s₁ n := fun n ↦ by dsimp only [s₁, Mpos]; positivity
  have hs₂_nn : ∀ n, 0 ≤ s₂ n := fun n ↦ by dsimp only [s₂]; positivity
  have hs₁_le1 : ∀ n, N₀ ≤ n → s₁ n * Real.sqrt (n : ℝ) ≤ 1 := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < Real.sqrt (n : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < n))
    rw [show s₁ n * Real.sqrt (n : ℝ) = (Mpos n)⁻¹ by
      dsimp only [s₁]; field_simp [hn_pos.ne']]
    exact inv_le_one_of_one_le₀ (le_max_right (M n) 1)
  have hs₂_le1 : ∀ n, N₀ ≤ n → s₂ n * Real.sqrt (n : ℝ) ≤ 1 := fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    rw [show s₂ n = (n : ℝ)⁻¹ by dsimp only [s₂]; rw [max_eq_left hn1]]
    calc (n : ℝ)⁻¹ * Real.sqrt (n : ℝ)
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ * Real.sqrt (n : ℝ) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = (Real.sqrt (n : ℝ))⁻¹ := by
          rw [mul_inv, mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr hn_pos).ne', mul_one]
      _ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr hn1)
  have hM_inv_lim : Tendsto (fun n ↦ (Mpos n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ le_max_left (M n) 1) hM_lim)
  have hs₁_lim : Tendsto (fun n : ℕ ↦ (s₁ n) ^ 2 * (n : ℝ)) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ (by simpa using hM_inv_lim.pow 2)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    dsimp only [s₁]; rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have hs₂_lim : Tendsto (fun n : ℕ ↦ (s₂ n) ^ 2 * (n : ℝ)) atTop (𝓝 0) := by
    refine Tendsto.congr' ?_ (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 1] with n hn1
    have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    dsimp only [s₂]; simp only [Function.comp_apply, max_eq_left hn1_r]
    field_simp [hn_pos.ne']
  set K₁ := 2 * (2 * Real.pi * τ₁) ^ 2 * c⁻¹
  set c₁ := Real.sqrt (ε₁ / (3 * K₁))
  have hc₁_pos : 0 < c₁ := Real.sqrt_pos.mpr (by positivity)
  set K₂ := 2 * Real.pi * τ₁ * c⁻¹
  set c₂ := ε_g / (4 * K₂)
  have hc₂_pos : 0 < c₂ := by positivity
  obtain ⟨hA₁_nn, hW₁, hsup₁, hf₀₁⟩ := tendsto_whittle_linSup_and_f₀_of_scale θ₀ hτ₀ hτ₀₁_lt.le
    hC_pos hf₀_pos hf₀_spec hX_bd s₁ hs₁_nn hs₁_le1 hs₁_lim hc₁_pos
  obtain ⟨hA₂_nn, hW₂, hsup₂, hf₀₂⟩ := tendsto_whittle_linSup_and_f₀_of_scale θ₀ hτ₀ hτ₀₁_lt.le
    hC_pos hf₀_pos hf₀_spec hX_bd s₂ hs₂_nn hs₂_le1 hs₂_lim hc₂_pos
  let X' : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ := fun n ↦ if N₀ ≤ n then X n else 0
  let W₁ : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ := fun n f ↦
    s₁ n • ((freqDesign (X' n))ᵀ * (whittleDiag n f)⁻¹)
  let W₂ : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ := fun n f ↦
    s₂ n • ((freqDesign (X' n))ᵀ * (whittleDiag n f)⁻¹)
  let ξloc : (n : ℕ) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun n w ↦ freqObs w - (freqDesign (X n)).toEuclideanLin θ₀
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hf₀₁.add hsup₁).add (hf₀₂.add hsup₂))
  filter_upwards [eventually_ge_atTop N₀] with n hn
  obtain ⟨hn2, ⟨hn_pos, _, hgram, hmin_ge, _⟩, ⟨hM1, htr1, htr2⟩⟩ := hN₀ n hn
  have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hΓ_meas : MeasurableSet {θ : EuclideanSpace ℝ (Fin r) |
      M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} :=
    (isClosed_le continuous_const
      ((LinearMap.continuous_of_finiteDimensional ((X n).toEuclideanLin)).comp
        (continuous_id.sub continuous_const)).norm).measurableSet
  have hH_meas : MeasurableSet (nuisanceConcSet τ₀ τ₁ f₀ n) := by
    rw [nuisanceConcSet_def]
    exact (measurableSet_specTruncSet τ₀ τ₁).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const).measurableSet
  have hH_sub : nuisanceConcSet τ₀ τ₁ f₀ n ⊆ specTruncSet τ₀ τ₁ :=
    fun _ hf ↦ (mem_nuisanceConcSet_iff.mp hf).1
  have hsub : {z | δ ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)} ⊆
      ({z | c₁ ≤ ‖(W₁ n f₀).toEuclideanLin (ξloc n z)‖} ∪
        {z | c₁ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W₁ n) (ξloc n) z}) ∪
      ({z | c₂ ≤ ‖(W₂ n f₀).toEuclideanLin (ξloc n z)‖} ∪
        {z | c₂ ≤ nuisanceLinSup τ₀ τ₁ f₀ (W₂ n) (ξloc n) z}) := fun z hz ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hnum := slice_gaussian_design_tail_lt (X n) θ₀ f₀ hτ₀ hc hε₁_pos hn_pos
      (lt_of_lt_of_le zero_lt_one hM1) hgram hmin_ge htr1
      (fun f ↦ by
        dsimp only [W₁, X', s₁, Mpos]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, max_eq_left hM1])
      (hA₁_nn n) (hW₁ n) hf₀_spec (by omega) hnot.1.1 hnot.1.2 rfl
    have hden := slice_gaussian_ball_ge_half (X n) θ₀ f₀ hτ₀ hc hεg_pos hn_pos hgram hmin_ge htr2
      (fun f ↦ by
        dsimp only [W₂, X', s₂]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, max_eq_left hn1_r])
      (hA₂_nn n) (hW₂ n) hf₀_spec hnot.2.1 hnot.2.2 rfl
    have hlt := whittleJointPosterior_prod_le_of_slice_bounds (X n) θ₀ πθ hπθ_prob α β p hτ₀
      hτ₀₁_lt hGP hp hgram hg_meas hC_g_pos hg_bd hπθ_eq hc_g_pos hg_ball hΓ_meas hH_meas hH_sub
      hε₁_pos.le hnum hden hδ_ge
    exact absurd ((hz : δ ≤ _).trans_lt hlt) (lt_irrefl δ)
  have : IsProbabilityMeasure (whittleLinearLaw (X n) θ₀ f₀) := by
    rw [whittleLinearLaw_def]; infer_instance
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans <|
    (measureReal_union_le _ _).trans <|
      add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)

/-- **Lemma 8** (`HasBvMLinearModelSetup` specialization, `whittleLinearLaw`-probability). -/
theorem tendsto_whittleJointPosterior_marginalParametric_whittleLaw_of_setup
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (h_setup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (whittleLinearLaw (X n) θ₀ f₀).real
      {z | δ ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) :=
  tendsto_whittleJointPosterior_marginalParametric_whittleLaw θ₀ πθ α β p h_setup.design
    h_setup.spectral h_setup.tau_zero_pos h_setup.tau_zero_lt_f h_setup.lipNorm_lt_tau_one
    h_setup.thetaPrior h_setup.gammaPrior h_setup.degreePrior hM_lim hδ

/-- **Lemma 8** (`\label{lemma:marginalParametric}`, `trueObsLaw`-probability). -/
theorem tendsto_whittleJointPosterior_marginalParametric_trueObsLaw
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    (θ₀ : EuclideanSpace ℝ (Fin r)) {f₀ : SpecFun} {a : ℝ}
    (πθ : Measure (EuclideanSpace ℝ (Fin r))) (α β : ℝ → ℝ) (p : ℕ → ℝ) {τ₀ τ₁ : ℝ}
    (hX : IsDesignMatrixAssump X) (hf₀ : IsSpectralModelAssump f₀ a)
    (hτ₀ : 0 < τ₀) (hτ₀_lt : ∀ ω : SpecDom, τ₀ < f₀ ω) (hf₀_lip : specLipNorm f₀ < τ₁)
    (hθ : IsThetaPriorAssump πθ θ₀) (hGP : IsGammaProcessAssump α β)
    (hp : IsDegreePriorAssump p)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z | δ ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw hf₀ X θ₀ _
    (tendsto_whittleJointPosterior_marginalParametric_whittleLaw θ₀ πθ α β p hX hf₀ hτ₀ hτ₀_lt
      hf₀_lip hθ hGP hp hM_lim hδ)

/-- **Lemma 8** (`HasBvMLinearModelSetup` specialization, `trueObsLaw`-probability). -/
theorem tendsto_whittleJointPosterior_marginalParametric_trueObsLaw_of_setup
    {r : ℕ} [NeZero r] {X : (n : ℕ) → Matrix (Fin n) (Fin r) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin r)} {f₀ : SpecFun} {a : ℝ}
    {πθ : Measure (EuclideanSpace ℝ (Fin r))} {α β : ℝ → ℝ} {p : ℕ → ℝ} {τ₀ τ₁ : ℝ}
    (h_setup : HasBvMLinearModelSetup X θ₀ f₀ a πθ α β p τ₀ τ₁)
    {M : ℕ → ℝ} (hM_lim : Tendsto M atTop atTop) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (trueObsLaw (X n) θ₀ f₀).real
      {z | δ ≤ (whittleJointPosterior (X n) πθ α β p τ₀ τ₁ z).real
        ({θ | M n ≤ ‖(X n).toEuclideanLin (θ - θ₀)‖} ×ˢ nuisanceConcSet τ₀ τ₁ f₀ n)})
      atTop (𝓝 0) :=
  tendsto_trueObsLaw_of_tendsto_whittleLinearLaw h_setup.spectral X θ₀ _
    (tendsto_whittleJointPosterior_marginalParametric_whittleLaw_of_setup h_setup hM_lim hδ)

end Lemma8

end Papers.arxiv_2409_16207
