module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v1), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Tight
public import Papers.arxiv_2405_06528.GaussianChannel

import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# KL–Rate-Distortion Pythagorean Inequality and Gaussian Limit Uniqueness

This module establishes the information-theoretic compactness and uniqueness tools used to
identify weak limits of near-optimal two-dimensional Gaussian rate-distortion couplings:

- `nuLaw`, `nuLaw_def`, `instIsProbabilityMeasureNuLaw`: backward-channel Gaussian reference law
  obtained by adding independent isotropic noise $\mathcal{N}(0, \tfrac{1}{2} I_2)$ to a
  reconstruction distribution $\mu$.
- `klDiv_nuLaw_add_le_mutualInfo`: exact KL–rate-distortion Pythagorean lower bound
  $D_{\mathrm{KL}}(\rho \| \nu_{\rho_2}) + \tfrac{1}{2} \log(4 \det S) \le I(\rho)$ for
  couplings with Gaussian first marginal $\mathcal{N}(0, S)$ and quadratic distortion at most $1$.
- `isTightMeasureSet_of_bounded_second_moment`: tightness of a sequence of couplings with fixed
  Gaussian first marginal and uniformly bounded quadratic distortion.
- `tendsto_nuLaw_of_tendsto_snd`: weak continuity of the reference-law map $\mu \mapsto \nu_\mu$.
- `gaussian_limit_from_klDiv_zero`: identification of a zero-KL limit coupling via characteristic
  functions as the optimal linear-Gaussian forward test channel.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### 1. Exact KL–Rate-Distortion Pythagorean Identity -/

/-- Backward-channel reference joint law of $(\hat{X} + E, \hat{X})$ for independent
$\hat{X} \sim \mu$ and $E \sim \mathcal{N}(0, \tfrac{1}{2} I_2)$. -/
def nuLaw (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (μ.prod (multivariateGaussian 0 ((2⁻¹ : ℝ) • 1))).map fun p ↦ (p.1 + p.2, p.1)

/-- Definitional unfolding of `nuLaw`. -/
theorem nuLaw_def (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    nuLaw μ =
      (μ.prod (multivariateGaussian 0 ((2⁻¹ : ℝ) • 1))).map fun p ↦ (p.1 + p.2, p.1) := by
  rfl

instance instIsProbabilityMeasureNuLaw (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (nuLaw μ) := by
  rw [nuLaw_def]; infer_instance

private lemma lintegral_add_left_euclideanSpace {ι : Type*} [Fintype ι]
    (f : V ι → ℝ≥0∞) (hf : Measurable f) (a : V ι) :
    ∫⁻ x, f (a + x) ∂volume = ∫⁻ x, f x ∂volume := by
  have mp := _root_.PiLp.volume_preserving_toLp (ι := ι)
  conv_lhs => rw [← mp.map_eq, lintegral_map (f := fun x ↦ f (a + x))
    (hf.comp (measurable_const_add a)) (by fun_prop)]
  conv_rhs => rw [← mp.map_eq, lintegral_map (f := f) hf (by fun_prop)]
  exact MeasureTheory.lintegral_add_left_eq_self
    (μ := (volume : Measure (ι → ℝ))) (fun x ↦ f (WithLp.toLp 2 x)) a.ofLp

private lemma gaussian_half_pdf_eq_mul_exp {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (x xhat : V (Fin 2)) :
    multivariateGaussianPDF 0 ((2⁻¹ : ℝ) • 1) (x - xhat) =
      multivariateGaussianPDF 0 S x *
        ENNReal.ofReal (Real.exp (2⁻¹ * Real.log (4 * S.det) +
          2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - ‖x - xhat‖ ^ 2)) := by
  rw [multivariateGaussianPDF_def, multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (multivariateGaussianPDFReal_nonneg _ _ _)]
  refine congrArg ENNReal.ofReal ?_
  rw [multivariateGaussianPDFReal_def, multivariateGaussianPDFReal_def]
  dsimp only
  simp only [sub_zero, Fintype.card_fin, Nat.cast_ofNat]
  have hhalf_det : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 4⁻¹ := by
    simp only [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]; norm_num
  have hhalf_inv : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = (2 : ℝ) • 1 := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hhalf_quad : -⟪x - xhat, ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin
      (x - xhat)⟫ / 2 = -(‖x - xhat‖ ^ 2) := by
    have hl : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin (x - xhat) =
        (2 : ℝ) • (x - xhat) := by
      ext i; simp [Matrix.toEuclideanLin]
    rw [hl, inner_smul_right, real_inner_self_eq_norm_sq]; ring
  rw [hhalf_det, hhalf_inv, hhalf_quad]
  have hdet_factor :
      S.det ^ (-(1 : ℝ) / 2) * Real.exp (2⁻¹ * Real.log (4 * S.det)) =
        (4⁻¹ : ℝ) ^ (-(1 : ℝ) / 2) := by
    have h4S : 0 < 4 * S.det := mul_pos (by norm_num) hS.det_pos
    rw [mul_comm (2⁻¹ : ℝ), ← Real.rpow_def_of_pos h4S, Real.mul_rpow (by norm_num) hS.det_pos.le,
      mul_left_comm, ← Real.rpow_add hS.det_pos, show (-(1 : ℝ) / 2) + 2⁻¹ = 0 by norm_num,
      Real.rpow_zero, mul_one, show (-(1 : ℝ) / 2) = -(2⁻¹ : ℝ) by ring,
      Real.rpow_neg (by norm_num), Real.inv_rpow (by norm_num), inv_inv]
  have hexp_factor :
      Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) *
          Real.exp (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - ‖x - xhat‖ ^ 2) =
        Real.exp (-‖x - xhat‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [show 2⁻¹ * Real.log (4 * S.det) + 2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - ‖x - xhat‖ ^ 2 =
      2⁻¹ * Real.log (4 * S.det) + (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - ‖x - xhat‖ ^ 2) by ring,
    Real.exp_add]
  calc (2 * π) ^ (-(2 : ℝ) / 2) * (4⁻¹ : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - xhat‖ ^ 2)
      = (2 * π) ^ (-(2 : ℝ) / 2) *
          (S.det ^ (-(1 : ℝ) / 2) * Real.exp (2⁻¹ * Real.log (4 * S.det))) *
          (Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) *
            Real.exp (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - ‖x - xhat‖ ^ 2)) := by
          rw [hdet_factor, hexp_factor]
    _ = (2 * π) ^ (-(2 : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) *
          (Real.exp (2⁻¹ * Real.log (4 * S.det)) *
            Real.exp (2⁻¹ * ⟪x, S⁻¹.toEuclideanLin x⟫ - ‖x - xhat‖ ^ 2)) := by ring

private lemma nuLaw_eq_withDensity {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (μ : Measure (V (Fin 2))) [IsProbabilityMeasure μ] :
    let f : V (Fin 2) × V (Fin 2) → ℝ := fun z ↦
      2⁻¹ * Real.log (4 * S.det) + 2⁻¹ * ⟪z.1, S⁻¹.toEuclideanLin z.1⟫ - ‖z.1 - z.2‖ ^ 2
    nuLaw μ = ((multivariateGaussian 0 S).prod μ).withDensity
      fun z ↦ ENNReal.ofReal (Real.exp (f z)) := by
  dsimp only
  let E_law : Measure (V (Fin 2)) := multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)
  have hhalf_pd : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  let f : V (Fin 2) × V (Fin 2) → ℝ := fun z ↦
    2⁻¹ * Real.log (4 * S.det) + 2⁻¹ * ⟪z.1, S⁻¹.toEuclideanLin z.1⟫ - ‖z.1 - z.2‖ ^ 2
  have hcomp_meas : Measurable (fun z : V (Fin 2) × V (Fin 2) ↦
      multivariateGaussianPDF 0 S z.1) :=
        (measurable_multivariateGaussianPDF 0 S).comp measurable_fst
  have hRHS_eq : ((multivariateGaussian 0 S).prod μ).withDensity
      (fun z ↦ ENNReal.ofReal (Real.exp (f z))) =
      (volume.prod μ).withDensity fun z ↦ multivariateGaussianPDF 0 ((2⁻¹ : ℝ) • 1) (z.1 -
        z.2) := by
    rw [multivariateGaussian_eq_withDensity hS 0,
      prod_withDensity_left (measurable_multivariateGaussianPDF 0 S),
      ← withDensity_mul (volume.prod μ) hcomp_meas (by fun_prop)]
    refine withDensity_congr_ae (.of_forall fun z ↦ ?_)
    exact (gaussian_half_pdf_eq_mul_exp hS z.1 z.2).symm
  rw [hRHS_eq]
  ext A hA
  rw [nuLaw_def, Measure.map_apply (by fun_prop) hA,
    ← lintegral_indicator_one (hA.preimage (by fun_prop)),
    lintegral_prod _ (Measurable.indicator (by fun_prop) (hA.preimage (by fun_prop))).aemeasurable,
    withDensity_apply _ hA, ← lintegral_indicator hA,
    lintegral_prod_symm _ (Measurable.indicator (by fun_prop) hA).aemeasurable]
  refine lintegral_congr fun xhat ↦ ?_
  have he_law : E_law = volume.withDensity (multivariateGaussianPDF 0 ((2⁻¹ : ℝ) • 1)) :=
    multivariateGaussian_eq_withDensity hhalf_pd 0
  have hind_eq : (fun e : V (Fin 2) ↦ Set.indicator
      ((fun p : V (Fin 2) × V (Fin 2) ↦ (p.1 + p.2, p.1)) ⁻¹' A)
        (1 : V (Fin 2) × V (Fin 2) → ℝ≥0∞) (xhat, e)) =
      fun e : V (Fin 2) ↦ Set.indicator ((fun e : V (Fin 2) ↦ (xhat + e, xhat)) ⁻¹' A)
        (fun _ ↦ (1 : ℝ≥0∞)) e := by
    ext e
    by_cases h : (xhat + e, xhat) ∈ A
    · have h1 : (xhat, e) ∈ (fun p : V (Fin 2) × V (Fin 2) ↦ (p.1 + p.2, p.1)) ⁻¹' A := h
      have h2 : e ∈ (fun e : V (Fin 2) ↦ (xhat + e, xhat)) ⁻¹' A := h
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
    · have h1 : (xhat, e) ∉ (fun p : V (Fin 2) × V (Fin 2) ↦ (p.1 + p.2, p.1)) ⁻¹' A := h
      have h2 : e ∉ (fun e : V (Fin 2) ↦ (xhat + e, xhat)) ⁻¹' A := h
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  change ∫⁻ e, Set.indicator ((fun p : V (Fin 2) × V (Fin 2) ↦ (p.1 + p.2, p.1)) ⁻¹' A) 1
      (xhat, e) ∂E_law = _
  rw [he_law, hind_eq, lintegral_withDensity_eq_lintegral_mul volume
    (measurable_multivariateGaussianPDF 0 ((2⁻¹ : ℝ) • 1))
    (Measurable.indicator measurable_const (hA.preimage (by fun_prop)))]
  have hshift := lintegral_add_left_euclideanSpace
    (fun x ↦ A.indicator (fun z ↦ multivariateGaussianPDF 0 ((2⁻¹ : ℝ) • 1) (z.1 - z.2))
      (x, xhat))
    ((Measurable.indicator ((measurable_multivariateGaussianPDF 0 ((2⁻¹ : ℝ) • 1)).comp
      (measurable_fst.sub measurable_snd)) hA).comp (measurable_id.prodMk measurable_const))
    xhat
  rw [← hshift]
  refine lintegral_congr fun e ↦ ?_
  by_cases h : (xhat + e, xhat) ∈ A
  · have h2 : e ∈ (fun e : V (Fin 2) ↦ (xhat + e, xhat)) ⁻¹' A := h
    simp only [Pi.mul_apply, Set.indicator_of_mem h2, Set.indicator_of_mem h, mul_one,
      add_sub_cancel_left]
  · have h2 : e ∉ (fun e : V (Fin 2) ↦ (xhat + e, xhat)) ⁻¹' A := h
    simp only [Pi.mul_apply, Set.indicator_of_notMem h2, Set.indicator_of_notMem h, mul_zero]

/-- Exact KL–rate-distortion Pythagorean lower bound for a two-dimensional coupling with
Gaussian first marginal $\mathcal{N}(0, S)$ and quadratic distortion at most $1$. -/
theorem klDiv_nuLaw_add_le_mutualInfo {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (h4det : 1 ≤ 4 * S.det)
    {ρ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = multivariateGaussian 0 S)
    (hint : Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ‖z.1 - z.2‖ ^ 2) ρ)
    (hdist : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ ≤ 1) :
    klDiv ρ (nuLaw ρ.snd) + ENNReal.ofReal (2⁻¹ * Real.log (4 * S.det)) ≤ mutualInfo ρ := by
  let R : Measure (V (Fin 2) × V (Fin 2)) := ρ.fst.prod ρ.snd
  let f : V (Fin 2) × V (Fin 2) → ℝ := fun z ↦
    2⁻¹ * Real.log (4 * S.det) + 2⁻¹ * ⟪z.1, S⁻¹.toEuclideanLin z.1⟫ - ‖z.1 - z.2‖ ^ 2
  have hf_meas : Measurable f := by fun_prop
  have hnu : nuLaw ρ.snd = R.withDensity fun z ↦ ENNReal.ofReal (Real.exp (f z)) := by
    dsimp [R]; rw [hfst]; exact nuLaw_eq_withDensity hS ρ.snd
  have hR_ac_nu : R ≪ nuLaw ρ.snd := by
    rw [hnu]
    exact absolutelyContinuous_withDensity_ofReal (by fun_prop) (.of_forall fun z ↦ Real.exp_pos _)
  have hllr_nuR : llr (nuLaw ρ.snd) R =ᵐ[R] f := by
    rw [hnu]; exact TauCeti.llr_withDensity_exp hf_meas.aemeasurable
  have hfst_mem : MemLp id 2 ρ.fst := by rw [hfst]; exact IsGaussian.memLp_two_id
  let gX : V (Fin 2) → ℝ := fun x ↦ ⟪x, S⁻¹.toEuclideanLin x⟫
  have hgX_int : Integrable gX ρ.fst := by
    simpa [gX, sub_zero] using integrable_inner_toEuclideanLin_sub_of_memLp_two hfst_mem S⁻¹ 0
  have hgX_ρ : Integrable (fun z : V (Fin 2) × V (Fin 2) ↦ gX z.1) ρ :=
    (integrable_map_measure hgX_int.aestronglyMeasurable measurable_fst.aemeasurable).mp hgX_int
  have hf_int : Integrable f ρ := ((integrable_const _).add (hgX_ρ.const_mul 2⁻¹)).sub hint
  have hgX_val : ∫ z : V (Fin 2) × V (Fin 2), gX z.1 ∂ρ = 2 := by
    rw [← integral_map measurable_fst.aemeasurable hgX_int.aestronglyMeasurable]
    change ∫ x, gX x ∂ρ.fst = 2
    have hm₀ : ∫ x, x ∂ρ.fst = 0 := by rw [hfst, integral_id_multivariateGaussian]
    have hcov₀ : TauCeti.covMatrix ρ.fst = S := by
      rw [hfst, covMatrix_multivariateGaussian 0 hS.posSemidef]
    have h := integral_inner_toEuclideanLin_sub_eq_trace_add hfst_mem hS.inv.isHermitian 0
    simpa [gX, sub_zero, hm₀, hcov₀, Matrix.nonsing_inv_mul S
      (isUnit_iff_ne_zero.mpr hS.det_pos.ne')] using h
  have hsum_int : Integrable (fun z : V (Fin 2) × V (Fin 2) ↦
      2⁻¹ * Real.log (4 * S.det) + 2⁻¹ * gX z.1) ρ :=
    (integrable_const _).add (hgX_ρ.const_mul 2⁻¹)
  have hint_f : 2⁻¹ * Real.log (4 * S.det) ≤ ∫ z, f z ∂ρ := by
    change 2⁻¹ * Real.log (4 * S.det) ≤
      ∫ z, ((2⁻¹ * Real.log (4 * S.det) + 2⁻¹ * gX z.1) - ‖z.1 - z.2‖ ^ 2) ∂ρ
    rw [integral_sub hsum_int hint,
      integral_add (integrable_const _) (hgX_ρ.const_mul 2⁻¹), integral_const, probReal_univ,
      one_smul, integral_const_mul, hgX_val]
    linarith
  have hlog_nn : 0 ≤ 2⁻¹ * Real.log (4 * S.det) := mul_nonneg (by norm_num) (Real.log_nonneg h4det)
  rw [mutualInfo_def]
  change klDiv ρ (nuLaw ρ.snd) + ENNReal.ofReal (2⁻¹ * Real.log (4 * S.det)) ≤ klDiv ρ R
  by_cases hac : ρ ≪ R
  · have hρ_nu : ρ ≪ nuLaw ρ.snd := hac.trans hR_ac_nu
    have hchain := TauCeti.llr_add_llr hρ_nu hac
    have hllr_ρ : llr (nuLaw ρ.snd) R =ᵐ[ρ] f := hac.ae_le hllr_nuR
    have hchain_f : llr ρ (nuLaw ρ.snd) + f =ᵐ[ρ] llr ρ R := by
      filter_upwards [hchain, hllr_ρ] with z hz₁ hz₂
      simp only [Pi.add_apply] at hz₁ ⊢; rw [← hz₂, hz₁]
    by_cases hint_nu : Integrable (llr ρ (nuLaw ρ.snd)) ρ
    · have hint_R : Integrable (llr ρ R) ρ := (integrable_congr hchain_f).mp (hint_nu.add hf_int)
      have hkl_nu : (klDiv ρ (nuLaw ρ.snd)).toReal = ∫ z, llr ρ (nuLaw ρ.snd) z ∂ρ :=
        toReal_klDiv_of_measure_eq hρ_nu (by simp)
      have hkl_R : (klDiv ρ R).toReal = ∫ z, llr ρ R z ∂ρ :=
        toReal_klDiv_of_measure_eq hac (by simp)
      have hne_nu : klDiv ρ (nuLaw ρ.snd) ≠ ∞ := klDiv_ne_top hρ_nu hint_nu
      have hne_R : klDiv ρ R ≠ ∞ := klDiv_ne_top hac hint_R
      have hreal_le : (klDiv ρ (nuLaw ρ.snd)).toReal + 2⁻¹ * Real.log (4 * S.det) ≤
          (klDiv ρ R).toReal := by
        rw [hkl_R, ← integral_congr_ae hchain_f, Pi.add_def, integral_add hint_nu hf_int, ← hkl_nu]
        linarith
      calc klDiv ρ (nuLaw ρ.snd) + ENNReal.ofReal (2⁻¹ * Real.log (4 * S.det))
          = ENNReal.ofReal (klDiv ρ (nuLaw ρ.snd)).toReal +
              ENNReal.ofReal (2⁻¹ * Real.log (4 * S.det)) := by rw [ENNReal.ofReal_toReal hne_nu]
        _ = ENNReal.ofReal ((klDiv ρ (nuLaw ρ.snd)).toReal + 2⁻¹ * Real.log (4 * S.det)) :=
            (ENNReal.ofReal_add ENNReal.toReal_nonneg hlog_nn).symm
        _ ≤ ENNReal.ofReal (klDiv ρ R).toReal := ENNReal.ofReal_le_ofReal hreal_le
        _ = klDiv ρ R := ENNReal.ofReal_toReal hne_R
    · have hint_R : ¬ Integrable (llr ρ R) ρ := fun h' ↦ by
        have h'' := ((integrable_congr hchain_f.symm).mp h').sub hf_int
        rw [add_sub_cancel_right] at h''; exact hint_nu h''
      rw [klDiv_of_not_integrable hint_R]; exact le_top
  · rw [klDiv_of_not_ac hac]; exact le_top

/-! ### 2. Tightness, Weak Convergence, and Characteristic Function Uniqueness -/

/-- A sequence of probability couplings with fixed Gaussian first marginal $\mathcal{N}(0, S)$ and
uniformly bounded quadratic distortion is tight. -/
theorem isTightMeasureSet_of_bounded_second_moment {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef)
    (F : ℕ → Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))
    (hprob : ∀ n, IsProbabilityMeasure (F n))
    (hfst : ∀ n, (F n).fst = multivariateGaussian 0 S)
    (hmem : ∀ n, Integrable (fun z ↦ ‖z.1 - z.2‖ ^ 2) (F n))
    (hdist : ∀ n, ∫ z, ‖z.1 - z.2‖ ^ 2 ∂(F n) ≤ 1) :
    IsTightMeasureSet (Set.range F) := by
  refine IsTightMeasureSet.prodMk ?_ ?_
  · refine (isTightMeasureSet_singleton (μ := multivariateGaussian (0 : V (Fin 2)) S)).subset ?_
    rintro _ ⟨μ, ⟨n, rfl⟩, rfl⟩; exact hfst n
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, fun _ _ ↦ le_top⟩
    let C : ℝ := 2 * S.trace + 2
    have hC_nn : 0 ≤ C := by linarith [hS.trace_nonneg]
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    let R : ℝ := Real.sqrt ((C + 1) / ε.toReal)
    have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (by linarith) hε_pos)
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩
    rintro μ ⟨ρ, ⟨n, rfl⟩, rfl⟩
    have hF1 : MemLp Prod.fst 2 (F n) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mp
        (by rw [← Measure.fst, hfst n]; exact IsGaussian.memLp_two_id)
    have hsub : MemLp (fun z : V (Fin 2) × V (Fin 2) ↦ z.1 - z.2) 2 (F n) :=
      (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr (hmem n)
    have hF2 : MemLp Prod.snd 2 (F n) := by
      have heq : (Prod.snd : V (Fin 2) × V (Fin 2) → V (Fin 2)) = fun z ↦ z.1 - (z.1 - z.2) :=
        funext fun _ ↦ by simp
      rw [heq]; exact hF1.sub hsub
    have h1_int : Integrable (fun z : V (Fin 2) × V (Fin 2) ↦ ‖z.1‖ ^ 2) (F n) :=
      hF1.norm.integrable_sq
    have h2_int : Integrable (fun z : V (Fin 2) × V (Fin 2) ↦ ‖z.2‖ ^ 2) (F n) :=
      hF2.norm.integrable_sq
    have h1_val : ∫ z : V (Fin 2) × V (Fin 2), ‖z.1‖ ^ 2 ∂(F n) = S.trace := by
      rw [← integral_map (f := fun x : V (Fin 2) ↦ ‖x‖ ^ 2)
        measurable_fst.aemeasurable (by fun_prop)]
      change ∫ x, ‖x‖ ^ 2 ∂((F n).fst) = S.trace
      rw [hfst n, integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq IsGaussian.memLp_two_id,
        covMatrix_multivariateGaussian 0 hS, integral_id_multivariateGaussian, norm_zero,
        zero_pow two_ne_zero, add_zero]
    have hpt : ∀ z : V (Fin 2) × V (Fin 2), ‖z.2‖ ^ 2 ≤ 2 * ‖z.1‖ ^ 2 + 2 * ‖z.1 - z.2‖ ^ 2 :=
      fun z ↦ by
        have htri : ‖z.2‖ ≤ ‖z.1‖ + ‖z.1 - z.2‖ := by
          simpa only [sub_sub_cancel] using norm_sub_le z.1 (z.1 - z.2)
        have hsq := pow_le_pow_left₀ (norm_nonneg z.2) htri 2
        nlinarith [sq_nonneg (‖z.1‖ - ‖z.1 - z.2‖)]
    have h2_le : ∫ x, ‖x‖ ^ 2 ∂((F n).snd) ≤ C := by
      rw [Measure.snd, integral_map measurable_snd.aemeasurable (by fun_prop)]
      have hadd_int : Integrable (fun z : V (Fin 2) × V (Fin 2) ↦
          2 * ‖z.1‖ ^ 2 + 2 * ‖z.1 - z.2‖ ^ 2) (F n) :=
        (h1_int.const_mul 2).add ((hmem n).const_mul 2)
      have hint_mono := integral_mono h2_int hadd_int hpt
      rw [integral_add (h1_int.const_mul 2) ((hmem n).const_mul 2), integral_const_mul,
        integral_const_mul, h1_val] at hint_mono
      linarith [hdist n]
    have hsnd_mem : MemLp id 2 ((F n).snd) :=
      (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hF2
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      hsnd_mem.norm.integrable_sq (R ^ 2)
    have hsub_set : (Metric.closedBall (0 : V (Fin 2)) R)ᶜ ⊆ {x : V (Fin 2) | R ^ 2 ≤ ‖x‖ ^ 2} :=
      fun x hx ↦ by
        rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hx
        exact pow_le_pow_left₀ hR_pos.le hx.le 2
    have hmeas_le : (F n).snd (Metric.closedBall 0 R)ᶜ ≤
        ENNReal.ofReal ((F n).snd.real {x : V (Fin 2) | R ^ 2 ≤ ‖x‖ ^ 2}) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (measureReal_mono hsub_set)
    have hreal_le : (F n).snd.real {x : V (Fin 2) | R ^ 2 ≤ ‖x‖ ^ 2} ≤ ε.toReal := by
      have hR2 : R ^ 2 = (C + 1) / ε.toReal := Real.sq_sqrt (div_nonneg (by linarith) hε_pos.le)
      have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
      have h1 : (F n).snd.real {x | R ^ 2 ≤ ‖x‖ ^ 2} ≤ C / R ^ 2 :=
        (le_div_iff₀' hR2_pos).mpr (hmarkov.trans h2_le)
      calc (F n).snd.real {x | R ^ 2 ≤ ‖x‖ ^ 2}
          ≤ C / R ^ 2 := h1
        _ = (C / (C + 1)) * ε.toReal := by rw [hR2]; field_simp
        _ ≤ 1 * ε.toReal := by
            gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
        _ = ε.toReal := one_mul _
    exact hmeas_le.trans
      ((ENNReal.ofReal_le_ofReal hreal_le).trans (ENNReal.ofReal_toReal hε_top).le)

/-- Weak continuity of the backward-channel reference law $\mu \mapsto \nu_\mu$. -/
theorem tendsto_nuLaw_of_tendsto_snd
    {μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    {μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))} (h : Tendsto μs atTop (𝓝 μ)) :
    Tendsto (fun k ↦ (nuLaw (μs k : Measure _)).toProbabilityMeasure) atTop
      (𝓝 (nuLaw (μ : Measure _)).toProbabilityMeasure) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  let E_law : Measure (V (Fin 2)) := multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)
  let g : V (Fin 2) → ℝ := fun xhat ↦ ∫ e, f (xhat + e, xhat) ∂E_law
  have hg_cont : Continuous g := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ ↦ ‖f‖)
      (fun xhat ↦ (f.continuous.comp (continuous_const.add continuous_id |>.prodMk
        continuous_const)).aestronglyMeasurable)
      (fun xhat ↦ .of_forall fun e ↦ f.norm_coe_le_norm _) (integrable_const _)
      (.of_forall fun e ↦ f.continuous.comp ((continuous_id.add continuous_const).prodMk
        continuous_id))
  have hg_bnd : ∀ xhat : V (Fin 2), ‖g xhat‖ ≤ ‖f‖ := fun xhat ↦ by
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := E_law) (.of_forall fun e ↦ f.norm_coe_le_norm _)
  let g_bcf : BoundedContinuousFunction (V (Fin 2)) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont ‖f‖ hg_bnd
  have hint_eq : ∀ m : ProbabilityMeasure (V (Fin 2)),
      ∫ z, f z ∂(nuLaw (m : Measure _)) = ∫ xhat, g_bcf xhat ∂(m : Measure _) := fun m ↦ by
    rw [nuLaw_def, integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
    have hint_prod : Integrable (fun p : V (Fin 2) × V (Fin 2) ↦ f (p.1 + p.2, p.1))
        ((m : Measure _).prod E_law) :=
      Integrable.of_bound ((f.continuous.comp ((continuous_fst.add continuous_snd).prodMk
        continuous_fst)).aestronglyMeasurable) ‖f‖ (.of_forall fun p ↦ f.norm_coe_le_norm _)
    rw [integral_prod _ hint_prod]
    rfl
  simpa only [Measure.coe_toProbabilityMeasure, hint_eq] using
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) g_bcf

private lemma posSemidef_fromBlocks_diag_fin2 {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (Matrix.fromBlocks S₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 S₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.IsHermitian]
    ext (i | i) (j | j)
    · simpa [Matrix.conjTranspose_apply] using hS₁.isHermitian.apply i j
    · simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply]
    · simpa [Matrix.conjTranspose_apply] using hS₂.isHermitian.apply i j
  · have h1 : 0 ≤ star (x ∘ Sum.inl) ⬝ᵥ S₁ *ᵥ (x ∘ Sum.inl) :=
      hS₁.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
    have h2 : 0 ≤ star (x ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (x ∘ Sum.inr) :=
      hS₂.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    have heq : star x ⬝ᵥ Matrix.fromBlocks S₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 S₂ *ᵥ x =
        star (x ∘ Sum.inl) ⬝ᵥ S₁ *ᵥ (x ∘ Sum.inl) +
          star (x ∘ Sum.inr) ⬝ᵥ S₂ *ᵥ (x ∘ Sum.inr) := by
      simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]
    linarith

private lemma prod_multivariateGaussian_eq_map_sumEquivProd
    {S₁ S₂ : Matrix (Fin 2) (Fin 2) ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    (multivariateGaussian (0 : V (Fin 2)) S₁).prod (multivariateGaussian 0 S₂) =
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)).map EuclideanSpace.sumEquivProd := by
  have hblk : (Matrix.fromBlocks S₁ (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 S₂).PosSemidef :=
    posSemidef_fromBlocks_diag_fin2 hS₁ hS₂
  have hind : IndepFun (fun x : V (Fin 2 ⊕ Fin 2) ↦ (EuclideanSpace.sumEquivProd x).1)
      (fun x : V (Fin 2 ⊕ Fin 2) ↦ (EuclideanSpace.sumEquivProd x).2)
      (multivariateGaussian 0 (Matrix.fromBlocks S₁ 0 0 S₂)) := by
    rw [TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff _ hblk]; ext i j; rfl
  have hfst : (multivariateGaussian (0 : V (Fin 2 ⊕ Fin 2)) (Matrix.fromBlocks S₁ 0 0 S₂)).map
      (fun x ↦ (EuclideanSpace.sumEquivProd x).1) = multivariateGaussian 0 S₁ := by
    change (multivariateGaussian 0 _).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hblk Sum.inl]; rfl
  have hsnd : (multivariateGaussian (0 : V (Fin 2 ⊕ Fin 2)) (Matrix.fromBlocks S₁ 0 0 S₂)).map
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) = multivariateGaussian 0 S₂ := by
    change (multivariateGaussian 0 _).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hblk Sum.inr]; rfl
  rw [← hfst, ← hsnd, ← (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hind]

/-- If a coupling $\rho$ with Gaussian first marginal $\mathcal{N}(0, S)$ satisfies
$D_{\mathrm{KL}}(\rho \| \nu_{\rho_2}) = 0$ and $S - \tfrac{1}{2} I_2 \succ 0$, then $\rho$
equals the optimal linear-Gaussian forward test channel. -/
theorem gaussian_limit_from_klDiv_zero {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    (hsub : (S - (2⁻¹ : ℝ) • 1).PosDef)
    {ρ : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))} [IsProbabilityMeasure ρ]
    (hfst : ρ.fst = multivariateGaussian 0 S) (hkl : klDiv ρ (nuLaw ρ.snd) = 0) :
    ρ = additiveChannelJoint (1 - (2⁻¹ : ℝ) • S⁻¹) (multivariateGaussian 0 S)
      (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 - (2⁻¹ : ℝ) • S⁻¹))) := by
  have hρ_eq : ρ = nuLaw ρ.snd := klDiv_eq_zero_iff.mp hkl
  let E_law : Measure (V (Fin 2)) := multivariateGaussian 0 ((2⁻¹ : ℝ) • 1)
  have hhalf_psd : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hnu_fst : (nuLaw ρ.snd).fst = ρ.snd ∗ E_law := by
    rw [nuLaw_def, Measure.fst, Measure.map_map measurable_fst (by fun_prop)]; rfl
  have hconv : multivariateGaussian 0 S = ρ.snd ∗ E_law := by
    calc multivariateGaussian 0 S = ρ.fst := hfst.symm
      _ = (nuLaw ρ.snd).fst := congrArg Measure.fst hρ_eq
      _ = ρ.snd ∗ E_law := hnu_fst
  have hsnd_eq : ρ.snd = multivariateGaussian 0 (S - (2⁻¹ : ℝ) • 1) := by
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hcf := congrFun (congrArg charFun hconv) t
    rw [charFun_conv, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian hhalf_psd] at hcf
    rw [charFun_multivariateGaussian hsub.posSemidef]
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub] at hcf ⊢
    have hne : Complex.exp
        (-(((t ⬝ᵥ ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ t : ℝ) : ℂ) / 2)) ≠ 0 :=
      Complex.exp_ne_zero _
    apply mul_right_cancel₀ hne
    rw [← hcf, ← Complex.exp_add]
    congr 1
    have hdot : t ⬝ᵥ (S - (2⁻¹ : ℝ) • 1) *ᵥ t + t ⬝ᵥ ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        *ᵥ t = t ⬝ᵥ S *ᵥ t := by
      rw [Matrix.sub_mulVec, dotProduct_sub, sub_add_cancel]
    push_cast [← hdot]
    ring
  let S_hat := S - (2⁻¹ : ℝ) • 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - (2⁻¹ : ℝ) • S⁻¹
  let SZ : Matrix (Fin 2) (Fin 2) ℝ := (2⁻¹ : ℝ) • A
  have hSinv_t : (S⁻¹)ᵀ = S⁻¹ := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hA_t : Aᵀ = A := by
    simp only [A, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hSinv_t]
  have hS_mul_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hS_inv_mul : S⁻¹ * S = 1 :=
    Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hAS : A * S = S_hat := by
    simp only [A, S_hat, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, hS_inv_mul]
  have hSA : S * Aᵀ = S_hat := by
    rw [hA_t]; simp only [A, S_hat, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hS_mul_inv]
  have hASA : A * S * Aᵀ + SZ = S_hat := by
    rw [hAS, hA_t]
    calc (S - (2⁻¹ : ℝ) • 1) * A + (2⁻¹ : ℝ) • A
        = S * A - (2⁻¹ : ℝ) • (1 * A) + (2⁻¹ : ℝ) • A := by rw [Matrix.sub_mul, Matrix.smul_mul]
      _ = S * A := by rw [Matrix.one_mul, sub_add_cancel]
      _ = S_hat := by rw [← hA_t, hSA]
  have hSZ_eq : SZ = A * ((2⁻¹ : ℝ) • 1) * Aᵀ +
      ((2⁻¹ : ℝ) • S⁻¹) * S_hat * ((2⁻¹ : ℝ) • S⁻¹)ᵀ := by
    have hSinv_hat : S⁻¹ * S_hat = A := by
      simp only [S_hat, A, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, hS_inv_mul]
    rw [hA_t, Matrix.transpose_smul, hSinv_t, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.smul_mul, hSinv_hat]
    calc (2⁻¹ : ℝ) • A
        = (2⁻¹ : ℝ) • (A * (A + (2⁻¹ : ℝ) • S⁻¹)) := by
          rw [show A + (2⁻¹ : ℝ) • S⁻¹ = 1 by dsimp [A]; abel, Matrix.mul_one]
      _ = (2⁻¹ : ℝ) • (A * A) + (2⁻¹ : ℝ) • A * ((2⁻¹ : ℝ) • S⁻¹) := by
          rw [Matrix.mul_add, smul_add, smul_mul_assoc]
  have hSZ_psd : SZ.PosSemidef := by
    rw [hSZ_eq]
    have h1 : (A * ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * Aᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hhalf_psd.mul_mul_conjTranspose_same A
    have h2 : (((2⁻¹ : ℝ) • S⁻¹) * S_hat * ((2⁻¹ : ℝ) • S⁻¹)ᵀ).PosSemidef := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hsub.posSemidef.mul_mul_conjTranspose_same ((2⁻¹ : ℝ) • S⁻¹)
    exact h1.add h2
  let L₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 1 1 0
  let M₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks S_hat 0 0 ((2⁻¹ : ℝ) • 1)
  let L₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks 1 0 A 1
  let M₂ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := Matrix.fromBlocks S 0 0 SZ
  have hM₁ : M₁.PosSemidef := posSemidef_fromBlocks_diag_fin2 hsub.posSemidef hhalf_psd
  have hM₂ : M₂.PosSemidef := posSemidef_fromBlocks_diag_fin2 hS.posSemidef hSZ_psd
  have hcov_eq : L₁ * M₁ * L₁ᵀ = L₂ * M₂ * L₂ᵀ := by
    simp only [L₁, M₁, L₂, M₂, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply,
      Matrix.transpose_one, Matrix.transpose_zero, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · simp [S_hat]
    · exact hSA.symm
    · exact hAS.symm
    · exact hASA.symm
  have hmap₁ : (fun p : V (Fin 2) × V (Fin 2) ↦ (p.1 + p.2, p.1)) ∘
      EuclideanSpace.sumEquivProd = EuclideanSpace.sumEquivProd ∘ L₁.toEuclideanLin := by
    ext x i <;> fin_cases i <;>
      simp [L₁, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, EuclideanSpace.sumEquivProd]
  have hmap₂ : (fun p : V (Fin 2) × V (Fin 2) ↦ (p.1, A.toEuclideanLin p.1 + p.2)) ∘
      EuclideanSpace.sumEquivProd = EuclideanSpace.sumEquivProd ∘ L₂.toEuclideanLin := by
    ext x i <;> fin_cases i <;>
      simp [L₂, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, EuclideanSpace.sumEquivProd]
  rw [hρ_eq, hsnd_eq, nuLaw_def, additiveChannelJoint_def,
    prod_multivariateGaussian_eq_map_sumEquivProd hsub.posSemidef hhalf_psd,
    prod_multivariateGaussian_eq_map_sumEquivProd hS.posSemidef hSZ_psd,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), hmap₁, hmap₂,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  have haff₁ := TauCeti.Probability.map_affine_multivariateGaussian (0 : V (Fin 2 ⊕ Fin 2))
    hM₁ L₁ 0
  have haff₂ := TauCeti.Probability.map_affine_multivariateGaussian (0 : V (Fin 2 ⊕ Fin 2))
    hM₂ L₂ 0
  simp only [map_zero, add_zero] at haff₁ haff₂
  rw [haff₁, haff₂, hcov_eq]

end Papers.arxiv_2405_06528

end
