module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v2, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2411_03145.FourierDensityL1

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# `L²` Inverse Fourier Density Theorems, Compact-Support Criterion, and Signed Counterexample

Formalizes Section 4 (`\label{thm:fourierDensityL2}`, ll. 1002–1030, and
`\label{cor:densityL2Compact}`, ll. 1033–1071) of Philipp J. di Dio, *"Absolutely Continuous
Representing Measures of Moment Sequences with an Emphasis on the Regularity of the Densities"*
(`arXiv:2411.03145v2`), proved under standard Lean axioms.

## Main declarations

* `fourierMomentDensityL2`, `fourierMomentDensityL2_def`, `coeFn_fourierMomentDensityL2`,
  `fourierMomentDensityL2_ae_eq_fourierMomentDensity`,
  `fourier_eq_mvCharSeriesReal_of_fourierMomentDensityL2_ae_eq`.
* `fourierDensityL2_signed_counterexample`, `fourierDensityL2_complex_represents`,
  `fourierDensityL2_determinate_of_nonneg`.
* `isEntireMvCharSeries_of_representsMvMoments_compact`, `g_eq_fourierMomentDensityL2`,
  `fourierMomentDensityL2_ae_eq_of_representsMvMoments`, `densityL2Compact_tfae`.

## Source correspondence (`main.tex`)

Theorem 4.6 (`\label{thm:fourierDensityL2}`, ll. 1010–1030) and Corollary 4.7
(`\label{cor:densityL2Compact}`, ll. 1041–1071).

## Formalization notes

* Theorem 4.6(i) (ll. 1010–1021): entireness and `f ∈ L²(ℝⁿ, ℂ)` (even with `f ∈ L¹` and real
  `s`) do not guarantee `g = (2π)^{-n/2} f̌` represents `s`
  (`fourierDensityL2_signed_counterexample`); Theorem 4.6(ii) (`g ≥ 0` a.e.), the repaired complex
  statement (`x^α g ∈ L¹`), and Corollary 4.7 (`densityL2Compact_tfae`) hold.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff FourierTransform Real InnerProductSpace

private lemma finrank_euclideanSpace_fin (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp [finrank_euclideanSpace]

/-! ### `L²` Inverse Fourier Moment Density -/

/-- `L²` inverse Fourier moment density `g = (2π)^{-n/2} • bochnerPlancherelEquiv (mvCharSeriesReal
s)` in `Lp ℂ 2 volume` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def fourierMomentDensityL2 {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hf : MemLp (mvCharSeriesReal s) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
    Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp (mvCharSeriesReal s))

/-- Definitional unfolding of `Papers.arxiv_2411_03145.fourierMomentDensityL2`. -/
theorem fourierMomentDensityL2_def {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hf : MemLp (mvCharSeriesReal s) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    fourierMomentDensityL2 hf = ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp (mvCharSeriesReal s)) := by
  rfl

/-- Almost-everywhere evaluation formula for `fourierMomentDensityL2`. -/
theorem coeFn_fourierMomentDensityL2 {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hf : MemLp (mvCharSeriesReal s) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x ↦
      ((2 * Real.pi) ^ (-(n : ℝ) / 2) : ℝ) •
        (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
          (hf.toLp (mvCharSeriesReal s))) x := by
  rw [fourierMomentDensityL2_def]; exact Lp.coeFn_smul _ _

/-- Compatibility on `L¹ ∩ L²`: when `mvCharSeriesReal s` is both `Integrable` and `MemLp 2`,
`fourierMomentDensityL2 hf` agrees almost everywhere with `fourierMomentDensity s`. -/
theorem fourierMomentDensityL2_ae_eq_fourierMomentDensity {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hf_int : Integrable (mvCharSeriesReal s) (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hf : MemLp (mvCharSeriesReal s) 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      fourierMomentDensity s := by
  filter_upwards [coeFn_fourierMomentDensityL2 hf,
    hf_int.coeFn_bochnerPlancherelEquiv_toLp hf] with x hx1 hx2
  rw [hx1, hx2, fourierMomentDensity_eq_smul_bochnerFourier]

private lemma integral_cexp_inner_smul {n : ℕ} (c : ℝ) (g : EuclideanSpace ℝ (Fin n) → ℂ)
    (w : EuclideanSpace ℝ (Fin n)) :
    (∫ x : EuclideanSpace ℝ (Fin n),
        Complex.exp ((inner ℝ x w : ℂ) * Complex.I) • (c • g x)) =
      c • ∫ x, Complex.exp ((inner ℝ x w : ℂ) * Complex.I) * g x := by
  rw [← integral_smul]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [Complex.real_smul, smul_eq_mul, Complex.real_smul]; ring

/-- If `mvCharSeriesReal s` is entire and `L²`, and a representative `g` of `fourierMomentDensityL2`
is `L¹`-integrable, then the Fourier integral of `g` equals `mvCharSeriesReal s` everywhere. -/
theorem fourier_eq_mvCharSeriesReal_of_fourierMomentDensityL2_ae_eq {n : ℕ}
    {s : (Fin n → ℕ) → ℂ} (hs : IsEntireMvCharSeries s)
    (hf : MemLp (mvCharSeriesReal s) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg_ae : (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] g)
    (hg_int : Integrable g (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (z : EuclideanSpace ℝ (Fin n)) :
    (∫ x : EuclideanSpace ℝ (Fin n), Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * g x) =
      mvCharSeriesReal s z := by
  let c : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2); let G := fun x : EuclideanSpace ℝ (Fin n) ↦ c • g x
  have hc_inv : (2 * Real.pi) ^ (-(n : ℝ) / 2) * c = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
  have hG_int : Integrable G volume := hg_int.smul c
  have hG_l2 : MemLp G 2 volume := ((Lp.memLp (fourierMomentDensityL2 hf)).ae_eq hg_ae).const_smul c
  have hG_lp : hG_l2.toLp G =
      Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (hf.toLp (mvCharSeriesReal s)) := by
    refine Lp.ext_iff.mpr ?_
    filter_upwards [hG_l2.coeFn_toLp, coeFn_fourierMomentDensityL2 hf, hg_ae] with x hx1 hx2 hx3
    rw [hx1]; dsimp only [G]; rw [← hx3, hx2, smul_smul, mul_comm c, hc_inv, one_smul]
  have hae : (fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ x, Complex.exp ((inner ℝ x w : ℂ) * Complex.I) * g x) =ᵐ[volume] mvCharSeriesReal s := by
    have h1 := hG_int.coeFn_bochnerPlancherelEquiv_symm_toLp hG_l2
    rw [hG_lp, LinearIsometryEquiv.symm_apply_apply] at h1
    filter_upwards [hf.coeFn_toLp, h1] with w hw1 hw2
    rw [← hw1, hw2, bochnerFourierInv_apply, finrank_euclideanSpace_fin,
      integral_cexp_inner_smul c g w, smul_smul, hc_inv, one_smul]
  have hcont_lhs : Continuous fun w : EuclideanSpace ℝ (Fin n) ↦
      ∫ x, Complex.exp ((inner ℝ x w : ℂ) * Complex.I) * g x :=
    MeasureTheory.continuous_of_dominated
      (fun w ↦ (integrable_cexp_inner_mul hg_int 1 w).1.congr (.of_forall fun _ ↦ by simp))
      (fun w ↦ .of_forall fun x ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
      hg_int.norm (.of_forall fun x ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
          continuous_const)).mul continuous_const)
  exact congrFun (Measure.eq_of_ae_eq hae hcont_lhs (continuous_mvCharSeriesReal hs)) z

/-! ### `L²` Inverse Fourier Density Theorems and Signed Counterexample -/

private lemma integrable_sq_re_fin_one {g : EuclideanSpace ℝ (Fin 1) → ℂ}
    (hg2 : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ 2 * g x) volume) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2 * (g x).re) volume :=
  (Complex.reCLM.integrable_comp hg2).congr (.of_forall fun x ↦ by
    dsimp only; rw [← Complex.ofReal_pow, Complex.reCLM_apply, Complex.re_ofReal_mul])

/-- **Signed `L²` Moment Counterexample**: `mvCharSeriesReal (ofRealSeq sincSqQuadSeq)` is
entire and in `L¹(ℝ) ∩ L²(ℝ)`, yet neither any `L¹` complex density `g` with `x₀² g ∈ L¹`
represents `f`, nor does `fourierMomentDensityL2 hf` have integrable zeroth/second moments. -/
theorem fourierDensityL2_signed_counterexample :
    IsEntireMvCharSeries (ofRealSeq sincSqQuadSeq) ∧
      Integrable (mvCharSeriesReal (ofRealSeq sincSqQuadSeq)) volume ∧
      ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq sincSqQuadSeq)) 2 volume,
        (¬ ∃ g : EuclideanSpace ℝ (Fin 1) → ℂ,
          Integrable g volume ∧
          Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 : ℂ) ^ 2 * g x) volume ∧
          ∀ z : EuclideanSpace ℝ (Fin 1),
            (∫ x, Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * g x) =
              mvCharSeriesReal (ofRealSeq sincSqQuadSeq) z) ∧
        ¬ (Integrable (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin 1) → ℂ) volume ∧
          Integrable (fun x ↦ (x 0 : ℂ) ^ 2 * (fourierMomentDensityL2 hf) x) volume) := by
  obtain ⟨hs, _, hf_int, hf_l2, hno_real⟩ := fourierDensity_signed_moment_counterexample
  refine ⟨hs, hf_int, hf_l2, ?_, ?_⟩
  · rintro ⟨g, hg0, hg2, hfour⟩
    refine hno_real ⟨fun x ↦ (g x).re, Complex.reCLM.integrable_comp hg0,
      integrable_sq_re_fin_one hg2, fun z ↦ ?_⟩
    have hint (w : EuclideanSpace ℝ (Fin 1)) : Integrable (fun x ↦
        Complex.exp ((inner ℝ x w : ℂ) * Complex.I) * g x) volume := by
      simpa using integrable_cexp_inner_mul hg0 1 w
    have hconj := congrArg star (hfour (-z))
    rw [star_mvCharSeriesReal_ofRealSeq hs (-z), neg_neg] at hconj
    have hconj_int : star (∫ x, Complex.exp ((inner ℝ x (-z) : ℂ) * Complex.I) * g x) =
        ∫ x, Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * star (g x) := by
      rw [show star (∫ x, Complex.exp ((inner ℝ x (-z) : ℂ) * Complex.I) * g x) =
          (Complex.conjCLE : ℂ →L[ℝ] ℂ) _ from rfl,
        ← ContinuousLinearMap.integral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ) (hint (-z))]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change star (Complex.exp ((inner ℝ x (-z) : ℂ) * Complex.I) * g x) = _
      rw [star_mul', Complex.star_def, ← Complex.exp_conj]; congr 1
      rw [inner_neg_right, Complex.ofReal_neg, neg_mul, map_neg, map_mul, Complex.conj_ofReal,
        Complex.conj_I, mul_neg, neg_neg]
    have hhalf := congrArg (· / 2) (congrArg₂ (· + ·) (hfour z) hconj)
    have hint_conj : Integrable (fun x ↦ Complex.exp ((inner ℝ x z : ℂ) * Complex.I) *
        star (g x)) volume := by
      simpa using integrable_cexp_inner_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hg0) 1 z
    rw [hconj_int, ← integral_add (hint z) hint_conj, add_self_div_two, ← integral_div] at hhalf
    refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hhalf
    dsimp only; rw [← mul_add, mul_div_assoc]; congr 1; apply Complex.ext <;> simp
  · rintro ⟨hg0, hg2⟩
    refine hno_real ⟨fun x ↦ (fourierMomentDensityL2 hf_l2 x).re,
      Complex.reCLM.integrable_comp hg0, integrable_sq_re_fin_one hg2, fun z ↦ ?_⟩
    have hae_real : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        ((fourierMomentDensityL2 hf_l2 x).re : ℂ)) =ᵐ[volume]
          ⇑(fourierMomentDensityL2 hf_l2) :=
      (fourierMomentDensityL2_ae_eq_fourierMomentDensity hf_int hf_l2).mono fun x hx ↦ by
        dsimp only; rw [hx, fourierMomentDensity_ofRealSeq_eq_re hs x, Complex.ofReal_re]
    rw [integral_congr_ae (hae_real.mono fun x hx ↦
      congrArg (Complex.exp ((inner ℝ x z : ℂ) * Complex.I) * ·) hx)]
    exact fourier_eq_mvCharSeriesReal_of_fourierMomentDensityL2_ae_eq hs hf_l2 .rfl hg0 z

/-- **Sharp Complex `L²` Representation**: if `mvCharSeriesReal s` is entire and `L²`, and a
representative `g` of `fourierMomentDensityL2 hf` has integrable moments of all orders, then `g` is
a complex representing measure density for `s`. -/
theorem fourierDensityL2_complex_represents {n : ℕ} {s : (Fin n → ℕ) → ℂ}
    (hs : IsEntireMvCharSeries s)
    (hf : MemLp (mvCharSeriesReal s) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg_ae : (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] g)
    (hg_mom : ∀ α : Fin n → ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (∏ j, (x j : ℂ) ^ α j) * g x) volume) (α : Fin n → ℕ) :
    s α = ∫ x : EuclideanSpace ℝ (Fin n), (∏ j, (x j : ℂ) ^ α j) * g x :=
  (integral_monomial_mul_eq_of_fourier_eq_mvCharSeriesReal hs hg_mom
    (fourier_eq_mvCharSeriesReal_of_fourierMomentDensityL2_ae_eq hs hf hg_ae
      (by simpa using hg_mom 0)) α).symm

/-! #### Gaussian Approximate Identity in `L²` -/

private noncomputable def gaussPdf (n : ℕ) (c : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (c / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-(c / 2) * ‖z‖ ^ 2)

private lemma integrable_rexp_neg_mul_sq_norm {n : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖z‖ ^ 2)) volume := by
  refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin n))
    (by simpa using hb : 0 < (b : ℂ).re) 0 0).norm.congr (.of_forall fun z ↦ ?_)
  dsimp only
  rw [show -(b : ℂ) * (‖z‖ : ℂ) ^ 2 + 0 * (inner ℝ (0 : EuclideanSpace ℝ (Fin n)) z : ℂ) =
    ((-b * ‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]

private lemma memLp_two_rexp_neg_mul_sq_norm {n : ℕ} {b : ℝ} (hb : 0 < b) :
    MemLp (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-b * ‖z‖ ^ 2)) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
  refine (integrable_rexp_neg_mul_sq_norm (n := n) (b := 2 * b) (by positivity)).congr
    (.of_forall fun z ↦ ?_)
  dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]; congr 1; ring

private lemma integrable_gaussPdf {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (gaussPdf n c) volume :=
  (integrable_rexp_neg_mul_sq_norm (n := n) (b := c / 2) (by positivity)).const_mul _

private lemma memLp_two_gaussPdf {n : ℕ} {c : ℝ} (hc : 0 < c) : MemLp (gaussPdf n c) 2 volume :=
  (memLp_two_rexp_neg_mul_sq_norm (half_pos hc)).const_mul _

private lemma integral_gaussPdf_eq_one {n : ℕ} {c : ℝ} (hc : 0 < c) :
    ∫ z : EuclideanSpace ℝ (Fin n), gaussPdf n c z = 1 := by
  dsimp [gaussPdf]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
    finrank_euclideanSpace_fin, show Real.pi / (c / 2) = 2 * Real.pi / c by ring,
    ← Real.mul_rpow (by positivity) (by positivity),
    show c / (2 * Real.pi) * (2 * Real.pi / c) = 1 by field_simp [hc.ne', Real.pi_ne_zero],
    Real.one_rpow]

private lemma bochnerFourier_gaussPdf {n : ℕ} {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin n)) :
    bochnerFourier (fun z : EuclideanSpace ℝ (Fin n) ↦ (gaussPdf n c z : ℂ)) x =
      (((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(2 * c)⁻¹ * ‖x‖ ^ 2) : ℝ) : ℂ) := by
  rw [bochnerFourier_eq_smul_fourier, finrank_euclideanSpace_fin]
  have hfour_c : 𝓕 (fun z : EuclideanSpace ℝ (Fin n) ↦ (gaussPdf n c z : ℂ))
      ((2 * Real.pi)⁻¹ • x) = (((c / (2 * Real.pi)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) *
        𝓕 (fun z : EuclideanSpace ℝ (Fin n) ↦
          Complex.exp (-((c / 2 : ℝ) : ℂ) * (‖z‖ : ℂ) ^ 2)) ((2 * Real.pi)⁻¹ • x) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [gaussPdf, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp]; push_cast; ring
  rw [hfour_c, fourier_gaussian_innerProductSpace (by simpa using half_pos hc),
    finrank_euclideanSpace_fin]
  have hexp_eq : -((Real.pi : ℂ) ^ 2) * (‖(2 * Real.pi)⁻¹ • x‖ : ℂ) ^ 2 / ((c / 2 : ℝ) : ℂ) =
      ((-(2 * c)⁻¹ * ‖x‖ ^ 2 : ℝ) : ℂ) := by
    norm_cast; rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    field_simp [hc.ne', Real.pi_ne_zero]
  have hpref : ((Real.pi : ℂ) / ((c / 2 : ℝ) : ℂ)) ^ ((n : ℂ) / 2) =
      (((2 * Real.pi / c) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / ((c / 2 : ℝ) : ℂ) = ((2 * Real.pi / c : ℝ) : ℂ) by
        push_cast; field_simp [hc.ne'],
      show (n : ℂ) / 2 = (((n : ℝ) / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cpow (by positivity)]
  rw [hexp_eq, hpref, ← Complex.ofReal_exp]; simp only [Complex.real_smul]; norm_cast
  rw [← mul_assoc ((c / (2 * Real.pi)) ^ ((n : ℝ) / 2)),
    ← Real.mul_rpow (by positivity) (by positivity),
    show c / (2 * Real.pi) * (2 * Real.pi / c) = 1 by field_simp [hc.ne', Real.pi_ne_zero],
    Real.one_rpow, one_mul]

private lemma tendsto_integral_mul_gaussPdf_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ_l2 : MemLp φ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hφ_cont : ContinuousAt φ 0) :
    Tendsto (fun k : ℕ ↦ ∫ z : EuclideanSpace ℝ (Fin n), φ z * gaussPdf n (k + 1 : ℝ) z)
      atTop (𝓝 (φ 0)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 δ
  have hB_meas : MeasurableSet B := measurableSet_ball
  let g₀ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ Real.exp (-(1 / 2 : ℝ) * ‖z‖ ^ 2)
  have hmaj_int : Integrable (fun z ↦ (‖φ z‖ + |φ 0|) * g₀ z) volume :=
    ((hφ_l2.norm.integrable_mul (memLp_two_rexp_neg_mul_sq_norm (b := 1 / 2) (by positivity))).add
      ((integrable_rexp_neg_mul_sq_norm (b := 1 / 2) (by positivity)).const_mul |φ 0|)).congr
      (.of_forall fun z ↦ by simp only [Pi.add_apply, Pi.mul_apply]; ring)
  let M : ℝ := ∫ z : EuclideanSpace ℝ (Fin n), (‖φ z‖ + |φ 0|) * g₀ z
  have hC_lim : Tendsto (fun k : ℕ ↦ (((k + 1 : ℝ) / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
      Real.exp (-((k : ℝ) / 2) * δ ^ 2)) * M) atTop (𝓝 0) := by
    have h0 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((n : ℝ) / 2) (δ ^ 2 / 2)
      (by positivity)).comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
        (tendsto_const_nhds (x := (1 : ℝ))))
    refine (((h0.const_mul ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (δ ^ 2 / 2))).congr
      fun k ↦ ?_).mul_const M).trans (by simp)
    dsimp only [Function.comp_apply]
    have h1 : ((k + 1 : ℝ) / (2 * Real.pi)) ^ ((n : ℝ) / 2) =
        (2 * Real.pi) ^ (-(n : ℝ) / 2) * (k + 1 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
        ← Real.rpow_neg (by positivity), ← neg_div, mul_comm]
    have h2 : Real.exp (δ ^ 2 / 2) * Real.exp (-(δ ^ 2 / 2) * (k + 1 : ℝ)) =
        Real.exp (-((k : ℝ) / 2) * δ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    rw [h1]
    linear_combination (2 * Real.pi) ^ (-(n : ℝ) / 2) * (k + 1 : ℝ) ^ ((n : ℝ) / 2) * h2
  obtain ⟨N, hN⟩ := (hC_lim.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
  refine ⟨N, fun k hk ↦ ?_⟩
  let c : ℝ := (k + 1 : ℝ); have hc : 0 < c := by positivity
  have hp_l2 := memLp_two_gaussPdf (n := n) hc; have hp_int := integrable_gaussPdf (n := n) hc
  have hp_nonneg (z : EuclideanSpace ℝ (Fin n)) : 0 ≤ gaussPdf n c z :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  have hdiff_int : Integrable (fun z ↦ |φ z - φ 0| * gaussPdf n c z) volume :=
    ((hφ_l2.integrable_mul hp_l2).sub (hp_int.const_mul (φ 0))).norm.congr (.of_forall fun z ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply]
      rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg z)])
  have hdist_le : dist (∫ z, φ z * gaussPdf n c z) (φ 0) ≤
      ∫ z, |φ z - φ 0| * gaussPdf n c z := by
    have hsub : (∫ z, φ z * gaussPdf n c z) - φ 0 = ∫ z, (φ z - φ 0) * gaussPdf n c z := by
      have h0 : ∫ z, φ 0 * gaussPdf n c z = φ 0 := by
        rw [integral_const_mul, integral_gaussPdf_eq_one hc, mul_one]
      conv_lhs => rw [← h0]
      rw [← integral_sub (show Integrable (fun z ↦ φ z * gaussPdf n c z) volume from
          hφ_l2.integrable_mul hp_l2) (hp_int.const_mul (φ 0))]
      exact integral_congr_ae (.of_forall fun z ↦ by dsimp only; ring)
    rw [Real.dist_eq, hsub, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun z ↦ ?_))
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp_nonneg z)]
  have hball_le : (∫ z in B, |φ z - φ 0| * gaussPdf n c z) ≤ ε / 2 :=
    (setIntegral_mono_on hdiff_int.integrableOn (hp_int.const_mul _).integrableOn hB_meas
      fun z hz ↦ mul_le_mul_of_nonneg_right
        (le_of_lt (by simpa [B, Real.dist_eq] using hδ hz)) (hp_nonneg z)).trans
      ((setIntegral_le_integral (hp_int.const_mul _) (.of_forall fun z ↦
        mul_nonneg (by positivity) (hp_nonneg z))).trans_eq
        (by rw [integral_const_mul, integral_gaussPdf_eq_one hc, mul_one]))
  let Ck : ℝ := (c / (2 * Real.pi)) ^ ((n : ℝ) / 2) * Real.exp (-((k : ℝ) / 2) * δ ^ 2)
  have hcompl_le : (∫ z in Bᶜ, |φ z - φ 0| * gaussPdf n c z) < ε / 2 := by
    refine (setIntegral_mono_on hdiff_int.integrableOn (hmaj_int.const_mul Ck).integrableOn
      hB_meas.compl fun z hz ↦ ?_).trans_lt (((setIntegral_le_integral
        (hmaj_int.const_mul Ck) (.of_forall fun _ ↦ by positivity)).trans_eq
        (integral_const_mul Ck _)).trans_lt (hN k hk))
    have hnorm_ge : δ ≤ ‖z‖ := by simpa [B, Metric.mem_ball, dist_zero_right] using hz
    have hsq_ge : δ ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hδ_pos]
    have hexp : Real.exp (-(c / 2) * ‖z‖ ^ 2) ≤ Real.exp (-((k : ℝ) / 2) * δ ^ 2) * g₀ z := by
      dsimp only [g₀]; rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hc_eq : c = (k : ℝ) + 1 := rfl; nlinarith [hc_eq, Nat.cast_nonneg (α := ℝ) k]
    calc |φ z - φ 0| * gaussPdf n c z
        ≤ (‖φ z‖ + |φ 0|) * ((c / (2 * Real.pi)) ^ ((n : ℝ) / 2) *
            (Real.exp (-((k : ℝ) / 2) * δ ^ 2) * g₀ z)) := mul_le_mul
          ((abs_sub _ _).trans_eq (by rw [Real.norm_eq_abs]))
          (mul_le_mul_of_nonneg_left hexp (by positivity)) (hp_nonneg z) (by positivity)
      _ = Ck * ((‖φ z‖ + |φ 0|) * g₀ z) := by dsimp [Ck]; ring
  linarith [hdist_le, integral_add_compl hB_meas hdiff_int, hball_le, hcompl_le]

/-- **Unconditional Nonnegative `L²` Determinacy**: if `mvCharSeriesReal (ofRealSeq s)` is entire
and `L²`, and `fourierMomentDensityL2 hf` is nonnegative real a.e., then
`g(x) = max ((fourierMomentDensityL2 hf x).re) 0` is automatically `L¹`-integrable and
`volume.withDensity (ENNReal.ofReal ∘ g)` is the unique positive representing measure of the
determinate moment sequence `s`. -/
theorem fourierDensityL2_determinate_of_nonneg {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume)
    (hg_nonneg : ∀ᵐ x ∂volume,
      0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) :
    Integrable (fun x ↦ max ((fourierMomentDensityL2 hf x).re) 0) volume ∧
      RepresentsMvMoments (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (max ((fourierMomentDensityL2 hf x).re) 0)) s ∧
      IsDeterminateMvMomentSeq s := by
  let F : EuclideanSpace ℝ (Fin n) → ℂ := ⇑(fourierMomentDensityL2 hf)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ max (F x).re 0
  have hg_meas : Measurable g := (Complex.continuous_re.measurable.comp
    (Lp.stronglyMeasurable (fourierMomentDensityL2 hf)).measurable).max measurable_const
  have hg_nonneg_all (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ g x := le_max_right _ _
  have hg_ae_c : F =ᵐ[volume] fun x ↦ (g x : ℂ) :=
    hg_nonneg.mono fun x ⟨hre, him⟩ ↦ Complex.ext (by simp [g, F, max_eq_left hre]) him
  have hg_l2_r : MemLp g 2 volume :=
    (Complex.reCLM.comp_memLp' (Lp.memLp (fourierMomentDensityL2 hf))).ae_eq
      (hg_nonneg.mono fun _ h ↦ (max_eq_left h.1).symm)
  let r : ℝ := (2 * Real.pi) ^ (-(n : ℝ) / 2); have hr_pos : 0 < r := by positivity
  let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    g x * Real.exp (-(2 * (k + 1 : ℝ))⁻¹ * ‖x‖ ^ 2)
  have hgk_int (k : ℕ) : Integrable (gk k) volume :=
    hg_l2_r.integrable_mul (memLp_two_rexp_neg_mul_sq_norm (by positivity))
  have hparseval (k : ℕ) : ∫ x : EuclideanSpace ℝ (Fin n), gk k x =
      ∫ z : EuclideanSpace ℝ (Fin n),
        (mvCharSeriesReal (ofRealSeq s) z).re * gaussPdf n (k + 1 : ℝ) z := by
    let c : ℝ := (k + 1 : ℝ); have hc : 0 < c := by positivity
    let P : EuclideanSpace ℝ (Fin n) → ℂ := fun z ↦ (gaussPdf n c z : ℂ)
    have hP_int : Integrable P volume := Complex.ofRealCLM.integrable_comp (integrable_gaussPdf hc)
    have hP_l2 : MemLp P 2 volume := Complex.ofRealCLM.comp_memLp' (memLp_two_gaussPdf hc)
    have hae_fp : (fun z ↦ ⟪(hf.toLp (mvCharSeriesReal (ofRealSeq s))) z, (hP_l2.toLp P) z⟫_ℂ)
        =ᵐ[volume] fun z ↦ star (mvCharSeriesReal (ofRealSeq s) z) * P z := by
      filter_upwards [hf.coeFn_toLp, hP_l2.coeFn_toLp] with z hz1 hz2
      rw [hz1, hz2, RCLike.inner_apply, mul_comm (P z)]; rfl
    have hLHS : ⟪fourierMomentDensityL2 hf, Lp.bochnerPlancherelEquiv _ ℂ (hP_l2.toLp P)⟫_ℂ =
        (r : ℂ) * ∫ x : EuclideanSpace ℝ (Fin n), ((gk k x : ℝ) : ℂ) := by
      rw [L2.inner_def, ← integral_const_mul]; refine integral_congr_ae ?_
      filter_upwards [hg_ae_c, hP_int.coeFn_bochnerPlancherelEquiv_toLp hP_l2] with x hx1 hx2
      dsimp only [F] at hx1
      rw [hx1, hx2, bochnerFourier_gaussPdf hc, RCLike.inner_apply, Complex.conj_ofReal]
      dsimp only [gk, c, r]; push_cast; ring
    have hRHS : ⟪fourierMomentDensityL2 hf, Lp.bochnerPlancherelEquiv _ ℂ (hP_l2.toLp P)⟫_ℂ =
        (r : ℂ) * ∫ z : EuclideanSpace ℝ (Fin n),
          star (mvCharSeriesReal (ofRealSeq s) z) * P z := by
      rw [fourierMomentDensityL2_def,
        show (r : ℝ) • Lp.bochnerPlancherelEquiv _ ℂ (hf.toLp _) =
          (r : ℂ) • Lp.bochnerPlancherelEquiv _ ℂ (hf.toLp _) by rfl,
        inner_smul_left, Complex.conj_ofReal, Lp.inner_bochnerPlancherelEquiv, L2.inner_def]
      exact congrArg ((r : ℂ) * ·) (integral_congr_ae hae_fp)
    have heq_re := congrArg Complex.re
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr_pos.ne') (hLHS.symm.trans hRHS))
    rw [integral_complex_ofReal, Complex.ofReal_re] at heq_re; refine heq_re.trans ?_
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      ((L2.integrable_inner (hf.toLp _) (hP_l2.toLp P)).congr hae_fp)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [Function.comp_apply, P]
    rw [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
      sub_zero, Complex.star_def, Complex.conj_re]
  have hlim_int : Tendsto (fun k : ℕ ↦ ∫ x : EuclideanSpace ℝ (Fin n), gk k x) atTop (𝓝 (s 0)) := by
    simp_rw [hparseval]
    simpa using tendsto_integral_mul_gaussPdf_zero (Complex.reCLM.comp_memLp' hf)
      (Complex.continuous_re.comp (continuous_mvCharSeriesReal hs)).continuousAt
  have hgk_pt (x : EuclideanSpace ℝ (Fin n)) :
      Tendsto (fun k : ℕ ↦ ENNReal.ofReal (gk k x)) atTop (𝓝 (ENNReal.ofReal (g x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp <| by
      simpa [gk] using (Real.continuous_exp.continuousAt.tendsto.comp
        (((tendsto_inv_atTop_zero.comp ((tendsto_const_mul_atTop_of_pos two_pos).mpr
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))).neg).mul_const
          (‖x‖ ^ 2))).const_mul (g x)
  have hfatou : (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g x) ∂volume) < ⊤ :=
    calc (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (g x) ∂volume)
        = ∫⁻ x, Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal (gk k x)) atTop ∂volume := by
          simp_rw [(hgk_pt _).liminf_eq]
      _ ≤ Filter.liminf (fun k : ℕ ↦ ∫⁻ x, ENNReal.ofReal (gk k x) ∂volume) atTop :=
          lintegral_liminf_le fun k ↦
            (hg_meas.mul (Continuous.measurable (by fun_prop))).ennreal_ofReal
      _ = ENNReal.ofReal (s 0) := by
          simp_rw [fun k ↦ (ofReal_integral_eq_lintegral_ofReal (hgk_int k)
            (.of_forall fun x ↦ mul_nonneg (hg_nonneg_all x) (Real.exp_pos _).le)).symm]
          exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_int).liminf_eq
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hg_int : Integrable g volume := ⟨hg_meas.aestronglyMeasurable, lt_of_le_of_lt
    (lintegral_mono fun x ↦ (Real.eNorm_of_nonneg (hg_nonneg_all x)).le) hfatou⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hfatou⟩
  have hchar (z : EuclideanSpace ℝ (Fin n)) : charFun μ z = mvCharSeriesReal (ofRealSeq s) z := by
    rw [charFun_apply]; dsimp only [μ]
    rw [integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← fourier_eq_mvCharSeriesReal_of_fourierMomentDensityL2_ae_eq hs hf hg_ae_c
        (Complex.ofRealCLM.integrable_comp hg_int) z]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal (hg_nonneg_all x), Complex.real_smul, mul_comm])
  exact ⟨hg_int, representsMvMoments_and_isDeterminate_of_charFun_eq_entire hs hchar⟩

/-! ### Compactly Supported `L²` Densities and Moment Root Criterion -/

/-- If `s` is represented by a positive measure `μ` supported in `centeredBox c` (`c ≥ 0`), then
`ofRealSeq s` has an entire multivariate moment characteristic series. -/
theorem isEntireMvCharSeries_of_representsMvMoments_compact {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hrep : RepresentsMvMoments μ s)
    {c : ℝ} (hc : 0 ≤ c) (hsupp : μ (centeredBox c)ᶜ = 0) :
    IsEntireMvCharSeries (ofRealSeq s) := by
  have hμ_fin := hrep.isFiniteMeasure
  have hs_bound (α : Fin n → ℕ) : |s α| ≤ c ^ (∑ j : Fin n, α j) * μ.real Set.univ := by
    rw [← hrep.integral_monomial α]
    refine abs_integral_le_integral_abs.trans <|
      (integral_mono_ae (hrep.integrable_monomial α).abs (integrable_const _) ?_).trans_eq
        (by rw [integral_const, smul_eq_mul, mul_comm])
    filter_upwards [ae_iff.mpr hsupp] with x hx
    rw [Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ((mem_centeredBox_iff.mp hx) j) _
  rw [isEntireMvCharSeries_iff]; intro w
  have h1d (j : Fin n) : Summable (fun m : ℕ ↦ ‖(c * ‖w j‖) ^ m / (m.factorial : ℝ)‖) :=
    (Real.summable_pow_div_factorial (c * ‖w j‖)).congr fun _ ↦
      (Real.norm_of_nonneg (by positivity)).symm
  have hprod_sum : Summable (fun α : Fin n → ℕ ↦
      μ.real Set.univ * ∏ j : Fin n, (c * ‖w j‖) ^ α j / ((α j).factorial : ℝ)) :=
    ((TauCeti.summable_norm_prod_of_summable_norm h1d).congr fun _ ↦
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by positivity)).mul_left _
  refine Summable.of_norm (hprod_sum.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun α ↦ ?_)
  rw [mvCharSeriesTerm_apply, ofRealSeq_apply, norm_mul, norm_div, norm_mul, Complex.norm_pow,
    Complex.norm_I, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [norm_prod, Complex.norm_natCast, norm_pow]
  calc (|s α| / ∏ j : Fin n, ((α j).factorial : ℝ)) * (∏ j : Fin n, ‖w j‖ ^ α j)
      ≤ ((c ^ (∑ j : Fin n, α j) * μ.real Set.univ) / ∏ j : Fin n, ((α j).factorial : ℝ)) *
          (∏ j : Fin n, ‖w j‖ ^ α j) := by gcongr; exact hs_bound α
    _ = μ.real Set.univ * ∏ j : Fin n, (c * ‖w j‖) ^ α j / ((α j).factorial : ℝ) := by
        rw [← Finset.prod_pow_eq_pow_sum Finset.univ α c, Finset.prod_div_distrib]
        simp_rw [mul_pow, Finset.prod_mul_distrib]; ring

/-- Identification of an `L²` nonnegative representing density `g` with `fourierMomentDensityL2`
whenever `ofRealSeq s` is entire. -/
theorem g_eq_fourierMomentDensityL2 {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s)) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_l2 : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hrep : RepresentsMvMoments
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)) s) :
    ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
      (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
        fun x ↦ (g x : ℂ) := by
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := volume.withDensity fun x ↦ ENNReal.ofReal (g x)
  have hμ_fin := hrep.isFiniteMeasure
  have hg_int : Integrable g volume := ⟨hg_l2.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae (hg_nonneg.mono fun x hx ↦
      Real.eNorm_of_nonneg hx), ← Measure.restrict_univ (μ := volume),
      ← withDensity_apply' _ Set.univ]
    exact measure_lt_top μ Set.univ⟩
  let c : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2)
  let G : EuclideanSpace ℝ (Fin n) → ℂ := fun x ↦ c • (g x : ℂ)
  have hc_inv : (2 * Real.pi) ^ (-(n : ℝ) / 2) * c = 1 := by
    rw [← Real.rpow_add (by positivity), neg_div, neg_add_cancel, Real.rpow_zero]
  have hg_l2_c : MemLp (fun x ↦ (g x : ℂ)) 2 volume := Complex.ofRealCLM.comp_memLp' hg_l2
  have hG_int : Integrable G volume := (Complex.ofRealCLM.integrable_comp hg_int).smul c
  have hG_l2 : MemLp G 2 volume := hg_l2_c.const_smul c
  have hchar (z : EuclideanSpace ℝ (Fin n)) :
      mvCharSeriesReal (ofRealSeq s) z = bochnerFourierInv G z := by
    rw [← charFun_eq_mvCharSeriesReal_of_representsMvMoments hs hrep z, charFun_apply,
      integral_withDensity_eq_integral_toReal_smul₀
        hg_l2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      bochnerFourierInv_apply, finrank_euclideanSpace_fin,
      integral_cexp_inner_smul c (fun x ↦ (g x : ℂ)) z, smul_smul, hc_inv, one_smul]
    exact integral_congr_ae (hg_nonneg.mono fun x hx ↦ by
      dsimp only; rw [ENNReal.toReal_ofReal hx, Complex.real_smul, mul_comm])
  have hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume := by
    refine ((hG_int.memLp_bochnerFourier_two hG_l2).unitaryDilate
      (c := -1) (by norm_num)).ae_eq (.of_forall fun z ↦ ?_)
    rw [finrank_euclideanSpace_fin, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul,
      ← bochnerFourierInv_eq_bochnerFourier_neg, hchar z]
  have hinv : (Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ).symm (hG_l2.toLp G) =
      hf.toLp (mvCharSeriesReal (ofRealSeq s)) := Lp.ext_iff.mpr <| by
    filter_upwards [hG_int.coeFn_bochnerPlancherelEquiv_symm_toLp hG_l2, hf.coeFn_toLp] with
      z hz1 hz2; rw [hz1, ← hchar z, hz2]
  refine ⟨hf, ?_⟩
  have hG_eq : Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ
      (hf.toLp (mvCharSeriesReal (ofRealSeq s))) = hG_l2.toLp G := by
    rw [← hinv, LinearIsometryEquiv.apply_symm_apply]
  filter_upwards [coeFn_fourierMomentDensityL2 hf, hG_l2.coeFn_toLp] with x hx1 hx2
  rw [hx1, hG_eq, hx2]; dsimp only [G]; rw [smul_smul, hc_inv, one_smul]

/-- Variant of `g_eq_fourierMomentDensityL2` taking an explicit proof `hf` of `MemLp 2`. -/
theorem fourierMomentDensityL2_ae_eq_of_representsMvMoments {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    (hs : IsEntireMvCharSeries (ofRealSeq s))
    (hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_l2 : MemLp g 2 (volume : Measure (EuclideanSpace ℝ (Fin n))))
    (hg_nonneg : ∀ᵐ x ∂volume, 0 ≤ g x)
    (hrep : RepresentsMvMoments
      (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)) s) :
    (⇑(fourierMomentDensityL2 hf) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume] fun x ↦ (g x : ℂ) :=
  (g_eq_fourierMomentDensityL2 hs hg_l2 hg_nonneg hrep).2

private lemma prod_ite_eq_pow {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) (m : ℕ) :
    (∏ i : Fin n, x i ^ (if i = j then m else 0)) = (x j) ^ m :=
  (Finset.prod_eq_single j (fun i _ hi ↦ by simp [hi])
    (fun hj ↦ False.elim (hj (Finset.mem_univ j)))).trans (by simp)

private lemma integral_pow_two_mul_coord {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hrep : RepresentsMvMoments μ s)
    (j : Fin n) (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (x j) ^ (2 * k)) μ ∧
      s (fun i ↦ if i = j then 2 * k else 0) = ∫ x, (x j) ^ (2 * k) ∂μ :=
  ⟨(hrep.integrable_monomial (fun i ↦ if i = j then 2 * k else 0)).congr
      (.of_forall fun x ↦ prod_ite_eq_pow x j (2 * k)),
    (hrep.integral_monomial (fun i ↦ if i = j then 2 * k else 0)).symm.trans
      (integral_congr_ae (.of_forall fun x ↦ prod_ite_eq_pow x j (2 * k)))⟩

private lemma rpow_two_mul_inv {a : ℝ} (ha : 0 ≤ a) {k : ℕ} (hk : 1 ≤ k) :
    (a ^ (2 * k)) ^ (1 / (2 * k : ℝ)) = a := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast a, ← Real.rpow_mul ha, Nat.cast_mul, Nat.cast_ofNat,
    show (2 * (k : ℝ)) * (1 / (2 * k : ℝ)) = 1 by field_simp [hk0], Real.rpow_one]

private lemma tendsto_const_rpow_inv_two_mul {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k : ℕ ↦ a ^ (1 / (2 * k : ℝ))) atTop (𝓝 1) := by
  have hexp : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (2 * k : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv, mul_inv] using
      (tendsto_one_div_atTop_nhds_zero_nat.mul_const (2⁻¹ : ℝ)).congr fun k ↦ by ring
  simpa [Real.rpow_zero] using (tendsto_const_nhds (x := a)).rpow hexp (Or.inl ha.ne')

private lemma lower_bound_even_moment_root {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hrep : RepresentsMvMoments μ s)
    (j : Fin n) {r : ℝ} (hr : 0 < r) (k : ℕ) (hk : 1 ≤ k) :
    r * (μ.real {x : EuclideanSpace ℝ (Fin n) | r ≤ |x j|}) ^ (1 / (2 * k : ℝ)) ≤
      (s (fun i ↦ if i = j then 2 * k else 0)) ^ (1 / (2 * k : ℝ)) := by
  have hμ_fin := hrep.isFiniteMeasure
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | r ≤ |x j|}
  have hS_meas : MeasurableSet S := measurableSet_le measurable_const
    (continuous_abs.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) j)).measurable
  obtain ⟨hm_int, hm_eq⟩ := integral_pow_two_mul_coord hrep j k
  have hle : r ^ (2 * k) * μ.real S ≤ s (fun i ↦ if i = j then 2 * k else 0) := by
    rw [hm_eq, show r ^ (2 * k) * μ.real S = ∫ x, S.indicator (fun _ ↦ r ^ (2 * k)) x ∂μ by
      rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]]
    refine integral_mono ((integrable_const _).indicator hS_meas) hm_int fun x ↦ ?_
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, ← Even.pow_abs ⟨k, by ring⟩ (x j)]
      exact pow_le_pow_left₀ hr.le hx _
    · rw [Set.indicator_of_notMem hx]; exact Even.pow_nonneg ⟨k, by ring⟩ (x j)
  simpa only [Measure.real_def, Real.mul_rpow (pow_nonneg hr.le _) ENNReal.toReal_nonneg,
    rpow_two_mul_inv hr.le hk] using Real.rpow_le_rpow
      (mul_nonneg (pow_nonneg hr.le _) ENNReal.toReal_nonneg) hle
      (by positivity : 0 ≤ 1 / (2 * k : ℝ))

private lemma tendsto_even_moment_root_of_compact {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hrep : RepresentsMvMoments μ s)
    {c : ℝ} (hc : 0 ≤ c) (hsupp : μ (centeredBox c)ᶜ = 0) (j : Fin n) :
    ∃ L : ℝ, Tendsto (fun k : ℕ ↦ (s (fun i ↦ if i = j then 2 * k else 0)) ^
      (1 / (2 * k : ℝ))) atTop (𝓝 L) ∧ L ≤ c := by
  have hμ_fin := hrep.isFiniteMeasure
  let mseq : ℕ → ℝ := fun k ↦ s (fun i ↦ if i = j then 2 * k else 0)
  have hm_nonneg (k : ℕ) : 0 ≤ mseq k := by
    rw [show mseq k = ∫ x, (x j) ^ (2 * k) ∂μ from (integral_pow_two_mul_coord hrep j k).2]
    exact integral_nonneg fun x ↦ Even.pow_nonneg ⟨k, by ring⟩ (x j)
  by_cases hμ0 : μ Set.univ = 0
  · refine ⟨0, tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_), hc⟩
    have h0 := (integral_pow_two_mul_coord hrep j k).2
    rw [Measure.measure_univ_eq_zero.mp hμ0, integral_zero_measure] at h0
    dsimp only [mseq]; rw [h0, Real.zero_rpow (by simp; omega)]
  · have hμ_pos : 0 < μ.real Set.univ := ENNReal.toReal_pos hμ0 (measure_ne_top μ Set.univ)
    let A : Set ℝ := {r : ℝ | 0 ≤ r ∧ 0 < μ {x : EuclideanSpace ℝ (Fin n) | r ≤ |x j|}}
    have hA_ne : A.Nonempty := ⟨0, le_rfl, by simpa using pos_iff_ne_zero.mpr hμ0⟩
    have hA_le : ∀ r ∈ A, r ≤ c := fun r ⟨_, hr_pos⟩ ↦ by
      by_contra hcr; push Not at hcr
      have hsub : {x : EuclideanSpace ℝ (Fin n) | r ≤ |x j|} ⊆ (centeredBox c)ᶜ := fun _ hx hbox ↦
        (lt_of_le_of_lt ((mem_centeredBox_iff.mp hbox) j) hcr).not_ge hx
      exact hr_pos.ne' (measure_mono_null hsub hsupp)
    have hA_bdd : BddAbove A := ⟨c, hA_le⟩; let R : ℝ := sSup A
    have hR_nonneg : 0 ≤ R := hA_ne.some_mem.1.trans (le_csSup hA_bdd hA_ne.some_mem)
    have hae_R : ∀ᵐ x ∂μ, |x j| ≤ R := by
      rw [ae_iff]
      refine measure_mono_null
        (t := ⋃ m : ℕ, {x : EuclideanSpace ℝ (Fin n) | R + (m + 1 : ℝ)⁻¹ ≤ |x j|})
        (fun x hx ↦ ?_) (measure_iUnion_null fun m : ℕ ↦ ?_)
      · simp only [Set.mem_ofPred_eq, not_le] at hx
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx); rw [one_div] at hm
        exact Set.mem_iUnion.mpr ⟨m, by simp only [Set.mem_ofPred_eq]; linarith⟩
      · by_contra hm0
        linarith [le_csSup hA_bdd (⟨by positivity, pos_iff_ne_zero.mpr hm0⟩ :
          R + (m + 1 : ℝ)⁻¹ ∈ A), show (0 : ℝ) < (m + 1 : ℝ)⁻¹ by positivity]
    have hupper (k : ℕ) (hk : 1 ≤ k) :
        (mseq k) ^ (1 / (2 * k : ℝ)) ≤ R * (μ.real Set.univ) ^ (1 / (2 * k : ℝ)) := by
      have hm_le : mseq k ≤ R ^ (2 * k) * μ.real Set.univ := by
        rw [show mseq k = ∫ x, (x j) ^ (2 * k) ∂μ from (integral_pow_two_mul_coord hrep j k).2]
        refine (integral_mono_ae (integral_pow_two_mul_coord hrep j k).1 (integrable_const _)
          (hae_R.mono fun x hx ↦ ?_)).trans_eq (by rw [integral_const, smul_eq_mul, mul_comm])
        dsimp only; rw [← Even.pow_abs ⟨k, by ring⟩ (x j)]
        exact pow_le_pow_left₀ (abs_nonneg _) hx _
      refine (Real.rpow_le_rpow (hm_nonneg k) hm_le (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (pow_nonneg hR_nonneg _) hμ_pos.le, rpow_two_mul_inv hR_nonneg hk]
    refine ⟨R, ?_, csSup_le hA_ne hA_le⟩
    by_cases hR0 : R = 0
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
      dsimp only; rw [hR0]; exact (le_antisymm (by simpa [hR0] using hupper k hk)
        (Real.rpow_nonneg (hm_nonneg k) _)).symm
    · have hR_pos : 0 < R := lt_of_le_of_ne hR_nonneg (Ne.symm hR0)
      rw [Metric.tendsto_atTop]; intro ε hε
      let r : ℝ := max (R - ε / 2) (R / 2)
      have hr_pos : 0 < r := lt_of_lt_of_le (half_pos hR_pos) (le_max_right _ _)
      obtain ⟨r', hr'_mem, hr_lt_r'⟩ := exists_lt_of_lt_csSup hA_ne
        (max_lt (by linarith) (half_lt_self hR_pos) : r < R)
      have hS_pos : 0 < μ.real {x : EuclideanSpace ℝ (Fin n) | r ≤ |x j|} :=
        ENNReal.toReal_pos ((hr'_mem.2.trans_le (measure_mono fun _ hx ↦
          hr_lt_r'.le.trans hx)).ne') (measure_ne_top μ _)
      have hev_lo := (mul_one r ▸ (tendsto_const_rpow_inv_two_mul hS_pos).const_mul r).eventually
        (lt_mem_nhds (lt_max_of_lt_left (by linarith) : R - ε < r))
      have hev_hi := (mul_one R ▸ (tendsto_const_rpow_inv_two_mul hμ_pos).const_mul R).eventually
        (gt_mem_nhds (by linarith : R < R + ε))
      obtain ⟨N, hN⟩ := ((eventually_ge_atTop 1).and (hev_lo.and hev_hi)).exists_forall_of_atTop
      refine ⟨N, fun k hk ↦ ?_⟩; obtain ⟨hk1, _, _⟩ := hN k hk
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [lower_bound_even_moment_root hrep j hr_pos k hk1, hupper k hk1]

private lemma measure_compl_centeredBox_eq_zero_of_moment_root {n : ℕ} {s : (Fin n → ℕ) → ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hrep : RepresentsMvMoments μ s)
    {c : ℝ} (hc : 0 ≤ c) (hlim : ∀ j : Fin n, ∃ L : ℝ,
      Tendsto (fun k : ℕ ↦ (s (fun i ↦ if i = j then 2 * k else 0)) ^
        (1 / (2 * k : ℝ))) atTop (𝓝 L) ∧ L ≤ c) :
    μ (centeredBox c)ᶜ = 0 := by
  have hμ_fin := hrep.isFiniteMeasure
  have hcompl_eq : (centeredBox (n := n) c)ᶜ = ⋃ j : Fin n, ⋃ m : ℕ,
      {x : EuclideanSpace ℝ (Fin n) | c + (m + 1 : ℝ)⁻¹ ≤ |x j|} := by
    ext x; simp only [Set.mem_compl_iff, mem_centeredBox_iff, not_forall, not_le,
      Set.mem_iUnion, Set.mem_ofPred_eq]; constructor
    · rintro ⟨j, hj⟩; obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hj)
      rw [one_div] at hm; exact ⟨j, m, by linarith⟩
    · rintro ⟨j, m, hm⟩; exact ⟨j, by linarith [show (0 : ℝ) < (m + 1 : ℝ)⁻¹ by positivity]⟩
  rw [hcompl_eq]; refine measure_iUnion_null fun j ↦ measure_iUnion_null fun m ↦ ?_
  obtain ⟨L, hL_lim, hL_le⟩ := hlim j; let r : ℝ := c + (m + 1 : ℝ)⁻¹; by_contra hS0
  have hS_pos : 0 < μ.real {x : EuclideanSpace ℝ (Fin n) | r ≤ |x j|} :=
    ENNReal.toReal_pos hS0 (measure_ne_top μ _)
  have hlim_lo := mul_one r ▸ (tendsto_const_rpow_inv_two_mul hS_pos).const_mul r
  linarith [le_of_tendsto_of_tendsto hlim_lo hL_lim ((eventually_ge_atTop 1).mono fun k hk ↦
    lower_bound_even_moment_root hrep j (by dsimp [r]; positivity) k hk),
    show (0 : ℝ) < (m + 1 : ℝ)⁻¹ by positivity]

private lemma withDensity_compl_centeredBox_eq_zero {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (c : ℝ) (hg : ∀ᵐ x ∂volume, x ∉ centeredBox c → g x = 0) :
    (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x))
      (centeredBox c)ᶜ = 0 := by
  have hS : MeasurableSet (centeredBox (n := n) c)ᶜ :=
    (isCompact_centeredBox (n := n) c).isClosed.measurableSet.compl
  have hzero : (fun x ↦ ENNReal.ofReal (g x)) =ᵐ[volume.restrict (centeredBox c)ᶜ] fun _ ↦ 0 := by
    change ∀ᵐ x ∂volume.restrict (centeredBox c)ᶜ, ENNReal.ofReal (g x) = 0
    rw [ae_restrict_iff' hS]; filter_upwards [hg] with x hx hmem; simp [hx hmem]
  rw [withDensity_apply _ hS, lintegral_congr_ae hzero, lintegral_zero]

/-- **Compactly Supported `L²` Densities and Moment Root Criterion**: three-way equivalence
characterizing compactly supported nonnegative `L²` representing densities via entireness and `L²`
integrability of the characteristic series together with even-moment root asymptotics. -/
theorem densityL2Compact_tfae (n : ℕ) (s : (Fin n → ℕ) → ℝ) :
    List.TFAE
      [ IsEntireMvCharSeries (ofRealSeq s) ∧
          ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
            (∀ᵐ x ∂volume,
              0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) ∧
            ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ x ∂volume, x ∉ centeredBox c → fourierMomentDensityL2 hf x = 0,
        IsEntireMvCharSeries (ofRealSeq s) ∧
          ∃ hf : MemLp (mvCharSeriesReal (ofRealSeq s)) 2 volume,
            (∀ᵐ x ∂volume,
              0 ≤ (fourierMomentDensityL2 hf x).re ∧ (fourierMomentDensityL2 hf x).im = 0) ∧
            ∃ c : ℝ, 0 ≤ c ∧ ∀ j : Fin n, ∃ L : ℝ,
              Tendsto (fun k : ℕ ↦ (s (fun i ↦ if i = j then 2 * k else 0)) ^
                (1 / (2 * k : ℝ))) atTop (𝓝 L) ∧ L ≤ c,
        IsDeterminateMvMomentSeq s ∧
          ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ) (c : ℝ),
            0 ≤ c ∧ MemLp g 2 volume ∧
            (∀ᵐ x ∂volume, 0 ≤ g x) ∧
            (∀ᵐ x ∂volume, x ∉ centeredBox c → g x = 0) ∧
            RepresentsMvMoments
              (volume.withDensity fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (g x)) s ] := by
  tfae_have 1 → 3 := by
    rintro ⟨hs, hf, hg_nonneg, c, hc, hg_supp⟩
    obtain ⟨_, hrep, hdet⟩ := fourierDensityL2_determinate_of_nonneg hs hf hg_nonneg
    have hg_l2 : MemLp (fun x ↦ max ((fourierMomentDensityL2 hf x).re) 0) 2 volume :=
      (Complex.reCLM.comp_memLp' (Lp.memLp (fourierMomentDensityL2 hf))).ae_eq
        (hg_nonneg.mono fun _ h ↦ (max_eq_left h.1).symm)
    exact ⟨hdet, fun x ↦ max ((fourierMomentDensityL2 hf x).re) 0, c, hc, hg_l2,
      .of_forall fun _ ↦ le_max_right _ _,
      hg_supp.mono fun x hx hnot ↦ by dsimp only; rw [hx hnot, Complex.zero_re, max_self], hrep⟩
  tfae_have 3 → 1 := by
    rintro ⟨_, g, c, hc, hg_l2, hg_nonneg, hg_supp, hrep⟩
    have hs := isEntireMvCharSeries_of_representsMvMoments_compact hrep hc
      (withDensity_compl_centeredBox_eq_zero c hg_supp)
    obtain ⟨hf, hae⟩ := g_eq_fourierMomentDensityL2 hs hg_l2 hg_nonneg hrep
    refine ⟨hs, hf, ?_, c, hc, ?_⟩
    · filter_upwards [hae, hg_nonneg] with x hx1 hx2
      rw [hx1, Complex.ofReal_re, Complex.ofReal_im]; exact ⟨hx2, rfl⟩
    · filter_upwards [hae, hg_supp] with x hx1 hx2 hnot; rw [hx1, hx2 hnot, Complex.ofReal_zero]
  tfae_have 1 → 2 := by
    rintro ⟨hs, hf, hg_nonneg, c, hc, hg_supp⟩
    obtain ⟨_, hrep, _⟩ := fourierDensityL2_determinate_of_nonneg hs hf hg_nonneg
    have hμ_supp := withDensity_compl_centeredBox_eq_zero
      (g := fun x ↦ max ((fourierMomentDensityL2 hf x).re) 0) c
      (hg_supp.mono fun x hx hnot ↦ by rw [hx hnot, Complex.zero_re, max_self])
    exact ⟨hs, hf, hg_nonneg, c, hc, fun j ↦ tendsto_even_moment_root_of_compact hrep hc hμ_supp j⟩
  tfae_have 2 → 1 := by
    rintro ⟨hs, hf, hg_nonneg, c, hc, hlim⟩
    obtain ⟨_, hrep, _⟩ := fourierDensityL2_determinate_of_nonneg hs hf hg_nonneg
    have hμ_supp := measure_compl_centeredBox_eq_zero_of_moment_root hrep hc hlim
    have hg_meas : Measurable (fun x ↦ max ((fourierMomentDensityL2 hf x).re) 0) :=
      (Complex.continuous_re.measurable.comp
        (Lp.stronglyMeasurable (fourierMomentDensityL2 hf)).measurable).max measurable_const
    have hS_meas := (isCompact_centeredBox (n := n) c).isClosed.measurableSet.compl
    rw [withDensity_apply _ hS_meas, lintegral_eq_zero_iff hg_meas.ennreal_ofReal] at hμ_supp
    dsimp only [Filter.EventuallyEq] at hμ_supp; rw [ae_restrict_iff' hS_meas] at hμ_supp
    refine ⟨hs, hf, hg_nonneg, c, hc, ?_⟩
    filter_upwards [hμ_supp, hg_nonneg] with x hx ⟨hre, him⟩ hnot
    exact Complex.ext
      (le_antisymm (by simpa [ENNReal.ofReal_eq_zero, max_eq_left hre] using hx hnot) hre) him
  tfae_finish

end Papers.arxiv_2411_03145
