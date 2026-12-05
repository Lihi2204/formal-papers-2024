module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Average case
   tractability of multivariate approximation with Gevrey type kernels", arXiv:2412.14791v1,
   https://arxiv.org/abs/2412.14791v1, DOI: https://doi.org/10.1016/j.jco.2025.101957. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2412_14791.ErrorChar
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Probability.Distributions.HilbertGaussian
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Zero-Mean Gevrey Gaussian Measure on Continuous Periodic Functions

This module constructs the zero-mean Gaussian probability measure `gevreyGaussianMeasure` on
`C(𝕋^d, ℝ)` with covariance kernel `gevreyKernel` via a Karhunen–Loève expansion driven by an
i.i.d. standard Gaussian sequence, and proves that its pushforward under the canonical embedding
`appEmbed : C(𝕋^d, ℝ) →L[ℝ] L²(𝕋^d, ℝ)` has centered covariance operator `gevreyCovOp` and
mean-square norm equal to `gevreyTrace`.

## Main declarations

- `stdGaussianSeq`, `coordLp`, `gaussIso`: canonical i.i.d. standard Gaussian sequence and
  isometric Gaussian map `ℓ²(ℤ^d, ℝ) →ₗᵢ[ℝ] L²(stdGaussianSeq d)`.
- `karhunenLoeveC`, `ae_summable_karhunenLoeveC`, `aemeasurable_karhunenLoeveC`: almost-surely
  convergent Karhunen–Loève series in `C(𝕋^d, ℝ)`.
- `gevreyGaussianMeasure`, `isGaussian_gevreyGaussianMeasure`,
  `integral_gevreyGaussianMeasure_eq_zero`, `cov_gevreyGaussianMeasure_eq_gevreyKernel`:
  zero-mean Gaussian measure on `C(𝕋^d, ℝ)` with covariance `gevreyKernel`.
- `appEmbed`, `inducedGaussianMeasure`, `isGaussian_inducedGaussianMeasure`,
  `centeredCovarianceOperator_inducedGaussianMeasure`, `integral_norm_sq_appEmbed`:
  induced Gaussian measure on `L²(𝕋^d, ℝ)` and its covariance operator and trace identity.

## Source correspondence

Section 2.1 (`main.tex`, `arXiv:2412.14791`), eq. (2.1.1).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_14791

/-! ### Zero-mean Gevrey Gaussian measure on `C(𝕋^d, ℝ)` (Section 2.1, eq. (2.1.1)) -/

/-- The canonical i.i.d. standard Gaussian sequence measure on `(Fin d → ℤ) → ℝ`. -/
noncomputable def stdGaussianSeq (d : ℕ) : Measure ((Fin d → ℤ) → ℝ) :=
  Measure.infinitePi fun _ : Fin d → ℤ ↦ ProbabilityTheory.gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (stdGaussianSeq d) := by
  unfold stdGaussianSeq
  infer_instance

private lemma coord_hasLaw (d : ℕ) (k : Fin d → ℤ) :
    HasLaw (fun ω : (Fin d → ℤ) → ℝ ↦ ω k) (gaussianReal 0 1) (stdGaussianSeq d) where
  aemeasurable := (measurable_pi_apply k).aemeasurable
  map_eq := Measure.infinitePi_map_eval (fun _ : Fin d → ℤ ↦ gaussianReal 0 1) k

private lemma coord_hasGaussianLaw (d : ℕ) (k : Fin d → ℤ) :
    HasGaussianLaw (fun ω : (Fin d → ℤ) → ℝ ↦ ω k) (stdGaussianSeq d) :=
  (coord_hasLaw d k).hasGaussianLaw

private lemma coord_iIndepFun (d : ℕ) :
    iIndepFun (fun k (ω : (Fin d → ℤ) → ℝ) ↦ ω k) (stdGaussianSeq d) :=
  iIndepFun_infinitePi fun _ ↦ measurable_id

/-- Each coordinate `ω ↦ ω k` lies in `L²(stdGaussianSeq d)`. -/
lemma coord_memLp_two (d : ℕ) (k : Fin d → ℤ) :
    MemLp (fun ω : (Fin d → ℤ) → ℝ ↦ ω k) 2 (stdGaussianSeq d) :=
  (coord_hasGaussianLaw d k).memLp_two

private lemma coord_integral (d : ℕ) (k : Fin d → ℤ) :
    ∫ ω, ω k ∂(stdGaussianSeq d) = 0 := by
  have hmap := (coord_hasLaw d k).map_eq
  have hm : Measurable fun ω : (Fin d → ℤ) → ℝ ↦ ω k := measurable_pi_apply k
  calc ∫ ω, ω k ∂(stdGaussianSeq d)
      = ∫ x : ℝ, x ∂((stdGaussianSeq d).map fun ω ↦ ω k) :=
        (integral_map hm.aemeasurable aestronglyMeasurable_id).symm
    _ = ∫ x : ℝ, x ∂(gaussianReal 0 1) := by rw [hmap]
    _ = 0 := integral_id_gaussianReal

/-- The second moment of each coordinate `ω ↦ ω k` under `stdGaussianSeq d` equals `1`. -/
lemma coord_integral_sq (d : ℕ) (k : Fin d → ℤ) :
    ∫ ω, (ω k) ^ 2 ∂(stdGaussianSeq d) = 1 := by
  have hvar : Var[fun ω : (Fin d → ℤ) → ℝ ↦ ω k; stdGaussianSeq d] = 1 := by
    have h1 := variance_map aemeasurable_id (measurable_pi_apply k).aemeasurable
      (μ := stdGaussianSeq d)
    have h2 : (id ∘ fun ω : (Fin d → ℤ) → ℝ ↦ ω k) = fun ω ↦ ω k := rfl
    rw [h2, (coord_hasLaw d k).map_eq, variance_id_gaussianReal] at h1
    simpa using h1.symm
  rw [variance_eq_sub (coord_memLp_two d k), coord_integral d k, zero_pow (by norm_num),
    sub_zero] at hvar
  simpa [Pi.pow_apply] using hvar

private lemma coord_integral_mul_eq_zero {d : ℕ} {k m : Fin d → ℤ} (hkm : k ≠ m) :
    ∫ ω, ω k * ω m ∂(stdGaussianSeq d) = 0 := by
  have hind : IndepFun (fun ω : (Fin d → ℤ) → ℝ ↦ ω k) (fun ω ↦ ω m) (stdGaussianSeq d) :=
    (coord_iIndepFun d).indepFun hkm
  rw [hind.integral_fun_mul_eq_mul_integral (measurable_pi_apply k).aestronglyMeasurable
    (measurable_pi_apply m).aestronglyMeasurable, coord_integral d k, zero_mul]

private lemma coord_lintegral_enorm_le_one (d : ℕ) (k : Fin d → ℤ) :
    ∫⁻ ω, ‖ω k‖ₑ ∂(stdGaussianSeq d) ≤ 1 := by
  have hmem := coord_memLp_two d k
  have h1 : ∫ ω, |ω k| ∂(stdGaussianSeq d) ≤ 1 := by
    have hint1 : Integrable (fun ω : (Fin d → ℤ) → ℝ ↦ |ω k|) (stdGaussianSeq d) :=
      (hmem.integrable one_le_two).abs
    have hint2 : Integrable (fun ω : (Fin d → ℤ) → ℝ ↦ (ω k) ^ 2) (stdGaussianSeq d) := by
      simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_norm_pow (by norm_num)
    have hsq : (∫ ω, |ω k| ∂(stdGaussianSeq d)) ^ 2 ≤
        ∫ ω, |ω k| ^ 2 ∂(stdGaussianSeq d) := by
      have h0 : 0 ≤ ∫ ω, (|ω k| - ∫ ω', |ω' k| ∂(stdGaussianSeq d)) ^ 2
          ∂(stdGaussianSeq d) := integral_nonneg fun _ ↦ sq_nonneg _
      set c := ∫ ω', |ω' k| ∂(stdGaussianSeq d)
      have hexp : ∫ ω, (|ω k| - c) ^ 2 ∂(stdGaussianSeq d) =
          (∫ ω, |ω k| ^ 2 ∂(stdGaussianSeq d)) - c ^ 2 := by
        have hcongr : (fun ω : (Fin d → ℤ) → ℝ ↦ (|ω k| - c) ^ 2) =
            fun ω ↦ ((ω k) ^ 2 - (2 * c) * |ω k|) + c ^ 2 := by
          ext ω; rw [sub_sq, sq_abs]; ring
        have hint_sub : Integrable (fun ω : (Fin d → ℤ) → ℝ ↦ (ω k) ^ 2 - (2 * c) * |ω k|)
            (stdGaussianSeq d) := hint2.sub (hint1.const_mul (2 * c))
        rw [hcongr, integral_add hint_sub (integrable_const _),
          integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const,
          smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        simp_rw [sq_abs]
        ring
      linarith
    simp_rw [sq_abs] at hsq
    rw [coord_integral_sq d k] at hsq
    have hnn : 0 ≤ ∫ ω, |ω k| ∂(stdGaussianSeq d) :=
      integral_nonneg fun ω ↦ abs_nonneg (ω k)
    nlinarith
  have h2 : ∫⁻ ω, ‖ω k‖ₑ ∂(stdGaussianSeq d) = ENNReal.ofReal (∫ ω, |ω k| ∂(stdGaussianSeq d)) := by
    rw [← ofReal_integral_norm_eq_lintegral_eNorm ((coord_memLp_two d k).integrable one_le_two)]
    simp [Real.norm_eq_abs]
  rw [h2]
  exact (ENNReal.ofReal_le_ofReal h1).trans (by simp)

/-- The canonical orthonormal coordinate family in `L²(stdGaussianSeq d)`. -/
noncomputable def coordLp (d : ℕ) (k : Fin d → ℤ) : Lp ℝ 2 (stdGaussianSeq d) :=
  (coord_memLp_two d k).toLp (fun ω ↦ ω k)

lemma coordLp_def (d : ℕ) (k : Fin d → ℤ) :
    coordLp d k = (coord_memLp_two d k).toLp (fun ω ↦ ω k) := by rfl

/-- Almost-everywhere evaluation of `coordLp d k`. -/
lemma coordLp_coeFn (d : ℕ) (k : Fin d → ℤ) :
    (coordLp d k : ((Fin d → ℤ) → ℝ) → ℝ) =ᵐ[stdGaussianSeq d] fun ω ↦ ω k :=
  (coord_memLp_two d k).coeFn_toLp

private lemma orthonormal_coordLp (d : ℕ) : Orthonormal ℝ (coordLp d) := by
  classical
  rw [orthonormal_iff_ite]
  intro k m
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun ω ↦ ⟪coordLp d k ω, coordLp d m ω⟫_ℝ) =ᵐ[stdGaussianSeq d]
      fun ω ↦ ω k * ω m := by
    filter_upwards [coordLp_coeFn d k, coordLp_coeFn d m] with ω h1 h2
    rw [h1, h2, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
      mul_comm]
  rw [integral_congr_ae hae]
  split_ifs with hkm
  · subst hkm; simpa [sq] using coord_integral_sq d k
  · exact coord_integral_mul_eq_zero hkm

private noncomputable def coordSpan (d : ℕ) : Submodule ℝ (Lp ℝ 2 (stdGaussianSeq d)) :=
  (Submodule.span ℝ (Set.range (coordLp d))).topologicalClosure

private instance (d : ℕ) : CompleteSpace (coordSpan d) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private noncomputable def coordVec (d : ℕ) (k : Fin d → ℤ) : coordSpan d :=
  ⟨coordLp d k, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨k, rfl⟩)⟩

private noncomputable def coordHilbertBasis (d : ℕ) :
    HilbertBasis (Fin d → ℤ) ℝ (coordSpan d) :=
  HilbertBasis.mk
    (v := coordVec d)
    (orthonormal_coordLp d)
    (by
      intro ⟨x, hx⟩ _
      change (⟨x, hx⟩ : coordSpan d) ∈
        closure (Submodule.span ℝ (Set.range (coordVec d)) : Set (coordSpan d))
      rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
      have hmem : ∀ y, y ∈ Submodule.span ℝ (Set.range (coordLp d)) →
          ∀ hy : y ∈ coordSpan d,
            (⟨y, hy⟩ : coordSpan d) ∈ Submodule.span ℝ (Set.range (coordVec d)) := by
        intro y hy_span
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hy_span
        · rintro _ ⟨k, rfl⟩ hy
          exact Submodule.subset_span ⟨k, rfl⟩
        · intro hy; exact Submodule.zero_mem _
        · intro a b ha hb iha ihb hy
          exact Submodule.add_mem _ (iha (Submodule.le_topologicalClosure _ ha))
            (ihb (Submodule.le_topologicalClosure _ hb))
        · intro c a ha iha hy
          exact Submodule.smul_mem _ c (iha (Submodule.le_topologicalClosure _ ha))
      have hsub : (Submodule.span ℝ (Set.range (coordLp d)) : Set (Lp ℝ 2 (stdGaussianSeq d))) ⊆
          Subtype.val '' (Submodule.span ℝ (Set.range (coordVec d)) : Set (coordSpan d)) :=
        fun y hy ↦ ⟨⟨y, Submodule.le_topologicalClosure _ hy⟩, hmem y hy _, rfl⟩
      exact closure_mono hsub hx)

private lemma coordHilbertBasis_apply (d : ℕ) (k : Fin d → ℤ) :
    ((coordHilbertBasis d k : coordSpan d) : Lp ℝ 2 (stdGaussianSeq d)) = coordLp d k := by
  have h : ⇑(coordHilbertBasis d) = coordVec d := HilbertBasis.coe_mk _ _
  exact congrArg Subtype.val (congrFun h k)

/-- Linear isometry `ℓ²(ℤ^d, ℝ) →ₗᵢ[ℝ] L²(stdGaussianSeq d)` sending `u` to `∑' k, u k • ω_k`. -/
noncomputable def gaussIso (d : ℕ) :
    lp (fun _ : Fin d → ℤ ↦ ℝ) 2 →ₗᵢ[ℝ] Lp ℝ 2 (stdGaussianSeq d) :=
  (coordSpan d).subtypeₗᵢ.comp (coordHilbertBasis d).repr.symm.toLinearIsometry

/-- `gaussIso d` sends the `k`-th standard basis vector `lp.single 2 k 1` to `coordLp d k`. -/
lemma gaussIso_single (d : ℕ) (k : Fin d → ℤ) :
    gaussIso d (lp.single 2 k (1 : ℝ)) = coordLp d k := by
  have h1 : (coordHilbertBasis d).repr.symm (lp.single 2 k (1 : ℝ)) = coordHilbertBasis d k := by
    apply (coordHilbertBasis d).repr.injective
    rw [LinearIsometryEquiv.apply_symm_apply, HilbertBasis.repr_self]
  change ((coordHilbertBasis d).repr.symm (lp.single 2 k (1 : ℝ))).1 = coordLp d k
  rw [h1, coordHilbertBasis_apply]

private lemma gaussIso_hasSum (d : ℕ) (u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    HasSum (fun k : Fin d → ℤ ↦ u k • coordLp d k) (gaussIso d u) := by
  have h1 := (coordHilbertBasis d).hasSum_repr ((coordHilbertBasis d).repr.symm u)
  have h2 := h1.map (coordSpan d).subtypeₗᵢ (coordSpan d).subtypeₗᵢ.continuous
  refine h2.congr_fun fun k ↦ ?_
  simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply, map_smul]
  congr 1
  exact (coordHilbertBasis_apply d k).symm

/-- Every image `gaussIso d u` has mean zero under `stdGaussianSeq d`. -/
lemma gaussIso_integral_eq_zero (d : ℕ) (u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ∫ ω, (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω ∂(stdGaussianSeq d) = 0 := by
  let L : Lp ℝ 2 (stdGaussianSeq d) →L[ℝ] ℝ :=
    innerSL ℝ ((memLp_const (1 : ℝ) : MemLp (fun _ : (Fin d → ℤ) → ℝ ↦ (1 : ℝ)) 2
      (stdGaussianSeq d)).toLp (fun _ ↦ 1))
  have hL : ∀ f : Lp ℝ 2 (stdGaussianSeq d), L f = ∫ ω, f ω ∂(stdGaussianSeq d) := by
    intro f
    simp only [L, innerSL_apply_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with ω hω
    rw [hω, real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_one]
  rw [← hL]
  have hsum := (gaussIso_hasSum d u).map L L.continuous
  have hzero : HasSum (fun k : Fin d → ℤ ↦ L (u k • coordLp d k)) 0 := by
    have : (fun k : Fin d → ℤ ↦ L (u k • coordLp d k)) = fun _ ↦ 0 := by
      ext k
      rw [map_smul, smul_eq_mul, hL, integral_congr_ae (coordLp_coeFn d k),
        coord_integral d k, mul_zero]
    rw [this]; exact hasSum_zero
  exact hsum.unique hzero

/-- Covariance identity `∫ (gaussIso d u) * (gaussIso d v) = ⟪u, v⟫_ℝ`. -/
lemma gaussIso_integral_mul (d : ℕ) (u v : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    ∫ ω, (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω *
        (gaussIso d v : ((Fin d → ℤ) → ℝ) → ℝ) ω ∂(stdGaussianSeq d) = ⟪u, v⟫_ℝ := by
  have h1 : ⟪gaussIso d u, gaussIso d v⟫_ℝ = ⟪u, v⟫_ℝ := (gaussIso d).inner_map_map u v
  rw [MeasureTheory.L2.inner_def] at h1
  rw [← h1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial, mul_comm]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h1 : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) *
        (Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set θ : ℝ := a - b
  have h2 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (2 * Complex.I * (Real.sin (θ / 2) : ℂ)) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im,
        Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.re_ofNat, Complex.im_ofNat]
      have hc := Real.cos_two_mul (θ / 2)
      have hs := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hc
      nlinarith
    · simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
      have hs := Real.sin_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at hs
      linarith
  rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hsin := Real.abs_sin_le_abs (x := θ / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

private lemma integrable_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum' t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma map_gaussIso_eq_gaussianReal (d : ℕ) (u : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    (stdGaussianSeq d).map (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) =
      gaussianReal 0 (‖u‖₊ ^ 2) := by
  have hmeas : AEMeasurable (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) (stdGaussianSeq d) :=
    (Lp.aestronglyMeasurable _).aemeasurable
  have : IsProbabilityMeasure
      ((stdGaussianSeq d).map (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas).mpr inferInstance
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_gaussianReal, charFun_apply_real,
    integral_map hmeas (Continuous.aestronglyMeasurable (by fun_prop))]
  have hcf_fin : ∀ s : Finset (Fin d → ℤ),
      ∫ ω, Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I) ∂(stdGaussianSeq d) =
        Complex.exp (-((∑ k ∈ s, (u k) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
    intro s
    have hlaw : HasGaussianLaw (fun ω : (Fin d → ℤ) → ℝ ↦ ∑ k ∈ s, u k * ω k)
        (stdGaussianSeq d) := by
      have hind_sub : iIndepFun (fun (k : s) (ω : (Fin d → ℤ) → ℝ) ↦ u k.1 * ω k.1)
          (stdGaussianSeq d) := by
        have h1 : iIndepFun (fun (k : s) (ω : (Fin d → ℤ) → ℝ) ↦ ω k.1) (stdGaussianSeq d) :=
          (coord_iIndepFun d).precomp (g := (Subtype.val : s → Fin d → ℤ)) Subtype.val_injective
        exact h1.comp (fun k x ↦ u k.1 * x) fun _ ↦ measurable_const.mul measurable_id
      have hg_sub : ∀ k : s, HasGaussianLaw (fun ω : (Fin d → ℤ) → ℝ ↦ u k.1 * ω k.1)
          (stdGaussianSeq d) := fun k ↦ (coord_hasGaussianLaw d k.1).fun_smul (u k.1)
      have hsum := hind_sub.hasGaussianLaw_fun_sum hg_sub
      exact hsum.congr (Filter.Eventually.of_forall fun ω ↦
        Finset.sum_coe_sort s (fun x ↦ u x * ω x))
    have hmean : ∫ ω, (∑ k ∈ s, u k * ω k) ∂(stdGaussianSeq d) = 0 := by
      rw [integral_finset_sum' s fun k _ ↦
        ((coord_memLp_two d k).integrable one_le_two).const_mul (u k)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [integral_const_mul, coord_integral d k, mul_zero]
    have hvar : Var[fun ω : (Fin d → ℤ) → ℝ ↦ ∑ k ∈ s, u k * ω k; stdGaussianSeq d] =
        ∑ k ∈ s, (u k) ^ 2 := by
      have hmem : MemLp (fun ω : (Fin d → ℤ) → ℝ ↦ ∑ k ∈ s, u k * ω k) 2 (stdGaussianSeq d) :=
        hlaw.memLp_two
      rw [variance_eq_sub hmem, hmean, zero_pow (by norm_num), sub_zero]
      have hsq : ∫ ω, (∑ k ∈ s, u k * ω k) ^ 2 ∂(stdGaussianSeq d) =
          ∑ k ∈ s, (u k) ^ 2 := by
        have hint_km : ∀ k m : Fin d → ℤ,
            Integrable (fun ω : (Fin d → ℤ) → ℝ ↦ (u k * u m) * (ω k * ω m))
              (stdGaussianSeq d) := fun k m ↦
          ((coord_memLp_two d k).integrable_mul (coord_memLp_two d m)).const_mul (u k * u m)
        have hpt : (fun ω : (Fin d → ℤ) → ℝ ↦ (∑ k ∈ s, u k * ω k) ^ 2) =
            fun ω ↦ ∑ k ∈ s, ∑ m ∈ s, (u k * u m) * (ω k * ω m) := by
          ext ω
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        change ∫ ω, ((fun ω : (Fin d → ℤ) → ℝ ↦ (∑ k ∈ s, u k * ω k) ^ 2) ω) ∂(stdGaussianSeq d) = _
        rw [hpt, integral_finset_sum' s fun k _ ↦ integrable_finset_sum' s fun m _ ↦ hint_km k m]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [integral_finset_sum' s fun m _ ↦ hint_km k m, Finset.sum_eq_single k]
        · rw [integral_const_mul, show (fun ω : (Fin d → ℤ) → ℝ ↦ ω k * ω k) =
            fun ω ↦ (ω k) ^ 2 by ext ω; ring, coord_integral_sq d k, mul_one, sq]
        · intro m _ hmk
          rw [integral_const_mul, coord_integral_mul_eq_zero (Ne.symm hmk), mul_zero]
        · intro hmem; exact absurd hk hmem
      exact hsq
    have hcf := hlaw.charFun_map_eq t
    rw [charFun_apply_real, integral_map hlaw.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))] at hcf
    have hcf' : ∫ ω, Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I)
        ∂(stdGaussianSeq d) =
        Complex.exp (-((∑ k ∈ s, (u k) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) := by
      have hinner_eq : (fun ω : (Fin d → ℤ) → ℝ ↦ ⟪t, ∑ k ∈ s, u k * ω k⟫_ℝ) =
          fun ω ↦ t * ∑ k ∈ s, u k * ω k := by
        ext ω; rw [real_inner_eq_re_inner, RCLike.re_to_real, RCLike.inner_apply, conj_trivial,
          mul_comm]
      have hmean_t : ∫ ω, t * ∑ k ∈ s, u k * ω k ∂(stdGaussianSeq d) = 0 := by
        rw [integral_const_mul, hmean, mul_zero]
      have hvar_t : Var[fun ω : (Fin d → ℤ) → ℝ ↦ t * ∑ k ∈ s, u k * ω k; stdGaussianSeq d] =
          t ^ 2 * ∑ k ∈ s, (u k) ^ 2 := by
        rw [variance_const_mul, hvar]
      rw [hinner_eq, hmean_t, hvar_t] at hcf
      simpa [Complex.ofReal_mul, Complex.ofReal_pow, neg_div, mul_comm, mul_left_comm, mul_assoc]
        using hcf
    exact hcf'
  have htend_rhs : Tendsto (fun s : Finset (Fin d → ℤ) ↦
      Complex.exp (-((∑ k ∈ s, (u k) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
      (𝓝 (Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I -
        (‖u‖₊ ^ 2 : ℝ≥0) * (t : ℂ) ^ 2 / 2))) := by
    have hsum_u : HasSum (fun k : Fin d → ℤ ↦ (u k) ^ 2) (‖u‖ ^ 2) := by
      have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp u.prop
      have hsm : Summable fun k : Fin d → ℤ ↦ (u k) ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using hm
      have heq : (∑' k : Fin d → ℤ, (u k) ^ 2) = ‖u‖ ^ 2 := by
        simpa using tsum_sq_toℓ2_eq_norm_sq (⟨u⟩ : GevreySpace d 1 1 1 zero_lt_one zero_lt_one
          zero_lt_one)
      exact heq ▸ hsm.hasSum
    have hcont : Continuous fun r : ℝ ↦ Complex.exp (-(r : ℂ) * (t : ℂ) ^ 2 / 2) := by fun_prop
    have hlim := (hcont.tendsto (‖u‖ ^ 2)).comp hsum_u
    simpa [Function.comp_def, NNReal.coe_pow, coe_nnNorm, neg_div] using hlim
  have htend_lhs : Tendsto (fun s : Finset (Fin d → ℤ) ↦
      ∫ ω, Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I) ∂(stdGaussianSeq d))
      atTop
      (𝓝 (∫ ω, Complex.exp (((t : ℂ) * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω) * Complex.I)
        ∂(stdGaussianSeq d))) := by
    have hsum_Lp := gaussIso_hasSum d u
    rw [HasSum, SummationFilter.unconditional_filter] at hsum_Lp
    have hnorm_tend : Tendsto (fun s : Finset (Fin d → ℤ) ↦
        |t| * ‖(∑ k ∈ s, u k • coordLp d k) - gaussIso d u‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun s : Finset (Fin d → ℤ) ↦
          ‖(∑ k ∈ s, u k • coordLp d k) - gaussIso d u‖) atTop (𝓝 0) := by
        simpa [sub_self] using (hsum_Lp.sub (tendsto_const_nhds (x := gaussIso d u))).norm
      simpa using h1.const_mul |t|
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [(Metric.tendsto_nhds.mp hnorm_tend) ε hε] with s hs
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (abs_nonneg t) (norm_nonneg _))] at hs
    rw [dist_eq_norm]
    have hint1 : Integrable (fun ω ↦
        Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I)) (stdGaussianSeq d) := by
      refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) 1
        (Filter.Eventually.of_forall fun ω ↦ by rw [Complex.norm_exp_ofReal_mul_I])
    have hint2 : Integrable (fun ω ↦
        Complex.exp (((t : ℂ) * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω) * Complex.I))
        (stdGaussianSeq d) := by
      have hmeas2 : AEStronglyMeasurable (fun ω ↦
          Complex.exp (((t : ℂ) * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω) * Complex.I))
          (stdGaussianSeq d) := by
        have hc : Continuous fun x : ℝ ↦ Complex.exp (((t : ℂ) * (x : ℂ)) * Complex.I) := by
          fun_prop
        exact hc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)
      refine Integrable.of_bound hmeas2 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
    rw [← integral_sub hint1 hint2]
    have hae_s : ((∑ k ∈ s, u k • coordLp d k : Lp ℝ 2 (stdGaussianSeq d)) :
        ((Fin d → ℤ) → ℝ) → ℝ) =ᵐ[stdGaussianSeq d] fun ω ↦ ∑ k ∈ s, u k * ω k := by
      filter_upwards [Lp.coeFn_finsetSum s (fun k ↦ u k • coordLp d k),
        (ae_ball_iff s.countable_toSet).mpr fun k _ ↦
          (Lp.coeFn_smul (u k) (coordLp d k)).trans
            ((coordLp_coeFn d k).mono fun ω hω ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]; rw [hω])] with ω h1 h2
      rw [h1, Finset.sum_apply]
      exact Finset.sum_congr rfl h2
    have hdiff_ae : (((∑ k ∈ s, u k • coordLp d k) - gaussIso d u : Lp ℝ 2 (stdGaussianSeq d)) :
        ((Fin d → ℤ) → ℝ) → ℝ) =ᵐ[stdGaussianSeq d]
        fun ω ↦ (∑ k ∈ s, u k * ω k) - (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω := by
      filter_upwards [Lp.coeFn_sub (∑ k ∈ s, u k • coordLp d k) (gaussIso d u), hae_s] with ω h1 h2
      rw [h1, Pi.sub_apply, h2]
    set D : Lp ℝ 2 (stdGaussianSeq d) := (∑ k ∈ s, u k • coordLp d k) - gaussIso d u
    have hL1_le_L2 : ∫ ω, |D ω| ∂(stdGaussianSeq d) ≤ ‖D‖ := by
      have hmem := Lp.memLp D
      have hD_sq : ∫ ω, ‖D ω‖ ^ 2 ∂(stdGaussianSeq d) = ‖D‖ ^ 2 := by
        have h1 := MeasureTheory.L2.inner_def (𝕜 := ℝ) (f := D) (g := D)
        rw [real_inner_self_eq_norm_sq] at h1
        rw [h1]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        exact (real_inner_self_eq_norm_sq (D ω)).symm
      have hsq : (∫ ω, |D ω| ∂(stdGaussianSeq d)) ^ 2 ≤ ‖D‖ ^ 2 := by
        rw [← hD_sq]
        have hintD1 : Integrable (fun ω ↦ |D ω|) (stdGaussianSeq d) :=
          (hmem.integrable one_le_two).abs
        have hintD2 : Integrable (fun ω ↦ ‖D ω‖ ^ 2) (stdGaussianSeq d) :=
          hmem.integrable_norm_pow (by norm_num)
        set c := ∫ ω, |D ω| ∂(stdGaussianSeq d)
        have h0 : 0 ≤ ∫ ω, (|D ω| - c) ^ 2 ∂(stdGaussianSeq d) :=
          integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : ∫ ω, (|D ω| - c) ^ 2 ∂(stdGaussianSeq d) =
            (∫ ω, ‖D ω‖ ^ 2 ∂(stdGaussianSeq d)) - c ^ 2 := by
          have hcongr : (fun ω ↦ (|D ω| - c) ^ 2) =
              fun ω ↦ (‖D ω‖ ^ 2 - (2 * c) * |D ω|) + c ^ 2 := by
            ext ω; rw [sub_sq, Real.norm_eq_abs]; ring
          have hint_sub : Integrable (fun ω ↦ ‖D ω‖ ^ 2 - (2 * c) * |D ω|) (stdGaussianSeq d) :=
            hintD2.sub (hintD1.const_mul (2 * c))
          rw [hcongr, integral_add hint_sub (integrable_const _),
            integral_sub hintD2 (hintD1.const_mul (2 * c)), integral_const_mul, integral_const,
            smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
          ring
        linarith
      nlinarith [integral_nonneg (μ := stdGaussianSeq d) (fun ω ↦ abs_nonneg (D ω)), norm_nonneg D]
    calc ‖∫ ω, (Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((t : ℂ) * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω) * Complex.I))
            ∂(stdGaussianSeq d)‖
        ≤ ∫ ω, ‖Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((t : ℂ) * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω) * Complex.I)‖
            ∂(stdGaussianSeq d) := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, |t| * |D ω| ∂(stdGaussianSeq d) := by
          refine integral_mono_ae (hint1.sub hint2).norm
            (((Lp.memLp D).integrable one_le_two).abs.const_mul |t|) ?_
          filter_upwards [hdiff_ae] with ω hω
          rw [← Complex.ofReal_mul]
          calc ‖Complex.exp (((t * ∑ k ∈ s, u k * ω k : ℝ) : ℂ) * Complex.I) -
                  Complex.exp (((t * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω : ℝ) : ℂ) *
                    Complex.I)‖
              ≤ |t * (∑ k ∈ s, u k * ω k) -
                  t * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω| := norm_exp_I_sub_le _ _
            _ = |t| * |D ω| := by rw [← mul_sub, abs_mul, ← hω]
      _ = |t| * ∫ ω, |D ω| ∂(stdGaussianSeq d) := integral_const_mul _ _
      _ ≤ |t| * ‖D‖ := mul_le_mul_of_nonneg_left hL1_le_L2 (abs_nonneg t)
      _ < ε := hs
  have htend_lhs' : Tendsto (fun s : Finset (Fin d → ℤ) ↦
      Complex.exp (-((∑ k ∈ s, (u k) ^ 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) atTop
      (𝓝 (∫ ω, Complex.exp (((t : ℂ) * (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ) ω) * Complex.I)
        ∂(stdGaussianSeq d))) := by
    simpa only [hcf_fin] using htend_lhs
  exact tendsto_nhds_unique htend_lhs' htend_rhs

/-- Any finite tuple of images of `gaussIso d` has a joint Gaussian law under `stdGaussianSeq d`. -/
lemma hasGaussianLaw_gaussIso_tuple {d : ℕ} {ι : Type*} [Finite ι]
    (u : ι → lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :
    HasGaussianLaw (fun ω i ↦ (gaussIso d (u i) : ((Fin d → ℤ) → ℝ) → ℝ) ω)
      (stdGaussianSeq d) := by
  classical
  let _ := Fintype.ofFinite ι
  let X : ((Fin d → ℤ) → ℝ) → (ι → ℝ) :=
    fun ω i ↦ (gaussIso d (u i) : ((Fin d → ℤ) → ℝ) → ℝ) ω
  have hX_meas : AEMeasurable X (stdGaussianSeq d) :=
    aemeasurable_pi_iff.mpr fun i ↦ (Lp.aestronglyMeasurable _).aemeasurable
  have hG : IsGaussian ((stdGaussianSeq d).map X) := by
    refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
    let w : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ∑ i : ι, L (Pi.single i 1) • u i
    refine ⟨0, ‖w‖₊ ^ 2, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable hX_meas]
    have hae : (L ∘ X) =ᵐ[stdGaussianSeq d] (gaussIso d w : ((Fin d → ℤ) → ℝ) → ℝ) := by
      have hw : gaussIso d w = ∑ i : ι, L (Pi.single i 1) • gaussIso d (u i) := by
        simp only [w, map_sum, map_smul]
      rw [hw]
      filter_upwards [Lp.coeFn_finsetSum Finset.univ
          (fun i ↦ L (Pi.single i 1) • gaussIso d (u i)),
        (ae_ball_iff (Finset.univ : Finset ι).countable_toSet).mpr fun i _ ↦
          Lp.coeFn_smul (L (Pi.single i 1)) (gaussIso d (u i))] with ω h1 h2
      rw [h1, Finset.sum_apply]
      have hdecomp : X ω = ∑ i : ι, X ω i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      change L (X ω) = _
      rw [hdecomp, map_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_smul, smul_eq_mul, h2 i hi, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [Measure.map_congr hae, map_gaussIso_eq_gaussianReal]
  exact hG.hasGaussianLaw hX_meas

/-- The Karhunen–Loève continuous-function expansion `ω ↦ ∑' k, (√(λ_k) * ω_k) • realFourier k`. -/
noncomputable def karhunenLoeveC (d : ℕ) (α β p : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    C(UnitAddTorus (Fin d), ℝ) :=
  ∑' k : Fin d → ℤ, (Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k

lemma karhunenLoeveC_def (d : ℕ) (α β p : ℝ) (ω : (Fin d → ℤ) → ℝ) :
    karhunenLoeveC d α β p ω =
      ∑' k : Fin d → ℤ, (Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k := by rfl

private lemma ofReal_norm_eq_enorm'' {E : Type*} [SeminormedAddGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]; rfl

theorem ae_summable_karhunenLoeveC {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∀ᵐ ω ∂(stdGaussianSeq d),
      Summable fun k : Fin d → ℤ ↦ (Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k := by
  have hlt : ∫⁻ ω, (∑' k : Fin d → ℤ,
      ‖(Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k‖ₑ) ∂(stdGaussianSeq d) < ⊤ := by
    rw [lintegral_tsum (f := fun (k : Fin d → ℤ) (ω : (Fin d → ℤ) → ℝ) ↦
        ‖(Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k‖ₑ) fun k ↦
      (((measurable_const.mul (measurable_pi_apply k)).smul measurable_const).eNorm.aemeasurable)]
    have hle : (∑' k : Fin d → ℤ, ∫⁻ ω,
        ‖(Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k‖ₑ ∂(stdGaussianSeq d)) ≤
        ∑' k : Fin d → ℤ,
          ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k)) := by
      refine tsum_le_tsum fun k ↦ ?_
      calc ∫⁻ ω, ‖(Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k‖ₑ
              ∂(stdGaussianSeq d)
          ≤ ∫⁻ ω, ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k)) * ‖ω k‖ₑ
              ∂(stdGaussianSeq d) := by
            refine lintegral_mono fun ω ↦ ?_
            rw [eNorm_smul, eNorm_mul,
              ← ofReal_norm_eq_enorm'' (Real.sqrt (gevreyWeight α β p k)),
              ← ofReal_norm_eq_enorm'' (realFourier k),
              Real.norm_of_nonneg (Real.sqrt_nonneg _)]
            calc ENNReal.ofReal (Real.sqrt (gevreyWeight α β p k)) * ‖ω k‖ₑ *
                    ENNReal.ofReal ‖realFourier k‖
                ≤ ENNReal.ofReal (Real.sqrt (gevreyWeight α β p k)) * ‖ω k‖ₑ *
                    ENNReal.ofReal (Real.sqrt 2) := by
                  gcongr; exact norm_realFourier_le k
              _ = ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k)) * ‖ω k‖ₑ := by
                  rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]; ring
        _ = ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k)) *
              ∫⁻ ω, ‖ω k‖ₑ ∂(stdGaussianSeq d) :=
            lintegral_const_mul _ (measurable_pi_apply k).eNorm
        _ ≤ ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k)) * 1 := by
              gcongr; exact coord_lintegral_enorm_le_one d k
        _ = ENNReal.ofReal (Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k)) := mul_one _
    refine lt_of_le_of_lt hle ?_
    have hsum : Summable fun k : Fin d → ℤ ↦ Real.sqrt 2 * Real.sqrt (gevreyWeight α β p k) :=
      ((summable_gevreyHalfWeight (d := d) hα hβ hp).congr fun k ↦
        (sqrt_gevreyWeight α β p k).symm).mul_left (Real.sqrt 2)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum fun k ↦
    ((measurable_const.mul (measurable_pi_apply k)).smul measurable_const).eNorm) hlt.ne] with ω hω
  refine Summable.of_norm ?_
  have hsum_nn : Summable fun k : Fin d → ℤ ↦
      ‖(Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k‖₊ := by
    rw [← ENNReal.tsum_coe_ne_top_iff_summable]
    exact hω.ne
  exact NNReal.summable_coe.mpr hsum_nn

private lemma exists_finset_exhaustion (d : ℕ) :
    ∃ s : ℕ → Finset (Fin d → ℤ), Monotone s ∧ ∀ k : Fin d → ℤ, ∃ N : ℕ, k ∈ s N := by
  classical
  let e : (Fin d → ℤ) ↪ ℕ :=
    ⟨(Countable.exists_injective_nat (Fin d → ℤ)).choose,
      (Countable.exists_injective_nat (Fin d → ℤ)).choose_spec⟩
  let inv : ℕ → Option (Fin d → ℤ) := fun n ↦
    if h : ∃ k, e k = n then some h.choose else none
  let s : ℕ → Finset (Fin d → ℤ) := fun N ↦ (Finset.range N).biUnion fun n ↦
    match inv n with
    | some k => {k}
    | none => ∅
  refine ⟨s, ?_, ?_⟩
  · intro m n hmn k hk
    rcases Finset.mem_biUnion.mp hk with ⟨j, hj, hk'⟩
    exact Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hmn), hk'⟩
  · intro k
    refine ⟨e k + 1, Finset.mem_biUnion.mpr ⟨e k, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩⟩
    have hex : ∃ k', e k' = e k := ⟨k, rfl⟩
    have hinv : inv (e k) = some hex.choose := dite_eq_left hex
    rw [hinv, Finset.mem_singleton]
    exact (e.injective hex.choose_spec).symm

theorem aemeasurable_karhunenLoeveC {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    AEMeasurable (karhunenLoeveC d α β p) (stdGaussianSeq d) := by
  obtain ⟨s, hs_mono, hs_cov⟩ := exists_finset_exhaustion d
  let S : ℕ → ((Fin d → ℤ) → ℝ) → C(UnitAddTorus (Fin d), ℝ) :=
    fun N ω ↦ ∑ k ∈ s N, (Real.sqrt (gevreyWeight α β p k) * ω k) • realFourier k
  have hS_meas : ∀ N, AEMeasurable (S N) (stdGaussianSeq d) := fun N ↦ by
    have hcont : Continuous (S N) := by fun_prop
    exact hcont.measurable.aemeasurable
  refine aemeasurable_of_tendsto_metrizable_ae' hS_meas ?_
  filter_upwards [ae_summable_karhunenLoeveC hα hβ hp] with ω hω
  have hsum := hω.hasSum
  rw [HasSum, SummationFilter.unconditional_filter] at hsum
  refine hsum.comp ?_
  rw [Filter.tendsto_atTop_atTop]
  intro t
  have : ∀ k ∈ t, ∃ N, k ∈ s N := fun k _ ↦ hs_cov k
  choose f hf using this
  let N₀ : ℕ := t.attach.sup fun k ↦ f k.1 k.2
  refine ⟨N₀, fun N hN k hk ↦ hs_mono ?_ (hf k hk)⟩
  exact (Finset.le_sup (f := fun k : t ↦ f k.1 k.2) (Finset.mem_attach t ⟨k, hk⟩)).trans hN

/-- The zero-mean Gaussian probability measure `μ_d` on `C(𝕋^d, ℝ)` with covariance kernel
`gevreyKernel d α β p`. -/
noncomputable def gevreyGaussianMeasure (d : ℕ) (α β p : ℝ) :
    Measure C(UnitAddTorus (Fin d), ℝ) :=
  (stdGaussianSeq d).map (karhunenLoeveC d α β p)

lemma gevreyGaussianMeasure_def (d : ℕ) (α β p : ℝ) :
    gevreyGaussianMeasure d α β p = (stdGaussianSeq d).map (karhunenLoeveC d α β p) := by rfl

/-- The `ℓ²(ℤ^d, ℝ)` coefficient vector associated to `L : C(𝕋^d, ℝ) →L[ℝ] ℝ` via
`u_L(k) = √(λ_k) * L(realFourier k)`. -/
noncomputable def dualKLVec {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (L : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ) : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 :=
  ⟨fun k ↦ Real.sqrt (gevreyWeight α β p k) * L (realFourier k), by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_)
      ((summable_gevreyWeight (d := d) hα hβ hp).mul_left (2 * ‖L‖ ^ 2))
    rw [mul_pow, Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _)]
    have hL : (L (realFourier k)) ^ 2 ≤ 2 * ‖L‖ ^ 2 := by
      have h1 : |L (realFourier k)| ≤ ‖L‖ * Real.sqrt 2 :=
        (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_realFourier_le k) (norm_nonneg L))
      have h2 := mul_self_le_mul_self (abs_nonneg _) h1
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      rw [← sq, sq_abs] at h2
      nlinarith
    have hnn := gevreyWeight_nonneg (d := d) α β p k
    nlinarith⟩

@[simp]
lemma dualKLVec_apply {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (L : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ) (k : Fin d → ℤ) :
    dualKLVec hα hβ hp L k = Real.sqrt (gevreyWeight α β p k) * L (realFourier k) := by rfl

/-- Applying `L : C(𝕋^d, ℝ) →L[ℝ] ℝ` to `karhunenLoeveC` agrees almost surely with
`gaussIso d (dualKLVec hα hβ hp L)`. -/
lemma dual_karhunenLoeveC_ae_eq_gaussIso {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (L : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ) :
    (fun ω ↦ L (karhunenLoeveC d α β p ω)) =ᵐ[stdGaussianSeq d]
      (gaussIso d (dualKLVec hα hβ hp L) : ((Fin d → ℤ) → ℝ) → ℝ) := by
  obtain ⟨s, hs_mono, hs_cov⟩ := exists_finset_exhaustion d
  let u := dualKLVec hα hβ hp L
  have hs_tend : Tendsto s atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro t
    choose f hf using fun k (_ : k ∈ t) ↦ hs_cov k
    refine ⟨t.attach.sup fun k ↦ f k.1 k.2, fun N hN k hk ↦ hs_mono ?_ (hf k hk)⟩
    exact (Finset.le_sup (f := fun k : t ↦ f k.1 k.2) (Finset.mem_attach t ⟨k, hk⟩)).trans hN
  let S_fn : ℕ → ((Fin d → ℤ) → ℝ) → ℝ := fun N ω ↦ ∑ k ∈ s N, u k * ω k
  have hS_ae_L : ∀ᵐ ω ∂(stdGaussianSeq d),
      Tendsto (fun N ↦ S_fn N ω) atTop (𝓝 (L (karhunenLoeveC d α β p ω))) := by
    filter_upwards [ae_summable_karhunenLoeveC hα hβ hp] with ω hω
    have hmap := (hω.hasSum.map L L.continuous)
    rw [HasSum, SummationFilter.unconditional_filter] at hmap
    have hlim := hmap.comp hs_tend
    refine hlim.congr fun N ↦ ?_
    simp only [Function.comp_def, S_fn, u, dualKLVec_apply, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hS_Lp : Tendsto (fun N ↦ eLpNorm (S_fn N - (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ)) 2
      (stdGaussianSeq d)) atTop (𝓝 0) := by
    have hsum := gaussIso_hasSum d u
    rw [HasSum, SummationFilter.unconditional_filter] at hsum
    have hlim : Tendsto (fun N ↦ (∑ k ∈ s N, u k • coordLp d k) - gaussIso d u) atTop (𝓝 0) := by
      simpa [sub_self] using (hsum.comp hs_tend).sub (tendsto_const_nhds (x := gaussIso d u))
    have hcongr : ∀ N, eLpNorm (S_fn N - (gaussIso d u : ((Fin d → ℤ) → ℝ) → ℝ)) 2
        (stdGaussianSeq d) = ‖(∑ k ∈ s N, u k • coordLp d k) - gaussIso d u‖ₑ := by
      intro N
      rw [Lp.eNorm_def]
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (∑ k ∈ s N, u k • coordLp d k) (gaussIso d u),
        Lp.coeFn_finsetSum (s N) (fun k ↦ u k • coordLp d k),
        (ae_ball_iff (s N).countable_toSet).mpr fun k _ ↦
          (Lp.coeFn_smul (u k) (coordLp d k)).trans
            ((coordLp_coeFn d k).mono fun ω hω ↦ by
              simp only [Pi.smul_apply, smul_eq_mul]; rw [hω])] with ω h1 h2 h3
      simp only [Pi.sub_apply, S_fn]
      rw [h1, Pi.sub_apply, h2, Finset.sum_apply, Finset.sum_congr rfl h3]
    simp_rw [hcongr]
    exact (continuous_eNorm.tendsto' 0 0 eNorm_zero).comp hlim
  have hmeas := tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hS_Lp
  obtain ⟨ns, hns_mono, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
  filter_upwards [hS_ae_L, hns_ae] with ω hL hG
  exact tendsto_nhds_unique (hL.comp hns_mono.tendsto_atTop) hG

/-- `gevreyGaussianMeasure` is a Gaussian probability measure on `C(𝕋^d, ℝ)`. -/
theorem isGaussian_gevreyGaussianMeasure {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    IsGaussian (gevreyGaussianMeasure d α β p) := by
  refine isGaussian_of_map_eq_gaussianReal fun L ↦ ?_
  refine ⟨0, ‖dualKLVec hα hβ hp L‖₊ ^ 2, ?_⟩
  rw [gevreyGaussianMeasure_def,
    AEMeasurable.map_map_of_aemeasurable L.measurable.aemeasurable
      (aemeasurable_karhunenLoeveC hα hβ hp)]
  change (stdGaussianSeq d).map (fun ω ↦ L (karhunenLoeveC d α β p ω)) = _
  rw [Measure.map_congr (dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp L),
    map_gaussIso_eq_gaussianReal]

/-- The Gevrey Gaussian measure on `C(𝕋^d, ℝ)` has mean zero. -/
theorem integral_gevreyGaussianMeasure_eq_zero {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∫ f, f ∂(gevreyGaussianMeasure d α β p) = 0 := by
  have : IsGaussian (gevreyGaussianMeasure d α β p) :=
    isGaussian_gevreyGaussianMeasure hα hβ hp
  have hint : Integrable (fun f : C(UnitAddTorus (Fin d), ℝ) ↦ f)
      (gevreyGaussianMeasure d α β p) := IsGaussian.integrable_id
  ext x
  let L : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  have h1 : (∫ f, f ∂(gevreyGaussianMeasure d α β p)) x =
      L (∫ f, f ∂(gevreyGaussianMeasure d α β p)) := rfl
  rw [h1, ContinuousMap.zero_apply, ← L.integral_comp_comm hint]
  rw [gevreyGaussianMeasure_def, integral_map (aemeasurable_karhunenLoeveC hα hβ hp)
    L.continuous.aestronglyMeasurable,
    integral_congr_ae (dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp L),
    gaussIso_integral_eq_zero]

/-- The covariance of `gevreyGaussianMeasure` equals the periodic Gevrey kernel `K_{d,α,β,p}`. -/
theorem cov_gevreyGaussianMeasure_eq_gevreyKernel {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (x y : UnitAddTorus (Fin d)) :
    ∫ f, f x * f y ∂(gevreyGaussianMeasure d α β p) = gevreyKernel d α β p x y := by
  let Lx : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
  let Ly : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ y
  have hcont : Continuous fun f : C(UnitAddTorus (Fin d), ℝ) ↦ f x * f y :=
    Lx.continuous.mul Ly.continuous
  rw [gevreyGaussianMeasure_def,
    integral_map (aemeasurable_karhunenLoeveC hα hβ hp) hcont.aestronglyMeasurable]
  have hae : (fun ω ↦ (karhunenLoeveC d α β p ω) x * (karhunenLoeveC d α β p ω) y) =ᵐ[
      stdGaussianSeq d]
      fun ω ↦ (gaussIso d (dualKLVec hα hβ hp Lx) : ((Fin d → ℤ) → ℝ) → ℝ) ω *
        (gaussIso d (dualKLVec hα hβ hp Ly) : ((Fin d → ℤ) → ℝ) → ℝ) ω := by
    filter_upwards [dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp Lx,
      dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp Ly] with ω h1 h2
    exact congrArg₂ (· * ·) h1 h2
  rw [integral_congr_ae hae, gaussIso_integral_mul, gevreyKernel_eq_tsum_realFourier hα hβ hp x y]
  let b := gevreyBasis d 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have hinner := b.tsum_inner_mul_inner ⟨dualKLVec hα hβ hp Lx⟩ ⟨dualKLVec hα hβ hp Ly⟩
  rw [inner_gevreySpace_eq] at hinner
  rw [← hinner]
  refine tsum_congr fun k ↦ ?_
  rw [real_inner_comm (b k) (⟨dualKLVec hα hβ hp Lx⟩ :
    GevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one),
    inner_gevreyBasis_eq, inner_gevreyBasis_eq]
  change dualKLVec hα hβ hp Lx k * dualKLVec hα hβ hp Ly k = _
  simp only [dualKLVec_apply, Lx, Ly, ContinuousMap.evalCLM_apply]
  have hsq := Real.mul_self_sqrt (gevreyWeight_nonneg α β p k)
  linear_combination (realFourier k x * realFourier k y) * hsq

/-- The canonical approximation embedding `App_d : C(𝕋^d, ℝ) →L[ℝ] L²(𝕋^d, ℝ)`. -/
noncomputable def appEmbed (d : ℕ) :
    C(UnitAddTorus (Fin d), ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
  ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ

lemma appEmbed_def (d : ℕ) :
    appEmbed d = ContinuousMap.toLp 2 (volume : Measure (UnitAddTorus (Fin d))) ℝ := by rfl

private lemma secondCountableTopology_torusL2 (d : ℕ) :
    SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by simp)
  have _ : TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    ((realFourierBasis d).repr.symm.toHomeomorph.surjective.denseRange).separableSpace
      (realFourierBasis d).repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable _

/-- The induced Gaussian measure `ν_d = μ_d ∘ App_d⁻¹` on `L²(𝕋^d, ℝ)` equipped with its
canonical Borel σ-algebra. -/
noncomputable def inducedGaussianMeasure (d : ℕ) (α β p : ℝ) :
    @Measure (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) (borel _) :=
  let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
  (gevreyGaussianMeasure d α β p).map (appEmbed d)

theorem isGaussian_inducedGaussianMeasure {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
    IsGaussian (inducedGaussianMeasure d α β p) := by
  let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
  have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
  have : IsGaussian (gevreyGaussianMeasure d α β p) :=
    isGaussian_gevreyGaussianMeasure hα hβ hp
  exact ProbabilityTheory.isGaussian_map (appEmbed d)

theorem cov_appEmbed_gevreyGaussianMeasure {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (u v : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ∫ f, ⟪u, appEmbed d f⟫_ℝ * ⟪v, appEmbed d f⟫_ℝ ∂(gevreyGaussianMeasure d α β p) =
      ⟪gevreyCovOp d α β p hα hβ hp u, v⟫_ℝ := by
  let Lu : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ := (innerSL ℝ u).comp (appEmbed d)
  let Lv : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ := (innerSL ℝ v).comp (appEmbed d)
  have hcont : Continuous fun f : C(UnitAddTorus (Fin d), ℝ) ↦
      ⟪u, appEmbed d f⟫_ℝ * ⟪v, appEmbed d f⟫_ℝ := Lu.continuous.mul Lv.continuous
  rw [gevreyGaussianMeasure_def,
    integral_map (aemeasurable_karhunenLoeveC hα hβ hp) hcont.aestronglyMeasurable]
  have hae : (fun ω ↦ ⟪u, appEmbed d (karhunenLoeveC d α β p ω)⟫_ℝ *
      ⟪v, appEmbed d (karhunenLoeveC d α β p ω)⟫_ℝ) =ᵐ[stdGaussianSeq d]
      fun ω ↦ (gaussIso d (dualKLVec hα hβ hp Lu) : ((Fin d → ℤ) → ℝ) → ℝ) ω *
        (gaussIso d (dualKLVec hα hβ hp Lv) : ((Fin d → ℤ) → ℝ) → ℝ) ω := by
    filter_upwards [dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp Lu,
      dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp Lv] with ω h1 h2
    exact congrArg₂ (· * ·) h1 h2
  rw [integral_congr_ae hae, gaussIso_integral_mul]
  let b := gevreyBasis d 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have hinner := b.tsum_inner_mul_inner ⟨dualKLVec hα hβ hp Lu⟩ ⟨dualKLVec hα hβ hp Lv⟩
  rw [inner_gevreySpace_eq] at hinner
  rw [← hinner]
  have hcov := (realFourierBasis d).tsum_inner_mul_inner (gevreyCovOp d α β p hα hβ hp u) v
  rw [← hcov]
  refine tsum_congr fun k ↦ ?_
  rw [real_inner_comm (b k) (⟨dualKLVec hα hβ hp Lu⟩ :
    GevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one),
    inner_gevreyBasis_eq, inner_gevreyBasis_eq]
  change dualKLVec hα hβ hp Lu k * dualKLVec hα hβ hp Lv k = _
  have hLu_k : Lu (realFourier k) = ⟪u, realFourierBasis d k⟫_ℝ := by
    simp only [Lu, ContinuousLinearMap.comp_apply, innerSL_apply_apply, appEmbed_def,
      realFourierBasis_apply, realFourierLp_def]
  have hLv_k : Lv (realFourier k) = ⟪v, realFourierBasis d k⟫_ℝ := by
    simp only [Lv, ContinuousLinearMap.comp_apply, innerSL_apply_apply, appEmbed_def,
      realFourierBasis_apply, realFourierLp_def]
  have hcov_k : ⟪gevreyCovOp d α β p hα hβ hp u, realFourierBasis d k⟫_ℝ =
      gevreyWeight α β p k * ⟪u, realFourierBasis d k⟫_ℝ := by
    have hsym : ⟪gevreyCovOp d α β p hα hβ hp u, realFourierBasis d k⟫_ℝ =
        ⟪u, gevreyCovOp d α β p hα hβ hp (realFourierBasis d k)⟫_ℝ := by
      rw [gevreyCovOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
    rw [hsym, gevreyCovOp_apply_realFourierBasis, inner_smul_right]
  rw [hcov_k, real_inner_comm v (realFourierBasis d k)]
  simp only [dualKLVec_apply, hLu_k, hLv_k]
  have hsq := Real.mul_self_sqrt (gevreyWeight_nonneg α β p k)
  linear_combination (⟪u, realFourierBasis d k⟫_ℝ * ⟪v, realFourierBasis d k⟫_ℝ) * hsq

/-- The centered covariance operator of `inducedGaussianMeasure` on `L²(𝕋^d, ℝ)` equals
`gevreyCovOp d α β p`. -/
theorem centeredCovarianceOperator_inducedGaussianMeasure {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
    let _ : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
    centeredCovarianceOperator (inducedGaussianMeasure d α β p) =
      gevreyCovOp d α β p hα hβ hp := by
  let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
  let _ : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    secondCountableTopology_torusL2 d
  have : IsGaussian (gevreyGaussianMeasure d α β p) :=
    isGaussian_gevreyGaussianMeasure hα hβ hp
  have : IsGaussian (inducedGaussianMeasure d α β p) :=
    isGaussian_inducedGaussianMeasure hα hβ hp
  have hmean : (inducedGaussianMeasure d α β p)[id] = 0 := by
    rw [inducedGaussianMeasure, integral_map (appEmbed d).continuous.measurable.aemeasurable
      aestronglyMeasurable_id]
    have hint : Integrable (fun f : C(UnitAddTorus (Fin d), ℝ) ↦ f)
        (gevreyGaussianMeasure d α β p) := IsGaussian.integrable_id
    change ∫ x, (appEmbed d) x ∂(gevreyGaussianMeasure d α β p) = 0
    rw [(appEmbed d).integral_comp_comm hint, integral_gevreyGaussianMeasure_eq_zero hα hβ hp,
      map_zero]
  have hmem : MemLp (id : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) → _) 2
      (inducedGaussianMeasure d α β p) :=
    (IsGaussian.hasGaussianLaw_id (μ := inducedGaussianMeasure d α β p)).memLp_two
  refine ContinuousLinearMap.ext fun u ↦ ?_
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_centeredCovarianceOperator_eq_integral hmem u v]
  simp only [hmean, sub_zero]
  have hcont_uv : Continuous fun z : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) ↦
      ⟪z, u⟫_ℝ * ⟪z, v⟫_ℝ :=
    (continuous_id.inner continuous_const).mul (continuous_id.inner continuous_const)
  rw [inducedGaussianMeasure, integral_map (appEmbed d).continuous.measurable.aemeasurable
    hcont_uv.aestronglyMeasurable]
  have hcongr : (fun f : C(UnitAddTorus (Fin d), ℝ) ↦
      ⟪appEmbed d f, u⟫_ℝ * ⟪appEmbed d f, v⟫_ℝ) =
      fun f ↦ ⟪u, appEmbed d f⟫_ℝ * ⟪v, appEmbed d f⟫_ℝ := by
    ext f; rw [real_inner_comm u, real_inner_comm v]
  rw [hcongr]
  exact cov_appEmbed_gevreyGaussianMeasure hα hβ hp u v

/-- The mean-square `L²` norm under `gevreyGaussianMeasure` equals the trace `gevreyTrace`. -/
theorem integral_norm_sq_appEmbed {d : ℕ} {α β p : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) :
    ∫ f, ‖appEmbed d f‖ ^ 2 ∂(gevreyGaussianMeasure d α β p) = gevreyTrace d α β p := by
  let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
  let _ : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
  have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    secondCountableTopology_torusL2 d
  have : IsGaussian (gevreyGaussianMeasure d α β p) :=
    isGaussian_gevreyGaussianMeasure hα hβ hp
  have : IsGaussian (inducedGaussianMeasure d α β p) :=
    isGaussian_inducedGaussianMeasure hα hβ hp
  have hmem : MemLp (id : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) → _) 2
      (inducedGaussianMeasure d α β p) :=
    (IsGaussian.hasGaussianLaw_id (μ := inducedGaussianMeasure d α β p)).memLp_two
  have hmean : (inducedGaussianMeasure d α β p)[id] = 0 := by
    rw [inducedGaussianMeasure, integral_map (appEmbed d).continuous.measurable.aemeasurable
      aestronglyMeasurable_id]
    have hint : Integrable (fun f : C(UnitAddTorus (Fin d), ℝ) ↦ f)
        (gevreyGaussianMeasure d α β p) := IsGaussian.integrable_id
    change ∫ x, (appEmbed d) x ∂(gevreyGaussianMeasure d α β p) = 0
    rw [(appEmbed d).integral_comp_comm hint, integral_gevreyGaussianMeasure_eq_zero hα hβ hp,
      map_zero]
  have htr := tsum_inner_centeredCovarianceOperator_eq_integral_norm_sq hmem (realFourierBasis d)
  rw [hmean, centeredCovarianceOperator_inducedGaussianMeasure hα hβ hp] at htr
  simp only [sub_zero] at htr
  have hmap_norm : ∫ z, ‖z‖ ^ 2 ∂(inducedGaussianMeasure d α β p) =
      ∫ f, ‖appEmbed d f‖ ^ 2 ∂(gevreyGaussianMeasure d α β p) := by
    have hcont : Continuous fun z : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) ↦ ‖z‖ ^ 2 :=
      continuous_norm.pow 2
    exact integral_map (appEmbed d).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmap_norm] at htr
  rw [← htr, gevreyTrace_def]
  refine tsum_congr fun k ↦ ?_
  rw [gevreyCovOp_apply_realFourierBasis, inner_smul_left, conj_trivial,
    orthonormal_iff_ite.mp (realFourierBasis d).orthonormal k k]
  simp only [↓reduceIte, mul_one]

end Papers.arxiv_2412_14791
