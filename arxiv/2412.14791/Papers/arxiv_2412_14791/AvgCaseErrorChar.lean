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
public import Papers.arxiv_2412_14791.GaussianMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Average-Case `L²` Error Characterization for Multivariate Gevrey Approximation

This module defines the average-case `L²` approximation error `eAvgCaseError` and the `n`-th
minimal average-case error `minAvgCaseError` with respect to `gevreyGaussianMeasure`, proves the
exact spectral characterization `minAvgCaseError_eq_spectralAvgErr`, and derives the Remark 2.5
identity `minWorstCaseLInfError_eq_minAvgCaseError`.

## Main declarations

- `eAvgCaseError`, `minAvgCaseError`: average-case `L²` approximation error for nonadaptive linear
  information algorithms.
- `minAvgCaseError_eq_spectralAvgErr`: exact spectral characterization
  `e^{avg}(n, d) = (∑_{k ≥ n} λ_{d, k+1})^{1/2}`.
- `minWorstCaseLInfError_eq_minAvgCaseError`: Remark 2.5 equality between minimal complex
  worst-case `L∞` error and minimal average-case `L²` error.

## Source correspondence

Section 2.1 and Remark 2.5 (`main.tex`, `arXiv:2412.14791`),
eqs. (2.2-0) and (2.1.12).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2412_14791

/-! ### Average-case `L²` approximation error (Section 2.1, eq. (2.2-0)) -/

/-- The extended average-case `L²` error `(∫⁻ f, ‖App_d f - A(f)‖ₑ² ∂μ_d)^{1/2}` in `ℝ≥0∞`. -/
noncomputable def eAvgCaseError (d : ℕ) (α β p : ℝ) {n : ℕ}
    (A : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n) : ℝ≥0∞ :=
  (∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ) ∂(gevreyGaussianMeasure d α β p)) ^ (1 / 2 : ℝ)

lemma eAvgCaseError_def (d : ℕ) (α β p : ℝ) {n : ℕ}
    (A : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n) :
    eAvgCaseError d α β p A =
      (∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ) ∂(gevreyGaussianMeasure d α β p)) ^
        (1 / 2 : ℝ) := by rfl

/-- The `n`-th minimal average-case `L²` approximation error `e^{avg}(n, d)`. -/
noncomputable def minAvgCaseError (α β p : ℝ) (n d : ℕ) : ℝ :=
  (⨅ A : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n,
    eAvgCaseError d α β p A).toReal

lemma minAvgCaseError_def (α β p : ℝ) (n d : ℕ) :
    minAvgCaseError α β p n d =
      (⨅ A : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
          (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n,
        eAvgCaseError d α β p A).toReal := by rfl

private lemma ofReal_norm_eq_enorm' {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    ENNReal.ofReal ‖x‖ = ‖x‖ₑ := by
  rw [eNorm_eq_nnNorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg x)]
  rfl

private lemma enorm_sq_L2_eq_tsum_realFourier {d : ℕ}
    (h : Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :
    ‖h‖ₑ ^ (2 : ℕ) = ∑' k : Fin d → ℤ, ‖⟪h, realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ) := by
  have hsum : Summable fun k : Fin d → ℤ ↦ (⟪h, realFourierBasis d k⟫_ℝ) ^ 2 := by
    have h1 := (realFourierBasis d).hasSum_inner_mul_inner h h
    refine h1.summable.congr fun k ↦ ?_
    rw [real_inner_comm (realFourierBasis d k) h, sq]
  rw [← ofReal_norm_eq_enorm', ← ENNReal.ofReal_pow (norm_nonneg h),
    norm_sq_L2_eq_tsum_realFourier, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum]
  refine tsum_congr fun k ↦ ?_
  rw [← ofReal_norm_eq_enorm', ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

private lemma inner_appEmbed_karhunenLoeveC_ae {d : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (k : Fin d → ℤ) :
    (fun ω ↦ ⟪appEmbed d (karhunenLoeveC d α β p ω), realFourierBasis d k⟫_ℝ) =ᵐ[
      stdGaussianSeq d]
      fun ω ↦ Real.sqrt (gevreyWeight α β p k) * ω k := by
  let L : C(UnitAddTorus (Fin d), ℝ) →L[ℝ] ℝ :=
    (innerSL ℝ (realFourierBasis d k)).comp (appEmbed d)
  have hdu : dualKLVec hα hβ hp L =
      Real.sqrt (gevreyWeight α β p k) • lp.single 2 k (1 : ℝ) := by
    ext m
    rw [dualKLVec_apply]
    have hLm : L (realFourier m) = ⟪realFourierBasis d k, realFourierBasis d m⟫_ℝ := by
      simp only [L, ContinuousLinearMap.comp_apply, innerSL_apply_apply, appEmbed_def,
        realFourierBasis_apply, realFourierLp_def]
    rw [hLm, orthonormal_iff_ite.mp (realFourierBasis d).orthonormal k m]
    by_cases hmk : m = k
    · subst hmk; simp
    · simp [hmk, Ne.symm hmk, lp.single_apply]
  have h1 := dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp L
  rw [hdu, map_smul, gaussIso_single] at h1
  filter_upwards [h1, Lp.coeFn_smul (Real.sqrt (gevreyWeight α β p k)) (coordLp d k),
    coordLp_coeFn d k] with ω hω1 hω2 hω3
  change ⟪realFourierBasis d k, appEmbed d (karhunenLoeveC d α β p ω)⟫_ℝ = _ at hω1
  rw [real_inner_comm] at hω1
  rw [hω1, hω2, Pi.smul_apply, smul_eq_mul, hω3]

private lemma inner_single_lp2 {d : ℕ} (x : lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (k : Fin d → ℤ) :
    ⟪x, lp.single 2 k (1 : ℝ)⟫_ℝ = x k := by
  let b := gevreyBasis d 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  have h := b.tsum_inner_mul_inner ⟨x⟩ ⟨lp.single 2 k (1 : ℝ)⟩
  rw [inner_gevreySpace_eq] at h
  rw [← h, tsum_eq_single k]
  · rw [real_inner_comm (b k) (⟨x⟩ : GevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one),
      inner_gevreyBasis_eq, inner_gevreyBasis_eq]
    simp
  · intro j hj
    rw [inner_gevreyBasis_eq]
    simp [lp.single_apply, hj]

private lemma orthonormal_proj_orth {d r : ℕ} {v : Fin r → lp (fun _ : Fin d → ℤ ↦ ℝ) 2}
    (hv : Orthonormal ℝ v) (k : Fin d → ℤ) (m : Fin r) :
    ⟪v m, lp.single 2 k (1 : ℝ) - ∑ j : Fin r, (v j k) • v j⟫_ℝ = 0 := by
  simp only [inner_sub_right, inner_single_lp2, inner_sum, inner_smul_right]
  rw [Finset.sum_eq_single m]
  · rw [orthonormal_iff_ite.mp hv m m]
    simp
  · intro m' _ hm'
    rw [orthonormal_iff_ite.mp hv m m', ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm', mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma orthonormal_proj_sub_sq {d r : ℕ} {v : Fin r → lp (fun _ : Fin d → ℤ ↦ ℝ) 2}
    (hv : Orthonormal ℝ v) (k : Fin d → ℤ) :
    ‖lp.single 2 k (1 : ℝ) - ∑ m : Fin r, (v m k) • v m‖ ^ 2 =
      1 - ∑ m : Fin r, (v m k) ^ 2 := by
  let ek : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := lp.single 2 k (1 : ℝ)
  let pk : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ∑ m : Fin r, (v m k) • v m
  let rk : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ek - pk
  have h1 : ⟪pk, rk⟫_ℝ = 0 := by
    simp only [pk, sum_inner, inner_smul_left, RCLike.conj_to_real]
    exact Finset.sum_eq_zero fun m _ ↦ by rw [orthonormal_proj_orth hv k m, mul_zero]
  have hpyth : ‖ek‖ ^ 2 = ‖pk‖ ^ 2 + ‖rk‖ ^ 2 := by
    have heq : ek = pk + rk := (add_sub_cancel _ _).symm
    have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero pk rk h1
    simp_rw [← sq] at h2
    rwa [← heq] at h2
  have hek_norm : ‖ek‖ = 1 := by simp [ek]
  have hpk_sq : ‖pk‖ ^ 2 = ∑ m : Fin r, (v m k) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [pk, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · rw [orthonormal_iff_ite.mp hv m m]
      simp [sq]
    · intro m' _ hm'
      rw [orthonormal_iff_ite.mp hv m' m, ite_eq_right_iff.mpr fun h ↦ absurd h hm',
        mul_zero]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hek_norm, one_pow, hpk_sq] at hpyth
  linarith

private lemma mode_sq_lower_bound {d n r : ℕ} {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p)
    (A : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n)
    (v : Fin r → lp (fun _ : Fin d → ℤ ↦ ℝ) 2) (hv_orth : Orthonormal ℝ v)
    (Mmat : (Fin r → ℝ) → (Fin n → ℝ)) (hMmat_meas : Measurable Mmat)
    (hinfo_ae : (fun ω i ↦ A.info i (karhunenLoeveC d α β p ω)) =ᵐ[stdGaussianSeq d]
      fun ω ↦ Mmat (fun m ↦ (gaussIso d (v m) : ((Fin d → ℤ) → ℝ) → ℝ) ω))
    (k : Fin d → ℤ)
    (hlt_k : ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
      A.eval (karhunenLoeveC d α β p ω), realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ)
      ∂(stdGaussianSeq d) < ⊤) :
    ENNReal.ofReal (gevreyWeight α β p k * (1 - ∑ m : Fin r, (v m k) ^ 2)) ≤
      ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) - A.eval (karhunenLoeveC d α β p ω),
        realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) := by
  let Z : ((Fin d → ℤ) → ℝ) → (Fin r → ℝ) :=
    fun ω m ↦ (gaussIso d (v m) : ((Fin d → ℤ) → ℝ) → ℝ) ω
  have hZ_meas : AEMeasurable Z (stdGaussianSeq d) :=
    aemeasurable_pi_iff.mpr fun m ↦ (Lp.aestronglyMeasurable _).aemeasurable
  let ek : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := lp.single 2 k (1 : ℝ)
  let pk : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ∑ m : Fin r, (v m k) • v m
  let rk : lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := ek - pk
  have hrk_orth : ∀ m : Fin r, ⟪v m, rk⟫_ℝ = 0 := orthonormal_proj_orth hv_orth k
  have hrk_sq : ‖rk‖ ^ 2 = 1 - ∑ m : Fin r, (v m k) ^ 2 := orthonormal_proj_sub_sq hv_orth k
  have hind_Zr : IndepFun Z (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) (stdGaussianSeq d) := by
    let fam : Option (Fin r) → lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := fun o ↦
      match o with
      | some m => v m
      | none => rk
    have hG_all := hasGaussianLaw_gaussIso_tuple fam
    let eProd : (Option (Fin r) → ℝ) →L[ℝ] ((Fin r → ℝ) × (Unit → ℝ)) :=
      ContinuousLinearMap.prod
        (ContinuousLinearMap.pi fun m ↦ ContinuousLinearMap.proj (some m))
        (ContinuousLinearMap.pi fun _ ↦ ContinuousLinearMap.proj none)
    have hG_pair : HasGaussianLaw
        (fun ω ↦ (Z ω, fun _ : Unit ↦ (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω))
        (stdGaussianSeq d) := by
      simpa [eProd, fam, Z] using hG_all.map_fun eProd
    have hind_u := hG_pair.indepFun_of_covariance_eval fun m _ ↦ by
      rw [covariance_eq_sub (Lp.memLp _) (Lp.memLp _)]
      change (∫ ω, (gaussIso d (v m) : ((Fin d → ℤ) → ℝ) → ℝ) ω *
          (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω ∂(stdGaussianSeq d)) -
        (∫ ω, (gaussIso d (v m) : ((Fin d → ℤ) → ℝ) → ℝ) ω ∂(stdGaussianSeq d)) *
        (∫ ω, (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω ∂(stdGaussianSeq d)) = 0
      rw [gaussIso_integral_mul, gaussIso_integral_eq_zero, gaussIso_integral_eq_zero, hrk_orth m]
      ring
    exact hind_u.comp measurable_id (measurable_pi_apply ())
  let φk : (Fin r → ℝ) → ℝ := fun z ↦
    Real.sqrt (gevreyWeight α β p k) * (∑ m : Fin r, v m k * z m) -
      ⟪A.recover (Mmat z), realFourierBasis d k⟫_ℝ
  have hφk_meas : Measurable φk := by
    let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
    have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
    have h1 : Measurable fun z : Fin r → ℝ ↦
        Real.sqrt (gevreyWeight α β p k) * (∑ m : Fin r, v m k * z m) :=
      measurable_const.mul (Finset.measurable_sum _ fun m _ ↦
        measurable_const.mul (measurable_pi_apply m))
    have h2 : Measurable fun z : Fin r → ℝ ↦
        ⟪A.recover (Mmat z), realFourierBasis d k⟫_ℝ := by
      have : (fun z : Fin r → ℝ ↦ ⟪A.recover (Mmat z), realFourierBasis d k⟫_ℝ) =
          fun z ↦ (innerSL ℝ (realFourierBasis d k)) (A.recover (Mmat z)) := by
        ext z; dsimp only [innerSL_apply_apply]; rw [real_inner_comm]
      rw [this]
      exact (innerSL ℝ (realFourierBasis d k)).continuous.measurable.comp
        (A.measurable_recover.comp hMmat_meas)
    exact h1.sub h2
  let Rk : ((Fin d → ℤ) → ℝ) → ℝ :=
    fun ω ↦ Real.sqrt (gevreyWeight α β p k) * (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω
  let Φk : ((Fin d → ℤ) → ℝ) → ℝ := fun ω ↦ φk (Z ω)
  have hRk_mem : MemLp Rk 2 (stdGaussianSeq d) :=
    (Lp.memLp (gaussIso d rk)).const_mul _
  have hdecomp_ae : (fun ω ↦
      ⟪appEmbed d (karhunenLoeveC d α β p ω) - A.eval (karhunenLoeveC d α β p ω),
        realFourierBasis d k⟫_ℝ) =ᵐ[stdGaussianSeq d] fun ω ↦ Rk ω + Φk ω := by
    have hgp : gaussIso d ek = gaussIso d rk + ∑ m : Fin r, (v m k) • gaussIso d (v m) := by
      have hek : ek = rk + pk := (sub_add_cancel ek pk).symm
      conv_lhs => rw [hek]
      simp only [pk, map_add, map_sum, map_smul]
    filter_upwards [inner_appEmbed_karhunenLoeveC_ae hα hβ hp k, hinfo_ae,
      Lp.coeFn_add (gaussIso d rk) (∑ m : Fin r, (v m k) • gaussIso d (v m)),
      Lp.coeFn_finsetSum Finset.univ (fun m : Fin r ↦ (v m k) • gaussIso d (v m)),
      (ae_ball_iff (Finset.univ : Finset (Fin r)).countable_toSet).mpr fun m _ ↦
        Lp.coeFn_smul (v m k) (gaussIso d (v m)),
      coordLp_coeFn d k] with ω h1 h2 h3 h4 h5 h6
    rw [inner_sub_left, h1, NonadaptiveAlg.eval_apply, h2]
    have hωk : ω k = (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω +
        ∑ m : Fin r, v m k * Z ω m := by
      rw [← h6, ← gaussIso_single d k]
      change (gaussIso d ek : ((Fin d → ℤ) → ℝ) → ℝ) ω = _
      rw [hgp, h3, Pi.add_apply, h4, Finset.sum_apply]
      congr 1
      exact Finset.sum_congr rfl fun m hm ↦ by
        rw [h5 m hm, Pi.smul_apply, smul_eq_mul]
    rw [hωk]
    simp only [Rk, Φk, φk, Z]
    ring
  have hsum_mem : MemLp (fun ω ↦ Rk ω + Φk ω) 2 (stdGaussianSeq d) := by
    have hmeas : AEStronglyMeasurable (fun ω ↦ Rk ω + Φk ω) (stdGaussianSeq d) :=
      hRk_mem.aestronglyMeasurable.add
        (hφk_meas.comp_aemeasurable hZ_meas).aestronglyMeasurable
    have hlt_eLp : eLpNorm (fun ω ↦ Rk ω + Φk ω) 2 (stdGaussianSeq d) < ⊤ := by
      have heLp_eq : eLpNorm (fun ω ↦ Rk ω + Φk ω) 2 (stdGaussianSeq d) =
          (∫⁻ ω, ‖Rk ω + Φk ω‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d)) ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hmeas]
        simp
      rw [heLp_eq]
      have hlin : ∫⁻ ω, ‖Rk ω + Φk ω‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) =
          ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
            A.eval (karhunenLoeveC d α β p ω), realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ)
            ∂(stdGaussianSeq d) :=
        lintegral_congr_ae (hdecomp_ae.symm.mono fun ω hω ↦ by simp [hω])
      rw [hlin]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hlt_k.ne
    exact hlt_eLp
  have hΦk_mem : MemLp Φk 2 (stdGaussianSeq d) := by
    have : Φk = (fun ω ↦ Rk ω + Φk ω) - Rk := by ext ω; simp
    rw [this]
    exact hsum_mem.sub hRk_mem
  have hind_RΦ : IndepFun Rk Φk (stdGaussianSeq d) :=
    (hind_Zr.symm).comp (measurable_const.mul measurable_id) hφk_meas
  have hcross : ∫ ω, Rk ω * Φk ω ∂(stdGaussianSeq d) = 0 := by
    rw [hind_RΦ.integral_fun_mul_eq_mul_integral hRk_mem.aestronglyMeasurable
      hΦk_mem.aestronglyMeasurable]
    have hR0 : ∫ ω, Rk ω ∂(stdGaussianSeq d) = 0 := by
      simp only [Rk]
      rw [integral_const_mul, gaussIso_integral_eq_zero, mul_zero]
    rw [hR0, zero_mul]
  have hRsq : ∫ ω, Rk ω ^ 2 ∂(stdGaussianSeq d) =
      gevreyWeight α β p k * (1 - ∑ m : Fin r, (v m k) ^ 2) := by
    have h1 : (fun ω ↦ Rk ω ^ 2) = fun ω ↦
        gevreyWeight α β p k *
          ((gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω *
            (gaussIso d rk : ((Fin d → ℤ) → ℝ) → ℝ) ω) := by
      ext ω
      dsimp only [Rk]
      rw [mul_pow, Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _), sq]
    rw [h1, integral_const_mul, gaussIso_integral_mul, real_inner_self_eq_norm_sq, hrk_sq]
  have hint_sq : gevreyWeight α β p k * (1 - ∑ m : Fin r, (v m k) ^ 2) ≤
      ∫ ω, (Rk ω + Φk ω) ^ 2 ∂(stdGaussianSeq d) := by
    have hR2 : Integrable (fun ω ↦ Rk ω ^ 2) (stdGaussianSeq d) := by
      simpa [Real.norm_eq_abs, sq_abs] using hRk_mem.integrable_norm_pow (by norm_num)
    have hΦ2 : Integrable (fun ω ↦ Φk ω ^ 2) (stdGaussianSeq d) := by
      simpa [Real.norm_eq_abs, sq_abs] using hΦk_mem.integrable_norm_pow (by norm_num)
    have hRΦ : Integrable (fun ω ↦ 2 * (Rk ω * Φk ω)) (stdGaussianSeq d) :=
      (hRk_mem.integrable_mul hΦk_mem).const_mul 2
    have hR2RΦ : Integrable (fun ω ↦ Rk ω ^ 2 + 2 * (Rk ω * Φk ω)) (stdGaussianSeq d) :=
      hR2.add hRΦ
    have hsum12 : ∫ ω, (Rk ω + Φk ω) ^ 2 ∂(stdGaussianSeq d) =
        (∫ ω, Rk ω ^ 2 ∂(stdGaussianSeq d)) + (∫ ω, 2 * (Rk ω * Φk ω) ∂(stdGaussianSeq d)) +
          (∫ ω, Φk ω ^ 2 ∂(stdGaussianSeq d)) := by
      have hexp : ∀ ω, (Rk ω + Φk ω) ^ 2 = (Rk ω ^ 2 + 2 * (Rk ω * Φk ω)) + Φk ω ^ 2 :=
        fun ω ↦ by ring
      simp_rw [hexp]
      rw [integral_add hR2RΦ hΦ2, integral_add hR2 hRΦ]
    rw [hsum12, integral_const_mul, hcross, mul_zero, add_zero, hRsq]
    linarith [integral_nonneg (μ := stdGaussianSeq d) (fun ω ↦ sq_nonneg (Φk ω))]
  have hlin_eq : ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
      A.eval (karhunenLoeveC d α β p ω), realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ)
      ∂(stdGaussianSeq d) =
      ENNReal.ofReal (∫ ω, (Rk ω + Φk ω) ^ 2 ∂(stdGaussianSeq d)) := by
    have hae2 : (fun ω ↦ ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
        A.eval (karhunenLoeveC d α β p ω), realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ)) =ᵐ[
        stdGaussianSeq d] fun ω ↦ ENNReal.ofReal ((Rk ω + Φk ω) ^ 2) := by
      filter_upwards [hdecomp_ae] with ω hω
      rw [hω, ← ofReal_norm_eq_enorm', ← ENNReal.ofReal_pow (norm_nonneg _),
        Real.norm_eq_abs, sq_abs]
    have hint_sum2 : Integrable (fun ω ↦ (Rk ω + Φk ω) ^ 2) (stdGaussianSeq d) := by
      simpa [Real.norm_eq_abs, sq_abs] using hsum_mem.integrable_norm_pow (by norm_num)
    rw [lintegral_congr_ae hae2,
      ← ofReal_integral_eq_lintegral_ofReal hint_sum2
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
  rw [hlin_eq]
  exact ENNReal.ofReal_le_ofReal hint_sq

private lemma secondCountableTopology_torusL2' (d : ℕ) :
    SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := by
  have _ : TopologicalSpace.SeparableSpace (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) :=
    lp.separableSpace (by simp)
  have _ : TopologicalSpace.SeparableSpace
      (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
    ((realFourierBasis d).repr.symm.toHomeomorph.surjective.denseRange).separableSpace
      (realFourierBasis d).repr.symm.continuous
  exact UniformSpace.secondCountable_of_separable _

/-- Spectral characterization of the minimal average-case `L²` approximation error:
`e^{avg}(n, d) = (∑_{k ≥ n} λ_{d, k+1})^{1/2}`. -/
theorem minAvgCaseError_eq_spectralAvgErr {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n : ℕ) :
    minAvgCaseError α β p n d = spectralAvgErr α β p n d := by
  obtain ⟨e, he⟩ := exists_equiv_gevreyEig hd hα hβ hp
  have hsum_eig : Summable (gevreyEig d α β p) := summable_gevreyEig hd hα hβ hp
  have hinf_eq :
      (⨅ A : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
          (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n,
        eAvgCaseError d α β p A) =
      ENNReal.ofReal (spectralAvgErr α β p n d) := by
    apply le_antisymm
    · let recov : (Fin n → ℝ) → Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))) :=
        fun y ↦ ∑ i : Fin n, y i • realFourierBasis d (e i.1)
      have hrecov_cont : Continuous recov := by fun_prop
      have hrecov_meas :
          @Measurable (Fin n → ℝ) (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d))))
            inferInstance (borel _) recov := by
        let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
        have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
        exact hrecov_cont.measurable
      let Astar : NonadaptiveAlg C(UnitAddTorus (Fin d), ℝ)
          (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) n :=
        { info := fun i ↦ (innerSL ℝ (realFourierBasis d (e i.1))).comp (appEmbed d)
          recover := recov
          measurable_recover := hrecov_meas }
      refine (iInf_le _ Astar).trans ?_
      rw [eAvgCaseError_def]
      have hint_sq : ∫⁻ f, ‖appEmbed d f - Astar.eval f‖ₑ ^ (2 : ℕ)
          ∂(gevreyGaussianMeasure d α β p) =
          ENNReal.ofReal (∑' j : ℕ, gevreyEig d α β p (n + j)) := by
        have hpt : ∀ f : C(UnitAddTorus (Fin d), ℝ),
            ‖appEmbed d f - Astar.eval f‖ₑ ^ (2 : ℕ) =
              ∑' j : ℕ, ‖⟪appEmbed d f, realFourierBasis d (e (n + j))⟫_ℝ‖ₑ ^ (2 : ℕ) := by
          intro f
          have hcoord : ∀ m : ℕ,
              ⟪appEmbed d f - Astar.eval f, realFourierBasis d (e m)⟫_ℝ =
                if m < n then 0 else ⟪appEmbed d f, realFourierBasis d (e m)⟫_ℝ := by
            intro m
            rw [inner_sub_left]
            have hA : ⟪Astar.eval f, realFourierBasis d (e m)⟫_ℝ =
                if m < n then ⟪appEmbed d f, realFourierBasis d (e m)⟫_ℝ else 0 := by
              simp only [Astar, NonadaptiveAlg.eval_apply, recov, ContinuousLinearMap.comp_apply,
                innerSL_apply_apply, sum_inner, inner_smul_left, RCLike.conj_to_real]
              by_cases hm : m < n
              · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, Finset.sum_eq_single ⟨m, hm⟩]
                · rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e m) (e m)]
                  simp only [↓reduceIte, mul_one]
                  rw [real_inner_comm]
                · intro i _ hi
                  have hne : e i.1 ≠ e m := fun h' ↦ hi (Fin.ext (e.injective h'))
                  rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e i.1) (e m),
                    ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
                · intro hmem; exact absurd (Finset.mem_univ _) hmem
              · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
                refine Finset.sum_eq_zero fun i _ ↦ ?_
                have hne : e i.1 ≠ e m := fun h' ↦ hm (by have := e.injective h'; omega)
                rw [orthonormal_iff_ite.mp (realFourierBasis d).orthonormal (e i.1) (e m),
                  ite_eq_right_iff.mpr fun h' ↦ absurd h' hne, mul_zero]
            rw [hA]
            split_ifs <;> ring
          have hreal_sum : Summable fun m : ℕ ↦
              (⟪appEmbed d f - Astar.eval f, realFourierBasis d (e m)⟫_ℝ) ^ 2 := by
            have h1 := ((realFourierBasis d).hasSum_inner_mul_inner
              (appEmbed d f - Astar.eval f) (appEmbed d f - Astar.eval f)).summable
            exact (h1.congr fun k ↦ by
              rw [real_inner_comm (appEmbed d f - Astar.eval f) (realFourierBasis d k),
                ← sq]).comp_injective e.injective
          have hreal_eq : ‖appEmbed d f - Astar.eval f‖ ^ 2 =
              ∑' j : ℕ, (⟪appEmbed d f, realFourierBasis d (e (n + j))⟫_ℝ) ^ 2 := by
            rw [norm_sq_L2_eq_tsum_realFourier, ← e.tsum_eq, ← hreal_sum.sum_add_tsum_nat_add n]
            have h0 : ∑ m ∈ Finset.range n,
                (⟪appEmbed d f - Astar.eval f, realFourierBasis d (e m)⟫_ℝ) ^ 2 = 0 :=
              Finset.sum_eq_zero fun m hm ↦ by
                rw [hcoord m, ite_eq_left (Finset.mem_range.mp hm), zero_pow (by norm_num)]
            rw [h0, zero_add]
            refine tsum_congr fun j ↦ ?_
            have hge : ¬ (j + n < n) := by omega
            rw [hcoord (j + n), ite_eq_right hge, add_comm]
          have htail_sum : Summable fun j : ℕ ↦
              (⟪appEmbed d f, realFourierBasis d (e (n + j))⟫_ℝ) ^ 2 := by
            refine (hreal_sum.comp_injective (add_right_injective n)).congr fun j ↦ ?_
            dsimp only [Function.comp_def]
            have hge : ¬ (n + j < n) := by omega
            rw [hcoord (n + j), ite_eq_right hge]
          rw [← ofReal_norm_eq_enorm', ← ENNReal.ofReal_pow (norm_nonneg _), hreal_eq,
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) htail_sum]
          refine tsum_congr fun j ↦ ?_
          rw [← ofReal_norm_eq_enorm', ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
            sq_abs]
        simp_rw [hpt]
        have hmeas_j : ∀ j : ℕ, AEMeasurable
            (fun f : C(UnitAddTorus (Fin d), ℝ) ↦
              ‖⟪appEmbed d f, realFourierBasis d (e (n + j))⟫_ℝ‖ₑ ^ (2 : ℕ))
            (gevreyGaussianMeasure d α β p) := fun j ↦
          ((((innerSL ℝ (realFourierBasis d (e (n + j)))).comp
            (appEmbed d)).continuous.measurable.eNorm.pow_const 2).aemeasurable.congr
            (Filter.Eventually.of_forall fun f ↦ by
              dsimp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
              rw [real_inner_comm]))
        rw [lintegral_tsum hmeas_j]
        have hterm : ∀ j : ℕ, ∫⁻ f, ‖⟪appEmbed d f, realFourierBasis d (e (n + j))⟫_ℝ‖ₑ ^ (2 : ℕ)
            ∂(gevreyGaussianMeasure d α β p) = ENNReal.ofReal (gevreyEig d α β p (n + j)) := by
          intro j
          have hmj := hmeas_j j
          rw [gevreyGaussianMeasure_def] at hmj ⊢
          rw [lintegral_map' hmj (aemeasurable_karhunenLoeveC hα hβ hp)]
          have hae : (fun ω ↦ ‖⟪appEmbed d (karhunenLoeveC d α β p ω),
              realFourierBasis d (e (n + j))⟫_ℝ‖ₑ ^ (2 : ℕ)) =ᵐ[stdGaussianSeq d]
              fun ω ↦ ENNReal.ofReal (gevreyEig d α β p (n + j) * (ω (e (n + j))) ^ 2) := by
            filter_upwards [inner_appEmbed_karhunenLoeveC_ae hα hβ hp (e (n + j))] with ω hω
            rw [hω, ← ofReal_norm_eq_enorm', ← ENNReal.ofReal_pow (norm_nonneg _),
              Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (gevreyWeight_nonneg _ _ _ _),
              he (n + j)]
          have hint_coord : Integrable (fun ω : (Fin d → ℤ) → ℝ ↦ (ω (e (n + j))) ^ 2)
              (stdGaussianSeq d) := by
            simpa [Real.norm_eq_abs, sq_abs] using
              (coord_memLp_two d (e (n + j))).integrable_norm_pow (by norm_num)
          rw [lintegral_congr_ae hae,
            ← ofReal_integral_eq_lintegral_ofReal (hint_coord.const_mul _)
              (Filter.Eventually.of_forall fun _ ↦
                mul_nonneg (gevreyEig_nonneg d hβ.le _) (sq_nonneg _)),
            integral_const_mul, coord_integral_sq, mul_one]
        simp_rw [hterm]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ gevreyEig_nonneg d hβ.le (n + j))
          (hsum_eig.comp_injective (add_right_injective n))).symm
      rw [hint_sq, ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ gevreyEig_nonneg d hβ.le _)
        (by norm_num : (0 : ℝ) ≤ 1 / 2), ← Real.sqrt_eq_rpow, ← spectralAvgErr_def]
    · refine le_iInf fun A ↦ ?_
      rw [eAvgCaseError_def]
      by_cases htop : ∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ)
          ∂(gevreyGaussianMeasure d α β p) = ⊤
      · rw [htop, ENNReal.top_rpow_of_pos (by norm_num)]; exact le_top
      have hfin : ∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ)
          ∂(gevreyGaussianMeasure d α β p) < ⊤ := lt_top_iff_ne_top.mpr htop
      let u : Fin n → lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := fun i ↦ dualKLVec hα hβ hp (A.info i)
      let W : Submodule ℝ (lp (fun _ : Fin d → ℤ ↦ ℝ) 2) := Submodule.span ℝ (Set.range u)
      have hW_fd : FiniteDimensional ℝ W :=
        FiniteDimensional.span_of_finite ℝ (Set.finite_range u)
      set r : ℕ := Module.finrank ℝ W
      have hr_le : r ≤ n := by
        classical
        have hcard : (Set.range u).Finite := Set.finite_range u
        let _ := hcard.fintype
        calc r = Module.finrank ℝ W := rfl
          _ ≤ (Set.range u).toFinset.card := by
              simpa [Set.toFinset_card] using finrank_span_le_card (Set.range u)
          _ ≤ (Finset.univ.image u).card := by
              refine Finset.card_le_card fun x hx ↦ ?_
              rcases Set.mem_toFinset.mp hx with ⟨i, rfl⟩
              exact Finset.mem_image_of_mem u (Finset.mem_univ i)
          _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
          _ = n := Finset.card_fin n
      let bW : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
      let v : Fin r → lp (fun _ : Fin d → ℤ ↦ ℝ) 2 := fun m ↦ (bW m).1
      have hv_orth : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro m₁ m₂
        exact orthonormal_iff_ite.mp bW.orthonormal m₁ m₂
      let Mmat : (Fin r → ℝ) → (Fin n → ℝ) :=
        fun z i ↦ ∑ m : Fin r, ⟪v m, u i⟫_ℝ * z m
      have hMmat_meas : Measurable Mmat :=
        measurable_pi_iff.mpr fun i ↦
          Finset.measurable_sum _ fun m _ ↦ measurable_const.mul (measurable_pi_apply m)
      have hinfo_ae : (fun ω i ↦ A.info i (karhunenLoeveC d α β p ω)) =ᵐ[stdGaussianSeq d]
          fun ω ↦ Mmat (fun m ↦ (gaussIso d (v m) : ((Fin d → ℤ) → ℝ) → ℝ) ω) := by
        have hcoord_ae : ∀ i : Fin n,
            (fun ω ↦ A.info i (karhunenLoeveC d α β p ω)) =ᵐ[stdGaussianSeq d]
              fun ω ↦ Mmat (fun m ↦ (gaussIso d (v m) : ((Fin d → ℤ) → ℝ) → ℝ) ω) i := by
          intro i
          have hui : u i = ∑ m : Fin r, ⟪v m, u i⟫_ℝ • v m := by
            have := bW.sum_repr ⟨u i, Submodule.subset_span ⟨i, rfl⟩⟩
            have hval := congrArg Subtype.val this
            simpa [v, bW.repr_apply_apply] using hval.symm
          have hgi : gaussIso d (u i) = ∑ m : Fin r, ⟪v m, u i⟫_ℝ • gaussIso d (v m) := by
            conv_lhs => rw [hui]
            simp only [map_sum, map_smul]
          filter_upwards [dual_karhunenLoeveC_ae_eq_gaussIso hα hβ hp (A.info i),
            Lp.coeFn_finsetSum Finset.univ (fun m : Fin r ↦ ⟪v m, u i⟫_ℝ • gaussIso d (v m)),
            (ae_ball_iff (Finset.univ : Finset (Fin r)).countable_toSet).mpr fun m _ ↦
              Lp.coeFn_smul ⟪v m, u i⟫_ℝ (gaussIso d (v m))] with ω h1 h2 h3
          rw [h1, hgi, h2, Finset.sum_apply]
          exact Finset.sum_congr rfl fun m hm ↦ by
            rw [h3 m hm, Pi.smul_apply, smul_eq_mul]
        filter_upwards [(ae_ball_iff (Set.to_countable (Set.univ : Set (Fin n)))).mpr
          fun i _ ↦ hcoord_ae i] with ω hω
        ext i
        exact hω i (Set.mem_univ i)
      have hmeas_norm : AEMeasurable
          (fun f : C(UnitAddTorus (Fin d), ℝ) ↦ ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ))
          (gevreyGaussianMeasure d α β p) := by
        let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
        have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
        have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
          secondCountableTopology_torusL2' d
        have hA_meas : Measurable (fun f : C(UnitAddTorus (Fin d), ℝ) ↦ A.eval f) := by
          simpa only [Function.comp_def, ← NonadaptiveAlg.eval_apply] using
            A.measurable_recover.comp
              (measurable_pi_iff.mpr fun i ↦ (A.info i).continuous.measurable)
        exact (((appEmbed d).continuous.measurable.sub hA_meas).eNorm.pow_const 2).aemeasurable
      have hpull : ∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ)
          ∂(gevreyGaussianMeasure d α β p) =
          ∫⁻ ω, ‖appEmbed d (karhunenLoeveC d α β p ω) -
            A.eval (karhunenLoeveC d α β p ω)‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) := by
        have hmn := hmeas_norm
        rw [gevreyGaussianMeasure_def] at hmn ⊢
        exact lintegral_map' hmn (aemeasurable_karhunenLoeveC hα hβ hp)
      have hpull_fin : ∫⁻ ω, ‖appEmbed d (karhunenLoeveC d α β p ω) -
          A.eval (karhunenLoeveC d α β p ω)‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) < ⊤ :=
        hpull ▸ hfin
      have hmode_meas : ∀ k : Fin d → ℤ,
          AEMeasurable (fun ω ↦
            ‖⟪appEmbed d (karhunenLoeveC d α β p ω) - A.eval (karhunenLoeveC d α β p ω),
              realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ)) (stdGaussianSeq d) := by
        intro k
        let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := borel _
        have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) := ⟨rfl⟩
        have : SecondCountableTopology (Lp ℝ 2 (volume : Measure (UnitAddTorus (Fin d)))) :=
          secondCountableTopology_torusL2' d
        have hA_meas : Measurable (fun f : C(UnitAddTorus (Fin d), ℝ) ↦ A.eval f) := by
          simpa only [Function.comp_def, ← NonadaptiveAlg.eval_apply] using
            A.measurable_recover.comp
              (measurable_pi_iff.mpr fun i ↦ (A.info i).continuous.measurable)
        have hinner_meas : Measurable (fun f : C(UnitAddTorus (Fin d), ℝ) ↦
            ⟪appEmbed d f - A.eval f, realFourierBasis d k⟫_ℝ) := by
          have : (fun f : C(UnitAddTorus (Fin d), ℝ) ↦
              ⟪appEmbed d f - A.eval f, realFourierBasis d k⟫_ℝ) =
              fun f ↦ (innerSL ℝ (realFourierBasis d k)) (appEmbed d f - A.eval f) := by
            ext f; dsimp only [innerSL_apply_apply]; rw [real_inner_comm]
          rw [this]
          exact (innerSL ℝ (realFourierBasis d k)).continuous.measurable.comp
            ((appEmbed d).continuous.measurable.sub hA_meas)
        exact ((hinner_meas.eNorm.pow_const 2).comp_aemeasurable
          (aemeasurable_karhunenLoeveC hα hβ hp))
      have htsum_eq : ∫⁻ ω, ‖appEmbed d (karhunenLoeveC d α β p ω) -
          A.eval (karhunenLoeveC d α β p ω)‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) =
          ∑' k : Fin d → ℤ, ∫⁻ ω,
            ‖⟪appEmbed d (karhunenLoeveC d α β p ω) - A.eval (karhunenLoeveC d α β p ω),
              realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) := by
        simp_rw [enorm_sq_L2_eq_tsum_realFourier]
        exact lintegral_tsum hmode_meas
      have hmode_lb : ∀ k : Fin d → ℤ,
          ENNReal.ofReal (gevreyWeight α β p k * (1 - ∑ m : Fin r, (v m k) ^ 2)) ≤
            ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) - A.eval (karhunenLoeveC d α β p ω),
              realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ) ∂(stdGaussianSeq d) := by
        intro k
        have hlt_k : ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
            A.eval (karhunenLoeveC d α β p ω), realFourierBasis d k⟫_ℝ‖ₑ ^ (2 : ℕ)
            ∂(stdGaussianSeq d) < ⊤ := by
          refine lt_of_le_of_lt ?_ hpull_fin
          rw [htsum_eq]
          exact le_tsum (fun k' ↦ ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
            A.eval (karhunenLoeveC d α β p ω), realFourierBasis d k'⟫_ℝ‖ₑ ^ (2 : ℕ)
            ∂(stdGaussianSeq d)) k
        exact mode_sq_lower_bound hα hβ hp A v hv_orth Mmat hMmat_meas hinfo_ae k hlt_k
      let a : ℕ → ℝ := fun j ↦ ∑ m : Fin r, (v m (e j)) ^ 2
      have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have ha_le : ∀ j, a j ≤ 1 := fun j ↦ by
        have hsq := orthonormal_proj_sub_sq hv_orth (e j)
        have hnn : 0 ≤ ‖lp.single 2 (e j) (1 : ℝ) - ∑ m : Fin r, (v m (e j)) • v m‖ ^ 2 :=
          sq_nonneg _
        dsimp only [a]
        linarith
      have ha_sum_m : ∀ m : Fin r, Summable fun j : ℕ ↦ (v m (e j)) ^ 2 := fun m ↦ by
        have hm := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (v m).prop
        exact (by simpa [Real.norm_eq_abs, sq_abs] using hm :
          Summable fun k ↦ (v m k) ^ 2).comp_injective e.injective
      have ha_sum : Summable a := summable_sum fun m _ ↦ ha_sum_m m
      have ha_tot : (∑' j, a j) ≤ (n : ℝ) := by
        calc (∑' j, a j) = ∑ m : Fin r, ∑' j, (v m (e j)) ^ 2 :=
              Summable.tsum_finsetSum fun m _ ↦ ha_sum_m m
          _ = ∑ m : Fin r, ‖v m‖ ^ 2 := Finset.sum_congr rfl fun m _ ↦ by
              rw [e.tsum_eq (fun k ↦ (v m k) ^ 2)]
              simpa using tsum_sq_toℓ2_eq_norm_sq
                (⟨v m⟩ : GevreySpace d 1 1 1 zero_lt_one zero_lt_one zero_lt_one)
          _ = (r : ℝ) := by simp [hv_orth.1]
          _ ≤ (n : ℝ) := by exact_mod_cast hr_le
      have hky := kyFan_tail_le (gevreyEig_antitone d hβ.le) (gevreyEig_nonneg d hβ.le) hsum_eig
        ha_nn ha_le ha_sum ha_tot
      have hsum_wa : Summable fun j : ℕ ↦ gevreyEig d α β p j * (1 - a j) := by
        refine Summable.of_nonneg_of_le
          (fun j ↦ mul_nonneg (gevreyEig_nonneg d hβ.le j) (by linarith [ha_le j]))
          (fun j ↦ ?_) hsum_eig
        nlinarith [gevreyEig_nonneg d (α := α) (p := p) hβ.le j, ha_nn j]
      have hsq_lb : ENNReal.ofReal (∑' j : ℕ, gevreyEig d α β p (n + j)) ≤
          ∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ) ∂(gevreyGaussianMeasure d α β p) := by
        rw [hpull, htsum_eq, ← e.tsum_eq]
        calc ENNReal.ofReal (∑' j : ℕ, gevreyEig d α β p (n + j))
            ≤ ENNReal.ofReal (∑' j : ℕ, gevreyEig d α β p j * (1 - a j)) :=
              ENNReal.ofReal_le_ofReal hky
          _ = ∑' j : ℕ, ENNReal.ofReal (gevreyEig d α β p j * (1 - a j)) :=
              ENNReal.ofReal_tsum_of_nonneg
                (fun j ↦ mul_nonneg (gevreyEig_nonneg d hβ.le j) (by linarith [ha_le j])) hsum_wa
          _ ≤ ∑' j : ℕ, ∫⁻ ω, ‖⟪appEmbed d (karhunenLoeveC d α β p ω) -
                A.eval (karhunenLoeveC d α β p ω), realFourierBasis d (e j)⟫_ℝ‖ₑ ^ (2 : ℕ)
                ∂(stdGaussianSeq d) := by
              refine tsum_le_tsum fun j ↦ ?_
              rw [← he j]
              exact hmode_lb (e j)
      calc ENNReal.ofReal (spectralAvgErr α β p n d)
          = (ENNReal.ofReal (∑' j : ℕ, gevreyEig d α β p (n + j))) ^ (1 / 2 : ℝ) := by
            rw [spectralAvgErr_def, Real.sqrt_eq_rpow,
              ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ gevreyEig_nonneg d hβ.le _)
                (by norm_num)]
        _ ≤ (∫⁻ f, ‖appEmbed d f - A.eval f‖ₑ ^ (2 : ℕ)
              ∂(gevreyGaussianMeasure d α β p)) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow hsq_lb (by norm_num)
  rw [minAvgCaseError_def, hinf_eq, spectralAvgErr_def, ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]

/-- The minimal worst-case `L∞` approximation error on the complex Gevrey RKHS equals the
minimal average-case `L²` approximation error. -/
theorem minWorstCaseLInfError_eq_minAvgCaseError {d : ℕ} (hd : 1 ≤ d) {α β p : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hp : 0 < p) (n : ℕ) :
    minWorstCaseLInfError α β p hα hβ hp n d = minAvgCaseError α β p n d := by
  rw [minWorstCaseLInfError_eq_spectralAvgErr hd, minAvgCaseError_eq_spectralAvgErr hd hα hβ hp]

end Papers.arxiv_2412_14791
