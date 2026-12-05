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

public import PaperLib.Probability.Moments.SecondMomentMatrix
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic
public import TauCeti.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# General Positive-Semidefinite Bures–Wasserstein Formula and Gelbrich Lower Bound

Self-contained proofs of the positive-semidefinite multivariate Gaussian Bures–Wasserstein formula
and the Gelbrich quadratic Wasserstein lower bound via positive-definite regularization
`S + δ • 1` (`δ → 0⁺`) and continuity of the matrix square root:

1. **Matrix square root continuity**: `tendsto_cfc_sqrt_add_smul_one`.
2. **Bures–Wasserstein formula**: `wassersteinEDist_multivariateGaussian_self_add_smul_le`,
   `gaussianWassersteinSq_nonneg_of_posSemidef`,
   `wassersteinEDist_two_multivariateGaussian_of_posSemidef`,
   `wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef`,
   `wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef`,
   `gaussianWassersteinSq_comm`, and `gaussianWassersteinSq_self`.
3. **Gelbrich lower bound**: `posSemidef_fromBlocks_covMatrix_of_isCoupling`,
   `integral_norm_sub_sq_eq_of_isCoupling`, `gelbrich_le_integral_norm_sub_sq`,
   `gelbrich_sqrt_le_wassersteinEDist`, and `gelbrich_le_wassersteinEDist_toReal_sq`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

section MatrixSqrtContinuity

private lemma posSemidef_add_smul_one {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ) :
    (S + δ • (1 : Matrix ι ι ℝ)).PosSemidef :=
  hS.add (Matrix.PosSemidef.one.smul hδ)

private lemma posDef_add_smul_one {ι : Type*} [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (S + δ • (1 : Matrix ι ι ℝ)).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one.smul hδ).add_posSemidef hS

private lemma tendsto_add_smul_one {ι : Type*} [DecidableEq ι] (S : Matrix ι ι ℝ) :
    Tendsto (fun δ : ℝ ↦ S + δ • (1 : Matrix ι ι ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 S) := by
  have hc : Continuous (fun δ : ℝ ↦ S + δ • (1 : Matrix ι ι ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa only [zero_smul, add_zero] using
    (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- As `δ → 0⁺`, `CFC.sqrt (S + δ • 1)` converges to `CFC.sqrt S` for any positive-semidefinite
matrix `S`. -/
theorem tendsto_cfc_sqrt_add_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Tendsto (fun δ : ℝ ↦ CFC.sqrt (S + δ • (1 : Matrix ι ι ℝ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt S)) := by
  have hcont : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} := by
    have hcfc : ContinuousOn (cfc Real.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} :=
      (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono fun _ hA ↦ hA.isHermitian
    refine hcfc.congr fun A hA ↦ ?_
    exact (CFC.sqrt_eq_real_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA)).trans
      (cfcₙ_eq_cfc (a := A) (f := Real.sqrt))
  refine (hcont S hS).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_add_smul_one S, ?_⟩)
  exact Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ posSemidef_add_smul_one hS hδ.le

private lemma continuous_matrix_trace {ι : Type*} [Fintype ι] :
    Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) := by
  unfold Matrix.trace Matrix.diag; fun_prop

private lemma tendsto_gaussianWassersteinSq_of_tendsto {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F₁ F₂ : ℝ → Matrix ι ι ℝ} {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (hF₁ : Tendsto F₁ (𝓝[>] (0 : ℝ)) (𝓝 S₁)) (hF₂ : Tendsto F₂ (𝓝[>] (0 : ℝ)) (𝓝 S₂))
    (hP₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (F₁ δ).PosSemidef)
    (hP₂ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (F₂ δ).PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    Tendsto (fun δ : ℝ ↦ TauCeti.gaussianWassersteinSq m₁ m₂ (F₁ δ) (F₂ δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)) := by
  simp_rw [TauCeti.gaussianWassersteinSq_def]
  have hcont : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} := by
    have hcfc : ContinuousOn (cfc Real.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} :=
      (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono fun _ hA ↦ hA.isHermitian
    refine hcfc.congr fun A hA ↦ ?_
    exact (CFC.sqrt_eq_real_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA)).trans
      (cfcₙ_eq_cfc (a := A) (f := Real.sqrt))
  have hmul_psd : ∀ {A B : Matrix ι ι ℝ}, B.PosSemidef →
      (CFC.sqrt A * B * CFC.sqrt A).PosSemidef := fun {A B} hB ↦ by
    have hconj : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    simpa only [Matrix.mul_assoc, hconj] using hB.mul_mul_conjTranspose_same (CFC.sqrt A)
  have hsqrt1 : Tendsto (fun δ ↦ CFC.sqrt (F₁ δ)) (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt S₁)) :=
    (hcont S₁ hS₁).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hF₁, hP₁⟩)
  have hprod : Tendsto (fun δ ↦ CFC.sqrt (F₁ δ) * F₂ δ * CFC.sqrt (F₁ δ))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁)) :=
    (hsqrt1.mul hF₂).mul hsqrt1
  have hsqrt2 : Tendsto (fun δ ↦ CFC.sqrt (CFC.sqrt (F₁ δ) * F₂ δ * CFC.sqrt (F₁ δ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (CFC.sqrt (CFC.sqrt S₁ * S₂ * CFC.sqrt S₁))) :=
    (hcont _ (hmul_psd hS₂)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hprod, Eventually.mono hP₂ fun _ hδ ↦ hmul_psd hδ⟩)
  exact ((tendsto_const_nhds.add (continuous_matrix_trace.continuousAt.tendsto.comp hF₁)).add
    (continuous_matrix_trace.continuousAt.tendsto.comp hF₂)).sub
    (tendsto_const_nhds.mul (continuous_matrix_trace.continuousAt.tendsto.comp hsqrt2))

end MatrixSqrtContinuity

section GaussianBures

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posSemidef_fromBlocks_zero {α β : Type*} [Finite α] [Finite β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun z ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose]
    have hAt : Aᵀ = A := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have hBt : Bᵀ = B := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
    simp only [hAt, hBt, Matrix.transpose_zero]
  · simp only [star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec,
      Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_inl, Sum.elim_inr]
    have ha := hA.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
    have hb := hB.dotProduct_mulVec_nonneg (z ∘ Sum.inr)
    simp only [star_trivial, dotProduct, Function.comp_apply] at ha hb
    exact add_nonneg ha hb

/-- Adding isotropic noise `δ • 1` (`0 ≤ δ`) to the covariance of a multivariate Gaussian
shifts the law by at most `√(card ι * δ)` in the 2-Wasserstein distance. -/
theorem wassersteinEDist_multivariateGaussian_self_add_smul_le
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m S)
        (multivariateGaussian m (S + δ • 1)) ≤
      ENNReal.ofReal (Real.sqrt ((Fintype.card ι : ℝ) * δ)) := by
  let M := Matrix.fromBlocks S 0 0 (δ • (1 : Matrix ι ι ℝ))
  have hM : M.PosSemidef := posSemidef_fromBlocks_zero hS (Matrix.PosSemidef.one.smul hδ)
  let m0 : EuclideanSpace ℝ (ι ⊕ ι) := EuclideanSpace.sumEquivProd.symm (m, 0)
  let γ := multivariateGaussian m0 M
  let T : EuclideanSpace ℝ (ι ⊕ ι) → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι :=
    fun x ↦ ((EuclideanSpace.sumEquivProd x).1,
      (EuclideanSpace.sumEquivProd x).1 + (EuclideanSpace.sumEquivProd x).2)
  let plan := γ.map T
  have hT_meas : Measurable T := by fun_prop
  have hfst : plan.fst = multivariateGaussian m S := by
    rw [Measure.fst, Measure.map_map measurable_fst hT_meas]
    change γ.map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian m0 hM Sum.inl]
    exact congrArg₂ multivariateGaussian rfl rfl
  have hsnd : plan.snd = multivariateGaussian m (S + δ • 1) := by
    have hsnd_fun : (Prod.snd ∘ T) =
        fun x ↦ (Matrix.fromCols (1 : Matrix ι ι ℝ) 1).toEuclideanLin x + 0 := by
      ext x i; simp [T, Matrix.fromCols_mulVec]
    have hcov : Matrix.fromCols (1 : Matrix ι ι ℝ) 1 * M *
        (Matrix.fromCols (1 : Matrix ι ι ℝ) 1).transpose = S + δ • 1 := by
      ext i j
      simp only [M, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromCols_apply_inl,
        Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.transpose_apply,
        Matrix.one_apply, Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      simp [Finset.sum_ite_eq, Finset.sum_ite_eq']
    have hm_eq : (Matrix.fromCols (1 : Matrix ι ι ℝ) 1).toEuclideanLin m0 + 0 = m := by
      ext i; simp [m0, Matrix.fromCols_mulVec]
    rw [Measure.snd, Measure.map_map measurable_snd hT_meas, hsnd_fun,
      TauCeti.Probability.map_affine_multivariateGaussian m0 hM _ 0, hm_eq, hcov]
  have hplan : TauCeti.IsCoupling plan (multivariateGaussian m S)
      (multivariateGaussian m (S + δ • 1)) := ⟨hfst, hsnd⟩
  have hrpow : TauCeti.wassersteinEDist 2 (multivariateGaussian m S)
      (multivariateGaussian m (S + δ • 1)) ^ (2 : ℝ) ≤
      ENNReal.ofReal ((Fintype.card ι : ℝ) * δ) := by
    refine (TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
      ENNReal.ofNat_ne_top hplan).trans ?_
    rw [ENNReal.toReal_ofNat,
      lintegral_map' (measurable_edist.pow_const (2 : ℝ)).aemeasurable hT_meas.aemeasurable]
    have hlaw2 : γ.map (fun x ↦ (EuclideanSpace.sumEquivProd x).2) =
        multivariateGaussian 0 (δ • 1) := by
      change γ.map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) = _
      rw [TauCeti.Probability.map_comp_multivariateGaussian m0 hM Sum.inr]
      exact congrArg₂ multivariateGaussian rfl rfl
    have hlin : ∫⁻ x, edist (T x).1 (T x).2 ^ (2 : ℝ) ∂γ =
        ∫⁻ y : EuclideanSpace ℝ ι, ‖y‖ₑ ^ (2 : ℝ) ∂(multivariateGaussian 0 (δ • 1)) := by
      rw [← hlaw2, lintegral_map' (by fun_prop) (by fun_prop)]
      exact lintegral_congr fun x ↦ by simp [T, eDist_eq_eNorm_sub]
    have hcov2 := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
      (multivariateGaussian (0 : EuclideanSpace ℝ ι) (δ • 1)) IsGaussian.memLp_two_id 0
    simp only [sub_zero, integral_id_multivariateGaussian, norm_zero, zero_pow two_ne_zero,
      zero_add, TauCeti.Probability.covMatrix_multivariateGaussian _
        (Matrix.PosSemidef.one.smul hδ), Matrix.trace_smul, Matrix.trace_one, smul_eq_mul,
      mul_comm δ] at hcov2
    have hint : Integrable (fun y : EuclideanSpace ℝ ι ↦ ‖y‖ ^ 2)
        (multivariateGaussian 0 (δ • 1)) :=
      (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 (δ • 1))).norm.integrable_sq
    rw [hlin, ← hcov2, ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    exact le_of_eq (lintegral_congr fun y ↦ by
      rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)])
  calc
    TauCeti.wassersteinEDist 2 (multivariateGaussian m S)
        (multivariateGaussian m (S + δ • 1)) =
        (TauCeti.wassersteinEDist 2 (multivariateGaussian m S)
          (multivariateGaussian m (S + δ • 1)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) * δ) ^ (1 / 2 : ℝ) :=
      ENNReal.rpow_le_rpow hrpow (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt ((Fintype.card ι : ℝ) * δ)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hδ) (by norm_num),
        Real.sqrt_eq_rpow]

/-- The Bures–Wasserstein squared distance expression is nonnegative for all positive-semidefinite
covariance matrices `S₁, S₂`. -/
theorem gaussianWassersteinSq_nonneg_of_posSemidef
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    0 ≤ TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  have htend := tendsto_gaussianWassersteinSq_of_tendsto hS₁ hS₂ (tendsto_add_smul_one S₁)
    tendsto_const_nhds
    (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ posSemidef_add_smul_one hS₁ hδ.le)
    (Eventually.of_forall fun _ ↦ hS₂) m₁ m₂
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  exact TauCeti.gaussianWassersteinSq_nonneg (posDef_add_smul_one hS₁ hδ) hS₂ m₁ m₂

/-- The quadratic Wasserstein distance between any two multivariate Gaussian laws with
positive-semidefinite covariance matrices equals the square root of `gaussianWassersteinSq`. -/
theorem wassersteinEDist_two_multivariateGaussian_of_posSemidef
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) =
      ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)) := by
  let μ₁ := multivariateGaussian m₁ S₁; let μ₂ := multivariateGaussian m₂ S₂
  let g : ℝ → ℝ≥0∞ := fun δ ↦
    ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ (S₁ + δ • 1) S₂))
  let e : ℝ → ℝ≥0∞ := fun δ ↦ ENNReal.ofReal (Real.sqrt ((Fintype.card ι : ℝ) * δ))
  have hg : Tendsto g (𝓝[>] (0 : ℝ))
      (𝓝 (ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂)))) :=
    (ENNReal.continuous_ofReal.comp Real.continuous_sqrt).continuousAt.tendsto.comp
      (tendsto_gaussianWassersteinSq_of_tendsto hS₁ hS₂ (tendsto_add_smul_one S₁)
        tendsto_const_nhds
        (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ posSemidef_add_smul_one hS₁ hδ.le)
        (Eventually.of_forall fun _ ↦ hS₂) m₁ m₂)
  have he : Tendsto e (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous e := ENNReal.continuous_ofReal.comp
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id))
    simpa only [e, mul_zero, Real.sqrt_zero, ENNReal.ofReal_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine le_antisymm ?_ ?_
  · simpa only [zero_add] using ge_of_tendsto (he.add hg)
      (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦
        (TauCeti.wassersteinEDist_triangle (p := 2) measurable_edist one_le_two
          μ₁ (multivariateGaussian m₁ (S₁ + δ • 1)) μ₂).trans
          (add_le_add (wassersteinEDist_multivariateGaussian_self_add_smul_le m₁ hS₁ hδ.le)
            (le_of_eq (TauCeti.wassersteinEDist_two_multivariateGaussian
              (posDef_add_smul_one hS₁ hδ) hS₂ m₁ m₂))))
  · simpa only [zero_add] using le_of_tendsto_of_tendsto hg (he.add tendsto_const_nhds)
      (Eventually.mono self_mem_nhdsWithin fun δ hδ ↦ by
        have h1 := wassersteinEDist_multivariateGaussian_self_add_smul_le m₁ hS₁ hδ.le
        rw [TauCeti.wassersteinEDist_comm measurable_edist] at h1
        exact (le_of_eq (TauCeti.wassersteinEDist_two_multivariateGaussian
          (posDef_add_smul_one hS₁ hδ) hS₂ m₁ m₂).symm).trans
          ((TauCeti.wassersteinEDist_triangle (p := 2) measurable_edist one_le_two
            (multivariateGaussian m₁ (S₁ + δ • 1)) μ₁ μ₂).trans (add_le_add h1 le_rfl)))

/-- The squared 2-Wasserstein distance between any two positive-semidefinite multivariate
Gaussian laws equals `ENNReal.ofReal (gaussianWassersteinSq m₁ m₂ S₁ S₂)`. -/
theorem wassersteinEDist_two_multivariateGaussian_rpow_two_of_posSemidef
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ^
        (2 : ℝ) =
      ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂) := by
  rw [wassersteinEDist_two_multivariateGaussian_of_posSemidef hS₁ hS₂ m₁ m₂,
    ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) zero_le_two, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂)]
  norm_num

/-- Real-valued squared 2-Wasserstein distance formula for general positive-semidefinite
multivariate Gaussian laws. -/
theorem wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    (TauCeti.wassersteinEDist 2 (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ^
        2 =
      TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ := by
  rw [wassersteinEDist_two_multivariateGaussian_of_posSemidef hS₁ hS₂ m₁ m₂,
    ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
    Real.sq_sqrt (gaussianWassersteinSq_nonneg_of_posSemidef hS₁ hS₂ m₁ m₂)]

/-- Symmetry of `gaussianWassersteinSq` on positive-semidefinite covariance matrices. -/
theorem gaussianWassersteinSq_comm
    {S₁ S₂ : Matrix ι ι ℝ} (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    (m₁ m₂ : EuclideanSpace ℝ ι) :
    TauCeti.gaussianWassersteinSq m₁ m₂ S₁ S₂ = TauCeti.gaussianWassersteinSq m₂ m₁ S₂ S₁ := by
  rw [← wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₁ hS₂ m₁ m₂,
    ← wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₂ hS₁ m₂ m₁,
    TauCeti.wassersteinEDist_comm measurable_edist]

/-- The Bures–Wasserstein squared distance from any positive-semidefinite Gaussian parameter pair
to itself vanishes. -/
theorem gaussianWassersteinSq_self
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (m : EuclideanSpace ℝ ι) :
    TauCeti.gaussianWassersteinSq m m S S = 0 := by
  rw [← wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS hS m m,
    TauCeti.wassersteinEDist_self, ENNReal.toReal_zero, zero_pow two_ne_zero]

end GaussianBures

section GelbrichBound

private lemma integrable_coord_of_memLp {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {X : Ω → EuclideanSpace ℝ ι} (hX : MemLp X 2 μ)
    (i : ι) :
    Integrable (fun ω ↦ X ω i) μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hX.integrable one_le_two)

private lemma secondMomentMatrix_sub_integral_eq {ι : Type*} [Fintype ι]
    {plan : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {μ : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ]
    {p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hp : MeasurePreserving p plan μ) (hμ : MemLp id 2 μ) :
    let Z := fun z ↦ p z - ∫ x, x ∂μ
    MemLp Z 2 plan ∧ ∫ z, Z z ∂plan = 0 ∧ secondMomentMatrix plan Z = TauCeti.covMatrix μ := by
  have : IsProbabilityMeasure plan :=
    ⟨by rw [← Set.preimage_univ (f := p), hp.measure_preimage MeasurableSet.univ.nullMeasurableSet,
      measure_univ]⟩
  have hp_mem : MemLp p 2 plan := hμ.comp_measurePreserving hp
  set Z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun z ↦ p z - ∫ x, x ∂μ
  have hZ : MemLp Z 2 plan := hp_mem.sub (memLp_const _)
  have hmZ : ∫ z, Z z ∂plan = 0 := by
    have hp_int : ∫ z, p z ∂plan = ∫ x, x ∂μ := by
      have hμ_ae := hμ.aestronglyMeasurable
      rw [← hp.map_eq] at hμ_ae ⊢
      exact (integral_map hp.measurable.aemeasurable hμ_ae).symm
    rw [integral_sub (hp_mem.integrable one_le_two) (integrable_const _), hp_int,
      integral_const, probReal_univ, one_smul, sub_self]
  have hZZ : secondMomentMatrix plan Z = TauCeti.covMatrix μ := by
    rw [secondMomentMatrix_eq_crossSecondMomentMatrix_self,
      crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hZ hZ, hmZ]
    have hcov : crossCovMatrix plan Z Z = TauCeti.covMatrix μ := by
      rw [← hp.map_eq, ← crossCovMatrix_self_eq_covMatrix_map hp.measurable.aemeasurable]
      ext i j
      simp only [crossCovMatrix_apply, Z, PiLp.sub_apply]
      rw [covariance_sub_const_left (integrable_coord_of_memLp hp_mem i) _,
        covariance_sub_const_right (integrable_coord_of_memLp hp_mem j) _]
    ext i j; simp [hcov]
  exact ⟨hZ, hmZ, hZZ⟩

private lemma coupling_centered_moments {ι : Type*} [Fintype ι]
    {plan : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {μ ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hplan : TauCeti.IsCoupling plan μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    let X := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - ∫ x, x ∂μ
    let Y := fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.2 - ∫ y, y ∂ν
    MemLp X 2 plan ∧ MemLp Y 2 plan ∧
      secondMomentMatrix plan X = TauCeti.covMatrix μ ∧
      secondMomentMatrix plan Y = TauCeti.covMatrix ν ∧
      crossSecondMomentMatrix plan X Y = crossCovMatrix plan Prod.fst Prod.snd ∧
      crossSecondMomentMatrix plan Y X = (crossCovMatrix plan Prod.fst Prod.snd)ᵀ := by
  have : IsProbabilityMeasure plan := hplan.isProbabilityMeasure
  obtain ⟨hX, hmX, hXX⟩ := secondMomentMatrix_sub_integral_eq hplan.measurePreserving_fst hμ
  obtain ⟨hY, hmY, hYY⟩ := secondMomentMatrix_sub_integral_eq hplan.measurePreserving_snd hν
  have hfst_mem : MemLp Prod.fst 2 plan := hμ.comp_measurePreserving hplan.measurePreserving_fst
  have hsnd_mem : MemLp Prod.snd 2 plan := hν.comp_measurePreserving hplan.measurePreserving_snd
  have hcross : crossSecondMomentMatrix plan (fun z ↦ z.1 - ∫ x, x ∂μ)
      (fun z ↦ z.2 - ∫ y, y ∂ν) = crossCovMatrix plan Prod.fst Prod.snd := by
    rw [crossSecondMomentMatrix_eq_crossCovMatrix_add_outer hX hY, hmX, hmY]
    ext i j
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, PiLp.zero_apply, mul_zero, add_zero,
      crossCovMatrix_apply, PiLp.sub_apply]
    rw [covariance_sub_const_left (integrable_coord_of_memLp hfst_mem i) _,
      covariance_sub_const_right (integrable_coord_of_memLp hsnd_mem j) _]
  have hYX : crossSecondMomentMatrix plan (fun z ↦ z.2 - ∫ y, y ∂ν)
      (fun z ↦ z.1 - ∫ x, x ∂μ) = (crossCovMatrix plan Prod.fst Prod.snd)ᵀ := by
    rw [← crossSecondMomentMatrix_transpose, hcross]
  exact ⟨hX, hY, hXX, hYY, hcross, hYX⟩

/-- The joint covariance block matrix of any square-integrable coupling is positive semidefinite. -/
theorem posSemidef_fromBlocks_covMatrix_of_isCoupling {ι : Type*} [Fintype ι]
    {plan : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {μ ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hplan : TauCeti.IsCoupling plan μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    (Matrix.fromBlocks (TauCeti.covMatrix μ) (crossCovMatrix plan Prod.fst Prod.snd)
      (crossCovMatrix plan Prod.fst Prod.snd)ᵀ (TauCeti.covMatrix ν)).PosSemidef := by
  obtain ⟨hX, hY, hXX, hYY, hcross, hYX⟩ := coupling_centered_moments hplan hμ hν
  have hpsd := ProbabilityTheory.posSemidef_fromBlocks_secondMoment hX hY
  rwa [hXX, hYY, hcross, hYX] at hpsd

/-- Exact decomposition of the squared transport cost of a coupling in terms of means,
marginal covariance traces, and the cross-covariance trace. -/
theorem integral_norm_sub_sq_eq_of_isCoupling {ι : Type*} [Fintype ι]
    {plan : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {μ ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hplan : TauCeti.IsCoupling plan μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan =
      ‖(∫ x, x ∂μ) - (∫ y, y ∂ν)‖ ^ 2 +
        (TauCeti.covMatrix μ).trace + (TauCeti.covMatrix ν).trace -
        2 * (crossCovMatrix plan Prod.fst Prod.snd).trace := by
  classical
  have : IsProbabilityMeasure plan := hplan.isProbabilityMeasure
  have hfst_mem : MemLp Prod.fst 2 plan := hμ.comp_measurePreserving hplan.measurePreserving_fst
  have hsnd_mem : MemLp Prod.snd 2 plan := hν.comp_measurePreserving hplan.measurePreserving_snd
  have hcenter := integral_norm_sub_sq_eq_norm_integral_sub_sq_add_centered hfst_mem hsnd_mem
  rw [show ∫ z, z.1 ∂plan = ∫ x, x ∂μ from
      by simpa only [id_eq] using hplan.integral_comp_fst hμ.aestronglyMeasurable,
    show ∫ z, z.2 ∂plan = ∫ y, y ∂ν from
      by simpa only [id_eq] using hplan.integral_comp_snd hν.aestronglyMeasurable] at hcenter
  obtain ⟨hX, hY, hXX, hYY, _, hYX⟩ := coupling_centered_moments hplan hμ hν
  have hexp := integral_norm_mulVec_sub_sq hX hY (1 : Matrix ι ι ℝ) (1 : Matrix ι ι ℝ)
  rw [hXX, hYY, hYX] at hexp
  simp only [Matrix.toLpLin_one, LinearMap.id_apply, Matrix.transpose_one, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_transpose] at hexp
  rw [hcenter, hexp]; ring

private lemma isCoupling_map_sumEquivProd_gaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ C : Matrix ι ι ℝ}
    (hM : (Matrix.fromBlocks S₁ C Cᵀ S₂).PosSemidef) :
    let m0 := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
    let γ := (multivariateGaussian m0 (Matrix.fromBlocks S₁ C Cᵀ S₂)).map
      EuclideanSpace.sumEquivProd
    TauCeti.IsCoupling γ (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂) ∧
      crossCovMatrix γ Prod.fst Prod.snd = C := by
  set m0 := EuclideanSpace.sumEquivProd.symm (m₁, m₂)
  set M := Matrix.fromBlocks S₁ C Cᵀ S₂
  set γ := (multivariateGaussian m0 M).map EuclideanSpace.sumEquivProd
  have hfst : γ.fst = multivariateGaussian m₁ S₁ := by
    rw [Measure.fst,
      Measure.map_map measurable_fst EuclideanSpace.sumEquivProd.continuous.measurable]
    change (multivariateGaussian m0 M).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inl i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian m0 hM Sum.inl]
    exact congrArg₂ multivariateGaussian rfl rfl
  have hsnd : γ.snd = multivariateGaussian m₂ S₂ := by
    rw [Measure.snd,
      Measure.map_map measurable_snd EuclideanSpace.sumEquivProd.continuous.measurable]
    change (multivariateGaussian m0 M).map (fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)) = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian m0 hM Sum.inr]
    exact congrArg₂ multivariateGaussian rfl rfl
  have hC : crossCovMatrix γ Prod.fst Prod.snd = C := by
    ext i j
    rw [crossCovMatrix_apply, covariance_map (by fun_prop) (by fun_prop)
      EuclideanSpace.sumEquivProd.continuous.measurable.aemeasurable]
    exact ProbabilityTheory.covariance_eval_multivariateGaussian hM (Sum.inl i) (Sum.inr j)
  exact ⟨⟨hfst, hsnd⟩, hC⟩

/-- **Gelbrich coupling inequality**: every coupling of two square-integrable probability measures
has expected squared distance at least `TauCeti.gaussianWassersteinSq` of their means and
covariances. -/
theorem gelbrich_le_integral_norm_sub_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {plan : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    {μ ν : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hplan : TauCeti.IsCoupling plan μ ν) (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) ≤
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan := by
  set m₁ := ∫ x, x ∂μ; set m₂ := ∫ y, y ∂ν
  set S₁ := TauCeti.covMatrix μ; set S₂ := TauCeti.covMatrix ν
  set C := crossCovMatrix plan Prod.fst Prod.snd
  have hS₁ := TauCeti.posSemidef_covMatrix μ hμ
  have hS₂ := TauCeti.posSemidef_covMatrix ν hν
  have hblock := posSemidef_fromBlocks_covMatrix_of_isCoupling hplan hμ hν
  have hcost_eq := integral_norm_sub_sq_eq_of_isCoupling hplan hμ hν
  have hpt : ∀ δ : ℝ, 0 < δ →
      TauCeti.gaussianWassersteinSq m₁ m₂ (S₁ + δ • 1) (S₂ + δ • 1) ≤
        (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan) + 2 * (Fintype.card ι : ℝ) * δ := by
    intro δ hδ
    let Mδ := Matrix.fromBlocks (S₁ + δ • 1) C Cᵀ (S₂ + δ • 1)
    have hMδ : Mδ.PosSemidef := by
      rw [show Mδ = Matrix.fromBlocks S₁ C Cᵀ S₂ + Matrix.fromBlocks (δ • 1) 0 0 (δ • 1) from by
        ext i j; cases i <;> cases j <;> simp [Mδ]]
      exact hblock.add (posSemidef_fromBlocks_zero
        (Matrix.PosSemidef.one.smul hδ.le) (Matrix.PosSemidef.one.smul hδ.le))
    let γ := (multivariateGaussian (EuclideanSpace.sumEquivProd.symm (m₁, m₂)) Mδ).map
      EuclideanSpace.sumEquivProd
    obtain ⟨hγ, hCγ⟩ := isCoupling_map_sumEquivProd_gaussian m₁ m₂ hMδ
    have hcost_γ : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
        (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan) + 2 * (Fintype.card ι : ℝ) * δ := by
      rw [integral_norm_sub_sq_eq_of_isCoupling hγ IsGaussian.memLp_two_id IsGaussian.memLp_two_id,
        integral_id_multivariateGaussian, integral_id_multivariateGaussian,
        TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_add_smul_one hS₁ hδ.le),
        TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_add_smul_one hS₂ hδ.le),
        hCγ, hcost_eq]
      simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; ring
    have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
        γ :=
      ((IsGaussian.memLp_two_id
          (μ := multivariateGaussian m₁ (S₁ + δ • 1))).comp_measurePreserving
        hγ.measurePreserving_fst |>.sub
        ((IsGaussian.memLp_two_id
            (μ := multivariateGaussian m₂ (S₂ + δ • 1))).comp_measurePreserving
          hγ.measurePreserving_snd)).norm.integrable_sq
    have hW_γ : ENNReal.ofReal (TauCeti.gaussianWassersteinSq m₁ m₂ (S₁ + δ • 1) (S₂ + δ • 1)) ≤
        ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ) :=
      (TauCeti.wassersteinEDist_two_multivariateGaussian_rpow_two
          (posDef_add_smul_one hS₁ hδ) (posSemidef_add_smul_one hS₂ hδ.le) m₁ m₂).symm.trans_le
        ((TauCeti.wassersteinEDist_rpow_le_lintegral measurable_edist two_ne_zero
          ENNReal.ofNat_ne_top hγ).trans_eq
          (by simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
            TauCeti.lintegral_edist_sq_eq_ofReal_integral hint))
    rw [← hcost_γ]
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)).mp hW_γ
  have hlim : Tendsto (fun δ : ℝ ↦ (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan) + 2 * (Fintype.card ι : ℝ) * δ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan)) := by
    have hc : Continuous
        (fun δ : ℝ ↦ (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan) + 2 * (Fintype.card ι : ℝ) * δ) :=
      continuous_const.add (continuous_const.mul continuous_id)
    simpa only [mul_zero, add_zero] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto (tendsto_gaussianWassersteinSq_of_tendsto hS₁ hS₂
      (tendsto_add_smul_one S₁) (tendsto_add_smul_one S₂)
      (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ posSemidef_add_smul_one hS₁ hδ.le)
      (Eventually.mono self_mem_nhdsWithin fun _ hδ ↦ posSemidef_add_smul_one hS₂ hδ.le) m₁ m₂)
    hlim (Eventually.mono self_mem_nhdsWithin hpt)

/-- **Gelbrich lower bound** in extended nonnegative reals: the Bures–Wasserstein distance between
the mean-covariance Gaussian surrogates bounds `TauCeti.wassersteinEDist 2 μ ν` from below. -/
theorem gelbrich_sqrt_le_wassersteinEDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν))) ≤
      TauCeti.wassersteinEDist 2 μ ν := by
  refine TauCeti.le_wassersteinEDist fun plan hplan ↦ ?_
  have : IsProbabilityMeasure plan := hplan.isProbabilityMeasure
  have hint : Integrable (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ ‖z.1 - z.2‖ ^ 2)
      plan :=
    ((hμ.comp_measurePreserving hplan.measurePreserving_fst).sub
      (hν.comp_measurePreserving hplan.measurePreserving_snd)).norm.integrable_sq
  have hel : (eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2) 2
      plan) ^ (2 : ℝ) = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan) := by
    rw [← ENNReal.toReal_ofNat 2, TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero
      ENNReal.ofNat_ne_top measurable_edist.aemeasurable]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
      TauCeti.lintegral_edist_sq_eq_ofReal_integral hint
  calc
    ENNReal.ofReal (Real.sqrt (TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν))) ≤
        ENNReal.ofReal (Real.sqrt (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan)) :=
      ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (gelbrich_le_integral_norm_sub_sq hplan hμ hν))
    _ = ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 ∂plan) ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num)]
    _ = eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2) 2 plan := by
      rw [← hel, ← ENNReal.rpow_mul]; norm_num

/-- **Gelbrich lower bound** in real squared form: `gaussianWassersteinSq` of the means and
covariances is at most `(TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2`. -/
theorem gelbrich_le_wassersteinEDist_toReal_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ ν : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp id 2 μ) (hν : MemLp id 2 ν) :
    TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
        (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) ≤
      (TauCeti.wassersteinEDist 2 μ ν).toReal ^ 2 := by
  have hne_top : TauCeti.wassersteinEDist 2 μ ν ≠ ⊤ := by
    have hprod := TauCeti.isCoupling_prod μ ν
    have hmem : MemLp (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ z.1 - z.2) 2
        (μ.prod ν) :=
      (hμ.comp_measurePreserving hprod.measurePreserving_fst).sub
        (hν.comp_measurePreserving hprod.measurePreserving_snd)
    have hlt : eLpNorm (fun z : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ edist z.1 z.2) 2
        (μ.prod ν) < ⊤ :=
      (eLpNorm_mono_eNorm measurable_edist.aestronglyMeasurable fun z ↦ by
        simp [eNorm_eq_self, eDist_eq_eNorm_sub]).trans_lt hmem.eLpNorm_lt_top
    exact ((TauCeti.wassersteinEDist_le hprod 2).trans_lt hlt).ne
  have hsqrt := (ENNReal.ofReal_le_iff_le_toReal hne_top).mp
    (gelbrich_sqrt_le_wassersteinEDist hμ hν)
  have hnn : 0 ≤ TauCeti.gaussianWassersteinSq (∫ x, x ∂μ) (∫ y, y ∂ν)
      (TauCeti.covMatrix μ) (TauCeti.covMatrix ν) :=
    gaussianWassersteinSq_nonneg_of_posSemidef (TauCeti.posSemidef_covMatrix μ hμ)
      (TauCeti.posSemidef_covMatrix ν hν) _ _
  rw [← Real.sq_sqrt hnn]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt 2

end GelbrichBound

end Papers.arxiv_2405_06528

end
