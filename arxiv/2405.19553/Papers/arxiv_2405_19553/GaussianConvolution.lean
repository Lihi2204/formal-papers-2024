module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.Probability.Kernel.DensityFilter
public import PaperLib.Probability.Kernel.Mixture

import Mathlib.MeasureTheory.Group.Convolution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Gaussian Convolution Waymarks and Density Ratios

This module formalizes Section 3.2.2 (`main.tex:833–869`) of Holden Lee & Matheau Santana-Gijzen
(`arXiv:2405.19553v1`), analyzing Gaussian convolution waymark sequences
`μ_k = μ_n ∗ N(0, (σ² / β_k) I_d)` for Telescoping Ratio Estimation:

1. **Gaussian Convolution Waymarks (`Proposition \ref{waymark}`, `main.tex:835–844`)**:
   - `waymark_gaussian_conv`: associativity and Gaussian variance additivity
     `(μ_n ∗ N(0, S)) ∗ N(0, σ² • 1) = μ_n ∗ N(0, S + σ² • 1)`.
   - `waymarkSeq`, `waymarkSeq_eq_conv`: multi-step reverse noise accumulation
     `x_{k-1} = x_k + σ_k ξ` (`ξ ~ N(0, I_d)`) yields
     `waymarkSeq μ_n σ k = μ_n ∗ N(0, (∑_{j : Fin steps, k.val ≤ j.val} σ_j²) • 1)`.
2. **Mixture Linearity and Density Ratio (`Proposition \ref{ratio_example}`, `main.tex:849–869`)**:
   - `mixture_conv_eq_mixtureMeasure`: `(mixtureMeasure w ν) ∗ φ = mixtureMeasure w (ν · ∗ φ)`
     with unchanged mixture weights `w_i`.
   - `gaussianConvPDF`, `gaussianConvMeasure_eq_withDensity`: smooth strictly positive Lebesgue
     density `gaussianConvPDF μ v x = ∫ y, multivariateGaussianPDFReal y (v • 1) x ∂μ` of
     `μ ∗ multivariateGaussian 0 (v • 1)` for `v > 0`.
   - `gaussianConvPDF_ratio_le`, `gaussianConv_rn_eq`: for `0 < β_prev ≤ β_curr` and `0 < σ`,
     `gaussianConvPDF μ (σ² / β_curr) x ≤`
     `(β_curr / β_prev)^{d/2} * gaussianConvPDF μ (σ² / β_prev) x` everywhere, and
     `gaussianConvPDF_curr / gaussianConvPDF_prev` is the exact Radon–Nikodym ratio between
     consecutive convolved measures.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset Matrix
open PaperLib.ProbabilityTheory (additiveGaussianKernel additiveGaussianKernel_apply
  bind_additiveGaussianKernel_eq_map_conv multivariateGaussianPDFReal_le_const)
open TauCeti.Probability (multivariateGaussianPDFReal multivariateGaussianPDF
  multivariateGaussianPDFReal_def multivariateGaussianPDF_def multivariateGaussianPDFReal_pos
  multivariateGaussianPDFReal_nonneg multivariateGaussian_eq_withDensity
  multivariateGaussian_conv_multivariateGaussian)
open scoped ENNReal BigOperators RealInnerProductSpace

namespace Papers.arxiv_2405_19553

/-! ### 1. Gaussian Convolution Waymarks (`Proposition \ref{waymark}`) -/

section Waymarks

private lemma posDef_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hv

private lemma det_smul_one_rpow_neg_half {d : ℕ} {v : ℝ} (hv : 0 < v) :
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) = v ^ (-(d : ℝ) / 2) := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, ← Real.rpow_natCast,
    ← Real.rpow_mul hv.le]
  congr 1; ring

lemma inv_smul_one_quad {d : ℕ} {v : ℝ} (hv : 0 < v) (z : EuclideanSpace ℝ (Fin d)) :
    ⟪z, (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin z⟫ = ‖z‖ ^ 2 / v := by
  have hv_ne : v ≠ 0 := hv.ne'
  have hinv : (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_smul_comm, one_mul, inv_mul_cancel₀ hv_ne, one_smul]
  have hlin : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin z = z := by
    ext i; simp
  rw [hinv, map_smul, LinearMap.smul_apply, hlin,
    real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hv_ne]

/-- **One-Step Gaussian Waymark Identity (`Proposition \ref{waymark}`, `main.tex:835–844`)**:
adding independent isotropic Gaussian noise `N(0, σ² I_d)` to `μ_n ∗ N(0, S)` (`S ≽ 0`) produces
`μ_n ∗ N(0, S + σ² I_d)`. -/
theorem waymark_gaussian_conv {d : ℕ} (μ_n : Measure (EuclideanSpace ℝ (Fin d)))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (σ : ℝ) :
    (μ_n ∗ multivariateGaussian 0 S) ∗
        multivariateGaussian 0 ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      μ_n ∗ multivariateGaussian 0 (S + (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hσ : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  rw [Measure.conv_assoc, multivariateGaussian_conv_multivariateGaussian 0 0 hS hσ,
    add_zero]

/-- Reverse waymark sequence defined recursively from `μ_n` (`k = steps`) down to `μ_0` (`k = 0`)
by convolving with `N(0, σ_k² I_d)` at each backward step (`Proposition \ref{waymark}`,
`main.tex:836`). -/
def waymarkSeq {d : ℕ} (μ_n : Measure (EuclideanSpace ℝ (Fin d)))
    (σ : ℕ → ℝ) : (steps : ℕ) → (k : ℕ) → Measure (EuclideanSpace ℝ (Fin d))
  | steps, k =>
    if k ≥ steps then μ_n
    else
      (waymarkSeq μ_n σ steps (k + 1)) ∗
        multivariateGaussian 0 ((σ (k + 1) ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ))
termination_by steps k => steps - k

/-- **Multi-Step Gaussian Waymark Identity (`Proposition \ref{waymark}`, `main.tex:835–844`)**:
for every `k ≤ steps`, `waymarkSeq μ_n σ steps k` equals the convolution of `μ_n` with the
accumulated Gaussian `N(0, (∑_{i = k + 1}^{steps} σ_i²) I_d)`. -/
theorem waymarkSeq_eq_conv {d : ℕ} (μ_n : Measure (EuclideanSpace ℝ (Fin d))) [SFinite μ_n]
    (σ : ℕ → ℝ) (steps : ℕ) :
    ∀ k ≤ steps, waymarkSeq μ_n σ steps k =
      μ_n ∗ multivariateGaussian 0
        ((∑ i ∈ Finset.Ioc k steps, σ i ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  intro k hk
  obtain ⟨m, rfl⟩ : ∃ m, steps = k + m := Nat.exists_eq_add_of_le hk
  induction m generalizing k with
  | zero =>
    rw [waymarkSeq]
    simp [TauCeti.Probability.multivariateGaussian_zero_right]
  | succ m ih =>
    have hlt : ¬ (k ≥ k + (m + 1)) := by omega
    rw [waymarkSeq, ite_eq_right hlt]
    have hih : waymarkSeq μ_n σ (k + (m + 1)) (k + 1) =
        μ_n ∗ multivariateGaussian 0
          ((∑ i ∈ Finset.Ioc (k + 1) (k + (m + 1)), σ i ^ 2) •
            (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      have hk1 : k + 1 + m = k + (m + 1) := by omega
      simpa [hk1] using ih (k + 1) (by omega)
    have hpsd : ((∑ i ∈ Finset.Ioc (k + 1) (k + (m + 1)), σ i ^ 2) •
        (1 : Matrix (Fin d) (Fin d) ℝ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [hih, waymark_gaussian_conv μ_n hpsd (σ (k + 1)), ← add_smul]
    have hsum : (∑ i ∈ Finset.Ioc (k + 1) (k + (m + 1)), σ i ^ 2) + σ (k + 1) ^ 2 =
        ∑ i ∈ Finset.Ioc k (k + (m + 1)), σ i ^ 2 := by
      have hins : Finset.Ioc k (k + (m + 1)) =
          insert (k + 1) (Finset.Ioc (k + 1) (k + (m + 1))) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), add_comm]
    rw [hsum]

end Waymarks

/-! ### 2. Mixture Linearity and Density Ratio (`Proposition \ref{ratio_example}`) -/

section RatioExample

/-- Convolving a finite mixture `mixtureMeasure w ν` with any `SFinite` measure `φ` distributes
over the mixture components with the exact same weights `w` (`main.tex:878–881`). -/
theorem mixture_conv_eq_mixtureMeasure {d M : ℕ} {w : Fin M → ℝ}
    (ν : Fin M → Measure (EuclideanSpace ℝ (Fin d))) [∀ i, SFinite (ν i)]
    (φ : Measure (EuclideanSpace ℝ (Fin d))) [SFinite φ] :
    (mixtureMeasure w ν) ∗ φ = mixtureMeasure w (fun i ↦ (ν i) ∗ φ) := by
  have hsum : ∀ s : Finset (Fin M),
      SFinite (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) ∧
        (∑ i ∈ s, ENNReal.ofReal (w i) • ν i) ∗ φ =
          ∑ i ∈ s, ENNReal.ofReal (w i) • ((ν i) ∗ φ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, Measure.zero_conv]
      exact ⟨inferInstance, trivial⟩
    | insert a s ha ih =>
      obtain ⟨hsf, hconv⟩ := ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine ⟨inferInstance, ?_⟩
      rw [Measure.add_conv, Measure.conv_smul_left, hconv]
  exact (hsum Finset.univ).2

/-- Real-valued Lebesgue density of the Gaussian-convolved measure
`μ ∗ multivariateGaussian 0 (v • 1)`:
`gaussianConvPDF μ v x = ∫ y, multivariateGaussianPDFReal y (v • 1) x ∂μ`. -/
def gaussianConvPDF {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, multivariateGaussianPDFReal y (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x ∂μ

lemma gaussianConvPDF_nonneg {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) (v : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ gaussianConvPDF μ v x :=
  integral_nonneg fun y ↦ multivariateGaussianPDFReal_nonneg y _ x

private lemma measurable_uncurry_gaussianConv {d : ℕ} (v : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussianPDFReal p.1 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2 := by
  have hrew : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      multivariateGaussianPDFReal p.1 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) p.2) =
      fun p ↦ (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
        (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2) *
        exp (-⟪p.2 - p.1,
          (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (p.2 - p.1)⟫ / 2) :=
    funext fun p ↦ congrFun (multivariateGaussianPDFReal_def p.1 _) p.2
  rw [hrew]
  have hsub : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      p.2 - p.1 := measurable_snd.sub measurable_fst
  have hlin : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (p.2 - p.1) :=
    (v • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin.toContinuousLinearMap.measurable.comp hsub
  exact measurable_const.mul
    (((Continuous.measurable2 continuous_inner hsub hlin).neg.div_const 2).exp)

lemma measurable_gaussianConvPDF {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] (v : ℝ) : Measurable (gaussianConvPDF μ v) :=
  ((measurable_uncurry_gaussianConv v).stronglyMeasurable.integral_prod_left).measurable

lemma integrable_gaussianConv_section {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable
      (fun y ↦ multivariateGaussianPDFReal y (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x) μ := by
  have hQ := posDef_smul_one (d := d) hv
  set C : ℝ := (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
    (v • (1 : Matrix (Fin d) (Fin d) ℝ)).det ^ (-(1 : ℝ) / 2)
  have hm : Measurable fun y ↦
      multivariateGaussianPDFReal y (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x :=
    (measurable_uncurry_gaussianConv v).comp (measurable_id.prodMk measurable_const)
  exact Integrable.of_bound hm.aestronglyMeasurable C (.of_forall fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (multivariateGaussianPDFReal_nonneg y _ x)]
    exact multivariateGaussianPDFReal_le_const hQ y x)

lemma gaussianConvPDF_pos {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] {v : ℝ} (hv : 0 < v) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianConvPDF μ v x := by
  rw [gaussianConvPDF]
  have hQ := posDef_smul_one (d := d) hv
  exact (integral_pos_iff_support_of_nonneg
    (fun y ↦ multivariateGaussianPDFReal_nonneg y _ x)
    (integrable_gaussianConv_section μ hv x)).mpr (by
      have hsupp : Function.support
          (fun y ↦ multivariateGaussianPDFReal y (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x) =
          Set.univ := by
        ext y; simp [(multivariateGaussianPDFReal_pos hQ.det_pos y x).ne']
      rw [hsupp, measure_univ]; exact zero_lt_one)

/-- Explicit formula for `multivariateGaussianPDFReal y (v • 1) x` on `EuclideanSpace ℝ (Fin d)`. -/
lemma multivariateGaussianPDFReal_smul_one {d : ℕ} {v : ℝ} (hv : 0 < v)
    (y x : EuclideanSpace ℝ (Fin d)) :
    multivariateGaussianPDFReal y (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * π) ^ (-(d : ℝ) / 2) * v ^ (-(d : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * v)) := by
  rw [multivariateGaussianPDFReal_def]
  dsimp only
  rw [Fintype.card_fin, det_smul_one_rpow_neg_half hv, inv_smul_one_quad hv (x - y)]
  congr 1; congr 1; ring

/-- For any finite measure `μ` on `EuclideanSpace ℝ (Fin d)` and `v > 0`, the convolution
`μ ∗ multivariateGaussian 0 (v • 1)` has Lebesgue density `gaussianConvPDF μ v`. -/
theorem gaussianConvMeasure_eq_withDensity {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {v : ℝ} (hv : 0 < v) :
    μ ∗ multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianConvPDF μ v x)) := by
  have hQ := posDef_smul_one (d := d) hv
  have hbind : μ ∗ multivariateGaussian 0 (v • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      μ.bind (additiveGaussianKernel id measurable_id (v • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
    rw [bind_additiveGaussianKernel_eq_map_conv, Measure.map_id]
  rw [hbind]
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), withDensity_apply _ hs]
  have hinner : ∀ y : EuclideanSpace ℝ (Fin d),
      additiveGaussianKernel id measurable_id (v • (1 : Matrix (Fin d) (Fin d) ℝ)) y s =
        ∫⁻ x in s, ENNReal.ofReal
          (multivariateGaussianPDFReal y (v • (1 : Matrix (Fin d) (Fin d) ℝ)) x) ∂volume := by
    intro y
    rw [additiveGaussianKernel_apply, id_eq, multivariateGaussian_eq_withDensity hQ y,
      withDensity_apply _ hs, multivariateGaussianPDF_def]
  simp_rw [hinner]
  rw [lintegral_lintegral_swap
    ((measurable_uncurry_gaussianConv v).ennreal_ofReal.aemeasurable)]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_gaussianConv_section μ hv x)
    (.of_forall fun y ↦ multivariateGaussianPDFReal_nonneg y _ x)]
  rfl

/-- **Gaussian Convolution Density Ratio Bound (`Proposition \ref{ratio_example}`,
`main.tex:849–869`)**:
for any finite measure `μ_n` on `EuclideanSpace ℝ (Fin d)`, `0 < β_prev ≤ β_curr`, and `0 < σ`,
the convolved Lebesgue densities satisfy
`gaussianConvPDF μ_n (σ² / β_curr) x ≤`
`(β_curr / β_prev)^{d/2} * gaussianConvPDF μ_n (σ² / β_prev) x` everywhere. -/
theorem gaussianConvPDF_ratio_le {d : ℕ} (μ_n : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ_n] {β_prev β_curr σ : ℝ}
    (hβ_prev : 0 < β_prev) (hβ_le : β_prev ≤ β_curr) (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianConvPDF μ_n (σ ^ 2 / β_curr) x ≤
      (β_curr / β_prev) ^ ((d : ℝ) / 2) * gaussianConvPDF μ_n (σ ^ 2 / β_prev) x := by
  have hβ_curr : 0 < β_curr := hβ_prev.trans_le hβ_le
  have hv_prev : 0 < σ ^ 2 / β_prev := div_pos (sq_pos_of_pos hσ) hβ_prev
  have hv_curr : 0 < σ ^ 2 / β_curr := div_pos (sq_pos_of_pos hσ) hβ_curr
  rw [gaussianConvPDF, gaussianConvPDF, ← integral_const_mul]
  refine integral_mono (integrable_gaussianConv_section μ_n hv_curr x)
    ((integrable_gaussianConv_section μ_n hv_prev x).const_mul _) fun y ↦ ?_
  dsimp only
  rw [multivariateGaussianPDFReal_smul_one hv_curr y x,
    multivariateGaussianPDFReal_smul_one hv_prev y x]
  have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_curr))) ≤
      Real.exp (-‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_prev))) := by
    apply Real.exp_le_exp.mpr
    have h1 : -‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_curr)) =
        -β_curr * (‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      have hb : β_curr ≠ 0 := hβ_curr.ne'
      field_simp [hσ2, hb]
    have h2 : -‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_prev)) =
        -β_prev * (‖x - y‖ ^ 2 / (2 * σ ^ 2)) := by
      have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
      have hb : β_prev ≠ 0 := hβ_prev.ne'
      field_simp [hσ2, hb]
    rw [h1, h2]
    have hnn : 0 ≤ ‖x - y‖ ^ 2 / (2 * σ ^ 2) := by positivity
    nlinarith
  have hv_scale : (σ ^ 2 / β_curr) ^ (-(d : ℝ) / 2) =
      (β_curr / β_prev) ^ ((d : ℝ) / 2) * (σ ^ 2 / β_prev) ^ (-(d : ℝ) / 2) := by
    have h1 : (σ ^ 2 / β_curr) ^ (-(d : ℝ) / 2) =
        (σ ^ 2) ^ (-(d : ℝ) / 2) * β_curr ^ ((d : ℝ) / 2) := by
      have hneg : β_curr ^ (-(d : ℝ) / 2) = (β_curr ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hβ_curr.le]; congr 1; ring
      rw [Real.div_rpow (sq_pos_of_pos hσ).le hβ_curr.le, hneg, div_inv_eq_mul]
    have h2 : (σ ^ 2 / β_prev) ^ (-(d : ℝ) / 2) =
        (σ ^ 2) ^ (-(d : ℝ) / 2) * β_prev ^ ((d : ℝ) / 2) := by
      have hneg : β_prev ^ (-(d : ℝ) / 2) = (β_prev ^ ((d : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_neg hβ_prev.le]; congr 1; ring
      rw [Real.div_rpow (sq_pos_of_pos hσ).le hβ_prev.le, hneg, div_inv_eq_mul]
    rw [h1, h2, Real.div_rpow hβ_curr.le hβ_prev.le]
    have hb_ne : β_prev ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hβ_prev _).ne'
    field_simp [hb_ne]
  rw [hv_scale]
  have hpref_nn : 0 ≤ (2 * π) ^ (-(d : ℝ) / 2) *
      ((β_curr / β_prev) ^ ((d : ℝ) / 2) * (σ ^ 2 / β_prev) ^ (-(d : ℝ) / 2)) := by positivity
  calc (2 * π) ^ (-(d : ℝ) / 2) *
        ((β_curr / β_prev) ^ ((d : ℝ) / 2) * (σ ^ 2 / β_prev) ^ (-(d : ℝ) / 2)) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_curr)))
      ≤ (2 * π) ^ (-(d : ℝ) / 2) *
        ((β_curr / β_prev) ^ ((d : ℝ) / 2) * (σ ^ 2 / β_prev) ^ (-(d : ℝ) / 2)) *
        Real.exp (-‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_prev))) :=
        mul_le_mul_of_nonneg_left hexp_le hpref_nn
    _ = (β_curr / β_prev) ^ ((d : ℝ) / 2) *
        ((2 * π) ^ (-(d : ℝ) / 2) * (σ ^ 2 / β_prev) ^ (-(d : ℝ) / 2) *
          Real.exp (-‖x - y‖ ^ 2 / (2 * (σ ^ 2 / β_prev)))) := by ring

/-- Radon–Nikodym change-of-measure identity between consecutive Gaussian-convolved measures. -/
lemma gaussianConv_rn_eq {d : ℕ} (μ_n : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ_n] {v_prev v_curr : ℝ} (hv_prev : 0 < v_prev) (hv_curr : 0 < v_curr)
    (h : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∫ x, (gaussianConvPDF μ_n v_curr x / gaussianConvPDF μ_n v_prev x) * h x
        ∂(μ_n ∗ multivariateGaussian 0 (v_prev • (1 : Matrix (Fin d) (Fin d) ℝ))) =
      ∫ x, h x ∂(μ_n ∗ multivariateGaussian 0 (v_curr • (1 : Matrix (Fin d) (Fin d) ℝ))) := by
  have hpos_prev : ∀ x, 0 < gaussianConvPDF μ_n v_prev x := gaussianConvPDF_pos μ_n hv_prev
  have hpos_curr : ∀ x, 0 < gaussianConvPDF μ_n v_curr x := gaussianConvPDF_pos μ_n hv_curr
  rw [gaussianConvMeasure_eq_withDensity μ_n hv_prev,
    gaussianConvMeasure_eq_withDensity μ_n hv_curr,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianConvPDF μ_n v_prev).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianConvPDF μ_n v_curr).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hpos_prev x).le, ENNReal.toReal_ofReal (hpos_curr x).le,
    smul_eq_mul, smul_eq_mul]
  have hne := (hpos_prev x).ne'
  field_simp [hne]

end RatioExample

end Papers.arxiv_2405_19553
