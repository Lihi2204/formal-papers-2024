/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Reifenstein, Timothee Leleu, Yoshihisa
   Yamamoto, "Dynamic Anisotropic Smoothing for Noisy Derivative-Free Optimization",
   arXiv:2405.01731 (v1), https://arxiv.org/abs/2405.01731. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GaussianSmoothing
public import Papers.arxiv_2405_01731.AlgorithmAndSolvers

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Calculus.Gradient

/-!
# Counterexamples for Compiled-Source Discrepancies (`arXiv:2405.01731v1`)

Genuine-carrier disproof theorems (strictly under standard Lean axioms, with zero totalized
junk defaults) refuting the literal equation discrepancies in `main.tex` and
`supplimentary_material.tex` of *Dynamic Anisotropic Smoothing for Noisy Derivative-Free
Optimization* (`arXiv:2405.01731v1`). Every theorem corresponds 1-to-1 with an entry in
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2405_01731

open Filter MeasureTheory NonsmoothOptimization ProbabilityTheory Optimization Set
open scoped Matrix Gradient InnerProductSpace Topology ENNReal NNReal

public section

local notation "mCLM" => Matrix.toEuclideanCLM (𝕜 := ℝ)

private lemma integrable_stdGaussianDensity_mul_of_stdGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg : Integrable g (stdGaussian (EuclideanSpace ℝ ι))) :
    Integrable (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ ι) v * g v) volume := by
  rw [stdGaussian_eq_withDensity_stdGaussianDensity] at hg
  rw [integrable_withDensity_iff
    (measurable_stdGaussianDensity (EuclideanSpace ℝ ι)).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hg
  exact hg.congr (Filter.Eventually.of_forall fun v ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (stdGaussianDensity_nonneg _ v), mul_comm])

private lemma pos_integral_of_continuous_nonneg {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → ℝ} (hg_cont : Continuous g) (hg_int : Integrable g volume)
    (hg_nn : ∀ v, 0 ≤ g v) {v₀ : EuclideanSpace ℝ ι} (hv₀ : 0 < g v₀) : 0 < ∫ v, g v := by
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall hg_nn) hg_int]
  refine lt_of_lt_of_le (IsOpen.measure_pos volume (isOpen_lt continuous_const hg_cont) ⟨v₀, hv₀⟩)
    (measure_mono fun v (hv : 0 < g v) ↦ hv.ne')

private lemma integrable_coord_pow_stdGaussian {ι : Type*} [Fintype ι] (i : ι) (k : ℕ) :
    Integrable (fun v : EuclideanSpace ℝ ι ↦ (v i) ^ k) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ((HasSubquadraticExpGrowth.pow_norm (ι := ι) k).integrable_stdGaussian
    (continuous_norm.pow k).aestronglyMeasurable).mono'
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun v ↦ by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i) k)

section SmoothingAndDerivativesErrata

/-- Refutes the literal `(x - u)` / `(x - v)` sign in the DIS spatial-gradient integral
(`main.tex:202`) and sampling expectation (`main.tex:223`) using smooth linear `f(u) = u 0` on
`Fin 1` at `w = 1, x = 0`. -/
theorem erratum_dis_grad_x_sign :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ u 0
    Measurable f ∧ HasSubquadraticExpGrowth f ∧
      (((|(1 : ℝ)|⁻¹ ^ 1 * (1 ^ 2)⁻¹) •
        ∫ u : EuclideanSpace ℝ (Fin 1),
          (stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) ((1 : ℝ)⁻¹ • (u - 0)) * f u) •
            (0 - u)) ≠
        isotropicSmoothGradX f 1 0) ∧
      (((1 : ℝ)⁻¹ • ∫ v : EuclideanSpace ℝ (Fin 1),
          f (0 + (1 : ℝ) • v) • (0 - v) ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ≠
        isotropicSmoothGradX f 1 0) := by
  intro f
  have hf_meas : Measurable f := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hf_growth : HasSubquadraticExpGrowth f :=
    (hasSubquadraticExpGrowth_iff f).mpr ⟨1, zero_le_one, fun u ↦ by
      simpa [f, Real.norm_eq_abs] using (PiLp.norm_apply_le u 0).trans
        (by linarith [Real.add_one_le_exp ‖u‖])⟩
  have hg1 : isotropicSmoothGradX f 1 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    rw [isotropicSmoothGradX_eq_integral_stdGaussian hf_meas hf_growth one_ne_zero 0, inv_one,
      one_smul]
    have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ f (0 + (1 : ℝ) • v) • v)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
      have hf_lin : Measurable fun v : EuclideanSpace ℝ (Fin 1) ↦
          f (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) v + 0) := by
        simpa [f] using hf_meas
      have h_comp := hf_growth.comp_affine
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0
      simpa using h_comp.integrable_smul_id_stdGaussian hf_lin.aestronglyMeasurable
    ext i; fin_cases i
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (∫ v, f (0 + (1 : ℝ) • v) • v ∂stdGaussian _) = _
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint]
    simpa [f] using integral_coord_mul_stdGaussian (ι := Fin 1) 0 0
  have hne : -isotropicSmoothGradX f 1 0 ≠ isotropicSmoothGradX f 1 0 := fun h ↦ by
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    rw [PiLp.neg_apply, hg1] at h0; norm_num at h0
  refine ⟨hf_meas, hf_growth, ?_, ?_⟩
  · have hdens := isotropicSmoothGradX_eq_integral_density hf_meas hf_growth one_ne_zero 0
    rw [Fintype.card_fin] at hdens
    rw [show (fun u : EuclideanSpace ℝ (Fin 1) ↦
          (stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) ((1 : ℝ)⁻¹ • (u - 0)) * f u) • (0 - u)) =
        fun u ↦ -((stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) ((1 : ℝ)⁻¹ • (u - 0)) * f u) •
          (u - 0)) from
      funext fun u ↦ by rw [← smul_neg, neg_sub], integral_neg, smul_neg, ← hdens]
    exact hne
  · rw [show (fun v : EuclideanSpace ℝ (Fin 1) ↦ f (0 + (1 : ℝ) • v) • (0 - v)) =
        fun v ↦ -(f (0 + (1 : ℝ) • v) • v) from funext fun v ↦ by simp [smul_neg],
      integral_neg, smul_neg, ← isotropicSmoothGradX_eq_integral_stdGaussian hf_meas hf_growth
        one_ne_zero 0]
    exact hne

/-- Refutes the `κ((u - x)/w) / w` normalization in `main.tex:196` (missing the `D` power):
for `D = 2` and `w = 2`, the integral equals `2 ≠ 1`. -/
theorem erratum_dis_density_missing_dim_power :
    ∫ u : EuclideanSpace ℝ (Fin 2),
      stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ)⁻¹ • (u - 0)) / 2 ≠ 1 := by
  have h1 : ∫ u : EuclideanSpace ℝ (Fin 2),
      stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ)⁻¹ • (u - 0)) / 2 = 2 := by
    simp only [sub_zero, div_eq_mul_inv, integral_mul_const]
    rw [(volume : Measure (EuclideanSpace ℝ (Fin 2))).integral_comp_smul
        (stdGaussianDensity (EuclideanSpace ℝ (Fin 2))) (2 : ℝ)⁻¹]
    simp only [finrank_euclideanSpace, Fintype.card_fin, abs_inv, smul_eq_mul,
      Optimization.integral_stdGaussianDensity, mul_one]
    norm_num
  rw [h1]; norm_num

/-- Refutes both `L.det * ∫ ...` (`main.tex:236`) and `(L.det)⁻¹ * ∫ ...` without absolute value
(`supplimentary_material.tex:10`) on `f = 1` in `Fin 1`. -/
theorem erratum_das_det_prefactor :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let L₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let L₂ : Matrix (Fin 1) (Fin 1) ℝ := (-1 : ℝ) • 1
    (L₁.det ≠ 0 ∧ L₁.det * ∫ u,
        stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) (mCLM L₁⁻¹ (0 - u)) * f u ≠
        anisotropicSmooth f L₁ 0) ∧
      (L₂.det ≠ 0 ∧ L₂.det⁻¹ * ∫ u,
        stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) (mCLM L₂⁻¹ (0 - u)) * f u ≠
        anisotropicSmooth f L₂ 0) := by
  intro f L₁ L₂
  have hL1 : L₁.det = 2 := by simp [L₁]
  have hL2 : L₂.det = -1 := by simp [L₂]
  have h_one : ∀ L : Matrix (Fin 1) (Fin 1) ℝ, L.det ≠ 0 →
      anisotropicSmooth f L 0 = 1 ∧
        ∫ u, stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) (mCLM L⁻¹ (0 - u)) * f u = |L.det| :=
    fun L hL ↦ by
    have ha : anisotropicSmooth f L 0 = 1 := by
      rw [anisotropicSmooth_apply,
        show (fun v ↦ stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v * f (mCLM L v + 0)) =
          fun v ↦ stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v • f (mCLM L v + 0) from
          funext fun _ ↦ smul_eq_mul _ _, ← integral_stdGaussian_eq_volume_integral]
      simp [f]
    have hb := anisotropicSmooth_eq_integral_det_inv f hL 0
    have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦
          stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) (mCLM L⁻¹ (0 - u)) * f u) =
        fun u ↦ stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) (mCLM L⁻¹ (u - 0)) * f u :=
      funext fun u ↦ by
      rw [show (0 - u : EuclideanSpace ℝ (Fin 1)) = -(u - 0) by abel, map_neg,
        stdGaussianDensity_neg]
    have hmul := congrArg (|L.det| * ·) hb
    rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hL), one_mul, ha, mul_one, ← heq] at hmul
    exact ⟨ha, hmul.symm⟩
  obtain ⟨ha1, hb1⟩ := h_one L₁ (by rw [hL1]; norm_num)
  obtain ⟨ha2, hb2⟩ := h_one L₂ (by rw [hL2]; norm_num)
  refine ⟨⟨by rw [hL1]; norm_num, ?_⟩, ⟨by rw [hL2]; norm_num, ?_⟩⟩
  · rw [ha1, hb1, hL1]; norm_num
  · rw [ha2, hb2, hL2]; norm_num

/-- Refutes the swapped `v_i κ_j(v)` index order in `main.tex:256` (`eq: partial_L`) on the smooth
anisotropic kernel `κ(v) = exp(-(v 0)^2 / 2 - 2 (v 1)^2)` and `f(u) = u 0 * u 1` at `L = 1, x = 0`,
where the `(0, 1)` entry differs by a factor of `4` from the true `κ_i(v) v_j` IBP formula
(`supplimentary_material.tex:16`). -/
theorem erratum_das_ibp_matrix_grad_index_swap :
    let κ : EuclideanSpace ℝ (Fin 2) → ℝ := fun v ↦ Real.exp (-((v 0) ^ 2 / 2 + 2 * (v 1) ^ 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ u 0 * u 1
    ContDiff ℝ 1 κ ∧
      (∃ C > 0, ∃ a > 0, ∀ v, |κ v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧
        ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2)) ∧
      Measurable f ∧ HasSubquadraticExpGrowth f ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ᵀ * Matrix.of fun i j ↦
        -∫ v, (v i * ∇ κ v j + (if i = j then (1 : ℝ) else 0) * κ v) *
          f (mCLM (1 : Matrix (Fin 2) (Fin 2) ℝ) v + 0)) ≠
        anisotropicSmoothGradL κ f 1 0 := by
  intro κ f
  have hκ_cd : ContDiff ℝ 1 κ := by
    have h0 : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0) ^ 2 / 2 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).div_const 2
    have h1 : ContDiff ℝ 1 fun v : EuclideanSpace ℝ (Fin 2) ↦ 2 * (v 1) ^ 2 :=
      contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2)
    exact Real.contDiff_exp.comp (h0.add h1).neg
  have hgrad : ∀ v : EuclideanSpace ℝ (Fin 2),
      ∇ κ v = WithLp.toLp 2 ![-v 0 * κ v, -4 * v 1 * κ v] := fun v ↦ by
    have hp0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    have hp1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
    have hd0 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ (w 0) ^ 2 / 2)
        ((v 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) v := by
      convert (hp0.pow 2).const_mul (1 / 2 : ℝ) using 1
      · ext w; ring
      · ext w; simp; ring
    have hd1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) ↦ 2 * (w 1) ^ 2)
        ((4 * v 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) v := by
      convert (hp1.pow 2).const_mul 2 using 1
      ext w; simp; ring
    have hexp : HasFDerivAt κ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
        (WithLp.toLp 2 ![-v 0 * κ v, -4 * v 1 * κ v])) v := by
      refine ((Real.hasDerivAt_exp (-((v 0) ^ 2 / 2 + 2 * (v 1) ^ 2))).comp_hasFDerivAt v
        (hd0.add hd1).neg).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, neg_apply, add_apply, PiLp.proj_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      dsimp only [κ]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hexp).gradient
  have hquad : ∀ v : EuclideanSpace ℝ (Fin 2), ‖v‖ ^ 2 / 2 ≤ (v 0) ^ 2 / 2 + 2 * (v 1) ^ 2 :=
    fun v ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]; nlinarith [sq_nonneg (v 1)]
  have hκ_tail : ∃ C > 0, ∃ a > 0, ∀ v, |κ v| ≤ C * Real.exp (-a * ‖v‖ ^ 2) ∧
      ‖∇ κ v‖ ≤ C * Real.exp (-a * ‖v‖ ^ 2) := by
    refine ⟨4, by norm_num, 1 / 4, by norm_num, fun v ↦ ⟨?_, ?_⟩⟩
    · rw [abs_of_pos (Real.exp_pos _)]
      have h1 : κ v ≤ Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [hquad v, sq_nonneg ‖v‖])
      exact (one_mul _).symm.trans_le
        (mul_le_mul (by norm_num) h1 (Real.exp_pos _).le (by norm_num))
    · have hv2 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have hnorm_g : ‖∇ κ v‖ ≤ 4 * ‖v‖ * κ v := by
        rw [hgrad v, EuclideanSpace.norm_eq, Fin.sum_univ_two]
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        simp only [Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        calc (-v 0 * κ v) ^ 2 + (-4 * v 1 * κ v) ^ 2
            ≤ 16 * (v 0 ^ 2 + v 1 ^ 2) * κ v ^ 2 := by nlinarith [sq_nonneg (v 0 * κ v)]
          _ = (4 * ‖v‖ * κ v) ^ 2 := by rw [← hv2]; ring
      have hlin : ‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) ≤
          Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
        (mul_le_mul_of_nonneg_right ((by nlinarith [sq_nonneg (‖v‖ / 2 - 1)] :
          ‖v‖ ≤ ‖v‖ ^ 2 / 4 + 1).trans (Real.add_one_le_exp (‖v‖ ^ 2 / 4)))
          (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
      have hk_le2 : κ v ≤ Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) :=
        Real.exp_le_exp.mpr (by linarith [hquad v])
      calc ‖∇ κ v‖ ≤ 4 * ‖v‖ * κ v := hnorm_g
        _ ≤ 4 * (‖v‖ * Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2)) :=
          (mul_le_mul_of_nonneg_left hk_le2 (by positivity)).trans_eq (by ring)
        _ ≤ 4 * Real.exp (-(1 / 4 : ℝ) * ‖v‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hlin (by norm_num)
  have hf_meas : Measurable f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous).measurable
  have hf_growth : HasSubquadraticExpGrowth f := by
    obtain ⟨C, hC, hCC⟩ := (hasSubquadraticExpGrowth_iff _).mp
      (HasSubquadraticExpGrowth.pow_norm (ι := Fin 2) 2)
    refine (hasSubquadraticExpGrowth_iff _).mpr ⟨C, hC, fun u ↦ ?_⟩
    have hle : |f u| ≤ ‖u‖ ^ 2 := by
      dsimp only [f]; rw [abs_mul, sq]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1) (abs_nonneg _) (norm_nonneg _)
    exact hle.trans (by simpa [abs_of_nonneg (sq_nonneg ‖u‖)] using hCC u)
  have htrue := anisotropicSmoothGradL_eq_ibp hκ_cd hκ_tail hf_meas hf_growth
    (by simp : (1 : Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0) 0
  have hint_pos : 0 < ∫ v : EuclideanSpace ℝ (Fin 2), (v 0 ^ 2 * v 1 ^ 2) * κ v := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 ^ 2 * v 1 ^ 2) * κ v) :=
      (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.pow 2)).mul hκ_cd.continuous
    have hstd : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦
        stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) v * ‖v‖ ^ 4) volume :=
      integrable_stdGaussianDensity_mul_of_stdGaussian
        ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 2) 4).integrable_stdGaussian
          (continuous_norm.pow 4).aestronglyMeasurable)
    have hint_g : Integrable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0 ^ 2 * v 1 ^ 2) * κ v)
        volume := by
      refine (hstd.const_mul (2 * Real.pi)).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (Real.exp_pos _).le)]
      have hcoord4 : v 0 ^ 2 * v 1 ^ 2 ≤ ‖v‖ ^ 4 := by
        have h0 := pow_le_pow_left₀ (abs_nonneg (v 0))
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0) 2
        have h1 := pow_le_pow_left₀ (abs_nonneg (v 1))
          (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 1) 2
        simpa [sq_abs] using (mul_le_mul h0 h1 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      have hk_le : κ v ≤ (2 * Real.pi) * stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) v := by
        rw [stdGaussianDensity_apply, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
        rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, ← mul_assoc,
          mul_inv_cancel₀ (by positivity), one_mul]
        exact Real.exp_le_exp.mpr (by linarith [hquad v])
      exact (mul_le_mul hcoord4 hk_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)
    exact pos_integral_of_continuous_nonneg hcont hint_g
      (fun v ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.exp_pos _).le)
      (v₀ := WithLp.toLp 2 ![1, 1]) (by simp [κ, Real.exp_pos])
  refine ⟨hκ_cd, hκ_tail, hf_meas, hf_growth, fun hmat ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hmat
  rw [htrue] at h01
  simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.of_apply, Fin.isValue,
    zero_ne_one, ↓reduceIte, zero_mul, add_zero, map_one, one_apply_eq_self] at h01
  have hL : (-∫ v : EuclideanSpace ℝ (Fin 2), (v 0 * ∇ κ v 1) * f v) =
      4 * ∫ v : EuclideanSpace ℝ (Fin 2), (v 0 ^ 2 * v 1 ^ 2) * κ v := by
    rw [← integral_neg, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [f, hgrad v]; ring)
  have hR : (-∫ v : EuclideanSpace ℝ (Fin 2), (∇ κ v 0 * v 1) * f v) =
      ∫ v : EuclideanSpace ℝ (Fin 2), (v 0 ^ 2 * v 1 ^ 2) * κ v := by
    rw [← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun v ↦ by simp [f, hgrad v]; ring)
  rw [hL, hR] at h01; linarith

/-- Refutes the literal estimator formula `(L⁻¹)ᵀ E[I + v vᵀ f̂(Lv+x, ζ)]` in `main.tex:273`
(`eq: est_L`): for `f = 1` and `L = 1` in `Fin 1`, it evaluates to `2 ≠ 0 = ∂_L h(1, 0)`. -/
theorem erratum_das_est_L_formula :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    ((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ᵀ * Matrix.of fun i j ↦
      ∫ v : EuclideanSpace ℝ (Fin 1), ((if i = j then (1 : ℝ) else 0) +
        v i * v j * f (mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) v + 0))
        ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) ≠
      anisotropicSmoothGradL (stdGaussianDensity (EuclideanSpace ℝ (Fin 1))) f 1 0 := by
  intro f hmat
  have htrue := anisotropicSmoothGradL_eq_gaussian (ι := Fin 1) measurable_const
    (.const 1) (by simp : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0) 0
  have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hmat
  rw [htrue] at h00
  simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.of_apply, Fin.isValue,
    ↓reduceIte, mul_one, f] at h00
  have h1 : (∫ v : EuclideanSpace ℝ (Fin 1), (1 + v 0 * v 0)
      ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) = 2 := by
    have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 * v 0)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (HasSubquadraticExpGrowth.const 1).integrable_coord_mul_coord_stdGaussian
        measurable_const.aestronglyMeasurable 0 0 |>.congr (Filter.Eventually.of_forall fun _ ↦
          by simp)
    rw [integral_add (integrable_const 1) hint2, integral_const, MeasureTheory.probReal_univ,
      smul_eq_mul, mul_one, integral_coord_mul_stdGaussian (ι := Fin 1) 0 0]
    norm_num
  have h2 : (∫ v : EuclideanSpace ℝ (Fin 1), v 0 * v 0 - 1
      ∂stdGaussian (EuclideanSpace ℝ (Fin 1))) = 0 := by
    have hint2 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 * v 0)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (HasSubquadraticExpGrowth.const 1).integrable_coord_mul_coord_stdGaussian
        measurable_const.aestronglyMeasurable 0 0 |>.congr (Filter.Eventually.of_forall fun _ ↦
          by simp)
    rw [integral_sub hint2 (integrable_const 1), integral_coord_mul_stdGaussian (ι := Fin 1) 0 0,
      integral_const, MeasureTheory.probReal_univ, smul_eq_mul, mul_one]
    simp only [↓reduceIte, sub_self]
  rw [h1, h2] at h00
  norm_num at h00

end SmoothingAndDerivativesErrata

section FixedPointsAndVarianceErrata

/-- Refutes `lam^2 (L Lᵀ)⁻¹ → ∇² f(x₀)` (`main.tex:291`, `sec: DAS_growth`): along the explicit
`Fin 1` Gaussian-objective fixed-point sequence `L n = √(1/(n+1)) • 1`, `L n → 0` and
`lam n → 0`, yet `lam n ^ 2 • (L n * (L n)ᵀ)⁻¹ → 0 ≠ ∇² f(0)`. -/
theorem erratum_small_window_lambda_sq :
    let s : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    let lam : ℕ → ℝ := fun n ↦
      (2 * Real.pi) ^ (-(1 : ℝ) / 2) * s n * (1 + s n) ^ (-(3 : ℝ) / 2)
    let L : ℕ → Matrix (Fin 1) (Fin 1) ℝ := fun n ↦ Real.sqrt (s n) • 1
    (∀ n, 0 < lam n ∧ (L n).det ≠ 0 ∧
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ (Fin 1)))
        (gaussianObjective 1 0) 1 1 (lam n) (L n) 0) ∧
      Tendsto lam atTop (𝓝 0) ∧ Tendsto L atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lam n ^ 2 • (L n * (L n)ᵀ)⁻¹) atTop (𝓝 0) ∧
      ¬ Tendsto (fun n ↦ lam n ^ 2 • (L n * (L n)ᵀ)⁻¹) atTop (𝓝 (Optimization.hessianMatrix
        (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 0)) := by
  intro s lam L
  have hs_pos : ∀ n : ℕ, 0 < s n := fun n ↦ inv_pos.mpr (by positivity)
  have hs_lim : Tendsto s atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1s_lim : Tendsto (fun n ↦ (1 + s n) ^ (-(3 : ℝ) / 2)) atTop (𝓝 1) := by
    have h := ((continuousAt_const.add continuousAt_id).rpow_const (f := fun x : ℝ ↦ 1 + x)
      (x := (0 : ℝ)) (p := -(3 : ℝ) / 2) (Or.inl (by norm_num))).tendsto.comp hs_lim
    simpa [Function.comp_def] using h
  have hlam_lim : Tendsto lam atTop (𝓝 0) := by
    simpa [lam] using ((tendsto_const_nhds.mul hs_lim).mul h1s_lim)
  have hL_lim : Tendsto L atTop (𝓝 0) := by
    have hs_sqrt : Tendsto (fun n ↦ Real.sqrt (s n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hs_lim
    simpa [L] using hs_sqrt.smul (tendsto_const_nhds (x := (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  have hLL_inv : ∀ n, (L n * (L n)ᵀ)⁻¹ = (s n)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := fun n ↦ by
    rw [show L n * (L n)ᵀ = s n • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      simp [L, smul_smul, Real.mul_self_sqrt (hs_pos n).le]]
    refine Matrix.inv_eq_right_inv ?_
    simp [smul_smul, (hs_pos n).ne']
  have hfp : ∀ n, 0 < lam n ∧ (L n).det ≠ 0 ∧
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ (Fin 1)))
        (gaussianObjective 1 0) 1 1 (lam n) (L n) 0 := by
    intro n
    have hL_det : (L n).det ≠ 0 := by
      simp only [L, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
      exact (Real.sqrt_pos.mpr (hs_pos n)).ne'
    have hmeas : Measurable (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) := by
      rw [gaussianObjective_def]
      exact (continuous_stdGaussianDensity _).measurable.comp
        ((mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)).continuous.measurable.comp
          (measurable_id.sub measurable_const))
    have hgrowth : HasSubquadraticExpGrowth (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) :=
      HasSubquadraticExpGrowth.of_bounded (M := (2 * Real.pi) ^ (-(1 : ℝ) / 2)) fun y ↦ by
        rw [gaussianObjective_apply, abs_of_nonneg (stdGaussianDensity_nonneg _ _),
          stdGaussianDensity_apply, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one]
        refine mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
          (Real.exp_le_one_iff.mpr ?_)
        rw [neg_div]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_two)
    refine ⟨mul_pos (mul_pos (by positivity) (hs_pos n)) (by positivity), hL_det,
      (isDASFixedPoint_iff_hessian_eq hmeas hgrowth one_ne_zero one_ne_zero (lam n)
        hL_det 0).mpr ⟨?_, (gaussianObjective_anisotropicSmoothGradX_eq_zero_iff
          (by simp : (1 : Matrix (Fin 1) (Fin 1) ℝ).det ≠ 0) (L n) 0 0).mpr rfl⟩⟩
    rw [hessianMatrix_anisotropicSmooth_gaussianObjective_center, hLL_inv n]
    have hLL_sq : L n * (L n)ᵀ = s n • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [L, smul_smul, Real.mul_self_sqrt (hs_pos n).le]
    have hdet : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 * L n)ᵀ * (1 * L n)).det ^ (-(1 : ℝ) / 2) =
        (1 + s n) ^ (-(1 : ℝ) / 2) := by
      rw [Matrix.one_mul,
        show (L n)ᵀ * L n = L n * (L n)ᵀ by ext i j; fin_cases i; fin_cases j; rfl,
        hLL_sq, show (1 : Matrix (Fin 1) (Fin 1) ℝ) + s n • 1 = (1 + s n) • 1 by rw [add_smul,
          one_smul]]
      simp
    have hinv : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 * L n) * (1 * L n)ᵀ)⁻¹ =
        (1 + s n)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [show (1 : Matrix (Fin 1) (Fin 1) ℝ) + (1 * L n) * (1 * L n)ᵀ =
          (1 + s n) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
        rw [Matrix.one_mul, hLL_sq, add_smul, one_smul]]
      refine Matrix.inv_eq_right_inv ?_
      simp [smul_smul, (by positivity : 0 < 1 + s n).ne']
    rw [Fintype.card_fin, Nat.cast_one, hdet, hinv]
    simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 2
    have h1s : 0 < 1 + s n := by positivity
    dsimp only [lam]
    have hrhs : (1 + s n) ^ (-(3 : ℝ) / 2) = (1 + s n) ^ (-(1 : ℝ) / 2) * (1 + s n)⁻¹ := by
      rw [← Real.rpow_neg_one (1 + s n), ← Real.rpow_add h1s]
      congr 1; norm_num
    rw [hrhs, show (2 * Real.pi) ^ (-(1 : ℝ) / 2) * s n *
        ((1 + s n) ^ (-(1 : ℝ) / 2) * (1 + s n)⁻¹) * (s n)⁻¹ =
        (2 * Real.pi) ^ (-(1 : ℝ) / 2) * (1 + s n) ^ (-(1 : ℝ) / 2) * (1 + s n)⁻¹ *
          (s n * (s n)⁻¹) by ring,
      mul_inv_cancel₀ (hs_pos n).ne', mul_one]
  have hsq_eq : (fun n ↦ lam n ^ 2 • (L n * (L n)ᵀ)⁻¹) = fun n ↦
      (lam n * ((2 * Real.pi) ^ (-(1 : ℝ) / 2) * (1 + s n) ^ (-(3 : ℝ) / 2))) •
        (1 : Matrix (Fin 1) (Fin 1) ℝ) := funext fun n ↦ by
    rw [hLL_inv n, smul_smul]; congr 1
    dsimp only [lam]; rw [sq]; field_simp [(hs_pos n).ne']
  have hsq_lim : Tendsto (fun n ↦ lam n ^ 2 • (L n * (L n)ᵀ)⁻¹) atTop (𝓝 0) := by
    rw [hsq_eq]
    simpa using (hlam_lim.mul (tendsto_const_nhds.mul h1s_lim)).smul
      (tendsto_const_nhds (x := (1 : Matrix (Fin 1) (Fin 1) ℝ)))
  have hH_ne : Optimization.hessianMatrix
      (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 0 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    have hgk : gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 =
        stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) :=
      funext fun y ↦ by simp [gaussianObjective_apply]
    rw [hgk, Optimization.hessianMatrix_stdGaussianDensity] at h00
    simp only [PiLp.zero_apply, mul_zero, ↓reduceIte, zero_sub, mul_neg, mul_one,
      Optimization.stdGaussianDensity_zero, Fintype.card_fin, Nat.cast_one, Matrix.zero_apply]
      at h00
    exact (neg_ne_zero.mpr (by positivity)) h00
  exact ⟨hfp, hlam_lim, hL_lim, hsq_lim, fun h ↦ hH_ne (tendsto_nhds_unique h hsq_lim)⟩

/-- Refutes the omitted `1 / 2` Taylor coefficient (`supplimentary_material.tex:78`), the
`- 2 fBar Cov[X_i, Y_i]` covariance sign (`supplimentary_material.tex:94`), and shows that
`paperApproxGradError` reverses the aligned optimum at a true negative-definite Hessian
(`main.tex:298-303`, `supplimentary_material.tex:140-143`). -/
theorem erratum_taylor_and_variance_signs :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -(x 0) ^ 2 / 2
    let v₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    (f (mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) v₁ + 0) ≠
      f 0 + ⟪∇ f 0, mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) v₁⟫_ℝ +
        ⟪mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) v₁,
          mCLM (Optimization.hessianMatrix f 0) (mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) v₁)⟫_ℝ) ∧
    (let X : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦ quadApproxFirstOrder 1 v 0
     let Y : EuclideanSpace ℝ (Fin 1) → ℝ :=
       fun v ↦ quadApproxSecondOrder (Matrix.diagonal ![-4]) 1 v 0
     Var[fun v ↦ (1 : ℝ) * X v + Y v; stdGaussian (EuclideanSpace ℝ (Fin 1))] ≠
       (1 : ℝ) ^ 2 * Var[X; stdGaussian (EuclideanSpace ℝ (Fin 1))] +
         Var[Y; stdGaussian (EuclideanSpace ℝ (Fin 1))] -
         2 * 1 * cov[X, Y; stdGaussian (EuclideanSpace ℝ (Fin 1))]) ∧
    (let H : Matrix (Fin 2) (Fin 2) ℝ := -Matrix.diagonal ![4, 1]
     let L_aligned : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.2, 0.1]
     let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0.1], ![-0.2, 0]]
     paperApproxGradError 1 1 H L_rot < paperApproxGradError 1 1 H L_aligned) := by
  intro f v₁
  have hgrad_eq : ∇ f = fun y : EuclideanSpace ℝ (Fin 1) ↦ -y := funext fun y ↦ by
    have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := y)
    have hd :
        HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (-y)) y := by
      refine (((hp0.pow 2).const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [f]; ring)).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul,
        InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, PiLp.neg_apply]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
  have hgrad0 : ∇ f 0 = 0 := by rw [hgrad_eq]; simp
  have hf_h : Optimization.hessianMatrix f 0 = -1 := by
    have hgderiv :
        HasFDerivAt (∇ f) (-ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
      rw [hgrad_eq]; exact (hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 1))).neg
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) 0 := by
      rw [show fderiv ℝ f =
          fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) (∇ f y)
        from by ext y w; simp [gradient]]
      exact (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.differentiableAt.comp 0
        hgderiv.differentiableAt
    ext i j; fin_cases i; fin_cases j
    change Optimization.hessianMatrix f 0 (0 : Fin 1) (0 : Fin 1) =
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0
    rw [Optimization.hessianMatrix_eq_fderiv_gradient (φ := f) hdiff2 0 0, hgderiv.fderiv]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hgrad0, hf_h]; simp [f, v₁]; norm_num
  · intro X Y
    have hX := variance_quadApproxFirstOrder_coord (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    have hY := variance_quadApproxSecondOrder_fin1 (Matrix.diagonal ![-4]) 1
    have hXY := covariance_quadApproxFirstOrder_secondOrder_coord
      (Matrix.isSymm_diagonal ![-4]) (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    have hZ := variance_taylorQuadStep_coord 1 1 (Matrix.isSymm_diagonal ![-4])
      (1 : Matrix (Fin 1) (Fin 1) ℝ) 0
    have hZX : (fun v : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) * X v + Y v) =
        fun v ↦ taylorQuadStep 1 1 (Matrix.diagonal ![-4]) 1 v 0 := funext fun v ↦ by
      simp [X, Y, taylorQuadStep_apply]
    rw [hZX, hZ, hX, hY, hXY]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; norm_num
  · intro H L_aligned L_rot
    simp only [paperApproxGradError_apply, H, L_aligned, L_rot, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num

/-- Refutes the extraneous `f(xBar)^2` in `Var[X_i(v)]` (`supplimentary_material.tex:99`,
`1 ≠ 4`), the `ν_{jkl}` second-order variance formula (`main.tex:300, 305`,
`supplimentary_material.tex:100, 104, 111, 121`, `24 ≠ 17` at `D = 2, L = 1, H = -1, i = 0`), and
its summed trace expression (`supplimentary_material.tex:130`, `48 ≠ 6`). -/
theorem erratum_second_order_variance_nu_formula :
    (let fBar : ℝ := 2
     let L : Matrix (Fin 1) (Fin 1) ℝ := 1
     Var[fun v : EuclideanSpace ℝ (Fin 1) ↦ quadApproxFirstOrder L v 0;
       stdGaussian (EuclideanSpace ℝ (Fin 1))] ≠
       ∑ j : Fin 1, L 0 j ^ 2 * fBar ^ 2) ∧
    (let L : Matrix (Fin 2) (Fin 2) ℝ := 1
     let H : Matrix (Fin 2) (Fin 2) ℝ := -1
     let M : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * H * L
     let nu : Fin 2 → Fin 2 → Fin 2 → ℝ := fun j k l ↦
       if j = k ∧ k = l then 15 else if j = k ∨ j = l ∨ k = l then 2 else 1
     Var[fun v : EuclideanSpace ℝ (Fin 2) ↦ quadApproxSecondOrder H L v 0;
       stdGaussian (EuclideanSpace ℝ (Fin 2))] ≠
       ∑ j : Fin 2, ∑ k : Fin 2, ∑ l : Fin 2, L 0 j ^ 2 * M k l ^ 2 * nu j k l) ∧
    (let L : Matrix (Fin 2) (Fin 2) ℝ := 1
     let H : Matrix (Fin 2) (Fin 2) ℝ := -1
     let M : Matrix (Fin 2) (Fin 2) ℝ := Lᵀ * H * L
     let J : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
     let L2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ L i j ^ 2
     let M2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ M i j ^ 2
     ∑ i : Fin 2, Var[fun v : EuclideanSpace ℝ (Fin 2) ↦ quadApproxSecondOrder H L v i;
       stdGaussian (EuclideanSpace ℝ (Fin 2))] ≠
       (L * Lᵀ).trace * (M * M).trace + (J * Matrix.of fun i j ↦ L2 i j * M2 i j).trace) := by
  refine ⟨?_, ?_, ?_⟩
  · intro fBar L
    rw [variance_quadApproxFirstOrder_coord]
    simp [L, fBar]
    norm_num
  · intro L H M nu
    have hH : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    rw [variance_quadApproxSecondOrder_coord hH]
    simp [L, H, M, nu, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  · intro L H M J L2 M2
    have hH : H.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    simp_rw [variance_quadApproxSecondOrder_coord hH L]
    simp [L, H, M, J, L2, M2, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num

/-- Refutes the claim (`supplimentary_material.tex:223-227`, `eq: convex_dhdx`) that convexity of
`f` alone implies `∂_x h(L, x) = 0 → ∇ f(x) = 0`: the strictly convex smooth polynomial
`f(x) = x^4/4 + x^3/3 + x^2/2 - x` in `Fin 1` satisfies `∂_x h(1, 0) = 0` yet `∇ f(0) ≠ 0`. -/
theorem erratum_convex_not_sufficient_for_critical :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x ↦ (x 0) ^ 4 / 4 + (x 0) ^ 3 / 3 + (x 0) ^ 2 / 2 - x 0
    ContDiff ℝ 2 f ∧ StrictConvexOn ℝ Set.univ f ∧ HasSubquadraticExpGrowth f ∧
      anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ (Fin 1))) f 1 0 = 0 ∧
      ∇ f 0 ≠ 0 := by
  intro f
  let φ : ℝ → ℝ := fun t ↦ t ^ 4 / 4 + t ^ 3 / 3 + t ^ 2 / 2 - t
  have hf_cd : ContDiff ℝ 2 f := by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := 2)
    exact ((((hp.pow 4).div_const 4).add ((hp.pow 3).div_const 3)).add
      ((hp.pow 2).div_const 2)).sub hp
  have hd1 : ∀ t : ℝ, HasDerivAt φ (t ^ 3 + t ^ 2 + t - 1) t := fun t ↦ by
    have h4 := ((hasDerivAt_pow 4 t).div_const 4).congr_deriv (by ring :
      4 * t ^ (4 - 1) / 4 = t ^ 3)
    have h3 := ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring :
      3 * t ^ (3 - 1) / 3 = t ^ 2)
    have h2 := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring :
      2 * t ^ (2 - 1) / 2 = t)
    exact ((h4.add h3).add h2).sub (hasDerivAt_id t)
  have hderiv1 : deriv φ = fun t : ℝ ↦ t ^ 3 + t ^ 2 + t - 1 := funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t : ℝ, HasDerivAt (deriv φ) (3 * t ^ 2 + 2 * t + 1) t := fun t ↦ by
    rw [hderiv1]
    have h3 := (hasDerivAt_pow 3 t).congr_deriv (by ring : 3 * t ^ (3 - 1) = 3 * t ^ 2)
    have h2 := (hasDerivAt_pow 2 t).congr_deriv (by ring : 2 * t ^ (2 - 1) = 2 * t)
    exact (((h3.add h2).add (hasDerivAt_id t)).sub (hasDerivAt_const t (1 : ℝ))).congr_deriv
      (by ring)
  have hφ_sc : StrictConvexOn ℝ Set.univ φ :=
    strictConvexOn_of_deriv2_pos' convex_univ (fun t _ ↦ (hd1 t).continuousAt.continuousWithinAt)
      fun t _ ↦ by
        change 0 < deriv (deriv φ) t; rw [(hd2 t).deriv]
        nlinarith [sq_nonneg (3 * t + 1)]
  have hf_sc : StrictConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hxy0 : x 0 ≠ y 0 := fun h ↦ hxy (by ext i; fin_cases i; exact h)
    simpa [f, φ] using hφ_sc.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) hxy0 ha hb hab
  have hf_growth : HasSubquadraticExpGrowth f := by
    obtain ⟨C, hC, hC4⟩ := (hasSubquadraticExpGrowth_iff _).mp
      ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 4).add
        ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 3).add
          ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 2).add
            (HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 1))))
    refine (hasSubquadraticExpGrowth_iff _).mpr ⟨C, hC, fun x ↦ ?_⟩
    have h0 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    have h4 : |x 0 ^ 4 / 4| ≤ ‖x‖ ^ 4 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      exact (div_le_self (pow_nonneg (abs_nonneg _) 4) (by norm_num)).trans
        (pow_le_pow_left₀ (abs_nonneg _) h0 4)
    have h3 : |x 0 ^ 3 / 3| ≤ ‖x‖ ^ 3 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      exact (div_le_self (pow_nonneg (abs_nonneg _) 3) (by norm_num)).trans
        (pow_le_pow_left₀ (abs_nonneg _) h0 3)
    have h2 : |x 0 ^ 2 / 2| ≤ ‖x‖ ^ 2 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_self (sq_nonneg _) (by norm_num)).trans (pow_le_pow_left₀ (abs_nonneg _) h0 2)
    have hle : |f x| ≤ ‖x‖ ^ 4 + (‖x‖ ^ 3 + (‖x‖ ^ 2 + ‖x‖ ^ 1)) := by
      dsimp only [f]
      have htri1 := abs_sub (x 0 ^ 4 / 4 + x 0 ^ 3 / 3 + x 0 ^ 2 / 2) (x 0)
      have htri2 := abs_add_le (x 0 ^ 4 / 4 + x 0 ^ 3 / 3) (x 0 ^ 2 / 2)
      have htri3 := abs_add_le (x 0 ^ 4 / 4) (x 0 ^ 3 / 3)
      rw [pow_one]
      linarith
    exact hle.trans ((le_abs_self _).trans (hC4 x))
  have hgrad_f : ∀ y : EuclideanSpace ℝ (Fin 1),
      ∇ f y = EuclideanSpace.single 0 ((y 0) ^ 3 + (y 0) ^ 2 + y 0 - 1) := fun y ↦ by
    have hd : HasFDerivAt f (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1))
        (EuclideanSpace.single 0 ((y 0) ^ 3 + (y 0) ^ 2 + y 0 - 1))) y := by
      refine ((hd1 (y 0)).comp_hasFDerivAt y
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [smul_apply, PiLp.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
        EuclideanSpace.inner_single_left, RCLike.conj_to_real]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hd).gradient
  have hg_growth : HasSubquadraticExpGrowth (fun y ↦ ‖∇ f y‖) := by
    obtain ⟨C, hC, hC3⟩ := (hasSubquadraticExpGrowth_iff _).mp
      ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 3).add
        ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 2).add
          ((HasSubquadraticExpGrowth.pow_norm (ι := Fin 1) 1).add
            (HasSubquadraticExpGrowth.const 1))))
    refine (hasSubquadraticExpGrowth_iff _).mpr ⟨C, hC, fun y ↦ ?_⟩
    have h0 : |y 0| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y 0
    have hle : ‖∇ f y‖ ≤ ‖y‖ ^ 3 + (‖y‖ ^ 2 + (‖y‖ ^ 1 + 1)) := by
      rw [hgrad_f y, PiLp.norm_single, Real.norm_eq_abs]
      have h3 : |y 0 ^ 3| ≤ ‖y‖ ^ 3 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h0 3
      have h2 : |y 0 ^ 2| ≤ ‖y‖ ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
      have htri1 := abs_sub (y 0 ^ 3 + y 0 ^ 2 + y 0) 1
      have htri2 := abs_add_le (y 0 ^ 3 + y 0 ^ 2) (y 0)
      have htri3 := abs_add_le (y 0 ^ 3) (y 0 ^ 2)
      rw [abs_one] at htri1
      rw [pow_one]
      linarith
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hle.trans ((le_abs_self _).trans (hC3 y))
  have hsm0 :
      anisotropicSmoothGradX (stdGaussianDensity (EuclideanSpace ℝ (Fin 1))) f 1 0 = 0 := by
    rw [anisotropicSmoothGradX_eq_integral_gradient (hf_cd.of_le (by norm_num))
      hf_growth hg_growth 1 0]
    have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ ∇ f (mCLM 1 v + 0))
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (hg_growth.comp_affine (mCLM 1) 0).integrable_stdGaussian
        ((hf_cd.continuous_gradient (by norm_num)).comp (by fun_prop)).norm.aestronglyMeasurable
        |>.mono' ((hf_cd.continuous_gradient (by norm_num)).comp (by fun_prop)).aestronglyMeasurable
          (Filter.Eventually.of_forall fun _ ↦ le_rfl)
    ext i; fin_cases i
    change (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (∫ v, ∇ f (mCLM 1 v + 0) ∂stdGaussian _) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integral_comp_comm hint]
    have hi3 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 * v 0 * v 0)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (integrable_coord_pow_stdGaussian (0 : Fin 1) 3).congr
        (Filter.Eventually.of_forall fun v ↦ by ring)
    have hi2 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0 * v 0)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (integrable_coord_pow_stdGaussian (0 : Fin 1) 2).congr
        (Filter.Eventually.of_forall fun v ↦ by ring)
    have hi1 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
        (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      (integrable_coord_pow_stdGaussian (0 : Fin 1) 1).congr
        (Filter.Eventually.of_forall fun v ↦ by ring)
    have hi32 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
        v 0 * v 0 * v 0 + v 0 * v 0) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      hi3.add hi2
    have hi321 : Integrable (fun v : EuclideanSpace ℝ (Fin 1) ↦
        v 0 * v 0 * v 0 + v 0 * v 0 + v 0) (stdGaussian (EuclideanSpace ℝ (Fin 1))) :=
      hi32.add hi1
    have hfun : (fun v : EuclideanSpace ℝ (Fin 1) ↦
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) (∇ f (mCLM 1 v + 0))) =
        fun v ↦ v 0 * v 0 * v 0 + v 0 * v 0 + v 0 - 1 := funext fun v ↦ by
      simp [hgrad_f]; ring
    rw [hfun, integral_sub hi321 (integrable_const 1),
      integral_add hi32 hi1, integral_add hi3 hi2,
      integral_coord_three_stdGaussian (ι := Fin 1) 0 0 0,
      integral_coord_mul_stdGaussian (ι := Fin 1) 0 0,
      integral_coord_stdGaussian (ι := Fin 1) 0, integral_const,
      MeasureTheory.probReal_univ, smul_eq_mul, mul_one]
    simp
  refine ⟨hf_cd, hf_sc, hf_growth, hsm0, fun h ↦ ?_⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) 0
  rw [hgrad_f 0] at h0; norm_num at h0

/-- Refutes the literal Gaussian-objective fixed-point and Hessian constants in
`supplimentary_material.tex:237, 240, 243, 247, 251, 255` (`sec: fGaussian`,
`eq: fixed_points_Gaussian`): non-normal `Mᵀ M ≠ M Mᵀ`, negative-definite fixed-point LHS vs
positive-definite RHS, missing `(2π)^{-D/2} det(...)^{-1/2} (1 + ML(ML)ᵀ)⁻¹` factors, wrong
`4, 2` kernel Hessian factors, `∫ κ(v) κ(MLv) dv < 1`, and strictly positive quadratic
Gaussian integral. -/
theorem erratum_gaussian_fixed_point_constants :
    (let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
     M.det ≠ 0 ∧ Mᵀ * M ≠ M * Mᵀ ∧
       -(2 * Real.pi)⁻¹ • (Mᵀ * M) ≠ M * Mᵀ) ∧
    (∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {αL αx lam : ℝ}
      {L M : Matrix ι ι ℝ} {xBar x : EuclideanSpace ℝ ι},
      αL ≠ 0 → αx ≠ 0 → L.det ≠ 0 → M.det ≠ 0 →
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ ι))
        (gaussianObjective M xBar) αL αx lam L x →
      -(lam • (L * Lᵀ)⁻¹) ≠ M * Mᵀ) ∧
    (Optimization.hessianMatrix
      (fun y ↦ anisotropicSmooth (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 1 y) 0 ≠
      (1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ) ∧
    (Optimization.hessianMatrix
      (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 0 ≠
      -(2 : ℝ) • ((2 * Real.pi) ^ (-(1 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ))) ∧
    (∫ v : EuclideanSpace ℝ (Fin 1), stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v *
      gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (mCLM 1 v) ≠ 1) ∧
    (0 < ∫ v : EuclideanSpace ℝ (Fin 1), stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v *
      (mCLM ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * 1) v 0) ^ 2 *
        gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (mCLM 1 v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro M
    have hM : M.det ≠ 0 := by simp [M, Matrix.det_fin_two]
    refine ⟨hM, fun h ↦ ?_, fun h ↦ ?_⟩
    · have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h
      simp [M, Matrix.mul_apply, Fin.sum_univ_two] at h00
    · have h00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℝ ↦ X 0 0) h
      have hL00 : (-(2 * Real.pi)⁻¹ • (Mᵀ * M)) 0 0 = -(2 * Real.pi)⁻¹ := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_two]
      have hR00 : (M * Mᵀ) 0 0 = 2 := by
        simp [M, Matrix.mul_apply, Fin.sum_univ_two]
        norm_num
      rw [hL00, hR00] at h00
      have hpos : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
      linarith
  · intro ι _ _ _ αL αx lam L M xBar x hαL hαx hL hM hfp heq
    obtain ⟨_, hlam, _⟩ := dasFixedPoint_gaussianObjective_proportional hαL hαx hL hM hfp
    have hSinv : ((L * Lᵀ)⁻¹).PosDef :=
      (Matrix.posDef_mul_transpose_of_isUnit_det hL.isUnit).inv
    have hMMt : (M * Mᵀ).PosDef := Matrix.posDef_mul_transpose_of_isUnit_det hM.isUnit
    let v : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun _ ↦ 1)
    have hv : v ≠ 0 := fun h ↦ one_ne_zero (congrFun (congrArg WithLp.ofLp h)
      (Classical.arbitrary ι))
    have hne : (fun i ↦ v i) ≠ 0 := fun h ↦ hv (PiLp.ext fun i ↦ congrFun h i)
    have h1 : 0 < ⟪v, mCLM (L * Lᵀ)⁻¹ v⟫_ℝ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply, dotProduct_comm]
        using hSinv.dotProduct_mulVec_pos hne
    have h2 : 0 < ⟪v, mCLM (M * Mᵀ) v⟫_ℝ := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanCLM_apply, dotProduct_comm]
        using hMMt.dotProduct_mulVec_pos hne
    have hcon := congrArg (fun X : Matrix ι ι ℝ ↦ ⟪v, mCLM X v⟫_ℝ) heq
    rw [map_neg, map_smul, neg_apply, smul_apply, inner_neg_right, inner_smul_right] at hcon
    nlinarith
  · intro h
    rw [hessianMatrix_anisotropicSmooth_gaussianObjective_center] at h
    have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) h
    simp only [Fintype.card_fin, Nat.cast_one, Matrix.one_mul, Matrix.transpose_one,
      Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_one] at h00
    have hpos : 0 < (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
        ((1 : ℝ) + 1) ^ (-(1 : ℝ) / 2) * ((1 : ℝ) + 1)⁻¹ := by positivity
    simp at h00; linarith
  · intro h
    have h00 := congrArg (fun X : Matrix (Fin 1) (Fin 1) ℝ ↦ X 0 0) h
    have hgk : gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 =
        stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) :=
      funext fun y ↦ by simp [gaussianObjective_apply]
    rw [hgk, Optimization.hessianMatrix_stdGaussianDensity] at h00
    simp only [PiLp.zero_apply, mul_zero, ↓reduceIte, zero_sub, mul_neg, mul_one,
      Optimization.stdGaussianDensity_zero, Fintype.card_fin, Nat.cast_one, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, neg_mul] at h00
    have hp : (0 : ℝ) < (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by positivity
    linarith
  · have h_eq : ∫ v : EuclideanSpace ℝ (Fin 1),
        stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v *
          gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (mCLM 1 v) =
        anisotropicSmooth (gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0) 1 0 := by
      simp [anisotropicSmooth_apply]
    rw [h_eq, anisotropicSmooth_gaussianObjective]
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have h1 : (2 * Real.pi) ^ (-(1 : ℝ) / 2) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg h2pi (by norm_num)
    simp only [Fintype.card_fin, Nat.cast_one, Matrix.one_mul, Matrix.transpose_one, sub_self,
      map_zero, inner_zero_right, mul_zero, Real.exp_zero, mul_one]
    have h2 : ((1 : Matrix (Fin 1) (Fin 1) ℝ) + 1).det ^ (-(1 : ℝ) / 2) < 1 := by
      simp only [Matrix.det_fin_one, Matrix.add_apply, Matrix.one_apply, ↓reduceIte]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    exact ne_of_lt ((mul_le_mul_of_nonneg_left h2.le (by positivity)).trans_lt (by simpa using h1))
  · let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun v ↦
      stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v *
        (mCLM ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * 1) v 0) ^ 2 *
        gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (mCLM 1 v)
    have hg_eq : g = fun v ↦ stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v *
        (mCLM ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * 1) v 0) ^ 2 *
        stdGaussianDensity (EuclideanSpace ℝ (Fin 1))
          (mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) (v - 0)) :=
      funext fun v ↦ by simp [g, gaussianObjective_apply]
    have hcont : Continuous g := by
      rw [hg_eq]
      exact (((Optimization.contDiff_stdGaussianDensity (ι := Fin 1)).continuous.mul
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp
          (mCLM ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * 1)).continuous).pow 2)).mul
        ((Optimization.contDiff_stdGaussianDensity (ι := Fin 1)).continuous.comp
          ((mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ)).continuous.comp
            (continuous_id.sub continuous_const))))
    have hbd : Integrable g volume := by
      have hstd := integrable_stdGaussianDensity_mul_of_stdGaussian
        (integrable_coord_pow_stdGaussian (0 : Fin 1) 2)
      refine (hstd.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))).mono' hcont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v ↦ ?_)
      have hg_le : gaussianObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 (mCLM 1 v) ≤
          (2 * Real.pi) ^ (-(1 : ℝ) / 2) := by
        rw [gaussianObjective_apply, stdGaussianDensity_apply, finrank_euclideanSpace,
          Fintype.card_fin, Nat.cast_one]
        refine mul_le_of_le_one_right (Real.rpow_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) _)
          (Real.exp_le_one_iff.mpr ?_)
        rw [neg_div]
        exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_two)
      have hnn : 0 ≤ g v := by
        dsimp only [g]; rw [gaussianObjective_apply]
        exact mul_nonneg (mul_nonneg (stdGaussianDensity_nonneg _ _) (sq_nonneg _))
          (stdGaussianDensity_nonneg _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      dsimp only [g]; simp only [Matrix.one_mul, Matrix.transpose_one, map_one, one_apply_eq_self]
      rw [show mCLM (1 : Matrix (Fin 1) (Fin 1) ℝ) v = v by simp] at hg_le
      calc stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v * (v 0) ^ 2 * gaussianObjective 1 0 v
          ≤ stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v * (v 0) ^ 2 *
              (2 * Real.pi) ^ (-(1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left hg_le
              (mul_nonneg (stdGaussianDensity_nonneg _ _) (sq_nonneg _))
        _ = (2 * Real.pi) ^ (-(1 : ℝ) / 2) *
              (stdGaussianDensity (EuclideanSpace ℝ (Fin 1)) v * (v 0) ^ 2) := by ring
    exact pos_integral_of_continuous_nonneg hcont hbd
      (fun v ↦ by
        dsimp only [g]; rw [gaussianObjective_apply]
        exact mul_nonneg (mul_nonneg (stdGaussianDensity_nonneg _ _) (sq_nonneg _))
          (stdGaussianDensity_nonneg _ _))
      (v₀ := EuclideanSpace.single 0 1) (by
        dsimp only [g]; rw [gaussianObjective_apply]
        have hsq : (mCLM ((1 : Matrix (Fin 1) (Fin 1) ℝ) * 1ᵀ * 1)
            (EuclideanSpace.single 0 1) 0) ^ 2 = 1 := by simp
        rw [hsq, mul_one]
        exact mul_pos (stdGaussianDensity_pos _ _) (stdGaussianDensity_pos _ _))

/-- Refutes the claim (`main.tex:307`, `supplimentary_material.tex:197, 208`,
Figure `variancedx.png`) that unweighted gradient error is minimized at the DAS fixed point
`-(λ (L Lᵀ)⁻¹) = H`: for `M = diag(1, 2)` (`A = diag(1, 4)`), the fixed point
`L_fp = diag(0.2, 0.1)` (anti-ordered with `A`) is strictly beaten by `π/2`-rotated `L_rot` in
`leadingTaylorGradError` (`0.0285 < 0.042`), `exactTaylorGradError` at both `-A` (`0.03265875 <
0.04248`) and the true Gaussian Hessian `∇² f(0)`, and unweighted `gaussianObjective` step
variance, while achieving strictly smaller curvature-weighted step variance than `L_rot`. -/
theorem erratum_fixed_point_unweighted_error_reversal :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Mᵀ * M
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := gaussianObjective M 0
    let L_fp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0.2, 0.1]
    let L_rot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0.1], ![-0.2, 0]]
    let lam : ℝ := (2 * Real.pi)⁻¹ * (25 / 676)
    M.det ≠ 0 ∧ L_fp.det ≠ 0 ∧
      IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ (Fin 2))) f 1 1 lam L_fp 0 ∧
      leadingTaylorGradError 1 1 (1 / 2) (-A) L_rot <
        leadingTaylorGradError 1 1 (1 / 2) (-A) L_fp ∧
      exactTaylorGradError 1 1 (1 / 2) (-A) L_rot <
        exactTaylorGradError 1 1 (1 / 2) (-A) L_fp ∧
      exactTaylorGradError 1 (f 0) (1 / 2) (Optimization.hessianMatrix f 0) L_rot <
        exactTaylorGradError 1 (f 0) (1 / 2) (Optimization.hessianMatrix f 0) L_fp ∧
      (∫ v : EuclideanSpace ℝ (Fin 2), ‖f (mCLM L_rot v + 0) • mCLM L_rot v‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) <
        ∫ v : EuclideanSpace ℝ (Fin 2), ‖f (mCLM L_fp v + 0) • mCLM L_fp v‖ ^ 2
          ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
      (∫ v : EuclideanSpace ℝ (Fin 2), ⟪mCLM L_fp v, mCLM A (mCLM L_fp v)⟫_ℝ *
          (f (mCLM L_fp v + 0)) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 2)) <
        ∫ v : EuclideanSpace ℝ (Fin 2), ⟪mCLM L_rot v, mCLM A (mCLM L_rot v)⟫_ℝ *
          (f (mCLM L_rot v + 0)) ^ 2 ∂stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro M A f L_fp L_rot lam
  have hM : M.det ≠ 0 := by simp [M]
  have hL : L_fp.det ≠ 0 := by simp [L_fp]; norm_num
  have hmeas : Measurable f := by
    change Measurable (gaussianObjective M 0); rw [gaussianObjective_def]
    exact (continuous_stdGaussianDensity _).measurable.comp
      ((mCLM M).continuous.measurable.comp (measurable_id.sub measurable_const))
  have hgrowth : HasSubquadraticExpGrowth f :=
    HasSubquadraticExpGrowth.of_bounded (M := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2))
      fun y ↦ by
        change |gaussianObjective M 0 y| ≤ _
        rw [gaussianObjective_apply, abs_of_nonneg (stdGaussianDensity_nonneg _ _),
          stdGaussianDensity_apply, finrank_euclideanSpace]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
  have hfp : IsDASFixedPoint (stdGaussianDensity (EuclideanSpace ℝ (Fin 2))) f 1 1 lam L_fp 0 := by
    refine (isDASFixedPoint_iff_hessian_eq hmeas hgrowth one_ne_zero one_ne_zero lam hL
      0).mpr ⟨?_, (gaussianObjective_anisotropicSmoothGradX_eq_zero_iff hM L_fp 0 0).mpr rfl⟩
    rw [hessianMatrix_anisotropicSmooth_gaussianObjective_center]
    have hML1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M * L_fp)ᵀ * (M * L_fp) =
        Matrix.diagonal ![26 / 25, 26 / 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, L_fp] <;> norm_num
    have hML2 : (1 : Matrix (Fin 2) (Fin 2) ℝ) + (M * L_fp) * (M * L_fp)ᵀ =
        Matrix.diagonal ![26 / 25, 26 / 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, L_fp] <;> norm_num
    have hML2_inv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) +
        (M * L_fp) * (M * L_fp)ᵀ)⁻¹ = Matrix.diagonal ![25 / 26, 25 / 26] := by
      rw [hML2]; refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hLL_inv : (L_fp * L_fpᵀ)⁻¹ = Matrix.diagonal ![25, 100] := by
      refine Matrix.inv_eq_right_inv ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L_fp, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hpi : (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) = (2 * Real.pi)⁻¹ := by
      simp [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hdet : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + (M * L_fp)ᵀ * (M * L_fp)).det ^
        (-(1 : ℝ) / 2) = 25 / 26 := by
      rw [hML1, Matrix.det_diagonal, Fin.prod_univ_two]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [hLL_inv, hML2_inv, hpi, hdet]
    ext i j; fin_cases i <;> fin_cases j <;> simp [lam, M] <;> ring
  have hA : (-A).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_neg]; simp only [A, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hf0 : f 0 = (2 * Real.pi)⁻¹ := by
    simp only [f, gaussianObjective_apply, sub_zero, map_zero, Optimization.stdGaussianDensity_zero,
      Fintype.card_fin, Nat.cast_ofNat]
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hHess_f : Optimization.hessianMatrix f 0 = -((2 * Real.pi)⁻¹ • A) := by
    have hfd_f : ∀ y : EuclideanSpace ℝ (Fin 2), HasFDerivAt f
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (-f y • mCLM A y)) y := fun y ↦ by
      have hf_def : f = fun z ↦ stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) (mCLM M z) := by
        ext z; simp [f, gaussianObjective_apply]
      have hfd1 := ((Optimization.hasGradientAt_stdGaussianDensity
        (mCLM M y)).hasFDerivAt.comp y (mCLM M).hasFDerivAt)
      rw [hf_def]
      refine hfd1.congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
        inner_neg_left, inner_smul_left, RCLike.conj_to_real, neg_smul]
      have hadj : ⟪mCLM M y, mCLM M w⟫_ℝ = ⟪mCLM A y, w⟫_ℝ := by
        have ha := ContinuousLinearMap.adjoint_inner_left (mCLM M) w (mCLM M y)
        rw [Matrix.adjoint_toEuclideanCLM, Matrix.conjTranspose_eq_transpose_of_trivial] at ha
        rw [← ha]
        simp [A, map_mul]
      rw [hadj]
    have hgrad_f : ∀ y : EuclideanSpace ℝ (Fin 2), ∇ f y = -f y • mCLM A y := fun y ↦
      (hasGradientAt_iff_hasFDerivAt.mpr (hfd_f y)).gradient
    have hf_diff0 : HasFDerivAt f (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      simpa using hfd_f 0
    have hgderiv : HasFDerivAt (∇ f) (-(f 0) • mCLM A) 0 := by
      rw [show ∇ f = fun y ↦ -(f y) • mCLM A y from funext hgrad_f]
      refine (hf_diff0.neg.smul (mCLM A).hasFDerivAt).congr_fderiv ?_
      ext w; simp
    have hdiff2 : DifferentiableAt ℝ (fderiv ℝ f) 0 := by
      rw [show fderiv ℝ f =
          fun y ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) (∇ f y) from
        by ext y w; simp [gradient]]
      exact (InnerProductSpace.toDual ℝ _).toContinuousLinearMap.differentiableAt.comp 0
        hgderiv.differentiableAt
    ext j k
    rw [Optimization.hessianMatrix_eq_fderiv_gradient hdiff2 j k, hgderiv.fderiv, hf0]
    simp only [neg_smul, neg_apply, smul_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.toEuclideanCLM_apply_apply, Matrix.neg_apply, Matrix.smul_apply]
    have hAsym : A k j = A j k := by
      change (Mᵀ * M) k j = (Mᵀ * M) j k
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
    simp [hAsym]
  have hexact_scale : ∀ (c : ℝ) (L : Matrix (Fin 2) (Fin 2) ℝ),
      exactTaylorGradError 1 c (1 / 2) (c • (-A)) L =
        c ^ 2 * exactTaylorGradError 1 1 (1 / 2) (-A) L := fun c L ↦ by
    rw [exactTaylorGradError_eq 1 c (1 / 2) (hA.smul c), exactTaylorGradError_eq 1 1 (1 / 2) hA]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  have hexact_negA :
      exactTaylorGradError 1 1 (1 / 2) (-A) L_rot <
        exactTaylorGradError 1 1 (1 / 2) (-A) L_fp := by
    rw [exactTaylorGradError_eq 1 1 (1 / 2) hA, exactTaylorGradError_eq 1 1 (1 / 2) hA]
    simp only [A, M, L_fp, L_rot, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    norm_num
  refine ⟨hM, hL, hfp, ?_, hexact_negA, ?_, ?_, witness_curvatureWeighted_aligned_lt_rotated⟩
  · simp only [leadingTaylorGradError_apply, A, M, L_fp, L_rot, Matrix.trace, Matrix.diag_apply,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.transpose_apply, Matrix.neg_apply,
      Matrix.diagonal_apply, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · rw [hHess_f, hf0, ← smul_neg, hexact_scale, hexact_scale]
    exact mul_lt_mul_of_pos_left hexact_negA (by positivity)
  · simp only [f]
    rw [gaussianObjective_unweighted_step_variance M L_rot 0,
      gaussianObjective_unweighted_step_variance M L_fp 0,
      mul_assoc ((2 * Real.pi) ^ _), mul_assoc ((2 * Real.pi) ^ _)]
    refine mul_lt_mul_of_pos_left ?_ (by positivity)
    have hB1 : 1 + (2 : ℝ) • (L_fpᵀ * (Mᵀ * M) * L_fp) = Matrix.diagonal ![27 / 25, 27 / 25] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M, L_fp] <;> norm_num
    have hB2 : 1 + (2 : ℝ) • (L_rotᵀ * (Mᵀ * M) * L_rot) = Matrix.diagonal ![33 / 25, 51 / 50] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M, L_rot, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hdiag_inv : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 →
        (Matrix.diagonal ![a, b])⁻¹ = Matrix.diagonal ![a⁻¹, b⁻¹] := fun a b ha hb ↦
      Matrix.inv_eq_left_inv (by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb])
    rw [hB1, hB2, Matrix.det_diagonal, Matrix.det_diagonal,
      hdiag_inv _ _ (by norm_num) (by norm_num), hdiag_inv _ _ (by norm_num) (by norm_num)]
    simp only [Fin.prod_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, L_fp, L_rot, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply]
    norm_num
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast ((1683 / 1250 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]
    norm_num

end FixedPointsAndVarianceErrata

section AlgorithmAndSmoothingErrata

/-- Refutes the argument order `L x + v` in Algorithm 1 line 289 (`supplimentary_material.tex:289`)
vs the true sampling point `L v + x`, and refutes equality between the pseudocode and prose
adaptive step sizes (`supplimentary_material.tex:293` vs `316`) and the missing `-D` exponent
in `f_γ(x) = γ ∫ κ((x - u)/γ) f(u) du` (`supplimentary_material.tex:579`). -/
theorem erratum_algo_and_smoothing_gamma :
    (let L : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
     let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
     let v : EuclideanSpace ℝ (Fin 1) := 0
     mCLM L x + v ≠ mCLM L v + x) ∧
    adaptiveStepSqrt 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • 1) ≠
      adaptiveStepLin 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) ((2 : ℝ) • 1) ∧
    (2 : ℝ) * ∫ u : EuclideanSpace ℝ (Fin 2),
        stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ)⁻¹ • (0 - u)) * 1 ≠
      isotropicSmooth (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro L x v h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp [L, x, v] at h0
  · intro h
    have hlt_w : windowNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) <
        windowNorm ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [windowNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hw : (0 : ℝ) < windowNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        (windowNorm_pos_iff _).mpr one_ne_zero
      linarith
    have hlt := (adaptiveStepLin_lt_adaptiveStepSqrt_lt_dt (ι := Fin 1) zero_lt_one
      (one_ne_zero : (1 : Matrix (Fin 1) (Fin 1) ℝ) ≠ 0) hlt_w).1
    exact hlt.ne' h
  · have h_lhs : (2 : ℝ) * ∫ u : EuclideanSpace ℝ (Fin 2),
        stdGaussianDensity (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ)⁻¹ • (0 - u)) * 1 = 8 := by
      simp_rw [mul_one, zero_sub, smul_neg, stdGaussianDensity_neg]
      rw [(volume : Measure (EuclideanSpace ℝ (Fin 2))).integral_comp_smul
        (stdGaussianDensity (EuclideanSpace ℝ (Fin 2))) (2 : ℝ)⁻¹]
      simp only [finrank_euclideanSpace, Fintype.card_fin, abs_inv, smul_eq_mul,
        Optimization.integral_stdGaussianDensity, mul_one]
      norm_num
    have h_rhs : isotropicSmooth (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 2 0 = 1 := by
      simp [isotropicSmooth_apply, PaperLib.Optimization.gaussianSmooth_const]
    rw [h_lhs, h_rhs]; norm_num

end AlgorithmAndSmoothingErrata

end

end Papers.arxiv_2405_01731
