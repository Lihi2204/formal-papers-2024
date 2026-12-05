module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bespalov, Dirk Praetorius, Thomas
   Round, Andrey Savinov, "Goal-Oriented Error Estimation and Adaptivity for Stochastic
   Collocation FEM", arXiv:2406.05028, https://arxiv.org/abs/2406.05028. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05028.SpatialDiscrete

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.NumberTheory.ZetaValues

/-!
# Planar Fourier Random Fields and Benchmark Problem Setups 1–4

This module formalizes Section 6 of Bespalov, Praetorius, Round, and Savinov (`arXiv:2406.05028`,
`goascfem_revised.tex`, lines 1692–2064): uniform marginal and product probability measures on
`[-1, 1]^M`, planar Fourier-mode expansions ordered by total degree with dimension-free uniform
ellipticity bounds via `ζ(2) = π^2 / 6`, benchmark planar domains, reusable `H^{-1}(D)` and
convection bilinear constructors, SC-FEM bilinear goal evaluation, and Setups 1–4.

## Main declarations

* `uniformIccMarginal`, `integral_uniformIccMarginal`, `integral_val_uniformIccMarginal`,
  `uniformParamMeasure`: normalized uniform marginal and product probability measures on `Γ`.
* `fourierOrder`, `fourierBeta1`, `fourierBeta2`, `fourierModeCoeff`, `fourierAffineField`,
  `fourierAffineMin`, `fourierAffineMax`, `fourierExpField`: planar Fourier random fields.
* `lShapedOpens`, `wedgeSlitOpens`, `setup2Opens`, `boundedWeightLinearFunctional`,
  `constantOneForcing`, `subdomainAvgFunctional`, `partialDerivSubdomainForcing`,
  `boundedConvectionBilin`, `goalFunctional_bilinear_scInterpLp`: domains and QoI constructors.
* `setup1Problem`, `setup1Goal`, `setup2Problem`, `setup2Goal`, `setup3Problem`, `setup3LinearQoI`,
  `setup3SpatialGoal`, `setup4Problem`, `setup4Bilin`, `setup4SpatialGoal`: benchmark Setups 1–4.

## Source correspondence

* `goascfem_revised.tex`, Section 6 (`\label{sec:numerics}`, `\eqref{kll}`,
  `\eqref{diff_coeff_Fourier}`, `\eqref{eq:MS:example:RHS}`, `\eqref{eq:MS:example:goal}`,
  lines 1692–2064).

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05028

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Topology

local notation "Euc2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Uniform Marginal and Product Probability Measure on `[-1, 1]^M` -/

section UniformParametricMeasure

/-- Normalized uniform Lebesgue marginal measure `dπ_m(y_m) = (1 / 2) dy_m` on `[-1, 1]`. -/
def uniformIccMarginal : Measure (Set.Icc (-1 : ℝ) 1) :=
  (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val volume
theorem uniformIccMarginal_def :
    uniformIccMarginal = (2 : ℝ≥0∞)⁻¹ • Measure.comap Subtype.val volume := by rfl

/-- `uniformIccMarginal` is a probability measure on `[-1, 1]`. -/
instance instIsProbabilityMeasureUniformIccMarginal :
    IsProbabilityMeasure uniformIccMarginal where
  measure_univ := by
    rw [uniformIccMarginal_def, smul_apply, smul_eq_mul,
      (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
      Subtype.coe_image_univ, Real.volume_Icc]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem integral_uniformIccMarginal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ y : Set.Icc (-1 : ℝ) 1, g (y : ℝ) ∂uniformIccMarginal =
      (1 / 2 : ℝ) • ∫ t in Set.Icc (-1 : ℝ) 1, g t ∂volume := by
  let ι : Set.Icc (-1 : ℝ) 1 → ℝ := Subtype.val
  have hemb : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hmap : Measure.map ι (Measure.comap ι (volume : Measure ℝ)) =
      volume.restrict (Set.Icc (-1 : ℝ) 1) := by
    ext s hs; rw [Measure.map_apply hemb.measurable hs, hemb.comap_apply,
      Measure.restrict_apply hs, Subtype.image_preimage_coe, Set.inter_comm]
  rw [uniformIccMarginal_def, integral_smul_measure, ← hemb.integral_map, hmap]
  congr 1; norm_num

theorem integral_val_uniformIccMarginal :
    ∫ y : Set.Icc (-1 : ℝ) 1, (y : ℝ) ∂uniformIccMarginal = 0 := by
  rw [integral_uniformIccMarginal (fun t : ℝ ↦ t), smul_eq_mul]
  have hpre : Neg.neg ⁻¹' Set.Icc (-1 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 := by
    ext t; simp only [Set.mem_preimage, Set.mem_Icc]
    exact ⟨fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨a, b⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hsymm := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding (fun t : ℝ ↦ t) (Set.Icc (-1 : ℝ) 1)
  rw [hpre, integral_neg] at hsymm; linarith

/-- Uniform product probability measure `π = ∏_{m=1}^M ((1 / 2) dy_m)` on `Γ = [-1, 1]^M`. -/
def uniformParamMeasure (M : ℕ) : Measure (ParamDomain M) :=
  paramMeasure (fun _ : Fin M ↦ uniformIccMarginal)
theorem uniformParamMeasure_def (M : ℕ) :
    uniformParamMeasure M = paramMeasure (fun _ : Fin M ↦ uniformIccMarginal) := by rfl
/-- `uniformParamMeasure M` is a probability measure on `[-1, 1]^M`. -/
instance instIsProbabilityMeasureUniformParamMeasure (M : ℕ) :
    IsProbabilityMeasure (uniformParamMeasure M) := by
  rw [uniformParamMeasure_def]; infer_instance

end UniformParametricMeasure

/-! ### 2. Planar Fourier-Mode Random Fields `h(x, y)` and `exp(h(x, y))` -/

section PlanarFourierRandomFields

/-- Total order `k(m) = ⌊-1/2 + √(1/4 + 2m)⌋` of the `m`-th planar Fourier mode. -/
def fourierOrder (m : ℕ) : ℕ := Int.toNat ⌊-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ))⌋
theorem fourierOrder_def (m : ℕ) :
    fourierOrder m = Int.toNat ⌊-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ))⌋ := by rfl
@[simp] theorem coe_fourierOrder (m : ℕ) :
    (fourierOrder m : ℤ) = ⌊-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ))⌋ := by
  rw [fourierOrder_def]; refine Int.toNat_of_nonneg (Int.floor_nonneg.mpr ?_)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith [Real.le_sqrt_of_sq_le (show (1 / 2 : ℝ) ^ 2 ≤ 1 / 4 + 2 * (m : ℝ) by linarith)]

private lemma two_mul_tri_div_two (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) := by
  obtain ⟨r, hr⟩ := Nat.even_mul_succ_self k; omega

private lemma fourierOrder_mul_bounds (m : ℕ) :
    fourierOrder m * (fourierOrder m + 1) ≤ 2 * m ∧
      2 * m < fourierOrder m * (fourierOrder m + 1) + 2 * fourierOrder m + 2 := by
  set k := fourierOrder m
  have hfl : (k : ℝ) ≤ -(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ)) := by
    simpa only [← coe_fourierOrder m, Int.cast_natCast] using
      Int.floor_le (-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ)))
  have hlt : -(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ)) < (k : ℝ) + 1 := by
    simpa only [← coe_fourierOrder m, Int.cast_natCast] using
      Int.lt_floor_add_one (-(1 / 2 : ℝ) + Real.sqrt (1 / 4 + 2 * (m : ℝ)))
  have hlo := mul_self_le_mul_self (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2)
    (show (k : ℝ) + 1 / 2 ≤ Real.sqrt (1 / 4 + 2 * (m : ℝ)) by linarith)
  have hhi := mul_self_lt_mul_self (Real.sqrt_nonneg _)
    (show Real.sqrt (1 / 4 + 2 * (m : ℝ)) < (k : ℝ) + 3 / 2 by linarith)
  rw [← sq, ← sq, Real.sq_sqrt (by positivity)] at hlo hhi
  exact ⟨by exact_mod_cast (show (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * (m : ℝ) by linarith),
    by exact_mod_cast (show 2 * (m : ℝ) < (k : ℝ) * ((k : ℝ) + 1) + 2 * (k : ℝ) + 2 by linarith)⟩

theorem fourierOrder_tri_le (m : ℕ) : fourierOrder m * (fourierOrder m + 1) / 2 ≤ m := by
  have h := (fourierOrder_mul_bounds m).1; have ht := two_mul_tri_div_two (fourierOrder m); omega
theorem le_fourierOrder_tri_add (m : ℕ) :
    m ≤ fourierOrder m * (fourierOrder m + 1) / 2 + fourierOrder m := by
  have h := (fourierOrder_mul_bounds m).2; have ht := two_mul_tri_div_two (fourierOrder m); omega

private lemma fourierOrder_eq_of_bounds {m k : ℕ}
    (hlo : k * (k + 1) / 2 ≤ m) (hhi : m ≤ k * (k + 1) / 2 + k) : fourierOrder m = k := by
  have ht := two_mul_tri_div_two k; have hb := fourierOrder_mul_bounds m
  rcases lt_trichotomy (fourierOrder m) k with hlt | heq | hgt
  · have hp := Nat.mul_le_mul hlt (show fourierOrder m + 2 ≤ k + 1 by omega); nlinarith
  · exact heq
  · have hp := Nat.mul_le_mul hgt (show k + 2 ≤ fourierOrder m + 1 by omega); nlinarith

theorem one_le_fourierOrder {m : ℕ} (hm : 1 ≤ m) : 1 ≤ fourierOrder m := by
  have h := le_fourierOrder_tri_add m
  by_contra hlt; have hk0 : fourierOrder m = 0 := by omega
  rw [hk0] at h; omega

/-- First planar frequency index `β₁(m) = m - k(m)(k(m) + 1) / 2`. -/
def fourierBeta1 (m : ℕ) : ℕ := m - fourierOrder m * (fourierOrder m + 1) / 2
/-- Second planar frequency index `β₂(m) = k(m) - β₁(m)`. -/
def fourierBeta2 (m : ℕ) : ℕ := fourierOrder m - fourierBeta1 m
theorem fourierBeta1_def (m : ℕ) :
    fourierBeta1 m = m - fourierOrder m * (fourierOrder m + 1) / 2 := by rfl
theorem fourierBeta2_def (m : ℕ) : fourierBeta2 m = fourierOrder m - fourierBeta1 m := by rfl
theorem fourierBeta1_le_fourierOrder (m : ℕ) : fourierBeta1 m ≤ fourierOrder m := by
  have hlo := fourierOrder_tri_le m; have hhi := le_fourierOrder_tri_add m
  rw [fourierBeta1_def]; omega
@[simp] theorem fourierBeta1_add_fourierBeta2 (m : ℕ) :
    fourierBeta1 m + fourierBeta2 m = fourierOrder m := by
  have hle := fourierBeta1_le_fourierOrder m; rw [fourierBeta2_def]; omega
theorem fourierBeta_one : (fourierBeta1 1, fourierBeta2 1) = (0, 1) := by
  simp [fourierBeta1_def, fourierBeta2_def,
    fourierOrder_eq_of_bounds (m := 1) (k := 1) (by norm_num) (by norm_num)]
theorem fourierBeta_two : (fourierBeta1 2, fourierBeta2 2) = (1, 0) := by
  simp [fourierBeta1_def, fourierBeta2_def,
    fourierOrder_eq_of_bounds (m := 2) (k := 1) (by norm_num) (by norm_num)]
theorem fourierBeta_three : (fourierBeta1 3, fourierBeta2 3) = (0, 2) := by
  simp [fourierBeta1_def, fourierBeta2_def,
    fourierOrder_eq_of_bounds (m := 3) (k := 2) (by norm_num) (by norm_num)]
theorem fourierBeta_four : (fourierBeta1 4, fourierBeta2 4) = (1, 1) := by
  simp [fourierBeta1_def, fourierBeta2_def,
    fourierOrder_eq_of_bounds (m := 4) (k := 2) (by norm_num) (by norm_num)]

/-- Planar Fourier expansion coefficient `h_m(x)` (`h_0 = 1`, cosine product for `m ≥ 1`). -/
def fourierModeCoeff (m : ℕ) (x : Euc2) : ℝ :=
  if m = 0 then 1 else (547 / 1000 : ℝ) * ((m : ℝ) ^ 2)⁻¹ *
    Real.cos (2 * Real.pi * (fourierBeta1 m : ℝ) * x.ofLp 0) *
    Real.cos (2 * Real.pi * (fourierBeta2 m : ℝ) * x.ofLp 1)
theorem fourierModeCoeff_def (m : ℕ) (x : Euc2) :
    fourierModeCoeff m x = if m = 0 then 1 else (547 / 1000 : ℝ) * ((m : ℝ) ^ 2)⁻¹ *
      Real.cos (2 * Real.pi * (fourierBeta1 m : ℝ) * x.ofLp 0) *
      Real.cos (2 * Real.pi * (fourierBeta2 m : ℝ) * x.ofLp 1) := by rfl
@[simp] theorem fourierModeCoeff_zero (x : Euc2) : fourierModeCoeff 0 x = 1 := by rfl
theorem fourierModeCoeff_of_ne_zero {m : ℕ} (hm : m ≠ 0) (x : Euc2) :
    fourierModeCoeff m x = (547 / 1000 : ℝ) * ((m : ℝ) ^ 2)⁻¹ *
      Real.cos (2 * Real.pi * (fourierBeta1 m : ℝ) * x.ofLp 0) *
      Real.cos (2 * Real.pi * (fourierBeta2 m : ℝ) * x.ofLp 1) := by
  simp [fourierModeCoeff_def, hm]

private lemma continuous_coord (i : Fin 2) : Continuous fun x : Euc2 ↦ x.ofLp i :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)

@[fun_prop] theorem continuous_fourierModeCoeff (m : ℕ) : Continuous (fourierModeCoeff m) := by
  by_cases hm : m = 0
  · subst hm; exact continuous_const
  · rw [funext (fourierModeCoeff_of_ne_zero hm)]
    exact ((continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_coord 0)))).mul
      (Real.continuous_cos.comp (continuous_const.mul (continuous_coord 1))))

theorem abs_fourierModeCoeff_le {m : ℕ} (hm : 1 ≤ m) (x : Euc2) :
    |fourierModeCoeff m x| ≤ (547 / 1000 : ℝ) * ((m : ℝ) ^ 2)⁻¹ := by
  rw [fourierModeCoeff_of_ne_zero (by omega), abs_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (547 / 1000 : ℝ) * ((m : ℝ) ^ 2)⁻¹)]
  have hp : |Real.cos (2 * Real.pi * (fourierBeta1 m : ℝ) * x.ofLp 0)| *
      |Real.cos (2 * Real.pi * (fourierBeta2 m : ℝ) * x.ofLp 1)| ≤ 1 * 1 :=
    mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
  nlinarith [show (0 : ℝ) ≤ (547 / 1000 : ℝ) * ((m : ℝ) ^ 2)⁻¹ by positivity]

/-- Affine-parametric Fourier random field `h(x, y) = 1 + ∑_{m=1}^M h_m(x) y_m`. -/
def fourierAffineField {M : ℕ} (x : Euc2) (y : ParamDomain M) : ℝ :=
  1 + ∑ m : Fin M, fourierModeCoeff (m.1 + 1) x * (y m : ℝ)
@[simp] theorem fourierAffineField_apply {M : ℕ} (x : Euc2) (y : ParamDomain M) :
    fourierAffineField x y = 1 + ∑ m : Fin M, fourierModeCoeff (m.1 + 1) x * (y m : ℝ) := by rfl
theorem continuous_uncurry_fourierAffineField (M : ℕ) :
    Continuous (Function.uncurry (@fourierAffineField M)) := by
  change Continuous fun p : Euc2 × ParamDomain M ↦
    1 + ∑ m : Fin M, fourierModeCoeff (m.1 + 1) p.1 * (p.2 m : ℝ)
  fun_prop

/-- Dimension-independent uniform lower ellipticity constant `1 - 0.547 * (π^2 / 6)`. -/
def fourierAffineMin : ℝ := 1 - (547 / 1000 : ℝ) * (Real.pi ^ 2 / 6)
/-- Dimension-independent uniform upper bound `1 + 0.547 * (π^2 / 6)`. -/
def fourierAffineMax : ℝ := 1 + (547 / 1000 : ℝ) * (Real.pi ^ 2 / 6)
theorem fourierAffineMin_def :
    fourierAffineMin = 1 - (547 / 1000 : ℝ) * (Real.pi ^ 2 / 6) := by rfl
theorem fourierAffineMax_def :
    fourierAffineMax = 1 + (547 / 1000 : ℝ) * (Real.pi ^ 2 / 6) := by rfl
theorem fourierAffineMin_pos : 0 < fourierAffineMin := by
  rw [fourierAffineMin_def]; nlinarith [Real.pi_lt_d2, Real.pi_pos]
theorem fourierAffineMin_le_fourierAffineMax : fourierAffineMin ≤ fourierAffineMax := by
  rw [fourierAffineMin_def, fourierAffineMax_def]; nlinarith [sq_nonneg Real.pi]

private lemma sum_inv_sq_fin_le_zeta_two (M : ℕ) :
    ∑ m : Fin M, (((m.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin M)), ∀ b ∈ (Finset.univ : Finset (Fin M)),
      a.1 + 1 = b.1 + 1 → a = b := fun a _ b _ hab ↦ Fin.ext (by omega)
  have hrew : ∑ m : Fin M, (((m.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
      ∑ n ∈ Finset.univ.image (fun m : Fin M ↦ m.1 + 1), (1 / (n : ℝ) ^ 2) := by
    rw [Finset.sum_image hinj]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [one_div]
  rw [hrew, ← hasSum_zeta_two.tsum_eq]
  exact Summable.sum_le_tsum _ (fun _ _ ↦ by positivity) hasSum_zeta_two.summable

theorem fourierAffineField_mem_Icc {M : ℕ} (x : Euc2) (y : ParamDomain M) :
    fourierAffineField x y ∈ Set.Icc fourierAffineMin fourierAffineMax := by
  have h1 : |∑ m : Fin M, fourierModeCoeff (m.1 + 1) x * (y m : ℝ)| ≤
      ∑ m : Fin M, (547 / 1000 : ℝ) * (((m.1 + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
    (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun m _ ↦ by
      rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (abs_le.mpr (y m).2) (abs_nonneg _)).trans
        (by simpa only [mul_one] using abs_fourierModeCoeff_le (by omega) x)
  have habs : |∑ m : Fin M, fourierModeCoeff (m.1 + 1) x * (y m : ℝ)| ≤
      (547 / 1000 : ℝ) * (Real.pi ^ 2 / 6) := by
    refine h1.trans ?_; rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_fin_le_zeta_two M) (by norm_num)
  rw [fourierAffineField_apply, fourierAffineMin_def, fourierAffineMax_def, Set.mem_Icc]
  rw [abs_le] at habs; exact ⟨by linarith, by linarith⟩

/-- Nonaffine exponential Fourier random field `a(x, y) = exp(h(x, y))`. -/
def fourierExpField {M : ℕ} (x : Euc2) (y : ParamDomain M) : ℝ :=
  Real.exp (fourierAffineField x y)
@[simp] theorem fourierExpField_apply {M : ℕ} (x : Euc2) (y : ParamDomain M) :
    fourierExpField x y = Real.exp (fourierAffineField x y) := by rfl
theorem continuous_uncurry_fourierExpField (M : ℕ) :
    Continuous (Function.uncurry (@fourierExpField M)) :=
  Real.continuous_exp.comp (continuous_uncurry_fourierAffineField M)
theorem fourierExpField_mem_Icc {M : ℕ} (x : Euc2) (y : ParamDomain M) :
    fourierExpField x y ∈ Set.Icc (Real.exp fourierAffineMin) (Real.exp fourierAffineMax) :=
  ⟨Real.exp_le_exp.mpr (fourierAffineField_mem_Icc x y).1,
    Real.exp_le_exp.mpr (fourierAffineField_mem_Icc x y).2⟩

end PlanarFourierRandomFields

/-! ### 3. Benchmark Spatial Domains and Reusable `H^{-1}(D)` / Bilinear Constructors -/

section BenchmarkDomains

private lemma isBounded_of_coord_abs_le_one {S : Set Euc2}
    (hS : ∀ x ∈ S, |x.ofLp 0| ≤ 1 ∧ |x.ofLp 1| ≤ 1) : Bornology.IsBounded S := by
  refine (Metric.isBounded_closedBall (x := (0 : Euc2)) (r := 2)).subset fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]; obtain ⟨h0, h1⟩ := hS x hx; rw [abs_le] at h0 h1
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [PaperLib.FiniteElement.TaylorHood.norm_sq_eq_coord_sum]
    change (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 ≤ 2 ^ 2; nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

private lemma isOpen_coord_box (a₀ b₀ a₁ b₁ : ℝ) :
    IsOpen {x : Euc2 | x.ofLp 0 ∈ Set.Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Set.Ioo a₁ b₁} :=
  (isOpen_Ioo.preimage (continuous_coord 0)).inter (isOpen_Ioo.preimage (continuous_coord 1))

/-- The L-shaped spatial domain `D = (-1, 1)^2 \ (-1, 0]^2` used in Setups 1 and 4. -/
def lShapedOpens : Opens Euc2 where
  carrier := {x : Euc2 | (x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
    ¬ (x.ofLp 0 ≤ 0 ∧ x.ofLp 1 ≤ 0)}
  is_open' := (isOpen_coord_box (-1) 1 (-1) 1).inter
    ((isClosed_le (continuous_coord 0) continuous_const).inter
      (isClosed_le (continuous_coord 1) continuous_const)).isOpen_compl
@[simp] theorem mem_lShapedOpens_iff (x : Euc2) :
    x ∈ lShapedOpens ↔ (x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1) ∧
      ¬ (x.ofLp 0 ≤ 0 ∧ x.ofLp 1 ≤ 0) := by rfl
/-- `lShapedOpens` is a bounded open domain in `ℝ^2`. -/
instance instFactIsBoundedLShapedOpens : Fact (Bornology.IsBounded (lShapedOpens : Set Euc2)) :=
  ⟨isBounded_of_coord_abs_le_one fun _ hx ↦
    ⟨abs_le.mpr ⟨hx.1.1.1.le, hx.1.1.2.le⟩, abs_le.mpr ⟨hx.1.2.1.le, hx.1.2.2.le⟩⟩⟩
theorem lShapedOpens_nonempty : (lShapedOpens : Set Euc2).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by rw [SetLike.mem_coe, mem_lShapedOpens_iff]; norm_num⟩

private def wedgeSlitTriangle (δ : ℝ) (hδ : 0 < δ) : Affine.Triangle ℝ Euc2 where
  points := ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, δ], WithLp.toLp 2 ![-1, -δ]]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ 0,
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3)), Fintype.linearIndependent_iff]
    intro g hg k; rw [Fin.sum_univ_two] at hg
    have hg0 := congrArg (fun z : Euc2 ↦ z.ofLp 0) hg
    have hg1 := congrArg (fun z : Euc2 ↦ z.ofLp 1) hg
    simp only [Function.comp_apply, finSuccAboveEquiv_apply, Fin.succAbove_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul] at hg0 hg1
    have hsum : g 0 + g 1 = 0 := by linarith
    have hsub := (mul_eq_zero.mp (show (g 0 - g 1) * δ = 0 by linarith)).resolve_right hδ.ne'
    fin_cases k <;> [change g 0 = 0; change g 1 = 0] <;> linarith

/-- Lipschitz wedge-slit approximation domain `D_δ = (-1, 1)^2 \ cl(T_δ)` for `δ > 0`. -/
def wedgeSlitOpens (δ : ℝ) (hδ : 0 < δ) : Opens Euc2 where
  carrier := {x : Euc2 | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1} \
    closure (wedgeSlitTriangle δ hδ).closedInterior
  is_open' := (isOpen_coord_box (-1) 1 (-1) 1).sdiff isClosed_closure
theorem wedgeSlitOpens_coe (δ : ℝ) (hδ : 0 < δ) :
    (wedgeSlitOpens δ hδ : Set Euc2) =
      {x : Euc2 | x.ofLp 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x.ofLp 1 ∈ Set.Ioo (-1 : ℝ) 1} \
        closure (convexHull ℝ
          {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-1, δ], WithLp.toLp 2 ![-1, -δ]}) := by
  change _ \ closure (wedgeSlitTriangle δ hδ).closedInterior = _
  rw [← (wedgeSlitTriangle δ hδ).convexHull_eq_closedInterior]; congr 3; ext x
  simp only [wedgeSlitTriangle, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.exists_fin_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    IsEmpty.exists_iff, or_false]; tauto
/-- `wedgeSlitOpens δ hδ` is bounded in `ℝ^2`. -/
instance instFactIsBoundedWedgeSlitOpens (δ : ℝ) (hδ : 0 < δ) :
    Fact (Bornology.IsBounded (wedgeSlitOpens δ hδ : Set Euc2)) :=
  ⟨isBounded_of_coord_abs_le_one fun _ hx ↦
    ⟨abs_le.mpr ⟨hx.1.1.1.le, hx.1.1.2.le⟩, abs_le.mpr ⟨hx.1.2.1.le, hx.1.2.2.le⟩⟩⟩

private lemma closure_wedgeSlitTriangle_coord0_nonpos (δ : ℝ) (hδ : 0 < δ)
    {z : Euc2} (hz : z ∈ closure (wedgeSlitTriangle δ hδ).closedInterior) : z.ofLp 0 ≤ 0 := by
  refine closure_minimal ?_ (isClosed_le (continuous_coord 0) continuous_const) hz
  rw [← (wedgeSlitTriangle δ hδ).convexHull_eq_closedInterior]
  refine convexHull_min (fun x ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [wedgeSlitTriangle]) ?_
  intro x hx y hy a b ha hb _
  change (a • x + b • y).ofLp 0 ≤ 0
  have hx' : x.ofLp 0 ≤ 0 := hx; have hy' : y.ofLp 0 ≤ 0 := hy
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith

theorem wedgeSlitOpens_nonempty (δ : ℝ) (hδ : 0 < δ) :
    (wedgeSlitOpens δ hδ : Set Euc2).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 0], ⟨by norm_num, by norm_num⟩, fun hcl ↦ by
    have hle := closure_wedgeSlitTriangle_coord0_nonpos δ hδ hcl; norm_num at hle⟩

/-- Spatial domain `D = D_{0.005}` used in Setup 2 (`δ = 0.005 = 5 / 1000`). -/
def setup2Opens : Opens Euc2 := wedgeSlitOpens (5 / 1000) (by norm_num)
theorem setup2Opens_def : setup2Opens = wedgeSlitOpens (5 / 1000) (by norm_num) := by rfl
/-- `setup2Opens` is bounded in `ℝ^2`. -/
instance instFactIsBoundedSetup2Opens : Fact (Bornology.IsBounded (setup2Opens : Set Euc2)) := by
  rw [setup2Opens_def]; infer_instance
theorem setup2Opens_nonempty : (setup2Opens : Set Euc2).Nonempty := by
  rw [setup2Opens_def]; exact wedgeSlitOpens_nonempty _ _
/-- `unitSquareOpens` is bounded in `ℝ^2`. -/
instance instFactIsBoundedUnitSquareOpens :
    Fact (Bornology.IsBounded (unitSquareOpens : Set Euc2)) :=
  ⟨FiniteElement.TaylorHood.isCompact_unitSquareClosed.isBounded.subset fun _ hx ↦ by
    rw [unitSquareOpens_coe] at hx; exact ⟨⟨hx.1.1.le, hx.1.2.le⟩, ⟨hx.2.1.le, hx.2.2.le⟩⟩⟩
theorem unitSquareOpens_nonempty : (unitSquareOpens : Set Euc2).Nonempty :=
  ⟨WithLp.toLp 2 ![1 / 2, 1 / 2], by simp [unitSquareOpens_coe]; norm_num⟩

end BenchmarkDomains

section FunctionalConstructors

variable (D : Opens Euc2) [hD : Fact (Bornology.IsBounded (D : Set Euc2))]

private lemma isFiniteMeasure_restrict_opens : IsFiniteMeasure (volume.restrict (D : Set Euc2)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hD.out.measure_lt_top⟩

private lemma memLp_two_of_bounded_restrict (q : Euc2 → ℝ) {Q_max : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict (D : Set Euc2)))
    (hq_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖q x‖ ≤ Q_max) :
    MemLp q 2 (volume.restrict (D : Set Euc2)) := by
  let _ := isFiniteMeasure_restrict_opens D
  exact (memLp_top_of_bound hq_meas (max Q_max 0)
    (hq_bd.mono fun _ hx ↦ hx.trans (le_max_left _ _))).mono_exponent le_top

/-- Bounded linear functional `v ↦ ∫_D q(x) v(x) dx` on `DirichletH10 D` for `q ∈ L^∞(D)`. -/
def boundedWeightLinearFunctional (q : Euc2 → ℝ) {Q_max : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict (D : Set Euc2)))
    (hq_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖q x‖ ≤ Q_max) :
    StrongDual ℝ (DirichletH10 D) :=
  (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume.restrict (D : Set Euc2)))
    ((memLp_two_of_bounded_restrict D q hq_meas hq_bd).toLp q)).comp (valueL D)
@[simp] theorem boundedWeightLinearFunctional_apply (q : Euc2 → ℝ) {Q_max : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict (D : Set Euc2)))
    (hq_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖q x‖ ≤ Q_max) (v : DirichletH10 D) :
    boundedWeightLinearFunctional D q hq_meas hq_bd v =
      ∫ x in (D : Set Euc2), q x * valueL D v x ∂volume := by
  change ⟪(memLp_two_of_bounded_restrict D q hq_meas hq_bd).toLp q, valueL D v⟫_ℝ = _
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(memLp_two_of_bounded_restrict D q hq_meas hq_bd).coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Constant unit forcing functional `v ↦ ∫_D v(x) dx` (`f ≡ 1`, used in Setups 1, 2, and 4). -/
def constantOneForcing : StrongDual ℝ (DirichletH10 D) :=
  boundedWeightLinearFunctional D (fun _ ↦ 1) (Q_max := 1) aestronglyMeasurable_const
    (Eventually.of_forall fun _ ↦ by simp)
@[simp] theorem constantOneForcing_apply (v : DirichletH10 D) :
    constantOneForcing D v = ∫ x in (D : Set Euc2), valueL D v x ∂volume := by
  simp [constantOneForcing]

/-- Subdomain-average linear QoI `v ↦ ∫_D (χ_S(x) / |S|) v(x) dx` (`0 < |S| < ∞`). -/
def subdomainAvgFunctional (S : Set Euc2) (hS_meas : MeasurableSet S)
    (hS_vol : 0 < volume.real S) : StrongDual ℝ (DirichletH10 D) :=
  boundedWeightLinearFunctional D (S.indicator fun _ ↦ (volume.real S)⁻¹)
    (Q_max := (volume.real S)⁻¹) (measurable_const.indicator hS_meas).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx, abs_of_pos hS_vol])
@[simp] theorem subdomainAvgFunctional_apply (S : Set Euc2) (hS_meas : MeasurableSet S)
    (hS_vol : 0 < volume.real S) (v : DirichletH10 D) :
    subdomainAvgFunctional D S hS_meas hS_vol v =
      ∫ x in (D : Set Euc2),
        S.indicator (fun _ ↦ (volume.real S)⁻¹) x * valueL D v x ∂volume := by
  exact boundedWeightLinearFunctional_apply D _ _ _ v
theorem subdomainAvgFunctional_eq_inv_mul_setIntegral (S : Set Euc2) (hS_meas : MeasurableSet S)
    (hS_vol : 0 < volume.real S) (v : DirichletH10 D) :
    subdomainAvgFunctional D S hS_meas hS_vol v =
      (volume.real S)⁻¹ * ∫ x in S ∩ (D : Set Euc2), valueL D v x ∂volume := by
  rw [subdomainAvgFunctional_apply]
  have heq : (fun x ↦ S.indicator (fun _ ↦ (volume.real S)⁻¹) x * valueL D v x) =
      S.indicator (fun x ↦ (volume.real S)⁻¹ * valueL D v x) := by
    ext x; by_cases hx : x ∈ S <;> simp [hx]
  rw [heq, setIntegral_indicator hS_meas, Set.inter_comm, integral_const_mul]

private lemma memLp_partialDerivField (S : Set Euc2) (hS_meas : MeasurableSet S) (i : Fin 2) :
    MemLp (S.indicator fun _ : Euc2 ↦ -EuclideanSpace.single i (1 : ℝ)) 2
      (volume.restrict (D : Set Euc2)) := by
  let _ := isFiniteMeasure_restrict_opens D
  exact (memLp_top_of_bound (measurable_const.indicator hS_meas).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by by_cases hx : x ∈ S <;> simp [hx])).mono_exponent le_top

/-- Distributional partial-derivative forcing `v ↦ -∫_{S ∩ D} ∂_{x_i} v(x) dx`. -/
def partialDerivSubdomainForcing (S : Set Euc2) (hS_meas : MeasurableSet S) (i : Fin 2) :
    StrongDual ℝ (DirichletH10 D) :=
  (InnerProductSpace.toDual ℝ (Lp Euc2 2 (volume.restrict (D : Set Euc2)))
    ((memLp_partialDerivField D S hS_meas i).toLp _)).comp (gradientₗᵢ D).toContinuousLinearMap
@[simp] theorem partialDerivSubdomainForcing_apply (S : Set Euc2) (hS_meas : MeasurableSet S)
    (i : Fin 2) (v : DirichletH10 D) :
    partialDerivSubdomainForcing D S hS_meas i v =
      -∫ x in S ∩ (D : Set Euc2), (gradientₗᵢ D v x).ofLp i ∂volume := by
  change ⟪(memLp_partialDerivField D S hS_meas i).toLp _, gradientₗᵢ D v⟫_ℝ = _
  rw [L2.inner_def]
  have hint : ∫ x in (D : Set Euc2),
      ⟪(memLp_partialDerivField D S hS_meas i).toLp _ x, gradientₗᵢ D v x⟫_ℝ ∂volume =
      ∫ x in (D : Set Euc2), S.indicator (fun x ↦ -(gradientₗᵢ D v x).ofLp i) x ∂volume := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_partialDerivField D S hS_meas i).coeFn_toLp] with x hx
    rw [hx]; by_cases hxs : x ∈ S <;> simp [hxs, EuclideanSpace.inner_single_left]
  rw [hint, setIntegral_indicator hS_meas, Set.inter_comm, integral_neg]

private def coordSumCLM : Euc2 →L[ℝ] ℝ :=
  EuclideanSpace.proj (0 : Fin 2) + EuclideanSpace.proj (1 : Fin 2)

/-- Continuous bilinear convection form `(u, w) ↦ ∫_D q u (∂₁w + ∂₂w) dx` on `DirichletH10 D`. -/
def boundedConvectionBilin (q : Euc2 → ℝ) {Q_max : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict (D : Set Euc2)))
    (hq_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖q x‖ ≤ Q_max) :
    DirichletH10 D →L[ℝ] DirichletH10 D →L[ℝ] ℝ :=
  let μ := volume.restrict (D : Set Euc2); let _ : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  have hq_top := memLp_top_of_bound hq_meas (max Q_max 0)
    (hq_bd.mono fun _ hx ↦ hx.trans (le_max_left _ _))
  (innerSL ℝ (E := Lp ℝ 2 μ)).bilinearComp
    (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ⊤ 2 2 (hq_top.toLp q)).comp (valueL D))
    ((coordSumCLM.compLpL 2 μ).comp (gradientₗᵢ D).toContinuousLinearMap)
@[simp] theorem boundedConvectionBilin_apply (q : Euc2 → ℝ) {Q_max : ℝ}
    (hq_meas : AEStronglyMeasurable q (volume.restrict (D : Set Euc2)))
    (hq_bd : ∀ᵐ x ∂volume.restrict (D : Set Euc2), ‖q x‖ ≤ Q_max) (u w : DirichletH10 D) :
    boundedConvectionBilin D q hq_meas hq_bd u w =
      ∫ x in (D : Set Euc2),
        q x * valueL D u x * ((gradientₗᵢ D w x).ofLp 0 + (gradientₗᵢ D w x).ofLp 1) ∂volume := by
  let μ := volume.restrict (D : Set Euc2); let _ : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
  have hq_top := memLp_top_of_bound hq_meas (max Q_max 0)
    (hq_bd.mono fun _ hx ↦ hx.trans (le_max_left _ _))
  dsimp only [boundedConvectionBilin, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, innerSL_apply_apply]
  rw [ContinuousLinearMap.holderL_apply_apply, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [(ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) (hq_top.toLp q)
      (valueL D u), hq_top.coeFn_toLp,
    coordSumCLM.coeFn_compLpL (p := 2) (μ := μ) (gradientₗᵢ D w)] with x hmul hqx hls
  rw [RCLike.inner_apply, conj_trivial, hmul, hqx, hls]
  simp [coordSumCLM, mul_comm, mul_left_comm]

theorem goalFunctional_bilinear_scInterpLp {M : ℕ} (π : Measure (ParamDomain M))
    [IsProbabilityMeasure π] (B : DirichletH10 D →L[ℝ] DirichletH10 D →L[ℝ] ℝ)
    (p : Fin M → ℕ → ℝ) (hp_mem : ∀ m k, p m k ∈ Set.Icc (-1 : ℝ) 1)
    (κ : ℕ → ℕ) (Λ : Finset (Fin M → ℕ)) (vals : ParamDomain M → DirichletH10 D) :
    goalFunctional π (fun w ↦ B w w) (scInterpLp π 2 p hp_mem κ Λ vals) =
      ∑ ybar ∈ sparseGridOnCube p hp_mem κ Λ, ∑ ybar' ∈ sparseGridOnCube p hp_mem κ Λ,
        B (vals ybar) (vals ybar') *
          ∫ y, lagrangeBasisCont p κ Λ ybar y * lagrangeBasisCont p κ Λ ybar' y ∂π := by
  let G := sparseGridOnCube p hp_mem κ Λ
  have hint : ∀ a b : ParamDomain M, Integrable
      (fun y ↦ B (vals a) (vals b) *
        (lagrangeBasisCont p κ Λ a y * lagrangeBasisCont p κ Λ b y)) π := fun a b ↦
    ((continuousMap_memLp (π := π) (lagrangeBasisCont p κ Λ a * lagrangeBasisCont p κ Λ b) 1
      ).integrable le_rfl).const_mul (B (vals a) (vals b))
  have hae : (fun y ↦ B (scInterpLp π 2 p hp_mem κ Λ vals y)
      (scInterpLp π 2 p hp_mem κ Λ vals y)) =ᵐ[π] fun y ↦ ∑ a ∈ G, ∑ b ∈ G,
        B (vals a) (vals b) * (lagrangeBasisCont p κ Λ a y * lagrangeBasisCont p κ Λ b y) :=
    (scInterpLp_ae_eq π 2 p hp_mem κ Λ vals).mono fun y hy ↦ by
      dsimp only
      rw [hy, scInterpCont_apply, map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_eq_mul, map_sum, sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]; ring
  rw [goalFunctional_def, integral_congr_ae hae,
    integral_finsetSum G fun a _ ↦ integrable_finsetSum G fun b _ ↦ hint a b]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [integral_finsetSum G fun b _ ↦ hint a b]
    exact Finset.sum_congr rfl fun b _ ↦ integral_const_mul _ _

end FunctionalConstructors

/-! ### 4. Concrete Benchmark Setups 1–4 -/

section BenchmarkSetups

private def affineFourierProblem (D : Opens Euc2) [Fact (Bornology.IsBounded (D : Set Euc2))]
    (M : ℕ) (F : StrongDual ℝ (DirichletH10 D)) : ParamEllipticProblem D M :=
  { π_m := fun _ ↦ uniformIccMarginal, instProb := fun _ ↦ inferInstance, a := fourierAffineField,
    a_measurable := (continuous_uncurry_fourierAffineField M).aestronglyMeasurable,
    aMin := fourierAffineMin, aMax := fourierAffineMax, aMin_pos := fourierAffineMin_pos,
    aMin_le_aMax := fourierAffineMin_le_fourierAffineMax, F := F,
    a_bounds_ae := Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦
      fourierAffineField_mem_Icc x y }

private def expFourierProblem (D : Opens Euc2) [Fact (Bornology.IsBounded (D : Set Euc2))]
    (M : ℕ) (F : StrongDual ℝ (DirichletH10 D)) : ParamEllipticProblem D M :=
  { π_m := fun _ ↦ uniformIccMarginal, instProb := fun _ ↦ inferInstance, a := fourierExpField,
    a_measurable := (continuous_uncurry_fourierExpField M).aestronglyMeasurable,
    aMin := Real.exp fourierAffineMin, aMax := Real.exp fourierAffineMax,
    aMin_pos := Real.exp_pos _, F := F,
    aMin_le_aMax := Real.exp_le_exp.mpr fourierAffineMin_le_fourierAffineMax,
    a_bounds_ae := Eventually.of_forall fun y ↦ Eventually.of_forall fun x ↦
      fourierExpField_mem_Icc x y }

private lemma volume_open_box_pos {a₀ b₀ a₁ b₁ : ℝ} (h0 : a₀ < b₀) (h1 : a₁ < b₁) :
    0 < (volume : Measure Euc2)
      {x : Euc2 | x.ofLp 0 ∈ Set.Ioo a₀ b₀ ∧ x.ofLp 1 ∈ Set.Ioo a₁ b₁} :=
  (isOpen_coord_box a₀ b₀ a₁ b₁).measure_pos volume
    ⟨WithLp.toLp 2 ![((a₀ + b₀) / 2 : ℝ), ((a₁ + b₁) / 2 : ℝ)],
      ⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩

private lemma isCompact_triangle_hull (v₀ v₁ v₂ : Euc2) :
    IsCompact (convexHull ℝ ({v₀, v₁, v₂} : Set Euc2)) :=
  (((Set.finite_singleton v₂).insert v₁).insert v₀).isCompact_convexHull ℝ

private lemma volume_real_upperCornerTriangle_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (convexHull ℝ
      ({WithLp.toLp 2 ![1 - r, 1], WithLp.toLp 2 ![1, 1 - r], WithLp.toLp 2 ![1, 1]} :
        Set Euc2)) := by
  set S : Set Euc2 :=
    {WithLp.toLp 2 ![1 - r, 1], WithLp.toLp 2 ![1, 1 - r], WithLp.toLp 2 ![1, 1]}
  have hsub : {x : Euc2 | x.ofLp 0 ∈ Set.Ioo (1 - r / 2) 1 ∧
      x.ofLp 1 ∈ Set.Ioo (1 - r / 2) 1} ⊆ convexHull ℝ S := by
    rintro x ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
    let w₀ : ℝ := (1 - x.ofLp 0) / r; let w₁ : ℝ := (1 - x.ofLp 1) / r
    have hw0 : 0 < w₀ := div_pos (by linarith) hr
    have hw1 : 0 < w₁ := div_pos (by linarith) hr
    have hw01 : 0 < w₀ + w₁ := add_pos hw0 hw1
    have hw2 : 0 ≤ 1 - w₀ - w₁ := by
      have hdiv : w₀ + w₁ < 1 := by dsimp only [w₀, w₁]; rw [← add_div, div_lt_one hr]; linarith
      linarith
    have hm01 := (convex_convexHull ℝ S) (subset_convexHull ℝ S (Set.mem_insert _ _))
      (subset_convexHull ℝ S (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (div_nonneg hw0.le hw01.le) (div_nonneg hw1.le hw01.le)
      (by rw [← add_div, div_self hw01.ne'])
    have hcomb := (convex_convexHull ℝ S) hm01
      (subset_convexHull ℝ S
        (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
      hw01.le hw2 (by ring)
    have hx_eq : w₀ • WithLp.toLp 2 ![1 - r, 1] + w₁ • WithLp.toLp 2 ![1, 1 - r] +
        (1 - w₀ - w₁) • WithLp.toLp 2 ![1, 1] = x := by
      ext i; fin_cases i <;> simp [w₀, w₁] <;> field_simp <;> ring
    rw [← hx_eq]; simpa [smul_add, mul_smul, div_eq_inv_mul, hw01.ne'] using hcomb
  have hpos := (volume_open_box_pos (by linarith) (by linarith)).trans_le (measure_mono hsub)
  exact ENNReal.toReal_pos hpos.ne' (isCompact_triangle_hull _ _ _).isBounded.measure_lt_top.ne

/-- Setup 1 parametric elliptic problem: L-shaped domain, `M = 4`, `h(x, y)`, and `f ≡ 1`. -/
def setup1Problem : ParamEllipticProblem lShapedOpens 4 :=
  affineFourierProblem lShapedOpens 4 (constantOneForcing lShapedOpens)
@[simp] theorem paramMeasure_setup1Problem :
    paramMeasure setup1Problem.π_m = uniformParamMeasure 4 := by rfl
@[simp] theorem setup1Problem_a : setup1Problem.a = @fourierAffineField 4 := by rfl
@[simp] theorem setup1Problem_F : setup1Problem.F = constantOneForcing lShapedOpens := by rfl

/-- Square subdomain `S = (0.25, 0.75)^2` for the Setup 1 quantity of interest. -/
def setup1Subdomain : Set Euc2 :=
  {x : Euc2 | x.ofLp 0 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∧ x.ofLp 1 ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)}
theorem setup1Subdomain_subset : setup1Subdomain ⊆ (lShapedOpens : Set Euc2) := by
  rintro x ⟨⟨hx0l, hx0u⟩, ⟨hx1l, hx1u⟩⟩
  exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun ⟨h0, _⟩ ↦ by linarith⟩
theorem measurableSet_setup1Subdomain : MeasurableSet setup1Subdomain :=
  (isOpen_coord_box (1 / 4) (3 / 4) (1 / 4) (3 / 4)).measurableSet
theorem volume_real_setup1Subdomain_pos : 0 < volume.real setup1Subdomain :=
  ENNReal.toReal_pos (volume_open_box_pos (by norm_num) (by norm_num)).ne'
    ((measure_mono setup1Subdomain_subset).trans_lt
      instFactIsBoundedLShapedOpens.out.measure_lt_top).ne
/-- Setup 1 spatial linear goal functional `v ↦ ∫_D (χ_S / |S|) v dx`. -/
def setup1Goal : StrongDual ℝ (DirichletH10 lShapedOpens) :=
  subdomainAvgFunctional lShapedOpens setup1Subdomain
    measurableSet_setup1Subdomain volume_real_setup1Subdomain_pos

/-- Setup 2 parametric elliptic problem on `D_{0.005}` (`M = 4`, `exp(h)`, `f ≡ 1`). -/
def setup2Problem : ParamEllipticProblem setup2Opens 4 :=
  expFourierProblem setup2Opens 4 (constantOneForcing setup2Opens)
@[simp] theorem paramMeasure_setup2Problem :
    paramMeasure setup2Problem.π_m = uniformParamMeasure 4 := by rfl
@[simp] theorem setup2Problem_a : setup2Problem.a = @fourierExpField 4 := by rfl
@[simp] theorem setup2Problem_F : setup2Problem.F = constantOneForcing setup2Opens := by rfl

/-- Center point `x_0 = (0.4, -0.5)` of the Setup 2 mollifier. -/
def setup2Center : Euc2 := WithLp.toLp 2 ![2 / 5, -1 / 2]
/-- Radius `r = 0.15` of the Setup 2 mollifier. -/
def setup2Radius : ℝ := 3 / 20
theorem closedBall_setup2_subset :
    Metric.closedBall setup2Center (3 / 20) ⊆ (setup2Opens : Set Euc2) := by
  intro x hx; rw [Metric.mem_closedBall, dist_eq_norm] at hx
  have h0 : |x.ofLp 0 - 2 / 5| ≤ 3 / 20 := (PiLp.norm_apply_le (x - setup2Center) 0).trans hx
  have h1 : |x.ofLp 1 - (-1 / 2)| ≤ 3 / 20 := (PiLp.norm_apply_le (x - setup2Center) 1).trans hx
  rw [abs_le] at h0 h1
  refine ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, fun hcl ↦ ?_⟩
  linarith [closure_wedgeSlitTriangle_coord0_nonpos (5 / 1000) (by norm_num) hcl]

private def setup2Bump : ContDiffBump setup2Center := ⟨3 / 40, 3 / 20, by norm_num, by norm_num⟩
/-- Setup 2 smooth radial mollifier centered at `x_0 = (0.4, -0.5)` with radius `r = 0.15`. -/
def setup2Mollifier : Euc2 → ℝ := setup2Bump.normed volume
theorem support_setup2Mollifier :
    Function.support setup2Mollifier = Metric.ball setup2Center (3 / 20) := by
  exact setup2Bump.support_normed_eq
theorem setIntegral_setup2Mollifier :
    ∫ x in (setup2Opens : Set Euc2), setup2Mollifier x ∂volume = 1 := by
  have heq := setIntegral_eq_integral_of_forall_compl_eq_zero
    (f := setup2Mollifier) (μ := volume) (s := (setup2Opens : Set Euc2)) fun x hx ↦ by
      by_contra hne
      exact hx ((Metric.ball_subset_closedBall.trans closedBall_setup2_subset)
        (support_setup2Mollifier ▸ hne))
  rw [heq]; exact setup2Bump.integral_normed
/-- Setup 2 spatial linear goal functional `v ↦ ∫_D q(x) v(x) dx` for the mollifier `q`. -/
def setup2Goal : StrongDual ℝ (DirichletH10 setup2Opens) :=
  boundedWeightLinearFunctional setup2Opens setup2Mollifier
    (Q_max := 1 / volume.real (Metric.closedBall setup2Center setup2Bump.rIn))
    setup2Bump.continuous_normed.aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      change ‖setup2Bump.normed volume x‖ ≤ _
      rw [Real.norm_of_nonneg (setup2Bump.nonneg_normed x)]
      exact setup2Bump.normed_le_div_measure_closedBall_rIn volume x)

/-- Triangular forcing support `T_f = conv{(0, 0), (1/2, 0), (0, 1/2)}` in Setup 3. -/
def setup3ForcingSubdomain : Set Euc2 :=
  convexHull ℝ {WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![1 / 2, 0], WithLp.toLp 2 ![0, 1 / 2]}
theorem measurableSet_setup3ForcingSubdomain : MeasurableSet setup3ForcingSubdomain :=
  (isCompact_triangle_hull _ _ _).isClosed.measurableSet
/-- Setup 3 forcing functional `v ↦ -∫_{T_f ∩ D} ∂_{x_1} v(x) dx` on `H^1_0((0, 1)^2)`. -/
def setup3Forcing : StrongDual ℝ (DirichletH10 unitSquareOpens) :=
  partialDerivSubdomainForcing unitSquareOpens setup3ForcingSubdomain
    measurableSet_setup3ForcingSubdomain 0
/-- Setup 3 parametric elliptic problem on `(0, 1)^2` (`M = 4`, `h(x, y)`, `setup3Forcing`). -/
def setup3Problem : ParamEllipticProblem unitSquareOpens 4 :=
  affineFourierProblem unitSquareOpens 4 setup3Forcing
@[simp] theorem paramMeasure_setup3Problem :
    paramMeasure setup3Problem.π_m = uniformParamMeasure 4 := by rfl
@[simp] theorem setup3Problem_a : setup3Problem.a = @fourierAffineField 4 := by rfl
@[simp] theorem setup3Problem_F : setup3Problem.F = setup3Forcing := by rfl

/-- Triangular QoI support `T_q = conv{(1/2, 1), (1, 1/2), (1, 1)}` in Setup 3. -/
def setup3GoalSubdomain : Set Euc2 :=
  convexHull ℝ {WithLp.toLp 2 ![1 / 2, 1], WithLp.toLp 2 ![1, 1 / 2], WithLp.toLp 2 ![1, 1]}
theorem measurableSet_setup3GoalSubdomain : MeasurableSet setup3GoalSubdomain :=
  (isCompact_triangle_hull _ _ _).isClosed.measurableSet
theorem volume_real_setup3GoalSubdomain_pos : 0 < volume.real setup3GoalSubdomain := by
  have heq : setup3GoalSubdomain = convexHull ℝ
      {WithLp.toLp 2 ![1 - (1 / 2 : ℝ), 1], WithLp.toLp 2 ![1, 1 - (1 / 2 : ℝ)],
        WithLp.toLp 2 ![1, 1]} := by dsimp only [setup3GoalSubdomain]; norm_num
  rw [heq]; exact volume_real_upperCornerTriangle_pos (by norm_num)
/-- Underlying linear subdomain-average QoI `v ↦ ∫_D (χ_{T_q} / |T_q|) v dx` in Setup 3. -/
def setup3LinearQoI : StrongDual ℝ (DirichletH10 unitSquareOpens) :=
  subdomainAvgFunctional unitSquareOpens setup3GoalSubdomain
    measurableSet_setup3GoalSubdomain volume_real_setup3GoalSubdomain_pos
/-- Spatial quadratic goal functional `w ↦ 100 * (∫_D q(x) w(x) dx)^2` in Setup 3. -/
def setup3SpatialGoal (w : DirichletH10 unitSquareOpens) : ℝ := 100 * (setup3LinearQoI w) ^ 2
@[simp] theorem setup3SpatialGoal_apply (w : DirichletH10 unitSquareOpens) :
    setup3SpatialGoal w = 100 * (setup3LinearQoI w) ^ 2 := by rfl
theorem setup3SpatialGoal_eq_bilin (w : DirichletH10 unitSquareOpens) :
    setup3SpatialGoal w = ((100 : ℝ) • setup3LinearQoI.smulRight setup3LinearQoI) w w := by
  simp [setup3SpatialGoal_apply, sq]

/-- Setup 4 parametric elliptic problem: L-shaped domain, `M = 10`, `exp(h)`, and `f ≡ 1`. -/
def setup4Problem : ParamEllipticProblem lShapedOpens 10 :=
  expFourierProblem lShapedOpens 10 (constantOneForcing lShapedOpens)
@[simp] theorem paramMeasure_setup4Problem :
    paramMeasure setup4Problem.π_m = uniformParamMeasure 10 := by rfl
@[simp] theorem setup4Problem_a : setup4Problem.a = @fourierExpField 10 := by rfl
@[simp] theorem setup4Problem_F : setup4Problem.F = constantOneForcing lShapedOpens := by rfl

/-- Triangular QoI support `T = conv{(0, 1), (1, 0), (1, 1)}` in Setup 4. -/
def setup4Subdomain : Set Euc2 :=
  convexHull ℝ {WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]}
theorem measurableSet_setup4Subdomain : MeasurableSet setup4Subdomain :=
  (isCompact_triangle_hull _ _ _).isClosed.measurableSet
theorem volume_real_setup4Subdomain_pos : 0 < volume.real setup4Subdomain := by
  have heq : setup4Subdomain = convexHull ℝ
      {WithLp.toLp 2 ![1 - (1 : ℝ), 1], WithLp.toLp 2 ![1, 1 - (1 : ℝ)],
        WithLp.toLp 2 ![1, 1]} := by dsimp only [setup4Subdomain]; norm_num
  rw [heq]; exact volume_real_upperCornerTriangle_pos zero_lt_one
/-- Subdomain-average weight `q = χ_T / |T|` on `T = setup4Subdomain` in Setup 4. -/
def setup4Weight : Euc2 → ℝ :=
  setup4Subdomain.indicator fun _ ↦ (volume.real setup4Subdomain)⁻¹
/-- Continuous spatial bilinear convection form `(u, w) ↦ ∫_D q u (∂₁w + ∂₂w) dx` in Setup 4. -/
def setup4Bilin : DirichletH10 lShapedOpens →L[ℝ] DirichletH10 lShapedOpens →L[ℝ] ℝ :=
  boundedConvectionBilin lShapedOpens setup4Weight (Q_max := (volume.real setup4Subdomain)⁻¹)
    (measurable_const.indicator measurableSet_setup4Subdomain).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ setup4Subdomain <;>
        simp [setup4Weight, hx, abs_of_pos volume_real_setup4Subdomain_pos])
@[simp] theorem setup4Bilin_apply (u w : DirichletH10 lShapedOpens) :
    setup4Bilin u w = ∫ x in (lShapedOpens : Set Euc2), setup4Weight x * valueL lShapedOpens u x *
      ((gradientₗᵢ lShapedOpens w x).ofLp 0 + (gradientₗᵢ lShapedOpens w x).ofLp 1) ∂volume := by
  exact boundedConvectionBilin_apply _ _ _ _ u w
/-- Spatial nonlinear convection goal functional `u ↦ setup4Bilin u u` in Setup 4. -/
def setup4SpatialGoal (u : DirichletH10 lShapedOpens) : ℝ := setup4Bilin u u
@[simp] theorem setup4SpatialGoal_apply (u : DirichletH10 lShapedOpens) :
    setup4SpatialGoal u = setup4Bilin u u := by rfl

end BenchmarkSetups

end Papers.arxiv_2406_05028

end
