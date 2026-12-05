module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tvrtko Tadić, Cassiano Becker, Jennifer
   Neville, "Node Similarities under Random Projections: Limits and Pathological Cases",
   arXiv:2404.10148 (v1), https://arxiv.org/abs/2404.10148. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.JohnsonLindenstrauss
public import Papers.arxiv_2404_10148.Defs

import PaperLib.Probability.Moments.FourierTailMoments
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2404_10148.DotProduct
import Papers.arxiv_2404_10148.Rotation
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Esscher–Bromwich Fourier Bound and All-Pairs Johnson–Lindenstrauss Dot-Product Guarantee

This module refines the Chernoff bound of `DotProduct.lean` via the Bromwich–Laplace inversion
formula (`PaperLib.Probability.Moments.FourierTailMoments`) and exact complex Gaussian MGF
modulus computation, obtaining a `1 / 3` prefactor on single-pair dot-product tails for `6 ≤ q`.
Since `k * (k + 1) / 3 ≤ k * (k - 1)` for all `k ≥ 2`, this lifts `jlTheoremDotProd` from `i < j`
to **all pairs** `i, j : Fin k` (including diagonal `i = j`) under the exact paper bound
`q ≥ 4 * ((1 + ε) / ε ^ 2) * log (k * (k - 1) / δ)` needed for `thm:graphDotProductT` (b)
and `thm:graphDotProduct` (b).
-/

public section

namespace Papers.arxiv_2404_10148

open Complex Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Exact Complex Gaussian MGF Modulus for Projected Dot Products -/

section ComplexGaussianMGF

private lemma integral_cexp_mul_gaussianReal (w : ℂ) :
    ∫ x : ℝ, Complex.exp (w * (x : ℂ)) ∂gaussianReal 0 1 = Complex.exp (w ^ 2 / 2) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
  have heval := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := ℝ)
    (b := (1 / 2 : ℂ)) (by norm_num) w (1 : ℝ)
  simp only [Module.finrank_self, Nat.cast_one, RCLike.inner_apply, conj_trivial, norm_one,
    Complex.ofReal_one, one_pow, mul_one] at heval
  have h_eq : (fun x : ℝ ↦ ((√(2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (((-x ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (w * (x : ℂ))) =
      fun x : ℝ ↦ ((√(2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + w * (x : ℂ)) := by
    ext x
    rw [mul_assoc, ← Complex.exp_add, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs,
      Complex.ofReal_pow]
    congr 2; push_cast; ring
  rw [h_eq, integral_const_mul, heval]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hpref : ((√(2 * Real.pi))⁻¹ : ℂ) * (((Real.pi : ℂ) / (1 / 2 : ℂ)) ^ (1 / 2 : ℂ)) = 1 := by
    rw [show (Real.pi : ℂ) / (1 / 2 : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow h2pi_pos.le, ← Real.sqrt_eq_rpow]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h2pi_pos).ne')
  rw [← mul_assoc, hpref, one_mul]
  congr 1; ring

private lemma integrable_cexp_mul_sq_gaussianReal {b : ℂ} (hb : b.re < 1 / 2) :
    Integrable (fun x : ℝ ↦ Complex.exp (b * (x : ℂ) ^ 2)) (gaussianReal 0 1) := by
  have hmem : (1 : ℝ) ∈ integrableExpSet (fun x : ℝ ↦ b.re * x ^ 2) (gaussianReal 0 1) :=
    (mem_integrableExpSet_mul_sq_gaussianReal_iff b.re 1).mpr (by linarith)
  have hreal : Integrable (fun x : ℝ ↦ Real.exp (b.re * x ^ 2)) (gaussianReal 0 1) := by
    simpa [integrableExpSet] using hmem
  refine hreal.mono' (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (b * (x : ℂ) ^ 2)).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  rw [Complex.norm_exp, show (b * (x : ℂ) ^ 2).re = b.re * x ^ 2 by
    rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring]

private lemma norm_integral_cexp_mul_sq_gaussianReal {b : ℂ} (hb : b.re < 1 / 2) :
    ‖∫ x : ℝ, Complex.exp (b * (x : ℂ) ^ 2) ∂gaussianReal 0 1‖ =
      ‖(1 : ℂ) - 2 * b‖ ^ (-(1 / 2 : ℝ)) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, Complex.real_smul,
    Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp]
  have heq : (fun x : ℝ ↦ ((√(2 * Real.pi))⁻¹ : ℂ) *
      Complex.exp (((-x ^ 2 / 2 : ℝ) : ℂ)) * Complex.exp (b * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦ ((√(2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (-((1 / 2 : ℂ) - b) * ((x : ℂ) + (0 : ℝ) * Complex.I) ^ 2) := by
    ext x
    simp only [Complex.ofReal_zero, zero_mul, add_zero, mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hre : 0 < ((1 / 2 : ℂ) - b).re := by
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.one_re]; linarith
  have h12b_ne : (1 : ℂ) - 2 * b ≠ 0 := fun h0 ↦ by
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.zero_re] at hre0
    have hre' : 0 < 1 - 2 * b.re := by linarith
    linarith
  have hnorm_pos : 0 < ‖(1 : ℂ) - 2 * b‖ := norm_pos_iff.mpr h12b_ne
  have hcp : ‖((Real.pi : ℂ) / ((1 / 2 : ℂ) - b)) ^ (1 / 2 : ℂ)‖ =
      ‖(Real.pi : ℂ) / ((1 / 2 : ℂ) - b)‖ ^ (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_cpow_real]
  rw [heq, integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_add_real_mul_I hre 0]
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), hcp,
    norm_div, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
    show ((1 / 2 : ℂ) - b) = ((1 : ℂ) - 2 * b) / 2 by ring, norm_div, Complex.norm_ofNat,
    div_div_eq_mul_div, mul_comm Real.pi 2, Real.div_rpow (by positivity) hnorm_pos.le,
    Real.sqrt_eq_rpow, ← mul_div_assoc,
    inv_mul_cancel₀ (Real.rpow_pos_of_pos (by positivity) _).ne', one_div,
    ← Real.rpow_neg hnorm_pos.le]

private lemma norm_integral_cexp_mul_norm_sq_multivariateGaussian (q : ℕ) {b : ℂ}
    (hb : b.re < 1 / 2) :
    Integrable (fun v : EuclideanSpace ℝ (Fin q) ↦ Complex.exp (b * (‖v‖ : ℂ) ^ 2))
        (multivariateGaussian 0 1) ∧
      ‖∫ v : EuclideanSpace ℝ (Fin q), Complex.exp (b * (‖v‖ : ℂ) ^ 2)
        ∂multivariateGaussian 0 1‖ = ‖(1 : ℂ) - 2 * b‖ ^ (-(q : ℝ) / 2) := by
  let row := (gaussianReal (0 : ℝ) 1)
  have heq : ((fun v : EuclideanSpace ℝ (Fin q) ↦ Complex.exp (b * (‖v‖ : ℂ) ^ 2)) ∘
      WithLp.toLp 2) = fun x : Fin q → ℝ ↦ ∏ i : Fin q, Complex.exp (b * (x i : ℂ) ^ 2) := by
    ext x
    dsimp [Function.comp]
    rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Complex.ofReal_sum,
      Complex.ofReal_pow, Finset.mul_sum, Complex.exp_sum]
  have hint_prod : Integrable (fun x : Fin q → ℝ ↦
      ∏ i : Fin q, Complex.exp (b * (x i : ℂ) ^ 2)) (Measure.pi fun _ : Fin q ↦ row) :=
    Integrable.fintype_prod fun _ ↦ integrable_cexp_mul_sq_gaussianReal hb
  have hmp : MeasurePreserving (WithLp.toLp 2 : (Fin q → ℝ) → EuclideanSpace ℝ (Fin q))
      (Measure.pi fun _ : Fin q ↦ row) (multivariateGaussian 0 1) :=
    ⟨(PiLp.continuous_toLp 2 (fun _ : Fin q ↦ ℝ)).measurable, by
      rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi]; rfl⟩
  have hcont_v : Continuous fun v : EuclideanSpace ℝ (Fin q) ↦ Complex.exp (b * (‖v‖ : ℂ) ^ 2) := by
    fun_prop
  have hint_mv : Integrable (fun v : EuclideanSpace ℝ (Fin q) ↦
      Complex.exp (b * (‖v‖ : ℂ) ^ 2)) (multivariateGaussian 0 1) := by
    rw [← hmp.map_eq, integrable_map_measure hcont_v.aestronglyMeasurable hmp.aemeasurable, heq]
    exact hint_prod
  refine ⟨hint_mv, ?_⟩
  rw [← hmp.map_eq, integral_map hmp.aemeasurable hcont_v.aestronglyMeasurable,
    show (fun x : Fin q → ℝ ↦ Complex.exp (b * (‖WithLp.toLp 2 x‖ : ℂ) ^ 2)) = _ from heq,
    MeasureTheory.integral_fintype_prod_eq_pow (fun x : ℝ ↦ Complex.exp (b * (x : ℂ) ^ 2))
      (μ := row)]
  rw [norm_pow, Fintype.card_fin, norm_integral_cexp_mul_sq_gaussianReal hb,
    ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1; ring

private lemma norm_complex_mgf_dotProduct_le {q n : ℕ} (hq : 1 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {l : ℝ} (hl0 : 0 < l) (hl2 : l * (1 + cosineSimilarity x y) < 1) (u : ℝ) :
    let ρ := cosineSimilarity x y
    let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
    let a := (1 + ρ) / (1 - l * (1 + ρ))
    let b := (1 - ρ) / (1 + l * (1 - ρ))
    ‖∫ Q, Complex.exp (((l : ℂ) - Complex.I * (u : ℂ)) * (Z Q : ℂ))
        ∂jlGaussianMatrixMeasure q n‖ ≤
      ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2) *
        (1 + (a ^ 2 + b ^ 2) * u ^ 2) ^ (-(q : ℝ) / 4) := by
  intro ρ Z a b
  have hρ := cosineSimilarity_mem_Icc x y
  have h1ρ : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h1m : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have h1p : 0 ≤ 1 + ρ := by linarith [hρ.1]
  have hf1 : 0 < 1 - l * (1 + ρ) := sub_pos.mpr hl2
  have hf2 : 0 < 1 + l * (1 - ρ) := by nlinarith [mul_nonneg hl0.le h1m]
  have hl1 : -1 < l * (1 - ρ) := by nlinarith [mul_nonneg hl0.le h1m]
  have hmgf_int := (mgf_dotprod (q := q) hx hy hl1 hl2).1
  obtain ⟨hM, hN, -, hpair, hdot, -⟩ := representationTheorem hq hx hy
  let M₀ (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) : ℝ :=
    rotVecM hq x y (q := q) p ⟨0, hq⟩
  let N (p : (Fin q → Fin n → ℝ) × EuclideanSpace ℝ (Fin q)) : EuclideanSpace ℝ (Fin q) :=
    rotVecN y (q := q) p
  have hmp0 : MeasurePreserving (fun v : EuclideanSpace ℝ (Fin q) ↦ v ⟨0, hq⟩)
      (multivariateGaussian 0 1) (gaussianReal 0 1) := by
    simpa using measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ (Fin q))) (S := (1 : Matrix (Fin q) (Fin q) ℝ))
      Matrix.PosSemidef.one (i := ⟨0, hq⟩)
  have hpair_mn : HasLaw (fun p ↦ (M₀ p, N p))
      ((gaussianReal 0 1).prod (multivariateGaussian 0 1)) (extProjMeasure q n) :=
    (hmp0.prod (MeasurePreserving.id _)).hasLaw.comp hpair
  let z : ℂ := (l : ℂ) - Complex.I * (u : ℂ)
  let Φ : ℝ × EuclideanSpace ℝ (Fin q) → ℂ := fun mv ↦
    Complex.exp (z * ((ρ * ‖mv.2‖ ^ 2 + mv.1 * ‖mv.2‖ * √(1 - ρ ^ 2) : ℝ) : ℂ))
  have hZ_ext p : Z p.1 = ρ * ‖N p‖ ^ 2 + M₀ p * ‖N p‖ * √(1 - ρ ^ 2) := by
    dsimp [Z, M₀, N]
    rw [unitVec_def, unitVec_def, map_smul, map_smul, inner_smul_left, inner_smul_right,
      conj_trivial, hdot p]
    field_simp [norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]; ring
  have hmp := measurePreserving_fst_extProjMeasure q n
  have hZ_meas : Measurable Z := (continuous_inner.measurable.comp
    ((measurable_unnormalizedProjLinearMap _).prodMk (measurable_unnormalizedProjLinearMap _)))
  have hΦ_meas : Measurable Φ := by fun_prop
  have hint_Z_r : Integrable (fun Q ↦ Real.exp (l * Z Q)) (jlGaussianMatrixMeasure q n) := hmgf_int
  have hint_Z_c : Integrable (fun Q ↦ Complex.exp (z * (Z Q : ℂ)))
      (jlGaussianMatrixMeasure q n) := by
    refine hint_Z_r.mono' ((by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (z * (t : ℂ))).aestronglyMeasurable.comp_measurable hZ_meas)
      (Eventually.of_forall fun Q ↦ ?_)
    rw [Complex.norm_exp, show (z * (Z Q : ℂ)).re = l * Z Q by simp [z]]
  have hZc_meas : Measurable (fun Q ↦ Complex.exp (z * (Z Q : ℂ))) :=
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (z * (t : ℂ))).measurable.comp hZ_meas
  have hint_Φ : Integrable Φ ((gaussianReal 0 1).prod (multivariateGaussian 0 1)) := by
    rw [← hpair_mn.map_eq,
      integrable_map_measure hΦ_meas.aestronglyMeasurable hpair_mn.aemeasurable]
    have hcomp : (Φ ∘ fun p ↦ (M₀ p, N p)) =
        (fun Q ↦ Complex.exp (z * (Z Q : ℂ))) ∘ Prod.fst :=
      funext fun p ↦ by simp [Φ, hZ_ext p]
    rw [hcomp, ← integrable_map_measure hZc_meas.aestronglyMeasurable hmp.aemeasurable, hmp.map_eq]
    exact hint_Z_c
  have hint_swap : ∫ Q, Complex.exp (z * (Z Q : ℂ)) ∂jlGaussianMatrixMeasure q n =
      ∫ v : EuclideanSpace ℝ (Fin q), ∫ m : ℝ, Φ (m, v) ∂gaussianReal 0 1
        ∂multivariateGaussian 0 1 := by
    have hcomp : (fun p ↦ Complex.exp (z * (Z p.1 : ℂ))) = fun p ↦ Φ (M₀ p, N p) :=
      funext fun p ↦ by simp [Φ, hZ_ext p]
    rw [← hmp.map_eq, integral_map hmp.aemeasurable hZc_meas.aestronglyMeasurable]
    change ∫ p, Complex.exp (z * (Z p.1 : ℂ)) ∂extProjMeasure q n = _
    rw [hcomp, ← integral_map hpair_mn.aemeasurable hΦ_meas.aestronglyMeasurable, hpair_mn.map_eq,
      integral_prod_symm _ hint_Φ]
  let γ : ℂ := z * (ρ : ℂ) + z ^ 2 * ((1 - ρ ^ 2 : ℝ) : ℂ) / 2
  have hγ_re : γ.re < 1 / 2 := by
    have hcalc : (1 / 2 : ℝ) - γ.re =
        ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ)) + u ^ 2 * (1 - ρ ^ 2)) / 2 := by
      dsimp [γ, z]; simp [sq]; ring
    linarith [mul_pos hf1 hf2, mul_nonneg (sq_nonneg u) h1ρ]
  have hinner (v : EuclideanSpace ℝ (Fin q)) :
      (∫ m : ℝ, Φ (m, v) ∂gaussianReal 0 1) = Complex.exp (γ * (‖v‖ : ℂ) ^ 2) := by
    have heq : (fun m : ℝ ↦ Φ (m, v)) = fun m : ℝ ↦
        Complex.exp (z * (ρ : ℂ) * (‖v‖ : ℂ) ^ 2) *
          Complex.exp ((z * (‖v‖ * √(1 - ρ ^ 2) : ℝ)) * (m : ℂ)) := by
      ext m; dsimp [Φ]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [heq, integral_const_mul, integral_cexp_mul_gaussianReal, ← Complex.exp_add]
    congr 1
    rw [mul_pow, show ((‖v‖ * √(1 - ρ ^ 2) : ℝ) : ℂ) ^ 2 =
        ((‖v‖ : ℂ) ^ 2) * ((1 - ρ ^ 2 : ℝ) : ℂ) by
      rw [← Complex.ofReal_pow, mul_pow, Real.sq_sqrt h1ρ]; push_cast; ring]
    dsimp [γ]; ring
  rw [hint_swap, integral_congr_ae (Eventually.of_forall hinner),
    (norm_integral_cexp_mul_norm_sq_multivariateGaussian q hγ_re).2]
  have hfac : (1 : ℂ) - 2 * γ = (1 - z * ((1 + ρ : ℝ) : ℂ)) * (1 + z * ((1 - ρ : ℝ) : ℂ)) := by
    dsimp [γ]; push_cast; ring
  have hnorm_fac : ‖(1 : ℂ) - 2 * γ‖ ^ 2 =
      ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ 2 *
        ((1 + a ^ 2 * u ^ 2) * (1 + b ^ 2 * u ^ 2)) := by
    rw [hfac, norm_mul, mul_pow, Complex.sq_norm, Complex.sq_norm]
    have h1 : Complex.normSq (1 - z * ((1 + ρ : ℝ) : ℂ)) =
        (1 - l * (1 + ρ)) ^ 2 * (1 + a ^ 2 * u ^ 2) := by
      have ha : (1 - l * (1 + ρ)) * a = 1 + ρ := mul_div_cancel₀ _ hf1.ne'
      rw [mul_add, mul_one, ← mul_assoc, ← mul_pow, ha]
      simp only [z, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
        Complex.sub_im, Complex.one_im, Complex.mul_im, one_mul, Complex.I_im, sub_self]
      ring
    have h2 : Complex.normSq (1 + z * ((1 - ρ : ℝ) : ℂ)) =
        (1 + l * (1 - ρ)) ^ 2 * (1 + b ^ 2 * u ^ 2) := by
      have hb : (1 + l * (1 - ρ)) * b = 1 - ρ := mul_div_cancel₀ _ hf2.ne'
      rw [mul_add, mul_one, ← mul_assoc, ← mul_pow, hb]
      simp only [z, Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.mul_re,
        Complex.sub_re, Complex.ofReal_re, Complex.I_re, Complex.ofReal_im, mul_zero, zero_mul,
        sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im, Complex.sub_im, one_mul,
        Complex.I_im, zero_add]
      ring
    rw [h1, h2]; ring
  have hsq_ge : ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ 2 * (1 + (a ^ 2 + b ^ 2) * u ^ 2) ≤
      ‖(1 : ℂ) - 2 * γ‖ ^ 2 := by
    rw [hnorm_fac]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_nonneg (sq_nonneg (a * u)) (sq_nonneg (b * u))]) (sq_nonneg _)
  have hq4_le : -(q : ℝ) / 4 ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (Nat.cast_nonneg q)) (by norm_num)
  have hrpow := Real.rpow_le_rpow_of_nonpos (by positivity) hsq_ge hq4_le
  rw [← Real.rpow_natCast ‖(1 : ℂ) - 2 * γ‖ 2, ← Real.rpow_mul (norm_nonneg _),
    show ((2 : ℕ) : ℝ) * (-(q : ℝ) / 4) = -(q : ℝ) / 2 by norm_num; ring] at hrpow
  refine hrpow.trans_eq ?_
  rw [Real.mul_rpow (sq_nonneg _) (by positivity), ← Real.rpow_natCast (_ * _) 2,
    ← Real.rpow_mul (by positivity),
    show ((2 : ℕ) : ℝ) * (-(q : ℝ) / 4) = -(q : ℝ) / 2 by norm_num; ring]

end ComplexGaussianMGF

/-! ### 2. Bromwich Inversion Bound and Cauchy–Schwarz Rational Integrals -/

section BromwichTailBound

private lemma measureReal_pos_le_bromwich {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hW : Measurable W) {α : ℝ} (hα : 0 < α)
    (hInt : Integrable (fun ω ↦ Real.exp (α * W ω)) P) {h : ℝ → ℝ}
    (hbound : ∀ u : ℝ, 0 ≤ u →
      ‖∫ ω, Complex.exp (((α : ℂ) - Complex.I * (u : ℂ)) * (W ω : ℂ)) ∂P‖ ≤ h u)
    (hInt_h : IntegrableOn (fun u : ℝ ↦ h u / √(α ^ 2 + u ^ 2)) (Ioi 0)) :
    Real.pi * P.real {ω | 0 < W ω} ≤ ∫ u in Ioi (0 : ℝ), h u / √(α ^ 2 + u ^ 2) := by
  let f : ℝ → Ω → ℝ := fun u ω ↦
    Complex.re (Complex.exp (((α : ℂ) - Complex.I * (u : ℂ)) * (W ω : ℂ)) /
      ((α : ℂ) - Complex.I * (u : ℂ)))
  let g : ℝ → Ω → ℝ := fun R ω ↦ ∫ u in (0 : ℝ)..R, f u ω
  let L : Ω → ℝ := fun ω ↦ if 0 < W ω then Real.pi else if W ω = 0 then Real.pi / 2 else 0
  obtain ⟨C, hC0, hC⟩ := abs_intervalIntegral_re_cexp_sub_mul_I_div_le hα
  have hden_eq (u : ℝ) : ‖(α : ℂ) - Complex.I * (u : ℂ)‖ = √(α ^ 2 + u ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hre : ((α : ℂ) - Complex.I * (u : ℂ)).re = α := by simp
    have him : ((α : ℂ) - Complex.I * (u : ℂ)).im = -u := by simp
    rw [hre, him]; simp [sq]
  have hf_meas : Measurable (Function.uncurry f) := by
    have hcont : Continuous fun p : ℝ × ℝ ↦
        Complex.re (Complex.exp (((α : ℂ) - Complex.I * (p.1 : ℂ)) * (p.2 : ℂ)) /
          ((α : ℂ) - Complex.I * (p.1 : ℂ))) := by
      refine Complex.continuous_re.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_)
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    exact hcont.measurable.comp (measurable_fst.prodMk (hW.comp measurable_snd))
  have hf_norm (u : ℝ) (ω : Ω) : ‖f u ω‖ ≤ α⁻¹ * Real.exp (α * W ω) := by
    dsimp [f]
    have hnum : ‖Complex.exp (((α : ℂ) - Complex.I * (u : ℂ)) * (W ω : ℂ))‖ =
        Real.exp (α * W ω) := by
      rw [Complex.norm_exp]; simp
    have hge : α ≤ √(α ^ 2 + u ^ 2) :=
      (Real.sqrt_sq hα.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
    calc ‖Complex.re _‖ ≤ ‖Complex.exp _ / ((α : ℂ) - Complex.I * (u : ℂ))‖ :=
          Complex.abs_re_le_norm _
      _ = Real.exp (α * W ω) / √(α ^ 2 + u ^ 2) := by rw [norm_div, hnum, hden_eq]
      _ ≤ Real.exp (α * W ω) / α := div_le_div_of_nonneg_left (Real.exp_pos _).le hα hge
      _ = α⁻¹ * Real.exp (α * W ω) := by ring
  have hg_meas (R : ℝ) (hR : 0 ≤ R) : AEStronglyMeasurable (g R) P := by
    have heq : g R = fun ω ↦ ∫ u in Ioc 0 R, Function.uncurry f (u, ω) :=
      funext fun ω ↦ intervalIntegral.integral_of_le hR
    rw [heq]
    exact (hf_meas.stronglyMeasurable.integral_prod_left'
      (μ := volume.restrict (Ioc 0 R))).aestronglyMeasurable
  have hg_dom : ∀ᶠ R : ℝ in atTop, ∀ᵐ ω ∂P, ‖g R ω‖ ≤ C * Real.exp (α * W ω) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hC (W ω) R hR
  have hg_pt : ∀ᵐ ω ∂P, Tendsto (fun R : ℝ ↦ g R ω) atTop (𝓝 (L ω)) :=
    Eventually.of_forall fun ω ↦ tendsto_intervalIntegral_re_cexp_sub_mul_I_div hα (W ω)
  have htend := tendsto_integral_filter_of_dominated_convergence (fun ω ↦ C * Real.exp (α * W ω))
    (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ hg_meas R hR) hg_dom (hInt.const_mul C) hg_pt
  have hstep (R : ℝ) (hR : 0 ≤ R) :
      ∫ ω, g R ω ∂P ≤ ∫ u in Ioi (0 : ℝ), h u / √(α ^ 2 + u ^ 2) := by
    have hint_prod : Integrable (Function.uncurry f) ((volume.restrict (Ioc 0 R)).prod P) := by
      have hdom_prod : Integrable (fun p : ℝ × Ω ↦ α⁻¹ * Real.exp (α * W p.2))
          ((volume.restrict (Ioc 0 R)).prod P) :=
        (integrableOn_const (C := α⁻¹) (s := Ioc (0 : ℝ) R) measure_Ioc_lt_top.ne :
          Integrable (fun _ : ℝ ↦ α⁻¹) (volume.restrict (Ioc 0 R))).mul_prod hInt
      exact hdom_prod.mono' hf_meas.aestronglyMeasurable
        (Eventually.of_forall fun p ↦ hf_norm p.1 p.2)
    have hswap := integral_integral_swap hint_prod
    have hrew_g : ∫ ω, g R ω ∂P = ∫ ω, (∫ u in Ioc 0 R, f u ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      exact intervalIntegral.integral_of_le hR
    rw [hrew_g, ← hswap]
    have hpoint (u : ℝ) (hu : u ∈ Ioc 0 R) :
        ∫ ω, f u ω ∂P ≤ h u / √(α ^ 2 + u ^ 2) := by
      have hint_u : Integrable (fun ω ↦
          Complex.exp (((α : ℂ) - Complex.I * (u : ℂ)) * (W ω : ℂ)) /
            ((α : ℂ) - Complex.I * (u : ℂ))) P := by
        refine (hInt.const_mul α⁻¹).mono' ((by fun_prop : Continuous fun t : ℝ ↦
            Complex.exp (((α : ℂ) - Complex.I * (u : ℂ)) * (t : ℂ)) /
              ((α : ℂ) - Complex.I * (u : ℂ))).aestronglyMeasurable.comp_measurable hW)
          (Eventually.of_forall fun ω ↦ ?_)
        have hge : α ≤ √(α ^ 2 + u ^ 2) :=
          (Real.sqrt_sq hα.le).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
        rw [norm_div, Complex.norm_exp, hden_eq]
        simp only [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_im, Complex.I_im, zero_mul, sub_self,
          Complex.mul_im, mul_zero, sub_zero]
        exact (div_le_div_of_nonneg_left (Real.exp_pos _).le hα hge).trans_eq (by ring)
      have hre_eq : ∫ ω, f u ω ∂P =
          Complex.re ((∫ ω, Complex.exp (((α : ℂ) - Complex.I * (u : ℂ)) * (W ω : ℂ)) ∂P) /
            ((α : ℂ) - Complex.I * (u : ℂ))) := by
        dsimp [f]
        change ∫ ω, Complex.reCLM _ ∂P = _
        rw [Complex.reCLM.integral_comp_comm hint_u, Complex.reCLM_apply]
        congr 1
        simp_rw [div_eq_mul_inv]
        exact integral_mul_const _ _
      rw [hre_eq]
      calc Complex.re ((∫ ω, Complex.exp _ ∂P) / ((α : ℂ) - Complex.I * (u : ℂ)))
          ≤ ‖(∫ ω, Complex.exp _ ∂P) / ((α : ℂ) - Complex.I * (u : ℂ))‖ :=
            Complex.re_le_norm _
        _ = ‖∫ ω, Complex.exp _ ∂P‖ / √(α ^ 2 + u ^ 2) := by rw [norm_div, hden_eq]
        _ ≤ h u / √(α ^ 2 + u ^ 2) :=
            div_le_div_of_nonneg_right (hbound u hu.1.le) (Real.sqrt_nonneg _)
    have hint_lhs : IntegrableOn (fun u ↦ ∫ ω, f u ω ∂P) (Ioc 0 R) :=
      hint_prod.integral_prod_left
    have hint_rhs : IntegrableOn (fun u ↦ h u / √(α ^ 2 + u ^ 2)) (Ioc 0 R) :=
      hInt_h.mono_set Ioc_subset_Ioi_self
    calc ∫ u in Ioc 0 R, ∫ ω, f u ω ∂P
        ≤ ∫ u in Ioc 0 R, h u / √(α ^ 2 + u ^ 2) :=
          setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpoint
      _ ≤ ∫ u in Ioi 0, h u / √(α ^ 2 + u ^ 2) :=
          setIntegral_mono_set hInt_h (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
            div_nonneg (le_trans (norm_nonneg _) (hbound u hu.le)) (Real.sqrt_nonneg _))
            Ioc_subset_Ioi_self.eventuallySubset
  have hlim : ∫ ω, L ω ∂P ≤ ∫ u in Ioi (0 : ℝ), h u / √(α ^ 2 + u ^ 2) :=
    le_of_tendsto htend (eventually_ge_atTop (0 : ℝ) |>.mono hstep)
  let S : Set Ω := {ω | 0 < W ω}
  have hSm : MeasurableSet S := hW measurableSet_Ioi
  have hind_int : Integrable (Set.indicator S (fun _ ↦ Real.pi)) P :=
    (integrable_const Real.pi).indicator hSm
  have hL_int : Integrable L P := by
    have hL_meas : Measurable L := by
      refine Measurable.ite hSm measurable_const
        (Measurable.ite (hW (measurableSet_singleton 0)) measurable_const measurable_const)
    refine Integrable.of_bound hL_meas.aestronglyMeasurable Real.pi
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [L]; split_ifs
    · exact (abs_of_pos Real.pi_pos).le
    · rw [abs_of_pos (half_pos Real.pi_pos)]; linarith [Real.pi_pos]
    · simp [Real.pi_pos.le]
  have hpi_le : Real.pi * P.real S ≤ ∫ ω, L ω ∂P := by
    calc Real.pi * P.real S
        = ∫ ω, Set.indicator S (fun _ ↦ Real.pi) ω ∂P := by
          rw [integral_indicator hSm, setIntegral_const, smul_eq_mul, mul_comm, Measure.real_def]
      _ ≤ ∫ ω, L ω ∂P := integral_mono hind_int hL_int fun ω ↦ by
          dsimp [L, S, Set.indicator]; split_ifs <;> linarith [Real.pi_pos]
  exact hpi_le.trans hlim

private lemma integrableOn_Ioi_inv_one_add_mul_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ (1 + c ^ 2 * u ^ 2)⁻¹) (Ioi 0) :=
  ((integrable_inv_one_add_mul_sq hc.ne').congr (.of_forall fun u ↦ by ring)).integrableOn

private lemma integral_Ioi_inv_one_add_mul_sq {c : ℝ} (hc : 0 < c) :
    ∫ u in Ioi (0 : ℝ), (1 + c ^ 2 * u ^ 2)⁻¹ = Real.pi / (2 * c) := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ c⁻¹ * Real.arctan (c * x)) (1 + c ^ 2 * u ^ 2)⁻¹ u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ ↦ c * x) c u := by simpa using (hasDerivAt_id u).const_mul c
    have hd := ((Real.hasDerivAt_arctan (c * u)).comp u h1).const_mul c⁻¹
    rwa [show c⁻¹ * (1 / (1 + (c * u) ^ 2) * c) = (1 + c ^ 2 * u ^ 2)⁻¹ by
      field_simp [hc.ne']] at hd
  have htend : Tendsto (fun x : ℝ ↦ c⁻¹ * Real.arctan (c * x)) atTop (𝓝 (Real.pi / (2 * c))) := by
    have ht := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.const_mul_atTop hc)).const_mul c⁻¹
    rw [show Real.pi / (2 * c) = c⁻¹ * (Real.pi / 2) by ring]
    exact ht
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_inv_one_add_mul_sq hc)
    htend
  simpa using h

private lemma integrableOn_Ioi_inv_one_add_mul_sq_sq {d : ℝ} (hd : 0 < d) :
    IntegrableOn (fun u : ℝ ↦ (1 + d ^ 2 * u ^ 2)⁻¹ ^ 2) (Ioi 0) := by
  have hcont : Continuous fun u : ℝ ↦ (1 + d ^ 2 * u ^ 2)⁻¹ ^ 2 := by
    fun_prop (disch := intro u; positivity)
  refine (integrableOn_Ioi_inv_one_add_mul_sq hd).mono' hcont.aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity), sq]
  exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))

private lemma integral_Ioi_inv_one_add_mul_sq_sq {d : ℝ} (hd : 0 < d) :
    ∫ u in Ioi (0 : ℝ), (1 + d ^ 2 * u ^ 2)⁻¹ ^ 2 = Real.pi / (4 * d) := by
  let F : ℝ → ℝ := fun x ↦ x / (2 * (1 + d ^ 2 * x ^ 2)) + (2 * d)⁻¹ * Real.arctan (d * x)
  have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F ((1 + d ^ 2 * x ^ 2)⁻¹ ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + d ^ 2 * t ^ 2)) (4 * d ^ 2 * x) x := by
      have hp := ((hasDerivAt_pow 2 x).const_mul (d ^ 2)).const_add 1 |>.const_mul 2
      convert hp using 1
      norm_num; ring
    have hq : HasDerivAt (fun t : ℝ ↦ t / (2 * (1 + d ^ 2 * t ^ 2)))
        ((1 * (2 * (1 + d ^ 2 * x ^ 2)) - x * (4 * d ^ 2 * x)) /
          (2 * (1 + d ^ 2 * x ^ 2)) ^ 2) x :=
      (hasDerivAt_id x).div hd1 (by positivity : 2 * (1 + d ^ 2 * x ^ 2) ≠ 0)
    have hdx : HasDerivAt (fun t : ℝ ↦ d * t) d x := by simpa using (hasDerivAt_id x).const_mul d
    have ha : HasDerivAt (fun t : ℝ ↦ (2 * d)⁻¹ * Real.arctan (d * t))
        ((2 * d)⁻¹ * (1 / (1 + (d * x) ^ 2) * d)) x :=
      ((Real.hasDerivAt_arctan (d * x)).comp x hdx).const_mul (2 * d)⁻¹
    have had := hq.add ha
    have hden : 1 + d ^ 2 * x ^ 2 ≠ 0 := by positivity
    rwa [show (1 * (2 * (1 + d ^ 2 * x ^ 2)) - x * (4 * d ^ 2 * x)) /
          (2 * (1 + d ^ 2 * x ^ 2)) ^ 2 + (2 * d)⁻¹ * (1 / (1 + (d * x) ^ 2) * d) =
        (1 + d ^ 2 * x ^ 2)⁻¹ ^ 2 by field_simp [hd.ne', hden]; ring] at had
  have htend0 : Tendsto (fun x : ℝ ↦ x / (2 * (1 + d ^ 2 * x ^ 2))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ ↦ (2 * d ^ 2 * x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * d ^ 2))
    refine squeeze_zero' (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ by positivity)
      (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_) hlim
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg d, sq_nonneg x]
  have htend : Tendsto F atTop (𝓝 (Real.pi / (4 * d))) := by
    have ha := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (tendsto_id.const_mul_atTop hd)).const_mul (2 * d)⁻¹
    rw [show Real.pi / (4 * d) = 0 + (2 * d)⁻¹ * (Real.pi / 2) by field_simp [hd.ne']; ring]
    exact htend0.add ha
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
    (integrableOn_Ioi_inv_one_add_mul_sq_sq hd) htend
  simpa [F] using h

private lemma integral_Ioi_inv_mul_inv {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹ =
        Real.pi / (2 * (α⁻¹ + d)) := by
  have hint : IntegrableOn (fun u : ℝ ↦ (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹) (Ioi 0) := by
    have hcont : Continuous fun u : ℝ ↦ (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹ := by
      fun_prop (disch := intro u; positivity)
    refine (integrableOn_Ioi_inv_one_add_mul_sq hd).mono' hcont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ (by
      have := div_nonneg (sq_nonneg u) (sq_nonneg α); linarith))
  refine ⟨hint, ?_⟩
  by_cases heq : α⁻¹ = d
  · have hrew : ∀ u : ℝ, (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹ =
        (1 + d ^ 2 * u ^ 2)⁻¹ ^ 2 := fun u ↦ by
      have h1 : 1 + u ^ 2 / α ^ 2 = 1 + (α⁻¹) ^ 2 * u ^ 2 := by ring
      rw [h1, heq, ← sq]
    simp_rw [hrew]
    rw [integral_Ioi_inv_one_add_mul_sq_sq hd, heq]
    ring
  · have hdiff : (α⁻¹) ^ 2 - d ^ 2 ≠ 0 := fun h ↦ heq (by
      have := mul_eq_zero.mp (by linear_combination h : (α⁻¹ - d) * (α⁻¹ + d) = 0)
      rcases this with h1 | h2
      · exact sub_eq_zero.mp h1
      · linarith [inv_pos.mpr hα])
    have hdiff' : 1 - α ^ 2 * d ^ 2 ≠ 0 := fun h ↦ hdiff (by
      rw [inv_pow]; field_simp [hα.ne']; linear_combination h)
    have hsplit : (fun u : ℝ ↦ (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹) =
        fun u : ℝ ↦ ((α⁻¹) ^ 2 - d ^ 2)⁻¹ *
          ((α⁻¹) ^ 2 * (1 + (α⁻¹) ^ 2 * u ^ 2)⁻¹ - d ^ 2 * (1 + d ^ 2 * u ^ 2)⁻¹) := by
      ext u
      have h1 : 1 + u ^ 2 / α ^ 2 = 1 + (α⁻¹) ^ 2 * u ^ 2 := by ring
      have h2 : 1 + (α⁻¹) ^ 2 * u ^ 2 ≠ 0 := by positivity
      have h3 : 1 + d ^ 2 * u ^ 2 ≠ 0 := by positivity
      rw [h1]; field_simp [hdiff', hdiff, hα.ne', hd.ne', h2, h3]; ring
    rw [hsplit, integral_const_mul, integral_sub
        ((integrableOn_Ioi_inv_one_add_mul_sq (inv_pos.mpr hα)).const_mul _)
        ((integrableOn_Ioi_inv_one_add_mul_sq hd).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_Ioi_inv_one_add_mul_sq (inv_pos.mpr hα), integral_Ioi_inv_one_add_mul_sq hd]
    field_simp [hdiff', hdiff, (inv_pos.mpr hα).ne', hd.ne']; ring

private lemma integral_Ioi_cauchySchwarz_three_halves {α d : ℝ} (hα : 0 < α) (hd : 0 < d) :
    IntegrableOn (fun u : ℝ ↦
        (1 + u ^ 2 / α ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + d ^ 2 * u ^ 2) ^ (-(3 / 2 : ℝ))) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ),
          (1 + u ^ 2 / α ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + d ^ 2 * u ^ 2) ^ (-(3 / 2 : ℝ)) ≤
        Real.pi * α / √(8 * (α * d) * (1 + α * d)) := by
  let f : ℝ → ℝ := fun u ↦ (1 + u ^ 2 / α ^ 2) ^ (-(1 / 2 : ℝ)) *
    (1 + d ^ 2 * u ^ 2) ^ (-(1 / 2 : ℝ))
  let g : ℝ → ℝ := fun u ↦ (1 + d ^ 2 * u ^ 2)⁻¹
  have hf_cont : Continuous f :=
    ((continuous_const.add ((continuous_pow 2).div_const _)).rpow_const fun u ↦ Or.inl
      (add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (sq_nonneg u) (sq_nonneg α))).ne').mul
      ((continuous_const.add (continuous_const.mul (continuous_pow 2))).rpow_const fun u ↦
        Or.inl (add_pos_of_pos_of_nonneg zero_lt_one
          (mul_nonneg (sq_nonneg d) (sq_nonneg u))).ne')
  have hg_cont : Continuous g :=
    (continuous_const.add (continuous_const.mul (continuous_pow 2))).inv₀ fun u ↦
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg d) (sq_nonneg u))).ne'
  have hfg : (fun u : ℝ ↦
      (1 + u ^ 2 / α ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + d ^ 2 * u ^ 2) ^ (-(3 / 2 : ℝ))) =
      fun u : ℝ ↦ f u * g u := by
    ext u
    dsimp [f, g]
    have hp : 0 < 1 + d ^ 2 * u ^ 2 := by positivity
    rw [mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hp]
    congr 2; ring
  have hf_sq : (fun u : ℝ ↦ ‖f u‖ ^ 2) =
      fun u : ℝ ↦ (1 + u ^ 2 / α ^ 2)⁻¹ * (1 + d ^ 2 * u ^ 2)⁻¹ := by
    ext u
    rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]
    dsimp [f]
    rw [mul_pow, ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul (by positivity)]
    norm_num; rw [Real.rpow_neg_one, Real.rpow_neg_one]
  have hf_mem : MemLp f 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq_norm hf_cont.aestronglyMeasurable, hf_sq]
    exact (integral_Ioi_inv_mul_inv hα hd).1
  have hg_mem : MemLp g 2 (volume.restrict (Ioi 0)) := by
    rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
    exact (integrableOn_Ioi_inv_one_add_mul_sq_sq hd).congr_fun
      (fun u _ ↦ by
        rw [Real.norm_of_nonneg (by dsimp [g]; positivity)])
      measurableSet_Ioi
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf_mem hg_mem
  have hsq1 : ∫ u in Ioi (0 : ℝ), f u ^ 2 = Real.pi / (2 * (α⁻¹ + d)) := by
    simpa [Real.norm_eq_abs, sq_abs] using (show ∫ u in Ioi (0 : ℝ), ‖f u‖ ^ 2 = _ by
      rw [hf_sq]; exact (integral_Ioi_inv_mul_inv hα hd).2)
  have hsq2 : ∫ u in Ioi (0 : ℝ), g u ^ 2 = Real.pi / (4 * d) :=
    integral_Ioi_inv_one_add_mul_sq_sq hd
  rw [hsq1, hsq2] at hcs
  have hprod : (Real.pi / (2 * (α⁻¹ + d))) * (Real.pi / (4 * d)) =
      (Real.pi * α) ^ 2 / (8 * (α * d) * (1 + α * d)) := by
    have h1 : 0 < α⁻¹ + d := add_pos (inv_pos.mpr hα) hd
    have h2 : 0 < 1 + α * d := by positivity
    field_simp [hα.ne', hd.ne', h1.ne', h2.ne']; ring
  rw [hprod] at hcs
  refine ⟨hfg ▸ (hf_mem.integrable_mul hg_mem), ?_⟩
  rw [hfg]
  have hsqrt := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq (integral_nonneg fun u ↦ by dsimp [f, g]; positivity),
    Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt
  exact hsqrt

private lemma one_add_mul_le_rpow_of_one_le {p y : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y) :
    1 + p * y ≤ (1 + y) ^ p := by
  let f : ℝ → ℝ := fun t ↦ (1 + t) ^ p - (1 + p * t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt f (p * ((1 + t) ^ (p - 1) - 1)) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ p) (p * (1 + t) ^ (p - 1)) t := by
      have hcomp := ((hasDerivAt_id t).const_add 1).rpow_const (p := p)
        (Or.inl (by dsimp; linarith [show 0 ≤ t from ht]))
      simpa using hcomp
    have h2 : HasDerivAt (fun s : ℝ ↦ 1 + p * s) p t := by
      simpa using ((hasDerivAt_id t).const_mul p).const_add 1
    have h12 := h1.sub h2
    rwa [show p * (1 + t) ^ (p - 1) - p = p * ((1 + t) ^ (p - 1) - 1) by ring] at h12
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ))
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonneg (by linarith) (sub_nonneg.mpr (Real.one_le_rpow
      (by linarith [show 0 ≤ t from interior_subset ht]) (by linarith))))
    (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy
  dsimp [f] at hmono; simp only [add_zero, Real.one_rpow, mul_zero, sub_self] at hmono
  linarith

private noncomputable def esscherTailBound (q : ℕ) (ρ l t : ℝ) : ℝ :=
  let a := (1 + ρ) / (1 - l * (1 + ρ))
  let b := (1 - ρ) / (1 + l * (1 - ρ))
  let d := √((q : ℝ) / 6 * (a ^ 2 + b ^ 2))
  Real.exp (-l * t) * ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2) /
    √(8 * (l * d) * (1 + l * d))

private lemma dotProduct_unit_strict_tail_le_esscher {q n : ℕ} (hq : 6 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {l : ℝ} (hl0 : 0 < l) (hl2 : l * (1 + cosineSimilarity x y) < 1) (t : ℝ) :
    (jlGaussianMatrixMeasure q n).real {Q | t <
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫} ≤
      esscherTailBound q (cosineSimilarity x y) l t := by
  dsimp only [esscherTailBound]
  set ρ := cosineSimilarity x y
  let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
    ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
  set a := (1 + ρ) / (1 - l * (1 + ρ))
  set b := (1 - ρ) / (1 + l * (1 - ρ))
  set d := √((q : ℝ) / 6 * (a ^ 2 + b ^ 2))
  change (jlGaussianMatrixMeasure q n).real {Q | t < Z Q} ≤ _
  have hq1 : 1 ≤ q := by omega
  have hρ := cosineSimilarity_mem_Icc x y
  have h1m : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hf1 : 0 < 1 - l * (1 + ρ) := sub_pos.mpr hl2
  have hf2 : 0 < 1 + l * (1 - ρ) := by nlinarith [mul_nonneg hl0.le h1m]
  have hl1 : -1 < l * (1 - ρ) := by nlinarith [mul_nonneg hl0.le h1m]
  have hc2_pos : 0 < a ^ 2 + b ^ 2 := by
    have hap : 0 ≤ a := div_nonneg (by linarith [hρ.1]) hf1.le
    have hbp : 0 ≤ b := div_nonneg h1m hf2.le
    have hab : 0 < a + b := by
      rcases le_or_gt ρ 0 with h | h
      · exact add_pos_of_nonneg_of_pos hap (div_pos (by linarith) hf2)
      · exact add_pos_of_pos_of_nonneg (div_pos (by linarith [hρ.1]) hf1) hbp
    nlinarith [sq_nonneg (a - b)]
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (mul_pos (by positivity) hc2_pos)
  let W : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦ Z Q - t
  have hW_meas : Measurable W := (continuous_inner.measurable.comp
    ((measurable_unnormalizedProjLinearMap _).prodMk (measurable_unnormalizedProjLinearMap _))).sub
    measurable_const
  have hInt_W : Integrable (fun Q ↦ Real.exp (l * W Q)) (jlGaussianMatrixMeasure q n) := by
    refine ((mgf_dotprod (q := q) hx hy hl1 hl2).1.const_mul (Real.exp (-l * t))).congr
      (.of_forall fun Q ↦ by dsimp [W, Z]; rw [← Real.exp_add]; congr 1; ring)
  let C₀ : ℝ := Real.exp (-l * t) * ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2)
  let h : ℝ → ℝ := fun u ↦ C₀ * (1 + d ^ 2 * u ^ 2) ^ (-(3 / 2 : ℝ))
  have hbound (u : ℝ) (_ : 0 ≤ u) :
      ‖∫ Q, Complex.exp (((l : ℂ) - Complex.I * (u : ℂ)) * (W Q : ℂ))
        ∂jlGaussianMatrixMeasure q n‖ ≤ h u := by
    have hrew : (fun Q ↦ Complex.exp (((l : ℂ) - Complex.I * (u : ℂ)) * (W Q : ℂ))) =
        fun Q ↦ Complex.exp (-(((l : ℂ) - Complex.I * (u : ℂ)) * (t : ℂ))) *
          Complex.exp (((l : ℂ) - Complex.I * (u : ℂ)) * (Z Q : ℂ)) := by
      ext Q; rw [← Complex.exp_add]; congr 1; dsimp [W]; push_cast; ring
    rw [hrew, integral_const_mul, norm_mul, Complex.norm_exp,
      show (-(((l : ℂ) - Complex.I * (u : ℂ)) * (t : ℂ))).re = -l * t by simp]
    have hmgf := norm_complex_mgf_dotProduct_le hq1 hx hy hl0 hl2 u
    have hbern : (1 + (a ^ 2 + b ^ 2) * u ^ 2) ^ (-(q : ℝ) / 4) ≤
        (1 + d ^ 2 * u ^ 2) ^ (-(3 / 2 : ℝ)) := by
      have hq6 : (6 : ℝ) ≤ q := by exact_mod_cast hq
      have h1 : 1 + ((q : ℝ) / 6) * ((a ^ 2 + b ^ 2) * u ^ 2) ≤
          (1 + (a ^ 2 + b ^ 2) * u ^ 2) ^ ((q : ℝ) / 6) :=
        one_add_mul_le_rpow_of_one_le (by linarith) (mul_nonneg hc2_pos.le (sq_nonneg u))
      have hdsq : d ^ 2 = (q : ℝ) / 6 * (a ^ 2 + b ^ 2) := Real.sq_sqrt (by positivity)
      rw [← mul_assoc, ← hdsq] at h1
      have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      rwa [← Real.rpow_mul (by positivity), show ((q : ℝ) / 6) * (-(3 / 2 : ℝ)) = -(q : ℝ) / 4 by
        ring] at h2
    calc Real.exp (-l * t) * ‖∫ Q, Complex.exp _ ∂_‖
        ≤ Real.exp (-l * t) *
            (((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2) *
              (1 + (a ^ 2 + b ^ 2) * u ^ 2) ^ (-(q : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = C₀ * (1 + (a ^ 2 + b ^ 2) * u ^ 2) ^ (-(q : ℝ) / 4) := by dsimp [C₀]; ring
      _ ≤ h u := mul_le_mul_of_nonneg_left hbern (by dsimp [C₀]; positivity)
  have hden_rew (u : ℝ) : h u / √(l ^ 2 + u ^ 2) = (C₀ * l⁻¹) *
      ((1 + u ^ 2 / l ^ 2) ^ (-(1 / 2 : ℝ)) * (1 + d ^ 2 * u ^ 2) ^ (-(3 / 2 : ℝ))) := by
    have hsqrt : √(l ^ 2 + u ^ 2) = l * (1 + u ^ 2 / l ^ 2) ^ (1 / 2 : ℝ) := by
      calc √(l ^ 2 + u ^ 2)
          = √(l ^ 2 * (1 + u ^ 2 / l ^ 2)) := by congr 1; field_simp [hl0.ne']
        _ = √(l ^ 2) * √(1 + u ^ 2 / l ^ 2) := Real.sqrt_mul (sq_nonneg l) _
        _ = l * (1 + u ^ 2 / l ^ 2) ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_sq hl0.le, Real.sqrt_eq_rpow]
    rw [hsqrt, Real.rpow_neg (by positivity)]
    dsimp [h]; field_simp [hl0.ne', (Real.rpow_pos_of_pos (by positivity : 0 < 1 + u ^ 2 / l ^ 2)
      (1 / 2 : ℝ)).ne']
  have hcs := integral_Ioi_cauchySchwarz_three_halves hl0 hd_pos
  have hInt_h : IntegrableOn (fun u : ℝ ↦ h u / √(l ^ 2 + u ^ 2)) (Ioi 0) := by
    simp_rw [hden_rew]; exact hcs.1.const_mul _
  have hbr := measureReal_pos_le_bromwich hW_meas hl0 hInt_W hbound hInt_h
  simp_rw [hden_rew, integral_const_mul] at hbr
  have hbr' : Real.pi * (jlGaussianMatrixMeasure q n).real {Q | t < Z Q} ≤
      (C₀ * l⁻¹) * (Real.pi * l / √(8 * (l * d) * (1 + l * d))) := by
    have hsub : {Q | t < Z Q} = {Q | 0 < W Q} := by ext Q; simp [W]
    rw [hsub]
    exact hbr.trans (mul_le_mul_of_nonneg_left hcs.2 (by dsimp [C₀]; positivity))
  have hfin : (C₀ * l⁻¹) * (Real.pi * l / √(8 * (l * d) * (1 + l * d))) =
      Real.pi * (C₀ / √(8 * (l * d) * (1 + l * d))) := by
    field_simp [hl0.ne']
  rw [hfin] at hbr'
  exact le_of_mul_le_mul_left hbr' Real.pi_pos

private lemma dotProduct_unit_weak_tail_le_esscher {q n : ℕ} (hq : 6 ≤ q)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hy : y ≠ 0)
    {l : ℝ} (hl0 : 0 < l) (hl2 : l * (1 + cosineSimilarity x y) < 1) (t : ℝ) :
    (jlGaussianMatrixMeasure q n).real {Q | t ≤
      ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫} ≤
      esscherTailBound q (cosineSimilarity x y) l t := by
  let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
    ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
  change (jlGaussianMatrixMeasure q n).real {Q | t ≤ Z Q} ≤ _
  let P := jlGaussianMatrixMeasure q n
  let B : ℝ := esscherTailBound q (cosineSimilarity x y) l t
  let S : ℕ → Set (Fin q → Fin n → ℝ) := fun m ↦ {Q | t - ((m : ℝ) + 1)⁻¹ < Z Q}
  have hZ_meas : Measurable Z := continuous_inner.measurable.comp
    ((measurable_unnormalizedProjLinearMap _).prodMk (measurable_unnormalizedProjLinearMap _))
  have hs_meas : ∀ m : ℕ, NullMeasurableSet (S m) P := fun m ↦
    (measurableSet_lt measurable_const hZ_meas).nullMeasurableSet
  have hanti : Antitone S := fun m₁ m₂ hm Q hQ ↦ by
    simp only [S, mem_ofPred_eq] at hQ ⊢
    have hle : ((m₂ : ℝ) + 1)⁻¹ ≤ ((m₁ : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by gcongr)
    linarith
  have hinter : (⋂ m : ℕ, S m) = {Q | t ≤ Z Q} := by
    ext Q; simp only [mem_iInter, S, mem_ofPred_eq]; constructor
    · intro h; by_contra hlt; push Not at hlt
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
      have := h m
      rw [one_div] at hm
      linarith
    · intro h m
      have hpos : (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := by positivity
      linarith
  have htend_m : Tendsto (fun m : ℕ ↦ P.real (S m)) atTop (𝓝 (P.real {Q | t ≤ Z Q})) := by
    have h0 := tendsto_measure_iInter_atTop hs_meas hanti ⟨0, measure_ne_top P (S 0)⟩
    rw [hinter] at h0
    exact (ENNReal.tendsto_toReal (measure_ne_top P {Q | t ≤ Z Q})).comp h0
  have htend_r : Tendsto (fun m : ℕ ↦ Real.exp (l * ((m : ℝ) + 1)⁻¹) * B) atTop (𝓝 B) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using ((Real.continuous_exp.continuousAt.tendsto.comp (hinv.const_mul l)).mul_const B)
  refine le_of_tendsto_of_tendsto htend_m htend_r (Eventually.of_forall fun m ↦ ?_)
  refine (dotProduct_unit_strict_tail_le_esscher hq hx hy hl0 hl2 (t - ((m : ℝ) + 1)⁻¹)).trans_eq ?_
  dsimp only [B, esscherTailBound]
  rw [show -l * (t - ((m : ℝ) + 1)⁻¹) = l * ((m : ℝ) + 1)⁻¹ + -l * t by ring, Real.exp_add]
  ring

end BromwichTailBound

/-! ### 3. One-Third Tail Bound and All-Pairs Johnson–Lindenstrauss Theorem -/

section OneThirdTailAndAllPairsJL

private lemma exp_neg_le_inv_one_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by
  have hsum := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at hsum
  rw [Real.exp_neg]
  exact inv_anti₀ (by positivity) (by linarith)

private lemma six_le_of_dotProduct_log_two {q : ℕ} {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log 2 ≤ (q : ℝ)) : 6 ≤ q := by
  have h2ε : 2 < (1 + ε) / ε ^ 2 := by
    rw [lt_div_iff₀ (sq_pos_of_pos hε.1)]
    nlinarith [hε.1, hε.2]
  have hlog : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h5 : (5 : ℝ) < (q : ℝ) := by nlinarith
  exact Nat.cast_lt.mp h5 |>.succ_le

private lemma esscher_prefactor_neg_ge' {r u₀ x s ε : ℝ} (hr : 0.693 ≤ r)
    (hs_le : s ≤ 1) (hε : ε ∈ Ioo 0 1) (hse : ε ≤ s) (hu₀_nn : 0 ≤ u₀)
    (hu₀_sq : u₀ ^ 2 = (2 * r / 3) * (1 + ε) *
      (((1 - s) / (1 + s ^ 2)) ^ 2 + ((1 + s) / (1 + s ^ 2 + 2 * ε)) ^ 2))
    (hx_eq : x = 2 * r * ((1 + s) * (1 - s + ε)) / ((1 + s ^ 2) + (1 - s) * ε))
    (hx_nn : 0 ≤ x) :
    9 * Real.exp (-x) ≤ 8 * u₀ * (1 + u₀) := by
  set r₀ : ℝ := 0.693
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have h1ε_pos : 0 < 1 + ε := by linarith
  have h1m : 0 ≤ 1 - s := by linarith [hs_le]
  have hs0 : 0 < s := lt_of_lt_of_le hε0 hse
  have hden1_pos : 0 < (1 + s ^ 2) + (1 - s) * ε := by nlinarith
  have hden2_pos : 0 < 1 + s ^ 2 + 2 * ε := by positivity
  have hrat : (1 + ε)⁻¹ ≤ (1 + s) / (1 + s ^ 2 + 2 * ε) := by
    rw [inv_eq_one_div, div_le_div_iff₀ h1ε_pos hden2_pos]
    nlinarith [hs_le, hse]
  set u₁ : ℝ := √(2 * r₀ / (3 * (1 + ε)))
  have hu₁_pos : 0 < u₁ := by positivity
  have hu₁_sq : u₁ ^ 2 = 2 * r₀ / (3 * (1 + ε)) := Real.sq_sqrt (by positivity)
  have hu₁_le_u₀ : u₁ ≤ u₀ := by
    have hsq_le : u₁ ^ 2 ≤ u₀ ^ 2 := by
      rw [hu₁_sq, hu₀_sq]
      have hsq1 : (1 + ε)⁻¹ ^ 2 ≤ ((1 - s) / (1 + s ^ 2)) ^ 2 +
          ((1 + s) / (1 + s ^ 2 + 2 * ε)) ^ 2 :=
        (pow_le_pow_left₀ (inv_nonneg.mpr h1ε_pos.le) hrat 2).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      have h1 : 2 * r₀ / (3 * (1 + ε)) = (2 * r₀ / 3) * (1 + ε) * (1 + ε)⁻¹ ^ 2 := by
        field_simp [h1ε_pos.ne']
      rw [h1]; gcongr
    nlinarith
  have hu₁_hi : u₁ ≤ 0.68 := by
    have hsq_hi : u₁ ^ 2 ≤ (0.68 : ℝ) ^ 2 := by
      rw [hu₁_sq, div_le_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hu₁_lo : 0.47 ≤ u₁ := by
    have hsq_lo : (0.47 : ℝ) ^ 2 ≤ u₁ ^ 2 := by
      rw [hu₁_sq, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have hx_ge : 2 * r₀ * ε ≤ x := by
    rw [hx_eq, le_div_iff₀ hden1_pos]
    have hdiff : (1 + s) * (1 - s + ε) - ε * ((1 + s ^ 2) + (1 - s) * ε) =
        (1 - s) * (1 + s + ε * (s - ε)) := by ring
    have h1 : ε * ((1 + s ^ 2) + (1 - s) * ε) ≤ (1 + s) * (1 - s + ε) := by
      rw [← sub_nonneg, hdiff]
      exact mul_nonneg h1m (by nlinarith [hs0, hε0, hse])
    have h2 : 2 * r₀ * (ε * ((1 + s ^ 2) + (1 - s) * ε)) ≤
        2 * r * ((1 + s) * (1 - s + ε)) :=
      mul_le_mul (by linarith) h1 (mul_nonneg hε0.le hden1_pos.le) (by positivity)
    linarith
  have he_eq : ε = 2 * r₀ / (3 * u₁ ^ 2) - 1 := by
    have hmul : (3 * (1 + ε)) * u₁ ^ 2 = 2 * r₀ := by
      rw [hu₁_sq, mul_div_cancel₀ _ (by positivity)]
    rw [eq_sub_iff_add_eq, eq_div_iff (by positivity)]
    linarith
  have hpoly : 9 ≤ 8 * u₁ * (1 + u₁) * (1 + 2 * r₀ * ε) := by
    rw [he_eq]
    have hnum_pos : 0 ≤ 8 * (1 + u₁) * (3 * (1 - 2 * r₀) * u₁ ^ 2 + 4 * r₀ ^ 2) - 27 * u₁ := by
      set v : ℝ := 0.68 - u₁
      have hv0 : 0 ≤ v := sub_nonneg.mpr hu₁_hi
      have hv25 : v ≤ 0.25 := by dsimp [v]; linarith
      have hq_pos : 0 ≤ 37.0820928 - 28.16256 * v + 9.264 * v ^ 2 := by
        have : (28.16256 : ℝ) * v ≤ 28.16256 * 0.25 := by linarith
        nlinarith [sq_nonneg v]
      have hid : 8 * (1 + u₁) * (3 * (1 - 2 * r₀) * u₁ ^ 2 + 4 * r₀ ^ 2) - 27 * u₁ =
          0.261614592 + v * (37.0820928 - 28.16256 * v + 9.264 * v ^ 2) := by
        dsimp [v, r₀]; ring
      rw [hid]; exact add_nonneg (by norm_num) (mul_nonneg hv0 hq_pos)
    have hdiv : 9 * (3 * u₁ ^ 2) ≤ (8 * u₁ * (1 + u₁) *
        (3 * u₁ ^ 2 + 2 * r₀ * (2 * r₀ - 3 * u₁ ^ 2))) := by
      have hid : 8 * u₁ * (1 + u₁) * (3 * u₁ ^ 2 + 2 * r₀ * (2 * r₀ - 3 * u₁ ^ 2)) -
          9 * (3 * u₁ ^ 2) =
          u₁ * (8 * (1 + u₁) * (3 * (1 - 2 * r₀) * u₁ ^ 2 + 4 * r₀ ^ 2) - 27 * u₁) := by ring
      rw [← sub_nonneg, hid]; exact mul_nonneg hu₁_pos.le hnum_pos
    have h1x_eq : 1 + 2 * r₀ * (2 * r₀ / (3 * u₁ ^ 2) - 1) =
        (3 * u₁ ^ 2 + 2 * r₀ * (2 * r₀ - 3 * u₁ ^ 2)) / (3 * u₁ ^ 2) := by
      rw [eq_div_iff (by positivity), add_mul, mul_assoc, sub_mul,
        div_mul_cancel₀ _ (by positivity)]
      ring
    rw [h1x_eq, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    exact hdiv
  have h1x : 1 + 2 * r₀ * ε ≤ 1 + x + x ^ 2 / 2 :=
    (add_le_add_right hx_ge 1).trans
      (le_add_of_nonneg_right (div_nonneg (sq_nonneg x) (by norm_num)))
  have hmono_u : 8 * u₁ * (1 + u₁) ≤ 8 * u₀ * (1 + u₀) := by nlinarith
  have h1r_nn : 0 ≤ 1 + 2 * r₀ * ε := by positivity
  have h8u_nn : 0 ≤ 8 * u₀ * (1 + u₀) := by positivity
  have h8x : 9 ≤ 8 * u₀ * (1 + u₀) * (1 + x + x ^ 2 / 2) :=
    hpoly.trans (mul_le_mul hmono_u h1x h1r_nn h8u_nn)
  have hx_le := exp_neg_le_inv_one_add_sq_div_two hx_nn
  exact (mul_le_mul_of_nonneg_left hx_le (by norm_num)).trans
    ((div_le_iff₀ (by positivity)).mpr (by simpa [div_eq_mul_inv] using h8x))

private lemma esscher_prefactor_neg_lt {r u₀ x s ε : ℝ} (hr : 0.693 ≤ r)
    (hs_pos : 0 < s) (hs_le : s ≤ 1) (hε : ε ∈ Ioo 0 1) (hse : s < ε) (hu₀_nn : 0 ≤ u₀)
    (hu₀_sq : u₀ ^ 2 = (2 * r / 3) * (1 + ε) *
      (((1 - s) / (1 + s ^ 2)) ^ 2 + ((1 + s) / (1 + s ^ 2 + 2 * ε)) ^ 2))
    (hx_eq : x = 2 * r * ((1 + s) * (1 - s + ε)) / ((1 + s ^ 2) + (1 - s) * ε))
    (hx_nn : 0 ≤ x) :
    9 * Real.exp (-x) ≤ 8 * u₀ * (1 + u₀) := by
  set r₀ : ℝ := 0.693
  have hr₀ : 0 < r₀ := by norm_num [r₀]
  have hε0 : 0 < ε := hε.1
  have hε1 : ε < 1 := hε.2
  have h1ε_pos : 0 < 1 + ε := by linarith
  have h1m : 0 ≤ 1 - s := by linarith [hs_le]
  have hden1_pos : 0 < (1 + s ^ 2) + (1 - s) * ε := by nlinarith
  have hden2_pos : 0 < 1 + s ^ 2 + 2 * ε := by positivity
  have hden1_le : 1 + s ^ 2 ≤ 1 + ε := by nlinarith
  have hden2_le : 1 + s ^ 2 + 2 * ε ≤ (1 + ε) ^ 2 := by nlinarith
  have hcs_sum : 4 / ((1 + ε) ^ 2 * (1 + (1 + ε) ^ 2)) ≤
      ((1 - s) / (1 + s ^ 2)) ^ 2 + ((1 + s) / (1 + s ^ 2 + 2 * ε)) ^ 2 := by
    have hA : (1 - s) / (1 + ε) ≤ (1 - s) / (1 + s ^ 2) :=
      div_le_div_of_nonneg_left h1m (by positivity) hden1_le
    have hB : (1 + s) / (1 + ε) ^ 2 ≤ (1 + s) / (1 + s ^ 2 + 2 * ε) :=
      div_le_div_of_nonneg_left (by positivity) hden2_pos hden2_le
    have hid : (((1 - s) / (1 + ε)) ^ 2 + ((1 + s) / (1 + ε) ^ 2) ^ 2) * (1 ^ 2 + (1 + ε) ^ 2) -
        (2 / (1 + ε)) ^ 2 =
        ((1 - s) / (1 + ε) * (1 + ε) - (1 + s) / (1 + ε) ^ 2 * 1) ^ 2 := by
      field_simp [h1ε_pos.ne']; ring
    have hcs : (2 / (1 + ε)) ^ 2 ≤
        (((1 - s) / (1 + ε)) ^ 2 + ((1 + s) / (1 + ε) ^ 2) ^ 2) * (1 ^ 2 + (1 + ε) ^ 2) := by
      nlinarith [sq_nonneg ((1 - s) / (1 + ε) * (1 + ε) - (1 + s) / (1 + ε) ^ 2)]
    have hdiv : 4 / ((1 + ε) ^ 2 * (1 + (1 + ε) ^ 2)) ≤
        ((1 - s) / (1 + ε)) ^ 2 + ((1 + s) / (1 + ε) ^ 2) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hmul_eq : (((1 - s) / (1 + ε)) ^ 2 + ((1 + s) / (1 + ε) ^ 2) ^ 2) *
          ((1 + ε) ^ 2 * (1 + (1 + ε) ^ 2)) =
          (1 + ε) ^ 2 * ((((1 - s) / (1 + ε)) ^ 2 + ((1 + s) / (1 + ε) ^ 2) ^ 2) *
            (1 ^ 2 + (1 + ε) ^ 2)) := by ring
      have h4_eq : (4 : ℝ) = (1 + ε) ^ 2 * (2 / (1 + ε)) ^ 2 := by
        field_simp [h1ε_pos.ne']; ring
      rw [hmul_eq, h4_eq]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    exact hdiv.trans (add_le_add
      (pow_le_pow_left₀ (div_nonneg h1m h1ε_pos.le) hA 2)
      (pow_le_pow_left₀ (div_nonneg (by positivity) (sq_nonneg _)) hB 2))
  have h10 : ((1 + ε) * (1 + (1 + ε) ^ 2)) ≤ 10 := by nlinarith
  have hu₀_lo_sq : (0.429 : ℝ) ^ 2 ≤ u₀ ^ 2 := by
    have h1 : (0.429 : ℝ) ^ 2 ≤ 4 * r₀ / 15 := by norm_num [r₀]
    have h2 : 4 * r₀ / 15 ≤ (2 * r / 3) * (1 + ε) *
        (4 / ((1 + ε) ^ 2 * (1 + (1 + ε) ^ 2))) := by
      have heq : (2 * r / 3) * (1 + ε) * (4 / ((1 + ε) ^ 2 * (1 + (1 + ε) ^ 2))) =
          8 * r / (3 * ((1 + ε) * (1 + (1 + ε) ^ 2))) := by
        field_simp [h1ε_pos.ne']; ring
      rw [heq, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    exact h1.trans (h2.trans (by
      rw [hu₀_sq]; exact mul_le_mul_of_nonneg_left hcs_sum (by positivity)))
  have hu₀_lo : (0.429 : ℝ) ≤ u₀ := by nlinarith
  have hx_lo : r₀ ≤ x := by
    rw [hx_eq, le_div_iff₀ hden1_pos]
    have hnum : 1 ≤ (1 + s) * (1 - s + ε) := by nlinarith
    have hden : (1 + s ^ 2) + (1 - s) * ε ≤ 2 := by nlinarith
    nlinarith
  have h9 : 9 ≤ 8 * u₀ * (1 + u₀) * (1 + x + x ^ 2 / 2) := by
    have hux : 9 ≤ 8 * 0.429 * (1 + 0.429) * (1 + r₀ + r₀ ^ 2 / 2) := by norm_num [r₀]
    have h1 : 8 * 0.429 * (1 + 0.429) ≤ 8 * u₀ * (1 + u₀) := by nlinarith
    have hsq_le : r₀ ^ 2 ≤ x ^ 2 := by nlinarith [hr₀, hx_lo]
    have h2 : 1 + r₀ + r₀ ^ 2 / 2 ≤ 1 + x + x ^ 2 / 2 :=
      add_le_add (add_le_add_right hx_lo 1) (div_le_div_of_nonneg_right hsq_le (by norm_num))
    exact hux.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  have hx_le := exp_neg_le_inv_one_add_sq_div_two hx_nn
  exact (mul_le_mul_of_nonneg_left hx_le (by norm_num)).trans
    ((div_le_iff₀ (by positivity)).mpr (by simpa [div_eq_mul_inv] using h9))

private lemma esscher_prefactor_le_one_third {q : ℕ} {ρ ε : ℝ} (hρ : ρ ∈ Icc (-1) 1)
    (hε : ε ∈ Ioo 0 1) (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log 2 ≤ (q : ℝ)) :
    let l := ε / ((1 + ρ ^ 2) + (1 + ρ) * ε)
    let a := (1 + ρ) / (1 - l * (1 + ρ))
    let b := (1 - ρ) / (1 + l * (1 - ρ))
    let d := √((q : ℝ) / 6 * (a ^ 2 + b ^ 2))
    let u₀ := l * d
    let x := 2 * ((q : ℝ) * ε ^ 2 / (4 * (1 + ε))) * ((1 - ρ) * (1 + ρ + ε)) /
      ((1 + ρ ^ 2) + (1 + ρ) * ε)
    9 * Real.exp (-x) ≤ 8 * u₀ * (1 + u₀) := by
  intro l a b d u₀ x
  set r : ℝ := (q : ℝ) * ε ^ 2 / (4 * (1 + ε))
  have h1ε_pos : 0 < 1 + ε := by linarith [hε.1]
  have hr_ge : (0.693 : ℝ) ≤ r := by
    have hlog : (0.693 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
    have hqr : Real.log 2 ≤ r := by
      dsimp [r]
      rw [le_div_iff₀ (by positivity)]
      have heq : 4 * ((1 + ε) / ε ^ 2) * Real.log 2 =
          Real.log 2 * (4 * (1 + ε)) / ε ^ 2 := by ring
      rw [heq, div_le_iff₀ (sq_pos_of_pos hε.1)] at hq
      linarith
    exact hlog.trans hqr
  have hv_pos : 0 < 1 + ρ ^ 2 := by positivity
  have hden_pos : 0 < (1 + ρ ^ 2) + (1 + ρ) * ε := by nlinarith [hρ.1, hε.1]
  have hl_pos : 0 < l := div_pos hε.1 hden_pos
  have hf1 : 0 < 1 - l * (1 + ρ) := by
    rw [sub_pos]; dsimp [l]; rw [div_mul_eq_mul_div, div_lt_one hden_pos]; nlinarith
  have hf2 : 0 < 1 + l * (1 - ρ) := by
    have : 0 ≤ 1 - ρ := by linarith [hρ.2]
    positivity
  have h1_eq : 1 - l * (1 + ρ) = (1 + ρ ^ 2) / ((1 + ρ ^ 2) + (1 + ρ) * ε) := by
    rw [show l = ε / ((1 + ρ ^ 2) + (1 + ρ) * ε) from rfl, div_mul_eq_mul_div,
      one_sub_div hden_pos.ne']
    congr 1; ring
  have h2_eq : 1 + l * (1 - ρ) = (1 + ρ ^ 2 + 2 * ε) / ((1 + ρ ^ 2) + (1 + ρ) * ε) := by
    rw [show l = ε / ((1 + ρ ^ 2) + (1 + ρ) * ε) from rfl, div_mul_eq_mul_div,
      one_add_div hden_pos.ne']
    congr 1; ring
  have hla : l * a = ε * (1 + ρ) / (1 + ρ ^ 2) := by
    dsimp [l, a]; rw [h1_eq]
    have ha_eq : (1 + ρ) / ((1 + ρ ^ 2) / ((1 + ρ ^ 2) + (1 + ρ) * ε)) =
        ((1 + ρ) * ((1 + ρ ^ 2) + (1 + ρ) * ε)) / (1 + ρ ^ 2) := by
      rw [div_div_eq_mul_div]
    rw [ha_eq, div_mul_div_comm,
      show ε * ((1 + ρ) * ((1 + ρ ^ 2) + (1 + ρ) * ε)) =
        (ε * (1 + ρ)) * ((1 + ρ ^ 2) + (1 + ρ) * ε) by ring,
      mul_comm ((1 + ρ ^ 2) + (1 + ρ) * ε) (1 + ρ ^ 2),
      mul_div_mul_right _ _ hden_pos.ne']
  have hlb : l * b = ε * (1 - ρ) / (1 + ρ ^ 2 + 2 * ε) := by
    dsimp [l, b]; rw [h2_eq]
    have hb_eq : (1 - ρ) / ((1 + ρ ^ 2 + 2 * ε) / ((1 + ρ ^ 2) + (1 + ρ) * ε)) =
        ((1 - ρ) * ((1 + ρ ^ 2) + (1 + ρ) * ε)) / (1 + ρ ^ 2 + 2 * ε) := by
      rw [div_div_eq_mul_div]
    rw [hb_eq, div_mul_div_comm,
      show ε * ((1 - ρ) * ((1 + ρ ^ 2) + (1 + ρ) * ε)) =
        (ε * (1 - ρ)) * ((1 + ρ ^ 2) + (1 + ρ) * ε) by ring,
      mul_comm ((1 + ρ ^ 2) + (1 + ρ) * ε) (1 + ρ ^ 2 + 2 * ε),
      mul_div_mul_right _ _ hden_pos.ne']
  have hq_eq : (q : ℝ) = 4 * (1 + ε) / ε ^ 2 * r := by
    dsimp [r]; field_simp [hε.1.ne', h1ε_pos.ne']
  have hu₀_nn : 0 ≤ u₀ := mul_nonneg hl_pos.le (Real.sqrt_nonneg _)
  have hu₀_sq : u₀ ^ 2 = (2 * r / 3) * (1 + ε) *
      (((1 + ρ) / (1 + ρ ^ 2)) ^ 2 + ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2) := by
    calc u₀ ^ 2
        = l ^ 2 * ((q : ℝ) / 6 * (a ^ 2 + b ^ 2)) := by
            dsimp [u₀, d]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ = ((q : ℝ) / 6) * ((l * a) ^ 2 + (l * b) ^ 2) := by ring
      _ = (4 * (1 + ε) / ε ^ 2 * r / 6) *
            ((ε * (1 + ρ) / (1 + ρ ^ 2)) ^ 2 + (ε * (1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2) := by
            rw [hq_eq, hla, hlb]
      _ = (4 * (1 + ε) / ε ^ 2 * r / 6) *
            (ε ^ 2 * (((1 + ρ) / (1 + ρ ^ 2)) ^ 2 + ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2)) := by
            congr 1; ring
      _ = ((4 * (1 + ε) / ε ^ 2 * r / 6) * ε ^ 2) *
            (((1 + ρ) / (1 + ρ ^ 2)) ^ 2 + ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2) := by ring
      _ = (2 * r / 3) * (1 + ε) *
            (((1 + ρ) / (1 + ρ ^ 2)) ^ 2 + ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2) := by
            congr 1
            rw [show (4 * (1 + ε) / ε ^ 2 * r / 6) * ε ^ 2 =
                ((2 * r / 3) * (1 + ε)) * (ε ^ 2 / ε ^ 2) by ring,
              div_self (sq_pos_of_pos hε.1).ne', mul_one]
  have hx_nn : 0 ≤ x := by
    dsimp [x]; change 0 ≤ 2 * r * ((1 - ρ) * (1 + ρ + ε)) / ((1 + ρ ^ 2) + (1 + ρ) * ε)
    have h1m : 0 ≤ 1 - ρ := by linarith [hρ.2]
    have h1pe : 0 ≤ 1 + ρ + ε := by linarith [hρ.1, hε.1]
    positivity
  rcases le_or_gt 0 ρ with hρ0 | hρ_neg
  · have hrat1 : 1 ≤ (1 + ρ) / (1 + ρ ^ 2) := (one_le_div hv_pos).mpr (by nlinarith [hρ.2])
    have hu₀_ge_sq : (0.679 : ℝ) ^ 2 ≤ u₀ ^ 2 := by
      have h1 : (0.679 : ℝ) ^ 2 ≤ 2 * (0.693 : ℝ) / 3 := by norm_num
      have h3 : (1 : ℝ) ≤ ((1 + ρ) / (1 + ρ ^ 2)) ^ 2 +
          ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2 := by
        nlinarith [sq_nonneg ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε))]
      have h1ε_ge : (1 : ℝ) ≤ 1 + ε := by linarith [hε.1]
      have h4 : (2 * (0.693 : ℝ) / 3) * 1 * 1 ≤ (2 * r / 3) * (1 + ε) *
          (((1 + ρ) / (1 + ρ ^ 2)) ^ 2 + ((1 - ρ) / (1 + ρ ^ 2 + 2 * ε)) ^ 2) := by
        gcongr
      exact h1.trans ((by simpa using h4 : 2 * (0.693 : ℝ) / 3 ≤ _).trans_eq hu₀_sq.symm)
    have hu₀_ge : (0.679 : ℝ) ≤ u₀ := by nlinarith
    have h9 : (9 : ℝ) ≤ 8 * u₀ * (1 + u₀) := by nlinarith
    have hinv : Real.exp (-x) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    linarith
  · set s : ℝ := -ρ
    have hs_pos : 0 < s := neg_pos.mpr hρ_neg
    have hs_le : s ≤ 1 := by linarith [hρ.1]
    have h1m : 1 - ρ = 1 + s := by dsimp [s]; ring
    have h1p : 1 + ρ = 1 - s := by dsimp [s]; ring
    have hsqρ : ρ ^ 2 = s ^ 2 := by dsimp [s]; ring
    have hu₀_sq' : u₀ ^ 2 = (2 * r / 3) * (1 + ε) *
        (((1 - s) / (1 + s ^ 2)) ^ 2 + ((1 + s) / (1 + s ^ 2 + 2 * ε)) ^ 2) := by
      rw [hu₀_sq, h1m, h1p, hsqρ]
    have hx_eq : x = 2 * r * ((1 + s) * (1 - s + ε)) / ((1 + s ^ 2) + (1 - s) * ε) := by
      dsimp [x, r]; rw [h1m, h1p, hsqρ]
    rcases le_or_gt ε s with hse | hse
    · exact esscher_prefactor_neg_ge' hr_ge hs_le hε hse hu₀_nn hu₀_sq' hx_eq hx_nn
    · exact esscher_prefactor_neg_lt hr_ge hs_pos hs_le hε hse hu₀_nn hu₀_sq' hx_eq hx_nn

/-- **One-third Esscher–Bromwich upper tail bound**: for `ε ∈ (0, 1)`, `4 ((1+ε)/ε²) log 2 ≤ q`,
and nonzero `x, y : EuclideanSpace ℝ (Fin n)`, the normalized projected dot product upper tail
satisfies `P(⟪φ_Q x, φ_Q y⟫ / (‖x‖‖y‖) - ρ ≥ ε) ≤ (1 / 3) exp (-q ε² / (4(1+ε)))`. -/
theorem dotProduct_unit_upper_tail_le_one_third_exp {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log 2 ≤ (q : ℝ)) :
    let ρ := cosineSimilarity x y
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    (jlGaussianMatrixMeasure q n).real {Q | ε ≤ Y Q - ρ} ≤
      (1 / 3 : ℝ) * Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) := by
  intro ρ Y
  have hq6 : 6 ≤ q := six_le_of_dotProduct_log_two hε hq
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq0
  have hρ := cosineSimilarity_mem_Icc x y
  have hv_pos : 0 < 1 + ρ ^ 2 := by positivity
  set D_den : ℝ := (1 + ρ ^ 2) + (1 + ρ) * ε
  have hden_pos : 0 < D_den := by dsimp [D_den]; nlinarith [hρ.1, hε.1]
  set l : ℝ := ε / D_den
  have hl0 : 0 < l := div_pos hε.1 hden_pos
  have hl2 : l * (1 + ρ) < 1 := by
    dsimp [l]; rw [div_mul_eq_mul_div, div_lt_one hden_pos]; dsimp [D_den]; nlinarith
  have h1m : 0 ≤ 1 - ρ := by linarith [hρ.2]
  have hl1 : -1 < l * (1 - ρ) := by nlinarith [mul_nonneg hl0.le h1m]
  let Z : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
    ⟪unnormalizedProjLinearMap Q (unitVec x), unnormalizedProjLinearMap Q (unitVec y)⟫
  have hZ_eq : ∀ Q, ε ≤ Y Q - ρ ↔ (q : ℝ) * (ρ + ε) ≤ Z Q := fun Q ↦ by
    have hY : Y Q = Z Q / (q : ℝ) := by
      dsimp [Y, Z]; rw [unitVec_def, unitVec_def, map_smul, map_smul, inner_smul_left,
        inner_smul_right, conj_trivial, inner_unnormalizedProjLinearMap hq0]
      field_simp [hqR.ne', norm_ne_zero_iff.mpr hx, norm_ne_zero_iff.mpr hy]
    rw [hY, le_sub_iff_add_le, add_comm ρ ε, le_div_iff₀ hqR]; ring_nf
  rw [show {Q | ε ≤ Y Q - ρ} = {Q | (q : ℝ) * (ρ + ε) ≤ Z Q} from by
    ext Q; exact hZ_eq Q]
  have hweak := dotProduct_unit_weak_tail_le_esscher hq6 hx hy hl0 hl2 ((q : ℝ) * (ρ + ε))
  dsimp only [esscherTailBound] at hweak
  set a := (1 + ρ) / (1 - l * (1 + ρ))
  set b := (1 - ρ) / (1 + l * (1 - ρ))
  set d := √((q : ℝ) / 6 * (a ^ 2 + b ^ 2))
  set u₀ := l * d
  have hu₀_pos : 0 < u₀ := by
    have hc2 : 0 < a ^ 2 + b ^ 2 := by
      have hf1 : 0 < 1 - l * (1 + ρ) := sub_pos.mpr hl2
      have hf2 : 0 < 1 + l * (1 - ρ) := by positivity
      have hap : 0 ≤ a := div_nonneg (by linarith [hρ.1]) hf1.le
      have hbp : 0 ≤ b := div_nonneg h1m hf2.le
      have hab : 0 < a + b := by
        rcases le_or_gt ρ 0 with h | h
        · exact add_pos_of_nonneg_of_pos hap (div_pos (by linarith) hf2)
        · exact add_pos_of_pos_of_nonneg (div_pos (by linarith [hρ.1]) hf1) hbp
      nlinarith [sq_nonneg (a - b)]
    exact mul_pos hl0 (Real.sqrt_pos.mpr (mul_pos (by positivity) hc2))
  have hmgf_bound : Real.exp (-l * ((q : ℝ) * (ρ + ε))) *
      ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2) ≤
      Real.exp (-(q : ℝ) * ε ^ 2 / (2 * D_den)) := by
    have hlap := upperSideLaplace (q := q) hx hy hl0 hl2
    dsimp only at hlap
    have hmgf_eq : mgf (fun Q ↦ Z Q - (q : ℝ) * ρ) (jlGaussianMatrixMeasure q n) l =
        Real.exp (-l * ((q : ℝ) * ρ)) *
          ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2) := by
      rw [show (fun Q ↦ Z Q - (q : ℝ) * ρ) = fun Q ↦ Z Q + (-(q : ℝ) * ρ) from
          funext fun _ ↦ by ring,
        mgf_add_const, (mgf_dotprod (q := q) hx hy hl1 hl2).2]
      change ((1 - l * (1 + ρ)) * (1 - l * (ρ - 1))) ^ (-(q : ℝ) / 2) *
          Real.exp (l * (-(q : ℝ) * ρ)) = _
      rw [show 1 - l * (ρ - 1) = 1 + l * (1 - ρ) by ring, mul_comm _ (Real.exp _)]
      congr 2; ring
    have hmgf_pos : 0 < mgf (fun Q ↦ Z Q - (q : ℝ) * ρ) (jlGaussianMatrixMeasure q n) l := by
      rw [hmgf_eq]
      exact mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos
        (mul_pos (sub_pos.mpr hl2) (by positivity)) _)
    have hexp_lap := Real.exp_le_exp.mpr hlap
    rw [Real.exp_log hmgf_pos, hmgf_eq] at hexp_lap
    have hmul := mul_le_mul_of_nonneg_right hexp_lap (Real.exp_pos (-l * ((q : ℝ) * ε))).le
    rw [mul_comm (Real.exp (-l * ((q : ℝ) * ρ))), mul_assoc, ← Real.exp_add,
      ← Real.exp_add] at hmul
    have he1 : -l * ((q : ℝ) * ρ) + -l * ((q : ℝ) * ε) = -l * ((q : ℝ) * (ρ + ε)) := by ring
    have he2 : l ^ 2 * (q : ℝ) * (1 + ρ ^ 2) / (2 * (1 - l * (1 + ρ))) + -l * ((q : ℝ) * ε) =
        -(q : ℝ) * ε ^ 2 / (2 * D_den) := by
      have hf1 : 1 - l * (1 + ρ) = (1 + ρ ^ 2) / D_den := by
        rw [show l = ε / D_den from rfl, div_mul_eq_mul_div, one_sub_div hden_pos.ne']
        dsimp [D_den]; congr 1; ring
      rw [hf1]
      have hl_def : l = ε / D_den := rfl
      rw [hl_def]
      field_simp [hden_pos.ne', hv_pos.ne']; ring
    rw [he1, he2] at hmul
    rwa [mul_comm]
  set r : ℝ := (q : ℝ) * ε ^ 2 / (4 * (1 + ε))
  set x_sl : ℝ := 2 * r * ((1 - ρ) * (1 + ρ + ε)) / D_den
  have h1ε_pos : 0 < 1 + ε := by linarith [hε.1]
  have hsplit_exp : Real.exp (-(q : ℝ) * ε ^ 2 / (2 * D_den)) =
      Real.exp (-r) * Real.exp (-x_sl / 2) := by
    rw [← Real.exp_add]; congr 1
    dsimp [r, x_sl]
    field_simp [h1ε_pos.ne', hden_pos.ne']
    dsimp [D_den]; ring
  have hpref_div : Real.exp (-x_sl / 2) / √(8 * u₀ * (1 + u₀)) ≤ 1 / 3 := by
    have h9 := esscher_prefactor_le_one_third hρ hε hq
    dsimp only at h9
    have hsqrt_le : 3 * Real.exp (-x_sl / 2) ≤ √(8 * u₀ * (1 + u₀)) := by
      rw [← Real.sqrt_sq (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      simpa only [show ((2 : ℕ) : ℝ) * (-x_sl / 2) = -x_sl by norm_num; ring,
        show (3 : ℝ) ^ 2 = 9 by norm_num] using h9
    exact (div_le_div_iff₀ (Real.sqrt_pos.mpr (by positivity)) (by norm_num)).mpr (by linarith)
  calc (jlGaussianMatrixMeasure q n).real {Q | (q : ℝ) * (ρ + ε) ≤ Z Q}
      ≤ Real.exp (-l * ((q : ℝ) * (ρ + ε))) *
          ((1 - l * (1 + ρ)) * (1 + l * (1 - ρ))) ^ (-(q : ℝ) / 2) /
            √(8 * u₀ * (1 + u₀)) := hweak
    _ ≤ Real.exp (-(q : ℝ) * ε ^ 2 / (2 * D_den)) / √(8 * u₀ * (1 + u₀)) :=
        div_le_div_of_nonneg_right hmgf_bound (Real.sqrt_nonneg _)
    _ = Real.exp (-r) * (Real.exp (-x_sl / 2) / √(8 * u₀ * (1 + u₀))) := by
        rw [hsplit_exp, mul_div_assoc]
    _ ≤ Real.exp (-r) * (1 / 3) :=
        mul_le_mul_of_nonneg_left hpref_div (Real.exp_pos _).le
    _ = (1 / 3 : ℝ) * Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) := by
        dsimp [r]; ring_nf

/-- **One-third Esscher–Bromwich lower tail bound**. -/
theorem dotProduct_unit_lower_tail_le_one_third_exp {q n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hy : y ≠ 0) {ε : ℝ} (hε : ε ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log 2 ≤ (q : ℝ)) :
    let ρ := cosineSimilarity x y
    let Y : (Fin q → Fin n → ℝ) → ℝ := fun Q ↦
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖)
    (jlGaussianMatrixMeasure q n).real {Q | Y Q - ρ ≤ -ε} ≤
      (1 / 3 : ℝ) * Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε))) := by
  have hneg := dotProduct_unit_upper_tail_le_one_third_exp (q := q) (neg_ne_zero.mpr hx) hy hε hq
  dsimp only at hneg
  have hcos : cosineSimilarity (-x) y = -cosineSimilarity x y := by
    simp [cosineSimilarity_def, neg_div]
  have hset : {Q : Fin q → Fin n → ℝ |
      ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ / (‖x‖ * ‖y‖) -
        cosineSimilarity x y ≤ -ε} =
      {Q | ε ≤ ⟪gaussianProjectionLinearMap Q (-x), gaussianProjectionLinearMap Q y⟫ /
        (‖-x‖ * ‖y‖) - cosineSimilarity (-x) y} := by
    ext Q; simp only [mem_ofPred_eq, map_neg, inner_neg_left, norm_neg, hcos, neg_div]
    constructor <;> intro h <;> linarith
  simpa only [hset] using hneg

private lemma meas_gauss_inner' (q n : ℕ) (x y : EuclideanSpace ℝ (Fin n)) : Measurable fun Q :
    Fin q → Fin n → ℝ ↦ ⟪gaussianProjectionLinearMap Q x, gaussianProjectionLinearMap Q y⟫ :=
  continuous_inner.measurable.comp ((measurable_gaussianProjectionLinearMap x).prodMk
    (measurable_gaussianProjectionLinearMap y))

/-- **All-pairs Johnson–Lindenstrauss theorem for normalized dot products**: for `2 ≤ k`,
`ε, δ ∈ (0, 1)`, nonzero `p : Fin k → EuclideanSpace ℝ (Fin n)`, and
`q ≥ 4 * ((1 + ε) / ε ^ 2) * log (k * (k - 1) / δ)`, all pairs `i, j : Fin k` (including
diagonal `i = j`) are simultaneously preserved within `ε` with probability at least `1 - δ`. -/
theorem jlTheoremDotProd_all_pairs {k n q : ℕ} (hk : 2 ≤ k)
    (p : Fin k → EuclideanSpace ℝ (Fin n)) (hp : ∀ i, p i ≠ 0) {ε δ : ℝ}
    (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log ((k : ℝ) * ((k : ℝ) - 1) / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real {Q | ∀ i j : Fin k,
      |⟪gaussianProjectionLinearMap Q (p j), gaussianProjectionLinearMap Q (p i)⟫ /
        (‖p j‖ * ‖p i‖) - ⟪p j, p i⟫ / (‖p j‖ * ‖p i‖)| < ε} := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2 : Real.log 2 ≤ Real.log ((k : ℝ) * ((k : ℝ) - 1) / δ) :=
    Real.log_le_log (by norm_num) ((le_div_iff₀ hδ.1).mpr (by nlinarith [hδ.1, hδ.2]))
  have hq_log2 : 4 * ((1 + ε) / ε ^ 2) * Real.log 2 ≤ (q : ℝ) :=
    (mul_le_mul_of_nonneg_left hlog2 (by have := hε.1; positivity)).trans hq
  let Y (ij : Fin k × Fin k) (Q : Fin q → Fin n → ℝ) : ℝ := ⟪gaussianProjectionLinearMap Q
    (p ij.2), gaussianProjectionLinearMap Q (p ij.1)⟫ / (‖p ij.2‖ * ‖p ij.1‖)
  let pairs := Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 ≤ ij.2
  let B (ij : Fin k × Fin k) := {Q | ε ≤ |Y ij Q - cosineSimilarity (p ij.2) (p ij.1)|}
  let bad : Set (Fin q → Fin n → ℝ) := ⋃ ij ∈ pairs, B ij
  have hbm : MeasurableSet bad := Finset.measurableSet_biUnion pairs fun ij _ ↦ (continuous_abs
    |>.measurable.comp (((meas_gauss_inner' q n (p ij.2) (p ij.1)).div_const _).sub_const _))
    measurableSet_Ici
  have hcomp : badᶜ = {Q | ∀ i j : Fin k, |Y (i, j) Q - ⟪p j, p i⟫ /
      (‖p j‖ * ‖p i‖)| < ε} := by
    ext Q; simp only [bad, B, pairs, mem_compl_iff, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_ofPred_eq, not_exists, cosineSimilarity_def]
    refine ⟨fun h i j ↦ ?_, fun h ij _ ↦ not_le.mpr (h ij.1 ij.2)⟩
    rcases le_total i j with hij | hji
    · exact not_le.mp (h (i, j) hij)
    · have hji' := not_le.mp (h (j, i) hji)
      simpa only [Y, real_inner_comm (p i) (p j),
        real_inner_comm (gaussianProjectionLinearMap Q (p i)) (gaussianProjectionLinearMap Q (p j)),
        mul_comm ‖p i‖ ‖p j‖] using hji'
  let C := Real.exp (-(q : ℝ) * ε ^ 2 / (4 * (1 + ε)))
  let D := (k : ℝ) * ((k : ℝ) - 1)
  have hpl ij : (jlGaussianMatrixMeasure q n).real (B ij) ≤ (2 / 3 : ℝ) * C := by
    have hu := dotProduct_unit_upper_tail_le_one_third_exp (q := q) (hp ij.2) (hp ij.1) hε hq_log2
    have hl := dotProduct_unit_lower_tail_le_one_third_exp (q := q) (hp ij.2) (hp ij.1) hε hq_log2
    have hsub : B ij ⊆ {Q | ε ≤ Y ij Q - cosineSimilarity (p ij.2) (p ij.1)} ∪
        {Q | Y ij Q - cosineSimilarity (p ij.2) (p ij.1) ≤ -ε} := fun Q hQ ↦ by
      simp only [B, mem_ofPred_eq, mem_union] at hQ ⊢
      exact (le_abs.mp hQ).elim Or.inl fun h ↦ Or.inr (le_neg_of_le_neg h)
    exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by
      dsimp [Y, C] at hu hl ⊢; linarith))
  have hcard : 2 * pairs.card ≤ k * (k + 1) := by
    let strictly := Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 < ij.2
    let diag := Finset.univ.filter fun ij : Fin k × Fin k ↦ ij.1 = ij.2
    have hp_sub : pairs = strictly ∪ diag := by
      ext ij
      simp only [pairs, strictly, diag, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact le_iff_lt_or_eq
    have hs_card : 2 * strictly.card ≤ k * (k - 1) := by
      have hu := Finset.card_le_card (Finset.union_subset (fun _ h ↦ by simpa using
        (Finset.mem_filter.mp h).2.ne) (Finset.image_subset_iff.mpr fun _ h ↦ by simpa using
        (Finset.mem_filter.mp h).2.ne') : strictly ∪ strictly.image Prod.swap ⊆
          Finset.univ.offDiag)
      rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ ha hb ↦ by
          obtain ⟨_, hcd, rfl⟩ := Finset.mem_image.mp hb
          exact lt_asymm (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hcd).2),
        Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card,
        Finset.card_univ, Fintype.card_fin, ← Nat.mul_sub_one] at hu
      omega
    have hd_card : diag.card ≤ k := by
      have hbij : diag.card = (Finset.univ : Finset (Fin k)).card := by
        refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _)
          (fun p₁ hp₁ p₂ hp₂ h ↦ by
            simp only [diag, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂)))
          (fun i _ ↦ ⟨(i, i), by simp [diag], rfl⟩)
      simpa [Fintype.card_fin] using hbij.le
    have hk1 : k - 1 + 1 = k := by omega
    calc 2 * pairs.card ≤ 2 * (strictly.card + diag.card) :=
          Nat.mul_le_mul_left 2 (hp_sub ▸ Finset.card_union_le strictly diag)
      _ = 2 * strictly.card + 2 * diag.card := by ring
      _ ≤ k * (k - 1) + 2 * k := by omega
      _ = k * (k - 1 + 1) + k := by rw [mul_add, mul_one]; ring
      _ = k * k + k := by rw [hk1]
      _ = k * (k + 1) := by ring
  have hkk_pos : 0 < D := by dsimp [D]; nlinarith
  have hexp_le : C ≤ δ / D := by
    dsimp [C, D]; rw [← Real.exp_log (div_pos hδ.1 hkk_pos), Real.exp_le_exp, neg_mul, neg_div,
      neg_le, ← Real.log_inv, inv_div]
    refine ((le_div_iff₀' (by have := hε.1; positivity : 0 < 4 * ((1 + ε) / ε ^ 2))).mpr
      hq).trans_eq ?_
    field_simp [hε.1.ne', (by linarith [hε.1] : 0 < 1 + ε).ne']
  have hk3 : ((2 / 3 : ℝ) * (pairs.card : ℝ)) ≤ D := by
    have hnat : ((2 * pairs.card : ℕ) : ℝ) ≤ ((k * (k + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hcard
    push_cast at hnat
    have h1 : (k : ℝ) * ((k : ℝ) + 1) ≤ 3 * ((k : ℝ) * ((k : ℝ) - 1)) := by nlinarith
    dsimp [D]; linarith
  have hbad : (jlGaussianMatrixMeasure q n).real bad ≤ δ :=
    ((measureReal_biUnion_finset_le pairs B).trans (Finset.sum_le_sum fun ij _ ↦ hpl ij)).trans
      (by rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm (pairs.card : ℝ) (2 / 3 : ℝ)]
          exact (mul_le_mul hk3 hexp_le (by dsimp [C]; positivity) hkk_pos.le).trans_eq
            (mul_div_cancel₀ δ hkk_pos.ne'))
  rw [← hcomp, probReal_compl_eq_one_sub hbm]; linarith

/-- **All-pairs unnormalized Johnson–Lindenstrauss dot-product guarantee**. -/
theorem propo_dotProduct_jl_all_pairs {k n q : ℕ} (hk : 2 ≤ k)
    (p : Fin k → EuclideanSpace ℝ (Fin n)) (hp : ∀ i, p i ≠ 0) {ε δ : ℝ}
    (hε : ε ∈ Ioo 0 1) (hδ : δ ∈ Ioo 0 1)
    (hq : 4 * ((1 + ε) / ε ^ 2) * Real.log ((k : ℝ) * ((k : ℝ) - 1) / δ) ≤ (q : ℝ)) :
    1 - δ ≤ (jlGaussianMatrixMeasure q n).real {Q | ∀ i j : Fin k,
      |⟪gaussianProjectionLinearMap Q (p j), gaussianProjectionLinearMap Q (p i)⟫ -
        ⟪p j, p i⟫| < ε * ‖p j‖ * ‖p i‖} := by
  convert jlTheoremDotProd_all_pairs hk p hp hε hδ hq using 2
  ext; simp only [Set.mem_ofPred_eq]
  refine forall₂_congr fun i j ↦ ?_
  have hn : 0 < ‖p j‖ * ‖p i‖ := mul_pos (norm_pos_iff.mpr (hp j)) (norm_pos_iff.mpr (hp i))
  rw [← sub_div, abs_div, abs_of_pos hn, div_lt_iff₀ hn, mul_assoc]

end OneThirdTailAndAllPairsJL

end Papers.arxiv_2404_10148
