module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.FourierCharAndUniformExamples
public import Papers.arxiv_2407_00240.FourierExamples
public import Papers.arxiv_2407_00240.FourierIdIndicatorExample
public import Papers.arxiv_2407_00240.FourierTransform
public import Papers.arxiv_2407_00240.IntegralFormulas
public import Papers.arxiv_2407_00240.SeriesAndLaplace
public import Papers.arxiv_2407_00240.SmoothMoments
public import Papers.arxiv_2407_00240.SmoothSeries

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Section 6: Glossary of Properties and Table of Common Transform Functions

This module formalizes Section 6 (`\ref{sec:gloss}`) of *Exact mean and covariance formulas after
diagonal transformations of a multivariate normal*:

1. **Glossary Items 1–8** (lines 788–809): integral formulas for `ν_i`, `τ_{ij}` (`i ≠ j`),
   `τ_{ii}` (`i = j`), bilinearity (`τ_{ij}(f_i + g_i, f_j)`, `τ_{ij}(f_i, f_j + g_j)`,
   `τ_{ij}(c_i f_i, c_j f_j)`), odd/even parity splitting, and the Fourier representation.
2. **Table `\ref{tab:t}` Rows 1–14** (lines 824–841): closed-form covariance formulas for
   `sin x`, `cos x`, `sin(a x)`, `cos(a x)`, `sinh(a x)`, `cosh(a x)`, `e^x`, `e^{a x}`,
   `x^{2n} / (2n)!`, `x^{2n+1} / (2n+1)!`, `(2π a)^{-1/2} e^{-x^2 / (2a)}`, `χ_{[-1,1]}`,
   `x · χ_{[-1,1]}`, and `Φ(x)`.

## Formalization Notes

* Table 1 Row 11 (line 834): `paper.tex` prints `(2π a)^{-1} e^{-x^2/(2a)}` (missing square root
  from Eq. `\ref{ex:gauss}`) and retains `b` in `τ_{ij}`; for `f_i = f_j = (2π a)^{-1/2}`
  `e^{-x^2/(2a)}`, `τ_{ij} = (2π)^{-1} (((a + σ_{ii})(a + σ_{jj}) - σ_{ij}^2)^{-1/2} -`
  `((a + σ_{ii})(a + σ_{jj}))^{-1/2})`.
* Table 1 Row 13 (lines 837–838): `paper.tex` reproduces the unshifted `H_{2k-2}(1/√2)` formula
  from Eq. (17); the corrected series is formalized in `table1_row13_id_mul_indicator_Icc`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Polynomial Real
open scoped BigOperators InnerProductSpace NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Section 6 Glossary Items 1–8 (lines 788–809) -/

/-- **Section 6 Glossary Item 1** (line 789): marginal transformed mean
`ν_i = (√(2π σ_{ii}))⁻¹ ∫_{-∞}^∞ f_i(y) e^{-y^2 / (2 σ_{ii})} dy` for `σ_{ii} > 0`. -/
theorem glossary_item1_mean {v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    transformedMean v f =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * ∫ y : ℝ, f y * Real.exp (-(y ^ 2) / (2 * v)) :=
  transformedMean_eq_integral_gaussian hv f

/-- **Section 6 Glossary Item 2** (lines 790–792): off-diagonal transformed covariance
`τ_{ij} = c ∫∫ f_i(x) f_j(y) e^{-σ_{jj} x^2/(2d)} e^{σ_{ij} x y/d} e^{-σ_{ii} y^2/(2d)} dx dy -`
`ν_i ν_j` with `d = σ_{ii} σ_{jj} - σ_{ij}^2 > 0` and `c = (d^{1/2} 2π)⁻¹`. -/
theorem glossary_item2_cov_offdiag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {fi fj : ℝ → ℝ} (hfi : HasGaussianIntegrability fi) (hfj : HasGaussianIntegrability fj) :
    transformedCovPair S i j fi fj =
      (Real.sqrt (S i i * S j j - S i j ^ 2) * (2 * Real.pi))⁻¹ *
        (∫ x : ℝ, ∫ y : ℝ, fi x * fj y *
          Real.exp (-(S j j * x ^ 2) / (2 * (S i i * S j j - S i j ^ 2))) *
          Real.exp ((S i j * x * y) / (S i i * S j j - S i j ^ 2)) *
          Real.exp (-(S i i * y ^ 2) / (2 * (S i i * S j j - S i j ^ 2)))) -
        transformedMean (S i i) fi * transformedMean (S j j) fj :=
  transformedCovPair_eq_iterated_integral hS hdet hfi hfj

/-- **Section 6 Glossary Item 3** (line 793): diagonal transformed variance
`τ_{ii} = (√(2π σ_{ii}))⁻¹ ∫_{-∞}^∞ f_i(x)^2 e^{-x^2 / (2 σ_{ii})} dx - ν_i^2` for `σ_{ii} > 0`. -/
theorem glossary_item3_cov_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) (hi : 0 < S i i)
    {f : ℝ → ℝ} (hf : HasGaussianIntegrability f)
    (hf2 : Integrable (fun x : ℝ ↦ f x ^ 2) (gaussianReal 0 (S i i).toNNReal)) :
    transformedCovPair S i i f f =
      (Real.sqrt (2 * Real.pi * S i i))⁻¹ *
        (∫ x : ℝ, f x ^ 2 * Real.exp (-(x ^ 2) / (2 * S i i))) -
        transformedMean (S i i) f ^ 2 :=
  transformedCovPair_self_eq_integral hS i hi hf hf2

/-- **Section 6 Glossary Item 4** (line 801): left additivity
`τ_{ij}(f_i + g_i, f_j) = τ_{ij}(f_i, f_j) + τ_{ij}(g_i, f_j)`. -/
theorem glossary_item4_add_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    (hi : 0 < S i i) (hj : 0 < S j j)
    {fi gi fj : ℝ → ℝ}
    (hfi : HasGaussianIntegrability fi) (hgi : HasGaussianIntegrability gi)
    (hfj : HasGaussianIntegrability fj)
    (hmul_f : Integrable (fun x : EuclideanSpace ℝ ι ↦ fi (x i) * fj (x j))
      (multivariateGaussian 0 S))
    (hmul_g : Integrable (fun x : EuclideanSpace ℝ ι ↦ gi (x i) * fj (x j))
      (multivariateGaussian 0 S)) :
    transformedCovPair S i j (fi + gi) fj =
      transformedCovPair S i j fi fj + transformedCovPair S i j gi fj :=
  transformedCovPair_add_left_of_integrable S i j
    (integrable_eval_comp_multivariateGaussian hS i hi hfi)
    (integrable_eval_comp_multivariateGaussian hS i hi hgi)
    (integrable_eval_comp_multivariateGaussian hS j hj hfj)
    hmul_f hmul_g

/-- **Section 6 Glossary Item 5** (line 802): right additivity
`τ_{ij}(f_i, f_j + g_j) = τ_{ij}(f_i, f_j) + τ_{ij}(f_i, g_j)`. -/
theorem glossary_item5_add_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    (hi : 0 < S i i) (hj : 0 < S j j)
    {fi fj gj : ℝ → ℝ}
    (hfi : HasGaussianIntegrability fi) (hfj : HasGaussianIntegrability fj)
    (hgj : HasGaussianIntegrability gj)
    (hmul_f : Integrable (fun x : EuclideanSpace ℝ ι ↦ fi (x i) * fj (x j))
      (multivariateGaussian 0 S))
    (hmul_g : Integrable (fun x : EuclideanSpace ℝ ι ↦ fi (x i) * gj (x j))
      (multivariateGaussian 0 S)) :
    transformedCovPair S i j fi (fj + gj) =
      transformedCovPair S i j fi fj + transformedCovPair S i j fi gj :=
  transformedCovPair_add_right_of_integrable S i j
    (integrable_eval_comp_multivariateGaussian hS i hi hfi)
    (integrable_eval_comp_multivariateGaussian hS j hj hfj)
    (integrable_eval_comp_multivariateGaussian hS j hj hgj)
    hmul_f hmul_g

/-- **Section 6 Glossary Item 6** (line 803): scalar bilinearity
`τ_{ij}(c_i f_i, c_j f_j) = c_i c_j τ_{ij}(f_i, f_j)`. -/
theorem glossary_item6_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (i j : ι) (ci cj : ℝ) (fi fj : ℝ → ℝ) :
    transformedCovPair S i j (fun x ↦ ci * fi x) (fun x ↦ cj * fj x) =
      ci * cj * transformedCovPair S i j fi fj :=
  transformedCovPair_smul S i j ci cj fi fj

/-- **Section 6 Glossary Item 7** (lines 804–805): odd/even parity decomposition
`τ_{ij}(f_i, f_j) = τ_{ij}(f_{io}, f_{jo}) + τ_{ij}(f_{ie}, f_{je})`. -/
theorem glossary_item7_odd_even_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {fi fj : ℝ → ℝ} (hfi : HasGaussianIntegrability fi) (hfj : HasGaussianIntegrability fj) :
    transformedCovPair S i j fi fj =
      transformedCovPair S i j (oddPart fi) (oddPart fj) +
        transformedCovPair S i j (evenPart fi) (evenPart fj) :=
  transformedCovPair_oddPart_add_evenPart hS hdet hfi hfj

/-- **Section 6 Glossary Item 8** (lines 806–808): `L²(ℝ)` Fourier transform covariance
representation `τ_{ij} = (4π^2)⁻¹ ∫∫ g_i(y) g_j(z) (e^{-y z σ_{ij}} - 1)`
`· e^{(-y^2 σ_{ii} - z^2 σ_{jj})/2} dy dz` under `0 < S i i * S j j - S i j ^ 2` (with zero `L¹`
assumption on `g₁, g₂` or `f₁, f₂`). -/
theorem glossary_item8_fourier {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hdet : 0 < S i i * S j j - S i j ^ 2)
    {f₁ f₂ : ℝ → ℝ} {g₁ g₂ : ℝ → ℂ}
    (hf₁ : MemLp (fun x : ℝ ↦ (f₁ x : ℂ)) 2 volume)
    (hf₂ : MemLp (fun x : ℝ ↦ (f₂ x : ℂ)) 2 volume)
    (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (hfg₁ : angularFourierL2 (hg₁.toLp g₁) = hf₁.toLp (fun x : ℝ ↦ (f₁ x : ℂ)))
    (hfg₂ : angularFourierL2 (hg₂.toLp g₂) = hf₂.toLp (fun x : ℝ ↦ (f₂ x : ℂ))) :
    ((transformedCovPair S i j f₁ f₂ : ℝ) : ℂ) =
      (4 * (Real.pi : ℂ) ^ 2)⁻¹ *
        ∫ p : ℝ × ℝ, g₁ p.1 * g₂ p.2 *
          (Complex.exp (-((p.1 : ℂ) * (p.2 : ℂ) * (S i j : ℂ))) - 1) *
          Complex.exp (-(((p.1 : ℂ) ^ 2 * (S i i : ℂ) + (p.2 : ℂ) ^ 2 * (S j j : ℂ)) / 2)) :=
  transformedCovPair_eq_fourier_integral hS hdet hf₁ hf₂ hg₁ hg₂ hfg₁ hfg₂

/-! ### 2. Table `\ref{tab:t}` Rows 1–14 (lines 824–841) -/

/-- Exponential kernel covariance helper for `x ↦ exp (a * x)` and `x ↦ exp (b * x)` under
`multivariateGaussian 0 S`. -/
theorem transformedCovPair_exp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a b : ℝ) :
    transformedCovPair S i j (fun x ↦ Real.exp (a * x)) (fun x ↦ Real.exp (b * x)) =
      Real.exp ((a ^ 2 * S i i + b ^ 2 * S j j) / 2) * (Real.exp (a * b * S i j) - 1) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmgf_coord : ∀ (k : ι) (c : ℝ),
      Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (c * |x k|)) μ := by
    intro k c
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS (i := k)
    have h0 : (0 : EuclideanSpace ℝ ι) k = 0 := rfl
    rw [h0] at hmp
    have h1 := integrable_exp_mul_abs
      (integrable_exp_mul_gaussianReal (μ := 0) (v := (S k k).toNNReal) c)
      (integrable_exp_mul_gaussianReal (μ := 0) (v := (S k k).toNNReal) (-c))
    exact hmp.integrable_comp_of_integrable h1
  have hmgf_lin : ∀ (t₁ t₂ : ℝ),
      ∫ x : EuclideanSpace ℝ ι, Real.exp (t₁ * x i + t₂ * x j) ∂μ =
        Real.exp ((t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j) / 2) := by
    intro t₁ t₂
    let θ : EuclideanSpace ℝ ι :=
      t₁ • EuclideanSpace.single i 1 + t₂ • EuclideanSpace.single j 1
    have hθ_inner : ∀ x : EuclideanSpace ℝ ι, inner ℝ θ x = t₁ * x i + t₂ * x j := fun x ↦ by
      simp only [θ, inner_add_left, inner_smul_left, RCLike.conj_to_real,
        EuclideanSpace.inner_single_left, one_mul]
    have hsymm : S j i = S i j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian i) j
    have hquad : inner ℝ θ (S.toEuclideanLin θ) =
        t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j := by
      have hvec : ∀ k : ι,
          (S.toEuclideanLin θ) k = t₁ * S k i + t₂ * S k j := fun k ↦ by
        simp only [θ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_add, mul_ite, mul_one, mul_zero,
          Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      rw [hθ_inner, hvec i, hvec j, hsymm]; ring
    have hm := TauCeti.Probability.mgf_inner_multivariateGaussian
      (0 : EuclideanSpace ℝ ι) θ hS 1
    rw [mgf] at hm
    simp only [inner_zero_right, mul_zero, one_pow, one_div, zero_add, hquad] at hm
    have hmul2 : (2 : ℝ)⁻¹ * (t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j) =
        (t₁ ^ 2 * S i i + 2 * t₁ * t₂ * S i j + t₂ ^ 2 * S j j) / 2 := by ring
    rw [hmul2] at hm
    convert hm using 2
    ext x
    rw [one_mul, hθ_inner x]
  have hint_a : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (a * x i)) μ :=
    (hmgf_coord i |a|).mono' (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by
        calc a * x i ≤ |a * x i| := le_abs_self _
          _ = |a| * |x i| := abs_mul a (x i)))
  have hint_b : Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (b * x j)) μ :=
    (hmgf_coord j |b|).mono' (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by
        calc b * x j ≤ |b * x j| := le_abs_self _
          _ = |b| * |x j| := abs_mul b (x j)))
  have hint_ab : Integrable (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (a * x i) * Real.exp (b * x j)) μ := by
    have hdom : Integrable (fun x : EuclideanSpace ℝ ι ↦
        (Real.exp ((2 * |a|) * |x i|) + Real.exp ((2 * |b|) * |x j|)) / 2) μ :=
      ((hmgf_coord i (2 * |a|)).add (hmgf_coord j (2 * |b|))).div_const 2
    refine hdom.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
    have hsq : 0 ≤ (Real.exp (|a| * |x i|) - Real.exp (|b| * |x j|)) ^ 2 := sq_nonneg _
    have he1 : Real.exp (|a| * |x i|) ^ 2 = Real.exp ((2 * |a|) * |x i|) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have he2 : Real.exp (|b| * |x j|) ^ 2 = Real.exp ((2 * |b|) * |x j|) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have ha_le : Real.exp (a * x i) ≤ Real.exp (|a| * |x i|) := Real.exp_le_exp.mpr (by
      calc a * x i ≤ |a * x i| := le_abs_self _
        _ = |a| * |x i| := abs_mul a (x i))
    have hb_le : Real.exp (b * x j) ≤ Real.exp (|b| * |x j|) := Real.exp_le_exp.mpr (by
      calc b * x j ≤ |b * x j| := le_abs_self _
        _ = |b| * |x j| := abs_mul b (x j))
    calc Real.exp (a * x i) * Real.exp (b * x j)
        ≤ Real.exp (|a| * |x i|) * Real.exp (|b| * |x j|) :=
          mul_le_mul ha_le hb_le (Real.exp_pos _).le (Real.exp_pos _).le
      _ ≤ (Real.exp ((2 * |a|) * |x i|) + Real.exp ((2 * |b|) * |x j|)) / 2 := by linarith
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hint_a hint_b hint_ab]
  have h1 : (∫ x : EuclideanSpace ℝ ι, Real.exp (a * x i) * Real.exp (b * x j) ∂μ) =
      Real.exp ((a ^ 2 * S i i + 2 * a * b * S i j + b ^ 2 * S j j) / 2) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ Real.exp (a * x i) * Real.exp (b * x j)) =
        fun x ↦ Real.exp (a * x i + b * x j) := by
      ext x; rw [← Real.exp_add]
    rw [heq, hmgf_lin a b]
  have h2 : (∫ x : EuclideanSpace ℝ ι, Real.exp (a * x i) ∂μ) =
      Real.exp (a ^ 2 * S i i / 2) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ Real.exp (a * x i)) =
        fun x ↦ Real.exp (a * x i + 0 * x j) := by ext x; simp
    rw [heq, hmgf_lin a 0]; congr 1; ring
  have h3 : (∫ x : EuclideanSpace ℝ ι, Real.exp (b * x j) ∂μ) =
      Real.exp (b ^ 2 * S j j / 2) := by
    have heq : (fun x : EuclideanSpace ℝ ι ↦ Real.exp (b * x j)) =
        fun x ↦ Real.exp (0 * x i + b * x j) := by ext x; simp
    rw [heq, hmgf_lin 0 b]; congr 1; ring
  rw [h1, h2, h3, ← Real.exp_add]
  have hexp1 : (a ^ 2 * S i i + 2 * a * b * S i j + b ^ 2 * S j j) / 2 =
      (a ^ 2 * S i i + b ^ 2 * S j j) / 2 + a * b * S i j := by ring
  have hexp2 : a ^ 2 * S i i / 2 + b ^ 2 * S j j / 2 =
      (a ^ 2 * S i i + b ^ 2 * S j j) / 2 := by ring
  rw [hexp1, hexp2, Real.exp_add]
  ring

/-- **Table 1 Row 7** (line 830): `f_i(x) = e^x`,
`τ_{ij} = e^{(σ_{ii} + σ_{jj})/2} (e^{σ_{ij}} - 1)`. -/
theorem table1_row7_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j Real.exp Real.exp =
      Real.exp ((S i i + S j j) / 2) * (Real.exp (S i j) - 1) := by
  have h := transformedCovPair_exp_mul hS i j 1 1
  simpa using h

/-- **Table 1 Row 8** (line 831): `f_i(x) = e^{a x}`,
`τ_{ij} = e^{a^2 (σ_{ii} + σ_{jj})/2} (e^{a^2 σ_{ij}} - 1)`. -/
theorem table1_row8_exp_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a : ℝ) :
    transformedCovPair S i j (fun x ↦ Real.exp (a * x)) (fun x ↦ Real.exp (a * x)) =
      Real.exp (a ^ 2 * (S i i + S j j) / 2) * (Real.exp (a ^ 2 * S i j) - 1) := by
  have h := transformedCovPair_exp_mul hS i j a a
  convert h using 3 <;> ring_nf

private lemma integrable_exp_mul_eval_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (k : ι) (a : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (a * x k)) (multivariateGaussian 0 S) := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ ι)) hS (i := k)
  have h0 : (0 : EuclideanSpace ℝ ι) k = 0 := rfl
  rw [h0] at hmp
  exact hmp.integrable_comp_of_integrable
    (integrable_exp_mul_gaussianReal (μ := 0) (v := (S k k).toNNReal) a)

private lemma integrable_exp_mul_prod_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a b : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.exp (a * x i) * Real.exp (b * x j))
      (multivariateGaussian 0 S) := by
  have h1 := integrable_exp_mul_eval_multivariateGaussian hS i (2 * a)
  have h2 := integrable_exp_mul_eval_multivariateGaussian hS j (2 * b)
  refine ((h1.add h2).div_const 2).mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  have hsq : 0 ≤ (Real.exp (a * x i) - Real.exp (b * x j)) ^ 2 := sq_nonneg _
  have he1 : Real.exp (a * x i) ^ 2 = Real.exp (2 * a * x i) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have he2 : Real.exp (b * x j) ^ 2 = Real.exp (2 * b * x j) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  linarith

/-- **Table 1 Row 5** (line 828): `f_i(x) = sinh(a x)`,
`τ_{ij} = e^{a^2 (σ_{ii} + σ_{jj})/2} sinh(a^2 σ_{ij})`. -/
theorem table1_row5_sinh_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a : ℝ) :
    transformedCovPair S i j (fun x ↦ Real.sinh (a * x)) (fun x ↦ Real.sinh (a * x)) =
      Real.exp (a ^ 2 * (S i i + S j j) / 2) * Real.sinh (a ^ 2 * S i j) := by
  let ep : ℝ → ℝ := fun x ↦ Real.exp (a * x)
  let em : ℝ → ℝ := fun x ↦ Real.exp (-a * x)
  have hsinh : (fun x : ℝ ↦ Real.sinh (a * x)) =
      fun x ↦ (1 / 2 : ℝ) * (ep + (-em)) x := by
    ext x
    simp only [ep, em, Pi.add_apply, Pi.neg_apply, Real.sinh_eq]
    rw [show -(a * x) = -a * x by ring]
    ring
  rw [hsinh, transformedCovPair_smul]
  have hip : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i)) (multivariateGaussian 0 S) :=
    integrable_exp_mul_eval_multivariateGaussian hS i a
  have him : Integrable (fun x : EuclideanSpace ℝ ι ↦ (-em) (x i)) (multivariateGaussian 0 S) :=
    (integrable_exp_mul_eval_multivariateGaussian hS i (-a)).neg
  have hjp : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x j)) (multivariateGaussian 0 S) :=
    integrable_exp_mul_eval_multivariateGaussian hS j a
  have hjm : Integrable (fun x : EuclideanSpace ℝ ι ↦ (-em) (x j)) (multivariateGaussian 0 S) :=
    (integrable_exp_mul_eval_multivariateGaussian hS j (-a)).neg
  have hpp : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i) * ep (x j))
      (multivariateGaussian 0 S) := integrable_exp_mul_prod_multivariateGaussian hS i j a a
  have hpm : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i) * (-em) (x j))
      (multivariateGaussian 0 S) :=
    (integrable_exp_mul_prod_multivariateGaussian hS i j a (-a)).neg.congr
      (.of_forall fun x ↦ by dsimp only [ep, em, Pi.neg_apply]; ring)
  have hmp : Integrable (fun x : EuclideanSpace ℝ ι ↦ (-em) (x i) * ep (x j))
      (multivariateGaussian 0 S) :=
    (integrable_exp_mul_prod_multivariateGaussian hS i j (-a) a).neg.congr
      (.of_forall fun x ↦ by dsimp only [ep, em, Pi.neg_apply]; ring)
  have hmm : Integrable (fun x : EuclideanSpace ℝ ι ↦ (-em) (x i) * (-em) (x j))
      (multivariateGaussian 0 S) :=
    (integrable_exp_mul_prod_multivariateGaussian hS i j (-a) (-a)).congr
      (.of_forall fun x ↦ by dsimp only [ep, em, Pi.neg_apply]; ring)
  have hmul_p : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i) * (ep + -em) (x j))
      (multivariateGaussian 0 S) :=
    (hpp.add hpm).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, mul_add])
  have hmul_m : Integrable (fun x : EuclideanSpace ℝ ι ↦ (-em) (x i) * (ep + -em) (x j))
      (multivariateGaussian 0 S) :=
    (hmp.add hmm).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, mul_add])
  rw [transformedCovPair_add_left_of_integrable S i j hip him (hjp.add hjm) hmul_p hmul_m,
    transformedCovPair_add_right_of_integrable S i j hip hjp hjm hpp hpm,
    transformedCovPair_add_right_of_integrable S i j him hjp hjm hmp hmm]
  have hneg1 : ∀ (f g : ℝ → ℝ),
      transformedCovPair S i j f (-g) = -transformedCovPair S i j f g := fun f g ↦ by
    have h := transformedCovPair_smul S i j 1 (-1) f g
    simpa [Pi.neg_def] using h
  have hneg2 : ∀ (f g : ℝ → ℝ),
      transformedCovPair S i j (-f) g = -transformedCovPair S i j f g := fun f g ↦ by
    have h := transformedCovPair_smul S i j (-1) 1 f g
    simpa [Pi.neg_def] using h
  rw [hneg1 ep em, hneg2 em ep, hneg2 em (-em), hneg1 em em]
  have e1 := transformedCovPair_exp_mul hS i j a a
  have e2 := transformedCovPair_exp_mul hS i j a (-a)
  have e3 := transformedCovPair_exp_mul hS i j (-a) a
  have e4 := transformedCovPair_exp_mul hS i j (-a) (-a)
  dsimp only [ep, em]
  rw [e1, e2, e3, e4, Real.sinh_eq]
  have hsq1 : (-a) ^ 2 = a ^ 2 := neg_sq a
  have hneg_arg : (-a) * a * S i j = -(a ^ 2 * S i j) := by ring
  have hneg_arg2 : a * (-a) * S i j = -(a ^ 2 * S i j) := by ring
  have hpos_arg : a * a * S i j = a ^ 2 * S i j := by ring
  have hpos_arg2 : (-a) * (-a) * S i j = a ^ 2 * S i j := by ring
  rw [hsq1, hneg_arg, hneg_arg2, hpos_arg, hpos_arg2]
  ring_nf

/-- **Table 1 Row 6** (line 829): `f_i(x) = cosh(a x)`,
`τ_{ij} = e^{a^2 (σ_{ii} + σ_{jj})/2} (cosh(a^2 σ_{ij}) - 1)`. -/
theorem table1_row6_cosh_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a : ℝ) :
    transformedCovPair S i j (fun x ↦ Real.cosh (a * x)) (fun x ↦ Real.cosh (a * x)) =
      Real.exp (a ^ 2 * (S i i + S j j) / 2) * (Real.cosh (a ^ 2 * S i j) - 1) := by
  let ep : ℝ → ℝ := fun x ↦ Real.exp (a * x)
  let em : ℝ → ℝ := fun x ↦ Real.exp (-a * x)
  have hcosh : (fun x : ℝ ↦ Real.cosh (a * x)) =
      fun x ↦ (1 / 2 : ℝ) * (ep + em) x := by
    ext x
    simp only [ep, em, Pi.add_apply, Real.cosh_eq]
    rw [show -(a * x) = -a * x by ring]
    ring
  rw [hcosh, transformedCovPair_smul]
  have hip : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i)) (multivariateGaussian 0 S) :=
    integrable_exp_mul_eval_multivariateGaussian hS i a
  have him : Integrable (fun x : EuclideanSpace ℝ ι ↦ em (x i)) (multivariateGaussian 0 S) :=
    integrable_exp_mul_eval_multivariateGaussian hS i (-a)
  have hjp : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x j)) (multivariateGaussian 0 S) :=
    integrable_exp_mul_eval_multivariateGaussian hS j a
  have hjm : Integrable (fun x : EuclideanSpace ℝ ι ↦ em (x j)) (multivariateGaussian 0 S) :=
    integrable_exp_mul_eval_multivariateGaussian hS j (-a)
  have hpp : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i) * ep (x j))
      (multivariateGaussian 0 S) := integrable_exp_mul_prod_multivariateGaussian hS i j a a
  have hpm : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i) * em (x j))
      (multivariateGaussian 0 S) := integrable_exp_mul_prod_multivariateGaussian hS i j a (-a)
  have hmp : Integrable (fun x : EuclideanSpace ℝ ι ↦ em (x i) * ep (x j))
      (multivariateGaussian 0 S) := integrable_exp_mul_prod_multivariateGaussian hS i j (-a) a
  have hmm : Integrable (fun x : EuclideanSpace ℝ ι ↦ em (x i) * em (x j))
      (multivariateGaussian 0 S) := integrable_exp_mul_prod_multivariateGaussian hS i j (-a) (-a)
  have hmul_p : Integrable (fun x : EuclideanSpace ℝ ι ↦ ep (x i) * (ep + em) (x j))
      (multivariateGaussian 0 S) :=
    (hpp.add hpm).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, mul_add])
  have hmul_m : Integrable (fun x : EuclideanSpace ℝ ι ↦ em (x i) * (ep + em) (x j))
      (multivariateGaussian 0 S) :=
    (hmp.add hmm).congr (.of_forall fun x ↦ by simp only [Pi.add_apply, mul_add])
  rw [transformedCovPair_add_left_of_integrable S i j hip him (hjp.add hjm) hmul_p hmul_m,
    transformedCovPair_add_right_of_integrable S i j hip hjp hjm hpp hpm,
    transformedCovPair_add_right_of_integrable S i j him hjp hjm hmp hmm]
  have e1 := transformedCovPair_exp_mul hS i j a a
  have e2 := transformedCovPair_exp_mul hS i j a (-a)
  have e3 := transformedCovPair_exp_mul hS i j (-a) a
  have e4 := transformedCovPair_exp_mul hS i j (-a) (-a)
  dsimp only [ep, em]
  rw [e1, e2, e3, e4, Real.cosh_eq]
  have hsq1 : (-a) ^ 2 = a ^ 2 := neg_sq a
  have hneg_arg : (-a) * a * S i j = -(a ^ 2 * S i j) := by ring
  have hneg_arg2 : a * (-a) * S i j = -(a ^ 2 * S i j) := by ring
  have hpos_arg : a * a * S i j = a ^ 2 * S i j := by ring
  have hpos_arg2 : (-a) * (-a) * S i j = a ^ 2 * S i j := by ring
  rw [hsq1, hneg_arg, hneg_arg2, hpos_arg, hpos_arg2]
  ring_nf

/-- **Table 1 Row 3** (line 826): `f_i(x) = sin(a x)`,
`τ_{ij} = e^{-a^2 (σ_{ii} + σ_{jj})/2} sinh(a^2 σ_{ij})`. -/
theorem table1_row3_sin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a : ℝ) :
    transformedCovPair S i j (fun x ↦ Real.sin (a * x)) (fun x ↦ Real.sin (a * x)) =
      Real.exp (-a ^ 2 * (S i i + S j j) / 2) * Real.sinh (a ^ 2 * S i j) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmem : ∀ k : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.sin (a * x k)) μ := fun k ↦
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
      simpa using Real.abs_sin_le_one (a * x k))
  have hmul : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ Real.sin (a * x i) * Real.sin (a * x j)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.sin (a * x i)| * |Real.sin (a * x j)|
          ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
            (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1)
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable (hmem i) (hmem j) hmul]
  have hodd_coord : ∀ k : ι, (∫ x : EuclideanSpace ℝ ι, Real.sin (a * x k) ∂μ) = 0 := by
    intro k
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS (i := k)
    have h0 : (0 : EuclideanSpace ℝ ι) k = 0 := rfl
    rw [h0] at hmp
    have hmap := integral_map hmp.measurable.aemeasurable
      (by
        rw [hmp.map_eq]
        exact (by fun_prop : Continuous fun y : ℝ ↦ Real.sin (a * y)).aestronglyMeasurable)
    rw [hmp.map_eq] at hmap
    have heq : (∫ x : EuclideanSpace ℝ ι, Real.sin (a * x k) ∂μ) =
        ∫ y : ℝ, Real.sin (a * y) ∂(gaussianReal 0 (S k k).toNNReal) := hmap.symm
    rw [heq]
    have hneg : Measure.map Neg.neg (gaussianReal 0 (S k k).toNNReal) =
        gaussianReal 0 (S k k).toNNReal := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := (S k k).toNNReal))
    have heq2 : (∫ y : ℝ, Real.sin (a * y) ∂(gaussianReal 0 (S k k).toNNReal)) =
        ∫ y : ℝ, Real.sin (a * (-y)) ∂(gaussianReal 0 (S k k).toNNReal) := by
      conv_lhs => rw [← hneg]
      rw [integral_map measurable_neg.aemeasurable (by fun_prop)]
    have hneg_sin : (fun y : ℝ ↦ Real.sin (a * (-y))) = fun y ↦ -Real.sin (a * y) := by
      ext y; rw [mul_neg, Real.sin_neg]
    rw [hneg_sin, integral_neg] at heq2
    linarith
  rw [hodd_coord i, hodd_coord j, mul_zero, sub_zero]
  have hc1 := exp_character_cov_multivariateGaussian hS i j a a
  have hc2 := exp_character_cov_multivariateGaussian hS i j a (-a)
  have hdiff : ((∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) -
      (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ)).re =
      -2 * ∫ x : EuclideanSpace ℝ ι, Real.sin (a * x i) * Real.sin (a * x j) ∂μ := by
    have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
        rw [norm_mul]
        have hn1 : ‖Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ))‖ = 1 := by
          rw [show Complex.I * (a : ℂ) * (x i : ℂ) = ((a * x i : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hn2 : ‖Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ))‖ = 1 := by
          rw [show Complex.I * (a : ℂ) * (x j : ℂ) = ((a * x j : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hn1, hn2, mul_one])
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
        rw [norm_mul]
        have hn1 : ‖Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ))‖ = 1 := by
          rw [show Complex.I * (a : ℂ) * (x i : ℂ) = ((a * x i : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hn2 : ‖Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))‖ = 1 := by
          rw [show Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ) = (((-a) * x j : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hn1, hn2, mul_one])
    have hsub_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))) μ :=
      (hint1.sub hint2).congr (.of_forall fun _ ↦ rfl)
    have hre_int : Complex.reCLM (∫ x : EuclideanSpace ℝ ι,
        (Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))) ∂μ) =
      ∫ x : EuclideanSpace ℝ ι,
        (Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) -
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hsub_int).symm
    rw [← integral_sub hint1 hint2]
    change Complex.reCLM _ = _
    rw [hre_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have he1 : Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) =
        Complex.exp (((a * x i + a * x j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) =
        Complex.exp (((a * x i - a * x j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he1, he2, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_add, Real.cos_sub]
    ring
  have hsingle : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ := by
    have h1 := integral_cexp_neg_I_linear_multivariateGaussian hS i j 0 (-a)
    have h2 := integral_cexp_neg_I_linear_multivariateGaussian hS i j 0 a
    have hrew1 : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) =
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (-Complex.I * (((0 : ℝ) : ℂ) * (x i : ℂ) +
            ((-a : ℝ) : ℂ) * (x j : ℂ))) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; congr 1; push_cast; ring
    have hrew2 : (∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ) =
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (-Complex.I * (((0 : ℝ) : ℂ) * (x i : ℂ) +
            ((a : ℝ) : ℂ) * (x j : ℂ))) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; congr 1; push_cast; ring
    rw [hrew1, hrew2, h1, h2]
    congr 1; push_cast; ring
  have hsub_c : ((∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) -
      (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ)) =
      (Complex.exp (-((a : ℂ) * (a : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + (a : ℂ) ^ 2 * (S j j : ℂ)) / 2)) -
      (Complex.exp (-((a : ℂ) * ((-a : ℝ) : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + ((-a : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) := by
    calc _ = ((∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
            Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) -
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ)) -
      ((∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
            Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ) -
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ)) := by
          rw [hsingle]; ring
      _ = _ := by rw [hc1, hc2]
  rw [hsub_c] at hdiff
  have hrhs_re : ((Complex.exp (-((a : ℂ) * (a : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + (a : ℂ) ^ 2 * (S j j : ℂ)) / 2)) -
      (Complex.exp (-((a : ℂ) * ((-a : ℝ) : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) +
          ((-a : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2))).re =
      -2 * (Real.exp (-a ^ 2 * (S i i + S j j) / 2) * Real.sinh (a ^ 2 * S i j)) := by
    have hexp_common :
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + (a : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
          ((Real.exp (-a ^ 2 * (S i i + S j j) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_common2 :
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) +
          ((-a : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
          ((Real.exp (-a ^ 2 * (S i i + S j j) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_m : Complex.exp (-((a : ℂ) * (a : ℂ) * (S i j : ℂ))) =
        ((Real.exp (-(a ^ 2 * S i j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_p : Complex.exp (-((a : ℂ) * ((-a : ℝ) : ℂ) * (S i j : ℂ))) =
        ((Real.exp (a ^ 2 * S i j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp_common, hexp_common2, hexp_m, hexp_p,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
      Complex.ofReal_re, Real.sinh_eq]
    ring
  rw [hrhs_re] at hdiff
  linarith

/-- **Table 1 Row 1** (line 824): `f_i(x) = sin x`,
`τ_{ij} = e^{-(σ_{ii} + σ_{jj})/2} sinh σ_{ij}`. -/
theorem table1_row1_sin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j Real.sin Real.sin =
      Real.exp (-(S i i + S j j) / 2) * Real.sinh (S i j) := by
  have h := table1_row3_sin_mul hS i j 1
  simpa using h

/-- **Table 1 Row 4** (line 827): `f_i(x) = cos(a x)`,
`τ_{ij} = e^{-a^2 (σ_{ii} + σ_{jj})/2} (cosh(a^2 σ_{ij}) - 1)`. -/
theorem table1_row4_cos_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (a : ℝ) :
    transformedCovPair S i j (fun x ↦ Real.cos (a * x)) (fun x ↦ Real.cos (a * x)) =
      Real.exp (-a ^ 2 * (S i i + S j j) / 2) * (Real.cosh (a ^ 2 * S i j) - 1) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hc1 := exp_character_cov_multivariateGaussian hS i j a a
  have hc2 := exp_character_cov_multivariateGaussian hS i j a (-a)
  have hsum : ((∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) +
      (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ)).re =
      2 * ∫ x : EuclideanSpace ℝ ι, Real.cos (a * x i) * Real.cos (a * x j) ∂μ := by
    have hint1 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
        rw [norm_mul]
        have hn1 : ‖Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ))‖ = 1 := by
          rw [show Complex.I * (a : ℂ) * (x i : ℂ) = ((a * x i : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hn2 : ‖Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ))‖ = 1 := by
          rw [show Complex.I * (a : ℂ) * (x j : ℂ) = ((a * x j : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hn1, hn2, mul_one])
    have hint2 : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
        rw [norm_mul]
        have hn1 : ‖Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ))‖ = 1 := by
          rw [show Complex.I * (a : ℂ) * (x i : ℂ) = ((a * x i : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        have hn2 : ‖Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))‖ = 1 := by
          rw [show Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ) = (((-a) * x j : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
        rw [hn1, hn2, mul_one])
    have hadd_int : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) +
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))) μ :=
      (hint1.add hint2).congr (.of_forall fun _ ↦ rfl)
    have hre_int : Complex.reCLM (∫ x : EuclideanSpace ℝ ι,
        (Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) +
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))) ∂μ) =
      ∫ x : EuclideanSpace ℝ ι,
        (Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) +
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ))).re ∂μ :=
      (Complex.reCLM.integral_comp_comm hadd_int).symm
    rw [← integral_add hint1 hint2]
    change Complex.reCLM _ = _
    rw [hre_int, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have he1 : Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) =
        Complex.exp (((a * x i + a * x j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have he2 : Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
        Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) =
        Complex.exp (((a * x i - a * x j : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he1, he2, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_add, Real.cos_sub]
    ring
  have hmean_k : ∀ k : ι,
      (∫ x : EuclideanSpace ℝ ι, Real.cos (a * x k) ∂μ) = Real.exp (-a ^ 2 * S k k / 2) := by
    intro k
    have h0 := integral_cexp_neg_I_linear_multivariateGaussian hS k k (-a) 0
    have hint_k : Integrable (fun x : EuclideanSpace ℝ ι ↦
        Complex.exp (-Complex.I * (((-a : ℝ) : ℂ) * (x k : ℂ) +
          ((0 : ℝ) : ℂ) * (x k : ℂ)))) μ :=
      (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
        rw [show -Complex.I * (((-a : ℝ) : ℂ) * (x k : ℂ) + ((0 : ℝ) : ℂ) * (x k : ℂ)) =
            ((a * x k : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I])
    have hre_lhs : (∫ x : EuclideanSpace ℝ ι,
          Complex.exp (-Complex.I * (((-a : ℝ) : ℂ) * (x k : ℂ) +
            ((0 : ℝ) : ℂ) * (x k : ℂ))) ∂μ).re =
        ∫ x : EuclideanSpace ℝ ι, Real.cos (a * x k) ∂μ := by
      change Complex.reCLM _ = _
      rw [← Complex.reCLM.integral_comp_comm hint_k]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp only [Complex.reCLM_apply]
      rw [show -Complex.I * (((-a : ℝ) : ℂ) * (x k : ℂ) + ((0 : ℝ) : ℂ) * (x k : ℂ)) =
          ((a * x k : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    have harg : -(((((-a : ℝ) : ℂ)) ^ 2 * (S k k : ℂ) +
          2 * ((-a : ℝ) : ℂ) * ((0 : ℝ) : ℂ) * (S k k : ℂ) +
          ((0 : ℝ) : ℂ) ^ 2 * (S k k : ℂ)) / 2) =
        (((-a ^ 2 * S k k / 2 : ℝ) : ℂ)) := by
      push_cast; ring
    rw [← hre_lhs, h0, harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hsingle : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) =
      ∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ := by
    have h1 := integral_cexp_neg_I_linear_multivariateGaussian hS i j 0 (-a)
    have h2 := integral_cexp_neg_I_linear_multivariateGaussian hS i j 0 a
    have hrew1 : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) =
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (-Complex.I * (((0 : ℝ) : ℂ) * (x i : ℂ) +
            ((-a : ℝ) : ℂ) * (x j : ℂ))) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; congr 1; push_cast; ring
    have hrew2 : (∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ) =
        ∫ x : EuclideanSpace ℝ ι,
          Complex.exp (-Complex.I * (((0 : ℝ) : ℂ) * (x i : ℂ) +
            ((a : ℝ) : ℂ) * (x j : ℂ))) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; congr 1; push_cast; ring
    rw [hrew1, hrew2, h1, h2]
    congr 1; push_cast; ring
  have hadd_c : ((∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) +
      (∫ x : EuclideanSpace ℝ ι,
        Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ)) =
      (Complex.exp (-((a : ℂ) * (a : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + (a : ℂ) ^ 2 * (S j j : ℂ)) / 2)) +
      (Complex.exp (-((a : ℂ) * ((-a : ℝ) : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + ((-a : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) +
      2 * ((∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ)) := by
    calc _ = ((∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
            Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) -
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ)) +
      ((∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) *
            Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ) -
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι,
          Complex.exp (Complex.I * ((-a : ℝ) : ℂ) * (x j : ℂ)) ∂μ)) +
      2 * ((∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ)) := by
          rw [hsingle]; ring
      _ = _ := by rw [hc1, hc2]
  have hprod_single :
      ((∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ)).re =
      Real.exp (-a ^ 2 * S i i / 2) * Real.exp (-a ^ 2 * S j j / 2) := by
    have hi1 : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) =
        ((Real.exp (-a ^ 2 * S i i / 2) : ℝ) : ℂ) := by
      have h := integral_cexp_neg_I_linear_multivariateGaussian hS i i (-a) 0
      have hr : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) =
          ∫ x : EuclideanSpace ℝ ι,
            Complex.exp (-Complex.I * (((-a : ℝ) : ℂ) * (x i : ℂ) +
              ((0 : ℝ) : ℂ) * (x i : ℂ))) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; congr 1; push_cast; ring
      rw [hr, h, Complex.ofReal_exp]; congr 1; push_cast; ring
    have hj1 : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) =
        ((Real.exp (-a ^ 2 * S j j / 2) : ℝ) : ℂ) := by
      have h := integral_cexp_neg_I_linear_multivariateGaussian hS j j (-a) 0
      have hr : (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ) =
          ∫ x : EuclideanSpace ℝ ι,
            Complex.exp (-Complex.I * (((-a : ℝ) : ℂ) * (x j : ℂ) +
              ((0 : ℝ) : ℂ) * (x j : ℂ))) ∂μ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        dsimp only; congr 1; push_cast; ring
      rw [hr, h, Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hi1, hj1, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hmem : ∀ k : ι, Integrable (fun x : EuclideanSpace ℝ ι ↦ Real.cos (a * x k)) μ := fun k ↦
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
      simpa using Real.abs_cos_le_one (a * x k))
  have hmul : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ Real.cos (a * x i) * Real.cos (a * x j)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop) (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.cos (a * x i)| * |Real.cos (a * x j)|
          ≤ 1 * 1 := mul_le_mul (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
            (abs_nonneg _) zero_le_one
        _ = 1 := mul_one 1)
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable (hmem i) (hmem j) hmul,
    hmean_k i, hmean_k j]
  rw [hadd_c] at hsum
  have hrhs_re : ((Complex.exp (-((a : ℂ) * (a : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + (a : ℂ) ^ 2 * (S j j : ℂ)) / 2)) +
      (Complex.exp (-((a : ℂ) * ((-a : ℝ) : ℂ) * (S i j : ℂ))) - 1) *
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) +
          ((-a : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) +
      2 * ((∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ))).re =
      2 * (Real.exp (-a ^ 2 * (S i i + S j j) / 2) * (Real.cosh (a ^ 2 * S i j) - 1)) +
        2 * (Real.exp (-a ^ 2 * S i i / 2) * Real.exp (-a ^ 2 * S j j / 2)) := by
    rw [Complex.add_re,
      show (2 * ((∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
        (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ))).re =
        2 * ((∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x i : ℂ)) ∂μ) *
          (∫ x : EuclideanSpace ℝ ι, Complex.exp (Complex.I * (a : ℂ) * (x j : ℂ)) ∂μ)).re by
        simp [Complex.mul_re],
      hprod_single]
    congr 1
    have hexp_common :
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) + (a : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
          ((Real.exp (-a ^ 2 * (S i i + S j j) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_common2 :
        Complex.exp (-(((a : ℂ) ^ 2 * (S i i : ℂ) +
          ((-a : ℝ) : ℂ) ^ 2 * (S j j : ℂ)) / 2)) =
          ((Real.exp (-a ^ 2 * (S i i + S j j) / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_m : Complex.exp (-((a : ℂ) * (a : ℂ) * (S i j : ℂ))) =
        ((Real.exp (-(a ^ 2 * S i j)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    have hexp_p : Complex.exp (-((a : ℂ) * ((-a : ℝ) : ℂ) * (S i j : ℂ))) =
        ((Real.exp (a ^ 2 * S i j) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp_common, hexp_common2, hexp_m, hexp_p,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re, Real.cosh_eq]
    ring
  rw [hrhs_re] at hsum
  linarith

/-- **Table 1 Row 2** (line 825): `f_i(x) = cos x`,
`τ_{ij} = e^{-(σ_{ii} + σ_{jj})/2} (cosh σ_{ij} - 1)`. -/
theorem table1_row2_cos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j Real.cos Real.cos =
      Real.exp (-((S i i + S j j) / 2)) * (Real.cosh (S i j) - 1) :=
  transformedCovPair_cos_eq hS i j

/-- **Table 1 Row 9** (line 832): `f_i(x) = x^{2n} / (2n)!` (`σ_{ii} > 0, σ_{jj} > 0`),
`τ_{ij} = (σ_{ii}^n σ_{jj}^n / 2^{2n}) ∑_{k=1}^n ((n - k)!^2 (2k)!)⁻¹`
`· (4 σ_{ij}^2 / (σ_{ii} σ_{jj}))^k`. -/
theorem table1_row9_even_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : 0 < S i i) (hjj : 0 < S j j) (n : ℕ) :
    transformedCovPair S i j
        (fun x ↦ x ^ (2 * n) / ((2 * n).factorial : ℝ))
        (fun x ↦ x ^ (2 * n) / ((2 * n).factorial : ℝ)) =
      (S i i ^ n * S j j ^ n / (2 : ℝ) ^ (2 * n)) *
        ∑ k ∈ Finset.Icc 1 n,
          1 / ((((n - k).factorial : ℝ) ^ 2) * ((2 * k).factorial : ℝ)) *
            (4 * S i j ^ 2 / (S i i * S j j)) ^ k := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmem_k : ∀ (r : ι), MemLp (fun x : EuclideanSpace ℝ ι ↦ x r ^ (2 * n)) 2 μ := fun r ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS (i := r)
    have h0 : (0 : EuclideanSpace ℝ ι) r = 0 := rfl
    rw [h0] at hmp
    have h1 : MemLp (fun y : ℝ ↦ y ^ (2 * n)) 2 (gaussianReal 0 (S r r).toNNReal) := by
      refine (memLp_two_iff_integrable_sq_norm
        (continuous_pow (2 * n)).aestronglyMeasurable).mpr ?_
      have hpow : (fun y : ℝ ↦ ‖y ^ (2 * n)‖ ^ 2) = fun y : ℝ ↦ y ^ (2 * (2 * n)) := by
        ext y; rw [Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm (2 * n) 2]
      rw [hpow]
      exact TauCeti.integrable_pow_gaussianReal 0 (S r r).toNNReal (2 * (2 * n))
    exact h1.comp_measurePreserving hmp
  have hint_i : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ x i ^ (2 * n) / ((2 * n).factorial : ℝ)) μ :=
    ((hmem_k i).integrable one_le_two).div_const _
  have hint_j : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ x j ^ (2 * n) / ((2 * n).factorial : ℝ)) μ :=
    ((hmem_k j).integrable one_le_two).div_const _
  have hint_ij : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (x i ^ (2 * n) / ((2 * n).factorial : ℝ)) *
        (x j ^ (2 * n) / ((2 * n).factorial : ℝ))) μ := by
    have hprod := (hmem_k i).integrable_mul (hmem_k j)
    refine (hprod.div_const (((2 * n).factorial : ℝ) * ((2 * n).factorial : ℝ))).congr
      (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hint_i hint_j hint_ij]
  have hmean_r : ∀ r : ι,
      (∫ x : EuclideanSpace ℝ ι, x r ^ (2 * n) / ((2 * n).factorial : ℝ) ∂μ) =
        (S r r / 2) ^ n / (n.factorial : ℝ) := by
    intro r
    rw [integral_div, integral_eval_pow_multivariateGaussian hS r (2 * n)]
    simp only [even_two_mul, ↓reduceIte, Nat.mul_div_right n two_pos]
    rw [mul_div_assoc, doubleFactorial_two_mul_sub_one_div_factorial n, div_pow, mul_inv]
    ring
  rw [hmean_r i, hmean_r j]
  have hjoint : (∫ x : EuclideanSpace ℝ ι,
        (x i ^ (2 * n) / ((2 * n).factorial : ℝ)) *
          (x j ^ (2 * n) / ((2 * n).factorial : ℝ)) ∂μ) =
      ∑ m ∈ Finset.range (n + 1),
        (S i i / 2) ^ (n - m) * (S j j / 2) ^ (n - m) * S i j ^ (2 * m) /
          ((((n - m).factorial : ℝ) ^ 2) * ((2 * m).factorial : ℝ)) := by
    have hrew : (fun x : EuclideanSpace ℝ ι ↦
          (x i ^ (2 * n) / ((2 * n).factorial : ℝ)) *
            (x j ^ (2 * n) / ((2 * n).factorial : ℝ))) =
        fun x ↦ (((2 * n).factorial : ℝ) * ((2 * n).factorial : ℝ))⁻¹ *
          (x i ^ (2 * n) * x j ^ (2 * n)) := by
      ext x; ring
    rw [hrew, integral_const_mul,
      integral_pow_mul_pow_multivariateGaussian_eq_triple hS i j (2 * n) (2 * n), Finset.mul_sum]
    have hfac_ne : ((2 * n).factorial : ℝ) * ((2 * n).factorial : ℝ) ≠ 0 := by positivity
    refine (Finset.sum_bij (fun m (_ : m ∈ Finset.range (n + 1)) ↦ 2 * m)
      (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega) (fun k hk ↦ ?_) (fun m hm ↦ ?_)).symm
    · simp only [Finset.mem_filter, Finset.mem_range, min_self] at hm ⊢
      refine ⟨by omega, ?_, ?_⟩ <;> exact ⟨n - m, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_range, min_self] at hk
      obtain ⟨m, hm⟩ := hk.2.1
      refine ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
    · have hdiv : (2 * n - 2 * m) / 2 = n - m := by omega
      rw [hdiv, div_pow, div_pow]
      have hne : (2 : ℝ) ^ (n - m) ≠ 0 ∧ ((n - m).factorial : ℝ) ≠ 0 ∧
          ((2 * m).factorial : ℝ) ≠ 0 := ⟨by positivity, by positivity, by positivity⟩
      rcases hne with ⟨h1, h2, h3⟩
      field_simp [hfac_ne, h1, h2, h3]
  rw [hjoint, Finset.sum_range_succ']
  have hzero_term : (S i i / 2) ^ (n - 0) * (S j j / 2) ^ (n - 0) * S i j ^ (2 * 0) /
      ((((n - 0).factorial : ℝ) ^ 2) * ((2 * 0).factorial : ℝ)) =
      (S i i / 2) ^ n / (n.factorial : ℝ) * ((S j j / 2) ^ n / (n.factorial : ℝ)) := by
    simp; ring
  rw [hzero_term]
  have hrange : (∑ k ∈ Finset.range n,
      (S i i / 2) ^ (n - (k + 1)) * (S j j / 2) ^ (n - (k + 1)) * S i j ^ (2 * (k + 1)) /
        ((((n - (k + 1)).factorial : ℝ) ^ 2) * ((2 * (k + 1)).factorial : ℝ))) =
      ∑ k ∈ Finset.Icc 1 n,
        (S i i / 2) ^ (n - k) * (S j j / 2) ^ (n - k) * S i j ^ (2 * k) /
          ((((n - k).factorial : ℝ) ^ 2) * ((2 * k).factorial : ℝ)) := by
    refine Finset.sum_bij (fun k (_ : k ∈ Finset.range n) ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
      (fun k₁ _ k₂ _ h ↦ by omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun _ _ ↦ rfl)
  rw [hrange, Finset.mul_sum]
  have hcancel : ∀ a b : ℝ, a + b - b = a := fun a b ↦ by ring
  rw [hcancel]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [Finset.mem_Icc] at hk
  have hk_le : k ≤ n := hk.2
  have hsplit_i : S i i ^ n = S i i ^ (n - k) * S i i ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  have hsplit_j : S j j ^ n = S j j ^ (n - k) * S j j ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  have hsplit_2 : (2 : ℝ) ^ (2 * n) =
      (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ (n - k) * (2 : ℝ) ^ (2 * k) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  have hpow4 : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
  rw [div_pow, div_pow, div_pow, mul_pow, mul_pow, hpow4, hsplit_i, hsplit_j, hsplit_2]
  have hne : S i i ^ k ≠ 0 ∧ S j j ^ k ≠ 0 ∧ (2 : ℝ) ^ (n - k) ≠ 0 ∧ (2 : ℝ) ^ (2 * k) ≠ 0 ∧
      ((n - k).factorial : ℝ) ^ 2 ≠ 0 ∧ ((2 * k).factorial : ℝ) ≠ 0 := by
    refine ⟨pow_ne_zero _ hii.ne', pow_ne_zero _ hjj.ne', by positivity, by positivity,
      by positivity, by positivity⟩
  rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
  field_simp [h1, h2, h3, h4, h5, h6]
  ring

/-- **Table 1 Row 10** (line 833): `f_i(x) = x^{2n+1} / (2n+1)!` (`σ_{ii} > 0, σ_{jj} > 0`),
`τ_{ij} = (σ_{ii}^n σ_{jj}^n σ_{ij} / 2^{2n}) ∑_{k=0}^n ((n - k)!^2 (2k + 1)!)⁻¹`
`· (4 σ_{ij}^2 / (σ_{ii} σ_{jj}))^k`. -/
theorem table1_row10_odd_monomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : 0 < S i i) (hjj : 0 < S j j) (n : ℕ) :
    transformedCovPair S i j
        (fun x ↦ x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))
        (fun x ↦ x ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) =
      (S i i ^ n * S j j ^ n * S i j / (2 : ℝ) ^ (2 * n)) *
        ∑ k ∈ Finset.range (n + 1),
          1 / ((((n - k).factorial : ℝ) ^ 2) * ((2 * k + 1).factorial : ℝ)) *
            (4 * S i j ^ 2 / (S i i * S j j)) ^ k := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ ι) S
  have hmem_k : ∀ (r : ι), MemLp (fun x : EuclideanSpace ℝ ι ↦ x r ^ (2 * n + 1)) 2 μ := fun r ↦ by
    have hmp := measurePreserving_eval_multivariateGaussian
      (μ := (0 : EuclideanSpace ℝ ι)) hS (i := r)
    have h0 : (0 : EuclideanSpace ℝ ι) r = 0 := rfl
    rw [h0] at hmp
    have h1 : MemLp (fun y : ℝ ↦ y ^ (2 * n + 1)) 2 (gaussianReal 0 (S r r).toNNReal) := by
      refine (memLp_two_iff_integrable_sq_norm
        (continuous_pow (2 * n + 1)).aestronglyMeasurable).mpr ?_
      have hpow : (fun y : ℝ ↦ ‖y ^ (2 * n + 1)‖ ^ 2) = fun y : ℝ ↦ y ^ (2 * (2 * n + 1)) := by
        ext y; rw [Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm (2 * n + 1) 2]
      rw [hpow]
      exact TauCeti.integrable_pow_gaussianReal 0 (S r r).toNNReal (2 * (2 * n + 1))
    exact h1.comp_measurePreserving hmp
  have hint_i : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ x i ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) μ :=
    ((hmem_k i).integrable one_le_two).div_const _
  have hint_j : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ x j ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) μ :=
    ((hmem_k j).integrable one_le_two).div_const _
  have hint_ij : Integrable (fun x : EuclideanSpace ℝ ι ↦
      (x i ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
        (x j ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) μ := by
    have hprod := (hmem_k i).integrable_mul (hmem_k j)
    refine (hprod.div_const (((2 * n + 1).factorial : ℝ) * ((2 * n + 1).factorial : ℝ))).congr
      (.of_forall fun x ↦ ?_)
    dsimp only [Pi.mul_apply]; ring
  rw [transformedCovPair_def, covariance_eq_sub_of_integrable hint_i hint_j hint_ij]
  have hmean_r : ∀ r : ι,
      (∫ x : EuclideanSpace ℝ ι, x r ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ∂μ) = 0 := by
    intro r
    rw [integral_div, integral_eval_pow_multivariateGaussian hS r (2 * n + 1)]
    have hnot : ¬ Even (2 * n + 1) := Nat.not_even_iff_odd.mpr ⟨n, rfl⟩
    simp [hnot]
  rw [hmean_r i, hmean_r j, mul_zero, sub_zero]
  have hrew : (fun x : EuclideanSpace ℝ ι ↦
        (x i ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) *
          (x j ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) =
      fun x ↦ (((2 * n + 1).factorial : ℝ) * ((2 * n + 1).factorial : ℝ))⁻¹ *
        (x i ^ (2 * n + 1) * x j ^ (2 * n + 1)) := by
    ext x; ring
  rw [hrew, integral_const_mul,
    integral_pow_mul_pow_multivariateGaussian_eq_triple hS i j (2 * n + 1) (2 * n + 1),
    Finset.mul_sum, Finset.mul_sum]
  have hfac_ne : ((2 * n + 1).factorial : ℝ) * ((2 * n + 1).factorial : ℝ) ≠ 0 := by positivity
  refine (Finset.sum_bij (fun m (_ : m ∈ Finset.range (n + 1)) ↦ 2 * m + 1)
    (fun m hm ↦ ?_) (fun m₁ _ m₂ _ h ↦ by omega) (fun k hk ↦ ?_) (fun m hm ↦ ?_)).symm
  · simp only [Finset.mem_filter, Finset.mem_range, min_self] at hm ⊢
    refine ⟨by omega, ?_, ?_⟩ <;> exact ⟨n - m, by omega⟩
  · simp only [Finset.mem_filter, Finset.mem_range, min_self] at hk
    obtain ⟨m, hm⟩ := hk.2.1
    refine ⟨n - m, Finset.mem_range.mpr (by omega), by omega⟩
  · simp only [Finset.mem_range] at hm
    have hm_le : m ≤ n := by omega
    have hdiv : (2 * n + 1 - (2 * m + 1)) / 2 = n - m := by omega
    rw [hdiv, div_pow, mul_pow, mul_pow]
    have hsplit_i : S i i ^ n = S i i ^ (n - m) * S i i ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    have hsplit_j : S j j ^ n = S j j ^ (n - m) * S j j ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hm_le]
    have hsplit_2 : (2 : ℝ) ^ (2 * n) =
        (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (n - m) * (2 : ℝ) ^ (2 * m) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hpow4 : (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hpow_odd : S i j ^ (2 * m + 1) = S i j * S i j ^ (2 * m) := by
      rw [pow_succ']
    rw [hpow4, hsplit_i, hsplit_j, hsplit_2, hpow_odd]
    have hne : S i i ^ m ≠ 0 ∧ S j j ^ m ≠ 0 ∧ (2 : ℝ) ^ (n - m) ≠ 0 ∧
        (2 : ℝ) ^ (2 * m) ≠ 0 ∧ ((n - m).factorial : ℝ) ^ 2 ≠ 0 ∧
        ((2 * m + 1).factorial : ℝ) ≠ 0 := by
      refine ⟨pow_ne_zero _ hii.ne', pow_ne_zero _ hjj.ne', by positivity, by positivity,
        by positivity, by positivity⟩
    rcases hne with ⟨h1, h2, h3, h4, h5, h6⟩
    field_simp [hfac_ne, h1, h2, h3, h4, h5, h6]
    ring

/-- **Table 1 Row 11** (line 834, corrected from `Eq. (\ref{ex:gauss})`):
for `f_i(x) = (2π a)^{-1/2} e^{-x^2 / (2a)}` (`a > 0`), `τ_{ij}` equals
`(2π)⁻¹ (((a + σ_{ii})(a + σ_{jj}) - σ_{ij}^2)^{-1/2} - ((a + σ_{ii})(a + σ_{jj}))^{-1/2})`. -/
theorem table1_row11_gaussian_pdf {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) {a : ℝ} (ha : 0 < a) :
    transformedCovPair S i j
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * a) * Real.exp (-(x ^ 2 / (2 * a))))
        (fun x : ℝ ↦ 1 / Real.sqrt (2 * Real.pi * a) * Real.exp (-(x ^ 2 / (2 * a)))) =
      (2 * Real.pi)⁻¹ *
        (((a + S i i) * (a + S j j) - S i j ^ 2) ^ (-(1 / 2 : ℝ)) -
          ((a + S i i) * (a + S j j)) ^ (-(1 / 2 : ℝ))) :=
  transformedCovPair_gaussian_pdf hS i j ha ha

/-- **Erratum E6 counterexample (`paper.tex`, line 834)**: for the literally printed unrooted
Gaussian function `f(x) = (2π · 1)⁻¹ exp(-x^2 / 2)` on `section7Cov`, the true covariance strictly
differs from the Table 1 Row 11 RHS `(2π)⁻¹ (((a + σ_{ii})(a + σ_{jj}) - σ_{ij}^2)^{-1/2} -`
`((a + σ_{ii})(a + σ_{jj}))^{-1/2})` by an extra factor of `(2π)⁻¹`. -/
theorem table1_row11_unrooted_gaussian_ne_printed :
    transformedCovPair section7Cov 0 1
        (fun x : ℝ ↦ (2 * Real.pi * 1)⁻¹ * Real.exp (-(x ^ 2 / (2 * 1))))
        (fun x : ℝ ↦ (2 * Real.pi * 1)⁻¹ * Real.exp (-(x ^ 2 / (2 * 1)))) ≠
      (2 * Real.pi)⁻¹ *
        (((1 + section7Cov 0 0) * (1 + section7Cov 1 1) - section7Cov 0 1 ^ 2) ^
            (-(1 / 2 : ℝ)) -
          ((1 + section7Cov 0 0) * (1 + section7Cov 1 1)) ^ (-(1 / 2 : ℝ))) := by
  have hscale : (fun x : ℝ ↦ (2 * Real.pi * 1)⁻¹ * Real.exp (-(x ^ 2 / (2 * 1)))) =
      fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * 1))⁻¹ *
        (1 / Real.sqrt (2 * Real.pi * 1) * Real.exp (-(x ^ 2 / (2 * 1)))) := by
    ext x
    rw [one_div, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [hscale, transformedCovPair_smul, table1_row11_gaussian_pdf section7Cov_posSemidef 0 1
    zero_lt_one]
  simp only [section7Cov_zero_zero, section7Cov_one_one, section7Cov_zero_one]
  have hsq_pi : (Real.sqrt (2 * Real.pi * 1))⁻¹ * (Real.sqrt (2 * Real.pi * 1))⁻¹ =
      (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity), mul_one]
  rw [hsq_pi]
  have hdiff_pos : 0 < ((1 + (1 : ℝ)) * (1 + 1) - (1 / 4 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) -
      ((1 + (1 : ℝ)) * (1 + 1)) ^ (-(1 / 2 : ℝ)) := by
    have h63 : (1 + (1 : ℝ)) * (1 + 1) - (1 / 4 : ℝ) ^ 2 = 63 / 16 := by norm_num
    have h4 : (1 + (1 : ℝ)) * (1 + 1) = 4 := by norm_num
    rw [h63, h4, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 63 / 16),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hlt : Real.sqrt (63 / 16) < Real.sqrt 4 :=
      Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos63 : 0 < Real.sqrt (63 / 16) := Real.sqrt_pos.mpr (by norm_num)
    have hpos4 : 0 < Real.sqrt 4 := Real.sqrt_pos.mpr (by norm_num)
    have hinv : (Real.sqrt 4)⁻¹ < (Real.sqrt (63 / 16))⁻¹ :=
      (inv_lt_inv₀ hpos4 hpos63).mpr hlt
    linarith
  have hpi_gt : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hinv_lt : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi_gt
  have hrhs_pos : 0 < (2 * Real.pi)⁻¹ *
      (((1 + (1 : ℝ)) * (1 + 1) - (1 / 4 : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) -
        ((1 + (1 : ℝ)) * (1 + 1)) ^ (-(1 / 2 : ℝ))) :=
    mul_pos (by positivity) hdiff_pos
  intro heq
  nlinarith

/-- **Table 1 Row 12** (line 836): `f_i = χ_{[-1,1]}` with `σ_{ii} = σ_{jj} = 1` and `|σ_{ij}| < 1`
(off-diagonal series and diagonal variance `Φ(1/√2) - Φ(1/√2)^2`). -/
theorem table1_row12_indicator_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| < 1) :
    transformedCovPair S i j (Set.indicator (Set.Icc (-1 : ℝ) 1) 1)
        (Set.indicator (Set.Icc (-1 : ℝ) 1) 1) =
      (Real.pi * Real.exp 1)⁻¹ * ∑' k : ℕ,
        S i j ^ (2 * (k + 1)) /
          (((2 * (k + 1)).factorial : ℝ) * (2 : ℝ) ^ (2 * k)) *
          (Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1))) ^ 2 ∧
    transformedCovPair S i i (Set.indicator (Set.Icc (-1 : ℝ) 1) 1)
        (Set.indicator (Set.Icc (-1 : ℝ) 1) 1) =
      TauCeti.Real.erf (1 / Real.sqrt 2) - TauCeti.Real.erf (1 / Real.sqrt 2) ^ 2 := by
  have h1 := transformedCovPair_indicator_Icc_series hS hii hjj hij
  have h2 := transformedCovPair_self_indicator_Icc hS i hii
  exact And.intro h1 h2

/-- **Table 1 Row 13** (lines 837–838, corrected from Eq. (17)): `f_i(x) = x · χ_{[-1,1]}` with
`σ_{ii} = σ_{jj} = 1` and `|σ_{ij}| < 1` (off-diagonal series and diagonal variance
`Φ(1/√2) - √(2 / (π e))`). -/
theorem table1_row13_id_mul_indicator_Icc {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| < 1) :
    transformedCovPair S i j (Set.indicator (Set.Icc (-1 : ℝ) 1) (id : ℝ → ℝ))
        (Set.indicator (Set.Icc (-1 : ℝ) 1) (id : ℝ → ℝ)) =
      (TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1))) ^ 2 * S i j +
        (Real.pi * Real.exp 1)⁻¹ * ∑' k : ℕ,
          S i j ^ (2 * (k + 1) + 1) /
            (((2 * (k + 1) + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * (k + 1))) *
            (2 * Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * k + 1)) +
              Real.sqrt 2 *
                Polynomial.aeval (1 / Real.sqrt 2) (physicistsHermite (2 * (k + 1)))) ^ 2 ∧
    transformedCovPair S i i (Set.indicator (Set.Icc (-1 : ℝ) 1) (id : ℝ → ℝ))
        (Set.indicator (Set.Icc (-1 : ℝ) 1) (id : ℝ → ℝ)) =
      TauCeti.Real.erf (1 / Real.sqrt 2) - Real.sqrt (2 / (Real.pi * Real.exp 1)) := by
  have h1 := transformedCovPair_id_mul_indicator_Icc_series hS hii hjj hij
  have h2 := transformedCovPair_self_id_mul_indicator_Icc hS i hii
  exact And.intro h1 h2

/-- **Table 1 Row 14** (line 841): `f_i(x) = (2π)^{-1/2} ∫_{-∞}^x e^{-t^2/2} dt` (`Φ(x)`) with
`σ_{ii} = σ_{jj} = 1` and `|σ_{ij}| ≤ 1`,
`τ_{ij} = (2π)⁻¹ arcsin(σ_{ij} / 2)` (and `τ_{ii} = 1 / 12`). -/
theorem table1_row14_stdNormalCDF {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {i j : ι}
    (hii : S i i = 1) (hjj : S j j = 1) (hij : |S i j| ≤ 1) :
    transformedCovPair S i j (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) =
      (2 * Real.pi)⁻¹ * Real.arcsin (S i j / 2) ∧
    transformedCovPair S i i (cdf (gaussianReal 0 1)) (cdf (gaussianReal 0 1)) = 1 / 12 := by
  have h1 := transformedCovPair_stdNormalCDF hS hii hjj hij
  have h2 := transformedCovPair_self_stdNormalCDF hS i hii
  exact And.intro h1 h2

end Papers.arxiv_2407_00240
