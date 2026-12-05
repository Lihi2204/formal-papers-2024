module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "On the zeros of
   partition functions with multi-spin interactions", arXiv:2406.04179,
   https://arxiv.org/abs/2406.04179, DOI: https://doi.org/10.4171/aihpd/228. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2406_04179.CondMarginal

import TauCeti.Probability.Distributions.Gaussian.Pi

/-!
# Multivariate Standard Gaussian Measure, Moment Integrability, and EuclideanSpace Bridges

Formalization of the product standard Gaussian measure `stdGaussianPi` on `ι → ℝ`, its explicit
Lebesgue density, pushforward/pullback bridges with `stdGaussian (EuclideanSpace ℝ ι)`, and
exponential and polynomial-Gaussian integrability bounds for `IsOneLipschitzL1` functions and
their finite-subset coordinate slices.

## Main declarations

* `Papers.arxiv_2406_04179.stdGaussianPi`, `Papers.arxiv_2406_04179.stdGaussianPi_def`,
  `Papers.arxiv_2406_04179.instIsProbabilityMeasureStdGaussianPi`,
  `Papers.arxiv_2406_04179.stdGaussianPi_eq_withDensity`,
  `Papers.arxiv_2406_04179.integral_stdGaussianPi_eq_lebesgue_density`,
  `Papers.arxiv_2406_04179.integral_stdGaussianPi_eq_lebesgue_density_real`,
  `Papers.arxiv_2406_04179.map_toLp_stdGaussianPi_eq_stdGaussian`,
  `Papers.arxiv_2406_04179.measurePreserving_toLp_stdGaussianPi`,
  `Papers.arxiv_2406_04179.map_ofLp_stdGaussian_eq_stdGaussianPi`,
  `Papers.arxiv_2406_04179.integral_stdGaussian_eq_integral_stdGaussianPi`.
* `Papers.arxiv_2406_04179.integrable_exp_mul_abs_gaussianReal`,
  `Papers.arxiv_2406_04179.integrable_abs_pow_mul_exp_gaussianReal`,
  `Papers.arxiv_2406_04179.integrable_exp_real_gaussianReal_of_lip`,
  `Papers.arxiv_2406_04179.integrable_exp_gaussianReal_of_lip`,
  `Papers.arxiv_2406_04179.integrable_exp_mul_sum_abs_stdGaussianPi`,
  `Papers.arxiv_2406_04179.integrable_abs_pow_sum_abs_stdGaussianPi`,
  `Papers.arxiv_2406_04179.integrable_prod_of_abs_le_const_add_sum_abs`,
  `Papers.arxiv_2406_04179.integrable_prod_updateFinset_of_abs_le_const_add_sum_abs`,
  `Papers.arxiv_2406_04179.IsOneLipschitzL1.integrable_exp_mul_stdGaussianPi`,
  `Papers.arxiv_2406_04179.IsOneLipschitzL1.integrable_exp_mul_updateFinset_stdGaussianPi`,
  `Papers.arxiv_2406_04179.IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi`,
  `Papers.arxiv_2406_04179.IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi`,
  `Papers.arxiv_2406_04179.IsOneLipschitzL1.integrable_finset_prod_stdGaussianPi`,
  `Papers.arxiv_2406_04179.IsOneLipschitzL1.integrable_finset_prod_updateFinset_stdGaussianPi`.

## Source correspondence

In `main.tex` (`arXiv:2406.04179`):
* Section 1 standard Gaussian density and Theorem `(1.2)` (lines 65–87): `stdGaussianPi`,
  `stdGaussianPi_eq_withDensity`, `integral_stdGaussianPi_eq_lebesgue_density`,
  `map_toLp_stdGaussianPi_eq_stdGaussian`, `integral_stdGaussian_eq_integral_stdGaussianPi`.
* Exponential and polynomial-moment integrability for `(1.2)` and `(5.3)` (lines 99–103,
  352–363): `integrable_exp_mul_sum_abs_stdGaussianPi`,
  `integrable_abs_pow_sum_abs_stdGaussianPi`,
  `IsOneLipschitzL1.integrable_finset_prod_stdGaussianPi`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_04179

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Real Topology

/-! ### 1. Multivariate Standard Gaussian Measure & EuclideanSpace Bridges -/

section StdGaussianPi

/-- The standard Gaussian probability measure on `ι → ℝ` defined as the product of independent
one-dimensional standard normal laws `gaussianReal 0 1`. -/
noncomputable def stdGaussianPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι ↦ gaussianReal 0 1)

/-- Definitional characterization of `stdGaussianPi`. -/
theorem stdGaussianPi_def (ι : Type*) [Fintype ι] :
    stdGaussianPi ι = Measure.pi (fun _ : ι ↦ gaussianReal 0 1) := by
  rfl

/-- `stdGaussianPi ι` is a probability measure. -/
instance instIsProbabilityMeasureStdGaussianPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdGaussianPi ι) := by
  rw [stdGaussianPi_def]
  infer_instance

/-- The standard product Gaussian `stdGaussianPi ι` equals Lebesgue measure on `ι → ℝ` weighted by
the classical density `(2π) ^ (-|ι| / 2) * exp (-∑ j, x j ^ 2 / 2)`. -/
theorem stdGaussianPi_eq_withDensity (ι : Type*) [Fintype ι] :
    stdGaussianPi ι =
      (volume : Measure (ι → ℝ)).withDensity fun x : ι → ℝ ↦
        ENNReal.ofReal
          ((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(∑ j, x j ^ 2) / 2)) := by
  rw [stdGaussianPi_def, TauCeti.Probability.pi_gaussianReal_eq_withDensity ι, ← volume_pi]
  refine withDensity_congr_ae (ae_of_all _ fun x ↦ congrArg ENNReal.ofReal ?_)
  exact TauCeti.Probability.prod_gaussianPDFReal_zero_one ι x

private noncomputable def stdGaussianDensity (ι : Type*) [Fintype ι] (x : ι → ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * Real.exp (-(∑ j, x j ^ 2) / 2)

private lemma measurable_stdGaussianDensity_toNNReal (ι : Type*) [Fintype ι] :
    Measurable (fun x : ι → ℝ ↦ (stdGaussianDensity ι x).toNNReal) := by
  have hc : Continuous (stdGaussianDensity ι) := by
    unfold stdGaussianDensity
    fun_prop
  exact hc.measurable.real_toNNReal

private lemma stdGaussianPi_eq_withDensity_toNNReal (ι : Type*) [Fintype ι] :
    stdGaussianPi ι =
      (volume : Measure (ι → ℝ)).withDensity
        (fun x ↦ ((stdGaussianDensity ι x).toNNReal : ℝ≥0∞)) := by
  rw [stdGaussianPi_eq_withDensity]
  rfl

/-- Integration of a complex function against `stdGaussianPi ι` expressed in terms of the explicit
Lebesgue density `(2π) ^ (-|ι| / 2) * exp (-∑ j, x j ^ 2 / 2)`. -/
theorem integral_stdGaussianPi_eq_lebesgue_density {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℂ) :
    ∫ x : ι → ℝ, f x ∂(stdGaussianPi ι) =
      (2 * Real.pi : ℂ) ^ (-(Fintype.card ι : ℂ) / 2) *
        ∫ x : ι → ℝ, Complex.exp (-(∑ j, (x j : ℂ) ^ 2) / 2) * f x := by
  rw [stdGaussianPi_eq_withDensity_toNNReal,
    integral_withDensity_eq_integral_smul (measurable_stdGaussianDensity_toNNReal ι) f,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hc : (((2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) : ℝ) : ℂ) =
      (2 * Real.pi : ℂ) ^ (-(Fintype.card ι : ℂ) / 2) := by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hexp : ((Real.exp (-(∑ j, x j ^ 2) / 2) : ℝ) : ℂ) =
      Complex.exp (-(∑ j, (x j : ℂ) ^ 2) / 2) := by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  have hcoe : ((stdGaussianDensity ι x).toNNReal : ℝ) = stdGaussianDensity ι x :=
    Real.coe_toNNReal _ (by dsimp [stdGaussianDensity]; positivity)
  change ((stdGaussianDensity ι x).toNNReal : ℝ) • f x = _
  rw [Complex.real_smul, hcoe, stdGaussianDensity, Complex.ofReal_mul, hc, hexp, mul_assoc]

/-- Integration of a real function against `stdGaussianPi ι` expressed in terms of the explicit
Lebesgue density `(2π) ^ (-|ι| / 2) * exp (-∑ j, x j ^ 2 / 2)`. -/
theorem integral_stdGaussianPi_eq_lebesgue_density_real {ι : Type*} [Fintype ι] (f : (ι → ℝ) → ℝ) :
    ∫ x : ι → ℝ, f x ∂(stdGaussianPi ι) =
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) *
        ∫ x : ι → ℝ, Real.exp (-(∑ j, x j ^ 2) / 2) * f x := by
  rw [stdGaussianPi_eq_withDensity_toNNReal,
    integral_withDensity_eq_integral_smul (measurable_stdGaussianDensity_toNNReal ι) f,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have hcoe : ((stdGaussianDensity ι x).toNNReal : ℝ) = stdGaussianDensity ι x :=
    Real.coe_toNNReal _ (by dsimp [stdGaussianDensity]; positivity)
  change ((stdGaussianDensity ι x).toNNReal : ℝ) * f x = _
  rw [hcoe, stdGaussianDensity, mul_assoc]

/-- Pushing `stdGaussianPi ι` forward along `WithLp.toLp 2` yields
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem map_toLp_stdGaussianPi_eq_stdGaussian (ι : Type*) [Fintype ι] :
    (stdGaussianPi ι).map (WithLp.toLp 2) = stdGaussian (EuclideanSpace ℝ ι) := by
  rw [stdGaussianPi_def, ProbabilityTheory.map_pi_eq_stdGaussian]

/-- `MeasurableEquiv.toLp 2 (ι → ℝ)` is measure-preserving from `stdGaussianPi ι` to
`stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem measurePreserving_toLp_stdGaussianPi (ι : Type*) [Fintype ι] :
    MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ))
      (stdGaussianPi ι) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, by
    simpa [MeasurableEquiv.coe_toLp] using map_toLp_stdGaussianPi_eq_stdGaussian ι⟩

/-- Pushing `stdGaussian (EuclideanSpace ℝ ι)` forward along `WithLp.ofLp` yields
`stdGaussianPi ι`. -/
theorem map_ofLp_stdGaussian_eq_stdGaussianPi (ι : Type*) [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).map WithLp.ofLp = stdGaussianPi ι := by
  rw [← map_toLp_stdGaussianPi_eq_stdGaussian ι,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  have hcomp : (WithLp.ofLp ∘ WithLp.toLp 2 : (ι → ℝ) → (ι → ℝ)) = id := funext fun _ ↦ rfl
  rw [hcomp, Measure.map_id]

/-- Integration against `stdGaussian (EuclideanSpace ℝ ι)` pulls back to `stdGaussianPi ι` via
`WithLp.toLp 2`. -/
theorem integral_stdGaussian_eq_integral_stdGaussianPi {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : Type*) [Fintype ι]
    (f : EuclideanSpace ℝ ι → E) :
    ∫ x, f x ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x : ι → ℝ, f (WithLp.toLp 2 x) ∂(stdGaussianPi ι) := by
  rw [← (measurePreserving_toLp_stdGaussianPi ι).integral_comp']
  rfl

end StdGaussianPi

/-! ### 2. Exponential & Polynomial-Gaussian Integrability -/

section GaussianIntegrability

private lemma continuous_of_norm_sub_le_mul {α E : Type*} [PseudoMetricSpace α]
    [NormedAddCommGroup E] {f : α → E} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hf : ∀ x y : α, ‖f x - f y‖ ≤ Θ * dist x y) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Θ, hΘ⟩) fun x y ↦ by
    rw [dist_eq_norm]
    exact hf x y).continuous

private lemma continuous_of_abs_sub_le {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) : Continuous u :=
  continuous_of_norm_sub_le_mul hΘ fun x y ↦ by
    simpa [Real.norm_eq_abs, Real.dist_eq] using hu x y

/-- For every `c : ℝ`, `x ↦ exp (c * |x|)` is integrable under the standard Gaussian law. -/
theorem integrable_exp_mul_abs_gaussianReal (c : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (c * |x|)) (gaussianReal 0 1) :=
  ProbabilityTheory.integrable_exp_mul_abs (integrable_exp_mul_gaussianReal c)
    (integrable_exp_mul_gaussianReal (-c))

/-- For every `k : ℕ` and `c : ℝ`, `x ↦ |x| ^ k * exp (c * |x|)` is integrable under the standard
Gaussian law. -/
theorem integrable_abs_pow_mul_exp_gaussianReal (k : ℕ) (c : ℝ) :
    Integrable (fun x : ℝ ↦ |x| ^ k * Real.exp (c * |x|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal (c + 1)).const_mul
    (Nat.factorial k : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hpow : |x| ^ k ≤ (Nat.factorial k : ℝ) * Real.exp |x| :=
    (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp |x| (abs_nonneg x) k)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
  calc
    |x| ^ k * Real.exp (c * |x|)
        ≤ ((Nat.factorial k : ℝ) * Real.exp |x|) * Real.exp (c * |x|) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) * Real.exp ((c + 1) * |x|) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- Every globally Lipschitz real function `u` has `exp ∘ u` integrable under `gaussianReal 0 1`. -/
theorem integrable_exp_real_gaussianReal_of_lip {u : ℝ → ℝ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hu : ∀ x y : ℝ, |u x - u y| ≤ Θ * |x - y|) :
    Integrable (fun x : ℝ ↦ Real.exp (u x)) (gaussianReal 0 1) := by
  have huc : Continuous u := continuous_of_abs_sub_le hΘ hu
  refine ((integrable_exp_mul_abs_gaussianReal Θ).const_mul (Real.exp |u 0|)).mono'
    (Real.continuous_exp.comp huc).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hdiff : |u x - u 0| ≤ Θ * |x| := by simpa using hu x 0
  linarith [le_abs_self (u 0), le_abs_self (u x - u 0)]

/-- Every globally Lipschitz complex function `W` has `Complex.exp ∘ W` integrable under
`gaussianReal 0 1`. -/
theorem integrable_exp_gaussianReal_of_lip {W : ℝ → ℂ} {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (hW : ∀ x y : ℝ, ‖W x - W y‖ ≤ Θ * |x - y|) :
    Integrable (fun x : ℝ ↦ Complex.exp (W x)) (gaussianReal 0 1) := by
  have hWc : Continuous W := continuous_of_norm_sub_le_mul hΘ fun x y ↦ by
    simpa [Real.dist_eq] using hW x y
  refine ((integrable_exp_mul_abs_gaussianReal Θ).const_mul (Real.exp ‖W 0‖)).mono'
    (Complex.continuous_exp.comp hWc).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  calc
    (W x).re ≤ ‖W x‖ := Complex.re_le_norm _
    _ = ‖(W x - W 0) + W 0‖ := by abel_nf
    _ ≤ ‖W x - W 0‖ + ‖W 0‖ := norm_add_le _ _
    _ ≤ Θ * |x| + ‖W 0‖ := add_le_add (by simpa using hW x 0) le_rfl
    _ = ‖W 0‖ + Θ * |x| := add_comm _ _

/-- For every `c : ℝ`, `x ↦ exp (c * ∑ j, |x j|)` is integrable under `stdGaussianPi ι`. -/
theorem integrable_exp_mul_sum_abs_stdGaussianPi {ι : Type*} [Fintype ι] (c : ℝ) :
    Integrable (fun x : ι → ℝ ↦ Real.exp (c * ∑ j, |x j|)) (stdGaussianPi ι) := by
  have hprod :
      Integrable (fun x : ι → ℝ ↦ ∏ j : ι, Real.exp (c * |x j|)) (stdGaussianPi ι) := by
    rw [stdGaussianPi_def]
    exact Integrable.fintype_prod fun _ ↦ integrable_exp_mul_abs_gaussianReal c
  refine hprod.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [← Real.exp_sum, Finset.mul_sum]

/-- For every `k : ℕ` and `c : ℝ`, `x ↦ (∑ j, |x j|) ^ k * exp (c * ∑ j, |x j|)` is integrable
under `stdGaussianPi ι`. -/
theorem integrable_abs_pow_sum_abs_stdGaussianPi {ι : Type*} [Fintype ι] (k : ℕ) (c : ℝ) :
    Integrable (fun x : ι → ℝ ↦ (∑ j, |x j|) ^ k * Real.exp (c * ∑ j, |x j|))
      (stdGaussianPi ι) := by
  refine ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := ι) (c + 1)).const_mul
    (Nat.factorial k : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  have hs_nn : 0 ≤ ∑ j : ι, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpow : (∑ j : ι, |x j|) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp (∑ j : ι, |x j|) :=
    (div_le_iff₀' (by positivity)).mp (Real.pow_div_factorial_le_exp (∑ j : ι, |x j|) hs_nn k)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs_nn _) (Real.exp_pos _).le)]
  calc
    (∑ j : ι, |x j|) ^ k * Real.exp (c * ∑ j : ι, |x j|)
        ≤ ((Nat.factorial k : ℝ) * Real.exp (∑ j : ι, |x j|)) *
            Real.exp (c * ∑ j : ι, |x j|) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = (Nat.factorial k : ℝ) * Real.exp ((c + 1) * ∑ j : ι, |x j|) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          ring

/-- Any finite product of measurable functions on `ι → ℝ` growing at most linearly in `∑ j, |x j|`
is integrable under `stdGaussianPi ι`. -/
theorem integrable_prod_of_abs_le_const_add_sum_abs {ι κ 𝕜 : Type*} [Fintype ι]
    [NormedCommRing 𝕜] [NormOneClass 𝕜] {s : Finset κ} {φ : κ → (ι → ℝ) → 𝕜}
    (hmeas : ∀ i ∈ s, AEStronglyMeasurable (φ i) (stdGaussianPi ι))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ i ∈ s, ∀ x : ι → ℝ, ‖φ i x‖ ≤ A + B * ∑ j, |x j|) :
    Integrable (fun x : ι → ℝ ↦ ∏ i ∈ s, φ i x) (stdGaussianPi ι) := by
  refine ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := ι) B).const_mul
    ((Nat.factorial s.card : ℝ) * Real.exp A)).mono'
    (Finset.aestronglyMeasurable_fun_prod s hmeas) (ae_of_all _ fun x ↦ ?_)
  have hs_nn : 0 ≤ ∑ j : ι, |x j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlin_nn : 0 ≤ A + B * ∑ j : ι, |x j| := by positivity
  have hpow : (A + B * ∑ j : ι, |x j|) ^ s.card ≤
      (Nat.factorial s.card : ℝ) * Real.exp (A + B * ∑ j : ι, |x j|) :=
    (div_le_iff₀' (by positivity)).mp
      (Real.pow_div_factorial_le_exp (A + B * ∑ j : ι, |x j|) hlin_nn s.card)
  calc
    ‖∏ i ∈ s, φ i x‖ ≤ ∏ i ∈ s, ‖φ i x‖ := Finset.norm_prod_le s fun i ↦ φ i x
    _ ≤ ∏ _i ∈ s, (A + B * ∑ j, |x j|) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ hb i hi x
    _ = (A + B * ∑ j, |x j|) ^ s.card := Finset.prod_const _
    _ ≤ (Nat.factorial s.card : ℝ) * Real.exp (A + B * ∑ j, |x j|) := hpow
    _ = (Nat.factorial s.card : ℝ) * Real.exp A * Real.exp (B * ∑ j, |x j|) := by
          rw [Real.exp_add, mul_assoc]

private lemma sum_dite_mem_eq_subtype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (g : S → ℝ) :
    (∑ j : ι, if hj : j ∈ S then g ⟨j, hj⟩ else 0) = ∑ j : S, g j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzero :
      ∑ j ∈ Finset.univ.filter (· ∉ S), (if hj : j ∈ S then g ⟨j, hj⟩ else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro _ _ _ _ h
    exact congrArg Subtype.val h
  · intro b _
    exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
  · intro j hj
    simp [(Finset.mem_filter.mp hj).2]

private lemma sum_abs_updateFinset_le {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (x₀ : ι → ℝ) (y : S → ℝ) :
    ∑ j : ι, |Function.updateFinset x₀ S y j| ≤ (∑ j : ι, |x₀ j|) + ∑ j : S, |y j| := by
  have hpt : ∀ j : ι,
      |Function.updateFinset x₀ S y j| ≤ |x₀ j| + if hj : j ∈ S then |y ⟨j, hj⟩| else 0 :=
    fun j ↦ by by_cases hj : j ∈ S <;> simp [Function.updateFinset_def, hj]
  calc
    ∑ j : ι, |Function.updateFinset x₀ S y j|
        ≤ ∑ j : ι, (|x₀ j| + if hj : j ∈ S then |y ⟨j, hj⟩| else 0) :=
          Finset.sum_le_sum fun j _ ↦ hpt j
    _ = (∑ j : ι, |x₀ j|) + ∑ j : ι, (if hj : j ∈ S then |y ⟨j, hj⟩| else 0) :=
          Finset.sum_add_distrib
    _ = (∑ j : ι, |x₀ j|) + ∑ j : S, |y j| := by
          rw [sum_dite_mem_eq_subtype S fun j ↦ |y j|]

/-- Any finite product of strongly measurable functions on `ι → ℝ` growing at most linearly in
`∑ j, |x j|` is integrable on every coordinate-slice `Function.updateFinset x₀ S` under
`stdGaussianPi S`. -/
theorem integrable_prod_updateFinset_of_abs_le_const_add_sum_abs {ι κ 𝕜 : Type*}
    [Fintype ι] [DecidableEq ι] [NormedCommRing 𝕜] [NormOneClass 𝕜]
    {s : Finset κ} {φ : κ → (ι → ℝ) → 𝕜}
    (hmeas : ∀ i ∈ s, StronglyMeasurable (φ i)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : ∀ i ∈ s, ∀ x : ι → ℝ, ‖φ i x‖ ≤ A + B * ∑ j, |x j|)
    (S : Finset ι) (x₀ : ι → ℝ) :
    Integrable (fun y : S → ℝ ↦ ∏ i ∈ s, φ i (Function.updateFinset x₀ S y))
      (stdGaussianPi S) := by
  have hm : ∀ i ∈ s, AEStronglyMeasurable (fun y : S → ℝ ↦
      φ i (Function.updateFinset x₀ S y)) (stdGaussianPi S) := fun i hi ↦
    ((hmeas i hi).comp_measurable measurable_updateFinset).aestronglyMeasurable
  have hsum_nn : 0 ≤ ∑ j : ι, |x₀ j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  refine integrable_prod_of_abs_le_const_add_sum_abs hm
    (A := A + B * ∑ j : ι, |x₀ j|) (B := B) (by positivity) hB fun i hi y ↦ ?_
  calc
    ‖φ i (Function.updateFinset x₀ S y)‖
        ≤ A + B * ∑ j : ι, |Function.updateFinset x₀ S y j| :=
          hb i hi (Function.updateFinset x₀ S y)
    _ ≤ A + B * ((∑ j : ι, |x₀ j|) + ∑ j : S, |y j|) := by
          gcongr
          exact sum_abs_updateFinset_le S x₀ y
    _ = (A + B * ∑ j : ι, |x₀ j|) + B * ∑ j : S, |y j| := by ring

end GaussianIntegrability

section IsOneLipschitzL1Gaussian

variable {ι : Type*} [Fintype ι]

/-- Any `IsOneLipschitzL1` function satisfies `‖φ x‖ ≤ ‖φ 0‖ + ∑ j, |x j|`. -/
theorem IsOneLipschitzL1.norm_le_norm_zero_add_sum_abs {φ : (ι → ℝ) → ℂ}
    (hφ : IsOneLipschitzL1 φ) (x : ι → ℝ) :
    ‖φ x‖ ≤ ‖φ 0‖ + ∑ j, |x j| := by
  calc
    ‖φ x‖ = ‖(φ x - φ 0) + φ 0‖ := by abel_nf
    _ ≤ ‖φ x - φ 0‖ + ‖φ 0‖ := norm_add_le _ _
    _ ≤ (∑ j, |x j|) + ‖φ 0‖ :=
          add_le_add (by simpa using (isOneLipschitzL1_iff _).mp hφ x 0) le_rfl
    _ = ‖φ 0‖ + ∑ j, |x j| := add_comm _ _

/-- Restricting an `IsOneLipschitzL1` function to a coordinate slice
`Function.updateFinset x₀ S` preserves `IsOneLipschitzL1` on `S → ℝ`. -/
theorem IsOneLipschitzL1.comp_updateFinset [DecidableEq ι] {φ : (ι → ℝ) → ℂ}
    (hφ : IsOneLipschitzL1 φ) (S : Finset ι) (x₀ : ι → ℝ) :
    IsOneLipschitzL1 (fun y : S → ℝ ↦ φ (Function.updateFinset x₀ S y)) := by
  rw [isOneLipschitzL1_iff]
  intro y₁ y₂
  refine ((isOneLipschitzL1_iff _).mp hφ _ _).trans_eq ?_
  calc
    ∑ j : ι, |Function.updateFinset x₀ S y₁ j - Function.updateFinset x₀ S y₂ j|
        = ∑ j : ι, if hj : j ∈ S then |y₁ ⟨j, hj⟩ - y₂ ⟨j, hj⟩| else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            by_cases hj : j ∈ S <;> simp [Function.updateFinset_def, hj]
    _ = ∑ j : S, |y₁ j - y₂ j| := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
          have hzero : ∑ j ∈ Finset.univ.filter (· ∉ S),
              (if hj : j ∈ S then |y₁ ⟨j, hj⟩ - y₂ ⟨j, hj⟩| else 0) = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
          · intro _ _ _ _ h; exact congrArg Subtype.val h
          · intro b _; exact ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, rfl⟩
          · intro j hj; simp [(Finset.mem_filter.mp hj).2]

/-- Exponential `x ↦ exp (z * φ x)` of an `IsOneLipschitzL1` function is integrable under
`stdGaussianPi ι`. -/
theorem IsOneLipschitzL1.integrable_exp_mul_stdGaussianPi {φ : (ι → ℝ) → ℂ}
    (hφ : IsOneLipschitzL1 φ) (z : ℂ) :
    Integrable (fun x : ι → ℝ ↦ Complex.exp (z * φ x)) (stdGaussianPi ι) := by
  refine ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := ι) ‖z‖).const_mul
    (Real.exp (‖z‖ * ‖φ 0‖))).mono'
    (Complex.continuous_exp.comp (continuous_const.mul hφ.continuous)).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  calc
    (z * φ x).re ≤ ‖z * φ x‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖φ x‖ := norm_mul _ _
    _ ≤ ‖z‖ * (‖φ 0‖ + ∑ j, |x j|) :=
          mul_le_mul_of_nonneg_left (hφ.norm_le_norm_zero_add_sum_abs x) (norm_nonneg _)
    _ = ‖z‖ * ‖φ 0‖ + ‖z‖ * ∑ j, |x j| := by ring

/-- Slice exponential `y ↦ exp (z * φ (updateFinset x₀ S y))` of an `IsOneLipschitzL1` function
is integrable under `stdGaussianPi S`. -/
theorem IsOneLipschitzL1.integrable_exp_mul_updateFinset_stdGaussianPi [DecidableEq ι]
    {φ : (ι → ℝ) → ℂ} (hφ : IsOneLipschitzL1 φ) (z : ℂ) (S : Finset ι) (x₀ : ι → ℝ) :
    Integrable (fun y : S → ℝ ↦ Complex.exp (z * φ (Function.updateFinset x₀ S y)))
      (stdGaussianPi S) :=
  (hφ.comp_updateFinset S x₀).integrable_exp_mul_stdGaussianPi z

/-- Exponential `x ↦ exp (z * ∑ i ∈ s, φ i x)` of a finite sum of `IsOneLipschitzL1` functions
is integrable under `stdGaussianPi ι`. -/
theorem IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi {κ : Type*} {s : Finset κ}
    {φ : κ → (ι → ℝ) → ℂ} (hφ : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) (z : ℂ) :
    Integrable (fun x : ι → ℝ ↦ Complex.exp (z * ∑ i ∈ s, φ i x)) (stdGaussianPi ι) := by
  have hcont : Continuous (fun x : ι → ℝ ↦ Complex.exp (z * ∑ i ∈ s, φ i x)) :=
    Complex.continuous_exp.comp
      (continuous_const.mul (continuous_finsetSum s fun i hi ↦ (hφ i hi).continuous))
  let C : ℝ := ∑ i ∈ s, ‖φ i 0‖
  refine ((integrable_exp_mul_sum_abs_stdGaussianPi (ι := ι)
    (‖z‖ * (s.card : ℝ))).const_mul (Real.exp (‖z‖ * C))).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Complex.norm_exp, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hsum_le : ‖∑ i ∈ s, φ i x‖ ≤ C + (s.card : ℝ) * ∑ j, |x j| := by
    calc
      ‖∑ i ∈ s, φ i x‖ ≤ ∑ i ∈ s, ‖φ i x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ s, (‖φ i 0‖ + ∑ j, |x j|) :=
            Finset.sum_le_sum fun i hi ↦ (hφ i hi).norm_le_norm_zero_add_sum_abs x
      _ = C + (s.card : ℝ) * ∑ j, |x j| := by
            simp [C, Finset.sum_add_distrib, nsmul_eq_mul]
  calc
    (z * ∑ i ∈ s, φ i x).re ≤ ‖z * ∑ i ∈ s, φ i x‖ := Complex.re_le_norm _
    _ = ‖z‖ * ‖∑ i ∈ s, φ i x‖ := norm_mul _ _
    _ ≤ ‖z‖ * (C + (s.card : ℝ) * ∑ j, |x j|) :=
          mul_le_mul_of_nonneg_left hsum_le (norm_nonneg _)
    _ = ‖z‖ * C + ‖z‖ * (s.card : ℝ) * ∑ j, |x j| := by ring

/-- Slice exponential `y ↦ exp (z * ∑ i ∈ s, φ i (updateFinset x₀ S y))` of a finite sum of
`IsOneLipschitzL1` functions is integrable under `stdGaussianPi S`. -/
theorem IsOneLipschitzL1.integrable_exp_mul_sum_updateFinset_stdGaussianPi [DecidableEq ι]
    {κ : Type*} {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ} (hφ : ∀ i ∈ s, IsOneLipschitzL1 (φ i))
    (z : ℂ) (S : Finset ι) (x₀ : ι → ℝ) :
    Integrable
      (fun y : S → ℝ ↦ Complex.exp (z * ∑ i ∈ s, φ i (Function.updateFinset x₀ S y)))
      (stdGaussianPi S) :=
  IsOneLipschitzL1.integrable_exp_mul_sum_stdGaussianPi
    (fun i hi ↦ (hφ i hi).comp_updateFinset S x₀) z

/-- Any finite product of `IsOneLipschitzL1` functions is integrable under `stdGaussianPi ι`. -/
theorem IsOneLipschitzL1.integrable_finset_prod_stdGaussianPi {κ : Type*} {s : Finset κ}
    {φ : κ → (ι → ℝ) → ℂ} (hφ : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) :
    Integrable (fun x : ι → ℝ ↦ ∏ i ∈ s, φ i x) (stdGaussianPi ι) := by
  let A : ℝ := ∑ i ∈ s, ‖φ i 0‖
  refine integrable_prod_of_abs_le_const_add_sum_abs
    (fun i hi ↦ (hφ i hi).continuous.aestronglyMeasurable) (A := A) (B := 1)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one fun i hi x ↦ ?_
  have hle : ‖φ i 0‖ ≤ A :=
    Finset.single_le_sum (f := fun j ↦ ‖φ j 0‖) (fun _ _ ↦ norm_nonneg _) hi
  calc
    ‖φ i x‖ ≤ ‖φ i 0‖ + ∑ j, |x j| := (hφ i hi).norm_le_norm_zero_add_sum_abs x
    _ ≤ A + 1 * ∑ j, |x j| := by linarith

/-- Any finite product of `IsOneLipschitzL1` functions is integrable on every coordinate-slice
`Function.updateFinset x₀ S` under `stdGaussianPi S`. -/
theorem IsOneLipschitzL1.integrable_finset_prod_updateFinset_stdGaussianPi [DecidableEq ι]
    {κ : Type*} {s : Finset κ} {φ : κ → (ι → ℝ) → ℂ}
    (hφ : ∀ i ∈ s, IsOneLipschitzL1 (φ i)) (S : Finset ι) (x₀ : ι → ℝ) :
    Integrable (fun y : S → ℝ ↦ ∏ i ∈ s, φ i (Function.updateFinset x₀ S y))
      (stdGaussianPi S) := by
  let A : ℝ := ∑ i ∈ s, ‖φ i 0‖
  refine integrable_prod_updateFinset_of_abs_le_const_add_sum_abs
    (fun i hi ↦ (hφ i hi).continuous.stronglyMeasurable) (A := A) (B := 1)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one (fun i hi x ↦ ?_) S x₀
  have hle : ‖φ i 0‖ ≤ A :=
    Finset.single_le_sum (f := fun j ↦ ‖φ j 0‖) (fun _ _ ↦ norm_nonneg _) hi
  calc
    ‖φ i x‖ ≤ ‖φ i 0‖ + ∑ j, |x j| := (hφ i hi).norm_le_norm_zero_add_sum_abs x
    _ ≤ A + 1 * ∑ j, |x j| := by linarith

end IsOneLipschitzL1Gaussian

end Papers.arxiv_2406_04179
