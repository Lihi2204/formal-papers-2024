module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yewei Xu, Qin Li, "Forward-Euler
   time-discretization for Wasserstein gradient flows can be wrong", arXiv:2406.08209 (v1),
   https://arxiv.org/abs/2406.08209v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2406_08209.ForwardEuler
public import TauCeti.Analysis.GradientFlow.GeodesicConvex
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Geodesic.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Cost.Quadratic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoltzmannEntropy
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.DisplacementConvexity
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Example 2: Forward-Euler Iterates and Loss of Regularity via Derivative Consumption

This module formalizes Example 2 and Proposition 2 from Section 3.2
of Xu and Li (`arXiv:2406.08209v1`), showing how Forward-Euler discretization of the 1D
Kullback–Leibler Wasserstein gradient flow toward `N(0, 1)` loses `W^{1,1}_{loc}(ℝ)` regularity
at the very first step despite starting from a Lipschitz log-density and a `1`-geodesically convex
energy:

1. **Target potential and initial density**: defines `example2TargetPotential`
   `U(x) = x^2 / 2 + log √(2π)` (whose Gibbs measure is `ProbabilityTheory.gaussianReal 0 1`),
   the piecewise quadratic/linear initial potential `example2InitPotential` `V_0`, the normalizing
   constant `example2NormalizingConst` `D_0 = √(2π) erf(1 / √2) + 2 / √e`, and proves that
   `example2InitDensity` integrates to `1` on `ℝ`.
2. **`1`-geodesic convexity and unique minimizer**: proves that `klEnergy example2TargetPotential`
   is `1`-geodesically convex along McCann displacement interpolations on
   `TauCeti.WassersteinSpace 2 ℝ` and attains its unique global minimum `0` at `N(0, 1)`.
3. **Closed-form Forward-Euler iterates and step-1 jump discontinuity**: defines the recursive
   parameter sequences `(a_k, b_k, c_k)` and piecewise symmetric density `example2IterDensity h k`,
   proves by induction via `map_withDensity_eq_of_branches_1d` that the Forward-Euler pushforward
   sequence `example2IterMeasure h k` has density `example2IterDensity h k` for every `k : ℕ` when
   `h k ∈ (0, 1)`, and proves that at `k = 1` the density develops jump discontinuities at `±1`,
   leaving `W^{1,1}_{loc}(ℝ)` and the domain of the metric slope and Wasserstein subdifferential.

## Main declarations

* `Papers.arxiv_2406_08209.example2TargetPotential`,
  `Papers.arxiv_2406_08209.example2InitPotential`,
  `Papers.arxiv_2406_08209.example2NormalizingConst`,
  `Papers.arxiv_2406_08209.example2InitDensity`: Example 2 target potential, initial potential,
  normalizing constant `D_0`, and normalized initial probability density `p_0`.
* `Papers.arxiv_2406_08209.gibbsMeasure_example2TargetPotential_eq_gaussianReal`:
  identification of `gibbsMeasure example2TargetPotential` with
  `ProbabilityTheory.gaussianReal 0 1`.
* `Papers.arxiv_2406_08209.example2_klEnergy_geodesicallyConvex`,
  `Papers.arxiv_2406_08209.klEnergy_example2TargetPotential_eq_zero_iff`: `1`-geodesic convexity
  and unique minimizer characterization (Bullet 1 of Proposition 2).
* `Papers.arxiv_2406_08209.example2CoeffA`, `Papers.arxiv_2406_08209.example2CoeffB`,
  `Papers.arxiv_2406_08209.example2CoeffC`, `Papers.arxiv_2406_08209.example2IterDensity`,
  `Papers.arxiv_2406_08209.example2IterMeasure`: recursive iterate parameters, closed-form
  piecewise densities `p_k`, and Forward-Euler pushforward measures `ρ_k`.
* `Papers.arxiv_2406_08209.example2IterMeasure_eq_withDensity`: inductive closed-form density
  formula for all `k : ℕ` (Bullet 3 of Proposition 2).
* `Papers.arxiv_2406_08209.example2Step1_discontinuous_and_not_in_domain`: jump discontinuity of
  `p_1` at `±1`, absence of weak derivative, infinite descending slope, and empty Wasserstein
  subdifferential (Bullet 2 of Proposition 2).
* `Papers.arxiv_2406_08209.example2_proposition2`: combined statement of Proposition 2.

## Source correspondence

* `main.tex` (`arXiv:2406.08209v1`), Section 3.2:
  * `\label{eqn:FE_rho_ex2}`, and Proposition 2.

## Formalization Notes

* In `main.tex` (Section 3.2, line 251), the target potential is
  written `U(x) = x^2 / 2 + \ln(2\sqrt{\pi})`. Because `\int_{\mathbb{R}} e^{-x^2/2}\,dx =
  \sqrt{2\pi}`, the normalized Gaussian potential is `x^2 / 2 + \ln(\sqrt{2\pi})`, used in
  `example2TargetPotential` and documented in `README.md#formalization-notes`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology TopologicalSpace
open scoped ENNReal NNReal ContDiff RealInnerProductSpace
namespace Papers.arxiv_2406_08209

/-! ### Target Potential, Normalizing Constant, and Initial Density -/

section PotentialsAndInitialDensity

/-- Target potential `U(x) = x^2 / 2 + log √(2π)` for Example 2 (`N(0, 1)` Gibbs potential). -/
def example2TargetPotential (x : ℝ) : ℝ :=
  x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `example2TargetPotential`. -/
theorem example2TargetPotential_def :
    example2TargetPotential = fun x : ℝ ↦ x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := rfl

/-- Pointwise evaluation of `example2TargetPotential`. -/
@[simp]
theorem example2TargetPotential_apply (x : ℝ) :
    example2TargetPotential x = x ^ 2 / 2 + Real.log (Real.sqrt (2 * Real.pi)) := rfl

/-- Initial potential `V_0(x) = x^2 / 2` on `(-1, 1)` and `|x| - 1 / 2` otherwise. -/
def example2InitPotential (x : ℝ) : ℝ :=
  if |x| < 1 then x ^ 2 / 2 else |x| - 1 / 2

/-- Definitional unfolding of `example2InitPotential`. -/
theorem example2InitPotential_def :
    example2InitPotential = fun x : ℝ ↦ if |x| < 1 then x ^ 2 / 2 else |x| - 1 / 2 := rfl

/-- Pointwise evaluation of `example2InitPotential`. -/
@[simp]
theorem example2InitPotential_apply (x : ℝ) :
    example2InitPotential x = if |x| < 1 then x ^ 2 / 2 else |x| - 1 / 2 := rfl

/-- Normalizing constant `D_0 = √(2π) erf(1 / √2) + 2 / √e`. -/
def example2NormalizingConst : ℝ :=
  Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (1 / Real.sqrt 2) + 2 / Real.sqrt (Real.exp 1)

/-- Definitional unfolding of `example2NormalizingConst`. -/
theorem example2NormalizingConst_def :
    example2NormalizingConst =
      Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (1 / Real.sqrt 2) +
        2 / Real.sqrt (Real.exp 1) := rfl

/-- Initial probability density `p_0(x) = D_0⁻¹ exp(-V_0(x))`. -/
def example2InitDensity (x : ℝ) : ℝ :=
  example2NormalizingConst⁻¹ * Real.exp (-example2InitPotential x)

/-- Definitional unfolding of `example2InitDensity`. -/
theorem example2InitDensity_def :
    example2InitDensity =
      fun x : ℝ ↦ example2NormalizingConst⁻¹ * Real.exp (-example2InitPotential x) := rfl

/-- Pointwise evaluation of `example2InitDensity`. -/
@[simp]
theorem example2InitDensity_apply (x : ℝ) :
    example2InitDensity x = example2NormalizingConst⁻¹ * Real.exp (-example2InitPotential x) := rfl

private lemma hasDerivAt_example2TargetPotential (x : ℝ) :
    HasDerivAt example2TargetPotential x x := by
  rw [example2TargetPotential_def]
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) ((2 * x ^ (2 - 1)) / 2) x :=
    (hasDerivAt_pow 2 x).div_const 2
  have h2 : (2 * x ^ (2 - 1)) / 2 = x := by simp
  rw [h2] at h1
  exact h1.add_const (Real.log (Real.sqrt (2 * Real.pi)))

private lemma deriv_example2TargetPotential (x : ℝ) :
    deriv example2TargetPotential x = x :=
  (hasDerivAt_example2TargetPotential x).deriv

private lemma contDiff_example2TargetPotential :
    ContDiff ℝ 2 example2TargetPotential := by
  rw [example2TargetPotential_def]
  fun_prop

private lemma exp_neg_example2TargetPotential_eq_gaussianPDFReal (x : ℝ) :
    Real.exp (-example2TargetPotential x) = ProbabilityTheory.gaussianPDFReal 0 1 x := by
  rw [example2TargetPotential_apply, ProbabilityTheory.gaussianPDFReal_def]
  have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rw [neg_add, Real.exp_add, Real.exp_neg (Real.log _), Real.exp_log hsqrt]
  simp only [NNReal.coe_one, mul_one, sub_zero]
  have harg : -(x ^ 2 / 2) = -x ^ 2 / 2 := by ring
  rw [harg, div_eq_mul_inv, mul_comm]

private lemma integrable_exp_neg_example2TargetPotential :
    Integrable (fun x : ℝ ↦ Real.exp (-example2TargetPotential x)) volume := by
  simp_rw [exp_neg_example2TargetPotential_eq_gaussianPDFReal]
  exact ProbabilityTheory.integrable_gaussianPDFReal 0 1

private lemma integral_exp_neg_example2TargetPotential :
    ∫ x : ℝ, Real.exp (-example2TargetPotential x) = 1 := by
  simp_rw [exp_neg_example2TargetPotential_eq_gaussianPDFReal]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero

/-- The Gibbs reference measure `gibbsMeasure example2TargetPotential` coincides with the standard
normal distribution `N(0, 1)`. -/
theorem gibbsMeasure_example2TargetPotential_eq_gaussianReal :
    gibbsMeasure example2TargetPotential = ProbabilityTheory.gaussianReal 0 1 := by
  rw [gibbsMeasure_def, Measure.tilted, ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [integral_exp_neg_example2TargetPotential, div_one,
    exp_neg_example2TargetPotential_eq_gaussianPDFReal, ProbabilityTheory.gaussianPDF_def]

/-- Positivity of the normalizing constant `D_0 > 0`. -/
theorem example2NormalizingConst_pos : 0 < example2NormalizingConst := by
  rw [example2NormalizingConst_def]
  have h1 : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have h2 : 0 < TauCeti.Real.erf (1 / Real.sqrt 2) := TauCeti.Real.erf_pos (by positivity)
  have h3 : 0 < 2 / Real.sqrt (Real.exp 1) := by positivity
  linarith [mul_pos h1 h2]

/-- Positivity of the initial density `p_0(x) > 0` for every `x : ℝ`. -/
theorem example2InitDensity_pos (x : ℝ) : 0 < example2InitDensity x := by
  rw [example2InitDensity_apply]
  exact mul_pos (inv_pos.2 example2NormalizingConst_pos) (Real.exp_pos _)

/-- Nonnegativity of the initial density `0 ≤ p_0(x)` for every `x : ℝ`. -/
theorem example2InitDensity_nonneg (x : ℝ) : 0 ≤ example2InitDensity x :=
  (example2InitDensity_pos x).le

private lemma continuous_example2InitPotential : Continuous example2InitPotential := by
  rw [example2InitPotential_def]
  refine continuous_if (fun x hx ↦ ?_) (by fun_prop)
    (by fun_prop : Continuous fun x : ℝ ↦ |x| - 1 / 2).continuousOn
  have hcl : |x| ≤ 1 := (isClosed_le continuous_abs continuous_const).closure_subset_iff.2
    (fun _ hy ↦ le_of_lt hy) hx.1
  have hnot : ¬ (|x| < 1) := fun hlt ↦
    hx.2 (mem_interior_iff_mem_nhds.2 ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt))
  have h1 : |x| = 1 := le_antisymm hcl (not_lt.1 hnot)
  have hsq : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  rw [hsq, h1]
  norm_num

private lemma integrableOn_exp_neg_initPotential_Ioi :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x)) (Ioi 1) volume := by
  have hbase : IntegrableOn (fun x : ℝ ↦ Real.exp (1 / 2) * Real.exp (-x)) (Ioi 1) volume :=
    (integrableOn_exp_neg_Ioi 1).const_mul (Real.exp (1 / 2))
  refine hbase.congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  have hx1 : 1 < x := hx
  dsimp only
  rw [example2InitPotential_apply]
  split_ifs with habs
  · linarith [(abs_lt.1 habs).2]
  · rw [abs_of_pos (zero_lt_one.trans hx1)]
    have harg : -(x - 1 / 2) = 1 / 2 + -x := by ring
    rw [harg, Real.exp_add]

private lemma integrableOn_exp_neg_initPotential_Iic :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x)) (Iic (-1)) volume := by
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
    ext x
    simp only [mem_preimage, mem_Ioi, mem_Iio, lt_neg]
  have h1 :
      IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential (-x))) (Iio (-1)) volume := by
    rw [← hpre]
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 integrableOn_exp_neg_initPotential_Ioi
  have hioi : IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x)) (Iio (-1)) volume := by
    refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
    simp only [example2InitPotential_apply, abs_neg, neg_sq]
  exact hioi.congr_set_ae (Iio_ae_eq_Iic (a := (-1 : ℝ))).symm

private lemma integrable_exp_neg_initPotential :
    Integrable (fun x : ℝ ↦ Real.exp (-example2InitPotential x)) volume := by
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x))
      (Ioc (-1) 1) volume :=
    (Real.continuous_exp.comp continuous_example2InitPotential.neg).integrableOn_Ioc
  have hunion : Iic (-1 : ℝ) ∪ Ioc (-1) 1 = Iic 1 := Iic_union_Ioc_eq_Iic (by norm_num)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)), ← hunion]
  exact (integrableOn_exp_neg_initPotential_Iic.union hIoc).union
    integrableOn_exp_neg_initPotential_Ioi

/-- Integrability of the initial density `example2InitDensity` with respect to Lebesgue measure. -/
theorem example2InitDensity_integrable :
    Integrable example2InitDensity volume := by
  rw [example2InitDensity_def]
  exact integrable_exp_neg_initPotential.const_mul _

private lemma integral_exp_neg_initPotential_Ioi :
    ∫ x : ℝ in Ioi 1, Real.exp (-example2InitPotential x) = 1 / Real.sqrt (Real.exp 1) := by
  have heq : EqOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x))
      (fun x : ℝ ↦ Real.exp (1 / 2) * Real.exp (-x)) (Ioi 1) := by
    intro x hx
    have hx1 : 1 < x := hx
    dsimp only
    rw [example2InitPotential_apply]
    split_ifs with habs
    · linarith [(abs_lt.1 habs).2]
    · rw [abs_of_pos (zero_lt_one.trans hx1)]
      have harg : -(x - 1 / 2) = 1 / 2 + -x := by ring
      rw [harg, Real.exp_add]
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul, integral_exp_neg_Ioi 1]
  have h1 : Real.exp (1 / 2) * Real.exp (-1) = Real.exp (-(1 / 2)) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-(1 / 2)) = 1 / Real.sqrt (Real.exp 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, Real.exp_neg, one_div]
    ring_nf
  rw [h1, h2]

private lemma integral_exp_neg_initPotential_Iic :
    ∫ x : ℝ in Iic (-1), Real.exp (-example2InitPotential x) = 1 / Real.sqrt (Real.exp 1) := by
  have heven : ∀ x : ℝ, example2InitPotential (-x) = example2InitPotential x := fun x ↦ by
    simp [example2InitPotential_apply, abs_neg]
  have hcomp := integral_comp_neg_Iic (-1 : ℝ) (fun x : ℝ ↦ Real.exp (-example2InitPotential x))
  simp only [neg_neg, heven] at hcomp
  linarith [hcomp, integral_exp_neg_initPotential_Ioi]

private lemma integral_exp_neg_initPotential_Ioc :
    ∫ x : ℝ in Ioc (-1) 1, Real.exp (-example2InitPotential x) =
      Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (1 / Real.sqrt 2) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have heq : EqOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x))
      (fun x : ℝ ↦ Real.sqrt (2 * Real.pi) * ProbabilityTheory.gaussianPDFReal 0 1 x)
      (Ioo (-1) 1) := by
    intro x hx
    have habs : |x| < 1 := abs_lt.2 ⟨hx.1, hx.2⟩
    dsimp only
    rw [example2InitPotential_apply, ite_eq_left_iff.mpr (fun hn ↦ False.elim (hn habs)),
      ProbabilityTheory.gaussianPDFReal_def]
    have hsqrt : 0 < Real.sqrt (2 * Real.pi) := by positivity
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul]
    congr 1
    ring
  have hae : ∀ᵐ x ∂volume, x ∈ uIoc (-1 : ℝ) 1 →
      Real.exp (-example2InitPotential x) =
        Real.sqrt (2 * Real.pi) * ProbabilityTheory.gaussianPDFReal 0 1 x := by
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [hne1] with x hx1 hx
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
    exact heq ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_const_mul,
    TauCeti.Probability.intervalIntegral_gaussianPDFReal 0 (-1) 1]
  simp only [NNReal.coe_one, mul_one, sub_zero, neg_div, TauCeti.Real.erf_neg]
  ring

/-- The initial density `example2InitDensity` integrates to `1` over `ℝ`. -/
theorem example2InitDensity_integral_eq_one :
    ∫ x : ℝ, example2InitDensity x = 1 := by
  rw [example2InitDensity_def, integral_const_mul]
  have hIoc : IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x))
      (Ioc (-1) 1) volume :=
    integrable_exp_neg_initPotential.integrableOn
  have hunion : Iic (-1 : ℝ) ∪ Ioc (-1) 1 = Iic 1 := Iic_union_Ioc_eq_Iic (by norm_num)
  have hIic1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-example2InitPotential x)) (Iic 1) volume :=
    hunion ▸ integrableOn_exp_neg_initPotential_Iic.union hIoc
  have h1 : ∫ x : ℝ, Real.exp (-example2InitPotential x) =
      (∫ x : ℝ in Iic (-1), Real.exp (-example2InitPotential x)) +
        (∫ x : ℝ in Ioc (-1) 1, Real.exp (-example2InitPotential x)) +
        (∫ x : ℝ in Ioi 1, Real.exp (-example2InitPotential x)) := by
    rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      integrableOn_exp_neg_initPotential_Iic hIoc]
    simp_rw [hunion]
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hIic1
      integrableOn_exp_neg_initPotential_Ioi, Iic_union_Ioi, setIntegral_univ]
  rw [h1, integral_exp_neg_initPotential_Iic, integral_exp_neg_initPotential_Ioc,
    integral_exp_neg_initPotential_Ioi]
  have hconst : 1 / Real.sqrt (Real.exp 1) +
      Real.sqrt (2 * Real.pi) * TauCeti.Real.erf (1 / Real.sqrt 2) +
      1 / Real.sqrt (Real.exp 1) = example2NormalizingConst := by
    rw [example2NormalizingConst_def]
    ring
  rw [hconst, inv_mul_cancel₀ example2NormalizingConst_pos.ne']

end PotentialsAndInitialDensity

/-! ### Bullet 1 of Proposition 2: `1`-Geodesic Convexity and Unique Minimizer `N(0, 1)` -/

section GeodesicConvexityAndMinimizer

private lemma hasFiniteMoment_gaussianReal_zero_one :
    TauCeti.HasFiniteMoment 2 (ProbabilityTheory.gaussianReal 0 1) := by
  rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) ENNReal.ofNat_ne_top (0 : ℝ)]
  have heq : (fun y : ℝ ↦ edist (0 : ℝ) y ^ (2 : ℝ≥0∞).toReal) =
      fun y : ℝ ↦ ENNReal.ofReal (y ^ 2) := by
    ext y
    simp only [ENNReal.toReal_ofNat, edist_dist, Real.dist_eq, zero_sub, abs_neg, ENNReal.rpow_two]
    conv_lhs => rw [sq, ← ENNReal.ofReal_mul (abs_nonneg y), ← sq, sq_abs]
  rw [heq, ← ofReal_integral_eq_lintegral_ofReal (TauCeti.integrable_pow_gaussianReal 0 1 2)
    (Eventually.of_forall fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_ne_top

/-- The standard normal distribution `N(0, 1)` as an element of `TauCeti.WassersteinSpace 2 ℝ`. -/
def gaussianWasserstein2 : TauCeti.WassersteinSpace 2 ℝ :=
  TauCeti.WassersteinSpace.mk (ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure
    (by simpa using hasFiniteMoment_gaussianReal_zero_one)

/-- Definitional unfolding of `gaussianWasserstein2`. -/
theorem gaussianWasserstein2_def :
    gaussianWasserstein2 =
      TauCeti.WassersteinSpace.mk (ProbabilityTheory.gaussianReal 0 1).toProbabilityMeasure
        (by simpa using hasFiniteMoment_gaussianReal_zero_one) := rfl

/-- Underlying measure of `gaussianWasserstein2` is `ProbabilityTheory.gaussianReal 0 1`. -/
@[simp]
theorem coe_gaussianWasserstein2 :
    ((gaussianWasserstein2 : ProbabilityMeasure ℝ) : Measure ℝ) =
      ProbabilityTheory.gaussianReal 0 1 := by
  simp [gaussianWasserstein2_def]

private lemma volume_tilted_add_const (f : ℝ → ℝ) (c : ℝ) :
    (volume : Measure ℝ).tilted (fun x ↦ f x + c) = (volume : Measure ℝ).tilted f := by
  simp only [Measure.tilted, Real.exp_add, integral_mul_const]
  refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [mul_div_mul_right _ _ (Real.exp_pos c).ne']

private lemma integrable_exp_neg_half_dist_sq :
    Integrable (fun x : ℝ ↦ Real.exp (-(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal))) volume := by
  have heq : (fun x : ℝ ↦ Real.exp (-(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal))) =
      fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) := by
    ext x
    simp [ENNReal.toReal_ofNat]
  rw [heq]
  exact integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)

private lemma integral_exp_neg_half_dist_sq :
    ∫ x : ℝ, Real.exp (-(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal)) ∂volume =
      Real.sqrt (2 * Real.pi) := by
  have heq : (fun x : ℝ ↦ Real.exp (-(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal))) =
      fun x : ℝ ↦ Real.exp (-(1 / 2) * x ^ 2) := by
    ext x
    simp [ENNReal.toReal_ofNat]
  rw [heq, integral_gaussian (1 / 2)]
  congr 1
  ring

private lemma klEnergy_example2TargetPotential_eq (ξ : TauCeti.WassersteinSpace 2 ℝ) :
    klEnergy example2TargetPotential ξ =
      TauCeti.boltzmannEntropy volume ((ξ : ProbabilityMeasure ℝ) : Measure ℝ) +
        TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 2 / 2)
          ((ξ : ProbabilityMeasure ℝ) : Measure ℝ) +
        ((Real.log (Real.sqrt (2 * Real.pi)) : ℝ) : EReal) := by
  set mξ : Measure ℝ := ((ξ : ProbabilityMeasure ℝ) : Measure ℝ)
  have htilt : gibbsMeasure example2TargetPotential =
      (volume : Measure ℝ).tilted
        (fun x ↦ -(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal)) := by
    rw [gibbsMeasure_def]
    have hfun : (fun x : ℝ ↦ -example2TargetPotential x) =
        fun x : ℝ ↦ -(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal) +
          (-Real.log (Real.sqrt (2 * Real.pi))) := by
      ext x
      simp [example2TargetPotential_apply, sq_abs]
      ring
    rw [hfun, volume_tilted_add_const]
  have hboltz := TauCeti.WassersteinSpace.boltzmannEntropy_eq_klDiv_tilted_add
    integrable_exp_neg_half_dist_sq ξ
  rw [integral_exp_neg_half_dist_sq] at hboltz
  have hkl : (InformationTheory.klDiv mξ
      ((volume : Measure ℝ).tilted
        fun x ↦ -(1 / 2 * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal)) : EReal) =
      klEnergy example2TargetPotential ξ := by
    rw [klEnergy_def, htilt]
  rw [hkl] at hboltz
  have hhalf_eq : (fun x : ℝ ↦ x ^ 2 / 2) =
      fun x : ℝ ↦ (1 / 2) * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal := by
    ext x
    simp [ENNReal.toReal_ofNat]
    ring
  have hpot_int : Integrable (fun x : ℝ ↦ x ^ 2 / 2) mξ := by
    rw [hhalf_eq]
    exact (TauCeti.WassersteinSpace.integrable_dist_rpow ξ (0 : ℝ)).const_mul (1 / 2)
  have hpot : TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 2 / 2) mξ =
      ((1 / 2 * ∫ x, dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal ∂mξ : ℝ) : EReal) := by
    rw [TauCeti.potentialEnergy_of_integrable hpot_int, hhalf_eq, integral_const_mul]
  rw [hboltz, hpot, add_assoc, add_assoc, ← EReal.coe_add, ← EReal.coe_add]
  have hzero : (-(1 / 2 * ∫ x, dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal ∂mξ) -
      Real.log (Real.sqrt (2 * Real.pi))) +
      (1 / 2 * ∫ x, dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal ∂mξ +
        Real.log (Real.sqrt (2 * Real.pi))) = 0 := by ring
  rw [hzero, EReal.coe_zero, add_zero]

private lemma strongConvexOn_half_sq :
    StrongConvexOn univ (1 : ℝ) (fun x : ℝ ↦ x ^ 2 / 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have ha' : a = 1 - b := by linarith
  subst ha'
  nlinarith [sq_nonneg (x - y), mul_nonneg hb (sub_nonneg.2 (by linarith : b ≤ 1))]

/-- **Proposition 2 (Bullet 1a)**: `klEnergy example2TargetPotential` is `1`-geodesically convex
along McCann displacement interpolations on `TauCeti.WassersteinSpace 2 ℝ`. -/
theorem example2_klEnergy_geodesicallyConvex
    {μ ν : TauCeti.WassersteinSpace 2 ℝ}
    (hμ : ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume) :
    ∃ γ : ℝ → TauCeti.WassersteinSpace 2 ℝ,
      TauCeti.IsGeodesicSegment γ μ ν ∧
        TauCeti.ConvexAlong 1 (klEnergy example2TargetPotential) γ := by
  obtain ⟨u, hconv, -, hbot, hdiff, hT, hiff, -⟩ :=
    TauCeti.exists_isKantorovichOptimalTransportMap_gradient hμ
      (TauCeti.transportCost_norm_sub_sq_div_two_ne_top μ ν)
  set G : ℝ → ℝ := gradient fun x : ℝ ↦ (u x).toReal
  set π : Measure (ℝ × ℝ) := TauCeti.graphPlan G ((μ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hopt := (TauCeti.isOptimalCoupling_edist_rpow_iff measurable_edist two_ne_zero
    ENNReal.ofNat_ne_top).1 (TauCeti.isOptimalCoupling_edist_rpow_two_of_norm_sub_sq_div_two
      ((hiff π).2 rfl))
  obtain ⟨γ, hγ, hγlaw⟩ :=
    TauCeti.WassersteinSpace.exists_isGeodesicSegment_map_smul_add_smul hopt.1 hopt.2
  have hG : Measurable fun x : ℝ ↦ (x, G x) :=
    measurable_id'.prodMk (TauCeti.measurable_gradient _)
  have hν : ((ν : ProbabilityMeasure ℝ) : Measure ℝ) =
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ).map G :=
    hT.toHasLaw.map_eq.symm
  have hμD : ∀ᵐ x ∂((μ : ProbabilityMeasure ℝ) : Measure ℝ), x ∈ interior {x | u x ≠ ⊤} :=
    hdiff.mono fun x hx ↦ mem_interior_iff_mem_nhds.2 hx.1
  have hboltz_conv : TauCeti.ConvexAlong 0
      (fun ξ : TauCeti.WassersteinSpace 2 ℝ ↦
        TauCeti.boltzmannEntropy volume ((ξ : ProbabilityMeasure ℝ) : Measure ℝ)) γ := by
    refine hγ.convexAlong_iff.2 fun t ht ↦ ?_
    simp_rw [TauCeti.boltzmannEntropy_def]
    have hU0 : (0 : ℝ) * Real.log 0 = 0 := by simp
    have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    have hfun_eq : EqOn (fun s : ℝ ↦ s ^ Module.finrank ℝ ℝ *
        ((s ^ Module.finrank ℝ ℝ)⁻¹ * Real.log (s ^ Module.finrank ℝ ℝ)⁻¹))
        (fun s : ℝ ↦ -Real.log s) (Ioi 0) := by
      intro s hs
      dsimp only
      rw [hfin, pow_one, mul_inv_cancel_left₀ (mem_Ioi.1 hs).ne', Real.log_inv]
    have hc : ConvexOn ℝ (Ioi 0) (fun s : ℝ ↦ s ^ Module.finrank ℝ ℝ *
        ((s ^ Module.finrank ℝ ℝ)⁻¹ * Real.log (s ^ Module.finrank ℝ ℝ)⁻¹)) :=
      ConvexOn.congr (StrictConcaveOn.neg strictConcaveOn_log_Ioi).convexOn hfun_eq.symm
    have ha : AntitoneOn (fun s : ℝ ↦ s ^ Module.finrank ℝ ℝ *
        ((s ^ Module.finrank ℝ ℝ)⁻¹ * Real.log (s ^ Module.finrank ℝ ℝ)⁻¹)) (Ioi 0) := by
      intro x hx y hy hxy
      rw [hfun_eq hx, hfun_eq hy]
      exact neg_le_neg (Real.log_le_log hx hxy)
    have h0_ne : TauCeti.internalEnergy (fun r : ℝ ↦ r * Real.log r) volume
        ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊥ := by
      rw [← TauCeti.boltzmannEntropy_def]
      exact TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot integrable_exp_neg_half_dist_sq μ
    have h1_ne : TauCeti.internalEnergy (fun r : ℝ ↦ r * Real.log r) volume
        ((ν : ProbabilityMeasure ℝ) : Measure ℝ) ≠ ⊥ := by
      rw [← TauCeti.boltzmannEntropy_def]
      exact TauCeti.WassersteinSpace.boltzmannEntropy_ne_bot integrable_exp_neg_half_dist_sq ν
    rw [hγlaw t ht,
      show π = TauCeti.graphPlan G ((μ : ProbabilityMeasure ℝ) : Measure ℝ) from rfl,
      TauCeti.graphPlan_def, Measure.map_map (by fun_prop) hG]
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
    simpa [hν, Function.comp_def] using TauCeti.internalEnergy_map_smul_add_smul_gradient_le
      volume hU0 hc ha hconv hbot hμ hμD h0_ne (hν ▸ h1_ne) ht
  have hpot_conv : TauCeti.ConvexAlong 1
      (fun ξ : TauCeti.WassersteinSpace 2 ℝ ↦
        TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 2 / 2)
          ((ξ : ProbabilityMeasure ℝ) : Measure ℝ)) γ := by
    refine hγ.convexAlong_iff.2 fun t ht ↦ ?_
    have hVAB : ∀ x : ℝ, -(0 + 0 * ‖x‖ ^ 2) ≤ x ^ 2 / 2 := fun x ↦ by
      simp only [zero_mul, add_zero, neg_zero]
      positivity
    have h0_pot : TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 2 / 2) π.fst ≠ ⊥ := by
      rw [hopt.1.fst_eq]
      exact TauCeti.potentialEnergy_ne_bot_of_hasFiniteMoment
        (TauCeti.WassersteinSpace.hasFiniteMoment μ) hVAB
    have h1_pot : TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 2 / 2) π.snd ≠ ⊥ := by
      rw [hopt.1.snd_eq]
      exact TauCeti.potentialEnergy_ne_bot_of_hasFiniteMoment
        (TauCeti.WassersteinSpace.hasFiniteMoment ν) hVAB
    have hπ_int : Integrable (fun z : ℝ × ℝ ↦ ‖z.1 - z.2‖ ^ 2) π :=
      TauCeti.integrable_norm_sub_sq_of_hasFiniteMoment
        (hopt.1.fst_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment μ)
        (hopt.1.snd_eq ▸ TauCeti.WassersteinSpace.hasFiniteMoment ν)
    have hπ_dist : ∫ z : ℝ × ℝ, ‖z.1 - z.2‖ ^ 2 ∂π = dist μ ν ^ 2 := by
      have hlint : ∫⁻ z : ℝ × ℝ, ENNReal.ofReal (‖z.1 - z.2‖ ^ 2) ∂π =
          ENNReal.ofReal (dist μ ν ^ 2) := by
        have hcost := hopt.2
        have hcost_sq : ∫⁻ z : ℝ × ℝ, edist z.1 z.2 ^ 2 ∂π =
            ENNReal.ofReal (dist μ ν ^ 2) := by
          have h1 := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) hcost
          rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofNat_ne_top
            (by fun_prop), ENNReal.toReal_ofNat, one_div,
            ENNReal.rpow_inv_rpow (by norm_num)] at h1
          simp only [eNorm_eq_self, ENNReal.rpow_two] at h1
          rw [h1, TauCeti.WassersteinSpace.dist_def]
          conv_rhs =>
            rw [sq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
              ← TauCeti.WassersteinSpace.edist_def,
              ENNReal.ofReal_toReal (edist_lt_top μ ν).ne, ← sq]
          rw [TauCeti.WassersteinSpace.edist_def]
        have heq_lint : (fun z : ℝ × ℝ ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2)) =
            fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ 2 := by
          ext z
          simp only [edist_dist, Real.norm_eq_abs, Real.dist_eq]
          exact ENNReal.ofReal_pow (abs_nonneg _) 2
        rw [heq_lint, hcost_sq]
      rw [← ofReal_integral_eq_lintegral_ofReal hπ_int (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)] at hlint
      exact hlint
    rw [hγlaw t ht]
    have hstep :=
      strongConvexOn_half_sq.potentialEnergy_map_le (by fun_prop) h0_pot h1_pot hπ_int ht
    rwa [hopt.1.fst_eq, hopt.1.snd_eq, hπ_dist] at hstep
  have hconst_conv : TauCeti.ConvexAlong 0
      (fun _ : TauCeti.WassersteinSpace 2 ℝ ↦
        ((Real.log (Real.sqrt (2 * Real.pi)) : ℝ) : EReal)) γ := by
    refine hγ.convexAlong_iff.2 fun t ht ↦ ?_
    simp only [zero_div, zero_mul, EReal.coe_zero, sub_zero]
    rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_le_coe_iff.2 (by ring_nf; exact le_rfl)
  refine ⟨γ, hγ, ?_⟩
  have hsum := (hboltz_conv.add hpot_conv).add hconst_conv
  convert hsum using 1
  · ring
  · ext ξ
    exact klEnergy_example2TargetPotential_eq ξ

/-- **Proposition 2 (Bullet 1b)**: `klEnergy example2TargetPotential` vanishes at `N(0, 1)`. -/
theorem klEnergy_example2TargetPotential_gaussianWasserstein2 :
    klEnergy example2TargetPotential gaussianWasserstein2 = 0 := by
  rw [klEnergy_def, coe_gaussianWasserstein2, gibbsMeasure_example2TargetPotential_eq_gaussianReal,
    InformationTheory.klDiv_self, EReal.coe_ennreal_zero]

/-- **Proposition 2 (Bullet 1c)**: `klEnergy example2TargetPotential` is everywhere nonnegative. -/
theorem klEnergy_example2TargetPotential_nonneg (μ : TauCeti.WassersteinSpace 2 ℝ) :
    0 ≤ klEnergy example2TargetPotential μ := by
  rw [klEnergy_def]
  exact EReal.coe_ennreal_nonneg _

/-- **Proposition 2 (Bullet 1d)**: `N(0, 1)` is the unique minimizer of
`klEnergy example2TargetPotential` on `TauCeti.WassersteinSpace 2 ℝ`. -/
theorem klEnergy_example2TargetPotential_eq_zero_iff (μ : TauCeti.WassersteinSpace 2 ℝ) :
    klEnergy example2TargetPotential μ = 0 ↔
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = ProbabilityTheory.gaussianReal 0 1 := by
  rw [klEnergy_def, gibbsMeasure_example2TargetPotential_eq_gaussianReal,
    EReal.coe_ennreal_eq_zero, InformationTheory.klDiv_eq_zero_iff]

end GeodesicConvexityAndMinimizer

/-! ### Bullet 3 of Proposition 2: Recursive Parameters, Piecewise Densities, and Pushforwards -/

section IterateSequence

/-- Exponential slope sequence `a_k` for Example 2 (`a_0 = 1`, `a_{k+1} = a_k / (1 - h_k)`). -/
def example2CoeffA (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => example2CoeffA h k / (1 - h k)

/-- Initial tail-slope coefficient `a_0 = 1`. -/
@[simp] theorem example2CoeffA_zero (h : ℕ → ℝ) : example2CoeffA h 0 = 1 := rfl

/-- Recursive step `a_{k+1} = a_k / (1 - h_k)` for the tail-slope coefficient. -/
@[simp] theorem example2CoeffA_succ (h : ℕ → ℝ) (k : ℕ) :
    example2CoeffA h (k + 1) = example2CoeffA h k / (1 - h k) := rfl

/-- Log-amplitude sequence `b_k` for Example 2
(`b_0 = 1 / 2 - log D_0`, `b_{k+1} = b_k + a_k^2 h_k / (1 - h_k) - log(1 - h_k)`). -/
def example2CoeffB (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1 / 2 - Real.log example2NormalizingConst
  | k + 1 =>
      example2CoeffB h k + (example2CoeffA h k) ^ 2 * h k / (1 - h k) - Real.log (1 - h k)

/-- Initial log-amplitude `b_0 = 1 / 2 - log D_0`. -/
@[simp] theorem example2CoeffB_zero (h : ℕ → ℝ) :
    example2CoeffB h 0 = 1 / 2 - Real.log example2NormalizingConst := rfl

/-- Recursive step `b_{k+1} = b_k + a_k^2 h_k / (1 - h_k) - log(1 - h_k)`. -/
@[simp] theorem example2CoeffB_succ (h : ℕ → ℝ) (k : ℕ) :
    example2CoeffB h (k + 1) =
      example2CoeffB h k + (example2CoeffA h k) ^ 2 * h k / (1 - h k) - Real.log (1 - h k) := rfl

/-- Support-gap threshold sequence `c_k` for Example 2
(`c_0 = 1`, `c_{k+1} = (1 - h_k) c_k + a_k h_k`). -/
def example2CoeffC (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => (1 - h k) * example2CoeffC h k + example2CoeffA h k * h k

/-- Initial support-gap threshold `c_0 = 1`. -/
@[simp] theorem example2CoeffC_zero (h : ℕ → ℝ) : example2CoeffC h 0 = 1 := rfl

/-- Recursive step `c_{k+1} = (1 - h_k) c_k + a_k h_k`. -/
@[simp] theorem example2CoeffC_succ (h : ℕ → ℝ) (k : ℕ) :
    example2CoeffC h (k + 1) = (1 - h k) * example2CoeffC h k + example2CoeffA h k * h k := rfl

/-- Closed-form symmetric piecewise density `p_k` at iterate `k`. -/
def example2IterDensity (h : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  if |x| < 1 then example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2)
  else if |x| < example2CoeffC h k then 0
  else Real.exp (-example2CoeffA h k * |x| + example2CoeffB h k)

/-- Definitional unfolding of `example2IterDensity`. -/
theorem example2IterDensity_def (h : ℕ → ℝ) (k : ℕ) :
    example2IterDensity h k = fun x : ℝ ↦
      if |x| < 1 then example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2)
      else if |x| < example2CoeffC h k then 0
      else Real.exp (-example2CoeffA h k * |x| + example2CoeffB h k) := rfl

/-- Evenness of `example2IterDensity h k`. -/
@[simp] theorem example2IterDensity_neg (h : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    example2IterDensity h k (-x) = example2IterDensity h k x := by
  simp [example2IterDensity_def, abs_neg]

/-- Piecewise evaluation of `example2IterDensity` matching `\label{eqn:def_pk_ex2}`. -/
theorem example2IterDensity_apply (h : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    example2IterDensity h k x =
      if 0 ≤ x then
        (if x < 1 then example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2)
         else if x < example2CoeffC h k then 0
         else Real.exp (-example2CoeffA h k * x + example2CoeffB h k))
      else example2IterDensity h k (-x) := by
  by_cases hx : 0 ≤ x
  · simp [example2IterDensity_def, hx, abs_of_nonneg hx]
  · simp [example2IterDensity_def, hx]

/-- Forward-Euler pushforward measure sequence `ρ_k`, initialized at
`ρ_0 = p_0 dx` and updated via `ρ_{k+1} = (T_k)_♯ ρ_k` with `V_k(z) = -log p_k(z)`. -/
def example2IterMeasure (h : ℕ → ℝ) : ℕ → Measure ℝ
  | 0 => volume.withDensity (fun x ↦ ENNReal.ofReal (example2InitDensity x))
  | k + 1 =>
      forwardEulerPushforward (h k) example2TargetPotential
        (fun z ↦ -Real.log (example2IterDensity h k z)) (example2IterMeasure h k)

/-- Initial measure `ρ_0 = p_0 dx`. -/
@[simp] theorem example2IterMeasure_zero (h : ℕ → ℝ) :
    example2IterMeasure h 0 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (example2InitDensity x)) := rfl

/-- Forward-Euler recursion `ρ_{k+1} = (T_k)_♯ ρ_k`. -/
@[simp] theorem example2IterMeasure_succ (h : ℕ → ℝ) (k : ℕ) :
    example2IterMeasure h (k + 1) =
      forwardEulerPushforward (h k) example2TargetPotential
        (fun z ↦ -Real.log (example2IterDensity h k z)) (example2IterMeasure h k) := rfl

/-- Lower bound `1 ≤ a_k` when `h k ∈ (0, 1)`. -/
theorem one_le_example2CoeffA {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    1 ≤ example2CoeffA h k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [example2CoeffA_succ, le_div_iff₀ (sub_pos.2 (hh k).2)]
    linarith [(hh k).1]

/-- Lower bound `1 ≤ c_k` when `h k ∈ (0, 1)`. -/
theorem one_le_example2CoeffC {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    1 ≤ example2CoeffC h k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [example2CoeffC_succ]
    have ha : 1 ≤ example2CoeffA h k := one_le_example2CoeffA hh k
    have h1 : 0 ≤ 1 - h k := sub_nonneg.2 (hh k).2.le
    have h2 : 0 ≤ h k := (hh k).1.le
    nlinarith

private lemma example2IterDensity_nonneg (h : ℕ → ℝ) (k : ℕ) (x : ℝ) :
    0 ≤ example2IterDensity h k x := by
  rw [example2IterDensity_def]
  dsimp only
  split_ifs
  · exact mul_nonneg (inv_nonneg.2 example2NormalizingConst_pos.le) (Real.exp_pos _).le
  · exact le_rfl
  · exact (Real.exp_pos _).le

private lemma measurable_example2IterDensity (h : ℕ → ℝ) (k : ℕ) :
    Measurable (example2IterDensity h k) := by
  rw [example2IterDensity_def]
  exact Measurable.ite (measurableSet_lt measurable_norm measurable_const) (by fun_prop)
    (Measurable.ite (measurableSet_lt measurable_norm measurable_const)
      measurable_const (by fun_prop))

private lemma example2IterDensity_zero_eq_init (h : ℕ → ℝ) (x : ℝ) :
    example2IterDensity h 0 x = example2InitDensity x := by
  rw [example2IterDensity_def, example2InitDensity_apply, example2InitPotential_apply,
    example2CoeffA_zero, example2CoeffB_zero, example2CoeffC_zero]
  dsimp only
  split_ifs with hlt
  · congr 2; ring
  · have harg : -1 * |x| + (1 / 2 - Real.log example2NormalizingConst) =
        -Real.log example2NormalizingConst + -(|x| - 1 / 2) := by ring
    rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log example2NormalizingConst_pos]

private lemma example2IterDensity_eq_of_lt_neg_c {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) {x : ℝ} (hx : x < -example2CoeffC h k) :
    example2IterDensity h k x = Real.exp (example2CoeffA h k * x + example2CoeffB h k) := by
  have hc : 1 ≤ example2CoeffC h k := one_le_example2CoeffC hh k
  have habs : |x| = -x := abs_of_neg (by linarith)
  dsimp only [example2IterDensity]
  split_ifs <;> try linarith
  rw [habs]
  ring_nf

private lemma example2IterDensity_eq_of_mem_Ioo_neg_c_neg_one {h : ℕ → ℝ} (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-example2CoeffC h k) (-1)) :
    example2IterDensity h k x = 0 := by
  have habs : |x| = -x := abs_of_neg (by linarith [hx.2])
  dsimp only [example2IterDensity]
  split_ifs <;> linarith [hx.1, hx.2]

private lemma example2IterDensity_eq_of_mem_Ioo_neg_one_one (h : ℕ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo (-1) 1) :
    example2IterDensity h k x = example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2) := by
  have habs : |x| < 1 := abs_lt.2 ⟨hx.1, hx.2⟩
  dsimp only [example2IterDensity]
  split_ifs
  rfl

private lemma example2IterDensity_eq_of_mem_Ioo_one_c {h : ℕ → ℝ} (k : ℕ) {x : ℝ}
    (hx : x ∈ Ioo 1 (example2CoeffC h k)) :
    example2IterDensity h k x = 0 := by
  have habs : |x| = x := abs_of_pos (zero_lt_one.trans hx.1)
  dsimp only [example2IterDensity]
  split_ifs <;> linarith [hx.1, hx.2]

private lemma example2IterDensity_eq_of_gt_c {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) {x : ℝ} (hx : example2CoeffC h k < x) :
    example2IterDensity h k x = Real.exp (-example2CoeffA h k * x + example2CoeffB h k) := by
  have hc : 1 ≤ example2CoeffC h k := one_le_example2CoeffC hh k
  have habs : |x| = x := abs_of_pos (by linarith)
  dsimp only [example2IterDensity]
  split_ifs <;> try linarith
  rw [habs]

private lemma measurable_forwardEulerStepMap_iter {h : ℕ → ℝ} (k : ℕ) :
    Measurable (forwardEulerStepMap (h k) example2TargetPotential
      (fun z ↦ -Real.log (example2IterDensity h k z))) := by
  have heq : forwardEulerStepMap (h k) example2TargetPotential
      (fun z ↦ -Real.log (example2IterDensity h k z)) =
      fun x : ℝ ↦ x - h k * (deriv example2TargetPotential x -
        deriv (fun z ↦ -Real.log (example2IterDensity h k z)) x) :=
    funext (forwardEulerStepMap_real (h k) example2TargetPotential _)
  rw [heq]
  have hdU : Measurable (deriv example2TargetPotential) := by
    have : deriv example2TargetPotential = id := funext deriv_example2TargetPotential
    rw [this]
    exact measurable_id
  exact measurable_id.sub (measurable_const.mul (hdU.sub (measurable_deriv _)))

private lemma forwardEulerStepMap_iter_branches {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) :
    let T : ℝ → ℝ := forwardEulerStepMap (h k) example2TargetPotential
      (fun z ↦ -Real.log (example2IterDensity h k z))
    (∀ x ∈ Iio (-example2CoeffC h k), T x = (1 - h k) * x - example2CoeffA h k * h k) ∧
      (∀ x ∈ Ioo (-example2CoeffC h k) (-1), T x = (1 - h k) * x) ∧
      (∀ x ∈ Ioo (-1 : ℝ) 1, T x = x) ∧
      (∀ x ∈ Ioo 1 (example2CoeffC h k), T x = (1 - h k) * x) ∧
      (∀ x ∈ Ioi (example2CoeffC h k), T x = (1 - h k) * x + example2CoeffA h k * h k) := by
  set hk : ℝ := h k
  set ak : ℝ := example2CoeffA h k
  set bk : ℝ := example2CoeffB h k
  set ck : ℝ := example2CoeffC h k
  set V : ℝ → ℝ := fun z ↦ -Real.log (example2IterDensity h k z)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hV_eq : EqOn V (fun t ↦ -ak * t - bk) (Iio (-ck)) := fun t ht ↦ by
      dsimp only [V]
      rw [example2IterDensity_eq_of_lt_neg_c hh k ht, Real.log_exp]
      ring
    have hdV : deriv V x = -ak :=
      (((hasDerivAt_id x).const_mul (-ak) |>.sub_const bk |>.congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hx) hV_eq)).deriv).trans (by simp)
    rw [forwardEulerStepMap_real, deriv_example2TargetPotential, hdV]
    ring
  · intro x hx
    have hV_eq : EqOn V (fun _ ↦ 0) (Ioo (-ck) (-1)) := fun t ht ↦ by
      dsimp only [V]
      rw [example2IterDensity_eq_of_mem_Ioo_neg_c_neg_one k ht, Real.log_zero, neg_zero]
    have hdV : deriv V x = 0 :=
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hV_eq)).deriv
    rw [forwardEulerStepMap_real, deriv_example2TargetPotential, hdV]
    ring
  · intro x hx
    have hV_eq : EqOn V (fun t ↦ Real.log example2NormalizingConst + t ^ 2 / 2) (Ioo (-1) 1) :=
      fun t ht ↦ by
        dsimp only [V]
        rw [example2IterDensity_eq_of_mem_Ioo_neg_one_one h k ht,
          Real.log_mul (inv_ne_zero example2NormalizingConst_pos.ne') (Real.exp_pos _).ne',
          Real.log_inv, Real.log_exp]
        ring
    have hdV : deriv V x = x := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log example2NormalizingConst + t ^ 2 / 2) x x := by
        convert (hasDerivAt_const x (Real.log example2NormalizingConst)).add
          ((hasDerivAt_pow 2 x).div_const 2) using 1
        ring
      exact (hd1.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hV_eq)).deriv
    rw [forwardEulerStepMap_real, deriv_example2TargetPotential, hdV]
    ring
  · intro x hx
    have hV_eq : EqOn V (fun _ ↦ 0) (Ioo 1 ck) := fun t ht ↦ by
      dsimp only [V]
      rw [example2IterDensity_eq_of_mem_Ioo_one_c k ht, Real.log_zero, neg_zero]
    have hdV : deriv V x = 0 :=
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hV_eq)).deriv
    rw [forwardEulerStepMap_real, deriv_example2TargetPotential, hdV]
    ring
  · intro x hx
    have hV_eq : EqOn V (fun t ↦ ak * t - bk) (Ioi ck) := fun t ht ↦ by
      dsimp only [V]
      rw [example2IterDensity_eq_of_gt_c hh k ht, Real.log_exp]
      ring
    have hdV : deriv V x = ak :=
      (((hasDerivAt_id x).const_mul ak |>.sub_const bk |>.congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx) hV_eq)).deriv).trans (by simp)
    rw [forwardEulerStepMap_real, deriv_example2TargetPotential, hdV]
    ring

private def example2BranchSet (ck : ℝ) : Fin 5 → Set ℝ
  | 0 => Iio (-ck)
  | 1 => Ioo (-ck) (-1)
  | 2 => Ioo (-1) 1
  | 3 => Ioo 1 ck
  | 4 => Ioi ck

private lemma measurableSet_example2BranchSet (ck : ℝ) (i : Fin 5) :
    MeasurableSet (example2BranchSet ck i) := by
  fin_cases i <;> simp [example2BranchSet, measurableSet_Iio, measurableSet_Ioo, measurableSet_Ioi]

private lemma pairwise_disjoint_example2BranchSet {ck : ℝ} (hck : 1 ≤ ck) :
    Pairwise fun i j : Fin 5 ↦ Disjoint (example2BranchSet ck i) (example2BranchSet ck j) := by
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd rfl hij
    | exact disjoint_left.2 fun x hx1 hx2 ↦ by
        simp only [example2BranchSet, mem_Iio, mem_Ioo, mem_Ioi] at hx1 hx2
        linarith

private lemma volume_compl_iUnion_example2BranchSet (ck : ℝ) :
    volume (⋃ i : Fin 5, example2BranchSet ck i)ᶜ = 0 := by
  have hsub : (⋃ i : Fin 5, example2BranchSet ck i)ᶜ ⊆ ({-ck, -1, 1, ck} : Set ℝ) := by
    intro x hx
    simp only [mem_compl_iff, mem_iUnion, not_exists] at hx
    by_contra hmem
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hmem
    obtain ⟨hne0, hne1, hne2, hne3⟩ := hmem
    rcases lt_trichotomy x (-ck) with h0 | rfl | hg0
    · exact hx 0 h0
    · exact hne0 rfl
    · rcases lt_trichotomy x (-1) with h1 | rfl | hg1
      · exact hx 1 ⟨hg0, h1⟩
      · exact hne1 rfl
      · rcases lt_trichotomy x 1 with h2 | rfl | hg2
        · exact hx 2 ⟨hg1, h2⟩
        · exact hne2 rfl
        · rcases lt_trichotomy x ck with h3 | rfl | hg3
          · exact hx 3 ⟨hg2, h3⟩
          · exact hne3 rfl
          · exact hx 4 hg3
  exact measure_mono_null hsub
    ((Set.toFinite ({-ck, -1, 1, ck} : Set ℝ)).measure_zero (μ := volume))

private lemma forwardEulerPushforward_iter_density_ae {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) :
    let hk : ℝ := h k
    let ak : ℝ := example2CoeffA h k
    let ck1 : ℝ := example2CoeffC h (k + 1)
    let inv : Fin 5 → ℝ → ℝ := fun i y ↦
      if i.1 = 0 then (y + ak * hk) / (1 - hk)
      else if i.1 = 2 then y
      else if i.1 = 4 then (y - ak * hk) / (1 - hk)
      else y / (1 - hk)
    let T' : Fin 5 → ℝ → ℝ := fun i _ ↦ if i.1 = 2 then 1 else 1 - hk
    ∀ᵐ y ∂volume,
      (Iio (-ck1)).indicator (fun z ↦ example2IterDensity h k (inv 0 z) / |T' 0 (inv 0 z)|) y +
        ((Ioo (-1 : ℝ) 1).indicator
          (fun z ↦ example2IterDensity h k (inv 2 z) / |T' 2 (inv 2 z)|) y +
          (Ioi ck1).indicator
            (fun z ↦ example2IterDensity h k (inv 4 z) / |T' 4 (inv 4 z)|) y) =
        example2IterDensity h (k + 1) y := by
  intro hk ak ck1 inv T'
  have h1hk : 0 < 1 - hk := sub_pos.2 (hh k).2
  set bk : ℝ := example2CoeffB h k
  set ck : ℝ := example2CoeffC h k
  have hck1_eq : ck1 = (1 - hk) * ck + ak * hk := rfl
  have hck1 : 1 ≤ ck1 := one_le_example2CoeffC hh (k + 1)
  have hae : ∀ᵐ y ∂volume, y ∉ ({-ck1, -1, 1, ck1} : Set ℝ) := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.toFinite ({-ck1, -1, 1, ck1} : Set ℝ)).measure_zero (μ := volume)
  filter_upwards [hae] with y hy
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
  obtain ⟨hy_nck, hy_n1, hy_1, hy_ck⟩ := hy
  by_cases h0 : y < -ck1
  · have h2 : y ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.1]
    have h4 : y ∉ Ioi ck1 := fun h ↦ by linarith [mem_Ioi.1 h]
    rw [indicator_of_mem h0, indicator_of_notMem h2, indicator_of_notMem h4]
    simp only [inv, T', Fin.val_zero, Nat.reduceEqDiff, ↓reduceIte, abs_of_pos h1hk, add_zero]
    have hinv_lt : (y + ak * hk) / (1 - hk) < -ck := by
      rw [div_lt_iff₀ h1hk]
      linarith
    have hdiv : Real.exp (ak * ((y + ak * hk) / (1 - hk)) + bk) / (1 - hk) =
        Real.exp (ak * ((y + ak * hk) / (1 - hk)) + bk + -Real.log (1 - hk)) := by
      rw [Real.exp_add (ak * ((y + ak * hk) / (1 - hk)) + bk),
        Real.exp_neg, Real.exp_log h1hk, div_eq_mul_inv]
    have hexp_eq : ak * ((y + ak * hk) / (1 - hk)) + bk + -Real.log (1 - hk) =
        example2CoeffA h (k + 1) * y + example2CoeffB h (k + 1) := by
      rw [example2CoeffA_succ, example2CoeffB_succ]
      dsimp [ak, bk, hk]
      field_simp [h1hk.ne']
      ring
    rw [example2IterDensity_eq_of_lt_neg_c hh k hinv_lt,
      example2IterDensity_eq_of_lt_neg_c hh (k + 1) h0]
    dsimp only [ak, bk, ck, ck1, hk] at hdiv hexp_eq ⊢
    rw [hdiv, hexp_eq]
  · have hy_ge_nck : -ck1 < y := lt_of_le_of_ne (not_lt.1 h0) (Ne.symm hy_nck)
    by_cases h1 : y < -1
    · have h2 : y ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.1]
      have h4 : y ∉ Ioi ck1 := fun h ↦ by linarith [mem_Ioi.1 h]
      rw [indicator_of_notMem h0,
        example2IterDensity_eq_of_mem_Ioo_neg_c_neg_one (k + 1) ⟨hy_ge_nck, h1⟩,
        indicator_of_notMem h2, indicator_of_notMem h4]
      simp
    · have hy_gt_n1 : -1 < y := lt_of_le_of_ne (not_lt.1 h1) (Ne.symm hy_n1)
      by_cases h2 : y < 1
      · have h4 : y ∉ Ioi ck1 := fun h ↦ by linarith [mem_Ioi.1 h]
        rw [indicator_of_notMem h0, indicator_of_mem (⟨hy_gt_n1, h2⟩ : y ∈ Ioo (-1) 1),
          indicator_of_notMem h4]
        simp only [inv, T', Fin.val_two, Nat.reduceEqDiff, ↓reduceIte, abs_one, div_one,
          zero_add, add_zero]
        rw [example2IterDensity_eq_of_mem_Ioo_neg_one_one h k ⟨hy_gt_n1, h2⟩,
          example2IterDensity_eq_of_mem_Ioo_neg_one_one h (k + 1) ⟨hy_gt_n1, h2⟩]
      · have hy_gt_1 : 1 < y := lt_of_le_of_ne (not_lt.1 h2) (Ne.symm hy_1)
        by_cases h3 : y < ck1
        · have h2' : y ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.2]
          have h4 : y ∉ Ioi ck1 := fun h ↦ by linarith [mem_Ioi.1 h]
          rw [indicator_of_notMem h0, indicator_of_notMem h2', indicator_of_notMem h4,
            example2IterDensity_eq_of_mem_Ioo_one_c (k + 1) ⟨hy_gt_1, h3⟩]
          simp
        · have hy_gt_ck : ck1 < y := lt_of_le_of_ne (not_lt.1 h3) (Ne.symm hy_ck)
          have h2' : y ∉ Ioo (-1 : ℝ) 1 := fun h ↦ by linarith [h.2]
          rw [indicator_of_notMem h0, indicator_of_notMem h2',
            indicator_of_mem (hy_gt_ck : y ∈ Ioi ck1)]
          norm_num [inv, T', abs_of_pos h1hk]
          have hinv_gt : ck < (y - ak * hk) / (1 - hk) := by
            rw [lt_div_iff₀ h1hk]
            linarith
          have hdiv : Real.exp (-ak * ((y - ak * hk) / (1 - hk)) + bk) / (1 - hk) =
              Real.exp (-ak * ((y - ak * hk) / (1 - hk)) + bk + -Real.log (1 - hk)) := by
            rw [Real.exp_add (-ak * ((y - ak * hk) / (1 - hk)) + bk),
              Real.exp_neg, Real.exp_log h1hk, div_eq_mul_inv]
          have hexp_eq : -ak * ((y - ak * hk) / (1 - hk)) + bk + -Real.log (1 - hk) =
              -example2CoeffA h (k + 1) * y + example2CoeffB h (k + 1) := by
            rw [example2CoeffA_succ, example2CoeffB_succ]
            dsimp [ak, bk, hk]
            field_simp [h1hk.ne']
            ring
          rw [example2IterDensity_eq_of_gt_c hh k hinv_gt,
            example2IterDensity_eq_of_gt_c hh (k + 1) hy_gt_ck]
          dsimp only [ak, bk, ck, ck1, hk] at hdiv hexp_eq ⊢
          rw [hdiv, hexp_eq]

private lemma forwardEulerPushforward_iter_eq {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1)
    (k : ℕ) :
    forwardEulerPushforward (h k) example2TargetPotential
      (fun z ↦ -Real.log (example2IterDensity h k z))
      (volume.withDensity (fun x ↦ ENNReal.ofReal (example2IterDensity h k x))) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (example2IterDensity h (k + 1) y)) := by
  rw [forwardEulerPushforward_def]
  set hk : ℝ := h k
  have h1hk : 0 < 1 - hk := sub_pos.2 (hh k).2
  set ak : ℝ := example2CoeffA h k
  set ck : ℝ := example2CoeffC h k
  set ck1 : ℝ := example2CoeffC h (k + 1)
  have hck1_eq : ck1 = (1 - hk) * ck + ak * hk := rfl
  let T : ℝ → ℝ := forwardEulerStepMap (h k) example2TargetPotential
    (fun z ↦ -Real.log (example2IterDensity h k z))
  obtain ⟨hT_branch0, hT_branch1, hT_branch2, hT_branch3, hT_branch4⟩ :
      (∀ x ∈ Iio (-ck), T x = (1 - hk) * x - ak * hk) ∧
        (∀ x ∈ Ioo (-ck) (-1), T x = (1 - hk) * x) ∧
        (∀ x ∈ Ioo (-1 : ℝ) 1, T x = x) ∧
        (∀ x ∈ Ioo 1 ck, T x = (1 - hk) * x) ∧
        (∀ x ∈ Ioi ck, T x = (1 - hk) * x + ak * hk) :=
    forwardEulerStepMap_iter_branches hh k
  let T' : Fin 5 → ℝ → ℝ := fun i _ ↦ if i.1 = 2 then 1 else 1 - hk
  let inv : Fin 5 → ℝ → ℝ := fun i y ↦
    if i.1 = 0 then (y + ak * hk) / (1 - hk)
    else if i.1 = 2 then y
    else if i.1 = 4 then (y - ak * hk) / (1 - hk)
    else y / (1 - hk)
  have hT'_meas : ∀ i : Fin 5, Measurable (T' i) := fun i ↦ by
    fin_cases i <;> exact measurable_const
  have hT_deriv : ∀ i : Fin 5, ∀ x ∈ example2BranchSet ck i,
      HasDerivWithinAt T (T' i x) (example2BranchSet ck i) x := by
    intro i x hx
    fin_cases i
    · exact (((hasDerivAt_id x).const_mul (1 - hk) |>.sub_const (ak * hk)).congr_of_eventuallyEq
        (eventually_of_mem (Iio_mem_nhds hx) hT_branch0)).hasDerivWithinAt.congr_deriv
          (by simp [T'])
    · exact (((hasDerivAt_id x).const_mul (1 - hk)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hT_branch1)).hasDerivWithinAt.congr_deriv
          (by simp [T'])
    · exact ((hasDerivAt_id x).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hT_branch2)).hasDerivWithinAt
    · exact (((hasDerivAt_id x).const_mul (1 - hk)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Ioo.mem_nhds hx) hT_branch3)).hasDerivWithinAt.congr_deriv
          (by simp [T'])
    · exact (((hasDerivAt_id x).const_mul (1 - hk) |>.add_const (ak * hk)).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hx) hT_branch4)).hasDerivWithinAt.congr_deriv
          (by simp [T'])
  have hT'_ne : ∀ i : Fin 5, ∀ x ∈ example2BranchSet ck i, T' i x ≠ 0 := fun i _ _ ↦ by
    fin_cases i <;> simp [T', h1hk.ne']
  have hT_inj : ∀ i : Fin 5, InjOn T (example2BranchSet ck i) := by
    intro i x hx y hy hxy
    fin_cases i
    · rw [hT_branch0 x hx, hT_branch0 y hy] at hxy
      exact mul_left_cancel₀ h1hk.ne' (by linarith)
    · rw [hT_branch1 x hx, hT_branch1 y hy] at hxy
      exact mul_left_cancel₀ h1hk.ne' hxy
    · rw [hT_branch2 x hx, hT_branch2 y hy] at hxy
      exact hxy
    · rw [hT_branch3 x hx, hT_branch3 y hy] at hxy
      exact mul_left_cancel₀ h1hk.ne' hxy
    · rw [hT_branch4 x hx, hT_branch4 y hy] at hxy
      exact mul_left_cancel₀ h1hk.ne' (by linarith)
  have hinv_meas : ∀ i : Fin 5, Measurable (inv i) := fun i ↦ by
    fin_cases i <;> dsimp only [inv] <;> fun_prop
  have hinv_left : ∀ i : Fin 5, ∀ x ∈ example2BranchSet ck i, inv i (T x) = x := by
    intro i x hx
    fin_cases i <;> dsimp only [inv] <;> simp only [Nat.reduceEqDiff, ↓reduceIte]
    · rw [hT_branch0 x hx]; field_simp [h1hk.ne']; ring
    · rw [hT_branch1 x hx]; field_simp [h1hk.ne']
    · exact hT_branch2 x hx
    · rw [hT_branch3 x hx]; field_simp [h1hk.ne']
    · rw [hT_branch4 x hx]; field_simp [h1hk.ne']; ring
  rw [map_withDensity_eq_of_branches_1d (measurable_forwardEulerStepMap_iter k)
    (measurableSet_example2BranchSet ck)
    (pairwise_disjoint_example2BranchSet (one_le_example2CoeffC hh k))
    (volume_compl_iUnion_example2BranchSet ck) hT'_meas hT_deriv hT'_ne hT_inj hinv_meas
    hinv_left (example2IterDensity_nonneg h k) (measurable_example2IterDensity h k)]
  refine withDensity_congr_ae ?_
  have himg0 : T '' example2BranchSet ck 0 = Iio (-ck1) := by
    ext y
    simp only [example2BranchSet, mem_image, mem_Iio]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hT_branch0 x hx]
      nlinarith
    · have hx0 : (y + ak * hk) / (1 - hk) < -ck := by
        rw [div_lt_iff₀ h1hk]
        linarith
      refine ⟨(y + ak * hk) / (1 - hk), hx0, ?_⟩
      rw [hT_branch0 _ hx0]
      field_simp [h1hk.ne']
      ring
  have himg2 : T '' example2BranchSet ck 2 = Ioo (-1) 1 := by
    ext y
    simp only [example2BranchSet, mem_image, mem_Ioo]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, hT_branch2 x hx]; exact hx,
      fun hy ↦ ⟨y, hy, hT_branch2 y hy⟩⟩
  have himg4 : T '' example2BranchSet ck 4 = Ioi ck1 := by
    ext y
    simp only [example2BranchSet, mem_image, mem_Ioi]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, hx, rfl⟩
      rw [hT_branch4 x hx]
      nlinarith
    · have hx4 : ck < (y - ak * hk) / (1 - hk) := by
        rw [lt_div_iff₀ h1hk]
        linarith
      refine ⟨(y - ak * hk) / (1 - hk), hx4, ?_⟩
      rw [hT_branch4 _ hx4]
      field_simp [h1hk.ne']
      ring
  have hterm1_zero : ∀ y : ℝ,
      (T '' example2BranchSet ck 1).indicator
        (fun z ↦ example2IterDensity h k (inv 1 z) / |T' 1 (inv 1 z)|) y = 0 := fun y ↦ by
    by_cases hy : y ∈ T '' example2BranchSet ck 1
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [indicator_of_mem (mem_image_of_mem T hx), hinv_left 1 x hx,
        example2IterDensity_eq_of_mem_Ioo_neg_c_neg_one k hx, zero_div]
    · exact indicator_of_notMem hy _
  have hterm3_zero : ∀ y : ℝ,
      (T '' example2BranchSet ck 3).indicator
        (fun z ↦ example2IterDensity h k (inv 3 z) / |T' 3 (inv 3 z)|) y = 0 := fun y ↦ by
    by_cases hy : y ∈ T '' example2BranchSet ck 3
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [indicator_of_mem (mem_image_of_mem T hx), hinv_left 3 x hx,
        example2IterDensity_eq_of_mem_Ioo_one_c k hx, zero_div]
    · exact indicator_of_notMem hy _
  filter_upwards [forwardEulerPushforward_iter_density_ae hh k] with y hy
  congr 1
  rw [Fin.sum_univ_five, hterm1_zero y, hterm3_zero y, himg0, himg2, himg4, add_zero, add_zero,
    add_assoc]
  exact hy

/-- **Proposition 2 (Bullet 3)**: For every step-size sequence `h : ℕ → ℝ` with `h k ∈ (0, 1)`,
the Forward-Euler pushforward measure `example2IterMeasure h k` has closed-form Lebesgue density
`example2IterDensity h k` for all `k : ℕ`. -/
theorem example2IterMeasure_eq_withDensity {h : ℕ → ℝ} (hh : ∀ k, h k ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    example2IterMeasure h k =
      volume.withDensity (fun x ↦ ENNReal.ofReal (example2IterDensity h k x)) := by
  induction k with
  | zero =>
    rw [example2IterMeasure_zero]
    refine withDensity_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [example2IterDensity_zero_eq_init]
  | succ k ih =>
    rw [example2IterMeasure_succ, ih, forwardEulerPushforward_iter_eq hh k]

end IterateSequence

/-! ### Bullet 2 of Proposition 2: Step-1 Jump Discontinuity and Domain Failure -/

section Step1Discontinuity

private lemma example2CoeffC_one (h : ℕ → ℝ) : example2CoeffC h 1 = 1 := by
  simp [example2CoeffC_succ, example2CoeffC_zero, example2CoeffA_zero]

private lemma example2IterMeasure_one_eq_withDensity {h : ℕ → ℝ} (hh0 : h 0 ∈ Ioo (0 : ℝ) 1) :
    example2IterMeasure h 1 =
      volume.withDensity (fun x ↦ ENNReal.ofReal (example2IterDensity h 1 x)) := by
  let h' : ℕ → ℝ := fun _ ↦ h 0
  have heq_m : example2IterMeasure h 1 = example2IterMeasure h' 1 := by
    simp [example2IterMeasure_succ, example2IterMeasure_zero, example2IterDensity_def, h']
  have heq_d : example2IterDensity h 1 = example2IterDensity h' 1 := by
    ext x
    simp [example2IterDensity_def, h']
  rw [heq_m, heq_d]
  exact example2IterMeasure_eq_withDensity (fun _ ↦ hh0) 1

private lemma example2IterDensity_one_left_limit (h : ℕ → ℝ) :
    Tendsto (example2IterDensity h 1) (𝓝[<] 1)
      (𝓝 (example2NormalizingConst⁻¹ * Real.exp (-(1 : ℝ) / 2))) := by
  have heq : ∀ᶠ x in 𝓝[<] (1 : ℝ),
      example2IterDensity h 1 x = example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with x hx
    exact example2IterDensity_eq_of_mem_Ioo_neg_one_one h 1 ⟨by linarith [hx.1], hx.2⟩
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hcont : Continuous fun x : ℝ ↦ example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2) := by
    fun_prop
  convert hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds using 2
  norm_num

private lemma example2IterDensity_one_right_limit {h : ℕ → ℝ} (hh0 : h 0 ∈ Ioo (0 : ℝ) 1) :
    Tendsto (example2IterDensity h 1) (𝓝[>] 1)
      (𝓝 ((1 - h 0)⁻¹ * (example2NormalizingConst⁻¹ * Real.exp (-(1 : ℝ) / 2)))) := by
  have h1h0 : 0 < 1 - h 0 := sub_pos.2 hh0.2
  have heq : ∀ᶠ x in 𝓝[>] (1 : ℝ),
      example2IterDensity h 1 x =
        Real.exp (-example2CoeffA h 1 * x + example2CoeffB h 1) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
    have habs : |x| = x := abs_of_pos (zero_lt_one.trans hx.1)
    dsimp only [example2IterDensity]
    split_ifs <;> try linarith [hx.1, example2CoeffC_one h]
    rw [habs]
  refine Tendsto.congr' (EventuallyEq.symm heq) ?_
  have hcont : Continuous fun x : ℝ ↦
      Real.exp (-example2CoeffA h 1 * x + example2CoeffB h 1) := by
    fun_prop
  have hval : Real.exp (-example2CoeffA h 1 * 1 + example2CoeffB h 1) =
      (1 - h 0)⁻¹ * (example2NormalizingConst⁻¹ * Real.exp (-(1 : ℝ) / 2)) := by
    rw [example2CoeffA_succ, example2CoeffA_zero, example2CoeffB_succ, example2CoeffB_zero,
      example2CoeffA_zero]
    have harg : -(1 / (1 - h 0)) * 1 +
        (1 / 2 - Real.log example2NormalizingConst + 1 ^ 2 * h 0 / (1 - h 0) -
          Real.log (1 - h 0)) =
        -Real.log (1 - h 0) + (-Real.log example2NormalizingConst + -(1 : ℝ) / 2) := by
      field_simp [h1h0.ne']
      ring
    rw [harg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log h1h0,
      Real.exp_neg, Real.exp_log example2NormalizingConst_pos]
  rw [← hval]
  exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma example2IterDensity_one_jump_ne {h : ℕ → ℝ} (hh0 : h 0 ∈ Ioo (0 : ℝ) 1) :
    example2NormalizingConst⁻¹ * Real.exp (-(1 : ℝ) / 2) ≠
      (1 - h 0)⁻¹ * (example2NormalizingConst⁻¹ * Real.exp (-(1 : ℝ) / 2)) := by
  intro heq
  set L : ℝ := example2NormalizingConst⁻¹ * Real.exp (-(1 : ℝ) / 2)
  have hL : 0 < L := mul_pos (inv_pos.2 example2NormalizingConst_pos) (Real.exp_pos _)
  have hinv : (1 - h 0)⁻¹ = 1 := mul_right_cancel₀ hL.ne' (by linarith)
  have h1h0 : 0 < 1 - h 0 := sub_pos.2 hh0.2
  have h1 : 1 - h 0 = 1 := inv_eq_one.1 hinv
  linarith [hh0.1]

private lemma abs_mul_exp_tail_le {a b x : ℝ} (ha : 0 < a) (hx : 1 < x) :
    Real.exp (-a * x + b) * |-a * x + b| ≤
      (2 / a * ((a + |b|) * Real.exp b)) * Real.exp (-(a / 2) * x) := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hlin : |-a * x + b| ≤ (a + |b|) * x := by
    calc |-a * x + b| ≤ |-a * x| + |b| := abs_add_le _ _
      _ = a * x + |b| := by rw [abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hxpos]
      _ ≤ a * x + |b| * x := by nlinarith [abs_nonneg b]
      _ = (a + |b|) * x := by ring
  have hexp_x : x ≤ (2 / a) * Real.exp ((a / 2) * x) := by
    have h1 := Real.add_one_le_exp ((a / 2) * x)
    have hmul : (2 / a) * (1 + (a / 2) * x) ≤ (2 / a) * Real.exp ((a / 2) * x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hid : (2 / a) * (1 + (a / 2) * x) = 2 / a + x := by field_simp [ha.ne']
    linarith [show (0 : ℝ) < 2 / a by positivity]
  have hexp_split : Real.exp (-a * x + b) =
      Real.exp b * Real.exp (-(a / 2) * x) * Real.exp (-((a / 2) * x)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have hprod : x * Real.exp (-((a / 2) * x)) ≤ 2 / a := by
    calc x * Real.exp (-((a / 2) * x))
        ≤ ((2 / a) * Real.exp ((a / 2) * x)) * Real.exp (-((a / 2) * x)) :=
          mul_le_mul_of_nonneg_right hexp_x (Real.exp_pos _).le
      _ = (2 / a) * (Real.exp ((a / 2) * x) * Real.exp (-((a / 2) * x))) := by ring
      _ = 2 / a := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hnonneg_c : 0 ≤ (a + |b|) * Real.exp b * Real.exp (-(a / 2) * x) := by positivity
  calc Real.exp (-a * x + b) * |-a * x + b|
      = |-a * x + b| * Real.exp (-a * x + b) := mul_comm _ _
    _ ≤ ((a + |b|) * x) * (Real.exp b * Real.exp (-(a / 2) * x) *
          Real.exp (-((a / 2) * x))) := by
        rw [← hexp_split]
        exact mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
    _ = ((a + |b|) * Real.exp b * Real.exp (-(a / 2) * x)) *
          (x * Real.exp (-((a / 2) * x))) := by ring
    _ ≤ ((a + |b|) * Real.exp b * Real.exp (-(a / 2) * x)) * (2 / a) :=
        mul_le_mul_of_nonneg_left hprod hnonneg_c
    _ = (2 / a * ((a + |b|) * Real.exp b)) * Real.exp (-(a / 2) * x) := by ring

private lemma integrable_mul_log_example2IterDensity_one {h : ℕ → ℝ} (hh0 : h 0 ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun x : ℝ ↦ example2IterDensity h 1 x * Real.log (example2IterDensity h 1 x))
      volume := by
  set a1 : ℝ := example2CoeffA h 1
  set b1 : ℝ := example2CoeffB h 1
  have ha1_pos : 0 < a1 := by
    rw [show a1 = 1 / (1 - h 0) by simp [a1]]
    exact div_pos zero_lt_one (sub_pos.2 hh0.2)
  have htail_Ioi : IntegrableOn
      (fun x : ℝ ↦ example2IterDensity h 1 x * Real.log (example2IterDensity h 1 x))
      (Ioi 1) volume := by
    have hdom : IntegrableOn
        (fun x : ℝ ↦ (2 / a1 * ((a1 + |b1|) * Real.exp b1)) * Real.exp (-(a1 / 2) * x))
        (Ioi 1) volume :=
      (integrableOn_exp_mul_Ioi (neg_lt_zero.2 (half_pos ha1_pos)) 1).const_mul _
    refine hdom.mono' ?_ ?_
    · exact ((measurable_example2IterDensity h 1).mul
        (Real.measurable_log.comp (measurable_example2IterDensity h 1))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx1 : 1 < x := hx
      have hdens : example2IterDensity h 1 x = Real.exp (-a1 * x + b1) := by
        have habs : |x| = x := abs_of_pos (zero_lt_one.trans hx1)
        dsimp only [example2IterDensity]
        split_ifs <;> try linarith [example2CoeffC_one h]
        rw [habs]
      rw [hdens, Real.log_exp, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact abs_mul_exp_tail_le ha1_pos hx1
  have htail_Iic : IntegrableOn
      (fun x : ℝ ↦ example2IterDensity h 1 x * Real.log (example2IterDensity h 1 x))
      (Iic (-1)) volume := by
    have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_Iio, lt_neg]
    have h1 : IntegrableOn
        (fun x : ℝ ↦ example2IterDensity h 1 (-x) * Real.log (example2IterDensity h 1 (-x)))
        (Iio (-1)) volume := by
      rw [← hpre]
      exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding).2 htail_Ioi
    have hioi : IntegrableOn
        (fun x : ℝ ↦ example2IterDensity h 1 x * Real.log (example2IterDensity h 1 x))
        (Iio (-1)) volume := by
      refine h1.congr_fun (fun x _ ↦ ?_) measurableSet_Iio
      simp only [example2IterDensity_neg]
    exact hioi.congr_set_ae (Iio_ae_eq_Iic (a := (-1 : ℝ))).symm
  have hmid_Ioc : IntegrableOn
      (fun x : ℝ ↦ example2IterDensity h 1 x * Real.log (example2IterDensity h 1 x))
      (Ioc (-1) 1) volume := by
    set g : ℝ → ℝ := fun x : ℝ ↦ example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2)
    have hg_cont : Continuous fun x : ℝ ↦ g x * Real.log (g x) :=
      Real.continuous_mul_log.comp (by unfold g; fun_prop)
    refine hg_cont.integrableOn_Ioc.congr_fun_ae ?_
    have hne1 : ∀ᵐ x ∂volume, x ≠ (1 : ℝ) := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := (-1 : ℝ)) (b := 1)),
      ae_restrict_of_ae hne1] with x hx hx1
    rw [example2IterDensity_eq_of_mem_Ioo_neg_one_one h 1 ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩]
  have hunion : Iic (-1 : ℝ) ∪ Ioc (-1) 1 = Iic 1 := Iic_union_Ioc_eq_Iic (by norm_num)
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (1 : ℝ)), ← hunion]
  exact (htail_Iic.union hmid_Ioc).union htail_Ioi

private lemma klEnergy_example2IterMeasure_one_ne_top {h : ℕ → ℝ} (hh0 : h 0 ∈ Ioo (0 : ℝ) 1)
    {ρ₁ : TauCeti.WassersteinSpace 2 ℝ}
    (hρ₁ : ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ) = example2IterMeasure h 1) :
    klEnergy example2TargetPotential ρ₁ ≠ ⊤ := by
  have hρ₁_dens : ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (example2IterDensity h 1 x)) :=
    hρ₁.trans (example2IterMeasure_one_eq_withDensity hh0)
  rw [klEnergy_example2TargetPotential_eq ρ₁]
  set m₁ : Measure ℝ := ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ)
  have hboltz : TauCeti.boltzmannEntropy volume m₁ ≠ ⊤ := by
    let fnn : ℝ → ℝ≥0 := fun x ↦ ⟨example2IterDensity h 1 x, example2IterDensity_nonneg h 1 x⟩
    have hdens_nn : m₁ = volume.withDensity fun x ↦ (fnn x : ℝ≥0∞) :=
      hρ₁_dens.trans (withDensity_congr_ae (Eventually.of_forall fun x ↦
        ENNReal.ofReal_eq_coe_nnreal (example2IterDensity_nonneg h 1 x)))
    have hfnn_coe : (fun x : ℝ ↦ (fnn x : ℝ) * Real.log (fnn x : ℝ)) =
        fun x : ℝ ↦ example2IterDensity h 1 x * Real.log (example2IterDensity h 1 x) := rfl
    rw [hdens_nn, TauCeti.boltzmannEntropy_withDensity
      (measurable_example2IterDensity h 1).subtype_mk.aemeasurable, hfnn_coe,
      TauCeti.potentialEnergy_of_integrable (integrable_mul_log_example2IterDensity_one hh0)]
    exact EReal.coe_ne_top _
  have hpot : TauCeti.potentialEnergy (fun x : ℝ ↦ x ^ 2 / 2) m₁ ≠ ⊤ := by
    have hhalf_eq : (fun x : ℝ ↦ x ^ 2 / 2) =
        fun x : ℝ ↦ (1 / 2) * dist x (0 : ℝ) ^ (2 : ℝ≥0∞).toReal := by
      ext x; simp [ENNReal.toReal_ofNat]; ring
    have hint : Integrable (fun x : ℝ ↦ x ^ 2 / 2) m₁ := by
      rw [hhalf_eq]
      exact (TauCeti.WassersteinSpace.integrable_dist_rpow ρ₁ (0 : ℝ)).const_mul (1 / 2)
    rw [TauCeti.potentialEnergy_of_integrable hint]; exact EReal.coe_ne_top _
  exact EReal.add_ne_top (EReal.add_ne_top hboltz hpot) (EReal.coe_ne_top _)

/-- **Proposition 2 (Bullet 2)**: For `h 0 ∈ (0, 1)`, the step-1 density
`p_1 = example2IterDensity h 1` has jump discontinuities at `1` and `-1`, fails to admit a locally
integrable weak derivative on `ℝ`, and any `ρ₁ ∈ TauCeti.WassersteinSpace 2 ℝ` with law
`example2IterMeasure h 1` has infinite descending slope and empty Wasserstein subdifferential
(`ρ₁ ∉ D(|∂F|)`). -/
theorem example2Step1_discontinuous_and_not_in_domain {h : ℕ → ℝ} (hh0 : h 0 ∈ Ioo (0 : ℝ) 1) :
    ¬ ContinuousAt (example2IterDensity h 1) 1 ∧
      ¬ ContinuousAt (example2IterDensity h 1) (-1) ∧
      (¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (example2IterDensity h 1) g 1) ∧
      ∀ ρ₁ : TauCeti.WassersteinSpace 2 ℝ,
        ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ) = example2IterMeasure h 1 →
          TauCeti.descendingSlope (klEnergy example2TargetPotential) ρ₁ = ⊤ ∧
            TauCeti.wassersteinSubdifferential (klEnergy example2TargetPotential) ρ₁ = ∅ := by
  have hlimL := example2IterDensity_one_left_limit h
  have hlimR := example2IterDensity_one_right_limit hh0
  have hne := example2IterDensity_one_jump_ne hh0
  have hnot_cont_1 : ¬ ContinuousAt (example2IterDensity h 1) 1 := fun hc ↦ hne
    ((tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlimL).symm.trans
      (tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hlimR))
  have hnot_cont_n1 : ¬ ContinuousAt (example2IterDensity h 1) (-1) := by
    intro hc; apply hnot_cont_1
    have heven : example2IterDensity h 1 = fun x : ℝ ↦ example2IterDensity h 1 (-x) :=
      funext fun x ↦ (example2IterDensity_neg h 1 x).symm
    rw [heven]; exact hc.comp continuous_neg.continuousAt
  have hnot_w11 :
      ¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (example2IterDensity h 1) g 1 := by
    have hcontL : ContinuousOn (example2IterDensity h 1) (Ioo 0 1) :=
      (by fun_prop : ContinuousOn (fun x : ℝ ↦ example2NormalizingConst⁻¹ * Real.exp (-x ^ 2 / 2))
        (Ioo 0 1)).congr fun x hx ↦
        example2IterDensity_eq_of_mem_Ioo_neg_one_one h 1 ⟨by linarith [hx.1], hx.2⟩
    have hcontR : ContinuousOn (example2IterDensity h 1) (Ioo 1 2) := by
      refine (by fun_prop : ContinuousOn
        (fun x : ℝ ↦ Real.exp (-example2CoeffA h 1 * x + example2CoeffB h 1)) (Ioo 1 2)).congr
        fun x hx ↦ ?_
      have habs : |x| = x := abs_of_pos (zero_lt_one.trans hx.1)
      dsimp only [example2IterDensity]; split_ifs <;> try linarith [hx.1, example2CoeffC_one h]
      rw [habs]
    exact not_hasWeakLineDerivOn_of_jump_discontinuity
      (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hcontL hcontR hlimL hlimR hne
  refine ⟨hnot_cont_1, hnot_cont_n1, hnot_w11, fun ρ₁ hρ₁ ↦ ?_⟩
  have hρ₁_dens : ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (example2IterDensity h 1 x)) :=
    hρ₁.trans (example2IterMeasure_one_eq_withDensity hh0)
  exact ⟨descendingSlope_klEnergy_eq_top_of_not_hasWeakLineDerivOn
      contDiff_example2TargetPotential integrable_exp_neg_example2TargetPotential
      (example2IterDensity_nonneg h 1) (measurable_example2IterDensity h 1)
      hρ₁_dens (klEnergy_example2IterMeasure_one_ne_top hh0 hρ₁) hnot_w11,
    wassersteinSubdifferential_klEnergy_eq_empty_of_not_hasWeakLineDerivOn
      contDiff_example2TargetPotential integrable_exp_neg_example2TargetPotential
      (example2IterDensity_nonneg h 1) (measurable_example2IterDensity h 1)
      hρ₁_dens hnot_w11⟩

/-- **Proposition 2 (`\label{prop:ex2_property}`, Section 3.2 of `arXiv:2406.08209v1`)**:
For the quadratic KL energy `F(ρ) = KL(ρ ‖ N(0, 1))` initialized at `p_0` with step sizes
`h_k ∈ (0, 1)`:
1. `F` is `1`-geodesically convex along McCann interpolations on `P_2^r(ℝ)` with unique minimizer
   `N(0, 1)` and minimum value `0`;
2. The first iterate density `p_1` is discontinuous at `±1`, so `ρ_1 ∉ D(|∂F|)` (infinite metric
   slope and empty Wasserstein subdifferential);
3. Every iterate `ρ_k` has the explicit symmetric piecewise density `p_k` with `a_k, c_k ≥ 1`. -/
theorem example2_proposition2 {h : ℕ → ℝ} (hh : ∀ k : ℕ, h k ∈ Ioo (0 : ℝ) 1) :
    (∀ {μ ν : TauCeti.WassersteinSpace 2 ℝ},
      ((μ : ProbabilityMeasure ℝ) : Measure ℝ) ≪ volume →
        ∃ γ : ℝ → TauCeti.WassersteinSpace 2 ℝ,
          TauCeti.IsGeodesicSegment γ μ ν ∧
            TauCeti.ConvexAlong 1 (klEnergy example2TargetPotential) γ) ∧
      klEnergy example2TargetPotential gaussianWasserstein2 = 0 ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ, 0 ≤ klEnergy example2TargetPotential μ) ∧
      (∀ μ : TauCeti.WassersteinSpace 2 ℝ,
        klEnergy example2TargetPotential μ = 0 ↔
          ((μ : ProbabilityMeasure ℝ) : Measure ℝ) = ProbabilityTheory.gaussianReal 0 1) ∧
      ¬ ContinuousAt (example2IterDensity h 1) 1 ∧
      ¬ ContinuousAt (example2IterDensity h 1) (-1) ∧
      (¬ ∃ g : ℝ → ℝ, TauCeti.HasWeakLineDerivOn volume ⊤ (example2IterDensity h 1) g 1) ∧
      (∀ ρ₁ : TauCeti.WassersteinSpace 2 ℝ,
        ((ρ₁ : ProbabilityMeasure ℝ) : Measure ℝ) = example2IterMeasure h 1 →
          TauCeti.descendingSlope (klEnergy example2TargetPotential) ρ₁ = ⊤ ∧
            TauCeti.wassersteinSubdifferential (klEnergy example2TargetPotential) ρ₁ = ∅) ∧
      (∀ k : ℕ,
        1 ≤ example2CoeffA h k ∧ 1 ≤ example2CoeffC h k ∧
          example2IterMeasure h k =
            volume.withDensity (fun x ↦ ENNReal.ofReal (example2IterDensity h k x))) := by
  obtain ⟨hnc1, hncn1, hnw11, hdom1⟩ := example2Step1_discontinuous_and_not_in_domain (hh 0)
  exact ⟨fun hμ ↦ example2_klEnergy_geodesicallyConvex hμ,
    klEnergy_example2TargetPotential_gaussianWasserstein2,
    klEnergy_example2TargetPotential_nonneg,
    klEnergy_example2TargetPotential_eq_zero_iff,
    hnc1, hncn1, hnw11, hdom1,
    fun k ↦ ⟨one_le_example2CoeffA hh k, one_le_example2CoeffC hh k,
      example2IterMeasure_eq_withDensity hh k⟩⟩

end Step1Discontinuity
end Papers.arxiv_2406_08209
