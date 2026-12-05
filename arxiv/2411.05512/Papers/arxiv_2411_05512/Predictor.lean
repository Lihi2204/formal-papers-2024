module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismihan Bayramoglu, Pelin Ersin, "The
   multivariate local dependence function", arXiv:2411.05512 (arXiv:2411.05512v1),
   https://arxiv.org/abs/2411.05512. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Kernel.Integral

/-!
# Regular Conditional Predictors and Holland–Wang–Jones Local Dependence

This module formalizes under standard Lean axioms the pointwise regular conditional expectation
predictor infrastructure and the Holland–Wang–Jones mixed logarithmic-derivative local dependence
measure from the introductory and preliminary sections of Bayramoglu and Ersin,
*The multivariate local dependence function* (`arXiv:2411.05512v1`):

1. **Regular Conditional Predictor (`condExpAt`)**: Pointwise conditional expectation
   $w \mapsto \mathbb{E}[X \mid W = w]$ defined as the Bochner integral against Mathlib's regular
   conditional distribution `ProbabilityTheory.condDistrib`, together with strong measurability,
   almost-everywhere congruence, regular conditional kernel bridges (`HasCondDistrib`),
   identification with `MeasureTheory.condExp` on the pullback $\sigma$-algebra, tower expectation,
   Pythagorean $L^2$ decomposition and mean-square best-predictor optimality over arbitrary
   measurable conditioning spaces $E$ (covering univariate conditioning $E = \mathbb{R}$,
   bivariate conditioning $E = \mathbb{R} \times \mathbb{R}$, and general $k$-variate conditioning),
   constancy under independence, second-moment variance-bias and cross-moment covariance-bias
   decompositions, and the general $L^2$ Cauchy–Schwarz inequality.
2. **Holland–Wang–Jones Local Dependence (`hollandWangJones`)**: Mixed partial logarithmic
   derivative $H_1(x, y) = \frac{\partial^2}{\partial x \partial y} \log f(x, y)$ of a joint
   density $f$, together with proofs that $H_1(x, y)$ is constant across all
   $(x, y) \in \mathbb{R}^2$ both for the classical centered bivariate normal density
   `bivNormalPDF` (evaluating to $\frac{\rho}{\sigma_X \sigma_Y (1 - \rho^2)}$) and for
   `TauCeti`'s canonical multivariate Gaussian density
   `TauCeti.Probability.multivariateGaussianPDFReal` with arbitrary mean vector
   $\mu \in \mathbb{R}^2$ and positive-definite covariance matrix $S$ (evaluating to
   $-(S^{-1})_{0,1}$).

## Main declarations

* `Papers.«arxiv-2411.05512».condExpAt`: regular conditional expectation
  $\mathbb{E}[X \mid W = w]$.
* `Papers.«arxiv-2411.05512».condExpAt_comp_ae_eq_condExp`,
  `Papers.«arxiv-2411.05512».integral_condExpAt_map`: pullback identification with
  `MeasureTheory.condExp` and tower expectation under `P.map W`.
* `Papers.«arxiv-2411.05512».integral_sub_comp_sq_eq_add`,
  `Papers.«arxiv-2411.05512».integral_sub_condExpAt_sq_le`: $L^2$ Pythagorean identity and
  mean-square best-predictor optimality $\mathbb{E}[(X - \mathbb{E}[X \mid W])^2] \le
  \mathbb{E}[(X - a(W))^2]$.
* `Papers.«arxiv-2411.05512».condExpAt_ae_eq_integral_of_indepFun`: almost-everywhere constancy of
  `condExpAt` under independence.
* `Papers.«arxiv-2411.05512».integral_sub_sq_eq_variance_add`,
  `Papers.«arxiv-2411.05512».integral_sub_condExpAt_sq`,
  `Papers.«arxiv-2411.05512».integral_sub_mul_sub_eq_covariance_add`,
  `Papers.«arxiv-2411.05512».integral_mul_sq_le_integral_sq_mul`: variance-bias, covariance-bias,
  and $L^2$ Cauchy–Schwarz identities underlying local dependence functions.
* `Papers.«arxiv-2411.05512».hollandWangJones`, `Papers.«arxiv-2411.05512».bivNormalPDF`,
  `Papers.«arxiv-2411.05512».hollandWangJones_bivNormalPDF`,
  `Papers.«arxiv-2411.05512».hollandWangJones_multivariateGaussianPDFReal`: Holland–Wang–Jones
  local dependence measure and its spatial constancy on bivariate normal densities.

## Source correspondence

* Section 1 (`The_multivariate_local_dependence_function.tex`, lines 62–66) and Section 2
  (lines 117–121) of `arXiv:2411.05512v1`: `hollandWangJones`, `bivNormalPDF`,
  `hollandWangJones_bivNormalPDF`, `hollandWangJones_multivariateGaussianPDFReal`.
* Section 1 (line 85), Section 2 (line 149), and Section 3 (lines 303–307, 360–368, `\label{3}`) of
  `arXiv:2411.05512v1`: `condExpAt`, `integral_sub_comp_sq_eq_add`, `integral_sub_condExpAt_sq_le`,
  `condExpAt_ae_eq_integral_of_indepFun`, `integral_sub_sq_eq_variance_add`,
  `integral_sub_condExpAt_sq`, `integral_sub_mul_sub_eq_covariance_add`,
  `integral_mul_sq_le_integral_sq_mul`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped MeasureTheory ProbabilityTheory ENNReal RealInnerProductSpace

namespace Papers.arxiv_2411_05512

/-! ### 1. Regular Conditional Predictor API -/

section ConditionalPredictor

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [mE : MeasurableSpace E]

/-- Pointwise regular conditional expectation $\mathbb{E}[X \mid W = w]$ of a real random variable
`X : Ω → ℝ` given a conditioning map `W : Ω → E` under a finite measure `P`, defined as the Bochner
integral of the identity against the regular conditional distribution
`ProbabilityTheory.condDistrib X W P w`. -/
def condExpAt (X : Ω → ℝ) (W : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] (w : E) : ℝ :=
  ∫ u, u ∂ProbabilityTheory.condDistrib X W P w

/-- Definitional unfolding of `condExpAt` in terms of `ProbabilityTheory.condDistrib`. -/
theorem condExpAt_def (X : Ω → ℝ) (W : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] (w : E) :
    condExpAt X W P w = ∫ u, u ∂ProbabilityTheory.condDistrib X W P w := by
  rfl

/-- Pointwise conditional expectation `w ↦ condExpAt X W P w` is strongly measurable on `E`. -/
@[fun_prop]
theorem stronglyMeasurable_condExpAt (X : Ω → ℝ) (W : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    StronglyMeasurable (condExpAt X W P) := by
  unfold condExpAt
  exact stronglyMeasurable_id.integral_kernel

/-- Pointwise conditional expectation `w ↦ condExpAt X W P w` is measurable on `E`. -/
@[fun_prop]
theorem measurable_condExpAt (X : Ω → ℝ) (W : Ω → E) (P : Measure Ω) [IsFiniteMeasure P] :
    Measurable (condExpAt X W P) :=
  (stronglyMeasurable_condExpAt X W P).measurable

/-- Almost-everywhere congruence of `condExpAt` in both random variables. -/
theorem condExpAt_congr {X X' : Ω → ℝ} {W W' : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : X =ᵐ[P] X') (hW : W =ᵐ[P] W') :
    condExpAt X W P = condExpAt X' W' P := by
  ext w
  rw [condExpAt, condExpAt, condDistrib_congr hX hW]

/-- If a kernel `κ` agrees `P.map W`-almost everywhere with `condDistrib X W P`, then `condExpAt`
agrees `P.map W`-almost everywhere with the fiberwise mean of `κ`. -/
theorem condExpAt_ae_eq_of_condDistrib_ae_eq {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] {κ : Kernel E ℝ} (hκ : condDistrib X W P =ᵐ[P.map W] κ) :
    condExpAt X W P =ᵐ[P.map W] fun w ↦ ∫ u, u ∂κ w := by
  filter_upwards [hκ] with w hw
  rw [condExpAt, hw]

/-- Bridge from `ProbabilityTheory.HasCondDistrib` to `condExpAt`: if `κ` is a finite conditional
distribution kernel for `X` given `W` under `P`, then `condExpAt X W P w = ∫ u, u ∂κ w` for
`P.map W`-almost every `w`. -/
theorem condExpAt_ae_eq_of_hasCondDistrib {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] {κ : Kernel E ℝ} [IsFiniteKernel κ] (hκ : HasCondDistrib X W κ P) :
    condExpAt X W P =ᵐ[P.map W] fun w ↦ ∫ u, u ∂κ w :=
  condExpAt_ae_eq_of_condDistrib_ae_eq
    (condDistrib_ae_eq_of_measure_eq_compProd hκ.aemeasurable_fst hκ.aemeasurable_snd hκ.map_eq)

/-- Conditioning a deterministic constant `c` on `W` yields `c` almost everywhere under
`P.map W`. -/
theorem condExpAt_const_ae {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (c : ℝ) :
    condExpAt (fun _ ↦ c) W P =ᵐ[P.map W] fun _ ↦ c := by
  filter_upwards [condDistrib_const hW c] with w hw
  rw [condExpAt, hw, Kernel.integral_deterministic]

/-- Conditioning the zero random variable on `W` yields `0` almost everywhere under `P.map W`. -/
theorem condExpAt_zero_ae {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) :
    condExpAt (0 : Ω → ℝ) W P =ᵐ[P.map W] 0 :=
  condExpAt_const_ae hW 0

/-- Conditioning a real random variable `X` on itself yields the identity almost everywhere under
`P.map X`. -/
theorem condExpAt_self_ae {X : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hX : AEMeasurable X P) :
    condExpAt X X P =ᵐ[P.map X] id := by
  filter_upwards [condDistrib_self hX] with x hx
  rw [condExpAt, hx, Kernel.id_apply, integral_dirac]
  rfl

/-- Composing `condExpAt X W P` with a measurable conditioning variable `W` recovers the
measure-theoretic conditional expectation `P[X | mE.comap W]` almost everywhere. -/
theorem condExpAt_comp_ae_eq_condExp {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : Measurable W) (hX : Integrable X P) :
    (fun ω ↦ condExpAt X W P (W ω)) =ᵐ[P] P[X | mE.comap W] :=
  (condExp_ae_eq_integral_condDistrib' hW hX).symm

/-- `condExpAt X W P` is integrable with respect to the pushforward law `P.map W` whenever `X` is
integrable and `W` is `P`-almost everywhere measurable. -/
theorem integrable_condExpAt_map {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hX : Integrable X P) :
    Integrable (condExpAt X W P) (P.map W) := by
  have hprod : Integrable (fun p : E × ℝ ↦ p.2) (P.map fun ω ↦ (W ω, X ω)) := by
    rw [integrable_map_measure measurable_snd.aestronglyMeasurable
      (hW.prodMk hX.1.aemeasurable)]
    exact hX
  exact hprod.integral_condDistrib_map hW hX.1.aemeasurable

/-- Composing `condExpAt X W P` with `W` yields a `P`-integrable random variable whenever `X` is
integrable and `W` is `P`-almost everywhere measurable. -/
theorem integrable_condExpAt_comp {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hX : Integrable X P) :
    Integrable (fun ω ↦ condExpAt X W P (W ω)) P :=
  (integrable_condExpAt_map hW hX).comp_aemeasurable hW

/-- **Tower expectation for `condExpAt`**: integrating `condExpAt X W P` against the marginal law
`P.map W` recovers the unconditional expectation `∫ ω, X ω ∂P`. -/
theorem integral_condExpAt_map {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hX : Integrable X P) :
    ∫ w, condExpAt X W P w ∂P.map W = ∫ ω, X ω ∂P := by
  have hWmk := hW.ae_eq_mk
  rw [Measure.map_congr hWmk, condExpAt_congr Filter.EventuallyEq.rfl hWmk]
  rw [integral_map hW.measurable_mk.aemeasurable
    (stronglyMeasurable_condExpAt X (hW.mk W) P).aestronglyMeasurable]
  calc
    ∫ ω, condExpAt X (hW.mk W) P (hW.mk W ω) ∂P
      = ∫ ω, (P[X | mE.comap (hW.mk W)]) ω ∂P :=
        integral_congr_ae (condExpAt_comp_ae_eq_condExp hW.measurable_mk hX)
    _ = ∫ ω, X ω ∂P := integral_condExp hW.measurable_mk.comap_le

/-- Expectation of the pulled-back conditional predictor `ω ↦ condExpAt X W P (W ω)` equals the
unconditional expectation of `X`. -/
theorem integral_condExpAt_comp {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hX : Integrable X P) :
    ∫ ω, condExpAt X W P (W ω) ∂P = ∫ ω, X ω ∂P := by
  rw [← integral_map hW (stronglyMeasurable_condExpAt X W P).aestronglyMeasurable,
    integral_condExpAt_map hW hX]

/-- Square-integrability of `condExpAt X W P (W ·)` when `X ∈ L²(P)` and `W` is `P`-almost
everywhere measurable. -/
theorem memLp_two_condExpAt_comp {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hX : MemLp X 2 P) :
    MemLp (fun ω ↦ condExpAt X W P (W ω)) 2 P := by
  have hXint : Integrable X P := hX.integrable one_le_two
  have hcond : MemLp (P[X | mE.comap (hW.mk W)]) 2 P := hX.condExp one_le_two
  refine hcond.ae_eq ?_
  calc
    P[X | mE.comap (hW.mk W)]
      =ᵐ[P] fun ω ↦ condExpAt X (hW.mk W) P (hW.mk W ω) :=
        (condExpAt_comp_ae_eq_condExp hW.measurable_mk hXint).symm
    _ =ᵐ[P] fun ω ↦ condExpAt X W P (hW.mk W ω) := by
        rw [condExpAt_congr Filter.EventuallyEq.rfl hW.ae_eq_mk]
    _ =ᵐ[P] fun ω ↦ condExpAt X W P (W ω) := by
        filter_upwards [hW.ae_eq_mk] with ω hω
        rw [hω]

/-- Orthogonality of the conditional residual `X - condExpAt X W P (W ·)` to any square-integrable
predictor `a ∘ W`. -/
theorem integral_sub_condExpAt_mul_comp_eq_zero {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω}
    [IsFiniteMeasure P] (hW : Measurable W) (hX : MemLp X 2 P) {a : E → ℝ} (ha : Measurable a)
    (haW : MemLp (fun ω ↦ a (W ω)) 2 P) :
    ∫ ω, (X ω - condExpAt X W P (W ω)) * a (W ω) ∂P = 0 := by
  have hXint : Integrable X P := hX.integrable one_le_two
  have hL : MemLp (fun ω ↦ condExpAt X W P (W ω)) 2 P :=
    memLp_two_condExpAt_comp hW.aemeasurable hX
  have hXm : Integrable (fun ω ↦ X ω * a (W ω)) P := hX.integrable_mul haW
  have hXm' : Integrable ((fun ω ↦ a (W ω)) * X) P := by
    change Integrable (fun ω ↦ a (W ω) * X ω) P
    simpa [mul_comm] using hXm
  have hLm : Integrable (fun ω ↦ condExpAt X W P (W ω) * a (W ω)) P := hL.integrable_mul haW
  have ham : StronglyMeasurable[mE.comap W] (fun ω ↦ a (W ω)) :=
    ha.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  have hpull : P[(fun ω ↦ a (W ω)) * X | mE.comap W] =ᵐ[P]
      (fun ω ↦ a (W ω)) * P[X | mE.comap W] :=
    condExp_mul_of_stronglyMeasurable_left ham hXm' hXint
  have h1 : ∫ ω, X ω * a (W ω) ∂P = ∫ ω, condExpAt X W P (W ω) * a (W ω) ∂P := by
    calc
      ∫ ω, X ω * a (W ω) ∂P
        = ∫ ω, ((fun ω' ↦ a (W ω')) * X) ω ∂P := by
            congr with ω; change X ω * a (W ω) = a (W ω) * X ω; ring
      _ = ∫ ω, (P[(fun ω' ↦ a (W ω')) * X | mE.comap W]) ω ∂P :=
            (integral_condExp hW.comap_le).symm
      _ = ∫ ω, ((fun ω' ↦ a (W ω')) * P[X | mE.comap W]) ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, condExpAt X W P (W ω) * a (W ω) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [condExpAt_comp_ae_eq_condExp hW hXint] with ω hω
            change a (W ω) * P[X | mE.comap W] ω = condExpAt X W P (W ω) * a (W ω)
            rw [← hω, mul_comm]
  have hsub : (fun ω ↦ (X ω - condExpAt X W P (W ω)) * a (W ω)) =
      fun ω ↦ X ω * a (W ω) - condExpAt X W P (W ω) * a (W ω) := by
    ext ω; ring
  rw [hsub, integral_sub hXm hLm, h1, sub_self]

/-- **Pythagorean decomposition for `condExpAt`**: for any measurable predictor `a : E → ℝ` with
`a ∘ W ∈ L²(P)`, the mean-square prediction error splits into the irreducible conditional error plus
the $L^2$ distance between `condExpAt X W P (W ·)` and `a (W ·)`. -/
theorem integral_sub_comp_sq_eq_add {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : Measurable W) (hX : MemLp X 2 P) {a : E → ℝ} (ha : Measurable a)
    (haW : MemLp (fun ω ↦ a (W ω)) 2 P) :
    ∫ ω, (X ω - a (W ω)) ^ 2 ∂P =
      (∫ ω, (X ω - condExpAt X W P (W ω)) ^ 2 ∂P) +
        ∫ ω, (condExpAt X W P (W ω) - a (W ω)) ^ 2 ∂P := by
  let L : Ω → ℝ := fun ω ↦ condExpAt X W P (W ω)
  have hL : MemLp L 2 P := memLp_two_condExpAt_comp hW.aemeasurable hX
  have hR : MemLp (fun ω ↦ X ω - L ω) 2 P := hX.sub hL
  have hD : MemLp (fun ω ↦ (condExpAt X W P - a) (W ω)) 2 P := hL.sub haW
  have hR2 : Integrable (fun ω ↦ (X ω - L ω) ^ 2) P := hR.integrable_sq
  have hD2 : Integrable (fun ω ↦ (L ω - a (W ω)) ^ 2) P := hD.integrable_sq
  have hRD : Integrable (fun ω ↦ 2 * ((X ω - L ω) * (L ω - a (W ω)))) P :=
    (hR.integrable_mul hD).const_mul 2
  have north : ∫ ω, (X ω - L ω) * (L ω - a (W ω)) ∂P = 0 :=
    integral_sub_condExpAt_mul_comp_eq_zero hW hX ((measurable_condExpAt X W P).sub ha) hD
  have h12 : ∫ ω, ((X ω - L ω) ^ 2 + (L ω - a (W ω)) ^ 2) ∂P =
      (∫ ω, (X ω - L ω) ^ 2 ∂P) + ∫ ω, (L ω - a (W ω)) ^ 2 ∂P :=
    integral_add hR2 hD2
  calc
    ∫ ω, (X ω - a (W ω)) ^ 2 ∂P
      = ∫ ω, (((X ω - L ω) ^ 2 + (L ω - a (W ω)) ^ 2) +
          2 * ((X ω - L ω) * (L ω - a (W ω)))) ∂P := by
        congr with ω; ring
    _ = (∫ ω, ((X ω - L ω) ^ 2 + (L ω - a (W ω)) ^ 2) ∂P) +
          ∫ ω, 2 * ((X ω - L ω) * (L ω - a (W ω))) ∂P :=
        integral_add (hR2.add hD2) hRD
    _ = (∫ ω, (X ω - L ω) ^ 2 ∂P) + (∫ ω, (L ω - a (W ω)) ^ 2 ∂P) +
          2 * ∫ ω, (X ω - L ω) * (L ω - a (W ω)) ∂P := by
        rw [h12, integral_const_mul]
    _ = (∫ ω, (X ω - condExpAt X W P (W ω)) ^ 2 ∂P) +
          ∫ ω, (condExpAt X W P (W ω) - a (W ω)) ^ 2 ∂P := by
        rw [north, mul_zero, add_zero]

/-- **Mean-square best-predictor optimality of `condExpAt`**: over any measurable conditioning space
`E` (including `ℝ` and `ℝ × ℝ`), `condExpAt X W P` minimizes the mean-square distance
$\mathbb{E}[(X - a(W))^2]$ among all measurable predictors `a : E → ℝ` with `a ∘ W ∈ L²(P)`. -/
theorem integral_sub_condExpAt_sq_le {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : Measurable W) (hX : MemLp X 2 P) {a : E → ℝ} (ha : Measurable a)
    (haW : MemLp (fun ω ↦ a (W ω)) 2 P) :
    ∫ ω, (X ω - condExpAt X W P (W ω)) ^ 2 ∂P ≤ ∫ ω, (X ω - a (W ω)) ^ 2 ∂P := by
  rw [integral_sub_comp_sq_eq_add hW hX ha haW]
  have hnonneg : 0 ≤ ∫ ω, (condExpAt X W P (W ω) - a (W ω)) ^ 2 ∂P :=
    integral_nonneg fun ω ↦ sq_nonneg _
  linarith

/-- Under independence of `X` and `W`, `condExpAt X W P` equals the unconditional expectation
`∫ ω, X ω ∂P` almost everywhere with respect to `P.map W`. -/
theorem condExpAt_ae_eq_integral_of_indepFun {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hW : AEMeasurable W P) (hX : Integrable X P) (hind : X ⟂ᵢ[P] W) :
    condExpAt X W P =ᵐ[P.map W] fun _ ↦ ∫ ω, X ω ∂P := by
  have hκ : condDistrib X W P =ᵐ[P.map W] Kernel.const E (P.map X) := by
    refine condDistrib_ae_eq_of_measure_eq_compProd hW hX.1.aemeasurable ?_
    rw [Measure.compProd_const, hind.symm.map_prod_eq_prod_map_map hW hX.1.aemeasurable]
  filter_upwards [hκ] with w hw
  rw [condExpAt, hw, Kernel.const_apply]
  exact integral_map hX.1.aemeasurable aestronglyMeasurable_id

/-- **Second-moment variance-bias identity**: for any square-integrable random variable `X` under a
probability measure `P` and any scalar `c : ℝ`,
$\mathbb{E}[(X - c)^2] = \mathrm{Var}(X) + (\mathbb{E}[X] - c)^2$. -/
theorem integral_sub_sq_eq_variance_add {X : Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : MemLp X 2 P) (c : ℝ) :
    ∫ ω, (X ω - c) ^ 2 ∂P = Var[X; P] + ((∫ ω, X ω ∂P) - c) ^ 2 := by
  let m := ∫ ω, X ω ∂P
  have hXint : Integrable X P := hX.integrable one_le_two
  have hXc : MemLp (fun ω ↦ X ω - m) 2 P := hX.sub (memLp_const m)
  have h1 : Integrable (fun ω ↦ (X ω - m) ^ 2) P := hXc.integrable_sq
  have h2 : Integrable (fun ω ↦ 2 * (m - c) * (X ω - m)) P :=
    (hXint.sub (integrable_const m)).const_mul (2 * (m - c))
  have h3 : Integrable (fun _ : Ω ↦ (m - c) ^ 2) P := integrable_const _
  have hcenter : ∫ ω, (X ω - m) ∂P = 0 := by
    rw [integral_sub hXint (integrable_const m), integral_const, probReal_univ, one_smul, sub_self]
  have h12 : ∫ ω, ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) ∂P =
      (∫ ω, (X ω - m) ^ 2 ∂P) + ∫ ω, 2 * (m - c) * (X ω - m) ∂P :=
    integral_add h1 h2
  calc
    ∫ ω, (X ω - c) ^ 2 ∂P
      = ∫ ω, (((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) + (m - c) ^ 2) ∂P := by
        congr with ω; ring
    _ = (∫ ω, ((X ω - m) ^ 2 + 2 * (m - c) * (X ω - m)) ∂P) + ∫ _ : Ω, (m - c) ^ 2 ∂P :=
        integral_add (h1.add h2) h3
    _ = (∫ ω, (X ω - m) ^ 2 ∂P) + 2 * (m - c) * (∫ ω, (X ω - m) ∂P) + (m - c) ^ 2 := by
        rw [h12, integral_const_mul, integral_const, probReal_univ, one_smul]
    _ = Var[X; P] + ((∫ ω, X ω ∂P) - c) ^ 2 := by
        rw [hcenter, mul_zero, add_zero, ← variance_eq_integral hX.aemeasurable]

/-- Pointwise conditional specialization of the variance-bias identity:
$\mathbb{E}[(X - \mathbb{E}[X \mid W = w])^2] =
\mathrm{Var}(X) + (\mathbb{E}[X] - \mathbb{E}[X \mid W = w])^2$. -/
theorem integral_sub_condExpAt_sq {X : Ω → ℝ} {W : Ω → E} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (w : E) :
    ∫ ω, (X ω - condExpAt X W P w) ^ 2 ∂P =
      Var[X; P] + ((∫ ω, X ω ∂P) - condExpAt X W P w) ^ 2 :=
  integral_sub_sq_eq_variance_add hX (condExpAt X W P w)

/-- **Cross-moment covariance-bias identity**: for square-integrable random variables `X` and `Y`
under a probability measure `P` and any scalars `a b : ℝ`,
$\mathbb{E}[(X - a)(Y - b)] = \mathrm{Cov}(X, Y) + (\mathbb{E}[X] - a)(\mathbb{E}[Y] - b)$. -/
theorem integral_sub_mul_sub_eq_covariance_add {X Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (a b : ℝ) :
    ∫ ω, (X ω - a) * (Y ω - b) ∂P =
      cov[X, Y; P] + ((∫ ω, X ω ∂P) - a) * ((∫ ω, Y ω ∂P) - b) := by
  let mX := ∫ ω, X ω ∂P
  let mY := ∫ ω, Y ω ∂P
  have hXi : Integrable X P := hX.integrable one_le_two
  have hYi : Integrable Y P := hY.integrable one_le_two
  have hXc : MemLp (fun ω ↦ X ω - mX) 2 P := hX.sub (memLp_const mX)
  have hYc : MemLp (fun ω ↦ Y ω - mY) 2 P := hY.sub (memLp_const mY)
  have h1 : Integrable (fun ω ↦ (X ω - mX) * (Y ω - mY)) P := hXc.integrable_mul hYc
  have h2 : Integrable (fun ω ↦ (mY - b) * (X ω - mX)) P :=
    (hXi.sub (integrable_const mX)).const_mul (mY - b)
  have h3 : Integrable (fun ω ↦ (mX - a) * (Y ω - mY)) P :=
    (hYi.sub (integrable_const mY)).const_mul (mX - a)
  have h4 : Integrable (fun _ : Ω ↦ (mX - a) * (mY - b)) P := integrable_const _
  have hcX : ∫ ω, (X ω - mX) ∂P = 0 := by
    rw [integral_sub hXi (integrable_const mX), integral_const, probReal_univ, one_smul, sub_self]
  have hcY : ∫ ω, (Y ω - mY) ∂P = 0 := by
    rw [integral_sub hYi (integrable_const mY), integral_const, probReal_univ, one_smul, sub_self]
  have h12 : ∫ ω, ((X ω - mX) * (Y ω - mY) + (mY - b) * (X ω - mX)) ∂P =
      (∫ ω, (X ω - mX) * (Y ω - mY) ∂P) + ∫ ω, (mY - b) * (X ω - mX) ∂P :=
    integral_add h1 h2
  have h123 : ∫ ω, (((X ω - mX) * (Y ω - mY) + (mY - b) * (X ω - mX)) +
      (mX - a) * (Y ω - mY)) ∂P =
      (∫ ω, ((X ω - mX) * (Y ω - mY) + (mY - b) * (X ω - mX)) ∂P) +
        ∫ ω, (mX - a) * (Y ω - mY) ∂P :=
    integral_add (h1.add h2) h3
  have h1234 : ∫ ω, ((((X ω - mX) * (Y ω - mY) + (mY - b) * (X ω - mX)) +
      (mX - a) * (Y ω - mY)) + (mX - a) * (mY - b)) ∂P =
      (∫ ω, (((X ω - mX) * (Y ω - mY) + (mY - b) * (X ω - mX)) +
        (mX - a) * (Y ω - mY)) ∂P) + ∫ _ : Ω, (mX - a) * (mY - b) ∂P :=
    integral_add ((h1.add h2).add h3) h4
  calc
    ∫ ω, (X ω - a) * (Y ω - b) ∂P
      = ∫ ω, ((((X ω - mX) * (Y ω - mY) + (mY - b) * (X ω - mX)) +
          (mX - a) * (Y ω - mY)) + (mX - a) * (mY - b)) ∂P := by
        congr with ω; ring
    _ = (∫ ω, (X ω - mX) * (Y ω - mY) ∂P) + (∫ ω, (mY - b) * (X ω - mX) ∂P) +
          (∫ ω, (mX - a) * (Y ω - mY) ∂P) + (mX - a) * (mY - b) := by
        rw [h1234, h123, h12, integral_const, probReal_univ, one_smul]
    _ = cov[X, Y; P] + ((∫ ω, X ω ∂P) - a) * ((∫ ω, Y ω ∂P) - b) := by
        rw [integral_const_mul, integral_const_mul, hcX, hcY, mul_zero, mul_zero, add_zero,
          add_zero, covariance]

/-- **General $L^2$ Cauchy–Schwarz inequality**: for square-integrable real functions `U` and `V` on
any measure space, $(\int U V)^2 \le (\int U^2)(\int V^2)$. -/
theorem integral_mul_sq_le_integral_sq_mul {U V : Ω → ℝ} {P : Measure Ω}
    (hU : MemLp U 2 P) (hV : MemLp V 2 P) :
    (∫ ω, U ω * V ω ∂P) ^ 2 ≤ (∫ ω, U ω ^ 2 ∂P) * ∫ ω, V ω ^ 2 ∂P := by
  let a := ∫ ω, V ω ^ 2 ∂P
  let b := ∫ ω, U ω * V ω ∂P
  let c := ∫ ω, U ω ^ 2 ∂P
  have ha_nonneg : 0 ≤ a := integral_nonneg fun ω ↦ sq_nonneg _
  by_cases ha : a = 0
  · have hV0 : (fun ω ↦ V ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg _) hV.integrable_sq).mp ha
    have hUV0 : ∫ ω, U ω * V ω ∂P = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hV0] with ω hω
      have hv : V ω = 0 := sq_eq_zero_iff.mp hω
      simp [hv]
    change b ^ 2 ≤ c * a
    simp [b, a, hUV0, ha]
  · have ha_pos : 0 < a := ha_nonneg.lt_of_ne' ha
    have hquad : 0 ≤ ∫ ω, (a * U ω - b * V ω) ^ 2 ∂P :=
      integral_nonneg fun ω ↦ sq_nonneg _
    have h1 : Integrable (fun ω ↦ a ^ 2 * U ω ^ 2) P := hU.integrable_sq.const_mul (a ^ 2)
    have h2 : Integrable (fun ω ↦ 2 * a * b * (U ω * V ω)) P :=
      (hU.integrable_mul hV).const_mul (2 * a * b)
    have h3 : Integrable (fun ω ↦ b ^ 2 * V ω ^ 2) P := hV.integrable_sq.const_mul (b ^ 2)
    have h12 : ∫ ω, (a ^ 2 * U ω ^ 2 - 2 * a * b * (U ω * V ω)) ∂P =
        (∫ ω, a ^ 2 * U ω ^ 2 ∂P) - ∫ ω, 2 * a * b * (U ω * V ω) ∂P :=
      integral_sub h1 h2
    have hcalc : ∫ ω, (a * U ω - b * V ω) ^ 2 ∂P = a ^ 2 * c - 2 * a * b * b + b ^ 2 * a := by
      calc
        ∫ ω, (a * U ω - b * V ω) ^ 2 ∂P
          = ∫ ω, ((a ^ 2 * U ω ^ 2 - 2 * a * b * (U ω * V ω)) + b ^ 2 * V ω ^ 2) ∂P := by
            congr with ω; ring
        _ = (∫ ω, (a ^ 2 * U ω ^ 2 - 2 * a * b * (U ω * V ω)) ∂P) +
              ∫ ω, b ^ 2 * V ω ^ 2 ∂P :=
            integral_add (h1.sub h2) h3
        _ = a ^ 2 * c - 2 * a * b * b + b ^ 2 * a := by
            rw [h12, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hcalc] at hquad
    have hquad' : 0 ≤ a * (a * c - b ^ 2) := by linarith
    have hdisc : 0 ≤ a * c - b ^ 2 := nonneg_of_mul_nonneg_right hquad' ha_pos
    change b ^ 2 ≤ c * a
    linarith

end ConditionalPredictor

/-! ### 2. Holland–Wang–Jones Local Dependence Function -/

section HollandWangJones

/-- The Holland–Wang–Jones local dependence function
$H_1(x, y) = \frac{\partial^2}{\partial x \partial y} \log f(x, y)$ of a joint density
`f : ℝ × ℝ → ℝ`, differentiated first in the second coordinate `y` and then in the first coordinate
`x`. -/
def hollandWangJones (f : ℝ × ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u ↦ deriv (fun v ↦ Real.log (f (u, v))) y) x

/-- Definitional unfolding of `hollandWangJones`. -/
theorem hollandWangJones_def (f : ℝ × ℝ → ℝ) (x y : ℝ) :
    hollandWangJones f x y = deriv (fun u ↦ deriv (fun v ↦ Real.log (f (u, v))) y) x := by
  rfl

/-- Classical centered bivariate normal probability density function on `ℝ × ℝ` with standard
deviations `σX`, `σY` and correlation `ρ`:
$$f(x, y) = \frac{1}{2\pi \sigma_X \sigma_Y \sqrt{1 - \rho^2}}
  \exp\!\left(-\frac{1}{2(1 - \rho^2)}\left(\frac{x^2}{\sigma_X^2}
    - 2\rho\frac{x y}{\sigma_X \sigma_Y} + \frac{y^2}{\sigma_Y^2}\right)\right).$$ -/
def bivNormalPDF (σX σY ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * σX * σY * √(1 - ρ ^ 2))⁻¹ *
    Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
      (p.1 ^ 2 / σX ^ 2 - 2 * ρ * (p.1 * p.2) / (σX * σY) + p.2 ^ 2 / σY ^ 2))

/-- Definitional unfolding of `bivNormalPDF`. -/
theorem bivNormalPDF_def (σX σY ρ : ℝ) (p : ℝ × ℝ) :
    bivNormalPDF σX σY ρ p =
      (2 * Real.pi * σX * σY * √(1 - ρ ^ 2))⁻¹ *
        Real.exp (-(1 / (2 * (1 - ρ ^ 2))) *
          (p.1 ^ 2 / σX ^ 2 - 2 * ρ * (p.1 * p.2) / (σX * σY) + p.2 ^ 2 / σY ^ 2)) := by
  rfl

/-- Strict positivity of `bivNormalPDF σX σY ρ p` when `0 < σX`, `0 < σY`, and `|ρ| < 1`. -/
theorem bivNormalPDF_pos {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY) (hρ : |ρ| < 1)
    (p : ℝ × ℝ) :
    0 < bivNormalPDF σX σY ρ p := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  rw [bivNormalPDF]
  positivity

/-- For every nondegenerate centered bivariate normal density `bivNormalPDF σX σY ρ` (`0 < σX`,
`0 < σY`, `|ρ| < 1`), the Holland–Wang–Jones local dependence function is the constant
`ρ / (σX * σY * (1 - ρ ^ 2))` at every point `(x, y) : ℝ × ℝ`. -/
theorem hollandWangJones_bivNormalPDF {σX σY ρ : ℝ} (hσX : 0 < σX) (hσY : 0 < σY)
    (hρ : |ρ| < 1) (x y : ℝ) :
    hollandWangJones (bivNormalPDF σX σY ρ) x y = ρ / (σX * σY * (1 - ρ ^ 2)) := by
  have h1ρ : 0 < 1 - ρ ^ 2 := by
    have hsq : ρ ^ 2 < 1 := by nlinarith [abs_lt.mp hρ]
    linarith
  set C := (2 * Real.pi * σX * σY * √(1 - ρ ^ 2))⁻¹
  have hC : 0 < C := by positivity
  have hlog : ∀ u v : ℝ, Real.log (bivNormalPDF σX σY ρ (u, v)) =
      Real.log C + (-(1 / (2 * (1 - ρ ^ 2))) *
        (u ^ 2 / σX ^ 2 - 2 * ρ * (u * v) / (σX * σY) + v ^ 2 / σY ^ 2)) := by
    intro u v
    rw [bivNormalPDF, Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hdy : ∀ u : ℝ, deriv (fun v ↦ Real.log (bivNormalPDF σX σY ρ (u, v))) y =
      (ρ / (σX * σY * (1 - ρ ^ 2))) * u - y / (σY ^ 2 * (1 - ρ ^ 2)) := by
    intro u
    have hfun : (fun v ↦ Real.log (bivNormalPDF σX σY ρ (u, v))) =
        fun v ↦ (Real.log C - u ^ 2 / (2 * (1 - ρ ^ 2) * σX ^ 2)) +
          ((ρ * u / (σX * σY * (1 - ρ ^ 2))) * v -
            (1 / (2 * (1 - ρ ^ 2) * σY ^ 2)) * v ^ 2) := by
      ext v
      rw [hlog u v]
      field_simp [hσX.ne', hσY.ne', h1ρ.ne']
      ring
    rw [hfun]
    have hd1 : HasDerivAt (fun v : ℝ ↦ (ρ * u / (σX * σY * (1 - ρ ^ 2))) * v)
        (ρ * u / (σX * σY * (1 - ρ ^ 2)) * 1) y :=
      (hasDerivAt_id y).const_mul _
    have hd2 : HasDerivAt (fun v : ℝ ↦ (1 / (2 * (1 - ρ ^ 2) * σY ^ 2)) * v ^ 2)
        ((1 / (2 * (1 - ρ ^ 2) * σY ^ 2)) * (2 * y ^ (2 - 1) * 1)) y :=
      ((hasDerivAt_id y).pow 2).const_mul _
    have hd : HasDerivAt
        (fun v ↦ (Real.log C - u ^ 2 / (2 * (1 - ρ ^ 2) * σX ^ 2)) +
          ((ρ * u / (σX * σY * (1 - ρ ^ 2))) * v -
            (1 / (2 * (1 - ρ ^ 2) * σY ^ 2)) * v ^ 2))
        (0 + (ρ * u / (σX * σY * (1 - ρ ^ 2)) * 1 -
          (1 / (2 * (1 - ρ ^ 2) * σY ^ 2)) * (2 * y ^ (2 - 1) * 1))) y :=
      (hasDerivAt_const y _).add (hd1.sub hd2)
    rw [hd.deriv]
    field_simp [hσX.ne', hσY.ne', h1ρ.ne']
    ring
  rw [hollandWangJones, funext hdy]
  have hdx : HasDerivAt
      (fun u : ℝ ↦ (ρ / (σX * σY * (1 - ρ ^ 2))) * u - y / (σY ^ 2 * (1 - ρ ^ 2)))
      ((ρ / (σX * σY * (1 - ρ ^ 2))) * 1 - 0) x :=
    ((hasDerivAt_id x).const_mul _).sub (hasDerivAt_const x _)
  rw [hdx.deriv]
  ring

/-- For every mean vector `μ : EuclideanSpace ℝ (Fin 2)` and positive-definite $2 \times 2$
covariance matrix `S : Matrix (Fin 2) (Fin 2) ℝ`, the Holland–Wang–Jones local dependence function
of the canonical bivariate Gaussian density
`p ↦ TauCeti.Probability.multivariateGaussianPDFReal μ S (WithLp.toLp 2 ![p.1, p.2])` equals the
constant `-(S⁻¹ 0 1)` at every point `(x, y) : ℝ × ℝ`. -/
theorem hollandWangJones_multivariateGaussianPDFReal (μ : EuclideanSpace ℝ (Fin 2))
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (x y : ℝ) :
    hollandWangJones
      (fun p : ℝ × ℝ ↦
        TauCeti.Probability.multivariateGaussianPDFReal μ S (WithLp.toLp 2 ![p.1, p.2])) x y =
      -(S⁻¹ 0 1) := by
  have hSymm : S.IsSymm := Matrix.isHermitian_iff_isSymm.mp hS.isHermitian
  have hA_symm : S⁻¹ 1 0 = S⁻¹ 0 1 := by
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [hSymm.apply 0 1]
  have hdet : 0 < S.det := hS.det_pos
  set C : ℝ := (2 * Real.pi) ^ (-(Fintype.card (Fin 2) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
  have hC : 0 < C := by positivity
  let f : ℝ × ℝ → ℝ := fun p ↦
    TauCeti.Probability.multivariateGaussianPDFReal μ S (WithLp.toLp 2 ![p.1, p.2])
  have hquad (u v : ℝ) :
      ⟪WithLp.toLp 2 ![u, v] - μ, S⁻¹.toEuclideanLin (WithLp.toLp 2 ![u, v] - μ)⟫ =
        S⁻¹ 0 0 * (u - μ 0) ^ 2 + 2 * S⁻¹ 0 1 * (u - μ 0) * (v - μ 1) +
          S⁻¹ 1 1 * (v - μ 1) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hA_symm]
    ring
  have hlog (u v : ℝ) : Real.log (f (u, v)) =
      Real.log C -
        (S⁻¹ 0 0 * (u - μ 0) ^ 2 + 2 * S⁻¹ 0 1 * (u - μ 0) * (v - μ 1) +
          S⁻¹ 1 1 * (v - μ 1) ^ 2) / 2 := by
    dsimp only [f]
    rw [congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def μ S) (WithLp.toLp 2 ![u, v]),
      Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp, hquad u v]
    ring
  have hdy (u : ℝ) : deriv (fun v ↦ Real.log (f (u, v))) y =
      -(S⁻¹ 0 1) * u + (S⁻¹ 0 1 * μ 0 - S⁻¹ 1 1 * (y - μ 1)) := by
    have hfun : (fun v ↦ Real.log (f (u, v))) =
        fun v ↦ (Real.log C - (1 / 2) * S⁻¹ 0 0 * (u - μ 0) ^ 2 +
            S⁻¹ 0 1 * (u - μ 0) * μ 1 - (1 / 2) * S⁻¹ 1 1 * μ 1 ^ 2) +
          ((-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * v -
            (1 / 2) * S⁻¹ 1 1 * v ^ 2) := by
      ext v
      rw [hlog u v]
      ring
    rw [hfun]
    have hd1 : HasDerivAt (fun v : ℝ ↦ (-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * v)
        ((-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * 1) y :=
      (hasDerivAt_id y).const_mul _
    have hd2 : HasDerivAt (fun v : ℝ ↦ ((1 / 2) * S⁻¹ 1 1) * v ^ 2)
        (((1 / 2) * S⁻¹ 1 1) * (2 * y ^ (2 - 1) * 1)) y :=
      ((hasDerivAt_id y).pow 2).const_mul _
    have hd : HasDerivAt
        (fun v ↦ (Real.log C - (1 / 2) * S⁻¹ 0 0 * (u - μ 0) ^ 2 +
            S⁻¹ 0 1 * (u - μ 0) * μ 1 - (1 / 2) * S⁻¹ 1 1 * μ 1 ^ 2) +
          ((-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * v -
            ((1 / 2) * S⁻¹ 1 1) * v ^ 2))
        (0 + ((-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * 1 -
          ((1 / 2) * S⁻¹ 1 1) * (2 * y ^ (2 - 1) * 1))) y :=
      (hasDerivAt_const y _).add (hd1.sub hd2)
    have hassoc : (fun v ↦ (Real.log C - (1 / 2) * S⁻¹ 0 0 * (u - μ 0) ^ 2 +
          S⁻¹ 0 1 * (u - μ 0) * μ 1 - (1 / 2) * S⁻¹ 1 1 * μ 1 ^ 2) +
        ((-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * v -
          (1 / 2) * S⁻¹ 1 1 * v ^ 2)) =
        (fun v ↦ (Real.log C - (1 / 2) * S⁻¹ 0 0 * (u - μ 0) ^ 2 +
          S⁻¹ 0 1 * (u - μ 0) * μ 1 - (1 / 2) * S⁻¹ 1 1 * μ 1 ^ 2) +
        ((-S⁻¹ 0 1 * (u - μ 0) + S⁻¹ 1 1 * μ 1) * v -
          ((1 / 2) * S⁻¹ 1 1) * v ^ 2)) := by
      ext v; ring
    rw [hassoc, hd.deriv]
    ring
  change deriv (fun u ↦ deriv (fun v ↦ Real.log (f (u, v))) y) x = -(S⁻¹ 0 1)
  rw [funext hdy]
  have hdx : HasDerivAt
      (fun u : ℝ ↦ -(S⁻¹ 0 1) * u + (S⁻¹ 0 1 * μ 0 - S⁻¹ 1 1 * (y - μ 1)))
      (-(S⁻¹ 0 1) * 1 + 0) x :=
    ((hasDerivAt_id x).const_mul _).add (hasDerivAt_const x _)
  rw [hdx.deriv]
  ring

end HollandWangJones

end Papers.arxiv_2411_05512
