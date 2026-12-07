module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyeon Kim, Joonhun Lee, Namhoon Cho,
   Sungjun Han, Wooseop Hwang, "Generalized Gaussian Temporal Difference Error for
   Uncertainty-aware Reinforcement Learning", arXiv:2408.02295 (v4),
   https://arxiv.org/abs/2408.02295. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02295.GeneralizedGaussian
public import TauCeti.Analysis.PositiveDefinite.FourierAtom

import PaperLib.Analysis.CompletelyMonotone.Schoenberg
import PaperLib.Analysis.SpecialFunctions.Polygamma
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import TauCeti.Analysis.Bochner.BochnerTheorem

/-!
# Positive Definiteness, Shape Monotonicity, and Second-Order Stochastic Dominance

This module formalizes the kernel positive-definiteness theorem, shape-dependent moment
properties, and second-order stochastic dominance theorem for the Generalized Gaussian
Distribution (GGD) in Section 3.1 (`ssec:ggd`, `sssec:theoretical`) and Appendix C
(`apdx:proof:ggd-nll`, `apdx:proof:ssd`) of `arXiv:2408.02295v4`.

## Main declarations

* `ggdKernel`, `ggdRadialKernel`: the unnormalized GGD density kernel
  $k_{\alpha,\beta}(x) = \exp(-(|x|/\alpha)^\beta)$ on `ℝ` and on any real inner-product space.
* `isPositiveDefiniteSub_ggdKernel`, `posSemidef_ggdKernel`,
  `isPositiveDefiniteSub_ggdRadialKernel`, `posSemidef_ggdRadialKernel`,
  `exists_isProbabilityMeasure_ggdKernel_eq_integral_fourierAtom`: positive definiteness of the
  GGD kernel for $\alpha > 0$ and $\beta \in (0, 2]$, with Bochner probability measure
  representation.
* `not_posSemidef_ggdKernel_of_two_lt`, `not_isPositiveDefiniteSub_ggdKernel_of_two_lt`,
  `not_posSemidef_ggdRadialKernel_of_two_lt`,
  `not_isPositiveDefiniteSub_ggdRadialKernel_of_two_lt`:
  sharpness showing positive definiteness fails for every $\beta > 2$.
* `strictAntiOn_ggdExcessKurtosis_Ioi`, `ggdExcessKurtosis_pos_of_lt_two`,
  `ggdExcessKurtosis_neg_of_two_lt`: strict monotonicity of excess kurtosis $\kappa(\beta)$ on
  $(0, \infty)$, leptokurticity ($\kappa(\beta) > 0$) on $(0, 2)$, and platykurticity on
  $(2, \infty)$.
* `strictAntiOn_ggdVariance_Ioc`, `tendsto_ggdVariance_atTop`,
  `not_antitoneOn_ggdVariance_Ioi`: strict decrease of fixed-scale variance
  $\sigma^2(\alpha, \beta)$ on $(0, 2]$, convergence to $\alpha^2 / 3$ as $\beta \to \infty$,
  and failure of global antitonicity on $(0, \infty)$.
* `secondOrderStochasticDominance_ggdMeasure`, `cdf_ggdMeasure_ssd_le_of_nonpos`,
  `two_rpow_one_div_ne_of_ne`: integrability and nonnegativity of
  $\int_{-\infty}^x [F_{X_1}(t) - F_{X_2}(t)]\,dt$ for $X_i \sim \mathrm{GGD}(0,
  2^{1/\beta_i}\alpha, \beta_i)$ with $0 < \beta_1 \le \beta_2$, plus the distinction from
  fixed-scale ($\alpha = 1$) parameterizations.

## Source correspondence

* `main.tex` (`arXiv:2408.02295v4`):
  - Section 3.1 (`\label{ssec:ggd}`), Remark `\label{rem:beta-head}` and
    `\label{rem:aleatoric-unc}`: leptokurticity, variance monotonicity on $(0, 2]$, and
    non-monotonicity on $(0, \infty)$.
  - Theorem 1 (`\label{thm:ggd-nll}`) and Appendix C.1 (`\label{apdx:proof:ggd-nll}`):
    positive definiteness for $\beta \in (0, 2]$ and scope boundary $\beta > 2$.
  - Theorem 2 (`\label{thm:ssd}`, `\label{eq:ssd}`) and Appendix C.2 (`\label{apdx:proof:ssd}`):
    second-order stochastic dominance and $2^{1/\beta_i}\alpha$ scale parameterization.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ComplexOrder Topology Real

namespace Papers.arxiv_2408_02295

/-! ### GGD Density Kernel, Positive Definiteness, and Sharpness for $\beta > 2$ -/

/-- Unnormalized Generalized Gaussian density kernel
$k_{\alpha,\beta}(x) = \exp(-(|x|/\alpha)^\beta)$ on `ℝ`. -/
def ggdKernel (α β x : ℝ) : ℝ :=
  Real.exp (-(|x| / α) ^ β)

lemma ggdKernel_def (α β x : ℝ) :
    ggdKernel α β x = Real.exp (-(|x| / α) ^ β) := by rw [ggdKernel]

lemma ggdKernel_pos (α β x : ℝ) : 0 < ggdKernel α β x := by
  rw [ggdKernel_def]
  exact Real.exp_pos _

lemma ggdKernel_nonneg (α β x : ℝ) : 0 ≤ ggdKernel α β x :=
  (ggdKernel_pos α β x).le

@[simp]
lemma ggdKernel_neg (α β x : ℝ) : ggdKernel α β (-x) = ggdKernel α β x := by
  simp [ggdKernel_def, abs_neg]

@[simp]
lemma ggdKernel_zero (α : ℝ) {β : ℝ} (hβ : 0 < β) : ggdKernel α β 0 = 1 := by
  simp [ggdKernel_def, hβ.ne']

lemma ggdKernel_one_eq (β x : ℝ) : ggdKernel 1 β x = Real.exp (-|x| ^ β) := by
  simp [ggdKernel_def]

lemma continuous_ggdKernel (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) : Continuous (ggdKernel α β) := by
  rw [funext (ggdKernel_def α β)]
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  exact ((continuous_abs.div_const α).rpow_const fun _ ↦ Or.inr hβ)

/-- Radial Generalized Gaussian density kernel
$k_{\alpha,\beta}(v) = \exp(-(\|v\|/\alpha)^\beta)$ on a seminormed real additive group `V`. -/
def ggdRadialKernel {V : Type*} [SeminormedAddCommGroup V] (α β : ℝ) (x : V) : ℝ :=
  Real.exp (-(‖x‖ / α) ^ β)

lemma ggdRadialKernel_def {V : Type*} [SeminormedAddCommGroup V] (α β : ℝ) (x : V) :
    ggdRadialKernel α β x = Real.exp (-(‖x‖ / α) ^ β) := by rw [ggdRadialKernel]

@[simp]
lemma ggdRadialKernel_real (α β x : ℝ) :
    ggdRadialKernel α β x = ggdKernel α β x := by
  simp [ggdRadialKernel_def, ggdKernel_def, Real.norm_eq_abs]

lemma ggdRadialKernel_pos {V : Type*} [SeminormedAddCommGroup V] (α β : ℝ) (x : V) :
    0 < ggdRadialKernel α β x := by
  rw [ggdRadialKernel_def]
  exact Real.exp_pos _

@[simp]
lemma ggdRadialKernel_neg {V : Type*} [SeminormedAddCommGroup V] (α β : ℝ) (x : V) :
    ggdRadialKernel α β (-x) = ggdRadialKernel α β x := by
  simp [ggdRadialKernel_def, norm_neg]

@[simp]
lemma ggdRadialKernel_zero {V : Type*} [SeminormedAddCommGroup V] (α : ℝ) {β : ℝ}
    (hβ : 0 < β) : ggdRadialKernel α β (0 : V) = 1 := by
  simp [ggdRadialKernel_def, hβ.ne']

lemma continuous_ggdRadialKernel {V : Type*} [SeminormedAddCommGroup V] (α : ℝ) {β : ℝ}
    (hβ : 0 ≤ β) : Continuous (ggdRadialKernel α β : V → ℝ) := by
  rw [funext (ggdRadialKernel_def α β)]
  refine Real.continuous_exp.comp (Continuous.neg ?_)
  exact ((continuous_norm.div_const α).rpow_const fun _ ↦ Or.inr hβ)

private lemma ggdRadialKernel_eq_exp_neg_mul {V : Type*} [SeminormedAddCommGroup V]
    {α β : ℝ} (hα : 0 < α) (x : V) :
    ggdRadialKernel α β x = Real.exp (-((α⁻¹ ^ β) * ‖x‖ ^ β)) := by
  rw [ggdRadialKernel_def, div_eq_mul_inv, mul_comm ‖x‖ α⁻¹,
    Real.mul_rpow (inv_nonneg.mpr hα.le) (norm_nonneg x)]

/-- **Theorem 1 (Radial positive definiteness, `thm:ggd-nll`)**: on any real inner-product space
`V`, for $\alpha > 0$ and $\beta \in (0, 2]$, the complexified radial GGD kernel
$x \mapsto \exp(-(\|x\|/\alpha)^\beta)$ satisfies `TauCeti.IsPositiveDefiniteSub`. -/
theorem isPositiveDefiniteSub_ggdRadialKernel {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    TauCeti.IsPositiveDefiniteSub (fun x : V ↦ (ggdRadialKernel α β x : ℂ)) := by
  have hcongr : (fun x : V ↦ (ggdRadialKernel α β x : ℂ)) =
      fun x : V ↦ (Real.exp (-((α⁻¹ ^ β) * ‖x‖ ^ β)) : ℂ) := by
    ext x
    rw [ggdRadialKernel_eq_exp_neg_mul hα]
  rw [hcongr]
  exact TauCeti.isPositiveDefiniteSub_exp_neg_mul_norm_rpow hβ₀ hβ₂ (by positivity)

/-- **Theorem 1 (Radial PSD kernel, `thm:ggd-nll`)**: on any real inner-product space `V`,
for $\alpha > 0$ and $\beta \in (0, 2]$, the kernel
$(x, y) \mapsto \exp(-(\|x - y\|/\alpha)^\beta)$ is positive semidefinite. -/
theorem posSemidef_ggdRadialKernel {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    Matrix.PosSemidef (fun x y : V ↦ ggdRadialKernel α β (x - y)) := by
  have hcongr : (fun x y : V ↦ ggdRadialKernel α β (x - y)) =
      fun x y : V ↦ Real.exp (-((α⁻¹ ^ β) * ‖x - y‖ ^ β)) := by
    ext x y
    rw [ggdRadialKernel_eq_exp_neg_mul hα]
  rw [hcongr]
  exact TauCeti.posSemidef_real_exp_neg_mul_norm_sub_rpow hβ₀ hβ₂ (by positivity)

/-- **Theorem 1 (Positive-definite function on `ℝ`, `thm:ggd-nll`)**: for every $\alpha > 0$ and
$\beta \in (0, 2]$, $x \mapsto \exp(-(|x|/\alpha)^\beta)$ is translation-positive-definite on `ℝ`.
-/
theorem isPositiveDefiniteSub_ggdKernel {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (ggdKernel α β x : ℂ)) := by
  simpa only [ggdRadialKernel_real] using
    isPositiveDefiniteSub_ggdRadialKernel (V := ℝ) hα hβ₀ hβ₂

/-- **Theorem 1 (Positive-definite kernel on `ℝ`, `thm:ggd-nll`)**: for every $\alpha > 0$ and
$\beta \in (0, 2]$, $(x, y) \mapsto \exp(-(|x - y|/\alpha)^\beta)$ is positive semidefinite. -/
theorem posSemidef_ggdKernel {α β : ℝ} (hα : 0 < α) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    Matrix.PosSemidef (fun x y : ℝ ↦ ggdKernel α β (x - y)) := by
  simpa only [ggdRadialKernel_real] using posSemidef_ggdRadialKernel (V := ℝ) hα hβ₀ hβ₂

/-- **Bochner representation (`apdx:proof:ggd-nll`)**: for $\alpha > 0$ and $\beta \in (0, 2]$,
$x \mapsto \exp(-(|x|/\alpha)^\beta)$ is the Fourier transform of a unique finite Borel measure
on `ℝ`. -/
theorem exists_isFiniteMeasure_ggdKernel_eq_integral_fourierAtom {α β : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    ∃! μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ x : ℝ, (ggdKernel α β x : ℂ) = ∫ q : ℝ, TauCeti.fourierAtom x q ∂μ := by
  rw [← TauCeti.bochner]
  exact ⟨Complex.continuous_ofReal.comp (continuous_ggdKernel α hβ₀.le),
    isPositiveDefiniteSub_ggdKernel hα hβ₀ hβ₂⟩

/-- **Bochner probability measure (`apdx:proof:ggd-nll`)**: since $k_{\alpha,\beta}(0) = 1$,
the representing Bochner measure for $\alpha > 0$ and $\beta \in (0, 2]$ is a unique Borel
probability measure on `ℝ`. -/
theorem exists_isProbabilityMeasure_ggdKernel_eq_integral_fourierAtom {α β : ℝ}
    (hα : 0 < α) (hβ₀ : 0 < β) (hβ₂ : β ≤ 2) :
    ∃! μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ∀ x : ℝ, (ggdKernel α β x : ℂ) = ∫ q : ℝ, TauCeti.fourierAtom x q ∂μ := by
  rw [← TauCeti.bochner_probabilityMeasure]
  refine ⟨Complex.continuous_ofReal.comp (continuous_ggdKernel α hβ₀.le),
    isPositiveDefiniteSub_ggdKernel hα hβ₀ hβ₂, ?_⟩
  simp [hβ₀]

/-- **3-point sharpness witness for $\beta > 2$**: when $\alpha > 0$ and $\beta > 2$, evaluating
the GGD kernel at three equispaced points $0, h, 2h$ with second-difference weights $(1, -2, 1)$
yields a strictly negative quadratic form for sufficiently small $h > 0$. -/
theorem exists_three_point_neg_ggdKernel {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    ∃ h : ℝ, 0 < h ∧
      let v : Fin 3 → ℝ := ![0, h, 2 * h]
      let c : Fin 3 → ℝ := ![1, -2, 1]
      ∑ i, ∑ j, c i * c j * ggdKernel α β (v i - v j) < 0 := by
  have hβ₀ : 0 < β := by linarith
  let f : ℝ → ℝ := fun u ↦ 6 - 8 * Real.exp (-u) + 2 * Real.exp (-(2 ^ β * u))
  have hf0 : f 0 = 0 := by norm_num [f]
  have hf_deriv : HasDerivAt f (8 - 2 * 2 ^ β) 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-(2 ^ β * u))) (-(2 ^ β)) 0 := by
      have hmul : HasDerivAt (fun u : ℝ ↦ -(2 ^ β * u)) (-(2 ^ β)) 0 :=
        (hasDerivAt_mul_const (-(2 ^ β))).congr_of_eventuallyEq
          (Eventually.of_forall fun u ↦ by dsimp; ring)
      simpa using hmul.exp
    have hcomb := ((hasDerivAt_const (0 : ℝ) (6 : ℝ)).sub (h1.const_mul 8)).add (h2.const_mul 2)
    convert hcomb using 1
    ring
  have h2pow : (4 : ℝ) < (2 : ℝ) ^ β := by
    simpa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num] using
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hβ
  have hderiv_neg : 8 - 2 * (2 : ℝ) ^ β < 0 := by linarith
  have htend := hf_deriv.tendsto_slope_zero_right
  rw [hf0] at htend
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u⁻¹ • (f (0 + u) - 0) < 0 :=
    htend.eventually (gt_mem_nhds hderiv_neg)
  have hev_pos : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u, hu_pos, hu_neg⟩ := (hev_pos.and hev).exists
  simp only [zero_add, smul_eq_mul, sub_zero] at hu_neg
  have hfu : f u < 0 := by
    by_contra hle
    have hnonneg : 0 ≤ f u := le_of_not_gt hle
    have : 0 ≤ u⁻¹ * f u := mul_nonneg (inv_nonneg.mpr hu_pos.le) hnonneg
    linarith
  let h : ℝ := α * u ^ (1 / β)
  have hh_pos : 0 < h := mul_pos hα (Real.rpow_pos_of_pos hu_pos _)
  refine ⟨h, hh_pos, ?_⟩
  dsimp only
  have hkh : ggdKernel α β h = Real.exp (-u) := by
    rw [ggdKernel_def, abs_of_pos hh_pos]
    congr 2
    dsimp [h]
    rw [mul_div_cancel_left₀ _ hα.ne', ← Real.rpow_mul hu_pos.le,
      one_div_mul_cancel hβ₀.ne', Real.rpow_one]
  have hk2h : ggdKernel α β (2 * h) = Real.exp (-(2 ^ β * u)) := by
    rw [ggdKernel_def, abs_of_pos (by positivity : 0 < 2 * h)]
    congr 2
    dsimp [h]
    rw [show 2 * (α * u ^ (1 / β)) / α = 2 * u ^ (1 / β) by field_simp [hα.ne'],
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg hu_pos.le _),
      ← Real.rpow_mul hu_pos.le, one_div_mul_cancel hβ₀.ne', Real.rpow_one]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, sub_zero, zero_sub, sub_self, show h - 2 * h = -h by ring,
    show 2 * h - h = h by ring, ggdKernel_zero _ hβ₀, ggdKernel_neg, hkh, hk2h]
  linarith [show f u = 6 - 8 * Real.exp (-u) + 2 * Real.exp (-(2 ^ β * u)) from rfl]

/-- **Scope sharpness of Theorem 1 (`thm:ggd-nll`, kernel form)**: for every $\alpha > 0$ and
$\beta > 2$, the GGD kernel $(x, y) \mapsto \exp(-(|x - y|/\alpha)^\beta)$ is NOT positive
semidefinite on `ℝ`. -/
theorem not_posSemidef_ggdKernel_of_two_lt {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    ¬ Matrix.PosSemidef (fun x y : ℝ ↦ ggdKernel α β (x - y)) := by
  intro hpsd
  obtain ⟨h, _, hneg⟩ := exists_three_point_neg_ggdKernel hα hβ
  dsimp only at hneg
  let M : Matrix ℝ ℝ ℝ := Matrix.of (fun x y : ℝ ↦ ggdKernel α β (x - y))
  have hpsd' : M.PosSemidef := hpsd
  let v : Fin 3 → ℝ := ![0, h, 2 * h]
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have hq := (hpsd'.submatrix v).dotProduct_mulVec_nonneg c
  have hsum : star c ⬝ᵥ (M.submatrix v v).mulVec c =
      ∑ i, ∑ j, c i * c j * ggdKernel α β (v i - v j) := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.submatrix_apply, M,
      Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsum] at hq
  linarith

/-- **Scope sharpness of Theorem 1 (`thm:ggd-nll`, function form)**: for every $\alpha > 0$ and
$\beta > 2$, $x \mapsto \exp(-(|x|/\alpha)^\beta)$ is NOT positive definite on `ℝ`. -/
theorem not_isPositiveDefiniteSub_ggdKernel_of_two_lt {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    ¬ TauCeti.IsPositiveDefiniteSub (fun x : ℝ ↦ (ggdKernel α β x : ℂ)) := by
  intro hpd
  obtain ⟨h, _, hneg⟩ := exists_three_point_neg_ggdKernel hα hβ
  dsimp only at hneg
  let v : Fin 3 → ℝ := ![0, h, 2 * h]
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have hq := hpd.sum_nonneg (fun i ↦ (c i : ℂ)) v
  have hre : 0 ≤ (∑ i, ∑ j, (c i : ℂ) * starRingEnd ℂ (c j : ℂ) *
      (ggdKernel α β (v i - v j) : ℂ)).re := (Complex.nonneg_iff.mp hq).1
  have hval : (∑ i, ∑ j, (c i : ℂ) * starRingEnd ℂ (c j : ℂ) *
      (ggdKernel α β (v i - v j) : ℂ)).re =
      ∑ i, ∑ j, c i * c j * ggdKernel α β (v i - v j) := by
    simp only [Complex.conj_ofReal, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hval] at hre
  linarith

private lemma exists_unit_vec_of_nontrivial (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] : ∃ e : V, ‖e‖ = 1 := by
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : V)
  refine ⟨‖e₀‖⁻¹ • e₀, ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg e₀)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]

/-- **Scope sharpness on nontrivial real inner-product spaces**: for any nontrivial real
inner-product space `V`, $\alpha > 0$, and $\beta > 2$, the radial GGD kernel is NOT positive
semidefinite. -/
theorem not_posSemidef_ggdRadialKernel_of_two_lt {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [Nontrivial V] {α β : ℝ} (hα : 0 < α) (hβ : 2 < β) :
    ¬ Matrix.PosSemidef (fun x y : V ↦ ggdRadialKernel α β (x - y)) := by
  intro hpsd
  obtain ⟨e, he⟩ := exists_unit_vec_of_nontrivial V
  let M : Matrix V V ℝ := Matrix.of (fun x y : V ↦ ggdRadialKernel α β (x - y))
  have hpsd' : M.PosSemidef := hpsd
  have hsub := hpsd'.submatrix (fun t : ℝ ↦ t • e)
  have heq : M.submatrix (fun t : ℝ ↦ t • e) (fun t : ℝ ↦ t • e) =
      Matrix.of (fun x y : ℝ ↦ ggdKernel α β (x - y)) := by
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.of_apply, M, ggdRadialKernel_def, ggdKernel_def,
      ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
  rw [heq] at hsub
  exact not_posSemidef_ggdKernel_of_two_lt hα hβ hsub

/-- **Scope sharpness (function form on nontrivial inner-product spaces)**: for any nontrivial
real inner-product space `V`, $\alpha > 0$, and $\beta > 2$, the radial GGD kernel is NOT
translation-positive-definite. -/
theorem not_isPositiveDefiniteSub_ggdRadialKernel_of_two_lt {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nontrivial V] {α β : ℝ}
    (hα : 0 < α) (hβ : 2 < β) :
    ¬ TauCeti.IsPositiveDefiniteSub (fun x : V ↦ (ggdRadialKernel α β x : ℂ)) := by
  intro hpd
  obtain ⟨e, he⟩ := exists_unit_vec_of_nontrivial V
  obtain ⟨h, _, hneg⟩ := exists_three_point_neg_ggdKernel hα hβ
  dsimp only at hneg
  let v : Fin 3 → V := ![0, h • e, (2 * h) • e]
  let c : Fin 3 → ℝ := ![1, -2, 1]
  have hq := hpd.sum_nonneg (fun i ↦ (c i : ℂ)) v
  have hre : 0 ≤ (∑ i, ∑ j, (c i : ℂ) * starRingEnd ℂ (c j : ℂ) *
      (ggdRadialKernel α β (v i - v j) : ℂ)).re := (Complex.nonneg_iff.mp hq).1
  have hv_eq : ∀ i j : Fin 3,
      ggdRadialKernel α β (v i - v j) =
        ggdKernel α β ((![0, h, 2 * h] i) - ![0, h, 2 * h] j) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [v, ggdRadialKernel_def, ggdKernel_def, ← sub_smul, norm_smul, he, Real.norm_eq_abs]
  have hval : (∑ i, ∑ j, (c i : ℂ) * starRingEnd ℂ (c j : ℂ) *
      (ggdRadialKernel α β (v i - v j) : ℂ)).re =
      ∑ i, ∑ j, c i * c j * ggdKernel α β ((![0, h, 2 * h] i) - ![0, h, 2 * h] j) := by
    simp only [Complex.conj_ofReal, Complex.re_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hv_eq]
  rw [hval] at hre
  linarith

/-! ### Excess Kurtosis Monotonicity and Leptokurticity ($\kappa(\beta) > 0$ on $(0, 2)$) -/

private lemma digamma_five_add_one_sub_six_digamma_three_pos {u : ℝ} (hu : 0 < u) :
    0 < 5 * Real.digamma (5 * u) + Real.digamma u - 6 * Real.digamma (3 * u) := by
  have hu3 : 0 < 3 * u := by positivity
  have hu5 : 0 < 5 * u := by positivity
  have hd53 := Real.digamma_sub_digamma_eq_integral hu3 hu5
  have hd31 := Real.digamma_sub_digamma_eq_integral hu hu3
  have hi53 := Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi hu3 hu5
  have hi31 := Real.integrableOn_exp_sub_exp_div_one_sub_exp_Ioi hu hu3
  let K : ℝ → ℝ := fun t ↦
    (5 * (Real.exp (-3 * u * t) - Real.exp (-5 * u * t)) -
      (Real.exp (-u * t) - Real.exp (-3 * u * t))) / (1 - Real.exp (-t))
  have hK_int : IntegrableOn K (Ioi 0) := by
    have hcomb : IntegrableOn
        (fun t : ℝ ↦
          5 * ((Real.exp (-(3 * u) * t) - Real.exp (-(5 * u) * t)) / (1 - Real.exp (-t))) -
          (Real.exp (-u * t) - Real.exp (-(3 * u) * t)) / (1 - Real.exp (-t))) (Ioi 0) :=
      (hi53.const_mul 5).sub hi31
    refine hcomb.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp [K]
    simp only [neg_mul]
    ring
  have hK_eq : 5 * Real.digamma (5 * u) + Real.digamma u - 6 * Real.digamma (3 * u) =
      ∫ t in Ioi (0 : ℝ), K t := by
    have hlin : 5 * Real.digamma (5 * u) + Real.digamma u - 6 * Real.digamma (3 * u) =
        5 * (Real.digamma (5 * u) - Real.digamma (3 * u)) -
          (Real.digamma (3 * u) - Real.digamma u) := by ring
    rw [hlin, hd53, hd31, ← integral_const_mul, ← integral_sub (hi53.const_mul 5) hi31]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp [K]
    ring_nf
  let N : ℝ → ℝ := fun t ↦
    5 * (Real.exp (-3 * u * t) - Real.exp (-5 * u * t)) -
      (Real.exp (-u * t) - Real.exp (-3 * u * t))
  let f₁ : ℝ → ℝ := fun t ↦ 6 * Real.exp ((-3 * u) * t)
  let f₂ : ℝ → ℝ := fun t ↦ 5 * Real.exp ((-5 * u) * t)
  let f₃ : ℝ → ℝ := fun t ↦ Real.exp ((-u) * t)
  have hi1 : IntegrableOn f₃ (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
  have hi3 : IntegrableOn (fun t : ℝ ↦ Real.exp ((-3 * u) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hi5 : IntegrableOn (fun t : ℝ ↦ Real.exp ((-5 * u) * t)) (Ioi 0) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hf1 : IntegrableOn f₁ (Ioi 0) := hi3.const_mul 6
  have hf2 : IntegrableOn f₂ (Ioi 0) := hi5.const_mul 5
  have hN_eq : ∀ t : ℝ, N t = (f₁ t - f₂ t) - f₃ t := fun t ↦ by
    dsimp [N, f₁, f₂, f₃]
    ring_nf
  have hN_int : IntegrableOn N (Ioi 0) :=
    ((hf1.sub hf2).sub hi1).congr_fun (fun t _ ↦ (hN_eq t).symm) measurableSet_Ioi
  have hN_val : ∫ t in Ioi (0 : ℝ), N t = 0 := by
    have h12 : IntegrableOn (fun t : ℝ ↦ f₁ t - f₂ t) (Ioi 0) := hf1.sub hf2
    have hcongr : ∫ t in Ioi (0 : ℝ), N t =
        ∫ t in Ioi (0 : ℝ), ((fun t : ℝ ↦ f₁ t - f₂ t) t - f₃ t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hN_eq t
    rw [hcongr, integral_sub h12 hi1, integral_sub hf1 hf2]
    dsimp [f₁, f₂, f₃]
    rw [integral_const_mul, integral_const_mul,
      integral_exp_mul_Ioi (by linarith) 0, integral_exp_mul_Ioi (by linarith) 0,
      integral_exp_mul_Ioi (by linarith) 0]
    simp only [mul_zero, Real.exp_zero]
    field_simp [hu.ne']
    ring
  let t₀ : ℝ := Real.log 5 / (2 * u)
  have ht₀_pos : 0 < t₀ := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hden0_pos : 0 < 1 - Real.exp (-t₀) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht₀_pos))
  let c : ℝ := 1 / (1 - Real.exp (-t₀))
  let D : ℝ → ℝ := fun t ↦ K t - c * N t
  have hD_int : IntegrableOn D (Ioi 0) := hK_int.sub (hN_int.const_mul c)
  have hD_eq : ∫ t in Ioi (0 : ℝ), K t = ∫ t in Ioi (0 : ℝ), D t := by
    rw [integral_sub hK_int (hN_int.const_mul c), integral_const_mul, hN_val, mul_zero, sub_zero]
  have hN_fact : ∀ t : ℝ, N t =
      Real.exp (-u * t) * (1 - Real.exp (-2 * u * t)) * (5 * Real.exp (-2 * u * t) - 1) := by
    intro t
    have h3 : Real.exp (-3 * u * t) = Real.exp (-u * t) * Real.exp (-2 * u * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h5 : Real.exp (-5 * u * t) =
        Real.exp (-u * t) * Real.exp (-2 * u * t) * Real.exp (-2 * u * t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    dsimp [N]
    rw [h3, h5]
    ring
  have hD_fact : ∀ t : ℝ, D t = (1 / (1 - Real.exp (-t)) - c) * N t := fun t ↦ by
    dsimp [D, K]; ring
  have h5exp : Real.exp (-2 * u * t₀) = 1 / 5 := by
    have : -2 * u * t₀ = -Real.log 5 := by dsimp [t₀]; field_simp [hu.ne']
    rw [this, Real.exp_neg, Real.exp_log (by norm_num), one_div]
  have hD_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ D t := by
    intro t (ht : 0 < t)
    rw [hD_fact t, hN_fact t]
    have hden_pos : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
    have h1_pos : 0 < 1 - Real.exp (-2 * u * t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    rcases le_total t t₀ with htt₀ | ht₀t
    · have hA : 0 ≤ 1 / (1 - Real.exp (-t)) - c := by
        dsimp [c]
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le hden_pos
          (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1)
      have hB : 0 ≤ 5 * Real.exp (-2 * u * t) - 1 := by
        have hex : 1 / 5 ≤ Real.exp (-2 * u * t) := by
          rw [← h5exp]
          exact Real.exp_le_exp.mpr (by nlinarith)
        linarith
      exact mul_nonneg hA (mul_nonneg (mul_nonneg (Real.exp_pos _).le h1_pos.le) hB)
    · have hA : 1 / (1 - Real.exp (-t)) - c ≤ 0 := by
        dsimp [c]
        rw [sub_nonpos]
        exact one_div_le_one_div_of_le hden0_pos
          (sub_le_sub_left (Real.exp_le_exp.mpr (by linarith)) 1)
      have hB : 5 * Real.exp (-2 * u * t) - 1 ≤ 0 := by
        have hex : Real.exp (-2 * u * t) ≤ 1 / 5 := by
          rw [← h5exp]
          exact Real.exp_le_exp.mpr (by nlinarith)
        linarith
      have hprod : 0 ≤ (1 / (1 - Real.exp (-t)) - c) * (5 * Real.exp (-2 * u * t) - 1) :=
        mul_nonneg_of_nonpos_of_nonpos hA hB
      have hmid : 0 ≤ Real.exp (-u * t) * (1 - Real.exp (-2 * u * t)) :=
        mul_nonneg (Real.exp_pos _).le h1_pos.le
      rw [show (1 / (1 - Real.exp (-t)) - c) *
          (Real.exp (-u * t) * (1 - Real.exp (-2 * u * t)) * (5 * Real.exp (-2 * u * t) - 1)) =
          ((1 / (1 - Real.exp (-t)) - c) * (5 * Real.exp (-2 * u * t) - 1)) *
            (Real.exp (-u * t) * (1 - Real.exp (-2 * u * t))) by ring]
      exact mul_nonneg hprod hmid
  have hD_pos_Ioo : ∀ t ∈ Ioo 0 t₀, 0 < D t := by
    intro t ⟨ht0, htt0⟩
    rw [hD_fact t, hN_fact t]
    have hden_pos : 0 < 1 - Real.exp (-t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht0))
    have h1_pos : 0 < 1 - Real.exp (-2 * u * t) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
    have hA : 0 < 1 / (1 - Real.exp (-t)) - c := by
      dsimp [c]
      rw [sub_pos]
      exact one_div_lt_one_div_of_lt hden_pos
        (sub_lt_sub_left (Real.exp_lt_exp.mpr (by linarith)) 1)
    have hB : 0 < 5 * Real.exp (-2 * u * t) - 1 := by
      have hex : 1 / 5 < Real.exp (-2 * u * t) := by
        rw [← h5exp]
        exact Real.exp_lt_exp.mpr (by nlinarith)
      linarith
    exact mul_pos hA (mul_pos (mul_pos (Real.exp_pos _) h1_pos) hB)
  rw [hK_eq, hD_eq, MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono hD_nonneg) hD_int]
  have hsub : Ioo 0 t₀ ⊆ Function.support D ∩ Ioi 0 := fun t ht ↦
    ⟨Function.mem_support.mpr (hD_pos_Ioo t ht).ne', ht.1⟩
  exact lt_of_lt_of_le (by simp [ht₀_pos]) (measure_mono hsub)

/-- **Strict monotonicity of excess kurtosis (`ssec:ggd`)**: $\beta \mapsto \kappa(\beta)$ is
strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_ggdExcessKurtosis_Ioi : StrictAntiOn ggdExcessKurtosis (Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦
    Real.log (Real.Gamma (5 * u)) + Real.log (Real.Gamma u) - 2 * Real.log (Real.Gamma (3 * u))
  have hg_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt g (5 * Real.digamma (5 * u) + Real.digamma u - 6 * Real.digamma (3 * u)) u := by
    intro u (hu : 0 < u)
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma t)) (Real.digamma u) u :=
      Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (3 * t)))
        (3 * Real.digamma (3 * u)) u := by
      have hc := (Real.hasDerivAt_log_Gamma (x := 3 * u) fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp u ((hasDerivAt_id u).const_mul 3)
      simpa [Function.comp_def, mul_comm] using hc
    have hd5 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (5 * t)))
        (5 * Real.digamma (5 * u)) u := by
      have hc := (Real.hasDerivAt_log_Gamma (x := 5 * u) fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp u ((hasDerivAt_id u).const_mul 5)
      simpa [Function.comp_def, mul_comm] using hc
    have hcomb := (hd5.add hd1).sub (hd3.const_mul 2)
    convert hcomb using 1
    ring
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      rw [(hg_deriv u hu).deriv]
      exact digamma_five_add_one_sub_six_digamma_three_pos hu
  have hratio_mono :
      StrictMonoOn (fun u : ℝ ↦ Real.Gamma (5 * u) * Real.Gamma u / Real.Gamma (3 * u) ^ 2)
        (Ioi 0) := by
    intro u hu v hv huv
    have hEq (w : ℝ) (hw : 0 < w) :
        Real.Gamma (5 * w) * Real.Gamma w / Real.Gamma (3 * w) ^ 2 = Real.exp (g w) := by
      have h5 : 0 < Real.Gamma (5 * w) := Real.Gamma_pos_of_pos (by positivity)
      have h1 : 0 < Real.Gamma w := Real.Gamma_pos_of_pos hw
      have h3 : 0 < Real.Gamma (3 * w) := Real.Gamma_pos_of_pos (by positivity)
      dsimp [g]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log h5, Real.exp_log h1,
        show (2 : ℝ) * Real.log (Real.Gamma (3 * w)) =
          ((2 : ℕ) : ℝ) * Real.log (Real.Gamma (3 * w)) by norm_num,
        Real.exp_nat_mul, Real.exp_log h3]
    dsimp only
    rw [hEq u hu, hEq v hv]
    exact Real.exp_lt_exp.mpr (hg_mono hu hv huv)
  intro β₁ (hβ₁ : 0 < β₁) β₂ (hβ₂ : 0 < β₂) hβ
  have h1 : (0 : ℝ) < 1 / β₂ := one_div_pos.mpr hβ₂
  have h2 : (0 : ℝ) < 1 / β₁ := one_div_pos.mpr hβ₁
  have hlt : 1 / β₂ < 1 / β₁ := one_div_lt_one_div_of_lt hβ₁ hβ
  have hm := hratio_mono h1 h2 hlt
  dsimp only at hm
  have ha : 5 * (1 / β₁) = 5 / β₁ := by ring
  have hb : 3 * (1 / β₁) = 3 / β₁ := by ring
  have hc : 5 * (1 / β₂) = 5 / β₂ := by ring
  have hd : 3 * (1 / β₂) = 3 / β₂ := by ring
  rw [ha, hb, hc, hd] at hm
  simp only [ggdExcessKurtosis_def]
  linarith

/-- **Leptokurticity (`ssec:ggd`)**: for $\beta \in (0, 2)$, the Generalized Gaussian
distribution is strictly leptokurtic ($\kappa(\beta) > 0$). -/
theorem ggdExcessKurtosis_pos_of_lt_two {β : ℝ} (hβ₀ : 0 < β) (hβ₂ : β < 2) :
    0 < ggdExcessKurtosis β := by
  have h := strictAntiOn_ggdExcessKurtosis_Ioi hβ₀ (by norm_num : (2 : ℝ) ∈ Ioi 0) hβ₂
  simpa [ggdExcessKurtosis_two] using h

/-- **Platykurticity (`ssec:ggd`)**: for $\beta > 2$, the Generalized Gaussian distribution has
negative excess kurtosis ($\kappa(\beta) < 0$). -/
theorem ggdExcessKurtosis_neg_of_two_lt {β : ℝ} (hβ : 2 < β) :
    ggdExcessKurtosis β < 0 := by
  have h := strictAntiOn_ggdExcessKurtosis_Ioi
    (by norm_num : (2 : ℝ) ∈ Ioi 0) (mem_Ioi.mpr (by linarith)) hβ
  simpa [ggdExcessKurtosis_two] using h

/-! ### Fixed-Scale Variance Monotonicity on $(0, 2]$ and Global Non-Monotonicity -/

private lemma digamma_one_half_eq :
    Real.digamma (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  apply Complex.ofReal_injective
  rw [← Complex.digamma_ofReal]
  have hhalf : ((1 / 2 : ℝ) : ℂ) = 1 / 2 := by norm_num
  rw [hhalf, Complex.digamma_one_half, ← Complex.ofReal_ofNat, ← Complex.ofReal_log (by norm_num)]
  push_cast
  rfl

private lemma harmonic_sixteen_val :
    (harmonic 16 : ℝ) = 2436559 / 720720 := by
  have hq : harmonic 16 = 2436559 / 720720 := by
    simp only [harmonic]
    norm_num [Finset.sum_range_succ]
  rw [hq]
  push_cast
  rfl

private lemma digamma_three_halves_pos : 0 < Real.digamma (3 / 2) := by
  have hshift := Real.digamma_apply_add_one (x := (1 / 2 : ℝ)) fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h32 : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
  rw [h32, one_div_one_div, digamma_one_half_eq] at hshift
  have hγ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 16
  have hseq : Real.eulerMascheroniSeq' 16 = (harmonic 16 : ℝ) - 4 * Real.log 2 := by
    simp only [Real.eulerMascheroniSeq', OfNat.ofNat_ne_zero, ↓reduceIte]
    have h16 : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.log_pow]
    ring
  rw [hseq, harmonic_sixteen_val] at hγ
  linarith [Real.log_two_gt_d9]

/-- **Fixed-scale variance monotonicity on $(0, 2]$ (`rem:beta-head`, `rem:aleatoric-unc`)**:
for every $\alpha > 0$, $\beta \mapsto \mathrm{ggdVariance}\,\alpha\,\beta$ is strictly decreasing
on $(0, 2]$. -/
theorem strictAntiOn_ggdVariance_Ioc {α : ℝ} (hα : 0 < α) :
    StrictAntiOn (ggdVariance α) (Ioc 0 2) := by
  let h : ℝ → ℝ := fun u ↦ Real.log (Real.Gamma (3 * u)) - Real.log (Real.Gamma u)
  have hh_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt h (3 * Real.digamma (3 * u) - Real.digamma u) u := by
    intro u (hu : 0 < u)
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma t)) (Real.digamma u) u :=
      Real.hasDerivAt_log_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (3 * t)))
        (3 * Real.digamma (3 * u)) u := by
      have hc := (Real.hasDerivAt_log_Gamma (x := 3 * u) fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp u ((hasDerivAt_id u).const_mul 3)
      simpa [Function.comp_def, mul_comm] using hc
    exact hd3.sub hd1
  have hh_mono : StrictMonoOn h (Ici (1 / 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (1 / 2 : ℝ)) ?_ ?_
    · intro u hu
      have hu_half : 1 / 2 ≤ u := hu
      exact (hh_deriv u (mem_Ioi.mpr (by linarith))).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu_half : 1 / 2 < u := hu
      have hu_pos : 0 < u := by linarith
      rw [(hh_deriv u hu_pos).deriv]
      have hmono_diff : Real.digamma u < Real.digamma (3 * u) :=
        Real.strictMonoOn_digamma_Ioi hu_pos (mem_Ioi.mpr (by linarith)) (by linarith)
      have h32 : Real.digamma (3 / 2) ≤ Real.digamma (3 * u) :=
        Real.strictMonoOn_digamma_Ioi.monotoneOn
          (by norm_num : (3 / 2 : ℝ) ∈ Ioi 0) (mem_Ioi.mpr (by linarith)) (by linarith)
      linarith [digamma_three_halves_pos]
  have hratio_mono :
      StrictMonoOn (fun u : ℝ ↦ Real.Gamma (3 * u) / Real.Gamma u) (Ici (1 / 2)) := by
    intro u hu v hv huv
    have hu_half : 1 / 2 ≤ u := hu
    have hv_half : 1 / 2 ≤ v := hv
    have hu_pos : 0 < u := by linarith
    have hv_pos : 0 < v := by linarith
    have hEq (w : ℝ) (hw : 0 < w) : Real.Gamma (3 * w) / Real.Gamma w = Real.exp (h w) := by
      have h3 : 0 < Real.Gamma (3 * w) := Real.Gamma_pos_of_pos (by positivity)
      have h1 : 0 < Real.Gamma w := Real.Gamma_pos_of_pos hw
      dsimp [h]
      rw [Real.exp_sub, Real.exp_log h3, Real.exp_log h1]
    dsimp only
    rw [hEq u hu_pos, hEq v hv_pos]
    exact Real.exp_lt_exp.mpr (hh_mono hu hv huv)
  intro β₁ hβ₁ β₂ hβ₂ hβ
  have h1 : 1 / 2 ≤ 1 / β₂ := by
    rw [le_div_iff₀ hβ₂.1]
    linarith [hβ₂.2]
  have h2 : 1 / 2 ≤ 1 / β₁ := by
    rw [le_div_iff₀ hβ₁.1]
    linarith [hβ₁.2]
  have hlt : 1 / β₂ < 1 / β₁ := one_div_lt_one_div_of_lt hβ₁.1 hβ
  have hm := hratio_mono h1 h2 hlt
  dsimp only at hm
  have h3a : 3 * (1 / β₁) = 3 / β₁ := by ring
  have h3b : 3 * (1 / β₂) = 3 / β₂ := by ring
  rw [h3a, h3b] at hm
  rw [ggdVariance_def, ggdVariance_def]
  exact mul_lt_mul_of_pos_left hm (sq_pos_of_pos hα)

/-- **Uniform-limit variance (`ssec:ggd`)**: as $\beta \to \infty$, the GGD variance
$\mathrm{ggdVariance}\,\alpha\,\beta$ converges to $\alpha^2 / 3$ (the variance of
$\mathrm{Uniform}(-\alpha, \alpha)$). -/
theorem tendsto_ggdVariance_atTop (α : ℝ) :
    Tendsto (ggdVariance α) atTop (𝓝 (α ^ 2 / 3)) := by
  have hev : (fun β : ℝ ↦ ggdVariance α β) =ᶠ[atTop]
      fun β : ℝ ↦ α ^ 2 * ((1 / 3) * (Real.Gamma (3 / β + 1) / Real.Gamma (1 / β + 1))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    rw [ggdVariance_def, Real.Gamma_add_one (by positivity),
      Real.Gamma_add_one (by positivity)]
    have h1 : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)).ne'
    have h3 : Real.Gamma (3 / β) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos (by norm_num) hβ)).ne'
    field_simp [hβ.ne', h1, h3]
  have hcont : ContinuousAt Real.Gamma 1 :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have h3 : Tendsto (fun β : ℝ ↦ Real.Gamma (3 / β + 1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun β : ℝ ↦ 3 / β + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at ht
    simpa [Real.Gamma_one, Function.comp_def] using hcont.tendsto.comp ht
  have h1 : Tendsto (fun β : ℝ ↦ Real.Gamma (1 / β + 1)) atTop (𝓝 1) := by
    have ht : Tendsto (fun β : ℝ ↦ 1 / β + 1) atTop (𝓝 (0 + 1)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
    rw [zero_add] at ht
    simpa [Real.Gamma_one, Function.comp_def] using hcont.tendsto.comp ht
  have hlim : Tendsto
      (fun β : ℝ ↦ α ^ 2 * ((1 / 3) * (Real.Gamma (3 / β + 1) / Real.Gamma (1 / β + 1))))
      atTop (𝓝 (α ^ 2 * ((1 / 3) * (1 / 1)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (h3.div h1 (by norm_num)))
  rw [show α ^ 2 * ((1 / 3 : ℝ) * (1 / 1)) = α ^ 2 / 3 by ring] at hlim
  exact hlim.congr' hev.symm

/-- At $\beta = 6$, the fixed-scale GGD variance already lies strictly below its
$\beta \to \infty$ limit $\alpha^2 / 3$. -/
theorem ggdVariance_six_lt_div_three {α : ℝ} (hα : 0 < α) :
    ggdVariance α 6 < α ^ 2 / 3 := by
  have hslope := Real.convexOn_Gamma.le_slope_of_hasDerivAt (x := 1) (y := 7 / 6)
    (by norm_num) (by norm_num) (by norm_num) Real.hasDerivAt_Gamma_one
  rw [slope_def_field, Real.Gamma_one] at hslope
  have h76 : (8 / 9 : ℝ) < Real.Gamma (7 / 6) := by
    have hγ := Real.eulerMascheroniConstant_lt_two_thirds
    have hmul : (-Real.eulerMascheroniConstant) * (7 / 6 - 1) ≤ Real.Gamma (7 / 6) - 1 := by
      have h0 : (0 : ℝ) < 7 / 6 - 1 := by norm_num
      exact (le_div_iff₀ h0).mp hslope
    linarith
  have h16 : (16 / 3 : ℝ) < Real.Gamma (1 / 6) := by
    have hrec := Real.Gamma_add_one (by norm_num : (1 / 6 : ℝ) ≠ 0)
    rw [show (1 / 6 : ℝ) + 1 = 7 / 6 by norm_num] at hrec
    linarith
  have hpi : √π < 16 / 9 := by
    have hsq : (√π) ^ 2 < (16 / 9 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt Real.pi_nonneg]
      linarith [Real.pi_lt_d2]
    nlinarith [Real.sqrt_nonneg π]
  have hratio : Real.Gamma (3 / 6) / Real.Gamma (1 / 6) < 1 / 3 := by
    rw [show (3 / 6 : ℝ) = 1 / 2 by norm_num, Real.Gamma_one_half_eq, div_lt_iff₀ (by linarith)]
    linarith
  rw [ggdVariance_def]
  calc
    α ^ 2 * (Real.Gamma (3 / 6) / Real.Gamma (1 / 6)) < α ^ 2 * (1 / 3) :=
      mul_lt_mul_of_pos_left hratio (sq_pos_of_pos hα)
    _ = α ^ 2 / 3 := by ring

/-- **Global non-monotonicity of fixed-scale variance (`ssec:ggd`)**: for every $\alpha > 0$,
$\beta \mapsto \mathrm{ggdVariance}\,\alpha\,\beta$ is NOT globally antitone on $(0, \infty)$. -/
theorem not_antitoneOn_ggdVariance_Ioi {α : ℝ} (hα : 0 < α) :
    ¬ AntitoneOn (ggdVariance α) (Ioi 0) := by
  intro hanti
  have h6 : ggdVariance α 6 < α ^ 2 / 3 := ggdVariance_six_lt_div_three hα
  have hev1 : ∀ᶠ β in atTop, ggdVariance α 6 < ggdVariance α β :=
    (tendsto_ggdVariance_atTop α).eventually (lt_mem_nhds h6)
  have hev2 : ∀ᶠ β in atTop, (6 : ℝ) ≤ β := eventually_ge_atTop 6
  obtain ⟨β, hβ6, hlt⟩ := (hev2.and hev1).exists
  have hle := hanti (by norm_num : (6 : ℝ) ∈ Ioi 0) (mem_Ioi.mpr (by linarith)) hβ6
  linarith

/-! ### Theorem 2: Second-Order Stochastic Dominance (`thm:ssd`, `eq:ssd`) -/

private lemma strictMonoOn_two_rpow_mul_gamma_add_one :
    StrictMonoOn (fun u : ℝ ↦ (2 : ℝ) ^ u * Real.Gamma (u + 1)) (Ioi 0) := by
  let g : ℝ → ℝ := fun u ↦ u * Real.log 2 + Real.log (Real.Gamma (u + 1))
  have hg_deriv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivAt g (Real.log 2 + Real.digamma (u + 1)) u := by
    intro u (hu : 0 < u)
    have hd1 : HasDerivAt (fun t : ℝ ↦ t * Real.log 2) (Real.log 2) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.log 2)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.log (Real.Gamma (t + 1)))
        (Real.digamma (u + 1)) u := by
      have hc := (Real.hasDerivAt_log_Gamma (x := u + 1) fun m ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) m]).comp u ((hasDerivAt_id u).add_const 1)
      simpa [Function.comp_def] using hc
    exact hd1.add hd2
  have hg_mono : StrictMonoOn g (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
    · exact fun u hu ↦ (hg_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ioi] at hu
      have hu_pos : 0 < u := hu
      rw [(hg_deriv u hu_pos).deriv]
      have hd : Real.digamma 1 < Real.digamma (u + 1) :=
        Real.strictMonoOn_digamma_Ioi
          (by norm_num : (1 : ℝ) ∈ Ioi 0) (mem_Ioi.mpr (by linarith)) (by linarith)
      rw [Real.digamma_one] at hd
      linarith [Real.eulerMascheroniConstant_lt_two_thirds, Real.log_two_gt_d9]
  intro u hu v hv huv
  have hu_pos : 0 < u := hu
  have hv_pos : 0 < v := hv
  have hEq (w : ℝ) (hw : 0 < w) :
      (2 : ℝ) ^ w * Real.Gamma (w + 1) = Real.exp (g w) := by
    have hγ : 0 < Real.Gamma (w + 1) := Real.Gamma_pos_of_pos (by positivity)
    dsimp [g]
    rw [Real.exp_add, Real.exp_log hγ, Real.rpow_def_of_pos (by norm_num),
      mul_comm (Real.log 2) w]
  dsimp only
  rw [hEq u hu_pos, hEq v hv_pos]
  exact Real.exp_lt_exp.mpr (hg_mono hu hv huv)

private lemma ggdPDFReal_ssd_eq {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : ℝ) :
    TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β) * α) β t =
      (2 * α * ((2 : ℝ) ^ (1 / β) * Real.Gamma (1 / β + 1)))⁻¹ *
        Real.exp (-((|t| / α) ^ β / 2)) := by
  have hs : 0 < 2 ^ (1 / β) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  rw [TauCeti.Probability.generalizedNormalPDFReal_of_pos hs hβ, sub_zero, abs_div, abs_of_pos hs,
    ← one_div]
  have hγ_add : Real.Gamma (1 / β + 1) = (1 / β) * Real.Gamma (1 / β) :=
    Real.Gamma_add_one (one_div_pos.mpr hβ).ne'
  have hγ_ne : Real.Gamma (1 / β) ≠ 0 := (Real.Gamma_pos_of_pos (one_div_pos.mpr hβ)).ne'
  have h2_ne : (2 : ℝ) ^ (1 / β) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hpref : β / (2 * (2 ^ (1 / β) * α) * Real.Gamma (1 / β)) =
      (2 * α * ((2 : ℝ) ^ (1 / β) * Real.Gamma (1 / β + 1)))⁻¹ := by
    rw [hγ_add]
    field_simp [hα.ne', hβ.ne', hγ_ne, h2_ne]
  have hexp : (|t| / (2 ^ (1 / β) * α)) ^ β = (|t| / α) ^ β / 2 := by
    rw [show |t| / (2 ^ (1 / β) * α) = (|t| / α) / 2 ^ (1 / β) by ring,
      Real.div_rpow (div_nonneg (abs_nonneg t) hα.le) (Real.rpow_nonneg (by norm_num) _),
      ← Real.rpow_mul (by norm_num), one_div_mul_cancel hβ.ne', Real.rpow_one]
  rw [hpref, hexp]

private lemma exists_density_crossing_ssd {α β₁ β₂ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ < β₂) :
    ∃ y₁ : ℝ, 0 < y₁ ∧
      (∀ t ∈ Icc (0 : ℝ) y₁,
        TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ t ≤
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ t) ∧
      (∀ t ∈ Ici y₁,
        TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ t ≤
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ t) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans hβ₁₂
  let p₁ : ℝ → ℝ := TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁
  let p₂ : ℝ → ℝ := TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂
  let c₁ : ℝ := (2 * α * ((2 : ℝ) ^ (1 / β₁) * Real.Gamma (1 / β₁ + 1)))⁻¹
  let c₂ : ℝ := (2 * α * ((2 : ℝ) ^ (1 / β₂) * Real.Gamma (1 / β₂ + 1)))⁻¹
  have hc₁_pos : 0 < c₁ := by
    have hγ : 0 < Real.Gamma (1 / β₁ + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hc₂_pos : 0 < c₂ := by
    have hγ : 0 < Real.Gamma (1 / β₂ + 1) := Real.Gamma_pos_of_pos (by positivity)
    positivity
  have hc₁_lt_c₂ : c₁ < c₂ := by
    have hmono := strictMonoOn_two_rpow_mul_gamma_add_one
      (one_div_pos.mpr hβ₂) (one_div_pos.mpr hβ₁) (one_div_lt_one_div_of_lt hβ₁ hβ₁₂)
    exact inv_strictAnti₀ (by positivity) (mul_lt_mul_of_pos_left hmono (by positivity))
  let κ : ℝ := Real.log (c₂ / c₁)
  have hκ_pos : 0 < κ := Real.log_pos (one_lt_div hc₁_pos |>.mpr hc₁_lt_c₂)
  let f : ℝ → ℝ := fun t ↦ κ + ((t / α) ^ β₁ - (t / α) ^ β₂) / 2
  have hp_eq : ∀ {t : ℝ}, 0 ≤ t →
      p₁ t = c₁ * Real.exp (-((t / α) ^ β₁ / 2)) ∧
        p₂ t = c₂ * Real.exp (-((t / α) ^ β₂ / 2)) := fun ht ↦ by
    dsimp [p₁, p₂, c₁, c₂]
    exact ⟨by rw [ggdPDFReal_ssd_eq hα hβ₁, abs_of_nonneg ht],
      by rw [ggdPDFReal_ssd_eq hα hβ₂, abs_of_nonneg ht]⟩
  have hc_exp : c₂ / c₁ = Real.exp κ := (Real.exp_log (div_pos hc₂_pos hc₁_pos)).symm
  have hf_le_iff : ∀ {t : ℝ}, 0 ≤ t → (p₁ t ≤ p₂ t ↔ 0 ≤ f t) := by
    intro t ht
    obtain ⟨hp1, hp2⟩ := hp_eq ht
    rw [hp1, hp2, ← le_div_iff₀' hc₁_pos, mul_div_right_comm, hc_exp, ← Real.exp_add,
      Real.exp_le_exp]
    dsimp [f]
    constructor <;> intro h <;> linarith
  have hf_ge_iff : ∀ {t : ℝ}, 0 ≤ t → (p₂ t ≤ p₁ t ↔ f t ≤ 0) := by
    intro t ht
    obtain ⟨hp1, hp2⟩ := hp_eq ht
    rw [hp1, hp2, ← div_le_iff₀' hc₁_pos, mul_div_right_comm, hc_exp, ← Real.exp_add,
      Real.exp_le_exp]
    dsimp [f]
    constructor <;> intro h <;> linarith
  let y_star : ℝ := α * (β₁ / β₂) ^ (1 / (β₂ - β₁))
  have hy_star_pos : 0 < y_star :=
    mul_pos hα (Real.rpow_pos_of_pos (div_pos hβ₁ hβ₂) _)
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt f
        ((β₁ * (t / α) ^ (β₁ - 1) - β₂ * (t / α) ^ (β₂ - 1)) / (2 * α)) t := by
    intro t (ht : 0 < t)
    have htα_ne : t / α ≠ 0 := (div_pos ht hα).ne'
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / α) (1 / α) t := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const α⁻¹
    have hd1 : HasDerivAt (fun x : ℝ ↦ (x / α) ^ β₁)
        ((β₁ * (t / α) ^ (β₁ - 1)) * (1 / α)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl htα_ne)).comp t hdiv
    have hd2 : HasDerivAt (fun x : ℝ ↦ (x / α) ^ β₂)
        ((β₂ * (t / α) ^ (β₂ - 1)) * (1 / α)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_rpow_const (Or.inl htα_ne)).comp t hdiv
    have hcomb := (hasDerivAt_const t κ).add ((hd1.sub hd2).div_const 2)
    convert hcomb using 1
    ring
  have hf_cont : ContinuousOn f (Ici 0) := by
    refine ContinuousOn.add continuousOn_const (ContinuousOn.div_const ?_ 2)
    exact ((continuous_id.div_const α).rpow_const fun _ ↦ Or.inr hβ₁.le).continuousOn.sub
      ((continuous_id.div_const α).rpow_const fun _ ↦ Or.inr hβ₂.le).continuousOn
  have hf_pos_le : ∀ t ∈ Icc (0 : ℝ) y_star, 0 < f t := by
    intro t ⟨ht0, hty⟩
    rcases ht0.eq_or_lt with rfl | ht_pos
    · simpa [f, Real.zero_rpow hβ₁.ne', Real.zero_rpow hβ₂.ne'] using hκ_pos
    · have hratio : (t / α) ^ (β₂ - β₁) ≤ β₁ / β₂ := by
        have htα_le : t / α ≤ (β₁ / β₂) ^ (1 / (β₂ - β₁)) := by
          rw [div_le_iff₀' hα]
          exact hty
        calc
          (t / α) ^ (β₂ - β₁) ≤ ((β₁ / β₂) ^ (1 / (β₂ - β₁))) ^ (β₂ - β₁) :=
            Real.rpow_le_rpow (div_nonneg ht_pos.le hα.le) htα_le (sub_pos.mpr hβ₁₂).le
          _ = β₁ / β₂ := by
            rw [← Real.rpow_mul (div_pos hβ₁ hβ₂).le, one_div_mul_cancel (sub_pos.mpr hβ₁₂).ne',
              Real.rpow_one]
      have hpow_ge : (t / α) ^ β₂ ≤ (t / α) ^ β₁ := by
        have hlt1 : (t / α) ^ (β₂ - β₁) ≤ 1 := hratio.trans (div_le_one hβ₂ |>.mpr hβ₁₂.le)
        have hmul := mul_le_mul_of_nonneg_left hlt1
          (Real.rpow_nonneg (div_nonneg ht_pos.le hα.le) β₁)
        rw [mul_one, ← Real.rpow_add (div_pos ht_pos hα)] at hmul
        simpa [add_sub_cancel] using hmul
      dsimp [f]
      linarith
  have hf_anti : StrictAntiOn f (Ici y_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici y_star) (hf_cont.mono fun _ hx ↦
      hy_star_pos.le.trans hx) ?_
    intro t ht
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := hy_star_pos.trans ht
    rw [(hf_deriv t ht_pos).deriv]
    have hgt : β₁ / β₂ < (t / α) ^ (β₂ - β₁) := by
      have htα_gt : (β₁ / β₂) ^ (1 / (β₂ - β₁)) < t / α := by
        rw [lt_div_iff₀' hα]
        exact ht
      calc
        β₁ / β₂ = ((β₁ / β₂) ^ (1 / (β₂ - β₁))) ^ (β₂ - β₁) := by
          rw [← Real.rpow_mul (div_pos hβ₁ hβ₂).le, one_div_mul_cancel (sub_pos.mpr hβ₁₂).ne',
            Real.rpow_one]
        _ < (t / α) ^ (β₂ - β₁) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg (div_pos hβ₁ hβ₂).le _) htα_gt (sub_pos.mpr hβ₁₂)
    have hpow_lt : β₁ < β₂ * (t / α) ^ (β₂ - β₁) := (div_lt_iff₀' hβ₂).mp hgt
    have h1_pos : 0 < (t / α) ^ (β₁ - 1) := Real.rpow_pos_of_pos (div_pos ht_pos hα) _
    have hmul : β₁ * (t / α) ^ (β₁ - 1) < (β₂ * (t / α) ^ (β₂ - β₁)) * (t / α) ^ (β₁ - 1) :=
      mul_lt_mul_of_pos_right hpow_lt h1_pos
    have hexp_eq : (t / α) ^ (β₂ - β₁) * (t / α) ^ (β₁ - 1) = (t / α) ^ (β₂ - 1) := by
      rw [← Real.rpow_add (div_pos ht_pos hα)]
      congr 1
      ring
    rw [mul_assoc, hexp_eq] at hmul
    exact div_neg_of_neg_of_pos (sub_neg.mpr hmul) (by positivity)
  have hf_atBot : Tendsto f atTop atBot := by
    have ht_top : Tendsto (fun t : ℝ ↦ t / α) atTop atTop :=
      tendsto_id.atTop_div_const hα
    have h2_top : Tendsto (fun t : ℝ ↦ (t / α) ^ β₂) atTop atTop :=
      (tendsto_rpow_atTop hβ₂).comp ht_top
    have hsub_neg : Tendsto (fun t : ℝ ↦ (t / α) ^ (β₁ - β₂) - 1) atTop (𝓝 (-1)) := by
      have h0 : Tendsto (fun t : ℝ ↦ (t / α) ^ (β₁ - β₂)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ₁₂)).comp ht_top).congr fun t ↦ by
          dsimp [Function.comp_def]; ring_nf
      simpa using h0.sub tendsto_const_nhds
    have hprod : Tendsto (fun t : ℝ ↦ (t / α) ^ β₂ * ((t / α) ^ (β₁ - β₂) - 1)) atTop atBot :=
      Tendsto.atTop_mul_neg (by norm_num) h2_top hsub_neg
    have hdiff_bot : Tendsto (fun t : ℝ ↦ (t / α) ^ β₁ - (t / α) ^ β₂) atTop atBot := by
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hdiv_pos : 0 < t / α := div_pos ht hα
      rw [mul_sub, mul_one, ← Real.rpow_add hdiv_pos]
      congr 2
      ring
    exact tendsto_const_nhds.add_atBot
      (Filter.Tendsto.atBot_div_const (r := (2 : ℝ)) (by norm_num) hdiff_bot)
  obtain ⟨R, hRy, hR_neg⟩ :=
    ((eventually_ge_atTop y_star).and (hf_atBot.eventually (eventually_lt_atBot 0))).exists
  have hIcc : (0 : ℝ) ∈ Icc (f R) (f y_star) :=
    ⟨hR_neg.le, (hf_pos_le y_star ⟨hy_star_pos.le, le_rfl⟩).le⟩
  obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := intermediate_value_Icc' hRy
    (hf_cont.mono fun _ hx ↦ hy_star_pos.le.trans hx.1) hIcc
  have hy₁_pos : 0 < y₁ := hy_star_pos.trans_le hy₁_mem.1
  refine ⟨y₁, hy₁_pos, ?_, ?_⟩
  · intro t ⟨ht0, hty₁⟩
    rw [hf_le_iff ht0]
    rcases le_total t y_star with hty | hyt
    · exact (hf_pos_le t ⟨ht0, hty⟩).le
    · exact hy₁_eq ▸ hf_anti.antitoneOn hyt hy₁_mem.1 hty₁
  · intro t hty₁
    rw [hf_ge_iff (hy₁_pos.le.trans hty₁)]
    exact hy₁_eq ▸ hf_anti.antitoneOn hy₁_mem.1 (hy₁_mem.1.trans hty₁) hty₁

/-- **Symmetric tail-CDF ordering (`thm:ssd`)**: for $\alpha > 0$, $0 < \beta_1 \le \beta_2$, and
every $t \le 0$, $F_{X_2}(t) \le F_{X_1}(t)$ where $X_i \sim \mathrm{GGD}(0, 2^{1/\beta_i}\alpha,
\beta_i)$. -/
theorem cdf_ggdMeasure_ssd_le_of_nonpos {α β₁ β₂ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) {t : ℝ} (ht : t ≤ 0) :
    ProbabilityTheory.cdf
        (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂) t ≤
      ProbabilityTheory.cdf
        (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁) t := by
  rcases hβ₁₂.eq_or_lt with rfl | hlt
  · exact le_rfl
  have hβ₂ : 0 < β₂ := hβ₁.trans hlt
  have hs₁ : 0 < 2 ^ (1 / β₁) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have hs₂ : 0 < 2 ^ (1 / β₂) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  obtain ⟨y₁, _, hle, hge⟩ := exists_density_crossing_ssd hα hβ₁ hlt
  let y : ℝ := -t
  have hy : 0 ≤ y := neg_nonneg.mpr ht
  have ht_eq : t = -y := (neg_neg t).symm
  rw [ht_eq, cdf_generalizedNormalMeasure_zero_neg hs₂ hβ₂ y,
    cdf_generalizedNormalMeasure_zero_neg hs₁ hβ₁ y]
  rcases le_total y y₁ with hyy₁ | hy₁y
  · rw [cdf_generalizedNormalMeasure_eq_integral 0 hs₁ hβ₁ y,
      cdf_generalizedNormalMeasure_eq_integral 0 hs₂ hβ₂ y]
    have hsplit1 :
        ∫ x in Iic y,
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ x =
          (∫ x in Iic 0,
            TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ x) +
            ∫ x in Ioc 0 y,
              TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ x := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn,
        Iic_union_Ioc_eq_Iic hy]
    have hsplit2 :
        ∫ x in Iic y,
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ x =
          (∫ x in Iic 0,
            TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ x) +
            ∫ x in Ioc 0 y,
              TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ x := by
      rw [← setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn,
        Iic_union_Ioc_eq_Iic hy]
    have hzero1 :
        ∫ x in Iic 0,
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ x = 1 / 2 := by
      rw [← cdf_generalizedNormalMeasure_eq_integral 0 hs₁ hβ₁ 0,
        cdf_generalizedNormalMeasure_zero_at_zero hs₁ hβ₁]
    have hzero2 :
        ∫ x in Iic 0,
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ x = 1 / 2 := by
      rw [← cdf_generalizedNormalMeasure_eq_integral 0 hs₂ hβ₂ 0,
        cdf_generalizedNormalMeasure_zero_at_zero hs₂ hβ₂]
    have hint_le :
        ∫ x in Ioc 0 y,
          TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₁) * α) β₁ x ≤
          ∫ x in Ioc 0 y,
            TauCeti.Probability.generalizedNormalPDFReal 0 (2 ^ (1 / β₂) * α) β₂ x := by
      refine setIntegral_mono_on
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
        measurableSet_Ioc fun x hx ↦ ?_
      exact hle x ⟨hx.1.le, hx.2.trans hyy₁⟩
    linarith
  · have htail (s β : ℝ) (hs : 0 < s) (hβ : 0 < β) :
        1 - ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 s β) y =
          ∫ x in Ioi y, TauCeti.Probability.generalizedNormalPDFReal 0 s β x := by
      rw [cdf_generalizedNormalMeasure_eq_integral 0 hs hβ y]
      have htot := intervalIntegral.integral_Iic_add_Ioi
        (TauCeti.Probability.integrable_generalizedNormalPDFReal 0 s β).integrableOn
        (TauCeti.Probability.integrable_generalizedNormalPDFReal 0 s β).integrableOn (b := y)
      rw [integral_generalizedNormalPDFReal_eq_one hs hβ 0] at htot
      linarith
    rw [htail _ β₂ hs₂ hβ₂, htail _ β₁ hs₁ hβ₁]
    refine setIntegral_mono_on
      (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
      (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
      measurableSet_Ioi fun x hx ↦ ?_
    exact hge x (hy₁y.trans hx.le)

/-- **Right-tail CDF ordering (`thm:ssd`)**: for $\alpha > 0$, $0 < \beta_1 \le \beta_2$, and
every $t \ge 0$, $F_{X_1}(t) \le F_{X_2}(t)$. -/
theorem cdf_ggdMeasure_ssd_le_of_nonneg {α β₁ β₂ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) {t : ℝ} (ht : 0 ≤ t) :
    ProbabilityTheory.cdf
        (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁) t ≤
      ProbabilityTheory.cdf
        (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂) t := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
  have hs₁ : 0 < 2 ^ (1 / β₁) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have hs₂ : 0 < 2 ^ (1 / β₂) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have hneg := cdf_ggdMeasure_ssd_le_of_nonpos hα hβ₁ hβ₁₂ (neg_nonpos.mpr ht)
  rw [cdf_generalizedNormalMeasure_zero_neg hs₁ hβ₁ t,
    cdf_generalizedNormalMeasure_zero_neg hs₂ hβ₂ t] at hneg
  linarith

/-- Integrability of the zero-mean GGD cumulative distribution function on $(-\infty, 0]$. -/
theorem integrableOn_cdf_ggdMeasure_Iic {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn
      (ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 α β)) (Iic 0) := by
  let μ := TauCeti.Probability.generalizedNormalMeasure 0 α β
  let F := ProbabilityTheory.cdf μ
  have hmeas : Measurable F := (ProbabilityTheory.monotone_cdf μ).measurable
  have hIoc : IntegrableOn F (Ioc (-1) 0) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := by simp)).mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.cdf_nonneg μ t)]
    exact ProbabilityTheory.cdf_le_one μ t
  have hint2 : Integrable (fun x : ℝ ↦ |x| ^ (2 : ℝ)) μ := by
    simpa using (TauCeti.Probability.integrable_rpow_abs_sub_generalizedNormalMeasure_iff
      (q := 2) hα hβ 0).mpr (by norm_num)
  have hbound : ∀ t ≤ (-1 : ℝ), F t ≤ (ggdVariance α β) / t ^ 2 := by
    intro t ht
    rw [cdf_generalizedNormalMeasure_eq_integral 0 hα hβ t]
    have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_neg (by linarith)
    have hint_sq :
        Integrable (fun y : ℝ ↦ (y ^ 2 / t ^ 2) *
          TauCeti.Probability.generalizedNormalPDFReal 0 α β y) := by
      have hcongr :
          (fun y : ℝ ↦ (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y) =
            fun y : ℝ ↦ (t ^ 2)⁻¹ *
              (TauCeti.Probability.generalizedNormalPDFReal 0 α β y • |y| ^ (2 : ℝ)) := by
        ext y
        rw [smul_eq_mul]
        norm_num
        ring
      rw [hcongr]
      exact ((TauCeti.Probability.integrable_generalizedNormalMeasure_iff 0 α β).mp
        hint2).const_mul _
    have hmono :
        ∫ y in Iic t, TauCeti.Probability.generalizedNormalPDFReal 0 α β y ≤
          ∫ y in Iic t, (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y := by
      refine setIntegral_mono_on
        (TauCeti.Probability.integrable_generalizedNormalPDFReal _ _ _).integrableOn
        hint_sq.integrableOn measurableSet_Iic fun y hy ↦ ?_
      have hy_sq : t ^ 2 ≤ y ^ 2 := by nlinarith [show y ≤ t from hy]
      have h1 : 1 ≤ y ^ 2 / t ^ 2 := (one_le_div ht_sq_pos).mpr hy_sq
      calc
        TauCeti.Probability.generalizedNormalPDFReal 0 α β y =
            1 * TauCeti.Probability.generalizedNormalPDFReal 0 α β y := (one_mul _).symm
        _ ≤ (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y :=
          mul_le_mul_of_nonneg_right h1
            (TauCeti.Probability.generalizedNormalPDFReal_nonneg _ _ _ _)
    have hfull :
        ∫ y in Iic t, (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y ≤
          ∫ y : ℝ, (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y := by
      refine setIntegral_le_integral hint_sq (.of_forall fun y ↦ ?_)
      exact mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        (TauCeti.Probability.generalizedNormalPDFReal_nonneg _ _ _ _)
    have heval :
        ∫ y : ℝ, (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y =
          ggdVariance α β / t ^ 2 := by
      have hcongr :
          (fun y : ℝ ↦ (y ^ 2 / t ^ 2) * TauCeti.Probability.generalizedNormalPDFReal 0 α β y) =
            fun y : ℝ ↦ (t ^ 2)⁻¹ *
              (TauCeti.Probability.generalizedNormalPDFReal 0 α β y • (id y) ^ 2) := by
        ext y
        simp only [id_eq, div_eq_mul_inv, smul_eq_mul]
        ring
      rw [hcongr, integral_const_mul,
        ← TauCeti.Probability.integral_generalizedNormalMeasure_eq,
        ← ProbabilityTheory.variance_of_integral_eq_zero aemeasurable_id
          (TauCeti.Probability.integral_id_generalizedNormalMeasure hα hβ 0),
        variance_id_generalizedNormalMeasure_eq_ggdVariance 0 hα hβ, div_eq_mul_inv, mul_comm]
    linarith
  have hinv_sq : IntegrableOn (fun t : ℝ ↦ ggdVariance α β / t ^ 2) (Iic (-1)) := by
    have hIoi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    have hIci : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Ici 1) :=
      hIoi.congr_set_ae Ioi_ae_eq_Ici.symm
    have hneg_pre : Neg.neg ⁻¹' Ici (1 : ℝ) = Iic (-1 : ℝ) := by
      ext t; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Ici 1) (f := fun t : ℝ ↦ t ^ (-2 : ℝ))
    rw [hneg_pre] at hmp
    have hIic : IntegrableOn (fun t : ℝ ↦ (t ^ 2)⁻¹) (Iic (-1)) := by
      refine (hmp.mpr hIci).congr ((ae_restrict_mem measurableSet_Iic).mono fun t ht ↦ ?_)
      have ht_le : t ≤ -1 := ht
      have hpos : 0 < -t := by linarith
      dsimp
      rw [Real.rpow_neg hpos.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        neg_sq]
    have hmul_int : IntegrableOn (fun t : ℝ ↦ ggdVariance α β * (t ^ 2)⁻¹) (Iic (-1)) :=
      hIic.const_mul (ggdVariance α β)
    exact hmul_int.congr_fun (fun t _ ↦ by rw [div_eq_mul_inv]) measurableSet_Iic
  have hIic : IntegrableOn F (Iic (-1)) := by
    refine hinv_sq.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (ProbabilityTheory.cdf_nonneg μ t)]
    exact hbound t ht
  rw [← Iic_union_Ioc_eq_Iic (by norm_num : (-1 : ℝ) ≤ 0)]
  exact hIic.union hIoc

/-- Integrability of the CDF difference $F_{X_1} - F_{X_2}$ on $(-\infty, x]$ for every
$x \in \mathbb{R}$. -/
theorem integrableOn_cdf_sub_cdf_ggdMeasure_Iic {α β₁ β₂ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (x : ℝ) :
    IntegrableOn
      (fun t ↦
        ProbabilityTheory.cdf
            (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁) t -
          ProbabilityTheory.cdf
            (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂) t)
      (Iic x) := by
  let μ₁ := TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁
  let μ₂ := TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂
  have hs₁ : 0 < 2 ^ (1 / β₁) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have hs₂ : 0 < 2 ^ (1 / β₂) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have h0 : IntegrableOn (fun t ↦ ProbabilityTheory.cdf μ₁ t - ProbabilityTheory.cdf μ₂ t)
      (Iic 0) :=
    (integrableOn_cdf_ggdMeasure_Iic hs₁ hβ₁).sub (integrableOn_cdf_ggdMeasure_Iic hs₂ hβ₂)
  rcases le_or_gt x 0 with hx | hx
  · exact h0.mono_set (Iic_subset_Iic.mpr hx)
  · have hIoc : IntegrableOn (fun t ↦ ProbabilityTheory.cdf μ₁ t - ProbabilityTheory.cdf μ₂ t)
        (Ioc 0 x) := by
      have hm1 : Measurable (ProbabilityTheory.cdf μ₁) :=
        (ProbabilityTheory.monotone_cdf μ₁).measurable
      have hm2 : Measurable (ProbabilityTheory.cdf μ₂) :=
        (ProbabilityTheory.monotone_cdf μ₂).measurable
      refine (integrableOn_const (C := (2 : ℝ)) (hs := by simp)).mono'
        (hm1.sub hm2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [ProbabilityTheory.cdf_nonneg μ₁ t,
        ProbabilityTheory.cdf_le_one μ₁ t, ProbabilityTheory.cdf_nonneg μ₂ t,
        ProbabilityTheory.cdf_le_one μ₂ t]
    rw [← Iic_union_Ioc_eq_Iic hx.le]
    exact h0.union hIoc

/-- **Theorem 2 (`thm:ssd`, `eq:ssd`)**: let
$X_i \sim \mathrm{GGD}(0, 2^{1/\beta_i}\alpha, \beta_i)$ with $\alpha > 0$ and
$0 < \beta_1 \le \beta_2$. Then $F_{X_1} - F_{X_2}$ is Lebesgue integrable on $(-\infty, x]$ for
every $x \in \mathbb{R}$, and
$$\int_{-\infty}^x \left[F_{X_1}(t) - F_{X_2}(t)\right]\,dt \ge 0.$$ -/
theorem secondOrderStochasticDominance_ggdMeasure {α β₁ β₂ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (x : ℝ) :
    IntegrableOn
      (fun t ↦
        ProbabilityTheory.cdf
            (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁) t -
          ProbabilityTheory.cdf
            (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂) t)
      (Iic x) ∧
      0 ≤ ∫ t in Iic x,
        (ProbabilityTheory.cdf
            (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁) t -
          ProbabilityTheory.cdf
            (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂) t) := by
  have hβ₂ : 0 < β₂ := hβ₁.trans_le hβ₁₂
  have hs₁ : 0 < 2 ^ (1 / β₁) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have hs₂ : 0 < 2 ^ (1 / β₂) * α := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hα
  have hint := integrableOn_cdf_sub_cdf_ggdMeasure_Iic hα hβ₁ hβ₂ x
  refine ⟨hint, ?_⟩
  let h : ℝ → ℝ := fun t ↦
    ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₁) * α) β₁) t -
      ProbabilityTheory.cdf (TauCeti.Probability.generalizedNormalMeasure 0 (2 ^ (1 / β₂) * α) β₂) t
  rcases le_or_gt x 0 with hx | hx
  · exact setIntegral_nonneg measurableSet_Iic fun t ht ↦
      sub_nonneg.mpr (cdf_ggdMeasure_ssd_le_of_nonpos hα hβ₁ hβ₁₂ (ht.trans hx))
  · have hIic_neg : 0 ≤ ∫ t in Iic (-x), h t :=
      setIntegral_nonneg measurableSet_Iic fun t ht ↦
        sub_nonneg.mpr (cdf_ggdMeasure_ssd_le_of_nonpos hα hβ₁ hβ₁₂ (ht.trans (by linarith)))
    have hsplit : ∫ t in Iic x, h t = (∫ t in Iic (-x), h t) + ∫ t in Ioc (-x) x, h t := by
      have hint1 : IntegrableOn h (Iic (-x)) :=
        integrableOn_cdf_sub_cdf_ggdMeasure_Iic hα hβ₁ hβ₂ (-x)
      have hint2 : IntegrableOn h (Ioc (-x) x) := hint.mono_set Ioc_subset_Iic_self
      rw [← setIntegral_union (Iic_disjoint_Ioc (by linarith)) measurableSet_Ioc hint1 hint2,
        Iic_union_Ioc_eq_Iic (by linarith)]
    have hsymm : ∫ t in Ioc (-x) x, h t = 0 := by
      have hIoo_eq : ∫ t in Ioc (-x) x, h t = ∫ t in Ioo (-x) x, h t :=
        integral_Ioc_eq_integral_Ioo
      have hodd : ∀ t : ℝ, h (-t) = -h t := fun t ↦ by
        dsimp [h]
        rw [cdf_generalizedNormalMeasure_zero_neg hs₁ hβ₁ t,
          cdf_generalizedNormalMeasure_zero_neg hs₂ hβ₂ t]
        ring
      have hneg_pre : Neg.neg ⁻¹' Ioo (-x) x = Ioo (-x) x := by
        ext t
        simp only [mem_preimage, mem_Ioo]
        constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding h (Ioo (-x) x)
      rw [hneg_pre] at hmp
      have hneg_int : ∫ t in Ioo (-x) x, h t = -∫ t in Ioo (-x) x, h t := by
        calc
          ∫ t in Ioo (-x) x, h t = ∫ t in Ioo (-x) x, h (-t) := hmp.symm
          _ = ∫ t in Ioo (-x) x, (-h t) :=
            setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hodd t
          _ = -∫ t in Ioo (-x) x, h t := integral_neg _
      linarith
    linarith

/-- **Scale-parameterization distinction (`rem:aleatoric-unc`, `apdx:proof:ssd`)**: when
$\beta_1 \ne \beta_2$, the Dytso–Theorem 2 scale multipliers $2^{1/\beta_1}$ and $2^{1/\beta_2}$
are distinct, explaining why the fixed-scale choice $\alpha = 1$ does not coincide with the
parameterization $2^{1/\beta_i}\alpha$. -/
theorem two_rpow_one_div_ne_of_ne {β₁ β₂ : ℝ} (hne : β₁ ≠ β₂) :
    (2 : ℝ) ^ (1 / β₁) ≠ (2 : ℝ) ^ (1 / β₂) := by
  intro heq
  have hinj := (Real.strictMono_rpow_of_base_gt_one (by norm_num : (1 : ℝ) < 2)).injective heq
  exact hne (inv_injective (by simpa [one_div] using hinj))

/-- Distinct shapes $\beta_1 \ne \beta_2$ yield distinct Theorem 2 scales
$2^{1/\beta_1}\alpha \ne 2^{1/\beta_2}\alpha$ for any $\alpha > 0$. -/
theorem ssd_scale_ne_of_ne {α β₁ β₂ : ℝ} (hα : 0 < α) (hne : β₁ ≠ β₂) :
    (2 : ℝ) ^ (1 / β₁) * α ≠ (2 : ℝ) ^ (1 / β₂) * α :=
  fun heq ↦ two_rpow_one_div_ne_of_ne hne (mul_right_cancel₀ hα.ne' heq)

end Papers.arxiv_2408_02295
