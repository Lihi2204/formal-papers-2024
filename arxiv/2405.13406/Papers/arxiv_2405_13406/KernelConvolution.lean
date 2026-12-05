module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.ChargeProperties

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Smirnov Decompositions of Vector Fields: Kernel Convolution and Regularization

Smooth Lorentzian mollification of $n$-dimensional charges from Section 4 of `arXiv:2405.13406`
(Alberto Rodríguez-Arenas and Jochen Wengenroth, *Smirnov-decompositions of vector fields*),
proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2405_13406.lorentzKernel`: smooth, strictly positive, symmetric unit-integral
  Lorentzian mollifier $k_\varepsilon(x) = \varepsilon^{-n} \prod_{j=1}^n
  (\pi (1 + (x_j / \varepsilon)^2))^{-1}$.
* `Papers.arxiv_2405_13406.smoothVarDensity` / `smoothChargeDensity`: smooth convolutions
  $\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon$ and $\mu * k_\varepsilon$ satisfying
  $\lvert \mu * k_\varepsilon \rvert \le \lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon$.
* `Papers.arxiv_2405_13406.smoothUnitField`: normalized $C^1$ unit-bounded vector field
  $\phi_\varepsilon = (\mu * k_\varepsilon) / (\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)$.
* `Papers.arxiv_2405_13406.chargePair_euclidGradient_eq_zero_of_isDivFree` /
  `integral_inner_smoothUnitField_euclidGradient_eq_zero`: distributional divergence-free
  property $\mathrm{div}(\phi_\varepsilon \cdot \varrho_\varepsilon) = 0$ for
  $\varrho_\varepsilon = (\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)\,dx$.
* `Papers.arxiv_2405_13406.tendsto_integral_inner_smoothChargeDensity` /
  `tendsto_integral_mul_smoothVarDensity`: weak$^*$ convergence
  $\mu * k_\varepsilon \to \mu$ and
  $(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)\,dx \to \lvert\!\lvert\mu\rvert\!\rvert$
  as $\varepsilon \to 0^+$.

## Source correspondence

* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 869–925, 1090–1110): smooth positive
  kernel regularization $\tilde{\mu}_\varepsilon = \mu * k_\varepsilon$, $\varrho_\varepsilon =
  (\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)\,dx$, normalized vector field
  $\phi_\varepsilon$, $\mathrm{div}(\phi_\varepsilon \cdot \varrho_\varepsilon) = 0$, and
  distributional convergence as $\varepsilon \to 0^+$.

## Formalization Notes

None.
-/

public section

open scoped ContDiff Convolution Distributions ENNReal Filter Function InnerProductSpace
  MeasureTheory Topology
open MeasureTheory Set

namespace Papers.arxiv_2405_13406

/-! ### Lorentzian Convolution Kernel -/

section LorentzKernel

/-- The $n$-dimensional Lorentzian convolution kernel at scale $\varepsilon > 0$:
$$k_\varepsilon(x) = \varepsilon^{-n} \prod_{j=1}^n \frac{1}{\pi (1 + (x_j / \varepsilon)^2)}.$$ -/
noncomputable def lorentzKernel (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (ε⁻¹ ^ n) * ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹

theorem lorentzKernel_def (n : ℕ) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzKernel n ε x = (ε⁻¹ ^ n) * ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹ := by
  unfold lorentzKernel
  rfl

/-- For $\varepsilon > 0$, the Lorentzian kernel is strictly positive everywhere on $\mathbb{R}^n$.
-/
theorem lorentzKernel_pos {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 < lorentzKernel n ε x := by
  rw [lorentzKernel_def]
  refine mul_pos (pow_pos (inv_pos.mpr hε) n) (Finset.prod_pos fun j _ ↦ ?_)
  exact inv_pos.mpr (mul_pos Real.pi_pos (by positivity))

/-- For $\varepsilon > 0$, the Lorentzian kernel is nonnegative everywhere on $\mathbb{R}^n$. -/
theorem lorentzKernel_nonneg {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lorentzKernel n ε x :=
  (lorentzKernel_pos hε x).le

/-- Radial symmetry $k_\varepsilon(-x) = k_\varepsilon(x)$ of the Lorentzian kernel. -/
@[simp]
theorem lorentzKernel_symm {n : ℕ} (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzKernel n ε (-x) = lorentzKernel n ε x := by
  simp [lorentzKernel_def]

/-- The Lorentzian kernel is $C^\infty$ on $\mathbb{R}^n$. -/
theorem lorentzKernel_contDiff {n : ℕ} {ε : ℝ} :
    ContDiff ℝ (⊤ : ℕ∞) (lorentzKernel n ε) := by
  have hfac : ∀ j : Fin n,
      ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦
        (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹) := fun j ↦ by
    have hcoord : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) := by
      have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) = coordCLM n j := by
        ext x; simp
      rw [heq]
      exact (coordCLM n j).contDiff
    have hden : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.pi * (1 + (ε⁻¹ * x j) ^ 2)) :=
      contDiff_const.mul (contDiff_const.add ((contDiff_const.mul hcoord).pow 2))
    exact hden.inv fun x ↦ (mul_pos Real.pi_pos (by positivity)).ne'
  have hker : lorentzKernel n ε = fun x ↦
      (ε⁻¹ ^ n) * ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹ :=
    funext (lorentzKernel_def n ε)
  rw [hker]
  exact contDiff_const.mul (contDiff_prod fun j _ ↦ hfac j)

/-- Uniform upper bound $k_\varepsilon(x) \le (\pi \varepsilon)^{-n}$ for $\varepsilon > 0$. -/
theorem lorentzKernel_le_const {n : ℕ} {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin n)) :
    lorentzKernel n ε x ≤ (Real.pi * ε)⁻¹ ^ n := by
  rw [lorentzKernel_def]
  have hprod : ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹ ≤ Real.pi⁻¹ ^ n := by
    calc ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹
      _ ≤ ∏ _j : Fin n, Real.pi⁻¹ := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ inv_nonneg.mpr (by positivity)) fun j _ ↦ ?_
        rw [inv_le_inv₀ (mul_pos Real.pi_pos (by positivity)) Real.pi_pos]
        exact le_mul_of_one_le_right Real.pi_pos.le (by nlinarith [sq_nonneg (ε⁻¹ * x j)])
      _ = Real.pi⁻¹ ^ n := by simp
  calc (ε⁻¹ ^ n) * ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * x j) ^ 2))⁻¹
    _ ≤ (ε⁻¹ ^ n) * Real.pi⁻¹ ^ n := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = (Real.pi * ε)⁻¹ ^ n := by rw [← mul_pow, mul_inv, mul_comm]

private lemma lorentzFactor_hasDerivAt {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    let g := fun s : ℝ ↦ (Real.pi * (1 + (ε⁻¹ * s) ^ 2))⁻¹
    let g' := -(Real.pi * (2 * (ε⁻¹ * t) * ε⁻¹)) / (Real.pi * (1 + (ε⁻¹ * t) ^ 2)) ^ 2
    HasDerivAt g g' t ∧ |g'| ≤ ε⁻¹ * g t := by
  intro g g'
  have hden_pos : 0 < Real.pi * (1 + (ε⁻¹ * t) ^ 2) := mul_pos Real.pi_pos (by positivity)
  have hlin : HasDerivAt (fun s : ℝ ↦ ε⁻¹ * s) ε⁻¹ t := by
    simpa using (hasDerivAt_id t).const_mul ε⁻¹
  have hsq : HasDerivAt (fun s : ℝ ↦ (ε⁻¹ * s) ^ 2) (2 * (ε⁻¹ * t) * ε⁻¹) t := by
    simpa [pow_one, mul_assoc] using hlin.fun_pow 2
  have hden : HasDerivAt (fun s : ℝ ↦ Real.pi * (1 + (ε⁻¹ * s) ^ 2))
      (Real.pi * (2 * (ε⁻¹ * t) * ε⁻¹)) t := by
    simpa using (hsq.const_add 1).const_mul Real.pi
  refine ⟨hden.inv hden_pos.ne', ?_⟩
  have hquad : 2 * |ε⁻¹ * t| ≤ 1 + (ε⁻¹ * t) ^ 2 := by
    nlinarith [sq_abs (ε⁻¹ * t), sq_nonneg (1 - |ε⁻¹ * t|)]
  have hg'_eq : |g'| = (2 * |ε⁻¹ * t| / (1 + (ε⁻¹ * t) ^ 2)) * (ε⁻¹ * g t) := by
    dsimp only [g', g]
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos,
      abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos (inv_pos.mpr hε),
      abs_of_pos (sq_pos_of_pos hden_pos)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1u : 1 + (ε⁻¹ * t) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [hg'_eq]
  exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr hquad)

private lemma norm_fderiv_lorentzKernel_le_mul {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (lorentzKernel n ε) x‖ ≤ (n : ℝ) * ε⁻¹ * lorentzKernel n ε x := by
  let g : ℝ → ℝ := fun s ↦ (Real.pi * (1 + (ε⁻¹ * s) ^ 2))⁻¹
  let g' : ℝ → ℝ := fun t ↦
    -(Real.pi * (2 * (ε⁻¹ * t) * ε⁻¹)) / (Real.pi * (1 + (ε⁻¹ * t) ^ 2)) ^ 2
  have hcomp : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ g (z j))
        (g' (x j) • coordCLM n j) x := fun j _ ↦ by
    have hfun : (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) = ⇑(coordCLM n j) := by
      ext z; simp
    have hcj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z j) (coordCLM n j) x :=
      hfun ▸ (coordCLM n j).hasFDerivAt
    exact (lorentzFactor_hasDerivAt hε (x j)).1.comp_hasFDerivAt
      (h₂ := g) (f := fun z : EuclideanSpace ℝ (Fin n) ↦ z j) x hcj
  have hprod := HasFDerivAt.finsetProd hcomp
  have hker : HasFDerivAt (lorentzKernel n ε)
      ((ε⁻¹ ^ n) • ∑ j : Fin n,
        (∏ k ∈ Finset.univ.erase j, g (x k)) • (g' (x j) • coordCLM n j)) x := by
    have hfn : lorentzKernel n ε = fun z ↦ (ε⁻¹ ^ n) * ∏ j : Fin n, g (z j) :=
      funext (lorentzKernel_def n ε)
    rw [hfn]
    exact hprod.const_mul (ε⁻¹ ^ n)
  rw [hker.fderiv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcoord_norm : ∀ j : Fin n, ‖coordCLM n j‖ ≤ 1 := fun j ↦
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa using PiLp.norm_apply_le v j
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      ‖(∏ k ∈ Finset.univ.erase j, g (x k)) • (g' (x j) • coordCLM n j)‖ ≤
        ε⁻¹ * ∏ k : Fin n, g (x k) := fun j hj ↦ by
    have hprod_nonneg : 0 ≤ ∏ k ∈ Finset.univ.erase j, g (x k) :=
      Finset.prod_nonneg fun k _ ↦ inv_nonneg.mpr (mul_pos Real.pi_pos (by positivity)).le
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hprod_nonneg]
    calc (∏ k ∈ Finset.univ.erase j, g (x k)) * (|g' (x j)| * ‖coordCLM n j‖)
      _ ≤ (∏ k ∈ Finset.univ.erase j, g (x k)) * ((ε⁻¹ * g (x j)) * 1) := by
        gcongr
        · exact (lorentzFactor_hasDerivAt hε (x j)).2
        · exact hcoord_norm j
      _ = ε⁻¹ * (g (x j) * ∏ k ∈ Finset.univ.erase j, g (x k)) := by ring
      _ = ε⁻¹ * ∏ k : Fin n, g (x k) := by
        rw [Finset.mul_prod_erase Finset.univ (fun k ↦ g (x k)) hj]
  calc (ε⁻¹ ^ n) * ‖∑ j : Fin n,
        (∏ k ∈ Finset.univ.erase j, g (x k)) • (g' (x j) • coordCLM n j)‖
    _ ≤ (ε⁻¹ ^ n) * ∑ j : Fin n,
        ‖(∏ k ∈ Finset.univ.erase j, g (x k)) • (g' (x j) • coordCLM n j)‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (ε⁻¹ ^ n) * ∑ _j : Fin n, (ε⁻¹ * ∏ k : Fin n, g (x k)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = (n : ℝ) * ε⁻¹ * lorentzKernel n ε x := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, lorentzKernel_def]; ring

/-- Global gradient bound on the Lorentzian kernel for $\varepsilon > 0$. -/
theorem norm_fderiv_lorentzKernel_le {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ (lorentzKernel n ε) x‖ ≤ M := by
  refine ⟨((n : ℝ) + 1) * ε⁻¹ * (Real.pi * ε)⁻¹ ^ n, ?_, fun x ↦ ?_⟩
  · exact mul_pos (mul_pos (by positivity) (inv_pos.mpr hε))
      (pow_pos (inv_pos.mpr (mul_pos Real.pi_pos hε)) n)
  · calc ‖fderiv ℝ (lorentzKernel n ε) x‖
      _ ≤ (n : ℝ) * ε⁻¹ * lorentzKernel n ε x := norm_fderiv_lorentzKernel_le_mul hε x
      _ ≤ ((n : ℝ) + 1) * ε⁻¹ * (Real.pi * ε)⁻¹ ^ n := by
        have hk := lorentzKernel_le_const hε x
        have hn : (n : ℝ) * ε⁻¹ ≤ ((n : ℝ) + 1) * ε⁻¹ := by gcongr; linarith
        exact mul_le_mul hn hk (lorentzKernel_nonneg hε x) (by positivity)

/-- For $\varepsilon > 0$, the Lorentzian kernel is Lebesgue integrable on $\mathbb{R}^n$. -/
theorem integrable_lorentzKernel {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Integrable (lorentzKernel n ε) := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  have h1d : Integrable (fun t : ℝ ↦ (Real.pi * (1 + (ε⁻¹ * t) ^ 2))⁻¹) := by
    have heq : (fun t : ℝ ↦ (Real.pi * (1 + (ε⁻¹ * t) ^ 2))⁻¹) =
        fun t ↦ Real.pi⁻¹ * (1 + (ε⁻¹ * t) ^ 2)⁻¹ := by
      ext t; rw [mul_inv]
    rw [heq]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero hε.ne')).const_mul Real.pi⁻¹
  have hprod : Integrable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, (Real.pi * (1 + (ε⁻¹ * y j) ^ 2))⁻¹) :=
    Integrable.fintype_prod fun _ ↦ h1d
  simpa only [Function.comp_def, lorentzKernel_def, WithLp.ofLp_toLp] using
    hprod.const_mul (ε⁻¹ ^ n)

/-- For $\varepsilon > 0$, the Lorentzian kernel has unit integral $\int_{\mathbb{R}^n}
k_\varepsilon(x)\,dx = 1$. -/
theorem integral_lorentzKernel_eq_one {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin n), lorentzKernel n ε x = 1 := by
  rw [← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 _).measurableEmbedding]
  simp only [lorentzKernel_def]
  rw [integral_const_mul,
    integral_fintype_prod_volume_eq_prod (f := fun _ (t : ℝ) ↦ (Real.pi * (1 + (ε⁻¹ * t) ^ 2))⁻¹)]
  have h1d : ∫ t : ℝ, (Real.pi * (1 + (ε⁻¹ * t) ^ 2))⁻¹ = ε := by
    simp only [mul_inv, integral_const_mul, integral_univ_inv_one_add_mul_sq (ε⁻¹)]
    rw [abs_of_pos (inv_pos.mpr hε)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  simp only [h1d, Finset.prod_const, Finset.card_fin, ← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]

end LorentzKernel

/-! ### Smooth Convolutions of Charges -/

section SmoothDensities

/-- Smooth variation density $(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)(x) =
\int_{\mathbb{R}^n} k_\varepsilon(x - y)\,d\lvert\!\lvert\mu\rvert\!\rvert(y)$. -/
noncomputable def smoothVarDensity {n : ℕ} (μ : Charge n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y, lorentzKernel n ε (x - y) ∂μ.variation

theorem smoothVarDensity_def {n : ℕ} (μ : Charge n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothVarDensity μ ε x = ∫ y, lorentzKernel n ε (x - y) ∂μ.variation := by
  unfold smoothVarDensity
  rfl

/-- For $\varepsilon > 0$, the smoothed variation density is everywhere nonnegative. -/
theorem smoothVarDensity_nonneg {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ smoothVarDensity μ ε x := by
  rw [smoothVarDensity_def]
  exact integral_nonneg fun y ↦ lorentzKernel_nonneg hε (x - y)

/-- Smooth charge density $(\mu * k_\varepsilon)(x)$ whose $j$-th component is
$\int_{\mathbb{R}^n} k_\varepsilon(x - y)\,d\mu_j(y)$. -/
noncomputable def smoothChargeDensity {n : ℕ} (μ : Charge n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ signedIntegral (coordSignedMeasure μ j) (fun y ↦ lorentzKernel n ε (x - y))

theorem smoothChargeDensity_def {n : ℕ} (μ : Charge n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothChargeDensity μ ε x =
      WithLp.toLp 2 fun j ↦
        signedIntegral (coordSignedMeasure μ j) (fun y ↦ lorentzKernel n ε (x - y)) := by
  unfold smoothChargeDensity
  rfl

@[simp]
theorem smoothChargeDensity_apply {n : ℕ} (μ : Charge n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    smoothChargeDensity μ ε x j =
      signedIntegral (coordSignedMeasure μ j) (fun y ↦ lorentzKernel n ε (x - y)) := by
  unfold smoothChargeDensity
  rfl

private lemma lorentzKernel_shift_integrable {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ lorentzKernel n ε (x - y)) μ.variation := by
  have hcont : Continuous (fun y ↦ lorentzKernel n ε (x - y)) :=
    lorentzKernel_contDiff.continuous.comp (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable ((Real.pi * ε)⁻¹ ^ n)
    (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
  exact lorentzKernel_le_const hε (x - y)

private lemma smoothChargeDensity_eq_integral_of_polar {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hfm : Measurable f)
    (hf_le : ∀ y, ‖f y‖ ≤ 1)
    (hpair : ∀ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      Measurable φ → Bornology.IsBounded (Set.range φ) →
      chargePair μ φ = ∫ y, ⟪f y, φ y⟫_ℝ ∂μ.variation)
    (x : EuclideanSpace ℝ (Fin n)) :
    smoothChargeDensity μ ε x = ∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation := by
  have hcont : Continuous (fun y ↦ lorentzKernel n ε (x - y)) :=
    lorentzKernel_contDiff.continuous.comp (continuous_const.sub continuous_id)
  have hint : Integrable (fun y ↦ lorentzKernel n ε (x - y) • f y) μ.variation := by
    refine Integrable.mono' (g := fun _ ↦ (Real.pi * ε)⁻¹ ^ n) (integrable_const _)
      (hcont.measurable.smul hfm).aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
    exact (mul_le_mul_of_nonneg_left (hf_le y) (lorentzKernel_nonneg hε _)).trans
      ((mul_one _).le.trans (lorentzKernel_le_const hε _))
  ext j
  have hcomm : (∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation) j =
      ∫ y, (lorentzKernel n ε (x - y) • f y) j ∂μ.variation := by
    simpa using ((coordCLM n j).integral_comp_comm hint).symm
  rw [hcomm, smoothChargeDensity_apply]
  let φj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ lorentzKernel n ε (x - y) • EuclideanSpace.single j (1 : ℝ)
  have hφm : Measurable φj := hcont.measurable.smul measurable_const
  have hφb : Bornology.IsBounded (Set.range φj) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨(Real.pi * ε)⁻¹ ^ n, ?_⟩
    rintro _ ⟨y, rfl⟩
    simp only [φj, norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _),
      PiLp.norm_single, norm_one, mul_one]
    exact lorentzKernel_le_const hε (x - y)
  have hcp := hpair φj hφm hφb
  have hlhs : chargePair μ φj =
      signedIntegral (coordSignedMeasure μ j) (fun y ↦ lorentzKernel n ε (x - y)) := by
    rw [chargePair_def, Finset.sum_eq_single j]
    · simp [φj]
    · intro i _ hij
      have h0 : (fun y ↦ φj y i) = 0 := by ext y; simp [φj, hij]
      rw [h0, signedIntegral_def]
      simp
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hrhs : ∫ y, ⟪f y, φj y⟫_ℝ ∂μ.variation =
      ∫ y, (lorentzKernel n ε (x - y) • f y) j ∂μ.variation :=
    integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
      simp [φj, inner_smul_right, PiLp.inner_apply, mul_comm])
  linarith

/-- Pointwise bound $\lvert (\mu * k_\varepsilon)(x) \rvert \le
(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)(x)$ for $\varepsilon > 0$. -/
theorem norm_smoothChargeDensity_le {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖smoothChargeDensity μ ε x‖ ≤ smoothVarDensity μ ε x := by
  obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  rw [smoothChargeDensity_eq_integral_of_polar μ hε hfm hf_le hpair x, smoothVarDensity_def]
  refine norm_integral_le_integral_norm _ |>.trans ?_
  have hint_norm : Integrable (fun y ↦ ‖lorentzKernel n ε (x - y) • f y‖) μ.variation := by
    refine Integrable.mono' (g := fun y ↦ lorentzKernel n ε (x - y))
      (lorentzKernel_shift_integrable μ hε x)
      ((lorentzKernel_contDiff.continuous.comp
        (continuous_const.sub continuous_id)).measurable.smul hfm).norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (lorentzKernel_nonneg hε _)]
    exact mul_le_of_le_one_right (lorentzKernel_nonneg hε _) (hf_le y)
  refine integral_mono hint_norm (lorentzKernel_shift_integrable μ hε x) fun y ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
  exact mul_le_of_le_one_right (lorentzKernel_nonneg hε _) (hf_le y)

/-- If $\mu \ne 0$ and $\varepsilon > 0$, then $(\lvert\!\lvert\mu\rvert\!\rvert *
k_\varepsilon)(x) > 0$ for all $x \in \mathbb{R}^n$. -/
theorem smoothVarDensity_pos {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < smoothVarDensity μ ε x := by
  rw [smoothVarDensity_def, integral_pos_iff_support_of_nonneg
    (fun y ↦ lorentzKernel_nonneg hε (x - y)) (lorentzKernel_shift_integrable μ hε x)]
  have hsupp : Function.support (fun y ↦ lorentzKernel n ε (x - y)) = univ := by
    ext y; simp [(lorentzKernel_pos hε (x - y)).ne']
  rw [hsupp, pos_iff_ne_zero]
  intro huniv
  apply hμ
  rw [← VectorMeasure.variation_eq_zero, ← Measure.measure_univ_eq_zero]
  exact huniv

private lemma contDiff_one_integral_lorentzKernel {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    (m : Measure (EuclideanSpace ℝ (Fin n))) [IsFiniteMeasure m]
    {ε : ℝ} (hε : 0 < ε) {v : EuclideanSpace ℝ (Fin n) → E}
    (hvm : Measurable v) (hvb : ∃ C : ℝ, ∀ y, ‖v y‖ ≤ C) :
    ContDiff ℝ 1 (fun x ↦ ∫ y, lorentzKernel n ε (x - y) • v y ∂m) := by
  obtain ⟨M, hM, hker_bd⟩ := norm_fderiv_lorentzKernel_le (n := n) hε
  obtain ⟨C, hCv⟩ := hvb
  let C₀ : ℝ := max C 0
  have hC₀_nonneg : 0 ≤ C₀ := le_max_right C 0
  have hCv' : ∀ y, ‖v y‖ ≤ C₀ := fun y ↦ (hCv y).trans (le_max_left C 0)
  let F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → E :=
    fun x y ↦ lorentzKernel n ε (x - y) • v y
  let F' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    fun x y ↦ (fderiv ℝ (lorentzKernel n ε) (x - y)).smulRight (v y)
  have hF_meas : ∀ x, AEStronglyMeasurable (F x) m := fun x ↦
    ((lorentzKernel_contDiff.continuous.comp
      (continuous_const.sub continuous_id)).measurable.smul hvm).aestronglyMeasurable
  have hF'_smul_cont : Continuous (fun p : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) × E ↦
      p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin n)) E).isBoundedBilinearMap.continuous
  have hF'_meas : ∀ x, AEStronglyMeasurable (F' x) m := fun x ↦ by
    have h1 : StronglyMeasurable (fun y ↦ fderiv ℝ (lorentzKernel n ε) (x - y)) :=
      ((lorentzKernel_contDiff.continuous_fderiv (by simp)).comp
        (continuous_const.sub continuous_id)).stronglyMeasurable
    exact (hF'_smul_cont.comp_stronglyMeasurable
      (h1.prodMk hvm.stronglyMeasurable)).aestronglyMeasurable
  have hF_int : ∀ x, Integrable (F x) m := fun x ↦ by
    refine Integrable.mono' (g := fun _ ↦ (Real.pi * ε)⁻¹ ^ n * C₀) (integrable_const _)
      (hF_meas x) (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [F]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
    exact mul_le_mul (lorentzKernel_le_const hε _) (hCv' y) (norm_nonneg _) (by positivity)
  have hbound : ∀ x y, ‖F' x y‖ ≤ M * C₀ := fun x y ↦ by
    dsimp only [F']
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul (hker_bd (x - y)) (hCv' y) (norm_nonneg _) hM.le
  have hdiff_pt : ∀ x y, HasFDerivAt (F · y) (F' x y) x := fun x y ↦ by
    have hk : HasFDerivAt (fun z ↦ lorentzKernel n ε (z - y))
        (fderiv ℝ (lorentzKernel n ε) (x - y)) x := by
      have hd :=
        ((lorentzKernel_contDiff (n := n) (ε := ε)).differentiable (by simp) (x - y)).hasFDerivAt
      exact hd.comp x ((hasFDerivAt_id x).sub_const y)
    exact hk.smul_const (v y)
  have hF_deriv : ∀ x, HasFDerivAt (fun z ↦ ∫ y, F z y ∂m) (∫ y, F' x y ∂m) x := fun x ↦
    hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (Filter.Eventually.of_forall hF_meas) (hF_int x) (hF'_meas x)
      (Filter.Eventually.of_forall fun y z _ ↦ hbound z y) (integrable_const _)
      (Filter.Eventually.of_forall fun y z _ ↦ hdiff_pt z y)
  have hcont_fderiv : Continuous (fderiv ℝ fun z ↦ ∫ y, F z y ∂m) := by
    have heq : (fderiv ℝ fun z ↦ ∫ y, F z y ∂m) = fun x ↦ ∫ y, F' x y ∂m :=
      funext fun x ↦ (hF_deriv x).fderiv
    rw [heq]
    refine continuous_of_dominated (bound := fun _ ↦ M * C₀) hF'_meas
      (fun x ↦ Filter.Eventually.of_forall fun y ↦ hbound x y) (integrable_const _)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    have h1 : Continuous (fun x ↦ fderiv ℝ (lorentzKernel n ε) (x - y)) :=
      (lorentzKernel_contDiff.continuous_fderiv (by simp)).comp
        (continuous_id.sub continuous_const)
    exact hF'_smul_cont.comp (h1.prodMk continuous_const)
  exact contDiff_one_iff_fderiv.mpr ⟨fun x ↦ (hF_deriv x).differentiableAt, hcont_fderiv⟩

/-- For $\varepsilon > 0$, $\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon$ is $C^1$ on
$\mathbb{R}^n$. -/
theorem smoothVarDensity_contDiff_one {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothVarDensity μ ε) := by
  have heq : smoothVarDensity μ ε =
      fun x ↦ ∫ y, lorentzKernel n ε (x - y) • (1 : ℝ) ∂μ.variation := by
    ext x; simp [smoothVarDensity_def]
  rw [heq]
  exact contDiff_one_integral_lorentzKernel μ.variation hε measurable_const ⟨1, fun _ ↦ by norm_num⟩

/-- For $\varepsilon > 0$, $\mu * k_\varepsilon$ is $C^1$ on $\mathbb{R}^n$. -/
theorem smoothChargeDensity_contDiff_one {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (smoothChargeDensity μ ε) := by
  obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  have heq : smoothChargeDensity μ ε =
      fun x ↦ ∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation :=
    funext fun x ↦ smoothChargeDensity_eq_integral_of_polar μ hε hfm hf_le hpair x
  rw [heq]
  exact contDiff_one_integral_lorentzKernel μ.variation hε hfm ⟨1, hf_le⟩

private lemma integrable_prod_lorentzKernel {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lorentzKernel n ε (p.1 - p.2)) (volume.prod μ.variation) := by
  have hcont : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lorentzKernel n ε (p.1 - p.2)) :=
    lorentzKernel_contDiff.continuous.comp (continuous_fst.sub continuous_snd)
  rw [integrable_prod_iff' hcont.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun y ↦ (integrable_lorentzKernel hε).comp_sub_right y, ?_⟩
  have heq : (fun y ↦ ∫ x, ‖lorentzKernel n ε (x - y)‖) = fun _ ↦ (1 : ℝ) := by
    ext y
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _),
      integral_sub_right_eq_self (lorentzKernel n ε) y, integral_lorentzKernel_eq_one hε]
  rw [heq]
  exact integrable_const 1

/-- For $\varepsilon > 0$, $\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon$ is Lebesgue integrable
on $\mathbb{R}^n$. -/
theorem integrable_smoothVarDensity {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) :
    Integrable (smoothVarDensity μ ε) :=
  (integrable_prod_lorentzKernel μ hε).integral_prod_left

/-- For $\varepsilon > 0$, $\int_{\mathbb{R}^n} (\lvert\!\lvert\mu\rvert\!\rvert *
k_\varepsilon)(x)\,dx = \mathrm{var}(\mu)$. -/
theorem integral_smoothVarDensity_eq {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) :
    ∫ x, smoothVarDensity μ ε x = totalVar μ := by
  simp only [smoothVarDensity_def]
  rw [integral_integral_swap (integrable_prod_lorentzKernel μ hε)]
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∫ x, lorentzKernel n ε (x - y)) =
      fun _ ↦ (1 : ℝ) := by
    ext y
    rw [integral_sub_right_eq_self (lorentzKernel n ε) y, integral_lorentzKernel_eq_one hε]
  simp [heq, totalVar_def]

end SmoothDensities

/-! ### Normalized Regularized Vector Field -/

section SmoothUnitField

/-- Normalized regularized vector field
$\phi_\varepsilon(x) = \frac{(\mu * k_\varepsilon)(x)}
{(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)(x)}$. -/
noncomputable def smoothUnitField {n : ℕ} (μ : Charge n) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  (smoothVarDensity μ ε x)⁻¹ • smoothChargeDensity μ ε x

theorem smoothUnitField_def {n : ℕ} (μ : Charge n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    smoothUnitField μ ε x = (smoothVarDensity μ ε x)⁻¹ • smoothChargeDensity μ ε x := by
  unfold smoothUnitField
  rfl

/-- Unit bound $\lvert \phi_\varepsilon(x) \rvert \le 1$ when $\varepsilon > 0$ and $\mu \ne 0$. -/
theorem norm_smoothUnitField_le_one {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) : ‖smoothUnitField μ ε x‖ ≤ 1 := by
  have hpos : 0 < smoothVarDensity μ ε x := smoothVarDensity_pos μ hε hμ x
  rw [smoothUnitField_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
  calc (smoothVarDensity μ ε x)⁻¹ * ‖smoothChargeDensity μ ε x‖
    _ ≤ (smoothVarDensity μ ε x)⁻¹ * smoothVarDensity μ ε x :=
      mul_le_mul_of_nonneg_left (norm_smoothChargeDensity_le μ hε x) (inv_nonneg.mpr hpos.le)
    _ = 1 := inv_mul_cancel₀ hpos.ne'

/-- If $\varepsilon > 0$ and $\mu \ne 0$, then $\phi_\varepsilon$ is $C^1$ on $\mathbb{R}^n$. -/
theorem smoothUnitField_contDiff_one {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε) (hμ : μ ≠ 0) :
    ContDiff ℝ 1 (smoothUnitField μ ε) :=
  ((smoothVarDensity_contDiff_one μ hε).inv fun x ↦
    (smoothVarDensity_pos μ hε hμ x).ne').smul (smoothChargeDensity_contDiff_one μ hε)

/-- Reconstruction identity $(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)(x)\,
\phi_\varepsilon(x) = (\mu * k_\varepsilon)(x)$ when $\varepsilon > 0$ and $\mu \ne 0$. -/
theorem smoothUnitField_smul_smoothVarDensity {n : ℕ} (μ : Charge n) {ε : ℝ} (hε : 0 < ε)
    (hμ : μ ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    smoothVarDensity μ ε x • smoothUnitField μ ε x = smoothChargeDensity μ ε x := by
  rw [smoothUnitField_def, smul_smul,
    mul_inv_cancel₀ (smoothVarDensity_pos μ hε hμ x).ne', one_smul]

end SmoothUnitField

/-! ### Divergence-Free Invariance and Weak* Convergence -/

section DivFreeAndWeakStar

private lemma continuous_euclidGradient {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : ContDiff ℝ 1 g) : Continuous (euclidGradient g) := by
  have heq : euclidGradient g = fun y ↦
      WithLp.toLp 2 fun j : Fin n ↦ fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ)) := by
    ext y j; simp
  rw [heq]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (continuous_pi fun j ↦ (hg.continuous_fderiv one_ne_zero).clm_apply continuous_const)

private lemma hasCompactSupport_fderiv_of {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcg : HasCompactSupport g) : HasCompactSupport (fderiv ℝ g) := by
  refine HasCompactSupport.of_support_subset_isCompact hcg fun y hy ↦ ?_
  by_contra hnot
  exact hy ((notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (fderiv_const_apply 0))

private lemma hasCompactSupport_euclidGradient_of {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hcg : HasCompactSupport g) : HasCompactSupport (euclidGradient g) := by
  refine HasCompactSupport.of_support_subset_isCompact hcg fun y hy ↦ ?_
  by_contra hnot
  have hf0 : fderiv ℝ g y = 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq.trans (fderiv_const_apply 0)
  apply hy; ext j; simp [hf0]

private lemma norm_euclidGradient_le {n : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    (hC : ∀ y, ‖fderiv ℝ g y‖ ≤ C) (y : EuclideanSpace ℝ (Fin n)) :
    ‖euclidGradient g y‖ ≤ (n : ℝ) * max C 0 := by
  have hv : euclidGradient g y =
      ∑ j : Fin n, euclidGradient g y j • EuclideanSpace.single j (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  calc ‖euclidGradient g y‖
    _ ≤ ∑ j : Fin n, |euclidGradient g y j| := by
      conv_lhs => rw [hv]
      exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp [norm_smul])
    _ ≤ ∑ _j : Fin n, max C 0 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [euclidGradient_apply, ← Real.norm_eq_abs]
      calc ‖fderiv ℝ g y (EuclideanSpace.single j (1 : ℝ))‖
        _ ≤ ‖fderiv ℝ g y‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := (fderiv ℝ g y).le_opNorm _
        _ ≤ max C 0 * 1 := by
          gcongr
          · exact (hC y).trans (le_max_left _ _)
          · simp
        _ = max C 0 := mul_one _
    _ = (n : ℝ) * max C 0 := by simp

private lemma chargePair_euclidGradient_eq_zero_of_compactSupport {n : ℕ} {μ : Charge n}
    (hdiv : IsDivFree μ) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiff ℝ 1 h)
    (hch : HasCompactSupport h) :
    chargePair μ (euclidGradient h) = 0 := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let bump : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := fun k ↦
    ⟨1 / ((k : ℝ) + 2), 1 / ((k : ℝ) + 1), by positivity, by gcongr; linarith⟩
  let ρ : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ (bump k).normed volume
  let hk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k ↦ ρ k ⋆[L, volume] h
  have hhk_zero : ∀ k, chargePair μ (euclidGradient (hk k)) = 0 := fun k ↦ by
    let ψk : 𝓓(RnOpen n, ℝ) :=
      ⟨hk k, (bump k).hasCompactSupport_normed.contDiff_convolution_left L
        ((bump k).contDiff_normed (n := (⊤ : ℕ∞))) hh.continuous.locallyIntegrable,
        (bump k).hasCompactSupport_normed.convolution L hch, subset_univ _⟩
    exact (isDivFree_iff μ).mp hdiv ψk
  have hgrad_cont := continuous_euclidGradient hh
  obtain ⟨Ch, hCh⟩ :=
    hgrad_cont.bounded_above_of_compact_support (hasCompactSupport_euclidGradient_of hch)
  have hCh' : ∀ y, ‖euclidGradient h y‖ ≤ max Ch 0 := fun y ↦ (hCh y).trans (le_max_left _ _)
  have hgrad_eq : ∀ k y j,
      euclidGradient (hk k) y j = (ρ k ⋆[L, volume] fun z ↦ euclidGradient h z j) y := by
    intro k y j
    simp only [euclidGradient_apply, hk]
    have hfd := hch.hasFDerivAt_convolution_right (μ := volume) L
      ((bump k).continuous_normed (μ := volume)).locallyIntegrable hh y
    have hconv := congrArg (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      T (EuclideanSpace.single j (1 : ℝ))) hfd.fderiv
    rw [hconv, convolution_precompR_apply (μ := volume) L
      ((bump k).continuous_normed (μ := volume)).locallyIntegrable (hch.fderiv ℝ)
      (hh.continuous_fderiv one_ne_zero)]
  have hhk_bd : ∀ k y, ‖euclidGradient (hk k) y‖ ≤ (n : ℝ) * max Ch 0 := fun k y ↦ by
    have hv : euclidGradient (hk k) y =
        ∑ j : Fin n, euclidGradient (hk k) y j • EuclideanSpace.single j (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    calc ‖euclidGradient (hk k) y‖
      _ ≤ ∑ j : Fin n, |euclidGradient (hk k) y j| := by
        conv_lhs => rw [hv]
        exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by simp [norm_smul])
      _ ≤ ∑ _j : Fin n, max Ch 0 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hgrad_eq k y j, convolution_def]
        have hint_bd : Integrable (fun t ↦ ρ k t * max Ch 0) volume :=
          (bump k).integrable_normed.mul_const _
        have hint_val : Integrable (fun t ↦ L (ρ k t) (euclidGradient h (y - t) j)) volume := by
          have hc : Continuous (fun t ↦ L (ρ k t) (euclidGradient h (y - t) j)) :=
            ((bump k).continuous_normed).mul
              ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp
                (hgrad_cont.comp (continuous_const.sub continuous_id))))
          refine Integrable.mono' hint_bd hc.aestronglyMeasurable
            (Filter.Eventually.of_forall fun t ↦ ?_)
          dsimp only [ρ]
          simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
            Real.norm_eq_abs, abs_of_nonneg ((bump k).nonneg_normed t)]
          exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ j).trans (hCh' _))
            ((bump k).nonneg_normed t)
        calc |∫ t, L (ρ k t) (euclidGradient h (y - t) j)|
          _ = ‖∫ t, L (ρ k t) (euclidGradient h (y - t) j)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ t, ‖L (ρ k t) (euclidGradient h (y - t) j)‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t, ρ k t * max Ch 0 := by
            refine integral_mono hint_val.norm hint_bd fun t ↦ ?_
            dsimp only [ρ]
            simp only [L, ContinuousLinearMap.lsmul_apply, smul_eq_mul, norm_mul,
              Real.norm_eq_abs, abs_of_nonneg ((bump k).nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ j).trans (hCh' _))
              ((bump k).nonneg_normed t)
          _ = max Ch 0 := by rw [integral_mul_const, (bump k).integral_normed, one_mul]
      _ = (n : ℝ) * max Ch 0 := by simp
  have hhk_cd : ∀ k, ContDiff ℝ 1 (hk k) := fun k ↦
    ((bump k).hasCompactSupport_normed.contDiff_convolution_left L
      ((bump k).contDiff_normed (n := (⊤ : ℕ∞))) hh.continuous.locallyIntegrable).of_le
      (by simp : (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω))
  have htend : ∀ y, Filter.Tendsto (fun k ↦ ‖euclidGradient (hk k) y - euclidGradient h y‖)
      Filter.atTop (𝓝 0) := fun y ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_norm]
    have hcomp : Filter.Tendsto (fun k ↦ WithLp.ofLp (euclidGradient (hk k) y))
        Filter.atTop (𝓝 (WithLp.ofLp (euclidGradient h y))) := by
      rw [tendsto_pi_nhds]; intro j
      change Filter.Tendsto (fun k ↦ euclidGradient (hk k) y j) Filter.atTop
        (𝓝 (euclidGradient h y j))
      simp_rw [hgrad_eq]
      exact ContDiffBump.convolution_tendsto_right_of_continuous
        tendsto_one_div_add_atTop_nhds_zero_nat
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hgrad_cont)) y
    have hvec := (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp hcomp
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hvec
  have hint_tend : Filter.Tendsto
      (fun k ↦ ∫ y, ‖euclidGradient (hk k) y - euclidGradient h y‖ ∂μ.variation)
      Filter.atTop (𝓝 0) := by
    have h0 : ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ∂μ.variation = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ ((n : ℝ) + 1) * max Ch 0)
      (fun k ↦ ((continuous_euclidGradient (hhk_cd k)).sub hgrad_cont).norm.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall htend)
    rw [Real.norm_eq_abs, abs_norm]
    exact (norm_sub_le _ _).trans (by linarith [hhk_bd k y, hCh' y])
  have hgrad_bd : Bornology.IsBounded (Set.range (euclidGradient h)) :=
    isBounded_iff_forall_norm_le.mpr ⟨max Ch 0, by rintro _ ⟨y, rfl⟩; exact hCh' y⟩
  have hle : ∀ k, |chargePair μ (euclidGradient h)| ≤
      ∫ y, ‖euclidGradient (hk k) y - euclidGradient h y‖ ∂μ.variation := fun k ↦ by
    have hkm := (continuous_euclidGradient (hhk_cd k)).measurable
    have hkb : Bornology.IsBounded (Set.range (euclidGradient (hk k))) :=
      isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) * max Ch 0, by rintro _ ⟨y, rfl⟩; exact hhk_bd k y⟩
    have hsub := chargePair_sub_right μ hkm hkb hgrad_cont.measurable hgrad_bd
    rw [hhk_zero k, zero_sub] at hsub
    rw [← abs_neg, ← hsub]
    exact abs_chargePair_le μ (hkm.sub hgrad_cont.measurable)
      (isBounded_iff_forall_norm_le.mpr ⟨((n : ℝ) + 1) * max Ch 0, by
        rintro _ ⟨y, rfl⟩; exact (norm_sub_le _ _).trans (by linarith [hhk_bd k y, hCh' y])⟩)
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hint_tend hle)
    (abs_nonneg _))

/-- If $\mathrm{div}(\mu) = 0$ and $g \in C^1(\mathbb{R}^n)$ has both $g$ and $Dg$ globally
bounded, then $\langle \mu, \nabla g \rangle = 0$. -/
theorem chargePair_euclidGradient_eq_zero_of_isDivFree {n : ℕ} {μ : Charge n}
    (hdiv : IsDivFree μ) {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgb : Bornology.IsBounded (Set.range g))
    (hg'b : Bornology.IsBounded (Set.range (fderiv ℝ g))) :
    chargePair μ (euclidGradient g) = 0 := by
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let gk : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦ χ (((k : ℝ) + 1)⁻¹ • y) * g y
  have hχ_cd : ContDiff ℝ 1 (χ : EuclideanSpace ℝ (Fin n) → ℝ) := χ.contDiff
  obtain ⟨Cχ, hCχ⟩ := (hχ_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hasCompactSupport_fderiv_of χ.hasCompactSupport)
  obtain ⟨Cg, hCg⟩ := isBounded_iff_forall_norm_le.mp hgb
  obtain ⟨Cg', hCg'⟩ := isBounded_iff_forall_norm_le.mp hg'b
  let M₀ : ℝ := max Cg 0 * max Cχ 0 + max Cg' 0
  have hgk_cd : ∀ k, ContDiff ℝ 1 (gk k) := fun k ↦
    (hχ_cd.comp (contDiff_id.const_smul ((k : ℝ) + 1)⁻¹)).mul hg
  have hgk_zero : ∀ k, chargePair μ (euclidGradient (gk k)) = 0 := fun k ↦ by
    let R : ℝ := (k : ℝ) + 1
    have hR : 0 < R := by positivity
    have hcs : HasCompactSupport (gk k) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
        fun y hy ↦ ?_
      by_contra hnot
      have hgt : 2 * R < ‖y‖ := by simpa [not_le] using hnot
      have hdist : χ.rOut ≤ dist (R⁻¹ • y) 0 := by
        simp only [χ, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
        rw [← div_eq_inv_mul, le_div_iff₀ hR]
        exact hgt.le
      simp [gk, R, χ.zero_of_le_dist hdist] at hy
    exact chargePair_euclidGradient_eq_zero_of_compactSupport hdiv (hgk_cd k) hcs
  have hgk_diff : ∀ k y, ‖fderiv ℝ (gk k) y‖ ≤ M₀ := fun k y ↦ by
    let R : ℝ := (k : ℝ) + 1
    have hR : 1 ≤ R := by dsimp only [R]; linarith
    have hχk_diff : HasFDerivAt (fun z ↦ χ (R⁻¹ • z))
        (R⁻¹ • fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • y)) y := by
      have hd := (hχ_cd.differentiable one_ne_zero (R⁻¹ • y)).hasFDerivAt
      simpa only [Function.comp_def, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_id] using hd.comp y ((hasFDerivAt_id y).const_smul R⁻¹)
    have hmul := (hχk_diff.mul (hg.differentiable one_ne_zero y).hasFDerivAt).fderiv
    change fderiv ℝ (gk k) y = _ at hmul
    rw [hmul]
    calc ‖χ (R⁻¹ • y) • fderiv ℝ g y +
          g y • (R⁻¹ • fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • y))‖
      _ ≤ ‖χ (R⁻¹ • y) • fderiv ℝ g y‖ +
          ‖g y • (R⁻¹ • fderiv ℝ (χ : EuclideanSpace ℝ (Fin n) → ℝ) (R⁻¹ • y))‖ :=
        norm_add_le _ _
      _ ≤ 1 * max Cg' 0 + max Cg 0 * (1 * max Cχ 0) := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg χ.nonneg, abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le hR))]
        gcongr
        · exact χ.le_one
        · exact (hCg' _ ⟨y, rfl⟩).trans (le_max_left _ _)
        · exact (hCg _ ⟨y, rfl⟩).trans (le_max_left _ _)
        · exact inv_le_one_of_one_le₀ hR
        · exact (hCχ _).trans (le_max_left _ _)
      _ = M₀ := by dsimp only [M₀]; ring
  have hgrad_g_cont := continuous_euclidGradient hg
  have hgrad_g_bd : Bornology.IsBounded (Set.range (euclidGradient g)) :=
    isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) * max Cg' 0, by
      rintro _ ⟨y, rfl⟩; exact norm_euclidGradient_le (fun z ↦ hCg' _ ⟨z, rfl⟩) y⟩
  have hgk_norm : ∀ k y, ‖euclidGradient (gk k) y‖ ≤ (n : ℝ) * max M₀ 0 := fun k y ↦
    norm_euclidGradient_le (hgk_diff k) y
  have htend_pt : ∀ y, Filter.Tendsto (fun k ↦ ‖euclidGradient (gk k) y - euclidGradient g y‖)
      Filter.atTop (𝓝 0) := fun y ↦ by
    have hsmul : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • y) Filter.atTop (𝓝 0) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using hinv.smul_const y
    have hball : Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ 𝓝 0 :=
      Metric.ball_mem_nhds 0 zero_lt_one
    have hev_k : ∀ᶠ k in Filter.atTop, gk k =ᶠ[𝓝 y] g := by
      filter_upwards [hsmul.eventually hball] with k hk
      have hev_y : ∀ᶠ w in 𝓝 y,
          ((k : ℝ) + 1)⁻¹ • w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 :=
        (continuous_id.const_smul ((k : ℝ) + 1)⁻¹).continuousAt.tendsto.eventually
          (Metric.isOpen_ball.mem_nhds hk)
      filter_upwards [hev_y] with w hw
      have hclosed : ((k : ℝ) + 1)⁻¹ • w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) χ.rIn :=
        Metric.ball_subset_closedBall hw
      simp [gk, χ.one_of_mem_closedBall hclosed]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_k] with k hk
    have hf_eq : fderiv ℝ (gk k) y = fderiv ℝ g y := hk.fderiv_eq
    have hgrad_eq : euclidGradient (gk k) y = euclidGradient g y := by ext j; simp [hf_eq]
    simp [hgrad_eq]
  let B₀ : ℝ := (n : ℝ) * max M₀ 0 + (n : ℝ) * max Cg' 0
  have hint_tend : Filter.Tendsto
      (fun k ↦ ∫ y, ‖euclidGradient (gk k) y - euclidGradient g y‖ ∂μ.variation)
      Filter.atTop (𝓝 0) := by
    have h0 : ∫ _ : EuclideanSpace ℝ (Fin n), (0 : ℝ) ∂μ.variation = 0 := by simp
    rw [← h0]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B₀)
      (fun k ↦ ((continuous_euclidGradient (hgk_cd k)).sub hgrad_g_cont).norm.aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Filter.Eventually.of_forall fun y ↦ ?_)
      (Filter.Eventually.of_forall htend_pt)
    rw [Real.norm_eq_abs, abs_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hgk_norm k y)
      (norm_euclidGradient_le (fun z ↦ hCg' _ ⟨z, rfl⟩) y))
  have hle : ∀ k, |chargePair μ (euclidGradient g)| ≤
      ∫ y, ‖euclidGradient (gk k) y - euclidGradient g y‖ ∂μ.variation := fun k ↦ by
    have hkm := (continuous_euclidGradient (hgk_cd k)).measurable
    have hkb : Bornology.IsBounded (Set.range (euclidGradient (gk k))) :=
      isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) * max M₀ 0, by
        rintro _ ⟨y, rfl⟩; exact hgk_norm k y⟩
    have hsub := chargePair_sub_right μ hkm hkb hgrad_g_cont.measurable hgrad_g_bd
    rw [hgk_zero k, zero_sub] at hsub
    rw [← abs_neg, ← hsub]
    exact abs_chargePair_le μ (hkm.sub hgrad_g_cont.measurable)
      (isBounded_iff_forall_norm_le.mpr ⟨B₀, by
        rintro _ ⟨y, rfl⟩
        exact (norm_sub_le _ _).trans (add_le_add (hgk_norm k y)
          (norm_euclidGradient_le (fun z ↦ hCg' _ ⟨z, rfl⟩) y))⟩)
  exact abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds hint_tend hle)
    (abs_nonneg _))

/-- If $\mathrm{div}(\mu) = 0$, $\varepsilon > 0$, $\mu \ne 0$, and
$\psi \in \mathscr{D}(\mathbb{R}^n)$, then
$\int_{\mathbb{R}^n} \langle \phi_\varepsilon(x), \nabla \psi(x) \rangle \,
(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)(x)\,dx = 0$. -/
theorem integral_inner_smoothUnitField_euclidGradient_eq_zero {n : ℕ} {μ : Charge n}
    (hdiv : IsDivFree μ) {ε : ℝ} (hε : 0 < ε) (hμ : μ ≠ 0) (ψ : 𝓓(RnOpen n, ℝ)) :
    ∫ x, ⟪smoothUnitField μ ε x, euclidGradient ψ x⟫_ℝ * smoothVarDensity μ ε x = 0 := by
  have hrewrite :
      (fun x ↦ ⟪smoothUnitField μ ε x, euclidGradient ψ x⟫_ℝ * smoothVarDensity μ ε x) =
        fun x ↦ ⟪smoothChargeDensity μ ε x, euclidGradient ψ x⟫_ℝ := by
    ext x
    rw [mul_comm, ← real_inner_smul_left, smoothUnitField_smul_smoothVarDensity μ hε hμ x]
  rw [hrewrite]
  obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  have hψ_cd : ContDiff ℝ 1 (ψ : EuclideanSpace ℝ (Fin n) → ℝ) := ψ.contDiff.of_le (by simp)
  have hψ_grad_cont := continuous_euclidGradient hψ_cd
  have hψ_grad_supp := hasCompactSupport_euclidGradient_of ψ.hasCompactSupport
  have hψ_grad_int : Integrable (euclidGradient ψ) :=
    hψ_grad_cont.integrable_of_hasCompactSupport hψ_grad_supp
  obtain ⟨Cψ, hCψ⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨Cψ', hCψ'⟩ := (hψ_cd.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hasCompactSupport_fderiv_of ψ.hasCompactSupport)
  let C₀ : ℝ := max Cψ 0
  let C₁ : ℝ := max Cψ' 0
  have hCψ_bd : ∀ z, |ψ z| ≤ C₀ := fun z ↦ (hCψ z).trans (le_max_left _ _)
  have hCψ'_bd : ∀ z, ‖fderiv ℝ ψ z‖ ≤ C₁ := fun z ↦ (hCψ' z).trans (le_max_left _ _)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ ∫ x, ψ x * lorentzKernel n ε (x - y)
  have hg_shift : ∀ y, g y = ∫ z, ψ (y + z) * lorentzKernel n ε z := fun y ↦ by
    simpa [g, add_sub_cancel_left] using
      (integral_add_left_eq_self (fun x ↦ ψ x * lorentzKernel n ε (x - y)) y).symm
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    fun y z ↦ lorentzKernel n ε z • fderiv ℝ ψ (y + z)
  have hH'_meas : ∀ y, AEStronglyMeasurable (H' y) volume := fun y ↦
    ((lorentzKernel_contDiff.continuous).smul
      ((hψ_cd.continuous_fderiv one_ne_zero).comp
        (continuous_const.add continuous_id))).aestronglyMeasurable
  have hH'_bd : ∀ y z, ‖H' y z‖ ≤ C₁ * lorentzKernel n ε z := fun y z ↦ by
    dsimp only [H']
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hCψ'_bd _) (lorentzKernel_nonneg hε z)
  have hH_meas : ∀ y, AEStronglyMeasurable (fun z ↦ ψ (y + z) * lorentzKernel n ε z) volume :=
    fun y ↦ ((ψ.continuous.comp (continuous_const.add continuous_id)).mul
      lorentzKernel_contDiff.continuous).aestronglyMeasurable
  have hH_int : ∀ y, Integrable (fun z ↦ ψ (y + z) * lorentzKernel n ε z) volume := fun y ↦ by
    refine Integrable.mono' ((integrable_lorentzKernel hε).const_mul C₀) (hH_meas y)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lorentzKernel_nonneg hε z), mul_comm C₀]
    exact (mul_le_mul_of_nonneg_right (hCψ_bd _) (lorentzKernel_nonneg hε z)).trans_eq
      (mul_comm _ _)
  have hdiff_pt : ∀ y z, HasFDerivAt (fun w ↦ ψ (w + z) * lorentzKernel n ε z) (H' y z) y :=
    fun y z ↦ by
      have hψ_at : HasFDerivAt (fun w ↦ ψ (w + z)) (fderiv ℝ ψ (y + z)) y := by
        have hd := ((hψ_cd.differentiable one_ne_zero (y + z)).hasFDerivAt)
        exact (hd.comp y ((hasFDerivAt_id y).add_const z)).congr_fderiv (by ext v; simp)
      simpa [H', mul_comm] using hψ_at.mul_const (lorentzKernel n ε z)
  have hg_fderiv : ∀ y, HasFDerivAt g (∫ z, H' y z) y := fun y ↦ by
    have h1 : HasFDerivAt (fun w ↦ ∫ z, ψ (w + z) * lorentzKernel n ε z) (∫ z, H' y z) y :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
        (Filter.Eventually.of_forall hH_meas) (hH_int y) (hH'_meas y)
        (Filter.Eventually.of_forall fun z w _ ↦ hH'_bd w z)
        ((integrable_lorentzKernel hε).const_mul C₁)
        (Filter.Eventually.of_forall fun z w _ ↦ hdiff_pt w z)
    simpa only [← funext hg_shift] using h1
  have hg_cd : ContDiff ℝ 1 g := by
    have hcont : Continuous (fderiv ℝ g) := by
      rw [show fderiv ℝ g = fun y ↦ ∫ z, H' y z from funext fun y ↦ (hg_fderiv y).fderiv]
      refine continuous_of_dominated (bound := fun z ↦ C₁ * lorentzKernel n ε z) hH'_meas
        (fun y ↦ Filter.Eventually.of_forall fun z ↦ hH'_bd y z)
        ((integrable_lorentzKernel hε).const_mul C₁) (Filter.Eventually.of_forall fun z ↦ ?_)
      have hfd_cont : Continuous
          (fun y ↦ fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (y + z)) :=
        (hψ_cd.continuous_fderiv one_ne_zero).comp (continuous_id.add continuous_const)
      exact (continuous_const (y := lorentzKernel n ε z)).smul hfd_cont
    exact contDiff_one_iff_fderiv.mpr ⟨fun y ↦ (hg_fderiv y).differentiableAt, hcont⟩
  have hg_bd : Bornology.IsBounded (Set.range g) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨C₀, ?_⟩
    rintro _ ⟨y, rfl⟩
    rw [hg_shift y, Real.norm_eq_abs]
    calc |∫ z, ψ (y + z) * lorentzKernel n ε z|
      _ = ‖∫ z, ψ (y + z) * lorentzKernel n ε z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ z, ‖ψ (y + z) * lorentzKernel n ε z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, C₀ * lorentzKernel n ε z := by
        refine integral_mono (hH_int y).norm ((integrable_lorentzKernel hε).const_mul C₀) fun z ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lorentzKernel_nonneg hε z), mul_comm C₀]
        exact (mul_le_mul_of_nonneg_right (hCψ_bd _) (lorentzKernel_nonneg hε z)).trans_eq
          (mul_comm _ _)
      _ = C₀ := by rw [integral_const_mul, integral_lorentzKernel_eq_one hε, mul_one]
  have hg'_pt : ∀ y, ‖fderiv ℝ g y‖ ≤ C₁ := fun y ↦ by
    rw [(hg_fderiv y).fderiv]
    have hH'_int : Integrable (H' y) volume :=
      Integrable.mono' ((integrable_lorentzKernel hε).const_mul C₁) (hH'_meas y)
        (Filter.Eventually.of_forall (hH'_bd y))
    calc ‖∫ z, H' y z‖
      _ ≤ ∫ z, ‖H' y z‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, C₁ * lorentzKernel n ε z :=
        integral_mono hH'_int.norm ((integrable_lorentzKernel hε).const_mul C₁) (hH'_bd y)
      _ = C₁ := by rw [integral_const_mul, integral_lorentzKernel_eq_one hε, mul_one]
  have hg'_bd : Bornology.IsBounded (Set.range (fderiv ℝ g)) :=
    isBounded_iff_forall_norm_le.mpr ⟨C₁, by rintro _ ⟨y, rfl⟩; exact hg'_pt y⟩
  have hzero := chargePair_euclidGradient_eq_zero_of_isDivFree hdiv hg_cd hg_bd hg'_bd
  have hgrad_g_grad := hpair (euclidGradient g) (continuous_euclidGradient hg_cd).measurable
    (isBounded_iff_forall_norm_le.mpr ⟨(n : ℝ) * max C₁ 0, by
      rintro _ ⟨y, rfl⟩; exact norm_euclidGradient_le hg'_pt y⟩)
  have hgrad_g_eq : ∀ y,
      euclidGradient g y = ∫ x, lorentzKernel n ε (x - y) • euclidGradient ψ x := by
    intro y
    have hint_x : Integrable (fun x ↦ lorentzKernel n ε (x - y) • euclidGradient ψ x) volume := by
      refine Integrable.mono' (hψ_grad_int.norm.const_mul ((Real.pi * ε)⁻¹ ^ n))
        ((lorentzKernel_contDiff.continuous.comp
          (continuous_id.sub continuous_const)).smul hψ_grad_cont).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
      exact mul_le_mul_of_nonneg_right (lorentzKernel_le_const hε _) (norm_nonneg _)
    ext j
    have hcomm : (∫ x, lorentzKernel n ε (x - y) • euclidGradient ψ x) j =
        ∫ x, lorentzKernel n ε (x - y) * euclidGradient ψ x j := by
      simpa using ((coordCLM n j).integral_comp_comm hint_x).symm
    rw [hcomm, euclidGradient_apply, (hg_fderiv y).fderiv]
    have hH'_int : Integrable (H' y) volume :=
      Integrable.mono' ((integrable_lorentzKernel hε).const_mul C₁) (hH'_meas y)
        (Filter.Eventually.of_forall (hH'_bd y))
    rw [ContinuousLinearMap.integral_apply hH'_int]
    simpa [H', add_sub_cancel_left] using
      integral_add_left_eq_self (fun x ↦ lorentzKernel n ε (x - y) * euclidGradient ψ x j) y
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      lorentzKernel n ε (p.1 - p.2) * ⟪f p.2, euclidGradient ψ p.1⟫_ℝ)
      (volume.prod μ.variation) := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lorentzKernel n ε (p.1 - p.2) * ⟪f p.2, euclidGradient ψ p.1⟫_ℝ) :=
      (lorentzKernel_contDiff.continuous.comp
        (continuous_fst.sub continuous_snd)).measurable.mul
        (continuous_inner.measurable.comp ((hfm.comp measurable_snd).prodMk
          (hψ_grad_cont.measurable.comp measurable_fst)))
    refine Integrable.mono'
      ((hψ_grad_int.norm.const_mul ((Real.pi * ε)⁻¹ ^ n)).comp_fst μ.variation)
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lorentzKernel_nonneg hε _)]
    calc lorentzKernel n ε (x - y) * |⟪f y, euclidGradient ψ x⟫_ℝ|
      _ ≤ (Real.pi * ε)⁻¹ ^ n * (1 * ‖euclidGradient ψ x‖) :=
        mul_le_mul (lorentzKernel_le_const hε _)
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hf_le y) (norm_nonneg _)))
          (abs_nonneg _) (by positivity)
      _ = (Real.pi * ε)⁻¹ ^ n * ‖euclidGradient ψ x‖ := by ring
  have hlhs_fubini :
      ∫ x, ⟪smoothChargeDensity μ ε x, euclidGradient ψ x⟫_ℝ =
        ∫ y, ⟪f y, euclidGradient g y⟫_ℝ ∂μ.variation := by
    have hx_eq : ∀ x, ⟪smoothChargeDensity μ ε x, euclidGradient ψ x⟫_ℝ =
        ∫ y, lorentzKernel n ε (x - y) * ⟪f y, euclidGradient ψ x⟫_ℝ ∂μ.variation := fun x ↦ by
      rw [smoothChargeDensity_eq_integral_of_polar μ hε hfm hf_le hpair x]
      have hint_y : Integrable (fun y ↦ lorentzKernel n ε (x - y) • f y) μ.variation := by
        refine Integrable.mono' (g := fun _ ↦ (Real.pi * ε)⁻¹ ^ n) (integrable_const _)
          ((lorentzKernel_contDiff.continuous.comp
            (continuous_const.sub continuous_id)).measurable.smul hfm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
        exact (mul_le_mul_of_nonneg_left (hf_le y) (lorentzKernel_nonneg hε _)).trans
          ((mul_one _).le.trans (lorentzKernel_le_const hε _))
      have hcomm : ⟪euclidGradient ψ x, ∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation⟫_ℝ =
          ∫ y, lorentzKernel n ε (x - y) * ⟪f y, euclidGradient ψ x⟫_ℝ ∂μ.variation := by
        calc ⟪euclidGradient ψ x, ∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation⟫_ℝ
          _ = (innerSL ℝ (euclidGradient ψ x))
                (∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation) := rfl
          _ = ∫ y, (innerSL ℝ (euclidGradient ψ x)) (lorentzKernel n ε (x - y) • f y)
                ∂μ.variation :=
            ((innerSL ℝ (euclidGradient ψ x)).integral_comp_comm hint_y).symm
          _ = ∫ y, lorentzKernel n ε (x - y) * ⟪f y, euclidGradient ψ x⟫_ℝ ∂μ.variation := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            change ⟪euclidGradient ψ x, lorentzKernel n ε (x - y) • f y⟫_ℝ = _
            rw [real_inner_smul_right, real_inner_comm]
      rw [real_inner_comm, hcomm]
    have hy_eq : ∀ y, ⟪f y, euclidGradient g y⟫_ℝ =
        ∫ x, lorentzKernel n ε (x - y) * ⟪f y, euclidGradient ψ x⟫_ℝ := fun y ↦ by
      rw [hgrad_g_eq y]
      have hint_x : Integrable (fun x ↦ lorentzKernel n ε (x - y) • euclidGradient ψ x) volume := by
        refine Integrable.mono' (hψ_grad_int.norm.const_mul ((Real.pi * ε)⁻¹ ^ n))
          (lorentzKernel_contDiff.continuous.comp
            (continuous_id.sub continuous_const) |>.smul hψ_grad_cont).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
        exact mul_le_mul_of_nonneg_right (lorentzKernel_le_const hε _) (norm_nonneg _)
      calc ⟪f y, ∫ x, lorentzKernel n ε (x - y) • euclidGradient ψ x⟫_ℝ
        _ = (innerSL ℝ (f y)) (∫ x, lorentzKernel n ε (x - y) • euclidGradient ψ x) := rfl
        _ = ∫ x, (innerSL ℝ (f y)) (lorentzKernel n ε (x - y) • euclidGradient ψ x) :=
          ((innerSL ℝ (f y)).integral_comp_comm hint_x).symm
        _ = ∫ x, lorentzKernel n ε (x - y) * ⟪f y, euclidGradient ψ x⟫_ℝ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ⟪f y, lorentzKernel n ε (x - y) • euclidGradient ψ x⟫_ℝ = _
          rw [real_inner_smul_right]
    simp_rw [hx_eq, hy_eq]
    exact integral_integral_swap hprod_int
  rw [hlhs_fubini, ← hgrad_g_grad, hzero]

private lemma lorentzKernel_smul_scaling {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin n)) :
    lorentzKernel n ε (ε • u) = ε⁻¹ ^ n * lorentzKernel n 1 u := by
  simp [lorentzKernel_def, inv_mul_cancel_left₀ hε.ne']

private lemma integral_lorentzKernel_smul_eq {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} (hε : 0 < ε) (h : EuclideanSpace ℝ (Fin n) → E)
    (y : EuclideanSpace ℝ (Fin n)) :
    ∫ x, lorentzKernel n ε (x - y) • h x = ∫ u, lorentzKernel n 1 u • h (y + ε • u) := by
  have h1 : ∫ x, lorentzKernel n ε (x - y) • h x = ∫ z, lorentzKernel n ε z • h (y + z) := by
    simpa [add_sub_cancel_left] using
      (integral_add_left_eq_self (fun x ↦ lorentzKernel n ε (x - y) • h x) y).symm
  rw [h1]
  have h2 := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun z ↦ lorentzKernel n ε z • h (y + z)) ε (hR := hε.le)
  rw [finrank_euclideanSpace_fin] at h2
  have h3 : ∫ u : EuclideanSpace ℝ (Fin n), lorentzKernel n ε (ε • u) • h (y + ε • u) =
      (ε ^ n)⁻¹ • ∫ u, lorentzKernel n 1 u • h (y + ε • u) := by
    have heq : (fun u : EuclideanSpace ℝ (Fin n) ↦ lorentzKernel n ε (ε • u) • h (y + ε • u)) =
        fun u ↦ (ε ^ n)⁻¹ • (lorentzKernel n 1 u • h (y + ε • u)) := by
      ext u
      rw [lorentzKernel_smul_scaling hε u, inv_pow, smul_smul]
    rw [heq, integral_smul]
  rw [h3] at h2
  have hpow : (ε ^ n)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero n hε.ne')
  exact smul_right_injective E hpow h2.symm

private lemma tendsto_integral_lorentzKernel_smul {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {h : EuclideanSpace ℝ (Fin n) → E} (hhc : Continuous h)
    {C : ℝ} (hC : ∀ x, ‖h x‖ ≤ C) (y : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun ε ↦ ∫ x, lorentzKernel n ε (x - y) • h x) (𝓝[>] 0) (𝓝 (h y)) := by
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ x, ‖h x‖ ≤ C₀ := fun x ↦ (hC x).trans (le_max_left _ _)
  have h_ev : (fun ε ↦ ∫ x, lorentzKernel n ε (x - y) • h x) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ u, lorentzKernel n 1 u • h (y + ε • u) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact integral_lorentzKernel_smul_eq hε h y
  rw [Filter.tendsto_congr' h_ev]
  have hlim_eq : h y = ∫ u : EuclideanSpace ℝ (Fin n), lorentzKernel n 1 u • h y := by
    rw [integral_smul_const, integral_lorentzKernel_eq_one zero_lt_one, one_smul]
  rw [hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ C₀ * lorentzKernel n 1 u)
    (Filter.Eventually.of_forall fun ε ↦
      (lorentzKernel_contDiff.continuous.smul (g := fun u ↦ h (y + ε • u))
        (hhc.comp (continuous_const.add (continuous_id.const_smul ε)))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ε ↦ Filter.Eventually.of_forall fun u ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg zero_lt_one u), mul_comm]
      exact mul_le_mul_of_nonneg_right (hC₀ _) (lorentzKernel_nonneg zero_lt_one u))
    ((integrable_lorentzKernel zero_lt_one).const_mul C₀)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  have hpt : Filter.Tendsto (fun ε : ℝ ↦ y + ε • u) (𝓝[>] 0) (𝓝 (y + (0 : ℝ) • u)) :=
    tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds Filter.tendsto_id).smul
      tendsto_const_nhds)
  rw [zero_smul, add_zero] at hpt
  exact tendsto_const_nhds.smul ((hhc.tendsto y).comp hpt)

/-- Weak$^*$ convergence $\mu * k_\varepsilon \to \mu$ as $\varepsilon \to 0^+$ tested against
any bounded continuous vector field $\varphi : \mathbb{R}^n \to \mathbb{R}^n$. -/
theorem tendsto_integral_inner_smoothChargeDensity {n : ℕ} (μ : Charge n)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφc : Continuous φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    Filter.Tendsto (fun ε ↦ ∫ x, ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ) (𝓝[>] 0)
      (𝓝 (chargePair μ φ)) := by
  obtain ⟨f, hfm, hf_le, _, _, _, hpair⟩ := exists_polarDensity μ
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ x, ‖φ x‖ ≤ C₀ := fun x ↦ (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)
  rw [hpair φ hφc.measurable hφb]
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ε y ↦ ⟪f y, ∫ x, lorentzKernel n ε (x - y) • φ x⟫_ℝ
  have hprod_int : ∀ ε > 0,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lorentzKernel n ε (p.1 - p.2) * ⟪f p.2, φ p.1⟫_ℝ) (volume.prod μ.variation) :=
    fun ε hε ↦ by
      have hm : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          lorentzKernel n ε (p.1 - p.2) * ⟪f p.2, φ p.1⟫_ℝ) :=
        (lorentzKernel_contDiff.continuous.comp
          (continuous_fst.sub continuous_snd)).measurable.mul
          (continuous_inner.measurable.comp ((hfm.comp measurable_snd).prodMk
            (hφc.measurable.comp measurable_fst)))
      refine Integrable.mono' ((integrable_prod_lorentzKernel μ hε).const_mul C₀)
        hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hf_le y) (hC₀ x) (norm_nonneg _) zero_le_one |>.trans_eq (one_mul _)))
        (lorentzKernel_nonneg hε _)
  have h_ev : (fun ε ↦ ∫ x, ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ y, F ε y ∂μ.variation := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hx_eq : ∀ x, ⟪smoothChargeDensity μ ε x, φ x⟫_ℝ =
        ∫ y, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ ∂μ.variation := fun x ↦ by
      rw [smoothChargeDensity_eq_integral_of_polar μ hε hfm hf_le hpair x]
      have hint_y : Integrable (fun y ↦ lorentzKernel n ε (x - y) • f y) μ.variation := by
        refine Integrable.mono' (g := fun _ ↦ (Real.pi * ε)⁻¹ ^ n) (integrable_const _)
          ((lorentzKernel_contDiff.continuous.comp
            (continuous_const.sub continuous_id)).measurable.smul hfm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun y ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _)]
        exact (mul_le_mul_of_nonneg_left (hf_le y) (lorentzKernel_nonneg hε _)).trans
          ((mul_one _).le.trans (lorentzKernel_le_const hε _))
      have hcomm : ⟪φ x, ∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation⟫_ℝ =
          ∫ y, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ ∂μ.variation := by
        calc ⟪φ x, ∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation⟫_ℝ
          _ = (innerSL ℝ (φ x)) (∫ y, lorentzKernel n ε (x - y) • f y ∂μ.variation) := rfl
          _ = ∫ y, (innerSL ℝ (φ x)) (lorentzKernel n ε (x - y) • f y) ∂μ.variation :=
            ((innerSL ℝ (φ x)).integral_comp_comm hint_y).symm
          _ = ∫ y, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ ∂μ.variation := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
            change ⟪φ x, lorentzKernel n ε (x - y) • f y⟫_ℝ = _
            rw [real_inner_smul_right, real_inner_comm]
      rw [real_inner_comm, hcomm]
    have hy_eq : ∀ y, F ε y = ∫ x, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ := fun y ↦ by
      have hint_x : Integrable (fun x ↦ lorentzKernel n ε (x - y) • φ x) volume := by
        refine Integrable.mono' ((integrable_lorentzKernel hε).comp_sub_right y |>.const_mul C₀)
          ((lorentzKernel_contDiff.continuous.comp
            (continuous_id.sub continuous_const)).smul hφc).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
      dsimp only [F]
      calc ⟪f y, ∫ x, lorentzKernel n ε (x - y) • φ x⟫_ℝ
        _ = (innerSL ℝ (f y)) (∫ x, lorentzKernel n ε (x - y) • φ x) := rfl
        _ = ∫ x, (innerSL ℝ (f y)) (lorentzKernel n ε (x - y) • φ x) :=
          ((innerSL ℝ (f y)).integral_comp_comm hint_x).symm
        _ = ∫ x, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ⟪f y, lorentzKernel n ε (x - y) • φ x⟫_ℝ = _
          rw [real_inner_smul_right]
    simp_rw [hx_eq, hy_eq]
    exact integral_integral_swap (hprod_int ε hε)
  rw [Filter.tendsto_congr' h_ev]
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C₀, ?_⟩ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have heq : F ε = fun y ↦ ∫ x, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ := funext fun y ↦ by
      have hint_x : Integrable (fun x ↦ lorentzKernel n ε (x - y) • φ x) volume := by
        refine Integrable.mono' ((integrable_lorentzKernel hε).comp_sub_right y |>.const_mul C₀)
          ((lorentzKernel_contDiff.continuous.comp
            (continuous_id.sub continuous_const)).smul hφc).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
      dsimp only [F]
      calc ⟪f y, ∫ x, lorentzKernel n ε (x - y) • φ x⟫_ℝ
        _ = (innerSL ℝ (f y)) (∫ x, lorentzKernel n ε (x - y) • φ x) := rfl
        _ = ∫ x, (innerSL ℝ (f y)) (lorentzKernel n ε (x - y) • φ x) :=
          ((innerSL ℝ (f y)).integral_comp_comm hint_x).symm
        _ = ∫ x, lorentzKernel n ε (x - y) * ⟪f y, φ x⟫_ℝ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
          change ⟪f y, lorentzKernel n ε (x - y) • φ x⟫_ℝ = _
          rw [real_inner_smul_right]
    rw [heq]
    exact (hprod_int ε hε).integral_prod_right.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hint_x : Integrable (fun x ↦ lorentzKernel n ε (x - y) • φ x) volume := by
      refine Integrable.mono' ((integrable_lorentzKernel hε).comp_sub_right y |>.const_mul C₀)
        ((lorentzKernel_contDiff.continuous.comp
          (continuous_id.sub continuous_const)).smul hφc).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
      exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
    have hbd_int : ‖∫ x, lorentzKernel n ε (x - y) • φ x‖ ≤ C₀ := by
      calc ‖∫ x, lorentzKernel n ε (x - y) • φ x‖
        _ ≤ ∫ x, ‖lorentzKernel n ε (x - y) • φ x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, C₀ * lorentzKernel n ε (x - y) := by
          refine integral_mono hint_x.norm
            ((integrable_lorentzKernel hε).comp_sub_right y |>.const_mul C₀) fun x ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
          exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
        _ = C₀ := by
          rw [integral_const_mul, integral_sub_right_eq_self (lorentzKernel n ε) y,
            integral_lorentzKernel_eq_one hε, mul_one]
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul (hf_le y) hbd_int (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
  · refine Filter.Eventually.of_forall fun y ↦ ?_
    exact tendsto_const_nhds.inner (tendsto_integral_lorentzKernel_smul hφc hC₀ y)

/-- Weak$^*$ convergence $(\lvert\!\lvert\mu\rvert\!\rvert * k_\varepsilon)\,dx \to
\lvert\!\lvert\mu\rvert\!\rvert$ as $\varepsilon \to 0^+$ tested against any bounded continuous
function $g : \mathbb{R}^n \to \mathbb{R}$. -/
theorem tendsto_integral_mul_smoothVarDensity {n : ℕ} (μ : Charge n)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hgc : Continuous g)
    (hgb : Bornology.IsBounded (Set.range g)) :
    Filter.Tendsto (fun ε ↦ ∫ x, g x * smoothVarDensity μ ε x) (𝓝[>] 0)
      (𝓝 (∫ y, g y ∂μ.variation)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hgb
  let C₀ : ℝ := max C 0
  have hC₀ : ∀ x, ‖g x‖ ≤ C₀ := fun x ↦ (hC _ ⟨x, rfl⟩).trans (le_max_left _ _)
  let F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun ε y ↦ ∫ x, lorentzKernel n ε (x - y) • g x
  have hprod_int : ∀ ε > 0,
      Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lorentzKernel n ε (p.1 - p.2) * g p.1) (volume.prod μ.variation) := fun ε hε ↦ by
    have hc : Continuous (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        lorentzKernel n ε (p.1 - p.2) * g p.1) :=
      (lorentzKernel_contDiff.continuous.comp (continuous_fst.sub continuous_snd)).mul
        (hgc.comp continuous_fst)
    refine Integrable.mono' ((integrable_prod_lorentzKernel μ hε).const_mul C₀)
      hc.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, y⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
    exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
  have h_ev : (fun ε ↦ ∫ x, g x * smoothVarDensity μ ε x) =ᶠ[𝓝[>] 0]
      fun ε ↦ ∫ y, F ε y ∂μ.variation := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hx_eq : ∀ x, g x * smoothVarDensity μ ε x =
        ∫ y, lorentzKernel n ε (x - y) * g x ∂μ.variation := fun x ↦ by
      rw [smoothVarDensity_def, mul_comm, ← integral_mul_const]
    simp_rw [hx_eq]
    simpa [F, smul_eq_mul] using integral_integral_swap (hprod_int ε hε)
  rw [Filter.tendsto_congr' h_ev]
  refine tendsto_integral_filter_of_norm_le_const ?_ ⟨C₀, ?_⟩ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    simpa [F, smul_eq_mul] using (hprod_int ε hε).integral_prod_right.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hint_x : Integrable (fun x ↦ lorentzKernel n ε (x - y) • g x) volume := by
      refine Integrable.mono' ((integrable_lorentzKernel hε).comp_sub_right y |>.const_mul C₀)
        ((lorentzKernel_contDiff.continuous.comp
          (continuous_id.sub continuous_const)).smul hgc).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
      exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
    calc ‖F ε y‖
      _ ≤ ∫ x, ‖lorentzKernel n ε (x - y) • g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, C₀ * lorentzKernel n ε (x - y) := by
        refine integral_mono hint_x.norm
          ((integrable_lorentzKernel hε).comp_sub_right y |>.const_mul C₀) fun x ↦ ?_
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (lorentzKernel_nonneg hε _), mul_comm C₀]
        exact mul_le_mul_of_nonneg_left (hC₀ x) (lorentzKernel_nonneg hε _)
      _ = C₀ := by
        rw [integral_const_mul, integral_sub_right_eq_self (lorentzKernel n ε) y,
          integral_lorentzKernel_eq_one hε, mul_one]
  · exact Filter.Eventually.of_forall fun y ↦ tendsto_integral_lorentzKernel_smul hgc hC₀ y

end DivFreeAndWeakStar

end Papers.arxiv_2405_13406
