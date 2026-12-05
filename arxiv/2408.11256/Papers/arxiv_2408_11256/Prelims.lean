module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.CoronaCauchyBeltrami.GlobalStoilow

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Preliminaries for Degree-Two Quasiregular Maps with Constant Complex Dilatation

Formalization of Section 2 (`\label{sec:prelims}`) of Broderius and Fletcher, *An analogue of
Green's functions for quasiregular maps* (`arXiv:2408.11256`), including coordinate formulas
and norm bounds for $H_{K,\theta,c}$ and quantitative escape/bounded-orbit bounds
(`\label{lem:bo}`, `\label{lem:esc}`), building on the Measurable Riemann Mapping Theorem
(`MeasurableRiemann`) and Stoïlow Decomposition (`GlobalStoilow`) in `PaperLib`, under
standard Lean axioms. (The full proper quasiregular Riemann–Hurwitz theorem `\label{thm:rh}`
is proved in `Papers.«arxiv-2408.11256».RiemannHurwitz`.)
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology MeasureTheory
open scoped ComplexConjugate

/-! ### 1. Core Definitions -/

/-- Affine stretch map $h_{K,\theta}(z) = \frac{K+1}{2} z + e^{2i\theta} \frac{K-1}{2} \overline{z}$
stretching by factor $K$ in the direction $e^{i\theta}$ (`\eqref{eq:hktc}`). -/
@[expose] noncomputable def stretchMap (K θ : ℝ) (z : ℂ) : ℂ :=
  (((K + 1) / 2 : ℝ) : ℂ) * z +
    Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ) * star z
lemma stretchMap_def (K θ : ℝ) : stretchMap K θ = fun z : ℂ ↦
    (((K + 1) / 2 : ℝ) : ℂ) * z +
      Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ) * star z := rfl
@[simp] lemma stretchMap_apply (K θ : ℝ) (z : ℂ) : stretchMap K θ z =
    (((K + 1) / 2 : ℝ) : ℂ) * z +
      Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ) * star z := rfl

/-- Quadratic polynomial $P_c(z) = z^2 + c$. -/
@[expose] def quadPoly (c z : ℂ) : ℂ := z ^ 2 + c
lemma quadPoly_def (c : ℂ) : quadPoly c = fun z : ℂ ↦ z ^ 2 + c := rfl
@[simp] lemma quadPoly_apply (c z : ℂ) : quadPoly c z = z ^ 2 + c := rfl

/-- Degree-two quasiregular mapping $H_{K,\theta,c}(z) = (P_c \circ h_{K,\theta})(z)$. -/
@[expose] noncomputable def qrQuad (K θ : ℝ) (c z : ℂ) : ℂ := quadPoly c (stretchMap K θ z)
lemma qrQuad_def (K θ : ℝ) (c : ℂ) :
    qrQuad K θ c = fun z : ℂ ↦ quadPoly c (stretchMap K θ z) := rfl
@[simp] lemma qrQuad_apply (K θ : ℝ) (c z : ℂ) :
    qrQuad K θ c z = quadPoly c (stretchMap K θ z) := rfl
lemma qrQuad_eq_comp (K θ : ℝ) (c : ℂ) : qrQuad K θ c = quadPoly c ∘ stretchMap K θ := rfl

/-- Escaping set $I(f) = \{z \in \mathbb{C} : f^n(z) \to \infty \text{ as } n \to \infty\}$. -/
@[expose] def escapingSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | Filter.Tendsto (fun n : ℕ ↦ f^[n] z) Filter.atTop (Bornology.cobounded ℂ)}
lemma escapingSet_def (f : ℂ → ℂ) : escapingSet f =
    {z : ℂ | Filter.Tendsto (fun n : ℕ ↦ f^[n] z) Filter.atTop (Bornology.cobounded ℂ)} := rfl
@[simp] lemma mem_escapingSet_iff {f : ℂ → ℂ} {z : ℂ} : z ∈ escapingSet f ↔
    Filter.Tendsto (fun n : ℕ ↦ f^[n] z) Filter.atTop (Bornology.cobounded ℂ) := Iff.rfl

/-- Bounded orbit set $BO(f) = \{z \in \mathbb{C} : \exists M > 0, \forall n \in \mathbb{N},
\|f^n(z)\| \le M\}$. -/
@[expose] def boundedOrbitSet (f : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | ∃ M > 0, ∀ n : ℕ, ‖f^[n] z‖ ≤ M}
lemma boundedOrbitSet_def (f : ℂ → ℂ) :
    boundedOrbitSet f = {z : ℂ | ∃ M > 0, ∀ n : ℕ, ‖f^[n] z‖ ≤ M} := rfl
@[simp] lemma mem_boundedOrbitSet_iff {f : ℂ → ℂ} {z : ℂ} :
    z ∈ boundedOrbitSet f ↔ ∃ M > 0, ∀ n : ℕ, ‖f^[n] z‖ ≤ M := Iff.rfl

/-- Quasiregular Mandelbrot set $\mathcal{M}_{K,\theta} = \{c \in \mathbb{C} :
0 \in BO(H_{K,\theta,c})\}$. -/
@[expose] def mandelbrotQR (K θ : ℝ) : Set ℂ :=
  {c : ℂ | (0 : ℂ) ∈ boundedOrbitSet (qrQuad K θ c)}
lemma mandelbrotQR_def (K θ : ℝ) :
    mandelbrotQR K θ = {c : ℂ | (0 : ℂ) ∈ boundedOrbitSet (qrQuad K θ c)} := rfl
@[simp] lemma mem_mandelbrotQR_iff {K θ : ℝ} {c : ℂ} :
    c ∈ mandelbrotQR K θ ↔ (0 : ℂ) ∈ boundedOrbitSet (qrQuad K θ c) := Iff.rfl

/-! ### 2. Rotation Conjugation, Coordinate Formulas, and Norm Bounds -/

/-- Counter-clockwise rotation $\rho_\theta(z) = e^{i\theta} z$ on $\mathbb{C}$. -/
@[expose] noncomputable def rot (θ : ℝ) (z : ℂ) : ℂ := Complex.exp (Complex.I * (θ : ℂ)) * z
lemma rot_def (θ : ℝ) : rot θ = fun z : ℂ ↦ Complex.exp (Complex.I * (θ : ℂ)) * z := rfl
@[simp] lemma rot_apply (θ : ℝ) (z : ℂ) : rot θ z = Complex.exp (Complex.I * (θ : ℂ)) * z := rfl
lemma rot_zero (z : ℂ) : rot 0 z = z := by simp
lemma rot_add (θ₁ θ₂ : ℝ) (z : ℂ) : rot (θ₁ + θ₂) z = rot θ₁ (rot θ₂ z) := by
  simp only [rot_apply, Complex.ofReal_add, mul_add, Complex.exp_add]; ring
lemma rot_neg_rot (θ : ℝ) (z : ℂ) : rot (-θ) (rot θ z) = z := by
  rw [← rot_add, neg_add_cancel, rot_zero]
lemma rot_rot_neg (θ : ℝ) (z : ℂ) : rot θ (rot (-θ) z) = z := by
  rw [← rot_add, add_neg_cancel, rot_zero]
lemma norm_rot (θ : ℝ) (z : ℂ) : ‖rot θ z‖ = ‖z‖ := by
  rw [rot_apply, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Zero-phase formula $h_{K,0}(z) = K\,\mathrm{Re}(z) + i\,\mathrm{Im}(z)$. -/
theorem stretchMap_zero_phase (K : ℝ) (z : ℂ) :
    stretchMap K 0 z = (K : ℂ) * (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
  apply Complex.ext <;> simp <;> ring
lemma stretchMap_zero_phase_re (K : ℝ) (z : ℂ) : (stretchMap K 0 z).re = K * z.re := by
  simp; ring
lemma stretchMap_zero_phase_im (K : ℝ) (z : ℂ) : (stretchMap K 0 z).im = z.im := by
  simp; ring

/-- Rotation conjugation $h_{K,\theta} = \rho_\theta \circ h_{K,0} \circ \rho_{-\theta}$. -/
theorem stretchMap_eq_rot_conj (K θ : ℝ) :
    stretchMap K θ = rot θ ∘ stretchMap K 0 ∘ rot (-θ) := by
  ext z
  have hstar : star (Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) * z) =
      Complex.exp (Complex.I * (θ : ℂ)) * star z := by
    rw [star_mul, Complex.star_def, ← Complex.exp_conj, mul_comm]; congr 2
    simp [Complex.conj_I, Complex.conj_ofReal]
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by rw [← Complex.exp_add]; ring_nf
  have hinv : Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-(Complex.I * (θ : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  simp only [Function.comp_apply, stretchMap_apply, rot_apply, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, hstar]
  rw [← hexp, Complex.ofReal_neg, mul_neg]
  linear_combination (((K + 1) / 2 : ℝ) : ℂ) * z * hinv.symm

lemma stretchMap_apply_eq_rot_conj (K θ : ℝ) (z : ℂ) :
    stretchMap K θ z = rot θ (stretchMap K 0 (rot (-θ) z)) :=
  congrFun (stretchMap_eq_rot_conj K θ) z

private lemma exp_I_mul_ofReal (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma exp_neg_I_mul_ofReal (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have h : -(Complex.I * (θ : ℂ)) = Complex.I * ((-θ : ℝ) : ℂ) := by push_cast; ring
  rw [h, exp_I_mul_ofReal, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]; ring

/-- Explicit real-part coordinate formula for $h_{K,\theta}(z)$ (`BF_greens.tex` lines 237–238). -/
theorem stretchMap_re (K θ : ℝ) (z : ℂ) : (stretchMap K θ z).re =
    z.re * (K * Real.cos θ ^ 2 + Real.sin θ ^ 2) + z.im * (K - 1) * Real.sin θ * Real.cos θ := by
  rw [stretchMap_apply_eq_rot_conj, rot_apply, exp_I_mul_ofReal, rot_apply, Complex.ofReal_neg,
    mul_neg, exp_neg_I_mul_ofReal]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    stretchMap_zero_phase_re, stretchMap_zero_phase_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]; ring

/-- Explicit imaginary-part coordinate formula for $h_{K,\theta}(z)$
(`BF_greens.tex` lines 237–238). -/
theorem stretchMap_im (K θ : ℝ) (z : ℂ) : (stretchMap K θ z).im =
    z.re * (K - 1) * Real.cos θ * Real.sin θ + z.im * (K * Real.sin θ ^ 2 + Real.cos θ ^ 2) := by
  rw [stretchMap_apply_eq_rot_conj, rot_apply, exp_I_mul_ofReal, rot_apply, Complex.ofReal_neg,
    mul_neg, exp_neg_I_mul_ofReal]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    stretchMap_zero_phase_re, stretchMap_zero_phase_im, mul_zero, mul_one, sub_zero, add_zero,
    zero_add]; ring

private lemma normSq_stretchMap_zero (K : ℝ) (w : ℂ) :
    Complex.normSq (stretchMap K 0 w) = K ^ 2 * w.re ^ 2 + w.im ^ 2 := by
  simp only [Complex.normSq_apply, stretchMap_zero_phase_re, stretchMap_zero_phase_im]; ring

/-- Sharp norm bounds $\|z\| \le \|h_{K,\theta}(z)\| \le K \|z\|$ for $K \ge 1$. -/
theorem norm_stretchMap_bounds {K : ℝ} (hK : 1 ≤ K) (θ : ℝ) (z : ℂ) :
    ‖z‖ ≤ ‖stretchMap K θ z‖ ∧ ‖stretchMap K θ z‖ ≤ K * ‖z‖ := by
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKsq : 1 ≤ K ^ 2 := by nlinarith
  set w := rot (-θ) z
  rw [stretchMap_apply_eq_rot_conj, norm_rot, ← norm_rot (-θ) z]
  have h1 : ‖w‖ ^ 2 ≤ ‖stretchMap K 0 w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_stretchMap_zero, Complex.normSq_apply]
    nlinarith [sq_nonneg w.re]
  have h2 : ‖stretchMap K 0 w‖ ^ 2 ≤ (K * ‖w‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_stretchMap_zero, Complex.normSq_apply]
    nlinarith [sq_nonneg w.im]
  exact ⟨(sq_le_sq₀ (norm_nonneg w) (norm_nonneg _)).mp h1,
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK0 (norm_nonneg w))).mp h2⟩

lemma norm_le_norm_stretchMap {K : ℝ} (hK : 1 ≤ K) (θ : ℝ) (z : ℂ) :
    ‖z‖ ≤ ‖stretchMap K θ z‖ := (norm_stretchMap_bounds hK θ z).1
lemma norm_stretchMap_le {K : ℝ} (hK : 1 ≤ K) (θ : ℝ) (z : ℂ) :
    ‖stretchMap K θ z‖ ≤ K * ‖z‖ := (norm_stretchMap_bounds hK θ z).2
lemma norm_stretchMap_half_zero_bounds (z : ℂ) :
    (1 / 2 : ℝ) * ‖z‖ ≤ ‖stretchMap (1 / 2) 0 z‖ ∧ ‖stretchMap (1 / 2) 0 z‖ ≤ ‖z‖ := by
  have h1 : ((1 / 2 : ℝ) * ‖z‖) ^ 2 ≤ ‖stretchMap (1 / 2) 0 z‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm, normSq_stretchMap_zero, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  have h2 : ‖stretchMap (1 / 2) 0 z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, normSq_stretchMap_zero, Complex.normSq_apply]
    nlinarith [sq_nonneg z.re]
  exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp h1,
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg z)).mp h2⟩

private lemma stretchMap_inv_zero {K : ℝ} (hK : K ≠ 0) (w : ℂ) :
    stretchMap K⁻¹ 0 (stretchMap K 0 w) = w := by
  apply Complex.ext <;> simp <;> field_simp [hK] <;> ring
/-- Left inverse property $h_{K^{-1},\theta}(h_{K,\theta}(z)) = z$ for $K \ne 0$. -/
theorem stretchMap_inv_stretchMap {K : ℝ} (hK : K ≠ 0) (θ : ℝ) (z : ℂ) :
    stretchMap K⁻¹ θ (stretchMap K θ z) = z := by
  rw [stretchMap_apply_eq_rot_conj K θ, stretchMap_apply_eq_rot_conj K⁻¹ θ, rot_neg_rot,
    stretchMap_inv_zero hK, rot_rot_neg]
/-- Right inverse property $h_{K,\theta}(h_{K^{-1},\theta}(z)) = z$ for $K \ne 0$. -/
theorem stretchMap_stretchMap_inv {K : ℝ} (hK : K ≠ 0) (θ : ℝ) (z : ℂ) :
    stretchMap K θ (stretchMap K⁻¹ θ z) = z := by
  simpa [inv_inv] using stretchMap_inv_stretchMap (inv_ne_zero hK) θ z

/-! ### 3. Regularity, Quasiconformality, Quasiregularity, and Complex Dilatation -/

private noncomputable def stretchCLM (K θ : ℝ) : ℂ →L[ℝ] ℂ :=
  (((K + 1) / 2 : ℝ) • ContinuousLinearMap.id ℝ ℂ) +
    (Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ)) •
      Complex.conjCLE.toContinuousLinearMap

private lemma stretchMap_eq_stretchCLM (K θ : ℝ) : stretchMap K θ = stretchCLM K θ :=
  funext fun z ↦ by simp [stretchCLM, stretchMap_apply, Complex.real_smul, mul_assoc]

theorem contDiff_stretchMap (K θ : ℝ) : ContDiff ℝ ⊤ (stretchMap K θ) := by
  rw [stretchMap_eq_stretchCLM]; exact (stretchCLM K θ).contDiff
theorem continuous_stretchMap (K θ : ℝ) : Continuous (stretchMap K θ) :=
  (contDiff_stretchMap K θ).continuous
theorem differentiable_stretchMap (K θ : ℝ) : Differentiable ℝ (stretchMap K θ) :=
  (contDiff_stretchMap K θ).differentiable (by simp)

/-- Global homeomorphism $h_{K,\theta} : \mathbb{C} \simeq_t \mathbb{C}$ for $K > 0$. -/
@[expose] noncomputable def stretchHomeomorph {K : ℝ} (hK : 0 < K) (θ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := stretchMap K θ
  invFun := stretchMap K⁻¹ θ
  left_inv := stretchMap_inv_stretchMap hK.ne' θ
  right_inv := stretchMap_stretchMap_inv hK.ne' θ
  continuous_toFun := continuous_stretchMap K θ
  continuous_invFun := continuous_stretchMap K⁻¹ θ
@[simp] lemma stretchHomeomorph_apply {K : ℝ} (hK : 0 < K) (θ : ℝ) (z : ℂ) :
    stretchHomeomorph hK θ z = stretchMap K θ z := rfl
@[simp] lemma stretchHomeomorph_symm_apply {K : ℝ} (hK : 0 < K) (θ : ℝ) (z : ℂ) :
    (stretchHomeomorph hK θ).symm z = stretchMap K⁻¹ θ z := rfl

private lemma fderiv_stretchCLM_apply (K θ : ℝ) (z w : ℂ) :
    fderiv ℝ (stretchMap K θ) z w = stretchCLM K θ w := by
  rw [stretchMap_eq_stretchCLM, (stretchCLM K θ).fderiv]

/-- Holomorphic planar Wirtinger derivative $\partial_z h_{K,\theta}(z) = \frac{K+1}{2}$. -/
@[simp] theorem planarWirtingerDeriv_stretchMap (K θ : ℝ) (z : ℂ) :
    Complex.planarWirtingerDeriv (stretchMap K θ) z = (((K + 1) / 2 : ℝ) : ℂ) := by
  rw [Complex.planarWirtingerDeriv_eq_fderiv, fderiv_stretchCLM_apply, fderiv_stretchCLM_apply]
  simp only [stretchCLM, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I,
    Complex.real_smul, mul_one]; ring_nf; simp [Complex.I_sq]; ring

/-- Antiholomorphic planar Wirtinger derivative
$\partial_{\bar z} h_{K,\theta}(z) = e^{2i\theta} \frac{K-1}{2}$. -/
@[simp] theorem planarWirtingerDerivBar_stretchMap (K θ : ℝ) (z : ℂ) :
    Complex.planarWirtingerDerivBar (stretchMap K θ) z =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ) := by
  rw [Complex.planarWirtingerDerivBar_eq_fderiv, fderiv_stretchCLM_apply, fderiv_stretchCLM_apply]
  simp only [stretchCLM, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I,
    Complex.real_smul, mul_one]; ring_nf; simp [Complex.I_sq]; ring

/-- Constant complex dilatation $\mu_{h_{K,\theta}}(z) = e^{2i\theta} \frac{K-1}{K+1}$ for
$K \ne -1$ (`BF_greens.tex` line 241). -/
theorem beltramiCoeff_stretchMap {K : ℝ} (hK : K ≠ -1) (θ : ℝ) (z : ℂ) :
    Complex.beltramiCoeff (stretchMap K θ) z =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / (K + 1) : ℝ) : ℂ) := by
  have hK1 : (K : ℂ) + 1 ≠ 0 := fun h ↦ hK (by exact_mod_cast eq_neg_of_add_eq_zero_left h)
  rw [Complex.beltramiCoeff_apply, planarWirtingerDeriv_stretchMap,
    planarWirtingerDerivBar_stretchMap]; push_cast; field_simp [hK1]

private lemma norm_exp_two_I_mul (θ : ℝ) : ‖Complex.exp (2 * Complex.I * (θ : ℂ))‖ = 1 := by
  rw [Complex.norm_exp, show (2 * Complex.I * (θ : ℂ)).re = 0 by simp, Real.exp_zero]

/-- Complex Jacobian $J_{h_{K,\theta}}(z) = K$. -/
@[simp] theorem complexJacobian_stretchMap (K θ : ℝ) (z : ℂ) :
    Complex.complexJacobian (stretchMap K θ) z = K := by
  rw [Complex.complexJacobian_apply, planarWirtingerDeriv_stretchMap,
    planarWirtingerDerivBar_stretchMap, norm_mul, norm_exp_two_I_mul, one_mul,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring

private lemma abs_sub_one_div_two_eq_beltramiEccentricity_max {K : ℝ} (hK : 0 < K) :
    |(K - 1) / 2| = Complex.beltramiEccentricity (max K K⁻¹) * |(K + 1) / 2| := by
  rw [Complex.beltramiEccentricity_def, abs_of_pos (by linarith : 0 < (K + 1) / 2)]
  rcases le_total 1 K with hge | hle
  · rw [max_eq_left ((inv_le_one_of_one_le₀ hge).trans hge), abs_of_nonneg (by linarith)]
    field_simp [show K + 1 ≠ 0 by linarith]
  · rw [max_eq_right (hle.trans ((one_le_inv₀ hK).mpr hle)), abs_of_nonpos (by linarith)]
    field_simp [hK.ne', show K + 1 ≠ 0 by linarith]; ring

private lemma isACLOn_of_contDiffTop {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    Complex.IsACLOn Set.univ f :=
  Complex.isACLOn_of_contDiffOn (hf.of_le le_top).contDiffOn

private lemma locallyIntegrableOn_fderiv_sq_of_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ ⊤ f) :
    LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ f z‖ ^ 2) Set.univ :=
  ((continuous_norm.comp ((hf.of_le le_top).continuous_fderiv one_ne_zero)).pow 2
    ).locallyIntegrable.locallyIntegrableOn _

/-- For every $K > 0$, `stretchMap K θ` is a $\max(K, K^{-1})$-quasiconformal homeomorphism of
$\mathbb{C}$ onto $\mathbb{C}$. -/
theorem isQuasiconformalHomeomorphOn_stretchMap_max {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    Complex.IsQuasiconformalHomeomorphOn (max K K⁻¹) (stretchMap K θ) Set.univ Set.univ := by
  have hmax : 1 ≤ max K K⁻¹ :=
    (le_total 1 K).elim le_max_of_le_left fun h ↦ le_max_of_le_right ((one_le_inv₀ hK).mpr h)
  let e : (Set.univ : Set ℂ) ≃ₜ (Set.univ : Set ℂ) :=
    (Homeomorph.Set.univ ℂ).trans ((stretchHomeomorph hK θ).trans (Homeomorph.Set.univ ℂ).symm)
  refine ⟨hmax, ⟨e, fun z ↦ by simp [e]⟩, isACLOn_of_contDiffTop (contDiff_stretchMap K θ),
    locallyIntegrableOn_fderiv_sq_of_contDiff (contDiff_stretchMap K θ),
    Eventually.of_forall fun z ↦ differentiable_stretchMap K θ z,
    Eventually.of_forall fun z ↦ by rw [complexJacobian_stretchMap]; exact hK,
    Eventually.of_forall fun z ↦ ?_⟩
  rw [planarWirtingerDerivBar_stretchMap, planarWirtingerDeriv_stretchMap, norm_mul,
    norm_exp_two_I_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_sub_one_div_two_eq_beltramiEccentricity_max hK]

/-- For every $K > 0$, `stretchHomeomorph hK θ` is a global quasiconformal homeomorphism. -/
theorem isQuasiconformalHomeomorph_stretchHomeomorph {K : ℝ} (hK : 0 < K) (θ : ℝ) :
    Complex.IsQuasiconformalHomeomorph (stretchHomeomorph hK θ) :=
  ⟨max K K⁻¹, isQuasiconformalHomeomorphOn_stretchMap_max hK θ⟩

theorem contDiff_qrQuad (K θ : ℝ) (c : ℂ) : ContDiff ℝ ⊤ (qrQuad K θ c) := by
  rw [qrQuad_def]; exact ((contDiff_stretchMap K θ).pow 2).add contDiff_const
theorem continuous_qrQuad (K θ : ℝ) (c : ℂ) : Continuous (qrQuad K θ c) :=
  (contDiff_qrQuad K θ c).continuous
private lemma hasDerivAt_quadPoly (c w : ℂ) : HasDerivAt (quadPoly c) (2 * w) w := by
  simpa [quadPoly_def] using (hasDerivAt_pow 2 w).add_const c

theorem planarWirtingerDeriv_qrQuad (K θ : ℝ) (c z : ℂ) :
    Complex.planarWirtingerDeriv (qrQuad K θ c) z =
      2 * stretchMap K θ z * (((K + 1) / 2 : ℝ) : ℂ) := by
  have h := hasDerivAt_quadPoly c (stretchMap K θ z)
  rw [qrQuad_eq_comp, Complex.planarWirtingerDeriv_comp_of_differentiableAt_left
    h.differentiableAt (differentiable_stretchMap K θ z), h.deriv, planarWirtingerDeriv_stretchMap]

theorem planarWirtingerDerivBar_qrQuad (K θ : ℝ) (c z : ℂ) :
    Complex.planarWirtingerDerivBar (qrQuad K θ c) z =
      2 * stretchMap K θ z *
        (Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / 2 : ℝ) : ℂ)) := by
  have h := hasDerivAt_quadPoly c (stretchMap K θ z)
  rw [qrQuad_eq_comp, Complex.planarWirtingerDerivBar_comp_of_differentiableAt_left
    h.differentiableAt (differentiable_stretchMap K θ z),
    h.deriv, planarWirtingerDerivBar_stretchMap]

/-- Constant complex dilatation $\mu_{H_{K,\theta,c}}(z) = e^{2i\theta} \frac{K-1}{K+1}$ away
from $z = 0$ for $K > 0$ (`\eqref{eq:hktc}` line 86). -/
theorem beltramiCoeff_qrQuad {K : ℝ} (hK : 0 < K) (θ : ℝ) (c z : ℂ) (hz : z ≠ 0) :
    Complex.beltramiCoeff (qrQuad K θ c) z =
      Complex.exp (2 * Complex.I * (θ : ℂ)) * (((K - 1) / (K + 1) : ℝ) : ℂ) := by
  have hh_ne : stretchMap K θ z ≠ 0 := fun h0 ↦ hz ((stretchHomeomorph hK θ).injective
    (by rw [stretchHomeomorph_apply, stretchHomeomorph_apply, h0]; simp))
  have hK1 : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : K + 1 ≠ 0)
  rw [Complex.beltramiCoeff_apply, planarWirtingerDeriv_qrQuad, planarWirtingerDerivBar_qrQuad]
  push_cast; field_simp [hh_ne, hK1]

/-- For $K \ge 1$, $H_{K,\theta,c}$ is $K$-quasiregular on $\mathbb{C}$. -/
theorem isKQuasiregularOn_qrQuad {K : ℝ} (hK : 1 ≤ K) (θ : ℝ) (c : ℂ) :
    Complex.IsKQuasiregularOn K (qrQuad K θ c) Set.univ := by
  refine ⟨hK, (continuous_qrQuad K θ c).continuousOn,
    isACLOn_of_contDiffTop (contDiff_qrQuad K θ c),
    locallyIntegrableOn_fderiv_sq_of_contDiff (contDiff_qrQuad K θ c),
    Eventually.of_forall fun z ↦ (contDiff_qrQuad K θ c).differentiable (by simp) z,
    Eventually.of_forall fun z ↦ ?_, Eventually.of_forall fun z ↦ ?_⟩
  · rw [Complex.complexJacobian_apply, planarWirtingerDeriv_qrQuad, planarWirtingerDerivBar_qrQuad]
    simp only [norm_mul, norm_exp_two_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hid : (‖(2 : ℂ)‖ * ‖stretchMap K θ z‖ * |(K + 1) / 2|) ^ 2 -
        (‖(2 : ℂ)‖ * ‖stretchMap K θ z‖ * |(K - 1) / 2|) ^ 2 =
          (‖(2 : ℂ)‖ * ‖stretchMap K θ z‖) ^ 2 * K := by simp only [mul_pow, sq_abs]; ring
    rw [hid]; exact mul_nonneg (sq_nonneg _) (zero_le_one.trans hK)
  · rw [planarWirtingerDerivBar_qrQuad, planarWirtingerDeriv_qrQuad,
      Complex.beltramiEccentricity_def]
    simp only [norm_mul, norm_exp_two_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ (K - 1) / 2),
      abs_of_pos (by linarith : 0 < (K + 1) / 2)]
    exact le_of_eq (by field_simp [show K + 1 ≠ 0 by linarith])

/-! ### 4. Real Homogeneity and Parameter Symmetry $K \leftrightarrow K^{-1}$ -/

/-- Real homogeneity $h_{K,\theta}(r z) = r h_{K,\theta}(z)$ (`\eqref{eq:hlin}`). -/
theorem stretchMap_smul_real (K θ r : ℝ) (z : ℂ) :
    stretchMap K θ (r • z) = r • stretchMap K θ z := by
  simp only [stretchMap_apply, Complex.real_smul, star_mul, Complex.star_def, Complex.conj_ofReal]
  ring
/-- Quadratic real homogeneity $H_{K,\theta,0}(r z) = r^2 H_{K,\theta,0}(z)$ (`\eqref{eq:hlin}`). -/
theorem qrQuad_zero_smul_real (K θ r : ℝ) (z : ℂ) :
    qrQuad K θ 0 (r • z) = (r ^ 2) • qrQuad K θ 0 z := by
  rw [qrQuad_apply, quadPoly_apply, add_zero, stretchMap_smul_real, qrQuad_apply, quadPoly_apply,
    add_zero, Complex.real_smul, Complex.real_smul, Complex.ofReal_pow]; ring
/-- Iterate homogeneity $H_{K,\theta,0}^n(r z) = r^{2^n} H_{K,\theta,0}^n(z)$. -/
theorem qrQuad_zero_iterate_smul_real (K θ r : ℝ) (z : ℂ) (n : ℕ) :
    (qrQuad K θ 0)^[n] (r • z) = (r ^ (2 ^ n)) • (qrQuad K θ 0)^[n] z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, qrQuad_zero_smul_real, Function.iterate_succ_apply',
      ← pow_mul, ← pow_succ]

/-- Dual-angle relation $h_{K^{-1}, \theta + \pi / 2}(z) = K^{-1} h_{K,\theta}(z)$ for
$K \ne 0$ (`BF_greens.tex` line 250). -/
theorem stretchMap_inv_add_pi_div_two {K : ℝ} (hK : K ≠ 0) (θ : ℝ) (z : ℂ) :
    stretchMap K⁻¹ (θ + Real.pi / 2) z = ((K⁻¹ : ℝ) : ℂ) * stretchMap K θ z := by
  have hexp : Complex.exp (2 * Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ)) =
      -Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    have harg : 2 * Complex.I * ((θ + Real.pi / 2 : ℝ) : ℂ) =
        2 * Complex.I * (θ : ℂ) + (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  simp only [stretchMap_apply, hexp]; push_cast; field_simp [hK]; ring

/-- Parameter symmetry $K \leftrightarrow K^{-1}$ (`BF_greens.tex` line 250): $H_{K,\theta,c}$ is
linearly conjugate via $z \mapsto K^2 z$ to $H_{K^{-1}, \theta + \pi / 2, K^2 c}$. -/
theorem qrQuad_inv_conj {K : ℝ} (hK : K ≠ 0) (θ : ℝ) (c z : ℂ) :
    ((K ^ 2 : ℝ) : ℂ) * qrQuad K θ c z =
      qrQuad K⁻¹ (θ + Real.pi / 2) (((K ^ 2 : ℝ) : ℂ) * c) (((K ^ 2 : ℝ) : ℂ) * z) := by
  have hsmul : stretchMap K⁻¹ (θ + Real.pi / 2) (((K ^ 2 : ℝ) : ℂ) * z) =
      ((K ^ 2 : ℝ) : ℂ) * stretchMap K⁻¹ (θ + Real.pi / 2) z :=
    stretchMap_smul_real K⁻¹ (θ + Real.pi / 2) (K ^ 2) z
  rw [qrQuad_apply, quadPoly_apply, qrQuad_apply, quadPoly_apply, hsmul,
    stretchMap_inv_add_pi_div_two hK]; push_cast; field_simp [hK]

/-- Explicit conjugacy between $H_{1/2, 0, c}$ and $H_{2, \pi/2, c/4}$ via $z \mapsto z / 4$
(`BF_greens.tex` line 827). -/
theorem qrQuad_half_zero_conj (c z : ℂ) :
    qrQuad (1 / 2) 0 c z / 4 = qrQuad 2 (Real.pi / 2) (c / 4) (z / 4) := by
  have h := qrQuad_inv_conj (K := (1 / 2 : ℝ)) (by norm_num) 0 c z
  have h2 : ((1 / 2 : ℝ)⁻¹) = (2 : ℝ) := by norm_num
  have hk : (((1 / 2 : ℝ) ^ 2 : ℝ) : ℂ) = (4 : ℂ)⁻¹ := by push_cast; norm_num
  rw [h2, zero_add, hk] at h
  simpa only [div_eq_inv_mul, mul_comm _ (4 : ℂ)⁻¹] using h

/-! ### 5. Quantitative Orbit Bounds (Lemmas 2.3 and 2.4) and Dynamical Partition -/

lemma norm_qrQuad_zero_le_half_norm {K : ℝ} (hK : 1 < K) (θ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ((2 * K ^ 2)⁻¹)) : ‖qrQuad K θ 0 z‖ ≤ ‖z‖ / 2 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h1 : ‖qrQuad K θ 0 z‖ ≤ (K * ‖z‖) ^ 2 := by
    simpa [qrQuad_apply, quadPoly_apply] using
      pow_le_pow_left₀ (norm_nonneg _) (norm_stretchMap_le hK.le θ z) 2
  have hmul : K ^ 2 * ‖z‖ ≤ 1 / 2 := by
    have hlt := mul_lt_mul_of_pos_left hz (by positivity : 0 < 2 * K ^ 2)
    rw [mul_inv_cancel₀ (by positivity)] at hlt; linarith
  have hsq : (K * ‖z‖) ^ 2 = (K ^ 2 * ‖z‖) * ‖z‖ := by ring
  nlinarith [norm_nonneg z]

theorem norm_iterate_qrQuad_zero_le {K : ℝ} (hK : 1 < K) (θ : ℝ) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) ((2 * K ^ 2)⁻¹)) (n : ℕ) :
    ‖(qrQuad K θ 0)^[n] z‖ ≤ ‖z‖ / 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : (qrQuad K θ 0)^[n] z ∈ Metric.ball (0 : ℂ) ((2 * K ^ 2)⁻¹) := by
      rw [Metric.mem_ball, dist_zero_right] at hz ⊢
      exact (ih.trans (div_le_self (norm_nonneg z) (one_le_pow₀ (by norm_num)))).trans_lt hz
    rw [Function.iterate_succ_apply']
    calc ‖qrQuad K θ 0 ((qrQuad K θ 0)^[n] z)‖ ≤ ‖(qrQuad K θ 0)^[n] z‖ / 2 :=
          norm_qrQuad_zero_le_half_norm hK θ hmem
      _ ≤ (‖z‖ / 2 ^ n) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
      _ = ‖z‖ / 2 ^ (n + 1) := by rw [div_div, ← pow_succ]

/-- **Lemma 2.3** (`\label{lem:bo}`): For $K > 1$, $\{z \in \mathbb{C} : |z| < (2 K^2)^{-1}\}
\subseteq BO(H_{K,\theta,0})$. -/
theorem ball_subset_boundedOrbitSet_zero {K : ℝ} (hK : 1 < K) (θ : ℝ) :
    Metric.ball (0 : ℂ) ((2 * K ^ 2)⁻¹) ⊆ boundedOrbitSet (qrQuad K θ 0) := by
  intro z hz; have hz' := hz; rw [Metric.mem_ball, dist_zero_right] at hz'
  exact ⟨(2 * K ^ 2)⁻¹, by positivity, fun n ↦ ((norm_iterate_qrQuad_zero_le hK θ hz n).trans
    (div_le_self (norm_nonneg z) (one_le_pow₀ (by norm_num)))).trans hz'.le⟩

/-- **Lemma 2.4** (`\label{lem:esc}`): For $K > 1$ and $|z| \ge \max\{|c|, 2\}$,
$\frac{1}{2} \le \frac{|H_{K,\theta,c}(z)|}{|z|^2} \le K^2 + 1$. -/
theorem growth_near_infty {K : ℝ} (hK : 1 < K) (θ : ℝ) (c z : ℂ) (hz : max ‖c‖ 2 ≤ ‖z‖) :
    (1 / 2 : ℝ) ≤ ‖qrQuad K θ c z‖ / ‖z‖ ^ 2 ∧ ‖qrQuad K θ c z‖ / ‖z‖ ^ 2 ≤ K ^ 2 + 1 := by
  have hc : ‖c‖ ≤ ‖z‖ := (le_max_left _ _).trans hz
  have h2 : 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (by linarith)
  have hz_le_sq : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
  have hrev : ‖(stretchMap K θ z) ^ 2‖ - ‖c‖ ≤ ‖qrQuad K θ c z‖ := by
    have hsub := norm_sub_norm_le ((stretchMap K θ z) ^ 2) (-c)
    rw [sub_neg_eq_add, norm_neg] at hsub
    simpa only [qrQuad_apply, quadPoly_apply] using hsub
  have htri : ‖qrQuad K θ c z‖ ≤ ‖(stretchMap K θ z) ^ 2‖ + ‖c‖ :=
    norm_add_le ((stretchMap K θ z) ^ 2) c
  have hs_lo : ‖z‖ ^ 2 ≤ ‖(stretchMap K θ z) ^ 2‖ := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg z) (norm_le_norm_stretchMap hK.le θ z) 2
  have hs_hi : ‖(stretchMap K θ z) ^ 2‖ ≤ (K * ‖z‖) ^ 2 := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_stretchMap_le hK.le θ z) 2
  exact ⟨(le_div_iff₀ hz_sq_pos).mpr (by nlinarith), (div_le_iff₀ hz_sq_pos).mpr (by nlinarith)⟩

private noncomputable def escapeRadius (c : ℂ) : ℝ := max (max ‖c‖ 2) 4
private lemma norm_qrQuad_ge_two_mul {K : ℝ} (hK : 1 < K) (θ : ℝ) (c z : ℂ)
    (hz : escapeRadius c ≤ ‖z‖) : 2 * ‖z‖ ≤ ‖qrQuad K θ c z‖ := by
  have h4 : 4 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hlow := (le_div_iff₀ (sq_pos_of_pos (by linarith))).mp
    (growth_near_infty hK θ c z ((le_max_left _ _).trans hz)).1
  nlinarith
theorem norm_iterate_qrQuad_ge {K : ℝ} (hK : 1 < K) (θ : ℝ) (c z : ℂ)
    (hz : max (max ‖c‖ 2) 4 ≤ ‖z‖) (n : ℕ) : (2 : ℝ) ^ n * ‖z‖ ≤ ‖(qrQuad K θ c)^[n] z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hmem : escapeRadius c ≤ ‖(qrQuad K θ c)^[n] z‖ :=
      hz.trans ((le_mul_of_one_le_left (norm_nonneg z) (one_le_pow₀ (by norm_num))).trans ih)
    rw [Function.iterate_succ_apply']
    calc (2 : ℝ) ^ (n + 1) * ‖z‖ = 2 * ((2 : ℝ) ^ n * ‖z‖) := by ring
      _ ≤ 2 * ‖(qrQuad K θ c)^[n] z‖ := by linarith
      _ ≤ ‖qrQuad K θ c ((qrQuad K θ c)^[n] z)‖ := norm_qrQuad_ge_two_mul hK θ c _ hmem

/-- Exterior escape neighborhood (`[FG10, Theorem 4.3]`, `BF_greens.tex` line 257). -/
theorem exterior_subset_escapingSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    {z : ℂ | max (max ‖c‖ 2) 4 ≤ ‖z‖} ⊆ escapingSet (qrQuad K θ c) := by
  intro z hz; rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded]
  have h4 : 4 ≤ ‖z‖ := (le_max_right _ _).trans hz
  exact tendsto_atTop_mono (fun n ↦ norm_iterate_qrQuad_ge hK θ c z hz n)
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_mul_const
      (by linarith : 0 < ‖z‖))

private lemma mem_escapingSet_iff_iterate_gt_escapeRadius {K : ℝ} (hK : 1 < K) (θ : ℝ) (c z : ℂ) :
    z ∈ escapingSet (qrQuad K θ c) ↔ ∃ n : ℕ, escapeRadius c < ‖(qrQuad K θ c)^[n] z‖ := by
  refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded] at hz
    obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hz (escapeRadius c + 1))
    exact ⟨n, by linarith [hn n le_rfl]⟩
  · have hw := exterior_subset_escapingSet_qrQuad hK θ c hn.le
    rw [mem_escapingSet_iff] at hw ⊢
    rw [← tendsto_add_atTop_iff_nat n]
    simpa only [Function.iterate_add_apply] using hw

/-- The escaping set $I(H_{K,\theta,c})$ is open for $K > 1$ (`[FG10, Theorem 4.3]`). -/
theorem isOpen_escapingSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    IsOpen (escapingSet (qrQuad K θ c)) := by
  have heq : escapingSet (qrQuad K θ c) =
      ⋃ n : ℕ, ((qrQuad K θ c)^[n]) ⁻¹' {w : ℂ | escapeRadius c < ‖w‖} := by
    ext z; simp [mem_escapingSet_iff_iterate_gt_escapeRadius hK θ c z]
  rw [heq]; exact isOpen_iUnion fun n ↦
    (isOpen_lt continuous_const continuous_norm).preimage ((continuous_qrQuad K θ c).iterate n)

/-- $BO(H_{K,\theta,c}) = I(H_{K,\theta,c})^c$ (`BF_greens.tex` line 257). -/
theorem boundedOrbitSet_qrQuad_eq_compl {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    boundedOrbitSet (qrQuad K θ c) = (escapingSet (qrQuad K θ c))ᶜ := by
  ext z; rw [mem_compl_iff, mem_escapingSet_iff_iterate_gt_escapeRadius hK θ c z, not_exists]
  simp only [not_lt]
  refine ⟨fun ⟨M, _, hM⟩ n ↦ ?_, fun hall ↦
    ⟨escapeRadius c, by have : 4 ≤ escapeRadius c := le_max_right _ _; linarith, hall⟩⟩
  by_contra hlt; push Not at hlt
  have hex := exterior_subset_escapingSet_qrQuad hK θ c hlt.le
  rw [mem_escapingSet_iff, ← tendsto_norm_atTop_iff_cobounded] at hex
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hex (M + 1))
  have h1 := hm m le_rfl; have h2 := hM (m + n); rw [Function.iterate_add_apply] at h2; linarith

/-- The bounded orbit set $BO(H_{K,\theta,c})$ is compact for $K > 1$. -/
theorem isCompact_boundedOrbitSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    IsCompact (boundedOrbitSet (qrQuad K θ c)) := by
  have hclosed : IsClosed (boundedOrbitSet (qrQuad K θ c)) := by
    rw [boundedOrbitSet_qrQuad_eq_compl hK θ c]
    exact isClosed_compl_iff.mpr (isOpen_escapingSet_qrQuad hK θ c)
  have hsub : boundedOrbitSet (qrQuad K θ c) ⊆ Metric.closedBall (0 : ℂ) (escapeRadius c) := by
    intro z hz; rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, mem_compl_iff,
      mem_escapingSet_iff_iterate_gt_escapeRadius hK θ c z, not_exists] at hz
    simpa [Metric.mem_closedBall, dist_zero_right] using not_lt.mp (hz 0)
  exact (isCompact_closedBall (0 : ℂ) (escapeRadius c)).of_isClosed_subset hclosed hsub

private lemma surjective_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    Function.Surjective (qrQuad K θ c) := by
  intro w; obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (w - c)
  refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).symm u, ?_⟩
  rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
    stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', sq, ← hu, sub_add_cancel]

private lemma isOpenMap_sq : IsOpenMap (fun z : ℂ ↦ z ^ 2) := by
  rw [isOpenMap_iff_nhds_le]; intro z
  by_cases hz : z = 0
  · subst hz; rw [zero_pow (by norm_num)]; intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (show (fun z : ℂ ↦ z ^ 2) ⁻¹' U ∈ 𝓝 0 from hU)
    refine Metric.mem_nhds_iff.mpr ⟨ε ^ 2, sq_pos_of_pos hε, fun w hw ↦ ?_⟩
    obtain ⟨u, hu⟩ := IsAlgClosed.isSquare w
    rw [hu, ← sq, Metric.mem_ball, dist_zero_right, norm_pow] at hw
    have hu' : ‖u‖ < ε := lt_of_pow_lt_pow_left₀ 2 hε.le hw
    rw [hu, ← sq]; exact hball (by simpa [Metric.mem_ball, dist_zero_right] using hu')
  · have hderiv : HasStrictDerivAt (fun w : ℂ ↦ w ^ 2) (2 * z) z := by
      simpa using hasStrictDerivAt_pow 2 z
    exact (hderiv.map_nhds_eq (mul_ne_zero (by norm_num) hz)).ge

private lemma isOpenMap_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) : IsOpenMap (qrQuad K θ c) :=
  ((Homeomorph.addRight c).isOpenMap.comp isOpenMap_sq).comp
    (stretchHomeomorph (zero_lt_one.trans hK) θ).isOpenMap

/-- Backward invariance $H_{K,\theta,c}^{-1}(I(H_{K,\theta,c})) = I(H_{K,\theta,c})$. -/
theorem preimage_escapingSet_qrQuad {K : ℝ} (_ : 1 < K) (θ : ℝ) (c : ℂ) :
    qrQuad K θ c ⁻¹' escapingSet (qrQuad K θ c) = escapingSet (qrQuad K θ c) := by
  ext z; simp only [mem_preimage, mem_escapingSet_iff]
  rw [← tendsto_add_atTop_iff_nat 1 (f := fun n ↦ (qrQuad K θ c)^[n] z)]
  simp only [Function.iterate_succ_apply]
/-- Forward invariance $H_{K,\theta,c}(I(H_{K,\theta,c})) = I(H_{K,\theta,c})$. -/
theorem image_escapingSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    qrQuad K θ c '' escapingSet (qrQuad K θ c) = escapingSet (qrQuad K θ c) := by
  nth_rw 1 [← preimage_escapingSet_qrQuad hK θ c]
  exact Set.image_preimage_eq _ (surjective_qrQuad hK θ c)
/-- Backward invariance $H_{K,\theta,c}^{-1}(BO(H_{K,\theta,c})) = BO(H_{K,\theta,c})$. -/
theorem preimage_boundedOrbitSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    qrQuad K θ c ⁻¹' boundedOrbitSet (qrQuad K θ c) = boundedOrbitSet (qrQuad K θ c) := by
  rw [boundedOrbitSet_qrQuad_eq_compl hK θ c, preimage_compl, preimage_escapingSet_qrQuad hK θ c]

private lemma preimage_closure_escapingSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    qrQuad K θ c ⁻¹' closure (escapingSet (qrQuad K θ c)) =
      closure (escapingSet (qrQuad K θ c)) := by
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [mem_preimage, mem_closure_iff] at hz; rw [mem_closure_iff]; intro U hU hzU
    obtain ⟨_, ⟨x, hxU, rfl⟩, hxs⟩ :=
      hz (qrQuad K θ c '' U) (isOpenMap_qrQuad hK θ c U hU) ⟨z, hzU, rfl⟩
    change x ∈ qrQuad K θ c ⁻¹' escapingSet (qrQuad K θ c) at hxs
    rw [preimage_escapingSet_qrQuad hK θ c] at hxs; exact ⟨x, hxU, hxs⟩
  · have hsub := image_closure_subset_closure_image
      (s := escapingSet (qrQuad K θ c)) (continuous_qrQuad K θ c)
    rw [image_escapingSet_qrQuad hK θ c] at hsub; exact hsub ⟨z, hz, rfl⟩
/-- Backward invariance $H_{K,\theta,c}^{-1}(\partial I(H_{K,\theta,c})) =
\partial I(H_{K,\theta,c})$. -/
theorem preimage_frontier_escapingSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    qrQuad K θ c ⁻¹' frontier (escapingSet (qrQuad K θ c)) =
      frontier (escapingSet (qrQuad K θ c)) := by
  change qrQuad K θ c ⁻¹' (closure (escapingSet (qrQuad K θ c)) \
    interior (escapingSet (qrQuad K θ c))) =
      closure (escapingSet (qrQuad K θ c)) \ interior (escapingSet (qrQuad K θ c))
  rw [(isOpen_escapingSet_qrQuad hK θ c).interior_eq, preimage_sdiff,
    preimage_closure_escapingSet_qrQuad hK θ c, preimage_escapingSet_qrQuad hK θ c]
/-- Forward invariance $H_{K,\theta,c}(\partial I(H_{K,\theta,c})) =
\partial I(H_{K,\theta,c})$. -/
theorem image_frontier_escapingSet_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    qrQuad K θ c '' frontier (escapingSet (qrQuad K θ c)) =
      frontier (escapingSet (qrQuad K θ c)) := by
  nth_rw 1 [← preimage_frontier_escapingSet_qrQuad hK θ c]
  exact Set.image_preimage_eq _ (surjective_qrQuad hK θ c)

end Papers.arxiv_2408_11256
