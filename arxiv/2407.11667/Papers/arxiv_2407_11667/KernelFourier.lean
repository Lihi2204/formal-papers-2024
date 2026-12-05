module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: O. Khorunzhiy, "Limit theorems for walks
   and triangles on Erdős-Rényi random graphs with large interaction radius", arXiv:2407.11667,
   https://arxiv.org/abs/2407.11667. Original paper copyright (c) 2026 O. Khorunzhiy, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2407_11667.Defs

import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.HausdorffYoung
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Edge-Kernel Fourier Transforms and Parseval Convolution Identities

This module develops the cosine/exponential Fourier transform of the weighted edge kernel and
proves the Parseval convolution identities for triangles, five-edge double triangles, and
quadrangles under standard Lean axioms (`arXiv:2407.11667`).

## Main declarations

- `Papers.«arxiv-2407.11667».edgeKernelFourier`,
  `Papers.«arxiv-2407.11667».triangleSpatialIntegral`,
  `Papers.«arxiv-2407.11667».triangleFourierIntegral`,
  `Papers.«arxiv-2407.11667».triangleFourierIntegral_eq_spatial`,
  `Papers.«arxiv-2407.11667».triangleFourierIntegral_one_lt_two`,
  `Papers.«arxiv-2407.11667».doubleTriangleSpatialIntegral`,
  `Papers.«arxiv-2407.11667».doubleTriangleSpatialIntegral_eq_tripleIntegral`,
  `Papers.«arxiv-2407.11667».doubleTriangleSpatialIntegral_eq_fourier`,
  `Papers.«arxiv-2407.11667».quadrangleSpatialIntegral`,
  `Papers.«arxiv-2407.11667».quadrangleFourierIntegral`,
  `Papers.«arxiv-2407.11667».quadrangleFourierIntegral_eq_spatial`.

## Source correspondence

`LTWT-06-26.tex`:
- Section 2, `(2.24), (2.25)`: `edgeKernelFourier`, `triangleFourierIntegral`,
  `doubleTriangleSpatialIntegral`.
- Section 5, `(5.14)`: `triangleSpatialIntegral`, `triangleFourierIntegral_eq_spatial`.
- Section 6, `(6.26)`: `quadrangleSpatialIntegral`, `quadrangleFourierIntegral`,
  `quadrangleFourierIntegral_eq_spatial`.
-/

@[expose] public section

namespace Papers.arxiv_2407_11667

open MeasureTheory Filter Topology Set Function
open scoped ENNReal NNReal FourierTransform Convolution BigOperators InnerProductSpace

/-! ### 2. Fourier transform of the edge kernel and Parseval convolution identities -/

/-- The cosine Fourier transform `h̃_m^{(α)}(p) = ∫ x, edgeKernel α ψ m x * cos (p * x)`. -/
noncomputable def edgeKernelFourier (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (p : ℝ) : ℝ :=
  ∫ x : ℝ, edgeKernel α ψ m x * Real.cos (p * x)

/-- Definitional unfolding of `edgeKernelFourier`. -/
theorem edgeKernelFourier_def (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (p : ℝ) :
    edgeKernelFourier α ψ m p = ∫ x : ℝ, edgeKernel α ψ m x * Real.cos (p * x) := rfl

/-- `edgeKernelFourier α ψ m` is an even function of frequency `p`. -/
theorem edgeKernelFourier_even (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) :
    Function.Even (edgeKernelFourier α ψ m) := fun p ↦ by
  simp [edgeKernelFourier_def, neg_mul, Real.cos_neg]

/-- At `p = 0`, `edgeKernelFourier α ψ m 0` equals `∫ x, edgeKernel α ψ m x`. -/
@[simp]
theorem edgeKernelFourier_zero (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) :
    edgeKernelFourier α ψ m 0 = ∫ x : ℝ, edgeKernel α ψ m x := by simp [edgeKernelFourier_def]

/-- At `α = 0`, `edgeKernelFourier 0 ψ m` is independent of `m`. -/
@[simp]
theorem edgeKernelFourier_zero_left (ψ : ℝ → ℝ) (m : ℕ) (p : ℝ) :
    edgeKernelFourier 0 ψ m p = edgeKernelFourier 0 ψ 0 p := by simp [edgeKernelFourier_def]

/-- Complex exponential representation of `edgeKernelFourier`: for an even profile `ψ` and
integrable `edgeKernel α ψ m`, `∫ x, h_m^{(α)}(x) e^{-i p x} = edgeKernelFourier α ψ m p`. -/
theorem integral_edgeKernel_cexp_eq (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (m : ℕ)
    (hint : Integrable (edgeKernel α ψ m)) (p : ℝ) :
    (∫ x : ℝ, (edgeKernel α ψ m x : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ))) =
      (edgeKernelFourier α ψ m p : ℂ) := by
  have hcos_int : Integrable (fun x : ℝ ↦ edgeKernel α ψ m x * Real.cos (p * x)) :=
    hint.mono (hint.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hsin_int : Integrable (fun x : ℝ ↦ edgeKernel α ψ m x * Real.sin (p * x)) :=
    hint.mono (hint.aestronglyMeasurable.mul (by fun_prop)) (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have hsin_zero : ∫ x : ℝ, edgeKernel α ψ m x * Real.sin (p * x) = 0 := by
    have hneg := integral_neg_eq_self (fun x : ℝ ↦ edgeKernel α ψ m x * Real.sin (p * x)) volume
    have hodd : ∀ x : ℝ, edgeKernel α ψ m (-x) * Real.sin (p * -x) =
        -(edgeKernel α ψ m x * Real.sin (p * x)) := fun x ↦ by
      rw [edgeKernel_neg hψ, mul_neg, Real.sin_neg, mul_neg]
    simp_rw [hodd, integral_neg] at hneg; linarith
  have hexp : ∀ x : ℝ, (edgeKernel α ψ m x : ℂ) * Complex.exp (-Complex.I * (p : ℂ) * (x : ℂ)) =
      ((edgeKernel α ψ m x * Real.cos (p * x) : ℝ) : ℂ) -
        Complex.I * ((edgeKernel α ψ m x * Real.sin (p * x) : ℝ) : ℂ) := fun x ↦ by
    rw [show -Complex.I * (p : ℂ) * (x : ℂ) = ((-(p * x) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  simp_rw [hexp]
  calc (∫ x : ℝ, ((edgeKernel α ψ m x * Real.cos (p * x) : ℝ) : ℂ) -
          Complex.I * ((edgeKernel α ψ m x * Real.sin (p * x) : ℝ) : ℂ))
      = (∫ x : ℝ, ((edgeKernel α ψ m x * Real.cos (p * x) : ℝ) : ℂ)) -
          ∫ x : ℝ, Complex.I * ((edgeKernel α ψ m x * Real.sin (p * x) : ℝ) : ℂ) :=
        integral_sub hcos_int.ofReal (hsin_int.ofReal.const_mul Complex.I)
    _ = (edgeKernelFourier α ψ m p : ℂ) := by
        rw [integral_const_mul, integral_complex_ofReal, integral_complex_ofReal, hsin_zero]
        simp [edgeKernelFourier_def]

/-- Bridge between `edgeKernelFourier` and Mathlib's complex Fourier transform `𝓕`: for even `ψ`
and integrable `edgeKernel α ψ m`, `𝓕 (edgeKernel α ψ m) ξ = edgeKernelFourier α ψ m (2 * π * ξ)`.
-/
theorem fourier_edgeKernel_eq (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (m : ℕ)
    (hint : Integrable (edgeKernel α ψ m)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (edgeKernel α ψ m x : ℂ)) ξ =
      (edgeKernelFourier α ψ m (2 * Real.pi * ξ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← integral_edgeKernel_cexp_eq α hψ m hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp; rw [mul_comm]; congr 2; push_cast; ring

/-- Real-part bridge `edgeKernelFourier α ψ m (2 * π * ξ) = (𝓕 (edgeKernel α ψ m) ξ).re`. -/
theorem edgeKernelFourier_two_pi_mul_eq_re_fourier (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ)
    (m : ℕ) (hint : Integrable (edgeKernel α ψ m)) (ξ : ℝ) :
    edgeKernelFourier α ψ m (2 * Real.pi * ξ) =
      (𝓕 (fun x : ℝ ↦ (edgeKernel α ψ m x : ℂ)) ξ).re := by
  rw [fourier_edgeKernel_eq α hψ m hint ξ, Complex.ofReal_re]

/-- Uniform bound `|edgeKernelFourier α ψ m p| ≤ ∫ x, |edgeKernel α ψ m x|`. -/
theorem abs_edgeKernelFourier_le (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ)
    (hint : Integrable (edgeKernel α ψ m)) (p : ℝ) :
    |edgeKernelFourier α ψ m p| ≤ ∫ x : ℝ, |edgeKernel α ψ m x| := by
  rw [edgeKernelFourier_def]
  calc |∫ x : ℝ, edgeKernel α ψ m x * Real.cos (p * x)|
      ≤ ∫ x : ℝ, |edgeKernel α ψ m x * Real.cos (p * x)| := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun x ↦ edgeKernel α ψ m x * Real.cos (p * x))
    _ ≤ ∫ x : ℝ, |edgeKernel α ψ m x| :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hint.norm
          (Eventually.of_forall fun x ↦ by
            change |edgeKernel α ψ m x * Real.cos (p * x)| ≤ |edgeKernel α ψ m x|
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))

/-- Continuity of `edgeKernelFourier α ψ m` when `edgeKernel α ψ m` is integrable. -/
@[fun_prop]
theorem continuous_edgeKernelFourier {α : ℝ} {ψ : ℝ → ℝ} (hψ : Function.Even ψ) {m : ℕ}
    (hint : Integrable (edgeKernel α ψ m)) : Continuous (edgeKernelFourier α ψ m) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hEq : edgeKernelFourier α ψ m =
      fun p : ℝ ↦ (𝓕 (fun x : ℝ ↦ (edgeKernel α ψ m x : ℂ)) (p / (2 * Real.pi))).re := by
    ext p; rw [← edgeKernelFourier_two_pi_mul_eq_re_fourier α hψ m hint, mul_div_cancel₀ p hpi]
  rw [hEq]
  exact Complex.continuous_re.comp ((VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hint.ofReal).comp
    (continuous_id.div_const _))

private lemma memLp_comp_inv_mul {f : ℝ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p volume)
    {c : ℝ} (hc : c ≠ 0) : MemLp (fun x : ℝ ↦ f (c⁻¹ * x)) p volume := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ c⁻¹ * x) volume (ENNReal.ofReal |c| • volume) := by
    refine ⟨measurable_const_mul c⁻¹, ?_⟩
    change Measure.map (fun x : ℝ ↦ c⁻¹ • x) volume = _
    rw [Measure.map_addHaar_smul volume (inv_ne_zero hc)]; simp [inv_inv]
  exact (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp

/-- `edgeKernelFourier α ψ m` belongs to `L^2(ℝ)` by Plancherel's theorem. -/
theorem memLp_edgeKernelFourier_two {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) : MemLp (edgeKernelFourier α ψ m) 2 volume := by
  have hint := integrable_edgeKernel_of_cases hψ hmom
  have hF2 : MemLp (𝓕 (fun x : ℝ ↦ (edgeKernel α ψ m x : ℂ))) 2 volume :=
    hint.ofReal.memLp_fourier_two (memLp_edgeKernel_of_cases hψ hmom (p := 2) one_le_two).ofReal
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  refine (memLp_comp_inv_mul (Complex.reCLM.comp_memLp' hF2) hpi).ae_eq
    (EventuallyEq.of_eq (funext fun p ↦ ?_))
  dsimp [Complex.reCLM_apply]
  rw [← edgeKernelFourier_two_pi_mul_eq_re_fourier α hψ.even m hint, mul_inv_cancel_left₀ hpi p]

/-- The square `(edgeKernelFourier α ψ m p)^2` is integrable on `ℝ`. -/
theorem integrable_edgeKernelFourier_sq {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    Integrable (fun p : ℝ ↦ (edgeKernelFourier α ψ m p) ^ 2) :=
  (memLp_edgeKernelFourier_two hψ hmom).integrable_sq

/-- The cube `(edgeKernelFourier α ψ k p)^3` is integrable on `ℝ`, proved via the Hausdorff–Young
inequality with conjugate exponents `(3/2, 3)`. -/
theorem integrable_edgeKernelFourier_cube {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {k : ℕ}
    (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    Integrable (fun p : ℝ ↦ (edgeKernelFourier α ψ k p) ^ 3) := by
  have hint := integrable_edgeKernel_of_cases hψ hmom
  have hp1 : (1 : ℝ≥0∞) ≤ (3 : ℝ≥0∞) / 2 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  have hp2 : (3 : ℝ≥0∞) / 2 ≤ 2 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]; norm_num
  have hLp := memLp_edgeKernel_of_cases hψ hmom (p := (3 : ℝ≥0∞) / 2) hp1
  have h23_ne : (2 : ℝ≥0∞) / 3 ≠ ∞ := ENNReal.div_ne_top (by simp) (by simp)
  have h32 : ((3 : ℝ≥0∞) / 2)⁻¹ = 2 / 3 := by
    rw [← ENNReal.toReal_eq_toReal_iff' (by simp) h23_ne, ENNReal.toReal_inv,
      ENNReal.toReal_div, ENNReal.toReal_div]
    norm_num
  have hhc32 : ENNReal.HolderConjugate ((3 : ℝ≥0∞) / 2) 3 := ⟨by
    rw [h32, ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨h23_ne, by simp⟩) (by simp),
      ENNReal.toReal_add h23_ne (by simp), ENNReal.toReal_div, ENNReal.toReal_inv]
    norm_num⟩
  have hF3 : MemLp (𝓕 (fun x : ℝ ↦ (edgeKernel α ψ k x : ℂ))) 3 volume := by
    simpa [ENNReal.HolderConjugate.conjExponent_eq (h := hhc32)] using
      hint.ofReal.memLp_fourier hLp.ofReal hp1 hp2
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have h3 : MemLp (edgeKernelFourier α ψ k) 3 volume := by
    refine (memLp_comp_inv_mul (Complex.reCLM.comp_memLp' hF3) hpi).ae_eq
      (EventuallyEq.of_eq (funext fun p ↦ ?_))
    dsimp [Complex.reCLM_apply]
    rw [← edgeKernelFourier_two_pi_mul_eq_re_fourier α hψ.even k hint, mul_inv_cancel_left₀ hpi p]
  have htr1 : ENNReal.HolderTriple 3 3 ((3 : ℝ≥0∞) / 2) := ⟨by
    rw [h32, ← ENNReal.toReal_eq_toReal_iff' (by simp) h23_ne,
      ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_inv, ENNReal.toReal_div]
    norm_num⟩
  have h33 := (h3.mul h3 (hpqr := htr1)).mul h3 (hpqr := hhc32)
  rw [memLp_one_iff_integrable] at h33
  exact h33.congr (Eventually.of_forall fun p ↦ by dsimp; ring)

/-- The fourth power `(edgeKernelFourier α ψ k p)^4` is integrable on `ℝ`, using `L^2`
integrability and uniform boundedness of `edgeKernelFourier`. -/
theorem integrable_edgeKernelFourier_pow_four {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} {k : ℕ} (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    Integrable (fun p : ℝ ↦ (edgeKernelFourier α ψ k p) ^ 4) := by
  have hint := integrable_edgeKernel_of_cases hψ hmom
  have hcont := continuous_edgeKernelFourier hψ.even hint
  let M : ℝ := ∫ x : ℝ, |edgeKernel α ψ k x|
  refine ((integrable_edgeKernelFourier_sq hψ hmom).const_mul (M ^ 2)).mono' (by fun_prop)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow, show |edgeKernelFourier α ψ k p| ^ 4 =
      |edgeKernelFourier α ψ k p| ^ 2 * |edgeKernelFourier α ψ k p| ^ 2 by ring]
  have hp2 : |edgeKernelFourier α ψ k p| ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_edgeKernelFourier_le α ψ k hint p) 2
  rw [sq_abs] at hp2 ⊢; exact mul_le_mul_of_nonneg_right hp2 (sq_nonneg _)

/-- Spatial triangle integral `∫ x₂, ∫ x₃, h_k^{(α)}(-x₂) h_k^{(α)}(x₂ - x₃) h_k^{(α)}(x₃)`. -/
noncomputable def triangleSpatialIntegral (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  ∫ x₂ : ℝ, ∫ x₃ : ℝ, edgeKernel α ψ k (-x₂) * edgeKernel α ψ k (x₂ - x₃) * edgeKernel α ψ k x₃

/-- Definitional unfolding of `triangleSpatialIntegral`. -/
theorem triangleSpatialIntegral_def (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    triangleSpatialIntegral α ψ k =
      ∫ x₂ : ℝ, ∫ x₃ : ℝ,
        edgeKernel α ψ k (-x₂) * edgeKernel α ψ k (x₂ - x₃) * edgeKernel α ψ k x₃ := rfl

/-- Fourier triangle integral `H̃_k^{(α, 3)} = (1 / (2π)) ∫ p, (h̃_k^{(α)}(p))^3`. -/
noncomputable def triangleFourierIntegral (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ p : ℝ, (edgeKernelFourier α ψ k p) ^ 3

/-- Definitional unfolding of `triangleFourierIntegral`. -/
theorem triangleFourierIntegral_def (α : ℝ) (ψ : ℝ → ℝ) (k : ℕ) :
    triangleFourierIntegral α ψ k =
      (1 / (2 * Real.pi)) * ∫ p : ℝ, (edgeKernelFourier α ψ k p) ^ 3 := rfl

private lemma l2_parseval_real {f g : ℝ → ℝ} (hf1 : Integrable f) (hf2 : MemLp f 2 volume)
    (hg1 : Integrable g) (hg2 : MemLp g 2 volume) :
    (∫ ξ : ℝ, ⟪𝓕 (fun x ↦ (f x : ℂ)) ξ, 𝓕 (fun x ↦ (g x : ℂ)) ξ⟫_ℂ) =
      ((∫ x : ℝ, f x * g x : ℝ) : ℂ) := by
  let fc : ℝ → ℂ := fun x ↦ (f x : ℂ)
  let gc : ℝ → ℂ := fun x ↦ (g x : ℂ)
  have hfc2 : MemLp fc 2 volume := hf2.ofReal
  have hgc2 : MemLp gc 2 volume := hg2.ofReal
  have hinner := Lp.inner_fourier_eq (hfc2.toLp fc) (hgc2.toLp gc)
  rw [L2.inner_def, L2.inner_def] at hinner
  have h1 : ∀ᵐ ξ : ℝ ∂volume,
      ⟪(𝓕 (hfc2.toLp fc) : Lp ℂ 2 volume) ξ, (𝓕 (hgc2.toLp gc) : Lp ℂ 2 volume) ξ⟫_ℂ =
        ⟪𝓕 fc ξ, 𝓕 gc ξ⟫_ℂ := by
    filter_upwards [hf1.ofReal.coeFn_fourier_toLp hfc2, hg1.ofReal.coeFn_fourier_toLp hgc2]
      with ξ hξ1 hξ2; rw [hξ1, hξ2]
  have h2 : ∀ᵐ x : ℝ ∂volume,
      ⟪(hfc2.toLp fc) x, (hgc2.toLp gc) x⟫_ℂ = ((f x * g x : ℝ) : ℂ) := by
    filter_upwards [hfc2.coeFn_toLp, hgc2.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]; simp [fc, gc, mul_comm]
  rw [← integral_congr_ae h1, hinner, integral_congr_ae h2, integral_complex_ofReal]

private noncomputable def selfConv (α : ℝ) (ψ : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, edgeKernel α ψ m y * edgeKernel α ψ m (x - y)

private lemma integrable_edgeKernel_mul_sub {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ}
    {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ edgeKernel α ψ m y * edgeKernel α ψ m (x - y)) := by
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le α ψ m
  have hc := continuous_edgeKernel hψ.continuous α m
  exact ((integrable_edgeKernel_of_cases hψ hmom).norm.const_mul M).mono' (by fun_prop)
    (Eventually.of_forall fun y ↦ by
      change |edgeKernel α ψ m y * edgeKernel α ψ m (x - y)| ≤ M * |edgeKernel α ψ m y|
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))

private lemma selfConv_pos_at {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} (hα : 0 ≤ α)
    {m : ℕ} (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) (x : ℝ) :
    0 < selfConv α ψ m x := by
  have hc := continuous_edgeKernel hψ.continuous α m
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (by fun_prop)
    (integrable_edgeKernel_mul_sub hψ hmom x)
    (fun y ↦ mul_nonneg (edgeKernel_nonneg hα ψ m _) (edgeKernel_nonneg hα ψ m _))
    (mul_pos (edgeKernel_pos hα ψ m 0) (edgeKernel_pos hα ψ m _)).ne'

private lemma selfConv_even {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (α : ℝ) (m : ℕ) :
    Function.Even (selfConv α ψ m) := fun u ↦ by
  dsimp [selfConv]
  rw [← integral_neg_eq_self (fun y : ℝ ↦ edgeKernel α ψ m y * edgeKernel α ψ m (-u - y)) volume]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp; rw [edgeKernel_neg hψ, show -u - -y = -(u - y) by ring, edgeKernel_neg hψ]

private lemma selfConv_continuous {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) : Continuous (selfConv α ψ m) := by
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le α ψ m
  change Continuous (edgeKernel α ψ m ⋆[ContinuousLinearMap.mul ℝ ℝ] edgeKernel α ψ m)
  exact BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    ⟨M, by rintro _ ⟨y, rfl⟩; simpa [Real.norm_eq_abs] using hM y⟩
    (integrable_edgeKernel_of_cases hψ hmom) (continuous_edgeKernel hψ.continuous α m)

private lemma selfConv_bound {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    ∃ Mg ≥ 0, ∀ u : ℝ, |selfConv α ψ m u| ≤ Mg := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_edgeKernel_le α ψ m
  have hh1 := integrable_edgeKernel_of_cases hψ hmom
  refine ⟨M * ∫ y : ℝ, |edgeKernel α ψ m y|,
    mul_nonneg hM0.le (integral_nonneg fun _ ↦ abs_nonneg _), fun u ↦ ?_⟩
  calc |selfConv α ψ m u|
      ≤ ∫ y : ℝ, |edgeKernel α ψ m y * edgeKernel α ψ m (u - y)| := by
        simpa [Real.norm_eq_abs, selfConv] using norm_integral_le_integral_norm
          (fun y ↦ edgeKernel α ψ m y * edgeKernel α ψ m (u - y))
    _ ≤ ∫ y : ℝ, |edgeKernel α ψ m y| * M :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) (hh1.norm.mul_const M)
          (Eventually.of_forall fun y ↦ by
            change |edgeKernel α ψ m y * edgeKernel α ψ m (u - y)| ≤ |edgeKernel α ψ m y| * M
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM (u - y)) (abs_nonneg _))
    _ = M * ∫ y : ℝ, |edgeKernel α ψ m y| := by rw [integral_mul_const, mul_comm]

private lemma memLp_of_integrable_of_bounded {f : ℝ → ℝ} (hf : Integrable f)
    {M : ℝ} (hM : ∀ x : ℝ, |f x| ≤ M) {p : ℝ≥0∞} (hp : 1 ≤ p) : MemLp f p volume := by
  rcases eq_or_ne p ∞ with rfl | hptop
  · exact memLp_top_of_bound hf.aestronglyMeasurable M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    refine memLp_iff.2 ?_
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hptop hf.aestronglyMeasurable]
    have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    let C : ℝ≥0∞ := ENNReal.ofReal M ^ (p.toReal - 1)
    have hC : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hp1) ENNReal.ofReal_ne_top
    have hle : ∀ x : ℝ, ‖f x‖ₑ ^ p.toReal ≤ C * ‖f x‖ₑ := fun x ↦ by
      by_cases hfx : f x = 0
      · simp [hfx, ENNReal.zero_rpow_of_pos (zero_lt_one.trans_le hp1)]
      · have hbound : ‖f x‖ₑ ≤ ENNReal.ofReal M := by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hM x)
        calc ‖f x‖ₑ ^ p.toReal = ‖f x‖ₑ ^ ((p.toReal - 1) + 1) := by ring_nf
          _ = ‖f x‖ₑ ^ (p.toReal - 1) * ‖f x‖ₑ ^ (1 : ℝ) :=
              ENNReal.rpow_add (p.toReal - 1) 1 (eNorm_pos.mpr hfx).ne' eNorm_ne_top
          _ = ‖f x‖ₑ ^ (p.toReal - 1) * ‖f x‖ₑ := by rw [ENNReal.rpow_one]
          _ ≤ C * ‖f x‖ₑ :=
              mul_le_mul_of_nonneg_right
                (ENNReal.rpow_le_rpow hbound (sub_nonneg.mpr hp1)) (by simp)
    calc ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂volume ≤ ∫⁻ x, C * ‖f x‖ₑ ∂volume := lintegral_mono hle
      _ = C * ∫⁻ x, ‖f x‖ₑ ∂volume := lintegral_const_mul' C _ hC
      _ < ∞ := ENNReal.mul_lt_top hC.lt_top hf.hasFiniteIntegral

private lemma selfConv_integrable_memLp {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {m : ℕ}
    (hmom : α = 0 ∨ m = 0 ∨ HasAllProfileMoments ψ) :
    Integrable (selfConv α ψ m) ∧ MemLp (selfConv α ψ m) 2 volume := by
  have hh1 := integrable_edgeKernel_of_cases hψ hmom
  have hint : Integrable (selfConv α ψ m) := by
    change Integrable (edgeKernel α ψ m ⋆[ContinuousLinearMap.mul ℝ ℝ] edgeKernel α ψ m)
    exact hh1.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hh1
  obtain ⟨Mg, _, hMg⟩ := selfConv_bound hψ hmom
  exact ⟨hint, memLp_of_integrable_of_bounded hint hMg one_le_two⟩

private lemma fourier_selfConv_eq_sq (α : ℝ) {ψ : ℝ → ℝ} (hψ : Function.Even ψ) (m : ℕ)
    (hint : Integrable (edgeKernel α ψ m)) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (selfConv α ψ m x : ℂ)) ξ =
      ((edgeKernelFourier α ψ m (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) := by
  let hc : ℝ → ℂ := fun x ↦ (edgeKernel α ψ m x : ℂ)
  have hcast : (fun x : ℝ ↦ (selfConv α ψ m x : ℂ)) =
      (hc ⋆[ContinuousLinearMap.mul ℂ ℂ] hc) := by
    ext x
    change (∫ y : ℝ, edgeKernel α ψ m y * edgeKernel α ψ m (x - y) : ℝ) =
      ∫ y : ℝ, hc y * hc (x - y)
    simp_rw [hc, ← Complex.ofReal_mul]; exact integral_complex_ofReal.symm
  have hconv : 𝓕 (hc ⋆[ContinuousLinearMap.mul ℂ ℂ] hc) ξ = 𝓕 hc ξ * 𝓕 hc ξ :=
    Real.fourier_mul_convolution_eq (R := ℂ) hint.ofReal hint.ofReal ξ
  change 𝓕 (fun x : ℝ ↦ (selfConv α ψ m x : ℂ)) ξ = _
  rw [hcast, hconv]
  dsimp only [hc]
  rw [fourier_edgeKernel_eq α hψ m hint ξ]; push_cast; ring

/-- Parseval convolution identity for triangles: `triangleFourierIntegral α ψ k` equals
`triangleSpatialIntegral α ψ k`. -/
theorem triangleFourierIntegral_eq_spatial {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ} {k : ℕ}
    (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    triangleFourierIntegral α ψ k = triangleSpatialIntegral α ψ k := by
  have hint := integrable_edgeKernel_of_cases hψ hmom
  obtain ⟨hg1, hg2⟩ := selfConv_integrable_memLp hψ hmom
  have hparseval :=
    l2_parseval_real hint (memLp_edgeKernel_of_cases hψ hmom (p := 2) one_le_two) hg1 hg2
  have hPoint : ∀ ξ : ℝ,
      ⟪𝓕 (fun x ↦ (edgeKernel α ψ k x : ℂ)) ξ, 𝓕 (fun x ↦ (selfConv α ψ k x : ℂ)) ξ⟫_ℂ =
        (((edgeKernelFourier α ψ k (2 * Real.pi * ξ)) ^ 3 : ℝ) : ℂ) := fun ξ ↦ by
    rw [fourier_edgeKernel_eq α hψ.even k hint ξ, fourier_selfConv_eq_sq α hψ.even k hint ξ]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [hPoint, integral_complex_ofReal] at hparseval
  have hchg := Measure.integral_comp_mul_left (fun p : ℝ ↦ (edgeKernelFourier α ψ k p) ^ 3)
    (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity), smul_eq_mul, ← one_div] at hchg
  rw [triangleFourierIntegral_def, ← hchg, Complex.ofReal_injective hparseval,
    triangleSpatialIntegral_def]
  refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
  dsimp [selfConv]; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x₃ ↦ by rw [edgeKernel_neg hψ.even]; ring)

/-- Strict positivity of `triangleSpatialIntegral α ψ k` when `0 ≤ α`. -/
theorem triangleSpatialIntegral_pos {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ}
    (hα : 0 ≤ α) {k : ℕ} (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    0 < triangleSpatialIntegral α ψ k := by
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le α ψ k
  obtain ⟨hg1, _⟩ := selfConv_integrable_memLp hψ hmom
  have hg_eq : (fun x₂ : ℝ ↦ ∫ x₃ : ℝ, edgeKernel α ψ k (-x₂) * edgeKernel α ψ k (x₂ - x₃) *
      edgeKernel α ψ k x₃) = fun x₂ ↦ edgeKernel α ψ k x₂ * selfConv α ψ k x₂ := by
    ext x₂; dsimp [selfConv]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x₃ ↦ by rw [edgeKernel_neg hψ.even]; ring)
  rw [triangleSpatialIntegral_def, hg_eq]
  have hprod_int : Integrable (fun x₂ ↦ edgeKernel α ψ k x₂ * selfConv α ψ k x₂) :=
    (hg1.norm.const_mul M).mono' ((continuous_edgeKernel hψ.continuous α k).mul
      (selfConv_continuous hψ hmom)).aestronglyMeasurable (Eventually.of_forall fun x₂ ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM x₂) (abs_nonneg _))
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    ((continuous_edgeKernel hψ.continuous α k).mul (selfConv_continuous hψ hmom)) hprod_int
    (fun x₂ ↦ mul_nonneg (edgeKernel_nonneg hα ψ k _) (integral_nonneg fun y ↦
      mul_nonneg (edgeKernel_nonneg hα ψ k _) (edgeKernel_nonneg hα ψ k _)))
    (mul_pos (edgeKernel_pos hα ψ k 0) (selfConv_pos_at hψ hα hmom 0)).ne'

/-- Strict positivity of `triangleFourierIntegral α ψ k` when `0 ≤ α`. -/
theorem triangleFourierIntegral_pos {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ}
    (hα : 0 ≤ α) {k : ℕ} (hmom : α = 0 ∨ k = 0 ∨ HasAllProfileMoments ψ) :
    0 < triangleFourierIntegral α ψ k := by
  rw [triangleFourierIntegral_eq_spatial hψ hmom]; exact triangleSpatialIntegral_pos hψ hα hmom

/-- Strict monotonicity of the weighted Fourier triangle integral between orders `1` and `2`:
`triangleFourierIntegral 1 ψ 1 < triangleFourierIntegral 1 ψ 2`. -/
theorem triangleFourierIntegral_one_lt_two {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    (hmom : HasAllProfileMoments ψ) :
    triangleFourierIntegral 1 ψ 1 < triangleFourierIntegral 1 ψ 2 := by
  rw [triangleFourierIntegral_eq_spatial hψ (Or.inr (Or.inr hmom)),
    triangleFourierIntegral_eq_spatial hψ (Or.inr (Or.inr hmom))]
  have hlt : ∀ x : ℝ, edgeKernel 1 ψ 1 x < edgeKernel 1 ψ 2 x := fun x ↦ by
    have hψpos : 0 < (ψ x) ^ 2 := sq_pos_of_pos (hψ.pos x)
    have hsq : 1 + 1 * (ψ x) ^ 2 < (1 + 1 * (ψ x) ^ 2) ^ 2 := by nlinarith
    rw [edgeKernel_def, edgeKernel_def, pow_one]; exact mul_lt_mul_of_pos_right hsq (Real.exp_pos _)
  have hmk : ∀ k : ℕ,
      Continuous (fun x₂ ↦ edgeKernel 1 ψ k x₂ * selfConv 1 ψ k x₂) ∧
      Integrable (fun x₂ ↦ edgeKernel 1 ψ k x₂ * selfConv 1 ψ k x₂) := fun k ↦ by
    obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le 1 ψ k
    obtain ⟨hg1, _⟩ := selfConv_integrable_memLp hψ (α := 1) (m := k) (Or.inr (Or.inr hmom))
    refine ⟨(continuous_edgeKernel hψ.continuous 1 k).mul
      (selfConv_continuous hψ (Or.inr (Or.inr hmom))),
      (hg1.norm.const_mul M).mono' ((continuous_edgeKernel hψ.continuous 1 k).mul
        (selfConv_continuous hψ (Or.inr (Or.inr hmom)))).aestronglyMeasurable
        (Eventually.of_forall fun x₂ ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM x₂) (abs_nonneg _))⟩
  obtain ⟨hc1, hi1⟩ := hmk 1
  obtain ⟨hc2, hi2⟩ := hmk 2
  have hrew : ∀ k : ℕ, triangleSpatialIntegral 1 ψ k =
      ∫ x₂ : ℝ, edgeKernel 1 ψ k x₂ * selfConv 1 ψ k x₂ := fun k ↦ by
    rw [triangleSpatialIntegral_def]
    refine integral_congr_ae (Eventually.of_forall fun x₂ ↦ ?_)
    dsimp [selfConv]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x₃ ↦ by rw [edgeKernel_neg hψ.even]; ring)
  rw [hrew 1, hrew 2, ← sub_pos, ← integral_sub hi2 hi1]
  have hsc_lt : ∀ x₂ : ℝ, edgeKernel 1 ψ 1 x₂ * selfConv 1 ψ 1 x₂ <
      edgeKernel 1 ψ 2 x₂ * selfConv 1 ψ 2 x₂ := fun x₂ ↦ by
    have hs1 := selfConv_pos_at hψ zero_le_one (m := 1) (Or.inr (Or.inr hmom)) x₂
    have hs_le : selfConv 1 ψ 1 x₂ ≤ selfConv 1 ψ 2 x₂ :=
      integral_mono (integrable_edgeKernel_mul_sub hψ (Or.inr (Or.inr hmom)) x₂)
        (integrable_edgeKernel_mul_sub hψ (Or.inr (Or.inr hmom)) x₂) fun y ↦
        mul_le_mul (hlt y).le (hlt _).le (edgeKernel_nonneg zero_le_one ψ 1 _)
          (edgeKernel_nonneg zero_le_one ψ 2 _)
    calc edgeKernel 1 ψ 1 x₂ * selfConv 1 ψ 1 x₂
        < edgeKernel 1 ψ 2 x₂ * selfConv 1 ψ 1 x₂ := mul_lt_mul_of_pos_right (hlt x₂) hs1
      _ ≤ edgeKernel 1 ψ 2 x₂ * selfConv 1 ψ 2 x₂ :=
          mul_le_mul_of_nonneg_left hs_le (edgeKernel_nonneg zero_le_one ψ 2 x₂)
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) (hc2.sub hc1) (hi2.sub hi1)
    (fun x₂ ↦ sub_nonneg.mpr (hsc_lt x₂).le) (sub_pos.mpr (hsc_lt 0)).ne'

/-- The five-edge double-triangle spatial integral
`∫ u, h_2^{(α)}(u) * (∫ y, h_1^{(α)}(y) * h_1^{(α)}(u - y))^2`. -/
noncomputable def doubleTriangleSpatialIntegral (α : ℝ) (ψ : ℝ → ℝ) : ℝ :=
  ∫ u : ℝ, edgeKernel α ψ 2 u * (∫ y : ℝ, edgeKernel α ψ 1 y * edgeKernel α ψ 1 (u - y)) ^ 2

/-- Definitional unfolding of `doubleTriangleSpatialIntegral`. -/
theorem doubleTriangleSpatialIntegral_def (α : ℝ) (ψ : ℝ → ℝ) :
    doubleTriangleSpatialIntegral α ψ =
      ∫ u : ℝ, edgeKernel α ψ 2 u *
        (∫ y : ℝ, edgeKernel α ψ 1 y * edgeKernel α ψ 1 (u - y)) ^ 2 := rfl

/-- Three-variable expansion of `doubleTriangleSpatialIntegral` matching the maximal two-triangle
diagram weight `∫ x₁, ∫ x₂, ∫ x₃, h₁(-x₁) h₁(x₁ - x₂) h₂(x₁ - x₃) h₁(x₂ - x₃) h₁(x₃)`. -/
theorem doubleTriangleSpatialIntegral_eq_tripleIntegral {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    doubleTriangleSpatialIntegral α ψ =
      ∫ x₁ : ℝ, ∫ x₂ : ℝ, ∫ x₃ : ℝ,
        edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - x₂) * edgeKernel α ψ 2 (x₁ - x₃) *
          edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 x₃ := by
  have hm1 : α = 0 ∨ 1 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hm2 : α = 0 ∨ 2 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hh1 := integrable_edgeKernel_of_cases hψ hm1
  have hh2 := integrable_edgeKernel_of_cases hψ hm2
  obtain ⟨M1, _, hM1⟩ := exists_abs_edgeKernel_le α ψ 1
  obtain ⟨M2, hM20, hM2⟩ := exists_abs_edgeKernel_le α ψ 2
  obtain ⟨Mg, _, hMg⟩ := selfConv_bound hψ hm1
  have hg_cont := selfConv_continuous hψ hm1
  have hc1 := continuous_edgeKernel hψ.continuous α 1
  have hc2 := continuous_edgeKernel hψ.continuous α 2
  have hinner_x2 : ∀ x₁ x₃ : ℝ,
      (∫ x₂ : ℝ, edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - x₂) * edgeKernel α ψ 2 (x₁ - x₃) *
        edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 x₃) =
      edgeKernel α ψ 2 (x₁ - x₃) * selfConv α ψ 1 (x₁ - x₃) *
        (edgeKernel α ψ 1 x₁ * edgeKernel α ψ 1 x₃) := fun x₁ x₃ ↦ by
    have hrew : (fun x₂ : ℝ ↦ edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - x₂) *
          edgeKernel α ψ 2 (x₁ - x₃) * edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 x₃) =
        fun x₂ : ℝ ↦ (edgeKernel α ψ 2 (x₁ - x₃) * (edgeKernel α ψ 1 x₁ * edgeKernel α ψ 1 x₃)) *
          (edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 ((x₁ - x₃) - (x₂ - x₃))) := by
      ext x₂; rw [edgeKernel_neg hψ.even, show (x₁ - x₃) - (x₂ - x₃) = x₁ - x₂ by ring]; ring
    rw [hrew, integral_const_mul, integral_sub_right_eq_self
      (fun y : ℝ ↦ edgeKernel α ψ 1 y * edgeKernel α ψ 1 ((x₁ - x₃) - y)) x₃]
    dsimp [selfConv]; ring
  have hswap_x23 : ∀ x₁ : ℝ,
      (∫ x₂ : ℝ, ∫ x₃ : ℝ, edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - x₂) *
        edgeKernel α ψ 2 (x₁ - x₃) * edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 x₃) =
      ∫ x₃ : ℝ, ∫ x₂ : ℝ, edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - x₂) *
        edgeKernel α ψ 2 (x₁ - x₃) * edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 x₃ := fun x₁ ↦ by
    refine integral_integral_swap ?_
    have hdom : Integrable (fun p : ℝ × ℝ ↦ (M1 * M2 * M1) *
        (‖edgeKernel α ψ 1 (x₁ - p.1)‖ * ‖edgeKernel α ψ 1 p.2‖)) (volume.prod volume) :=
      ((hh1.comp_sub_left x₁).norm.mul_prod hh1.norm).const_mul (M1 * M2 * M1)
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    change |edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - p.1) * edgeKernel α ψ 2 (x₁ - p.2) *
        edgeKernel α ψ 1 (p.1 - p.2) * edgeKernel α ψ 1 p.2| ≤
      M1 * M2 * M1 * (|edgeKernel α ψ 1 (x₁ - p.1)| * |edgeKernel α ψ 1 p.2|)
    simp only [abs_mul]
    have h1 : |edgeKernel α ψ 1 (-x₁)| ≤ M1 := hM1 _
    have h2 : |edgeKernel α ψ 2 (x₁ - p.2)| ≤ M2 := hM2 _
    have h3 : |edgeKernel α ψ 1 (p.1 - p.2)| ≤ M1 := hM1 _
    calc |edgeKernel α ψ 1 (-x₁)| * |edgeKernel α ψ 1 (x₁ - p.1)| *
          |edgeKernel α ψ 2 (x₁ - p.2)| * |edgeKernel α ψ 1 (p.1 - p.2)| * |edgeKernel α ψ 1 p.2|
        = (|edgeKernel α ψ 1 (-x₁)| * |edgeKernel α ψ 2 (x₁ - p.2)| *
            |edgeKernel α ψ 1 (p.1 - p.2)|) *
          (|edgeKernel α ψ 1 (x₁ - p.1)| * |edgeKernel α ψ 1 p.2|) := by ring
      _ ≤ (M1 * M2 * M1) * (|edgeKernel α ψ 1 (x₁ - p.1)| * |edgeKernel α ψ 1 p.2|) := by gcongr
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      edgeKernel α ψ 2 (p.1 - p.2) * selfConv α ψ 1 (p.1 - p.2) *
        (edgeKernel α ψ 1 p.1 * edgeKernel α ψ 1 p.2)) (volume.prod volume) := by
    refine ((hh1.norm.mul_prod hh1.norm).const_mul (M2 * Mg)).mono' (by fun_prop)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hM2 _) (hMg _) (abs_nonneg _)
      (by have := hM2 (p.1 - p.2); positivity)) (by positivity)
  have hfub : (∫ x₁ : ℝ, ∫ x₃ : ℝ, edgeKernel α ψ 2 (x₁ - x₃) * selfConv α ψ 1 (x₁ - x₃) *
        (edgeKernel α ψ 1 x₁ * edgeKernel α ψ 1 x₃)) =
      ∫ u : ℝ, ∫ x₃ : ℝ, edgeKernel α ψ 2 u * selfConv α ψ 1 u *
        (edgeKernel α ψ 1 (u + x₃) * edgeKernel α ψ 1 x₃) := by
    rw [integral_integral_swap hprod_int]
    have hshift_x3 : ∀ x₃ : ℝ,
        (∫ x₁ : ℝ, edgeKernel α ψ 2 (x₁ - x₃) * selfConv α ψ 1 (x₁ - x₃) *
          (edgeKernel α ψ 1 x₁ * edgeKernel α ψ 1 x₃)) =
        ∫ u : ℝ, edgeKernel α ψ 2 u * selfConv α ψ 1 u *
          (edgeKernel α ψ 1 (u + x₃) * edgeKernel α ψ 1 x₃) := fun x₃ ↦ by
      rw [← integral_add_right_eq_self (fun u : ℝ ↦ edgeKernel α ψ 2 u * selfConv α ψ 1 u *
        (edgeKernel α ψ 1 (u + x₃) * edgeKernel α ψ 1 x₃)) (-x₃)]
      refine integral_congr_ae (Eventually.of_forall fun x₁ ↦ ?_)
      dsimp only; rw [sub_eq_add_neg]
      rw [show x₁ + -x₃ + x₃ = x₁ by ring]
    simp_rw [hshift_x3]
    refine integral_integral_swap ?_
    have hdom2 : Integrable (fun p : ℝ × ℝ ↦ M1 *
        (|edgeKernel α ψ 2 p.2| * Mg * |edgeKernel α ψ 1 p.1|)) (volume.prod volume) :=
      ((hh1.norm.mul_prod (hh2.norm.mul_const Mg)).const_mul M1).congr
        (Eventually.of_forall fun p ↦ by dsimp; ring)
    refine hdom2.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    change |edgeKernel α ψ 2 p.2 * selfConv α ψ 1 p.2 *
        (edgeKernel α ψ 1 (p.2 + p.1) * edgeKernel α ψ 1 p.1)| ≤
      M1 * (|edgeKernel α ψ 2 p.2| * Mg * |edgeKernel α ψ 1 p.1|)
    rw [abs_mul, abs_mul, abs_mul]
    have h12 : |edgeKernel α ψ 2 p.2| * |selfConv α ψ 1 p.2| ≤ |edgeKernel α ψ 2 p.2| * Mg :=
      mul_le_mul_of_nonneg_left (hMg p.2) (abs_nonneg _)
    have h34 : |edgeKernel α ψ 1 (p.2 + p.1)| * |edgeKernel α ψ 1 p.1| ≤
        M1 * |edgeKernel α ψ 1 p.1| := mul_le_mul_of_nonneg_right (hM1 _) (abs_nonneg _)
    have hMg_nn : 0 ≤ Mg := (abs_nonneg _).trans (hMg p.2)
    calc |edgeKernel α ψ 2 p.2| * |selfConv α ψ 1 p.2| *
          (|edgeKernel α ψ 1 (p.2 + p.1)| * |edgeKernel α ψ 1 p.1|)
        ≤ (|edgeKernel α ψ 2 p.2| * Mg) * (M1 * |edgeKernel α ψ 1 p.1|) :=
          mul_le_mul h12 h34 (by positivity) (mul_nonneg (abs_nonneg _) hMg_nn)
      _ = M1 * (|edgeKernel α ψ 2 p.2| * Mg * |edgeKernel α ψ 1 p.1|) := by ring
  have hmid : (∫ x₁ : ℝ, ∫ x₂ : ℝ, ∫ x₃ : ℝ,
        edgeKernel α ψ 1 (-x₁) * edgeKernel α ψ 1 (x₁ - x₂) * edgeKernel α ψ 2 (x₁ - x₃) *
          edgeKernel α ψ 1 (x₂ - x₃) * edgeKernel α ψ 1 x₃) =
      ∫ u : ℝ, ∫ x₃ : ℝ, edgeKernel α ψ 2 u * selfConv α ψ 1 u *
        (edgeKernel α ψ 1 (u + x₃) * edgeKernel α ψ 1 x₃) := by
    simp_rw [hswap_x23, hinner_x2]; exact hfub
  rw [hmid, doubleTriangleSpatialIntegral_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hgu : (∫ x₃ : ℝ, edgeKernel α ψ 1 (u + x₃) * edgeKernel α ψ 1 x₃) = selfConv α ψ 1 u := by
    rw [← selfConv_even hψ.even α 1 u]; dsimp [selfConv]
    refine integral_congr_ae (Eventually.of_forall fun x₃ ↦ ?_)
    dsimp only
    rw [show -u - x₃ = -(u + x₃) by ring, edgeKernel_neg hψ.even, mul_comm]
  rw [integral_const_mul, hgu]; dsimp [selfConv]; ring

/-- Exact Parseval Fourier representation of `doubleTriangleSpatialIntegral`:
`(1 / (4 * π^2)) * ∫ p, (∫ q, h̃_1(q)^2 * h̃_2(p - q)) * h̃_1(p)^2`. -/
theorem doubleTriangleSpatialIntegral_eq_fourier {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ)
    {α : ℝ} (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    doubleTriangleSpatialIntegral α ψ =
      (1 / (4 * Real.pi ^ 2)) *
        ∫ p : ℝ, (∫ q : ℝ, (edgeKernelFourier α ψ 1 q) ^ 2 * edgeKernelFourier α ψ 2 (p - q)) *
          (edgeKernelFourier α ψ 1 p) ^ 2 := by
  have hm1 : α = 0 ∨ 1 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hm2 : α = 0 ∨ 2 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hh2 := integrable_edgeKernel_of_cases hψ hm2
  obtain ⟨M2, hM20, hM2⟩ := exists_abs_edgeKernel_le α ψ 2
  obtain ⟨Mg, _, hMg⟩ := selfConv_bound hψ hm1
  obtain ⟨hg1, hg2⟩ := selfConv_integrable_memLp hψ hm1
  have hg_cont := selfConv_continuous hψ hm1
  let gc : ℝ → ℂ := fun u ↦ (selfConv α ψ 1 u : ℂ)
  have hFg_eq : ∀ η : ℝ, 𝓕 gc η = ((edgeKernelFourier α ψ 1 (2 * Real.pi * η) ^ 2 : ℝ) : ℂ) :=
    fourier_selfConv_eq_sq α hψ.even 1 (integrable_edgeKernel_of_cases hψ hm1)
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hFg_int : Integrable (𝓕 gc) :=
    ((integrable_comp_smul_iff volume (fun p : ℝ ↦ (edgeKernelFourier α ψ 1 p) ^ 2) hpi).mpr
      (integrable_edgeKernelFourier_sq hψ hm1)).ofReal.congr
      (Eventually.of_forall fun η ↦ (hFg_eq η).symm)
  have hginv : ∀ u : ℝ, gc u = ∫ η : ℝ, 𝐞 (η * u) • 𝓕 gc η := fun u ↦ by
    have hinv : 𝓕⁻ (𝓕 gc) u = gc u :=
      congrFun ((Complex.continuous_ofReal.comp hg_cont).fourierInv_fourier_eq hg1.ofReal hFg_int) u
    rw [← hinv, Real.fourierInv_eq]
    exact integral_congr_ae (Eventually.of_forall fun η ↦ by simp [mul_comm])
  let F : ℝ → ℝ := fun u ↦ edgeKernel α ψ 2 u * selfConv α ψ 1 u
  have hF1 : Integrable F := (hh2.norm.mul_const Mg).mono'
    ((continuous_edgeKernel hψ.continuous α 2).mul hg_cont).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMg u) (abs_nonneg _))
  have hF2 : MemLp F 2 volume :=
    memLp_of_integrable_of_bounded hF1 (fun u ↦ by
      rw [abs_mul]; exact mul_le_mul (hM2 u) (hMg u) (abs_nonneg _) hM20.le) one_le_two
  have hFF : ∀ ξ : ℝ, 𝓕 (fun u : ℝ ↦ (F u : ℂ)) ξ =
      (((1 / (2 * Real.pi)) * ∫ q : ℝ,
        (edgeKernelFourier α ψ 1 q) ^ 2 *
          edgeKernelFourier α ψ 2 (2 * Real.pi * ξ - q) : ℝ) : ℂ) := by
    intro ξ; rw [Real.fourier_real_eq]
    have hrew : ∀ u : ℝ, 𝐞 (-(u * ξ)) • (F u : ℂ) =
        ∫ η : ℝ, 𝐞 (-(u * (ξ - η))) • ((edgeKernel α ψ 2 u : ℂ) * 𝓕 gc η) := fun u ↦ by
      have hu : (F u : ℂ) = (edgeKernel α ψ 2 u : ℂ) * gc u := by simp [F, gc]
      rw [hu, hginv u, ← integral_const_mul (edgeKernel α ψ 2 u : ℂ), Circle.smul_def,
        smul_eq_mul, ← integral_const_mul ((𝐞 (-(u * ξ)) : ℂ))]
      refine integral_congr_ae (Eventually.of_forall fun η ↦ ?_)
      simp only [Circle.smul_def, smul_eq_mul]
      have hchar : (𝐞 (-(u * ξ)) : ℂ) * (𝐞 (η * u) : ℂ) = (𝐞 (-(u * (ξ - η))) : ℂ) := by
        rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul]; congr 2; ring
      calc (𝐞 (-(u * ξ)) : ℂ) * ((edgeKernel α ψ 2 u : ℂ) * ((𝐞 (η * u) : ℂ) * 𝓕 gc η))
          = ((𝐞 (-(u * ξ)) : ℂ) * (𝐞 (η * u) : ℂ)) * ((edgeKernel α ψ 2 u : ℂ) * 𝓕 gc η) := by ring
        _ = (𝐞 (-(u * (ξ - η))) : ℂ) * ((edgeKernel α ψ 2 u : ℂ) * 𝓕 gc η) := by rw [hchar]
    simp_rw [hrew]
    have hprod_int : Integrable (fun p : ℝ × ℝ ↦
        𝐞 (-(p.1 * (ξ - p.2))) • ((edgeKernel α ψ 2 p.1 : ℂ) * 𝓕 gc p.2))
        (volume.prod volume) := by
      have hc2 := continuous_edgeKernel hψ.continuous α 2
      have hcF : Continuous (𝓕 gc) := VectorFourier.fourierIntegral_continuous
        Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg1.ofReal
      refine (hh2.norm.mul_prod hFg_int.norm).mono' (Continuous.aestronglyMeasurable ?_)
        (Eventually.of_forall fun p ↦ by rw [Circle.norm_smul, norm_mul, Complex.norm_real])
      exact (Real.continuous_fourierChar.comp (by fun_prop)).smul
        ((Complex.continuous_ofReal.comp (hc2.comp continuous_fst)).mul (hcF.comp continuous_snd))
    rw [integral_integral_swap hprod_int]
    have hinner : ∀ η : ℝ,
        (∫ u : ℝ, 𝐞 (-(u * (ξ - η))) • ((edgeKernel α ψ 2 u : ℂ) * 𝓕 gc η)) =
          (((edgeKernelFourier α ψ 1 (2 * Real.pi * η)) ^ 2 *
            edgeKernelFourier α ψ 2 (2 * Real.pi * ξ - 2 * Real.pi * η) : ℝ) : ℂ) := fun η ↦ by
      have hpull : (fun u : ℝ ↦ 𝐞 (-(u * (ξ - η))) • ((edgeKernel α ψ 2 u : ℂ) * 𝓕 gc η)) =
          fun u : ℝ ↦ (𝐞 (-(u * (ξ - η))) • (edgeKernel α ψ 2 u : ℂ)) * 𝓕 gc η := by
        ext u; simp [Circle.smul_def, mul_assoc]
      rw [hpull, integral_mul_const, ← Real.fourier_real_eq,
        fourier_edgeKernel_eq α hψ.even 2 hh2 (ξ - η), hFg_eq η]
      push_cast; rw [show 2 * Real.pi * (ξ - η) = 2 * Real.pi * ξ - 2 * Real.pi * η by ring]; ring
    simp_rw [hinner, integral_complex_ofReal]; congr 1
    have hchg := Measure.integral_comp_mul_left
      (fun q : ℝ ↦ (edgeKernelFourier α ψ 1 q) ^ 2 * edgeKernelFourier α ψ 2 (2 * Real.pi * ξ - q))
      (2 * Real.pi)
    rw [abs_inv, abs_of_pos (by positivity), smul_eq_mul, ← one_div] at hchg; exact hchg
  have hparseval := l2_parseval_real hF1 hF2 hg1 hg2
  have hPoint : ∀ ξ : ℝ,
      ⟪𝓕 (fun u ↦ (F u : ℂ)) ξ, 𝓕 (fun u ↦ (selfConv α ψ 1 u : ℂ)) ξ⟫_ℂ =
        ((((1 / (2 * Real.pi)) * ∫ q : ℝ, (edgeKernelFourier α ψ 1 q) ^ 2 *
            edgeKernelFourier α ψ 2 (2 * Real.pi * ξ - q)) *
          (edgeKernelFourier α ψ 1 (2 * Real.pi * ξ)) ^ 2 : ℝ) : ℂ) := fun ξ ↦ by
    rw [hFF ξ, hFg_eq ξ]; simp only [RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hPoint, integral_complex_ofReal] at hparseval
  have hchg2 := Measure.integral_comp_mul_left
    (fun p : ℝ ↦ ((1 / (2 * Real.pi)) * ∫ q : ℝ, (edgeKernelFourier α ψ 1 q) ^ 2 *
        edgeKernelFourier α ψ 2 (p - q)) * (edgeKernelFourier α ψ 1 p) ^ 2) (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity), smul_eq_mul, ← one_div] at hchg2
  rw [doubleTriangleSpatialIntegral_def]
  have hFG : (∫ u : ℝ, edgeKernel α ψ 2 u * selfConv α ψ 1 u ^ 2) =
      ∫ u : ℝ, F u * selfConv α ψ 1 u :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp [F]; ring)
  change (∫ u : ℝ, edgeKernel α ψ 2 u * selfConv α ψ 1 u ^ 2) = _
  rw [hFG, ← Complex.ofReal_injective hparseval, hchg2]
  simp_rw [mul_assoc (1 / (2 * Real.pi)), integral_const_mul, ← mul_assoc]
  congr 1; ring

/-- Strict positivity of `doubleTriangleSpatialIntegral α ψ` when `0 ≤ α`. -/
theorem doubleTriangleSpatialIntegral_pos {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) {α : ℝ}
    (hα : 0 ≤ α) (hmom : α = 0 ∨ HasAllProfileMoments ψ) :
    0 < doubleTriangleSpatialIntegral α ψ := by
  have hm1 : α = 0 ∨ 1 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  have hm2 : α = 0 ∨ 2 = 0 ∨ HasAllProfileMoments ψ := hmom.elim Or.inl (fun h ↦ Or.inr (Or.inr h))
  obtain ⟨Mg, _, hMg⟩ := selfConv_bound hψ hm1
  have hcont : Continuous (fun u : ℝ ↦ edgeKernel α ψ 2 u * selfConv α ψ 1 u ^ 2) :=
    (continuous_edgeKernel hψ.continuous α 2).mul ((selfConv_continuous hψ hm1).pow 2)
  have hint_main : Integrable (fun u : ℝ ↦ edgeKernel α ψ 2 u * selfConv α ψ 1 u ^ 2) :=
    ((integrable_edgeKernel_of_cases hψ hm2).norm.mul_const (Mg ^ 2)).mono'
      hcont.aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hMg u) 2) (abs_nonneg _))
  rw [doubleTriangleSpatialIntegral_def]
  exact integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ)) hcont hint_main
    (fun u ↦ mul_nonneg (edgeKernel_nonneg hα ψ 2 u) (sq_nonneg _))
    (mul_pos (edgeKernel_pos hα ψ 2 0) (pow_pos (selfConv_pos_at hψ hα hm1 0) 2)).ne'

/-- Spatial quadrangle (4-cycle) integral:
`∫ x₂, ∫ x₃, ∫ x₄, h₀(-x₂) h₀(x₂ - x₃) h₀(x₃ - x₄) h₀(x₄)`. -/
noncomputable def quadrangleSpatialIntegral (ψ : ℝ → ℝ) : ℝ :=
  ∫ x₂ : ℝ, ∫ x₃ : ℝ, ∫ x₄ : ℝ,
    edgeKernel 0 ψ 0 (-x₂) * edgeKernel 0 ψ 0 (x₂ - x₃) *
      edgeKernel 0 ψ 0 (x₃ - x₄) * edgeKernel 0 ψ 0 x₄

/-- Definitional unfolding of `quadrangleSpatialIntegral`. -/
theorem quadrangleSpatialIntegral_def (ψ : ℝ → ℝ) :
    quadrangleSpatialIntegral ψ =
      ∫ x₂ : ℝ, ∫ x₃ : ℝ, ∫ x₄ : ℝ,
        edgeKernel 0 ψ 0 (-x₂) * edgeKernel 0 ψ 0 (x₂ - x₃) *
          edgeKernel 0 ψ 0 (x₃ - x₄) * edgeKernel 0 ψ 0 x₄ := rfl

/-- Fourier quadrangle integral `H̃^{(0, 4)} = (1 / (2π)) ∫ p, (h̃_0^{(0)}(p))^4`. -/
noncomputable def quadrangleFourierIntegral (ψ : ℝ → ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ p : ℝ, (edgeKernelFourier 0 ψ 0 p) ^ 4

/-- Definitional unfolding of `quadrangleFourierIntegral`. -/
theorem quadrangleFourierIntegral_def (ψ : ℝ → ℝ) :
    quadrangleFourierIntegral ψ =
      (1 / (2 * Real.pi)) * ∫ p : ℝ, (edgeKernelFourier 0 ψ 0 p) ^ 4 := rfl

/-- Parseval convolution identity for 4-cycles:
`quadrangleFourierIntegral ψ = quadrangleSpatialIntegral ψ`. -/
theorem quadrangleFourierIntegral_eq_spatial {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    quadrangleFourierIntegral ψ = quadrangleSpatialIntegral ψ := by
  have hint := integrable_edgeKernel_zero hψ 0
  obtain ⟨M, _, hM⟩ := exists_abs_edgeKernel_le 0 ψ 0
  obtain ⟨hg1, hg2⟩ := selfConv_integrable_memLp hψ (α := 0) (m := 0) (Or.inl rfl)
  have hparseval := l2_parseval_real hg1 hg2 hg1 hg2
  have hPoint : ∀ ξ : ℝ,
      ⟪𝓕 (fun x ↦ (selfConv 0 ψ 0 x : ℂ)) ξ, 𝓕 (fun x ↦ (selfConv 0 ψ 0 x : ℂ)) ξ⟫_ℂ =
        (((edgeKernelFourier 0 ψ 0 (2 * Real.pi * ξ)) ^ 4 : ℝ) : ℂ) := fun ξ ↦ by
    rw [fourier_selfConv_eq_sq 0 hψ.even 0 hint ξ]
    simp only [RCLike.inner_apply, Complex.conj_ofReal]; push_cast; ring
  simp_rw [hPoint, integral_complex_ofReal] at hparseval
  have hchg := Measure.integral_comp_mul_left (fun p : ℝ ↦ (edgeKernelFourier 0 ψ 0 p) ^ 4)
    (2 * Real.pi)
  rw [abs_inv, abs_of_pos (by positivity), smul_eq_mul, ← one_div] at hchg
  rw [quadrangleFourierIntegral_def, ← hchg, Complex.ofReal_injective hparseval,
    quadrangleSpatialIntegral_def]
  have hinner_x4 : ∀ x₂ x₃ : ℝ,
      (∫ x₄ : ℝ, edgeKernel 0 ψ 0 (-x₂) * edgeKernel 0 ψ 0 (x₂ - x₃) *
        edgeKernel 0 ψ 0 (x₃ - x₄) * edgeKernel 0 ψ 0 x₄) =
      (edgeKernel 0 ψ 0 x₂ * edgeKernel 0 ψ 0 (x₃ - x₂)) * selfConv 0 ψ 0 x₃ := fun x₂ x₃ ↦ by
    have hrew : (fun x₄ : ℝ ↦ edgeKernel 0 ψ 0 (-x₂) * edgeKernel 0 ψ 0 (x₂ - x₃) *
          edgeKernel 0 ψ 0 (x₃ - x₄) * edgeKernel 0 ψ 0 x₄) =
        fun x₄ : ℝ ↦ (edgeKernel 0 ψ 0 x₂ * edgeKernel 0 ψ 0 (x₃ - x₂)) *
          (edgeKernel 0 ψ 0 x₄ * edgeKernel 0 ψ 0 (x₃ - x₄)) := by
      ext x₄
      rw [edgeKernel_neg hψ.even, show x₂ - x₃ = -(x₃ - x₂) by ring, edgeKernel_neg hψ.even]
      ring
    rw [hrew, integral_const_mul]; rfl
  simp_rw [hinner_x4]
  have hc0 := continuous_edgeKernel hψ.continuous 0 0
  have hconv_cont := selfConv_continuous hψ (α := 0) (m := 0) (Or.inl rfl)
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦
      (edgeKernel 0 ψ 0 p.1 * edgeKernel 0 ψ 0 (p.2 - p.1)) * selfConv 0 ψ 0 p.2)
      (volume.prod volume) := by
    refine ((hint.norm.mul_prod hg1.norm).const_mul M).mono' (by fun_prop)
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |edgeKernel 0 ψ 0 p.1| * |edgeKernel 0 ψ 0 (p.2 - p.1)| * |selfConv 0 ψ 0 p.2|
        ≤ |edgeKernel 0 ψ 0 p.1| * M * |selfConv 0 ψ 0 p.2| := by gcongr; exact hM _
      _ = M * (|edgeKernel 0 ψ 0 p.1| * |selfConv 0 ψ 0 p.2|) := by ring
  rw [integral_integral_swap hprod_int]
  exact integral_congr_ae (Eventually.of_forall fun x₃ ↦ by
    dsimp only; rw [integral_mul_const]; rfl)

/-- Strict positivity of `quadrangleFourierIntegral ψ` for every interaction profile `ψ`. -/
theorem quadrangleFourierIntegral_pos {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    0 < quadrangleFourierIntegral ψ := by
  have h0 : (edgeKernelFourier 0 ψ 0 0) ^ 4 ≠ 0 := by
    rw [edgeKernelFourier_zero, integral_edgeKernel_zero]
    exact pow_ne_zero 4 (profileIntegral_pos hψ.continuous hψ.integrable_exp_neg_sq).ne'
  rw [quadrangleFourierIntegral_def]
  exact mul_pos (by positivity) (integral_pos_of_integrable_nonneg_ne_zero (x := (0 : ℝ))
    ((continuous_edgeKernelFourier hψ.even (integrable_edgeKernel_zero hψ 0)).pow 4)
    (integrable_edgeKernelFourier_pow_four hψ (α := 0) (k := 0) (Or.inl rfl))
    (fun _ ↦ by positivity) h0)

/-- Strict positivity of `quadrangleSpatialIntegral ψ` for every interaction profile `ψ`. -/
theorem quadrangleSpatialIntegral_pos {ψ : ℝ → ℝ} (hψ : IsInteractionProfile ψ) :
    0 < quadrangleSpatialIntegral ψ := by
  rw [← quadrangleFourierIntegral_eq_spatial hψ]; exact quadrangleFourierIntegral_pos hψ

end Papers.arxiv_2407_11667
