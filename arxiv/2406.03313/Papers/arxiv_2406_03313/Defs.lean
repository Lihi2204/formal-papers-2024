module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Céline Esser, Claire Launay, Laurent
   Loosveldt, Béatrice Vedel, "Weighted tensorized fractional Brownian textures",
   arXiv:2406.03313v2, https://arxiv.org/abs/2406.03313v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Weighted Tensorized Fractional Brownian Fields: Spectral Kernels

Core spectral definitions and $L^2(\mathbb{R}^2; \mathbb{C})$ integrability for weighted
tensorized fractional Brownian fields (WTFBF) and their anisotropic operator-scaling extension
from `WTFBT_Gretsi.tex` (`arXiv:2406.03313`).

## Main declarations

* Directional Hurst exponents `hurstPlus`, `hurstMinus`, isotropic spectral symbol `phi`, and
  anisotropic spectral symbol `phiAniso`, together with positivity, symmetry, tensor-product
  specialization, and scaling identities.
* Spectral kernels `kernel` and `kernelAniso`, algebraic identities (`kernel_neg`,
  `kernel_rect_increment`, scaling), square-integrability (`memLp_kernel_two`,
  `memLp_kernelAniso_two`), $L^2$ embeddings (`kernelLp`, `kernelAnisoLp`), and non-degeneracy.

## Source correspondence

* `WTFBT_Gretsi.tex`:
  * Section 2: `hurstPlus`, `hurstMinus`, `phi`, `kernel`, `memLp_kernel_two`, `kernelLp`.
  * Section 3: `kernel_rect_increment`, `kernelLp_rect_increment`.
  * Section 5 (`eqn:OpScalingExtension`): `phiAniso`, `kernelAniso`, `memLp_kernelAniso_two`,
    `kernelAnisoLp`.

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Complex Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_03313

/-! ### 1. Directional Hurst parameters and isotropic spectral symbol -/

section HurstAndPhi

/-- Upper directional Hurst parameter `H_α^+ = (1 + α) * H`. -/
def hurstPlus (α H : ℝ) : ℝ := (1 + α) * H

/-- Definitional unfolding of `hurstPlus`. -/
theorem hurstPlus_def : hurstPlus = fun α H ↦ (1 + α) * H := rfl

/-- Evaluation formula for `hurstPlus`. -/
@[simp, grind =]
theorem hurstPlus_apply (α H : ℝ) : hurstPlus α H = (1 + α) * H := rfl

/-- Lower directional Hurst parameter `H_α^- = (1 - α) * H`. -/
def hurstMinus (α H : ℝ) : ℝ := (1 - α) * H

/-- Definitional unfolding of `hurstMinus`. -/
theorem hurstMinus_def : hurstMinus = fun α H ↦ (1 - α) * H := rfl

/-- Evaluation formula for `hurstMinus`. -/
@[simp, grind =]
theorem hurstMinus_apply (α H : ℝ) : hurstMinus α H = (1 - α) * H := rfl

/-- Sum of directional Hurst parameters equals `2 * H`. -/
theorem hurstPlus_add_hurstMinus (α H : ℝ) : hurstPlus α H + hurstMinus α H = 2 * H := by
  simp only [hurstPlus_apply, hurstMinus_apply]
  ring

/-- Lower directional Hurst parameter at `α = 0` equals `H`. -/
theorem hurstMinus_zero (H : ℝ) : hurstMinus 0 H = H := by
  simp [hurstMinus_apply]

/-- Upper directional Hurst parameter at `α = 0` equals `H`. -/
theorem hurstPlus_zero (H : ℝ) : hurstPlus 0 H = H := by
  simp [hurstPlus_apply]

/-- Lower directional Hurst parameter at `α = 1` equals `0`. -/
theorem hurstMinus_one (H : ℝ) : hurstMinus 1 H = 0 := by
  simp [hurstMinus_apply]

/-- Upper directional Hurst parameter at `α = 1` equals `2 * H`. -/
theorem hurstPlus_one (H : ℝ) : hurstPlus 1 H = 2 * H := by
  simp only [hurstPlus_apply]
  ring

/-- Nonnegativity of `hurstMinus` for `α ≤ 1` and `0 ≤ H`. -/
theorem hurstMinus_nonneg {α H : ℝ} (hα : α ≤ 1) (hH : 0 ≤ H) : 0 ≤ hurstMinus α H :=
  mul_nonneg (sub_nonneg.mpr hα) hH

/-- Positivity of `hurstPlus` for `0 ≤ α` and `0 < H`. -/
theorem hurstPlus_pos {α H : ℝ} (hα : 0 ≤ α) (hH : 0 < H) : 0 < hurstPlus α H :=
  mul_pos (by linarith) hH

/-- Upper bound `hurstMinus α H < 1` for `0 ≤ α ≤ 1` and `0 < H < 1`. -/
theorem hurstMinus_lt_one {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) :
    hurstMinus α H < 1 := by
  rw [hurstMinus_apply]
  nlinarith [hα.1, hα.2, hH.1, hH.2]

/-- Spectral symbol `φ_{α,H}(ξ_1, ξ_2) = min(|ξ_1|, |ξ_2|)^{H_α^- + 1/2} *
max(|ξ_1|, |ξ_2|)^{H_α^+ + 1/2}` (square root of the inverse spectral density). -/
def phi (α H : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
    max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2)

/-- Definitional unfolding of `phi`. -/
theorem phi_def :
    phi = fun α H ξ ↦
      min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
        max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2) :=
  rfl

/-- Evaluation formula for `phi`. -/
@[simp, grind =]
theorem phi_apply (α H : ℝ) (ξ : ℝ × ℝ) :
    phi α H ξ =
      min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
        max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2) :=
  rfl

/-- Nonnegativity of `phi` everywhere on `ℝ × ℝ`. -/
theorem phi_nonneg (α H : ℝ) (ξ : ℝ × ℝ) : 0 ≤ phi α H ξ :=
  mul_nonneg (Real.rpow_nonneg (le_min (abs_nonneg _) (abs_nonneg _)) _)
    (Real.rpow_nonneg (le_max_of_le_left (abs_nonneg _)) _)

/-- Strict positivity of `phi α H ξ` whenever both coordinates of `ξ` are nonzero. -/
theorem phi_pos (α H : ℝ) {ξ : ℝ × ℝ} (hξ1 : ξ.1 ≠ 0) (hξ2 : ξ.2 ≠ 0) : 0 < phi α H ξ := by
  rw [phi_apply]
  have hm : 0 < min |ξ.1| |ξ.2| := lt_min (abs_pos.mpr hξ1) (abs_pos.mpr hξ2)
  have hM : 0 < max |ξ.1| |ξ.2| := lt_max_of_lt_left (abs_pos.mpr hξ1)
  exact mul_pos (Real.rpow_pos_of_pos hm _) (Real.rpow_pos_of_pos hM _)

/-- `phi α H ξ` vanishes on the axis `ξ.1 = 0` when `α ≤ 1` and `0 ≤ H`. -/
theorem phi_eq_zero_of_fst_eq_zero {α H : ℝ} (hα : α ≤ 1) (hH : 0 ≤ H) {ξ : ℝ × ℝ}
    (hξ1 : ξ.1 = 0) : phi α H ξ = 0 := by
  have hexp : hurstMinus α H + 1 / 2 ≠ 0 := by
    have := hurstMinus_nonneg hα hH
    linarith
  have hmin : min |ξ.1| |ξ.2| = 0 := by
    rw [hξ1, abs_zero]
    exact min_eq_left (abs_nonneg _)
  rw [phi_apply, hmin, Real.zero_rpow hexp, zero_mul]

/-- `phi α H ξ` vanishes on the axis `ξ.2 = 0` when `α ≤ 1` and `0 ≤ H`. -/
theorem phi_eq_zero_of_snd_eq_zero {α H : ℝ} (hα : α ≤ 1) (hH : 0 ≤ H) {ξ : ℝ × ℝ}
    (hξ2 : ξ.2 = 0) : phi α H ξ = 0 := by
  have hexp : hurstMinus α H + 1 / 2 ≠ 0 := by
    have := hurstMinus_nonneg hα hH
    linarith
  have hmin : min |ξ.1| |ξ.2| = 0 := by
    rw [hξ2, abs_zero]
    exact min_eq_right (abs_nonneg _)
  rw [phi_apply, hmin, Real.zero_rpow hexp, zero_mul]

/-- Evenness of `phi α H` under coordinate negation. -/
theorem phi_neg (α H : ℝ) (ξ : ℝ × ℝ) : phi α H (-ξ) = phi α H ξ := by
  simp [phi_apply]

/-- Symmetry of `phi α H` under swapping coordinates. -/
theorem phi_swap (α H : ℝ) (ξ : ℝ × ℝ) : phi α H ξ.swap = phi α H ξ := by
  simp [phi_apply, min_comm, max_comm]

/-- Positive homogeneity of `phi α H` of degree `2 * H + 1`. -/
theorem phi_smul (α H : ℝ) {a : ℝ} (ha : 0 < a) (ξ : ℝ × ℝ) :
    phi α H (a • ξ) = a ^ (2 * H + 1) * phi α H ξ := by
  simp only [phi_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul,
    abs_of_pos ha, ← mul_min_of_nonneg _ _ ha.le, ← mul_max_of_nonneg _ _ ha.le]
  rw [Real.mul_rpow ha.le (le_min (abs_nonneg _) (abs_nonneg _)),
    Real.mul_rpow ha.le (le_max_of_le_left (abs_nonneg _))]
  have hexp : (hurstMinus α H + 1 / 2) + (hurstPlus α H + 1 / 2) = 2 * H + 1 := by
    have hsum := hurstPlus_add_hurstMinus α H
    linarith
  calc
    a ^ (hurstMinus α H + 1 / 2) * min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
        (a ^ (hurstPlus α H + 1 / 2) * max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2))
      = (a ^ (hurstMinus α H + 1 / 2) * a ^ (hurstPlus α H + 1 / 2)) *
          (min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
            max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2)) := by ring
    _ = a ^ ((hurstMinus α H + 1 / 2) + (hurstPlus α H + 1 / 2)) *
          (min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
            max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2)) := by
          rw [← Real.rpow_add ha]
    _ = a ^ (2 * H + 1) *
          (min |ξ.1| |ξ.2| ^ (hurstMinus α H + 1 / 2) *
            max |ξ.1| |ξ.2| ^ (hurstPlus α H + 1 / 2)) := by
          rw [hexp]

/-- Inverse scaling formula for `phi α H` when `0 < a`. -/
theorem phi_inv_smul (α H : ℝ) {a : ℝ} (ha : 0 < a) (ξ : ℝ × ℝ) :
    phi α H (a⁻¹ • ξ) = a ^ (-(2 * H + 1)) * phi α H ξ := by
  rw [phi_smul α H (inv_pos.mpr ha) ξ, Real.inv_rpow ha.le, Real.rpow_neg ha.le]

/-- Tensor-product specialization at `α = 0` (fractional Brownian sheet). -/
theorem phi_zero (H : ℝ) (ξ : ℝ × ℝ) :
    phi 0 H ξ = |ξ.1| ^ (H + 1 / 2) * |ξ.2| ^ (H + 1 / 2) := by
  simp only [phi_apply, hurstMinus_zero, hurstPlus_zero]
  rcases le_total |ξ.1| |ξ.2| with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, mul_comm]

end HurstAndPhi

/-! ### 2. Isotropic spectral kernel, algebraic identities, and anisotropic symbol -/

section KernelsAndAniso

/-- Spectral kernel `K^{α,H}_x(ξ) = ((e^{i x_1 ξ_1} - 1)(e^{i x_2 ξ_2} - 1)) / φ_{α,H}(ξ)`. -/
def kernel (α H : ℝ) (x ξ : ℝ × ℝ) : ℂ :=
  ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
    (phi α H ξ : ℂ)

/-- Definitional unfolding of `kernel`. -/
theorem kernel_def :
    kernel = fun α H x ξ ↦
      ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
        (phi α H ξ : ℂ) :=
  rfl

/-- Evaluation formula for `kernel`. -/
@[simp, grind =]
theorem kernel_apply (α H : ℝ) (x ξ : ℝ × ℝ) :
    kernel α H x ξ =
      ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
        (phi α H ξ : ℂ) :=
  rfl

/-- `kernel α H x ξ` vanishes when `x.1 = 0`. -/
theorem kernel_fst_zero (α H : ℝ) {x : ℝ × ℝ} (hx : x.1 = 0) (ξ : ℝ × ℝ) :
    kernel α H x ξ = 0 := by
  simp [kernel_apply, hx]

/-- `kernel α H x ξ` vanishes when `x.2 = 0`. -/
theorem kernel_snd_zero (α H : ℝ) {x : ℝ × ℝ} (hx : x.2 = 0) (ξ : ℝ × ℝ) :
    kernel α H x ξ = 0 := by
  simp [kernel_apply, hx]

/-- `kernel α H 0 ξ = 0`. -/
theorem kernel_zero_left (α H : ℝ) (ξ : ℝ × ℝ) : kernel α H 0 ξ = 0 :=
  kernel_fst_zero α H rfl ξ

/-- `kernel α H x ξ = 0` when `ξ.1 = 0`. -/
theorem kernel_xi_fst_zero (α H : ℝ) (x : ℝ × ℝ) {ξ : ℝ × ℝ} (hξ : ξ.1 = 0) :
    kernel α H x ξ = 0 := by
  simp [kernel_apply, hξ]

/-- `kernel α H x ξ = 0` when `ξ.2 = 0`. -/
theorem kernel_xi_snd_zero (α H : ℝ) (x : ℝ × ℝ) {ξ : ℝ × ℝ} (hξ : ξ.2 = 0) :
    kernel α H x ξ = 0 := by
  simp [kernel_apply, hξ]

private lemma conj_exp_I_mul_real (a b : ℝ) :
    Complex.exp (Complex.I * (a : ℂ) * ((-b : ℝ) : ℂ)) =
      starRingEnd ℂ (Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))) := by
  have h1 : Complex.I * (a : ℂ) * ((-b : ℝ) : ℂ) = (((-(a * b) : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * (a : ℂ) * (b : ℂ) = (((a * b : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- Hermitian symmetry of the spectral kernel: `K^{α,H}_x(-ξ) = conj (K^{α,H}_x(ξ))`. -/
theorem kernel_neg (α H : ℝ) (x ξ : ℝ × ℝ) :
    kernel α H x (-ξ) = starRingEnd ℂ (kernel α H x ξ) := by
  simp only [kernel_apply, Prod.fst_neg, Prod.snd_neg, phi_neg, map_div₀, map_mul, map_sub,
    map_one, Complex.conj_ofReal, conj_exp_I_mul_real]

/-- Rectangular increment identity for `kernel`: the second-difference combination in `x` multiplies
`kernel α H x ξ` by the character `exp (i (y_1 ξ_1 + y_2 ξ_2))`. -/
theorem kernel_rect_increment (α H : ℝ) (x y ξ : ℝ × ℝ) :
    kernel α H (x.1 + y.1, x.2 + y.2) ξ - kernel α H (y.1, x.2 + y.2) ξ -
        kernel α H (x.1 + y.1, y.2) ξ + kernel α H y ξ =
      Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * kernel α H x ξ := by
  simp only [kernel_apply]
  have he1 : Complex.exp (Complex.I * ((x.1 + y.1 : ℝ) : ℂ) * (ξ.1 : ℂ)) =
      Complex.exp (Complex.I * (x.1 : ℂ) * (ξ.1 : ℂ)) *
        Complex.exp (Complex.I * (y.1 : ℂ) * (ξ.1 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he2 : Complex.exp (Complex.I * ((x.2 + y.2 : ℝ) : ℂ) * (ξ.2 : ℂ)) =
      Complex.exp (Complex.I * (x.2 : ℂ) * (ξ.2 : ℂ)) *
        Complex.exp (Complex.I * (y.2 : ℂ) * (ξ.2 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have he12 : Complex.exp (Complex.I * ((y.1 : ℂ) * (ξ.1 : ℂ) + (y.2 : ℂ) * (ξ.2 : ℂ))) =
      Complex.exp (Complex.I * (y.1 : ℂ) * (ξ.1 : ℂ)) *
        Complex.exp (Complex.I * (y.2 : ℂ) * (ξ.2 : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [he1, he2, he12]
  ring

/-- Left-argument spatial scaling identity for `kernel` (`0 < a`). -/
theorem kernel_smul_left (α H : ℝ) {a : ℝ} (ha : 0 < a) (x ξ : ℝ × ℝ) :
    kernel α H (a • x) ξ = ((a ^ (2 * H + 1) : ℝ) : ℂ) * kernel α H x (a • ξ) := by
  simp only [kernel_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, phi_smul α H ha ξ]
  have hmul : ((a ^ (2 * H + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ha _).ne'
  have h1 : Complex.exp (Complex.I * ((a * x.1 : ℝ) : ℂ) * (ξ.1 : ℂ)) =
      Complex.exp (Complex.I * (x.1 : ℂ) * ((a * ξ.1 : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * ((a * x.2 : ℝ) : ℂ) * (ξ.2 : ℂ)) =
      Complex.exp (Complex.I * (x.2 : ℂ) * ((a * ξ.2 : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [h1, h2]
  push_cast
  field_simp [hmul]

/-- Unitary dilation scaling identity for `kernel`:
`a⁻¹ • K^{α,H}_{a x}(a⁻¹ ξ) = a^{2H} • K^{α,H}_x(ξ)` for `0 < a`. -/
theorem inv_smul_kernel_smul_inv_smul (α H : ℝ) {a : ℝ} (ha : 0 < a) (x ξ : ℝ × ℝ) :
    (a⁻¹ : ℝ) • kernel α H (a • x) (a⁻¹ • ξ) = (a ^ (2 * H) : ℝ) • kernel α H x ξ := by
  rw [kernel_smul_left α H ha x (a⁻¹ • ξ)]
  have hsmul : a • (a⁻¹ • ξ) = ξ := by
    ext <;> simp [ha.ne']
  rw [hsmul, Complex.real_smul, Complex.real_smul, ← mul_assoc]
  congr 1
  norm_cast
  rw [Real.rpow_add ha, Real.rpow_one]
  field_simp [ha.ne']

/-- Anisotropic spectral symbol `φ_{α,H,β₁,β₂}(ξ₁, ξ₂) = φ_{α,H}(|ξ₁|^{1/β₁}, |ξ₂|^{1/β₂})`. -/
def phiAniso (α H β₁ β₂ : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  phi α H (|ξ.1| ^ (1 / β₁), |ξ.2| ^ (1 / β₂))

/-- Definitional unfolding of `phiAniso`. -/
theorem phiAniso_def :
    phiAniso = fun α H β₁ β₂ ξ ↦ phi α H (|ξ.1| ^ (1 / β₁), |ξ.2| ^ (1 / β₂)) :=
  rfl

/-- Evaluation formula for `phiAniso`. -/
@[simp, grind =]
theorem phiAniso_apply (α H β₁ β₂ : ℝ) (ξ : ℝ × ℝ) :
    phiAniso α H β₁ β₂ ξ = phi α H (|ξ.1| ^ (1 / β₁), |ξ.2| ^ (1 / β₂)) :=
  rfl

/-- Nonnegativity of `phiAniso`. -/
theorem phiAniso_nonneg (α H β₁ β₂ : ℝ) (ξ : ℝ × ℝ) : 0 ≤ phiAniso α H β₁ β₂ ξ :=
  phi_nonneg α H _

/-- Strict positivity of `phiAniso` when `ξ.1 ≠ 0` and `ξ.2 ≠ 0`. -/
theorem phiAniso_pos (α H β₁ β₂ : ℝ) {ξ : ℝ × ℝ} (hξ1 : ξ.1 ≠ 0) (hξ2 : ξ.2 ≠ 0) :
    0 < phiAniso α H β₁ β₂ ξ := by
  rw [phiAniso_apply]
  exact phi_pos α H (Real.rpow_pos_of_pos (abs_pos.mpr hξ1) _).ne'
    (Real.rpow_pos_of_pos (abs_pos.mpr hξ2) _).ne'

/-- Evenness of `phiAniso` under negation. -/
theorem phiAniso_neg (α H β₁ β₂ : ℝ) (ξ : ℝ × ℝ) :
    phiAniso α H β₁ β₂ (-ξ) = phiAniso α H β₁ β₂ ξ := by
  simp [phiAniso_apply]

/-- Specialization `β₁ = 1, β₂ = 1` recovers `phi α H ξ`. -/
theorem phiAniso_one_one (α H : ℝ) (ξ : ℝ × ℝ) : phiAniso α H 1 1 ξ = phi α H ξ := by
  simp [phiAniso_apply, phi_apply]

/-- Operator-scaling homogeneity of `phiAniso`:
`φ_{α,H,β₁,β₂}(a^{β₁} ξ₁, a^{β₂} ξ₂) = a^{2H + 1} φ_{α,H,β₁,β₂}(ξ)` for `a, β₁, β₂ > 0`. -/
theorem phiAniso_scale (α H : ℝ) {a β₁ β₂ : ℝ} (ha : 0 < a) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (ξ : ℝ × ℝ) :
    phiAniso α H β₁ β₂ (a ^ β₁ * ξ.1, a ^ β₂ * ξ.2) = a ^ (2 * H + 1) * phiAniso α H β₁ β₂ ξ := by
  have hp₁ : 0 ≤ a ^ β₁ := Real.rpow_nonneg ha.le _
  have hp₂ : 0 ≤ a ^ β₂ := Real.rpow_nonneg ha.le _
  have h1 : |a ^ β₁ * ξ.1| ^ (1 / β₁) = a * |ξ.1| ^ (1 / β₁) := by
    rw [abs_mul, abs_of_nonneg hp₁, Real.mul_rpow hp₁ (abs_nonneg _), ← Real.rpow_mul ha.le,
      mul_one_div_cancel hβ₁.ne', Real.rpow_one]
  have h2 : |a ^ β₂ * ξ.2| ^ (1 / β₂) = a * |ξ.2| ^ (1 / β₂) := by
    rw [abs_mul, abs_of_nonneg hp₂, Real.mul_rpow hp₂ (abs_nonneg _), ← Real.rpow_mul ha.le,
      mul_one_div_cancel hβ₂.ne', Real.rpow_one]
  rw [phiAniso_apply, phiAniso_apply]
  dsimp only
  rw [h1, h2]
  exact phi_smul α H ha (|ξ.1| ^ (1 / β₁), |ξ.2| ^ (1 / β₂))

/-- Anisotropic spectral kernel for operator-scaling fields. -/
def kernelAniso (α H β₁ β₂ : ℝ) (x ξ : ℝ × ℝ) : ℂ :=
  ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
    (phiAniso α H β₁ β₂ ξ : ℂ)

/-- Definitional unfolding of `kernelAniso`. -/
theorem kernelAniso_def :
    kernelAniso = fun α H β₁ β₂ x ξ ↦
      ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
        (phiAniso α H β₁ β₂ ξ : ℂ) :=
  rfl

/-- Evaluation formula for `kernelAniso`. -/
@[simp, grind =]
theorem kernelAniso_apply (α H β₁ β₂ : ℝ) (x ξ : ℝ × ℝ) :
    kernelAniso α H β₁ β₂ x ξ =
      ((Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) /
        (phiAniso α H β₁ β₂ ξ : ℂ) :=
  rfl

/-- Hermitian symmetry of `kernelAniso`. -/
theorem kernelAniso_neg (α H β₁ β₂ : ℝ) (x ξ : ℝ × ℝ) :
    kernelAniso α H β₁ β₂ x (-ξ) = starRingEnd ℂ (kernelAniso α H β₁ β₂ x ξ) := by
  simp only [kernelAniso_apply, Prod.fst_neg, Prod.snd_neg, phiAniso_neg, map_div₀, map_mul,
    map_sub, map_one, Complex.conj_ofReal, conj_exp_I_mul_real]

/-- Specialization `β₁ = 1, β₂ = 1` of `kernelAniso` recovers `kernel`. -/
theorem kernelAniso_one_one (α H : ℝ) (x ξ : ℝ × ℝ) :
    kernelAniso α H 1 1 x ξ = kernel α H x ξ := by
  simp [kernelAniso_apply, kernel_apply]

/-- Operator-scaling identity for `kernelAniso` under `(a^{β₁} x₁, a^{β₂} x₂)` (`a, β₁, β₂ > 0`).
-/
theorem kernelAniso_scale (α H : ℝ) {a β₁ β₂ : ℝ} (ha : 0 < a) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (x ξ : ℝ × ℝ) :
    kernelAniso α H β₁ β₂ (a ^ β₁ * x.1, a ^ β₂ * x.2) ξ =
      ((a ^ (2 * H + 1) : ℝ) : ℂ) * kernelAniso α H β₁ β₂ x (a ^ β₁ * ξ.1, a ^ β₂ * ξ.2) := by
  simp only [kernelAniso_apply, phiAniso_scale α H ha hβ₁ hβ₂ ξ]
  have hmul : ((a ^ (2 * H + 1) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos ha _).ne'
  have h1 : Complex.exp (Complex.I * ((a ^ β₁ * x.1 : ℝ) : ℂ) * (ξ.1 : ℂ)) =
      Complex.exp (Complex.I * (x.1 : ℂ) * ((a ^ β₁ * ξ.1 : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have h2 : Complex.exp (Complex.I * ((a ^ β₂ * x.2 : ℝ) : ℂ) * (ξ.2 : ℂ)) =
      Complex.exp (Complex.I * (x.2 : ℂ) * ((a ^ β₂ * ξ.2 : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  rw [h1, h2]
  push_cast
  field_simp [hmul]

/-- Unitary anisotropic scaling identity for `kernelAniso` when `a, β₁, β₂ > 0`. -/
theorem inv_smul_kernelAniso_scale (α H : ℝ) {a β₁ β₂ : ℝ} (ha : 0 < a) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (x ξ : ℝ × ℝ) :
    (a⁻¹ : ℝ) • kernelAniso α H β₁ β₂ (a ^ β₁ * x.1, a ^ β₂ * x.2)
        (a ^ (-β₁) * ξ.1, a ^ (-β₂) * ξ.2) =
      (a ^ (2 * H) : ℝ) • kernelAniso α H β₁ β₂ x ξ := by
  rw [kernelAniso_scale α H ha hβ₁ hβ₂ x (a ^ (-β₁) * ξ.1, a ^ (-β₂) * ξ.2)]
  have hx1 : a ^ β₁ * (a ^ (-β₁) * ξ.1) = ξ.1 := by
    rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
  have hx2 : a ^ β₂ * (a ^ (-β₂) * ξ.2) = ξ.2 := by
    rw [← mul_assoc, ← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [hx1, hx2, Complex.real_smul, Complex.real_smul, ← mul_assoc]
  congr 1
  norm_cast
  rw [Real.rpow_add ha, Real.rpow_one]
  field_simp [ha.ne']

end KernelsAndAniso

/-! ### 3. Square-integrability (`L²`) of `kernelAniso` and `kernel` -/

section L2Integrability

private lemma norm_exp_I_mul_sub_one_sq_le_sq (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ θ ^ 2 := by
  have hexp : Complex.exp (Complex.I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_ofReal_mul_I]
  have hsub : Complex.exp (Complex.I * (θ : ℂ)) - 1 =
      (((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) := by
    rw [hexp]; push_cast; ring
  rw [hsub, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [htrig]
  linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]

private lemma norm_exp_I_mul_sub_one_sq_le_four (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ^ 2 ≤ 4 := by
  have h1 : ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ 2 := by
    calc
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
        ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]
      _ = 2 := by norm_num
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (θ : ℂ)) - 1)]

private lemma integrableOn_rpow_Ioc_zero_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ ↦ t ^ p) (Ioc 0 1) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegral.intervalIntegrable_rpow' hp)

private lemma integrableOn_mul_prod {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf : IntegrableOn f s) (hg : IntegrableOn g t) :
    IntegrableOn (fun ξ : ℝ × ℝ ↦ f ξ.1 * g ξ.2) (s ×ˢ t) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  exact hf.mul_prod hg

private lemma integrableOn_quadrant_of_pos {F : ℝ × ℝ → ℝ}
    (hF_pos : IntegrableOn F (Ioi 0 ×ˢ Ioi 0))
    {φ ψ : ℝ ≃ᵐ ℝ}
    (hφ : MeasurePreserving φ volume volume) (hψ : MeasurePreserving ψ volume volume)
    {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hpre : (φ.prodCongr ψ) ⁻¹' (Ioi 0 ×ˢ Ioi 0) = s ×ˢ t)
    (heq : EqOn (fun ξ : ℝ × ℝ ↦ F (φ.prodCongr ψ ξ)) (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|))
      (s ×ˢ t)) :
    IntegrableOn (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) (s ×ˢ t) := by
  have he : MeasurePreserving (φ.prodCongr ψ) volume volume := by
    rw [Measure.volume_eq_prod]
    exact hφ.prod hψ
  have hcomp := (he.integrableOn_comp_preimage (φ.prodCongr ψ).measurableEmbedding
    (s := Ioi 0 ×ˢ Ioi 0)).mpr hF_pos
  rw [hpre] at hcomp
  exact hcomp.congr_fun heq (hs.prod ht)

private lemma integrable_abs_of_integrableOn_pos {F : ℝ × ℝ → ℝ}
    (hF_pos : IntegrableOn F (Ioi 0 ×ˢ Ioi 0)) :
    Integrable (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) := by
  have hmp_neg : MeasurePreserving (MeasurableEquiv.neg ℝ) volume volume :=
    Measure.measurePreserving_neg volume
  have hmp_id : MeasurePreserving (MeasurableEquiv.refl ℝ) volume volume :=
    MeasurePreserving.id volume
  have hq1 : IntegrableOn (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) (Ioi 0 ×ˢ Ioi 0) :=
    hF_pos.congr_fun (fun ξ hξ ↦ by
      rw [abs_of_pos hξ.1, abs_of_pos hξ.2])
      (measurableSet_Ioi.prod measurableSet_Ioi)
  have hq2 := integrableOn_quadrant_of_pos hF_pos hmp_neg hmp_id (s := Iio 0) (t := Ioi 0)
    measurableSet_Iio measurableSet_Ioi
    (by ext ⟨u, v⟩; change (0 < -u ∧ 0 < v) ↔ (u < 0 ∧ 0 < v); simp)
    (fun ξ hξ ↦ by
      change F (-ξ.1, ξ.2) = F (|ξ.1|, |ξ.2|)
      rw [abs_of_neg hξ.1, abs_of_pos hξ.2])
  have hq3 := integrableOn_quadrant_of_pos hF_pos hmp_id hmp_neg (s := Ioi 0) (t := Iio 0)
    measurableSet_Ioi measurableSet_Iio
    (by ext ⟨u, v⟩; change (0 < u ∧ 0 < -v) ↔ (0 < u ∧ v < 0); simp)
    (fun ξ hξ ↦ by
      change F (ξ.1, -ξ.2) = F (|ξ.1|, |ξ.2|)
      rw [abs_of_pos hξ.1, abs_of_neg hξ.2])
  have hq4 := integrableOn_quadrant_of_pos hF_pos hmp_neg hmp_neg (s := Iio 0) (t := Iio 0)
    measurableSet_Iio measurableSet_Iio
    (by ext ⟨u, v⟩; change (0 < -u ∧ 0 < -v) ↔ (u < 0 ∧ v < 0); simp)
    (fun ξ hξ ↦ by
      change F (-ξ.1, -ξ.2) = F (|ξ.1|, |ξ.2|)
      rw [abs_of_neg hξ.1, abs_of_neg hξ.2])
  have hunion : IntegrableOn (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|))
      ((Iio 0 ∪ Ioi 0) ×ˢ (Iio 0 ∪ Ioi 0)) := by
    rw [Set.union_prod, Set.prod_union, Set.prod_union]
    exact (hq4.union hq2).union (hq3.union hq1)
  have hae : ((Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ×ˢ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) : Set (ℝ × ℝ)) =ᵐ[volume]
      (Set.univ : Set (ℝ × ℝ)) := by
    have hc : (((Iio (0 : ℝ) ∪ Ioi (0 : ℝ)) ×ˢ (Iio (0 : ℝ) ∪ Ioi (0 : ℝ)))ᶜ : Set (ℝ × ℝ)) =
        (({0} : Set ℝ) ×ˢ Set.univ) ∪ (Set.univ ×ˢ ({0} : Set ℝ)) := by
      ext ⟨u, v⟩
      simp only [mem_compl_iff, mem_prod, mem_union, mem_Iio, mem_Ioi, mem_singleton_iff,
        mem_univ, and_true, true_and, not_and_or, not_or, not_lt]
      constructor
      · rintro (h | h) <;> [left; right] <;> linarith [h.1, h.2]
      · rintro (rfl | rfl) <;> [left; right] <;> exact ⟨le_rfl, le_rfl⟩
    rw [ae_eq_univ, hc, measure_union_null_iff, Measure.volume_eq_prod,
      Measure.prod_prod, Measure.prod_prod]
    simp
  rw [← integrableOn_univ]
  exact hunion.congr_set_ae hae.symm

private def anisoOrderedBound (α H β₁ β₂ x₁ x₂ : ℝ) (ξ : ℝ × ℝ) : ℝ :=
  if |ξ.1| ^ (1 / β₁) ≤ |ξ.2| ^ (1 / β₂) then
    (min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4) /
      ((|ξ.1| ^ (1 / β₁)) ^ (2 * hurstMinus α H + 1) *
        (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstPlus α H + 1))
  else 0

private lemma anisoOrderedBound_nonneg (α H β₁ β₂ x₁ x₂ : ℝ) (ξ : ℝ × ℝ) :
    0 ≤ anisoOrderedBound α H β₁ β₂ x₁ x₂ ξ := by
  dsimp only [anisoOrderedBound]
  split_ifs
  · exact div_nonneg
      (mul_nonneg (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
        (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)))
      (mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _)
        (Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _))
  · exact le_rfl

private lemma measurable_anisoOrderedBound (α H β₁ β₂ x₁ x₂ : ℝ) :
    Measurable (anisoOrderedBound α H β₁ β₂ x₁ x₂) := by
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le
      ((continuous_abs.comp continuous_fst).measurable.pow_const _)
      ((continuous_abs.comp continuous_snd).measurable.pow_const _)
  · refine Measurable.div ?_ ?_
    · exact ((measurable_const.mul (continuous_fst.measurable.pow_const 2)).min
        measurable_const).mul
        ((measurable_const.mul (continuous_snd.measurable.pow_const 2)).min measurable_const)
    · exact (((continuous_abs.comp continuous_fst).measurable.pow_const _).pow_const _).mul
        (((continuous_abs.comp continuous_snd).measurable.pow_const _).pow_const _)

private lemma anisoOrderedBound_le_rpow_shift {α H β₁ β₂ x₁ x₂ s : ℝ}
    (_hβ₁ : 0 < β₁) (_hβ₂ : 0 < β₂) (hs : 0 ≤ s) {ξ : ℝ × ℝ}
    (hξ1 : 0 < ξ.1) (hξ2 : 0 < ξ.2) :
    anisoOrderedBound α H β₁ β₂ x₁ x₂ ξ ≤
      min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
        (ξ.1 ^ (-(2 * hurstMinus α H + 1 + s) / β₁) *
          ξ.2 ^ (-(2 * hurstPlus α H + 1 - s) / β₂)) := by
  dsimp only [anisoOrderedBound]
  split_ifs with hle
  · rw [abs_of_pos hξ1, abs_of_pos hξ2] at hle ⊢
    set u : ℝ := ξ.1 ^ (1 / β₁)
    set v : ℝ := ξ.2 ^ (1 / β₂)
    have hu : 0 < u := Real.rpow_pos_of_pos hξ1 _
    have hv : 0 < v := Real.rpow_pos_of_pos hξ2 _
    have huv : 1 ≤ u ^ (-s) * v ^ s := by
      rw [Real.rpow_neg hu.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hu _)]
      exact Real.rpow_le_rpow hu.le hle hs
    have hnum_nn : 0 ≤ min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 :=
      mul_nonneg (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
        (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
    have hden_eq : (u ^ (2 * hurstMinus α H + 1) * v ^ (2 * hurstPlus α H + 1))⁻¹ =
        u ^ (-(2 * hurstMinus α H + 1)) * v ^ (-(2 * hurstPlus α H + 1)) := by
      rw [mul_inv, Real.rpow_neg hu.le, Real.rpow_neg hv.le]
    have h1 : u ^ (-(2 * hurstMinus α H + 1)) * u ^ (-s) =
        ξ.1 ^ (-(2 * hurstMinus α H + 1 + s) / β₁) := by
      rw [← Real.rpow_add hu, ← Real.rpow_mul hξ1.le]
      congr 1; ring
    have h2 : v ^ (-(2 * hurstPlus α H + 1)) * v ^ s =
        ξ.2 ^ (-(2 * hurstPlus α H + 1 - s) / β₂) := by
      rw [← Real.rpow_add hv, ← Real.rpow_mul hξ2.le]
      congr 1; ring
    rw [div_eq_mul_inv, hden_eq]
    calc
      min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
          (u ^ (-(2 * hurstMinus α H + 1)) * v ^ (-(2 * hurstPlus α H + 1)))
        = min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            (u ^ (-(2 * hurstMinus α H + 1)) * v ^ (-(2 * hurstPlus α H + 1))) * 1 := by ring
      _ ≤ min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            (u ^ (-(2 * hurstMinus α H + 1)) * v ^ (-(2 * hurstPlus α H + 1))) *
            (u ^ (-s) * v ^ s) := by gcongr
      _ = min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            ((u ^ (-(2 * hurstMinus α H + 1)) * u ^ (-s)) *
              (v ^ (-(2 * hurstPlus α H + 1)) * v ^ s)) := by ring
      _ = min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            (ξ.1 ^ (-(2 * hurstMinus α H + 1 + s) / β₁) *
              ξ.2 ^ (-(2 * hurstPlus α H + 1 - s) / β₂)) := by rw [h1, h2]
  · exact mul_nonneg
      (mul_nonneg (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
        (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)))
      (mul_nonneg (Real.rpow_nonneg hξ1.le _) (Real.rpow_nonneg hξ2.le _))

private lemma integrableOn_anisoOrderedBound_pos {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x₁ x₂ : ℝ) :
    IntegrableOn (anisoOrderedBound α H β₁ β₂ x₁ x₂) (Ioi 0 ×ˢ Ioi 0) := by
  have hmeas : AEStronglyMeasurable (anisoOrderedBound α H β₁ β₂ x₁ x₂) volume :=
    (measurable_anisoOrderedBound α H β₁ β₂ x₁ x₂).aestronglyMeasurable
  have hH_pos : 0 < H := by linarith [le_max_left β₁ β₂, le_max_right β₁ β₂]
  have hH_lt_one : H < 1 := by linarith [min_le_left β₁ β₂, min_le_right β₁ β₂]
  have hHm_le : 2 * hurstMinus α H ≤ 2 * H := by
    rw [hurstMinus_apply]
    nlinarith [hα.1, hα.2, hH_pos]
  have hHp_ge : 2 * H ≤ 2 * hurstPlus α H := by
    rw [hurstPlus_apply]
    nlinarith [hα.1, hα.2, hH_pos]
  have hsumH : 2 * hurstMinus α H + 2 * hurstPlus α H = 4 * H := by
    have := hurstPlus_add_hurstMinus α H; linarith
  have hsplit : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) =
      ((Ioc 0 1 ×ˢ Ioc 0 1) ∪ (Ioc 0 1 ×ˢ Ioi 1)) ∪
        ((Ioi 1 ×ˢ Ioc 0 1) ∪ (Ioi 1 ×ˢ Ioi 1)) := by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, Set.union_prod, Set.prod_union, Set.prod_union]
  rw [hsplit]
  refine IntegrableOn.union (IntegrableOn.union ?_ ?_) (IntegrableOn.union ?_ ?_)
  · -- Region 1: Ioc 0 1 ×ˢ Ioc 0 1
    let a₁ : ℝ := max 0 (2 * hurstPlus α H + 1 - 3 * β₂)
    let b₁ : ℝ := 3 * β₁ - 1 - 2 * hurstMinus α H
    have hab₁ : a₁ < b₁ := by
      have h0b : 0 < b₁ := by
        dsimp only [b₁]
        have h1 : 2 * H < 3 * β₁ - 1 := by linarith [min_le_left β₁ β₂]
        linarith
      have h2b : 2 * hurstPlus α H + 1 - 3 * β₂ < b₁ := by
        dsimp only [b₁]
        linarith [hsumH, hβsum, hH_lt_one]
      exact max_lt h0b h2b
    let s₁ : ℝ := (a₁ + b₁) / 2
    have hs₁_nonneg : 0 ≤ s₁ := by
      have ha : 0 ≤ a₁ := le_max_left _ _
      dsimp only [s₁]
      linarith
    have hs₁_gt : 2 * hurstPlus α H + 1 - 3 * β₂ < s₁ := by
      have ha : 2 * hurstPlus α H + 1 - 3 * β₂ ≤ a₁ := le_max_right _ _
      dsimp only [s₁]
      linarith
    have hs₁_lt : s₁ < 3 * β₁ - 1 - 2 * hurstMinus α H := by
      dsimp only [s₁, b₁] at hab₁ ⊢
      linarith
    have hp₁ : -1 < 2 - (2 * hurstMinus α H + 1 + s₁) / β₁ := by
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hβ₁]
      linarith
    have hp₂ : -1 < 2 - (2 * hurstPlus α H + 1 - s₁) / β₂ := by
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hβ₂]
      linarith
    have hdom := ((integrableOn_mul_prod (integrableOn_rpow_Ioc_zero_one hp₁)
      (integrableOn_rpow_Ioc_zero_one hp₂)).const_mul (x₁ ^ 2 * x₂ ^ 2))
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ξ hξ
    rw [Real.norm_of_nonneg (anisoOrderedBound_nonneg _ _ _ _ _ _ _)]
    have hle := anisoOrderedBound_le_rpow_shift (α := α) (H := H) (x₁ := x₁) (x₂ := x₂)
      hβ₁ hβ₂ hs₁_nonneg hξ.1.1 hξ.2.1
    have hmin1 : min (x₁ ^ 2 * ξ.1 ^ 2) 4 ≤ x₁ ^ 2 * ξ.1 ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact min_le_left _ _
    have hmin2 : min (x₂ ^ 2 * ξ.2 ^ 2) 4 ≤ x₂ ^ 2 * ξ.2 ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact min_le_left _ _
    have hmin2_nn : 0 ≤ min (x₂ ^ 2 * ξ.2 ^ 2) 4 :=
      le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    have hrpow_nn : 0 ≤ ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₁) / β₁) *
        ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₁) / β₂) :=
      mul_nonneg (Real.rpow_nonneg hξ.1.1.le _) (Real.rpow_nonneg hξ.2.1.le _)
    have hmul_min : min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 ≤
        (x₁ ^ 2 * ξ.1 ^ (2 : ℝ)) * (x₂ ^ 2 * ξ.2 ^ (2 : ℝ)) :=
      mul_le_mul hmin1 hmin2 hmin2_nn (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hξ.1.1.le _))
    calc
      anisoOrderedBound α H β₁ β₂ x₁ x₂ ξ
        ≤ min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            (ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₁) / β₁) *
              ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₁) / β₂)) := hle
      _ ≤ (x₁ ^ 2 * ξ.1 ^ (2 : ℝ)) * (x₂ ^ 2 * ξ.2 ^ (2 : ℝ)) *
            (ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₁) / β₁) *
              ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₁) / β₂)) :=
          mul_le_mul_of_nonneg_right hmul_min hrpow_nn
      _ = x₁ ^ 2 * x₂ ^ 2 * ((ξ.1 ^ (2 : ℝ) * ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₁) / β₁)) *
            (ξ.2 ^ (2 : ℝ) * ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₁) / β₂))) := by ring
      _ = x₁ ^ 2 * x₂ ^ 2 * (ξ.1 ^ (2 - (2 * hurstMinus α H + 1 + s₁) / β₁) *
            ξ.2 ^ (2 - (2 * hurstPlus α H + 1 - s₁) / β₂)) := by
          rw [← Real.rpow_add hξ.1.1, ← Real.rpow_add hξ.2.1]
          congr 2 <;> [congr 1; congr 1] <;> ring
  · -- Region 2: Ioc 0 1 ×ˢ Ioi 1
    have hp₁ : -1 < 2 - (2 * hurstMinus α H + 1) / β₁ := by
      rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hβ₁]
      linarith [min_le_left β₁ β₂]
    have hp₂ : -(2 * hurstPlus α H + 1) / β₂ < -1 := by
      rw [div_lt_iff₀ hβ₂]
      linarith [le_max_right β₁ β₂]
    have hdom := ((integrableOn_mul_prod (integrableOn_rpow_Ioc_zero_one hp₁)
      (integrableOn_Ioi_rpow_of_lt hp₂ zero_lt_one)).const_mul (4 * x₁ ^ 2))
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with ξ hξ
    have hξ2_pos : 0 < ξ.2 := zero_lt_one.trans hξ.2
    rw [Real.norm_of_nonneg (anisoOrderedBound_nonneg _ _ _ _ _ _ _)]
    have hle := anisoOrderedBound_le_rpow_shift (α := α) (H := H) (x₁ := x₁) (x₂ := x₂)
      hβ₁ hβ₂ le_rfl hξ.1.1 hξ2_pos
    have hmin1 : min (x₁ ^ 2 * ξ.1 ^ 2) 4 ≤ x₁ ^ 2 * ξ.1 ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact min_le_left _ _
    have hmin2 : min (x₂ ^ 2 * ξ.2 ^ 2) 4 ≤ 4 := min_le_right _ _
    have hmin2_nn : 0 ≤ min (x₂ ^ 2 * ξ.2 ^ 2) 4 :=
      le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    have hmul_min : min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 ≤
        (x₁ ^ 2 * ξ.1 ^ (2 : ℝ)) * 4 :=
      mul_le_mul hmin1 hmin2 hmin2_nn (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hξ.1.1.le _))
    have hrpow_nn : 0 ≤ ξ.1 ^ (-(2 * hurstMinus α H + 1 + 0) / β₁) *
        ξ.2 ^ (-(2 * hurstPlus α H + 1 - 0) / β₂) :=
      mul_nonneg (Real.rpow_nonneg hξ.1.1.le _) (Real.rpow_nonneg hξ2_pos.le _)
    calc
      anisoOrderedBound α H β₁ β₂ x₁ x₂ ξ
        ≤ min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            (ξ.1 ^ (-(2 * hurstMinus α H + 1 + 0) / β₁) *
              ξ.2 ^ (-(2 * hurstPlus α H + 1 - 0) / β₂)) := hle
      _ ≤ (x₁ ^ 2 * ξ.1 ^ (2 : ℝ)) * 4 *
            (ξ.1 ^ (-(2 * hurstMinus α H + 1 + 0) / β₁) *
              ξ.2 ^ (-(2 * hurstPlus α H + 1 - 0) / β₂)) :=
          mul_le_mul_of_nonneg_right hmul_min hrpow_nn
      _ = 4 * x₁ ^ 2 * ((ξ.1 ^ (2 : ℝ) * ξ.1 ^ (-(2 * hurstMinus α H + 1) / β₁)) *
            ξ.2 ^ (-(2 * hurstPlus α H + 1) / β₂)) := by simp; ring
      _ = 4 * x₁ ^ 2 * (ξ.1 ^ (2 - (2 * hurstMinus α H + 1) / β₁) *
            ξ.2 ^ (-(2 * hurstPlus α H + 1) / β₂)) := by
          rw [← Real.rpow_add hξ.1.1]
          congr 2; congr 1; ring
  · -- Region 3: Ioi 1 ×ˢ Ioc 0 1 (vanishes on |ξ.1|^{1/β₁} ≤ |ξ.2|^{1/β₂})
    refine (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Ioi 1 ×ˢ Ioc 0 1)).congr_fun
      (fun ξ hξ ↦ ?_) (measurableSet_Ioi.prod measurableSet_Ioc)
    have h1 : 1 < |ξ.1| ^ (1 / β₁) := by
      rw [abs_of_pos (zero_lt_one.trans hξ.1)]
      exact Real.one_lt_rpow hξ.1 (one_div_pos.mpr hβ₁)
    have h2 : |ξ.2| ^ (1 / β₂) ≤ 1 := by
      rw [abs_of_pos hξ.2.1]
      exact Real.rpow_le_one hξ.2.1.le hξ.2.2 (one_div_nonneg.mpr hβ₂.le)
    have hnot : ¬ (|ξ.1| ^ (1 / β₁) ≤ |ξ.2| ^ (1 / β₂)) := by linarith
    dsimp only [anisoOrderedBound]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hnot).symm
  · -- Region 4: Ioi 1 ×ˢ Ioi 1
    let a₂ : ℝ := max 0 (β₁ - 1 - 2 * hurstMinus α H)
    let b₂ : ℝ := 2 * hurstPlus α H + 1 - β₂
    have hab₂ : a₂ < b₂ := by
      have h0b : 0 < b₂ := by
        dsimp only [b₂]
        have h1 : β₂ - 1 < 2 * H := by linarith [le_max_right β₁ β₂]
        linarith
      have h1b : β₁ - 1 - 2 * hurstMinus α H < b₂ := by
        dsimp only [b₂]
        linarith [hsumH, hβsum, hH_pos]
      exact max_lt h0b h1b
    let s₂ : ℝ := (a₂ + b₂) / 2
    have hs₂_nonneg : 0 ≤ s₂ := by
      have ha : 0 ≤ a₂ := le_max_left _ _
      dsimp only [s₂]
      linarith
    have hs₂_gt : β₁ - 1 - 2 * hurstMinus α H < s₂ := by
      have ha : β₁ - 1 - 2 * hurstMinus α H ≤ a₂ := le_max_right _ _
      dsimp only [s₂]
      linarith
    have hs₂_lt : s₂ < 2 * hurstPlus α H + 1 - β₂ := by
      dsimp only [s₂, b₂] at hab₂ ⊢
      linarith
    have hp₁ : -(2 * hurstMinus α H + 1 + s₂) / β₁ < -1 := by
      rw [div_lt_iff₀ hβ₁]; linarith
    have hp₂ : -(2 * hurstPlus α H + 1 - s₂) / β₂ < -1 := by
      rw [div_lt_iff₀ hβ₂]; linarith
    have hdom := ((integrableOn_mul_prod (integrableOn_Ioi_rpow_of_lt hp₁ zero_lt_one)
      (integrableOn_Ioi_rpow_of_lt hp₂ zero_lt_one)).const_mul 16)
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with ξ hξ
    have hξ1_pos : 0 < ξ.1 := zero_lt_one.trans hξ.1
    have hξ2_pos : 0 < ξ.2 := zero_lt_one.trans hξ.2
    rw [Real.norm_of_nonneg (anisoOrderedBound_nonneg _ _ _ _ _ _ _)]
    have hle := anisoOrderedBound_le_rpow_shift (α := α) (H := H) (x₁ := x₁) (x₂ := x₂)
      hβ₁ hβ₂ hs₂_nonneg hξ1_pos hξ2_pos
    have hmin1_nn : 0 ≤ min (x₁ ^ 2 * ξ.1 ^ 2) 4 :=
      le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    have hmin2_nn : 0 ≤ min (x₂ ^ 2 * ξ.2 ^ 2) 4 :=
      le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)
    have hmul_min : min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 ≤ 16 := by
      have hm1 := min_le_right (x₁ ^ 2 * ξ.1 ^ 2) 4
      have hm2 := min_le_right (x₂ ^ 2 * ξ.2 ^ 2) 4
      nlinarith
    have hrpow_nn : 0 ≤ ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₂) / β₁) *
        ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₂) / β₂) :=
      mul_nonneg (Real.rpow_nonneg hξ1_pos.le _) (Real.rpow_nonneg hξ2_pos.le _)
    calc
      anisoOrderedBound α H β₁ β₂ x₁ x₂ ξ
        ≤ min (x₁ ^ 2 * ξ.1 ^ 2) 4 * min (x₂ ^ 2 * ξ.2 ^ 2) 4 *
            (ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₂) / β₁) *
              ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₂) / β₂)) := hle
      _ ≤ 16 * (ξ.1 ^ (-(2 * hurstMinus α H + 1 + s₂) / β₁) *
            ξ.2 ^ (-(2 * hurstPlus α H + 1 - s₂) / β₂)) :=
          mul_le_mul_of_nonneg_right hmul_min hrpow_nn

private lemma kernelAniso_norm_sq_le_bound {α H β₁ β₂ : ℝ} (x ξ : ℝ × ℝ) :
    ‖kernelAniso α H β₁ β₂ x ξ‖ ^ 2 ≤
      anisoOrderedBound α H β₁ β₂ x.1 x.2 (|ξ.1|, |ξ.2|) +
        anisoOrderedBound α H β₂ β₁ x.2 x.1 (|ξ.2|, |ξ.1|) := by
  have hnorm_num : ‖(Complex.exp (Complex.I * x.1 * ξ.1) - 1) *
        (Complex.exp (Complex.I * x.2 * ξ.2) - 1)‖ ^ 2 ≤
      min (x.1 ^ 2 * |ξ.1| ^ 2) 4 * min (x.2 ^ 2 * |ξ.2| ^ 2) 4 := by
    rw [norm_mul, mul_pow]
    have hb1 : ‖Complex.exp (Complex.I * x.1 * ξ.1) - 1‖ ^ 2 ≤ min (x.1 ^ 2 * |ξ.1| ^ 2) 4 := by
      have harg : Complex.I * (x.1 : ℂ) * (ξ.1 : ℂ) = Complex.I * ((x.1 * ξ.1 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]
      refine le_min ?_ (norm_exp_I_mul_sub_one_sq_le_four _)
      calc
        ‖Complex.exp (Complex.I * ((x.1 * ξ.1 : ℝ) : ℂ)) - 1‖ ^ 2
          ≤ (x.1 * ξ.1) ^ 2 := norm_exp_I_mul_sub_one_sq_le_sq _
        _ = x.1 ^ 2 * |ξ.1| ^ 2 := by rw [mul_pow, sq_abs]
    have hb2 : ‖Complex.exp (Complex.I * x.2 * ξ.2) - 1‖ ^ 2 ≤ min (x.2 ^ 2 * |ξ.2| ^ 2) 4 := by
      have harg : Complex.I * (x.2 : ℂ) * (ξ.2 : ℂ) = Complex.I * ((x.2 * ξ.2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg]
      refine le_min ?_ (norm_exp_I_mul_sub_one_sq_le_four _)
      calc
        ‖Complex.exp (Complex.I * ((x.2 * ξ.2 : ℝ) : ℂ)) - 1‖ ^ 2
          ≤ (x.2 * ξ.2) ^ 2 := norm_exp_I_mul_sub_one_sq_le_sq _
        _ = x.2 ^ 2 * |ξ.2| ^ 2 := by rw [mul_pow, sq_abs]
    exact mul_le_mul hb1 hb2 (sq_nonneg _)
      (le_min (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
  have hden_sq : phiAniso α H β₁ β₂ ξ ^ 2 =
      min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstMinus α H + 1) *
        max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstPlus α H + 1) := by
    rw [phiAniso_apply, phi_apply, mul_pow]
    have hnn1 : 0 ≤ min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) :=
      le_min (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hnn2 : 0 ≤ max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) :=
      le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)
    simp only [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn1, ← Real.rpow_mul hnn2]
    congr 2 <;> ring
  rw [kernelAniso_apply, norm_div, div_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, hden_sq]
  rcases le_total (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) with hle | hle
  · have h1 : anisoOrderedBound α H β₁ β₂ x.1 x.2 (|ξ.1|, |ξ.2|) =
        (min (x.1 ^ 2 * |ξ.1| ^ 2) 4 * min (x.2 ^ 2 * |ξ.2| ^ 2) 4) /
          (min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstMinus α H + 1) *
            max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstPlus α H + 1)) := by
      dsimp only [anisoOrderedBound]
      rw [abs_abs, abs_abs, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), min_eq_left hle,
        max_eq_right hle, sq_abs, sq_abs]
    calc
      ‖(Complex.exp (Complex.I * x.1 * ξ.1) - 1) *
            (Complex.exp (Complex.I * x.2 * ξ.2) - 1)‖ ^ 2 /
          (min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstMinus α H + 1) *
            max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstPlus α H + 1))
        ≤ anisoOrderedBound α H β₁ β₂ x.1 x.2 (|ξ.1|, |ξ.2|) := by
            rw [h1]
            exact div_le_div_of_nonneg_right hnorm_num (mul_nonneg
              (Real.rpow_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _)) _)
              (Real.rpow_nonneg (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)) _))
      _ ≤ anisoOrderedBound α H β₁ β₂ x.1 x.2 (|ξ.1|, |ξ.2|) +
            anisoOrderedBound α H β₂ β₁ x.2 x.1 (|ξ.2|, |ξ.1|) :=
          le_add_of_nonneg_right (anisoOrderedBound_nonneg _ _ _ _ _ _ _)
  · have h2 : anisoOrderedBound α H β₂ β₁ x.2 x.1 (|ξ.2|, |ξ.1|) =
        (min (x.2 ^ 2 * |ξ.2| ^ 2) 4 * min (x.1 ^ 2 * |ξ.1| ^ 2) 4) /
          (min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstMinus α H + 1) *
            max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstPlus α H + 1)) := by
      dsimp only [anisoOrderedBound]
      rw [abs_abs, abs_abs, ite_eq_left_iff.mpr (fun h ↦ absurd hle h), min_eq_right hle,
        max_eq_left hle, sq_abs, sq_abs]
    calc
      ‖(Complex.exp (Complex.I * x.1 * ξ.1) - 1) *
            (Complex.exp (Complex.I * x.2 * ξ.2) - 1)‖ ^ 2 /
          (min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstMinus α H + 1) *
            max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (2 * hurstPlus α H + 1))
        ≤ anisoOrderedBound α H β₂ β₁ x.2 x.1 (|ξ.2|, |ξ.1|) := by
            rw [h2, mul_comm (min (x.2 ^ 2 * |ξ.2| ^ 2) 4)]
            exact div_le_div_of_nonneg_right hnorm_num (mul_nonneg
              (Real.rpow_nonneg (le_min (Real.rpow_nonneg (abs_nonneg _) _)
                (Real.rpow_nonneg (abs_nonneg _) _)) _)
              (Real.rpow_nonneg (le_max_of_le_left (Real.rpow_nonneg (abs_nonneg _) _)) _))
      _ ≤ anisoOrderedBound α H β₁ β₂ x.1 x.2 (|ξ.1|, |ξ.2|) +
            anisoOrderedBound α H β₂ β₁ x.2 x.1 (|ξ.2|, |ξ.1|) :=
          le_add_of_nonneg_left (anisoOrderedBound_nonneg _ _ _ _ _ _ _)

private lemma measurable_phi (α H : ℝ) : Measurable (phi α H) := by
  unfold phi
  exact (((continuous_abs.comp continuous_fst).measurable.min
    (continuous_abs.comp continuous_snd).measurable).pow_const _).mul
    (((continuous_abs.comp continuous_fst).measurable.max
      (continuous_abs.comp continuous_snd).measurable).pow_const _)

private lemma measurable_phiAniso (α H β₁ β₂ : ℝ) : Measurable (phiAniso α H β₁ β₂) := by
  unfold phiAniso
  exact (measurable_phi α H).comp
    (((continuous_abs.comp continuous_fst).measurable.pow_const _).prodMk
      ((continuous_abs.comp continuous_snd).measurable.pow_const _))

private lemma measurable_kernelAniso (α H β₁ β₂ : ℝ) (x : ℝ × ℝ) :
    Measurable (kernelAniso α H β₁ β₂ x) := by
  unfold kernelAniso
  have hnum : Continuous fun ξ : ℝ × ℝ ↦
      (Complex.exp (Complex.I * x.1 * ξ.1) - 1) * (Complex.exp (Complex.I * x.2 * ξ.2) - 1) := by
    fun_prop
  have hden : Measurable fun ξ : ℝ × ℝ ↦ (phiAniso α H β₁ β₂ ξ : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (measurable_phiAniso α H β₁ β₂)
  exact hnum.measurable.div hden

/-- **Anisotropic $L^2$ integrability**: for $\alpha \in [0, 1]$, $\beta_1, \beta_2 \in (0, 2)$
with $\beta_1 + \beta_2 = 2$, and $\max(\beta_1, \beta_2) - 1 < 2H < 3\min(\beta_1, \beta_2) - 1$,
the anisotropic kernel `kernelAniso α H β₁ β₂ x` belongs to `L²(ℝ²; ℂ)`. -/
theorem memLp_kernelAniso_two {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    MemLp (kernelAniso α H β₁ β₂ x) 2 (volume : Measure (ℝ × ℝ)) := by
  have hmeas : AEStronglyMeasurable (kernelAniso α H β₁ β₂ x) volume :=
    (measurable_kernelAniso α H β₁ β₂ x).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  let F : ℝ × ℝ → ℝ := fun u ↦
    anisoOrderedBound α H β₁ β₂ x.1 x.2 u + anisoOrderedBound α H β₂ β₁ x.2 x.1 u.swap
  have hF1 : IntegrableOn (anisoOrderedBound α H β₁ β₂ x.1 x.2) (Ioi 0 ×ˢ Ioi 0) :=
    integrableOn_anisoOrderedBound_pos hα hβ₁.1 hβ₂.1 hβsum hH_lo hH_hi x.1 x.2
  have hF2_unswapped : IntegrableOn (anisoOrderedBound α H β₂ β₁ x.2 x.1) (Ioi 0 ×ˢ Ioi 0) :=
    integrableOn_anisoOrderedBound_pos hα hβ₂.1 hβ₁.1 (by linarith)
      (by simpa [max_comm] using hH_lo) (by simpa [min_comm] using hH_hi) x.2 x.1
  have hF2 : IntegrableOn (fun u : ℝ × ℝ ↦ anisoOrderedBound α H β₂ β₁ x.2 x.1 u.swap)
      (Ioi 0 ×ˢ Ioi 0) := by
    rw [IntegrableOn, Measure.volume_eq_prod]
    exact hF2_unswapped.swap
  have hF_abs : Integrable (fun ξ : ℝ × ℝ ↦ F (|ξ.1|, |ξ.2|)) :=
    integrable_abs_of_integrableOn_pos (hF1.add hF2)
  refine hF_abs.mono (hmeas.norm.pow 2) (.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg
    (add_nonneg (anisoOrderedBound_nonneg _ _ _ _ _ _ _)
      (anisoOrderedBound_nonneg _ _ _ _ _ _ _))]
  exact kernelAniso_norm_sq_le_bound x ξ

/-- **$L^2(\mathbb{R}^2; \mathbb{C})$ membership of the isotropic spectral kernel**: for all
$\alpha \in [0, 1]$, $H \in (0, 1)$, and $x \in \mathbb{R}^2$, `kernel α H x` belongs to
`L²(ℝ²; ℂ)`. -/
theorem memLp_kernel_two {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) :
    MemLp (kernel α H x) 2 (volume : Measure (ℝ × ℝ)) := by
  have hmem := memLp_kernelAniso_two hα (β₁ := 1) (β₂ := 1) (by norm_num) (by norm_num)
    (by norm_num) (by simp; linarith [hH.1]) (by simp; linarith [hH.2]) x
  refine hmem.ae_eq (.of_forall fun ξ ↦ ?_)
  exact kernelAniso_one_one α H x ξ

/-- The spectral kernel `kernel α H x` as an element of `Lp ℂ 2 volume` for $\alpha \in [0, 1]$
and $H \in (0, 1)$. -/
def kernelLp {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (memLp_kernel_two hα hH x).toLp (kernel α H x)

/-- Definitional unfolding of `kernelLp`. -/
theorem kernelLp_def {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) :
    kernelLp hα hH x = (memLp_kernel_two hα hH x).toLp (kernel α H x) := rfl

/-- Almost-everywhere evaluation formula for `kernelLp`. -/
theorem coeFn_kernelLp {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x : ℝ × ℝ) :
    (⇑(kernelLp hα hH x) : ℝ × ℝ → ℂ) =ᵐ[volume] kernel α H x :=
  (memLp_kernel_two hα hH x).coeFn_toLp

/-- Rectangular increment identity in `Lp ℂ 2 volume` for `kernelLp`. -/
theorem kernelLp_rect_increment {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) (x y : ℝ × ℝ) :
    (⇑(kernelLp hα hH (x.1 + y.1, x.2 + y.2) - kernelLp hα hH (y.1, x.2 + y.2) -
        kernelLp hα hH (x.1 + y.1, y.2) + kernelLp hα hH y) : ℝ × ℝ → ℂ) =ᵐ[volume]
      fun ξ ↦ Complex.exp (Complex.I * (y.1 * ξ.1 + y.2 * ξ.2)) * kernel α H x ξ := by
  have h1 := coeFn_kernelLp hα hH (x.1 + y.1, x.2 + y.2)
  have h2 := coeFn_kernelLp hα hH (y.1, x.2 + y.2)
  have h3 := coeFn_kernelLp hα hH (x.1 + y.1, y.2)
  have h4 := coeFn_kernelLp hα hH y
  have ha1 := Lp.coeFn_add (kernelLp hα hH (x.1 + y.1, x.2 + y.2) -
    kernelLp hα hH (y.1, x.2 + y.2) - kernelLp hα hH (x.1 + y.1, y.2)) (kernelLp hα hH y)
  have hs1 := Lp.coeFn_sub (kernelLp hα hH (x.1 + y.1, x.2 + y.2) -
    kernelLp hα hH (y.1, x.2 + y.2)) (kernelLp hα hH (x.1 + y.1, y.2))
  have hs2 := Lp.coeFn_sub (kernelLp hα hH (x.1 + y.1, x.2 + y.2))
    (kernelLp hα hH (y.1, x.2 + y.2))
  filter_upwards [h1, h2, h3, h4, ha1, hs1, hs2] with ξ hξ1 hξ2 hξ3 hξ4 hξa hξs1 hξs2
  simp only [Pi.add_apply, Pi.sub_apply] at hξa hξs1 hξs2
  rw [hξa, hξs1, hξs2, hξ1, hξ2, hξ3, hξ4]
  exact kernel_rect_increment α H x y ξ

/-- The anisotropic spectral kernel `kernelAniso α H β₁ β₂ x` as an element of `Lp ℂ 2 volume`.
-/
def kernelAnisoLp {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    Lp ℂ 2 (volume : Measure (ℝ × ℝ)) :=
  (memLp_kernelAniso_two hα hβ₁ hβ₂ hβsum hH_lo hH_hi x).toLp (kernelAniso α H β₁ β₂ x)

/-- Definitional unfolding of `kernelAnisoLp`. -/
theorem kernelAnisoLp_def {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x =
      (memLp_kernelAniso_two hα hβ₁ hβ₂ hβsum hH_lo hH_hi x).toLp
        (kernelAniso α H β₁ β₂ x) := rfl

/-- Almost-everywhere evaluation formula for `kernelAnisoLp`. -/
theorem coeFn_kernelAnisoLp {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1) (x : ℝ × ℝ) :
    (⇑(kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x) : ℝ × ℝ → ℂ) =ᵐ[volume]
      kernelAniso α H β₁ β₂ x :=
  (memLp_kernelAniso_two hα hβ₁ hβ₂ hβsum hH_lo hH_hi x).coeFn_toLp

private lemma continuousAt_phiAniso {α H β₁ β₂ : ℝ} {ξ₀ : ℝ × ℝ}
    (hξ1 : ξ₀.1 ≠ 0) (hξ2 : ξ₀.2 ≠ 0) :
    ContinuousAt (phiAniso α H β₁ β₂) ξ₀ := by
  have h1 : ContinuousAt (fun ξ : ℝ × ℝ ↦ |ξ.1| ^ (1 / β₁)) ξ₀ :=
    (ContinuousAt.rpow_const (continuous_abs.comp continuous_fst).continuousAt
      (Or.inl (abs_pos.mpr hξ1).ne'))
  have h2 : ContinuousAt (fun ξ : ℝ × ℝ ↦ |ξ.2| ^ (1 / β₂)) ξ₀ :=
    (ContinuousAt.rpow_const (continuous_abs.comp continuous_snd).continuousAt
      (Or.inl (abs_pos.mpr hξ2).ne'))
  have hm_pos : 0 < min (|ξ₀.1| ^ (1 / β₁)) (|ξ₀.2| ^ (1 / β₂)) :=
    lt_min (Real.rpow_pos_of_pos (abs_pos.mpr hξ1) _) (Real.rpow_pos_of_pos (abs_pos.mpr hξ2) _)
  have hM_pos : 0 < max (|ξ₀.1| ^ (1 / β₁)) (|ξ₀.2| ^ (1 / β₂)) :=
    lt_max_of_lt_left (Real.rpow_pos_of_pos (abs_pos.mpr hξ1) _)
  have hm : ContinuousAt (fun ξ : ℝ × ℝ ↦ min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^
      (hurstMinus α H + 1 / 2)) ξ₀ :=
    (h1.min h2).rpow_const (Or.inl hm_pos.ne')
  have hM : ContinuousAt (fun ξ : ℝ × ℝ ↦ max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^
      (hurstPlus α H + 1 / 2)) ξ₀ :=
    (h1.max h2).rpow_const (Or.inl hM_pos.ne')
  have hres : ContinuousAt (fun ξ : ℝ × ℝ ↦
      min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (hurstMinus α H + 1 / 2) *
        max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (hurstPlus α H + 1 / 2)) ξ₀ :=
    ContinuousAt.mul hm hM
  have heq : phiAniso α H β₁ β₂ = fun ξ : ℝ × ℝ ↦
      min (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (hurstMinus α H + 1 / 2) *
        max (|ξ.1| ^ (1 / β₁)) (|ξ.2| ^ (1 / β₂)) ^ (hurstPlus α H + 1 / 2) := by
    ext ξ
    rw [phiAniso_apply, phi_apply, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rwa [heq]

private lemma kernelAniso_ne_zero_of_ae_zero_contradiction {α H β₁ β₂ : ℝ} {x : ℝ × ℝ}
    (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) (hae : kernelAniso α H β₁ β₂ x =ᵐ[volume] 0) : False := by
  let ξ₀ : ℝ × ℝ := (Real.pi / x.1, Real.pi / x.2)
  have hξ1 : ξ₀.1 ≠ 0 := div_ne_zero Real.pi_ne_zero hx1
  have hξ2 : ξ₀.2 ≠ 0 := div_ne_zero Real.pi_ne_zero hx2
  have hphi_pos : 0 < phiAniso α H β₁ β₂ ξ₀ := phiAniso_pos α H β₁ β₂ hξ1 hξ2
  have hcont : ContinuousAt (kernelAniso α H β₁ β₂ x) ξ₀ := by
    have hnum : ContinuousAt (fun ξ : ℝ × ℝ ↦
        (Complex.exp (Complex.I * x.1 * ξ.1) - 1) *
          (Complex.exp (Complex.I * x.2 * ξ.2) - 1)) ξ₀ := by fun_prop
    have hden : ContinuousAt (fun ξ : ℝ × ℝ ↦ (phiAniso α H β₁ β₂ ξ : ℂ)) ξ₀ :=
      Complex.continuous_ofReal.continuousAt.comp (continuousAt_phiAniso hξ1 hξ2)
    exact hnum.div hden (by exact_mod_cast hphi_pos.ne')
  have hne : kernelAniso α H β₁ β₂ x ξ₀ ≠ 0 := by
    rw [kernelAniso_apply]
    refine div_ne_zero (mul_ne_zero ?_ ?_) (by exact_mod_cast hphi_pos.ne')
    · have hexp1 : Complex.I * (x.1 : ℂ) * (ξ₀.1 : ℂ) = (Real.pi : ℂ) * Complex.I := by
        simp only [ξ₀]; push_cast; field_simp [hx1]
      rw [hexp1, Complex.exp_pi_mul_I]; norm_num
    · have hexp2 : Complex.I * (x.2 : ℂ) * (ξ₀.2 : ℂ) = (Real.pi : ℂ) * Complex.I := by
        simp only [ξ₀]; push_cast; field_simp [hx2]
      rw [hexp2, Complex.exp_pi_mul_I]; norm_num
  have hnhds : ∀ᶠ ξ in 𝓝 ξ₀, kernelAniso α H β₁ β₂ x ξ ≠ 0 :=
    hcont.eventually_ne hne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.eventually_nhds_iff_ball.mp hnhds
  have hpos_ball : 0 < volume (Metric.ball ξ₀ r) := Metric.measure_ball_pos volume ξ₀ hr_pos
  have hzero_ball : volume (Metric.ball ξ₀ r) = 0 :=
    measure_mono_null (fun ξ hξ ↦ hr_sub ξ hξ) (ae_iff.mp hae)
  exact hpos_ball.ne' hzero_ball

/-- Non-degeneracy of `kernelLp`: `kernelLp hα hH x ≠ 0` whenever `x.1 ≠ 0` and `x.2 ≠ 0`. -/
theorem kernelLp_ne_zero {α H : ℝ} (hα : α ∈ Icc 0 1) (hH : H ∈ Ioo 0 1) {x : ℝ × ℝ}
    (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) : kernelLp hα hH x ≠ 0 := by
  intro hzero
  have hae : kernel α H x =ᵐ[volume] 0 :=
    (coeFn_kernelLp hα hH x).symm.trans (by rw [hzero]; exact Lp.coeFn_zero _ 2 _)
  have hae_aniso : kernelAniso α H 1 1 x =ᵐ[volume] 0 := by
    filter_upwards [hae] with ξ hξ
    simpa [kernelAniso_one_one] using hξ
  exact kernelAniso_ne_zero_of_ae_zero_contradiction hx1 hx2 hae_aniso

/-- Non-degeneracy of `kernelAnisoLp`: `kernelAnisoLp ... x ≠ 0` whenever `x.1 ≠ 0` and `x.2 ≠ 0`.
-/
theorem kernelAnisoLp_ne_zero {α H β₁ β₂ : ℝ} (hα : α ∈ Icc 0 1)
    (hβ₁ : β₁ ∈ Ioo 0 2) (hβ₂ : β₂ ∈ Ioo 0 2) (hβsum : β₁ + β₂ = 2)
    (hH_lo : max β₁ β₂ - 1 < 2 * H) (hH_hi : 2 * H < 3 * min β₁ β₂ - 1)
    {x : ℝ × ℝ} (hx1 : x.1 ≠ 0) (hx2 : x.2 ≠ 0) :
    kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x ≠ 0 := by
  intro hzero
  have hae : kernelAniso α H β₁ β₂ x =ᵐ[volume] 0 :=
    (coeFn_kernelAnisoLp hα hβ₁ hβ₂ hβsum hH_lo hH_hi x).symm.trans
      (by rw [hzero]; exact Lp.coeFn_zero _ 2 _)
  exact kernelAniso_ne_zero_of_ae_zero_contradiction hx1 hx2 hae

end L2Integrability

end Papers.arxiv_2406_03313
